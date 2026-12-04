import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'
import { runEngine } from './engine.js'
import { resolvePython } from './python.js'
import { detectTarget, modePath, toWslPath, wslCwd } from './runner.js'

const LEDGER_KINDS = [
  'requirements', 'coverage', 'objects', 'semantic', 'xrefs', 'figures',
  'pdf_pages', 'issues', 'proofs', 'conditions', 'supplements', 'dependencies',
  'hardcoded', 'waivers',
]

const TEXT_LIMIT = 14000

function clip(text, limit = TEXT_LIMIT) {
  const value = String(text ?? '')
  if (value.length <= limit) return value
  return `${value.slice(0, limit)}\n...（已截断：完整 ${value.length} 字符，完整 JSON 仍在工具结果中）`
}

function pretty(value) {
  try {
    return JSON.stringify(value, null, 2)
  } catch {
    return String(value)
  }
}

function sessionCwd(ctx, exec) {
  if (exec.agent) {
    const directories = ctx.get('workingDirectory')
    if (directories) {
      try {
        return directories.get(exec.agent.session)
      } catch {
        /* fall through */
      }
    }
  }
  return process.cwd()
}

function engineError(parsed) {
  const details = parsed && typeof parsed.details === 'object' && parsed.details ? parsed.details : {}
  const lines = []
  if (Array.isArray(details.problems)) {
    for (const problem of details.problems.slice(0, 6)) {
      lines.push(`- [${problem.code || 'PROBLEM'}] ${problem.message || pretty(problem)}`)
    }
    if (details.problems.length > 6) lines.push(`- ……另有 ${details.problems.length - 6} 条`)
  }
  if (Array.isArray(details.tail) && details.tail.length) {
    lines.push(`构建日志尾部:\n${details.tail.slice(-12).join('\n')}`)
  }
  const error = new Error(`${parsed.code || 'ENGINE_ERROR'}: ${parsed.error || '引擎返回失败'}` +
    (lines.length ? `\n${lines.join('\n')}` : ''))
  error.code = parsed.code
  error.details = details
  return error
}

function buildInvocation({ settings, target, pkgDir, argv, isInit }) {
  const enginePath = path.join(pkgDir, 'assets', 'check.py')
  if (target.mode === 'wsl') {
    if (process.platform !== 'win32') {
      throw new Error('检测到 WSL 路径，但当前平台没有 wsl.exe；请在 WSL 内运行或改成本机路径。')
    }
    const engineLinux = toWslPath(enginePath)
    if (!engineLinux) throw new Error(`无法把引擎路径转换为 WSL 路径: ${enginePath}`)
    return {
      command: 'wsl.exe',
      args: [
        '-d', target.distro,
        '--cd', wslCwd(target, isInit),
        '--', settings.wslPython || 'python3', engineLinux, ...argv,
      ],
      cwd: process.cwd(),
    }
  }
  const python = resolvePython(settings)
  const cwd = fs.existsSync(target.nativeRoot) ? target.nativeRoot : process.cwd()
  return {
    command: python.command,
    args: [...python.prefix, enginePath, ...argv],
    cwd,
  }
}

async function callEngine({ ctx, exec, pkgDir, settings, target, argv, timeoutMs, isInit = false }) {
  const invocation = buildInvocation({ settings, target, pkgDir, argv, isInit })
  const result = await runEngine({
    python: { command: invocation.command, prefix: [], label: invocation.command },
    args: invocation.args,
    cwd: invocation.cwd,
    signal: exec.signal,
    timeoutMs,
  })
  if (!result.parsed) {
    const stderr = String(result.stderr || '').trim()
    throw new Error(
      `texbook 引擎未返回 JSON（exit ${result.code ?? 'null'}, runner=${target.mode}）。` +
      (stderr ? `\n${stderr.slice(0, 2000)}` : '\n标准错误为空；请检查 Python 环境与 check.py。'),
    )
  }
  if (result.parsed.ok === false) throw engineError(result.parsed)
  const value = result.parsed
  if (value && typeof value === 'object' && !Array.isArray(value)) {
    value.runner = target.mode
    value.root_display = target.displayRoot
    if (target.mode === 'wsl') value.root_native = target.nativeRoot
  }
  return value
}

function tempRowsFile(rows) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'pdfbook-rows-'))
  const file = path.join(dir, 'rows.json')
  fs.writeFileSync(file, JSON.stringify(rows), 'utf8')
  return {
    file,
    cleanup: () => {
      try {
        fs.rmSync(dir, { recursive: true, force: true })
      } catch {
        /* ignore */
      }
    },
  }
}

function bboxArgs(value) {
  if (!Array.isArray(value) || value.length !== 4 || value.some((v) => typeof v !== 'number')) {
    throw new Error('bbox 必须是 [x0,y0,x1,y1] 四个 0..1 的数字；裁剪前先用 source render 看原页')
  }
  if (!(value[0] >= 0 && value[0] < value[2] && value[2] <= 1 &&
        value[1] >= 0 && value[1] < value[3] && value[3] <= 1)) {
    throw new Error('bbox 必须满足 0<=x0<x1<=1 且 0<=y0<y1<=1')
  }
  return value.join(',')
}

const rootProperty = {
  type: 'string',
  description: '书籍工程根目录（必须由用户选择）。支持 Windows 路径、WSL Linux 路径或 \\\\wsl.localhost\\... 路径；' +
    '插件据此自动选择本机或 WSL 执行引擎。写入只发生在此目录内（export 的目标目录除外，它由用户显式指定）。',
}

const presentCall = (title) => (args) => ({
  card: 'generic',
  title,
  kind: 'execute',
  rawInput: args,
})

function renderSource(args, value) {
  const suffix = value.runner === 'wsl' ? `\nrunner=WSL (${value.root_display})` : ''
  if (args.action === 'page') {
    return clip(
      `第 ${value.page} 页（文本哈希 ${value.text_sha256}，尺寸 ${(value.size_pt || []).join(' x ')} pt，` +
      `旋转 ${value.rotation}，has_text=${value.has_text}）\n` +
      `${value.printed_guess ? `印刷页候选: ${value.printed_guess}\n` : ''}` +
      `\n${value.text}\n\n` +
      '注意：这是原页文本层；公式/扫描页仍须 render + read_image 核对。引文必须逐字来自此处。' + suffix,
    )
  }
  if (args.action === 'search') {
    const hits = (value.hits || []).map((hit) =>
      `- 第 ${hit.page} 页 ×${hit.count}: ${hit.snippet}`).join('\n')
    return clip(
      `检索“${value.query}”：命中 ${value.total_hits} 次，覆盖 ${value.matched_pages} 页 ` +
      `(共扫描 ${value.pages_scanned} 页)${value.truncated ? '，仅列出前若干页' : ''}.\n` +
      (hits || '- 零命中。零命中就是零命中：不得据此改写引文或猜页码。') + suffix,
    )
  }
  if (args.action === 'render' || args.action === 'crop') {
    return clip(
      `${args.action === 'crop' ? '裁剪' : '渲染'}完成：${value.relative_path}\n` +
      `页码 ${value.page}，DPI ${value.dpi}，像素 ${value.width}x${value.height}，` +
      `image_sha256=${value.sha256}，墨迹比例=${value.ink_ratio}\n` +
      `${value.instruction || '必须用 read_image 打开图像对照原页后再登记。'}` + suffix,
    )
  }
  return clip(`原书索引：${value.pages} 页，文本层 ${value.text_pages} 页。\n` +
    `PDF SHA-256: ${value.pdf?.sha256}\n` +
    `无文本层页: ${JSON.stringify((value.warnings || []).find((w) => w.code === 'NO_TEXT_LAYER')?.pages || [])}\n` +
    `索引: ${value.index}` + suffix)
}

function renderAudit(args, value) {
  if (args.action === 'record') {
    const fk = value.foreign_key_errors || []
    return clip(
      `已写入 ${value.written} 行 → ${value.path}（现有 ${value.rows_total} 行）。` +
      (fk.length ? `\n外键问题（需后续补齐对象）：\n${fk.slice(0, 8).map((e) => `- ${e.field}=${e.value} 不存在`).join('\n')}` : ''),
    )
  }
  if (args.action === 'query') {
    return clip(`台账 ${value.kind}：共 ${value.total} 行${value.truncated ? '（已截断）' : ''}。\n${pretty(value.rows)}`)
  }
  if (args.action === 'verify') {
    return clip(
      `引文回验：verified=${value.verified} method=${value.method} page=${value.page} score=${value.score}\n` +
      `片段: ${value.snippet || '(none)'}\n${value.message || ''}`,
    )
  }
  return clip(`已登记 waiver：${pretty(value.waiver)}`)
}

function renderCheck(args, value) {
  const suffix = value.runner === 'wsl' ? `\nrunner=WSL root=${value.root_display}` : ''
  if (args.action === 'run') {
    const findings = (value.findings || []).map((finding) =>
      `- [${finding.severity}] ${finding.rule} ${finding.file || ''}:${finding.line || 0} ${finding.message}`)
    return clip(
      `机械检查：${value.summary.errors} errors / ${value.summary.warnings} warnings / ` +
      `${value.summary.waived} waived；报告 ${value.report}\n` +
      `文件 ${value.stats.files}，label ${value.stats.labels}，引用 ${value.stats.refs}，` +
      `图 ${value.stats.figures}，最终 PDF ${value.stats.final_pdf_pages ?? '未生成'} 页\n` +
      (findings.length ? findings.slice(0, 40).join('\n') : '无 findings。') +
      (value.findings_total > 40 ? `\n……共 ${value.findings_total} 条，完整见报告。` : '') + suffix,
    )
  }
  if (args.action === 'gate') {
    const blockers = (value.blockers || []).map((blocker) =>
      `- ${blocker.code}: ${blocker.message}`)
    return clip(
      `${value.statement}\n阻断 ${value.blocker_count} 项，警告 ${value.warning_count} 项。\n` +
      (blockers.length ? blockers.slice(0, 40).join('\n') : '') +
      (value.blockers_total > 40 ? `\n……共 ${value.blockers_total} 项。` : '') +
      (value.next_actions?.length ? `\n下一步:\n${value.next_actions.map((x) => `- ${x}`).join('\n')}` : '') +
      suffix,
    )
  }
  if (args.action === 'seal') {
    return clip(`已冻结 ${value.build_inputs} 个构建输入；seal=${value.seal_id}；manifest=${value.manifest}` + suffix)
  }
  if (args.action === 'links') {
    return clip(
      `链接解析：supported=${value.supported}，${value.link_count} 条链接，` +
      `${value.unresolved_count} 条未解析，${Object.keys(value.by_dest || {}).length} 个目的地。\n` +
      (value.supported ? '可用于核对 xrefs 的跳转证据。' : '该 PDF 链接结构无法解析：跳转应记 BLOCKED，不能判 PASS。') + suffix,
    )
  }
  if (args.action === 'pdf_info') {
    return clip(
      `最终 PDF：${value.exists ? '存在' : '缺失'}，${value.pages ?? '?'} 页，` +
      `未解析标记 ${(value.placeholders || []).length} 条，` +
      `日志错误 ${value.log?.error_count ?? '未找到日志'}，警告 ${value.log?.warning_count ?? 0}。` + suffix,
    )
  }
  if (args.action === 'pdf_render') {
    return clip(
      `已渲染最终 PDF 第 ${value.page} 页 → ${value.relative_path}（${value.width}x${value.height}）。\n` +
      `${value.instruction}` + suffix,
    )
  }
  if (args.action === 'template') {
    const profile = value.profile || {}
    return clip(
      `模板内省：valid=${profile.valid}，环境 ${Object.keys(profile.environments || {}).length} 个，` +
      `计数器 ${Object.keys(profile.counters || {}).length} 个，隐藏模式=${profile.main_tex?.hide_env_content}。\n` +
      `类: ${profile.class?.path} (${profile.class?.version || 'no version'})\n` +
      `样式: ${profile.style?.path}\n` +
      `缺失环境: ${JSON.stringify(profile.missing_required || [])}\n` +
      `缺失 crefname: ${JSON.stringify(profile.missing_crefnames || [])}\n` +
      `findings: ${(value.findings || []).length} 条` + suffix,
    )
  }
  if (args.action === 'build') {
    return clip(
      `构建完成：${value.passes} 轮，${value.pages} 页，PDF SHA-256=${value.pdf_sha256}\n` +
      `日志错误 ${value.log_errors}，警告 ${value.log_warnings}；记录 ${value.summary}。\n` +
      `注意：构建成功后仍须重跑 check、逐页渲染、seal、gate。` + suffix,
    )
  }
  if (args.action === 'export') {
    return clip(
      `已导出到用户选择的文件夹：${value.dest}\nSHA-256=${value.sha256}，gate seal=${value.gate_seal_id}` + suffix,
    )
  }
  return clip(pretty(value))
}

function renderInit(value) {
  return clip(
    `工程已初始化：${value.root_display || value.root}\n` +
    `runner=${value.runner}；模板 ${value.template_profile}；模式 ${value.mode}\n` +
    `模板目录: ${value.template_dir}\n样式目录: ${value.styles_dir}\n` +
    `输出目录（用户选择）: ${value.output_dir || '未指定（交付前再选）'}\n` +
    `复制模板资产: ${JSON.stringify(value.figure_assets || [])}\n` +
    (value.missing_template?.length ? `模板缺失: ${value.missing_template.join('; ')}\n` : '') +
    `check.py=${value.check_py}\n台账 ${value.ledgers.length} 个；要求矩阵 ${value.requirements} 行。\n` +
    `原书索引：${value.source_index ? `${value.source_index.pages} 页` : '未建立'}\n` +
    `下一步:\n${(value.next_actions || []).map((x) => `- ${x}`).join('\n')}`,
  )
}

const textBlock = (text) => [{ type: 'text', text }]

function definition({ name, description, parameters, execute, render, presentTitle, safe }) {
  return {
    name,
    description,
    parameters,
    timeoutMs: 1800000,
    output: {
      schema: { type: 'object' },
      render: (args, value) => {
        const rendered = render(args, value)
        return Array.isArray(rendered) ? rendered : textBlock(String(rendered ?? ''))
      },
    },
    isConcurrencySafe: safe,
    presentCall: presentCall(presentTitle),
    execute,
  }
}

export function registerTools(ctx, { pkgDir, settings }) {
  const targetFor = (exec, requested) => detectTarget(settings, requested, sessionCwd(ctx, exec))

  ctx.tools.register(definition({
    name: 'texbook_init',
    description:
      'Scaffold a PDF→Chinese-LaTeX book project at a folder THE USER CHOSE: elegantbook v4.5 main.tex ' +
      '(real Template/Styles relative paths, \\HideEnvContentfalse, cover/logo assets), 14 audit ledgers, ' +
      'the 89-row requirements matrix, a runnable check.py, and the source index. Automatically runs in WSL ' +
      'when root is a \\\\wsl.localhost\\ or Linux path. mode=complete (v14 proofs+remarks) or faithful (v13). ' +
      'Never invents a project location: root is required.',
    parameters: {
      type: 'object',
      additionalProperties: false,
      required: ['root'],
      properties: {
        root: rootProperty,
        source_pdf: {
          type: 'string',
          description: '原书 PDF 路径；相对路径按 root 解析。支持 Windows 与 WSL 路径。',
        },
        mode: {
          type: 'string',
          enum: ['complete', 'faithful'],
          description: 'complete=v14（默认，补全证明与教学注解）；faithful=v13（只忠实重构）。',
        },
        template_profile: {
          type: 'string',
          enum: ['elegantbook', 'custom'],
          description: 'elegantbook（默认，读取真实 cls/sty）；custom（其它类/模板）。',
        },
        template_dir: {
          type: 'string',
          description: 'Template 目录；省略时按规范布局取 root/../../Template。',
        },
        styles_dir: {
          type: 'string',
          description: 'Styles 目录；省略时按规范布局取 root/../../Styles。',
        },
        output_dir: {
          type: 'string',
          description: '用户选择的最终 PDF 输出文件夹（可稍后在 export 时再指定）。',
        },
        documentclass: {
          type: 'string',
          description: '仅 custom 模板：写入最简 main.tex 的 documentclass 行。',
        },
        force: { type: 'boolean', description: '已存在工程时显式重置台账与骨架（谨慎）。' },
      },
    },
    presentTitle: 'Initialize PDF→LaTeX project',
    safe: () => false,
    render: (_args, value) => textBlock(renderInit(value)),
    async execute(args, exec) {
      const target = targetFor(exec, args.root)
      const argv = ['init', '--root', target.nativeRoot]
      if (args.source_pdf) {
        argv.push('--source', modePath(target, args.source_pdf))
      }
      argv.push('--mode', args.mode === 'faithful' ? 'faithful' : 'complete')
      argv.push('--template-profile',
        args.template_profile === 'custom' ? 'custom' : 'elegantbook')
      if (args.template_dir) argv.push('--template-dir', modePath(target, args.template_dir))
      if (args.styles_dir) argv.push('--styles-dir', modePath(target, args.styles_dir))
      if (args.output_dir) argv.push('--output-dir', modePath(target, args.output_dir))
      if (args.documentclass) argv.push('--documentclass', args.documentclass)
      if (args.force) argv.push('--force')
      argv.push('--assets-dir', modePath(target, path.join(pkgDir, 'assets')))
      return callEngine({ ctx, exec, pkgDir, settings, target, argv,
        timeoutMs: 900000, isInit: true })
    },
  }))

  ctx.tools.register(definition({
    name: 'texbook_source',
    description:
      'DETERMINISTIC access to the ORIGINAL PDF. Use this before quoting anything. ' +
      'actions: index (page inventory + per-page text hashes), page (exact extracted text of one physical page), ' +
      'search (only real normalized hits), render (page PNG for read_image), crop (figure PNG by fractional bbox). ' +
      'Never invent page numbers, excerpts or symbols from memory; zero search hits means zero hits.',
    parameters: {
      type: 'object',
      additionalProperties: false,
      required: ['action'],
      properties: {
        action: {
          type: 'string',
          enum: ['index', 'page', 'search', 'render', 'crop'],
          description: '原书访问动作。',
        },
        root: rootProperty,
        page: { type: 'integer', description: 'PDF 物理页码（从 1 起），用于 page/render/crop。' },
        query: { type: 'string', description: 'search 的检索词（规范化后至少 2 字符）。' },
        bbox: {
          type: 'array',
          items: { type: 'number' },
          description: 'crop 的 [x0,y0,x1,y1]，页面分数（0..1，左上角起算）。',
        },
        dpi: { type: 'integer', description: '渲染/裁剪 DPI；默认页面 200、图 300。' },
        out: { type: 'string', description: '输出路径（相对 root）；默认写入 audit/evidence 或 image/。' },
        max_results: { type: 'integer', description: 'search 最多返回的页数，默认 30。' },
        context: { type: 'integer', description: 'search 片段两侧字符数，默认 70。' },
        force: { type: 'boolean', description: 'index 是否强制重建。' },
      },
    },
    presentTitle: 'Read original PDF',
    safe: (args) => args.action === 'page' || args.action === 'search',
    render: renderSource,
    async execute(args, exec) {
      const target = targetFor(exec, args.root)
      const argv = ['source', args.action, '--root', target.nativeRoot]
      if (args.action === 'index' && args.force) argv.push('--force')
      if (args.action === 'page' || args.action === 'render' || args.action === 'crop') {
        if (!Number.isInteger(args.page) || args.page < 1) {
          throw new Error('该 action 需要 page（>=1 的物理页码）')
        }
        argv.push('--page', String(args.page))
      }
      if (args.action === 'search') {
        if (typeof args.query !== 'string' || args.query.trim() === '') {
          throw new Error('search 需要非空 query')
        }
        argv.push('--query', args.query)
        if (Number.isInteger(args.max_results)) argv.push('--max', String(args.max_results))
        if (Number.isInteger(args.context)) argv.push('--context', String(args.context))
      }
      if (args.action === 'crop') argv.push('--bbox', bboxArgs(args.bbox))
      if ((args.action === 'render' || args.action === 'crop') && Number.isInteger(args.dpi)) {
        argv.push('--dpi', String(args.dpi))
      }
      if ((args.action === 'render' || args.action === 'crop') && args.out) {
        argv.push('--out', modePath(target, args.out))
      }
      return callEngine({ ctx, exec, pkgDir, settings, target, argv, timeoutMs: 900000 })
    },
  }))

  ctx.tools.register(definition({
    name: 'texbook_audit',
    description:
      'Write and verify audit ledgers. record validates every required field, status, foreign key and — crucially — ' +
      're-verifies each source excerpt against the real extracted text of its claimed physical page. ' +
      'Fabricated or paraphrased quotes are rejected with QUOTE_NOT_FOUND and nothing is written. ' +
      'actions: record / query / verify / waive.',
    parameters: {
      type: 'object',
      additionalProperties: false,
      required: ['action'],
      properties: {
        action: {
          type: 'string',
          enum: ['record', 'query', 'verify', 'waive'],
          description: '台账动作。',
        },
        root: rootProperty,
        kind: {
          type: 'string',
          enum: LEDGER_KINDS,
          description: 'record/query 的台账类型。',
        },
        row: {
          type: 'object',
          additionalProperties: true,
          description: '单行记录字段对象。',
        },
        rows: {
          type: 'array',
          items: { type: 'object', additionalProperties: true },
          description: '批量记录；任一行失败则整批不写。',
        },
        replace: { type: 'boolean', description: '主键已存在时替换（保留审计轨迹）。' },
        filters: {
          type: 'array',
          items: { type: 'string' },
          description: 'query 过滤条件，如 "status=FAIL" 或 "physical_page=12"。',
        },
        statuses: {
          type: 'array',
          items: { type: 'string' },
          description: 'query 按状态过滤。',
        },
        limit: { type: 'integer', description: 'query 返回行数上限，默认 200。' },
        quote: { type: 'string', description: 'verify 的待验证原文。' },
        page: { type: 'integer', description: 'verify 的物理页；省略则全书搜索。' },
        rule: { type: 'string', description: 'waive 的规则 ID（如 MATH-007）。' },
        file: { type: 'string', description: 'waive 的文件路径。' },
        line: { type: 'string', description: 'waive 的行号。' },
        reason: { type: 'string', description: 'waive 的具体理由（至少 12 字符）。' },
      },
    },
    presentTitle: 'Record verified audit evidence',
    safe: (args) => args.action === 'query' || args.action === 'verify',
    render: renderAudit,
    async execute(args, exec) {
      const target = targetFor(exec, args.root)
      if (args.action === 'record') {
        if (!args.kind) throw new Error('record 需要 kind')
        const rows = Array.isArray(args.rows) ? args.rows : (args.row ? [args.row] : [])
        if (rows.length === 0) throw new Error('record 需要 row 或 rows')
        const temp = tempRowsFile(rows)
        try {
          const rowsPath = target.mode === 'wsl' ? toWslPath(temp.file) : temp.file
          const argv = ['audit', 'record', '--root', target.nativeRoot, '--kind', args.kind,
            '--rows', `@${rowsPath}`]
          if (args.replace) argv.push('--replace')
          return await callEngine({ ctx, exec, pkgDir, settings, target, argv, timeoutMs: 900000 })
        } finally {
          temp.cleanup()
        }
      }
      if (args.action === 'query') {
        if (!args.kind) throw new Error('query 需要 kind')
        const argv = ['audit', 'query', '--root', target.nativeRoot, '--kind', args.kind]
        for (const filter of args.filters || []) argv.push('--filter', String(filter))
        for (const status of args.statuses || []) argv.push('--status', String(status))
        if (Number.isInteger(args.limit)) argv.push('--limit', String(args.limit))
        return callEngine({ ctx, exec, pkgDir, settings, target, argv, timeoutMs: 300000 })
      }
      if (args.action === 'verify') {
        if (typeof args.quote !== 'string' || args.quote.trim() === '') {
          throw new Error('verify 需要非空 quote')
        }
        const argv = ['audit', 'verify', '--root', target.nativeRoot, '--quote', args.quote]
        if (Number.isInteger(args.page)) argv.push('--page', String(args.page))
        return callEngine({ ctx, exec, pkgDir, settings, target, argv, timeoutMs: 300000 })
      }
      if (!args.rule || !args.reason) throw new Error('waive 需要 rule 与 reason')
      const argv = ['audit', 'waive', '--root', target.nativeRoot, '--rule', args.rule,
        '--reason', args.reason]
      if (args.file) argv.push('--file', args.file)
      if (args.line != null) argv.push('--line', String(args.line))
      return callEngine({ ctx, exec, pkgDir, settings, target, argv, timeoutMs: 300000 })
    },
  }))

  ctx.tools.register(definition({
    name: 'texbook_check',
    description:
      'Mechanical checks, real template introspection, actual XeLaTeX/Biber build, input sealing, gate and export. ' +
      'actions: run (lint → audit/check-report.json), template (read real cls/sty environments and counters), ' +
      'build (xelatex+biber and audit/build-summary.txt), seal (freeze hashes), gate (ONLY authority for claiming ' +
      'completion), links, pdf_info, pdf_render, status, export (copy the gated PDF to the folder the user chose).',
    parameters: {
      type: 'object',
      additionalProperties: false,
      required: ['action'],
      properties: {
        action: {
          type: 'string',
          enum: ['run', 'template', 'build', 'seal', 'gate', 'links',
                 'pdf_info', 'pdf_render', 'status', 'export'],
          description: '检查/构建/封存/门槛/导出动作。',
        },
        root: rootProperty,
        page: { type: 'integer', description: 'pdf_render 的最终 PDF 页码。' },
        dpi: { type: 'integer', description: 'pdf_render 的 DPI，默认 200。' },
        out: { type: 'string', description: 'pdf_render 输出路径（相对 root）。' },
        clean: { type: 'boolean', description: 'build 前清理辅助文件并删除旧 PDF（最终验收建议 true）。' },
        passes: { type: 'integer', description: 'build 的 XeLaTeX 轮数，默认 3。' },
        dest: {
          type: 'string',
          description: 'export 的目标文件夹（由用户选择）。省略时用 init 记录的 output_dir。',
        },
        name: { type: 'string', description: 'export 的文件名；省略时取 main.tex 的标题。' },
        overwrite: { type: 'boolean', description: 'export 目标已存在时是否覆盖。' },
      },
    },
    presentTitle: 'Check / build / seal / gate / export',
    safe: (args) => args.action === 'status' || args.action === 'pdf_info' ||
      args.action === 'links' || args.action === 'template',
    render: renderCheck,
    async execute(args, exec) {
      const target = targetFor(exec, args.root)
      const map = {
        run: ['check'],
        template: ['template'],
        build: ['build'],
        seal: ['seal'],
        gate: ['gate'],
        links: ['links'],
        pdf_info: ['pdf', 'info'],
        pdf_render: ['pdf', 'render'],
        status: ['status'],
        export: ['export'],
      }
      const head = map[args.action]
      if (!head) throw new Error(`未知 action: ${args.action}`)
      const argv = [...head, '--root', target.nativeRoot]
      if (args.action === 'pdf_render') {
        if (!Number.isInteger(args.page) || args.page < 1) throw new Error('pdf_render 需要 page')
        argv.push('--page', String(args.page))
        if (Number.isInteger(args.dpi)) argv.push('--dpi', String(args.dpi))
        if (args.out) argv.push('--out', modePath(target, args.out))
      }
      if (args.action === 'build') {
        if (args.clean) argv.push('--clean')
        if (Number.isInteger(args.passes)) argv.push('--passes', String(args.passes))
      }
      if (args.action === 'export') {
        if (args.dest) argv.push('--dest', modePath(target, args.dest))
        if (args.name) argv.push('--name', args.name)
        if (args.overwrite) argv.push('--overwrite')
      }
      return callEngine({ ctx, exec, pkgDir, settings, target, argv, timeoutMs: 1800000 })
    },
  }))
}
