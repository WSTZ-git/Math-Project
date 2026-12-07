import fs from 'node:fs'
import path from 'node:path'
import { runEngine } from './engine.js'
import { resolvePython } from './python.js'
import { detectTarget, modePath, toWslPath } from './runner.js'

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
  for (const reason of details.reasons || []) {
    lines.push(`- [${reason.code || 'REASON'}] ${reason.message || pretty(reason)}`)
  }
  for (const problem of details.problems || []) {
    lines.push(`- [${problem.code || 'PROBLEM'}] ${problem.message || pretty(problem)}`)
  }
  if (Array.isArray(details.failures)) {
    for (const failure of details.failures.slice(0, 8)) {
      lines.push(`- ${failure.label || failure.latex_label || '?'}: ${(failure.reasons || [])
        .map((r) => r.message).join('；')}`)
    }
  }
  if (Array.isArray(details.tail) && details.tail.length) {
    lines.push(`日志尾部:\n${details.tail.slice(-12).join('\n')}`)
  }
  const error = new Error(`${parsed.code || 'ENGINE_ERROR'}: ${parsed.error || '引擎返回失败'}` +
    (lines.length ? `\n${lines.join('\n')}` : ''))
  error.code = parsed.code
  error.details = details
  return error
}

function buildInvocation({ settings, target, pkgDir, argv }) {
  const enginePath = path.join(pkgDir, 'assets', 'leannote.py')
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
        '--cd', target.nativeRoot,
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


async function callEngine({ ctx, exec, pkgDir, settings, target, argv, timeoutMs }) {
  const invocation = buildInvocation({ settings, target, pkgDir, argv })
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
      `leannote 引擎未返回 JSON（exit ${result.code ?? 'null'}, runner=${target.mode}）。` +
      (stderr ? `\n${stderr.slice(0, 2000)}` : '\n标准错误为空；请检查 Python 环境与 assets/leannote.py。'),
    )
  }
  // `ok:false` with a code/error is an engine-protocol failure (bad input,
  // missing ledger, ...). A real build/axioms command that exited non-zero is
  // a legitimate result: return it so the render shows the actual exit code.
  if (result.parsed.ok === false && (result.parsed.code || result.parsed.error)) {
    throw engineError(result.parsed)
  }
  const value = result.parsed
  if (value && typeof value === 'object' && !Array.isArray(value)) {
    value.runner = target.mode
    value.root_display = target.displayRoot
    if (target.mode === 'wsl') value.root_native = target.nativeRoot
  }
  return value
}

function assertRoot(target) {
  if (!fs.existsSync(target.displayRoot)) {
    throw new Error(`目录不存在: ${target.displayRoot}（请确认 root 是已存在的 Lean 工程或笔记目录）`)
  }
}

const rootProperty = {
  type: 'string',
  description: 'Lean 工程根目录（必需，通常为 WSL 里的 Lean Project）。支持 Linux 路径、' +
    '\\\\wsl.localhost\\... 或 Windows 路径；插件据此自动选择本机或 WSL 执行引擎。',
}

const noteProperty = {
  type: 'string',
  description: 'LaTeX 笔记 .tex 路径。可为绝对路径、WSL 路径、\\\\wsl.localhost\\... 路径；' +
    '相对路径按 root 解析。',
}

const presentCall = (title) => (args) => ({
  card: 'generic',
  title,
  kind: 'execute',
  rawInput: args,
})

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

function typeCounts(byType) {
  const entries = Object.entries(byType || {}).sort((a, b) => a[0].localeCompare(b[0]))
  return entries.map(([type, count]) => `${type} ${count}`).join('、') || '无'
}

function coverageLine(coverage) {
  if (!coverage) return '覆盖率: 无台账'
  return `总数 ${coverage.total}；已登记 ${coverage.registered}；已验证 ${coverage.verified}；` +
    `待登记 ${coverage.pending}；失败/阻塞 ${coverage.failed_or_blocked}`
}

function ledgerTable(rows, limit = 80) {
  if (!Array.isArray(rows) || rows.length === 0) return '（台账为空）'
  const head = '| # | label | 类型 | 行号 | Lean 声明 | 状态 |\n|---|---|---|---|---|---|'
  const body = rows.slice(0, limit).map((row, index) =>
    `| ${index + 1} | ${row.latex_label || '(无 label)'} | ${row.latex_type || ''} | ` +
    `${row.line_start ?? '?'}-${row.line_end ?? '?'} | ${row.lean_decl || '—'} | ${row.status || ''} |`)
  const more = rows.length > limit ? `\n……另有 ${rows.length - limit} 行未显示（用 query 查看）。` : ''
  return `${head}\n${body.join('\n')}${more}`
}

function renderScan(args, value) {
  if (args.action === 'labels') {
    const lines = (value.labels || []).map((entry) =>
      `- 第 ${entry.line} 行 ${entry.label}` +
      (entry.environment_type ? `（${entry.environment_type}，环境起于第 ${entry.environment_begin_line} 行）` : '（环境外）'))
    return clip(
      `笔记 ${value.note}（${value.lines} 行）：共 ${value.count} 个 \\label` +
      (value.duplicates?.length ? `；重复 ${value.duplicates.length} 个` : '；无重复') + '\n' +
      (lines.length ? lines.join('\n') : '（没有任何 \\label）'),
    )
  }
  const counts = value.counts || {}
  const envs = (value.environments || []).map((env) => {
    const label = env.label ? `\`${env.label}\`` : '（无 label）'
    const proof = env.has_proof
      ? `；proof 第 ${env.proof_begin_line}-${env.proof_end_line} 行`
      : '；无 proof'
    return `- ${env.type} 第 ${env.begin_line}-${env.end_line} 行 ${label}${proof}`
  })
  const problems = []
  for (const item of value.unlabeled || []) {
    problems.push(`- 无 label：${item.type} 第 ${item.begin_line}-${item.end_line} 行`)
  }
  for (const item of value.duplicates || []) {
    problems.push(`- 重复 label \`${item.label}\`：第 ${(item.lines || []).join('、')} 行`)
  }
  for (const item of value.mismatches || []) {
    problems.push(`- 环境不配对 [${item.code}] ${item.environment} 第 ${item.line} 行：${item.message}`)
  }
  return clip(
    `笔记 ${value.note}（${value.lines} 行）\n` +
    `陈述环境 ${counts.environments} 个（${typeCounts(counts.by_type)}）；` +
    `proof ${counts.proofs} 个（已挂接 ${counts.proofs_attached}，孤立 ${counts.proofs_orphan}）；` +
    `有 label ${counts.labeled}，无 label ${counts.unlabeled}；` +
    `重复 label ${counts.duplicate_labels}；不配对 ${counts.mismatches}。\n` +
    (envs.length ? `${envs.join('\n')}\n` : '') +
    (problems.length ? `\n需要处理：\n${problems.join('\n')}\n` : '\n未发现 label/配对问题。\n') +
    '注意：statement 原文、精确行号与 labels 全在 JSON 结果中；写 docstring 必须逐字使用这些真实文本。',
  )
}

function renderLedger(args, value) {
  if (args.action === 'init') {
    const counts = value.counts || {}
    return clip(
      `台账已初始化：${value.ledger}\n` +
      `笔记 ${value.note}；模块 ${value.module}；章 ${value.chapter || '(未指定)'}；` +
      `runner=${value.runner}\n` +
      `写入 ${counts.rows} 行（${typeCounts(counts.by_type)}）；无 label ${counts.unlabeled}；` +
      `重复 label ${counts.duplicate_labels}。\n` +
      `STATUS.md=${value.status_md}；README.md=${value.readme_md}` +
      (value.readme_written ? '（已生成草稿）' : '（已存在，未覆盖）') + '\n' +
      `下一步：为每个环境写 Lean 声明，docstring 抄录 label 与 LaTeX 行号，然后 record。`,
    )
  }
  if (args.action === 'record') {
    if (value.verified) {
      return clip(
        `已验证并写入台账：\`${value.row.latex_label}\` → \`${value.row.lean_decl}\`\n` +
        `文件 ${value.row.lean_file}；声明第 ${value.declaration_line} 行；` +
        `docstring 第 ${value.docstring_lines?.join('-') || '?'} 行。\n` +
        `${coverageLine(value.coverage)}`,
      )
    }
    const reasons = (value.reasons || []).map((reason) => `- [${reason.code}] ${reason.message}`)
    return clip(
      `未写入：\`${value.label}\` → \`${value.decl}\` 未通过验证。\n` +
      (reasons.length ? `${reasons.join('\n')}\n` : '') +
      (value.declaration_line ? `声明位置：${value.lean_file}:${value.declaration_line}\n` : '') +
      '台账没有被修改。修正 Lean 声明或 docstring 后重试；不得绕过该校验。',
    )
  }
  if (args.action === 'verify') {
    const failures = (value.failures || []).map((failure) =>
      `- \`${failure.latex_label}\` → \`${failure.lean_decl}\`：` +
      (failure.reasons || []).map((reason) => `[${reason.code}] ${reason.message}`).join('；'))
    return clip(
      `台账复核：检查 ${value.checked} 行；通过 ${value.passed}；失败 ${value.failed}。\n` +
      `${coverageLine(value.coverage)}\n` +
      (failures.length ? `失败清单：\n${failures.join('\n')}` : '所有已登记行均通过声明存在性与 docstring 校验。'),
    )
  }
  const rows = value.rows || []
  return clip(
    `台账 ${value.ledger}（${value.module}）\n` +
    `${coverageLine(value.coverage)}\n` +
    `按状态：${Object.entries(value.coverage?.by_status || {}).map(([k, v]) => `${k}=${v}`).join('、') || '无'}\n` +
    `${ledgerTable(rows)}\n` +
    (value.problems?.length ? `问题：\n${value.problems.map((x) => `- ${x}`).join('\n')}` : ''),
  )
}

function renderCheck(args, value) {
  if (args.action === 'sorry') {
    const hits = (value.hits || []).slice(0, 40).map((hit) =>
      `- ${hit.file}:${hit.line} [${hit.kind}] ${hit.text}`)
    return clip(
      `sorry 扫描：${value.target}\n` +
      `sorry=${value.counts.sorry}，admit=${value.counts.admit}，自定义 axiom=${value.counts.axiom}；` +
      `扫描 ${value.files_scanned} 个 .lean 文件。\n` +
      (hits.length ? `${hits.join('\n')}\n` : '零命中。\n') +
      (value.truncated ? '（仅显示前 40 条，完整命中在 JSON 中。）' : '') +
      `clean=${value.clean}（clean 需要三者全部为 0）`,
    )
  }
  if (args.action === 'build') {
    return clip(
      `真实构建：${value.command}\n` +
      `退出码 ${value.exit_code ?? 'null'}；耗时 ${value.elapsed_sec}s；ok=${value.ok}` +
      (value.timed_out ? '；已超时' : '') + '\n' +
      `sorry 警告 ${value.sorry_warnings}；日志 error 行 ${value.error_lines}\n` +
      (value.stderr_tail ? `stderr 尾部：\n${value.stderr_tail}\n` : '') +
      (value.stdout_tail ? `stdout 尾部：\n${value.stdout_tail}` : ''),
    )
  }
  if (args.action === 'axioms') {
    return clip(
      `#print axioms ${value.decl}（import ${value.import_module}）\n` +
      `退出码 ${value.exit_code ?? 'null'}；ok=${value.ok}；解析成功=${value.parsed}\n` +
      `公理：${(value.axioms || []).length ? value.axioms.join('、') : '无'}\n` +
      `只含三条标准公理：${value.standard_only}` +
      (value.unexpected_axioms?.length ? `；额外公理：${value.unexpected_axioms.join('、')}` : '') +
      (value.contains_sorry_ax ? '；检测到 sorryAx' : '') + '\n' +
      (value.stderr_tail ? `stderr 尾部：\n${value.stderr_tail}` : ''),
    )
  }
  if (args.action === 'gate') {
    const checks = (value.checks || []).map((check) =>
      `- [${check.status}] ${check.name}: ${check.summary}`)
    return clip(
      `${value.passed ? 'GATE PASSED（四项检查全部通过）' : 'GATE FAILED（不得声称完成）'}\n` +
      `模块 ${value.module}；台账 ${value.ledger}\n` +
      `${checks.join('\n')}\n` +
      (value.blockers?.length ? `阻断项：\n${value.blockers.map((x) => `- ${x}`).join('\n')}\n` : '') +
      (value.warnings?.length ? `警告：\n${value.warnings.map((x) => `- ${x}`).join('\n')}` : ''),
    )
  }
  return clip(
    `状态：模块 ${value.module}\n` +
    `${coverageLine(value.coverage)}\n` +
    `sorry=${value.sorry?.counts?.sorry ?? '?'}，admit=${value.sorry?.counts?.admit ?? '?'}，` +
    `axiom=${value.sorry?.counts?.axiom ?? '?'}（目标 ${value.sorry?.target || '?'}）\n` +
    `按状态：${Object.entries(value.coverage?.by_status || {}).map(([k, v]) => `${k}=${v}`).join('、') || '无'}\n` +
    `${ledgerTable(value.rows || [])}\n` +
    (value.problems?.length ? `问题：\n${value.problems.map((x) => `- ${x}`).join('\n')}` : ''),
  )
}

function renderSync(args, value) {
  if (args.action === 'steps') {
    const steps = (value.steps || []).map((step) =>
      `- Step ${step.index}: \`${step.name}\`（Lean 第 ${step.line}-${step.end_line} 行）；` +
      (step.note_lines
        ? `LaTeX 第 ${step.note_lines.start}-${step.note_lines.end} 行：${step.note_lines.text}`
        : '未标注 LaTeX 行号'))
    return clip(
      `声明 ${value.decl}（${value.file}:${value.decl_line}），:= by 起于第 ${value.by_line} 行。\n` +
      (steps.length ? steps.join('\n') : '未找到具名 have。') +
      '\n注意：steps 只解析真实文本；嵌套 have 使用缩进判断，宏生成的步骤不可见。',
    )
  }
  if (args.action === 'latex') {
    return clip(value.latex || '（未生成 LaTeX）')
  }
  const missing = (value.missing || []).map((item) =>
    `- \`${item.latex_label}\`：期望声明 \`${item.expected_decl}\` 不在文件中`)
  const extra = (value.extra || []).map((item) =>
    `- \`${item.name}\`（${item.kind}，第 ${item.line} 行）`)
  return clip(
    `台账↔Lean 对照：${value.file}\n` +
    `台账中归属该文件的环境 ${value.ledger_rows} 行；匹配 ${value.matched_count}；缺失 ${value.missing.length}；` +
    `多余声明 ${value.extra.length}。\n` +
    (missing.length ? `缺失：\n${missing.join('\n')}\n` : '') +
    (extra.length ? `多余（可能是辅助引理，需人工确认）：\n${extra.join('\n')}` : ''),
  )
}

export function registerTools(ctx, { pkgDir, settings }) {
  const targetFor = (exec, requested) => detectTarget(settings, requested, sessionCwd(ctx, exec))

  ctx.tools.register(definition({
    name: 'leannote_scan',
    description:
      '确定性地解析一个 LaTeX 数学笔记文件，只做真实文本解析，不猜测。' +
      'action=scan 返回所有陈述环境（definition/theorem/proposition/lemma/corollary/remark/example/examples 等）的 ' +
      'type、label（环境内第一个及全部 \\label）、begin_line/end_line、statement 原文、' +
      'has_proof 与 proof 行号；同时报告无 label、重复 label、\\begin/\\end 不配对。' +
      'action=labels 只列 \\label 清单。注释会被剥离，环境嵌套用栈配对。',
    parameters: {
      type: 'object',
      additionalProperties: false,
      required: ['note'],
      properties: {
        note: noteProperty,
        root: {
          type: 'string',
          description: '可选：相对路径 note 的解析基准（通常是 Lean 工程根或工作区根）。' +
            '省略时按当前会话工作目录解析。',
        },
        action: {
          type: 'string',
          enum: ['scan', 'labels'],
          description: 'scan（默认）解析全部数学环境；labels 只列标签清单。',
        },
      },
    },
    presentTitle: '扫描 LaTeX 笔记环境',
    safe: () => true,
    render: renderScan,
    async execute(args, exec) {
      if (typeof args.note !== 'string' || args.note.trim() === '') throw new Error('scan 需要 note（.tex 路径）')
      const target = targetFor(exec, args.root)
      if (args.root) assertRoot(target)
      const argv = ['scan', '--note', modePath(target, args.note), '--root', target.nativeRoot,
        '--action', args.action === 'labels' ? 'labels' : 'scan']
      return callEngine({ ctx, exec, pkgDir, settings, target, argv, timeoutMs: 300000 })
    },
  }))

  ctx.tools.register(definition({
    name: 'leannote_ledger',
    description:
      '维护 Lean 工程中的形式化台账 <lean_root>/MathNote/<module>/FORMALIZATION.json。' +
      'init：解析 note 的每个环境写入一行，并生成 STATUS.md 与 README.md 草稿；' +
      'record：写入/更新 <latex_label> → <lean_decl>，并强制验证 lean_file 存在、文件中确有 ' +
      'theorem/lemma/def/inductive/structure 声明、声明前 40 行内的 /-- ... -/ docstring 含该 label ' +
      '或 LaTeX: 与行号；任一不满足则 verified=false 且不写台账；' +
      'query/status：返回台账行与覆盖率；verify：重新检查所有已登记行并更新状态。',
    parameters: {
      type: 'object',
      additionalProperties: false,
      required: ['root', 'module', 'action'],
      properties: {
        root: rootProperty,
        module: {
          type: 'string',
          description: 'Lean 模块目录名（如 MeasureTheory），台账路径为 MathNote/<module>/FORMALIZATION.json。',
        },
        action: {
          type: 'string',
          enum: ['init', 'record', 'query', 'verify', 'status'],
          description: 'init=建台账；record=登记/更新一行；query=查行；verify=回验全部；status=覆盖率状态。',
        },
        note: noteProperty,
        chapter: {
          type: 'string',
          description: 'init 时的章名（如 Chapter1），只写入台账元数据与 STATUS.md。',
        },
        label: {
          type: 'string',
          description: 'record 的笔记 label（必须已存在于台账）；query 时作为精确过滤条件。',
        },
        decl: {
          type: 'string',
          description: 'record 的 Lean 声明名（可写短名或全限定名）；verify 不使用此参数。',
        },
        file: {
          type: 'string',
          description: 'record 的 Lean 文件路径（相对 root 或绝对路径）；省略时使用该行已有的 lean_file。',
        },
        steps: {
          type: 'array',
          items: { type: 'string' },
          description: '该环境对应的笔记步骤/Lean have 名称清单，record 时写入 steps 字段。',
        },
        issue: {
          type: 'string',
          description: '该行需要记录的问题或说明；record 时写入 issue 字段。',
        },
        status: {
          type: 'string',
          description: 'query 的状态过滤（如 verified/pending/failed/blocked）。',
        },
        limit: { type: 'integer', description: 'query 返回行数上限，默认 200。' },
        force: {
          type: 'boolean',
          description: 'init 时若台账已存在则覆盖（谨慎；默认拒绝覆盖）。',
        },
      },
    },
    presentTitle: '维护形式化台账',
    safe: (args) => args.action === 'query' || args.action === 'status',
    render: renderLedger,
    async execute(args, exec) {
      if (!args.module) throw new Error('ledger 需要 module（如 MeasureTheory）')
      const target = targetFor(exec, args.root)
      assertRoot(target)
      const argv = ['ledger', '--action', args.action, '--root', target.nativeRoot, '--module', args.module]
      if (args.action === 'init') {
        if (!args.note) throw new Error('init 需要 note（.tex 路径）')
        argv.push('--note', modePath(target, args.note))
        if (args.chapter) argv.push('--chapter', args.chapter)
        if (args.force) argv.push('--force')
      }
      if (args.action === 'record') {
        if (!args.label) throw new Error('record 需要 label')
        if (!args.decl) throw new Error('record 需要 decl')
        argv.push('--label', args.label, '--decl', args.decl)
        if (args.file) argv.push('--file', modePath(target, args.file))
        if (Array.isArray(args.steps) && args.steps.length) {
          argv.push('--steps', JSON.stringify(args.steps.map((step) => String(step))))
        }
        if (typeof args.issue === 'string' && args.issue !== '') argv.push('--issue', args.issue)
      }
      if (args.action === 'query') {
        if (args.label) argv.push('--label', args.label)
        if (args.status) argv.push('--status', args.status)
        if (Number.isInteger(args.limit)) argv.push('--limit', String(args.limit))
      }
      return callEngine({ ctx, exec, pkgDir, settings, target, argv, timeoutMs: 300000 })
    },
  }))

  ctx.tools.register(definition({
    name: 'leannote_check',
    description:
      '对 Lean 工程做真实检查，绝不伪造结果。sorry：剥离注释与字符串后统计 \\bsorry\\b、\\badmit\\b 与自定义 axiom ' +
      '并列出命中行；build：在 WSL 中真实运行 lake build <module>（或 lake env lean <file>），返回退出码与日志尾部；' +
      'axioms：生成临时 #print axioms 文件并用 lake env lean 运行，解析公理并标记是否只含 ' +
      'propext/Classical.choice/Quot.sound；gate：仅当台账全部登记且 verified、目标文件 sorry=0、' +
      'build 退出码 0、且（若提供 decl）公理只含三条标准公理时 passed=true；status：读台账并统计 sorry 进度。',
    parameters: {
      type: 'object',
      additionalProperties: false,
      required: ['root', 'action'],
      properties: {
        root: rootProperty,
        action: {
          type: 'string',
          enum: ['sorry', 'build', 'axioms', 'gate', 'status'],
          description: 'sorry=统计占位；build=真实构建；axioms=查公理；gate=完成门槛；status=进度。',
        },
        file: {
          type: 'string',
          description: '目标 Lean 文件（相对 root 或绝对路径）；build 时单独用 lake env lean 检查，' +
            'sorry/gate 时作为统计范围。',
        },
        module: {
          type: 'string',
          description: 'Lean 模块名（如 MathNote.MeasureTheory.Ch01.Basic 或 MeasureTheory）；build 用它，' +
            'gate/status 用它定位台账。',
        },
        decl: {
          type: 'string',
          description: 'axioms/gate 要检查的声明名（可短名或全限定名）；gate 中省略则跳过公理检查。',
        },
        timeout_sec: {
          type: 'integer',
          description: 'build/axioms 的真实命令超时秒数，默认 1200，上限 3600。',
        },
      },
    },
    presentTitle: '检查 Lean 构建与公理',
    safe: (args) => args.action === 'sorry' || args.action === 'status',
    render: renderCheck,
    async execute(args, exec) {
      const target = targetFor(exec, args.root)
      assertRoot(target)
      const argv = ['check', '--action', args.action, '--root', target.nativeRoot]
      if (args.file) argv.push('--file', modePath(target, args.file))
      if (args.module) argv.push('--module', args.module)
      if (args.decl) argv.push('--decl', args.decl)
      if (Number.isInteger(args.timeout_sec)) argv.push('--timeout', String(args.timeout_sec))
      if (args.action === 'build' && !args.module && !args.file) {
        throw new Error('build 需要 module 或 file')
      }
      if (args.action === 'axioms' && !args.decl) throw new Error('axioms 需要 decl')
      if ((args.action === 'gate' || args.action === 'status') && !args.module) {
        throw new Error(`${args.action} 需要 module（用于定位 FORMALIZATION.json）`)
      }
      const timeoutMs = args.action === 'build' || args.action === 'axioms' || args.action === 'gate'
        ? 1800000 : 300000
      return callEngine({ ctx, exec, pkgDir, settings, target, argv, timeoutMs })
    },
  }))

  ctx.tools.register(definition({
    name: 'leannote_sync',
    description:
      '“Lean 证明 → LaTeX 笔记”的辅助，只读解析，不写文件。steps：解析声明 := by 块内所有具名 have（含缩进层级）' +
      '与紧邻的 -- LaTeX 第 A–B 行：... 注释，按出现顺序返回 {name,line,note_lines,statement}；' +
      'latex：把这些步骤生成 proof 环境骨架（每个步骤一个 \\textbf{Step n} + 占位说明）并输出文本，不写文件；' +
      'diff：对比台账中该文件的环境清单与 Lean 文件实际声明，列出缺失/多余。',
    parameters: {
      type: 'object',
      additionalProperties: false,
      required: ['root', 'action'],
      properties: {
        root: rootProperty,
        action: {
          type: 'string',
          enum: ['steps', 'latex', 'diff'],
          description: 'steps=列具名 have；latex=生成 proof 骨架；diff=对照台账与文件声明。',
        },
        file: {
          type: 'string',
          description: 'Lean 文件（相对 root 或绝对路径）。steps/latex/diff 都需要。',
        },
        decl: {
          type: 'string',
          description: 'steps/latex 的 Lean 声明名（短名或全限定名）。',
        },
        module: {
          type: 'string',
          description: 'diff 可显式指定台账模块；省略时从 file 的 MathNote/<module>/ 路径推导。',
        },
      },
    },
    presentTitle: '同步 Lean 证明到 LaTeX',
    safe: () => true,
    render: renderSync,
    async execute(args, exec) {
      const target = targetFor(exec, args.root)
      assertRoot(target)
      if (!args.file) throw new Error(`${args.action} 需要 file（Lean 文件）`)
      if ((args.action === 'steps' || args.action === 'latex') && !args.decl) {
        throw new Error(`${args.action} 需要 decl（Lean 声明名）`)
      }
      const argv = ['sync', '--action', args.action, '--root', target.nativeRoot,
        '--file', modePath(target, args.file)]
      if (args.decl) argv.push('--decl', args.decl)
      if (args.module) argv.push('--module', args.module)
      return callEngine({ ctx, exec, pkgDir, settings, target, argv, timeoutMs: 300000 })
    },
  }))
}
