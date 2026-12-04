import assert from 'node:assert/strict'
import fs from 'node:fs'
import path from 'node:path'
import { fileURLToPath } from 'node:url'
import { registerSkill } from '../plugin/lib/skill.js'
import { registerTools } from '../plugin/lib/tools.js'

const MASTER = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..')
const PLUGIN = path.join(MASTER, 'plugin')
const PYTHON = process.env.PDFBOOK_PYTHON ||
  'C:\\Users\\32063\\.dsh\\dsh-runtimes\\dsh-primary-runtime\\dependencies\\python\\python.exe'

const tools = new Map()
const skills = []
const ctx = {
  get(name) {
    return name === 'workingDirectory' ? { get: () => process.cwd() } : undefined
  },
  tools: {
    register(definition) {
      tools.set(definition.name, definition)
      return () => tools.delete(definition.name)
    },
  },
  skills: {
    register(skill) {
      skills.push(skill)
      return () => {}
    },
  },
}

registerTools(ctx, {
  pkgDir: PLUGIN,
  settings: {
    pythonPath: PYTHON,
    defaultDpi: 200,
    enableSkill: true,
    runner: 'auto',
    wslDistro: 'Ubuntu',
    wslPython: 'python3',
  },
})
registerSkill(ctx, { pkgDir: PLUGIN })

const failures = []
function check(condition, label, detail = '') {
  if (condition) {
    console.log(`PASS  ${label}`)
    return
  }
  failures.push(`${label} :: ${detail}`)
  console.log(`FAIL  ${label}  ${detail}`)
}

check(skills.length === 1, 'skill registered')
check(skills[0]?.name === 'pdf-latex-rebuild', 'skill name')
check((skills[0]?.content?.length || 0) > 40000, 'skill carries full spec', String(skills[0]?.content?.length))
check(skills[0]?.resourceBase?.kind === 'directory', 'skill resource base')
check(tools.size === 4, 'four tools registered', [...tools.keys()].join(','))
for (const name of ['texbook_init', 'texbook_source', 'texbook_audit', 'texbook_check']) {
  check(tools.has(name), `tool ${name}`)
  check(Boolean(tools.get(name)?.output?.render), `${name} has render`)
  check(tools.get(name)?.parameters?.type === 'object', `${name} schema object`)
}

const exec = { agent: null, signal: new AbortController().signal }
const linuxRoot = '/mnt/c/Users/32063/Desktop/PDF-LaTeX重构插件/work/elegantbook-probe/MathNote/plugin-wsl-test'
const windowsRoot = 'C:\\Users\\32063\\Desktop\\PDF-LaTeX重构插件\\work\\elegantbook-probe\\MathNote\\plugin-wsl-test'
const linuxSource = '/mnt/c/Users/32063/Desktop/PDF-LaTeX重构插件/tests/fixtures/source-book.pdf'

if (fs.existsSync(windowsRoot)) fs.rmSync(windowsRoot, { recursive: true, force: true })

console.log('\n== WSL init ==')
const init = await tools.get('texbook_init').execute({
  root: linuxRoot,
  source_pdf: linuxSource,
  mode: 'complete',
  template_profile: 'elegantbook',
}, exec)
check(init.runner === 'wsl', 'init uses WSL runner', init.runner)
check(init.ok === true, 'init ok')
check(init.template_profile === 'elegantbook', 'elegantbook profile')
check((init.figure_assets || []).length === 3, 'template assets copied', JSON.stringify(init.figure_assets))
check(fs.existsSync(path.join(windowsRoot, 'main.tex')), 'main.tex created')

console.log('\n== WSL template introspection ==')
const template = await tools.get('texbook_check').execute({ action: 'template', root: linuxRoot }, exec)
check(template.profile?.valid === true, 'template valid')
check(Object.keys(template.profile?.environments || {}).length >= 10, 'template environments parsed')
check(template.profile?.main_tex?.hide_env_content === false, 'hide mode false')
check(template.profile?.crefnames?.theorem?.singular === '定理', 'existing crefname theorem')

console.log('\n== WSL build ==')
const build = await tools.get('texbook_check').execute({ action: 'build', root: linuxRoot, clean: true }, exec)
check(build.ok === true && (build.pages || 0) >= 1, 'build produced PDF', JSON.stringify({ pages: build.pages }))
check(build.log_errors === 0, 'build log has no errors', String(build.log_errors))
const summary = fs.readFileSync(path.join(windowsRoot, 'audit', 'build-summary.txt'), 'utf8')
check(summary.includes('pdf_sha256='), 'build summary records PDF hash')

console.log('\n== WSL source access and quote verification ==')
const page = await tools.get('texbook_source').execute({ action: 'page', root: linuxRoot, page: 1 }, exec)
check((page.text || '').includes('compact'), 'page text is real', (page.text || '').slice(0, 60))
const verify = await tools.get('texbook_audit').execute({
  action: 'verify',
  root: linuxRoot,
  quote: 'every open cover of K admits a finite subcover',
  page: 1,
}, exec)
check(verify.verified === true, 'quote verifies', JSON.stringify(verify))
const fake = await tools.get('texbook_audit').execute({
  action: 'verify',
  root: linuxRoot,
  quote: 'every open cover admits a countable subcover',
  page: 1,
}, exec)
check(fake.verified === false, 'fabricated quote rejected')

console.log('\n== WSL ledger record (temp rows file crosses the boundary) ==')
const record = await tools.get('texbook_audit').execute({
  action: 'record',
  kind: 'coverage',
  root: linuxRoot,
  rows: [{
    page: '1',
    page_type: 'content',
    content_summary: 'smoke test page',
    status: 'PASS',
  }],
}, exec)
check(record.ok === true && record.written === 1, 'WSL record writes one row',
  JSON.stringify(record))
const query = await tools.get('texbook_audit').execute({
  action: 'query',
  kind: 'coverage',
  root: linuxRoot,
}, exec)
check(query.total === 1, 'WSL query reads the row', JSON.stringify(query))

console.log('\n== export blocked before gate ==')
let exportBlocked = false
try {
  await tools.get('texbook_check').execute({ action: 'export', root: linuxRoot, dest: '/tmp' }, exec)
} catch (error) {
  exportBlocked = String(error.message || '').includes('EXPORT_BLOCKED')
}
check(exportBlocked, 'export requires a passing gate')

console.log('\n== WSL mechanical check runs ==')
const run = await tools.get('texbook_check').execute({ action: 'run', root: linuxRoot }, exec)
check(run.ok === true, 'check returned a report')
check(run.summary.errors > 0, 'empty project has expected blocking findings', String(run.summary.errors))
check(fs.existsSync(path.join(windowsRoot, 'audit', 'check-report.json')), 'check report written')

if (failures.length) {
  console.log(`\nRESULT: FAIL (${failures.length})`)
  for (const failure of failures) console.log(' - ' + failure)
  process.exit(1)
}
console.log('\nRESULT: PASS')
