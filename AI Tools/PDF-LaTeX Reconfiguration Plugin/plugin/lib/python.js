import { spawnSync } from 'node:child_process'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'

let cached = null

function tryPython(command, prefix = []) {
  try {
    const probe = spawnSync(
      command,
      [...prefix, '-c', 'import sys; print(sys.version_info[0] * 10 + sys.version_info[1])'],
      { encoding: 'utf8', timeout: 15000, windowsHide: true, stdio: ['ignore', 'pipe', 'pipe'] },
    )
    if (probe.status !== 0) return null
    const version = Number.parseInt(String(probe.stdout || '').trim(), 10)
    if (!Number.isFinite(version) || version < 38) return null
    return { command, prefix, version, label: [command, ...prefix].join(' ') }
  } catch {
    return null
  }
}

function candidates(settings) {
  const list = []
  const push = (command, prefix = []) => {
    if (typeof command === 'string' && command.trim() !== '') list.push([command.trim(), prefix])
  }
  push(settings.pythonPath)
  push(process.env.PDFBOOK_PYTHON)
  push(process.env.DSH_PYTHON)
  const dshHome = process.env.DSH_HOME
  if (dshHome) {
    push(path.join(dshHome, 'dsh-runtimes', 'dsh-primary-runtime', 'dependencies', 'python', 'python.exe'))
  }
  // The host process may not inherit DSH_HOME; discover the bundled runtime
  // under the user profile so local mode works out of the box.
  const home = process.env.USERPROFILE || os.homedir()
  const runtimes = path.join(home, '.dsh', 'dsh-runtimes')
  try {
    for (const name of fs.readdirSync(runtimes)) {
      push(path.join(runtimes, name, 'dependencies', 'python', 'python.exe'))
    }
  } catch {
    /* no bundled runtime; fall through to PATH */
  }
  push(path.join(home, '.dsh', 'dsh-runtimes', 'dsh-primary-runtime', 'dependencies', 'python', 'python.exe'))
  if (process.platform === 'win32') {
    push('python')
    push('python3')
    push('py', ['-3'])
  } else {
    push('python3')
    push('python')
  }
  return list
}

/**
 * Resolve a Python >= 3.8 interpreter once per plugin activation.
 * The PDF access / ledger engine is a Python program; without an interpreter the
 * tools must fail loudly (BLOCKED), never silently pretend to have checked.
 */
export function resolvePython(settings) {
  if (cached) return cached
  for (const [command, prefix] of candidates(settings)) {
    if (command.includes(path.sep) && !fs.existsSync(command)) continue
    const found = tryPython(command, prefix)
    if (found) {
      cached = found
      return cached
    }
  }
  throw new Error(
    'Python 3.8+ not found. Install Python, or set the plugin config `pythonPath` ' +
    '(or the PDFBOOK_PYTHON environment variable) to the interpreter executable. ' +
    'The texbook tools cannot verify anything without it — report BLOCKED, do not guess.',
  )
}
