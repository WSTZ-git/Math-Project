import path from 'node:path'
import { fileURLToPath } from 'node:url'
import { registerSkill } from './lib/skill.js'
import { registerTools } from './lib/tools.js'

export const name = 'lean-note-sync'
export const inject = ['tools', 'skills']

/**
 * Mount the Lean–LaTeX note sync toolkit:
 * four `leannote_*` tools plus the `lean-note-formalization` skill.
 */
export function apply(ctx, config = {}) {
  const pkgDir = path.dirname(fileURLToPath(import.meta.url))
  const settings = {
    pythonPath: typeof config.pythonPath === 'string' ? config.pythonPath : '',
    enableSkill: config.enableSkill !== false,
    runner: ['auto', 'local', 'wsl'].includes(config.runner) ? config.runner : 'auto',
    wslDistro: typeof config.wslDistro === 'string' && config.wslDistro.trim()
      ? config.wslDistro.trim() : 'Ubuntu',
    wslPython: typeof config.wslPython === 'string' && config.wslPython.trim()
      ? config.wslPython.trim() : 'python3',
  }
  registerTools(ctx, { pkgDir, settings })
  if (settings.enableSkill) {
    registerSkill(ctx, { pkgDir })
  }
}
