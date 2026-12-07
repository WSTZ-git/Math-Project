import fs from 'node:fs'
import path from 'node:path'

const DESCRIPTION =
  '把 LaTeX 数学笔记的每个环境对应到一个 Lean 声明：确定性扫描环境、维护可回验的 FORMALIZATION.json 台账、' +
  '真实运行 lake build / #print axioms / sorry 统计，并把 Lean 的具名 have 步骤同步回 LaTeX 证明。'

const WHEN_TO_USE =
  '需要把笔记中的定义、定理、命题、引理、注记逐个形式化，核对陈述与行号、逐步对应证明步骤、' +
  '检查 sorry/公理/构建，或在 Lean 证明完成后回写 LaTeX 笔记时使用。'

/**
 * Register the runtime skill that carries the Lean–LaTeX note formalization
 * workflow and the plugin's verification contract.
 */
export function registerSkill(ctx, { pkgDir }) {
  const skillDir = path.join(pkgDir, 'skills', 'lean-note-formalization')
  const skillFile = path.join(skillDir, 'SKILL.md')
  const content = fs.readFileSync(skillFile, 'utf8')
  return ctx.skills.register({
    name: 'lean-note-formalization',
    description: DESCRIPTION,
    whenToUse: WHEN_TO_USE,
    source: 'bundled',
    content,
    resourceBase: { kind: 'directory', path: skillDir },
  })
}
