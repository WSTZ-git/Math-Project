import fs from 'node:fs'
import path from 'node:path'

const DESCRIPTION =
  '把数学教材 PDF 按 v13/v14 规范重构为中文 LaTeX 图书：先读原页，逐条回验引文，登记审计台账，' +
  '运行机械检查、冻结输入并执行完成门槛（gate）。'

const WHEN_TO_USE =
  '需要整书翻译与语义重构、补全证明/习题解答、生成教学注解、核对交叉引用与图表、' +
  '或要求逐页来源证据与最终验收时使用。'

/**
 * Register the runtime skill that carries the full v14 specification and the
 * plugin's operating contract. Its references stay on disk under the package.
 */
export function registerSkill(ctx, { pkgDir }) {
  const skillDir = path.join(pkgDir, 'skills', 'pdf-latex-rebuild')
  const skillFile = path.join(skillDir, 'SKILL.md')
  const content = fs.readFileSync(skillFile, 'utf8')
  return ctx.skills.register({
    name: 'pdf-latex-rebuild',
    description: DESCRIPTION,
    whenToUse: WHEN_TO_USE,
    source: 'bundled',
    content,
    resourceBase: { kind: 'directory', path: skillDir },
  })
}
