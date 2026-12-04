# 更新记录

## 1.1.0 — 2026-11-27（记号修订）

- 定义关系记号统一为 `:=`，不再使用 `\triangleq`。
  - `src/v13-baseline.txt`、`src/v14-complete.txt` 已修改。
  - `plugin/skills/pdf-latex-rebuild/references/spec-v13.md`、`spec-v14.md`、`SKILL.md` 已重新生成。
  - `engine/check.py` 的 R3-16 要求改为「定义关系用 :=」。
- `plugin/assets/check.py` 与 `plugin/assets/BUILD_INFO.json` 已重新生成。
- 修正常用 AI 提示词文件中的两处示例笔误（该文件不在本包内）：行内公式定界符写作 `$...$`；`align` 示例补全 `\end{align*}` / `\end{align}`。
- 新增包内文档：`README.md`、`INSTALL-FOR-AGENTS.md`、`MANIFEST.json`、`SHA256SUMS`。

## 1.1.0 — 初始版本

- 四个工具：`texbook_init`、`texbook_source`、`texbook_audit`、`texbook_check`。
- 技能：`pdf-latex-rebuild`（v13 忠实基线 / v14 全证明补全与教学注解）。
- 引文逐字回验、页码与文本哈希绑定、模板内省、真实 XeLaTeX + Biber 构建、封存、gate、受门槛保护的导出。
- 端到端、负向与 WSL 冒烟测试。

## v15 叙述与定义完备性（2026-11）

- 新增 `plugin/skills/pdf-latex-rebuild/references/spec-v15-narrative.md`：规定删除章间过渡句与动机铺陈；定义六项完备性检查（对象类型、定义域与值域、量词与顺序、全部假设、符号来源、退化情形）；禁止前向引用；全书第一章固定为「记号与约定」；命题证明不得跳步；行内公式禁止带上下限的大运算符；`remark` 只写条件作用、退化情形与前后文接口。
- `SKILL.md` 在「口径修订」块后加入 v15 指引，优先级高于 v13 忠实基线与 v14 教学注解（仅限文风与叙述结构；数学内容不得改动）。
- 验收：生成后对正文执行禁用词与 `\sum\limits` 类机械检索，须零命中。
