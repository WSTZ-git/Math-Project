# Lean–LaTeX Note Sync：设计与实现

## 1. 目标

本插件把「LaTeX 数学笔记 → Lean 形式化 → 回写 LaTeX」拆成四个可独立核对的动作：

1. 从真实 `.tex` 文本解析数学环境与行号（`leannote_scan`）；
2. 把每个环境映射到 Lean 声明并验证来源（`leannote_ledger`）；
3. 真实运行 Lean 构建、`#print axioms`、`sorry` 统计（`leannote_check`）；
4. 从 Lean 的具名 `have` 步骤生成 LaTeX 证明骨架并对照台账（`leannote_sync`）。

设计原则：**确定性、可回验、失败即不写**。插件不判断数学证明是否正确，也不替模型
“猜”笔记内容；它只把真实文本、真实文件、真实进程结果变成结构化 JSON 与可阻断的状态。

## 2. 目录与文件

| 路径 | 作用 |
|---|---|
| `index.js` | Host 插件入口：`name = 'lean-note-sync'`，`inject = ['tools','skills']`，`apply(ctx, config)` |
| `lib/tools.js` | 4 个 `leannote_*` 工具的定义、JSON Schema、`render`、`presentTitle`、`safe` |
| `lib/engine.js` | 单次 spawn Python 引擎并解析唯一 JSON 对象 |
| `lib/python.js` | 本机 Python 发现（`LEANNOTE_PYTHON` / DSH 捆绑运行时 / PATH） |
| `lib/runner.js` | Windows/WSL/UNC 路径转换与执行目标选择 |
| `lib/skill.js` | 注册 `lean-note-formalization` 技能 |
| `assets/leannote.py` | 纯标准库 Python 引擎（全部确定性逻辑） |
| `skills/lean-note-formalization/SKILL.md` | 执行契约：六条铁律、工作流、拒绝处理 |
| `locale/zh.json`、`locale/en.json` | Plugin Manager 的标题、说明、详情文档路径 |
| `icon.svg` | 原创图标 |
| `docs/DETAIL.md` | 本文件 |

## 3. 配置

```yaml
- insert:
    - id: lean-note-sync
      name: '@local/dsh-lean-note-sync'
      config:
        runner: auto          # auto | local | wsl
        wslDistro: Ubuntu
        wslPython: python3
        enableSkill: true
```

- `auto`：根据 `root` 是 Linux/UNC 路径还是 Windows 路径选择 WSL 或本机；
- `wsl`：强制在 WSL 内执行（本工作区的标准用法）；
- `local`：只在本机执行（需要 Windows 侧 Python 与 Lean 工具链）。
- `pythonPath` 可通过同名列覆盖 Python 解释器；本机模式下也可用 `LEANNOTE_PYTHON`。

插件不安装自身、不修改 profile；安装由用户在 Plugin Manager 中完成。

## 4. 引擎协议

每个命令只向 stdout 打印**一个** JSON 对象；诊断写 stderr。命令：

```text
leannote.py scan   --note PATH [--root DIR] [--action scan|labels]
leannote.py ledger --action init|record|query|verify|status --root DIR --module NAME ...
leannote.py check  --action sorry|build|axioms|gate|status --root DIR ...
leannote.py sync   --action steps|latex|diff --root DIR --file PATH ...
```

JS 层在 WSL 模式下执行：

```text
wsl.exe -d <distro> --cd <root> -- <wslPython> <plugin>/assets/leannote.py ...
```

因此引擎与 `lake` 都在 WSL 内运行；本机模式下直接 spawn Python。

## 5. `leannote_scan`：真实 LaTeX 文本解析

### 5.1 算法

1. **剥离注释**：逐行扫描 `%`，跳过 `\%`；`verbatim` 环境不剥；注释字符替换为空格，
   保持字符偏移与换行不变。因此后续行号与原文完全一致。
2. **环境栈**：用 `\\(begin|end)\s*\{env\}` 逐 token 扫描；`\begin` 入栈，`\end` 找栈中
   最近的同名项；中间的未闭合环境记 `UNCLOSED_ENV`；找不到同名项记 `UNMATCHED_END`。
   文件结束时栈中剩余项全部记 `UNCLOSED_ENV`。
3. **数学环境**：`definition/theorem/proposition/lemma/corollary/remark/example/examples/`
   `axiom/postulate/claim/conjecture/note/assumption/conclusion/property/exercise/problem`
   以及带 `*` 的变体计为陈述环境；`proof` 单独记录并挂接到前一个陈述环境。
4. **label**：在环境原文（含 `\begin` 行）内用 `\label{...}` 提取全部 label；第一个为
   `label`，全部为 `labels`。同一 label 出现多次记重复。
5. **proof 挂接**：只允许“环境结束后仅剩空白/注释，紧接着 proof”或“proof 嵌套在该
   环境内”两种挂接；其余 proof 记为孤立，不猜测归属。

### 5.2 输出

`counts` 同时给出陈述环境数与 proof 数：

- `environments`：陈述环境数（不含 proof）；
- `proofs` / `proofs_attached` / `proofs_orphan`；
- `by_type`：按 `definition/theorem/...` 分类；
- `labeled` / `unlabeled` / `duplicate_labels` / `mismatches`。

每个环境含 `type`、`label`、`labels`、`begin_line`、`end_line`、`statement`、
`has_proof`、`proof_begin_line`、`proof_end_line`。`statement` 是环境体的真实原文，
只裁掉首尾空白，不重写公式或中文。

### 5.3 已避免的误判

- 注释掉的 `% \begin{figure}` 不计数；
- `align`/`enumerate`/`document` 等排版环境不进入陈述环境列表，但参与栈配对；
- `proof` 在 `remark` 之后时仍能正确挂接到 `remark`；
- 多个 `\label` 的环境保留全部 label；
- 行号使用剥离注释后的原文偏移，和编辑器行号一致。

### 5.4 限制

- 不展开宏：由 `\newcommand` 展开后才出现的环境不会被识别；
- 不解析 `\input`/`\subfile` 的跨文件环境；一次只扫描一个 `.tex`；
- `verbatim` 之外的特殊 catcode 未处理；
- 解析是确定性的，但“这个环境是否真的是定理”仍由作者判断，工具只按环境名分类。

## 6. `leannote_ledger`：可回验台账

### 6.1 路径与格式

固定路径：`<lean_root>/MathNote/<module>/FORMALIZATION.json`。UTF-8、缩进 2、行尾换行。
写入使用同目录临时文件 + `os.replace`，避免半截文件。

顶层字段：

```json
{
  "schema": "leannote.formalization",
  "version": 1,
  "module": "MeasureTheory",
  "chapter": "Chapter1",
  "note": "/abs/path/section-02.tex",
  "note_sha256": "...",
  "lean_root": "/abs/path/Lean Project",
  "created_at": "...",
  "updated_at": "...",
  "scan_counts": { "...": "..." },
  "environments": [
    {
      "latex_label": "theorem:ch01-迹",
      "latex_labels": ["theorem:ch01-迹"],
      "latex_type": "theorem",
      "line_start": 104,
      "line_end": 110,
      "lean_decl": "",
      "lean_file": "",
      "status": "pending",
      "steps": [],
      "issue": "",
      "verified": false,
      "has_proof": true,
      "proof_line_start": 111,
      "proof_line_end": 113
    }
  ]
}
```

无 label 的环境写入 `latex_label: ""`、`status: "blocked"`、`issue: "MISSING_LABEL..."`；
不会用行号伪造 label。多 label 环境登记第一个 label，全部 label 存入 `latex_labels`。

### 6.2 `record` 的三重验证

写入前必须同时满足：

1. `lean_file` 存在，且位于 Lean 工程根内；
2. 文件中确有 `theorem|lemma|def|inductive|structure` 声明该名字。匹配支持：
   - 短名（`IsSemialgebra`）；
   - 全限定名（`LeanProject.MeasureNotes.IsSemialgebra`）；
   - 带点短名（`IsAlgebra.inter_mem`）及其末段；
   - 解析器跟踪 `namespace ... end` 计算全名，跳过注释/字符串中的伪声明。
3. 该声明前 **40 行**内存在 `/-- ... -/` docstring，且 docstring 满足：
   - 包含该环境的 `\label{}`，**或**
   - 含 `LaTeX:`（或 `LaTeX：`/`LaTeX 第`/`LaTeX lines`）且含该环境真实行号范围内的至少一个行号（起止行或正文行均可）。

任一不满足：返回 `verified: false`、`written: false`、`reasons[]`，**不修改台账**。
成功后才写 `lean_decl`、`lean_file`、`status: "verified"`、`verified: true`、
`verified_at`、声明行与 docstring 行。

### 6.3 `verify` 与 `status`

- `verify` 对每个已登记行重新做上述验证；失败行改为 `failed` 并写 `last_error`，
  返回 `checked/passed/failed/failures`。
- `query`/`status` 返回 `coverage`：总数、已登记、已验证、待登记、失败/阻塞、
  按 status/type 分类、百分比。
- `STATUS.md` 每次 init/record/verify 后重新生成；`README.md` 仅在不存在时生成草稿，
  避免覆盖模块自己的说明。

## 7. `leannote_check`：真实进程，不伪造

### 7.1 `sorry`

- 先剥离 Lean 注释（`--`、可嵌套 `/- ... -/`）与字符串字面量，保留换行；
- 再按行统计 `\bsorry\b`、`\badmit\b`；
- 自定义 `axiom` 只统计真正的 `axiom` 声明行（`^\s*axiom`，允许 `private/protected` 与
  `@[...]` 属性）；
- 输出计数、命中文件:行、原文片段；`clean` 需要三者全 0。
- 注释中的 `sorry` 不计；字符串中的 `sorry` 不计。

### 7.2 `build`

- `module`：真实运行 `lake build <module>`；
- `file`：真实运行 `lake env lean <file>`；
- 命令通过 `bash -lc` 执行，确保 WSL 登录环境能找到 `lake`；
- 返回真实退出码、耗时、stdout/stderr 尾部、`ok`、`timed_out`、`sorry` 警告数；
- 超时或非零退出码一律 `ok: false`，不得当作通过。

### 7.3 `axioms`

1. 先真实运行 `lake build <module>`，避免 `lake env lean` 读到旧 olean 而误报
   `unknown constant` 或旧公理；
2. 生成 `<root>/.leannote_tmp/axioms_<hash>.lean`：
   ```lean
   import <module>

   #print axioms <decl>
   ```
3. 真实运行 `lake env lean <temp>`；
4. 解析 `'...' depends on axioms: [...]` 或 `does not depend on any axioms`；
5. 标记 `standard_only = 集合 ⊆ {propext, Classical.choice, Quot.sound}`，
   额外公理列在 `unexpected_axioms`，`sorryAx` 单独标记；
6. 无论成功失败，删除临时文件与空目录。

### 7.4 `gate`

四道检查：

| 检查 | 通过条件 |
|---|---|
| `ledger` | 台账非空；每个环境都有 `lean_decl` 且 `verified` |
| `sorry` | 目标文件/模块目录的 `sorry` 数为 0 |
| `build` | `lake build <module>` 或 `lake env lean <file>` 退出码 0 |
| `axioms` | 若提供 `decl`：`#print axioms` 只含三条标准公理的子集；未提供则 `skip` |

`passed = ledger && sorry && build && axioms`。失败时返回 `blockers` 与逐项 `checks`；
`gate` 不读取缓存，也不复用上一次构建结果。

### 7.5 `status`

读台账 + 统计目标模块目录的 `sorry`，返回覆盖率、状态分类与问题清单；不运行 build。

## 8. `leannote_sync`

- `steps`：找到声明的 `:= by` 块，按缩进解析具名 `have`；每个 `have` 的 `statement`
  是从该行到下一个同级/更外层 `have` 前的真实文本；`note_lines` 来自紧邻的
  `-- LaTeX 第 A–B 行：...` 注释。
- `latex`：只生成 `proof` 环境骨架：每个步骤一个
  `\textbf{Step n}（对应 Lean \texttt{name}，LaTeX 第 A--B 行）：` 加占位说明；
  不写文件，不把 Lean 代码当证明。
- `diff`：按 `<latex_type>_<sanitized label>` 或台账里的 `lean_decl` 匹配实际声明，
  列出缺失/多余；辅助引理会出现在“多余”中，需人工确认。

限制：只识别 `:= by` 块内的**具名** `have`；宏生成的步骤、`where` 辅助定义、
同一行 `:= by have ...` 不会被展开或猜测。

## 9. 安全与写入边界

- 台账写入只发生在 `<lean_root>/MathNote/<module>/`；
- `record`/`verify` 读取的 Lean 文件必须位于 `<lean_root>` 内；
- `sync latex` 不写文件；
- `axioms` 临时文件位于 `<lean_root>/.leannote_tmp/`，运行后删除；
- 插件不安装自身，不修改 profile，不运行 `plugin_manager`。

## 10. 本地测试（实际执行记录）

> 以下命令在 `AI Tools/Lean-LaTeX Note Sync Plugin/plugin/` 下执行；详细输出见交付报告。

```bash
# 1. JS 语法
node --check index.js
node --check lib/tools.js
node --check lib/engine.js
node --check lib/runner.js
node --check lib/python.js
node --check lib/skill.js

# 2. 引擎扫描 §1.2
python3 assets/leannote.py scan \
  --note '/home/sk2063/Math Project/LaTeX Project/MathNote/Measure Theory and Nonlinear Evolution Equations/contents/Chapter-01/section-02.tex' \
  --root '/home/sk2063/Math Project/Lean Project'

# 3. 台账夹具（/tmp，不触碰真实工程）
python3 assets/leannote.py ledger --action init --root /tmp/leannote-fixture --module Demo \
  --note /tmp/leannote-fixture/Note/demo.tex --chapter Chapter1
python3 assets/leannote.py ledger --action record --root /tmp/leannote-fixture --module Demo \
  --label 'theorem:demo-main' --decl theorem_demo_main --file MathNote/Demo/Basic.lean
python3 assets/leannote.py ledger --action verify --root /tmp/leannote-fixture --module Demo
python3 assets/leannote.py check --action sorry --root /tmp/leannote-fixture \
  --file MathNote/Demo/Basic.lean
```

实测结果：

- 扫描 §1.2：测试期间该文件被并发改写。22:44 快照（295 行）为 **19 个陈述环境**
  （`definition 8`、`theorem 5`、`proposition 4`、`remark 2`）与 9 个 proof；22:46 后
  （331 行）为 **20 个陈述环境**（`8/5/4/3`）与 9 个 proof。两次快照都无重复 label、
  无 `\begin/\end` 不配对；无 label 数分别为 3 与 4。扫描器不硬编码数量，总是按运行时
  的真实文件返回。用户任务描述中的“definition 5、theorem 4、proposition 3、remark 3”
  与这两次真实快照均不完全一致，已在交付报告中标明。
- 夹具台账：4 行（definition 1、theorem 2、remark 1），2 行成功 record，2 行被拒；
  `verify` 检查 2 行、通过 2、失败 0。
- 夹具 sorry：`sorry=1`、`admit=1`、`axiom=1`，`clean=false`，命中行 23/26/28。
- 真实 Lean 构建夹具：`lake build Demo` 退出码 0；`#print axioms` 对 `use_propext` 检出
  `propext`、对 `use_choice` 检出 `Classical.choice`，`standard_only=true`；gate 在完整台账上 `passed=true`，
  在 `use_my_axiom` 上因 `myAxiom` 失败为 `false`。

## 11. 已知限制与未完成项

- **未安装插件、未改 profile、未运行 `plugin_manager`**（按任务要求）。
- 未在真实 Lean 工程上运行全量 `lake build`（会触发 mathlib 构建，耗时且可能改动
  `.lake`）；构建能力在 `/tmp/leanbuild` 的最小 Lake 工程上真实验证过。
- 扫描器不展开宏、不跨文件；只按环境名分类，不判断数学类型是否恰当。
- `record` 只认 `/-- ... -/` docstring（不认 `/-! ... -/` 模块文档）；
  若声明前 40 行内有另一个声明，会跳过更早的 docstring。
- `diff` 的“多余声明”包含辅助引理，需要人工区分。
- `gate` 的 `sorry` 项按任务口径只要求 `sorry=0`；`admit`/自定义 `axiom` 会在同一项的
  计数里显示，但不会单独阻断 gate。若项目要求更严格，应在 `leannote_check action=sorry`
  中先确认三者全 0，或在 `SKILL.md` 的流程里加人工门槛。
- `sync steps` 不解析 `where` 辅助块、不展开宏、不处理同一行 `:= by have ...`。
