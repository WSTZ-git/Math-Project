# Lean–LaTeX 笔记形式化：执行契约

本技能把「LaTeX 数学笔记 → Lean 形式化 → 回写 LaTeX」变成可核对、可回验、可阻断的流程。
它服务于 `Lean Project/AGENTS.md` 的硬性要求：每个笔记环境恰好一个 Lean 声明；陈述逐字对应；
证明的每个步骤对应一个具名 `have`；必须真实编译；禁止 `sorry`、`admit`、自定义 `axiom`；
只有 `leannote_check action=gate` 返回 `passed: true` 才能说完成。

> 本文件是执行契约，不替代 `Lean Project/AGENTS.md`。两者冲突时，以用户当前指令和
> `Lean Project/AGENTS.md` 为准；本契约只规定**如何用插件工具执行**这些要求。

## 0. 六条铁律

1. **不猜笔记内容。** 任何环境、label、行号、原文，必须先由 `leannote_scan` 从真实 `.tex`
   文件读出；不得凭上下文记忆填写行号或补造环境。
2. **一个环境恰好一个 Lean 声明。** 不得两个笔记环境共用一个声明，也不得把一个环境拆成
   多个没有合取关系的声明。声明名按 `theorem_<label>` / `proposition_<label>` /
   `definition_<label>` 等约定（label 去掉 `:` 与非法字符）。
3. **docstring 必须有来源。** 声明前 40 行内的 `/-- ... -/` docstring 必须包含该环境的
   `\label{}`，或 `LaTeX:` 加该环境真实行号范围内的行号（起止行或正文行均可）；并逐字抄录笔记原文，逐项列出
   假设、结论、量词顺序与常数依赖的对应。
4. **每个笔记步骤对应一个具名 `have`。** 笔记的 `\textbf{Step}`、编号条目、分情形分支
   都要有对应步骤；`leannote_sync action=steps` 只解析真实存在的具名 `have`，不会替你
   编造步骤。
5. **必须真实执行。** `leannote_check action=build` 真实运行 `lake build` 或
   `lake env lean`；`axioms` 真实运行 `#print axioms`；`sorry` 只统计剥离注释后的真实
   文本。**不得伪造构建结果、退出码、公理清单或 sorry 数。**
6. **gate 是唯一完成权威。** 台账、sorry、build、axioms 四项全过才 `passed: true`；
   任何一项失败都不得声称完成，也不得手改 `FORMALIZATION.json` 的 `verified` 或
   `STATUS.md` 的统计数字来绕过。
7. **「由定理 X 得结论 Y」而 X 的陈述与 Y 不完全一致时，必须把这一步写成推论。**
   典型：定理只给局部收敛（$W^{k,p}_{\mathrm{loc}}$、紧子集一致收敛），结论要整体收敛；
   定理要求 $U=\mathbb R^n$ 或 $\partial U$ 光滑，结论要用于一般开集；定理给「存在某个」，
   结论用「对任给」。这些都要在笔记里新增 `\begin{corollary}` 环境并给完整证明，再在原处
   引用它。**禁止**一句「由定理 X，存在……使得……」直接给出比 X 强的结论。
8. **笔记里不得出现说明性元话语。** 不许写「原来是怎么写的」「原证明有错误」
   「本命题的假设只有……没有……」「正确的依据是……」「这是要修的」「旧版……」；
   不许在括号里塞纠正性旁白或反例来解释「为什么某假设不能省」（除非该反例本身就是笔记
   正式讨论的数学内容，带 `\label` 与完整论证）。**直接写成正确、完整、不跳步的陈述与
   证明**；需要说明某假设的作用时，用一句话点明它在证明中怎么用，而不是叙述「原本没有它」。
9. **笔记的书写格式（硬要求）。**
   - **陈述只写条件与结论**：不写括号内的解释、来历、「为什么这样假设」。结论能一句话说完就一句话说完，
     不要为「完整」把显然等价的两种表述并列成 (i)(ii)；只在不同论证确实不同时才分款。
   - **符号约定只在首次定义新符号时写**；常见记号（`\fint`、`D^\alpha`、`B(x,r)`、`\operatorname{spt}` 等）不再重复说明。
   - **证明分步只用 `Step 1`、`Step 2`、`Step 3`……**，不用 `(a)(b)(c)`、也不用 `（i）（ii）` 当步骤编号。
   - **归纳法不要写成 (A$_m$)(B$_m$)** 双轨记法；把要证的写成一句话，需要同时维护两条时就一句「同时对 $m$ 归纳下述两条：」后跟中文短句。
   - **证明里不写元话语**（「这一步是原证明中……」「顺便说明……」等，见 §2.5.7）。
10. **交叉引用必须用命令，且格式正确。** 公式用 `\eqref{}`；定理/命题/引理/推论/定义/例用 `\cref{}`；
   需要自定义显示文字时才用 `\hyperref[label]{文字}`。**禁止**纯文字写「由定理 5.19」「见第 5.6 节」这类手写编号，
   也禁止「引用了但不用命令」。跨文档引用同样必须用命令，无法解析的要在 `NOTES_ISSUES.md` 登记为已知跨书断链。
   交付前必须确认 `main.log` 里 `multiply defined` = 0、`Reference ... undefined` 只剩已登记的跨书断链，
   且 PDF 里不出现 `??`。
11. **零前向引用（硬要求）。** 任何结论的**证明**都不许引用**位于其后**的结论或定义。
   必须引用后者才能证的，就按拓扑序重排（被依赖者前移 / 依赖者后移）。唯一例外是导览性文字
   与「举例说明用途」（不用于推出任何结论）。**新增或修改结论后必须重跑一遍排序检查**：
   抽取全部结论及 `\label`、抽取每个证明的 `\cref`/`\hyperref`/`\eqref` 目标、找出「引用更靠后 label」
   的边、重排到无违规边、重新编译确认无 `??` 与 `multiply defined`。
12. **`⟺` 的结论若两个方向依赖不同引理，必须拆成两条独立结论**，放在各自「可证明的位置」：
   只需前面定理的方向放前面（证明直接交叉引用），需后面定理的方向放后面；若还要合并形式，
   在较后位置另立一条合并推论、证明引用前两条。 若笔记的证明不自洽、
   有跳步、或缺少必需的中间结论，允许**往笔记里新增 `lemma`/`proposition` 环境**
   来辅助，流程固定为：**先在 Lean 里把辅助引理完整证成 → 再翻译成不跳步的 LaTeX
   写进笔记逻辑上合适的位置 → 然后用它证原结论 → 最后反向检查陈述**。
   新增引理必须：有 `\label`、有完整不跳步的证明、Lean 与 LaTeX 一一对应、
   并在台账里登记（`leannote_scan` 会把它扫成新环境，`leannote_ledger` 必须收录）。
   **不得**用新增引理的名义引入原笔记之外的新假设；若不得不加，必须在 `issue` 里
   写明为什么必需，并检查原结论是否因此变弱。

## 1. 四个工具

| 工具 | 动作 | 用途 | 关键约束 |
|---|---|---|---|
| `leannote_scan` | `scan`（默认） | 解析全部陈述环境：type、label、行号、statement 原文、has_proof/proof 行号 | 只做真实文本解析；注释剥离；环境用栈配对；报告无 label、重复 label、`\begin/\end` 不配对 |
| | `labels` | 只列 `\label` 清单 | 包含章节 label 与环境 label；重复 label 单独报告 |
| `leannote_ledger` | `init` | 在 `<lean_root>/MathNote/<module>/` 建 `FORMALIZATION.json`、`STATUS.md`、`README.md` 草稿 | `note`、`module` 必填；已存在台账须显式 `force` |
| | `record` | 写入/更新 `<latex_label> → <lean_decl>` | 强制验证文件存在、声明存在、docstring 含 label 或 `LaTeX:`+行号；失败不写 |
| | `query` | 查台账行与覆盖率 | 可按 label/status 过滤 |
| | `verify` | 重新检查所有已登记行 | 更新每行 `verified/status`，返回失败清单 |
| | `status` | 覆盖率 + sorry 统计 | 不运行 build |
| `leannote_check` | `sorry` | 剥离注释/字符串后统计 `\bsorry\b`、`\badmit\b`、自定义 `axiom` | 返回计数与命中行；`clean` 需要三者全 0 |
| | `build` | 真实运行 `lake build <module>`，或 `lake env lean <file>` | 返回真实退出码、日志尾部；超时不算通过 |
| | `axioms` | 生成临时 `#print axioms <decl>` 文件并用 `lake env lean` 运行 | 先重建模块避免 stale olean；标记是否只含 `propext`、`Classical.choice`、`Quot.sound` |
| | `gate` | 台账 + sorry + build + axioms（可选）四项门槛 | 只有全部通过才 `passed:true`；失败给 `blockers` |
| | `status` | 台账 + sorry 进度 | 不运行 build |
| `leannote_sync` | `steps` | 解析 `:= by` 块内具名 `have`（含缩进）与紧邻 `-- LaTeX 第 A–B 行：...` | 只解析真实文本；嵌套 `have` 用缩进判断 |
| | `latex` | 生成 `proof` 环境骨架，每个 `have` 一个 `\textbf{Step n}` + 占位说明 | 只输出文本，**不写文件**；作者按笔记原文改写 |
| | `diff` | 对比台账中该文件的环境与 Lean 文件实际声明 | 列出缺失/多余；**多余项若是按铁律 9 新增的辅助引理、或按铁律 7 新增的推论，必须在 LaTeX 里也建对应环境并在台账登记**，否则视为未登记的多余声明 |

### 参数速查

- `leannote_scan`：`note`（必填）、`root`（可选，相对路径解析基准）、`action`。
- `leannote_ledger`：`root`、`module`、`action`；`init` 另需 `note`、可选 `chapter`、`force`；
  `record` 另需 `label`、`decl`、可选 `file`、`steps`、`issue`；
  `query` 可选 `label`、`status`、`limit`。
- `leannote_check`：`root`、`action`；`file`/`module`/`decl` 按动作使用；
  `build` 需要 `module` 或 `file`；`axioms` 需要 `decl` 且需要 `module` 或 `file`；
  `gate`/`status` 需要 `module`；`timeout_sec` 默认 1200。
- `leannote_sync`：`root`、`action`、`file`；`steps`/`latex` 需要 `decl`；`diff` 可显式给
  `module`（否则从 `MathNote/<module>/` 推导）。

## 2. 标准工作流（不得跳步）

### 阶段 A：读笔记，建台账

1. `leannote_scan(action=scan, note=..., root=...)`。
   - 核对 `counts.environments`、`counts.by_type`、`unlabeled`、`duplicates`、`mismatches`。
   - 若有无 label 的环境：先在笔记补 `\label{}`，再重建台账；不得用行号冒充 label。
   - 若有 `\begin/\end` 不配对：先修笔记，不得带病扫描。
   - `statement` 字段是真实原文；docstring 必须从这里抄，不得凭记忆重写。
2. `leannote_ledger(action=init, root=<Lean 根>, module=..., note=..., chapter=...)`。
   - 台账固定写到 `<lean_root>/MathNote/<module>/FORMALIZATION.json`；不写到别处。
   - `STATUS.md` 是自动生成的进度表；`README.md` 只在不存在时生成草稿。
3. `leannote_ledger(action=status)` 确认每行都在，记下待办环境。

### 阶段 B：逐环境写 Lean（先陈述，后证明）

1. 对每个环境，先写**恰好一个** Lean 声明：
   - 类型用 `theorem`/`lemma`/`def`/`inductive`/`structure`（`definition` 通常用 `def`）；
   - 命名按 `<latex_type>_<sanitized label>`；
   - docstring 抄录：
     ```lean
     /-- `definition:ch01-xxx`
     LaTeX: 第 12–34 行

     笔记原文：<逐字抄录>

     假设对应：...
     结论对应：...
     量词顺序：...
     常数依赖：...
     -/
     ```
   - 若笔记有多个 `\label`，主登记 label 用第一个；其余 label 写入 `latex_labels`，
     docstring 至少含主 label。
2. 按笔记步骤写证明：每个 `\textbf{Step}`/编号条目/分情形分支对应一个具名 `have`；
   在 `have` 上方写 `-- LaTeX 第 A–B 行：<该步要点>`。
3. 编译检查：`leannote_check(action=build, module=... )` 或
   `leannote_check(action=build, file=...)`。失败就读日志尾部修 Lean；
   **不得删内容、改弱陈述或加 `sorry` 来消除错误。**
4. **若笔记的证明走不通（跳步、循环、缺中间结论）**：按铁律 9 处理 ——
   1. 先在 Lean 里写出所需的**辅助引理**（`lemma`/`proposition`）并完整证成；
   2. 在 LaTeX 笔记里新增对应的 `\begin{lemma}\label{...}` 环境，位置放在
      **用到它的定理之前**（或该定理证明内），证明按 Lean 的证法译成不跳步的中文；
   3. 重新 `leannote_scan` 让新环境进台账，再用 `leannote_ledger(action=record)`
      登记它的 `latex_label → lean_decl`；
   4. 用它证原结论（Lean 与 LaTeX 两边同步），并做反向检查。
   **不得**为了让 gate 通过而把辅助引理塞进 `issue` 字段敷衍过去，也不得把它写成
   `axiom` 或定理的额外假设。

### 阶段 C：登记并回验

1. `leannote_ledger(action=record, label=..., decl=..., file=...)`。
   - 若 `verified: false`，按 `reasons` 修 Lean 的声明名/docstring/行号；**不得绕过**。
   - 成功后才写入 `verified: true`。
2. 每登记一批后运行 `leannote_ledger(action=verify)`；文件改动会使旧验证失效。
3. `leannote_check(action=sorry, module=.../file=...)`：
   - 必须 `sorry = 0`、`admit = 0`、自定义 `axiom = 0`；`clean: true`。
   - 若命中，修证明；不得用注释“藏掉” `sorry` 或改统计脚本。

### 阶段 D：公理与 gate

1. 对关键声明运行 `leannote_check(action=axioms, module=..., decl=...)`；
   只允许 `propext`、`Classical.choice`、`Quot.sound` 的子集。
2. `leannote_check(action=gate, module=..., file=..., decl=...)`：
   - 台账每个环境都有 `lean_decl` 且 `verified`；
   - 目标范围 `sorry = 0`；
   - build 退出码 0；
   - 若提供 `decl`，公理只含标准三条。
   只有 `passed: true` 才能说该模块/该文件完成；`blockers` 未清零就继续修。

### 阶段 E：Lean → LaTeX 回写

1. `leannote_sync(action=steps, file=..., decl=...)`：核对 Lean 中真实具名 `have` 与
   紧邻的 `-- LaTeX 第 A–B 行：...` 注释。
2. `leannote_sync(action=latex, ...)`：生成 `proof` 环境骨架；**它只是骨架**，
   必须按笔记原文重写每个 `\textbf{Step n}` 的论证，不得把 Lean 代码直接当数学证明。
3. 回写后重新核对 Lean 陈述与 LaTeX 陈述仍逐字对应；若笔记原证明有错，按
   `Lean Project/AGENTS.md` §6.2 的最小修正处理并汇报。
   若按铁律 9 新增了辅助引理、或按铁律 12 拆分了 `⟺` 结论：**新增/拆出的 LaTeX 环境也要走一遍本阶段的回写核对**，
   并确认它在 Lean 侧有且只有一个对应声明。
4. `leannote_sync(action=diff, file=...)`：确认台账环境与文件声明没有缺失/意外多余。

## 3. 完成标准（缺一不可）

- `leannote_check action=gate` 的 `passed` 为 `true`；
- `leannote_check action=sorry` 的 `sorry/admit/axiom` 全为 0；
- `leannote_check action=build` 退出码 0（真实执行，不是“应该能过”）；
- `leannote_check action=axioms` 只含三条标准公理（若检查了 decl）；
- `leannote_ledger action=verify` 的 `failed` 为 0；
- 笔记与 Lean 的陈述、步骤对应关系已在 docstring 中逐项写明，并做过反向读回检查。

**构建通过、环境数量正确、台账行数齐全，都不等于完成。**

## 4. 状态语义

| 状态 | 含义 |
|---|---|
| `pending` | 台账行已建，尚未登记 Lean 声明 |
| `verified` | `record` 或 `verify` 已确认真实声明与 docstring 来源 |
| `failed` | `verify` 复查失败（声明消失、docstring 改动、文件缺失等） |
| `blocked` | 笔记缺 label、label 重复等，当前无法登记 |
| `rejected` | 保留给显式拒绝记录；本插件默认失败不写台账 |

## 5. 拒绝与正确反应

| 返回 | 含义 | 正确反应 |
|---|---|---|
| `LEDGER_EXISTS` | `init` 遇到已有台账 | 确认是否要重建；要重建才传 `force` |
| `LABEL_NOT_FOUND` | 台账没有该 label | 先 `init`，或在笔记补 label 后重建 |
| `DECL_NOT_FOUND` | 文件里没有该声明 | 检查声明名/文件；补声明，不要改名糊弄 |
| `DOCSTRING_MISSING` | 声明前 40 行没有 `/-- ... -/` | 补 docstring |
| `DOCSTRING_MISSING_SOURCE` | docstring 既无 label 也无 `LaTeX:`+行号 | 按 `scan` 的真实行号补来源 |
| `DECL_AMBIGUOUS` | 同名声明出现多次 | 用全限定名或消除重复声明 |
| `NO_BY_BLOCK` | 声明中没有 `:= by` | 确认是定理/引理证明，而非 `def` 或 `where` |
| `AXIOMS_PREPARE_BUILD_FAILED` | 公理检查前的真实 build 失败 | 先修 build；不得伪造公理清单 |
| `BUILD_TARGET_REQUIRED` | build 既没 module 也没 file | 明确检查目标 |
| `GATE FAILED` | 四项门槛未全过 | 按 `blockers` 修，不得手改 gate 结果 |

## 6. 输出纪律

- 汇报只给：模块/文件、环境覆盖率、真实 `sorry` 数、build 退出码、公理清单、gate 结果、
  仍然阻塞的 label。不要粘贴整份台账或整段构建日志。
- 不得把 `NOT CHECKED`、`BLOCKED`、`FAIL` 写成 `PASS`；不得用字符串统计掩盖实际状态。
- 台账写入只发生在 `<lean_root>/MathNote/<module>/`；`leannote_sync action=latex` 不写文件。
- 本技能不安装插件、不改 profile；这些属于用户操作。
