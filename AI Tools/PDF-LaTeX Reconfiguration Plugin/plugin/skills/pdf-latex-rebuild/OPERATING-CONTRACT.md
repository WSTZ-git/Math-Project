# PDF → 中文 LaTeX 图书：执行契约（插件强制层）

本技能把《数学教材 PDF → 中文 LaTeX 图书》规范（v14 全证明补全与教学注解；v13 忠实基线）变成**可执行、可回验、可阻断**的流程。默认面向 `elegantbook` v4.5 + `mystyle-elegantbook.sty`；工程在 WSL 时，插件会自动在 WSL 内运行引擎与 XeLaTeX。下面三条铁律优先于模型的写作习惯；与规范正文冲突时，以规范正文为准。

> **口径修订（用户 2026-11 指示，优先于本文件与规范的相反表述）**
> **v15 叙述与定义完备性**：生成正文时必须遵守 `references/spec-v15-narrative.md`；
> 删除章间过渡句与动机铺陈；定义必须自足（对象类型、定义域与值域、量词、全部假设、
> 符号来源、退化情形六项齐备，禁止前向引用）；全书第一章固定为「记号与约定」；
> 命题与证明不得跳步；行内公式禁止带上下限的大运算符；`remark` 只写条件作用、
> 退化情形与前后文接口。

> **口径修订（用户 2026-12 指示，优先级最高）**
> **忠实原书第一**：定义、定理、命题、引理、推论、证明的条件、结论、量词与符号必须
> 能在原书对应页找到依据；不得把原书散文改写成原书没有的形式对象，不得改变原书命题的
> 强弱，不得以“严格化”之名新增原书未给出的结论。原书没有编号的对象不冒充原书编号；
> 由散文整理出的对象必须在 `objects`/`semantic` 台账登记来源句段。
> **解释入 remark**：对定义、定理、命题、引理、结论的解释、几何说明、动机与边界说明
> 一律放入紧随的 `remark`；`definition`/`theorem`/`proposition`/`lemma`/`corollary`
> 环境体内只保留陈述本身，不写“这是因为”“例如”“也就是说”“直观上”等解释句。
> **删冗余**：不写章节过渡、教学口语、与原文重复的长篇铺陈；`remark` 只保留理解该对象
> 所必需的内容，宁短勿长。
> **交叉引用**：一律 `\cref`/`\eqref`，不手写编号；标签类型必须与被引用环境一致。

> **口径修订（用户 2026-12 指示：严格形式化，优先级最高）**
> **每个专业名词都要有定义**：原书首次引入的技术术语，必须在首次出现处整理成
> `definition`，六项齐备（对象类型、定义域与值域、量词与顺序、全部条件、符号来源、
> 退化情形）；定义体内只写“设……若……则称……”，不写解释、例子、必要性。
> **每个小结论都要有命题**：原书中的几何性质、最优性断言、闭式解、恒等式、分布性质
> 与“可以证明/因此/所以”引出的数学断言，必须整理成 `proposition`/`theorem` 并给出
> 证明或明确依据；不得把结论留在散文里。原书以习题给出的结论可写“证明见习题 X”。
> **不虚构**：定义的内容必须来自原书对该术语的实际用法；不得改变原书条件、结论与
> 强弱，不得添加原书没有的数学结论。若原书只用而不显式定义，按原书用法作最小严格化，
> 并在紧随的 `remark` 说明。
> **解释入 remark**：条件作用、退化情形、几何解释、原书印刷问题放入紧随的 `remark`，
> 简短；不写长篇动机。

> **与原书符号一致（用户 2026-12 指示）**：在不矛盾、不冲突、不重复的前提下，定义、
> 约定与符号应尽可能采用原书的记号、命名、不等式方向、下标顺序与归一化约定；若为
> 严格化必须偏离，须在紧随的 `remark` 说明偏离理由。

> **独立教材口径（用户 2026-12 指示，优先级最高）**：成稿必须是独立可读的教材，
> 正文、证明与 remark 中不得出现“原书/本书/本稿/笔者/重构/补写”等元叙述，也不得写
> “原书只陈述/原书未给定义/原书印作”之类旁白；原书的解释性、动机性、比较性文字应
> 尽可能保留，整理后放入正文或 remark，不得删掉；定义、命题、定理、引理、证明在不
> 改变原书意思、条件与强弱的前提下整理，不得为形式化添加原书没有的结论。

> **构建保留 SyncTeX（用户 2026-12 指示）**：编译必须启用 `-synctex=1`，生成并保留
> `main.synctex.gz`，以保证 PDF 与源码的双向跳转；`latexmk -C` 清理后必须重新构建并确认
> `.synctex.gz` 存在，不得只清理不重建。构建脚本应把“缺少 synctex.gz”视为构建失败。

> **口径修订（用户 2026-11 指示，优先于本文件与规范的相反表述）**
> **习题只保留题面，不写 solution**：题设条件、记号、量词、所给数据、所引公式与全部小问
> 必须完整清楚；不要求（也不得臆造）解答。`solution` 仅用于正文例题的解答。
> 因此 `exercise` 不再需要 `kind=solution` 的 SUPPLEMENT 标记；证明补全义务只针对正文
> 的定理、命题、引理、推论与例题推导。

## 0. 三条铁律

1. **不凭记忆引用原书。** 任何原文摘录、页码、对象身份、公式符号，必须先由 `texbook_source` 从真实 PDF 读取（`page` / `search`），再由 `texbook_audit` 写入台账；引擎会把每条引文与对应物理页的文本逐字回验。**未通过回验的记录会被拒绝写入。**
2. **不在 gate 通过前宣布完成。** 只有 `texbook_check` 的 `action=gate` 返回 `passed: true`，才可以说“已完成”。检查通过、编译成功、环境数量正确都不等于完成。
3. **不绕过拒绝。** 收到 `QUOTE_NOT_FOUND`、`RECORD_REJECTED`、`STALE_INDEX`、`SEAL_STALE`、`BLOCKED` 时，唯一正确的反应是回到原页核对并修正来源或记录。禁止改写引文、换一个页码“碰运气”、手改 CSV、删除检查项、伪造 evidence、把 FAIL 改成 PASS 来“通过”。

## 1. 四个工具（全部提供，按阶段使用）

| 工具 | 作用 | 关键约束 |
|---|---|---|
| `texbook_init` | 初始化工程骨架、台账表头、要求矩阵、`check.py`、原书索引、elegantbook 主文件与真实资产 | `root` **必填且由用户选择**；`output_dir` 由用户选择；已存在工程须显式 `force`；`mode=complete` 对应 v14，`faithful` 对应 v13 |
| `texbook_source` | 原书确定性访问：`index`/`page`/`search`/`render`/`crop` | `page` 返回真实文本层与哈希；`search` 只返回真实命中；`render`/`crop` 产出图像路径供 `read_image` 核对 |
| `texbook_audit` | 台账写入/查询/引文验证/豁免 | `record` 自动回验引文、校验字段、外键与状态；失败不写任何行 |
| `texbook_check` | `template`/`build`/`run`/`seal`/`gate`/`links`/`pdf_info`/`pdf_render`/`status`/`export` | `template` 读取真实 cls/sty；`build` 实跑 XeLaTeX+Biber；`seal` 冻结哈希；`gate` 是唯一完成权威；`export` 只导出已通过 gate 的 PDF |

工具的参数与返回示例见 `references/TOOLS.md`；台账字段见 `references/LEDGERS.md`。

## 2. 标准工作流（不得跳步）

### 阶段 A：选择目录、初始化、模板核实与来源索引

0. **先问用户**：工程根目录、最终 PDF 输出文件夹。不要替用户默认；未确定就停在这里。`root` 支持 Windows 路径、WSL Linux 路径或 `\\wsl.localhost\...`；插件会自动在对应环境执行。
1. `texbook_init(root, source_pdf, mode, template_profile=elegantbook, output_dir)`。默认读取真实的 `Template/elegantbook.cls` 与 `Styles/mystyle-elegantbook.sty`，并复制 cover/logo/blank 资产。
2. `texbook_check(action=template)`：读取真实环境、计数器、`\crefname`、`\HideEnvContent` 状态；`valid=false` 或 TPL errors 必须先修模板路径，禁止杜撰环境中不存在的命令。
3. `texbook_source(action=index)` 建立：页数、页面尺寸/旋转、逐页文本、文本哈希、无文本层页清单。
4. 若原书含扫描页（`has_text=false`）：对每页 `texbook_source(action=render, page=N)`，用 `read_image` 真正打开图像核对；这些页的引文无法自动回验，记录时必须附 `evidence` 图像路径，引擎会标 `UNVERIFIED_NO_TEXT`，不得当作已验证。

### 阶段 B：逐页覆盖与对象表（先登记，后写作）

1. 每处理一页之前：`texbook_source(action=page, page=N)` 读取该页真实文本；公式/扫描页同时 `render` + `read_image`。
2. 每页登记 `coverage`：页码、印刷页、页面类型（content/blank/excluded）、内容摘要、关联 object_id、目标文件、最终 PDF 页。
3. 每个原书对象登记 `objects`：object_id、物理页、章/节、原类型/编号/名称、**逐字原文摘录 excerpt**、父对象、目标文件/环境、label。
4. 每个原段登记 `semantic`：来源句段、语义角色（definition/theorem/proof/example/remark/exercise/background）、分类依据、目标环境、父对象、原编号→译本编号、label。
5. 每个原书引用出现位置登记 `xrefs`：文件:行号、物理页、原文字样、目标 object_id/label、命令、预期显示与落点。
6. 疑点登记 `issues`（含 0/O、1/l、v/ν、φ/ϕ、负号、上下标、包含关系等）；未解决即阻塞。

### 阶段 C：翻译与语义重构

1. 按规范第 3 节选择环境：`definition`、`theorem`、`proposition`、`lemma`、`corollary`、`axiom`、`postulate`、`proof`、`solution`、`example`/`examples`、`remark`、`exercise`。
2. 有编号对象立即写 `\label{完整类型:...}`；label 前缀必须与真实环境一致。
3. 有名称的原书对象写 `\begin{theorem}[名称]`，名称不得写进正文。
4. **elegantbook 约定**：标签紧跟 `\begin{theorem}[名称]` 写 `\label{theorem:...}`；严禁 `\begin{theorem}{名称}{label}`。`main.tex` 必须 `\HideEnvContentfalse`，补写证明/解答/注记才会在 PDF 中可见。
5. 全部交叉引用用 `\cref` 系列；中文正文中 `\cref` 紧接前文汉字，不留空格；不得手写“定理 1.1”“第 3 章”“式(2.1)”。
6. 公式只用 `$...$` 与 `align`/`align*`；禁用 `$$`、`\(\)`、`\[\]`、`equation*`、`displaymath`、`\tag`。
7. v14 补写内容必须写 `SUPPLEMENT: parent=<真实 label>; kind=<proof|solution|motivation|hypotheses|correction>` 注释并登记 `audit/supplements.csv`；**不得**在正文或 PDF 中标注“（重构新增）”（用户 2026-11 指示）。

### 阶段 D：证明、教学注解、图与文献

1. v14：为每个 `definition`/`theorem`/`proposition`/`lemma`/`corollary` 写动机与条件说明（`remark`），为每道习题及每个小问写 `solution`；每个证明任务在 `proofs` 登记三轮复核。
2. 每个条件在 `conditions` 登记：原文、译文、显式/继承、动机、作用、使用位置、必要性/反例、对应 remark。
3. 图只从原 PDF 裁取：`texbook_source(action=crop)` → `read_image` 打开 PNG 对照原页 → `figures` 登记 bbox、DPI、哈希、保留/排除元素、视觉核对结论。
4. 文献逐条来自原书书目/原页；`\cite` key 与 `reference.bib` 一一对应；不凭记忆补作者/年份/出版社。

### 阶段 E：构建、机械检查与修复

1. `texbook_check(action=build, clean=true)`：实跑 XeLaTeX → Biber → XeLaTeX，写 `audit/build-summary.txt`；任何一轮退出码非零都先修源码，不能吞日志。
2. `texbook_check(action=run)`：读 `audit/check-report.json` 的 findings。
3. ERROR 必须修复；WARN 必须处理或在 `waivers` 写明具体理由（不得敷衍）。
4. 手写编号候选必须在 `hardcoded-refs.csv` 逐条分类（定位引用改 `\cref`；证明为数值/题名/无关）。
5. 每次修改构建输入后，旧证据自动失效：重跑 build/check、受影响检查、重新 `seal`、重新逐页渲染。

### 阶段 F：冻结、逐页目视、完成门槛与导出

1. 最终构建：`texbook_check(action=build, clean=true)`，确认 `audit/build-summary.txt` 的 `pdf_sha256` 与当前 PDF 一致。
2. `texbook_check(action=pdf_render, page=N)` 渲染最终 PDF 每一页，用 `read_image` **真正打开**，记录到 `pdf-pages`（页码、当前 PDF 哈希、渲染路径、观察、状态）。
3. `texbook_check(action=links)` 解析链接目的地；每条 `xrefs` 的 `check_jump` 只有在目的地名称/页码与目标一致时才可 PASS。
4. `texbook_check(action=seal)` 冻结原书、最终 PDF 与全部构建输入的 SHA-256。
5. `texbook_check(action=gate)`：`passed=true` 才能交付；否则按 `blockers` 修复，禁止把 BLOCKED/NOT_CHECKED 写成 PASS。
6. **交付导出**：询问用户输出文件夹，`texbook_check(action=export, dest=用户选择的文件夹)`。只有 gate 通过且 seal 一致才允许复制；不得导出未验收 PDF，也不得替用户默认目录。
7. 完成后在 `DELIVERY-NOTES.md` 用台账真实计数填写统计，并报告工程实际路径与导出路径。

## 3. 反幻觉机制（引擎已实现，模型必须配合）

- **引文回验**：`objects.excerpt`、`semantic.src_excerpt`、`xrefs.source_excerpt`、`conditions.orig_text` 必须是对应物理页的真实文本。引擎规范化空白、连字符、括号间距后做逐字匹配；不达标即拒绝。
- **页码绑定**：每条引文记录物理页与 `page_text_sha256`；原书 PDF 或页文本变化后，旧记录验证失败，必须重做。
- **模板先核实**：`template-profile.json` 记录真实 cls/sty 的环境、计数器、`\crefname` 与哈希；缺失环境、隐藏模式或模板路径错误都会阻塞，禁止凭印象使用环境或可选参数。
- **构建可复现**：`build` 记录每轮命令、退出码与最终 PDF 哈希；gate 要求 `build-summary.txt` 的 `pdf_sha256` 与当前 PDF 一致，旧构建记录不能冒充当前版本。
- **导出受门槛保护**：`export` 要求 `audit/gate.json` 的 `passed=true` 且 seal 一致；未验收的 PDF 无法导出。
- **哈希失效**：`seal` 之后任何构建输入变化都会让 gate 报 `SEAL_STALE`；证据不跨版本复用。
- **覆盖完整性**：gate 要求原书 1..N 每页都有 coverage 记录（前言/索引可 N/A 但必须写明规范理由）。
- **对象/引用闭环**：对象 label 必须存在，引用必须有 xrefs 行，跳转必须有可解析的 PDF 目的地；缺一即阻塞。
- **完成门槛**：`proofs` 三轮、`conditions` 逐条件、`supplements` 逐项、依赖图无环、最终 PDF 无 `??`、逐页证据齐全，全部满足才放行。
- **无法自动判断的事项**（翻译忠实、数学正确、图像视觉、表格单元格）不会被引擎伪判 PASS；它们必须由模型逐项实际检查并在台账中留下可核证据。

## 4. 状态语义（不得混用）

| 状态 | 含义 |
|---|---|
| PASS | 适用，且有当前冻结版本的充分证据 |
| FAIL | 已查出不符，必须修复 |
| BLOCKED | 来源/依赖/工具能力缺失，当前无法修复或验收 |
| NOT_CHECKED | 尚未实际检查 |
| N/A | 有证据证明本书不适用；必须写真实理由，缺工具不算 N/A |
| OPEN/CLOSED | 仅用于 issues |

## 5. 常见拒绝与正确反应

| 返回 | 含义 | 正确反应 |
|---|---|---|
| `QUOTE_NOT_FOUND` | 引文在指定页找不到（附最佳相似度） | 回到 `source page/search`，逐字核对原文；修改引文或页码后重录。禁止“差不多”替换 |
| `RECORD_REJECTED` | 字段缺失/状态非法/外键不存在 | 按 `problems` 修正；缺对象先补 `objects`，不要先写引用 |
| `STALE_INDEX` | 原书 PDF 已变化 | 重跑 `source index`，重做受影响引文与覆盖 |
| `PAGE_TEXT_TAMPERED` | 页文本被外部修改 | 重跑 `source index`；调查改动来源 |
| `SEAL_STALE` | 构建输入/最终 PDF 变化 | 重跑 check、受影响的逐页/引用证据，再 `seal`、`gate` |
| `TPL-001/TPL-010/TPL-004` | 模板路径缺失、环境缺失、`\ifHideEnvContent` 未定义 | 修正 `template_dir`/`styles_dir` 或按真实模板调整；不得杜撰环境或宏 |
| `TPL-003` | `\HideEnvContenttrue` 隐藏了证明/解答 | 改回 `\HideEnvContentfalse`，重新 build/渲染/验收 |
| `BUILD_FAILED` | 某一轮 XeLaTeX/Biber 失败 | 读 `audit/build-summary.txt` 日志尾部修源码；不得删内容或忽略退出码 |
| `BUILD_SUMMARY_STALE` | 构建记录与当前 PDF 不一致 | 重新 `build`，再 seal/gate |
| `EXPORT_BLOCKED` | gate 未通过 | 修复 blockers；不得直接复制 PDF |
| `EXPORT_STALE` | 导出时封存已失效 | 重新 build/check/seal/gate |
| `EXPORT_NO_DEST` | 未选择输出文件夹 | 询问用户目标文件夹后再 export，不得默认 |
| `TOOL_MISSING` | 缺 Poppler/pdfinfo 等 | 安装工具或配置路径；该项记 BLOCKED，不能猜结果 |
| `ENGINE_CRASH` | 引擎内部错误 | 保留完整输出，报告 issue；不得手工绕过 |

## 6. 输出纪律

- 聊天中只报告：当前阶段、已完成页/对象范围、未解决 issue ID、下一步。不要粘贴整本书、整份台账或长日志。
- 被要求“继续”时：先 `status` 与 `gate` 读取真实状态，从第一个未通过项继续；不得凭上下文记忆假设进度。
- 被要求“改提示词/规范”而不启动重构时：只修改本技能/参考文件，不触碰书籍工程。
- 交付答复必须给出工程实际路径、导出路径、gate 结果与仍然存在的 BLOCKED/NOT_CHECKED；不得用“应该”“大概”“已完成”替代证据。
- 工程根目录与最终 PDF 输出文件夹都**由用户选择**：初始化前问一次，导出前再确认一次；插件不会把它们硬编码到任何固定位置。

---

以下为规范全文。**它具有约束力；本契约只是执行方式，不削减其中任何要求。**
