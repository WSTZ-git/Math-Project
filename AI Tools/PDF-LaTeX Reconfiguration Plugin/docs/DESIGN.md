# 设计说明

## 1. 目标与边界

目标：把 v13/v14 规范中**可机械判定**的部分变成硬约束，把**不可机械判定**的部分变成必须留证的台账项，从而降低 AI 幻觉，而不是假装“AI 已经理解了数学”。

- 可机械判定：原页文本/哈希、引文逐字回验、label/xref/环境语法、模板环境是否存在、构建退出码、PDF 占位符、页数、哈希、封存、覆盖完整性、台账状态、依赖图无环。
- 不可机械判定：翻译忠实、数学证明正确、图像是否真的被看见、表格单元格是否一致、跳转是否点到“最深层分款”。这些由模型执行并在台账留下可核证据；引擎只检查证据结构，不伪判内容正确。

## 2. 分层

```text
DSH (Cordis)
  plugin/index.js
    ├─ lib/tools.js    4 个 texbook_* 工具（schema/execute/render）
    ├─ lib/skill.js    注册 pdf-latex-rebuild 技能（v14 全文 + 执行契约）
    ├─ lib/python.js   本机 Python 发现（>=3.8）
    ├─ lib/runner.js   Windows/WSL 路径检测与转换
    └─ lib/engine.js   spawn 引擎，收集 JSON
          │
          ▼
  assets/check.py      确定性引擎（单文件，stdlib）
    ├─ source layer    pdfinfo/pdftotext/pdftoppm；页文本索引；引文规范化与回验
    ├─ ledger layer    14 个 CSV 台账：schema、状态、外键、引文回验、原子写
    ├─ scan layer      LaTeX 文件图、环境栈、label/ref/公式/图片/文献/SUPPLEMENT
    ├─ check layer     规则引擎 → audit/check-report.json
    ├─ template layer  解析真实 elegantbook.cls / mystyle-elegantbook.sty
    ├─ build layer     xelatex + biber，记录 build-summary
    ├─ seal layer      manifest.json + audit/seal.json
    ├─ gate layer      audit/gate.json（唯一完成权威）
    └─ export layer    gate + seal 通过后复制到用户选择的文件夹
```

技能内容在运行时从 `skills/pdf-latex-rebuild/SKILL.md` 读取，`resourceBase` 指向该目录，参考文件按需加载。

## 3. 原书访问与引文回验

### 3.1 索引

`source index`：

1. `pdfinfo` 读取页数、页面尺寸/旋转（逐页覆盖）。
2. `pdftotext -layout -enc UTF-8` 一次提取，按 `\f` 分页；不足时逐页回退。
3. 每页写 `audit/source/pages/page-NNNN.txt`，记录文本 SHA-256、字符数、是否含文本层。
4. 索引记录 PDF SHA-256；后续每次读取都校验，PDF 变化即 `STALE_INDEX`。

### 3.2 规范化

`normalize_quote` 做**格式归一**而非语义放宽：

- NFKC、弯引号/连字符统一、去掉软连字符；
- 合并跨行连字符；
- 折叠空白；删除标点前的空格、括号内两侧空格、逗号两侧空格（Poppler 对内联公式会插空格，如 `f (K)`）；
- 折叠重复连字符（`Heine--Borel` 与 `Heine–Borel`）。

不做同义改写、不做词干化、不做数字替换。

### 3.3 判定

- 规范化后精确子串匹配 → `verified=true, method=exact, score=1.0`。
- 失败则用 4 个 k-gram 探针在页内定位窗口，`difflib` 局部相似度；`score >= 0.92` 才算通过。
- 无文本层页：`verified=null`，记录必须附页面图像 `evidence`，状态 `UNVERIFIED_NO_TEXT`；这不是 PASS。
- 记录写入时回验；`check` 再次回验所有引文，`seal` 后的证据带 `page_text_sha256` 与 `source_sha256`。

## 4. 台账

`audit/*.csv`，UTF-8 BOM，`check.py audit record` 写入：

- 必填字段、状态枚举、表头未知列拒绝；
- 引文回验（objects/semantic/xrefs/conditions）；
- 外键：xrefs→objects、proofs/conditions/supplements→objects、dependencies→objects+tasks；
- 主键重复需 `replace=true`；
- 原子写（temp + replace）；失败整批不写。

字段定义见 `plugin/skills/pdf-latex-rebuild/references/LEDGERS.md`。

## 5. 机械检查

`check` 生成 `audit/check-report.json`（findings、summary、stats、inputs）。主要规则：

| 规则组 | 例子 | 严重度 |
|---|---|---|
| STRUCT | 缺失 include、重复 include、前言/索引、占位标记、模板/样式路径 | ERROR |
| ENV | 未闭合/错配环境、`problem`、`definiation`、定理 `{名称}{label}` | ERROR |
| MATH | `$$`、`\(\)`/`\[\]`、`equation*`、`\tag`、`\par` 在 align 前、`\epsilon`、`\ge/\le` 未规范 | ERROR/WARN |
| NAME | 中文音译人名（勒贝格/傅里叶/柯西…） | ERROR |
| LABEL | 旧缩写前缀、重复、前缀/环境不符、图表 label 未在 caption 后、无编号环境裸 label、heading label 错位 | ERROR |
| XREF | `\ref`、不存在 label、`\eqref` 目标非 align、`\cref` 前中文空格、重复类型名、未分类手写编号 | ERROR/WARN |
| SUP | 缺 SUPPLEMENT 标记、`重构新增` 不可见、parent 不存在 | ERROR |
| LEDGER | 对象未登记、源码引用未登记、覆盖缺页、外键悬空 | ERROR |
| FIG | 图片缺失、未登记、哈希不符 | ERROR/WARN |
| BIB | cite key 不存在、空文献页 | ERROR/WARN |
| TPL | 模板文件/资产缺失、环境缺失、`\HideEnvContenttrue`、`\ifHideEnvContent` 未定义、crefname 缺失 | ERROR/WARN |
| PDF | `??`/TODO、编译日志错误、警告 | ERROR/WARN |
| BUILD | 构建记录缺失/过短/哈希过期/失败轮次 | 进入 gate |

Waiver：`audit waiver` 必须给 ≥12 字符理由；只按 rule+file(+line) 命中，报告保留 waived 清单。

## 6. 模板内省

`template` / `check` 解析真实 cls/sty：

- `\ProvidesClass` 版本；
- `\DeclareStringOption` / `\DeclareVoidOption`；
- `\ELEGANT@newtheorem{env}{prefix}{style}`、`\elegantnewtheorem`、`\newenvironment`；
- `\newcounter`；`\crefname`；
- `\graphicspath`、`\addbibresource`；
- main 的 `\newif\ifHideEnvContent`、`\HideEnvContenttrue/false`、`\frontmatter`、`\mainmatter`、`\printbibliography`。

输出 `audit/template-profile.json`（含 cls/sty/main 的 SHA-256）。缺失规范要求的环境、`\HideEnvContenttrue`、样式依赖但 main 未定义 `\newif` 都会阻塞。禁止修改只读模板；兼容性修复只能在工程内做最小覆盖并实编。

## 7. 构建、封存、门槛、导出

状态机：

```text
init → source index → [record ledgers] → build → check → fix
     → seal → gate(passed) → export(dest=user)
```

- `build`：清理可选；`xelatex -interaction=nonstopmode -halt-on-error`；若存在 `.bcf` 则 `biber`；再跑 xelatex 至配置轮数；写 `audit/build-summary.txt`（命令、退出码、PDF SHA-256、页数、日志错误数）。
- `seal`：`manifest.json` 记录原书（来源依赖，不当作 LaTeX 输入）、最终 PDF、全部 `.tex/.bib/.cls/.sty/.def/.cfg`、图片、配置文件、外部 Template/Styles 的路径与 SHA-256；`audit/seal.json` 记录 manifest 哈希与输入摘要。manifest 不自哈希。
- `gate`：运行 check；检查 requirements 全 PASS 或带理由 N/A、覆盖 1..N、xrefs 四列 PASS、links 当前、图哈希/视觉、逐页证据、issues 关闭、v14 证明/条件/补充/依赖、构建记录哈希、模板 profile、seal 当前。写 `audit/gate.json`。
- `export`：要求 gate passed + seal 当前；复制到 `dest`（用户选择）；命名默认取 `\title`，冲突需显式 `overwrite`；写 `audit/export.json`。

## 8. WSL 与跨文件系统

`lib/runner.js`：

- `\\wsl.localhost\Ubuntu\home\...` / `\\wsl$\...` → `/home/...`；
- `C:\...` → `/mnt/c/...`；
- Linux 路径 + `runner=auto` → WSL；
- 引擎命令：`wsl.exe -d Ubuntu --cd <root|/tmp> -- python3 /mnt/c/.../check.py ...`；
- 输出目录、源 PDF、模板目录、导出目录都做同样的路径转换；
- 工程在 Windows/WSL 任一侧都可，构建与 Poppler 在工程所在环境执行，避免 UNC cwd 问题。

## 9. 反幻觉保证与不保证

保证：

- 未在指定物理页逐字出现的引文不能入库；
- 不存在的 label/对象/环境/模板文件会被检查或门槛拦住；
- 构建记录与 PDF 哈希、封存输入不一致会被 gate 拦住；
- 未通过 gate 的 PDF 不能导出；
- 任何 FAIL/BLOCKED/NOT_CHECKED/OPEN 都会阻止 gate。

不保证：

- 数学证明的“真理性”；三轮复核是流程要求，不是形式化证明；
- 翻译的“忠实性”；引文验证只覆盖被引用片段，不覆盖整段改写；
- 模型是否真的看了图像；`read_image` 是模型行为，引擎无法从会话外证明；
- PDF 跳转是否落在“最深层分款”；链接目的地名称/页码可核，但复杂模板的锚点语义仍需人工核对。
