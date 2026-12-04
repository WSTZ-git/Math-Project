# 验证报告

生成时间：2026-11-02（Asia/Shanghai）  
验证对象：`C:\Users\32063\Desktop\PDF-LaTeX重构插件`  
引擎版本：`pdfbook-engine 1.0.0`

## 1. 环境

| 组件 | 版本/路径 |
|---|---|
| Windows Python | 3.12.14（DSH bundled：`C:\Users\32063\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe`） |
| Node.js | v24.21.0（DSH bundled） |
| Poppler | 25.02.0（TeX Live 2026 `bin\windows`） |
| Windows TeX | XeTeX 3.141592653-2.6-0.999998（TeX Live 2026） |
| WSL | Ubuntu，Python 3.14.4，Poppler（`/usr/bin/pdftotext`），XeTeX 3.141592653-2.6-0.999997（TeX Live 2025），biber 2.21 |
| 真实模板 | `elegantbook.cls` 2022/12/31 v4.5；`mystyle-elegantbook.sty`（含 ocgx2 显示/隐藏、crefname、biber） |
| 模板资产 | `blank-photo.png`、`cover.png`、`logo-blue.png`（来自 `Math/Sample Files/Standard Sample Files/figure`） |

说明：你消息中的 `D:\MicrosoftEdgeDownloads\Standard Sample Files.zip` 在验证时不存在；实际使用的是 WSL 中真实的
`\\wsl.localhost\Ubuntu\home\sk2063\LaTeX Project\Math\Sample Files\Standard Sample Files` 目录，以及
`Math/Template/elegantbook.cls`、`Math/Styles/mystyle-elegantbook.sty`。

## 2. 交付物哈希

| 文件 | 字节 | SHA-256 |
|---|---|---|
| `engine/check.py` | 199433 | `7f274bf6a345801d5f9e942867f5049e8a1a94a745dfc3985e27633ee577c416` |
| `plugin/assets/check.py` | 199433 | `7f274bf6a345801d5f9e942867f5049e8a1a94a745dfc3985e27633ee577c416` |
| `plugin/skills/pdf-latex-rebuild/SKILL.md` | 95395 | `5c6785e5102372d0f48bfc6b854cbcc596364511361217594211f84cda3302eb` |
| `plugin/lib/tools.js` | 28129 | `2e7be5056f1129d763228dd118a8a9a16b9ecf1976ee34a8338252eeb902bc11` |
| `plugin/lib/python.js` | 2771 | `7998128bd26821729ef142dc4f2c77a927960a1438a37b23e33c268749e0c639` |
| `plugin/lib/runner.js` | 3308 | `0ff93b5d59cf60d6933ec8eec04537099ff1b02997c44499d7745f4b04f759ca` |
| `plugin/package.json` | 880 | `32f30b42d2dd75a0d48e1321ee75eb2d79d91ff8b94372511019c750205dba34` |
| `plugin/assets/elegantbook/figure/blank-photo.png` | — | `a93d9234dccb0967f61a5d61b0586532b9eeb6c6f3c9f16753280837a9f060dd` |
| `plugin/assets/elegantbook/figure/cover.png` | — | `8e1b883dfe1dea683c71b0c773a31aa5771817e26cf1d0c289ef37282183d9e8` |
| `plugin/assets/elegantbook/figure/logo-blue.png` | — | `9242497daa6f51011bb80b0cdde13d85d88539a4b5878218b439062ae195142d` |

`plugin/assets/BUILD_INFO.json` 记录了同一组摘要。

## 3. 测试矩阵

### 3.1 端到端书籍工程（`tests/run_fixture.py`）

自建 2 页英文数学小册 + 9 页中文重构工程，覆盖：

- 原书索引、逐页文本、图裁剪（bbox 0.355,0.085,0.645,0.165 → 756×281 PNG）；
- 7 个 objects、4 条 semantic、4 条 xrefs、1 条 figure、9 条 pdf-pages；
- 5 个 SUPPLEMENT（定义/定理/引理 + 2 道习题解答）、5 条条件分析、4 个证明任务（三轮）、3 条依赖；
- requirements 89 行 → 全部 PASS；`check` 0 errors、0 warnings；`seal` → `gate passed=true`；
- 通过 gate 后 `export` 到用户选择的文件夹，导出哈希与 `main.pdf` 一致；
- 篡改 `main.tex` 后 gate 报 `SEAL_STALE`；随后 export 被拒（`EXPORT_BLOCKED`）。

结果：**PASS**（日志 `work/test7.log`）。核心输出：

```json
{"check": {"errors": 0, "warnings": 0}, "gate": {"passed": true, "blockers": 0},
 "xrefs": 4, "pdf_pages": 9}
```

### 3.2 负向控制（`tests/run_negative.py`）

对通过验收的工程注入违规，要求逐项命中：

| 注入 | 期望规则 | 结果 |
|---|---|---|
| `$$ ... $$` | MATH-001 | PASS |
| `\epsilon` | MATH-005 | PASS |
| `\begin{problem}` | ENV-002 | PASS |
| `\begin{theorem}{名称}{label}` | ENV-010 | PASS |
| `\cref {…}` 中文后空格 | XREF-003 | PASS |
| 手写“定理 1.1” | XREF-010 | PASS |
| `\label{thm:bad}` 旧缩写 | LABEL-004 | PASS |
| 删除 SUPPLEMENT 标记 | SUP-001 | PASS |
| `\HideEnvContenttrue` | TPL-003 | PASS |

gate 负向：

- 删除 source-coverage 第 2 页 → `COVERAGE_MISSING`，`passed=false`；
- 把一条 requirement 改为 FAIL → `REQUIREMENT_NOT_PASS`，`passed=false`。

结果：**PASS**（`work/negative5.log`）。

### 3.3 插件工具 + WSL（`tests/plugin_smoke.mjs`）

以真实 DSH 工具注册结构运行 `texbook_*`（安装前冒烟）：

- 注册 4 个工具 + 技能（技能含 v14 全文，45,192 字符）；
- `root` 使用 `/mnt/c/...`，插件自动选择 WSL；
- `texbook_init` 生成真实 elegantbook 主文件，复制 3 个模板资产；
- `texbook_check(action=template)`：`valid=true`，解析出真实环境（theorem/definition/proposition/lemma/corollary/axiom/postulate/proof/solution/example/examples/exercise/remark/note 等）与 `\crefname{theorem}{定理}`；
- `texbook_check(action=build, clean=true)`：WSL 内 XeLaTeX 成功，2 页，日志 0 错误，`build-summary.txt` 记录 `pdf_sha256`；
- `texbook_source(action=page)` 返回真实原页文本；
- `texbook_audit(action=verify)`：真实引文 `verified=true`；伪造的 “countable subcover” `verified=false`；
- `texbook_check(action=export)` 在 gate 未通过时抛 `EXPORT_BLOCKED`；
- `texbook_check(action=run)` 在空工程上返回预期 blocking findings，并写 `check-report.json`。

结果：**PASS**（`work/smoke5.log`）。

### 3.4 真实 elegantbook 模板

- Windows：复制真实 `Template`、`Styles`、Standard Sample Files 到 `work/elegantbook-probe`，`xelatex` 编译成功（3 页，仅 biblatex 提示运行 Biber）。
- WSL：同一布局通过 `wsl.exe` 编译成功（3 页）。
- 插件初始化的 elegantbook 脚手架：Windows 本地与 WSL 均 `build` 成功（2 页，0 错误），`template` valid。
- 真实模板 Demo：`reports/samples/elegantbook-demo-5pages.pdf`，5 页，0 log errors，1 条 `KaiTi` 斜体字形回退 warning；含封面、目录、定义/定理盒、证明、注记、例题、图、习题解答、附录。

### 3.5 安装后实机验证（2026-11-02）

- `plugin_manager install_bundle` → bundle `@local/dsh-pdf-latex-rebuild` 1.0.0，`application: applied`，`warnings: []`。
- profile 条目：`include:pdf-latex-rebuild`，`fiberPhase: active`；`node_modules\@local\dsh-pdf-latex-rebuild` 为 **Junction**，目标 `C:\Users\32063\Desktop\PDF-LaTeX重构插件\plugin`。
- 技能目录出现 `pdf-latex-rebuild`；4 个 `texbook_*` 工具 schema 出现在工具列表。
- 首次实机调用发现 `output.render` 返回字符串导致 `content.some is not a function`；已修复为 content blocks，并通过禁用/启用插件重新加载。
- 本地模式首次 `template` 报 `Python 3.8+ not found`：插件进程未继承 `DSH_HOME`；已修复为扫描 `%USERPROFILE%\.dsh\dsh-runtimes\*\dependencies\python\python.exe`，重载后可用。
- 修复后实机调用（WSL）：
  - `texbook_check(action=status)` 返回完整 config、89 行 requirements、WSL runner、索引信息；
  - `texbook_source(action=page, page=1)` 返回原页真实文本与文本哈希；
  - `texbook_audit(action=verify, quote="every open cover of K admits a finite subcover")` 返回 `verified=true, method=exact, score=1`。
- 修复后实机调用（本地 Windows）：
  - `texbook_check(action=template)` 返回 `valid=true`，22 个环境、6 个计数器、缺失环境/crefname 均为空；
  - `texbook_check(action=build)` 成功 3 轮，5 页，`log_errors=0`，`log_warnings=1`；
  - `texbook_init` 在 `work/live-init-test` 成功创建 14 个台账、89 行要求矩阵并建立 2 页原书索引。
结果：**PASS**（安装、两个实机缺陷修复与热重载均验证）。

## 4. 反幻觉证据（实际断言）

| 场景 | 证据 |
|---|---|
| 伪造引文 | `every open cover admits a countable subcover` → 最佳相似度 0.712 < 0.92，`QUOTE_NOT_FOUND`，整批不写 |
| 真实引文 | `every open cover of K admits a finite subcover` → 精确匹配，`verified=true` |
| 原书变化 | 索引绑定 PDF SHA-256；页文本哈希不符即 `STALE_INDEX`/`PAGE_TEXT_TAMPERED` |
| 构建记录过期 | gate 比较 `build-summary.txt` 的 `pdf_sha256` 与当前 PDF；不一致即阻断 |
| 封存失效 | 修改构建输入后 gate 返回 `SEAL_STALE` |
| 未验收导出 | 无 gate passed / seal 不一致 → `EXPORT_BLOCKED` / `EXPORT_STALE` |
| 模板虚构 | 缺少规范要求环境 → `TPL-010`；隐藏内容 → `TPL-003`；模板路径错误 → `TPL-001` |

## 5. 未验证 / 已知边界

- **已安装到 DSH profile**：bundle 1.0.0，Junction 链接到本文件夹；实机 `status`/`source page`/`audit verify` 已通过。
- **未在整本真实数学教材上跑完整流程**：没有提供原书 PDF；端到端用的是自建 2 页原书 + 9 页重构工程。
- **数学正确性、翻译忠实性、图像真实目视、表格逐格核对**：引擎只能检查台账证据结构，不能证明内容正确；这些仍须模型逐项执行。
- **PDF 最深层分款跳转**：可解析链接目的地名称/页码，但复杂模板下的“最深层 \item”落点仍需人工核对。
- **字体**：Windows 与 WSL 均已成功编译真实模板；若换机器缺少 `KaiTi`/`FZCuSong-B09S`，需按模板说明安装字体。
- **样例 ZIP**：用户消息中的 `D:\MicrosoftEdgeDownloads\Standard Sample Files.zip` 不存在；已用 WSL 中真实样例目录替代。

## 6. 复现

```powershell
$py = "C:\Users\32063\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe"
$node = "C:\Users\32063\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\node\bin\node.exe"
$m = "C:\Users\32063\Desktop\PDF-LaTeX重构插件"

& $py "$m\tools\build_plugin_assets.py"
& $py "$m\tests\run_fixture.py"
& $py "$m\tests\run_negative.py"
& $node "$m\tests\plugin_smoke.mjs"
```

四步均应 `RESULT: PASS`。完整日志在 `work/test7.log`、`work/negative5.log`、`work/smoke5.log`。



