# 工具参考（texbook_*）

所有工具都以**书籍工程根目录**为边界：写入只发生在该目录内（`audit/`、`image/`、`contents/` 等），
唯一例外是 `export` 的目标文件夹——它由用户显式选择。

`root` 支持三种写法，插件自动选择执行环境：

| root 写法 | 运行环境 |
|---|---|
| `C:\...\MathNote\translate-latex` | Windows 本机 Python + TeX |
| `/home/sk2063/LaTeX Project/Math/MathNote/translate-latex` | WSL（`wsl.exe -d Ubuntu`） |
| `\\wsl.localhost\Ubuntu\home\sk2063\...` | WSL，自动转换为 Linux 路径 |

`root` 省略时使用当前会话工作目录；**`texbook_init` 的 root 必填**，由用户选择。
返回值是 JSON；失败时工具抛出 `Error: CODE: message`，`CODE` 与引擎错误码一致。

## texbook_init

初始化工程：elegantbook 主文件（真实 `Template/Styles` 相对路径、`\HideEnvContentfalse`、cover/logo 资产）、
`texbook.json`、14 个台账、89 行要求矩阵、`check.py`、章节骨架；给出原书 PDF 时立即建立索引。

```json
{
  "root": "\\\\wsl.localhost\\Ubuntu\\home\\sk2063\\LaTeX Project\\Math\\MathNote\\translate-latex",
  "source_pdf": "\\\\wsl.localhost\\Ubuntu\\home\\sk2063\\book.pdf",
  "mode": "complete",
  "template_profile": "elegantbook",
  "output_dir": "\\\\wsl.localhost\\Ubuntu\\home\\sk2063\\Desktop\\成品"
}
```

| 参数 | 说明 |
|---|---|
| `root` | **必填**，用户选择的工程根目录 |
| `source_pdf` | 原书 PDF；相对路径按 `root` 解析 |
| `mode` | `complete`=v14（补全证明/教学注解）；`faithful`=v13（只忠实重构） |
| `template_profile` | `elegantbook`（默认）；`custom`（其它类/模板） |
| `template_dir` | 省略时取 `root/../../Template` |
| `styles_dir` | 省略时取 `root/../../Styles` |
| `output_dir` | 用户选择的最终 PDF 输出文件夹（可稍后 export 时再给） |
| `documentclass` | 仅 custom：最简 main.tex 的 documentclass 行 |
| `force` | 已存在工程时显式重置（谨慎） |

## texbook_source

原书确定性访问。**所有原文都从这里取，不得凭记忆。**

| action | 必填 | 返回 |
|---|---|---|
| `index` | — | 页数、PDF 哈希、逐页文本哈希、无文本层页清单 |
| `page` | `page` | 该页真实文本、文本哈希、尺寸/旋转、印刷页猜测 |
| `search` | `query` | 真实命中页、次数、规范化片段、总命中 |
| `render` | `page` | 页面 PNG 路径/DPI/尺寸/墨迹比例/是否空白；用 `read_image` 打开 |
| `crop` | `page`, `bbox` | 按页面分数裁剪的 PNG、像素 bbox、哈希；用 `read_image` 核对 |

```json
{"action": "page", "page": 12}
{"action": "search", "query": "every open cover admits a finite subcover"}
{"action": "render", "page": 12, "dpi": 300}
{"action": "crop", "page": 12, "bbox": [0.12, 0.34, 0.88, 0.72], "dpi": 450,
 "out": "image/fig-3-2.png"}
```

`bbox` 是 `[x0,y0,x1,y1]`，取值 0..1，按页面左上角起算。裁剪结果必须打开对照原页后才可写入 `figures`。

## texbook_audit

台账写入/查询/引文验证/豁免。`record` 会逐条回验引文；任何一行失败则整批不写。

```json
{
  "action": "record",
  "kind": "objects",
  "rows": [{
    "object_id": "obj-ch01-def-compact",
    "physical_page": "1",
    "chapter": "1",
    "section": "1.1",
    "orig_type": "Definition",
    "orig_number": "1.1",
    "orig_name": "Compact subset",
    "excerpt": "A subset K of a topological space X is called compact if every open cover of K admits a finite subcover.",
    "parent_id": "",
    "target_file": "contents/Chapter-01/section-01.tex",
    "target_env": "definition",
    "label": "definition:ch01-紧子集",
    "status": "PASS",
    "evidence": "audit/evidence/page-0001-300dpi.png"
  }]
}
```

其他动作：

```json
{"action": "query", "kind": "requirements", "statuses": ["FAIL", "BLOCKED", "NOT_CHECKED"], "limit": 50}
{"action": "verify", "quote": "Then F is compact.", "page": 1}
{"action": "record", "kind": "objects", "row": { "...": "..." }, "replace": true}
{"action": "waive", "rule": "MATH-007", "file": "contents/Chapter-03/section-02.tex",
 "line": 88, "reason": "原书明确用正体矩阵 \\mathbf A，已核原页 3.2 节"}
```

`kind`：`requirements`、`coverage`、`objects`、`semantic`、`xrefs`、`figures`、
`pdf_pages`、`issues`、`proofs`、`conditions`、`supplements`、`dependencies`、
`hardcoded`、`waivers`。字段见 `references/LEDGERS.md`。

## texbook_check

```json
{"action": "template"}
{"action": "build", "clean": true, "passes": 3}
{"action": "run"}
{"action": "seal"}
{"action": "gate"}
{"action": "links"}
{"action": "pdf_info"}
{"action": "pdf_render", "page": 7, "dpi": 200}
{"action": "status"}
{"action": "export", "dest": "\\\\wsl.localhost\\Ubuntu\\home\\sk2063\\Desktop\\成品"}
```

| action | 说明 |
|---|---|
| `template` | 读取真实 `elegantbook.cls`/`mystyle-elegantbook.sty`：环境、计数器、`\crefname`、`\HideEnvContent`，写 `audit/template-profile.json`；缺环境/路径即阻塞 |
| `build` | 实跑 XeLaTeX → Biber → XeLaTeX，写 `audit/build-summary.txt`（命令/退出码/PDF 哈希） |
| `run` | 全部机械检查，写 `audit/check-report.json` |
| `seal` | 冻结 `manifest.json` 与 `audit/seal.json` |
| `gate` | 完成门槛；`passed=true` 是唯一可交付信号，并写 `audit/gate.json` |
| `links` | 解析最终 PDF 链接目的地，写 `audit/links.json` |
| `pdf_info` | 最终 PDF 页数、`??`/TODO、编译日志错误/警告 |
| `pdf_render` | 渲染最终 PDF 指定页到 `audit/evidence/final-page-*.png` |
| `status` | 配置、台账行数/状态分布、封存与最近报告概览 |
| `export` | 把已通过 gate 的 PDF 复制到用户选择的文件夹；未通过/封存失效即拒绝 |

## 手工运行（等价 CLI）

工程根的 `check.py` 是同一引擎：

```bat
python check.py status --root .
python check.py template --root .
python check.py build --root . --clean
python check.py source index --root .
python check.py audit record --root . --kind objects --rows @rows.json
python check.py check --root .
python check.py seal --root .
python check.py gate --root .
python check.py export --root . --dest "用户选择的文件夹"
```

`--rows @文件` 可避免命令行转义问题；文件为 UTF-8 JSON 数组。
