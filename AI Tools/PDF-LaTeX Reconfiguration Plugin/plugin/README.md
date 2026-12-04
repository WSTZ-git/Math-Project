# PDF → Chinese LaTeX Rebuild（DSH 插件）

把《数学教材 PDF → 中文 LaTeX 图书》规范（v13 忠实 / v14 全证明补全与教学注解）变成可执行、可回验、可阻断的工作流。插件注册 4 个 `texbook_*` 工具 + 1 个 `pdf-latex-rebuild` 技能。

## 本次修订（2026-11-27）

- 定义关系记号统一写 `:=`，不再使用 `\triangleq`；v13/v14 规范、`SKILL.md`、`engine/check.py` 的 R3-16 均已同步。
- `plugin/assets/check.py` 与 `plugin/assets/BUILD_INFO.json` 已由 `tools/build_plugin_assets.py` 重新生成；`engine/check.py` 与 `assets/check.py` 的 SHA-256 一致。

## 依赖

- Python ≥ 3.8（引擎本身只用标准库；Pillow 可选，用于页面墨迹统计）
- Poppler：`pdfinfo`、`pdftotext`、`pdftoppm`
- TeX Live / MiKTeX：`xelatex`；参考文献需要 `biber`
- 推荐使用本机工具链；若项目在 WSL，插件会自动通过 `wsl.exe` 在 WSL 内执行（root 为 `\\wsl.localhost\...` 或 Linux 路径时）

## 安装

在 DSH 中通过 Plugin Manager 安装本目录（绝对路径）：

```text
plugin_manager action=install_bundle target=<此目录>/plugin
```

安装后确认 4 个工具与技能出现在工具/技能列表，并在 Plugin Manager 中看到「PDF → 中文 LaTeX 图书重构」。

## 配置

```yaml
- id: pdf-latex-rebuild
  config:
    runner: auto          # auto | local | wsl
    wslDistro: Ubuntu
    wslPython: python3
    pythonPath: ''        # 本机 Python；留空自动发现
    defaultDpi: 200
    enableSkill: true
```

- `auto`：根据工程 root 路径自动选择本机或 WSL。
- `local`：只在本机执行（root 必须是 Windows 路径）。
- `wsl`：强制在 WSL 内执行（root 可为 Windows 路径、`/mnt/...`、`/home/...` 或 `\\wsl.localhost\...`）。

## 输出文件夹由用户选择

插件不会把书籍工程或最终 PDF 写到固定位置：

- `texbook_init` 的 `root` 是**必填**，由用户选择工程目录；
- `output_dir` 可初始化时指定，也可在交付时通过 `texbook_check action=export dest=...` 指定；
- `export` 只有在 `gate passed=true` 且封存哈希一致时才允许；不会导出未验收的 PDF。

## 反幻觉机制（已实现）

1. **原页确定性访问**：`source page` 返回真实文本层与页文本哈希；`search` 只返回真实命中。
2. **引文回验**：`audit record` 把 `excerpt` / `source_excerpt` / `orig_text` 与对应物理页逐字比对；不达标返回 `QUOTE_NOT_FOUND`，整批不写。
3. **页码与 PDF 哈希绑定**：原书变化后旧索引/旧引文证据失效。
4. **图只从原 PDF 裁取**：`crop` 输出像素 bbox 与哈希；`figures` 必须登记哈希 + `read_image` 视觉核对。
5. **模板先核实**：`template` 读取真实 `elegantbook.cls` / `mystyle-elegantbook.sty` 的环境、计数器、`\crefname`；缺失即阻塞，禁止杜撰环境。
6. **完成门槛**：`gate` 汇总 check、覆盖、引用四重证据、逐页目视、证明三轮、条件分析、补充内容、依赖无环、构建哈希、封存一致性；`passed=true` 才可交付。
7. **破坏证据可检测**：构建输入或最终 PDF 变化后 `seal` 失效，gate 返回 `SEAL_STALE`。

引擎不能判断翻译是否忠实、数学证明是否正确、图像是否真的被看过；这些必须在台账中留下人工式证据，插件不会把它们伪判为 PASS。

## 文件

| 路径 | 作用 |
|---|---|
| `assets/check.py` | 完整 Python 引擎（与工程根 `check.py` 同源） |
| `skills/pdf-latex-rebuild/SKILL.md` | 执行契约 + 规范全文 |
| `skills/pdf-latex-rebuild/references/` | v13/v14 原文、台账字段、工具参考 |
| `assets/elegantbook/figure/` | 模板真实资产（cover/logo/blank），初始化时复制 |
| `lib/` | 工具注册、Python/WSL 运行、路径转换 |
