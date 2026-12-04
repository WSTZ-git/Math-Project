# PDF → 中文 LaTeX 图书重构插件（DSH）

**版本**：1.1.0（2026-11-27 记号修订）  
**适用**：DeepSeek Harness（DSH）profile；安装后提供 4 个 `texbook_*` 工具与 1 个 `pdf-latex-rebuild` 技能。

本包把数学教材 PDF 的重构流程做成可执行、可回验、可阻断的工作流：读取真实原页 → 引文逐字回验 → 语义环境重构 → 交叉引用 → 图表 → 真实模板构建 → 封存 → 完成门槛 → 由用户选择导出位置。

## 本次修订

- 定义关系记号统一为 `:=`，不再使用 `\triangleq`。v13/v14 规范、`SKILL.md`、`engine/check.py` 的 R3-16 均已同步。
- `plugin/assets/check.py` 与 `plugin/assets/BUILD_INFO.json` 已由 `tools/build_plugin_assets.py` 重新生成。
- 修正常用 AI 提示词文件中行内公式定界符与 `align` 结束标记的示例笔误（该文件不在本包内）。

## 包内容

```text
PDF-LaTeX Reconfiguration Plugin/
├── README.md                    本文件
├── INSTALL-FOR-AGENTS.md        给 AI/智能体的安装与加载说明
├── CHANGELOG.md                 版本与修订记录
├── MANIFEST.json                版本、哈希与文件统计
├── SHA256SUMS                   全部文件的 SHA-256 清单
├── plugin/                      可直接安装的 DSH bundle
│   ├── package.json             @local/dsh-pdf-latex-rebuild 1.1.0
│   ├── cordis.patch.yml         插件注册与默认配置
│   ├── index.js / lib/          工具注册、Python/WSL 运行、路径转换
│   ├── assets/check.py          完整引擎（与工程根 check.py 同源）
│   ├── assets/elegantbook/      模板真实资产（cover/logo/blank）
│   └── skills/pdf-latex-rebuild 执行契约 + v13/v14 规范 + 参考
├── engine/check.py              引擎源文件
├── src/                         v13/v14 规范原文
├── tools/build_plugin_assets.py 生成 plugin/assets 与 SKILL.md
├── tests/                       端到端、负向与插件冒烟测试
├── docs/                        设计与安装细节
└── reports/                     验证报告与测试摘要
```

`plugin/` 是安装目标；其余目录是引擎源、规范源、构建脚本与测试，便于审计和二次开发。

## 安装

在 DSH 中调用 Plugin Manager，`target` 指向本包 `plugin/` 目录的**绝对路径**：

```text
plugin_manager action=install_bundle target=<本目录>/plugin
```

例如本目录为 `/home/user/PDF-LaTeX-Plugin`，则：

```text
plugin_manager action=install_bundle target=/home/user/PDF-LaTeX-Plugin/plugin
```

安装成功后应看到：

- 工具：`texbook_init`、`texbook_source`、`texbook_audit`、`texbook_check`
- 技能：`pdf-latex-rebuild`
- Plugin Manager 条目：`@local/dsh-pdf-latex-rebuild`，`application: applied`，无 warning

更详细的逐步检查见 `INSTALL-FOR-AGENTS.md`；手动安装与排错见 `docs/INSTALL.md`。

## 依赖

- Python ≥ 3.8（引擎只用标准库；Pillow 可选）
- Poppler：`pdfinfo`、`pdftotext`、`pdftoppm`
- TeX Live / MiKTeX：`xelatex`；参考文献需要 `biber`
- 工程在 WSL 时，插件会自动通过 `wsl.exe` 在 WSL 内执行；WSL 内也需要 Python 3、Poppler、XeLaTeX、Biber

## 首次使用

1. 由用户选择工程根目录、原书 PDF 路径与最终 PDF 输出文件夹；插件不会把这些写到固定位置。
2. `texbook_init(root=..., source_pdf=..., mode=complete)`。
3. `texbook_check(action=template)` 确认模板环境真实可用。
4. `texbook_source(action=index)` 建立逐页索引，然后按页处理。
5. 构建、检查、逐页目视、`seal`、`gate`；只有 `gate` 返回 `passed: true` 才可交付。
6. `texbook_check(action=export, dest=用户选择的文件夹)` 导出。

完整规则见 `plugin/skills/pdf-latex-rebuild/SKILL.md`。

## 反幻觉机制

1. **原页确定性访问**：`texbook_source` 返回真实文本层与页文本哈希；`search` 只返回真实命中。
2. **引文回验**：`texbook_audit` 将摘录与对应物理页逐字比对；不达标返回 `QUOTE_NOT_FOUND`，整批不写。
3. **页码与哈希绑定**：原书或页文本变化后旧证据失效。
4. **图只从原 PDF 裁取**：`crop` 输出 bbox、DPI 与哈希，必须 `read_image` 目视核对。
5. **模板先核实**：读取真实 `elegantbook.cls` / `mystyle-elegantbook.sty` 的环境、计数器与 `\crefname`。
6. **完成门槛**：`gate` 汇总检查、覆盖、引用四重证据、逐页目视、证明复核、条件分析、补充内容、依赖无环、构建哈希与封存一致性；`passed=true` 才可交付。
7. **封存失效可检测**：构建输入或最终 PDF 变化后 `seal` 失效，`gate` 返回 `SEAL_STALE`。

插件不能自动判断翻译是否忠实、数学证明是否正确、图像是否真的被看过；这些必须由执行者逐项检查并在台账留证据，插件不会伪判 PASS。

## 验证

- `tests/run_fixture.py`：完整书籍工程端到端（台账、引用、图、逐页、封存、门槛、导出）。
- `tests/run_negative.py`：违规命中与 gate 拒绝缺页/FAIL 要求。
- `tests/plugin_smoke.mjs`：WSL 中的真实 elegantbook 工程、模板内省、构建、引文回验与拒绝伪造引文。
- `reports/verification.md`：验证证据与已知边界。

## 已知边界

- 插件是 DSH profile 级扩展，安装后影响该 profile 的所有会话。
- 引擎无法替代人工的翻译审校、数学证明检查与逐页目视；这些必须在台账中留下真实证据。
- 原书 PDF、模板与样式由用户提供；插件不会凭名称伪造资产。

## 许可

本包未附带单独许可证；使用前请确认你对该代码、规范文本与模板资产拥有相应权利。
