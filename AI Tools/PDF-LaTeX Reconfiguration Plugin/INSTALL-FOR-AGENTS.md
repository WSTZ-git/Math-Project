# 给 AI / 智能体的安装与加载说明

你拿到的是 **PDF → 中文 LaTeX 图书重构插件** 的源码目录。它面向 DeepSeek Harness（DSH），安装后提供 4 个 `texbook_*` 工具与 1 个 `pdf-latex-rebuild` 技能。以下步骤是确定性的；不要跳过验证。

## 0. 先判断运行环境

你需要知道 DSH 运行在哪个文件系统上：

- **DSH 在 Windows 上运行**：使用 Windows 绝对路径；如果包在 WSL 中，使用 `\\wsl.localhost\<发行版>\...` 形式。
- **DSH 在 WSL / Linux 中运行**：使用 Linux 绝对路径，例如 `/home/user/PDF-LaTeX-Plugin/plugin`。

包的安装目标是本目录下的 `plugin/`，不是整个包目录。

## 1. 放置目录

把整个目录复制到任意可写位置，得到：

```text
PDF-LaTeX Reconfiguration Plugin/
├── plugin/                 ← 安装目标
├── engine/check.py
├── src/
├── tools/
├── tests/
└── ...
```

不要修改 `plugin/` 内部的文件；如需二次开发，改 `engine/check.py` 后运行 `tools/build_plugin_assets.py` 重新生成。

## 2. 安装到 DSH

在 DSH 会话中调用 `plugin_manager`：

```text
plugin_manager action=install_bundle target=<绝对路径>/plugin
```

示例（Linux / WSL）：

```text
plugin_manager action=install_bundle target=/home/user/PDF-LaTeX-Plugin/plugin
```

示例（Windows）：

```text
plugin_manager action=install_bundle target=C:\Users\user\Downloads\PDF-LaTeX-Plugin\plugin
```

预期结果：

- `application` 为 `applied`
- `warnings` 为空数组
- 返回的 `bundle` 为 `@local/dsh-pdf-latex-rebuild`
- 返回的 `version` 为 `1.1.0`

如果返回 `already-installed`：先调用

```text
plugin_manager action=remove_bundle target=@local/dsh-pdf-latex-rebuild
```

再重新安装。不要手工改 profile 的 `package.json` 或 `cordis.patch.yml`；让 `plugin_manager` 完成。

如果没有 `plugin_manager` 工具：把本目录的路径告诉用户，请用户在 **Plugins → Add plugin** 中选择 `plugin/` 目录安装；不要自行伪造安装结果。

## 3. 验证安装

依次确认：

1. **工具列表**出现 `texbook_init`、`texbook_source`、`texbook_audit`、`texbook_check`。
2. **技能列表**出现 `pdf-latex-rebuild`。
3. **Plugin Manager** 出现条目 `@local/dsh-pdf-latex-rebuild`，版本 `1.1.0`，无错误。
4. 引擎语法通过：

   ```text
   python -m py_compile <包目录>/engine/check.py
   ```

5. 资产一致：`<包目录>/engine/check.py` 与 `<包目录>/plugin/assets/check.py` 的 SHA-256 相同。
6. 记号规则已生效：`<包目录>/plugin/skills/pdf-latex-rebuild/SKILL.md` 中应出现「定义关系用 :=」，并且不再出现「定义关系 := 用 \triangleq」的旧规则。
7. 校验全部文件（可选，Linux）：

   ```bash
   cd <包目录>
   sha256sum -c SHA256SUMS
   ```

## 4. 前置依赖

安装插件本身不需要 TeX；但重构工程需要：

- Python ≥ 3.8（引擎只用标准库）
- Poppler：`pdfinfo`、`pdftotext`、`pdftoppm`
- TeX Live 或 MiKTeX：`xelatex`；参考文献需要 `biber`
- 如果工程在 WSL：WSL 内同样需要 Python 3、Poppler、XeLaTeX、Biber
- Windows 侧需要可用的 `wsl.exe`（工程在 `\\wsl.localhost\...` 时）

逐项检查：

```bash
python3 --version
pdfinfo -v
pdftotext -v
xelatex --version
biber --version
```

缺少工具时，报告具体缺哪个；不要假装已经构建或验收。

## 5. 首次使用

1. **先问用户**：工程根目录 `root`、原书 PDF 路径、最终 PDF 输出文件夹。三项都不要替用户默认。
2. 调用：

   ```text
   texbook_init(root=<用户选择>, source_pdf=<用户提供>, mode=complete, template_profile=elegantbook, output_dir=<用户选择>)
   ```

3. 调用 `texbook_check(action=template)`；必须确认模板真实可用。
4. 调用 `texbook_source(action=index)`，再逐页 `page` / `render` / `crop`。
5. 所有原文摘录先用 `texbook_source` 读取，再用 `texbook_audit` 写入；引擎会逐字回验。
6. 构建：`texbook_check(action=build, clean=true)`；再 `run` 读取 `check-report.json`。
7. 逐页渲染并真正打开图像核对；`links` 检查引用落点。
8. `seal` 冻结输入与最终 PDF；`gate` 是唯一完成权威。
9. 只有 `gate` 返回 `passed: true`，且 `seal` 一致，才调用 `export`。

## 6. 禁止事项

- 不在 `gate` 通过前说“完成”。
- 不凭记忆引用原书页码、公式或符号。
- 不伪造、改写或“碰运气”替换引文；`QUOTE_NOT_FOUND` 时回原页核对。
- 不手改审计 CSV、不删检查项、不把 FAIL 改成 PASS。
- 不把工程或最终 PDF 写到用户没有选择的目录。
- 不声称做过未实际执行的编译、逐页目视或链接检查。

## 7. 出错时

| 返回/现象 | 处理 |
|---|---|
| `already-installed` | `remove_bundle` 后重新 `install_bundle` |
| `Python 3.8+ not found` | 配置 `pythonPath` 或设置 `PDFBOOK_PYTHON` |
| `TOOL_MISSING`（Poppler） | 安装 Poppler 并加入 PATH |
| `TPL-001` 模板不存在 | 检查 `template_dir` / `styles_dir` |
| `BUILD_FAILED` | 读 `audit/build-summary.txt` 日志尾部，修源码后重跑 |
| `SEAL_STALE` | 重新 build / check / seal / gate |
| `EXPORT_BLOCKED` | gate 未通过；修复 blockers，不要直接复制 PDF |
| `ENGINE_CRASH` | 保留完整输出，报告 issue，不要手工绕过 |

更细的排错见 `docs/INSTALL.md`；执行契约见 `plugin/skills/pdf-latex-rebuild/SKILL.md`。
