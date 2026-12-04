# 安装与配置

## 1. 前置检查

### 本机（Windows）

```powershell
python --version            # >= 3.8；若不在 PATH，安装时配置 pythonPath
pdfinfo -v                  # Poppler
pdftotext -v
xelatex --version           # TeX Live / MiKTeX
biber --version
```

若使用 DSH 自带的 Python（本机验证用的就是它）：

```text
C:\Users\32063\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe
```

Poppler 通常随 TeX Live 提供（`pdfinfo.exe` 等位于 TeX Live `bin\windows`）。

### WSL（工程在 WSL 时）

```bash
python3 --version
which pdftotext
xelatex --version
biber --version
```

插件检测到 `\\wsl.localhost\...` 或 Linux 路径时，会自动用：

```text
wsl.exe -d Ubuntu --cd <工程目录> -- python3 /mnt/c/.../check.py ...
```

因此 Windows 侧需要 `wsl.exe`（Windows 10/11 自带）。

## 2. 安装插件

在 DSH 中使用 Plugin Manager 安装**绝对路径**下的 `plugin` 目录：

```text
plugin_manager action=install_bundle target=<插件目录>\plugin
```

安装会写入当前 profile（`%DSH_HOME%\profiles\<profile>`）并在所有会话生效。若只想先保留便携副本，不执行安装即可；本文件夹本身已包含可安装的完整包。

安装后验证：

- 工具列表出现：`texbook_init`、`texbook_source`、`texbook_audit`、`texbook_check`
- 技能列表出现：`pdf-latex-rebuild`
- Plugin Manager 条目显示「PDF → 中文 LaTeX 图书重构」与描述
- 图标正常渲染（SVG；若面板未显示图标，见第 5 节）

## 3. 配置

默认配置即可。需要时在 profile 的 bundle 配置中覆盖：

```yaml
- id: pdf-latex-rebuild
  config:
    runner: auto            # auto | local | wsl
    wslDistro: Ubuntu
    wslPython: python3
    pythonPath: ''          # 本机 Python 可执行文件；留空自动发现
    defaultDpi: 200
    enableSkill: true
```

| 字段 | 默认 | 说明 |
|---|---|---|
| `runner` | `auto` | 根据 root 路径选择本机或 WSL；`local` 强制本机；`wsl` 强制 WSL |
| `wslDistro` | `Ubuntu` | `wsl.exe -d` 的发行版名 |
| `wslPython` | `python3` | WSL 内 Python 命令 |
| `pythonPath` | 空 | 本机 Python；也支持环境变量 `PDFBOOK_PYTHON` / `DSH_PYTHON` |
| `defaultDpi` | 200 | 页面渲染默认 DPI（图默认 300） |
| `enableSkill` | true | 是否注册技能 |

## 4. 首次使用建议

1. 在对话中明确告诉模型：
   - 工程根目录（例如 `<你的工程根目录>/MathNote/某书`）；
   - 原书 PDF 路径；
   - 最终 PDF 想放到哪个文件夹（可稍后 export 时再给）。
2. 让模型调用 `texbook_init`（`root` 必填，`mode=complete` 对应 v14）。
3. `texbook_check(action=template)` 应返回 `profile.valid=true`；否则先修 `template_dir`/`styles_dir`。
4. `texbook_source(action=index)` 后开始逐页处理。

插件不会把工程或 PDF 写到任何固定位置；`root` 和 `export dest` 都由你选择。

## 5. 排错

| 现象 | 处理 |
|---|---|
| `Python 3.8+ not found`（本机） | 设置 `pythonPath` 为解释器绝对路径，或设置 `PDFBOOK_PYTHON` |
| WSL 路径报 `wsl.exe` 不可用 | 确认 Windows 有 `wsl.exe`；或把工程放到 Windows 路径用 `runner=local` |
| `TOOL_MISSING`（Poppler） | 安装 Poppler；TeX Live 的 `bin\windows` 通常已有，加入 PATH |
| `TPL-001` 模板不存在 | 检查 `template_dir`/`styles_dir`；默认取 `root/../../Template`、`root/../../Styles` |
| `TPL-004` `\ifHideEnvContent` 未定义 | 插件生成的 main.tex 已含 `\newif\ifHideEnvContent`；自定义模板需补上 |
| 编译缺字体 | 使用 WSL（你的模板字体在 WSL 已装）或在本机安装对应中文字体 |
| 图标未显示 | 确认 `icon.svg` 为有效 SVG ≤256 KiB；安装结果无警告时通常是面板缓存，重新打开 Plugin Manager 查看 |
| 安装后工具不出现 | 查看 `plugin_manager` 返回的 `application` 与 `warnings`；`restart-required` 时重启 DSH |

## 6. 卸载

```text
plugin_manager action=remove_bundle target=@local/dsh-pdf-latex-rebuild
```

卸载只影响插件注册；本文件夹中的书籍工程与台账不会删除。
