# Lean–LaTeX Note Sync（DSH 插件）

把 LaTeX 数学笔记的每个环境对应到一个 Lean 声明，并用真实运行结果做门槛：

- `leannote_scan`：确定性解析 `.tex` 中的数学环境、label、行号、原文与 proof；
- `leannote_ledger`：维护 `<Lean 根>/MathNote/<module>/FORMALIZATION.json`，写入前强制
  验证 Lean 文件、声明名与 docstring 来源；
- `leannote_check`：真实运行 `lake build` / `lake env lean` / `#print axioms`，
  统计 `sorry`/`admit`/自定义 `axiom`，并提供四项 `gate`；
- `leannote_sync`：从 Lean 的具名 `have` 步骤生成 LaTeX `proof` 骨架，并对照台账。

另注册技能 `lean-note-formalization`，写清「一个环境一个声明、docstring 抄录原文与行号、
每个笔记步骤对应具名 have、真实编译、零 sorry、gate」的完整工作流。

## 配置

```yaml
- id: lean-note-sync
  config:
    runner: auto          # auto | local | wsl
    wslDistro: Ubuntu
    wslPython: python3
    enableSkill: true
```

`root` 为 WSL 路径或 `\\wsl.localhost\...` 时，插件自动通过 `wsl.exe` 在 WSL 内运行
Python 引擎与 Lean 命令。

## 安装

本目录是可直接安装的 bundle。按任务要求，本次**没有**执行安装，也没有修改 profile：

```text
plugin_manager action=install_bundle target=<本目录的绝对路径>/plugin
```

安装后在 Plugin Manager 中应看到「Lean–LaTeX 笔记形式化同步」；新会话中应出现 4 个
`leannote_*` 工具与 `lean-note-formalization` 技能。

## 标准用法（最短路径）

```text
leannote_scan(note=..., root=...)
leannote_ledger(action=init, root=<Lean 根>, module=..., note=..., chapter=...)
# 写 Lean 声明与 docstring，按笔记步骤写具名 have
leannote_ledger(action=record, root=..., module=..., label=..., decl=..., file=...)
leannote_ledger(action=verify, root=..., module=...)
leannote_check(action=sorry, root=..., module=...)
leannote_check(action=build, root=..., module=...)
leannote_check(action=axioms, root=..., module=..., decl=...)
leannote_check(action=gate, root=..., module=..., file=..., decl=...)
```

只有 `gate` 返回 `passed: true` 才算完成。构建通过、环境数量正确都不等于完成。

## 真实性边界

- `record` 失败时**不写台账**，返回 `verified: false` 与具体原因；
- `build`/`axioms` 返回真实退出码与日志尾部；超时、非零退出码都不算通过；
- `sorry` 在剥离注释与字符串后统计，注释里的 `sorry` 不会“消失”；
- `sync latex` 只生成骨架，不写文件，也不把 Lean 代码冒充数学证明；
- 台账写入只发生在 `<Lean 根>/MathNote/<module>/`。

## 依赖

- DSH Host（本插件为 Host 插件 + 技能，无 Client 代码）；
- Python 3.8+（引擎只用标准库）；
- Lean 4 + Lake（仅在 `build`/`axioms`/`gate` 时需要）；
- WSL 模式需要 `wsl.exe` 与可用的 `wslPython`。

## 文件

| 路径 | 作用 |
|---|---|
| `index.js` | Host 插件入口 |
| `lib/tools.js` | 4 个工具定义 |
| `lib/engine.js` / `lib/python.js` / `lib/runner.js` | 引擎调用与路径转换 |
| `lib/skill.js` | 技能注册 |
| `assets/leannote.py` | Python 引擎 |
| `skills/lean-note-formalization/SKILL.md` | 执行契约 |
| `locale/zh.json`、`locale/en.json` | 中英文显示元数据 |
| `icon.svg` | 原创图标 |
| `docs/DETAIL.md` | 设计、协议、限制与测试记录 |

## 测试

详见 `docs/DETAIL.md` 第 10 节。核心实测：§1.2 按真实文件识别全部陈述环境与 proof；测试期间文件被并发改写，先后得到 19 与 20 个陈述环境，proof 均为 9；
`/tmp` 夹具台账 `init/record/verify` 与 `sorry` 统计通过；最小 Lake 工程上
`lake build`、`#print axioms`、`gate` 均真实执行并得到预期结果。
