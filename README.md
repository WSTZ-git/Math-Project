# 数学笔记与 Lean 形式化

LaTeX 记录的数学笔记，以及对应的 Lean 4 形式化代码，放在同一个仓库里统一管理。

## 仓库结构

```text
Math Project/
├── Code/                                论文配套代码
│   └── Python/
│       └── Undergraduate Thesis Code/   本科毕业论文的代码、data/ 数据与 figures/ 插图
├── ElegantBook/                         ElegantBook 模板官方文档（中英文说明 PDF 与示例源码）
├── LaTeX Project/                       LaTeX 笔记工程
│   ├── MathNote/                        全部笔记，一个学科一个目录
│   ├── Paper/                           论文
│   ├── PPT/                             演示文稿
│   ├── Others/                          其他材料
│   ├── Template/                        ElegantBook 模板，笔记以 ../../Template/elegantbook 引用
│   ├── Styles/                          自定义宏与样式
│   ├── Sample Files/                    subfiles 拆分示例，新建笔记照此结构
│   ├── VScode Configuration Files/      latexmk 配方，调用 XeLaTeX + Biber
│   ├── Scratch/                         临时试验，不影响正式文档
│   └── Latex常见问题.txt                编译问题记录
├── Lean Project/                        Lean 4 形式化工程（依赖 mathlib v4.36.0）
│   ├── MathNote/                        笔记形式化，目录结构即模块名
│   │   └── PDE/                          偏微分方程（Evans 第 5 章）
│   │       ├── Chapter5.lean             第 5 章 import 中枢与覆盖对照表
│   │       ├── Status.lean               形式化状态表
│   │       ├── WeakDeriv/                弱导数与 Sobolev 空间
│   │       ├── Approximation/            磨光、逼近与单位分解
│   │       ├── DifferenceQuotient/       差商
│   │       ├── Trace/                    迹与零迹刻画
│   │       ├── Inequalities/             GNS、Morrey、Hardy
│   │       ├── Compactness/              Rellich--Kondrachov
│   │       ├── Extension/                边界拉直与扩张定理
│   │       ├── Fourier/                  Fourier 刻画 H^k 与 H^s
│   │       ├── TimeCalculus/             时间正则性与抽象微积分
│   │       ├── Holder/                   Hölder 空间
│   │       ├── Tools/                    底层工具
│   │       └── Archive/                  归档与构建脚本
│   ├── Paper/                           论文形式化
│   │   └── UndergraduateThesis/Main.lean
│   ├── MathNote.lean                    库入口：import MathNote 下全部模块
│   ├── Paper.lean                       库入口：import Paper 下全部模块
│   ├── lakefile.toml                    包名、构建目标与依赖
│   ├── lake-manifest.json               依赖版本锁定，自动生成，勿手改
│   └── lean-toolchain                   固定的 Lean 版本
├── MIL/                                 Mathematics in Lean 教材与习题（随仓库提供）
├── AI Tools/                           工具与可安装插件
│   └── PDF-LaTeX Reconfiguration Plugin/               PDF → 中文 LaTeX 重构插件（可安装）
├── AGENTS.md                             AI 数学对话环境契约
├── .vscode/
│   ├── settings.json                    全仓库唯一配置：隐藏 .lake、LaTeX 中间文件与 PDF，排除搜索与监视
│   └── tasks.json                       批量清理与编译任务
├── .gitignore                           忽略 .lake 与 LaTeX 中间文件
└── README.md
```

## 本地环境

项目在 **WSL2 + Ubuntu** 下开发，Windows 侧的 VS Code 通过 **Remote-WSL** 连接，所有编译都在 Linux 侧完成。

### 版本

| 组件 | 当前版本 | 验证命令 |
|---|---|---|
| Ubuntu (WSL2) | 26.04 LTS | `lsb_release -d` |
| TeX Live / XeLaTeX | 2025 | `xelatex --version` |
| latexmk | 4.87 | `latexmk -v` |
| Biber | 2.21 | `biber --version` |
| Python | 3.14 | `python3 --version` |
| elan | 4.4.0 | `elan --version` |
| Lean | 4.36.0 | `lean --version` |
| Lake | 5.0.0 | `lake --version` |

### LaTeX

需要 XeLaTeX、Biber、latexmk，以及中文支持（`ctex`）：

```bash
sudo apt install texlive-xetex texlive-lang-chinese texlive-bibtex-extra \
                 texlive-latex-extra biber latexmk
```

完整安装可用 `texlive-full`（约 5 GB）。装完验证：

```bash
kpsewhich ctexart.cls      # 有输出即可
```

VS Code 需安装 **LaTeX Workshop** 扩展，并且必须装在 **WSL 侧**（扩展面板里点「Install in WSL: Ubuntu」）。

### Lean 4

需要 elan，由它按 `lean-toolchain` 自动匹配编译器版本。推荐用 GitHub 直链安装（官方一键脚本依赖 `elan.lean-lang.org`，国内常超时）：

```bash
cd /tmp
curl -sSL -O https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz
tar -xzf elan-x86_64-unknown-linux-gnu.tar.gz
./elan-init -y --default-toolchain none
```

装好后 `~/.elan/bin` 会写入 `~/.profile`，重开终端生效。Lean 本身不用手动装——首次 `lake build` 会按 `Lean Project/lean-toolchain` 自动下载 4.36.0。

工程依赖 **mathlib v4.36.0**。首次构建前先下载预编译缓存（约 7 GB），否则 Lake 会本地编译 mathlib：

```bash
cd "Lean Project"
lake exe cache get
```

仓库根目录的 `MIL/` 是 [Mathematics in Lean](https://github.com/leanprover-community/mathematics_in_lean) 教材工程（Lean 4.34.0，独立于 `Lean Project`，两者不互相 import），源码随仓库提供。克隆后需自行下载 mathlib 缓存（约 8 GB），否则 Lake 会本地编译 mathlib：

```bash
cd MIL
lake exe cache get
lake build
```

VS Code 需安装 **Lean 4** 扩展，同样装在 **WSL 侧**。

### Python

论文配套代码要求 Python 3.10+，依赖见 `Code/Python/Undergraduate Thesis Code/requirements.txt`：

```bash
cd "Code/Python/Undergraduate Thesis Code"
./setup.sh                     # 装到 ./.pylibs，不污染系统环境
export PYTHONPATH=.:.pylibs
export MPLCONFIGDIR=/tmp/mplconfig
```

## Lean 形式化现状

`Lean Project/MathNote/PDE/` 对应 *Partial Differential Equations*（Evans）第 5 章的笔记，是目前形式化程度最高的一篇：

| 指标 | 数值 |
|---|---|
| `.lean` 文件 | 198（`MathNote/PDE` 下），全工程 201 |
| 代码行数 | 约 11.6 万行 |
| `sorry` | **0** |
| `axiom` | 无自定义公理；`#print axioms` 只出现 `propext`、`Classical.choice`、`Quot.sound` |
| `lake build` | 全绿，零 `error` |
| 定理类环境覆盖 | 82 / 82 |
| 定义、例子、注记类环境覆盖 | 29 / 29 |

覆盖内容包括 Sobolev 空间与弱导数、磨光与单位分解、差商、迹与零迹刻画、Gagliardo–Nirenberg–Sobolev 与 Morrey 不等式、Rellich–Kondrachov 紧性、边界拉直与扩张定理、Fourier 刻画 $H^k$ 与 $H^s$、$H^{-1}$、抽象微积分与 Evans §5.9 的时间正则性定理。

Fourier 变换采用与笔记一致的 Evans 归一化 $\mathcal{F}u(y)=(2\pi)^{-n/2}\int e^{-\mathrm{i}x\cdot y}u(x)\,\mathrm{d}x$，故 $\widehat{D^{\alpha}u}=(\mathrm{i}y)^{\alpha}\widehat{u}$，$H^k$ 范数等价常数与笔记中的 $C_{n,k}$ 完全一致。

构建与校验脚本在 `MathNote/PDE/Archive/_tooling/scripts/`：

```bash
bash MathNote/PDE/Archive/_tooling/scripts/build.sh       # 全量构建
bash MathNote/PDE/Archive/_tooling/scripts/sorrycount.sh  # 统计 sorry
bash MathNote/PDE/Archive/_tooling/scripts/coverage.sh    # 定理类 label 覆盖
```

`MathNote/PDE/README.md` 记录了形式化过程中遇到的 80 余条 Lean/Mathlib 陷阱与工程纪律，接手前建议先读。

## 笔记内容

每篇笔记的结构：

```text
MathNote/学科名/
├── main.tex                  入口，含 documentclass 与 \subfile
├── contents/Chapter-XX/      按章节拆分的正文
├── figure/  image/           插图
└── main.pdf                  编译产物
```

目前收录：

<table>
  <tr><td>抽象代数</td><td>解析几何</td><td>高等代数</td></tr>
  <tr><td>数学分析</td><td>复分析</td><td>微分几何</td></tr>
  <tr><td>微分流形</td><td>泛函分析</td><td>调和分析</td></tr>
  <tr><td>连续介质物理中的双曲守恒律</td><td>测度论与非线性方程</td><td>数论</td></tr>
  <tr><td>数值分析</td><td>偏微分方程</td><td>概率论</td></tr>
  <tr><td>实分析</td><td>集合论</td><td>拓扑学</td></tr>
  <tr><td>深度学习</td><td>数值代数</td><td></td></tr>
</table>

### 批量任务

`终端 → 运行任务…` 中可执行：

| 任务 | 作用 |
|---|---|
| `Clean Auxiliary Files` | 清理 `MathNote` 下全部笔记的中间文件 |
| `Compile All Sub-documents` | 编译 `MathNote` 下所有 `main.tex` |
| `Clean & Compile All Sub-documents` | 先清理，再全部编译 |
| `Clean One Note's Aux Files` | 选择单篇笔记，只清理该文件夹的中间文件 |

单篇清理运行时会弹出下拉列表选择文件夹。新增笔记后，把文件夹名补进 `.vscode/tasks.json` 的 `inputs.noteFolder.options`。

新增笔记：复制 `Sample Files/` 的结构。新增 Lean 模块：在 `Lean Project/MathNote/` 下建文件，写 `namespace`，再在 `MathNote.lean`（或该学科的中枢文件，如 `PDE/Chapter5.lean`）里补一行 import。

Lean 文件引用 mathlib 定理有两种方式：`import Mathlib`（全部，最省事）、`import Mathlib.Analysis.Calculus.Deriv.Pow`（只引某个模块，编译最快）。

## PDF 重构插件（DSH）

`AI Tools/PDF-LaTeX Reconfiguration Plugin/` 保存 PDF → 中文 LaTeX 图书重构插件的完整源码与可安装包；整个目录可直接复制，安装目标是其中的 `plugin/` 子目录。

- **功能**：按 v13/v14 规范读取原书 PDF、逐字回验引文、语义重构为 LaTeX 图书、检查交叉引用与图表、真实 XeLaTeX + Biber 构建、封存、完成门槛 gate，以及在 gate 通过后由用户选择导出位置。
- **安装**：在 DSH 中调用
  `plugin_manager action=install_bundle target=<插件目录>/plugin`；
  安装后出现 `texbook_init`、`texbook_source`、`texbook_audit`、`texbook_check` 四个工具与 `pdf-latex-rebuild` 技能。
- **依赖**：Python 3.8+、Poppler（`pdfinfo`/`pdftotext`/`pdftoppm`）、TeX Live 或 MiKTeX（`xelatex`，文献需要 `biber`）。工程在 WSL 时插件自动在 WSL 内执行。
- **记号修订**：定义关系统一写 `:=`，不再使用 `\triangleq`；该规则已同步到 v13/v14 规范、技能与引擎的 R3-16 要求。
- **文档**：包内 `README.md`、`INSTALL-FOR-AGENTS.md`、`docs/INSTALL.md` 与 `plugin/skills/pdf-latex-rebuild/SKILL.md`。

## AI 对话环境

仓库根目录的 `AGENTS.md` 规定讲解、LaTeX 代码、Lean 形式化、PDF 重构四种对话模式：讲解模式直接渲染公式并给出完整证明；代码模式只输出符合常用 AI 提示词的 LaTeX 源码；Lean 模式在 `Lean Project/` 内写文件并实际 `lake build`；PDF 模式使用上述插件并只有 `gate` 通过才宣称完成。仓库内新会话会自动加载该文件。

## 为什么创建

**纸质笔记不易更新。** 写完就固定了，想补内容找不到地方；手写排版也难以区分重点。

**本地文件不安全。** 用 git 至少多一个分布式存储节点，不怕硬盘损坏或误删。

**git 便于协作。** 冲突会直接提示，改动可逐行追溯，也能用分支整合多个人的工作。

## AI 注明

仓库中包含未经人工检验的 AI 生成内容，部分学科的部分内容经过人工重构。
