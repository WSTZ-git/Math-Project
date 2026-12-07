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
│   ├── Styles/                          自定义宏与样式（hyperref + cleveref 的交叉引用设置在此）
│   ├── Sample Files/                    subfiles 拆分示例，新建笔记照此结构
│   ├── VScode Configuration Files/      latexmk 配方，调用 XeLaTeX + Biber
│   └── Scratch/                         临时试验，不影响正式文档
├── Lean Project/                        Lean 4 形式化工程（依赖 mathlib v4.36.0）
│   ├── AGENTS.md                         形式化与笔记撰写的执行契约（§2.5 一一对应、禁前向引用、书写格式、目录卫生）
│   ├── MathNote/                        笔记形式化，目录结构即模块名
│   │   └── PDE/                          偏微分方程（Evans 第 5 章）
│   │       ├── Chapter5.lean             第 5 章 import 中枢（构建根）
│   │       ├── Status.lean               文档索引：指向 ENV_AUDIT.md 与 NOTES_ISSUES.md，不维护手写计数
│   │       ├── Ch05/                     第 5 章正文的 Lean 源，按节前缀命名 —— S01* → 5.1、S02* → 5.2、…、S09* → 5.9
│   │       │   ├── S00_Carrier.lean        载体重心：extMemWkpOnLoc 与全空间载体之间的桥
│   │       │   ├── S01*_*.lean             Hölder 空间（§5.1）
│   │       │   ├── S02*_*.lean             Sobolev 空间与弱导数（§5.2）
│   │       │   ├── S03*_*.lean             磨光与逼近（§5.3）
│   │       │   ├── S04*_*.lean             差商、扩张定理、W^{k,∞} 刻画（§5.4）
│   │       │   ├── S05*_*.lean             迹与零迹刻画（§5.5）
│   │       │   ├── S06*_*.lean             Sobolev / Poincaré / Morrey 不等式（§5.6）
│   │       │   ├── S07*_*.lean             Rellich--Kondrachov 紧性（§5.7）
│   │       │   ├── S08*_*.lean             Fourier 刻画 H^k 与 H^s、Hardy、BMO（§5.8）
│   │       │   ├── S09*_*.lean             H^{-1}、含时间空间、Evans 定理 4（§5.9）
│   │       │   ├── ENV_AUDIT.md            环境 ↔ Lean 声明的一一对应表（逐 label、行号、六条标准）
│   │       │   ├── NOTES_ISSUES.md         笔记侧问题台账（陈述为假、证明跳步等）
│   │       │   └── FIDELITY.md             保真协议：载体策略、允许引用的白名单、偏离登记规则
│   │       ├── WeakDeriv/                弱导数与 Sobolev 空间（跨章复用）
│   │       ├── Approximation/            磨光、逼近与单位分解
│   │       ├── DifferenceQuotient/       差商
│   │       ├── Trace/                    迹与零迹刻画
│   │       ├── Inequalities/             GNS、Morrey、Hardy
│   │       ├── Compactness/              Rellich--Kondrachov
│   │       ├── Extension/                边界拉直与扩张定理
│   │       ├── Fourier/                  Fourier 刻画 H^k 与 H^s
│   │       ├── TimeCalculus/             时间正则性与抽象微积分
│   │       ├── Holder/                   Hölder 空间
│   │       ├── AdditionalTopics/         习题与本册附加课题
│   │       ├── Tools/                    底层工具（线段公式、ACL、磨光等）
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
│   ├── PDF-LaTeX Reconfiguration Plugin/               PDF → 中文 LaTeX 重构插件（可安装）
│   ├── Lean-LaTeX Note Sync Plugin/                    Lean ↔ LaTeX 笔记同步插件：环境台账、真实构建、公理检查、步骤回写
│   └── DSH Task Notifier/                              任务完成提醒插件（提示音 + 提醒卡片）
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

`Lean Project/MathNote/PDE/` 对应 *Partial Differential Equations*（Evans）第 5 章，是目前形式化程度最高的一篇。**第 5 章正文（§5.1–§5.9）已全部完成。**

| 指标 | 数值 |
|---|---|
| `.lean` 文件 | 368（`MathNote/PDE` 下），全工程 380 |
| 代码行数 | 约 20.1 万行（其中第 5 章 168 个文件、8.4 万行）|
| `sorry` / `admit` | **0 / 0** |
| 自定义 `axiom` | **0**；`#print axioms` 抽检 63 条主声明，全部只出现 `propext`、`Classical.choice`、`Quot.sound` |
| `lake build` | 全绿，19 006 jobs，零 `error` |
| 构建闭包 | `MathNote/PDE` 下 368 个 `.lean`，**闭包外 0 个**（每个文件都真的被编译）|

### 环境覆盖（第 5 章）

笔记共 159 个 LaTeX 环境，其中 **113 个含实质数学断言**，全部满足六条标准：

| 节 | 环境数 | 实质环境 | 满足六条标准 |
|---|---|---|---|
| §5.1 Hölder 空间 | 17 | 12 | 12 ✅ |
| §5.2 Sobolev 空间与弱导数 | 36 | 23 | 23 ✅ |
| §5.3 磨光与逼近 | 12 | 8 | 8 ✅ |
| §5.4 差商、扩张定理、$W^{k,\infty}$ 刻画 | 21 | 17 | 17 ✅ |
| §5.5 迹与零迹刻画 | 2 | 1 | 1 ✅ |
| §5.6 Sobolev / Poincaré / Morrey 不等式 | 20 | 14 | 14 ✅ |
| §5.7 Rellich–Kondrachov 紧性 | 4 | 4 | 4 ✅ |
| §5.8 Fourier 刻画、Hardy、BMO | 26 | 19 | 19 ✅ |
| §5.9 $H^{-1}$、含时间空间、Evans 定理 4 | 17 | 14 | 14 ✅ |
| §5.10 习题 | 1 | 1 | 1 ✅ |
| **合计** | **159** | **113** | **113 / 0 ⚠ / 0 ❌** |

「六条标准」指：`lake build` 全绿且 `sorry = 0`；`#print axioms` 仅三条标准公理；陈述与笔记逐字对应（docstring 贴原文并做反向检查）；证明按笔记分步；无任何弱化；LaTeX 侧已同步。

逐环境清单（每个 `\label`、行号、Lean 声明、是否逐字一致、步数对应、六条标准）见 `MathNote/PDE/Ch05/ENV_AUDIT.md`。

覆盖内容包括 Sobolev 空间与弱导数、磨光与单位分解、差商、迹与零迹刻画、Gagliardo–Nirenberg–Sobolev 与 Morrey 不等式、Rellich–Kondrachov 紧性（含 $n=1$）、边界拉直与扩张定理（含算子层与支撑条件、$1\leqslant p\leqslant\infty$）、Fourier 刻画 $H^k$ 与 $H^s$（Evans 归一化）、$H^{-1}$、抽象微积分，以及 Evans §5.9 的时间正则性定理（无条件版）。

Fourier 变换采用与笔记一致的 Evans 归一化 $\mathcal{F}u(y)=(2\pi)^{-n/2}\int e^{-\mathrm{i}x\cdot y}u(x)\,\mathrm{d}x$，故 $\widehat{D^{\alpha}u}=(\mathrm{i}y)^{\alpha}\widehat{u}$，$H^k$ 范数等价常数与笔记中的 $C_{n,k}$ 完全一致。

### 形式化过程中修正的笔记问题

形式化不是「给已有的正确证明做翻译」，过程中发现并修正了笔记的若干问题（完整清单见 `MathNote/PDE/Ch05/NOTES_ISSUES.md`，共 50 余条）：

- **2 处陈述按字面为假**：§5.5 零迹刻画在 $p=\infty$ 失效（Lean 造反例证实后改写 LaTeX 陈述）；§5.6「$u$ 几乎处处可微」按字面为假（$W^{1,2}$ 一般不可微，已给出 $n\geqslant 2$ 的 Lean 反例），改为「存在连续等价形」。
- **1 个空命题**：Evans 定理 4 原先的抽象形式里，`hcont` 假设要求一切多重指标，而 $|\gamma|=m+2$ 的类连续性一般不成立 —— 已机器验证并弱化到 $|\gamma|\leqslant m+1$。
- **6 条按需新增的引理**：经典导数就是弱导数（ACL 型）、扩张算子在 $H^2$ 尺度的连续性、分布级 Fourier 变换的自转置性、Bochner 空间的乘积可测桥、载体谓词的 a.e.-不变性、代表元规范化。每条都是笔记原本跳过或一句带过的步骤，流程都是「先在 Lean 证通 → 再写成不跳步的 LaTeX 放进笔记」。
- **若干证明跳步**：逐条补成不跳步的论证，并把结论按可证明顺序重排，使整章**零前向引用**（没有任何结论的证明引用位于其后的结论或定义）。

### 构建与校验

```bash
bash MathNote/PDE/Archive/_tooling/scripts/build.sh       # 全量构建
bash MathNote/PDE/Archive/_tooling/scripts/sorrycount.sh  # 统计 sorry（权威口径）
```

`MathNote/PDE/README.md` 记录了形式化过程中遇到的 80 余条 Lean/Mathlib 陷阱与工程纪律，接手前建议先读；
`Lean Project/AGENTS.md` §2.5 是形式化与笔记撰写的执行契约（一一对应、禁前向引用、书写格式、目录卫生）。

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
- **记号修订**：定义关系统一写 `:=`，不再使用 `:=`；该规则已同步到 v13/v14 规范、技能与引擎的 R3-16 要求。
- **文档**：包内 `README.md`、`INSTALL-FOR-AGENTS.md`、`docs/INSTALL.md` 与 `plugin/skills/pdf-latex-rebuild/SKILL.md`。

## AI 对话环境

仓库根目录的 `AGENTS.md` 规定讲解、LaTeX 代码、Lean 形式化、PDF 重构四种对话模式：讲解模式直接渲染公式并给出完整证明；代码模式只输出符合常用 AI 提示词的 LaTeX 源码；Lean 模式在 `Lean Project/` 内写文件并实际 `lake build`；PDF 模式使用上述插件并只有 `gate` 通过才宣称完成。仓库内新会话会自动加载该文件。

## 为什么创建

**纸质笔记不易更新。** 写完就固定了，想补内容找不到地方；手写排版也难以区分重点。

**本地文件不安全。** 用 git 至少多一个分布式存储节点，不怕硬盘损坏或误删。

**git 便于协作。** 冲突会直接提示，改动可逐行追溯，也能用分支整合多个人的工作。

## AI 注明

仓库中包含未经人工检验的 AI 生成内容，部分学科的部分内容经过人工重构。
