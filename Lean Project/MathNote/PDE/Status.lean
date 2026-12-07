import Mathlib

/-!
# Evans 第 5 章（Sobolev 空间）形式化索引

本文件不含定理，只是一个**索引**：说明去哪个文件找什么。**不在此处维护任何
「已证 / 未证 / 行数 / 声明数 / sorry 数 / build job 数」的计数** —— 这类数字
手写必然过期（旧版此处曾写「37 个文件、≈35 900 行、1 个 sorry、18 315 jobs」，
实际早已是 164 个文件、83 087 行、0 个 sorry）。

**唯一权威来源**：

- **环境 ↔ Lean 声明的一一对应表**（每个 `\label`、行号、Lean 声明、是否逐字一致、
  步数对应、六条完成标准）：`MathNote/PDE/Ch05/ENV_AUDIT.md`。
- **笔记侧发现的问题清单**（陈述为假、证明跳步、参数退化等）：`MathNote/PDE/Ch05/NOTES_ISSUES.md`。
- **实际数字**：直接运行
  `bash MathNote/PDE/Archive/_tooling/scripts/sorrycount.sh` 与
  `bash MathNote/PDE/Archive/_tooling/scripts/build.sh`，不要引用任何手写的计数。

## 一、源文件组织

`MathNote/PDE/Ch05/` 下按节前缀命名，`S<节号><字母>_<主题>.lean`：

| 前缀 | 对应笔记 |
|---|---|
| `S00_*` | 载体与总纲（`extMemWkpOnLoc` 等） |
| `S01*` | §1 Hölder 空间 |
| `S02*` | §2 Sobolev 空间与弱导数 |
| `S03*` | §3 磨光与逼近 |
| `S04*` | §4 差商、扩张定理、$W^{k,\infty}$ 刻画 |
| `S05*` | §5 迹与零迹刻画 |
| `S06*` | §6 Sobolev / Poincaré / Morrey 不等式 |
| `S07*` | §7 Rellich–Kondrachov 紧性 |
| `S08*` | §8 Fourier 刻画、Hardy、BMO |
| `S09*` | §9 $H^{-1}$、含时间空间、Evans 定理 4 |

其余子目录（`Holder/`、`WeakDeriv/`、`Approximation/`、`DifferenceQuotient/`、
`Extension/`、`Trace/`、`Fourier/`、`TimeCalculus/`、`AdditionalTopics/`、
`Tools/`、`Inequalities/`）是跨章复用的基础库。

## 二、编码约定（详见 `Ch05/FIDELITY.md`）

- 笔记的 $W^{k,p}(U)$（函数定义在 $U$ 上 + 局部弱导数）用 `extMemWkpOnLoc p k U u`；
  全空间弱导数载体 `MemWkpOn` 是**更强**的谓词，两者之间的桥在 `Ch05/S00_Carrier.lean`。
- $C^k(\overline U)$ 类载体用 `MemCkClosure` / `MemCinftyClosure`；
  $C^{k,\gamma}(\overline U)$ 用 `MemCkGamma`。
- 所有内容不依赖 `sorry`、`admit` 或自定义 `axiom`。
-/

namespace LeanProject.PDE

/-- 本文件仅作文档索引，不含任何数学内容。 -/
def statusIndexPlaceholder : Unit := ()

end LeanProject.PDE
