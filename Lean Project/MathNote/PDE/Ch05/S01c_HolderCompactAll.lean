import MathNote.PDE.Ch05.S01b_HolderAssembly

/-!
# 第 5 章 §1 环境 12：`remark`（低阶导数自动 Hölder）的整包装

对应 LaTeX：`section-01.tex` 第 227–299 行的 `remark` + `proof`。

笔记结论（第 296–299 行）：

> 取 `\max\{C_K, 2M_\beta\}` 为常数，即得所有 `|\beta| < k` 的导数 `D^\beta u` 在 `U` 的
> 任意紧子集上都是 `\gamma` 阶 Hölder 连续的。

`S01b_HolderAssembly.lean` 已把笔记第 258–296 行的紧集拼接（`K`、`K_\delta`、
`a < \delta` / `a \ge \delta` 两支、`C_K = \max\{\sum_i M_i, 2M_\beta/\delta\}`）
逐句译成 Lean，但写成「固定 `\beta`，存在常数」的逐条形式：

* `exists_lipschitzOn_compact_of_length_lt`；
* `exists_holderOn_compact_of_length_lt`。

笔记的结论是**对所有 `|\beta| < k` 同时**成立（「所有 … 在任意紧子集上」），
故本文件把 `\beta` 提到存在量词之前，给出与笔记陈述逐字对应的单一声明。
这是本环境的主声明；`S01_Holder.lean` 里的 `lipschitzOn_ball_of_length_eq`、
`exists_lipschitzOn_ball_of_length_lt`、`exists_holderOn_ball_of_length_lt`
只是笔记第 225–244 行的「每点一个凸球」局部形式，常数依赖球心与半径。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- **`remark` 结论的 `[D^\beta u]` 整体形式（Lipschitz 版）**
（LaTeX: `section-01.tex:296–299`「所有 `|\beta| < k` 的导数 … 是 Lipschitz 连续的」）。

笔记原文（第 248 行）：

> 因此，从 `j = k-1` 出发，一路递推下去，可知所有 `|\beta| < k` 的导数 `D^{\beta}u`
> 在 `U` 的任意紧子集上都是 Lipschitz 连续的，从而也是 `\gamma` 阶 H\"older 连续的。

假设对应：
  - 笔记「`u \in C^k(\overline U)`」                      ↔ `hu : MemCkClosure k U u`
  - 笔记「`D^\alpha u`（`|\alpha| = k`）`\gamma` 阶 Hölder」 ↔ `hholder`
  - 笔记「`0 < \gamma`」                                  ↔ `hγ0 : 0 < γ`
  - 笔记「`U` 为开集」                                     ↔ `hU : IsOpen U`
  - 笔记「`U` 的任意紧子集 `K`」                          ↔ `hK : IsCompact K`、`hKU : K ⊆ U`
  - 笔记「所有 `|\beta| < k`」                             ↔ `∀ β, β.length < k →`
结论对应：
  - 笔记「`D^\beta u` 在 `K` 上 Lipschitz」               ↔ `∃ C ≥ 0, ∀ x y ∈ K,
      |D^βu(x) - D^βu(y)| ≤ C‖x - y‖`
量词顺序：笔记「任意 `K` 任意 `\beta`，存在 `C`」 ↔ Lean 的
`∀ K, IsCompact K → K ⊆ U → ∀ β, β.length < k → ∃ C`（`∀β` 在 `∃C` 之前，**未交换**）
常数：笔记的 `C` 只依赖 `\beta` 与 `K`（即 `C_K`，经 `M_i`、`M_\beta`、`\delta`） ↔
Lean 的 `C` 不出现 `x`、`y`

证明：把 `S01b_HolderAssembly.exists_lipschitzOn_compact_of_length_lt`
（笔记第 258–296 行的全部论证）按 `\beta` 逐条应用。 -/
theorem forall_lipschitzOn_compact_of_length_lt {k : ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    {U : Set (Euclid n)} (hU : IsOpen U) {u : Euclid n → ℝ} (hu : MemCkClosure k U u)
    (hholder : ∀ α : MultiIndex n, α.length = k → HolderOn U γ (iterDeriv u α))
    {K : Set (Euclid n)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ β : MultiIndex n, β.length < k → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K,
      |iterDeriv u β x - iterDeriv u β y| ≤ C * ‖x - y‖ := by
  intro β hβ
  exact exists_lipschitzOn_compact_of_length_lt (β := β) hγ0 hU hu hholder hβ hK hKU

/-- **`remark` 结论的 `[D^\beta u]_{C^{0,\gamma}}` 整体形式（Hölder 版）**
（LaTeX: `section-01.tex:296–299`「在 `U` 的任意紧子集上都是 `\gamma` 阶 Hölder 连续的」）。

假设对应与量词顺序同上一条；结论对应：
  - 笔记「`D^\beta u` 在 `K` 上 `\gamma` 阶 Hölder」 ↔ `HolderOn K γ (iterDeriv u β)`

证明：由上一引理的 Lipschitz 界；`a ≤ 1` 时 `a ≤ a^\gamma`，`a > 1` 时用 `D^\beta u`
在 `K` 上的有界性（笔记第 291–296 行的两支，已由
`exists_holderOn_compact_of_length_lt` 实现）。 -/
theorem forall_holderOn_compact_of_length_lt {k : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {U : Set (Euclid n)} (hU : IsOpen U) {u : Euclid n → ℝ} (hu : MemCkClosure k U u)
    (hholder : ∀ α : MultiIndex n, α.length = k → HolderOn U γ (iterDeriv u α))
    {K : Set (Euclid n)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ β : MultiIndex n, β.length < k → HolderOn K γ (iterDeriv u β) := by
  intro β hβ
  exact exists_holderOn_compact_of_length_lt (β := β) hγ0 hγ1 hU hu hholder hβ hK hKU

end LeanProject.PDE
