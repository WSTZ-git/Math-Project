import MathNote.PDE.Holder.Holder

/-!
# `holderSeminorm Ω 1` 就是 Lipschitz 半范数：取实值常数

对应笔记 `Chapter-05/section-04.tex:1132`–`1136` 的
`[v]_{C^{0,1}(\overline U)} = sup_{x≠y∈U} |v x - v y| / ‖x - y‖`。

## 为什么不需要另造 `lipConstOn`

B′ 段（`eLpNorm g ⊤ ≤ Lip`）与右向范数不等式需要的常数，正是
`[v]_{C^{0,1}(\overline U)}` 本身的实值版本。本库已有

* `holderSeminorm U γ v : ℝ≥0∞`（`Holder.lean:191`），γ = 1 时就是 Lipschitz 半范数；
* `supNormOn U v : ℝ≥0∞`（`Holder.lean:196`）。

所以不必新建 `lipConstOn := sInf {C | LipschitzOnWith C v U}` 再证 `sInf` 的可达性/闭性
（那要 40–60 行，且要与 `LipschitzOnWith` 的 `ℝ≥0` 常数打交道）。直接把
`(holderSeminorm U 1 v).toReal` 当作 Lipschitz 常数即可 —— 本文件给出这个常数的
**逐点可达性**：它确实是 `v` 在 `U` 上的一个 Lipschitz 常数。

这是 `Holder.lean` 中 `holderOn_of_holderSeminorm_lt_top`
（`section-01` 的 `definition:ch05-holder范数` 部分）的**常数精确化**版本：
那里只断言「存在某个常数」，这里指出常数可以取 `(holderSeminorm U 1 v).toReal`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

/-- **`holderSeminorm U 1 v` 的实值版本是一个 Lipschitz 常数**：

若 `holderSeminorm U 1 v < ⊤`，则对一切 `x, y ∈ U`，
`|v x - v y| ≤ (holderSeminorm U 1 v).toReal * ‖x - y‖`。

即 `[v]_{C^{0,1}(\overline U)} := (holderSeminorm U 1 v).toReal` 满足笔记
`section-04.tex:1132` 的定义（`γ = 1` 时的 `sup_{x≠y} |v x - v y| / ‖x - y‖`），
且这个 `sup` 被 `x, y` 取到（无需选择公理，直接由 `sSup` 的上界性质得到）。 -/
theorem abs_sub_le_toReal_holderSeminorm_one
    {U : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : holderSeminorm U 1 v < ⊤) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ∈ U) :
    |v x - v y| ≤ (holderSeminorm U 1 v).toReal * ‖x - y‖ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · -- `|v x - v y| / ‖x - y‖` 落在 `sSup` 的指标集里
    have hle : ENNReal.ofReal (|v x - v y| / ‖x - y‖ ^ (1 : ℝ)) ≤ holderSeminorm U 1 v :=
      le_sSup ⟨|v x - v y| / ‖x - y‖ ^ (1 : ℝ), ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩
    have htop : holderSeminorm U 1 v ≠ ⊤ := ne_of_lt h
    have hreal : |v x - v y| / ‖x - y‖ ^ (1 : ℝ) ≤ (holderSeminorm U 1 v).toReal := by
      have hnonneg : 0 ≤ |v x - v y| / ‖x - y‖ ^ (1 : ℝ) :=
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) 1)
      have h1 : (ENNReal.ofReal (|v x - v y| / ‖x - y‖ ^ (1 : ℝ))).toReal
          ≤ (holderSeminorm U 1 v).toReal := ENNReal.toReal_mono htop hle
      simpa only [ENNReal.toReal_ofReal hnonneg] using h1
    have hpos : 0 < ‖x - y‖ ^ (1 : ℝ) :=
      Real.rpow_pos_of_pos (by rwa [norm_pos_iff, sub_ne_zero]) _
    rw [div_le_iff₀ hpos] at hreal
    simpa [Real.rpow_one] using hreal

/-- **加权常数 ⟹ 欧氏常数**：若对每个 `i` 都有 `0 ≤ L i`，则
`∑ i, L i * |y i - x i| ≤ (∑ i, L i) * ‖y - x‖`。

这是把 `WeakDeriv/LipschitzRep.lean` 的**坐标加权**估计
（其文件头：「常数用坐标加权形式 `∑ᵢ Lᵢ|yᵢ-xᵢ|`，它强于 `(∑ᵢ Lᵢ)·|y-x|`」）
翻译成 `holderSeminorm` 所需的**欧氏**形式的换算。用 `|(y - x) i| ≤ ‖y - x‖`。 -/
theorem weighted_abs_sum_le_sum_mul_norm {x y : EuclideanSpace ℝ (Fin n)} {L : Fin n → ℝ}
    (hL : ∀ i, 0 ≤ L i) :
    (∑ i, L i * |y i - x i|) ≤ (∑ i, L i) * ‖y - x‖ := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : |y i - x i| ≤ ‖y - x‖ := by
    have h2 : |(y - x) i| ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) i
    simpa using h2
  exact mul_le_mul_of_nonneg_left h1 (hL i)

end LeanProject.PDE
