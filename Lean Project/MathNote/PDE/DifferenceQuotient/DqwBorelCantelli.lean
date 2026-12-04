import MathNote.PDE.Tools.LpTools

/-!
# 第 5 步：Borel–Cantelli 对角线（由可和误差界得到几乎处处收敛）

本文件为 `memW1p_of_diffQuot_bounded`（`DifferenceQuotientW1p.lean`）收尾路线的
**第 5 步**，纯测度论，与本题无关。

## 1. 核心命题（`dqw_ae_tendsto_zero_of_tsum_ne_top`）

设 `a j : α → ℝ≥0∞` 可测，且 `∑' j, ∫⁻ x, a j x ≠ ⊤`。则
`a j x → 0` 对几乎每个 `x` 成立。

证明只用 Tonelli（`lintegral_tsum`）与 `ae_lt_top'`：
`∫⁻ x, ∑' j, a j x = ∑' j, ∫⁻ x, a j x ≠ ⊤`，故 `∑' j, a j x ≠ ⊤` 对 a.e. `x`；
再由 `ENNReal.tendsto_atTop_zero_of_tsum_ne_top`（收敛级数的项趋于零）得结论。

注意这里**没有**用 Markov 不等式与真正的 Borel–Cantelli 引理：对非负项级数，
「级数收敛 ⟹ 项趋于零」比 Borel–Cantelli 更直接，且不需要有限测度假设。

## 2. 转回实值（`dqw_tendsto_zero_of_ofReal_abs_rpow`）

由 `ofReal (|v j| ^ r) → 0`（`r > 0`）得 `v j → 0`：对 `δ > 0`，
`ofReal (|v j| ^ r) < ofReal (δ ^ r)` 等价于 `|v j| ^ r < δ ^ r`，
再由 `Real.rpow_lt_rpow_iff` 得 `|v j| < δ`。

## 3. 实值版本（`dqw_ae_tendsto_of_summable_rpow_abs`）

设 `∫⁻ x, ofReal (|F j x - G x| ^ r) ≤ ofReal (a j)` 且 `∑' j, a j` 收敛，
则 `F j x → G x` 对 a.e. `x` 成立。这里保留幂次 `r` 而不换算成一范数，
原因是 `‖·‖_{L¹} ≤ ‖·‖_{Lᵖ}` 在无限测度空间上不成立；而 `F j - G` 的
`Lᵖ` 误差界天然给出的是 `r = p.toReal` 次幂的积分界。

## 4. 对角线形式（`dqw_ae_tendsto_diagonal_of_summable_rpow_abs`）

实际使用中，误差界 `∫⁻ ... ≤ ofReal (a j)` 只对 `k ≤ j` 成立（`k` 是差商步长的指标，
`j` 是磨光参数的指标：`ε j` 只保证对前 `j` 个步长同时有效）。因此需要的结论是

> 若 `∀ k j, k ≤ j → ∫⁻ x, ofReal (|F k j x - G k x| ^ r) ≤ ofReal (a j)` 且 `∑ a` 收敛，
> 则 `∀ᵐ x, ∀ k, F k j x → G k x`（`j → ∞`）。

证明：固定 `k`，对平移后的序列 `j ↦ F k (j + k)` 用第 3 节（其误差项 `a (j + k)`
仍可和），再用 `Filter.tendsto_add_atTop_iff_nat` 换回。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-! ## 1. 核心：非负项级数收敛 ⟹ 项几乎处处趋于零 -/

/-- **级数收敛 ⟹ 项几乎处处趋于零**。

设 `a j : α → ℝ≥0∞` 可测，且 `∑' j, ∫⁻ x, a j x ∂μ ≠ ⊤`。则 `a j x → 0`
对几乎每个 `x` 成立。 -/
theorem dqw_ae_tendsto_zero_of_tsum_ne_top {a : ℕ → α → ℝ≥0∞}
    (ha : ∀ j, AEMeasurable (a j) μ)
    (hsum : (∑' j, ∫⁻ x, a j x ∂μ) ≠ ⊤) :
    ∀ᵐ x ∂μ, Tendsto (fun j => a j x) atTop (nhds 0) := by
  have hlin : ∫⁻ x, (∑' j, a j x) ∂μ = ∑' j, ∫⁻ x, a j x ∂μ := lintegral_tsum ha
  have hfin : ∀ᵐ x ∂μ, (∑' j, a j x) ≠ ⊤ :=
    (ae_lt_top' (AEMeasurable.tsum ha) (by rw [hlin]; exact hsum)).mono
      (fun x hx => hx.ne)
  filter_upwards [hfin] with x hx
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx

/-! ## 2. 由 `ofReal (|v|^r) → 0` 得到 `v → 0` -/

/-- **幂次判定**：若 `ofReal (|v j| ^ r) → 0`（`r > 0`），则 `v j → 0`。 -/
theorem dqw_tendsto_zero_of_ofReal_abs_rpow {v : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : Tendsto (fun j => ENNReal.ofReal (|v j| ^ r)) atTop (nhds 0)) :
    Tendsto v atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hδr : (0 : ℝ) < δ ^ r := Real.rpow_pos_of_pos hδ r
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (h.eventually (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr hδr)))
  refine ⟨N, fun j hj => ?_⟩
  have h1 : |v j| ^ r < δ ^ r := (ENNReal.ofReal_lt_ofReal_iff hδr).mp (hN j hj)
  rw [Real.dist_eq, sub_zero]
  exact (Real.rpow_lt_rpow_iff (abs_nonneg _) hδ.le hr).mp h1

/-! ## 3. 实值版本：可和的 `r` 次幂误差界 -/

/-- **实值 Borel–Cantelli 形式**：若 `∫⁻ x, ofReal (|F j x - G x| ^ r) ≤ ofReal (a j)`
且 `∑' j, a j` 收敛（`a j ≥ 0`、`r > 0`），则 `F j x → G x` 对 a.e. `x` 成立。 -/
theorem dqw_ae_tendsto_of_summable_rpow_abs {F : ℕ → α → ℝ} {G : α → ℝ}
    {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hmeas : ∀ j, AEMeasurable (fun x => ENNReal.ofReal (|F j x - G x| ^ r)) μ)
    (ha0 : ∀ j, 0 ≤ a j) (ha : Summable a)
    (hb : ∀ j, ∫⁻ x, ENNReal.ofReal (|F j x - G x| ^ r) ∂μ ≤ ENNReal.ofReal (a j)) :
    ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (nhds (G x)) := by
  have hle : (∑' j, ∫⁻ x, ENNReal.ofReal (|F j x - G x| ^ r) ∂μ)
      ≤ ∑' j, ENNReal.ofReal (a j) := tsum_le_tsum (fun j => hb j)
  rw [← ENNReal.ofReal_tsum_of_nonneg ha0 ha] at hle
  have hsum : (∑' j, ∫⁻ x, ENNReal.ofReal (|F j x - G x| ^ r) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  filter_upwards [dqw_ae_tendsto_zero_of_tsum_ne_top hmeas hsum] with x hx
  have hx' : Tendsto (fun j => F j x - G x) atTop (nhds 0) :=
    dqw_tendsto_zero_of_ofReal_abs_rpow hr hx
  have h2 := hx'.add_const (G x)
  simpa using h2

/-! ## 4. 对角线形式 -/

/-- **对角线形式**：误差界只对 `k ≤ j` 成立时，仍得到**对一切 `k` 同时**成立的
a.e. 收敛。

证明：固定 `k`，把误差项换成 `j ↦ a (j + k)`（仍可和），对平移后的序列
`j ↦ F k (j + k)` 用第 3 节，最后用 `Filter.tendsto_add_atTop_iff_nat` 换回。 -/
theorem dqw_ae_tendsto_diagonal_of_summable_rpow_abs {F : ℕ → ℕ → α → ℝ}
    {G : ℕ → α → ℝ} {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hmeas : ∀ k j, AEMeasurable (fun x => ENNReal.ofReal (|F k j x - G k x| ^ r)) μ)
    (ha0 : ∀ j, 0 ≤ a j) (ha : Summable a)
    (hb : ∀ k j, k ≤ j →
      ∫⁻ x, ENNReal.ofReal (|F k j x - G k x| ^ r) ∂μ ≤ ENNReal.ofReal (a j)) :
    ∀ᵐ x ∂μ, ∀ k, Tendsto (fun j => F k j x) atTop (nhds (G k x)) := by
  rw [MeasureTheory.ae_all_iff]
  intro k
  have hshift : Summable fun j : ℕ => a (j + k) :=
    (summable_nat_add_iff (f := a) k).mpr ha
  have key := dqw_ae_tendsto_of_summable_rpow_abs (μ := μ) (r := r) hr
    (F := fun j => F k (j + k)) (G := G k) (a := fun j => a (j + k))
    (fun j => hmeas k (j + k)) (fun j => ha0 _) hshift
    (fun j => hb k (j + k) (Nat.le_add_left k j))
  filter_upwards [key] with x hx
  exact (Filter.tendsto_add_atTop_iff_nat k).mp hx

/-- **几何误差界的对角线形式**：`a j = 2^{-j}`。

这是 `memW1p_of_diffQuot_bounded` 收尾时实际使用的形式：取 `ε j ↓ 0` 使
`‖D^{h_k}w^{ε_j} - D^{h_k}w‖_{Lᵖ} ≤ 2^{-j}` 对一切 `k ≤ j` 成立，则由本引理，
对几乎每个 `x` 与**一切** `k` 同时有 `D^{h_k}w^{ε_j} x → D^{h_k}w x`（`j → ∞`）。 -/
theorem dqw_ae_tendsto_diagonal_geometric {F : ℕ → ℕ → α → ℝ} {G : ℕ → α → ℝ}
    {r : ℝ} (hr : 0 < r)
    (hmeas : ∀ k j, AEMeasurable (fun x => ENNReal.ofReal (|F k j x - G k x| ^ r)) μ)
    (hb : ∀ k j, k ≤ j →
      ∫⁻ x, ENNReal.ofReal (|F k j x - G k x| ^ r) ∂μ
        ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j)) :
    ∀ᵐ x ∂μ, ∀ k, Tendsto (fun j => F k j x) atTop (nhds (G k x)) :=
  dqw_ae_tendsto_diagonal_of_summable_rpow_abs (μ := μ) hr hmeas
    (fun _ => by positivity)
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)) hb

end LeanProject.PDE
