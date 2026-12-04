import Mathlib
import MathNote.PDE.Fourier.FourierHkNorm

/-!
# ③ 反方向的准备：`L²` 范数平方的 `lintegral` 表示与符号平方和

对应 LaTeX `eq:ch05-整数阶-范数等价` 的反方向
`‖u‖_{H^k} ≤ C ∑_{|α|≤k}‖D^αu‖_{L²}`。

本文件证明该反方向所需的独立砖块：

1. `lp_norm_sq_eq_lintegral`：`‖W‖² = (∫⁻ ‖⇑W‖ₑ²).toReal`（`W : Lp ℂ 2 μ`）；
2. `sum_listsLen_prod`：`∑_{is ∈ listsLen m} ∏_{j∈is} f j = (∑ i, f i)^m`
   —— 把「长度 `m` 的方向列表之和」化为「和的 `m` 次幂」，**不需要**
   `Fin n → ℕ` 与 `List (Fin n)` 的计数向量对应；
3. `sum_listsLen_fourierSymbol_sq`：
   `∑_{is ∈ listsLen k} ‖fourierSymbol is ξ‖² = (2π)^{2k}‖ξ‖^{2k}`；
4. `sum_listsUpTo_hkQuotSymbol_sq_ge`：
   `∑_{is ∈ listsUpTo k} ‖hkQuotSymbol k is ξ‖² ≥ 1/2^{k+2}`。

第 3、4 条是关键：它们把主链需要的**逐点下界** `∑_is |b_is|² ≥ c > 0` 直接给在
`listsUpTo k`（即 `wkpENorm` 的指标集）上，从而**无需**多重指标到方向列表的转换。
-/

set_option maxHeartbeats 2000000

open MeasureTheory Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ### 砖 1：`L²` 范数平方的 `lintegral` 表示 -/

/-- **砖 1**：对 `W : Lp ℂ 2 μ`，
`‖W‖² = (∫⁻ ξ, ‖⇑W ξ‖ₑ^(2:ℝ) ∂μ).toReal`。 -/
theorem lp_norm_sq_eq_lintegral (W : Lp ℂ 2 (volume : Measure (fourierEuc n))) :
    ‖W‖ ^ 2 = (∫⁻ ξ, ‖(⇑W) ξ‖ₑ ^ (2 : ℝ) ∂volume).toReal := by
  have hae : AEStronglyMeasurable (⇑W) (volume : Measure (fourierEuc n)) :=
    (Lp.memLp W).aestronglyMeasurable
  have h1 : eLpNorm (⇑W) 2 (volume : Measure (fourierEuc n))
      = (∫⁻ ξ, ‖(⇑W) ξ‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) := by
    have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := (⇑W)) (p := 2)
      (μ := volume) (by norm_num) (by norm_num) hae
    simpa [one_div] using h
  have h2 : (eLpNorm (⇑W) 2 (volume : Measure (fourierEuc n))).toReal
      = Real.sqrt (∫⁻ ξ, ‖(⇑W) ξ‖ₑ ^ (2 : ℝ) ∂volume).toReal := by
    rw [h1, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
  rw [Lp.norm_def, h2, Real.sq_sqrt (by positivity)]

/-! ### 砖 1b：`∫⁻` 与有限和交换 -/

/-- **砖 1b**：`∫⁻ ξ, ∑ i ∈ s, f i ξ = ∑ i ∈ s, ∫⁻ ξ, f i ξ`（`ℝ≥0∞` 值，无需可积性）。

不依赖 mathlib 中「lintegral 与 finset 求和交换」的现成名字：
对 `s` 归纳，每步用 `lintegral_add_left'`（`AEMeasurable` 版本）。 -/
theorem lintegral_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → fourierEuc n → ℝ≥0∞) (hf : ∀ i, AEMeasurable (f i) volume) :
    ∫⁻ ξ, ∑ i ∈ s, f i ξ ∂volume = ∑ i ∈ s, ∫⁻ ξ, f i ξ ∂volume := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a t ha ih
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a) (fun ξ => ∑ i ∈ t, f i ξ), ih]

/-- **砖 1b′**（`Measurable` 版本）。 -/
theorem lintegral_finset_sum_of_measurable {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → fourierEuc n → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ ξ, ∑ i ∈ s, f i ξ ∂volume = ∑ i ∈ s, ∫⁻ ξ, f i ξ ∂volume :=
  lintegral_finset_sum s f (fun i => (hf i).aemeasurable)

/-! ### 砖 2：长度 `m` 的列表求和化为幂 -/

theorem listsLen_disjoint {m : ℕ} :
    ∀ x ∈ listsLen (n := n) m, ∀ y ∈ listsLen (n := n) m, x ≠ y →
      Disjoint (Finset.univ.image (fun i : Fin n => i :: x))
        (Finset.univ.image (fun i : Fin n => i :: y)) := by
  intro x _ y _ hne
  simp only [Finset.disjoint_left]
  intro z hz hz'
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz hz'
  obtain ⟨i, rfl⟩ := hz
  obtain ⟨j, hj⟩ := hz'
  simp only [List.cons.injEq] at hj
  exact hne hj.2.symm

/-- **砖 2**：`∑_{is ∈ listsLen m} ∏_{j∈is} f j = (∑ i, f i)^m`。 -/
theorem sum_listsLen_prod (m : ℕ) (f : Fin n → ℝ) :
    ∑ is ∈ listsLen (n := n) m, (is.map f).prod = (∑ i, f i) ^ m := by
  induction m with
  | zero => simp [listsLen]
  | succ m ih =>
      rw [listsLen, Finset.sum_biUnion (fun x hx y hy hne => listsLen_disjoint x hx y hy hne)]
      have himg : ∀ l ∈ listsLen (n := n) m,
          ∑ z ∈ Finset.univ.image (fun i : Fin n => i :: l), (List.map f z).prod
            = (∑ i, f i) * (List.map f l).prod := by
        intro l _
        rw [Finset.sum_image (fun i _ j _ hij => by simpa using hij)]
        simp only [List.map_cons, List.prod_cons, Finset.sum_mul]
      rw [Finset.sum_congr rfl himg, ← Finset.mul_sum, ih, pow_succ]
      ring

/-! ### 砖 3：符号平方和 -/

theorem inner_single_eq (ξ : fourierEuc n) (i : Fin n) :
    (inner ℝ ξ (EuclideanSpace.single i (1 : ℝ))) = ξ i := by
  rw [EuclideanSpace.inner_single_right]; simp

theorem norm_lineSymbol (i : Fin n) (ξ : fourierEuc n) :
    ‖lineSymbol i ξ‖ = 2 * Real.pi * |ξ i| := by
  rw [lineSymbol]
  rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I * lineInner i ξ
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I * lineInner i ξ from by push_cast; ring]
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
  rw [lineInner, inner_single_eq, Complex.norm_real, Real.norm_eq_abs]

theorem norm_lineSymbol_sq (i : Fin n) (ξ : fourierEuc n) :
    ‖lineSymbol i ξ‖ ^ 2 = (2 * Real.pi) ^ 2 * (ξ i) ^ 2 := by
  simpa only [norm_lineSymbol, mul_pow, sq_abs]

/-- `‖fourierSymbol is ξ‖² = ∏_{j∈is} (2π)²(ξ_j)²`。 -/
theorem norm_fourierSymbol_sq (is : MultiIndex n) (ξ : fourierEuc n) :
    ‖fourierSymbol is ξ‖ ^ 2
      = (is.map (fun i => (2 * Real.pi) ^ 2 * (ξ i) ^ 2)).prod := by
  induction is with
  | nil => simp [fourierSymbol]
  | cons i is ih =>
      rw [fourierSymbol_cons, norm_mul, mul_pow, ih, norm_lineSymbol_sq]
      simp only [List.map_cons, List.prod_cons]
      ring

/-- **砖 3a**：`∑_{is ∈ listsLen k} ‖fourierSymbol is ξ‖² = (2π)^{2k}‖ξ‖^{2k}`。 -/
theorem sum_listsLen_fourierSymbol_sq (k : ℕ) (ξ : fourierEuc n) :
    ∑ is ∈ listsLen (n := n) k, ‖fourierSymbol is ξ‖ ^ 2
      = (2 * Real.pi) ^ (2 * k) * ‖ξ‖ ^ (2 * k) := by
  have h : ∀ is : MultiIndex n,
      ‖fourierSymbol is ξ‖ ^ 2
        = (is.map (fun i => (2 * Real.pi) ^ 2 * (ξ i) ^ 2)).prod :=
    fun is => norm_fourierSymbol_sq is ξ
  simp only [h]
  rw [sum_listsLen_prod k (fun i => (2 * Real.pi) ^ 2 * (ξ i) ^ 2),
    ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, mul_pow]
  congr 1
  · rw [← pow_mul]
  · rw [← pow_mul]

/-! ### 商符号的逐点下界 -/

theorem norm_qkc (k : ℕ) (ξ : fourierEuc n) :
    ‖qkc n k ξ‖ = (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := by
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [qkc, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (le_of_lt hpos) _)]

/-- `‖hkQuotSymbol k is ξ‖² = ‖fourierSymbol is ξ‖² / w_k(ξ)²`。 -/
theorem norm_hkQuotSymbol_sq (k : ℕ) (is : MultiIndex n) (ξ : fourierEuc n) :
    ‖hkQuotSymbol k is ξ‖ ^ 2 = ‖fourierSymbol is ξ‖ ^ 2 / fourierWeight (k : ℝ) ξ ^ 2 := by
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hwk : fourierWeight (k : ℝ) ξ ^ 2 = (1 + ‖ξ‖ ^ 2) ^ k := by
    rw [fourierWeight_nat_eq_sqrt, Real.sq_sqrt (by positivity)]
  have hq2 : ((1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2)) ^ 2 = ((1 + ‖ξ‖ ^ 2) ^ k)⁻¹ := by
    rw [show ((1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2)) ^ 2
        = ((1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2)) ^ (2 : ℝ) from (Real.rpow_natCast _ 2).symm,
      ← Real.rpow_mul (le_of_lt hpos),
      show (-(k : ℝ) / 2) * 2 = -(k : ℝ) from by ring,
      Real.rpow_neg (le_of_lt hpos)]
    rw [Real.rpow_natCast]
  rw [hkQuotSymbol, norm_mul, norm_qkc, mul_pow, hwk, hq2, div_eq_mul_inv]

/-- **砖 3b**：`∑_{is ∈ listsUpTo k} ‖hkQuotSymbol k is ξ‖² ≥ 1/2^{k+2}`。 -/
theorem sum_listsUpTo_hkQuotSymbol_sq_ge (k : ℕ) (ξ : fourierEuc n) :
    1 / (2 : ℝ) ^ (k + 2) ≤ ∑ is ∈ listsUpTo (n := n) k, ‖hkQuotSymbol k is ξ‖ ^ 2 := by
  set σ := ∑ is ∈ listsUpTo (n := n) k, ‖fourierSymbol is ξ‖ ^ 2 with hσ
  have hσ0 : (0 : ℝ) ≤ σ := Finset.sum_nonneg fun _ _ => by positivity
  have hnil_mem : ([] : List (Fin n)) ∈ listsUpTo (n := n) k := by
    rw [mem_listsUpTo]; simp
  have hnil : ‖fourierSymbol ([] : MultiIndex n) ξ‖ ^ 2 = 1 := by simp [fourierSymbol]
  have hσ1 : (1 : ℝ) ≤ σ := by
    calc (1 : ℝ) = ‖fourierSymbol ([] : MultiIndex n) ξ‖ ^ 2 := hnil.symm
      _ ≤ σ := Finset.single_le_sum (f := fun is => ‖fourierSymbol is ξ‖ ^ 2)
        (fun _ _ => by positivity) hnil_mem
  have hk_sub : listsLen (n := n) k ⊆ listsUpTo (n := n) k := by
    intro l hl
    rw [mem_listsUpTo, mem_listsLen] at *
    omega
  have hσk : (2 * Real.pi) ^ (2 * k) * ‖ξ‖ ^ (2 * k) ≤ σ := by
    calc (2 * Real.pi) ^ (2 * k) * ‖ξ‖ ^ (2 * k)
        = ∑ is ∈ listsLen (n := n) k, ‖fourierSymbol is ξ‖ ^ 2 :=
          (sum_listsLen_fourierSymbol_sq k ξ).symm
      _ ≤ σ := Finset.sum_le_sum_of_subset_of_nonneg hk_sub fun _ _ _ => by positivity
  have hnn : (0 : ℝ) ≤ ‖ξ‖ ^ (2 * k) := by positivity
  have hnorm_le : ‖ξ‖ ^ (2 * k) ≤ σ := by
    have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ (2 * k) :=
      one_le_pow₀ (by linarith [Real.pi_gt_three])
    calc ‖ξ‖ ^ (2 * k) = 1 * ‖ξ‖ ^ (2 * k) := (one_mul _).symm
      _ ≤ (2 * Real.pi) ^ (2 * k) * ‖ξ‖ ^ (2 * k) := by
          exact mul_le_mul_of_nonneg_right h2pi hnn
      _ ≤ σ := hσk
  have h3 : 1 + ‖ξ‖ ^ (2 * k) ≤ 2 * σ := by linarith [hσ1, hnorm_le]
  have hQ : fourierWeight (k : ℝ) ξ ^ 2 ≤ (2 : ℝ) ^ (k + 2) * σ := by
    have hpk : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    have htk : (0 : ℝ) ≤ ‖ξ‖ ^ k := pow_nonneg (norm_nonneg ξ) k
    have ht2 : ‖ξ‖ ^ (2 * k) = ‖ξ‖ ^ k * ‖ξ‖ ^ k := by
      rw [← pow_add]; congr 1; ring
    have h2 : (1 + ‖ξ‖ ^ k) ^ 2 ≤ 2 * (1 + ‖ξ‖ ^ (2 * k)) := by
      nlinarith [sq_nonneg (1 - ‖ξ‖ ^ k), ht2]
    calc fourierWeight (k : ℝ) ξ ^ 2 ≤ (2 : ℝ) ^ k * (1 + ‖ξ‖ ^ k) ^ 2 :=
          fourierWeight_sq_le (n := n) k ξ
      _ ≤ (2 : ℝ) ^ k * (2 * (1 + ‖ξ‖ ^ (2 * k))) := mul_le_mul_of_nonneg_left h2 hpk
      _ = (2 : ℝ) ^ (k + 1) * (1 + ‖ξ‖ ^ (2 * k)) := by rw [pow_succ']; ring
      _ ≤ (2 : ℝ) ^ (k + 1) * (2 * σ) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (2 : ℝ) ^ (k + 2) * σ := by rw [pow_succ']; ring
  have hwk : (0 : ℝ) < fourierWeight (k : ℝ) ξ ^ 2 := by
    have := fourierWeight_pos (k : ℝ) ξ; positivity
  have hsplit : ∑ is ∈ listsUpTo (n := n) k, ‖hkQuotSymbol k is ξ‖ ^ 2
      = σ * (fourierWeight (k : ℝ) ξ ^ 2)⁻¹ := by
    rw [show ∑ is ∈ listsUpTo (n := n) k, ‖hkQuotSymbol k is ξ‖ ^ 2
        = ∑ is ∈ listsUpTo (n := n) k, ‖fourierSymbol is ξ‖ ^ 2 *
            (fourierWeight (k : ℝ) ξ ^ 2)⁻¹ from
      Finset.sum_congr rfl fun is _ => by
        rw [norm_hkQuotSymbol_sq k is ξ, div_eq_mul_inv]]
    rw [← Finset.sum_mul]
  rw [hsplit, le_mul_inv_iff₀ hwk]
  calc (1 / (2 : ℝ) ^ (k + 2)) * fourierWeight (k : ℝ) ξ ^ 2
      ≤ (1 / (2 : ℝ) ^ (k + 2)) * ((2 : ℝ) ^ (k + 2) * σ) :=
        mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = σ := by field_simp

end

end LeanProject.PDE
