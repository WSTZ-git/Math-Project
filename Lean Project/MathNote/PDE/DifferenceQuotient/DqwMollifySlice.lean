import MathNote.PDE.DifferenceQuotient.DqwSliceW1p
import MathNote.PDE.Tools.LpTools

/-!
# 磨光与差商交换、磨光的 `Lᵖ` 压缩

本文件为 `memW1p_of_diffQuot_bounded`（`DifferenceQuotientW1p.lean`）收尾路线
（模块 docstring 第 4.4 节的「磨光 + liminf」）准备路线图**第 1、2 步**：

## 1. 磨光与差商交换（`diffQuot_mollify`）

`D^h(u^ε) = (D^h u)^ε`。这是「差商」与「平移不变算子」的交换性：磨光是
卷积 `u^ε(x) = ∫ η_ε(x-y) u(y) dy`，作代换 `y ↦ y - h eᵢ` 即得。配套的
可积性砖块是 `integrable_molKernel_mul`（磨光核有界、支集在 `2ε` 球内，
`f` 局部可积 ⟹ 乘积可积）。

## 2. 磨光的 `Lᵖ` 压缩性（`eLpNorm_diffQuot_mollify_le`）

由 1 与 `lpTools_eLpNorm_mollify_le` 立得
`‖D^h(u^ε)‖_{Lᵖ} ≤ ‖D^h u‖_{Lᵖ}`：于是差商的一致 `Lᵖ` 界可以**免费**转移给磨光函数。

把这两块与 `DqwSliceW1p.dqw_jensen_slice` 合起来（`dqw_jensen_slice_mollify`）：

`∫⁻ t, ‖D^h(u^ε)(sliceAt i x t)‖ₑ ^ r ≤ ∫⁻ t, ‖∂ᵢ(u^ε)(sliceAt i x t)‖ₑ ^ r`

即「逐条直线的 Jensen 界」对磨光函数成立——这正是路线图第 3 步。
-/

open MeasureTheory Filter
open scoped Topology ENNReal Convolution Pointwise

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 磨光核的界与乘积可积性 -/

/-- 磨光核的全局界：`‖η_ε‖ ≤ (∫η_ε)⁻¹`（bump 取值于 `[0,1]`）。 -/
theorem molKernel_norm_le (ε : ℝ) (hε : 0 < ε) (y : EuclideanSpace ℝ (Fin n)) :
    ‖molKernel (n := n) ε hε y‖ ≤ (molNorm (n := n) ε hε)⁻¹ := by
  have h1 : (molBump (n := n) ε hε : EuclideanSpace ℝ (Fin n) → ℝ) y ≤ 1 :=
    ContDiffBump.le_one (molBump (n := n) ε hε)
  have h2 : (0 : ℝ) ≤ (molNorm (n := n) ε hε)⁻¹ :=
    inv_nonneg.mpr (molNorm_pos ε hε).le
  rw [Real.norm_eq_abs, abs_of_nonneg (molKernel_nonneg ε hε y), molKernel]
  calc (molBump (n := n) ε hε : EuclideanSpace ℝ (Fin n) → ℝ) y
        * (molNorm (n := n) ε hε)⁻¹
      ≤ 1 * (molNorm (n := n) ε hε)⁻¹ := mul_le_mul_of_nonneg_right h1 h2
    _ = (molNorm (n := n) ε hε)⁻¹ := one_mul _

/-- **磨光核与局部可积函数的乘积可积**：
`y ↦ η_ε(z - y) f y ∈ L¹`（核有界、支集在 `B(z, 2ε)` 内，`f` 局部可积）。 -/
theorem integrable_molKernel_mul {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyIntegrable f volume) (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y => molKernel (n := n) ε hε (z - y) * f y) volume := by
  have hzero : ∀ y : EuclideanSpace ℝ (Fin n), y ∉ Metric.closedBall z (2 * ε) →
      molKernel (n := n) ε hε (z - y) * f y = 0 := by
    intro y hy
    have h2 : 2 * ε < ‖z - y‖ := by
      rw [Metric.mem_closedBall, not_le] at hy
      rwa [norm_sub_rev]
    rw [molKernel_eq_zero_of_le_dist ε hε (le_of_lt h2), zero_mul]
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ hzero
  refine Integrable.mono' (μ := volume.restrict (Metric.closedBall z (2 * ε)))
    (g := fun y => (molNorm (n := n) ε hε)⁻¹ * ‖f y‖) ?_ ?_ ?_
  · exact (hf.integrableOn_isCompact (isCompact_closedBall z (2 * ε))).norm.const_mul _
  · exact ((continuous_molKernel ε hε).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
  · filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (molKernel_norm_le ε hε (z - y)) (norm_nonneg _)

/-! ## 2. 磨光与差商交换 -/

/-- **磨光与差商交换**：`D^h(u^ε) = (D^h u)^ε`。

证明：`u^ε(x + h eᵢ) = ∫ y, η_ε(x + h eᵢ - y) u y dy`，作代换 `y ↦ y - h eᵢ`
得 `= ∫ y, η_ε(x - y) u(y + h eᵢ) dy`；于是
`(u^ε(x + h eᵢ) - u^ε(x))/h = ∫ y, η_ε(x - y) (u(y + h eᵢ) - u(y))/h dy`。 -/
theorem diffQuot_mollify (i : Fin n) {h ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyIntegrable f volume) :
    diffQuot i h (mollify (n := n) ε hε f) = mollify (n := n) ε hε (diffQuot i h f) := by
  funext x
  have hint : ∀ z : EuclideanSpace ℝ (Fin n),
      Integrable (fun y => molKernel (n := n) ε hε (z - y) * f y) volume :=
    fun z => integrable_molKernel_mul hf ε hε z
  -- 平移：`∫ y, η(x + h e - y) f y = ∫ y, η(x - y) f (y + h e)`
  have hshift : (∫ y, molKernel (n := n) ε hε (x + shiftVec i h - y) * f y)
      = ∫ y, molKernel (n := n) ε hε (x - y) * f (y + shiftVec i h) := by
    have hsub := integral_sub_right_eq_self (μ := volume)
      (fun z : EuclideanSpace ℝ (Fin n) =>
        molKernel (n := n) ε hε (x - z) * f (z + shiftVec i h)) (shiftVec i h)
    rw [← hsub]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [show x + shiftVec i h - y = x - (y - shiftVec i h) by abel,
      show y - shiftVec i h + shiftVec i h = y by abel]
  -- 第二个积分的可积性
  have hI2 : Integrable (fun y =>
      molKernel (n := n) ε hε (x - y) * f (y + shiftVec i h)) volume := by
    have h1 := (hint (x + shiftVec i h)).comp_sub_right (-shiftVec i h)
    refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [show x + shiftVec i h - (y - -shiftVec i h) = x - y by abel,
      show y - -shiftVec i h = y + shiftVec i h by abel]
  simp only [diffQuot_def, mollify]
  rw [hshift, ← integral_sub hI2 (hint x), ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  ring

/-- **差商的磨光的 `Lᵖ` 压缩性**：`‖D^h(u^ε)‖_{Lᵖ} ≤ ‖D^h u‖_{Lᵖ}`。 -/
theorem eLpNorm_diffQuot_mollify_le (i : Fin n) {h ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hptop : p ≠ ⊤) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyIntegrable f volume) (hmem : MemLp (diffQuot i h f) p volume) :
    eLpNorm (diffQuot i h (mollify (n := n) ε hε f)) p volume
      ≤ eLpNorm (diffQuot i h f) p volume := by
  rw [diffQuot_mollify i hε hf]
  exact lpTools_eLpNorm_mollify_le ε hε hp hptop hmem

/-! ## 3. 磨光函数的逐线 Jensen 界 -/

/-- **磨光函数的逐线 Jensen 界**：对 `C¹` 函数 `u` 已证（`dqw_jensen_slice`），
磨光函数正是 `C^∞` 的，故直接可用。 -/
theorem dqw_jensen_slice_mollify (i : Fin n) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyIntegrable f volume)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 1 ≤ r) {h : ℝ} (hh : 0 < h) :
    ∫⁻ t, ‖diffQuot i h (mollify (n := n) ε hε f) (sliceAt i x t)‖ₑ ^ r
      ≤ ∫⁻ t, ‖(fderiv ℝ (mollify (n := n) ε hε f) (sliceAt i x t))
          (EuclideanSpace.single i 1)‖ₑ ^ r :=
  dqw_jensen_slice ((mollify_contDiff hf ε hε).of_le (by simp)) i x hr hh

end LeanProject.PDE
