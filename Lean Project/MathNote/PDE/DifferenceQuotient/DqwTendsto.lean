import MathNote.PDE.Compactness.Compactness
import MathNote.PDE.DifferenceQuotient.DifferenceQuotient

/-!
# 「取极限第一步」的独立存放处

本文件只是把原来放在 `DifferenceQuotientW1p.lean` 中的
`tendsto_integral_mul_diffQuot`（`∫ u · D^h φ → ∫ u · ∂_i φ`）**原样搬出**，
目的是打破导入环：

`DifferenceQuotientW1p.lean` 需要在文件内部引用 `DqwLimit.lean` 及其下游
（`dqw_local_diffQuot_bound`、`dqw_global_ae_limit`、配对收敛砖等），
而 `DqwW1pRiesz.lean` 原先 import 了 `DifferenceQuotientW1p`。现在把
`DqwW1pRiesz` 需要的唯一一条引理（`tendsto_integral_mul_diffQuot`）放到本文件
（只依赖 `Compactness` 与 `DifferenceQuotient`，二者都在 `DifferenceQuotientW1p`
的上游），于是 `DqwW1pRiesz` 改 import 本文件，导入环解除。

本文件零 `sorry`。 -/

open MeasureTheory
open Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 取极限第一步：`∫ u · D^h φ → ∫ u · ∂_i φ` -/

set_option maxHeartbeats 1600000 in
/-- **差商与局部可积函数配对后的极限**：`∫ u · D^h φ → ∫ u · ∂_i φ`（`h → 0`，`h ≠ 0`）。

这是 Evans 5.8.2 定理 (ii) 证明里「让 `h → 0`」的一半：由差商的分部积分公式
`∫ u · D^h φ = -∫ D^{-h}u · φ`（`integral_diffQuot_mul`），另一半只需
`∫ D^{-h}u · φ → ∫ g φ`；这一半（`u` 与光滑 `φ` 的配对）由控制收敛定理给出。

证明：设 `M` 是 `∂_iφ` 的整体上界（`φ` 光滑紧支撑，`∂_iφ` 亦然）。由
`diffQuot_eq_intervalIntegral_of_contDiff`，
`D^h φ x = ∫_0^1 ∂_iφ (x + t h eᵢ) dt`，故 `‖D^h φ x‖ ≤ M` 对一切 `h ≠ 0`、`x` 成立；
且 `|h| < 1` 时 `D^h φ` 在 `tsupport φ + closedBall 0 1 ⊆ K'` 之外为 `0`。
于是 `x ↦ ‖K'.indicator u x‖ * M` 是控制函数（`u` 在紧集 `K'` 上可积），
逐点极限 `D^h φ x → ∂_iφ x` 由 `tendsto_diffQuot_nhdsNE` 给出。 -/
theorem tendsto_integral_mul_diffQuot {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LocallyIntegrable u volume) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hc : HasCompactSupport φ) (i : Fin n) :
    Tendsto (fun h : ℝ => ∫ x, u x * diffQuot i h φ x)
      (nhdsWithin (0 : ℝ) {h : ℝ | h ≠ 0} ⊓ Filter.principal {h : ℝ | |h| < 1})
      (nhds (∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))) := by
  classical
  obtain ⟨M, hM⟩ := HasCompactSupport.exists_bound_of_continuous
    (hasCompactSupport_fderiv_apply hc (EuclideanSpace.single i 1))
    (continuous_fderiv_apply hφ (EuclideanSpace.single i 1))
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  -- `tsupport φ` 含于闭球 `closedBall 0 R`
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hR' : ∀ x ∈ tsupport φ, ‖x‖ ≤ R := by
    intro x hx
    have h1 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := hR hx
    simpa using h1
  -- 紧集 `K' = closedBall 0 (R+1)`
  set K' : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1) with hK'def
  have hK' : IsCompact K' := isCompact_closedBall _ _
  have hsub : tsupport φ ⊆ K' := by
    intro x hx
    have h1 : ‖x‖ ≤ R := hR' x hx
    simp only [hK'def, Metric.mem_closedBall, dist_zero_right]
    linarith
  -- `D^h φ` 的一致界
  have hDbound : ∀ h : ℝ, h ≠ 0 → ∀ x : EuclideanSpace ℝ (Fin n), ‖diffQuot i h φ x‖ ≤ M := by
    intro h hh x
    rw [diffQuot_eq_intervalIntegral_of_contDiff hφ hh x]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := M)
      (f := fun t : ℝ => iterDeriv φ [i] (x + t • shiftVec i h))
      (fun t _ => hM (x + t • shiftVec i h))
    simpa using hb
  -- 在 `K'` 外差商为零
  have hzero : ∀ h : ℝ, |h| < 1 → ∀ x : EuclideanSpace ℝ (Fin n), x ∉ K' →
      diffQuot i h φ x = 0 := by
    intro h hh1 x hx
    have hxnorm : R + 1 < ‖x‖ := by
      have h1 : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1) := by
        rwa [← hK'def]
      simpa using h1
    have h1 : φ x = 0 := by
      by_contra hne
      exact hx (hsub (subset_tsupport φ (Function.mem_support.mpr hne)))
    have h2 : φ (x + shiftVec i h) = 0 := by
      by_contra hne
      have hy : x + shiftVec i h ∈ tsupport φ :=
        subset_tsupport φ (Function.mem_support.mpr hne)
      have hb : ‖x + shiftVec i h‖ ≤ R := hR' _ hy
      have hsplit : ‖x‖ ≤ ‖x + shiftVec i h‖ + ‖shiftVec i h‖ := by
        calc ‖x‖ = ‖(x + shiftVec i h) - shiftVec i h‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖x + shiftVec i h‖ + ‖shiftVec i h‖ := norm_sub_le _ _
      rw [shiftVec_norm] at hsplit
      linarith
    rw [diffQuot_def, h1, h2, sub_self, zero_div]
  -- 控制函数可积
  have hbound_int : Integrable (fun x => ‖(K'.indicator u) x‖ * M) volume := by
    have h1 : Integrable (K'.indicator u) volume :=
      (hu.integrableOn_isCompact hK').integrable_indicator hK'.measurableSet
    exact h1.norm.mul_const M
  -- 过滤器上的「`h ≠ 0` 且 `|h| < 1`」
  have hev : ∀ᶠ h : ℝ in (nhdsWithin (0 : ℝ) {h : ℝ | h ≠ 0} ⊓
      Filter.principal {h : ℝ | |h| < 1}), h ≠ 0 ∧ |h| < 1 := by
    have h1 : ∀ᶠ h : ℝ in (nhdsWithin (0 : ℝ) {h : ℝ | h ≠ 0} ⊓
        Filter.principal {h : ℝ | |h| < 1}), h ≠ 0 :=
      Filter.Eventually.filter_mono inf_le_left self_mem_nhdsWithin
    have h2 : ∀ᶠ h : ℝ in (nhdsWithin (0 : ℝ) {h : ℝ | h ≠ 0} ⊓
        Filter.principal {h : ℝ | |h| < 1}), |h| < 1 :=
      Filter.Eventually.filter_mono inf_le_right
        (Filter.eventually_principal.2 (fun h hh => hh))
    exact h1.and h2
  refine tendsto_integral_filter_of_dominated_convergence
    (l := nhdsWithin (0 : ℝ) {h : ℝ | h ≠ 0} ⊓ Filter.principal {h : ℝ | |h| < 1})
    (μ := volume) (F := fun h x => u x * diffQuot i h φ x)
    (f := fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
    (fun x => ‖(K'.indicator u) x‖ * M) ?_ ?_ hbound_int ?_
  · -- 可测性
    filter_upwards with h
    have hcont : Continuous fun x => diffQuot i h φ x := by
      have h1 : Continuous fun x => φ (translate i h x) :=
        hφ.continuous.comp (continuous_id.add continuous_const)
      have h2 : Continuous fun x => (φ (translate i h x) - φ x) / h :=
        h1.sub hφ.continuous |>.div_const h
      simpa [diffQuot, translate] using h2
    exact hu.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  · -- 逐点控制
    filter_upwards [hev] with h hh
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [norm_mul]
    by_cases hx : x ∈ K'
    · rw [Set.indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_left (hDbound h hh.1 x) (norm_nonneg _)
    · rw [hzero h hh.2 x hx]
      simp [Set.indicator_of_notMem hx]
  · -- 逐点收敛
    refine Filter.Eventually.of_forall (fun x => ?_)
    have hd : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)).differentiableAt
    have h1 : Tendsto (fun h : ℝ => diffQuot i h φ x) (nhdsWithin (0 : ℝ) {h : ℝ | h ≠ 0})
        (nhds ((fderiv ℝ φ x) (EuclideanSpace.single i 1))) :=
      tendsto_diffQuot_nhdsNE hd i
    exact (h1.const_mul (u x)).mono_left inf_le_left


end LeanProject.PDE
