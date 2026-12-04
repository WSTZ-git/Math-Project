import Mathlib
import MathNote.PDE.WeakDeriv.Sobolev

/-!
# 微分同胚下的换元公式（M4 准备）

对应 LaTeX：`Chapter-05/section-03.tex`，`proposition:ch05-复合Wkp` 的 Step 5。

命题的 `Lᵖ` 估计依赖变量替换

`∫_B |D^β u(y)|^p dy = ∫_W |D^β u(Φ x)|^p |det DΦ(x)| dx`

本文件把 mathlib 的 `integral_target_eq_integral_abs_det_fderiv_smul`
特化到"开集之间的微分同胚"这一场景，作为该估计的基石。

## 说明

`Φ : OpenPartialHomeomorph E E` 就是"两个开集之间的同胚"，其 `source`、`target`
分别对应命题中的 `W`、`B`。`C^k` 条件用 `HasFDerivAt` 在 `source` 上逐点给出。
-/

open MeasureTheory
open scoped ENNReal Topology

namespace LeanProject.PDE

variable {n : ℕ}

/-- **微分同胚换元公式（Bochner 积分形式）。**

`∫_B u(y) dy = ∫_W u(Φ x) · |det DΦ(x)| dx`，其中 `W = Φ.source`，`B = Φ.target`。 -/
theorem integral_target_eq_integral_abs_det_fderiv_mul
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ∀ x ∈ Φ.source, HasFDerivAt Φ (fderiv ℝ Φ x) x)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ y in Φ.target, u y
      = ∫ x in Φ.source, |(fderiv ℝ Φ x).det| * u (Φ x) := by
  have h := integral_target_eq_integral_abs_det_fderiv_smul
    (μ := volume) (f := Φ) (f' := fun x => fderiv ℝ Φ x) hΦ u
  simpa only [smul_eq_mul] using h


/-- 换元公式的 `lintegral` 形式。 -/
theorem lintegral_target_eq_lintegral_abs_det_fderiv_mul
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ∀ x ∈ Φ.source, HasFDerivAt Φ (fderiv ℝ Φ x) x)
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ y in Φ.target, g y
      = ∫⁻ x in Φ.source, ENNReal.ofReal |(fderiv ℝ Φ x).det| * g (Φ x) := by
  have himg : Φ '' Φ.source = Φ.target := PartialEquiv.image_source_eq_target Φ.toPartialEquiv
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) (f := Φ)
    (f' := fun x => fderiv ℝ Φ x) Φ.open_source.measurableSet
    (fun x hx => (hΦ x hx).hasFDerivWithinAt) Φ.injOn g
  rw [← himg]
  exact h

/-- **`Lᵖ` 换元估计**：若逆映射的 Jacobi 行列式有界，则
`∫_W |u∘Φ|^p ≤ C · ∫_B |u|^p`。

这是 LaTeX 命题 Step 5 中 `(eq:ch05-复合Lp0)` 一般 `p` 的形式。 -/
theorem lintegral_comp_pow_le
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΨ : ∀ y ∈ Φ.symm.source, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm y) y)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : Measurable u) (p : ℝ) {C : ℝ≥0∞}
    (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ Φ.symm y).det| ≤ C) :
    ∫⁻ y in Φ.source, ENNReal.ofReal (|u (Φ y)| ^ p)
      ≤ C * ∫⁻ x in Φ.target, ENNReal.ofReal (|u x| ^ p) := by
  have hsrc : Φ.symm.source = Φ.target := Φ.symm_source
  have htgt : Φ.symm.target = Φ.source := Φ.symm_target
  have h := lintegral_target_eq_lintegral_abs_det_fderiv_mul Φ.symm hΨ
    (fun x => ENNReal.ofReal (|u (Φ x)| ^ p))
  simp only [hsrc, htgt] at h
  rw [h]
  calc ∫⁻ x in Φ.target, ENNReal.ofReal |(fderiv ℝ Φ.symm x).det| *
          ENNReal.ofReal (|u (Φ (Φ.symm x))| ^ p)
      = ∫⁻ x in Φ.target, ENNReal.ofReal |(fderiv ℝ Φ.symm x).det| *
          ENNReal.ofReal (|u x| ^ p) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem Φ.open_target.measurableSet] with x hx
        rw [Φ.right_inv hx]
    _ ≤ ∫⁻ x in Φ.target, C * ENNReal.ofReal (|u x| ^ p) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem Φ.open_target.measurableSet] with x hx
        gcongr
        exact hC x (by rw [hsrc]; exact hx)
    _ = C * ∫⁻ x in Φ.target, ENNReal.ofReal (|u x| ^ p) :=
        lintegral_const_mul C (by fun_prop)

/-- **命题的 k = 0 情形（`Lᵖ` 复合估计）**：

`‖u∘Φ‖_{Lᵖ(W)} ≤ C^{1/p} · ‖u‖_{Lᵖ(B)}`，其中 `C` 是逆映射 Jacobi 行列式的界。

这是 `proposition:ch05-复合Wkp` 中 `(eq:ch05-复合Lp0)` 的 `eLpNorm` 形式。 -/
theorem eLpNorm_comp_le (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΨ : ∀ y ∈ Φ.symm.source, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm y) y)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Measurable u)
    (hu' : AEStronglyMeasurable (fun y => u (Φ y)) (volume.restrict Φ.source))
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) {C : ℝ≥0∞}
    (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ Φ.symm y).det| ≤ C) :
    eLpNorm (fun y => u (Φ y)) p (volume.restrict Φ.source)
      ≤ C ^ (1 / p.toReal) * eLpNorm u p (volume.restrict Φ.target) := by
  have hpow : ∀ {s : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ},
      ∫⁻ x in s, ‖v x‖ₑ ^ p.toReal = ∫⁻ x in s, ENNReal.ofReal (|v x| ^ p.toReal) := by
    intro s v
    apply lintegral_congr
    intro x
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hu',
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hu.stronglyMeasurable.aestronglyMeasurable,
    hpow, hpow]
  have hineq := lintegral_comp_pow_le Φ hΨ u hu (p := p.toReal) hC
  calc (∫⁻ y in Φ.source, ENNReal.ofReal (|u (Φ y)| ^ p.toReal)) ^ (1 / p.toReal)
      ≤ (C * ∫⁻ x in Φ.target, ENNReal.ofReal (|u x| ^ p.toReal)) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hineq (by positivity)
    _ = C ^ (1 / p.toReal)
          * (∫⁻ x in Φ.target, ENNReal.ofReal (|u x| ^ p.toReal)) ^ (1 / p.toReal) :=
        ENNReal.mul_rpow_of_nonneg C _ (by positivity)


/-- **`Lᵖ` 成员性在微分同胚复合下保持**：`u ∈ Lᵖ(B) ⟹ u∘Φ ∈ Lᵖ(W)`。

这是命题 `k = 0` 情形的完整陈述。 -/
theorem memLp_comp (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΨ : ∀ y ∈ Φ.symm.source, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm y) y)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Measurable u)
    (hu' : AEStronglyMeasurable (fun y => u (Φ y)) (volume.restrict Φ.source))
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) {C : ℝ≥0∞}
    (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ Φ.symm y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    (hu_mem : MemLp u p (volume.restrict Φ.target)) :
    MemLp (fun y => u (Φ y)) p (volume.restrict Φ.source) := by
  have h := eLpNorm_comp_le Φ hΨ hu hu' hp0 hptop hC
  have hfin : C ^ (1 / p.toReal) * eLpNorm u p (volume.restrict Φ.target) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCtop)
      hu_mem
  exact lt_of_le_of_lt h hfin



/-- **`k = 0` 情形在 Sobolev 空间层面**：`u ∈ W^{0,p}(B) = Lᵖ(B) ⟹ u∘Φ ∈ W^{0,p}(W)`。 -/
theorem MemWkpOn.comp_zero (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΨ : ∀ y ∈ Φ.symm.source, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm y) y)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Measurable u)
    (hu' : AEStronglyMeasurable (fun y => u (Φ y)) (volume.restrict Φ.source))
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) {C : ℝ≥0∞}
    (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ Φ.symm y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    (h : MemWkpOn p 0 Φ.target u) :
    MemWkpOn p 0 Φ.source (fun y => u (Φ y)) := by
  rw [memWkpOn_zero_iff] at h ⊢
  exact memLp_comp Φ hΨ hu hu' hp0 hptop hC hCtop h

end LeanProject.PDE
