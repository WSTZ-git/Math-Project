import MathNote.PDE.TimeCalculus.OtherSpaces

/-!
# `theorem:ch05-抽象微积分` 的 `p = ∞` 情形

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-抽象微积分`，Evans §5.9 定理 2）。

`OtherSpaces.abstractCalculus` 只覆盖 `1 ≤ p < ∞`（其陈述带 `p ≠ ∞`）。
本文件补上 `p = ∞`：

`u ∈ W^{1,∞}(0,T;X)` ⇒ 存在连续代表元 `ut`（`u =ᵐ ut`），满足
`ut t = ut s + ∫_s^t u'`，且
`max_{0≤t≤T}‖ut t‖ ≤ C ‖u‖_{W^{1,∞}}`，`C` 只依赖 `T`。

证明思路：把 `u` 也看成 `W^{1,1}` 的元素（`L^∞(0,T;X) ⊆ L^1(0,T;X)`，区间长度有限），
套 `abstractCalculus`（`p = 1`）得连续代表元与微积分基本定理，其 (iii) 给出
`‖ut t‖ ≤ C ∫_0^T (‖u‖+‖u'‖)`；再用「`L¹` 范数 ≤ 长度 × `L^∞` 范数」把右端换成
`T·‖(u,u')‖_{L^∞}`，即 `T·w1pTimeESSupNorm`。 -/

open MeasureTheory Filter
open scoped Topology ENNReal

set_option linter.style.haveILetI false

namespace LeanProject.PDE
namespace otherSpaces

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
/-- **`L^∞(0,T;X)` 的范数控制 `w1pTimeNorm 1`**：
`w1pTimeNorm 1 T u v ≤ T * (w1pTimeESSupNorm T u v).toReal`。 -/
theorem w1pTimeNorm_one_le_mul_eLpNormEssSup {T : ℝ} (hT : 0 < T)
    {u v : ℝ → X} (hu : MemLpTime ∞ T u) (hv : MemLpTime ∞ T v) :
    w1pTimeNorm 1 T u v ≤ T * (w1pTimeESSupNorm T u v).toReal := by
  set μ : Measure ℝ := volume.restrict (Set.Ioo 0 T) with hμ
  have hμuniv : μ Set.univ = ENNReal.ofReal T := by
    rw [hμ, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  letI : IsFiniteMeasure μ := ⟨by rw [hμuniv]; exact ENNReal.ofReal_lt_top⟩
  have hmem : MemLp (fun t => ‖u t‖ + ‖v t‖) ∞ μ := (hu.norm).add hv.norm
  have hEtop : w1pTimeESSupNorm T u v ≠ ⊤ := by
    unfold w1pTimeESSupNorm
    rw [← hμ]
    exact hmem.eLpNorm_ne_top
  have hbound : ∀ᵐ t ∂μ, ‖u t‖ + ‖v t‖ ≤ (w1pTimeESSupNorm T u v).toReal := by
    have h := ae_le_eLpNormEssSup (μ := μ) (f := fun t => ‖u t‖ + ‖v t‖)
    have hE : eLpNormEssSup (fun t => ‖u t‖ + ‖v t‖) μ = w1pTimeESSupNorm T u v := by
      rw [← eLpNorm_exponent_top hmem.aestronglyMeasurable]
      unfold w1pTimeESSupNorm
      rw [← hμ]
    filter_upwards [h] with t ht
    rw [hE] at ht
    have hft : ‖(fun t => ‖u t‖ + ‖v t‖) t‖ₑ = ENNReal.ofReal (‖u t‖ + ‖v t‖) := by
      rw [Real.eNorm_eq_ofReal]
      positivity
    rw [hft] at ht
    exact (ENNReal.ofReal_le_iff_le_toReal hEtop).mp ht
  have hint : Integrable (fun t => ‖u t‖ + ‖v t‖) μ := hmem.integrable le_top
  have hconst : Integrable (fun _ : ℝ => (w1pTimeESSupNorm T u v).toReal) μ :=
    integrable_const _
  have hle : ∫ t, (‖u t‖ + ‖v t‖) ∂μ ≤
      ∫ _t, (w1pTimeESSupNorm T u v).toReal ∂μ :=
    integral_mono_ae hint hconst hbound
  have hconst2 : ∫ _t, (w1pTimeESSupNorm T u v).toReal ∂μ
      = T * (w1pTimeESSupNorm T u v).toReal := by
    rw [integral_const]
    simp only [Measure.real, hμ, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hT.le, smul_eq_mul]
  have hnormeq : w1pTimeNorm 1 T u v = ∫ t, (‖u t‖ + ‖v t‖) ∂μ := by
    rw [w1pTimeNorm, hμ]
    simp [Real.rpow_one]
  rw [hnormeq, ← hconst2]
  exact hle

/-- **抽象空间中的微积分（`p = ∞`）**（`theorem:ch05-抽象微积分`）。

设 `u ∈ W^{1,∞}(0,T;X)`，`v = u'`。则存在连续代表元 `ut`：

(i) `u =ᵐ ut`（即在一个零测集上重新定义后 `u ∈ C([0,T];X)`）；
(ii) 对一切 `0 ≤ s ≤ t ≤ T`，`ut t = ut s + ∫_s^t v`；
(iii) `max_{0≤t≤T}‖u(t)‖ ≤ C‖u‖_{W^{1,∞}(0,T;X)}`，`C` 只依赖于 `T`
（右端的 `W^{1,∞}` 范数即 `w1pTimeESSupNorm T u v = ess sup (‖u‖+‖u'‖)`）。

证明：`L^∞(0,T;X) ⊆ L^1(0,T;X)`（区间有限），故 `u ∈ W^{1,1}`；套
`abstractCalculus`（`p = 1`）得 `ut` 与 (i)(ii) 及 `‖ut t‖ ≤ C ∫(‖u‖+‖u'‖)`，
再用 `w1pTimeNorm_one_le_mul_eLpNormEssSup` 把 `∫(‖u‖+‖u'‖)` 换成 `T·ess sup`。 -/
theorem abstractCalculus_top {T : ℝ} (hT : 0 < T) [CompleteSpace X]
    {u v : ℝ → X} (hu : MemW1pTime ∞ T u) (hv : HasWeakDerivTime T u v)
    (hvLp : MemLpTime ∞ T v) :
    ∃ ut : ℝ → X, MemCTime T ut ∧
      u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ut t = ut s + ∫ τ in s..t, v τ) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T,
        ‖ut t‖ ≤ C * (w1pTimeESSupNorm T u v).toReal := by
  classical
  have h1 : (1 : ℝ≥0∞) ≤ ∞ := le_top
  have hu1 : MemW1pTime 1 T u :=
    ⟨hu.1.mono_exponent h1, v, hv, hvLp.mono_exponent h1⟩
  obtain ⟨ut, hcont, hae, hFTC, C, hCpos, hC⟩ :=
    abstractCalculus (X := X) hT (p := 1) (by norm_num) (by simp) hu1 hv
      (hvLp.mono_exponent h1)
  refine ⟨ut, hcont, hae, hFTC, C * T, mul_pos hCpos hT, fun t ht => ?_⟩
  have hnorm := w1pTimeNorm_one_le_mul_eLpNormEssSup (X := X) hT hu.1 hvLp
  calc ‖ut t‖ ≤ C * w1pTimeNorm 1 T u v := hC t ht
    _ ≤ C * (T * (w1pTimeESSupNorm T u v).toReal) :=
        mul_le_mul_of_nonneg_left hnorm hCpos.le
    _ = (C * T) * (w1pTimeESSupNorm T u v).toReal := by ring

end otherSpaces
end LeanProject.PDE
