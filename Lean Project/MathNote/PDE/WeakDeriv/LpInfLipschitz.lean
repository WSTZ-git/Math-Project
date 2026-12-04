import MathNote.PDE.WeakDeriv.LipBound
import MathNote.PDE.WeakDeriv.ZeroGradient
import MathNote.PDE.Holder.Holder
import MathNote.PDE.Approximation.Approximation
import MathNote.PDE.Extension.Extension
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# `‖g‖_{L^∞} ≤ [f]_{C^{0,1}}`：弱导数被 Lipschitz 半范数控制（B′ 段）

对应 LaTeX：`Chapter-05/section-04.tex` 的
`\label{corollary:ch05-Wkinfty代表元}` 的 `(⟹)` 方向。

## 结论（本文件的目标）

设 `Ω` 开、`f` 在 `Ω` 上局部 Lipschitz、`g` 在 `Ω` 上局部可积，且 `g` 是 `f` 沿 `eᵢ`
的**局部弱导数**（`extHasWeakDerivOn f g Ω i`），则

`eLpNorm g ⊤ (volume.restrict Ω) ≤ holderSeminorm Ω 1 f`。

## 关于「`LocallyIntegrableOn g Ω` 是免费的」

本定理的假设 `hg : LocallyIntegrableOn g Ω volume` 在下游是**免费**的：那里的 `g` 来自
`G α`（某 `MemLp _ ⊤ (volume.restrict Ω)` 的成员，见 `WeakDeriv/CkLipschitzRep.lean`
的 `extMemWkpOnLoc_exists_iterDeriv_locallyLipschitzOn` 的第三项结论），而
`MemLp f ⊤ μ → LocallyIntegrableOn f Ω`（`WeakDeriv/WeakDerivOn.lean` 的
`ext_locallyIntegrableOn_of_memLp`）。所以把局部可积列为假设不损失一般性。

## 本定理**不需要** Rademacher 定理

证明只用三件事：(i) `f` 的 Lipschitz 常数可取 `(holderSeminorm Ω 1 f).toReal`
（`WeakDeriv/LipBound.lean` 的 `abs_sub_le_toReal_holderSeminorm_one`）；
(ii) 弱导数恒等式沿坐标方向的**差商**形式；(iii) 测度论（控制收敛）。
**不**使用「Lipschitz 函数几乎处处 Fréchet 可微」（Rademacher），也不使用 ACL 重建。

## 证明路线

1. **差商恒等式**（`wkInf_integral_differenceQuotient`）：对光滑紧支撑的 `ψ`（`tsupport ψ ⊆ Ω`）
   与 `h ≠ 0`，
   `∫ x, f x * ((ψ x - ψ (x - h•eᵢ))/h) = -∫ x, ((f (x + h•eᵢ) - f x)/h) * ψ x`。
   纯变量替换（`integral_sub_right_eq_self`），不含任何极限。
2. **逐点界**（`wkInf_abs_integral_quotient_le`）：`|h|` 充分小时 `x, x + h•eᵢ` 同时落在 `Ω`
   内，故由全局 Lipschitz 界得 `|(f (x + h•eᵢ) - f x)/h| ≤ C`，于是
   `|∫ x, ((f (x + h•eᵢ) - f x)/h) * ψ x| ≤ C ∫ x, |ψ x|`。
3. **取极限**（`h → 0`，控制收敛）：差商收敛到 `(fderiv ψ x) eᵢ`，得
   `|∫ x, f x * (fderiv ψ x) eᵢ| ≤ C ∫ x, |ψ x|`。
4. 与弱导数恒等式 `∫ f ∂ᵢψ = -∫ g ψ` 合并：`|∫ x, g x * ψ x| ≤ C ∫ x, |ψ x|`。

## 与笔记的对应

本文件是「局部层 `extMemWkpOnLoc` 才是笔记 $W^{k,\infty}$ 的对应物」这一解读下的
`|α| = k` 单项估计：笔记 `section-04.tex:1132` 的 `[v]_{C^{0,1}(\overline U)}` 就是
`holderSeminorm U 1 v`，而 `D^α u` 在 `|α| = k`（`α = β + eᵢ`）时正是 `D^β ṽ` 的弱导数。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- 第 `i` 个坐标方向的单位向量 `eᵢ = EuclideanSpace.single i 1`。 -/
noncomputable abbrev wkInfDir (i : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1

theorem wkInfDir_norm (i : Fin n) : ‖wkInfDir i‖ = 1 := by
  simp [wkInfDir]

/-! ## 1. `f · ψ` 的连续性与可积性 -/

/-- **`f · ψ` 在 `ψ` 的支撑含于开集 `Ω` 时连续**：`f` 只在 `Ω` 上连续即可。 -/
theorem wkInf_continuous_mul_of_tsupport {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω) (hψ : Continuous ψ)
    (hsub : tsupport ψ ⊆ Ω) : Continuous (fun x => f x * ψ x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport ψ
  · exact (hf.continuousAt (hΩ.mem_nhds (hsub hx))).mul hψ.continuousAt
  · have hopen : IsOpen ((tsupport ψ)ᶜ) := (isClosed_tsupport ψ).isOpen_compl
    have hzero : ∀ y ∈ (tsupport ψ)ᶜ, f y * ψ y = 0 := by
      intro y hy
      have hy0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
      rw [hy0, mul_zero]
    have hev : (fun y => f y * ψ y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hx] with y hy using hzero y hy
    exact continuousAt_const.congr hev.symm

/-- **平移后的乘积连续**：`x ↦ f (x + a) * ψ x`，只要 `x ∈ tsupport ψ` 时 `x + a ∈ Ω`。 -/
theorem wkInf_continuous_mul_shift {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω) (hψ : Continuous ψ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : ∀ x ∈ tsupport ψ, x + a ∈ Ω) :
    Continuous (fun x => f (x + a) * ψ x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport ψ
  · have h1 : Tendsto (fun y : EuclideanSpace ℝ (Fin n) => y + a) (𝓝 x) (𝓝 (x + a)) :=
      (continuous_id.add continuous_const).tendsto x
    have h2 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) => f (y + a)) x :=
      (hf.continuousAt (hΩ.mem_nhds (ha x hx))).tendsto.comp h1
    exact h2.mul hψ.continuousAt
  · have hopen : IsOpen ((tsupport ψ)ᶜ) := (isClosed_tsupport ψ).isOpen_compl
    have hzero : ∀ y ∈ (tsupport ψ)ᶜ, f (y + a) * ψ y = 0 := by
      intro y hy
      have hy0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
      rw [hy0, mul_zero]
    have hev : (fun y => f (y + a) * ψ y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hx] with y hy using hzero y hy
    exact continuousAt_const.congr hev.symm

/-- **`x ↦ f (x + a) * ψ x` 可积**（`ψ` 光滑紧支撑，`tsupport ψ ⊆ Ω`，`x + a ∈ Ω`）。 -/
theorem wkInf_integrable_mul_shift {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω)
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψc : HasCompactSupport ψ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : ∀ x ∈ tsupport ψ, x + a ∈ Ω) :
    Integrable (fun x => f (x + a) * ψ x) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hcont : Continuous (fun x => f (x + a) * ψ x) :=
    wkInf_continuous_mul_shift hΩ hf hψ.continuous ha
  exact hcont.integrable_of_hasCompactSupport
    (hψc.mono (Function.support_mul_subset_right _ _))

/-- **平移的积分不变性**：`∫ x, f x * ψ (x - a) = ∫ y, f (y + a) * ψ y`。 -/
theorem wkInf_integral_mul_sub_eq {f ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (a : EuclideanSpace ℝ (Fin n)) :
    ∫ x, f x * ψ (x - a) = ∫ x, f (x + a) * ψ x := by
  have h1 : ∫ x, (fun z : EuclideanSpace ℝ (Fin n) => f (z + a) * ψ z) (x - a)
      = ∫ z, f (z + a) * ψ z :=
    integral_sub_right_eq_self (fun z : EuclideanSpace ℝ (Fin n) => f (z + a) * ψ z) a
  have h2 : (fun x : EuclideanSpace ℝ (Fin n) =>
      (fun z : EuclideanSpace ℝ (Fin n) => f (z + a) * ψ z) (x - a))
      = (fun x : EuclideanSpace ℝ (Fin n) => f x * ψ (x - a)) := by
    funext x
    simp only [sub_add_cancel]
  rwa [h2] at h1

/-! ## 2. 差商恒等式 -/

/-- **差商恒等式**（把 `∂ᵢ` 从 `ψ` 移到 `f` 的**无极限**形式）：

设 `Ω` 开、`f` 在 `Ω` 上连续、`ψ` 光滑紧支撑且 `tsupport ψ ⊆ Ω`，
`x ∈ tsupport ψ ⟹ x + h•eᵢ ∈ Ω`。则

`∫ x, f x * ((ψ x - ψ (x - h•eᵢ))/h) = -∫ x, ((f (x + h•eᵢ) - f x)/h) * ψ x`。

这是 B′ 段的核心：它把弱导数恒等式右端的 `∂ᵢψ` 换成 `f` 的差商，而 `f` 的差商由
全局 Lipschitz 常数 `C` 控制。整条等式只是变量替换
（`integral_sub_right_eq_self`，即 `volume` 的平移不变性），不含任何极限过程。 -/
theorem wkInf_integral_differenceQuotient {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (hψc : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Ω)
    {i : Fin n} {h : ℝ} (_hh : h ≠ 0)
    (hseg : ∀ x ∈ tsupport ψ, x + h • wkInfDir i ∈ Ω) :
    ∫ x, f x * ((ψ x - ψ (x - h • wkInfDir i)) / h)
      = -∫ x, ((f (x + h • wkInfDir i) - f x) / h) * ψ x := by
  classical
  set a : EuclideanSpace ℝ (Fin n) := h • wkInfDir i with ha
  have hψcont : Continuous ψ := hψ.continuous
  have hseg' : ∀ x ∈ tsupport ψ, x + a ∈ Ω := by
    intro x hx
    rw [ha]
    exact hseg x hx
  -- 可积性
  have hI1 : Integrable (fun x => f x * ψ x) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have hcont : Continuous (fun x => f x * ψ x) :=
      wkInf_continuous_mul_of_tsupport hΩ hf hψcont hsub
    exact hcont.integrable_of_hasCompactSupport
      (hψc.mono (Function.support_mul_subset_right _ _))
  have hI2 : Integrable (fun x => f x * ψ (x - a))
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have h := (wkInf_integrable_mul_shift (a := a) hΩ hf hψ hψc hseg').comp_sub_right a
    simpa only [sub_add_cancel] using h
  have hI3 : Integrable (fun x => f (x + a) * ψ x)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    wkInf_integrable_mul_shift (a := a) hΩ hf hψ hψc hseg'
  -- 无除法的恒等式
  have hnodiv : ∫ x, f x * (ψ x - ψ (x - a)) = -∫ x, ((f (x + a) - f x) * ψ x) := by
    have hstep1 : ∫ x, f x * (ψ x - ψ (x - a))
        = (∫ x, f x * ψ x) - (∫ x, f x * ψ (x - a)) := by
      have hgoal : ∫ x, f x * (ψ x - ψ (x - a))
          = ∫ x, (f x * ψ x - f x * ψ (x - a)) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        ring
      rw [hgoal, integral_sub hI1 hI2]
    have hstep3 : (∫ x, f x * ψ x) - (∫ x, f x * ψ (x - a))
        = (∫ x, f x * ψ x) - (∫ x, f (x + a) * ψ x) := by
      rw [wkInf_integral_mul_sub_eq (f := f) (ψ := ψ) a]
    have hstep4 : (∫ x, f x * ψ x) - (∫ x, f (x + a) * ψ x)
        = -∫ x, ((f (x + a) - f x) * ψ x) := by
      have hgoal2 : (∫ x, f x * ψ x) - (∫ x, f (x + a) * ψ x)
          = ∫ x, (f x * ψ x - f (x + a) * ψ x) := by
        rw [integral_sub hI1 hI3]
      have hgoal3 : ∫ x, (f x * ψ x - f (x + a) * ψ x)
          = ∫ x, -((f (x + a) - f x) * ψ x) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        ring
      have hgoal4 : ∫ x, -((f (x + a) - f x) * ψ x)
          = -∫ x, ((f (x + a) - f x) * ψ x) := by
        rw [integral_neg]
      rw [hgoal2, hgoal3, hgoal4]
    rw [hstep1, hstep3, hstep4]
  -- 提出常数 `1/h`
  have hdiv : ∫ x, f x * ((ψ x - ψ (x - a)) / h)
      = (∫ x, f x * (ψ x - ψ (x - a))) / h := by
    have hfun : (fun x => f x * ((ψ x - ψ (x - a)) / h))
        = (fun x => f x * (ψ x - ψ (x - a)) / h) := by
      funext x; ring
    rw [hfun, integral_div]
  have hdiv2 : ∫ x, ((f (x + a) - f x) / h) * ψ x
      = (∫ x, (f (x + a) - f x) * ψ x) / h := by
    have hfun : (fun x => ((f (x + a) - f x) / h) * ψ x)
        = (fun x => (f (x + a) - f x) * ψ x / h) := by
      funext x; ring
    rw [hfun, integral_div]
  have hmain : ∫ x, f x * ((ψ x - ψ (x - a)) / h)
      = (∫ x, f x * (ψ x - ψ (x - a))) / h := hdiv
  have hmain2 : ∫ x, ((f (x + a) - f x) / h) * ψ x
      = (∫ x, (f (x + a) - f x) * ψ x) / h := hdiv2
  rw [hmain, hmain2, hnodiv]
  ring


/-! ## 2. 差商的逐点界 -/

theorem wkInf_abs_integral_quotient_le {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ C * ‖x - y‖)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (hψc : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Ω)
    {i : Fin n} {h : ℝ} (hh : h ≠ 0) (hseg : ∀ x ∈ tsupport ψ, x + h • wkInfDir i ∈ Ω) :
    |∫ x, ((f (x + h • wkInfDir i) - f x) / h) * ψ x| ≤ C * ∫ x, |ψ x| := by
  classical
  have hψcont : Continuous ψ := hψ.continuous
  have hpt : ∀ x, |((f (x + h • wkInfDir i) - f x) / h) * ψ x| ≤ C * |ψ x| := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · have hxΩ : x ∈ Ω := hsub hx
      have hx2 : x + h • wkInfDir i ∈ Ω := hseg x hx
      have hb : |f (x + h • wkInfDir i) - f x| ≤ C * |h| := by
        have h1 := hC (x + h • wkInfDir i) hx2 x hxΩ
        have h2 : ‖x + h • wkInfDir i - x‖ = |h| := by
          rw [show x + h • wkInfDir i - x = h • wkInfDir i by abel]
          rw [norm_smul, Real.norm_eq_abs, wkInfDir_norm, mul_one]
        rwa [h2] at h1
      have hdiv : |(f (x + h • wkInfDir i) - f x) / h| ≤ C := by
        rw [abs_div, div_le_iff₀ (abs_pos.mpr hh)]
        exact hb
      rw [abs_mul]
      exact mul_le_mul hdiv (le_refl _) (abs_nonneg _) hC0
    · have hz : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hz, mul_zero, abs_zero]
      simp
  have hI1 : Integrable (fun x => f x * ψ x) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have hcont := wkInf_continuous_mul_of_tsupport hΩ hf hψcont hsub
    exact hcont.integrable_of_hasCompactSupport
      (hψc.mono (Function.support_mul_subset_right _ _))
  have hI3 : Integrable (fun x => f (x + h • wkInfDir i) * ψ x)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    wkInf_integrable_mul_shift (a := h • wkInfDir i) hΩ hf hψ hψc hseg
  have hsubI : Integrable (fun x => (f (x + h • wkInfDir i) - f x) * ψ x)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have heq : (fun x => (f (x + h • wkInfDir i) - f x) * ψ x)
        = (fun x => f (x + h • wkInfDir i) * ψ x - f x * ψ x) := by
      funext x; ring
    rw [heq]; exact hI3.sub hI1
  have hFirst : Integrable (fun x => ((f (x + h • wkInfDir i) - f x) / h) * ψ x)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have heq : (fun x => ((f (x + h • wkInfDir i) - f x) / h) * ψ x)
        = (fun x => h⁻¹ * ((f (x + h • wkInfDir i) - f x) * ψ x)) := by
      funext x; ring
    rw [heq]; exact hsubI.const_mul _
  have hAbsFirst : Integrable (fun x => |((f (x + h • wkInfDir i) - f x) / h) * ψ x|)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have h := hFirst.norm
    simpa only [Real.norm_eq_abs] using h
  have hAbsψ : Integrable (fun x => |ψ x|) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have h0 : Integrable ψ volume := hψcont.integrable_of_hasCompactSupport hψc
    have h := h0.norm
    simpa only [Real.norm_eq_abs] using h
  have hAbsC : Integrable (fun x => C * |ψ x|)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := hAbsψ.const_mul C
  calc |∫ x, ((f (x + h • wkInfDir i) - f x) / h) * ψ x|
      ≤ ∫ x, |((f (x + h • wkInfDir i) - f x) / h) * ψ x| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, C * |ψ x| := integral_mono_ae hAbsFirst hAbsC (Eventually.of_forall hpt)
    _ = C * ∫ x, |ψ x| := integral_const_mul C _

/-! ## 3. 差商的支集落在 `cthickening δ (tsupport ψ)` 内 -/

theorem wkInf_shift_support_subset {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    {δ h : ℝ} (_hδ : 0 < δ) (hhδ : |h| < δ) :
    Function.support (fun x => ψ x - ψ (x - h • wkInfDir i))
      ⊆ Metric.cthickening δ (tsupport ψ) := by
  intro x hx
  by_contra hxK
  have hx1 : ψ x = 0 := by
    by_contra hne
    exact hxK (Metric.self_subset_cthickening (tsupport ψ)
      (subset_tsupport ψ (Function.mem_support.mpr hne)))
  have hx2 : ψ (x - h • wkInfDir i) = 0 := by
    by_contra hne
    have hy : x - h • wkInfDir i ∈ tsupport ψ :=
      subset_tsupport ψ (Function.mem_support.mpr hne)
    have hdist : dist x (x - h • wkInfDir i) = |h| := by
      rw [dist_eq_norm, show x - (x - h • wkInfDir i) = h • wkInfDir i by abel]
      rw [norm_smul, Real.norm_eq_abs, wkInfDir_norm, mul_one]
    exact hxK (Metric.thickening_subset_cthickening δ (tsupport ψ)
      (Metric.mem_thickening_iff.mpr ⟨_, hy, by rw [hdist]; exact hhδ⟩))
  have h0 : (fun x => ψ x - ψ (x - h • wkInfDir i)) x = 0 := by
    show ψ x - ψ (x - h • wkInfDir i) = 0
    rw [hx1, hx2, sub_self]
  exact hx h0

/-! ## 4. 控制收敛：差商的积分收敛到 `∫ f ∂ᵢψ` -/

set_option maxHeartbeats 2000000 in
theorem wkInf_abs_integral_fderiv_le {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ C * ‖x - y‖)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (hψc : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Ω) {i : Fin n} :
    |∫ x, f x * (fderiv ℝ ψ x) (wkInfDir i)| ≤ C * ∫ x, |ψ x| := by
  classical
  obtain ⟨δ, hδ0, hδU⟩ := hψc.isCompact.exists_cthickening_subset_open hΩ hsub
  have hKc : IsCompact (Metric.cthickening δ (tsupport ψ)) := hψc.isCompact.cthickening
  -- `|h| < δ` 最终成立
  have hsmall : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), |h| < δ := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ0] with h hh _
    rw [← Real.norm_eq_abs]
    simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hh
  -- `|f|` 的上界
  obtain ⟨B₀, hB₀⟩ := IsCompact.exists_bound_of_continuousOn hKc (hf.mono hδU)
  have hBM0 : (0 : ℝ) ≤ max B₀ 0 := le_max_right _ _
  -- `‖fderiv ψ‖` 的全空间上界
  have hψdcont : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  obtain ⟨M₀, hM₀⟩ := IsCompact.exists_bound_of_continuousOn hψc.isCompact hψdcont.continuousOn
  have hM : ∀ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ ψ x‖ ≤ max M₀ 0 := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · exact (hM₀ x hx).trans (le_max_left _ _)
    · rw [fderiv_of_notMem_tsupport ℝ hx]
      simp only [zero_apply, norm_zero]
      exact le_max_right _ _
  have hM0 : (0 : ℝ) ≤ max M₀ 0 := le_max_right _ _
  -- 控制函数：`(max B₀ 0 * max M₀ 0) * χ`，`χ` 光滑紧支撑
  obtain ⟨V, hVo, hKV, hVU, χ, hχcd, hχc, hχts, hχnn, hχle, hχV⟩ :=
    exists_smoothPartitionOfUnity_compact hΩ hKc hδU
  have hχint : Integrable χ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    hχcd.continuous.integrable_of_hasCompactSupport hχc
  set bound : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (max B₀ 0 * max M₀ 0) * χ x with hbound
  have hboundInt : Integrable bound (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    hχint.const_mul _
  -- 逐点收敛
  have hpt : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      Tendsto (fun h : ℝ => f x * ((ψ x - ψ (x - h • wkInfDir i)) / h))
        (𝓝[≠] 0) (𝓝 (f x * (fderiv ℝ ψ x) (wkInfDir i))) := by
    filter_upwards with x
    have hderiv : HasDerivAt (fun t : ℝ => ψ (x - t • wkInfDir i))
        ((fderiv ℝ ψ x) (-(wkInfDir i))) 0 := by
      have hinner : HasDerivAt (fun t : ℝ => x - t • wkInfDir i) (-(wkInfDir i)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => t • wkInfDir i) (wkInfDir i) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const (wkInfDir i)
        simpa using h1.const_sub x
      have h2 : HasFDerivAt ψ (fderiv ℝ ψ x) ((fun t : ℝ => x - t • wkInfDir i) 0) := by
        have h3 : HasFDerivAt ψ (fderiv ℝ ψ x) x := (hψ.differentiable (by simp) x).hasFDerivAt
        simpa using h3
      exact h2.comp_hasDerivAt 0 hinner
    have hu : HasDerivAt (fun h : ℝ => ψ x - ψ (x - h • wkInfDir i))
        ((fderiv ℝ ψ x) (wkInfDir i)) 0 := by
      have h1 := hderiv.const_sub (ψ x)
      rw [show -((fderiv ℝ ψ x) (-(wkInfDir i)))
        = (fderiv ℝ ψ x) (wkInfDir i) by simp] at h1
      exact h1
    have hquot : Tendsto (fun h : ℝ => (ψ x - ψ (x - h • wkInfDir i)) / h)
        (𝓝[≠] 0) (𝓝 ((fderiv ℝ ψ x) (wkInfDir i))) := by
      have hfun : (fun h : ℝ => (ψ x - ψ (x - h • wkInfDir i)) / h)
          = (fun h : ℝ => slope (fun t : ℝ => ψ x - ψ (x - t • wkInfDir i)) 0 h) := by
        funext h
        simp only [slope, sub_zero, vsub_eq_sub, zero_smul, smul_eq_mul]
        ring
      rw [hfun]
      exact hu.tendsto_slope
    exact hquot.const_mul (f x)
  -- 控制
  have hev_bound : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        ‖f x * ((ψ x - ψ (x - h • wkInfDir i)) / h)‖ ≤ bound x := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with h hhδ hh
    filter_upwards with x
    by_cases hxK : x ∈ Metric.cthickening δ (tsupport ψ)
    · have hquot : ‖(ψ x - ψ (x - h • wkInfDir i)) / h‖ ≤ max M₀ 0 := by
        have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := ψ)
          (s := Set.univ) (C := max M₀ 0)
          (fun z _ => hψ.differentiable (by simp) z) (fun z _ => hM z) convex_univ
          (Set.mem_univ (x - h • wkInfDir i)) (Set.mem_univ x)
        have hnorm : ‖x - (x - h • wkInfDir i)‖ = |h| := by
          rw [show x - (x - h • wkInfDir i) = h • wkInfDir i by abel]
          rw [norm_smul, Real.norm_eq_abs, wkInfDir_norm, mul_one]
        rw [hnorm, Real.norm_eq_abs] at hmvt
        rw [Real.norm_eq_abs, abs_div]
        have hne : (0 : ℝ) < |h| := abs_pos.mpr (by simpa using hh)
        rw [div_le_iff₀ hne]
        exact hmvt
      have hfx : ‖f x‖ ≤ max B₀ 0 := (hB₀ x hxK).trans (le_max_left _ _)
      rw [norm_mul]
      calc ‖f x‖ * ‖(ψ x - ψ (x - h • wkInfDir i)) / h‖
          ≤ max B₀ 0 * max M₀ 0 := mul_le_mul hfx hquot (norm_nonneg _) hBM0
        _ = bound x := by simp [hbound, hχV x (hKV hxK)]
    · have hzero : ψ x - ψ (x - h • wkInfDir i) = 0 := by
        by_contra hne
        exact hxK (wkInf_shift_support_subset hδ0 hhδ (Function.mem_support.mpr hne))
      rw [hzero, zero_div, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hBM0 hM0) (hχnn x)
  have hev_meas : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      AEStronglyMeasurable (fun x => f x * ((ψ x - ψ (x - h • wkInfDir i)) / h))
        (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    filter_upwards [hsmall] with h hhδ
    have hcontψ : Continuous (fun x => (ψ x - ψ (x - h • wkInfDir i)) / h) := by fun_prop
    have hsupp : tsupport (fun x => (ψ x - ψ (x - h • wkInfDir i)) / h) ⊆ Ω := by
      have hsub1 : Function.support (fun x => (ψ x - ψ (x - h • wkInfDir i)) / h)
          ⊆ Function.support (fun x => ψ x - ψ (x - h • wkInfDir i)) := by
        intro x hx
        simp only [Function.mem_support, Pi.sub_apply] at hx ⊢
        intro h0
        exact hx (by rw [h0, zero_div])
      exact (closure_minimal (hsub1.trans (wkInf_shift_support_subset hδ0 hhδ))
        hKc.isClosed).trans hδU
    exact (wkInf_continuous_mul_of_tsupport hΩ hf hcontψ hsupp).aestronglyMeasurable
  have hmain := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (l := 𝓝[≠] (0 : ℝ)) (F := fun h x => f x * ((ψ x - ψ (x - h • wkInfDir i)) / h))
    (f := fun x => f x * (fderiv ℝ ψ x) (wkInfDir i))
    bound hev_meas hev_bound hboundInt hpt
  have hall : ∀ᶠ h : ℝ in 𝓝[≠] 0, |∫ x, f x * ((ψ x - ψ (x - h • wkInfDir i)) / h)|
      ≤ C * ∫ x, |ψ x| := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with h hhδ hh
    have hseg : ∀ x ∈ tsupport ψ, x + h • wkInfDir i ∈ Ω := by
      intro x hx
      refine hδU (Metric.thickening_subset_cthickening δ (tsupport ψ) ?_)
      have hdist : dist (x + h • wkInfDir i) x = |h| := by
        rw [dist_eq_norm, show x + h • wkInfDir i - x = h • wkInfDir i by abel]
        rw [norm_smul, Real.norm_eq_abs, wkInfDir_norm, mul_one]
      exact Metric.mem_thickening_iff.mpr ⟨x, hx, by rw [hdist]; exact hhδ⟩
    have hneq : h ≠ 0 := by simpa using hh
    rw [wkInf_integral_differenceQuotient hΩ hf hψ hψc hsub hneq hseg, abs_neg]
    exact wkInf_abs_integral_quotient_le hΩ hf hC0 hC hψ hψc hsub hneq hseg
  exact le_of_tendsto hmain.abs hall

/-! ## 5. 与弱导数恒等式合并 -/

theorem wkInf_abs_integral_mul_weakDeriv_le {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ C * ‖x - y‖)
    {i : Fin n} (hwk : extHasWeakDerivOn f g Ω i)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (hψc : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Ω) :
    |∫ x, g x * ψ x| ≤ C * ∫ x, |ψ x| := by
  have h1 : ∫ x, f x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1) = -∫ x, g x * ψ x :=
    hwk ψ hψ hψc hsub
  have h2 := wkInf_abs_integral_fderiv_le hΩ hf hC0 hC hψ hψc hsub (i := i)
  rw [h1, abs_neg] at h2
  exact h2



/-- **紧集上 `{C < ‖g‖}` 是零测集**。 -/
theorem wkInf_volume_inter_lt_of_isCompact {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LocallyIntegrableOn g Ω volume)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hbound : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ Ω → |∫ x, g x * ψ x| ≤ C * ∫ x, |ψ x|)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKU : K ⊆ Ω) :
    volume (K ∩ {x : EuclideanSpace ℝ (Fin n) | C < ‖g x‖}) = 0 := by
  classical
  obtain ⟨V, hVo, hKV, hVU, ζ, hζcd, hζc, hζts, hζnn, hζle, hζV⟩ :=
    exists_smoothPartitionOfUnity_compact hΩ hK hKU
  have hgOn : IntegrableOn g (tsupport ζ) volume :=
    hg.integrableOn_compact_subset hζts hζc.isCompact
  have hGOn : IntegrableOn (fun x => ζ x * g x) (tsupport ζ) volume := by
    have hmeas : AEStronglyMeasurable (fun x => ζ x * g x)
        (volume.restrict (tsupport ζ)) :=
      hζcd.continuous.aestronglyMeasurable.mul hgOn.aestronglyMeasurable
    refine hgOn.norm.mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hζnn x)]
    calc ζ x * ‖g x‖ ≤ 1 * ‖g x‖ := by gcongr; exact hζle x
      _ = ‖g x‖ := one_mul _
  have hGint : Integrable (fun x => ζ x * g x) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have hind : Integrable ((tsupport ζ).indicator (fun x => ζ x * g x)) volume :=
      (integrable_indicator_iff (isClosed_tsupport ζ).measurableSet).mpr hGOn
    refine hind.congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport ζ
    · rw [Set.indicator_of_mem hx]
    · have h0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [Set.indicator_of_notMem hx, h0, zero_mul, Pi.zero_apply]
  have hae := ae_tendsto_mollify (fun x => ζ x * g x) hGint.locallyIntegrable
  have hfilter : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      y ∈ V → ‖g y‖ ≤ C := by
    filter_upwards [hae] with y hyconv hyV
    obtain ⟨r, hr0, hrV⟩ := Metric.isOpen_iff.mp hVo y hyV
    have hr2 : (0 : ℝ) < r / 2 := by linarith
    have heps : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using h1.const_mul 2
    have hev : ∀ᶠ k : ℕ in atTop, 2 * (1 / ((k : ℝ) + 1)) < r / 2 :=
      (tendsto_order.1 heps).2 (r / 2) hr2
    have hbd : ∀ᶠ k : ℕ in atTop,
        ‖mollify (n := n) (1 / ((k : ℝ) + 1)) (by positivity)
          (fun x => ζ x * g x) y‖ ≤ C := by
      filter_upwards [hev] with k hk
      set e : ℝ := 1 / ((k : ℝ) + 1) with he
      have he0 : 0 < e := by positivity
      have hball : Metric.closedBall y (2 * e) ⊆ V :=
        (Metric.closedBall_subset_ball (show 2 * e < r by linarith)).trans hrV
      have hsubset : Metric.closedBall y (2 * e) ⊆ Ω :=
        hball.trans (Set.Subset.trans subset_closure hVU)
      have hψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => molKernel (n := n) e he0 (y - x)) := by
        have h1 : ContDiff ℝ (↑(⊤ : ℕ∞)) (molKernel (n := n) e he0) :=
          contDiff_molKernel (n := n) e he0 (⊤ : ℕ∞)
        have h2 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : EuclideanSpace ℝ (Fin n) => y - x) :=
          contDiff_const.sub contDiff_id
        exact h1.comp h2
      have hψsub : tsupport (fun x => molKernel (n := n) e he0 (y - x))
          ⊆ Metric.closedBall y (2 * e) := by
        refine closure_minimal ?_ Metric.isClosed_closedBall
        intro x hx
        simp only [Function.mem_support] at hx
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
        by_contra hlt
        push Not at hlt
        exact hx (molKernel_eq_zero_of_le_dist (n := n) e he0 (le_of_lt hlt))
      have hψc : HasCompactSupport (fun x => molKernel (n := n) e he0 (y - x)) :=
        (isCompact_closedBall y (2 * e)).of_isClosed_subset (isClosed_tsupport _) hψsub
      have hbd1 := hbound _ hψcd hψc (hψsub.trans hsubset)
      have hint1 : (∫ x, |molKernel (n := n) e he0 (y - x)|) = 1 := by
        rw [show (fun x : EuclideanSpace ℝ (Fin n) => |molKernel (n := n) e he0 (y - x)|)
            = (fun x => molKernel (n := n) e he0 (y - x)) from
            funext fun x => abs_of_nonneg (molKernel_nonneg e he0 _)]
        rw [integral_sub_left_eq_self (fun t => molKernel (n := n) e he0 t) volume y]
        exact integral_molKernel e he0
      have hmem : ∀ x : EuclideanSpace ℝ (Fin n), molKernel (n := n) e he0 (y - x) ≠ 0 → x ∈ V := by
        intro x hk0
        apply hball
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
        by_contra hlt
        push Not at hlt
        exact hk0 (molKernel_eq_zero_of_le_dist (n := n) e he0 (le_of_lt hlt))
      have hmol : mollify (n := n) e he0 (fun x => ζ x * g x) y
          = ∫ x, g x * molKernel (n := n) e he0 (y - x) := by
        simp only [mollify]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show molKernel (n := n) e he0 (y - x) * (ζ x * g x)
          = g x * molKernel (n := n) e he0 (y - x)
        by_cases hk0 : molKernel (n := n) e he0 (y - x) = 0
        · rw [hk0, zero_mul, mul_zero]
        · rw [hζV x (hmem x hk0), one_mul, mul_comm]
      rw [hmol, Real.norm_eq_abs]
      calc |∫ x, g x * molKernel (n := n) e he0 (y - x)|
          ≤ C * ∫ x, |molKernel (n := n) e he0 (y - x)| := hbd1
        _ = C * 1 := by rw [hint1]
        _ = C := mul_one C
    have habs : Tendsto (fun k : ℕ => ‖mollify (n := n) (1 / ((k : ℝ) + 1)) (by positivity)
        (fun x => ζ x * g x) y‖) atTop (𝓝 ‖(fun x => ζ x * g x) y‖) := hyconv.norm
    have hle : ‖(fun x => ζ x * g x) y‖ ≤ C := le_of_tendsto habs hbd
    have h1 : ζ y = 1 := hζV y hyV
    simpa [h1] using hle
  have hnull : volume {y : EuclideanSpace ℝ (Fin n) | ¬ (y ∈ V → ‖g y‖ ≤ C)} = 0 :=
    ae_iff.mp hfilter
  refine measure_mono_null ?_ hnull
  rintro y ⟨hyK, hylt⟩ hcon
  exact absurd (hcon (hKV hyK)) (not_le.mpr hylt)


/-- **`Ω` 的紧穷竭**：`K m = closedBall 0 m ∩ (thickening (1/(m+1)) Ωᶜ)ᶜ`，
每个 `K m` 紧、含于 `Ω`，且 `Ω = ⋃ m, K m`。 -/
theorem wkInf_exists_compact_exhaustion {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) :
    ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin n)), (∀ m, IsCompact (K m)) ∧ (∀ m, K m ⊆ Ω) ∧
      Ω ⊆ ⋃ m, K m := by
  refine ⟨fun m => Metric.closedBall 0 (m : ℝ)
    ∩ (Metric.thickening (1 / ((m : ℝ) + 1)) Ωᶜ)ᶜ, ?_, ?_, ?_⟩
  · intro m
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)).inter_right
      Metric.isOpen_thickening.isClosed_compl
  · intro m x hx
    by_contra hxΩ
    have hr : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    exact hx.2 (Metric.mem_thickening_iff.mpr
      ⟨x, by simpa using hxΩ, by rw [dist_self]; exact hr⟩)
  · intro x hx
    obtain ⟨r, hr0, hrV⟩ := Metric.isOpen_iff.mp hΩ x hx
    have h1 : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) < r := by
      have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact (tendsto_order.1 h0).2 r hr0
    have h2 : ∀ᶠ m : ℕ in atTop, ‖x‖ ≤ (m : ℝ) := by
      have hb : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      exact hb.eventually (eventually_ge_atTop ‖x‖)
    obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
    refine Set.mem_iUnion.mpr ⟨m, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact hm2
    · intro hcon
      obtain ⟨y, hyΩ, hdist⟩ := Metric.mem_thickening_iff.mp hcon
      have hmem : r ≤ dist x y := by
        by_contra hlt
        push Not at hlt
        exact hyΩ (hrV (by rwa [Metric.mem_ball, dist_comm]))
      linarith

/-- **`corollary:ch05-Wkinfty代表元` 的 B′ 段（`|α| = k` 单项）**：

设 `Ω` 开、`f` 在 `Ω` 上局部 Lipschitz、`g` 在 `Ω` 上局部可积，且 `g` 是 `f` 沿 `eᵢ`
的局部弱导数，则

`eLpNorm g ⊤ (volume.restrict Ω) ≤ holderSeminorm Ω 1 f`。

## 局部层是笔记 `W^{k,∞}` 的对应物

`extHasWeakDerivOn f g Ω i` 是**局部层**的弱导数；下游的 `W^{k,∞}` 对应物是
`extMemWkpOnLoc ⊤ k Ω`（见 `WeakDeriv/CkLipschitzRep.lean`），故本定理也按局部层陈述。
`hg : LocallyIntegrableOn g Ω volume` 在下游免费（`MemLp _ ⊤` 给出，见
`ext_locallyIntegrableOn_of_memLp`）。

## 不用 Rademacher

证明只用：`f` 的 Lipschitz 常数可取 `(holderSeminorm Ω 1 f).toReal`
（`WeakDeriv/LipBound.lean`）、弱导数恒等式的**差商**形式
（`wkInf_integral_differenceQuotient`，纯变量替换）、控制收敛
（`wkInf_abs_integral_fderiv_le`）、以及磨光核的 a.e. 收敛
（`ae_tendsto_mollify`，`WeakDeriv/ZeroGradient.lean:65`）。
**不**使用 Rademacher 定理，也不使用 ACL 重建/线段公式。 -/
theorem eLpNorm_top_weakDeriv_le_lipschitz {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hf : LocallyLipschitzOn Ω f) (hg : LocallyIntegrableOn g Ω volume)
    (hwk : extHasWeakDerivOn f g Ω i) :
    eLpNorm g ⊤ (volume.restrict Ω) ≤ holderSeminorm Ω 1 f := by
  classical
  rcases eq_or_ne (holderSeminorm Ω 1 f) ⊤ with htop | htop
  · rw [htop]; exact le_top
  · have hlt : holderSeminorm Ω 1 f < ⊤ := lt_top_iff_ne_top.mpr htop
    set C : ℝ := (holderSeminorm Ω 1 f).toReal with hCdef
    have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
    have hC : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ C * ‖x - y‖ :=
      fun x hx y hy => abs_sub_le_toReal_holderSeminorm_one hlt hx hy
    have hbdd : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ →
        HasCompactSupport ψ → tsupport ψ ⊆ Ω → |∫ x, g x * ψ x| ≤ C * ∫ x, |ψ x| :=
      fun ψ hψ hψc hsub =>
        wkInf_abs_integral_mul_weakDeriv_le hΩ hf.continuousOn hC0 hC hwk hψ hψc hsub
    obtain ⟨K, hKc, hKΩ, hexh⟩ := wkInf_exists_compact_exhaustion hΩ
    have hnull : ∀ m, volume (K m ∩ {x : EuclideanSpace ℝ (Fin n) | C < ‖g x‖}) = 0 :=
      fun m => wkInf_volume_inter_lt_of_isCompact hΩ hg hC0 hbdd (hKc m) (hKΩ m)
    have hUnion : (⋃ m, K m) = Ω := Set.Subset.antisymm (Set.iUnion_subset hKΩ) hexh
    have hset : (⋃ m, (K m ∩ {x : EuclideanSpace ℝ (Fin n) | C < ‖g x‖}))
        = {x : EuclideanSpace ℝ (Fin n) | x ∈ Ω ∧ C < ‖g x‖} := by
      rw [← Set.iUnion_inter, hUnion]
      rfl
    have hzero : volume {x : EuclideanSpace ℝ (Fin n) | x ∈ Ω ∧ C < ‖g x‖} = 0 := by
      rw [← hset]
      exact measure_iUnion_null hnull
    have hae : ∀ᵐ x ∂(volume.restrict Ω), ‖g x‖ ≤ C := by
      rw [ae_restrict_iff' hΩ.measurableSet, ae_iff]
      have hEq : {x : EuclideanSpace ℝ (Fin n) | ¬ (x ∈ Ω → ‖g x‖ ≤ C)}
          = {x : EuclideanSpace ℝ (Fin n) | x ∈ Ω ∧ C < ‖g x‖} := by
        ext x
        simp only [Set.mem_setOf_eq, not_imp, not_le]
      rw [hEq]
      exact hzero
    have hgm : AEStronglyMeasurable g (volume.restrict Ω) := hg.aestronglyMeasurable
    rw [eLpNorm_exponent_top hgm]
    exact (eLpNormEssSup_le_of_ae_bound hae).trans (le_of_eq (ENNReal.ofReal_toReal htop))

end LeanProject.PDE
