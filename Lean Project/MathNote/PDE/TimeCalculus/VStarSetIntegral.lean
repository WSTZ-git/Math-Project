/-
Copyright (c) 2026 LeanProject. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanProject
-/
import MathNote.PDE.TimeCalculus.VStarCalculus
import MathNote.PDE.TimeCalculus.MollifyVstar

/-!
# `V*` 值分部积分的集合积分形式与磨光导数的全区间公式（Evans §5.9 `moreCalculus`）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更多微积分` 的证明）。

## 一、本文件解决的问题

`VStarCalculus.lean` 已在一般对偶空间 `V →L[ℝ] ℝ` 上证明了分部积分
`osp_integral_deriv_smul_eq_sub`，但它的假设是 `IntervalIntegrable w' volume a b`。
在 `V = H1ZeroSpace Ω` 处 `V*` 上**无法合成** `ENormedAddMonoid` 与
`PseudoMetrizableSpace`，故 `IntervalIntegrable` 在 `V*` 上不可陈述（见
`VStarCalculus.lean` 第三节的实测记录）。

本文件按该节开出的修补方案落地：

* `osp_setIntegral_deriv_mul_apply_eq_sub`：标量（逐 `W : V`）分部积分的
  **集合积分**形式 `∫ s in Set.Ioc a b, ...`；
* `osp_setIntegral_deriv_smul_eq_sub`：**`V*` 值分部积分的集合积分形式**，
  两端对偶用 `ContinuousLinearMap.integral_apply`（只要求 `Integrable`），
  可积性用 `ContinuousOn.integrableOn_compact` 与 `Integrable.smul_of_top_right`；
* `ospVStarDerivCurve`：把 `F = fun s => h1zVStarRep Ω (v s)` 提成独立 `def`，
  避免 `whnf` 反复展开 `h1zVStarRep` 的 `dite`（`VStarCalculus.lean` 第三节第 2 条）。

## 二、主交付：磨光曲线 `V` 值导数的 `V*` 像的**全区间**精确公式

`MollifyGelfand.h1z_gelfand_mollifyTime_deriv_eq` 只在 `t ∈ (ε, T-ε)`（离开边界层）
给出 `ι(U_ε'(t)) = ∫_{s∈(0,T)} ρ_ε(t-s) • F(s) ds`。本文件去掉该限制：

`h1z_gelfand_mollifyTime_deriv_eq_full`：

`ι(U_ε'(t)) = ρ_ε(t) • Vt 0 - ρ_ε(t-T) • Vt T + ∫_{s∈(0,T)} ρ_ε(t-s) • F(s) ds`
（对一切 `t ∈ (0,T)`），

其中 `Vt` 是 `V*` 值的绝对连续代表元（`GelfandTriple.gt_vstar_continuous_rep` 提供），
满足 `Vt =ᵐ ι ∘ U`、`ACOnInterval Vt 0 T`、a.e. `HasDerivAt Vt (F t)`。
边界项 `ρ_ε(t) • Vt 0` 与 `ρ_ε(t-T) • Vt T` 是**真的**：它们只在 `t` 距端点小于 `ε`
时非零，正是 `MollifyGelfand` 文件头记录的边界层修正项。

## 三、在 `moreCalculus` 证明中的作用

取检验函数 `ζ ∈ C_c^∞(0,T)` 且 `supp ζ ⊆ (ε, T-ε)` 时两个边界项消失，本公式退化为
`MollifyGelfand` 的版本；而在**全区间** `(0,T)` 上使用本公式（把 `Vt` 的迹
`Vt 0`、`Vt T` 保留）正是把 `ι(U_ε'(t))` 与 `ρ_ε * F` 在所有 `t` 处对齐、
进而对 `∫ ζ' ‖u‖²` 做分部积分所需的精确输入。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

-- `V*` 上的算子范数、`PiLp` 范数与 `Pi` 型的实例合成都需要较大的预算。
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace otherSpaces

-- 纯证明中 `haveI` 与 `have` 无区别（proof irrelevance），风格 linter 无意义。
set_option linter.style.haveILetI false
-- 主定理把 `hu`、`hderiv`、`ht` 作为假设保留（与 `moreCalculus` 的签名对应），
-- 证明中只用到其中一部分，故关闭未使用变量提示。
set_option linter.unusedVariables false

/-! ## 一、集合积分形式的分部积分 -/

/-- **`Set.Ioc` 与 `Set.Ioo` 上的集合积分相等**（右端点 `b` 是零测集）。

两边都化成 `indicator` 的积分，再对指示函数作 a.e. 改写：两者只在 `b` 处取值不同，
而 `volume {b} = 0`。 -/
theorem osp_setIntegral_Ioc_eq_Ioo {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℝ → X) {a b : ℝ} :
    ∫ s in Set.Ioc a b, f s = ∫ s in Set.Ioo a b, f s := by
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  have hmem : ({b} : Set ℝ)ᶜ ∈ ae volume := by
    rw [MeasureTheory.compl_mem_ae_iff]
    simp
  filter_upwards [hmem] with x hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
  by_cases h : x ∈ Set.Ioo a b
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (⟨h.1, h.2.le⟩ : x ∈ Set.Ioc a b)]
  · rw [Set.indicator_of_notMem h]
    have h2 : x ∉ Set.Ioc a b := by
      intro hh
      exact h ⟨hh.1, lt_of_le_of_ne hh.2 hx⟩
    rw [Set.indicator_of_notMem h2]

/-- **标量分部积分（集合积分形式）**：对 `W : V`，
`∫ s in Set.Ioc a b, φ'(s) * (w s W) = φ b * (w b W) - φ a * (w a W)
   - ∫ s in Set.Ioc a b, φ s * (w' s W)`。

直接由区间积分版本 `osp_intervalIntegral_deriv_mul_apply_eq_sub` 与
`intervalIntegral.integral_of_le`（`∫ x in a..b = ∫ x in Set.Ioc a b`）互化得到；
标量一侧不存在 `V*` 的实例障碍。 -/
theorem osp_setIntegral_deriv_mul_apply_eq_sub
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w w' : ℝ → (V →L[ℝ] ℝ)} {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hwac : AbsolutelyContinuousOnInterval w a b)
    (hφac : AbsolutelyContinuousOnInterval φ a b)
    (hw' : ∀ᵐ τ ∂volume, τ ∈ Set.Icc a b → HasDerivAt w (w' τ) τ)
    (W : V) :
    ∫ s in Set.Ioc a b, deriv φ s * (w s W) =
      φ b * (w b W) - φ a * (w a W) - ∫ s in Set.Ioc a b, φ s * (w' s W) := by
  rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab]
  exact osp_intervalIntegral_deriv_mul_apply_eq_sub hab hwac hφac hw' W

/-- **`V*` 值分部积分（集合积分形式）**：
`∫ s in Set.Ioc a b, φ'(s) • w s = φ b • w b - φ a • w a - ∫ s in Set.Ioc a b, φ s • w' s`。

这是 `osp_integral_deriv_smul_eq_sub` 的集合积分版本：把 `IntervalIntegrable`
换成只要求 `Integrable` 的形式，从而在 `V = H1ZeroSpace Ω` 处可以陈述与使用
（`V*` 上没有 `ENormedAddMonoid`）。

证明：`ContinuousLinearMap.ext` 后对每个 `W : V` 用标量版本
`osp_setIntegral_deriv_mul_apply_eq_sub`；两端积分的对偶用
`ContinuousLinearMap.integral_apply`（只要求 `Integrable`）。可积性：

* `deriv φ • w`：`w` 在 `uIcc a b` 上连续（`hwac.continuousOn`），`deriv φ` 亦然，
  故 `deriv φ • w` 在紧集 `uIcc a b` 上连续，由
  `ContinuousOn.integrableOn_compact` 得可积，再限制到 `Ioc a b ⊆ uIcc a b`；
* `φ • w'`：`w'` 可积（`hwi`），`φ` 在 `uIcc a b` 上有界，用
  `Integrable.smul_of_top_right`。 -/
theorem osp_setIntegral_deriv_smul_eq_sub
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w w' : ℝ → (V →L[ℝ] ℝ)} {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hwac : AbsolutelyContinuousOnInterval w a b)
    (hφac : AbsolutelyContinuousOnInterval φ a b)
    (hw' : ∀ᵐ τ ∂volume, τ ∈ Set.Icc a b → HasDerivAt w (w' τ) τ)
    (hwi : Integrable w' (volume.restrict (Set.Ioc a b)))
    (hφc : ContinuousOn φ (Set.uIcc a b))
    (hφdc : ContinuousOn (deriv φ) (Set.uIcc a b)) :
    ∫ s in Set.Ioc a b, deriv φ s • w s = φ b • w b - φ a • w a - ∫ s in Set.Ioc a b, φ s • w' s := by
  have hwc : ContinuousOn w (Set.uIcc a b) := hwac.continuousOn
  have hsub : Set.Ioc a b ⊆ Set.uIcc a b :=
    Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc
  -- `deriv φ • w` 在 `Ioc a b` 上可积
  have hK : Integrable (fun s => deriv φ s • w s) (volume.restrict (Set.uIcc a b)) :=
    (hφdc.smul hwc).integrableOn_compact isCompact_uIcc
  have hI1 : Integrable (fun s => deriv φ s • w s) (volume.restrict (Set.Ioc a b)) :=
    Integrable.mono_measure hK (Measure.restrict_mono hsub le_rfl)
  -- `φ • w'` 在 `Ioc a b` 上可积：`φ` 有界
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hφc
  have hφbdd : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)), ‖φ s‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hC s (hsub hs)
  have hφAE : AEStronglyMeasurable φ (volume.restrict (Set.Ioc a b)) :=
    (hφc.mono hsub).aestronglyMeasurable measurableSet_Ioc
  have hI2 : Integrable (fun s => φ s • w' s) (volume.restrict (Set.Ioc a b)) :=
    hwi.smul_of_top_right (memLp_top_of_bound hφAE C hφbdd)
  refine ContinuousLinearMap.ext fun W => ?_
  simp only [sub_apply, smul_apply, smul_eq_mul]
  rw [ContinuousLinearMap.integral_apply hI1 W, ContinuousLinearMap.integral_apply hI2 W]
  simp only [smul_apply, smul_eq_mul]
  exact osp_setIntegral_deriv_mul_apply_eq_sub hab hwac hφac hw' W

/-! ## 二、`V*` 值弱导数曲线的独立 `def` 与可积性 -/

/-- **`V*` 值弱导数曲线** `F = fun s => h1zVStarRep Ω (v s)`。

提成独立 `def` 是为了让下游陈述里的 `F` 只展开一层，避免 `whnf` 反复展开
`h1zVStarRep` 内部的 `dite`（`VStarCalculus.lean` 第三节第 2 条记录的现象）。 -/
noncomputable def ospVStarDerivCurve (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ) :=
  fun s => h1zVStarRep Ω (v s)

/-- `ospVStarDerivCurve` 的展开式。 -/
theorem ospVStarDerivCurve_apply {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (s : ℝ) :
    ospVStarDerivCurve Ω v s = h1zVStarRep Ω (v s) := rfl

/-- **`ospVStarDerivCurve` 属于 `L²(0,T;V*)`**（由 `MemL2Hneg1Time` 的第 4 条）。 -/
theorem ospVStarDerivCurve_memLp {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : MemL2Hneg1Time Ω T v) :
    MemLp (ospVStarDerivCurve Ω v) 2 (volume.restrict (Set.Ioo 0 T)) :=
  h1z_memLpTime_vstarRep hv

/-- **`Set.Ioo 0 T` 与 `Set.Ioc 0 T` 关于 `volume` a.e. 相等**（只差端点 `T`）。 -/
theorem osp_ae_eq_Ioo_Ioc {T : ℝ} :
    (Set.Ioo (0 : ℝ) T) =ᵐ[volume] Set.Ioc 0 T := by
  have hmem : ({T} : Set ℝ)ᶜ ∈ ae volume := by
    rw [MeasureTheory.compl_mem_ae_iff]
    simp
  filter_upwards [hmem] with x hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
  exact ⟨fun h => ⟨h.1, h.2.le⟩, fun h => ⟨h.1, lt_of_le_of_ne h.2 hx⟩⟩

/-- **`ospVStarDerivCurve` 在 `Set.Ioc 0 T` 上可积**。

由 `MemLp` 在有限测度上给出 `Integrable`（`p = 2`、`T < ∞`），
再用 `Measure.restrict_congr_set` 把 `Ioo` 换成 `Ioc`。 -/
theorem ospVStarDerivCurve_integrable {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : MemL2Hneg1Time Ω T v) :
    Integrable (ospVStarDerivCurve Ω v) (volume.restrict (Set.Ioc 0 T)) := by
  have hfin : volume (Set.Ioo (0 : ℝ) T) < ∞ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have h1 : Integrable (ospVStarDerivCurve Ω v) (volume.restrict (Set.Ioo 0 T)) :=
    (ospVStarDerivCurve_memLp hv).integrable (q := 2) (by norm_num)
  rwa [Measure.restrict_congr_set (osp_ae_eq_Ioo_Ioc (T := T))] at h1

/-! ## 三、磨光曲线导数的 `V*` 像：全区间精确公式 -/

/-- 反射平移后的核的导数的连续性。 -/
theorem osp_continuous_deriv_kernel_comp_sub {ε t : ℝ} :
    Continuous fun s : ℝ => deriv (ospKernel ε) (t - s) :=
  ((ospKernel_contDiff ε).continuous_deriv (by simp)).comp
    (continuous_const.sub continuous_id)

/-- 反射平移后的核的 `C^∞` 性。 -/
theorem osp_contDiff_kernel_comp_sub {ε t : ℝ} :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun s : ℝ => ospKernel ε (t - s)) :=
  (ospKernel_contDiff ε).comp (contDiff_const.sub contDiff_id)

/-- **磨光曲线 `V` 值导数的 `V*` 像：全区间精确公式**。

设 `u ∈ L²(0,T;H^1_0)`、`v ∈ L²(0,T;H^{-1})`、`v` 是 `u` 的时间弱导数，
`ε > 0`，`Vt : ℝ → V*` 是 `ι ∘ U` 的 `V*` 值绝对连续代表元
（`gt_vstar_continuous_rep` 提供）。则对**一切** `t ∈ (0,T)`，

`ι(U_ε'(t)) = ρ_ε(t) • Vt 0 - ρ_ε(t-T) • Vt T
   + ∫_{s∈(0,T)} ρ_ε(t-s) • F(s) ds`，

其中 `U_ε' = h1zMollifyTime T (deriv (ospKernel ε)) u`、`F = ospVStarDerivCurve Ω v`。

**证明**（与 `MollifyGelfand` 的边界层版本相比，多出的是两端迹项）：

1. `U_ε'(t) = ∫ s, ρ_ε'(t-s) • U₀(s) ds`（`V` 值 Bochner 积分），由
   `osp_gelfandEmbed_integral_smul` 把 `ι` 搬进积分号；
2. 用零延拓把积分限制到 `s ∈ (0,T)`，再用 `Vt =ᵐ ι ∘ U` 把 `ι(U(s))` 换成 `Vt s`；
3. 对 `w = Vt`、`w' = F`、`φ(s) = ρ_ε(t-s)`（`φ' = -ρ_ε'(t-s)`）用集合积分形式的
   `V*` 值分部积分 `osp_setIntegral_deriv_smul_eq_sub`：
   `∫_0^T φ' • Vt = φ(T) • Vt T - φ(0) • Vt 0 - ∫_0^T φ • F`；
4. 移项即得（`φ(0) = ρ_ε(t)`、`φ(T) = ρ_ε(t-T)`）。

与 `MollifyGelfand` 的对照：那里要求 `supp φ ⊆ (0,T)`（即 `ε < t < T-ε`），
故 `φ(0) = φ(T) = 0`，两个边界项自动消失；本定理对一切 `t ∈ (0,T)` 成立，
边界项**保留**。 -/
theorem h1z_gelfand_mollifyTime_deriv_eq_full
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    (hderiv : HasWeakDerivTimeHneg1 Ω T u v)
    {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hae : (fun t => osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
      =ᵐ[volume.restrict (Set.Ioo 0 T)] Vt)
    (hac : AbsolutelyContinuousOnInterval Vt 0 T)
    (hVt' : ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
      HasDerivAt Vt (ospVStarDerivCurve Ω v t) t)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    osp_gelfandEmbed Ω
        (h1zMollifyTime (n := n) (Ω := Ω) T (deriv (ospKernel ε)) u t) =
      ospKernel ε t • Vt 0 - ospKernel ε (t - T) • Vt T +
        ∫ s in Set.Ioo 0 T, ospKernel ε (t - s) • ospVStarDerivCurve Ω v s := by
  classical
  -- ### 预备：核的导数
  have hρ'c : Continuous (deriv (ospKernel ε)) :=
    (ospKernel_contDiff ε).continuous_deriv (by simp)
  have hρ'cc : Continuous fun s : ℝ => deriv (ospKernel ε) (t - s) :=
    osp_continuous_deriv_kernel_comp_sub
  obtain ⟨M', hM'⟩ := ospKernel_deriv_bound hε
  have hρ'supp : ∀ h : ℝ, ε < |h| → deriv (ospKernel ε) h = 0 :=
    fun h hh => ospKernel_deriv_eq_zero hε hh
  -- ### 零延拓的 `L²` 归属
  have hU₀mem : MemLp (ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s))) 2 volume :=
    osp_memLp_ospTimeZeroExtend_iff.mpr (h1z_memLpTime_h1zMkTime hu)
  -- ### 第一步：`ι` 与 `V` 值 Bochner 积分交换
  have hint : Integrable (fun s => deriv (ospKernel ε) (t - s) •
      ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)) s) volume :=
    osp_integrable_ospTimeMollify_abs hε.le hM' hρ'supp hρ'c hU₀mem t
  have hstep1 : osp_gelfandEmbed Ω
        (h1zMollifyTime (n := n) (Ω := Ω) T (deriv (ospKernel ε)) u t) =
      ∫ s, deriv (ospKernel ε) (t - s) •
        osp_gelfandEmbed Ω (ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)) s) := by
    rw [h1zMollifyTime_apply]
    exact osp_gelfandEmbed_integral_smul hint
  -- ### 第二步：把积分限制到 `s ∈ (0,T)`
  have hstep2 : (∫ s, deriv (ospKernel ε) (t - s) •
        osp_gelfandEmbed Ω (ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)) s)) =
      ∫ s in Set.Ioo 0 T,
        deriv (ospKernel ε) (t - s) • osp_gelfandEmbed Ω (h1zMkTime Ω (u s)) := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall (fun s => ?_))
    dsimp only
    by_cases hs : s ∈ Set.Ioo 0 T
    · rw [ospTimeZeroExtend_of_mem hs, Set.indicator_of_mem hs]
    · rw [ospTimeZeroExtend_of_notMem hs, Set.indicator_of_notMem hs, map_zero, smul_zero]
  -- ### 第三步：用 `Vt =ᵐ ι ∘ U` 换成 `Vt`
  have hstep3 : (∫ s in Set.Ioo 0 T,
        deriv (ospKernel ε) (t - s) • osp_gelfandEmbed Ω (h1zMkTime Ω (u s))) =
      ∫ s in Set.Ioo 0 T, deriv (ospKernel ε) (t - s) • Vt s := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with s hs
    rw [hs]
  -- ### 第四步：分部积分（集合积分、`V*` 值）
  have hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun s : ℝ => ospKernel ε (t - s)) :=
    osp_contDiff_kernel_comp_sub
  have hφac : AbsolutelyContinuousOnInterval (fun s : ℝ => ospKernel ε (t - s)) 0 T :=
    ContDiffOn.absolutelyContinuousOnInterval (hφcd.contDiffOn.of_le (by simp))
  have hφc : ContinuousOn (fun s : ℝ => ospKernel ε (t - s)) (Set.uIcc 0 T) :=
    hφcd.continuous.continuousOn
  have hderivφ : deriv (fun s : ℝ => ospKernel ε (t - s)) =
      fun s => -deriv (ospKernel ε) (t - s) := by
    funext s
    exact ospKernel_deriv_comp_sub
  have hφdc : ContinuousOn (deriv (fun s : ℝ => ospKernel ε (t - s))) (Set.uIcc 0 T) := by
    rw [hderivφ]
    exact hρ'cc.neg.continuousOn
  have hIBP := osp_setIntegral_deriv_smul_eq_sub (V := H1ZeroSpace Ω) hT.le hac hφac hVt'
    (ospVStarDerivCurve_integrable hv) hφc hφdc
  -- 把 `deriv φ` 换成 `-ρ_ε'`
  have hneg : (∫ s in Set.Ioc (0 : ℝ) T,
        deriv (fun s : ℝ => ospKernel ε (t - s)) s • Vt s) =
      -∫ s in Set.Ioc (0 : ℝ) T, deriv (ospKernel ε) (t - s) • Vt s := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall (fun s => ?_))
    dsimp only
    rw [show deriv (fun s : ℝ => ospKernel ε (t - s)) s
        = -deriv (ospKernel ε) (t - s) from ospKernel_deriv_comp_sub]
    exact osp_vstar_neg_smul (deriv (ospKernel ε) (t - s)) (Vt s)
  -- ### 组装
  have hmain : (∫ s in Set.Ioc (0 : ℝ) T, deriv (ospKernel ε) (t - s) • Vt s) =
      ospKernel ε t • Vt 0 - ospKernel ε (t - T) • Vt T +
        ∫ s in Set.Ioc (0 : ℝ) T, ospKernel ε (t - s) • ospVStarDerivCurve Ω v s := by
    have hAB : (∫ s in Set.Ioc (0 : ℝ) T, deriv (ospKernel ε) (t - s) • Vt s) =
        -(∫ s in Set.Ioc (0 : ℝ) T,
          deriv (fun s : ℝ => ospKernel ε (t - s)) s • Vt s) := by
      have h := congrArg Neg.neg hneg
      simpa using h.symm
    rw [hAB, hIBP]
    simp only [sub_zero]
    abel
  calc osp_gelfandEmbed Ω
        (h1zMollifyTime (n := n) (Ω := Ω) T (deriv (ospKernel ε)) u t)
      = ∫ s, deriv (ospKernel ε) (t - s) •
          osp_gelfandEmbed Ω (ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)) s) := hstep1
    _ = ∫ s in Set.Ioo 0 T,
          deriv (ospKernel ε) (t - s) • osp_gelfandEmbed Ω (h1zMkTime Ω (u s)) := hstep2
    _ = ∫ s in Set.Ioo 0 T, deriv (ospKernel ε) (t - s) • Vt s := hstep3
    _ = ∫ s in Set.Ioc (0 : ℝ) T, deriv (ospKernel ε) (t - s) • Vt s :=
          (osp_setIntegral_Ioc_eq_Ioo (fun s => deriv (ospKernel ε) (t - s) • Vt s)).symm
    _ = ospKernel ε t • Vt 0 - ospKernel ε (t - T) • Vt T +
          ∫ s in Set.Ioc (0 : ℝ) T, ospKernel ε (t - s) • ospVStarDerivCurve Ω v s := hmain
    _ = ospKernel ε t • Vt 0 - ospKernel ε (t - T) • Vt T +
          ∫ s in Set.Ioo 0 T, ospKernel ε (t - s) • ospVStarDerivCurve Ω v s := by
          rw [osp_setIntegral_Ioc_eq_Ioo
            (fun s => ospKernel ε (t - s) • ospVStarDerivCurve Ω v s)]

/-! ## 四、把代表元的存在性与全区间公式合并 -/

/-- **代表元与全区间公式的合并形式**（可直接用于 `moreCalculus` 的能量恒等式推导）。

存在 `V*` 值曲线 `Vt`（`ι ∘ U` 的连续代表元），同时满足：

* `MemCTime T Vt`（连续，故迹 `Vt 0`、`Vt T` 存在）；
* `Vt =ᵐ ι ∘ U`；
* `AbsolutelyContinuousOnInterval Vt 0 T`；
* a.e. `t ∈ [0,T]`：`HasDerivAt Vt (F t) t`；
* 对一切 `ε > 0`、`t ∈ (0,T)`：**全区间精确公式**
  `ι(U_ε'(t)) = ρ_ε(t) • Vt 0 - ρ_ε(t-T) • Vt T + ∫_{s∈(0,T)} ρ_ε(t-s) • F(s) ds`。

前四条直接取自 `gt_vstar_continuous_rep`，第五条是
`h1z_gelfand_mollifyTime_deriv_eq_full`。 -/
theorem h1z_exists_vstar_rep_with_full_formula
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    (hderiv : HasWeakDerivTimeHneg1 Ω T u v) :
    ∃ Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ),
      MemCTime T Vt ∧
      (fun t => osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
        =ᵐ[volume.restrict (Set.Ioo 0 T)] Vt ∧
      AbsolutelyContinuousOnInterval Vt 0 T ∧
      (∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
        HasDerivAt Vt (ospVStarDerivCurve Ω v t) t) ∧
      ∀ (ε : ℝ), 0 < ε → ∀ t ∈ Set.Ioo 0 T,
        osp_gelfandEmbed Ω
            (h1zMollifyTime (n := n) (Ω := Ω) T (deriv (ospKernel ε)) u t) =
          ospKernel ε t • Vt 0 - ospKernel ε (t - T) • Vt T +
            ∫ s in Set.Ioo 0 T, ospKernel ε (t - s) • ospVStarDerivCurve Ω v s := by
  obtain ⟨Vt, hC, hae, -, hac, hVt', -⟩ := gt_vstar_continuous_rep hT hu hv hderiv
  refine ⟨Vt, hC, hae, hac, ?_, fun ε hε t ht => ?_⟩
  · filter_upwards [hVt'] with t ht hmem
    exact ht hmem
  · exact h1z_gelfand_mollifyTime_deriv_eq_full hT hu hv hderiv hae hac hVt' hε ht

/-! ## 五、磨光曲线的能量恒等式（分布形式） -/

/-- **磨光曲线的 `L²` 范数平方**：`s ↦ ‖⟦U_ε(s)⟧‖²_{L²}`。 -/
noncomputable def h1zMollifyL2Sq (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) : ℝ → ℝ :=
  fun s => ‖h1zToL2 Ω
    (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u s)‖ ^ 2

/-- **磨光曲线的能量配对**：`s ↦ 2·⟪⟦U_ε(s)⟧, ⟦U_ε'(s)⟧⟫_{L²}`。 -/
noncomputable def h1zMollifyPair (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) : ℝ → ℝ :=
  fun s => 2 * inner ℝ
    (h1zToL2 Ω (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u s))
    (h1zToL2 Ω (h1zMollifyTime (n := n) (Ω := Ω) T (deriv (ospKernel ε)) u s))

/-- 磨光曲线连续（`MollifyELp.h1z_continuous_h1zMollifyTime` 在 `ospKernel ε` 处的实例化）。 -/
theorem h1zMollifyTime_continuous {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u)
    {ε : ℝ} (hε : 0 < ε) :
    Continuous (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u) :=
  h1z_continuous_h1zMollifyTime hu hε.le (ospKernel_nonneg ε)
    (fun h => ospKernel_le h) (ospBump_integral_nonneg ε)
    (fun h hh => ospKernel_eq_zero_of_rOut_lt hε hh) (ospKernel_continuous ε)

/-- `s ↦ ⟦U_ε(s)⟧` 连续。 -/
theorem h1zMollifyL2_continuous {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u)
    {ε : ℝ} (hε : 0 < ε) :
    Continuous fun s => h1zToL2 Ω
      (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u s) :=
  (h1zToL2 Ω).continuous.comp (h1zMollifyTime_continuous hu hε)

/-- `s ↦ ⟦U_ε'(s)⟧` 连续。 -/
theorem h1zMollifyL2Deriv_continuous {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u)
    {ε : ℝ} (hε : 0 < ε) :
    Continuous fun s => h1zToL2 Ω
      (h1zMollifyTime (n := n) (Ω := Ω) T (deriv (ospKernel ε)) u s) :=
  (h1zToL2 Ω).continuous.comp (h1z_continuous_deriv_h1zMollifyTime hu hε)

/-- **`h1zMollifyL2Sq` 逐点可导**，导数为 `h1zMollifyPair`。

由 `MollifyDeriv.h1z_hasDerivAt_h1zMollifyTime`（`V` 值强导数）经 `h1zToL2`
压到 `L²`，再用链式法则 `HasDerivAt.norm_sq`（实内积对称，故配对次序无关）。 -/
theorem h1zMollifyL2Sq_hasDerivAt {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u)
    {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε)
      (h1zMollifyPair (n := n) (Ω := Ω) T u ε s) s :=
  ((h1zToL2 Ω).hasFDerivAt.comp_hasDerivAt s
    (h1z_hasDerivAt_h1zMollifyTime hu hε s)).norm_sq

/-- `h1zMollifyL2Sq` 连续。 -/
theorem h1zMollifyL2Sq_continuous {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u)
    {ε : ℝ} (hε : 0 < ε) :
    Continuous (h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε) :=
  (h1zMollifyL2_continuous hu hε).norm.pow 2

/-- `h1zMollifyPair` 连续。 -/
theorem h1zMollifyPair_continuous {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u)
    {ε : ℝ} (hε : 0 < ε) :
    Continuous (h1zMollifyPair (n := n) (Ω := Ω) T u ε) :=
  continuous_const.mul
    ((h1zMollifyL2_continuous hu hε).inner (h1zMollifyL2Deriv_continuous hu hε))

/-- **磨光曲线的能量恒等式（分布形式）**：对一切 `ζ ∈ C_c^∞(0,T)`，

`∫_{s∈(0,T)} ζ'(s) ‖⟦U_ε(s)⟧‖² ds
   = -∫_{s∈(0,T)} ζ(s) · 2⟪⟦U_ε(s)⟧, ⟦U_ε'(s)⟧⟫ ds`。

这是 `moreCalculus` (ii) 取 `ε ↓ 0` 之前的**精确**形式（见第六节第 2 条）：
`t ↦ ‖⟦U_ε(t)⟧‖²` 在 `[0,T]` 上绝对连续（由 `h1zMollifyL2Sq_hasDerivAt` 与
`osp_absolutelyContinuousOnInterval_of_eq_add_intervalIntegral`），
对它和 `ζ` 用 `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`
分部积分；`ζ` 的支集在 `(0,T)` 内故两端点项 `ζ 0 · G 0`、`ζ T · G T` 为零。

**不需要 `v` 与弱导数假设**：这是纯粹的 `V` 值磨光曲线自身的恒等式。
`ε ↓ 0` 的极限（需要 `v`）是第六节第 3 条的工作。 -/
theorem h1z_mollifyTime_energy_identity {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hT : 0 < T) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u)
    {ε : ℝ} (hε : 0 < ε) {ζ : ℝ → ℝ}
    (hζcd : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ) (_hζc : HasCompactSupport ζ)
    (hζsupp : Function.support ζ ⊆ Set.Ioo 0 T) :
    ∫ s in Set.Ioo 0 T, deriv ζ s * h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε s =
      -∫ s in Set.Ioo 0 T, ζ s * h1zMollifyPair (n := n) (Ω := Ω) T u ε s := by
  classical
  -- `ζ` 在 `[0,T]` 上绝对连续
  have hζac : AbsolutelyContinuousOnInterval ζ 0 T :=
    ContDiffOn.absolutelyContinuousOnInterval (hζcd.contDiffOn.of_le (by simp))
  -- 配对数在 `0..T` 上区间可积
  have hPairInt : IntervalIntegrable (h1zMollifyPair (n := n) (Ω := Ω) T u ε) volume 0 T :=
    (h1zMollifyPair_continuous hu hε).intervalIntegrable 0 T
  -- `h1zMollifyL2Sq` 绝对连续（微积分基本定理）
  have hGac : AbsolutelyContinuousOnInterval (h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε) 0 T := by
    refine osp_absolutelyContinuousOnInterval_of_eq_add_intervalIntegral hT hPairInt ?_
    intro x _
    have hxi : IntervalIntegrable (h1zMollifyPair (n := n) (Ω := Ω) T u ε) volume 0 x :=
      (h1zMollifyPair_continuous hu hε).intervalIntegrable 0 x
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ => h1zMollifyL2Sq_hasDerivAt hu hε τ) hxi
    linarith [h]
  -- 分部积分
  have hIBP := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hζac hGac
  -- `deriv h1zMollifyL2Sq = h1zMollifyPair`
  have hcongr : (∫ x in (0 : ℝ)..T, ζ x *
        deriv (h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε) x) =
      ∫ x in (0 : ℝ)..T, ζ x * h1zMollifyPair (n := n) (Ω := Ω) T u ε x :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun x _ => by
      rw [(h1zMollifyL2Sq_hasDerivAt hu hε x).deriv])
  -- `ζ 0 = ζ T = 0`
  have hζ0 : ζ 0 = 0 := by
    by_contra h
    have hmem := hζsupp (Function.mem_support.mpr h)
    simp at hmem
  have hζT : ζ T = 0 := by
    by_contra h
    have hmem := hζsupp (Function.mem_support.mpr h)
    simp at hmem
  -- 关键恒等式（区间积分形式）
  have key : (∫ x in (0 : ℝ)..T, deriv ζ x * h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε x) =
      -∫ x in (0 : ℝ)..T, ζ x * h1zMollifyPair (n := n) (Ω := Ω) T u ε x := by
    rw [hcongr] at hIBP
    simp only [hζ0, hζT, zero_mul, sub_zero, zero_sub] at hIBP
    linarith [hIBP]
  -- 区间积分与 `Set.Ioo` 上的集合积分互化
  have hIooEq : ∀ f : ℝ → ℝ, ∫ s in Set.Ioo (0 : ℝ) T, f s = ∫ x in (0 : ℝ)..T, f x := by
    intro f
    rw [intervalIntegral.integral_of_le hT.le, osp_setIntegral_Ioc_eq_Ioo]
  rw [hIooEq (fun s => deriv ζ s * h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε s),
    hIooEq (fun s => ζ s * h1zMollifyPair (n := n) (Ω := Ω) T u ε s)]
  exact key

/-! ## 六、分布恒等式的 AC 升级（`moreCalculus` (ii) 的最后一步） -/

/-- **绝对连续函数的测试函数分部积分**：`∫ φ' H = -∫ φ H'`（`φ ∈ C_c^∞(0,T)`）。

由 `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`（取 `f = φ`、`g = H`）
与 `φ` 的支集条件（`φ 0 = φ T = 0`）得到；`deriv H` 用 a.e. 导数假设 `hH'` 换成 `H'`。 -/
theorem osp_integral_deriv_mul_of_ac {T : ℝ} (hT : 0 < T) {H H' : ℝ → ℝ} {φ : ℝ → ℝ}
    (hHac : AbsolutelyContinuousOnInterval H 0 T)
    (hH' : ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → HasDerivAt H (H' t) t)
    (hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφsupp : Function.support φ ⊆ Set.Ioo 0 T) :
    ∫ t in Set.Ioo 0 T, deriv φ t * H t = -∫ t in Set.Ioo 0 T, φ t * H' t := by
  classical
  have hφac : AbsolutelyContinuousOnInterval φ 0 T :=
    ContDiffOn.absolutelyContinuousOnInterval (hφcd.contDiffOn.of_le (by simp))
  have hIBP := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hφac hHac
  -- `deriv H =ᵐ H'` 于 `uIoc 0 T`
  have hderivH : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) T → φ t * deriv H t = φ t * H' t := by
    filter_upwards [hH'] with t ht hmem
    have h2 : t ∈ Set.Icc 0 T := by
      have h3 := Set.uIoc_subset_uIcc hmem
      rwa [Set.uIcc_of_le hT.le] at h3
    rw [(ht h2).deriv]
  have hcongr : (∫ x in (0 : ℝ)..T, φ x * deriv H x) =
      ∫ x in (0 : ℝ)..T, φ x * H' x :=
    intervalIntegral.integral_congr_ae hderivH
  rw [hcongr] at hIBP
  -- `φ 0 = φ T = 0`
  have hφ0 : φ 0 = 0 := by
    by_contra h
    have hmem := hφsupp (Function.mem_support.mpr h)
    simp at hmem
  have hφT : φ T = 0 := by
    by_contra h
    have hmem := hφsupp (Function.mem_support.mpr h)
    simp at hmem
  simp only [hφ0, hφT, zero_mul, sub_zero, zero_sub] at hIBP
  -- 区间积分与 `Set.Ioo` 上的集合积分互化
  have hIooEq : ∀ f : ℝ → ℝ, ∫ s in Set.Ioo (0 : ℝ) T, f s = ∫ x in (0 : ℝ)..T, f x := by
    intro f
    rw [intervalIntegral.integral_of_le hT.le, osp_setIntegral_Ioc_eq_Ioo]
  rw [hIooEq (fun t => deriv φ t * H t), hIooEq (fun t => φ t * H' t)]
  linarith [hIBP]

/-- **分布恒等式的 AC 升级**（`moreCalculus` (ii) 的最后一步）。

设 `g, g' ∈ L¹(0,T)`，且对一切 `φ ∈ C_c^∞(0,T)` 有
`∫_{0}^{T} φ'(t) g(t) dt = -∫_{0}^{T} φ(t) g'(t) dt`
（即 `g'` 是 `g` 的分布导数）。则存在 `g` 的**绝对连续代表元** `G`，
其 a.e. 导数等于 `g'`：

`∃ G, ACOnInterval G 0 T ∧ G =ᵐ g ∧ ∀ᵐ t ∈ [0,T], HasDerivAt G (g' t) t`。

**证明**：令 `H t = ∫_0^t g'`。则 `H` 绝对连续（原函数的绝对连续性
`osp_absolutelyContinuousOnInterval_intervalIntegral`），且 a.e. `H' = g'`
（Lebesgue 微分定理 `IntervalIntegrable.ae_hasDerivAt_integral`）。
由 `osp_integral_deriv_mul_of_ac`，`H` 也满足同一分布恒等式，故 `g - H` 的
分布导数为零，由一维 du Bois-Reymond 引理
`osp_ae_eq_const_of_forall_integral_deriv_smul_eq_zero` 得 `g - H =ᵐ c`。
取 `G = c + H` 即得。 -/
theorem osp_exists_ac_rep_of_distribution_identity {T : ℝ} (hT : 0 < T) {g g' : ℝ → ℝ}
    (hg : Integrable g (volume.restrict (Set.Ioo 0 T)))
    (hg' : Integrable g' (volume.restrict (Set.Ioo 0 T)))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      Function.support φ ⊆ Set.Ioo 0 T →
      ∫ t in Set.Ioo 0 T, deriv φ t * g t = -∫ t in Set.Ioo 0 T, φ t * g' t) :
    ∃ G : ℝ → ℝ, AbsolutelyContinuousOnInterval G 0 T ∧
      G =ᵐ[volume.restrict (Set.Ioo 0 T)] g ∧
      (∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → HasDerivAt G (g' t) t) := by
  classical
  have hfin : volume (Set.Ioo (0 : ℝ) T) < ∞ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  -- `g'` 在 `0..T` 上区间可积
  have hg'i : IntervalIntegrable g' volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    exact hg'
  -- 原函数 `H t = ∫_0^t g'`
  set H : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g' s with hHdef
  have hHac : AbsolutelyContinuousOnInterval H 0 T :=
    osp_absolutelyContinuousOnInterval_intervalIntegral hg'i Set.left_mem_uIcc
  have hHcont : ContinuousOn H (Set.Icc 0 T) := by
    have h' := hHac.continuousOn
    rwa [Set.uIcc_of_le hT.le] at h'
  have hH' : ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → HasDerivAt H (g' t) t := by
    have h0 := hg'i.ae_hasDerivAt_integral (a := (0 : ℝ)) (b := T)
    rw [Set.uIcc_of_le hT.le] at h0
    filter_upwards [h0] with t ht hmem
    exact ht hmem 0 ⟨le_rfl, hT.le⟩
  -- `H` 在 `(0,T)` 上可积
  have hHI : Integrable H (volume.restrict (Set.Ioo 0 T)) :=
    Integrable.mono_measure (hHcont.integrableOn_compact isCompact_Icc)
      (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)
  -- `g - H` 的分布导数为零
  have hdiff : ∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      Function.support φ ⊆ Set.Ioo 0 T →
      (∫ t in Set.Ioo 0 T, deriv φ t * (g t - H t)) = 0 := by
    intro φ hφcd hφc hφsupp
    have h1 := h φ hφcd hφc hφsupp
    have h2 := osp_integral_deriv_mul_of_ac hT hHac hH' hφcd hφsupp
    have hI1 : Integrable (fun t => deriv φ t * g t) (volume.restrict (Set.Ioo 0 T)) := by
      obtain ⟨Cφ, hCφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hφcd.continuous_deriv (by simp)).continuousOn
      exact hg.bdd_mul ((hφcd.continuous_deriv (by simp)).aestronglyMeasurable)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact hCφ t ⟨ht.1.le, ht.2.le⟩)
    have hI2 : Integrable (fun t => deriv φ t * H t) (volume.restrict (Set.Ioo 0 T)) :=
      Integrable.mono_measure
        (((hφcd.continuous_deriv (by simp)).continuousOn.mul hHcont).integrableOn_compact
          isCompact_Icc) (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)
    have hsplit : (∫ t in Set.Ioo 0 T, deriv φ t * (g t - H t)) =
        (∫ t in Set.Ioo 0 T, deriv φ t * g t) - ∫ t in Set.Ioo 0 T, deriv φ t * H t := by
      rw [← integral_sub hI1 hI2]
      exact integral_congr_ae (Eventually.of_forall fun t => by ring)
    rw [hsplit, h1, h2]
    ring
  -- du Bois-Reymond
  obtain ⟨c, hc⟩ := osp_ae_eq_const_of_forall_integral_deriv_smul_eq_zero (X := ℝ) hT
    (hg.sub hHI) hdiff
  refine ⟨fun t => c + H t, ?_, ?_, ?_⟩
  · exact osp_absolutelyContinuousOnInterval_const_add c hHac
  · -- `c + H =ᵐ g`
    filter_upwards [hc] with t ht
    have h' : g t - H t = c := ht
    show c + H t = g t
    linarith
  · filter_upwards [hH'] with t ht hmem
    exact (ht hmem).const_add c

/-! ## 七、`moreCalculus` 分布恒等式：左端收敛的零部件（Block 1-A） -/

-- `simp` 的 `hWε` / `← hΔdef` 两条 linter 提示互相矛盾（各指对方未用），
-- 说明两者都参与了重写，故关闭该风格检查。
set_option linter.unusedSimpArgs false

/-- **极限曲线的 `L²` 范数平方**：`t ↦ ‖⟦h1zMkTime Ω (u t)⟧‖^2_{L²}`。 -/
noncomputable def h1zL2Sq (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ → ℝ :=
  fun t => ‖h1zToL2 Ω (h1zMkTime Ω (u t))‖ ^ 2

/-- **`G_ε - G` 的点态界**：
`|‖⟦U_ε(t)⟧‖² - ‖⟦U(t)⟧‖²| ≤ ‖Δ‖ (‖Δ‖ + 2‖U(t)‖_V)`，`Δ = U_ε(t) - U(t)`。

证明：`⟦U_ε⟧ - ⟦U⟧ = ⟦Δ⟧`（`map_sub`），故
`|‖⟦U_ε⟧‖ - ‖⟦U⟧‖| ≤ ‖⟦Δ⟧‖ ≤ ‖Δ‖_V`，且
`‖⟦U_ε⟧‖ ≤ ‖Δ‖_V + ‖⟦U⟧‖ ≤ ‖Δ‖_V + ‖U‖_V`；于是
`|‖a‖² - ‖b‖²| = |‖a‖-‖b‖| · |‖a‖+‖b‖| ≤ ‖Δ‖ · (‖Δ‖ + 2‖U‖)`。 -/
theorem h1zL2Sq_sub_le {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} {t : ℝ} :
    ‖h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t - h1zL2Sq (n := n) Ω u t‖ ≤
      ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ *
        (‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ +
          2 * ‖h1zMkTime Ω (u t)‖) := by
  set Wε := h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t with hWε
  set W := h1zMkTime Ω (u t) with hW
  set Δ : ℝ := ‖Wε - W‖ with hΔdef
  have hΔ0 : 0 ≤ Δ := norm_nonneg _
  have hsub : h1zToL2 Ω Wε = h1zToL2 Ω W + h1zToL2 Ω (Wε - W) := by
    rw [map_sub]; abel
  have hbd : ‖h1zToL2 Ω (Wε - W)‖ ≤ Δ := h1zToL2_norm_le (Wε - W)
  have hb : ‖h1zToL2 Ω W‖ ≤ ‖W‖ := h1zToL2_norm_le W
  have hnorm : ‖h1zToL2 Ω Wε‖ ≤ Δ + ‖W‖ := by
    rw [hsub]
    exact (norm_add_le _ _).trans (by linarith)
  have hdiff : |‖h1zToL2 Ω Wε‖ - ‖h1zToL2 Ω W‖| ≤ Δ := by
    have h2 : ‖h1zToL2 Ω Wε - h1zToL2 Ω W‖ = ‖h1zToL2 Ω (Wε - W)‖ := by
      rw [← map_sub]
    calc |‖h1zToL2 Ω Wε‖ - ‖h1zToL2 Ω W‖|
        ≤ ‖h1zToL2 Ω Wε - h1zToL2 Ω W‖ := abs_norm_sub_norm_le _ _
      _ = ‖h1zToL2 Ω (Wε - W)‖ := h2
      _ ≤ Δ := hbd
  have hsum : |‖h1zToL2 Ω Wε‖ + ‖h1zToL2 Ω W‖| ≤ Δ + 2 * ‖W‖ := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  simp only [h1zMollifyL2Sq, h1zL2Sq, hWε, hW, Real.norm_eq_abs, ← hΔdef]
  have hsq : ‖h1zToL2 Ω Wε‖ ^ 2 - ‖h1zToL2 Ω W‖ ^ 2
      = (‖h1zToL2 Ω Wε‖ - ‖h1zToL2 Ω W‖) *
        (‖h1zToL2 Ω Wε‖ + ‖h1zToL2 Ω W‖) := by ring
  rw [hsq, abs_mul]
  exact mul_le_mul hdiff hsum (abs_nonneg _) hΔ0

/-- **磨光差 `U_ε - U` 的 `L²` 收敛**（把零延拓换成 `h1zMkTime ∘ u`）。 -/
theorem h1z_tendsto_eLpNorm_mollify_sub {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u) :
    Tendsto (fun ε : ℝ => eLpNorm (fun t =>
        h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)) 2
        (volume.restrict (Set.Ioo 0 T))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine (h1z_tendsto_eLpNorm_mollify_bump (n := n) (Ω := Ω) hu).congr' ?_
  refine Eventually.of_forall fun ε => ?_
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [ospTimeZeroExtend_of_mem ht]

/-- **`ENNReal.ofReal ‖x‖ = ‖x‖ₑ`**。

`‖x‖ₑ` 走 `NNReal` 的 `coe`，`ENNReal.ofReal ‖x‖` 走
`ENNReal.ofReal_eq_coe_nnreal`；两边都是 `⟨‖x‖, norm_nonneg x⟩ : ℝ≥0`。 -/
theorem osp_ofReal_norm_eq_eNorm {E : Type*} [NormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg x)]
  rfl

/-- **`‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2)`**。 -/
theorem osp_eNorm_pow_two {E : Type*} [NormedAddCommGroup E] (x : E) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← osp_ofReal_norm_eq_eNorm x, ENNReal.ofReal_pow (norm_nonneg x) 2]

/-- **`∫ ‖f t‖² = (eLpNorm f 2 μ).toReal²`**。

用 `integral_eq_lintegral_of_nonneg_ae` + `osp_eNorm_pow_two` 把 `∫` 写成 `(∫⁻).toReal`，
再用 `eLpNorm_nnreal_pow_eq_lintegral`（`p = 2`）把 `∫⁻` 换成 `eLpNorm`，
最后 `ENNReal.rpow_natCast` + `ENNReal.toReal_pow`。**无需 `eLpNorm < ⊤`**。 -/
theorem h1z_integral_norm_sq_eq_eLpNorm_toReal {X : Type*} [NormedAddCommGroup X]
    {μ : Measure ℝ} {f : ℝ → X} (hAE : AEStronglyMeasurable f μ) :
    ∫ t, ‖f t‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  have hstep1 : ∫ t, ‖f t‖ ^ 2 ∂μ = (∫⁻ t, ‖f t‖ₑ ^ 2 ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (μ := μ) (f := fun t => ‖f t‖ ^ 2)
      (Eventually.of_forall fun t => by positivity) (hAE.norm.pow 2)]
    refine congrArg ENNReal.toReal (lintegral_congr fun t => ?_)
    exact (osp_eNorm_pow_two (x := f t)).symm
  have hstep2 : (∫⁻ t, ‖f t‖ₑ ^ 2 ∂μ) = eLpNorm f 2 μ ^ (2 : ℝ) := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2)
      (by norm_num) hAE
    simpa using h.symm
  rw [hstep1, hstep2]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num]
  rw [ENNReal.rpow_natCast, ENNReal.toReal_pow]

/-- **`eLpNorm ≤ 1 ⇒ ∫⁻ ‖f‖ₑ² ≤ 1`**（全程 `eLpNorm`，**不碰 `MemLp`**。

「全程 `eLpNorm` 路线」的最小验证块：在 `V*`（`ContinuousLinearMap`）与
`H1ZeroSpace Ω`（`Submodule` 子类型）上都可编译，不涉及两条
`ContinuousENorm` 路径的分叉。 -/
theorem h1z_lintegral_eNorm_sq_le_one_of_eLpNorm_le_one
    {X : Type*} [NormedAddCommGroup X] {μ : Measure ℝ} {f : ℝ → X}
    (hAE : AEStronglyMeasurable f μ) (h : eLpNorm f 2 μ ≤ 1) :
    ∫⁻ t, ‖f t‖ₑ ^ 2 ∂μ ≤ 1 := by
  have hp := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) (by norm_num) hAE
  have hp2 : (∫⁻ t, ‖f t‖ₑ ^ 2 ∂μ) = eLpNorm f 2 μ ^ 2 := by
    have h := hp
    simp only [show ((2 : ℝ≥0) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      ENNReal.rpow_natCast] at h
    exact h.symm
  rw [hp2]
  calc eLpNorm f 2 μ ^ 2 ≤ 1 ^ 2 := by gcongr
    _ = 1 := by norm_num

/-- **`∫ ‖U_ε - U‖² → 0`**（`Block 1-A` 的 `A_ε`）。

由 `h1z_tendsto_lintegral_eNorm_sq_mollify_bump`（`MollifyL2.lean`：
`∫⁻ ‖U_ε - U₀‖ₑ² → 0`）先换成 `h1zMkTime ∘ u`，再把 `∫⁻` 换成 `∫`：
`∫ ‖f‖² = (∫⁻ ‖f‖ₑ²).toReal`（`integral_eq_lintegral_of_nonneg_ae` + `osp_eNorm_pow_two`），
最后用 `ENNReal.tendsto_nhds_zero` + `ENNReal.toReal_mono` 夹逼。 -/
theorem h1z_tendsto_integral_norm_sq_mollify_sub
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u) :
    Tendsto (fun ε : ℝ => ∫ t in Set.Ioo 0 T,
        ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  have hbase : Tendsto (fun ε : ℝ => ∫⁻ t in Set.Ioo 0 T,
      ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ₑ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine (h1z_tendsto_lintegral_eNorm_sq_mollify_bump (n := n) (Ω := Ω) hu).congr' ?_
    refine Eventually.of_forall fun ε => ?_
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [ospTimeZeroExtend_of_mem ht]
  have hcongr : (fun ε : ℝ => ∫ t in Set.Ioo 0 T,
        ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2)
      =ᶠ[𝓝[>] (0 : ℝ)] (fun ε : ℝ => (∫⁻ t in Set.Ioo 0 T,
        ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ₑ ^ 2).toReal) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hAE : AEStronglyMeasurable (fun t : ℝ =>
        ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2)
        (volume.restrict (Set.Ioo 0 T)) := by
      have h1 : AEStronglyMeasurable (fun t : ℝ =>
          h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)
          (volume.restrict (Set.Ioo 0 T)) :=
        (h1zMollifyTime_continuous (n := n) (Ω := Ω) hu hε).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun t : ℝ => h1zMkTime Ω (u t))
          (volume.restrict (Set.Ioo 0 T)) :=
        h1z_memL2H1ZeroTime_aestronglyMeasurable hu
      exact (h1.sub h2).norm.pow 2
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t => by positivity) hAE]
    refine congrArg ENNReal.toReal (lintegral_congr fun t => ?_)
    exact (osp_eNorm_pow_two (x := h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t
      - h1zMkTime Ω (u t))).symm
  refine Tendsto.congr' hcongr.symm ?_
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards with ε
    exact lt_of_lt_of_le ha ENNReal.toReal_nonneg
  · have h1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        (∫⁻ t in Set.Ioo 0 T,
          ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ₑ ^ 2)
        ≤ ENNReal.ofReal (b / 2) :=
      ENNReal.tendsto_nhds_zero.mp hbase (ENNReal.ofReal (b / 2))
        (ENNReal.ofReal_pos.mpr (by linarith))
    filter_upwards [h1] with ε hε
    calc (∫⁻ t in Set.Ioo 0 T,
          ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ₑ ^ 2).toReal
        ≤ (ENNReal.ofReal (b / 2)).toReal :=
          ENNReal.toReal_mono (by simp) hε
      _ = b / 2 := ENNReal.toReal_ofReal (by linarith)
      _ < b := by linarith

/-! ## 八、Block 1-A 组装的基本块 -/

/-- **`‖U‖` 的 `L²` 归属**（`U = h1zMkTime ∘ u`，实值形式）。 -/
theorem h1z_memLp_norm_h1zMkTime {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u) :
    MemLp (fun t => ‖h1zMkTime Ω (u t)‖) 2
      (volume.restrict (Set.Ioo 0 T)) :=
  (h1z_memLpTime_h1zMkTime hu).norm

/-- **`B = ∫ ‖U‖² < ∞`**（Block 1-A 组装里 Hölder 的另一侧）。

由 `MemLp.integrable_norm_rpow`（`p = 2`）得 `Integrable (fun t => ‖U‖ ^ (2:ℝ))`，
再用 `Real.rpow_two` 换成 `‖U‖ ^ 2`。 -/
theorem h1z_integrable_norm_sq_h1zMkTime {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u) :
    Integrable (fun t => ‖h1zMkTime Ω (u t)‖ ^ 2)
      (volume.restrict (Set.Ioo 0 T)) := by
  have h := (h1z_memLpTime_h1zMkTime hu).integrable_norm_rpow (p := 2) (by norm_num) (by simp)
  simpa [Real.rpow_two] using h

/-- **`Δ_ε = U_ε - U` 最终属于 `L²`**（Block 1-A 组装的第 1 步）。

由 `h1z_tendsto_eLpNorm_mollify_sub` 得 `∀ᶠ ε, eLpNorm Δ_ε 2 μ ≤ 1`，
再用 `memLp_iff`（本版 `MemLp f p μ ↔ eLpNorm f p μ < ∞`，`Iff.rfl`）。

**注意**：不要走 `MemLp ⊤ → 2`（`⊤ ↦ 2` 的 `mono_exponent` 不存在）。 -/
theorem h1z_eventually_memLp_mollify_sub
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), MemLp (fun t =>
      h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)) 2
      (volume.restrict (Set.Ioo 0 T)) := by
  have h1 := ENNReal.tendsto_nhds_zero.mp
    (h1z_tendsto_eLpNorm_mollify_sub (n := n) (Ω := Ω) hu) 1 one_pos
  filter_upwards [h1] with ε hε
  exact memLp_iff.mpr (lt_of_le_of_lt hε ENNReal.one_lt_top)

/-! ## 九、Block 1-A 收口：`G_ε → G` 于 `L¹(0,T)` -/

/-- **`G_ε - G` 的范数可积**（Block 1-A 与左端收敛共用的可积性）。

由逐点界 `h1zL2Sq_sub_le` 与两个可积因子 `‖Δ_ε‖²`、`‖Δ_ε‖‖U‖`
（`hεmem.integrable_norm_rpow`、`MemLp.mul`）得控制函数可积，
再用 `Integrable.mono'` 把 `‖G_ε - G‖` 压到控制函数；强可测性由
`h1zMollifyL2Sq` 的连续性与 `⟦U⟧` 的强可测性给出。

抽成独立引理的原因：`h1z_tendsto_integral_norm_h1zL2Sq_sub` 与左端收敛
（`h1z_tendsto_integral_deriv_mul_h1zL2Sq`）需要**同一个**可积性，避免重证。 -/
theorem h1z_integrable_norm_h1zL2Sq_sub
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u)
    {ε : ℝ} (hε : 0 < ε)
    (hεmem : MemLp (fun t => h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t
      - h1zMkTime Ω (u t)) 2 (volume.restrict (Set.Ioo 0 T))) :
    Integrable (fun t => ‖h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t
      - h1zL2Sq (n := n) Ω u t‖) (volume.restrict (Set.Ioo 0 T)) := by
  classical
  set μ : Measure ℝ := volume.restrict (Set.Ioo 0 T) with hμ
  have hUnorm : MemLp (fun t => ‖h1zMkTime Ω (u t)‖) 2 μ := by
    rw [hμ]; exact (h1z_memLpTime_h1zMkTime hu).norm
  -- 可积性
  have hΔ2 : Integrable (fun t => ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t
      - h1zMkTime Ω (u t)‖ ^ 2) μ := by
    have h := hεmem.integrable_norm_rpow (p := 2) (by norm_num) (by simp)
    simpa [Real.rpow_two] using h
  have hcross : Integrable (fun t => ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t
      - h1zMkTime Ω (u t)‖ * ‖h1zMkTime Ω (u t)‖) μ := by
    have h := MemLp.mul (p := 2) (q := 2) (r := 1) hεmem.norm hUnorm
    exact memLp_one_iff_integrable.mp h
  -- 点态界
  have hpt : ∀ t, ‖h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t - h1zL2Sq (n := n) Ω u t‖
      ≤ ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2
        + 2 * (‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖
          * ‖h1zMkTime Ω (u t)‖) := by
    intro t
    have h := h1zL2Sq_sub_le (n := n) (Ω := Ω) (T := T) (u := u) (ε := ε) (t := t)
    nlinarith [h]
  -- 控制函数可积
  have hDom : Integrable (fun t => ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t
      - h1zMkTime Ω (u t)‖ ^ 2
        + 2 * (‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖
          * ‖h1zMkTime Ω (u t)‖)) μ :=
    hΔ2.add (hcross.const_mul 2)
  refine Integrable.mono' hDom ?_ ?_
  swap
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hpt t
  have h1 : AEStronglyMeasurable (fun t => h1zToL2 Ω
      (h1zMkTime Ω (u t))) μ :=
    (h1zToL2 Ω).continuous.comp_aestronglyMeasurable
      (h1z_memL2H1ZeroTime_aestronglyMeasurable hu)
  have h2 : AEStronglyMeasurable (fun t => ‖h1zToL2 Ω (h1zMkTime Ω (u t))‖ ^ 2) μ :=
    h1.norm.pow 2
  have h3 : AEStronglyMeasurable (h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε) μ :=
    (h1zMollifyL2Sq_continuous (n := n) (Ω := Ω) hu hε).aestronglyMeasurable
  have h4 : AEStronglyMeasurable (h1zL2Sq (n := n) Ω u) μ := h2
  exact (h3.sub h4).norm

/-- **`G_ε → G` 于 `L¹(0,T)`**（Block 1-A 的结论）。

逐 `ε` 的点态界 `‖G_ε-G‖ ≤ ‖Δ_ε‖² + 2‖Δ_ε‖‖U‖`（`h1zL2Sq_sub_le`）给出
`∫‖G_ε-G‖ ≤ A_ε + 2∫‖Δ_ε‖‖U‖`；交叉项由 Hölder（`p = q = 2`）给出
`∫‖Δ_ε‖‖U‖ ≤ A_ε^{1/2} B^{1/2} = (A_ε B)^{1/2}`；于是
`∫‖G_ε-G‖ ≤ A_ε + 2(A_ε B)^{1/2} → 0`（`A_ε → 0` 见
`h1z_tendsto_integral_norm_sq_mollify_sub`）。 -/
theorem h1z_tendsto_integral_norm_h1zL2Sq_sub
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u) :
    Tendsto (fun ε : ℝ => ∫ t in Set.Ioo 0 T,
        ‖h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t - h1zL2Sq (n := n) Ω u t‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  set μ : Measure ℝ := volume.restrict (Set.Ioo 0 T) with hμ
  -- `U` 侧的两个基础事实
  have hU2 : MemLp (fun t => h1zMkTime Ω (u t)) 2 μ := by
    rw [hμ]; exact h1z_memLpTime_h1zMkTime hu
  have hUnorm : MemLp (fun t => ‖h1zMkTime Ω (u t)‖) 2 μ := by
    rw [hμ]; exact h1z_memLp_norm_h1zMkTime hu
  have hBint : Integrable (fun t => ‖h1zMkTime Ω (u t)‖ ^ 2) μ := by
    rw [hμ]; exact h1z_integrable_norm_sq_h1zMkTime hu
  set B : ℝ := ∫ t, ‖h1zMkTime Ω (u t)‖ ^ 2 ∂μ with hBdef
  have hB0 : 0 ≤ B := integral_nonneg fun t => by positivity
  -- `A_ε → 0`
  have hA : Tendsto (fun ε : ℝ => ∫ t,
      ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2 ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [hμ] using h1z_tendsto_integral_norm_sq_mollify_sub (n := n) (Ω := Ω) hu
  -- `(A_ε B)^{1/2} → 0`
  have hAB : Tendsto (fun ε : ℝ => (∫ t,
      ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2 ∂μ) * B)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hA.mul_const B
  have hsqrt : Tendsto (fun ε : ℝ => Real.sqrt ((∫ t,
      ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2 ∂μ) * B))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards with ε
      exact lt_of_lt_of_le ha (Real.sqrt_nonneg _)
    · have h1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (∫ t,
          ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2 ∂μ) * B
          < (b / 2) ^ 2 :=
        (tendsto_order.1 hAB).2 ((b / 2) ^ 2) (by positivity)
      filter_upwards [h1] with ε hε
      have h2 : Real.sqrt ((b / 2) ^ 2) = b / 2 := Real.sqrt_sq (by linarith)
      have h3 : Real.sqrt ((∫ t,
          ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2 ∂μ) * B)
          ≤ Real.sqrt ((b / 2) ^ 2) := Real.sqrt_le_sqrt (le_of_lt hε)
      linarith
  -- 收口
  set gfun : ℝ → ℝ := fun ε => (∫ t, ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2 ∂μ) + 2 * Real.sqrt ((∫ t, ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2 ∂μ) * B) with hgf
  have hg : Tendsto gfun (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [hgf]
    simpa using hA.add (hsqrt.const_mul 2)
  refine squeeze_zero' (Eventually.of_forall fun ε =>
    integral_nonneg fun t => norm_nonneg _) ?_ hg
  filter_upwards [h1z_eventually_memLp_mollify_sub (n := n) (Ω := Ω) hu,
    self_mem_nhdsWithin] with ε hεmem hε
  set Aε : ℝ := ∫ t, ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t
    - h1zMkTime Ω (u t)‖ ^ 2 ∂μ with hAεdef
  have hAε0 : 0 ≤ Aε := by rw [hAεdef]; exact integral_nonneg fun t => by positivity
  -- 可积性
  have hΔ2 : Integrable (fun t => ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t
      - h1zMkTime Ω (u t)‖ ^ 2) μ := by
    have h := hεmem.integrable_norm_rpow (p := 2) (by norm_num) (by simp)
    simpa [Real.rpow_two] using h
  have hcross : Integrable (fun t => ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t
      - h1zMkTime Ω (u t)‖ * ‖h1zMkTime Ω (u t)‖) μ := by
    have h := MemLp.mul (p := 2) (q := 2) (r := 1) hεmem.norm hUnorm
    exact memLp_one_iff_integrable.mp h
  -- 点态界
  have hpt : ∀ t, ‖h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t - h1zL2Sq (n := n) Ω u t‖
      ≤ ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2
        + 2 * (‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖
          * ‖h1zMkTime Ω (u t)‖) := by
    intro t
    have h := h1zL2Sq_sub_le (n := n) (Ω := Ω) (T := T) (u := u) (ε := ε) (t := t)
    nlinarith [h]
  -- 控制函数可积
  have hDom : Integrable (fun t => ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t
      - h1zMkTime Ω (u t)‖ ^ 2
        + 2 * (‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖
          * ‖h1zMkTime Ω (u t)‖)) μ :=
    hΔ2.add (hcross.const_mul 2)
  -- 左端可积（抽成独立引理 `h1z_integrable_norm_h1zL2Sq_sub`，与左端收敛共用）
  have hLHSint : Integrable (fun t => ‖h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t
      - h1zL2Sq (n := n) Ω u t‖) μ := by
    rw [hμ]
    exact h1z_integrable_norm_h1zL2Sq_sub (n := n) (Ω := Ω) hu hε hεmem
  -- Hölder
  have hHolder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq (μ := μ)
    (p := 2) (q := 2) (⟨by norm_num, by norm_num, by norm_num⟩ : Real.HolderConjugate 2 2)
    hεmem hU2
  have e1 : (∫ a, ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u a
      - h1zMkTime Ω (u a)‖ ^ (2 : ℝ) ∂μ) = Aε := by
    rw [hAεdef]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp [Real.rpow_two])
  have e2 : (∫ a, ‖h1zMkTime Ω (u a)‖ ^ (2 : ℝ) ∂μ) = B := by
    rw [hBdef]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp [Real.rpow_two])
  rw [e1, e2] at hHolder
  have e3 : Aε ^ (1 / 2 : ℝ) = Real.sqrt Aε := by
    rw [Real.sqrt_eq_rpow]
  have e4 : B ^ (1 / 2 : ℝ) = Real.sqrt B := by
    rw [Real.sqrt_eq_rpow]
  rw [e3, e4] at hHolder
  have e5 : Real.sqrt Aε * Real.sqrt B = Real.sqrt (Aε * B) := (Real.sqrt_mul hAε0 B).symm
  -- 主估计
  calc ∫ t, ‖h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t - h1zL2Sq (n := n) Ω u t‖ ∂μ
      ≤ ∫ t, (‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2
          + 2 * (‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖
            * ‖h1zMkTime Ω (u t)‖)) ∂μ :=
        integral_mono_ae hLHSint hDom (Eventually.of_forall hpt)
    _ = Aε + 2 * ∫ t, ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t
          - h1zMkTime Ω (u t)‖ * ‖h1zMkTime Ω (u t)‖ ∂μ := by
        rw [integral_add hΔ2 (hcross.const_mul 2), integral_const_mul, hAεdef]
    _ ≤ Aε + 2 * Real.sqrt (Aε * B) := by
        have h := hHolder
        rw [e5] at h
        linarith

/-! ## 十、Block 1-B-0 / 1-B-1：核的质量下界与上界 -/

/-- **核的质量下界**：`ε ≤ ∫ x, (ospBump ε) x`。

`ospBump ε = ⟨ε/2, ε, …⟩` 在 `closedBall 0 (ε/2)` 上恒为 `1`
（`ContDiffBump.one_of_mem_closedBall`），而 `volume (closedBall 0 (ε/2)) = ofReal ε`
（`Real.volume_closedBall`）；再用子集上的积分单调。

这是 1-B 唯一新增的小引理，用于推出 `|ρ_ε t| ≤ 1/ε`。 -/
theorem osp_integral_ospBump_ge {ε : ℝ} (hε : 0 < ε) :
    ε ≤ ∫ x, (ospBump ε) x ∂volume := by
  set B := ospBump ε with hB
  have hb : B = ⟨ε / 2, ε, by linarith, by linarith⟩ := ospBump_apply_pos hε
  have hrIn : B.rIn = ε / 2 := by rw [hb]
  set c : Set ℝ := Metric.closedBall (0 : ℝ) (ε / 2) with hc
  have hIcomp : IsCompact c := isCompact_closedBall (0 : ℝ) (ε / 2)
  have hfin : volume c < ∞ := hIcomp.measure_lt_top
  -- 全局与局部可积性
  have hBint : Integrable (fun x => B x) volume :=
    B.continuous.integrable_of_hasCompactSupport B.hasCompactSupport
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) c volume :=
    integrableOn_const hfin.ne
  have h2 : IntegrableOn (fun x : ℝ => B x) c volume :=
    (B.continuous.continuousOn).integrableOn_compact hIcomp
  -- 逐点 `1 ≤ B x` 于 `c`
  have hle : ∀ x ∈ c, (1 : ℝ) ≤ B x := by
    intro x hx
    have hx' : x ∈ Metric.closedBall (0 : ℝ) B.rIn := by rw [hrIn, ← hc]; exact hx
    rw [B.one_of_mem_closedBall hx']
  have hmono : (∫ x in c, (1 : ℝ) ∂volume) ≤ ∫ x in c, B x ∂volume := by
    refine integral_mono_ae h1 h2 ?_
    filter_upwards [ae_restrict_mem hIcomp.measurableSet] with x hx
    exact hle x hx
  -- 常数积分
  have hconst : (∫ x in c, (1 : ℝ) ∂volume) = ε := by
    rw [MeasureTheory.setIntegral_const]
    have hmeas : volume c = ENNReal.ofReal ε := by
      rw [hc, Real.volume_closedBall]
      congr 1
      ring
    rw [smul_eq_mul, mul_one]
    show (volume c).toReal = ε
    rw [hmeas, ENNReal.toReal_ofReal hε.le]
  -- 子集上的积分 ≤ 全空间上的积分
  have h3 : (∫ x in c, B x ∂volume) ≤ ∫ x, B x ∂volume :=
    setIntegral_le_integral hBint (Eventually.of_forall fun x => B.nonneg)
  calc ε = (∫ x in c, (1 : ℝ) ∂volume) := hconst.symm
    _ ≤ ∫ x in c, B x ∂volume := hmono
    _ ≤ ∫ x, B x ∂volume := h3

/-- **核的一致上界**：`|ospKernel ε t| ≤ 1/ε`。 -/
theorem osp_abs_ospKernel_le_inv {ε t : ℝ} (hε : 0 < ε) :
    |ospKernel ε t| ≤ 1 / ε := by
  have h0 : 0 ≤ ospKernel ε t := ospKernel_nonneg ε t
  rw [abs_of_nonneg h0]
  refine (ospKernel_le t).trans ?_
  have hpos : 0 < ∫ x, (ospBump ε) x ∂volume := (ospBump ε).integral_pos
  calc (∫ x, (ospBump ε) x ∂volume)⁻¹
      = 1 / (∫ x, (ospBump ε) x ∂volume) := (one_div _).symm
    _ ≤ 1 / ε := one_div_le_one_div_of_le hε (osp_integral_ospBump_ge hε)

/-- **核的全局 `L¹` 质量为 `1`**：`∫ t, |ospKernel ε t| = 1`。 -/
theorem osp_integral_abs_ospKernel {ε : ℝ} :
    ∫ t, |ospKernel ε t| = 1 := by
  rw [show (fun t => |ospKernel ε t|) = fun t => ospKernel ε t from
    funext fun t => abs_of_nonneg (ospKernel_nonneg ε t)]
  exact ospKernel_integral ε

/-! ## 十一、Block 1-B-2：两个标量核估计（显式 `O(ε)` 常数） -/

/-- **核在 `(0,T)` 上的 `L¹` 质量 ≤ 1`**（`osp_integral_abs_ospKernel` 的区间版）。 -/
theorem h1z_integral_abs_ospKernel_le {ε T : ℝ} (hε : 0 < ε) :
    ∫ t in Set.Ioo 0 T, |ospKernel ε t| ≤ 1 := by
  have hKint : Integrable (fun t : ℝ => |ospKernel ε t|) volume :=
    (ospKernel_continuous ε).abs.integrable_of_hasCompactSupport
      (ospKernel_hasCompactSupport hε).abs
  have h : (∫ t in Set.Ioo 0 T, |ospKernel ε t|) ≤ ∫ t, |ospKernel ε t| :=
    setIntegral_le_integral hKint (Eventually.of_forall fun t => abs_nonneg _)
  rwa [osp_integral_abs_ospKernel] at h

/-- **核的 `L¹` 估计**：`∫_{t∈(0,T)} |ζ(t)ρ_ε(t)| ≤ Lε`。

逐点：若 `ρ_ε(t) = 0` 则两边为 0；否则 `|t| ≤ ε`
（`ospKernel_eq_zero_of_rOut_lt`），故 `|ζ(t)| ≤ L|t| ≤ Lε`；于是
`|ζρ_ε| ≤ Lε|ρ_ε|`，再用 `h1z_integral_abs_ospKernel_le`。不做换元。 -/
theorem h1z_integral_abs_zeta_mul_kernel_le {T ε L : ℝ} (hε : 0 < ε)
    {ζ : ℝ → ℝ} (hζ : ∀ t : ℝ, |ζ t| ≤ L * |t|)
    (hζaes : AEStronglyMeasurable ζ volume) (hL : 0 ≤ L) :
    ∫ t in Set.Ioo 0 T, |ζ t| * |ospKernel ε t| ≤ L * ε := by
  classical
  have hKint : Integrable (fun t : ℝ => |ospKernel ε t|) volume :=
    (ospKernel_continuous ε).abs.integrable_of_hasCompactSupport
      (ospKernel_hasCompactSupport hε).abs
  have hpt : ∀ t : ℝ, |ζ t| * |ospKernel ε t| ≤ L * ε * |ospKernel ε t| := by
    intro t
    by_cases hz : ospKernel ε t = 0
    · rw [hz]; simp
    · have hsupp : |t| ≤ ε := by
        by_contra hc
        rw [not_le] at hc
        exact hz (ospKernel_eq_zero_of_rOut_lt hε hc)
      have h2 : L * |t| ≤ L * ε := mul_le_mul_of_nonneg_left hsupp hL
      exact mul_le_mul_of_nonneg_right (le_trans (hζ t) h2) (abs_nonneg _)
  have hdom : Integrable (fun t : ℝ => L * ε * |ospKernel ε t|)
      (volume.restrict (Set.Ioo 0 T)) :=
    Integrable.mono_measure (hKint.const_mul (L * ε)) Measure.restrict_le_self
  have hLint : Integrable (fun t : ℝ => |ζ t| * |ospKernel ε t|)
      (volume.restrict (Set.Ioo 0 T)) := by
    refine Integrable.mono' hdom ?_ (Eventually.of_forall fun t => ?_)
    · exact (hζaes.norm.mul hKint.aestronglyMeasurable).mono_measure
        Measure.restrict_le_self
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpt t
  have hmono : (∫ t in Set.Ioo 0 T, |ζ t| * |ospKernel ε t|)
      ≤ ∫ t in Set.Ioo 0 T, L * ε * |ospKernel ε t| :=
    integral_mono_ae hLint hdom (Eventually.of_forall hpt)
  have hconst : (∫ t in Set.Ioo 0 T, L * ε * |ospKernel ε t|)
      = L * ε * ∫ t in Set.Ioo 0 T, |ospKernel ε t| :=
    integral_const_mul (L * ε) _
  have hle1 := h1z_integral_abs_ospKernel_le (ε := ε) (T := T) hε
  have hL0 : 0 ≤ L * ε := mul_nonneg hL hε.le
  calc (∫ t in Set.Ioo 0 T, |ζ t| * |ospKernel ε t|)
      ≤ ∫ t in Set.Ioo 0 T, L * ε * |ospKernel ε t| := hmono
    _ = L * ε * ∫ t in Set.Ioo 0 T, |ospKernel ε t| := hconst
    _ ≤ L * ε * 1 := mul_le_mul_of_nonneg_left hle1 hL0
    _ = L * ε := mul_one _

/-- **核的 `L²` 估计**：`∫_{t∈(0,T)} |ζ(t)ρ_ε(t)|² ≤ L²ε`。

逐点：`|ζρ|^2 ≤ (Lε)^2 |ρ|^2 ≤ (Lε)^2 (1/ε)|ρ|`
（中间用 `|ρ_ε| ≤ 1/ε`），而 `(Lε)^2 (1/ε) = L^2ε`；
再用 `h1z_integral_abs_ospKernel_le`。 -/
theorem h1z_integral_sq_abs_zeta_mul_kernel_le {T ε L : ℝ} (hε : 0 < ε)
    {ζ : ℝ → ℝ} (hζ : ∀ t : ℝ, |ζ t| ≤ L * |t|)
    (hζaes : AEStronglyMeasurable ζ volume) (hL : 0 ≤ L) :
    ∫ t in Set.Ioo 0 T, (|ζ t| * |ospKernel ε t|) ^ 2 ≤ L ^ 2 * ε := by
  classical
  have hKint : Integrable (fun t : ℝ => |ospKernel ε t|) volume :=
    (ospKernel_continuous ε).abs.integrable_of_hasCompactSupport
      (ospKernel_hasCompactSupport hε).abs
  -- 系数恒等式（把 `1/ε` 当作原子用 `ring`）
  have hcoef : (L * ε) ^ 2 * (1 / ε) = L ^ 2 * ε := by
    field_simp
  have hpt : ∀ t : ℝ, (|ζ t| * |ospKernel ε t|) ^ 2 ≤ L ^ 2 * ε * |ospKernel ε t| := by
    intro t
    by_cases hz : ospKernel ε t = 0
    · rw [hz]; simp
    · have hsupp : |t| ≤ ε := by
        by_contra hc
        rw [not_le] at hc
        exact hz (ospKernel_eq_zero_of_rOut_lt hε hc)
      have h1 : |ζ t| ≤ L * ε := le_trans (hζ t) (mul_le_mul_of_nonneg_left hsupp hL)
      have h2 : |ospKernel ε t| ^ 2 ≤ (1 / ε) * |ospKernel ε t| := by
        have h3 := osp_abs_ospKernel_le_inv (ε := ε) (t := t) hε
        nlinarith [abs_nonneg (ospKernel ε t), h3, hε]
      have h5 : |ζ t| ^ 2 ≤ (L * ε) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc (|ζ t| * |ospKernel ε t|) ^ 2 = |ζ t| ^ 2 * |ospKernel ε t| ^ 2 := by ring
        _ ≤ (L * ε) ^ 2 * |ospKernel ε t| ^ 2 :=
            mul_le_mul_of_nonneg_right h5 (by positivity)
        _ ≤ (L * ε) ^ 2 * ((1 / ε) * |ospKernel ε t|) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((L * ε) ^ 2 * (1 / ε)) * |ospKernel ε t| := by ring
        _ = L ^ 2 * ε * |ospKernel ε t| := by rw [hcoef]
  have hdom : Integrable (fun t : ℝ => L ^ 2 * ε * |ospKernel ε t|)
      (volume.restrict (Set.Ioo 0 T)) :=
    Integrable.mono_measure (hKint.const_mul (L ^ 2 * ε)) Measure.restrict_le_self
  have hLint : Integrable (fun t : ℝ => (|ζ t| * |ospKernel ε t|) ^ 2)
      (volume.restrict (Set.Ioo 0 T)) := by
    refine Integrable.mono' hdom ?_ (Eventually.of_forall fun t => ?_)
    · exact ((hζaes.norm.mul hKint.aestronglyMeasurable).pow 2).mono_measure
        Measure.restrict_le_self
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpt t
  have hmono : (∫ t in Set.Ioo 0 T, (|ζ t| * |ospKernel ε t|) ^ 2)
      ≤ ∫ t in Set.Ioo 0 T, L ^ 2 * ε * |ospKernel ε t| :=
    integral_mono_ae hLint hdom (Eventually.of_forall hpt)
  have hconst : (∫ t in Set.Ioo 0 T, L ^ 2 * ε * |ospKernel ε t|)
      = L ^ 2 * ε * ∫ t in Set.Ioo 0 T, |ospKernel ε t| :=
    integral_const_mul (L ^ 2 * ε) _
  have hle1 := h1z_integral_abs_ospKernel_le (ε := ε) (T := T) hε
  have hL0 : 0 ≤ L ^ 2 * ε := by positivity
  calc (∫ t in Set.Ioo 0 T, (|ζ t| * |ospKernel ε t|) ^ 2)
      ≤ ∫ t in Set.Ioo 0 T, L ^ 2 * ε * |ospKernel ε t| := hmono
    _ = L ^ 2 * ε * ∫ t in Set.Ioo 0 T, |ospKernel ε t| := hconst
    _ ≤ L ^ 2 * ε * 1 := mul_le_mul_of_nonneg_left hle1 hL0
    _ = L ^ 2 * ε := mul_one _

/-! ## 十二、Block 1-B-3 的前置：`‖U_ε‖` 的与 `ε` 无关界 -/

/-- **`U_ε` 的 `L²(0,T;V)` 范数最终有界**（与 `ε` 无关）。

由 `h1z_tendsto_eLpNorm_mollify_sub`（`U_ε → U` 于 `L²(0,T;V)`）取「最终
`eLpNorm Δ_ε ≤ 1`」，再用三角不等式
`eLpNorm U_ε ≤ eLpNorm Δ_ε + eLpNorm U`，取 `C := 1 + eLpNorm U`（有限）。

**只需「最终有界」**（`∀ᶠ ε`），不需要对所有 `ε` 一致。 -/
theorem h1z_eventually_eLpNorm_mollify_le
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      eLpNorm (fun t => h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t) 2
        (volume.restrict (Set.Ioo 0 T)) ≤ C := by
  classical
  have hΔ := ENNReal.tendsto_nhds_zero.mp
    (h1z_tendsto_eLpNorm_mollify_sub (n := n) (Ω := Ω) hu) 1 one_pos
  have hUfin : eLpNorm (fun t => h1zMkTime Ω (u t)) 2
      (volume.restrict (Set.Ioo 0 T)) < ⊤ :=
    memLp_iff.mp (h1z_memLpTime_h1zMkTime hu)
  have hUaes : AEStronglyMeasurable (fun t => h1zMkTime Ω (u t))
      (volume.restrict (Set.Ioo 0 T)) :=
    h1z_memL2H1ZeroTime_aestronglyMeasurable hu
  refine ⟨1 + eLpNorm (fun t => h1zMkTime Ω (u t)) 2
    (volume.restrict (Set.Ioo 0 T)),
    ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hUfin⟩, ?_⟩
  filter_upwards [hΔ, self_mem_nhdsWithin] with ε hε hεpos
  have h1 : AEStronglyMeasurable (fun t =>
      h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t))
      (volume.restrict (Set.Ioo 0 T)) :=
    ((h1zMollifyTime_continuous (n := n) (Ω := Ω) hu hεpos).aestronglyMeasurable).sub hUaes
  calc eLpNorm (fun t => h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t) 2
        (volume.restrict (Set.Ioo 0 T))
      = eLpNorm (fun t => (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t
          - h1zMkTime Ω (u t)) + h1zMkTime Ω (u t)) 2
          (volume.restrict (Set.Ioo 0 T)) := by
        congr 1
        funext t
        abel
    _ ≤ eLpNorm (fun t => h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t
          - h1zMkTime Ω (u t)) 2 (volume.restrict (Set.Ioo 0 T))
        + eLpNorm (fun t => h1zMkTime Ω (u t)) 2 (volume.restrict (Set.Ioo 0 T)) :=
        eLpNorm_add_le (by norm_num)
    _ ≤ 1 + eLpNorm (fun t => h1zMkTime Ω (u t)) 2 (volume.restrict (Set.Ioo 0 T)) := by
        gcongr

/-! ## 十三、Block 1-B-3 第二项（第一轮）：两处可积性 -/

/-- **逐点 CLM 求值的强可测性**：`t ↦ (F t)(x t)`。

mathlib 没有现成引理，三条引理拼（README 第 27 条）。
**不要**加 `.mono_measure`：`h1z_aestronglyMeasurable_vstarRep` 的类型已经是
`AEStronglyMeasurable … (volume.restrict (Ioo 0 T))`（来自 `MemL2Hneg1Time` 第 4 条）。 -/
theorem h1z_aestronglyMeasurable_vstar_apply {
    Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    {x : ℝ → H1ZeroSpace Ω}
    (hx : AEStronglyMeasurable x (volume.restrict (Set.Ioo 0 T)))
    (hv : MemL2Hneg1Time Ω T v) :
    AEStronglyMeasurable (fun t => ospVStarDerivCurve Ω v t (x t))
      (volume.restrict (Set.Ioo 0 T)) :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    ((h1z_aestronglyMeasurable_vstarRep hv).prodMk hx)

/-- **第一处可积性**：`t ↦ ζ(t)·(F(t))(U(t))` 可积。

控制函数 `C_ζ·‖F‖‖U‖` 的可积性由 `MemLp.mul`（`p = q = 2`、`r = 1`）。
点态界全程在 `‖·‖` 里做（`norm_mul` + `le_opNorm`），只最后一步把
`‖ζ t‖` 换成 `|ζ t|`。 -/
theorem h1z_integrable_zeta_vstar_apply_mkTime
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    {ζ : ℝ → ℝ} {Cζ : ℝ} (hζ : ∀ t : ℝ, |ζ t| ≤ Cζ)
    (hζaes : AEStronglyMeasurable ζ volume) (hCζ : 0 ≤ Cζ) :
    Integrable (fun t => ζ t
      * (ospVStarDerivCurve Ω v t (h1zMkTime Ω (u t))))
      (volume.restrict (Set.Ioo 0 T)) := by
  classical
  have hUaes : AEStronglyMeasurable (fun t => h1zMkTime Ω (u t))
      (volume.restrict (Set.Ioo 0 T)) := h1z_memL2H1ZeroTime_aestronglyMeasurable hu
  have haes : AEStronglyMeasurable (fun t => ζ t
      * (ospVStarDerivCurve Ω v t (h1zMkTime Ω (u t))))
      (volume.restrict (Set.Ioo 0 T)) :=
    (hζaes.mono_measure Measure.restrict_le_self).mul
      (h1z_aestronglyMeasurable_vstar_apply (T := T) hUaes hv)
  have hFnorm : MemLp (fun t => ‖ospVStarDerivCurve Ω v t‖) 2
      (volume.restrict (Set.Ioo 0 T)) := (h1z_memLpTime_vstarRep hv).norm
  have hUnorm : MemLp (fun t => ‖h1zMkTime Ω (u t)‖) 2
      (volume.restrict (Set.Ioo 0 T)) := (h1z_memLpTime_h1zMkTime hu).norm
  have hprod : Integrable (fun t => ‖ospVStarDerivCurve Ω v t‖
      * ‖h1zMkTime Ω (u t)‖) (volume.restrict (Set.Ioo 0 T)) :=
    memLp_one_iff_integrable.mp (MemLp.mul (p := 2) (q := 2) (r := 1) hFnorm hUnorm)
  have hdom : Integrable (fun t => Cζ * (‖ospVStarDerivCurve Ω v t‖
      * ‖h1zMkTime Ω (u t)‖)) (volume.restrict (Set.Ioo 0 T)) :=
    hprod.const_mul Cζ
  refine Integrable.mono' hdom haes (Eventually.of_forall fun t => ?_)
  have h2 : ‖(ospVStarDerivCurve Ω v t) (h1zMkTime Ω (u t))‖
      ≤ ‖ospVStarDerivCurve Ω v t‖ * ‖h1zMkTime Ω (u t)‖ :=
    ContinuousLinearMap.le_opNorm _ _
  calc ‖ζ t * (ospVStarDerivCurve Ω v t (h1zMkTime Ω (u t)))‖
      = ‖ζ t‖ * ‖(ospVStarDerivCurve Ω v t) (h1zMkTime Ω (u t))‖ := norm_mul _ _
    _ ≤ Cζ * (‖ospVStarDerivCurve Ω v t‖ * ‖h1zMkTime Ω (u t)‖) :=
        mul_le_mul (by simpa [Real.norm_eq_abs] using hζ t) h2 (norm_nonneg _) hCζ

/-- **第二处可积性**：`t ↦ ζ(t)·(F(t))(U_ε(t))` 可积。

与上一条同构；`MemLp U_ε 2 μ` 与 `AST U_ε` 作为假设传入
（下游由 `h1z_eventually_eLpNorm_mollify_le` + `memLp_iff.mpr` 与
`h1zMollifyTime_continuous` 提供，避开 `MemLp.add`）。 -/
theorem h1z_integrable_zeta_vstar_apply_mollify
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    {ζ : ℝ → ℝ} {Cζ : ℝ} (hζ : ∀ t : ℝ, |ζ t| ≤ Cζ)
    (hζaes : AEStronglyMeasurable ζ volume) (hCζ : 0 ≤ Cζ) {ε : ℝ}
    (hUεaes : AEStronglyMeasurable
      (fun t => h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)
      (volume.restrict (Set.Ioo 0 T)))
    (hUε : MemLp (fun t => h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t) 2
      (volume.restrict (Set.Ioo 0 T))) :
    Integrable (fun t => ζ t * (ospVStarDerivCurve Ω v t
      (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)))
      (volume.restrict (Set.Ioo 0 T)) := by
  classical
  have haes : AEStronglyMeasurable (fun t => ζ t
      * (ospVStarDerivCurve Ω v t
        (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)))
      (volume.restrict (Set.Ioo 0 T)) :=
    (hζaes.mono_measure Measure.restrict_le_self).mul
      (h1z_aestronglyMeasurable_vstar_apply (T := T) hUεaes hv)
  have hFnorm : MemLp (fun t => ‖ospVStarDerivCurve Ω v t‖) 2
      (volume.restrict (Set.Ioo 0 T)) := (h1z_memLpTime_vstarRep hv).norm
  have hUnorm : MemLp (fun t => ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖) 2
      (volume.restrict (Set.Ioo 0 T)) := hUε.norm
  have hprod : Integrable (fun t => ‖ospVStarDerivCurve Ω v t‖
      * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖)
      (volume.restrict (Set.Ioo 0 T)) :=
    memLp_one_iff_integrable.mp (MemLp.mul (p := 2) (q := 2) (r := 1) hFnorm hUnorm)
  have hdom : Integrable (fun t => Cζ * (‖ospVStarDerivCurve Ω v t‖
      * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖))
      (volume.restrict (Set.Ioo 0 T)) :=
    hprod.const_mul Cζ
  refine Integrable.mono' hdom haes (Eventually.of_forall fun t => ?_)
  have h2 : ‖(ospVStarDerivCurve Ω v t)
        (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)‖
      ≤ ‖ospVStarDerivCurve Ω v t‖
        * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖ :=
    ContinuousLinearMap.le_opNorm _ _
  calc ‖ζ t * (ospVStarDerivCurve Ω v t
        (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t))‖
      = ‖ζ t‖ * ‖(ospVStarDerivCurve Ω v t)
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)‖ := norm_mul _ _
    _ ≤ Cζ * (‖ospVStarDerivCurve Ω v t‖
        * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖) :=
        mul_le_mul (by simpa [Real.norm_eq_abs] using hζ t) h2 (norm_nonneg _) hCζ

/-! ## 十四、Block 1-B-3 第二项：Hölder + `squeeze_zero'` 收口 -/

/-- **第二项的收敛**：`∫ ζ (F)(U_ε) → ∫ ζ (F)(U)`。

差值 `= ∫ ζ (F)(Δ_ε)`（`map_sub` + `integral_sub`）；逐点
`‖ζ·(F)(Δ)‖ ≤ C_ζ‖F‖‖Δ‖`；Hölder 走 **实值**
`integral_mul_le_Lp_mul_Lq_of_nonneg`（`f = fun t => ‖F t‖`、`g = fun t => ‖Δ t‖`），
`∫‖F‖‖Δ‖ ≤ √(∫‖F‖²)·√(∫‖Δ‖²)`；上界
`(C_ζ√BF)·√A_ε → 0`（只有一个 `√` 随 `ε` 变）。 -/
theorem h1z_tendsto_integral_zeta_vstar_mollify_sub
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    {ζ : ℝ → ℝ} {Cζ : ℝ} (hζ : ∀ t : ℝ, |ζ t| ≤ Cζ)
    (hζaes : AEStronglyMeasurable ζ volume) (hCζ : 0 ≤ Cζ) :
    Tendsto (fun ε : ℝ => ∫ t in Set.Ioo 0 T,
        ζ t * (ospVStarDerivCurve Ω v t
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in Set.Ioo 0 T,
        ζ t * (ospVStarDerivCurve Ω v t (h1zMkTime Ω (u t))))) := by
  classical
  set μ : Measure ℝ := volume.restrict (Set.Ioo 0 T) with hμ
  -- `BF = ∫‖F‖²`
  have hFint : Integrable (fun t => ‖ospVStarDerivCurve Ω v t‖ ^ 2) μ := by
    have h : Integrable (fun t => ‖ospVStarDerivCurve Ω v t‖ ^ (2 : ℝ))
        (volume.restrict (Set.Ioo 0 T)) :=
      (h1z_memLpTime_vstarRep hv).integrable_norm_rpow (p := 2) (by norm_num) (by simp)
    rw [hμ]
    simpa [Real.rpow_two] using h
  set BF : ℝ := ∫ t, ‖ospVStarDerivCurve Ω v t‖ ^ 2 ∂μ with hBF
  have hBF0 : 0 ≤ BF := integral_nonneg fun t => by positivity
  -- `A_ε → 0`
  have hA : Tendsto (fun ε : ℝ => ∫ t,
      ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2 ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [hμ] using h1z_tendsto_integral_norm_sq_mollify_sub (n := n) (Ω := Ω) hu
  -- `√A_ε → 0`
  have hsqrtA : Tendsto (fun ε : ℝ => Real.sqrt (∫ t,
      ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2 ∂μ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards with ε
      exact lt_of_lt_of_le ha (Real.sqrt_nonneg _)
    · have h1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (∫ t,
          ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2 ∂μ)
          < (b / 2) ^ 2 :=
        (tendsto_order.1 hA).2 ((b / 2) ^ 2) (by positivity)
      filter_upwards [h1] with ε hε
      have h2 : Real.sqrt ((b / 2) ^ 2) = b / 2 := Real.sqrt_sq (by linarith)
      have h3 : Real.sqrt (∫ t,
          ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2 ∂μ)
          ≤ Real.sqrt ((b / 2) ^ 2) := Real.sqrt_le_sqrt (le_of_lt hε)
      linarith
  have hg : Tendsto (fun ε : ℝ => (Cζ * Real.sqrt BF) * Real.sqrt (∫ t,
      ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2 ∂μ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hsqrtA.const_mul (Cζ * Real.sqrt BF)
  -- `U_ε` 的最终有界
  obtain ⟨Cb, hCbfin, hCbbd⟩ := h1z_eventually_eLpNorm_mollify_le (n := n) (Ω := Ω) hu
  have hCbbd' : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      eLpNorm (fun t => h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t) 2 μ ≤ Cb := by
    rw [hμ]; exact hCbbd
  have hmain : Tendsto (fun ε : ℝ => ‖(∫ t in Set.Ioo 0 T,
        ζ t * (ospVStarDerivCurve Ω v t
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t))) - (∫ t in Set.Ioo 0 T,
        ζ t * (ospVStarDerivCurve Ω v t (h1zMkTime Ω (u t))))‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun ε => norm_nonneg _) ?_ hg
    filter_upwards [h1z_eventually_memLp_mollify_sub (n := n) (Ω := Ω) hu, hCbbd',
      self_mem_nhdsWithin] with ε hεmem hεbd hεpos
    -- `U_ε` 的 MemLp / AST
    have hUε : MemLp (fun t => h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t) 2 μ :=
      memLp_iff.mpr (lt_of_le_of_lt hεbd hCbfin)
    have hUεaes : AEStronglyMeasurable
        (fun t => h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t) μ :=
      (h1zMollifyTime_continuous (n := n) (Ω := Ω) hu hεpos).aestronglyMeasurable
    -- 两端可积
    have hIUε := h1z_integrable_zeta_vstar_apply_mollify (T := T) hu hv hζ hζaes hCζ
      hUεaes hUε
    have hIU : Integrable (fun t => ζ t
        * (ospVStarDerivCurve Ω v t (h1zMkTime Ω (u t)))) μ :=
      h1z_integrable_zeta_vstar_apply_mkTime (T := T) hu hv hζ hζaes hCζ
    -- 差值 = `∫ ζ (F)(Δ)`
    have hid : (∫ t in Set.Ioo 0 T, ζ t
          * (ospVStarDerivCurve Ω v t (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)))
        - (∫ t in Set.Ioo 0 T, ζ t
          * (ospVStarDerivCurve Ω v t (h1zMkTime Ω (u t))))
        = ∫ t in Set.Ioo 0 T, ζ t * (ospVStarDerivCurve Ω v t
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t))) := by
      rw [← integral_sub hIUε hIU]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [Pi.sub_apply]
      rw [← mul_sub, ← map_sub]
    rw [hid]
    -- 可积性：控制函数与被积函数
    have hFnorm : MemLp (fun t => ‖ospVStarDerivCurve Ω v t‖) 2 μ :=
      (h1z_memLpTime_vstarRep hv).norm
    have hΔnorm : MemLp (fun t => ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t
        - h1zMkTime Ω (u t)‖) 2 μ := hεmem.norm
    have hprod : Integrable (fun t => ‖ospVStarDerivCurve Ω v t‖
        * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖) μ :=
      memLp_one_iff_integrable.mp (MemLp.mul (p := 2) (q := 2) (r := 1) hFnorm hΔnorm)
    have hdom : Integrable (fun t => Cζ * (‖ospVStarDerivCurve Ω v t‖
        * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖)) μ :=
      hprod.const_mul Cζ
    have hpt : ∀ t : ℝ, ‖ζ t * (ospVStarDerivCurve Ω v t
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)))‖
        ≤ Cζ * (‖ospVStarDerivCurve Ω v t‖
          * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖) := by
      intro t
      have h2 : ‖(ospVStarDerivCurve Ω v t)
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t))‖
          ≤ ‖ospVStarDerivCurve Ω v t‖
            * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      calc ‖ζ t * (ospVStarDerivCurve Ω v t
            (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)))‖
          = ‖ζ t‖ * ‖(ospVStarDerivCurve Ω v t)
              (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t))‖ :=
            norm_mul _ _
        _ ≤ Cζ * (‖ospVStarDerivCurve Ω v t‖
            * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖) :=
            mul_le_mul (by simpa [Real.norm_eq_abs] using hζ t) h2 (norm_nonneg _) hCζ
    have hLHSint : Integrable (fun t => ‖ζ t * (ospVStarDerivCurve Ω v t
        (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)))‖) μ := by
      refine hdom.mono' ?_ (Eventually.of_forall fun t => ?_)
      · exact ((hζaes.mono_measure Measure.restrict_le_self).mul
          (h1z_aestronglyMeasurable_vstar_apply (T := T) hεmem.aestronglyMeasurable hv)).norm
      · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hpt t
    -- Hölder（实值版）
    have hHolder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
      (p := 2) (q := 2)
      (f := fun t => ‖ospVStarDerivCurve Ω v t‖)
      (g := fun t => ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖)
      (⟨by norm_num, by norm_num, by norm_num⟩ : Real.HolderConjugate 2 2)
      (Eventually.of_forall fun t => norm_nonneg (ospVStarDerivCurve Ω v t))
      (Eventually.of_forall fun t => norm_nonneg
        (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)))
      (by simpa using hFnorm) (by simpa using hΔnorm)
    have e1 : (∫ a, ‖ospVStarDerivCurve Ω v a‖ ^ (2 : ℝ) ∂μ) = BF := by
      rw [hBF]
      exact integral_congr_ae (Eventually.of_forall fun t => Real.rpow_two _)
    have e2 : (∫ a, ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u a
        - h1zMkTime Ω (u a)‖ ^ (2 : ℝ) ∂μ)
        = ∫ a, ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u a - h1zMkTime Ω (u a)‖ ^ 2 ∂μ :=
      integral_congr_ae (Eventually.of_forall fun t => Real.rpow_two _)
    rw [e1, e2] at hHolder
    have e3 : BF ^ (1 / 2 : ℝ) = Real.sqrt BF := (Real.sqrt_eq_rpow _).symm
    have e4 : (∫ a, ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u a
        - h1zMkTime Ω (u a)‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ)
        = Real.sqrt (∫ a, ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u a
          - h1zMkTime Ω (u a)‖ ^ 2 ∂μ) := (Real.sqrt_eq_rpow _).symm
    rw [e3, e4] at hHolder
    calc ‖∫ t in Set.Ioo 0 T, ζ t * (ospVStarDerivCurve Ω v t
            (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)))‖
        ≤ ∫ t in Set.Ioo 0 T, ‖ζ t * (ospVStarDerivCurve Ω v t
            (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioo 0 T, Cζ * (‖ospVStarDerivCurve Ω v t‖
            * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖) :=
          integral_mono_ae hLHSint hdom (Eventually.of_forall hpt)
      _ = Cζ * ∫ t in Set.Ioo 0 T, ‖ospVStarDerivCurve Ω v t‖
            * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ :=
          integral_const_mul Cζ _
      _ ≤ Cζ * (Real.sqrt BF * Real.sqrt (∫ t in Set.Ioo 0 T,
            ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hHolder hCζ
      _ = (Cζ * Real.sqrt BF) * Real.sqrt (∫ t in Set.Ioo 0 T,
            ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2) := by
          ring
  -- 从 `‖差‖ → 0` 得 `差 → 0`，再加常数
  have hdiff : Tendsto (fun ε : ℝ => (∫ t in Set.Ioo 0 T,
        ζ t * (ospVStarDerivCurve Ω v t
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t))) - (∫ t in Set.Ioo 0 T,
        ζ t * (ospVStarDerivCurve Ω v t (h1zMkTime Ω (u t)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hmain
  have hfin := hdiff.add (tendsto_const_nhds (x := ∫ t in Set.Ioo 0 T,
    ζ t * (ospVStarDerivCurve Ω v t (h1zMkTime Ω (u t)))))
  simpa using hfin

/-! ## 十五、第一项的前置：`∫ ‖ρ_ε*F - F‖² → 0` -/

/-- **`∫ ‖ρ_ε*F - F‖² → 0`**（`V*` 值版，第一项的 `A_ε`）。

与 `h1z_tendsto_integral_norm_sq_mollify_sub`（`V` 值版）同构，但 `V*` 侧没有
`∫⁻` 形式的 restrict 源引理，故走「**先夹逼、后换名**」：
1. `osp_tendsto_lintegral_eNorm_sq_mollify`（全 `ℝ` 上）给
   `∫⁻_ˢ₀ ‖ρ_ε*F₀ - F₀‖ₑ² → 0`；
2. `setLIntegral_le_lintegral` 得 `∫⁻_{ʈₒₒ 0 T} ≤ ∫⁻_ˢ₀`，夹逼到 `Ioo 0 T`；
3. `lintegral_congr_ae` + `ae_restrict_mem` + `h1zVStarZeroExtend_of_mem` 把 `F₀` 换成 `F`
   （二者在 `(0,T)` 上逐点相等）；
4. `integral_eq_lintegral_of_nonneg_ae` + `osp_eNorm_pow_two` 把 `∫` 写成 `(∫⁻).toReal`，
   `toReal` 夹逼（严格不等式用 `b/2`）。 -/
theorem h1z_tendsto_integral_norm_sq_vstar_mollify_sub
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hv : MemL2Hneg1Time Ω T v) :
    Tendsto (fun ε : ℝ => ∫ t in Set.Ioo 0 T,
        ‖h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  have hUmem : MemLp (h1zVStarZeroExtend Ω T v) 2 volume :=
    osp_memLp_ospTimeZeroExtend_iff.mpr (h1z_memLpTime_vstarRep hv)
  -- 第一步：`∫⁻` 形式（先夹逼、后换名）
  have hlim : Tendsto (fun ε : ℝ => ∫⁻ t in Set.Ioo 0 T,
      ‖h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t‖ₑ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ => ∫⁻ t,
        ‖ospTimeMollify (ospKernel r) (h1zVStarZeroExtend Ω T v) t
          - h1zVStarZeroExtend Ω T v t‖ₑ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      osp_tendsto_lintegral_eNorm_sq_mollify (X := H1ZeroSpace Ω →L[ℝ] ℝ)
      (U := h1zVStarZeroExtend Ω T v) (ρ := ospKernel)
      (M := fun r => (∫ x, (ospBump r) x ∂volume)⁻¹)
      (fun r _ h => ospKernel_nonneg r h) (fun r _ h => ospKernel_le h)
      (fun r _ => ospBump_integral_nonneg r)
      (fun r hr h hh => ospKernel_eq_zero_of_rOut_lt hr hh)
      (fun r _ => ospKernel_continuous r) (fun r _ => ospKernel_integral r) hUmem
    have h1 : Tendsto (fun ε : ℝ => ∫⁻ t in Set.Ioo 0 T,
        ‖h1zVStarMollify Ω T v ε t - h1zVStarZeroExtend Ω T v t‖ₑ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun ε => zero_le) (fun ε => setLIntegral_le_lintegral _ _)
    refine h1.congr' (Eventually.of_forall fun ε => ?_)
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [h1zVStarZeroExtend_of_mem ht]
    rfl
  -- 第二步：`∫` 写成 `(∫⁻).toReal`
  have hcongr : (fun ε : ℝ => ∫ t in Set.Ioo 0 T,
        ‖h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t‖ ^ 2)
      =ᶠ[𝓝[>] (0 : ℝ)] (fun ε : ℝ => (∫⁻ t in Set.Ioo 0 T,
        ‖h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t‖ₑ ^ 2).toReal) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hAE : AEStronglyMeasurable (fun t : ℝ =>
        ‖h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t‖ ^ 2)
        (volume.restrict (Set.Ioo 0 T)) :=
      (((osp_aestronglyMeasurable_ospTimeMollify (X := H1ZeroSpace Ω →L[ℝ] ℝ)
          (ρ := ospKernel ε) (U := h1zVStarZeroExtend Ω T v)
          (r := ε) (M := (∫ x, (ospBump ε) x ∂volume)⁻¹)
          hε.le (fun h => ospKernel_nonneg ε h) (fun h => ospKernel_le h)
          (ospBump_integral_nonneg ε) (fun h hh => ospKernel_eq_zero_of_rOut_lt hε hh)
          (ospKernel_continuous ε) hUmem).mono_measure Measure.restrict_le_self).sub
        (h1z_aestronglyMeasurable_vstarRep hv)).norm.pow 2
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t => by positivity) hAE]
    refine congrArg ENNReal.toReal (lintegral_congr fun t => ?_)
    exact (osp_eNorm_pow_two (x := h1zVStarMollify Ω T v ε t
      - ospVStarDerivCurve Ω v t)).symm
  refine Tendsto.congr' hcongr.symm ?_
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards with ε
    exact lt_of_lt_of_le ha ENNReal.toReal_nonneg
  · have h1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        (∫⁻ t in Set.Ioo 0 T,
          ‖h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t‖ₑ ^ 2)
        ≤ ENNReal.ofReal (b / 2) :=
      ENNReal.tendsto_nhds_zero.mp hlim (ENNReal.ofReal (b / 2))
        (ENNReal.ofReal_pos.mpr (by linarith))
    filter_upwards [h1] with ε hε
    calc (∫⁻ t in Set.Ioo 0 T,
          ‖h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t‖ₑ ^ 2).toReal
        ≤ (ENNReal.ofReal (b / 2)).toReal := ENNReal.toReal_mono (by simp) hε
      _ = b / 2 := ENNReal.toReal_ofReal (by linarith)
      _ < b := by linarith


/-! ## 十六、Block 1-B-3 第一项：`∫ ζ (ρ_ε*F - F)(U_ε) → 0` -/

/-- **第一项的收敛**：`∫ ζ ((ρ_ε*F)(U_ε) - F(U_ε)) → 0`（`ε ↓ 0`）。

与 `h1z_tendsto_integral_zeta_vstar_mollify_sub`（第二项）同构，只是把 `F` 换成
`Δ_ε = ρ_ε*F - F`、把 `U` 换成 `U_ε`：

* `A_ε = ∫ ‖Δ_ε‖² → 0` 由 `h1z_tendsto_integral_norm_sq_vstar_mollify_sub`；
* `‖U_ε‖` 的 `L²` 半范数最终被 `c = Cb.toReal` 控制（`h1z_eventually_eLpNorm_mollify_le`）；
* Hölder（实值，`p = q = 2`）给 `∫‖Δ_ε‖‖U_ε‖ ≤ √A_ε·√B_ε`；
* 故 `|∫| ≤ (C_ζ c)·√A_ε → 0`。

`MemLp Δ_ε` 由 `h1z_vstar_tendsto_eLpNorm_mollify_bump` 的收敛读出（最终 `≤ 1`），
再用 `F₀ = F` 于 `(0,T)` 上 a.e. 换名。 -/
theorem h1z_tendsto_integral_zeta_vstar_mollify_sub_mollify
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    {ζ : ℝ → ℝ} {Cζ : ℝ} (hζ : ∀ t : ℝ, |ζ t| ≤ Cζ)
    (hζaes : AEStronglyMeasurable ζ volume) (hCζ : 0 ≤ Cζ) :
    Tendsto (fun ε : ℝ => ∫ t in Set.Ioo 0 T,
        ζ t * ((h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t)
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  set μ : Measure ℝ := volume.restrict (Set.Ioo 0 T) with hμ
  -- ### `A_ε = ∫ ‖ρ_ε*F - F‖² → 0`
  have hA : Tendsto (fun ε : ℝ => ∫ t,
      ‖h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t‖ ^ 2 ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [hμ] using h1z_tendsto_integral_norm_sq_vstar_mollify_sub (Ω := Ω) (T := T) hv
  -- ### `√A_ε → 0`
  have hsqrtA : Tendsto (fun ε : ℝ => Real.sqrt (∫ t,
      ‖h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t‖ ^ 2 ∂μ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards with ε
      exact lt_of_lt_of_le ha (Real.sqrt_nonneg _)
    · have h1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (∫ t,
          ‖h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t‖ ^ 2 ∂μ)
          < (b / 2) ^ 2 :=
        (tendsto_order.1 hA).2 ((b / 2) ^ 2) (by positivity)
      filter_upwards [h1] with ε hε
      have h2 : Real.sqrt ((b / 2) ^ 2) = b / 2 := Real.sqrt_sq (by linarith)
      have h3 : Real.sqrt (∫ t,
          ‖h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t‖ ^ 2 ∂μ)
          ≤ Real.sqrt ((b / 2) ^ 2) := Real.sqrt_le_sqrt (le_of_lt hε)
      linarith
  -- ### `MemLp Δ_ε` 最终成立
  have heLp : Tendsto (fun ε : ℝ => eLpNorm (fun t =>
      h1zVStarMollify Ω T v ε t - h1zVStarZeroExtend Ω T v t) 2 μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [hμ] using h1z_vstar_tendsto_eLpNorm_mollify_bump (Ω := Ω) (T := T) hv
  have hΔmem : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), MemLp (fun t =>
      h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t) 2 μ := by
    have h1 := ENNReal.tendsto_nhds_zero.mp heLp 1 one_pos
    filter_upwards [h1] with ε hε
    have h2 : MemLp (fun t => h1zVStarMollify Ω T v ε t
        - h1zVStarZeroExtend Ω T v t) 2 μ :=
      memLp_iff.mpr (lt_of_le_of_lt hε ENNReal.one_lt_top)
    refine h2.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [h1zVStarZeroExtend_of_mem ht, ospVStarDerivCurve_apply]
  -- ### `U_ε` 的 `L²` 界
  obtain ⟨Cb, hCbfin, hCbbd⟩ := h1z_eventually_eLpNorm_mollify_le (n := n) (Ω := Ω) hu
  have hCbbd' : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      eLpNorm (fun t => h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t) 2 μ ≤ Cb := by
    rw [hμ]; exact hCbbd
  set c : ℝ := Cb.toReal with hcdef
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  -- ### 支配函数
  have hg : Tendsto (fun ε : ℝ => (Cζ * c) * Real.sqrt (∫ t,
      ‖h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t‖ ^ 2 ∂μ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hsqrtA.const_mul (Cζ * c)
  -- ### 主夹逼
  have hmain : Tendsto (fun ε : ℝ => ‖∫ t in Set.Ioo 0 T,
        ζ t * ((h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t)
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t))‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun ε => norm_nonneg _) ?_ hg
    filter_upwards [hCbbd', hΔmem, self_mem_nhdsWithin] with ε hεbd hΔmemε hεpos
    -- `U_ε` 的 `MemLp` 与强可测性
    have hUε : MemLp (fun t => h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t) 2 μ :=
      memLp_iff.mpr (lt_of_le_of_lt hεbd hCbfin)
    have hUεaes : AEStronglyMeasurable
        (fun t => h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t) μ :=
      (h1zMollifyTime_continuous (n := n) (Ω := Ω) hu hεpos).aestronglyMeasurable
    -- `F_ε` 的强可测性（由磨光的强可测性定理，**不**经 `Continuous.aestronglyMeasurable`：
    -- 后者要求 `PseudoMetrizableSpace V*`，而 `V*` 上该实例不可合成）
    have hU₀mem : MemLp (h1zVStarZeroExtend Ω T v) 2 volume :=
      osp_memLp_ospTimeZeroExtend_iff.mpr (h1z_memLpTime_vstarRep hv)
    have hFεaes : AEStronglyMeasurable (fun t => h1zVStarMollify Ω T v ε t) μ :=
      (osp_aestronglyMeasurable_ospTimeMollify (X := H1ZeroSpace Ω →L[ℝ] ℝ)
        (ρ := ospKernel ε) (U := h1zVStarZeroExtend Ω T v)
        (r := ε) (M := (∫ x, (ospBump ε) x ∂volume)⁻¹)
        hεpos.le (fun h => ospKernel_nonneg ε h) (fun h => ospKernel_le h)
        (ospBump_integral_nonneg ε) (fun h hh => ospKernel_eq_zero_of_rOut_lt hεpos hh)
        (ospKernel_continuous ε) hU₀mem).mono_measure Measure.restrict_le_self
    have hΔaes : AEStronglyMeasurable (fun t => h1zVStarMollify Ω T v ε t
        - ospVStarDerivCurve Ω v t) μ :=
      hFεaes.sub (h1z_aestronglyMeasurable_vstarRep hv)
    -- 可积性
    have hΔnorm : MemLp (fun t => ‖h1zVStarMollify Ω T v ε t
        - ospVStarDerivCurve Ω v t‖) 2 μ := by
      refine memLp_iff.mpr ?_
      rw [eLpNorm_norm (f := fun t => h1zVStarMollify Ω T v ε t
        - ospVStarDerivCurve Ω v t) hΔaes]
      exact hΔmemε
    have hUnorm : MemLp (fun t =>
        ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖) 2 μ := hUε.norm
    have hprod : Integrable (fun t => ‖h1zVStarMollify Ω T v ε t
        - ospVStarDerivCurve Ω v t‖
        * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖) μ :=
      memLp_one_iff_integrable.mp (MemLp.mul (p := 2) (q := 2) (r := 1) hΔnorm hUnorm)
    have hdom : Integrable (fun t => Cζ * (‖h1zVStarMollify Ω T v ε t
        - ospVStarDerivCurve Ω v t‖
        * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖)) μ :=
      hprod.const_mul Cζ
    -- 逐点界
    have hpt : ∀ t : ℝ, ‖ζ t * ((h1zVStarMollify Ω T v ε t
          - ospVStarDerivCurve Ω v t)
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t))‖
        ≤ Cζ * (‖h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t‖
          * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖) := by
      intro t
      have h2 : ‖(h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t)
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)‖
          ≤ ‖h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t‖
            * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖ :=
        ContinuousLinearMap.le_opNorm _ _
      calc ‖ζ t * ((h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t)
            (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t))‖
          = ‖ζ t‖ * ‖(h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t)
              (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)‖ := norm_mul _ _
        _ ≤ Cζ * (‖h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t‖
            * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖) :=
            mul_le_mul (by simpa [Real.norm_eq_abs] using hζ t) h2 (norm_nonneg _) hCζ
    -- 左端可积
    have hLHSint : Integrable (fun t => ‖ζ t * ((h1zVStarMollify Ω T v ε t
        - ospVStarDerivCurve Ω v t)
        (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t))‖) μ := by
      refine hdom.mono' ?_ (Eventually.of_forall fun t => ?_)
      · exact ((hζaes.mono_measure Measure.restrict_le_self).mul
          ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
            (hΔaes.prodMk hUεaes))).norm
      · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hpt t
    -- Hölder
    have hHolder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
      (p := 2) (q := 2)
      (⟨by norm_num, by norm_num, by norm_num⟩ : Real.HolderConjugate 2 2)
      (f := fun t => ‖h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t‖)
      (g := fun t => ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖)
      (Eventually.of_forall fun t => norm_nonneg
        (h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t))
      (Eventually.of_forall fun t => norm_nonneg
        (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t))
      (by simpa using hΔnorm) (by simpa using hUnorm)
    have e1 : (∫ a, ‖h1zVStarMollify Ω T v ε a - ospVStarDerivCurve Ω v a‖ ^ (2 : ℝ) ∂μ)
        = ∫ a, ‖h1zVStarMollify Ω T v ε a - ospVStarDerivCurve Ω v a‖ ^ 2 ∂μ :=
      integral_congr_ae (Eventually.of_forall fun t => Real.rpow_two _)
    have e2 : (∫ a, ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u a‖ ^ (2 : ℝ) ∂μ)
        = ∫ a, ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u a‖ ^ 2 ∂μ :=
      integral_congr_ae (Eventually.of_forall fun t => Real.rpow_two _)
    rw [e1, e2] at hHolder
    have e3 : (∫ a, ‖h1zVStarMollify Ω T v ε a - ospVStarDerivCurve Ω v a‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ)
        = Real.sqrt (∫ a, ‖h1zVStarMollify Ω T v ε a
            - ospVStarDerivCurve Ω v a‖ ^ 2 ∂μ) := (Real.sqrt_eq_rpow _).symm
    have e4 : (∫ a, ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u a‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ)
        = Real.sqrt (∫ a, ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u a‖ ^ 2 ∂μ) :=
      (Real.sqrt_eq_rpow _).symm
    rw [e3, e4] at hHolder
    -- `√(∫‖U_ε‖²) ≤ c`
    have hB : (∫ t, ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖ ^ 2 ∂μ)
        ≤ c ^ 2 := by
      rw [h1z_integral_norm_sq_eq_eLpNorm_toReal hUεaes]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg
        (ENNReal.toReal_mono (ne_of_lt hCbfin) hεbd) 2
    have hBc : Real.sqrt (∫ t,
        ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖ ^ 2 ∂μ) ≤ c := by
      rw [← Real.sqrt_sq hc0]
      exact Real.sqrt_le_sqrt hB
    -- 收口
    calc ‖∫ t in Set.Ioo 0 T, ζ t * ((h1zVStarMollify Ω T v ε t
          - ospVStarDerivCurve Ω v t)
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t))‖
        ≤ ∫ t in Set.Ioo 0 T, ‖ζ t * ((h1zVStarMollify Ω T v ε t
            - ospVStarDerivCurve Ω v t)
            (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioo 0 T, Cζ * (‖h1zVStarMollify Ω T v ε t
            - ospVStarDerivCurve Ω v t‖
            * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖) :=
          integral_mono_ae hLHSint hdom (Eventually.of_forall hpt)
      _ = Cζ * ∫ t in Set.Ioo 0 T, ‖h1zVStarMollify Ω T v ε t
            - ospVStarDerivCurve Ω v t‖
            * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖ :=
          integral_const_mul Cζ _
      _ ≤ Cζ * (Real.sqrt (∫ t, ‖h1zVStarMollify Ω T v ε t
              - ospVStarDerivCurve Ω v t‖ ^ 2 ∂μ)
            * Real.sqrt (∫ t,
              ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖ ^ 2 ∂μ)) :=
          mul_le_mul_of_nonneg_left hHolder hCζ
      _ ≤ Cζ * (Real.sqrt (∫ t, ‖h1zVStarMollify Ω T v ε t
              - ospVStarDerivCurve Ω v t‖ ^ 2 ∂μ) * c) := by
          refine mul_le_mul_of_nonneg_left ?_ hCζ
          exact mul_le_mul_of_nonneg_left hBc (Real.sqrt_nonneg _)
      _ = (Cζ * c) * Real.sqrt (∫ t, ‖h1zVStarMollify Ω T v ε t
              - ospVStarDerivCurve Ω v t‖ ^ 2 ∂μ) := by ring
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hmain


/-! ## 十七、Block 1-B-3 第三项：边界项 `∫ ζ (ρ_ε • Vt 0 - ρ_ε(·-T) • Vt T)(U_ε) → 0` -/

/-- **平移核的 `L²` 估计**（`h1z_integral_sq_abs_zeta_mul_kernel_le` 的平移版）：

若 `|ζ t| ≤ L|t - c|`，则对**任意**集合 `s`，
`∫_{t∈s} (|ζ t|·|ρ_ε(t-c)|)² ≤ L²ε`。

证明与 `c = 0` 的情形逐字相同（点态估计只用 `|t-c| ≤ ε`），
只需把 `∫|ρ_ε| ≤ 1` 换成平移不变性 `integral_sub_right_eq_self`。 -/
theorem h1z_integral_sq_abs_zeta_mul_kernel_shift_le {ε L c : ℝ} (hε : 0 < ε)
    {ζ : ℝ → ℝ} (hζ : ∀ t : ℝ, |ζ t| ≤ L * |t - c|)
    (hζaes : AEStronglyMeasurable ζ volume) (hL : 0 ≤ L) (s : Set ℝ) :
    ∫ t in s, (|ζ t| * |ospKernel ε (t - c)|) ^ 2 ≤ L ^ 2 * ε := by
  classical
  have hKint : Integrable (fun t : ℝ => |ospKernel ε t|) volume :=
    (ospKernel_continuous ε).abs.integrable_of_hasCompactSupport
      (ospKernel_hasCompactSupport hε).abs
  have hcoef : (L * ε) ^ 2 * (1 / ε) = L ^ 2 * ε := by
    field_simp
  have hpt : ∀ t : ℝ, (|ζ t| * |ospKernel ε (t - c)|) ^ 2
      ≤ L ^ 2 * ε * |ospKernel ε (t - c)| := by
    intro t
    by_cases hz : ospKernel ε (t - c) = 0
    · rw [hz]; simp
    · have hsupp : |t - c| ≤ ε := by
        by_contra hc
        rw [not_le] at hc
        exact hz (ospKernel_eq_zero_of_rOut_lt hε hc)
      have h1 : |ζ t| ≤ L * ε := le_trans (hζ t) (mul_le_mul_of_nonneg_left hsupp hL)
      have h2 : |ospKernel ε (t - c)| ^ 2 ≤ (1 / ε) * |ospKernel ε (t - c)| := by
        have h3 := osp_abs_ospKernel_le_inv (ε := ε) (t := t - c) hε
        nlinarith [abs_nonneg (ospKernel ε (t - c)), h3, hε]
      have h5 : |ζ t| ^ 2 ≤ (L * ε) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc (|ζ t| * |ospKernel ε (t - c)|) ^ 2
          = |ζ t| ^ 2 * |ospKernel ε (t - c)| ^ 2 := by ring
        _ ≤ (L * ε) ^ 2 * |ospKernel ε (t - c)| ^ 2 :=
            mul_le_mul_of_nonneg_right h5 (by positivity)
        _ ≤ (L * ε) ^ 2 * ((1 / ε) * |ospKernel ε (t - c)|) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((L * ε) ^ 2 * (1 / ε)) * |ospKernel ε (t - c)| := by ring
        _ = L ^ 2 * ε * |ospKernel ε (t - c)| := by rw [hcoef]
  have hKshift : Integrable (fun t : ℝ => |ospKernel ε (t - c)|) volume :=
    Integrable.comp_sub_right hKint c
  have hdom : Integrable (fun t : ℝ => L ^ 2 * ε * |ospKernel ε (t - c)|)
      (volume.restrict s) :=
    Integrable.mono_measure (hKshift.const_mul (L ^ 2 * ε)) Measure.restrict_le_self
  have hLint : Integrable (fun t : ℝ => (|ζ t| * |ospKernel ε (t - c)|) ^ 2)
      (volume.restrict s) := by
    refine Integrable.mono' hdom ?_ (Eventually.of_forall fun t => ?_)
    · exact ((hζaes.norm.mul hKshift.aestronglyMeasurable).pow 2).mono_measure
        Measure.restrict_le_self
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpt t
  have hmono : (∫ t in s, (|ζ t| * |ospKernel ε (t - c)|) ^ 2)
      ≤ ∫ t in s, L ^ 2 * ε * |ospKernel ε (t - c)| :=
    integral_mono_ae hLint hdom (Eventually.of_forall hpt)
  have hle1 : (∫ t in s, |ospKernel ε (t - c)|) ≤ 1 := by
    have h1 : (∫ t in s, |ospKernel ε (t - c)|) ≤ ∫ t, |ospKernel ε (t - c)| :=
      setIntegral_le_integral hKshift (Eventually.of_forall fun t => abs_nonneg _)
    rwa [integral_sub_right_eq_self (μ := volume) (fun y : ℝ => |ospKernel ε y|) c,
      osp_integral_abs_ospKernel] at h1
  calc (∫ t in s, (|ζ t| * |ospKernel ε (t - c)|) ^ 2)
      ≤ ∫ t in s, L ^ 2 * ε * |ospKernel ε (t - c)| := hmono
    _ = L ^ 2 * ε * ∫ t in s, |ospKernel ε (t - c)| := integral_const_mul (L ^ 2 * ε) _
    _ ≤ L ^ 2 * ε * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
    _ = L ^ 2 * ε := mul_one _

/-- **边界项的收敛**：`∫ ζ(t)·⟨ρ_ε(t) • Vt 0 - ρ_ε(t-T) • Vt T, U_ε(t)⟩ dt → 0`。

这是 `h1z_gelfand_mollifyTime_deriv_eq_full` 里两个**迹项**配对后的贡献：
由 `|ζ(t)| ≤ L|t|`、`|ζ(t)| ≤ L|t-T|` 与 `|ρ_ε| ≤ 1/ε` 得两个核函数
`|ζ·ρ_ε(·)|`、`|ζ·ρ_ε(·-T)|` 的 `L²` 半范数都是 `O(√ε)`；再用 Hölder 与
`‖U_ε‖_{L²} ≤ c`（`h1z_eventually_eLpNorm_mollify_le`）得 `O(√ε) → 0`。

**`L` 不吸进根号**：结论里的常数是 `(‖Vt 0‖ + ‖Vt T‖)·c`，
随 `ε` 变的只有 `√(L²ε) = L√ε`。 -/
theorem h1z_tendsto_integral_zeta_boundary_mollify
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u)
    {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    {ζ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hζ0 : ∀ t : ℝ, |ζ t| ≤ L * |t|)
    (hζT : ∀ t : ℝ, |ζ t| ≤ L * |t - T|)
    (hζaes : AEStronglyMeasurable ζ volume) :
    Tendsto (fun ε : ℝ => ∫ t in Set.Ioo 0 T,
        ζ t * ((ospKernel ε t • Vt 0 - ospKernel ε (t - T) • Vt T)
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  set μ : Measure ℝ := volume.restrict (Set.Ioo 0 T) with hμ
  haveI : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  -- `U_ε` 的 `L²` 界
  obtain ⟨Cb, hCbfin, hCbbd⟩ := h1z_eventually_eLpNorm_mollify_le (n := n) (Ω := Ω) hu
  have hCbbd' : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      eLpNorm (fun t => h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t) 2 μ ≤ Cb := by
    rw [hμ]; exact hCbbd
  set c : ℝ := Cb.toReal with hcdef
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  -- `√(L²ε) → 0`
  have hsqrtL : Tendsto (fun ε : ℝ => Real.sqrt (L ^ 2 * ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hε0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun ε : ℝ => L ^ 2 * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hε0.const_mul (L ^ 2)
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards with ε
      exact lt_of_lt_of_le ha (Real.sqrt_nonneg _)
    · have h1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), L ^ 2 * ε < (b / 2) ^ 2 :=
        (tendsto_order.1 hmul).2 ((b / 2) ^ 2) (by positivity)
      filter_upwards [h1] with ε hε
      have h2 : Real.sqrt ((b / 2) ^ 2) = b / 2 := Real.sqrt_sq (by linarith)
      have h3 : Real.sqrt (L ^ 2 * ε) ≤ Real.sqrt ((b / 2) ^ 2) := Real.sqrt_le_sqrt (le_of_lt hε)
      linarith
  have hg : Tendsto (fun ε : ℝ => ((‖Vt 0‖ + ‖Vt T‖) * c) * Real.sqrt (L ^ 2 * ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hsqrtL.const_mul ((‖Vt 0‖ + ‖Vt T‖) * c)
  -- 主夹逼
  have hmain : Tendsto (fun ε : ℝ => ‖∫ t in Set.Ioo 0 T,
        ζ t * ((ospKernel ε t • Vt 0 - ospKernel ε (t - T) • Vt T)
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t))‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun ε => norm_nonneg _) ?_ hg
    filter_upwards [hCbbd', self_mem_nhdsWithin] with ε hεbd hεpos
    set U : ℝ → H1ZeroSpace Ω :=
      fun t => h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t with hUdef
    have hζμ : AEStronglyMeasurable ζ μ := by
      rw [hμ]
      exact hζaes.mono_measure Measure.restrict_le_self
    have hUε : MemLp U 2 μ := memLp_iff.mpr (lt_of_le_of_lt hεbd hCbfin)
    have hUεaes : AEStronglyMeasurable U μ :=
      (h1zMollifyTime_continuous (n := n) (Ω := Ω) hu hεpos).aestronglyMeasurable
    have hUnorm : MemLp (fun t => ‖U t‖) 2 μ := hUε.norm
    -- `∫‖U_ε‖² ≤ c²`，进而 `√(∫‖U_ε‖²) ≤ c`
    have hB : (∫ t, ‖U t‖ ^ 2 ∂μ) ≤ c ^ 2 := by
      rw [h1z_integral_norm_sq_eq_eLpNorm_toReal hUεaes]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg
        (ENNReal.toReal_mono (ne_of_lt hCbfin) hεbd) 2
    have hBc : Real.sqrt (∫ t, ‖U t‖ ^ 2 ∂μ) ≤ c := by
      rw [← Real.sqrt_sq hc0]
      exact Real.sqrt_le_sqrt hB
    -- 两个核函数的 `L²` 界
    have hK1sq : (∫ t in Set.Ioo 0 T, (|ζ t| * |ospKernel ε t|) ^ 2) ≤ L ^ 2 * ε :=
      h1z_integral_sq_abs_zeta_mul_kernel_le (T := T) (ε := ε) (L := L) hεpos hζ0 hζaes hL
    have hK2sq : (∫ t in Set.Ioo 0 T, (|ζ t| * |ospKernel ε (t - T)|) ^ 2) ≤ L ^ 2 * ε :=
      h1z_integral_sq_abs_zeta_mul_kernel_shift_le (ε := ε) (L := L) (c := T) hεpos hζT hζaes hL
        (Set.Ioo 0 T)
    -- 两个核函数的 `MemLp`（有界 `L` + 有限测度）
    have hK1 : MemLp (fun t : ℝ => |ζ t| * |ospKernel ε t|) 2 μ := by
      have hker : AEStronglyMeasurable (fun t : ℝ => |ospKernel ε t|) μ :=
        (ospKernel_continuous ε).abs.aestronglyMeasurable
      have hzeta : AEStronglyMeasurable (fun t : ℝ => |ζ t|) μ := hζμ.norm
      refine MemLp.of_bound (hzeta.mul hker) L ?_
      · filter_upwards with t
        have hb : |ζ t| * |ospKernel ε t| ≤ L := by
          by_cases hz : ospKernel ε t = 0
          · rw [hz, abs_zero, mul_zero]; exact hL
          · have hsupp : |t| ≤ ε := by
              by_contra hc
              rw [not_le] at hc
              exact hz (ospKernel_eq_zero_of_rOut_lt hεpos hc)
            have h2 : |ospKernel ε t| ≤ 1 / ε := osp_abs_ospKernel_le_inv hεpos
            calc |ζ t| * |ospKernel ε t| ≤ (L * ε) * (1 / ε) :=
                  mul_le_mul (le_trans (hζ0 t) (mul_le_mul_of_nonneg_left hsupp hL)) h2
                    (abs_nonneg _) (mul_nonneg hL hεpos.le)
              _ = L := by
                rw [mul_one_div, div_eq_iff (ne_of_gt hεpos)]
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hb
    have hK2 : MemLp (fun t : ℝ => |ζ t| * |ospKernel ε (t - T)|) 2 μ := by
      have hker : AEStronglyMeasurable (fun t : ℝ => |ospKernel ε (t - T)|) μ :=
        ((ospKernel_continuous ε).comp (continuous_id.sub continuous_const)).abs.aestronglyMeasurable
      have hzeta : AEStronglyMeasurable (fun t : ℝ => |ζ t|) μ := hζμ.norm
      refine MemLp.of_bound (hzeta.mul hker) L ?_
      · filter_upwards with t
        have hb : |ζ t| * |ospKernel ε (t - T)| ≤ L := by
          by_cases hz : ospKernel ε (t - T) = 0
          · rw [hz, abs_zero, mul_zero]; exact hL
          · have hsupp : |t - T| ≤ ε := by
              by_contra hc
              rw [not_le] at hc
              exact hz (ospKernel_eq_zero_of_rOut_lt hεpos hc)
            have h2 : |ospKernel ε (t - T)| ≤ 1 / ε := osp_abs_ospKernel_le_inv hεpos
            calc |ζ t| * |ospKernel ε (t - T)| ≤ (L * ε) * (1 / ε) :=
                  mul_le_mul (le_trans (hζT t) (mul_le_mul_of_nonneg_left hsupp hL)) h2
                    (abs_nonneg _) (mul_nonneg hL hεpos.le)
              _ = L := by
                rw [mul_one_div, div_eq_iff (ne_of_gt hεpos)]
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hb
    -- 交叉项可积
    have hI1 : Integrable (fun t : ℝ => (|ζ t| * |ospKernel ε t|) * ‖U t‖) μ :=
      memLp_one_iff_integrable.mp (MemLp.mul (p := 2) (q := 2) (r := 1) hK1 hUnorm)
    have hI2 : Integrable (fun t : ℝ => (|ζ t| * |ospKernel ε (t - T)|) * ‖U t‖) μ :=
      memLp_one_iff_integrable.mp (MemLp.mul (p := 2) (q := 2) (r := 1) hK2 hUnorm)
    -- 两个 Hölder
    have hterm1 : (∫ t in Set.Ioo 0 T, (|ζ t| * |ospKernel ε t|) * ‖U t‖)
        ≤ Real.sqrt (L ^ 2 * ε) * c := by
      have hHolder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
        (p := 2) (q := 2)
        (⟨by norm_num, by norm_num, by norm_num⟩ : Real.HolderConjugate 2 2)
        (f := fun t => |ζ t| * |ospKernel ε t|) (g := fun t => ‖U t‖)
        (Eventually.of_forall fun t => by positivity)
        (Eventually.of_forall fun t => norm_nonneg (U t))
        (by simpa using hK1) (by simpa using hUnorm)
      have e1 : (∫ a, (|ζ a| * |ospKernel ε a|) ^ (2 : ℝ) ∂μ)
          = ∫ a, (|ζ a| * |ospKernel ε a|) ^ 2 ∂μ :=
        integral_congr_ae (Eventually.of_forall fun t => Real.rpow_two _)
      have e2 : (∫ a, ‖U a‖ ^ (2 : ℝ) ∂μ) = ∫ a, ‖U a‖ ^ 2 ∂μ :=
        integral_congr_ae (Eventually.of_forall fun t => Real.rpow_two _)
      rw [e1, e2] at hHolder
      calc (∫ t in Set.Ioo 0 T, (|ζ t| * |ospKernel ε t|) * ‖U t‖)
          ≤ Real.sqrt (∫ a, (|ζ a| * |ospKernel ε a|) ^ 2 ∂μ)
              * Real.sqrt (∫ a, ‖U a‖ ^ 2 ∂μ) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
            exact hHolder
        _ ≤ Real.sqrt (L ^ 2 * ε) * c :=
            mul_le_mul (Real.sqrt_le_sqrt hK1sq) hBc (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hterm2 : (∫ t in Set.Ioo 0 T, (|ζ t| * |ospKernel ε (t - T)|) * ‖U t‖)
        ≤ Real.sqrt (L ^ 2 * ε) * c := by
      have hHolder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
        (p := 2) (q := 2)
        (⟨by norm_num, by norm_num, by norm_num⟩ : Real.HolderConjugate 2 2)
        (f := fun t => |ζ t| * |ospKernel ε (t - T)|) (g := fun t => ‖U t‖)
        (Eventually.of_forall fun t => by positivity)
        (Eventually.of_forall fun t => norm_nonneg (U t))
        (by simpa using hK2) (by simpa using hUnorm)
      have e1 : (∫ a, (|ζ a| * |ospKernel ε (a - T)|) ^ (2 : ℝ) ∂μ)
          = ∫ a, (|ζ a| * |ospKernel ε (a - T)|) ^ 2 ∂μ :=
        integral_congr_ae (Eventually.of_forall fun t => Real.rpow_two _)
      have e2 : (∫ a, ‖U a‖ ^ (2 : ℝ) ∂μ) = ∫ a, ‖U a‖ ^ 2 ∂μ :=
        integral_congr_ae (Eventually.of_forall fun t => Real.rpow_two _)
      rw [e1, e2] at hHolder
      calc (∫ t in Set.Ioo 0 T, (|ζ t| * |ospKernel ε (t - T)|) * ‖U t‖)
          ≤ Real.sqrt (∫ a, (|ζ a| * |ospKernel ε (a - T)|) ^ 2 ∂μ)
              * Real.sqrt (∫ a, ‖U a‖ ^ 2 ∂μ) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
            exact hHolder
        _ ≤ Real.sqrt (L ^ 2 * ε) * c :=
            mul_le_mul (Real.sqrt_le_sqrt hK2sq) hBc (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    -- 逐点界
    have hpt : ∀ t : ℝ, ‖ζ t * ((ospKernel ε t • Vt 0 - ospKernel ε (t - T) • Vt T) (U t))‖
        ≤ ‖Vt 0‖ * ((|ζ t| * |ospKernel ε t|) * ‖U t‖)
          + ‖Vt T‖ * ((|ζ t| * |ospKernel ε (t - T)|) * ‖U t‖) := by
      intro t
      have h1 : (ospKernel ε t • Vt 0 - ospKernel ε (t - T) • Vt T) (U t)
          = ospKernel ε t * (Vt 0) (U t) - ospKernel ε (t - T) * (Vt T) (U t) := by
        simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      have hA : ‖ζ t * (ospKernel ε t * (Vt 0) (U t))‖
          ≤ ‖Vt 0‖ * ((|ζ t| * |ospKernel ε t|) * ‖U t‖) := by
        have h2 : ‖(Vt 0) (U t)‖ ≤ ‖Vt 0‖ * ‖U t‖ := ContinuousLinearMap.le_opNorm _ _
        have h3 : ‖ζ t * (ospKernel ε t * (Vt 0) (U t))‖
            = |ζ t| * (|ospKernel ε t| * ‖(Vt 0) (U t)‖) := by
          rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        rw [h3]
        calc |ζ t| * (|ospKernel ε t| * ‖(Vt 0) (U t)‖)
            ≤ |ζ t| * (|ospKernel ε t| * (‖Vt 0‖ * ‖U t‖)) := by gcongr
          _ = ‖Vt 0‖ * ((|ζ t| * |ospKernel ε t|) * ‖U t‖) := by ring
      have hB : ‖ζ t * (ospKernel ε (t - T) * (Vt T) (U t))‖
          ≤ ‖Vt T‖ * ((|ζ t| * |ospKernel ε (t - T)|) * ‖U t‖) := by
        have h2 : ‖(Vt T) (U t)‖ ≤ ‖Vt T‖ * ‖U t‖ := ContinuousLinearMap.le_opNorm _ _
        have h3 : ‖ζ t * (ospKernel ε (t - T) * (Vt T) (U t))‖
            = |ζ t| * (|ospKernel ε (t - T)| * ‖(Vt T) (U t)‖) := by
          rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        rw [h3]
        calc |ζ t| * (|ospKernel ε (t - T)| * ‖(Vt T) (U t)‖)
            ≤ |ζ t| * (|ospKernel ε (t - T)| * (‖Vt T‖ * ‖U t‖)) := by gcongr
          _ = ‖Vt T‖ * ((|ζ t| * |ospKernel ε (t - T)|) * ‖U t‖) := by ring
      rw [h1]
      calc ‖ζ t * (ospKernel ε t * (Vt 0) (U t) - ospKernel ε (t - T) * (Vt T) (U t))‖
          = ‖ζ t * (ospKernel ε t * (Vt 0) (U t))
              - ζ t * (ospKernel ε (t - T) * (Vt T) (U t))‖ := by
            congr 1; ring
        _ ≤ ‖ζ t * (ospKernel ε t * (Vt 0) (U t))‖
              + ‖ζ t * (ospKernel ε (t - T) * (Vt T) (U t))‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add hA hB
    -- 控制函数可积
    have hSum : Integrable (fun t : ℝ => ‖Vt 0‖ * ((|ζ t| * |ospKernel ε t|) * ‖U t‖)
        + ‖Vt T‖ * ((|ζ t| * |ospKernel ε (t - T)|) * ‖U t‖)) μ :=
      (hI1.const_mul ‖Vt 0‖).add (hI2.const_mul ‖Vt T‖)
    -- 左端可积（强可测性走实值路径，避开 `V*` 上的 `Continuous.aestronglyMeasurable`）
    have hLHSint : Integrable (fun t : ℝ =>
        ‖ζ t * ((ospKernel ε t • Vt 0 - ospKernel ε (t - T) • Vt T) (U t))‖) μ := by
      refine hSum.mono' ?_ (Eventually.of_forall fun t => ?_)
      · have h1 : AEStronglyMeasurable (fun t : ℝ => (Vt 0) (U t)) μ :=
          (Vt 0).continuous.comp_aestronglyMeasurable hUεaes
        have h2 : AEStronglyMeasurable (fun t : ℝ => (Vt T) (U t)) μ :=
          (Vt T).continuous.comp_aestronglyMeasurable hUεaes
        have h3 : AEStronglyMeasurable (fun t : ℝ => ospKernel ε t) μ :=
          (ospKernel_continuous ε).aestronglyMeasurable
        have h4 : AEStronglyMeasurable (fun t : ℝ => ospKernel ε (t - T)) μ :=
          ((ospKernel_continuous ε).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
        have h5 : AEStronglyMeasurable (fun t : ℝ => ζ t * (ospKernel ε t * (Vt 0) (U t)
            - ospKernel ε (t - T) * (Vt T) (U t))) μ :=
          hζμ.mul ((h3.mul h1).sub (h4.mul h2))
        have h6 : (fun t : ℝ => ζ t * ((ospKernel ε t • Vt 0 - ospKernel ε (t - T) • Vt T) (U t)))
            = fun t : ℝ => ζ t * (ospKernel ε t * (Vt 0) (U t)
                - ospKernel ε (t - T) * (Vt T) (U t)) := by
          funext t
          simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        have h6norm : (fun t : ℝ => ‖ζ t * ((ospKernel ε t • Vt 0
              - ospKernel ε (t - T) • Vt T) (U t))‖)
            = fun t : ℝ => ‖ζ t * (ospKernel ε t * (Vt 0) (U t)
                - ospKernel ε (t - T) * (Vt T) (U t))‖ :=
          congrArg (fun φ : ℝ → ℝ => fun t : ℝ => ‖φ t‖) h6
        rw [h6norm]
        exact h5.norm
      · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hpt t
    -- 收口
    calc ‖∫ t in Set.Ioo 0 T, ζ t * ((ospKernel ε t • Vt 0 - ospKernel ε (t - T) • Vt T) (U t))‖
        ≤ ∫ t in Set.Ioo 0 T, ‖ζ t * ((ospKernel ε t • Vt 0
            - ospKernel ε (t - T) • Vt T) (U t))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioo 0 T, (‖Vt 0‖ * ((|ζ t| * |ospKernel ε t|) * ‖U t‖)
            + ‖Vt T‖ * ((|ζ t| * |ospKernel ε (t - T)|) * ‖U t‖)) :=
          integral_mono_ae hLHSint hSum (Eventually.of_forall hpt)
      _ = (‖Vt 0‖ * ∫ t in Set.Ioo 0 T, (|ζ t| * |ospKernel ε t|) * ‖U t‖)
            + (‖Vt T‖ * ∫ t in Set.Ioo 0 T, (|ζ t| * |ospKernel ε (t - T)|) * ‖U t‖) := by
          have h1 : (∫ t in Set.Ioo 0 T, (‖Vt 0‖ * ((|ζ t| * |ospKernel ε t|) * ‖U t‖)
                + ‖Vt T‖ * ((|ζ t| * |ospKernel ε (t - T)|) * ‖U t‖)))
              = (∫ t in Set.Ioo 0 T, ‖Vt 0‖ * ((|ζ t| * |ospKernel ε t|) * ‖U t‖))
                + ∫ t in Set.Ioo 0 T,
                    ‖Vt T‖ * ((|ζ t| * |ospKernel ε (t - T)|) * ‖U t‖) :=
            integral_add (hI1.const_mul ‖Vt 0‖) (hI2.const_mul ‖Vt T‖)
          rw [h1, integral_const_mul, integral_const_mul]
      _ ≤ ‖Vt 0‖ * (Real.sqrt (L ^ 2 * ε) * c) + ‖Vt T‖ * (Real.sqrt (L ^ 2 * ε) * c) :=
          add_le_add (mul_le_mul_of_nonneg_left hterm1 (norm_nonneg (Vt 0)))
            (mul_le_mul_of_nonneg_left hterm2 (norm_nonneg (Vt T)))
      _ = ((‖Vt 0‖ + ‖Vt T‖) * c) * Real.sqrt (L ^ 2 * ε) := by ring
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hmain


/-! ## 十八、Block 1-B-3 第四项：`∫ ζ F(U_ε - U) → 0` -/

/-- **右端第三块**：固定 `F = ospVStarDerivCurve Ω v`，让 `U_ε - U` 趋于零：
`∫ ζ ⟨F(t), U_ε(t) - U(t)⟩ → 0`。

与 1-B-3 第二项同构（把两个因子换位）：逐点 `‖ζ·F(Δ)‖ ≤ C_ζ‖F‖‖Δ‖`，
Hölder（`p = q = 2`）给 `∫‖F‖‖Δ‖ ≤ √B_F·√A_ε`，其中
`A_ε = ∫‖U_ε - U‖² → 0`（`h1z_tendsto_integral_norm_sq_mollify_sub`）、
`B_F = ∫‖F‖²` 是与 `ε` 无关的常数。 -/
theorem h1z_tendsto_integral_zeta_vstar_apply_sub
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    {ζ : ℝ → ℝ} {Cζ : ℝ} (hζ : ∀ t : ℝ, |ζ t| ≤ Cζ)
    (hζaes : AEStronglyMeasurable ζ volume) (hCζ : 0 ≤ Cζ) :
    Tendsto (fun ε : ℝ => ∫ t in Set.Ioo 0 T,
        ζ t * (ospVStarDerivCurve Ω v t
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  set μ : Measure ℝ := volume.restrict (Set.Ioo 0 T) with hμ
  -- `‖F‖` 的 `L²` 归属与 `B_F = ∫‖F‖²`
  have hFnorm : MemLp (fun t => ‖ospVStarDerivCurve Ω v t‖) 2 μ := by
    rw [hμ]; exact (h1z_memLpTime_vstarRep hv).norm
  have hFint : Integrable (fun t => ‖ospVStarDerivCurve Ω v t‖ ^ 2) μ := by
    have h : Integrable (fun t => ‖ospVStarDerivCurve Ω v t‖ ^ (2 : ℝ))
        (volume.restrict (Set.Ioo 0 T)) :=
      (h1z_memLpTime_vstarRep hv).integrable_norm_rpow (p := 2) (by norm_num) (by simp)
    rw [hμ]
    simpa [Real.rpow_two] using h
  set BF : ℝ := ∫ t, ‖ospVStarDerivCurve Ω v t‖ ^ 2 ∂μ with hBF
  have hBF0 : 0 ≤ BF := integral_nonneg fun t => by positivity
  -- `A_ε = ∫‖Δ_ε‖² → 0`
  have hA : Tendsto (fun ε : ℝ => ∫ t,
      ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2 ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [hμ] using h1z_tendsto_integral_norm_sq_mollify_sub (n := n) (Ω := Ω) hu
  -- `√A_ε → 0`
  have hsqrtA : Tendsto (fun ε : ℝ => Real.sqrt (∫ t,
      ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2 ∂μ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards with ε
      exact lt_of_lt_of_le ha (Real.sqrt_nonneg _)
    · have h1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (∫ t,
          ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2 ∂μ)
          < (b / 2) ^ 2 :=
        (tendsto_order.1 hA).2 ((b / 2) ^ 2) (by positivity)
      filter_upwards [h1] with ε hε
      have h2 : Real.sqrt ((b / 2) ^ 2) = b / 2 := Real.sqrt_sq (by linarith)
      have h3 : Real.sqrt (∫ t,
          ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2 ∂μ)
          ≤ Real.sqrt ((b / 2) ^ 2) := Real.sqrt_le_sqrt (le_of_lt hε)
      linarith
  have hg : Tendsto (fun ε : ℝ => (Cζ * Real.sqrt BF) * Real.sqrt (∫ t,
      ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2 ∂μ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hsqrtA.const_mul (Cζ * Real.sqrt BF)
  -- 主夹逼
  have hmain : Tendsto (fun ε : ℝ => ‖∫ t in Set.Ioo 0 T,
        ζ t * (ospVStarDerivCurve Ω v t
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)))‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun ε => norm_nonneg _) ?_ hg
    filter_upwards [h1z_eventually_memLp_mollify_sub (n := n) (Ω := Ω) hu,
      self_mem_nhdsWithin] with ε hεmem hεpos
    -- 强可测性与 `L²` 归属
    have hΔaes : AEStronglyMeasurable (fun t =>
        h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)) μ :=
      (h1zMollifyTime_continuous (n := n) (Ω := Ω) hu hεpos).aestronglyMeasurable.sub
        (h1z_memL2H1ZeroTime_aestronglyMeasurable hu)
    have hFaes : AEStronglyMeasurable (fun t => ospVStarDerivCurve Ω v t) μ := by
      rw [hμ]; exact h1z_aestronglyMeasurable_vstarRep hv
    have hΔnorm : MemLp (fun t =>
        ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖) 2 μ :=
      hεmem.norm
    -- 交叉项可积
    have hprod : Integrable (fun t => ‖ospVStarDerivCurve Ω v t‖
        * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖) μ :=
      memLp_one_iff_integrable.mp (MemLp.mul (p := 2) (q := 2) (r := 1) hFnorm hΔnorm)
    have hdom : Integrable (fun t => Cζ * (‖ospVStarDerivCurve Ω v t‖
        * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖)) μ :=
      hprod.const_mul Cζ
    -- 逐点界
    have hpt : ∀ t : ℝ, ‖ζ t * (ospVStarDerivCurve Ω v t
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)))‖
        ≤ Cζ * (‖ospVStarDerivCurve Ω v t‖
          * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖) := by
      intro t
      have h2 : ‖(ospVStarDerivCurve Ω v t)
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t))‖
          ≤ ‖ospVStarDerivCurve Ω v t‖
            * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      calc ‖ζ t * (ospVStarDerivCurve Ω v t
            (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)))‖
          = ‖ζ t‖ * ‖(ospVStarDerivCurve Ω v t)
              (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t))‖ :=
            norm_mul _ _
        _ ≤ Cζ * (‖ospVStarDerivCurve Ω v t‖
            * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖) :=
            mul_le_mul (by simpa [Real.norm_eq_abs] using hζ t) h2 (norm_nonneg _) hCζ
    -- 左端可积
    have hLHSint : Integrable (fun t => ‖ζ t * (ospVStarDerivCurve Ω v t
        (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)))‖) μ := by
      refine hdom.mono' ?_ (Eventually.of_forall fun t => ?_)
      · exact ((hζaes.mono_measure Measure.restrict_le_self).mul
          ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
            (hFaes.prodMk hΔaes))).norm
      · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hpt t
    -- Hölder
    have hHolder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
      (p := 2) (q := 2)
      (⟨by norm_num, by norm_num, by norm_num⟩ : Real.HolderConjugate 2 2)
      (f := fun t => ‖ospVStarDerivCurve Ω v t‖)
      (g := fun t => ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖)
      (Eventually.of_forall fun t => norm_nonneg (ospVStarDerivCurve Ω v t))
      (Eventually.of_forall fun t => norm_nonneg
        (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)))
      (by simpa using hFnorm) (by simpa using hΔnorm)
    have e1 : (∫ a, ‖ospVStarDerivCurve Ω v a‖ ^ (2 : ℝ) ∂μ) = BF := by
      rw [hBF]
      exact integral_congr_ae (Eventually.of_forall fun t => Real.rpow_two _)
    have e2 : (∫ a, ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u a
        - h1zMkTime Ω (u a)‖ ^ (2 : ℝ) ∂μ)
        = ∫ a, ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u a
            - h1zMkTime Ω (u a)‖ ^ 2 ∂μ :=
      integral_congr_ae (Eventually.of_forall fun t => Real.rpow_two _)
    rw [e1, e2] at hHolder
    have e3 : BF ^ (1 / 2 : ℝ) = Real.sqrt BF := (Real.sqrt_eq_rpow _).symm
    have e4 : (∫ a, ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u a
        - h1zMkTime Ω (u a)‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ)
        = Real.sqrt (∫ a, ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u a
            - h1zMkTime Ω (u a)‖ ^ 2 ∂μ) := (Real.sqrt_eq_rpow _).symm
    rw [e3, e4] at hHolder
    calc ‖∫ t in Set.Ioo 0 T, ζ t * (ospVStarDerivCurve Ω v t
            (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)))‖
        ≤ ∫ t in Set.Ioo 0 T, ‖ζ t * (ospVStarDerivCurve Ω v t
            (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioo 0 T, Cζ * (‖ospVStarDerivCurve Ω v t‖
            * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖) :=
          integral_mono_ae hLHSint hdom (Eventually.of_forall hpt)
      _ = Cζ * ∫ t in Set.Ioo 0 T, ‖ospVStarDerivCurve Ω v t‖
            * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ :=
          integral_const_mul Cζ _
      _ ≤ Cζ * (Real.sqrt BF * Real.sqrt (∫ t,
            ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2 ∂μ)) :=
          mul_le_mul_of_nonneg_left hHolder hCζ
      _ = (Cζ * Real.sqrt BF) * Real.sqrt (∫ t,
            ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ ^ 2 ∂μ) := by
          ring
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hmain


/-! ## 十九、配对恒等式与 `V*` 值磨光的集合积分形式（分布恒等式装配的前置） -/

/-- **`V*` 值磨光的集合积分形式**：
`(ρ_ε * F)(t) = ∫_{s∈(0,T)} ρ_ε(t-s) • F(s) ds`。

零延拓 `F₀` 在 `(0,T)` 外为零（`h1zVStarZeroExtend_of_notMem`），故全空间积分可缩到
`(0,T)`（`setIntegral_eq_integral_of_forall_compl_eq_zero`）；在 `(0,T)` 内
`F₀ = F`。这条把 `h1z_gelfand_mollifyTime_deriv_eq_full` 里的积分项与
`h1zVStarMollify` 认成同一个东西。 -/
theorem h1zVStarMollify_eq_setIntegral {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} {ε t : ℝ} :
    h1zVStarMollify Ω T v ε t
      = ∫ s in Set.Ioo 0 T, ospKernel ε (t - s) • ospVStarDerivCurve Ω v s := by
  rw [h1zVStarMollify_apply]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Ioo 0 T)
    (f := fun s => ospKernel ε (t - s) • h1zVStarZeroExtend Ω T v s)
    (fun s hs => by rw [h1zVStarZeroExtend_of_notMem hs, smul_zero])]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro s hs
  show ospKernel ε (t - s) • h1zVStarZeroExtend Ω T v s
      = ospKernel ε (t - s) • ospVStarDerivCurve Ω v s
  rw [h1zVStarZeroExtend_of_mem hs, ospVStarDerivCurve_apply]

/-- **配对恒等式**：`h1zMollifyPair ε t = 2·(ι(U_ε'(t)))(U_ε(t))`。

`h1zMollifyPair` 定义里的 `L²` 内积经 `osp_gelfandEmbed_apply` 与实内积对称性
换成 `V*` 配对，这正是 `h1z_gelfand_mollifyTime_deriv_eq_full` 能代入的位置。 -/
theorem h1zMollifyPair_eq_gelfand {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (ε : ℝ) (t : ℝ) :
    h1zMollifyPair (n := n) (Ω := Ω) T u ε t
      = 2 * (osp_gelfandEmbed Ω
          (h1zMollifyTime (n := n) (Ω := Ω) T (deriv (ospKernel ε)) u t)
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)) := by
  rw [h1zMollifyPair, osp_gelfandEmbed_apply, real_inner_comm]

/-- **`F(U) = v(u)` a.e.**：在 `(0,T)` 上 a.e. 有
`ospVStarDerivCurve Ω v t (h1zMkTime Ω (u t)) = v t (u t)`。

由 `h1zVStarRep_ae_apply`（`MemL2Hneg1Time` 第 1 条）与 `h1zMkTime_eq`（成员处
`h1zMkTime = h1zMk`）逐点得到。这是把分布恒等式的右端从 `V*` 配对
`F(U)` 落回**标量** `v(U)` 的最后一环。 -/
theorem h1z_vstarRep_apply_mkTime_ae {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v) :
    (fun t => ospVStarDerivCurve Ω v t (h1zMkTime Ω (u t)))
      =ᵐ[volume.restrict (Set.Ioo 0 T)] fun t => v t (u t) := by
  filter_upwards [hu.1, h1zVStarRep_ae_apply hv] with t hwkp hrep
  rw [ospVStarDerivCurve_apply, h1zMkTime_eq hwkp]
  exact hrep ⟨u t, hwkp⟩


/-! ## 二十、分布恒等式装配：`φ` 的 Lipschitz 界与配对的三项分解 -/

/-- **导数有界 ⇒ 任意基点处的线性界**：若 `φ c = 0` 且 `|φ'| ≤ C`，则
`|φ t| ≤ C|t - c|`。对凸集 `Set.univ` 用中值不等式（取 `x = c`、`y = t`）即得。

`osp_abs_le_mul_abs_of_deriv_bound` 是 `c = 0` 的特例；`c = T` 的情形是
`h1z_tendsto_integral_zeta_boundary_mollify` 的 `hζT` 假设的来源。 -/
theorem osp_abs_le_mul_abs_of_deriv_bound_at {φ : ℝ → ℝ} {C c : ℝ}
    (hC : 0 ≤ C) (hc : φ c = 0) (hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hbound : ∀ x : ℝ, |deriv φ x| ≤ C) :
    ∀ t : ℝ, |φ t| ≤ C * |t - c| := by
  intro t
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ) (s := Set.univ)
    (fun x _ => (hφcd.differentiable (by simp)) x)
    (fun x _ => by simpa [Real.norm_eq_abs] using hbound x)
    convex_univ (Set.mem_univ c) (Set.mem_univ t)
  simpa [hc, Real.norm_eq_abs, sub_zero] using h

/-- **导数有界 ⇒ 在 `0` 处为零的函数有线性界**：若 `φ 0 = 0` 且 `|φ'| ≤ C`，则
`|φ t| ≤ C|t|`。

对 `f = φ` 在凸集 `Set.univ` 上用中值不等式
`Convex.norm_image_sub_le_of_norm_deriv_le`（取 `x = 0`、`y = t`）即得。
这是 `h1z_tendsto_integral_zeta_boundary_mollify` 的 `hζ0` 假设的来源。 -/
theorem osp_abs_le_mul_abs_of_deriv_bound {φ : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hφ0 : φ 0 = 0) (hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hbound : ∀ x : ℝ, |deriv φ x| ≤ C) :
    ∀ t : ℝ, |φ t| ≤ C * |t| := by
  intro t
  have h := osp_abs_le_mul_abs_of_deriv_bound_at (c := 0) hC hφ0 hφcd hbound t
  simpa using h

/-- **配对的三项分解**：对 `t ∈ (0,T)`，

`2⟪⟦U_ε⟧,⟦U_ε'⟧⟫ = 2·( b_ε(U_ε) + (ρ_ε*F - F)(U_ε) + F(U_ε - U) + F(U) )`，

其中 `b_ε = ρ_ε • Vt 0 - ρ_ε(·-T) • Vt T` 是 `h1z_gelfand_mollifyTime_deriv_eq_full`
的两个迹项、`F = ospVStarDerivCurve Ω v`。

等式是纯代数：`ι(U_ε')` 用全区间公式换成 `b_ε + ρ_ε*F`、
`ρ_ε*F` 用 `h1zVStarMollify_eq_setIntegral` 认成 `h1zVStarMollify`，
再用 `ContinuousLinearMap` 的可加性与 `map_sub` 拆开。 -/
theorem h1zMollifyPair_eq_decomp
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    (hderiv : HasWeakDerivTimeHneg1 Ω T u v)
    {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hae : (fun t => osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
      =ᵐ[volume.restrict (Set.Ioo 0 T)] Vt)
    (hac : AbsolutelyContinuousOnInterval Vt 0 T)
    (hVt' : ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
      HasDerivAt Vt (ospVStarDerivCurve Ω v t) t)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    h1zMollifyPair (n := n) (Ω := Ω) T u ε t
      = 2 * ((ospKernel ε t • Vt 0 - ospKernel ε (t - T) • Vt T)
            (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)
          + (h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t)
            (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)
          + ospVStarDerivCurve Ω v t
            (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t))
          + ospVStarDerivCurve Ω v t (h1zMkTime Ω (u t))) := by
  rw [h1zMollifyPair_eq_gelfand ε t,
    h1z_gelfand_mollifyTime_deriv_eq_full hT hu hv hderiv hae hac hVt' hε ht,
    ← h1zVStarMollify_eq_setIntegral]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, map_sub]
  ring


/-! ## 二十一、分布恒等式装配：左端 `∫ φ' G_ε → ∫ φ' G` -/

/-- **左端收敛**：`∫_{s∈(0,T)} φ'(s)‖⟦U_ε(s)⟧‖² ds → ∫_{s∈(0,T)} φ'(s)‖⟦U(s)⟧‖² ds`。

由 `h1z_tendsto_integral_norm_h1zL2Sq_sub`（`∫‖G_ε-G‖ → 0`）与 `|φ'| ≤ C`：
`‖∫φ'G_ε - ∫φ'G‖ = ‖∫φ'(G_ε-G)‖ ≤ C∫‖G_ε-G‖ → 0`。
两端可积性：`G_ε` 连续（在有限测度集上可积）、`G ≤ ‖U‖²` 可积，
各有界函数 `φ'` 乘后仍可积（`Integrable.bdd_mul`）。 -/
theorem h1z_tendsto_integral_deriv_mul_h1zL2Sq
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u)
    {φ : ℝ → ℝ} {C : ℝ} (hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, |deriv φ x| ≤ C) :
    Tendsto (fun ε : ℝ => ∫ t in Set.Ioo 0 T,
        deriv φ t * h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in Set.Ioo 0 T, deriv φ t * h1zL2Sq (n := n) Ω u t)) := by
  classical
  set μ : Measure ℝ := volume.restrict (Set.Ioo 0 T) with hμ
  have hφ'aes : AEStronglyMeasurable (deriv φ) μ :=
    (hφcd.continuous_deriv (by simp)).aestronglyMeasurable
  have hφ'bd : ∀ᵐ t ∂μ, ‖deriv φ t‖ ≤ C :=
    Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hbound t
  -- `A_ε = ∫‖G_ε - G‖ → 0`
  have hA : Tendsto (fun ε : ℝ => ∫ t,
      ‖h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t - h1zL2Sq (n := n) Ω u t‖ ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [hμ] using h1z_tendsto_integral_norm_h1zL2Sq_sub (T := T) hT hu
  -- 差范数可积（a.e. 于 `ε`）
  have hInt : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), Integrable (fun t =>
      ‖h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t - h1zL2Sq (n := n) Ω u t‖) μ := by
    filter_upwards [h1z_eventually_memLp_mollify_sub (n := n) (Ω := Ω) hu,
      self_mem_nhdsWithin] with ε hmem hε
    rw [hμ]
    exact h1z_integrable_norm_h1zL2Sq_sub (n := n) (Ω := Ω) hu hε hmem
  -- `G_ε` 可积（连续 + 有限测度）
  have hGεInt : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      Integrable (h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε) μ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hμ]
    exact Integrable.mono_measure
      ((h1zMollifyL2Sq_continuous (n := n) (Ω := Ω) hu hε).continuousOn.integrableOn_compact
        (μ := volume) isCompact_Icc)
      (Measure.restrict_mono (s := Set.Ioo 0 T) (s' := Set.Icc 0 T)
        Set.Ioo_subset_Icc_self le_rfl)
  -- `G` 可积（`G ≤ ‖U‖²`）
  have hGaes : AEStronglyMeasurable (h1zL2Sq (n := n) Ω u) μ := by
    have h1 : AEStronglyMeasurable (fun t => h1zToL2 Ω (h1zMkTime Ω (u t))) μ :=
      (h1zToL2 Ω).continuous.comp_aestronglyMeasurable
        (h1z_memL2H1ZeroTime_aestronglyMeasurable hu)
    exact h1.norm.pow 2
  have hGInt : Integrable (h1zL2Sq (n := n) Ω u) μ := by
    have hU2 : Integrable (fun t => ‖h1zMkTime Ω (u t)‖ ^ 2) μ := by
      rw [hμ]; exact h1z_integrable_norm_sq_h1zMkTime hu
    refine Integrable.mono' hU2 hGaes (Eventually.of_forall fun t => ?_)
    have h := h1zToL2_norm_le (h1zMkTime Ω (u t))
    have hnn : 0 ≤ h1zL2Sq (n := n) Ω u t := by
      simp only [h1zL2Sq]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc h1zL2Sq (n := n) Ω u t
        = ‖h1zToL2 Ω (h1zMkTime Ω (u t))‖ ^ 2 := rfl
      _ ≤ ‖h1zMkTime Ω (u t)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  -- 两端可积
  have hI1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), Integrable (fun t =>
      deriv φ t * h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t) μ := by
    filter_upwards [hGεInt] with ε hI
    exact hI.bdd_mul hφ'aes hφ'bd
  have hI2 : Integrable (fun t => deriv φ t * h1zL2Sq (n := n) Ω u t) μ :=
    hGInt.bdd_mul hφ'aes hφ'bd
  -- 支配函数
  have hg : Tendsto (fun ε : ℝ => C * ∫ t,
      ‖h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t - h1zL2Sq (n := n) Ω u t‖ ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hA.const_mul C
  -- 主夹逼
  have hmain : Tendsto (fun ε : ℝ => ‖(∫ t in Set.Ioo 0 T,
        deriv φ t * h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t)
        - (∫ t in Set.Ioo 0 T, deriv φ t * h1zL2Sq (n := n) Ω u t)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun ε => norm_nonneg _) ?_ hg
    filter_upwards [hInt, hI1, self_mem_nhdsWithin] with ε hIε hI1ε hε
    -- 差 = `∫ φ'(G_ε - G)`
    have hsub : (∫ t in Set.Ioo 0 T, deriv φ t * h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t)
        - (∫ t in Set.Ioo 0 T, deriv φ t * h1zL2Sq (n := n) Ω u t)
        = ∫ t in Set.Ioo 0 T, deriv φ t * (h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t
            - h1zL2Sq (n := n) Ω u t) := by
      rw [← integral_sub hI1ε hI2]
      exact integral_congr_ae (Eventually.of_forall fun t => by ring)
    rw [hsub]
    -- 可积性（左端）
    have hGεaes : AEStronglyMeasurable (h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε) μ :=
      (h1zMollifyL2Sq_continuous (n := n) (Ω := Ω) hu hε).aestronglyMeasurable
    have hLHSint : Integrable (fun t => ‖deriv φ t * (h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t
        - h1zL2Sq (n := n) Ω u t)‖) μ := by
      refine (hIε.const_mul C).mono' ?_ (Eventually.of_forall fun t => ?_)
      · exact (hφ'aes.mul (hGεaes.sub hGaes)).norm
      · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        calc ‖deriv φ t * (h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t
              - h1zL2Sq (n := n) Ω u t)‖
            = |deriv φ t| * |h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t
                - h1zL2Sq (n := n) Ω u t| := by
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ C * |h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t
                - h1zL2Sq (n := n) Ω u t| := by
              refine mul_le_mul_of_nonneg_right (hbound t) (abs_nonneg _)
          _ = C * ‖h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t
                - h1zL2Sq (n := n) Ω u t‖ := by
              rw [Real.norm_eq_abs]
    -- 收口
    calc ‖∫ t in Set.Ioo 0 T, deriv φ t * (h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t
          - h1zL2Sq (n := n) Ω u t)‖
        ≤ ∫ t in Set.Ioo 0 T, ‖deriv φ t * (h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t
            - h1zL2Sq (n := n) Ω u t)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioo 0 T, C * ‖h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t
            - h1zL2Sq (n := n) Ω u t‖ := by
          refine integral_mono_ae hLHSint (hIε.const_mul C) (Eventually.of_forall fun t => ?_)
          show ‖deriv φ t * (h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t
              - h1zL2Sq (n := n) Ω u t)‖
            ≤ C * ‖h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t - h1zL2Sq (n := n) Ω u t‖
          calc ‖deriv φ t * (h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t
                - h1zL2Sq (n := n) Ω u t)‖
              = |deriv φ t| * |h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t
                  - h1zL2Sq (n := n) Ω u t| := by
                rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ C * |h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t
                  - h1zL2Sq (n := n) Ω u t| :=
                mul_le_mul_of_nonneg_right (hbound t) (abs_nonneg _)
            _ = C * ‖h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t
                  - h1zL2Sq (n := n) Ω u t‖ := by
                rw [Real.norm_eq_abs]
      _ = C * ∫ t in Set.Ioo 0 T, ‖h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t
            - h1zL2Sq (n := n) Ω u t‖ :=
          integral_const_mul C _
  -- 从 `‖差‖ → 0` 得差 → 0，再加常数
  have hdiff : Tendsto (fun ε : ℝ => (∫ t in Set.Ioo 0 T,
        deriv φ t * h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t)
        - (∫ t in Set.Ioo 0 T, deriv φ t * h1zL2Sq (n := n) Ω u t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hmain
  have hfin := hdiff.add (tendsto_const_nhds (x := ∫ t in Set.Ioo 0 T,
    deriv φ t * h1zL2Sq (n := n) Ω u t))
  simpa using hfin


/-! ## 二十二、③ 装配：`∫ φ ⟪⟦U_ε⟧,⟦U_ε'⟧⟫ → ∫ φ·v(u)` -/

/-- **配对积分的极限**：`∫_{t∈(0,T)} φ(t)·2⟪⟦U_ε(t)⟧,⟦U_ε'(t)⟧⟫ dt → ∫_{t∈(0,T)} φ(t)·2v(t)(u t)`。

`h1zMollifyPair_eq_decomp` 把被积函数拆成四块
`A_ε = b_ε(U_ε)`、`B_ε = (ρ_ε*F - F)(U_ε)`、`C_ε = F(U_ε - U)`、`D = F(U)`；
前三块的积分分别由块②、块①、`h1z_tendsto_integral_zeta_vstar_apply_sub` 趋于 `0`，
第四块与 `ε` 无关、由 a.e. 等式 `h1z_vstarRep_apply_mkTime_ae` 换成 `v(u)`。 -/
theorem h1z_tendsto_integral_zeta_h1zMollifyPair
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    (hderiv : HasWeakDerivTimeHneg1 Ω T u v)
    {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hae : (fun t => osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
      =ᵐ[volume.restrict (Set.Ioo 0 T)] Vt)
    (hac : AbsolutelyContinuousOnInterval Vt 0 T)
    (hVt' : ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
      HasDerivAt Vt (ospVStarDerivCurve Ω v t) t)
    {φ : ℝ → ℝ} (hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hφc : HasCompactSupport φ)
    (hφsupp : Function.support φ ⊆ Set.Ioo 0 T) :
    Tendsto (fun ε : ℝ => ∫ t in Set.Ioo 0 T,
        φ t * h1zMollifyPair (n := n) (Ω := Ω) T u ε t)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in Set.Ioo 0 T, φ t * (2 * v t (u t)))) := by
  classical
  set μ : Measure ℝ := volume.restrict (Set.Ioo 0 T) with hμ
  haveI : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  obtain ⟨M, hM0, hM⟩ := osp_exists_bound_of_hasCompactSupport hφc hφcd.continuous
  obtain ⟨L, hL0, hL⟩ := osp_exists_bound_of_hasCompactSupport hφc.deriv
    (hφcd.continuous_deriv (by simp))
  have hLabs : ∀ x : ℝ, |deriv φ x| ≤ L := fun x => by
    simpa [Real.norm_eq_abs] using hL x
  have hMabs : ∀ x : ℝ, |φ x| ≤ M := fun x => by
    simpa [Real.norm_eq_abs] using hM x
  have hφ0 : φ 0 = 0 := by
    by_contra h
    have hmem := hφsupp (Function.mem_support.mpr h)
    simp at hmem
  have hφT : φ T = 0 := by
    by_contra h
    have hmem := hφsupp (Function.mem_support.mpr h)
    simp at hmem
  have hlip0 : ∀ t : ℝ, |φ t| ≤ L * |t| := fun t => by
    have h := osp_abs_le_mul_abs_of_deriv_bound_at (c := 0) hL0 hφ0 hφcd hLabs t
    simpa using h
  have hlipT : ∀ t : ℝ, |φ t| ≤ L * |t - T| :=
    osp_abs_le_mul_abs_of_deriv_bound_at (c := T) hL0 hφT hφcd hLabs
  have hφaes : AEStronglyMeasurable φ volume := hφcd.continuous.aestronglyMeasurable
  set A : ℝ → ℝ → ℝ := fun ε t =>
    (ospKernel ε t • Vt 0 - ospKernel ε (t - T) • Vt T)
      (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t) with hAdef
  set B : ℝ → ℝ → ℝ := fun ε t =>
    (h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t)
      (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t) with hBdef
  set Cc : ℝ → ℝ → ℝ := fun ε t => ospVStarDerivCurve Ω v t
    (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)) with hCdef
  set D : ℝ → ℝ := fun t =>
    ospVStarDerivCurve Ω v t (h1zMkTime Ω (u t)) with hDdef
  have hA0 : Tendsto (fun ε : ℝ => ∫ t in Set.Ioo 0 T, φ t * A ε t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    h1z_tendsto_integral_zeta_boundary_mollify (T := T) hu hL0 hlip0 hlipT hφaes
  have hB0 : Tendsto (fun ε : ℝ => ∫ t in Set.Ioo 0 T, φ t * B ε t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    h1z_tendsto_integral_zeta_vstar_mollify_sub_mollify (T := T) hT hu hv hMabs hφaes hM0
  have hC0 : Tendsto (fun ε : ℝ => ∫ t in Set.Ioo 0 T, φ t * Cc ε t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    h1z_tendsto_integral_zeta_vstar_apply_sub (T := T) hT hu hv hMabs hφaes hM0
  have hDconst : (∫ t in Set.Ioo 0 T, φ t * (2 * v t (u t)))
      = 2 * ∫ t in Set.Ioo 0 T, φ t * D t := by
    have h1 : (∫ t in Set.Ioo 0 T, φ t * D t)
        = ∫ t in Set.Ioo 0 T, φ t * (v t (u t)) := by
      refine integral_congr_ae ?_
      filter_upwards [h1z_vstarRep_apply_mkTime_ae hu hv] with t ht
      show φ t * ((ospVStarDerivCurve Ω v t) (h1zMkTime Ω (u t)))
          = φ t * (v t (u t))
      rw [ht]
    have h2 : (∫ t in Set.Ioo 0 T, φ t * (2 * v t (u t)))
        = 2 * ∫ t in Set.Ioo 0 T, φ t * (v t (u t)) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t => by ring)
    rw [h1, h2]
  obtain ⟨Cb, hCbfin, hCbbd⟩ := h1z_eventually_eLpNorm_mollify_le (n := n) (Ω := Ω) hu
  have hCbbd' : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      eLpNorm (fun t => h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t) 2 μ ≤ Cb := by
    rw [hμ]; exact hCbbd
  have hFaes : AEStronglyMeasurable (ospVStarDerivCurve Ω v) μ := by
    rw [hμ]; exact h1z_aestronglyMeasurable_vstarRep hv
  have hFnorm : MemLp (fun t => ‖ospVStarDerivCurve Ω v t‖) 2 μ :=
    (h1z_memLpTime_vstarRep hv).norm
  have hUmk : MemLp (fun t => h1zMkTime Ω (u t)) 2 μ := by
    rw [hμ]; exact h1z_memLpTime_h1zMkTime hu
  have hUmkaes : AEStronglyMeasurable (fun t => h1zMkTime Ω (u t)) μ := by
    rw [hμ]; exact h1z_memL2H1ZeroTime_aestronglyMeasurable hu
  have hBmem : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), MemLp (fun t =>
      h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t) 2 μ := by
    have heLp : Tendsto (fun ε : ℝ => eLpNorm (fun t =>
        h1zVStarMollify Ω T v ε t - h1zVStarZeroExtend Ω T v t) 2 μ)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [hμ] using h1z_vstar_tendsto_eLpNorm_mollify_bump (Ω := Ω) (T := T) hv
    have h1 := ENNReal.tendsto_nhds_zero.mp heLp 1 one_pos
    filter_upwards [h1] with ε hε
    have h2 : MemLp (fun t => h1zVStarMollify Ω T v ε t
        - h1zVStarZeroExtend Ω T v t) 2 μ :=
      memLp_iff.mpr (lt_of_le_of_lt hε ENNReal.one_lt_top)
    refine h2.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [h1zVStarZeroExtend_of_mem ht, ospVStarDerivCurve_apply]
  refine Tendsto.congr' (f₁ := fun ε : ℝ => 2 *
      (( ∫ t in Set.Ioo 0 T, φ t * A ε t) + (∫ t in Set.Ioo 0 T, φ t * B ε t)
        + (∫ t in Set.Ioo 0 T, φ t * Cc ε t) + (∫ t in Set.Ioo 0 T, φ t * D t))) ?_ ?_
  · filter_upwards [hCbbd', hBmem, h1z_eventually_memLp_mollify_sub (n := n) (Ω := Ω) hu,
      self_mem_nhdsWithin] with ε hεbd hBmemε hUmem hε
    have hUε : MemLp (fun t => h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t) 2 μ :=
      memLp_iff.mpr (lt_of_le_of_lt hεbd hCbfin)
    have hUεaes : AEStronglyMeasurable
        (fun t => h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t) μ :=
      (h1zMollifyTime_continuous (n := n) (Ω := Ω) hu hε).aestronglyMeasurable
    have hUεnorm : MemLp (fun t =>
        ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖) 2 μ := hUε.norm
    have hMεaes : AEStronglyMeasurable (fun t => h1zVStarMollify Ω T v ε t) μ :=
      (osp_aestronglyMeasurable_ospTimeMollify (X := H1ZeroSpace Ω →L[ℝ] ℝ)
        (ρ := ospKernel ε) (U := h1zVStarZeroExtend Ω T v)
        (r := ε) (M := (∫ x, (ospBump ε) x ∂volume)⁻¹)
        hε.le (fun h => ospKernel_nonneg ε h) (fun h => ospKernel_le h)
        (ospBump_integral_nonneg ε) (fun h hh => ospKernel_eq_zero_of_rOut_lt hε hh)
        (ospKernel_continuous ε)
        (osp_memLp_ospTimeZeroExtend_iff.mpr (h1z_memLpTime_vstarRep hv))).mono_measure
        Measure.restrict_le_self
    have hBaesV : AEStronglyMeasurable (fun t => h1zVStarMollify Ω T v ε t
        - ospVStarDerivCurve Ω v t) μ := hMεaes.sub hFaes
    have hBnorm : MemLp (fun t => ‖h1zVStarMollify Ω T v ε t
        - ospVStarDerivCurve Ω v t‖) 2 μ := by
      refine memLp_iff.mpr ?_
      rw [eLpNorm_norm (f := fun t => h1zVStarMollify Ω T v ε t
        - ospVStarDerivCurve Ω v t) hBaesV]
      exact hBmemε
    have hφμ : AEStronglyMeasurable φ μ := hφaes.mono_measure Measure.restrict_le_self
    -- `A_ε` 连续 ⇒ 可积（有限测度上的紧支撑区间）
    have hAaes : AEStronglyMeasurable (fun t => A ε t) μ := by
      have h1 : AEStronglyMeasurable (fun t => (Vt 0)
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)) μ :=
        (Vt 0).continuous.comp_aestronglyMeasurable hUεaes
      have h2 : AEStronglyMeasurable (fun t => (Vt T)
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)) μ :=
        (Vt T).continuous.comp_aestronglyMeasurable hUεaes
      have h3 : AEStronglyMeasurable (fun t => ospKernel ε t) μ :=
        (ospKernel_continuous ε).aestronglyMeasurable
      have h4 : AEStronglyMeasurable (fun t => ospKernel ε (t - T)) μ :=
        ((ospKernel_continuous ε).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      show AEStronglyMeasurable (fun t =>
        (ospKernel ε t • Vt 0 - ospKernel ε (t - T) • Vt T)
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)) μ
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      exact (h3.mul h1).sub (h4.mul h2)
    have hBaes : AEStronglyMeasurable (fun t => B ε t) μ := by
      show AEStronglyMeasurable (fun t => (h1zVStarMollify Ω T v ε t
        - ospVStarDerivCurve Ω v t)
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)) μ
      exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hBaesV.prodMk hUεaes)
    have hCaes : AEStronglyMeasurable (fun t => Cc ε t) μ := by
      have h1 : AEStronglyMeasurable (fun t => h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t
          - h1zMkTime Ω (u t)) μ := hUεaes.sub hUmkaes
      show AEStronglyMeasurable (fun t => ospVStarDerivCurve Ω v t
        (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t))) μ
      exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hFaes.prodMk h1)
    have hPaes : AEStronglyMeasurable D μ := by
      show AEStronglyMeasurable (fun t => ospVStarDerivCurve Ω v t
        (h1zMkTime Ω (u t))) μ
      exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hFaes.prodMk hUmkaes)
    have hUεL1 : Integrable (fun t =>
        ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖) μ :=
      hUεnorm.integrable (q := 2) (by norm_num)
    have hpair_int : ∀ (a b : ℝ → ℝ), MemLp a 2 μ → MemLp b 2 μ →
        Integrable (fun t => a t * b t) μ := by
      intro a b ha hb
      have h2a : Integrable (fun t => ‖a t‖ ^ 2) μ := by
        have h := ha.integrable_norm_rpow (p := 2) (by norm_num) (by simp)
        simpa [Real.rpow_two] using h
      have h2b : Integrable (fun t => ‖b t‖ ^ 2) μ := by
        have h := hb.integrable_norm_rpow (p := 2) (by norm_num) (by simp)
        simpa [Real.rpow_two] using h
      refine Integrable.mono' (h2a.add h2b) ?_ (Eventually.of_forall fun t => ?_)
      · exact ha.aestronglyMeasurable.mul hb.aestronglyMeasurable
      · have hle : ‖a t * b t‖ = ‖a t‖ * ‖b t‖ := by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        rw [hle]
        show ‖a t‖ * ‖b t‖ ≤ ‖a t‖ ^ 2 + ‖b t‖ ^ 2
        nlinarith [sq_nonneg (‖a t‖ - ‖b t‖)]
    have hAint : Integrable (fun t => φ t * A ε t) μ := by
      have hbcont : Continuous (fun t : ℝ =>
          ospKernel ε t • Vt 0 - ospKernel ε (t - T) • Vt T) :=
        ((ospKernel_continuous ε).smul continuous_const).sub
          (((ospKernel_continuous ε).comp
            (continuous_id.sub continuous_const)).smul continuous_const)
      have hUcont := h1zMollifyTime_continuous (n := n) (Ω := Ω) hu hε
      have hAcont : Continuous (fun t : ℝ => A ε t) :=
        (continuous_fst.clm_apply continuous_snd).comp (hbcont.prodMk hUcont)
      have hcont : Continuous (fun t : ℝ => φ t * A ε t) :=
        hφcd.continuous.mul hAcont
      rw [hμ]
      exact Integrable.mono_measure
        (hcont.continuousOn.integrableOn_compact (μ := volume) (K := Set.Icc (0:ℝ) T)
          isCompact_Icc)
        (Measure.restrict_mono (s := Set.Ioo 0 T) (s' := Set.Icc 0 T)
          Set.Ioo_subset_Icc_self le_rfl)
    have hBint : Integrable (fun t => φ t * B ε t) μ := by
      have hprod : Integrable (fun t => ‖h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t‖
          * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖) μ :=
        hpair_int _ _ hBnorm hUεnorm
      have hbd : Integrable (fun t => M * (‖h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t‖
          * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖)) μ := hprod.const_mul M
      refine hbd.mono' (hφμ.mul hBaes) (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs]
      have hle : |B ε t| ≤ ‖h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t‖
          * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t‖ := by
        show |(h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t)
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)| ≤ _
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm
          (h1zVStarMollify Ω T v ε t - ospVStarDerivCurve Ω v t)
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t)
      rw [abs_mul]
      exact mul_le_mul (hMabs t) hle (abs_nonneg _) hM0
    have hCint : Integrable (fun t => φ t * Cc ε t) μ := by
      have hprod : Integrable (fun t => ‖ospVStarDerivCurve Ω v t‖
          * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖) μ :=
        hpair_int _ _ hFnorm hUmem.norm
      have hbd : Integrable (fun t => M * (‖ospVStarDerivCurve Ω v t‖
          * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖)) μ :=
        hprod.const_mul M
      refine hbd.mono' (hφμ.mul hCaes) (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs]
      have hle : |Cc ε t| ≤ ‖ospVStarDerivCurve Ω v t‖
          * ‖h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t)‖ := by
        show |(ospVStarDerivCurve Ω v t)
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t))| ≤ _
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (ospVStarDerivCurve Ω v t)
          (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t - h1zMkTime Ω (u t))
      rw [abs_mul]
      exact mul_le_mul (hMabs t) hle (abs_nonneg _) hM0
    have hDint : Integrable (fun t => φ t * D t) μ := by
      have hprod : Integrable (fun t => ‖ospVStarDerivCurve Ω v t‖ * ‖h1zMkTime Ω (u t)‖) μ :=
        hpair_int _ _ hFnorm hUmk.norm
      have hbd : Integrable (fun t => M * (‖ospVStarDerivCurve Ω v t‖ * ‖h1zMkTime Ω (u t)‖)) μ :=
        hprod.const_mul M
      refine hbd.mono' (hφμ.mul hPaes) (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs]
      have hle : |D t| ≤ ‖ospVStarDerivCurve Ω v t‖ * ‖h1zMkTime Ω (u t)‖ := by
        show |(ospVStarDerivCurve Ω v t) (h1zMkTime Ω (u t))| ≤ _
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (ospVStarDerivCurve Ω v t)
          (h1zMkTime Ω (u t))
      rw [abs_mul]
      exact mul_le_mul (hMabs t) hle (abs_nonneg _) hM0
    have hpoint : ∀ t ∈ Set.Ioo 0 T, h1zMollifyPair (n := n) (Ω := Ω) T u ε t
        = 2 * (A ε t + B ε t + Cc ε t + D t) := by
      intro t ht
      exact h1zMollifyPair_eq_decomp hT hu hv hderiv hae hac hVt' hε ht
    have hmain_eq : (∫ t in Set.Ioo 0 T,
          φ t * h1zMollifyPair (n := n) (Ω := Ω) T u ε t)
        = 2 * ((∫ t in Set.Ioo 0 T, φ t * A ε t) + (∫ t in Set.Ioo 0 T, φ t * B ε t)
            + (∫ t in Set.Ioo 0 T, φ t * Cc ε t) + (∫ t in Set.Ioo 0 T, φ t * D t)) := by
      calc (∫ t in Set.Ioo 0 T, φ t * h1zMollifyPair (n := n) (Ω := Ω) T u ε t)
          = ∫ t in Set.Ioo 0 T, 2 * (φ t * (A ε t + B ε t + Cc ε t + D t)) := by
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            rw [hpoint t ht]
            ring
        _ = 2 * ∫ t in Set.Ioo 0 T, φ t * (A ε t + B ε t + Cc ε t + D t) :=
            integral_const_mul 2 _
        _ = 2 * ((∫ t in Set.Ioo 0 T, φ t * A ε t) + (∫ t in Set.Ioo 0 T, φ t * B ε t)
              + (∫ t in Set.Ioo 0 T, φ t * Cc ε t) + (∫ t in Set.Ioo 0 T, φ t * D t)) := by
            have hs0 : (∫ t in Set.Ioo 0 T, φ t * (A ε t + B ε t + Cc ε t + D t))
                = ∫ t in Set.Ioo 0 T, ((φ t * A ε t + φ t * B ε t)
                    + (φ t * Cc ε t + φ t * D t)) :=
              integral_congr_ae (Eventually.of_forall fun t => by ring)
            have hs1 : (∫ t in Set.Ioo 0 T, ((φ t * A ε t + φ t * B ε t)
                    + (φ t * Cc ε t + φ t * D t)))
                = (∫ t in Set.Ioo 0 T, (φ t * A ε t + φ t * B ε t))
                  + ∫ t in Set.Ioo 0 T, (φ t * Cc ε t + φ t * D t) :=
              integral_add (hAint.add hBint) (hCint.add hDint)
            have hs2 : (∫ t in Set.Ioo 0 T, (φ t * A ε t + φ t * B ε t))
                = (∫ t in Set.Ioo 0 T, φ t * A ε t)
                  + ∫ t in Set.Ioo 0 T, φ t * B ε t :=
              integral_add hAint hBint
            have hs3 : (∫ t in Set.Ioo 0 T, (φ t * Cc ε t + φ t * D t))
                = (∫ t in Set.Ioo 0 T, φ t * Cc ε t)
                  + ∫ t in Set.Ioo 0 T, φ t * D t :=
              integral_add hCint hDint
            rw [hs0, hs1, hs2, hs3]
            ring
    exact hmain_eq.symm
  · have hsum : Tendsto (fun ε : ℝ => 2 * ((∫ t in Set.Ioo 0 T, φ t * A ε t)
        + (∫ t in Set.Ioo 0 T, φ t * B ε t) + (∫ t in Set.Ioo 0 T, φ t * Cc ε t)
        + (∫ t in Set.Ioo 0 T, φ t * D t)))
        (𝓝[>] (0 : ℝ)) (𝓝 (2 * ((0 + 0) + 0 + ∫ t in Set.Ioo 0 T, φ t * D t))) := by
      have h1 : Tendsto (fun ε : ℝ => ((∫ t in Set.Ioo 0 T, φ t * A ε t)
          + (∫ t in Set.Ioo 0 T, φ t * B ε t)) + (∫ t in Set.Ioo 0 T, φ t * Cc ε t)
          + (∫ t in Set.Ioo 0 T, φ t * D t))
          (𝓝[>] (0 : ℝ)) (𝓝 (((0 + 0) + 0) + ∫ t in Set.Ioo 0 T, φ t * D t)) :=
        ((hA0.add hB0).add hC0).add (tendsto_const_nhds (x := ∫ t in Set.Ioo 0 T, φ t * D t))
      simpa using h1.const_mul 2
    rw [hDconst]
    simpa using hsum

/-! ## 十、`moreCalculus` 的剩余缺口（截至本轮的精确状态）

**2026-12-01 第十七轮进展（本文件末尾两节）**：Block 1-B-3 的第一项与第三项（边界项）已交付，零 `sorry`：

* `h1z_tendsto_integral_zeta_vstar_mollify_sub_mollify`（第十六节）：
  `∫ ζ ((ρ_ε*F - F)(U_ε)) → 0`；
  `MemLp` 由 `h1z_vstar_tendsto_eLpNorm_mollify_bump` 读出，
  **不经 `MemLp.norm` / `Continuous.aestronglyMeasurable`**（`V*` 上的
  `PseudoMetrizableSpace` 不可合成，见下）。
* `h1z_integral_sq_abs_zeta_mul_kernel_shift_le`（第十七节）：
  平移核的 `L²` 估计 `∫ (|ζ t|·|ρ_ε(t-c)|)² ≤ L²ε`（任意集合）；
* `h1z_tendsto_integral_zeta_boundary_mollify`（第十七节）：
  `∫ ζ (ρ_ε • Vt 0 - ρ_ε(·-T) • Vt T)(U_ε) → 0`，
  界 `(‖Vt 0‖+‖Vt T‖)·c·√(L²ε)`。

**本轮新碰到的两个坑**（已写进上面两条的 docstring）：

1. `V* = H1ZeroSpace Ω →L[ℝ] ℝ` 上 `PseudoMetrizableSpace` 不可合成，
   因此 `Continuous.aestronglyMeasurable`、`MemLp.norm`、`AEStronglyMeasurable.abs`
   都会失败；可用替代：
   `osp_aestronglyMeasurable_ospTimeMollify`（磨光的强可测性）、
   `eLpNorm_norm`（代替 `MemLp.norm`）、实值路径 `(Vt).continuous.comp_aestronglyMeasurable`。
2. `set μ := volume.restrict (Ioo 0 T)` 之后，带隐式 `μ` 的引理
   （`Measure.restrict_le_self`、`integral_add`、`integral_sub_right_eq_self`）
   不能从期望类型反推（本地定义不被展开），
   需显式给 `(μ := …)` 或先 `rw [hμ]`。
3. `∫ t in s, f t + g` 会把 `+ g` 吞进积分体（README 第 1 条）；
   写 `(∫ t in s, f t) + g`。

**仍缺**：分布恒等式本体（`∫ ζ' ‖⟦u⟧‖² = -∫ ζ·2v(U)`）的
`ε ↓ 0` 装配，以及 `C([0,T];L²)` 代表元与极大值估计。
第三项（边界项）已就绪；左端的 `∫ ζ' G_ε → ∫ ζ' G`
可直接用 `h1z_tendsto_integral_norm_h1zL2Sq_sub` + 有界测度收敛。

**已由本文件 + `MollifyDeriv.lean` 交付**：

* `V*` 值分部积分的集合积分形式（`osp_setIntegral_deriv_smul_eq_sub`）；
* 磨光导数 `V*` 像的全区间精确公式（`h1z_gelfand_mollifyTime_deriv_eq_full`）；
* 磨光曲线的能量恒等式（`h1z_mollifyTime_energy_identity`）；
* 时间磨光的可微性（`MollifyDeriv.lean`：`osp_hasDerivAt_ospTimeMollify:156`、
  `h1z_hasDerivAt_h1zMollifyTime:396`、`h1z_continuous_deriv_h1zMollifyTime:413`）；
* **分布恒等式的 AC 升级**（`osp_exists_ac_rep_of_distribution_identity`，第六节）。

**仍缺两块（外加搬迁）**：

1. **分布恒等式本体**（`∫ ζ' ‖⟦u⟧‖² = -2∫ ζ ⟪F,⟦u⟧⟫`）。材料齐备：能量恒等式取
   `ε ↓ 0`，用 `h1z_tendsto_eLpNorm_mollify_bump`（`V` 值）与
   `h1z_vstar_tendsto_eLpNorm_mollify_bump`（`V*` 值）加 Hölder。

   **重要修正（旧计划在此处会走进死路）**：边界项
   `b_ε(t) = ρ_ε(t) • Vt 0 - ρ_ε(t-T) • Vt T` **不会**因「取
   `ε < dist(supp ζ, {0,T})`」而消失。`supp ζ ⊆ Ioo 0 T` 只把支撑关在开区间内，
   `inf (supp ζ)` 仍可为 `0`（例：`ζ(x) = x·φ(x)`，`φ` 为 `(0,1)` 内的 bump），
   此时 `supp ζ ∩ (0,ε) ≠ ∅`，`ρ_ε` 与 `ζ` 在端点层重叠。
   必须**证明** `∫ ζ(t) · b_ε(t)(U_ε t) dt → 0`：
   由 `ζ(0) = 0` 与 `ζ` 在 `0` 附近的 Lipschitz 界 `|ζ(y)| ≤ L|y|` 得
   `|ζ(t)ρ_ε(t)| ≤ Lε·(t/ε)|ρ(t/ε)|`，换元后是 `Lε∫ s|ρ(s)|ds` 量级；
   另一半 `∫|ζ(t)ρ_ε(t)|²dt = O(ε)`，乘 `‖U_ε‖_{L²(0,ε;V)}` 后仍 `→ 0`。
   即边界项是 **`O(√ε)`**，不是零。

   **实测估算（修正为 550–650 行，原估 250–350 行过于乐观）**，拆成两半：

   **(1-A) 左端收敛**（`∫ ζ' G_ε → ∫ ζ' G`，`G t = ‖⟦h1zMkTime (u t)⟧‖²`），约 250–320 行。
   路径已被下面的实测细节固定：
   * `G_ε - G` 的点态界
     `|‖a‖² - ‖b‖²| ≤ ‖a-b‖(‖a‖+‖b‖) ≤ ‖Δ‖(‖Δ‖ + 2‖U‖)`，
     其中 `Δ t = U_ε t - U t`、`a = ⟦U_ε t⟧`、`b = ⟦U t⟧`；
   * 于是 `∫‖G_ε-G‖ ≤ ∫‖Δ‖² + 2∫‖Δ‖‖U‖`，后两项用
     `MeasureTheory.integral_mul_norm_le_Lp_mul_Lq`（`p = q = 2`，
     `Real.HolderConjugate 2 2` 直接 `⟨by norm_num, by norm_num, by norm_num⟩` 构造，
     避开 `ENNReal` 的 `rpow` 算术）；
   * `∫‖Δ‖² → 0` 由 `h1z_tendsto_lintegral_eNorm_sq_mollify_bump`
     （`MollifyL2.lean:561`，`∫⁻ ‖Δ‖ₑ² → 0`）取 `ENNReal.toReal` 得到；
   * 最后 `2√(A_ε·B) → 0`：**不要**用 `Real.continuous_sqrt`（本版 mathlib 里
     `sqrt` 的连续性引理形态不便），改用 `Real.sqrt_lt'` 做 `ε`-`δ`。
   * 加权 `ζ` 版本由 `|∫ ζ (G_ε-G)| ≤ C_ζ ∫‖G_ε-G‖` 夹逼
     （`C_ζ` 来自 `osp_exists_bound_of_hasCompactSupport`）。

   **(1-B) 右端收敛**（`∫ ζ H_ε → ∫ ζ H`，`H t = 2⟪⟦U t⟧,⟦U'_ε⟧...` 的极限），
   约 300–350 行。需要一个**新的** `V*` 值点态界：
   `|(F_1 - F_2)(W)| ≤ ‖F_1 - F_2‖_{V*} ‖W‖_V`（`ContinuousLinearMap.le_opNorm`），
   再用 `integral_mul_norm_le_Lp_mul_Lq` 分别处理三项
   （`ρ_ε*F - F`、`U_ε - U`、边界项 `b_ε`）。
   边界项那一半需要上面 `O(√ε)` 的两个**标量核估计**：
   `∫_{t∈(0,T)} |ζ(t) ρ_ε(t)| dt = O(ε)` 与 `∫_{t∈(0,T)} |ζ(t) ρ_ε(t)|² dt = O(ε)`，
   两者都由换元 `t = ε s`（`intervalIntegral.integral_comp_mul_deriv`
   或 `Measure.integral_comp_mul_le`）加 `ζ` 在 `0` 处的可微性得到。

2. **`C([0,T];L²)` 代表元与极大值估计**。

   **重要修正**：`MemCTimeL2` 的连续性**不需要** `h1z_cauchy_estimate_uniform`。
   用 Hilbert 空间的「弱连续 + 范数连续 ⟹ 强连续」：
   * 对每个 `w ∈ MemWkp0On 2 1 Ω`，`t ↦ ∫_Ω u t x * w x` 有 AC 代表元，
     a.e. 导数 `v t w`（这是 `hderiv` + 第六节
     `osp_exists_ac_rep_of_distribution_identity` 的直接推论，约 150 行）；
   * `G` 的 AC 给出 `t ↦ ‖⟦u t⟧‖²` 连续；
   * 对 a.e. `s`（`u s ∈ H^1_0`）取 `w = u s`，得 `t ↦ ⟪⟦u t⟧, ⟦u s⟧⟫` 连续，
     故 `‖⟦u t⟧ - ⟦u s⟧‖² = G t + G s - 2⟪⟦u t⟧,⟦u s⟧⟫ → 0`；
   * 对坏点 `t₀`（`u t₀ ∉ H^1_0`）用 `s_n → t₀` 的 Cauchy 性
     （交叉项里 `s_m` 是好多点，故可用）定义 `Ut t₀ := lim_n ⟦u s_n⟧`。
   这条路避开了 `h1z_cauchy_estimate_uniform` 的 `t = 0` 边界项问题
   （`U_ε(0)` 的极限是 `½ U(0⁺)` 一类的东西，不是 `U(0)`）。
   极大值估计则仍来自 `G` 的 AC 性 + `⨍_{t₀}` 平均。约 400–600 行。

3. **搬迁**：`moreCalculus`/`betterSpaceMap` 声明在 `OtherSpaces.lean`（依赖链**底部**），
   无法引用上述任何工具。关闭它们必须把陈述搬到位于链顶的新文件
   （`MoreCalculusDone.lean`，保留完全限定名），并从 `OtherSpaces.lean` 删除旧声明。
   此事已获批准，但**只能在证明完成时一并执行**——提前搬迁只会把两个 `sorry`
   换到另一个文件，`sorrycount` 不变。

`betterSpaceMap` 更重：还需 `H^m`/`H^{m-1}` 对偶配对、
`C_c^∞(Ω) ⊆ H^1_0(Ω)` 的稠密性延拓、逐 `α` 的 `C([0,T];L²)` 代表元拼成
`MemHkOn (m+1)` 函数，以及给 `MemL2HmTime` 补取值强可测性（陈述改动，
须记 `TODO(statement fixed)`）。 -/

/-! ## 二十三、④ 4a：分布恒等式与 `‖u‖²_{L²}` 的 AC 代表元 -/

/-- **分布恒等式**：对一切 `φ ∈ C_c^∞(0,T)`，
`∫ φ'(t)‖⟦u(t)⟧‖²_{L²} dt = -∫ φ(t)·2v(t)(u t) dt`。

由 `h1z_mollifyTime_energy_identity`（对每个 `ε > 0` 成立）取 `ε ↓ 0`：
左端用 `h1z_tendsto_integral_deriv_mul_h1zL2Sq`、右端用
`h1z_tendsto_integral_zeta_h1zMollifyPair`，再用 `tendsto_nhds_unique` 合并。 -/
theorem h1z_distribution_identity
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    (hderiv : HasWeakDerivTimeHneg1 Ω T u v)
    {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hae : (fun t => osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
      =ᵐ[volume.restrict (Set.Ioo 0 T)] Vt)
    (hac : AbsolutelyContinuousOnInterval Vt 0 T)
    (hVt' : ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
      HasDerivAt Vt (ospVStarDerivCurve Ω v t) t)
    {φ : ℝ → ℝ} (hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hφc : HasCompactSupport φ)
    (hφsupp : Function.support φ ⊆ Set.Ioo 0 T) :
    ∫ t in Set.Ioo 0 T, deriv φ t * h1zL2Sq (n := n) (Ω := Ω) u t
      = -∫ t in Set.Ioo 0 T, φ t * (2 * v t (u t)) := by
  obtain ⟨L, hL0, hL⟩ := osp_exists_bound_of_hasCompactSupport hφc.deriv
    (hφcd.continuous_deriv (by simp))
  have hLabs : ∀ x : ℝ, |deriv φ x| ≤ L := fun x => by
    simpa [Real.norm_eq_abs] using hL x
  have hleft := h1z_tendsto_integral_deriv_mul_h1zL2Sq (T := T) hT hu hφcd hL0 hLabs
  have hright := h1z_tendsto_integral_zeta_h1zMollifyPair (T := T) hT hu hv hderiv hae hac hVt'
    hφcd hφc hφsupp
  have heq : (fun ε : ℝ => ∫ t in Set.Ioo 0 T,
        deriv φ t * h1zMollifyL2Sq (n := n) (Ω := Ω) T u ε t)
      =ᶠ[𝓝[>] (0 : ℝ)] (fun ε : ℝ => -(∫ t in Set.Ioo 0 T,
        φ t * h1zMollifyPair (n := n) (Ω := Ω) T u ε t)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact h1z_mollifyTime_energy_identity (n := n) (Ω := Ω) hT hu hε hφcd hφc hφsupp
  have hleft' : Tendsto (fun ε : ℝ => -(∫ t in Set.Ioo 0 T,
        φ t * h1zMollifyPair (n := n) (Ω := Ω) T u ε t))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in Set.Ioo 0 T, deriv φ t * h1zL2Sq (n := n) (Ω := Ω) u t)) :=
    Tendsto.congr' heq hleft
  exact tendsto_nhds_unique hleft' hright.neg

/-- **`t ↦ ‖⟦u(t)⟧‖²` 的 `L¹` 归属**（分布恒等式与 AC 升级的公共前提）。 -/
theorem h1z_integrable_h1zL2Sq
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u) :
    Integrable (h1zL2Sq (n := n) Ω u) (volume.restrict (Set.Ioo 0 T)) := by
  have hGaes : AEStronglyMeasurable (h1zL2Sq (n := n) Ω u)
      (volume.restrict (Set.Ioo 0 T)) := by
    have h1 : AEStronglyMeasurable (fun t => h1zToL2 Ω (h1zMkTime Ω (u t)))
        (volume.restrict (Set.Ioo 0 T)) :=
      (h1zToL2 Ω).continuous.comp_aestronglyMeasurable
        (h1z_memL2H1ZeroTime_aestronglyMeasurable hu)
    exact h1.norm.pow 2
  have hU2 : Integrable (fun t => ‖h1zMkTime Ω (u t)‖ ^ 2)
      (volume.restrict (Set.Ioo 0 T)) :=
    h1z_integrable_norm_sq_h1zMkTime hu
  refine Integrable.mono' hU2 hGaes (Eventually.of_forall fun t => ?_)
  have h := h1zToL2_norm_le (h1zMkTime Ω (u t))
  have hnn : 0 ≤ h1zL2Sq (n := n) Ω u t := by
    simp only [h1zL2Sq]; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc h1zL2Sq (n := n) Ω u t = ‖h1zToL2 Ω (h1zMkTime Ω (u t))‖ ^ 2 := rfl
    _ ≤ ‖h1zMkTime Ω (u t)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2

/-- **4a：`‖⟦u⟧‖²` 的 AC 代表元**。存在 `G : ℝ → ℝ`，在 `[0,T]` 上绝对连续、
在 `(0,T)` 上 a.e. 等于 `t ↦ ‖⟦u(t)⟧‖²_{L²}`、且 a.e. `G' = 2v(u)`。

由分布恒等式 `h1z_distribution_identity` 直接调用
`osp_exists_ac_rep_of_distribution_identity`（一维 du Bois-Reymond）。 -/
theorem h1z_exists_ac_rep_l2Sq
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    (hderiv : HasWeakDerivTimeHneg1 Ω T u v)
    {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hae : (fun t => osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
      =ᵐ[volume.restrict (Set.Ioo 0 T)] Vt)
    (hac : AbsolutelyContinuousOnInterval Vt 0 T)
    (hVt' : ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
      HasDerivAt Vt (ospVStarDerivCurve Ω v t) t) :
    ∃ G : ℝ → ℝ, AbsolutelyContinuousOnInterval G 0 T ∧
      G =ᵐ[volume.restrict (Set.Ioo 0 T)] h1zL2Sq (n := n) (Ω := Ω) u ∧
      (∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → HasDerivAt G (2 * v t (u t)) t) := by
  have hg' : Integrable (fun t => 2 * v t (u t)) (volume.restrict (Set.Ioo 0 T)) := by
    have hVU' := h1z_integrable_zeta_vstar_apply_mkTime (T := T) hu hv
      (ζ := fun _ => 1) (Cζ := 1) (fun t => by simp) aestronglyMeasurable_const (by norm_num)
    have hVU : Integrable (fun t => ospVStarDerivCurve Ω v t (h1zMkTime Ω (u t)))
        (volume.restrict (Set.Ioo 0 T)) := by
      simpa using hVU'
    refine (hVU.const_mul 2).congr ?_
    filter_upwards [h1z_vstarRep_apply_mkTime_ae hu hv] with t ht
    show 2 * (ospVStarDerivCurve Ω v t (h1zMkTime Ω (u t))) = 2 * (v t (u t))
    rw [ht]
  exact osp_exists_ac_rep_of_distribution_identity hT (h1z_integrable_h1zL2Sq (T := T) hu) hg'
    (fun φ hφcd hφc hφsupp =>
      h1z_distribution_identity hT hu hv hderiv hae hac hVt' hφcd hφc hφsupp)

theorem osp_energy_estimate_abstract
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : V →L[ℝ] H) (vstarNorm : V → ℝ)
    (hvstar_nonneg : ∀ x, 0 ≤ vstarNorm x)
    (hvstar_cont : Continuous vstarNorm)
    (hpair : ∀ f v : V, |⟪ι f, ι v⟫| ≤ vstarNorm f * ‖v‖)
    {T : ℝ} (hT : 0 ≤ T) {w w' : ℝ → V}
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt w (w' t) t)
    (hcont : ContinuousOn w' (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T,
      ‖ι (w t)‖ ^ 2 ≤ ‖ι (w 0)‖ ^ 2 + 2 * ∫ s in (0)..t, vstarNorm (w' s) * ‖w s‖ := by
  intro t ht
  have hwcont : ContinuousOn w (Set.Icc 0 T) := HasDerivAt.continuousOn hderiv
  have hFderiv : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt (fun τ => ‖ι (w τ)‖ ^ 2) (2 * ⟪ι (w s), ι (w' s)⟫) s := by
    intro s hs
    have h1 : HasDerivAt (fun τ => ι (w τ)) (ι (w' s)) s :=
      ι.hasFDerivAt.comp_hasDerivAt s (hderiv s hs)
    exact h1.norm_sq
  have hwt : ContinuousOn w (Set.Icc 0 t) := hwcont.mono (Set.Icc_subset_Icc_right ht.2)
  have hw't : ContinuousOn w' (Set.Icc 0 t) := hcont.mono (Set.Icc_subset_Icc_right ht.2)
  have hG : ContinuousOn (fun s => 2 * ⟪ι (w s), ι (w' s)⟫) (Set.Icc 0 t) :=
    ((ι.continuous.comp_continuousOn hwt).inner
      (ι.continuous.comp_continuousOn hw't)).const_mul 2
  have hH : ContinuousOn (fun s => 2 * (vstarNorm (w' s) * ‖w s‖)) (Set.Icc 0 t) :=
    ((hvstar_cont.comp_continuousOn hw't).mul hwt.norm).const_mul 2
  have hGint : IntervalIntegrable (fun s => 2 * ⟪ι (w s), ι (w' s)⟫) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le ht.1]
  have hHint : IntervalIntegrable (fun s => 2 * (vstarNorm (w' s) * ‖w s‖)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le ht.1]
  have hFderiv' : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun τ => ‖ι (w τ)‖ ^ 2) (2 * ⟪ι (w s), ι (w' s)⟫) s := by
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    exact hFderiv s ⟨hs.1, le_trans hs.2 ht.2⟩
  have hFTC : (∫ s in (0)..t, 2 * ⟪ι (w s), ι (w' s)⟫)
      = ‖ι (w t)‖ ^ 2 - ‖ι (w 0)‖ ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv' hGint
  have hle : ∀ s ∈ Set.Icc 0 t,
      2 * ⟪ι (w s), ι (w' s)⟫ ≤ 2 * (vstarNorm (w' s) * ‖w s‖) := by
    intro s hs
    have hsym : ⟪ι (w s), ι (w' s)⟫ = ⟪ι (w' s), ι (w s)⟫ := real_inner_comm _ _
    have hb : ⟪ι (w' s), ι (w s)⟫ ≤ vstarNorm (w' s) * ‖w s‖ :=
      le_trans (le_abs_self _) (hpair (w' s) (w s))
    rw [hsym]
    linarith
  have hIntLe : (∫ s in (0)..t, 2 * ⟪ι (w s), ι (w' s)⟫)
      ≤ ∫ s in (0)..t, 2 * (vstarNorm (w' s) * ‖w s‖) :=
    intervalIntegral.integral_mono_on ht.1 hGint hHint hle
  have hIntEq : (∫ s in (0)..t, 2 * (vstarNorm (w' s) * ‖w s‖))
      = 2 * ∫ s in (0)..t, vstarNorm (w' s) * ‖w s‖ :=
    intervalIntegral.integral_const_mul 2 _
  linarith [hFTC, hIntLe, hIntEq]

/-- **两条曲线的 Cauchy 估计（抽象版）**：`w - z` 版的三元组能量估计。 -/
theorem osp_cauchy_estimate_abstract
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : V →L[ℝ] H) (vstarNorm : V → ℝ)
    (hvstar_nonneg : ∀ x, 0 ≤ vstarNorm x)
    (hvstar_cont : Continuous vstarNorm)
    (hpair : ∀ f v : V, |⟪ι f, ι v⟫| ≤ vstarNorm f * ‖v‖)
    {T : ℝ} (hT : 0 ≤ T) {w z w' z' : ℝ → V}
    (hw : ∀ t ∈ Set.Icc 0 T, HasDerivAt w (w' t) t)
    (hz : ∀ t ∈ Set.Icc 0 T, HasDerivAt z (z' t) t)
    (hcontw : ContinuousOn w' (Set.Icc 0 T)) (hcontz : ContinuousOn z' (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T,
      ‖ι (w t) - ι (z t)‖ ^ 2 ≤
        ‖ι (w 0) - ι (z 0)‖ ^ 2 +
          2 * ∫ s in (0)..t, vstarNorm (w' s - z' s) * ‖w s - z s‖ := by
  intro t ht
  have hd : ∀ s ∈ Set.Icc 0 T, HasDerivAt (w - z) (w' s - z' s) s :=
    fun s hs => (hw s hs).sub (hz s hs)
  have hc : ContinuousOn (w' - z') (Set.Icc 0 T) := hcontw.sub hcontz
  have h := osp_energy_estimate_abstract ι vstarNorm hvstar_nonneg hvstar_cont hpair hT hd hc t ht
  simpa only [Pi.sub_apply, map_sub] using h

/-- **`L∞(0,T;H)` 形式的抽象 Cauchy 估计**：把 `∫₀^t` 换成 `∫₀^T`（被积函数非负）。 -/
theorem osp_cauchy_estimate_uniform_abstract
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : V →L[ℝ] H) (vstarNorm : V → ℝ)
    (hvstar_nonneg : ∀ x, 0 ≤ vstarNorm x)
    (hvstar_cont : Continuous vstarNorm)
    (hpair : ∀ f v : V, |⟪ι f, ι v⟫| ≤ vstarNorm f * ‖v‖)
    {T : ℝ} (hT : 0 ≤ T) {w z w' z' : ℝ → V}
    (hw : ∀ t ∈ Set.Icc 0 T, HasDerivAt w (w' t) t)
    (hz : ∀ t ∈ Set.Icc 0 T, HasDerivAt z (z' t) t)
    (hcontw : ContinuousOn w' (Set.Icc 0 T)) (hcontz : ContinuousOn z' (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T,
      ‖ι (w t) - ι (z t)‖ ^ 2 ≤
        ‖ι (w 0) - ι (z 0)‖ ^ 2 +
          2 * ∫ s in (0)..T, vstarNorm (w' s - z' s) * ‖w s - z s‖ := by
  intro t ht
  have hbase := osp_cauchy_estimate_abstract ι vstarNorm hvstar_nonneg hvstar_cont hpair hT
    hw hz hcontw hcontz t ht
  have hwcont : ContinuousOn w (Set.Icc 0 T) := HasDerivAt.continuousOn hw
  have hzcont : ContinuousOn z (Set.Icc 0 T) := HasDerivAt.continuousOn hz
  set g : ℝ → ℝ := fun s => vstarNorm (w' s - z' s) * ‖w s - z s‖ with hg
  have hfcont : ContinuousOn (fun s => 2 * g s) (Set.Icc 0 T) := by
    have h1 : ContinuousOn (fun s => vstarNorm (w' s - z' s)) (Set.Icc 0 T) :=
      hvstar_cont.comp_continuousOn (hcontw.sub hcontz)
    have h2 : ContinuousOn (fun s => ‖w s - z s‖) (Set.Icc 0 T) := (hwcont.sub hzcont).norm
    simpa only [hg, Pi.mul_apply] using (h1.mul h2).const_mul 2
  have hfi : IntervalIntegrable (fun s => 2 * g s) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hT]
  have hnonneg : ∀ s ∈ Set.Ioc (0 : ℝ) T, 0 ≤ 2 * g s := by
    intro s _
    have h1 : 0 ≤ vstarNorm (w' s - z' s) := hvstar_nonneg _
    have h2 : (0 : ℝ) ≤ ‖w s - z s‖ := norm_nonneg _
    simp only [hg]
    nlinarith [h1, h2]
  have hmono : (∫ s in (0)..t, 2 * g s) ≤ ∫ s in (0)..T, 2 * g s :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg) hfi
  have hgt : (∫ s in (0)..t, 2 * g s) = 2 * ∫ s in (0)..t, g s :=
    intervalIntegral.integral_const_mul 2 _
  have hgT : (∫ s in (0)..T, 2 * g s) = 2 * ∫ s in (0)..T, g s :=
    intervalIntegral.integral_const_mul 2 _
  have hbase' : ‖ι (w t) - ι (z t)‖ ^ 2
      ≤ ‖ι (w 0) - ι (z 0)‖ ^ 2 + 2 * ∫ s in (0)..t, g s := by
    simpa only [hg] using hbase
  linarith [hbase', hmono, hgt, hgT]


theorem h1zVStarNorm_continuousV (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Continuous (h1zVStarNorm Ω) := by
  have h2 : Continuous (fun f : H1ZeroSpace Ω =>
      ‖(h1zL2ToDual Ω (h1zToL2 Ω f) : H1ZeroSpace Ω →L[ℝ] ℝ)‖) :=
    (continuous_norm (E := H1ZeroSpace Ω →L[ℝ] ℝ)).comp
      ((h1zL2ToDual Ω).continuous.comp (h1zToL2 Ω).continuous)
  exact h2

theorem h1z_cauchy_estimate_uniform_inst (Ω : Set (EuclideanSpace ℝ (Fin n))) {T : ℝ} (hT : 0 ≤ T)
    {w z w' z' : ℝ → H1ZeroSpace Ω}
    (hw : ∀ t ∈ Set.Icc 0 T, HasDerivAt w (w' t) t)
    (hz : ∀ t ∈ Set.Icc 0 T, HasDerivAt z (z' t) t)
    (hcontw : ContinuousOn w' (Set.Icc 0 T)) (hcontz : ContinuousOn z' (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T,
      ‖h1zToL2 Ω (w t) - h1zToL2 Ω (z t)‖ ^ 2 ≤
        ‖h1zToL2 Ω (w 0) - h1zToL2 Ω (z 0)‖ ^ 2 +
          2 * ∫ s in (0)..T, h1zVStarNorm Ω (w' s - z' s) * ‖w s - z s‖ :=
  osp_cauchy_estimate_uniform_abstract (H := L2 Ω)
    (h1zToL2 Ω) (h1zVStarNorm Ω) (h1zVStarNorm_nonneg Ω) (h1zVStarNorm_continuousV Ω)
    (fun f v => h1z_abs_inner_le_vStarNorm f v) hT hw hz hcontw hcontz

end otherSpaces

end LeanProject.PDE
