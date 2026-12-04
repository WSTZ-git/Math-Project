import MathNote.PDE.Tools.Minkowski

/-!
# `X` 值时间磨光：点态范数压缩（Evans §5.9 `moreCalculus` 的磨光第一步）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更多微积分` 的证明）。

## 一、本节在磨光路线中的位置

Lions–Magenes 证明在 `V = H^1_0(Ω)` 中磨光：
`U_ε t = ∫ s, ρ_ε(t - s) • U s ds`，随后

1. **点态范数压缩**（本节）：`‖U_ε t - U t‖² ≤ ∫ s, ρ_ε(t - s)‖U s - U t‖² ds`；
2. 对 `t` 积分、Tonelli 换元，用平移连续性得 `U_ε → U` 于 `L²(0,T;V)`；
3. `(ρ_ε * U)' = ρ_ε * F`（`F` 为 `V*` 值弱导数）；
4. `C([0,T];L²)` 中的 Cauchy 估计与极限。

第 1 步是纯粹的一元估计，只用到 Minkowski（`Minkowski.lean` 的
`mink_norm_integral_sq_le`）与磨光核的初等性质（非负、`∫ = 1`、支集有界）。
**第 1 步不需要 Tonelli**，因此也不需要 `(t,s) ↦ ‖U s - U t‖²` 的乘积可测性；
后者在第二步才需要（本文件第一节给出其可测性搬运引理备用）。

## 二、磨光核的编码

`ρ : ℝ → ℝ` 取任意满足下列四条的**概率密度**：

* `0 ≤ ρ`（逐点）；
* `ρ h ≤ M`（一致界 `M ≥ 0`）；
* `ρ h = 0` 当 `r < |h|`（支集落在 `closedBall 0 r`）；
* `ρ` 连续且 `∫ h, ρ h dh = 1`。

`ContDiffBump.normed` 的缩放版满足全部四条；本文件不把它具体化，
以便同时服务于 `V` 值磨光（第 1、2 步）与 `V*` 值磨光（第 3 步的 `ρ_ε * F`）。

## 三、本文件交付的定理（全部零 `sorry`）

| 名称 | 内容 |
|---|---|
| `osp_aestronglyMeasurable_prod_sub` | `(t,s) ↦ U s - U t` 关于乘积测度强可测 |
| `osp_aestronglyMeasurable_prod_norm_sq` | `(t,s) ↦ ‖U s - U t‖²` 关于乘积测度强可测 |
| `ospTimeMollify` | Bochner 卷积 `(ρ * U) t = ∫ s, ρ (t - s) • U s ds` |
| `ospTimeMollify_norm_sub_sq_le` | **点态范数压缩**（上式） |

## 四、为什么值域 `X` 不需要可测空间结构

`X` 上**没有** `MeasurableSpace` 实例（只有 `NormedAddCommGroup` + `NormedSpace ℝ`），
故全节只用 `AEStronglyMeasurable` + `QuasiMeasurePreserving`，不用 `Measurable`。
用到的 mathlib 事实是 `MeasureTheory.Measure.quasiMeasurePreserving_fst` / `_snd` 与
`MeasureTheory.AEStronglyMeasurable.comp_quasiMeasurePreserving`；
注意 `QuasiMeasurePreserving Prod.fst (μ.prod ν) μ` **不要求** `ν` 有限
（`map Prod.fst (μ.prod ν) = ν univ • μ ≪ μ` 恒成立）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal Pointwise

namespace LeanProject.PDE

namespace otherSpaces

-- `haveI` 与 `have` 的区分在纯证明中无意义（proof irrelevance），本文件一律用 `haveI`。
set_option linter.style.haveILetI false

/-! ## 一、乘积测度上的强可测性（第二步 Tonelli 的前置） -/

section ProdMeasurable

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
/-- **`(t, s) ↦ U s - U t` 关于 `volume.prod volume` 强可测**。

证明：`s ↦ U s` 沿 `Prod.snd` 拉回、`t ↦ U t` 沿 `Prod.fst` 拉回
（`AEStronglyMeasurable.comp_quasiMeasurePreserving`），差仍强可测。 -/
theorem osp_aestronglyMeasurable_prod_sub {U : ℝ → X}
    (hU : AEStronglyMeasurable U volume) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => U p.2 - U p.1) (volume.prod volume) :=
  (hU.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
    (hU.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)

omit [NormedSpace ℝ X] in
/-- **`(t, s) ↦ ‖U s - U t‖` 关于 `volume.prod volume` 强可测**。 -/
theorem osp_aestronglyMeasurable_prod_norm {U : ℝ → X}
    (hU : AEStronglyMeasurable U volume) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => ‖U p.2 - U p.1‖) (volume.prod volume) :=
  (osp_aestronglyMeasurable_prod_sub hU).norm

omit [NormedSpace ℝ X] in
/-- **`(t, s) ↦ ‖U s - U t‖²` 关于 `volume.prod volume` 强可测**
（第二步 Tonelli 直接使用的形式）。 -/
theorem osp_aestronglyMeasurable_prod_norm_sq {U : ℝ → X}
    (hU : AEStronglyMeasurable U volume) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => ‖U p.2 - U p.1‖ ^ 2) (volume.prod volume) :=
  (osp_aestronglyMeasurable_prod_norm hU).pow 2

end ProdMeasurable

/-! ## 二、时间磨光与点态范数压缩

本节的 `X` 额外要求 `CompleteSpace`：`AEStronglyMeasurable` 的常数函数版本
（`aestronglyMeasurable_const`）与 `Integrable.smul_const` 在 mathlib v4.36 中
要求它。磨光的实际取值空间 `V = H1ZeroSpace Ω` 与 `V*` 都是完备的，
故这一条不构成实质限制。 -/

section Mollify

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **时间磨光（`X` 值 Bochner 卷积）**：

`ospTimeMollify ρ U t = ∫ s, ρ (t - s) • U s ds`。

`U` 一般取 `L²(0,T;X)` 曲线的**零延拓** `ospTimeZeroExtend T U`
（`LpTimeDense.lean`），于是卷积在整个 `ℝ` 上做、边界效应由零延拓编码。
本定义不预设 `U` 的形状，也不预设 `ρ` 光滑（第 3 步求导时才需要 `ρ` 是 `C^∞`）。 -/
noncomputable def ospTimeMollify (ρ : ℝ → ℝ) (U : ℝ → X) : ℝ → X :=
  fun t => ∫ s, ρ (t - s) • U s ∂volume

variable {ρ : ℝ → ℝ} {U : ℝ → X} {r M : ℝ}

/-- **磨光的点态范数压缩**（Lions–Magenes 磨光第一步）。

设 `ρ` 是支在 `closedBall 0 r` 内、`∫ ρ = 1` 的非负概率密度，且 `0 ≤ ρ ≤ M`，
`U ∈ L²(ℝ;X)`。则对**每个** `t : ℝ`，

`‖(ρ * U) t - U t‖² ≤ ∫ s, ρ (t - s) ‖U s - U t‖² ds`。

证明：
1. `∫ s, ρ (t - s) • U t ds = (∫ s, ρ (t - s)) • U t = U t`
   （`integral_smul_const` + `integral_sub_left_eq_self` + `hρ1`）；
2. 故 `(ρ * U) t - U t = ∫ s, ρ (t - s) • (U s - U t) ds`（`smul_sub` + 线性性）；
3. 对该 Bochner 积分用 Minkowski（`mink_norm_integral_sq_le`）。

可积性全部由「`ρ` 有界 + 支在有限区间」+ `U ∈ L²` 得到：
在 `I = Icc (t-r) (t+r)` 上 `‖U‖`、`‖U‖²` 都对 `volume.restrict I` 可积
（有限测度上 `L² ⊆ L¹`；`‖U‖²` 用 `MemLp.integrable_norm_rpow`），
区间外用 `Set.indicator` 化归。 -/
theorem ospTimeMollify_norm_sub_sq_le {t : ℝ} (hr : 0 ≤ r)
    (hρ0 : ∀ h, 0 ≤ ρ h) (hρle : ∀ h, ρ h ≤ M) (hM0 : 0 ≤ M)
    (hρsupp : ∀ h : ℝ, r < |h| → ρ h = 0)
    (hρc : Continuous ρ) (hρ1 : ∫ h, ρ h ∂volume = 1)
    (hU : MemLp U 2 volume) :
    ‖ospTimeMollify ρ U t - U t‖ ^ 2 ≤
      ∫ s, ρ (t - s) * ‖U s - U t‖ ^ 2 ∂volume := by
  classical
  -- ### 记号与支撑
  set I : Set ℝ := Set.Icc (t - r) (t + r) with hIdef
  have hImeas : MeasurableSet I := measurableSet_Icc
  have hIfin : volume I < ∞ := hIdef ▸ isCompact_Icc.measure_lt_top
  have hIne : volume I ≠ ∞ := ne_of_lt hIfin
  -- `ρ (t - s) = 0` 在 `I` 外
  have hσzero : ∀ s, s ∉ I → ρ (t - s) = 0 := by
    intro s hs
    apply hρsupp
    rw [hIdef, Set.mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · rw [abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_neg (by linarith)]
      linarith
  -- `σ = fun s => ρ (t - s)` 连续
  have hσc : Continuous fun s : ℝ => ρ (t - s) :=
    hρc.comp (continuous_const.sub continuous_id)
  -- ### 局部 `L¹`、`L²` 事实
  have hL2I : MemLp U 2 (volume.restrict I) := hU.mono_measure Measure.restrict_le_self
  have hL1I : Integrable (fun s => ‖U s‖) (volume.restrict I) := by
    haveI : IsFiniteMeasure (volume.restrict I) := ⟨by simpa using hIfin⟩
    exact hL2I.norm.integrable (by norm_num)
  have hL2sqI : Integrable (fun s => ‖U s‖ ^ 2) (volume.restrict I) := by
    simpa using hL2I.integrable_norm_rpow (p := 2) (by simp) (by simp)
  have hconstI : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict I) := by
    haveI : IsFiniteMeasure (volume.restrict I) := ⟨by simpa using hIfin⟩
    exact integrable_const _
  -- ### `Integrable (fun s => ρ (t - s) • U s) volume`
  have hdom1 : Integrable (I.indicator (fun s => M * ‖U s‖)) volume :=
    (integrable_indicator_iff hImeas).mpr (hL1I.const_mul M)
  have hFint : Integrable (fun s => ρ (t - s) • U s) volume := by
    refine Integrable.mono' hdom1 (hσc.aestronglyMeasurable.smul hU.aestronglyMeasurable) ?_
    filter_upwards with s
    by_cases hs : s ∈ I
    · rw [Set.indicator_of_mem hs, norm_smul, Real.norm_of_nonneg (hρ0 _)]
      exact mul_le_mul_of_nonneg_right (hρle _) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hs, hσzero s hs, zero_smul, norm_zero]
  -- ### `Integrable (fun s => ρ (t - s) • U t) volume`
  have hFtint : Integrable (fun s => ρ (t - s) • U t) volume := by
    have hdom : Integrable (I.indicator (fun _ : ℝ => M * ‖U t‖)) volume := by
      refine (integrable_indicator_iff hImeas).mpr ?_
      exact integrableOn_const (C := M * ‖U t‖) hIne
    refine Integrable.mono' hdom
      (hσc.aestronglyMeasurable.smul aestronglyMeasurable_const) ?_
    filter_upwards with s
    by_cases hs : s ∈ I
    · rw [Set.indicator_of_mem hs, norm_smul, Real.norm_of_nonneg (hρ0 _)]
      exact mul_le_mul_of_nonneg_right (hρle _) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hs, hσzero s hs, zero_smul, norm_zero]
  -- ### `ρ` 本身可积（有界 + 支在 `Icc (-r) r`）
  have hρint : Integrable ρ volume := by
    have hdom0 : Integrable ((Set.Icc (-r) r).indicator (fun _ => M)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    refine Integrable.mono' hdom0 hρc.aestronglyMeasurable ?_
    filter_upwards with h
    rw [Real.norm_eq_abs, abs_of_nonneg (hρ0 h)]
    by_cases hh : h ∈ Set.Icc (-r) r
    · rw [Set.indicator_of_mem hh]
      exact hρle h
    · rw [Set.indicator_of_notMem hh]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hh
      rcases hh with hh | hh
      · rw [hρsupp h (by rw [abs_of_neg (by linarith)]; linarith)]
      · rw [hρsupp h (by rw [abs_of_pos (by linarith)]; linarith)]
  -- ### `σ` 可积、积分为 `1`
  have hσint : Integrable (fun s => ρ (t - s)) volume :=
    (integrable_comp_sub_left (μ := volume) (f := ρ) (g := t)).mpr hρint
  have hσ1 : ∫ s, ρ (t - s) ∂volume = 1 := by
    rw [integral_sub_left_eq_self ρ volume t, hρ1]
  have hFtval : ∫ s, ρ (t - s) • U t ∂volume = U t := by
    rw [integral_smul_const, hσ1, one_smul]
  -- ### `Integrable (fun s => ρ (t - s) • (U s - U t)) volume`
  have hSubint : Integrable (fun s => ρ (t - s) • (U s - U t)) volume := by
    have heq : (fun s => ρ (t - s) • (U s - U t)) =
        fun s => ρ (t - s) • U s - ρ (t - s) • U t := by
      funext s; rw [smul_sub]
    rw [heq]
    exact hFint.sub hFtint
  -- ### `Integrable (fun s => ρ (t - s) * ‖U s - U t‖ ^ 2) volume`
  have hG2 : Integrable (fun s => ρ (t - s) * ‖U s - U t‖ ^ 2) volume := by
    have hdom2 : Integrable
        (I.indicator (fun s => M * (2 * ‖U s‖ ^ 2 + 2 * ‖U t‖ ^ 2))) volume := by
      refine (integrable_indicator_iff hImeas).mpr ?_
      have h1 : Integrable (fun s => 2 * ‖U s‖ ^ 2) (volume.restrict I) :=
        hL2sqI.const_mul 2
      have h2 : Integrable (fun s : ℝ => 2 * ‖U t‖ ^ 2) (volume.restrict I) := by
        simpa only [mul_one] using hconstI.const_mul (2 * ‖U t‖ ^ 2)
      exact (h1.add h2).const_mul M
    have hmeas : AEStronglyMeasurable
        (fun s => ρ (t - s) * ‖U s - U t‖ ^ 2) volume :=
      hσc.aestronglyMeasurable.mul
        ((hU.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)
    refine Integrable.mono' hdom2 hmeas ?_
    filter_upwards with s
    by_cases hs : s ∈ I
    · rw [Set.indicator_of_mem hs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hρ0 _) (by positivity))]
      have h1 : ‖U s - U t‖ ^ 2 ≤ 2 * ‖U s‖ ^ 2 + 2 * ‖U t‖ ^ 2 := by
        have h2 : ‖U s - U t‖ ^ 2 ≤ (‖U s‖ + ‖U t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
        nlinarith [h2, sq_nonneg (‖U s‖ - ‖U t‖)]
      have h3 : (0 : ℝ) ≤ ‖U s - U t‖ ^ 2 := by positivity
      have h4 : (0 : ℝ) ≤ 2 * ‖U s‖ ^ 2 + 2 * ‖U t‖ ^ 2 := by positivity
      calc ρ (t - s) * ‖U s - U t‖ ^ 2 ≤ M * ‖U s - U t‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hρle _) h3
        _ ≤ M * (2 * ‖U s‖ ^ 2 + 2 * ‖U t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hM0
    · rw [Set.indicator_of_notMem hs, hσzero s hs, zero_mul, norm_zero]
  -- ### 线性性：`(ρ*U) t - U t = ∫ s, ρ (t-s) • (U s - U t)`
  have hlin : ∫ s, ρ (t - s) • (U s - U t) ∂volume = ospTimeMollify ρ U t - U t := by
    have heq : (fun s => ρ (t - s) • (U s - U t)) =
        fun s => ρ (t - s) • U s - ρ (t - s) • U t := by
      funext s; rw [smul_sub]
    rw [heq, integral_sub hFint hFtint, hFtval]
    rfl
  rw [← hlin]
  exact mink_norm_integral_sq_le (μ := volume) (ρ := fun s => ρ (t - s))
    (G := fun s => U s - U t) (Eventually.of_forall fun s => hρ0 (t - s))
    hσ1 hσint hSubint hG2

end Mollify

/-! ## 三、实例化到 `V = H^1_0(Ω)` -/

section H1ZeroInstantiation

variable {n : ℕ}

/-- **`V = H^1_0(Ω)` 值磨光的点态范数压缩**。

把 `ospTimeMollify_norm_sub_sq_le` 用到曲线
`U = ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s))`（`u ∈ L²(0,T;H^1_0(Ω))`）。
`U ∈ L²(ℝ;V)` 由 `osp_memLp_ospTimeZeroExtend_iff` 与
`h1z_memLpTime_h1zMkTime`（`LpValuedMeasurable.lean`，`V` 值强可测性）给出，
`V = H1ZeroSpace Ω` 的完备性由 `h1zSub_completeSpace` 提供。

这条就是 `moreCalculus` 磨光路线第一步在 `V` 上的**落地形式**：
右端只含**实值**函数 `s ↦ ‖U s - U t‖²`，故第二步的 Tonelli 可以在实值
Lebesgue 积分里做（乘积可测性由 `osp_aestronglyMeasurable_prod_norm_sq` 提供）。 -/
theorem h1z_mollify_norm_sub_sq_le {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u)
    {ρ : ℝ → ℝ} {r M t : ℝ} (hr : 0 ≤ r)
    (hρ0 : ∀ h, 0 ≤ ρ h) (hρle : ∀ h, ρ h ≤ M) (hM0 : 0 ≤ M)
    (hρsupp : ∀ h : ℝ, r < |h| → ρ h = 0)
    (hρc : Continuous ρ) (hρ1 : ∫ h, ρ h ∂volume = 1) :
    ‖ospTimeMollify ρ (ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s))) t -
        ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)) t‖ ^ 2 ≤
      ∫ s, ρ (t - s) * ‖ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)) s -
        ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)) t‖ ^ 2 ∂volume :=
  ospTimeMollify_norm_sub_sq_le (X := H1ZeroSpace Ω) hr hρ0 hρle hM0 hρsupp hρc hρ1
    (osp_memLp_ospTimeZeroExtend_iff.mpr (h1z_memLpTime_h1zMkTime hu))

end H1ZeroInstantiation

end otherSpaces

end LeanProject.PDE
