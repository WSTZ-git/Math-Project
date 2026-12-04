import MathNote.PDE.TimeCalculus.MollifyTime

/-!
# 时间磨光在 `L²(0,T;V)` 中的收敛（Evans §5.9 `moreCalculus` 磨光第二步）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更多微积分` 的证明）。

## 一、本节在磨光路线中的位置

`MollifyTime.lean` 已交付**点态范数压缩**

`‖(ρ*U) t - U t‖² ≤ ∫ s, ρ (t - s) ‖U s - U t‖² ds`（磨光第一步）。

本节把它对 `t` 积分，完成磨光第二步：

`∫⁻ t ‖(ρ*U) t - U t‖ₑ² ≤ ∫⁻ u, ofReal(ρ u) * ∫⁻ s ‖U s - U (s+u)‖ₑ²`，

再由平移连续性（`LpTimeDense.osp_tendsto_eLpNorm_sub_translation`）取 `r → 0`，
得 `∫⁻ t ‖(ρ_r*U) t - U t‖ₑ² → 0`（`r` 为核的支半径）。

## 二、证明的四步

1. **`ofReal` 与实积分互换**：对每个 `t`，实值非负函数
   `s ↦ ρ (t-s) ‖U s - U t‖²` 可积（核有界 + 支在有限区间 + `U ∈ L²`），
   故 `ofReal (∫ s, ...) = ∫⁻ s, ofReal (...)`（`ofReal_integral_eq_lintegral_ofReal`）；
2. **Tonelli**：`∫⁻ t ∫⁻ s` 换成乘积测度 `volume.prod volume` 上的积分；
3. **剪切换元** `(t, s) ↦ (t - s, s)` 是保测变换
   （`measurePreserving_sub_prod`），把 `ρ (t-s)` 化成 `ρ u`，
   `‖U s - U t‖` 化成 `‖U s - U (s+u)‖`；
4. **`u` 的积分为 `ρ` 的积分**：`∫⁻ s, ‖U s - U (s+u)‖ₑ²` 与 `u` 无关，
   提出后用 `∫ ρ = 1` 与 `r → 0` 时 `G u → 0`（平移连续性）收尾。

值域 `X` 仍**不需要**可测空间结构：全程只用 `AEStronglyMeasurable`
与实值 `‖·‖`；`‖·‖ₑ` 只在 `ℝ≥0∞` 层面出现。
-/

open MeasureTheory Filter
open scoped Topology ENNReal Pointwise

namespace LeanProject.PDE

namespace otherSpaces

set_option linter.style.haveILetI false

-- 乘积测度上的 Tonelli 与剪切换元涉及大量 `ℝ≥0∞` 与 `ofReal` 的重写。
set_option maxHeartbeats 1000000

/-! ## 一、两个可积性引理 -/

section Integrability

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **磨光核可积**：`ρ ≥ 0`、`ρ ≤ M`、`ρ` 在 `closedBall 0 r` 外为 `0`、`ρ` 连续，
则 `ρ` 关于 `volume` 可积。

证明：`ρ` 被 `Icc (-r) r` 上的常值 `M` 控制，后者可积（区间体积有限）。 -/
theorem osp_integrable_of_bounded_support {ρ : ℝ → ℝ} {r M : ℝ} (hr : 0 ≤ r)
    (hρ0 : ∀ h, 0 ≤ ρ h) (hρle : ∀ h, ρ h ≤ M)
    (hρsupp : ∀ h : ℝ, r < |h| → ρ h = 0) (hρc : Continuous ρ) :
    Integrable ρ volume := by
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

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- **磨光的加权核可积**：`s ↦ ρ (t - s) * ‖U s - U t‖²` 关于 `volume` 可积。

这是把点态压缩对 `t` 积分（并与 `ofReal` 的 `lintegral` 互换）的前提。
控制函数取 `I = Icc (t-r) (t+r)` 上的
`M * (2‖U s‖² + 2‖U t‖²)`：区间外 `ρ (t-s) = 0`，区间内用
`‖U s - U t‖² ≤ 2‖U s‖² + 2‖U t‖²`，并对有限测度 `volume.restrict I` 用
`L² ⊆ L¹`。 -/
theorem osp_integrable_mollify_kernel_sq {ρ : ℝ → ℝ} {U : ℝ → X} {r M t : ℝ}
    (hr : 0 ≤ r) (hρ0 : ∀ h, 0 ≤ ρ h) (hρle : ∀ h, ρ h ≤ M) (hM0 : 0 ≤ M)
    (hρsupp : ∀ h : ℝ, r < |h| → ρ h = 0) (hρc : Continuous ρ)
    (hU : MemLp U 2 volume) :
    Integrable (fun s => ρ (t - s) * ‖U s - U t‖ ^ 2) volume := by
  classical
  set I : Set ℝ := Set.Icc (t - r) (t + r) with hIdef
  have hImeas : MeasurableSet I := measurableSet_Icc
  have hIfin : volume I < ∞ := hIdef ▸ isCompact_Icc.measure_lt_top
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
  -- 局部 `L²`、`L¹` 事实
  have hL2I : MemLp U 2 (volume.restrict I) := hU.mono_measure Measure.restrict_le_self
  have hL2sqI : Integrable (fun s => ‖U s‖ ^ 2) (volume.restrict I) := by
    simpa using hL2I.integrable_norm_rpow (p := 2) (by simp) (by simp)
  have hconstI : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict I) := by
    haveI : IsFiniteMeasure (volume.restrict I) := ⟨by simpa using hIfin⟩
    exact integrable_const _
  -- 控制函数
  have hdom2 : Integrable
      (I.indicator (fun s => M * (2 * ‖U s‖ ^ 2 + 2 * ‖U t‖ ^ 2))) volume := by
    refine (integrable_indicator_iff hImeas).mpr ?_
    have h1 : Integrable (fun s => 2 * ‖U s‖ ^ 2) (volume.restrict I) :=
      hL2sqI.const_mul 2
    have h2 : Integrable (fun s : ℝ => 2 * ‖U t‖ ^ 2) (volume.restrict I) := by
      simpa only [mul_one] using hconstI.const_mul (2 * ‖U t‖ ^ 2)
    exact (h1.add h2).const_mul M
  -- 被积函数的强可测性
  have hmeas : AEStronglyMeasurable (fun s => ρ (t - s) * ‖U s - U t‖ ^ 2) volume :=
    ((hρc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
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

end Integrability


/-! ## 二、磨光的 `L²` 压缩（积分形式） -/

section L2Contraction

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **磨光的 `L²` 压缩（积分形式）**（Lions–Magenes 磨光第二步的解析部分）。

`∫⁻ t ‖(ρ*U) t - U t‖ₑ² ≤ ∫⁻ u, ofReal(ρ u) * ∫⁻ s ‖U s - U (u+s)‖ₑ²`。

证明链：
1. 点态压缩（`ospTimeMollify_norm_sub_sq_le`）后对 `t` 取 `∫⁻`；
2. `ofReal (∫ s, ...) = ∫⁻ s, ofReal (...)`（`ofReal_integral_eq_lintegral_ofReal`
   与 `osp_integrable_mollify_kernel_sq`）；
3. `ofReal (ρ * ‖·‖²) = ofReal ρ * ‖·‖ₑ²`（`ENNReal.ofReal_mul`、`ofReal_pow`）；
4. Tonelli（`lintegral_prod`）；
5. 剪切换元 `(u, s) ↦ (u + s, s)`（`measurePreserving_add_prod`），
   把 `ρ (t-s)` 变成 `ρ u`、`‖U s - U t‖` 变成 `‖U s - U (u+s)‖`；
6. 换回累次积分并提出 `ofReal (ρ u)`（`lintegral_const_mul''`）。 -/
theorem osp_lintegral_eNorm_sq_mollify_le {ρ : ℝ → ℝ} {U : ℝ → X} {r M : ℝ}
    (hr : 0 ≤ r) (hρ0 : ∀ h, 0 ≤ ρ h) (hρle : ∀ h, ρ h ≤ M) (hM0 : 0 ≤ M)
    (hρsupp : ∀ h : ℝ, r < |h| → ρ h = 0) (hρc : Continuous ρ)
    (hρ1 : ∫ h, ρ h ∂volume = 1) (hU : MemLp U 2 volume) :
    ∫⁻ t, ‖ospTimeMollify ρ U t - U t‖ₑ ^ 2 ∂volume ≤
      ∫⁻ u, ENNReal.ofReal (ρ u) * (∫⁻ s, ‖U s - U (u + s)‖ₑ ^ 2 ∂volume) ∂volume := by
  classical
  -- ### 点态压缩
  have hpoint : ∀ t, ‖ospTimeMollify ρ U t - U t‖ ^ 2 ≤
      ∫ s, ρ (t - s) * ‖U s - U t‖ ^ 2 ∂volume :=
    fun t => ospTimeMollify_norm_sub_sq_le (X := X) hr hρ0 hρle hM0 hρsupp hρc hρ1 hU
  -- ### `‖·‖ₑ² = ofReal (‖·‖²)`
  have hsq : ∀ t, ‖ospTimeMollify ρ U t - U t‖ₑ ^ 2 =
      ENNReal.ofReal (‖ospTimeMollify ρ U t - U t‖ ^ 2) := by
    intro t
    rw [osp_eNorm_eq_ofReal, ← ENNReal.ofReal_pow (norm_nonneg _)]
  -- ### 第一步：逐点压缩后取 `∫⁻`
  have hstep1 : ∫⁻ t, ‖ospTimeMollify ρ U t - U t‖ₑ ^ 2 ∂volume ≤
      ∫⁻ t, ENNReal.ofReal (∫ s, ρ (t - s) * ‖U s - U t‖ ^ 2 ∂volume) ∂volume := by
    refine lintegral_mono (fun t => ?_)
    rw [hsq t]
    exact ENNReal.ofReal_le_ofReal (hpoint t)
  -- ### 第二步：`ofReal` 与实积分互换
  have hstep2 : ∫⁻ t, ENNReal.ofReal (∫ s, ρ (t - s) * ‖U s - U t‖ ^ 2 ∂volume) ∂volume
      = ∫⁻ t, ∫⁻ s, ENNReal.ofReal (ρ (t - s) * ‖U s - U t‖ ^ 2) ∂volume ∂volume := by
    refine lintegral_congr (fun t => ?_)
    exact (ofReal_integral_eq_lintegral_ofReal
      (osp_integrable_mollify_kernel_sq (X := X) hr hρ0 hρle hM0 hρsupp hρc hU)
      (Eventually.of_forall (fun s => mul_nonneg (hρ0 _) (by positivity))))
  -- ### 第三步：拆成 `ofReal ρ * ‖·‖ₑ²`
  have hstep3 : ∫⁻ t, ∫⁻ s, ENNReal.ofReal (ρ (t - s) * ‖U s - U t‖ ^ 2) ∂volume ∂volume
      = ∫⁻ t, ∫⁻ s, ENNReal.ofReal (ρ (t - s)) * ‖U s - U t‖ₑ ^ 2 ∂volume ∂volume := by
    refine lintegral_congr (fun t => lintegral_congr (fun s => ?_))
    rw [ENNReal.ofReal_mul (hρ0 _), osp_eNorm_eq_ofReal,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
  -- ### 乘积测度上的可测性
  have hnorm_prod : AEMeasurable (fun q : ℝ × ℝ => ‖U q.2 - U q.1‖ₑ ^ 2)
      (volume.prod volume) := by
    have h0 : AEMeasurable (fun q : ℝ × ℝ => ‖U q.2 - U q.1‖ ^ 2)
        (volume.prod volume) :=
      (osp_aestronglyMeasurable_prod_norm_sq hU.aestronglyMeasurable).aemeasurable
    have h1 : AEMeasurable (fun q : ℝ × ℝ => ENNReal.ofReal (‖U q.2 - U q.1‖ ^ 2))
        (volume.prod volume) := h0.ennreal_ofReal
    have hEq : (fun q : ℝ × ℝ => ‖U q.2 - U q.1‖ₑ ^ 2) =
        fun q : ℝ × ℝ => ENNReal.ofReal (‖U q.2 - U q.1‖ ^ 2) := by
      funext q
      rw [osp_eNorm_eq_ofReal, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact hEq ▸ h1
  have hmeas1 : AEMeasurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (ρ (p.1 - p.2)) * ‖U p.2 - U p.1‖ₑ ^ 2) (volume.prod volume) := by
    have hc : Continuous (fun p : ℝ × ℝ => ENNReal.ofReal (ρ (p.1 - p.2))) :=
      ENNReal.continuous_ofReal.comp (hρc.comp (continuous_fst.sub continuous_snd))
    exact hc.aemeasurable.mul hnorm_prod
  -- ### 第四步：Tonelli
  have hstep4 : ∫⁻ t, ∫⁻ s, ENNReal.ofReal (ρ (t - s)) * ‖U s - U t‖ₑ ^ 2 ∂volume ∂volume
      = ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal (ρ (p.1 - p.2)) * ‖U p.2 - U p.1‖ₑ ^ 2 ∂(volume.prod volume) :=
    (lintegral_prod (fun p : ℝ × ℝ =>
      ENNReal.ofReal (ρ (p.1 - p.2)) * ‖U p.2 - U p.1‖ₑ ^ 2) hmeas1).symm
  -- ### 第五步：剪切换元 `(u, s) ↦ (u + s, s)`
  have hmeas2 : AEMeasurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (ρ p.1) * ‖U p.2 - U (p.1 + p.2)‖ₑ ^ 2) (volume.prod volume) := by
    have hc : Continuous (fun p : ℝ × ℝ => ENNReal.ofReal (ρ p.1)) :=
      ENNReal.continuous_ofReal.comp (hρc.comp continuous_fst)
    have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + p.2, p.2))
        (volume.prod volume) (volume.prod volume) := measurePreserving_add_prod volume volume
    have hn : AEMeasurable (fun p : ℝ × ℝ => ‖U p.2 - U (p.1 + p.2)‖ₑ ^ 2)
        (volume.prod volume) := by
      have h := hnorm_prod.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
      simpa only [Function.comp_def] using h
    exact hc.aemeasurable.mul hn
  have hstep5 : ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (ρ (p.1 - p.2)) * ‖U p.2 - U p.1‖ₑ ^ 2 ∂(volume.prod volume)
      = ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal (ρ p.1) * ‖U p.2 - U (p.1 + p.2)‖ₑ ^ 2 ∂(volume.prod volume) := by
    have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + p.2, p.2))
        (volume.prod volume) (volume.prod volume) := measurePreserving_add_prod volume volume
    have hF' : AEMeasurable (fun q : ℝ × ℝ =>
        ENNReal.ofReal (ρ (q.1 - q.2)) * ‖U q.2 - U q.1‖ₑ ^ 2)
        (Measure.map (fun p : ℝ × ℝ => (p.1 + p.2, p.2)) (volume.prod volume)) := by
      rwa [hmp.map_eq]
    have hmap := lintegral_map' (μ := volume.prod volume)
      (f := fun q : ℝ × ℝ => ENNReal.ofReal (ρ (q.1 - q.2)) * ‖U q.2 - U q.1‖ₑ ^ 2)
      (g := fun p : ℝ × ℝ => (p.1 + p.2, p.2)) hF' hmp.aemeasurable
    rw [hmp.map_eq] at hmap
    rw [hmap]
    refine lintegral_congr (fun p => ?_)
    have hsub : (p.1 + p.2) - p.2 = p.1 := by ring
    rw [hsub]
  -- ### 第六步：换回累次积分，提出常数
  have hGmeas : ∀ u : ℝ, AEMeasurable (fun s : ℝ => ‖U s - U (u + s)‖ₑ ^ 2) volume := by
    intro u
    have hshift : AEStronglyMeasurable (fun s : ℝ => U (u + s)) volume :=
      hU.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_add_left volume u).quasiMeasurePreserving
    have h0 : AEStronglyMeasurable (fun s : ℝ => ‖U s - U (u + s)‖ ^ 2) volume :=
      (hU.aestronglyMeasurable.sub hshift).norm.pow 2
    have h1 : AEMeasurable (fun s : ℝ => ENNReal.ofReal (‖U s - U (u + s)‖ ^ 2)) volume :=
      h0.aemeasurable.ennreal_ofReal
    have hEq : (fun s : ℝ => ‖U s - U (u + s)‖ₑ ^ 2) =
        fun s : ℝ => ENNReal.ofReal (‖U s - U (u + s)‖ ^ 2) := by
      funext s
      rw [osp_eNorm_eq_ofReal, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact hEq ▸ h1
  have hstep6 : ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (ρ p.1) * ‖U p.2 - U (p.1 + p.2)‖ₑ ^ 2 ∂(volume.prod volume)
      = ∫⁻ u, ENNReal.ofReal (ρ u) * (∫⁻ s, ‖U s - U (u + s)‖ₑ ^ 2 ∂volume) ∂volume := by
    rw [lintegral_prod (fun p : ℝ × ℝ =>
      ENNReal.ofReal (ρ p.1) * ‖U p.2 - U (p.1 + p.2)‖ₑ ^ 2) hmeas2]
    refine lintegral_congr (fun u => ?_)
    rw [lintegral_const_mul'' (ENNReal.ofReal (ρ u)) (hGmeas u)]
  calc ∫⁻ t, ‖ospTimeMollify ρ U t - U t‖ₑ ^ 2 ∂volume
      ≤ ∫⁻ t, ENNReal.ofReal (∫ s, ρ (t - s) * ‖U s - U t‖ ^ 2 ∂volume) ∂volume := hstep1
    _ = ∫⁻ t, ∫⁻ s, ENNReal.ofReal (ρ (t - s) * ‖U s - U t‖ ^ 2) ∂volume ∂volume := hstep2
    _ = ∫⁻ t, ∫⁻ s, ENNReal.ofReal (ρ (t - s)) * ‖U s - U t‖ₑ ^ 2 ∂volume ∂volume :=
        hstep3
    _ = ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal (ρ (p.1 - p.2)) * ‖U p.2 - U p.1‖ₑ ^ 2 ∂(volume.prod volume) :=
        hstep4
    _ = ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal (ρ p.1) * ‖U p.2 - U (p.1 + p.2)‖ₑ ^ 2 ∂(volume.prod volume) :=
        hstep5
    _ = ∫⁻ u, ENNReal.ofReal (ρ u) * (∫⁻ s, ‖U s - U (u + s)‖ₑ ^ 2 ∂volume) ∂volume :=
        hstep6

end L2Contraction


/-! ## 三、磨光在 `∫⁻ ‖·‖ₑ²` 意义下收敛 -/

section Convergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- `‖x - y‖ₑ = ‖y - x‖ₑ`。 -/
theorem osp_eNorm_sub_rev (x y : X) : ‖x - y‖ₑ = ‖y - x‖ₑ := by
  rw [osp_eNorm_eq_ofReal, osp_eNorm_eq_ofReal, norm_sub_rev]

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- **平移差的 `∫⁻ ‖·‖ₑ²` 就是 `eLpNorm` 的平方**。 -/
theorem osp_lintegral_eNorm_sq_sub_shift {U : ℝ → X} (hU : MemLp U 2 volume) (u : ℝ) :
    ∫⁻ s, ‖U s - U (u + s)‖ₑ ^ 2 ∂volume =
      eLpNorm (fun s => U (s + u) - U s) 2 volume ^ 2 := by
  have hae : AEStronglyMeasurable (fun s : ℝ => U (s + u) - U s) volume := by
    have hshift : AEStronglyMeasurable (fun s : ℝ => U (s + u)) volume :=
      hU.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_add_right volume u).quasiMeasurePreserving
    exact hshift.sub hU.aestronglyMeasurable
  have hkey : eLpNorm (fun s : ℝ => U (s + u) - U s) 2 volume ^ 2
      = ∫⁻ x, ‖U (x + u) - U x‖ₑ ^ 2 ∂volume := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hae
    simpa using h
  rw [hkey]
  refine lintegral_congr (fun s => ?_)
  rw [show u + s = s + u from add_comm u s, osp_eNorm_sub_rev]

/-- **磨光的 `L²` 收敛**（`∫⁻ ‖·‖ₑ²` 形式）。

设 `ρ r`（`r > 0`）是支半径 `r` 的非负连续概率密度，`U ∈ L²(ℝ;X)`，则
`∫⁻ t ‖(ρ r * U) t - U t‖ₑ² → 0`（`r ↓ 0`）。

证明：第二节的压缩把它化为 `∫⁻ u, ofReal(ρ r u) G u`，其中
`G u = ∫⁻ s ‖U s - U (u+s)‖ₑ²`；由平移连续性 `G u → 0`（`u → 0`），
故对任意 `a > 0` 有 `|u| < δ ⇒ G u ≤ a`。取 `r < δ`：支集内 `G u ≤ a`、
支集外 `ρ r u = 0`，于是积分 `≤ a ∫ ofReal(ρ r) = a·1 = a`。 -/
theorem osp_tendsto_lintegral_eNorm_sq_mollify {ρ : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    (hρ0 : ∀ r, 0 < r → ∀ h, 0 ≤ ρ r h)
    (hρle : ∀ r, 0 < r → ∀ h, ρ r h ≤ M r)
    (hM0 : ∀ r, 0 < r → 0 ≤ M r)
    (hρsupp : ∀ r, 0 < r → ∀ h : ℝ, r < |h| → ρ r h = 0)
    (hρc : ∀ r, 0 < r → Continuous (ρ r))
    (hρ1 : ∀ r, 0 < r → ∫ h, ρ r h ∂volume = 1)
    {U : ℝ → X} (hU : MemLp U 2 volume) :
    Tendsto (fun r : ℝ => ∫⁻ t, ‖ospTimeMollify (ρ r) U t - U t‖ₑ ^ 2 ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  -- ### 平移差的平方积分趋于 `0`
  have hG : Tendsto (fun u : ℝ => ∫⁻ s, ‖U s - U (u + s)‖ₑ ^ 2 ∂volume) (𝓝 0) (𝓝 0) := by
    have htrans : Tendsto (fun h : ℝ => eLpNorm (fun t => U (t - h) - U t) 2 volume)
        (𝓝 0) (𝓝 0) := osp_tendsto_eLpNorm_sub_translation (X := X) hU
    have hneg : Tendsto (fun u : ℝ => eLpNorm (fun s => U (s + u) - U s) 2 volume)
        (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => eLpNorm (fun t => U (t - -u) - U t) 2 volume)
          (𝓝 0) (𝓝 0) :=
        htrans.comp (by simpa using continuous_neg.tendsto (0 : ℝ))
      simpa only [sub_neg_eq_add] using h1
    have hsq : Tendsto (fun u : ℝ =>
        eLpNorm (fun s => U (s + u) - U s) 2 volume *
          eLpNorm (fun s => U (s + u) - U s) 2 volume) (𝓝 0) (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro a ha
      have h1 : ∀ᶠ u : ℝ in 𝓝 (0 : ℝ),
          eLpNorm (fun s => U (s + u) - U s) 2 volume ≤ min 1 a :=
        (ENNReal.tendsto_nhds_zero.mp hneg) (min 1 a) (lt_min one_pos ha)
      filter_upwards [h1] with u hu
      calc eLpNorm (fun s => U (s + u) - U s) 2 volume *
            eLpNorm (fun s => U (s + u) - U s) 2 volume
          ≤ 1 * eLpNorm (fun s => U (s + u) - U s) 2 volume :=
            mul_le_mul' (le_trans hu (min_le_left _ _)) le_rfl
        _ = eLpNorm (fun s => U (s + u) - U s) 2 volume := one_mul _
        _ ≤ a := le_trans hu (min_le_right _ _)
    refine hsq.congr' (Eventually.of_forall (fun u => ?_))
    rw [← pow_two]
    exact (osp_lintegral_eNorm_sq_sub_shift (X := X) hU u).symm
  -- ### 对任意 `a > 0`，取 `δ` 使 `|u| < δ ⇒ G u ≤ a`
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  have hGevent : ∀ᶠ u : ℝ in 𝓝 (0 : ℝ),
      (∫⁻ s, ‖U s - U (u + s)‖ₑ ^ 2 ∂volume) ≤ a :=
    (ENNReal.tendsto_nhds_zero.mp hG) a ha
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hGevent
  -- ### 支半径 `r < δ` 时压缩到 `a`
  have hbound : ∀ r : ℝ, 0 < r → r < δ →
      ∫⁻ t, ‖ospTimeMollify (ρ r) U t - U t‖ₑ ^ 2 ∂volume ≤ a := by
    intro r hr hrd
    refine (osp_lintegral_eNorm_sq_mollify_le (X := X) hr.le (hρ0 r hr) (hρle r hr)
      (hM0 r hr) (hρsupp r hr) (hρc r hr) (hρ1 r hr) hU).trans ?_
    have hpt : ∀ u : ℝ, ENNReal.ofReal (ρ r u) *
        (∫⁻ s, ‖U s - U (u + s)‖ₑ ^ 2 ∂volume) ≤ ENNReal.ofReal (ρ r u) * a := by
      intro u
      by_cases hu : |u| ≤ r
      · have h1 : (∫⁻ s, ‖U s - U (u + s)‖ₑ ^ 2 ∂volume) ≤ a :=
          hδ (by rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt hu hrd)
        gcongr
      · have hz : ρ r u = 0 := by
          apply hρsupp r hr u
          rw [not_le] at hu
          exact hu
        rw [hz, ENNReal.ofReal_zero, zero_mul, zero_mul]
    calc ∫⁻ u, ENNReal.ofReal (ρ r u) * (∫⁻ s, ‖U s - U (u + s)‖ₑ ^ 2 ∂volume) ∂volume
        ≤ ∫⁻ u, ENNReal.ofReal (ρ r u) * a ∂volume := lintegral_mono hpt
      _ = (∫⁻ u, ENNReal.ofReal (ρ r u) ∂volume) * a := by
          rw [lintegral_mul_const'' a (hρc r hr).aemeasurable.ennreal_ofReal]
      _ = ENNReal.ofReal (∫ u, ρ r u ∂volume) * a := by
          rw [ofReal_integral_eq_lintegral_ofReal
            (osp_integrable_of_bounded_support hr.le (hρ0 r hr) (hρle r hr)
              (hρsupp r hr) (hρc r hr))
            (Eventually.of_forall (hρ0 r hr))]
      _ = a := by rw [hρ1 r hr, ENNReal.ofReal_one, one_mul]
  filter_upwards [Ioo_mem_nhdsGT hδ0] with r hr
  exact hbound r hr.1 hr.2

end Convergence


/-! ## 四、实例化到 `V = H^1_0(Ω)` -/

section H1ZeroInstantiation

variable {n : ℕ}

/-- **`V` 值磨光曲线**：`U_ε = ρ * U`，其中 `U = ospTimeZeroExtend T (h1zMkTime ∘ u)`
是 `u ∈ L²(0,T;V)` 的零延拓。

这是 `moreCalculus` 证明中在 `V` 里磨光的对象：
`ospTimeMollify (ρ ε) (ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)))`。 -/
noncomputable def h1zMollifyTime {Ω : Set (EuclideanSpace ℝ (Fin n))} (T : ℝ)
    (ρ : ℝ → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ → H1ZeroSpace Ω :=
  ospTimeMollify ρ (ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)))

/-- `h1zMollifyTime` 的展开式（定义层）。 -/
theorem h1zMollifyTime_apply {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {ρ : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} :
    h1zMollifyTime (n := n) T ρ u t =
      ∫ s, ρ (t - s) • ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)) s ∂volume :=
  rfl

/-- **`V` 值磨光的 `L²` 收敛（`∫⁻ ‖·‖ₑ²` 形式，全 `ℝ` 上）**。

`hu : MemL2H1ZeroTime` 给出 `U ∈ L²(ℝ;V)`（`h1z_memLpTime_h1zMkTime` +
`osp_memLp_ospTimeZeroExtend_iff`），故第二节、第三节的抽象结果直接落地。 -/
theorem h1z_tendsto_lintegral_eNorm_sq_mollify {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u)
    {ρ : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    (hρ0 : ∀ r, 0 < r → ∀ h, 0 ≤ ρ r h)
    (hρle : ∀ r, 0 < r → ∀ h, ρ r h ≤ M r)
    (hM0 : ∀ r, 0 < r → 0 ≤ M r)
    (hρsupp : ∀ r, 0 < r → ∀ h : ℝ, r < |h| → ρ r h = 0)
    (hρc : ∀ r, 0 < r → Continuous (ρ r))
    (hρ1 : ∀ r, 0 < r → ∫ h, ρ r h ∂volume = 1) :
    Tendsto (fun r : ℝ => ∫⁻ t,
        ‖h1zMollifyTime (n := n) T (ρ r) u t -
          ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)) t‖ₑ ^ 2 ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  osp_tendsto_lintegral_eNorm_sq_mollify (X := H1ZeroSpace Ω) hρ0 hρle hM0 hρsupp hρc hρ1
    (osp_memLp_ospTimeZeroExtend_iff.mpr (h1z_memLpTime_h1zMkTime hu))

/-- **限制到 `(0,T)` 的 `∫⁻ ‖·‖ₑ²` 收敛**（`L²(0,T;V)` 中磨光逼近的实际形式）。

由全 `ℝ` 上的收敛与 `∫⁻ in s ≤ ∫⁻` 的单调性（夹逼）得到。 -/
theorem h1z_tendsto_lintegral_eNorm_sq_mollify_restrict
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u)
    {ρ : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    (hρ0 : ∀ r, 0 < r → ∀ h, 0 ≤ ρ r h)
    (hρle : ∀ r, 0 < r → ∀ h, ρ r h ≤ M r)
    (hM0 : ∀ r, 0 < r → 0 ≤ M r)
    (hρsupp : ∀ r, 0 < r → ∀ h : ℝ, r < |h| → ρ r h = 0)
    (hρc : ∀ r, 0 < r → Continuous (ρ r))
    (hρ1 : ∀ r, 0 < r → ∫ h, ρ r h ∂volume = 1) :
    Tendsto (fun r : ℝ => ∫⁻ t in Set.Ioo (0 : ℝ) T,
        ‖h1zMollifyTime (n := n) T (ρ r) u t -
          ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)) t‖ₑ ^ 2 ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h1z_tendsto_lintegral_eNorm_sq_mollify hu hρ0 hρle hM0 hρsupp hρc hρ1)
    (fun r => zero_le) (fun r => ?_)
  exact setLIntegral_le_lintegral _ _

end H1ZeroInstantiation


/-! ## 五、具体磨光核：`ContDiffBump.normed`

第二节、第三节的抽象收敛定理以「核族」为参数。本节用 mathlib 的
`ContDiffBump` 造出具体核族：

`ospKernel ε = (ospBump ε).normed volume`，其中 `ospBump ε : ContDiffBump (0 : ℝ)`
取半径 `rIn = ε/2`、`rOut = ε`（`ε > 0` 时）。于是

* `0 ≤ ospKernel ε`、`Continuous (ospKernel ε)`、`ContDiff ℝ (↑(⊤ : ℕ∞)) (ospKernel ε)`；
* `∫ h, ospKernel ε h = 1`；
* `ε < |h| ⇒ ospKernel ε h = 0`（支半径 `ε`）；
* `ospKernel ε h ≤ (∫ x, ospBump ε x)⁻¹`（一致界）。

这正好满足第二节、第三节抽象定理对核族的全部要求，故磨光的 `L²` 收敛对
这一具体核族成立。`ContDiff ℝ (↑(⊤ : ℕ∞))` 这一条在本节暂时用不到，它是第四步
（`(ρ*U)' = ρ*F`，在积分号下求导）的前提。
-/

section BumpKernel

/-- **半径 `ε` 的标准磨光核的「壳」**：`ε > 0` 时取 `rIn = ε/2`、`rOut = ε`，
`ε ≤ 0` 时取 `default`（此时无任何性质要求）。 -/
noncomputable def ospBump (ε : ℝ) : ContDiffBump (0 : ℝ) :=
  if h : 0 < ε then ⟨ε / 2, ε, by linarith, by linarith⟩ else default

/-- `ε > 0` 时 `ospBump ε` 就是半径 `ε` 的壳。 -/
theorem ospBump_apply_pos {ε : ℝ} (hε : 0 < ε) :
    ospBump ε = ⟨ε / 2, ε, by linarith, by linarith⟩ :=
  dite_eq_left hε

/-- `ospBump ε` 的外半径是 `ε`。 -/
theorem ospBump_rOut {ε : ℝ} (hε : 0 < ε) : (ospBump ε).rOut = ε := by
  rw [ospBump_apply_pos hε]

/-- **标准磨光核** `ρ_ε = (ospBump ε).normed volume`：非负、连续、`C^∞`、
积分为 `1`、支半径 `ε`。 -/
noncomputable def ospKernel (ε : ℝ) : ℝ → ℝ := (ospBump ε).normed volume

/-- `ospKernel` 的定义展开。 -/
theorem ospKernel_def (ε : ℝ) (h : ℝ) :
    ospKernel ε h = (ospBump ε) h / ∫ x, (ospBump ε) x ∂volume :=
  rfl

/-- 磨光核非负。 -/
theorem ospKernel_nonneg (ε : ℝ) (h : ℝ) : 0 ≤ ospKernel ε h :=
  (ospBump ε).nonneg_normed h

/-- 磨光核连续。 -/
theorem ospKernel_continuous (ε : ℝ) : Continuous (ospKernel ε) :=
  (ospBump ε).continuous_normed

/-- 磨光核是 `C^∞`（第四步在积分号下求导用）。 -/
theorem ospKernel_contDiff (ε : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (ospKernel ε) :=
  (ospBump ε).contDiff_normed (μ := volume)

/-- 磨光核的积分是 `1`。 -/
theorem ospKernel_integral (ε : ℝ) : ∫ h, ospKernel ε h ∂volume = 1 :=
  (ospBump ε).integral_normed

/-- 磨光核的支半径是 `ε`：`ε < |h|` 时 `ospKernel ε h = 0`。 -/
theorem ospKernel_eq_zero_of_rOut_lt {ε : ℝ} (hε : 0 < ε) {h : ℝ} (hh : ε < |h|) :
    ospKernel ε h = 0 := by
  have hz : (ospBump ε) h = 0 := by
    refine (ospBump ε).zero_of_le_dist ?_
    rw [ospBump_rOut hε, Real.dist_eq, sub_zero]
    exact hh.le
  rw [ospKernel, ContDiffBump.normed_def, hz, zero_div]

/-- 磨光核的一致界：`ospKernel ε h ≤ (∫ x, ospBump ε x)⁻¹`。 -/
theorem ospKernel_le {ε : ℝ} (h : ℝ) :
    ospKernel ε h ≤ (∫ x, (ospBump ε) x ∂volume)⁻¹ := by
  have hI : 0 ≤ (∫ x, (ospBump ε) x ∂volume)⁻¹ :=
    inv_nonneg.mpr (ospBump ε).integral_pos.le
  rw [ospKernel_def, div_eq_mul_inv]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (ospBump ε).le_one hI

/-- 界的非负性。 -/
theorem ospBump_integral_nonneg (ε : ℝ) : 0 ≤ (∫ x, (ospBump ε) x ∂volume)⁻¹ :=
  inv_nonneg.mpr (ospBump ε).integral_pos.le

/-- **具体核族的磨光 `L²` 收敛**（`∫⁻ ‖·‖ₑ²`，限制在 `(0,T)` 上）。

这是第三节抽象定理 `h1z_tendsto_lintegral_eNorm_sq_mollify_restrict` 在
`ρ ε = ospKernel ε`、`M ε = (∫ x, ospBump ε x)⁻¹` 处的实例化。 -/
theorem h1z_tendsto_lintegral_eNorm_sq_mollify_bump
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u) :
    Tendsto (fun ε : ℝ => ∫⁻ t in Set.Ioo (0 : ℝ) T,
        ‖h1zMollifyTime (n := n) T (ospKernel ε) u t -
          ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)) t‖ₑ ^ 2 ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine h1z_tendsto_lintegral_eNorm_sq_mollify_restrict hu
    (ρ := ospKernel) (M := fun ε => (∫ x, (ospBump ε) x ∂volume)⁻¹)
    (fun ε _ h => ospKernel_nonneg ε h) (fun ε _ h => ospKernel_le h)
    (fun ε _ => ospBump_integral_nonneg ε) ?_ (fun ε _ => ospKernel_continuous ε) ?_
  · intro ε hε h hh
    exact ospKernel_eq_zero_of_rOut_lt hε hh
  · intro ε _
    exact ospKernel_integral ε

end BumpKernel
