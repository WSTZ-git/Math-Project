import MathNote.PDE.TimeCalculus.MollifyELp

/-!
# 时间磨光曲线在 `V` 中的求导（Evans §5.9 `moreCalculus` 的「导数搬移」第一步）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更多微积分` 的证明）。

## 一、本文件在磨光路线中的位置

Lions–Magenes 的 Cauchy 估计 `h1z_cauchy_estimate_uniform`（`H1ZeroTriple.lean`）
要求磨光曲线 `U_ε = h1zMollifyTime ε u` 在 `V = H^1_0(Ω)` 中**强可微**，且导数连续：

`∀ t ∈ [0,T], HasDerivAt U_ε (U_ε' t) t`，`ContinuousOn U_ε' [0,T]`。

本文件交出这一步：核 `ρ` 光滑时，在积分号下求导

`d/dt (ρ * U) t = (ρ' * U) t`（`ρ' = deriv ρ`），

且 `t ↦ (ρ' * U) t` 连续（`osp_continuous_ospTimeMollify`）。**这是 `V` 尺度的恒等式，
对每个 `t ∈ ℝ` 成立**（没有边界项：`ρ'` 是 `ρ` 在 `t` 处的导数，`t` 只出现在核的平移里）。

注意：把 `ρ' * U` 再与 `ρ * F`（`F` 为 `V*` 值弱导数）等同起来是**另一件事**，
它在 `t` 靠近 `0`、`T` 时不成立（零延拓在边界处的跳跃贡献
`ρ(t)U(0)`、`ρ(t-T)U(T)`），本文件不涉及。

## 二、证明

差商写成积分：

`h⁻¹ • (U_ε(t+h) - U_ε(t)) = ∫ s, (h⁻¹ (ρ(t+h-s) - ρ(t-s))) • U s ds`，

再对 `h → 0` 用控制收敛定理：
* 逐点收敛：`h ↦ ρ(t+h-s)` 在 `0` 处可导、导数为 `ρ'(t-s)`
  （`HasDerivAt.comp` + `HasDerivAt.tendsto_slope`）；
* 控制：`|h| < 1` 时由中值定理（`exists_deriv_eq_slope`）
  `|h⁻¹ (ρ(t+h-s) - ρ(t-s))| ≤ M'`（`|ρ'| ≤ M'`），
  支集外两项都为 `0`（`s ∉ Icc (t-r-1) (t+r+1)`）。

## 三、本文件交付的定理（全部零 `sorry`）

| 名称 | 内容 |
|---|---|
| `osp_integrable_ospTimeMollify` | `s ↦ ρ (t-s) • U s` 可积 |
| `osp_abs_slope_le` | 中值定理形式的差商界 `|(ρb-ρa)/(b-a)| ≤ M'` |
| `osp_hasDerivAt_ospTimeMollify` | **积分号下求导** `HasDerivAt (ρ*U) (ρ'*U t) t` |
| `h1z_hasDerivAt_h1zMollifyTime` | `V` 值磨光曲线的强导数（`V` 中） |
| `h1z_continuous_deriv_h1zMollifyTime` | 导数的连续性 |
| `ospKernel_deriv_eq_zero` | `ε < |h| ⇒ deriv (ospKernel ε) h = 0` |
| `ospKernel_deriv_bound` | `deriv (ospKernel ε)` 的一致界 | -/

open MeasureTheory Filter
open scoped Topology ENNReal Pointwise

namespace LeanProject.PDE

namespace otherSpaces

-- `haveI` 与 `have` 的区分在纯证明中无意义（proof irrelevance），本文件一律用 `haveI`。
set_option linter.style.haveILetI false

-- 控制收敛 + 中值定理 + `ℝ≥0∞` 重写需要较大的心拍上限。
set_option maxHeartbeats 1000000

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ## 一、磨光积分的可积性 -/

section Integrability

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **磨光积分可积**：`ρ ≥ 0`、`ρ ≤ M`、`ρ` 在半径 `r` 外为 `0`、`ρ` 连续、
`U ∈ L²(ℝ;X)`，则 `s ↦ ρ (t - s) • U s` 关于 `volume` 可积。

控制函数取 `I = Icc (t-r) (t+r)` 上的 `M * ‖U s‖`：区间外 `ρ (t-s) = 0`，
区间内 `‖ρ (t-s) • U s‖ ≤ M‖U s‖`，而 `‖U‖` 在有限测度区间上可积（`L² ⊆ L¹`）。 -/
theorem osp_integrable_ospTimeMollify {ρ : ℝ → ℝ} {U : ℝ → X} {r M : ℝ} (hr : 0 ≤ r)
    (hρ0 : ∀ h, 0 ≤ ρ h) (hρle : ∀ h, ρ h ≤ M)
    (hρsupp : ∀ h : ℝ, r < |h| → ρ h = 0) (hρc : Continuous ρ)
    (hU : MemLp U 2 volume) (t : ℝ) :
    Integrable (fun s => ρ (t - s) • U s) volume := by
  classical
  set I : Set ℝ := Set.Icc (t - r) (t + r) with hIdef
  have hImeas : MeasurableSet I := measurableSet_Icc
  have hIfin : volume I < ∞ := hIdef ▸ isCompact_Icc.measure_lt_top
  have hL2I : MemLp U 2 (volume.restrict I) := hU.mono_measure Measure.restrict_le_self
  have hL1I : Integrable (fun s => ‖U s‖) (volume.restrict I) := by
    haveI : IsFiniteMeasure (volume.restrict I) := ⟨by simpa using hIfin⟩
    exact hL2I.norm.integrable (by norm_num)
  have hσzero : ∀ s, s ∉ I → ρ (t - s) = 0 := by
    intro s hs
    apply hρsupp
    rw [hIdef, Set.mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · rw [abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_neg (by linarith)]
      linarith
  have hdom : Integrable (I.indicator (fun s => M * ‖U s‖)) volume :=
    (integrable_indicator_iff hImeas).mpr (hL1I.const_mul M)
  have hσc : Continuous fun s : ℝ => ρ (t - s) :=
    hρc.comp (continuous_const.sub continuous_id)
  refine Integrable.mono' hdom (hσc.aestronglyMeasurable.smul hU.aestronglyMeasurable) ?_
  filter_upwards with s
  by_cases hs : s ∈ I
  · rw [Set.indicator_of_mem hs, norm_smul, Real.norm_of_nonneg (hρ0 (t - s))]
    exact mul_le_mul_of_nonneg_right (hρle (t - s)) (norm_nonneg (U s))
  · rw [Set.indicator_of_notMem hs, hσzero s hs, zero_smul, norm_zero]

end Integrability

/-! ## 二、差商的一致界（中值定理） -/

section SlopeBound

/-- **差商界**：`ρ` 处处可导、`|ρ'| ≤ M'`，则对 `a ≠ b`
`|(ρ b - ρ a)/(b - a)| ≤ M'`。

由中值定理 `exists_deriv_eq_slope`：存在 `c` 使 `deriv ρ c = (ρ b - ρ a)/(b - a)`，
再用 `deriv ρ c = ρ' c` 与 `|ρ' c| ≤ M'`。 -/
theorem osp_abs_slope_le {ρ ρ' : ℝ → ℝ} {M' : ℝ}
    (hρc : Continuous ρ) (hρd : ∀ x, HasDerivAt ρ (ρ' x) x)
    (hM' : ∀ x, |ρ' x| ≤ M') {a b : ℝ} (hab : a ≠ b) :
    |(ρ b - ρ a) / (b - a)| ≤ M' := by
  have hsym : (ρ b - ρ a) / (b - a) = (ρ a - ρ b) / (a - b) := by
    rw [show ρ b - ρ a = -(ρ a - ρ b) by ring,
      show b - a = -(a - b) by ring, neg_div_neg_eq]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · obtain ⟨c, -, hceq⟩ :=
      exists_deriv_eq_slope ρ hlt hρc.continuousOn
        (fun x _ => (hρd x).differentiableAt.differentiableWithinAt)
    rw [← hceq, (hρd c).deriv]
    exact hM' c
  · obtain ⟨c, -, hceq⟩ :=
      exists_deriv_eq_slope ρ hgt hρc.continuousOn
        (fun x _ => (hρd x).differentiableAt.differentiableWithinAt)
    rw [hsym, ← hceq, (hρd c).deriv]
    exact hM' c

end SlopeBound

/-! ## 三、积分号下求导 -/

section DerivUnderIntegral

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **积分号下求导**（Lions–Magenes「导数搬移」的 `V` 尺度形式）。

设 `ρ ≥ 0`、`ρ ≤ M`、`ρ` 及其导数 `ρ'` 连续、`|ρ'| ≤ M'`、`ρ` 与 `ρ'` 在半径 `r` 外为 `0`，
`U ∈ L²(ℝ;X)`。则对每个 `t : ℝ`，`HasDerivAt (fun τ => (ρ * U) τ) ((ρ' * U) t) t`。

证明：差商写成积分后对 `x → t` 用控制收敛定理（见文件头）；
`HasDerivAt` 用 `hasDerivAt_iff_tendsto_slope` 化归为 `slope` 在 `𝓝[≠] t` 上的收敛。 -/
theorem osp_hasDerivAt_ospTimeMollify {ρ ρ' : ℝ → ℝ} {U : ℝ → X} {r M M' : ℝ}
    (hr : 0 ≤ r) (hρ0 : ∀ h, 0 ≤ ρ h) (hρle : ∀ h, ρ h ≤ M)
    (hρsupp : ∀ h : ℝ, r < |h| → ρ h = 0) (hρc : Continuous ρ)
    (hρd : ∀ x, HasDerivAt ρ (ρ' x) x)
    (hρ'le : ∀ h, |ρ' h| ≤ M')
    (hρ'supp : ∀ h : ℝ, r < |h| → ρ' h = 0)
    (hρ'c : Continuous ρ')
    (hU : MemLp U 2 volume) (t : ℝ) :
    HasDerivAt (ospTimeMollify ρ U) (ospTimeMollify ρ' U t) t := by
  classical
  have hM'0 : 0 ≤ M' := le_trans (abs_nonneg _) (hρ'le 0)
  -- ### 控制函数
  set I : Set ℝ := Set.Icc (t - (r + 1)) (t + (r + 1)) with hIdef
  have hImeas : MeasurableSet I := measurableSet_Icc
  have hIfin : volume I < ∞ := hIdef ▸ isCompact_Icc.measure_lt_top
  have hL2I : MemLp U 2 (volume.restrict I) := hU.mono_measure Measure.restrict_le_self
  have hL1I : Integrable (fun s => ‖U s‖) (volume.restrict I) := by
    haveI : IsFiniteMeasure (volume.restrict I) := ⟨by simpa using hIfin⟩
    exact hL2I.norm.integrable (by norm_num)
  set bound : ℝ → ℝ := I.indicator (fun s => M' * ‖U s‖) with hbounddef
  have hbound : Integrable bound volume := by
    rw [hbounddef]
    exact (integrable_indicator_iff hImeas).mpr (hL1I.const_mul M')
  -- ### 差商是积分
  have hg : ∀ x : ℝ, x ≠ t →
      slope (ospTimeMollify ρ U) t x =
        ∫ s, ((x - t)⁻¹ * (ρ (x - s) - ρ (t - s))) • U s ∂volume := by
    intro x hx
    have hi1 : Integrable (fun s => ρ (x - s) • U s) volume :=
      osp_integrable_ospTimeMollify hr hρ0 hρle hρsupp hρc hU x
    have hi2 : Integrable (fun s => ρ (t - s) • U s) volume :=
      osp_integrable_ospTimeMollify hr hρ0 hρle hρsupp hρc hU t
    rw [slope_def_module]
    have h1 : ospTimeMollify ρ U x = ∫ s, ρ (x - s) • U s ∂volume := rfl
    have h2 : ospTimeMollify ρ U t = ∫ s, ρ (t - s) • U s ∂volume := rfl
    rw [h1, h2, ← integral_sub hi1 hi2, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall (fun s => ?_))
    show (x - t)⁻¹ • (ρ (x - s) • U s - ρ (t - s) • U s) =
      ((x - t)⁻¹ * (ρ (x - s) - ρ (t - s))) • U s
    rw [smul_sub, smul_smul, smul_smul, mul_sub, sub_smul]
  -- ### 控制收敛（`x → t`，`x ≠ t`）
  have hDCT : Tendsto
      (fun x : ℝ => ∫ s, ((x - t)⁻¹ * (ρ (x - s) - ρ (t - s))) • U s ∂volume)
      (𝓝[≠] t) (𝓝 (ospTimeMollify ρ' U t)) := by
    have htarget : (∫ s, ρ' (t - s) • U s ∂volume) = ospTimeMollify ρ' U t := rfl
    rw [← htarget]
    refine tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := 𝓝[≠] t)
      (F := fun x s => ((x - t)⁻¹ * (ρ (x - s) - ρ (t - s))) • U s)
      (f := fun s => ρ' (t - s) • U s) bound ?_ ?_ hbound ?_
    · -- 强可测性
      filter_upwards with x
      have hc : Continuous fun s : ℝ => (x - t)⁻¹ * (ρ (x - s) - ρ (t - s)) :=
        continuous_const.mul
          ((hρc.comp (continuous_const.sub continuous_id)).sub
            (hρc.comp (continuous_const.sub continuous_id)))
      exact hc.aestronglyMeasurable.smul hU.aestronglyMeasurable
    · -- 控制
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds t one_pos)] with x hxt hx
      refine Eventually.of_forall (fun s => ?_)
      by_cases hs : s ∈ I
      · rw [hbounddef, Set.indicator_of_mem hs, norm_smul]
        have hslope : |(x - t)⁻¹ * (ρ (x - s) - ρ (t - s))| ≤ M' := by
          have hst : (x - s) - (t - s) = x - t := by ring
          have hs' := osp_abs_slope_le hρc hρd hρ'le (a := t - s) (b := x - s)
            (by intro hc; exact hxt (show x = t by linarith))
          rw [hst, div_eq_inv_mul] at hs'
          exact hs'
        exact mul_le_mul_of_nonneg_right hslope (norm_nonneg (U s))
      · -- 支集外两项都为 `0`
        have hst : r + 1 < |s - t| := by
          rw [hIdef, Set.mem_Icc, not_and_or, not_le, not_le] at hs
          rcases hs with hs | hs
          · rw [abs_of_neg (by linarith)]
            linarith
          · rw [abs_of_pos (by linarith)]
            linarith
        have hxt' : |x - t| < 1 := by
          simpa [Real.dist_eq] using hx
        have hst' : r < |s - x| := by
          have htri : |s - t| ≤ |s - x| + |x - t| := by
            have h : s - t = (s - x) + (x - t) := by ring
            rw [h]
            exact abs_add_le _ _
          linarith
        have hz1 : ρ (x - s) = 0 := by
          apply hρsupp
          rw [abs_sub_comm]
          exact hst'
        have hz2 : ρ (t - s) = 0 := by
          apply hρsupp
          rw [abs_sub_comm]
          linarith
        rw [hbounddef, Set.indicator_of_notMem hs, hz1, hz2, sub_zero, mul_zero, zero_smul,
          norm_zero]
    · -- 逐点收敛
      filter_upwards with s
      have hmap : Tendsto (fun x : ℝ => x - s) (𝓝[≠] t) (𝓝[≠] (t - s)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · exact ((continuous_id.sub continuous_const).tendsto t).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          intro h
          exact hx (show x = t by linarith)
      have hslope := (hasDerivAt_iff_tendsto_slope.mp (hρd (t - s))).comp hmap
      simp only [Function.comp_def] at hslope
      have hfun : (fun x : ℝ => slope ρ (t - s) (x - s)) =
          fun x : ℝ => (x - t)⁻¹ * (ρ (x - s) - ρ (t - s)) := by
        funext x
        rw [slope_def_module]
        rw [show (x - s) - (t - s) = x - t by ring, smul_eq_mul]
      rw [hfun] at hslope
      exact hslope.smul_const (U s)
  -- ### 合并：`slope` 与积分在 `x ≠ t` 处相等
  refine hasDerivAt_iff_tendsto_slope.mpr ?_
  refine hDCT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (hg x hx).symm

/-- **磨光曲线连续（绝对值版本）**：把非负性换成 `|ρ| ≤ M`。

求导后的核 `deriv (ospKernel ε)` 不再非负，但它满足 `|deriv (ospKernel ε)| ≤ M'`
与支集条件，故用本版本证明导数曲线的连续性。证明与 `osp_continuous_ospTimeMollify`
逐字相同，只是控制一步用 `‖ρ (t'-s) • U s‖ ≤ |ρ (t'-s)| ‖U s‖ ≤ M ‖U s‖`。 -/
theorem osp_continuous_ospTimeMollify_abs {ρ : ℝ → ℝ} {U : ℝ → X} {r M : ℝ} (hr : 0 ≤ r)
    (hρle : ∀ h, |ρ h| ≤ M)
    (hρsupp : ∀ h : ℝ, r < |h| → ρ h = 0) (hρc : Continuous ρ)
    (hU : MemLp U 2 volume) :
    Continuous (ospTimeMollify ρ U) := by
  rw [continuous_iff_continuousAt]
  intro t
  set I : Set ℝ := Set.Icc (t - (r + 1)) (t + (r + 1)) with hIdef
  have hImeas : MeasurableSet I := measurableSet_Icc
  have hIfin : volume I < ∞ := hIdef ▸ isCompact_Icc.measure_lt_top
  have hL2I : MemLp U 2 (volume.restrict I) := hU.mono_measure Measure.restrict_le_self
  have hL1I : Integrable (fun s => ‖U s‖) (volume.restrict I) := by
    haveI : IsFiniteMeasure (volume.restrict I) := ⟨by simpa using hIfin⟩
    exact hL2I.norm.integrable (by norm_num)
  set bound : ℝ → ℝ := I.indicator (fun s => M * ‖U s‖) with hbounddef
  have hbound : Integrable bound volume := by
    rw [hbounddef]
    exact (integrable_indicator_iff hImeas).mpr (hL1I.const_mul M)
  have key : Tendsto (fun t' : ℝ => ∫ s, ρ (t' - s) • U s ∂volume) (𝓝 t)
      (𝓝 (∫ s, ρ (t - s) • U s ∂volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (F := fun t' s => ρ (t' - s) • U s) (f := fun s => ρ (t - s) • U s)
      bound ?_ ?_ hbound ?_
    · filter_upwards with t'
      have hσc : Continuous fun s : ℝ => ρ (t' - s) :=
        hρc.comp (continuous_const.sub continuous_id)
      exact hσc.aestronglyMeasurable.smul hU.aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds t one_pos] with t' ht'
      refine Eventually.of_forall (fun s => ?_)
      by_cases hs : s ∈ I
      · rw [hbounddef, Set.indicator_of_mem hs, norm_smul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (U s))
        rw [Real.norm_eq_abs]
        exact hρle _
      · have hst : r + 1 < |s - t| := by
          rw [hIdef, Set.mem_Icc, not_and_or, not_le, not_le] at hs
          rcases hs with hs | hs
          · rw [abs_of_neg (by linarith)]
            linarith
          · rw [abs_of_pos (by linarith)]
            linarith
        have htri : |s - t| ≤ |s - t'| + |t' - t| := by
          have h : s - t = (s - t') + (t' - t) := by ring
          rw [h]
          exact abs_add_le _ _
        have ht'dist : |t' - t| < 1 := by
          simpa [Real.dist_eq] using ht'
        have hts : |t' - s| = |s - t'| := abs_sub_comm _ _
        have hzero : ρ (t' - s) = 0 := by
          apply hρsupp
          rw [hts]
          linarith
        rw [hbounddef, Set.indicator_of_notMem hs, hzero, zero_smul, norm_zero]
    · filter_upwards with s
      have hσc : Continuous fun t' : ℝ => ρ (t' - s) :=
        hρc.comp (continuous_id.sub continuous_const)
      exact (hσc.smul continuous_const).continuousAt
  exact key

end DerivUnderIntegral

/-! ## 四、`ospKernel` 的导数：支集与一致界 -/

section BumpKernelDeriv

/-- **`ospKernel ε` 的导数在半径 `ε` 外为 `0`**。

`|h| > ε` 时 `ospKernel ε` 在 `h` 的某个邻域上恒为 `0`（因为它支在 `closedBall 0 ε` 内），
故它在 `h` 处的导数为 `0`（`HasDerivAt.congr_of_eventuallyEq` + `HasDerivAt.unique`）。 -/
theorem ospKernel_deriv_eq_zero {ε : ℝ} (hε : 0 < ε) {h : ℝ} (hh : ε < |h|) :
    deriv (ospKernel ε) h = 0 := by
  have hzero : ospKernel ε =ᶠ[𝓝 h] 0 := by
    have hδ : 0 < |h| - ε := by linarith
    filter_upwards [Metric.ball_mem_nhds h hδ] with y hy
    apply ospKernel_eq_zero_of_rOut_lt hε
    have hy' : |y - h| < |h| - ε := by
      simpa [Metric.mem_ball, Real.dist_eq] using hy
    have htri : |h| ≤ |y| + |h - y| := by
      calc |h| = |y + (h - y)| := by rw [show y + (h - y) = h by ring]
        _ ≤ |y| + |h - y| := abs_add_le y (h - y)
    have hy'' : |h - y| < |h| - ε := by rwa [abs_sub_comm] at hy'
    linarith
  have hdiff : Differentiable ℝ (ospKernel ε) :=
    (ospKernel_contDiff ε).differentiable (by simp)
  have hderiv : HasDerivAt (ospKernel ε) (deriv (ospKernel ε) h) h :=
    (hdiff h).hasDerivAt
  have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (deriv (ospKernel ε) h) h :=
    hderiv.congr_of_eventuallyEq hzero.symm
  exact h0.unique (hasDerivAt_const h 0)

/-- **`deriv (ospKernel ε)` 的一致界**：由连续性 + 支在 `closedBall 0 ε` 内的紧性。 -/
theorem ospKernel_deriv_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ M' : ℝ, ∀ h, |deriv (ospKernel ε) h| ≤ M' := by
  have hc : Continuous (deriv (ospKernel ε)) :=
    (ospKernel_contDiff ε).continuous_deriv (by simp)
  obtain ⟨M', hM'⟩ :=
    (isCompact_closedBall (0 : ℝ) ε).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M' 0, fun h => ?_⟩
  by_cases hh : h ∈ Metric.closedBall (0 : ℝ) ε
  · have h1 := hM' h hh
    rw [Real.norm_eq_abs] at h1
    exact le_trans h1 (le_max_left _ _)
  · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hh
    rw [ospKernel_deriv_eq_zero hε hh, abs_zero]
    exact le_max_right _ _

end BumpKernelDeriv

/-! ## 五、实例化到 `V = H^1_0(Ω)` -/

section H1ZeroInstantiation

variable {n : ℕ}

/-- **`V` 值磨光曲线的强导数**：`h1zMollifyTime T (ospKernel ε) u` 在 `V` 中可导，
导数为 `h1zMollifyTime T (deriv (ospKernel ε)) u t`。 -/
theorem h1z_hasDerivAt_h1zMollifyTime {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u)
      (h1zMollifyTime (n := n) (Ω := Ω) T (deriv (ospKernel ε)) u t) t := by
  obtain ⟨M', hM'⟩ := ospKernel_deriv_bound hε
  exact osp_hasDerivAt_ospTimeMollify (X := H1ZeroSpace Ω) (r := ε)
    (M := (∫ x, (ospBump ε) x ∂volume)⁻¹) hε.le
    (fun h => ospKernel_nonneg ε h) (fun h => ospKernel_le h)
    (fun h hh => ospKernel_eq_zero_of_rOut_lt hε hh) (ospKernel_continuous ε)
    (fun x => ((ospKernel_contDiff ε).differentiable (by simp) x).hasDerivAt)
    hM' (fun h hh => ospKernel_deriv_eq_zero hε hh)
    ((ospKernel_contDiff ε).continuous_deriv (by simp))
    (osp_memLp_ospTimeZeroExtend_iff.mpr (h1z_memLpTime_h1zMkTime hu)) t

/-- **`V` 值磨光曲线的导数连续**（`h1z_cauchy_estimate_uniform` 的
`ContinuousOn w'` 假设）。 -/
theorem h1z_continuous_deriv_h1zMollifyTime {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u)
    {ε : ℝ} (hε : 0 < ε) :
    Continuous (h1zMollifyTime (n := n) (Ω := Ω) T (deriv (ospKernel ε)) u) := by
  obtain ⟨M', hM'⟩ := ospKernel_deriv_bound hε
  exact osp_continuous_ospTimeMollify_abs (X := H1ZeroSpace Ω) (r := ε) (M := M') hε.le
    hM' (fun h hh => ospKernel_deriv_eq_zero hε hh)
    ((ospKernel_contDiff ε).continuous_deriv (by simp))
    (osp_memLp_ospTimeZeroExtend_iff.mpr (h1z_memLpTime_h1zMkTime hu))

end H1ZeroInstantiation

end otherSpaces

end LeanProject.PDE
