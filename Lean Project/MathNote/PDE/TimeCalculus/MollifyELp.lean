import MathNote.PDE.TimeCalculus.MollifyL2

/-!
# 时间磨光的 `eLpNorm` 形式（Evans §5.9 `moreCalculus`：磨光第二步到第三步的桥）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更多微积分` 的证明）。

## 一、本文件在磨光路线中的位置

`MollifyL2.lean` 已交付**积分形式**的收敛

`∫⁻ t ∈ (0,T), ‖U_ε t - U t‖ₑ² → 0`（`ε ↓ 0`），

其中 `U_ε = h1zMollifyTime ε u = ρ_ε * U` 是 `V = H^1_0(Ω)` 值的磨光曲线。
Lions–Magenes 的后续步骤（Cauchy 估计、`C([0,T];L²)` 极限）需要的是**范数形式**

`eLpNorm (U_ε - U) 2 (volume.restrict (Ioo 0 T)) → 0`（即 `‖U_ε - U‖_{L²(0,T;V)} → 0`）。

本文件补上这一升级，它只缺两块：

* **磨光曲线的连续性** `t ↦ (ρ * U) t`（`ρ` 连续、支集有界、`U ∈ L²`）：
  控制收敛定理 + 核的平移有界性；连续性同时给出 `AEStronglyMeasurable`，
  这是 `eLpNorm` 取有限值（而非 `∞`）的前提；
* **rpow 算术**：`eLpNorm f 2 μ = (∫⁻ ‖f‖ₑ²)^(\frac{1}{2})`，故
  `∫⁻ ‖f‖ₑ² ≤ b² ⇒ eLpNorm f 2 μ ≤ b`（`ENNReal.rpow_le_rpow` +
  `ENNReal.rpow_mul`）。

## 二、本文件交付的定理（全部零 `sorry`）

| 名称 | 内容 |
|---|---|
| `osp_continuous_ospTimeMollify` | `t ↦ (ρ * U) t` 连续 |
| `osp_aestronglyMeasurable_ospTimeMollify` | 其强可测性 |
| `osp_lintegral_eNorm_rpow_two_eq` | `∫⁻ ‖f‖ₑ^(2:ℝ) = ∫⁻ ‖f‖ₑ^2` |
| `osp_eLpNorm_le_of_lintegral_rpow_le` | `∫⁻ ‖f‖ₑ² ≤ b² ⇒ eLpNorm f 2 μ ≤ b` |
| `osp_tendsto_eLpNorm_mollify` | 抽象核族的 `eLpNorm` 收敛（全 `ℝ`） |
| `osp_tendsto_eLpNorm_mollify_restrict` | 限制到 `(0,T)` 的形式 |
| `h1z_continuous_h1zMollifyTime` | `V` 值磨光曲线的连续性 |
| `h1z_tendsto_eLpNorm_mollify_bump` | **`V` 值 `eLpNorm` 收敛**（具体核 `ospKernel`） |

## 三、连续性的证明

固定 `t`。控制函数取 `I = Icc (t-r-1) (t+r+1)` 上的 `M * ‖U s‖`
（区间外为 `0`）：`|t'-t| < 1` 且 `s ∉ I` 时
`|t' - s| ≥ |s - t| - |t' - t| > (r+1) - 1 = r`，故 `ρ (t'-s) = 0`；
`s ∈ I` 时用 `‖ρ (t'-s) • U s‖ = ρ (t'-s)‖U s‖ ≤ M‖U s‖`。
控制函数可积由 `U ∈ L²` 在有限测度区间上 `L² ⊆ L¹` 得到。
逐点收敛由 `ρ` 连续。于是 `tendsto_integral_filter_of_dominated_convergence`
给出 `Tendsto (fun t' => ∫ s, ρ (t'-s) • U s) (𝓝 t) (𝓝 (∫ s, ρ (t-s) • U s))`。

## 四、从积分收敛到 `eLpNorm` 收敛

给定 `∫⁻ ‖f_ε‖ₑ² → 0`。对任意 `a > 0` 取 `b = min 1 a`
（故 `0 < b < ∞`），由收敛性最终有 `∫⁻ ‖f_ε‖ₑ² ≤ b²`；
再由 `eLpNorm f_ε 2 μ = (∫⁻ ‖f_ε‖ₑ²)^(\frac{1}{2}) ≤ ((b²))^(\frac{1}{2}) = b ≤ a`
得 `eLpNorm f_ε 2 μ ≤ a`。`b` 取 `min 1 a` 而不是 `a`，是为了让阈值
`b²` 有限且为正（`a = ∞` 时 `a² = ∞` 不能作为 `tendsto_nhds_zero` 的正阈值）。

限制到 `(0,T)` 的形式由 `eLpNorm_mono_measure`（`volume.restrict (Ioo 0 T) ≤ volume`）
夹逼得到。 -/

open MeasureTheory Filter
open scoped Topology ENNReal Pointwise

namespace LeanProject.PDE

namespace otherSpaces

-- `haveI` 与 `have` 的区分在纯证明中无意义（proof irrelevance），本文件一律用 `haveI`。
set_option linter.style.haveILetI false

-- 控制收敛 + `ℝ≥0∞` 的 rpow 重写需要较大的心拍上限。
set_option maxHeartbeats 1000000

-- 若干引理为保持 API 对称保留未用的假设（如 `0 ≤ M`），或只用到部分类型类。
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ## 一、磨光曲线的连续性 -/

section Continuity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **磨光曲线连续**：若 `ρ ≥ 0`、`ρ ≤ M`、`ρ` 在半径 `r` 外为 `0`、`ρ` 连续，
`U ∈ L²(ℝ;X)`，则 `t ↦ (ρ * U) t = ∫ s, ρ (t - s) • U s` 连续。

证明：对固定 `t` 用控制收敛定理。控制函数为
`I.indicator (M * ‖U ·‖)`，`I = Icc (t-r-1) (t+r+1)`：
* `|t'-t| < 1` 且 `s ∉ I` 时 `|t'-s| > r`，故 `ρ (t'-s) = 0`；
* `s ∈ I` 时 `‖ρ (t'-s) • U s‖ ≤ M‖U s‖`；
* `I` 上 `‖U‖` 可积（有限测度上 `L² ⊆ L¹`）。
逐点收敛由 `ρ` 连续（`t' ↦ ρ (t'-s)` 是 `ρ` 与平移的复合）。 -/
theorem osp_continuous_ospTimeMollify {ρ : ℝ → ℝ} {U : ℝ → X} {r M : ℝ} (hr : 0 ≤ r)
    (hρ0 : ∀ h, 0 ≤ ρ h) (hρle : ∀ h, ρ h ≤ M) (hM0 : 0 ≤ M)
    (hρsupp : ∀ h : ℝ, r < |h| → ρ h = 0) (hρc : Continuous ρ)
    (hU : MemLp U 2 volume) :
    Continuous (ospTimeMollify ρ U) := by
  rw [continuous_iff_continuousAt]
  intro t
  -- ### 控制函数 `I.indicator (M * ‖U ·‖)`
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
  -- ### 控制收敛
  have key : Tendsto (fun t' : ℝ => ∫ s, ρ (t' - s) • U s ∂volume) (𝓝 t)
      (𝓝 (∫ s, ρ (t - s) • U s ∂volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (F := fun t' s => ρ (t' - s) • U s) (f := fun s => ρ (t - s) • U s)
      bound ?_ ?_ hbound ?_
    · -- 强可测性（对一切 `t'`）
      filter_upwards with t'
      have hσc : Continuous fun s : ℝ => ρ (t' - s) :=
        hρc.comp (continuous_const.sub continuous_id)
      exact hσc.aestronglyMeasurable.smul hU.aestronglyMeasurable
    · -- 控制
      filter_upwards [Metric.ball_mem_nhds t one_pos] with t' ht'
      refine Eventually.of_forall (fun s => ?_)
      by_cases hs : s ∈ I
      · rw [hbounddef, Set.indicator_of_mem hs, norm_smul,
          Real.norm_of_nonneg (hρ0 (t' - s))]
        exact mul_le_mul_of_nonneg_right (hρle (t' - s)) (norm_nonneg (U s))
      · -- `s ∉ I` ⇒ `ρ (t' - s) = 0`
        have hst : r + 1 < |s - t| := by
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
          rw [← Real.dist_eq]
          exact ht'
        have hts : |t' - s| = |s - t'| := abs_sub_comm _ _
        have hzero : ρ (t' - s) = 0 := by
          apply hρsupp
          rw [hts]
          linarith
        rw [hbounddef, Set.indicator_of_notMem hs, hzero, zero_smul, norm_zero]
    · -- 逐点收敛
      filter_upwards with s
      have hσc : Continuous fun t' : ℝ => ρ (t' - s) :=
        hρc.comp (continuous_id.sub continuous_const)
      exact (hσc.smul continuous_const).continuousAt
  exact key

/-- **磨光曲线强可测**（连续性的直接推论）。 -/
theorem osp_aestronglyMeasurable_ospTimeMollify {ρ : ℝ → ℝ} {U : ℝ → X} {r M : ℝ} (hr : 0 ≤ r)
    (hρ0 : ∀ h, 0 ≤ ρ h) (hρle : ∀ h, ρ h ≤ M) (hM0 : 0 ≤ M)
    (hρsupp : ∀ h : ℝ, r < |h| → ρ h = 0) (hρc : Continuous ρ)
    (hU : MemLp U 2 volume) :
    AEStronglyMeasurable (ospTimeMollify ρ U) volume :=
  (osp_continuous_ospTimeMollify hr hρ0 hρle hM0 hρsupp hρc hU).aestronglyMeasurable

end Continuity

/-! ## 二、`eLpNorm` 与 `∫⁻ ‖·‖ₑ²` 的换算 -/

section ELpNormArith

variable {α : Type*} {m0 : MeasurableSpace α} {μ : Measure α}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `‖f t‖ₑ^(2:ℝ)` 与 `‖f t‖ₑ^2` 的积分相同（`ENNReal.rpow_natCast`）。 -/
theorem osp_lintegral_eNorm_rpow_two_eq {f : α → X} :
    (∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) ∂μ) = ∫⁻ t, ‖f t‖ₑ ^ 2 ∂μ :=
  lintegral_congr (fun _ => ENNReal.rpow_natCast _ 2)

/-- **由 `∫⁻ ‖f‖ₑ² ≤ b²` 推 `eLpNorm f 2 μ ≤ b`**。

证明：`(eLpNorm f 2 μ)^2 = ∫⁻ ‖f‖ₑ²`（`eLpNorm_nnreal_pow_eq_lintegral`），
对 `ENNReal.rpow_le_rpow_iff`（指数 `2 > 0`）取 `\frac{1}{2}` 次幂即得。 -/
theorem osp_eLpNorm_le_of_lintegral_rpow_le {f : α → X} {b : ℝ≥0∞}
    (hae : AEStronglyMeasurable f μ)
    (h : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ ≤ b ^ (2 : ℝ)) :
    eLpNorm f 2 μ ≤ b := by
  rw [← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)]
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := (2 : NNReal))
    (by norm_num) hae
  have hpow' : eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    simpa using hpow
  rw [hpow']
  exact h

end ELpNormArith

/-! ## 三、抽象核族的 `eLpNorm` 收敛 -/

section Convergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **磨光的 `eLpNorm` 收敛**（全 `ℝ` 上，抽象核族）。

由 `osp_tendsto_lintegral_eNorm_sq_mollify` 的积分收敛与
`osp_eLpNorm_le_of_lintegral_rpow_le` 的 rpow 算术得到。 -/
theorem osp_tendsto_eLpNorm_mollify {ρ : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    (hρ0 : ∀ r, 0 < r → ∀ h, 0 ≤ ρ r h)
    (hρle : ∀ r, 0 < r → ∀ h, ρ r h ≤ M r)
    (hM0 : ∀ r, 0 < r → 0 ≤ M r)
    (hρsupp : ∀ r, 0 < r → ∀ h : ℝ, r < |h| → ρ r h = 0)
    (hρc : ∀ r, 0 < r → Continuous (ρ r))
    (hρ1 : ∀ r, 0 < r → ∫ h, ρ r h ∂volume = 1)
    {U : ℝ → X} (hU : MemLp U 2 volume) :
    Tendsto (fun r : ℝ => eLpNorm (fun t => ospTimeMollify (ρ r) U t - U t) 2 volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  -- ### 积分形式的收敛，换成 `rpow (2 : ℝ)` 的写法
  have hG := osp_tendsto_lintegral_eNorm_sq_mollify (X := X) hρ0 hρle hM0 hρsupp hρc hρ1 hU
  have hGr : Tendsto
      (fun r : ℝ => ∫⁻ t, ‖ospTimeMollify (ρ r) U t - U t‖ₑ ^ (2 : ℝ) ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine hG.congr' (Eventually.of_forall (fun r => ?_))
    exact (osp_lintegral_eNorm_rpow_two_eq (f := fun t => ospTimeMollify (ρ r) U t - U t)).symm
  -- ### `eLpNorm` 的 `ε` 语言
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  set b : ℝ≥0∞ := min 1 a with hbdef
  have hb0 : 0 < b := lt_min one_pos ha
  have hbne : b ≠ ∞ := by
    rw [hbdef]
    exact ne_of_lt (lt_of_le_of_lt (min_le_left _ _) ENNReal.one_lt_top)
  have hbpos : 0 < b ^ (2 : ℝ) := ENNReal.rpow_pos hb0 hbne
  have hbev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      (∫⁻ t, ‖ospTimeMollify (ρ r) U t - U t‖ₑ ^ (2 : ℝ) ∂volume) ≤ b ^ (2 : ℝ) :=
    (ENNReal.tendsto_nhds_zero.mp hGr) (b ^ (2 : ℝ)) hbpos
  filter_upwards [self_mem_nhdsWithin, hbev] with r hrpos hr
  have hae : AEStronglyMeasurable
      (fun t => ospTimeMollify (ρ r) U t - U t) volume :=
    (osp_aestronglyMeasurable_ospTimeMollify hrpos.le (hρ0 r hrpos) (hρle r hrpos) (hM0 r hrpos)
      (hρsupp r hrpos) (hρc r hrpos) hU).sub hU.aestronglyMeasurable
  exact (osp_eLpNorm_le_of_lintegral_rpow_le hae hr).trans (min_le_right _ _)

/-- **磨光的 `eLpNorm` 收敛**（限制到 `(0,T)` 上）。

由全 `ℝ` 的收敛与 `eLpNorm_mono_measure`（`volume.restrict (Ioo 0 T) ≤ volume`）夹逼。 -/
theorem osp_tendsto_eLpNorm_mollify_restrict {ρ : ℝ → ℝ → ℝ} {M : ℝ → ℝ} {T : ℝ}
    (hρ0 : ∀ r, 0 < r → ∀ h, 0 ≤ ρ r h)
    (hρle : ∀ r, 0 < r → ∀ h, ρ r h ≤ M r)
    (hM0 : ∀ r, 0 < r → 0 ≤ M r)
    (hρsupp : ∀ r, 0 < r → ∀ h : ℝ, r < |h| → ρ r h = 0)
    (hρc : ∀ r, 0 < r → Continuous (ρ r))
    (hρ1 : ∀ r, 0 < r → ∫ h, ρ r h ∂volume = 1)
    {U : ℝ → X} (hU : MemLp U 2 volume) :
    Tendsto (fun r : ℝ => eLpNorm (fun t => ospTimeMollify (ρ r) U t - U t) 2
      (volume.restrict (Set.Ioo 0 T))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (osp_tendsto_eLpNorm_mollify hρ0 hρle hM0 hρsupp hρc hρ1 hU)
    (fun r => zero_le) (fun r => ?_)
  exact eLpNorm_mono_measure (fun t => ospTimeMollify (ρ r) U t - U t)
    Measure.restrict_le_self

end Convergence

/-! ## 四、实例化到 `V = H^1_0(Ω)` -/

section H1ZeroInstantiation

variable {n : ℕ}

/-- **`V` 值磨光曲线的连续性**：`t ↦ h1zMollifyTime T ρ u t` 连续。

`U = ospTimeZeroExtend T (h1zMkTime ∘ u) ∈ L²(ℝ;V)` 由
`osp_memLp_ospTimeZeroExtend_iff` 与 `h1z_memLpTime_h1zMkTime` 提供。 -/
theorem h1z_continuous_h1zMollifyTime {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u)
    {ρ : ℝ → ℝ} {r M : ℝ} (hr : 0 ≤ r)
    (hρ0 : ∀ h, 0 ≤ ρ h) (hρle : ∀ h, ρ h ≤ M) (hM0 : 0 ≤ M)
    (hρsupp : ∀ h : ℝ, r < |h| → ρ h = 0) (hρc : Continuous ρ) :
    Continuous (h1zMollifyTime (n := n) (Ω := Ω) T ρ u) :=
  osp_continuous_ospTimeMollify (X := H1ZeroSpace Ω) hr hρ0 hρle hM0 hρsupp hρc
    (osp_memLp_ospTimeZeroExtend_iff.mpr (h1z_memLpTime_h1zMkTime hu))

/-- **`V` 值磨光的 `eLpNorm` 收敛**（`L²(0,T;V)` 中的磨光逼近，具体核 `ospKernel`）。

这是第四步（Cauchy 估计）在 `V` 尺度上取极限的输入：
`‖h1zMollifyTime ε u - U‖_{L²(0,T;V)} → 0`（`ε ↓ 0`）。 -/
theorem h1z_tendsto_eLpNorm_mollify_bump
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u) :
    Tendsto (fun ε : ℝ => eLpNorm (fun t =>
        h1zMollifyTime (n := n) (Ω := Ω) T (ospKernel ε) u t -
          ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)) t) 2
        (volume.restrict (Set.Ioo 0 T))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  osp_tendsto_eLpNorm_mollify_restrict (X := H1ZeroSpace Ω)
    (ρ := ospKernel) (M := fun ε => (∫ x, (ospBump ε) x ∂volume)⁻¹)
    (fun ε _ h => ospKernel_nonneg ε h) (fun ε _ h => ospKernel_le h)
    (fun ε _ => ospBump_integral_nonneg ε)
    (fun ε hε h hh => ospKernel_eq_zero_of_rOut_lt hε hh)
    (fun ε _ => ospKernel_continuous ε)
    (fun ε _ => ospKernel_integral ε)
    (osp_memLp_ospTimeZeroExtend_iff.mpr (h1z_memLpTime_h1zMkTime hu))

end H1ZeroInstantiation

end otherSpaces

end LeanProject.PDE
