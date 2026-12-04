import MathNote.PDE.TimeCalculus.GelfandDeriv

/-!
# `L²(0,T;X)`：连续紧支撑函数的稠密性与平移连续性（Evans §5.9 磨光前置）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更多微积分` 的证明）。

## 一、为什么需要这一节

Lions–Magenes 的标准证明（`moreCalculus` 的 `TODO(proof)` 第 2 步）在 `V` 中磨光
（**注（2026-12-03）：`moreCalculus` 已在 `TimeCalculus/MoreCalculusDone.lean` 完整证明，
走的是「弱连续 + 范数连续」路线，不依赖本文件的磨光工具；本文件只是那一步的
背景基础设施，不再是任何定理的缺口**）：
`u_ε = ρ_ε * u`。整条路线的第一个**基础设施**缺口是

* 磨光逼近：`‖u_ε - u‖_{L²(0,T;V)} → 0`；
* 它的标准证明用一个 ε 论证：取连续紧支撑 `g` 使 `‖u - g‖` 小，再用三元分解
  `u_ε - u = (u_ε - g_ε) + (g_ε - g) + (g - u)`
  以及平移不变性 `‖u_ε - g_ε‖ ≤ ‖u - g‖`。

这需要两件事：
1. **连续紧支撑函数在 `L²(0,T;V)` 中稠密**（本文件第二节）；
2. **连续紧支撑函数的平移在 `L²` 中连续**（第三节），并由此得到
   `MemLp` 函数的平移连续性（第四节）。

两者在 mathlib v4.36 中都**没有**对一般值域空间 `X` 的现成版本（本工程
`LpTools.lpTools_tendsto_eLpNorm_sub_translation` 只有实值函数、`EuclideanSpace`
定义域的版本），故本文件在**抽象赋范空间 `X`** 上一律陈述，最后实例化到
`X = H1ZeroSpace Ω`。

## 二、关于「阶梯函数稠密」

原计划路线是「`SimpleFunc` 稠密 ⟹ 阶梯函数稠密 ⟹ 连续函数稠密」。
这里直接从 mathlib 的连续紧支撑逼近出发
（`MemLp.exists_hasCompactSupport_eLpNorm_sub_le`，它对任意实赋范空间值域、
任意局部紧正则测度空间成立），因为

* 连续紧支撑函数经**逐段常值**逼近即得阶梯函数，故「连续稠密」严格强于「阶梯稠密」；
  后者是前者的推论，不必单独证明；
* 磨光逼近只需要「连续稠密」这一条（`SimpleFunc` 的稠密性 mathlib 已有，
  见 `MeasureTheory.MemLp.exists_simpleFunc_eLpNorm_sub_lt`）。

## 三、技术要点

* `volume.restrict (Ioo 0 T)` 在 `ℝ` 上是**正则测度**（`osp_regular_restrict_Ioo`），
  这是 mathlib 逼近定理的假设。
* 连续情形的平移连续性**不用**控制收敛定理，而用**一致连续性 + 紧支撑**：
  取 `K = tsupport g + closedBall 0 1`、`K₂ = tsupport g + closedBall 0 2`，
  则 `g` 在紧集 `K₂` 上一致连续，且 `t ∉ K`、`‖h‖ ≤ 1` 时 `g (t - h) = g t = 0`。
  于是 `‖g (· - h) - g‖ ≤ ε` 在 `K` 上、`= 0` 在 `K` 外，从而
  `eLpNorm (g (· - h) - g) 2 volume ≤ ofReal ε * (volume K) ^ (\frac{1}{2})`。
  这条路线避开 `ContinuousENorm` 的实例合成问题（该问题在 `V*` 上真实存在，
  见 `GelfandDeriv.osp_vstarContinuousENorm` 的说明）。
* 值域 `X` **不需要** `MeasurableSpace`/`BorelSpace` 实例：`MemLp`、`eLpNorm`
  只用拓扑一致结构，`Continuous.aestronglyMeasurable` 只用
  `SecondCountableTopologyEither ℝ X`（由 `SecondCountableTopology ℝ` 给出）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal Pointwise

namespace LeanProject.PDE

namespace otherSpaces

variable {n : ℕ}

/-! ## 一、`volume.restrict (Ioo 0 T)` 的正则性 -/

/-- **`volume.restrict (Ioo 0 T)` 是正则测度**。

`volume` 在 `ℝ` 上正则，且 `volume (Ioo 0 T) = ofReal T ≠ ∞`，
故由 `MeasureTheory.Measure.Regular.restrict_of_measure_ne_top` 得。 -/
theorem osp_regular_restrict_Ioo (T : ℝ) :
    (volume.restrict (Set.Ioo (0 : ℝ) T)).Regular := by
  refine MeasureTheory.Measure.Regular.restrict_of_measure_ne_top ?_
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

/-! ## 二、连续紧支撑函数在 `L²(0,T;X)` 中稠密 -/

section Dense

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **连续紧支撑函数在 `L²(0,T;X)` 中稠密**（`eLpNorm` 形式，误差为 `ℝ≥0∞`）。

对 `U ∈ L²(0,T;X)`（即 `MemLp U 2 (volume.restrict (Ioo 0 T))`）与任意 `ε ≠ 0`，
存在连续紧支撑 `g : ℝ → X`，使 `‖U - g‖_{L²(0,T;X)} ≤ ε` 且 `g ∈ L²(0,T;X)`。

这是 mathlib `MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le`
在 `α = ℝ`、`μ = volume.restrict (Ioo 0 T)` 处的实例化；该定理要求 `α` 局部紧、
`μ` 正则，`E` 为实赋范空间（**不需要** `E` 上的可测空间结构）。
注意 `g` 的紧支撑**不必**落在 `(0,T)` 内：测度只在 `(0,T)` 上取，`g` 在区间外的取值
不影响 `eLpNorm`；磨光时用零延拓处理边界（见第四节）。 -/
theorem osp_memLpTime_exists_continuous_eLpNorm_sub_le {T : ℝ} {U : ℝ → X}
    (hU : MemLp U 2 (volume.restrict (Set.Ioo 0 T))) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : ℝ → X, HasCompactSupport g ∧
      eLpNorm (U - g) 2 (volume.restrict (Set.Ioo 0 T)) ≤ ε ∧
      Continuous g ∧ MemLp g 2 (volume.restrict (Set.Ioo 0 T)) := by
  have : (volume.restrict (Set.Ioo (0 : ℝ) T)).Regular := osp_regular_restrict_Ioo T
  exact MemLp.exists_hasCompactSupport_eLpNorm_sub_le (p := 2) (by norm_num) hU hε

/-- 把 `ε : ℝ` 换成 `ℝ≥0∞` 的严格不等式形式（磨光的 ε 论证用这一版）。 -/
theorem osp_memLpTime_exists_continuous_eLpNorm_sub_lt {T : ℝ} {U : ℝ → X}
    (hU : MemLp U 2 (volume.restrict (Set.Ioo 0 T))) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → X, HasCompactSupport g ∧
      eLpNorm (U - g) 2 (volume.restrict (Set.Ioo 0 T)) < ENNReal.ofReal ε ∧
      Continuous g ∧ MemLp g 2 (volume.restrict (Set.Ioo 0 T)) := by
  obtain ⟨g, hk, hle, hc, hm⟩ :=
    osp_memLpTime_exists_continuous_eLpNorm_sub_le hU
      (ε := ENNReal.ofReal (ε / 2)) (by positivity)
  refine ⟨g, hk, lt_of_le_of_lt hle ?_, hc, hm⟩
  rw [ENNReal.ofReal_lt_ofReal_iff hε]
  linarith

end Dense

/-! ## 三、平移连续性：连续紧支撑情形 -/

section Translation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
/-- `‖x‖ₑ = ENNReal.ofReal ‖x‖`。

用来把 `eLpNorm` 的 `ℝ≥0∞` 值估计化成普通实值不等式，从而完全绕开
`ContinuousENorm X` 的实例合成。 -/
theorem osp_eNorm_eq_ofReal (x : X) : ‖x‖ₑ = ENNReal.ofReal ‖x‖ := by
  rw [eNorm_eq_nnNorm, ← coe_nnNorm x, ENNReal.ofReal_coe_nnreal]

/-- **夹逼：把 `ℝ≥0∞` 值的上界化成 `Tendsto`**。

若 `F h ≤ ofReal ε * c` 对一切 `ε > 0` 最终成立（`c ≠ ∞`），则 `F h → 0`。
这是「一致连续 ⟹ `eLpNorm` 收敛」的桥梁。 -/
theorem osp_tendsto_zero_of_eventually_le_mul {F : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ hh in 𝓝 (0 : ℝ), F hh ≤ ENNReal.ofReal ε * c) :
    Tendsto F (𝓝 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  by_cases ha_top : a = ⊤
  · exact Eventually.of_forall fun hh => ha_top ▸ le_top
  · have ha_ne : a ≠ 0 := ne_of_gt ha
    have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha_ne ha_top
    have hc_le : 0 ≤ c.toReal := ENNReal.toReal_nonneg
    refine (h (a.toReal / (2 * (c.toReal + 1))) (by positivity)).mono ?_
    intro hh hle
    have hmain : a.toReal / (2 * (c.toReal + 1)) * c.toReal ≤ a.toReal := by
      have hkey : c.toReal / (c.toReal + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      calc a.toReal / (2 * (c.toReal + 1)) * c.toReal
          = a.toReal / 2 * (c.toReal / (c.toReal + 1)) := by
            field_simp
        _ ≤ a.toReal / 2 * 1 := mul_le_mul_of_nonneg_left hkey (by positivity)
        _ ≤ a.toReal := by linarith
    have h1 : ENNReal.ofReal (a.toReal / (2 * (c.toReal + 1))) * c
        = ENNReal.ofReal (a.toReal / (2 * (c.toReal + 1)) * c.toReal) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hc]
    calc F hh ≤ ENNReal.ofReal (a.toReal / (2 * (c.toReal + 1))) * c := hle
      _ = ENNReal.ofReal (a.toReal / (2 * (c.toReal + 1)) * c.toReal) := h1
      _ ≤ ENNReal.ofReal a.toReal := ENNReal.ofReal_le_ofReal hmain
      _ = a := ENNReal.ofReal_toReal ha_top

omit [NormedSpace ℝ X] in
/-- **连续紧支撑 `X` 值函数的平移在 `L²(ℝ;X)` 中连续**。

证明见文件头的技术说明：一致连续性（在紧集 `tsupport g + closedBall 0 2` 上）
给出 `∀ t ∈ K = tsupport g + closedBall 0 1`，`‖g (t - h) - g t‖ ≤ ε`（`‖h‖` 小）；
`t ∉ K` 时 `g (t - h) = g t = 0`。于是
`eLpNorm (g (· - h) - g) 2 volume ≤ ofReal ε * (volume K) ^ (\frac{1}{2})`，
用 `osp_tendsto_zero_of_eventually_le_mul` 收尾。 -/
theorem osp_tendsto_eLpNorm_sub_translation_of_continuous {g : ℝ → X}
    (hgc : Continuous g) (hgk : HasCompactSupport g) :
    Tendsto (fun h : ℝ => eLpNorm (fun t => g (t - h) - g t) 2 volume) (𝓝 0) (𝓝 0) := by
  classical
  have hKc : IsCompact (tsupport g) := hgk
  set K : Set ℝ := tsupport g + Metric.closedBall (0 : ℝ) 1 with hKdef
  set K2 : Set ℝ := tsupport g + Metric.closedBall (0 : ℝ) 2 with hK2def
  have hKcpt : IsCompact K := by
    rw [hKdef]
    exact hKc.add (isCompact_closedBall (0 : ℝ) 1)
  have hK2cpt : IsCompact K2 := by
    rw [hK2def]
    exact hKc.add (isCompact_closedBall (0 : ℝ) 2)
  have hKmeas : NullMeasurableSet K volume := hKcpt.isClosed.measurableSet.nullMeasurableSet
  have hsub : K ⊆ K2 := by
    rw [hKdef, hK2def]
    exact Set.add_subset_add_left (Metric.closedBall_subset_closedBall (by norm_num))
  -- 球成员的 `|·|` 形式
  have hball_mem : ∀ r : ℝ, 0 ≤ r → (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) r := by
    intro r hr
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_zero]
    exact hr
  have hmemK : ∀ {t : ℝ}, t ∈ tsupport g → t ∈ K := by
    intro t ht
    rw [hKdef]
    simpa using Set.add_mem_add ht (hball_mem 1 zero_le_one)
  -- 一致连续性
  have huc : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K2, ∀ y ∈ K2, dist x y < δ → dist (g x) (g y) < ε := by
    have h := hK2cpt.uniformContinuousOn_of_continuous hgc.continuousOn
    rw [Metric.uniformContinuousOn_iff] at h
    exact h
  -- `t ∉ K`、`‖h‖ ≤ 1` 时 `g (t - h) = g t = 0`
  have hzero : ∀ h : ℝ, ‖h‖ ≤ 1 → ∀ t, t ∉ K → g (t - h) - g t = 0 := by
    intro h hh t ht
    have ht1 : t ∉ tsupport g := fun hmem => ht (hmemK hmem)
    have ht2 : t - h ∉ tsupport g := by
      intro hmem
      apply ht
      rw [hKdef]
      have hb : h ∈ Metric.closedBall (0 : ℝ) 1 := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        exact hh
      simpa using Set.add_mem_add hmem hb
    rw [image_eq_zero_of_notMem_tsupport ht2, image_eq_zero_of_notMem_tsupport ht1, sub_self]
  -- 逐点界
  have hpoint : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (0 : ℝ),
      ∀ t ∈ K, ‖g (t - h) - g t‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ0, hδ⟩ := huc ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ0 zero_lt_one)] with h hh
    have hhd : ‖h‖ < min δ 1 := by
      have h2 := Metric.mem_ball.mp hh
      rw [Real.dist_eq, sub_zero] at h2
      exact h2
    have hh1 : ‖h‖ ≤ 1 := (le_of_lt hhd).trans (min_le_right _ _)
    have hhδ : ‖h‖ < δ := hhd.trans_le (min_le_left _ _)
    intro t ht
    have htK2 : t ∈ K2 := hsub ht
    have hthK2 : t - h ∈ K2 := by
      have ht' : t ∈ tsupport g + Metric.closedBall (0 : ℝ) 1 := by
        rw [← hKdef]
        exact ht
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp ht'
      have hb' : ‖b‖ ≤ 1 := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hb
        exact hb
      rw [hK2def]
      have heq : a + b - h = a + (b - h) := by ring
      rw [heq]
      refine Set.add_mem_add ha ?_
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      calc |b - h| ≤ ‖b‖ + ‖h‖ := norm_sub_le b h
        _ ≤ 1 + 1 := by linarith
        _ = 2 := by norm_num
    have hdist : dist t (t - h) < δ := by
      rw [dist_eq_norm, show t - (t - h) = h by ring]
      exact hhδ
    have hres := hδ t htK2 (t - h) hthK2 hdist
    rw [dist_comm, dist_eq_norm] at hres
    exact le_of_lt hres
  -- 常数 `c = (volume K) ^ (\frac{1}{2})` 有限
  have hc : (volume K) ^ (1 / (2 : ℝ)) ≠ ⊤ := by
    refine ne_of_lt ?_
    rw [ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact hKcpt.measure_lt_top
  refine osp_tendsto_zero_of_eventually_le_mul hc ?_
  intro ε hε
  filter_upwards [hpoint ε hε,
    Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with h hpt hh
  have hh1 : ‖h‖ ≤ 1 := by
    have h2 := Metric.mem_closedBall.mp hh
    rw [Real.dist_eq, sub_zero] at h2
    exact h2
  -- 逐点 `‖g (t - h) - g t‖ ≤ K.indicator (fun _ => ε) t`
  have hpt' : ∀ t : ℝ, ‖g (t - h) - g t‖ ≤ K.indicator (fun _ => ε) t := by
    intro t
    by_cases ht : t ∈ K
    · rw [Set.indicator_of_mem ht]
      exact hpt t ht
    · rw [Set.indicator_of_notMem ht, hzero h hh1 t ht, norm_zero]
  have hstep : eLpNorm (fun t => g (t - h) - g t) 2 volume ≤
      eLpNorm (K.indicator (fun _ : ℝ => ε)) 2 volume := by
    refine eLpNorm_mono_real ?_ hpt'
    exact (hgc.comp (continuous_id.sub continuous_const)).sub hgc |>.aestronglyMeasurable
  refine hstep.trans ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (μ := volume) (p := 2)
    (f := fun _ : ℝ => ε) (s := K) hKmeas]
  rw [eLpNorm_const' ε (by norm_num) (by norm_num), osp_eNorm_eq_ofReal,
    Real.norm_of_nonneg hε.le, Measure.restrict_apply_univ]
  norm_num

/-! ## 四、一般 `MemLp` 函数的平移连续性与零延拓 -/

/-- **把定义在 `(0,T)` 上的曲线零延拓到 `ℝ`**（区间外取 `0`）。

磨光 `ρ_ε * U` 在整个 `ℝ` 上做，边界效应即由此延拓编码：
`ρ_ε * U` 在 `t` 附近只看到 `U` 在 `(0,T)` 内的值，与 `U` 在区间外为 `0` 的约定一致。 -/
noncomputable def ospTimeZeroExtend (T : ℝ) (U : ℝ → X) : ℝ → X :=
  (Set.Ioo 0 T).indicator U

omit [NormedSpace ℝ X] in
/-- 零延拓在区间内等于原函数。 -/
theorem ospTimeZeroExtend_of_mem {T : ℝ} {U : ℝ → X} {t : ℝ}
    (ht : t ∈ Set.Ioo 0 T) : ospTimeZeroExtend T U t = U t :=
  Set.indicator_of_mem ht U

omit [NormedSpace ℝ X] in
/-- 零延拓在区间外为零。 -/
theorem ospTimeZeroExtend_of_notMem {T : ℝ} {U : ℝ → X} {t : ℝ}
    (ht : t ∉ Set.Ioo 0 T) : ospTimeZeroExtend T U t = 0 :=
  Set.indicator_of_notMem ht U

omit [NormedSpace ℝ X] in
/-- **零延拓的 `L²(ℝ;X)` 范数与 `L²(0,T;X)` 范数相同**：

`MemLp (ospTimeZeroExtend T U) 2 volume ↔ MemLp U 2 (volume.restrict (Ioo 0 T))`。 -/
theorem osp_memLp_ospTimeZeroExtend_iff {T : ℝ} {U : ℝ → X} :
    MemLp (ospTimeZeroExtend T U) 2 volume ↔
      MemLp U 2 (volume.restrict (Set.Ioo 0 T)) := by
  rw [memLp_iff, memLp_iff, ospTimeZeroExtend,
    eLpNorm_indicator_eq_eLpNorm_restrict (μ := volume) (p := 2) (f := U)
      (s := Set.Ioo 0 T) measurableSet_Ioo.nullMeasurableSet]

/-- **`L²(ℝ;X)` 中函数的平移连续**：`‖f (· - h) - f‖_{L²} → 0`（`h → 0`）。

标准 ε 论证：取连续紧支撑 `g` 使 `‖f - g‖` 小，再用三元分解
`f (· - h) - f = (f (· - h) - g (· - h)) + (g (· - h) - g) + (g - f)`；
第一、三项由平移的测度不变性（`measurePreserving_sub_right`）保持，
中间项是第三节的连续紧支撑情形。 -/
theorem osp_tendsto_eLpNorm_sub_translation {f : ℝ → X} (hf : MemLp f 2 volume) :
    Tendsto (fun h : ℝ => eLpNorm (fun t => f (t - h) - f t) 2 volume) (𝓝 0) (𝓝 0) := by
  classical
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  obtain ⟨δ, hδ0, hδa⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ a := by
    by_cases ha_top : a = ⊤
    · exact ⟨1, one_pos, by rw [ha_top]; exact le_top⟩
    · exact ⟨a.toReal, ENNReal.toReal_pos (ne_of_gt ha) ha_top,
        le_of_eq (ENNReal.ofReal_toReal ha_top)⟩
  obtain ⟨g, hgk, hgfg, hgc, hgm⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (p := 2) (by norm_num)
      (ε := ENNReal.ofReal (δ / 4)) (by positivity)
  have hgt := osp_tendsto_eLpNorm_sub_translation_of_continuous hgc hgk
  rw [ENNReal.tendsto_nhds_zero] at hgt
  filter_upwards [hgt (ENNReal.ofReal (δ / 2)) (by positivity)] with h hh
  have hdecomp : (fun t => f (t - h) - f t) =
      fun t => (f (t - h) - g (t - h)) + (g (t - h) - g t) + (g t - f t) := by
    funext t
    abel
  have hEq1 : eLpNorm (fun t => f (t - h) - g (t - h)) 2 volume
      = eLpNorm (fun t => f t - g t) 2 volume := by
    have hmp : MeasurePreserving (fun t : ℝ => t - h) volume volume :=
      measurePreserving_sub_right volume h
    have h := eLpNorm_comp_measurePreserving (p := 2) (μ := volume) (ν := volume)
      (f := fun t : ℝ => t - h) (g := fun t => f t - g t)
      (hf.aestronglyMeasurable.sub hgm.aestronglyMeasurable) hmp
    simpa only [Function.comp_def] using h
  have hEq2 : eLpNorm (fun t => g t - f t) 2 volume
      = eLpNorm (fun t => f t - g t) 2 volume :=
    eLpNorm_sub_comm (fun t => g t) (fun t => f t) 2 volume
  rw [hdecomp]
  calc eLpNorm (fun t => (f (t - h) - g (t - h)) + (g (t - h) - g t) + (g t - f t)) 2 volume
      ≤ eLpNorm (fun t => (f (t - h) - g (t - h)) + (g (t - h) - g t)) 2 volume
        + eLpNorm (fun t => g t - f t) 2 volume := eLpNorm_add_le (by norm_num)
    _ ≤ (eLpNorm (fun t => f (t - h) - g (t - h)) 2 volume
        + eLpNorm (fun t => g (t - h) - g t) 2 volume)
        + eLpNorm (fun t => g t - f t) 2 volume := by
        gcongr
        exact eLpNorm_add_le (by norm_num)
    _ = eLpNorm (fun t => f t - g t) 2 volume + eLpNorm (fun t => g (t - h) - g t) 2 volume
        + eLpNorm (fun t => f t - g t) 2 volume := by rw [hEq1, hEq2]
    _ ≤ ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 4) := by
        refine add_le_add (add_le_add ?_ hh) ?_
        · exact hgfg
        · exact hgfg
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ a := hδa

/-- **`L²(0,T;X)` 中函数的平移连续**（零延拓形式）：对 `U ∈ L²(0,T;X)`，
`‖U (· - h) - U‖_{L²(0,T;X)} → 0`，写成零延拓在 `L²(ℝ;X)` 中的收敛。

这是磨光逼近（`ρ_ε * U → U`）实际使用的形式：卷积在整个 `ℝ` 上做，
而 `ospTimeZeroExtend T U` 与 `U` 在 `(0,T)` 上相同、在区间外为 `0`。 -/
theorem osp_tendsto_eLpNorm_sub_translation_restrict {T : ℝ} {U : ℝ → X}
    (hU : MemLp U 2 (volume.restrict (Set.Ioo 0 T))) :
    Tendsto (fun h : ℝ => eLpNorm (fun t =>
      ospTimeZeroExtend T U (t - h) - ospTimeZeroExtend T U t) 2 volume) (𝓝 0) (𝓝 0) :=
  osp_tendsto_eLpNorm_sub_translation (osp_memLp_ospTimeZeroExtend_iff.mpr hU)


end Translation


/-! ## 五、实例化到 `V = H^1_0(Ω)` -/

section H1Zero

/-- **连续紧支撑函数在 `L²(0,T;H^1_0(Ω))` 中稠密**（`V` 值版本）。 -/
theorem h1z_memLpTime_exists_continuous_eLpNorm_sub_le
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {U : ℝ → H1ZeroSpace Ω}
    (hU : MemLpTime 2 T U) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : ℝ → H1ZeroSpace Ω, HasCompactSupport g ∧
      eLpNorm (U - g) 2 (volume.restrict (Set.Ioo 0 T)) ≤ ε ∧
      Continuous g ∧ MemLpTime 2 T g :=
  osp_memLpTime_exists_continuous_eLpNorm_sub_le hU hε

/-- **`t ↦ h1zMkTime Ω (u t)` 的平移在 `L²(0,T;V)` 中连续**。

`h1zMkTime Ω (u t)` 是 `MemL2H1ZeroTime` 给出的 `V` 值曲线
（`h1z_memLpTime_h1zMkTime`），这是磨光 `ρ_ε * U` 收敛所需的平移连续性。 -/
theorem h1z_tendsto_eLpNorm_sub_translation_mkTime
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u) :
    Tendsto (fun h : ℝ => eLpNorm (fun t =>
      ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)) (t - h) -
        ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)) t) 2 volume) (𝓝 0) (𝓝 0) :=
  osp_tendsto_eLpNorm_sub_translation_restrict (h1z_memLpTime_h1zMkTime hu)

end H1Zero

end otherSpaces

end LeanProject.PDE
