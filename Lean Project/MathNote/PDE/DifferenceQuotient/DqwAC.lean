import MathNote.PDE.DifferenceQuotient.DqwAclCore
import MathNote.PDE.Tools.NormalACL

/-!
# 一维差商有界 ⟹ 绝对连续（Evans 5.8.2 「(ii) ⟹ (i)」的一维情形）

本文件给出 `DifferenceQuotientW1p.memW1p_of_diffQuot_bounded` 所需的一维核心：

若 `v : ℝ → ℝ` 局部可积、`1 < p < ∞`，且沿一列 `h k → 0`（`h k ≠ 0`）有统一的 `Lᵖ` 界

`‖D^{h_k} v‖_{Lᵖ(ℝ)} ≤ C`，

则存在 `F : ℝ → ℝ`，使

1. `F` 在每个 `[a,b]` 上绝对连续；
2. `F =ᵐ v`；
3. `‖F'‖_{Lᵖ} ≤ C`（`F'` 取 `deriv F`）；
4. 线段公式 `F b - F a = ∫_a^b F'`；
5. 弱导数恒等式 `∫ v ψ' = -∫ F' ψ`（`ψ` 光滑紧支撑）。

## 证明路线（全部为初等方法，不需要弱紧性、不需要极大函数）

* **第 1 节**：区间积分的 Hölder 估计
  `|∫_s^t f| ≤ (∫‖f‖^r)^{1/r} |t-s|^{1/q}`（`r = p.toReal`，`q = r'`）。
* **第 2 节**：平均差商 `W_k = dqwAvg v (h k)` 的统一 Hölder 界
  （由 `dqwAvg_sub` 把差换成 `∫ D^{h_k}v`，再用第 1 节）。
* **第 3 节**：`F := limsup_k W_k`。由统一 Hölder 界，`F` 逐点有限且 Hölder；
  由 `dqwAvg_tendsto_ae`，`F =ᵐ v`。
* **第 4 节**：`F` 绝对连续。对互不相交区间族，把 `∑|F(y_i)-F(x_i)|` 用「好点」
  （`W_k` 收敛的点，稠密）逼近，再用
  `∑_i |∫_{I_i} D^{h_k}v| ≤ ∫_{⋃ I_i} |D^{h_k}v| ≤ C |⋃ I_i|^{1/q}`。
  **这一步不需要极大函数**：只要一致 `Lᵖ` 界在「区间并」上积分。
* **第 5 节**：`‖F'‖_{Lᵖ} ≤ C`。由 `F =ᵐ v` 得 `D^{h_k} v = Δ_{h_k} F` a.e.；
  后者逐点收敛到 `F'`（可数多个零测集的并仍是零测集），再用 Fatou。
* **第 6 节**：`F'` 的局部可积性、线段公式与弱导数恒等式（AC 分部积分）。

## 记号

`dqwDQ1 h v t = (v (t+h) - v t)/h`，`dqwAvg v h t = (∫_0^{t+h} v - ∫_0^t v)/h`
（见 `DqwAclCore.lean`）；`dqwAvg_sub` 说 `dqwAvg v h t - dqwAvg v h s = ∫_s^t D^h v`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {v : ℝ → ℝ}

/-! ## 1. 区间积分的 Hölder 估计 -/

/-- `(eLpNorm f p μ).toReal = (∫ ‖f‖^{p.toReal} ∂μ) ^ (1 / p.toReal)`。

这是 `eLpNorm` 的 `∫⁻` 表示（`eLpNorm_eq_lintegral_rpow_eNorm_toReal`）取 `toReal`
并换回实积分的版本。 -/
theorem dqw_eLpNorm_toReal_eq {f : ℝ → ℝ} {p : ℝ≥0∞} {μ : Measure ℝ}
    (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f p μ).toReal = (∫ x, ‖f x‖ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf, ← ENNReal.toReal_rpow]
  have hcongr : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ
      = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p.toReal) ∂μ := by
    apply lintegral_congr
    intro x
    rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]
  rw [hcongr]
  congr 1
  exact (integral_eq_lintegral_of_nonneg_ae (μ := μ)
    (f := fun x => ‖f x‖ ^ p.toReal)
    (by filter_upwards with x; exact Real.rpow_nonneg (norm_nonneg _) _)
    (hf.norm.aemeasurable.pow_const _).aestronglyMeasurable).symm

/-- **区间积分的 Hölder 估计**：若 `‖f‖_{Lᵖ(ℝ)} ≤ C`，则对 `s ≤ t`
`|∫_s^t f| ≤ C |t-s|^{1/q}`，其中 `q` 是 `p.toReal` 的共轭指数。 -/
theorem dqw_interval_integral_abs_le {f : ℝ → ℝ} {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : eLpNorm f p volume ≤ ENNReal.ofReal C)
    {s t : ℝ} (hst : s ≤ t) :
    |∫ u in s..t, f u| ≤ C * (t - s) ^ (1 / Real.conjExponent p.toReal) := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp1)
  have hr1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr (by simpa using hp1)
  have hr0 : 0 < p.toReal := lt_trans zero_lt_one hr1
  have hqr : p.toReal.HolderConjugate (Real.conjExponent p.toReal) :=
    Real.HolderConjugate.conjExponent hr1
  have hsum : 1 / p.toReal + 1 / Real.conjExponent p.toReal = 1 := by
    simpa using hqr.one_div_add_one_div
  have hqpos : 0 < Real.conjExponent p.toReal := hqr.symm.pos
  have hmem : MemLp f p volume := memLp_iff.mpr (lt_of_le_of_lt hC ENNReal.ofReal_lt_top)
  have hmemI : MemLp f p (volume.restrict (Set.Ioc s t)) :=
    hmem.mono_measure Measure.restrict_le_self
  have hmono : eLpNorm f p (volume.restrict (Set.Ioc s t)) ≤ eLpNorm f p volume :=
    eLpNorm_mono_measure f Measure.restrict_le_self
  have hfinI : eLpNorm f p (volume.restrict (Set.Ioc s t)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmono.trans hC)
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc s t)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  -- Hölder
  have hmem_norm : MemLp (fun u => ‖f u‖) (ENNReal.ofReal p.toReal)
      (volume.restrict (Set.Ioc s t)) := by
    have h : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hptop
    rw [h]
    exact hmemI.norm
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := volume.restrict (Set.Ioc s t)) (p := p.toReal) (q := Real.conjExponent p.toReal)
    hqr (f := fun u => ‖f u‖) (g := fun _ => (1 : ℝ))
    (by filter_upwards with u; exact norm_nonneg _)
    (by filter_upwards with u; exact zero_le_one) hmem_norm (memLp_const (1 : ℝ))
  -- 第一个因子 ≤ C
  have hF1 : (∫ u, ‖f u‖ ^ p.toReal ∂(volume.restrict (Set.Ioc s t))) ^
      (1 / p.toReal) ≤ C := by
    rw [← dqw_eLpNorm_toReal_eq hp0 hptop hmemI.aestronglyMeasurable]
    calc (eLpNorm f p (volume.restrict (Set.Ioc s t))).toReal
        ≤ (ENNReal.ofReal C).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmono.trans hC)
      _ = C := ENNReal.toReal_ofReal hC0
  -- 第二个因子 = (t-s)^{1/q}
  have hF2 : (∫ u, (1 : ℝ) ^ Real.conjExponent p.toReal ∂
        (volume.restrict (Set.Ioc s t))) ^ (1 / Real.conjExponent p.toReal) =
      (t - s) ^ (1 / Real.conjExponent p.toReal) := by
    have h1 : ∫ u, (1 : ℝ) ^ Real.conjExponent p.toReal ∂
        (volume.restrict (Set.Ioc s t)) = t - s := by
      rw [integral_const, smul_eq_mul, Real.one_rpow, mul_one, Measure.real_def,
        Measure.restrict_apply_univ, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith)]
    rw [h1]
  calc |∫ u in s..t, f u| ≤ ∫ u in s..t, ‖f u‖ :=
        intervalIntegral.abs_integral_le_integral_abs hst
    _ = ∫ u, ‖f u‖ * 1 ∂(volume.restrict (Set.Ioc s t)) := by
        rw [intervalIntegral.integral_of_le hst]
        simp only [mul_one]
    _ ≤ (∫ u, ‖f u‖ ^ p.toReal ∂(volume.restrict (Set.Ioc s t))) ^ (1 / p.toReal) *
          (∫ u, (1 : ℝ) ^ Real.conjExponent p.toReal ∂
            (volume.restrict (Set.Ioc s t))) ^ (1 / Real.conjExponent p.toReal) := hholder
    _ = (∫ u, ‖f u‖ ^ p.toReal ∂(volume.restrict (Set.Ioc s t))) ^ (1 / p.toReal) *
          (t - s) ^ (1 / Real.conjExponent p.toReal) := by rw [hF2]
    _ ≤ C * (t - s) ^ (1 / Real.conjExponent p.toReal) :=
        mul_le_mul_of_nonneg_right hF1 (Real.rpow_nonneg (by linarith) _)


/-! ## 2. 平均差商的统一 Hölder 界 -/

/-- **平均差商的统一 Hölder 界**：若 `‖D^{h_k} v‖_{Lᵖ} ≤ C` 对一切 `k` 成立（`h k ≠ 0`），
则 `t ↦ dqwAvg v (h k) t` 关于 `k` 一致地 Hölder 连续，指数 `1/q`（`q` 为 `p.toReal` 的
共轭指数），常数 `C`。 -/
theorem dqwAvg_holder_bound (hv : LocallyIntegrable v volume) {p : ℝ≥0∞} (hp1 : 1 < p)
    (hptop : p ≠ ⊤) {C : ℝ} (hC0 : 0 ≤ C) {h : ℕ → ℝ} (hh : ∀ k, h k ≠ 0)
    (hC : ∀ k, eLpNorm (dqwDQ1 (h k) v) p (volume : Measure ℝ) ≤ ENNReal.ofReal C)
    (k : ℕ) (s t : ℝ) :
    |dqwAvg v (h k) t - dqwAvg v (h k) s| ≤
      C * |t - s| ^ (1 / Real.conjExponent p.toReal) := by
  rcases le_total s t with hst | hst
  · rw [dqwAvg_sub hv (hh k) s t, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - s)]
    exact dqw_interval_integral_abs_le hp1 hptop hC0 (hC k) hst
  · rw [abs_sub_comm, dqwAvg_sub hv (hh k) t s,
      abs_of_nonpos (by linarith : t - s ≤ 0), neg_sub]
    exact dqw_interval_integral_abs_le hp1 hptop hC0 (hC k) hst

/-! ## 3. `limsup` 代表元：有限性、Hölder 性、与 `v` 的 a.e. 相等 -/

/-- 收敛数列有界。 -/
theorem dqw_bounded_of_tendsto {u : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto u atTop (nhds L)) : ∃ M : ℝ, ∀ k, |u k| ≤ M := by
  have hev : ∀ᶠ k in atTop, |u k - L| < 1 :=
    hu.eventually (Metric.ball_mem_nhds L zero_lt_one)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨|L| + 1 + ∑ j ∈ Finset.range N, |u j|, fun k => ?_⟩
  rcases lt_or_ge k N with hk | hk
  · have h1 : |u k| ≤ ∑ j ∈ Finset.range N, |u j| :=
      Finset.single_le_sum (f := fun j => |u j|) (fun j _ => abs_nonneg _)
        (Finset.mem_range.mpr hk)
    have h2 : (0 : ℝ) ≤ |L| + 1 := by positivity
    linarith
  · have h1 : |u k - L| < 1 := hN k hk
    have h2 : |u k| ≤ |L| + |u k - L| := by
      calc |u k| = |(u k - L) + L| := by ring_nf
        _ ≤ |u k - L| + |L| := abs_add_le _ _
        _ = |L| + |u k - L| := by ring
    have h3 : (0 : ℝ) ≤ ∑ j ∈ Finset.range N, |u j| :=
      Finset.sum_nonneg (fun j _ => abs_nonneg _)
    linarith

/-- 若 `|u k| ≤ M` 对一切 `k` 成立，则 `u` 在 `atTop` 下有界且下有界。 -/
theorem dqw_isBoundedUnder_of_abs_le {u : ℕ → ℝ} {M : ℝ} (hM : ∀ k, |u k| ≤ M) :
    IsBoundedUnder (· ≤ ·) (atTop : Filter ℕ) u ∧
      IsCoboundedUnder (· ≤ ·) (atTop : Filter ℕ) u := by
  constructor
  · exact ⟨M, Filter.eventually_map.mpr
      (Filter.Eventually.of_forall fun k => (abs_le.mp (hM k)).2)⟩
  · refine ⟨-M, fun a ha => ?_⟩
    rw [Filter.eventually_map] at ha
    obtain ⟨k, hk⟩ := ha.exists
    exact le_trans (abs_le.mp (hM k)).1 hk

/-- 收敛数列的 `limsup` 等于其极限。 -/
theorem dqw_limsup_eq_of_tendsto {u : ℕ → ℝ} {L M : ℝ} (hM : ∀ k, |u k| ≤ M)
    (hu : Tendsto u atTop (nhds L)) : limsup u atTop = L := by
  obtain ⟨hb, hcb⟩ := dqw_isBoundedUnder_of_abs_le hM
  refine le_antisymm ?_ ?_
  · refine (Filter.limsup_le_iff' (u := u) (f := atTop) hcb hb).mpr fun y hy => ?_
    exact (hu.eventually (isOpen_Iio.mem_nhds hy)).mono fun k hk => le_of_lt hk
  · refine (Filter.le_limsup_iff' (u := u) (f := atTop) hcb hb).mpr fun y hy => ?_
    exact (hu.eventually (isOpen_Ioi.mem_nhds hy)).frequently.mono fun k hk => le_of_lt hk

/-- **`limsup` 的 Hölder 性**：若 `W k` 关于 `k` 一致 Hölder（常数 `C`，指数 `α`）、
逐点有界，且 `F t = limsup_k W k t`，则 `F` 也满足同一 Hölder 界。 -/
theorem dqw_limsup_holder {W : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hF : ∀ t, F t = limsup (fun k => W k t) atTop) {C α : ℝ} (hC0 : 0 ≤ C)
    (hHolder : ∀ k s t, |W k t - W k s| ≤ C * |t - s| ^ α)
    (hBdd : ∀ t, ∃ M : ℝ, ∀ k, |W k t| ≤ M) (s t : ℝ) :
    |F t - F s| ≤ C * |t - s| ^ α := by
  have hK : 0 ≤ C * |t - s| ^ α := mul_nonneg hC0 (Real.rpow_nonneg (abs_nonneg _) _)
  have key : ∀ x y : ℝ, F x ≤ F y + C * |x - y| ^ α := by
    intro x y
    obtain ⟨Mx, hMx⟩ := hBdd x
    obtain ⟨hb, hcb⟩ := dqw_isBoundedUnder_of_abs_le hMx
    rw [hF x]
    refine (Filter.limsup_le_iff' (u := fun k => W k x) (f := atTop) hcb hb).mpr fun z hz => ?_
    have hzy : F y < z - C * |x - y| ^ α := by linarith
    obtain ⟨My, hMy⟩ := hBdd y
    obtain ⟨hb', hcb'⟩ := dqw_isBoundedUnder_of_abs_le hMy
    have hls : limsup (fun k => W k y) atTop ≤ F y := le_of_eq (hF y).symm
    have hev : ∀ᶠ k in atTop, W k y ≤ z - C * |x - y| ^ α :=
      (Filter.limsup_le_iff' (u := fun k => W k y) (f := atTop) hcb' hb').mp hls _ hzy
    filter_upwards [hev] with k hk
    have h1 := hHolder k y x
    have h2 : W k x ≤ W k y + C * |x - y| ^ α := by
      have := (abs_le.mp h1).2
      linarith
    linarith
  have h1 := key t s
  have h2 := key s t
  have h3 : |t - s| = |s - t| := abs_sub_comm _ _
  rw [← h3] at h2
  rw [abs_le]
  constructor <;> linarith

/-- 由一点处的收敛性与统一 Hölder 界，得到逐点有界性。 -/
theorem dqw_pointwise_bounded_of_holder {W : ℕ → ℝ → ℝ} {C α : ℝ} (hC0 : 0 ≤ C)
    (hHolder : ∀ k s t, |W k t - W k s| ≤ C * |t - s| ^ α)
    {t₀ : ℝ} {L : ℝ} (hconv : Tendsto (fun k => W k t₀) atTop (nhds L)) (t : ℝ) :
    ∃ M : ℝ, ∀ k, |W k t| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := dqw_bounded_of_tendsto hconv
  refine ⟨M₀ + C * |t - t₀| ^ α, fun k => ?_⟩
  have h1 := hHolder k t₀ t
  have h2 := (abs_le.mp h1).2
  have h3 : |W k t| ≤ |W k t₀| + |W k t - W k t₀| := by
    calc |W k t| = |W k t₀ + (W k t - W k t₀)| := by ring_nf
      _ ≤ |W k t₀| + |W k t - W k t₀| := abs_add_le _ _
  linarith [hM₀ k]

/-- 由 `t < η^{1/α}` 得 `t^α < η`（`t ≥ 0`，`η > 0`，`α > 0`）。 -/
theorem dqw_rpow_lt_of_lt_rpow {η t α : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (hη : 0 < η)
    (h : t < η ^ (1 / α)) : t ^ α < η := by
  have h' : t < η ^ α⁻¹ := by simpa [one_div] using h
  calc t ^ α < (η ^ α⁻¹) ^ α := Real.rpow_lt_rpow ht h' hα
    _ = η := by
        rw [← Real.rpow_mul (le_of_lt hη), inv_mul_cancel₀ hα.ne', Real.rpow_one]

set_option maxHeartbeats 1600000 in
/-- Hölder 连续 ⟹ 连续（显式 `ε`-`δ`）。 -/
theorem dqw_continuous_of_holder {F : ℝ → ℝ} {C α : ℝ} (hC0 : 0 ≤ C) (hα0 : 0 < α)
    (h : ∀ s t, |F t - F s| ≤ C * |t - s| ^ α) : Continuous F := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hC1 : 0 < C + 1 := by linarith
  refine ⟨min 1 ((ε / (C + 1)) ^ (1 / α)), ?_, fun y hy => ?_⟩
  · exact lt_min one_pos (Real.rpow_pos_of_pos (div_pos hε hC1) _)
  · rw [Real.dist_eq]
    have h1 : |y - x| < min 1 ((ε / (C + 1)) ^ (1 / α)) := hy
    have h2 : |y - x| < 1 := lt_of_lt_of_le h1 (min_le_left _ _)
    have h3 : |y - x| < (ε / (C + 1)) ^ (1 / α) := lt_of_lt_of_le h1 (min_le_right _ _)
    have h4 : |y - x| ^ α < ε / (C + 1) :=
      dqw_rpow_lt_of_lt_rpow hα0 (abs_nonneg _) (div_pos hε hC1) h3
    have h5 := h x y
    have h6 : C * |y - x| ^ α ≤ C * (ε / (C + 1)) :=
      mul_le_mul_of_nonneg_left h4.le hC0
    have h7 : C * (ε / (C + 1)) < ε := by
      rw [mul_div_assoc']
      rw [div_lt_iff₀ hC1]
      nlinarith
    calc |F y - F x| ≤ C * |y - x| ^ α := h5
      _ < ε := by linarith


/-- **一般集合上的 Hölder 估计**：若 `‖f‖_{Lᵖ(ℝ)} ≤ C` 且 `volume U < ⊤`，则
`∫_U ‖f‖ ≤ C |U|^{1/q}`，`q = (p.toReal)'`。 -/
theorem dqw_set_integral_abs_le {f : ℝ → ℝ} {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : eLpNorm f p volume ≤ ENNReal.ofReal C)
    {U : Set ℝ} (hU : MeasurableSet U) (hUfin : volume U ≠ ⊤) :
    ∫ x in U, ‖f x‖ ≤ C * (volume U).toReal ^ (1 / Real.conjExponent p.toReal) := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp1)
  have hr1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr (by simpa using hp1)
  have hqr : p.toReal.HolderConjugate (Real.conjExponent p.toReal) :=
    Real.HolderConjugate.conjExponent hr1
  have hmem : MemLp f p volume := memLp_iff.mpr (lt_of_le_of_lt hC ENNReal.ofReal_lt_top)
  have hmemI : MemLp f p (volume.restrict U) := hmem.mono_measure Measure.restrict_le_self
  have hmono : eLpNorm f p (volume.restrict U) ≤ eLpNorm f p volume :=
    eLpNorm_mono_measure f Measure.restrict_le_self
  haveI : IsFiniteMeasure (volume.restrict U) := by
    constructor
    rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]
  have hmem_norm : MemLp (fun u => ‖f u‖) (ENNReal.ofReal p.toReal) (volume.restrict U) := by
    have h : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hptop
    rw [h]
    exact hmemI.norm
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := volume.restrict U) (p := p.toReal) (q := Real.conjExponent p.toReal)
    hqr (f := fun u => ‖f u‖) (g := fun _ => (1 : ℝ))
    (by filter_upwards with u; exact norm_nonneg _)
    (by filter_upwards with u; exact zero_le_one) hmem_norm (memLp_const (1 : ℝ))
  have hF1 : (∫ u, ‖f u‖ ^ p.toReal ∂(volume.restrict U)) ^ (1 / p.toReal) ≤ C := by
    rw [← dqw_eLpNorm_toReal_eq hp0 hptop hmemI.aestronglyMeasurable]
    calc (eLpNorm f p (volume.restrict U)).toReal
        ≤ (ENNReal.ofReal C).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmono.trans hC)
      _ = C := ENNReal.toReal_ofReal hC0
  have hF2 : (∫ u, (1 : ℝ) ^ Real.conjExponent p.toReal ∂(volume.restrict U)) ^
      (1 / Real.conjExponent p.toReal) =
      (volume U).toReal ^ (1 / Real.conjExponent p.toReal) := by
    have h1 : ∫ u, (1 : ℝ) ^ Real.conjExponent p.toReal ∂(volume.restrict U) = (volume U).toReal := by
      rw [integral_const, smul_eq_mul, Real.one_rpow, mul_one, Measure.real_def,
        Measure.restrict_apply_univ]
    rw [h1]
  calc ∫ x in U, ‖f x‖ = ∫ u, ‖f u‖ * 1 ∂(volume.restrict U) := by simp only [mul_one]
    _ ≤ (∫ u, ‖f u‖ ^ p.toReal ∂(volume.restrict U)) ^ (1 / p.toReal) *
          (∫ u, (1 : ℝ) ^ Real.conjExponent p.toReal ∂(volume.restrict U)) ^
            (1 / Real.conjExponent p.toReal) := hholder
    _ = (∫ u, ‖f u‖ ^ p.toReal ∂(volume.restrict U)) ^ (1 / p.toReal) *
          (volume U).toReal ^ (1 / Real.conjExponent p.toReal) := by rw [hF2]
    _ ≤ C * (volume U).toReal ^ (1 / Real.conjExponent p.toReal) :=
        mul_le_mul_of_nonneg_right hF1 (Real.rpow_nonneg ENNReal.toReal_nonneg _)

/-! ## 4. 绝对连续性 -/

/-- **零测集在区间内的补集非空**：若 `volume G = 0` 且 `x ≠ y`，则对任意 `ρ > 0`，
`uIoc x y` 内存在距离 `x` 不超过 `ρ` 且不在 `G` 中的点。 -/
theorem dqw_exists_notMem_uIoc_near {G : Set ℝ} (hG : volume G = 0) {x y : ℝ}
    (hxy : x ≠ y) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z : ℝ, z ∉ G ∧ z ∈ Set.uIoc x y ∧ |z - x| ≤ ρ := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · -- x < y
    set s : ℝ := min ρ ((y - x) / 2) with hs
    have hs0 : 0 < s := lt_min hρ (by linarith)
    have hsρ : s ≤ ρ := min_le_left _ _
    have hsub : Set.Ioo x (x + s) ⊆ Set.uIoc x y := by
      intro z hz
      rw [Set.mem_Ioo] at hz
      rw [Set.uIoc_of_le (le_of_lt hlt), Set.mem_Ioc]
      refine ⟨by linarith, ?_⟩
      have hs2 : s ≤ (y - x) / 2 := min_le_right _ _
      linarith
    have hpos : volume (Set.Ioo x (x + s)) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
    have hne : ∃ z, z ∈ Set.Ioo x (x + s) ∧ z ∉ G := by
      by_contra hcon
      push Not at hcon
      have hsubG : Set.Ioo x (x + s) ⊆ G := fun z hz => hcon z hz
      exact hpos (le_antisymm (le_trans (measure_mono hsubG) (le_of_eq hG)) bot_le)
    obtain ⟨z, hz, hzG⟩ := hne
    refine ⟨z, hzG, hsub hz, ?_⟩
    rw [Set.mem_Ioo] at hz
    rw [abs_of_pos (by linarith : (0 : ℝ) < z - x)]
    linarith
  · -- y < x
    set s : ℝ := min ρ ((x - y) / 2) with hs
    have hs0 : 0 < s := lt_min hρ (by linarith)
    have hsρ : s ≤ ρ := min_le_left _ _
    have hsub : Set.Ioo (x - s) x ⊆ Set.uIoc x y := by
      intro z hz
      rw [Set.mem_Ioo] at hz
      rw [Set.uIoc_of_ge (le_of_lt hgt), Set.mem_Ioc]
      refine ⟨?_, by linarith⟩
      have hs2 : s ≤ (x - y) / 2 := min_le_right _ _
      linarith
    have hpos : volume (Set.Ioo (x - s) x) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
    have hne : ∃ z, z ∈ Set.Ioo (x - s) x ∧ z ∉ G := by
      by_contra hcon
      push Not at hcon
      have hsubG : Set.Ioo (x - s) x ⊆ G := fun z hz => hcon z hz
      exact hpos (le_antisymm (le_trans (measure_mono hsubG) (le_of_eq hG)) bot_le)
    obtain ⟨z, hz, hzG⟩ := hne
    refine ⟨z, hzG, hsub hz, ?_⟩
    rw [Set.mem_Ioo] at hz
    rw [abs_of_neg (by linarith : z - x < 0)]
    linarith

/-- **区间内的「好点对」**：对任意 `x y` 与 `ρ > 0`，存在 `x' y' ∉ G`，分别距离 `x, y`
不超过 `ρ`，且 `uIoc x' y' ⊆ uIoc x y`。 -/
theorem dqw_exists_good_pair {G : Set ℝ} (hG : volume G = 0) (x y : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ x' y' : ℝ, x' ∉ G ∧ y' ∉ G ∧ |x' - x| ≤ ρ ∧ |y' - y| ≤ ρ ∧
      Set.uIoc x' y' ⊆ Set.uIoc x y := by
  rcases eq_or_ne x y with rfl | hxy
  · -- x = y：取一个靠近 x 的好点，x' = y' = z
    have hpos : volume (Set.Ioo (x - ρ) (x + ρ)) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
    have hne : ∃ z, z ∈ Set.Ioo (x - ρ) (x + ρ) ∧ z ∉ G := by
      by_contra hcon
      push Not at hcon
      have hsubG : Set.Ioo (x - ρ) (x + ρ) ⊆ G := fun z hz => hcon z hz
      exact hpos (le_antisymm (le_trans (measure_mono hsubG) (le_of_eq hG)) bot_le)
    obtain ⟨z, hz, hzG⟩ := hne
    rw [Set.mem_Ioo] at hz
    refine ⟨z, z, hzG, hzG, ?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · show Set.uIoc z z ⊆ Set.uIoc x x
      simp
  · obtain ⟨x', hx'G, hx'mem, hx'd⟩ := dqw_exists_notMem_uIoc_near hG hxy hρ
    obtain ⟨y', hy'G, hy'mem, hy'd⟩ :=
      dqw_exists_notMem_uIoc_near hG (Ne.symm hxy) (x := y) (y := x) hρ
    rw [← Set.uIoc_comm x y] at hy'mem
    refine ⟨x', y', hx'G, hy'G, hx'd, hy'd, ?_⟩
    -- 两个端点都在 `uIoc x y = Ioc (min x y) (max x y)` 中，故它们之间的无序区间含于其中
    have hx1 : min x y < x' ∧ x' ≤ max x y := hx'mem
    have hy1 : min x y < y' ∧ y' ≤ max x y := hy'mem
    intro z hz
    exact ⟨lt_trans (lt_min hx1.1 hy1.1) hz.1, le_trans hz.2 (max_le hx1.2 hy1.2)⟩


/-- `uIoc x y = ∅` 蕴含 `x = y`。 -/
theorem dqw_eq_of_uIoc_eq_empty {x y : ℝ} (h : Set.uIoc x y = ∅) : x = y := by
  by_contra hne
  have hmem : (x + y) / 2 ∈ Set.uIoc x y := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Set.uIoc_of_le (le_of_lt hlt), Set.mem_Ioc]
      constructor <;> linarith
    · rw [Set.uIoc_of_ge (le_of_lt hgt), Set.mem_Ioc]
      constructor <;> linarith
  rw [h] at hmem
  exact hmem

/-- `|∫_a^b f| ≤ ∫_{uIoc a b} ‖f‖`。 -/
theorem dqw_abs_intervalIntegral_le_uIoc {f : ℝ → ℝ} (a b : ℝ) :
    |∫ x in a..b, f x| ≤ ∫ x in Set.uIoc a b, ‖f x‖ := by
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab, Set.uIoc_of_le hab]
    calc |∫ x in Set.Ioc a b, f x| ≤ ∫ x in Set.Ioc a b, ‖f x‖ :=
          norm_integral_le_integral_norm (f := f) (μ := volume.restrict (Set.Ioc a b))
      _ = ∫ x in Set.Ioc a b, ‖f x‖ := rfl
  · rw [intervalIntegral.integral_of_ge hba, Set.uIoc_of_ge hba, abs_neg]
    exact norm_integral_le_integral_norm (f := f) (μ := volume.restrict (Set.Ioc b a))

/-- 数值估计：`n * C * ε / (16 (n+1)(C+1)) ≤ ε/16`（`C ≥ 0`，`ε > 0`）。 -/
theorem dqw_nat_mul_bound (n : ℕ) {C ε : ℝ} (hC0 : 0 ≤ C) (hε : 0 < ε) :
    (n : ℝ) * (C * (ε / (16 * ((n : ℝ) + 1) * (C + 1)))) ≤ ε / 16 := by
  have hden : (0 : ℝ) < 16 * ((n : ℝ) + 1) * (C + 1) := by positivity
  have hnC : (n : ℝ) * C ≤ ((n : ℝ) + 1) * (C + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n, hC0]
  have hnum : (n : ℝ) * C * ε ≤ ((n : ℝ) + 1) * (C + 1) * ε := by
    nlinarith [hε.le]
  have hrew : (n : ℝ) * (C * (ε / (16 * ((n : ℝ) + 1) * (C + 1)))) =
      (n : ℝ) * C * ε / (16 * ((n : ℝ) + 1) * (C + 1)) := by
    field_simp
  rw [hrew, show ε / 16 = ((n : ℝ) + 1) * (C + 1) * ε /
    (16 * ((n : ℝ) + 1) * (C + 1)) from by field_simp]
  exact div_le_div_of_nonneg_right hnum hden.le

set_option maxHeartbeats 12000000 in
/-- **一维绝对连续性核心**：设统一差商界 `‖D^{h_k}v‖_{Lᵖ} ≤ C`，`F` 满足指数 `1/q`
的 Hölder 界，且 `F` 在几乎处处的意义下是平均差商的极限（坏集 `G` 零测，`G` 外逐点收敛），
则 `F` 在每个 `[a,b]` 上绝对连续。

证明用 `ε`-`δ` 判据：对互不相交区间族，把端点换成 `G` 外的「好点」（零测集之补稠密），
每个好点对的差用 `∫_{uIoc} ‖D^{h_k}v‖` 控制，求和后用 `uIoc` 的互不相交性把和变成
`∫_{⋃ uIoc}`，再用集合版本的 Hölder 估计。 -/
theorem dqw_absolutelyContinuous_of_diffQuot_bounded
    (hv : LocallyIntegrable v volume) {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {C : ℝ} (hC0 : 0 ≤ C) {h : ℕ → ℝ} (hh : ∀ k, h k ≠ 0)
    (hC : ∀ k, eLpNorm (dqwDQ1 (h k) v) p (volume : Measure ℝ) ≤ ENNReal.ofReal C)
    {F : ℝ → ℝ} (hFholder : ∀ s t, |F t - F s| ≤
      C * |t - s| ^ (1 / Real.conjExponent p.toReal))
    {G : Set ℝ} (hG : volume G = 0)
    (hconvG : ∀ t, t ∉ G → Tendsto (fun k => dqwAvg v (h k) t) atTop (nhds (F t)))
    (a b : ℝ) :
    AbsolutelyContinuousOnInterval F a b := by
  classical
  -- 指数与常数
  have hr1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr (by simpa using hp1)
  have hqr : p.toReal.HolderConjugate (Real.conjExponent p.toReal) :=
    Real.HolderConjugate.conjExponent hr1
  set q : ℝ := Real.conjExponent p.toReal with hq
  have hq1 : 1 < q := hqr.symm.lt
  have hexp0 : 0 < 1 / q := by positivity
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  -- 选择 δ
  set δ : ℝ := (ε / (2 * (C + 1))) ^ q with hδ
  have hδpos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨δ, hδpos, fun E hE hsum => ?_⟩
  -- 记号
  set n : ℕ := E.1 with hn
  set x : ℕ → ℝ := fun i => (E.2 i).1 with hx
  set y : ℕ → ℝ := fun i => (E.2 i).2 with hy
  have hEmem := hE.1
  have hdisj := hE.2
  show ∑ i ∈ Finset.range n, dist (F (x i)) (F (y i)) < ε
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · rw [hn0]
    simp only [Finset.range_zero, Finset.sum_empty]
    exact hε
  -- 选择 ρ 与好点对
  set ρ : ℝ := (ε / (16 * ((n : ℝ) + 1) * (C + 1))) ^ q with hρ
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos (by positivity) _
  have hpair : ∀ i : ℕ, ∃ x' y' : ℝ, x' ∉ G ∧ y' ∉ G ∧ |x' - x i| ≤ ρ ∧
      |y' - y i| ≤ ρ ∧ Set.uIoc x' y' ⊆ Set.uIoc (x i) (y i) :=
    fun i => dqw_exists_good_pair hG (x i) (y i) hρpos
  choose x' y' hx'G hy'G hx'd hy'd hsub' using hpair
  -- 好点处 `W_k` 收敛
  have hconv_i : ∀ i ∈ Finset.range n,
      Tendsto (fun k => dist (dqwAvg v (h k) (x' i)) (dqwAvg v (h k) (y' i))) atTop
        (nhds (dist (F (x' i)) (F (y' i)))) := by
    intro i _
    by_cases hxy : x i = y i
    · have hempty : Set.uIoc (x' i) (y' i) = ∅ := by
        have h1 := hsub' i
        rw [hxy] at h1
        exact Set.subset_empty_iff.mp (by simpa using h1)
      have heq : x' i = y' i := dqw_eq_of_uIoc_eq_empty hempty
      simp only [heq, dist_self]
      exact tendsto_const_nhds
    · exact (hconvG (x' i) (hx'G i)).dist (hconvG (y' i) (hy'G i))
  -- 有限和的收敛
  have hsum_conv : Tendsto (fun k => ∑ i ∈ Finset.range n,
      dist (dqwAvg v (h k) (x' i)) (dqwAvg v (h k) (y' i))) atTop
      (nhds (∑ i ∈ Finset.range n, dist (F (x' i)) (F (y' i)))) := by
    have H : ∀ s : Finset ℕ, (∀ i ∈ s, Tendsto (fun k =>
        dist (dqwAvg v (h k) (x' i)) (dqwAvg v (h k) (y' i))) atTop
          (nhds (dist (F (x' i)) (F (y' i))))) →
        Tendsto (fun k => ∑ i ∈ s,
          dist (dqwAvg v (h k) (x' i)) (dqwAvg v (h k) (y' i))) atTop
          (nhds (∑ i ∈ s, dist (F (x' i)) (F (y' i)))) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hs a (Finset.mem_insert_self a s)).add
          (ih (fun i hi => hs i (Finset.mem_insert_of_mem hi)))
    exact H _ hconv_i
  -- 并集
  set U : Set ℝ := ⋃ i ∈ Finset.range n, Set.uIoc (x i) (y i) with hU
  have hUmeas : MeasurableSet U := Finset.measurableSet_biUnion _ (fun i _ => measurableSet_uIoc)
  have hvolU : volume U = ENNReal.ofReal (∑ i ∈ Finset.range n, dist (x i) (y i)) := by
    rw [hU, measure_biUnion_finset hdisj (fun i _ => measurableSet_uIoc)]
    have h1 : ∀ i ∈ Finset.range n, volume (Set.uIoc (x i) (y i)) =
        ENNReal.ofReal (dist (x i) (y i)) := by
      intro i _
      rw [Real.volume_uIoc, Real.dist_eq, abs_sub_comm]
    rw [Finset.sum_congr rfl h1, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => dist_nonneg)]
  have hvolU_lt : (volume U).toReal < δ := by
    rw [hvolU, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => dist_nonneg)]
    exact hsum
  have hUfin : volume U ≠ ⊤ := by
    rw [hvolU]
    exact ENNReal.ofReal_ne_top
  -- 每个 k 的界
  have hbound : ∀ k, ∑ i ∈ Finset.range n,
      dist (dqwAvg v (h k) (x' i)) (dqwAvg v (h k) (y' i)) ≤
        C * (volume U).toReal ^ (1 / q) := by
    intro k
    have hIntOn : ∀ i ∈ Finset.range n,
        IntegrableOn (fun z => ‖dqwDQ1 (h k) v z‖) (Set.uIoc (x i) (y i)) volume := by
      intro i _
      have hmemD : MemLp (dqwDQ1 (h k) v) p volume :=
        memLp_iff.mpr (lt_of_le_of_lt (hC k) ENNReal.ofReal_lt_top)
      have hli : LocallyIntegrable (dqwDQ1 (h k) v) volume :=
        hmemD.locallyIntegrable (le_of_lt hp1)
      exact ((hli.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc).norm
    have hmono : ∑ i ∈ Finset.range n,
        (∫ z in Set.uIoc (x' i) (y' i), ‖dqwDQ1 (h k) v z‖) ≤
        ∫ z in U, ‖dqwDQ1 (h k) v z‖ := by
      have hstep : ∑ i ∈ Finset.range n,
          (∫ z in Set.uIoc (x' i) (y' i), ‖dqwDQ1 (h k) v z‖) ≤
          ∑ i ∈ Finset.range n,
            (∫ z in Set.uIoc (x i) (y i), ‖dqwDQ1 (h k) v z‖) := by
        apply Finset.sum_le_sum
        intro i hi
        exact setIntegral_mono_set (hIntOn i hi)
          (Filter.Eventually.of_forall fun z => norm_nonneg _)
          (Filter.Eventually.of_forall fun z hz => hsub' i hz)
      calc ∑ i ∈ Finset.range n, (∫ z in Set.uIoc (x' i) (y' i), ‖dqwDQ1 (h k) v z‖)
          ≤ ∑ i ∈ Finset.range n, (∫ z in Set.uIoc (x i) (y i), ‖dqwDQ1 (h k) v z‖) := hstep
        _ = ∫ z in U, ‖dqwDQ1 (h k) v z‖ := by
            rw [hU]
            exact (integral_biUnion_finset (Finset.range n)
              (fun i _ => measurableSet_uIoc) hdisj hIntOn).symm
    have hper : ∀ i ∈ Finset.range n,
        dist (dqwAvg v (h k) (x' i)) (dqwAvg v (h k) (y' i)) ≤
          ∫ z in Set.uIoc (x' i) (y' i), ‖dqwDQ1 (h k) v z‖ := by
      intro i _
      rw [Real.dist_eq, abs_sub_comm, dqwAvg_sub hv (hh k) (x' i) (y' i)]
      exact dqw_abs_intervalIntegral_le_uIoc _ _
    calc ∑ i ∈ Finset.range n, dist (dqwAvg v (h k) (x' i)) (dqwAvg v (h k) (y' i))
        ≤ ∑ i ∈ Finset.range n, (∫ z in Set.uIoc (x' i) (y' i), ‖dqwDQ1 (h k) v z‖) :=
          Finset.sum_le_sum hper
      _ ≤ ∫ z in U, ‖dqwDQ1 (h k) v z‖ := hmono
      _ ≤ C * (volume U).toReal ^ (1 / q) :=
          dqw_set_integral_abs_le hp1 hptop hC0 (hC k) hUmeas hUfin
  -- 中间项
  have hmid : ∑ i ∈ Finset.range n, dist (F (x' i)) (F (y' i)) ≤
      C * (volume U).toReal ^ (1 / q) :=
    le_of_tendsto_of_tendsto hsum_conv tendsto_const_nhds
      (Filter.Eventually.of_forall hbound)
  -- 扰动项
  have hrho : ρ ^ (1 / q) = ε / (16 * ((n : ℝ) + 1) * (C + 1)) := by
    rw [hρ, one_div]
    exact Real.rpow_rpow_inv (by positivity) (ne_of_gt (lt_trans zero_lt_one hq1))
  have hA : ∑ i ∈ Finset.range n, dist (F (x i)) (F (x' i)) ≤ ε / 16 := by
    have h1 : ∑ i ∈ Finset.range n, dist (F (x i)) (F (x' i)) ≤
        ∑ i ∈ Finset.range n, C * ρ ^ (1 / q) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.dist_eq]
      have hlt := hFholder (x' i) (x i)
      have h2 : |x i - x' i| ≤ ρ := by rw [abs_sub_comm]; exact hx'd i
      have h3 : |x i - x' i| ^ (1 / q) ≤ ρ ^ (1 / q) :=
        Real.rpow_le_rpow (abs_nonneg _) h2 (le_of_lt hexp0)
      exact hlt.trans (mul_le_mul_of_nonneg_left h3 hC0)
    refine h1.trans ?_
    have hconst : ∑ _i ∈ Finset.range n, C * ρ ^ (1 / q) =
        (n : ℝ) * (C * ρ ^ (1 / q)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hconst, hrho]
    exact dqw_nat_mul_bound n hC0 hε
  have hB : ∑ i ∈ Finset.range n, dist (F (y' i)) (F (y i)) ≤ ε / 16 := by
    have h1 : ∑ i ∈ Finset.range n, dist (F (y' i)) (F (y i)) ≤
        ∑ i ∈ Finset.range n, C * ρ ^ (1 / q) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.dist_eq, abs_sub_comm]
      have hlt := hFholder (y' i) (y i)
      have h2 : |y i - y' i| ≤ ρ := by rw [abs_sub_comm]; exact hy'd i
      have h3 : |y i - y' i| ^ (1 / q) ≤ ρ ^ (1 / q) :=
        Real.rpow_le_rpow (abs_nonneg _) h2 (le_of_lt hexp0)
      exact hlt.trans (mul_le_mul_of_nonneg_left h3 hC0)
    refine h1.trans ?_
    have hconst : ∑ _i ∈ Finset.range n, C * ρ ^ (1 / q) =
        (n : ℝ) * (C * ρ ^ (1 / q)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hconst, hrho]
    exact dqw_nat_mul_bound n hC0 hε
  -- 中间项 < ε/2
  have hmid_lt : C * (volume U).toReal ^ (1 / q) < ε / 2 := by
    have h1 : (volume U).toReal ^ (1 / q) ≤ δ ^ (1 / q) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hvolU_lt.le (le_of_lt hexp0)
    have h2 : δ ^ (1 / q) = ε / (2 * (C + 1)) := by
      rw [hδ, one_div]
      exact Real.rpow_rpow_inv (by positivity) (ne_of_gt (lt_trans zero_lt_one hq1))
    have h3 : C * (ε / (2 * (C + 1))) < ε / 2 := by
      rw [mul_div_assoc']
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))]
      nlinarith
    calc C * (volume U).toReal ^ (1 / q) ≤ C * δ ^ (1 / q) :=
          mul_le_mul_of_nonneg_left h1 hC0
      _ = C * (ε / (2 * (C + 1))) := by rw [h2]
      _ < ε / 2 := h3
  -- 组装
  have htri : ∑ i ∈ Finset.range n, dist (F (x i)) (F (y i)) ≤
      (∑ i ∈ Finset.range n, dist (F (x i)) (F (x' i))) +
        (∑ i ∈ Finset.range n, dist (F (x' i)) (F (y' i))) +
        (∑ i ∈ Finset.range n, dist (F (y' i)) (F (y i))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => dist_triangle4 _ _ _ _
  linarith

end LeanProject.PDE
