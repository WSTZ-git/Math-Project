import MathNote.PDE.WeakDeriv.Ch05Examples

/-!
# `example:ch05-弱导例2`：跳跃间断 ⟹ 不存在弱导数

对应 LaTeX：`Chapter-05/section-02.tex:511`，`\label{example:ch05-弱导例2}`。

设 `U = (0,2)`、`u(x) = x`（`0 < x ≤ 1`）、`u(x) = 2`（`1 < x < 2`）。
则 `u` 不存在由 `L¹_{loc}(U)` 函数表示的弱导数。

## 证明（对应笔记 `section-02.tex:525`–`656`）

1. 分部积分（与 `example:ch05-弱导例1` 同型）给出：对一切检验函数 `ψ`，
   `∫_ℝ u ψ' = -ψ(1) - ∫_0^1 ψ`。
2. 若 `v` 是弱导数，则 `-ψ(1) - ∫_0^1ψ = -∫_ℝ v ψ`，即
   `ψ(1) = ∫_ℝ v ψ - ∫_0^1 ψ`（笔记 `\eqref{align:ch05-弱导例2-点值恒等式}`）。
3. 取 `ContDiffBump` 列 `ψ_m`（`ψ_m(1) = 1`、`tsupport ψ_m ⊆ [1-r_m, 1+r_m]`、
   `0 ≤ ψ_m ≤ 1`、`r_m = 1/(m+2) → 0`）代入：
   `1 = ∫_ℝ v ψ_m - ∫_0^1 ψ_m`。
4. 令 `m → ∞`：`∫_ℝ v ψ_m → 0`（控制收敛，支配函数 `|v|·1_{[1/2,3/2]}`，
   `ψ_m → 0` 于 `ℝ∖{1}`），且 `0 ≤ ∫_0^1ψ_m ≤ r_m → 0`。故 `1 = 0`，矛盾。

## 与笔记的差别（如实记录）

笔记用磨光子 `η_ε * χ_{V_m}` 造 `φ_m`；本文件直接用 `ContDiffBump`（球上为 1、
支撑在闭球内），性质相同而无需卷积的估计。笔记 `section-02.tex:550`–`617` 中
`φ_m(1) = 1`、`0 ≤ φ_m ≤ 1`、`spt φ_m ⊆ [1-3/(2(m+2)), 1+3/(2(m+2))]` 三条
分别对应这里的 `ch05Bump_apply_one`、`ch05Bump_nonneg`/`ch05Bump_le_one`、
`ch05Bump_tsupport_subset_K`。
-/

open MeasureTheory intervalIntegral Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

/-! ## 1. 被求导函数与可积性 -/

/-- `\label{example:ch05-弱导例2}` 的被求导函数：`u(x) = x`（`x ≤ 1`）、`u(x) = 2`（`x > 1`）。
在 `(0,2)` 上就是 `u(x) = x`（`0 < x ≤ 1`）、`u(x) = 2`（`1 < x < 2`）。 -/
noncomputable def ch05WeakEx2U (x : ℝ) : ℝ := if x ≤ 1 then x else 2

theorem ch05WeakEx2U_measurable : Measurable ch05WeakEx2U := by
  have h : ch05WeakEx2U = fun x : ℝ => if x ∈ Set.Iic (1 : ℝ) then x else 2 := rfl
  rw [h]
  exact Measurable.ite measurableSet_Iic measurable_id measurable_const

theorem ch05WeakEx2U_locallyIntegrableOn :
    LocallyIntegrableOn ch05WeakEx2U (Set.Ioo (0 : ℝ) 2) volume := by
  have hbase : LocallyIntegrableOn (fun x : ℝ => |x| + 2) (Set.Ioo (0 : ℝ) 2) volume :=
    (continuous_abs.add continuous_const).continuousOn.locallyIntegrableOn
      (isOpen_Ioo.measurableSet)
  refine hbase.mono ch05WeakEx2U_measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hb : ‖|x| + 2‖ = |x| + 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hb, ch05WeakEx2U]
  split_ifs with h
  · rw [Real.norm_eq_abs]; linarith [abs_nonneg x]
  · rw [Real.norm_eq_abs]; norm_num

/-! ## 2. 分部积分：`∫ u ψ' = -ψ(1) - ∫_0^1 ψ` -/

set_option maxHeartbeats 1000000 in
/-- **`\label{example:ch05-弱导例2}` 的分部积分计算**：对一切
`ψ ∈ C_c^∞((0,2))`，`∫_ℝ u ψ' = -ψ(1) - ∫_0^1 ψ`。

笔记 `section-02.tex:534`–`540`：
`∫_0^2 u ψ' = ∫_0^1 x ψ' + 2∫_1^2 ψ' = (ψ(1) - ∫_0^1ψ) + 2(ψ(2) - ψ(1)) = -ψ(1) - ∫_0^1ψ`
（`ψ(2) = 0`）。 -/
theorem ch05WeakEx2_integral {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (hc : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Set.Ioo (0 : ℝ) 2) :
    ∫ x, ch05WeakEx2U x * deriv ψ x = -ψ 1 - ∫ x in (0 : ℝ)..1, ψ x := by
  classical
  have hψ0 : ψ 0 = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    exact absurd (hsub h).1 (lt_irrefl 0)
  have hψ2 : ψ 2 = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    exact absurd (hsub h).2 (lt_irrefl 2)
  have hdψ : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  -- 左端截断到 `(0,2]`
  have hsupp : Function.support (fun x => ch05WeakEx2U x * deriv ψ x) ⊆ Set.Ioc (0 : ℝ) 2 := by
    intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 2 := by
      by_contra hcon
      have hnot : x ∉ tsupport ψ := fun hmem => hcon (hsub hmem)
      exact hx (by simp [deriv_eq_zero_of_notMem_tsupport hnot])
    exact ⟨hx'.1, le_of_lt hx'.2⟩
  rw [← integral_eq_integral_of_support_subset hsupp]
  -- 两段的区间可积性（各段上 `u` 是连续函数）
  have heq1 : Set.EqOn (fun x => ch05WeakEx2U x * deriv ψ x) (fun x => x * deriv ψ x)
      (Set.uIcc (0 : ℝ) 1) := by
    intro x hx
    rw [Set.mem_uIcc] at hx
    have hx1 : x ≤ 1 := by rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    simp only [ch05WeakEx2U, ite_eq_left hx1]
  have hI1 : IntervalIntegrable (fun x => ch05WeakEx2U x * deriv ψ x) volume 0 1 :=
    ((continuous_id.mul hdψ).continuousOn).congr heq1 |>.intervalIntegrable
  have hae2 : (fun x => (2 : ℝ) * deriv ψ x) =ᵐ[volume.restrict (Set.uIoc (1 : ℝ) 2)]
      (fun x => ch05WeakEx2U x * deriv ψ x) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.mem_uIoc] at hx
    have hx1 : ¬ x ≤ 1 := by rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    simp only [ch05WeakEx2U, ite_eq_right hx1]
  have hI2 : IntervalIntegrable (fun x => ch05WeakEx2U x * deriv ψ x) volume 1 2 :=
    IntervalIntegrable.congr_ae
      (show IntervalIntegrable (fun x => (2 : ℝ) * deriv ψ x) volume 1 2 from
        (continuous_const.mul hdψ).intervalIntegrable 1 2) hae2
  rw [← integral_add_adjacent_intervals hI1 hI2]
  -- 各段化为显式函数
  have hpiece1 : ∫ x in (0 : ℝ)..1, ch05WeakEx2U x * deriv ψ x
      = ∫ x in (0 : ℝ)..1, x * deriv ψ x := by
    refine integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1) ?_
    intro x hx
    simp only [ch05WeakEx2U, ite_eq_left (le_of_lt hx.2)]
  have hpiece2 : ∫ x in (1 : ℝ)..2, ch05WeakEx2U x * deriv ψ x
      = ∫ x in (1 : ℝ)..2, (2 : ℝ) * deriv ψ x := by
    refine integral_congr_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 2) ?_
    intro x hx
    simp only [ch05WeakEx2U, ite_eq_right (not_le.mpr hx.1)]
  -- 分部积分
  have hIBP1 : ∫ x in (0 : ℝ)..1, x * deriv ψ x
      = 1 * ψ 1 - 0 * ψ 0 - ∫ x in (0 : ℝ)..1, (1 : ℝ) * ψ x := by
    refine integral_mul_deriv_eq_deriv_mul (u' := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · intro x _; exact hasDerivAt_id x
    · intro x _; exact (hψ.differentiable (by simp) x).hasDerivAt
    · exact intervalIntegrable_const
    · exact hdψ.intervalIntegrable 0 1
  have hIBP2 : ∫ x in (1 : ℝ)..2, (2 : ℝ) * deriv ψ x
      = 2 * ψ 2 - 2 * ψ 1 - ∫ x in (1 : ℝ)..2, (0 : ℝ) * ψ x := by
    refine integral_mul_deriv_eq_deriv_mul (u := fun _ => (2 : ℝ)) (u' := fun _ => (0 : ℝ)) ?_ ?_ ?_ ?_
    · intro x _; simpa using hasDerivAt_const (x := x) (c := (2 : ℝ))
    · intro x _; exact (hψ.differentiable (by simp) x).hasDerivAt
    · exact intervalIntegrable_const
    · exact hdψ.intervalIntegrable 1 2
  rw [hpiece1, hpiece2, hIBP1, hIBP2, hψ0, hψ2]
  simp
  ring

/-! ## 3. 点值恒等式 -/

/-- **`\label{example:ch05-弱导例2}` 的点值恒等式**（笔记
`\eqref{align:ch05-弱导例2-点值恒等式}`）：若 `v` 是 `u` 的弱导数，则对一切
`ψ ∈ C_c^∞((0,2))`，`ψ(1) = ∫_ℝ v ψ - ∫_0^1 ψ`。 -/
theorem ch05WeakEx2_pointvalue {v : ℝ → ℝ}
    (h : HasWeakDerivOnInterval ch05WeakEx2U v 0 2) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hc : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ Set.Ioo (0 : ℝ) 2) :
    ψ 1 = (∫ x, v x * ψ x) - ∫ x in (0 : ℝ)..1, ψ x := by
  have h1 := ch05WeakEx2_integral hψ hc hsub
  have h2 := h.2.2 ψ hψ hc hsub
  have h3 : -ψ 1 - ∫ x in (0 : ℝ)..1, ψ x = -∫ x, v x * ψ x := by
    rw [← h1, h2]
  have h4 : ψ 1 + ∫ x in (0 : ℝ)..1, ψ x = ∫ x, v x * ψ x := by
    have h5 := congrArg Neg.neg h3
    simpa [add_comm] using h5
  exact eq_sub_iff_add_eq.mpr h4

/-! ## 4. 构造测试函数列 `ψ_m` -/

/-- 例 2 用的测试函数列：球心 `1`，`rIn = 1/(2(m+2))`、`rOut = 1/(m+2)`。
于是 `ψ_m(1) = 1`、`0 ≤ ψ_m ≤ 1`、`tsupport ψ_m = closedBall 1 rOut ⊆ [1/2, 3/2]`，
且 `rOut → 0`。 -/
noncomputable def ch05Bump (m : ℕ) : ContDiffBump (1 : ℝ) where
  rIn := 1 / (2 * ((m : ℝ) + 2))
  rOut := 1 / ((m : ℝ) + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h1 : (0 : ℝ) < 2 * ((m : ℝ) + 2) := by positivity
    have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    rw [one_div, one_div, inv_lt_inv₀ h1 h2]
    nlinarith

theorem ch05Bump_contDiff (m : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (ch05Bump m) :=
  (ch05Bump m).contDiff

theorem ch05Bump_hasCompactSupport (m : ℕ) : HasCompactSupport (ch05Bump m) :=
  (ch05Bump m).hasCompactSupport

theorem ch05Bump_apply_one (m : ℕ) : ch05Bump m 1 = 1 :=
  (ch05Bump m).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_self, abs_zero]
    exact (ch05Bump m).rIn_pos.le)

theorem ch05Bump_nonneg (m : ℕ) (x : ℝ) : 0 ≤ ch05Bump m x := (ch05Bump m).nonneg

theorem ch05Bump_le_one (m : ℕ) (x : ℝ) : ch05Bump m x ≤ 1 := (ch05Bump m).le_one

/-- 球的半径 `rOut = 1/(m+2) ≤ 1/2`。 -/
theorem ch05Bump_rOut_le_half (m : ℕ) : (ch05Bump m).rOut ≤ 1 / 2 := by
  show 1 / ((m : ℝ) + 2) ≤ 1 / 2
  rw [one_div, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
  linarith

/-- `tsupport ψ_m ⊆ closedBall 1 rOut`。 -/
theorem ch05Bump_tsupport_subset_closedBall (m : ℕ) :
    tsupport (ch05Bump m) ⊆ Metric.closedBall (1 : ℝ) (ch05Bump m).rOut := by
  rw [(ch05Bump m).tsupport_eq]

/-- **`tsupport ψ_m ⊆ [1/2, 3/2]`**（笔记 `section-02.tex:594` 的 `spt φ_m ⊆ [1/2,3/2]`）。 -/
theorem ch05Bump_tsupport_subset_K (m : ℕ) :
    tsupport (ch05Bump m) ⊆ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
  rw [(ch05Bump m).tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq] at hx
  have hr := ch05Bump_rOut_le_half m
  have h1 : -(1 / 2 : ℝ) ≤ x - 1 := by
    have := neg_abs_le (x - 1); linarith
  have h2 : x - 1 ≤ 1 / 2 := by
    have := le_abs_self (x - 1); linarith
  constructor <;> linarith

/-- **`tsupport ψ_m ⊆ (0,2)`**。 -/
theorem ch05Bump_tsupport_subset (m : ℕ) :
    tsupport (ch05Bump m) ⊆ Set.Ioo (0 : ℝ) 2 := by
  intro x hx
  have hx' := ch05Bump_tsupport_subset_K m hx
  exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩

/-- 在 `[0, 1-rOut]` 上 `ψ_m` 恒为零。 -/
theorem ch05Bump_eq_zero_of_le (m : ℕ) {x : ℝ} (hx : x ≤ 1 - (ch05Bump m).rOut) :
    ch05Bump m x = 0 := by
  refine (ch05Bump m).zero_of_le_dist ?_
  rw [Real.dist_eq, abs_of_nonpos (by linarith [(ch05Bump m).rOut_pos.le] : x - 1 ≤ 0)]
  linarith [(ch05Bump m).rOut_pos.le]

/-- 序列 `rOut → 0`。 -/
theorem ch05Bump_rOut_tendsto : Tendsto (fun m : ℕ => (ch05Bump m).rOut) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 2)) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h1
  simpa only [ch05Bump, one_div] using h2

/-! ## 5. 两个极限 -/

set_option maxHeartbeats 2000000 in
/-- **`∫_0^1 ψ_m → 0`**：`0 ≤ ∫_0^1ψ_m ≤ rOut_m → 0`（笔记 `section-02.tex:646`）。 -/
theorem ch05Bump_integral_tendsto :
    Tendsto (fun m : ℕ => ∫ x in (0 : ℝ)..1, ch05Bump m x) atTop (𝓝 0) := by
  have hlow : ∀ m : ℕ, 0 ≤ ∫ x in (0 : ℝ)..1, ch05Bump m x := by
    intro m
    exact integral_nonneg_of_ae_restrict (by norm_num)
      (Filter.Eventually.of_forall fun x => ch05Bump_nonneg m x)
  have hupp : ∀ m : ℕ, ∫ x in (0 : ℝ)..1, ch05Bump m x ≤ (ch05Bump m).rOut := by
    intro m
    have hcont : Continuous (ch05Bump m) := (ch05Bump m).continuous
    have hr0 : 0 ≤ (ch05Bump m).rOut := (ch05Bump m).rOut_pos.le
    have hr1 : (ch05Bump m).rOut ≤ 1 := by have := ch05Bump_rOut_le_half m; linarith
    rw [show ∫ x in (0 : ℝ)..1, ch05Bump m x
          = (∫ x in (0 : ℝ)..(1 - (ch05Bump m).rOut), ch05Bump m x)
            + ∫ x in (1 - (ch05Bump m).rOut)..1, ch05Bump m x from
        (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcont.intervalIntegrable 0 (1 - (ch05Bump m).rOut))
          (hcont.intervalIntegrable (1 - (ch05Bump m).rOut) 1)).symm]
    have hzero : ∫ x in (0 : ℝ)..(1 - (ch05Bump m).rOut), ch05Bump m x = 0 := by
      have hEq : ∀ x ∈ Set.uIcc (0 : ℝ) (1 - (ch05Bump m).rOut), ch05Bump m x = 0 := by
        intro x hx
        rw [Set.mem_uIcc] at hx
        have hx1 : x ≤ 1 - (ch05Bump m).rOut := by
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
        exact ch05Bump_eq_zero_of_le m hx1
      rw [intervalIntegral.integral_congr hEq]
      simp
    rw [hzero, zero_add]
    -- `∫_{1-r}^{1} ψ_m ≤ ∫_{1-r}^{1} 1 = r`
    have hmono : ∫ x in (1 - (ch05Bump m).rOut)..1, ch05Bump m x
        ≤ ∫ x in (1 - (ch05Bump m).rOut)..1, (1 : ℝ) := by
      have hnonneg : 0 ≤ ∫ x in (1 - (ch05Bump m).rOut)..1, ((1 : ℝ) - ch05Bump m x) := by
        refine integral_nonneg_of_ae_restrict (by linarith) ?_
        exact Filter.Eventually.of_forall fun x => by
          have hle := ch05Bump_le_one m x
          show (0 : ℝ) ≤ 1 - ch05Bump m x
          linarith
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hcont.intervalIntegrable _ _)] at hnonneg
      linarith
    refine hmono.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const]
    simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ch05Bump_rOut_tendsto
    hlow hupp

set_option maxHeartbeats 2000000 in
/-- **`∫_ℝ v ψ_m → 0`**：控制收敛定理（支配函数 `|v|·1_{[1/2,3/2]}`，
`ψ_m → 0` 于 `ℝ∖{1}`）。 -/
theorem ch05Bump_mul_tendsto {v : ℝ → ℝ}
    (hv : LocallyIntegrableOn v (Set.Ioo (0 : ℝ) 2) volume) :
    Tendsto (fun m : ℕ => ∫ x, v x * ch05Bump m x) atTop (𝓝 0) := by
  classical
  set K : Set ℝ := Set.Icc (1 / 2 : ℝ) (3 / 2) with hK
  have hKmeas : MeasurableSet K := measurableSet_Icc
  have hKsub : K ⊆ Set.Ioo (0 : ℝ) 2 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hKint : IntegrableOn (fun x => |v x|) K volume := by
    have h1 : IntegrableOn v K volume := hv.integrableOn_compact_subset hKsub isCompact_Icc
    exact h1.norm
  have hbound_int : Integrable (K.indicator (fun x => |v x|)) volume :=
    (integrable_indicator_iff hKmeas).mpr hKint
  -- 支配
  have hdom : ∀ m : ℕ, ∀ᵐ x ∂(volume : Measure ℝ), ‖v x * ch05Bump m x‖ ≤ K.indicator (fun x => |v x|) x := by
    intro m
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · rw [Real.norm_eq_abs, abs_mul, Set.indicator_of_mem hx]
      have h0 : 0 ≤ ch05Bump m x := ch05Bump_nonneg m x
      have h1 : ch05Bump m x ≤ 1 := ch05Bump_le_one m x
      rw [abs_of_nonneg h0]
      exact mul_le_of_le_one_right (abs_nonneg _) h1
    · have hzero : ch05Bump m x = 0 := by
        by_contra hne
        exact hx (ch05Bump_tsupport_subset_K m (subset_tsupport _ hne))
      rw [hzero, mul_zero, norm_zero, Set.indicator_of_notMem hx]
  -- 逐点收敛到 0
  have hconv : ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun m : ℕ => v x * ch05Bump m x) atTop (𝓝 0) := by
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with x hx1
    have hpos : 0 < |x - 1| := abs_pos.mpr (sub_ne_zero.mpr hx1)
    have hzero_ev : ∀ᶠ m : ℕ in atTop, ch05Bump m x = 0 := by
      have hev : ∀ᶠ m : ℕ in atTop, (ch05Bump m).rOut < |x - 1| :=
        ch05Bump_rOut_tendsto.eventually (eventually_lt_nhds hpos)
      filter_upwards [hev] with m hm
      refine (ch05Bump m).zero_of_le_dist ?_
      rw [Real.dist_eq]
      exact le_of_lt hm
    have heq : (fun m : ℕ => ch05Bump m x) =ᶠ[atTop] (fun _ => (0 : ℝ)) := hzero_ev
    have hlim : Tendsto (fun m : ℕ => ch05Bump m x) atTop (𝓝 0) :=
      Tendsto.congr' heq.symm tendsto_const_nhds
    have h2 : Tendsto (fun m : ℕ => v x * ch05Bump m x) atTop (𝓝 0) := by
      have h3 := (tendsto_const_nhds (x := v x)).mul hlim
      simpa using h3
    exact h2
  have hvae : ∀ m : ℕ, AEStronglyMeasurable (fun x => v x * ch05Bump m x) volume := by
    intro m
    have hLI : LocallyIntegrable (fun x => ch05Bump m x * v x) volume :=
      oneDim_locallyIntegrable_mul_of_locallyIntegrableOn hv (ch05Bump_contDiff m).continuous
        (ch05Bump_tsupport_subset m)
    simpa only [mul_comm] using hLI.aestronglyMeasurable
  have hmain := tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℝ))
    (F := fun m : ℕ => fun x : ℝ => v x * ch05Bump m x) (f := fun _ => (0 : ℝ))
    (K.indicator (fun x => |v x|)) hvae hbound_int hdom hconv
  simpa using hmain

/-! ## 6. 主结论 -/

set_option maxHeartbeats 2000000 in
/-- **`\label{example:ch05-弱导例2}`**：`U = (0,2)`、`u(x) = x`（`0 < x ≤ 1`）、
`u(x) = 2`（`1 < x < 2`）**没有**由 `L¹_{loc}(U)` 函数表示的弱导数。 -/
theorem ch05_weakDeriv_example2 : ¬ ∃ v : ℝ → ℝ, HasWeakDerivOnInterval ch05WeakEx2U v 0 2 := by
  rintro ⟨v, hv⟩
  -- 每个 `m` 上 `1 = ∫ v ψ_m - ∫_0^1 ψ_m`
  have hkey : ∀ m : ℕ,
      (1 : ℝ) = (∫ x, v x * ch05Bump m x) - ∫ x in (0 : ℝ)..1, ch05Bump m x := by
    intro m
    have h := ch05WeakEx2_pointvalue hv (ch05Bump_contDiff m) (ch05Bump_hasCompactSupport m)
      (ch05Bump_tsupport_subset m)
    rw [ch05Bump_apply_one m] at h
    exact h
  have hlim1 := ch05Bump_mul_tendsto hv.2.1
  have hlim2 := ch05Bump_integral_tendsto
  have hsub := hlim1.sub hlim2
  rw [sub_zero] at hsub
  have hconst : (fun m : ℕ =>
      (∫ x, v x * ch05Bump m x) - ∫ x in (0 : ℝ)..1, ch05Bump m x) = fun _ => (1 : ℝ) := by
    funext m
    exact (hkey m).symm
  rw [hconst] at hsub
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsub)

end LeanProject.PDE
