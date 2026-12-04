import MathNote.PDE.Inequalities.HardyGeneralP
import MathNote.PDE.Tools.LpTools

/-!
# Hardy 不等式（一般 `p`）：从 `C_c^∞` 到 `W^{1,p}(B)`

对应 LaTeX：`Chapter-05/section-08.tex` 中 `theorem:ch05-Hardy`；
Lean 主陈述为 `AdditionalTopics.hardyInequality`。

本文件在 `HardyGeneralP.lean` 的 `ε` 版本散度不等式 `hardyP_eps_inequality` 之上，
完成 Evans §5.8.2 的全部步骤：

1. **`ε → 0` 的极限**（`hardyP_eps_limit`）：`(n-p)∫u^p|x|^{-p} ≤ p∫u^{p-1}‖x‖‖Du‖|x|^{-p}`；
2. **Hölder + 除法**（`hardyP_holder_step`、`hardyP_fullspace_contDiff`）：
   全空间 `‖u/|x|‖_{L^p} ≤ p/(n-p) Σᵢ‖∂ᵢu‖_{L^p}`
   （`u ∈ C_c^∞`、`u ≥ 0`、`p < n`；`p = 1` 时另有 `hardyP_fullspace_contDiff_one`）；
3. **从 `C_c^∞` 到 `W^{1,p}`**：`hardyP_fullspace_memWkp`（磨光逼近，保非负性，
   + `L^p` 收敛取 a.e. 收敛子列 + Fatou）、`hardyP_ball_inequality`（光滑截断、
   弱导数 Leibniz 法则、`wkpENorm_ge_choose`）；
4. **主定理** `hardyP_hardyInequality`：`1 ≤ p < n`、`u ∈ W^{1,p}(B(0,1))`、`u ≥ 0` 时
   `∃ C ≥ 0, ‖u/|x|‖_{L^p(B)} ≤ C ‖u‖_{W^{1,p}(B)}`（`p = 1` 与 `p > 1` 分两支）。

所有结果零 `sorry`，只依赖 `propext, Classical.choice, Quot.sound`。
-/


open MeasureTheory
open Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- `ε_k = 1/(k+1) ↓ 0`。 -/
theorem hardyP_eps_tendsto :
    Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) := by
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- 正则化权沿 `ε_k = 1/(k+1)` 逐点收敛到 `‖x‖^{-p}`（`x ≠ 0`）。 -/
theorem hardyPWeight_tendsto_zero (p : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Filter.Tendsto (fun k : ℕ => hardyPWeight p (1 / ((k : ℝ) + 1)) x) Filter.atTop
      (𝓝 (‖x‖ ^ (-p))) := by
  have hε : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
    hardyP_eps_tendsto
  have hsq : Filter.Tendsto (fun k : ℕ => ‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) Filter.atTop
      (𝓝 (‖x‖ ^ 2)) := by
    have h1 : Filter.Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ 2) Filter.atTop (𝓝 (0 ^ 2)) :=
      hε.pow 2
    simpa using (tendsto_const_nhds (x := ‖x‖ ^ 2)).add h1
  have hx2 : (0 : ℝ) < ‖x‖ ^ 2 := by
    have h1 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    positivity
  have hcont : Filter.Tendsto (fun t : ℝ => t ^ (-p / 2)) (𝓝 (‖x‖ ^ 2))
      (𝓝 ((‖x‖ ^ 2) ^ (-p / 2))) :=
    (Real.continuousAt_rpow_const (‖x‖ ^ 2) (-p / 2) (Or.inl (ne_of_gt hx2))).tendsto
  have hcomp := hcont.comp hsq
  have heq : (‖x‖ ^ 2) ^ (-p / 2) = ‖x‖ ^ (-p) := by
    rw [← Real.rpow_two (‖x‖), ← Real.rpow_mul (norm_nonneg x)]
    congr 1
    ring
  rwa [heq] at hcomp

/-! ## 奇异权的可积性（`C_c^∞`、`p < n`） -/

/-- `(u x)^p * ‖x‖^{-p}` 在 `ℝⁿ` 上可积（`u ∈ C_c^∞`、`u ≥ 0`、`p < n`）。 -/
theorem hardyP_integrable_pow_weight [NeZero n] {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (hc : HasCompactSupport u) (hnn : ∀ x, 0 ≤ u x) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => (u x) ^ p * ‖x‖ ^ (-p)) := by
  classical
  have hp0 : 0 ≤ p := le_trans zero_le_one hp1
  have hpne : p ≠ 0 := by linarith
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) => (u x) ^ p * ‖x‖ ^ (-p)) volume := by
    have h1 : Measurable fun x : EuclideanSpace ℝ (Fin n) => (u x) ^ p :=
      (hu.continuous.rpow_const fun _ => Or.inr hp0).measurable
    have h2 : Measurable fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-p) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-p))
          = fun x => (‖x‖ ^ p)⁻¹ := by
        funext x
        exact Real.rpow_neg (norm_nonneg x) p
      rw [heq]
      exact ((continuous_norm.rpow_const fun _ => Or.inr hp0).measurable).inv
    exact (h1.mul h2).aestronglyMeasurable
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_bound_of_continuousOn
      hu.continuous.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  have hball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => (u x) ^ p * ‖x‖ ^ (-p))
      (Metric.ball 0 1) := by
    have hbase : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => M ^ p * ‖x‖ ^ (-p))
        (Metric.ball 0 1) :=
      (integrableOn_ball_norm_rpow (n := n) (β := -p) (by linarith)).const_mul (M ^ p)
    refine hbase.mono' (hmeas.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hx1 : ‖x‖ ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact le_of_lt hx
    have hux : u x ≤ M := by
      have h := hM x (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx1)
      rwa [Real.norm_of_nonneg (hnn x)] at h
    have hpow : (u x) ^ p ≤ M ^ p := Real.rpow_le_rpow (hnn x) hux hp0
    have hφ : 0 ≤ ‖x‖ ^ (-p) := Real.rpow_nonneg (norm_nonneg x) _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hnn x) p) hφ)]
    exact mul_le_mul_of_nonneg_right hpow hφ
  have hcompl : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => (u x) ^ p * ‖x‖ ^ (-p))
      (Metric.ball 0 1)ᶜ := by
    have hcs : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) => (u x) ^ p :=
      hc.comp_left (g := fun t : ℝ => t ^ p) (Real.zero_rpow hpne)
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) => (u x) ^ p :=
      hu.continuous.rpow_const fun _ => Or.inr hp0
    have hsq : Integrable fun x : EuclideanSpace ℝ (Fin n) => (u x) ^ p :=
      hcont.integrable_of_hasCompactSupport hcs
    refine hsq.integrableOn.mono' (hmeas.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
    have hx1 : 1 ≤ ‖x‖ := by
      rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_zero_right] at hx
      exact hx
    have hφ : ‖x‖ ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have h0 : 0 ≤ ‖x‖ ^ (-p) := Real.rpow_nonneg (norm_nonneg x) _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hnn x) p) h0)]
    calc (u x) ^ p * ‖x‖ ^ (-p) ≤ (u x) ^ p * 1 :=
          mul_le_mul_of_nonneg_left hφ (Real.rpow_nonneg (hnn x) p)
      _ = (u x) ^ p := mul_one _
  have hunion := hball.union hcompl
  rwa [Set.union_compl_self, integrableOn_univ] at hunion

/-- `u^{p-1} ‖x‖ ‖Du‖ ‖x‖^{-p}` 在 `ℝⁿ` 上可积（`u ∈ C_c^∞`、`u ≥ 0`、`p < n`）。 -/
theorem hardyP_integrable_grad_weight [NeZero n] {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (hc : HasCompactSupport u) (hnn : ∀ x, 0 ≤ u x) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p)) := by
  classical
  have hp0 : 0 ≤ p := le_trans zero_le_one hp1
  have hpm0 : 0 ≤ p - 1 := by linarith
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) =>
        u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p)) volume := by
    have h1 : Continuous
        (fun x : EuclideanSpace ℝ (Fin n) => u x ^ (p - 1) * ‖fderiv ℝ u x‖) :=
      (hu.continuous.rpow_const fun _ => Or.inr hpm0).mul
        (hu.continuous_fderiv (by simp)).norm
    have h2 : Measurable fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ * ‖x‖ ^ (-p) := by
      have h3 : Measurable fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-p) := by
        have heq : (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-p))
            = fun x => (‖x‖ ^ p)⁻¹ := by
          funext x
          exact Real.rpow_neg (norm_nonneg x) p
        rw [heq]
        exact ((continuous_norm.rpow_const fun _ => Or.inr hp0).measurable).inv
      exact measurable_norm.mul h3
    have heq : (fun x : EuclideanSpace ℝ (Fin n) =>
          u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p))
        = fun x => (u x ^ (p - 1) * ‖fderiv ℝ u x‖) * (‖x‖ * ‖x‖ ^ (-p)) := by
      funext x; ring
    rw [heq]
    exact (h1.measurable.mul h2).aestronglyMeasurable
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_bound_of_continuousOn
      hu.continuous.continuousOn
  obtain ⟨Md, hMd⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_bound_of_continuousOn
      (hu.continuous_fderiv (by simp)).norm.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  have hMd0 : 0 ≤ Md := le_trans (norm_nonneg _) (hMd 0 (by simp))
  have hball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) =>
      u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p)) (Metric.ball 0 1) := by
    have hbase : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) =>
        M ^ (p - 1) * Md * ‖x‖ ^ (1 - p)) (Metric.ball 0 1) :=
      (integrableOn_ball_norm_rpow (n := n) (β := 1 - p) (by linarith)).const_mul
        (M ^ (p - 1) * Md)
    refine hbase.mono' (hmeas.mono_measure Measure.restrict_le_self) ?_
    have hae0 : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
      rw [MeasureTheory.ae_iff]; simp
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      ae_restrict_of_ae hae0] with x hx hx0
    have hx1 : ‖x‖ ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact le_of_lt hx
    have hux : u x ≤ M := by
      have h := hM x (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx1)
      rwa [Real.norm_of_nonneg (hnn x)] at h
    have hDx : ‖fderiv ℝ u x‖ ≤ Md := by
      have h := hMd x (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx1)
      rwa [Real.norm_of_nonneg (norm_nonneg _)] at h
    have hup : u x ^ (p - 1) ≤ M ^ (p - 1) := Real.rpow_le_rpow (hnn x) hux hpm0
    have hD0 : 0 ≤ ‖fderiv ℝ u x‖ := norm_nonneg _
    have hpow : u x ^ (p - 1) * ‖fderiv ℝ u x‖ ≤ M ^ (p - 1) * Md :=
      mul_le_mul hup hDx hD0 (Real.rpow_nonneg hM0 (p - 1))
    have hφ : 0 ≤ ‖x‖ ^ (1 - p) := Real.rpow_nonneg (norm_nonneg x) _
    have hid : ‖x‖ * ‖x‖ ^ (-p) = ‖x‖ ^ (1 - p) := by
      have h := Real.rpow_add (norm_pos_iff.mpr hx0) (1 : ℝ) (-p)
      rw [Real.rpow_one] at h
      rw [show (1 : ℝ) - p = 1 + -p by ring]
      exact h.symm
    have hsplit : u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p)
        = (u x ^ (p - 1) * ‖fderiv ℝ u x‖) * (‖x‖ * ‖x‖ ^ (-p)) := by ring
    have hnnL : 0 ≤ u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hnn x) (p - 1)) (norm_nonneg x))
        (norm_nonneg _)) (Real.rpow_nonneg (norm_nonneg x) (-p))
    rw [Real.norm_of_nonneg hnnL, hsplit, hid]
    calc (u x ^ (p - 1) * ‖fderiv ℝ u x‖) * ‖x‖ ^ (1 - p)
        ≤ (M ^ (p - 1) * Md) * ‖x‖ ^ (1 - p) :=
          mul_le_mul_of_nonneg_right hpow hφ
      _ = M ^ (p - 1) * Md * ‖x‖ ^ (1 - p) := by ring
  have hcompl : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) =>
      u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p)) (Metric.ball 0 1)ᶜ := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
        u x ^ (p - 1) * ‖fderiv ℝ u x‖ :=
      (hu.continuous.rpow_const fun _ => Or.inr hpm0).mul
        (hu.continuous_fderiv (by simp)).norm
    have hcs : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) =>
        u x ^ (p - 1) * ‖fderiv ℝ u x‖ := by
      refine hc.mono' ?_
      intro x hx
      by_contra hcon
      have hfd : fderiv ℝ u x = 0 := hardyP_fderiv_eq_zero_of_notMem_tsupport hcon
      exact hx (by simp [hfd])
    have hbase : Integrable fun x : EuclideanSpace ℝ (Fin n) =>
        u x ^ (p - 1) * ‖fderiv ℝ u x‖ :=
      hcont.integrable_of_hasCompactSupport hcs
    refine hbase.integrableOn.mono' (hmeas.mono_measure Measure.restrict_le_self) ?_
    have hae0 : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
      rw [MeasureTheory.ae_iff]; simp
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl,
      ae_restrict_of_ae hae0] with x hx hx0
    have hx1 : 1 ≤ ‖x‖ := by
      rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_zero_right] at hx
      exact hx
    have hid : ‖x‖ * ‖x‖ ^ (-p) = ‖x‖ ^ (1 - p) := by
      have h := Real.rpow_add (norm_pos_iff.mpr hx0) (1 : ℝ) (-p)
      rw [Real.rpow_one] at h
      rw [show (1 : ℝ) - p = 1 + -p by ring]
      exact h.symm
    have hφ : ‖x‖ * ‖x‖ ^ (-p) ≤ 1 := by
      rw [hid]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have h0 : 0 ≤ u x ^ (p - 1) * ‖fderiv ℝ u x‖ :=
      mul_nonneg (Real.rpow_nonneg (hnn x) (p - 1)) (norm_nonneg _)
    have hsplit : u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p)
        = (u x ^ (p - 1) * ‖fderiv ℝ u x‖) * (‖x‖ * ‖x‖ ^ (-p)) := by ring
    have hnnL : 0 ≤ u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hnn x) (p - 1)) (norm_nonneg x))
        (norm_nonneg _)) (Real.rpow_nonneg (norm_nonneg x) (-p))
    rw [Real.norm_of_nonneg hnnL, hsplit]
    calc (u x ^ (p - 1) * ‖fderiv ℝ u x‖) * (‖x‖ * ‖x‖ ^ (-p))
        ≤ (u x ^ (p - 1) * ‖fderiv ℝ u x‖) * 1 := mul_le_mul_of_nonneg_left hφ h0
      _ = u x ^ (p - 1) * ‖fderiv ℝ u x‖ := mul_one _
  have hunion := hball.union hcompl
  rwa [Set.union_compl_self, integrableOn_univ] at hunion

/-- `eLpNorm` 的实积分表达式：`‖g‖_{L^p} = (∫ ‖g‖^p)^{1/p}`（`g` 的 `p` 次幂可积）。 -/
theorem hardyP_eLpNorm_eq_ofReal {p : ℝ} (hp : 0 < p)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hgm : AEStronglyMeasurable g volume)
    (hg : Integrable (fun x => ‖g x‖ ^ p)) :
    eLpNorm g (ENNReal.ofReal p) volume
      = ENNReal.ofReal ((∫ x, ‖g x‖ ^ p) ^ (1 / p)) := by
  have hpne : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne hptop hgm,
    ENNReal.toReal_ofReal hp.le]
  have hnn : 0 ≤ᵐ[volume] fun x : EuclideanSpace ℝ (Fin n) => ‖g x‖ ^ p :=
    Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n), ‖g x‖ₑ ^ p = ENNReal.ofReal (‖g x‖ ^ p) := by
    intro x
    rw [Real.eNorm_eq_ofReal_abs]
    rw [show |g x| = ‖g x‖ from (Real.norm_eq_abs (g x)).symm]
    exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (g x)) hp.le
  have hii : ∫⁻ x, ‖g x‖ₑ ^ p = ENNReal.ofReal (∫ x, ‖g x‖ ^ p) := by
    rw [lintegral_congr hpt]
    exact (ofReal_integral_eq_lintegral_ofReal hg hnn).symm
  rw [hii]
  exact ENNReal.ofReal_rpow_of_nonneg (x := ∫ x, ‖g x‖ ^ p) (p := 1 / p)
    (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) (by positivity)

/-! ## `ε → 0` 的极限与 Hölder 收尾 -/

/-- 正则化权被奇异权控制：`x ≠ 0` 时 `φ_ε(x) ≤ ‖x‖^{-p}`（`p ≥ 0`、`ε > 0`）。 -/
theorem hardyPWeight_le_rpow_neg {p : ℝ} (hp : 0 ≤ p) {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    hardyPWeight p ε x ≤ ‖x‖ ^ (-p) := by
  rw [hardyPWeight_apply]
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 := by
    have h1 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    positivity
  have hle : ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + ε ^ 2 :=
    le_add_of_nonneg_right (sq_nonneg ε)
  have h1 : (‖x‖ ^ 2 + ε ^ 2) ^ (-p / 2) ≤ (‖x‖ ^ 2) ^ (-p / 2) :=
    Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
  have h2 : (‖x‖ ^ 2) ^ (-p / 2) = ‖x‖ ^ (-p) := by
    rw [← Real.rpow_two (‖x‖), ← Real.rpow_mul (norm_nonneg x)]
    congr 1
    ring
  rwa [h2] at h1

/-- **`ε → 0` 的极限**（Evans §5.8.2 第二步）：`u ∈ C_c^∞`、`u ≥ 0`、`1 ≤ p < n` 时

`(n - p) ∫ u^p |x|^{-p} ≤ p ∫ u^{p-1} ‖x‖ ‖Du‖ |x|^{-p}`。 -/
theorem hardyP_eps_limit [NeZero n] {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (hc : HasCompactSupport u) (hnn : ∀ x, 0 ≤ u x) :
    ((n : ℝ) - p) * ∫ x, (u x) ^ p * ‖x‖ ^ (-p)
      ≤ p * ∫ x, u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p) := by
  classical
  have hp0 : 0 ≤ p := le_trans zero_le_one hp1
  have hpm0 : 0 ≤ p - 1 := by linarith
  set e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with he
  have hepos : ∀ k, 0 < e k := by
    intro k
    rw [he]
    positivity
  have hae0 : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simp
  have hL : Filter.Tendsto (fun k => ∫ x, (u x) ^ p * hardyPWeight p (e k) x)
      Filter.atTop (𝓝 (∫ x, (u x) ^ p * ‖x‖ ^ (-p))) := by
    refine tendsto_integral_of_dominated_convergence
      (F := fun k x => (u x) ^ p * hardyPWeight p (e k) x)
      (f := fun x => (u x) ^ p * ‖x‖ ^ (-p))
      (fun x : EuclideanSpace ℝ (Fin n) => (u x) ^ p * ‖x‖ ^ (-p)) ?_ ?_ ?_ ?_
    · intro k
      exact ((hu.continuous.rpow_const fun _ => Or.inr hp0).mul
        (hardyPWeight_contDiff (hepos k)).continuous).aestronglyMeasurable
    · exact hardyP_integrable_pow_weight hp1 hpn hu hc hnn
    · intro k
      filter_upwards [hae0] with x hx
      have hφ : hardyPWeight p (e k) x ≤ ‖x‖ ^ (-p) :=
        hardyPWeight_le_rpow_neg hp0 (hepos k) hx
      have h0 : 0 ≤ ‖x‖ ^ (-p) := Real.rpow_nonneg (norm_nonneg x) _
      have hp' : 0 ≤ (u x) ^ p := Real.rpow_nonneg (hnn x) p
      rw [Real.norm_of_nonneg (mul_nonneg hp' (hardyPWeight_pos (hepos k) x).le)]
      exact mul_le_mul_of_nonneg_left hφ hp'
    · filter_upwards [hae0] with x hx
      exact (hardyPWeight_tendsto_zero p hx).const_mul ((u x) ^ p)
  have hR : Filter.Tendsto (fun k => ∫ x,
        u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * hardyPWeight p (e k) x)
      Filter.atTop (𝓝 (∫ x, u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p))) := by
    refine tendsto_integral_of_dominated_convergence
      (F := fun k x => u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * hardyPWeight p (e k) x)
      (f := fun x => u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p))
      (fun x : EuclideanSpace ℝ (Fin n) =>
        u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p)) ?_ ?_ ?_ ?_
    · intro k
      have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
          u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ :=
        (((hu.continuous.rpow_const fun _ => Or.inr hpm0).mul continuous_norm).mul
          (hu.continuous_fderiv (by simp)).norm)
      exact (hcont.mul (hardyPWeight_contDiff (hepos k)).continuous).aestronglyMeasurable
    · exact hardyP_integrable_grad_weight hp1 hpn hu hc hnn
    · intro k
      filter_upwards [hae0] with x hx
      have hφ : hardyPWeight p (e k) x ≤ ‖x‖ ^ (-p) :=
        hardyPWeight_le_rpow_neg hp0 (hepos k) hx
      have h0 : 0 ≤ u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (hnn x) (p - 1)) (norm_nonneg x))
          (norm_nonneg _)
      have hφp : 0 ≤ hardyPWeight p (e k) x := (hardyPWeight_pos (hepos k) x).le
      rw [Real.norm_of_nonneg (mul_nonneg h0 hφp)]
      exact mul_le_mul_of_nonneg_left hφ h0
    · filter_upwards [hae0] with x hx
      exact (hardyPWeight_tendsto_zero p hx).const_mul
        (u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖)
  have hineq : ∀ k : ℕ, ((n : ℝ) - p) * ∫ x, (u x) ^ p * hardyPWeight p (e k) x
      ≤ p * ∫ x, u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * hardyPWeight p (e k) x :=
    fun k => hardyP_eps_inequality hp1 (hepos k) hu hc hnn
  exact le_of_tendsto_of_tendsto' (hL.const_mul _) (hR.const_mul _) hineq


/-! ## 实值 Hölder 与逐坐标估计 -/

/-- **实值 Hölder 不等式**（非负函数，由 `ℝ≥0∞` 版本转换）。 -/
theorem hardyP_holder_real {q p : ℝ} (hpq : q.HolderConjugate p)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfm : AEMeasurable f volume) (hgm : AEMeasurable g volume)
    (hfq : Integrable (fun x => f x ^ q)) (hgp : Integrable (fun x => g x ^ p))
    (hfg : Integrable (fun x => f x * g x)) :
    ∫ x, f x * g x ≤ (∫ x, f x ^ q) ^ (1 / q) * (∫ x, g x ^ p) ^ (1 / p) := by
  have hq1 : 1 < q := (Real.holderConjugate_iff.mp hpq).1
  have hp1 : 1 < p := (Real.holderConjugate_iff.mp hpq.symm).1
  have hq0 : 0 ≤ q := le_of_lt (lt_trans zero_lt_one hq1)
  have hp0 : 0 ≤ p := le_of_lt (lt_trans zero_lt_one hp1)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    hpq (ENNReal.measurable_ofReal.comp_aemeasurable hfm)
    (ENNReal.measurable_ofReal.comp_aemeasurable hgm)
  have hL : ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x)
      = ENNReal.ofReal (∫ x, f x * g x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfg
      (Filter.Eventually.of_forall fun x => mul_nonneg (hf0 x) (hg0 x))]
    exact lintegral_congr fun x => (ENNReal.ofReal_mul (hf0 x)).symm
  have hRf : ∫⁻ x, ENNReal.ofReal (f x) ^ q = ENNReal.ofReal (∫ x, f x ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfq
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hf0 x) q)]
    exact lintegral_congr fun x => ENNReal.ofReal_rpow_of_nonneg (hf0 x) hq0
  have hRg : ∫⁻ x, ENNReal.ofReal (g x) ^ p = ENNReal.ofReal (∫ x, g x ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgp
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hg0 x) p)]
    exact lintegral_congr fun x => ENNReal.ofReal_rpow_of_nonneg (hg0 x) hp0
  simp only [Pi.mul_apply, Function.comp_apply] at h
  rw [hL, hRf, hRg] at h
  have hAq0 : 0 ≤ ∫ x, f x ^ q :=
    integral_nonneg fun x => Real.rpow_nonneg (hf0 x) q
  have hBp0 : 0 ≤ ∫ x, g x ^ p :=
    integral_nonneg fun x => Real.rpow_nonneg (hg0 x) p
  rw [ENNReal.ofReal_rpow_of_nonneg hAq0 (by positivity : (0:ℝ) ≤ 1 / q),
    ENNReal.ofReal_rpow_of_nonneg hBp0 (by positivity : (0:ℝ) ≤ 1 / p)] at h
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hAq0 (1 / q))] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg hAq0 _) (Real.rpow_nonneg hBp0 _))).mp h

/-- `(u x)^{p-1} ‖x‖^{1-p}` 的可测性（`p > 1`）。 -/
theorem hardyP_aemeasurable_pow_sub {p : ℝ} (hp : 1 < p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hnn : ∀ x, 0 ≤ u x) :
    AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) => u x ^ (p - 1) * ‖x‖ ^ (1 - p)) volume := by
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin n) => u x ^ (p - 1) :=
    hu.continuous.rpow_const fun _ => Or.inr (by linarith : (0:ℝ) ≤ p - 1)
  have heq : (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (1 - p))
      = fun x => (‖x‖ ^ (p - 1))⁻¹ := by
    funext x
    rw [show 1 - p = -(p - 1) by ring]
    exact Real.rpow_neg (norm_nonneg x) (p - 1)
  have h2 : Measurable fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (1 - p) := by
    rw [heq]
    exact ((continuous_norm.rpow_const fun _ => Or.inr (by linarith : (0:ℝ) ≤ p - 1)).measurable).inv
  exact (h1.measurable.mul h2).aemeasurable

/-- **逐坐标 Hölder 估计**（`p > 1`）：

`∫ u^{p-1} ‖x‖ ‖∂ᵢu‖ ‖x‖^{-p} ≤ (∫ u^p ‖x‖^{-p})^{(p-1)/p} (∫ ‖∂ᵢu‖^p)^{1/p}`。 -/
theorem hardyP_holder_step [NeZero n] {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (hc : HasCompactSupport u) (hnn : ∀ x, 0 ≤ u x) (i : Fin n) :
    ∫ x, u x ^ (p - 1) * ‖x‖ * ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ * ‖x‖ ^ (-p)
      ≤ (∫ x, (u x) ^ p * ‖x‖ ^ (-p)) ^ ((p - 1) / p) *
        (∫ x, ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ ^ p) ^ (1 / p) := by
  classical
  have hp1 : 1 ≤ p := le_of_lt hp
  have hpne : p - 1 ≠ 0 := by linarith
  set q : ℝ := p / (p - 1) with hq
  have hpq : q.HolderConjugate p := by
    rw [hq]
    exact (Real.HolderConjugate.conjExponent hp).symm
  have hq1 : 1 < q := (Real.holderConjugate_iff.mp hpq).1
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun x => u x ^ (p - 1) * ‖x‖ ^ (1 - p) with hf
  set g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ with hg
  have hf0 : ∀ x, 0 ≤ f x := fun x =>
    mul_nonneg (Real.rpow_nonneg (hnn x) (p - 1)) (Real.rpow_nonneg (norm_nonneg x) (1 - p))
  have hg0 : ∀ x, 0 ≤ g x := fun x => norm_nonneg _
  have hid : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (1 - p) = ‖x‖ * ‖x‖ ^ (-p) := by
    intro x
    rw [show (1 - p : ℝ) = 1 + -p by ring,
      Real.rpow_add' (norm_nonneg x) (by linarith : (1:ℝ) + -p ≠ 0), Real.rpow_one]
  have hfg_eq : ∀ x, f x * g x
      = u x ^ (p - 1) * ‖x‖ * ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ * ‖x‖ ^ (-p) := by
    intro x
    simp only [hf, hg, hid x]
    ring
  have hfm : AEMeasurable f volume := hardyP_aemeasurable_pow_sub hp hu hnn
  have hgm : AEMeasurable g volume := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
        (fderiv ℝ u x) (EuclideanSpace.single i 1) :=
      (hu.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hcont.norm.measurable.aemeasurable
  have hfq_eq : ∀ x, f x ^ q = (u x) ^ p * ‖x‖ ^ (-p) := by
    intro x
    rw [hf, Real.mul_rpow (Real.rpow_nonneg (hnn x) (p - 1))
      (Real.rpow_nonneg (norm_nonneg x) (1 - p))]
    rw [← Real.rpow_mul (hnn x), ← Real.rpow_mul (norm_nonneg x)]
    rw [show (p - 1) * q = p from by rw [hq]; field_simp,
      show (1 - p) * q = -p from by rw [hq]; field_simp; ring]
  have hfq : Integrable (fun x => f x ^ q) := by
    have heq : (fun x => f x ^ q) = fun x => (u x) ^ p * ‖x‖ ^ (-p) := funext hfq_eq
    rw [heq]
    exact hardyP_integrable_pow_weight hp1 hpn hu hc hnn
  have hgp : Integrable (fun x => g x ^ p) := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) => g x := by
      have h1 : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
          (fderiv ℝ u x) (EuclideanSpace.single i 1) :=
        (hu.continuous_fderiv (by simp)).clm_apply continuous_const
      exact h1.norm
    have hcs : HasCompactSupport g := by
      refine hc.mono' ?_
      intro x hx
      by_contra hcon
      have hfd : fderiv ℝ u x = 0 := hardyP_fderiv_eq_zero_of_notMem_tsupport hcon
      exact hx (by simp [hg, hfd])
    have hcontp : Continuous fun x : EuclideanSpace ℝ (Fin n) => g x ^ p :=
      hcont.rpow_const fun _ => Or.inr (le_of_lt (lt_trans zero_lt_one hp))
    have hcs' : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) => g x ^ p := by
      refine hcs.mono' ?_
      intro x hx
      by_contra hcon
      have h0 : g x = 0 := image_eq_zero_of_notMem_tsupport hcon
      exact hx (by simp [h0, Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hp))])
    exact hcontp.integrable_of_hasCompactSupport hcs'
  have hfg : Integrable (fun x => f x * g x) := by
    have hbase : Integrable fun x : EuclideanSpace ℝ (Fin n) =>
        u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p) :=
      hardyP_integrable_grad_weight hp1 hpn hu hc hnn
    have heq : (fun x => f x * g x) = fun x =>
        u x ^ (p - 1) * ‖x‖ * ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ * ‖x‖ ^ (-p) :=
      funext hfg_eq
    rw [heq]
    refine hbase.mono' ?_ ?_
    · refine ((hfm.mul hgm).aestronglyMeasurable).congr ?_
      filter_upwards with x using hfg_eq x
    · filter_upwards with x
      have h0 : 0 ≤ u x ^ (p - 1) * ‖x‖ :=
        mul_nonneg (Real.rpow_nonneg (hnn x) (p - 1)) (norm_nonneg x)
      have hop : ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ ≤ ‖fderiv ℝ u x‖ := by
        have h := (fderiv ℝ u x).le_opNorm (EuclideanSpace.single i 1)
        simpa using h
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h0 (norm_nonneg _))
        (Real.rpow_nonneg (norm_nonneg x) (-p)))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hop h0)
        (Real.rpow_nonneg (norm_nonneg x) (-p))
  have hholder := hardyP_holder_real hpq hf0 hg0 hfm hgm hfq hgp hfg
  have hgp_eq : ∀ x, g x ^ p = ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ ^ p := by
    intro x
    rw [hg]
  rw [funext hfg_eq, funext hfq_eq, funext hgp_eq,
    show 1 / q = (p - 1) / p from by rw [hq]; field_simp] at hholder
  exact hholder


/-- `eLpNorm (u · ‖x‖⁻¹)` 的实积分表达式（`u ≥ 0` 可测）。 -/
theorem hardyP_eLpNorm_inv_norm_eq {p : ℝ} (hp : 0 < p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hnn : ∀ x, 0 ≤ u x) (hum : AEMeasurable u volume)
    (hint : Integrable (fun x => (u x) ^ p * ‖x‖ ^ (-p))) :
    eLpNorm (fun x => u x * ‖x‖⁻¹) (ENNReal.ofReal p) volume
      = ENNReal.ofReal ((∫ x, (u x) ^ p * ‖x‖ ^ (-p)) ^ (1 / p)) := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖u x * ‖x‖⁻¹‖ ^ p = (u x) ^ p * ‖x‖ ^ (-p) := by
    intro x
    have h1 : ‖u x * ‖x‖⁻¹‖ = u x * ‖x‖⁻¹ := by
      rw [Real.norm_of_nonneg (mul_nonneg (hnn x) (by positivity))]
    rw [h1]
    have h2 : (‖x‖⁻¹ : ℝ) = ‖x‖ ^ (-1 : ℝ) := (Real.rpow_neg_one ‖x‖).symm
    rw [h2, Real.mul_rpow (hnn x) (Real.rpow_nonneg (norm_nonneg x) (-1))]
    rw [← Real.rpow_mul (norm_nonneg x)]
    congr 1
    ring
  have hg : Integrable fun x : EuclideanSpace ℝ (Fin n) => ‖u x * ‖x‖⁻¹‖ ^ p := by
    have heq : (fun x => ‖u x * ‖x‖⁻¹‖ ^ p) = fun x => (u x) ^ p * ‖x‖ ^ (-p) :=
      funext hpt
    rw [heq]
    exact hint
  have hgm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => u x * ‖x‖⁻¹) volume := by
    have h3 : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖⁻¹) volume :=
      (continuous_norm.measurable.inv).aemeasurable
    exact (hum.mul h3).aestronglyMeasurable
  rw [hardyP_eLpNorm_eq_ofReal hp hgm hg]
  refine congrArg (fun t => ENNReal.ofReal (t ^ (1 / p))) ?_
  exact integral_congr_ae (Filter.Eventually.of_forall hpt)


/-- 逐坐标情形的可积性：`u^{p-1} ‖x‖ ‖∂ᵢu‖ ‖x‖^{-p}` 可积（`p < n`）。 -/
theorem hardyP_integrable_grad_single_weight [NeZero n] {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (hc : HasCompactSupport u) (hnn : ∀ x, 0 ≤ u x) (i : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      u x ^ (p - 1) * ‖x‖ * ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ * ‖x‖ ^ (-p)) := by
  have hbase : Integrable fun x : EuclideanSpace ℝ (Fin n) =>
      u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p) :=
    hardyP_integrable_grad_weight hp1 hpn hu hc hnn
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
      (fderiv ℝ u x) (EuclideanSpace.single i 1) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  refine hbase.mono' ?_ ?_
  · have h1 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => u x ^ (p - 1) * ‖x‖) volume :=
      ((hu.continuous.rpow_const fun _ => Or.inr (by linarith : (0:ℝ) ≤ p - 1)).mul
        continuous_norm).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) =>
        ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖) volume := hcont.norm.aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-p)) volume := by
      have heq : (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-p))
          = fun x => (‖x‖ ^ p)⁻¹ := by
        funext x
        exact Real.rpow_neg (norm_nonneg x) p
      rw [heq]
      exact ((continuous_norm.rpow_const fun _ => Or.inr (le_trans zero_le_one hp1)).measurable.inv).aestronglyMeasurable
    exact (h1.mul h2).mul h3
  · filter_upwards with x
    have h0 : 0 ≤ u x ^ (p - 1) * ‖x‖ :=
      mul_nonneg (Real.rpow_nonneg (hnn x) (p - 1)) (norm_nonneg x)
    have hop : ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ ≤ ‖fderiv ℝ u x‖ := by
      have h := (fderiv ℝ u x).le_opNorm (EuclideanSpace.single i 1)
      simpa using h
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h0 (norm_nonneg _))
      (Real.rpow_nonneg (norm_nonneg x) (-p)))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hop h0)
      (Real.rpow_nonneg (norm_nonneg x) (-p))


set_option maxHeartbeats 1000000 in
/-- **全空间 Hardy 不等式（`C_c^∞`，`p > 1`）**：

`‖u/|x|‖_{L^p} ≤ p/(n-p) Σᵢ ‖∂ᵢu‖_{L^p}`（`u ≥ 0`、`p < n`）。 -/
theorem hardyP_fullspace_contDiff [NeZero n] {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (hc : HasCompactSupport u) (hnn : ∀ x, 0 ≤ u x) :
    eLpNorm (fun x => u x * ‖x‖⁻¹) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (p / ((n : ℝ) - p)) *
        ∑ i : Fin n, eLpNorm (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1))
          (ENNReal.ofReal p) volume := by
  classical
  have hp1 : 1 ≤ p := le_of_lt hp
  have hp0 : 0 ≤ p := le_trans zero_le_one hp1
  have hnp : 0 < (n : ℝ) - p := by linarith
  set A : ℝ := ∫ x, (u x) ^ p * ‖x‖ ^ (-p) with hA
  set B : Fin n → ℝ := fun i => ∫ x, ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ ^ p with hB
  set H : Fin n → ℝ := fun i =>
    ∫ x, u x ^ (p - 1) * ‖x‖ * ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ * ‖x‖ ^ (-p) with hH
  set D : ℝ := ∫ x, u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p) with hD
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact integral_nonneg fun x =>
      mul_nonneg (Real.rpow_nonneg (hnn x) p) (Real.rpow_nonneg (norm_nonneg x) (-p))
  have hB0 : ∀ i, 0 ≤ B i := by
    intro i
    rw [hB]
    exact integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) p
  have hH0 : ∀ i, 0 ≤ H i := by
    intro i
    rw [hH]
    exact integral_nonneg fun x => mul_nonneg (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (hnn x) (p - 1)) (norm_nonneg x)) (norm_nonneg _))
      (Real.rpow_nonneg (norm_nonneg x) (-p))
  -- (i) `ε → 0`
  have heps : ((n : ℝ) - p) * A ≤ p * D := by
    rw [hA, hD]
    exact hardyP_eps_limit hp1 hpn hu hc hnn
  -- (ii) `D ≤ Σ Hᵢ`
  have hDint : Integrable fun x : EuclideanSpace ℝ (Fin n) =>
      u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p) :=
    hardyP_integrable_grad_weight hp1 hpn hu hc hnn
  have hHint : ∀ i : Fin n, Integrable fun x : EuclideanSpace ℝ (Fin n) =>
      u x ^ (p - 1) * ‖x‖ * ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ * ‖x‖ ^ (-p) :=
    fun i => hardyP_integrable_grad_single_weight hp1 hpn hu hc hnn i
  have hpt_le : ∀ x : EuclideanSpace ℝ (Fin n),
      u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p)
        ≤ ∑ i, u x ^ (p - 1) * ‖x‖ * ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖
            * ‖x‖ ^ (-p) := by
    intro x
    have hop : ‖fderiv ℝ u x‖ ≤ ∑ i, ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ := by
      simpa only [Real.norm_eq_abs] using norm_clm_le_sum_apply_single (fderiv ℝ u x)
    have h0 : 0 ≤ u x ^ (p - 1) * ‖x‖ * ‖x‖ ^ (-p) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (hnn x) (p - 1)) (norm_nonneg x))
        (Real.rpow_nonneg (norm_nonneg x) (-p))
    calc u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p)
        = (u x ^ (p - 1) * ‖x‖ * ‖x‖ ^ (-p)) * ‖fderiv ℝ u x‖ := by ring
      _ ≤ (u x ^ (p - 1) * ‖x‖ * ‖x‖ ^ (-p))
            * (∑ i, ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖) :=
          mul_le_mul_of_nonneg_left hop h0
      _ = ∑ i, u x ^ (p - 1) * ‖x‖ * ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖
            * ‖x‖ ^ (-p) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  have hDle : D ≤ ∑ i, H i := by
    rw [hD, hH]
    have hsum_int : Integrable fun x : EuclideanSpace ℝ (Fin n) =>
        ∑ i, u x ^ (p - 1) * ‖x‖ * ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖
          * ‖x‖ ^ (-p) :=
      integrable_finsetSum _ (fun i _ => hHint i)
    calc ∫ x, u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-p)
        ≤ ∫ x, ∑ i, u x ^ (p - 1) * ‖x‖ * ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖
            * ‖x‖ ^ (-p) :=
          integral_mono hDint hsum_int hpt_le
      _ = ∑ i, ∫ x, u x ^ (p - 1) * ‖x‖ * ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖
            * ‖x‖ ^ (-p) :=
          integral_finsetSum _ (fun i _ => hHint i)
  -- (iii) Hölder
  have hHle : ∀ i, H i ≤ A ^ ((p - 1) / p) * (B i) ^ (1 / p) := by
    intro i
    rw [hA, hB, hH]
    exact hardyP_holder_step hp hpn hu hc hnn i
  have hkey : ((n : ℝ) - p) * A ≤ p * (A ^ ((p - 1) / p) * ∑ i, (B i) ^ (1 / p)) := by
    have h1 : ∑ i, H i ≤ A ^ ((p - 1) / p) * ∑ i, (B i) ^ (1 / p) := by
      calc ∑ i, H i ≤ ∑ i, A ^ ((p - 1) / p) * (B i) ^ (1 / p) :=
            Finset.sum_le_sum fun i _ => hHle i
        _ = A ^ ((p - 1) / p) * ∑ i, (B i) ^ (1 / p) := by rw [Finset.mul_sum]
    have h2 : D ≤ A ^ ((p - 1) / p) * ∑ i, (B i) ^ (1 / p) := le_trans hDle h1
    calc ((n : ℝ) - p) * A ≤ p * D := heps
      _ ≤ p * (A ^ ((p - 1) / p) * ∑ i, (B i) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left h2 hp0
  -- 除法
  have hfin : A ^ (1 / p) ≤ p / ((n : ℝ) - p) * ∑ i, (B i) ^ (1 / p) := by
    rcases eq_or_lt_of_le hA0 with hAz | hAp
    · rw [← hAz, Real.zero_rpow (by positivity : (1 : ℝ) / p ≠ 0)]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hB0 i) _)
    · have hpowpos : 0 < A ^ ((p - 1) / p) := Real.rpow_pos_of_pos hAp _
      have hsplit : A = A ^ ((p - 1) / p) * A ^ (1 / p) := by
        rw [← Real.rpow_add hAp,
          show (p - 1) / p + 1 / p = 1 by
            rw [← add_div, sub_add_cancel, div_self (ne_of_gt (lt_trans zero_lt_one hp))],
          Real.rpow_one]
      have h5 : ((n : ℝ) - p) * A ^ (1 / p) ≤ p * ∑ i, (B i) ^ (1 / p) := by
        have h4 : A ^ ((p - 1) / p) * (((n : ℝ) - p) * A ^ (1 / p))
            ≤ A ^ ((p - 1) / p) * (p * ∑ i, (B i) ^ (1 / p)) := by
          calc A ^ ((p - 1) / p) * (((n : ℝ) - p) * A ^ (1 / p))
              = ((n : ℝ) - p) * (A ^ ((p - 1) / p) * A ^ (1 / p)) := by ring
            _ = ((n : ℝ) - p) * A := by rw [← hsplit]
            _ ≤ p * (A ^ ((p - 1) / p) * ∑ i, (B i) ^ (1 / p)) := hkey
            _ = A ^ ((p - 1) / p) * (p * ∑ i, (B i) ^ (1 / p)) := by ring
        exact le_of_mul_le_mul_left h4 hpowpos
      rw [div_mul_eq_mul_div, le_div_iff₀ hnp]
      linarith [h5]
  -- eLpNorm 形式
  have hAe : eLpNorm (fun x => u x * ‖x‖⁻¹) (ENNReal.ofReal p) volume
      = ENNReal.ofReal (A ^ (1 / p)) := by
    rw [hA]
    exact hardyP_eLpNorm_inv_norm_eq (lt_trans zero_lt_one hp) hnn
      hu.continuous.measurable.aemeasurable
      (hardyP_integrable_pow_weight hp1 hpn hu hc hnn)
  have hBe : ∀ i : Fin n,
      eLpNorm (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1))
        (ENNReal.ofReal p) volume = ENNReal.ofReal ((B i) ^ (1 / p)) := by
    intro i
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
        (fderiv ℝ u x) (EuclideanSpace.single i 1) :=
      (hu.continuous_fderiv (by simp)).clm_apply continuous_const
    rw [hB]
    exact hardyP_eLpNorm_eq_ofReal (lt_trans zero_lt_one hp) hcont.aestronglyMeasurable
      (by
        have h1 : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
            ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ := hcont.norm
        have h2 : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
            ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ ^ p :=
          h1.rpow_const fun _ => Or.inr hp0
        have hcs : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) =>
            ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ := by
          refine hc.mono' ?_
          intro x hx
          by_contra hcon
          have hfd : fderiv ℝ u x = 0 := hardyP_fderiv_eq_zero_of_notMem_tsupport hcon
          exact hx (by simp [hfd])
        have hcs' : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) =>
            ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ ^ p :=
          hcs.comp_left (g := fun t : ℝ => t ^ p)
            (Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hp)))
        exact h2.integrable_of_hasCompactSupport hcs')
  rw [hAe]
  have hsum : (∑ i : Fin n, eLpNorm (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1))
        (ENNReal.ofReal p) volume) = ∑ i, ENNReal.ofReal ((B i) ^ (1 / p)) :=
    Finset.sum_congr rfl fun i _ => hBe i
  rw [hsum]
  calc ENNReal.ofReal (A ^ (1 / p))
      ≤ ENNReal.ofReal (p / ((n : ℝ) - p) * ∑ i, (B i) ^ (1 / p)) :=
        ENNReal.ofReal_le_ofReal hfin
    _ = ENNReal.ofReal (p / ((n : ℝ) - p)) * ENNReal.ofReal (∑ i, (B i) ^ (1 / p)) :=
        ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal (p / ((n : ℝ) - p)) * ∑ i, ENNReal.ofReal ((B i) ^ (1 / p)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (hB0 i) _)]


set_option maxHeartbeats 1000000 in
/-- **全空间 Hardy 不等式（`C_c^∞`，`p = 1`）**：

`‖u/|x|‖_{L¹} ≤ 1/(n-1) Σᵢ ‖∂ᵢu‖_{L¹}`（`u ≥ 0`、`1 < n`）。 -/
theorem hardyP_fullspace_contDiff_one [NeZero n] {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 1 < n) (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hc : HasCompactSupport u)
    (hnn : ∀ x, 0 ≤ u x) :
    eLpNorm (fun x => u x * ‖x‖⁻¹) (ENNReal.ofReal 1) volume
      ≤ ENNReal.ofReal (1 / ((n : ℝ) - 1)) *
        ∑ i : Fin n, eLpNorm (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1))
          (ENNReal.ofReal 1) volume := by
  classical
  have hn1 : 0 < (n : ℝ) - 1 := by
    have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  set A : ℝ := ∫ x, u x * ‖x‖ ^ (-1 : ℝ) with hA
  set B : Fin n → ℝ := fun i => ∫ x, ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ with hB
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact integral_nonneg fun x =>
      mul_nonneg (hnn x) (Real.rpow_nonneg (norm_nonneg x) (-1 : ℝ))
  have hB0 : ∀ i, 0 ≤ B i := by
    intro i
    rw [hB]
    exact integral_nonneg fun x => norm_nonneg _
  have hae0 : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simp
  -- ε 极限（p = 1）
  have heps := hardyP_eps_limit (p := 1) le_rfl (by exact_mod_cast hn) hu hc hnn
  have hleft : ∫ x, (u x) ^ (1 : ℝ) * ‖x‖ ^ (-(1 : ℝ)) = A := by
    rw [hA]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.rpow_one]
  have hright : ∫ x, u x ^ ((1 : ℝ) - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖ ^ (-(1 : ℝ))
      = ∫ x, ‖fderiv ℝ u x‖ := by
    refine integral_congr_ae ?_
    filter_upwards [hae0] with x hx
    have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    simp only [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, one_mul,
      show -(1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    calc ‖x‖ * ‖fderiv ℝ u x‖ * ‖x‖⁻¹ = (‖x‖ * ‖x‖⁻¹) * ‖fderiv ℝ u x‖ := by ring
      _ = ‖fderiv ℝ u x‖ := by rw [mul_inv_cancel₀ hx0, one_mul]
  rw [hleft, hright] at heps
  -- 算子范数被坐标偏导之和控制
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ u x‖ ≤ ∑ i, ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ := by
    intro x
    simpa only [Real.norm_eq_abs] using norm_clm_le_sum_apply_single (fderiv ℝ u x)
  have hInt1 : Integrable fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ u x‖ := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ u x‖ :=
      (hu.continuous_fderiv (by simp)).norm
    have hcs : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ u x‖ := by
      refine hc.mono' ?_
      intro x hx
      by_contra hcon
      have hfd : fderiv ℝ u x = 0 := hardyP_fderiv_eq_zero_of_notMem_tsupport hcon
      exact hx (by simp [hfd])
    exact hcont.integrable_of_hasCompactSupport hcs
  have hBint : ∀ i : Fin n, Integrable fun x : EuclideanSpace ℝ (Fin n) =>
      ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ := by
    intro i
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
        ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ :=
      ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).norm
    have hcs : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) =>
        ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ := by
      refine hc.mono' ?_
      intro x hx
      by_contra hcon
      have hfd : fderiv ℝ u x = 0 := hardyP_fderiv_eq_zero_of_notMem_tsupport hcon
      exact hx (by simp [hfd])
    exact hcont.integrable_of_hasCompactSupport hcs
  have hnorm : ∫ x, ‖fderiv ℝ u x‖ ≤ ∑ i, B i := by
    have hsum_int : Integrable fun x : EuclideanSpace ℝ (Fin n) =>
        ∑ i, ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ :=
      integrable_finsetSum _ (fun i _ => hBint i)
    calc ∫ x, ‖fderiv ℝ u x‖
        ≤ ∫ x, ∑ i, ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ :=
          integral_mono hInt1 hsum_int hpt
      _ = ∑ i, ∫ x, ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ :=
          integral_finsetSum _ (fun i _ => hBint i)
      _ = ∑ i, B i := by rw [hB]
  have hmain : ((n : ℝ) - 1) * A ≤ ∑ i, B i := by
    calc ((n : ℝ) - 1) * A ≤ 1 * ∫ x, ‖fderiv ℝ u x‖ := heps
      _ = ∫ x, ‖fderiv ℝ u x‖ := one_mul _
      _ ≤ ∑ i, B i := hnorm
  have hfin : A ≤ 1 / ((n : ℝ) - 1) * ∑ i, B i := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn1]
    linarith [hmain]
  -- eLpNorm 形式
  have hAe : eLpNorm (fun x => u x * ‖x‖⁻¹) (ENNReal.ofReal 1) volume = ENNReal.ofReal A := by
    rw [hA]
    rw [hardyP_eLpNorm_inv_norm_eq (p := 1) (by norm_num) hnn
      hu.continuous.measurable.aemeasurable
      (hardyP_integrable_pow_weight (p := 1) le_rfl (by exact_mod_cast hn) hu hc hnn)]
    congr 1
    simp only [show (1 : ℝ) / 1 = 1 by norm_num, Real.rpow_one]
  have hBe : ∀ i : Fin n,
      eLpNorm (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1))
        (ENNReal.ofReal 1) volume = ENNReal.ofReal (B i) := by
    intro i
    rw [hB]
    rw [hardyP_eLpNorm_eq_ofReal (p := 1) (by norm_num)
      (((hu.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable)
      (by
        have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
            ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ :=
          ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).norm
        have hcs : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) =>
            ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ := by
          refine hc.mono' ?_
          intro x hx
          by_contra hcon
          have hfd : fderiv ℝ u x = 0 := hardyP_fderiv_eq_zero_of_notMem_tsupport hcon
          exact hx (by simp [hfd])
        simpa only [Real.rpow_one] using hcont.integrable_of_hasCompactSupport hcs)]
    congr 1
    simp only [show (1 : ℝ) / 1 = 1 by norm_num, Real.rpow_one]
  rw [hAe]
  have hsum : (∑ i : Fin n, eLpNorm (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1))
        (ENNReal.ofReal 1) volume) = ∑ i, ENNReal.ofReal (B i) :=
    Finset.sum_congr rfl fun i _ => hBe i
  rw [hsum]
  calc ENNReal.ofReal A
      ≤ ENNReal.ofReal (1 / ((n : ℝ) - 1) * ∑ i, B i) := ENNReal.ofReal_le_ofReal hfin
    _ = ENNReal.ofReal (1 / ((n : ℝ) - 1)) * ENNReal.ofReal (∑ i, B i) :=
        ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal (1 / ((n : ℝ) - 1)) * ∑ i, ENNReal.ofReal (B i) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hB0 i)]


/-! ## 从 `C_c^∞` 到紧支撑的 `W^{1,p}`（磨光 + Fatou） -/

set_option maxHeartbeats 1000000 in
/-- **全空间 Hardy 不等式（紧支撑 `W^{1,p}` 函数，`p > 1`）**：

设 `v ≥ 0`、`HasCompactSupport v`、`v ∈ L^p`，各坐标弱导数 `gᵢ ∈ L^p`。则

`‖v/|x|‖_{L^p} ≤ K Σᵢ ‖gᵢ‖_{L^p}`，

其中 `K` 是 `C_c^∞` 情形（`hK`）中的常数。证明：磨光 `v_ε → v` 于 `L^p`（磨光保非负性），
对每个 `ε` 用 `C_c^∞` 情形，再用 Fatou 取极限。 -/
theorem hardyP_fullspace_memWkp [NeZero n] {p : ℝ} (hp1 : 1 ≤ p) {K : ℝ≥0∞}
    (hK : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) w →
      HasCompactSupport w → (∀ x, 0 ≤ w x) →
      eLpNorm (fun x => w x * ‖x‖⁻¹) (ENNReal.ofReal p) volume
        ≤ K * ∑ i : Fin n, eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1))
          (ENNReal.ofReal p) volume)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv0 : ∀ x, 0 ≤ v x) (hc : HasCompactSupport v)
    (hvlp : MemLp v (ENNReal.ofReal p) volume)
    {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ i, HasWeakDeriv v (g i) i)
    (hglp : ∀ i, MemLp (g i) (ENNReal.ofReal p) volume) :
    eLpNorm (fun x => v x * ‖x‖⁻¹) (ENNReal.ofReal p) volume
      ≤ K * ∑ i : Fin n, eLpNorm (g i) (ENNReal.ofReal p) volume := by
  classical
  have hpP : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpne : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (lt_of_lt_of_le zero_lt_one hp1)
  have hεpos : ∀ m : ℕ, (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := fun m => by positivity
  have hεtend : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      Filter.Eventually.of_forall hεpos⟩
  set vm : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun m => mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) v with hvm
  have hvm_cd : ∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (vm m) := fun m =>
    mollify_contDiff (hvlp.locallyIntegrable hpP) _ (hεpos m)
  have hvm_cs : ∀ m, HasCompactSupport (vm m) := fun m =>
    mollify_hasCompactSupport hc _ (hεpos m)
  have hvm_nn : ∀ m x, 0 ≤ vm m x := by
    intro m x
    have hval : vm m x = ∫ y, molKernel (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) (x - y) * v y := rfl
    rw [hval]
    exact integral_nonneg fun y =>
      mul_nonneg (molKernel_nonneg _ _ _) (hv0 y)
  have hderiv : ∀ (m : ℕ) (i : Fin n),
      (fun x : EuclideanSpace ℝ (Fin n) => (fderiv ℝ (vm m) x) (EuclideanSpace.single i 1))
        = fun x => mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) (g i) x := by
    intro m i
    simp only [hvm]
    exact approx_iterDeriv_mollify_single (hg i) _ (hεpos m)
  have hstep : ∀ m, eLpNorm (fun x => vm m x * ‖x‖⁻¹) (ENNReal.ofReal p) volume
      ≤ K * ∑ i : Fin n, eLpNorm (g i) (ENNReal.ofReal p) volume := by
    intro m
    have h1 := hK (vm m) (hvm_cd m) (hvm_cs m) (hvm_nn m)
    have h2 : ∑ i : Fin n, eLpNorm (fun x => (fderiv ℝ (vm m) x)
          (EuclideanSpace.single i 1)) (ENNReal.ofReal p) volume
        ≤ ∑ i : Fin n, eLpNorm (g i) (ENNReal.ofReal p) volume := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hderiv m i]
      exact lpTools_eLpNorm_mollify_le _ (hεpos m) hpP hptop (hglp i)
    calc eLpNorm (fun x => vm m x * ‖x‖⁻¹) (ENNReal.ofReal p) volume
        ≤ K * ∑ i : Fin n, eLpNorm (fun x => (fderiv ℝ (vm m) x)
            (EuclideanSpace.single i 1)) (ENNReal.ofReal p) volume := h1
      _ ≤ K * ∑ i : Fin n, eLpNorm (g i) (ENNReal.ofReal p) volume := by
          simpa only [mul_comm] using mul_le_mul_left h2 K
  -- `vm → v` 于 `L^p`，取 a.e. 收敛子列
  have hconv : Tendsto (fun m => eLpNorm (fun x => vm m x - v x) (ENNReal.ofReal p) volume)
      atTop (𝓝 0) := by
    have h := (mollify_tendsto_Lp' (n := n) hpP hptop hvlp).comp hεtend
    refine h.congr' (Filter.Eventually.of_forall fun m => ?_)
    simp only [Function.comp_apply, lpToolsMollify_of_pos (hεpos m)]
    congr 1
  have htim : TendstoInMeasure volume vm atTop v :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top hpne hptop hconv
  obtain ⟨ns, hns, hae⟩ := htim.exists_seq_tendsto_ae
  refine sobolevIneq.eLpNorm_le_of_tendsto_ae_of_eventually_le (p := p) (by linarith)
    (μ := volume)
    (f := fun k => fun x => vm (ns k) x * ‖x‖⁻¹)
    (g := fun x => v x * ‖x‖⁻¹)
    (C := fun _ => K * ∑ i : Fin n, eLpNorm (g i) (ENNReal.ofReal p) volume)
    (Clim := K * ∑ i : Fin n, eLpNorm (g i) (ENNReal.ofReal p) volume)
    ?_ ?_ ?_ ?_ ?_
  · intro k
    exact ((hvm_cd (ns k)).continuous.measurable.mul continuous_norm.measurable.inv)
  · exact hvlp.aestronglyMeasurable.mul
      (continuous_norm.measurable.inv).aestronglyMeasurable
  · filter_upwards [hae] with x hx
    exact hx.mul_const ‖x‖⁻¹
  · exact Filter.Eventually.of_forall fun k => hstep (ns k)
  · exact tendsto_const_nhds


/-! ## 局部化到球 `B(0,1)`：截断 + 弱导数 Leibniz -/

/-- 若函数在球外恒为零，则其全空间 `eLpNorm` 等于球上的 `eLpNorm`。 -/
theorem hardyP_eLpNorm_eq_restrict_ball {q : ℝ≥0∞} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 → f x = 0) :
    eLpNorm f q volume = eLpNorm f q (volume.restrict (Metric.ball 0 1)) := by
  have hpoint : f = (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator f := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      exact hf x hx
  rw [hpoint, eLpNorm_indicator_eq_eLpNorm_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact (Set.indicator_of_mem hx f).symm

set_option maxHeartbeats 2000000 in
/-- **球上的 Hardy 不等式（归约到全空间版本）**：

设全空间 Hardy 不等式对每个紧支撑、非负的 `w ∈ W^{1,p}(ℝⁿ)` 成立（常数 `k`），
则对 `u ∈ W^{1,p}(B(0,1))`、`u ≥ 0` 有

`∃ C ≥ 0, ‖u/|x|‖_{L^p(B)} ≤ C · ‖u‖_{W^{1,p}(B)}`。

证明：取光滑截断 `ζ`（`ζ ≡ 1` 于 `B(0,\frac{1}{2})`、`tsupport ζ ⊆ B(0,1)`），
对 `w = ζu` 用全空间版本；在 `{|x| ≥ \frac{1}{2}}` 上用 `|x|^{-1} ≤ 2`。 -/
theorem hardyP_ball_inequality [NeZero n] {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < n) {k : ℝ}
    (hk0 : 0 ≤ k)
    (hK : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ), (∀ x, 0 ≤ w x) → HasCompactSupport w →
      MemLp w (ENNReal.ofReal p) volume →
      ∀ (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ), (∀ i, HasWeakDeriv w (g i) i) →
        (∀ i, MemLp (g i) (ENNReal.ofReal p) volume) →
      eLpNorm (fun x => w x * ‖x‖⁻¹) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal k * ∑ i, eLpNorm (g i) (ENNReal.ofReal p) volume)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn (ENNReal.ofReal p) 1 (Metric.ball 0 1) u) (hpos : ∀ x, 0 ≤ u x) :
    ∃ C : ℝ, 0 ≤ C ∧
      eLpNorm (fun x => u x * ‖x‖⁻¹) (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 1))
        ≤ ENNReal.ofReal C *
          wkpENorm (ENNReal.ofReal p) 1 (Metric.ball 0 1) u hu := by
  classical
  set B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1 with hBdef
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hpP : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1
  obtain ⟨hu_lp, hw⟩ := memWkpOn_one_iff.mp hu
  choose g hg hglp using hw
  set W : ℝ≥0∞ := wkpENorm (ENNReal.ofReal p) 1 B u hu with hWdef
  have hWg : ∀ i : Fin n, eLpNorm (g i) (ENNReal.ofReal p) (volume.restrict B) ≤ W := by
    intro i
    have hchoose := wkpENorm_ge_choose hu [i] (by simp)
    have hweq : HasWeakDerivMulti u [i] (Classical.choose (hu [i] (by simp))) :=
      (Classical.choose_spec (hu [i] (by simp))).1
    have hae : g i =ᵐ[volume] Classical.choose (hu [i] (by simp)) :=
      HasWeakDerivMulti.ae_eq (hasWeakDerivMulti_singleton (hg i)) hweq
    rw [eLpNorm_congr_ae (ae_restrict_of_ae hae)]
    exact hchoose
  have hWu : eLpNorm u (ENNReal.ofReal p) (volume.restrict B) ≤ W := by
    have hchoose := wkpENorm_ge_choose hu [] (by simp)
    have hweq : Classical.choose (hu [] (by simp)) = u :=
      (Classical.choose_spec (hu [] (by simp))).1
    rwa [hweq] at hchoose
  obtain ⟨V, hVo, hKV, hVU, ζ, hζcd, hζc, hζts, hζ0, hζ1, hζV⟩ :=
    exists_smoothPartitionOfUnity_compact (n := n) (U := B) (by rw [hBdef]; exact Metric.isOpen_ball)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) (by
        rw [hBdef]
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        rw [Metric.mem_ball, dist_zero_right]
        linarith)
  have hfd_cs : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ ζ x‖ := by
    refine hζc.mono' ?_
    intro x hx
    by_contra hcon
    have h0 : fderiv ℝ ζ x = 0 := hardyP_fderiv_eq_zero_of_notMem_tsupport hcon
    exact hx (by simp [h0])
  obtain ⟨M, hM0, hM⟩ :=
    hardySharp_exists_abs_le ((hζcd.continuous_fderiv (by simp)).norm) hfd_cs
  have hM' : ∀ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ ζ x‖ ≤ M := by
    intro x
    have h := hM x
    rwa [abs_of_nonneg (norm_nonneg _)] at h
  have hζz : ∀ x, x ∉ B → ζ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hζts h))
  have hζdz : ∀ x, x ∉ B → fderiv ℝ ζ x = 0 := fun x hx =>
    hardyP_fderiv_eq_zero_of_notMem_tsupport (fun h => hx (hζts h))
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ζ x * u x with hwdef
  have hw0 : ∀ x, 0 ≤ w x := fun x => mul_nonneg (hζ0 x) (hpos x)
  have hwz : ∀ x, x ∉ B → w x = 0 := by
    intro x hx
    simp only [hwdef, hζz x hx, zero_mul]
  have hwc : HasCompactSupport w := by
    refine hζc.mono' ?_
    intro x hx
    by_contra hcon
    have h0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hcon
    exact hx (by simp [hwdef, h0])
  have hwB : MemLp w (ENNReal.ofReal p) (volume.restrict B) := by
    refine MemLp.of_le hu_lp ?_ ?_
    · exact ((hζcd.continuous.measurable.aemeasurable.mul hu_lp.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_of_nonneg (hw0 x), Real.norm_of_nonneg (hpos x)]
      calc ζ x * u x ≤ 1 * u x := mul_le_mul_of_nonneg_right (hζ1 x) (hpos x)
        _ = u x := one_mul _
  have hwBc : MemLp w (ENNReal.ofReal p) (volume.restrict Bᶜ) := by
    have hzero : w =ᵐ[volume.restrict Bᶜ] 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hBm.compl]
      filter_upwards with x hx
      exact hwz x hx
    exact MemLp.zero.ae_eq hzero.symm
  have hwlp : MemLp w (ENNReal.ofReal p) volume := by
    rw [← Measure.restrict_add_restrict_compl (μ := volume) hBm]
    exact hwB.add_measure hwBc
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne n))
  have hlocu : LocallyIntegrable u volume := (hg (Classical.arbitrary (Fin n))).1
  have hlocg : ∀ i, LocallyIntegrable (g i) volume := fun i => (hg i).2.1
  set h : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x =>
    ζ x * g i x + (fderiv ℝ ζ x) (EuclideanSpace.single i 1) * u x with hhdef
  have hwd : ∀ i, HasWeakDeriv w (h i) i := by
    intro i
    refine HasWeakDeriv.mul_left (hg i) hlocu (hlocg i) hζcd ?_ ?_
    · refine (hlocu.mul_continuous hζcd.continuous).congr ?_
      filter_upwards with x
      exact mul_comm (u x) (ζ x)
    · have h1 : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) => g i x * ζ x) volume :=
        (hlocg i).mul_continuous hζcd.continuous
      have h2 : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) =>
          (fderiv ℝ ζ x) (EuclideanSpace.single i 1) * u x) volume := by
        have h2' := hlocu.mul_continuous (continuous_fderiv_apply hζcd (EuclideanSpace.single i 1))
        refine h2'.congr ?_
        filter_upwards with x
        exact mul_comm (u x) ((fderiv ℝ ζ x) (EuclideanSpace.single i 1))
      have h3 := h1.add h2
      refine h3.congr ?_
      filter_upwards with x
      simp only [Pi.add_apply]
      ring
  have hhz : ∀ i (x : EuclideanSpace ℝ (Fin n)), x ∉ B → h i x = 0 := by
    intro i x hx
    simp [hhdef, hζz x hx, hζdz x hx]
  have hhB : ∀ i, MemLp (h i) (ENNReal.ofReal p) (volume.restrict B) := by
    intro i
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
        (fderiv ℝ ζ x) (EuclideanSpace.single i 1) := continuous_fderiv_apply hζcd _
    refine MemLp.of_le (((hglp i).norm.add ((hu_lp.norm).const_mul M))) ?_ ?_
    · exact ((hζcd.continuous.measurable.aemeasurable.mul (hglp i).aestronglyMeasurable.aemeasurable).add
        (hcont.measurable.aemeasurable.mul hu_lp.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    · filter_upwards with x
      have h1 : ‖(fderiv ℝ ζ x) (EuclideanSpace.single i 1)‖ ≤ M := by
        refine le_trans ?_ (hM' x)
        have hle := (fderiv ℝ ζ x).le_opNorm (EuclideanSpace.single i 1)
        simpa using hle
      have h2 : ‖ζ x‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (hζ0 x)]
        exact hζ1 x
      calc ‖h i x‖ = ‖ζ x * g i x + (fderiv ℝ ζ x) (EuclideanSpace.single i 1) * u x‖ := rfl
        _ ≤ ‖ζ x * g i x‖ + ‖(fderiv ℝ ζ x) (EuclideanSpace.single i 1) * u x‖ := norm_add_le _ _
        _ = ‖ζ x‖ * ‖g i x‖ + ‖(fderiv ℝ ζ x) (EuclideanSpace.single i 1)‖ * ‖u x‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ 1 * ‖g i x‖ + M * ‖u x‖ :=
            add_le_add (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
        _ = ‖g i x‖ + M * ‖u x‖ := by rw [one_mul]
        _ = ‖‖g i x‖ + M * ‖u x‖‖ := by
            rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _)))]
  have hhBc : ∀ i, MemLp (h i) (ENNReal.ofReal p) (volume.restrict Bᶜ) := by
    intro i
    have hzero : h i =ᵐ[volume.restrict Bᶜ] 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hBm.compl]
      filter_upwards with x hx
      exact hhz i x hx
    exact MemLp.zero.ae_eq hzero.symm
  have hhlp : ∀ i, MemLp (h i) (ENNReal.ofReal p) volume := by
    intro i
    rw [← Measure.restrict_add_restrict_compl (μ := volume) hBm]
    exact (hhB i).add_measure (hhBc i)
  have hstep := hK w hw0 hwc hwlp h hwd hhlp
  have hterm : ∀ i : Fin n, eLpNorm (h i) (ENNReal.ofReal p) volume ≤ W + ENNReal.ofReal M * W := by
    intro i
    rw [hardyP_eLpNorm_eq_restrict_ball (fun x hx => hhz i x hx)]
    have hdec : h i = (fun x => ζ x * g i x) + fun x =>
        (fderiv ℝ ζ x) (EuclideanSpace.single i 1) * u x := by
      funext x
      simp only [hhdef, Pi.add_apply]
    rw [hdec]
    refine le_trans (eLpNorm_add_le (p := ENNReal.ofReal p) hpP) (add_le_add ?_ ?_)
    · refine le_trans (eLpNorm_mono ?_ ?_) (hWg i)
      · exact (hζcd.continuous.measurable.aemeasurable.mul (hglp i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      · intro x
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (by
          rw [Real.norm_of_nonneg (hζ0 x)]; exact hζ1 x)
    · have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
          (fderiv ℝ ζ x) (EuclideanSpace.single i 1) := continuous_fderiv_apply hζcd _
      calc eLpNorm (fun x => (fderiv ℝ ζ x) (EuclideanSpace.single i 1) * u x)
            (ENNReal.ofReal p) (volume.restrict B)
          ≤ eLpNorm (fun x => M * ‖u x‖) (ENNReal.ofReal p) (volume.restrict B) := by
            refine eLpNorm_mono
              (hcont.measurable.aemeasurable.mul hu_lp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable ?_
            intro x
            calc ‖(fderiv ℝ ζ x) (EuclideanSpace.single i 1) * u x‖
                = ‖(fderiv ℝ ζ x) (EuclideanSpace.single i 1)‖ * ‖u x‖ := norm_mul _ _
              _ ≤ M * ‖u x‖ := by
                  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                  refine le_trans ?_ (hM' x)
                  have hle := (fderiv ℝ ζ x).le_opNorm (EuclideanSpace.single i 1)
                  simpa using hle
              _ = ‖M * ‖u x‖‖ :=
                  (Real.norm_of_nonneg (mul_nonneg hM0 (norm_nonneg _))).symm
        _ = ENNReal.ofReal M * eLpNorm u (ENNReal.ofReal p) (volume.restrict B) := by
            rw [show (fun x : EuclideanSpace ℝ (Fin n) => M * ‖u x‖)
                = M • fun x => ‖u x‖ from rfl]
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM0,
              eLpNorm_norm u hu_lp.aestronglyMeasurable]
        _ ≤ ENNReal.ofReal M * W := by
            simpa only [mul_comm] using mul_le_mul_left hWu (ENNReal.ofReal M)
  have hsum_bound : ∑ i : Fin n, eLpNorm (h i) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal ((n : ℝ) * (1 + M)) * W := by
    calc ∑ i : Fin n, eLpNorm (h i) (ENNReal.ofReal p) volume
        ≤ ∑ _i : Fin n, (W + ENNReal.ofReal M * W) := Finset.sum_le_sum fun i _ => hterm i
      _ = (n : ℝ≥0∞) * (W + ENNReal.ofReal M * W) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal ((n : ℝ) * (1 + M)) * W := by
          have hn : ((n : ℝ≥0∞)) = ENNReal.ofReal (n : ℝ) := by simp
          have hMe : ENNReal.ofReal (1 + M) = 1 + ENNReal.ofReal M := by
            rw [ENNReal.ofReal_add zero_le_one (by linarith)]
            norm_num
          have hnm : ENNReal.ofReal ((n : ℝ) * (1 + M))
              = ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (1 + M) :=
            ENNReal.ofReal_mul (by positivity)
          rw [hnm, hMe, hn]
          ring
  have hLHS : eLpNorm (fun x => u x * ‖x‖⁻¹) (ENNReal.ofReal p) (volume.restrict B)
      ≤ eLpNorm (fun x => w x * ‖x‖⁻¹) (ENNReal.ofReal p) volume
        + 2 * eLpNorm u (ENNReal.ofReal p) (volume.restrict B) := by
    have hdec : (fun x : EuclideanSpace ℝ (Fin n) => u x * ‖x‖⁻¹)
        = (fun x => w x * ‖x‖⁻¹) + fun x => (1 - ζ x) * u x * ‖x‖⁻¹ := by
      funext x
      simp only [hwdef, Pi.add_apply]
      ring
    rw [hdec]
    refine le_trans (eLpNorm_add_le (p := ENNReal.ofReal p) hpP) (add_le_add ?_ ?_)
    · exact eLpNorm_mono_measure _ Measure.restrict_le_self
    · have hbound : ∀ᵐ x ∂(volume.restrict B),
          ‖(1 - ζ x) * u x * ‖x‖⁻¹‖ ≤ ‖(2 : ℝ) * ‖u x‖‖ := by
        filter_upwards [ae_restrict_mem hBm] with x hx
        by_cases hx2 : ‖x‖ ≤ 1 / 2
        · have hxV : x ∈ V := hKV (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx2)
          rw [hζV x hxV]
          simp
        · have hx2' : 1 / 2 < ‖x‖ := lt_of_not_ge hx2
          have hinv : ‖x‖⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by positivity) (by norm_num)]
            linarith
          have h1 : |1 - ζ x| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [hζ0 x, hζ1 x]
          calc ‖(1 - ζ x) * u x * ‖x‖⁻¹‖
              = |1 - ζ x| * |u x| * ‖x‖⁻¹ := by
                  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
                    Real.norm_of_nonneg (by positivity)]
              _ ≤ 1 * |u x| * 2 := by
                  refine mul_le_mul (mul_le_mul h1 le_rfl (abs_nonneg _) (by norm_num)) hinv
                    (by positivity) (by norm_num)
              _ = ‖(2 : ℝ) * ‖u x‖‖ := by
                  have h2 : ‖(2 : ℝ) * ‖u x‖‖ = 2 * ‖u x‖ :=
                    Real.norm_of_nonneg (by positivity)
                  rw [h2]
                  have h3 : ‖u x‖ = |u x| := Real.norm_eq_abs _
                  rw [h3]
                  ring
      calc eLpNorm (fun x => (1 - ζ x) * u x * ‖x‖⁻¹) (ENNReal.ofReal p) (volume.restrict B)
          ≤ eLpNorm (fun x => (2 : ℝ) * ‖u x‖) (ENNReal.ofReal p) (volume.restrict B) := by
            refine eLpNorm_mono_ae ?_ hbound
            have hm1 : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) =>
                (1 - ζ x) * u x) (volume.restrict B) :=
              (measurable_const.sub hζcd.continuous.measurable).aemeasurable.mul
                hu_lp.aestronglyMeasurable.aemeasurable
            have hm2 : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖⁻¹)
                (volume.restrict B) :=
              (continuous_norm.measurable.inv).aemeasurable
            exact (hm1.mul hm2).aestronglyMeasurable
        _ = 2 * eLpNorm u (ENNReal.ofReal p) (volume.restrict B) := by
            rw [show (fun x : EuclideanSpace ℝ (Fin n) => (2 : ℝ) * ‖u x‖)
                = (2 : ℝ) • fun x => ‖u x‖ from rfl]
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by norm_num : (0:ℝ) ≤ 2),
              eLpNorm_norm u hu_lp.aestronglyMeasurable]
            norm_num
  refine ⟨k * ((n : ℝ) * (1 + M)) + 2, by positivity, ?_⟩
  calc eLpNorm (fun x => u x * ‖x‖⁻¹) (ENNReal.ofReal p) (volume.restrict B)
      ≤ eLpNorm (fun x => w x * ‖x‖⁻¹) (ENNReal.ofReal p) volume
        + 2 * eLpNorm u (ENNReal.ofReal p) (volume.restrict B) := hLHS
    _ ≤ ENNReal.ofReal k * (ENNReal.ofReal ((n : ℝ) * (1 + M)) * W) + 2 * W := by
        refine add_le_add ?_ ?_
        · calc eLpNorm (fun x => w x * ‖x‖⁻¹) (ENNReal.ofReal p) volume
              ≤ ENNReal.ofReal k * ∑ i : Fin n, eLpNorm (h i) (ENNReal.ofReal p) volume := hstep
            _ ≤ ENNReal.ofReal k * (ENNReal.ofReal ((n : ℝ) * (1 + M)) * W) := by
                gcongr
        · simpa only [mul_comm] using mul_le_mul_left hWu 2
    _ = ENNReal.ofReal (k * ((n : ℝ) * (1 + M)) + 2) * W := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hk0,
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by norm_num)]


/-! ## 主定理 -/

set_option maxHeartbeats 2000000 in
/-- **Hardy 不等式（Evans §5.8.2）**：设 `1 ≤ p < n`、`u ∈ W^{1,p}(B(0,1))`、`u ≥ 0`，则

`‖u/|x|‖_{L^p(B)} ≤ C ‖u‖_{W^{1,p}(B)}`。

即 `AdditionalTopics.hardyInequality`（陈述保持一般 `p` 形式不变）。 -/
theorem hardyP_hardyInequality [NeZero n] {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn (ENNReal.ofReal p) 1 (Metric.ball 0 1) u) (hpos : ∀ x, 0 ≤ u x) :
    ∃ C : ℝ, 0 ≤ C ∧
      eLpNorm (fun x => u x * ‖x‖⁻¹) (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 1))
        ≤ ENNReal.ofReal C *
          wkpENorm (ENNReal.ofReal p) 1 (Metric.ball 0 1) u hu := by
  rcases eq_or_lt_of_le hp1 with hp_eq | hp_gt
  · -- `p = 1`
    subst hp_eq
    have hn1 : 1 < n := by exact_mod_cast hpn
    have hKA : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) w →
        HasCompactSupport w → (∀ x, 0 ≤ w x) →
        eLpNorm (fun x => w x * ‖x‖⁻¹) (ENNReal.ofReal 1) volume
          ≤ ENNReal.ofReal (1 / ((n : ℝ) - 1)) *
            ∑ i : Fin n, eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1))
              (ENNReal.ofReal 1) volume :=
      fun w hcd hcs hn => hardyP_fullspace_contDiff_one hn1 hcd hcs hn
    have hK : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ), (∀ x, 0 ≤ w x) → HasCompactSupport w →
        MemLp w (ENNReal.ofReal 1) volume →
        ∀ (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ), (∀ i, HasWeakDeriv w (g i) i) →
          (∀ i, MemLp (g i) (ENNReal.ofReal 1) volume) →
        eLpNorm (fun x => w x * ‖x‖⁻¹) (ENNReal.ofReal 1) volume
          ≤ ENNReal.ofReal (1 / ((n : ℝ) - 1)) *
            ∑ i, eLpNorm (g i) (ENNReal.ofReal 1) volume :=
      fun w hw0 hwc hwlp g hg hglp =>
        hardyP_fullspace_memWkp (p := 1) le_rfl hKA hw0 hwc hwlp hg hglp
    exact hardyP_ball_inequality (p := 1) le_rfl (by linarith)
      (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) - 1)) hK hu hpos
  · -- `p > 1`
    have hKA : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) w →
        HasCompactSupport w → (∀ x, 0 ≤ w x) →
        eLpNorm (fun x => w x * ‖x‖⁻¹) (ENNReal.ofReal p) volume
          ≤ ENNReal.ofReal (p / ((n : ℝ) - p)) *
            ∑ i : Fin n, eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1))
              (ENNReal.ofReal p) volume :=
      fun w hcd hcs hn => hardyP_fullspace_contDiff hp_gt hpn hcd hcs hn
    have hK : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ), (∀ x, 0 ≤ w x) → HasCompactSupport w →
        MemLp w (ENNReal.ofReal p) volume →
        ∀ (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ), (∀ i, HasWeakDeriv w (g i) i) →
          (∀ i, MemLp (g i) (ENNReal.ofReal p) volume) →
        eLpNorm (fun x => w x * ‖x‖⁻¹) (ENNReal.ofReal p) volume
          ≤ ENNReal.ofReal (p / ((n : ℝ) - p)) *
            ∑ i, eLpNorm (g i) (ENNReal.ofReal p) volume :=
      fun w hw0 hwc hwlp g hg hglp =>
        hardyP_fullspace_memWkp (p := p) hp1 hKA hw0 hwc hwlp hg hglp
    exact hardyP_ball_inequality hp1 hpn (by positivity : (0 : ℝ) ≤ p / ((n : ℝ) - p)) hK hu hpos


end LeanProject.PDE
