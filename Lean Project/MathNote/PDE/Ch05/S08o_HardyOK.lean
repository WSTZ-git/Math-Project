import MathNote.PDE.Ch05.S08n_HardyEnd

/-!
# 第 5 章 §8 Hardy 不等式：第 4 步（恒等式与常数优化）与第 5 步（`H¹` 逼近 + Fatou）

对应 LaTeX：`contents/Chapter-05/section-08.tex` 第 123–250 行（`theorem:ch05-Hardy`）。

`S08n_HardyEnd.lean` 已证第 3 步 `∫_{B(0,r)} div Z = 0`。本文件在其上完成：

## 第 4 步（笔记 185–228 行）

由 `div Z = n u²/r² − (n−2)u²/‖x‖² + 2β u (x·Du)` 在球上积分并移项，得

`(n−2)∫u²/‖x‖² = (n/r²)∫u² + ∫2β u (x·Du)`，

交给 `hardyBall_ineq_of_divergence`（带 `ε` 的 Cauchy 不等式与常数优化在 `S08l` 已证）。

## 第 5 步（`u ∈ C^∞(\overline{B(0,r)})`：第 137 行按 `NOTES_ISSUES` 第 7 条修正后的假设）

取 `χ ∈ C_c^∞`，`χ ≡ 1` 于 `closedBall 0 r`、`tsupport χ ⊆ B(0,r')`（`r' > r`），
`w := χu` 全局 `C¹`；对 `w` 在 `B(0,r)` 上用第 4 步，再注意 `w = u`、`Dw = Du` 于 `B(0,r)`。

一般 `u ∈ H¹(B(0,r))` 的情形在 `S08p_HardyGen.lean` 的 `theorem_ch05_Hardy` 完成。
-/

open MeasureTheory Filter Metric
open scoped ENNReal Topology NNReal

set_option maxHeartbeats 4000000

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## 一、第 4 步所需的可积性 -/

section Integrability

/-- 球上 `u²` 的可积性（`u` 在闭球上连续）。 -/
theorem integrableOn_hardy_u_sq {r : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) :
    IntegrableOn (fun x => u x ^ 2) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume :=
  ((hu.continuous.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).mono_set
    (Metric.ball_subset_closedBall)

/-- 球上 `u²/‖x‖²` 的可积性（`n ≥ 3`，`u` 在球上有界）。 -/
theorem integrableOn_hardy_u_sq_div_norm_sq [NeZero n] {r M : ℝ} (hn : 3 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    (hM : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ≤ M) :
    IntegrableOn (fun x => u x ^ 2 / ‖x‖ ^ 2) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
      volume := by
  have hbase : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => (‖x‖ ^ 2)⁻¹)
      (Metric.ball 0 r) volume := integrableOn_ball_inv_norm_sq (n := n) hn (r := r)
  have hbdd : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => M ^ 2 * (‖x‖ ^ 2)⁻¹)
      (Metric.ball 0 r) volume := hbase.const_mul (M ^ 2)
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => u x ^ 2 / ‖x‖ ^ 2)
      (volume.restrict (Metric.ball 0 r)) :=
    ((hu.continuous.pow 2).measurable.div (measurable_norm.pow_const 2)).aestronglyMeasurable
  refine hbdd.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have hux : |u x| ≤ M := hM x hx
  have hu2 : |u x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hux 2
  have hsq : |‖x‖ ^ 2| = ‖x‖ ^ 2 := abs_of_nonneg (by positivity)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (u x)), hsq, ← sq_abs,
    div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hu2 (by positivity)

/-- `2β u (x·Du)` 在球上的可积性（`n ≥ 3`，`u`、`Du` 在球上有界）。 -/
theorem integrableOn_hardy_beta_mul_fderiv [NeZero n] {r M M₁ : ℝ} (hn : 3 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    (hM : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ≤ M)
    (hM₁ : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖fderiv ℝ u x‖ ≤ M₁)
    (hM0 : 0 ≤ M) (hM₁0 : 0 ≤ M₁) :
    IntegrableOn (fun x => 2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume := by
  have hbase : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => (‖x‖ ^ 2)⁻¹)
      (Metric.ball 0 r) volume := integrableOn_ball_inv_norm_sq (n := n) hn (r := r)
  have hbdd : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => 2 * M * M₁ * r * (‖x‖ ^ 2)⁻¹)
      (Metric.ball 0 r) volume := hbase.const_mul (2 * M * M₁ * r)
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) => 2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x)
      (volume.restrict (Metric.ball 0 r)) := by
    have hbetam : Measurable (hardyBallBeta (n := n) r) := by
      unfold hardyBallBeta
      exact measurable_const.sub ((measurable_norm.pow_const 2).inv)
    have hfdm : Measurable fun x : EuclideanSpace ℝ (Fin n) => (fderiv ℝ u x) x :=
      ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_id).measurable
    exact (((measurable_const.mul hbetam).mul hu.continuous.measurable).mul hfdm).aestronglyMeasurable
  refine hbdd.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have hbd : |2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x|
      ≤ 2 * M * M₁ * r * (‖x‖ ^ 2)⁻¹ := by
    rcases eq_or_ne x 0 with hxzero | hx0
    · subst hxzero
      simp
    · have hxr : ‖x‖ < r := by rwa [Metric.mem_ball, dist_zero_right] at hx
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hx2 : (0 : ℝ) < ‖x‖ ^ 2 := by positivity
      have hβabs : |hardyBallBeta r x| ≤ (‖x‖ ^ 2)⁻¹ := by
        have hle : (r ^ 2)⁻¹ ≤ (‖x‖ ^ 2)⁻¹ := by
          simpa [one_div] using one_div_le_one_div_of_le hx2 (show ‖x‖ ^ 2 ≤ r ^ 2 by nlinarith)
        have hβ0 : hardyBallBeta r x ≤ 0 := by
          unfold hardyBallBeta
          linarith
        rw [abs_of_nonpos hβ0]
        unfold hardyBallBeta
        have hr2inv : (0 : ℝ) < (r ^ 2)⁻¹ := by
          have : 0 < r := lt_trans hxpos hxr
          positivity
        linarith
      have hop : |(fderiv ℝ u x) x| ≤ M₁ * ‖x‖ := by
        calc |(fderiv ℝ u x) x| ≤ ‖fderiv ℝ u x‖ * ‖x‖ := (fderiv ℝ u x).le_opNorm x
          _ ≤ M₁ * ‖x‖ := by gcongr; exact hM₁ x hx
      have hu : |u x| ≤ M := hM x hx
      have h2' : (0 : ℝ) ≤ (‖x‖ ^ 2)⁻¹ := by positivity
      calc |2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x|
          = 2 * |hardyBallBeta r x| * |u x| * |(fderiv ℝ u x) x| := by
            rw [show (2 : ℝ) * hardyBallBeta r x * u x * (fderiv ℝ u x) x
                = 2 * hardyBallBeta r x * (u x * (fderiv ℝ u x) x) by ring]
            simp only [abs_mul, abs_two]
            ring
        _ ≤ 2 * ((‖x‖ ^ 2)⁻¹) * M * (M₁ * ‖x‖) := by gcongr
        _ = 2 * M * M₁ * ((‖x‖ ^ 2)⁻¹ * ‖x‖) := by ring
        _ ≤ 2 * M * M₁ * ((‖x‖ ^ 2)⁻¹ * r) := by
            have hle : ‖x‖ ≤ r := hxr.le
            have h1 : (0 : ℝ) ≤ 2 * M * M₁ * (‖x‖ ^ 2)⁻¹ := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hle h2']
        _ = 2 * M * M₁ * r * (‖x‖ ^ 2)⁻¹ := by ring
  rw [Real.norm_eq_abs]
  exact hbd

end Integrability

/-! ## 二、第 4 步：三项积分拆分与移项 -/

section Step4

/-- 球上 `‖Du‖²` 的可积性（`u ∈ C¹`）。 -/
theorem integrableOn_hardy_norm_fderiv_sq {r : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) :
    IntegrableOn (fun x => ‖fderiv ℝ u x‖ ^ 2) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
      volume :=
  (((hu.continuous_fderiv (by norm_num)).norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).mono_set
    (Metric.ball_subset_closedBall)

/-- **第 4 步（拆分）**：`∫_B div Z` 拆成三项积分。 -/
theorem hardyBallDiv_integral_split [NeZero n] {r : ℝ} (hr : 0 < r) (hn : 3 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, hardyBallDiv r u x
      = (n : ℝ) / r ^ 2 * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, u x ^ 2)
        - ((n : ℝ) - 2) *
            (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, u x ^ 2 / ‖x‖ ^ 2)
        + (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
            2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x) := by
  classical
  obtain ⟨M, hMclosed⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r)
    |>.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨M₁, hM₁closed⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r)
    |>.exists_bound_of_continuousOn (hu.continuous_fderiv (by simp)).continuousOn
  have hM : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ≤ M := by
    intro x hx
    have h1 := hMclosed x (Metric.ball_subset_closedBall hx)
    rwa [Real.norm_eq_abs] at h1
  have hM₁ : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖fderiv ℝ u x‖ ≤ M₁ := by
    intro x hx
    exact hM₁closed x (Metric.ball_subset_closedBall hx)
  have hM0 : 0 ≤ M := by
    have h1 := hM 0 (Metric.mem_ball_self hr)
    have h2 : (0 : ℝ) ≤ |u 0| := abs_nonneg _
    linarith
  have hM₁0 : 0 ≤ M₁ := by
    have h1 := hM₁ 0 (Metric.mem_ball_self hr)
    have h2 : (0 : ℝ) ≤ ‖fderiv ℝ u 0‖ := norm_nonneg _
    linarith
  have hD := integrableOn_hardy_u_sq (n := n) (r := r) hu
  have hA := integrableOn_hardy_u_sq_div_norm_sq (n := n) (r := r) (M := M) hn hu hM
  have hE := integrableOn_hardy_beta_mul_fderiv (n := n) (r := r) (M := M) (M₁ := M₁)
    hn hu hM hM₁ hM0 hM₁0
  have h1 : IntegrableOn (fun x => (n : ℝ) * u x ^ 2 / r ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume := by
    have h := hD.const_mul ((n : ℝ) / r ^ 2)
    refine h.congr ?_
    filter_upwards with x
    ring
  have h2 : IntegrableOn (fun x => ((n : ℝ) - 2) * u x ^ 2 / ‖x‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume := by
    have h := hA.const_mul ((n : ℝ) - 2)
    refine h.congr ?_
    filter_upwards with x
    ring
  have hI1 : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        (n : ℝ) * u x ^ 2 / r ^ 2)
      = (n : ℝ) / r ^ 2 * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, u x ^ 2) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) => (n : ℝ) * u x ^ 2 / r ^ 2)
        = fun x => ((n : ℝ) / r ^ 2) * u x ^ 2 := by
      funext x
      ring
    rw [hfun, integral_const_mul]
  have hI2 : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        ((n : ℝ) - 2) * u x ^ 2 / ‖x‖ ^ 2)
      = ((n : ℝ) - 2) *
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, u x ^ 2 / ‖x‖ ^ 2) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) => ((n : ℝ) - 2) * u x ^ 2 / ‖x‖ ^ 2)
        = fun x => ((n : ℝ) - 2) * (u x ^ 2 / ‖x‖ ^ 2) := by
      funext x
      ring
    rw [hfun, integral_const_mul]
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) => hardyBallDiv r u x)
      = (fun x => (n : ℝ) * u x ^ 2 / r ^ 2)
        - (fun x => ((n : ℝ) - 2) * u x ^ 2 / ‖x‖ ^ 2)
        + (fun x => 2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x) := by
    funext x
    rfl
  rw [hfun, integral_add' (h1.sub h2) hE, integral_sub' h1 h2, hI1, hI2]

/-- **第 4 步（移项）**：`(n−2)∫u²/‖x‖² = (n/r²)∫u² + ∫2β u (x·Du)`。 -/
theorem hardyBallDiv_identity [NeZero n] {r : ℝ} (hr : 0 < r) (hn : 3 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) :
    ((n : ℝ) - 2) * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, u x ^ 2 / ‖x‖ ^ 2)
      = (n : ℝ) / r ^ 2 * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, u x ^ 2)
        + (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
            2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x) := by
  have hz := hardyBallDiv_integral_eq_zero (n := n) hr hn hu
  rw [hardyBallDiv_integral_split (n := n) hr hn hu] at hz
  linarith

/-- **第 4 步（结论）**：`C¹` 情形的 Hardy 不等式（球上，Evans 常数）。 -/
theorem theorem_ch05_Hardy_contDiff [NeZero n] {r : ℝ} (hn : 3 ≤ n) (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, u x ^ 2 / ‖x‖ ^ 2
      ≤ 4 * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
          (‖fderiv ℝ u x‖ ^ 2 + hardyBallC n * u x ^ 2 / r ^ 2) := by
  classical
  obtain ⟨M, hMclosed⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r)
    |>.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨M₁, hM₁closed⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r)
    |>.exists_bound_of_continuousOn (hu.continuous_fderiv (by simp)).continuousOn
  have hM : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ≤ M := by
    intro x hx
    have h1 := hMclosed x (Metric.ball_subset_closedBall hx)
    rwa [Real.norm_eq_abs] at h1
  have hM₁ : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖fderiv ℝ u x‖ ≤ M₁ := by
    intro x hx
    exact hM₁closed x (Metric.ball_subset_closedBall hx)
  have hM0 : 0 ≤ M := by
    have h1 := hM 0 (Metric.mem_ball_self hr)
    have h2 : (0 : ℝ) ≤ |u 0| := abs_nonneg _
    linarith
  have hM₁0 : 0 ≤ M₁ := by
    have h1 := hM₁ 0 (Metric.mem_ball_self hr)
    have h2 : (0 : ℝ) ≤ ‖fderiv ℝ u 0‖ := norm_nonneg _
    linarith
  exact hardyBall_ineq_of_divergence (n := n) hn hr
    (integrableOn_hardy_u_sq_div_norm_sq (n := n) (r := r) (M := M) hn hu hM)
    (integrableOn_hardy_norm_fderiv_sq (n := n) (r := r) hu)
    (integrableOn_hardy_u_sq (n := n) (r := r) hu)
    (integrableOn_hardy_beta_mul_fderiv (n := n) (r := r) (M := M) (M₁ := M₁)
      hn hu hM hM₁ hM0 hM₁0)
    (hardyBallDiv_identity (n := n) hr hn hu)

end Step4

end

end LeanProject.PDE

/-!
# 第 5 章 §8 Hardy 不等式：第 5 步（`u ∈ C^∞(\overline{B(0,r)})` 情形）—— 工作文件
-/

open MeasureTheory Filter Metric
open scoped ENNReal Topology NNReal

set_option maxHeartbeats 8000000

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## 一、光滑截断 -/

/-- 存在 `C^∞` 截断 `χ`：`χ ≡ 1` 于 `closedBall 0 r`，`tsupport χ ⊆ ball 0 r'`。 -/
theorem exists_hardyO_cutoff {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') :
    ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Metric.ball 0 r' ∧
      (∀ x, ‖x‖ ≤ r → χ x = 1) := by
  have hρ1 : r < (r + r') / 2 := by linarith
  have hρ2 : (r + r') / 2 < r' := by linarith
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨r, (r + r') / 2, hr, hρ1⟩
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · exact b.contDiff
  · exact b.hasCompactSupport
  · intro x hx
    rw [ContDiffBump.tsupport_eq, Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_ball, dist_zero_right]
    change ‖x‖ ≤ (r + r') / 2 at hx
    linarith
  · intro x hx
    exact b.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx)

/-- 与截断相乘后全局 `C¹`。 -/
theorem contDiff_one_mul_of_contDiffOn_ball {r' : ℝ}
    {u χ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (Metric.ball 0 r'))
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hts : tsupport χ ⊆ Metric.ball 0 r') :
    ContDiff ℝ 1 (fun x => χ x * u x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Metric.ball 0 r'
  · exact (hχ.contDiffAt.mul (hu.contDiffAt (Metric.isOpen_ball.mem_nhds hx))).of_le (by simp)
  · have hx' : x ∈ (tsupport χ)ᶜ := fun h => hx (hts h)
    have hopen : IsOpen (tsupport χ)ᶜ := (isClosed_tsupport χ).isOpen_compl
    have hconst : ContDiffWithinAt ℝ 1 (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ))
        (tsupport χ)ᶜ x := contDiffWithinAt_const
    have hcongr : ContDiffWithinAt ℝ 1 (fun y => χ y * u y) (tsupport χ)ᶜ x :=
      hconst.congr (fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]) (by
        rw [image_eq_zero_of_notMem_tsupport hx', zero_mul])
    exact hcongr.contDiffAt (hopen.mem_nhds hx')

/-! ## 二、`u` 在闭球邻域上 `C^∞` 情形的 Hardy 不等式 -/

/-- **Hardy 不等式（`u ∈ C^∞(\overline{B(0,r)})` 情形，即 `u` 在 `B(0,r')` 上 `C^∞`、`r' > r`）**：
`∫_{B(0,r)} u²/‖x‖² ≤ 4∫_{B(0,r)} (‖Du‖² + C u²/r²)`，`C = n/(2(n−2+√((n−3)(n−1))))`。

证明：取 `χ ∈ C_c^∞`，`χ ≡ 1` 于 `closedBall 0 r`、`tsupport χ ⊆ ball 0 r'`；
`w := χu` 全局 `C¹`，对 `w` 在 `B(0,r)` 上用第 4 步的 `C¹` 情形的 Hardy 不等式，
再注意 `w = u`、`Dw = Du` 于 `B(0,r)`。 -/
theorem theorem_ch05_Hardy_contDiffOn_closedBall [NeZero n] {r r' : ℝ} (hn : 3 ≤ n)
    (hr : 0 < r) (hrr' : r < r')
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (Metric.ball 0 r')) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, u x ^ 2 / ‖x‖ ^ 2
      ≤ 4 * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
          (‖fderiv ℝ u x‖ ^ 2 + hardyBallC n * u x ^ 2 / r ^ 2) := by
  classical
  obtain ⟨χ, hχcd, _hχc, hχts, hχ1⟩ := exists_hardyO_cutoff (n := n) hr hrr'
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun x => χ x * u x with hw
  have hwcd : ContDiff ℝ 1 w := contDiff_one_mul_of_contDiffOn_ball hu hχcd hχts
  have hH := theorem_ch05_Hardy_contDiff (n := n) hn hr hwcd
  have hweq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, w x = u x := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    simp only [hw]
    rw [hχ1 x hx.le, one_mul]
  have hDweq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      fderiv ℝ w x = fderiv ℝ u x := by
    intro x hx
    have hnb : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∈ 𝓝 x :=
      closedBall_mem_nhds_of_mem hx
    have heq : w =ᶠ[𝓝 x] u := by
      filter_upwards [hnb] with y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      simp only [hw]
      rw [hχ1 y hy, one_mul]
    exact heq.fderiv_eq
  have hI1 : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, w x ^ 2 / ‖x‖ ^ 2)
      = ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, u x ^ 2 / ‖x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [hweq x hx]
  have hI2 : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        (‖fderiv ℝ w x‖ ^ 2 + hardyBallC n * w x ^ 2 / r ^ 2))
      = ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
          (‖fderiv ℝ u x‖ ^ 2 + hardyBallC n * u x ^ 2 / r ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [hDweq x hx, hweq x hx]
  rw [← hI1, ← hI2]
  exact hH

end

end LeanProject.PDE
