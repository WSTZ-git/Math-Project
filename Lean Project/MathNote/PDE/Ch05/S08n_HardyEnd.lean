import MathNote.PDE.Ch05.S08m_HardyFin

/-!
# 第 5 章 §8 Hardy 不等式：第 3 步的极限与第 5 步

对应 LaTeX：`contents/Chapter-05/section-08.tex` 第 123–250 行（`theorem:ch05-Hardy`）。

## 第 3 步：两个极限

`S08m_HardyFin.lean` 已证点形式

`∑ᵢ ∂ᵢ(ψ_δ η_ρ Zᵢ) = ψ_δ η_ρ div Z + η_ρ (∇ψ_δ·Z) + ψ_δ (∇η_ρ·Z)`。

本文件把 `ψ_δ η_ρ Z` 的每个分量的全空间散度定理求和，再沿 `δ → 0`、`ρ → 0`
取极限（控制收敛 + `O(δ^{n−2})` 估计），得 `∫_{B(0,r)} div Z = 0`，
并由此得到第 4 步所需的恒等式与 `H¹` 情形的 Hardy 不等式。

## 第 5 步：`H¹` 逼近 + Fatou

按 `NOTES_ISSUES` 第 40 条：由 `H¹` 收敛取 a.e. 收敛子列，对该子列用 Fatou。
-/

open MeasureTheory Filter Metric
open scoped ENNReal Topology NNReal

set_option maxHeartbeats 4000000

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## 一、截断半径序列 -/

/-- 第 3 步取极限用的半径序列 `e_k = (r/4)/(k+1)`。 -/
noncomputable def hardySeq (r : ℝ) (k : ℕ) : ℝ := (r / 4) / ((k : ℝ) + 1)

theorem hardySeq_pos {r : ℝ} (hr : 0 < r) (k : ℕ) : 0 < hardySeq r k := by
  unfold hardySeq
  positivity

theorem hardySeq_le_four {r : ℝ} (hr : 0 < r) (k : ℕ) : hardySeq r k ≤ r / 4 := by
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by
    have h : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hpos : (0 : ℝ) < r / 4 := by positivity
  unfold hardySeq
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  calc r / 4 = r / 4 * 1 := by ring
    _ ≤ r / 4 * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left hk hpos.le

theorem tendsto_hardySeq (r : ℝ) :
    Tendsto (fun k : ℕ => hardySeq r k) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  unfold hardySeq
  simpa [div_eq_mul_inv, mul_comm] using h.const_mul (r / 4)

theorem tendsto_hardySeq_pow {n : ℕ} (hn : 3 ≤ n) (r : ℝ) :
    Tendsto (fun k : ℕ => hardySeq r k ^ (n - 2)) atTop (𝓝 0) := by
  have h := (tendsto_hardySeq r).pow (n - 2)
  rwa [zero_pow (by omega : n - 2 ≠ 0)] at h

/-- `η_ρ` 在 `‖x‖ ≥ r` 处为零（含边界）。 -/
theorem hardyEta_zero_of_le {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : r ≤ ‖x‖) : hardyEta (n := n) r ρ x = 0 :=
  hardyEta_zero hρ hρr hx

/-- `∇η_ρ·Z = 0` 于 `‖x‖ ≥ r`（`β_r` 的零点与 `φ'` 的零点）。 -/
theorem hardyEtaGradZ_eq_zero_of_le {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : r ≤ ‖x‖) :
    hardyEtaGradZ r r ρ u x = 0 := by
  have hr : 0 < r := lt_of_lt_of_le hρ hρr
  have hσ : (0 : ℝ) < r ^ 2 - (r - ρ) ^ 2 := hardyEta_sq_denom_pos hρ hρr
  rcases lt_or_eq_of_le hx with h | h
  · have harg : (r ^ 2 - ‖x‖ ^ 2) / (r ^ 2 - (r - ρ) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) hσ.le
    unfold hardyEtaGradZ
    rw [deriv_hardyPhi_eq_zero_of_nonpos harg]
    ring
  · unfold hardyEtaGradZ
    have hzero : ‖x‖ ^ 2 / r ^ 2 - 1 = 0 := by
      rw [← h, div_self (pow_ne_zero 2 hr.ne')]
      ring
    rw [hzero]
    ring

/-- 三项之和在 `‖x‖ ≥ r` 处为零。 -/
theorem hardyPsiEtaZ_sum_eq_zero_of_le {r δ ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : r ≤ ‖x‖) :
    hardyPsi (n := n) δ x * hardyEta r ρ x * hardyBallDiv r u x
      + hardyEta r ρ x * hardyPsiGradZ r u δ x
      + hardyPsi (n := n) δ x * hardyEtaGradZ r r ρ u x = 0 := by
  rw [hardyEta_zero_of_le hρ hρr hx, hardyEtaGradZ_eq_zero_of_le hρ hρr hx]
  ring

/-! ## 二、`ψ_δ η_ρ Z` 的散度积分为零 -/

/-- 每个分量 `∂ᵢ(ψ_δ η_ρ Zᵢ)` 的全空间积分为零（`C¹` 紧支撑的散度定理）。 -/
theorem hardyBall_integral_fderiv_psiEtaZ {r δ ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) (hδ : 0 < δ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin n) :
    ∫ x, (fderiv ℝ (fun y => hardyPsi (n := n) δ y * hardyEta r ρ y * hardyBallZ r u i y) x)
      (EuclideanSpace.single i (1 : ℝ)) = 0 :=
  hardyP_integral_fderiv_single_eq_zero_one
    (contDiff_hardyPsiEtaZ (r := r) (s := r) hρ hρr hδ hu i)
    (hasCompactSupport_hardyPsiEtaZ (r := r) (s := r) hρ hρr i) i

theorem integrable_fderiv_psiEtaZ {r δ ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) (hδ : 0 < δ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin n) :
    Integrable (fun x => (fderiv ℝ
      (fun y => hardyPsi (n := n) δ y * hardyEta r ρ y * hardyBallZ r u i y) x)
      (EuclideanSpace.single i (1 : ℝ))) volume := by
  have hcd : ContDiff ℝ 1
      (fun y => hardyPsi (n := n) δ y * hardyEta r ρ y * hardyBallZ r u i y) :=
    contDiff_hardyPsiEtaZ (r := r) (s := r) hρ hρr hδ hu i
  have hcont : Continuous (fun x => (fderiv ℝ
      (fun y => hardyPsi (n := n) δ y * hardyEta r ρ y * hardyBallZ r u i y) x)
      (EuclideanSpace.single i (1 : ℝ))) :=
    (hcd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport (fun x => (fderiv ℝ
      (fun y => hardyPsi (n := n) δ y * hardyEta r ρ y * hardyBallZ r u i y) x)
      (EuclideanSpace.single i (1 : ℝ))) :=
    hasCompactSupport_fderiv_apply
      (hasCompactSupport_hardyPsiEtaZ (r := r) (s := r) hρ hρr i) _
  exact hcont.integrable_of_hasCompactSupport hcs

/-- 求和后的散度积分为零。 -/
theorem integral_sum_fderiv_psiEtaZ_eq_zero {r δ ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hδ : 0 < δ) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫ x, ∑ i, (fderiv ℝ
        (fun y => hardyPsi (n := n) δ y * hardyEta r ρ y * hardyBallZ r u i y) x)
        (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  rw [integral_finsetSum Finset.univ
    (f := fun i x => (fderiv ℝ
      (fun y => hardyPsi (n := n) δ y * hardyEta r ρ y * hardyBallZ r u i y) x)
      (EuclideanSpace.single i (1 : ℝ)))
    (fun i _ => integrable_fderiv_psiEtaZ hρ hρr hδ hu i)]
  exact Finset.sum_eq_zero (fun i _ => hardyBall_integral_fderiv_psiEtaZ hρ hρr hδ hu i)

/-- 逐点恒等式化为此前两项之和。 -/
theorem integral_psiEtaZ_eq_integral_sum [NeZero n] {r δ ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hδ : 0 < δ) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫ x, ∑ i, (fderiv ℝ
        (fun y => hardyPsi (n := n) δ y * hardyEta r ρ y * hardyBallZ r u i y) x)
        (EuclideanSpace.single i (1 : ℝ))
      = ∫ x, (hardyPsi (n := n) δ x * hardyEta r ρ x * hardyBallDiv r u x
          + hardyEta r ρ x * hardyPsiGradZ r u δ x
          + hardyPsi (n := n) δ x * hardyEtaGradZ r r ρ u x) := by
  refine integral_congr_ae ?_
  have h0 : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    have hset : {a : EuclideanSpace ℝ (Fin n) | ¬ a ≠ 0} = {0} := by
      ext a
      simp
    rw [hset]
    exact measure_singleton (0 : EuclideanSpace ℝ (Fin n))
  filter_upwards [h0] with x hx
  exact sum_fderiv_hardyPsiEtaZ_eq (r := r) hr (s := r) hρ hρr hδ hu hx

/-- 三项之和的支撑含于球 `B(0,r)`，故全空间积分等于球上积分。 -/
theorem integral_sum_eq_integral_ball {r δ ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    ∫ x, (hardyPsi (n := n) δ x * hardyEta r ρ x * hardyBallDiv r u x
        + hardyEta r ρ x * hardyPsiGradZ r u δ x
        + hardyPsi (n := n) δ x * hardyEtaGradZ r r ρ u x)
      = ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
          (hardyPsi (n := n) δ x * hardyEta r ρ x * hardyBallDiv r u x
            + hardyEta r ρ x * hardyPsiGradZ r u δ x
            + hardyPsi (n := n) δ x * hardyEtaGradZ r r ρ u x) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [Metric.mem_ball, not_lt, dist_zero_right] at hx
    exact hardyPsiEtaZ_sum_eq_zero_of_le hρ hρr hx)).symm

section Split

/-- 三个被积函数在球上可积。 -/
theorem integrableOn_hardyPsiEta_mul_divZ {r δ ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) (hδ : 0 < δ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) :
    IntegrableOn (fun x => hardyPsi (n := n) δ x * hardyEta r ρ x * hardyBallDiv r u x)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume :=
  ((continuous_hardyPsiEta_mul_hardyBallDiv (r := r) hu hδ r ρ).integrable_of_hasCompactSupport
    (hasCompactSupport_hardyPsiEta_mul_hardyBallDiv (r := r) (s := r) hρ hρr)).integrableOn

theorem integrableOn_hardyEta_mul_psiGradZ {r δ ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) :
    IntegrableOn (fun x => hardyEta (n := n) r ρ x * hardyPsiGradZ r u δ x)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume :=
  ((continuous_hardyEta_mul_hardyPsiGradZ (r := r) hu δ r ρ).integrable_of_hasCompactSupport
    (hasCompactSupport_hardyEta_mul_hardyPsiGradZ (r := r) (s := r) hρ hρr)).integrableOn

theorem integrableOn_hardyPsi_mul_etaGradZ {r δ ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) :
    IntegrableOn (fun x => hardyPsi (n := n) δ x * hardyEtaGradZ r r ρ u x)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume :=
  ((continuous_hardyPsi_mul_hardyEtaGradZ (r := r) hu δ r ρ).integrable_of_hasCompactSupport
    (hasCompactSupport_hardyPsi_mul_hardyEtaGradZ (r := r) (s := r) hρ hρr)).integrableOn

/-- 球上积分拆成三项。 -/
theorem integral_ball_split_three {r δ ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) (hδ : 0 < δ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        (hardyPsi (n := n) δ x * hardyEta r ρ x * hardyBallDiv r u x
          + hardyEta r ρ x * hardyPsiGradZ r u δ x
          + hardyPsi (n := n) δ x * hardyEtaGradZ r r ρ u x)
      = (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
            hardyPsi (n := n) δ x * hardyEta r ρ x * hardyBallDiv r u x)
        + (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
            hardyEta r ρ x * hardyPsiGradZ r u δ x)
        + (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
            hardyPsi (n := n) δ x * hardyEtaGradZ r r ρ u x) := by
  have ha := integrableOn_hardyPsiEta_mul_divZ (n := n) (r := r) hρ hρr hδ hu
  have hb := integrableOn_hardyEta_mul_psiGradZ (n := n) (r := r) hρ hρr (δ := δ) hu
  have hc := integrableOn_hardyPsi_mul_etaGradZ (n := n) (r := r) hρ hρr (δ := δ) hu
  rw [integral_add (f := fun x => hardyPsi (n := n) δ x * hardyEta r ρ x * hardyBallDiv r u x
        + hardyEta r ρ x * hardyPsiGradZ r u δ x)
      (g := fun x => hardyPsi (n := n) δ x * hardyEtaGradZ r r ρ u x) (ha.add hb) hc,
    integral_add (f := fun x => hardyPsi (n := n) δ x * hardyEta r ρ x * hardyBallDiv r u x)
      (g := fun x => hardyEta r ρ x * hardyPsiGradZ r u δ x) ha hb]

end Split

/-- **第 3 步的核心恒等式**：对任意 `δ, ρ > 0`（`ρ ≤ r`），
`∫_{B(0,r)} ψ_δ η_ρ div Z + ∫_{B(0,r)} η_ρ (∇ψ_δ·Z) + ∫_{B(0,r)} ψ_δ (∇η_ρ·Z) = 0`。 -/
theorem hardyBall_psiEta_integral_eq_zero [NeZero n] {r δ ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hδ : 0 < δ) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
          hardyPsi (n := n) δ x * hardyEta r ρ x * hardyBallDiv r u x)
        + (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
            hardyEta r ρ x * hardyPsiGradZ r u δ x)
        + (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
            hardyPsi (n := n) δ x * hardyEtaGradZ r r ρ u x) = 0 := by
  rw [← integral_ball_split_three hρ hρr hδ hu, ← integral_sum_eq_integral_ball hρ hρr,
    ← integral_psiEtaZ_eq_integral_sum hr hρ hρr hδ hu, integral_sum_fderiv_psiEtaZ_eq_zero
      hρ hρr hδ hu]

/-! ## 三、第一个极限：`∫ ψ_δ η_ρ div Z → ∫ div Z` -/

/-- `ψ_δ (x) → 1`（`δ → 0`，`x ≠ 0`）。 -/
theorem eventually_hardyPsi_eq_one {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) : ∀ᶠ k : ℕ in atTop, hardyPsi (n := n) (hardySeq r k) x = 1 := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hev : ∀ᶠ k : ℕ in atTop, Real.sqrt 2 * hardySeq r k ≤ ‖x‖ := by
    have htend : Tendsto (fun k : ℕ => Real.sqrt 2 * hardySeq r k) atTop (𝓝 0) := by
      simpa using (tendsto_hardySeq r).const_mul (Real.sqrt 2)
    have hmem : Set.Iio ‖x‖ ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hnorm
    exact (htend.eventually hmem).mono (fun k hk => hk.le)
  filter_upwards [hev, Filter.Eventually.of_forall (fun k => hardySeq_pos hr k)] with k hk hkpos
  exact hardyPsi_one_of_le hkpos hk

/-- `η_ρ (x) → 1`（`ρ → 0`，`‖x‖ < r`）。 -/
theorem eventually_hardyEta_eq_one {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ < r) : ∀ᶠ k : ℕ in atTop, hardyEta (n := n) r (hardySeq r k) x = 1 := by
  have hgap : 0 < r - ‖x‖ := by linarith
  have hev : ∀ᶠ k : ℕ in atTop, hardySeq r k ≤ r - ‖x‖ :=
    (tendsto_hardySeq r).eventually (Iic_mem_nhds hgap)
  filter_upwards [hev, Filter.Eventually.of_forall (fun k => hardySeq_pos hr k),
    Filter.Eventually.of_forall (fun k => hardySeq_le_four hr k)] with k hk hkpos hkle
  exact hardyEta_one hkpos (by linarith) (by linarith)

set_option maxHeartbeats 2000000 in
/-- **第一个极限**：`∫_{B} ψ_{δ_k} η_{ρ_k} div Z → ∫_{B} div Z`（控制收敛）。 -/
theorem tendsto_integral_hardyPsiEta_mul_divZ [NeZero n] {r : ℝ} (hr : 0 < r) (hn : 3 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    (hM : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ≤ M)
    (hM₁ : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖fderiv ℝ u x‖ ≤ M₁)
    (hM0 : 0 ≤ M) (hM₁0 : 0 ≤ M₁) :
    Tendsto (fun k : ℕ => ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        hardyPsi (n := n) (hardySeq r k) x * hardyEta r (hardySeq r k) x * hardyBallDiv r u x)
      atTop (𝓝 (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, hardyBallDiv r u x)) := by
  have hdiv : IntegrableOn (hardyBallDiv r u) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
      volume :=
    hardyBallDiv_integrableOn (n := n) hr hn hu hM hM₁ hM0 hM₁0
  refine tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (F := fun k x => hardyPsi (n := n) (hardySeq r k) x * hardyEta r (hardySeq r k) x
      * hardyBallDiv r u x)
    (f := fun x => hardyBallDiv r u x)
    (bound := fun x => ‖hardyBallDiv r u x‖) ?_ hdiv.norm ?_ ?_
  · intro k
    exact (continuous_hardyPsiEta_mul_hardyBallDiv (r := r) hu (hardySeq_pos hr k) r
      (hardySeq r k)).aestronglyMeasurable
  · intro k
    filter_upwards with x
    rw [norm_mul, norm_mul]
    have h1 : ‖hardyPsi (n := n) (hardySeq r k) x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hardyPsi_nonneg _ _)]
      exact hardyPsi_le_one _ _
    have h2 : ‖hardyEta (n := n) r (hardySeq r k) x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hardyEta_nonneg _ _ _)]
      exact hardyEta_le_one _ _ _
    have h3 : (0 : ℝ) ≤ ‖hardyBallDiv r u x‖ := norm_nonneg _
    calc ‖hardyPsi (n := n) (hardySeq r k) x‖ * ‖hardyEta (n := n) r (hardySeq r k) x‖
          * ‖hardyBallDiv r u x‖
        ≤ 1 * 1 * ‖hardyBallDiv r u x‖ := by gcongr
      _ = ‖hardyBallDiv r u x‖ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (by
        rw [MeasureTheory.ae_iff]
        have hset : {a : EuclideanSpace ℝ (Fin n) | ¬ a ≠ 0} = {0} := by
          ext a
          simp
        rw [hset]
        exact measure_singleton (0 : EuclideanSpace ℝ (Fin n)))] with x hxball hx0
    have hxr : ‖x‖ < r := by rwa [Metric.mem_ball, dist_zero_right] at hxball
    have hψ : Tendsto (fun k : ℕ => hardyPsi (n := n) (hardySeq r k) x) atTop (𝓝 1) := by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [eventually_hardyPsi_eq_one (n := n) hr hx0] with k hk
      exact hk.symm
    have hη : Tendsto (fun k : ℕ => hardyEta (n := n) r (hardySeq r k) x) atTop (𝓝 1) := by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [eventually_hardyEta_eq_one (n := n) hr hxr] with k hk
      exact hk.symm
    have h := (hψ.mul hη).mul_const (hardyBallDiv r u x)
    simpa using h

/-! ## 四、∇ψ_δ·Z 的 O(δ^{n−2}) 估计 -/

/-- ∇ψ_δ = 0 于 ‖x‖ ≥ √2 δ。 -/
theorem hardyPsiGradZ_eq_zero_of_le {r δ : ℝ} (hδ : 0 < δ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : Real.sqrt 2 * δ ≤ ‖x‖) : hardyPsiGradZ r u δ x = 0 := by
  have harg : (1 : ℝ) ≤ ‖x‖ ^ 2 / δ ^ 2 - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity : (0 : ℝ) < δ ^ 2)]
    have hsq : (Real.sqrt 2 * δ) ^ 2 ≤ ‖x‖ ^ 2 := by
      have h1 : (0 : ℝ) ≤ Real.sqrt 2 * δ := by positivity
      nlinarith [norm_nonneg x, hx, h1]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    nlinarith
  unfold hardyPsiGradZ
  rw [deriv_hardyPhi_eq_zero_of_one_le harg]
  ring

/-- |∇ψ_δ·Z| ≤ 2B M²/δ² 于 ‖x‖ ≤ √2 δ（√2 δ < r）。 -/
theorem abs_hardyPsiGradZ_le {r M δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hδr : Real.sqrt 2 * δ < r) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ≤ M) (hM0 : 0 ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ Real.sqrt 2 * δ) :
    |hardyPsiGradZ r u δ x| ≤ 2 * hardyPhiBound * M ^ 2 / δ ^ 2 := by
  have hxr : ‖x‖ < r := lt_of_le_of_lt hx hδr
  have hMx : |u x| ≤ M := hM x (by rwa [Metric.mem_ball, dist_zero_right])
  have hδ2 : (0 : ℝ) < δ ^ 2 := by positivity
  have hr2 : (0 : ℝ) < r ^ 2 := by positivity
  have hxr2 : ‖x‖ ^ 2 / r ^ 2 ≤ 1 :=
    (div_le_one hr2).mpr (pow_le_pow_left₀ (norm_nonneg x) hxr.le 2)
  have hfac : |‖x‖ ^ 2 / r ^ 2 - 1| ≤ 1 := by
    rw [abs_le]
    constructor
    · have : (0 : ℝ) ≤ ‖x‖ ^ 2 / r ^ 2 := by positivity
      linarith
    · linarith
  have hM2 : u x ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hMx 2
  have h1 : |2 * deriv hardyPhi (‖x‖ ^ 2 / δ ^ 2 - 1) / δ ^ 2|
      ≤ 2 * hardyPhiBound / δ ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos hδ2]
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    rw [h2]
    gcongr
    exact abs_deriv_hardyPhi_le _
  have h2 : |u x ^ 2 * (‖x‖ ^ 2 / r ^ 2 - 1)| ≤ M ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ u x ^ 2)]
    calc u x ^ 2 * |‖x‖ ^ 2 / r ^ 2 - 1| ≤ M ^ 2 * 1 := by gcongr
      _ = M ^ 2 := by ring
  unfold hardyPsiGradZ
  rw [abs_mul]
  calc |2 * deriv hardyPhi (‖x‖ ^ 2 / δ ^ 2 - 1) / δ ^ 2| * |u x ^ 2 * (‖x‖ ^ 2 / r ^ 2 - 1)|
      ≤ (2 * hardyPhiBound / δ ^ 2) * M ^ 2 :=
        mul_le_mul h1 h2 (abs_nonneg _) (by have h := hardyPhiBound_nonneg; positivity)
    _ = 2 * hardyPhiBound * M ^ 2 / δ ^ 2 := by ring

set_option maxHeartbeats 2000000 in
/-- **O(δ^{n−2}) 估计**：‖∫_{B} η_ρ (∇ψ_δ·Z)‖ ≤ 2B M² (√2)ⁿ V₁ δ^{n−2}。 -/
theorem norm_integral_hardyEta_mul_psiGradZ_le [NeZero n] {r M δ ρ : ℝ} (hr : 0 < r)
    (hn2 : 2 ≤ n) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    (hδ : 0 < δ) (hδr : Real.sqrt 2 * δ < r) (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hM : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ≤ M) (hM0 : 0 ≤ M) :
    ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        hardyEta (n := n) r ρ x * hardyPsiGradZ r u δ x‖
      ≤ 2 * hardyPhiBound * M ^ 2 * (Real.sqrt 2) ^ n
          * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal * δ ^ (n - 2) := by
  set V1 := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal with hV1
  set a : ℝ := Real.sqrt 2 * δ with ha
  have hapos : 0 < a := by rw [ha]; positivity
  set g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => ‖hardyEta (n := n) r ρ x * hardyPsiGradZ r u δ x‖ with hg
  have hgfun : g = fun x => ‖hardyEta (n := n) r ρ x * hardyPsiGradZ r u δ x‖ := hg
  have hcont : Continuous g := by
    rw [hgfun]
    exact (continuous_hardyEta_mul_hardyPsiGradZ (r := r) hu δ r ρ).norm
  have hcs : HasCompactSupport g := by
    rw [hgfun]
    exact (hasCompactSupport_hardyEta_mul_hardyPsiGradZ (n := n) (r := r) (s := r) (δ := δ)
      (u := u) hρ hρr).norm
  -- 支撑在 B(0,a) 内
  have hzr : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r → g x = 0 := by
    intro x hx
    rw [Metric.mem_ball, not_lt, dist_zero_right] at hx
    have h2 : hardyPsiGradZ r u δ x = 0 := by
      refine hardyPsiGradZ_eq_zero_of_le hδ ?_
      rw [← ha]
      exact le_trans (le_of_lt hδr) hx
    simp [hg, h2]
  have hza : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) a → g x = 0 := by
    intro x hx
    rw [Metric.mem_ball, not_lt, dist_zero_right] at hx
    have h2 : hardyPsiGradZ r u δ x = 0 := by
      refine hardyPsiGradZ_eq_zero_of_le hδ ?_
      rwa [← ha]
    simp [hg, h2]
  have h1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, g x
      = ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) a, g x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s :=
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) hzr,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s :=
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) a) hza]
  -- 逐点界
  have h2 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) a, g x
      ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) a,
          (2 * hardyPhiBound * M ^ 2 / δ ^ 2) := by
    refine integral_mono (hcont.integrable_of_hasCompactSupport hcs).integrableOn
      (integrableOn_const measure_ball_lt_top.ne) (fun x => ?_)
    by_cases hx : ‖x‖ ≤ Real.sqrt 2 * δ
    · simp only [hgfun]
      change ‖hardyEta (n := n) r ρ x * hardyPsiGradZ r u δ x‖
        ≤ 2 * hardyPhiBound * M ^ 2 / δ ^ 2
      rw [Real.norm_eq_abs, abs_mul]
      have hη : |hardyEta (n := n) r ρ x| ≤ 1 := by
        rw [abs_of_nonneg (hardyEta_nonneg _ _ _)]
        exact hardyEta_le_one _ _ _
      calc |hardyEta (n := n) r ρ x| * |hardyPsiGradZ r u δ x|
          ≤ 1 * (2 * hardyPhiBound * M ^ 2 / δ ^ 2) :=
            mul_le_mul hη (abs_hardyPsiGradZ_le (n := n) hr hδ hδr hM hM0 hx)
              (abs_nonneg _) (by have h := hardyPhiBound_nonneg; positivity)
        _ = 2 * hardyPhiBound * M ^ 2 / δ ^ 2 := by ring
    · rw [not_le] at hx
      simp only [hgfun]
      have h2 : hardyPsiGradZ r u δ x = 0 := hardyPsiGradZ_eq_zero_of_le hδ hx.le
      simp only [h2, mul_zero, norm_zero]
      have h := hardyPhiBound_nonneg
      positivity
  -- 常数积分
  have h3 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) a,
        (2 * hardyPhiBound * M ^ 2 / δ ^ 2)
      = 2 * hardyPhiBound * M ^ 2 / δ ^ 2 * (a ^ n * V1) := by
    have hvol : (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) a)).real Set.univ
        = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) a)).toReal := by
      rw [Measure.real_def, Measure.restrict_apply_univ]
    rw [integral_const, smul_eq_mul, hvol,
      volume_ball_toReal (n := n) a hapos, hV1]
    ring
  -- 代数
  have h4 : 2 * hardyPhiBound * M ^ 2 / δ ^ 2 * (a ^ n * V1)
      = 2 * hardyPhiBound * M ^ 2 * (Real.sqrt 2) ^ n
          * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal * δ ^ (n - 2) := by
    have hsplit : δ ^ n = δ ^ (n - 2) * δ ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hn2]
    rw [ha, mul_pow, hsplit, hV1]
    have hδ2 : (δ : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp
    try ring
  calc ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        hardyEta (n := n) r ρ x * hardyPsiGradZ r u δ x‖
      ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, g x :=
        norm_integral_le_integral_norm _
    _ = ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) a, g x := h1
    _ ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) a,
          (2 * hardyPhiBound * M ^ 2 / δ ^ 2) := h2
    _ = 2 * hardyPhiBound * M ^ 2 / δ ^ 2 * (a ^ n * V1) := h3
    _ = 2 * hardyPhiBound * M ^ 2 * (Real.sqrt 2) ^ n
          * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal * δ ^ (n - 2) := h4

/-- **第二个极限**：∫_{B} η_{ρ_k} (∇ψ_{δ_k}·Z) → 0。 -/
theorem tendsto_integral_hardyEta_mul_psiGradZ [NeZero n] {r M : ℝ} (hr : 0 < r) (hn : 3 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    (hM : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ≤ M) (hM0 : 0 ≤ M) :
    Tendsto (fun k : ℕ => ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        hardyEta (n := n) r (hardySeq r k) x * hardyPsiGradZ r u (hardySeq r k) x)
      atTop (𝓝 0) := by
  set C : ℝ := 2 * hardyPhiBound * M ^ 2 * (Real.sqrt 2) ^ n
    * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal with hC
  have hδr : ∀ k : ℕ, Real.sqrt 2 * hardySeq r k < r := by
    intro k
    have h1 : Real.sqrt 2 * hardySeq r k ≤ Real.sqrt 2 * (r / 4) :=
      mul_le_mul_of_nonneg_left (hardySeq_le_four hr k) (Real.sqrt_nonneg 2)
    have h3 : Real.sqrt 2 < 4 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have h2 : Real.sqrt 2 * (r / 4) < r := by nlinarith [hr]
    linarith
  have hb : ∀ k : ℕ, ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      hardyEta (n := n) r (hardySeq r k) x * hardyPsiGradZ r u (hardySeq r k) x‖
      ≤ C * hardySeq r k ^ (n - 2) := by
    intro k
    have h1 := norm_integral_hardyEta_mul_psiGradZ_le (n := n) (r := r) (M := M)
      (δ := hardySeq r k) (ρ := hardySeq r k) hr (by omega) hu (hardySeq_pos hr k) (hδr k)
      (hardySeq_pos hr k) (by linarith [hardySeq_le_four hr k]) hM hM0
    calc _ ≤ 2 * hardyPhiBound * M ^ 2 * (Real.sqrt 2) ^ n
          * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
          * hardySeq r k ^ (n - 2) := h1
      _ = C * hardySeq r k ^ (n - 2) := by rw [hC]
  have hlim : Tendsto (fun k : ℕ => C * hardySeq r k ^ (n - 2)) atTop (𝓝 0) := by
    simpa using (tendsto_hardySeq_pow hn r).const_mul C
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun k => norm_nonneg _) hb hlim)

/-! ## 五、∇η_ρ·Z 的界与第三个极限 -/

/-- `|∇η_ρ·Z| ≤ 2B M²/r²`（`ρ ≤ r`）：由 `‖x‖²/r² − 1 = −σ·t/r²`（`t = (r²−‖x‖²)/σ`）得
`∇η_ρ·Z = 2φ'(t)·t·u²/r²`；`0 ≤ t ≤ 1` 时 `|φ'| ≤ B` 且 `t ≤ 1`，否则 `φ'(t) = 0`。 -/
theorem abs_hardyEtaGradZ_le {r M ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ ≤ r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ≤ M) (hM0 : 0 ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    |hardyEtaGradZ r r ρ u x| ≤ 2 * hardyPhiBound * M ^ 2 / r ^ 2 := by
  have hσ : 0 < r ^ 2 - (r - ρ) ^ 2 := hardyEta_sq_denom_pos hρ hρr
  have hr2 : (0 : ℝ) < r ^ 2 := by positivity
  have hB : 0 ≤ hardyPhiBound := hardyPhiBound_nonneg
  set t := (r ^ 2 - ‖x‖ ^ 2) / (r ^ 2 - (r - ρ) ^ 2) with ht
  have hfac : ‖x‖ ^ 2 / r ^ 2 - 1 = -((r ^ 2 - (r - ρ) ^ 2) * t / r ^ 2) := by
    rw [ht]
    field_simp
    try ring
  have h1 : hardyEtaGradZ r r ρ u x = 2 * deriv hardyPhi t * u x ^ 2 * t / r ^ 2 := by
    unfold hardyEtaGradZ
    rw [← ht, hfac]
    field_simp
    try ring
  rcases lt_or_ge ‖x‖ r with hxr | hxr
  · have hMx : |u x| ≤ M := hM x (by rw [Metric.mem_ball, dist_zero_right]; exact hxr)
    have hsq : u x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hMx 2
    have hφ : |deriv hardyPhi t| ≤ hardyPhiBound := abs_deriv_hardyPhi_le _
    rcases le_or_gt t 1 with ht1 | ht1
    · rcases le_or_gt 0 t with ht0 | ht0
      · rw [h1, abs_div, abs_of_pos hr2, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg ht0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ u x ^ 2)]
        have h2 : |(2 : ℝ)| = 2 := by norm_num
        rw [h2]
        have h3 : 2 * |deriv hardyPhi t| * u x ^ 2 * t / r ^ 2
            ≤ 2 * hardyPhiBound * M ^ 2 * 1 / r ^ 2 := by
          gcongr
        simpa using h3
      · rw [h1]
        have hzero : deriv hardyPhi t = 0 := deriv_hardyPhi_eq_zero_of_nonpos ht0.le
        rw [hzero]
        have hnn : (0 : ℝ) ≤ 2 * hardyPhiBound * M ^ 2 / r ^ 2 := by positivity
        simpa using hnn
    · rw [h1]
      have hzero : deriv hardyPhi t = 0 := deriv_hardyPhi_eq_zero_of_one_le ht1.le
      rw [hzero]
      have hnn : (0 : ℝ) ≤ 2 * hardyPhiBound * M ^ 2 / r ^ 2 := by positivity
      simpa using hnn
  · have harg : t ≤ 0 := by
      rw [ht]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) hσ.le
    rw [h1]
    have hzero : deriv hardyPhi t = 0 := deriv_hardyPhi_eq_zero_of_nonpos harg
    rw [hzero]
    have hnn : (0 : ℝ) ≤ 2 * hardyPhiBound * M ^ 2 / r ^ 2 := by positivity
    simpa using hnn

/-- |ψ_δ · (∇η_ρ·Z)| ≤ 4B M²/r²。 -/
theorem abs_hardyPsi_mul_hardyEtaGradZ_le {r M δ ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ ≤ r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ≤ M) (hM0 : 0 ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    |hardyPsi (n := n) δ x * hardyEtaGradZ r r ρ u x| ≤ 4 * hardyPhiBound * M ^ 2 / r ^ 2 := by
  have h1 : |hardyPsi (n := n) δ x| ≤ 1 := by
    rw [abs_of_nonneg (hardyPsi_nonneg _ _)]
    exact hardyPsi_le_one _ _
  have h2 : |hardyEtaGradZ r r ρ u x| ≤ 2 * hardyPhiBound * M ^ 2 / r ^ 2 :=
    abs_hardyEtaGradZ_le hr hρ hρr hM hM0 x
  rw [abs_mul]
  calc |hardyPsi (n := n) δ x| * |hardyEtaGradZ r r ρ u x|
      ≤ 1 * (2 * hardyPhiBound * M ^ 2 / r ^ 2) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by have h := hardyPhiBound_nonneg; positivity)
    _ ≤ 4 * hardyPhiBound * M ^ 2 / r ^ 2 := by
        have h := hardyPhiBound_nonneg
        have hM2 : (0 : ℝ) ≤ M ^ 2 := by positivity
        have hr2 : (0 : ℝ) < r ^ 2 := by positivity
        have h1 : (0 : ℝ) ≤ 2 * hardyPhiBound * M ^ 2 / r ^ 2 := by positivity
        have hsplit : 4 * hardyPhiBound * M ^ 2 / r ^ 2
            = 2 * (2 * hardyPhiBound * M ^ 2 / r ^ 2) := by ring
        linarith [hsplit, h1]

set_option maxHeartbeats 2000000 in
/-- **第三个极限**：∫_{B} ψ_{δ_k} (∇η_{ρ_k}·Z) → 0（控制收敛）。 -/
theorem tendsto_integral_hardyPsi_mul_etaGradZ [NeZero n] {r M : ℝ} (hr : 0 < r) (hn : 3 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    (hM : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ≤ M) (hM0 : 0 ≤ M) :
    Tendsto (fun k : ℕ => ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        hardyPsi (n := n) (hardySeq r k) x * hardyEtaGradZ r r (hardySeq r k) u x)
      atTop (𝓝 0) := by
  have hmain : Tendsto (fun k : ℕ => ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        hardyPsi (n := n) (hardySeq r k) x * hardyEtaGradZ r r (hardySeq r k) u x)
      atTop (𝓝 (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))
      (F := fun k x => hardyPsi (n := n) (hardySeq r k) x * hardyEtaGradZ r r (hardySeq r k) u x)
      (f := fun _ => (0 : ℝ))
      (bound := fun _ => 4 * hardyPhiBound * M ^ 2 / r ^ 2) ?_ ?_ ?_ ?_
    · intro k
      exact ((continuous_hardyPsi_mul_hardyEtaGradZ (r := r) hu (hardySeq r k) r
        (hardySeq r k))).aestronglyMeasurable
    · exact integrableOn_const measure_ball_lt_top.ne
    · intro k
      filter_upwards with x
      rw [Real.norm_eq_abs]
      exact abs_hardyPsi_mul_hardyEtaGradZ_le hr (hardySeq_pos hr k)
        (by linarith [hardySeq_le_four hr k]) hM hM0 x
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hxball
      have hxr : ‖x‖ < r := by rwa [Metric.mem_ball, dist_zero_right] at hxball
      have hev : ∀ᶠ k : ℕ in atTop, hardyEtaGradZ r r (hardySeq r k) u x = 0 := by
        have hgap : 0 < r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
        have hσle : ∀ k : ℕ, r ^ 2 - (r - hardySeq r k) ^ 2 ≤ 2 * r * hardySeq r k := by
          intro k
          nlinarith [hardySeq_pos hr k]
        have hev2 : ∀ᶠ k : ℕ in atTop, 2 * r * hardySeq r k ≤ r ^ 2 - ‖x‖ ^ 2 := by
          have htend : Tendsto (fun k : ℕ => 2 * r * hardySeq r k) atTop (𝓝 0) := by
            simpa using (tendsto_hardySeq r).const_mul (2 * r)
          have hmem : Set.Iic (r ^ 2 - ‖x‖ ^ 2) ∈ 𝓝 (0 : ℝ) := Iic_mem_nhds hgap
          exact htend.eventually hmem
        filter_upwards [hev2, Filter.Eventually.of_forall (fun k => hardySeq_pos hr k)]
          with k hk hkpos
        have hσpos : (0 : ℝ) < r ^ 2 - (r - hardySeq r k) ^ 2 :=
          hardyEta_sq_denom_pos hkpos (by linarith [hardySeq_le_four hr k])
        have harg : (1 : ℝ) ≤ (r ^ 2 - ‖x‖ ^ 2) / (r ^ 2 - (r - hardySeq r k) ^ 2) := by
          rw [le_div_iff₀ hσpos]
          linarith [hσle k]
        unfold hardyEtaGradZ
        rw [deriv_hardyPhi_eq_zero_of_one_le harg]
        ring
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hev] with k hk
      rw [hk, mul_zero]
  simpa using hmain

/-! ## 六、第 3 步：∫_{B(0,r)} div Z = 0 -/

set_option maxHeartbeats 2000000 in
/-- **第 3 步**：∫_{B(0,r)} div Z = 0（
 ≥ 3、u 为 C¹）。 -/
theorem hardyBallDiv_integral_eq_zero [NeZero n] {r : ℝ} (hr : 0 < r) (hn : 3 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, hardyBallDiv r u x = 0 := by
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
  have hkey : ∀ k : ℕ,
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
          hardyPsi (n := n) (hardySeq r k) x * hardyEta r (hardySeq r k) x * hardyBallDiv r u x)
        + (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
            hardyEta r (hardySeq r k) x * hardyPsiGradZ r u (hardySeq r k) x)
        + (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
            hardyPsi (n := n) (hardySeq r k) x * hardyEtaGradZ r r (hardySeq r k) u x) = 0 :=
    fun k => hardyBall_psiEta_integral_eq_zero hr (hardySeq_pos hr k)
      (by linarith [hardySeq_le_four hr k]) (hardySeq_pos hr k) hu
  have hA := tendsto_integral_hardyPsiEta_mul_divZ (n := n) hr hn hu hM hM₁ hM0 hM₁0
  have hB := tendsto_integral_hardyEta_mul_psiGradZ (n := n) (M := M) hr hn hu hM hM0
  have hC := tendsto_integral_hardyPsi_mul_etaGradZ (n := n) (M := M) hr hn hu hM hM0
  have hsum : Tendsto (fun k : ℕ =>
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
          hardyPsi (n := n) (hardySeq r k) x * hardyEta r (hardySeq r k) x * hardyBallDiv r u x)
        + (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
            hardyEta r (hardySeq r k) x * hardyPsiGradZ r u (hardySeq r k) x)
        + (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
            hardyPsi (n := n) (hardySeq r k) x * hardyEtaGradZ r r (hardySeq r k) u x))
      atTop (𝓝 ((∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, hardyBallDiv r u x) + 0 + 0)) :=
    (hA.add hB).add hC
  have hzero : Tendsto (fun k : ℕ =>
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
          hardyPsi (n := n) (hardySeq r k) x * hardyEta r (hardySeq r k) x * hardyBallDiv r u x)
        + (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
            hardyEta r (hardySeq r k) x * hardyPsiGradZ r u (hardySeq r k) x)
        + (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
            hardyPsi (n := n) (hardySeq r k) x * hardyEtaGradZ r r (hardySeq r k) u x))
      atTop (𝓝 0) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.Eventually.of_forall hkey] with k hk
    exact hk.symm
  have hfin := tendsto_nhds_unique hsum hzero
  linarith

end
end LeanProject.PDE
