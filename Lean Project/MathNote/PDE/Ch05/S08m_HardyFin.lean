import MathNote.PDE.Ch05.S08l_HardyDone
import MathNote.PDE.Approximation.Approximation
import MathNote.PDE.WeakDeriv.WkpNormLoc
import MathNote.PDE.Ch05.S02j_RadialNecessity

/-!
# 第 5 章 §8 Hardy 不等式：第 3、5 步

对应 LaTeX：`contents/Chapter-05/section-08.tex` 第 123–250 行（`theorem:ch05-Hardy`）。

本文件补上 `S08l_HardyDone.lean` 末尾列出的两个缺口：

## 第 3 步：球上的散度恒等式

令 `Z(x) = β(x) u(x)² x`，`β(x) = 1/r² − 1/‖x‖²`。取两个光滑径向截断

* `ψ_δ(x) = φ(‖x‖²/δ² − 1)`（挖去球心：`ψ_δ = 0` 于 `‖x‖ ≤ δ`、`= 1` 于 `‖x‖ ≥ √2 δ`）；
* `η_ρ(x) = φ((s² − ‖x‖²)/(s² − (s−ρ)²))`（边界截断：`η_ρ = 1` 于 `‖x‖ ≤ s−ρ`、`= 0` 于 `‖x‖ ≥ s`），

对 `C¹` 紧支撑场 `ψ_δ η_ρ Z` 用全空间散度定理，再令 `δ → 0`、`ρ → 0`，得

`∫_{B(0,s)} div Z ≤ 0`（`s ≤ r` 时 `β ≤ 0`，边界项有固定符号）。

## 第 5 步：`H¹` 逼近 + Fatou

用 `Approximation.exists_contDiffOn_approx_memWkp` 取 `u_m ∈ C^∞(B(0,r))`，在 `B(0,s)`
（`s < r`）上对 `u_m` 用第 3、4 步，令 `s ↑ r`、`m → ∞`（Fatou），得
`theorem:ch05-Hardy`。
-/

open MeasureTheory Filter Metric
open scoped ENNReal Topology NNReal

set_option maxHeartbeats 4000000

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## 一、轮廓函数与两个径向截断 -/

/-- 光滑轮廓 `φ`：`φ(t) = 0`（`t ≤ 0`），`φ(t) = 1`（`t ≥ 1`），`0 ≤ φ ≤ 1`。 -/
def hardyPhi (t : ℝ) : ℝ := Real.smoothTransition t

theorem hardyPhi_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) hardyPhi :=
  Real.smoothTransition.contDiff

theorem hardyPhi_zero {t : ℝ} (ht : t ≤ 0) : hardyPhi t = 0 :=
  Real.smoothTransition.zero_of_nonpos ht

theorem hardyPhi_one {t : ℝ} (ht : 1 ≤ t) : hardyPhi t = 1 :=
  Real.smoothTransition.one_of_one_le ht

theorem hardyPhi_nonneg (t : ℝ) : 0 ≤ hardyPhi t := Real.smoothTransition.nonneg t

theorem hardyPhi_le_one (t : ℝ) : hardyPhi t ≤ 1 := Real.smoothTransition.le_one t

theorem monotone_hardyPhi : Monotone hardyPhi := Real.smoothTransition.monotone

theorem deriv_hardyPhi_nonneg (t : ℝ) : 0 ≤ deriv hardyPhi t :=
  monotone_hardyPhi.deriv_nonneg

/-- `φ'` 有紧支撑（在 `[0,1]` 外 `φ` 为常数）。 -/
theorem hasCompactSupport_deriv_hardyPhi : HasCompactSupport (deriv hardyPhi) := by
  rw [HasCompactSupport]
  have hsupp : Function.support (deriv hardyPhi) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    rw [Function.mem_support] at ht
    rw [Set.mem_Icc]
    by_contra hcon
    rw [not_and_or] at hcon
    rcases hcon with hneg | hpos
    · push_neg at hneg
      have hev : hardyPhi =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hneg] with y hy
        exact hardyPhi_zero hy.le
      rw [hev.deriv_eq] at ht
      simp at ht
    · push_neg at hpos
      have hev : hardyPhi =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hpos] with y hy
        exact hardyPhi_one hy.le
      rw [hev.deriv_eq] at ht
      simp at ht
  exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal hsupp isClosed_Icc)

theorem continuous_deriv_hardyPhi : Continuous (deriv hardyPhi) :=
  hardyPhi_contDiff.continuous_deriv (by simp)

/-- `φ'` 的界（只用 `φ'` 连续且紧支撑）。 -/
theorem exists_deriv_hardyPhi_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |deriv hardyPhi t| ≤ C := by
  obtain ⟨M, hM⟩ := hasCompactSupport_deriv_hardyPhi.isCompact.exists_bound_of_continuousOn
    continuous_deriv_hardyPhi.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ tsupport (deriv hardyPhi)
  · have h := hM t ht
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]
    exact le_max_right _ _

/-- `φ'` 的界（常数）。 -/
noncomputable def hardyPhiBound : ℝ := Classical.choose exists_deriv_hardyPhi_bound

theorem hardyPhiBound_nonneg : 0 ≤ hardyPhiBound :=
  (Classical.choose_spec exists_deriv_hardyPhi_bound).1

theorem abs_deriv_hardyPhi_le (t : ℝ) : |deriv hardyPhi t| ≤ hardyPhiBound :=
  (Classical.choose_spec exists_deriv_hardyPhi_bound).2 t

/-- 挖球心的截断 `ψ_δ(x) = φ(‖x‖²/δ² − 1)`。 -/
def hardyPsi (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  hardyPhi (‖x‖ ^ 2 / δ ^ 2 - 1)

theorem hardyPsi_contDiff (δ : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (hardyPsi (n := n) δ) := by
  unfold hardyPsi
  refine hardyPhi_contDiff.comp ?_
  exact ((contDiff_norm_sq (𝕜 := ℝ) (n := (⊤ : ℕ∞))).div_const (δ ^ 2)).sub contDiff_const

theorem hardyPsi_nonneg (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ hardyPsi δ x :=
  hardyPhi_nonneg _

theorem hardyPsi_le_one (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : hardyPsi δ x ≤ 1 :=
  hardyPhi_le_one _

/-- `ψ_δ = 0` 于 `‖x‖ ≤ δ`。 -/
theorem hardyPsi_zero_of_le {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ δ) : hardyPsi δ x = 0 := by
  refine hardyPhi_zero ?_
  rw [sub_nonpos, div_le_iff₀ (by positivity : (0 : ℝ) < δ ^ 2)]
  nlinarith [norm_nonneg x, hx, hδ]

/-- `ψ_δ = 1` 于 `‖x‖ ≥ √2 δ`。 -/
theorem hardyPsi_one_of_le {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : Real.sqrt 2 * δ ≤ ‖x‖) : hardyPsi δ x = 1 := by
  refine hardyPhi_one ?_
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity : (0 : ℝ) < δ ^ 2)]
  have hsq : (Real.sqrt 2 * δ) ^ 2 ≤ ‖x‖ ^ 2 := by
    have h1 : (0 : ℝ) ≤ Real.sqrt 2 * δ := by positivity
    nlinarith [norm_nonneg x, hx, h1]
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  nlinarith

theorem hardyPsi_eventually_one {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (x : EuclideanSpace ℝ (Fin n))
    (hx : x ≠ 0) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), hardyPsi δ x = 1 := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Real.sqrt 2 * δ ≤ ‖x‖ := by
    have hcont : ContinuousAt (fun δ : ℝ => Real.sqrt 2 * δ) 0 := by fun_prop
    have h0 : Real.sqrt 2 * (0 : ℝ) < ‖x‖ := by simpa using hxpos
    have hmono : Tendsto (fun δ : ℝ => Real.sqrt 2 * δ) (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 2 * 0)) :=
      hcont.mono_left nhdsWithin_le_nhds
    exact (hmono.eventually (Iio_mem_nhds h0)).mono (fun δ h => h.le)
  filter_upwards [hsmall, self_mem_nhdsWithin] with δ hδ hδpos
  exact hardyPsi_one_of_le hδpos hδ

/-- 边界截断 `η_ρ(x) = φ((s² − ‖x‖²)/(s² − (s−ρ)²))`。 -/
def hardyEta (s ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  hardyPhi ((s ^ 2 - ‖x‖ ^ 2) / (s ^ 2 - (s - ρ) ^ 2))

theorem hardyEta_contDiff (s ρ : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (hardyEta (n := n) s ρ) := by
  unfold hardyEta
  refine hardyPhi_contDiff.comp ?_
  exact ((contDiff_const.sub (contDiff_norm_sq (𝕜 := ℝ) (n := (⊤ : ℕ∞)))).div_const _)

theorem hardyEta_nonneg (s ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ hardyEta s ρ x :=
  hardyPhi_nonneg _

theorem hardyEta_le_one (s ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : hardyEta s ρ x ≤ 1 :=
  hardyPhi_le_one _

theorem hardyEta_sq_denom_pos {s ρ : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ s) :
    (0 : ℝ) < s ^ 2 - (s - ρ) ^ 2 := by
  nlinarith

/-- `η_ρ = 1` 于 `‖x‖ ≤ s − ρ`。 -/
theorem hardyEta_one {s ρ : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ s) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ s - ρ) : hardyEta s ρ x = 1 := by
  refine hardyPhi_one ?_
  have hσ := hardyEta_sq_denom_pos hρ hρs
  rw [le_div_iff₀ hσ]
  nlinarith [norm_nonneg x, hx]

/-- `η_ρ = 0` 于 `‖x‖ ≥ s`。 -/
theorem hardyEta_zero {s ρ : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ s) {x : EuclideanSpace ℝ (Fin n)}
    (hx : s ≤ ‖x‖) : hardyEta s ρ x = 0 := by
  refine hardyPhi_zero ?_
  have hσ := hardyEta_sq_denom_pos hρ hρs
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x, hx]) hσ.le

/-- `η_ρ` 在 `s` 外恒为 `0`（用于紧支撑性）。 -/
theorem hardyEta_eq_zero_of_lt {s ρ : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ s) {x : EuclideanSpace ℝ (Fin n)}
    (hx : s < ‖x‖) : hardyEta s ρ x = 0 :=
  hardyEta_zero hρ hρs hx.le

/-- `η_ρ` 的紧支撑性。 -/
theorem hasCompactSupport_hardyEta {s ρ : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ s) :
    HasCompactSupport (hardyEta (n := n) s ρ) := by
  rw [HasCompactSupport]
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) s).of_isClosed_subset
    (isClosed_tsupport _) ?_
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hcon
  rw [not_le] at hcon
  exact hx (hardyEta_eq_zero_of_lt hρ hρs hcon)

/-! ## 二、两个截断的导数 -/

set_option maxHeartbeats 800000 in
/-- `ψ_δ` 的导数：`∇ψ_δ(x) = (2 φ'(‖x‖²/δ²−1)/δ²)·x`。 -/
theorem hasFDerivAt_hardyPsi {δ : ℝ} (hδ : δ ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (hardyPsi (n := n) δ)
      ((2 * deriv hardyPhi (‖x‖ ^ 2 / δ ^ 2 - 1) / δ ^ 2) • innerSL ℝ x) x := by
  have hg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2 / δ ^ 2 - 1)
      ((δ ^ 2)⁻¹ • (2 • innerSL ℝ x)) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => (δ ^ 2)⁻¹ * ‖y‖ ^ 2)
        ((δ ^ 2)⁻¹ • (2 • innerSL ℝ x)) x :=
      (hardyP_hasFDerivAt_norm_sq x).const_mul ((δ ^ 2)⁻¹)
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => (δ ^ 2)⁻¹ * ‖y‖ ^ 2 - 1)
        ((δ ^ 2)⁻¹ • (2 • innerSL ℝ x)) x := h1.sub_const 1
    simpa [div_eq_inv_mul] using h2
  have hφ : HasDerivAt hardyPhi (deriv hardyPhi (‖x‖ ^ 2 / δ ^ 2 - 1)) (‖x‖ ^ 2 / δ ^ 2 - 1) :=
    (hardyPhi_contDiff.differentiable (by simp) (‖x‖ ^ 2 / δ ^ 2 - 1)).hasDerivAt
  have h := hφ.comp_hasFDerivAt x hg
  have hfun : hardyPsi (n := n) δ
      = hardyPhi ∘ fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2 / δ ^ 2 - 1 := rfl
  rw [hfun]
  convert h using 1
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

theorem fderiv_hardyPsi_apply {δ : ℝ} (hδ : δ ≠ 0) (x v : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (hardyPsi (n := n) δ) x) v
      = 2 * deriv hardyPhi (‖x‖ ^ 2 / δ ^ 2 - 1) / δ ^ 2 * inner ℝ x v := by
  rw [(hasFDerivAt_hardyPsi hδ x).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]

/-- 形如 `c • innerSL x` 的线性泛函在坐标基上的展开与作用。 -/
theorem sum_fderiv_smul_innerSL {c : ℝ} {x v : EuclideanSpace ℝ (Fin n)} :
    ∑ i, ((c • innerSL ℝ x : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
        (EuclideanSpace.single i (1 : ℝ)) * v i = c * inner ℝ x v := by
  have h1 : ∑ i, ((c • innerSL ℝ x : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
        (EuclideanSpace.single i (1 : ℝ)) * v i
      = ∑ i, v i * ((c • innerSL ℝ x : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
        (EuclideanSpace.single i (1 : ℝ)) :=
    Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [h1, ← clm_apply_eq_sum_single]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]

theorem sum_fderiv_hardyPsi_mul {δ : ℝ} (hδ : δ ≠ 0) (x v : EuclideanSpace ℝ (Fin n)) :
    ∑ i, (fderiv ℝ (hardyPsi (n := n) δ) x) (EuclideanSpace.single i (1 : ℝ)) * v i
      = 2 * deriv hardyPhi (‖x‖ ^ 2 / δ ^ 2 - 1) / δ ^ 2 * inner ℝ x v := by
  rw [(hasFDerivAt_hardyPsi hδ x).fderiv]
  exact sum_fderiv_smul_innerSL

set_option maxHeartbeats 800000 in
/-- `η_ρ` 的导数：`∇η_ρ(x) = −(2 φ'((s²−‖x‖²)/σ)/σ)·x`，`σ = s²−(s−ρ)²`。 -/
theorem hasFDerivAt_hardyEta {s ρ : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ s)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (hardyEta (n := n) s ρ)
      ((-(2 * deriv hardyPhi ((s ^ 2 - ‖x‖ ^ 2) / (s ^ 2 - (s - ρ) ^ 2))
        / (s ^ 2 - (s - ρ) ^ 2))) • innerSL ℝ x) x := by
  set σ := s ^ 2 - (s - ρ) ^ 2 with hσdef
  have hσ : (0 : ℝ) < σ := by rw [hσdef]; exact hardyEta_sq_denom_pos hρ hρs
  have hg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => (s ^ 2 - ‖y‖ ^ 2) / σ)
      ((-(2 / σ)) • innerSL ℝ x) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => s ^ 2 - ‖y‖ ^ 2)
        ((-1 : ℝ) • (2 • innerSL ℝ x)) x := by
      have h := (hardyP_hasFDerivAt_norm_sq x).const_sub (s ^ 2)
      simpa using h
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => (s ^ 2 - ‖y‖ ^ 2) * σ⁻¹)
        (σ⁻¹ • ((-1 : ℝ) • (2 • innerSL ℝ x))) x := h1.mul_const σ⁻¹
    have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => (s ^ 2 - ‖y‖ ^ 2) / σ)
        (σ⁻¹ • ((-1 : ℝ) • (2 • innerSL ℝ x))) x := by
      simpa [div_eq_mul_inv] using h2
    convert h3 using 1
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    field_simp
    ring
  have hφ : HasDerivAt hardyPhi (deriv hardyPhi ((s ^ 2 - ‖x‖ ^ 2) / σ))
      ((s ^ 2 - ‖x‖ ^ 2) / σ) :=
    (hardyPhi_contDiff.differentiable (by simp) _).hasDerivAt
  have h := hφ.comp_hasFDerivAt x hg
  have hfun : hardyEta (n := n) s ρ
      = hardyPhi ∘ fun y : EuclideanSpace ℝ (Fin n) => (s ^ 2 - ‖y‖ ^ 2) / σ := by
    funext y
    rw [Function.comp_apply, hardyEta, ← hσdef]
  rw [hfun]
  convert h using 1
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  field_simp

theorem fderiv_hardyEta_apply {s ρ : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ s)
    (x v : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (hardyEta (n := n) s ρ) x) v
      = -(2 * deriv hardyPhi ((s ^ 2 - ‖x‖ ^ 2) / (s ^ 2 - (s - ρ) ^ 2))
        / (s ^ 2 - (s - ρ) ^ 2)) * inner ℝ x v := by
  rw [(hasFDerivAt_hardyEta hρ hρs x).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]

theorem sum_fderiv_hardyEta_mul {s ρ : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ s)
    (x v : EuclideanSpace ℝ (Fin n)) :
    ∑ i, (fderiv ℝ (hardyEta (n := n) s ρ) x) (EuclideanSpace.single i (1 : ℝ)) * v i
      = -(2 * deriv hardyPhi ((s ^ 2 - ‖x‖ ^ 2) / (s ^ 2 - (s - ρ) ^ 2))
        / (s ^ 2 - (s - ρ) ^ 2)) * inner ℝ x v := by
  rw [(hasFDerivAt_hardyEta hρ hρs x).fderiv]
  exact sum_fderiv_smul_innerSL

/-! ## 三、`x · Z(x)` 的化简 -/

/-- 向量场 `Z` 的向量形式。 -/
def hardyBallZvec (r : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => hardyBallZ r u i x)

theorem hardyBallZvec_apply (r : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hardyBallZvec r u x i = hardyBallZ r u i x := by
  simp only [hardyBallZvec, WithLp.ofLp_toLp]

/-- `x · Z(x) = u(x)² (‖x‖²/r² − 1)`（`x ≠ 0`）。 -/
theorem inner_hardyBallZvec {r : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    inner ℝ x (hardyBallZvec r u x) = u x ^ 2 * (‖x‖ ^ 2 / r ^ 2 - 1) := by
  rw [PiLp.inner_apply]
  have hsq : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
    have h := OrthonormalBasis.sum_sq_inner_right (EuclideanSpace.basisFun (Fin n) ℝ) x
    simpa [EuclideanSpace.inner_single_left] using h
  have hterm : ∀ i : Fin n, inner ℝ (x i) (hardyBallZvec r u x i)
      = hardyBallBeta r x * u x ^ 2 * x i * x i := by
    intro i
    rw [hardyBallZvec_apply]
    simp only [hardyBallZ]
    rw [real_inner_comm]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hsum : ∑ i, inner ℝ (x i) (hardyBallZvec r u x i)
      = hardyBallBeta r x * u x ^ 2 * ‖x‖ ^ 2 := by
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hterm i), ← hsq, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [hsum]
  have hx2 : ‖x‖ ^ 2 ≠ 0 := by
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    positivity
  unfold hardyBallBeta
  field_simp

/-! ## 四、`∇ψ_δ · Z`、`∇η_ρ · Z` 的显式表达式 -/

/-- `∇ψ_δ · Z` 的显式表达式。 -/
def hardyPsiGradZ (r : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2 * deriv hardyPhi (‖x‖ ^ 2 / δ ^ 2 - 1) / δ ^ 2 * (u x ^ 2 * (‖x‖ ^ 2 / r ^ 2 - 1))

/-- `∇η_ρ · Z` 的显式表达式。 -/
def hardyEtaGradZ (r s ρ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(2 * deriv hardyPhi ((s ^ 2 - ‖x‖ ^ 2) / (s ^ 2 - (s - ρ) ^ 2))
      / (s ^ 2 - (s - ρ) ^ 2)) * (u x ^ 2 * (‖x‖ ^ 2 / r ^ 2 - 1))

theorem sum_fderiv_hardyPsi_mul_hardyBallZ {r δ : ℝ} (hδ : δ ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∑ i, (fderiv ℝ (hardyPsi (n := n) δ) x) (EuclideanSpace.single i (1 : ℝ))
        * hardyBallZ r u i x = hardyPsiGradZ r u δ x := by
  have h := sum_fderiv_hardyPsi_mul (n := n) hδ (x := x) (v := hardyBallZvec r u x)
  rw [inner_hardyBallZvec hx] at h
  simp only [hardyBallZvec_apply, hardyPsiGradZ] at h
  exact h

theorem sum_fderiv_hardyEta_mul_hardyBallZ {r s ρ : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ s)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∑ i, (fderiv ℝ (hardyEta (n := n) s ρ) x) (EuclideanSpace.single i (1 : ℝ))
        * hardyBallZ r u i x = hardyEtaGradZ r s ρ u x := by
  have h := sum_fderiv_hardyEta_mul (n := n) hρ hρs (x := x) (v := hardyBallZvec r u x)
  rw [inner_hardyBallZvec hx] at h
  simp only [hardyBallZvec_apply, hardyEtaGradZ] at h
  exact h

/-! ## 五、`f_i = ψ_δ η_ρ Z_i` 的正则性与紧支撑 -/

/-- `hardyBallBeta` 在 `x ≠ 0` 处 `C^∞`。 -/
theorem contDiffAt_hardyBallBeta {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (hardyBallBeta (n := n) r) x := by
  have hx2 : ‖x‖ ^ 2 ≠ 0 := by
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    positivity
  unfold hardyBallBeta
  refine ContDiffAt.sub contDiffAt_const ?_
  refine ContDiffAt.inv ?_ hx2
  exact (contDiff_norm_sq (𝕜 := ℝ) (n := (⊤ : ℕ∞))).contDiffAt

/-- `Z_i` 在 `x ≠ 0` 处的显式乘积形式是 `C¹`。 -/
theorem contDiffAt_hardyBallZ_explicit {r : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (i : Fin n) :
    ContDiffAt ℝ 1
      (fun y : EuclideanSpace ℝ (Fin n) => hardyBallBeta r y * u y ^ 2 * y i) x := by
  have hβ : ContDiffAt ℝ 1 (hardyBallBeta (n := n) r) x :=
    (contDiffAt_hardyBallBeta hx).of_le (by simp)
  have hu2 : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) => u y ^ 2) x := by
    have h := (hu.contDiffAt (x := x)).mul (hu.contDiffAt (x := x))
    simpa [pow_two] using h
  have hxi : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) => y i) x := by
    have hcont : ContDiff ℝ 1 (⇑(innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))) :=
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff
    have hfun : (fun y : EuclideanSpace ℝ (Fin n) => y i)
        = ⇑(innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) := by
      funext y
      rw [innerSL_apply_apply, real_inner_comm]
      simp [EuclideanSpace.inner_single_right]
    rw [hfun]
    exact hcont.contDiffAt
  exact (hβ.mul hu2).mul hxi

/-- `Z_i` 在 `x ≠ 0` 处 `C¹`。 -/
theorem contDiffAt_hardyBallZ {r : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (i : Fin n) :
    ContDiffAt ℝ 1 (hardyBallZ r u i) x :=
  contDiffAt_hardyBallZ_explicit hu hx i

/-- `ψ_δ · β` 是 `C^∞`（`ψ_δ` 在球心附近为 `0`）。 -/
theorem contDiff_hardyPsi_mul_beta {r δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => hardyPsi (n := n) δ x * hardyBallBeta r x) := by
  have hβon : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (hardyBallBeta (n := n) r) ({0}ᶜ : Set _) := by
    intro x hx
    have hx0 : x ≠ 0 := by simpa using hx
    exact (contDiffAt_hardyBallBeta (n := n) hx0).contDiffWithinAt
  refine contDiff_mul_of_contDiffOn_of_tsupport_subset (n := n) isOpen_compl_singleton
    hβon (hardyPsi_contDiff δ) ?_
  have h1 : Function.support (hardyPsi (n := n) δ) ⊆ {x : EuclideanSpace ℝ (Fin n) | δ ≤ ‖x‖} := by
    intro x hx
    rw [Set.mem_setOf_eq]
    by_contra hcon
    rw [not_le] at hcon
    exact hx (hardyPsi_zero_of_le hδ hcon.le)
  have h2 : tsupport (hardyPsi (n := n) δ) ⊆ {x : EuclideanSpace ℝ (Fin n) | δ ≤ ‖x‖} :=
    closure_minimal h1 (isClosed_le continuous_const continuous_norm)
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  intro hx0
  subst hx0
  have h3 := h2 hx
  simp only [Set.mem_setOf_eq, norm_zero] at h3
  linarith

set_option maxHeartbeats 1000000 in
/-- `f_i = ψ_δ η_ρ Z_i` 是 `C¹`（`ψ_δ` 在球心附近为 `0`，故球心处也光滑）。 -/
theorem contDiff_hardyPsiEtaZ {r s ρ δ : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ s) (hδ : 0 < δ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin n) :
    ContDiff ℝ 1 (fun x => hardyPsi (n := n) δ x * hardyEta s ρ x * hardyBallZ r u i x) := by
  have hψβ : ContDiff ℝ 1 (fun x => hardyPsi (n := n) δ x * hardyBallBeta r x) :=
    (contDiff_hardyPsi_mul_beta (n := n) hδ).of_le (by simp)
  have hη : ContDiff ℝ 1 (hardyEta (n := n) s ρ) :=
    (hardyEta_contDiff s ρ).of_le (by simp)
  have hu2 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) => u x ^ 2) := by
    have h := hu.mul hu
    simpa [pow_two] using h
  have hxi : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) => y i) := by
    have hcont : ContDiff ℝ 1 (⇑(innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))) :=
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff
    have hfun : (fun y : EuclideanSpace ℝ (Fin n) => y i)
        = ⇑(innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) := by
      funext y
      rw [innerSL_apply_apply, real_inner_comm]
      simp [EuclideanSpace.inner_single_right]
    rw [hfun]
    exact hcont
  have h : ContDiff ℝ 1
      (fun x : EuclideanSpace ℝ (Fin n) =>
        (hardyPsi δ x * hardyBallBeta r x) * (hardyEta s ρ x * (u x ^ 2 * x i))) :=
    hψβ.mul (hη.mul (hu2.mul hxi))
  simpa [hardyBallZ, mul_assoc, mul_left_comm, mul_comm] using h

set_option maxHeartbeats 1000000 in
/-- `f_i = ψ_δ η_ρ Z_i` 有紧支撑。 -/
theorem hasCompactSupport_hardyPsiEtaZ {r s ρ δ : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ s) (i : Fin n) :
    HasCompactSupport
      (fun x => hardyPsi (n := n) δ x * hardyEta s ρ x * hardyBallZ r u i x) := by
  have hη := hasCompactSupport_hardyEta (n := n) (s := s) (ρ := ρ) hρ hρs
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) =>
        hardyPsi (n := n) δ x * hardyEta s ρ x * hardyBallZ r u i x)
      = hardyEta s ρ * fun x => hardyPsi (n := n) δ x * hardyBallZ r u i x := by
    funext x
    simp only [Pi.mul_apply]
    ring
  rw [hfun]
  exact hη.mul_right

/-! ## 六、散度恒等式的点形式 -/

theorem sum_hardyBallZ_mul_fderiv_hardyEta {r s ρ : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ s)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∑ i, hardyBallZ r u i x * (fderiv ℝ (hardyEta (n := n) s ρ) x)
        (EuclideanSpace.single i (1 : ℝ)) = hardyEtaGradZ r s ρ u x := by
  rw [← sum_fderiv_hardyEta_mul_hardyBallZ (r := r) hρ hρs hx]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem sum_hardyBallZ_mul_fderiv_hardyPsi {r δ : ℝ} (hδ : δ ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∑ i, hardyBallZ r u i x * (fderiv ℝ (hardyPsi (n := n) δ) x)
        (EuclideanSpace.single i (1 : ℝ)) = hardyPsiGradZ r u δ x := by
  rw [← sum_fderiv_hardyPsi_mul_hardyBallZ (r := r) hδ hx]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

set_option maxHeartbeats 2000000 in
/-- **散度恒等式的点形式**（`x ≠ 0`）：
`∑ᵢ ∂ᵢ(ψ_δ η_ρ Zᵢ) = ψ_δ η_ρ div Z + η_ρ (∇ψ_δ·Z) + ψ_δ (∇η_ρ·Z)`。 -/
theorem sum_fderiv_hardyPsiEtaZ_eq {r : ℝ} (_hr : 0 < r) {s ρ δ : ℝ} (hρ : 0 < ρ)
    (hρs : ρ ≤ s) (hδ : 0 < δ) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∑ i, (fderiv ℝ (fun y => hardyPsi (n := n) δ y * hardyEta s ρ y * hardyBallZ r u i y) x)
        (EuclideanSpace.single i (1 : ℝ))
      = hardyPsi δ x * hardyEta s ρ x * hardyBallDiv r u x
        + hardyEta s ρ x * hardyPsiGradZ r u δ x
        + hardyPsi δ x * hardyEtaGradZ r s ρ u x := by
  have hψη_cd : ContDiff ℝ 1 (fun y => hardyPsi (n := n) δ y * hardyEta s ρ y) :=
    ((hardyPsi_contDiff δ).mul (hardyEta_contDiff s ρ)).of_le (by simp)
  have hfderiv : fderiv ℝ (fun y => hardyPsi (n := n) δ y * hardyEta s ρ y) x
      = hardyPsi δ x • fderiv ℝ (hardyEta (n := n) s ρ) x
        + hardyEta s ρ x • fderiv ℝ (hardyPsi (n := n) δ) x := by
    have h1 : HasFDerivAt (fun y => hardyPsi (n := n) δ y * hardyEta s ρ y)
        ((hardyPsi δ x) • fderiv ℝ (hardyEta (n := n) s ρ) x
          + (hardyEta s ρ x) • fderiv ℝ (hardyPsi (n := n) δ) x) x := by
      have hψ : HasFDerivAt (hardyPsi (n := n) δ) (fderiv ℝ (hardyPsi (n := n) δ) x) x :=
        ((hardyPsi_contDiff δ).differentiable (by simp) x).hasFDerivAt
      have hη : HasFDerivAt (hardyEta (n := n) s ρ) (fderiv ℝ (hardyEta (n := n) s ρ) x) x :=
        ((hardyEta_contDiff s ρ).differentiable (by simp) x).hasFDerivAt
      exact hψ.mul hη
    rw [h1.fderiv]
  have hcomp : ∀ i : Fin n,
      (fderiv ℝ (fun y => hardyPsi (n := n) δ y * hardyEta s ρ y * hardyBallZ r u i y) x)
        (EuclideanSpace.single i (1 : ℝ))
      = (hardyPsi δ x * hardyEta s ρ x) * (fderiv ℝ (hardyBallZ r u i) x)
          (EuclideanSpace.single i (1 : ℝ))
        + hardyBallZ r u i x * (fderiv ℝ (fun y => hardyPsi (n := n) δ y * hardyEta s ρ y) x)
          (EuclideanSpace.single i (1 : ℝ)) := by
    intro i
    have h1 : HasFDerivAt (fun y => hardyPsi (n := n) δ y * hardyEta s ρ y)
        (fderiv ℝ (fun y => hardyPsi (n := n) δ y * hardyEta s ρ y) x) x :=
      (hψη_cd.differentiable (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt (hardyBallZ r u i) (fderiv ℝ (hardyBallZ r u i) x) x :=
      ((contDiffAt_hardyBallZ hu hx i).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun y => (hardyPsi (n := n) δ y * hardyEta s ρ y) * hardyBallZ r u i y)
        ((hardyPsi δ x * hardyEta s ρ x) • fderiv ℝ (hardyBallZ r u i) x
          + (hardyBallZ r u i x) • fderiv ℝ (fun y => hardyPsi (n := n) δ y * hardyEta s ρ y) x) x :=
      h1.mul h2
    have h4 := h3.fderiv
    have h5 : (fun y => hardyPsi (n := n) δ y * hardyEta s ρ y * hardyBallZ r u i y)
        = fun y => (hardyPsi (n := n) δ y * hardyEta s ρ y) * hardyBallZ r u i y := rfl
    rw [h5, h4]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hsum2 : ∑ i, hardyBallZ r u i x *
        (fderiv ℝ (fun y => hardyPsi (n := n) δ y * hardyEta s ρ y) x)
          (EuclideanSpace.single i (1 : ℝ))
      = hardyEta s ρ x * hardyPsiGradZ r u δ x + hardyPsi δ x * hardyEtaGradZ r s ρ u x := by
    calc ∑ i, hardyBallZ r u i x *
          (fderiv ℝ (fun y => hardyPsi (n := n) δ y * hardyEta s ρ y) x)
            (EuclideanSpace.single i (1 : ℝ))
        = ∑ i, (hardyPsi δ x * (hardyBallZ r u i x *
              (fderiv ℝ (hardyEta (n := n) s ρ) x) (EuclideanSpace.single i (1 : ℝ)))
            + hardyEta s ρ x * (hardyBallZ r u i x *
              (fderiv ℝ (hardyPsi (n := n) δ) x) (EuclideanSpace.single i (1 : ℝ)))) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hfderiv]
          simp only [add_apply, smul_apply, smul_eq_mul]
          ring
      _ = hardyPsi δ x * ∑ i, hardyBallZ r u i x *
              (fderiv ℝ (hardyEta (n := n) s ρ) x) (EuclideanSpace.single i (1 : ℝ))
            + hardyEta s ρ x * ∑ i, hardyBallZ r u i x *
              (fderiv ℝ (hardyPsi (n := n) δ) x) (EuclideanSpace.single i (1 : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = hardyEta s ρ x * hardyPsiGradZ r u δ x + hardyPsi δ x * hardyEtaGradZ r s ρ u x := by
          rw [sum_hardyBallZ_mul_fderiv_hardyEta (r := r) hρ hρs hx,
            sum_hardyBallZ_mul_fderiv_hardyPsi (r := r) hδ.ne' hx]
          ring
  calc ∑ i, (fderiv ℝ (fun y => hardyPsi (n := n) δ y * hardyEta s ρ y * hardyBallZ r u i y) x)
        (EuclideanSpace.single i (1 : ℝ))
      = ∑ i, ((hardyPsi δ x * hardyEta s ρ x) * (fderiv ℝ (hardyBallZ r u i) x)
            (EuclideanSpace.single i (1 : ℝ))
          + hardyBallZ r u i x * (fderiv ℝ (fun y => hardyPsi (n := n) δ y * hardyEta s ρ y) x)
            (EuclideanSpace.single i (1 : ℝ))) := Finset.sum_congr rfl (fun i _ => hcomp i)
    _ = (hardyPsi δ x * hardyEta s ρ x) *
          ∑ i, (fderiv ℝ (hardyBallZ r u i) x) (EuclideanSpace.single i (1 : ℝ))
        + ∑ i, hardyBallZ r u i x * (fderiv ℝ (fun y => hardyPsi (n := n) δ y * hardyEta s ρ y) x)
            (EuclideanSpace.single i (1 : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (hardyPsi δ x * hardyEta s ρ x) * hardyBallDiv r u x
        + ∑ i, hardyBallZ r u i x * (fderiv ℝ (fun y => hardyPsi (n := n) δ y * hardyEta s ρ y) x)
            (EuclideanSpace.single i (1 : ℝ)) := by
        rw [hardyBallZ_div _hr ((hu.contDiffAt (x := x)).differentiableAt (by simp)) hx]
    _ = hardyPsi δ x * hardyEta s ρ x * hardyBallDiv r u x
        + hardyEta s ρ x * hardyPsiGradZ r u δ x
        + hardyPsi δ x * hardyEtaGradZ r s ρ u x := by
        rw [hsum2]
        ring

/-! ## 七、`φ'` 在截断平台上的消失 -/

theorem deriv_hardyPhi_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : deriv hardyPhi t = 0 := by
  rcases lt_or_eq_of_le ht with h | h
  · have hev : hardyPhi =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact hardyPhi_zero hy.le
    rw [hev.deriv_eq]
    simp
  · subst h
    have hleft : ∀ᶠ t in 𝓝[<] (0 : ℝ), deriv hardyPhi t = 0 := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hev : hardyPhi =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hy] with z hz
        exact hardyPhi_zero hz.le
      rw [hev.deriv_eq]
      simp
    have hlim : Tendsto (deriv hardyPhi) (𝓝[<] (0 : ℝ)) (𝓝 (deriv hardyPhi 0)) :=
      continuous_deriv_hardyPhi.continuousAt.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (deriv hardyPhi) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hleft)
    exact tendsto_nhds_unique hlim h2

theorem deriv_hardyPhi_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : deriv hardyPhi t = 0 := by
  rcases lt_or_eq_of_le ht with h | h
  · have hev : hardyPhi =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact hardyPhi_one hy.le
    rw [hev.deriv_eq]
    simp
  · subst h
    have hright : ∀ᶠ t in 𝓝[>] (1 : ℝ), deriv hardyPhi t = 0 := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hev : hardyPhi =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
        filter_upwards [(isOpen_Ioi).mem_nhds hy] with z hz
        exact hardyPhi_one hz.le
      rw [hev.deriv_eq]
      simp
    have hlim : Tendsto (deriv hardyPhi) (𝓝[>] (1 : ℝ)) (𝓝 (deriv hardyPhi 1)) :=
      continuous_deriv_hardyPhi.continuousAt.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (deriv hardyPhi) (𝓝[>] (1 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hright)
    exact tendsto_nhds_unique hlim h2

/-- `∇η_ρ · Z ≥ 0`（`ρ ≤ r` 时 `β_r ≤ 0`，且 `φ' ≥ 0`）。 -/
theorem hardyEtaGradZ_nonneg {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ hardyEtaGradZ r r ρ u x := by
  unfold hardyEtaGradZ
  have hσ := hardyEta_sq_denom_pos hρ hρr
  by_cases hx : ‖x‖ ≤ r
  · have h1 : ‖x‖ ^ 2 / r ^ 2 - 1 ≤ 0 := by
      rw [sub_nonpos]
      exact (div_le_one (by nlinarith : (0 : ℝ) < r ^ 2)).mpr
        (pow_le_pow_left₀ (norm_nonneg x) hx 2)
    have h2 : u x ^ 2 * (‖x‖ ^ 2 / r ^ 2 - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
    have h3 : 0 ≤ deriv hardyPhi ((r ^ 2 - ‖x‖ ^ 2) / (r ^ 2 - (r - ρ) ^ 2)) :=
      deriv_hardyPhi_nonneg _
    have h4 : -(2 * deriv hardyPhi ((r ^ 2 - ‖x‖ ^ 2) / (r ^ 2 - (r - ρ) ^ 2))
        / (r ^ 2 - (r - ρ) ^ 2)) ≤ 0 := by
      have hnum : 0 ≤ 2 * deriv hardyPhi ((r ^ 2 - ‖x‖ ^ 2) / (r ^ 2 - (r - ρ) ^ 2)) := by
        nlinarith [h3]
      have hd := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) hσ.le
      calc -(2 * deriv hardyPhi ((r ^ 2 - ‖x‖ ^ 2) / (r ^ 2 - (r - ρ) ^ 2))
            / (r ^ 2 - (r - ρ) ^ 2))
          = (-(2 * deriv hardyPhi ((r ^ 2 - ‖x‖ ^ 2) / (r ^ 2 - (r - ρ) ^ 2))))
              / (r ^ 2 - (r - ρ) ^ 2) := by ring
        _ ≤ 0 := hd
    exact mul_nonneg_of_nonpos_of_nonpos h4 h2
  · have harg : (r ^ 2 - ‖x‖ ^ 2) / (r ^ 2 - (r - ρ) ^ 2) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg (by nlinarith) hσ.le
    rw [deriv_hardyPhi_eq_zero_of_nonpos harg]
    simp

/-! ## 八、三个被积函数的连续性与紧支撑 -/

theorem continuous_hardyPsiEta_mul_hardyBallDiv {r : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) {δ : ℝ} (hδ : 0 < δ) (s ρ : ℝ) :
    Continuous (fun x => hardyPsi (n := n) δ x * hardyEta s ρ x * hardyBallDiv r u x) := by
  have hfd : Continuous (fun x => (fderiv ℝ u x) x) :=
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_id
  have hψη : Continuous (fun x => hardyPsi (n := n) δ x * hardyEta s ρ x) :=
    ((hardyPsi_contDiff δ).mul (hardyEta_contDiff s ρ)).continuous
  have hψβ : Continuous (fun x => hardyPsi (n := n) δ x * hardyBallBeta r x) :=
    (contDiff_hardyPsi_mul_beta (n := n) (r := r) hδ).continuous
  have hfun : (fun x => hardyPsi (n := n) δ x * hardyEta s ρ x * hardyBallDiv r u x)
      = fun x => (n : ℝ) * (hardyPsi δ x * hardyEta s ρ x) * u x ^ 2 / r ^ 2
          - ((n : ℝ) - 2) * ((r ^ 2)⁻¹ * (hardyPsi δ x * hardyEta s ρ x)
              - hardyPsi δ x * hardyBallBeta r x * hardyEta s ρ x) * u x ^ 2
          + 2 * (hardyPsi δ x * hardyBallBeta r x) * hardyEta s ρ x * u x * (fderiv ℝ u x) x := by
    funext x
    simp only [hardyBallDiv, hardyBallBeta]
    field_simp
    ring
  rw [hfun]
  have := ((hψη.const_mul (n : ℝ)).mul (hu.continuous.pow 2)).div_const (r ^ 2)
  have h2 : Continuous (fun x => ((n : ℝ) - 2) * ((r ^ 2)⁻¹ * (hardyPsi δ x * hardyEta s ρ x)
      - hardyPsi δ x * hardyBallBeta r x * hardyEta s ρ x) * u x ^ 2) := by
    have hinner : Continuous (fun x => (r ^ 2)⁻¹ * (hardyPsi (n := n) δ x * hardyEta s ρ x)
        - hardyPsi δ x * hardyBallBeta r x * hardyEta s ρ x) :=
      (hψη.const_mul ((r ^ 2)⁻¹)).sub ((hψβ.mul (hardyEta_contDiff s ρ).continuous))
    exact (hinner.const_mul ((n : ℝ) - 2)).mul (hu.continuous.pow 2)
  have h3 : Continuous (fun x => 2 * (hardyPsi (n := n) δ x * hardyBallBeta r x) * hardyEta s ρ x
      * u x * (fderiv ℝ u x) x) := by
    have := (((hψβ.const_mul 2).mul (hardyEta_contDiff s ρ).continuous).mul hu.continuous)
    exact this.mul hfd
  exact (this.sub h2).add h3

theorem continuous_hardyEta_mul_hardyPsiGradZ {r : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) (δ s ρ : ℝ) :
    Continuous (fun x => hardyEta s ρ x * hardyPsiGradZ r u δ x) := by
  have h : Continuous (fun x => hardyPsiGradZ r u δ x) := by
    unfold hardyPsiGradZ
    have hφ : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        deriv hardyPhi (‖x‖ ^ 2 / δ ^ 2 - 1)) :=
      continuous_deriv_hardyPhi.comp
        (((continuous_norm.pow 2).div_const (δ ^ 2)).sub continuous_const)
    exact ((hφ.const_mul 2).div_const (δ ^ 2)).mul ((hu.continuous.pow 2).mul
      (((continuous_norm.pow 2).div_const (r ^ 2)).sub continuous_const))
  exact (hardyEta_contDiff s ρ).continuous.mul h

theorem continuous_hardyPsi_mul_hardyEtaGradZ {r : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) (δ s ρ : ℝ) :
    Continuous (fun x => hardyPsi (n := n) δ x * hardyEtaGradZ r s ρ u x) := by
  have h : Continuous (fun x => hardyEtaGradZ r s ρ u x) := by
    unfold hardyEtaGradZ
    have hφ : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        deriv hardyPhi ((s ^ 2 - ‖x‖ ^ 2) / (s ^ 2 - (s - ρ) ^ 2))) :=
      continuous_deriv_hardyPhi.comp
        (((continuous_const.sub (continuous_norm.pow 2)).div_const _))
    exact (((hφ.const_mul 2).div_const _).neg).mul ((hu.continuous.pow 2).mul
      (((continuous_norm.pow 2).div_const (r ^ 2)).sub continuous_const))
  exact (hardyPsi_contDiff δ).continuous.mul h

theorem hasCompactSupport_hardyPsiEta_mul_hardyBallDiv {n : ℕ} {r s ρ δ : ℝ} (hρ : 0 < ρ)
    (hρs : ρ ≤ s) {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasCompactSupport (fun x => hardyPsi (n := n) δ x * hardyEta s ρ x * hardyBallDiv r u x) := by
  have hη := hasCompactSupport_hardyEta (n := n) (s := s) (ρ := ρ) hρ hρs
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) =>
        hardyPsi (n := n) δ x * hardyEta s ρ x * hardyBallDiv r u x)
      = hardyEta s ρ * fun x => hardyPsi (n := n) δ x * hardyBallDiv r u x := by
    funext x
    simp only [Pi.mul_apply]
    ring
  rw [hfun]
  exact hη.mul_right

theorem hasCompactSupport_hardyEta_mul_hardyPsiGradZ {n : ℕ} {r s ρ δ : ℝ}
    (hρ : 0 < ρ) (hρs : ρ ≤ s) {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasCompactSupport (fun x => hardyEta (n := n) s ρ x * hardyPsiGradZ r u δ x) := by
  have hη := hasCompactSupport_hardyEta (n := n) (s := s) (ρ := ρ) hρ hρs
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) => hardyEta s ρ x * hardyPsiGradZ r u δ x)
      = hardyEta s ρ * hardyPsiGradZ r u δ := rfl
  rw [hfun]
  exact hη.mul_right

theorem hasCompactSupport_hardyPsi_mul_hardyEtaGradZ {n : ℕ} {r s ρ δ : ℝ}
    (hρ : 0 < ρ) (hρs : ρ ≤ s) {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasCompactSupport (fun x => hardyPsi (n := n) δ x * hardyEtaGradZ r s ρ u x) := by
  have hσ := hardyEta_sq_denom_pos hρ hρs
  have hsupp : Function.support (hardyEtaGradZ r s ρ u)
      ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) s := by
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hcon
    rw [not_le] at hcon
    apply hx
    unfold hardyEtaGradZ
    have harg : (s ^ 2 - ‖x‖ ^ 2) / (s ^ 2 - (s - ρ) ^ 2) ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) hσ.le
    rw [deriv_hardyPhi_eq_zero_of_nonpos harg]
    ring
  have hcs : HasCompactSupport (hardyEtaGradZ r s ρ u) := by
    rw [HasCompactSupport]
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) s).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal hsupp Metric.isClosed_closedBall)
  rw [HasCompactSupport]
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) s).of_isClosed_subset
    (isClosed_tsupport _) ?_
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Function.mem_support] at hx
  have hx' : x ∈ tsupport (hardyEtaGradZ r s ρ u) :=
    subset_closure (Function.mem_support.mpr (right_ne_zero_of_mul hx))
  exact (closure_minimal hsupp Metric.isClosed_closedBall) hx'

/-! ## 九、球上的散度不等式（第 3 步） -/

theorem volume_ball_toReal (a : ℝ) (ha : 0 < a) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) a)).toReal
      = a ^ n * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  rw [volume_ball_eq_mul_volume_unit (x := (0 : EuclideanSpace ℝ (Fin n))) ha,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-! ## 第 3 步的现状（本文件已完成的砖块）

以下内容已在本文件内证成（均为第 3 步的组成部件）：

* 两个径向截断 `ψ_δ`、`η_ρ` 的光滑性、支撑、平台值与导数公式
  （`hasFDerivAt_hardyPsi`、`hasFDerivAt_hardyEta`）；
* `x · Z(x) = u(x)²(‖x‖²/r² − 1)`（`inner_hardyBallZvec`）；
* **散度恒等式的点形式**（`sum_fderiv_hardyPsiEtaZ_eq`）：
  `∑ᵢ ∂ᵢ(ψ_δ η_ρ Zᵢ) = ψ_δ η_ρ div Z + η_ρ (∇ψ_δ·Z) + ψ_δ (∇η_ρ·Z)`；
* `∇η_ρ·Z ≥ 0`（`hardyEtaGradZ_nonneg`，`ρ ≤ r` 时 `β_r ≤ 0`、`φ' ≥ 0`），
  这是边界项符号的来源；
* 三个被积函数的连续性与紧支撑（`continuous_*`、`hasCompactSupport_*`），
  从而可积；
* 球的体积伸缩公式的 `toReal` 形式（`volume_ball_toReal`）。

**后续**：点形式沿 `δ → 0`、`ρ → 0` 取极限（控制收敛 + `O(δ^{n-2})` 估计）与第 5 步的
`H¹` 逼近 + Fatou 在 `S08n_HardyEnd.lean`、`S08o_HardyOK.lean`、`S08p_HardyGen.lean` 完成。 -/

end

end LeanProject.PDE
