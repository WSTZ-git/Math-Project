import Mathlib
import MathNote.PDE.WeakDeriv.WeakDeriv

/-!
# 弱导数的唯一性（M5）

对应 LaTeX：`Chapter-05/section-03.tex` 中 Step 6 隐含使用的
「弱导数 a.e. 唯一」。本文件从变分法基本引理的连续情形做起。

## 路线

1. `exists_testFunction_pos_ball`：球内存在非负、在球心取 1、球外为零的
   $C^\\infty$ 试验函数（用 `ContDiffBump`）。
2. 连续函数版本的基本引理：若对所有试验函数 `∫ f φ = 0`，则 `f = 0`。
3. 一般情形需要磨光，留作后续。
-/

open MeasureTheory
open Filter
open scoped Topology ENNReal Convolution

namespace LeanProject.PDE

variable {n : ℕ}

/-- **球内的 bump 试验函数**：非负、球心处为 1、半径 `ε` 外为零。 -/
theorem exists_testFunction_pos_ball (x₀ : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
        φ x₀ = 1 ∧ ∀ x, ε ≤ dist x x₀ → φ x = 0 := by
  let f : ContDiffBump x₀ := ContDiffBump.mk (ε / 2) ε (by positivity) (by linarith)
  refine ⟨fun x => f x, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using f.contDiff (n := ⊤)
  · exact f.hasCompactSupport
  · intro x; exact f.nonneg
  · have h0 : (0 : ℝ) ≤ ε / 2 := by linarith
    exact f.one_of_mem_closedBall (by simpa [f] using h0)
  · intro x hx
    exact f.zero_of_le_dist (by simpa [f] using hx)

private theorem false_of_pos {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    (h : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
      HasCompactSupport φ → 0 ≤ φ → ∫ x, f x * φ x = 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hpos : 0 < f x₀) : False := by
  have hev : ∀ᶠ x in 𝓝 x₀, 0 < f x :=
    hf.continuousAt.eventually (isOpen_Ioi.mem_nhds hpos)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hεf⟩ := hev
  obtain ⟨φ, hφs, hφc, hφnn, hφ1, hφ0⟩ := exists_testFunction_pos_ball x₀ hε
  have hint : ∫ x, f x * φ x = 0 := h φ hφs hφc hφnn
  have hnonneg : 0 ≤ fun x => f x * φ x := by
    intro x
    by_cases hx : φ x = 0
    · simp [hx]
    · have hlt : dist x x₀ < ε := by
        by_contra hge
        exact hx (hφ0 x (le_of_not_gt hge))
      exact mul_nonneg (le_of_lt (hεf hlt)) (hφnn x)
  have hcont : Continuous fun x => f x * φ x := hf.mul hφs.continuous
  have hintble : Integrable fun x => f x * φ x :=
    hcont.integrable_of_hasCompactSupport (hφc.mul_left (f := f))
  have hnz : (fun x => f x * φ x) x₀ ≠ 0 := by
    simp only [hφ1, mul_one]
    exact ne_of_gt hpos
  have hposint : 0 < ∫ x, f x * φ x :=
    integral_pos_of_integrable_nonneg_ne_zero hcont hintble hnonneg hnz
  rw [hint] at hposint
  exact lt_irrefl 0 hposint

/-- **连续函数版本的基本引理**：若对所有非负试验函数的积分为零，则函数恒为零。 -/
theorem eq_zero_of_forall_integral_mul_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    (h : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
      HasCompactSupport φ → 0 ≤ φ → ∫ x, f x * φ x = 0) :
    ∀ x, f x = 0 := by
  intro x₀
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hneg : 0 < (fun x => -f x) x₀ := by simpa using hlt
    have hh : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
        HasCompactSupport φ → 0 ≤ φ → ∫ x, (-f) x * φ x = 0 := by
      intro φ hs hc hnn
      have h0 := h φ hs hc hnn
      rw [show (fun x => (-f) x * φ x) = fun x => -(f x * φ x) by
        funext x; simp only [Pi.neg_apply]; ring]
      rw [integral_neg, h0]
      ring
    exact false_of_pos hf.neg hh hneg
  · exact false_of_pos hf h hgt


/-- **连续弱导数的唯一性**：若 `g₁`、`g₂` 都是 `u` 沿 `i` 方向的弱导数，
且 `g₁ - g₂` 连续，则 `g₁ = g₂`。 -/
theorem HasWeakDeriv.eq_of_continuous_sub {u g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h₁ : HasWeakDeriv u g₁ i) (h₂ : HasWeakDeriv u g₂ i)
    (hcont : Continuous fun x => g₁ x - g₂ x) : g₁ = g₂ := by
  funext x₀
  have hz : g₁ x₀ - g₂ x₀ = 0 := by
    refine eq_zero_of_forall_integral_mul_eq_zero hcont ?_ x₀
    intro φ hφ hc hnn
    have h1 := h₁.integral_eq_neg hφ hc
    have h2 := h₂.integral_eq_neg hφ hc
    have i1 : Integrable fun x => g₁ x * φ x := by
      simpa only [smul_eq_mul] using
        h₁.2.1.integrable_smul_right_of_hasCompactSupport hφ.continuous hc
    have i2 : Integrable fun x => g₂ x * φ x := by
      simpa only [smul_eq_mul] using
        h₂.2.1.integrable_smul_right_of_hasCompactSupport hφ.continuous hc
    have hpt : (fun x => (g₁ x - g₂ x) * φ x)
        = fun x => g₁ x * φ x - g₂ x * φ x := by
      funext x
      ring
    have heq : ∫ x, (g₁ x - g₂ x) * φ x
        = (∫ x, g₁ x * φ x) - (∫ x, g₂ x * φ x) := by
      rw [hpt, integral_sub i1 i2]
    have hg : ∫ x, g₁ x * φ x = ∫ x, g₂ x * φ x := by linarith
    calc ∫ x, (g₁ x - g₂ x) * φ x
        = (∫ x, g₁ x * φ x) - (∫ x, g₂ x * φ x) := heq
      _ = 0 := by rw [hg]; ring
  linarith



/-! ### 磨光核的平移 -/

/-- 把试验函数平移并左右翻转：`y ↦ φ (x - y)` 仍是 `C^∞`。 -/
theorem contDiff_comp_sub {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => φ (x - y)) :=
  hφ.comp (contDiff_const.sub contDiff_id)

/-- 把试验函数平移并左右翻转：`y ↦ φ (x - y)` 仍具紧支撑。

这是把磨光核 `η_ε(x - ·)` 当作试验函数使用的依据。 -/
theorem hasCompactSupport_comp_sub {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : HasCompactSupport φ) (x : EuclideanSpace ℝ (Fin n)) :
    HasCompactSupport (fun y => φ (x - y)) :=
  h.comp_homeomorph ((Homeomorph.neg _).trans (Homeomorph.addLeft x))


/-- **与磨光核的积分恒为零**：若 `g` 对一切试验函数的积分为零，
则 `g` 与任何 bump 核的平移卷积为零。 -/
theorem integral_normed_mul_shift_eq_zero {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ → ∫ x, g x * φ x = 0)
    (η : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ t, η.normed volume t * g (x - t) = 0 := by
  have hφs : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => η.normed volume (x - y)) :=
    (η.contDiff_normed (μ := volume) (n := ⊤)).comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport (fun y => η.normed volume (x - y)) :=
    (η.hasCompactSupport_normed (μ := volume)).comp_homeomorph
      ((Homeomorph.neg _).trans (Homeomorph.addLeft x))
  have h0 : ∫ y, g y * η.normed volume (x - y) = 0 := h _ hφs hφc
  have h1 : ∫ t, η.normed volume t * g (x - t)
      = ∫ u, η.normed volume (x - u) * g u := by
    rw [← integral_sub_left_eq_self (fun z => η.normed volume z * g (x - z)) volume x]
    simp
  have h2 : ∫ u, η.normed volume (x - u) * g u
      = ∫ y, g y * η.normed volume (x - y) := by
    apply integral_congr_ae
    filter_upwards with y
    ring
  rw [h1, h2, h0]


/-- **变分法基本引理（一般情形）**：若局部可积函数 `g` 对一切紧支撑光滑函数的
积分为零，则 `g = 0` 几乎处处。

证明用磨光：`g` 与任意 bump 核的卷积恒为零（前一条引理），
而 `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`
给出卷积在 `ε → 0` 时 a.e. 收敛到 `g`，故极限为零。

对应笔记 `\label{lemma:变分法基本原理}`（`w ∈ L^1_{\mathrm{loc}}(U)` 与一切试验函数
积分为零 ⟹ `w = 0` a.e.）。 -/
theorem ae_eq_zero_of_forall_integral_mul_eq_zero {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : LocallyIntegrable g volume)
    (h : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ → ∫ x, g x * φ x = 0) :
    g =ᵐ[volume] 0 := by
  classical
  let η : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := fun m =>
    ContDiffBump.mk (1 / (2 * ((m : ℝ) + 1))) (1 / ((m : ℝ) + 1)) (by positivity) (by
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      field_simp
      linarith)
  have hφ : Tendsto (fun m => (η m).rOut) atTop (𝓝 0) := by
    simpa [η] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h'φ : ∀ᶠ m in atTop, (η m).rOut ≤ 2 * (η m).rIn := by
    filter_upwards with m
    simp only [η]
    field_simp
    linarith
  have hconv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := volume) (φ := η) (l := atTop) (K := 2) hφ h'φ hg
  filter_upwards [hconv] with x hx
  have hzero : ∀ m, ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x = 0 := by
    intro m
    have h0 := integral_normed_mul_shift_eq_zero h (η m) x
    simpa [MeasureTheory.convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using h0
  have hconst : (fun m => ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
      = fun _ => 0 := by
    funext m
    exact hzero m
  rw [hconst] at hx
  have h0 : (0 : ℝ) = g x := tendsto_const_nhds_iff.mp hx
  exact h0.symm


/-- **弱导数在 a.e. 意义下唯一**：`u` 沿同一方向的任意两个弱导数几乎处处相等。
不需要连续性假设。

对应笔记 `\label{lemma:ch05-弱导数唯一性}`（单方向形式）。 -/
theorem HasWeakDeriv.ae_eq {u g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h₁ : HasWeakDeriv u g₁ i) (h₂ : HasWeakDeriv u g₂ i) : g₁ =ᵐ[volume] g₂ := by
  have hloc : LocallyIntegrable (fun x => g₁ x - g₂ x) volume := h₁.2.1.sub h₂.2.1
  have hzero : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      ∫ x, (g₁ x - g₂ x) * φ x = 0 := by
    intro φ hφ hc
    have e1 := h₁.integral_eq_neg hφ hc
    have e2 := h₂.integral_eq_neg hφ hc
    have i1 : Integrable fun x => g₁ x * φ x := by
      simpa only [smul_eq_mul] using
        h₁.2.1.integrable_smul_right_of_hasCompactSupport hφ.continuous hc
    have i2 : Integrable fun x => g₂ x * φ x := by
      simpa only [smul_eq_mul] using
        h₂.2.1.integrable_smul_right_of_hasCompactSupport hφ.continuous hc
    have hpt : (fun x => (g₁ x - g₂ x) * φ x)
        = fun x => g₁ x * φ x - g₂ x * φ x := by
      funext x; ring
    have heq : ∫ x, (g₁ x - g₂ x) * φ x
        = (∫ x, g₁ x * φ x) - (∫ x, g₂ x * φ x) := by
      rw [hpt, integral_sub i1 i2]
    have hg : ∫ x, g₁ x * φ x = ∫ x, g₂ x * φ x := by linarith
    rw [heq, hg]
    ring
  have hz := ae_eq_zero_of_forall_integral_mul_eq_zero hloc hzero
  filter_upwards [hz] with x hx
  have hx' : g₁ x - g₂ x = 0 := by simpa using hx
  linarith


end LeanProject.PDE
