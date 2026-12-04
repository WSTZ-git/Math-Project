import Mathlib
import MathNote.PDE.Approximation.CompositionSobolev

/-!
# 弱导数与 `W^{k,p}`：定义层（M1）

对应 LaTeX：`Chapter-05/section-03.tex`，`proposition:ch05-复合Wkp`。

本文件是形式化的**第 0 块砖**：给出弱导数与 `W^{1,p}` 的定义。
后续里程碑见文件末尾的 TODO 清单。

## 设计说明

弱导数采用"测试函数 + 分部积分"的标准定义（Evans 5.2.1 的定义）：

`u` 沿第 `i` 个方向的弱导数为 `g`，当且仅当对一切紧支撑光滑试验函数 `φ`，

`∫ u · ∂ᵢφ = -∫ g · φ`

定义用 `EuclideanSpace ℝ (Fin n)` 作为底空间，`∂ᵢφ = fderiv ℝ φ x (single i 1)`。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- 沿第 `i` 个坐标方向的弱导数。

`HasWeakDeriv u g i` 表示：`g` 是 `u` 沿 `eᵢ` 方向的弱导数。

**对应笔记 `\label{definition:ch05-弱偏导数}`**（`Chapter-05/section-02.tex:191`）中
`|α| = 1`（`α = eᵢ`）的情形：`u`、`g` 局部可积，且对一切检验函数
`φ ∈ C_c^∞(U)` 有 `∫_U u · ∂ᵢφ = (-1)¹ ∫_U g · φ`。一般多重指标 `α` 的对照见
`WeakDeriv/Ch05Def.lean`：`HasWeakDerivByParts`（笔记的积分形式）与
`extHasWeakDerivMultiOn.integral_byParts`（迭代弱导数满足笔记的积分恒等式），
以及 `hasWeakDeriv_iff_byParts_one`（`|α| = 1` 时两种表述等价）。

局部可积性是定义的一部分：否则 Lochner 积分为 0 的退化情形会让定义变成空条件。 -/
def HasWeakDeriv (u g : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n) : Prop :=
  LocallyIntegrable u volume ∧ LocallyIntegrable g volume ∧
    ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
        ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = -∫ x, g x * φ x

/-- 弱导数定义中"分部积分"那一条，单独取出来用。 -/
theorem HasWeakDeriv.integral_eq_neg
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hc : HasCompactSupport φ) :
    ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = -∫ x, g x * φ x :=
  h.2.2 φ hφ hc

/-- 一阶 Sobolev 空间 `W^{1,p}`：`u` 与它的一阶弱导数都在 `Lᵖ` 中。 -/
def MemW1p (p : ℝ≥0∞) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLp u p volume ∧
    ∀ i : Fin n, ∃ g, HasWeakDeriv u g i ∧ MemLp g p volume


/-! ### 辅助：方向导数保持连续性与紧支撑 -/

/-- 沿固定方向 `v` 的方向导数 `x ↦ (fderiv φ x) v` 保持连续性。 -/
theorem continuous_fderiv_apply {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (v : EuclideanSpace ℝ (Fin n)) :
    Continuous fun x => (fderiv ℝ φ x) v :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

/-- 紧支撑函数的任何方向导数仍具紧支撑。 -/
theorem hasCompactSupport_fderiv_apply {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : HasCompactSupport φ) (v : EuclideanSpace ℝ (Fin n)) :
    HasCompactSupport fun x => (fderiv ℝ φ x) v :=
  (h.fderiv ℝ).comp_left
    (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) (by simp)

/-! ### 线性性 -/

/-- 弱导数对第一个变量（被求导的函数）与第二个变量（弱导数本身）同时可加。

对应笔记 `\label{theorem:ch05-弱导数性质}` 之 (2)、子标签
`\label{theorem:ch05-弱导数性质-2}`。 -/
theorem HasWeakDeriv.add {u₁ g₁ u₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h₁ : HasWeakDeriv u₁ g₁ i) (h₂ : HasWeakDeriv u₂ g₂ i) :
    HasWeakDeriv (u₁ + u₂) (g₁ + g₂) i := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, ?_⟩
  intro φ hφ hc
  have hv_cont : Continuous fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
    continuous_fderiv_apply hφ _
  have hv_supp : HasCompactSupport fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
    hasCompactSupport_fderiv_apply hc _
  have i₁ : Integrable fun x => u₁ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    simpa only [smul_eq_mul] using
      h₁.1.integrable_smul_right_of_hasCompactSupport hv_cont hv_supp
  have i₂ : Integrable fun x => u₂ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    simpa only [smul_eq_mul] using
      h₂.1.integrable_smul_right_of_hasCompactSupport hv_cont hv_supp
  have j₁ : Integrable fun x => g₁ x * φ x := by
    simpa only [smul_eq_mul] using
      h₁.2.1.integrable_smul_right_of_hasCompactSupport hφ.continuous hc
  have j₂ : Integrable fun x => g₂ x * φ x := by
    simpa only [smul_eq_mul] using
      h₂.2.1.integrable_smul_right_of_hasCompactSupport hφ.continuous hc
  calc ∫ x, (u₁ + u₂) x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x, (u₁ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
              + u₂ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) := by
          simp only [Pi.add_apply, add_mul]
    _ = (∫ x, u₁ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
          + ∫ x, u₂ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
          integral_add i₁ i₂
    _ = -(∫ x, g₁ x * φ x) + -(∫ x, g₂ x * φ x) := by
          rw [h₁.integral_eq_neg hφ hc, h₂.integral_eq_neg hφ hc]
    _ = -∫ x, (g₁ + g₂) x * φ x := by
          rw [show (fun x => (g₁ + g₂) x * φ x)
                = fun x => g₁ x * φ x + g₂ x * φ x by
                funext x; simp only [Pi.add_apply, add_mul]]
          rw [integral_add j₁ j₂]
          ring


/-- 弱导数对数乘封闭。

对应笔记 `\label{theorem:ch05-弱导数性质}` 之 (2)、子标签
`\label{theorem:ch05-弱导数性质-2}`。 -/
theorem HasWeakDeriv.const_mul {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) (c : ℝ) :
    HasWeakDeriv (c • u) (c • g) i := by
  refine ⟨h.1.smul c, h.2.1.smul c, ?_⟩
  intro φ hφ hc
  have hv_cont : Continuous fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
    continuous_fderiv_apply hφ _
  have hv_supp : HasCompactSupport fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
    hasCompactSupport_fderiv_apply hc _
  have hmain := h.integral_eq_neg hφ hc
  calc ∫ x, (c • u) x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x, c * (u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) := by
          congr 1
          funext x
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
    _ = c * ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
          integral_const_mul c _
    _ = c * -(∫ x, g x * φ x) := by rw [hmain]
    _ = -∫ x, (c • g) x * φ x := by
          have hg : ∫ x, (c • g) x * φ x = c * ∫ x, g x * φ x := by
            rw [← integral_const_mul]
            congr 1
            funext x
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
          rw [hg]
          ring



/-- 零函数的弱导数为零。 -/
theorem hasWeakDeriv_zero (i : Fin n) :
    HasWeakDeriv (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 i := by
  refine ⟨locallyIntegrable_zero, locallyIntegrable_zero, ?_⟩
  intro φ hφ hc
  simp

/-- 弱导数对取负封闭。 -/
theorem HasWeakDeriv.neg {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) :
    HasWeakDeriv (-u) (-g) i := by
  refine ⟨h.1.neg, h.2.1.neg, ?_⟩
  intro φ hφ hc
  have hmain := h.integral_eq_neg hφ hc
  calc ∫ x, (-u) x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = -∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
          rw [← integral_neg]
          congr 1
          funext x
          simp only [Pi.neg_apply]
          ring
    _ = -(-∫ x, g x * φ x) := by rw [hmain]
    _ = -∫ x, (-g) x * φ x := by
          have hg : ∫ x, (-g) x * φ x = -∫ x, g x * φ x := by
            rw [← integral_neg]
            congr 1
            funext x
            simp only [Pi.neg_apply]
            ring
          rw [hg]

/-- 弱导数对减法封闭。 -/
theorem HasWeakDeriv.sub {u₁ g₁ u₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h₁ : HasWeakDeriv u₁ g₁ i) (h₂ : HasWeakDeriv u₂ g₂ i) :
    HasWeakDeriv (u₁ - u₂) (g₁ - g₂) i := by
  have h := h₁.add h₂.neg
  simpa only [Pi.sub_apply, sub_eq_add_neg] using h



/-! ### 光滑函数：经典导数就是弱导数 -/

/-- **光滑函数的方向导数等于它的弱导数。**

这是 Evans 5.2.1 与分部积分的基本事实：对紧支撑光滑试验函数 `φ`，

`∫ u · ∂ᵢφ = -∫ ∂ᵢu · φ`

证明用 mathlib 的 `integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable`，
它把 Schwartz 情形的分部积分推广到"只需可积"的情形，正好适配 `u` 只光滑、
不紧支撑的场景。 -/
theorem hasWeakDeriv_of_contDiff {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (i : Fin n) :
    HasWeakDeriv u (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1)) i := by
  refine ⟨hu.continuous.locallyIntegrable, ?_, ?_⟩
  · exact (continuous_fderiv_apply hu _).locallyIntegrable
  · intro φ hφ hc
    have hv_cont : Continuous fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
      continuous_fderiv_apply hφ _
    have hv_supp : HasCompactSupport fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
      hasCompactSupport_fderiv_apply hc _
    have hu_int : Integrable fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
      simpa only [smul_eq_mul] using
        hu.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hv_cont hv_supp
    have hdu_int : Integrable fun x =>
        (fderiv ℝ u x) (EuclideanSpace.single i 1) * φ x := by
      simpa only [smul_eq_mul] using
        (continuous_fderiv_apply hu _).locallyIntegrable.integrable_smul_right_of_hasCompactSupport
          hφ.continuous hc
    have huphi_int : Integrable fun x => u x * φ x := by
      simpa only [smul_eq_mul] using
        hu.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
          hφ.continuous hc
    have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := volume)
      (f := u) (f' := fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1))
      (g := φ) (g' := fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      (B := ContinuousLinearMap.mul ℝ ℝ) (v := EuclideanSpace.single i 1)
      hdu_int hu_int huphi_int
      (fun x _ => ((hu.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt.hasLineDerivAt _)
      (fun x _ => ((hφ.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt.hasLineDerivAt _)
    exact h



/-- **光滑情形的弱导数链式法则。**

若 `u`、`Φ` 都光滑，则 `u∘Φ` 的弱导数由链式法则给出：

`∂ᵢ(u∘Φ)(x) = (D u)(Φ x) · (∂ᵢΦ)(x)`

这是 LaTeX 命题 `proposition:ch05-复合Wkp` 的 (eq:ch05-复合一阶) 在
`u ∈ C^∞` 时的弱导数版本。`W^{k,p}` 版本需要稠密性，尚未实现。 -/
theorem hasWeakDeriv_comp_of_contDiff {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ) (i : Fin n) :
    HasWeakDeriv (u ∘ Φ)
      (fun x => (fderiv ℝ u (Φ x)) ((fderiv ℝ Φ x) (EuclideanSpace.single i 1))) i := by
  have hcomp : ContDiff ℝ (↑(⊤ : ℕ∞)) (u ∘ Φ) := hu.comp hΦ
  have h := hasWeakDeriv_of_contDiff hcomp i
  have hfun : (fun x => (fderiv ℝ (u ∘ Φ) x) (EuclideanSpace.single i 1))
      = fun x => (fderiv ℝ u (Φ x)) ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)) := by
    funext x
    have h1 : HasFDerivAt u (fderiv ℝ u (Φ x)) (Φ x) :=
      (hu.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt Φ (fderiv ℝ Φ x) x :=
      (hΦ.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h3 : HasFDerivAt (u ∘ Φ) ((fderiv ℝ u (Φ x)).comp (fderiv ℝ Φ x)) x :=
      h1.comp x h2
    rw [h3.fderiv]
    rfl
  simpa only [hfun] using h



/-- **弱导数只依赖函数几乎处处取值。**

若 `u = u'`、`g = g'` 几乎处处成立，则 `g'` 也是 `u'` 的弱导数。 -/
theorem HasWeakDeriv.congr {u u' g g' : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i)
    (hu : u =ᵐ[volume] u') (hg : g =ᵐ[volume] g') :
    HasWeakDeriv u' g' i := by
  refine ⟨h.1.congr hu, h.2.1.congr hg, ?_⟩
  intro φ hφ hc
  have hv : (fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      =ᵐ[volume] fun x => u' x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    filter_upwards [hu] with x hx
    rw [hx]
  have hgv : (fun x => g x * φ x) =ᵐ[volume] fun x => g' x * φ x := by
    filter_upwards [hg] with x hx
    rw [hx]
  rw [← integral_congr_ae hv, ← integral_congr_ae hgv]
  exact h.integral_eq_neg hφ hc



/-- 常函数的弱导数为零。

直接由 `hasWeakDeriv_of_contDiff`（光滑函数情形）与常函数的导数恒为零得到。 -/
theorem hasWeakDeriv_const (c : ℝ) (i : Fin n) :
    HasWeakDeriv (fun _ : EuclideanSpace ℝ (Fin n) => c) 0 i := by
  refine ⟨locallyIntegrable_const c, locallyIntegrable_zero, ?_⟩
  intro φ hφ hc
  have h := (hasWeakDeriv_of_contDiff (contDiff_const (c := c)) i).integral_eq_neg hφ hc
  simpa using h


end LeanProject.PDE
