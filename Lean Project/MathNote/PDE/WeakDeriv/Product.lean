import Mathlib
import MathNote.PDE.WeakDeriv.WeakDeriv

/-!
# 弱导数的 Leibniz 法则（M5 组件）

对应 LaTeX：`Chapter-05/section-03.tex` 中 Step 6 的磨光/单位分解论证。

* `fderiv_mul_apply_single`：乘积法则的坐标形式
* `HasWeakDeriv.mul_left`：**弱导数的 Leibniz 法则**
  （`∂ᵢ(w·u) = w·∂ᵢu + (∂ᵢw)·u`，`u`、`g` 局部可积）
* `HasWeakDeriv.mul_left_of_continuous`：连续情形的推论

证明技巧：不用 `integral_sub` 拆积分（可积性条件与 `Pi.mul` 的形式
匹配反复失败），而是证明 `∫ (A + B) = 0`，再用正向的 `integral_add`
拆开得到 `∫ A = -∫ B`。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- 乘法的 Fréchet 导数在固定方向上的取值（乘积法则的坐标形式）。

`∂ᵢ(wφ)(x) = w(x)·∂ᵢφ(x) + ∂ᵢw(x)·φ(x)` -/
theorem fderiv_mul_apply_single {w φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (i : Fin n)
    (hw : DifferentiableAt ℝ w x) (hφ : DifferentiableAt ℝ φ x) :
    (fderiv ℝ (fun y => w y * φ y) x) (EuclideanSpace.single i 1)
      = w x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
        + (fderiv ℝ w x) (EuclideanSpace.single i 1) * φ x := by
  have hpoint : (fun y => w y * φ y) = w * φ := rfl
  rw [hpoint, fderiv_mul hw hφ]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- **弱导数的 Leibniz 法则**（局部可积版本）。

对应笔记 `\label{theorem:ch05-弱导数性质}` 之 (4)、子标签
`\label{theorem:ch05-弱导数性质-4}`。 -/
theorem HasWeakDeriv.mul_left {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i)
    (hlu : LocallyIntegrable u volume) (hlg : LocallyIntegrable g volume)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w)
    (hlocu : LocallyIntegrable (fun x => w x * u x) volume)
    (hlocg : LocallyIntegrable
      (fun x => w x * g x + (fderiv ℝ w x) (EuclideanSpace.single i 1) * u x) volume) :
    HasWeakDeriv (fun x => w x * u x)
      (fun x => w x * g x + (fderiv ℝ w x) (EuclideanSpace.single i 1) * u x) i := by
  have hDw : Continuous fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1) :=
    continuous_fderiv_apply hw _
  refine ⟨hlocu, hlocg, ?_⟩
  intro φ hφ hc
  have hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => w x * φ x) := hw.mul hφ
  have hψc : HasCompactSupport (fun x => w x * φ x) := hc.mul_left (f := w) (f' := φ)
  have hmain := h.integral_eq_neg hψ hψc
  have hcont1 : Continuous fun x =>
      (fderiv ℝ (fun y => w y * φ y) x) (EuclideanSpace.single i 1) :=
    continuous_fderiv_apply hψ _
  have hsupp1 : HasCompactSupport fun x =>
      (fderiv ℝ (fun y => w y * φ y) x) (EuclideanSpace.single i 1) :=
    hasCompactSupport_fderiv_apply hψc _
  have I1 : Integrable fun x =>
      u x * ((fderiv ℝ (fun y => w y * φ y) x) (EuclideanSpace.single i 1)) := by
    simpa only [smul_eq_mul] using
      hlu.integrable_smul_right_of_hasCompactSupport hcont1 hsupp1
  have I3 : Integrable fun x => g x * (w x * φ x) := by
    simpa only [smul_eq_mul, Pi.mul_apply] using
      hlg.integrable_smul_right_of_hasCompactSupport (hw.continuous.mul hφ.continuous) hψc
  have hsum0 : ∫ x, (u x * ((fderiv ℝ (fun y => w y * φ y) x) (EuclideanSpace.single i 1))
      + g x * (w x * φ x)) = 0 := by
    rw [integral_add I1 I3, hmain]
    ring
  have hpoint : (fun x => u x * ((fderiv ℝ (fun y => w y * φ y) x) (EuclideanSpace.single i 1))
      + g x * (w x * φ x))
      = fun x => (w x * u x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
          + (w x * g x + (fderiv ℝ w x) (EuclideanSpace.single i 1) * u x) * φ x := by
    funext x
    have h1 : DifferentiableAt ℝ w x := (hw.differentiable (by simp)).differentiableAt
    have h2 : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)).differentiableAt
    rw [fderiv_mul_apply_single i h1 h2]
    ring
  have hs : ∫ x, ((w x * u x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      + (w x * g x + (fderiv ℝ w x) (EuclideanSpace.single i 1) * u x) * φ x) = 0 := by
    rw [← hpoint]; exact hsum0
  have IA : Integrable fun x => (w x * u x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    simpa only [smul_eq_mul] using
      hlocu.integrable_smul_right_of_hasCompactSupport
        (continuous_fderiv_apply hφ _) (hasCompactSupport_fderiv_apply hc _)
  have IB : Integrable fun x =>
      (w x * g x + (fderiv ℝ w x) (EuclideanSpace.single i 1) * u x) * φ x := by
    simpa only [smul_eq_mul] using
      hlocg.integrable_smul_right_of_hasCompactSupport hφ.continuous hc
  rw [integral_add IA IB] at hs
  linarith

/-- 连续情形的 Leibniz 法则（局部可积版本的推论）。 -/
theorem HasWeakDeriv.mul_left_of_continuous {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) (hu : Continuous u) (hg : Continuous g)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) :
    HasWeakDeriv (fun x => w x * u x)
      (fun x => w x * g x + (fderiv ℝ w x) (EuclideanSpace.single i 1) * u x) i :=
  h.mul_left hu.locallyIntegrable hg.locallyIntegrable hw
    (hw.continuous.mul hu).locallyIntegrable
    ((hw.continuous.mul hg).add ((continuous_fderiv_apply hw _).mul hu)).locallyIntegrable

end LeanProject.PDE
