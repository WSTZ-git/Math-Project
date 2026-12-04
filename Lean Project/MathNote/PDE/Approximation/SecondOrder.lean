import Mathlib
import MathNote.PDE.Approximation.CompositionSobolev
import MathNote.PDE.Approximation.CompositionLp
import MathNote.PDE.Inequalities.Inequalities

/-!
# 二阶链式法则（M4 Step 3）

对应 LaTeX：`Chapter-05/section-03.tex` 的 `(eq:ch05-复合二阶)`。
用 `fderiv_clm_apply`（CLM 应用的乘积法则）计算 `D_ij(u∘Φ)`。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- **二阶链式法则（抽象形式，Step 3）**：

`D_ij(u∘Φ)(x) = D²u(Φx)(DΦ(x)e_j)(DΦ(x)e_i) + Du(Φx)(D²Φ(x)(e_j)(e_i))`

这是 LaTeX 中 `(eq:ch05-复合二阶)` 的无坐标形式。 -/
theorem iterDeriv_two_comp {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    (fderiv ℝ (fun y => (fderiv ℝ (fun z => u (Φ z)) y) (EuclideanSpace.single i 1)) x) (EuclideanSpace.single j 1)
      = (fderiv ℝ (fderiv ℝ u) (Φ x) ((fderiv ℝ Φ x) (EuclideanSpace.single j 1))) ((fderiv ℝ Φ x) (EuclideanSpace.single i 1))
        + (fderiv ℝ u (Φ x)) (((fderiv ℝ (fderiv ℝ Φ) x) (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1)) := by
  have hfun : (fun y => (fderiv ℝ (fun z => u (Φ z)) y) (EuclideanSpace.single i 1))
      = fun y => (fderiv ℝ u (Φ y)) ((fderiv ℝ Φ y) (EuclideanSpace.single i 1)) := by
    funext y
    exact fderiv_comp_apply u Φ y _ ((hu.differentiable (by simp)).differentiableAt)
      ((hΦ.differentiable (by simp)).differentiableAt)
  rw [hfun]
  have hDu : DifferentiableAt ℝ (fun y => fderiv ℝ u y) (Φ x) :=
    (hu.fderiv_right (m := ↑(⊤ : ℕ∞)) (by simp)).differentiable (by simp) |>.differentiableAt
  have hDΦ : DifferentiableAt ℝ (fun y => fderiv ℝ Φ y) x :=
    (hΦ.fderiv_right (m := ↑(⊤ : ℕ∞)) (by simp)).differentiable (by simp) |>.differentiableAt
  have hΦx : DifferentiableAt ℝ Φ x := (hΦ.differentiable (by simp)).differentiableAt
  have hc : DifferentiableAt ℝ (fun y => fderiv ℝ u (Φ y)) x := hDu.comp x hΦx
  have harg : DifferentiableAt ℝ (fun y => (fderiv ℝ Φ y) (EuclideanSpace.single i 1)) x :=
    hDΦ.clm_apply (differentiableAt_const _)
  rw [fderiv_clm_apply hc harg]
  have hc' : fderiv ℝ (fun y => fderiv ℝ u (Φ y)) x
      = (fderiv ℝ (fderiv ℝ u) (Φ x)).comp (fderiv ℝ Φ x) := by
    have := (hDu.hasFDerivAt.comp x hΦx.hasFDerivAt).fderiv
    simpa [Function.comp_def] using this
  have harg' : fderiv ℝ (fun y => (fderiv ℝ Φ y) (EuclideanSpace.single i 1)) x
      = (fun w => ((fderiv ℝ (fderiv ℝ Φ) x) w) (EuclideanSpace.single i 1)) := by
    have h0 := fderiv_clm_apply (c := fun y => fderiv ℝ Φ y)
      (u := fun _ => (EuclideanSpace.single i 1)) hDΦ (differentiableAt_const _)
    rw [h0]
    funext w
    simp [ContinuousLinearMap.flip_apply]
  simp only [hc', harg', ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  ring



/-- **二阶逐点估计（Step 4，`|α| = 2`）**：

`|D_ij(u∘Φ)(x)| ≤ ‖D²u(Φx)‖·‖DΦ(x)e_j‖·‖DΦ(x)e_i‖ + ‖Du(Φx)‖·|D²Φ(x)(e_j)(e_i)|` -/
theorem abs_iterDeriv_two_le {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    |(fderiv ℝ (fun y => (fderiv ℝ (fun z => u (Φ z)) y) (EuclideanSpace.single i 1)) x) (EuclideanSpace.single j 1)|
      ≤ ‖fderiv ℝ (fderiv ℝ u) (Φ x)‖ * ‖(fderiv ℝ Φ x) (EuclideanSpace.single j 1)‖
          * ‖(fderiv ℝ Φ x) (EuclideanSpace.single i 1)‖
        + ‖fderiv ℝ u (Φ x)‖
          * ‖((fderiv ℝ (fderiv ℝ Φ) x) (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1)‖ := by
  rw [iterDeriv_two_comp hu hΦ x i j]
  have h1 : |(fderiv ℝ (fderiv ℝ u) (Φ x) ((fderiv ℝ Φ x) (EuclideanSpace.single j 1)))
        ((fderiv ℝ Φ x) (EuclideanSpace.single i 1))|
      ≤ ‖fderiv ℝ (fderiv ℝ u) (Φ x)‖ * ‖(fderiv ℝ Φ x) (EuclideanSpace.single j 1)‖
          * ‖(fderiv ℝ Φ x) (EuclideanSpace.single i 1)‖ := by
    calc |(fderiv ℝ (fderiv ℝ u) (Φ x) ((fderiv ℝ Φ x) (EuclideanSpace.single j 1)))
          ((fderiv ℝ Φ x) (EuclideanSpace.single i 1))|
        ≤ ‖fderiv ℝ (fderiv ℝ u) (Φ x) ((fderiv ℝ Φ x) (EuclideanSpace.single j 1))‖
            * ‖(fderiv ℝ Φ x) (EuclideanSpace.single i 1)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ u) (Φ x)‖ * ‖(fderiv ℝ Φ x) (EuclideanSpace.single j 1)‖)
            * ‖(fderiv ℝ Φ x) (EuclideanSpace.single i 1)‖ := by
          have := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ u) (Φ x))
            ((fderiv ℝ Φ x) (EuclideanSpace.single j 1))
          gcongr
      _ = ‖fderiv ℝ (fderiv ℝ u) (Φ x)‖ * ‖(fderiv ℝ Φ x) (EuclideanSpace.single j 1)‖
            * ‖(fderiv ℝ Φ x) (EuclideanSpace.single i 1)‖ := by ring
  have h2 : |(fderiv ℝ u (Φ x)) (((fderiv ℝ (fderiv ℝ Φ) x) (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1))|
      ≤ ‖fderiv ℝ u (Φ x)‖
          * ‖((fderiv ℝ (fderiv ℝ Φ) x) (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1)‖ :=
    ContinuousLinearMap.le_opNorm _ _
  calc |(fderiv ℝ (fderiv ℝ u) (Φ x) ((fderiv ℝ Φ x) (EuclideanSpace.single j 1))) ((fderiv ℝ Φ x) (EuclideanSpace.single i 1))
        + (fderiv ℝ u (Φ x)) (((fderiv ℝ (fderiv ℝ Φ) x) (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1))|
      ≤ _ + _ := abs_add_le _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ u) (Φ x)‖ * ‖(fderiv ℝ Φ x) (EuclideanSpace.single j 1)‖
          * ‖(fderiv ℝ Φ x) (EuclideanSpace.single i 1)‖)
        + ‖fderiv ℝ u (Φ x)‖ * ‖((fderiv ℝ (fderiv ℝ Φ) x) (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1)‖ :=
        add_le_add h1 h2


/-- **二阶导数的算子范数界**：`‖D²u‖ ≤ Σ_{l,m} |D_lm u|`（坐标偏导数之和）。 -/
theorem norm_clm_clm_le_sum (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ l, ∑ m, |L (EuclideanSpace.single l 1) (EuclideanSpace.single m 1)| := by
  calc ‖L‖ ≤ ∑ l, ‖L (EuclideanSpace.single l 1)‖ :=
        norm_clm_le_sum_norm_apply_single L
    _ ≤ ∑ l, ∑ m, |L (EuclideanSpace.single l 1) (EuclideanSpace.single m 1)| := by
        apply Finset.sum_le_sum
        intro l _
        calc ‖L (EuclideanSpace.single l 1)‖
            ≤ ∑ m, ‖(L (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)‖ :=
              norm_clm_le_sum_norm_apply_single (L (EuclideanSpace.single l 1))
          _ = ∑ m, |L (EuclideanSpace.single l 1) (EuclideanSpace.single m 1)| := by
              simp [Real.norm_eq_abs]


/-- **二阶逐点界（坐标形式）**：

`|D_ij(u∘Φ)(x)| ≤ (M² + M₂)·(Σ_l |D_l u(Φx)| + Σ_{l,m} |D_lm u(Φx)|)` -/
theorem abs_iterDeriv_two_le_sum {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) {p : ℝ} (hp : 1 ≤ p)
    {M M₂ : ℝ} (hM0 : 0 ≤ M) (hM20 : 0 ≤ M₂)
    (hM : ‖(fderiv ℝ Φ x) (EuclideanSpace.single j 1)‖ ≤ M)
    (hM' : ‖(fderiv ℝ Φ x) (EuclideanSpace.single i 1)‖ ≤ M)
    (hM2 : ‖((fderiv ℝ (fderiv ℝ Φ) x) (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1)‖ ≤ M₂) :
    |(fderiv ℝ (fun y => (fderiv ℝ (fun z => u (Φ z)) y) (EuclideanSpace.single i 1)) x) (EuclideanSpace.single j 1)|
      ≤ (M ^ 2 + M₂) * ((∑ l, |(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)|)
        + ∑ l, ∑ m, |(fderiv ℝ (fderiv ℝ u) (Φ x) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)|) := by
  have hbound := abs_iterDeriv_two_le hu hΦ x i j
  have hS1 : ‖fderiv ℝ u (Φ x)‖ ≤ ∑ l, |(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)| :=
    norm_clm_le_sum_apply_single (fderiv ℝ u (Φ x))
  have hS2 : ‖fderiv ℝ (fderiv ℝ u) (Φ x)‖
      ≤ ∑ l, ∑ m, |(fderiv ℝ (fderiv ℝ u) (Φ x) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| := by
    have := norm_clm_clm_le_sum (fderiv ℝ (fderiv ℝ u) (Φ x))
    simpa using this
  set S1 : ℝ := ∑ l, |(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)| with hS1def
  set S2 : ℝ := ∑ l, ∑ m, |(fderiv ℝ (fderiv ℝ u) (Φ x) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| with hS2def
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc |(fderiv ℝ (fun y => (fderiv ℝ (fun z => u (Φ z)) y) (EuclideanSpace.single i 1)) x) (EuclideanSpace.single j 1)|
      ≤ ‖fderiv ℝ (fderiv ℝ u) (Φ x)‖ * ‖(fderiv ℝ Φ x) (EuclideanSpace.single j 1)‖
          * ‖(fderiv ℝ Φ x) (EuclideanSpace.single i 1)‖
        + ‖fderiv ℝ u (Φ x)‖
          * ‖((fderiv ℝ (fderiv ℝ Φ) x) (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1)‖ := hbound
    _ ≤ S2 * M * M + S1 * M₂ := by
        gcongr
    _ ≤ (M ^ 2 + M₂) * (S1 + S2) := by
        have h1 : 0 ≤ M ^ 2 + M₂ := by positivity
        nlinarith [hS10, hS20, hM0, hM20, sq_nonneg M]


/-- **二阶 `Lᵖ` 逐点估计（Step 5，`|α| = 2`）**：

`|D_ij(u∘Φ)(z)|^p ≤ (M²+M₂)^p · 2^{p-1} · max(n^{p-1}, (n²)^{p-1})
   · (Σ_l |D_l u(Φz)|^p + Σ_{l,m} |D_lm u(Φz)|^p)` -/
theorem abs_rpow_iterDeriv_two_le {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ)
    (z : EuclideanSpace ℝ (Fin n)) (i j : Fin n) {p : ℝ} (hp : 1 ≤ p)
    {M M₂ : ℝ} (hM0 : 0 ≤ M) (hM20 : 0 ≤ M₂)
    (hM : ‖(fderiv ℝ Φ z) (EuclideanSpace.single j 1)‖ ≤ M)
    (hM' : ‖(fderiv ℝ Φ z) (EuclideanSpace.single i 1)‖ ≤ M)
    (hM2 : ‖((fderiv ℝ (fderiv ℝ Φ) z) (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1)‖ ≤ M₂) :
    |(fderiv ℝ (fun y => (fderiv ℝ (fun w => u (Φ w)) y) (EuclideanSpace.single i 1)) z) (EuclideanSpace.single j 1)| ^ p
      ≤ (M ^ 2 + M₂) ^ p * 2 ^ (p - 1) * max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1))
        * ((∑ l, |(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| ^ p)
          + ∑ l, ∑ m, |(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p) := by
  set S1 : ℝ := ∑ l, |(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| with hS1
  set S2 : ℝ := ∑ l, ∑ m, |(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| with hS2
  set A : ℝ := ∑ l, |(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| ^ p with hA
  set B : ℝ := ∑ l, ∑ m, |(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p with hB
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hN : (0:ℝ) ≤ max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1)) :=
    le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
  have hkey : |(fderiv ℝ (fun y => (fderiv ℝ (fun w => u (Φ w)) y) (EuclideanSpace.single i 1)) z) (EuclideanSpace.single j 1)|
      ≤ (M ^ 2 + M₂) * (S1 + S2) :=
    abs_iterDeriv_two_le_sum hu hΦ z i j hp hM0 hM20 hM hM' hM2
  have h1 : |(fderiv ℝ (fun y => (fderiv ℝ (fun w => u (Φ w)) y) (EuclideanSpace.single i 1)) z) (EuclideanSpace.single j 1)| ^ p
      ≤ ((M ^ 2 + M₂) * (S1 + S2)) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) hkey (le_trans zero_le_one hp)
  have h2 : ((M ^ 2 + M₂) * (S1 + S2)) ^ p = (M ^ 2 + M₂) ^ p * (S1 + S2) ^ p :=
    Real.mul_rpow (by positivity) (by positivity)
  have h3 : (S1 + S2) ^ p ≤ 2 ^ (p - 1) * (S1 ^ p + S2 ^ p) := by
    have h := rpow_sum_le_card_mul_sum_rpow (s := (Finset.univ : Finset (Fin 2)))
      (f := fun k : Fin 2 => if k = 0 then S1 else S2) hp (by
        intro k _; split_ifs with hk <;> assumption)
    simpa [Fin.sum_univ_two] using h
  have h4 : S1 ^ p ≤ (n : ℝ) ^ (p - 1) * A := by
    rw [hS1, hA]
    simpa using rpow_univ_sum_le_card_mul_sum_rpow
      (f := fun l => |(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)|) hp (fun l => abs_nonneg _)
  have h5 : S2 ^ p ≤ ((n : ℝ) ^ 2) ^ (p - 1) * B := by
    set a : Fin n → Fin n → ℝ := fun l m =>
      |(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| with ha
    have ha0 : ∀ l m, 0 ≤ a l m := fun l m => abs_nonneg _
    have hS2' : S2 = ∑ l, ∑ m, a l m := by rw [hS2]
    have hB' : B = ∑ l, ∑ m, a l m ^ p := by rw [hB]
    rw [hS2', hB']
    have step1 : (∑ l, ∑ m, a l m) ^ p ≤ (n : ℝ) ^ (p - 1) * ∑ l, (∑ m, a l m) ^ p := by
      simpa using rpow_univ_sum_le_card_mul_sum_rpow
        (f := fun l => ∑ m, a l m) hp (fun l => Finset.sum_nonneg fun m _ => ha0 l m)
    have step2 : ∑ l, (∑ m, a l m) ^ p ≤ ∑ l, ((n : ℝ) ^ (p - 1) * ∑ m, a l m ^ p) := by
      apply Finset.sum_le_sum
      intro l _
      simpa using rpow_univ_sum_le_card_mul_sum_rpow (f := fun m => a l m) hp (fun m => ha0 l m)
    have step3 : ∑ l, ((n : ℝ) ^ (p - 1) * ∑ m, a l m ^ p)
        = (n : ℝ) ^ (p - 1) * ∑ l, ∑ m, a l m ^ p := (Finset.mul_sum ..).symm
    have hnn : (0:ℝ) ≤ (n : ℝ) ^ (p - 1) := Real.rpow_nonneg (by positivity) _
    calc (∑ l, ∑ m, a l m) ^ p
        ≤ (n : ℝ) ^ (p - 1) * ∑ l, (∑ m, a l m) ^ p := step1
      _ ≤ (n : ℝ) ^ (p - 1) * ((n : ℝ) ^ (p - 1) * ∑ l, ∑ m, a l m ^ p) := by
          gcongr
          calc ∑ l, (∑ m, a l m) ^ p ≤ ∑ l, ((n : ℝ) ^ (p - 1) * ∑ m, a l m ^ p) := step2
            _ = (n : ℝ) ^ (p - 1) * ∑ l, ∑ m, a l m ^ p := step3
      _ = ((n : ℝ) ^ 2) ^ (p - 1) * ∑ l, ∑ m, a l m ^ p := by
          rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), ← pow_two]
  have hsum : S1 ^ p + S2 ^ p ≤ max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1)) * (A + B) := by
    have h4' : S1 ^ p ≤ max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1)) * A :=
      h4.trans (by gcongr; exact le_max_left _ _)
    have h5' : S2 ^ p ≤ max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1)) * B :=
      h5.trans (by gcongr; exact le_max_right _ _)
    nlinarith [h4', h5', hN, hA0, hB0]
  calc |(fderiv ℝ (fun y => (fderiv ℝ (fun w => u (Φ w)) y) (EuclideanSpace.single i 1)) z) (EuclideanSpace.single j 1)| ^ p
      ≤ (M ^ 2 + M₂) ^ p * (2 ^ (p - 1) * (S1 ^ p + S2 ^ p)) := by
        calc _ ≤ ((M ^ 2 + M₂) * (S1 + S2)) ^ p := h1
          _ = (M ^ 2 + M₂) ^ p * (S1 + S2) ^ p := h2
          _ ≤ (M ^ 2 + M₂) ^ p * (2 ^ (p - 1) * (S1 ^ p + S2 ^ p)) := by gcongr
    _ ≤ (M ^ 2 + M₂) ^ p * (2 ^ (p - 1) * (max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1)) * (A + B))) := by
        gcongr
    _ = (M ^ 2 + M₂) ^ p * 2 ^ (p - 1) * max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1)) * (A + B) := by
        ring


/-- **二阶 `Lᵖ` 积分估计（Step 5，`|α| = 2` 完整形式）**：

`∫_W |D_ij(u∘Φ)|^p ≤ K·C·(Σ_l ∫_B |D_l u|^p + Σ_{l,m} ∫_B |D_lm u|^p)`

其中 `K = (M²+M₂)^p · 2^{p-1} · max(n^{p-1}, (n²)^{p-1})`。 -/
theorem lintegral_comp_deriv_two_le (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    (hΨ : ∀ y ∈ Φ.symm.source, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm y) y)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (i j : Fin n) {p : ℝ} (hp : 1 ≤ p) {C : ℝ≥0∞}
    (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ Φ.symm y).det| ≤ C)
    {M M₂ : ℝ} (hM0 : 0 ≤ M) (hM20 : 0 ≤ M₂)
    (hMi : ∀ z ∈ Φ.source, ‖(fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z) (EuclideanSpace.single i 1)‖ ≤ M)
    (hMj : ∀ z ∈ Φ.source, ‖(fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z) (EuclideanSpace.single j 1)‖ ≤ M)
    (hM2 : ∀ z ∈ Φ.source, ‖((fderiv ℝ (fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) z) (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1)‖ ≤ M₂)
    (hmeas1 : ∀ l, Measurable fun z => ENNReal.ofReal (|(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| ^ p))
    (hmeas2 : ∀ l m, Measurable fun z => ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p)) :
    ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun y => (fderiv ℝ (fun w => u (Φ w)) y) (EuclideanSpace.single i 1)) z) (EuclideanSpace.single j 1)| ^ p)
      ≤ ENNReal.ofReal ((M ^ 2 + M₂) ^ p * 2 ^ (p - 1) * max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1))) * C
        * ((∑ l, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ u y) (EuclideanSpace.single l 1)| ^ p))
          + ∑ l, ∑ m, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p)) := by
  set K : ℝ≥0∞ := ENNReal.ofReal ((M ^ 2 + M₂) ^ p * 2 ^ (p - 1) * max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1))) with hK
  have hsum : ∀ (F : Fin n → EuclideanSpace ℝ (Fin n) → ℝ≥0∞), (∀ l, Measurable (F l)) →
      ∫⁻ z in Φ.source, (∑ l, F l z) = ∑ l, ∫⁻ z in Φ.source, F l z := by
    intro F hF
    have key : ∀ (t : Finset (Fin n)),
        ∫⁻ z in Φ.source, (∑ l ∈ t, F l z) = ∑ l ∈ t, ∫⁻ z in Φ.source, F l z := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
          simp only [Finset.sum_insert ha]
          rw [lintegral_add_left (hF a), ih]
    simpa using key Finset.univ
  have h1 : ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun y => (fderiv ℝ (fun w => u (Φ w)) y) (EuclideanSpace.single i 1)) z) (EuclideanSpace.single j 1)| ^ p)
      ≤ ∫⁻ z in Φ.source, K * ((∑ l, ENNReal.ofReal (|(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| ^ p))
          + ∑ l, ∑ m, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem Φ.open_source.measurableSet] with z hz
    have hpt := abs_rpow_iterDeriv_two_le (n := n) hu hΦ z i j hp hM0 hM20 (hMj z hz) (hMi z hz) (hM2 z hz)
    refine (ENNReal.ofReal_le_ofReal hpt).trans ?_
    rw [hK, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    have heq1 : ENNReal.ofReal (∑ l, |(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| ^ p)
        = ∑ l, ENNReal.ofReal (|(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| ^ p) :=
      ENNReal.ofReal_sum_of_nonneg (fun l _ => by positivity)
    have heq2 : ENNReal.ofReal (∑ l, ∑ m, |((fderiv ℝ (fderiv ℝ u) (Φ z)) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p)
        = ∑ l, ∑ m, ENNReal.ofReal (|((fderiv ℝ (fderiv ℝ u) (Φ z)) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => Finset.sum_nonneg fun m _ => by positivity)]
      apply Finset.sum_congr rfl
      intro l _
      exact ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity)
    rw [heq1, heq2]
  have h2 : ∫⁻ z in Φ.source, K * ((∑ l, ENNReal.ofReal (|(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| ^ p))
        + ∑ l, ∑ m, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p))
      = K * ∫⁻ z in Φ.source, ((∑ l, ENNReal.ofReal (|(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| ^ p))
        + ∑ l, ∑ m, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p)) := by
    rw [lintegral_const_mul]
    exact Measurable.add (Finset.measurable_sum _ (fun l _ => hmeas1 l))
      (Finset.measurable_sum _ (fun l _ => Finset.measurable_sum _ (fun m _ => hmeas2 l m)))
  have h3 : ∫⁻ z in Φ.source, ((∑ l, ENNReal.ofReal (|(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| ^ p))
        + ∑ l, ∑ m, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p))
      = (∑ l, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| ^ p))
        + ∑ l, ∑ m, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p) := by
    rw [lintegral_add_left (Finset.measurable_sum _ (fun l _ => hmeas1 l)),
      hsum (fun l z => ENNReal.ofReal (|(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| ^ p)) hmeas1]
    congr 1
    rw [hsum (fun l z => ∑ m, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p))
      (fun l => Finset.measurable_sum _ (fun m _ => hmeas2 l m))]
    apply Finset.sum_congr rfl
    intro l _
    exact hsum (fun m z => ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p))
      (fun m => hmeas2 l m)
  have h4a : ∑ l, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| ^ p)
      ≤ C * ∑ l, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ u y) (EuclideanSpace.single l 1)| ^ p) := by
    calc ∑ l, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| ^ p)
        ≤ ∑ l, C * ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ u y) (EuclideanSpace.single l 1)| ^ p) := by
          apply Finset.sum_le_sum
          intro l _
          exact lintegral_comp_pow_le Φ hΨ (fun y => (fderiv ℝ u y) (EuclideanSpace.single l 1))
            ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).measurable p hC
      _ = C * ∑ l, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ u y) (EuclideanSpace.single l 1)| ^ p) :=
          (Finset.mul_sum ..).symm
  have h4b : ∑ l, ∑ m, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p)
      ≤ C * ∑ l, ∑ m, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p) := by
    calc ∑ l, ∑ m, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p)
        ≤ ∑ l, ∑ m, C * ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p) := by
          apply Finset.sum_le_sum
          intro l _
          apply Finset.sum_le_sum
          intro m _
          exact lintegral_comp_pow_le Φ hΨ (fun y => (fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1))
            (((hu.fderiv_right (m := ↑(⊤ : ℕ∞)) (by simp)).continuous_fderiv (by simp)).clm_apply
              continuous_const |>.clm_apply continuous_const).measurable p hC
      _ = C * ∑ l, ∑ m, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          exact (Finset.mul_sum ..).symm
  calc ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun y => (fderiv ℝ (fun w => u (Φ w)) y) (EuclideanSpace.single i 1)) z) (EuclideanSpace.single j 1)| ^ p)
      ≤ K * ((∑ l, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| ^ p))
          + ∑ l, ∑ m, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p)) := by
        calc _ ≤ ∫⁻ z in Φ.source, K * ((∑ l, ENNReal.ofReal (|(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| ^ p))
              + ∑ l, ∑ m, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p)) := h1
          _ = K * ∫⁻ z in Φ.source, ((∑ l, ENNReal.ofReal (|(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| ^ p))
              + ∑ l, ∑ m, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p)) := h2
          _ = K * ((∑ l, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| ^ p))
              + ∑ l, ∑ m, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p)) := by rw [h3]
    _ ≤ K * ((C * ∑ l, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ u y) (EuclideanSpace.single l 1)| ^ p))
          + (C * ∑ l, ∑ m, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p))) := by
        gcongr
    _ = K * C * ((∑ l, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ u y) (EuclideanSpace.single l 1)| ^ p))
          + ∑ l, ∑ m, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p)) := by
        rw [← mul_add, mul_assoc]


/-- **k = 2 的完整 `W^{2,p}` 估计**：

`∫_W |u∘Φ|^p + Σ_i ∫_W |D_i(u∘Φ)|^p + Σ_{i,j} ∫_W |D_ij(u∘Φ)|^p
  ≤ (C + n·K₁ + n²·K₂) · (∫_B |u|^p + Σ_l ∫_B |D_l u|^p + Σ_{l,m} ∫_B |D_lm u|^p)`

这是 `(eq:ch05-复合估计)` 在 `k = 2` 时的形式。 -/
theorem lintegral_comp_w22_le (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    (hΨ : ∀ y ∈ Φ.symm.source, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm y) y)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (humeas : Measurable u)
    {p : ℝ} (hp : 1 ≤ p) {C : ℝ≥0∞}
    (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ Φ.symm y).det| ≤ C)
    {M M₂ : ℝ} (hM0 : 0 ≤ M) (hM20 : 0 ≤ M₂)
    (hMi : ∀ z ∈ Φ.source, ∀ i, ‖(fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z) (EuclideanSpace.single i 1)‖ ≤ M)
    (hM2 : ∀ z ∈ Φ.source, ∀ i j, ‖((fderiv ℝ (fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) z) (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1)‖ ≤ M₂)
    (hmeas1 : ∀ l, Measurable fun z => ENNReal.ofReal (|(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| ^ p))
    (hmeas2 : ∀ l m, Measurable fun z => ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p)) :
    (∫⁻ z in Φ.source, ENNReal.ofReal (|u (Φ z)| ^ p))
      + (∑ i, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun y => u (Φ y)) z) (EuclideanSpace.single i 1)| ^ p))
      + (∑ i, ∑ j, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun y => (fderiv ℝ (fun w => u (Φ w)) y) (EuclideanSpace.single i 1)) z) (EuclideanSpace.single j 1)| ^ p))
    ≤ (C + (n : ℝ≥0∞) * (ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C)
        + ((n : ℝ≥0∞) ^ 2) * (ENNReal.ofReal ((M ^ 2 + M₂) ^ p * 2 ^ (p - 1) * max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1))) * C))
      * ((∫⁻ y in Φ.target, ENNReal.ofReal (|u y| ^ p))
        + (∑ l, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ u y) (EuclideanSpace.single l 1)| ^ p))
        + ∑ l, ∑ m, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p)) := by
  set A : ℝ≥0∞ := ∫⁻ y in Φ.target, ENNReal.ofReal (|u y| ^ p) with hA
  set B1 : ℝ≥0∞ := ∑ l, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ u y) (EuclideanSpace.single l 1)| ^ p) with hB1
  set B2 : ℝ≥0∞ := ∑ l, ∑ m, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p) with hB2
  have h0 : ∫⁻ z in Φ.source, ENNReal.ofReal (|u (Φ z)| ^ p) ≤ C * A :=
    lintegral_comp_pow_le Φ hΨ u humeas p hC
  have h1 : ∑ i, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun y => u (Φ y)) z) (EuclideanSpace.single i 1)| ^ p)
      ≤ (n : ℝ≥0∞) * (ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C) * B1 := by
    have step : ∀ i : Fin n, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun y => u (Φ y)) z) (EuclideanSpace.single i 1)| ^ p)
        ≤ (ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C) * B1 := by
      intro i
      exact lintegral_comp_deriv_le Φ (fun z => (hΦ.differentiable (by simp)).differentiableAt) hΨ hu i hp hC hM0 hmeas1 (fun z hz => hMi z hz i)
    calc ∑ i, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun y => u (Φ y)) z) (EuclideanSpace.single i 1)| ^ p)
        ≤ ∑ _i : Fin n, (ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C) * B1 :=
          Finset.sum_le_sum (fun i _ => step i)
      _ = (n : ℝ≥0∞) * ((ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C) * B1) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = (n : ℝ≥0∞) * (ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C) * B1 := by ring
  have h2 : ∑ i, ∑ j, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun y => (fderiv ℝ (fun w => u (Φ w)) y) (EuclideanSpace.single i 1)) z) (EuclideanSpace.single j 1)| ^ p)
      ≤ ((n : ℝ≥0∞) ^ 2) * (ENNReal.ofReal ((M ^ 2 + M₂) ^ p * 2 ^ (p - 1) * max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1))) * C) * (B1 + B2) := by
    have step : ∀ i j : Fin n, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun y => (fderiv ℝ (fun w => u (Φ w)) y) (EuclideanSpace.single i 1)) z) (EuclideanSpace.single j 1)| ^ p)
        ≤ (ENNReal.ofReal ((M ^ 2 + M₂) ^ p * 2 ^ (p - 1) * max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1))) * C) * (B1 + B2) := by
      intro i j
      exact lintegral_comp_deriv_two_le Φ hΦ hΨ hu i j hp hC hM0 hM20 (fun z hz => hMi z hz i) (fun z hz => hMi z hz j) (fun z hz => hM2 z hz i j) hmeas1 hmeas2
    calc ∑ i, ∑ j, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun y => (fderiv ℝ (fun w => u (Φ w)) y) (EuclideanSpace.single i 1)) z) (EuclideanSpace.single j 1)| ^ p)
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (ENNReal.ofReal ((M ^ 2 + M₂) ^ p * 2 ^ (p - 1) * max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1))) * C) * (B1 + B2) := by
          apply Finset.sum_le_sum
          intro i _
          exact Finset.sum_le_sum (fun j _ => step i j)
      _ = ((n : ℝ≥0∞) ^ 2) * ((ENNReal.ofReal ((M ^ 2 + M₂) ^ p * 2 ^ (p - 1) * max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1))) * C) * (B1 + B2)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ = ((n : ℝ≥0∞) ^ 2) * (ENNReal.ofReal ((M ^ 2 + M₂) ^ p * 2 ^ (p - 1) * max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1))) * C) * (B1 + B2) := by ring
  have key : (C + (n : ℝ≥0∞) * (ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C)
        + ((n : ℝ≥0∞) ^ 2) * (ENNReal.ofReal ((M ^ 2 + M₂) ^ p * 2 ^ (p - 1) * max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1))) * C))
        * (A + B1 + B2)
      = (C * A + (n : ℝ≥0∞) * (ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C) * B1
          + ((n : ℝ≥0∞) ^ 2) * (ENNReal.ofReal ((M ^ 2 + M₂) ^ p * 2 ^ (p - 1) * max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1))) * C) * (B1 + B2))
        + (C * B1 + C * B2
          + ((n : ℝ≥0∞) * (ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C)) * A
          + ((n : ℝ≥0∞) * (ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C)) * B2
          + (((n : ℝ≥0∞) ^ 2) * (ENNReal.ofReal ((M ^ 2 + M₂) ^ p * 2 ^ (p - 1) * max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1))) * C)) * A) := by ring
  calc (∫⁻ z in Φ.source, ENNReal.ofReal (|u (Φ z)| ^ p))
        + (∑ i, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun y => u (Φ y)) z) (EuclideanSpace.single i 1)| ^ p))
        + (∑ i, ∑ j, ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun y => (fderiv ℝ (fun w => u (Φ w)) y) (EuclideanSpace.single i 1)) z) (EuclideanSpace.single j 1)| ^ p))
      ≤ C * A + (n : ℝ≥0∞) * (ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C) * B1
          + ((n : ℝ≥0∞) ^ 2) * (ENNReal.ofReal ((M ^ 2 + M₂) ^ p * 2 ^ (p - 1) * max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1))) * C) * (B1 + B2) := by
        gcongr
    _ ≤ (C + (n : ℝ≥0∞) * (ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C)
        + ((n : ℝ≥0∞) ^ 2) * (ENNReal.ofReal ((M ^ 2 + M₂) ^ p * 2 ^ (p - 1) * max ((n : ℝ) ^ (p - 1)) (((n : ℝ) ^ 2) ^ (p - 1))) * C))
        * (A + B1 + B2) := by
        rw [key]
        exact le_add_right le_rfl


/-- **`p = ∞` 的逐点估计包装（Step 8 的一部分）**：

`essSup_W |D_i(u∘Φ)| ≤ essSup_W (M · Σ_l |D_l u∘Φ|)`

把 `abs_fderiv_comp_single_le` 通过 `eLpNorm_mono_ae` 提升到本性上确界。 -/
theorem eLpNorm_top_comp_deriv_le (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (i : Fin n) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Φ.source, ‖(fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (EuclideanSpace.single i 1)‖ ≤ M) :
    eLpNorm (fun x => (fderiv ℝ (fun y => u (Φ y)) x) (EuclideanSpace.single i 1)) ⊤ (volume.restrict Φ.source)
      ≤ eLpNorm (fun x => M * ∑ l, ‖(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)‖) ⊤ (volume.restrict Φ.source) := by
  apply eLpNorm_mono_ae (by fun_prop)
  filter_upwards [ae_restrict_mem Φ.open_source.measurableSet] with x hx
  have hf : ‖(fderiv ℝ (fun y => u (Φ y)) x) (EuclideanSpace.single i 1)‖
      = |(fderiv ℝ (fun y => u (Φ y)) x) (EuclideanSpace.single i 1)| := Real.norm_eq_abs _
  have hg : ‖M * (∑ l, ‖(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)‖)‖
      = M * ∑ l, ‖(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hf, hg]
  calc |(fderiv ℝ (fun y => u (Φ y)) x) (EuclideanSpace.single i 1)|
      ≤ ‖(fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (EuclideanSpace.single i 1)‖
          * ∑ l, |(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)| :=
        abs_fderiv_comp_single_le x i ((hu.differentiable (by simp)).differentiableAt)
          ((hΦ.differentiable (by simp)).differentiableAt)
    _ ≤ M * ∑ l, ‖(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)‖ := by
        gcongr
        · exact hM x hx
        · exact le_of_eq (Real.norm_eq_abs _).symm


/-- **`p = ∞` 的二阶 essSup 包装**（Step 8）：

`essSup_W |D_ij(u∘Φ)| ≤ essSup_W ((M²+M₂)·(Σ_l |D_l u∘Φ| + Σ_{l,m} |D_lm u∘Φ|))` -/
theorem eLpNorm_top_comp_deriv_two_le (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (i j : Fin n) {M M₂ : ℝ} (hM0 : 0 ≤ M) (hM20 : 0 ≤ M₂)
    (hMi : ∀ z ∈ Φ.source, ‖(fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z) (EuclideanSpace.single i 1)‖ ≤ M)
    (hMj : ∀ z ∈ Φ.source, ‖(fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z) (EuclideanSpace.single j 1)‖ ≤ M)
    (hM2 : ∀ z ∈ Φ.source, ‖((fderiv ℝ (fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) z) (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1)‖ ≤ M₂) :
    eLpNorm (fun z => (fderiv ℝ (fun y => (fderiv ℝ (fun w => u (Φ w)) y) (EuclideanSpace.single i 1)) z) (EuclideanSpace.single j 1)) ⊤ (volume.restrict Φ.source)
      ≤ eLpNorm (fun z => (M ^ 2 + M₂) * ((∑ l, ‖(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)‖)
          + ∑ l, ∑ m, ‖(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)‖)) ⊤ (volume.restrict Φ.source) := by
  apply eLpNorm_mono_ae (by fun_prop)
  filter_upwards [ae_restrict_mem Φ.open_source.measurableSet] with z hz
  have hf : ‖(fderiv ℝ (fun y => (fderiv ℝ (fun w => u (Φ w)) y) (EuclideanSpace.single i 1)) z) (EuclideanSpace.single j 1)‖
      = |(fderiv ℝ (fun y => (fderiv ℝ (fun w => u (Φ w)) y) (EuclideanSpace.single i 1)) z) (EuclideanSpace.single j 1)| :=
    Real.norm_eq_abs _
  have hg : ‖(M ^ 2 + M₂) * ((∑ l, ‖(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)‖)
        + ∑ l, ∑ m, ‖(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)‖)‖
      = (M ^ 2 + M₂) * ((∑ l, ‖(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)‖)
        + ∑ l, ∑ m, ‖(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)‖) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hf, hg]
  calc |(fderiv ℝ (fun y => (fderiv ℝ (fun w => u (Φ w)) y) (EuclideanSpace.single i 1)) z) (EuclideanSpace.single j 1)|
      ≤ (M ^ 2 + M₂) * ((∑ l, |(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)|)
          + ∑ l, ∑ m, |(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)|) :=
        abs_iterDeriv_two_le_sum hu hΦ z i j (le_refl 1) hM0 hM20 (hMj z hz) (hMi z hz) (hM2 z hz)
    _ ≤ (M ^ 2 + M₂) * ((∑ l, ‖(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)‖)
          + ∑ l, ∑ m, ‖(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)‖) := by
        gcongr with l
        · exact le_of_eq (Real.norm_eq_abs _).symm
        · exact le_of_eq (Real.norm_eq_abs _).symm


/-- **二阶链式法则的坐标形式**（LaTeX `(eq:ch05-复合二阶)`）：

`D_ij(u∘Φ)(x) = Σ_{l,m} D_lm u(Φx)·∂_iΦ_l(x)·∂_jΦ_m(x) + Σ_l D_l u(Φx)·(D²Φ(x)(e_j)(e_i))_l` -/
theorem iterDeriv_two_comp_coord {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    (fderiv ℝ (fun y => (fderiv ℝ (fun w => u (Φ w)) y) (EuclideanSpace.single i 1)) x) (EuclideanSpace.single j 1)
      = (∑ l, ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)).ofLp l *
            ∑ m, ((fderiv ℝ Φ x) (EuclideanSpace.single j 1)).ofLp m *
              ((fderiv ℝ (fderiv ℝ u) (Φ x)) (EuclideanSpace.single m 1)) (EuclideanSpace.single l 1))
        + ∑ l, (((fderiv ℝ (fderiv ℝ Φ) x) (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1)).ofLp l *
              (fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1) := by
  rw [iterDeriv_two_comp hu hΦ x i j]
  congr 1
  · exact fderiv_fderiv_apply_eq_sum u (Φ x) _ _
  · exact fderiv_eq_sum_single u (Φ x) _


/-- **命题的 `k = 2` 光滑情形**：`u ∈ W^{2,p}(B) ∩ C^∞ ⟹ u∘Φ ∈ W^{2,p}(W)`。 -/
theorem MemWkpOn.comp_two_of_contDiff (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    (hΨ : ∀ y ∈ Φ.symm.source, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm y) y)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (humeas : Measurable u)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {C : ℝ≥0∞} (hCtop : C ≠ ⊤)
    (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ Φ.symm y).det| ≤ C)
    {M M₂ : ℝ} (hM0 : 0 ≤ M) (hM20 : 0 ≤ M₂)
    (hMi : ∀ z ∈ Φ.source, ∀ i, ‖(fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z) (EuclideanSpace.single i 1)‖ ≤ M)
    (hM2 : ∀ z ∈ Φ.source, ∀ i j, ‖((fderiv ℝ (fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) z) (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1)‖ ≤ M₂)
    (h : MemWkpOn p 2 Φ.target u) :
    MemWkpOn p 2 Φ.source (fun x => u (Φ x)) := by
  have hW : AEStronglyMeasurable (fun y => u (Φ y)) (volume.restrict Φ.source) :=
    (hu.continuous.comp hΦ.continuous).aestronglyMeasurable
  have hmeas1 : ∀ l, Measurable fun z => ENNReal.ofReal (|(fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1)| ^ p.toReal) := by
    intro l
    have hc : Continuous fun z => (fderiv ℝ u (Φ z)) (EuclideanSpace.single l 1) :=
      ((hu.continuous_fderiv (by simp)).comp hΦ.continuous).clm_apply continuous_const
    have hr : Continuous fun x : ℝ => ENNReal.ofReal (|x| ^ p.toReal) :=
      ENNReal.continuous_ofReal.comp (continuous_abs.rpow_const (fun _ => Or.inr ENNReal.toReal_nonneg))
    exact (hr.comp hc).measurable
  have hW1 : ∀ l, AEStronglyMeasurable (fun z => (fderiv ℝ u (Φ z)) ((fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z) (EuclideanSpace.single l 1))) (volume.restrict Φ.source) := by
    intro l
    exact (((hu.continuous_fderiv (by simp)).comp hΦ.continuous).clm_apply
      ((hΦ.continuous_fderiv (by simp)).clm_apply continuous_const)).aestronglyMeasurable
  have hmeas2 : ∀ l m, Measurable fun z => ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p.toReal) := by
    intro l m
    have hc : Continuous fun z => (fderiv ℝ (fderiv ℝ u) (Φ z) (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1) :=
      ((hu.fderiv_right (m := ↑(⊤ : ℕ∞)) (by simp)).continuous_fderiv (by simp)).comp hΦ.continuous
        |>.clm_apply continuous_const |>.clm_apply continuous_const
    have hr : Continuous fun x : ℝ => ENNReal.ofReal (|x| ^ p.toReal) :=
      ENNReal.continuous_ofReal.comp (continuous_abs.rpow_const (fun _ => Or.inr ENNReal.toReal_nonneg))
    exact (hr.comp hc).measurable
  have hu_mem : MemLp u p (volume.restrict Φ.target) := by
    obtain ⟨g, hg, hgm⟩ := h [] (by simp)
    rwa [show g = u from hg] at hgm
  intro is his
  match is, his with
  | [], _ => exact ⟨fun y => u (Φ y), rfl,
      memLp_comp Φ hΨ humeas hW hp0 hptop hC hCtop hu_mem⟩
  | [i], _ =>
      refine ⟨fun x => (fderiv ℝ u (Φ x)) ((fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (EuclideanSpace.single i 1)),
        ⟨fun y => u (Φ y), rfl, hasWeakDeriv_comp_of_contDiff hu hΦ i⟩, ?_⟩
      · -- MemLp of the first derivative
        refine memLp_of_lintegral_rpow_abs_lt_top (μ := volume.restrict Φ.source) hp0 hptop (hW1 i) ?_
        have hpt : ∀ z, (fderiv ℝ (fun y => u (Φ y)) z) (EuclideanSpace.single i 1)
            = (fderiv ℝ u (Φ z)) ((fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z) (EuclideanSpace.single i 1)) := by
          intro z
          exact fderiv_comp_apply u (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z _
            ((hu.differentiable (by simp)).differentiableAt) ((hΦ.differentiable (by simp)).differentiableAt)
        have hleft : ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ u (Φ z)) ((fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z) (EuclideanSpace.single i 1))| ^ p.toReal)
            = ∫⁻ z in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun y => u (Φ y)) z) (EuclideanSpace.single i 1)| ^ p.toReal) := by
          apply lintegral_congr
          intro z
          rw [hpt z]
        rw [hleft]
        refine (lintegral_comp_deriv_le Φ (fun z => (hΦ.differentiable (by simp)).differentiableAt) hΨ hu i
          (by simpa using ENNReal.toReal_mono hptop hp1) hC hM0 hmeas1 (fun z hz => hMi z hz i)).trans_lt ?_
        have hfin : ∀ l, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ u y) (EuclideanSpace.single l 1)| ^ p.toReal) < ⊤ :=
          fun l => lintegral_rpow_abs_lt_top hp0 hptop
            ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
            (MemWkpOn.memLp_fderiv_single hu (h.mono (by norm_num : 1 ≤ 2)) l)
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hCtop))
          (ENNReal.sum_lt_top.mpr (fun l _ => hfin l))
  | [i, j], _ =>
      refine ⟨iterDeriv (fun x => u (Φ x)) [i, j],
        hasWeakDerivMulti_iterDeriv (hu.comp hΦ) [i, j], ?_⟩
      refine memLp_of_lintegral_rpow_abs_lt_top (μ := volume.restrict Φ.source) hp0 hptop ?_ ?_
      · have hcomp : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun w => u (Φ w)) := hu.comp hΦ
        have hinner : ContDiff ℝ (↑(⊤ : ℕ∞))
            (fun y => (fderiv ℝ (fun w => u (Φ w)) y) (EuclideanSpace.single j 1)) :=
          (hcomp.fderiv_right (m := ↑(⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
        exact ((hinner.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
      · have hfun : iterDeriv (fun x => u (Φ x)) [i, j]
            = fun z => (fderiv ℝ (fun y => (fderiv ℝ (fun w => u (Φ w)) y) (EuclideanSpace.single j 1)) z) (EuclideanSpace.single i 1) := rfl
        rw [hfun]
        refine (lintegral_comp_deriv_two_le Φ hΦ hΨ hu j i
          (by simpa using ENNReal.toReal_mono hptop hp1) hC hM0 hM20
          (fun z hz => hMi z hz j) (fun z hz => hMi z hz i) (fun z hz => hM2 z hz j i) hmeas1 hmeas2).trans_lt ?_
        have hfin1 : ∀ l, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ u y) (EuclideanSpace.single l 1)| ^ p.toReal) < ⊤ :=
          fun l => lintegral_rpow_abs_lt_top hp0 hptop
            ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
            (MemWkpOn.memLp_fderiv_single hu (h.mono (by norm_num : 1 ≤ 2)) l)
        have hfin2 : ∀ l m, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1)| ^ p.toReal) < ⊤ :=
          fun l m => lintegral_rpow_abs_lt_top hp0 hptop
            (((hu.fderiv_right (m := ↑(⊤ : ℕ∞)) (by simp)).continuous_fderiv (by simp)).clm_apply continuous_const |>.clm_apply continuous_const).aestronglyMeasurable
            (MemWkpOn.memLp_fderiv_two hu h l m)
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hCtop))
          (ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr (fun l _ => hfin1 l),
            ENNReal.sum_lt_top.mpr (fun l _ => ENNReal.sum_lt_top.mpr (fun m _ => hfin2 l m))⟩)
  | _ :: _ :: _ :: _, his => simp at his


end LeanProject.PDE
