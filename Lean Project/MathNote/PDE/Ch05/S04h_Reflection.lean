import MathNote.PDE.Ch05.S04e_ExtTheorem

/-!
# 第 5 章 §4 `lemma:ch05-高阶反射` 的系数唯一性（笔记 L1941–1991）

对应 LaTeX：`contents/Chapter-05/section-04.tex` L1950–1954：
存在**唯一**的一组常数 `c_1, …, c_{k+1}`，使
`∑_{j=1}^{k+1} c_j (-1/j)^m = 1`（`m = 0,1,…,k`）。

存在性已在 `Extension/Extension.lean` 的 `ext_exists_reflectCoeff_neg` 中证出
（Vandermonde 方程组）；本文件补**唯一性**（笔记 Step 1 的后半句）。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- **高阶反射系数的唯一性**（笔记 L1950–1954）：

存在唯一的 `c : Fin (m+1) → ℝ`，使对一切 `l ≤ m`，
`∑_j c_j · (-(j+1)⁻¹)^l = 1`。

证明：系数矩阵 `A_{l,j} = (-(j+1)⁻¹)^l` 是 Vandermonde 矩阵的转置，
节点 `-(j+1)⁻¹`（`j = 0,…,m`）两两不同，故 `det A ≠ 0`，线性方程组
`A c = 1` 的解唯一。 -/
theorem ext_existsUnique_reflectCoeff_neg (m : ℕ) :
    ∃! c : Fin (m + 1) → ℝ,
      ∀ l : ℕ, l ≤ m → ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1 := by
  classical
  obtain ⟨c, hc⟩ := ext_exists_reflectCoeff_neg m
  refine ⟨c, hc, ?_⟩
  intro c' hc'
  set v : Fin (m + 1) → ℝ := fun j => -(((j : ℝ) + 1)⁻¹) with hv
  have hvinj : Function.Injective v := by
    intro i j hij
    simp only [hv] at hij
    have h1 : ((i : ℝ) + 1)⁻¹ = ((j : ℝ) + 1)⁻¹ := neg_injective hij
    have h2 : (i : ℝ) + 1 = (j : ℝ) + 1 := inv_inj.mp h1
    have h3 : (i : ℝ) = (j : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h3)
  set A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.transpose (Matrix.vandermonde v)
    with hA
  have hdet : A.det ≠ 0 := by
    rw [hA, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hvinj
  have hmv : A.mulVec c = A.mulVec c' := by
    funext l
    have hl : (l : ℕ) ≤ m := by simpa using l.isLt
    have h1 : (A.mulVec c) l = 1 := by
      rw [show (A.mulVec c) l = ∑ j : Fin (m + 1), c j * v j ^ (l : ℕ) from ?_]
      · exact hc (l : ℕ) hl
      · simp only [hA, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.vandermonde_apply, hv]
        exact Finset.sum_congr rfl (fun j _ => by ring)
    have h2 : (A.mulVec c') l = 1 := by
      rw [show (A.mulVec c') l = ∑ j : Fin (m + 1), c' j * v j ^ (l : ℕ) from ?_]
      · exact hc' (l : ℕ) hl
      · simp only [hA, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.vandermonde_apply, hv]
        exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h1, h2]
  exact Matrix.mulVec_injective_of_det_ne_zero hdet hmv.symm

end LeanProject.PDE
