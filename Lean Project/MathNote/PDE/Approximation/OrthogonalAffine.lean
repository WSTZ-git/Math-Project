import MathNote.PDE.Approximation.Approximation

/-!
# 正交平移变换为等距双射（完整版）

对应 LaTeX：`Chapter-05/section-03.tex` 的
`lemma:正交平移变换为等距双射`（行 1055）：

> 设 `Q` 为 `n` 阶正交矩阵，`x₀ ∈ ℝⁿ`，`T(y) := x₀ + Qᵀ y`。
> 则 `T` 是 `ℝⁿ` 到自身的等距双射，其逆映射为 `T⁻¹(x) = Q(x - x₀)`；
> 并且 `T` 与 `T⁻¹` 都是 Lipschitz 映射，Lipschitz 常数均为 `1`；
> 此外 `T` 是 `ℝⁿ` 上的 `C^∞` 微分同胚。

`Approximation.orthogonalAffine_isometry` 只给出「等距 + 双射」，缺逆映射公式、
Lipschitz 常数与 `C^∞` 性。本文件补齐全部结论。

`Q` 用 `EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`
（线性等距自同构）编码「正交矩阵」；`Qᵀ` 对应 `Q.symm`。
-/

open scoped Topology

namespace LeanProject.PDE

variable {n : ℕ}

/-- **正交平移变换为等距双射**（完整版）。

`T y = Q y + x₀`，`T⁻¹ x = Q.symm (x - x₀)`；`T`、`T⁻¹` 都是等距、
Lipschitz 常数为 `1` 的 Lipschitz 映射，且都是 `C^∞` 的。 -/
theorem orthogonalAffine_isometry_full
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Isometry (fun y => Q y + x₀) ∧
    Function.Bijective (fun y => Q y + x₀) ∧
    Function.LeftInverse (fun x => Q.symm (x - x₀)) (fun y => Q y + x₀) ∧
    Function.RightInverse (fun x => Q.symm (x - x₀)) (fun y => Q y + x₀) ∧
    LipschitzWith 1 (fun y => Q y + x₀) ∧
    LipschitzWith 1 (fun x => Q.symm (x - x₀)) ∧
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => Q y + x₀) ∧
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => Q.symm (x - x₀)) := by
  have hiso : Isometry (fun y => Q y + x₀) :=
    (orthogonalAffine_isometry Q x₀).1
  have hbij : Function.Bijective (fun y => Q y + x₀) :=
    (orthogonalAffine_isometry Q x₀).2
  -- 逆映射的两条恒等式
  have hleft : Function.LeftInverse (fun x => Q.symm (x - x₀)) (fun y => Q y + x₀) := by
    intro y
    show Q.symm (Q y + x₀ - x₀) = y
    rw [add_sub_cancel_right, Q.symm_apply_apply]
  have hright : Function.RightInverse (fun x => Q.symm (x - x₀)) (fun y => Q y + x₀) := by
    intro x
    show Q (Q.symm (x - x₀)) + x₀ = x
    rw [Q.apply_symm_apply, sub_add_cancel]
  -- 逆映射也是等距（从而 Lipschitz 常数 1）
  have hiso' : Isometry (fun x => Q.symm (x - x₀)) := by
    rw [isometry_iff_dist_eq]
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : Q.symm (x - x₀) - Q.symm (y - x₀) = Q.symm (x - y) := by
      rw [← map_sub]
      congr 1
      abel
    rw [h1, Q.symm.norm_map]
  refine ⟨hiso, hbij, hleft, hright, ?_, ?_, ?_, ?_⟩
  · -- `T` 是 1-Lipschitz
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [isometry_iff_dist_eq.mp hiso]
    simp
  · refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [isometry_iff_dist_eq.mp hiso']
    simp
  · -- `T` 是 `C^∞`
    have hQ : ContDiff ℝ (↑(⊤ : ℕ∞))
        (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
      Q.toContinuousLinearEquiv.contDiff
    exact hQ.add contDiff_const
  · have hQ : ContDiff ℝ (↑(⊤ : ℕ∞))
        (Q.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
      Q.symm.toContinuousLinearEquiv.contDiff
    exact hQ.comp (contDiff_id.sub contDiff_const)

end LeanProject.PDE
