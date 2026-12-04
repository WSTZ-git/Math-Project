import Mathlib
import MathNote.PDE.Approximation.SecondOrder

/-!
# 高阶链式法则（Faà di Bruno，M4 Step 2）

对应 LaTeX：`Chapter-05/section-03.tex` 的 `(eq:ch05-复合显式)` 与 Step 2。

本文件开始 Step 2 的结构化：
`D^α(u∘Φ)(x)` 是有限个「项」的和，每项形如
`c · D^β u(Φx) · ∏_j D^{γ_j}Φ_{l_j}(x)`。

目前完成：
* `CompTerm` 结构与求值
* `|α| = 1` 的展开（`iterDeriv_one_comp`）

后续：对 `|α|` 归纳，每步用 `fderiv_finset_prod` 与链式法则把每项求导并展开。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- 复合函数导数展开中的一项：

`D^β u(Φx) · ∏_{(γ,l)} D^{γ}Φ_l(x)` -/
structure CompTerm (n : ℕ) where
  /-- 作用于 `u` 的多指标 -/
  beta : MultiIndex n
  /-- 作用于 `Φ` 各分量的多指标列表 -/
  gammas : List (MultiIndex n × Fin n)

/-- 项在点 `x` 的取值。 -/
noncomputable def CompTerm.eval (t : CompTerm n)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  iterDeriv u t.beta (Φ x)
    * (t.gammas.map (fun p => iterDeriv (fun y => Φ y p.2) p.1 x)).prod

/-- **`|α| = 1` 的展开**：`D_i(u∘Φ)(x) = Σ_l D_l u(Φx) · (DΦ(x)e_i)_l`。

LaTeX `(eq:ch05-复合一阶)` 的坐标形式。 -/
theorem iterDeriv_one_comp {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    iterDeriv (fun y => u (Φ y)) [i] x
      = ∑ l, iterDeriv u [l] (Φ x) * (fderiv ℝ Φ x (EuclideanSpace.single i 1)).ofLp l := by
  simp only [iterDeriv]
  show (fderiv ℝ (u ∘ Φ) x) (EuclideanSpace.single i 1) = _
  rw [fderiv_comp_of_differentiableAt u Φ x ((hu.differentiable (by simp)).differentiableAt)
    ((hΦ.differentiable (by simp)).differentiableAt), ContinuousLinearMap.comp_apply]
  rw [fderiv_eq_sum_single u (Φ x)]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- **链式法则（迭代导数形式）**：`D_i(D^β u ∘ Φ)(x) = Σ_l D^{β+e_l}u(Φx) · ∂_iΦ_l(x)`。

这是 Step 2 归纳步中处理 `D^β u ∘ Φ` 因子的核心构件。 -/
theorem iterDeriv_comp_chain {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ)
    (β : MultiIndex n) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (fun y => iterDeriv u β (Φ y)) x) (EuclideanSpace.single i 1)
      = ∑ l, iterDeriv (iterDeriv u β) [l] (Φ x) * (fderiv ℝ Φ x (EuclideanSpace.single i 1)).ofLp l := by
  show (fderiv ℝ ((iterDeriv u β) ∘ Φ) x) (EuclideanSpace.single i 1) = _
  rw [fderiv_comp_of_differentiableAt (iterDeriv u β) Φ x
    ((contDiff_iterDeriv hu β).differentiable (by simp) |>.differentiableAt)
    ((hΦ.differentiable (by simp)).differentiableAt), ContinuousLinearMap.comp_apply]
  rw [fderiv_eq_sum_single (iterDeriv u β) (Φ x)]
  apply Finset.sum_congr rfl
  intro l _
  rw [show iterDeriv (iterDeriv u β) [l] (Φ x)
      = (fderiv ℝ (iterDeriv u β) (Φ x)) (EuclideanSpace.single l 1) from rfl]
  ring


/-- **分量导数的衔接**：`D_iΦ_l(x) = (DΦ(x)e_i)_l`。 -/
theorem iterDeriv_phi_single {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ)
    (x : EuclideanSpace ℝ (Fin n)) (i l : Fin n) :
    iterDeriv (fun y => Φ y l) [i] x = ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)).ofLp l := by
  simp only [iterDeriv]
  have h1 : (fun y => Φ y l)
      = (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin n) → ℝ) ∘ Φ := by
    funext y; rfl
  rw [h1, fderiv_comp_of_differentiableAt _ Φ x
    (ContinuousLinearMap.differentiableAt _) ((hΦ.differentiable (by simp)).differentiableAt)]
  rw [ContinuousLinearMap.fderiv]
  rfl


/-- 复合导数展开中的「好函数」：由 `D^β u ∘ Φ`、`D^γ Φ_l`、乘法和加法生成。 -/
inductive GoodFun (n : ℕ) where
  | one : GoodFun n
  | ucomp : MultiIndex n → GoodFun n
  | phi : MultiIndex n → Fin n → GoodFun n
  | mul : GoodFun n → GoodFun n → GoodFun n
  | add : GoodFun n → GoodFun n → GoodFun n

namespace GoodFun

/-- 好函数的求值。 -/
noncomputable def eval (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    GoodFun n → EuclideanSpace ℝ (Fin n) → ℝ
  | one => fun _ => 1
  | ucomp β => fun x => iterDeriv u β (Φ x)
  | phi γ l => fun x => iterDeriv (fun y => Φ y l) γ x
  | mul f g => fun x => eval u Φ f x * eval u Φ g x
  | add f g => fun x => eval u Φ f x + eval u Φ g x

/-- 一列好函数的和。 -/
noncomputable def evalList (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (fs : List (GoodFun n)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (fs.map (fun f => eval u Φ f x)).sum

/-- 求导后的好函数列表。 -/
noncomputable def deriv (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    GoodFun n → Fin n → List (GoodFun n)
  | one, _ => []
  | ucomp β, i => (List.finRange n).map (fun l => mul (ucomp (l :: β)) (phi [i] l))
  | phi γ l, i => [phi (i :: γ) l]
  | mul f g, i => ((deriv u Φ f i).map (fun h => mul h g)) ++ ((deriv u Φ g i).map (fun h => mul f h))
  | add f g, i => (deriv u Φ f i) ++ (deriv u Φ g i)

end GoodFun



theorem contDiff_phi_component {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ) (l : Fin n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => Φ y l) := by
  have h1 : (fun y => Φ y l) = (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin n) → ℝ) ∘ Φ := rfl
  rw [h1]
  exact (ContinuousLinearMap.contDiff _).comp hΦ

namespace GoodFun

theorem contDiff_eval {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ) :
    ∀ f : GoodFun n, ContDiff ℝ (↑(⊤ : ℕ∞)) (eval u Φ f)
  | one => contDiff_const
  | ucomp β => (contDiff_iterDeriv hu β).comp hΦ
  | phi γ l => contDiff_iterDeriv (contDiff_phi_component hΦ l) γ
  | mul f g => (contDiff_eval hu hΦ f).mul (contDiff_eval hu hΦ g)
  | add f g => (contDiff_eval hu hΦ f).add (contDiff_eval hu hΦ g)

end GoodFun


end LeanProject.PDE
