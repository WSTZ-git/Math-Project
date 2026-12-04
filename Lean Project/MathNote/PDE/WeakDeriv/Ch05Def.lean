import MathNote.PDE.WeakDeriv.WeakDerivOn
import MathNote.PDE.WeakDeriv.LocalDerivAppend

/-!
# `definition:ch05-弱偏导数`：笔记定义与库定义的对照

对应 LaTeX：`Chapter-05/section-02.tex:191`，`\label{definition:ch05-弱偏导数}`：
设 `U ⊆ ℝⁿ` 非空开、`u, v ∈ L¹_{loc}(U)`、`α` 多重指标。称 `v` 为 `u` 的 `α` 阶弱偏导数，
记 `D^α u = v`，只要对一切检验函数 `φ ∈ C_c^∞(U)` 都有
`∫_U u · D^α φ = (-1)^{|α|} ∫_U v · φ`。

## 与库定义的关系

* `|α| = 1`（`α = eᵢ`）时，「弱偏导数」就是库里的 `HasWeakDeriv u g i`
  （`WeakDeriv/WeakDeriv.lean`），逐字对应：试验函数换成 `φ`，`D^{eᵢ}φ = ∂ᵢφ`。
  这就是定理 `hasWeakDeriv_iff_byParts_one`：`HasWeakDeriv u g i` 与
  「`u`、`g` 局部可积，且对一切检验函数 `∫ u ∂ᵢφ = -∫ g φ`」等价。
  `WeakDeriv.lean` 中 `HasWeakDeriv` 的 docstring 已标上本 label。

* 一般多重指标 `α`：库里 `HasWeakDerivMulti` / `extHasWeakDerivMultiOn`
  （`WeakDeriv/Sobolev.lean`、`Extension/Extension.lean`）用**迭代**形式定义
  （逐方向依次取弱导数），而不是笔记的**一次分部积分**形式。
  定理 `extHasWeakDerivMultiOn.integral_byParts` 证明：迭代弱导数
  `D^{α}u = g` 蕴含笔记的积分恒等式。这是本文件的主要数学内容。

## 次序约定（如实记录）

库的 `iterDeriv φ is` 把 `is` 的**首元当作最外层**导数：
`iterDeriv φ [i, j] = ∂ᵢ∂ⱼφ`。而 `extHasWeakDerivMultiOn u is g Ω` 的首元是最外层**被求导**方向。
分部积分把「最外层被求导方向」与「最内层试验函数导数」配对，故两者相差一次反转。
本文件的 `HasWeakDerivByParts` 用 `iterDeriv φ is.reverse` 陈述，正是能直接配对的那个次序；
若改用 `iterDeriv φ is`，则需要光滑函数混合偏导可交换（经典 Clairaut 定理），本库未证，
故不作此声明。`|α| = 1` 时 `[i].reverse = [i]`，两种次序无差别
（`hasWeakDeriv_iff_byParts_one`）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 笔记形式的定义 -/

/-- **笔记 `\label{definition:ch05-弱偏导数}` 的积分恒等式（多指标、开集 `Ω` 版）**。

`HasWeakDerivByParts u g is Ω` 表示：对一切检验函数
`φ ∈ C_c^∞(Ω)`（即 `φ` 光滑、紧支撑、`tsupport φ ⊆ Ω`），
`∫ u · D^{is}φ = (-1)^{|is|} ∫ g · φ`，
其中 `D^{is}φ := iterDeriv φ is.reverse`（次序约定见文件头）。 -/
def HasWeakDerivByParts (u g : EuclideanSpace ℝ (Fin n) → ℝ) (is : MultiIndex n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω →
      ∫ x, u x * iterDeriv φ is.reverse x = (-1 : ℝ) ^ is.length * ∫ x, g x * φ x

/-! ## 2. 迭代导数的次序：`l ++ [i]` 的试验函数导数等于先对 `i` 求导再对 `l` 求导 -/

/-- **迭代导数的尾部拼接**：`iterDeriv φ (l ++ [i]) = iterDeriv (iterDeriv φ [i]) l`。

即「在列表末尾追加方向 `i`」与「先对 `i` 求导、再按 `l` 迭代求导」一致。
这是纯定义展开（`iterDeriv` 对列表首元递归），不需要混合偏导可交换。 -/
theorem iterDeriv_append_single {φ : EuclideanSpace ℝ (Fin n) → ℝ} (l : MultiIndex n)
    (i : Fin n) :
    iterDeriv φ (l ++ [i]) = iterDeriv (iterDeriv φ [i]) l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
      funext x
      show (fderiv ℝ (iterDeriv φ (l ++ [i])) x) (EuclideanSpace.single j 1)
        = (fderiv ℝ (iterDeriv (iterDeriv φ [i]) l) x) (EuclideanSpace.single j 1)
      rw [ih]

/-- 迭代导数的拓扑支撑落在原函数的拓扑支撑内。 -/
theorem tsupport_iterDeriv_subset' {φ : EuclideanSpace ℝ (Fin n) → ℝ} (t : MultiIndex n) :
    tsupport (iterDeriv φ t) ⊆ tsupport φ := by
  induction t with
  | nil => exact subset_rfl
  | cons i t ih =>
      rw [iterDeriv_cons]
      exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans ih

/-! ## 3. 主定理：迭代弱导数 ⟹ 笔记的积分恒等式 -/

set_option maxHeartbeats 1000000 in
/-- **`\label{definition:ch05-弱偏导数}`：迭代弱导数满足笔记的积分恒等式**。

设 `u` 在开集 `Ω` 上有各阶局部弱导数 `D^{is}u = g`（库的迭代形式
`extHasWeakDerivMultiOn u is g Ω`），则对一切 `φ ∈ C_c^∞(Ω)`，
`∫ u · D^{is}φ = (-1)^{|is|} ∫ g · φ`，其中 `D^{is}φ = iterDeriv φ is.reverse`。

证明：对 `is` 归纳。`is = i :: is'` 时链给出中间函数 `h = D^{is'}u` 与 `∂ᵢ h = g`；
把 `iterDeriv φ (i::is').reverse = iterDeriv φ (is'.reverse ++ [i])`
写成 `iterDeriv (∂ᵢφ) is'.reverse`（`iterDeriv_append_single`），
对 `h` 用归纳假设（试验函数取光滑紧支撑的 `∂ᵢφ`），再对 `∂ᵢh = g` 用一次
单方向弱导数恒等式，符号两次变号抵消。 -/
theorem extHasWeakDerivMultiOn.integral_byParts {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    ∀ (is : MultiIndex n) (g : EuclideanSpace ℝ (Fin n) → ℝ),
      extHasWeakDerivMultiOn u is g Ω → HasWeakDerivByParts u g is Ω := by
  intro is
  induction is with
  | nil =>
      intro g h φ _ _ _
      have hgu : g = u := h
      subst hgu
      simp
  | cons i is' ih =>
      intro g h φ hφ hc hsub
      obtain ⟨h', hh', hg'⟩ := h
      rw [List.reverse_cons, iterDeriv_append_single]
      -- 试验函数 `∂ᵢφ`
      have hψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv φ [i]) := contDiff_iterDeriv hφ [i]
      have hψc : HasCompactSupport (iterDeriv φ [i]) := hasCompactSupport_iterDeriv hc [i]
      have hψs : tsupport (iterDeriv φ [i]) ⊆ Ω :=
        (tsupport_iterDeriv_subset' [i]).trans hsub
      rw [ih h' hh' (iterDeriv φ [i]) hψcd hψc hψs]
      -- 单方向弱导数：`∫ ∂ᵢφ · h' = -∫ g φ`
      have hstep : ∫ x, h' x * iterDeriv φ [i] x = -∫ x, g x * φ x := by
        simpa only [iterDeriv_cons, iterDeriv_nil] using hg' φ hφ hc hsub
      rw [hstep]
      simp only [List.length_cons]
      rw [pow_succ]
      ring

/-! ## 4. `|α| = 1`：笔记定义与 `HasWeakDeriv` 的等价 -/

/-- **`\label{definition:ch05-弱偏导数}` 在 `|α| = 1` 时与 `HasWeakDeriv` 等价**。

笔记定义说：`u`、`g` 局部可积，且对一切 `φ ∈ C_c^∞(U)`，
`∫_U u · ∂ᵢφ = (-1)¹ ∫_U g · φ`。取 `U = ℝⁿ` 时这正是 `HasWeakDeriv u g i`
（`WeakDeriv/WeakDeriv.lean`，其中 `∂ᵢφ = (fderiv φ x) eᵢ`、`(-1)¹ = -1`）。 -/
theorem hasWeakDeriv_iff_byParts_one {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} :
    HasWeakDeriv u g i ↔
      LocallyIntegrable u volume ∧ LocallyIntegrable g volume ∧
        HasWeakDerivByParts u g [i] Set.univ := by
  constructor
  · rintro ⟨hu, hg, h⟩
    refine ⟨hu, hg, ?_⟩
    intro φ hφ hc _
    have h1 : ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = -∫ x, g x * φ x :=
      h φ hφ hc
    rw [show ∫ x, u x * iterDeriv φ ([i] : MultiIndex n).reverse x
          = ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) from rfl]
    rw [h1]
    simp
  · rintro ⟨hu, hg, h⟩
    refine ⟨hu, hg, ?_⟩
    intro φ hφ hc
    have h1 : ∫ x, u x * iterDeriv φ ([i] : MultiIndex n).reverse x
        = (-1 : ℝ) ^ ([i] : MultiIndex n).length * ∫ x, g x * φ x :=
      h φ hφ hc (Set.subset_univ _)
    rw [show ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
          = ∫ x, u x * iterDeriv φ ([i] : MultiIndex n).reverse x from rfl]
    rw [h1]
    simp

end LeanProject.PDE
