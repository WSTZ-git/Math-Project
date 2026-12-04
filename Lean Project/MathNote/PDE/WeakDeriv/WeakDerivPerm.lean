import MathNote.PDE.WeakDeriv.Ch05Def
import MathNote.PDE.WeakDeriv.MultiIndex
import MathNote.PDE.WeakDeriv.WeakDerivProps

/-!
# `theorem:ch05-弱导数性质` (1)：弱偏导数的可交换性（多指标置换不变性）

对应 LaTeX：`Chapter-05/section-02.tex:707`，`\label{theorem:ch05-弱导数性质-1}`：

> `D^α u ∈ W^{k-|α|,p}(U)`，且对一切 `|α|+|β| ≤ k` 的多重指标，
> `D^β(D^α u) = D^α(D^β u) = D^{α+β}u`。

## 缺口与本文的补法

库中多指标用**方向列表**编码：`D^{[i₁,…,i_k]}` 表示先对 `i_k` 求导、再逐层向外到 `i₁`
（`iterDeriv u (i :: is) = ∂ᵢ(D^{is}u)`，首元最外层）。因此

* `HasWeakDerivMulti.append_right`（`WeakDerivProps.lean`）给出的是
  「`D^α u = v`、`D^β v = g` ⟹ `D^{β ++ α}u = g`」，即列表 `β ++ α`；
* LaTeX 的 `α+β` 是**多指标的逐分量相加**，对列表而言只在**置换**意义下相等。

原文的证明（同一处）是：对检验函数 `φ` 用分部积分，
`∫ D^α u D^β φ = (-1)^{|β|} ∫ u D^{α+β}φ = ⋯`，其中用到光滑函数的高阶偏导**可交换**。
所以补法分两步：

1. **光滑情形**（`iterDeriv_append_comm`）：`φ` 光滑时
   `iterDeriv φ (α ++ β) = iterDeriv φ (β ++ α)`。
   核心是 Clairaut 定理（`iterDeriv_pair_swap`：`∂ᵢ∂ⱼφ = ∂ⱼ∂ᵢφ`，
   由 Mathlib 的 `IsSymmSndFDerivAt` 得到），再归纳到一般列表
   （`iterDeriv_cons_iter_comm`：单方向导算子与任意阶导算子交换）。
2. **弱导数情形**：把置换搬到 `HasWeakDerivByParts`（即 LaTeX 对弱导数的**定义**：
   积分恒等式）上，得到 `HasWeakDerivByParts.comm`：
   积分恒等式对多指标的列表置换不变；再与复合律 `HasWeakDerivByParts.append`
   组合，即得弱意义下的 `D^β(D^α u) = D^α(D^β u) = D^{α+β}u`
   （`HasWeakDerivMulti.append_comm_byParts`）。

## 为什么停在积分恒等式（如实记录）

`HasWeakDerivMulti` 是**迭代**形式的存在性断言，它比「一次分部积分的积分恒等式」
严格更强：由 `[i,j]` 的积分恒等式**推不出** `∂_j u` 本身是函数（分布 `δ(x_j)` 型
零测奇性在 `∂_j` 方向上不可见）。因此「把积分恒等式搬回迭代形式」需要
「弱导数存在性的表示定理」，本库没有。LaTeX 的弱导数定义本身就是积分恒等式，
所以 `HasWeakDerivByParts` 上的置换不变性**正是**原文 (1) 的陈述内容；
迭代形式的那一半留给未来的表示定理（见 `Status.lean` 中「弱导数 Clairaut」条目）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、光滑情形的置换不变性 -/

/-- **迭代导数的拼接**：`D^{α ++ β}u = D^{α}(D^{β}u)`。

（`TimeCalculus/BetterSpaceMapZeroTrace.lean` 有同名结论 `iterDeriv_append`；
本文件不 import 该模块以免引入重依赖，故另立一条。） -/
theorem iterDeriv_append_eq (u : EuclideanSpace ℝ (Fin n) → ℝ) (α β : MultiIndex n) :
    iterDeriv u (α ++ β) = iterDeriv (iterDeriv u β) α := by
  induction α with
  | nil => rfl
  | cons i α ih =>
      rw [List.cons_append, iterDeriv_cons, iterDeriv_cons, ih]

/-- 坐标方向导数的求值映射 `L ↦ L(eᵢ)`（连续线性）。 -/
theorem iterDeriv_cons_eq (u : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n) (is : MultiIndex n) :
    iterDeriv u (i :: is) = iterDeriv (iterDeriv u is) [i] :=
  iterDeriv_append_eq u [i] is

noncomputable def evalCLM (j : Fin n) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)

theorem evalCLM_apply (j : Fin n) (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    evalCLM j f = f (EuclideanSpace.single j 1) :=
  ContinuousLinearMap.apply_apply _ _

/-- `fderiv` 与求值映射的复合的导数：`∂ᵢ(∂ⱼu)(x) = (D²u(x)·eᵢ)(eⱼ)`。 -/
theorem fderiv_iterDeriv_single {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (iterDeriv u [j]) x
      = (evalCLM j).comp (fderiv ℝ (fderiv ℝ u) x) := by
  have h2 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ u) := hu.fderiv_right (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x := (h2.differentiable (by simp)) x
  have h1 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x := hd.hasFDerivAt
  have hcomp := (evalCLM j).comp_hasFDerivAt h1
  have hfin : fderiv ℝ (fun y => evalCLM j (fderiv ℝ u y)) x
      = (evalCLM j).comp (fderiv ℝ (fderiv ℝ u) x) := hcomp.fderiv
  have hfun : iterDeriv u [j] = fun y => evalCLM j (fderiv ℝ u y) := by
    funext y
    rw [iterDeriv_cons, iterDeriv_nil, evalCLM_apply]
  rw [hfun]
  exact hfin

/-- **Clairaut 定理**（光滑函数的二阶混合偏导可交换）：
`∂ᵢ∂ⱼφ = ∂ⱼ∂ᵢφ`。

由 Mathlib 的 `IsSymmSndFDerivAt`（二阶导作为双线性映射对称）得到。 -/
theorem iterDeriv_pair_swap {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (i j : Fin n) :
    iterDeriv u [i, j] = iterDeriv u [j, i] := by
  funext x
  have hsym : IsSymmSndFDerivAt ℝ u x := (hu.contDiffAt).isSymmSndFDerivAt (by simp)
  show (fderiv ℝ (iterDeriv u [j]) x) (EuclideanSpace.single i 1)
      = (fderiv ℝ (iterDeriv u [i]) x) (EuclideanSpace.single j 1)
  rw [fderiv_iterDeriv_single hu j x, fderiv_iterDeriv_single hu i x]
  simp only [ContinuousLinearMap.comp_apply, evalCLM_apply]
  exact hsym.eq (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- **单方向导数与任意阶导数交换**：`∂ᵢ(D^β w) = D^β(∂ᵢ w)`（`w` 光滑）。

对 `β` 归纳，关键一步是 Clairaut（`iterDeriv_pair_swap`）。 -/
theorem iterDeriv_cons_iter_comm (i : Fin n) (β : MultiIndex n)
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) :
    iterDeriv (iterDeriv w β) [i] = iterDeriv (iterDeriv w [i]) β := by
  induction β generalizing w with
  | nil => rfl
  | cons j β ih =>
      -- `D^{j::β}w = ∂ⱼ(D^β w)`，`D^{i::β}(∂ᵢw) = ∂ⱼ(D^β(∂ᵢw))`
      rw [iterDeriv_cons_eq w j β, iterDeriv_cons_eq (iterDeriv w [i]) j β]
      -- Clairaut：`∂ᵢ∂ⱼ(D^βw) = ∂ⱼ∂ᵢ(D^βw)`
      have hcl : iterDeriv (iterDeriv (iterDeriv w β) [j]) [i]
          = iterDeriv (iterDeriv (iterDeriv w β) [i]) [j] :=
        iterDeriv_pair_swap (contDiff_iterDeriv hw β) i j
      rw [hcl]
      -- 归纳假设：`∂ᵢ(D^βw) = D^β(∂ᵢw)`
      rw [ih w hw]

/-- **高阶偏导的置换不变性（辅助形式）**：
`D^α(D^β w) = D^β(D^α w)`（`w` 光滑）。

对 `β` 归纳；单步用 `iterDeriv_cons_iter_comm`（把 `D^{i::β'}` 拆成 `∂ᵢ∘D^{β'}`）。 -/
theorem iterDeriv_comm_aux (α : MultiIndex n) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (β : MultiIndex n) :
    iterDeriv (iterDeriv w β) α = iterDeriv (iterDeriv w α) β := by
  induction β with
  | nil => rfl
  | cons i β ih =>
      -- `D^{i::β}w = ∂ᵢ(D^β w)`
      rw [iterDeriv_cons_eq w i β]
      -- `D^α(∂ᵢ(D^β w)) = ∂ᵢ(D^α(D^β w))`
      rw [← iterDeriv_cons_iter_comm i α (iterDeriv w β) (contDiff_iterDeriv hw β)]
      -- 对 `D^β` 用归纳假设
      rw [ih]
      -- 收尾
      rw [iterDeriv_cons_eq (iterDeriv w α) i β]

/-- **光滑函数高阶偏导的置换不变性**（`theorem:ch05-弱导数性质-1` 的第一步）：
对光滑 `φ` 与任意 `α, β`，`D^{α ++ β}φ = D^{β ++ α}φ`。

这就是原文证明中「`D^α(D^β φ) = D^{α+β}φ = D^β(D^α φ)`」一句的形式化。 -/
theorem iterDeriv_append_comm {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (α β : MultiIndex n) :
    iterDeriv φ (α ++ β) = iterDeriv φ (β ++ α) := by
  rw [iterDeriv_append_eq φ α β, iterDeriv_append_eq φ β α]
  exact iterDeriv_comm_aux α hφ β

/-! ## 二、弱导数（积分恒等式形式）的置换不变性 -/

/-- **积分恒等式对列表置换不变**：
若 `HasWeakDerivByParts u g (α ++ β) Ω`，则 `HasWeakDerivByParts u g (β ++ α) Ω`。

证明只用 `iterDeriv_append_comm`（光滑情形）与 `(·).reverse` 的拼接律：
`(α ++ β).reverse = β.reverse ++ α.reverse`。 -/
theorem HasWeakDerivByParts.comm {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {α β : MultiIndex n}
    (h : HasWeakDerivByParts u g (α ++ β) Ω) :
    HasWeakDerivByParts u g (β ++ α) Ω := by
  intro φ hφ _hc _hsub
  have hfun : iterDeriv φ ((β ++ α).reverse) = iterDeriv φ ((α ++ β).reverse) := by
    rw [List.reverse_append, List.reverse_append]
    exact iterDeriv_append_comm hφ α.reverse β.reverse
  have hlen : (α ++ β).length = (β ++ α).length := by
    rw [List.length_append, List.length_append, Nat.add_comm]
  rw [hfun, ← hlen]
  exact h φ hφ _hc _hsub

/-- `HasWeakDerivByParts` 的复合律：`D^α u = v`、`D^β v = g` ⟹
`D^{β ++ α}u = g`（积分恒等式形式）。

这是弱导数版本的分部积分复合：对检验函数 `φ`，把 `hα` 用在
`ψ := D^{β.reverse}φ` 上，再用 `hβ`；两边的符号相乘。
注意结论的列表次序是 `β ++ α`（首元最外层），与 `HasWeakDerivMulti.append_right` 一致。 -/
theorem HasWeakDerivByParts.append {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v g : EuclideanSpace ℝ (Fin n) → ℝ} {α β : MultiIndex n}
    (hα : HasWeakDerivByParts u v α Ω) (hβ : HasWeakDerivByParts v g β Ω) :
    HasWeakDerivByParts u g (β ++ α) Ω := by
  intro φ hφ hc hsub
  -- 试验函数 `ψ := D^{β.reverse}φ` 仍是试验函数
  have hψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv φ β.reverse) := contDiff_iterDeriv hφ β.reverse
  have hψc : HasCompactSupport (iterDeriv φ β.reverse) := hasCompactSupport_iterDeriv hc β.reverse
  have hψs : tsupport (iterDeriv φ β.reverse) ⊆ Ω :=
    (tsupport_iterDeriv_subset' β.reverse).trans hsub
  calc ∫ x, u x * iterDeriv φ (β ++ α).reverse x
      = ∫ x, u x * iterDeriv (iterDeriv φ β.reverse) α.reverse x := by
          rw [List.reverse_append, iterDeriv_append_eq]
    _ = (-1 : ℝ) ^ α.length * ∫ x, v x * iterDeriv φ β.reverse x :=
        hα _ hψcd hψc hψs
    _ = (-1 : ℝ) ^ α.length * ((-1 : ℝ) ^ β.length * ∫ x, g x * φ x) := by
        rw [hβ φ hφ hc hsub]
    _ = (-1 : ℝ) ^ (β ++ α).length * ∫ x, g x * φ x := by
        rw [List.length_append, ← mul_assoc, ← pow_add, Nat.add_comm]

/-- **`theorem:ch05-弱导数性质-1`：`D^β(D^α u) = D^α(D^β u) = D^{α+β}u`（弱意义）**。

设 `D^α u = v`、`D^β v = g`（迭代弱导数，`HasWeakDerivMulti`）。则

* 迭代形式：`D^{β ++ α}u = g`（`HasWeakDerivMulti.append_right`，已存在于库中）；
* 积分恒等式形式：`D^{α ++ β}u = g`，即 `HasWeakDerivByParts u g (α ++ β) Ω`——
  这正是原文 `D^α(D^β u) = D^{α+β}u` 的内容（LaTeX 的 `α+β` 是可交换的多指标和，
  对应列表的置换类）。

证明：`append_right` 给 `D^{β++α}u = g`，再由 `integral_byParts` 转成积分恒等式，
最后用 `HasWeakDerivByParts.comm` 把列表置换到 `α ++ β`。 -/
theorem HasWeakDerivMulti.append_comm_byParts {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v g : EuclideanSpace ℝ (Fin n) → ℝ} {α β : MultiIndex n}
    (hα : HasWeakDerivMulti u α v) (hβ : HasWeakDerivMulti v β g) :
    HasWeakDerivByParts u g (α ++ β) Ω := by
  have h : HasWeakDerivMulti u (β ++ α) g := HasWeakDerivMulti.append_right hα hβ
  exact HasWeakDerivByParts.comm
    (extHasWeakDerivMultiOn.integral_byParts (β ++ α) g
      (extHasWeakDerivMultiOn.of_hasWeakDerivMulti h))

theorem MemWkpOn.byParts_append_comm {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p k Ω u) {α β : MultiIndex n} (hαβ : (α ++ β).length ≤ k) :
    ∃ g, HasWeakDerivMulti u (α ++ β) g ∧ HasWeakDerivByParts u g (β ++ α) Ω ∧
      MemLp g p (volume.restrict Ω) := by
  obtain ⟨g, hg, hLp⟩ := hu (α ++ β) hαβ
  exact ⟨g, hg, HasWeakDerivByParts.comm (extHasWeakDerivMultiOn.integral_byParts
    (α ++ β) g (extHasWeakDerivMultiOn.of_hasWeakDerivMulti hg)), hLp⟩

end LeanProject.PDE
