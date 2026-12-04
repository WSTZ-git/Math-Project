import Mathlib

/-!
# C^k 微分同胚下复合函数的导数

对应 LaTeX 笔记：

* 文件：`LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/Chapter-05/section-03.tex`
* 命题：`proposition:ch05-复合Wkp`（第 1791 行起）
* 依赖：`theorem:向量求导基本性质`、`theorem:ch05-直到边界光滑的函数整体逼近定理`、
  `theorem:ch05-WkpBanach`、`proposition:凸性不等式`

## 本文件证明了什么

光滑（`C^k`）情形的**链式法则**，即 LaTeX 中的 (eq:ch05-复合一阶) 及其抽象形式。
这是整个命题中唯一能完全落地的部分：它只依赖 Fréchet 导数与 `ContDiff` 的复合封闭性。

## 本文件不能证明什么（mathlib 缺口）

命题的 `W^{k,p}` 部分无法在现有 mathlib 中陈述，原因如下：

1. **没有 `W^{k,p}(Ω)`**。`Mathlib/Analysis/Distribution/Sobolev.lean` 定义的是
   `TemperedDistribution.MemSobolev`，即 Fourier 侧的 Bessel potential 空间，
   只在 `ℝⁿ` 整体上、且主要针对 `p = 2`。本命题需要一般有界开集上的
   `W^{k,p}`（弱导数意义）。
2. **没有弱导数对象**。Lean 里没有 `D^α u` 作为独立定义可供陈述
   “D^α(u∘Φ) 几乎处处等于……”。
3. **没有稠密性**。需要 `C^∞(B̄)` 在 `W^{k,p}(B)` 中稠密（LaTeX Step 6）。
4. **没有 `W^{k,p}` 的完备性/Banach 结构**（LaTeX Step 6 用来取极限）。
5. **变量替换公式**已有部分支持（`MeasureTheory.integral_comp_mul_deriv` 等），
   但需要与弱导数链式法则配合，仍缺上层封装。

结论：完整命题是一个需要先自行构建 Sobolev 空间理论（弱导数、稠密性、完备性）
的中长期工程，不是单个引理。本文件给出可证部分 + 后续路线。
-/

namespace LeanProject.PDE

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### 一阶链式法则

LaTeX 中的 (eq:ch05-复合一阶)：

`D_i(u∘Φ)(x) = Σ_l (D_l u)(Φ x) · D_i Φ_l(x)`

在无坐标的形式下，即 `fderiv ℝ (u ∘ Φ) x = (fderiv ℝ u (Φ x)).comp (fderiv ℝ Φ x)`。
-/

/-- 复合函数的 Fréchet 导数等于导数的复合。 -/
theorem fderiv_comp_of_differentiableAt (u : E → ℝ) (Φ : E → E) (x : E)
    (hu : DifferentiableAt ℝ u (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) :
    fderiv ℝ (u ∘ Φ) x = (fderiv ℝ u (Φ x)).comp (fderiv ℝ Φ x) := by
  have h := (hu.hasFDerivAt.comp x hΦ.hasFDerivAt).fderiv
  simpa using h

/-- 逐点形式：全微分作用在方向 `v` 上，等于先走 `dΦ v` 再取 `du`。

这就是 (eq:ch05-复合一阶) 的无坐标写法（坐标形式把那两个线性映射展开成矩阵乘法）。 -/
theorem fderiv_comp_apply (u : E → ℝ) (Φ : E → E) (x v : E)
    (hu : DifferentiableAt ℝ u (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) :
    fderiv ℝ (u ∘ Φ) x v = fderiv ℝ u (Φ x) (fderiv ℝ Φ x v) := by
  rw [fderiv_comp_of_differentiableAt u Φ x hu hΦ]
  simp

/-- `C^n` 函数复合仍为 `C^n`：对应命题中 “`u ∈ C^k`，`Φ ∈ C^k` 则 `u∘Φ ∈ C^k`”。 -/
theorem contDiff_comp_of_contDiff (u : E → ℝ) (Φ : E → E) {n : ℕ∞}
    (hu : ContDiff ℝ n u) (hΦ : ContDiff ℝ n Φ) :
    ContDiff ℝ n (u ∘ Φ) :=
  hu.comp hΦ

/-! ### 二阶公式（已陈述，未证）

LaTeX 中的 (eq:ch05-复合二阶)：

`D_ij(u∘Φ)(x) = Σ_{l,m} (D_lm u)(Φ x) D_iΦ_l(x) D_jΦ_m(x) + Σ_l (D_l u)(Φ x) D_ijΦ_l(x)`

要在 Lean 里陈述它，需要 `iteratedFDeriv ℝ 2` 与多线性映射的求值 API，
并把坐标 `D_i` 展开成 `fderiv` 沿基向量的取值。这一步是可做的，但比一阶长得多，
故留作后续。

路线：先证 `iteratedFDeriv ℝ 2 (u ∘ Φ) x = ...`（`iteratedFDeriv.comp` 的展开），
再取坐标投影得到上式。
-/

/-! ### 命题的完整陈述（暂时无法给出）

下面是目标陈述的“伪代码”，保留在此以标明缺口：

```text
theorem composition_Wkp
    {n k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {W B : Set (EuclideanSpace ℝ (Fin n))}
    (hW : IsOpen W) (hB : IsOpen B) (hWb : Bornology.IsBounded W) (hBb : Bornology.IsBounded B)
    (hΦ : ContDiffOn ℝ k Φ W) (hΨ : ContDiffOn ℝ k Ψ B)
    (hleft : ∀ x ∈ W, Ψ (Φ x) = x) (hright : ∀ y ∈ B, Φ (Ψ y) = y)
    (hM : ∀ α, 1 ≤ Finset.card α → ... ≤ M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp k p B u) :
    MemWkp k p W (u ∘ Φ) ∧ ‖u ∘ Φ‖_{W^{k,p}(W)} ≤ C n k p M * ‖u‖_{W^{k,p}(B)}
```

其中 `MemWkp`、`‖·‖_{W^{k,p}}`、`D^α` 在 mathlib 中均不存在。补齐它们需要：

1. 弱导数：`HasWeakDeriv α u g`（对偶定义或分布导数定义）
2. `W^{k,p}`：所有 `|α| ≤ k` 的弱导数都属于 `Lp` 的函数类
3. 完备性（Banach）
4. `C^∞(B̄)` 在 `W^{k,p}(B)` 中稠密
5. 变量替换公式与 `Lp` 复合估计
6. 组合学：多重指标展开式的系数递推 (eq:ch05-系数递推)
-/


/-- **复合导数逐点估计（算子范数形式）**：

`|D_i(u∘Φ)(x)| ≤ ‖Du(Φ x)‖ · ‖DΦ(x) e_i‖`

这是 Step 4 的 `|α| = 1` 情形，不需要坐标展开。 -/
theorem abs_fderiv_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (Φ : E → E) (x : E) (v : E)
    (hu : DifferentiableAt ℝ u (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) :
    |(fderiv ℝ (fun x => u (Φ x)) x) v|
      ≤ ‖fderiv ℝ u (Φ x)‖ * ‖(fderiv ℝ Φ x) v‖ := by
  change |(fderiv ℝ (u ∘ Φ) x) v| ≤ ‖fderiv ℝ u (Φ x)‖ * ‖(fderiv ℝ Φ x) v‖
  rw [fderiv_comp_apply u Φ x v hu hΦ]
  exact ContinuousLinearMap.le_opNorm _ _

/-- **算子范数被各方向取值之和控制**：`‖L‖ ≤ Σ_l |L e_l|`。

这是把 `‖Du‖` 的估计转成各偏导数估计的桥梁（k = 1 的 Lᵖ 估计需要）。 -/
theorem norm_clm_le_sum_apply_single (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ l, |L (EuclideanSpace.single l 1)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_
  intro w
  have hw : w = ∑ l, w.ofLp l • EuclideanSpace.single l 1 := by
    simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w |>.symm
  have key : L w = ∑ l, w.ofLp l * L (EuclideanSpace.single l 1) := by
    conv_lhs => rw [hw]
    rw [map_sum]
    simp [ContinuousLinearMap.map_smul, smul_eq_mul]
  rw [key]
  calc |∑ l, w.ofLp l * L (EuclideanSpace.single l 1)|
      ≤ ∑ l, |w.ofLp l * L (EuclideanSpace.single l 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, ‖w‖ * |L (EuclideanSpace.single l 1)| := by
        apply Finset.sum_le_sum
        intro l _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa using PiLp.norm_apply_le (x := w) (i := l)) (abs_nonneg _)
    _ = ‖w‖ * ∑ l, |L (EuclideanSpace.single l 1)| := by rw [Finset.mul_sum]
    _ = (∑ l, |L (EuclideanSpace.single l 1)|) * ‖w‖ := by rw [mul_comm]


/-- **一阶复合导数的逐点估计**：`|D_i(u∘Φ)(x)| ≤ ‖DΦ(x)e_i‖ · Σ_l |D_l u(Φ x)|`。

这是 Step 4 的 `|α| = 1` 情形，为 Step 5 的 `Lᵖ` 估计做准备。 -/
theorem abs_fderiv_comp_single_le {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (hu : DifferentiableAt ℝ u (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) :
    |(fderiv ℝ (fun x => u (Φ x)) x) (EuclideanSpace.single i 1)|
      ≤ ‖(fderiv ℝ Φ x) (EuclideanSpace.single i 1)‖
        * ∑ l, |(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)| := by
  calc |(fderiv ℝ (fun x => u (Φ x)) x) (EuclideanSpace.single i 1)|
      ≤ ‖fderiv ℝ u (Φ x)‖ * ‖(fderiv ℝ Φ x) (EuclideanSpace.single i 1)‖ :=
        abs_fderiv_comp_le u Φ x _ hu hΦ
    _ ≤ (∑ l, |(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)|)
          * ‖(fderiv ℝ Φ x) (EuclideanSpace.single i 1)‖ := by
        gcongr
        exact norm_clm_le_sum_apply_single (fderiv ℝ u (Φ x))
    _ = ‖(fderiv ℝ Φ x) (EuclideanSpace.single i 1)‖
          * ∑ l, |(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)| := by ring



/-- **算子范数被各方向像的范数之和控制（任意赋值空间）**：`‖L‖ ≤ Σ_l ‖L e_l‖`。 -/
theorem norm_clm_le_sum_norm_apply_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F) :
    ‖L‖ ≤ ∑ l, ‖L (EuclideanSpace.single l 1)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
  intro w
  have hw : w = ∑ l, w.ofLp l • EuclideanSpace.single l 1 := by
    simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w |>.symm
  have key : L w = ∑ l, w.ofLp l • L (EuclideanSpace.single l 1) := by
    conv_lhs => rw [hw]
    rw [map_sum]
    simp
  rw [key]
  calc ‖∑ l, w.ofLp l • L (EuclideanSpace.single l 1)‖
      ≤ ∑ l, ‖w.ofLp l • L (EuclideanSpace.single l 1)‖ := norm_sum_le _ _
    _ = ∑ l, |w.ofLp l| * ‖L (EuclideanSpace.single l 1)‖ := by
        apply Finset.sum_congr rfl
        intro l _
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ l, ‖w‖ * ‖L (EuclideanSpace.single l 1)‖ := by
        apply Finset.sum_le_sum
        intro l _
        gcongr
        simpa using PiLp.norm_apply_le (x := w) (i := l)
    _ = ‖w‖ * ∑ l, ‖L (EuclideanSpace.single l 1)‖ := by rw [Finset.mul_sum]
    _ = (∑ l, ‖L (EuclideanSpace.single l 1)‖) * ‖w‖ := by rw [mul_comm]


/-- **CLM 的基展开（任意赋值空间）**：`L v = Σ_l v_l • L e_l`。 -/
theorem clm_apply_eq_sum_single_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (v : EuclideanSpace ℝ (Fin n)) :
    L v = ∑ l, v.ofLp l • L (EuclideanSpace.single l 1) := by
  have hv : v = ∑ l, v.ofLp l • EuclideanSpace.single l 1 := by
    simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
  conv_lhs => rw [hv]
  rw [map_sum]
  simp

/-- CLM 的基展开（实值）。 -/
theorem clm_apply_eq_sum_single (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    L v = ∑ l, v.ofLp l * L (EuclideanSpace.single l 1) := by
  simpa [smul_eq_mul] using clm_apply_eq_sum_single_smul L v

/-- Fréchet 导数的基展开。 -/
theorem fderiv_eq_sum_single (u : EuclideanSpace ℝ (Fin n) → ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ u x) v = ∑ l, v.ofLp l * (fderiv ℝ u x) (EuclideanSpace.single l 1) :=
  clm_apply_eq_sum_single (fderiv ℝ u x) v

/-- 二阶导数的双线性基展开。 -/
theorem fderiv_fderiv_apply_eq_sum (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin n)) :
    ((fderiv ℝ (fderiv ℝ u) x) v) w
      = ∑ l, w.ofLp l * ∑ m, v.ofLp m
          * ((fderiv ℝ (fderiv ℝ u) x) (EuclideanSpace.single m 1)) (EuclideanSpace.single l 1) := by
  rw [clm_apply_eq_sum_single ((fderiv ℝ (fderiv ℝ u) x) v) w]
  congr 1
  funext l
  congr 1
  have h := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L (EuclideanSpace.single l 1))
    (clm_apply_eq_sum_single_smul (fderiv ℝ (fderiv ℝ u) x) v)
  simpa [map_sum, ContinuousLinearMap.smul_apply, smul_eq_mul] using h


end LeanProject.PDE
