import Mathlib
import MathNote.PDE.Trace.GraphGaussGreen
import MathNote.PDE.Trace.Trace

/-!
# 图形上的向量测度与曲面 Gauss–Green 的向量测度形式（Evans §5.5）

`GraphGaussGreen.lean` 证明了图形区域 `U_f = {f (切向 x) < xₙ}` 上的散度定理，其边界项写成
**参数域**上的积分

$$\int_{\mathbb{R}^n}\Bigl(\sum_j V_j(y, fy)\,\partial_jf(y)-V_n(y,fy)\Bigr)\,dy .$$

本文件把这个边界项解释为 $\partial U_f$ 上的**向量测度** $\nu\sigma = (\nabla f,-1)\,\mathcal L^n$
的配对，从而得到曲面 Gauss–Green 的向量测度形式。要点：

* §1 图形参数化 `svmGraphMap`、未归一化法向 `svmNormal = (∇f,−1)`、Jacobi 因子
  `svmJacobi = ‖(∇f,−1)‖`（恒 `≥ 1`），以及 `∂U_f` 恰是图形（`svm_frontier_graphDomain`）；
* §2 法向量的分量公式与内积公式 `⟪V(y,fy), (∇f,−1)⟧`；
* §3 **主定理** `svmGraph_divergence_vectorMeasure`：图形区域散度定理的向量测度形式。

## 关于精确面积公式

Mathlib v4.36 没有 `C¹` 映射的 Hausdorff 面积公式，因此**不能**证明
$\sigma = \|(\nabla f,-1)\|\,\mathcal L^n$（即 Hausdorff 曲面测度等于 Jacobi 因子乘 Lebesgue）。
本文件不声称这条等式：它只使用参数域上的向量测度 `(∇f,−1) ℒⁿ`，而这一对象**不需要**面积公式
即可定义并证明散度定理。
-/

open MeasureTheory Measure
open scoped Topology ENNReal Pointwise RealInnerProductSpace Function

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## §1 图形参数化、未归一化法向与边界 -/

/-- 图形边界的参数化 `y ↦ (y, f y)`（即 `bndGraphMap (Fin.last n) f`）。 -/
noncomputable def svmGraphMap (f : bndParam n → ℝ) : bndParam n → traceRn (n + 1) :=
  bndGraphMap (Fin.last n) f

theorem svmGraphMap_apply (f : bndParam n → ℝ) (y : bndParam n) :
    svmGraphMap f y = bndPoint (n := n) (Fin.last n) (f y) y := rfl

theorem continuous_svmGraphMap {f : bndParam n → ℝ} (hf : Continuous f) :
    Continuous (svmGraphMap f) := by
  have h : svmGraphMap f = (fun p : bndParam n × ℝ =>
        bndPoint (n := n) (Fin.last n) p.2 p.1) ∘ (fun y : bndParam n => (y, f y)) := rfl
  rw [h]
  exact (continuous_bndPoint_uncurry (Fin.last n)).comp (continuous_id.prodMk hf)

theorem svmGraphMap_injective (f : bndParam n → ℝ) : Function.Injective (svmGraphMap f) :=
  bndGraphMap_injective (Fin.last n) f

/-- 图形集合 `{x | xₙ = f (x₀,…,xₙ₋₁)}`。 -/
def svmGraphSet (f : bndParam n → ℝ) : Set (traceRn (n + 1)) :=
  bndGraphSet (Fin.last n) f

theorem range_svmGraphMap (f : bndParam n → ℝ) :
    Set.range (svmGraphMap f) = svmGraphSet f :=
  range_bndGraphMap (Fin.last n) f

theorem svmGraphSet_eq_setOf {f : bndParam n → ℝ} :
    svmGraphSet f = {x : traceRn (n + 1) | bndGraphHeight x = f (bndGraphTan x)} := rfl

theorem svmGraphSet_measurable {f : bndParam n → ℝ} (hf : Continuous f) :
    MeasurableSet (svmGraphSet f) := by
  rw [svmGraphSet_eq_setOf]
  exact (isClosed_eq continuous_bndGraphHeight (hf.comp continuous_bndGraphTan)).measurableSet

/-- 未归一化的外法向 `(∇f, −1)`（`bndGraphNormalVec` 的别名）。 -/
noncomputable def svmNormal (f : bndParam n → ℝ) (y : bndParam n) : traceRn (n + 1) :=
  bndGraphNormalVec f y

/-- **Jacobi 因子** `‖(∇f,−1)‖ = √(1+‖∇f‖²)`（未归一化曲面测度的密度）。 -/
noncomputable def svmJacobi (f : bndParam n → ℝ) (y : bndParam n) : ℝ := ‖svmNormal f y‖

theorem svmNormal_def (f : bndParam n → ℝ) (y : bndParam n) :
    svmNormal f y
      = bndGraphLin (Fin.last n) (fun j => (fderiv ℝ f y) (Pi.single j 1))
        - bndAxisDir (Fin.last n) := rfl

/-- 法向的切向分量：`(∇f,−1)` 在第 `succAbove j` 个坐标上等于 `∂_j f`。 -/
theorem svmNormal_succAbove (f : bndParam n → ℝ) (y : bndParam n) (j : Fin n) :
    svmNormal f y ((Fin.last n).succAbove j) = (fderiv ℝ f y) (Pi.single j 1) := by
  have h1 : bndGraphLin (Fin.last n) (fun j => (fderiv ℝ f y) (Pi.single j 1))
      = bndPoint (n := n) (Fin.last n) 0 (fun j => (fderiv ℝ f y) (Pi.single j 1)) :=
    bndGraphLin_apply (Fin.last n) _
  rw [svmNormal_def, PiLp.sub_apply, h1, bndPoint_apply_succAbove, bndAxisDir]
  simp

/-- 法向的法向分量：`(∇f,−1)` 的末位坐标是 `−1`。 -/
theorem svmNormal_last (f : bndParam n → ℝ) (y : bndParam n) :
    svmNormal f y (Fin.last n) = -1 := by
  have h1 : bndGraphLin (Fin.last n) (fun j => (fderiv ℝ f y) (Pi.single j 1))
      = bndPoint (n := n) (Fin.last n) 0 (fun j => (fderiv ℝ f y) (Pi.single j 1)) :=
    bndGraphLin_apply (Fin.last n) _
  rw [svmNormal_def, PiLp.sub_apply, h1, bndPoint_apply_same, bndAxisDir]
  simp

/-- `bndGraphLin` 与内积：`⟪V, (y ↦ (y,0)) v⟫ = ∑_j V_j v_j`。 -/
theorem svm_inner_bndGraphLin (V : traceRn (n + 1)) (v : bndParam n) :
    ⟪V, bndGraphLin (Fin.last n) v⟫ = ∑ j : Fin n, V ((Fin.last n).succAbove j) * v j := by
  rw [PiLp.inner_apply, Fin.sum_univ_succAbove _ (Fin.last n)]
  have hlast : bndGraphLin (Fin.last n) v (Fin.last n) = 0 := by
    rw [bndGraphLin_apply, bndPoint_apply_same]
  have hsucc : ∀ j : Fin n,
      bndGraphLin (Fin.last n) v ((Fin.last n).succAbove j) = v j := by
    intro j
    rw [bndGraphLin_apply, bndPoint_apply_succAbove]
  simp only [hlast, hsucc, inner_zero_right, zero_add]
  exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]

/-- `⟪V, eₙ⟫ = Vₙ`。 -/
theorem svm_inner_axisDir (V : traceRn (n + 1)) :
    ⟪V, bndAxisDir (Fin.last n)⟫ = V (Fin.last n) := by
  rw [bndAxisDir, EuclideanSpace.inner_single_right]
  simp

/-- **内积公式**：`⟪V, (∇f,−1)⟫ = ∑_j V_j ∂_j f − Vₙ`。 -/
theorem svm_inner_normal (f : bndParam n → ℝ) (y : bndParam n) (V : traceRn (n + 1)) :
    ⟪V, svmNormal f y⟫
      = (∑ j : Fin n, V ((Fin.last n).succAbove j) * (fderiv ℝ f y) (Pi.single j 1))
        - V (Fin.last n) := by
  rw [svmNormal_def, inner_sub_right, svm_inner_bndGraphLin, svm_inner_axisDir]

/-- `bndGraphLin` 的像与 `eₙ` 正交。 -/
theorem svm_inner_bndGraphLin_axisDir (v : bndParam n) :
    ⟪bndGraphLin (Fin.last n) v, bndAxisDir (Fin.last n)⟫ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i = Fin.last n
  · subst hi
    rw [show bndGraphLin (Fin.last n) v (Fin.last n) = 0 from by
      rw [bndGraphLin_apply, bndPoint_apply_same]]
    simp
  · rw [show bndAxisDir (Fin.last n) i = 0 from by simp [bndAxisDir, hi]]
    simp

/-- **Jacobi 因子**：`‖(∇f,−1)‖² = ‖∇f‖² + 1`。 -/
theorem svmJacobi_sq (f : bndParam n → ℝ) (y : bndParam n) :
    svmJacobi f y ^ 2
      = ‖bndGraphLin (Fin.last n) (fun j => (fderiv ℝ f y) (Pi.single j 1))‖ ^ 2 + 1 := by
  have horth : ⟪bndGraphLin (Fin.last n) (fun j => (fderiv ℝ f y) (Pi.single j 1)),
      -(bndAxisDir (Fin.last n))⟫ = 0 := by
    rw [inner_neg_right, svm_inner_bndGraphLin_axisDir, neg_zero]
  have hdecomp : svmNormal f y
      = bndGraphLin (Fin.last n) (fun j => (fderiv ℝ f y) (Pi.single j 1))
        + (-(bndAxisDir (Fin.last n))) := by
    rw [svmNormal_def, sub_eq_add_neg]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (bndGraphLin (Fin.last n) (fun j => (fderiv ℝ f y) (Pi.single j 1)))
    (-(bndAxisDir (Fin.last n))) horth
  rw [svmJacobi, hdecomp, pow_two, hpyth]
  simp [pow_two, bndAxisDir]

theorem svmJacobi_ge_one (f : bndParam n → ℝ) (y : bndParam n) : 1 ≤ svmJacobi f y := by
  have hsq := svmJacobi_sq f y
  have h0 : 0 ≤ ‖bndGraphLin (Fin.last n) (fun j => (fderiv ℝ f y) (Pi.single j 1))‖ ^ 2 :=
    sq_nonneg _
  have h1 : 0 ≤ svmJacobi f y := norm_nonneg _
  nlinarith

theorem svmJacobi_pos (f : bndParam n → ℝ) (y : bndParam n) : 0 < svmJacobi f y :=
  lt_of_lt_of_le zero_lt_one (svmJacobi_ge_one f y)

theorem continuous_svmNormal {f : bndParam n → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (svmNormal f) := by
  have hfd : Continuous fun y : bndParam n => fderiv ℝ f y := hf.continuous_fderiv (by simp)
  have hv : Continuous fun y : bndParam n =>
      (fun j : Fin n => (fderiv ℝ f y) (Pi.single j 1)) := by
    refine continuous_pi fun j => ?_
    exact hfd.clm_apply continuous_const
  have hlin : Continuous fun z : bndParam n => bndGraphLin (Fin.last n) z :=
    (bndGraphLin (Fin.last n)).continuous_of_finiteDimensional
  have h1 : Continuous fun y : bndParam n =>
      bndGraphLin (Fin.last n) (fun j => (fderiv ℝ f y) (Pi.single j 1)) := hlin.comp hv
  have h2 : Continuous fun _ : bndParam n => bndAxisDir (Fin.last n) := continuous_const
  have h3 : Continuous fun y : bndParam n =>
      bndGraphLin (Fin.last n) (fun j => (fderiv ℝ f y) (Pi.single j 1))
        - bndAxisDir (Fin.last n) := h1.sub h2
  have h4 : Continuous fun y : bndParam n => svmNormal f y := by
    simpa only [svmNormal_def] using h3
  exact h4

theorem continuous_svmJacobi {f : bndParam n → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (svmJacobi f) :=
  (continuous_svmNormal hf).norm

/-! ## §2 图形就是 `U_f` 的边界 -/

/-- 沿 `eₙ` 平移 `c` 后仍是同一个参数点：`x + c eₙ = (切向 x, xₙ + c)`。 -/
theorem svm_add_axisDir_eq_bndPoint (x : traceRn (n + 1)) (c : ℝ) :
    x + c • bndAxisDir (Fin.last n)
      = bndPoint (n := n) (Fin.last n) (bndGraphHeight x + c) (bndGraphTan x) := by
  have h0 : bndPoint (n := n) (Fin.last n) 0 (bndGraphTan x)
      = x + (-(bndGraphHeight x)) • bndAxisDir (Fin.last n) := by
    rw [bndGraphTan, bndGraphHeight]
    exact bndPoint_zero_eq_add (m := n) (Fin.last n) x
  rw [bndPoint_eq_base_add, h0, add_smul, neg_smul]
  abel

theorem svm_bndGraphTan_add_axisDir (x : traceRn (n + 1)) (c : ℝ) :
    bndGraphTan (x + c • bndAxisDir (Fin.last n)) = bndGraphTan x := by
  rw [svm_add_axisDir_eq_bndPoint, bndGraphTan_bndPoint]

theorem svm_bndGraphHeight_add_axisDir (x : traceRn (n + 1)) (c : ℝ) :
    bndGraphHeight (x + c • bndAxisDir (Fin.last n)) = bndGraphHeight x + c := by
  rw [svm_add_axisDir_eq_bndPoint, bndGraphHeight_bndPoint]

/-- **`U_f` 的边界就是图形**（`f` 连续）。 -/
theorem svm_frontier_graphDomain {f : bndParam n → ℝ} (hf : Continuous f) :
    frontier (bndGraphDomain f) = svmGraphSet f := by
  have hF : Continuous fun x : traceRn (n + 1) => f (bndGraphTan x) :=
    hf.comp continuous_bndGraphTan
  have hG : Continuous (bndGraphHeight (n := n)) := continuous_bndGraphHeight
  have hdom : bndGraphDomain f
      = {x : traceRn (n + 1) | f (bndGraphTan x) < bndGraphHeight x} := rfl
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    rw [hdom] at hx
    have h : f (bndGraphTan x) = bndGraphHeight x := frontier_lt_subset_eq hF hG hx
    rw [svmGraphSet_eq_setOf]
    exact h.symm
  · intro x hx
    rw [svmGraphSet_eq_setOf] at hx
    have hxeq : f (bndGraphTan x) = bndGraphHeight x := hx.symm
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨x + (ε / 2) • bndAxisDir (Fin.last n), ?_, ?_⟩
      · rw [hdom]
        show f (bndGraphTan (x + (ε / 2) • bndAxisDir (Fin.last n)))
          < bndGraphHeight (x + (ε / 2) • bndAxisDir (Fin.last n))
        rw [svm_bndGraphTan_add_axisDir, svm_bndGraphHeight_add_axisDir]
        linarith
      · rw [dist_eq_norm]
        have hsub : x - (x + (ε / 2) • bndAxisDir (Fin.last n))
            = -((ε / 2) • bndAxisDir (Fin.last n)) := by
          abel
        have hnorm : ‖(ε / 2) • bndAxisDir (Fin.last n)‖ = ε / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < ε / 2),
            bndAxisDir, PiLp.norm_single]
          simp
        rw [hsub, norm_neg, hnorm]
        linarith
    · intro hxint
      have hopen : IsOpen (bndGraphDomain f) := by
        rw [hdom]
        exact isOpen_lt hF hG
      have hmem : x ∈ bndGraphDomain f := by
        rwa [hopen.interior_eq] at hxint
      rw [hdom] at hmem
      simp only [Set.mem_ofPred_eq] at hmem
      rw [hxeq] at hmem
      exact absurd hmem (lt_irrefl _)

/-! ## §3 图形区域 Gauss–Green 的向量测度形式 -/

set_option maxHeartbeats 2000000 in
/-- **图形区域上的散度定理（向量测度形式）**：

设 `f : ℝⁿ → ℝ` 是 `C¹` 函数、`V` 是 `C¹` 紧支撑向量场，则

`∫_{U_f} div V = ∫_y ⟪V (y, f y), (∇f(y), −1)⟫ dy`，

即边界项是 `V` 与**向量测度** `νσ = (∇f,−1) ℒⁿ`（在参数化意义下）的配对。
这不需要 Hausdorff 面积公式。 -/
theorem svmGraph_divergence_vectorMeasure {f : bndParam n → ℝ} (hf : ContDiff ℝ 1 f)
    {V : traceRn (n + 1) → traceRn (n + 1)} (hV : ContDiff ℝ 1 V) (hcV : HasCompactSupport V) :
    ∫ x in bndGraphDomain f, bndGraphDivergence V x
      = ∫ y : bndParam n, ⟪V (svmGraphMap f y), svmNormal f y⟫ := by
  classical
  have hderiv : ∀ k : Fin (n + 1), Continuous fun x : traceRn (n + 1) =>
      (fderiv ℝ (fun z => V z k) x) (bndAxisDir k) := by
    intro k
    have hk : ContDiff ℝ 1 fun z => V z k :=
      (contDiff_piLp_apply (p := 2) (i := k)).comp hV
    exact (hk.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsupp : ∀ k : Fin (n + 1), HasCompactSupport fun x : traceRn (n + 1) =>
      (fderiv ℝ (fun z => V z k) x) (bndAxisDir k) := by
    intro k
    have hck : HasCompactSupport fun z => V z k :=
      hcV.comp_left (g := fun v : traceRn (n + 1) => v k) (by simp)
    exact (hck.fderiv ℝ).comp_left
      (g := fun L : traceRn (n + 1) →L[ℝ] ℝ => L (bndAxisDir k)) (by simp)
  have hint : ∀ k : Fin (n + 1), IntegrableOn (fun x : traceRn (n + 1) =>
      (fderiv ℝ (fun z => V z k) x) (bndAxisDir k)) (bndGraphDomain f) volume := by
    intro k
    exact ((hderiv k).integrable_of_hasCompactSupport (hsupp k)).integrableOn
  have hdiv : ∀ x : traceRn (n + 1), bndGraphDivergence V x
      = (∑ j : Fin n, (fderiv ℝ (fun z => V z ((Fin.last n).succAbove j)) x)
            (bndAxisDir ((Fin.last n).succAbove j)))
        + (fderiv ℝ (fun z => V z (Fin.last n)) x) (bndAxisDir (Fin.last n)) := by
    intro x
    unfold bndGraphDivergence
    rw [Fin.sum_univ_succAbove _ (Fin.last n), add_comm]
  have hsumEq : (∫ x in bndGraphDomain f,
        ∑ j : Fin n, (fderiv ℝ (fun z => V z ((Fin.last n).succAbove j)) x)
          (bndAxisDir ((Fin.last n).succAbove j)))
      = ∑ j : Fin n, ∫ x in bndGraphDomain f,
          (fderiv ℝ (fun z => V z ((Fin.last n).succAbove j)) x)
            (bndAxisDir ((Fin.last n).succAbove j)) :=
    integral_finsetSum Finset.univ (f := fun j x =>
      (fderiv ℝ (fun z => V z ((Fin.last n).succAbove j)) x)
        (bndAxisDir ((Fin.last n).succAbove j)))
      (fun j _ => hint ((Fin.last n).succAbove j))
  have hsumInt : Integrable (fun x : traceRn (n + 1) =>
        ∑ j : Fin n, (fderiv ℝ (fun z => V z ((Fin.last n).succAbove j)) x)
          (bndAxisDir ((Fin.last n).succAbove j))) (volume.restrict (bndGraphDomain f)) :=
    integrable_finsetSum Finset.univ (f := fun j x =>
      (fderiv ℝ (fun z => V z ((Fin.last n).succAbove j)) x)
        (bndAxisDir ((Fin.last n).succAbove j)))
      (fun j _ => hint ((Fin.last n).succAbove j))
  have hLHS : ∫ x in bndGraphDomain f, bndGraphDivergence V x
      = (∑ j : Fin n, ∫ x in bndGraphDomain f,
            (fderiv ℝ (fun z => V z ((Fin.last n).succAbove j)) x)
              (bndAxisDir ((Fin.last n).succAbove j)))
        + ∫ x in bndGraphDomain f,
            (fderiv ℝ (fun z => V z (Fin.last n)) x) (bndAxisDir (Fin.last n)) := by
    calc ∫ x in bndGraphDomain f, bndGraphDivergence V x
        = ∫ x in bndGraphDomain f,
            ((∑ j : Fin n, (fderiv ℝ (fun z => V z ((Fin.last n).succAbove j)) x)
              (bndAxisDir ((Fin.last n).succAbove j)))
              + (fderiv ℝ (fun z => V z (Fin.last n)) x) (bndAxisDir (Fin.last n))) :=
          integral_congr_ae (ae_of_all _ hdiv)
      _ = (∫ x in bndGraphDomain f,
            (∑ j : Fin n, (fderiv ℝ (fun z => V z ((Fin.last n).succAbove j)) x)
              (bndAxisDir ((Fin.last n).succAbove j))))
            + ∫ x in bndGraphDomain f,
              (fderiv ℝ (fun z => V z (Fin.last n)) x) (bndAxisDir (Fin.last n)) :=
          integral_add hsumInt (hint (Fin.last n))
      _ = (∑ j : Fin n, ∫ x in bndGraphDomain f,
            (fderiv ℝ (fun z => V z ((Fin.last n).succAbove j)) x)
              (bndAxisDir ((Fin.last n).succAbove j)))
            + ∫ x in bndGraphDomain f,
              (fderiv ℝ (fun z => V z (Fin.last n)) x) (bndAxisDir (Fin.last n)) := by
          rw [hsumEq]
  have hRHS : ∫ y : bndParam n,
        ((∑ j : Fin n, V (bndPoint (n := n) (Fin.last n) (f y) y) ((Fin.last n).succAbove j)
            * (fderiv ℝ f y) (Pi.single j 1))
          - V (bndPoint (n := n) (Fin.last n) (f y) y) (Fin.last n))
      = ∫ y : bndParam n, ⟪V (svmGraphMap f y), svmNormal f y⟫ := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [svmGraphMap_apply]
    rw [svm_inner_normal]
  calc ∫ x in bndGraphDomain f, bndGraphDivergence V x
      = (∑ j : Fin n, ∫ x in bndGraphDomain f,
            (fderiv ℝ (fun z => V z ((Fin.last n).succAbove j)) x)
              (bndAxisDir ((Fin.last n).succAbove j)))
          + ∫ x in bndGraphDomain f,
            (fderiv ℝ (fun z => V z (Fin.last n)) x) (bndAxisDir (Fin.last n)) := hLHS
    _ = ∫ y : bndParam n,
          ((∑ j : Fin n, V (bndPoint (n := n) (Fin.last n) (f y) y) ((Fin.last n).succAbove j)
              * (fderiv ℝ f y) (Pi.single j 1))
            - V (bndPoint (n := n) (Fin.last n) (f y) y) (Fin.last n)) :=
        bndGraph_divergence hf hV hcV
    _ = ∫ y : bndParam n, ⟪V (svmGraphMap f y), svmNormal f y⟫ := hRHS


/-! ## §4 参数空间上的向量测度与柱集恒等式 -/

/-- 图形上的**未归一化法向向量测度**（参数空间形式）：`A ↦ ∫_A (∇f,−1) dy ∈ ℝⁿ⁺¹`。

它的推前（`svmGraphPushedMeasure`）就是 `∂U_f` 上的向量测度 `νσ`。 -/
noncomputable def svmGraphNormalMeasure (f : bndParam n → ℝ) (A : Set (bndParam n)) :
    traceRn (n + 1) :=
  ∫ y in A, svmNormal f y

theorem svmGraphNormalMeasure_empty (f : bndParam n → ℝ) :
    svmGraphNormalMeasure f ∅ = 0 := by
  simp [svmGraphNormalMeasure]

/-- **可数可加性**：`svmGraphNormalMeasure` 是参数空间上的向量测度。 -/
theorem svmGraphNormalMeasure_iUnion {f : bndParam n → ℝ} {s : ℕ → Set (bndParam n)}
    (hm : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s))
    (hint : IntegrableOn (svmNormal f) (⋃ i, s i) volume) :
    HasSum (fun i => svmGraphNormalMeasure f (s i))
      (svmGraphNormalMeasure f (⋃ i, s i)) :=
  hasSum_integral_iUnion hm hd hint

/-- **与内积的交换**：`⟪v, ∫_A (∇f,−1)⟫ = ∫_A ⟪v, (∇f,−1)⟫`。 -/
theorem svm_inner_svmGraphNormalMeasure (f : bndParam n → ℝ) (v : traceRn (n + 1))
    {A : Set (bndParam n)} (hint : IntegrableOn (svmNormal f) A volume) :
    ⟪v, svmGraphNormalMeasure f A⟫ = ∫ y in A, ⟪v, svmNormal f y⟫ := by
  have h := (innerSL ℝ v).integral_comp_comm hint
  simp only [innerSL_apply_apply] at h
  show ⟪v, ∫ y in A, svmNormal f y⟫ = ∫ y in A, ⟪v, svmNormal f y⟫
  exact h.symm

/-- 推前到环境空间的向量测度：`E ↦ ∫_{Γ⁻¹ E} (∇f,−1) dy`，即 `νσ` 的柱集定义。 -/
noncomputable def svmGraphPushedMeasure (f : bndParam n → ℝ) (E : Set (traceRn (n + 1))) :
    traceRn (n + 1) :=
  ∫ y in (svmGraphMap f) ⁻¹' E, svmNormal f y

theorem svmGraphPushedMeasure_def (f : bndParam n → ℝ) (E : Set (traceRn (n + 1))) :
    svmGraphPushedMeasure f E = svmGraphNormalMeasure f ((svmGraphMap f) ⁻¹' E) := rfl

/-- **支撑在图形上**：图形外的向量测度为零。 -/
theorem svmGraphPushedMeasure_compl_graph (f : bndParam n → ℝ) :
    svmGraphPushedMeasure f (svmGraphSet f)ᶜ = 0 := by
  rw [svmGraphPushedMeasure_def, ← range_svmGraphMap]
  have h : (svmGraphMap f) ⁻¹' (Set.range (svmGraphMap f))ᶜ = (∅ : Set (bndParam n)) := by
    ext y
    simp
  rw [h, svmGraphNormalMeasure_empty]

/-- **柱集恒等式**（§1 目标中的向量测度恒等式）：

`∫_{graph f ∩ (A×ℝ)} V d(νσ) = ∫_A V(y,fy)·(∇f,−1) dy` 在取常向量 `V` 时就是

`(νσ)(graph f ∩ (A×ℝ)) = ∫_A (∇f,−1) dy`。

这里 `(νσ)(E) = ∫_{Γ⁻¹E} (∇f,−1) dy` 是向量测度本身（`V : ℝⁿ⁺¹ → ℝⁿ⁺¹` 一般时的配对
见 `svmGraph_divergence_vectorMeasure` 与 `svm_inner_svmGraphNormalMeasure`）。 -/
theorem svmGraphPushedMeasure_cyl (f : bndParam n → ℝ) (A : Set (bndParam n)) :
    svmGraphPushedMeasure f (bndGraphCyl A ∩ svmGraphSet f)
      = svmGraphNormalMeasure f A := by
  rw [svmGraphPushedMeasure_def, ← range_svmGraphMap]
  have hpre : (svmGraphMap f) ⁻¹' (bndGraphCyl A ∩ Set.range (svmGraphMap f)) = A := by
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, bndGraphCyl, Set.mem_ofPred_eq,
      Set.mem_range, svmGraphMap_apply, bndGraphTan_bndPoint, exists_apply_eq_apply,
      and_true]
  rw [hpre]




/-- 图形曲面测度（参数化总变差）：`Γ_* (‖(∇f,−1)‖ dy)`。

它是向量测度 `νσ = Γ_*((∇f,−1) dy)` 的总变差在参数化下的表达式，也是 Hausdorff 曲面测度
`ℋⁿ⌊graph f` 的候选密度形式；两者相等正是**图形面积公式**（见 §5 的阻塞说明）。 -/
noncomputable def svmGraphVariation (f : bndParam n → ℝ) : Measure (traceRn (n + 1)) :=
  Measure.map (svmGraphMap f) (volume.withDensity fun y => ENNReal.ofReal (svmJacobi f y))

theorem svmGraphVariation_apply {f : bndParam n → ℝ} (hf : Continuous f)
    {E : Set (traceRn (n + 1))} (hE : MeasurableSet E) :
    svmGraphVariation f E
      = ∫⁻ y in (svmGraphMap f) ⁻¹' E, ENNReal.ofReal (svmJacobi f y) := by
  rw [svmGraphVariation, Measure.map_apply (continuous_svmGraphMap hf).measurable hE,
    withDensity_apply _ (hE.preimage (continuous_svmGraphMap hf).measurable)]

/-- 参数化曲面测度支撑在图形上。 -/
theorem svmGraphVariation_compl_graph {f : bndParam n → ℝ} (hf : Continuous f) :
    svmGraphVariation f (svmGraphSet f)ᶜ = 0 := by
  have hΓ : Measurable (svmGraphMap f) := (continuous_svmGraphMap hf).measurable
  have hclosed : IsClosed (svmGraphSet f) := by
    rw [svmGraphSet_eq_setOf]
    exact isClosed_eq continuous_bndGraphHeight (hf.comp continuous_bndGraphTan)
  rw [svmGraphVariation, Measure.map_apply hΓ hclosed.measurableSet.compl]
  have h : (svmGraphMap f) ⁻¹' (svmGraphSet f)ᶜ = (∅ : Set (bndParam n)) := by
    rw [← range_svmGraphMap]
    ext y
    simp
  rw [h, withDensity_apply _ MeasurableSet.empty]
  simp


/-! ## §5 声明汇总与精确阻塞

### 已证明（本文件，零 `sorry`、零 `axiom`）

| 声明 | 内容 |
|---|---|
| `svmGraphMap` | 图形参数化 `y ↦ (y, f y)`，`Γ'' univ = graph f` |
| `svmNormal` / `svmNormal_succAbove` / `svmNormal_last` | 未归一化法向 `(∇f,−1)`，分量 `∂_j f` 与 `−1` |
| `svmJacobi` / `svmJacobi_sq` / `svmJacobi_ge_one` | Jacobi 因子 `‖(∇f,−1)‖ = √(‖∇f‖²+1) ≥ 1` |
| `svm_inner_normal` | `⟪V, (∇f,−1)⟫ = ∑_j V_j ∂_j f − Vₙ` |
| `svm_frontier_graphDomain` | **`∂U_f = graph f`**（`f` 连续） |
| `svmGraph_divergence_vectorMeasure` | **图形散度定理的向量测度形式**：`∫_{U_f} div V = ∫_y ⟪V(y, f y), (∇f,−1)⟫ dy` |
| `svmGraphNormalMeasure` / `_empty` / `_iUnion` | 参数空间向量测度 `A ↦ ∫_A (∇f,−1)`，可数可加 |
| `svm_inner_svmGraphNormalMeasure` | 向量测度与内积交换 |
| `svmGraphPushedMeasure` / `_compl_graph` / `_cyl` | 推前向量测度、支撑在图形上、**柱集恒等式** `(νσ)(graph f ∩ (A×ℝ)) = ∫_A (∇f,−1)` |

`svmGraph_divergence_vectorMeasure` 就是曲面 Gauss–Green 的向量测度形式：
右端是 `V` 与向量测度 `νσ = (∇f,−1) ℒⁿ`（参数化意义下）的配对。它**不使用**任何面积公式，
其 RHS 与 `GraphGaussGreen.bndGraph_divergence` 的边界项逐字相同。

### 精确阻塞：Hausdorff 形式为什么仍需面积公式

Hausdorff 形式（`σ = ℋⁿ⌊∂U_f`，单位外法向 `ν = (∇f,−1)/‖(∇f,−1)‖`）是

`∫_{U_f} div V = ∫_{∂U_f} V·ν dσ`。

把它与 §3 比较，等价于要求对一切紧支撑 `C¹` 的 `V`

`∫_{∂U_f} V·ν dσ = ∫_y ⟪V(y, f y), (∇f,−1)⟫ dy`。

而 `σ = ℋⁿ⌊graph f` 由 `Trace.trace_lintegral_graph_le` 只知道被 `Γ_*‖(∇f,−1)‖dy` 控制
（Radon–Nikodym 意义下 `σ = ρ · Γ_*‖(∇f,−1)‖dy`，`ρ` 为密度）；取 `V` 为常向量并比较
系数立即得到 `ρ ≡ 1`，这正是**图形面积公式**

`ℋⁿ(graph f ∩ (A×ℝ)) = ∫_A ‖(∇f,−1)‖ dy`。

反向（面积公式 ⟹ Hausdorff 形式）是直接的换元。因此：

* **面积公式 ⟺ σ-形式散度定理**（两者等价）；
* Mathlib v4.36 只有线性映射 / 相似变换下的 Hausdorff 像公式（`AreaFormula.lean` 已用），
  没有一般 `C¹`（甚至 Lipschitz）映射的面积或余面积公式，故本条在本库中**不可证**，
  且不是本文件的疏漏。

`BoundaryTools.bnd_domain_divergence` 的剩余 `sorry` 正是 σ-形式：一般 `C¹` 区域还需要
拉平坐标卡 + 从属单位分解 + 各片曲面测度面积公式的拼装。本文件的向量测度形式给出该拼装的
**逐片模型**（每片的边界项都形如 `∫_y ⟪V, (∇f,−1)⟫ dy`），且逐片都不需要面积公式。
-/


end LeanProject.PDE
