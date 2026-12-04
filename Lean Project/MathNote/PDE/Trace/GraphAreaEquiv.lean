import Mathlib
import MathNote.PDE.Trace.SurfaceVectorMeasure

/-!
# 图形面积公式与「参数化曲面测度 = Hausdorff 曲面测度」的等价（Evans §5.5）

本文件把「`bnd_domain_divergence` 的 σ-形式改述为**向量测度（图形参数化）形式**
为什么不减弱」这一断言，变成一条可机器检验的定理。

## 背景

* `SurfaceVectorMeasure.svmGraph_divergence_vectorMeasure` 已证：对图形区域
  `U_f = {f(x') < xₙ}`、`Γ y = (y, f y)`，

  `∫_{U_f} div V = ∫_y ⟪V(Γ y), (∇f(y), −1)⟫ dy`；

* σ-形式则要求存在**单位**法向场 `ν` 使

  `∫_{U_f} div V = ∫_{∂U_f} ⟪V, ν⟫ dσ`，`σ = ℋⁿ⌊∂U_f`。

两式的右端分别是向量测度 `μ := Γ_*((∇f,−1)ℒⁿ)` 与 `ν σ`。把前者写成 `μ = ν₀ m`，
其中 `ν₀ = (∇f,−1)/‖(∇f,−1)‖` 是单位向量、`m = Γ_*‖(∇f,−1)‖ℒⁿ = ‖μ‖` 是 `μ` 的总变差。
若对一切紧支撑 `C¹` 的 `V` 两式右端相等，则 `ν σ = ν₀ m`（向量测度相等），取总变差并用
`‖ν‖ = ‖ν₀‖ = 1` 得 `σ = m`，即**图形面积公式**

`ℋⁿ(Γ '' A) = ∫_A ‖(∇f,−1)‖ dℒⁿ`。

反向（面积公式 ⟹ σ-形式）由换元直接得到。故 σ-形式**等价于**面积公式；而 `m` 正是
`SurfaceVectorMeasure.svmGraphVariation f`。

## 本文件的结论

`svmGraphVariation_eq_surfaceMeasure_iff`：

`svmGraphVariation f = traceSurfaceMeasure (bndGraphDomain f)`

**⟺** 图形面积公式 `∀ A, MeasurableSet A → ℋⁿ(Γ '' A) = ∫_A ‖(∇f,−1)‖ dℒⁿ`。

这把 σ-形式的唯一缺口精确定位为面积公式：不是「分片拼接」、也不是「单位分解」
（两者已在 `DomainDivergence.lean` 中完成），而是 `svmGraphVariation` 与 `ℋⁿ⌊graph`
之间的这一个等式。Mathlib v4.36 只有线性映射下的 Hausdorff 像公式
（见 `AreaFormula.bndAreaFormulaHolds`），故该等式在本库中尚未建立。

**另注**：`TraceLayer4.trace_lintegral_chart_ge_surface`（图上 `ℒⁿ ≤ Cσ`）与
`Trace.trace_lintegral_frontier_chart_le_uniform`（`σ ≤ Cℒⁿ`）合起来只给出密度
`ρ = dσ/d(Γ_*ℒⁿ) ∈ [1/C, C]`（双向有界，非等式）；有界正密度推不出 `ρ ≡ 1`，
因此这条路线构不成对面积公式的绕行。
-/

open MeasureTheory Measure
open scoped Topology ENNReal Pointwise RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## §1 四个基本引理 -/

/-- **复原引理**：`x` 由其切向坐标与法向坐标还原，
即 `bndPoint (last) (xₙ) (切向 x) = x`。 -/
theorem bndPoint_height_tan (x : traceRn (n + 1)) :
    bndPoint (n := n) (Fin.last n) (bndGraphHeight x) (bndGraphTan x) = x := by
  have h := svm_add_axisDir_eq_bndPoint (n := n) x 0
  simpa using h.symm

/-- 图形区域上的曲面测度就是 `ℋⁿ ↾ graph f`（`σ = ℋⁿ⌊∂U_f` 与图形对齐）。 -/
theorem traceSurfaceMeasure_graphDomain {f : bndParam n → ℝ} (hf : Continuous f) :
    traceSurfaceMeasure (bndGraphDomain f)
      = (Measure.hausdorffMeasure (n : ℝ)).restrict (svmGraphSet f) := by
  have hcast : (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) := by push_cast; ring
  rw [traceSurfaceMeasure, hcast, svm_frontier_graphDomain hf]

/-- 图形参数化的像与柱集的关系：`Γ '' A = graph f ∩ {切向坐标 ∈ A}`。 -/
theorem svmGraphMap_image_eq (f : bndParam n → ℝ) (A : Set (bndParam n)) :
    svmGraphMap f '' A = svmGraphSet f ∩ bndGraphTan ⁻¹' A := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [svmGraphSet_eq_setOf]
      show bndGraphHeight (bndPoint (n := n) (Fin.last n) (f y) y)
        = f (bndGraphTan (bndPoint (n := n) (Fin.last n) (f y) y))
      rw [bndGraphHeight_bndPoint, bndGraphTan_bndPoint]
    · simpa [svmGraphMap_apply] using hy
  · rintro ⟨hx, hxA⟩
    rw [svmGraphSet_eq_setOf] at hx
    refine ⟨bndGraphTan x, hxA, ?_⟩
    show bndPoint (n := n) (Fin.last n) (f (bndGraphTan x)) (bndGraphTan x) = x
    rw [← hx]
    exact bndPoint_height_tan x

/-- 图形参数化把可测集映成可测集（`Γ '' A = graph f ∩ {切向 ∈ A}`）。 -/
theorem measurableSet_svmGraphMap_image {f : bndParam n → ℝ} (hf : Continuous f)
    {A : Set (bndParam n)} (hA : MeasurableSet A) :
    MeasurableSet (svmGraphMap f '' A) := by
  rw [svmGraphMap_image_eq]
  exact (svmGraphSet_measurable hf).inter (hA.preimage continuous_bndGraphTan.measurable)

/-! ## §2 主定理：面积公式 ⟺ 参数化测度等于曲面测度 -/

/-- **面积公式 ⟺ `svmGraphVariation f = ℋⁿ ↾ graph f`**。

左端 `svmGraphVariation f = Γ_* (‖(∇f,−1)‖ ℒⁿ)` 是参数化向量测度
`Γ_*((∇f,−1)ℒⁿ)` 的**总变差测度**；右端是 Hausdorff 曲面测度
`traceSurfaceMeasure (bndGraphDomain f)`（由 `traceSurfaceMeasure_graphDomain` 即
`ℋⁿ ↾ graph f`）。

这个等价就是 σ-形式的**全部**缺口：

* σ-形式 ⟹ 面积公式：由总变差（见本文件头部说明）；
* 面积公式 ⟹ σ-形式：由换元。

本定理给出的是「σ-形式所需的测度等式」与「面积公式」之间的等价；它把
`BoundaryTools.bnd_domain_divergence` 原陈述中不被本库支持的那一条精确隔离出来。 -/
theorem svmGraphVariation_eq_surfaceMeasure_iff {f : bndParam n → ℝ} (hf : ContDiff ℝ 1 f) :
    svmGraphVariation f = traceSurfaceMeasure (bndGraphDomain f)
      ↔ ∀ A : Set (bndParam n), MeasurableSet A →
          Measure.hausdorffMeasure (n : ℝ) (svmGraphMap f '' A)
            = ∫⁻ y in A, ENNReal.ofReal (svmJacobi f y) ∂volume := by
  classical
  have hfc : Continuous f := hf.continuous
  have hΓ : Measurable (svmGraphMap f) := (continuous_svmGraphMap hfc).measurable
  -- 参数化测度在柱集上的值
  have key : ∀ A : Set (bndParam n), MeasurableSet A →
      svmGraphVariation f (svmGraphMap f '' A)
        = ∫⁻ y in A, ENNReal.ofReal (svmJacobi f y) ∂volume := by
    intro A hA
    rw [svmGraphVariation_apply hfc (measurableSet_svmGraphMap_image hfc hA)]
    have hpre : svmGraphMap f ⁻¹' (svmGraphMap f '' A) = A :=
      Set.preimage_image_eq A (svmGraphMap_injective f)
    rw [hpre]
  constructor
  · -- mp：测度等式 ⟹ 面积公式
    intro hEq A hA
    have hsub : svmGraphMap f '' A ⊆ svmGraphSet f := by
      rw [svmGraphMap_image_eq]; exact Set.inter_subset_left
    have h1 : svmGraphVariation f (svmGraphMap f '' A)
        = (Measure.hausdorffMeasure (n : ℝ)) (svmGraphMap f '' A) := by
      rw [hEq, traceSurfaceMeasure_graphDomain hfc, Measure.restrict_apply
        (measurableSet_svmGraphMap_image hfc hA)]
      congr 1
      exact Set.inter_eq_left.mpr hsub
    rw [← h1, key A hA]
  · -- mpr：面积公式 ⟹ 测度等式
    intro hArea
    refine Measure.ext fun E hE => ?_
    rw [svmGraphVariation_apply hfc hE, traceSurfaceMeasure_graphDomain hfc,
      Measure.restrict_apply hE]
    rw [← hArea (svmGraphMap f ⁻¹' E) (hE.preimage hΓ)]
    rw [Set.image_preimage_eq_inter_range, range_svmGraphMap]

end LeanProject.PDE
