import Mathlib

/-!
# 迹理论的基础定义（环境空间、`C¹` 边界与曲面测度）

本文件把 `Trace.lean` 中**不属于**迹算子构造的底层定义独立出来，以便
`BoundaryTools.lean`（坐标超平面上的散度定理与迹不等式）引用它们而不与
`Trace.lean` 形成循环 import：

`TraceBase → BoundaryTools → Trace`。

内容与原先 `Trace.lean` 中的定义逐字相同：`traceRn`、`traceHalfSpaceAt`、
`traceHyperplaneAt`、`traceIsC1Boundary`、`traceIsC1Domain`、`traceMemCkUpTo`、
`traceSurfaceMeasure`、`traceHyperplaneMeasure`，以及它们的直接推论
`traceIsC1Domain.isOpen/isBounded/isC1Boundary`、`traceMemCkUpTo.mono`、
`traceMemCkUpTo_of_contDiff`。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 环境空间与区域 -/

/-- 环境空间 `ℝⁿ = EuclideanSpace ℝ (Fin n)` 的缩写（与 `WeakDeriv.lean`、`Sobolev.lean` 一致）。 -/
abbrev traceRn (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- 坐标半空间 `{x | 0 < x i}`。这是 `eq:ch05-证明-半空间估计` 中的 `ℝⁿ₊`
（沿第 `i` 个坐标轴选定的平边界）。 -/
def traceHalfSpaceAt (i : Fin n) : Set (traceRn n) := {x | 0 < x i}

/-- 坐标超平面 `{x | x i = 0}`，即 `traceHalfSpaceAt i` 的平边界。 -/
def traceHyperplaneAt (i : Fin n) : Set (traceRn n) := {x | x i = 0}

/-- **`∂U` 是 `C¹` 的**（`theorem:ch05-零迹函数-一般` 的假设 "`∂U` 为 `C^k`"（取 `k = 1`））。

精确含义：对每个边界点 `x ∈ ∂U`，存在坐标方向 `i`、一个旋转（线性等距同构）
`e : ℝⁿ ≃ₗᵢ[ℝ] ℝⁿ`、半径 `r > 0`，以及一个 `C¹` 函数 `f`（只沿切向变化，即沿 `eᵢ`
方向平移不变），使得在 `x` 附近

* `e` 把 `U` 拉平成造形 `{y | f y < y i}`（epigraph）；
* `e` 把 `∂U` 拉平成 `f` 的图像 `{y | y i = f y}`。

这正是"局部上 `U` 是 `C¹` 函数的造形，差一个旋转"的通常定义。 -/
def traceIsC1Boundary (U : Set (traceRn n)) : Prop :=
  ∀ x ∈ frontier U,
    ∃ (i : Fin n) (e : traceRn n ≃ₗᵢ[ℝ] traceRn n) (r : ℝ) (f : traceRn n → ℝ),
      0 < r ∧ ContDiff ℝ (1 : ℕ∞) f ∧
        (∀ (y : traceRn n) (t : ℝ), f (y + t • EuclideanSpace.single i 1) = f y) ∧
        e '' (U ∩ Metric.ball x r) = {y : traceRn n | f y < y i} ∩ Metric.ball (e x) r ∧
        e '' (frontier U ∩ Metric.ball x r) = {y : traceRn n | y i = f y} ∩ Metric.ball (e x) r

/-- `U` 是 `C¹` 有界区域：开、有界、且 `∂U` 是 `C¹` 的。 -/
def traceIsC1Domain (U : Set (traceRn n)) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧ traceIsC1Boundary U

theorem traceIsC1Domain.isOpen {U : Set (traceRn n)} (h : traceIsC1Domain U) : IsOpen U :=
  h.1

theorem traceIsC1Domain.isBounded {U : Set (traceRn n)} (h : traceIsC1Domain U) :
    Bornology.IsBounded U :=
  h.2.1

theorem traceIsC1Domain.isC1Boundary {U : Set (traceRn n)} (h : traceIsC1Domain U) :
    traceIsC1Boundary U :=
  h.2.2

/-- **`u ∈ C^k(Ū)`**：存在 `closure U` 的开邻域 `V`，`u` 在 `V` 上 `C^k`。

这是 Evans 的 `C^k(Ū)`（"各阶导数连续到边界"）的精确化。取**开**邻域是为了让
`iterDeriv u is`（基于 `fderiv`）在边界点上取到真正的导数值，而不是 `fderiv` 的 junk 值。 -/
def traceMemCkUpTo (k : ℕ) (U : Set (traceRn n)) (u : traceRn n → ℝ) : Prop :=
  ∃ V : Set (traceRn n), IsOpen V ∧ closure U ⊆ V ∧ ContDiffOn ℝ (k : ℕ∞) u V

/-- `C^k(Ū) ⊆ C^{k'}(Ū)`（`k' ≤ k`）。 -/
theorem traceMemCkUpTo.mono {k k' : ℕ} (hk : k' ≤ k) {U : Set (traceRn n)}
    {u : traceRn n → ℝ} (h : traceMemCkUpTo k U u) : traceMemCkUpTo k' U u := by
  obtain ⟨V, hV, hUV, hc⟩ := h
  exact ⟨V, hV, hUV, hc.of_le (by exact_mod_cast hk)⟩

/-- 整体 `C^k` 的函数属于 `C^k(Ū)`（取 `V = univ`）。 -/
theorem traceMemCkUpTo_of_contDiff {k : ℕ} {U : Set (traceRn n)} {u : traceRn n → ℝ}
    (hu : ContDiff ℝ (k : ℕ∞) u) : traceMemCkUpTo k U u :=
  ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_univ.mpr hu⟩

/-- 曲面测度 `σ = ℋ^{n-1}⌊∂U`（`theorem:ch05-零迹函数-一般` 中的 `σ = ℋ^{n-1}⌊∂U`）。 -/
noncomputable def traceSurfaceMeasure (U : Set (traceRn n)) : Measure (traceRn n) :=
  Measure.restrict (Measure.hausdorffMeasure ((n : ℝ) - 1)) (frontier U)

/-- 坐标超平面上的曲面测度 `ℋ^{n-1}⌊{x i = 0}`（`eq:ch05-证明-半空间估计` 的左端）。 -/
noncomputable def traceHyperplaneMeasure (i : Fin n) : Measure (traceRn n) :=
  Measure.restrict (Measure.hausdorffMeasure ((n : ℝ) - 1)) (traceHyperplaneAt i)

end LeanProject.PDE
