import Mathlib
import MathNote.PDE.Inequalities.SobolevInequality

/-!
# 连续弱导数就是经典导数（单方向版本）

对应 Evans《偏微分方程》第 5 章 §2，
`\label{proposition:ch05-连续弱导数}` 的第一句：

设 `U ⊆ ℝⁿ` 开、`v ∈ C(U)`。若 `v` 关于 `x_i` 的弱导数 `D_i v` 存在且在 `U` 上
连续，则 `v` 在经典意义下关于 `x_i` 可微，且 `∂_i v(x) = D_i v(x)` 对**一切**
`x ∈ U` 成立。

证明：由 `lineIntegral_sub_eq_integral_of_hasWeakDeriv'`（`u`、`g` 均连续时线段公式
对一切 `x` 成立，见 `SobolevInequality.lean`），对每个 `x` 有
`u(sliceAt i x b) - u(sliceAt i x a) = ∫_a^b g(sliceAt i x t) dt`。
被积函数连续，故由微积分基本定理（`intervalIntegral.integral_hasDerivAt_right`）
右端对 `b` 的导数为 `g(sliceAt i x b)`；在 `b = x i` 处即得
`∂_i u(x) = g(x)`。

「若各 `D_i v` 都存在且连续，则 `v ∈ C^1(U)`」的（更强的、Fréchet 形式）版本见
`hasFDerivAt_of_hasWeakDeriv_continuous`（`SobolevInequality.lean`）。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- **连续弱导数即经典方向导数**（`\label{proposition:ch05-连续弱导数}`，
单方向、逐点版本）：

若 `u` 连续、`g = D_i u` 是 `u` 关于第 `i` 个坐标方向的弱导数且 `g` 连续，
则对一切 `x`，`u` 沿方向 `i` 的切片在参数 `x i`（即点 `x`）处可微，且导数为 `g x`。 -/
theorem hasDerivAt_sliceAt_of_hasWeakDeriv_continuous
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} (h : HasWeakDeriv u g i)
    (hu : Continuous u) (hg : Continuous g) (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ => u (sliceAt i x t)) (g x) (x i) := by
  classical
  -- 线段公式（对一切 `x`、`a`、`b`）
  have hF : ∀ a b : ℝ,
      u (sliceAt i x b) - u (sliceAt i x a) = ∫ t in a..b, g (sliceAt i x t) :=
    fun a b => lineIntegral_sub_eq_integral_of_hasWeakDeriv' h hu hg x a b
  -- 被积函数连续
  have hGcont : Continuous fun t : ℝ => g (sliceAt i x t) :=
    hg.comp (continuous_sliceAt i x)
  -- 变上限积分求导
  have hInt : HasDerivAt (fun b : ℝ => ∫ t in (x i)..b, g (sliceAt i x t))
      (g (sliceAt i x (x i))) (x i) :=
    intervalIntegral.integral_hasDerivAt_right
      (hGcont.intervalIntegrable _ _)
      (hGcont.stronglyMeasurableAtFilter volume (𝓝 _))
      hGcont.continuousAt
  have hInt' : HasDerivAt (fun b : ℝ => ∫ t in (x i)..b, g (sliceAt i x t))
      (g x) (x i) := by
    simpa [sliceAt_self] using hInt
  -- 把 `u ∘ sliceAt` 写成常数加变上限积分
  have hsum : HasDerivAt
      (fun b : ℝ => u (sliceAt i x (x i)) + ∫ t in (x i)..b, g (sliceAt i x t))
      (g x) (x i) :=
    hInt'.const_add (u (sliceAt i x (x i)))
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards with b
  have hb := hF (x i) b
  show u (sliceAt i x b) = u (sliceAt i x (x i)) + ∫ t in (x i)..b, g (sliceAt i x t)
  linarith

/-- **经典偏导数等于弱导数**（逐点，`\label{proposition:ch05-连续弱导数}`）：

在 `hasDerivAt_sliceAt_of_hasWeakDeriv_continuous` 的假设下，
`u` 沿第 `i` 个坐标方向的切片在参数 `x i`（即点 `x`）处的导数是 `g x = D_i u(x)`。
由于 `sliceAt i x (x i) = x`，这就是经典意义下的 `\partial_i u(x) = D_i u(x)`。 -/
theorem deriv_sliceAt_of_hasWeakDeriv_continuous
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} (h : HasWeakDeriv u g i)
    (hu : Continuous u) (hg : Continuous g) (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun t : ℝ => u (sliceAt i x t)) (x i) = g x :=
  (hasDerivAt_sliceAt_of_hasWeakDeriv_continuous h hu hg x).deriv

end LeanProject.PDE
