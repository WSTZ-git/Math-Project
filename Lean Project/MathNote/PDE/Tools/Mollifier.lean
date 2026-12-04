import Mathlib
import MathNote.PDE.WeakDeriv.Sobolev
import MathNote.PDE.WeakDeriv.SobolevBasic

/-!
# 磨光核与磨光（mollification）

对应 LaTeX：`Chapter-05/section-03.tex`，`theorem:ch05-光滑函数的局部逼近定理`
之前的磨光核构造（Evans §5.3.1 的 `η` 与 `u^ε = η_ε * u`）。

## 内容

* `molBump ε hε`：`ContDiffBump`，`rIn = ε`、`rOut = 2ε`，支撑在 `closedBall 0 (2ε)` 中
* `molKernel ε hε`：归一化的磨光核 `η_ε`，满足 `η_ε ≥ 0`、`∫ η_ε = 1`
* `mollify ε hε u`：`u^ε(x) = ∫ η_ε(x - y) u(y) dy`
* `mollify_eq_convolution`：`u^ε` 就是 `η_ε` 与 `u` 的卷积（`lsmul` 形式）
* `molKernel_eq_zero_of_le_dist`：`2ε ≤ ‖y‖ ⟹ η_ε(y) = 0`
* `mollify_contDiff`：`u^ε ∈ C^∞`
* `mollify_hasCompactSupport`：`u` 具紧支撑 ⟹ `u^ε` 具紧支撑
* `mollify_eq_zero_of_eq_zero_on_ball`：`u` 在 `2ε` 邻域为零 ⟹ `u^ε(x) = 0`
* `mollify_tendsto_Lp`：`u^ε → u` 于 `L^p`（`p < ∞`）

## 与 LaTeX 的差异

LaTeX 用 `η ∈ C_c^∞(B(0,1))`、`∫η = 1`、`η_ε(x) = ε^{-n} η(x/ε)` 的写法
（尺度变换型）。本文改用 **`ContDiffBump` 的 `rIn`/`rOut` 尺度参数**
（支撑在 `2ε` 球内、在 `ε` 球内恒为 1），这在估计中给出同样的
「`supp η_ε ⊆ B(0, 2ε)`」结论，且免去显式的换元计算。
-/

open MeasureTheory
open scoped Topology ENNReal Convolution

namespace LeanProject.PDE

variable {n : ℕ}

/-- 尺度为 `ε` 的磨光 bump：`rIn = ε`、`rOut = 2ε`。 -/
noncomputable def molBump (ε : ℝ) (hε : 0 < ε) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ContDiffBump.mk ε (2 * ε) hε (by linarith)

@[simp] theorem molBump_rIn (ε : ℝ) (hε : 0 < ε) : (molBump (n := n) ε hε).rIn = ε := rfl

@[simp] theorem molBump_rOut (ε : ℝ) (hε : 0 < ε) : (molBump (n := n) ε hε).rOut = 2 * ε := rfl

/-- 归一化常数 `∫ η`。 -/
noncomputable def molNorm (ε : ℝ) (hε : 0 < ε) : ℝ :=
  ∫ y, (molBump (n := n) ε hε : EuclideanSpace ℝ (Fin n) → ℝ) y

theorem molNorm_pos (ε : ℝ) (hε : 0 < ε) : 0 < molNorm (n := n) ε hε :=
  ContDiffBump.integral_pos (molBump (n := n) ε hε)

/-- 磨光核 `η_ε = η / ∫η`。 -/
noncomputable def molKernel (ε : ℝ) (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (molBump (n := n) ε hε : EuclideanSpace ℝ (Fin n) → ℝ) x * (molNorm (n := n) ε hε)⁻¹

theorem molKernel_nonneg (ε : ℝ) (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ molKernel (n := n) ε hε x :=
  mul_nonneg (ContDiffBump.nonneg _) (inv_nonneg.2 (molNorm_pos ε hε).le)

theorem continuous_molKernel (ε : ℝ) (hε : 0 < ε) :
    Continuous (molKernel (n := n) ε hε) :=
  (ContDiffBump.continuous _).mul continuous_const

theorem contDiff_molKernel (ε : ℝ) (hε : 0 < ε) (m : ℕ∞) :
    ContDiff ℝ m (molKernel (n := n) ε hε) :=
  (ContDiffBump.contDiff (molBump (n := n) ε hε) (n := m)).mul contDiff_const

theorem hasCompactSupport_molKernel (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (molKernel (n := n) ε hε) :=
  (ContDiffBump.hasCompactSupport (molBump (n := n) ε hε)).mul_right

theorem integrable_molKernel (ε : ℝ) (hε : 0 < ε) :
    Integrable (molKernel (n := n) ε hε) :=
  (ContDiffBump.integrable (molBump (n := n) ε hε)).mul_const _

/-- 磨光核在 `2ε` 球外恒为零（`supp η_ε ⊆ B(0, 2ε)`）。 -/
theorem molKernel_eq_zero_of_le_dist (ε : ℝ) (hε : 0 < ε)
    {y : EuclideanSpace ℝ (Fin n)} (hy : 2 * ε ≤ ‖y‖) :
    molKernel (n := n) ε hε y = 0 := by
  have h2 : (molBump (n := n) ε hε).rOut ≤ dist y 0 := by
    rw [molBump_rOut, dist_eq_norm, sub_zero]
    exact hy
  rw [molKernel, ContDiffBump.zero_of_le_dist (molBump (n := n) ε hε) h2, zero_mul]

/-- **磨光核的总质量为 1**（Evans 的 `∫ η_ε = 1`）。 -/
theorem integral_molKernel (ε : ℝ) (hε : 0 < ε) :
    ∫ x, molKernel (n := n) ε hε x = 1 := by
  have hC : molNorm (n := n) ε hε ≠ 0 := ne_of_gt (molNorm_pos ε hε)
  simp only [molKernel, molNorm] at hC ⊢
  rw [integral_mul_const]
  exact mul_inv_cancel₀ hC

/-- **磨光**（Evans 的 `u^ε`）：`u^ε(x) = ∫ η_ε(x - y) u(y) dy`。 -/
noncomputable def mollify (ε : ℝ) (hε : 0 < ε)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => ∫ y, molKernel (n := n) ε hε (x - y) * u y

/-- 磨光就是与核的**卷积**：`u^ε = η_ε ⋆[lsmul ℝ ℝ, volume] u`。

把 `mollify` 的定义式 `∫ y, η_ε(x - y) u(y)` 用
`integral_sub_left_eq_self` 作代换 `y ↦ x - y`，即得卷积的
`convolution_def` 形式 `∫ t, η_ε(t) • u(x - t)`。 -/
theorem mollify_eq_convolution (ε : ℝ) (hε : 0 < ε)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    mollify (n := n) ε hε u
      = molKernel (n := n) ε hε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u := by
  funext x
  simp only [mollify, convolution_lsmul, smul_eq_mul]
  simpa using (integral_sub_left_eq_self (fun t : EuclideanSpace ℝ (Fin n) =>
    molKernel (n := n) ε hε t * u (x - t)) volume x)

/-- 磨光保持常数。 -/
theorem integral_molKernel_sub (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (hε : 0 < ε) :
    ∫ y, molKernel (n := n) ε hε (x - y) = 1 := by
  rw [integral_sub_left_eq_self, integral_molKernel]

theorem mollify_const (ε : ℝ) (hε : 0 < ε) (c : ℝ) :
    mollify (n := n) ε hε (fun _ => c) = fun _ => c := by
  funext x
  simp only [mollify]
  rw [integral_mul_const, integral_molKernel_sub, one_mul]

/-- **磨光使函数光滑**（`theorem:ch05-光滑函数的局部逼近定理` 第一步）。

若 `u` 局部可积，则 `u^ε ∈ C^∞`。

证明：由 `mollify_eq_convolution`，`u^ε = η_ε ⋆ u`；`η_ε` 是 `C^∞`
且具紧支撑，`u` 局部可积，故由 Mathlib 的
`HasCompactSupport.contDiff_convolution_left` 得 `η_ε ⋆ u ∈ C^∞`。 -/
theorem mollify_contDiff {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LocallyIntegrable u volume) (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (mollify (n := n) ε hε u) := by
  rw [mollify_eq_convolution]
  exact HasCompactSupport.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (hasCompactSupport_molKernel ε hε) (contDiff_molKernel ε hε _) hu

/-- 磨光不扩大紧支撑（`theorem:ch05-光滑函数的局部逼近定理` 第二步）。

证明：`u^ε = η_ε ⋆ u`，两个因子都具紧支撑，故由
`HasCompactSupport.convolution` 得卷积具紧支撑。 -/
theorem mollify_hasCompactSupport {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : HasCompactSupport u) (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (mollify (n := n) ε hε u) := by
  rw [mollify_eq_convolution]
  exact HasCompactSupport.convolution (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (hasCompactSupport_molKernel ε hε) hc

/-- 若 `u` 在 `x` 的 `2ε` 邻域内为零，则 `u^ε(x) = 0`。

证明：`η_ε(x - y) ≠ 0` 迫使 `‖x - y‖ < 2ε`（`molKernel_eq_zero_of_le_dist`），
在该区域上 `u y = 0`，故被积函数恒为零。 -/
theorem mollify_eq_zero_of_eq_zero_on_ball {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin n)}
    (h : ∀ y, ‖x - y‖ < 2 * ε → u y = 0) : mollify (n := n) ε hε u x = 0 := by
  simp only [mollify]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  change molKernel (n := n) ε hε (x - y) * u y = 0
  by_cases hy : ‖x - y‖ < 2 * ε
  · rw [h y hy, mul_zero]
  · rw [molKernel_eq_zero_of_le_dist ε hε (le_of_not_gt hy), zero_mul]

/-! ### 磨光的 `L^p` 逼近（已移至 `LpTools.lean`）

`u^ε → u` 于 `L^p`（`1 ≤ p < ∞`）的证明需要三件 mathlib v4.36 没有的基础件：
**Jensen 型卷积 `L^p` 界**、**平移在 `L^p` 中的连续性**、以及二者的组合。
它们已在 `LpTools.lean` 中完整建立并通过验证：

* `lpTools_rpow_lintegral_mul_le`：概率密度下的幂平均（由 Hölder 推出）
* `lpTools_eLpNorm_mollify_le`：`‖u^ε‖_{L^p} ≤ ‖u‖_{L^p}`（卷积的 `L¹*L^p→L^p` 界）
* `lpTools_tendsto_eLpNorm_sub_translation`：`‖f(·-t) - f‖_{L^p} → 0`（`t → 0`）
* `lpTools_mollify_tendsto_Lp`：**`u^ε → u` 于 `L^p`**

因为本文件被 `LpTools.lean` 导入（`LpTools` 需要这里的 `mollify`），
该定理不能声明在本文件中（会造成循环导入），其陈述原样保留为

`lpTools_mollify_tendsto_Lp : 1 ≤ p → p ≠ ⊤ → MemLp u p volume →
  Tendsto (fun ε : {ε : ℝ // 0 < ε} => eLpNorm (fun x => mollify ε.1 ε.2 u x - u x) p volume)
    (atBot ⊓ principal {ε | ε.1 < 1}) (nhds 0)`

下游（`Approximation.lean`）请直接引用那一版本。 -/

end LeanProject.PDE
