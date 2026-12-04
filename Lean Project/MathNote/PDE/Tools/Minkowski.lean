import MathNote.PDE.Tools.LpTimeDense

/-!
# 加权 Jensen 不等式与 Minkowski 积分不等式（Evans §5.9 磨光的范数内核）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更多微积分` 的证明）。

## 一、为什么要这一节

`moreCalculus` 的 Lions–Magenes 证明在 `V = H^1_0(Ω)` 中磨光：
`U_ε t = ∫ s, ρ_ε(t - s) • U s ds`。要证 `U_ε → U` 于 `L²(0,T;V)`，
核心估计是**磨光的范数压缩**

`‖U_ε t - U t‖² ≤ ∫ s, ρ_ε(t - s) ‖U s - U t‖² ds`，

它把「对向量值函数积分后再取范数」化成「对**实值**函数 `‖U s - U t‖²` 积分」。
后者的可测性、Tonelli、换元全在实值 Lebesgue 积分里做，
**不需要** `X` 上的可测空间结构（`X` 只有 `NormedAddCommGroup` + `NormedSpace ℝ`），
这正是当前基础设施能承受的路线。

这条不等式就是 $r = 2$、权重为概率密度时的 **Minkowski 积分不等式**
（等价说法：`L²` 范数对 Bochner 积分是凸的）。数学内容分两层：

1. `‖∫ ρ • G‖ ≤ ∫ ‖ρ • G‖ = ∫ ρ ‖G‖`（Bochner 积分的三角不等式，mathlib 已有）；
2. `(∫ ρ ‖G‖)² ≤ ∫ ρ ‖G‖²`（概率权重下的 Jensen / 加权 Cauchy–Schwarz）。

第 2 层 mathlib v4.36 **没有**（已 grep 确认：`MeasureTheory` 里只有不带权重的
`ConvexOn.map_integral_le`，它要求 `IsProbabilityMeasure μ`，而磨光用的是
`volume.withDensity ρ` 这种带权形式）。本节用**方差恒等式**直接证第 2 层，
避开 `withDensity` 与凸性 Jensen：

`0 ≤ ∫ ρ (f - c)² = ∫ ρ f² - 2c ∫ ρ f + c² ∫ ρ`，

取 `c = (∫ ρ f) / (∫ ρ)` 即得 `(∫ ρ f)² ≤ (∫ ρ) (∫ ρ f²)`；
归一化 `∫ ρ = 1` 时就是 `(∫ ρ f)² ≤ ∫ ρ f²`。

## 二、本文件交付的定理（全部零 `sorry`）

| 名称 | 内容 |
|---|---|
| `mink_integral_variance_eq` | 方差恒等式 `∫ ρ (f - c)² = ∫ρf² - 2c∫ρf + c²∫ρ` |
| `mink_integral_mul_sq_le` | 加权 Cauchy–Schwarz `(∫ρf)² ≤ (∫ρ)(∫ρf²)` |
| `mink_integral_mul_sq_le_one` | 归一化形式：`∫ρ = 1` 时 `(∫ρf)² ≤ ∫ρf²` |
| `mink_norm_integral_sq_le` | **范数形式（磨光实际使用的版本）**：`‖∫ ρ • G‖² ≤ ∫ ρ ‖G‖²` |

## 三、与 Evans 原文「Minkowski」陈述的关系

Evans 用的形式是
`‖∫_α f(α) • g(α) dμ‖_{L^r} ≤ ∫_α ‖g(α)‖_{L^r} dμ`（`f ≥ 0`、`∫ f = 1`）。
本项目需要的值域是 `V`（不是 `L^r`），范数是 `V` 的范数，故上表最后一条就是它在
$r = 2$、概率权重下的**逐字对应物**：外层范数是 `V` 的范数，内层是实值积分。
一般 $r \ge 1$ 的加权 Jensen 由 Hölder（`integral_mul_le_Lp_mul_Lq`，指数对
$r$ 与 $r/(r-1)$）给出 `(∫ρf)^r ≤ ∫ρf^r`，本节不需要，故未展开。
-/

open MeasureTheory Filter
open scoped Topology ENNReal Pointwise

namespace LeanProject.PDE

namespace otherSpaces

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-! ## 一、方差恒等式 -/

/-- **方差恒等式**（加权 Jensen 的代数内核）：

`∫ ρ (f - c)² = ∫ ρ f² - 2 c ∫ ρ f + c² ∫ ρ`。

证明是逐点展开 `ρ (f - c)² = ρ f² - 2c (ρ f) + c² ρ`（`ring`），
再用积分的线性性。三块的可积性是线性性的前提：
`ρ f²`、`ρ f`、`ρ` 分别可积。 -/
theorem mink_integral_variance_eq {ρ f : α → ℝ} {c : ℝ}
    (hρi : Integrable ρ μ) (h1 : Integrable (fun x => ρ x * f x) μ)
    (h2 : Integrable (fun x => ρ x * (f x) ^ 2) μ) :
    ∫ x, ρ x * (f x - c) ^ 2 ∂μ =
      (∫ x, ρ x * (f x) ^ 2 ∂μ) - 2 * c * (∫ x, ρ x * f x ∂μ) + c ^ 2 * ∫ x, ρ x ∂μ := by
  have hEq : (fun x => ρ x * (f x - c) ^ 2) =ᵐ[μ]
      fun x => (ρ x * (f x) ^ 2 - (2 * c) * (ρ x * f x)) + c ^ 2 * ρ x :=
    ae_of_all _ fun x => by ring
  rw [integral_congr_ae hEq]
  have hB : Integrable (fun x => (2 * c) * (ρ x * f x)) μ := h1.const_mul (2 * c)
  have hC : Integrable (fun x => c ^ 2 * ρ x) μ := hρi.const_mul (c ^ 2)
  have hsub : Integrable (fun x => ρ x * (f x) ^ 2 - (2 * c) * (ρ x * f x)) μ := h2.sub hB
  calc ∫ x, (ρ x * (f x) ^ 2 - (2 * c) * (ρ x * f x)) + c ^ 2 * ρ x ∂μ
      = (∫ x, ρ x * (f x) ^ 2 - (2 * c) * (ρ x * f x) ∂μ) + ∫ x, c ^ 2 * ρ x ∂μ :=
        integral_add hsub hC
    _ = ((∫ x, ρ x * (f x) ^ 2 ∂μ) - ∫ x, (2 * c) * (ρ x * f x) ∂μ) + ∫ x, c ^ 2 * ρ x ∂μ := by
        rw [integral_sub h2 hB]
    _ = ((∫ x, ρ x * (f x) ^ 2 ∂μ) - 2 * c * (∫ x, ρ x * f x ∂μ)) + c ^ 2 * ∫ x, ρ x ∂μ := by
        rw [integral_const_mul, integral_const_mul]
    _ = (∫ x, ρ x * (f x) ^ 2 ∂μ) - 2 * c * (∫ x, ρ x * f x ∂μ) + c ^ 2 * ∫ x, ρ x ∂μ := rfl

/-! ## 二、加权 Cauchy–Schwarz（Minkowski 的实值内核） -/

/-- **加权 Cauchy–Schwarz**：`(∫ ρ f)² ≤ (∫ ρ) (∫ ρ f²)`，其中 `ρ ≥ 0`。

这不是 `ρ` 归一化后的形式；归一化版本见 `mink_integral_mul_sq_le_one`。
证明用方差恒等式：对一切 `c : ℝ` 有
`0 ≤ ∫ ρ (f - c)² = ∫ρf² - 2c ∫ρf + c² ∫ρ`。

* 若 `A := ∫ ρ = 0`：`A ≥ 0` 迫使 `A = 0`；把 `c = (F + 1)/(2I)`（`I := ∫ρf ≠ 0`）
  代入得 `0 ≤ F - (F+1) = -1`，矛盾，故 `I = 0`，两边都是 `0`；
* 若 `A > 0`：取 `c = I/A` 得 `0 ≤ F - I²/A`，即 `I² ≤ A F`。 -/
theorem mink_integral_mul_sq_le {ρ f : α → ℝ}
    (hρ : 0 ≤ᵐ[μ] ρ) (hρi : Integrable ρ μ)
    (h1 : Integrable (fun x => ρ x * f x) μ)
    (h2 : Integrable (fun x => ρ x * (f x) ^ 2) μ) :
    (∫ x, ρ x * f x ∂μ) ^ 2 ≤ (∫ x, ρ x ∂μ) * ∫ x, ρ x * (f x) ^ 2 ∂μ := by
  have hnn : ∀ c : ℝ, 0 ≤ ∫ x, ρ x * (f x - c) ^ 2 ∂μ := fun c =>
    integral_nonneg_of_ae (hρ.mono fun x hx => mul_nonneg hx (sq_nonneg _))
  set A : ℝ := ∫ x, ρ x ∂μ with hA
  set I : ℝ := ∫ x, ρ x * f x ∂μ with hI
  set F : ℝ := ∫ x, ρ x * (f x) ^ 2 ∂μ with hF
  -- 对一切 `c`：`F - 2cI + c²A ≥ 0`
  have key : ∀ c : ℝ, 0 ≤ F - 2 * c * I + c ^ 2 * A := by
    intro c
    have h := hnn c
    rwa [mink_integral_variance_eq hρi h1 h2] at h
  have hA0 : 0 ≤ A := hA ▸ integral_nonneg_of_ae hρ
  rcases eq_or_lt_of_le hA0 with hAe | hApos
  · -- `A = 0`：先证 `I = 0`
    rw [← hAe] at key ⊢
    have hI0 : I = 0 := by
      by_contra hne
      have h := key ((F + 1) / (2 * I))
      have h2c : 2 * ((F + 1) / (2 * I)) * I = F + 1 := by
        field_simp
      have hzero : ((F + 1) / (2 * I)) ^ 2 * 0 = 0 := by ring
      rw [hzero] at h
      linarith
    rw [hI0]
    simp
  · -- `A > 0`：取 `c = I / A`
    have hAne : A ≠ 0 := ne_of_gt hApos
    have h := key (I / A)
    have h2c : 2 * (I / A) * I - (I / A) ^ 2 * A = I ^ 2 / A := by
      field_simp
      ring
    have hle : I ^ 2 / A ≤ F := by linarith
    calc I ^ 2 = I ^ 2 / A * A := by field_simp
      _ ≤ F * A := mul_le_mul_of_nonneg_right hle hApos.le
      _ = A * F := by ring

/-- **加权 Cauchy–Schwarz（归一化形式）**：`ρ ≥ 0`、`∫ ρ = 1` 时
`(∫ ρ f)² ≤ ∫ ρ f²`。

这是「`L²` 范数对概率权重下的 Bochner 积分是凸的」的实值内核，
也是磨光估计 `‖U_ε t - U t‖ ≤ ∫ ρ_ε ‖U s - U t‖` 之后直接用的一步。 -/
theorem mink_integral_mul_sq_le_one {ρ f : α → ℝ}
    (hρ : 0 ≤ᵐ[μ] ρ) (hρ1 : ∫ x, ρ x ∂μ = 1) (hρi : Integrable ρ μ)
    (h1 : Integrable (fun x => ρ x * f x) μ)
    (h2 : Integrable (fun x => ρ x * (f x) ^ 2) μ) :
    (∫ x, ρ x * f x ∂μ) ^ 2 ≤ ∫ x, ρ x * (f x) ^ 2 ∂μ := by
  have h := mink_integral_mul_sq_le (μ := μ) hρ hρi h1 h2
  rwa [hρ1, one_mul] at h

/-! ## 三、范数形式（磨光实际使用的版本） -/

/-- **Minkowski 积分不等式（`r = 2`、概率权重、值域为赋范空间）**：

设 `ρ : α → ℝ` 满足 `ρ ≥ 0`、`∫ ρ = 1`、`ρ` 可积，`G : α → X` 使
`ρ • G` 与 `x ↦ ρ x * ‖G x‖²` 都可积，则

`‖∫ x, ρ x • G x ∂μ‖² ≤ ∫ x, ρ x * ‖G x‖² ∂μ`。

证明：`‖∫ ρ•G‖ ≤ ∫ ‖ρ•G‖ = ∫ ρ‖G‖`（三角不等式 + `ρ ≥ 0`），
再对实值函数 `‖G‖` 用归一化加权 Cauchy–Schwarz。

`X` 只需 `NormedAddCommGroup` + `NormedSpace ℝ`，**不需要** `X` 上的可测空间结构，
也不需要 `ContinuousENorm X`（后者在 `V* = E →L[ℝ] ℝ` 上无法自动合成，
见 `GelfandDeriv.osp_vstarContinuousENorm` 的说明）。 -/
theorem mink_norm_integral_sq_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ρ : α → ℝ} {G : α → X}
    (hρ : 0 ≤ᵐ[μ] ρ) (hρ1 : ∫ x, ρ x ∂μ = 1) (hρi : Integrable ρ μ)
    (hGi : Integrable (fun x => ρ x • G x) μ)
    (hG2 : Integrable (fun x => ρ x * ‖G x‖ ^ 2) μ) :
    ‖∫ x, ρ x • G x ∂μ‖ ^ 2 ≤ ∫ x, ρ x * ‖G x‖ ^ 2 ∂μ := by
  have hpoint : ∀ᵐ x ∂μ, ‖ρ x • G x‖ = ρ x * ‖G x‖ :=
    hρ.mono fun x hx => by rw [norm_smul, Real.norm_of_nonneg hx]
  have hI1 : Integrable (fun x => ρ x * ‖G x‖) μ := hGi.norm.congr hpoint
  have h1 : ‖∫ x, ρ x • G x ∂μ‖ ≤ ∫ x, ρ x * ‖G x‖ ∂μ :=
    (norm_integral_le_integral_norm (fun x => ρ x • G x)).trans_eq
      (integral_congr_ae hpoint)
  have h2 : (∫ x, ρ x * ‖G x‖ ∂μ) ^ 2 ≤ ∫ x, ρ x * ‖G x‖ ^ 2 ∂μ :=
    mink_integral_mul_sq_le_one (μ := μ) (ρ := ρ) (f := fun x => ‖G x‖) hρ hρ1 hρi hI1 hG2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

end otherSpaces

end LeanProject.PDE
