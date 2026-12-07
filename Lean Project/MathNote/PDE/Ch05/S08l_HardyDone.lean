import MathNote.PDE.Ch05.S08k_Hardy
import MathNote.PDE.Inequalities.HardyGeneralP

/-!
# 第 5 章 §8 Hardy 不等式（散度定理路线，5 步）

对应 LaTeX：`contents/Chapter-05/section-08.tex` 第 123–250 行（`theorem:ch05-Hardy`）。

按 `S08k_Hardy.lean` 末尾确定的路线：对
`Z(x) = (1/r² − 1/‖x‖²) u(x)² x`
用一次散度定理。`Z` 在 `‖x‖ = r` 上恒为零，`div Z` 在 `n ≥ 3` 时绝对可积；
用光滑径向截断 `ψ_δ(x) = φ(‖x‖²/δ²)` 把球心挖掉后，边界项 `O(δ^{n-2}) → 0`。
只用到球的体积公式。

## 与修订后笔记「环域 `A_ε`」路线的等价性

修订后的笔记（`section-08.tex` 第 141–160 行）改为：在环域
`A_ε = B(0,r) \setminus \overline{B(0,ε)}` 上用 Green 恒等式，内边界项
`(1/ε) ∫_{∂B_ε} u² dS ≤ ω_{n-1} ‖u‖∞² ε^{n-2} → 0`（`n ≥ 3`），再令 `ε → 0⁺`。

Lean 不能直接写 `∂B_ε` 上的曲面积分（库中没有球面面积公式），改用**等价的光滑径向截断**：
取 `ψ_δ(x) = φ(‖x‖²/δ²)`（`φ` 在 `[0,1]` 上从 0 光滑过渡到 1），对 `ψ_δ Z` 在
`B(0,r)` 上用一次散度定理。`ψ_δ` 在 `‖x‖ ≥ δ` 上为 1、在球心邻域为 0，故

* 外边界 `∂B(0,r)` 上的边界项与笔记相同（`Z·ν = 0`，因为 `β(r) = 0`）；
* 笔记中 `∂B_ε` 上的内边界项被换成过渡区域 `{δ ≤ ‖x‖ ≤ 2δ}` 上的**体积分**，
  量级同样为 `O(δ^{n-2})`（`n ≥ 3`），`δ → 0` 时趋于 0。

因此两条路线给出同一个恒等式 `∫ div Z = 0`（`hardyBallDiv_integral_eq_zero`）；
差别只在「内边界项」的编码（曲面积分 vs 体积分），不是数学路线的改变。
笔记的 `ε` 对应 Lean 的 `δ`。

## 环境清单

| 步 | 内容 | 状态 |
|---|---|---|
| 1 | `Z` 各分量的导数与 `div Z` 的显式恒等式 | ✅ `hardyBallZ_div` |
| 2 | `div Z` 的绝对可积性（`n ≥ 3`） | ✅ `hardyBallDiv_integrableOn` |
| 3 | 控制收敛 `∫ ψ_δ div Z → ∫ div Z` 与 `O(δ^{n-2})` 估计 | ✅ `S08n_HardyEnd.lean` 的 `hardyBallDiv_integral_eq_zero` |
| 4 | 笔记 189–228 行的代数（`λ = 1/4`、`C = n/(2(n−2+√((n−3)(n−1))))`） | ✅ `hardyBall_ineq_of_divergence` |
| 5 | `H¹` 逼近 + Fatou（笔记 230 行） | ✅ `S08o_HardyOK.lean`（`C^∞(\overline{B(0,r)})` 情形）与 `S08p_HardyGen.lean`（一般 `H¹`） |
-/

open MeasureTheory Filter Metric
open scoped ENNReal Topology NNReal

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## 一、向量场 `Z` 与 `div Z` 的定义 -/

/-- `β(x) = 1/r² − 1/‖x‖²`（`x = 0` 处按 Lean 的除法约定取 `1/r²`）。 -/
noncomputable def hardyBallBeta (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (r ^ 2)⁻¹ - (‖x‖ ^ 2)⁻¹

/-- 向量场 `Z` 的第 `i` 个分量：`Zᵢ(x) = (1/r² − 1/‖x‖²) u(x)² xᵢ`。 -/
noncomputable def hardyBallZ (r : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  hardyBallBeta r x * u x ^ 2 * x i

/-- `div Z` 的显式表达式（Step 1 的结论）：
`n u²/r² − (n−2) u²/‖x‖² + 2 (1/r² − 1/‖x‖²) u (x·Du)`。 -/
noncomputable def hardyBallDiv (r : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (n : ℝ) * u x ^ 2 / r ^ 2 - ((n : ℝ) - 2) * u x ^ 2 / ‖x‖ ^ 2
    + 2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x

/-- `β` 在 `x ≠ 0` 处的导数：`Dβ(x)(v) = 2 ⟪x, v⟫ / ‖x‖⁴`。 -/
theorem hardyBallBeta_hasFDerivAt {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (hardyBallBeta r) (((2 : ℝ) * ((‖x‖ ^ 2)⁻¹) ^ 2) • innerSL ℝ x) x := by
  have hg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2)
      (2 • innerSL ℝ x) x :=
    hardyP_hasFDerivAt_norm_sq x
  have hgx : (‖x‖ ^ 2) ≠ 0 := by
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    positivity
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => (‖y‖ ^ 2)⁻¹)
      (((-2 : ℝ) * ((‖x‖ ^ 2)⁻¹) ^ 2) • innerSL ℝ x) x := by
    have h := (hasFDerivAt_inv (x := ‖x‖ ^ 2) hgx).comp x hg
    have heq : (ContinuousLinearMap.toSpanSingleton ℝ (-((‖x‖ ^ 2) ^ 2)⁻¹)).comp
        (2 • innerSL ℝ x) = (((-2 : ℝ) * ((‖x‖ ^ 2)⁻¹) ^ 2) • innerSL ℝ x) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
        ContinuousLinearMap.toSpanSingleton_apply]
      ring
    rwa [heq] at h
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => (r ^ 2)⁻¹ - (‖y‖ ^ 2)⁻¹)
      (((2 : ℝ) * ((‖x‖ ^ 2)⁻¹) ^ 2) • innerSL ℝ x) x := by
    have h := h2.const_sub ((r ^ 2)⁻¹)
    have hd : -((((-2 : ℝ) * ((‖x‖ ^ 2)⁻¹) ^ 2) • innerSL ℝ x))
        = ((2 : ℝ) * ((‖x‖ ^ 2)⁻¹) ^ 2) • innerSL ℝ x := by
      module
    rw [hd] at h
    exact h
  exact h3

/-- `β` 沿坐标方向 `eᵢ` 的偏导数：`∂ᵢβ(x) = 2 xᵢ/‖x‖⁴`（`x ≠ 0`）。 -/
theorem hardyBallBeta_fderiv_apply_single {r : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (i : Fin n) :
    (fderiv ℝ (hardyBallBeta r) x) (EuclideanSpace.single i (1 : ℝ))
      = 2 * ((‖x‖ ^ 2)⁻¹) ^ 2 * x i := by
  rw [(hardyBallBeta_hasFDerivAt (r := r) hx).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]

/-- **Step 1（`Z` 的分量导数）**：`Zᵢ` 沿 `eᵢ` 的偏导数。 -/
theorem hardyBallZ_fderiv_apply_single {r : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (hx : x ≠ 0) (i : Fin n) :
    (fderiv ℝ (hardyBallZ r u i) x) (EuclideanSpace.single i (1 : ℝ))
      = 2 * ((‖x‖ ^ 2)⁻¹) ^ 2 * x i * u x ^ 2 * x i
        + hardyBallBeta r x * (2 * u x * (fderiv ℝ u x) (EuclideanSpace.single i (1 : ℝ))) * x i
        + hardyBallBeta r x * u x ^ 2 := by
  have hβ : HasFDerivAt (hardyBallBeta r) (((2 : ℝ) * ((‖x‖ ^ 2)⁻¹) ^ 2) • innerSL ℝ x) x :=
    hardyBallBeta_hasFDerivAt hx
  have hu2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => u y ^ 2)
      ((2 * u x) • fderiv ℝ u x) x := by
    have h := (hasDerivAt_pow 2 (u x)).comp_hasFDerivAt x hu.hasFDerivAt
    simpa [Function.comp_def] using h
  have hxi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y i)
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) x :=
    hardyP_hasFDerivAt_coord i x
  have hmain : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) =>
      hardyBallBeta r y * u y ^ 2 * y i)
      ((hardyBallBeta r x * u x ^ 2) • innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
        + (x i) • ((hardyBallBeta r x) • ((2 * u x) • fderiv ℝ u x)
          + (u x ^ 2) • (((2 : ℝ) * ((‖x‖ ^ 2)⁻¹) ^ 2) • innerSL ℝ x))) x := by
    have hmul := hβ.mul hu2
    exact hmul.mul hxi
  have hfun : hardyBallZ r u i = fun y : EuclideanSpace ℝ (Fin n) =>
      hardyBallBeta r y * u y ^ 2 * y i := rfl
  rw [hfun, hmain.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, PiLp.single_apply, starRingEnd_apply, star_trivial, one_mul,
    reduceIte]
  ring

/-- **Step 1（散度恒等式）**：`∑ᵢ ∂ᵢZᵢ = div Z`（`x ≠ 0`）。 -/
theorem hardyBallZ_div {r : ℝ} (hr : 0 < r) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (hx : x ≠ 0) :
    ∑ i, (fderiv ℝ (hardyBallZ r u i) x) (EuclideanSpace.single i (1 : ℝ))
      = hardyBallDiv r u x := by
  classical
  have hsum : ∑ i, x i * (fderiv ℝ u x) (EuclideanSpace.single i (1 : ℝ))
      = (fderiv ℝ u x) x := by
    rw [clm_apply_eq_sum_single]
  have hsq : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
    have h := OrthonormalBasis.sum_sq_inner_right (EuclideanSpace.basisFun (Fin n) ℝ) x
    simpa [EuclideanSpace.inner_single_left] using h
  have hterm : ∀ i : Fin n,
      (fderiv ℝ (hardyBallZ r u i) x) (EuclideanSpace.single i (1 : ℝ))
        = 2 * ((‖x‖ ^ 2)⁻¹) ^ 2 * x i * u x ^ 2 * x i
          + hardyBallBeta r x * (2 * u x * (fderiv ℝ u x) (EuclideanSpace.single i (1 : ℝ))) * x i
          + hardyBallBeta r x * u x ^ 2 := fun i =>
    hardyBallZ_fderiv_apply_single hu hx i
  have h1 : ∑ i : Fin n, 2 * ((‖x‖ ^ 2)⁻¹) ^ 2 * x i * u x ^ 2 * x i
      = 2 * ((‖x‖ ^ 2)⁻¹) ^ 2 * u x ^ 2 * ‖x‖ ^ 2 := by
    rw [← hsq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have h2 : ∑ i : Fin n,
      hardyBallBeta r x * (2 * u x * (fderiv ℝ u x) (EuclideanSpace.single i (1 : ℝ))) * x i
      = hardyBallBeta r x * (2 * u x) * (fderiv ℝ u x) x := by
    rw [← hsum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have h3 : ∑ _i : Fin n, hardyBallBeta r x * u x ^ 2
      = (n : ℝ) * (hardyBallBeta r x * u x ^ 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [hterm, Finset.sum_add_distrib]
  rw [h1, h2, h3]
  have hx2 : ‖x‖ ^ 2 ≠ 0 := by
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    positivity
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne' 
  simp only [hardyBallDiv, hardyBallBeta]
  field_simp
  ring

/-! ## 二、Step 2：`div Z` 的绝对可积性 -/

section Step2

/-- 球上 `‖x‖⁻²` 的可积性（`n ≥ 3`）。 -/
theorem integrableOn_ball_inv_norm_sq [NeZero n] (hn : 3 ≤ n) {r : ℝ} :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => (‖x‖ ^ 2)⁻¹)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
  have h := integrableOn_ball_norm_rpow' (n := n) (β := -2) hn1 (by linarith) r
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-2 : ℝ))
      = fun x => (‖x‖ ^ 2)⁻¹ := by
    funext x
    rw [show (-2 : ℝ) = -(((2 : ℕ)) : ℝ) by norm_num,
      Real.rpow_neg (norm_nonneg x), Real.rpow_natCast]
  rwa [hfun] at h

/-- **Step 2 的点估计**：在球内（`x ≠ 0`）有
`|div Z x| ≤ n M²/r² + ((n−2)M² + 2 M M₁ r) ‖x‖⁻²`。 -/
theorem hardyBallDiv_abs_le [NeZero n] {r M M₁ : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 2 ≤ n)
    (hM : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ≤ M)
    (hM₁ : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖fderiv ℝ u x‖ ≤ M₁)
    (hM0 : 0 ≤ M) (hM₁0 : 0 ≤ M₁) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, x ≠ 0 →
      |hardyBallDiv r u x|
        ≤ (n : ℝ) * M ^ 2 * (r ^ 2)⁻¹ + (((n : ℝ) - 2) * M ^ 2 + 2 * M * M₁ * r)
            * (‖x‖ ^ 2)⁻¹ := by
  intro x hx hx0
  have hxr : ‖x‖ < r := by rwa [Metric.mem_ball, dist_zero_right] at hx
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hr : 0 < r := lt_trans hxn hxr
  have hx2 : (0 : ℝ) < ‖x‖ ^ 2 := by positivity
  have hr2 : (0 : ℝ) < r ^ 2 := by positivity
  have hu : |u x| ≤ M := hM x hx
  have hdu : ‖fderiv ℝ u x‖ ≤ M₁ := hM₁ x hx
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hβ : |hardyBallBeta r x| ≤ (‖x‖ ^ 2)⁻¹ := by
    have hle : (r ^ 2)⁻¹ ≤ (‖x‖ ^ 2)⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le hx2 (show ‖x‖ ^ 2 ≤ r ^ 2 by nlinarith)
    have hβ0 : hardyBallBeta r x ≤ 0 := by
      unfold hardyBallBeta
      linarith
    rw [abs_of_nonpos hβ0]
    unfold hardyBallBeta
    have hr2inv : (0 : ℝ) < (r ^ 2)⁻¹ := by positivity
    linarith
  have h1 : |(n : ℝ) * u x ^ 2 / r ^ 2| ≤ (n : ℝ) * M ^ 2 * (r ^ 2)⁻¹ := by
    rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos hr2,
      div_eq_mul_inv]
    have hM2 : |u x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
    gcongr
  have h2 : |((n : ℝ) - 2) * u x ^ 2 / ‖x‖ ^ 2| ≤ ((n : ℝ) - 2) * M ^ 2 * (‖x‖ ^ 2)⁻¹ := by
    rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 2),
      abs_of_pos hx2, div_eq_mul_inv]
    have hM2 : |u x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
    gcongr
  have h3 : |2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x|
      ≤ 2 * M * M₁ * (‖x‖ ^ 2)⁻¹ * ‖x‖ := by
    have hop : |(fderiv ℝ u x) x| ≤ M₁ * ‖x‖ := by
      calc |(fderiv ℝ u x) x| ≤ ‖fderiv ℝ u x‖ * ‖x‖ := (fderiv ℝ u x).le_opNorm x
        _ ≤ M₁ * ‖x‖ := by gcongr
    have h2' : (0 : ℝ) ≤ (‖x‖ ^ 2)⁻¹ := by positivity
    calc |2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x|
        = 2 * |hardyBallBeta r x| * |u x| * |(fderiv ℝ u x) x| := by
          rw [abs_mul, abs_mul, abs_mul, abs_two]
      _ ≤ 2 * (‖x‖ ^ 2)⁻¹ * M * (M₁ * ‖x‖) := by gcongr
      _ = 2 * M * M₁ * (‖x‖ ^ 2)⁻¹ * ‖x‖ := by ring
  have hsplit : |hardyBallDiv r u x|
      ≤ |(n : ℝ) * u x ^ 2 / r ^ 2| + |((n : ℝ) - 2) * u x ^ 2 / ‖x‖ ^ 2|
        + |2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x| := by
    have hsub : |(n : ℝ) * u x ^ 2 / r ^ 2 - ((n : ℝ) - 2) * u x ^ 2 / ‖x‖ ^ 2|
        ≤ |(n : ℝ) * u x ^ 2 / r ^ 2| + |((n : ℝ) - 2) * u x ^ 2 / ‖x‖ ^ 2| := by
      have h := abs_add_le ((n : ℝ) * u x ^ 2 / r ^ 2)
        (-(((n : ℝ) - 2) * u x ^ 2 / ‖x‖ ^ 2))
      simpa [sub_eq_add_neg, abs_neg] using h
    unfold hardyBallDiv
    calc |(n : ℝ) * u x ^ 2 / r ^ 2 - ((n : ℝ) - 2) * u x ^ 2 / ‖x‖ ^ 2
          + 2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x|
        ≤ |(n : ℝ) * u x ^ 2 / r ^ 2 - ((n : ℝ) - 2) * u x ^ 2 / ‖x‖ ^ 2|
          + |2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x| := abs_add_le _ _
      _ ≤ _ := by linarith [hsub]
  have hxle : ‖x‖ ≤ r := hxr.le
  have hcoef : 2 * M * M₁ * (‖x‖ ^ 2)⁻¹ * ‖x‖ ≤ 2 * M * M₁ * (‖x‖ ^ 2)⁻¹ * r := by
    have hnn : (0 : ℝ) ≤ 2 * M * M₁ * (‖x‖ ^ 2)⁻¹ := by positivity
    nlinarith [hxle, hnn]
  linarith

set_option maxHeartbeats 1000000 in
/-- **Step 2**：`div Z` 在球 `B(0,r)` 上绝对可积（`n ≥ 3`，`u`、`Du` 在球上有界）。

对应笔记第 185–187 行恒等式右侧三项的可积性：`u²/r²` 有界、`u²/‖x‖²`
由 `∫_B ‖x‖⁻² = ω_{n−1} r^{n−2}/(n−2)`（`n ≥ 3`）控制、
`u (x·Du)/‖x‖²` 由 `|x·Du| ≤ ‖x‖‖Du‖` 化为 `1/‖x‖`。 -/
theorem hardyBallDiv_integrableOn [NeZero n] {r M M₁ : ℝ} (hr : 0 < r) (hn : 3 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    (hM : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ≤ M)
    (hM₁ : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖fderiv ℝ u x‖ ≤ M₁)
    (hM0 : 0 ≤ M) (hM₁0 : 0 ≤ M₁) :
    IntegrableOn (hardyBallDiv r u) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume := by
  classical
  have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  have hmeas : AEStronglyMeasurable (hardyBallDiv r u)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) := by
    have hum : Measurable u := hu.continuous.measurable
    have hbetam : Measurable (hardyBallBeta (n := n) r) := by
      unfold hardyBallBeta
      exact measurable_const.sub ((measurable_norm.pow_const 2).inv)
    have hfdm : Measurable fun x : EuclideanSpace ℝ (Fin n) => (fderiv ℝ u x) x :=
      (hfd.clm_apply continuous_id).measurable
    have hm1 : Measurable fun x : EuclideanSpace ℝ (Fin n) =>
        (n : ℝ) * u x ^ 2 / r ^ 2 :=
      (measurable_const.mul (hum.pow_const 2)).div measurable_const
    have hm2 : Measurable fun x : EuclideanSpace ℝ (Fin n) =>
        ((n : ℝ) - 2) * u x ^ 2 / ‖x‖ ^ 2 :=
      (measurable_const.mul (hum.pow_const 2)).div (measurable_norm.pow_const 2)
    have hm3 : Measurable fun x : EuclideanSpace ℝ (Fin n) =>
        2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x :=
      ((measurable_const.mul hbetam).mul hum).mul hfdm
    have hm : Measurable (hardyBallDiv r u) := by
      unfold hardyBallDiv
      exact (hm1.sub hm2).add hm3
    exact hm.aestronglyMeasurable
  have hbase : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => (‖x‖ ^ 2)⁻¹)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume :=
    integrableOn_ball_inv_norm_sq (n := n) hn (r := r)
  have hconst : IntegrableOn
      (fun _ : EuclideanSpace ℝ (Fin n) => (n : ℝ) * M ^ 2 * (r ^ 2)⁻¹)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hH : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (n : ℝ) * M ^ 2 * (r ^ 2)⁻¹
        + (((n : ℝ) - 2) * M ^ 2 + 2 * M * M₁ * r) * (‖x‖ ^ 2)⁻¹)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) := by
    have h := hconst.add (hbase.const_mul (((n : ℝ) - 2) * M ^ 2 + 2 * M * M₁ * r))
    exact h
  refine hH.mono' hmeas ?_
  have hnull : (volume : Measure (EuclideanSpace ℝ (Fin n))) ({0} : Set _) = 0 :=
    measure_singleton 0
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with x hxball hxne
  exact hardyBallDiv_abs_le (n := n) (by omega) hM hM₁ hM0 hM₁0 x hxball hxne

end Step2


/-! ## 三、Step 4：笔记第 189–228 行的代数 -/

section Step4

/-- 笔记第 208–212 行的 `ε`：`ε = ((n−2) − √((n−3)(n−1)))/2`。 -/
noncomputable def hardyBallEps (n : ℕ) : ℝ :=
  ((n : ℝ) - 2 - Real.sqrt (((n : ℝ) - 3) * ((n : ℝ) - 1))) / 2

/-- 笔记第 222 行的 Hardy 常数 `C = n/(2(n−2+√((n−3)(n−1))))`。 -/
noncomputable def hardyBallC (n : ℕ) : ℝ :=
  (n : ℝ) / (2 * ((n : ℝ) - 2 + Real.sqrt (((n : ℝ) - 3) * ((n : ℝ) - 1))))

/-- `ε > 0`（`n ≥ 3`）：笔记第 208 行「因 `n ≥ 3`」的根据。 -/
theorem hardyBallEps_pos {n : ℕ} (hn : 3 ≤ n) : 0 < hardyBallEps n := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hprod : (0 : ℝ) ≤ ((n : ℝ) - 3) * ((n : ℝ) - 1) := by nlinarith
  have hlt : Real.sqrt (((n : ℝ) - 3) * ((n : ℝ) - 1)) < (n : ℝ) - 2 := by
    rw [Real.sqrt_lt' (by nlinarith)]
    nlinarith
  unfold hardyBallEps
  linarith

/-- `ε < n − 2`（`n ≥ 3`）：故 `n − 2 − ε > 0`，笔记第 204 行的移项合法。 -/
theorem hardyBallEps_lt {n : ℕ} (hn : 3 ≤ n) : hardyBallEps n < (n : ℝ) - 2 := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hprod : (0 : ℝ) ≤ ((n : ℝ) - 3) * ((n : ℝ) - 1) := by nlinarith
  have hs : (0 : ℝ) ≤ Real.sqrt (((n : ℝ) - 3) * ((n : ℝ) - 1)) := Real.sqrt_nonneg _
  unfold hardyBallEps
  linarith

/-- 笔记第 219 行：`λ = ε(n−2−ε) = 1/4`（取定的 `ε`）。 -/
theorem hardyBallEps_mul {n : ℕ} (hn : 3 ≤ n) :
    hardyBallEps n * ((n : ℝ) - 2 - hardyBallEps n) = 1 / 4 := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hprod : (0 : ℝ) ≤ ((n : ℝ) - 3) * ((n : ℝ) - 1) := by nlinarith
  have hs : Real.sqrt (((n : ℝ) - 3) * ((n : ℝ) - 1)) ^ 2
      = ((n : ℝ) - 3) * ((n : ℝ) - 1) := Real.sq_sqrt hprod
  unfold hardyBallEps
  nlinarith

/-- 笔记第 222 行：`C = nε`，即
`n/(2(n−2+√((n−3)(n−1)))) = n·ε`。 -/
theorem hardyBallC_eq {n : ℕ} (hn : 3 ≤ n) :
    hardyBallC n = (n : ℝ) * hardyBallEps n := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hprod : (0 : ℝ) ≤ ((n : ℝ) - 3) * ((n : ℝ) - 1) := by nlinarith
  have hs : Real.sqrt (((n : ℝ) - 3) * ((n : ℝ) - 1)) ^ 2
      = ((n : ℝ) - 3) * ((n : ℝ) - 1) := Real.sq_sqrt hprod
  have hkey : ((n : ℝ) - 2 - Real.sqrt (((n : ℝ) - 3) * ((n : ℝ) - 1)))
      * ((n : ℝ) - 2 + Real.sqrt (((n : ℝ) - 3) * ((n : ℝ) - 1))) = 1 := by
    nlinarith
  have hpos : (0 : ℝ) < (n : ℝ) - 2 + Real.sqrt (((n : ℝ) - 3) * ((n : ℝ) - 1)) := by
    have hs' := Real.sqrt_nonneg (((n : ℝ) - 3) * ((n : ℝ) - 1))
    linarith
  unfold hardyBallC hardyBallEps
  field_simp
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **Step 4（笔记 189–228 行的代数）**：由散度恒等式
`(n−2)∫u²/‖x‖² = (n/r²)∫u² + ∫2βu(x·Du)`
推出 Hardy 不等式
`∫u²/‖x‖² ≤ 4∫(‖Du‖² + C u²/r²)`。

证明按笔记：带 `ε` 的 Cauchy 不等式（第 189–194 行）→ 移项（第 202–207 行）→
取 `λ = ε(n−2−ε) = 1/4`（第 208–219 行）→ `C = nε`（第 220–228 行）。 -/
theorem hardyBall_ineq_of_divergence {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : IntegrableOn (fun x => u x ^ 2 / ‖x‖ ^ 2) (Metric.ball 0 r) volume)
    (hB : IntegrableOn (fun x => ‖fderiv ℝ u x‖ ^ 2) (Metric.ball 0 r) volume)
    (hD : IntegrableOn (fun x => u x ^ 2) (Metric.ball 0 r) volume)
    (hE : IntegrableOn (fun x => 2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x)
      (Metric.ball 0 r) volume)
    (hId : ((n : ℝ) - 2) * (∫ x in Metric.ball 0 r, u x ^ 2 / ‖x‖ ^ 2)
      = (n : ℝ) / r ^ 2 * (∫ x in Metric.ball 0 r, u x ^ 2)
        + (∫ x in Metric.ball 0 r, 2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x)) :
    ∫ x in Metric.ball 0 r, u x ^ 2 / ‖x‖ ^ 2
      ≤ 4 * ∫ x in Metric.ball 0 r,
          (‖fderiv ℝ u x‖ ^ 2 + hardyBallC n * u x ^ 2 / r ^ 2) := by
  classical
  letI : NeZero n := ⟨by omega⟩
  set ε := hardyBallEps n with hεdef
  have hε0 : 0 < ε := hardyBallEps_pos hn
  have hεlt : ε < (n : ℝ) - 2 := hardyBallEps_lt hn
  have hlam : ε * ((n : ℝ) - 2 - ε) = 1 / 4 := hardyBallEps_mul hn
  have hCeq : hardyBallC n = (n : ℝ) * ε := hardyBallC_eq hn
  have hr2 : (0 : ℝ) < r ^ 2 := by positivity
  -- ── 带 `ε` 的 Cauchy 不等式（笔记第 189–194 行）
  have htwo : ∀ a b : ℝ, 2 * a * b ≤ ε * a ^ 2 + b ^ 2 / ε := by
    intro a b
    have hnn : 0 ≤ ε * (a - b / ε) ^ 2 := by positivity
    have hεne : ε ≠ 0 := hε0.ne'
    field_simp at hnn ⊢
    nlinarith [hnn]
  -- ── 逐点估计（笔记第 190–193 行）
  have hpt : ∀ᵐ x ∂(volume.restrict (Metric.ball 0 r)),
      2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x
        ≤ ε * (u x ^ 2 / ‖x‖ ^ 2) + (1 / ε) * ‖fderiv ℝ u x‖ ^ 2 := by
    have hnull : (volume : Measure (EuclideanSpace ℝ (Fin n))) ({0} : Set _) = 0 :=
      measure_singleton 0
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with x hxball hxne
    have hxr : ‖x‖ < r := by rwa [Metric.mem_ball, dist_zero_right] at hxball
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    have hx2 : (0 : ℝ) < ‖x‖ ^ 2 := by positivity
    have hβ0 : hardyBallBeta r x ≤ 0 := by
      unfold hardyBallBeta
      have hle : (r ^ 2)⁻¹ ≤ (‖x‖ ^ 2)⁻¹ := by
        simpa [one_div] using
          one_div_le_one_div_of_le hx2 (show ‖x‖ ^ 2 ≤ r ^ 2 by nlinarith)
      linarith
    have hβabs : -hardyBallBeta r x ≤ (‖x‖ ^ 2)⁻¹ := by
      unfold hardyBallBeta
      have hle : (r ^ 2)⁻¹ ≤ (‖x‖ ^ 2)⁻¹ := by
        simpa [one_div] using
          one_div_le_one_div_of_le hx2 (show ‖x‖ ^ 2 ≤ r ^ 2 by nlinarith)
      have hr2inv : (0 : ℝ) < (r ^ 2)⁻¹ := by positivity
      linarith
    have hβ0nn : (0 : ℝ) ≤ -hardyBallBeta r x := by linarith
    have hop : |(fderiv ℝ u x) x| ≤ ‖fderiv ℝ u x‖ * ‖x‖ := (fderiv ℝ u x).le_opNorm x
    -- 第一段：`2βu(x·Du) ≤ 2 (|u|/‖x‖) ‖Du‖`
    have hstep1 : 2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x
        ≤ 2 * (|u x| / ‖x‖) * ‖fderiv ℝ u x‖ := by
      have h1 : 2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x
          ≤ |2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x| := le_abs_self _
      have h2 : |2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x|
          = 2 * (-hardyBallBeta r x) * |u x| * |(fderiv ℝ u x) x| := by
        have hβabs' : |hardyBallBeta r x| = -hardyBallBeta r x := abs_of_nonpos hβ0
        calc |2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x|
            = 2 * |hardyBallBeta r x| * |u x| * |(fderiv ℝ u x) x| := by
              rw [show (2 : ℝ) * hardyBallBeta r x * u x * (fderiv ℝ u x) x
                  = 2 * hardyBallBeta r x * (u x * (fderiv ℝ u x) x) by ring]
              simp only [abs_mul, abs_two]
              ring
          _ = 2 * (-hardyBallBeta r x) * |u x| * |(fderiv ℝ u x) x| := by rw [hβabs']
      have h3 : 2 * (-hardyBallBeta r x) * |u x| * |(fderiv ℝ u x) x|
          ≤ 2 * ((‖x‖ ^ 2)⁻¹) * |u x| * (‖fderiv ℝ u x‖ * ‖x‖) := by
        have hA1 : 2 * (-hardyBallBeta r x) ≤ 2 * ((‖x‖ ^ 2)⁻¹) := by
          nlinarith [hβabs]
        have hA2 : (0 : ℝ) ≤ |u x| := abs_nonneg _
        have hA3 : (0 : ℝ) ≤ ‖fderiv ℝ u x‖ * ‖x‖ := by positivity
        calc 2 * (-hardyBallBeta r x) * |u x| * |(fderiv ℝ u x) x|
            ≤ 2 * (-hardyBallBeta r x) * |u x| * (‖fderiv ℝ u x‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left hop (by positivity)
          _ ≤ 2 * ((‖x‖ ^ 2)⁻¹) * |u x| * (‖fderiv ℝ u x‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA1 hA2) hA3
      have h4 : 2 * ((‖x‖ ^ 2)⁻¹) * |u x| * (‖fderiv ℝ u x‖ * ‖x‖)
          = 2 * (|u x| / ‖x‖) * ‖fderiv ℝ u x‖ := by
        field_simp
      linarith [h1, h2, h3, h4]
    -- 第二段：Cauchy（笔记第 193 行）
    have hstep2 : 2 * (|u x| / ‖x‖) * ‖fderiv ℝ u x‖
        ≤ ε * (u x ^ 2 / ‖x‖ ^ 2) + (1 / ε) * ‖fderiv ℝ u x‖ ^ 2 := by
      have h := htwo (|u x| / ‖x‖) ‖fderiv ℝ u x‖
      have hsq : (|u x| / ‖x‖) ^ 2 = u x ^ 2 / ‖x‖ ^ 2 := by
        rw [div_pow, sq_abs]
      rw [hsq] at h
      calc 2 * (|u x| / ‖x‖) * ‖fderiv ℝ u x‖
          = 2 * (|u x| / ‖x‖) * ‖fderiv ℝ u x‖ := rfl
        _ ≤ ε * (u x ^ 2 / ‖x‖ ^ 2) + ‖fderiv ℝ u x‖ ^ 2 / ε := h
        _ = ε * (u x ^ 2 / ‖x‖ ^ 2) + (1 / ε) * ‖fderiv ℝ u x‖ ^ 2 := by
            rw [div_eq_mul_inv]
            ring
    linarith [hstep1, hstep2]
  -- ── 积分形式（笔记第 195–207 行）
  have hAint : IntegrableOn (fun x => ε * (u x ^ 2 / ‖x‖ ^ 2)) (Metric.ball 0 r) volume :=
    hA.const_mul ε
  have hBint : IntegrableOn (fun x => (1 / ε) * ‖fderiv ℝ u x‖ ^ 2)
      (Metric.ball 0 r) volume := hB.const_mul (1 / ε)
  have hE_le : (∫ x in Metric.ball 0 r,
        2 * hardyBallBeta r x * u x * (fderiv ℝ u x) x)
      ≤ ε * (∫ x in Metric.ball 0 r, u x ^ 2 / ‖x‖ ^ 2)
        + (1 / ε) * (∫ x in Metric.ball 0 r, ‖fderiv ℝ u x‖ ^ 2) := by
    have h := integral_mono_ae hE (hAint.add hBint) hpt
    simp only [Pi.add_apply] at h
    rw [integral_add hAint hBint, integral_const_mul, integral_const_mul] at h
    exact h
  -- 非负性
  have hAnn : 0 ≤ ∫ x in Metric.ball 0 r, u x ^ 2 / ‖x‖ ^ 2 :=
    integral_nonneg fun x => by positivity
  have hBnn : 0 ≤ ∫ x in Metric.ball 0 r, ‖fderiv ℝ u x‖ ^ 2 :=
    integral_nonneg fun x => by positivity
  have hDnn : 0 ≤ ∫ x in Metric.ball 0 r, u x ^ 2 :=
    integral_nonneg fun x => by positivity
  -- ── 移项与常数优化（笔记第 202–228 行）
  have hmain : ε * ((n : ℝ) - 2 - ε) * (∫ x in Metric.ball 0 r, u x ^ 2 / ‖x‖ ^ 2)
      ≤ (∫ x in Metric.ball 0 r, ‖fderiv ℝ u x‖ ^ 2)
        + (n : ℝ) * ε / r ^ 2 * (∫ x in Metric.ball 0 r, u x ^ 2) := by
    have h1 : ((n : ℝ) - 2) * (∫ x in Metric.ball 0 r, u x ^ 2 / ‖x‖ ^ 2)
        ≤ (n : ℝ) / r ^ 2 * (∫ x in Metric.ball 0 r, u x ^ 2)
          + (ε * (∫ x in Metric.ball 0 r, u x ^ 2 / ‖x‖ ^ 2)
            + (1 / ε) * (∫ x in Metric.ball 0 r, ‖fderiv ℝ u x‖ ^ 2)) := by
      rw [hId]
      exact add_le_add_right hE_le ((n : ℝ) / r ^ 2 * ∫ x in Metric.ball 0 r, u x ^ 2)
    -- 移项：`(n−2−ε)A ≤ (n/r²)D + (1/ε)B`（笔记第 202–207 行）
    have hsub : ((n : ℝ) - 2 - ε) * (∫ x in Metric.ball 0 r, u x ^ 2 / ‖x‖ ^ 2)
        ≤ (n : ℝ) / r ^ 2 * (∫ x in Metric.ball 0 r, u x ^ 2)
          + (1 / ε) * (∫ x in Metric.ball 0 r, ‖fderiv ℝ u x‖ ^ 2) := by
      nlinarith [h1, hAnn]
    -- 乘 `ε > 0`
    have h2 := mul_le_mul_of_nonneg_left hsub hε0.le
    have h3 : ε * ((n : ℝ) / r ^ 2 * (∫ x in Metric.ball 0 r, u x ^ 2)
          + (1 / ε) * (∫ x in Metric.ball 0 r, ‖fderiv ℝ u x‖ ^ 2))
        = (n : ℝ) * ε / r ^ 2 * (∫ x in Metric.ball 0 r, u x ^ 2)
          + (∫ x in Metric.ball 0 r, ‖fderiv ℝ u x‖ ^ 2) := by
      field_simp
    rw [h3] at h2
    have h4 : ε * (((n : ℝ) - 2 - ε) * (∫ x in Metric.ball 0 r, u x ^ 2 / ‖x‖ ^ 2))
        = ε * ((n : ℝ) - 2 - ε) * (∫ x in Metric.ball 0 r, u x ^ 2 / ‖x‖ ^ 2) := by
      ring
    linarith [h2, h4]
  have hlam' : ε * ((n : ℝ) - 2 - ε) = 1 / 4 := hlam
  -- 由 `λ A ≤ B + (nε/r²) D` 得 `A ≤ 4B + 4 nε D / r²`
  have hfinal : ∫ x in Metric.ball 0 r, u x ^ 2 / ‖x‖ ^ 2
      ≤ 4 * (∫ x in Metric.ball 0 r, ‖fderiv ℝ u x‖ ^ 2)
        + 4 * hardyBallC n * (∫ x in Metric.ball 0 r, u x ^ 2) / r ^ 2 := by
    have h4 : (1 / 4 : ℝ) * (∫ x in Metric.ball 0 r, u x ^ 2 / ‖x‖ ^ 2)
        ≤ (∫ x in Metric.ball 0 r, ‖fderiv ℝ u x‖ ^ 2)
          + (n : ℝ) * ε / r ^ 2 * (∫ x in Metric.ball 0 r, u x ^ 2) := by
      rw [← hlam']
      exact hmain
    have h5 : (∫ x in Metric.ball 0 r, u x ^ 2 / ‖x‖ ^ 2)
        ≤ 4 * ((∫ x in Metric.ball 0 r, ‖fderiv ℝ u x‖ ^ 2)
          + (n : ℝ) * ε / r ^ 2 * (∫ x in Metric.ball 0 r, u x ^ 2)) := by
      nlinarith [h4]
    have h6 : (n : ℝ) * ε = hardyBallC n := hCeq.symm
    have h5' : (∫ x in Metric.ball 0 r, u x ^ 2 / ‖x‖ ^ 2)
        ≤ 4 * ((∫ x in Metric.ball 0 r, ‖fderiv ℝ u x‖ ^ 2)
          + hardyBallC n / r ^ 2 * (∫ x in Metric.ball 0 r, u x ^ 2)) := by
      refine h5.trans_eq ?_
      rw [h6]
    have h5'' : 4 * ((∫ x in Metric.ball 0 r, ‖fderiv ℝ u x‖ ^ 2)
          + hardyBallC n / r ^ 2 * (∫ x in Metric.ball 0 r, u x ^ 2))
        = 4 * (∫ x in Metric.ball 0 r, ‖fderiv ℝ u x‖ ^ 2)
          + 4 * hardyBallC n * (∫ x in Metric.ball 0 r, u x ^ 2) / r ^ 2 := by
      ring
    rw [h5''] at h5'
    exact h5' 
  -- ── 右端的积分拆分
  have hInt2 : IntegrableOn (fun x => hardyBallC n * u x ^ 2 / r ^ 2)
      (Metric.ball 0 r) volume := by
    have h := hD.const_mul (hardyBallC n / r ^ 2)
    refine h.congr ?_
    filter_upwards with x
    ring
  have hsplit : (∫ x in Metric.ball 0 r,
        (‖fderiv ℝ u x‖ ^ 2 + hardyBallC n * u x ^ 2 / r ^ 2))
      = (∫ x in Metric.ball 0 r, ‖fderiv ℝ u x‖ ^ 2)
        + hardyBallC n / r ^ 2 * (∫ x in Metric.ball 0 r, u x ^ 2) := by
    have h1 : (∫ x in Metric.ball 0 r,
        (‖fderiv ℝ u x‖ ^ 2 + hardyBallC n * u x ^ 2 / r ^ 2))
        = (∫ x in Metric.ball 0 r, ‖fderiv ℝ u x‖ ^ 2)
          + ∫ x in Metric.ball 0 r, hardyBallC n * u x ^ 2 / r ^ 2 :=
      integral_add hB hInt2
    have h2 : (∫ x in Metric.ball 0 r, hardyBallC n * u x ^ 2 / r ^ 2)
        = hardyBallC n / r ^ 2 * (∫ x in Metric.ball 0 r, u x ^ 2) := by
      have hfun : (fun x : EuclideanSpace ℝ (Fin n) => hardyBallC n * u x ^ 2 / r ^ 2)
          = fun x => (hardyBallC n / r ^ 2) * u x ^ 2 := by
        funext x
        ring
      rw [hfun]
      exact integral_const_mul (hardyBallC n / r ^ 2)
        (fun x : EuclideanSpace ℝ (Fin n) => u x ^ 2)
    rw [h1, h2]
  rw [hsplit]
  have h7 : 4 * ((∫ x in Metric.ball 0 r, ‖fderiv ℝ u x‖ ^ 2)
        + hardyBallC n / r ^ 2 * (∫ x in Metric.ball 0 r, u x ^ 2))
      = 4 * (∫ x in Metric.ball 0 r, ‖fderiv ℝ u x‖ ^ 2)
        + 4 * hardyBallC n * (∫ x in Metric.ball 0 r, u x ^ 2) / r ^ 2 := by ring
  rw [h7]
  exact hfinal

end Step4

/-! ## 后续文件

第 3 步的两个极限由 `S08n_HardyEnd.lean` 完成（`hardyBallDiv_integral_eq_zero`）；
第 5 步的 `C^∞(\overline{B(0,r)})` 情形在 `S08o_HardyOK.lean`，一般 `H¹` 情形在
`S08p_HardyGen.lean`（`theorem_ch05_Hardy`）。 -/

end

end LeanProject.PDE
