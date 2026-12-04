import Mathlib
import MathNote.PDE.WeakDeriv.Sobolev
import MathNote.PDE.WeakDeriv.SobolevBasic
import MathNote.PDE.Approximation.Approximation
import MathNote.PDE.Tools.LpTools
import MathNote.PDE.Inequalities.SobolevInequality

/-!
# Hardy 不等式（Evans §5.8.2）

对应 LaTeX：`Chapter-05/section-08.tex` 中 `theorem:ch05-Hardy`。

## 定理

设 `n ≥ 3`、`r > 0`、`u ∈ H¹(B(0,r))`。则 `u/|x| ∈ L²(B(0,r))` 且
`∫_{B(0,r)} u²/|x|² ≤ 4 ∫_{B(0,r)} (|Du|² + C u²/r²)`，
其中 `C = n/(2(n-2+√((n-3)(n-1)))) ∈ (1/4, 3/2]`。

## 本文件的定理

* `hardySharp_contDiff`：`u ∈ C_c^∞`（紧支撑、在 `0` 附近为零）时的**最优**版本
  `∫ u²/|x|² ≤ (2/(n-2))² ∫ |Du|²`（`2/(n-2) = 1/√(n/4C)` 型常数，全空间最优）。
* `hardySharp_memWkp0On_of_hasCompactSupport`：**紧支撑的 `W^{1,p}(U)` 属于 `W^{1,p}_0(U)`**
  （`U` 开、`p` 有限）：磨光逼近 + 弱导数局部性，是习题 12 的逼近基础。
* `hardySharp_hasWeakDeriv_smul`：**伸缩的弱导数链式法则**
  `HasWeakDeriv u g i ⟹ HasWeakDeriv (x ↦ u (c • x)) (x ↦ c * g (c • x)) i`（`c > 0`）。
* `hardySharp_contDiff_of_hasCompactSupport`：**去掉「支集远离原点」后的全空间最优版本**
  `∫ u²/|x|² ≤ (2/(n-2))² ∫ |Du|²`（`n ≥ 3`，`u` 只需紧支撑 `C^∞`）。
  证明用 `ContDiffBump` 截断 `v_k = u(1 - θ((k+1)·))` + 伸缩换元
  `∫‖Dθ(c·)‖² = c^{-n}∫‖Dθ‖²` + Fatou 引理（`lintegral_liminf_le`），
  见该定理 docstring。
* `hardyInequality_sharp_contDiff`：Evans 陈述的球上版本
  `∫_{B(0,r)} u²/|x|² ≤ 4 ∫_{B(0,r)} (|Du|² + C u²/r²)`，常数
  `hardyEvansC n = n/(2(n-2+√((n-3)(n-1))))` 与原文一致。由
  `hardySharp_contDiff_of_hasCompactSupport` 直接搬运，**只需要**
  `tsupport u ⊆ B(0,r)`（`hsupp`，即「`u` 在球外为零」）；去掉 `hsupp` 需要球上的
  散度定理/迹不等式，见该定理 docstring 的审计说明。

## 证明结构

1. **散度恒等式**：向量场 `V_i(x) = u(x)² x_i / |x|²` 满足
   `∂_iV_i = 2u(∂_iu)x_i/|x|² + u²/|x|² − 2u²x_i²/|x|⁴`；对 `i` 求和得
   `div V = 2u(x·Du)/|x|² + (n-2)u²/|x|²`
   （`sum_hardyViDeriv`，其中用到 `Σx_i² = |x|²` 与 `Σx_i∂_iu = Du·x`）。
2. **积分为零**：紧支撑光滑函数的偏导数积分为零（`integral_fderiv_single_eq_zero`），
   故 `Σ_i ∫∂_iV_i = ∫ div V = 0`，即 `(n-2)∫u²/|x|² = -2∫u(x·Du)/|x|²`。
3. **带参数 Cauchy 不等式**：`2ab ≤ εa² + b²/ε`（取 `ε = (n-2)/2`）与
   `|x·Du| ≤ |x||Du|` 给出 `((n-2)/2)∫u²/|x|² ≤ (2/(n-2))∫|Du|²`。
4. **球上版本**：`4/(n-2)² ≤ 4`（`n ≥ 3`），且右端有正的额外项 `u²/r²`。

`u ≡ 1` 说明右端只留 `∫|Du|²` 时命题为假；额外项 `C u²/r²` 正是补这个缺口。
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 权函数 `w(x) = |x|^{-2}` 的导数 -/

/-- 权函数 `w(x) = |x|^{-2}`（在 `0` 处取 Lean 的除法约定值 `0`）。 -/
noncomputable def hardyW (x : EuclideanSpace ℝ (Fin n)) : ℝ := (‖x‖ ^ 2)⁻¹

@[simp] theorem hardyW_apply (x : EuclideanSpace ℝ (Fin n)) :
    hardyW x = (‖x‖ ^ 2)⁻¹ := rfl

/-- `w(x) = |x|^{-2}` 在 `x ≠ 0` 处的导数：`Dw(x) = -2 |x|^{-4} x`（用 `innerSL` 表示）。 -/
theorem hasFDerivAt_hardyW {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => (‖y‖ ^ 2)⁻¹)
      ((-2 * ((‖x‖ ^ 2)⁻¹) ^ 2) • innerSL ℝ x) x := by
  have hsq : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) :=
    contDiff_norm_sq (𝕜 := ℝ) (n := (⊤ : ℕ∞))
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2)
      (2 • innerSL ℝ x) x := by
    have h := (hsq.differentiable (by simp) x).hasFDerivAt
    rwa [fderiv_norm_sq_apply] at h
  have hne : (‖x‖ ^ 2) ≠ 0 := by
    have hpos : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
    positivity
  have h2 := h1.rpow_const (p := (-1 : ℝ)) (Or.inl hne)
  have hpow : (‖x‖ ^ 2) ^ (-1 - 1 : ℝ) = ((‖x‖ ^ 2)⁻¹) ^ 2 := by
    have h2' : (-1 - 1 : ℝ) = -(2 : ℝ) := by norm_num
    rw [h2', Real.rpow_neg (by positivity), Real.rpow_two, inv_pow]
  rw [hpow] at h2
  rw [show (fun y : EuclideanSpace ℝ (Fin n) => (‖y‖ ^ 2) ^ (-1 : ℝ))
      = fun y => (‖y‖ ^ 2)⁻¹ from funext fun y => Real.rpow_neg_one _] at h2
  have hs : (-1 * ((‖x‖ ^ 2)⁻¹) ^ 2) • (2 • innerSL ℝ x)
      = (-2 * ((‖x‖ ^ 2)⁻¹) ^ 2) • innerSL ℝ x := by
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  rw [hs] at h2
  exact h2

/-- `Dw(x)` 作用在 `x` 上等于 `-2 w(x)`。 -/
theorem hardyW_fderiv_apply_self {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ((-2 * ((‖x‖ ^ 2)⁻¹) ^ 2) • innerSL ℝ x) x = -2 * (‖x‖ ^ 2)⁻¹ := by
  have hne : (‖x‖ ^ 2) ≠ 0 := by
    have hpos : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
    positivity
  have hxx : (innerSL ℝ x) x = ‖x‖ ^ 2 := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  simp only [smul_apply, smul_eq_mul, hxx]
  field_simp

/-! ## 向量场 `V_i(x) = u(x)² x_i / |x|²` 与它的偏导数 -/

/-- 向量场的第 `i` 个分量 `V_i(x) = u(x)² x_i / |x|²`。 -/
noncomputable def hardyVi (u : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := u x ^ 2 * (‖x‖ ^ 2)⁻¹ * x i

/-- `∂_i V_i` 的显式表达式。 -/
noncomputable def hardyViDeriv (u : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2 * u x * (fderiv ℝ u x) (EuclideanSpace.single i 1) * (‖x‖ ^ 2)⁻¹ * x i
    + u x ^ 2 * (‖x‖ ^ 2)⁻¹ - 2 * u x ^ 2 * x i ^ 2 * ((‖x‖ ^ 2)⁻¹) ^ 2

/-- `V_i` 在 `x ≠ 0` 处的导数（显式连续线性映射）。 -/
theorem hasFDerivAt_hardyVi {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (i : Fin n) :
    HasFDerivAt (hardyVi u i)
      ((u x ^ 2 * (‖x‖ ^ 2)⁻¹) • (innerSL ℝ (EuclideanSpace.single i (1:ℝ)))
        + (x i) • (u x ^ 2 • ((-2 * ((‖x‖ ^ 2)⁻¹) ^ 2) • innerSL ℝ x)
          + (‖x‖ ^ 2)⁻¹ • ((2 * u x) • fderiv ℝ u x))) x := by
  have hd : HasFDerivAt u (fderiv ℝ u x) x := ((hu.differentiable (by simp)) x).hasFDerivAt
  have hu2 : HasFDerivAt (fun y => u y ^ 2) ((2 * u x) • fderiv ℝ u x) x := by
    have h := hd.mul hd
    have hd' : (u x • fderiv ℝ u x + u x • fderiv ℝ u x)
        = (2 * u x) • fderiv ℝ u x := by
      rw [← add_smul]; ring_nf
    rw [hd'] at h
    convert h using 1
    funext y
    rw [Pi.mul_apply, pow_two]
  have hw : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => (‖y‖ ^ 2)⁻¹)
      ((-2 * ((‖x‖ ^ 2)⁻¹) ^ 2) • innerSL ℝ x) x := hasFDerivAt_hardyW hx
  obtain hc : HasFDerivAt ((fun y => u y ^ 2) * fun y => (‖y‖ ^ 2)⁻¹)
      (u x ^ 2 • ((-2 * ((‖x‖ ^ 2)⁻¹) ^ 2) • innerSL ℝ x)
        + (‖x‖ ^ 2)⁻¹ • ((2 * u x) • fderiv ℝ u x)) x := hu2.mul hw
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y i)
      (innerSL ℝ (EuclideanSpace.single i (1:ℝ))) x := by
    have h : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) => (innerSL ℝ (EuclideanSpace.single i (1:ℝ))) y)
        (innerSL ℝ (EuclideanSpace.single i (1:ℝ))) x :=
      (innerSL ℝ (EuclideanSpace.single i (1:ℝ))).hasFDerivAt
    convert h using 1
    funext y
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]
    simp
  obtain h := hc.mul hproj
  convert h using 1
  funext y
  simp [hardyVi, Pi.mul_apply, mul_assoc]

/-- `V_i` 沿第 `i` 个方向的偏导数的显式公式（`x ≠ 0`）。 -/
theorem fderiv_hardyVi_apply {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (i : Fin n) :
    (fderiv ℝ (hardyVi u i) x) (EuclideanSpace.single i 1) = hardyViDeriv u i x := by
  rw [(hasFDerivAt_hardyVi hu hx i).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    hardyViDeriv]
  rw [show (innerSL ℝ (EuclideanSpace.single i (1:ℝ))) (EuclideanSpace.single i (1:ℝ)) = 1 from by
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]; simp]
  rw [show (innerSL ℝ x) (EuclideanSpace.single i (1:ℝ)) = x i from by
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_right]; simp]
  ring

/-- 各分量偏导数之和等于散度的显式表达式。 -/
theorem sum_hardyViDeriv {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    ∑ i, hardyViDeriv u i x
      = 2 * u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹
        + ((n : ℝ) - 2) * u x ^ 2 * (‖x‖ ^ 2)⁻¹ := by
  have hsum : ∑ i, x i * (fderiv ℝ u x) (EuclideanSpace.single i 1) = (fderiv ℝ u x) x := by
    rw [clm_apply_eq_sum_single]
  have hsq : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
    have h := OrthonormalBasis.sum_sq_inner_right (EuclideanSpace.basisFun (Fin n) ℝ) x
    simpa [EuclideanSpace.inner_single_left] using h
  have hw : ((‖x‖ ^ 2)⁻¹) ^ 2 * ‖x‖ ^ 2 = (‖x‖ ^ 2)⁻¹ := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hne : (‖x‖ ^ 2) ≠ 0 := by
        have hpos : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
        positivity
      field_simp
  have hexp : ∀ i, hardyViDeriv u i x =
      2 * u x * (‖x‖ ^ 2)⁻¹ * (x i * (fderiv ℝ u x) (EuclideanSpace.single i 1))
      + u x ^ 2 * (‖x‖ ^ 2)⁻¹
      - 2 * u x ^ 2 * ((‖x‖ ^ 2)⁻¹) ^ 2 * x i ^ 2 := by
    intro i
    simp only [hardyViDeriv]
    ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, hsq]
  have hw2 : 2 * u x ^ 2 * ((‖x‖ ^ 2)⁻¹) ^ 2 * ‖x‖ ^ 2
      = 2 * u x ^ 2 * (‖x‖ ^ 2)⁻¹ := by
    calc 2 * u x ^ 2 * ((‖x‖ ^ 2)⁻¹) ^ 2 * ‖x‖ ^ 2
        = 2 * u x ^ 2 * (((‖x‖ ^ 2)⁻¹) ^ 2 * ‖x‖ ^ 2) := by ring
      _ = 2 * u x ^ 2 * (‖x‖ ^ 2)⁻¹ := by rw [hw]
  rw [hw2]
  ring

/-! ## 紧支撑光滑函数的偏导数积分为零 -/

/-- **紧支撑光滑函数的偏导数积分为零**。

证明：取光滑截断 `ζ`，在 `tsupport f` 的邻域上 `ζ = 1`，且 `tsupport ζ` 落在 `0` 之外
的开集内。由弱导数的分部积分（`hasWeakDeriv_of_contDiff`）
`∫ f ∂ᵢζ = -∫ ∂ᵢf · ζ`。左端被积函数处处为零（`tsupport f` 上 `∂ᵢζ = 0`，其外 `f = 0`），
右端因 `ζ = 1` 于 `tsupport f`、而 `∂ᵢf` 在 `tsupport f` 之外为零，故 `∫ ∂ᵢf · ζ = ∫ ∂ᵢf`。 -/
theorem integral_fderiv_single_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hc : HasCompactSupport f)
    (hδ : ∃ δ > 0, ∀ x, ‖x‖ < δ → f x = 0) (i : Fin n) :
    ∫ x, (fderiv ℝ f x) (EuclideanSpace.single i 1) = 0 := by
  classical
  obtain ⟨δ, hδpos, hδ0⟩ := hδ
  have hUo : IsOpen {x : EuclideanSpace ℝ (Fin n) | δ / 2 < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  have hsupp : Function.support f ⊆ {x : EuclideanSpace ℝ (Fin n) | δ ≤ ‖x‖} := by
    intro x hx
    have hne : f x ≠ 0 := Function.mem_support.mp hx
    by_contra hlt
    exact hne (hδ0 x (not_le.mp hlt))
  have hKU : tsupport f ⊆ {x : EuclideanSpace ℝ (Fin n) | δ / 2 < ‖x‖} := by
    intro x hx
    have h : δ ≤ ‖x‖ :=
      closure_minimal hsupp (isClosed_le continuous_const continuous_norm) hx
    show δ / 2 < ‖x‖
    linarith
  obtain ⟨V, hVo, hKV, hVU, ζ, hζcd, hζc, hζt, -, -, hζone⟩ :=
    exists_smoothPartitionOfUnity_compact hUo hc.isCompact hKU
  have hwd : HasWeakDeriv f (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) i :=
    hasWeakDeriv_of_contDiff hf i
  have hibp := hwd.integral_eq_neg hζcd hζc
  have hL0 : ∀ x, f x * (fderiv ℝ ζ x) (EuclideanSpace.single i 1) = 0 := by
    intro x
    by_cases hx : x ∈ tsupport f
    · have hxV : x ∈ V := hKV hx
      have heq : ζ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [hVo.mem_nhds hxV] with y hy
        exact hζone y hy
      have hd : fderiv ℝ ζ x = 0 := by
        rw [heq.fderiv_eq]
        exact fderiv_const_apply 1
      rw [hd]
      simp
    · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hz]
      simp
  have hL : ∫ x, f x * (fderiv ℝ ζ x) (EuclideanSpace.single i 1) = 0 := by
    rw [show (fun x => f x * (fderiv ℝ ζ x) (EuclideanSpace.single i 1))
        = fun _ => (0 : ℝ) from funext hL0]
    simp
  have hR : ∫ x, (fderiv ℝ f x) (EuclideanSpace.single i 1) * ζ x
      = ∫ x, (fderiv ℝ f x) (EuclideanSpace.single i 1) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (fderiv ℝ f x) (EuclideanSpace.single i 1) * ζ x
      = (fderiv ℝ f x) (EuclideanSpace.single i 1)
    by_cases hx : x ∈ tsupport f
    · rw [hζone x (hKV hx), mul_one]
    · have hz : fderiv ℝ f x = 0 := by
        have heq : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        rw [heq.fderiv_eq]
        exact fderiv_const_apply 0
      rw [hz]
      simp
  rw [hL, hR] at hibp
  linarith [hibp]

/-! ## `hardyVi` 的光滑性与紧支撑 -/

set_option maxHeartbeats 2000000 in
/-- 在 `0` 附近为零的光滑函数 `hardyVi` 是整体 `C^∞` 的。 -/
theorem contDiff_hardyVi {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    {δ : ℝ} (hδpos : 0 < δ) (hδ0 : ∀ x, ‖x‖ < δ → u x = 0) (i : Fin n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (hardyVi u i) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hconst : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) 0 :=
      contDiff_const.contDiffAt
    refine ContDiffAt.congr_of_eventuallyEq hconst ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδpos] with y hy
    have hyδ : ‖y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hy
    simp [hardyVi, hδ0 y hyδ]
  · have hx2 : (‖x‖ ^ 2) ≠ 0 := by
      have hpos : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
      positivity
    have h1 : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun y : EuclideanSpace ℝ (Fin n) => u y ^ 2) x :=
      (hu.contDiffAt).pow 2
    have h2 : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun y : EuclideanSpace ℝ (Fin n) => (‖y‖ ^ 2)⁻¹) x :=
      ContDiffAt.inv (contDiff_norm_sq ℝ).contDiffAt hx2
    have h3 : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun y : EuclideanSpace ℝ (Fin n) => y i) x := by
      have hc : ContDiff ℝ (↑(⊤ : ℕ∞))
          (fun y : EuclideanSpace ℝ (Fin n) => (EuclideanSpace.proj i) y) :=
        (EuclideanSpace.proj i).contDiff (𝕜 := ℝ)
      exact hc.contDiffAt
    exact (h1.mul h2).mul h3

/-- `hardyVi` 有紧支撑（支撑含于 `tsupport u`）。 -/
theorem hasCompactSupport_hardyVi {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : HasCompactSupport u) (i : Fin n) : HasCompactSupport (hardyVi u i) := by
  have hsupp : Function.support (hardyVi u i) ⊆ tsupport u := by
    intro x hx
    have hne : hardyVi u i x ≠ 0 := Function.mem_support.mp hx
    have hu0 : u x ≠ 0 := by
      intro h0
      exact hne (by simp [hardyVi, h0])
    exact subset_tsupport u (Function.mem_support.mpr hu0)
  exact hc.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal hsupp (isClosed_tsupport u))

/-! ## 连续性与可积性辅助 -/

/-- 若 `u` 在 `0` 附近为零、`b` 连续，则 `x ↦ u(x)^k |x|^{-2} b(x)`（`k ≥ 1`）连续。 -/
theorem continuous_mul_hardyW {u b : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Continuous u)
    (hb : Continuous b) {δ : ℝ} (hδ : 0 < δ) (hδ0 : ∀ x, ‖x‖ < δ → u x = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    Continuous (fun x => u x ^ k * (‖x‖ ^ 2)⁻¹ * b x) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have heq : (fun y : EuclideanSpace ℝ (Fin n) => u y ^ k * (‖y‖ ^ 2)⁻¹ * b y)
        =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ] with y hy
      have hyδ : ‖y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hy
      rw [hδ0 y hyδ, zero_pow (by omega : k ≠ 0), zero_mul, zero_mul]
    exact continuousAt_const.congr heq.symm
  · have hx2 : (‖x‖ ^ 2) ≠ 0 := by
      have hpos : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
      positivity
    have h1 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) => u y ^ k) x :=
      (hu.continuousAt).pow k
    have h2 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) => (‖y‖ ^ 2)⁻¹) x :=
      ContinuousAt.inv₀ ((continuous_norm.continuousAt).pow 2) hx2
    exact (h1.mul h2).mul hb.continuousAt

/-- 上述函数有紧支撑（支撑含于 `tsupport u`）。 -/
theorem hasCompactSupport_mul_hardyW {u b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : HasCompactSupport u) {k : ℕ} (hk : 1 ≤ k) :
    HasCompactSupport (fun x => u x ^ k * (‖x‖ ^ 2)⁻¹ * b x) := by
  have hsupp : Function.support (fun x => u x ^ k * (‖x‖ ^ 2)⁻¹ * b x) ⊆ tsupport u := by
    intro x hx
    have hne : u x ^ k * (‖x‖ ^ 2)⁻¹ * b x ≠ 0 := Function.mem_support.mp hx
    have hu0 : u x ≠ 0 := by
      intro h0
      apply hne
      rw [h0, zero_pow (by omega : k ≠ 0), zero_mul, zero_mul]
    exact subset_tsupport u (Function.mem_support.mpr hu0)
  exact hc.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal hsupp (isClosed_tsupport u))

/-- 紧支撑函数的法向导数平方 `‖Du‖²` 有紧支撑（支撑含于 `tsupport u`）。 -/
theorem hasCompactSupport_norm_fderiv_sq {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : HasCompactSupport u) :
    HasCompactSupport (fun x => ‖fderiv ℝ u x‖ ^ 2) := by
  have hsupp : Function.support (fun x => ‖fderiv ℝ u x‖ ^ 2) ⊆ tsupport u := by
    intro x hx
    by_contra hxt
    have heq : u =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hxt] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hz : fderiv ℝ u x = 0 := by
      rw [heq.fderiv_eq]
      exact fderiv_const_apply 0
    exact (Function.mem_support.mp hx) (by simp [hz])
  exact hc.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal hsupp (isClosed_tsupport u))

/-- 紧支撑函数的偏导数有紧支撑。 -/
theorem hasCompactSupport_fderiv_single {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : HasCompactSupport f) (i : Fin n) :
    HasCompactSupport (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) := by
  have hsupp : Function.support (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1))
      ⊆ tsupport f := by
    intro x hx
    by_contra hxt
    have heq : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hxt] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hz : fderiv ℝ f x = 0 := by
      rw [heq.fderiv_eq]
      exact fderiv_const_apply 0
    exact (Function.mem_support.mp hx) (by rw [hz]; simp)
  exact hc.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal hsupp (isClosed_tsupport f))

/-- `hardyVi` 的偏导数可积。 -/
theorem integrable_fderiv_hardyVi {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hc : HasCompactSupport u)
    {δ : ℝ} (hδpos : 0 < δ) (hδ0 : ∀ x, ‖x‖ < δ → u x = 0) (i : Fin n) :
    Integrable (fun x => (fderiv ℝ (hardyVi u i) x) (EuclideanSpace.single i 1)) := by
  have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (hardyVi u i) := contDiff_hardyVi hu hδpos hδ0 i
  have hcont : Continuous
      (fun x => (fderiv ℝ (hardyVi u i) x) (EuclideanSpace.single i 1)) :=
    (hcd.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact hcont.integrable_of_hasCompactSupport (μ := volume)
    (hasCompactSupport_fderiv_single (hasCompactSupport_hardyVi hc i) i)

/-- `∫ u²/|x|²` 的可积性。 -/
theorem integrable_hardy_sq {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hc : HasCompactSupport u)
    {δ : ℝ} (hδpos : 0 < δ) (hδ0 : ∀ x, ‖x‖ < δ → u x = 0) :
    Integrable (fun x => u x ^ 2 * (‖x‖ ^ 2)⁻¹) := by
  have hcont := continuous_mul_hardyW (b := fun _ => (1 : ℝ)) hu.continuous continuous_const
    hδpos hδ0 (k := 2) (by norm_num)
  have hsupp := hasCompactSupport_mul_hardyW (b := fun _ => (1 : ℝ)) hc (k := 2) (by norm_num)
  have h := hcont.integrable_of_hasCompactSupport (μ := volume) hsupp
  have heq : (fun x => u x ^ 2 * (‖x‖ ^ 2)⁻¹ * 1) = fun x => u x ^ 2 * (‖x‖ ^ 2)⁻¹ := by
    funext x
    ring
  rwa [heq] at h

/-- `∫ u (x·Du)/|x|²` 的可积性。 -/
theorem integrable_hardy_cross {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hc : HasCompactSupport u)
    {δ : ℝ} (hδpos : 0 < δ) (hδ0 : ∀ x, ‖x‖ < δ → u x = 0) :
    Integrable (fun x => u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have hcont_fd : Continuous (fun x => (fderiv ℝ u x) x) :=
    (hu1.continuous_fderiv (by norm_num)).clm_apply continuous_id
  have hcont := continuous_mul_hardyW (b := fun x => (fderiv ℝ u x) x) hu.continuous
    hcont_fd hδpos hδ0 (k := 1) le_rfl
  have hsupp := hasCompactSupport_mul_hardyW (b := fun x => (fderiv ℝ u x) x) hc (k := 1) le_rfl
  have h := hcont.integrable_of_hasCompactSupport (μ := volume) hsupp
  have heq : (fun x => u x ^ 1 * (‖x‖ ^ 2)⁻¹ * (fderiv ℝ u x) x)
      = fun x => u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹ := by
    funext x
    ring
  rwa [heq] at h

/-- `∫ |u| ‖Du‖/|x|` 的可积性。 -/
theorem integrable_hardy_abs {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hc : HasCompactSupport u)
    {δ : ℝ} (hδpos : 0 < δ) (hδ0 : ∀ x, ‖x‖ < δ → u x = 0) :
    Integrable (fun x => |u x| * ‖fderiv ℝ u x‖ / ‖x‖) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have hb : Continuous (fun x => ‖fderiv ℝ u x‖ * ‖x‖) :=
    ((hu1.continuous_fderiv (by norm_num)).norm).mul continuous_norm
  have huabs : Continuous (fun x => |u x|) := hu.continuous.abs
  have hδabs : ∀ x, ‖x‖ < δ → |u x| = 0 := fun x hx => by simp [hδ0 x hx]
  have hcont := continuous_mul_hardyW (u := fun x => |u x|)
    (b := fun x => ‖fderiv ℝ u x‖ * ‖x‖) huabs hb hδpos hδabs (k := 1) le_rfl
  have hsupp := hasCompactSupport_mul_hardyW (u := fun x => |u x|)
    (b := fun x => ‖fderiv ℝ u x‖ * ‖x‖) hc.abs (k := 1) le_rfl
  have h := hcont.integrable_of_hasCompactSupport (μ := volume) hsupp
  have heq : (fun x => |u x| ^ 1 * (‖x‖ ^ 2)⁻¹ * (‖fderiv ℝ u x‖ * ‖x‖))
      = fun x => |u x| * ‖fderiv ℝ u x‖ / ‖x‖ := by
    funext x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      field_simp
  rwa [heq] at h

/-- `∫ ‖Du‖²` 的可积性。 -/
theorem integrable_hardy_norm_sq {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hc : HasCompactSupport u) :
    Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  exact ((hu1.continuous_fderiv (by norm_num)).norm.pow 2).integrable_of_hasCompactSupport
    (μ := volume) (hasCompactSupport_norm_fderiv_sq hc)

/-- **带参数 Cauchy 不等式**：`2ab ≤ εa² + b²/ε`（`ε > 0`）。 -/
theorem two_mul_le_eps_mul_sq_add_div_sq {a b eps : ℝ} (heps : 0 < eps) :
    2 * a * b ≤ eps * a ^ 2 + b ^ 2 / eps := by
  have h2 : 2 * a * b * eps ≤ (a * eps) ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (a * eps - b)]
  have h3 : 2 * a * b ≤ ((a * eps) ^ 2 + b ^ 2) / eps := by
    rw [le_div_iff₀ heps]
    linarith
  calc 2 * a * b ≤ ((a * eps) ^ 2 + b ^ 2) / eps := h3
    _ = eps * a ^ 2 + b ^ 2 / eps := by
        field_simp

set_option maxHeartbeats 8000000 in
/-- **Hardy 不等式（全空间，`C_c^∞`，最优常数）**。

设 `n ≥ 3`，`u` 是紧支撑 `C^∞` 函数且在 `0` 的某邻域内为零。则
`∫ u²/|x|² ≤ (2/(n-2))² ∫ |Du|²`。

证明：令 `V_i = u² x_i/|x|²`，则 `Σ_i ∂_iV_i = 2u(x·Du)/|x|² + (n-2)u²/|x|²`
（`sum_hardyViDeriv`）。由紧支撑光滑函数偏导数积分为零（`integral_fderiv_single_eq_zero`），
`Σ_i ∫∂_iV_i = 0`，故 `(n-2)∫u²/|x|² = -2∫u(x·Du)/|x|²`（散度恒等式）。
再用 `|x·Du| ≤ |x||Du|` 与带参数 Cauchy 不等式 `2ab ≤ εa² + b²/ε`（`ε = (n-2)/2`）即得。 -/
theorem hardySharp_contDiff (hn : 3 ≤ n) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hc : HasCompactSupport u)
    (hδ : ∃ δ > 0, ∀ x, ‖x‖ < δ → u x = 0) :
    ∫ x, u x ^ 2 / ‖x‖ ^ 2 ≤ (2 / ((n : ℝ) - 2)) ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  classical
  obtain ⟨δ, hδpos, hδ0⟩ := hδ
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have hm : (0 : ℝ) < (n : ℝ) - 2 := by
    have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  -- 可积性
  have hIntD : Integrable (fun x => u x ^ 2 * (‖x‖ ^ 2)⁻¹) :=
    integrable_hardy_sq hu hc hδpos hδ0
  have hIntF : Integrable (fun x => u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹) :=
    integrable_hardy_cross hu hc hδpos hδ0
  have hIntA : Integrable (fun x => |u x| * ‖fderiv ℝ u x‖ / ‖x‖) :=
    integrable_hardy_abs hu hc hδpos hδ0
  have hIntE : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) :=
    integrable_hardy_norm_sq hu hc
  -- 散度恒等式
  have hzeroi : ∀ i : Fin n,
      ∫ x, (fderiv ℝ (hardyVi u i) x) (EuclideanSpace.single i 1) = 0 := fun i =>
    integral_fderiv_single_eq_zero (contDiff_hardyVi hu hδpos hδ0 i)
      (hasCompactSupport_hardyVi hc i) ⟨δ, hδpos, fun x hx => by simp [hardyVi, hδ0 x hx]⟩ i
  have hsum0 :
      ∑ i : Fin n, ∫ x, (fderiv ℝ (hardyVi u i) x) (EuclideanSpace.single i 1) = 0 := by
    simp [hzeroi]
  have hsum1 : ∑ i : Fin n, ∫ x, (fderiv ℝ (hardyVi u i) x) (EuclideanSpace.single i 1)
      = ∫ x, ∑ i : Fin n, (fderiv ℝ (hardyVi u i) x) (EuclideanSpace.single i 1) := by
    rw [integral_finsetSum]
    exact fun i _ => integrable_fderiv_hardyVi hu hc hδpos hδ0 i
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      ∑ i : Fin n, (fderiv ℝ (hardyVi u i) x) (EuclideanSpace.single i 1)
        = 2 * u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹
          + ((n : ℝ) - 2) * u x ^ 2 * (‖x‖ ^ 2)⁻¹ := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have h0 : ∀ i : Fin n, fderiv ℝ (hardyVi u i) 0 = 0 := by
        intro i
        have heq : hardyVi u i =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] fun _ => (0 : ℝ) := by
          filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδpos] with y hy
          have hyδ : ‖y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hy
          simp [hardyVi, hδ0 y hyδ]
        rw [heq.fderiv_eq]
        exact fderiv_const_apply 0
      have hzero : ∀ i : Fin n, (fderiv ℝ (hardyVi u i) 0) (EuclideanSpace.single i 1) = 0 :=
        fun i => by rw [h0 i]; simp
      rw [Finset.sum_eq_zero (fun i _ => hzero i)]
      simp [hδ0 0 (by simpa using hδpos)]
    · rw [Finset.sum_congr rfl (fun i _ => fderiv_hardyVi_apply hu1 hx i), sum_hardyViDeriv]
  have hdiv : ∫ x, (2 * u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹
      + ((n : ℝ) - 2) * u x ^ 2 * (‖x‖ ^ 2)⁻¹) = 0 := by
    calc ∫ x, (2 * u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹
          + ((n : ℝ) - 2) * u x ^ 2 * (‖x‖ ^ 2)⁻¹)
        = ∫ x, ∑ i : Fin n, (fderiv ℝ (hardyVi u i) x) (EuclideanSpace.single i 1) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          exact (hpt x).symm
      _ = ∑ i : Fin n, ∫ x, (fderiv ℝ (hardyVi u i) x) (EuclideanSpace.single i 1) := hsum1.symm
      _ = 0 := hsum0
  -- 两部分的积分
  have hA : ∫ x, 2 * u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹
      = 2 * ∫ x, u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹ := by
    rw [← integral_const_mul (2 : ℝ) (fun x => u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹)]
    congr 1
    funext x
    ring
  have hB : ∫ x, ((n : ℝ) - 2) * u x ^ 2 * (‖x‖ ^ 2)⁻¹
      = ((n : ℝ) - 2) * ∫ x, u x ^ 2 * (‖x‖ ^ 2)⁻¹ := by
    rw [← integral_const_mul ((n : ℝ) - 2) (fun x => u x ^ 2 * (‖x‖ ^ 2)⁻¹)]
    congr 1
    funext x
    ring
  have hAint : Integrable (fun x => 2 * u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹) := by
    have h := hIntF.const_mul 2
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hBint : Integrable (fun x => ((n : ℝ) - 2) * u x ^ 2 * (‖x‖ ^ 2)⁻¹) := by
    have h := hIntD.const_mul ((n : ℝ) - 2)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hsplit : ∫ x, (2 * u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹
        + ((n : ℝ) - 2) * u x ^ 2 * (‖x‖ ^ 2)⁻¹)
      = 2 * (∫ x, u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹)
        + ((n : ℝ) - 2) * (∫ x, u x ^ 2 * (‖x‖ ^ 2)⁻¹) := by
    have hadd := integral_add
      (f := fun x => 2 * u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹)
      (g := fun x => ((n : ℝ) - 2) * u x ^ 2 * (‖x‖ ^ 2)⁻¹) hAint hBint
    rw [hadd, hA, hB]
  rw [hsplit] at hdiv
  -- `C ≤ A`
  have hCA : -(∫ x, u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹)
      ≤ ∫ x, |u x| * ‖fderiv ℝ u x‖ / ‖x‖ := by
    have h1 : |∫ x, u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹|
        ≤ ∫ x, |u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹| :=
      abs_integral_le_integral_abs
    have h2 : ∫ x, |u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹|
        ≤ ∫ x, |u x| * ‖fderiv ℝ u x‖ / ‖x‖ := by
      refine integral_mono_ae hIntF.abs hIntA (Filter.Eventually.of_forall fun x => ?_)
      change |u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹|
        ≤ |u x| * ‖fderiv ℝ u x‖ / ‖x‖
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · have hx2 : (0 : ℝ) < (‖x‖ ^ 2)⁻¹ := by
          have hpos : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
          positivity
        rw [abs_mul, abs_mul, abs_of_pos hx2]
        have hfd : |(fderiv ℝ u x) x| ≤ ‖fderiv ℝ u x‖ * ‖x‖ :=
          ContinuousLinearMap.le_opNorm _ _
        have hE : |u x| * |(fderiv ℝ u x) x| * (‖x‖ ^ 2)⁻¹
            ≤ |u x| * (‖fderiv ℝ u x‖ * ‖x‖) * (‖x‖ ^ 2)⁻¹ := by
          gcongr
        calc |u x| * |(fderiv ℝ u x) x| * (‖x‖ ^ 2)⁻¹
            ≤ |u x| * (‖fderiv ℝ u x‖ * ‖x‖) * (‖x‖ ^ 2)⁻¹ := hE
          _ = |u x| * ‖fderiv ℝ u x‖ / ‖x‖ := by
              field_simp
    have h0 := neg_le_abs (∫ x, u x * (fderiv ℝ u x) x * (‖x‖ ^ 2)⁻¹)
    linarith
  -- 带参数 Cauchy 不等式的积分形式
  have hKey : 2 * (∫ x, |u x| * ‖fderiv ℝ u x‖ / ‖x‖)
      ≤ ((n : ℝ) - 2) / 2 * (∫ x, u x ^ 2 * (‖x‖ ^ 2)⁻¹)
        + 2 / ((n : ℝ) - 2) * (∫ x, ‖fderiv ℝ u x‖ ^ 2) := by
    have hpt2 : ∀ x : EuclideanSpace ℝ (Fin n),
        2 * (|u x| * ‖fderiv ℝ u x‖ / ‖x‖)
          ≤ ((n : ℝ) - 2) / 2 * (u x ^ 2 * (‖x‖ ^ 2)⁻¹)
            + (‖fderiv ℝ u x‖ ^ 2) / (((n : ℝ) - 2) / 2) := by
      intro x
      have ha : |u x| * ‖fderiv ℝ u x‖ / ‖x‖
          = (|u x| / ‖x‖) * ‖fderiv ℝ u x‖ := by ring
      rw [ha]
      have hsq : ((|u x| / ‖x‖) ^ 2) = u x ^ 2 * (‖x‖ ^ 2)⁻¹ := by
        rcases eq_or_ne x 0 with rfl | hx
        · simp
        · have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
          rw [div_pow, sq_abs]
          field_simp
      have h := two_mul_le_eps_mul_sq_add_div_sq (a := |u x| / ‖x‖)
        (b := ‖fderiv ℝ u x‖) (eps := ((n : ℝ) - 2) / 2) (by linarith)
      rw [hsq] at h
      calc 2 * (|u x| / ‖x‖ * ‖fderiv ℝ u x‖)
          = 2 * (|u x| / ‖x‖) * ‖fderiv ℝ u x‖ := by ring
        _ ≤ ((n : ℝ) - 2) / 2 * (u x ^ 2 * (‖x‖ ^ 2)⁻¹)
            + ‖fderiv ℝ u x‖ ^ 2 / (((n : ℝ) - 2) / 2) := h
    have hL : ∫ x, 2 * (|u x| * ‖fderiv ℝ u x‖ / ‖x‖)
        = 2 * ∫ x, |u x| * ‖fderiv ℝ u x‖ / ‖x‖ := by
      rw [← integral_const_mul (2 : ℝ) (fun x => |u x| * ‖fderiv ℝ u x‖ / ‖x‖)]
    have hR : ∫ x, (((n : ℝ) - 2) / 2 * (u x ^ 2 * (‖x‖ ^ 2)⁻¹)
        + (‖fderiv ℝ u x‖ ^ 2) / (((n : ℝ) - 2) / 2))
        = ((n : ℝ) - 2) / 2 * (∫ x, u x ^ 2 * (‖x‖ ^ 2)⁻¹)
          + 2 / ((n : ℝ) - 2) * (∫ x, ‖fderiv ℝ u x‖ ^ 2) := by
      have h1 : ∫ x, ((n : ℝ) - 2) / 2 * (u x ^ 2 * (‖x‖ ^ 2)⁻¹)
          = ((n : ℝ) - 2) / 2 * ∫ x, u x ^ 2 * (‖x‖ ^ 2)⁻¹ := by
        rw [← integral_const_mul (((n : ℝ) - 2) / 2) (fun x => u x ^ 2 * (‖x‖ ^ 2)⁻¹)]
      have h2 : ∫ x, (‖fderiv ℝ u x‖ ^ 2) / (((n : ℝ) - 2) / 2)
          = 2 / ((n : ℝ) - 2) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
        have hone : ∫ x, ‖fderiv ℝ u x‖ ^ 2 / (((n : ℝ) - 2) / 2)
            = (1 / (((n : ℝ) - 2) / 2)) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
          rw [← integral_const_mul (1 / (((n : ℝ) - 2) / 2)) (fun x => ‖fderiv ℝ u x‖ ^ 2)]
          congr 1
          funext x
          field_simp
        rw [hone]
        have hrec : 1 / (((n : ℝ) - 2) / 2) = 2 / ((n : ℝ) - 2) := by
          field_simp
        rw [hrec]
      have hadd := integral_add
        (f := fun x => ((n : ℝ) - 2) / 2 * (u x ^ 2 * (‖x‖ ^ 2)⁻¹))
        (g := fun x => (‖fderiv ℝ u x‖ ^ 2) / (((n : ℝ) - 2) / 2))
        (hIntD.const_mul (((n : ℝ) - 2) / 2))
        (hIntE.div_const (((n : ℝ) - 2) / 2))
      rw [hadd, h1, h2]
    have hmono := integral_mono_ae (hIntA.const_mul 2)
      ((hIntD.const_mul (((n : ℝ) - 2) / 2)).add
        (hIntE.div_const (((n : ℝ) - 2) / 2)))
      (Filter.Eventually.of_forall hpt2)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmono
    rw [hL] at hmono
    rw [hR] at hmono
    exact hmono
  -- 收尾代数
  have hfinal : ((n : ℝ) - 2) * (∫ x, u x ^ 2 * (‖x‖ ^ 2)⁻¹)
      ≤ ((n : ℝ) - 2) / 2 * (∫ x, u x ^ 2 * (‖x‖ ^ 2)⁻¹)
        + 2 / ((n : ℝ) - 2) * (∫ x, ‖fderiv ℝ u x‖ ^ 2) := by
    linarith
  have hres : ∫ x, u x ^ 2 * (‖x‖ ^ 2)⁻¹
      ≤ (2 / ((n : ℝ) - 2)) ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
    have h4 : ((n : ℝ) - 2) / 2 * (∫ x, u x ^ 2 * (‖x‖ ^ 2)⁻¹)
        ≤ 2 / ((n : ℝ) - 2) * (∫ x, ‖fderiv ℝ u x‖ ^ 2) := by linarith
    have hpos2 : (0 : ℝ) < 2 / ((n : ℝ) - 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h4 (le_of_lt hpos2)
    have heq : 2 / ((n : ℝ) - 2) * (((n : ℝ) - 2) / 2) = 1 := by
      field_simp
    calc ∫ x, u x ^ 2 * (‖x‖ ^ 2)⁻¹
        = (2 / ((n : ℝ) - 2) * (((n : ℝ) - 2) / 2)) * (∫ x, u x ^ 2 * (‖x‖ ^ 2)⁻¹) := by
          rw [heq, one_mul]
      _ = 2 / ((n : ℝ) - 2) * (((n : ℝ) - 2) / 2 * (∫ x, u x ^ 2 * (‖x‖ ^ 2)⁻¹)) := by
          ring
      _ ≤ 2 / ((n : ℝ) - 2) * (2 / ((n : ℝ) - 2) * (∫ x, ‖fderiv ℝ u x‖ ^ 2)) := hmul
      _ = (2 / ((n : ℝ) - 2)) ^ 2 * (∫ x, ‖fderiv ℝ u x‖ ^ 2) := by ring
  calc ∫ x, u x ^ 2 / ‖x‖ ^ 2 = ∫ x, u x ^ 2 * (‖x‖ ^ 2)⁻¹ := by
        simp only [div_eq_mul_inv]
    _ ≤ (2 / ((n : ℝ) - 2)) ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := hres


/-! ## 紧支撑函数与 `W^{1,p}_0(U)` -/

/-- 若 `f` 在集合 `W` 上几乎处处为零，且 `Uᶜ ⊆ W`，则 `f ∈ L^p(Uᶜ)`。 -/
theorem hardySharp_memLp_restrict_compl_of_ae_eq_zero
    {p : ℝ≥0∞} {W U : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : f =ᵐ[volume.restrict W] 0) (hUW : Uᶜ ⊆ W) :
    MemLp f p (volume.restrict Uᶜ) :=
  (MemLp.zero.ae_eq hf.symm).mono_measure (Measure.restrict_mono_set volume hUW)

/-- `L^p` 的两个互补限制合成整体的 `L^p`：若 `f ∈ L^p(U)` 且 `f ∈ L^p(Uᶜ)`，则 `f ∈ L^p`。 -/
theorem hardySharp_memLp_of_restrict_compl {p : ℝ≥0∞} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h1 : MemLp f p (volume.restrict U)) (h2 : MemLp f p (volume.restrict Uᶜ)) :
    MemLp f p volume := by
  rw [← Measure.restrict_add_restrict_compl (μ := volume) hU]
  exact h1.add_measure h2

/-- **紧支撑的 `W^{1,p}(U)` 函数属于 `W^{1,p}_0(U)`**。

设 `U` 开、`1 ≤ p < ∞`，`u` 具紧支撑、`tsupport u ⊆ U` 且 `u ∈ W^{1,p}(U)`。
则 `u ∈ W^{1,p}_0(U)`：取磨光序列 `u^ε`（`ε = 1/(k+1)`）作为逼近。

证明：`Approximation.exists_testFunction_approx_of_hasCompactSupport` 已给出磨光逼近，
只差它的两条假设：

* `LocallyIntegrable u volume`：由 `u ∈ L^p(ℝⁿ)` 与 `1 ≤ p` 得
  （`MemLp.locallyIntegrable`），而 `u ∈ L^p(ℝⁿ)` 由 `u ∈ L^p(U)`、`u` 在
  `Uᶜ ⊆ (tsupport u)ᶜ` 上为零、以及 `L^p` 的两个互补限制可合并得到；
* 各阶弱导数在全空间 `L^p` 中：弱导数的局部性
  （`HasWeakDeriv.ae_eq_zero_of_eq_zero_on_open`，用于 `u` 在开集
  `(tsupport u)ᶜ` 上恒为零）说明弱导数在 `(tsupport u)ᶜ ⊇ Uᶜ` 上 a.e. 为零，
  于是它在 `U` 内 `L^p` 即整体 `L^p`；而弱导数的选取与 `L^p` 代表性无关
  （`HasWeakDerivMulti.ae_eq`）。 -/
theorem hardySharp_memWkp0On_of_hasCompactSupport {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hcomp : HasCompactSupport u) (hsub : tsupport u ⊆ U)
    (hu : MemWkpOn p 1 U u) : MemWkp0On p 1 U u := by
  classical
  have hWm : MeasurableSet (tsupport u)ᶜ := (isClosed_tsupport u).isOpen_compl.measurableSet
  have haeu : u =ᵐ[volume.restrict (tsupport u)ᶜ] 0 := by
    filter_upwards [ae_restrict_mem hWm] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  have hUc : Uᶜ ⊆ (tsupport u)ᶜ := Set.compl_subset_compl.mpr hsub
  -- `u ∈ L^p(ℝⁿ)`
  have hMLu : MemLp u p volume := by
    obtain ⟨u₀, hu₀, hu₀mem⟩ := hu [] (by simp)
    rw [show u₀ = u from hu₀] at hu₀mem
    exact hardySharp_memLp_of_restrict_compl hU.measurableSet hu₀mem
      (hardySharp_memLp_restrict_compl_of_ae_eq_zero haeu hUc)
  have hLI : LocallyIntegrable u volume := hMLu.locallyIntegrable hp1
  refine ⟨hu, ?_⟩
  refine exists_testFunction_approx_of_hasCompactSupport hp1 hp hU hcomp hsub hLI hu ?_
  -- 各阶弱导数的整体 `L^p` 性
  intro α hα g hg
  rcases α with _ | ⟨i, is⟩
  · rwa [show g = u from hg]
  · have his : is = [] := by
      simp only [List.length_cons] at hα
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst his
    obtain ⟨g₀, hg₀, hg₀mem⟩ := hu [i] (by simp)
    have hgg₀ : g =ᵐ[volume] g₀ := HasWeakDerivMulti.ae_eq hg hg₀
    obtain ⟨h, hh, hgd⟩ := hg
    rw [show h = u from hh] at hgd
    have haeg : g =ᵐ[volume.restrict (tsupport u)ᶜ] 0 :=
      hgd.ae_eq_zero_of_eq_zero_on_open (isClosed_tsupport u).isOpen_compl haeu
    exact hardySharp_memLp_of_restrict_compl hU.measurableSet
      (hg₀mem.ae_eq (ae_mono Measure.restrict_le_self hgg₀.symm))
      (hardySharp_memLp_restrict_compl_of_ae_eq_zero haeg hUc)


/-! ## 伸缩下的弱导数 -/

/-- 局部可积函数在正伸缩 `x ↦ c • x` 下仍局部可积（`c > 0`）。

证明：局部可积性化到紧集上的可积性（`locallyIntegrable_iff`）；`c • K` 仍紧，
`K.indicator (w ∘ (c • ·))` 与 `(c • K).indicator w ∘ (c • ·)` 逐点相等，
后者由 `Integrable.comp_smul`（伸缩换元）从 `w` 在 `c • K` 上的可积性得到。 -/
theorem hardySharp_locallyIntegrable_comp_smul {c : ℝ} (hc : 0 < c)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : LocallyIntegrable w volume) :
    LocallyIntegrable (fun x => w (c • x)) volume := by
  rw [locallyIntegrable_iff] at hw ⊢
  intro k hk
  have hkc : IsCompact ((fun y : EuclideanSpace ℝ (Fin n) => c • y) '' k) :=
    hk.image (continuous_const_smul c)
  have hinte : Integrable (((fun y : EuclideanSpace ℝ (Fin n) => c • y) '' k).indicator w) volume :=
    (integrable_indicator_iff hkc.measurableSet).mpr (hw _ hkc)
  have hcomp := hinte.comp_smul hc.ne'
  have hcongr : (fun x => ((fun y : EuclideanSpace ℝ (Fin n) => c • y) '' k).indicator w (c • x))
      = fun x => k.indicator (fun y => w (c • y)) x := by
    funext x
    by_cases hx : x ∈ k
    · have hcx : c • x ∈ (fun y : EuclideanSpace ℝ (Fin n) => c • y) '' k := ⟨x, hx, rfl⟩
      rw [Set.indicator_of_mem hcx, Set.indicator_of_mem hx]
    · have hcx : c • x ∉ (fun y : EuclideanSpace ℝ (Fin n) => c • y) '' k := by
        intro hcon
        obtain ⟨y, hy, hyx⟩ := hcon
        apply hx
        have h3 := congrArg (fun z => c⁻¹ • z) hyx
        rw [smul_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, one_smul] at h3
        simpa [h3] using hy
      rw [Set.indicator_of_notMem hcx, Set.indicator_of_notMem hx]
  rw [hcongr] at hcomp
  exact (integrable_indicator_iff hk.measurableSet).mp hcomp

/-- **伸缩的弱导数链式法则**：若 `c > 0` 且 `g` 是 `u` 沿方向 `i` 的弱导数，
则 `x ↦ c * g (c • x)` 是 `x ↦ u (c • x)` 沿 `i` 的弱导数。

证明：局部可积性由 `hardySharp_locallyIntegrable_comp_smul` 给出。对试验函数 `φ`，
令 `ψ(y) = φ(c⁻¹ • y)`（仍光滑、紧支撑），由 `u` 的弱导数公式得
`∫ u ∂ᵢψ = -∫ g ψ`；链式法则给出 `∂ᵢψ(y) = c⁻¹ ∂ᵢφ(c⁻¹ • y)`，
再用伸缩换元 `∫ F(c • x) dx = |c^N|⁻¹ ∫ F`（`N = finrank ℝ ℝⁿ = n`）把两边
都归到 `y` 变量，得 `∫ u(c • x)∂ᵢφ = -c|c^N|⁻¹ ∫ g ψ = -∫ c g(c • x) φ`。 -/
theorem hardySharp_hasWeakDeriv_smul {c : ℝ} (hc : 0 < c)
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} (h : HasWeakDeriv u g i) :
    HasWeakDeriv (fun x => u (c • x)) (fun x => c * g (c • x)) i := by
  have hcn : c ≠ 0 := hc.ne'
  refine ⟨hardySharp_locallyIntegrable_comp_smul hc h.1, ?_, ?_⟩
  · have h1 := hardySharp_locallyIntegrable_comp_smul hc h.2.1
    show LocallyIntegrable (fun x => c * g (c • x)) volume
    exact h1.smul c
  intro φ hφ hcφ
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => φ (c⁻¹ • y) with hψdef
  have hψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ :=
    hφ.comp (ContinuousLinearMap.contDiff (c⁻¹ • ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin n))))
  have hψc : HasCompactSupport ψ := hcφ.comp_smul (c := c⁻¹) (inv_ne_zero hcn)
  have hkey : ∫ y, u y * (fderiv ℝ ψ y) (EuclideanSpace.single i 1)
      = -∫ y, g y * ψ y := h.integral_eq_neg hψcd hψc
  -- 链式法则：`∂ᵢψ(y) = c⁻¹ ∂ᵢφ(c⁻¹ • y)`
  have hfderivψ : ∀ y : EuclideanSpace ℝ (Fin n),
      (fderiv ℝ ψ y) (EuclideanSpace.single i 1)
        = c⁻¹ * (fderiv ℝ φ (c⁻¹ • y)) (EuclideanSpace.single i 1) := by
    intro y
    have hφd : HasFDerivAt φ (fderiv ℝ φ (c⁻¹ • y)) (c⁻¹ • y) :=
      (hφ.differentiable (by simp) (c⁻¹ • y)).hasFDerivAt
    have hLd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => c⁻¹ • z)
        (c⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
      ContinuousLinearMap.hasFDerivAt (c⁻¹ • ContinuousLinearMap.id ℝ
        (EuclideanSpace ℝ (Fin n)))
    have hcomp : HasFDerivAt ψ ((fderiv ℝ φ (c⁻¹ • y)).comp
        (c⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) y := hφd.comp y hLd
    rw [hcomp.fderiv]
    simp [smul_eq_mul]
  -- 左边：换元 `x ↦ c • x`
  have hstep : ∀ y : EuclideanSpace ℝ (Fin n),
      u y * (fderiv ℝ φ (c⁻¹ • y)) (EuclideanSpace.single i 1)
        = c * (u y * (fderiv ℝ ψ y) (EuclideanSpace.single i 1)) := by
    intro y
    have hy := hfderivψ y
    have h1 : (fderiv ℝ φ (c⁻¹ • y)) (EuclideanSpace.single i 1)
        = c * (fderiv ℝ ψ y) (EuclideanSpace.single i 1) := by
      rw [hy, ← mul_assoc, mul_inv_cancel₀ hcn, one_mul]
    rw [h1]; ring
  have hLHS : ∫ x, u (c • x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = |(c ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹| * (-c) *
        ∫ y, g y * ψ y := by
    have h1 : ∫ x, u (c • x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
        = |(c ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹| *
          ∫ y, u y * (fderiv ℝ φ (c⁻¹ • y)) (EuclideanSpace.single i 1) := by
      have hcv := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (fun y => u y * (fderiv ℝ φ (c⁻¹ • y)) (EuclideanSpace.single i 1)) c
      rw [smul_eq_mul] at hcv
      rw [← hcv]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [inv_smul_smul₀ hcn x]
    have h2 : ∫ y, u y * (fderiv ℝ φ (c⁻¹ • y)) (EuclideanSpace.single i 1)
        = -c * ∫ y, g y * ψ y := by
      calc ∫ y, u y * (fderiv ℝ φ (c⁻¹ • y)) (EuclideanSpace.single i 1)
          = ∫ y, c * (u y * (fderiv ℝ ψ y) (EuclideanSpace.single i 1)) :=
            integral_congr_ae (Filter.Eventually.of_forall hstep)
        _ = c * ∫ y, u y * (fderiv ℝ ψ y) (EuclideanSpace.single i 1) :=
            integral_const_mul c _
        _ = c * (-∫ y, g y * ψ y) := by rw [hkey]
        _ = -c * ∫ y, g y * ψ y := by ring
    rw [h1, h2]; ring
  -- 右边：换元 `x ↦ c • x`
  have hRHS : ∫ x, (c * g (c • x)) * φ x
      = c * |(c ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹| *
        ∫ y, g y * ψ y := by
    have h1 : ∫ x, (c * g (c • x)) * φ x = c * ∫ x, g (c • x) * φ x := by
      rw [← integral_const_mul c (fun x => g (c • x) * φ x)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      ring
    have h2 : ∫ x, g (c • x) * φ x
        = |(c ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹| *
          ∫ y, g y * ψ y := by
      have hcv := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (fun y => g y * φ (c⁻¹ • y)) c
      rw [smul_eq_mul] at hcv
      rw [← hcv]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [inv_smul_smul₀ hcn x]
    rw [h1, h2]; ring
  rw [hLHS, hRHS]
  ring


/-! ## 截断工具：`ContDiffBump`、伸缩换元、Fatou

本节的工具用于把 `hardySharp_contDiff`（要求 `u` 在 `0` 附近为零）推广到
`hardySharp_contDiff_of_hasCompactSupport`（只要求紧支撑）。
`hardySharpBump` 是 `rIn = 1`、`rOut = 2` 的标准光滑 bump；
`hardySharpCut n k x = θ(c_k x)`（`c_k = k+1`）；`hardySharpTrunc n u k = u(1-θ(c_k ·))`。 -/

/-- 紧支撑连续函数在全空间一致有界。 -/
theorem hardySharp_exists_abs_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) : ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := (hc.isCompact.image hf).isBounded.exists_norm_le
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · have h1 : ‖f x‖ ≤ C := hC (f x) ⟨x, hx, rfl⟩
    calc |f x| = ‖f x‖ := (Real.norm_eq_abs _).symm
      _ ≤ C := h1
      _ ≤ max C 0 := le_max_left _ _
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact le_max_right _ _

noncomputable def hardySharpBump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ⟨1, 2, one_pos, one_lt_two⟩

@[simp] theorem hardySharpBump_rIn (n : ℕ) : (hardySharpBump n).rIn = 1 := rfl

@[simp] theorem hardySharpBump_rOut (n : ℕ) : (hardySharpBump n).rOut = 2 := rfl

theorem hardySharpBump_contDiff (n : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : EuclideanSpace ℝ (Fin n) => hardySharpBump n x) :=
  (hardySharpBump n).contDiff (n := ⊤)

theorem hardySharpBump_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ hardySharpBump n x := (hardySharpBump n).nonneg

theorem hardySharpBump_le_one (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    hardySharpBump n x ≤ 1 := (hardySharpBump n).le_one

theorem hardySharpBump_eq_zero (n : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : 2 ≤ ‖x‖) :
    hardySharpBump n x = 0 := by
  refine (hardySharpBump n).zero_of_le_dist ?_
  simpa using hx

theorem hardySharpBump_eq_one (n : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    hardySharpBump n x = 1 := by
  refine (hardySharpBump n).one_of_mem_closedBall ?_
  simpa using hx

theorem hardySharpBump_hasCompactSupport (n : ℕ) :
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) => hardySharpBump n x) :=
  (hardySharpBump n).hasCompactSupport

theorem hardySharpBump_integrable_norm_fderiv (n : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      ‖fderiv ℝ (fun y => hardySharpBump n y) x‖) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
      ‖fderiv ℝ (fun y => hardySharpBump n y) x‖) := by
    have h2 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y) :=
      (hardySharpBump_contDiff n).of_le (by simp)
    exact (h2.continuous_fderiv (by norm_num)).norm
  have hcs : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) =>
      ‖fderiv ℝ (fun y => hardySharpBump n y) x‖) := by
    have hs := hasCompactSupport_norm_fderiv_sq (hardySharpBump_hasCompactSupport n)
    have hiff : ∀ x : EuclideanSpace ℝ (Fin n),
        (‖fderiv ℝ (fun y => hardySharpBump n y) x‖ ≠ 0) ↔
        (‖fderiv ℝ (fun y => hardySharpBump n y) x‖ ^ 2 ≠ 0) := by
      intro x
      constructor
      · intro h h2
        refine h ?_
        rw [pow_two] at h2
        exact mul_self_eq_zero.mp h2
      · intro h h2
        exact h (by rw [h2]; norm_num)
    have hsub : tsupport (fun x : EuclideanSpace ℝ (Fin n) =>
        ‖fderiv ℝ (fun y => hardySharpBump n y) x‖) ⊆
        tsupport (fun x : EuclideanSpace ℝ (Fin n) =>
          ‖fderiv ℝ (fun y => hardySharpBump n y) x‖ ^ 2) :=
      closure_mono fun x hx => (hiff x).mp hx
    exact hs.of_isClosed_subset (isClosed_tsupport _) hsub
  exact hcont.integrable_of_hasCompactSupport hcs

/-- 截断半径序列 `c k = k + 1`。 -/
noncomputable def hardySharpC (k : ℕ) : ℝ := (k : ℝ) + 1

@[simp] theorem hardySharpC_apply (k : ℕ) : hardySharpC k = (k : ℝ) + 1 := rfl

theorem hardySharpC_pos (k : ℕ) : 0 < hardySharpC k := by
  rw [hardySharpC_apply]
  have := Nat.cast_nonneg (α := ℝ) k
  linarith

theorem hardySharpC_ge_one (k : ℕ) : 1 ≤ hardySharpC k := by
  rw [hardySharpC_apply]
  have := Nat.cast_nonneg (α := ℝ) k
  linarith

theorem hardySharpC_ne_zero (k : ℕ) : hardySharpC k ≠ 0 := (hardySharpC_pos k).ne'

theorem hardySharpC_tendsto : Tendsto hardySharpC atTop atTop := by
  have h2 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact h2

/-- 截断函数 `θ(c_k · x)`。 -/
noncomputable def hardySharpCut (n : ℕ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  hardySharpBump n (hardySharpC k • x)

/-- 截断后的函数 `u · (1 - θ(c_k · x))`。 -/
noncomputable def hardySharpTrunc (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := u x * (1 - hardySharpCut n k x)

section Cut

variable (n : ℕ) (k : ℕ)

theorem hardySharpCut_contDiff :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (hardySharpCut n k) := by
  show ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : EuclideanSpace ℝ (Fin n) =>
    hardySharpBump n (hardySharpC k • x))
  exact (hardySharpBump_contDiff n).comp (ContinuousLinearMap.contDiff
    (hardySharpC k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))

theorem hardySharpCut_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ hardySharpCut n k x :=
  hardySharpBump_nonneg n _

theorem hardySharpCut_le_one (x : EuclideanSpace ℝ (Fin n)) : hardySharpCut n k x ≤ 1 :=
  hardySharpBump_le_one n _

theorem hardySharpCut_continuous : Continuous (hardySharpCut n k) :=
  (hardySharpCut_contDiff n k).continuous

theorem hardySharpCut_eq_one {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ (hardySharpC k)⁻¹) :
    hardySharpCut n k x = 1 := by
  refine hardySharpBump_eq_one n ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hardySharpC_pos k)]
  have h2 : hardySharpC k * ‖x‖ ≤ 1 := by
    calc hardySharpC k * ‖x‖ ≤ hardySharpC k * (hardySharpC k)⁻¹ :=
          mul_le_mul_of_nonneg_left hx (le_of_lt (hardySharpC_pos k))
      _ = 1 := mul_inv_cancel₀ (hardySharpC_ne_zero k)
  linarith

theorem hardySharpCut_eq_zero {x : EuclideanSpace ℝ (Fin n)}
    (hx : 2 ≤ hardySharpC k * ‖x‖) : hardySharpCut n k x = 0 := by
  refine hardySharpBump_eq_zero n ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hardySharpC_pos k)]
  linarith

end Cut

section Trunc

variable (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ)

theorem hardySharpTrunc_contDiff (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (hardySharpTrunc n u k) := by
  show ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : EuclideanSpace ℝ (Fin n) =>
    u x * (1 - hardySharpCut n k x))
  exact hu.mul (contDiff_const.sub (hardySharpCut_contDiff n k))

theorem hardySharpTrunc_hasCompactSupport (hc : HasCompactSupport u) :
    HasCompactSupport (hardySharpTrunc n u k) := by
  have hsupp : Function.support (hardySharpTrunc n u k) ⊆ tsupport u := by
    intro x hx
    have hne : u x * (1 - hardySharpCut n k x) ≠ 0 := hx
    exact subset_tsupport u (Function.mem_support.mpr (left_ne_zero_of_mul hne))
  exact hc.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal hsupp (isClosed_tsupport u))

theorem hardySharpTrunc_vanishes :
    ∃ δ > 0, ∀ x, ‖x‖ < δ → hardySharpTrunc n u k x = 0 := by
  refine ⟨(hardySharpC k)⁻¹, inv_pos.mpr (hardySharpC_pos k), fun x hx => ?_⟩
  have h1 : hardySharpCut n k x = 1 := hardySharpCut_eq_one n k (le_of_lt hx)
  simp [hardySharpTrunc, h1]

end Trunc

theorem hardySharpTrunc_fderiv_bound (n : ℕ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (hardySharpTrunc n u k) x‖ ≤
      ‖fderiv ℝ u x‖ * (1 - hardySharpCut n k x)
        + |u x| * (hardySharpC k *
            ‖fderiv ℝ (fun y => hardySharpBump n y) (hardySharpC k • x)‖) := by
  have hθd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => hardySharpCut n k y)
      ((fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
          (hardySharpC k • x)).comp
        (hardySharpC k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => hardySharpC k • y)
        (hardySharpC k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
      ContinuousLinearMap.hasFDerivAt
        (hardySharpC k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
          (hardySharpC k • x)) (hardySharpC k • x) :=
      ((hardySharpBump_contDiff n).differentiable (by simp) _).hasFDerivAt
    exact h2.comp x h1
  have hud : HasFDerivAt u (fderiv ℝ u x) x := (hu.differentiable (by simp) x).hasFDerivAt
  have h1d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => 1 - hardySharpCut n k y)
      (0 - ((fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
          (hardySharpC k • x)).comp
        (hardySharpC k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) x :=
    (hasFDerivAt_const (x := x) (c := (1 : ℝ))).sub hθd
  have hvd : HasFDerivAt (hardySharpTrunc n u k)
      ((1 - hardySharpCut n k x) • fderiv ℝ u x
        + u x • (0 - ((fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
            (hardySharpC k • x)).comp
          (hardySharpC k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))))) x := by
    show HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) =>
      u y * (1 - hardySharpCut n k y)) _ x
    have h := hud.mul h1d
    rw [add_comm] at h
    exact h
  rw [hvd.fderiv]
  have hcut0 : 0 ≤ 1 - hardySharpCut n k x := by linarith [hardySharpCut_le_one n k x]
  have hLnorm : ‖hardySharpC k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖
      ≤ hardySharpC k := by
    calc ‖hardySharpC k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖
        = ‖hardySharpC k‖ * ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))‖ :=
          norm_smul _ _
      _ ≤ ‖hardySharpC k‖ * 1 := by
          gcongr
          exact ContinuousLinearMap.norm_id_le
      _ = hardySharpC k := by
          rw [mul_one, Real.norm_eq_abs, abs_of_pos (hardySharpC_pos k)]
  have hcomp : ‖(fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
        (hardySharpC k • x)).comp
        (hardySharpC k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))‖
      ≤ hardySharpC k *
        ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
          (hardySharpC k • x)‖ := by
    calc ‖(fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
          (hardySharpC k • x)).comp
          (hardySharpC k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))‖
        ≤ ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
            (hardySharpC k • x)‖ *
              ‖hardySharpC k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
            (hardySharpC k • x)‖ * hardySharpC k := by gcongr
      _ = hardySharpC k *
            ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
              (hardySharpC k • x)‖ := mul_comm _ _
  refine (norm_add_le _ _).trans ?_
  have e1 : ‖(1 - hardySharpCut n k x) • fderiv ℝ u x‖
      = (1 - hardySharpCut n k x) * ‖fderiv ℝ u x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcut0]
  have e2 : ‖u x • (0 - ((fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
        (hardySharpC k • x)).comp
        (hardySharpC k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))))‖
      = |u x| * ‖((fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
        (hardySharpC k • x)).comp
        (hardySharpC k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))‖ := by
    rw [norm_smul, Real.norm_eq_abs, zero_sub, norm_neg]
  rw [e1, e2]
  have h1 : (1 - hardySharpCut n k x) * ‖fderiv ℝ u x‖ ≤ 1 * ‖fderiv ℝ u x‖ := by
    gcongr
    linarith [hardySharpCut_nonneg n k x]
  have h2 : |u x| * ‖((fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
        (hardySharpC k • x)).comp
        (hardySharpC k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))‖
      ≤ |u x| * (hardySharpC k *
        ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
          (hardySharpC k • x)‖) := by
    gcongr
  nlinarith [h1, h2]

theorem hardySharpC_mul_inv_pow {k m : ℕ} (hm : 1 ≤ m) :
    hardySharpC k * ((hardySharpC k) ^ m)⁻¹ = ((hardySharpC k) ^ (m - 1))⁻¹ := by
  have hc : hardySharpC k ≠ 0 := hardySharpC_ne_zero k
  have hpow : (hardySharpC k) ^ m = (hardySharpC k) ^ (m - 1) * hardySharpC k := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ]
  rw [hpow, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

theorem hardySharpC_sq_mul_inv_pow {k m : ℕ} (hm : 2 ≤ m) :
    (hardySharpC k) ^ 2 * ((hardySharpC k) ^ m)⁻¹ = ((hardySharpC k) ^ (m - 2))⁻¹ := by
  have hc : hardySharpC k ≠ 0 := hardySharpC_ne_zero k
  have hpow : (hardySharpC k) ^ m = (hardySharpC k) ^ (m - 2) * (hardySharpC k) ^ 2 := by
    conv_lhs => rw [show m = (m - 2) + 2 by omega]
    rw [pow_add]
  rw [hpow, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hc), one_mul]


/-! ## 全空间 Hardy 不等式（`C_c^∞`，去掉「支集远离原点」） -/

set_option maxHeartbeats 4000000 in
/-- **Hardy 不等式（全空间，`C_c^∞`，最优常数）**：设 `n ≥ 3`，`u` 紧支撑 `C^∞`（**不再要求**
在 `0` 附近为零）。则 `∫ u²/|x|² ≤ (2/(n-2))² ∫ |Du|²`。

证明：令 `θ` 为 `rIn = 1`、`rOut = 2` 的光滑 bump，`v_k(x) = u(x)(1 - θ((k+1)x))`。
则 `v_k` 在 `B(0,1/(k+1))` 上为零、紧支撑，故由 `hardySharp_contDiff` 得
`∫v_k²/|x|² ≤ K∫|Dv_k|²`。由 `|Dv_k| ≤ ‖Du‖(1-θ_k) + |u|(k+1)‖Dθ((k+1)·)‖`、
`‖Du‖` 与 `|u|` 的一致界、以及伸缩换元 `∫‖Dθ(c·)‖² = c^{-n}∫‖Dθ‖²` 得
`∫|Dv_k|² ≤ ∫|Du|² + O((k+1)^{-(n-1)})`。最后 `v_k → u` 于 `x ≠ 0`，用 Fatou 引理
`lintegral_liminf_le` 取 `k → ∞`。 -/
theorem hardySharp_contDiff_of_hasCompactSupport (hn : 3 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (hc : HasCompactSupport u) :
    ∫ x, u x ^ 2 / ‖x‖ ^ 2 ≤ (2 / ((n : ℝ) - 2)) ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  -- 常数与积分
  set K : ℝ := (2 / ((n : ℝ) - 2)) ^ 2 with hK
  have hKnn : 0 ≤ K := by rw [hK]; positivity
  set I : ℝ := ∫ x, ‖fderiv ℝ u x‖ ^ 2 with hI
  have hInn : 0 ≤ I := integral_nonneg fun x => by positivity
  set D1 : ℝ := ∫ y, ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => hardySharpBump n z) y‖
    with hD1
  set D2 : ℝ := ∫ y, ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => hardySharpBump n z) y‖ ^ 2
    with hD2
  have hD1int : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      ‖fderiv ℝ (fun z => hardySharpBump n z) y‖) :=
    hardySharpBump_integrable_norm_fderiv n
  have hD2int : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      ‖fderiv ℝ (fun z => hardySharpBump n z) y‖ ^ 2) := by
    have h2 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) => hardySharpBump n z) :=
      (hardySharpBump_contDiff n).of_le (by simp)
    exact ((h2.continuous_fderiv (by norm_num)).norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_norm_fderiv_sq (hardySharpBump_hasCompactSupport n))
  -- 一致界
  obtain ⟨Mu, hMu0, hMu⟩ := hardySharp_exists_abs_le hu.continuous hc
  have hfdc : Continuous (fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ u x‖) := by
    have h1 : ContDiff ℝ 1 u := hu.of_le (by simp)
    exact (h1.continuous_fderiv (by norm_num)).norm
  have hfdcs : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ u x‖) := by
    have hs := hasCompactSupport_norm_fderiv_sq hc
    have hiff : ∀ x : EuclideanSpace ℝ (Fin n),
        (‖fderiv ℝ u x‖ ≠ 0) ↔ (‖fderiv ℝ u x‖ ^ 2 ≠ 0) := by
      intro x
      constructor
      · intro h h2
        refine h ?_
        rw [pow_two] at h2
        exact mul_self_eq_zero.mp h2
      · intro h h2
        exact h (by rw [h2]; norm_num)
    exact hs.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun x hx => (hiff x).mp hx)
  obtain ⟨Cdu, hCdu0, hCdu⟩ := hardySharp_exists_abs_le hfdc hfdcs
  -- 误差项
  set r : ℕ → ℝ := fun k => 2 * Cdu * Mu * D1 * ((hardySharpC k) ^ (n - 1))⁻¹
      + Mu ^ 2 * D2 * ((hardySharpC k) ^ (n - 2))⁻¹ with hr
  have hrnn : ∀ k, 0 ≤ r k := by
    intro k
    have hD1nn : 0 ≤ D1 := integral_nonneg fun x => by positivity
    have hD2nn : 0 ≤ D2 := integral_nonneg fun x => by positivity
    have h1 : 0 ≤ ((hardySharpC k) ^ (n - 1))⁻¹ :=
      inv_nonneg.mpr (pow_nonneg (le_of_lt (hardySharpC_pos k)) _)
    have h2 : 0 ≤ ((hardySharpC k) ^ (n - 2))⁻¹ :=
      inv_nonneg.mpr (pow_nonneg (le_of_lt (hardySharpC_pos k)) _)
    have h3 : 0 ≤ 2 * Cdu * Mu * D1 := by positivity
    have h4 : 0 ≤ Mu ^ 2 * D2 := by positivity
    exact add_nonneg (mul_nonneg h3 h1) (mul_nonneg h4 h2)
  have hrtend : Tendsto r atTop (𝓝 0) := by
    have hpow1 : ∀ m : ℕ, 1 ≤ m → Tendsto (fun k => (hardySharpC k) ^ m) atTop atTop := by
      intro m hm
      refine tendsto_atTop_mono (fun k => ?_) hardySharpC_tendsto
      calc hardySharpC k = (hardySharpC k) ^ 1 := (pow_one _).symm
        _ ≤ (hardySharpC k) ^ m := pow_le_pow_right₀ (hardySharpC_ge_one k) hm
    have h1 : Tendsto (fun k => ((hardySharpC k) ^ (n - 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hpow1 (n - 1) (by omega))
    have h2 : Tendsto (fun k => ((hardySharpC k) ^ (n - 2))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hpow1 (n - 2) (by omega))
    have h3 : Tendsto (fun k => 2 * Cdu * Mu * D1 * ((hardySharpC k) ^ (n - 1))⁻¹)
        atTop (𝓝 (2 * Cdu * Mu * D1 * 0)) := h1.const_mul _
    have h4 : Tendsto (fun k => Mu ^ 2 * D2 * ((hardySharpC k) ^ (n - 2))⁻¹)
        atTop (𝓝 (Mu ^ 2 * D2 * 0)) := h2.const_mul _
    have h5 := h3.add h4
    simp only [mul_zero, add_zero] at h5
    exact h5
  -- 逐 `k` 的导数平方积分估计
  have hstep : ∀ k : ℕ, ∫ x, ‖fderiv ℝ (hardySharpTrunc n u k) x‖ ^ 2 ≤ I + r k := by
    intro k
    set c : ℝ := hardySharpC k with hc'
    set dθ : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x => ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => hardySharpBump n z) x‖ with hdθ
    have hdθnn : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ dθ x := fun x => norm_nonneg _
    set G : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x => 2 * Cdu * Mu * c * dθ (c • x) with hG
    set H : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x => Mu ^ 2 * c ^ 2 * (dθ (c • x)) ^ 2 with hH
    -- 逐点估计
    have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
        ‖fderiv ℝ (hardySharpTrunc n u k) x‖ ^ 2
          ≤ ‖fderiv ℝ u x‖ ^ 2 + G x + H x := by
      intro x
      have h1 := hardySharpTrunc_fderiv_bound n hu k x
      have hA : ‖fderiv ℝ u x‖ * (1 - hardySharpCut n k x) ≤ Cdu := by
        have h2 : 0 ≤ 1 - hardySharpCut n k x := by linarith [hardySharpCut_le_one n k x]
        have h3 : 0 ≤ ‖fderiv ℝ u x‖ := norm_nonneg _
        have h4 : ‖fderiv ℝ u x‖ * (1 - hardySharpCut n k x) ≤ ‖fderiv ℝ u x‖ * 1 := by
          gcongr
          linarith [hardySharpCut_nonneg n k x]
        exact h4.trans (by simpa [abs_of_nonneg (norm_nonneg _)] using hCdu x)
      have hcpos : 0 ≤ c := by rw [hc']; exact le_of_lt (hardySharpC_pos k)
      have hdθx : 0 ≤ dθ (c • x) := norm_nonneg _
      have hB : |u x| * (c * dθ (c • x)) ≤ Mu * (c * dθ (c • x)) :=
        mul_le_mul_of_nonneg_right (hMu x) (mul_nonneg hcpos hdθx)
      have hB0 : 0 ≤ Mu * (c * dθ (c • x)) := mul_nonneg hMu0 (mul_nonneg hcpos hdθx)
      have hsq : ‖fderiv ℝ (hardySharpTrunc n u k) x‖ ^ 2
          ≤ (‖fderiv ℝ u x‖ * (1 - hardySharpCut n k x)
              + |u x| * (c * dθ (c • x))) ^ 2 := by
        have h6 : 0 ≤ ‖fderiv ℝ (hardySharpTrunc n u k) x‖ := norm_nonneg _
        nlinarith [h6, h1]
      have hexp : (‖fderiv ℝ u x‖ * (1 - hardySharpCut n k x)
            + |u x| * (c * dθ (c • x))) ^ 2
          ≤ ‖fderiv ℝ u x‖ ^ 2 + 2 * Cdu * Mu * c * dθ (c • x) + Mu ^ 2 * c ^ 2 * (dθ (c • x)) ^ 2 := by
        have h7 : (‖fderiv ℝ u x‖ * (1 - hardySharpCut n k x)) ^ 2 ≤ ‖fderiv ℝ u x‖ ^ 2 := by
          have h8 : (1 - hardySharpCut n k x) ^ 2 ≤ 1 := by
            have h9 : 0 ≤ 1 - hardySharpCut n k x := by linarith [hardySharpCut_le_one n k x]
            have h10 : 1 - hardySharpCut n k x ≤ 1 := by linarith [hardySharpCut_nonneg n k x]
            nlinarith
          calc (‖fderiv ℝ u x‖ * (1 - hardySharpCut n k x)) ^ 2
              = ‖fderiv ℝ u x‖ ^ 2 * (1 - hardySharpCut n k x) ^ 2 := by ring
            _ ≤ ‖fderiv ℝ u x‖ ^ 2 * 1 := by gcongr
            _ = ‖fderiv ℝ u x‖ ^ 2 := mul_one _
        have h11 : 2 * (‖fderiv ℝ u x‖ * (1 - hardySharpCut n k x))
            * (|u x| * (c * dθ (c • x))) ≤ 2 * Cdu * Mu * c * dθ (c • x) := by
          have h12 : ‖fderiv ℝ u x‖ * (1 - hardySharpCut n k x) ≤ Cdu := hA
          have h13 : |u x| * (c * dθ (c • x)) ≤ Mu * (c * dθ (c • x)) := hB
          have h14 : 0 ≤ ‖fderiv ℝ u x‖ * (1 - hardySharpCut n k x) := by
            have h9 : 0 ≤ 1 - hardySharpCut n k x := by linarith [hardySharpCut_le_one n k x]
            positivity
          nlinarith [h12, h13, h14, hB0, hCdu0, hMu0, hdθnn x, hardySharpC_pos k,
            mul_nonneg hCdu0 hMu0, mul_nonneg (mul_nonneg hCdu0 hMu0) (le_of_lt (hardySharpC_pos k))]
        have h15 : (|u x| * (c * dθ (c • x))) ^ 2 ≤ Mu ^ 2 * c ^ 2 * (dθ (c • x)) ^ 2 := by
          have h16 : |u x| ≤ Mu := hMu x
          have h17 : |u x| ^ 2 ≤ Mu ^ 2 := by nlinarith [abs_nonneg (u x), hMu0]
          calc (|u x| * (c * dθ (c • x))) ^ 2 = |u x| ^ 2 * (c * dθ (c • x)) ^ 2 := by ring
            _ ≤ Mu ^ 2 * (c * dθ (c • x)) ^ 2 := by
                have h18 : 0 ≤ (c * dθ (c • x)) ^ 2 := by positivity
                gcongr
            _ = Mu ^ 2 * c ^ 2 * (dθ (c • x)) ^ 2 := by ring
        nlinarith [h7, h11, h15]
      calc ‖fderiv ℝ (hardySharpTrunc n u k) x‖ ^ 2
          ≤ (‖fderiv ℝ u x‖ * (1 - hardySharpCut n k x)
              + |u x| * (c * dθ (c • x))) ^ 2 := hsq
        _ ≤ ‖fderiv ℝ u x‖ ^ 2 + 2 * Cdu * Mu * c * dθ (c • x) + Mu ^ 2 * c ^ 2 * (dθ (c • x)) ^ 2 := hexp
        _ = ‖fderiv ℝ u x‖ ^ 2 + G x + H x := by
            show ‖fderiv ℝ u x‖ ^ 2 + 2 * Cdu * Mu * c * dθ (c • x)
              + Mu ^ 2 * c ^ 2 * (dθ (c • x)) ^ 2 = ‖fderiv ℝ u x‖ ^ 2 + G x + H x
            rw [hG, hH]
    -- 可积性
    have hF1int : Integrable (fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ u x‖ ^ 2) :=
      integrable_hardy_norm_sq hu hc
    have hDint : Integrable (fun x : EuclideanSpace ℝ (Fin n) => dθ (c • x)) := by
      have h := hD1int.comp_smul (hardySharpC_ne_zero k)
      simpa [hdθ, hc'] using h
    have hD2int' : Integrable (fun x : EuclideanSpace ℝ (Fin n) => (dθ (c • x)) ^ 2) := by
      have h := hD2int.comp_smul (hardySharpC_ne_zero k)
      simpa [hdθ, hc'] using h
    have hGint : Integrable G := by
      have h := hDint.const_mul (2 * Cdu * Mu * c)
      simpa [hG] using h
    have hHint : Integrable H := by
      have h := hD2int'.const_mul (Mu ^ 2 * c ^ 2)
      simpa [hH] using h
    have hPint : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
        ‖fderiv ℝ (hardySharpTrunc n u k) x‖ ^ 2) :=
      integrable_hardy_norm_sq (hardySharpTrunc_contDiff n u k hu)
        (hardySharpTrunc_hasCompactSupport n u k hc)
    -- 积分值
    have hGval : ∫ x, G x = 2 * Cdu * Mu * D1 * ((hardySharpC k) ^ (n - 1))⁻¹ := by
      have e1 : ∫ x, G x
          = (2 * Cdu * Mu * c) * ∫ x, dθ (c • x) := by
        rw [hG]
        exact integral_const_mul _ _
      have e2 : ∫ x, dθ (c • x) = ((hardySharpC k) ^ n)⁻¹ * D1 := by
        have h := Measure.integral_comp_smul
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (dθ) c
        rw [smul_eq_mul] at h
        rw [h, hdθ]
        rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n from by
          rw [finrank_euclideanSpace, Fintype.card_fin]]
        rw [hD1]
        rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt (hardySharpC_pos k)) n))]
      rw [e1, e2, hc']
      have harith : 2 * Cdu * Mu * hardySharpC k * ((hardySharpC k ^ n)⁻¹ * D1)
          = 2 * Cdu * Mu * D1 * (hardySharpC k * (hardySharpC k ^ n)⁻¹) := by ring
      rw [harith, hardySharpC_mul_inv_pow (by omega : 1 ≤ n)]
    have hHval : ∫ x, H x = Mu ^ 2 * D2 * ((hardySharpC k) ^ (n - 2))⁻¹ := by
      have e1 : ∫ x, H x = (Mu ^ 2 * c ^ 2) * ∫ x, (dθ (c • x)) ^ 2 := by
        rw [hH]
        exact integral_const_mul _ _
      have e2 : ∫ x, (dθ (c • x)) ^ 2 = ((hardySharpC k) ^ n)⁻¹ * D2 := by
        have h := Measure.integral_comp_smul
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (fun y => (dθ y) ^ 2) c
        rw [smul_eq_mul] at h
        rw [h, hdθ]
        rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n from by
          rw [finrank_euclideanSpace, Fintype.card_fin]]
        rw [hD2]
        rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt (hardySharpC_pos k)) n))]
      rw [e1, e2, hc']
      have harith : Mu ^ 2 * hardySharpC k ^ 2 * ((hardySharpC k ^ n)⁻¹ * D2)
          = Mu ^ 2 * D2 * (hardySharpC k ^ 2 * (hardySharpC k ^ n)⁻¹) := by ring
      rw [harith, hardySharpC_sq_mul_inv_pow hn2]
    have esplit1 : ∫ x, (‖fderiv ℝ u x‖ ^ 2 + G x + H x)
        = (∫ x, (‖fderiv ℝ u x‖ ^ 2 + G x)) + ∫ x, H x :=
      integral_add (hF1int.add hGint) hHint
    have esplit2 : ∫ x, (‖fderiv ℝ u x‖ ^ 2 + G x)
        = (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, G x :=
      integral_add hF1int hGint
    have e3 : ∫ x, (‖fderiv ℝ u x‖ ^ 2 + G x + H x)
        = I + 2 * Cdu * Mu * D1 * ((hardySharpC k) ^ (n - 1))⁻¹
          + Mu ^ 2 * D2 * ((hardySharpC k) ^ (n - 2))⁻¹ := by
      rw [esplit1, esplit2, hGval, hHval, hI]
    have hmono := integral_mono hPint ((hF1int.add hGint).add hHint) hpt
    have h4 : ∫ x, ‖fderiv ℝ (hardySharpTrunc n u k) x‖ ^ 2
        ≤ I + 2 * Cdu * Mu * D1 * ((hardySharpC k) ^ (n - 1))⁻¹
          + Mu ^ 2 * D2 * ((hardySharpC k) ^ (n - 2))⁻¹ :=
      le_trans hmono (le_of_eq e3)
    have hrw : I + r k = I + 2 * Cdu * Mu * D1 * ((hardySharpC k) ^ (n - 1))⁻¹
        + Mu ^ 2 * D2 * ((hardySharpC k) ^ (n - 2))⁻¹ := by
      rw [hr]
      ring
    rw [hrw]
    exact h4
  -- Fatou 步
  have hconv : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      Tendsto (fun k => hardySharpTrunc n u k x) atTop (𝓝 (u x)) := by
    intro x hx
    have hb : ∀ᶠ k : ℕ in atTop, 2 ≤ hardySharpC k * ‖x‖ := by
      have h := hardySharpC_tendsto.eventually (eventually_ge_atTop (2 / ‖x‖))
      filter_upwards [h] with k hk
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      calc 2 = (2 / ‖x‖) * ‖x‖ := by field_simp
        _ ≤ hardySharpC k * ‖x‖ := by gcongr
    have heq : ∀ᶠ k : ℕ in atTop, hardySharpTrunc n u k x = u x := by
      filter_upwards [hb] with k hk
      have h0 : hardySharpCut n k x = 0 := hardySharpCut_eq_zero n k hk
      simp [hardySharpTrunc, h0]
    exact tendsto_const_nhds.congr' (heq.mono fun k hk => hk.symm)
  have hmeas : ∀ k : ℕ, Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (hardySharpTrunc n u k x ^ 2 / ‖x‖ ^ 2)) := by
    intro k
    have h2 : Continuous (hardySharpTrunc n u k) := (hardySharpTrunc_contDiff n u k hu).continuous
    measurability
  have hlim_eq : ∫⁻ x, ENNReal.ofReal (u x ^ 2 / ‖x‖ ^ 2)
      = ∫⁻ x, liminf (fun k => ENNReal.ofReal (hardySharpTrunc n u k x ^ 2 / ‖x‖ ^ 2)) atTop := by
    refine lintegral_congr_ae ?_
    have hnull : (volume : Measure (EuclideanSpace ℝ (Fin n))) ({0} : Set _) = 0 :=
      measure_singleton 0
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    have hcont : Continuous (fun t : ℝ => ENNReal.ofReal (t ^ 2 / ‖x‖ ^ 2)) :=
      ENNReal.continuous_ofReal.comp ((continuous_id.pow 2).div_const _)
    exact ((hcont.continuousAt.tendsto.comp (hconv x hx)).liminf_eq).symm
  have hstep1 : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (hardySharpTrunc n u k x ^ 2 / ‖x‖ ^ 2)
      ≤ ENNReal.ofReal (K * (I + r k)) := by
    intro k
    obtain ⟨dk, hdkpos, hdk0⟩ := hardySharpTrunc_vanishes n u k
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
        hardySharpTrunc n u k x ^ 2 / ‖x‖ ^ 2) :=
      integrable_hardy_sq (hardySharpTrunc_contDiff n u k hu)
        (hardySharpTrunc_hasCompactSupport n u k hc) hdkpos hdk0
    have hnn : 0 ≤ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n)))]
        (fun x => hardySharpTrunc n u k x ^ 2 / ‖x‖ ^ 2) :=
      Eventually.of_forall fun x => by positivity
    have hkey : ∫ x, hardySharpTrunc n u k x ^ 2 / ‖x‖ ^ 2
        ≤ K * ∫ x, ‖fderiv ℝ (hardySharpTrunc n u k) x‖ ^ 2 :=
      hardySharp_contDiff hn (hardySharpTrunc_contDiff n u k hu)
        (hardySharpTrunc_hasCompactSupport n u k hc) (hardySharpTrunc_vanishes n u k)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    refine ENNReal.ofReal_le_ofReal ?_
    refine hkey.trans ?_
    exact mul_le_mul_of_nonneg_left (hstep k) hKnn
  have hbound_lintegral : ∫⁻ x, ENNReal.ofReal (u x ^ 2 / ‖x‖ ^ 2)
      ≤ ENNReal.ofReal (K * I) := by
    rw [hlim_eq]
    refine (lintegral_liminf_le hmeas).trans ?_
    have h1 : liminf (fun k => ∫⁻ x, ENNReal.ofReal (hardySharpTrunc n u k x ^ 2 / ‖x‖ ^ 2))
          atTop ≤ liminf (fun k => ENNReal.ofReal (K * (I + r k))) atTop :=
      liminf_le_liminf (Eventually.of_forall hstep1)
    have hKr : Tendsto (fun k => K * (I + r k)) atTop (𝓝 (K * I)) := by
      have h3 : Tendsto (fun k => I + r k) atTop (𝓝 (I + 0)) := tendsto_const_nhds.add hrtend
      have h4 := h3.const_mul K
      simpa using h4
    have h2 : liminf (fun k => ENNReal.ofReal (K * (I + r k))) atTop = ENNReal.ofReal (K * I) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hKr).liminf_eq
    exact h1.trans (le_of_eq h2)
  -- 实积分
  have hnn2 : 0 ≤ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n)))]
      (fun x => u x ^ 2 / ‖x‖ ^ 2) := Eventually.of_forall fun x => by positivity
  have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) => u x ^ 2 / ‖x‖ ^ 2) := by
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin n) => u x ^ 2 / ‖x‖ ^ 2) := by
      have h2 : Continuous u := hu.continuous
      measurability
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    show ∫⁻ x, ‖u x ^ 2 / ‖x‖ ^ 2‖ₑ < ⊤
    rw [lintegral_eNorm_of_nonneg (fun x : EuclideanSpace ℝ (Fin n) => by positivity)]
    exact lt_of_le_of_lt hbound_lintegral ENNReal.ofReal_lt_top
  have h1 : ENNReal.ofReal (∫ x, u x ^ 2 / ‖x‖ ^ 2)
      = ∫⁻ x, ENNReal.ofReal (u x ^ 2 / ‖x‖ ^ 2) :=
    ofReal_integral_eq_lintegral_ofReal hint2 hnn2
  have h2 : ENNReal.ofReal (∫ x, u x ^ 2 / ‖x‖ ^ 2) ≤ ENNReal.ofReal (K * I) := by
    rw [h1]; exact hbound_lintegral
  have h3 : 0 ≤ K * I := mul_nonneg hKnn hInn
  have h4 : ∫ x, u x ^ 2 / ‖x‖ ^ 2 ≤ K * I := (ENNReal.ofReal_le_ofReal_iff h3).mp h2
  simpa [hK, hI] using h4


/-! ## 球上版本（Evans §5.8.2 定理形式） -/

/-- Evans §5.8.2 中的常数 `C = n / (2 (n - 2 + √((n-3)(n-1))))`。 -/
noncomputable def hardyEvansC (n : ℕ) : ℝ :=
  (n : ℝ) / (2 * ((n : ℝ) - 2 + Real.sqrt (((n : ℝ) - 3) * ((n : ℝ) - 1))))

/-- `n ≥ 3` 时 Evans 常数非负（事实上 `C ∈ (1/4, 3/2]`，此处只需非负）。 -/
theorem hardyEvansC_nonneg {n : ℕ} (hn : 3 ≤ n) : 0 ≤ hardyEvansC n := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (0 : ℝ) ≤ ((n : ℝ) - 3) * ((n : ℝ) - 1) := by nlinarith
  have h2 : (0 : ℝ) < 2 * ((n : ℝ) - 2 + Real.sqrt (((n : ℝ) - 3) * ((n : ℝ) - 1))) := by
    have := Real.sqrt_nonneg (((n : ℝ) - 3) * ((n : ℝ) - 1))
    nlinarith
  unfold hardyEvansC
  positivity

/-- **Hardy 不等式（球上，Evans 形式）**。

设 `n ≥ 3`、`r > 0`，`u` 紧支撑 `C^∞` 且在 `B(0,r)` 之外为零（`hsupp`）。
（**不再需要**「`u` 在 `0` 附近为零」这一假设。）则
`∫_{B(0,r)} u²/|x|² ≤ 4 ∫_{B(0,r)} (|Du|² + C u²/r²)`，
其中 `C = n/(2(n-2+√((n-3)(n-1))))`，与 Evans 原文一致。

证明只差记账：`hsupp` 给出 `support u ⊆ B(0,r)`，故 `tsupport u ⊆ closedBall 0 r`。
于是球上的两个积分都等于全空间上的积分——第一个用 `u` 在球外逐点为零
（`setIntegral_eq_integral_of_forall_compl_eq_zero`）；第二个用 `‖Du‖` 在
`tsupport u` 外为零、以及球面零测（`Measure.addHaar_sphere`），
即 `setIntegral_eq_integral_of_ae_compl_eq_zero`。再用全空间最优 Hardy
`∫u²/|x|² ≤ (2/(n-2))² ∫|Du|²` 与 `(2/(n-2))² ≤ 4`（`n ≥ 3`）、
以及 `C ≥ 0` 即得。

注：Evans 原文对一般的 `u ∈ H¹(B(0,r))` 陈述此定理，其证明用球上的 Green 公式
（`F = u²x/|x|`、`g = 1/|x|`）产生 `n u²/r²` 的边界项。本库尚无球上的散度定理，
故此处保留 `hsupp` 假设（支撑含于球内），这是能由
`hardySharp_contDiff_of_hasCompactSupport` 直接搬运的最强形式；去掉 `hsupp` 需要
球面散度定理/球上迹不等式（`∫_{|x|=r} u² dS` 被 `‖u‖_{H¹(B)}` 控制），本库目前没有。
**「`0` 处奇点」这一障碍已于 2026-11-28 用截断 + Fatou 绕开**
（见 `hardySharp_contDiff_of_hasCompactSupport`），故此处不再需要 `hδ`。 -/
theorem hardyInequality_sharp_contDiff (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (hc : HasCompactSupport u) (hsupp : ∀ x, r ≤ ‖x‖ → u x = 0) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, u x ^ 2 / ‖x‖ ^ 2
      ≤ 4 * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
          (‖fderiv ℝ u x‖ ^ 2 + hardyEvansC n * u x ^ 2 / r ^ 2) := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  have hmain := hardySharp_contDiff_of_hasCompactSupport hn hu hc
  have hsupp_sub : Function.support u ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    by_contra hcon
    rw [not_lt] at hcon
    exact hx (hsupp x hcon)
  have htsub : tsupport u ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
    have hcl : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r
        = closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) := (closure_ball 0 hr.ne').symm
    rw [hcl]
    exact closure_mono hsupp_sub
  -- 第一个积分：球上 = 全空间
  have hI : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, u x ^ 2 / ‖x‖ ^ 2
      = ∫ x, u x ^ 2 / ‖x‖ ^ 2 := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)
    have hxr : r ≤ ‖x‖ := by
      rw [Metric.mem_ball, not_lt, dist_zero_right] at hx
      exact hx
    rw [hsupp x hxr]
    simp
  -- 第二个积分：球上 = 全空间（球面零测 + `‖Du‖` 在 `tsupport u` 外为零）
  have hJ : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖fderiv ℝ u x‖ ^ 2
      = ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    have hsphere : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        x ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r :=
      compl_mem_ae_iff.mpr (Measure.addHaar_sphere (μ := volume) 0 r)
    filter_upwards [hsphere] with x hx hxball
    have hxr : r ≤ ‖x‖ := by
      rw [Metric.mem_ball, not_lt, dist_zero_right] at hxball
      exact hxball
    have hxne : ‖x‖ ≠ r := by
      intro h
      exact hx (by rw [Metric.mem_sphere, dist_zero_right]; exact h)
    have hxr' : r < ‖x‖ := lt_of_le_of_ne hxr (Ne.symm hxne)
    have hxt : x ∉ tsupport u := by
      intro hcon
      have hmem := htsub hcon
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      linarith
    have heq : u =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hxt] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hz : fderiv ℝ u x = 0 := by
      rw [heq.fderiv_eq]
      exact fderiv_const_apply 0
    rw [hz]
    simp
  -- 可积性
  have hfint : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) volume := integrable_hardy_norm_sq hu hc
  have hu2int : Integrable (fun x => u x ^ 2) volume := by
    have hsupp2 : HasCompactSupport (fun x => u x ^ 2) := by
      have h := hc.mul_right (f' := u)
      have hfun : (u * u) = fun x => u x ^ 2 := by
        funext x
        simp [pow_two]
      rwa [hfun] at h
    exact (hu.continuous.pow 2).integrable_of_hasCompactSupport hsupp2
  have hgint : Integrable (fun x => hardyEvansC n * u x ^ 2 / r ^ 2) volume := by
    have h := hu2int.const_mul (hardyEvansC n / r ^ 2)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only []
    ring
  -- 右端拆分
  have hsplit : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        (‖fderiv ℝ u x‖ ^ 2 + hardyEvansC n * u x ^ 2 / r ^ 2)
      = (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖fderiv ℝ u x‖ ^ 2)
        + (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
            hardyEvansC n * u x ^ 2 / r ^ 2) :=
    integral_add (hfint.mono_measure Measure.restrict_le_self)
      (hgint.mono_measure Measure.restrict_le_self)
  -- 各分量的符号与常数比较
  have hK : 0 ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      hardyEvansC n * u x ^ 2 / r ^ 2 :=
    integral_nonneg (fun x => by
      have hc0 := hardyEvansC_nonneg hn
      positivity)
  have hJnn : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := integral_nonneg (fun x => by positivity)
  have hc4 : (2 / ((n : ℝ) - 2)) ^ 2 ≤ 4 := by
    have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have hle : 2 / ((n : ℝ) - 2) ≤ 2 := by
      rw [div_le_iff₀ h2]
      linarith
    have hpos : (0 : ℝ) ≤ 2 / ((n : ℝ) - 2) := by positivity
    nlinarith
  rw [hsplit, hI, hJ]
  calc ∫ x, u x ^ 2 / ‖x‖ ^ 2
      ≤ (2 / ((n : ℝ) - 2)) ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := hmain
    _ ≤ 4 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hc4 hJnn
        linarith
    _ ≤ 4 * ((∫ x, ‖fderiv ℝ u x‖ ^ 2)
          + (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
              hardyEvansC n * u x ^ 2 / r ^ 2)) := by linarith



end LeanProject.PDE
