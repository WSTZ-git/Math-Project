import MathNote.PDE.Approximation.CinftyDenseL2
import MathNote.PDE.DifferenceQuotient.DqwW1pRiesz

/-!
# 差商有界 ⟹ 弱导数的收尾：可复用的解析砖块（未关闭目标定理）

**状态：本文件不含目标定理的证明。** `DifferenceQuotientW1p.memW1p_of_diffQuot_bounded`
仍由彼处的一个 `sorry` 承担；本文件只交付收尾所需、已核验的四条独立砖块，供后续拼接。

## 一、内容（零 `sorry`）

* `dqw_test_memLp`：试验函数属于 `L²(V)`（`V` 任意，零延拓）；
* `dqw_test_memLp_top`：试验函数属于任意 `L^q(V)`（紧支撑 + 连续 + 有限指数）；
* `dqw_fderiv_eq_zero_of_notMem_tsupport`：`x ∉ tsupport φ` 时 `(fderiv φ x) eᵢ = 0`；
* `dqw_integrable_mul_fderiv`：`u` 局部可积时 `x ↦ u x · ∂ᵢφ x` 可积（为把
  `φ ↦ ∫ u ∂ᵢφ` 当作 `L²(V)` 上的**线性**泛函所必需）。

## 二、收尾所需的三步与各自状态（精确阻塞）

由 `DqwW1pRiesz.dqw_abs_integral_deriv_le`，`hC` 给出对一切 `φ ∈ C_c^∞(U)`
`|∫ u ∂ᵢφ| ≤ C ‖φ‖_{L^{p'}(U)}`。剩下要把该泛函表示成 `g ∈ L^p(U)`、`‖g‖_p ≤ C`。

1. **`L²` 局部表示**（未在本文件实现）：设 `V` 开、`volume V < ∞`、`2 ≤ r`，则
   `p' = r' ≤ 2`，插值不等式（`eLpNorm_le_eLpNorm_mul_rpow_measure_univ`）
   `‖φ‖_{L^{p'}(V)} ≤ (vol V)^{1/p'-\frac{1}{2}}‖φ‖_{L²(V)}` 给出泛函在 `L²(V)` 上连续。
   所需零件已确认存在于工程/Mathlib：
   `hmz_testFunction_dense_L2`（试验函数在 `L²` 中稠密）、
   `LinearMap.extendOfNorm`（`Mathlib/Analysis/Normed/Operator/Extend.lean`，把稠密
   子空间上的有界线性映射延拓为连续线性映射）、`InnerProductSpace.toDual`
   （Fréchet–Riesz）、`dqw_norm_sub_toLp_le`（`toLp` 的范数换算）、
   `cauchySeq_iff_le_tendsto_0`（若手工做逼近延拓）。剩余工作是约 100–150 行的
   子模/线性映射簿记（试验函数子模 `D`、`T : D →ₗ L²(V)`、`LinearEquiv.ofBijective`
   把 `L` 搬到 `range T` 上）。
2. **常数压到 `C`**（未实现）：`L²` 延拓只给 `‖g‖_{L²(V)} ≤ C(vol V)^{1/p'-\frac{1}{2}}`。
   要得 `‖g‖_{L^p(V)} ≤ C`，须用截断 `Ψ_M = sgn(g)·min(|g|,M)^{p-1}` 与试验函数在
   `L^{p'}(V)` 中的稠密性（由第 1 步的 `L²` 稠密性与 `L² ⊆ L^{p'}` 得），得
   `∫min(|g|,M)^p ≤ C(∫min(|g|,M)^p)^{1/p'}`，即 `(∫min(|g|,M)^p)^{1/p} ≤ C`；
   再对 `M` 用单调收敛。计约 120 行（`Real.rpow` 与 `lintegral_iSup` 的换算为主）。
3. **沿 `V_m = U ∩ B(0,m+1)` 拼接**（未实现）：各 `g_m` 在重叠处 a.e. 相等
   （`hmz_ae_eq_zero_of_forall_testFunction_integral`），取
   `g := limsup_m 1_{V_m}·g_m`（`Measurable.limsup` 保证可测），再用
   `lintegral_iSup` 沿穷竭把 `‖g‖_{L^p(U)} ≤ C` 拼出。计约 100 行。

## 三、`p` 范围的边界（重要修正）

第 1 步的插值不等式要求 `p' ≤ 2`，即 **`p ≥ 2`**。因此

* `2 ≤ p < ∞`：上述 1–3 步可行（估计 350–450 行，本文件只完成第 0 步的砖块）；
* `1 < p < 2`（`p' > 2`）：`L^{p'} ⊄ L²`，`‖ψ‖_{L^{p'}} ≥ (vol V)^{1/p'-\frac{1}{2}}‖ψ‖_{L²}`，
  `L²` 路线**原理上不可能**（取 `|V| = 1`、`ψ(x) = x^{-3/10}` 于 `(0,1)`：
  `‖ψ‖_{L³} ≈ 2.15 > 1.58 ≈ ‖ψ‖_{L²}`）。需 `(L^{p'})^* ≅ L^p`（`p' > 2`）这一
  对偶表示定理，Mathlib v4.36 无此结论（无 `ReflexiveSpace`、无 `Lp` 对偶结果）；
* `p = ∞`：结论要求 `‖g‖_{L^∞} ≤ C`，需 `L¹` 对偶与 `L^∞` 截断，另计。

因此「用 `L²` Riesz 表示 + 截断 + 穷竭」这条路线**只能关闭 `2 ≤ p < ∞`**；
`1 < p < 2` 必须另造 `(L^q)^* ≅ L^{q'}`（`q > 2`，经典证明用 Radon–Nikodym 导数）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、基础引理 -/

/-- 试验函数属于 `L²(V)`（零延拓到整个空间后取 `volume.restrict V`）。 -/
theorem dqw_test_memLp {V : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : TestFunction V φ) :
    MemLp φ 2 (volume.restrict V) :=
  (hφ.contDiff.continuous.memLp_of_hasCompactSupport hφ.hasCompactSupport).mono_measure
    Measure.restrict_le_self

/-- 试验函数属于 `L^q(V)`（`q` 任意正指数，紧支撑 + 连续）。 -/
theorem dqw_test_memLp_top {V : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : TestFunction V φ) (q : ℝ≥0∞) :
    MemLp φ q (volume.restrict V) :=
  (hφ.contDiff.continuous.memLp_of_hasCompactSupport hφ.hasCompactSupport).mono_measure
    Measure.restrict_le_self

/-- 在 `tsupport` 之外，`fderiv` 取值（沿固定方向）为 `0`。 -/
theorem dqw_fderiv_eq_zero_of_notMem_tsupport
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ tsupport φ) (i : Fin n) :
    (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
  have hnhds : φ =ᶠ[𝓝 x] 0 := by
    have hx' : x ∉ closure (Function.support φ) := hx
    have hopen : IsOpen (closure (Function.support φ))ᶜ := isClosed_closure.isOpen_compl
    have hxmem : x ∈ (closure (Function.support φ))ᶜ := hx'
    filter_upwards [hopen.eventually_mem hxmem] with y hy
    have hy' : y ∉ Function.support φ := fun hc => hy (subset_closure hc)
    simpa using hy'
  have h1 : fderiv ℝ φ x = fderiv ℝ (0 : EuclideanSpace ℝ (Fin n) → ℝ) x :=
    hnhds.fderiv_eq
  rw [h1]
  simp

/-- 局部可积函数与光滑紧支撑函数的一阶导数之积可积。 -/
theorem dqw_integrable_mul_fderiv {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LocallyIntegrable u volume) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hc : HasCompactSupport φ) (i : Fin n) :
    Integrable (fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) volume := by
  classical
  have hcont : Continuous fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
    continuous_fderiv_apply hφ (EuclideanSpace.single i 1)
  obtain ⟨M, hM⟩ := HasCompactSupport.exists_bound_of_continuous
    (hasCompactSupport_fderiv_apply hc (EuclideanSpace.single i 1)) hcont
  have hK : IsCompact (tsupport φ) := hc.isCompact
  have h1 : Integrable (fun x => (tsupport φ).indicator u x) volume :=
    (hu.integrableOn_isCompact hK).integrable_indicator hK.measurableSet
  have h2 : Integrable (fun x => (tsupport φ).indicator u x *
      (fderiv ℝ φ x) (EuclideanSpace.single i 1)) volume :=
    h1.mul_bdd hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => hM x))
  have hfun : (fun x => (tsupport φ).indicator u x *
      (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      = fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, dqw_fderiv_eq_zero_of_notMem_tsupport hφ hx i,
        mul_zero, mul_zero]
  rwa [hfun] at h2

end LeanProject.PDE
