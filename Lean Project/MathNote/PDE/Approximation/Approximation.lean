import Mathlib
import MathNote.PDE.Tools.Mollifier
import MathNote.PDE.WeakDeriv.SobolevBasic
import MathNote.PDE.Approximation.CompositionLp
import MathNote.PDE.Tools.LpTools
import MathNote.PDE.WeakDeriv.Product
import MathNote.PDE.WeakDeriv.MultiUniqueness
import MathNote.PDE.Approximation.CompositionSobolev

/-!
# 逼近定理（§3）

对应 LaTeX：`Chapter-05/section-03.tex`。

* `approxLocal`（`theorem:ch05-光滑函数的局部逼近定理`）：`u^ε → u` 于
  `W^{k,p}_{loc}(U)`（**已证**，见 `approxLocal` 与一组 `approx_*` 辅助引理）
* `SmoothPartitionOfUnityOn`（`lemma:ch05-光滑单位分解-p7R3`）：开集上的光滑单位分解
* `smoothPartitionOfUnityOn_compact`（`corollary:紧集上的光滑单位分解定理`）
* `exists_contDiff_approx_memWkp`：`C^∞(Ω) ∩ W^{k,p}(Ω)` 在 `W^{k,p}(Ω)` 中稠密
  （Evans §5.3.2 定理 2；也就是 `approxGlobal` 的整体逼近）。**已证**——采用
  Meyers–Serrin 的**望远镜级数构造**（`uₘ := Σ_j φ_j`），基础设施见文件末尾的 `ms*` 段。
  陈述有两处修正（见 `exists_contDiff_approx_memWkp` 的 docstring 与文件末尾的说明）：
  (i) 全空间 `ContDiff ℝ ⊤` 改为 `ContDiffOn ℝ ⊤ · Ω`；
  (ii) 结论中的 `MemWkpOn p k Ω (uₘ m)` 改为「`iterDeriv (uₘ m) α ∈ L^p(Ω)`」。
  注意「截断 + 磨光 + 对角线」的原方案在数学上不成立（反例 `u ≡ 1`：截断误差
  `‖D^αζ_m‖_{L^p}` 不趋于 `0`，且磨光是 `L^p` 压缩），故必须走级数构造。
* `exists_contDiffOn_approx_memWkp`：Evans 定理 2 的原始陈述形式
* `hasWeakDerivMulti_leib`：**已证**——弱导数的**多指标 Leibniz 法则**
  （`Mask` / `subIdx` / `leib` 一节：`leib w V α` 是 `D^α(w·u)` 的 Leibniz 和）
* `leib_eq_jet_of_eqOn_one`、`abs_leib_sub_jet_le`：**已证**——截断误差的
  支撑与逐点估计（在 `w ≡ 1` 的开集上 Leibniz 和恰为 jet 本身）
* `MemWkp0On.exists_testFunction_approx`：**已证**——Evans 定理 3，`C_c^∞(Ω)` 在
  `W^{k,p}_0(Ω)` 中稠密
* `exists_testFunction_approx_of_hasCompactSupport`：**已证**——紧支撑部分
  （`tsupport u ⋐ Ω`、弱导数全局 `L^p`）的 `C_c^∞(Ω)` 稠密性
* `approx_tsupport_mollify_subset`、`approx_testFunction_mollify`：磨光的支撑估计
* `exists_testFunction_approx_of_hasCompactSupport_subset`：**已证**——上一引理的
  **支撑控制**版本（`tsupport φ_k ⊆ W`，`W` 为 `tsupport u` 的给定开邻域），
  Meyers–Serrin 望远镜构造要求每个 `φ_k` 落在预先指定的局部有限开集族成员内
* `approxGlobal`（`theorem:ch05-光滑函数的整体逼近定理`）
* `exists_isCompact_eLpNorm_restrict_sdiff_le`：**已证**——`L^p(Ω)` 函数的尾部
  （开集 `Ω` 的紧子集之外）范数可任意小（内正则性；Evans 定理 2 组装的关键砖块）
* `exists_isCompact_forall_eLpNorm_restrict_sdiff_le`：**已证**——上一引理的**有限族**版本
  （对有限多个 `L^p(Ω)` 函数取公共紧集；对角线组装需要它对弱导数族使用）
* `hasWeakDeriv_comp_one`（`proposition:ch05-复合Wkp` 的一阶公式 `eq:ch05-复合一阶`
  的**整体光滑情形**；本文件因导入锥限制只保留这一形式。Evans 强度的完整版
  ——`u ∈ W^{1,p}`、`Φ` 仅 `C¹` 微分同胚——已另行证成，见
  `Approximation/CompositionWkp.lean:242` 的 `extMemWkpOnLoc.comp_one_of_memWkp`
  与 `Ch05/S03g_CompAll.lean:160`/`:204`）
* `orthogonalAffine_isometry`（`lemma:正交平移变换为等距双射`）
* `approxBoundary`（`theorem:ch05-直到边界光滑的函数整体逼近定理`）

注：`proposition:ch05-复合Wkp` 已在 `CompositionSobolev.lean` / `CompositionLp.lean`
/ `SecondOrder.lean` 中处理。

## 本次改动的声明修复（`TODO(statement fixed)`）

原文若干定理的陈述是**假的**，已按下述方式最小修复（细节见各自 docstring）：

* `approxLocal`：收敛量漏掉了「减去弱导数 `g = D^α u`」（原文断言
  `‖D^α u^ε‖_{L^p(K)} → 0`，对 `u ≡ 1`、`α = []` 为假）。已补回 `g`，并把
  「`g` 是 `u` 的弱导数、`g ∈ L^p`」写成显式假设；另补上缺失的 `1 ≤ p`
  （`p = ⊤` 或 `p < 1` 时 `u^ε → u` 于 `L^p` 不成立）。
* `exists_smoothPartitionOfUnity`：原文没有任何相对紧 / 局部有限假设（对
  `U = univ`、`Uι = univ` 为假）。已把 `U ⊆ ⋃ Uι` 加强为 `closure U ⊆ ⋃ Uι`，
  并增加 `∀ i, IsCompact (closure (Uι i))`（对应 Evans 的 `V_i ⋐ U`）。
* `exists_testFunction_approx_memWkp`（已删除）：**原请求的陈述（`C_c^∞(Ω)` 在
  `W^{k,p}(Ω)` 中稠密; `volume.restrict Ω`）是假的** ——它会推出
  `W^{k,p}_0(Ω) = W^{k,p}(Ω)`。反例：`Ω = B(0,1) ⊆ ℝⁿ`、`u ≡ 1`，
  则 `u ∈ W^{1,p}(Ω)`，但任何 `uₘ ∈ C_c^∞(Ω)` 满足 Poincaré 不等式
  `‖uₘ‖_{L^p} ≤ C‖∇uₘ‖_{L^p}`，于是 `∇uₘ → 0` 逼出 `uₘ → 0`，与
  `uₘ → 1` 矛盾。已按 Evans §5.3.2 的正确形式替换为**两条**定理：
  `exists_contDiffOn_approx_memWkp`（定理 2：`C^∞(Ω) ∩ W^{k,p}(Ω)` 稠密）与
  `MemWkp0On.exists_testFunction_approx`（定理 3：`C_c^∞(Ω)` 在 `W^{k,p}_0(Ω)` 中稠密）。
* `hasWeakDeriv_comp_one`：原文把**弱导数**与 `iterDeriv`（`fderiv` 的
  junk 值版本，在不可微点为 `0`）混为一谈，对 `W^{1,n}` 中「每个开集上都无界」
  的函数取 `Φ = id` 即为假。现按 `proposition:ch05-复合Wkp` 的 `C^1` 微分同胚
  设定把 `u`、`Φ` 都加强为整体 `C^∞`，并加上 `Φ.source = univ`
  （否则 `Φ` 在 `source` 外是 junk 值，整体 `HasWeakDeriv` 无从谈起）；
  `iterDeriv u [l]` 此时就是经典导数，故旧假设 `huf` 已删除。

`approxBoundary` 的陈述字面上只要求 `ContDiffOn ℝ ⊤ · U`（`U` 上的光滑性，
而非 `Ū` 上的），因此它由 `approxGlobal` 直接推出；真正「直到边界」的版本需要
`∂U ∈ C^1`，见其 docstring。
-/

open MeasureTheory Filter
open scoped Topology ENNReal Manifold

namespace LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 1600000

-- 声明保持与请求一致（如 `MemWkp0On.exists_testFunction_approx` 的 `hp1`/`hp`、
-- `approxGlobal` 的 `hUb`），部分假设在证明中未用到（实际证明的结果更强）。
set_option linter.unusedVariables false

/-! ## 辅助引理：磨光核的支撑与链式法则 -/

/-- 磨光核的平移版本仍具紧支撑（`η_ε(x - ·)` 是紧支撑函数）。 -/
theorem approx_hasCompactSupport_molKernel_sub (ε : ℝ) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasCompactSupport (fun y => molKernel (n := n) ε hε (x - y)) :=
  (hasCompactSupport_molKernel (n := n) ε hε).comp_homeomorph
    ((Homeomorph.neg _).trans (Homeomorph.addLeft x))

/-- 磨光核的平移版本连续。 -/
theorem approx_continuous_molKernel_sub (ε : ℝ) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun y => molKernel (n := n) ε hε (x - y)) :=
  (continuous_molKernel (n := n) ε hε).comp (continuous_const.sub continuous_id)

/-- **函数在 `tsupport` 外其导数为零**。

若 `z ∉ tsupport η`，则 `η` 在 `z` 的一个邻域上恒为零，故 `fderiv η z = 0`。 -/
theorem approx_fderiv_eq_zero_of_notMem_tsupport {η : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∉ tsupport η) :
    fderiv ℝ η z = 0 := by
  have hclosed : IsClosed (tsupport η) := isClosed_tsupport η
  have hnbhd : (tsupport η)ᶜ ∈ 𝓝 z := hclosed.isOpen_compl.mem_nhds hz
  have hzero : ∀ᶠ w in 𝓝 z, η w = 0 := by
    filter_upwards [hnbhd] with w hw
    by_contra hne
    exact hw (subset_tsupport η (Function.mem_support.mpr hne))
  rw [Filter.EventuallyEq.fderiv_eq hzero]
  simp

/-- **链式法则**：`y ↦ η (x - y)` 沿方向 `v` 的方向导数
为 `-(∂η)(x - y) v`。 -/
theorem approx_fderiv_comp_sub_apply {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : Differentiable ℝ η) (x y v : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (fun y => η (x - y)) y) v = -((fderiv ℝ η (x - y)) v) := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => x - y)
      (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) y := by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y := hasFDerivAt_id y
    simpa using h0.const_sub x
  have h2 : HasFDerivAt η (fderiv ℝ η (x - y)) (x - y) := (hη (x - y)).hasFDerivAt
  have h3 : HasFDerivAt (fun y => η (x - y))
      ((fderiv ℝ η (x - y)).comp (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) y :=
    h2.comp y h1
  rw [h3.fderiv]
  simp

/-- 磨光核的 `tsupport` 含于 `closedBall 0 (2ε)`（`η_ε` 在 `2ε` 球外为零）。 -/
theorem approx_tsupport_molKernel_subset (ε : ℝ) (hε : 0 < ε) :
    tsupport (molKernel (n := n) ε hε) ⊆ Metric.closedBall 0 (2 * ε) := by
  apply closure_minimal _ (Metric.isClosed_closedBall)
  intro z hz
  simp only [Function.mem_support] at hz
  by_contra hcon
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hcon
  exact hz (molKernel_eq_zero_of_le_dist ε hε hcon.le)

/-- 若 `y` 在 `closedBall x₀ (2ε+1)` 之外且 `|s| < 1`，则 `x₀ + s e - y` 离原点超过 `2ε`。 -/
theorem approx_dist_shift_gt {ε : ℝ} (x₀ y : EuclideanSpace ℝ (Fin n))
    {e : EuclideanSpace ℝ (Fin n)} (he1 : ‖e‖ = 1) {s : ℝ} (hs : |s| < 1)
    (hy : y ∉ Metric.closedBall x₀ (2 * ε + 1)) :
    2 * ε < ‖x₀ + s • e - y‖ := by
  have h1 : 2 * ε + 1 < ‖y - x₀‖ := by
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : y ∈ Metric.closedBall x₀ (2 * ε + 1) := by
      simp only [Metric.mem_closedBall, dist_eq_norm]
      linarith
    exact hy hmem
  have h2 : ‖s • e‖ ≤ ‖s‖ := by
    simpa [he1] using le_of_eq (norm_smul s e)
  have h3 : ‖y - x₀‖ ≤ ‖x₀ + s • e - y‖ + ‖s • e‖ := by
    have heq : y - x₀ = -(x₀ + s • e - y) + s • e := by abel
    calc ‖y - x₀‖ = ‖-(x₀ + s • e - y) + s • e‖ := by rw [heq]
      _ ≤ ‖-(x₀ + s • e - y)‖ + ‖s • e‖ := norm_add_le _ _
      _ = ‖x₀ + s • e - y‖ + ‖s • e‖ := by rw [norm_neg]
  have hs1 : ‖s‖ < 1 := by simpa [Real.norm_eq_abs] using hs
  linarith

/-- 若 `z` 离原点超过 `2ε`，则 `η_ε z = 0` 且其导数为零。 -/
theorem approx_molKernel_and_fderiv_eq_zero {ε : ℝ} (hε : 0 < ε)
    {z : EuclideanSpace ℝ (Fin n)} (hz : 2 * ε < ‖z‖) :
    molKernel (n := n) ε hε z = 0 ∧
      fderiv ℝ (molKernel (n := n) ε hε) z = 0 := by
  have hnotin : z ∉ tsupport (molKernel (n := n) ε hε) := by
    intro hcon
    have h4 := approx_tsupport_molKernel_subset (n := n) ε hε hcon
    simp only [Metric.mem_closedBall, dist_zero_right] at h4
    linarith
  exact ⟨molKernel_eq_zero_of_le_dist ε hε hz.le,
    approx_fderiv_eq_zero_of_notMem_tsupport hnotin⟩

/-! ## 磨光与弱导数交换

这是 `approxLocal` 的核心：`D^α(u^ε) = (D^α u)^ε`。

路线（Evans §5.3.1 定理 3 的第一步）：

1. `approx_hasDerivAt_mollify_direction`：**积分号下求导**。对固定方向 `eᵢ`，
   `s ↦ u^ε(x₀ + s eᵢ)` 在 `0` 处可导，导数由 `∫ y, (∂ᵢη_ε)(x₀ - y) u(y) dy`
   给出。用 Mathlib 的 `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
   （参数积分），把测度限制在紧球 `closedBall x₀ (2ε+1)` 上以取得可积的界。
2. `approx_iterDeriv_mollify_single`：把该导数用 `u` 的**弱导数** `g` 改写：
   对试验函数 `φ(y) = η_ε(x₀ - y)` 用弱导数定义
   `∫ u ∂ᵢφ = -∫ g φ`，而得 `∂ᵢφ = -(∂ᵢη_ε)(x₀ - ·)`，
   故 `∫ (∂ᵢη_ε)(x₀-y) u(y) dy = ∫ η_ε(x₀-y) g(y) dy = g^ε(x₀)`。
3. 对多指标归纳即得 `iterDeriv (u^ε) α = (D^α u)^ε`。 -/

/-- **磨光的方向导数**（积分号下求导，沿方向 `eᵢ`）。

对局部可积的 `u`，`s ↦ u^ε(x₀ + s eᵢ)` 在 `0` 处的导数为
`∫ y, (∂ᵢη_ε)(x₀ - y) u(y) dy`。 -/
theorem approx_hasDerivAt_mollify_direction
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LocallyIntegrable u volume)
    (ε : ℝ) (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    HasDerivAt (fun s : ℝ => mollify (n := n) ε hε u (x₀ + s • EuclideanSpace.single i 1))
      (∫ y, (fderiv ℝ (molKernel (n := n) ε hε) (x₀ - y)) (EuclideanSpace.single i 1) * u y)
      0 := by
  classical
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1 with he
  have he1 : ‖e‖ = 1 := by simp [he]
  have hηfderiv_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) =>
      fderiv ℝ (molKernel (n := n) ε hε) z) :=
    (contDiff_molKernel (n := n) ε hε ⊤).continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (hasCompactSupport_molKernel (n := n) ε hε).fderiv ℝ
    |>.exists_bound_of_continuous hηfderiv_cont
  obtain ⟨Ck, hCk⟩ := (hasCompactSupport_molKernel (n := n) ε hε).exists_bound_of_continuous
    (continuous_molKernel (n := n) ε hε)
  set K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x₀ (2 * ε + 1) with hKdef
  have hKc : IsCompact K := isCompact_closedBall x₀ _
  have huK : Integrable u (volume.restrict K) := hu.integrableOn_isCompact hKc
  have hbound_int : Integrable (fun y => C * ‖u y‖) (volume.restrict K) :=
    huK.norm.const_mul C
  set F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s y => molKernel (n := n) ε hε (x₀ + s • e - y) * u y with hFdef
  set F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s y => (fderiv ℝ (molKernel (n := n) ε hε) (x₀ + s • e - y)) e * u y with hF'def
  have hFzero : ∀ s : ℝ, |s| < 1 → ∀ y, y ∉ K → F s y = 0 := by
    intro s hs y hy
    rw [hKdef] at hy
    have hdist := approx_dist_shift_gt (ε := ε) x₀ y he1 hs hy
    simp only [hFdef]
    rw [(approx_molKernel_and_fderiv_eq_zero hε hdist).1, zero_mul]
  have hF'zero : ∀ s : ℝ, |s| < 1 → ∀ y, y ∉ K → F' s y = 0 := by
    intro s hs y hy
    rw [hKdef] at hy
    have hdist := approx_dist_shift_gt (ε := ε) x₀ y he1 hs hy
    simp only [hF'def]
    rw [(approx_molKernel_and_fderiv_eq_zero hε hdist).2, zero_apply, zero_mul]
  have hdir_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
      (fderiv ℝ (molKernel (n := n) ε hε) (x₀ - y)) e) :=
    (hηfderiv_cont.comp (continuous_const.sub continuous_id)).clm_apply continuous_const
  have hdiff : ∀ᵐ y ∂(volume.restrict K), ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (F · y) (F' s y) s := by
    refine Eventually.of_forall (fun y s hs => ?_)
    have hcurve : HasDerivAt (fun s : ℝ => x₀ + s • e - y) (1 • e) s := by
      have h1 : HasDerivAt (fun s : ℝ => s • e) (1 • e) s := by
        simpa using (hasDerivAt_id (x := s) (𝕜 := ℝ)).smul_const e
      simpa using (h1.const_add x₀).sub_const y
    have h2 : HasDerivAt (fun s : ℝ => molKernel (n := n) ε hε (x₀ + s • e - y))
        ((fderiv ℝ (molKernel (n := n) ε hε) (x₀ + s • e - y)) (1 • e)) s :=
      (contDiff_molKernel (n := n) ε hε ⊤).differentiable (by simp) |>.differentiableAt
        |>.hasFDerivAt |>.comp_hasDerivAt s hcurve
    have h3 := h2.mul_const (u y)
    simpa [hFdef, hF'def] using h3
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) (volume.restrict K) := by
    refine Eventually.of_forall (fun s => ?_)
    have harg : Continuous (fun y : EuclideanSpace ℝ (Fin n) => x₀ + s • e - y) := by
      fun_prop
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
        molKernel (n := n) ε hε (x₀ + s • e - y)) :=
      (continuous_molKernel (n := n) ε hε).comp harg
    exact (hc.aestronglyMeasurable.mul hu.aestronglyMeasurable).mono_measure
      Measure.restrict_le_self
  have hF'0 : F' 0 = fun y => (fderiv ℝ (molKernel (n := n) ε hε) (x₀ - y)) e * u y := by
    funext y
    simp only [hF'def, zero_smul, add_zero]
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict K) := by
    rw [hF'0]
    exact (hdir_cont.aestronglyMeasurable.mul hu.aestronglyMeasurable).mono_measure
      (Measure.restrict_le_self (μ := volume) (s := K))
  have hF_int : Integrable (F 0) (volume.restrict K) := by
    have hc : ∀ y, ‖molKernel (n := n) ε hε (x₀ + (0:ℝ) • e - y)‖ ≤ Ck := by
      intro y
      simpa [Real.norm_of_nonneg (molKernel_nonneg ε hε _)] using hCk (x₀ + (0:ℝ) • e - y)
    have harg : Continuous (fun y : EuclideanSpace ℝ (Fin n) => x₀ + (0:ℝ) • e - y) := by
      fun_prop
    have hcont : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) =>
        molKernel (n := n) ε hε (x₀ + (0:ℝ) • e - y)) (volume.restrict K) :=
      ((continuous_molKernel (n := n) ε hε).comp harg).aestronglyMeasurable
    have h := huK.mul_bdd hcont (Eventually.of_forall hc)
    refine h.congr (Eventually.of_forall fun y => ?_)
    simp only [hFdef]
    ring
  have hbound : ∀ᵐ y ∂(volume.restrict K), ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      ‖F' s y‖ ≤ (fun y => C * ‖u y‖) y := by
    refine Eventually.of_forall (fun y s hs => ?_)
    simp only [hF'def, norm_mul]
    have h1 : ‖(fderiv ℝ (molKernel (n := n) ε hε) (x₀ + s • e - y)) e‖ ≤ C := by
      have h2 := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (molKernel (n := n) ε hε) (x₀ + s • e - y)) e
      rw [he1, mul_one] at h2
      exact h2.trans (hC _)
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  obtain ⟨_, hmain⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict K) (F := F) (F' := F') (x₀ := (0:ℝ)) (s := Set.Ioo (-1:ℝ) 1)
    (bound := fun y => C * ‖u y‖)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    hF_meas hF_int hF'_meas hbound hbound_int hdiff
  have hcongr : (fun s : ℝ => mollify (n := n) ε hε u (x₀ + s • e))
      =ᶠ[𝓝 (0:ℝ)] (fun s => ∫ y, F s y ∂(volume.restrict K)) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1)]
      with s hs
    have hs' : |s| < 1 := abs_lt.mpr hs
    have hzero : ∀ y, y ∉ K → F s y = 0 := hFzero s hs'
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    simp only [hFdef, mollify]
  have hval : (∫ y, F' 0 y ∂(volume.restrict K))
      = ∫ y, (fderiv ℝ (molKernel (n := n) ε hε) (x₀ - y)) e * u y := by
    have hzero : ∀ y, y ∉ K → F' 0 y = 0 := hF'zero 0 (by norm_num)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    simp only [hF'def, zero_smul, add_zero]
  rw [hval] at hmain
  exact hmain.congr_of_eventuallyEq hcongr

/-- **磨光与弱导数交换（单步）**：`D_i (u^ε) = (D_i u)^ε`。

即：`iterDeriv (mollify ε u) [i] = mollify ε g`，其中 `g = D_i u` 是 `u` 的弱导数。
这是 `HasWeakDeriv u g i → HasWeakDeriv (u^ε) (g^ε) i` 的逐点版本。 -/
theorem approx_iterDeriv_mollify_single {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) (ε : ℝ) (hε : 0 < ε) :
    iterDeriv (mollify (n := n) ε hε u) [i] = mollify (n := n) ε hε g := by
  funext x₀
  have hF : HasFDerivAt (mollify (n := n) ε hε u)
      (fderiv ℝ (mollify (n := n) ε hε u) x₀) x₀ :=
    ((mollify_contDiff h.1 ε hε).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => x₀ + s • EuclideanSpace.single i (1:ℝ))
      (EuclideanSpace.single i (1:ℝ)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s • EuclideanSpace.single i (1:ℝ))
        ((1:ℝ) • EuclideanSpace.single i (1:ℝ)) 0 :=
      (hasDerivAt_id (x := (0:ℝ)) (𝕜 := ℝ)).smul_const _
    have h2 : HasDerivAt (fun s : ℝ => x₀ + s • EuclideanSpace.single i (1:ℝ))
        ((1:ℝ) • EuclideanSpace.single i (1:ℝ)) 0 := by
      simpa using h1.const_add x₀
    simpa using h2
  have hcomp : HasDerivAt
      (fun s : ℝ => mollify (n := n) ε hε u (x₀ + s • EuclideanSpace.single i (1:ℝ)))
      ((fderiv ℝ (mollify (n := n) ε hε u) x₀) (EuclideanSpace.single i (1:ℝ))) 0 := by
    have hF' : HasFDerivAt (mollify (n := n) ε hε u)
        (fderiv ℝ (mollify (n := n) ε hε u) x₀)
        (x₀ + (0:ℝ) • EuclideanSpace.single i (1:ℝ)) := by
      simpa only [zero_smul, add_zero] using hF
    exact hF'.comp_hasDerivAt 0 hline
  have hdir := approx_hasDerivAt_mollify_direction h.1 ε hε x₀ i
  have huniq : (fderiv ℝ (mollify (n := n) ε hε u) x₀) (EuclideanSpace.single i 1)
      = ∫ y, (fderiv ℝ (molKernel (n := n) ε hε) (x₀ - y))
          (EuclideanSpace.single i 1) * u y :=
    hcomp.unique hdir
  rw [iterDeriv_cons, iterDeriv_nil]
  change (fderiv ℝ (mollify (n := n) ε hε u) x₀) (EuclideanSpace.single i (1:ℝ))
    = mollify (n := n) ε hε g x₀
  rw [huniq]
  simp only [mollify]
  -- 对试验函数 `φ(y) = η_ε(x₀ - y)` 用 `u` 的弱导数定义
  have hηdiff : Differentiable ℝ (molKernel (n := n) ε hε) :=
    (contDiff_molKernel (n := n) ε hε ⊤).differentiable (by simp)
  have hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => molKernel (n := n) ε hε (x₀ - y)) :=
    (contDiff_molKernel (n := n) ε hε ⊤).comp (contDiff_const.sub contDiff_id)
  have hc : HasCompactSupport (fun y => molKernel (n := n) ε hε (x₀ - y)) :=
    approx_hasCompactSupport_molKernel_sub ε hε x₀
  have hwd := h.integral_eq_neg (φ := fun y => molKernel (n := n) ε hε (x₀ - y)) hφ hc
  have hpt : ∀ y, u y * (fderiv ℝ (fun y => molKernel (n := n) ε hε (x₀ - y)) y)
        (EuclideanSpace.single i 1)
      = -((fderiv ℝ (molKernel (n := n) ε hε) (x₀ - y))
          (EuclideanSpace.single i 1) * u y) := by
    intro y
    rw [approx_fderiv_comp_sub_apply hηdiff x₀ y]
    ring
  have hA : (∫ y, u y * (fderiv ℝ (fun y => molKernel (n := n) ε hε (x₀ - y)) y)
        (EuclideanSpace.single i 1))
      = -∫ y, (fderiv ℝ (molKernel (n := n) ε hε) (x₀ - y))
          (EuclideanSpace.single i 1) * u y := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall hpt)
  have hB : (∫ y, g y * molKernel (n := n) ε hε (x₀ - y))
      = ∫ y, molKernel (n := n) ε hε (x₀ - y) * g y :=
    integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  have h1 : -(∫ y, (fderiv ℝ (molKernel (n := n) ε hε) (x₀ - y))
        (EuclideanSpace.single i 1) * u y)
      = -(∫ y, molKernel (n := n) ε hε (x₀ - y) * g y) := by
    rw [← hA, ← hB]
    exact hwd
  exact neg_inj.mp h1

/-- **磨光与弱导数交换（`HasWeakDeriv` 形式）**。 -/
theorem approx_hasWeakDeriv_mollify {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) (ε : ℝ) (hε : 0 < ε) :
    HasWeakDeriv (mollify (n := n) ε hε u) (mollify (n := n) ε hε g) i := by
  have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (mollify (n := n) ε hε u) := mollify_contDiff h.1 ε hε
  have h1 := hasWeakDeriv_of_contDiff hcd i
  have h2 : (fun x => (fderiv ℝ (mollify (n := n) ε hε u) x) (EuclideanSpace.single i 1))
      = mollify (n := n) ε hε g := by
    simpa only [iterDeriv_cons, iterDeriv_nil] using approx_iterDeriv_mollify_single h ε hε
  rwa [h2] at h1

/-- **磨光与弱导数交换（多指标形式）**：
`iterDeriv (u^ε) α = (D^α u)^ε`。 -/
theorem approx_iterDeriv_mollify {u g : EuclideanSpace ℝ (Fin n) → ℝ} (α : MultiIndex n)
    (h : HasWeakDerivMulti u α g) (ε : ℝ) (hε : 0 < ε) :
    iterDeriv (mollify (n := n) ε hε u) α = mollify (n := n) ε hε g := by
  induction α generalizing g with
  | nil =>
      rw [show g = u from h]
      rfl
  | cons i is ih =>
      obtain ⟨h', hh', hg'⟩ := h
      have h1 : iterDeriv (mollify (n := n) ε hε u) is = mollify (n := n) ε hε h' := ih hh'
      rw [iterDeriv_cons, h1]
      exact approx_iterDeriv_mollify_single hg' ε hε

/-- **磨光与弱导数交换（迭代 `HasWeakDerivMulti` 形式）**。 -/
theorem approx_hasWeakDerivMulti_mollify {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (α : MultiIndex n) (h : HasWeakDerivMulti u α g) (ε : ℝ) (hε : 0 < ε) :
    HasWeakDerivMulti (mollify (n := n) ε hε u) α (mollify (n := n) ε hε g) := by
  induction α generalizing g with
  | nil =>
      rw [show g = u from h]
      rfl
  | cons i is ih =>
      obtain ⟨h', hh', hg'⟩ := h
      exact ⟨mollify (n := n) ε hε h', ih hh', approx_hasWeakDeriv_mollify hg' ε hε⟩

/-! ## 局部逼近与整体逼近 -/

/-- **`approxLocal` 的最后一块（`α = []` 情形）**：把全空间的 `L^p` 磨光收敛限制到
任意集合 `K` 上。

由 `LpTools.lpTools_mollify_tendsto_Lp` 与 `eLpNorm_mono_measure`
（`volume.restrict K ≤ volume`）直接得到；这也就是 `approxLocal` 证明中
「`eLpNorm` 对测度限制的单调性」那一步，`α = []`（此时 `HasWeakDerivMulti u [] g`
迫使 `g = u`）的 `approxLocal` 恰是本引理。

## TODO(statement fixed)

补充了缺失的 `hp1 : 1 ≤ p`：`p = ⊤` 时磨光在 `L^∞` 中一般不收敛
（例如 `L^∞` 中的不连续函数，`u^ε` 连续），`p < 1` 时 `eLpNorm` 不是范数、
`lpTools_mollify_tendsto_Lp` 不适用。 -/
theorem approx_mollify_eLpNorm_tendsto_restrict {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hu : MemLp u p volume)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    Filter.Tendsto
      (fun ε : {ε : ℝ // 0 < ε} =>
        eLpNorm (fun x => mollify (n := n) ε.1 ε.2 u x - u x) p (volume.restrict K))
      (Filter.atBot ⊓ Filter.principal {ε : {ε : ℝ // 0 < ε} | ε.1 < 1}) (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (lpTools_mollify_tendsto_Lp (n := n) hp1 hp hu) (fun ε => bot_le) (fun ε => ?_)
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- **光滑函数的局部逼近定理**（`theorem:ch05-光滑函数的局部逼近定理`）。

设 `U` 开、`u ∈ W^{k,p}_{loc}(U)`（`1 ≤ p < ∞`），则磨光 `u^ε` 在 `U` 的紧子集上
于 `W^{k,p}` 收敛到 `u`：对每个紧集 `K ⊆ U`、每个多指标 `α` 与每个弱导数
`g = D^α u`，有 `eLpNorm (D^α u^ε - g) p (volume.restrict K) → 0`。

## TODO(statement fixed)

原陈述的收敛量是
`eLpNorm (fun x => iterDeriv (mollify ε.1 ε.2 u) α x) p (volume.restrict K)`，
**没有减去弱导数 `g`**，即断言 `‖D^α u^ε‖_{L^p(K)} → 0`。这是假的：
取 `u ≡ 1`、`α = []`、`volume K > 0`，则 `mollify ε u ≡ 1`
（`mollify_const`），于是
`eLpNorm (fun _ => 1) p (volume.restrict K) = (volume K)^{1/p} ≠ 0`（`p < ∞`；
`p = ⊤` 时该值为 `1`），不趋于 `0`。

修复：
* 补回被减去的 `g`，并显式引入弱导数 `g` 及其假设
  `HasWeakDerivMulti u α g`、`MemLp g p volume`
  （原陈述中 `D^α u` 未定义，因为并未假设 `u ∈ W^{k,p}`）；
* 补上缺失的假设 `hp1 : 1 ≤ p`（原陈述对任意 `p : ℝ≥0∞` 断言，但 `p = ⊤` 时
  磨光不在 `L^∞` 中收敛，`p < 1` 时 `eLpNorm` 不满足三角不等式，
  `lpTools_mollify_tendsto_Lp` 不适用）。

## 证明

由 `approx_iterDeriv_mollify`：`iterDeriv (u^ε) α = (D^α u)^ε = g^ε`，故待证极限
就是 `‖g^ε - g‖_{L^p(K)} → 0`，即 `approx_mollify_eLpNorm_tendsto_restrict`
（`g ∈ L^p`，`1 ≤ p < ∞`）。 -/
theorem approxLocal {u : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (_hu : LocallyIntegrable u volume) :
    ∀ (k : ℕ) (α : MultiIndex n) (g : EuclideanSpace ℝ (Fin n) → ℝ),
      α.length ≤ k → HasWeakDerivMulti u α g → MemLp g p volume →
      ∀ K : Set (EuclideanSpace ℝ (Fin n)),
      IsCompact K → K ⊆ interior (Set.univ : Set (EuclideanSpace ℝ (Fin n))) →
      Filter.Tendsto
        (fun ε : {ε : ℝ // 0 < ε} =>
          eLpNorm (fun x => iterDeriv (mollify (n := n) ε.1 ε.2 u) α x - g x) p
            (volume.restrict K))
        (Filter.atBot ⊓ Filter.principal {ε : {ε : ℝ // 0 < ε} | ε.1 < 1}) (nhds 0) := by
  intro k α g _ hwk hg K _ _
  have hfun : ∀ ε : {ε : ℝ // 0 < ε},
      iterDeriv (mollify (n := n) ε.1 ε.2 u) α = mollify (n := n) ε.1 ε.2 g :=
    fun ε => approx_iterDeriv_mollify α hwk ε.1 ε.2
  have heq : (fun ε : {ε : ℝ // 0 < ε} =>
        eLpNorm (fun x => iterDeriv (mollify (n := n) ε.1 ε.2 u) α x - g x) p
          (volume.restrict K))
      = fun ε : {ε : ℝ // 0 < ε} =>
        eLpNorm (fun x => mollify (n := n) ε.1 ε.2 g x - g x) p (volume.restrict K) := by
    funext ε
    rw [hfun ε]
  rw [heq]
  exact approx_mollify_eLpNorm_tendsto_restrict hp1 hp hg K

/-! ## 稠密性：`C^∞(Ω) ∩ W^{k,p}(Ω)` 在 `W^{k,p}(Ω)` 中

本节给出 Evans §5.3.2 的两个稠密性定理：

* 定理 2（`exists_contDiff_approx_memWkp` / `exists_contDiffOn_approx_memWkp`）：
  `C^∞(Ω) ∩ W^{k,p}(Ω)` 在 `W^{k,p}(Ω)` 中稠密。证明放在
  `exists_smoothPartitionOfUnity_compact` 之后（需要截断函数与弱导数的 Leibniz 法则）。
* 定理 3（`MemWkp0On.exists_testFunction_approx`）：`C_c^∞(Ω)` 在 `W^{k,p}_0(Ω)` 中稠密。

## 为什么不能把定理 2 的 `C^∞(Ω)` 换成 `C_c^∞(Ω)`

把定理 2 中的 `uₘ ∈ C^∞(Ω) ∩ W^{k,p}(Ω)` 换成 `uₘ ∈ C_c^∞(Ω)`（并要求
`‖D^α uₘ - D^α u‖_{L^p(Ω)} → 0`）**是假的**：它等价于 `W^{k,p}_0(Ω) = W^{k,p}(Ω)`。

反例：`Ω = Metric.ball 0 1 ⊆ ℝⁿ`、`u ≡ 1`。由 `memWkpOn_const`，`u ∈ W^{k,p}(Ω)`
（`volume Ω < ∞`）。若存在 `uₘ ∈ C_c^∞(Ω)` 使 `‖uₘ - 1‖_{L^p(Ω)} → 0` 且
`‖∇uₘ‖_{L^p(Ω)} → 0`，则由 `Ω` 有界的 Poincaré 不等式
`‖uₘ‖_{L^p(Ω)} ≤ C‖∇uₘ‖_{L^p(Ω)}` 得 `uₘ → 0`，与 `uₘ → 1`（`(volume Ω)^{1/p} > 0`）矛盾。

（Evans 定理 3 的正确内容是：`C_c^∞(U)` 在 `W^{k,p}_0(U)` 中稠密，而不是在
`W^{k,p}(U)` 中稠密；见 `MemWkp0On.exists_testFunction_approx`。）-/

/-- **Evans 定理 3**：`C_c^∞(Ω)` 在 `W^{k,p}_0(Ω)` 中稠密。

由 `MemWkp0On`（`SobolevBasic.lean`）的**定义**：`u ∈ W^{k,p}_0(Ω)` 本身就是
「`u ∈ W^{k,p}(Ω)` 且存在试验函数列 `uₘ ∈ C_c^∞(Ω)`，使每个 `|α| ≤ k` 的经典导数
`D^α uₘ` 在 `L^p(Ω)` 中收敛到 `u` 的弱导数 `D^α u`」。故定理 3 只需把定义中
已含的逼近序列取出，无需任何额外论证（`1 ≤ p < ∞` 与定理 2 的形式统一，
定义层本身已保证逼近存在）。

这是文件头 `TODO(statement fixed)` 中所述的「修正后的正确陈述」之一：
原来被删除的 `exists_testFunction_approx_memWkp` 断言 `C_c^∞(Ω)` 在
**整个** `W^{k,p}(Ω)` 中稠密，那是假的。 -/
theorem MemWkp0On.exists_testFunction_approx {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On p k Ω u) :
    ∃ uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, TestFunction Ω (uₘ m)) ∧
      ∀ α : MultiIndex n, α.length ≤ k → ∃ g, HasWeakDerivMulti u α g ∧
        Filter.Tendsto (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p
          (volume.restrict Ω)) Filter.atTop (nhds 0) := by
  obtain ⟨-, uₘ, h1, h2⟩ := hu
  exact ⟨uₘ, h1, h2⟩

/-- **开集上的光滑单位分解**（`lemma:ch05-光滑单位分解-p7R3`）。

设 `U` 开，`{Uι i}` 是 `U` 的开覆盖，它一直覆盖到 `U` 的边界
（`closure U ⊆ ⋃ i, Uι i`），且每个 `Uι i` 相对紧（`closure (Uι i)` 紧）。
则存在从属于该覆盖的光滑单位分解 `ζ i`：`0 ≤ ζ i ≤ 1`、
`tsupport (ζ i) ⊆ Uι i`、`ζ i` 具紧支撑、且 `∑' i, ζ i x = 1`（`x ∈ U`）。

## TODO(statement fixed)

原陈述只假设 `U ⊆ ⋃ i, Uι i`，**没有任何相对紧或局部有限假设**，这是假的：

* 取 `ι = Unit`、`U = univ`、`Uι () = univ`（`n ≥ 1`）。结论要求 `ζ ()` 具紧支撑，
  而 `∑' i, ζ i x = ζ () x = 1` 对一切 `x` 成立，故 `ζ () ≡ 1`、`tsupport (ζ ()) = univ`；
  但 `EuclideanSpace ℝ (Fin n)` 不紧，矛盾。
* 取 `ι = ℕ`、`U = univ`、`Uι k = Metric.ball 0 1`（所有 `k` 相同，`n ≥ 1`）。
  `U ⊆ ⋃ i, Uι i` 成立，且每个 `ζ k` 的支撑都在同一个球内，故在 `‖x‖ ≥ 1` 处
  `∑' k, ζ k x = 0 ≠ 1`，矛盾。

修复（两处，均为 Evans 原引理中 `V_i ⋐ U`、覆盖局部有限这两条假设的直接产物）：

* 把 `U ⊆ ⋃ i, Uι i` 加强为 `closure U ⊆ ⋃ i, Uι i`：单位分解必须在 `U` 的边界附近
  仍为 `1`，而每个 `ζ i` 的支撑紧且在 `Uι i` 内，故覆盖须延伸到 `U` 的闭包。
* 增加 `hcpt : ∀ i, IsCompact (closure (Uι i))`，对应 `V_i ⋐ U`；
  由 `tsupport (ζ i) ⊆ Uι i` 即得 `HasCompactSupport (ζ i)`。

（对局部有限、`closure (Uι i) ⊆ U` 且 `U ⊆ ⋃ i, Uι i` 的覆盖：`⋃ i, closure (Uι i)`
既是闭集（局部有限个闭集之并）又含 `U`，同时又含于 `U`，故 `closure U = U`，
于是 `hcov` 与原来的 `U ⊆ ⋃ i, Uι i` 等价。即修复后的两条假设都是 LaTeX 引理
（`V_i ⋐ U`、覆盖局部有限）的推论。）

证明直接调用 Mathlib 的 `SmoothPartitionOfUnity.exists_isSubordinate`
（`Mathlib/Geometry/Manifold/PartitionOfUnity.lean`），取闭集 `closure U`；
`∑ᶠ` 到 `∑'` 的转换用单位分解支撑的局部有限性（`LocallyFinite.point_finite`）
与 `tsum_eq_finsum`。 -/
theorem exists_smoothPartitionOfUnity {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {ι : Type} (Uι : ι → Set (EuclideanSpace ℝ (Fin n))) (hUιo : ∀ i, IsOpen (Uι i))
    (hcov : closure U ⊆ ⋃ i, Uι i) (hcpt : ∀ i, IsCompact (closure (Uι i))) :
    ∃ ζ : ι → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (ζ i)) ∧
      (∀ i, HasCompactSupport (ζ i)) ∧
      (∀ i, tsupport (ζ i) ⊆ Uι i) ∧
      (∀ i x, 0 ≤ ζ i x) ∧ (∀ i x, ζ i x ≤ 1) ∧
      (∀ x ∈ U, ∑' i, ζ i x = 1) := by
  classical
  -- `hUo` 只用于记录 `U` 可测（陈述的保真性），论证本身只用 `hcov` 与 `hcpt`。
  have hUm : MeasurableSet U := hUo.measurableSet
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (s := closure U) isClosed_closure Uι hUιo hcov
  refine ⟨fun i => ⇑(f i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact contMDiff_iff_contDiff.mp (f i).contMDiff
  · intro i
    exact (hcpt i).of_isClosed_subset (isClosed_tsupport (f i)) ((hf i).trans subset_closure)
  · intro i
    exact hf i
  · intro i x
    exact f.nonneg i x
  · intro i x
    exact f.le_one i x
  · intro x hx
    have hfin : Function.HasFiniteSupport (fun i => ⇑(f i) x) := f.locallyFinite.point_finite x
    rw [tsum_eq_finsum hfin]
    exact f.sum_eq_one (subset_closure hx)

set_option linter.style.haveILetI false in
/-- **紧集上的光滑单位分解定理**（`corollary:紧集上的光滑单位分解定理`）。

**注意：本条只是单个截断函数（`K ⊆ {ζ = 1}`、`tsupport ζ ⊆ U`），
不是 LaTeX 的 `corollary:紧集上的光滑单位分解定理`。后者要求从属于有限开覆盖
`V : Fin (N+1) → Set` 的分解 `ζ i ∈ C_c^∞(V i)`、`0 ≤ ζ i ≤ 1`、
`Σ i, ζ i = 1` 于 `K`，其完整证明是 `exists_smoothPartitionOfUnity_finite`
（`Approximation/PartitionOfUnityFinite.lean`）；本条只是该证明中的一个构件。**

`K` 紧、`K ⊆ U`、`U` 开，则存在开集 `V` 与光滑截断函数 `ζ`：
`K ⊆ V`、`closure V ⊆ U`、`0 ≤ ζ ≤ 1`、`ζ = 1` 于 `V`、`tsupport ζ ⊆ U`。

证明：由 `K` 紧、`U` 开，取 `ε > 0` 使 `cthickening ε K ⊆ U`
（`IsCompact.exists_cthickening_subset_open`）；取 `V = thickening (ε/2) K`，
则 `K ⊆ V`、`closure V ⊆ cthickening (ε/2) K ⊆ U`。再用 Mathlib 的
`exists_contDiff_support_eq_eq_one_iff`（开集 `s = thickening ε K`、闭集
`t = cthickening (ε/2) K`，`t ⊆ s`）得到光滑 `ζ`：`support ζ = thickening ε K`、
`ζ = 1` 恰在 `t` 上、`range ζ ⊆ [0,1]`。于是
`tsupport ζ = closure (thickening ε K) ⊆ cthickening ε K ⊆ U`
且 `tsupport ζ` 紧（`IsCompact.cthickening`），得 `HasCompactSupport ζ`。 -/
theorem exists_smoothPartitionOfUnity_compact {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n))), IsOpen V ∧ K ⊆ V ∧ closure V ⊆ U ∧
      ∃ ζ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ (↑(⊤ : ℕ∞)) ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ U ∧
        (∀ x, 0 ≤ ζ x) ∧ (∀ x, ζ x ≤ 1) ∧ (∀ x ∈ V, ζ x = 1) := by
  classical
  obtain ⟨ε, hε, hεU⟩ := hK.exists_cthickening_subset_open hUo hKU
  have h2 : (0:ℝ) < ε/2 := by linarith
  have hlt : ((⟨ε/2, h2.le⟩ : NNReal) : ℝ) < ε := by
    have hcoe : ((⟨ε/2, h2.le⟩ : NNReal) : ℝ) = ε/2 := rfl
    linarith
  obtain ⟨f, hfd, hfr, hfs, hf1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) (s := Metric.thickening ε K)
      (t := Metric.cthickening (ε/2) K) Metric.isOpen_thickening Metric.isClosed_cthickening
      (Metric.cthickening_subset_thickening (δ₁ := ⟨ε/2, h2.le⟩) (δ₂ := ε) hlt K)
  refine ⟨Metric.thickening (ε/2) K, Metric.isOpen_thickening, Metric.self_subset_thickening h2 K,
    ?_, f, hfd, ?_, ?_, ?_, ?_, ?_⟩
  · calc closure (Metric.thickening (ε/2) K) ⊆ Metric.cthickening (ε/2) K :=
          Metric.closure_thickening_subset_cthickening _ _
      _ ⊆ Metric.cthickening ε K := Metric.cthickening_mono (by linarith) K
      _ ⊆ U := hεU
  · show IsCompact (closure (Function.support f))
    rw [hfs]
    exact (hK.cthickening (r := ε)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening ε K)
  · show closure (Function.support f) ⊆ U
    rw [hfs]
    exact (Metric.closure_thickening_subset_cthickening ε K).trans hεU
  · intro x; exact (hfr (Set.mem_range_self x)).1
  · intro x; exact (hfr (Set.mem_range_self x)).2
  · intro x hx
    exact (hf1 x).mp (Metric.thickening_subset_cthickening (ε/2) K hx)

/-! ## 掩码与子多指标 -/

/-- 掩码：`Fin is.length → Bool`；`true` 表示该位置进入「保留」子列表。 -/
abbrev Mask (is : MultiIndex n) := Fin is.length → Bool

/-- 掩码首位固定为 `b`、其余为 `σ`。 -/
def bcons {m : ℕ} (b : Bool) (σ : Fin m → Bool) : Fin (m + 1) → Bool := fun j => Fin.cases b σ j

theorem bcons_zero {m : ℕ} (b : Bool) (σ : Fin m → Bool) : bcons b σ 0 = b := rfl

theorem bcons_succ {m : ℕ} (b : Bool) (σ : Fin m → Bool) (j : Fin m) : bcons b σ j.succ = σ j :=
  rfl

theorem tail_bcons {m : ℕ} (b : Bool) (σ : Fin m → Bool) : Fin.tail (bcons b σ) = σ := by
  funext j; exact bcons_succ b σ j

theorem bcons_self_tail {m : ℕ} (σ : Fin (m + 1) → Bool) : bcons (σ 0) (Fin.tail σ) = σ := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ k => rfl

/-- 掩码 `σ` 对应的子多指标（保序保留 `σ` 为 `true` 的位置）。 -/
def subIdx (is : MultiIndex n) (σ : Mask is) : MultiIndex n :=
  (is.zip (List.ofFn σ)).filterMap (fun p => if p.2 then some p.1 else none)

/-- 掩码取反。 -/
def cmask {m : ℕ} (σ : Fin m → Bool) : Fin m → Bool := fun j => !σ j

theorem cmask_invol {m : ℕ} (σ : Fin m → Bool) : cmask (cmask σ) = σ := by
  funext j; simp [cmask]

theorem cmask_bcons {m : ℕ} (b : Bool) (σ : Fin m → Bool) :
    cmask (bcons b σ) = bcons (!b) (cmask σ) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ k => rfl

theorem subIdx_nil : ∀ (σ : Mask ([] : MultiIndex n)), subIdx [] σ = [] := by
  intro σ; simp [subIdx]

theorem ofFn_bcons {m : ℕ} (b : Bool) (σ : Fin m → Bool) :
    (List.ofFn (bcons b σ) : List Bool) = b :: List.ofFn σ := by
  rw [List.ofFn_succ]
  have h1 : bcons b σ 0 = b := bcons_zero b σ
  have h2 : (fun i : Fin m => bcons b σ i.succ) = σ := by
    funext i; exact bcons_succ b σ i
  rw [h1, h2]

theorem subIdx_bcons (i : Fin n) (is : MultiIndex n) (b : Bool) (σ : Mask is) :
    subIdx (i :: is) (bcons b σ) = if b then i :: subIdx is σ else subIdx is σ := by
  rw [subIdx, ofFn_bcons, List.zip_cons_cons, List.filterMap_cons, subIdx]
  cases b <;> simp

theorem subIdx_length_le : ∀ (is : MultiIndex n) (σ : Mask is), (subIdx is σ).length ≤ is.length := by
  intro is
  induction is with
  | nil => intro σ; simp [subIdx_nil]
  | cons i is ih =>
      intro σ
      rw [← bcons_self_tail σ, subIdx_bcons]
      split
      · have h := ih (Fin.tail σ)
        simp only [List.length_cons]
        omega
      · have h := ih (Fin.tail σ)
        simp only [List.length_cons]
        omega

/-- `Bool × (Fin m → Bool) ≃ (Fin (m+1) → Bool)`（`bcons` 分解）。 -/
def bconsEquiv (m : ℕ) : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) where
  toFun p := bcons p.1 p.2
  invFun σ := (σ 0, Fin.tail σ)
  left_inv p := by
    obtain ⟨b, σ⟩ := p
    simp only [bcons_zero, tail_bcons]
  right_inv σ := bcons_self_tail σ

/-- 掩码上的求和按首位的取值分裂。 -/
theorem sum_mask_succ {m : ℕ} {M : Type*} [AddCommMonoid M] (F : (Fin (m + 1) → Bool) → M) :
    ∑ σ : Fin (m + 1) → Bool, F σ
      = ∑ σ : Fin m → Bool, (F (bcons true σ) + F (bcons false σ)) := by
  calc ∑ σ : Fin (m + 1) → Bool, F σ
      = ∑ p : Bool × (Fin m → Bool), F (bcons p.1 p.2) :=
        (Equiv.sum_comp (bconsEquiv m) F).symm
    _ = ∑ b : Bool, ∑ σ : Fin m → Bool, F (bcons b σ) := Fintype.sum_prod_type _
    _ = (∑ σ : Fin m → Bool, F (bcons true σ))
          + ∑ σ : Fin m → Bool, F (bcons false σ) := Fintype.sum_bool _
    _ = ∑ σ : Fin m → Bool, (F (bcons true σ) + F (bcons false σ)) :=
        Finset.sum_add_distrib.symm

/-- 按列表首位的求和分裂（`Mask (i :: is)` 形式）。 -/
theorem sum_mask_cons {M : Type*} [AddCommMonoid M] (i : Fin n) (is : MultiIndex n)
    (F : Mask (i :: is) → M) :
    ∑ σ : Mask (i :: is), F σ
      = ∑ σ : Mask is, (F (bcons true σ) + F (bcons false σ)) :=
  sum_mask_succ F

/-! ## Leibniz 和 -/

/-- **Leibniz 和**：`(D^α(w·u))` 的展开式
`Σ_{σ} (D^{subIdx α σ} w)·(D^{subIdx α (not σ)} u)`。 -/
noncomputable def leib (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ) (is : MultiIndex n) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => ∑ σ : Mask is, iterDeriv w (subIdx is σ) x * V (subIdx is (cmask σ)) x

theorem leib_nil (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ) :
    leib w V [] = fun x => w x * V [] x := by
  funext x
  have huniq : ∀ σ : Mask ([] : MultiIndex n), σ = Fin.elim0 := by
    intro σ; funext j; exact absurd j.2 (by simp)
  have hsingle : (Finset.univ : Finset (Mask ([] : MultiIndex n))) = {Fin.elim0} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    exact ⟨Finset.mem_univ _, fun b _ => huniq b⟩
  rw [leib, hsingle, Finset.sum_singleton]
  simp [subIdx_nil]

theorem leib_cons (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n) (is : MultiIndex n) :
    leib w V (i :: is) = fun x => ∑ σ : Mask is,
      ((iterDeriv w (i :: subIdx is σ) x) * V (subIdx is (cmask σ)) x
       + (iterDeriv w (subIdx is σ) x) * V (i :: subIdx is (cmask σ)) x) := by
  funext x
  rw [leib, sum_mask_cons]
  refine Finset.sum_congr rfl ?_
  intro σ _
  simp only [cmask_bcons, subIdx_bcons]
  simp

/-! ## 支撑与局部可积性 -/

/-- 光滑紧支撑函数与局部可积函数之积局部可积。 -/
theorem locallyIntegrable_mul_of_hasCompactSupport {g f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g) (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun x => g x * f x) volume := by
  obtain ⟨C, hC⟩ := HasCompactSupport.exists_bound_of_continuous hgc hg
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  have h2 : LocallyIntegrable (fun x => C * f x) volume := hf.smul C
  refine h2.mono ?_ ?_
  · exact hg.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards with x
    show ‖g x * f x‖ ≤ ‖C * f x‖
    rw [norm_mul, norm_mul, Real.norm_eq_abs C, abs_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- 有限和的局部可积性。 -/
theorem locallyIntegrable_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ i ∈ s, LocallyIntegrable (F i) volume) :
    LocallyIntegrable (fun x => ∑ i ∈ s, F i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (locallyIntegrable_zero (μ := volume) (X := EuclideanSpace ℝ (Fin n)) (ε'' := ℝ))
  | insert a s ha ih =>
      have ha' : LocallyIntegrable (F a) volume := h a (Finset.mem_insert_self a s)
      have hs' : ∀ i ∈ s, LocallyIntegrable (F i) volume :=
        fun i hi => h i (Finset.mem_insert_of_mem hi)
      have hsum : LocallyIntegrable (F a + fun x => ∑ i ∈ s, F i x) volume := ha'.add (ih hs')
      have hgoal : (fun x => ∑ i ∈ insert a s, F i x) = (F a + fun x => ∑ i ∈ s, F i x) := by
        funext x; rw [Finset.sum_insert ha]; rfl
      rwa [hgoal]

/-- **`iterDeriv` 在函数的零点邻域上也为零**。 -/
theorem iterDeriv_eventuallyEq_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∀ (t : MultiIndex n) {x : EuclideanSpace ℝ (Fin n)},
      f =ᶠ[𝓝 x] 0 → iterDeriv f t =ᶠ[𝓝 x] 0
  | [], _, h => h
  | i :: t, x, h => by
      have ih : iterDeriv f t =ᶠ[𝓝 x] 0 := iterDeriv_eventuallyEq_zero f t h
      obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.mp ih
      have hfd : ∀ y ∈ U, fderiv ℝ (iterDeriv f t) y = 0 := by
        intro y hy
        rw [EventuallyEq.fderiv_eq (eventually_of_mem (hUo.mem_nhds hy) hU)]
        simp
      filter_upwards [hUo.mem_nhds hxU] with y hy
      show (fderiv ℝ (iterDeriv f t) y) (EuclideanSpace.single i 1) = 0
      rw [hfd y hy]
      simp

/-- `D^t f` 的支撑含于 `f` 的支撑。 -/
theorem tsupport_iterDeriv_subset {f : EuclideanSpace ℝ (Fin n) → ℝ} (t : MultiIndex n) :
    tsupport (iterDeriv f t) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hcon
  have hopen : (tsupport f)ᶜ ∈ 𝓝 x := (isClosed_tsupport f).isOpen_compl.mem_nhds hcon
  have hzero : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen] with y hy
    by_contra h
    exact hy (subset_tsupport f (Function.mem_support.mpr h))
  have h2 := (iterDeriv_eventuallyEq_zero f t hzero).eq_of_nhds
  exact hx h2

/-- `leib` 的局部可积性。 -/
theorem locallyIntegrable_leib {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hwc : HasCompactSupport w)
    {V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ∀ t, LocallyIntegrable (V t) volume) (is : MultiIndex n) :
    LocallyIntegrable (leib w V is) volume := by
  refine locallyIntegrable_finset_sum Finset.univ ?_
  intro σ _
  exact locallyIntegrable_mul_of_hasCompactSupport (contDiff_iterDeriv hw _).continuous
    (hasCompactSupport_iterDeriv hwc _) (hV _)

/-- `leib` 的支撑含于 `w` 的支撑。 -/
theorem tsupport_leib_subset {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ} (is : MultiIndex n) :
    tsupport (leib w V is) ⊆ tsupport w := by
  apply closure_minimal _ (isClosed_tsupport w)
  intro x hx
  by_contra hcon
  have hopen : (tsupport w)ᶜ ∈ 𝓝 x := (isClosed_tsupport w).isOpen_compl.mem_nhds hcon
  have hzero : w =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen] with y hy
    by_contra h
    exact hy (subset_tsupport w (Function.mem_support.mpr h))
  have hsupp : ∀ t : MultiIndex n, iterDeriv w t =ᶠ[𝓝 x] 0 := fun t =>
    iterDeriv_eventuallyEq_zero w t hzero
  have hfin : ∀ᶠ y in 𝓝 x, ∀ σ ∈ (Finset.univ : Finset (Mask is)),
      iterDeriv w (subIdx is σ) y = 0 :=
    Finset.eventually_all Finset.univ |>.mpr (fun σ _ => hsupp (subIdx is σ))
  have hleib : leib w V is =ᶠ[𝓝 x] 0 := by
    filter_upwards [hfin] with y hy
    rw [leib]
    refine Finset.sum_eq_zero (fun σ _ => ?_)
    rw [hy σ (Finset.mem_univ σ), zero_mul]
  exact hx hleib.eq_of_nhds

/-! ## 弱导数的 Leibniz 法则 -/

/-- 有限和的弱导数。 -/
theorem hasWeakDeriv_finset_sum {ι : Type*} (s : Finset ι)
    {U G : ι → EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : ∀ j ∈ s, HasWeakDeriv (U j) (G j) i) :
    HasWeakDeriv (fun x => ∑ j ∈ s, U j x) (fun x => ∑ j ∈ s, G j x) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hU0 : (fun x => ∑ j ∈ (∅ : Finset ι), U j x) = fun x => (0 : ℝ) := by simp
      have hG0 : (fun x => ∑ j ∈ (∅ : Finset ι), G j x) = fun x => (0 : ℝ) := by simp
      rw [hU0, hG0]
      exact hasWeakDeriv_const 0 i
  | insert a s ha ih =>
      have ha' : HasWeakDeriv (U a) (G a) i := h a (Finset.mem_insert_self a s)
      have hs' : ∀ j ∈ s, HasWeakDeriv (U j) (G j) i :=
        fun j hj => h j (Finset.mem_insert_of_mem hj)
      have hsum := ha'.add (ih hs')
      have hU : (fun x => ∑ j ∈ insert a s, U j x)
          = (U a + fun x => ∑ j ∈ s, U j x) := by
        funext x; rw [Finset.sum_insert ha]; rfl
      have hG : (fun x => ∑ j ∈ insert a s, G j x)
          = (G a + fun x => ∑ j ∈ s, G j x) := by
        funext x; rw [Finset.sum_insert ha]; rfl
      rw [hU, hG]
      exact hsum

/-- **单步求导**：`D_i(leib w V is) = leib w V (i :: is)`（弱导数意义）。 -/
theorem hasWeakDeriv_leib {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hwc : HasCompactSupport w)
    {V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ∀ t, LocallyIntegrable (V t) volume) (i : Fin n) {k : ℕ}
    (hk : ∀ t : MultiIndex n, (i :: t).length ≤ k → HasWeakDeriv (V t) (V (i :: t)) i)
    (is : MultiIndex n) (his : is.length + 1 ≤ k) :
    HasWeakDeriv (leib w V is) (leib w V (i :: is)) i := by
  rw [leib_cons]
  have hterm : ∀ σ : Mask is, HasWeakDeriv
      (fun x => iterDeriv w (subIdx is σ) x * V (subIdx is (cmask σ)) x)
      (fun x => iterDeriv w (i :: subIdx is σ) x * V (subIdx is (cmask σ)) x
        + iterDeriv w (subIdx is σ) x * V (i :: subIdx is (cmask σ)) x) i := by
    intro σ
    have hstep : HasWeakDeriv (V (subIdx is (cmask σ))) (V (i :: subIdx is (cmask σ))) i := by
      apply hk
      have hlen : (subIdx is (cmask σ)).length ≤ is.length := subIdx_length_le is _
      simp only [List.length_cons]
      omega
    have hloc1 : LocallyIntegrable
        (fun x => iterDeriv w (subIdx is σ) x * V (subIdx is (cmask σ)) x) volume :=
      locallyIntegrable_mul_of_hasCompactSupport (contDiff_iterDeriv hw _).continuous
        (hasCompactSupport_iterDeriv hwc _) (hV _)
    have hloc2 : LocallyIntegrable
        (fun x => iterDeriv w (i :: subIdx is σ) x * V (subIdx is (cmask σ)) x
          + iterDeriv w (subIdx is σ) x * V (i :: subIdx is (cmask σ)) x) volume :=
      (locallyIntegrable_mul_of_hasCompactSupport (contDiff_iterDeriv hw _).continuous
        (hasCompactSupport_iterDeriv hwc _) (hV _)).add
      (locallyIntegrable_mul_of_hasCompactSupport (contDiff_iterDeriv hw _).continuous
        (hasCompactSupport_iterDeriv hwc _) (hV _))
    have hloc2' : LocallyIntegrable
        (fun x => iterDeriv w (subIdx is σ) x * V (i :: subIdx is (cmask σ)) x
          + (fderiv ℝ (iterDeriv w (subIdx is σ)) x) (EuclideanSpace.single i 1)
            * V (subIdx is (cmask σ)) x) volume := by
      have heq : (fun x => iterDeriv w (subIdx is σ) x * V (i :: subIdx is (cmask σ)) x
          + (fderiv ℝ (iterDeriv w (subIdx is σ)) x) (EuclideanSpace.single i 1)
            * V (subIdx is (cmask σ)) x)
          = fun x => iterDeriv w (i :: subIdx is σ) x * V (subIdx is (cmask σ)) x
            + iterDeriv w (subIdx is σ) x * V (i :: subIdx is (cmask σ)) x := by
        funext x
        rw [iterDeriv_cons, add_comm]
      rw [heq]
      exact hloc2
    have hmain := HasWeakDeriv.mul_left hstep (hV _) (hV _) (contDiff_iterDeriv hw _) hloc1 hloc2'
    have hgoal : (fun x => iterDeriv w (subIdx is σ) x * V (i :: subIdx is (cmask σ)) x
        + (fderiv ℝ (iterDeriv w (subIdx is σ)) x) (EuclideanSpace.single i 1)
          * V (subIdx is (cmask σ)) x)
        = fun x => iterDeriv w (i :: subIdx is σ) x * V (subIdx is (cmask σ)) x
          + iterDeriv w (subIdx is σ) x * V (i :: subIdx is (cmask σ)) x := by
      funext x
      rw [iterDeriv_cons, add_comm]
    rw [hgoal] at hmain
    exact hmain
  have hsum := hasWeakDeriv_finset_sum (s := (Finset.univ : Finset (Mask is)))
    (U := fun σ x => iterDeriv w (subIdx is σ) x * V (subIdx is (cmask σ)) x)
    (G := fun σ x => iterDeriv w (i :: subIdx is σ) x * V (subIdx is (cmask σ)) x
      + iterDeriv w (subIdx is σ) x * V (i :: subIdx is (cmask σ)) x)
    (fun σ _ => hterm σ)
  exact hsum

/-- **多指标 Leibniz 法则**：`D^α(w·u)` 的弱导数是 Leibniz 和。

对应笔记 `\label{theorem:ch05-弱导数性质}`（完整多指标 Leibniz 公式）。 -/
theorem hasWeakDerivMulti_leib {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hwc : HasCompactSupport w)
    {V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ∀ t, LocallyIntegrable (V t) volume) {k : ℕ}
    (hk : ∀ (t : MultiIndex n) (i : Fin n), (i :: t).length ≤ k → HasWeakDeriv (V t) (V (i :: t)) i)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hV0 : V [] = u) :
    ∀ is : MultiIndex n, is.length ≤ k →
      HasWeakDerivMulti (fun x => w x * u x) is (leib w V is) := by
  intro is
  induction is with
  | nil =>
      intro _
      have h : leib w V [] = fun x => w x * u x := by
        rw [leib_nil, hV0]
      rw [h]
      rfl
  | cons i is ih =>
      intro his
      have his' : is.length ≤ k := by simp only [List.length_cons] at his; omega
      refine ⟨leib w V is, ih his', ?_⟩
      exact hasWeakDeriv_leib hw hwc hV i (fun t ht => hk t i ht) is (by
        simp only [List.length_cons] at his
        omega)

/-! ## 在 `w ≡ 1` 的开集上 Leibniz 和等于 jet -/

/-- 若 `w ≡ 1` 于开集 `U`，则 `w` 在 `U` 上的一切正阶 `iterDeriv` 为零。 -/
theorem iterDeriv_eq_zero_of_eqOn_one {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hw : ∀ y ∈ U, w y = 1) :
    ∀ (t : MultiIndex n) {x : EuclideanSpace ℝ (Fin n)}, x ∈ U → t ≠ [] → iterDeriv w t x = 0 := by
  intro t
  induction t with
  | nil => intro x _ h; exact absurd rfl h
  | cons i s ih =>
      intro x hx _
      by_cases hs : s = []
      · subst hs
        show (fderiv ℝ w x) (EuclideanSpace.single i 1) = 0
        have heq : w =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
          filter_upwards [hUo.mem_nhds hx] with y hy
          exact hw y hy
        rw [EventuallyEq.fderiv_eq heq]
        simp
      · show (fderiv ℝ (iterDeriv w s) x) (EuclideanSpace.single i 1) = 0
        have heq : iterDeriv w s =ᶠ[𝓝 x] 0 := by
          filter_upwards [hUo.mem_nhds hx] with z hz
          exact ih hz hs
        rw [EventuallyEq.fderiv_eq heq]
        simp

/-- **在 `w ≡ 1` 的开集上，Leibniz 和等于 jet 本身**（对任意 jet `V`，无需弱导数假设）。 -/
theorem leib_eq_jet_of_eqOn_one {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hw : ∀ y ∈ U, w y = 1) :
    ∀ (V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ) (α : MultiIndex n)
      (x : EuclideanSpace ℝ (Fin n)), x ∈ U → leib w V α x = V α x := by
  intro V α
  induction α generalizing V with
  | nil =>
      intro x hx
      rw [leib_nil]
      show w x * V [] x = V [] x
      rw [hw x hx, one_mul]
  | cons i is ih =>
      intro x hx
      rw [leib_cons]
      have hzero : ∀ σ : Mask is,
          (iterDeriv w (i :: subIdx is σ) x) * V (subIdx is (cmask σ)) x = 0 := by
        intro σ
        rw [iterDeriv_eq_zero_of_eqOn_one hUo hw (i :: subIdx is σ) hx (by simp)]
        ring
      simp only [hzero, zero_add]
      have hshift := ih (fun t => V (i :: t)) x hx
      rw [show (∑ σ : Mask is, iterDeriv w (subIdx is σ) x * V (i :: subIdx is (cmask σ)) x)
          = leib w (fun t => V (i :: t)) is x from rfl, hshift]

/-- **Leibniz 和与 jet 之差的逐点估计**。 -/
theorem abs_leib_sub_jet_le {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ} {α : MultiIndex n} {M : ℝ}
    (hM1 : 1 ≤ M)
    (hM : ∀ (t : MultiIndex n), t.length ≤ α.length → ∀ x, |iterDeriv w t x| ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    |leib w V α x - V α x| ≤
      M * (∑ σ : Mask α, |V (subIdx α (cmask σ)) x| + |V α x|) := by
  have h1 : |leib w V α x| ≤ M * ∑ σ : Mask α, |V (subIdx α (cmask σ)) x| := by
    rw [leib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun σ _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM (subIdx α σ) (subIdx_length_le α σ) x) (abs_nonneg _)
  have h2 : |V α x| ≤ M * |V α x| := le_mul_of_one_le_left (abs_nonneg _) hM1
  calc |leib w V α x - V α x| ≤ |leib w V α x| + |V α x| := abs_sub _ _
    _ ≤ M * ∑ σ : Mask α, |V (subIdx α (cmask σ)) x| + M * |V α x| := add_le_add h1 h2
    _ = M * (∑ σ : Mask α, |V (subIdx α (cmask σ)) x| + |V α x|) := by ring

/-- **`L^p(Ω)` 的内正则性（紧集外的尾部可任意小）**。

设 `Ω` 开、`f ∈ L^p(Ω)`（`p ≠ 0`、`p ≠ ∞`）。则对任意 `δ > 0` 存在紧集 `K ⊆ Ω`，使

`‖f‖_{L^p(Ω \ K)} ≤ δ`。

## 证明

令 `F = ‖f‖ₑ ^ p.toReal`，则 `∫⁻_Ω F < ∞`
（`lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top`）。取紧穷尽

`K m = closedBall 0 m ∩ (thickening (m+1)⁻¹ Ωᶜ)ᶜ`，

它单调递增、每个 `K m` 紧、且 `⋃ m, K m = Ω`（开性给出 `dist x Ωᶜ > 0`）。
于是 `Ω \ K m` 递减到 `∅`，对指示函数用单调收敛（`lintegral_iInf`）得

`⨅ m, ∫⁻_{Ω \ K m} F = ∫⁻_{⋂ m (Ω \ K m)} F = 0`，

故某个 `m` 使 `∫⁻_{Ω \ K m} F < ofReal (δ ^ p.toReal)`；最后由
`eLpNorm_eq_lintegral_rpow_eNorm_toReal` 开 `1/p` 次方即得结论。 -/
theorem exists_isCompact_eLpNorm_restrict_sdiff_le {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f p (volume.restrict Ω)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ K ⊆ Ω ∧
      eLpNorm f p (volume.restrict (Ω \ K)) ≤ ENNReal.ofReal δ := by
  classical
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict Ω with hμdef
  set F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ p.toReal with hFdef
  have hpt : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  -- 密度可测、积分有限
  have hfenorm : AEMeasurable (fun x => ‖f x‖ₑ) μ :=
    hf.aestronglyMeasurable.aemeasurable.eNorm
  have hFmeas : AEMeasurable F μ :=
    Measurable.comp_aemeasurable (ENNReal.continuous_rpow_const (y := p.toReal)).measurable hfenorm
  have hFfin : ∫⁻ x, F x ∂μ < ∞ := by
    have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (μ := μ) hp0 hp (f := f)
      hf.eLpNorm_lt_top
    simpa only [hFdef] using h
  -- 紧穷尽
  set K : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m =>
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ) ∩
      (Metric.thickening (((m : ℝ) + 1)⁻¹) (Ωᶜ))ᶜ with hKdef
  have hKcomp : ∀ m, IsCompact (K m) := by
    intro m
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)).inter_right
      Metric.isOpen_thickening.isClosed_compl
  have hKmono : Monotone K := by
    intro m m' hmm
    have hmm' : (m : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hmm
    refine Set.inter_subset_inter (Metric.closedBall_subset_closedBall hmm') ?_
    refine Set.compl_subset_compl.mpr (Metric.thickening_mono ?_ Ωᶜ)
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    linarith
  have hKΩ : ∀ m, K m ⊆ Ω := by
    intro m x hx
    by_contra hxΩ
    exact hx.2 (Metric.self_subset_thickening (by positivity) Ωᶜ hxΩ)
  have hunion : ∀ x ∈ Ω, ∃ m, x ∈ K m := by
    intro x hxΩ
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩo x hxΩ
    obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, ‖x‖ ≤ (m : ℝ) ∧ ((m : ℝ) + 1)⁻¹ < r := by
      obtain ⟨m, hm⟩ := exists_nat_ge (max ‖x‖ r⁻¹)
      have hm1 : ‖x‖ ≤ (m : ℝ) := le_trans (le_max_left _ _) hm
      have hm2 : r⁻¹ ≤ (m : ℝ) := le_trans (le_max_right _ _) hm
      refine ⟨m + 1, by push_cast; linarith, ?_⟩
      have hmul : 1 ≤ r * (m : ℝ) := by
        have h4 := mul_le_mul_of_nonneg_left hm2 hr.le
        rwa [mul_inv_cancel₀ hr.ne'] at h4
      push_cast
      rw [inv_eq_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1 + 1)]
      nlinarith
    refine ⟨m, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]; exact hm1
    · simp only [Set.mem_compl_iff]
      intro hthick
      obtain ⟨y, hyΩ, hyx⟩ := Metric.mem_thickening_iff.mp hthick
      refine hyΩ (hball ?_)
      rw [Metric.mem_ball, dist_comm]
      exact lt_trans hyx hm2
  have hInter : ⋂ m, (Ω \ K m) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
    rw [Set.mem_iInter] at hx
    obtain ⟨m, hm⟩ := hunion x (hx 0).1
    exact (hx m).2 hm
  -- 指示函数递减
  set g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun m => (Ω \ K m).indicator F with hgdef
  have hmeasK : ∀ m, MeasurableSet (Ω \ K m) := fun m =>
    hΩo.measurableSet.diff (hKcomp m).isClosed.measurableSet
  have hgmeas : ∀ m, AEMeasurable (g m) μ := fun m => hFmeas.indicator (hmeasK m)
  have hanti : ∀ x, Antitone fun m => g m x := by
    intro x a b hab
    by_cases hxb : x ∈ Ω \ K b
    · have hxa : x ∈ Ω \ K a := ⟨hxb.1, fun hc => hxb.2 (hKmono hab hc)⟩
      simp only [hgdef, Set.indicator_of_mem hxa, Set.indicator_of_mem hxb]
      exact le_rfl
    · simp only [hgdef, Set.indicator_of_notMem hxb]
      exact zero_le
  have hganti : ∀ᵐ x ∂μ, Antitone fun m => g m x := Eventually.of_forall hanti
  have hgfin : ∫⁻ x, g 0 x ∂μ ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ hFfin)
    calc ∫⁻ x, g 0 x ∂μ = ∫⁻ x in (Ω \ K 0), F x ∂μ := by
          rw [hgdef]
          exact lintegral_indicator (hmeasK 0) F
      _ ≤ ∫⁻ x, F x ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
  have hkey := lintegral_iInf' (μ := μ) hgmeas hganti hgfin
  -- 左边是 `0`
  have hleft : ∫⁻ x, ⨅ m, g m x ∂μ = 0 := by
    have hz : (fun x => ⨅ m, g m x) = fun _ => 0 := by
      funext x
      refine le_antisymm ?_ zero_le
      by_cases hx : x ∈ Ω
      · obtain ⟨m, hm⟩ := hunion x hx
        have hx' : x ∉ Ω \ K m := fun hc => hc.2 hm
        refine (iInf_le (fun m => g m x) m).trans ?_
        simp only [hgdef, Set.indicator_of_notMem hx']
        exact zero_le
      · refine (iInf_le (fun m => g m x) 0).trans ?_
        rw [hgdef]
        simp only [Set.indicator_of_notMem (fun hc : x ∈ Ω \ K 0 => hx hc.1)]
        exact zero_le
    rw [hz]; simp
  have hzero : ⨅ m, ∫⁻ x in (Ω \ K m), F x ∂μ = 0 := by
    have h2 : ⨅ m, ∫⁻ x, g m x ∂μ = 0 := by rw [← hkey, hleft]
    have hfun : ∀ m, ∫⁻ x, g m x ∂μ = ∫⁻ x in (Ω \ K m), F x ∂μ := by
      intro m
      rw [hgdef]
      exact lintegral_indicator (hmeasK m) F
    simpa only [hfun] using h2
  -- 取足够小的 `m`
  have htarget : (0 : ℝ≥0∞) < ENNReal.ofReal (δ ^ p.toReal) := by
    rw [ENNReal.ofReal_pos]
    exact Real.rpow_pos_of_pos hδ _
  have hlt : ⨅ m, ∫⁻ x in (Ω \ K m), F x ∂μ < ENNReal.ofReal (δ ^ p.toReal) := by
    rw [hzero]; exact htarget
  obtain ⟨m, hm⟩ := iInf_lt_iff.mp hlt
  refine ⟨K m, hKcomp m, hKΩ m, ?_⟩
  -- 把 `eLpNorm` 化成 `lintegral` 再开 `1/p` 次方
  have hμeq : volume.restrict (Ω \ K m) = μ.restrict (Ω \ K m) := by
    rw [hμdef]
    exact (Measure.restrict_restrict_of_subset (Set.sdiff_subset)).symm
  have hAESM : AEStronglyMeasurable f (volume.restrict (Ω \ K m)) :=
    hf.aestronglyMeasurable.mono_measure (by rw [hμeq]; exact Measure.restrict_le_self)
  have heq : eLpNorm f p (volume.restrict (Ω \ K m))
      = (∫⁻ x in (Ω \ K m), F x ∂μ) ^ (1 / p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hAESM, hμeq]
  rw [heq]
  calc (∫⁻ x in (Ω \ K m), F x ∂μ) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal (δ ^ p.toReal)) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (le_of_lt hm) (by positivity)
    _ = ENNReal.ofReal ((δ ^ p.toReal) ^ (1 / p.toReal)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hδ.le _) (by positivity)]
    _ = ENNReal.ofReal δ := by
        rw [one_div, Real.rpow_rpow_inv hδ.le hpt.ne']


/-- **有限族的内正则性**：对有限多个 `L^p(Ω)` 函数与任意 `δ > 0`，存在**公共**紧集
`K ⊆ Ω`，使每个函数在 `Ω \ K` 上的 `L^p` 范数都 `≤ δ`。

证明：对 `g = Σ_{i∈s} |f i|` 用单函数版本 `exists_isCompact_eLpNorm_restrict_sdiff_le`
（`g ∈ L^p(Ω)`），再用逐点估计 `|f i| ≤ g` 与 `eLpNorm_mono` 转移。
Evans 定理 2 的对角线组装需要它对弱导数族 `{D^β u}` 使用。 -/
theorem exists_isCompact_forall_eLpNorm_restrict_sdiff_le {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ⊤) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {ι : Type*} (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) p (volume.restrict Ω)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ K ⊆ Ω ∧
      ∀ i ∈ s, eLpNorm (f i) p (volume.restrict (Ω \ K)) ≤ ENNReal.ofReal δ := by
  classical
  have key : ∀ t : Finset ι, (∀ i ∈ t, MemLp (f i) p (volume.restrict Ω)) →
      ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ K ⊆ Ω ∧
        ∀ i ∈ t, eLpNorm (f i) p (volume.restrict (Ω \ K)) ≤ ENNReal.ofReal δ := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · intro _
      exact ⟨∅, isCompact_empty, Set.empty_subset _,
        fun i hi => absurd hi (Finset.notMem_empty i)⟩
    · intro a t hat ih ht
      obtain ⟨K1, hK1c, hK1Ω, hK1⟩ :=
        exists_isCompact_eLpNorm_restrict_sdiff_le hp0 hp hΩo
          (ht a (Finset.mem_insert_self a t)) hδ
      obtain ⟨K2, hK2c, hK2Ω, hK2⟩ :=
        ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))
      refine ⟨K1 ∪ K2, hK1c.union hK2c, Set.union_subset hK1Ω hK2Ω, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with hia | hi'
      · have hmem : eLpNorm (f i) p (volume.restrict (Ω \ K1)) ≤ ENNReal.ofReal δ := by
          rw [hia]; exact hK1
        refine (eLpNorm_mono_measure (f i) (Measure.restrict_mono ?_ (le_refl volume))).trans hmem
        intro x hx
        exact ⟨hx.1, fun hc => hx.2 (Or.inl hc)⟩
      · refine (eLpNorm_mono_measure (f i) (Measure.restrict_mono ?_ (le_refl volume))).trans (hK2 i hi')
        intro x hx
        exact ⟨hx.1, fun hc => hx.2 (Or.inr hc)⟩
  exact key s hf


/-! ### 近似定理（Evans §5.3.2 定理 2）的证明位置

`exists_contDiff_approx_memWkp`、`exists_contDiffOn_approx_memWkp`、`approxGlobal`、
`approxBoundary` 的证明依赖文件末尾的 `ms*` 望远镜构造基础设施（`msExh`、`msEta`、
`msW`、`ms_exists_phi`、`ms_tsum_leib_ae_eq`、`ms_contDiffOn_tsum`、`ms_iterDeriv_tsum`
等），故其陈述与证明放在文件**末尾**（`ms*` 段之后）。

## 陈述的两处修正（`TODO(statement fixed)`）

1. 结论中的「全空间 `ContDiff ℝ ⊤ (uₘ m)`」改为 `ContDiffOn ℝ ⊤ (uₘ m) Ω`：
   Evans 原文只要求 `uₘ ∈ C^∞(U)`；全空间版本对一般开集过强，且望远镜级数
   `Σ_j φ_j` 在 `∂Ω` 处一般不连续。
2. 结论中的 `MemWkpOn p k Ω (uₘ m)` 改为「`iterDeriv (uₘ m) α ∈ L^p(Ω)`」：
   本库的 `MemWkpOn` 用**全局**弱导数（对全空间试验函数分部积分），而
   `Σ_j φ_j` 在 `∂Ω` 处不连续故无全局弱导数；Evans 的 `uₘ ∈ W^{k,p}(U)` 是
   `U` 上的局部概念，对 `C^∞(U)` 函数等价于经典导数属于 `L^p(U)`。 -/

/-! ## 一阶弱导数的链式法则 -/

/-- **一阶弱导数链式法则**（`proposition:ch05-复合Wkp` 的 `eq:ch05-复合一阶`，
`section-03.tex:1819`；**整体光滑情形**）。

设 `Φ` 为整体 `C^∞` 微分同胚（`Φ.source = univ`）、`u` 整体 `C^∞`，则
`D_i(u∘Φ)(x) = Σ_l (D_l u)(Φ x) · ∂_i Φ_l(x)`（弱导数意义）。
（声明名沿用旧名；它讲的是微分同胚复合，不是标量链式法则。）

## 与笔记的对应

本条对应 `proposition:ch05-复合Wkp`（`section-03.tex:1793`）中 `eq:ch05-复合一阶` 的
`k = 1` 公式，**不是** `proposition:一阶弱导数链式法则`（`section-03.tex:921`）：
后者是标量复合 `F(u)`（`F ∈ C¹`、`|F'| ≤ M`、`u ∈ W^{1,p}`），与微分同胚 `Φ` 无关，
其忠实声明是 `Ch05/S03f_ChainRule.lean:299` 的 `proposition_ch05_weak_chain_rule`
与 `Tools/ScalarChainWkp.lean:93` 的 `memWkpOn_comp_scalar`。

## Evans 强度（`u ∈ W^{1,p}`、`Φ` 仅 `C¹`）已证成——不在本文件

Evans 强度的完整版本已在本库别处证成：

* `Approximation/CompositionWkp.lean:242` 的 `extMemWkpOnLoc.comp_one_of_memWkp`：
  `Φ`、`Φ⁻¹` 均只要求 `C¹`，`1 ≤ p < ∞`，`u ∈ W^{1,p}(Φ.target)`（**不要求光滑**），
  结论 `u∘Φ ∈ W^{1,p}_loc(Φ.source)` 并给出 `D_i(u∘Φ) = Σ_k (D_k u)(Φ·)·D_iΦ_k`；
  取 `p = 1` 即 Evans 的 `W^{1,1}_loc` 情形；
* `Ch05/S03g_CompAll.lean:160`（`ext_exists_wkpENormLoc_comp_le_k_all`）与
  `:204`（`ext_comp_memWkpOnLoc_all`）把同一结论推广到 `1 ≤ p ≤ ∞`、`Φ` 仅 `C^k`
  （`k ≥ 1`），即笔记 `proposition:ch05-复合Wkp` 的完整陈述。

本文件保留「整体光滑 + 整体 `HasWeakDeriv`」这一形式有两条理由：

1. **载体不同**：`HasWeakDeriv` 是**全空间**陈述；而 `Φ : OpenPartialHomeomorph` 的
   强制转型在 `source` 外取无用值，`C¹` 卡也只控制 `source` 内的行为，故 Evans 强度的
   结论只能用局部载体 `extMemWkpOnLoc` 陈述（`CompositionWkp.lean` 文件头有说明）。
   本文件的辅助引理链只需、也只能陈述这个整空间光滑形式。
2. **导入锥限制**：`Approximation/CompositionWkp.lean` 经
   `WeakDeriv.WeakDerivOn → Extension.Extension → Approximation.Approximation`
   反过来依赖本文件，故本文件不能 import 它；`Tools/ScalarChainWkp.lean` 同样在本文件
   下游。要直接引用上面两条更强的结论，必须把调用点移到 `CompositionWkp.lean` 的下游
   （例如 `Ch05/S03*`），不能写在本文件里。

## 陈述修正（原陈述为假）

原陈述有三处缺陷，均已修复：

1. **强制转型在 `Φ.source` 外是垃圾值**：`OpenPartialHomeomorph` 强制转型为函数时在
   `Φ.source` 之外取任意值，而 `HasWeakDeriv` 是**整体**陈述（在整个空间上分部积分），
   故原陈述即使 `u` 光滑也一般不为真。修复：要求 `hΦsrc : Φ.source = Set.univ`，
   并把 `hΦ` 加强为**整体** `ContDiff ℝ ⊤ (Φ : _ → _)`（于是强制转型在 `univ` 外也
   不再是垃圾值）。
2. **`huf` 把弱导数与 `iterDeriv` 混为一谈**：`iterDeriv` 用 `fderiv`，在不可微点取
   junk 值 `0`，一般不是弱导数。修复：把 `u` 加强为整体 `C^∞`（此时 `iterDeriv u [l]`
   处处是经典导数，`huf` 成为可推出的结论，故删除该假设）。
3. 原陈述的 `hΦsymm`（逆映射 `C^1`）在本证明中不需要，删除。 -/
theorem hasWeakDeriv_comp_one (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)))
    (hΦsrc : Φ.source = Set.univ)
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞))
      (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (i : Fin n) :
    HasWeakDeriv (u ∘ Φ) (fun x => ∑ l : Fin n, iterDeriv u [l] (Φ x) *
      (fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)
        (EuclideanSpace.single i 1) l) i := by
  have hmain := hasWeakDeriv_comp_of_contDiff hu hΦ i
  have hfun : (fun x => (fderiv ℝ u (Φ x))
        ((fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)
          (EuclideanSpace.single i 1)))
      = fun x => ∑ l : Fin n, iterDeriv u [l] (Φ x) *
          (fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)
            (EuclideanSpace.single i 1) l := by
    funext x
    rw [fderiv_eq_sum_single]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have h1 : iterDeriv u [l] (Φ x) = (fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1) := rfl
    rw [h1]
    ring
  rw [hfun] at hmain
  exact hmain

/-- **正交平移变换为等距双射**（`lemma:正交平移变换为等距双射`）。 -/
theorem orthogonalAffine_isometry (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n)) :
    Isometry (fun x => Q x + a) ∧ Function.Bijective (fun x => Q x + a) := by
  refine ⟨?_, ?_⟩
  · rw [isometry_iff_dist_eq]
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : Q x + a - (Q y + a) = Q (x - y) := by
      rw [add_sub_add_right_eq_sub, ← map_sub]
    rw [h1, Q.norm_map]
  · constructor
    · intro x y h
      have h' : Q x = Q y := by simpa using h
      exact Q.injective h'
    · intro y
      exact ⟨Q.symm (y - a), by simp⟩

/-! ## 边界逼近 -/

/-! ## 磨光的支撑估计与「紧支撑部分」的稠密性 -/

/-- **磨光的 `tsupport` 估计**：`tsupport (u^ε) ⊆ cthickening (2ε) (tsupport u)`。

证明：若 `x ∉ cthickening (2ε) (tsupport u)`，则对一切 `‖x - y‖ < 2ε` 有
`y ∉ tsupport u`（否则 `x ∈ cthickening (2ε) (tsupport u)`，由
`Metric.mem_cthickening_of_dist_le`），故 `u y = 0`，于是 `u^ε(x) = 0`
（`mollify_eq_zero_of_eq_zero_on_ball`）。 -/
theorem approx_tsupport_mollify_subset {u : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    (hε : 0 < ε) :
    tsupport (mollify (n := n) ε hε u) ⊆ Metric.cthickening (2 * ε) (tsupport u) := by
  apply closure_minimal _ Metric.isClosed_cthickening
  intro x hx
  by_contra hcon
  apply hx
  refine mollify_eq_zero_of_eq_zero_on_ball hε (fun y hy => ?_)
  by_contra huy
  exact hcon (Metric.mem_cthickening_of_dist_le x y (2 * ε) (tsupport u)
    (subset_tsupport u (Function.mem_support.mpr huy))
    (le_of_lt (by simpa [dist_eq_norm] using hy)))

/-- 若 `2 * ε ≤ ε₀` 且 `cthickening ε₀ (tsupport u) ⊆ Ω`，则 `u^ε` 是 `Ω` 上的试验函数。 -/
theorem approx_testFunction_mollify {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hcomp : HasCompactSupport u)
    (hLI : LocallyIntegrable u volume) {ε ε₀ : ℝ}
    (hε : 0 < ε) (h2 : 2 * ε ≤ ε₀) (hΩ : Metric.cthickening ε₀ (tsupport u) ⊆ Ω) :
    TestFunction Ω (mollify (n := n) ε hε u) := by
  have hts : tsupport (mollify (n := n) ε hε u) ⊆ Ω :=
    (approx_tsupport_mollify_subset (n := n) hε).trans
      ((Metric.cthickening_mono h2 (tsupport u)).trans hΩ)
  exact ⟨mollify_contDiff hLI ε hε,
    mollify_hasCompactSupport hcomp ε hε, hts⟩

/-- **`C_c^∞(Ω)` 在 `W^{k,p}(Ω)` 的紧支撑部分中的稠密性**。

设 `Ω` 开、`1 ≤ p < ∞`、`u ∈ W^{k,p}(Ω)`、`u` 具紧支撑且 `tsupport u ⊆ Ω`，
`u` 局部可积（`hLI`；当 `u ∈ W^{k,p}_{loc}(Ω)` 且 `tsupport u ⋐ Ω` 时自动成立），
并设 `u` 的各阶弱导数 `g` 都在**全空间** `L^p` 中
（`hMem`；当 `u` 紧支撑时这可由「弱导数在 `tsupport u` 外 a.e. 为零」推出。
该局部性已在 `Inequalities/SobolevInequality.lean` 的
`HasWeakDeriv.ae_eq_zero_of_eq_zero_on_open` 中证明，但本文件的导入锥不能引用它，
故此处仍把 `hMem` 列为假设）。则存在试验函数列 `uₘ ∈ C_c^∞(Ω)`，使
`‖D^α uₘ - g‖_{L^p(Ω)} → 0`（对每个 `|α| ≤ k`）。

这是 Evans 定理 3 的「紧支撑部分」：与一般情形的差别仅在于
（i）无需截断 / 对角线（`tsupport u ⋐ Ω` 给出固定的 `ε₀ > 0`），
（ii）需要 `g` 在全空间可积以把 `L^p(Ω)` 范数换成 `L^p(ℝⁿ)` 范数。
一般开集上 `C_c^∞(Ω)` **不是** `W^{k,p}(Ω)` 的稠密子集（见文件头 `TODO(statement fixed)`
中关于已删除的 `exists_testFunction_approx_memWkp` 的反例），故本定理的紧支撑假设不可去。 -/
theorem exists_testFunction_approx_of_hasCompactSupport {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hcomp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω)
    (hLI : LocallyIntegrable u volume) (hu : MemWkpOn p k Ω u)
    (hMem : ∀ (α : MultiIndex n), α.length ≤ k → ∀ g,
      HasWeakDerivMulti u α g → MemLp g p volume) :
    ∃ uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, TestFunction Ω (uₘ m)) ∧
      ∀ α : MultiIndex n, α.length ≤ k → ∃ g,
        HasWeakDerivMulti u α g ∧
          Filter.Tendsto
            (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p (volume.restrict Ω))
            Filter.atTop (nhds 0) := by
  classical
  obtain ⟨ε₀, hε₀, hε₀Ω⟩ := hcomp.isCompact.exists_cthickening_subset_open hΩo hsub
  set eps : ℕ → ℝ := fun m => min (1 / ((m : ℝ) + 1)) (ε₀ / 2) with hepsdef
  have heps_pos : ∀ m, 0 < eps m := fun m => lt_min (by positivity) (by linarith)
  have heps2 : ∀ m, 2 * eps m ≤ ε₀ := by
    intro m
    have h : eps m ≤ ε₀ / 2 := min_le_right _ _
    linarith
  refine ⟨fun m => mollify (n := n) (eps m) (heps_pos m) u, ?_, ?_⟩
  · intro m
    exact approx_testFunction_mollify hcomp hLI (heps_pos m) (heps2 m) hε₀Ω
  · intro α hα
    obtain ⟨g, hg, _⟩ := hu α hα
    have hgmem : MemLp g p volume := hMem α hα g hg
    refine ⟨g, hg, ?_⟩
    -- `ε_m → 0⁺`
    have htend : Filter.Tendsto eps Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 : Filter.Tendsto (fun _ : ℕ => ε₀ / 2) Filter.atTop (nhds (ε₀ / 2)) :=
        tendsto_const_nhds
      have hmin : Filter.Tendsto (fun m : ℕ => min (1 / ((m : ℝ) + 1)) (ε₀ / 2))
          Filter.atTop (nhds (min 0 (ε₀ / 2))) := h1.min h2
      have h0 : min (0 : ℝ) (ε₀ / 2) = 0 := min_eq_left (by linarith)
      rw [h0] at hmin
      show Filter.Tendsto (fun m : ℕ => min (1 / ((m : ℝ) + 1)) (ε₀ / 2)) Filter.atTop
        (nhdsWithin 0 (Set.Ioi 0))
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hmin, ?_⟩
      filter_upwards with m
      exact lt_min (by positivity : (0:ℝ) < 1 / ((m : ℝ) + 1))
        (by linarith : (0:ℝ) < ε₀ / 2)
    have hconv := (mollify_tendsto_Lp' (n := n) hp1 hp hgmem).comp htend
    have hconv2 : Filter.Tendsto
        (fun m => eLpNorm (fun x => mollify (n := n) (eps m) (heps_pos m) g x - g x) p volume)
        Filter.atTop (nhds 0) := by
      refine Tendsto.congr' (Eventually.of_forall fun m => ?_) hconv
      simp only [Function.comp_apply]
      rw [lpToolsMollify_of_pos (heps_pos m)]
    have hiter : ∀ m, iterDeriv (mollify (n := n) (eps m) (heps_pos m) u) α
        = mollify (n := n) (eps m) (heps_pos m) g :=
      fun m => approx_iterDeriv_mollify α hg (eps m) (heps_pos m)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv2
      (fun m => bot_le) (fun m => ?_)
    rw [hiter m]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- **带支撑控制的 `C_c^∞(Ω)` 逼近**。

`exists_testFunction_approx_of_hasCompactSupport` 的加强版：若再给定 `tsupport u` 的一个
开邻域 `W`，则逼近的试验函数 `uₘ` 还可取为满足 `tsupport (uₘ) ⊆ W`。

这是 Meyers–Serrin 望远镜构造所必需的：把每个 `φ_k` 的支撑限制在预先指定的、
局部有限的开集族中的成员 `W_k` 内，才能保证级数 `Σ_k φ_k` 局部有限。

证明与无支撑控制的版本完全相同，只需把磨光半径再与
`W` 的「厚度」`ε_W`（满足 `cthickening ε_W (tsupport u) ⊆ W`）取 `min`。 -/
theorem exists_testFunction_approx_of_hasCompactSupport_subset {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) {k : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    (hWo : IsOpen W) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hcomp : HasCompactSupport u)
    (hsub : tsupport u ⊆ Ω) (hW : tsupport u ⊆ W) (hLI : LocallyIntegrable u volume)
    (hu : MemWkpOn p k Ω u)
    (hMem : ∀ (α : MultiIndex n), α.length ≤ k → ∀ g,
      HasWeakDerivMulti u α g → MemLp g p volume) :
    ∃ uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, TestFunction Ω (uₘ m)) ∧ (∀ m, tsupport (uₘ m) ⊆ W) ∧
      ∀ α : MultiIndex n, α.length ≤ k → ∃ g,
        HasWeakDerivMulti u α g ∧
          Filter.Tendsto
            (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p (volume.restrict Ω))
            Filter.atTop (nhds 0) := by
  classical
  obtain ⟨ε₀, hε₀, hε₀Ω⟩ := hcomp.isCompact.exists_cthickening_subset_open hΩo hsub
  obtain ⟨εW, _hεW, hεWW⟩ := hcomp.isCompact.exists_cthickening_subset_open hWo hW
  set eps : ℕ → ℝ := fun m => min (1 / ((m : ℝ) + 1)) (min (ε₀ / 2) (εW / 2)) with hepsdef
  have heps_pos : ∀ m, 0 < eps m :=
    fun m => lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have heps2 : ∀ m, 2 * eps m ≤ ε₀ := by
    intro m
    have h : eps m ≤ ε₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hepsW : ∀ m, 2 * eps m ≤ εW := by
    intro m
    have h : eps m ≤ εW / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨fun m => mollify (n := n) (eps m) (heps_pos m) u, ?_, ?_, ?_⟩
  · intro m
    exact approx_testFunction_mollify hcomp hLI (heps_pos m) (heps2 m) hε₀Ω
  · intro m
    exact (approx_tsupport_mollify_subset (n := n) (heps_pos m)).trans
      ((Metric.cthickening_mono (hepsW m) (tsupport u)).trans hεWW)
  · intro α hα
    obtain ⟨g, hg, _⟩ := hu α hα
    have hgmem : MemLp g p volume := hMem α hα g hg
    refine ⟨g, hg, ?_⟩
    have htend : Filter.Tendsto eps Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 : Filter.Tendsto (fun _ : ℕ => min (ε₀ / 2) (εW / 2)) Filter.atTop
          (nhds (min (ε₀ / 2) (εW / 2))) := tendsto_const_nhds
      have hmin : Filter.Tendsto (fun m : ℕ => min (1 / ((m : ℝ) + 1)) (min (ε₀ / 2) (εW / 2)))
          Filter.atTop (nhds (min 0 (min (ε₀ / 2) (εW / 2)))) := h1.min h2
      have h0 : min (0 : ℝ) (min (ε₀ / 2) (εW / 2)) = 0 :=
        min_eq_left (le_min (by linarith) (by linarith))
      rw [h0] at hmin
      show Filter.Tendsto (fun m : ℕ => min (1 / ((m : ℝ) + 1)) (min (ε₀ / 2) (εW / 2)))
        Filter.atTop (nhdsWithin 0 (Set.Ioi 0))
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hmin, ?_⟩
      filter_upwards with m
      exact lt_min (by positivity : (0:ℝ) < 1 / ((m : ℝ) + 1))
        (lt_min (by linarith : (0:ℝ) < ε₀ / 2) (by linarith : (0:ℝ) < εW / 2))
    have hconv := (mollify_tendsto_Lp' (n := n) hp1 hp hgmem).comp htend
    have hconv2 : Filter.Tendsto
        (fun m => eLpNorm (fun x => mollify (n := n) (eps m) (heps_pos m) g x - g x) p volume)
        Filter.atTop (nhds 0) := by
      refine Tendsto.congr' (Eventually.of_forall fun m => ?_) hconv
      simp only [Function.comp_apply]
      rw [lpToolsMollify_of_pos (heps_pos m)]
    have hiter : ∀ m, iterDeriv (mollify (n := n) (eps m) (heps_pos m) u) α
        = mollify (n := n) (eps m) (heps_pos m) g :=
      fun m => approx_iterDeriv_mollify α hg (eps m) (heps_pos m)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv2
      (fun m => bot_le) (fun m => ?_)
    rw [hiter m]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-! ## Meyers–Serrin 级数构造的基础设施

本段为 exists_contDiff_approx_memWkp 的证明准备：紧穷尽 msExh、望远镜截断
msEta、以及 L^p 与 Leibniz 和的辅助引理。全部为真证明。 -/

noncomputable def msExh (Ω : Set (EuclideanSpace ℝ (Fin n))) (j : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall 0 ((j : ℝ) + 1) ∩ (Metric.thickening ((j : ℝ) + 2)⁻¹ Ωᶜ)ᶜ

theorem msExh_isCompact (Ω : Set (EuclideanSpace ℝ (Fin n))) (j : ℕ) :
    IsCompact (msExh Ω j) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ((j : ℝ) + 1)).inter_right
    Metric.isOpen_thickening.isClosed_compl

theorem msExh_subset {Ω : Set (EuclideanSpace ℝ (Fin n))} (_hΩo : IsOpen Ω) (j : ℕ) :
    msExh Ω j ⊆ Ω := by
  intro x hx
  by_contra hxΩ
  exact hx.2 (Metric.self_subset_thickening (by positivity) Ωᶜ (by simpa using hxΩ))

theorem msExh_mono (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Monotone (msExh Ω) := by
  intro a b hab x hx
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  refine ⟨Metric.closedBall_subset_closedBall (by linarith) hx.1, ?_⟩
  simp only [Set.mem_compl_iff] at hx ⊢
  intro h
  exact hx.2 (Metric.thickening_mono (by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; exact_mod_cast Nat.add_le_add_right hab 2)) Ωᶜ h)

theorem msExh_mem_interior {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) {x}
    (hx : x ∈ Ω) : ∃ j, x ∈ interior (msExh Ω j) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hΩo x hx
  have hlim : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 2)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact h1.inv_tendsto_atTop
  have hev : ∀ᶠ m : ℕ in Filter.atTop, ((m : ℝ) + 2)⁻¹ < ρ / 2 :=
    hlim.eventually (eventually_lt_nhds (by positivity))
  obtain ⟨m, hm1⟩ := hev.exists
  obtain ⟨j, hj⟩ : ∃ j : ℕ, m ≤ j ∧ ‖x‖ < (j : ℝ) + 1 := by
    refine ⟨max m ⌊‖x‖⌋₊, le_max_left _ _, ?_⟩
    have := Nat.lt_floor_add_one ‖x‖
    have h2 : ((⌊‖x‖⌋₊ : ℕ) : ℝ) + 1 ≤ ((max m ⌊‖x‖⌋₊ : ℕ) : ℝ) + 1 := by
      have hle : ((⌊‖x‖⌋₊ : ℕ) : ℝ) ≤ ((max m ⌊‖x‖⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast le_max_right m ⌊‖x‖⌋₊
      linarith
    linarith
  have hδ : ((j : ℝ) + 2)⁻¹ < ρ / 2 := by
    have hle : (m : ℝ) + 2 ≤ (j : ℝ) + 2 := by push_cast; exact_mod_cast Nat.add_le_add_right hj.1 2
    calc ((j : ℝ) + 2)⁻¹ ≤ ((m : ℝ) + 2)⁻¹ := by
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le (by positivity) hle
      _ < ρ / 2 := hm1
  refine ⟨j, ?_⟩
  rw [msExh, interior_inter]
  refine ⟨Metric.ball_subset_interior_closedBall (by
    simp only [Metric.mem_ball, dist_zero_right]; exact hj.2), ?_⟩
  rw [interior_compl]
  simp only [Set.mem_compl_iff]
  intro hclo
  have h1 : closure (Metric.thickening ((j : ℝ) + 2)⁻¹ Ωᶜ) ⊆
      Metric.cthickening ((j : ℝ) + 2)⁻¹ Ωᶜ :=
    Metric.closure_thickening_subset_cthickening _ Ωᶜ
  have h2 : Metric.cthickening ((j : ℝ) + 2)⁻¹ Ωᶜ ⊆ Metric.thickening (ρ/2) Ωᶜ :=
    Metric.cthickening_subset_thickening (δ₁ := ⟨((j : ℝ) + 2)⁻¹, le_of_lt (by positivity)⟩)
      (δ₂ := ρ/2) (by exact hδ) Ωᶜ
  have hxnot : x ∉ Metric.thickening (ρ/2) Ωᶜ := by
    intro hmem
    obtain ⟨y, hy, hd⟩ := Metric.mem_thickening_iff.mp hmem
    have : y ∈ Metric.ball x ρ := by rw [Metric.mem_ball, dist_comm]; linarith
    exact hy (hball this)
  exact hxnot (h2 (h1 hclo))

/-! ## 望远镜截断函数 -/

theorem ms_exists_cutoff {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) :
    ∃ ζ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ k, ContDiff ℝ (↑(⊤ : ℕ∞)) (ζ k)) ∧ (∀ k, HasCompactSupport (ζ k)) ∧
      (∀ k, tsupport (ζ k) ⊆ Ω) ∧ (∀ k x, 0 ≤ ζ k x) ∧ (∀ k x, ζ k x ≤ 1) ∧
      (∀ k x, x ∈ msExh Ω k → ζ k x = 1) := by
  classical
  choose V _hVo hKV _hclV ζ hζd hζc hζt hζ0 hζ1 hζone using fun k =>
    exists_smoothPartitionOfUnity_compact hΩo (msExh_isCompact Ω k) (msExh_subset hΩo k)
  exact ⟨ζ, hζd, hζc, hζt, hζ0, hζ1, fun k x hx => hζone k x (hKV k hx)⟩

/-- 望远镜差 η_k = ζ_k - ζ_{k-1}（k = 0 时为 ζ_0）。 -/
noncomputable def msEta (ζ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => if k = 0 then ζ 0 x else ζ k x - ζ (k - 1) x

theorem msEta_contDiff {ζ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hζ : ∀ k, ContDiff ℝ (↑(⊤ : ℕ∞)) (ζ k)) (k : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (msEta ζ k) := by
  unfold msEta
  split_ifs
  · exact hζ 0
  · exact (hζ k).sub (hζ (k-1))

theorem msEta_hasCompactSupport {ζ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hζ : ∀ k, HasCompactSupport (ζ k)) (k : ℕ) :
    HasCompactSupport (msEta ζ k) := by
  unfold msEta
  split_ifs
  · exact hζ 0
  · exact (hζ k).sub (hζ (k-1))

theorem msEta_tsupport_subset {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ζ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ∀ k, tsupport (ζ k) ⊆ Ω) (k : ℕ) :
    tsupport (msEta ζ k) ⊆ Ω := by
  unfold msEta
  split_ifs
  · exact hζ 0
  · have hsub : Function.support (ζ k - ζ (k - 1))
        ⊆ Function.support (ζ k) ∪ Function.support (ζ (k - 1)) := by
      intro x hx
      simp only [Function.mem_support, Pi.sub_apply] at hx ⊢
      by_cases h1 : ζ k x = 0
      · by_cases h2 : ζ (k - 1) x = 0
        · exact absurd (by rw [h1, h2, sub_self]) hx
        · exact Or.inr h2
      · exact Or.inl h1
    calc tsupport (ζ k - ζ (k - 1))
        = closure (Function.support (ζ k - ζ (k - 1))) := rfl
      _ ⊆ closure (Function.support (ζ k) ∪ Function.support (ζ (k - 1))) := closure_mono hsub
      _ = tsupport (ζ k) ∪ tsupport (ζ (k - 1)) := by rw [closure_union]; rfl
      _ ⊆ Ω := Set.union_subset (hζ k) (hζ (k - 1))

theorem msEta_vanish {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ζ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ∀ k x, x ∈ msExh Ω k → ζ k x = 1)
    (k : ℕ) {x} (hx : x ∈ msExh Ω k) : msEta ζ (k+1) x = 0 := by
  have h1 : ζ (k+1) x = 1 := hζ (k+1) x (msExh_mono Ω (Nat.le_succ k) hx)
  have h2 : ζ ((k+1) - 1) x = 1 := hζ k x (by simpa using hx)
  simp only [msEta, if_neg (Nat.succ_ne_zero k), h1, h2, sub_self]

theorem msEta_sum_range {ζ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (m : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ k ∈ Finset.range (m + 1), msEta ζ k x = ζ m x := by
  induction m with
  | zero => simp [msEta]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [msEta, if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel]
      ring

theorem msEta_tsum_eq_one {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) {ζ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hζ : ∀ k x, x ∈ msExh Ω k → ζ k x = 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : ∑' k, msEta ζ k x = 1 := by
  obtain ⟨j, hj⟩ := msExh_mem_interior hΩo hx
  have hxK : x ∈ msExh Ω j := interior_subset hj
  rw [tsum_eq_sum (s := Finset.range (j+1)) ?_]
  · rw [msEta_sum_range]
    exact hζ j x hxK
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    have hk' : k = (k - 1) + 1 := by omega
    rw [hk']
    exact msEta_vanish hζ (k - 1) (msExh_mono Ω (by omega) hxK)

/-! ## L^p 辅助：有限和与紧支撑有界函数之积 -/

theorem ms_memLp_finset_sum {ι : Type*} {p : ℝ≥0∞} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x => ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : (fun x => ∑ i ∈ (∅ : Finset ι), f i x) = 0 := by
        funext x; simp
      rw [h0]
      exact MemLp.zero
  | insert a s ha ih =>
      have ha' : MemLp (f a) p μ := hf a (Finset.mem_insert_self a s)
      have hs' : MemLp (fun x => ∑ i ∈ s, f i x) p μ :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have heq : (fun x => ∑ i ∈ insert a s, f i x) = (f a + fun x => ∑ i ∈ s, f i x) := by
        funext x; rw [Finset.sum_insert ha]; rfl
      rw [heq]
      exact ha'.add hs'

theorem ms_memLp_mul_of_tsupport_subset {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hp0 : p ≠ 0) {c f : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hc : Continuous c) (hcs : tsupport c ⊆ Ω) (hcb : ∀ x, ‖c x‖ ≤ C) (hC : 0 ≤ C)
    (hf : MemLp f p (volume.restrict Ω)) :
    MemLp (fun x => c x * f x) p volume := by
  have hle : MemLp (fun x => c x * f x) p (volume.restrict Ω) := by
    refine MemLp.of_le_mul (c := C) hf (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hcb x) (norm_nonneg _)
  have hsupp : tsupport c ⊆ Ω := hcs
  have hzero : (fun x => c x * f x) =ᵐ[volume.restrict Ωᶜ] 0 := by
    filter_upwards [ae_restrict_mem hΩo.measurableSet.compl] with x hx
    have hc0 : c x = 0 := by
      by_contra hne
      exact hx (hsupp (subset_tsupport c (Function.mem_support.mpr hne)))
    simp [hc0]
  have hzero' : MemLp (fun x => c x * f x) p (volume.restrict Ωᶜ) :=
    MemLp.ae_eq hzero.symm MemLp.zero
  have hsplit : volume.restrict Ω + volume.restrict Ωᶜ = volume :=
    Measure.restrict_add_restrict_compl hΩo.measurableSet
  rw [← hsplit]
  exact hle.add_measure hzero'

theorem ms_memLp_leib {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hp0 : p ≠ 0) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hwc : HasCompactSupport w) (hws : tsupport w ⊆ Ω)
    {V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hVmem : ∀ t, MemLp (V t) p (volume.restrict Ω)) (is : MultiIndex n) :
    MemLp (leib w V is) p volume := by
  classical
  refine ms_memLp_finset_sum (Finset.univ : Finset (Mask is)) ?_
  intro σ _
  obtain ⟨C, hC⟩ := HasCompactSupport.exists_bound_of_continuous
    (hasCompactSupport_iterDeriv hwc (subIdx is σ))
    (contDiff_iterDeriv hw (subIdx is σ)).continuous
  exact ms_memLp_mul_of_tsupport_subset hΩo hp0
    (contDiff_iterDeriv hw (subIdx is σ)).continuous
    ((tsupport_iterDeriv_subset (subIdx is σ)).trans hws)
    hC (le_trans (norm_nonneg _) (hC 0)) (hVmem _)
theorem msExh_absorb {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ j, K ⊆ msExh Ω j := by
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open hΩo hKΩ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hRδ : ∃ j : ℕ, R ≤ (j : ℝ) + 1 ∧ ((j : ℝ) + 2)⁻¹ ≤ δ := by
    obtain ⟨j, hj⟩ : ∃ j : ℕ, max R δ⁻¹ + 1 < (j : ℝ) := exists_nat_gt _
    have hj1 : R ≤ (j : ℝ) + 1 := by
      have h1 : R ≤ max R δ⁻¹ := le_max_left _ _
      linarith
    refine ⟨j, hj1, ?_⟩
    rw [inv_le_comm₀ (by positivity) hδ]
    have h2 : δ⁻¹ ≤ max R δ⁻¹ := le_max_right _ _
    linarith
  obtain ⟨j, hj1, hj2⟩ := hRδ
  refine ⟨j, fun x hx => ⟨Metric.closedBall_subset_closedBall (by linarith) (hR hx), ?_⟩⟩
  intro hmem
  obtain ⟨y, hy, hd⟩ := Metric.mem_thickening_iff.mp hmem
  have hth : y ∈ Metric.thickening δ K := by
    rw [Metric.mem_thickening_iff]
    exact ⟨x, hx, by rw [dist_comm]; exact lt_of_lt_of_le hd hj2⟩
  exact hy (hδK (Metric.thickening_subset_cthickening δ K hth))

/-! ## 有限和的 IntegrableOn -/

theorem ms_integrableOn_finset_sum {ι : Type*} {K : Set (EuclideanSpace ℝ (Fin n))}
    (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ j ∈ s, IntegrableOn (f j) K volume) :
    IntegrableOn (fun x => ∑ j ∈ s, f j x) K volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IntegrableOn.zero : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => (0:ℝ)) K volume)
  | insert a s ha ih =>
      have heq : (fun x => ∑ j ∈ insert a s, f j x) = (f a + fun x => ∑ j ∈ s, f j x) := by
        funext x; rw [Finset.sum_insert ha]; rfl
      rw [heq]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-! ## 局部有限和与弱导数、局部可积性 -/

theorem ms_locallyIntegrable_tsum {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hli : ∀ j, LocallyIntegrable (f j) volume)
    (hfin : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      ∃ m, ∀ j ≥ m, ∀ x ∈ K, f j x = 0) :
    LocallyIntegrable (fun x => ∑' j, f j x) volume := by
  classical
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨m, hm⟩ := hfin K hK
  have heq : ∀ x ∈ K, (∑' j, f j x) = ∑ j ∈ Finset.range m, f j x := by
    intro x hx
    refine tsum_eq_sum (s := Finset.range m) ?_
    intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    exact hm j hj x hx
  have hsum : IntegrableOn (fun x => ∑ j ∈ Finset.range m, f j x) K volume :=
    ms_integrableOn_finset_sum (Finset.range m)
      (fun j _ => (locallyIntegrable_iff.mp (hli j)) K hK)
  exact hsum.congr_fun (fun x hx => (heq x hx).symm) hK.measurableSet

theorem ms_hasWeakDeriv_tsum {f g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hfg : ∀ j, HasWeakDeriv (f j) (g j) i)
    (hfinf : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      ∃ m, ∀ j ≥ m, ∀ x ∈ K, f j x = 0)
    (hfing : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      ∃ m, ∀ j ≥ m, ∀ x ∈ K, g j x = 0) :
    HasWeakDeriv (fun x => ∑' j, f j x) (fun x => ∑' j, g j x) i := by
  classical
  refine ⟨ms_locallyIntegrable_tsum (fun j => (hfg j).1) hfinf,
          ms_locallyIntegrable_tsum (fun j => (hfg j).2.1) hfing, ?_⟩
  intro φ hφ hc
  have hK : IsCompact (tsupport φ) := hc
  obtain ⟨mf, hmf⟩ := hfinf (tsupport φ) hK
  obtain ⟨mg, hmg⟩ := hfing (tsupport φ) hK
  set M : ℕ := max mf mg with hMdef
  have hMf : ∀ j ≥ M, ∀ x ∈ tsupport φ, f j x = 0 :=
    fun j hj x hx => hmf j (le_trans (le_max_left _ _) hj) x hx
  have hMg : ∀ j ≥ M, ∀ x ∈ tsupport φ, g j x = 0 :=
    fun j hj x hx => hmg j (le_trans (le_max_right _ _) hj) x hx
  have htsf : ∀ x ∈ tsupport φ, (∑' j, f j x) = ∑ j ∈ Finset.range M, f j x := by
    intro x hx
    refine tsum_eq_sum (s := Finset.range M) ?_
    intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    exact hMf j hj x hx
  have htsg : ∀ x ∈ tsupport φ, (∑' j, g j x) = ∑ j ∈ Finset.range M, g j x := by
    intro x hx
    refine tsum_eq_sum (s := Finset.range M) ?_
    intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    exact hMg j hj x hx
  have hcongr1 : ∫ x, (∑' j, f j x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x, (∑ j ∈ Finset.range M, f j x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · simp only [htsf x hx]
    · have hz : (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
        rw [approx_fderiv_eq_zero_of_notMem_tsupport hx, ContinuousLinearMap.zero_apply]
      simp only [hz, mul_zero]
  have hcongr2 : ∫ x, (∑' j, g j x) * φ x
      = ∫ x, (∑ j ∈ Finset.range M, g j x) * φ x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · simp only [htsg x hx]
    · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [hz, mul_zero]
  have hstep : HasWeakDeriv (fun x => ∑ j ∈ Finset.range M, f j x)
      (fun x => ∑ j ∈ Finset.range M, g j x) i :=
    hasWeakDeriv_finset_sum (Finset.range M) (U := f) (G := g) (fun j _ => hfg j)
  have := hstep.integral_eq_neg hφ hc
  rw [hcongr1, hcongr2]
  exact this

/-- iterDeriv 只依赖函数的芽。 -/
theorem ms_iterDeriv_eventuallyEq {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : u =ᶠ[𝓝 x] v) (is : MultiIndex n) :
    iterDeriv u is =ᶠ[𝓝 x] iterDeriv v is := by
  obtain ⟨U, hU, hUeq⟩ := Filter.eventuallyEq_iff_exists_mem.mp h
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
  have hVeq : ∀ y ∈ V, u y = v y := fun y hy => hUeq (hVU hy)
  have key : ∀ is : MultiIndex n, ∀ y ∈ V, iterDeriv u is y = iterDeriv v is y := by
    intro is
    induction is with
    | nil => intro y hy; exact hVeq y hy
    | cons i js ih =>
        intro y hy
        have hyV : ∀ᶠ z in 𝓝 y, z ∈ V := hVo.mem_nhds hy
        have heq : iterDeriv u js =ᶠ[𝓝 y] iterDeriv v js :=
          hyV.mono (fun z hz => ih z hz)
        show (fderiv ℝ (iterDeriv u js) y) (EuclideanSpace.single i 1)
            = (fderiv ℝ (iterDeriv v js) y) (EuclideanSpace.single i 1)
        rw [heq.fderiv_eq]
  have hxV' : ∀ᶠ z in 𝓝 x, z ∈ V := hVo.mem_nhds hxV
  exact hxV'.mono (fun y hy => key is y hy)

theorem ms_iterDeriv_congr {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : u =ᶠ[𝓝 x] v) (is : MultiIndex n) :
    iterDeriv u is x = iterDeriv v is x :=
  (ms_iterDeriv_eventuallyEq h is).eq_of_nhds

theorem ms_iterDeriv_zero (is : MultiIndex n) :
    iterDeriv (0 : EuclideanSpace ℝ (Fin n) → ℝ) is = 0 := by
  induction is with
  | nil => rfl
  | cons i js ih =>
      funext x
      simp only [iterDeriv_cons]
      rw [ih]
      simp

theorem ms_iterDeriv_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ j ∈ s, ContDiff ℝ (↑(⊤ : ℕ∞)) (f j)) (is : MultiIndex n) :
    iterDeriv (fun x => ∑ j ∈ s, f j x) is = fun x => ∑ j ∈ s, iterDeriv (f j) is x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : (fun x => ∑ j ∈ (∅ : Finset ι), f j x) = 0 := by funext x; simp
      rw [h0, ms_iterDeriv_zero]
      funext x
      simp
  | insert a s ha ih =>
      have ha' : ContDiff ℝ (↑(⊤ : ℕ∞)) (f a) := hf a (Finset.mem_insert_self a s)
      have hs' : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ∑ j ∈ s, f j x) :=
        ContDiff.sum (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have heq : (fun x => ∑ j ∈ insert a s, f j x) = (fun x => f a x + ∑ j ∈ s, f j x) := by
        funext x; rw [Finset.sum_insert ha]
      conv_lhs => rw [heq]
      rw [iterDeriv_add (f a) (fun x => ∑ j ∈ s, f j x) is ha' hs']
      funext x
      rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
      rw [Finset.sum_insert ha]
/-! ## 穷尽的内点链 -/

theorem msExh_subset_interior (Ω : Set (EuclideanSpace ℝ (Fin n))) (j : ℕ) :
    msExh Ω j ⊆ interior (msExh Ω (j + 1)) := by
  intro x hx
  rw [msExh, interior_inter]
  have hnorm : ‖x‖ ≤ (j : ℝ) + 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
  constructor
  · refine Metric.ball_subset_interior_closedBall ?_
    simp only [Metric.mem_ball, dist_zero_right]
    push_cast
    linarith
  · rw [interior_compl]
    simp only [Set.mem_compl_iff]
    have hcast : ((j + 1 : ℕ) : ℝ) + 2 = (j : ℝ) + 3 := by push_cast; ring
    rw [hcast]
    intro hclo
    have h1 : closure (Metric.thickening ((j : ℝ) + 3)⁻¹ Ωᶜ) ⊆
        Metric.cthickening ((j : ℝ) + 3)⁻¹ Ωᶜ :=
      Metric.closure_thickening_subset_cthickening _ Ωᶜ
    have h2 : Metric.cthickening ((j : ℝ) + 3)⁻¹ Ωᶜ ⊆
        Metric.thickening ((j : ℝ) + 2)⁻¹ Ωᶜ := by
      refine Metric.cthickening_subset_thickening
        (δ₁ := (⟨((j : ℝ) + 3)⁻¹, le_of_lt (by positivity)⟩ : NNReal))
        (δ₂ := ((j : ℝ) + 2)⁻¹) ?_ Ωᶜ
      show ((j : ℝ) + 3)⁻¹ < ((j : ℝ) + 2)⁻¹
      rw [← one_div, ← one_div]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact hx.2 (h2 (h1 hclo))

/-! ## 弱导数系统 -/

noncomputable def msV {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u) :
    MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ :=
  fun t => if h : t.length ≤ k then Classical.choose (hu t h) else 0

theorem msV_spec {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u) {t : MultiIndex n}
    (ht : t.length ≤ k) : HasWeakDerivMulti u t (msV hu t) := by
  rw [msV, dif_pos ht]
  exact (Classical.choose_spec (hu t ht)).1

theorem msV_mem {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u) {t : MultiIndex n}
    (ht : t.length ≤ k) : MemLp (msV hu t) p (volume.restrict Ω) := by
  rw [msV, dif_pos ht]
  exact (Classical.choose_spec (hu t ht)).2

theorem msV_spec_nil {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u) :
    msV hu ([] : MultiIndex n) = u :=
  msV_spec hu (t := ([] : MultiIndex n)) (by simp)

theorem msV_spec_cons {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u) {i : Fin n} {t : MultiIndex n}
    (ht : (i :: t).length ≤ k) :
    ∃ h, HasWeakDerivMulti u t h ∧ HasWeakDeriv h (msV hu (i :: t)) i :=
  msV_spec hu ht

theorem msV_locallyIntegrable {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u) (hk : 1 ≤ k) (hn : 0 < n) :
    ∀ t, LocallyIntegrable (msV hu t) volume := by
  have huLI : LocallyIntegrable u volume := by
    have hi : ([⟨0, hn⟩] : MultiIndex n).length ≤ k := by simpa using hk
    obtain ⟨h, hh, hder⟩ := msV_spec_cons hu (i := ⟨0, hn⟩) (t := ([] : MultiIndex n)) hi
    have hhu : h = u := hh
    rw [hhu] at hder
    exact hder.1
  intro t
  by_cases ht : t.length ≤ k
  · rcases t with _ | ⟨i, t'⟩
    · rw [msV_spec_nil hu]; exact huLI
    · obtain ⟨h, hh, hder⟩ := msV_spec_cons hu (i := i) (t := t') ht
      exact hder.2.1
  · rw [msV, dif_neg ht]
    exact locallyIntegrable_zero

theorem msV_chain {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u) {t : MultiIndex n} {i : Fin n}
    (ht : (i :: t).length ≤ k) :
    HasWeakDeriv (msV hu t) (msV hu (i :: t)) i := by
  obtain ⟨h, hh, hder⟩ := msV_spec_cons hu (i := i) (t := t) ht
  have htk : t.length ≤ k := by simp only [List.length_cons] at ht; omega
  have hae : h =ᵐ[volume] msV hu t := HasWeakDerivMulti.ae_eq hh (msV_spec hu htk)
  exact hder.congr hae (Filter.EventuallyEq.refl _ _)

/-- 逐项逼近的开集族：W_0 = Ω，W_j = Ω \ msExh Ω (j-2)（j ≥ 1）。 -/
noncomputable def msW (Ω : Set (EuclideanSpace ℝ (Fin n))) (j : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  if j = 0 then Ω else Ω \ msExh Ω (j - 2)

theorem msW_isOpen {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (j : ℕ) :
    IsOpen (msW Ω j) := by
  rw [msW]
  split_ifs
  · exact hΩo
  · exact hΩo.sdiff (msExh_isCompact Ω (j - 2)).isClosed

/-- 加强版截断序列：额外给出 ζ_k = 1 的开集 V_k ⊇ K_k。 -/
theorem ms_exists_cutoff' {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) :
    ∃ (V : ℕ → Set (EuclideanSpace ℝ (Fin n))) (ζ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ k, IsOpen (V k)) ∧ (∀ k, msExh Ω k ⊆ V k) ∧
      (∀ k, ContDiff ℝ (↑(⊤ : ℕ∞)) (ζ k)) ∧ (∀ k, HasCompactSupport (ζ k)) ∧
      (∀ k, tsupport (ζ k) ⊆ Ω) ∧ (∀ k x, 0 ≤ ζ k x) ∧ (∀ k x, ζ k x ≤ 1) ∧
      (∀ k x, x ∈ V k → ζ k x = 1) := by
  classical
  choose V hVo hKV _hclV ζ hζd hζc hζt hζ0 hζ1 hζone using fun k =>
    exists_smoothPartitionOfUnity_compact hΩo (msExh_isCompact Ω k) (msExh_subset hΩo k)
  exact ⟨V, ζ, hVo, hKV, hζd, hζc, hζt, hζ0, hζ1, hζone⟩

theorem msEta_subset_msW' {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {V : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ζ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hVopen : ∀ k, IsOpen (V k)) (hKV : ∀ k, msExh Ω k ⊆ V k)
    (hζt : ∀ k, tsupport (ζ k) ⊆ Ω)
    (hζone : ∀ k x, x ∈ V k → ζ k x = 1) (j : ℕ) :
    tsupport (msEta ζ j) ⊆ msW Ω j := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [msW, if_pos rfl]
    exact msEta_tsupport_subset hζt 0
  · rw [msW, if_neg (Nat.pos_iff_ne_zero.mp hj)]
    have hj1 : 1 ≤ j := hj
    have hvan : ∀ x ∈ V j ∩ V (j - 1), msEta ζ j x = 0 := by
      intro x hx
      have h1 : ζ j x = 1 := hζone j x hx.1
      have h2 : ζ (j - 1) x = 1 := hζone (j - 1) x hx.2
      simp only [msEta]
      rw [if_neg (Nat.pos_iff_ne_zero.mp hj), h1, h2, sub_self]
    have hsub : msExh Ω (j - 2) ⊆ V j ∩ V (j - 1) := by
      have h1 : msExh Ω (j - 2) ⊆ msExh Ω j := msExh_mono Ω (Nat.sub_le j 2)
      have h2 : msExh Ω (j - 2) ⊆ msExh Ω (j - 1) :=
        msExh_mono Ω (Nat.sub_le_sub_left (by norm_num : 1 ≤ 2) j)
      exact Set.subset_inter (h1.trans (hKV j)) (h2.trans (hKV (j - 1)))
    intro x hx
    refine ⟨msEta_tsupport_subset hζt j hx, ?_⟩
    intro hxK
    have hxint : x ∈ V j ∩ V (j - 1) := hsub hxK
    have hsupp : Function.support (msEta ζ j) ⊆ (V j ∩ V (j - 1))ᶜ := by
      intro y hy hmem
      exact hy (hvan y hmem)
    have hcl : tsupport (msEta ζ j) ⊆ (V j ∩ V (j - 1))ᶜ :=
      closure_minimal hsupp ((hVopen j).inter (hVopen (j - 1))).isClosed_compl
    exact (hcl hx) hxint
open scoped Convolution

/-- 弱导数的局部性（开集版本）：若 u 在开集 O 上 a.e. 为零，
则其弱导数在 O 上 a.e. 为零。

证明与 SobolevInequality.lean 中的版本相同（磨光核 + 变分法基本引理），
结论取 olume.restrict O。本文件不能 import SobolevInequality（会成环），故就地重建。 -/
theorem ms_hasWeakDeriv_ae_eq_zero_on_open {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    (hu : u =ᵐ[volume.restrict O] 0) : g =ᵐ[volume.restrict O] 0 := by
  classical
  have hzero : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
      HasCompactSupport φ → tsupport φ ⊆ O → ∫ x, g x * φ x = 0 := by
    intro φ hφ hc hsupp
    have h1 := h.integral_eq_neg hφ hc
    have h2 : ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
      have hEO : (fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
          =ᵐ[volume.restrict O] 0 := by
        filter_upwards [hu] with x hx
        show u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0
        rw [hx]
        simp
      have hEOc : (fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
          =ᵐ[volume.restrict Oᶜ] 0 := by
        filter_upwards [ae_restrict_mem hO.measurableSet.compl] with x hx
        show u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0
        have hxt : x ∉ tsupport φ := fun hcon => hx (hsupp hcon)
        have hnb : φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxt] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hfd : fderiv ℝ φ x = 0 := by simpa using hnb.fderiv_eq
        rw [hfd]
        simp
      have hE : (fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) =ᵐ[volume] 0 :=
        ae_of_ae_restrict_of_ae_restrict_compl O hEO hEOc
      exact integral_eq_zero_of_ae hE
    linarith
  let η : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := fun m =>
    ContDiffBump.mk (1 / (2 * ((m : ℝ) + 1))) (1 / ((m : ℝ) + 1)) (by positivity) (by
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      field_simp
      linarith)
  have hout : Filter.Tendsto (fun m => (η m).rOut) Filter.atTop (𝓝 0) := by
    simpa [η] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hratio : ∀ᶠ m in Filter.atTop, (η m).rOut ≤ 2 * (η m).rIn := by
    filter_upwards with m
    simp only [η]
    field_simp
    linarith
  have hconv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := volume) (φ := η) (l := Filter.atTop) (K := 2) hout hratio h.2.1
  have hconv' : ∀ᵐ x ∂(volume.restrict O),
      Filter.Tendsto (fun m => ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
        Filter.atTop (𝓝 (g x)) :=
    ae_mono Measure.restrict_le_self hconv
  filter_upwards [hconv', ae_restrict_mem hO.measurableSet] with x hx hxO
  obtain ⟨ρ, hρ, hρO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hxO)
  have hev : ∀ᶠ m in Filter.atTop, (η m).rOut < ρ :=
    hout.eventually (Iio_mem_nhds hρ)
  have hzero_conv : ∀ᶠ m in Filter.atTop,
      ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x = 0 := by
    filter_upwards [hev] with m hm
    have hφs : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => (η m).normed volume (x - y)) :=
      (ContDiffBump.contDiff_normed (μ := volume) (η m)).comp (contDiff_const.sub contDiff_id)
    have hφc : HasCompactSupport (fun y => (η m).normed volume (x - y)) :=
      HasCompactSupport.comp_homeomorph (ContDiffBump.hasCompactSupport_normed (μ := volume) (η m))
        ((Homeomorph.neg _).trans (Homeomorph.addLeft x))
    have hφsupp : tsupport (fun y => (η m).normed volume (x - y)) ⊆ O := by
      have hsupp_sub : Function.support (fun y => (η m).normed volume (x - y))
          ⊆ Metric.ball x (η m).rOut := by
        intro y hy
        have hy0 : x - y ∈ Function.support ((η m).normed volume) := hy
        rw [ContDiffBump.support_normed_eq] at hy0
        rw [Metric.mem_ball, dist_zero_right, norm_sub_rev] at hy0
        simpa [Metric.mem_ball, dist_eq_norm] using hy0
      have hsub : tsupport (fun y => (η m).normed volume (x - y))
          ⊆ Metric.closedBall x (η m).rOut :=
        (Metric.isClosed_closedBall).closure_subset_iff.mpr
          (hsupp_sub.trans Metric.ball_subset_closedBall)
      exact hsub.trans ((Metric.closedBall_subset_ball hm).trans hρO)
    have h0 := hzero (fun y => (η m).normed volume (x - y)) hφs hφc hφsupp
    rw [convolution_lsmul]
    simp only [smul_eq_mul]
    rw [← integral_sub_left_eq_self (fun z => (η m).normed volume z * g (x - z)) volume x]
    simp only [sub_sub_cancel]
    rw [show (fun t => (η m).normed volume (x - t) * g t)
        = fun t => g t * (η m).normed volume (x - t) from by funext t; ring]
    exact h0
  have hlim : Filter.Tendsto
      (fun m => ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
      Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero_conv.mono fun m hm => hm.symm)
  exact tendsto_nhds_unique hx hlim
/-- **级数的弱导数就是 msV**：`Σ_j leib η_j V α` 在 `Ω` 上 a.e. 等于 `msV hu α`。

## 与上一版的关键差别（修正）

上一版要求 `{tsupport η_j}` 在**每个紧集**上最终为空（`hfin`），并据此用
`ms_hasWeakDeriv_tsum` 交换级数与弱导数。该假设对本构造**为假**：望远镜构造中
`Σ_j η_j = 1` 必须在整个 `Ω` 上成立，故靠近 `∂Ω` 时 `η_j` 永远不为零，
`tsupport η_j` 在 `∂Ω` 上**不**局部有限，触到 `∂Ω` 的紧集 `K` 上「`j` 充分大时
`η_j ≡ 0`」不成立。

修正办法：**只在 `Ω` 内部的开集上做归纳**。取 `O_m := interior (msExh Ω m)`
（开、递增、`⋃_m O_m = Ω`）。`η_j` 在 `msExh Ω (j-1)` 上恒为零，而
`O_m ⊆ msExh Ω m ⊆ msExh Ω (j-1)`（`j ≥ m+1`），故在 `O_m` 上只有前 `m+1` 项，
级数在 `O_m` 上退化为**有限和**（`hlocal`）。有限和的弱导数由
`hasWeakDeriv_finset_sum` 与 `hasWeakDeriv_leib` 给出（全局 `HasWeakDeriv`，
其中涉及的函数都是整体局部可积的），再配上已有的弱导数局部性
`ms_hasWeakDeriv_ae_eq_zero_on_open` 完成归纳。最后用
`⋃_m O_m = Ω` 与 `MeasureTheory.ae_all_iff` 把各个 `O_m` 上的 a.e. 等式拼起来。 -/
theorem ms_tsum_leib_ae_eq {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u) (hk : 1 ≤ k) (hn : 0 < n)
    (hΩo : IsOpen Ω) {η : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hηcd : ∀ j, ContDiff ℝ (↑(⊤ : ℕ∞)) (η j))
    (hηc : ∀ j, HasCompactSupport (η j))
    (hvan : ∀ m, ∀ x ∈ interior (msExh Ω m), ∀ j ≥ m + 1, x ∉ tsupport (η j))
    (hsum : ∀ m, ∀ x ∈ interior (msExh Ω m),
      ∑ j ∈ Finset.range (m + 1), η j x = 1)
    {α : MultiIndex n} (hα : α.length ≤ k) :
    (fun x => ∑' j, leib (η j) (msV hu) α x) =ᵐ[volume.restrict Ω] msV hu α := by
  classical
  have hVLI : ∀ t, LocallyIntegrable (msV hu t) volume := msV_locallyIntegrable hu hk hn
  have hVchain : ∀ (t : MultiIndex n) (i : Fin n), (i :: t).length ≤ k →
      HasWeakDeriv (msV hu t) (msV hu (i :: t)) i := fun t i ht => msV_chain hu ht
  -- 在 `O_m` 上级数退化为有限和（逐点）
  have hlocal : ∀ (β : MultiIndex n) (m : ℕ), ∀ x ∈ interior (msExh Ω m),
      (∑' j, leib (η j) (msV hu) β x)
        = ∑ j ∈ Finset.range (m + 1), leib (η j) (msV hu) β x := by
    intro β m x hx
    refine tsum_eq_sum (s := Finset.range (m + 1)) ?_
    intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    refine image_eq_zero_of_notMem_tsupport (fun hcon => ?_)
    exact hvan m x hx j hj ((tsupport_leib_subset (w := η j) (V := msV hu) β) hcon)
  -- 有限和在每个 `O_m` 上等于 `msV hu β`（a.e.）
  have hfin_eq : ∀ (m : ℕ) (β : MultiIndex n), β.length ≤ k →
      (fun x => ∑ j ∈ Finset.range (m + 1), leib (η j) (msV hu) β x)
        =ᵐ[volume.restrict (interior (msExh Ω m))] msV hu β := by
    intro m β
    induction β with
    | nil =>
        intro _
        rw [Filter.EventuallyEq, ae_restrict_iff' isOpen_interior.measurableSet]
        filter_upwards with x hx
        have hpt : ∀ j, leib (η j) (msV hu) ([] : MultiIndex n) x
            = η j x * msV hu ([] : MultiIndex n) x := fun j => by rw [leib_nil]
        show ∑ j ∈ Finset.range (m + 1), leib (η j) (msV hu) [] x = msV hu [] x
        rw [Finset.sum_congr rfl (fun j _ => hpt j), ← Finset.sum_mul, hsum m x hx, one_mul,
          msV_spec_nil hu]
    | cons i β' ih =>
        intro hβ
        have hβ' : β'.length ≤ k := by simp only [List.length_cons] at hβ; omega
        have hIH := ih hβ'
        have hderU : HasWeakDeriv
            (fun x => ∑ j ∈ Finset.range (m + 1), leib (η j) (msV hu) β' x)
            (fun x => ∑ j ∈ Finset.range (m + 1), leib (η j) (msV hu) (i :: β') x) i :=
          hasWeakDeriv_finset_sum (Finset.range (m + 1)) (fun j _ =>
            hasWeakDeriv_leib (hηcd j) (hηc j) hVLI i (fun t => hVchain t i) β'
              (by simp only [List.length_cons] at hβ; omega))
        have hderV : HasWeakDeriv (msV hu β') (msV hu (i :: β')) i := msV_chain hu hβ
        have hdiff := hderU.sub hderV
        have hzero : (fun x => (∑ j ∈ Finset.range (m + 1), leib (η j) (msV hu) β' x)
            - msV hu β' x) =ᵐ[volume.restrict (interior (msExh Ω m))] 0 := by
          filter_upwards [hIH] with x hx
          simpa using sub_eq_zero.mpr hx
        have hres := ms_hasWeakDeriv_ae_eq_zero_on_open (O := interior (msExh Ω m))
          hdiff isOpen_interior hzero
        rw [Filter.EventuallyEq, ae_restrict_iff' isOpen_interior.measurableSet] at hres ⊢
        filter_upwards [hres] with x hx hxO
        have h2 : (∑ j ∈ Finset.range (m + 1), leib (η j) (msV hu) (i :: β') x)
            - msV hu (i :: β') x = 0 := hx hxO
        linarith
  -- 每个 `O_m` 上成立
  have hkey : ∀ m, (fun x => ∑' j, leib (η j) (msV hu) α x)
      =ᵐ[volume.restrict (interior (msExh Ω m))] msV hu α := by
    intro m
    have h1 := hfin_eq m α hα
    rw [Filter.EventuallyEq] at h1 ⊢
    rw [ae_restrict_iff' isOpen_interior.measurableSet] at h1 ⊢
    filter_upwards [h1] with x hx hxO
    rw [hlocal α m x hxO]
    exact hx hxO
  -- 拼起来：`⋃_m interior (msExh Ω m) = Ω`
  have hnull : ∀ m, ∀ᵐ x ∂volume, x ∈ interior (msExh Ω m) →
      (∑' j, leib (η j) (msV hu) α x) = msV hu α x := by
    intro m
    have h := hkey m
    rwa [Filter.EventuallyEq, ae_restrict_iff' isOpen_interior.measurableSet] at h
  have hall : ∀ᵐ x ∂volume, ∀ m, (x ∈ interior (msExh Ω m) →
      (∑' j, leib (η j) (msV hu) α x) = msV hu α x) :=
    MeasureTheory.ae_all_iff.mpr hnull
  rw [Filter.EventuallyEq, ae_restrict_iff' hΩo.measurableSet]
  filter_upwards [hall] with x hx hxΩ
  obtain ⟨m, hm⟩ := msExh_mem_interior hΩo hxΩ
  exact hx m hm

/-! ## 望远镜截断在 `Ω` 内部的消失性 -/

/-- `η_j` 在 `interior (msExh Ω m)` 上、当 `j ≥ m+1` 时在 `tsupport` 意义下消失。 -/
theorem msEta_van {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ζ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hζ : ∀ k x, x ∈ msExh Ω k → ζ k x = 1) :
    ∀ m, ∀ x ∈ interior (msExh Ω m), ∀ j ≥ m + 1, x ∉ tsupport (msEta ζ j) := by
  intro m x hx j hj
  have hxK : x ∈ interior (msExh Ω (j - 1)) :=
    interior_mono (msExh_mono Ω (by omega)) hx
  have hjeq : j = (j - 1) + 1 := by omega
  rw [hjeq]
  have hsupp : Function.support (msEta ζ ((j - 1) + 1)) ⊆ (msExh Ω (j - 1))ᶜ := by
    intro y hy
    by_contra hc
    exact hy (msEta_vanish hζ (j - 1) (by simpa using hc))
  have hcl : tsupport (msEta ζ ((j - 1) + 1)) ⊆ (interior (msExh Ω (j - 1)))ᶜ := by
    calc tsupport (msEta ζ ((j - 1) + 1))
        = closure (Function.support (msEta ζ ((j - 1) + 1))) := rfl
      _ ⊆ closure ((msExh Ω (j - 1))ᶜ) := closure_mono hsupp
      _ = (interior (msExh Ω (j - 1)))ᶜ := closure_compl
  exact fun hmem => (hcl hmem) hxK

/-- 望远镜和：在 `interior (msExh Ω m)` 上前 `m+1` 项之和为 `1`。 -/
theorem msEta_sum_one {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {V : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ζ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hKV : ∀ k, msExh Ω k ⊆ V k) (hζone : ∀ k x, x ∈ V k → ζ k x = 1) :
    ∀ m, ∀ x ∈ interior (msExh Ω m), ∑ j ∈ Finset.range (m + 1), msEta ζ j x = 1 := by
  intro m x hx
  rw [msEta_sum_range]
  exact hζone m x (hKV m (interior_subset hx))

/-- 弱导数系统 `msV hu` 的每一项都在 `L^p(Ω)` 中（`t.length > k` 时它定义为 `0`）。 -/
theorem msV_mem' {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u) (t : MultiIndex n) :
    MemLp (msV hu t) p (volume.restrict Ω) := by
  by_cases ht : t.length ≤ k
  · exact msV_mem hu ht
  · rw [msV, dif_neg ht]
    exact MemLp.zero

/-! ## 逐项逼近（Meyers–Serrin 第 2 步） -/

/-- **逐项逼近**：对 `η ∈ C_c^∞(Ω)`（`tsupport η ⊆ W`，`W` 开）与任意 `δ > 0`，
存在**单个**试验函数 `φ ∈ C_c^∞(Ω)`（`tsupport φ ⊆ W`），使对**所有** `|α| ≤ k`
同时有
`‖D^α φ - leib η V α‖_{L^p(Ω)} ≤ δ`，
其中 `V = msV hu` 是 `u` 的弱导数系统。

做法：先对 `η·u` 用支撑控制版的 `C_c^∞` 逼近引理得到一列 `uₘ`，每列对单个 `α`
最终满足 `‖D^α uₘ - D^α(η u)‖ < δ`；再用「有限多个 `∀ᶠ` 的交」在有限集
`MultiIndex.listsUpTo k` 上取公共的 `m`，并用弱导数的 a.e. 唯一性
（`HasWeakDerivMulti.ae_eq`）把 `D^α(η u)` 换回 `leib η V α`。 -/
theorem ms_exists_phi {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hWo : IsOpen W)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u)
    (hVLI : ∀ t, LocallyIntegrable (msV hu t) volume)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hηcd : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
    (hηc : HasCompactSupport η) (hηsub : tsupport η ⊆ Ω) (hW : tsupport η ⊆ W)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, TestFunction Ω φ ∧ tsupport φ ⊆ W ∧
      ∀ α : MultiIndex n, α.length ≤ k →
        eLpNorm (fun x => iterDeriv φ α x - leib η (msV hu) α x) p (volume.restrict Ω)
          ≤ ENNReal.ofReal δ := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun x => η x * u x with hF
  have hcomp : HasCompactSupport F := hηc.mul_right
  have hsub : tsupport F ⊆ Ω := (tsupport_mul_subset_left).trans hηsub
  have hWsub : tsupport F ⊆ W := (tsupport_mul_subset_left).trans hW
  have huLI : LocallyIntegrable u volume := by
    rw [← msV_spec_nil hu]
    exact hVLI []
  have hLI : LocallyIntegrable F volume :=
    locallyIntegrable_mul_of_hasCompactSupport hηcd.continuous hηc huLI
  have hder : ∀ α : MultiIndex n, α.length ≤ k →
      HasWeakDerivMulti F α (leib η (msV hu) α) :=
    fun α hα => hasWeakDerivMulti_leib hηcd hηc hVLI (fun t i ht => msV_chain hu ht)
      (msV_spec_nil hu) α hα
  have hmemLp : ∀ α : MultiIndex n, α.length ≤ k → MemLp (leib η (msV hu) α) p volume :=
    fun α _ => ms_memLp_leib hΩo hp0 hηcd hηc hηsub (fun t => msV_mem' hu t) α
  have hu' : MemWkpOn p k Ω F := fun α hα =>
    ⟨leib η (msV hu) α, hder α hα, (hmemLp α hα).mono_measure Measure.restrict_le_self⟩
  have hMem : ∀ (α : MultiIndex n), α.length ≤ k → ∀ g,
      HasWeakDerivMulti F α g → MemLp g p volume := by
    intro α hα g hg
    have hae : g =ᵐ[volume] leib η (msV hu) α := HasWeakDerivMulti.ae_eq hg (hder α hα)
    exact MemLp.ae_eq hae.symm (hmemLp α hα)
  obtain ⟨uₘ, hTest, hTsupp, hconv⟩ :=
    exists_testFunction_approx_of_hasCompactSupport_subset hp1 hp hΩo hWo hcomp hsub hWsub
      hLI hu' hMem
  -- 把 `D^α(η u)` 换回 `leib η V α`
  have hconvQ : ∀ α : MultiIndex n, α.length ≤ k →
      Filter.Tendsto
        (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - leib η (msV hu) α x) p
          (volume.restrict Ω)) Filter.atTop (nhds 0) := by
    intro α hα
    obtain ⟨g, hg, ht⟩ := hconv α hα
    refine ht.congr' (Filter.Eventually.of_forall fun m => ?_)
    refine MeasureTheory.eLpNorm_congr_ae ?_
    have hae : g =ᵐ[volume] leib η (msV hu) α := HasWeakDerivMulti.ae_eq hg (hder α hα)
    filter_upwards [ae_mono Measure.restrict_le_self hae] with x hx
    rw [hx]
  -- 在有限集上取公共的 `m`
  have hev : ∀ᶠ m in Filter.atTop, ∀ α ∈ listsUpTo (n := n) k,
      eLpNorm (fun x => iterDeriv (uₘ m) α x - leib η (msV hu) α x) p
        (volume.restrict Ω) ≤ ENNReal.ofReal δ := by
    refine (eventually_all_finset (listsUpTo (n := n) k)).mpr (fun α hα => ?_)
    have hαk : α.length ≤ k := mem_listsUpTo.mp hα
    exact (ENNReal.tendsto_nhds_zero.mp (hconvQ α hαk)) (ENNReal.ofReal δ)
      (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨m, hm⟩ := hev.exists
  exact ⟨uₘ m, hTest m, hTsupp m,
    fun α hα => hm α (mem_listsUpTo.mpr hα)⟩

/-! ## 局部有限级数的光滑性与逐点导数（Meyers–Serrin 第 3 步）

`msW Ω j = Ω \ msExh Ω (j-2)` 是**递减**的开集族，且对每个 `x ∈ Ω` 有
`x ∈ interior (msExh Ω m) ⊆ msExh Ω (j-2)`（`j` 充分大），故 `x ∉ msW Ω j`。
于是 `{msW Ω j}` 在 `Ω` 内**局部有限**：每个 `x ∈ Ω` 有一个邻域只与
有限多个 `msW Ω j` 相交。这就是「望远镜构造的级数 `Σ_j φ_j` 在 `Ω` 上光滑」的依据。
-/

/-- 在 `Ω` 内，`{msW Ω j}` 是局部有限的：每个点有一个开邻域，使 `j ≥ M` 时
`φ j` 在整个邻域上为 `0`（只要 `tsupport (φ j) ⊆ msW Ω j`）。 -/
theorem ms_exists_open_of_tsupport_msW {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφs : ∀ j, tsupport (φ j) ⊆ msW Ω j) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ∃ (M : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ j ≥ M, φ j y = 0 := by
  obtain ⟨m, hm⟩ := msExh_mem_interior hΩo hx
  refine ⟨m + 3, interior (msExh Ω m), isOpen_interior, hm, fun y hy j hj => ?_⟩
  by_contra hne
  have hyK : y ∈ msExh Ω (j - 2) := msExh_mono Ω (by omega) (interior_subset hy)
  have hmem : y ∈ msW Ω j :=
    hφs j (subset_tsupport _ (Function.mem_support.mpr hne))
  rw [msW, if_neg (by omega : ¬ (j = 0))] at hmem
  exact hmem.2 hyK

/-- 在 `Ω` 内，级数 `Σ_j φ j` 在每个点的一个邻域上等于**有限和**。 -/
theorem ms_tsum_eq_finset_sum_of_tsupport_msW {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) {φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφs : ∀ j, tsupport (φ j) ⊆ msW Ω j) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω) :
    ∃ (M : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, (∑' j, φ j y) = ∑ j ∈ Finset.range M, φ j y := by
  obtain ⟨M, U, hUo, hxU, hU⟩ := ms_exists_open_of_tsupport_msW hΩo hφs hx
  exact ⟨M, U, hUo, hxU, fun y hy =>
    tsum_eq_sum (fun j hj => hU y hy j (by simpa using hj))⟩

/-- **局部有限级数在 `Ω` 上光滑**（Meyers–Serrin 第 3 步）。 -/
theorem ms_contDiffOn_tsum {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ∀ j, ContDiff ℝ (↑(⊤ : ℕ∞)) (φ j))
    (hφs : ∀ j, tsupport (φ j) ⊆ msW Ω j) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun y => ∑' j, φ j y) Ω := by
  intro x hx
  obtain ⟨M, U, hUo, hxU, hU⟩ := ms_tsum_eq_finset_sum_of_tsupport_msW hΩo hφs x hx
  have heq : (fun y => ∑' j, φ j y) =ᶠ[𝓝 x]
      (fun y => ∑ j ∈ Finset.range M, φ j y) :=
    Filter.mem_of_superset (hUo.mem_nhds hxU) hU
  have hcont : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun y => ∑ j ∈ Finset.range M, φ j y) :=
    ContDiff.sum (fun j _ => hφ j)
  exact (hcont.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq
    (heq.filter_mono nhdsWithin_le_nhds) heq.self_of_nhds

/-- **局部有限级数的逐点导数公式**（Meyers–Serrin 第 3 步）。

对 `x ∈ Ω`：`iterDeriv (Σ_j φ j) α x = Σ'_j iterDeriv (φ j) α x`。 -/
theorem ms_iterDeriv_tsum {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ∀ j, ContDiff ℝ (↑(⊤ : ℕ∞)) (φ j))
    (hφs : ∀ j, tsupport (φ j) ⊆ msW Ω j)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (α : MultiIndex n) :
    iterDeriv (fun y => ∑' j, φ j y) α x = ∑' j, iterDeriv (φ j) α x := by
  obtain ⟨M, U, hUo, hxU, hU⟩ := ms_exists_open_of_tsupport_msW hΩo hφs hx
  have hUx : U ∈ 𝓝 x := hUo.mem_nhds hxU
  -- 级数在 `U` 上等于有限和
  have heq : (fun y => ∑' j, φ j y) =ᶠ[𝓝 x]
      (fun y => ∑ j ∈ Finset.range M, φ j y) :=
    Filter.mem_of_superset hUx fun y hy =>
      tsum_eq_sum (fun j hj => hU y hy j (by simpa using hj))
  rw [ms_iterDeriv_congr heq α,
    ms_iterDeriv_finset_sum (Finset.range M) (fun j _ => hφ j) α]
  refine (tsum_eq_sum (s := Finset.range M) ?_).symm
  intro j hj
  have hjM : M ≤ j := by simpa using hj
  have hz : φ j =ᶠ[𝓝 x] (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
    filter_upwards [hUx] with y hy
    exact hU y hy j hjM
  have h2 : iterDeriv (φ j) α =ᶠ[𝓝 x] (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
    have h3 := ms_iterDeriv_eventuallyEq hz α
    rwa [ms_iterDeriv_zero] at h3
  exact h2.eq_of_nhds

/-! ## Meyers–Serrin 逼近定理的收尾（第 4 步 Fatou、第 5 步退化情形、组装） -/

/-- **`eLpNorm` 对可数级数的次可加性**（Fatou 型）：若 `Σ_j ‖g_j‖_{L^p}` 有限，则
`‖Σ_j g_j‖_{L^p} ≤ Σ_j ‖g_j‖_{L^p}`。 -/
theorem ms_eLpNorm_tsum_le {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {g : ℕ → α → ℝ}
    (hAE : ∀ j, AEStronglyMeasurable (g j) μ)
    (hsum : (∑' j, eLpNorm (g j) p μ) ≠ ∞) :
    eLpNorm (fun x => ∑' j, g j x) p μ ≤ ∑' j, eLpNorm (g j) p μ := by
  have hsumm : ∀ᵐ x ∂μ, Summable (fun j => ‖g j x‖) :=
    summable_norm_of_tsum_eLpNorm_ne_top hp1 hsum
  have hlim : ∀ᵐ x ∂μ,
      Tendsto (fun k => (∑ j ∈ Finset.range k, g j) x) atTop (𝓝 (∑' j, g j x)) := by
    filter_upwards [hsumm] with x hx
    have h := (Summable.of_norm hx).hasSum.tendsto_sum_nat
    simpa only [Finset.sum_apply] using h
  have hfin : ∀ k, AEStronglyMeasurable (∑ j ∈ Finset.range k, g j) μ :=
    fun k => Finset.aestronglyMeasurable_sum _ (fun j _ => hAE j)
  have hlimAE : AEStronglyMeasurable (fun x => ∑' j, g j x) μ :=
    (AEMeasurable.tsum
      (fun j => aestronglyMeasurable_iff_aemeasurable.mp (hAE j))).aestronglyMeasurable
  refine Lp.eLpNorm_le_of_ae_tendsto (C := ∑' j, eLpNorm (g j) p μ)
    (f := fun k => ∑ j ∈ Finset.range k, g j) (g := fun x => ∑' j, g j x) ?_ hfin hlimAE hlim
  exact Eventually.of_forall fun k =>
    (eLpNorm_sum_le (f := g) (s := Finset.range k) hp1).trans (sum_le_tsum (Finset.range k))

/-- 若函数在 `x` 的一个邻域上恒为零，则它的任意阶 `iterDeriv` 在 `x` 处为零。 -/
theorem ms_iterDeriv_eq_zero_of_eventuallyEq_zero
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : f =ᶠ[𝓝 x] 0) (is : MultiIndex n) : iterDeriv f is x = 0 := by
  rw [ms_iterDeriv_congr h is, ms_iterDeriv_zero]
  rfl

/-- 若截断函数在 `x` 的一个邻域上恒为零，则 Leibniz 和在 `x` 处为零。 -/
theorem ms_leib_eq_zero_of_eventuallyEq_zero
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : w =ᶠ[𝓝 x] 0) (is : MultiIndex n) :
    leib w V is x = 0 := by
  simp only [leib]
  refine Finset.sum_eq_zero (fun σ _ => ?_)
  rw [ms_iterDeriv_congr h (subIdx is σ), ms_iterDeriv_zero]
  simp

/-- `msW Ω j ⊆ Ω`。 -/
theorem msW_subset {Ω : Set (EuclideanSpace ℝ (Fin n))} (j : ℕ) : msW Ω j ⊆ Ω := by
  rw [msW]
  split_ifs
  · exact subset_rfl
  · exact Set.sdiff_subset

/-- **Meyers–Serrin 望远镜级数（单步）**：`k ≥ 1`、`n ≥ 1` 时，对任意 `δ > 0`
存在 `v := Σ_j φ_j`，它在 `Ω` 上光滑、各阶导数在 `L^p(Ω)` 中，且
`‖D^α v − D^α u‖_{L^p(Ω)} ≤ δ`（`|α| ≤ k`）。 -/
theorem ms_exists_tsum_approx {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    (hk : 1 ≤ k) (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u)
    {η : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hηcd : ∀ j, ContDiff ℝ (↑(⊤ : ℕ∞)) (η j))
    (hηc : ∀ j, HasCompactSupport (η j))
    (hηsub : ∀ j, tsupport (η j) ⊆ msW Ω j)
    (hvan : ∀ m, ∀ x ∈ interior (msExh Ω m), ∀ j ≥ m + 1, x ∉ tsupport (η j))
    (hsum : ∀ m, ∀ x ∈ interior (msExh Ω m), ∑ j ∈ Finset.range (m + 1), η j x = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ (↑(⊤ : ℕ∞)) v Ω ∧
      (∀ α : MultiIndex n, α.length ≤ k → MemLp (iterDeriv v α) p (volume.restrict Ω)) ∧
      ∀ α : MultiIndex n, α.length ≤ k →
        eLpNorm (fun x => iterDeriv v α x - msV hu α x) p (volume.restrict Ω)
          ≤ ENNReal.ofReal δ := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hVLI : ∀ t, LocallyIntegrable (msV hu t) volume := msV_locallyIntegrable hu hk hn
  have hVmem : ∀ t, MemLp (msV hu t) p (volume.restrict Ω) := fun t => msV_mem' hu t
  have hex : ∀ j : ℕ, ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      TestFunction Ω φ ∧ tsupport φ ⊆ msW Ω j ∧
      ∀ α : MultiIndex n, α.length ≤ k →
        eLpNorm (fun x => iterDeriv φ α x - leib (η j) (msV hu) α x) p (volume.restrict Ω)
          ≤ ENNReal.ofReal (δ / (2:ℝ) ^ (j + 1)) := by
    intro j
    exact ms_exists_phi hp1 hp hΩo (msW_isOpen hΩo j) hu hVLI (hηcd j) (hηc j)
      ((hηsub j).trans (msW_subset j)) (hηsub j) (div_pos hδ (pow_pos (by norm_num) _))
  choose φ hφ using hex
  have hφcd : ∀ j, ContDiff ℝ (↑(⊤ : ℕ∞)) (φ j) := fun j => (hφ j).1.1
  have hφs : ∀ j, tsupport (φ j) ⊆ msW Ω j := fun j => (hφ j).2.1
  have hφb : ∀ j, ∀ α : MultiIndex n, α.length ≤ k →
      eLpNorm (fun x => iterDeriv (φ j) α x - leib (η j) (msV hu) α x) p (volume.restrict Ω)
        ≤ ENNReal.ofReal (δ / (2:ℝ) ^ (j + 1)) := fun j => (hφ j).2.2
  have hterm : ∀ j : ℕ, δ / (2:ℝ) ^ (j + 1) = (δ / 2) * ((1 / 2 : ℝ) ^ j) := by
    intro j
    have h2 : (2:ℝ) ^ (j + 1) = 2 * (2:ℝ) ^ j := by rw [pow_succ]; ring
    rw [h2, div_eq_mul_inv, div_eq_mul_inv, show ((1:ℝ)/2) = (2:ℝ)⁻¹ by norm_num, inv_pow,
      mul_inv]
    ring
  have hsummable : Summable fun j : ℕ => δ / (2:ℝ) ^ (j + 1) := by
    simp_rw [hterm]
    exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)).mul_left (δ / 2)
  have hgeoR : (∑' j : ℕ, δ / (2:ℝ) ^ (j + 1)) = δ := by
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)]
    ring
  have hgeo : (∑' j : ℕ, ENNReal.ofReal (δ / (2:ℝ) ^ (j + 1))) = ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsummable, hgeoR]
  have hkey : ∀ α : MultiIndex n, α.length ≤ k →
      MemLp (iterDeriv (fun y => ∑' j, φ j y) α) p (volume.restrict Ω) ∧
      eLpNorm (fun x => iterDeriv (fun y => ∑' j, φ j y) α x - msV hu α x) p
        (volume.restrict Ω) ≤ ENNReal.ofReal δ := by
    intro α hα
    -- 逐点最终为零
    have hvan_a : ∀ x ∈ Ω, ∃ M, ∀ j ≥ M, iterDeriv (φ j) α x = 0 := by
      intro x hx
      obtain ⟨M, U, hUo, hxU, hU⟩ := ms_exists_open_of_tsupport_msW hΩo hφs hx
      exact ⟨M, fun j hj => ms_iterDeriv_eq_zero_of_eventuallyEq_zero
        (Filter.mem_of_superset (hUo.mem_nhds hxU) (fun y hy => hU y hy j hj)) α⟩
    have hvan_b : ∀ x ∈ Ω, ∃ M, ∀ j ≥ M, leib (η j) (msV hu) α x = 0 := by
      intro x hx
      obtain ⟨m, hm⟩ := msExh_mem_interior hΩo hx
      refine ⟨m + 1, fun j hj => ms_leib_eq_zero_of_eventuallyEq_zero ?_ α⟩
      filter_upwards [(isClosed_tsupport (η j)).isOpen_compl.mem_nhds (hvan m x hm j hj)]
        with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    -- a.e. 等式
    have hVae : (fun x => ∑' j, leib (η j) (msV hu) α x) =ᵐ[volume.restrict Ω] msV hu α :=
      ms_tsum_leib_ae_eq hu hk hn hΩo hηcd hηc hvan hsum hα
    have hae : (fun x => iterDeriv (fun y => ∑' j, φ j y) α x - msV hu α x)
        =ᵐ[volume.restrict Ω]
        fun x => ∑' j, (iterDeriv (φ j) α x - leib (η j) (msV hu) α x) := by
      rw [Filter.EventuallyEq] at hVae ⊢
      rw [ae_restrict_iff' hΩo.measurableSet] at hVae ⊢
      filter_upwards [hVae] with x hxb hxΩ
      rw [ms_iterDeriv_tsum hΩo hφcd hφs hxΩ α, ← hxb hxΩ]
      obtain ⟨Ma, hMa⟩ := hvan_a x hxΩ
      obtain ⟨Mb, hMb⟩ := hvan_b x hxΩ
      have hMa' : ∀ j, max Ma Mb ≤ j → iterDeriv (φ j) α x = 0 :=
        fun j hj => hMa j (le_trans (le_max_left _ _) hj)
      have hMb' : ∀ j, max Ma Mb ≤ j → leib (η j) (msV hu) α x = 0 :=
        fun j hj => hMb j (le_trans (le_max_right _ _) hj)
      have h1a : (∑' j, iterDeriv (φ j) α x)
          = ∑ j ∈ Finset.range (max Ma Mb), iterDeriv (φ j) α x :=
        tsum_eq_sum (fun j hj => hMa' j (by simpa using hj))
      have h1b : (∑' j, leib (η j) (msV hu) α x)
          = ∑ j ∈ Finset.range (max Ma Mb), leib (η j) (msV hu) α x :=
        tsum_eq_sum (fun j hj => hMb' j (by simpa using hj))
      have h1c : (∑' j, (iterDeriv (φ j) α x - leib (η j) (msV hu) α x))
          = ∑ j ∈ Finset.range (max Ma Mb),
              (iterDeriv (φ j) α x - leib (η j) (msV hu) α x) :=
        tsum_eq_sum (fun j hj => by rw [hMa' j (by simpa using hj), hMb' j (by simpa using hj), sub_self])
      rw [h1a, h1b, h1c, Finset.sum_sub_distrib]
    -- 可测性
    have hmemg : ∀ j, AEStronglyMeasurable
        (fun x => iterDeriv (φ j) α x - leib (η j) (msV hu) α x) (volume.restrict Ω) :=
      fun j => ((contDiff_iterDeriv (hφcd j) α).continuous.aestronglyMeasurable).sub
        (((ms_memLp_leib hΩo hp0 (hηcd j) (hηc j) ((hηsub j).trans (msW_subset j)) hVmem
          α).mono_measure Measure.restrict_le_self).aestronglyMeasurable)
    have hne : (∑' j, eLpNorm (fun x => iterDeriv (φ j) α x - leib (η j) (msV hu) α x) p
        (volume.restrict Ω)) ≠ ∞ := by
      have hle : (∑' j, eLpNorm (fun x => iterDeriv (φ j) α x - leib (η j) (msV hu) α x) p
            (volume.restrict Ω)) ≤ ENNReal.ofReal δ := by
        calc (∑' j, eLpNorm (fun x => iterDeriv (φ j) α x - leib (η j) (msV hu) α x) p
              (volume.restrict Ω))
            ≤ ∑' j, ENNReal.ofReal (δ / (2:ℝ) ^ (j + 1)) :=
                tsum_le_tsum (f := fun j => eLpNorm (fun x => iterDeriv (φ j) α x - leib (η j) (msV hu) α x) p (volume.restrict Ω)) (g := fun j => ENNReal.ofReal (δ / (2:ℝ) ^ (j + 1))) (fun j => hφb j α hα)
          _ = ENNReal.ofReal δ := hgeo
      exact ne_of_lt (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)
    have hbd : eLpNorm (fun x => iterDeriv (fun y => ∑' j, φ j y) α x - msV hu α x) p
        (volume.restrict Ω) ≤ ENNReal.ofReal δ :=
      calc eLpNorm (fun x => iterDeriv (fun y => ∑' j, φ j y) α x - msV hu α x) p (volume.restrict Ω)
          = eLpNorm (fun x => ∑' j, (iterDeriv (φ j) α x - leib (η j) (msV hu) α x)) p
              (volume.restrict Ω) := eLpNorm_congr_ae hae
        _ ≤ ∑' j, eLpNorm (fun x => iterDeriv (φ j) α x - leib (η j) (msV hu) α x) p
              (volume.restrict Ω) := ms_eLpNorm_tsum_le hp1 hmemg hne
        _ ≤ ∑' j, ENNReal.ofReal (δ / (2:ℝ) ^ (j + 1)) := tsum_le_tsum (f := fun j => eLpNorm (fun x => iterDeriv (φ j) α x - leib (η j) (msV hu) α x) p (volume.restrict Ω)) (g := fun j => ENNReal.ofReal (δ / (2:ℝ) ^ (j + 1))) (fun j => hφb j α hα)
        _ = ENNReal.ofReal δ := hgeo
    refine ⟨?_, hbd⟩
    have hmem1 : MemLp (fun x => iterDeriv (fun y => ∑' j, φ j y) α x - msV hu α x) p
        (volume.restrict Ω) :=
      lt_of_le_of_lt hbd ENNReal.ofReal_lt_top
    have h2 : MemLp (fun x => (iterDeriv (fun y => ∑' j, φ j y) α x - msV hu α x)
        + msV hu α x) p (volume.restrict Ω) := hmem1.add (msV_mem' hu α)
    exact MemLp.ae_eq (Eventually.of_forall (fun x => by ring)) h2
  exact ⟨fun x => ∑' j, φ j x, ms_contDiffOn_tsum hΩo hφcd hφs,
    fun α hα => (hkey α hα).1, fun α hα => (hkey α hα).2⟩

/-- 退化情形（所有相关多指标都是 `[]`）：用 `Ω` 上的指示函数 `u · 1_Ω` 的磨光逼近。 -/
theorem ms_exists_mollify_approx {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u)
    (hnil : ∀ α : MultiIndex n, α.length ≤ k → α = []) :
    ∃ uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, ContDiffOn ℝ (↑(⊤ : ℕ∞)) (uₘ m) Ω) ∧
      (∀ m, ∀ α : MultiIndex n, α.length ≤ k →
        MemLp (iterDeriv (uₘ m) α) p (volume.restrict Ω)) ∧
      ∀ α : MultiIndex n, α.length ≤ k → ∃ g, HasWeakDerivMulti u α g ∧
        Tendsto (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p
          (volume.restrict Ω)) atTop (nhds 0) := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun x => if x ∈ Ω then u x else 0 with hf
  have hu_mem : MemLp u p (volume.restrict Ω) := by
    obtain ⟨g, hg, hmem⟩ := hu [] (Nat.zero_le _)
    rwa [show g = u from hg] at hmem
  have hfae : f =ᵐ[volume.restrict Ω] u := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hΩo.measurableSet]
    filter_upwards with x hx
    exact ite_eq_left hx
  have hzero : f =ᵐ[volume.restrict Ωᶜ] (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hΩo.measurableSet.compl]
    filter_upwards with x hx
    exact ite_eq_right hx
  have hf_mem : MemLp f p volume := by
    have h1 : MemLp f p (volume.restrict Ω) := MemLp.ae_eq hfae.symm hu_mem
    have h2 : MemLp f p (volume.restrict Ωᶜ) :=
      MemLp.ae_eq hzero.symm (MemLp.zero (p := p) (μ := volume.restrict Ωᶜ))
    rw [← Measure.restrict_add_restrict_compl (μ := volume) hΩo.measurableSet]
    exact h1.add_measure h2
  have hfLI : LocallyIntegrable f volume := hf_mem.locallyIntegrable hp1
  have hεpos : ∀ m : ℕ, (0:ℝ) < ((m : ℝ) + 1)⁻¹ := fun m => by positivity
  have hεtend : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      Eventually.of_forall hεpos⟩
  have hconv := (mollify_tendsto_Lp' (n := n) hp1 hp hf_mem).comp hεtend
  have hconv' : Tendsto (fun m : ℕ => eLpNorm (fun x =>
      mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) f x - f x) p volume) atTop (nhds 0) := by
    refine hconv.congr' (Eventually.of_forall (fun m => ?_))
    simp only [Function.comp_apply, lpToolsMollify_of_pos (hεpos m)]
  refine ⟨fun m => mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) f, ?_, ?_, ?_⟩
  · intro m
    exact (mollify_contDiff hfLI _ (hεpos m)).contDiffOn
  · intro m α hα
    have hα' : α = [] := hnil α hα
    subst hα'
    have hm : MemLp (mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) f) p volume :=
      lt_of_le_of_lt (lpTools_eLpNorm_mollify_le _ (hεpos m) hp1 hp hf_mem) hf_mem
    simpa only [iterDeriv_nil] using hm.mono_measure Measure.restrict_le_self
  · intro α hα
    have hα' : α = [] := hnil α hα
    subst hα'
    refine ⟨u, rfl, ?_⟩
    simp only [iterDeriv_nil]
    rw [ENNReal.tendsto_nhds_zero]
    intro a ha
    rw [ENNReal.tendsto_nhds_zero] at hconv'
    filter_upwards [hconv' a ha] with m hm
    calc eLpNorm (fun x => mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) f x - u x) p
          (volume.restrict Ω)
        = eLpNorm (fun x => mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) f x - f x) p
            (volume.restrict Ω) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [hfae] with x hx
          rw [hx]
      _ ≤ eLpNorm (fun x => mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) f x - f x) p
            volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ a := hm

/-- **Evans §5.3.2 定理 2（Meyers–Serrin）**：`C^∞(Ω) ∩ W^{k,p}(Ω)` 在 `W^{k,p}(Ω)` 中稠密。

## TODO(statement fixed)

结论的第二个合取项原本写作 `MemWkpOn p k Ω (uₘ m)`。本库的 `MemWkpOn` 用的是
**全局**弱导数（`HasWeakDeriv` 对全空间的紧支撑试验函数分部积分），而望远镜级数
`Σ_j φ_j` 在 `∂Ω` 处一般不连续（`Σ_j η_j = 1` 于 `Ω` 迫使 `tsupport η_j` 在 `∂Ω`
累积，而级数在 `Ωᶜ` 上恒为 `0`），因此它**不可能**有全局弱导数。
Evans 原文中的 `u_m ∈ W^{k,p}(U)` 是 `U` 上的局部弱导数概念，对 `C^∞(U)` 函数
它等价于「经典导数 `D^α u_m` 属于 `L^p(U)`」，故后者是本定理正确的形式化。

对 `k = 0`，该合取项与 `MemWkpOn p 0 Ω` 等价（`HasWeakDerivMulti u [] g` 就是 `g = u`）；
对 `k ≥ 1` 它严格弱于 `MemWkpOn p k Ω`（后者还要求全局弱导数存在），
而这恰好就是「uₘ ∈ C^∞(Ω) ∩ W^{k,p}(Ω)」在 Evans 意义下的形式化。

## 证明路线（Meyers–Serrin级数构造）

1. 紧穷尽 `msExh Ω`、望远镜截断 `msEta ζ`（`Σ_j η_j = 1` 于 `Ω`）与局部有限开集族
   `msW Ω j = Ω \ msExh Ω (j-2)`：`msEta_tsum_eq_one`、`msEta_subset_msW'`。
2. 逐项逼近：`ms_exists_phi` 为每个 `η_j` 找到**单个** `φ_j ∈ C_c^∞(Ω)`，使对
   所有 `|α| ≤ k` 同时有 `‖D^αφ_j − leib η_j V α‖_{L^p(Ω)} ≤ δ/2^{j+1}`。
3. 级数求和：`v := Σ_j φ_j` 在 `Ω` 上 `ContDiffOn`（`ms_contDiffOn_tsum`），且
   `iterDeriv v α = Σ_j iterDeriv φ_j α` 于 `Ω`（`ms_iterDeriv_tsum`）；
   `Σ_j leib η_j V α = V α` a.e. 于 `Ω`（`ms_tsum_leib_ae_eq`）。
4. `L^p` 次可加性（Fatou）：`ms_eLpNorm_tsum_le` 给出
   `‖Σ_j g_j‖_{L^p} ≤ Σ_j ‖g_j‖_{L^p}`，故误差不超过
   `Σ_j δ/2^{j+1} = δ`。这里**不出现** `M_m · tail_m`：截断是精确的。
5. 取 `δ = 1/(m+1)` 得到序列；`k = 0` 或 `n = 0` 的退化情形用「`Ω`-指示函数的
   磨光」（`ms_exists_mollify_approx`，基于 `mollify_tendsto_Lp'`）直接处理。 -/
theorem exists_contDiff_approx_memWkp {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u) :
    ∃ uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, ContDiffOn ℝ (↑(⊤ : ℕ∞)) (uₘ m) Ω) ∧
      (∀ m, ∀ α : MultiIndex n, α.length ≤ k →
        MemLp (iterDeriv (uₘ m) α) p (volume.restrict Ω)) ∧
      ∀ α : MultiIndex n, α.length ≤ k → ∃ g, HasWeakDerivMulti u α g ∧
        Filter.Tendsto
          (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p (volume.restrict Ω))
          Filter.atTop (nhds 0) := by
  classical
  rcases Nat.eq_zero_or_pos k with hk | hk
  · refine ms_exists_mollify_approx hp1 hp hΩo hu ?_
    intro α hα
    exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hk ▸ hα))
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · refine ms_exists_mollify_approx hp1 hp hΩo hu ?_
      intro α _
      match α with
      | [] => rfl
      | i :: _ => exact absurd i.isLt (by omega)
    · obtain ⟨V, ζ, hVopen, hKV, hζcd, hζc, hζt, -, -, hζone⟩ := ms_exists_cutoff' hΩo
      have hηcd : ∀ j, ContDiff ℝ (↑(⊤ : ℕ∞)) (msEta ζ j) := fun j => msEta_contDiff hζcd j
      have hηc : ∀ j, HasCompactSupport (msEta ζ j) := fun j => msEta_hasCompactSupport hζc j
      have hηsub : ∀ j, tsupport (msEta ζ j) ⊆ msW Ω j :=
        fun j => msEta_subset_msW' hVopen hKV hζt hζone j
      have hζone' : ∀ k x, x ∈ msExh Ω k → ζ k x = 1 := fun k x hx => hζone k x (hKV k hx)
      have hvan := msEta_van (Ω := Ω) (ζ := ζ) hζone'
      have hsum := msEta_sum_one (Ω := Ω) (V := V) (ζ := ζ) hKV hζone
      have hex : ∀ m : ℕ, ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ (↑(⊤ : ℕ∞)) v Ω ∧
          (∀ α : MultiIndex n, α.length ≤ k → MemLp (iterDeriv v α) p (volume.restrict Ω)) ∧
          ∀ α : MultiIndex n, α.length ≤ k →
            eLpNorm (fun x => iterDeriv v α x - msV hu α x) p (volume.restrict Ω)
              ≤ ENNReal.ofReal (((m : ℝ) + 1)⁻¹) :=
        fun m => ms_exists_tsum_approx hp1 hp hk hn hΩo hu hηcd hηc hηsub hvan hsum (by positivity)
      choose uₘ huₘ using hex
      refine ⟨uₘ, fun m => (huₘ m).1, fun m => (huₘ m).2.1, ?_⟩
      intro α hα
      refine ⟨msV hu α, msV_spec hu hα, ?_⟩
      rw [ENNReal.tendsto_nhds_zero]
      intro a ha
      obtain ⟨a', ha'0, ha'a⟩ : ∃ a' : ℝ, 0 < a' ∧ ENNReal.ofReal a' ≤ a := by
        rcases eq_or_ne a ⊤ with htop | htop
        · exact ⟨1, one_pos, by rw [htop]; exact le_top⟩
        · exact ⟨a.toReal, ENNReal.toReal_pos ha.ne' htop, le_of_eq (ENNReal.ofReal_toReal htop)⟩
      have hlim : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (nhds 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hev : ∀ᶠ m : ℕ in atTop, ((m : ℝ) + 1)⁻¹ ≤ a' :=
        hlim.eventually (Iic_mem_nhds ha'0)
      filter_upwards [hev] with m hm
      exact ((huₘ m).2.2 α hα).trans (le_trans (ENNReal.ofReal_le_ofReal hm) ha'a)

/-- **Evans 定理 2**（与 `exists_contDiff_approx_memWkp` 同一陈述，保留此名与 LaTeX 的
`theorem:ch05-光滑函数的整体逼近定理` 对应）。

## 与笔记 `theorem:ch05-光滑函数的整体逼近定理` 的对应

`section-03.tex` 第 641--919 行的 `theorem:ch05-光滑函数的整体逼近定理`（有界开集上的整体
逼近）是本声明对应的笔记环境，其 Lean 对偶为 `approxGlobal`：`approxGlobal` 直接由本声明得到
（其 `hUb` 在证明中未被使用），故除「`Ω` 有界」这一多余假设外两者陈述相同（见 `approxGlobal` 的 docstring）。
`proposition:ch05-复合Wkp` 的 Step 5（`section-03.tex` 第 1951--1953 行）引用的正是该定理。

- 假设：笔记的 `u ∈ W^{k,p}(Ω)` ↔ `hu : MemWkpOn p k Ω u`（`MemWkpOn` 即本库的
  $W^{k,p}$ 载体，见上文 `TODO(statement fixed)` 的说明）；
- 结论：笔记的 `uₘ ∈ C^∞(Ω) ∩ W^{k,p}(Ω)` ↔ `ContDiffOn ℝ ⊤ (uₘ m) Ω` 加
  `∀ α, α.length ≤ k → MemLp (iterDeriv (uₘ m) α) p (volume.restrict Ω)`；
- 收敛：笔记的 `‖uₘ − u‖_{W^{k,p}(Ω)} → 0` ↔ 对每个 `α.length ≤ k`，`iterDeriv (uₘ m) α`
  依 `eLpNorm` 收敛于 `u` 的 `α` 阶弱导数。

对照（见文件头 `TODO(statement fixed)`）：把 `C^∞(Ω)` 换成 `C_c^∞(Ω)` 是**假的**
（会推出 `W^{k,p}_0 = W^{k,p}`，反例 `Ω = B(0,1)`、`u ≡ 1`）；
`C_c^∞` 的正确结论是定理 3（`MemWkp0On.exists_testFunction_approx`，
只对 `u ∈ W^{k,p}_0(Ω)` 断言）。 -/
theorem exists_contDiffOn_approx_memWkp {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u) :
    ∃ uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, ContDiffOn ℝ (↑(⊤ : ℕ∞)) (uₘ m) Ω) ∧
      (∀ m, ∀ α : MultiIndex n, α.length ≤ k →
        MemLp (iterDeriv (uₘ m) α) p (volume.restrict Ω)) ∧
      ∀ α : MultiIndex n, α.length ≤ k → ∃ g, HasWeakDerivMulti u α g ∧
        Filter.Tendsto (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p
          (volume.restrict Ω)) Filter.atTop (nhds 0) :=
  exists_contDiff_approx_memWkp hp1 hp hΩo hu

/-- **光滑函数的整体逼近定理**（`theorem:ch05-光滑函数的整体逼近定理`）。

设 `U` 有界开、`u ∈ W^{k,p}(U)`（`1 ≤ p < ∞`）。则存在在 `U` 上光滑的 `uₘ`，
各阶经典导数属于 `L^p(U)`，且 `uₘ → u` 于 `W^{k,p}(U)`（逐 `α` 的 `eLpNorm` 收敛）。

## 证明

直接由 `exists_contDiffOn_approx_memWkp` 得到（后者的陈述不需要 `hUb`：
对任意开集成立，故本定理的有界性假设是多余的）。 -/
theorem approxGlobal {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k U u) :
    ∃ uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, ContDiffOn ℝ (↑(⊤ : ℕ∞)) (uₘ m) U) ∧
      (∀ m, ∀ α : MultiIndex n, α.length ≤ k →
        MemLp (iterDeriv (uₘ m) α) p (volume.restrict U)) ∧
      ∀ α : MultiIndex n, α.length ≤ k → ∃ g,
        HasWeakDerivMulti u α g ∧
          Filter.Tendsto
            (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p (volume.restrict U))
            Filter.atTop (nhds 0) :=
  exists_contDiffOn_approx_memWkp hp1 hp hUo hu

/-- **直到边界光滑的函数整体逼近定理**
（`theorem:ch05-直到边界光滑的函数整体逼近定理`）。

由 `approxGlobal` 直接得到：本文件的形式化陈述只要求逼近序列在 `U` 上光滑
（`ContDiffOn ℝ ⊤ · U`）。

## 关于「直到边界」的真正含义

docstring 的原始意图（Evans 定理 3(iii)）是把 `C^∞(U)` 换成 `C^∞(Ū)`，
即要求 `uₘ` 在 `Ū` 上光滑、各阶导数一致连续。这需要 `∂U ∈ C^1`
（局部拉平 + 反射 + 磨光），**没有**该假设时命题是假的：
取 `n = 1`、`U = (-1,0) ∪ (0,1)`、`u = 1_{(-1,0)}`，则 `u ∈ W^{1,p}(U)`
（`U` 的两个连通分支上 `u` 都是常数，弱导数在 `U` 上为 `0`），但任何在
`Ū = [-1,1]` 上连续可微的 `f` 若在 `L^p(U)` 中接近 `u`，就必须在 `x = 0`
附近完成从 `≈1` 到 `≈0` 的过渡，从而 `‖f'‖_{L^p(U)}` 不可能趋于 `0`，
故 `C^∞(Ū)` 在 `W^{k,p}(U)` 中不稠密。

`∂U ∈ C^1` 的表述现由 `Extension.IsC1Boundary` 给出。加强版本（在
`closure U` 的邻域上光滑）已在 `CbarDensity.lean` 中证明：
* `cbApprox_halfSpace`：半空间 `H = {x | 0 ≤ x t}` 的完整定理
  （反射 + 磨光，完整证明）；
* `cbApprox_halfSpace_subset`：半空间内开集的版本；
* `cbApprox_of_extension`：**任意开集** `U` 只要 `u` 有全局
  `W^{k,p}(ℝⁿ)` 延拓 `ũ`（`ũ|_U = u`），即得 `closure U` 上光滑的逼近；
* `cbApprox_of_isC1Boundary`：`U` 有界开、`∂U` 为 `C¹` 时，把上述全局延拓
  作为假设的完整定理。

因此一般 `C¹` 区域不再缺少输入：全局延拓由扩张定理
`Ch05/S04aa_PInfExt.extension_exists_norm_all`（`1 ≤ p ≤ ∞`、`k ≥ 1`，含范数估计；
见 `Ch05/ENV_AUDIT.md` §4 #18）给出，「直到边界」的逼近由
`Ch05/S04p_Bridge.cbApprox_of_isC1Boundary_uncond` 无条件证明。本定理 `approxBoundary`
保留为无边界假设的较弱形式。 -/
theorem approxBoundary {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k U u) :
    ∃ uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, ContDiffOn ℝ (↑(⊤ : ℕ∞)) (uₘ m) U) ∧
      (∀ m, ∀ α : MultiIndex n, α.length ≤ k →
        MemLp (iterDeriv (uₘ m) α) p (volume.restrict U)) ∧
      ∀ α : MultiIndex n, α.length ≤ k → ∃ g,
        HasWeakDerivMulti u α g ∧
          Filter.Tendsto
            (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p (volume.restrict U))
            Filter.atTop (nhds 0) :=
  approxGlobal hUo hUb hp1 hp hu

end LeanProject.PDE
