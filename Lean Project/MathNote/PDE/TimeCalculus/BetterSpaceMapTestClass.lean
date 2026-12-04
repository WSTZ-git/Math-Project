import MathNote.PDE.TimeCalculus.BetterSpaceMapZeroTrace

/-!
# `HasWeakDerivTimeAgainst` 的检验类延拓：技术内核

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`，Evans §5.9 定理 4）。

`betterSpaceMap` 的检验函数族是 `C_c^∞(Ω)`（`HasWeakDerivTimeAgainst`），而零迹三元组
定理（`moreCalculus`）检验 `H^1_0(Ω)`（`MemWkp0On`）。本文件与
`BetterSpaceMapZeroTrace.lean` 一起铺「检验类延拓」的路：

* `isFiniteMeasure_restrict_Ioo`：`Ioo 0 T` 上的限制测度有限（`L² ⊂ L¹` 的前提）；
* `integrable_deriv_mul_integral_mul`：**单侧可积性内核**——设
  `u ∈ L²(0,T;L²(Ω))`（a.e. 成员性 + `L²` 范数可积 + 联合强可测）、`w' ∈ L²(Ω)`、
  `φ` 紧支撑光滑，则 `t ↦ φ'(t)·∫_Ω u(t,x) w'(x) dx` 在 `Ioo 0 T` 上可积。

## 用到的名字（已核查，均在 Mathlib v4.36）

* `MeasureTheory.AEStronglyMeasurable.integral_prod_right'`
  （`Mathlib/MeasureTheory/Integral/Prod.lean:141`）：乘积测度上的强可测函数沿一个变量
  积分后仍强可测；`SFinite (volume.restrict s)` 在本库自动合成。
* `MeasureTheory.AEStronglyMeasurable.comp_snd`（同文件 :134）：把固定的 `w'` 抬成
  `w' ∘ snd`。
* `HasCompactSupport.deriv` + `HasCompactSupport.exists_bound_of_continuous`：
  `deriv φ` 的界 `Cφ`。
* `eLpNorm_le_wkpENorm` + `hmz_hmENorm_eq`：零阶单项 `eLpNorm · 2 ≤ hmENorm`（零阶版
  是现成的，不是缺口）。
* `MemLp.integrable`（需 `[IsFiniteMeasure μ]`）：`L² ⊂ L¹` 在有限测度上。

## 剩余（下一步）

控制收敛的装配：由本内核得
`|∫ φ'·∫u wₘ - ∫ φ'·∫u w| ≤ (∫ |φ'|‖u t‖)·‖wₘ - w‖_{L²}`，
对 `u`、`v` 各一次，配合 `MemWkp0On` 逼近列 `wₘ`（`‖wₘ - w‖ → 0`）与
`HasWeakDerivTimeAgainst` 在 `wₘ` 上的恒等式，即得 `MemWkp0On` 检验类的恒等式。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

set_option maxHeartbeats 1000000

set_option linter.style.haveILetI false

/-- `Ioo 0 T` 上的限制测度是有限测度（`L² ⊂ L¹` 的前提）。 -/
theorem isFiniteMeasure_restrict_Ioo (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact lt_of_le_of_lt (measure_mono Set.Ioo_subset_Icc_self) isCompact_Icc.measure_lt_top

/-- **检验类延拓的技术内核（单侧可积性）**：

设 `u ∈ L²(0,T;L²(Ω))`（a.e. 成员性 + `L²` 范数可积 + 联合强可测），`w' ∈ L²(Ω)`，
`φ` 紧支撑光滑。则 `t ↦ φ'(t) · ∫_Ω u(t,x) w'(x) dx` 在 `Ioo 0 T` 上可积。

证明：`t ↦ ∫_Ω u t w'` 的可测性用 `AEStronglyMeasurable.integral_prod_right'`
（把 `(t,x) ↦ u t x · w' x` 看成乘积测度上的强可测函数：`Function.uncurry u` 乘上
`w' ∘ snd`，后者由 `AEStronglyMeasurable.comp_snd`）；控制函数
`Cφ · ‖w'‖_{L²} · ‖u t‖_{L²}`，其中 `Cφ` 是 `deriv φ` 的界（`HasCompactSupport.deriv`），
`t ↦ ‖u t‖_{L²}` 的 `L²` 性给 `L¹` 性（`Ioo 0 T` 有限测度，`MemLp.integrable`），
再用 `Integrable.mono'`。 -/
theorem integrable_deriv_mul_integral_mul
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemLp (u t) 2 (volume.restrict Ω))
    (hu_Lp : MemLp (fun t => (eLpNorm (u t) 2 (volume.restrict Ω)).toReal) 2
      (volume.restrict (Set.Ioo 0 T)))
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω)))
    {g : ℝ → ℝ} (hgc : HasCompactSupport g) (hgd : Continuous g)
    {w' : EuclideanSpace ℝ (Fin n) → ℝ} (hw' : MemLp w' 2 (volume.restrict Ω)) :
    Integrable (fun t => g t * ∫ x in Ω, u t x * w' x)
      (volume.restrict (Set.Ioo 0 T)) := by
  classical
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict_Ioo T
  obtain ⟨Cg, hCg⟩ := hgc.exists_bound_of_continuous hgd
  -- 可测性：`t ↦ ∫_Ω u t x * w' x`
  have hmeas : AEStronglyMeasurable (fun t => ∫ x in Ω, u t x * w' x)
      (volume.restrict (Set.Ioo 0 T)) := by
    have hz : AEStronglyMeasurable
        (fun z : ℝ × EuclideanSpace ℝ (Fin n) => u z.1 z.2 * w' z.2)
        ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω)) :=
      hu_meas.mul (hw'.aestronglyMeasurable.comp_snd)
    simpa using hz.integral_prod_right'
  have hmeas' : AEStronglyMeasurable
      (fun t => g t * ∫ x in Ω, u t x * w' x) (volume.restrict (Set.Ioo 0 T)) :=
    (hgd.aestronglyMeasurable (μ := volume.restrict (Set.Ioo (0 : ℝ) T))).mul hmeas
  -- 逐点控制
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ‖g t * ∫ x in Ω, u t x * w' x‖ ≤
        Cg * (eLpNorm w' 2 (volume.restrict Ω)).toReal *
          (eLpNorm (u t) 2 (volume.restrict Ω)).toReal := by
    filter_upwards [hu_ae] with t ht
    have h1 : |∫ x in Ω, u t x * w' x| ≤
        (eLpNorm (u t) 2 (volume.restrict Ω)).toReal *
          (eLpNorm w' 2 (volume.restrict Ω)).toReal := by
      have hcs := abs_integral_mul_le_lpNorm_two (μ := volume.restrict Ω) ht hw'
      simpa only [lpNorm, Real.norm_eq_abs, mul_comm] using hcs
    have h2 : ‖∫ x in Ω, u t x * w' x‖ ≤
        (eLpNorm (u t) 2 (volume.restrict Ω)).toReal *
          (eLpNorm w' 2 (volume.restrict Ω)).toReal := by
      rw [Real.norm_eq_abs]
      exact h1
    calc ‖g t * ∫ x in Ω, u t x * w' x‖
        = ‖g t‖ * ‖∫ x in Ω, u t x * w' x‖ := norm_mul _ _
      _ ≤ Cg * ((eLpNorm (u t) 2 (volume.restrict Ω)).toReal *
            (eLpNorm w' 2 (volume.restrict Ω)).toReal) := by
          have h3 : ‖g t‖ ≤ Cg := hCg t
          exact mul_le_mul h3 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h3)
      _ = Cg * (eLpNorm w' 2 (volume.restrict Ω)).toReal *
            (eLpNorm (u t) 2 (volume.restrict Ω)).toReal := by ring
  -- 控制函数可积
  have hmaj : Integrable
      (fun t => Cg * (eLpNorm w' 2 (volume.restrict Ω)).toReal *
        (eLpNorm (u t) 2 (volume.restrict Ω)).toReal)
      (volume.restrict (Set.Ioo 0 T)) := by
    have h0 : Integrable (fun t => (eLpNorm (u t) 2 (volume.restrict Ω)).toReal)
        (volume.restrict (Set.Ioo 0 T)) := hu_Lp.integrable (by norm_num)
    have h1 := h0.const_mul (Cg * (eLpNorm w' 2 (volume.restrict Ω)).toReal)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h1
  exact Integrable.mono' hmaj hmeas' hbound
/-! ## 3c 装配：单侧收敛与检验类延拓 -/

/-- **单侧收敛（乘子版）**：若 `wₘ → w` 在 `L²(Ω)` 中，则
`t ↦ g(t)·∫_Ω u(t,x) wₘ(x) dx` 的积分收敛到极限的对应积分。

界为 `|∫ g·∫u wₘ - ∫ g·∫u w| ≤ (∫ |g|·‖u t‖_{L²})·‖wₘ - w‖_{L²}`，
右端第一个因子不含 `m`；第二个因子 `εₘ → 0`。 -/
theorem tendsto_integral_mul_integral_mul
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemLp (u t) 2 (volume.restrict Ω))
    (hu_Lp : MemLp (fun t => (eLpNorm (u t) 2 (volume.restrict Ω)).toReal) 2
      (volume.restrict (Set.Ioo 0 T)))
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω)))
    {g : ℝ → ℝ} (hgc : HasCompactSupport g) (hgd : Continuous g)
    {wₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hwₘ : ∀ m, MemLp (wₘ m) 2 (volume.restrict Ω))
    (hw : MemLp w 2 (volume.restrict Ω))
    (hε : Tendsto (fun m => (eLpNorm (fun x => wₘ m x - w x) 2
      (volume.restrict Ω)).toReal) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ t in Set.Ioo 0 T, g t * ∫ x in Ω, u t x * wₘ m x) atTop
      (𝓝 (∫ t in Set.Ioo 0 T, g t * ∫ x in Ω, u t x * w x)) := by
  classical
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict_Ioo T
  obtain ⟨Cg, hCg⟩ := hgc.exists_bound_of_continuous hgd
  have hCg0 : (0 : ℝ) ≤ Cg := le_trans (norm_nonneg _) (hCg 0)
  have hū : Integrable (fun t => (eLpNorm (u t) 2 (volume.restrict Ω)).toReal)
      (volume.restrict (Set.Ioo 0 T)) := hu_Lp.integrable (by norm_num)
  -- 主导常数
  set K : ℝ := ∫ t in Set.Ioo 0 T,
    |g t| * (eLpNorm (u t) 2 (volume.restrict Ω)).toReal with hK
  -- 主导函数的可积性：`t ↦ Cg * ‖u t‖`
  have hdom : Integrable (fun t => Cg * (eLpNorm (u t) 2 (volume.restrict Ω)).toReal)
      (volume.restrict (Set.Ioo 0 T)) := hū.const_mul Cg
  -- 每个 `m` 的差界
  have hbound : ∀ m,
      |(∫ t in Set.Ioo 0 T, g t * ∫ x in Ω, u t x * wₘ m x) -
        (∫ t in Set.Ioo 0 T, g t * ∫ x in Ω, u t x * w x)| ≤
        K * (eLpNorm (fun x => wₘ m x - w x) 2 (volume.restrict Ω)).toReal := by
    intro m
    -- 两端的可积性
    have hA : Integrable (fun t => g t * ∫ x in Ω, u t x * wₘ m x)
        (volume.restrict (Set.Ioo 0 T)) :=
      integrable_deriv_mul_integral_mul hu_ae hu_Lp hu_meas hgc hgd (hwₘ m)
    have hB : Integrable (fun t => g t * ∫ x in Ω, u t x * w x)
        (volume.restrict (Set.Ioo 0 T)) :=
      integrable_deriv_mul_integral_mul hu_ae hu_Lp hu_meas hgc hgd hw
    -- 逐点：`∫ u t (wₘ - w) = ∫ u t wₘ - ∫ u t w`
    have hpt : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        (∫ x in Ω, u t x * wₘ m x) - (∫ x in Ω, u t x * w x) =
          ∫ x in Ω, u t x * (wₘ m x - w x) := by
      filter_upwards [hu_ae] with t ht
      have h1 : Integrable (fun x => u t x * wₘ m x) (volume.restrict Ω) :=
        MemLp.integrable_mul ht (hwₘ m)
      have h2 : Integrable (fun x => u t x * w x) (volume.restrict Ω) :=
        MemLp.integrable_mul ht hw
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [mul_sub]
    -- 把差值写成积分
    have hsub : (∫ t in Set.Ioo 0 T, g t * ∫ x in Ω, u t x * wₘ m x) -
          (∫ t in Set.Ioo 0 T, g t * ∫ x in Ω, u t x * w x)
        = ∫ t in Set.Ioo 0 T, g t * (∫ x in Ω, u t x * (wₘ m x - w x)) := by
      rw [← integral_sub hA hB]
      refine integral_congr_ae ?_
      filter_upwards [hpt] with t ht
      rw [← mul_sub, ht]
    rw [hsub]
    -- Cauchy–Schwarz 逐点
    have hεm : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        ‖g t * ∫ x in Ω, u t x * (wₘ m x - w x)‖ ≤
          |g t| * ((eLpNorm (u t) 2 (volume.restrict Ω)).toReal *
            (eLpNorm (fun x => wₘ m x - w x) 2 (volume.restrict Ω)).toReal) := by
      filter_upwards [hu_ae] with t ht
      have hmem : MemLp (fun x => wₘ m x - w x) 2 (volume.restrict Ω) :=
        (hwₘ m).sub hw
      have hcs := abs_integral_mul_le_lpNorm_two (μ := volume.restrict Ω) ht hmem
      have hcs' : |∫ x in Ω, u t x * (wₘ m x - w x)| ≤
          (eLpNorm (u t) 2 (volume.restrict Ω)).toReal *
            (eLpNorm (fun x => wₘ m x - w x) 2 (volume.restrict Ω)).toReal := by
        simpa only [lpNorm, mul_comm] using hcs
      calc ‖g t * ∫ x in Ω, u t x * (wₘ m x - w x)‖
          = |g t| * |∫ x in Ω, u t x * (wₘ m x - w x)| := by
            rw [Real.norm_eq_abs, abs_mul]
        _ ≤ |g t| * ((eLpNorm (u t) 2 (volume.restrict Ω)).toReal *
              (eLpNorm (fun x => wₘ m x - w x) 2 (volume.restrict Ω)).toReal) := by
            have h0 : (0 : ℝ) ≤ |g t| := abs_nonneg _
            exact mul_le_mul_of_nonneg_left hcs' h0
    -- 被积函数的可积性
    have hInt : Integrable (fun t => g t * ∫ x in Ω, u t x * (wₘ m x - w x))
        (volume.restrict (Set.Ioo 0 T)) := by
      have hmm : MemLp (fun x => wₘ m x - w x) 2 (volume.restrict Ω) := (hwₘ m).sub hw
      exact integrable_deriv_mul_integral_mul hu_ae hu_Lp hu_meas hgc hgd hmm
    -- 积分单调
    have hstep : |∫ t in Set.Ioo 0 T, g t * ∫ x in Ω, u t x * (wₘ m x - w x)| ≤
        ∫ t in Set.Ioo 0 T, |g t| * ((eLpNorm (u t) 2 (volume.restrict Ω)).toReal *
          (eLpNorm (fun x => wₘ m x - w x) 2 (volume.restrict Ω)).toReal) := by
      refine le_trans (abs_integral_le_integral_abs (μ := volume.restrict (Set.Ioo 0 T))) ?_
      refine integral_mono_ae hInt.abs ?_ hεm
      have hεmnn : (0 : ℝ) ≤ (eLpNorm (fun x => wₘ m x - w x) 2 (volume.restrict Ω)).toReal :=
        ENNReal.toReal_nonneg
      have hmaj : Integrable (fun t => Cg * ((eLpNorm (u t) 2 (volume.restrict Ω)).toReal *
          (eLpNorm (fun x => wₘ m x - w x) 2 (volume.restrict Ω)).toReal))
          (volume.restrict (Set.Ioo 0 T)) := by
        have h := hdom.mul_const (eLpNorm (fun x => wₘ m x - w x) 2 (volume.restrict Ω)).toReal
        simpa only [mul_assoc] using h
      refine Integrable.mono' hmaj ?_ ?_
      · have h1 : AEStronglyMeasurable (fun t => |g t|)
            (volume.restrict (Set.Ioo 0 T)) :=
          (continuous_abs.comp hgd).aestronglyMeasurable
        have h2 : AEStronglyMeasurable
            (fun t => (eLpNorm (u t) 2 (volume.restrict Ω)).toReal)
            (volume.restrict (Set.Ioo 0 T)) := hū.aestronglyMeasurable
        have h3 := (h1.mul h2).mul_const
          (eLpNorm (fun x => wₘ m x - w x) 2 (volume.restrict Ω)).toReal
        simpa only [Pi.mul_apply, mul_assoc] using h3
      · filter_upwards with t
        have h1 : |g t| ≤ Cg := by
          simpa only [Real.norm_eq_abs] using hCg t
        have h2 : (0 : ℝ) ≤ (eLpNorm (u t) 2 (volume.restrict Ω)).toReal :=
          ENNReal.toReal_nonneg
        have h3 : (0 : ℝ) ≤ (eLpNorm (fun x => wₘ m x - w x) 2 (volume.restrict Ω)).toReal :=
          ENNReal.toReal_nonneg
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg h2 h3))]
        exact mul_le_mul_of_nonneg_right h1 (mul_nonneg h2 h3)
    -- 常数提出
    have hK : (∫ t in Set.Ioo 0 T, |g t| * ((eLpNorm (u t) 2 (volume.restrict Ω)).toReal *
          (eLpNorm (fun x => wₘ m x - w x) 2 (volume.restrict Ω)).toReal))
        = K * (eLpNorm (fun x => wₘ m x - w x) 2 (volume.restrict Ω)).toReal := by
      rw [hK]
      have : (fun t => |g t| * ((eLpNorm (u t) 2 (volume.restrict Ω)).toReal *
            (eLpNorm (fun x => wₘ m x - w x) 2 (volume.restrict Ω)).toReal))
          = fun t => (|g t| * (eLpNorm (u t) 2 (volume.restrict Ω)).toReal) *
            (eLpNorm (fun x => wₘ m x - w x) 2 (volume.restrict Ω)).toReal := by
        funext t; ring
      rw [this, integral_mul_const]
    linarith [hstep, hK.le, hK.ge]
  -- 由差界取极限
  have h0 : Tendsto (fun m => K * (eLpNorm (fun x => wₘ m x - w x) 2
      (volume.restrict Ω)).toReal) atTop (𝓝 (K * 0)) := hε.const_mul K
  have hsq : Tendsto (fun m => |(∫ t in Set.Ioo 0 T, g t * ∫ x in Ω, u t x * wₘ m x) -
        (∫ t in Set.Ioo 0 T, g t * ∫ x in Ω, u t x * w x)|) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => abs_nonneg _) hbound ?_
    simpa using h0
  have hsq' : Tendsto (fun m => ‖(∫ t in Set.Ioo 0 T, g t * ∫ x in Ω, u t x * wₘ m x) -
        (∫ t in Set.Ioo 0 T, g t * ∫ x in Ω, u t x * w x)‖) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using hsq
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hsq'
/-! ## 3c 主定理：检验类从 `C_c^∞` 扩到 `H^1_0` -/

/-- **3c：`HasWeakDerivTimeAgainst` 的检验类加强版**。

把 `HasWeakDerivTimeAgainst` 的检验函数族从 `C_c^∞(Ω)`（`TestFunction`）扩到
`H^1_0(Ω)`（`MemWkp0On 2 1`），配对仍是 `∫_Ω v t · w`（`v t` 是函数，不是泛函）。

假设 `u`、`v` 都满足「a.e. `L²` 成员 + `L²` 范数可积 + 联合强可测」，这三条由
`MemL2HmZeroTime Ω T 0 ·` 的四个合取项直接给出（其中联合强可测是第四项）。
证明：取 `MemWkp0On` 自带的试验逼近列 `wₘ`，由
`tendsto_integral_mul_integral_mul`（单侧收敛）两侧分别取极限，
再用各 `m` 的 `HasWeakDerivTimeAgainst` 恒等式 `tendsto_nhds_unique`。 -/
theorem hasWeakDerivTimeAgainst_of_memWkp0On
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemLp (u t) 2 (volume.restrict Ω))
    (hu_Lp : MemLp (fun t => (eLpNorm (u t) 2 (volume.restrict Ω)).toReal) 2
      (volume.restrict (Set.Ioo 0 T)))
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω)))
    (hv_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemLp (v t) 2 (volume.restrict Ω))
    (hv_Lp : MemLp (fun t => (eLpNorm (v t) 2 (volume.restrict Ω)).toReal) 2
      (volume.restrict (Set.Ioo 0 T)))
    (hv_meas : AEStronglyMeasurable (Function.uncurry v)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω)))
    (hderiv : HasWeakDerivTimeAgainst Ω T u v) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      Function.support φ ⊆ Set.Ioo 0 T →
      ∀ w : EuclideanSpace ℝ (Fin n) → ℝ, MemWkp0On 2 1 Ω w →
        (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, u t x * w x)) =
          -(∫ t in Set.Ioo 0 T, φ t * (∫ x in Ω, v t x * w x)) := by
  intro φ hφ hcφ hsubφ w hw
  obtain ⟨hwkp, wₘ, hwₘ_test, hwₘ_conv⟩ := hw
  -- 逼近列在 `L²` 中收敛到 `w`
  obtain ⟨g0, hg0, ht0⟩ := hwₘ_conv [] (by simp)
  have hg0' : g0 = w := hg0
  have hε : Tendsto (fun m => (eLpNorm (fun x => wₘ m x - w x) 2
      (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
    have ht0' : Tendsto (fun m => eLpNorm (fun x => wₘ m x - w x) 2
        (volume.restrict Ω)) atTop (𝓝 0) := by
      rw [hg0'] at ht0
      exact ht0
    exact (ENNReal.tendsto_toReal (by simp)).comp ht0'
  have hwₘ_mem : ∀ m, MemLp (wₘ m) 2 (volume.restrict Ω) := fun m =>
    ((hwₘ_test m).contDiff.continuous.memLp_of_hasCompactSupport
      (hwₘ_test m).hasCompactSupport).mono_measure Measure.restrict_le_self
  have hw_mem : MemLp w 2 (volume.restrict Ω) := by
    obtain ⟨g1, hg1, hl1⟩ := hwkp [] (by simp)
    have hg1' : g1 = w := hg1
    rw [hg1'] at hl1
    exact hl1
  -- 两侧沿 `m` 收敛
  have hA := tendsto_integral_mul_integral_mul hu_ae hu_Lp hu_meas hcφ.deriv
    (hφ.continuous_deriv (by simp)) hwₘ_mem hw_mem hε
  have hB := tendsto_integral_mul_integral_mul hv_ae hv_Lp hv_meas hcφ hφ.continuous
    hwₘ_mem hw_mem hε
  -- 各 `m` 的恒等式
  have hkey : ∀ m, (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, u t x * wₘ m x)) =
      -(∫ t in Set.Ioo 0 T, φ t * (∫ x in Ω, v t x * wₘ m x)) :=
    fun m => hderiv φ hφ hcφ hsubφ (wₘ m) (hwₘ_test m)
  have h2 : Tendsto (fun m => ∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, u t x * wₘ m x))
      atTop (𝓝 (-(∫ t in Set.Ioo 0 T, φ t * (∫ x in Ω, v t x * w x)))) := by
    have h := hB.neg
    refine h.congr' ?_
    filter_upwards with m
    exact (hkey m).symm
  exact tendsto_nhds_unique hA h2

end otherSpaces

end LeanProject.PDE
