import MathNote.PDE.TimeCalculus.GelfandDeriv
import MathNote.PDE.TimeCalculus.MollifyDeriv

/-!
# `V*` 尺度的「导数搬移」：磨光曲线的 `V` 值导数与 `V*` 值弱导数的比较

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更多微积分` 的证明）。

## 一、本文件在磨光路线中的位置

`h1z_cauchy_estimate_uniform`（`H1ZeroTriple.lean`）的右端是
`∫₀^T ‖w'(s) - z'(s)‖_{V*} ‖w(s) - z(s)‖_V ds`，其中 `w = U_ε`、`z = U_δ` 是
`V = H^1_0(Ω)` 值磨光曲线，`w' = U_ε'` 是**`V` 值**导数
（`MollifyDeriv.lean` 的 `h1z_hasDerivAt_h1zMollifyTime`）。要控制
`‖U_ε'(s)‖_{V*}`，必须把它与 `V*` 值弱导数 `F(s) = h1zVStarRep Ω (v s)` 挂钩。

本文件交付这一挂钩在**离开边界层**的区间上的精确形式（见第三节）。

## 二、必须纠正的一处错误计划

`OtherSpaces.lean` 中 `moreCalculus` 的旧 docstring（第八轮结束时的计划）主张

> `ι(U_ε') =ᵐ[volume.restrict (Ioo 0 T)] ρ_ε * F`，
> 理由是「`φ` 的支集紧含于 `(0,T)`，故 `Θ = ρ_ε * φ` 亦然」。

**这条主张是假的**，问题出在 `supp Θ ⊆ (0,T)` 上：`Θ = ρ_ε * φ` 把支集向两侧各扩张 `ε`，
故 `supp φ ⊆ (0,T)` 推不出 `supp Θ ⊆ (0,T)`。标量反例（`V = H = V* = ℝ`）：
取 `T = 1`、`u = 1_{(0,T)}`（属于 `W^{1,2}(0,T)`，弱导数 `v = 0`），
`U = 1_{(0,T)}` 的零延拓，则 `U_ε(t) = (ρ_ε * U)(t) = ∫_{t-1}^{t} ρ_ε`，故

`U_ε'(t) = ρ_ε(t) - ρ_ε(t-1) = ρ_ε(t)`（`t ∈ (0,T)`、`T > ε`），

而 `(ρ_ε * v)(t) = 0`。于是 `ι(U_ε'(t)) - (ρ_ε * F)(t) = ρ_ε(t) ≠ 0` 对一切
`t ∈ (0,ε)` 成立 —— 在**正测度**集上不相等。边界处的跳跃贡献恰是
`ρ_ε(t)·ι(U(0))` 与 `ρ_ε(t-T)·ι(U(T))`。

## 三、本文件交付的正确结论

等式在离开边界层的区间上成立：对 `t ∈ (ε, T - ε)`，

`ι(U_ε'(t)) = ∫_{s ∈ (0,T)} ρ_ε(t - s) • F(s) ds`。

证明**不需要**变分法基本引理：直接把 `HasWeakDerivTime` 的检验函数取为
`φ(s) = ρ_ε(t - s)`。它是 `C^∞`、紧支撑；`t ∈ (ε, T-ε)` 时
`Function.support φ ⊆ (0,T)`（因为 `ρ_ε(s) ≠ 0 ⇒ |s| ≤ ε`），于是弱导数定义可用；
再用 `ι` 与 Bochner 积分交换把左端认成 `ι(U_ε'(t))`
（`U_ε'` 的积分表示来自 `MollifyDeriv.lean`）。

**编码注意**（`TODO(statement fixed)`）：在本版 mathlib 中，
`ContinuousLinearMap.integral_comp_comm` 不能直接用在
`osp_gelfandEmbed Ω : V →L[ℝ] V*` 上（`V = ↥(h1zSub Ω)` 的 `AddCommMonoid`/`Module`
实例与类型类合成给出的实例不同，`isDefEq` 判定发散）。
本文件把它拆成两步：`h1zToL2`（值域 `L2 Ω`）与 `h1zL2ToDual`（定义域 `L2 Ω`），
两步的域/值域实例都是规范的，见第一节的 `osp_gelfandEmbed_integral_smul`。

## 四、边界层的真正困难（本轮审计结论，必须记录）

上述等式**不能**升级为 `(0,T)` 上的 a.e. 等式，而 Cauchy 估计需要整个 `(0,T)`。
在边界层 `(0,ε)` 上修正项 `ρ_ε(t)·ι(U(0))` 的 `L²` 范数是
`ε^{-\frac{1}{2}}‖ρ‖_{L²(0,1)}‖ι(U(0))‖`（发散），故**零延拓磨光在 `L²(0,T;V*)` 中
不收敛到 `u'`**：同一标量反例给出
`‖U_ε'‖²_{L²(0,T)} = ∫₀^ε ρ_ε(t)² dt = ε^{-1}∫₀^1 ρ² → ∞` 而 `u' = 0`。

进一步，`C_c^∞(0,T;V)` 在 `W^{1,2}(0,T;V,V*)` 中**不稠密**（只稠密于
`W^{1,2}_0`）：若 `u_n ∈ C_c^∞(0,T)` 且 `‖u_n - 1_{(0,T)}‖_{L²} → 0`，
则 `u_n` 必须在一个宽度 `a_n → 0` 的区间 `(0,a_n)` 内由 `0` 升到 `1`，而

`1 = (∫₀^{a_n} u_n')² ≤ a_n ∫₀^{a_n} |u_n'|²`，

与 `∫|u_n'|² → 0`、`a_n → 0` 矛盾。因此「磨光 + `W^{1,2}` Cauchy 列」这一
标准路线在边界处需要额外的（真实的）工作，不能靠零延拓磨光的 `L²(0,T;V*)` 收敛性。
详见 `moreCalculus` docstring 的第九轮审计段。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

namespace otherSpaces

variable {n : ℕ}

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000
-- 本文件的 `haveI` 只用于有限测度实例，风格 linter 无意义
set_option linter.style.haveILetI false

/-! ## 一、`ι` 与 `V` 值 Bochner 积分交换

`h1zToL2 : V →L[ℝ] L²(Ω)`、`h1zL2ToDual : L²(Ω) →L[ℝ] V*` 的域/值域实例都是
规范形式，故 `ContinuousLinearMap.integral_comp_comm` 直接可用；把它们拼接即得
`ι = h1zL2ToDual ∘ h1zToL2` 的积分交换。 -/

/-- `h1zToL2` 与 `f • U` 型 `V` 值积分交换。 -/
theorem osp_h1zToL2_integral_comp {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℝ → ℝ} {U : ℝ → H1ZeroSpace Ω}
    (hint : Integrable (fun s => f s • U s) volume) :
    h1zToL2 Ω (∫ s, f s • U s) = ∫ s, f s • h1zToL2 Ω (U s) := by
  rw [(ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := L2 Ω) (h1zToL2 Ω) hint).symm]
  refine integral_congr_ae (Eventually.of_forall (fun s => ?_))
  dsimp only
  exact (h1zToL2 Ω).map_smul _ _

/-- `h1zL2ToDual` 与 `L²` 值积分交换。 -/
theorem osp_h1zL2ToDual_integral_comp {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g : ℝ → L2 Ω} (hg : Integrable g volume) :
    h1zL2ToDual Ω (∫ s, g s) = ∫ s, h1zL2ToDual Ω (g s) :=
  (ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
    (Fₗ := H1ZeroSpace Ω →L[ℝ] ℝ) (h1zL2ToDual Ω) hg).symm

/-- **`ι` 与 `f • U` 型 `V` 值积分交换**：
`ι(∫ s, f(s) • U(s)) = ∫ s, f(s) • ι(U(s))`。

这是第三节「导数搬移」的第一步。 -/
theorem osp_gelfandEmbed_integral_smul {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℝ → ℝ} {U : ℝ → H1ZeroSpace Ω}
    (hint : Integrable (fun s => f s • U s) volume) :
    osp_gelfandEmbed Ω (∫ s, f s • U s) = ∫ s, f s • osp_gelfandEmbed Ω (U s) := by
  have hintL2 : Integrable (fun s => f s • h1zToL2 Ω (U s)) volume := by
    refine ((h1zToL2 Ω).integrable_comp hint).congr ?_
    filter_upwards with s
    exact ((h1zToL2 Ω).map_smul _ _).symm
  calc osp_gelfandEmbed Ω (∫ s, f s • U s)
      = h1zL2ToDual Ω (h1zToL2 Ω (∫ s, f s • U s)) := rfl
    _ = h1zL2ToDual Ω (∫ s, f s • h1zToL2 Ω (U s)) := by
          rw [osp_h1zToL2_integral_comp hint]
    _ = ∫ s, h1zL2ToDual Ω (f s • h1zToL2 Ω (U s)) :=
          osp_h1zL2ToDual_integral_comp hintL2
    _ = ∫ s, f s • h1zL2ToDual Ω (h1zToL2 Ω (U s)) := by
          refine integral_congr_ae (Eventually.of_forall (fun s => ?_))
          dsimp only
          exact (h1zL2ToDual Ω).map_smul _ _
    _ = ∫ s, f s • osp_gelfandEmbed Ω (U s) := rfl

/-! ## 二、导数核的磨光积分可积性（`|ρ| ≤ M` 版本）

`MollifyDeriv.lean` 的 `osp_integrable_ospTimeMollify` 要求核非负，求导后的核
`deriv (ospKernel ε)` 不满足；这里补上只用 `|ρ| ≤ M` 的版本。 -/

/-- **磨光积分可积（绝对值界版本）**：`ρ` 满足 `|ρ| ≤ M`、在半径 `r` 外为零、连续，
`U ∈ L²(ℝ;X)`，则 `s ↦ ρ (t-s) • U s` 可积。

证明与 `osp_integrable_ospTimeMollify` 相同：控制函数取 `I = Icc (t-r) (t+r)` 上的
`M * ‖U s‖`，区间外 `ρ (t-s) = 0`。 -/
theorem osp_integrable_ospTimeMollify_abs {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X]
    {ρ : ℝ → ℝ} {U : ℝ → X} {r M : ℝ} (hr : 0 ≤ r)
    (hρle : ∀ h, |ρ h| ≤ M)
    (hρsupp : ∀ h : ℝ, r < |h| → ρ h = 0) (hρc : Continuous ρ)
    (hU : MemLp U 2 volume) (t : ℝ) :
    Integrable (fun s => ρ (t - s) • U s) volume := by
  classical
  set I : Set ℝ := Set.Icc (t - r) (t + r) with hIdef
  have hImeas : MeasurableSet I := measurableSet_Icc
  have hIfin : volume I < ∞ := hIdef ▸ isCompact_Icc.measure_lt_top
  have hL2I : MemLp U 2 (volume.restrict I) := hU.mono_measure Measure.restrict_le_self
  have hL1I : Integrable (fun s => ‖U s‖) (volume.restrict I) := by
    haveI : IsFiniteMeasure (volume.restrict I) := ⟨by simpa using hIfin⟩
    exact hL2I.norm.integrable (by norm_num)
  have hσzero : ∀ s, s ∉ I → ρ (t - s) = 0 := by
    intro s hs
    apply hρsupp
    rw [hIdef, Set.mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · rw [abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_neg (by linarith)]
      linarith
  have hdom : Integrable (I.indicator (fun s => M * ‖U s‖)) volume :=
    (integrable_indicator_iff hImeas).mpr (hL1I.const_mul M)
  have hσc : Continuous fun s : ℝ => ρ (t - s) :=
    hρc.comp (continuous_const.sub continuous_id)
  refine Integrable.mono' hdom (hσc.aestronglyMeasurable.smul hU.aestronglyMeasurable) ?_
  filter_upwards with s
  by_cases hs : s ∈ I
  · rw [Set.indicator_of_mem hs, norm_smul]
    exact mul_le_mul_of_nonneg_right (hρle (t - s)) (norm_nonneg (U s))
  · rw [Set.indicator_of_notMem hs, hσzero s hs, zero_smul, norm_zero]

/-! ## 三、磨光核的支撑与光滑性 -/

/-- `ospKernel ε` 具有紧支撑（支在 `closedBall 0 ε` 内）。 -/
theorem ospKernel_hasCompactSupport {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (ospKernel ε) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) ε) ?_
  intro h hh
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hh
  exact ospKernel_eq_zero_of_rOut_lt hε hh

/-- `t ∈ (ε, T-ε)` 时，反射平移后的核 `s ↦ ospKernel ε (t - s)` 的支集含于 `(0,T)`。

这是**边界层条件**的精确形式：`ρ_ε` 的支半径是 `ε`，故 `|t - s| ≤ ε` 与
`ε < t < T - ε` 一起给出 `0 < s < T`。 -/
theorem ospKernel_comp_sub_support_subset {T ε t : ℝ} (hε : 0 < ε)
    (ht : t ∈ Set.Ioo ε (T - ε)) :
    Function.support (fun s : ℝ => ospKernel ε (t - s)) ⊆ Set.Ioo 0 T := by
  intro s hs
  rw [Function.mem_support] at hs
  have hdist : |t - s| ≤ ε := by
    by_contra hc
    rw [not_le] at hc
    exact hs (ospKernel_eq_zero_of_rOut_lt hε hc)
  rw [abs_le] at hdist
  exact ⟨by linarith [hdist.1, ht.1], by linarith [hdist.2, ht.2]⟩

/-- 反射平移后的核是 `C^∞`。 -/
theorem ospKernel_comp_sub_contDiff {ε t : ℝ} :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun s : ℝ => ospKernel ε (t - s)) :=
  osp_contDiff_comp_sub (ospKernel_contDiff ε) t

/-- **反射平移后的核的导数**：`d/ds [ρ(t - s)] = -ρ'(t - s)`。 -/
theorem ospKernel_deriv_comp_sub {ε t s : ℝ} :
    deriv (fun s : ℝ => ospKernel ε (t - s)) s = -deriv (ospKernel ε) (t - s) := by
  have h1 : HasDerivAt (fun s : ℝ => t - s) (-1) s :=
    (hasDerivAt_id s).const_sub t
  have h2 : HasDerivAt (ospKernel ε) (deriv (ospKernel ε) (t - s)) (t - s) :=
    ((ospKernel_contDiff ε).differentiable (by simp) (t - s)).hasDerivAt
  have h3 : HasDerivAt (fun s : ℝ => ospKernel ε (t - s))
      (deriv (ospKernel ε) (t - s) * -1) s := h2.comp s h1
  rw [h3.deriv]
  ring

/-- **`V*` 上的标量符号搬移**：`(-c) • L = -(c • L)`。

`V* = H1ZeroSpace Ω →L[ℝ] ℝ` 的 `SMul`/`AddGroup` 实例在本版 mathlib 中与类型类合成
给出的实例不同，`neg_smul` / `sum_smul` 一类引理无法直接匹配（与
`osp_gelfandEmbed Ω` 上 `ContinuousLinearMap.integral_comp_comm` 失效同源）。
这里用算子范数的 `ext` 加标量运算绕开：两边在任意 `W` 上求值后是实数的 `ring` 恒等式。 -/
theorem osp_vstar_neg_smul {Ω : Set (EuclideanSpace ℝ (Fin n))} (c : ℝ)
    (L : H1ZeroSpace Ω →L[ℝ] ℝ) : (-c) • L = -(c • L) := by
  refine ContinuousLinearMap.ext (fun W => ?_)
  simp only [neg_apply, smul_apply, smul_eq_mul]
  ring

/-! ## 四、主定理：`ι (U_ε'(t)) = ∫ ρ_ε(t-s) • F(s)`（`t ∈ (ε, T-ε)`） -/

/-- **磨光曲线 `V` 值导数的 `V*` 像等于 `V*` 值弱导数的磨光**（离开边界层）。

设 `u ∈ L²(0,T;H^1_0)`、`v ∈ L²(0,T;H^{-1})`、`v` 是 `u` 的时间弱导数，
`ε > 0`、`t ∈ (ε, T - ε)`。则

`ι(U_ε'(t)) = ∫_{s ∈ (0,T)} ρ_ε(t - s) • F(s) ds`，

其中 `U_ε' = h1zMollifyTime T (deriv (ospKernel ε)) u`（`V` 值导数）、
`ι = osp_gelfandEmbed`、`F(s) = h1zVStarRep Ω (v s)`。

**证明**（三步）：

1. `U_ε'(t) = ∫ s, ρ_ε'(t-s) • U(s) ds`（`V` 值 Bochner 积分，`U` 为零延拓），
   故由 `osp_gelfandEmbed_integral_smul` 得
   `ι(U_ε'(t)) = ∫ s, ρ_ε'(t-s) • ι(U(s)) ds`；
   再用零延拓改写为 `s ∈ (0,T)` 上的积分；
2. 取检验函数 `φ(s) = ρ_ε(t - s)`（`C^∞`、紧支撑、`supp φ ⊆ (0,T)`，见
   `ospKernel_comp_sub_support_subset`），对 `h1z_gelfand_hasWeakDerivTime` 用弱导数定义：
   `∫_{s∈(0,T)} (-ρ_ε'(t-s)) • ι(U(s)) = -∫_{s∈(0,T)} ρ_ε(t-s) • F(s)`；
3. 移项即得。

**注意**：`t ∈ (0,ε)` 时等式**不成立**（边界层修正项 `ρ_ε(t)·ι(U(0))`），
见文件头的反例与 `moreCalculus` 的第九轮审计段。 -/
theorem h1z_gelfand_mollifyTime_deriv_eq
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    (hderiv : HasWeakDerivTimeHneg1 Ω T u v)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Set.Ioo ε (T - ε)) :
    osp_gelfandEmbed Ω
        (h1zMollifyTime (n := n) (Ω := Ω) T (deriv (ospKernel ε)) u t) =
      ∫ s in Set.Ioo 0 T, ospKernel ε (t - s) • h1zVStarRep Ω (v s) := by
  classical
  obtain ⟨M', hM'⟩ := ospKernel_deriv_bound hε
  have hU₀mem : MemLp (ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s))) 2 volume :=
    osp_memLp_ospTimeZeroExtend_iff.mpr (h1z_memLpTime_h1zMkTime hu)
  have hρ'c : Continuous (deriv (ospKernel ε)) :=
    (ospKernel_contDiff ε).continuous_deriv (by simp)
  have hρ'supp : ∀ h : ℝ, ε < |h| → deriv (ospKernel ε) h = 0 :=
    fun h hh => ospKernel_deriv_eq_zero hε hh
  have hint : Integrable (fun s => deriv (ospKernel ε) (t - s) •
      ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)) s) volume :=
    osp_integrable_ospTimeMollify_abs hε.le hM' hρ'supp hρ'c hU₀mem t
  -- 第一步：`ι` 与 Bochner 积分交换
  have hstep1 : osp_gelfandEmbed Ω
        (h1zMollifyTime (n := n) (Ω := Ω) T (deriv (ospKernel ε)) u t) =
      ∫ s, deriv (ospKernel ε) (t - s) •
        osp_gelfandEmbed Ω (ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)) s) := by
    rw [h1zMollifyTime_apply]
    exact osp_gelfandEmbed_integral_smul hint
  -- 第二步：把积分限制到 `(0,T)`（零延拓在区间外为零）
  have hstep2 : (∫ s, deriv (ospKernel ε) (t - s) •
        osp_gelfandEmbed Ω (ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)) s)) =
      ∫ s in Set.Ioo 0 T,
        deriv (ospKernel ε) (t - s) • osp_gelfandEmbed Ω (h1zMkTime Ω (u s)) := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall (fun s => ?_))
    dsimp only
    by_cases hs : s ∈ Set.Ioo 0 T
    · rw [ospTimeZeroExtend_of_mem hs, Set.indicator_of_mem hs]
    · rw [ospTimeZeroExtend_of_notMem hs, Set.indicator_of_notMem hs, map_zero, smul_zero]
  -- 第三步：检验函数 `φ(s) = ρ_ε(t - s)` 代入弱导数定义
  have hweak := h1z_gelfand_hasWeakDerivTime hu hv hderiv
    (fun s : ℝ => ospKernel ε (t - s)) (ospKernel_comp_sub_contDiff (ε := ε) (t := t))
    (osp_hasCompactSupport_comp_sub (ospKernel_hasCompactSupport hε) t)
    (ospKernel_comp_sub_support_subset hε ht)
  -- 把 `φ'` 换成 `-ρ_ε'`
  have hswap : (∫ s in Set.Ioo 0 T,
        deriv (ospKernel ε) (t - s) • osp_gelfandEmbed Ω (h1zMkTime Ω (u s))) =
      -∫ s in Set.Ioo 0 T,
        deriv (fun s : ℝ => ospKernel ε (t - s)) s •
          osp_gelfandEmbed Ω (h1zMkTime Ω (u s)) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall (fun s => ?_))
    dsimp only
    rw [ospKernel_deriv_comp_sub, osp_vstar_neg_smul, neg_neg]
  calc osp_gelfandEmbed Ω
        (h1zMollifyTime (n := n) (Ω := Ω) T (deriv (ospKernel ε)) u t)
      = ∫ s, deriv (ospKernel ε) (t - s) •
          osp_gelfandEmbed Ω (ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s)) s) := hstep1
    _ = ∫ s in Set.Ioo 0 T,
          deriv (ospKernel ε) (t - s) • osp_gelfandEmbed Ω (h1zMkTime Ω (u s)) := hstep2
    _ = -∫ s in Set.Ioo 0 T,
          deriv (fun s : ℝ => ospKernel ε (t - s)) s •
            osp_gelfandEmbed Ω (h1zMkTime Ω (u s)) := hswap
    _ = -(-(∫ s in Set.Ioo 0 T, ospKernel ε (t - s) • h1zVStarRep Ω (v s))) := by rw [hweak]
    _ = ∫ s in Set.Ioo 0 T, ospKernel ε (t - s) • h1zVStarRep Ω (v s) := neg_neg _

/-! ## 五、`V*` 范数形式与积分估计 -/

/-- **`V*` 范数形式**：`h1zVStarNorm Ω (U_ε'(t))` 在 `t ∈ (ε,T-ε)` 处等于
磨光后的 `V*` 值弱导数的范数。 -/
theorem h1z_vstarNorm_mollifyTime_deriv_eq
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    (hderiv : HasWeakDerivTimeHneg1 Ω T u v)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Set.Ioo ε (T - ε)) :
    h1zVStarNorm Ω (h1zMollifyTime (n := n) (Ω := Ω) T (deriv (ospKernel ε)) u t) =
      ‖∫ s in Set.Ioo 0 T, ospKernel ε (t - s) • h1zVStarRep Ω (v s)‖ :=
  congrArg norm (h1z_gelfand_mollifyTime_deriv_eq hu hv hderiv hε ht)

end otherSpaces

end LeanProject.PDE
