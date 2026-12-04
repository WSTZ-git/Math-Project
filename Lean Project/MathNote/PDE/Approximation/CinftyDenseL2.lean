import Mathlib
import MathNote.PDE.TimeCalculus.OtherSpaces
import MathNote.PDE.WeakDeriv.Completeness
import MathNote.PDE.TimeCalculus.HmSpace

/-!
# `C_c^∞(Ω)` 在 `L²(Ω)` 中稠密

对应 Evans《偏微分方程》第 5 章 §5.9：`betterSpaceMap` 的证明需要把
`HasWeakDerivTimeAgainst`（只对 `w ∈ C_c^∞(Ω)` 检验的恒等式）延拓到
`w ∈ H^1(Ω)` / `w ∈ L²(Ω)`。延拓的第一步是「试验函数在 `L²(Ω)` 中稠密」。

## 路线

工程内原本没有这一条（`MemLp.exists_smooth_hasCompactSupport_sub_le` 只给
**整体** `volume` 上的逼近，逼近函数的支撑不受 `Ω` 约束）。本文的路线**不做**
「紧集穷竭 `Ω` + 单调收敛」那套测度论证，而是用「先整体逼近、再用截断函数修正」：

1. 把 `f ∈ L²(Ω)` 零延拓成 `F = Ω.indicator f ∈ L²(ℝⁿ)`；
2. 用 `MemLp.exists_smooth_hasCompactSupport_sub_le` 得光滑紧支撑 `g`，使
   `eLpNorm (F - g) 2 volume ≤ ε/2`；
3. `g` 的支撑 `tsupport g` 紧，但它未必含于 `Ω`。取「过渡带」
   `T_k = thickening (1/(k+1)) Ωᶜ ∩ Ω ∩ tsupport g`：它在 `Ω` 内、随 `k` 单调减、
   交为空集，故 `volume (T_k) → 0`（`hmz_volume_band_tendsto_zero`，用
   `tendsto_measure_iInter_atTop`）；
4. 取截断函数 `ζ ∈ C_c^∞(Ω)`（`hmz_cutoff_of_compact`），它在
   `K_k = tsupport g ∩ (thickening (1/(k+1)) Ωᶜ)ᶜ` 上恒为 `1`；
5. 令 `ψ = ζ * g`。在 `Ω` 上分解
   `f - ψ = (F - g) + (1 - ζ) * g`；
   第二项只在过渡带 `T_k` 上非零、且被 `M = max C 0` 一致界住，故
   `eLpNorm ((1-ζ)g) 2 (restrict Ω) ≤ M * (volume (T_k))^(\frac{1}{2})`。
   取 `k` 使后者 `≤ ε/2` 即完成。

## 关键引理

* `hmz_bump_of_mem_open`：开集内每点有光滑 bump（在某个闭球上恒 `1`、支撑含于开集）；
* `hmz_cutoff_of_compact`：紧集 `K ⊆ Ω`（`Ω` 开）上的截断函数 `ζ ∈ C_c^∞(Ω)`，
  在 `K` 上恒 `1`、取值于 `[0,1]`（用有限个 bump 的乘积 `1 - ∏(1-gᵢ)` 构造）；
* `hmz_volume_band_tendsto_zero`：过渡带的测度趋于零；
* `hmz_testFunction_dense_L2`：主定理；
* `hmz_testFunction_dense_L2_class`：`L²(Ω)` 的**类**版本（`f : L2 Ω`）；
* `hmz_ae_eq_zero_of_forall_testFunction_integral`：**变分法基本引理（`L²` 形式）**——
  与一切试验函数的积分都为零的 `L²(Ω)` 函数必 `a.e.` 为零（稠密性 + 内积连续性的组合）；
* `hmz_memLpTime_h1ZeroLp`：`MemL2HmTime` 的零阶分量属于 `MemLpTime 2 T`，
  即 `t ↦ [u t]` 是取值于 `L²(Ω)` 的 `L²(0,T)` 函数（解析主体的编码层第一步）。

## 与 `betterSpaceMap` 的关系（第三轮审计，2026-11-28）

* `MemL2HmTime`（`OtherSpaces.lean`）本轮已按 `TODO(statement fixed)` 补上
  `AEStronglyMeasurable (fun t => h1ZeroLp Ω (u t)) (volume.restrict (Ioo 0 T))`，
  即零阶类 `t ↦ [u t] ∈ L²(Ω)` 的强可测性；本文的稠密性则为
  `betterSpaceMap` 所需的「试验函数延拓」提供地基。
* `betterSpaceMap` 本身**仍保留 `sorry`（未结题）**。剩余阻塞（精确到可操作层面）：
  1. 各阶弱导数类 `t ↦ [D^α u t]` 的强可测性（`1 ≤ |α| ≤ m+1`）——本轮只补了零阶，
     且它不能由现有条件推出；
  2. 空间/时间弱导数的交换（把 `HasWeakDerivTimeAgainst` 用到检验函数 `D^α w` 上再分部积分）；
  3. `m = 1` 三元组的可用形式（`H1ZeroTriple.lean` 的 `h1z_energy_estimate` 等 +
     `moreCalculus`，后者仍由另一路工作补齐）；
  4. 把各 `α` 的 `C([0,T];L²)` 连续代表元拼成逐点函数 `ut` 并证 `MemCTimeHm Ω T (m+1) ut`
     与极大值估计。
* **文档注记**：`betterSpaceMap` 的 docstring 中「陈述层缺口」一段写于本轮加强之前，
  其中「`MemL2HmTime` 不含 `t ↦ [u t]` 的强可测性、须先加强假设」的说法已被本轮取代；
  权威定义见 `OtherSpaces.MemL2HmTime`（现含第三条 `AEStronglyMeasurable`）。

## 状态

零 `sorry`、零 `axiom`。
-/

set_option maxHeartbeats 1000000

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-! ## 一、开集中一点处的光滑 bump -/

/-- 开集 `Ω` 中每一点 `y` 处存在光滑 bump `g`：`g` 在某个以 `y` 为心、半径 `r > 0` 的
闭球上恒等于 `1`，支撑含于 `Ω`，取值于 `[0,1]`，且紧支撑。

（与 `Exercises.lean` 的 `exercise3_bump_of_mem_open` 同一构造；此处独立给出，
避免让本文依赖习题文件。） -/
theorem hmz_bump_of_mem_open {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) :
    ∃ (g : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ), 0 < r ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω ∧
      (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧
      ∀ x ∈ Metric.closedBall y r, g x = 1 := by
  obtain ⟨ε, hε, hεs⟩ := (Metric.isOpen_iff.mp hΩ) y hy
  let f : ContDiffBump y := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  have hro : f.rOut = ε / 2 := rfl
  refine ⟨f, ε / 4, by linarith, ContDiffBump.contDiff f, ContDiffBump.hasCompactSupport f,
    ?_, ?_, ?_, ?_⟩
  · rw [ContDiffBump.tsupport_eq f, hro]
    exact (Metric.closedBall_subset_ball (by linarith)).trans hεs
  · exact fun x => ContDiffBump.nonneg f (x := x)
  · exact fun x => ContDiffBump.le_one f (x := x)
  · intro x hx
    exact ContDiffBump.one_of_mem_closedBall f hx

/-! ## 二、紧集 `K ⊆ Ω` 上的截断函数 -/

/-- **紧集上的截断函数**：设 `Ω` 开、`K` 紧、`K ⊆ Ω`，则存在 `ζ ∈ C_c^∞(Ω)`，
`0 ≤ ζ ≤ 1`，且在 `K` 上 `ζ ≡ 1`。

构造：对每个 `y ∈ K` 取 bump `g_y`（在 `closedBall y (r y)` 上恒 `1`、
`tsupport ⊆ Ω`），紧性给出有限子覆盖 `t`，令 `ζ = 1 - ∏_{y∈t} (1 - g_y)`。
在 `K` 上某个 `g_y = 1`，故乘积为零；`ζ` 的支撑含于 `⋃_{y∈t} tsupport (g_y)`，
后者紧且含于 `Ω`。 -/
theorem hmz_cutoff_of_compact {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ ζ : EuclideanSpace ℝ (Fin n) → ℝ,
      TestFunction Ω ζ ∧ (∀ x ∈ K, ζ x = 1) ∧ (∀ x, 0 ≤ ζ x) ∧ (∀ x, ζ x ≤ 1) := by
  classical
  have hex : ∀ y : ↥K, ∃ (g : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ), 0 < r ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω ∧
      (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧
      ∀ x ∈ Metric.closedBall (y : EuclideanSpace ℝ (Fin n)) r, g x = 1 :=
    fun y => hmz_bump_of_mem_open hΩ (hKΩ y.2)
  choose g r hpos hcd hcs hts hnn hle hone using hex
  have hcov : K ⊆ ⋃ y : ↥K, Metric.ball (y : EuclideanSpace ℝ (Fin n)) (r y) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hpos ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun y : ↥K => Metric.ball (y : EuclideanSpace ℝ (Fin n)) (r y))
    (fun _ => Metric.isOpen_ball) hcov
  have hprod : ∀ (s : Finset ↥K) (x : EuclideanSpace ℝ (Fin n)),
      (0 : ℝ) ≤ ∏ y ∈ s, (1 - g y x) ∧ (∏ y ∈ s, (1 - g y x)) ≤ 1 := by
    intro s x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have h1 : (0 : ℝ) ≤ 1 - g a x := by linarith [hle a x]
        have h2 : (1 : ℝ) - g a x ≤ 1 := by linarith [hnn a x]
        refine ⟨mul_nonneg h1 ih.1, ?_⟩
        calc (1 - g a x) * ∏ y ∈ s, (1 - g y x) ≤ 1 * (∏ y ∈ s, (1 - g y x)) :=
              mul_le_mul_of_nonneg_right h2 ih.1
          _ = ∏ y ∈ s, (1 - g y x) := one_mul _
          _ ≤ 1 := ih.2
  have hcont : ∀ (s : Finset ↥K),
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ∏ y ∈ s, (1 - g y x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const (c := (1 : ℝ))
    | insert a s ha ih =>
        have hfun : (fun x : EuclideanSpace ℝ (Fin n) => ∏ y ∈ insert a s, (1 - g y x))
            = fun x => (1 - g a x) * ∏ y ∈ s, (1 - g y x) := by
          funext x
          rw [Finset.prod_insert ha]
        rw [hfun]
        exact (contDiff_const.sub (hcd a)).mul ih
  have hsupp : Function.support (fun x => 1 - ∏ y ∈ t, (1 - g y x))
      ⊆ ⋃ y ∈ t, tsupport (g y) := by
    intro x hx
    by_contra hcon
    have hzero : ∀ y ∈ t, g y x = 0 := by
      intro y hyt
      by_contra hgy
      have hmem : x ∈ tsupport (g y) :=
        subset_tsupport (g y) (by simpa [Function.mem_support] using hgy)
      exact hcon (Set.mem_iUnion₂.mpr ⟨y, hyt, hmem⟩)
    refine hx ?_
    have hP : (∏ y ∈ t, (1 - g y x)) = 1 :=
      Finset.prod_eq_one fun y hyt => by rw [hzero y hyt]; ring
    show 1 - ∏ y ∈ t, (1 - g y x) = 0
    rw [hP]
    ring
  have hclosed : IsClosed (⋃ y ∈ t, tsupport (g y)) :=
    t.finite_toSet.isClosed_biUnion (fun y _ => isClosed_tsupport (g y))
  have hKc : IsCompact (⋃ y ∈ t, tsupport (g y)) :=
    t.finite_toSet.isCompact_biUnion (fun y _ => hcs y)
  refine ⟨fun x => 1 - ∏ y ∈ t, (1 - g y x), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact contDiff_const.sub (hcont t)
  · exact HasCompactSupport.of_support_subset_isCompact hKc hsupp
  · exact (closure_minimal hsupp hclosed).trans (Set.iUnion₂_subset fun y _ => hts y)
  · intro x hx
    obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (ht hx)
    have hgy : g y x = 1 := hone y x (Metric.ball_subset_closedBall hxy)
    have hP : (∏ y ∈ t, (1 - g y x)) = 0 := Finset.prod_eq_zero hyt (by rw [hgy]; ring)
    show 1 - ∏ y ∈ t, (1 - g y x) = 1
    rw [hP]
    ring
  · intro x
    exact sub_nonneg.mpr (hprod t x).2
  · intro x
    exact sub_le_self _ (hprod t x).1

/-! ## 三、过渡带的测度趋于零 -/

/-- **过渡带的测度趋于零**。设 `Ω` 开、`g` 紧支撑，令
`T_k = thickening (1/(k+1)) Ωᶜ ∩ Ω ∩ tsupport g`。则 `volume (T_k) → 0`。

`T_k` 是递减序列，交集为空：若 `x` 属于所有 `T_k`，则 `x ∈ Ω` 且
`dist x Ωᶜ = 0`，即 `x ∈ closure Ωᶜ = Ωᶜ`，矛盾。`T_0` 的测度有限
（含于紧集 `tsupport g`），故由测度的上连续性（`tendsto_measure_iInter_atTop`）
得 `volume (T_k) → volume ∅ = 0`。 -/
theorem hmz_volume_band_tendsto_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hgsupp : HasCompactSupport g) :
    Tendsto (fun k : ℕ =>
      volume (Metric.thickening (1 / ((k : ℝ) + 1)) (Ωᶜ) ∩ Ω ∩ tsupport g))
      atTop (𝓝 0) := by
  classical
  have hmeas : ∀ k : ℕ, NullMeasurableSet
      (Metric.thickening (1 / ((k : ℝ) + 1)) (Ωᶜ) ∩ Ω ∩ tsupport g) volume := fun k =>
    ((Metric.isOpen_thickening.measurableSet.inter hΩ.measurableSet).inter
      (isClosed_tsupport g).measurableSet).nullMeasurableSet
  have hanti : Antitone (fun k : ℕ =>
      Metric.thickening (1 / ((k : ℝ) + 1)) (Ωᶜ) ∩ Ω ∩ tsupport g) := by
    intro i j hij x hx
    refine ⟨⟨Metric.thickening_mono ?_ (Ωᶜ) hx.1.1, hx.1.2⟩, hx.2⟩
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hle : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by
      have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      linarith
    exact one_div_le_one_div_of_le hi hle
  have hfin : ∃ i : ℕ, volume
      (Metric.thickening (1 / ((i : ℝ) + 1)) (Ωᶜ) ∩ Ω ∩ tsupport g) ≠ ⊤ := by
    refine ⟨0, ?_⟩
    have hsub : Metric.thickening (1 / ((0 : ℕ) + 1 : ℝ)) (Ωᶜ) ∩ Ω ∩ tsupport g
        ⊆ tsupport g := Set.inter_subset_right
    exact ne_top_of_le_ne_top hgsupp.isCompact.measure_lt_top.ne (measure_mono hsub)
  have hinter : (⋂ k : ℕ,
      Metric.thickening (1 / ((k : ℝ) + 1)) (Ωᶜ) ∩ Ω ∩ tsupport g) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hxall := Set.mem_iInter.mp hx
    have hxΩ : x ∈ Ω := (hxall 0).1.2
    have hxcl : x ∈ closure (Ωᶜ) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨z, hz, hdist⟩ := Metric.mem_thickening_iff.mp (hxall k).1.1
      exact ⟨z, hz, lt_of_lt_of_le hdist hk.le⟩
    rw [hΩ.isClosed_compl.closure_eq] at hxcl
    exact hxcl hxΩ
  have hlim := tendsto_measure_iInter_atTop (μ := volume)
    (s := fun k : ℕ => Metric.thickening (1 / ((k : ℝ) + 1)) (Ωᶜ) ∩ Ω ∩ tsupport g)
    hmeas hanti hfin
  rw [hinter, measure_empty] at hlim
  exact hlim

/-! ## 四、`C_c^∞(Ω)` 在 `L²(Ω)` 中稠密 -/

/-- **`C_c^∞(Ω)` 在 `L²(Ω)` 中稠密**（`Ω` 开，`f` 为 `L²(Ω)` 的任一代表元）。

对任意 `ε > 0`，存在试验函数 `ψ ∈ C_c^∞(Ω)` 使
`eLpNorm (f - ψ) 2 (volume.restrict Ω) ≤ ε`。 -/
theorem hmz_testFunction_dense_L2 {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      TestFunction Ω ψ ∧ eLpNorm (f - ψ) 2 (volume.restrict Ω) ≤ ENNReal.ofReal ε := by
  classical
  -- 第一步：零延拓属于整体的 `L²(ℝⁿ)`
  have hF : MemLp (Ω.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hf
  -- 第二步：整体光滑紧支撑逼近（误差 `ε/2`）
  obtain ⟨g, hgsupp, hgcd, hgest⟩ :=
    LeanProject.PDE.MemLp.exists_smooth_hasCompactSupport_sub_le (p := 2)
      (by simp) (by norm_num) hF (show (0 : ℝ) < ε / 2 by linarith)
  -- `g` 的一致界
  obtain ⟨C, hC⟩ := hgsupp.exists_bound_of_continuous hgcd.continuous
  set M : ℝ := max C 0 with hMdef
  have hMnn : 0 ≤ M := le_max_right _ _
  have hM : ∀ x, ‖g x‖ ≤ M := fun x => (hC x).trans (le_max_left _ _)
  -- 第三步：过渡带的测度趋于零，取足够小的一条
  have hband : Tendsto (fun k : ℕ =>
      volume (Metric.thickening (1 / ((k : ℝ) + 1)) (Ωᶜ) ∩ Ω ∩ tsupport g))
      atTop (𝓝 0) := hmz_volume_band_tendsto_zero (Ω := Ω) hΩ hgsupp
  have hbandreal : Tendsto (fun k : ℕ =>
      (volume (Metric.thickening (1 / ((k : ℝ) + 1)) (Ωᶜ) ∩ Ω ∩ tsupport g)).toReal)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) ≠ ⊤ := by simp
    have h := (ENNReal.tendsto_toReal h0).comp hband
    simpa [Function.comp_def] using h
  have hlim : Tendsto (fun k : ℕ => M * Real.sqrt
      ((volume (Metric.thickening (1 / ((k : ℝ) + 1)) (Ωᶜ) ∩ Ω ∩ tsupport g)).toReal))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => Real.sqrt
        ((volume (Metric.thickening (1 / ((k : ℝ) + 1)) (Ωᶜ) ∩ Ω ∩ tsupport g)).toReal))
        atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hbandreal
      simpa [Function.comp_def] using h
    have h2 := h1.const_mul M
    simpa using h2
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (by linarith)
  -- 第四步：过渡带之外的紧集上的截断函数
  set Tk : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.thickening (1 / ((k : ℝ) + 1)) (Ωᶜ) ∩ Ω ∩ tsupport g with hTkdef
  set K : Set (EuclideanSpace ℝ (Fin n)) :=
    tsupport g ∩ (Metric.thickening (1 / ((k : ℝ) + 1)) (Ωᶜ))ᶜ with hKdef
  have hKc : IsCompact K := hgsupp.isCompact.inter_right Metric.isOpen_thickening.isClosed_compl
  have hKΩ : K ⊆ Ω := by
    intro x hx
    by_contra hxΩ
    have hxmem : x ∈ Metric.thickening (1 / ((k : ℝ) + 1)) (Ωᶜ) :=
      Metric.self_subset_thickening (by positivity) (Ωᶜ) hxΩ
    exact hx.2 hxmem
  obtain ⟨ζ, hζtest, hζone, hζnn, hζle⟩ := hmz_cutoff_of_compact hΩ hKc hKΩ
  -- 第五步：`ψ = ζ * g` 是试验函数
  have hψ : TestFunction Ω (fun x => ζ x * g x) := by
    refine ⟨hζtest.contDiff.mul hgcd, ?_, ?_⟩
    · exact HasCompactSupport.mul_right hζtest.hasCompactSupport
    · exact tsupport_mul_subset_left.trans hζtest.tsupport_subset
  refine ⟨fun x => ζ x * g x, hψ, ?_⟩
  -- 第六步：误差估计
  have hterm1 : eLpNorm (fun x => Ω.indicator f x - g x) 2 (volume.restrict Ω)
      ≤ ENNReal.ofReal (ε / 2) :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hgest
  have hTkmeas : MeasurableSet Tk := by
    show MeasurableSet
      (Metric.thickening (1 / ((k : ℝ) + 1)) (Ωᶜ) ∩ Ω ∩ tsupport g)
    exact (Metric.isOpen_thickening.measurableSet.inter hΩ.measurableSet).inter
      (isClosed_tsupport g).measurableSet
  have hTknull : NullMeasurableSet Tk (volume.restrict Ω) := hTkmeas.nullMeasurableSet
  have hbTk : volume Tk ≠ ⊤ := by
    have hsub : Tk ⊆ tsupport g := Set.inter_subset_right
    exact ne_top_of_le_ne_top hgsupp.isCompact.measure_lt_top.ne (measure_mono hsub)
  have hterm2 : eLpNorm (fun x => (1 - ζ x) * g x) 2 (volume.restrict Ω)
      ≤ ENNReal.ofReal (ε / 2) := by
    -- `Ω` 上 a.e. 的逐点控制：`|(1-ζ)g| ≤ M · 1_{Tk}`
    have hpt : ∀ᵐ x ∂(volume.restrict Ω),
        ‖(1 - ζ x) * g x‖ ≤ ‖M * Tk.indicator (fun _ => (1 : ℝ)) x‖ := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      by_cases hg : g x = 0
      · rw [hg, mul_zero, norm_zero]
        exact norm_nonneg _
      · have hxg : x ∈ tsupport g := subset_tsupport g (by simpa [Function.mem_support] using hg)
        by_cases hmem : x ∈ Metric.thickening (1 / ((k : ℝ) + 1)) (Ωᶜ)
        · have hxT : x ∈ Tk := ⟨⟨hmem, hx⟩, hxg⟩
          rw [Set.indicator_of_mem hxT]
          have habs : |1 - ζ x| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [hζnn x, hζle x]
          have hnorm : ‖(1 - ζ x) * g x‖ ≤ M := by
            rw [norm_mul, Real.norm_eq_abs]
            calc |1 - ζ x| * ‖g x‖ ≤ 1 * M :=
                  mul_le_mul habs (hM x) (norm_nonneg _) (by linarith)
              _ = M := one_mul M
          calc ‖(1 - ζ x) * g x‖ ≤ M := hnorm
            _ = ‖M * (1 : ℝ)‖ := by rw [mul_one, Real.norm_of_nonneg hMnn]
        · have hxK : x ∈ K := ⟨hxg, hmem⟩
          have hζx : ζ x = 1 := hζone x hxK
          have hzero : (1 - ζ x) * g x = 0 := by rw [hζx]; ring
          have hind : Tk.indicator (fun _ => (1 : ℝ)) x = 0 := by
            rw [Set.indicator_of_notMem]
            intro hxT
            exact hmem hxT.1.1
          rw [hzero, hind, mul_zero]
    have hAES : AEStronglyMeasurable (fun x => (1 - ζ x) * g x) (volume.restrict Ω) :=
      (aestronglyMeasurable_const.sub
        hζtest.contDiff.continuous.aestronglyMeasurable).mul
        hgcd.continuous.aestronglyMeasurable
    calc eLpNorm (fun x => (1 - ζ x) * g x) 2 (volume.restrict Ω)
        ≤ eLpNorm (fun x => M * Tk.indicator (fun _ => (1 : ℝ)) x) 2
            (volume.restrict Ω) := eLpNorm_mono_ae hAES hpt
      _ = ‖M‖ₑ * eLpNorm (Tk.indicator (fun _ => (1 : ℝ))) 2 (volume.restrict Ω) := by
          have hfun : (fun x => M * Tk.indicator (fun _ => (1 : ℝ)) x)
              = M • (Tk.indicator (fun _ => (1 : ℝ))) := by
            funext x
            simp [Pi.smul_apply, smul_eq_mul]
          rw [hfun, eLpNorm_const_smul M _ 2 _]
      _ = ‖M‖ₑ * ((volume.restrict Ω) Tk) ^ (1 / 2 : ℝ) := by
          rw [eLpNorm_indicator_const (c := (1 : ℝ)) hTknull (by norm_num) (by norm_num)]
          norm_num
      _ = ‖M‖ₑ * (volume Tk) ^ (1 / 2 : ℝ) := by
          rw [Measure.restrict_apply hTkmeas]
          rw [Set.inter_eq_left.mpr (by
            show Tk ⊆ Ω
            exact Set.inter_subset_left.trans Set.inter_subset_right)]
      _ ≤ ENNReal.ofReal (ε / 2) := by
          have hksq : M * Real.sqrt (volume Tk).toReal ≤ ε / 2 := by
            have h := hk k le_rfl
            have hnn : (0 : ℝ) ≤ M * Real.sqrt (volume Tk).toReal :=
              mul_nonneg hMnn (Real.sqrt_nonneg _)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
            exact le_of_lt h
          have hpow : (volume Tk) ^ (1 / 2 : ℝ)
              = ENNReal.ofReal ((volume Tk).toReal ^ (1 / 2 : ℝ)) := by
            conv_lhs => rw [← ENNReal.ofReal_toReal hbTk]
            rw [ENNReal.ofReal_rpow_of_nonneg (x := (volume Tk).toReal)
              (p := (1 / 2 : ℝ)) (by positivity) (by norm_num)]
          rw [hpow, show ‖M‖ₑ = ENNReal.ofReal M from Real.eNorm_of_nonneg hMnn,
            ← ENNReal.ofReal_mul hMnn, ← Real.sqrt_eq_rpow]
          exact ENNReal.ofReal_le_ofReal hksq
  -- 分解 `f - ψ = (F - g) + (1-ζ)g`（在 `Ω` 上 a.e.）
  have hcongr : (fun x => f x - ζ x * g x) =ᵐ[volume.restrict Ω]
      fun x => (Ω.indicator f x - g x) + (1 - ζ x) * g x := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [Set.indicator_of_mem hx]
    ring
  have htri : eLpNorm (fun x => f x - ζ x * g x) 2 (volume.restrict Ω)
      ≤ eLpNorm (fun x => Ω.indicator f x - g x) 2 (volume.restrict Ω)
        + eLpNorm (fun x => (1 - ζ x) * g x) 2 (volume.restrict Ω) := by
    rw [eLpNorm_congr_ae hcongr]
    exact eLpNorm_add_le (by norm_num)
  have htot : eLpNorm (fun x => Ω.indicator f x - g x) 2 (volume.restrict Ω)
        + eLpNorm (fun x => (1 - ζ x) * g x) 2 (volume.restrict Ω)
      ≤ ENNReal.ofReal ε := by
    have hsum : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      norm_num
    calc eLpNorm (fun x => Ω.indicator f x - g x) 2 (volume.restrict Ω)
          + eLpNorm (fun x => (1 - ζ x) * g x) 2 (volume.restrict Ω)
        ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hterm1 hterm2
      _ = ENNReal.ofReal ε := hsum
  exact htri.trans htot

/-! ## 五、`L²(Ω)` 的类版本 -/

/-- **`C_c^∞(Ω)` 在 `L²(Ω)` 中稠密（类版本）**。 -/
theorem hmz_testFunction_dense_L2_class {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (f : L2 Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ, TestFunction Ω ψ ∧
      eLpNorm ((f : EuclideanSpace ℝ (Fin n) → ℝ) - ψ) 2 (volume.restrict Ω)
        ≤ ENNReal.ofReal ε :=
  hmz_testFunction_dense_L2 hΩ (Lp.memLp f) hε

/-! ## 六、零阶分量作为 `L²(Ω)` 值时间函数 -/

/-- **`MemL2HmTime` 的零阶分量属于 `L²(0,T;L²(Ω))`**。

即 `t ↦ [u t]`（`L²(Ω)` 值函数）是 Bochner 空间
`Lp (L2 Ω) 2 (volume.restrict (Ioo 0 T))` 的元素，这正是 `MemLpTime 2 T`。
这是把 `u` 当作 `L²` 值时间函数（`betterSpaceMap` 解析主体的第一步）的编码层前提：

* 强可测性来自 `MemL2HmTime` 第三条（本轮 `TODO(statement fixed)` 补上的
  `AEStronglyMeasurable (fun t => h1ZeroLp Ω (u t))`）；
* 范数可积性来自逐点界 `‖[u t]‖_{L²} = l2ENorm Ω (u t) ≤ hmENorm Ω m (u t)`
  （`eLpNorm_le_wkpENorm` 与 `hmENorm` 的 `sSup` 定义）。 -/
theorem hmz_memLpTime_h1ZeroLp {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {m : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2HmTime Ω T m u) :
    MemLpTime 2 T (fun t => h1ZeroLp Ω (u t)) := by
  classical
  obtain ⟨haemem, hnorm, hmeas⟩ := hu
  refine hnorm.mono' hmeas ?_
  filter_upwards [haemem] with t ht
  have hmem : MemLp (u t) 2 (volume.restrict Ω) := MemWkpOn.memLp ht.toMemWkpOn
  rw [norm_h1ZeroLp hmem]
  refine ENNReal.toReal_mono ?_ ?_
  · rw [hmz_hmENorm_eq ht]
    exact (wkpENorm_lt_top ht.toMemWkpOn).ne
  · calc l2ENorm Ω (u t) = eLpNorm (u t) 2 (volume.restrict Ω) := rfl
      _ ≤ wkpENorm 2 m Ω (u t) ht.toMemWkpOn := eLpNorm_le_wkpENorm ht.toMemWkpOn
      _ ≤ hmENorm Ω m (u t) := le_sSup ⟨ht, rfl⟩

/-! ## 七、变分法基本引理（`L²` 形式） -/

/-- **变分法基本引理（`L²` 形式）**：设 `Ω` 开、`g ∈ L²(Ω)`，且 `g` 与一切试验函数
`ψ ∈ C_c^∞(Ω)` 的积分都为零，则 `g =ᵐ[volume.restrict Ω] 0`。

证明：令 `G = [g] ∈ L²(Ω)`。对每个试验函数 `ψ`，
`⟪G, [ψ]⟫ = ∫_Ω g ψ = 0`（`inner_toLp_eq_integral`）。由 `C_c^∞(Ω)` 在 `L²(Ω)` 中稠密，
对任意 `ε > 0` 取试验函数 `ψ` 使 `‖G - [ψ]‖ ≤ ε/(‖G‖+1)`，则
`‖⟪G,G⟫‖ = ‖⟪G, G - [ψ]⟫‖ ≤ ‖G‖ · ε/(‖G‖+1) ≤ ε`；故 `⟪G,G⟫ = 0`，
即 `G = 0`（`inner_self_eq_zero`），从而 `g =ᵐ 0`（`MemLp.coeFn_toLp`）。

这是 `betterSpaceMap` 把 `HasWeakDerivTimeAgainst` 从试验函数延拓出去时的
最后一步「稠密 + 连续性」所用的工具。

对应笔记 `\label{lemma:变分法基本原理}`（`L²` 形式）。 -/
theorem hmz_ae_eq_zero_of_forall_testFunction_integral
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g 2 (volume.restrict Ω))
    (h : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, TestFunction Ω ψ →
      ∫ x in Ω, g x * ψ x = 0) :
    g =ᵐ[volume.restrict Ω] 0 := by
  classical
  have hmem : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, TestFunction Ω ψ →
      MemLp ψ 2 (volume.restrict Ω) :=
    fun ψ hψ => MemWkpOn.memLp (p := 2) (k := 0) (memWkpOn_of_testFunction hψ)
  set G : L2 Ω := hg.toLp g with hG
  -- 试验函数上的内积恒为零
  have hzero : ∀ ψ (hψ : TestFunction Ω ψ), ⟪G, (hmem ψ hψ).toLp ψ⟫ = (0 : ℝ) := by
    intro ψ hψ
    rw [inner_toLp_eq_integral G (hmem ψ hψ)]
    have h1 : (∫ x, (G : EuclideanSpace ℝ (Fin n) → ℝ) x * ψ x
        ∂(volume.restrict Ω)) = ∫ x in Ω, g x * ψ x := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hg] with x hx
      have hx' : (G : EuclideanSpace ℝ (Fin n) → ℝ) x = g x := by
        rw [hG]
        exact hx
      rw [hx']
    rw [h1, h ψ hψ]
  -- `⟪G,G⟫ = 0`（稠密 + 内积的连续性）
  have hGG : ⟪G, G⟫ = (0 : ℝ) := by
    have hone : ∀ ε : ℝ, 0 < ε → ‖⟪G, G⟫‖ ≤ ε := by
      intro ε hε
      obtain ⟨ψ, hψ, hψε⟩ :=
        hmz_testFunction_dense_L2_class hΩ G
          (show (0 : ℝ) < ε / (‖G‖ + 1) by positivity)
      have hsub : G - (hmem ψ hψ).toLp ψ
          = ((Lp.memLp G).sub (hmem ψ hψ)).toLp
              ((G : EuclideanSpace ℝ (Fin n) → ℝ) - ψ) := by
        rw [MemLp.toLp_sub (Lp.memLp G) (hmem ψ hψ)]
        rw [Lp.toLp_coeFn G (Lp.memLp G)]
      have hnorm : ‖G - (hmem ψ hψ).toLp ψ‖ ≤ ε / (‖G‖ + 1) := by
        rw [hsub, Lp.norm_toLp]
        calc (eLpNorm ((G : EuclideanSpace ℝ (Fin n) → ℝ) - ψ) 2
              (volume.restrict Ω)).toReal
            ≤ (ENNReal.ofReal (ε / (‖G‖ + 1))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hψε
          _ = ε / (‖G‖ + 1) := ENNReal.toReal_ofReal (by positivity)
      calc ‖⟪G, G⟫‖ = ‖⟪G, G - (hmem ψ hψ).toLp ψ⟫‖ := by
            rw [inner_sub_right, hzero ψ hψ, sub_zero]
        _ ≤ ‖G‖ * ‖G - (hmem ψ hψ).toLp ψ‖ := norm_inner_le_norm G _
        _ ≤ ‖G‖ * (ε / (‖G‖ + 1)) :=
            mul_le_mul_of_nonneg_left hnorm (norm_nonneg G)
        _ ≤ ε := by
            have hGle : ‖G‖ ≤ ‖G‖ + 1 := by linarith [norm_nonneg G]
            have hden : (0 : ℝ) < ‖G‖ + 1 := by positivity
            calc ‖G‖ * (ε / (‖G‖ + 1)) = (‖G‖ * ε) / (‖G‖ + 1) := by ring
              _ ≤ ((‖G‖ + 1) * ε) / (‖G‖ + 1) := by gcongr
              _ = ε := by field_simp
    have hnorm0 : ‖⟪G, G⟫‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖⟪G, G⟫‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have hhalf := hone (‖⟪G, G⟫‖ / 2) (by linarith)
      linarith
    exact norm_eq_zero.mp hnorm0
  have hG0 : G = 0 := inner_self_eq_zero.mp hGG
  have hcoe : (G : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] g := by
    rw [hG]
    exact MemLp.coeFn_toLp hg
  have hzero' : (G : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] 0 := by
    rw [hG0]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict Ω)
  exact hcoe.symm.trans hzero'

end otherSpaces

end LeanProject.PDE
