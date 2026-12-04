import MathNote.PDE.Tools.LineIntegral
import MathNote.PDE.Trace.TraceLayer

/-!
# 沿坐标方向的 ACL（Sobolev 函数的绝对连续性）

## 本文件的目的

`TraceLayer.lean` 已把迹核刻画（`Trace.lean` 中 `traceOperatorCore_kernel`）的 `⇐` 方向
归结为**沿法向的 ACL** 这一条新分析输入：对 `u ∈ W^{k,p}(U)`，几乎每条法向线段
`s ↦ u(y, s)` 绝对连续，且其 `a.e.` 导数等于法向弱导数。本文件给出这条输入的可证部分，
全部为零 `sorry` 的真证明。

## 一、一维核心（第 1 节）

* `nacl_locallyIntegrable_of_Icc`：在每个 `Icc (-N) N` 上可积 ⟹ 局部可积；
* `nacl_ac_add_const`：绝对连续性对「加常数」不变；
* `nacl_primitive_integral_mul_deriv`：局部可积函数**原函数的分部积分**
  `∫ (∫_0^t γ) ψ' = -∫ γ ψ`（`ψ` 紧支撑光滑）；
* `nacl_one_dim_exists_ac`：**一维「弱导数存在 ⟹ 绝对连续」**。设
  `f, γ ∈ L¹_loc(ℝ)` 且对一切 `ψ ∈ C_c^∞(ℝ)` 有 `∫ f ψ' = -∫ γ ψ`，则存在
  `F : ℝ → ℝ` 使 (i) `F` 在每个 `[a,b]` 上绝对连续；(ii) `F =ᵐ f`；(iii) `F' =ᵐ γ`；
  (iv) 线段公式 `F b - F a = ∫_a^b γ` 对一切 `a b` 成立。

## 二、沿坐标方向的 ACL（第 2 节）

* `nacl_ae_slice_integrableOn_Icc`：`a.e.` 直线的切片在每个 `Icc (-N) N` 上可积；
* `nacl_ae_slice_acl_of_measurable`：`u, g` 可测、`g = ∂ᵢ u`（弱）时，对几乎每个 `x`
  切片 `t ↦ u (sliceAt i x t)` 有绝对连续代表元 `F`，`F' =ᵐ g ∘ sliceAt i x`，且满足
  线段公式 `F b - F a = ∫_a^b g (sliceAt i x t) dt`；
* `nacl_ae_slice_acl`：去掉可测性假设（改用可测代表元）的版本。

## 三、弱导数为零 ⟹ 沿该坐标方向无关（第 3 节）

* `nacl_ae_slice_ae_const_of_weakDeriv_zero`：`a.e.` 直线上切片几乎处处为常数；
* `nacl_ae_of_ae_transCoord`：`ae_of_ae_bndParam` 的**逆向**（用 `bndSplitEquiv'` 是
  可测等价、以及 `MeasurableEquiv.map_apply` 对**一切**集合成立）；
* `nacl_measure_preimage_add_const` / `nacl_measure_preimage_add_smul`：平移不改变零测性；
* `nacl_ae_shift_eq_of_ae_slice_ae_const`：截面 `a.e.` 常值 ⟹ 沿截面方向平移不变；
* `nacl_ae_shift_eq_of_weakDeriv_zero`：**弱导数为零 ⟹ `u` 沿 `eᵢ` 方向几乎处处平移不变**。

## 记号

底空间为 `EuclideanSpace ℝ (Fin n)`（本库中记作 `traceRn n`）；沿第 `i` 个坐标方向的
直线参数化是 `sliceAt i x : ℝ → EuclideanSpace ℝ (Fin n)`（见 `LineIntegral.lean`），
它与 `BoundaryTools.bndPoint` 的关系是 `sliceAt_eq_bndPoint`。
-/

open MeasureTheory Filter
open Set
open scoped Topology ENNReal

namespace LeanProject.PDE

/-! ## 1. 一维核心：弱导数存在 ⟹ 绝对连续 -/

/-- **局部可积的充分判据**：若 `f` 在每个 `Icc (-N) N`（`N : ℕ`）上可积，则 `f` 局部可积。 -/
theorem nacl_locallyIntegrable_of_Icc {f : ℝ → ℝ}
    (h : ∀ N : ℕ, IntegrableOn f (Set.Icc (-(N : ℝ)) (N : ℝ)) volume) :
    LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, R ≤ (N : ℝ) := ⟨⌈R⌉₊, Nat.le_ceil R⟩
  refine (h N).mono_set ?_
  intro t ht
  have h1 : |t| ≤ R := by
    have h2 := hR ht
    rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h2
  rw [abs_le] at h1
  rw [Set.mem_Icc]
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- **绝对连续性对加常数不变**：`F` 在 `[a,b]` 上绝对连续 ⟹ `F + c` 亦然。 -/
theorem nacl_ac_add_const {F : ℝ → ℝ} {a b c : ℝ}
    (h : AbsolutelyContinuousOnInterval F a b) :
    AbsolutelyContinuousOnInterval (fun t => F t + c) a b := by
  simp only [AbsolutelyContinuousOnInterval] at h ⊢
  refine h.congr' ?_
  filter_upwards with E
  exact Finset.sum_congr rfl fun i _ => by
    rw [Real.dist_eq, Real.dist_eq]
    congr 1
    ring

/-- **原函数的分部积分**：若 `γ` 在 `ℝ` 上局部可积、`ψ` 紧支撑且光滑，则

`∫ t, (∫ s in 0..t, γ s) * ψ'(t) = -∫ t, γ t * ψ t`。

证明：取 `N` 使 `tsupport ψ ⊆ [-N, N]`，并取 `A < -N`、`B > N`。
原函数 `H t = ∫_0^t γ` 在 `[A,B]` 上绝对连续，`ψ` 在 `[A,B]` 上 `C¹` 从而绝对连续。
对 `H·ψ` 用绝对连续函数的分部积分
（`AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`），
端点项因 `ψ A = ψ B = 0` 消失，并把 `deriv H` 换成 `γ`（`LocallyIntegrable.ae_hasDerivAt_integral`），
即得结论。 -/
theorem nacl_primitive_integral_mul_deriv {γ : ℝ → ℝ} (hγ : LocallyIntegrable γ volume)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψc : HasCompactSupport ψ) :
    ∫ t, (∫ s in (0 : ℝ)..t, γ s) * deriv ψ t = -(∫ t, γ t * ψ t) := by
  classical
  have hII : ∀ a b : ℝ, IntervalIntegrable γ volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    exact (hγ.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
  have hHderiv : ∀ᵐ t ∂(volume : Measure ℝ),
      HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, γ s) (γ t) t := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (f := γ) hγ] with t ht
    exact ht 0
  obtain ⟨N, hN⟩ := exists_Icc_of_hasCompactSupport hψc
  have hNn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  set A : ℝ := -((N : ℝ)) - 1 with hAdef
  set B : ℝ := (N : ℝ) + 1 with hBdef
  have hA : A < -((N : ℝ)) := by rw [hAdef]; linarith
  have hB : (N : ℝ) < B := by rw [hBdef]; linarith
  have hAB : A ≤ B := by linarith
  have htsupp : tsupport ψ ⊆ Set.Icc (-(N : ℝ)) (N : ℝ) :=
    closure_minimal (fun t ht => by
      by_contra hmem
      exact (Function.mem_support.mp ht) (hN t hmem)) isClosed_Icc
  have hψA : ψ A = 0 := hN A (by rw [Set.mem_Icc]; intro hc; linarith [hc.1])
  have hψB : ψ B = 0 := hN B (by rw [Set.mem_Icc]; intro hc; linarith [hc.2])
  have h0mem : (0 : ℝ) ∈ Set.uIcc A B := by
    rw [Set.uIcc_of_le hAB]
    exact ⟨by linarith, by linarith⟩
  have hψC1 : ContDiffOn ℝ 1 ψ (Set.uIcc A B) := hψ.contDiffOn.of_le (by simp)
  have hψAC : AbsolutelyContinuousOnInterval ψ A B := hψC1.absolutelyContinuousOnInterval
  have hHAC : AbsolutelyContinuousOnInterval (fun t : ℝ => ∫ s in (0 : ℝ)..t, γ s) A B :=
    (hII A B).absolutelyContinuousOnInterval_intervalIntegral (c := 0) h0mem
  have hIBP := hHAC.integral_mul_deriv_eq_deriv_mul hψAC
  have hderivcongr : ∫ x in A..B,
        deriv (fun t : ℝ => ∫ s in (0 : ℝ)..t, γ s) x * ψ x
      = ∫ x in A..B, γ x * ψ x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hHderiv] with t ht _
    rw [ht.deriv]
  have hout : ∀ t : ℝ, t ∉ Set.Ioc A B → t ∉ Set.Icc (-(N : ℝ)) (N : ℝ) := by
    intro t ht
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rw [Set.mem_Icc, not_and_or, not_le, not_le]
    rcases ht with h' | h'
    · left; rw [hAdef] at h'; linarith
    · right; rw [hBdef] at h'; linarith
  have hsuppH : ∀ t : ℝ, t ∉ Set.Ioc A B →
      (∫ s in (0 : ℝ)..t, γ s) * deriv ψ t = 0 := by
    intro t ht
    have hderiv0 : deriv ψ t = 0 :=
      deriv_of_notMem_tsupport (fun hc => hout t ht (htsupp hc))
    rw [hderiv0, mul_zero]
  have hsuppG : ∀ t : ℝ, t ∉ Set.Ioc A B → γ t * ψ t = 0 := by
    intro t ht
    rw [hN t (hout t ht), mul_zero]
  have hglob1 : ∫ t, (∫ s in (0 : ℝ)..t, γ s) * deriv ψ t
      = ∫ t in A..B, (∫ s in (0 : ℝ)..t, γ s) * deriv ψ t := by
    rw [intervalIntegral.integral_of_le hAB,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hsuppH]
  have hglob2 : ∫ t, γ t * ψ t = ∫ t in A..B, γ t * ψ t := by
    rw [intervalIntegral.integral_of_le hAB,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hsuppG]
  rw [hglob1, hglob2, hIBP, hderivcongr, hψA, hψB, mul_zero, mul_zero]
  ring

/-- **一维「弱导数存在 ⟹ 绝对连续」**：设 `f, γ` 在 `ℝ` 上局部可积，且

`∫ t, f t * ψ'(t) = -∫ t, γ t * ψ t` 对一切紧支撑光滑 `ψ` 成立，

则存在 `F : ℝ → ℝ` 使

1. `F` 在**每个** `[a,b]` 上绝对连续；
2. `F =ᵐ f`；
3. `F' =ᵐ γ`（即 `∀ᵐ t, HasDerivAt F (γ t) t`）；
4. 线段公式 `F b - F a = ∫_a^b γ` 对一切 `a b` 成立。

这是 ACL 理论的**一维核心**：它把一个纯弱的积分恒等式升级为绝对连续代表元。

对应笔记 `\label{proposition:W1p空间函数基本性质}` 之 (1)
（`\label{proposition:W1p空间函数基本性质-1}`）：`n = 1` 时 `u ∈ W^{1,p}(a,b)`
存在绝对连续代表元 `f`，且 `f' = Du` a.e.。 -/
theorem nacl_one_dim_exists_ac {f γ : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hγ : LocallyIntegrable γ volume)
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → HasCompactSupport ψ →
      ∫ t, f t * deriv ψ t = -(∫ t, γ t * ψ t)) :
    ∃ F : ℝ → ℝ, (∀ a b : ℝ, AbsolutelyContinuousOnInterval F a b) ∧
      F =ᵐ[volume] f ∧ (∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt F (γ t) t) ∧
      (∀ a b : ℝ, F b - F a = ∫ t in a..b, γ t) := by
  classical
  have hII : ∀ a b : ℝ, IntervalIntegrable γ volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    exact (hγ.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
  set H : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, γ s with hH
  have hHcont : Continuous H := intervalIntegral.continuous_primitive hII 0
  have hHderiv : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt H (γ t) t := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (f := γ) hγ] with t ht
    exact ht 0
  -- `H` 在任意 `[a,b]` 上绝对连续
  have hHac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval H a b := by
    intro a b
    have hbase : AbsolutelyContinuousOnInterval (fun t => ∫ s in a..t, γ s) a b :=
      (hII a b).absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
    have hshift : AbsolutelyContinuousOnInterval (fun t => (∫ s in a..t, γ s) + H a) a b :=
      nacl_ac_add_const (c := H a) hbase
    refine hshift.congr ?_
    intro t _
    have key : (∫ s in (0 : ℝ)..a, γ s) + (∫ s in a..t, γ s) = ∫ s in (0 : ℝ)..t, γ s :=
      intervalIntegral.integral_add_adjacent_intervals (hII 0 a) (hII a t)
    show (∫ s in a..t, γ s) + H a = H t
    rw [hH]
    linarith
  -- `f - H` 的弱导数为零
  have hPhi : ∀ ψ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → HasCompactSupport ψ →
      ∫ t, (f t - H t) * deriv ψ t = 0 := by
    intro ψ hψ hψc
    have hψdcont : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
    have hψdcs : HasCompactSupport (deriv ψ) := hψc.deriv
    have h1 : Integrable fun t => f t * deriv ψ t := by
      simpa only [smul_eq_mul] using
        hf.integrable_smul_right_of_hasCompactSupport hψdcont hψdcs
    have h2 : Integrable fun t => H t * deriv ψ t :=
      (hHcont.mul hψdcont).integrable_of_hasCompactSupport hψdcs.mul_left
    have hsub : ∫ t, (f t - H t) * deriv ψ t
        = (∫ t, f t * deriv ψ t) - ∫ t, H t * deriv ψ t := by
      rw [show (fun t => (f t - H t) * deriv ψ t)
          = fun t => f t * deriv ψ t - H t * deriv ψ t from by funext t; ring]
      exact integral_sub h1 h2
    rw [hsub, hweak ψ hψ hψc, nacl_primitive_integral_mul_deriv hγ hψ hψc]
    ring
  obtain ⟨c, hc⟩ :=
    ae_eq_const_of_forall_integral_mul_deriv_eq_zero (hf.sub hHcont.locallyIntegrable) hPhi
  refine ⟨fun t => H t + c, ?_, ?_, ?_, ?_⟩
  · intro a b
    exact nacl_ac_add_const (hHac a b)
  · filter_upwards [hc] with t ht
    simp only [Pi.sub_apply] at ht
    linarith
  · filter_upwards [hHderiv] with t ht
    exact ht.add_const c
  · intro a b
    have key : (∫ s in (0 : ℝ)..b, γ s) - (∫ s in (0 : ℝ)..a, γ s) = ∫ t in a..b, γ t :=
      intervalIntegral.integral_interval_sub_left (hII 0 b) (hII 0 a)
    have hb : H b = ∫ s in (0 : ℝ)..b, γ s := by rw [hH]
    have ha : H a = ∫ s in (0 : ℝ)..a, γ s := by rw [hH]
    linarith

/-! ## 2. 沿坐标方向的 ACL -/

/-- **`a.e.` 直线的切片在每个 `Icc (-N) N` 上可积**（`sliceAt` 语言）。

由 `ae_slice_integrableOn_Icc`（`bndPoint` 语言）经 `ae_of_ae_bndParam` 搬运，
再用 `sliceAt_eq_bndPoint` 换回 `sliceAt`。 -/
theorem nacl_ae_slice_integrableOn_Icc {u : traceRn n → ℝ} (hu : LocallyIntegrable u volume)
    (hmeas : Measurable u) (i : Fin n) :
    ∀ᵐ x ∂(volume : Measure (traceRn n)), ∀ N : ℕ,
      IntegrableOn (fun t => u (sliceAt i x t)) (Set.Icc (-(N : ℝ)) (N : ℝ)) volume := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    filter_upwards [ae_of_ae_bndParam (m := m) (i := i)
      (ae_slice_integrableOn_Icc (m := m) hu hmeas i)] with x hx
    intro N
    have hfun : (fun t => u (sliceAt i x t))
        = fun t => u (bndPoint (n := m) i t (transCoord i x)) := by
      funext t; rw [sliceAt_eq_bndPoint]
    rw [hfun]
    exact hx N

/-- **沿坐标方向的 ACL（可测情形）**：若 `u, g` 可测且 `g` 是 `u` 沿 `i` 的弱导数，
则对几乎每个 `x`，一维切片 `t ↦ u (sliceAt i x t)` 有一个绝对连续代表元 `F`，
其导数几乎处处等于 `g` 沿该直线的值，且满足线段公式。

证明：把 `lineIntegral_ae_slice_hasWeakDeriv`（`a.e.` 直线上的弱恒等式）、
`nacl_ae_slice_integrableOn_Icc`（切片的局部可积性）交起来，
直接对一维函数 `f = u ∘ sliceAt i x`、`γ = g ∘ sliceAt i x` 用 `nacl_one_dim_exists_ac`。 -/
theorem nacl_ae_slice_acl_of_measurable {u g : traceRn n → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) (hmu : Measurable u) (hmg : Measurable g) :
    ∀ᵐ x ∂(volume : Measure (traceRn n)),
      ∃ F : ℝ → ℝ, (∀ a b : ℝ, AbsolutelyContinuousOnInterval F a b) ∧
        F =ᵐ[volume] (fun t => u (sliceAt i x t)) ∧
        (∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt F (g (sliceAt i x t)) t) ∧
        (∀ a b : ℝ, F b - F a = ∫ t in a..b, g (sliceAt i x t)) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    filter_upwards [lineIntegral_ae_slice_hasWeakDeriv h,
      nacl_ae_slice_integrableOn_Icc h.1 hmu i,
      nacl_ae_slice_integrableOn_Icc h.2.1 hmg i] with x hxweak hxU hxG
    exact nacl_one_dim_exists_ac (nacl_locallyIntegrable_of_Icc hxU)
      (nacl_locallyIntegrable_of_Icc hxG) hxweak

/-- **沿坐标方向的 ACL**：对 `u ∈ W^{1,p}`（以弱导数形式给出）与几乎每条沿第 `i` 个
坐标方向的直线，切片 `t ↦ u (sliceAt i x t)` 有一个绝对连续代表元 `F`，它几乎处处等于
`u` 沿该直线，其导数几乎处处等于弱导数 `g` 沿该直线的值，且对一切 `a b` 满足线段公式

`F b - F a = ∫_a^b g (sliceAt i x t) dt`。

不假设 `u, g` 可测：先取可测代表元（`AEStronglyMeasurable.mk`），用可测情形
`nacl_ae_slice_acl_of_measurable`，再把 `a.e.` 的切片等式搬运回来。 -/
theorem nacl_ae_slice_acl {u g : traceRn n → ℝ} {i : Fin n} (h : HasWeakDeriv u g i) :
    ∀ᵐ x ∂(volume : Measure (traceRn n)),
      ∃ F : ℝ → ℝ, (∀ a b : ℝ, AbsolutelyContinuousOnInterval F a b) ∧
        F =ᵐ[volume] (fun t => u (sliceAt i x t)) ∧
        (∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt F (g (sliceAt i x t)) t) ∧
        (∀ a b : ℝ, F b - F a = ∫ t in a..b, g (sliceAt i x t)) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    classical
    set u' : traceRn (m + 1) → ℝ := h.1.aestronglyMeasurable.mk u with hu'def
    set g' : traceRn (m + 1) → ℝ := h.2.1.aestronglyMeasurable.mk g with hg'def
    have hmu' : Measurable u' := h.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hmg' : Measurable g' := h.2.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hu'eq : u =ᵐ[volume] u' := h.1.aestronglyMeasurable.ae_eq_mk
    have hg'eq : g =ᵐ[volume] g' := h.2.1.aestronglyMeasurable.ae_eq_mk
    have h' : HasWeakDeriv u' g' i := h.congr hu'eq hg'eq
    have hsu : ∀ᵐ x ∂(volume : Measure (traceRn (m + 1))),
        (fun t => u (sliceAt i x t)) =ᵐ[volume] (fun t => u' (sliceAt i x t)) := by
      filter_upwards [ae_of_ae_bndParam (m := m) (i := i)
        (ae_slice_eq_of_ae_eq (m := m) (i := i) hu'eq)] with x hx
      simpa only [sliceAt_eq_bndPoint] using hx
    have hsg : ∀ᵐ x ∂(volume : Measure (traceRn (m + 1))),
        (fun t => g (sliceAt i x t)) =ᵐ[volume] (fun t => g' (sliceAt i x t)) := by
      filter_upwards [ae_of_ae_bndParam (m := m) (i := i)
        (ae_slice_eq_of_ae_eq (m := m) (i := i) hg'eq)] with x hx
      simpa only [sliceAt_eq_bndPoint] using hx
    filter_upwards [nacl_ae_slice_acl_of_measurable h' hmu' hmg', hsu, hsg]
      with x hex hxu hxg
    obtain ⟨F, hFac, hFeq, hFder, hFint⟩ := hex
    refine ⟨F, hFac, ?_, ?_, ?_⟩
    · exact hFeq.trans hxu.symm
    · filter_upwards [hFder, hxg] with t ht hgt
      rw [← hgt] at ht
      exact ht
    · intro a b
      rw [hFint a b]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hxg.symm] with t ht _
      exact ht

/-! ## 3. 弱导数为零 ⟹ 沿该坐标方向无关 -/

/-- **弱导数为零 ⟹ 几乎每条直线的切片几乎处处为常数**。

对 `a.e.` 的 `x`，存在常数 `c` 使 `t ↦ u (sliceAt i x t)` 几乎处处等于 `c`。

证明：把 `nacl_ae_slice_acl` 用于 `HasWeakDeriv u 0 i`（由 `h` 与 `g =ᵐ 0` 得到），
得绝对连续代表元 `F` 与 `F b - F a = ∫_a^b 0 = 0`，故 `F` 恒等于 `F 0`；
再由 `F =ᵐ u ∘ sliceAt i x` 得结论。 -/
theorem nacl_ae_slice_ae_const_of_weakDeriv_zero {u g : traceRn n → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) (hg : g =ᵐ[volume] (0 : traceRn n → ℝ)) :
    ∀ᵐ x ∂(volume : Measure (traceRn n)), ∃ c : ℝ,
      (fun t => u (sliceAt i x t)) =ᵐ[volume] (fun _ => c) := by
  have h0 : HasWeakDeriv u (0 : traceRn n → ℝ) i := h.congr Filter.EventuallyEq.rfl hg
  filter_upwards [nacl_ae_slice_acl h0] with x hex
  obtain ⟨F, hFac, hFeq, hFder, hFint⟩ := hex
  have hconst : ∀ t : ℝ, F t = F 0 := by
    intro t
    have h := hFint (0 : ℝ) t
    have hz : (∫ s in (0 : ℝ)..t, (0 : traceRn n → ℝ) (sliceAt i x s)) = 0 := by simp
    rw [hz, sub_eq_zero] at h
    exact h
  refine ⟨F 0, hFeq.symm.trans (Filter.Eventually.of_forall hconst)⟩

/-- **平移不改变零测性**（`ℝ` 上 `volume` 的平移不变性）。 -/
theorem nacl_measure_preimage_add_const {N : Set ℝ} (hN : MeasurableSet N) (hshift : ℝ) :
    volume ((fun t : ℝ => t + hshift) ⁻¹' N) = volume N := by
  have hmeas : Measurable fun t : ℝ => t + hshift := by fun_prop
  calc volume ((fun t : ℝ => t + hshift) ⁻¹' N)
      = (Measure.map (fun t : ℝ => t + hshift) (volume : Measure ℝ)) N := by
        rw [Measure.map_apply hmeas hN]
    _ = volume N := by rw [Measure.IsAddRightInvariant.map_add_right_eq_self]

/-- **平移不改变零测性**（`EuclideanSpace` 上 `volume` 的平移不变性）。 -/
theorem nacl_measure_preimage_add_smul {n : ℕ} {N : Set (traceRn n)}
    (hN : MeasurableSet N) (z : traceRn n) :
    volume ((fun x : traceRn n => x + z) ⁻¹' N) = volume N := by
  have hmeas : Measurable fun x : traceRn n => x + z := by fun_prop
  calc volume ((fun x : traceRn n => x + z) ⁻¹' N)
      = (Measure.map (fun x : traceRn n => x + z) (volume : Measure (traceRn n))) N := by
        rw [Measure.map_apply hmeas hN]
    _ = volume N := by rw [Measure.IsAddRightInvariant.map_add_right_eq_self]

/-- **`ae_of_ae_bndParam` 的逆向**：`x` 方向的几乎处处性可以搬回横向参数 `y` 方向。

证明：记 `A = {y | ¬ P y}`。则 `{x | ¬ P (transCoord i x)} = (bndSplitEquiv' i) ⁻¹' (A ×ˢ univ)`。
由 `MeasurableEquiv.map_apply`（对**一切**集合成立）与
`bnd_measurePreserving_split'`，该集合的测度等于 `(volume.prod volume)(A ×ˢ univ)`；
而后者由 `Measure.prod_prod` 等于 `volume A * volume univ`，其中 `volume univ = ⊤ ≠ 0`。
故 `volume A * ⊤ = 0` 迫使 `volume A = 0`（`ENNReal.mul_eq_zero`）。 -/
theorem nacl_ae_of_ae_transCoord {m : ℕ} {i : Fin (m + 1)} {P : bndParam m → Prop}
    (hP : ∀ᵐ x ∂(volume : Measure (traceRn (m + 1))), P (transCoord i x)) :
    ∀ᵐ y ∂(volume : Measure (bndParam m)), P y := by
  rw [MeasureTheory.ae_iff] at hP
  rw [MeasureTheory.ae_iff]
  set A : Set (bndParam m) := {y | ¬ P y} with hA
  have hset : {x : traceRn (m + 1) | ¬ P (transCoord i x)}
      = (bndSplitEquiv' i) ⁻¹' (A ×ˢ Set.univ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, hA, Set.mem_univ,
      and_true, bndSplitEquiv'_apply]
    rfl
  rw [hset] at hP
  have hkey : volume ((bndSplitEquiv' i) ⁻¹' (A ×ˢ Set.univ))
      = volume A * (volume : Measure ℝ) Set.univ := by
    calc volume ((bndSplitEquiv' i) ⁻¹' (A ×ˢ Set.univ))
        = (Measure.map (⇑(bndSplitEquiv' i)) (volume : Measure (traceRn (m + 1))))
            (A ×ˢ Set.univ) := by rw [MeasurableEquiv.map_apply]
      _ = (volume.prod volume) (A ×ˢ Set.univ) := by
            rw [(bnd_measurePreserving_split' i).map_eq]
      _ = volume A * (volume : Measure ℝ) Set.univ := Measure.prod_prod A Set.univ
  rw [hkey] at hP
  have htop : (1 : ℝ≥0∞) ≤ (volume : Measure ℝ) Set.univ := by
    have hpos : (0 : ℝ≥0∞) < volume (Set.Ioo (0 : ℝ) 1) := by
      rw [Real.volume_Ioo]; simp
    calc (1 : ℝ≥0∞) = volume (Set.Ioo (0 : ℝ) 1) := by
          rw [Real.volume_Ioo]; simp
      _ ≤ volume (Set.univ : Set ℝ) := measure_mono (Set.subset_univ _)
  have hfin : volume A ≤ volume A * (volume : Measure ℝ) Set.univ := by
    calc volume A = volume A * 1 := (mul_one _).symm
      _ ≤ volume A * (volume : Measure ℝ) Set.univ := by gcongr
  rw [hP] at hfin
  exact le_antisymm hfin bot_le

/-- **截面的 `a.e.` 常值性 ⟹ 沿截面方向的平移不变性**（`f` 可测的情形）。

证明：把 `(y,t) ↦ f (bndPoint i (t+h) y) ≠ f (bndPoint i t y)` 看作乘积空间
`bndParam m × ℝ` 上的坏集 `s`。它是可测集；对 `a.e.` 的 `y`，截面
`s_y ⊆ {t | f (bndPoint i (t+h) y) ≠ c} ∪ {t | f (bndPoint i t y) ≠ c}` 是零测集
（第二部分由 `a.e.` 常值性，第一部分由平移不改变零测性）。故 `s` 在乘积测度下为零测集；
再用 `bndSplitEquiv' i`（保测度的可测等价）把 `s` 拉回 `x` 方向：
`(bndSplitEquiv' i) x = (transCoord i x, x i)`，而 `x + h • bndAxisDir i` 是
`bndPoint i (x i + h) (transCoord i x)`，故坏集正是 `s` 的原像。 -/
theorem nacl_ae_shift_eq_of_ae_slice_ae_const {m : ℕ} {i : Fin (m + 1)}
    {f : traceRn (m + 1) → ℝ} (hfm : Measurable f)
    (h : ∀ᵐ y ∂(volume : Measure (bndParam m)),
      ∃ c : ℝ, (fun t => f (bndPoint (n := m) i t y)) =ᵐ[volume] (fun _ => c))
    (hshift : ℝ) :
    ∀ᵐ x ∂(volume : Measure (traceRn (m + 1))), f (x + hshift • bndAxisDir i) = f x := by
  classical
  set bad : Set (bndParam m × ℝ) := {p |
    f (bndPoint (n := m) i (p.2 + hshift) p.1) ≠ f (bndPoint (n := m) i p.2 p.1)} with hbad
  have hmeas : MeasurableSet bad := by
    have hFm : Measurable fun p : bndParam m × ℝ =>
        f (bndPoint (n := m) i (p.2 + hshift) p.1) :=
      hfm.comp ((measurable_bndPoint_pair i).comp
        (measurable_fst.prodMk (measurable_snd.add_const hshift)))
    have hGm : Measurable fun p : bndParam m × ℝ => f (bndPoint (n := m) i p.2 p.1) :=
      hfm.comp (measurable_bndPoint_pair i)
    have hset : bad = (fun p : bndParam m × ℝ =>
        f (bndPoint (n := m) i (p.2 + hshift) p.1) - f (bndPoint (n := m) i p.2 p.1))
        ⁻¹' ({0}ᶜ) := by
      ext p
      simp only [hbad, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_singleton_iff, ne_eq, sub_eq_zero]
    rw [hset]
    exact (measurableSet_singleton (0 : ℝ)).compl.preimage (hFm.sub hGm)
  -- (1) `bad` 在乘积测度下是零测集
  have hnull : (volume.prod volume) bad = 0 := by
    rw [hbad, Measure.prod_apply hmeas]
    have hzero : ∀ᵐ y ∂(volume : Measure (bndParam m)),
        volume (Prod.mk y ⁻¹' bad) = 0 := by
      filter_upwards [h] with y hy
      obtain ⟨c, hc⟩ := hy
      have hc' : volume {s : ℝ | f (bndPoint (n := m) i s y) ≠ c} = 0 :=
        MeasureTheory.ae_iff.mp hc
      have hN : MeasurableSet {s : ℝ | f (bndPoint (n := m) i s y) ≠ c} := by
        have hbnd : Measurable fun s : ℝ => bndPoint (n := m) i s y :=
          (bndSplitEquiv' i).symm.measurable.comp (measurable_const.prodMk measurable_id)
        exact (measurableSet_singleton c).compl.preimage (hfm.comp hbnd)
      have hpre : volume {t : ℝ | f (bndPoint (n := m) i (t + hshift) y) ≠ c}
          = volume {s : ℝ | f (bndPoint (n := m) i s y) ≠ c} := by
        rw [show {t : ℝ | f (bndPoint (n := m) i (t + hshift) y) ≠ c}
            = (fun t : ℝ => t + hshift) ⁻¹'
              {s : ℝ | f (bndPoint (n := m) i s y) ≠ c} from by
          ext t; simp]
        exact nacl_measure_preimage_add_const hN hshift
      have hsubset : Prod.mk y ⁻¹' bad ⊆
          {t : ℝ | f (bndPoint (n := m) i (t + hshift) y) ≠ c}
            ∪ {t : ℝ | f (bndPoint (n := m) i t y) ≠ c} := by
        intro t ht
        have ht' : f (bndPoint (n := m) i (t + hshift) y) ≠ f (bndPoint (n := m) i t y) := ht
        rw [Set.mem_union]
        by_contra hcon
        simp only [Set.mem_ofPred_eq, not_or, not_not] at hcon
        exact ht' (by rw [hcon.1, hcon.2])
      have hunion : volume ({t : ℝ | f (bndPoint (n := m) i (t + hshift) y) ≠ c}
          ∪ {t : ℝ | f (bndPoint (n := m) i t y) ≠ c}) = 0 := by
        refine measure_union_null ?_ hc'
        rw [hpre]; exact hc'
      exact measure_mono_null hsubset hunion
    rw [lintegral_congr_ae hzero]
    simp
  -- (2) 把 `bad` 搬回 `x` 方向
  have hae : ∀ᵐ x ∂(volume : Measure (traceRn (m + 1))), (bndSplitEquiv' i x) ∉ bad := by
    rw [MeasureTheory.ae_iff]
    have hset : {x : traceRn (m + 1) | ¬ ((bndSplitEquiv' i x) ∉ bad)}
        = (bndSplitEquiv' i) ⁻¹' bad := by
      ext x
      simp
    rw [hset]
    calc volume ((bndSplitEquiv' i) ⁻¹' bad)
        = (Measure.map (⇑(bndSplitEquiv' i)) (volume : Measure (traceRn (m + 1)))) bad := by
          rw [MeasurableEquiv.map_apply]
      _ = (volume.prod volume) bad := by
            rw [(bnd_measurePreserving_split' (n := m) i).map_eq]
      _ = 0 := hnull
  filter_upwards [hae] with x hx
  have hpair : bndSplitEquiv' i x = (transCoord i x, x i) := by
    rw [bndSplitEquiv'_apply]
    rfl
  have h1 : bndPoint (n := m) i (x i) (transCoord i x) = x := bndPoint_transCoord i x
  have h2 : bndPoint (n := m) i (x i + hshift) (transCoord i x)
      = x + hshift • bndAxisDir i := by
    rw [bndPoint_eq_add (c := x i), h1]
    norm_num
  rw [hbad, Set.mem_ofPred_eq, not_not, hpair] at hx
  rw [← h2]
  rw [show f x = f (bndPoint (n := m) i (x i) (transCoord i x)) from by rw [h1]]
  exact hx

/-- **弱导数为零 ⟹ 沿该坐标方向几乎处处平移不变**：

若 `g` 是 `u` 沿 `eᵢ` 的弱导数且 `g =ᵐ 0`，则对任意 `hshift`，
`u (x + hshift • eᵢ) = u x` 对几乎一切 `x` 成立（`eᵢ = bndAxisDir i`）。

这是「弱导数为零 ⟹ 函数与该坐标无关」的 `a.e.` 形式（等价形式：`u` 沿每条
平行于 `eᵢ` 的直线 `a.e.` 为常数，见 `nacl_ae_slice_ae_const_of_weakDeriv_zero`）。

证明：由 `nacl_ae_slice_ae_const_of_weakDeriv_zero` 得几乎每条直线上切片 `a.e.` 常值；
用 `nacl_ae_of_ae_transCoord` 把结论搬到 `bndParam` 方向；对可测代表元 `u'` 用
`nacl_ae_shift_eq_of_ae_slice_ae_const`；最后用 `u =ᵐ u'` 与
「`map (·+z) volume = volume` ⟹ 零测集的原像零测」（`Measure.le_map_apply`）换回 `u`。 -/
theorem nacl_ae_shift_eq_of_weakDeriv_zero {m : ℕ} {i : Fin (m + 1)}
    {u g : traceRn (m + 1) → ℝ}
    (h : HasWeakDeriv u g i) (hg : g =ᵐ[volume] (0 : traceRn (m + 1) → ℝ)) (hshift : ℝ) :
    ∀ᵐ x ∂(volume : Measure (traceRn (m + 1))), u (x + hshift • bndAxisDir i) = u x := by
  classical
  -- 几乎每条直线上的切片 `a.e.` 为常数（`bndPoint` 形式）
  have hx : ∀ᵐ x ∂(volume : Measure (traceRn (m + 1))), ∃ c : ℝ,
      (fun t => u (bndPoint (n := m) i t (transCoord i x))) =ᵐ[volume] (fun _ => c) := by
    filter_upwards [nacl_ae_slice_ae_const_of_weakDeriv_zero h hg] with x hxx
    simpa only [sliceAt_eq_bndPoint] using hxx
  have hy : ∀ᵐ y ∂(volume : Measure (bndParam m)), ∃ c : ℝ,
      (fun t => u (bndPoint (n := m) i t y)) =ᵐ[volume] (fun _ => c) :=
    nacl_ae_of_ae_transCoord (m := m) (i := i) hx
  -- 可测代表元
  set u' : traceRn (m + 1) → ℝ := h.1.aestronglyMeasurable.mk u with hu'def
  have hmu' : Measurable u' := h.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hu'eq : u =ᵐ[volume] u' := h.1.aestronglyMeasurable.ae_eq_mk
  have hy' : ∀ᵐ y ∂(volume : Measure (bndParam m)), ∃ c : ℝ,
      (fun t => u' (bndPoint (n := m) i t y)) =ᵐ[volume] (fun _ => c) := by
    filter_upwards [hy, ae_slice_eq_of_ae_eq (m := m) (i := i) hu'eq] with y hyy hyslice
    obtain ⟨c, hc⟩ := hyy
    exact ⟨c, hyslice.symm.trans hc⟩
  have hshift' : ∀ᵐ x ∂(volume : Measure (traceRn (m + 1))),
      u' (x + hshift • bndAxisDir i) = u' x :=
    nacl_ae_shift_eq_of_ae_slice_ae_const hmu' hy' hshift
  -- 换回 `u`：平移后 `u` 与 `u'` 仍 `a.e.` 相等
  have hcomp : ∀ᵐ x ∂(volume : Measure (traceRn (m + 1))),
      u (x + hshift • bndAxisDir i) = u' (x + hshift • bndAxisDir i) := by
    rw [MeasureTheory.ae_iff]
    have hS : volume {z : traceRn (m + 1) | u z ≠ u' z} = 0 := MeasureTheory.ae_iff.mp hu'eq
    have hle := Measure.le_map_apply (μ := (volume : Measure (traceRn (m + 1))))
      (f := fun x : traceRn (m + 1) => x + hshift • bndAxisDir i)
      ((continuous_id.add continuous_const).measurable).aemeasurable {z | u z ≠ u' z}
    rw [Measure.IsAddRightInvariant.map_add_right_eq_self] at hle
    refine le_antisymm ?_ bot_le
    calc volume ((fun x : traceRn (m + 1) => x + hshift • bndAxisDir i) ⁻¹'
          {z | u z ≠ u' z})
        ≤ volume {z : traceRn (m + 1) | u z ≠ u' z} := hle
      _ = 0 := hS
  filter_upwards [hshift', hcomp, hu'eq] with x h1 h2 h3
  rw [h2, h1, h3]

/-! ## 4. 与 `MemWkpOn` 的对接 -/

/-- 从 `u ∈ W^{1,p}(Ω)` 取出沿第 `i` 个坐标方向的弱导数：存在 `g` 使
`HasWeakDeriv u g i`（且 `g ∈ L^p(Ω)`）。 -/
theorem nacl_exists_hasWeakDeriv_of_memWkpOn {p : ℝ≥0∞} {Ω : Set (traceRn n)}
    {u : traceRn n → ℝ} (hu : MemWkpOn p 1 Ω u) (i : Fin n) :
    ∃ g : traceRn n → ℝ, HasWeakDeriv u g i ∧ MemLp g p (volume.restrict Ω) := by
  obtain ⟨g, hg, hmem⟩ := hu [i] (by simp)
  obtain ⟨h, hh, hwg⟩ := hg
  exact ⟨g, hh ▸ hwg, hmem⟩

/-- **沿法向的 ACL（`MemWkpOn` 形式）**：设 `u ∈ W^{1,p}(Ω)`（任意 `1 ≤ p ≤ ∞`），
则存在 `u` 沿第 `i` 个坐标方向的弱导数 `g`（`g ∈ L^p(Ω)`），使对几乎每条
平行于 `eᵢ` 的直线，切片 `t ↦ u (sliceAt i x t)` 有绝对连续代表元 `F`，
`F' =ᵐ g ∘ sliceAt i x`，且满足线段公式。

这就是 `TraceLayer.trace_layer_param_le` 求解 `hac`/`hderiv`/`hLq` 三条假设所需的
**沿法向 ACL**（其 `h0`（法向零点）来自迹为零，属另一条输入）。 -/
theorem nacl_memWkpOn_ae_slice_acl {p : ℝ≥0∞} {Ω : Set (traceRn n)} {u : traceRn n → ℝ}
    (hu : MemWkpOn p 1 Ω u) (i : Fin n) :
    ∃ g : traceRn n → ℝ, HasWeakDeriv u g i ∧ MemLp g p (volume.restrict Ω) ∧
      ∀ᵐ x ∂(volume : Measure (traceRn n)),
        ∃ F : ℝ → ℝ, (∀ a b : ℝ, AbsolutelyContinuousOnInterval F a b) ∧
          F =ᵐ[volume] (fun t => u (sliceAt i x t)) ∧
          (∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt F (g (sliceAt i x t)) t) ∧
          (∀ a b : ℝ, F b - F a = ∫ t in a..b, g (sliceAt i x t)) := by
  obtain ⟨g, hwg, hmem⟩ := nacl_exists_hasWeakDeriv_of_memWkpOn hu i
  exact ⟨g, hwg, hmem, nacl_ae_slice_acl hwg⟩

end LeanProject.PDE
