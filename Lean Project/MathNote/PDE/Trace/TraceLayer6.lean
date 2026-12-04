import MathNote.PDE.Trace.TraceLayer5

/-!
# `traceOperatorCore_kernel` 的 `⇐` 方向：组装（截断 + 取极限）

本文件完成 `traceOperatorCore_kernel` 的 `⇐` 方向（`k = 1`）的**最后一段**：由规范迹
`traceClass G u = 0` 推出 `u ∈ W^{1,p}_0(U)`。

## 路线

取 `aₘ := (traceApproxData G hu).1 m`（`C^∞` 逼近），令 `εₘ := ‖tr aₘ‖_{L^p(σ)}`、
`δₘ := εₘ + 1/(m+1)`、`ζₘ := traceCutoff U δₘ`、`vₘ := ζₘ aₘ`。则

* `vₘ ∈ W^{1,p}_0(U)`（`hardySharp_memWkp0On_of_hasCompactSupport`）；
* `vₘ → u` 于 `W^{1,p}(U)`（下面两条管道）。

**管道 1（乘积法则）**：`vₘ` 是**光滑**函数（`ζₘ` 与 `aₘ` 都 `C^∞`），故其迭代经典导数
`iterDeriv vₘ α` 就是弱导数（`hasWeakDerivMulti_iterDeriv`），且由
`Product.fderiv_mul_apply_single`
`∂ᵢvₘ = ζₘ ∂ᵢaₘ + (∂ᵢζₘ) aₘ`。无需 `WeakDerivOn` 的局部弱导数理论。

**管道 2（除以 `δ^p` 取极限）**：把加强后的全局边界层估计
（`trace_lintegral_layer_le`，内部项在 `{d < Δ}` 上）两端除以 `δ^p`，得
`δ^{-p} ∫_{U∩{d<δ}} |aₘ|^p ≤ C(δ^{1-p} εₘ^p + ∫_{U∩{d<Δ}} Σⱼ|∂ⱼaₘ|^p)`。
第一项 `≤ δₘ → 0`（用 `δₘ ≥ εₘ`），第二项 `→ 0`（边界层收缩 + `L^p` 逼近）。
于是 `∫|aₘ∇ζₘ|^p ≲ (L_τ/δₘ)^p ∫_{层}|aₘ|^p → 0`，其余项用 `L^p` 逼近与边界层的收缩性。
最后用 `TraceACL.memWkp0On_of_tendsto` 取极限。

## 本文件内容

1. `eLpNorm` 与 `∫⁻ |f|^q` 的互化（任意测度），以及两个方向的收敛传递；
2. 两项 `q` 次幂的积分不等式与其支集局部化版本；
3. 收缩边界层上的积分趋于零（`trace_lintegral_layer_shrink_tendsto_zero`）；
4. `U` 有界 ⟹ 补集非空、`x ∈ U` ⟹ `d x > 0`；
5. 截断的导数在 `{d ≥ 3δ}` 上为零；
6. 主定理 `memWkp0On_of_traceClass_eq_zero`。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal NNReal Pointwise

namespace LeanProject.PDE

variable {m : ℕ}

/-! ## 零、把 `Tendsto … (𝓝 0)` 归约到抽象序列

`tendsto_order` 在 `ℝ≥0∞` 上展开时，若目标里含有大的积分项（`∫⁻` 的完整语法树），
`whnf` 会反复展开这些项而耗尽心跳。把 `tendsto_order` 的展开**限制在抽象序列**
`u : ℕ → ℝ≥0∞` 上，调用方只需给出逐点的 `∀ b > 0, ∀ᶠ n, u n < b`。 -/

/-- **抽象收尾引理**：`∀ b > 0, ∀ᶠ n, u n < b` ⟹ `u n → 0`（在 `ℝ≥0∞` 中）。 -/
theorem trace_tendsto_nhds_zero_of_forall_lt {u : ℕ → ℝ≥0∞}
    (h : ∀ b, 0 < b → ∀ᶠ n in atTop, u n < b) : Tendsto u atTop (nhds 0) :=
  tendsto_order.2 ⟨fun _b hb => absurd hb (not_lt.mpr bot_le), fun b hb => h b hb⟩

/-! ## 一、`eLpNorm` 与 `∫⁻ |f|^q` 的互化（任意测度） -/

theorem trace_lintegral_ofReal_rpow_eq_eLpNorm_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ENNReal.ofReal |f x| ^ p.toReal ∂μ = (eLpNorm f p μ) ^ p.toReal := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have h1 : ∫⁻ x, ENNReal.ofReal |f x| ^ p.toReal ∂μ
      = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs]
  rw [h1, lintegral_rpow_eNorm_eq_rpow_eLpNorm' hq]
  rw [eLpNorm_eq_eLpNorm' hp0 hptop hf]

theorem trace_eLpNorm_eq_lintegral_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ = (∫⁻ x, ENNReal.ofReal |f x| ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  have hq : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hptop).ne'
  rw [trace_lintegral_ofReal_rpow_eq_eLpNorm_rpow hp0 hptop hf, ← ENNReal.rpow_mul,
    show p.toReal * (1 / p.toReal) = 1 by rw [mul_one_div, div_self hq], ENNReal.rpow_one]

/-- 由 `eLpNorm` 的收敛得到 `∫⁻ |f|^q` 的收敛。 -/
theorem trace_tendsto_lintegral_of_tendsto_eLpNorm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {f : ℕ → α → ℝ} {g : α → ℝ}
    (hmeas : ∀ n, AEStronglyMeasurable (fun x => f n x - g x) μ)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) p μ) atTop (nhds 0)) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal |f n x - g x| ^ p.toReal ∂μ) atTop (nhds 0) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hfun : (fun n => ∫⁻ x, ENNReal.ofReal |f n x - g x| ^ p.toReal ∂μ)
      = fun n => (eLpNorm (fun x => f n x - g x) p μ) ^ p.toReal := by
    funext n
    exact trace_lintegral_ofReal_rpow_eq_eLpNorm_rpow hp0 hptop (hmeas n)
  rw [hfun]
  have h2 := h.ennrpow_const (p.toReal)
  have hzero : (0 : ℝ≥0∞) ^ p.toReal = 0 := ENNReal.zero_rpow_of_pos hq
  simpa [hzero] using h2

/-- 由 `∫⁻ |f|^q` 的收敛得到 `eLpNorm` 的收敛。 -/
theorem trace_tendsto_eLpNorm_of_tendsto_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {f : ℕ → α → ℝ} {g : α → ℝ}
    (hmeas : ∀ n, AEStronglyMeasurable (fun x => f n x - g x) μ)
    (h : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal |f n x - g x| ^ p.toReal ∂μ)
      atTop (nhds 0)) :
    Tendsto (fun n => eLpNorm (fun x => f n x - g x) p μ) atTop (nhds 0) := by
  have hq : (0 : ℝ) < 1 / p.toReal := by
    have h := ENNReal.toReal_pos hp0 hptop
    positivity
  have hfun : (fun n => eLpNorm (fun x => f n x - g x) p μ)
      = fun n => (∫⁻ x, ENNReal.ofReal |f n x - g x| ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
    funext n
    exact trace_eLpNorm_eq_lintegral_rpow hp0 hptop (hmeas n)
  rw [hfun]
  have h2 := h.ennrpow_const (1 / p.toReal)
  have hzero : (0 : ℝ≥0∞) ^ (1 / p.toReal) = 0 := ENNReal.zero_rpow_of_pos hq
  rw [hzero] at h2
  exact h2

/-- **两项 `q` 次幂的积分不等式**：`∫⁻ |f+g|^q ≤ 2^{q-1}(∫⁻|f|^q + ∫⁻|g|^q)`。 -/
theorem trace_lintegral_add_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} (hq : 1 ≤ q) {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (_hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ENNReal.ofReal |f x + g x| ^ q ∂μ
      ≤ ENNReal.ofReal (2 ^ (q - 1)) *
          (∫⁻ x, ENNReal.ofReal |f x| ^ q ∂μ
            + ∫⁻ x, ENNReal.ofReal |g x| ^ q ∂μ) := by
  have hq0 : 0 ≤ q := le_trans zero_le_one hq
  have hpt : ∀ x, ENNReal.ofReal |f x + g x| ^ q
      ≤ ENNReal.ofReal (2 ^ (q - 1)) *
          (ENNReal.ofReal |f x| ^ q + ENNReal.ofReal |g x| ^ q) := by
    intro x
    have habs : |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    have h1 : |f x + g x| ^ q ≤ (|f x| + |g x|) ^ q :=
      Real.rpow_le_rpow (abs_nonneg _) habs hq0
    have h2 : (|f x| + |g x|) ^ q ≤ 2 ^ (q - 1) * (|f x| ^ q + |g x| ^ q) :=
      trace_two_add_rpow_le hq (abs_nonneg _) (abs_nonneg _)
    have h3 : ENNReal.ofReal |f x + g x| ^ q = ENNReal.ofReal (|f x + g x| ^ q) :=
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0
    have h4 : ENNReal.ofReal (|f x| ^ q) = ENNReal.ofReal |f x| ^ q :=
      (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0).symm
    have h5 : ENNReal.ofReal (|g x| ^ q) = ENNReal.ofReal |g x| ^ q :=
      (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0).symm
    rw [h3, ← h4, ← h5]
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)]
    exact ENNReal.ofReal_le_ofReal (le_trans h1 h2)
  have hconst : ENNReal.ofReal (2 ^ (q - 1)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeasF : AEMeasurable (fun x => ENNReal.ofReal |f x| ^ q) μ :=
    (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal |t| ^ q).comp_aemeasurable
      hf.aemeasurable
  calc ∫⁻ x, ENNReal.ofReal |f x + g x| ^ q ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (2 ^ (q - 1)) *
          (ENNReal.ofReal |f x| ^ q + ENNReal.ofReal |g x| ^ q) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (2 ^ (q - 1)) *
          ∫⁻ x, (ENNReal.ofReal |f x| ^ q + ENNReal.ofReal |g x| ^ q) ∂μ :=
        lintegral_const_mul' _ _ hconst
    _ = ENNReal.ofReal (2 ^ (q - 1)) *
          (∫⁻ x, ENNReal.ofReal |f x| ^ q ∂μ + ∫⁻ x, ENNReal.ofReal |g x| ^ q ∂μ) := by
        rw [lintegral_add_left' hmeasF]

/-- **支集局部化**：`f` 在 `s \ t` 上为零、在 `s ∩ t` 上被 `g` 控制，则
`∫_s f ≤ ∫_{s∩t} g`。 -/
theorem trace_lintegral_le_of_zero_outside {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {f g : α → ℝ≥0∞} (hzero : ∀ x ∈ s, x ∉ t → f x = 0)
    (hfg : ∀ x ∈ s ∩ t, f x ≤ g x) :
    ∫⁻ x in s, f x ∂μ ≤ ∫⁻ x in s ∩ t, g x ∂μ := by
  have h1 : ∫⁻ x in s, f x ∂μ = ∫⁻ x in s ∩ t, f x ∂μ := by
    rw [← lintegral_indicator (hs.inter ht), ← lintegral_indicator hs]
    refine lintegral_congr fun x => ?_
    by_cases hxs : x ∈ s
    · by_cases hxt : x ∈ t
      · simp [hxs, hxt]
      · simp [hxs, hxt, hzero x hxs hxt]
    · simp [hxs]
  rw [h1, ← lintegral_indicator (hs.inter ht), ← lintegral_indicator (hs.inter ht)]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ s ∩ t
  · simp only [Set.indicator_of_mem hx]; exact hfg x hx
  · simp [Set.indicator_of_notMem hx]

/-! ## 二、边界层的收缩极限 -/

/-- `x ∈ U` 时 `d x > 0`（`U` 开、`Uᶜ` 非空）。 -/
theorem traceBndDist_pos_of_mem {U : Set (traceRn (m + 1))} (hU : IsOpen U)
    (hUc : Uᶜ.Nonempty) {x : traceRn (m + 1)} (hx : x ∈ U) : 0 < traceBndDist U x := by
  have hnot : x ∉ closure (Uᶜ) := by
    rw [hU.isClosed_compl.closure_eq]
    exact fun h => h hx
  have h := (Metric.infDist_pos_iff_notMem_closure hUc).1 hnot
  simpa only [traceBndDist] using h

/-! ### 甲、固定测试序列 `1/(k+1)` 的各组成部分

把收缩引理用到的四个成分各自抽成独立引理。这样庞大的积分项只出现在引理的**陈述**里，
主证明中它们退化为不透明常数的应用，避免 `whnf` 反复展开（此前正是在这里耗尽心跳）。 -/

/-- 边界层 `U ∩ {d < 1/(k+1)}` 可测。 -/
theorem trace_measurable_layer (U : Set (traceRn (m + 1))) (hU : IsOpen U) (k : ℕ) :
    MeasurableSet (U ∩ {x : traceRn (m + 1) |
      traceBndDist U x < 1 / ((k : ℝ) + 1)}) :=
  hU.measurableSet.inter (measurableSet_lt (traceBndDist_continuous U).measurable measurable_const)

/-- 边界层随 `k` 递减。 -/
theorem trace_antitone_layer (U : Set (traceRn (m + 1))) :
    Antitone fun k : ℕ => U ∩ {x : traceRn (m + 1) |
      traceBndDist U x < 1 / ((k : ℝ) + 1)} := by
  intro k l hkl x hx
  have hxd : traceBndDist U x < 1 / ((l : ℝ) + 1) := hx.2
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlk : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hkl 1
  exact ⟨hx.1, lt_of_lt_of_le hxd (one_div_le_one_div_of_le h1 hlk)⟩

/-- 边界层的交为空（`U` 内 `d > 0`）。 -/
theorem trace_iInter_layer_eq_empty {U : Set (traceRn (m + 1))} (hU : IsOpen U)
    (hUc : Uᶜ.Nonempty) :
    (⋂ k : ℕ, U ∩ {x : traceRn (m + 1) | traceBndDist U x < 1 / ((k : ℝ) + 1)}) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hxU : x ∈ U := (Set.mem_iInter.1 hx 0).1
  have hd : ∀ k : ℕ, traceBndDist U x < 1 / ((k : ℝ) + 1) :=
    fun k => (Set.mem_iInter.1 hx k).2
  have hd0 : traceBndDist U x ≤ 0 := by
    by_contra h
    have h' : 0 < traceBndDist U x := not_le.mp h
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt h'
    exact absurd (hd k) (not_lt.mpr hk.le)
  have hpos : 0 < traceBndDist U x := traceBndDist_pos_of_mem hU hUc hxU
  linarith

/-- 边界层的测度有限（`U` 有界）。 -/
theorem trace_measure_layer_ne_top {U : Set (traceRn (m + 1))} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) :
    ∃ k : ℕ, (volume.restrict U) (U ∩ {x : traceRn (m + 1) |
      traceBndDist U x < 1 / ((k : ℝ) + 1)}) ≠ ⊤ := by
  refine ⟨(0 : ℕ), ?_⟩
  have hle : (volume.restrict U) (U ∩ {x : traceRn (m + 1) |
      traceBndDist U x < 1 / ((0 : ℝ) + 1)}) ≤ volume U := by
    have h2 : (volume.restrict U) (U ∩ {x : traceRn (m + 1) |
        traceBndDist U x < 1 / ((0 : ℝ) + 1)}) ≤ (volume.restrict U) U :=
      measure_mono Set.inter_subset_left
    have h3 : (volume.restrict U) U = volume U := by
      rw [Measure.restrict_apply (μ := volume) (s := U) (t := U) hU.measurableSet,
        Set.inter_self]
    rwa [h3] at h2
  exact ne_of_lt (lt_of_le_of_lt hle hUb.measure_lt_top)

/-- **固定测试序列上的积分趋于零**：`∫_{U ∩ {d < 1/(k+1)}} f → 0`。 -/
theorem trace_lintegral_layer_fixed_tendsto_zero {U : Set (traceRn (m + 1))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Uᶜ.Nonempty)
    {f : traceRn (m + 1) → ℝ≥0∞} (hfin : ∫⁻ x, f x ∂(volume.restrict U) ≠ ⊤) :
    Tendsto (fun k : ℕ => ∫⁻ x in U ∩ {x : traceRn (m + 1) |
      traceBndDist U x < 1 / ((k : ℝ) + 1)}, f x) atTop (nhds 0) := by
  have hzero : (volume.restrict U) (⋂ k : ℕ, U ∩ {x : traceRn (m + 1) |
      traceBndDist U x < 1 / ((k : ℝ) + 1)}) = 0 := by
    rw [trace_iInter_layer_eq_empty hU hUc]
    simp
  have hmain : Tendsto (fun k : ℕ => ∫⁻ x in U ∩ {x : traceRn (m + 1) |
      traceBndDist U x < 1 / ((k : ℝ) + 1)}, f x ∂(volume.restrict U)) atTop (nhds 0) :=
    trace_lintegral_antitone_tendsto_zero (μ := volume.restrict U) (f := f)
      (A := fun k : ℕ => U ∩ {x : traceRn (m + 1) |
        traceBndDist U x < 1 / ((k : ℝ) + 1)})
      hfin (fun k => (trace_measurable_layer U hU k).nullMeasurableSet) (trace_antitone_layer U)
      (trace_measure_layer_ne_top hU hUb) hzero
  have hEq : (fun k : ℕ => ∫⁻ x in U ∩ {x : traceRn (m + 1) |
        traceBndDist U x < 1 / ((k : ℝ) + 1)}, f x ∂(volume.restrict U))
      = (fun k : ℕ => ∫⁻ x in U ∩ {x : traceRn (m + 1) |
        traceBndDist U x < 1 / ((k : ℝ) + 1)}, f x) := by
    funext k
    rw [Measure.restrict_restrict_of_subset Set.inter_subset_left]
  rw [hEq] at hmain
  exact hmain

/-- **收缩边界层上的积分趋于零**：`η → 0`、`η > 0`、`∫⁻ f ≠ ⊤` 时
`∫_{U ∩ {d < η}} f → 0`。

证明：对固定的 `k`，由 `trace_lintegral_layer_fixed_tendsto_zero` 有
`∫_{U ∩ {d < 1/(k+1)}} f < b`（充分大的 `k`）；再由 `η n → 0`，
`n ≥ k` 且 `η n < 1/(k+1)` 时 `U ∩ {d < η n} ⊆ U ∩ {d < 1/(k+1)}`。
收尾用抽象引理 `trace_tendsto_nhds_zero_of_forall_lt`，避免在含大积分项的目标上展开
`tendsto_order`。 -/
theorem trace_lintegral_layer_shrink_tendsto_zero {U : Set (traceRn (m + 1))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Uᶜ.Nonempty)
    {f : traceRn (m + 1) → ℝ≥0∞} (hfin : ∫⁻ x, f x ∂(volume.restrict U) ≠ ⊤)
    {η : ℕ → ℝ} (_hη0 : ∀ n, 0 < η n) (hη : Tendsto η atTop (nhds 0)) :
    Tendsto (fun n => ∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η n}, f x)
      atTop (nhds 0) := by
  have hbase := trace_lintegral_layer_fixed_tendsto_zero hU hUb hUc hfin
  refine trace_tendsto_nhds_zero_of_forall_lt (fun b hb => ?_)
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((tendsto_order.1 hbase).2 b hb)
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hev : ∀ᶠ n in atTop, η n < 1 / ((k : ℝ) + 1) := hη.eventually (Iio_mem_nhds hpos)
  filter_upwards [hev, eventually_ge_atTop k] with n hn hnk
  have hsub : U ∩ {x : traceRn (m + 1) | traceBndDist U x < η n} ⊆
      U ∩ {x : traceRn (m + 1) | traceBndDist U x < 1 / ((k : ℝ) + 1)} := by
    intro x hx
    exact ⟨hx.1, lt_trans hx.2 hn⟩
  exact lt_of_le_of_lt (lintegral_mono_set hsub) (hk k le_rfl)

/-! ## 三、有界集的补集非空 -/

/-- `traceRn (m+1)` 中有界集的补集非空。 -/
theorem trace_compl_nonempty_of_isBounded {U : Set (traceRn (m + 1))}
    (hUb : Bornology.IsBounded U) : Uᶜ.Nonempty := by
  obtain ⟨R, hR⟩ := hUb.subset_closedBall (0 : traceRn (m + 1))
  refine ⟨(max R 0 + 1) • EuclideanSpace.single (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) (1 : ℝ), ?_⟩
  simp only [Set.mem_compl_iff]
  intro hmem
  have h1 := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right] at h1
  have hnorm : ‖(max R 0 + 1) • EuclideanSpace.single (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) (1 : ℝ)‖
      = max R 0 + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < max R 0 + 1)]
    simp
  rw [hnorm] at h1
  linarith [le_max_left R 0]

/-! ## 四、截断的导数在 `{d ≥ 3δ}` 上为零 -/

/-- `ζ_δ ≡ 1` 于 `{d ≥ 3δ}` 的**开邻域**，故其导数在该集合上为零。 -/
theorem traceCutoff_fderiv_eq_zero_of_three_le {U : Set (traceRn (m + 1))} {δ : ℝ}
    (hδ : 0 < δ) {z : traceRn (m + 1)} (hz : 3 * δ ≤ traceBndDist U z) :
    fderiv ℝ (traceCutoff U δ hδ) z = 0 := by
  have hε := traceCutoff_eps_pos hδ
  have hz' : 2 * δ < traceBndDistSmooth U (δ / 4) hε z := by
    have h := le_traceBndDistSmooth (U := U) hε z
    linarith
  have hmem : ∀ᶠ y in nhds z, 2 * δ < traceBndDistSmooth U (δ / 4) hε y :=
    (traceBndDistSmooth_continuous (U := U) hε).continuousAt.eventually
      (isOpen_Ioi.mem_nhds hz')
  have heq : traceCutoff U δ hδ =ᶠ[nhds z] fun _ => (1 : ℝ) := by
    filter_upwards [hmem] with y hy
    rw [traceCutoff_apply, Real.smoothTransition.eq_one_iff_one_le]
    have h2 : (2 : ℝ) ≤ traceBndDistSmooth U (δ / 4) hε y / δ := (le_div_iff₀ hδ).mpr (by linarith)
    linarith
  rw [heq.fderiv_eq]
  simp

/-! ## 五、主定理的定量输入

主定理 `memWkp0On_of_traceClass_eq_zero` 的组装需要下面四个**定量**输入：

1. `∫⁻ ofReal|f|^q` 的有限性判据（把 `MemLp` / `eLpNorm ≠ ⊤` 转成 `lintegral` 有限，
   这是收缩引理 `trace_lintegral_layer_shrink_tendsto_zero` 的前提 `hfin`）；
2. 迹为零的定量形式：光滑逼近的**边界质量** `∫_{∂U} |a_m|^p dσ → 0`；
3. 光滑逼近的**内部** `L^p` 收敛（写成 `∫⁻ ofReal|·|^q` 形式，便于与层估计对接）；
4. 截断尺度 `δ_m = ε_m + 1/(m+1)` 的基本性质（正性、趋于零、`ε_m ≤ δ_m`、
   `ofReal (ε_m^q) ≤ ofReal (δ_m^q)`）。 -/

section Quantitative

variable {n : ℕ}

/-- `eLpNorm` 有限 ⟹ `∫⁻ ofReal|f|^q` 有限。 -/
theorem trace_lintegral_ofReal_rpow_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (h : eLpNorm f p μ ≠ ⊤) :
    ∫⁻ x, ENNReal.ofReal |f x| ^ p.toReal ∂μ ≠ ⊤ := by
  rw [trace_lintegral_ofReal_rpow_eq_eLpNorm_rpow hp0 hptop hf]
  exact ENNReal.rpow_ne_top_of_nonneg (le_of_lt (ENNReal.toReal_pos hp0 hptop)) h

/-- `MemLp` ⟹ `∫⁻ ofReal|f|^q` 有限。 -/
theorem trace_lintegral_ofReal_rpow_lt_top_of_memLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) {f : α → ℝ}
    (hf : MemLp f p μ) :
    ∫⁻ x, ENNReal.ofReal |f x| ^ p.toReal ∂μ ≠ ⊤ :=
  trace_lintegral_ofReal_rpow_lt_top hp0 hptop hf.aestronglyMeasurable hf.eLpNorm_lt_top.ne

/-- 曲面测度已支撑在 `∂U` 上，故 `∫_{∂U}` 与全空间积分相同。 -/
theorem trace_lintegral_frontier_restrict {U : Set (traceRn n)} {h : traceRn n → ℝ≥0∞} :
    ∫⁻ z in frontier U, h z ∂(traceSurfaceMeasure U) = ∫⁻ z, h z ∂(traceSurfaceMeasure U) := by
  unfold traceSurfaceMeasure
  rw [Measure.restrict_restrict measurableSet_frontier, Set.inter_self]

/-- **边界质量的 `ε^q` 形式**：`∫_{∂U} |f|^q dσ = ofReal (ε^q)`，其中
`ε = ‖f‖_{L^p(σ)}`。这是把层估计的边界项与 `ε_m` 对齐的桥。 -/
theorem trace_boundary_lintegral_eq_ofReal_rpow [NeZero n] {p : ℝ≥0∞} {U : Set (traceRn n)}
    (hp0 : p ≠ 0) (hptop : p ≠ ⊤) {f : traceRn n → ℝ}
    (hf : AEStronglyMeasurable f (traceSurfaceMeasure U))
    (hfin : eLpNorm f p (traceSurfaceMeasure U) ≠ ⊤) :
    ∫⁻ z in frontier U, ENNReal.ofReal |f z| ^ p.toReal ∂(traceSurfaceMeasure U)
      = ENNReal.ofReal ((eLpNorm f p (traceSurfaceMeasure U)).toReal ^ p.toReal) := by
  have hq : 0 ≤ p.toReal := le_of_lt (ENNReal.toReal_pos hp0 hptop)
  have hbase : (eLpNorm f p (traceSurfaceMeasure U)) ^ p.toReal
      = ENNReal.ofReal ((eLpNorm f p (traceSurfaceMeasure U)).toReal ^ p.toReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_rpow_of_nonneg (by positivity) hq
  rw [trace_lintegral_frontier_restrict,
    trace_lintegral_ofReal_rpow_eq_eLpNorm_rpow hp0 hptop hf, hbase]

/-- **边界质量趋于零**（规范迹为零的定量形式）：光滑逼近 `a_m := (traceApproxData G hu).1 m`
在 `∂U` 上的 `L^p(σ)` 质量趋于零。 -/
theorem trace_approx_boundary_lintegral_tendsto_zero [NeZero n] {p : ℝ≥0∞}
    {U : Set (traceRn n)} (G : traceGeo p U) {u : traceRn n → ℝ}
    (hu : MemWkpOn p 1 U u) (h0 : traceClass G u = 0) :
    Tendsto (fun m => ∫⁻ z in frontier U,
        ENNReal.ofReal |(traceApproxData G hu).1 m z| ^ p.toReal
        ∂(traceSurfaceMeasure U)) atTop (nhds 0) := by
  classical
  haveI : Fact (1 ≤ p) := ⟨G.one_le_p⟩
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact absurd G.one_le_p (not_le.mpr zero_lt_one)
  have hpne : p ≠ ⊤ := G.p_ne_top
  have hcd : ∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) ((traceApproxData G hu).1 m) := fun m =>
    traceApproxData_contDiff G hu m
  -- 迹的光滑逼近在 `L^p(σ)` 中趋于零
  have htr := trace_traceSmoothLp_tendsto_zero (G := G) hu h0
  have hlp : Tendsto (fun m => eLpNorm ((traceApproxData G hu).1 m) p
      (traceSurfaceMeasure U)) atTop (nhds 0) := by
    have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (p := p) (μ := traceSurfaceMeasure U)
      (f := fun m => traceSmoothLp G.isBounded G.isC1Boundary p ((traceApproxData G hu).1 m)
        ((hcd m).continuous)) (f_lim := 0)).mp htr
    have hEq : (fun m => eLpNorm (⇑(traceSmoothLp G.isBounded G.isC1Boundary p
          ((traceApproxData G hu).1 m) ((hcd m).continuous))
          - ⇑(0 : Lp ℝ p (traceSurfaceMeasure U))) p (traceSurfaceMeasure U))
        = fun m => eLpNorm ((traceApproxData G hu).1 m) p (traceSurfaceMeasure U) := by
      funext m
      exact eLpNorm_congr_ae (by
        filter_upwards [traceSmoothLp_coeFn G.isBounded G.isC1Boundary p
            ((traceApproxData G hu).1 m) ((hcd m).continuous),
          Lp.coeFn_zero (p := p) (μ := traceSurfaceMeasure U) (E := ℝ)] with z hz hz0
        simp only [Pi.sub_apply, hz, hz0, Pi.zero_apply, sub_zero])
    rw [hEq] at h1
    exact h1
  -- 转成 `∫⁻`
  have hmeas : ∀ m, AEStronglyMeasurable
      (fun z => (traceApproxData G hu).1 m z - 0) (traceSurfaceMeasure U) := fun m =>
    (((hcd m).continuous).aestronglyMeasurable).sub aestronglyMeasurable_const
  have hconv : Tendsto (fun m => ∫⁻ z, ENNReal.ofReal
      |(traceApproxData G hu).1 m z - 0| ^ p.toReal ∂(traceSurfaceMeasure U)) atTop (nhds 0) :=
    trace_tendsto_lintegral_of_tendsto_eLpNorm (μ := traceSurfaceMeasure U) hp0 hpne hmeas
      (by simpa using hlp)
  have hgoal : (fun m => ∫⁻ z in frontier U,
        ENNReal.ofReal |(traceApproxData G hu).1 m z| ^ p.toReal ∂(traceSurfaceMeasure U))
      = fun m => ∫⁻ z, ENNReal.ofReal
          |(traceApproxData G hu).1 m z - 0| ^ p.toReal ∂(traceSurfaceMeasure U) := by
    funext m
    rw [trace_lintegral_frontier_restrict]
    simp only [sub_zero]
  rw [hgoal]
  exact hconv

/-- **光滑逼近的内部 `L^p` 收敛**（`∫⁻ ofReal|·|^q` 形式，便于与层估计对接）。 -/
theorem trace_approx_jet_lintegral_tendsto_zero [NeZero n] {p : ℝ≥0∞}
    {U : Set (traceRn n)} (G : traceGeo p U) {u : traceRn n → ℝ} (hu : MemWkpOn p 1 U u) :
    ∀ (α : MultiIndex n), α.length ≤ 1 →
      Tendsto (fun m => ∫⁻ x, ENNReal.ofReal
        |iterDeriv ((traceApproxData G hu).1 m) α x - (traceApproxData G hu).2 α x| ^ p.toReal
        ∂(volume.restrict U)) atTop (nhds 0) := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact absurd G.one_le_p (not_le.mpr zero_lt_one)
  have hpne : p ≠ ⊤ := G.p_ne_top
  intro α hα
  have hAEM : AEStronglyMeasurable ((traceApproxData G hu).2 α) (volume.restrict U) := by
    obtain ⟨gp, hgp, hgl⟩ := hu α hα
    have hae : gp =ᵐ[volume.restrict U] (traceApproxData G hu).2 α :=
      ae_restrict_of_ae (HasWeakDerivMulti.ae_eq (traceApproxData_jet G hu hα).1 hgp).symm
    exact hgl.aestronglyMeasurable.congr hae
  have hmeas : ∀ m, AEStronglyMeasurable
      (fun x => iterDeriv ((traceApproxData G hu).1 m) α x
        - (traceApproxData G hu).2 α x) (volume.restrict U) := fun m =>
    (((contDiff_iterDeriv (traceApproxData_contDiff G hu m) α).continuous).aestronglyMeasurable).sub
      hAEM
  exact trace_tendsto_lintegral_of_tendsto_eLpNorm (μ := volume.restrict U) hp0 hpne hmeas
    (traceApproxData_jet G hu hα).2

/-- 迹的 `L^p(σ)` 范数 `ε_m = ‖tr a_m‖_{L^p(σ)}`（截断尺度的基础）。 -/
noncomputable def traceEps [NeZero n] {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {u : traceRn n → ℝ} (hu : MemWkpOn p 1 U u) (m : ℕ) : ℝ :=
  (eLpNorm ((traceApproxData G hu).1 m) p (traceSurfaceMeasure U)).toReal

/-- 截断尺度 `δ_m = ε_m + 1/(m+1)`。 -/
noncomputable def traceDelta [NeZero n] {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {u : traceRn n → ℝ} (hu : MemWkpOn p 1 U u) (m : ℕ) : ℝ :=
  traceEps G hu m + 1 / ((m : ℝ) + 1)

theorem traceEps_nonneg [NeZero n] {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {u : traceRn n → ℝ} (hu : MemWkpOn p 1 U u) (m : ℕ) : 0 ≤ traceEps G hu m :=
  ENNReal.toReal_nonneg

theorem traceEps_le_delta [NeZero n] {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {u : traceRn n → ℝ} (hu : MemWkpOn p 1 U u) (m : ℕ) :
    traceEps G hu m ≤ traceDelta G hu m := by
  have h : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  simp only [traceDelta]
  linarith

theorem traceDelta_pos [NeZero n] {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {u : traceRn n → ℝ} (hu : MemWkpOn p 1 U u) (m : ℕ) : 0 < traceDelta G hu m := by
  have h : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have h2 := traceEps_nonneg G hu m
  simp only [traceDelta]
  linarith

/-- `ε_m → 0`（由边界质量趋于零）。 -/
theorem traceEps_tendsto_zero [NeZero n] {p : ℝ≥0∞} {U : Set (traceRn n)}
    (G : traceGeo p U) {u : traceRn n → ℝ} (hu : MemWkpOn p 1 U u)
    (h0 : traceClass G u = 0) :
    Tendsto (fun m => traceEps G hu m) atTop (nhds 0) := by
  classical
  haveI : Fact (1 ≤ p) := ⟨G.one_le_p⟩
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact absurd G.one_le_p (not_le.mpr zero_lt_one)
  have hpne : p ≠ ⊤ := G.p_ne_top
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpne
  have hcd : ∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) ((traceApproxData G hu).1 m) := fun m =>
    traceApproxData_contDiff G hu m
  -- 边界质量趋于零 ⟹ `eLpNorm` 趋于零
  have hbd := trace_approx_boundary_lintegral_tendsto_zero (G := G) hu h0
  have hlp : Tendsto (fun m => eLpNorm ((traceApproxData G hu).1 m) p
      (traceSurfaceMeasure U)) atTop (nhds 0) := by
    have hmeas : ∀ m, AEStronglyMeasurable
        (fun z => (traceApproxData G hu).1 m z - 0) (traceSurfaceMeasure U) := fun m =>
      (((hcd m).continuous).aestronglyMeasurable).sub aestronglyMeasurable_const
    have hgoal : (fun m => ∫⁻ z in frontier U,
          ENNReal.ofReal |(traceApproxData G hu).1 m z| ^ p.toReal ∂(traceSurfaceMeasure U))
        = fun m => ∫⁻ z, ENNReal.ofReal
            |(traceApproxData G hu).1 m z - 0| ^ p.toReal ∂(traceSurfaceMeasure U) := by
      funext m
      rw [trace_lintegral_frontier_restrict]
      simp only [sub_zero]
    have h2 : Tendsto (fun m => eLpNorm (fun z => (traceApproxData G hu).1 m z - 0) p
        (traceSurfaceMeasure U)) atTop (nhds 0) :=
      trace_tendsto_eLpNorm_of_tendsto_lintegral hp0 hpne hmeas (by rw [← hgoal]; exact hbd)
    simpa using h2
  -- `toReal` 连续
  have hall : ∀ m, eLpNorm ((traceApproxData G hu).1 m) p (traceSurfaceMeasure U) ≠ ⊤ := fun m =>
    (traceMemLp_of_continuous G.isBounded G.isC1Boundary ((hcd m).continuous)).eLpNorm_lt_top.ne
  have h3 : Tendsto (fun m => (eLpNorm ((traceApproxData G hu).1 m) p
      (traceSurfaceMeasure U)).toReal) atTop (nhds (0 : ℝ)) := by
    have h4 : Tendsto (fun m => (eLpNorm ((traceApproxData G hu).1 m) p
        (traceSurfaceMeasure U)).toReal) atTop (nhds (0 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal_iff (f := fun m => eLpNorm ((traceApproxData G hu).1 m) p
        (traceSurfaceMeasure U)) (fi := atTop) hall (by simp)).mpr hlp
    simpa using h4
  simpa only [traceEps] using h3

/-- `δ_m → 0`。 -/
theorem traceDelta_tendsto_zero [NeZero n] {p : ℝ≥0∞} {U : Set (traceRn n)}
    (G : traceGeo p U) {u : traceRn n → ℝ} (hu : MemWkpOn p 1 U u)
    (h0 : traceClass G u = 0) :
    Tendsto (fun m => traceDelta G hu m) atTop (nhds 0) := by
  have hε := traceEps_tendsto_zero (G := G) hu h0
  have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (nhds 0) := by
    have hshift : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    exact hshift.inv_tendsto_atTop
  have h2 : Tendsto (fun m => traceEps G hu m + 1 / ((m : ℝ) + 1)) atTop (nhds (0 + 0)) := by
    have h3 := hε.add h1
    simpa only [← one_div] using h3
  simpa only [traceDelta, add_zero] using h2

/-- **`ε_m^q ≤ δ_m^q`**（层估计除以 `δ^p` 后第一项收敛的关键）。 -/
theorem traceEps_rpow_le_delta_rpow [NeZero n] {p : ℝ≥0∞} {U : Set (traceRn n)}
    (G : traceGeo p U) {u : traceRn n → ℝ} (hu : MemWkpOn p 1 U u) (m : ℕ) :
    ENNReal.ofReal ((traceEps G hu m) ^ p.toReal)
      ≤ ENNReal.ofReal ((traceDelta G hu m) ^ p.toReal) := by
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (traceEps_nonneg G hu m)
    (traceEps_le_delta G hu m) ENNReal.toReal_nonneg)

end Quantitative

/-- 逐点两项不等式：`ofReal|x+y|^q ≤ ofReal(2^{q-1}) (ofReal|x|^q + ofReal|y|^q)`。

这是 `trace_lintegral_add_rpow_le` 的逐点内核，单独抽出以便在边界层估计中反复使用。 -/
theorem trace_ofReal_abs_add_rpow_le {q : ℝ} (hq : 1 ≤ q) (x y : ℝ) :
    ENNReal.ofReal |x + y| ^ q ≤ ENNReal.ofReal (2 ^ (q - 1)) *
      (ENNReal.ofReal |x| ^ q + ENNReal.ofReal |y| ^ q) := by
  have hq0 : 0 ≤ q := le_trans zero_le_one hq
  have habs : |x + y| ≤ |x| + |y| := abs_add_le _ _
  have h1 : |x + y| ^ q ≤ (|x| + |y|) ^ q :=
    Real.rpow_le_rpow (abs_nonneg _) habs hq0
  have h2 : (|x| + |y|) ^ q ≤ 2 ^ (q - 1) * (|x| ^ q + |y| ^ q) :=
    trace_two_add_rpow_le hq (abs_nonneg _) (abs_nonneg _)
  have h3 : ENNReal.ofReal |x + y| ^ q = ENNReal.ofReal (|x + y| ^ q) :=
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0
  have h4 : ENNReal.ofReal (|x| ^ q) = ENNReal.ofReal |x| ^ q :=
    (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0).symm
  have h5 : ENNReal.ofReal (|y| ^ q) = ENNReal.ofReal |y| ^ q :=
    (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0).symm
  rw [h3, ← h4, ← h5]
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)]
  exact ENNReal.ofReal_le_ofReal (le_trans h1 h2)

end LeanProject.PDE
