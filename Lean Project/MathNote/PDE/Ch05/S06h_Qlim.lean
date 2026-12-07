import MathNote.PDE.Ch05.S06g_PInfLoc
import MathNote.PDE.Ch05.S08k_Hardy

/-!
# 第 5 章 §5.4／§5.6 收尾：`p = ∞` 的局部载体复合估计（`q → ∞` 取极限）

对应 LaTeX：`contents/Chapter-05/section-03.tex` 的
`proposition:ch05-复合Wkp` 的 `\textbf{Step 7}`（L1973–1981）、
`section-04.tex` 的 `theorem:ch05-扩张定理` 的 `p = ∞` 情形（L2788–2916），
以及 `section-06.tex` 的 `theorem:ch05-W1p有界估计` 的 `p = ∞` 分支（L646–680）。

## 本文件补的内容

`S06g` 只把 `p = ∞` 的复合做到了**带截断**（`tsupport χ ⊆ Θ.source`），
而边界片要求**不带截断**的局部载体复合估计 `u ↦ u∘Θ`（截断随后再做，见
`S04v` 的 `ext_exists_boundary_piece_k_touch` 第 5 步）。按 `\textbf{Step 7}` 的路线：

1. `U` 有界 ⟹ `W^{k,∞}(U) ⊆ W^{k,q}(U)`（任意有限 `q ≥ 1`）；
2. 用 `S04s` 的 `ext_exists_comp_loc_le_k`（`p = q`）得 `u∘Θ ∈ W^{k,q}(Θ.source)` 与半范数界；
3. 射流与 `q` 无关（`ExtWkpJet.eq_jet_of_ae_eq`：弱导数 a.e. 唯一）；
4. 令 `q → ∞` 取半范数界：`C_det^{1/q} → 1`，故极限常数为 `(#项)·(1+M+⋯+M^k)`。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| 有限指数一致界 ⟹ `L^∞` 界 | `s06h_eLpNorm_top_le_of_forall_finite` |
| 有限测度上 `‖·‖_{L^q} ≤ ‖·‖_{L^∞}·(μ univ+1)` | `s06h_eLpNorm_le_top_mul` |
| `μ univ ^ r ≤ μ univ + 1`（`0 ≤ r ≤ 1`） | `s06h_rpow_univ_le` |
| `ofReal a * X = ofReal (a * X.toReal)` | `s06h_ofReal_mul_toReal` |
| `W^{k,∞}` 载体降到有限指数（同一射流代表） | `s06hJetOfTop` |
| 降指数后半范数不增（乘 `μ univ + 1`） | `s06h_finite_le_top_mul` |
| **局部载体复合估计（`p = ∞`，无截断）** | `s06h_comp_loc_top` |
| **边界片（`p = ∞`，支撑触及界面）** | `s06h_boundary_piece_k_touch_top` |
| **扩张定理（`p = ∞`，定量）** | `s06h_extension_exists_norm_infty` |
| **`theorem:ch05-W1p有界估计` 的 `p = ∞` 分支** | `s06h_w1p_bounded_estimate_infty` |
-/

open MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 由所有有限指数的一致 `L^q` 界得 `L^∞` 界

这是「`q → ∞` 取极限」的分析核心：若 `‖f‖_{L^q} ≤ B` 对一切有限 `q ≥ 1` 成立，
则 `‖f‖_{L^∞} ≤ B`。证明用 Chebyshev–Markov 不等式
`mul_meas_ge_le_pow_eLpNorm'`：对 `c > B`，
`c^q · μ{|f| ≥ c} ≤ ‖f‖_{L^q}^q ≤ B^q`，故 `μ{|f| ≥ c} ≤ (B/c)^q → 0`。 -/

/-- **由所有有限指数的一致 `L^q` 界得 `L^∞` 界**。

设 `0 ≤ B`、`f` 强可测，且 `∀ q ≥ 1, ‖f‖_{L^q(μ)} ≤ B`。则 `‖f‖_{L^∞(μ)} ≤ B`。 -/
theorem s06h_eLpNorm_top_le_of_forall_finite {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : AEStronglyMeasurable f μ)
    (h : ∀ q : ℕ, 1 ≤ q → eLpNorm f (ENNReal.ofReal (q : ℝ)) μ ≤ ENNReal.ofReal B) :
    eLpNorm f ⊤ μ ≤ ENNReal.ofReal B := by
  classical
  rw [eLpNorm_exponent_top hf]
  -- 对任意 `δ > 0`，把 `c = B + δ` 处的 Chebyshev 界推到 `μ{|f| ≥ c} = 0`
  have hmain : ∀ δ : ℝ, 0 < δ → μ {x | ENNReal.ofReal (B + δ) ≤ ‖f x‖ₑ} = 0 := by
    intro δ hδ
    set c : ℝ := B + δ with hcdef
    have hc : B < c := by rw [hcdef]; linarith
    have hc0 : 0 < c := lt_of_le_of_lt hB hc
    have hq_le : ∀ q : ℕ, 1 ≤ q →
        μ {x | ENNReal.ofReal c ≤ ‖f x‖ₑ} ≤ ENNReal.ofReal ((B / c) ^ q) := by
      intro q hq
      have hqpos : (0 : ℕ) < q := Nat.pos_of_ne_zero (by omega)
      have hq0 : (ENNReal.ofReal (q : ℝ)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by exact_mod_cast hqpos)).ne'
      have hqt : (ENNReal.ofReal (q : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hchev := mul_meas_ge_le_pow_eLpNorm' (μ := μ) (p := ENNReal.ofReal (q : ℝ))
        (f := f) hq0 hqt (ENNReal.ofReal c)
      have hqr : (ENNReal.ofReal (q : ℝ)).toReal = (q : ℝ) := ENNReal.toReal_ofReal (by positivity)
      rw [hqr] at hchev
      -- 右端 `(eLpNorm f q)^q ≤ (ofReal B)^q`
      have hBB : (eLpNorm f (ENNReal.ofReal (q : ℝ)) μ) ^ (q : ℝ) ≤ ENNReal.ofReal B ^ (q : ℝ) :=
        ENNReal.rpow_le_rpow (h q hq) (by positivity)
      have hBq : ENNReal.ofReal B ^ (q : ℝ) = ENNReal.ofReal (B ^ q) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (x := B) (p := (q : ℝ)) hB (by positivity),
          Real.rpow_natCast]
      have hcq : ENNReal.ofReal c ^ (q : ℝ) = ENNReal.ofReal (c ^ q) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (x := c) (p := (q : ℝ)) hc0.le (by positivity),
          Real.rpow_natCast]
      have hchain : ENNReal.ofReal (c ^ q) * μ {x | ENNReal.ofReal c ≤ ‖f x‖ₑ}
          ≤ ENNReal.ofReal (B ^ q) := by
        rw [← hcq, ← hBq]
        exact hchev.trans hBB
      -- 除以 `c^q > 0`
      have hcpos : (0 : ℝ) < c ^ q := pow_pos hc0 q
      have hfac : ENNReal.ofReal (c ^ q) * ENNReal.ofReal ((B / c) ^ q)
          = ENNReal.ofReal (B ^ q) := by
        rw [← ENNReal.ofReal_mul hcpos.le]
        congr 1
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero q hc0.ne')]
      rw [← hfac] at hchain
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hcpos).ne'
        ENNReal.ofReal_ne_top).mp hchain
    have hgoesto : Tendsto (fun q : ℕ => ENNReal.ofReal ((B / c) ^ q)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun q : ℕ => (B / c) ^ q) atTop (𝓝 0) := by
        refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
        rw [div_lt_one (lt_of_le_of_lt hB hc)]
        exact hc
      have h2 : Tendsto (fun q : ℕ => ENNReal.ofReal ((B / c) ^ q)) atTop (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp h1
      simpa using h2
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
    have hev : ∀ᶠ q : ℕ in atTop,
        ENNReal.ofReal ((B / c) ^ q) < (ε : ℝ≥0∞) ∧ 1 ≤ q :=
      ((tendsto_order.1 hgoesto).2 _ (by exact_mod_cast hε)).and (eventually_ge_atTop 1)
    obtain ⟨q, hq, hq1⟩ := hev.exists
    have hfin := (hq_le q hq1).trans hq.le
    simpa using hfin
  -- 由 `δ` 任意小得 a.e. 界
  have hae : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ENNReal.ofReal B := by
    rw [MeasureTheory.ae_iff]
    refine measure_mono_null ?_ (measure_iUnion_null fun k : ℕ =>
      hmain (1 / ((k : ℝ) + 1)) (by positivity))
    intro x hx
    simp only [Set.mem_ofPred_eq, not_le] at hx
    rcases eq_or_ne (‖f x‖ₑ) ⊤ with htop | htop
    · exact Set.mem_iUnion.2 ⟨0, by simp only [Set.mem_ofPred_eq, htop]; exact le_top⟩
    have h1 : ENNReal.ofReal B < ENNReal.ofReal (‖f x‖ₑ).toReal := by
      rw [ENNReal.ofReal_toReal htop]
      exact hx
    have hlt : B < (‖f x‖ₑ).toReal := by
      by_contra hle
      push Not at hle
      exact absurd h1 (not_lt.mpr (ENNReal.ofReal_le_ofReal hle))
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0:ℝ) < (‖f x‖ₑ).toReal - B by linarith)
    refine Set.mem_iUnion.2 ⟨k, ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact eLpNormEssSup_le_of_ae_eNorm_bound hae

/-! ## 2. 有限测度上 `L^q` 与 `L^∞` 半范数的比较 -/

/-- `μ univ ^ r ≤ μ univ + 1`（`μ univ ≠ ⊤`、`0 ≤ r ≤ 1`）。 -/
theorem s06h_rpow_univ_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (hfin : μ Set.univ ≠ ⊤) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    μ Set.univ ^ r ≤ ENNReal.ofReal ((μ Set.univ).toReal + 1) := by
  have ha0 : (0 : ℝ) ≤ (μ Set.univ).toReal := ENNReal.toReal_nonneg
  conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
  rw [ENNReal.ofReal_rpow_of_nonneg ha0 hr0]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt (μ Set.univ).toReal 1 with h1 | h1
  · have h2 : (μ Set.univ).toReal ^ r ≤ 1 := Real.rpow_le_one ha0 h1 hr0
    linarith
  · have h2 : (μ Set.univ).toReal ^ r ≤ (μ Set.univ).toReal :=
      Real.rpow_le_self_of_one_le h1.le hr1
    linarith

/-- **有限测度上 `‖·‖_{L^q} ≤ ‖·‖_{L^∞}·(μ univ + 1)`**（`q ≥ 1`）。 -/
theorem s06h_eLpNorm_le_top_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hfin : μ Set.univ ≠ ⊤) {q : ℕ} (hq : 1 ≤ q) :
    eLpNorm f (ENNReal.ofReal (q : ℝ)) μ
      ≤ eLpNorm f ⊤ μ * ENNReal.ofReal ((μ Set.univ).toReal + 1) := by
  have hq1 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hp0 : (0 : ℝ≥0∞) < ENNReal.ofReal (q : ℝ) := by
    rwa [ENNReal.ofReal_pos]
  have hqr : (ENNReal.ofReal (q : ℝ)).toReal = (q : ℝ) := ENNReal.toReal_ofReal hq1.le
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := μ) (f := f)
    (p := ENNReal.ofReal (q : ℝ)) (q := ⊤) le_top hp0
  rw [hqr, ENNReal.toReal_top, div_zero, sub_zero] at h
  refine h.trans (mul_le_mul' le_rfl ?_)
  refine s06h_rpow_univ_le μ hfin (by positivity) ?_
  have hq1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hone : 1 / (q : ℝ) ≤ 1 / (1 : ℝ) := one_div_le_one_div_of_le (by norm_num) hq1'
  simpa using hone


/-- `ofReal a * X = ofReal (a * X.toReal)`（`X ≠ ⊤`）。 -/
theorem s06h_ofReal_mul_toReal {a : ℝ} (ha : 0 ≤ a) {X : ℝ≥0∞} (hX : X ≠ ⊤) :
    ENNReal.ofReal a * X = ENNReal.ofReal (a * X.toReal) := by
  conv_lhs => rw [show X = ENNReal.ofReal X.toReal from (ENNReal.ofReal_toReal hX).symm]
  rw [← ENNReal.ofReal_mul ha]

/-! ## 3. `W^{k,∞}` 载体降到有限指数 -/

/-- 由 `W^{k,∞}` 载体降到有限指数 `q` 的射流：**分量不变**，只把 `MemLp ⊤` 换成
`MemLp (ofReal q)`（有限测度上 `L^∞ ⊆ L^q`）。 -/
noncomputable def s06hJetOfTop {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc ⊤ k Ω u)
    (hfin : volume Ω ≠ ⊤) (q : ℕ) : ExtWkpJet (ENNReal.ofReal (q : ℝ)) k Ω u where
  jet := (extWkpJetOf hu).jet
  nil := (extWkpJetOf hu).nil
  memLp is his := by
    haveI : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by simpa using lt_top_iff_ne_top.mpr hfin⟩
    exact ((extWkpJetOf hu).memLp is his).mono_exponent le_top
  step is i his := (extWkpJetOf hu).step is i his

/-- 降指数后的半范数不超过 `L^∞` 半范数乘 `(μ univ + 1)`。 -/
theorem s06h_finite_le_top_mul {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc ⊤ k Ω u)
    (hfin : volume Ω ≠ ⊤) {q : ℕ} (hq : 1 ≤ q) :
    wkpENormLoc (ENNReal.ofReal (q : ℝ)) k Ω u
        ((s06hJetOfTop hu hfin q).extMemWkpOnLoc)
      ≤ ENNReal.ofReal ((volume Ω).toReal + 1) * wkpENormLoc ⊤ k Ω u hu := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (q : ℝ) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hq)
  rw [wkpENormLoc_eq_jet hΩ hq1 _ (s06hJetOfTop hu hfin q),
    wkpENormLoc_eq_jet hΩ le_top hu (extWkpJetOf hu)]
  simp only [wkpENormLocJet, s06hJetOfTop]
  have hsum : (∑ is ∈ listsUpTo (n := n) k,
        eLpNorm ((extWkpJetOf hu).jet is) (ENNReal.ofReal (q : ℝ)) (volume.restrict Ω))
      ≤ ∑ is ∈ listsUpTo (n := n) k,
          (eLpNorm ((extWkpJetOf hu).jet is) ⊤ (volume.restrict Ω) *
            ENNReal.ofReal ((volume Ω).toReal + 1)) :=
    Finset.sum_le_sum (fun is _ => by
      have hstep := s06h_eLpNorm_le_top_mul (μ := volume.restrict Ω)
        (f := (extWkpJetOf hu).jet is) (by rw [Measure.restrict_apply_univ]; exact hfin) hq
      rwa [Measure.restrict_apply_univ] at hstep)
  refine hsum.trans ?_
  rw [← Finset.sum_mul]
  exact le_of_eq (mul_comm _ _)

/-! ## 4. 局部载体上的复合估计（`p = ∞`，无截断） -/

set_option maxHeartbeats 4000000 in
/-- **局部载体上的复合估计（`p = ∞`，**不带截断**）** —— `proposition:ch05-复合Wkp`
`\textbf{Step 7}`（L1973–1981）的局部载体形式。

`u ∈ W^{k,∞}(U)`（笔记载体）、`Θ` 双向 `C^k` 的卡、`Θ.target ⊆ U` 时，
`u∘Θ ∈ W^{k,∞}(Θ.source)`，且存在 `C ≥ 0`（只依赖 `n, k, Θ, U, M`）使
`‖u∘Θ‖_{W^{k,∞}(Θ.source)} ≤ C·‖u‖_{W^{k,∞}(U)}`。

证明用 `q → ∞`：每个有限 `q ≥ 1` 用 `S04s` 的 `ext_exists_comp_loc_le_k` 得
`‖u∘Θ‖_{W^{k,q}} ≤ K·C_det^{1/q}·‖u‖_{W^{k,q}}`；射流与 `q` 无关
（`ExtWkpJet.eq_jet_of_ae_eq`），故候选射流的各阶有一致的 `L^q` 界，由
`s06h_eLpNorm_top_le_of_forall_finite` 得 `L^∞` 界。 -/
theorem s06h_comp_loc_top [NeZero n] {k : ℕ}
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {Cdet : ℝ} (hCdet0 : 0 ≤ Cdet)
    (hCbd : ∀ y ∈ Θ.symm.source,
      ENNReal.ofReal |(fderiv ℝ (⇑Θ.symm) y).det| ≤ ENNReal.ofReal Cdet)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => (⇑Θ y).ofLp l) γ x| ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc ⊤ k U u) (hTU : Θ.target ⊆ U),
      ∃ hcomp : extMemWkpOnLoc ⊤ k Θ.source (fun x => u (⇑Θ x)),
        wkpENormLoc ⊤ k Θ.source (fun x => u (⇑Θ x)) hcomp
          ≤ ENNReal.ofReal C * wkpENormLoc ⊤ k U u hu := by
  classical
  -- ═══ 几何：`U` 体积有限、常数非负 ═══
  have hfinU : volume U ≠ ⊤ := by
    have hcpt : IsCompact (closure U) := hUb.isCompact_closure
    exact ne_of_lt (lt_of_le_of_lt (measure_mono (subset_closure)) hcpt.measure_lt_top)
  have hKc0 : 0 ≤ extCompConstK n k M := by
    rw [extCompConstK]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun j _ => pow_nonneg hM0 j))
  have hL0 : (0 : ℝ) ≤ (volume U).toReal + 1 := by positivity
  have hCd0 : (0 : ℝ) ≤ Cdet + 1 := by linarith
  set Cfin : ℝ := ((listsUpTo (n := n) k).card : ℝ) * extCompConstK n k M *
    ((Cdet + 1) * ((volume U).toReal + 1)) with hCfindef
  have hCfin0 : (0 : ℝ) ≤ Cfin := by
    rw [hCfindef]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKc0) (mul_nonneg hCd0 hL0)
  refine ⟨Cfin, hCfin0, ?_⟩
  intro u hu hTU
  -- ═══ 记号 ═══
  set X : ℝ≥0∞ := wkpENormLoc ⊤ k U u hu with hXdef
  have hXtop : X ≠ ⊤ := by
    rw [hXdef]
    exact (wkpENormLocJet_lt_top (extWkpJetOf hu)).ne
  have hX0 : (0 : ℝ) ≤ X.toReal := ENNReal.toReal_nonneg
  -- ═══ Step 1：`p = 2` 的复合射流作为候选射流 ═══
  have hp2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  obtain ⟨hcomp2, -⟩ :=
    ext_exists_comp_loc_le_k (n := n) (k := k) (Θ := Θ) hΘ hΘsymm hCbd
      ENNReal.ofReal_ne_top hp2 ENNReal.ofReal_ne_top hUo hUb hC1
      ((s06hJetOfTop hu hfinU 2).extMemWkpOnLoc) hTU hM0 hM
  set J2 : ExtWkpJet (ENNReal.ofReal 2) k Θ.source (fun x => u (⇑Θ x)) :=
    extWkpJetOf hcomp2 with hJ2def
  -- ═══ Step 2：候选射流各阶有一致的 `L^q` 界 ═══
  have hqbd : ∀ (is : MultiIndex n), is.length ≤ k →
      eLpNorm (J2.jet is) ⊤ (volume.restrict Θ.source)
        ≤ ENNReal.ofReal (extCompConstK n k M * (Cdet + 1) *
            ((volume U).toReal + 1) * X.toReal) := by
    intro is his
    refine s06h_eLpNorm_top_le_of_forall_finite
      (B := extCompConstK n k M * (Cdet + 1) * ((volume U).toReal + 1) * X.toReal)
      (mul_nonneg (mul_nonneg (mul_nonneg hKc0 hCd0) hL0) hX0)
      ((J2.memLp is his).aestronglyMeasurable) ?_
    intro q hq
    -- 有限指数 `q` 的复合射流
    have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (q : ℝ) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hq)
    obtain ⟨hcompq, hcompqle⟩ :=
      ext_exists_comp_loc_le_k (n := n) (k := k) (Θ := Θ) hΘ hΘsymm hCbd
        ENNReal.ofReal_ne_top hq1 ENNReal.ofReal_ne_top hUo hUb hC1
        ((s06hJetOfTop hu hfinU q).extMemWkpOnLoc) hTU hM0 hM
    set Jq : ExtWkpJet (ENNReal.ofReal (q : ℝ)) k Θ.source (fun x => u (⇑Θ x)) :=
      extWkpJetOf hcompq with hJqdef
    -- 射流与 `q` 无关
    have hjeq : J2.jet is =ᵐ[volume.restrict Θ.source] Jq.jet is :=
      ExtWkpJet.eq_jet_of_ae_eq Θ.open_source hp2 hq1 (Filter.EventuallyEq.rfl) J2 Jq is his
    rw [eLpNorm_congr_ae hjeq]
    have hstep1 : eLpNorm (Jq.jet is) (ENNReal.ofReal (q : ℝ)) (volume.restrict Θ.source)
        ≤ wkpENormLoc (ENNReal.ofReal (q : ℝ)) k Θ.source (fun x => u (⇑Θ x)) hcompq := by
      rw [wkpENormLoc_eq_jet Θ.open_source hq1 hcompq Jq]
      exact Finset.single_le_sum
        (f := fun is' => eLpNorm (Jq.jet is') (ENNReal.ofReal (q : ℝ)) (volume.restrict Θ.source))
        (fun i _ => bot_le) (mem_listsUpTo.mpr his)
    refine hstep1.trans (hcompqle.trans ?_)
    -- 常数链：`C_det^{1/q} → 1`、`‖u‖_{W^{k,q}} ≤ (μ univ+1)‖u‖_{W^{k,∞}}`
    have hqr : (ENNReal.ofReal (q : ℝ)).toReal = (q : ℝ) := ENNReal.toReal_ofReal (by positivity)
    have hqr1 : 1 / (q : ℝ) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have h := one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) h1
      simpa using h
    have hdet : ENNReal.ofReal Cdet ^ (1 / (ENNReal.ofReal (q : ℝ)).toReal)
        ≤ ENNReal.ofReal (Cdet + 1) := by
      rw [hqr, ENNReal.ofReal_rpow_of_nonneg (x := Cdet) (p := 1 / (q : ℝ)) hCdet0
        (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_or_gt Cdet 1 with h1 | h1
      · exact (Real.rpow_le_one hCdet0 h1 (by positivity)).trans (by linarith)
      · exact (Real.rpow_le_self_of_one_le h1.le hqr1).trans (by linarith)
    have hUle : wkpENormLoc (ENNReal.ofReal (q : ℝ)) k U u
        ((s06hJetOfTop hu hfinU q).extMemWkpOnLoc)
        ≤ ENNReal.ofReal ((volume U).toReal + 1) * X := by
      rw [hXdef]
      exact s06h_finite_le_top_mul hUo hu hfinU hq
    refine (mul_le_mul' le_rfl (mul_le_mul' hdet hUle)).trans ?_
    rw [s06h_ofReal_mul_toReal hL0 hXtop]
    rw [← ENNReal.ofReal_mul hCd0]
    rw [← ENNReal.ofReal_mul hKc0]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  -- ═══ Step 3：组装 `p = ∞` 的射流并估范数 ═══
  have hmem : ∀ (is : MultiIndex n), is.length ≤ k →
      MemLp (J2.jet is) ⊤ (volume.restrict Θ.source) :=
    fun is his => lt_of_le_of_lt (hqbd is his) ENNReal.ofReal_lt_top
  let Jinf : ExtWkpJet ⊤ k Θ.source (fun x => u (⇑Θ x)) :=
    { jet := J2.jet
      nil := J2.nil
      memLp := hmem
      step := fun is i his => J2.step is i his }
  refine ⟨Jinf.extMemWkpOnLoc, ?_⟩
  have hLHS : wkpENormLoc ⊤ k Θ.source (fun x => u (⇑Θ x)) Jinf.extMemWkpOnLoc
      = ∑ is ∈ listsUpTo (n := n) k, eLpNorm (J2.jet is) ⊤ (volume.restrict Θ.source) := by
    rw [wkpENormLoc_eq_jet Θ.open_source le_top _ Jinf, wkpENormLocJet]
  rw [hLHS]
  have hfin : (∑ is ∈ listsUpTo (n := n) k,
      eLpNorm (J2.jet is) ⊤ (volume.restrict Θ.source))
      ≤ ∑ is ∈ listsUpTo (n := n) k, ENNReal.ofReal
        (extCompConstK n k M * (Cdet + 1) * ((volume U).toReal + 1) * X.toReal) :=
    Finset.sum_le_sum (fun is his => hqbd is (mem_listsUpTo.mp his))
  refine hfin.trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg ((listsUpTo (n := n) k).card))]
  rw [s06h_ofReal_mul_toReal hCfin0 hXtop, hCfindef]
  first | rfl | ring


/-! ## 5. 边界片（`p = ∞`，支撑触及界面）

`S04v` 的 `ext_exists_boundary_piece_k_touch` 的 `p = ∞` 版本：把其中的
复合估计 `ext_exists_comp_loc_le_k`（要求 `p ≠ ⊤`）换成 §4 的 `s06h_comp_loc_top`、
推前＋截断 `ext_exists_comp_truncation_le_k` 换成 `s06f_comp_truncation_top`，
其余（截断、载体提升、高阶反射、推回）逐字保留。 -/

set_option maxHeartbeats 4000000 in
/-- **边界片（支撑触及界面，一般 `k`，`p = ∞`，定量）** —— `\textbf{Step 2}` 的拉平坐标版本。

设 `∂U` 为 `C¹`、`Ψ` 是把 `U ∩ V` 拉平成半空间的开卡、`θ ∈ C_c^∞(V)`。则存在 `C ≥ 0`，
使对每个 `u ∈ W^{k,∞}(U)` 存在 `P ∈ W^{k,∞}(ℝⁿ)`（全空间载体），满足 `P = θ·u` 于 `U`
且 `‖P‖_{W^{k,∞}(ℝⁿ)} ≤ C‖u‖_{W^{k,∞}(U)}`。 -/
theorem s06h_boundary_piece_k_touch_top [NeZero n] {k : ℕ} (hk : 1 ≤ k)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U)
    (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V) (hVsub : V ⊆ Ψ.source)
    (hΨcd : ContDiffOn ℝ (k : ℕ∞) (⇑Ψ) Ψ.source)
    (hΨscd : ContDiffOn ℝ (k : ℕ∞) (⇑Ψ.symm) Ψ.target)
    (hflat : Ψ '' (U ∩ V) = {y | y ∈ Ψ.target ∧ 0 < y (lastCoord (n := n))})
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθcd : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc ⊤ k U u),
      ∃ (P : EuclideanSpace ℝ (Fin n) → ℝ) (hP : MemWkpOn ⊤ k Set.univ P),
        (∀ x ∈ U, P x = θ x * u x) ∧
        wkpENorm ⊤ k Set.univ P hP ≤ ENNReal.ofReal C * wkpENormLoc ⊤ k U u hu := by
  classical
  -- ── 第 1 步（`eq:ch05-统一-zeta`）：目标侧的截断 `χ`，`χ = 1` 于 `Ψ '' tsupport θ` 附近 ──
  have hSk : tsupport θ ⊆ Ψ.source := hθs.trans hVsub
  have hKc : IsCompact (Ψ '' tsupport θ) :=
    hθc.isCompact.image_of_continuousOn (hΨcd.continuousOn.mono hSk)
  have hKsub : Ψ '' tsupport θ ⊆ Ψ.target := by
    rintro y ⟨x, hx, rfl⟩
    exact Ψ.map_source (hSk hx)
  obtain ⟨Wχ, hWχo, hKWχ, -, χ, hχcd, hχc, hχs, hχ0, hχle, hχone⟩ :=
    exists_smoothPartitionOfUnity_compact Ψ.open_target hKc hKsub
  -- ── 第 2 步：加厚 `U₀`、半空间 `B` 与受限卡 `Θ = Ψ.symm|_B` ──
  obtain ⟨ε, hε0, hε⟩ := hχc.isCompact.exists_cthickening_subset_open Ψ.open_target hχs
  set H0 : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 < y (lastCoord (n := n))} with hH0def
  have hH0open : IsOpen H0 := isOpen_lt continuous_const (by fun_prop)
  set U0 : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening ε (tsupport χ) with hU0def
  set B : Set (EuclideanSpace ℝ (Fin n)) := U0 ∩ H0 with hBdef
  have hU0open : IsOpen U0 := Metric.isOpen_thickening
  have hBopen : IsOpen B := hU0open.inter hH0open
  have hBU0 : B ⊆ U0 := Set.inter_subset_left
  have hBH0 : B ⊆ H0 := Set.inter_subset_right
  have hχU0 : tsupport χ ⊆ U0 := Metric.self_subset_thickening hε0 _
  have hU0tgt : U0 ⊆ Ψ.target := (Metric.thickening_subset_cthickening ε _).trans hε
  have hBtgt : B ⊆ Ψ.target := hBU0.trans hU0tgt
  set Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    Ψ.symm.restrOpen B hBopen with hΘdef
  have hΘsrc : Θ.source = B := by
    rw [hΘdef, OpenPartialHomeomorph.restrOpen_source]
    exact Set.inter_eq_self_of_subset_right hBtgt
  have hΘtgt : Θ.target = Ψ.source ∩ Ψ ⁻¹' B := by
    rw [hΘdef, OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target]
    simp
  have hΘcoe : ⇑Θ = ⇑Ψ.symm := rfl
  have hΘcoes : ⇑Θ.symm = ⇑Ψ := rfl
  have hΩH : Θ.source ⊆ H0 := by
    rw [hΘsrc]
    exact hBH0
  have hΘcd : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source := by
    rw [hΘsrc, hΘcoe]
    exact hΨscd.mono (fun y hy => hU0tgt (hBU0 hy))
  have h1cd : ContDiffOn ℝ 1 (⇑Ψ) Ψ.source := hΨcd.of_le (by exact_mod_cast hk)
  have hΘsymmcd : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target := by
    rw [hΘcoes]
    exact h1cd.mono (fun y hy => hy.1)
  have hΘtgtU : Θ.target ⊆ U := by
    intro y hy
    rw [hΘtgt] at hy
    obtain ⟨hysrc, hyB⟩ := hy
    have hymem : Ψ y ∈ Ψ '' (U ∩ V) := by
      rw [hflat]
      exact ⟨hBtgt hyB, hBH0 hyB⟩
    obtain ⟨x, hxUV, hxy⟩ := hymem
    have h1 : Ψ.symm (Ψ y) = y := Ψ.left_inv hysrc
    have h2 : Ψ.symm (Ψ x) = x := Ψ.left_inv (hVsub hxUV.2)
    rw [← h1, ← hxy, h2]
    exact hxUV.1
  -- ── 第 3 步：行列式界与卡的 `k` 阶导数界（都在紧集上取） ──
  set Kc : Set (EuclideanSpace ℝ (Fin n)) := Ψ.symm '' Metric.cthickening ε (tsupport χ)
    with hKcdef
  have hKcpt : IsCompact Kc :=
    (hχc.isCompact.cthickening (r := ε)).image_of_continuousOn (hΨscd.continuousOn.mono hε)
  have hKsrc : Kc ⊆ Ψ.source := by
    rintro y ⟨z, hz, rfl⟩
    exact Ψ.map_target (hε hz)
  obtain ⟨Cdet, hCdet0, hCdet⟩ :=
    ext_exists_det_fderiv_bound (Ψ := ⇑Ψ) Ψ.open_source h1cd hKcpt hKsrc
  have hCbd : ∀ y ∈ Θ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Θ.symm) y).det|
      ≤ ENNReal.ofReal Cdet := by
    intro y hy
    have hy' : y ∈ Θ.target := by rwa [OpenPartialHomeomorph.symm_source] at hy
    rw [hΘtgt] at hy'
    obtain ⟨hysrc, hyB⟩ := hy'
    have hyK : y ∈ Kc := by
      refine ⟨Ψ y, ?_, ?_⟩
      · exact Metric.thickening_subset_cthickening ε _ (hBU0 hyB)
      · exact Ψ.left_inv hysrc
    rw [hΘcoes]
    exact ENNReal.ofReal_le_ofReal (hCdet y hyK)
  have hBtgt' : closure B ⊆ Ψ.target :=
    (closure_mono hBU0).trans ((Metric.closure_thickening_subset_cthickening ε _).trans hε)
  have hBcpt : IsCompact (closure B) :=
    (hχc.isCompact.cthickening (r := ε)).of_isClosed_subset isClosed_closure
      ((closure_mono hBU0).trans (Metric.closure_thickening_subset_cthickening ε _))
  have hex : ∀ (γ : MultiIndex n), γ.length ≤ k → ∀ l : Fin n, ∃ Mb : ℝ, 0 ≤ Mb ∧
      ∀ x ∈ closure B, |iterDeriv (fun y => (Ψ.symm : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)) y l) γ x| ≤ Mb := by
    intro γ hγ l
    have hcd : ContDiffOn ℝ (k : ℕ∞) (fun y => Ψ.symm y l) Ψ.target := by
      rw [ext_phi_component_eq l]
      exact (ContinuousLinearMap.contDiff _).comp_contDiffOn hΨscd
    have hcont : ContDiffOn ℝ ((0 : ℕ) : ℕ∞)
        (fun x => iterDeriv (fun y => Ψ.symm y l) γ x) Ψ.target :=
      ext_contDiffOn_iterDeriv_fin Ψ.open_target hcd γ 0 (by simpa using hγ)
    have hcont' : ContinuousOn (fun x => iterDeriv (fun y => Ψ.symm y l) γ x) Ψ.target := by
      simpa using hcont.continuousOn
    obtain ⟨Mb, hMb⟩ := hBcpt.exists_bound_of_continuousOn (hcont'.mono hBtgt')
    exact ⟨max Mb 0, le_max_right _ _, fun x hx => (hMb x hx).trans (le_max_left _ _)⟩
  set Mf : MultiIndex n → Fin n → ℝ := fun γ l =>
    if h : γ.length ≤ k then Classical.choose (hex γ h l) else 0 with hMfdef
  have hMfnonneg : ∀ (γ : MultiIndex n) (hγ : γ.length ≤ k) (l : Fin n), 0 ≤ Mf γ l := by
    intro γ hγ l
    simp only [hMfdef]
    rw [dite_eq_left hγ]
    exact (Classical.choose_spec (hex γ hγ l)).1
  set M : ℝ := ∑ γ ∈ listsUpTo (n := n) k, ∑ l : Fin n, Mf γ l with hMdef
  have hM0 : 0 ≤ M :=
    Finset.sum_nonneg (fun γ hγ =>
      Finset.sum_nonneg (fun l _ => hMfnonneg γ (mem_listsUpTo.mp hγ) l))
  have hMb : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => Θ y l) γ x| ≤ M := by
    intro γ _ hγk l x hx
    have hx' : x ∈ closure B := subset_closure (by rwa [hΘsrc] at hx)
    have hfun : (fun y => Θ y l) = (fun y => Ψ.symm y l) := by rw [hΘcoe]
    have h1 : |iterDeriv (fun y => Θ y l) γ x| ≤ Classical.choose (hex γ hγk l) := by
      rw [hfun]
      exact (Classical.choose_spec (hex γ hγk l)).2 x hx'
    have h2 : Classical.choose (hex γ hγk l) ≤ Mf γ l := by
      simp only [hMfdef]
      rw [dite_eq_left hγk]
    have h3 : Mf γ l ≤ ∑ l' : Fin n, Mf γ l' :=
      Finset.single_le_sum (f := fun l' : Fin n => Mf γ l')
        (fun l' _ => hMfnonneg γ hγk l') (Finset.mem_univ l)
    have h4 : (∑ l' : Fin n, Mf γ l') ≤ M :=
      Finset.single_le_sum (f := fun γ' : MultiIndex n => ∑ l' : Fin n, Mf γ' l')
        (fun γ' hmem => Finset.sum_nonneg (fun l' _ => hMfnonneg γ' (mem_listsUpTo.mp hmem) l'))
        (mem_listsUpTo.mpr hγk)
    exact h1.trans (h2.trans (h3.trans h4))
  -- ── 第 4 步：截断常数、固定反射系数、复合估计常数、推前常数 ──
  have hdχ : ∀ γ : MultiIndex n, ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv χ γ) :=
    fun γ => contDiff_iterDeriv hχcd γ
  have hdχc : ∀ γ : MultiIndex n, HasCompactSupport (iterDeriv χ γ) :=
    fun γ => hasCompactSupport_iterDeriv hχc γ
  choose Mder hMder0 hMder using fun γ : MultiIndex n =>
    ext_exists_abs_bound_of_continuous (hdχ γ).continuous (hdχc γ)
  set Ctr : ℝ := ∑ α ∈ listsUpTo (n := n) k, ∑ σ : Mask α, Mder (subIdx α σ) with hCtrdef
  have hCtr0 : 0 ≤ Ctr :=
    Finset.sum_nonneg (fun α _ => Finset.sum_nonneg (fun σ _ => hMder0 _))
  obtain ⟨c, Cf, hCf0, hRpiece⟩ :=
    ext_exists_reflCoeff_local_piece_k_touch (n := n) (p := ⊤) le_top hk
  obtain ⟨Cc, hCc0, hcomp_loc⟩ :=
    s06h_comp_loc_top (n := n) (k := k) (Θ := Θ) hΘcd hΘsymmcd hCdet0 hCbd hUo hUb hC1
      (M := M) hM0 hMb
  obtain ⟨Cpf, hCpf0, hCpf⟩ :=
    s06f_comp_truncation_top (n := n) (k := k) hk Ψ hVo hVsub hΨcd hΨscd hθcd hθc hθs
  -- ── 第 5 步：逐 `u` 的估计 ──
  refine ⟨Cpf * (Cf * (Ctr * Cc)), ?_, fun u hu => ?_⟩
  · exact mul_nonneg hCpf0 (mul_nonneg hCf0 (mul_nonneg hCtr0 hCc0))
  · -- 复合估计（拉回，§4）
    obtain ⟨hcomp, hcomple⟩ := hcomp_loc u hu hΘtgtU
    -- 截断（显式常数 `Ctr`）
    let Jt : ExtWkpJet ⊤ k Θ.source (fun x => χ x * u (Θ x)) :=
      extTruncJetKcf le_top (extWkpJetOf hcomp) hχcd hχc
    have htrunc : extMemWkpOnLoc ⊤ k Θ.source (fun x => χ x * u (Θ x)) := Jt.extMemWkpOnLoc
    have htrle : wkpENormLoc ⊤ k Θ.source (fun x => χ x * u (Θ x)) htrunc
        ≤ ENNReal.ofReal Ctr * wkpENormLoc ⊤ k Θ.source (fun x => u (Θ x)) hcomp := by
      have h1 : wkpENormLoc ⊤ k Θ.source (fun x => χ x * u (Θ x)) htrunc
          = wkpENormLocJet ⊤ k Θ.source Jt := wkpENormLoc_eq_jet Θ.open_source le_top htrunc Jt
      have h2 : wkpENormLoc ⊤ k Θ.source (fun x => u (Θ x)) hcomp
          = wkpENormLocJet ⊤ k Θ.source (extWkpJetOf hcomp) :=
        wkpENormLoc_eq_jet Θ.open_source le_top hcomp (extWkpJetOf hcomp)
      obtain ⟨-, -, hle⟩ :=
        ext_exists_truncation_jet_le_kcf le_top Θ.open_source (extWkpJetOf hcomp) hχcd hχc
          hMder0 hMder
      rw [h1, h2]
      exact hle
    -- 界面另一侧取零，并过载体提升
    set w : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y => if y ∈ H0 then χ y * u (Θ y) else 0 with hwdef
    have hae : (fun x => χ x * u (Θ x)) =ᵐ[volume.restrict Θ.source] w := by
      filter_upwards [ae_restrict_mem Θ.open_source.measurableSet] with y hy
      rw [hwdef]
      simp only [if_pos (hΩH hy)]
    have hwB : extMemWkpOnLoc ⊤ k Θ.source w :=
      extMemWkpOnLoc_congr Θ.open_source le_top hae htrunc
    have hwsupH : Function.support w ⊆ H0 := by
      intro y hy
      simp only [hwdef, Function.mem_support] at hy
      by_contra hyH
      rw [if_neg hyH] at hy
      exact hy rfl
    have hwsupχ : Function.support w ⊆ Function.support χ := by
      intro y hy
      simp only [hwdef, Function.mem_support] at hy
      by_cases hyH : y ∈ H0
      · rw [if_pos hyH] at hy
        simp only [Function.mem_support] at hy ⊢
        exact fun hχ => hy (by rw [hχ, zero_mul])
      · rw [if_neg hyH] at hy
        exact absurd rfl hy
    have hwtsup : tsupport w ⊆ tsupport χ := closure_mono hwsupχ
    have hwc : HasCompactSupport w :=
      hχc.isCompact.of_isClosed_subset (isClosed_tsupport w) hwtsup
    have hwsub : tsupport w ∩ H0 ⊆ Θ.source := by
      intro y hy
      rw [hΘsrc]
      exact ⟨hχU0 (hwtsup hy.1), hy.2⟩
    obtain ⟨G, -, hGle⟩ :=
      extMemWkpOnLoc.exists_halfSpace_jet (H := H0) (Ω := Θ.source) le_top hH0open
        Θ.open_source hΩH hwB hwc hwsupH hwsub
    -- 反射（§2）
    obtain ⟨R, hR, hReq, hRle⟩ := hRpiece Θ.open_source hΩH hwB hwc hwsupH hwsub
    -- 推回
    obtain ⟨hP, hPle⟩ := hCpf R hR
    refine ⟨fun x => θ x * R (Ψ x), hP, ?_, ?_⟩
    · -- `P = θ·u` 于 `U`（逐点）
      intro x hxU
      by_cases hxθ : x ∈ tsupport θ
      · have hxsrc : x ∈ Ψ.source := hSk hxθ
        have hxV : x ∈ V := hθs hxθ
        have hxflat : Ψ x ∈ Ψ '' (U ∩ V) := ⟨x, ⟨hxU, hxV⟩, rfl⟩
        rw [hflat] at hxflat
        obtain ⟨-, hxH⟩ := hxflat
        have hxH0 : Ψ x ∈ H0 := by
          rw [hH0def]
          exact hxH
        have hxW : Ψ x ∈ Wχ := hKWχ ⟨x, hxθ, rfl⟩
        have hχ1 : χ (Ψ x) = 1 := hχone (Ψ x) hxW
        have hxB : Ψ x ∈ Θ.source := by
          rw [hΘsrc]
          exact ⟨hχU0 (subset_tsupport χ (by rw [Function.mem_support, hχ1]; norm_num)), hxH⟩
        have hΘx : Θ (Ψ x) = x := by
          rw [hΘcoe]
          exact Ψ.left_inv hxsrc
        have hRval : R (Ψ x) = u x := by
          rw [hReq hxH0]
          simp only [hwdef, if_pos hxH0, hχ1, one_mul, hΘx]
        show θ x * R (Ψ x) = θ x * u x
        rw [hRval]
      · have hθ0 : θ x = 0 := image_eq_zero_of_notMem_tsupport hxθ
        show θ x * R (Ψ x) = θ x * u x
        rw [hθ0, zero_mul, zero_mul]
    · -- 范数链条
      have hweq : wkpENormLoc ⊤ k Θ.source w hwB
          = wkpENormLoc ⊤ k Θ.source (fun x => χ x * u (Θ x)) htrunc :=
        ext_wkpENormLoc_congr_ae (Ω := Θ.source)
          (u := fun x => χ x * u (Θ x)) (v := w) Θ.open_source le_top hae htrunc hwB
      calc wkpENorm ⊤ k Set.univ (fun x => θ x * R (Ψ x)) hP
          ≤ ENNReal.ofReal Cpf * wkpENorm ⊤ k Set.univ R hR := hPle
        _ ≤ ENNReal.ofReal Cpf * (ENNReal.ofReal Cf * wkpENormLoc ⊤ k Θ.source w hwB) :=
            mul_le_mul' le_rfl hRle
        _ ≤ ENNReal.ofReal Cpf * (ENNReal.ofReal Cf *
              (ENNReal.ofReal Ctr * wkpENormLoc ⊤ k Θ.source (fun x => u (Θ x)) hcomp)) := by
            rw [hweq]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl htrle)
        _ ≤ ENNReal.ofReal Cpf * (ENNReal.ofReal Cf *
              (ENNReal.ofReal Ctr * (ENNReal.ofReal Cc * wkpENormLoc ⊤ k U u hu))) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hcomple))
        _ = ENNReal.ofReal (Cpf * (Cf * (Ctr * Cc))) * wkpENormLoc ⊤ k U u hu :=
            ext_ofReal_mul_four hCpf0 hCf0 hCtr0 hCc0 _


/-! ## 6. 主定理：`theorem:ch05-扩张定理` 的 `p = ∞` 定量形式

与 `S04v` 的 `extension_exists_norm_gen` 逐行相同：内部片用 `ext_exists_interior_piece_k`
（`p` 统一），边界片用 §5 的 `s06h_boundary_piece_k_touch_top`，最后用
`ext_assembly_from_pieces` 求和。 -/

set_option maxHeartbeats 4000000 in
/-- **扩张定理（`p = ∞`，定量形式）** —— `theorem:ch05-扩张定理`（L2508–2918）的
`p = ∞` 情形（L2788–2916）。

`U` 有界开、`∂U` 为 `C^k`、`1 ≤ k` 时，存在常数 `C > 0`，使每个
`u ∈ W^{k,∞}(U)`（笔记载体）都有 `ũ ∈ W^{k,∞}(ℝⁿ)` 满足

* `ũ = u` 于 `U`（逐点）；
* `‖ũ‖_{W^{k,∞}(ℝⁿ)} ≤ C‖u‖_{W^{k,∞}(U)}`。 -/
theorem s06h_extension_exists_norm_infty [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {k : ℕ} (hk : 1 ≤ k) (hCk : IsCkBoundary U k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc ⊤ k U u),
      ∃ (ũ : EuclideanSpace ℝ (Fin n) → ℝ) (hũ : extMemWkpOnLoc ⊤ k Set.univ ũ),
        Set.EqOn ũ u U ∧
        wkpENormLoc ⊤ k Set.univ ũ hũ ≤ ENNReal.ofReal C * wkpENormLoc ⊤ k U u hu := by
  classical
  -- ═══ Step 1（L2525–2550）：边界拉直覆盖 ═══
  obtain ⟨L, Ψ, V, hVo, hcov, hVsub, hΨcd, hΨscd, hflat⟩ :=
    ext_exists_boundaryFlatteningCover_data_k (n := n) hUo hUb hCk
  -- `C¹` 边界的图形编码（复合估计的输入）
  have hC1 : traceIsC1Boundary U :=
    isC1Boundary_to_traceIsC1Boundary hUo (hCk.mono hk)
  -- ═══ Step 3 前置（L2627–2633）：`closure U` 的有限光滑单位分解 ═══
  have hKcpt : IsCompact (closure U) := hUb.isCompact_closure
  have hcov' : closure U ⊆ ⋃ o : Option (Fin L),
      (match o with | none => U | some i => V i) := by
    intro x hx
    have hx' : x ∈ U ∪ frontier U := by
      have h1 : x ∈ interior U ∪ frontier U := by
        rw [← closure_eq_interior_union_frontier]
        exact hx
      rwa [hUo.interior_eq] at h1
    rcases hx' with hxU | hxF
    · exact Set.mem_iUnion.2 ⟨none, hxU⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hxF)
      exact Set.mem_iUnion.2 ⟨some i, hi⟩
  have hWopen : ∀ o : Option (Fin L), IsOpen (match o with | none => U | some i => V i) := by
    intro o
    cases o with
    | none => simpa using hUo
    | some i => simpa using hVo i
  obtain ⟨N, j, θ, hθcd, hθc, hθs, hθsum⟩ :=
    ext_exists_partitionOfUnity_compact (W := fun o : Option (Fin L) =>
      match o with | none => U | some i => V i) hWopen hKcpt hcov'
  -- ═══ Step 3：逐片估计（内部片 / 边界片） ═══
  have hpiece : ∀ i : Fin N, ∃ Ck : ℝ, 0 ≤ Ck ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc ⊤ k U u),
        ∃ (P : EuclideanSpace ℝ (Fin n) → ℝ) (hP : MemWkpOn ⊤ k Set.univ P),
          (∀ x ∈ U, P x = θ i x * u x) ∧
          wkpENorm ⊤ k Set.univ P hP ≤ ENNReal.ofReal Ck * wkpENormLoc ⊤ k U u hu := by
    intro i
    cases hji : j i with
    | none =>
        have hθU : tsupport (θ i) ⊆ U := by
          have h := hθs i
          rw [hji] at h
          simpa using h
        obtain ⟨C, hC0, hC⟩ :=
          ext_exists_interior_piece_k (n := n) (p := ⊤) le_top hUo (hθcd i) (hθc i) hθU
        refine ⟨C, hC0, fun u hu => ?_⟩
        obtain ⟨h, hle⟩ := hC u hu
        exact ⟨fun x => θ i x * u x, h, fun x _ => rfl, hle⟩
    | some l =>
        have hθV : tsupport (θ i) ⊆ V l := by
          have h := hθs i
          rw [hji] at h
          simpa using h
        obtain ⟨C, hC0, hC⟩ :=
          s06h_boundary_piece_k_touch_top (n := n) hk hUo hUb hC1
            (Ψ l) (hVo l) (hVsub l) (hΨcd l) (hΨscd l) (hflat l) (hθcd i) (hθc i) hθV
        exact ⟨C, hC0, hC⟩
  choose Ck hCk0 hCkpiece using hpiece
  -- ═══ Step 3 结尾：求和与常数打包 ═══
  obtain ⟨C, hC0, hC⟩ :=
    ext_assembly_from_pieces (n := n) (p := ⊤) le_top (U := U) (θ := θ) hθsum
      Ck hCk0 hCkpiece
  refine ⟨C, hC0, fun u hu => ?_⟩
  obtain ⟨ũ, hũ, heq, hle⟩ := hC u hu
  have hũloc : extMemWkpOnLoc ⊤ k Set.univ ũ := extMemWkpOnLoc.of_memWkpOn hũ
  refine ⟨ũ, hũloc, heq, ?_⟩
  rw [ext_wkpENormLoc_eq_wkpENorm le_top isOpen_univ hũloc hũ]
  exact hle


/-! ## 7. `theorem:ch05-W1p有界估计` 的 `p = ∞` 分支

笔记 L646–680：扩张定理（`p = ∞`）→ `W^{1,∞}` 的 Lipschitz 代表元 → 限制回 `U`。
其中第二步在笔记里写作「由 Morrey 不等式（`p = ∞` 情形）」，但 `theorem:Morrey不等式`
只对 `C¹` 函数陈述（笔记 L430），不能直接作用于 `ū ∈ W^{1,∞}(ℝⁿ)`；改用
`S08k` 的 `s08k_w1infty_global_lipschitz`（沿坐标线的绝对连续性 + 弱导数的 `L^∞` 界）。 -/

set_option maxHeartbeats 2000000 in
/-- **`W^{1,p}` 的估计，`p = ∞`**（`theorem:ch05-W1p有界估计`，`section-06.tex` 第 673–679 行（陈述）、第 722–797 行（`p = ∞` 证明））。

设 `U ⊆ ℝⁿ` 有界开、`∂U` 为 `C¹`，`u ∈ W^{1,∞}(U)`。则 `u` 有等价形
`u* ∈ C^{0,1}(\overline U)`，且
`‖u*‖_{C^{0,1}(U)} ≤ C‖u‖_{W^{1,∞}(U)}`（一致范数与 Lipschitz 半范数分别被控制），
`C` 只依赖 `n` 与 `U`（`γ = 1 - n/∞ = 1`）。 -/
theorem s06h_w1p_bounded_estimate_infty [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : IsCkBoundary U 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc ⊤ 1 U u),
      ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
        u' =ᵐ[volume.restrict U] u ∧
        HolderOn U 1 u' ∧
        supNormOn U u' ≤ ENNReal.ofReal C * wkpENormLoc ⊤ 1 U u hu ∧
        holderSeminorm U 1 u' ≤ ENNReal.ofReal C * wkpENormLoc ⊤ 1 U u hu := by
  classical
  -- ── Step 1（笔记 610–620 行）：扩张定理，`p = ∞` 情形
  obtain ⟨Cext, hCext, hext⟩ := s06h_extension_exists_norm_infty (n := n) hUo hUb le_rfl hC1
  have hCn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hCpos : (0 : ℝ) ≤ ((n : ℝ) + 1) * Cext := by
    have : (0 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    exact mul_nonneg this hCext.le
  refine ⟨((n : ℝ) + 1) * Cext, hCpos, ?_⟩
  intro u hu
  obtain ⟨ū, hū, heq, hnorm⟩ := hext u hu
  -- ── Step 2（笔记 646–650 行，修正后）：`W^{1,∞}(ℝⁿ)` 的整体 Lipschitz 代表元
  obtain ⟨g, v, hvae, hw, hmem, hLip⟩ := s08k_w1infty_global_lipschitz (n := n) hū
  -- ── 记号 ──
  set X : ℝ≥0∞ := wkpENormLoc ⊤ 1 U u hu with hXdef
  set J : ExtWkpJet ⊤ 1 Set.univ ū := extWkpJetOf hū with hJdef
  set W : ℝ≥0∞ := wkpENormLoc ⊤ 1 Set.univ ū hū with hWdef
  have hWtop : W ≠ ⊤ := (wkpENormLocJet_lt_top J).ne
  have hWle : W ≤ ENNReal.ofReal Cext * X := hnorm
  have hWsum : W = ∑ is ∈ listsUpTo (n := n) 1, eLpNorm (J.jet is) ⊤ volume := by
    rw [hWdef, wkpENormLoc_eq_jet isOpen_univ le_top hū J, wkpENormLocJet,
      Measure.restrict_univ]
  -- ── Step 3：一致范数界 `‖ū‖_{L^∞} ≤ W`，以及 `v` 的逐点界
  have hnil : J.jet [] = ū := J.nil
  have hmemū : MemLp ū ⊤ volume := by
    have h := J.memLp ([] : MultiIndex n) (by simp)
    rw [J.nil, Measure.restrict_univ] at h
    exact h
  have hM0W : eLpNorm ū ⊤ volume ≤ W := by
    have h1 : eLpNorm (J.jet ([] : MultiIndex n)) ⊤ volume ≤ W := by
      rw [hWsum]
      exact Finset.single_le_sum (f := fun is => eLpNorm (J.jet is) ⊤ volume)
        (fun i _ => bot_le) (mem_listsUpTo.mpr (by simp))
    rwa [J.nil] at h1
  have hae_ū : ∀ᵐ x ∂volume, |ū x| ≤ (eLpNorm ū ⊤ volume).toReal := by
    have h := s06f_ae_abs_le_eLpNorm_toReal (Ω := Set.univ) (g := ū) (by
      rw [Measure.restrict_univ]; exact hmemū)
    rwa [Measure.restrict_univ] at h
  have hae_v : ∀ᵐ x ∂volume, |v x| ≤ (eLpNorm ū ⊤ volume).toReal := by
    filter_upwards [hvae, hae_ū] with x hx hx2
    rw [hx]
    exact hx2
  have hvbound : ∀ x : EuclideanSpace ℝ (Fin n), |v x| ≤ W.toReal := by
    have hcont : Continuous v := hLip.continuous
    have hM0le : (eLpNorm ū ⊤ volume).toReal ≤ W.toReal :=
      ENNReal.toReal_mono hWtop hM0W
    have hOopen : IsOpen {x : EuclideanSpace ℝ (Fin n)
        | (eLpNorm ū ⊤ volume).toReal < |v x|} :=
      isOpen_lt continuous_const hcont.abs
    have hOzero : volume {x : EuclideanSpace ℝ (Fin n)
        | (eLpNorm ū ⊤ volume).toReal < |v x|} = 0 := by
      have h := MeasureTheory.ae_iff.mp hae_v
      simpa [not_le] using h
    intro x
    refine (le_of_not_gt (fun hx => ?_)).trans hM0le
    have hx' : x ∈ {y : EuclideanSpace ℝ (Fin n)
        | (eLpNorm ū ⊤ volume).toReal < |v y|} := hx
    have hpos : 0 < volume {y : EuclideanSpace ℝ (Fin n)
        | (eLpNorm ū ⊤ volume).toReal < |v y|} :=
      hOopen.measure_pos volume ⟨x, hx'⟩
    rw [hOzero] at hpos
    exact lt_irrefl _ hpos
  -- ── Step 4：Hölder（Lipschitz）半范数与一致范数
  have hsup : supNormOn U v ≤ W := by
    rw [supNormOn]
    refine iSup_le (fun x => ?_)
    rw [← ENNReal.ofReal_toReal hWtop]
    exact ENNReal.ofReal_le_ofReal (hvbound x.1)
  have hLipC : ∀ x ∈ U, ∀ y ∈ U, |v x - v y|
      ≤ ((∑ i : Fin n, ⟨(eLpNorm (g i) ⊤ volume).toReal, ENNReal.toReal_nonneg⟩ : ℝ≥0) : ℝ)
        * ‖x - y‖ ^ (1 : ℝ) := by
    intro x _ y _
    have h := hLip.dist_le_mul x y
    have h1 : dist (v x) (v y) = |v x - v y| := Real.dist_eq _ _
    have h2 : dist x y = ‖x - y‖ := dist_eq_norm x y
    rw [h1, h2] at h
    rwa [Real.rpow_one]
  have hsem : holderSeminorm U 1 v ≤ ENNReal.ofReal
      ((∑ i : Fin n, ⟨(eLpNorm (g i) ⊤ volume).toReal, ENNReal.toReal_nonneg⟩ : ℝ≥0) : ℝ) := by
    rw [holderSeminorm]
    refine sSup_le (fun a ha => ?_)
    obtain ⟨r, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩ := ha
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) 1)]
    exact hLipC x hx y hy
  -- ── Step 5：常数链
  have hKcoe : ((∑ i : Fin n, ⟨(eLpNorm (g i) ⊤ volume).toReal,
      ENNReal.toReal_nonneg⟩ : ℝ≥0) : ℝ) = ∑ i : Fin n, (eLpNorm (g i) ⊤ volume).toReal :=
    NNReal.coe_sum _ _
  have hgieq : ∀ i : Fin n, eLpNorm (g i) ⊤ volume = eLpNorm (J.jet [i]) ⊤ volume := by
    intro i
    have hjet : extHasWeakDerivOn ū (J.jet [i]) Set.univ i := by
      have h := J.step ([] : MultiIndex n) i (by simp)
      rwa [J.nil] at h
    have h1 : LocallyIntegrableOn (g i) Set.univ :=
      locallyIntegrableOn_univ.mpr ((hmem i).locallyIntegrable le_top)
    have h2 : LocallyIntegrableOn (J.jet [i]) Set.univ :=
      locallyIntegrableOn_univ.mpr (by
        simpa only [Measure.restrict_univ] using
          (J.memLp [i] (by simp)).locallyIntegrable le_top)
    have h := extHasWeakDerivOn.ae_eq_restrict (Ω := Set.univ) isOpen_univ (hw i) hjet h1 h2
    rw [Measure.restrict_univ] at h
    exact eLpNorm_congr_ae h
  have hKle : ENNReal.ofReal ((∑ i : Fin n, ⟨(eLpNorm (g i) ⊤ volume).toReal,
      ENNReal.toReal_nonneg⟩ : ℝ≥0) : ℝ) ≤ ENNReal.ofReal (n : ℝ) * W := by
    rw [hKcoe, ENNReal.ofReal_sum_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
    calc ∑ i : Fin n, ENNReal.ofReal (eLpNorm (g i) ⊤ volume).toReal
        = ∑ i : Fin n, eLpNorm (g i) ⊤ volume :=
          Finset.sum_congr rfl (fun i _ =>
            ENNReal.ofReal_toReal (hmem i).eLpNorm_lt_top.ne)
      _ = ∑ i : Fin n, eLpNorm (J.jet [i]) ⊤ volume :=
          Finset.sum_congr rfl (fun i _ => hgieq i)
      _ ≤ ∑ i : Fin n, W := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [hWsum]
          exact Finset.single_le_sum (f := fun is => eLpNorm (J.jet is) ⊤ volume)
            (fun i _ => bot_le) (mem_listsUpTo.mpr (by simp))
      _ = ENNReal.ofReal (n : ℝ) * W := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_natCast]
  -- ── Step 6：打包
  refine ⟨v, ?_, ⟨_, by positivity, hLipC⟩, ?_, ?_⟩
  · -- `v = u` a.e. 于 `U`
    have h1 : v =ᵐ[volume.restrict U] ū := ae_mono Measure.restrict_le_self hvae
    have h2 : ū =ᵐ[volume.restrict U] u := by
      filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
      exact heq hx
    exact h1.trans h2
  · -- 一致范数
    refine hsup.trans ?_
    refine hWle.trans ?_
    refine mul_le_mul' ?_ le_rfl
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (0 : ℝ) ≤ Cext := hCext.le
    nlinarith
  · -- Hölder 半范数
    refine hsem.trans ?_
    refine hKle.trans ?_
    calc ENNReal.ofReal (n : ℝ) * W
        ≤ ENNReal.ofReal (n : ℝ) * (ENNReal.ofReal Cext * X) :=
          mul_le_mul' le_rfl hWle
      _ = ENNReal.ofReal ((n : ℝ) * Cext) * X := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCn0]
      _ ≤ ENNReal.ofReal (((n : ℝ) + 1) * Cext) * X := by
          refine mul_le_mul' ?_ le_rfl
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith

end LeanProject.PDE
