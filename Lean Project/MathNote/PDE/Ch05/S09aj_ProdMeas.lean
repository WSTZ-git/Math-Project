import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# §5.9 定理 4 缺口：Bochner 乘积可测桥（可测性方向）

本文件不含 `sorry`/`admit`/自定义公理。
-/

open MeasureTheory Filter ENNReal Function
open scoped ENNReal Topology

set_option maxHeartbeats 1000000

namespace LeanProject.PDE

namespace ProdMeas

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β}

/-! ## 1. 基本恒等式 `∫⁻ ‖f‖² = (eLpNorm f 2 μ)²` -/

/-- 对取值于 `ENorm` 类型的函数，`∫⁻ ‖f x‖ₑ ^ 2 = (eLpNorm f 2 μ) ^ 2`。 -/
lemma lintegral_enorm_sq_eq_eLpNorm_sq {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    {E : Type*} [ENorm E] [TopologicalSpace E] {f : γ → E} (hf : AEStronglyMeasurable f ρ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ρ = eLpNorm f 2 ρ ^ 2 := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2' : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hA : ∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) ∂ρ = eLpNorm f 2 ρ ^ (2:ℝ) := by
    rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' (f := f) (μ := ρ) (by norm_num : (0:ℝ) < 2)]
    congr 1
    rw [eLpNorm_eq_eLpNorm' h2 h2' hf, h2r]
  have e1 : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ρ = ∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) ∂ρ := by
    apply lintegral_congr; intro x
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast]
  have e2 : eLpNorm f 2 ρ ^ (2:ℝ) = eLpNorm f 2 ρ ^ 2 := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast]
  rw [e1, hA, e2]

/-! ## 2. 简单函数的 `uncurry` 联合可测 -/

/-- 简单函数 `s : α →ₛ L²(ν)` 的 `uncurry` 在乘积测度下 a.e. 强可测。 -/
theorem aestronglyMeasurable_uncurry_simpleFunc [IsFiniteMeasure μ] [SFinite ν]
    (s : SimpleFunc α (Lp ℝ 2 ν)) :
    AEStronglyMeasurable (fun p : α × β => (s p.1 : β → ℝ) p.2) (μ.prod ν) := by
  classical
  have hpt : ∀ p : α × β, (s p.1 : β → ℝ) p.2
      = ∑ c ∈ s.range,
        Set.indicator {q : α × β | s q.1 = c} (fun q => (c : β → ℝ) q.2) p := by
    intro p
    rw [Finset.sum_eq_single (s p.1)]
    · rw [Set.indicator_of_mem (by rfl : p ∈ {q : α × β | s q.1 = s p.1})]
    · intro c _ hc
      rw [Set.indicator_of_notMem]
      exact fun h => hc h.symm
    · intro h
      exact absurd (SimpleFunc.mem_range_self s p.1) h
  have hsum : AEMeasurable
      (fun p : α × β => ∑ c ∈ s.range,
        Set.indicator {q : α × β | s q.1 = c} (fun q => (c : β → ℝ) q.2) p)
      (μ.prod ν) := by
    have hfun_eq : (fun p : α × β => ∑ c ∈ s.range,
        Set.indicator {q : α × β | s q.1 = c} (fun q => (c : β → ℝ) q.2) p)
        = (∑ c ∈ s.range, fun p : α × β =>
            Set.indicator {q : α × β | s q.1 = c} (fun q => (c : β → ℝ) q.2) p) := by
      funext p
      rw [Finset.sum_apply]
    rw [hfun_eq]
    refine Finset.aemeasurable_sum _ ?_
    intro c _
    have hfun : AEStronglyMeasurable (fun p : α × β => (c : β → ℝ) p.2) (μ.prod ν) :=
      (MemLp.comp_snd (Lp.memLp c) μ).aestronglyMeasurable
    have hset : MeasurableSet {p : α × β | s p.1 = c} :=
      (SimpleFunc.measurableSet_preimage s {c}).preimage measurable_fst
    exact (hfun.indicator hset).aemeasurable
  rw [funext hpt]
  exact hsum.aestronglyMeasurable

/-! ## 3. 乘积测度上的 Tonelli 恒等式 -/

/-- **Tonelli**：对可测的 `Φ : α × β → ℝ`，
`∫⁻ ‖Φ‖² ∂(μ⊗ν) = ∫⁻_a (eLpNorm (Φ (a, ·)) 2 ν)² ∂μ`。 -/
theorem lintegral_prod_enorm_sq [SFinite ν] {Φ : α × β → ℝ} (hΦ : Measurable Φ) :
    ∫⁻ p, ‖Φ p‖ₑ ^ 2 ∂(μ.prod ν)
      = ∫⁻ a, (eLpNorm (fun b => Φ (a, b)) 2 ν) ^ 2 ∂μ := by
  have hsec : Measurable fun p : α × β => ‖Φ p‖ₑ ^ 2 := hΦ.eNorm.pow_const 2
  rw [lintegral_prod (fun z : α × β => ‖Φ z‖ₑ ^ 2) hsec.aemeasurable]
  apply lintegral_congr
  intro a
  exact (lintegral_enorm_sq_eq_eLpNorm_sq (ρ := ν) (f := fun b => Φ (a, b))
    ((hΦ.comp (measurable_prodMk_left (x := a))).aestronglyMeasurable))

/-- **Tonelli（a.e. 可测版本）**。 -/
theorem lintegral_prod_enorm_sq_ae [SFinite ν] {Φ : α × β → ℝ}
    (hΦ : AEMeasurable Φ (μ.prod ν)) :
    ∫⁻ p, ‖Φ p‖ₑ ^ 2 ∂(μ.prod ν)
      = ∫⁻ a, (eLpNorm (fun b => Φ (a, b)) 2 ν) ^ 2 ∂μ := by
  obtain ⟨Ψ, hΨm, hΨae⟩ := hΦ
  have h1 : ∫⁻ p, ‖Φ p‖ₑ ^ 2 ∂(μ.prod ν) = ∫⁻ p, ‖Ψ p‖ₑ ^ 2 ∂(μ.prod ν) := by
    apply lintegral_congr_ae
    filter_upwards [hΨae] with p hp
    rw [hp]
  rw [h1, lintegral_prod_enorm_sq hΨm]
  apply lintegral_congr_ae
  have h2 : ∀ᵐ a ∂μ, (fun b => Φ (a, b)) =ᵐ[ν] (fun b => Ψ (a, b)) :=
    Measure.ae_ae_eq_of_ae_eq_uncurry hΨae
  filter_upwards [h2] with a ha
  rw [eLpNorm_congr_ae ha]

/-! ## 4. 由可和性得 a.e. 收敛于零 -/

/-- 若 `∑' n, ∫⁻ x, g n x ∂ρ ≠ ∞`，则对 ρ-a.e. `x`，`g n x → 0`。 -/
lemma ae_tendsto_zero_of_tsum_lintegral_ne_top {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    {g : ℕ → γ → ℝ≥0∞} (hg : ∀ n, AEMeasurable (g n) ρ)
    (h : ∑' n, ∫⁻ x, g n x ∂ρ ≠ ∞) :
    ∀ᵐ x ∂ρ, Tendsto (fun n => g n x) atTop (𝓝 0) := by
  have hsum : ∫⁻ x, ∑' n, g n x ∂ρ = ∑' n, ∫⁻ x, g n x ∂ρ := lintegral_tsum hg
  have hlt : ∀ᵐ x ∂ρ, ∑' n, g n x < ∞ :=
    ae_lt_top' (AEMeasurable.tsum hg) (by rw [hsum]; exact h)
  exact hlt.mono fun x hx => tendsto_atTop_zero_of_tsum_ne_top hx.ne

/-! ## 5. 乘积截面在 a.e. `a` 上 a.e. 强可测 -/

/-- 联合 a.e. 强可测函数的截面在 a.e. `a` 上 a.e. 强可测。 -/
lemma ae_aestronglyMeasurable_section [SFinite ν] {Φ : α × β → ℝ}
    (hΦ : AEStronglyMeasurable Φ (μ.prod ν)) :
    ∀ᵐ a ∂μ, AEStronglyMeasurable (fun b => Φ (a, b)) ν := by
  obtain ⟨Ψ, hΨm, hΨae⟩ := hΦ
  have h2 : ∀ᵐ a ∂μ, (fun b => Φ (a, b)) =ᵐ[ν] (fun b => Ψ (a, b)) :=
    Measure.ae_ae_eq_of_ae_eq_uncurry hΨae
  refine h2.mono fun a ha => ?_
  have hmeas : Measurable fun b => Ψ (a, b) :=
    (StronglyMeasurable.measurable hΨm).comp (measurable_prodMk_left (x := a))
  exact hmeas.aestronglyMeasurable.congr ha.symm

/-- ‖f‖ₑ ^ 2 的 AEMeasurable。 -/
lemma aemeasurable_enorm_sq_of_aestronglyMeasurable {γ : Type*} [MeasurableSpace γ]
    {ρ : Measure γ} {E : Type*} [TopologicalSpace E] [ContinuousENorm E] {f : γ → E}
    (hf : AEStronglyMeasurable f ρ) :
    AEMeasurable (fun x => ‖f x‖ₑ ^ 2) ρ := by
  have h2 : AEMeasurable (fun x => ‖f x‖ₑ) ρ := AEStronglyMeasurable.eNorm hf
  exact AEMeasurable.pow_const h2 2

/-! ## 6. 主定理 -/

/-- **主定理（存在性方向）**：`L²(μ;L²(ν))` 的元素有联合可测代表。

LaTeX: `lemma:ch05-Bochner乘积可测`（`section-09.tex` 第 393 行起，位于
`theorem:ch05-更好空间映射` 之前）

笔记原文（陈述）：设 `(Ω,𝓐,μ)` 为有限测度空间，`(X,𝓑,ν)` 为 σ-有限测度空间，
`L²(ν) := L²(X,ν;ℝ)`。设 `F : Ω → L²(ν)` 满足 `∫ ‖F(ω)‖²_{L²(ν)} dμ(ω) < ∞`。则存在
`g : Ω × X → ℝ`，使 (i) `g` 关于乘积测度 `μ⊗ν` 几乎处处强可测；(ii) 对 μ-几乎处处的 `ω`，
`g(ω,·) = F(ω)` 于 ν-几乎处处。

假设对应：
  - 笔记「μ 有限」 ↔ `[IsFiniteMeasure μ]`
  - 笔记「ν σ-有限」 ↔ `[SFinite ν]`
  - 笔记「F : Ω → L²(ν)，∫‖F‖²dμ < ∞」 ↔ `hF : MemLp F 2 μ`
    （`MemLp` = `AEStronglyMeasurable` ∧ `eLpNorm F 2 μ < ∞`，即 `F ∈ L²(μ;L²(ν))`）
结论对应：
  - 笔记 (i)「`g` 联合几乎处处强可测」 ↔ `AEStronglyMeasurable (uncurry g) (μ.prod ν)`
  - 笔记 (ii)「`g(ω,·) = F(ω)` 于 ν-a.e.，对 μ-a.e. `ω`」 ↔
    `∀ᵐ a ∂μ, (fun b => g a b) =ᵐ[ν] (F a)`
量词顺序：笔记的 `∀F ∃g` ↔ Lean 的 `∀ F, MemLp F 2 μ → ∃ g`（未交换）
常数：无（纯存在性陈述，无数值常数）

注：本文件只证「强可测 ⟹ 存在联合可测代表」（笔记 (iii) 所用的方向）；
反方向「给定联合可测代表 ⟹ 类映射强可测」未在本文件给出。
-/
theorem exists_jointlyMeasurable_rep [IsFiniteMeasure μ] [SFinite ν]
    {F : α → Lp ℝ 2 ν} (hF : MemLp F 2 μ) :
    ∃ g : α → β → ℝ, AEStronglyMeasurable (uncurry g) (μ.prod ν) ∧
      ∀ᵐ a ∂μ, (fun b => g a b) =ᵐ[ν] (F a) := by
  classical
  -- ═══ Step 1：简单函数逼近 ═══
  choose s hs hsmem using fun n : ℕ =>
    MemLp.exists_simpleFunc_eLpNorm_sub_lt (p := 2) hF (by norm_num : (2:ℝ≥0∞) ≠ ∞)
      (ε := (2:ℝ≥0∞)⁻¹ ^ n) (by simp)
  have hs' : ∀ n, eLpNorm (fun a => s n a - F a) 2 μ < (2:ℝ≥0∞)⁻¹ ^ n := by
    intro n
    have h := hs n
    rwa [eLpNorm_sub_comm F ⇑(s n) 2 μ] at h
  -- ═══ Step 2：`G n := uncurry (s n)` ═══
  set G : ℕ → α × β → ℝ := fun n p => (s n p.1 : β → ℝ) p.2 with hGdef
  have hGaes : ∀ n, AEStronglyMeasurable (G n) (μ.prod ν) :=
    fun n => aestronglyMeasurable_uncurry_simpleFunc (s n)
  have hGaem : ∀ n, AEMeasurable (G n) (μ.prod ν) := fun n => (hGaes n).aemeasurable
  -- ═══ Step 3：Tonelli 平方积分等式 ═══
  have hsq : ∀ n m : ℕ, ∫⁻ p, ‖G n p - G m p‖ₑ ^ 2 ∂(μ.prod ν)
      = ∫⁻ a, ‖s n a - s m a‖ₑ ^ 2 ∂μ := by
    intro n m
    refine (lintegral_prod_enorm_sq_ae (Φ := fun p : α × β => G n p - G m p)
      ((hGaem n).sub (hGaem m))).trans ?_
    apply lintegral_congr
    intro a
    have h1 : (fun b => G n (a, b) - G m (a, b))
        =ᵐ[ν] (fun b => ((s n a - s m a) : Lp ℝ 2 ν) b) :=
      (Lp.coeFn_sub (s n a) (s m a)).symm
    rw [eLpNorm_congr_ae h1, ← Lp.eNorm_def (s n a - s m a)]
  -- ═══ Step 4：Cauchy 估计 ═══
  have hnorm' : ∀ n m : ℕ, eLpNorm' (fun p : α × β => G n p - G m p) 2 (μ.prod ν)
      = eLpNorm (fun a => s n a - s m a) 2 μ := by
    intro n m
    have h2 : eLpNorm' (fun a => s n a - s m a) (2:ℝ) μ
        = eLpNorm (fun a => s n a - s m a) 2 μ := by
      rw [eLpNorm_eq_eLpNorm' (f := fun a => s n a - s m a) (p := 2)
        (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ∞)
        ((hsmem n).sub (hsmem m)).aestronglyMeasurable]
      norm_num
    rw [← h2, eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
    congr 1
    have e1 : (∫⁻ p, ‖G n p - G m p‖ₑ ^ (2:ℝ) ∂(μ.prod ν))
        = ∫⁻ p, ‖G n p - G m p‖ₑ ^ 2 ∂(μ.prod ν) := by
      apply lintegral_congr; intro p
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast]
    have e2 : (∫⁻ a, ‖s n a - s m a‖ₑ ^ (2:ℝ) ∂μ)
        = ∫⁻ a, ‖s n a - s m a‖ₑ ^ 2 ∂μ := by
      apply lintegral_congr; intro a
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast]
    rw [e1, e2, hsq n m]
  have hbmono : ∀ k N : ℕ, N ≤ k → (2:ℝ≥0∞)⁻¹ ^ k ≤ (2:ℝ≥0∞)⁻¹ ^ N := by
    intro k N hk
    exact pow_le_pow_of_le_one (by simp) (by norm_num) hk
  have hcau : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eLpNorm' (fun p : α × β => G n p - G m p) 2 (μ.prod ν) < 2 * (2:ℝ≥0∞)⁻¹ ^ N := by
    intro N n m hn hm
    rw [hnorm']
    have htri : eLpNorm (fun a => s n a - s m a) 2 μ
        ≤ eLpNorm (fun a => s n a - F a) 2 μ + eLpNorm (fun a => F a - s m a) 2 μ := by
      have h := eLpNorm_add_le (p := 2) (μ := μ) (f := fun a => s n a - F a)
        (g := fun a => F a - s m a) (by norm_num : (1:ℝ≥0∞) ≤ 2)
      have heq : (fun a => s n a - F a) + (fun a => F a - s m a)
          = (fun a => s n a - s m a) := by
        funext a; simp only [Pi.add_apply]; abel
      rwa [heq] at h
    have hFm : eLpNorm (fun a => F a - s m a) 2 μ < (2:ℝ≥0∞)⁻¹ ^ N :=
      lt_of_lt_of_le (hs m) (hbmono m N hm)
    calc eLpNorm (fun a => s n a - s m a) 2 μ
        ≤ eLpNorm (fun a => s n a - F a) 2 μ + eLpNorm (fun a => F a - s m a) 2 μ := htri
      _ < (2:ℝ≥0∞)⁻¹ ^ n + (2:ℝ≥0∞)⁻¹ ^ N :=
          ENNReal.add_lt_add (hs' n) hFm
      _ ≤ (2:ℝ≥0∞)⁻¹ ^ N + (2:ℝ≥0∞)⁻¹ ^ N := by
          exact add_le_add (hbmono n N hn) le_rfl
      _ = 2 * (2:ℝ≥0∞)⁻¹ ^ N := by rw [two_mul]
  -- ═══ Step 5：a.e. 收敛（乘积测度） ═══
  have hB : ∑' N : ℕ, 2 * (2:ℝ≥0∞)⁻¹ ^ N ≠ ∞ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    norm_num
  have hae : ∀ᵐ p ∂(μ.prod ν), ∃ l : ℝ, Tendsto (fun n => G n p) atTop (𝓝 l) :=
    MeasureTheory.Lp.ae_tendsto_of_cauchy_eLpNorm' (p := 2) hGaes (by norm_num) hB hcau
  -- ═══ Step 6：取 a.e. 极限函数 ═══
  obtain ⟨g', hg'_sm, hg'_tendsto⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae hGaes hae
  refine ⟨fun a b => g' (a, b), ?_, ?_⟩
  · exact hg'_sm.aestronglyMeasurable
  -- ═══ Step 7：逐截面对比 ═══
  -- (7a) a.e. a：`eLpNorm (s n a - F a)² → 0`
  have hv : ∀ᵐ a ∂μ, Tendsto (fun n =>
      eLpNorm (fun b => (s n a : β → ℝ) b - (F a : β → ℝ) b) 2 ν ^ 2) atTop (𝓝 0) := by
    have hgm : ∀ n, AEMeasurable (fun a => ‖s n a - F a‖ₑ ^ 2) μ := fun n =>
      aemeasurable_enorm_sq_of_aestronglyMeasurable (f := fun a => s n a - F a)
        ((hsmem n).sub hF).aestronglyMeasurable
    have hone : ∀ n, ((2:ℝ≥0∞)⁻¹ ^ n) ^ 2 ≤ (2:ℝ≥0∞)⁻¹ ^ n := by
      intro n
      have hx : (2:ℝ≥0∞)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by simp) (by norm_num)
      rw [pow_two]
      calc (2:ℝ≥0∞)⁻¹ ^ n * (2:ℝ≥0∞)⁻¹ ^ n ≤ (2:ℝ≥0∞)⁻¹ ^ n * 1 := by
            gcongr
        _ = (2:ℝ≥0∞)⁻¹ ^ n := mul_one _
    have hle : ∀ n, ∫⁻ a, ‖s n a - F a‖ₑ ^ 2 ∂μ ≤ (2:ℝ≥0∞)⁻¹ ^ n := by
      intro n
      have hbase : ∫⁻ a, ‖s n a - F a‖ₑ ^ 2 ∂μ = eLpNorm (fun a => s n a - F a) 2 μ ^ 2 :=
        lintegral_enorm_sq_eq_eLpNorm_sq (f := fun a => s n a - F a)
          ((hsmem n).sub hF).aestronglyMeasurable
      rw [hbase]
      exact (pow_le_pow_left' (le_of_lt (hs' n)) 2).trans (hone n)
    have hsum' : ∑' n, ∫⁻ a, ‖s n a - F a‖ₑ ^ 2 ∂μ ≠ ∞ := by
      have hfin : ∑' n, ∫⁻ a, ‖s n a - F a‖ₑ ^ 2 ∂μ ≤ ∑' n, (2:ℝ≥0∞)⁻¹ ^ n :=
        ENNReal.tsum_le_tsum hle
      have h2 : ∑' n, (2:ℝ≥0∞)⁻¹ ^ n = 2 := by
        rw [ENNReal.tsum_geometric]
        have h1 : (1 - (2:ℝ≥0∞)⁻¹) = (2:ℝ≥0∞)⁻¹ := by norm_num
        rw [h1, inv_inv]
      rw [h2] at hfin
      have hlt : (2:ℝ≥0∞) < ∞ := by
        rw [lt_top_iff_ne_top]
        norm_num
      exact ne_top_of_lt (lt_of_le_of_lt hfin hlt)
    have hmain := ae_tendsto_zero_of_tsum_lintegral_ne_top hgm hsum'
    refine hmain.mono fun a ha => ?_
    have h3 : (fun n => ‖s n a - F a‖ₑ ^ 2)
        = (fun n => eLpNorm (fun b => (s n a : β → ℝ) b - (F a : β → ℝ) b) 2 ν ^ 2) := by
      funext n
      rw [Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_sub (s n a) (F a))]
      rfl
    rwa [h3] at ha
  -- (7b) 截面的 a.e. 收敛与可测性
  have hsec : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, Tendsto (fun n => G n (a, b)) atTop (𝓝 (g' (a, b))) :=
    Measure.ae_ae_of_ae_prod hg'_tendsto
  have hsec_meas : ∀ᵐ a ∂μ, ∀ n, AEStronglyMeasurable (fun b => G n (a, b)) ν :=
    ae_all_iff.2 fun n => ae_aestronglyMeasurable_section (hGaes n)
  have hg_sec : ∀ᵐ a ∂μ, AEStronglyMeasurable (fun b => g' (a, b)) ν :=
    ae_aestronglyMeasurable_section hg'_sm.aestronglyMeasurable
  filter_upwards [hv, hsec, hsec_meas, hg_sec] with a hva hsa hsa_meas hga_meas
  -- (7c) Fatou
  have hInt : ∀ n, ∫⁻ b, ‖G n (a, b) - (F a : β → ℝ) b‖ₑ ^ 2 ∂ν
      = eLpNorm (fun b => (s n a : β → ℝ) b - (F a : β → ℝ) b) 2 ν ^ 2 := by
    intro n
    have h1 : (fun b => ((s n a - F a) : Lp ℝ 2 ν) b)
        =ᵐ[ν] (fun b => G n (a, b) - (F a : β → ℝ) b) :=
      Lp.coeFn_sub (s n a) (F a)
    have h2 : ∫⁻ b, ‖G n (a, b) - (F a : β → ℝ) b‖ₑ ^ 2 ∂ν
        = ∫⁻ b, ‖((s n a - F a) : Lp ℝ 2 ν) b‖ₑ ^ 2 ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [h1] with b hb
      rw [hb]
    rw [h2]
    have h3 := lintegral_enorm_sq_eq_eLpNorm_sq (ρ := ν)
      (f := fun b => ((s n a - F a) : Lp ℝ 2 ν) b)
      ((Lp.memLp (s n a - F a)).aestronglyMeasurable)
    rw [h3, eLpNorm_congr_ae h1]
  have hlim : ∀ᵐ b ∂ν, Tendsto (fun n => ‖G n (a, b) - (F a : β → ℝ) b‖ₑ ^ 2) atTop
      (𝓝 (‖g' (a, b) - (F a : β → ℝ) b‖ₑ ^ 2)) := by
    filter_upwards [hsa] with b hb
    have h1 : Tendsto (fun n => G n (a, b) - (F a : β → ℝ) b) atTop
        (𝓝 (g' (a, b) - (F a : β → ℝ) b)) := hb.sub tendsto_const_nhds
    have h2 : Tendsto (fun n => ‖G n (a, b) - (F a : β → ℝ) b‖ₑ) atTop
        (𝓝 (‖g' (a, b) - (F a : β → ℝ) b‖ₑ)) := h1.eNorm
    exact (ENNReal.continuous_pow 2).tendsto _ |>.comp h2
  have hW : ∫⁻ b, ‖g' (a, b) - (F a : β → ℝ) b‖ₑ ^ 2 ∂ν = 0 := by
    have h1 : ∫⁻ b, ‖g' (a, b) - (F a : β → ℝ) b‖ₑ ^ 2 ∂ν
        = ∫⁻ b, liminf (fun n => ‖G n (a, b) - (F a : β → ℝ) b‖ₑ ^ 2) atTop ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hlim] with b hb
      exact hb.liminf_eq.symm
    have h2 : ∫⁻ b, liminf (fun n => ‖G n (a, b) - (F a : β → ℝ) b‖ₑ ^ 2) atTop ∂ν
        ≤ liminf (fun n => ∫⁻ b, ‖G n (a, b) - (F a : β → ℝ) b‖ₑ ^ 2 ∂ν) atTop := by
      refine lintegral_liminf_le' fun n => ?_
      exact aemeasurable_enorm_sq_of_aestronglyMeasurable
        (f := fun b => G n (a, b) - (F a : β → ℝ) b)
        (AEStronglyMeasurable.sub (hsa_meas n) (Lp.memLp (F a)).aestronglyMeasurable)
    have h3 : liminf (fun n => ∫⁻ b, ‖G n (a, b) - (F a : β → ℝ) b‖ₑ ^ 2 ∂ν) atTop = 0 := by
      have htend : Tendsto (fun n => ∫⁻ b, ‖G n (a, b) - (F a : β → ℝ) b‖ₑ ^ 2 ∂ν)
          atTop (𝓝 0) := by
        simp only [hInt]
        simpa using hva
      exact htend.liminf_eq
    rw [← h1, h3] at h2
    exact le_antisymm h2 (by simp)
  -- (7d) 由 `∫⁻ ‖g - F‖² = 0` 得 a.e. 相等
  have hmeas_zero : AEMeasurable (fun b => ‖g' (a, b) - (F a : β → ℝ) b‖ₑ ^ 2) ν :=
    aemeasurable_enorm_sq_of_aestronglyMeasurable
      (f := fun b => g' (a, b) - (F a : β → ℝ) b)
      (AEStronglyMeasurable.sub hga_meas (Lp.memLp (F a)).aestronglyMeasurable)
  have hzero : (fun b => ‖g' (a, b) - (F a : β → ℝ) b‖ₑ ^ 2) =ᵐ[ν] 0 :=
    (lintegral_eq_zero_iff' hmeas_zero).1 hW
  filter_upwards [hzero] with b hb
  have hb' : ‖g' (a, b) - (F a : β → ℝ) b‖ₑ = 0 := by
    by_contra h
    have hne : ‖g' (a, b) - (F a : β → ℝ) b‖ₑ ^ 2 ≠ 0 := pow_ne_zero 2 h
    rw [Pi.zero_apply] at hb
    exact hne hb
  exact sub_eq_zero.1 (eNorm_eq_zero.1 hb')

end ProdMeas

end LeanProject.PDE
