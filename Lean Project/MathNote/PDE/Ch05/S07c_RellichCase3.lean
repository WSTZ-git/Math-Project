import MathNote.PDE.Ch05.S07b_RellichKondrachov

/-!
# 第 5 章 §7 Rellich--Kondrachov：情形 (3) `n < p ≤ ∞`

对应 LaTeX：`contents/Chapter-05/section-07.tex` 第 428–449 行。

* `rk_case3_sup`：Morrey 代表元与 `supNormOn` 界（LaTeX 428–440 行）；
* `rk_case3_continuous_top`：`W^{1,p}(U) ⊆ L^∞(U)`（LaTeX 361 行「一致有界」）；
* `rk_case3_continuous` / `rk_case3_compact`：任意 `1 ≤ q ≤ ∞`；
* `rk_case3_top_lift` + `rk_rellich_case3`：`p = ∞` 的情形（把 `W^{1,∞}` 先嵌入
  `W^{1,n+1}`，再用 `p = n+1` 的有限情形；这是 `p = ∞` 时 Morrey 的 `γ = 1` 的替代路线）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal BigOperators

namespace LeanProject.PDE.Ch05

open LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 8000000

/-! ## `L^q` 与 `L^∞` 在有限测度集上的比较 -/

/-- 有限测度集上 `L^q` 被 `L^∞` 控制（`1 ≤ q < ∞`）。 -/
theorem rk_eLpNorm_le_top_mul {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUfin : volume U ≠ ⊤) {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqtop : q ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hmeas : AEStronglyMeasurable f (volume.restrict U)) :
    eLpNorm f q (volume.restrict U)
      ≤ eLpNorm f ⊤ (volume.restrict U) *
          ENNReal.ofReal ((volume U).toReal ^ (1 / q.toReal)) := by
  have hUuniv : (volume.restrict U) Set.univ = volume U := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  haveI : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [hUuniv]; exact lt_top_iff_ne_top.mpr hUfin⟩
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict U) (f := f)
    (p := q) (q := ⊤) le_top hmeas
  have hexp : 1 / q.toReal - 1 / (⊤ : ℝ≥0∞).toReal = 1 / q.toReal := by simp
  rw [hexp, hUuniv] at hcmp
  refine hcmp.trans ?_
  refine mul_le_mul' le_rfl ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
    (by positivity : (0 : ℝ) ≤ 1 / q.toReal)]
  rw [ENNReal.ofReal_toReal hUfin]

/-! ## 情形 (3)、`p < ∞`：Morrey 代表元 -/

/-- **情形 (3) 的 Morrey 代表元**（LaTeX 428–440 行，`eq::rellich-pn-continuous`）：
`n < p` 时 `W^{1,p}(U)` 的每个元素有 `C^{0,γ}(Ū)` 代表元（`γ = 1 - n/p`），且
`supNormOn U u' ≤ C‖u‖_{W^{1,p}(U)}`。

直接调用 §6 的 `theorem:ch05-W1p有界估计`（`sobolevIneq.w1p_bounded_estimate`），
其 `HasExtension` 假设由定量扩张定理给出。 -/
theorem rk_case3_sup [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    {p : ℝ} (hnp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : MemWkpOn (ENNReal.ofReal p) 1 U u),
      ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
        u' =ᵐ[volume.restrict U] u ∧
        HolderOn U (sobolevIneq.morreyExponent n p) u' ∧
        supNormOn U u' ≤ ENNReal.ofReal C * wkpENorm (ENNReal.ofReal p) 1 U u hu := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    linarith
  have hp1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  obtain ⟨C, hC0, hC⟩ := sobolevIneq.w1p_bounded_estimate (n := n) hn hnp
    (hasExtension_of_extension_exists_norm hUo hUb hC1 hp1e ENNReal.ofReal_ne_top)
  refine ⟨C + 1, by linarith, ?_⟩
  intro u hu
  obtain ⟨u', hae, hholder, hsup, -⟩ := hC u hu
  refine ⟨u', hae, hholder, le_trans hsup ?_⟩
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl

/-! ## 情形 (3)、`p < ∞`：连续嵌入 `W^{1,p}(U) ⊆ L^q(U)`（`1 ≤ q ≤ ∞`） -/

/-- **情形 (3) 的 `L^∞` 连续嵌入**（LaTeX 428–441 行）：`n < p` 时
`‖u‖_{L^∞(U)} ≤ C‖u‖_{W^{1,p}(U)}`。 -/
theorem rk_case3_continuous_top [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    {p : ℝ} (hnp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc (ENNReal.ofReal p) 1 U u),
      eLpNorm u ⊤ (volume.restrict U)
        ≤ ENNReal.ofReal C * wkpENormLoc (ENNReal.ofReal p) 1 U u hu := by
  classical
  have hp1 : (1 : ℝ) ≤ p := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    linarith
  have hp1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have hpetop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨Cg, hCg, hgad⟩ := rk_exists_truncation (n := n) hUo hUb hC1 hp1e hpetop
  obtain ⟨Cm, hCm, hM⟩ := rk_case3_sup (n := n) hUo hUb hC1 hnp
  obtain ⟨RU, hRU⟩ := hUb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hUfin : volume U ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hRU)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) RU).measure_lt_top)
  have hCg0 : (0 : ℝ) < Cm * Cg + 1 := by
    have := mul_nonneg hCm.le hCg.le; linarith
  refine ⟨Cm * Cg + 1, hCg0, ?_⟩
  intro u hu
  obtain ⟨f, hf, hfeq, hfcs, hfbd⟩ := hgad u hu
  have hfU : MemWkpOn (ENNReal.ofReal p) 1 U f := hf.mono_set (Set.subset_univ U)
  set D : ℝ := (wkpENormLoc (ENNReal.ofReal p) 1 U u hu).toReal with hDdef
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hDtop : wkpENormLoc (ENNReal.ofReal p) 1 U u hu ≠ ⊤ :=
    ne_of_lt (wkpENormLocJet_lt_top (extWkpJetOf hu))
  have hWU : wkpENorm (ENNReal.ofReal p) 1 U f hfU ≤ ENNReal.ofReal (Cg * D) := by
    calc wkpENorm (ENNReal.ofReal p) 1 U f hfU
        ≤ wkpENorm (ENNReal.ofReal p) 1 Set.univ f hf :=
          ext_wkpENorm_mono_set (Set.subset_univ U) hf hfU
      _ ≤ ENNReal.ofReal Cg * wkpENormLoc (ENNReal.ofReal p) 1 U u hu := hfbd
      _ = ENNReal.ofReal (Cg * D) := by
          rw [← ENNReal.ofReal_toReal hDtop, ← ENNReal.ofReal_mul hCg.le]
  -- 代表元与 `supNormOn` 界
  obtain ⟨u', hu'ae, hu'holder, hu'sup⟩ := hM f hfU
  have hsupTop : supNormOn U u' ≤ ENNReal.ofReal (Cm * (Cg * D)) := by
    refine le_trans hu'sup ?_
    calc ENNReal.ofReal Cm * wkpENorm (ENNReal.ofReal p) 1 U f hfU
        ≤ ENNReal.ofReal Cm * ENNReal.ofReal (Cg * D) := mul_le_mul' le_rfl hWU
      _ = ENNReal.ofReal (Cm * (Cg * D)) := (ENNReal.ofReal_mul hCm.le).symm
  have hsupne : supNormOn U u' ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hsupTop ENNReal.ofReal_lt_top)
  -- `L^∞` 范数被 `supNormOn` 控制
  have hfmeas : AEStronglyMeasurable f (volume.restrict U) :=
    (rellich_memLp_of_memWkpOn hfU).aestronglyMeasurable
  have haeb : ∀ᵐ x ∂(volume.restrict U), ‖f x‖ ≤ (supNormOn U u').toReal := by
    filter_upwards [hu'ae, ae_restrict_mem hUo.measurableSet] with x hx1 hx2
    have h1 : ENNReal.ofReal ‖u' x‖ ≤ supNormOn U u' := by
      rw [supNormOn]
      simpa [Real.norm_eq_abs] using
        (le_iSup (fun y : U => ENNReal.ofReal |u' y|) (⟨x, hx2⟩ : U))
    have h2 : ‖u' x‖ ≤ (supNormOn U u').toReal := by
      rwa [← ENNReal.ofReal_toReal hsupne, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h1
    rwa [← hx1]
  have hftop : eLpNorm f ⊤ (volume.restrict U) ≤ supNormOn U u' := by
    have h := rellich_eLpNorm_top_le_of_ae_bound (μ := volume.restrict U) hfmeas haeb
    rwa [ENNReal.ofReal_toReal hsupne] at h
  -- `u =ᵐ f =ᵐ u'`，换回 `u`
  have hEqOn : f =ᵐ[volume.restrict U] u := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hUo.measurableSet]
    exact Filter.Eventually.of_forall (fun x hx => hfeq x hx)
  calc eLpNorm u ⊤ (volume.restrict U)
      = eLpNorm f ⊤ (volume.restrict U) := (eLpNorm_congr_ae hEqOn).symm
    _ ≤ supNormOn U u' := hftop
    _ ≤ ENNReal.ofReal (Cm * (Cg * D)) := hsupTop
    _ = ENNReal.ofReal (Cm * Cg * D) := by ring_nf
    _ = ENNReal.ofReal (Cm * Cg) * ENNReal.ofReal D := by
        rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (Cm * Cg) * wkpENormLoc (ENNReal.ofReal p) 1 U u hu :=
        mul_le_mul' le_rfl (le_of_eq (ENNReal.ofReal_toReal hDtop))
    _ ≤ ENNReal.ofReal (Cm * Cg + 1) * wkpENormLoc (ENNReal.ofReal p) 1 U u hu :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl

/-- **情形 (3) 的连续嵌入**（任意 1 ≤ q ≤ ∞，LaTeX 428–441 行）：

 < p 时 ‖u‖_{L^q(U)} ≤ C‖u‖_{W^{1,p}(U)}。

q = ∞ 由 
k_case3_continuous_top 给出；q < ∞ 时用 U 有限测度上的
L^q–L^∞ 比较（
k_eLpNorm_le_top_mul）。 -/
theorem rk_case3_continuous [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    {p : ℝ} (hnp : (n : ℝ) < p) (q : ℝ≥0∞) (hq1 : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc (ENNReal.ofReal p) 1 U u),
      eLpNorm u q (volume.restrict U)
        ≤ ENNReal.ofReal C * wkpENormLoc (ENNReal.ofReal p) 1 U u hu := by
  classical
  by_cases hqtop : q = ⊤
  · subst hqtop
    exact rk_case3_continuous_top hUo hUb hC1 hnp
  · obtain ⟨Ctop, hCtop, htopB⟩ := rk_case3_continuous_top hUo hUb hC1 hnp
    obtain ⟨RU, hRU⟩ := hUb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    have hUfin : volume U ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono hRU)
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) RU).measure_lt_top)
    set K : ℝ := (volume U).toReal ^ (1 / q.toReal) with hKdef
    have hK0 : 0 ≤ K := Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hpos : (0 : ℝ) < K * Ctop + 1 := by
      have := mul_nonneg hK0 hCtop.le; linarith
    refine ⟨K * Ctop + 1, hpos, ?_⟩
    intro u hu
    have hmem : MemLp u (ENNReal.ofReal p) (volume.restrict U) := by
      have h := (extWkpJetOf hu).memLp ([] : MultiIndex n) (by simp)
      rwa [(extWkpJetOf hu).nil] at h
    have hcmp := rk_eLpNorm_le_top_mul (n := n) hUfin hq1 hqtop hmem.aestronglyMeasurable
    calc eLpNorm u q (volume.restrict U)
        ≤ eLpNorm u ⊤ (volume.restrict U) * ENNReal.ofReal K := hcmp
      _ ≤ (ENNReal.ofReal Ctop * wkpENormLoc (ENNReal.ofReal p) 1 U u hu) *
            ENNReal.ofReal K := mul_le_mul' (htopB u hu) le_rfl
      _ = ENNReal.ofReal (Ctop * K) * wkpENormLoc (ENNReal.ofReal p) 1 U u hu := by
          have hm : ENNReal.ofReal Ctop * ENNReal.ofReal K = ENNReal.ofReal (Ctop * K) :=
            (ENNReal.ofReal_mul hCtop.le).symm
          rw [mul_assoc, mul_comm (wkpENormLoc (ENNReal.ofReal p) 1 U u hu)
            (ENNReal.ofReal K), ← mul_assoc, hm]
      _ ≤ ENNReal.ofReal (K * Ctop + 1) * wkpENormLoc (ENNReal.ofReal p) 1 U u hu := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          nlinarith [hK0, hCtop.le]

/-- **情形 (3) 的紧性**（LaTeX 436–448 行）：Morrey 给一致 Hölder（等度连续），
Arzelà--Ascoli 抽出一致收敛子列；L^q 收敛由有限测度比较得到。 -/
theorem rk_case3_compact [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    {p : ℝ} (hnp : (n : ℝ) < p) (q : ℝ≥0∞) (hq1 : 1 ≤ q) :
    ∀ (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ m, extMemWkpOnLoc (ENNReal.ofReal p) 1 U (u m)) →
      (∃ C : ℝ, ∀ m (h : extMemWkpOnLoc (ENNReal.ofReal p) 1 U (u m)),
        wkpENormLoc (ENNReal.ofReal p) 1 U (u m) h ≤ ENNReal.ofReal C) →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (sub : ℕ → ℕ), StrictMono sub ∧
        MemLp v q (volume.restrict U) ∧
        Filter.Tendsto (fun j => eLpNorm (fun x => u (sub j) x - v x)
          q (volume.restrict U)) Filter.atTop (nhds 0) := by
  classical
  intro u hu huC
  have hp1 : (1 : ℝ) ≤ p := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    linarith
  have hp1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have hpetop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨RU, hRU⟩ := hUb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hUfin : volume U ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hRU)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) RU).measure_lt_top)
  -- ── 截断-延拓
  obtain ⟨Cg, hCg, hgad⟩ := rk_exists_truncation (n := n) hUo hUb hC1 hp1e hpetop
  choose f hf hfeq hfcs hfbd using fun m => hgad (u m) (hu m)
  have hfU : ∀ m, MemWkpOn (ENNReal.ofReal p) 1 U (f m) :=
    fun m => (hf m).mono_set (Set.subset_univ U)
  obtain ⟨B₀, hB₀⟩ := huC
  set B : ℝ := max B₀ 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hbound : ∀ m (h : MemWkpOn (ENNReal.ofReal p) 1 U (f m)),
      wkpNormReal (ENNReal.ofReal p) 1 U (f m) h ≤ Cg * B := by
    intro m h
    have h1 : wkpENorm (ENNReal.ofReal p) 1 U (f m) h
        ≤ wkpENorm (ENNReal.ofReal p) 1 Set.univ (f m) (hf m) :=
      ext_wkpENorm_mono_set (Set.subset_univ U) (hf m) h
    have h2 : wkpENorm (ENNReal.ofReal p) 1 Set.univ (f m) (hf m)
        ≤ ENNReal.ofReal Cg * wkpENormLoc (ENNReal.ofReal p) 1 U (u m) (hu m) := hfbd m
    have h3 : wkpENormLoc (ENNReal.ofReal p) 1 U (u m) (hu m) ≤ ENNReal.ofReal B :=
      le_trans (hB₀ m (hu m)) (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have h4 : wkpENorm (ENNReal.ofReal p) 1 U (f m) h ≤ ENNReal.ofReal (Cg * B) := by
      calc wkpENorm (ENNReal.ofReal p) 1 U (f m) h
          ≤ ENNReal.ofReal Cg * wkpENormLoc (ENNReal.ofReal p) 1 U (u m) (hu m) :=
            le_trans h1 h2
        _ ≤ ENNReal.ofReal Cg * ENNReal.ofReal B := mul_le_mul' le_rfl h3
        _ = ENNReal.ofReal (Cg * B) := (ENNReal.ofReal_mul hCg.le).symm
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCg.le hB0) h4
  -- ── Morrey 的 γ、Arzelà--Ascoli 抽子列（rellichKondrachov_holder）
  set γ : ℝ := (1 - (n : ℝ) / p) / 2 with hγdef
  have hγpos : 0 < γ := by
    have h1 : (0 : ℝ) < 1 - (n : ℝ) / p := by
      rw [sub_pos, div_lt_one (by linarith)]
      exact hnp
    rw [hγdef]; linarith
  have hγ0 : 0 ≤ γ := hγpos.le
  have hγ : γ < 1 - (n : ℝ) / p := by rw [hγdef]; linarith
  have hExt := hasExtension_of_extension_exists_norm hUo hUb hC1 hp1e hpetop
  obtain ⟨v, sub, hsub, hvholder, hconv⟩ :=
    rellichKondrachov_holder (n := n) hUo hUb hC1 hnp hγ0 hγ hExt f hfU ⟨Cg * B, hbound⟩
  -- ── 换回原序列
  have hEqOn : ∀ m, f m =ᵐ[volume.restrict U] u m := by
    intro m
    rw [Filter.EventuallyEq, ae_restrict_iff' hUo.measurableSet]
    exact Filter.Eventually.of_forall (fun x hx => hfeq m x hx)
  have hlim : Filter.Tendsto (fun j => eLpNorm (fun x => u (sub j) x - v x)
      ⊤ (volume.restrict U)) Filter.atTop (nhds 0) := by
    refine hconv.congr' (Filter.Eventually.of_forall fun j => ?_)
    refine eLpNorm_congr_ae ?_
    filter_upwards [hEqOn (sub j)] with x hx
    show f (sub j) x - v x = u (sub j) x - v x
    rw [hx]
  -- ── 极限的 L^q 归属
  have hvcont : ContinuousOn v U := hvholder.continuousOn hγpos
  have hvmeas : AEStronglyMeasurable v (volume.restrict U) :=
    hvcont.aestronglyMeasurable hUo.measurableSet
  obtain ⟨Ctop, hCtop, htopB⟩ := rk_case3_continuous_top hUo hUb hC1 hnp
  have hlimtop : eLpNorm v ⊤ (volume.restrict U) < ⊤ := by
    have hsmall : ∀ᶠ j in Filter.atTop,
        eLpNorm (fun x => u (sub j) x - v x) ⊤ (volume.restrict U) < 1 :=
      hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp hsmall
    have h1 : eLpNorm v ⊤ (volume.restrict U)
        ≤ eLpNorm (fun x => v x - u (sub J) x) ⊤ (volume.restrict U)
          + eLpNorm (u (sub J)) ⊤ (volume.restrict U) := by
      have hadd := eLpNorm_add_le (p := (⊤ : ℝ≥0∞)) (μ := volume.restrict U)
        (f := fun x => v x - u (sub J) x) (g := u (sub J)) le_top
      have heq : ((fun x => v x - u (sub J) x) + u (sub J)) = v := by
        funext x; simp only [Pi.add_apply]; ring
      rwa [heq] at hadd
    have h2 : eLpNorm (fun x => v x - u (sub J) x) ⊤ (volume.restrict U) < 1 := by
      have hneg : (fun x => v x - u (sub J) x) = -(fun x => u (sub J) x - v x) := by
        funext x; simp only [Pi.neg_apply]; ring
      rw [hneg, eLpNorm_neg]
      exact hJ J le_rfl
    have h3 : eLpNorm (u (sub J)) ⊤ (volume.restrict U) < ⊤ :=
      lt_of_le_of_lt (htopB (u (sub J)) (hu (sub J)))
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (wkpENormLocJet_lt_top (extWkpJetOf (hu (sub J)))))
    exact lt_of_le_of_lt h1 (ENNReal.add_lt_top.mpr ⟨lt_of_lt_of_le h2 le_top, h3⟩)
  have hmemv : MemLp v q (volume.restrict U) := by
    rw [memLp_iff]
    by_cases hqtop : q = ⊤
    · subst hqtop; exact hlimtop
    · have hcmp := rk_eLpNorm_le_top_mul (n := n) hUfin hq1 hqtop hvmeas
      refine lt_of_le_of_lt hcmp (ENNReal.mul_lt_top hlimtop ENNReal.ofReal_lt_top)
  refine ⟨v, sub, hsub, hmemv, ?_⟩
  by_cases hqtop : q = ⊤
  · subst hqtop; exact hlim
  · -- L^q 收敛：由 L^∞ 收敛 + 有限测度比较 + 夹逼
    have hK : (0 : ℝ≥0∞) < ENNReal.ofReal ((volume U).toReal ^ (1 / q.toReal)) + 1 := by
      positivity
    set Kinf : ℝ≥0∞ := ENNReal.ofReal ((volume U).toReal ^ (1 / q.toReal)) with hKinfdef
    have hupper : Filter.Tendsto (fun j => eLpNorm (fun x => u (sub j) x - v x)
          ⊤ (volume.restrict U) * Kinf) Filter.atTop (nhds 0) := by
      rw [ENNReal.tendsto_atTop_zero]
      intro ε hε
      rcases eq_or_ne Kinf 0 with hK0 | hK0
      · exact ⟨0, fun j _ => by simp [hK0]⟩
      · have hKtop : Kinf ≠ ⊤ := ENNReal.ofReal_ne_top
        have hpos : 0 < ε * Kinf⁻¹ :=
          bot_lt_iff_ne_bot.mpr (mul_ne_zero hε.ne' (ENNReal.inv_ne_zero.mpr hKtop))
        obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hlim (ε * Kinf⁻¹) hpos
        refine ⟨N, fun j hj => ?_⟩
        have h1 : eLpNorm (fun x => u (sub j) x - v x) ⊤ (volume.restrict U)
            ≤ ε * Kinf⁻¹ := hN j hj
        calc eLpNorm (fun x => u (sub j) x - v x) ⊤ (volume.restrict U) * Kinf
            ≤ (ε * Kinf⁻¹) * Kinf := mul_le_mul' h1 le_rfl
          _ = ε := by rw [mul_assoc, ENNReal.inv_mul_cancel hK0 hKtop, mul_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun j => bot_le) (fun j => ?_)
    have hmemj : MemLp (u (sub j)) (ENNReal.ofReal p) (volume.restrict U) := by
      have h := (extWkpJetOf (hu (sub j))).memLp ([] : MultiIndex n) (by simp)
      rwa [(extWkpJetOf (hu (sub j))).nil] at h
    have hmeas : AEStronglyMeasurable (fun x => u (sub j) x - v x) (volume.restrict U) :=
      hmemj.aestronglyMeasurable.sub hvmeas
    exact rk_eLpNorm_le_top_mul (n := n) hUfin hq1 hqtop hmeas

/-- **情形 (3)、p < ∞**（LaTeX 428–449 行）。 -/
theorem rk_rellich_case3_finite [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    {p : ℝ} (hnp : (n : ℝ) < p) (q : ℝ≥0∞) (hq1 : 1 ≤ q) :
    RkEmbedding (ENNReal.ofReal p) q U :=
  ⟨rk_case3_continuous hUo hUb hC1 hnp q hq1,
    rk_case3_compact hUo hUb hC1 hnp q hq1⟩

/-! ## 情形 (3)、p = ∞：先降到 W^{1,n+1}(U) -/

/-- p = ∞ 时的降阶：W^{1,∞}(U) ⊆ W^{1,n+1}(U) 且范数受控（有限测度）。 -/
theorem rk_case3_top_lift [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc ⊤ 1 U u),
      ∃ (hu' : extMemWkpOnLoc (ENNReal.ofReal ((n : ℝ) + 1)) 1 U u),
        wkpENormLoc (ENNReal.ofReal ((n : ℝ) + 1)) 1 U u hu'
          ≤ ENNReal.ofReal C * wkpENormLoc ⊤ 1 U u hu := by
  classical
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hp1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨RU, hRU⟩ := hUb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hUfin : volume U ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hRU)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) RU).measure_lt_top)
  have hUuniv : (volume.restrict U) Set.univ = volume U := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  haveI : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [hUuniv]; exact lt_top_iff_ne_top.mpr hUfin⟩
  set K : ℝ := (volume U).toReal ^ (1 / ((n : ℝ) + 1)) with hKdef
  have hK0 : 0 ≤ K := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨K + 1, by linarith, ?_⟩
  intro u hu
  let hu' : extMemWkpOnLoc (ENNReal.ofReal ((n : ℝ) + 1)) 1 U u := fun is his => by
    obtain ⟨g, hg, hgm⟩ := hu is his
    exact ⟨g, hg, hgm.mono_exponent le_top⟩
  refine ⟨hu', ?_⟩
  have hjet : ∀ is : MultiIndex n, is.length ≤ 1 →
      (extWkpJetOf hu').jet is =ᵐ[volume.restrict U] (extWkpJetOf hu).jet is := by
    intro is his
    exact ExtWkpJet.eq_jet_aux hUo (Filter.EventuallyEq.rfl) (extWkpJetOf hu') (extWkpJetOf hu)
      (fun is his => (extWkpJetOf hu').locallyIntegrableOn hp1e his)
      (fun is his => (extWkpJetOf hu).locallyIntegrableOn le_top his) is his
  have hterm : ∀ is : MultiIndex n, is.length ≤ 1 →
      eLpNorm ((extWkpJetOf hu).jet is) (ENNReal.ofReal ((n : ℝ) + 1))
          (volume.restrict U)
        ≤ ENNReal.ofReal K *
            eLpNorm ((extWkpJetOf hu).jet is) ⊤ (volume.restrict U) := by
    intro is his
    have hmem := (extWkpJetOf hu).memLp is his
    have h := rk_eLpNorm_le_top_mul (n := n) hUfin hp1e ENNReal.ofReal_ne_top
      (f := (extWkpJetOf hu).jet is) hmem.aestronglyMeasurable
    have ht : (ENNReal.ofReal ((n : ℝ) + 1)).toReal = (n : ℝ) + 1 :=
      ENNReal.toReal_ofReal (by positivity)
    rw [ht] at h
    simpa [hKdef, mul_comm] using h
  calc wkpENormLoc (ENNReal.ofReal ((n : ℝ) + 1)) 1 U u hu'
      = ∑ is ∈ listsUpTo (n := n) 1,
          eLpNorm ((extWkpJetOf hu').jet is) (ENNReal.ofReal ((n : ℝ) + 1))
            (volume.restrict U) := rfl
    _ = ∑ is ∈ listsUpTo (n := n) 1,
          eLpNorm ((extWkpJetOf hu).jet is) (ENNReal.ofReal ((n : ℝ) + 1))
            (volume.restrict U) := by
        refine Finset.sum_congr rfl (fun is his => ?_)
        exact eLpNorm_congr_ae (hjet is (mem_listsUpTo.mp his))
    _ ≤ ∑ is ∈ listsUpTo (n := n) 1,
          ENNReal.ofReal K *
            eLpNorm ((extWkpJetOf hu).jet is) ⊤ (volume.restrict U) :=
        Finset.sum_le_sum (fun is his => hterm is (mem_listsUpTo.mp his))
    _ = ENNReal.ofReal K * wkpENormLoc ⊤ 1 U u hu := by
        rw [← Finset.mul_sum]; rfl
    _ ≤ ENNReal.ofReal (K + 1) * wkpENormLoc ⊤ 1 U u hu :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl

/-- **情形 (3)、p = ∞**（LaTeX 428–449 行）：W^{1,∞}(U) ⊂⊂ L^q(U)，1 ≤ q ≤ ∞。

笔记此处用 Morrey 不等式的 γ = 1（即 W^{1,∞} ⊆ C^{0,1}）+ Arzelà--Ascoli。
本文件改用 W^{1,∞}(U) ⊆ W^{1,n+1}(U)（有限测度上有界）+ 已证的 p = n+1 有限情形。 -/
theorem rk_rellich_case3_top [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    (q : ℝ≥0∞) (hq1 : 1 ≤ q) :
    RkEmbedding ⊤ q U := by
  classical
  have hn1 : (n : ℝ) < (n : ℝ) + 1 := by linarith
  obtain ⟨Cg, hCg, hlift⟩ := rk_case3_top_lift (n := n) hUo hUb
  constructor
  · -- 连续嵌入
    obtain ⟨Cc, hCc, hcont⟩ := rk_case3_continuous hUo hUb hC1 hn1 q hq1
    have h0 : (0 : ℝ) < Cc * Cg + 1 := by
      have := mul_nonneg hCc.le hCg.le; linarith
    refine ⟨Cc * Cg + 1, h0, ?_⟩
    intro u hu
    obtain ⟨hu', hle⟩ := hlift u hu
    calc eLpNorm u q (volume.restrict U)
        ≤ ENNReal.ofReal Cc * wkpENormLoc (ENNReal.ofReal ((n : ℝ) + 1)) 1 U u hu' :=
          hcont u hu'
      _ ≤ ENNReal.ofReal Cc * (ENNReal.ofReal Cg * wkpENormLoc ⊤ 1 U u hu) :=
          mul_le_mul' le_rfl hle
      _ ≤ ENNReal.ofReal (Cc * Cg + 1) * wkpENormLoc ⊤ 1 U u hu := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCc.le]
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  · -- 紧性
    intro u hu huC
    choose hu' hle using fun m => hlift (u m) (hu m)
    obtain ⟨B₀, hB₀⟩ := huC
    set B : ℝ := max B₀ 0 with hBdef
    have hB0 : 0 ≤ B := le_max_right _ _
    have hp1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hb : ∃ C : ℝ, ∀ m (h : extMemWkpOnLoc (ENNReal.ofReal ((n : ℝ) + 1)) 1 U (u m)),
        wkpENormLoc (ENNReal.ofReal ((n : ℝ) + 1)) 1 U (u m) h ≤ ENNReal.ofReal C := by
      refine ⟨Cg * B, fun m h => ?_⟩
      have e1 : wkpENormLoc (ENNReal.ofReal ((n : ℝ) + 1)) 1 U (u m) h
          = wkpENormLoc (ENNReal.ofReal ((n : ℝ) + 1)) 1 U (u m) (hu' m) := by
        rw [wkpENormLoc_eq_jet hUo hp1e h (extWkpJetOf (hu' m)),
          ← wkpENormLoc_eq_jet hUo hp1e (hu' m) (extWkpJetOf (hu' m))]
      rw [e1]
      calc wkpENormLoc (ENNReal.ofReal ((n : ℝ) + 1)) 1 U (u m) (hu' m)
          ≤ ENNReal.ofReal Cg * wkpENormLoc ⊤ 1 U (u m) (hu m) := hle m
        _ ≤ ENNReal.ofReal Cg * ENNReal.ofReal B :=
            mul_le_mul' le_rfl (le_trans (hB₀ m (hu m))
              (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
        _ = ENNReal.ofReal (Cg * B) := (ENNReal.ofReal_mul hCg.le).symm
    exact rk_case3_compact hUo hUb hC1 hn1 q hq1 u hu' hb

/-- **情形 (3)**（LaTeX 428–449 行）：
 < p ≤ ∞、∂U 为 C¹、1 ≤ q ≤ ∞ 时
W^{1,p}(U) ⊂⊂ L^q(U)（p 取 ℝ≥0∞，p = ∞ 允许）。 -/
theorem rk_rellich_case3 [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    {p : ℝ≥0∞} (hnp : ENNReal.ofReal (n : ℝ) < p) (q : ℝ≥0∞) (hq1 : 1 ≤ q) :
    RkEmbedding p q U := by
  by_cases hptop : p = ⊤
  · subst hptop
    exact rk_rellich_case3_top hUo hUb hC1 q hq1
  · have hlt : (n : ℝ) < p.toReal := by
      have h1 : ENNReal.ofReal (n : ℝ) < ENNReal.ofReal p.toReal := by
        rwa [ENNReal.ofReal_toReal hptop]
      exact (ENNReal.ofReal_lt_ofReal_iff (by
        have h2 : ENNReal.ofReal (n : ℝ) < p := hnp
        by_contra hc
        push_neg at hc
        rw [show p.toReal = 0 from le_antisymm hc ENNReal.toReal_nonneg] at h1
        simp at h1)).mp h1
    have hpeq : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hptop).symm
    rw [hpeq]
    exact rk_rellich_case3_finite hUo hUb hC1 hlt q hq1

end LeanProject.PDE.Ch05
