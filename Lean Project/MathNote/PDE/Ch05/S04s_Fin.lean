import MathNote.PDE.Ch05.S04r_HalfComp

/-!
# 第 5 章 §4 收尾：局部载体上的复合估计

对应 LaTeX：`contents/Chapter-05/section-03.tex`，`proposition:ch05-复合Wkp`
（`section-03.tex` 第 1793–2003 行，Step 5–6 为第 1951–2003 行）。

## 本文件补的内容

* **§1** `L^p` 半范数在 `L^p` 极限下的下半连续性（`ℝ≥0∞` 值，含极限范数为 `⊤` 的退化情形）；
* **§2** 复合估计 Step 5–6：局部载体 `extMemWkpOnLoc p k U u` 上的复合估计
  `u∘Θ ∈ W^{k,p}(Θ.source)`（`Θ.target ⊆ U`），含定量范数界。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| 差的 `L^p` 半范数对换 | `ext_eLpNorm_sub_comm` |
| `liminf` 与最终下界 | `ext_le_liminf_of_eventually_le` |
| `liminf` 与最终上界（`ℕ` 序号） | `ext_liminf_le_const_of_eventually_le` |
| `liminf` 的单调性 | `ext_liminf_le_liminf` |
| **`L^p` 极限的范数下半连续性（`liminf` 版）** | `ext_eLpNorm_le_liminf` |
| `L^p` 极限的范数上界（定量版） | `ext_eLpNorm_le_of_tendsto_le` |
| 实数辅助：`K·(2/(N+1)) < ε` | `ext_exists_nat_mul_two_div_lt` |
| **局部载体上的复合估计（定量）** | `ext_exists_comp_loc_le_k` |
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. `L^p` 半范数在 `L^p` 极限下的下半连续性 -/

/-- 差的 `L^p` 半范数对换。 -/
theorem ext_eLpNorm_sub_comm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p : ℝ≥0∞) (f g : α → ℝ) :
    eLpNorm (fun x => f x - g x) p μ = eLpNorm (fun x => g x - f x) p μ := by
  have h : (fun x => g x - f x) = -fun x => f x - g x := by
    funext x
    simp only [Pi.neg_apply]
    ring
  rw [h, eLpNorm_neg]

/-- **`liminf` 与最终下界**：若 `c` 最终是 `u` 的下界，则 `c ≤ liminf u`。 -/
theorem ext_le_liminf_of_eventually_le {α : Type*} {f : Filter α} {u : α → ℝ≥0∞}
    {c : ℝ≥0∞} (h : ∀ᶠ a in f, c ≤ u a) : c ≤ liminf u f := by
  rw [liminf_eq_iSup_iInf]
  obtain ⟨s, hs, hsub⟩ := h.exists_mem
  exact le_iSup₂_of_le s hs (le_iInf₂ hsub)

/-- **`liminf` 与最终上界**（`ℕ` 序号、`atTop`）：若 `u` 最终 `≤ c`，则 `liminf u ≤ c`。 -/
theorem ext_liminf_le_const_of_eventually_le {u : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ᶠ m in atTop, u m ≤ c) : liminf u atTop ≤ c := by
  rw [liminf_eq_iSup_iInf]
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine iSup₂_le fun s hs => ?_
  obtain ⟨M, hM⟩ := eventually_atTop.1 hs
  have hmem : max N M ∈ s := hM (max N M) (le_max_right _ _)
  exact (iInf₂_le (max N M) hmem).trans (hN (max N M) (le_max_left _ _))

/-- **`liminf` 的单调性**：逐点 `a ≤ b` 时 `liminf a ≤ liminf b`。 -/
theorem ext_liminf_le_liminf {α : Type*} {f : Filter α} {a b : α → ℝ≥0∞}
    (h : ∀ x, a x ≤ b x) : liminf a f ≤ liminf b f := by
  rw [liminf_eq_iSup_iInf, liminf_eq_iSup_iInf]
  refine iSup₂_le fun s hs => ?_
  refine le_iSup₂_of_le s hs ?_
  refine le_iInf₂ fun x hx => ?_
  exact ((iInf_le (fun y => ⨅ _ : y ∈ s, a y) x).trans
    (iInf_le (fun _ : x ∈ s => a x) hx)).trans (h x)

/-- **`L^p` 半范数在 `L^p` 极限下的下半连续性**（`ℝ≥0∞` 值）：
若 `‖f m - g‖_{L^p} → 0`，则 `‖g‖_{L^p} ≤ liminf_m ‖f m‖_{L^p}`。

极限范数为 `⊤` 时结论平凡（右端 `≤ ⊤`），故不需要任何有限性假设。 -/
theorem ext_eLpNorm_le_liminf {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) {f : ℕ → α → ℝ} {g : α → ℝ}
    (h : Tendsto (fun m => eLpNorm (fun x => f m x - g x) p μ) atTop (𝓝 0)) :
    eLpNorm g p μ ≤ liminf (fun m => eLpNorm (f m) p μ) atTop := by
  classical
  have hchain : ∀ m : ℕ, eLpNorm g p μ ≤ eLpNorm (fun x => f m x - g x) p μ
      + eLpNorm (f m) p μ := by
    intro m
    have hfun : g = fun x => (g x - f m x) + f m x := by
      funext x
      ring
    calc eLpNorm g p μ = eLpNorm (fun x => (g x - f m x) + f m x) p μ := by
          exact congrArg (fun h => eLpNorm h p μ) hfun
      _ ≤ eLpNorm (fun x => g x - f m x) p μ + eLpNorm (f m) p μ := eLpNorm_add_le hp1
      _ = eLpNorm (fun x => f m x - g x) p μ + eLpNorm (f m) p μ := by
          rw [ext_eLpNorm_sub_comm]
  refine le_of_forall_lt (fun c' hc' => ?_)
  obtain ⟨c'', hc'c'', hc''g⟩ := exists_between hc'
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hc''g
  have hlt : ∀ᶠ m : ℕ in atTop, eLpNorm (fun x => f m x - g x) p μ < (r : ℝ≥0∞) := by
    have hr' : (0 : ℝ≥0∞) < (r : ℝ≥0∞) := by exact_mod_cast hr0
    exact (tendsto_order.1 h).2 _ hr'
  refine lt_of_lt_of_le hc'c'' (ext_le_liminf_of_eventually_le ?_)
  filter_upwards [hlt] with m hm
  by_cases ha : eLpNorm (f m) p μ = ⊤
  · rw [ha]
    exact le_top
  · have h1 : c'' + (r : ℝ≥0∞) < eLpNorm (fun x => f m x - g x) p μ
        + eLpNorm (f m) p μ := hr.trans_le (hchain m)
    have h2 : eLpNorm (fun x => f m x - g x) p μ + eLpNorm (f m) p μ
        < (r : ℝ≥0∞) + eLpNorm (f m) p μ := by
      rw [add_comm (eLpNorm (fun x => f m x - g x) p μ), add_comm (r : ℝ≥0∞)]
      exact (ENNReal.add_lt_add_iff_left ha).2 hm
    have h4 : c'' + (r : ℝ≥0∞) < eLpNorm (f m) p μ + (r : ℝ≥0∞) := by
      refine lt_of_lt_of_le (h1.trans h2) (le_of_eq ?_)
      exact add_comm _ _
    exact (ENNReal.add_lt_add_iff_right (ENNReal.coe_ne_top)).1 h4 |>.le

/-- **`L^p` 极限的范数上界（定量版）**：若 `∀ m, ‖f m‖ ≤ b m`、`b m → b`，
且 `f m → g` 于 `L^p`，则 `‖g‖ ≤ b`。 -/
theorem ext_eLpNorm_le_of_tendsto_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {f : ℕ → α → ℝ} {g : α → ℝ} {b : ℕ → ℝ≥0∞} {B : ℝ≥0∞}
    (hb : ∀ m, eLpNorm (f m) p μ ≤ b m) (hbt : Tendsto b atTop (𝓝 B))
    (h : Tendsto (fun m => eLpNorm (fun x => f m x - g x) p μ) atTop (𝓝 0)) :
    eLpNorm g p μ ≤ B := by
  rcases eq_or_ne B ⊤ with rfl | hB
  · exact le_top
  refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
  have hex : ∃ ε' : NNReal, 0 < ε' ∧ ε' + ε' = ε := by
    refine ⟨ε / 2, ?_, ?_⟩
    · positivity
    · ring
  obtain ⟨ε', hε'0, hε'sum⟩ := hex
  have hε'' : (0 : ℝ≥0∞) < (ε' : ℝ≥0∞) := by exact_mod_cast hε'0
  have hb' : ∀ᶠ m : ℕ in atTop, b m ≤ B + (ε' : ℝ≥0∞) := by
    have hlt : ∀ᶠ m : ℕ in atTop, b m < B + (ε' : ℝ≥0∞) :=
      (tendsto_order.1 hbt).2 _ (ENNReal.lt_add_right hB hε''.ne')
    exact hlt.mono fun m hm => hm.le
  have hsmall : ∀ᶠ m : ℕ in atTop, eLpNorm (fun x => f m x - g x) p μ < (ε' : ℝ≥0∞) :=
    (tendsto_order.1 h).2 _ hε''
  obtain ⟨m, hm1, hm2⟩ := (hb'.and hsmall).exists
  have hchain : eLpNorm g p μ ≤ eLpNorm (fun x => f m x - g x) p μ + eLpNorm (f m) p μ := by
    have hfun : g = fun x => -((f m - g) x) + f m x := by
      funext x
      simp only [Pi.sub_apply]
      ring
    calc eLpNorm g p μ = eLpNorm (fun x => -((f m - g) x) + f m x) p μ := by
          exact congrArg (fun h => eLpNorm h p μ) hfun
      _ ≤ eLpNorm (fun x => -((f m - g) x)) p μ + eLpNorm (f m) p μ := eLpNorm_add_le hp1
      _ = eLpNorm (fun x => f m x - g x) p μ + eLpNorm (f m) p μ := by
          rw [show (fun x => -((f m - g) x)) = -fun x => f m x - g x from rfl, eLpNorm_neg]
  calc eLpNorm g p μ ≤ eLpNorm (fun x => f m x - g x) p μ + eLpNorm (f m) p μ := hchain
    _ ≤ (ε' : ℝ≥0∞) + (B + (ε' : ℝ≥0∞)) := add_le_add hm2.le ((hb m).trans hm1)
    _ = B + ((ε' : ℝ≥0∞) + (ε' : ℝ≥0∞)) := by
          rw [← add_assoc, add_comm (ε' : ℝ≥0∞) B, add_assoc]
    _ = B + (ε : ℝ≥0∞) := by rw [← ENNReal.coe_add, hε'sum]

/-- 实数辅助：`K ≥ 0`、`ε > 0` 时存在 `N` 使 `K·(2/(N+1)) < ε`。 -/
theorem ext_exists_nat_mul_two_div_lt {K : ℝ} (hK : 0 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, K * (2 / ((N : ℝ) + 1)) < ε := by
  rcases eq_or_lt_of_le hK with h0 | hpos
  · refine ⟨0, ?_⟩
    rw [← h0]
    simpa using hε
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 * K / ε)
    refine ⟨N, ?_⟩
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 : K * (2 / ((N : ℝ) + 1)) = 2 * K / ((N : ℝ) + 1) := by ring
    rw [h1, div_lt_iff₀ hN1]
    rw [div_lt_iff₀ hε] at hN
    nlinarith

/-- `ℝ≥0∞` 的结合律打包：`a * (b * (c * d)) = (a * (b * c)) * d`。 -/
theorem ext_mul_four_assoc (a b c d : ℝ≥0∞) : a * (b * (c * d)) = (a * (b * c)) * d := by
  rw [mul_assoc, mul_assoc]

/-! ## 2. 局部载体上的复合估计（`proposition:ch05-复合Wkp` Step 5–6） -/

/-- `C^k`（于开集 `Ω`）、各阶在 `L^p(Ω)` 中的函数的**射流**：`jet is := iterDeriv W is`。

（`|is| > k` 的阶取经典迭代导数的垃圾值，结构里不需要它们。） -/
noncomputable def extJetOfContDiffOn {k : ℕ} {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiffOn ℝ (k : ℕ∞) W Ω)
    (hmem : ∀ (α : MultiIndex n), α.length ≤ k →
      MemLp (iterDeriv W α) p (volume.restrict Ω)) :
    ExtWkpJet p k Ω W where
  jet := fun is => iterDeriv W is
  nil := iterDeriv_nil W
  memLp := fun is his => hmem is his
  step := fun is i his =>
    ext_hasWeakDerivOn_iterDeriv_of_contDiffOn hΩ hcd
      (by simp only [List.length_cons] at his; omega) i

/-- `extJetOfContDiffOn` 的 `jet` 就是经典迭代导数。 -/
theorem extJetOfContDiffOn_jet {k : ℕ} {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiffOn ℝ (k : ℕ∞) W Ω)
    (hmem : ∀ (α : MultiIndex n), α.length ≤ k →
      MemLp (iterDeriv W α) p (volume.restrict Ω)) (is : MultiIndex n) :
    (extJetOfContDiffOn (p := p) hΩ hcd hmem).jet is = iterDeriv W is := rfl

set_option maxHeartbeats 8000000 in
theorem ext_exists_comp_loc_le_k [NeZero n] {k : ℕ}
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Θ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Θ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p k U u)
    (hTU : Θ.target ⊆ U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => Θ y l) γ x| ≤ M) :
    ∃ hcomp : extMemWkpOnLoc p k Θ.source (fun x => u (Θ x)),
      wkpENormLoc p k Θ.source (fun x => u (Θ x)) hcomp
        ≤ ENNReal.ofReal (extCompConstK n k M) * (C ^ (1 / p.toReal) * wkpENormLoc p k U u hu) := by
  classical
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  have hCp : C ^ (1 / p.toReal) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / p.toReal) hCtop).ne
  have hdet := ext_hasFDerivAt_symm_of_contDiffOn Θ hΘsymm
  have hqmp := ext_quasiMeasurePreserving_chart Θ hdet
  set Mk : ℝ := ∑ j ∈ Finset.range (k + 1), M ^ j with hMkdef
  set Nv : ℝ := ((listsUpTo (n := n) k).card : ℝ) with hNvdef
  -- ═══ Step 5 前置：定向密度序列 ═══
  obtain ⟨v, hvcd, hvc, hconv, hnorm⟩ := ext_exists_density_seq_norm hUo hUb hC1 hp1 hp hu
  set W : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m x => v m (Θ x) with hWdef
  have hvt : ∀ m, ContDiffOn ℝ (k : ℕ∞) (v m) Θ.target := fun m =>
    (contDiffOn_univ (𝕜 := ℝ) (f := v m)).2 (hvcd m) |>.mono (Set.subset_univ _) |>.of_le (by simp)
  have hWcd : ∀ m, ContDiffOn ℝ (k : ℕ∞) (W m) Θ.source := fun m =>
    (hvt m).comp hΘ (fun x hx => Θ.map_source hx)
  -- 逐点的 Faà di Bruno
  have hWform : ∀ (m : ℕ) (is : MultiIndex n), is.length ≤ k → ∀ y ∈ Θ.source,
      iterDeriv (W m) is y = compWkpJet (fun β => iterDeriv (v m) β) (⇑Θ) is y := by
    intro m is his y hy
    have h := ext_iterDeriv_comp_eq_sum Θ.open_source Θ.open_target hΘ (hvt m)
      (fun x hx => Θ.map_source hx) is his y hy
    rw [h]
    simp only [compWkpJet, CompTermK.eval, weakEval]
  have hmemT : ∀ (m : ℕ) (β : MultiIndex n), β.length ≤ k →
      MemLp (fun x => iterDeriv (v m) β x) p (volume.restrict Θ.target) := by
    intro m β _
    have hcont : Continuous (fun x => iterDeriv (v m) β x) :=
      (contDiff_iterDeriv (hvcd m) β).continuous
    have hsupp : HasCompactSupport (fun x => iterDeriv (v m) β x) :=
      hasCompactSupport_iterDeriv (hvc m) β
    obtain ⟨B, hB⟩ := hsupp.exists_bound_of_continuous hcont
    exact (memLp_of_bounded_of_hasCompactSupport (le_trans (norm_nonneg _) (hB 0))
      hcont.aestronglyMeasurable hB hsupp).mono_measure Measure.restrict_le_self
  set S : ℕ → ℝ≥0∞ := fun m => ∑ β ∈ listsUpTo (n := n) k,
    eLpNorm (fun x => iterDeriv (v m) β x) p (volume.restrict Θ.target) with hSdef
  have hSle : ∀ m, S m ≤ wkpENormLoc p k U u hu + ENNReal.ofReal (Nv / ((m : ℝ) + 1)) := by
    intro m
    obtain ⟨hvm, hvmle⟩ := hnorm m
    have h1 : S m ≤ ∑ β ∈ listsUpTo (n := n) k,
        eLpNorm (fun x => iterDeriv (v m) β x) p (volume.restrict U) := by
      simp only [hSdef]
      exact Finset.sum_le_sum (fun β _ => eLpNorm_mono_measure _ (Measure.restrict_mono hTU le_rfl))
    have h2 : (∑ β ∈ listsUpTo (n := n) k,
        eLpNorm (fun x => iterDeriv (v m) β x) p (volume.restrict U))
        = wkpENormLoc p k U (v m) hvm :=
      (ext_wkpENormLoc_smooth_le hp1 hUo hvm (hvcd m) (hvc m)).symm
    rw [h2] at h1
    exact h1.trans hvmle
  have hS_lt : ∀ m, S m < ⊤ := by
    intro m
    have hu_lt : wkpENormLoc p k U u hu < ⊤ := wkpENormLocJet_lt_top _
    refine lt_of_le_of_lt (hSle m) ?_
    rw [ENNReal.add_lt_top]
    exact ⟨hu_lt, ENNReal.ofReal_lt_top⟩
  -- ═══ Step 3–4 的逐分量 `L^p` 估计 ═══
  have hcomp_est : ∀ (m : ℕ) (α : MultiIndex n), α.length ≤ k →
      eLpNorm (iterDeriv (W m) α) p (volume.restrict Θ.source)
        ≤ ((CompTermK.iterTerm α).length : ℝ≥0∞)
            * (ENNReal.ofReal Mk * (C ^ (1 / p.toReal) * S m)) := by
    intro m α hα
    have hae : (fun y => iterDeriv (W m) α y) =ᵐ[volume.restrict Θ.source]
        (fun y => compWkpJet (fun β => iterDeriv (v m) β) (⇑Θ) α y) :=
      (ae_restrict_iff' Θ.open_source.measurableSet).2
        (Filter.Eventually.of_forall fun y hy => hWform m α hα y hy)
    rw [eLpNorm_congr_ae hae]
    exact ext_eLpNorm_compWkpJet_le_ck Θ hΘ hqmp hdet hC hCtop hp1 hp0 hp (hmemT m)
      hM0 hM hα
  have hWmemLp : ∀ (m : ℕ) (α : MultiIndex n), α.length ≤ k →
      MemLp (iterDeriv (W m) α) p (volume.restrict Θ.source) := by
    intro m α hα
    refine lt_of_le_of_lt (hcomp_est m α hα) ?_
    have hlen_top : ((CompTermK.iterTerm α).length : ℝ≥0∞) < ⊤ := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_lt_top
    refine ENNReal.mul_lt_top hlen_top ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCtop) (hS_lt m))
  -- ═══ `W m` 的射流（用顶层定义 `extJetOfContDiffOn`，投影可归约）═══
  have hW : ∀ m, extMemWkpOnLoc p k Θ.source (W m) := fun m =>
    (extJetOfContDiffOn Θ.open_source (hWcd m) (fun α hα => hWmemLp m α hα)).extMemWkpOnLoc
  have hjet_eq : ∀ (m : ℕ) (is : MultiIndex n), is.length ≤ k →
      (extWkpJetOf (hW m)).jet is =ᵐ[volume.restrict Θ.source] iterDeriv (W m) is := by
    intro m is his
    refine (ExtWkpJet.eq_jet Θ.open_source hp1 (extWkpJetOf (hW m))
      (extJetOfContDiffOn Θ.open_source (hWcd m) (fun α hα => hWmemLp m α hα)) is his).trans ?_
    exact Filter.EventuallyEq.rfl
  -- ═══ Step 5：射流 Cauchy ═══
  have hcauchy : ∀ (is : MultiIndex n), is.length ≤ k → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ m : ℕ, N ≤ m → ∀ l : ℕ, N ≤ l →
        eLpNorm (fun x => (extWkpJetOf (hW m)).jet is x -
          (extWkpJetOf (hW l)).jet is x) p (volume.restrict Θ.source) < ENNReal.ofReal ε := by
    intro is his ε hε
    set Kis : ℝ := ((CompTermK.iterTerm is).length : ℝ) * (Mk * (C.toReal) ^ (1 / p.toReal))
      with hKisdef
    have hKis0 : 0 ≤ Kis :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
        (Finset.sum_nonneg (fun j _ => pow_nonneg hM0 j))
        (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    have hdiff : ∀ m l : ℕ, (fun y => iterDeriv (W m) is y - iterDeriv (W l) is y)
        =ᵐ[volume.restrict Θ.source]
        (fun y => compWkpJet (fun β z => iterDeriv (v m) β z - iterDeriv (v l) β z)
          (⇑Θ) is y) := by
      intro m l
      refine (ae_restrict_iff' Θ.open_source.measurableSet).2
        (Filter.Eventually.of_forall fun y hy => ?_)
      show iterDeriv (W m) is y - iterDeriv (W l) is y
        = compWkpJet (fun β z => iterDeriv (v m) β z - iterDeriv (v l) β z) (⇑Θ) is y
      rw [hWform m is his y hy, hWform l is his y hy]
      exact congrFun (ext_compWkpJet_sub (fun β z => iterDeriv (v m) β z)
        (fun β z => iterDeriv (v l) β z) (⇑Θ) is) y
    have hcoef : ((CompTermK.iterTerm is).length : ℝ≥0∞) *
        (ENNReal.ofReal Mk * C ^ (1 / p.toReal)) = ENNReal.ofReal Kis := by
      have hpow : C ^ (1 / p.toReal) = ENNReal.ofReal (C.toReal ^ (1 / p.toReal)) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hCtop]
        exact ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)
      have hMk0 : (0 : ℝ) ≤ Mk := Finset.sum_nonneg (fun j _ => pow_nonneg hM0 j)
      have hcr : (0 : ℝ) ≤ C.toReal ^ (1 / p.toReal) := Real.rpow_nonneg ENNReal.toReal_nonneg _
      calc ((CompTermK.iterTerm is).length : ℝ≥0∞) *
            (ENNReal.ofReal Mk * C ^ (1 / p.toReal))
          = ENNReal.ofReal (((CompTermK.iterTerm is).length : ℝ)) *
              (ENNReal.ofReal Mk * ENNReal.ofReal (C.toReal ^ (1 / p.toReal))) := by
            rw [hpow, ENNReal.ofReal_natCast]
        _ = ENNReal.ofReal (((CompTermK.iterTerm is).length : ℝ) * (Mk * (C.toReal) ^ (1 / p.toReal))) := by
            rw [← ENNReal.ofReal_mul hMk0, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ = ENNReal.ofReal Kis := by rw [hKisdef]
    have hdiff_est : ∀ m l : ℕ,
        eLpNorm (fun y => iterDeriv (W m) is y - iterDeriv (W l) is y) p
          (volume.restrict Θ.source)
        ≤ ENNReal.ofReal (Kis * (Nv * (1 / ((m : ℝ) + 1) + 1 / ((l : ℝ) + 1)))) := by
      intro m l
      rw [eLpNorm_congr_ae (hdiff m l)]
      have h1 := ext_eLpNorm_compWkpJet_le_ck Θ hΘ hqmp hdet hC hCtop hp1 hp0 hp
        (g := fun β z => iterDeriv (v m) β z - iterDeriv (v l) β z)
        (fun β hβ => (hmemT m β hβ).sub (hmemT l β hβ)) hM0 hM his
      refine h1.trans ?_
      have hSdiff : (∑ β ∈ listsUpTo (n := n) k,
          eLpNorm (fun z => iterDeriv (v m) β z - iterDeriv (v l) β z) p
            (volume.restrict Θ.target))
          ≤ ENNReal.ofReal (Nv * (1 / ((m : ℝ) + 1) + 1 / ((l : ℝ) + 1))) := by
        have hterm : ∀ β ∈ listsUpTo (n := n) k,
            eLpNorm (fun z => iterDeriv (v m) β z - iterDeriv (v l) β z) p
              (volume.restrict Θ.target)
            ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) +
              ENNReal.ofReal (1 / ((l : ℝ) + 1)) := by
          intro β hβ
          have hβk : β.length ≤ k := mem_listsUpTo.mp hβ
          have hsplit : (fun z => iterDeriv (v m) β z - iterDeriv (v l) β z)
              = fun z => (iterDeriv (v m) β z - (extWkpJetOf hu).jet β z)
                  + ((extWkpJetOf hu).jet β z - iterDeriv (v l) β z) := by
            funext z; ring
          rw [hsplit]
          refine (eLpNorm_add_le hp1).trans (add_le_add ?_ ?_)
          · show eLpNorm (fun z => iterDeriv (v m) β z - (extWkpJetOf hu).jet β z) p
                (volume.restrict Θ.target) ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1))
            exact (eLpNorm_mono_measure _
              (Measure.restrict_mono hTU le_rfl)).trans (hconv m β hβk).le
          · show eLpNorm (fun z => (extWkpJetOf hu).jet β z - iterDeriv (v l) β z) p
                (volume.restrict Θ.target) ≤ ENNReal.ofReal (1 / ((l : ℝ) + 1))
            refine (eLpNorm_mono_measure _ (Measure.restrict_mono hTU le_rfl)).trans ?_
            rw [ext_eLpNorm_sub_comm]
            exact (hconv l β hβk).le
        refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
        rw [Finset.sum_const, nsmul_eq_mul, hNvdef, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      calc ((CompTermK.iterTerm is).length : ℝ≥0∞) * (ENNReal.ofReal Mk *
              (C ^ (1 / p.toReal) * _))
          = (((CompTermK.iterTerm is).length : ℝ≥0∞) *
              (ENNReal.ofReal Mk * C ^ (1 / p.toReal))) * _ := by rw [mul_assoc, mul_assoc]
        _ ≤ ENNReal.ofReal Kis * ENNReal.ofReal
              (Nv * (1 / ((m : ℝ) + 1) + 1 / ((l : ℝ) + 1))) := by
            rw [hcoef]
            exact mul_le_mul' le_rfl hSdiff
        _ = ENNReal.ofReal (Kis * (Nv * (1 / ((m : ℝ) + 1) + 1 / ((l : ℝ) + 1)))) := by
            rw [ENNReal.ofReal_mul hKis0]
    obtain ⟨N, hN⟩ := ext_exists_nat_mul_two_div_lt (K := Kis * Nv)
      (mul_nonneg hKis0 (Nat.cast_nonneg _)) hε
    refine ⟨N, fun m hm l hl => ?_⟩
    have heq : eLpNorm (fun x => (extWkpJetOf (hW m)).jet is x -
          (extWkpJetOf (hW l)).jet is x) p (volume.restrict Θ.source)
        = eLpNorm (fun x => iterDeriv (W m) is x - iterDeriv (W l) is x) p
            (volume.restrict Θ.source) :=
      eLpNorm_congr_ae ((hjet_eq m is his).sub (hjet_eq l is his))
    rw [heq]
    refine lt_of_le_of_lt (hdiff_est m l) ?_
    refine (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hε)).2 ?_
    have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hl1 : 1 / ((l : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h : (N : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      linarith
    have h1 : Kis * (Nv * (1 / ((m : ℝ) + 1) + 1 / ((l : ℝ) + 1)))
        ≤ Kis * Nv * (2 / ((N : ℝ) + 1)) := by
      have h2 : 1 / ((m : ℝ) + 1) + 1 / ((l : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) := by
        have h3 : 2 / ((N : ℝ) + 1) = 2 * (1 / ((N : ℝ) + 1)) := by
          rw [mul_one_div]
        rw [h3]
        linarith
      calc Kis * (Nv * (1 / ((m : ℝ) + 1) + 1 / ((l : ℝ) + 1)))
          ≤ Kis * (Nv * (2 / ((N : ℝ) + 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ hKis0
            exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ = Kis * Nv * (2 / ((N : ℝ) + 1)) := by ring
    exact lt_of_le_of_lt h1 hN
  -- ═══ 完备性 ═══
  obtain ⟨Ulim, J, -, hUlim, hJ⟩ :=
    extMemWkpOnLoc.exists_tendsto_of_cauchy hp1 Θ.open_source hW hcauchy
  -- ═══ Step 6：`Ulim = u∘Θ` a.e. ═══
  have huLp : MemLp u p (volume.restrict Θ.target) := by
    have h := (extWkpJetOf hu).memLp ([] : MultiIndex n) (Nat.zero_le k)
    rw [(extWkpJetOf hu).nil] at h
    exact h.mono_measure (Measure.restrict_mono hTU le_rfl)
  have hW_tend : Tendsto (fun m => eLpNorm (fun x => W m x - u (Θ x)) p
      (volume.restrict Θ.source)) atTop (𝓝 0) := by
    have hbound : ∀ m, eLpNorm (fun x => W m x - u (Θ x)) p (volume.restrict Θ.source)
        ≤ C ^ (1 / p.toReal) * ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
      intro m
      have hF : AEStronglyMeasurable (fun y => v m y - u y) (volume.restrict Θ.target) :=
        (hvcd m).continuous.aestronglyMeasurable.sub huLp.aestronglyMeasurable
      refine (ext_eLpNorm_comp_le Θ hqmp hdet hC hCtop hp0 hp hF).trans ?_
      refine mul_le_mul' le_rfl ?_
      refine (eLpNorm_mono_measure _ (Measure.restrict_mono hTU le_rfl)).trans ?_
      have h3 : eLpNorm (fun y => v m y - u y) p (volume.restrict U)
          = eLpNorm (fun y => iterDeriv (v m) [] y - (extWkpJetOf hu).jet [] y) p
              (volume.restrict U) := by
        rw [iterDeriv_nil, (extWkpJetOf hu).nil]
      rw [h3]
      exact (hconv m [] (Nat.zero_le k)).le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun m => bot_le) hbound
    have h1 : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop
          (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using h2
    have h3 := (ENNReal.continuous_const_mul hCp).tendsto 0 |>.comp h1
    simpa only [Function.comp_def, mul_zero] using h3
  have hUneq : Ulim =ᵐ[volume.restrict Θ.source] (fun x => u (Θ x)) := by
    have hzero : eLpNorm (fun x => Ulim x - u (Θ x)) p (volume.restrict Θ.source) = 0 := by
      rw [← nonpos_iff_eq_zero]
      refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
      have hex : ∃ ε' : NNReal, 0 < ε' ∧ ε' + ε' = ε := by
        refine ⟨ε / 2, ?_, ?_⟩
        · positivity
        · ring
      obtain ⟨ε', hε'0, hε'sum⟩ := hex
      have hε'' : (0 : ℝ≥0∞) < (ε' : ℝ≥0∞) := by exact_mod_cast hε'0
      have h1 : ∀ᶠ m : ℕ in atTop, eLpNorm (fun x => Ulim x - W m x) p
          (volume.restrict Θ.source) < (ε' : ℝ≥0∞) := by
        have h : Tendsto (fun m => eLpNorm (fun x => (extWkpJetOf (hW m)).jet [] x -
            J.jet [] x) p (volume.restrict Θ.source)) atTop (𝓝 0) := hJ [] (Nat.zero_le k)
        have h' : Tendsto (fun m => eLpNorm (fun x => Ulim x - W m x) p
            (volume.restrict Θ.source)) atTop (𝓝 0) := by
          refine Tendsto.congr' ?_ h
          filter_upwards with m
          have hnil : (extWkpJetOf (hW m)).jet [] = W m := (extWkpJetOf (hW m)).nil
          have hJnil : J.jet [] = Ulim := J.nil
          rw [hnil, hJnil, ext_eLpNorm_sub_comm]
        exact (tendsto_order.1 h').2 _ hε''
      have h2 : ∀ᶠ m : ℕ in atTop, eLpNorm (fun x => W m x - u (Θ x)) p
          (volume.restrict Θ.source) < (ε' : ℝ≥0∞) :=
        (tendsto_order.1 hW_tend).2 _ hε''
      obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
      have htri : eLpNorm (fun x => Ulim x - u (Θ x)) p (volume.restrict Θ.source)
          ≤ eLpNorm (fun x => Ulim x - W m x) p (volume.restrict Θ.source)
            + eLpNorm (fun x => W m x - u (Θ x)) p (volume.restrict Θ.source) := by
        have hsplit : (fun x => Ulim x - u (Θ x))
            = fun x => (Ulim x - W m x) + (W m x - u (Θ x)) := by
          funext x; ring
        rw [hsplit]
        exact eLpNorm_add_le hp1
      calc eLpNorm (fun x => Ulim x - u (Θ x)) p (volume.restrict Θ.source)
          ≤ _ := htri
        _ ≤ (ε' : ℝ≥0∞) + (ε' : ℝ≥0∞) := add_le_add hm1.le hm2.le
        _ = 0 + (ε : ℝ≥0∞) := by rw [← ENNReal.coe_add, hε'sum, zero_add]
    have h := (eLpNorm_eq_zero_iff hp0).mp hzero
    filter_upwards [h] with x hx
    exact sub_eq_zero.mp hx
  have hcomp : extMemWkpOnLoc p k Θ.source (fun x => u (Θ x)) :=
    extMemWkpOnLoc_congr Θ.open_source hp1 hUneq hUlim
  refine ⟨hcomp, ?_⟩
  rw [ext_wkpENormLoc_congr_ae Θ.open_source hp1 hUneq hUlim hcomp]
  -- ═══ 范数界 ═══
  set X : ℝ≥0∞ := wkpENormLoc p k U u hu with hXdef
  have hjet_lim : ∀ (is : MultiIndex n), is.length ≤ k →
      eLpNorm (J.jet is) p (volume.restrict Θ.source) ≤
        ((CompTermK.iterTerm is).length : ℝ≥0∞) *
          (ENNReal.ofReal Mk * (C ^ (1 / p.toReal) * X)) := by
    intro is his
    set A : ℝ≥0∞ := ((CompTermK.iterTerm is).length : ℝ≥0∞) *
      (ENNReal.ofReal Mk * C ^ (1 / p.toReal)) with hAdef
    have hAtop : A ≠ ⊤ := by
      rw [hAdef]
      have h2 : ((CompTermK.iterTerm is).length : ℝ≥0∞) ≠ ⊤ := by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_ne_top
      exact ENNReal.mul_ne_top h2 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCp)
    have htend : Tendsto (fun m => eLpNorm (fun x => iterDeriv (W m) is x - J.jet is x) p
        (volume.restrict Θ.source)) atTop (𝓝 0) := by
      refine Tendsto.congr' ?_ (hJ is his)
      filter_upwards with m
      exact eLpNorm_congr_ae ((hjet_eq m is his).sub Filter.EventuallyEq.rfl)
    refine (ext_eLpNorm_le_liminf hp1 htend).trans ?_
    -- 逐 `m` 上界 `b m ≤ A·(X + N/(m+1))`；先比 `liminf`
    have hb : ∀ m, ((CompTermK.iterTerm is).length : ℝ≥0∞) *
          (ENNReal.ofReal Mk * (C ^ (1 / p.toReal) * S m))
        ≤ A * (X + ENNReal.ofReal (Nv / ((m : ℝ) + 1))) := by
      intro m
      have h1 : C ^ (1 / p.toReal) * S m
          ≤ C ^ (1 / p.toReal) * (X + ENNReal.ofReal (Nv / ((m : ℝ) + 1))) := by
        rw [hXdef]
        exact mul_le_mul' le_rfl (hSle m)
      calc ((CompTermK.iterTerm is).length : ℝ≥0∞) *
            (ENNReal.ofReal Mk * (C ^ (1 / p.toReal) * S m))
          ≤ ((CompTermK.iterTerm is).length : ℝ≥0∞) *
              (ENNReal.ofReal Mk * (C ^ (1 / p.toReal) *
                (X + ENNReal.ofReal (Nv / ((m : ℝ) + 1))))) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl h1)
        _ = A * (X + ENNReal.ofReal (Nv / ((m : ℝ) + 1))) := by
            rw [hAdef]
            exact ext_mul_four_assoc _ _ _ _
    -- `liminf b ≤ A * X`
    have hmain : liminf (fun m => ((CompTermK.iterTerm is).length : ℝ≥0∞) *
          (ENNReal.ofReal Mk * (C ^ (1 / p.toReal) * S m))) atTop ≤ A * X := by
      rcases eq_or_ne (A * X) ⊤ with hAX | hAX
      · rw [hAX]
        exact le_top
      · refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
        obtain ⟨M, hM⟩ := ext_exists_nat_mul_two_div_lt
          (K := A.toReal * Nv) (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) hε
        have hΔ : ∀ m : ℕ, M ≤ m →
            A * ENNReal.ofReal (Nv / ((m : ℝ) + 1)) < (ε : ℝ≥0∞) := by
          intro m hm
          have h1 : A * ENNReal.ofReal (Nv / ((m : ℝ) + 1))
              = ENNReal.ofReal (A.toReal * (Nv / ((m : ℝ) + 1))) := by
            conv_lhs => rw [← ENNReal.ofReal_toReal hAtop]
            rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          rw [h1]
          rw [show ((ε : ℝ≥0∞)) = ENNReal.ofReal ((ε : NNReal) : ℝ) from
            (ENNReal.ofReal_coe_nnreal).symm]
          rw [ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hε)]
          have hden : (1 : ℝ) / ((m : ℝ) + 1) ≤ 2 / ((M : ℝ) + 1) := by
            have hle : (M : ℝ) + 1 ≤ (m : ℝ) + 1 := by
              have h : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              linarith
            have h0 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
            have h3 := one_div_le_one_div_of_le h0 hle
            have h4 : (1 : ℝ) / ((M : ℝ) + 1) ≤ 2 / ((M : ℝ) + 1) :=
              div_le_div_of_nonneg_right (by norm_num) h0.le
            linarith
          calc A.toReal * (Nv / ((m : ℝ) + 1))
              = (A.toReal * Nv) * (1 / ((m : ℝ) + 1)) := by ring
            _ ≤ (A.toReal * Nv) * (2 / ((M : ℝ) + 1)) := by
                refine mul_le_mul_of_nonneg_left hden
                  (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
            _ < ε := hM
        refine (ext_liminf_le_const_of_eventually_le ?_).trans (le_refl _)
        filter_upwards [eventually_ge_atTop M] with m hm
        refine (hb m).trans ?_
        rw [mul_add]
        exact add_le_add le_rfl (hΔ m hm).le
    refine (ext_liminf_le_liminf (fun m => hcomp_est m is his)).trans ?_
    refine hmain.trans (le_of_eq ?_)
    rw [hAdef]
    exact (ext_mul_four_assoc _ _ _ _).symm
  -- ═══ 打包 ═══
  have hfinal : wkpENormLoc p k Θ.source Ulim hUlim
      ≤ ENNReal.ofReal (extCompConstK n k M) * (C ^ (1 / p.toReal) * X) := by
    rw [wkpENormLoc_eq_jet Θ.open_source hp1 hUlim J]
    calc ∑ is ∈ listsUpTo (n := n) k, eLpNorm (J.jet is) p (volume.restrict Θ.source)
        ≤ ∑ is ∈ listsUpTo (n := n) k, ((CompTermK.iterTerm is).length : ℝ≥0∞) *
            (ENNReal.ofReal Mk * (C ^ (1 / p.toReal) * X)) :=
          Finset.sum_le_sum (fun is his => hjet_lim is (mem_listsUpTo.mp his))
      _ = (∑ is ∈ listsUpTo (n := n) k, ((CompTermK.iterTerm is).length : ℝ≥0∞)) *
            (ENNReal.ofReal Mk * (C ^ (1 / p.toReal) * X)) := by rw [Finset.sum_mul]
      _ = ENNReal.ofReal (extCompConstK n k M) * (C ^ (1 / p.toReal) * X) := by
          have hN : (∑ is ∈ listsUpTo (n := n) k, ((CompTermK.iterTerm is).length : ℝ≥0∞))
              = ENNReal.ofReal ((∑ is ∈ listsUpTo (n := n) k,
                  (CompTermK.iterTerm is).length : ℕ) : ℝ) := by
            rw [ENNReal.ofReal_natCast, Nat.cast_sum]
          have hMkC : ENNReal.ofReal (extCompConstK n k M)
              = ENNReal.ofReal ((∑ is ∈ listsUpTo (n := n) k,
                  (CompTermK.iterTerm is).length : ℕ) : ℝ) * ENNReal.ofReal Mk := by
            simp only [extCompConstK, hMkdef]
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          rw [hN, hMkC, ← mul_assoc]
  rw [hXdef] at hfinal
  exact hfinal

/-! ## 3. 状态与剩余工作

### 3.1 已交付（本文件）

* **§1** `ext_eLpNorm_le_liminf`：`‖·‖_{L^p}` 在 `L^p` 极限下的下半连续性
  `‖g‖ ≤ liminf ‖f m‖`（`ℝ≥0∞` 值；`‖g‖ = ⊤` 时平凡，`b = ⊤` 时定量版平凡）；
  定量版 `ext_eLpNorm_le_of_tendsto_le`（`∀ m, ‖f m‖ ≤ b m`、`b m → b` ⟹ `‖g‖ ≤ b`）。
* **§2** `ext_exists_comp_loc_le_k`：**`proposition:ch05-复合Wkp` 的局部载体形式**
  （Step 5–6 取极限）：

      u ∈ W^{k,p}(U)（`extMemWkpOnLoc`）、Θ.target ⊆ U
        ⟹ u∘Θ ∈ W^{k,p}(Θ.source)，‖u∘Θ‖ ≤ (#项数)·(1+M+⋯+M^k)·C_det^{1/p}·‖u‖_{W^{k,p}(U)}

  证明按笔记 Step 5–6：定向密度序列（`ext_exists_density_seq_norm`，射流收敛 +
  范数跟踪）→ 逐分量 `L^p` 估计（Step 3–4，`S04k` 的 `ext_eLpNorm_compWkpJet_le_ck`）
  → 射流 Cauchy → `WkpComplete` 取极限 `Ulim`, `J` → 变元替换 `ext_eLpNorm_comp_le`
  给出 `Ulim = u∘Θ` a.e. → 范数界经 §1 的 `liminf` 下半连续性与范数跟踪。
  这是 `S04k` 的 `ext_exists_wkpENormLoc_comp_le_kck`（要求**全空间**载体
  `MemWkpOn p k Θ.target`）在**局部载体**（笔记载体）上的对应物，
  也是 `S04r` §5.2 列出的缺口。

### 3.2 未交付（后续工作）

1. **边界片（任务 2）**：按路线 (a)「平移 δ → 载体桥 → 高阶反射 → 平移回来」
   把 `w = 1_H·χ·(u∘Ψ^{-1})` 反射成 `W^{k,p}(ℝⁿ)` 中的 `R`，要求
   `R = w` 于**整个**开半空间的相应区域（现有 `S04j` 的 `ext_exists_reflect_local_piece_k`
   只给紧集 `K ⊆ Ω` 上的相等，且要求支撑离开界面）。
   关键卡点：`1_H·χ·(u∘Ψ^{-1})` 在界面有跳跃，故 `MemWkpOn p k H w` 不成立，
   `S04_Extension` 的高阶反射定理（要求 `MemWkpOn p k H`）不能直接使用；
   必须先用 §2 的复合估计把 `w` 搬到**开半空间** `Θ.source` 的局部载体上，
   再做「支撑离开界面 ⟹ 零延拓 ∈ `W^{k,p}(H)`」的平移/截断论证。
   所需新砖：`1_H·χ·w ∈ W^{k,p}(H)`（`w ∈ W^{k,p}(Θ.source)`、`tsupport χ ⊆ Θ.source`）。
2. **组装（任务 3）**：主定理 `extension_exists_norm_gen`。按笔记 Step 3–4：
   `E₀ v = Σ_i ζ_i·(ū_i∘Ψ_i)`（`v` 全局光滑紧支撑），用 §2 的**光滑情形**
   （`ext_eLpNorm_compWkpJet_le_ck` 直接给出，不需要取极限）估计
   `‖E₀ v‖ ≤ C‖v‖_{W^{k,p}(U)}`，再对密度序列取 `W^{k,p}(ℝⁿ)` 中的极限。
   注意 `S04q` 的 `ext_exists_E0_norm` 的边界片用的是 `χ·(v∘Ψ^{-1})`（全空间载体），
   其估计用了 `tsupport v ⊆ U`；组装必须改用边界片的半空间版本（第 1 条）。
3. **线性算子层（任务 4）**：`E_k` 的线性性、与逼近序列选取无关、`spt E_k u ⊂⊂ V`。
-/

end LeanProject.PDE
