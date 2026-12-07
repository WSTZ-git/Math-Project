import MathNote.PDE.Ch05.S04v_Asm
import MathNote.PDE.Ch05.S08k_Hardy
import MathNote.PDE.Ch05.S06e_Final

/-!
# 第 5 章 §5.4／§5.6 收尾：p = ∞ 的复合估计与截断（第一步）

对应 LaTeX：contents/Chapter-05/section-04.tex 的 	heorem:ch05-扩张定理
	extbf{Step 5}（L2788–2916，p = ∞ 情形），以及 section-06.tex 的
	heorem:ch05-W1p有界估计 的 p = ∞ 分支（L646–680）。

## 缺口与补法

S04v 的 extension_exists_norm_gen 只对 p ≠ ⊤ 成立：它用到的复合估计
（proposition:ch05-复合Wkp）在 S04s／S04k 中靠「光滑函数在 W^{k,p} 中稠密」取极限，
而该逼近在 p = ∞ 时不成立（S03_Approximation 有反例）。

按笔记 section-03.tex 的 	extbf{Step 7}（L1973–1981），p = ∞ 的复合命题改走
p = 2：由 	extbf{Step 5}–	extbf{Step 6}（p = 2）已知显式公式
(eq:ch05-复合显式) 几乎处处成立，再用 (eq:ch05-复合逐点) 的逐点界
|D^α(u∘Φ)| ≤ C_α ∑_{1≤|β|≤|α|} |D^β u(Φ x)| 得 L^∞ 界，于是得 W^{k,∞} 成员性。
关键在于：p = 2 的射流（extCompJetKck）各阶正是显式公式右端。

## 环境清单（已入本文件）

| 内容 | Lean 声明 |
|---|---|
| W^{k,∞} ⊆ W^{k,q}（有限测度） | s06f_memWkpOn_finite_of_top |
| MemLp ⊤ 的逐点界 | s06f_ae_abs_le_eLpNorm_toReal |
| (eq:ch05-复合逐点) | s06f_compWkpJet_abs_le |
| **复合射流（p = ∞，C^k 卡，全空间载体）** | s06f_compJetKck_top |
| 截断：局部载体 → 全空间载体 | s06f_truncation_univ |
| **推前＋截断（p = ∞，全空间载体）** | s06f_comp_truncation_top |

## 后续文件关闭的缺口

本节只做到全空间载体 `MemWkpOn`（`s06f_compJetKck_top`）。边界片所需的局部载体复合估计由
`S06g_PInfLoc.lean`（带截断的局部载体版 `s06g_comp_trunc_loc_top`）与
`S06i_PInfFull.lean`（整卡源、无额外假设的 `s06i_compJet_loc_top`）完成；
`p = ∞` 的扩张定理与 `theorem:ch05-W1p有界估计` 的 `p = ∞` 分支由
`S04aa_PInfExt.lean` 的 `extension_exists_norm_infty`、`ext_w1p_bounded_estimate_infty` 给出。
状态见 `Ch05/ENV_AUDIT.md` §6 #12、#20。
-/

open MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 由 `W^{k,∞}` 降到有限指数 -/

/-- **`W^{k,∞}(Ω) ⊆ W^{k,q}(Ω)`**（`Ω` 有限测度、`1 ≤ q`）。

只需把每个弱导数代表的 `MemLp ⊤` 换成 `MemLp (ofReal q)`（有限测度上 `L^∞ ⊆ L^q`）。 -/
theorem s06f_memWkpOn_finite_of_top {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {q : ℝ} (_hq : 1 ≤ q) (hfin : volume Ω ≠ ⊤)
    (hu : MemWkpOn ⊤ k Ω u) : MemWkpOn (ENNReal.ofReal q) k Ω u := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using lt_top_iff_ne_top.mpr hfin⟩
  intro is his
  obtain ⟨g, hg, hm⟩ := hu is his
  exact ⟨g, hg, hm.mono_exponent (le_top : ENNReal.ofReal q ≤ ⊤)⟩

/-- **`MemLp ⊤` 的逐点界**：`|g| ≤ ‖g‖_{L^∞}` a.e.（右边的实数值取 `toReal`）。 -/
theorem s06f_ae_abs_le_eLpNorm_toReal {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g ⊤ (volume.restrict Ω)) :
    ∀ᵐ x ∂(volume.restrict Ω), |g x| ≤ (eLpNorm g ⊤ (volume.restrict Ω)).toReal := by
  have htop : eLpNorm g ⊤ (volume.restrict Ω) ≠ ⊤ := hg.eLpNorm_lt_top.ne
  have hEss : eLpNorm g ⊤ (volume.restrict Ω) = eLpNormEssSup g (volume.restrict Ω) :=
    eLpNorm_exponent_top hg.aestronglyMeasurable
  have hfin : eLpNormEssSup g (volume.restrict Ω) ≠ ⊤ := by rw [← hEss]; exact htop
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume.restrict Ω)] with x hx
  have hx' : ENNReal.ofReal |g x| ≤ eLpNormEssSup g (volume.restrict Ω) := by
    rw [← Real.eNorm_eq_ofReal_abs]; exact hx
  have hx'' : ENNReal.ofReal |g x|
      ≤ ENNReal.ofReal (eLpNormEssSup g (volume.restrict Ω)).toReal := by
    rw [ENNReal.ofReal_toReal hfin]; exact hx'
  have hreal := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx''
  rw [hEss]
  exact hreal

/-! ## 2. 笔记 `(eq:ch05-复合逐点)`：复合射流的逐点界 -/

/-- 有限和的绝对值不超过绝对值的和（函数族取同一个点值的 `List` 版）。 -/
theorem s06f_list_abs_sum_le {ι : Type*} (l : List ι)
    (f : ι → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |(l.map (fun t => f t x)).sum| ≤ (l.map (fun t => |f t x|)).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      calc |f a x + (as.map (fun t => f t x)).sum|
          ≤ |f a x| + |(as.map (fun t => f t x)).sum| := abs_add_le _ _
        _ ≤ |f a x| + (as.map (fun t => |f t x|)).sum := by linarith [ih]

/-- 项表的系数 `C_α = ∑_{t ∈ iterTerm α} M^{|γ^1|+⋯+|γ^{|β|}|}`。 -/
noncomputable def s06f_coef (M : ℝ) (α : MultiIndex n) : ℝ :=
  ((CompTermK.iterTerm α).map (fun t => M ^ t.gammas.length)).sum

/-- 系数非负。 -/
theorem s06f_coef_nonneg {M : ℝ} (hM0 : 0 ≤ M) (α : MultiIndex n) : 0 ≤ s06f_coef M α := by
  rw [s06f_coef]
  exact List.sum_nonneg (by
    intro x hx
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
    exact pow_nonneg hM0 _)

/-- 常数列表和的显式值：`(l.map (fun _ => a)).sum = |l| a`。 -/
theorem s06f_list_sum_const {ι : Type*} (l : List ι) (a : ℝ) :
    (l.map (fun _ => a)).sum = (l.length : ℝ) * a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons]
      push_cast
      ring

/-- **`(eq:ch05-复合逐点)`**：设 `Φ` 的 `1..k` 阶导数在 `Φ.source` 上被 `M` 控制，
`|α| ≤ k`，`x ∈ Φ.source`。则

`|compWkpJet g (⇑Φ) α x| ≤ C_α · ∑_{|β| ≤ k} |g β (Φ x)|`,  `C_α = s06f_coef M α`。

这是笔记 L1871–1891 的逐点估计作用在显式公式 `(eq:ch05-复合显式)` 的右端。 -/
theorem s06f_compWkpJet_abs_le {k : ℕ}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => (⇑Φ y).ofLp l) γ x| ≤ M)
    {α : MultiIndex n} (hα : α.length ≤ k) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Φ.source) :
    |compWkpJet g (⇑Φ) α x| ≤ s06f_coef M α * (∑ β ∈ listsUpTo (n := n) k, |g β (⇑Φ x)|) := by
  classical
  set S : ℝ := ∑ β ∈ listsUpTo (n := n) k, |g β (⇑Φ x)| with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun β _ => abs_nonneg _)
  -- 每一项的估计
  have hterm : ∀ t ∈ CompTermK.iterTerm α,
      |weakEval g (⇑Φ) t x| ≤ M ^ t.gammas.length * S := by
    intro t ht
    have hOK : TermOK k t := (iterTerm_termOK ht).mono hα
    have hphi : |CompTermK.phiProd (⇑Φ) t.gammas x| ≤ M ^ t.gammas.length :=
      abs_phiProd_le hM0 (fun p hp => hM p.1 (hOK.2 p hp).1 (hOK.2 p hp).2 p.2 x hx)
    have hmembeta : t.beta ∈ listsUpTo (n := n) k := mem_listsUpTo.mpr hOK.1
    have hgle : |g t.beta (⇑Φ x)| ≤ S :=
      Finset.single_le_sum (f := fun β => |g β (⇑Φ x)|)
        (fun β _ => abs_nonneg _) hmembeta
    calc |weakEval g (⇑Φ) t x|
        = |g t.beta (⇑Φ x) * CompTermK.phiProd (⇑Φ) t.gammas x| := rfl
      _ = |g t.beta (⇑Φ x)| * |CompTermK.phiProd (⇑Φ) t.gammas x| := abs_mul _ _
      _ ≤ S * M ^ t.gammas.length := mul_le_mul hgle hphi (abs_nonneg _) hS0
      _ = M ^ t.gammas.length * S := mul_comm _ _
  -- 求和
  have h1 : |compWkpJet g (⇑Φ) α x|
      ≤ ((CompTermK.iterTerm α).map (fun t => |weakEval g (⇑Φ) t x|)).sum := by
    rw [compWkpJet]
    exact s06f_list_abs_sum_le _ _ x
  have h2 : ((CompTermK.iterTerm α).map (fun t => |weakEval g (⇑Φ) t x|)).sum
      ≤ ((CompTermK.iterTerm α).map (fun t => M ^ t.gammas.length * S)).sum :=
    List.sum_le_sum (fun t ht => hterm t ht)
  have h3 : ((CompTermK.iterTerm α).map (fun t => M ^ t.gammas.length * S)).sum
      = s06f_coef M α * S := by
    rw [List.sum_map_mul_right, s06f_coef]
  linarith [h1, h2, h3]

/-! ## 3. `p = ∞` 的复合射流（一般 `k`，`C^k` 卡） -/

set_option maxHeartbeats 4000000 in
/-- **`proposition:ch05-复合Wkp` 的 `p = ∞` 情形**（笔记 `section-03.tex`
`\textbf{Step 7}`，L1973–1981）。

设 `Φ` 在 `Φ.source` 上 `C^k`、`Φ⁻¹` 在 `Φ.target` 上 `C¹`、`|det DΦ⁻¹| ≤ C`、
`volume Φ.target < ⊤`、`u ∈ W^{k,∞}(Φ.target)`（全空间载体）、`Φ` 的 `1..k` 阶导数被 `M` 控制。
则 `u∘Φ ∈ W^{k,∞}(Φ.source)`，且

`‖u∘Φ‖_{W^{k,∞}(Φ.source)} ≤ (#项数)·(1+M+⋯+M^k)·‖u‖_{W^{k,∞}(Φ.target)}`。

证明（按笔记）：取 `p = 2` 的射流 `J₂ = extCompJetKck`（其各阶是显式公式右端），
并把它直接当作 `p = ∞` 的射流：各阶的 `L^∞` 界由 `(eq:ch05-复合逐点)` 给出，
弱导数关系与 `p` 无关，故 `J₂` 的 `step` 原样可用。 -/
theorem s06f_compJetKck_top {k : ℕ} (hk : 1 ≤ k)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ (k : ℕ∞) (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn ⊤ k Φ.target u)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => (⇑Φ y).ofLp l) γ x| ≤ M) :
    ∃ J : ExtWkpJet ⊤ k Φ.source (fun x => u (⇑Φ x)),
      wkpENormLocJet ⊤ k Φ.source J
        ≤ ENNReal.ofReal (extCompConstK n k M) * wkpENorm ⊤ k Φ.target u hu := by
  classical
  have hu2 : MemWkpOn (ENNReal.ofReal 2) k Φ.target u :=
    s06f_memWkpOn_finite_of_top (q := 2) (by norm_num) hfinT hu
  have hp2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hp2top : ENNReal.ofReal 2 ≠ ⊤ := ENNReal.ofReal_ne_top
  let J2 : ExtWkpJet (ENNReal.ofReal 2) k Φ.source (fun x => u (⇑Φ x)) :=
    extCompJetKck hk Φ hΦ hΦsymm hC hCtop hfinT hp2 hp2top hu2 hM0 hM
  -- ── `S`（目标侧的 `W^{k,∞}` 半范数，用 `⊤` 载体的弱导数代表） ──
  set S : ℝ≥0∞ := ∑ β ∈ listsUpTo (n := n) k,
    eLpNorm (wkpRep hu β) ⊤ (volume.restrict Φ.target) with hSdef
  have hSrep : S = wkpENorm ⊤ k Φ.target u hu := by
    rw [hSdef, wkpENorm_eq_sum_rep hu]
  have hStop : S ≠ ⊤ := by
    rw [hSdef]
    exact (ENNReal.sum_lt_top.mpr (fun β hβ =>
      ((wkpRep_spec hu (mem_listsUpTo.mp hβ)).2).eLpNorm_lt_top)).ne
  -- ── 目标侧弱导数代表在 `Φ.source` 上 a.e. 落在其 `L^∞` 界内 ──
  have hdet := ext_hasFDerivAt_symm_of_contDiffOn Φ hΦsymm
  have hqmp := ext_quasiMeasurePreserving_chart Φ hdet
  have hall : ∀ s : Finset (MultiIndex n), ∀ᵐ x ∂(volume.restrict Φ.source),
      ∀ β ∈ s, β.length ≤ k →
        |wkpRep hu2 β (⇑Φ x)| ≤ (eLpNorm (wkpRep hu β) ⊤ (volume.restrict Φ.target)).toReal := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        by_cases hak : a.length ≤ k
        · have hae2 : ∀ᵐ x ∂(volume.restrict Φ.source),
              wkpRep hu2 a (⇑Φ x) = wkpRep hu a (⇑Φ x) :=
            hqmp.ae (ae_restrict_of_ae
              ((wkpRep_spec hu2 hak).1.ae_eq (wkpRep_spec hu hak).1))
          have hae3 : ∀ᵐ x ∂(volume.restrict Φ.source),
              |wkpRep hu a (⇑Φ x)|
                ≤ (eLpNorm (wkpRep hu a) ⊤ (volume.restrict Φ.target)).toReal :=
            hqmp.ae (s06f_ae_abs_le_eLpNorm_toReal ((wkpRep_spec hu hak).2))
          filter_upwards [ih, hae2, hae3] with x hx hx2 hx3
          intro b hb hbk
          rcases Finset.mem_insert.mp hb with rfl | hb
          · rw [hx2]; exact hx3
          · exact hx b hb hbk
        · filter_upwards [ih] with x hx
          intro b hb hbk
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact absurd hbk hak
          · exact hx b hb hbk
  have hsumBound : ∀ᵐ x ∂(volume.restrict Φ.source),
      (∑ β ∈ listsUpTo (n := n) k, |wkpRep hu2 β (⇑Φ x)|) ≤ S.toReal := by
    filter_upwards [hall (listsUpTo (n := n) k)] with x hx
    have h1 : (∑ β ∈ listsUpTo (n := n) k, |wkpRep hu2 β (⇑Φ x)|)
        ≤ ∑ β ∈ listsUpTo (n := n) k,
            (eLpNorm (wkpRep hu β) ⊤ (volume.restrict Φ.target)).toReal :=
      Finset.sum_le_sum (fun β hβ => hx β hβ (mem_listsUpTo.mp hβ))
    have h2 : S.toReal = ∑ β ∈ listsUpTo (n := n) k,
        (eLpNorm (wkpRep hu β) ⊤ (volume.restrict Φ.target)).toReal := by
      rw [hSdef]
      exact ENNReal.toReal_sum (fun β hβ =>
        ((wkpRep_spec hu (mem_listsUpTo.mp hβ)).2).eLpNorm_lt_top.ne)
    rw [h2]
    exact h1
  -- ── 逐阶的 `L^∞` 界 ──
  have hperα : ∀ (α : MultiIndex n), α.length ≤ k →
      ∃ (h : MemLp (J2.jet α) ⊤ (volume.restrict Φ.source)),
        eLpNorm (J2.jet α) ⊤ (volume.restrict Φ.source)
          ≤ ENNReal.ofReal (s06f_coef M α) * S := by
    intro α hα
    have hcoef0 : 0 ≤ s06f_coef M α := s06f_coef_nonneg hM0 α
    have hjet : J2.jet α = compWkpJet (wkpRep hu2) (⇑Φ) α := rfl
    have hmeas : AEStronglyMeasurable (J2.jet α) (volume.restrict Φ.source) :=
      (J2.memLp α hα).aestronglyMeasurable
    have hbdd : ∀ᵐ x ∂(volume.restrict Φ.source),
        ‖J2.jet α x‖ ≤ s06f_coef M α * S.toReal := by
      filter_upwards [hsumBound, ae_restrict_mem Φ.open_source.measurableSet]
        with x hxs hx
      have h1 := s06f_compWkpJet_abs_le (k := k) (g := wkpRep hu2) Φ hM0 hM hα hx
      rw [hjet, Real.norm_eq_abs]
      calc |compWkpJet (wkpRep hu2) (⇑Φ) α x|
          ≤ s06f_coef M α * (∑ β ∈ listsUpTo (n := n) k, |wkpRep hu2 β (⇑Φ x)|) := h1
        _ ≤ s06f_coef M α * S.toReal := mul_le_mul_of_nonneg_left hxs hcoef0
    refine ⟨memLp_top_of_bound hmeas _ hbdd, ?_⟩
    rw [eLpNorm_exponent_top hmeas]
    calc eLpNormEssSup (J2.jet α) (volume.restrict Φ.source)
        ≤ ENNReal.ofReal (s06f_coef M α * S.toReal) :=
          eLpNormEssSup_le_of_ae_eNorm_bound (by
            filter_upwards [hbdd] with x hx
            have hx' : |J2.jet α x| ≤ s06f_coef M α * S.toReal := by
              rwa [Real.norm_eq_abs] at hx
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal hx')
      _ = ENNReal.ofReal (s06f_coef M α) * S := by
          rw [ENNReal.ofReal_mul hcoef0, ENNReal.ofReal_toReal hStop]
  -- ── 常数比较：`∑_α C_α ≤ extCompConstK` ──
  have hconst : (∑ α ∈ listsUpTo (n := n) k, s06f_coef M α) ≤ extCompConstK n k M := by
    set Mk : ℝ := ∑ j ∈ Finset.range (k + 1), M ^ j with hMkdef
    have hMkle : ∀ j : ℕ, j ≤ k → M ^ j ≤ Mk := by
      intro j hj
      rw [hMkdef]
      exact Finset.single_le_sum (f := fun i => M ^ i) (fun i _ => pow_nonneg hM0 i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have hcoef : ∀ (α : MultiIndex n), α.length ≤ k →
        s06f_coef M α ≤ ((CompTermK.iterTerm α).length : ℝ) * Mk := by
      intro α hα
      rw [s06f_coef]
      calc ((CompTermK.iterTerm α).map (fun t => M ^ t.gammas.length)).sum
          ≤ ((CompTermK.iterTerm α).map (fun _ => Mk)).sum := by
            refine List.sum_le_sum (fun t ht => ?_)
            have h1 : t.gammas.length = t.beta.length := CompTermK.iterTerm_gammas_length ht
            have h2 : t.beta.length ≤ α.length := CompTermK.iterTerm_beta_length ht
            rw [h1]
            exact hMkle t.beta.length (le_trans h2 hα)
        _ = ((CompTermK.iterTerm α).length : ℝ) * Mk := s06f_list_sum_const _ _
    calc (∑ α ∈ listsUpTo (n := n) k, s06f_coef M α)
        ≤ ∑ α ∈ listsUpTo (n := n) k, ((CompTermK.iterTerm α).length : ℝ) * Mk :=
          Finset.sum_le_sum (fun α hα => hcoef α (mem_listsUpTo.mp hα))
      _ = (∑ α ∈ listsUpTo (n := n) k, ((CompTermK.iterTerm α).length : ℝ)) * Mk := by
          rw [Finset.sum_mul]
      _ = ((∑ α ∈ listsUpTo (n := n) k, (CompTermK.iterTerm α).length : ℕ) : ℝ) * Mk := by
          rw [Nat.cast_sum]
      _ = extCompConstK n k M := by
          rw [extCompConstK, hMkdef]
  -- ── 组装射流并求半范数 ──
  have hmem : ∀ (α : MultiIndex n), α.length ≤ k →
      MemLp (J2.jet α) ⊤ (volume.restrict Φ.source) := fun α hα => (hperα α hα).1
  let J : ExtWkpJet ⊤ k Φ.source (fun x => u (⇑Φ x)) :=
    { jet := J2.jet
      nil := J2.nil
      memLp := hmem
      step := fun is i his => J2.step is i his }
  refine ⟨J, ?_⟩
  have hJsum : wkpENormLocJet ⊤ k Φ.source J
      = ∑ α ∈ listsUpTo (n := n) k,
          eLpNorm (J2.jet α) ⊤ (volume.restrict Φ.source) := rfl
  rw [hJsum]
  calc ∑ α ∈ listsUpTo (n := n) k, eLpNorm (J2.jet α) ⊤ (volume.restrict Φ.source)
      ≤ ∑ α ∈ listsUpTo (n := n) k, ENNReal.ofReal (s06f_coef M α) * S :=
        Finset.sum_le_sum (fun α hα => (hperα α (mem_listsUpTo.mp hα)).2)
    _ = ENNReal.ofReal (∑ α ∈ listsUpTo (n := n) k, s06f_coef M α) * S := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun α _ => s06f_coef_nonneg hM0 α), Finset.sum_mul]
    _ ≤ ENNReal.ofReal (extCompConstK n k M) * S :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hconst) le_rfl
    _ = ENNReal.ofReal (extCompConstK n k M) * wkpENorm ⊤ k Φ.target u hu := by rw [hSrep]

/-! ## 4. 截断：局部载体 → 全空间载体（`p = ∞`） -/

set_option maxHeartbeats 2000000 in
/-- **截断到全空间载体**：`u ∈ W^{k,∞}(U)`（局部载体）、`ρ ∈ C_c^∞(U)`。则
`ρ·u ∈ W^{k,∞}(ℝⁿ)`（全空间载体），且存在只依赖 `ρ` 的常数 `C` 使
`‖ρ·u‖_{W^{k,∞}(ℝⁿ)} ≤ C‖u‖_{W^{k,∞}(U)}`。

按 `S04i` 的两块（`ext_exists_truncation_jet_le_kcf` 的射流估计与
`ext_exists_memWkpOn_univ_norm_of_jet_k` 的载体桥）组装；两者都只要求 `1 ≤ p`。 -/
theorem s06f_truncation_univ [NeZero n] {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρcd : ContDiff ℝ (↑(⊤ : ℕ∞)) ρ)
    (hρc : HasCompactSupport ρ) (hρs : tsupport ρ ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc ⊤ k U u),
      ∃ (h : MemWkpOn ⊤ k Set.univ (fun x => ρ x * u x)),
        wkpENorm ⊤ k Set.univ (fun x => ρ x * u x) h
          ≤ ENNReal.ofReal C * wkpENormLoc ⊤ k U u hu := by
  classical
  have hdρ : ∀ γ : MultiIndex n, ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv ρ γ) :=
    fun γ => contDiff_iterDeriv hρcd γ
  have hdρc : ∀ γ : MultiIndex n, HasCompactSupport (iterDeriv ρ γ) :=
    fun γ => hasCompactSupport_iterDeriv hρc γ
  choose Mder hMder0 hMder using fun γ : MultiIndex n =>
    ext_exists_abs_bound_of_continuous (hdρ γ).continuous (hdρc γ)
  refine ⟨∑ α ∈ listsUpTo (n := n) k, ∑ σ : Mask α, Mder (subIdx α σ), ?_, fun u hu => ?_⟩
  · exact Finset.sum_nonneg (fun α _ => Finset.sum_nonneg (fun σ _ => hMder0 _))
  · obtain ⟨hsupp, hcsu, hle⟩ :=
      ext_exists_truncation_jet_le_kcf (p := ⊤) le_top hUo (extWkpJetOf hu) hρcd hρc
        hMder0 hMder
    have hφc : HasCompactSupport (fun x => ρ x * u x) := hρc.mul_right
    have hφs : tsupport (fun x => ρ x * u x) ⊆ U :=
      (ext_tsupport_mul_subset_left (A := u) (ψ := ρ)).trans hρs
    obtain ⟨hglob, hglobeq⟩ :=
      ext_exists_memWkpOn_univ_norm_of_jet_k (p := ⊤) le_top hUo hφc hφs
        (extTruncJetKcf le_top (extWkpJetOf hu) hρcd hρc)
        (fun is his => (hsupp is his).trans hρs) hcsu
    refine ⟨hglob, ?_⟩
    rw [hglobeq]
    calc wkpENormLocJet ⊤ k U (extTruncJetKcf le_top (extWkpJetOf hu) hρcd hρc)
        ≤ ENNReal.ofReal (∑ α ∈ listsUpTo (n := n) k, ∑ σ : Mask α, Mder (subIdx α σ))
            * wkpENormLocJet ⊤ k U (extWkpJetOf hu) := hle
      _ = ENNReal.ofReal (∑ α ∈ listsUpTo (n := n) k, ∑ σ : Mask α, Mder (subIdx α σ))
            * wkpENormLoc ⊤ k U u hu := by rw [wkpENormLoc]

/-! ## 5. 推前＋截断（`p = ∞`） -/

set_option maxHeartbeats 4000000 in
/-- **推前＋截断（`p = ∞`）**：`v ∈ W^{k,∞}(ℝⁿ)`（全空间载体）、`Ψ` 双向 `C^k` 的卡、
`V` 开且 `V ⊆ Ψ.source`、`θ ∈ C_c^∞(ℝⁿ)`、`tsupport θ ⊆ V` 时，
`θ·(v∘Ψ) ∈ W^{k,∞}(ℝⁿ)`，且存在 `C ≥ 0`（只依赖 `n, k, θ, Ψ, V`）使
`‖θ·(v∘Ψ)‖_{W^{k,∞}(ℝⁿ)} ≤ C‖v‖_{W^{k,∞}(ℝⁿ)}`。

对应 `S04l` 的 `ext_exists_comp_truncation_le_k` 的 `p = ∞` 版本：只把其中的复合估计
`ext_exists_wkpENormLoc_comp_le_kck`（要求 `p ≠ ⊤`）换成 `s06f_compJetKck_top`。 -/
theorem s06f_comp_truncation_top [NeZero n] {k : ℕ} (hk : 1 ≤ k)
    (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V) (hVsub : V ⊆ Ψ.source)
    (hΨ : ContDiffOn ℝ (k : ℕ∞) (⇑Ψ) Ψ.source)
    (hΨs : ContDiffOn ℝ (k : ℕ∞) (⇑Ψ.symm) Ψ.target)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : MemWkpOn ⊤ k Set.univ v),
      ∃ h : MemWkpOn ⊤ k Set.univ (fun x => θ x * v (⇑Ψ x)),
        wkpENorm ⊤ k Set.univ (fun x => θ x * v (⇑Ψ x)) h
          ≤ ENNReal.ofReal C * wkpENorm ⊤ k Set.univ v hv := by
  classical
  have hΨs1 : ContDiffOn ℝ 1 (⇑Ψ.symm) Ψ.target := by
    refine hΨs.of_le ?_
    exact_mod_cast hk
  -- ═══ 几何准备：把卡限制到 `V' = thickening ε (tsupport θ)` ═══
  obtain ⟨ε, hε0, hε⟩ := hθc.isCompact.exists_cthickening_subset_open hVo hθs
  set V' : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening ε (tsupport θ) with hV'def
  have hV'open : IsOpen V' := Metric.isOpen_thickening
  have hV'V : V' ⊆ V := (Metric.thickening_subset_cthickening ε _).trans hε
  have hV'sub : V' ⊆ Ψ.source := hV'V.trans hVsub
  have hθV' : tsupport θ ⊆ V' := Metric.self_subset_thickening hε0 _
  have hKcpt : IsCompact (closure V') :=
    (hθc.isCompact.cthickening (r := ε)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening ε _)
  have hKO : closure V' ⊆ Ψ.source :=
    (Metric.closure_thickening_subset_cthickening ε _).trans (hε.trans hVsub)
  set Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    Ψ.restr V' with hΦdef
  have hΦcoe : ⇑Φ = ⇑Ψ := by rw [hΦdef]; simp [OpenPartialHomeomorph.restr]
  have hΦcoes : ⇑Φ.symm = ⇑Ψ.symm := by rw [hΦdef]; simp [OpenPartialHomeomorph.restr]
  have hΦsrc : Φ.source = Ψ.source ∩ V' := by
    rw [hΦdef, OpenPartialHomeomorph.restr_source' Ψ V' hV'open]
  have hΦtgt : Φ.target = Ψ.target ∩ Ψ.symm ⁻¹' V' := by
    rw [hΦdef, OpenPartialHomeomorph.restr_toPartialEquiv' Ψ V' hV'open,
      PartialEquiv.restr_target]
    rfl
  have hΦtgtK : Φ.target ⊆ Ψ '' closure V' := by
    intro y hy
    rw [hΦtgt] at hy
    exact ⟨Ψ.symm y, subset_closure hy.2, Ψ.right_inv hy.1⟩
  -- ═══ 行列式界与体积有限 ═══
  set Kd : Set (EuclideanSpace ℝ (Fin n)) := ⇑Ψ '' closure V' with hKddef
  have hKdcpt : IsCompact Kd := hKcpt.image_of_continuousOn (hΨ.continuousOn.mono hKO)
  have hKdT : Kd ⊆ Ψ.target := by
    rw [hKddef, ← OpenPartialHomeomorph.image_source_eq_target]
    exact Set.image_mono hKO
  obtain ⟨Cdet, hCdet0, hCdet⟩ :=
    ext_exists_det_fderiv_bound Ψ.open_target hΨs1 hKdcpt hKdT
  have hCfun : ∀ y ∈ Φ.symm.source,
      ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ ENNReal.ofReal Cdet := by
    intro y hy
    have hy' : y ∈ Φ.target := by rwa [OpenPartialHomeomorph.symm_source] at hy
    rw [hΦcoes]
    exact ENNReal.ofReal_le_ofReal (hCdet y (hΦtgtK hy'))
  have hfinT : volume Φ.target ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hΦtgtK) hKdcpt.measure_lt_top)
  -- ═══ 卡与逆卡的 `C^k` / `C¹` ═══
  have hΦcd : ContDiffOn ℝ (k : ℕ∞) (⇑Φ) Φ.source := by
    rw [hΦcoe, hΦsrc]
    exact hΨ.mono Set.inter_subset_left
  have hΦsymmcd : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target := by
    rw [hΦcoes, hΦtgt]
    exact hΨs1.mono Set.inter_subset_left
  -- ═══ 卡的 `k` 阶导数界 `M`（在紧集 `closure V'` 上取） ═══
  have hex : ∀ (γ : MultiIndex n), γ.length ≤ k → ∀ l : Fin n, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ closure V', |iterDeriv (fun y => Ψ y l) γ x| ≤ M := by
    intro γ hγ l
    have hcd : ContDiffOn ℝ ((k : ℕ∞)) (fun y => Ψ y l) Ψ.source := by
      rw [ext_phi_component_eq l]
      exact (ContinuousLinearMap.contDiff _).comp_contDiffOn hΨ
    have hcont : ContDiffOn ℝ (((0 : ℕ)) : ℕ∞) (fun x => iterDeriv (fun y => Ψ y l) γ x)
        Ψ.source := ext_contDiffOn_iterDeriv_fin Ψ.open_source hcd γ 0 (by simpa using hγ)
    have hcont' : ContinuousOn (fun x => iterDeriv (fun y => Ψ y l) γ x) Ψ.source := by
      simpa using hcont.continuousOn
    obtain ⟨M, hM⟩ := hKcpt.exists_bound_of_continuousOn (hcont'.mono hKO)
    exact ⟨max M 0, le_max_right _ _, fun x hx => (hM x hx).trans (le_max_left _ _)⟩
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
  have hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => (⇑Φ y).ofLp l) γ x| ≤ M := by
    intro γ _ hγk l x hx
    have hxV' : x ∈ closure V' := by
      rw [hΦsrc] at hx
      exact subset_closure hx.2
    have h1 : |iterDeriv (fun y => (⇑Φ y).ofLp l) γ x|
        ≤ Classical.choose (hex γ hγk l) := by
      have hfun : (fun y => (⇑Φ y).ofLp l) = (fun y => Ψ y l) := by
        simp only [hΦcoe]
      rw [hfun]
      exact (Classical.choose_spec (hex γ hγk l)).2 x hxV'
    have h2 : Classical.choose (hex γ hγk l) ≤ Mf γ l := by
      simp only [hMfdef]
      rw [dite_eq_left hγk]
    have h3 : Mf γ l ≤ ∑ l' : Fin n, Mf γ l' :=
      Finset.single_le_sum (f := fun l' : Fin n => Mf γ l') (fun l' _ => hMfnonneg γ hγk l')
        (Finset.mem_univ l)
    have h4 : (∑ l' : Fin n, Mf γ l') ≤ M :=
      Finset.single_le_sum (f := fun γ' : MultiIndex n => ∑ l' : Fin n, Mf γ' l')
        (fun γ' hmem => Finset.sum_nonneg (fun l' _ => hMfnonneg γ' (mem_listsUpTo.mp hmem) l'))
        (mem_listsUpTo.mpr hγk)
    exact h1.trans (h2.trans (h3.trans h4))
  -- ═══ 截断常数 ═══
  have hdθ : ∀ γ : MultiIndex n, ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv θ γ) :=
    fun γ => contDiff_iterDeriv hθ γ
  have hdθc : ∀ γ : MultiIndex n, HasCompactSupport (iterDeriv θ γ) :=
    fun γ => hasCompactSupport_iterDeriv hθc γ
  choose Mder hMder0 hMder using fun γ : MultiIndex n =>
    ext_exists_abs_bound_of_continuous (hdθ γ).continuous (hdθc γ)
  set Ctr : ℝ := ∑ α ∈ listsUpTo (n := n) k, ∑ σ : Mask α, Mder (subIdx α σ) with hCtrdef
  have hCtr0 : 0 ≤ Ctr :=
    Finset.sum_nonneg (fun α _ => Finset.sum_nonneg (fun σ _ => hMder0 _))
  have hA0 : 0 ≤ extCompConstK n k M := by
    rw [extCompConstK]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun j _ => pow_nonneg hM0 j))
  refine ⟨Ctr * extCompConstK n k M, mul_nonneg hCtr0 hA0, ?_⟩
  intro v hv
  have hv' : MemWkpOn ⊤ k Φ.target v := hv.mono_set (Set.subset_univ Φ.target)
  -- ═══ 复合估计（`p = ∞`） ═══
  obtain ⟨J3, hJ3⟩ :=
    s06f_compJetKck_top (k := k) hk Φ hΦcd hΦsymmcd hCfun ENNReal.ofReal_ne_top hfinT
      hv' hM0 hM
  -- ═══ 截断 ═══
  have hθΦsrc : tsupport θ ⊆ Φ.source := by
    rw [hΦsrc]
    exact fun a ha => ⟨hθs.trans hVsub ha, hθV' ha⟩
  obtain ⟨hJsupp, hJc, hJle⟩ :=
    ext_exists_truncation_jet_le_kcf (p := ⊤) le_top Φ.open_source J3 hθ hθc hMder0 hMder
  -- ═══ 升到全空间载体 ═══
  have hφc : HasCompactSupport (fun x => θ x * v (⇑Φ x)) := hθc.mul_right
  have hφs : tsupport (fun x => θ x * v (⇑Φ x)) ⊆ Φ.source :=
    (ext_tsupport_mul_subset_left (A := fun x => v (⇑Φ x)) (ψ := θ)).trans hθΦsrc
  obtain ⟨hglob, hglobeq⟩ :=
    ext_exists_memWkpOn_univ_norm_of_jet_k (p := ⊤) le_top Φ.open_source hφc hφs
      (extTruncJetKcf le_top J3 hθ hθc)
      (fun is his => (hJsupp is his).trans hθΦsrc) hJc
  -- ═══ 范数链条 ═══
  have hmono : wkpENorm ⊤ k Φ.target v hv' ≤ wkpENorm ⊤ k Set.univ v hv :=
    ext_wkpENorm_mono_set (Set.subset_univ Φ.target) hv hv'
  have hfun : (fun x => θ x * v (⇑Φ x)) = (fun x => θ x * v (⇑Ψ x)) := by rw [hΦcoe]
  have key : wkpENorm ⊤ k Set.univ (fun x => θ x * v (⇑Φ x)) hglob
      ≤ ENNReal.ofReal (Ctr * extCompConstK n k M) * wkpENorm ⊤ k Set.univ v hv := by
    rw [hglobeq]
    calc wkpENormLocJet ⊤ k Φ.source (extTruncJetKcf le_top J3 hθ hθc)
        ≤ ENNReal.ofReal Ctr * wkpENormLocJet ⊤ k Φ.source J3 := hJle
      _ ≤ ENNReal.ofReal Ctr * (ENNReal.ofReal (extCompConstK n k M)
            * wkpENorm ⊤ k Φ.target v hv') := mul_le_mul' le_rfl hJ3
      _ ≤ ENNReal.ofReal Ctr * (ENNReal.ofReal (extCompConstK n k M)
            * wkpENorm ⊤ k Set.univ v hv) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hmono)
      _ = ENNReal.ofReal (Ctr * extCompConstK n k M) * wkpENorm ⊤ k Set.univ v hv := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCtr0]
  have hglob' : MemWkpOn ⊤ k Set.univ (fun x => θ x * v (⇑Ψ x)) :=
    memWkpOn_congr_ae (Filter.EventuallyEq.of_eq hfun) hglob
  refine ⟨hglob', ?_⟩
  rw [wkpENorm_congr_ae hglob' hglob (Filter.EventuallyEq.of_eq hfun.symm)]
  exact key

end LeanProject.PDE
