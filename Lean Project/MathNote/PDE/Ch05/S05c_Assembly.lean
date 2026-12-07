import MathNote.PDE.Ch05.S05b_Density

/-!
# §5 迹定理的组装件（Step 4–6 所需的余下基础件）

本文件是 `S05b_Density.lean` 的续篇，为「$C^\infty(\overline U)$ 在 $W^{k,p}(U)$ 中稠密」
（§5.3 `theorem:ch05-直到边界光滑的函数整体逼近定理`）的**最后一段**（原文 Step 4–6）
准备可复用件：

* `exists_translation_small`：有限多个 `L^p` 函数在平移下的误差可同时任意小
  （原文 Step 3 的 `ω_α(λε)` 项、Step 5 中位移尺度的选取）；
* `HasWeakDerivMulti.congr`、`hasWeakDerivMulti_finset_sum`：弱导数对**逐点**相等
  与有限和封闭（用于把逐片的 `ζ_i(v_i-u)` 拼成整体）。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 2400000
set_option linter.unusedVariables false

/-! ## 7. 平移误差的同时小性 -/

/-- **有限多个 `L^p` 函数的平移误差可同时任意小**。

设 `u ∈ W^{k,p}(U)`。则存在 `η > 0`，使对一切 `‖c‖ < η` 与一切 `|is| ≤ k`，

`‖F_is(·+c) - F_is‖_{L^p(ℝⁿ)} < δ/4`，其中 `F_is = 𝟙_U · D^is u` 是零延拓。

这是原文 Step 3 的 `ω_α(λε)`，也是 Step 5 中「取位移充分小」的依据。
证明：对每个 `is` 用 `L^p` 平移连续性（`lpTools_tendsto_eLpNorm_sub_translation`），
再用 `Finset.eventually_all` 合并有限多个 `∀ᶠ`，最后用 `Metric.mem_nhds_iff` 取 `η`。 -/
theorem exists_translation_small {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUmeas : MeasurableSet U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k U u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ c : EuclideanSpace ℝ (Fin n), ‖c‖ < η →
      ∀ is : MultiIndex n, is.length ≤ k →
        eLpNorm (fun x => U.indicator (cbJet hu is) (x + c)
          - U.indicator (cbJet hu is) x) p volume < ENNReal.ofReal (δ / 4) := by
  classical
  have hFmem : ∀ is : MultiIndex n, MemLp (U.indicator (cbJet hu is)) p volume := by
    intro is
    by_cases his : is.length ≤ k
    · rw [memLp_indicator_iff_restrict hUmeas.nullMeasurableSet]
      exact cbJet_memLp hu his
    · rw [cbJet, dite_eq_right his]
      simp
  have hlim : ∀ is ∈ listsUpTo (n := n) k, ∀ᶠ c : EuclideanSpace ℝ (Fin n) in 𝓝 0,
      eLpNorm (fun x => U.indicator (cbJet hu is) (x + c)
        - U.indicator (cbJet hu is) x) p volume < ENNReal.ofReal (δ / 4) := by
    intro is his
    have htend := lpTools_tendsto_eLpNorm_sub_translation (n := n) hp1 hp (hFmem is)
    have hneg : Tendsto (fun c : EuclideanSpace ℝ (Fin n) => -c) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : EuclideanSpace ℝ (Fin n)))
    have hcomp := htend.comp hneg
    rw [ENNReal.tendsto_nhds_zero] at hcomp
    have hlt := hcomp (ENNReal.ofReal (δ / 8)) (ENNReal.ofReal_pos.mpr (by positivity))
    refine hlt.mono (fun c hc => ?_)
    have hc' : eLpNorm (fun x => U.indicator (cbJet hu is) (x + c)
        - U.indicator (cbJet hu is) x) p volume ≤ ENNReal.ofReal (δ / 8) := by
      simpa only [Function.comp_apply, sub_neg_eq_add] using hc
    refine lt_of_le_of_lt hc' ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  have hall : ∀ᶠ c : EuclideanSpace ℝ (Fin n) in 𝓝 0, ∀ is ∈ listsUpTo (n := n) k,
      eLpNorm (fun x => U.indicator (cbJet hu is) (x + c)
        - U.indicator (cbJet hu is) x) p volume < ENNReal.ofReal (δ / 4) :=
    (Finset.eventually_all (listsUpTo (n := n) k)).2 hlim
  rw [Filter.eventually_iff, Metric.mem_nhds_iff] at hall
  obtain ⟨η, hη0, hη⟩ := hall
  refine ⟨η, hη0, fun c hc is his => ?_⟩
  refine hη ?_ is (mem_listsUpTo.mpr his)
  rw [Metric.mem_ball, dist_eq_norm, sub_zero]
  exact hc

/-! ## 8. 弱导数对逐点相等与有限和封闭 -/

/-- **弱导数对逐点相等封闭**：若 `u = u'`、`g = g'` 逐点成立，则 `g` 是 `u` 的
`is` 阶弱导数蕴含 `g'` 是 `u'` 的 `is` 阶弱导数。 -/
theorem HasWeakDerivMulti.congr {u u' g g' : EuclideanSpace ℝ (Fin n) → ℝ}
    {is : MultiIndex n} (hu : ∀ x, u x = u' x) (hg : ∀ x, g x = g' x)
    (h : HasWeakDerivMulti u is g) : HasWeakDerivMulti u' is g' := by
  induction is generalizing g g' with
  | nil =>
      have h1 : g = u := h
      funext x
      rw [← hg x, ← hu x, h1]
  | cons i is ih =>
      obtain ⟨h', hh', hg'⟩ := h
      refine ⟨h', ih (fun x => rfl) hh', ?_⟩
      exact HasWeakDeriv.congr hg' (EventuallyEq.refl _ _)
        (Filter.Eventually.of_forall hg)

/-- **`HasWeakDerivMulti` 对有限和封闭**。 -/
theorem hasWeakDerivMulti_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} {G : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    {is : MultiIndex n} (h : ∀ i ∈ s, HasWeakDerivMulti (f i) is (G i)) :
    HasWeakDerivMulti (fun x => ∑ i ∈ s, f i x) is (fun x => ∑ i ∈ s, G i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      change HasWeakDerivMulti (0 : EuclideanSpace ℝ (Fin n) → ℝ) is
        (0 : EuclideanSpace ℝ (Fin n) → ℝ)
      simpa using (hasWeakDerivMulti_zero (n := n) is)
  | insert a s ha ih =>
      have h1 : HasWeakDerivMulti (f a) is (G a) := h a (Finset.mem_insert_self a s)
      have h2 : HasWeakDerivMulti (fun x => ∑ i ∈ s, f i x) is
          (fun x => ∑ i ∈ s, G i x) := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have h3 := h1.add h2
      refine HasWeakDerivMulti.congr ?_ ?_ h3
      · intro x
        simp only [Pi.add_apply, Finset.sum_insert ha]
      · intro x
        simp only [Pi.add_apply, Finset.sum_insert ha]

end LeanProject.PDE
