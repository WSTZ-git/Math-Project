import MathNote.PDE.WeakDeriv.WkinftyNorm
import MathNote.PDE.WeakDeriv.CkLipschitzRep
import MathNote.PDE.WeakDeriv.LpInfLipschitz

/-! 块 3（右向）：`wkpENormLoc ⊤ k Ω u h ≤ cLipConst k * cLipNorm k Ω ṽ` -/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- **一致范数控制 `L^∞` 半范数**：`eLpNorm f ⊤ (volume.restrict U) ≤ supNormOn U f`。 -/
theorem eLpNorm_top_le_supNormOn {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict U)) :
    eLpNorm f ⊤ (volume.restrict U) ≤ supNormOn U f := by
  classical
  rcases eq_or_ne (supNormOn U f) ⊤ with htop | htop
  · rw [htop]; exact le_top
  · have hr : supNormOn U f = ENNReal.ofReal (supNormOn U f).toReal :=
      (ENNReal.ofReal_toReal htop).symm
    have hpt : ∀ x ∈ U, |f x| ≤ (supNormOn U f).toReal := by
      intro x hx
      have h1 : ENNReal.ofReal |f x| ≤ ENNReal.ofReal (supNormOn U f).toReal := by
        rw [← hr, supNormOn]
        exact le_iSup (fun y : U => ENNReal.ofReal |f y|) ⟨x, hx⟩
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
    have hae : ∀ᵐ x ∂(volume.restrict U), ‖f x‖ ≤ (supNormOn U f).toReal := by
      rw [ae_restrict_iff' hU]
      filter_upwards with x hx
      rw [Real.norm_eq_abs]
      exact hpt x hx
    rw [eLpNorm_exponent_top hf]
    exact (eLpNormEssSup_le_of_ae_bound hae).trans (le_of_eq hr.symm)

/-- `|α| ≤ k-1` 的项：由射流 a.e. 等式与 `eLpNorm ⊤ ≤ supNormOn`。 -/
theorem wkInf_jet_eLpNorm_le_supNormOn {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {k : ℕ} {u vtilde : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : extMemWkpOnLoc ⊤ k Ω u)
    (hjet : ∀ α : MultiIndex n, α.length ≤ k - 1 →
      iterDeriv vtilde α =ᵐ[volume.restrict Ω] (extWkpJetOf h).jet α)
    {α : MultiIndex n} (hα : α.length ≤ k - 1) :
    eLpNorm ((extWkpJetOf h).jet α) ⊤ (volume.restrict Ω) ≤ supNormOn Ω (iterDeriv vtilde α) := by
  have hαk : α.length ≤ k := by omega
  have hmeas : AEStronglyMeasurable (iterDeriv vtilde α) (volume.restrict Ω) :=
    ((extWkpJetOf h).memLp α hαk).aestronglyMeasurable.congr (hjet α hα).symm
  rw [← eLpNorm_congr_ae (hjet α hα)]
  exact eLpNorm_top_le_supNormOn hΩ.measurableSet hmeas

/-- `|α| = k` 的项：写 `α = i :: β`（`|β| = k-1`），用块 2 的 B′。 -/
theorem wkInf_jet_eLpNorm_le_holderSeminorm {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {k : ℕ} (hk : 1 ≤ k) {u vtilde : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : extMemWkpOnLoc ⊤ k Ω u)
    (hlip : ∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn Ω (iterDeriv vtilde α))
    (hjet : ∀ α : MultiIndex n, α.length ≤ k - 1 →
      iterDeriv vtilde α =ᵐ[volume.restrict Ω] (extWkpJetOf h).jet α)
    {i : Fin n} {β : MultiIndex n} (hβ : β.length = k - 1) :
    eLpNorm ((extWkpJetOf h).jet (i :: β)) ⊤ (volume.restrict Ω)
      ≤ holderSeminorm Ω 1 (iterDeriv vtilde β) := by
  have hβk : β.length ≤ k - 1 := le_of_eq hβ
  have hlen : (i :: β).length ≤ k := by simp only [List.length_cons]; omega
  have hstep : extHasWeakDerivOn ((extWkpJetOf h).jet β) ((extWkpJetOf h).jet (i :: β)) Ω i :=
    (extWkpJetOf h).step β i hlen
  have hcongr : extHasWeakDerivOn (iterDeriv vtilde β) ((extWkpJetOf h).jet (i :: β)) Ω i :=
    extHasWeakDerivOn.congr_restrict (hjet β hβk).symm (Filter.EventuallyEq.refl _ _) hstep
  have hLI : LocallyIntegrableOn ((extWkpJetOf h).jet (i :: β)) Ω :=
    ext_locallyIntegrableOn_of_memLp ((extWkpJetOf h).memLp _ hlen) le_top
  exact eLpNorm_top_weakDeriv_le_lipschitz hΩ (hlip β hβk) hLI hcongr

/-! ## `listsUpTo` 的基数 -/


theorem card_listsUpTo (k : ℕ) :
    (listsUpTo (n := n) k).card = ∑ m ∈ Finset.range (k + 1), n ^ m := by
  rw [listsUpTo, Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun m _ => card_listsLen m)
  · intro m _ m' _ hne
    refine Finset.disjoint_left.mpr ?_
    intro l hl hl'
    rw [mem_listsLen] at hl hl'
    exact hne (hl.symm.trans hl')

/-- 算术恒等式：`∑_{m<j+2} n^m = n * ∑_{m<j+1} n^m + 1`。 -/
theorem sum_range_mul_succ (j : ℕ) :
    ∑ m ∈ Finset.range (j + 1 + 1), n ^ m = n * (∑ m ∈ Finset.range (j + 1), n ^ m) + 1 := by
  conv_lhs => rw [Finset.sum_range_succ' (fun m => n ^ m) (j + 1)]
  rw [Finset.mul_sum, pow_zero]
  have h1 : ∀ m : ℕ, n * n ^ m = n ^ (m + 1) := fun m => by rw [pow_succ]; ring
  simp only [h1]

theorem card_listsUpTo_succ (j : ℕ) :
    (listsUpTo (n := n) (j + 1)).card = n * (listsUpTo (n := n) j).card + 1 := by
  rw [card_listsUpTo, card_listsUpTo]
  exact sum_range_mul_succ (n := n) j

/-- **`#listsUpTo k = cLipConst k`**（`k ≥ 1`）。 -/
theorem card_listsUpTo_le_cLipConst {k : ℕ} (hk : 1 ≤ k) :
    ((listsUpTo (n := n) k).card : ℝ≥0∞) ≤ cLipConst (n := n) k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 : (listsUpTo (n := n) (j + 1)).card = n * (listsUpTo (n := n) j).card + 1 :=
    card_listsUpTo_succ (n := n) j
  have h2 : cLipConst (n := n) (j + 1)
      = (n : ℝ≥0∞) * ((listsUpTo (n := n) j).card : ℝ≥0∞) + 1 := by
    rw [cLipConst_def, show j + 1 - 1 = j from by omega]
  rw [h1, h2]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  exact le_rfl

/-! ## 主定理（右向） -/

set_option maxHeartbeats 2000000 in
theorem wkpENormLoc_le_cLipNorm {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {k : ℕ} (hk : 1 ≤ k) {u vtilde : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : extMemWkpOnLoc ⊤ k Ω u)
    (hlip : ∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn Ω (iterDeriv vtilde α))
    (hjet : ∀ α : MultiIndex n, α.length ≤ k - 1 →
      iterDeriv vtilde α =ᵐ[volume.restrict Ω] (extWkpJetOf h).jet α) :
    wkpENormLoc ⊤ k Ω u h ≤ cLipConst (n := n) k * cLipNorm k Ω vtilde := by
  classical
  rw [wkpENormLoc_eq_jet hΩ le_top h (extWkpJetOf h), wkpENormLocJet, cLipNorm_def]
  have hterm : ∀ α ∈ listsUpTo (n := n) k,
      eLpNorm ((extWkpJetOf h).jet α) ⊤ (volume.restrict Ω)
        ≤ (∑ α ∈ listsUpTo (n := n) (k - 1), supNormOn Ω (iterDeriv vtilde α))
          + ∑ α ∈ (listsUpTo (n := n) (k - 1)).filter (fun α => α.length = k - 1),
              holderSeminorm Ω 1 (iterDeriv vtilde α) := by
    intro α hα
    have hαk : α.length ≤ k := mem_listsUpTo.mp hα
    rcases lt_or_eq_of_le hαk with hlt | heq
    · have hα' : α.length ≤ k - 1 := by omega
      have hA := wkInf_jet_eLpNorm_le_supNormOn hΩ h hjet hα'
      have hB : supNormOn Ω (iterDeriv vtilde α)
          ≤ ∑ α ∈ listsUpTo (n := n) (k - 1), supNormOn Ω (iterDeriv vtilde α) :=
        Finset.single_le_sum (f := fun α : MultiIndex n => supNormOn Ω (iterDeriv vtilde α))
          (fun _ _ => bot_le) (mem_listsUpTo.mpr hα')
      exact hA.trans (hB.trans le_self_add)
    · have hne : α ≠ [] := by rintro rfl; simp only [List.length_nil] at heq; omega
      have hβ : α.tail.length = k - 1 := by rw [List.length_tail, heq]
      rw [← List.cons_head_tail hne]
      have hA := wkInf_jet_eLpNorm_le_holderSeminorm hΩ hk h hlip hjet
        (i := α.head hne) (β := α.tail) hβ
      have hB : holderSeminorm Ω 1 (iterDeriv vtilde α.tail)
          ≤ ∑ β ∈ (listsUpTo (n := n) (k - 1)).filter (fun β => β.length = k - 1),
              holderSeminorm Ω 1 (iterDeriv vtilde β) :=
        Finset.single_le_sum (f := fun β : MultiIndex n => holderSeminorm Ω 1 (iterDeriv vtilde β))
          (fun _ _ => bot_le) (Finset.mem_filter.mpr ⟨mem_listsUpTo.mpr (by omega), hβ⟩)
      exact hA.trans (hB.trans le_add_self)
  calc ∑ α ∈ listsUpTo (n := n) k, eLpNorm ((extWkpJetOf h).jet α) ⊤ (volume.restrict Ω)
      ≤ ∑ _α ∈ listsUpTo (n := n) k,
          ((∑ α ∈ listsUpTo (n := n) (k - 1), supNormOn Ω (iterDeriv vtilde α))
            + ∑ α ∈ (listsUpTo (n := n) (k - 1)).filter (fun α => α.length = k - 1),
                holderSeminorm Ω 1 (iterDeriv vtilde α)) := Finset.sum_le_sum hterm
    _ = ((listsUpTo (n := n) k).card : ℝ≥0∞) *
          ((∑ α ∈ listsUpTo (n := n) (k - 1), supNormOn Ω (iterDeriv vtilde α))
            + ∑ α ∈ (listsUpTo (n := n) (k - 1)).filter (fun α => α.length = k - 1),
                holderSeminorm Ω 1 (iterDeriv vtilde α)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ cLipConst k *
          ((∑ α ∈ listsUpTo (n := n) (k - 1), supNormOn Ω (iterDeriv vtilde α))
            + ∑ α ∈ (listsUpTo (n := n) (k - 1)).filter (fun α => α.length = k - 1),
                holderSeminorm Ω 1 (iterDeriv vtilde α)) :=
        mul_le_mul_of_nonneg_right (card_listsUpTo_le_cLipConst (n := n) hk) zero_le


/-- **连续函数的逐点值被开集上的 `L^∞` 半范数控制**（一般 `n` 的最简版）。

与 `Trace/BoundaryTools.lean` 的 `bnd_enorm_le_eLpNorm_top_of_isOpen` 相比，
这里只假设 `ContinuousOn f U`（而非全局连续），并用 `𝓝 x` 的球描述代替全局开集。 -/
theorem eNorm_le_eLpNorm_top_of_isOpen {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ‖f x‖ₑ ≤ eLpNorm f ⊤ (volume.restrict U) := by
  classical
  have hmeas : AEStronglyMeasurable f (volume.restrict U) :=
    hf.aestronglyMeasurable hU.measurableSet
  rw [eLpNorm_exponent_top hmeas, eLpNormEssSup_eq_essSup_eNorm]
  set M : ℝ≥0∞ := essSup (fun y => ‖f y‖ₑ) (volume.restrict U) with hM
  have hae : ∀ᵐ y ∂(volume.restrict U), ‖f y‖ₑ ≤ M := by
    rw [hM]
    exact ae_le_essSup (f := fun y => ‖f y‖ₑ)
      ⟨⊤, Filter.Eventually.of_forall (fun _ => le_top)⟩
  have hzero : (volume.restrict U) {y : EuclideanSpace ℝ (Fin n) | ¬ ‖f y‖ₑ ≤ M} = 0 :=
    MeasureTheory.ae_iff.mp hae
  have hset : {y : EuclideanSpace ℝ (Fin n) | ¬ ‖f y‖ₑ ≤ M} = {y | M < ‖f y‖ₑ} := by
    ext y
    simp only [Set.mem_ofPred_eq, not_le]
  by_contra hcon
  have hxlt : M < ‖f x‖ₑ := not_le.mp hcon
  obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hU x hx
  -- `‖f ·‖ₑ` 在 `x` 处连续
  have hcontAt : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) => ‖f y‖ₑ) x := by
    have h1 : (fun y : EuclideanSpace ℝ (Fin n) => ‖f y‖ₑ)
        = fun y => ENNReal.ofReal |f y| := funext fun y => Real.eNorm_eq_ofReal_abs (f y)
    rw [h1]
    exact ENNReal.continuous_ofReal.continuousAt.comp
      (hf.continuousAt (hU.mem_nhds hx)).abs
  have hev : ∀ᶠ y in 𝓝 x, M < ‖f y‖ₑ := (tendsto_order.1 hcontAt).1 M hxlt
  obtain ⟨r', hr'0, hr'sub⟩ :=
    Metric.mem_nhds_iff.mp (show {y : EuclideanSpace ℝ (Fin n) | M < ‖f y‖ₑ} ∈ 𝓝 x from hev)
  -- `ball x (min r r')` 既落在 `U` 内、又落在 `{M < ‖f ·‖ₑ}` 内
  have hb : Metric.ball x (min r r')
      ⊆ {y : EuclideanSpace ℝ (Fin n) | M < ‖f y‖ₑ} ∩ U := by
    intro y hy
    exact ⟨hr'sub (Metric.ball_subset_ball (min_le_right _ _) hy),
      hrU (Metric.ball_subset_ball (min_le_left _ _) hy)⟩
  have hpos : volume ({y : EuclideanSpace ℝ (Fin n) | M < ‖f y‖ₑ} ∩ U) ≠ 0 := by
    have h1 : (0 : ℝ≥0∞) < volume (Metric.ball x (min r r')) :=
      Metric.measure_ball_pos volume x (lt_min hr0 hr'0)
    exact ne_of_gt (lt_of_lt_of_le h1 (measure_mono hb))
  have hzero' : volume ({y : EuclideanSpace ℝ (Fin n) | M < ‖f y‖ₑ} ∩ U) = 0 := by
    have h := hzero
    rw [hset, Measure.restrict_apply' hU.measurableSet] at h
    exact h
  exact hpos hzero'

/-- **`supNormOn U f ≤ eLpNorm f ⊤ (volume.restrict U)`**（`U` 开、`f` 在 `U` 上连续）。 -/
theorem supNormOn_le_eLpNorm_top {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f U) :
    supNormOn U f ≤ eLpNorm f ⊤ (volume.restrict U) := by
  rw [supNormOn]
  refine iSup_le (fun x => ?_)
  rw [← Real.eNorm_eq_ofReal_abs]
  exact eNorm_le_eLpNorm_top_of_isOpen hU hf x.2


/-- **`supNormOn` 项**：`|α| ≤ k-1` 时 `supNormOn Ω (iterDeriv ṽ α) ≤ eLpNorm (jet α) ⊤ (restrict Ω)`。

用块 4 第 1 步的桥 `supNormOn_le_eLpNorm_top`（`iterDeriv ṽ α` 在 `Ω` 上连续，
由 `LocallyLipschitzOn.continuousOn`）+ A 段的射流 a.e. 等式。 -/
theorem supNormOn_iterDeriv_le_eLpNorm_jet {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {k : ℕ} {u vtilde : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : extMemWkpOnLoc ⊤ k Ω u)
    (hlip : ∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn Ω (iterDeriv vtilde α))
    (hjet : ∀ α : MultiIndex n, α.length ≤ k - 1 →
      iterDeriv vtilde α =ᵐ[volume.restrict Ω] (extWkpJetOf h).jet α)
    {α : MultiIndex n} (hα : α.length ≤ k - 1) :
    supNormOn Ω (iterDeriv vtilde α) ≤ eLpNorm ((extWkpJetOf h).jet α) ⊤ (volume.restrict Ω) := by
  refine (supNormOn_le_eLpNorm_top hΩ (hlip α hα).continuousOn).trans ?_
  exact le_of_eq (eLpNorm_congr_ae (hjet α hα))


set_option maxHeartbeats 2000000 in
/-- **块 4 装配**：`cLipNorm k Ω ṽ ≤ cLipConst k * wkpENormLoc ⊤ k Ω u h`。

粗放链（不做不交性、`k = 1` 不单列分支）：
`cLipNorm = S + H ≤ W + (#F * n) * W = (1 + #F * n) * W ≤ (1 + #L * n) * W = cLipConst k * W`。

注意这里对 `H` 的每一项粗放到 `n • W`（`n` 个最高阶和项各自 ≤ `W`），
所以**不需要** `{(i::β)}` 与 `listsUpTo k` 最高层的双射，也**不需要** `n ≥ 1`。 -/
theorem cLipNorm_le_cLipConst_mul_wkpENormLoc
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {k : ℕ} (hk : 1 ≤ k)
    {u vtilde : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : extMemWkpOnLoc ⊤ k Ω u)
    (hlip : ∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn Ω (iterDeriv vtilde α))
    (hjet : ∀ α : MultiIndex n, α.length ≤ k - 1 →
      iterDeriv vtilde α =ᵐ[volume.restrict Ω] (extWkpJetOf h).jet α)
    (hhs : ∀ β : MultiIndex n, β.length = k - 1 →
      holderSeminorm Ω 1 (iterDeriv vtilde β)
        ≤ ∑ i : Fin n, eLpNorm ((extWkpJetOf h).jet (i :: β)) ⊤ (volume.restrict Ω)) :
    cLipNorm k Ω vtilde ≤ cLipConst (n := n) k * wkpENormLoc ⊤ k Ω u h := by
  classical
  rw [wkpENormLoc_eq_jet hΩ le_top h (extWkpJetOf h), wkpENormLocJet, cLipNorm_def]
  set Wv : ℝ≥0∞ := ∑ α ∈ listsUpTo (n := n) k,
    eLpNorm ((extWkpJetOf h).jet α) ⊤ (volume.restrict Ω) with hW
  set Lv : ℕ := (listsUpTo (n := n) (k - 1)).card with hL
  set Fv : Finset (MultiIndex n) :=
    (listsUpTo (n := n) (k - 1)).filter (fun α => α.length = k - 1) with hF
  have hFle : Fv.card ≤ Lv := by
    rw [hF, hL]
    exact Finset.card_filter_le _ _
  -- 单项 ≤ `Wv`
  have hsingle : ∀ β ∈ listsUpTo (n := n) k,
      eLpNorm ((extWkpJetOf h).jet β) ⊤ (volume.restrict Ω) ≤ Wv := by
    intro β hβ
    rw [hW]
    exact Finset.single_le_sum (f := fun β : MultiIndex n =>
      eLpNorm ((extWkpJetOf h).jet β) ⊤ (volume.restrict Ω)) (fun _ _ => bot_le) hβ
  -- `S ≤ Wv`
  have hS : (∑ α ∈ listsUpTo (n := n) (k - 1), supNormOn Ω (iterDeriv vtilde α)) ≤ Wv := by
    refine (Finset.sum_le_sum (fun α hα =>
      supNormOn_iterDeriv_le_eLpNorm_jet hΩ h hlip hjet (mem_listsUpTo.mp hα))).trans ?_
    rw [hW]
    exact Finset.sum_le_sum_of_subset_of_nonneg (listsUpTo_mono (by omega))
      (fun _ _ _ => (bot_le : (0 : ℝ≥0∞) ≤ _))
  -- `H ≤ (#Fv * n) * Wv`
  have hstep : ∀ α ∈ Fv,
      (∑ i : Fin n, eLpNorm ((extWkpJetOf h).jet (i :: α)) ⊤ (volume.restrict Ω))
        ≤ (n : ℝ≥0∞) * Wv := by
    intro α hα
    have hmem : ∀ i : Fin n, (i :: α) ∈ listsUpTo (n := n) k := by
      intro i
      refine mem_listsUpTo.mpr ?_
      simp only [List.length_cons]
      have := (Finset.mem_filter.mp hα).2
      omega
    calc (∑ i : Fin n, eLpNorm ((extWkpJetOf h).jet (i :: α)) ⊤ (volume.restrict Ω))
        ≤ ∑ _i : Fin n, Wv := Finset.sum_le_sum (fun i _ => hsingle _ (hmem i))
      _ = n • Wv := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = (n : ℝ≥0∞) * Wv := nsmul_eq_mul _ _
  have hH : (∑ α ∈ Fv, holderSeminorm Ω 1 (iterDeriv vtilde α))
      ≤ (Fv.card : ℝ≥0∞) * ((n : ℝ≥0∞) * Wv) := by
    refine (Finset.sum_le_sum (fun α hα => hhs α (Finset.mem_filter.mp hα).2)).trans ?_
    calc (∑ α ∈ Fv, ∑ i : Fin n,
            eLpNorm ((extWkpJetOf h).jet (i :: α)) ⊤ (volume.restrict Ω))
        ≤ ∑ _α ∈ Fv, (n : ℝ≥0∞) * Wv := Finset.sum_le_sum hstep
      _ = (Fv.card : ℝ≥0∞) * ((n : ℝ≥0∞) * Wv) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc (∑ α ∈ listsUpTo (n := n) (k - 1), supNormOn Ω (iterDeriv vtilde α))
        + ∑ α ∈ Fv, holderSeminorm Ω 1 (iterDeriv vtilde α)
      ≤ Wv + (Fv.card : ℝ≥0∞) * ((n : ℝ≥0∞) * Wv) := add_le_add hS hH
    _ = (1 + (Fv.card : ℝ≥0∞) * (n : ℝ≥0∞)) * Wv := by ring
    _ ≤ (1 + (Lv : ℝ≥0∞) * (n : ℝ≥0∞)) * Wv := by
        gcongr
    _ = ((n : ℝ≥0∞) * (Lv : ℝ≥0∞) + 1) * Wv := by rw [mul_comm (Lv : ℝ≥0∞), add_comm]
    _ = cLipConst (n := n) k * Wv := by rw [cLipConst_def, hL]


set_option maxHeartbeats 2000000 in
/-- **`holderSeminorm` 项**：`Ω` 凸开、`g` 在 `Ω` 上局部 Lipschitz、`gs i` 是 `g` 沿 `eᵢ` 的
局部弱导数且都在 `L^∞(Ω)` 中，则 `[g]_{C^{0,1}(Ω)} ≤ ∑ i, ‖gs i‖_{L^∞(Ω)}`。

证明用**线段加厚**绕开「局部 Lipschitz + 弱导数 ⟹ 经典可微」（Rademacher/ACL）：
对一对 `x ≠ y ∈ Ω`，线段 `S = [x,y]` 紧且 `⊆ Ω`（凸性），取 `δ > 0` 使
`cthickening δ S ⊆ Ω`，令 `W := thickening (δ/2) S`（开、凸、`closure W ⊆ cthickening δ S ⊆ Ω` 紧）。
对 `W` 用 `ext_exists_lipschitz_rep_of_convex`（弱导数 a.e. 有界 ⟹ Lipschitz 代表元），
得 `v` 以 `∑ L i` 为 Lipschitz 常数、`v =ᵐ g` 于 `W`；`v` 与 `g` 都在 `W` 上连续，
故 `v = g` 逐点于 `W`，于是 `|g x - g y| ≤ (∑ L i)‖x - y‖`。 -/
theorem holderSeminorm_le_sum_eLpNorm
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LocallyLipschitzOn Ω g)
    {gs : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgsLI : ∀ i, LocallyIntegrableOn (gs i) Ω)
    (hwk : ∀ i, extHasWeakDerivOn g (gs i) Ω i)
    (hmem : ∀ i, MemLp (gs i) ⊤ (volume.restrict Ω)) :
    holderSeminorm Ω 1 g ≤ ∑ i : Fin n, eLpNorm (gs i) ⊤ (volume.restrict Ω) := by
  classical
  set M : ℝ := ∑ i, (eLpNorm (gs i) ⊤ (volume.restrict Ω)).toReal with hM
  have hR : (∑ i : Fin n, eLpNorm (gs i) ⊤ (volume.restrict Ω)) = ENNReal.ofReal M := by
    rw [hM, ENNReal.ofReal_sum_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
    exact (Finset.sum_congr rfl
      (fun i _ => ENNReal.ofReal_toReal (ne_of_lt (hmem i).eLpNorm_lt_top))).symm
  have key : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → |g x - g y| ≤ M * ‖x - y‖ := by
    intro x hx y hy hxy
    have hnorm : (0 : ℝ) < ‖x - y‖ := by
      rw [norm_pos_iff]; exact sub_ne_zero.mpr hxy
    set S : Set (EuclideanSpace ℝ (Fin n)) := segment ℝ x y with hSdef
    have hSconv : Convex ℝ S := by
      rw [hSdef, ← convexHull_pair (𝕜 := ℝ) x y]
      exact convex_convexHull ℝ {x, y}
    have hxS : x ∈ S := by rw [hSdef]; exact left_mem_segment ℝ x y
    have hyS : y ∈ S := by rw [hSdef]; exact right_mem_segment ℝ x y
    have hSΩ : S ⊆ Ω := by rw [hSdef]; exact hΩc.segment_subset hx hy
    have hSc : IsCompact S := by
      rw [hSdef, segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    obtain ⟨δ, hδ0, hδU⟩ := hSc.exists_cthickening_subset_open hΩ hSΩ
    set W : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening (δ / 2) S with hWdef
    have hWo : IsOpen W := Metric.isOpen_thickening
    have hWc : Convex ℝ W := by
      rintro a ha b hb s t hs ht hst
      obtain ⟨a', ha', had⟩ := Metric.mem_thickening_iff.mp ha
      obtain ⟨b', hb', hbd⟩ := Metric.mem_thickening_iff.mp hb
      refine Metric.mem_thickening_iff.mpr ⟨s • a' + t • b', hSconv ha' hb' hs ht hst, ?_⟩
      have hvec : s • a + t • b - (s • a' + t • b') = s • (a - a') + t • (b - b') := by
        module
      calc dist (s • a + t • b) (s • a' + t • b')
          = ‖s • (a - a') + t • (b - b')‖ := by rw [dist_eq_norm, hvec]
        _ ≤ ‖s • (a - a')‖ + ‖t • (b - b')‖ := norm_add_le _ _
        _ = s * dist a a' + t * dist b b' := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht,
              dist_eq_norm, dist_eq_norm]
        _ < s * (δ / 2) + t * (δ / 2) := by
            rcases eq_or_lt_of_le hs with hs0 | hspos
            · have ht1 : t = 1 := by linarith
              rw [← hs0, ht1, zero_mul, one_mul, zero_add]
              simpa using hbd
            · have h1 := mul_lt_mul_of_pos_left had hspos
              have h2 : t * dist b b' ≤ t * (δ / 2) := by
                rcases eq_or_lt_of_le ht with ht0 | htpos
                · rw [← ht0]; simp
                · exact (mul_lt_mul_of_pos_left hbd htpos).le
              have h3 : s * (δ / 2) + t * (δ / 2) = δ / 2 := by
                rw [← add_mul, hst, one_mul]
              linarith
        _ = δ / 2 := by rw [← add_mul, hst, one_mul]
    have hWclos : closure W ⊆ Ω :=
      ((Metric.closure_thickening_subset_cthickening (δ / 2) S).trans
        (Metric.cthickening_mono (by linarith : δ / 2 ≤ δ) S)).trans hδU
    have hWΩ : W ⊆ Ω := subset_closure.trans hWclos
    have hWk : IsCompact (closure W) :=
      hSc.cthickening.of_isClosed_subset isClosed_closure
        ((Metric.closure_thickening_subset_cthickening (δ / 2) S).trans
          (Metric.cthickening_mono (by linarith : δ / 2 ≤ δ) S))
    have hmonoM : (volume.restrict W : Measure (EuclideanSpace ℝ (Fin n)))
        ≤ volume.restrict Ω :=
      Measure.restrict_mono (s := W) (s' := Ω) (μ := volume) (ν := volume) hWΩ le_rfl
    set Lf : Fin n → ℝ≥0 := fun i =>
      ⟨(eLpNorm (gs i) ⊤ (volume.restrict W)).toReal, ENNReal.toReal_nonneg⟩ with hLf
    have hLaes : ∀ i, ∀ᵐ z ∂(volume.restrict W), ‖gs i z‖ ≤ ((Lf i : ℝ≥0) : ℝ) := by
      intro i
      exact lipRep_ae_le_toReal_eLpNorm_top ((hmem i).mono_measure hmonoM)
    obtain ⟨v, hvLip, hvae⟩ := ext_exists_lipschitz_rep_of_convex hΩ hWo hWc hWk hWclos
      (hg.continuousOn.locallyIntegrableOn hΩ.measurableSet) hgsLI hwk hLaes
    have hgcont : ContinuousOn g W := hg.continuousOn.mono hWΩ
    have hveq : ∀ z ∈ W, v z = g z := by
      intro z hz
      by_contra hne
      have hcont : ContinuousAt (fun w => v w - g w) z :=
        hvLip.continuous.continuousAt.sub (hgcont.continuousAt (hWo.mem_nhds hz))
      have hne' : (fun w => v w - g w) z ≠ 0 := sub_ne_zero.mpr hne
      obtain ⟨r, hr0, hrsub⟩ := Metric.mem_nhds_iff.mp (hcont.eventually_ne hne')
      obtain ⟨r0, hr00, hr0W⟩ := Metric.isOpen_iff.mp hWo z hz
      have hball' : Metric.ball z (min r0 r)
          ⊆ {w : EuclideanSpace ℝ (Fin n) | v w - g w ≠ 0} :=
        (Metric.ball_subset_ball (min_le_right _ _)).trans hrsub
      have hae0 : (volume.restrict W) {w : EuclideanSpace ℝ (Fin n) | v w - g w ≠ 0} = 0 := by
        simpa only [sub_ne_zero, ne_eq] using (MeasureTheory.ae_iff.mp hvae)
      have hpos : (0 : ℝ≥0∞) < (volume.restrict W)
          {w : EuclideanSpace ℝ (Fin n) | v w - g w ≠ 0} := by
        have h1 : (0 : ℝ≥0∞) < volume (Metric.ball z (min r0 r)) :=
          Metric.measure_ball_pos volume z (lt_min hr00 hr0)
        have h2 : volume (Metric.ball z (min r0 r))
            ≤ (volume.restrict W) {w : EuclideanSpace ℝ (Fin n) | v w - g w ≠ 0} := by
          rw [Measure.restrict_apply' hWo.measurableSet]
          exact measure_mono
            (fun w hw => ⟨hball' hw, hr0W (Metric.ball_subset_ball (min_le_left _ _) hw)⟩)
        exact lt_of_lt_of_le h1 h2
      exact absurd hae0 (ne_of_gt hpos)
    have hxW : x ∈ W :=
      Metric.mem_thickening_iff.mpr ⟨x, hxS, by rw [dist_self]; linarith⟩
    have hyW : y ∈ W :=
      Metric.mem_thickening_iff.mpr ⟨y, hyS, by rw [dist_self]; linarith⟩
    have hLip := hvLip.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at hLip
    rw [show g x = v x from (hveq x hxW).symm, show g y = v y from (hveq y hyW).symm]
    refine hLip.trans ?_
    have hcoe : (((∑ i, Lf i : ℝ≥0)) : ℝ)
        = ∑ i, (eLpNorm (gs i) ⊤ (volume.restrict W)).toReal := by
      rw [NNReal.coe_sum]
      rfl
    rw [hcoe, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum (fun i _ => ENNReal.toReal_mono (ne_of_lt (hmem i).eLpNorm_lt_top)
        (eLpNorm_mono_measure (gs i) hmonoM))) (norm_nonneg _)
  unfold holderSeminorm
  refine sSup_le (fun a ha => ?_)
  obtain ⟨r, hr, rfl⟩ := ha
  obtain ⟨x, hx, y, hy, hxy, rfl⟩ := hr
  rw [hR]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_one, div_le_iff₀ (by rw [norm_pos_iff]; exact sub_ne_zero.mpr hxy)]
  exact key x hx y hy hxy


/-- **块 4（左向）**：`cLipNorm k Ω ṽ ≤ cLipConst k * wkpENormLoc ⊤ k Ω u h`。

由 `cLipNorm_le_cLipConst_mul_wkpENormLoc`（装配）+ 对每个 `|β| = k-1` 用
`holderSeminorm_le_sum_eLpNorm`（线段加厚 + Lipschitz 代表元）。 -/
theorem cLipNorm_le_wkpENormLoc [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) {k : ℕ} (hk : 1 ≤ k)
    {u vtilde : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : extMemWkpOnLoc ⊤ k Ω u)
    (hlip : ∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn Ω (iterDeriv vtilde α))
    (hjet : ∀ α : MultiIndex n, α.length ≤ k - 1 →
      iterDeriv vtilde α =ᵐ[volume.restrict Ω] (extWkpJetOf h).jet α) :
    cLipNorm k Ω vtilde ≤ cLipConst (n := n) k * wkpENormLoc ⊤ k Ω u h := by
  refine cLipNorm_le_cLipConst_mul_wkpENormLoc hΩ hk h hlip hjet (fun β hβ => ?_)
  have hβk : β.length ≤ k - 1 := le_of_eq hβ
  have hlen : ∀ i : Fin n, (i :: β).length ≤ k := by
    intro i
    simp only [List.length_cons]
    omega
  refine holderSeminorm_le_sum_eLpNorm hΩ hΩc (hlip β hβk) (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · exact ext_locallyIntegrableOn_of_memLp ((extWkpJetOf h).memLp _ (hlen i)) le_top
  · exact extHasWeakDerivOn.congr_restrict (hjet β hβk).symm (Filter.EventuallyEq.refl _ _)
      ((extWkpJetOf h).step β i (hlen i))
  · exact (extWkpJetOf h).memLp _ (hlen i)

end LeanProject.PDE
