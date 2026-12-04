import Mathlib
import MathNote.PDE.Inequalities.Inequalities
import MathNote.PDE.Approximation.CompositionSobolev
import MathNote.PDE.WeakDeriv.MultiUniqueness

/-!
# 复合函数的 `Lᵖ` 估计（M4 Step 4–5，`|α| = 1`）

把 Step 4 的逐点估计与凸性不等式合成，得到
`|D_i(u∘Φ)(x)|^p ≤ M^p n^{p-1} Σ_l |D_l u(Φ x)|^p`。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- **逐点 `Lᵖ` 估计（`|α| = 1`）**：

`|D_i(u∘Φ)(x)|^p ≤ M^p · n^{p-1} · Σ_l |D_l u(Φ x)|^p`

这是 Step 4 的逐点估计与凸性不等式（Step 5 开头）的合成。 -/
theorem ofReal_abs_rpow_comp_le {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (hu : DifferentiableAt ℝ u (Φ x)) (hΦ : DifferentiableAt ℝ Φ x)
    {p : ℝ} (hp : 1 ≤ p) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ‖(fderiv ℝ Φ x) (EuclideanSpace.single i 1)‖ ≤ M) :
    ENNReal.ofReal (|(fderiv ℝ (fun x => u (Φ x)) x) (EuclideanSpace.single i 1)| ^ p)
      ≤ ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1))
        * ∑ l, ENNReal.ofReal (|(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)| ^ p) := by
  set a : Fin n → ℝ := fun l => |(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)| with ha
  have ha0 : ∀ l, 0 ≤ a l := fun l => abs_nonneg _
  have h1 : |(fderiv ℝ (fun x => u (Φ x)) x) (EuclideanSpace.single i 1)| ≤ M * ∑ l, a l := by
    have h := abs_fderiv_comp_single_le x i hu hΦ
    rw [show (∑ l, |(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)|) = ∑ l, a l from rfl] at h
    exact h.trans (by gcongr)
  have key : |(fderiv ℝ (fun x => u (Φ x)) x) (EuclideanSpace.single i 1)| ^ p
      ≤ M ^ p * (n : ℝ) ^ (p - 1) * ∑ l, a l ^ p := by
    have h2 : |(fderiv ℝ (fun x => u (Φ x)) x) (EuclideanSpace.single i 1)| ^ p
        ≤ (M * ∑ l, a l) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) h1 (le_trans zero_le_one hp)
    have h3 : (M * ∑ l, a l) ^ p = M ^ p * (∑ l, a l) ^ p :=
      Real.mul_rpow hM0 (Finset.sum_nonneg fun l _ => ha0 l)
    have h4 : (∑ l, a l) ^ p ≤ ((n : ℝ)) ^ (p - 1) * ∑ l, a l ^ p := by
      have := rpow_univ_sum_le_card_mul_sum_rpow (f := a) hp ha0
      simpa using this
    rw [h3] at h2
    calc |(fderiv ℝ (fun x => u (Φ x)) x) (EuclideanSpace.single i 1)| ^ p
        ≤ M ^ p * (∑ l, a l) ^ p := h2
      _ ≤ M ^ p * ((n : ℝ) ^ (p - 1) * ∑ l, a l ^ p) := by gcongr
      _ = M ^ p * (n : ℝ) ^ (p - 1) * ∑ l, a l ^ p := by ring
  calc ENNReal.ofReal (|(fderiv ℝ (fun x => u (Φ x)) x) (EuclideanSpace.single i 1)| ^ p)
      ≤ ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1) * ∑ l, a l ^ p) :=
        ENNReal.ofReal_le_ofReal key
    _ = ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1))
          * ∑ l, ENNReal.ofReal (a l ^ p) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun l _ => by positivity)]
    _ = ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1))
          * ∑ l, ENNReal.ofReal (|(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)| ^ p) := rfl



/-- **`Lᵖ` 复合估计（`|α| = 1`，积分形式）**：

`∫_W |D_i(u∘Φ)|^p ≤ M^p n^{p-1} C Σ_l ∫_B |D_l u|^p`

这是 Step 5 中 `(eq:ch05-复合Lp)` 在 `|α| = 1` 时的形式：
逐点估计 → 凸性不等式 → 求和换序 → 变量替换。 -/
theorem lintegral_comp_deriv_le (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦdiff : ∀ x, DifferentiableAt ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)
    (hΨ : ∀ y ∈ Φ.symm.source, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm y) y)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (i : Fin n) {p : ℝ} (hp : 1 ≤ p) {C : ℝ≥0∞}
    (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ Φ.symm y).det| ≤ C)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hmeas : ∀ l, Measurable fun x => ENNReal.ofReal (|(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)| ^ p))
    (hM : ∀ x ∈ Φ.source, ‖(fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (EuclideanSpace.single i 1)‖ ≤ M) :
    ∫⁻ x in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun x => u (Φ x)) x) (EuclideanSpace.single i 1)| ^ p)
      ≤ ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C
        * ∑ l, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ u y) (EuclideanSpace.single l 1)| ^ p) := by
  have hsum : ∀ (t : Finset (Fin n)) (F : Fin n → EuclideanSpace ℝ (Fin n) → ℝ≥0∞),
      (∀ l, Measurable (F l)) →
      ∫⁻ x in Φ.source, (∑ l ∈ t, F l x) = ∑ l ∈ t, ∫⁻ x in Φ.source, F l x := by
    intro t F hF
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        simp only [Finset.sum_insert ha]
        rw [lintegral_add_left (hF a), ih]
  calc ∫⁻ x in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun x => u (Φ x)) x) (EuclideanSpace.single i 1)| ^ p)
      ≤ ∫⁻ x in Φ.source, ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1))
          * ∑ l, ENNReal.ofReal (|(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)| ^ p) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem Φ.open_source.measurableSet] with x hx
        exact ofReal_abs_rpow_comp_le x i ((hu.differentiable (by simp)).differentiableAt)
          (hΦdiff x) hp hM0 (hM x hx)
    _ = ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1))
          * ∫⁻ x in Φ.source, ∑ l, ENNReal.ofReal (|(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)| ^ p) :=
        lintegral_const_mul _ (Finset.measurable_sum _ (fun l _ => hmeas l))
    _ = ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1))
          * ∑ l, ∫⁻ x in Φ.source, ENNReal.ofReal (|(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)| ^ p) := by
        have hs := hsum Finset.univ
          (fun l x => ENNReal.ofReal (|(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)| ^ p))
          (fun l => hmeas l)
        rw [hs]
    _ ≤ ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1))
          * ∑ l, C * ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ u y) (EuclideanSpace.single l 1)| ^ p) := by
        gcongr with l
        exact lintegral_comp_pow_le Φ hΨ (fun y => (fderiv ℝ u y) (EuclideanSpace.single l 1))
          ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).measurable p hC
    _ = ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C
          * ∑ l, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ u y) (EuclideanSpace.single l 1)| ^ p) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [mul_assoc]


/-- **命题的 `k = 1` 情形（`W^{1,p}` 估计，`lintegral` 形式）**：

`∫_W |u∘Φ|^p + Σ_i ∫_W |D_i(u∘Φ)|^p ≤ K · (∫_B |u|^p + Σ_l ∫_B |D_l u|^p)`，
其中 `K = C + M^p n^{p-1} C n`。

这是 `(eq:ch05-复合估计)` 在 `k = 1` 时的形式：把 `|α| = 0` 与 `|α| = 1`
的两类估计相加。 -/
theorem lintegral_comp_w11_le (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦdiff : ∀ x, DifferentiableAt ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)
    (hΨ : ∀ y ∈ Φ.symm.source, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm y) y)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (humeas : Measurable u) {p : ℝ} (hp : 1 ≤ p) {C : ℝ≥0∞}
    (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ Φ.symm y).det| ≤ C)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hmeas : ∀ l, Measurable fun x => ENNReal.ofReal (|(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)| ^ p))
    (hM : ∀ x ∈ Φ.source, ∀ i, ‖(fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (EuclideanSpace.single i 1)‖ ≤ M) :
    (∫⁻ x in Φ.source, ENNReal.ofReal (|u (Φ x)| ^ p))
      + ∑ i, ∫⁻ x in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun x => u (Φ x)) x) (EuclideanSpace.single i 1)| ^ p)
    ≤ (C + ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C * (n : ℝ≥0∞))
        * ((∫⁻ y in Φ.target, ENNReal.ofReal (|u y| ^ p))
          + ∑ l, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ u y) (EuclideanSpace.single l 1)| ^ p)) := by
  set A : ℝ≥0∞ := ∫⁻ y in Φ.target, ENNReal.ofReal (|u y| ^ p) with hA
  set B : ℝ≥0∞ := ∑ l, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ u y) (EuclideanSpace.single l 1)| ^ p) with hB
  set K : ℝ≥0∞ := C + ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C * (n : ℝ≥0∞) with hK
  have hA' : ∫⁻ x in Φ.source, ENNReal.ofReal (|u (Φ x)| ^ p) ≤ C * A :=
    lintegral_comp_pow_le Φ hΨ u humeas p hC
  have hB' : ∑ i, ∫⁻ x in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun x => u (Φ x)) x) (EuclideanSpace.single i 1)| ^ p)
      ≤ K * B := by
    calc ∑ i, ∫⁻ x in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun x => u (Φ x)) x) (EuclideanSpace.single i 1)| ^ p)
        ≤ ∑ i, (ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C) * B := by
          apply Finset.sum_le_sum
          intro i _
          calc ∫⁻ x in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun x => u (Φ x)) x) (EuclideanSpace.single i 1)| ^ p)
              ≤ ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C
                  * ∑ l, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ u y) (EuclideanSpace.single l 1)| ^ p) :=
                lintegral_comp_deriv_le Φ hΦdiff hΨ hu i hp hC hM0 hmeas (fun x hx => hM x hx i)
            _ = (ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C) * B := by rw [hB]
      _ = (n : ℝ≥0∞) * ((ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C) * B) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (ENNReal.ofReal (M ^ p * (n : ℝ) ^ (p - 1)) * C * (n : ℝ≥0∞)) * B := by
          ring
      _ ≤ K * B := by gcongr; exact le_add_left le_rfl
  calc (∫⁻ x in Φ.source, ENNReal.ofReal (|u (Φ x)| ^ p))
        + ∑ i, ∫⁻ x in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun x => u (Φ x)) x) (EuclideanSpace.single i 1)| ^ p)
      ≤ C * A + K * B := add_le_add hA' hB'
    _ ≤ K * A + K * B := by gcongr; exact le_add_right le_rfl
    _ = K * (A + B) := by rw [mul_add]


/-- **`MemLp` 的 `lintegral` 形式**：`Lᵖ` 成员性等价于 `∫⁻ |f|^{p.toReal} < ∞`。 -/
theorem lintegral_rpow_abs_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p : ℝ≥0∞}
    (hp : p ≠ 0) (hptop : p ≠ ⊤)
    (hf : AEStronglyMeasurable f μ) (h : MemLp f p μ) :
    ∫⁻ x, ENNReal.ofReal (|f x| ^ p.toReal) ∂μ < ⊤ := by
  have hkey : eLpNorm f p μ = (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hptop hf
  have harg : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ = ∫⁻ x, ENNReal.ofReal (|f x| ^ p.toReal) ∂μ := by
    apply lintegral_congr
    intro x
    rw [Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]
  rw [harg] at hkey
  by_contra htop
  have htop' : (∫⁻ x, ENNReal.ofReal (|f x| ^ p.toReal) ∂μ) = ⊤ :=
    eq_top_iff.mpr (le_of_not_gt htop)
  rw [htop'] at hkey
  have hpos : (0 : ℝ) < 1 / p.toReal := by
    apply div_pos one_pos
    exact ENNReal.toReal_pos hp hptop
  have : (⊤ : ℝ≥0∞) ^ (1 / p.toReal) = ⊤ := ENNReal.top_rpow_of_pos hpos
  rw [this] at hkey
  change eLpNorm f p μ < ⊤ at h
  rw [hkey] at h
  exact absurd h (by simp)


/-- **光滑函数的经典偏导数在 `Lᵖ` 中**（若该函数属于 `W^{1,p}`）。

由弱导数唯一性：`W^{1,p}` 的弱导数代表与经典导数 a.e. 相等。 -/
theorem MemWkpOn.memLp_fderiv_single {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) {p : ℝ≥0∞} (h : MemWkpOn p 1 Ω u) (i : Fin n) :
    MemLp (fun y => (fderiv ℝ u y) (EuclideanSpace.single i 1)) p (volume.restrict Ω) := by
  obtain ⟨g, hg, hg_mem⟩ := h [i] (by simp)
  obtain ⟨h', hh', hhg⟩ := hg
  rw [show h' = u from hh'] at hhg
  have hcls : HasWeakDeriv u (fun y => (fderiv ℝ u y) (EuclideanSpace.single i 1)) i :=
    hasWeakDeriv_of_contDiff hu i
  have hae : (fun y => (fderiv ℝ u y) (EuclideanSpace.single i 1)) =ᵐ[volume] g :=
    hcls.ae_eq hhg
  rw [show MemLp (fun y => (fderiv ℝ u y) (EuclideanSpace.single i 1)) p (volume.restrict Ω)
      ↔ MemLp (fun y => (fderiv ℝ u y) (EuclideanSpace.single i 1)) p (volume.restrict Ω) from Iff.rfl]
  exact memLp_congr_ae (ae_restrict_of_ae hae) |>.mpr hg_mem


/-- **`lintegral` 形式推出 `MemLp`**（`lintegral_rpow_abs_lt_top` 的逆）。 -/
theorem memLp_of_lintegral_rpow_abs_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p : ℝ≥0∞}
    (hp : p ≠ 0) (hptop : p ≠ ⊤)
    (hf : AEStronglyMeasurable f μ)
    (h : ∫⁻ x, ENNReal.ofReal (|f x| ^ p.toReal) ∂μ < ⊤) : MemLp f p μ := by
  have harg : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ = ∫⁻ x, ENNReal.ofReal (|f x| ^ p.toReal) ∂μ := by
    apply lintegral_congr
    intro x
    rw [Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]
  have hkey : eLpNorm f p μ = (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hptop hf
  change eLpNorm f p μ < ⊤
  rw [hkey, harg]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) h.ne


/-- **命题的 `k = 1` 光滑情形**：若 `u` 光滑且属于 `W^{1,p}(B)`，则 `u∘Φ ∈ W^{1,p}(W)`。

弱导数由链式法则给出，`Lᵖ` 成员性由 `lintegral_comp_deriv_le` 的估计给出。 -/
theorem MemWkpOn.comp_one_of_contDiff (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    (hΨ : ∀ y ∈ Φ.symm.source, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm y) y)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (humeas : Measurable u)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {C : ℝ≥0∞} (hCtop : C ≠ ⊤)
    (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ Φ.symm y).det| ≤ C)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hmeas : ∀ l, Measurable fun x => ENNReal.ofReal (|(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)| ^ p.toReal))
    (hM : ∀ x ∈ Φ.source, ∀ i, ‖(fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (EuclideanSpace.single i 1)‖ ≤ M)
    (hW : AEStronglyMeasurable (fun y => u (Φ y)) (volume.restrict Φ.source))
    (hWg : ∀ l, AEStronglyMeasurable (fun x => (fderiv ℝ u (Φ x)) ((fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (EuclideanSpace.single l 1))) (volume.restrict Φ.source))
    (h : MemWkpOn p 1 Φ.target u) :
    MemWkpOn p 1 Φ.source (fun x => u (Φ x)) := by
  have hu_mem : MemLp u p (volume.restrict Φ.target) := by
    obtain ⟨g, hg, hgm⟩ := h [] (by simp)
    rwa [show g = u from hg] at hgm
  intro is his
  rcases is with _ | ⟨i, is'⟩
  · exact ⟨fun y => u (Φ y), rfl,
      memLp_comp Φ hΨ humeas hW hp0 hptop hC hCtop hu_mem⟩
  · cases is' with
    | nil =>
        refine ⟨fun x => (fderiv ℝ u (Φ x)) ((fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (EuclideanSpace.single i 1)),
          ⟨fun y => u (Φ y), rfl, hasWeakDeriv_comp_of_contDiff hu hΦ i⟩, ?_⟩
        apply memLp_of_lintegral_rpow_abs_lt_top (μ := volume.restrict Φ.source) hp0 hptop
        · exact hWg i
        · have hest := lintegral_comp_deriv_le Φ
            (fun x => (hΦ.differentiable (by simp)).differentiableAt) hΨ hu i
            (p := p.toReal) (by simpa using ENNReal.toReal_mono hptop hp1) hC hM0
            (fun l => hmeas l) (fun x hx => hM x hx i)
          have hpt : ∀ x, (fderiv ℝ (fun x => u (Φ x)) x) (EuclideanSpace.single i 1)
              = (fderiv ℝ u (Φ x)) ((fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (EuclideanSpace.single i 1)) := by
            intro x
            exact fderiv_comp_apply u (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x _
              ((hu.differentiable (by simp)).differentiableAt) ((hΦ.differentiable (by simp)).differentiableAt)
          have hleft : ∫⁻ x in Φ.source, ENNReal.ofReal (|(fderiv ℝ u (Φ x)) ((fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (EuclideanSpace.single i 1))| ^ p.toReal)
              = ∫⁻ x in Φ.source, ENNReal.ofReal (|(fderiv ℝ (fun x => u (Φ x)) x) (EuclideanSpace.single i 1)| ^ p.toReal) := by
            apply lintegral_congr
            intro x
            rw [hpt x]
          rw [hleft]
          refine hest.trans_lt ?_
          have hfin : ∀ l, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ u y) (EuclideanSpace.single l 1)| ^ p.toReal) < ⊤ :=
            fun l => lintegral_rpow_abs_lt_top hp0 hptop
              ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
              (MemWkpOn.memLp_fderiv_single hu h l)
          have hsum : ∑ l, ∫⁻ y in Φ.target, ENNReal.ofReal (|(fderiv ℝ u y) (EuclideanSpace.single l 1)| ^ p.toReal) < ⊤ :=
            ENNReal.sum_lt_top.mpr (fun l _ => hfin l)
          exact ENNReal.mul_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hCtop))
            hsum
    | cons j js =>
        simp only [List.length_cons] at his
        omega


/-- **命题的 `k = 1` 光滑情形（干净版）**：所有可测性条件由 `C^∞` 自动推出。 -/
theorem MemWkpOn.comp_one_of_contDiff' (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    (hΨ : ∀ y ∈ Φ.symm.source, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm y) y)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {C : ℝ≥0∞} (hCtop : C ≠ ⊤)
    (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ Φ.symm y).det| ≤ C)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Φ.source, ∀ i, ‖(fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (EuclideanSpace.single i 1)‖ ≤ M)
    (h : MemWkpOn p 1 Φ.target u) :
    MemWkpOn p 1 Φ.source (fun x => u (Φ x)) := by
  have humeas : Measurable u := hu.continuous.measurable
  have hW : AEStronglyMeasurable (fun y => u (Φ y)) (volume.restrict Φ.source) :=
    (hu.continuous.comp hΦ.continuous).aestronglyMeasurable
  have hmeas : ∀ l, Measurable fun x => ENNReal.ofReal (|(fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1)| ^ p.toReal) := by
    intro l
    have hc : Continuous fun x => (fderiv ℝ u (Φ x)) (EuclideanSpace.single l 1) :=
      ((hu.continuous_fderiv (by simp)).comp hΦ.continuous).clm_apply continuous_const
    have hr : Continuous fun x : ℝ => ENNReal.ofReal (|x| ^ p.toReal) :=
      ENNReal.continuous_ofReal.comp
        (continuous_abs.rpow_const (fun _ => Or.inr ENNReal.toReal_nonneg))
    exact (hr.comp hc).measurable
  have hWg : ∀ l, AEStronglyMeasurable (fun x => (fderiv ℝ u (Φ x)) ((fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (EuclideanSpace.single l 1))) (volume.restrict Φ.source) := by
    intro l
    have h1c : Continuous fun x => fderiv ℝ u (Φ x) :=
      (hu.continuous_fderiv (by simp)).comp hΦ.continuous
    have h2c : Continuous fun x => (fderiv ℝ (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) (EuclideanSpace.single l 1) :=
      (hΦ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (h1c.clm_apply h2c).aestronglyMeasurable
  exact MemWkpOn.comp_one_of_contDiff Φ hΦ hΨ hu humeas hp0 hp1 hptop hCtop hC hM0 hmeas hM hW hWg h


/-- 二阶 `iterDeriv` 与 `fderiv` 二阶导数的衔接。 -/
theorem iterDeriv_two_eq (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (l m : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    iterDeriv u [l, m] y
      = (fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1) := by
  simp only [iterDeriv]
  have hclm : fderiv ℝ (fun z => (fderiv ℝ u z) (EuclideanSpace.single m 1)) y
      = fun w => (fderiv ℝ (fderiv ℝ u) y w) (EuclideanSpace.single m 1) := by
    have h0 := fderiv_clm_apply (c := fun z => fderiv ℝ u z)
      (u := fun _ => (EuclideanSpace.single m 1)) (x := y)
      ((hu.fderiv_right (m := ↑(⊤ : ℕ∞)) (by simp)).differentiable (by simp) |>.differentiableAt)
      (differentiableAt_const _)
    rw [h0]
    funext w
    simp [ContinuousLinearMap.flip_apply]
  rw [hclm]

/-- **二阶导数的 `Lᵖ` 成员性**（光滑函数属于 `W^{2,p}` 时）。 -/
theorem MemWkpOn.memLp_fderiv_two {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) {p : ℝ≥0∞} (h : MemWkpOn p 2 Ω u) (l m : Fin n) :
    MemLp (fun y => (fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1))
      p (volume.restrict Ω) := by
  obtain ⟨g, hg, hgm⟩ := h [l, m] (by simp)
  have hcls : HasWeakDerivMulti u [l, m] (iterDeriv u [l, m]) := hasWeakDerivMulti_iterDeriv hu [l, m]
  have hae : iterDeriv u [l, m] =ᵐ[volume] g := hcls.ae_eq hg
  have hfun : (fun y => (fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single l 1)) (EuclideanSpace.single m 1))
      = iterDeriv u [l, m] := by
    funext y; exact (iterDeriv_two_eq u hu l m y).symm
  rw [hfun]
  exact (memLp_congr_ae (ae_restrict_of_ae hae)).mpr hgm



end LeanProject.PDE
