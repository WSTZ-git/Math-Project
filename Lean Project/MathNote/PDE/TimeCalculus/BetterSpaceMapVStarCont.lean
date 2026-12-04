import MathNote.PDE.TimeCalculus.BetterSpaceMapVStar

/-!
# `hN` / `hVstar` 的消去：可测性与可积性

接 `BetterSpaceMapVStar.lean`（两个 CLM `Φ`、`Ψ_i`）。

本文件交付：

* `aestronglyMeasurable_ospVStarRep_hmzHneg1Rep`：`hVstar`（逐 `α` 的 `V*` 值强可测性）；
* `memLp_hneg1ENorm_hmzHneg1Rep`：`hN`（逐 `α` 的 `H^{-1}` 范数 `L²` 可积性）。

两者都只用 `MemL2HmZeroTimeMeas Ω T m v`。关键是把 `hmzHneg1Rep` 的两个分支分别写成
`Φ (h1ZeroLp (D^α v t))` 与 `Ψ_i (h1ZeroLp (D^α v t))`（a.e. 意义下），再用
`Continuous.comp_aestronglyMeasurable`。`hN` 另需 `hneg1ENorm` 在这两类泛函上的连续性
（`Continuous` 由次可加性 + 定量上界得到）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE
namespace otherSpaces

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}

/-! ## 一、`hneg1ENorm` 的次可加性与 `weakPairing` 的逐点线性 -/

/-- **`hneg1ENorm` 次可加**：`‖f + g‖_{H^{-1}} ≤ ‖f‖_{H^{-1}} + ‖g‖_{H^{-1}}`。 -/
theorem hneg1ENorm_add_le (f g : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) :
    hneg1ENorm Ω (fun u => f u + g u) ≤ hneg1ENorm Ω f + hneg1ENorm Ω g := by
  refine sSup_le ?_
  rintro r ⟨u, hu, h1, rfl⟩
  have hf : ENNReal.ofReal |f u| ≤ hneg1ENorm Ω f := le_sSup ⟨u, hu, h1, rfl⟩
  have hg : ENNReal.ofReal |g u| ≤ hneg1ENorm Ω g := le_sSup ⟨u, hu, h1, rfl⟩
  calc ENNReal.ofReal |(fun u => f u + g u) u|
      = ENNReal.ofReal |f u + g u| := rfl
    _ ≤ ENNReal.ofReal (|f u| + |g u|) := ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = ENNReal.ofReal |f u| + ENNReal.ofReal |g u| :=
        ENNReal.ofReal_add (abs_nonneg (f u)) (abs_nonneg (g u))
    _ ≤ hneg1ENorm Ω f + hneg1ENorm Ω g := add_le_add hf hg

/-- `weakPairingH1Zero` 关于 `g` 可加（**任意** `w`，非成员时两边为 0）。 -/
theorem weakPairingH1Zero_add_g' {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hg₁ : MemLp g₁ 2 (volume.restrict Ω)) (hg₂ : MemLp g₂ 2 (volume.restrict Ω))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    weakPairingH1Zero Ω (g₁ + g₂) i w
      = weakPairingH1Zero Ω g₁ i w + weakPairingH1Zero Ω g₂ i w := by
  classical
  by_cases hw : MemWkpOn 2 1 Ω w
  · have hmem : MemLp (Classical.choose (hw [i] (length_singleton_le_one i))) 2
        (volume.restrict Ω) :=
      (Classical.choose_spec (hw [i] (length_singleton_le_one i))).2
    have h1 : Integrable
        (fun y => g₁ y * Classical.choose (hw [i] (length_singleton_le_one i)) y)
        (volume.restrict Ω) := hg₁.integrable_mul hmem
    have h2 : Integrable
        (fun y => g₂ y * Classical.choose (hw [i] (length_singleton_le_one i)) y)
        (volume.restrict Ω) := hg₂.integrable_mul hmem
    rw [weakPairingH1Zero_apply hw, weakPairingH1Zero_apply hw, weakPairingH1Zero_apply hw]
    rw [show (fun y => (g₁ + g₂) y * Classical.choose (hw [i] (length_singleton_le_one i)) y)
        = fun y => g₁ y * Classical.choose (hw [i] (length_singleton_le_one i)) y
            + g₂ y * Classical.choose (hw [i] (length_singleton_le_one i)) y from
      funext fun y => by simp only [Pi.add_apply, add_mul]]
    exact integral_add h1 h2
  · rw [weakPairingH1Zero, dite_eq_right hw, weakPairingH1Zero, dite_eq_right hw,
      weakPairingH1Zero, dite_eq_right hw]
    ring

/-- `weakPairingH1Zero` 关于 `g` 齐次（**任意** `w`）。 -/
theorem weakPairingH1Zero_smul_g' (c : ℝ) {g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (_hg : MemLp g 2 (volume.restrict Ω)) (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    weakPairingH1Zero Ω (c • g) i w = c * weakPairingH1Zero Ω g i w := by
  classical
  by_cases hw : MemWkpOn 2 1 Ω w
  · rw [weakPairingH1Zero_apply hw, weakPairingH1Zero_apply hw]
    rw [show (fun y => (c • g) y * Classical.choose (hw [i] (length_singleton_le_one i)) y)
        = fun y => c * (g y * Classical.choose (hw [i] (length_singleton_le_one i)) y) from
      funext fun y => by simp only [Pi.smul_apply, smul_eq_mul]; ring]
    rw [integral_const_mul]
  · rw [weakPairingH1Zero, dite_eq_right hw, weakPairingH1Zero, dite_eq_right hw]
    ring

/-! ## 二、两个连续泛函 `L²(Ω) → ℝ≥0∞` -/

/-- 低阶分支的 `H^{-1}` 范数作为 `L²` 元素的函数是连续的。 -/
theorem continuous_hneg1ENorm_ofL2 :
    Continuous fun z : L2 Ω =>
      hneg1ENorm Ω (ofL2 Ω (z : EuclideanSpace ℝ (Fin n) → ℝ)) := by
  set C : ℝ := (n : ℝ) + 1 with hCdef
  have hCpos : (0 : ℝ) < C := by rw [hCdef]; positivity
  have hC1 : (1 : ℝ) ≤ C := by
    rw [hCdef]
    have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith
  have hfin : ∀ z : L2 Ω, hneg1ENorm Ω (ofL2 Ω (z : EuclideanSpace ℝ (Fin n) → ℝ)) ≠ ⊤ :=
    fun z => ne_top_of_le_ne_top (Lp.memLp z).eLpNorm_ne_top (hneg1ENorm_ofL2_le (Lp.memLp z))
  have hstep : ∀ a b : L2 Ω,
      hneg1ENorm Ω (ofL2 Ω (a : EuclideanSpace ℝ (Fin n) → ℝ))
        ≤ hneg1ENorm Ω (ofL2 Ω (b : EuclideanSpace ℝ (Fin n) → ℝ))
          + ENNReal.ofReal (C * ‖a - b‖) := by
    intro a b
    have hcoe : ((a - b : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict Ω]
          (a : EuclideanSpace ℝ (Fin n) → ℝ) - (b : EuclideanSpace ℝ (Fin n) → ℝ) :=
      Lp.coeFn_sub a b
    have hcongr : hneg1ENorm Ω (ofL2 Ω (a : EuclideanSpace ℝ (Fin n) → ℝ))
        = hneg1ENorm Ω (fun u => ofL2 Ω (b : EuclideanSpace ℝ (Fin n) → ℝ) u
            + ofL2 Ω ((a - b : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) u) := by
      refine hneg1ENorm_congr_on_memWkp0On fun u hu => ?_
      show (∫ x in Ω, (a : EuclideanSpace ℝ (Fin n) → ℝ) x * u x)
          = (∫ x in Ω, (b : EuclideanSpace ℝ (Fin n) → ℝ) x * u x)
            + ∫ x in Ω, ((a - b : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) x * u x
      have h1 : Integrable
          (fun x => (b : EuclideanSpace ℝ (Fin n) → ℝ) x * u x) (volume.restrict Ω) :=
        (Lp.memLp b).integrable_mul (MemWkpOn.memLp hu.toMemWkpOn)
      have h2 : Integrable
          (fun x => ((a - b : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) x * u x)
          (volume.restrict Ω) :=
        (Lp.memLp (a - b)).integrable_mul (MemWkpOn.memLp hu.toMemWkpOn)
      have hpt : (fun x => (a : EuclideanSpace ℝ (Fin n) → ℝ) x * u x)
          =ᵐ[volume.restrict Ω]
            fun x => ((b : EuclideanSpace ℝ (Fin n) → ℝ) x
              + ((a - b : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) x) * u x := by
        filter_upwards [hcoe] with x hx
        rw [hx]
        simp only [Pi.sub_apply]
        ring
      calc ∫ x in Ω, (a : EuclideanSpace ℝ (Fin n) → ℝ) x * u x
          = ∫ x in Ω, ((b : EuclideanSpace ℝ (Fin n) → ℝ) x
              + ((a - b : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) x) * u x :=
            integral_congr_ae hpt
        _ = ∫ x in Ω, ((b : EuclideanSpace ℝ (Fin n) → ℝ) x * u x
              + ((a - b : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) x * u x) := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            ring
        _ = (∫ x in Ω, (b : EuclideanSpace ℝ (Fin n) → ℝ) x * u x)
              + ∫ x in Ω, ((a - b : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) x * u x :=
            integral_add h1 h2
    rw [hcongr]
    refine (hneg1ENorm_add_le _ _).trans ?_
    have hb : hneg1ENorm Ω (ofL2 Ω ((a - b : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ))
        ≤ ENNReal.ofReal (C * ‖a - b‖) := by
      calc hneg1ENorm Ω (ofL2 Ω ((a - b : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ))
          ≤ eLpNorm ((a - b : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) 2
              (volume.restrict Ω) := hneg1ENorm_ofL2_le (Lp.memLp (a - b))
        _ = ENNReal.ofReal ‖a - b‖ := by
            rw [Lp.norm_def]
            exact (ENNReal.ofReal_toReal (Lp.memLp (a - b)).eLpNorm_ne_top).symm
        _ ≤ ENNReal.ofReal (C * ‖a - b‖) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc ‖a - b‖ = 1 * ‖a - b‖ := (one_mul _).symm
              _ ≤ C * ‖a - b‖ := mul_le_mul_of_nonneg_right hC1 (norm_nonneg _)
    exact add_le_add le_rfl hb
  have hlip : ∀ a b : L2 Ω,
      |(hneg1ENorm Ω (ofL2 Ω (a : EuclideanSpace ℝ (Fin n) → ℝ))).toReal
        - (hneg1ENorm Ω (ofL2 Ω (b : EuclideanSpace ℝ (Fin n) → ℝ))).toReal|
        ≤ C * ‖a - b‖ := by
    intro a b
    have h1 : (hneg1ENorm Ω (ofL2 Ω (a : EuclideanSpace ℝ (Fin n) → ℝ))).toReal
        ≤ (hneg1ENorm Ω (ofL2 Ω (b : EuclideanSpace ℝ (Fin n) → ℝ))).toReal
          + C * ‖a - b‖ := by
      have hle := hstep a b
      have htop : (hneg1ENorm Ω (ofL2 Ω (b : EuclideanSpace ℝ (Fin n) → ℝ))
          + ENNReal.ofReal (C * ‖a - b‖)) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hfin b, ENNReal.ofReal_ne_top⟩
      have h := ENNReal.toReal_mono (ne_top_of_lt (by rwa [lt_top_iff_ne_top])) hle
      rwa [ENNReal.toReal_add (hfin b) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at h
    have h2 : (hneg1ENorm Ω (ofL2 Ω (b : EuclideanSpace ℝ (Fin n) → ℝ))).toReal
        ≤ (hneg1ENorm Ω (ofL2 Ω (a : EuclideanSpace ℝ (Fin n) → ℝ))).toReal
          + C * ‖a - b‖ := by
      have hle := hstep b a
      have htop : (hneg1ENorm Ω (ofL2 Ω (a : EuclideanSpace ℝ (Fin n) → ℝ))
          + ENNReal.ofReal (C * ‖b - a‖)) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hfin a, ENNReal.ofReal_ne_top⟩
      have h := ENNReal.toReal_mono (ne_top_of_lt (by rwa [lt_top_iff_ne_top])) hle
      rw [show ‖b - a‖ = ‖a - b‖ from norm_sub_rev b a] at h
      rwa [ENNReal.toReal_add (hfin a) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at h
    rw [abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  have hEq : (fun z : L2 Ω => hneg1ENorm Ω (ofL2 Ω (z : EuclideanSpace ℝ (Fin n) → ℝ)))
      = fun z : L2 Ω => ENNReal.ofReal
          ((hneg1ENorm Ω (ofL2 Ω (z : EuclideanSpace ℝ (Fin n) → ℝ))).toReal) := by
    funext z
    exact (ENNReal.ofReal_toReal (hfin z)).symm
  rw [hEq]
  refine ENNReal.continuous_ofReal.comp ?_
  rw [Metric.continuous_iff]
  intro z ε hε
  refine ⟨ε / C, by positivity, fun z' hz' => ?_⟩
  rw [Real.dist_eq]
  have h := hlip z' z
  have hd : C * ‖z' - z‖ < ε := by
    calc C * ‖z' - z‖ = C * dist z' z := by rw [dist_eq_norm]
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hz' hCpos
      _ = ε := by field_simp
  linarith

/-- 临界阶分支的 `H^{-1}` 范数作为 `L²` 元素的函数是连续的。 -/
theorem continuous_hneg1ENorm_weakPairing (i : Fin n) :
    Continuous fun z : L2 Ω =>
      hneg1ENorm Ω
        (fun w => -weakPairingH1Zero Ω (z : EuclideanSpace ℝ (Fin n) → ℝ) i w) := by
  set C : ℝ := (n : ℝ) + 1 with hCdef
  have hCpos : (0 : ℝ) < C := by rw [hCdef]; positivity
  have hC1 : (1 : ℝ) ≤ C := by
    rw [hCdef]
    have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith
  have hfin : ∀ z : L2 Ω,
      hneg1ENorm Ω
        (fun w => -weakPairingH1Zero Ω (z : EuclideanSpace ℝ (Fin n) → ℝ) i w) ≠ ⊤ := by
    intro z
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hneg1ENorm_neg_weakPairingH1Zero_le (Lp.memLp z))
  have hstep : ∀ a b : L2 Ω,
      hneg1ENorm Ω
          (fun w => -weakPairingH1Zero Ω (a : EuclideanSpace ℝ (Fin n) → ℝ) i w)
        ≤ hneg1ENorm Ω
            (fun w => -weakPairingH1Zero Ω (b : EuclideanSpace ℝ (Fin n) → ℝ) i w)
          + ENNReal.ofReal (C * ‖a - b‖) := by
    intro a b
    have hcoe : ((a - b : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict Ω]
          (a : EuclideanSpace ℝ (Fin n) → ℝ) - (b : EuclideanSpace ℝ (Fin n) → ℝ) :=
      Lp.coeFn_sub a b
    have hcoe' : (a : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict Ω] (b : EuclideanSpace ℝ (Fin n) → ℝ)
          + ((a - b : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) := by
      filter_upwards [hcoe] with x hx
      simp only [Pi.add_apply, Pi.sub_apply] at hx ⊢
      linarith
    have hlin : (fun w => -weakPairingH1Zero Ω (a : EuclideanSpace ℝ (Fin n) → ℝ) i w)
        = fun w =>
            -weakPairingH1Zero Ω (b : EuclideanSpace ℝ (Fin n) → ℝ) i w
              + -weakPairingH1Zero Ω ((a - b : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) i w := by
      funext w
      have hw : weakPairingH1Zero Ω (a : EuclideanSpace ℝ (Fin n) → ℝ) i w
          = weakPairingH1Zero Ω (b : EuclideanSpace ℝ (Fin n) → ℝ) i w
            + weakPairingH1Zero Ω ((a - b : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) i w := by
        rw [weakPairingH1Zero_congr_ae hcoe' i]
        exact weakPairingH1Zero_add_g' (Lp.memLp b) (Lp.memLp (a - b)) w
      rw [hw]
      rw [neg_add]
    have hb : hneg1ENorm Ω
          (fun w => -weakPairingH1Zero Ω ((a - b : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) i w)
        ≤ ENNReal.ofReal (C * ‖a - b‖) := by
      calc hneg1ENorm Ω
            (fun w => -weakPairingH1Zero Ω ((a - b : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) i w)
          ≤ ENNReal.ofReal
              (eLpNorm ((a - b : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) 2
                (volume.restrict Ω)).toReal :=
            hneg1ENorm_neg_weakPairingH1Zero_le (Lp.memLp (a - b))
        _ = ENNReal.ofReal ‖a - b‖ := by
            rw [Lp.norm_def]
        _ ≤ ENNReal.ofReal (C * ‖a - b‖) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc ‖a - b‖ = 1 * ‖a - b‖ := (one_mul _).symm
              _ ≤ C * ‖a - b‖ := mul_le_mul_of_nonneg_right hC1 (norm_nonneg _)
    calc hneg1ENorm Ω (fun w => -weakPairingH1Zero Ω (a : EuclideanSpace ℝ (Fin n) → ℝ) i w)
        = hneg1ENorm Ω (fun w => -weakPairingH1Zero Ω (b : EuclideanSpace ℝ (Fin n) → ℝ) i w
            + -weakPairingH1Zero Ω ((a - b : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) i w) := by
          rw [hlin]
      _ ≤ hneg1ENorm Ω (fun w => -weakPairingH1Zero Ω (b : EuclideanSpace ℝ (Fin n) → ℝ) i w)
            + ENNReal.ofReal (C * ‖a - b‖) :=
          (hneg1ENorm_add_le _ _).trans (add_le_add le_rfl hb)
  have hlip : ∀ a b : L2 Ω,
      |(hneg1ENorm Ω
          (fun w => -weakPairingH1Zero Ω (a : EuclideanSpace ℝ (Fin n) → ℝ) i w)).toReal
        - (hneg1ENorm Ω
          (fun w => -weakPairingH1Zero Ω (b : EuclideanSpace ℝ (Fin n) → ℝ) i w)).toReal|
        ≤ C * ‖a - b‖ := by
    intro a b
    have h1 : (hneg1ENorm Ω
          (fun w => -weakPairingH1Zero Ω (a : EuclideanSpace ℝ (Fin n) → ℝ) i w)).toReal
        ≤ (hneg1ENorm Ω
            (fun w => -weakPairingH1Zero Ω (b : EuclideanSpace ℝ (Fin n) → ℝ) i w)).toReal
          + C * ‖a - b‖ := by
      have hle := hstep a b
      have htop : (hneg1ENorm Ω
            (fun w => -weakPairingH1Zero Ω (b : EuclideanSpace ℝ (Fin n) → ℝ) i w)
          + ENNReal.ofReal (C * ‖a - b‖)) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hfin b, ENNReal.ofReal_ne_top⟩
      have h := ENNReal.toReal_mono (ne_top_of_lt (by rwa [lt_top_iff_ne_top])) hle
      rwa [ENNReal.toReal_add (hfin b) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at h
    have h2 : (hneg1ENorm Ω
          (fun w => -weakPairingH1Zero Ω (b : EuclideanSpace ℝ (Fin n) → ℝ) i w)).toReal
        ≤ (hneg1ENorm Ω
            (fun w => -weakPairingH1Zero Ω (a : EuclideanSpace ℝ (Fin n) → ℝ) i w)).toReal
          + C * ‖a - b‖ := by
      have hle := hstep b a
      have htop : (hneg1ENorm Ω
            (fun w => -weakPairingH1Zero Ω (a : EuclideanSpace ℝ (Fin n) → ℝ) i w)
          + ENNReal.ofReal (C * ‖b - a‖)) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hfin a, ENNReal.ofReal_ne_top⟩
      have h := ENNReal.toReal_mono (ne_top_of_lt (by rwa [lt_top_iff_ne_top])) hle
      rw [show ‖b - a‖ = ‖a - b‖ from norm_sub_rev b a] at h
      rwa [ENNReal.toReal_add (hfin a) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at h
    rw [abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  have hEq : (fun z : L2 Ω => hneg1ENorm Ω
        (fun w => -weakPairingH1Zero Ω (z : EuclideanSpace ℝ (Fin n) → ℝ) i w))
      = fun z : L2 Ω => ENNReal.ofReal
          ((hneg1ENorm Ω
            (fun w => -weakPairingH1Zero Ω (z : EuclideanSpace ℝ (Fin n) → ℝ) i w)).toReal) := by
    funext z
    exact (ENNReal.ofReal_toReal (hfin z)).symm
  rw [hEq]
  refine ENNReal.continuous_ofReal.comp ?_
  rw [Metric.continuous_iff]
  intro z ε hε
  refine ⟨ε / C, by positivity, fun z' hz' => ?_⟩
  rw [Real.dist_eq]
  have h := hlip z' z
  have hd : C * ‖z' - z‖ < ε := by
    calc C * ‖z' - z‖ = C * dist z' z := by rw [dist_eq_norm]
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hz' hCpos
      _ = ε := by field_simp
  linarith

end otherSpaces
end LeanProject.PDE
