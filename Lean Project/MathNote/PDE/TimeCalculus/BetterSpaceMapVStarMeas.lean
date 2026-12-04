import MathNote.PDE.TimeCalculus.BetterSpaceMapVStarCont

/-!
# `hVstar` 与 `hN`：由 `MemL2HmZeroTimeMeas` 推出

本文件把 `BetterSpaceMapVStar.lean`（两个 CLM）与
`BetterSpaceMapVStarCont.lean`（`hneg1ENorm` 的连续性）组装成两条结论：

* `aestronglyMeasurable_ospVStarRep_hmzHneg1Rep`：`hVstar`；
* `memLp_hneg1ENorm_hmzHneg1Rep`：`hN`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE
namespace otherSpaces

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}

/-- **`hVstar`**：`MemL2HmZeroTimeMeas` 蕴含
`t ↦ ospVStarRep Ω (hmzHneg1Rep Ω m v α t)` 的强可测性。

低阶用 `Φ = ospVStarRepOfL2`，临界阶用 `Ψ_i = ospVStarRepWeakPairing`，
再用 `Continuous.comp_aestronglyMeasurable`。 -/
theorem aestronglyMeasurable_ospVStarRep_hmzHneg1Rep {m : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemL2HmZeroTimeMeas Ω T m v) (α : ↥(listsUpTo (n := n) (m + 1))) :
    AEStronglyMeasurable (fun t => ospVStarRep Ω (hmzHneg1Rep Ω m v α t))
      (volume.restrict (Set.Ioo 0 T)) := by
  classical
  by_cases hcase : α.1.length = m + 1
  · -- 临界阶
    set i : Fin n := α.1.head (ne_nil_of_length_eq_succ hcase) with hidef
    have hmeas : AEStronglyMeasurable (fun t =>
        ospVStarRepWeakPairing (Ω := Ω) i
          (h1ZeroLp Ω (hmzDerivRep Ω m v (tailIdx hcase) t)))
        (volume.restrict (Set.Ioo 0 T)) :=
      (ospVStarRepWeakPairing (Ω := Ω) i).continuous.comp_aestronglyMeasurable
        (hv.2.1 (tailIdx hcase))
    refine hmeas.congr ?_
    filter_upwards with t
    rw [hmzHneg1Rep_of_length_eq hcase]
    simp only []
    refine ospVStarRep_congr fun w _ => ?_
    show -weakPairingH1Zero Ω
        ((h1ZeroLp Ω (hmzDerivRep Ω m v (tailIdx hcase) t) : L2 Ω) :
          EuclideanSpace ℝ (Fin n) → ℝ)
        (α.1.head (ne_nil_of_length_eq_succ hcase)) w
      = -weakPairingH1Zero Ω (hmzDerivRep Ω m v (tailIdx hcase) t)
        (α.1.head (ne_nil_of_length_eq_succ hcase)) w
    rw [weakPairingH1Zero_congr_ae
      (h1ZeroLp_coeFn_ae_eq (memLp_hmzDerivRep_all (tailIdx hcase) t))]
  · -- 低阶
    set idx : ↥(listsUpTo (n := n) m) :=
      ⟨α.1, mem_listsUpTo.mpr (by
        have := length_le_of_mem_listsUpTo α.2; omega)⟩ with hidxdef
    have hmeas : AEStronglyMeasurable (fun t =>
        ospVStarRepOfL2 (Ω := Ω) (h1ZeroLp Ω (hmzDerivRep Ω m v idx t)))
        (volume.restrict (Set.Ioo 0 T)) :=
      (ospVStarRepOfL2 (Ω := Ω)).continuous.comp_aestronglyMeasurable (hv.2.1 idx)
    refine hmeas.congr ?_
    filter_upwards with t
    rw [hmzHneg1Rep_of_length_lt hcase]
    simp only []
    refine ospVStarRep_congr fun w hw => ?_
    change (∫ x in Ω,
          ((h1ZeroLp Ω (hmzDerivRep Ω m v idx t) : L2 Ω) :
            EuclideanSpace ℝ (Fin n) → ℝ) x * w x)
      = ∫ x in Ω,
          hmzDerivRep Ω m v idx t x * (h1ZeroLp Ω w : EuclideanSpace ℝ (Fin n) → ℝ) x
    have hg : ((h1ZeroLp Ω (hmzDerivRep Ω m v idx t) : L2 Ω) :
          EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict Ω] hmzDerivRep Ω m v idx t :=
      h1ZeroLp_coeFn_ae_eq (memLp_hmzDerivRep_all idx t)
    have hw' : (h1ZeroLp Ω w : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict Ω] w :=
      h1ZeroLp_coeFn_ae_eq (MemWkpOn.memLp hw.toMemWkpOn)
    calc ∫ x in Ω, ((h1ZeroLp Ω (hmzDerivRep Ω m v idx t) : L2 Ω) :
              EuclideanSpace ℝ (Fin n) → ℝ) x * w x
        = ∫ x in Ω, ((h1ZeroLp Ω (hmzDerivRep Ω m v idx t) : L2 Ω) :
              EuclideanSpace ℝ (Fin n) → ℝ) x
            * (h1ZeroLp Ω w : EuclideanSpace ℝ (Fin n) → ℝ) x := by
            refine integral_congr_ae ?_
            filter_upwards [hw'] with x hx
            rw [hx]
      _ = ∫ x in Ω, hmzDerivRep Ω m v idx t x
            * (h1ZeroLp Ω w : EuclideanSpace ℝ (Fin n) → ℝ) x := by
            refine integral_congr_ae ?_
            filter_upwards [hg] with x hx
            rw [hx]

/-- **`hN`**：`MemL2HmZeroTimeMeas` 蕴含
`t ↦ (hneg1ENorm Ω (hmzHneg1Rep Ω m v α t)).toReal` 属 `L²(0,T)`。

可测性由 `continuous_hneg1ENorm_ofL2 / _weakPairing` 与
`Continuous.comp_aestronglyMeasurable` 得到；可积性由已证的逐点界
`hneg1ENorm_hmzHneg1Rep_le` 与 `MemL2HmZeroTime` 的第二项比较。 -/
theorem memLp_hneg1ENorm_hmzHneg1Rep {m : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemL2HmZeroTimeMeas Ω T m v) (α : ↥(listsUpTo (n := n) (m + 1))) :
    MemLp (fun t => (hneg1ENorm Ω (hmzHneg1Rep Ω m v α t)).toReal) 2
      (volume.restrict (Set.Ioo 0 T)) := by
  classical
  set μ : Measure ℝ := volume.restrict (Set.Ioo 0 T) with hμ
  have hbound : ∀ᵐ t ∂μ,
      hneg1ENorm Ω (hmzHneg1Rep Ω m v α t)
        ≤ ENNReal.ofReal ((hmENorm Ω m (v t)).toReal) :=
    hneg1ENorm_hmzHneg1Rep_le hv.toMemL2HmZeroTime α
  have hbound' : ∀ᵐ t ∂μ,
      (hneg1ENorm Ω (hmzHneg1Rep Ω m v α t)).toReal
        ≤ (hmENorm Ω m (v t)).toReal := by
    filter_upwards [hbound] with t ht
    calc (hneg1ENorm Ω (hmzHneg1Rep Ω m v α t)).toReal
        ≤ (ENNReal.ofReal ((hmENorm Ω m (v t)).toReal)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
      _ = (hmENorm Ω m (v t)).toReal := ENNReal.toReal_ofReal ENNReal.toReal_nonneg
  have hmeas : AEStronglyMeasurable
      (fun t => (hneg1ENorm Ω (hmzHneg1Rep Ω m v α t)).toReal) μ := by
    by_cases hcase : α.1.length = m + 1
    · -- 临界阶
      set i : Fin n := α.1.head (ne_nil_of_length_eq_succ hcase) with hidef
      have hcont := continuous_hneg1ENorm_weakPairing (Ω := Ω) i
      have hmeasG : AEStronglyMeasurable (fun t =>
          hneg1ENorm Ω (fun w => -weakPairingH1Zero Ω
            ((h1ZeroLp Ω (hmzDerivRep Ω m v (tailIdx hcase) t) : L2 Ω) :
              EuclideanSpace ℝ (Fin n) → ℝ) i w)) μ :=
        hcont.comp_aestronglyMeasurable (hv.2.1 (tailIdx hcase))
      have hEq : (fun t =>
          hneg1ENorm Ω (fun w => -weakPairingH1Zero Ω
            ((h1ZeroLp Ω (hmzDerivRep Ω m v (tailIdx hcase) t) : L2 Ω) :
              EuclideanSpace ℝ (Fin n) → ℝ) i w))
          =ᵐ[μ] (fun t => hneg1ENorm Ω (hmzHneg1Rep Ω m v α t)) := by
        filter_upwards with t
        rw [hmzHneg1Rep_of_length_eq hcase]
        simp only []
        refine hneg1ENorm_congr_on_memWkp0On fun w _ => ?_
        show -weakPairingH1Zero Ω
            ((h1ZeroLp Ω (hmzDerivRep Ω m v (tailIdx hcase) t) : L2 Ω) :
              EuclideanSpace ℝ (Fin n) → ℝ)
              (α.1.head (ne_nil_of_length_eq_succ hcase)) w
          = -weakPairingH1Zero Ω (hmzDerivRep Ω m v (tailIdx hcase) t)
              (α.1.head (ne_nil_of_length_eq_succ hcase)) w
        rw [weakPairingH1Zero_congr_ae
          (h1ZeroLp_coeFn_ae_eq (memLp_hmzDerivRep_all (tailIdx hcase) t))]
      exact (hmeasG.congr hEq).aemeasurable.ennreal_toReal.aestronglyMeasurable
    · -- 低阶
      set idx : ↥(listsUpTo (n := n) m) :=
        ⟨α.1, mem_listsUpTo.mpr (by
          have := length_le_of_mem_listsUpTo α.2; omega)⟩ with hidxdef
      have hcont := continuous_hneg1ENorm_ofL2 (Ω := Ω)
      have hmeasG : AEStronglyMeasurable (fun t =>
          hneg1ENorm Ω (ofL2 Ω
            ((h1ZeroLp Ω (hmzDerivRep Ω m v idx t) : L2 Ω) :
              EuclideanSpace ℝ (Fin n) → ℝ))) μ :=
        hcont.comp_aestronglyMeasurable (hv.2.1 idx)
      have hEq : (fun t =>
          hneg1ENorm Ω (ofL2 Ω
            ((h1ZeroLp Ω (hmzDerivRep Ω m v idx t) : L2 Ω) :
              EuclideanSpace ℝ (Fin n) → ℝ)))
          =ᵐ[μ] (fun t => hneg1ENorm Ω (hmzHneg1Rep Ω m v α t)) := by
        filter_upwards with t
        rw [hmzHneg1Rep_of_length_lt hcase]
        simp only []
        refine hneg1ENorm_congr_on_memWkp0On fun w hw => ?_
        show (∫ x in Ω,
            ((h1ZeroLp Ω (hmzDerivRep Ω m v idx t) : L2 Ω) :
              EuclideanSpace ℝ (Fin n) → ℝ) x * w x)
          = ∫ x in Ω, hmzDerivRep Ω m v idx t x
              * (h1ZeroLp Ω w : EuclideanSpace ℝ (Fin n) → ℝ) x
        have hg : ((h1ZeroLp Ω (hmzDerivRep Ω m v idx t) : L2 Ω) :
              EuclideanSpace ℝ (Fin n) → ℝ)
            =ᵐ[volume.restrict Ω] hmzDerivRep Ω m v idx t :=
          h1ZeroLp_coeFn_ae_eq (memLp_hmzDerivRep_all idx t)
        have hw' : (h1ZeroLp Ω w : EuclideanSpace ℝ (Fin n) → ℝ)
            =ᵐ[volume.restrict Ω] w :=
          h1ZeroLp_coeFn_ae_eq (MemWkpOn.memLp hw.toMemWkpOn)
        calc ∫ x in Ω, ((h1ZeroLp Ω (hmzDerivRep Ω m v idx t) : L2 Ω) :
                EuclideanSpace ℝ (Fin n) → ℝ) x * w x
            = ∫ x in Ω, ((h1ZeroLp Ω (hmzDerivRep Ω m v idx t) : L2 Ω) :
                EuclideanSpace ℝ (Fin n) → ℝ) x
                * (h1ZeroLp Ω w : EuclideanSpace ℝ (Fin n) → ℝ) x := by
                refine integral_congr_ae ?_
                filter_upwards [hw'] with x hx
                rw [hx]
          _ = ∫ x in Ω, hmzDerivRep Ω m v idx t x
                * (h1ZeroLp Ω w : EuclideanSpace ℝ (Fin n) → ℝ) x := by
                refine integral_congr_ae ?_
                filter_upwards [hg] with x hx
                rw [hx]
      exact (hmeasG.congr hEq).aemeasurable.ennreal_toReal.aestronglyMeasurable
  have hMemLp : MemLp (fun t => (hmENorm Ω m (v t)).toReal) 2 μ := hv.1.2.1
  refine lt_of_le_of_lt ?_ hMemLp
  refine eLpNorm_mono_ae hmeas ?_
  filter_upwards [hbound'] with t ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using ht

end otherSpaces
end LeanProject.PDE
