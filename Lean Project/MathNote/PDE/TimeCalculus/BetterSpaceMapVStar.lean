import MathNote.PDE.TimeCalculus.BetterSpaceMapHneg1Bound
import MathNote.PDE.TimeCalculus.BetterSpaceMapHneg1Meas

/-!
# `betterSpaceMap`：消掉 `hN` / `hVstar` 两条可测性假设

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`，Evans §5.9 定理 4）。

`BetterSpaceMapFinal.betterSpaceMap_LMInput` 原本把两条 `v`-槽可测性升为显式假设：

* `hN`：`t ↦ (hneg1ENorm Ω (hmzHneg1Rep Ω m v α t)).toReal` 属 `L²`；
* `hVstar`：`t ↦ ospVStarRep Ω (hmzHneg1Rep Ω m v α t)` 强可测。

本文件证明它们**可以**由 `MemL2HmZeroTimeMeas Ω T m v` 推出，**不需要 Pettis 定理、
也不需要 `Lp` 的 `SeparableSpace`**。原因：`hmzHneg1Rep` 不是任意的 `V*` 值函数，
而是**显式构造**——

* 低阶（`|α| ≤ m`）：`w ↦ ∫_Ω (D^αv(t))·(h1ZeroLp w) dx`，即 `ofL2 (D^αv(t))` 在
  `H^1_0` 上的限制；
* 临界阶（`|α| = m+1`）：`w ↦ -weakPairingH1Zero (D^{α.tail}v(t)) (α.head) w`。

两者都是 `L²(Ω)` 代表元的**连续线性像**（本文件的 `ospVStarRepOfL2`、
`ospVStarRepWeakPairing`），而 `MemL2HmZeroTimeMeas` 已给出每个
`t ↦ [D^αv(t)] ∈ L²(Ω)` 的**强**可测性（`MemL2HmZeroTimeMeas.toL2Data`）。
连续映射与强可测函数的复合仍强可测（`Continuous.comp_aestronglyMeasurable`）。

对 `hN`：`hneg1ENorm` 在这些具体泛函上的上界已有
（`hneg1ENorm_hmzHneg1Rep_le`，逐点 `≤ ofReal (...hmENorm...)`），
而 `t ↦ (hmENorm Ω m (v t)).toReal` 属 `L²`（`MemL2HmZeroTime` 的第二项），
故 `MemLp` 成立。

**`MemL2HmZeroTimeMeas` 本身不可去**：Evans 的 `u ∈ L²(0,T;H^{m+2}(U))` 是 Bochner
空间，其定义**要求** `t ↦ u(t)` 强可测；本库的 `MemL2HmZeroTime` 是谓词式编码，
只约束实值半范数，故 `MemL2HmZeroTimeMeas` 是**恢复** Evans 的原假设，不是额外要求。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE
namespace otherSpaces

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-! ## 一、`H1Submodule` 的成员性与泛函层面的搬运 -/

/-- `H1Submodule` 的元素属于 `H^1_0`。 -/
theorem h1Submodule_memWkp0On (p : H1Submodule Ω) : MemWkp0On 2 1 Ω p.1 := by
  show (p.1 : EuclideanSpace ℝ (Fin n) → ℝ) ∈ H1Submodule Ω
  exact p.2

/-- 把 `↥(range (imgHLin Ω))` 的元素写成规范形式 `imgH p`。 -/
theorem range_eq_imgH (x : ↥(LinearMap.range (imgHLin Ω))) :
    ∃ p : H1Submodule Ω, x = ⟨imgH Ω p, ⟨p, rfl⟩⟩ := by
  obtain ⟨p, hp⟩ := x.2
  exact ⟨p, Subtype.ext hp.symm⟩

/-- **`ospVStarRep` 只依赖泛函在 `H^1_0(Ω)` 上的取值**。 -/
theorem ospVStarRep_congr {v v' : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (h : ∀ w, MemWkp0On 2 1 Ω w → v w = v' w) :
    ospVStarRep Ω v = ospVStarRep Ω v' := by
  classical
  by_cases hv : MemHneg1 Ω v
  · have hv' : MemHneg1 Ω v' := MemHneg1.congr_on_memWkp0On h hv
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨p, rfl⟩ := range_eq_imgH x
    rw [ospVStarRep_apply_imgH hv p, ospVStarRep_apply_imgH hv' p, h p.1 (h1Submodule_memWkp0On p)]
  · have hv' : ¬ MemHneg1 Ω v' := fun h' =>
      hv (MemHneg1.congr_on_memWkp0On (fun w hw => (h w hw).symm) h')
    rw [ospVStarRep_eq_zero hv, ospVStarRep_eq_zero hv']

/-- `ofL2` 型的 `ospVStarRep` 在 `imgH p` 上的取值：`Φ f (imgH p) = ∫_Ω f·p`。 -/
theorem ospVStarRep_ofL2_apply_imgH {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (p : H1Submodule Ω) :
    ospVStarRep Ω (ofL2 Ω f) ⟨imgH Ω p, ⟨p, rfl⟩⟩ = ∫ y in Ω, f y * p.1 y := by
  rw [ospVStarRep_apply_imgH (memHneg1_of_memLp hf) p]
  rfl

/-- `weakPairing` 型的 `ospVStarRep` 在 `imgH p` 上的取值。 -/
theorem ospVStarRep_neg_weakPairing_apply_imgH {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {i : Fin n} (hg : MemLp g 2 (volume.restrict Ω)) (p : H1Submodule Ω) :
    ospVStarRep Ω (fun w => -weakPairingH1Zero Ω g i w) ⟨imgH Ω p, ⟨p, rfl⟩⟩
      = -weakPairingH1Zero Ω g i p.1 := by
  rw [ospVStarRep_apply_imgH (weakPairingH1Zero_memHneg1 hg).neg p]

/-! ## 二、`weakPairingH1Zero` 关于 `g` 的线性性与 a.e. 相容性 -/

/-- `weakPairingH1Zero` 关于 `g` 可加（在 `H^1_0` 成员上展开为积分）。 -/
theorem weakPairingH1Zero_add_g {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hg₁ : MemLp g₁ 2 (volume.restrict Ω)) (hg₂ : MemLp g₂ 2 (volume.restrict Ω))
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemWkpOn 2 1 Ω w) :
    weakPairingH1Zero Ω (g₁ + g₂) i w
      = weakPairingH1Zero Ω g₁ i w + weakPairingH1Zero Ω g₂ i w := by
  have hmem : MemLp (Classical.choose (hw [i] (length_singleton_le_one i))) 2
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
    funext fun y => by simp only [Pi.add_apply]; ring]
  exact integral_add h1 h2

/-- `weakPairingH1Zero` 关于 `g` 齐次。 -/
theorem weakPairingH1Zero_smul_g (c : ℝ) {g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (_hg : MemLp g 2 (volume.restrict Ω))
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemWkpOn 2 1 Ω w) :
    weakPairingH1Zero Ω (c • g) i w = c * weakPairingH1Zero Ω g i w := by
  have hmem : MemLp (Classical.choose (hw [i] (length_singleton_le_one i))) 2
      (volume.restrict Ω) :=
    (Classical.choose_spec (hw [i] (length_singleton_le_one i))).2
  rw [weakPairingH1Zero_apply hw, weakPairingH1Zero_apply hw]
  rw [show (fun y => (c • g) y * Classical.choose (hw [i] (length_singleton_le_one i)) y)
      = fun y => c * (g y * Classical.choose (hw [i] (length_singleton_le_one i)) y) from
    funext fun y => by simp only [Pi.smul_apply, smul_eq_mul]; ring]
  rw [integral_const_mul]

/-- `weakPairingH1Zero` 只依赖 `g` 的 a.e. 类。 -/
theorem weakPairingH1Zero_congr_ae {g g' : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : g =ᵐ[volume.restrict Ω] g') (i : Fin n)
    (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    weakPairingH1Zero Ω g i w = weakPairingH1Zero Ω g' i w := by
  classical
  by_cases hw : MemWkpOn 2 1 Ω w
  · rw [weakPairingH1Zero_apply hw, weakPairingH1Zero_apply hw]
    refine integral_congr_ae ?_
    filter_upwards [h] with y hy
    rw [hy]
  · simp only [weakPairingH1Zero, dite_eq_right hw]

/-! ## 三、两个连续线性映射 `L²(Ω) → V*` -/

/-- **`Φ : L²(Ω) →L V*`**，`Φ f := ospVStarRep Ω (ofL2 Ω f)`。

在 `imgH p` 上 `Φ f (imgH p) = ∫_Ω f·p`（`ospVStarRep_ofL2_apply_imgH`），由此得线性；
范数界 `‖Φ f‖ ≤ (n+1)‖f‖`（`ospVStarRep_norm_le` + `hneg1ENorm_ofL2_le`）。 -/
noncomputable def ospVStarRepOfL2 :
    L2 Ω →L[ℝ] H1ZeroVStar Ω :=
  LinearMap.mkContinuous
    { toFun := fun z : L2 Ω => ospVStarRep Ω (ofL2 Ω (z : EuclideanSpace ℝ (Fin n) → ℝ))
      map_add' := by
        intro z1 z2
        refine ContinuousLinearMap.ext fun x => ?_
        obtain ⟨p, hp⟩ := range_eq_imgH x
        rw [hp, add_apply]
        rw [ospVStarRep_ofL2_apply_imgH (Lp.memLp (z1 + z2)) p,
          ospVStarRep_ofL2_apply_imgH (Lp.memLp z1) p,
          ospVStarRep_ofL2_apply_imgH (Lp.memLp z2) p]
        have hcoe : ((z1 + z2 : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
            =ᵐ[volume.restrict Ω]
              fun y => (z1 : EuclideanSpace ℝ (Fin n) → ℝ) y
                + (z2 : EuclideanSpace ℝ (Fin n) → ℝ) y := Lp.coeFn_add z1 z2
        have h1 : Integrable (fun y => (z1 : EuclideanSpace ℝ (Fin n) → ℝ) y * p.1 y)
            (volume.restrict Ω) :=
          (Lp.memLp z1).integrable_mul (MemWkpOn.memLp (h1Submodule_memWkp0On p).toMemWkpOn)
        have h2 : Integrable (fun y => (z2 : EuclideanSpace ℝ (Fin n) → ℝ) y * p.1 y)
            (volume.restrict Ω) :=
          (Lp.memLp z2).integrable_mul (MemWkpOn.memLp (h1Submodule_memWkp0On p).toMemWkpOn)
        have hmain : ∫ y in Ω, ((z1 + z2 : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) y * p.1 y
            = (∫ y in Ω, (z1 : EuclideanSpace ℝ (Fin n) → ℝ) y * p.1 y)
                + ∫ y in Ω, (z2 : EuclideanSpace ℝ (Fin n) → ℝ) y * p.1 y := by
          calc ∫ y in Ω, ((z1 + z2 : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) y * p.1 y
              = ∫ y in Ω, ((z1 : EuclideanSpace ℝ (Fin n) → ℝ) y
                  + (z2 : EuclideanSpace ℝ (Fin n) → ℝ) y) * p.1 y := by
                  refine integral_congr_ae ?_
                  filter_upwards [hcoe] with y hy
                  rw [hy]
            _ = ∫ y in Ω, ((z1 : EuclideanSpace ℝ (Fin n) → ℝ) y * p.1 y
                  + (z2 : EuclideanSpace ℝ (Fin n) → ℝ) y * p.1 y) := by
                  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
                  ring
            _ = (∫ y in Ω, (z1 : EuclideanSpace ℝ (Fin n) → ℝ) y * p.1 y)
                  + ∫ y in Ω, (z2 : EuclideanSpace ℝ (Fin n) → ℝ) y * p.1 y :=
                  integral_add h1 h2
        exact hmain
      map_smul' := by
        intro c z
        refine ContinuousLinearMap.ext fun x => ?_
        obtain ⟨p, hp⟩ := range_eq_imgH x
        rw [hp, smul_apply]
        rw [ospVStarRep_ofL2_apply_imgH (Lp.memLp (c • z)) p,
          ospVStarRep_ofL2_apply_imgH (Lp.memLp z) p]
        have hcoe : ((c • z : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
            =ᵐ[volume.restrict Ω] c • (z : EuclideanSpace ℝ (Fin n) → ℝ) := Lp.coeFn_smul c z
        calc ∫ y in Ω, ((c • z : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) y * p.1 y
            = ∫ y in Ω, c * ((z : EuclideanSpace ℝ (Fin n) → ℝ) y * p.1 y) := by
                refine integral_congr_ae ?_
                filter_upwards [hcoe] with y hy
                rw [hy, Pi.smul_apply, smul_eq_mul]
                ring
          _ = c * ∫ y in Ω, (z : EuclideanSpace ℝ (Fin n) → ℝ) y * p.1 y :=
                integral_const_mul c _ }
    ((n : ℝ) + 1) (fun z => by
      have hmem : MemHneg1 Ω (ofL2 Ω (z : EuclideanSpace ℝ (Fin n) → ℝ)) :=
        memHneg1_of_memLp (Lp.memLp z)
      calc ‖ospVStarRep Ω (ofL2 Ω (z : EuclideanSpace ℝ (Fin n) → ℝ))‖
          ≤ (hneg1HilbertENorm Ω (ofL2 Ω (z : EuclideanSpace ℝ (Fin n) → ℝ))).toReal :=
            ospVStarRep_norm_le hmem
        _ ≤ ((n : ℝ) + 1) *
              (hneg1ENorm Ω (ofL2 Ω (z : EuclideanSpace ℝ (Fin n) → ℝ))).toReal :=
            osp_hneg1HilbertENorm_toReal_le_hneg1ENorm hmem
        _ ≤ ((n : ℝ) + 1) *
              (eLpNorm (z : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict Ω)).toReal := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact ENNReal.toReal_mono (Lp.memLp z).eLpNorm_ne_top
              (hneg1ENorm_ofL2_le (Lp.memLp z))
        _ = ((n : ℝ) + 1) * ‖z‖ := by rw [Lp.norm_def])

/-- **`Ψ_i : L²(Ω) →L V*`**，`Ψ_i g := ospVStarRep Ω (fun w => -weakPairingH1Zero g i w)`。

范数界 `‖Ψ_i g‖ ≤ (n+1)‖g‖`
（`hneg1ENorm_neg_weakPairingH1Zero_le` + `osp_hneg1HilbertENorm_toReal_le_hneg1ENorm`）。 -/
noncomputable def ospVStarRepWeakPairing (i : Fin n) :
    L2 Ω →L[ℝ] H1ZeroVStar Ω :=
  LinearMap.mkContinuous
    { toFun := fun z : L2 Ω =>
        ospVStarRep Ω (fun w => -weakPairingH1Zero Ω (z : EuclideanSpace ℝ (Fin n) → ℝ) i w)
      map_add' := by
        intro z1 z2
        refine ContinuousLinearMap.ext fun x => ?_
        obtain ⟨p, hp⟩ := range_eq_imgH x
        rw [hp, add_apply]
        rw [ospVStarRep_neg_weakPairing_apply_imgH (i := i) (Lp.memLp (z1 + z2)) p,
          ospVStarRep_neg_weakPairing_apply_imgH (i := i) (Lp.memLp z1) p,
          ospVStarRep_neg_weakPairing_apply_imgH (i := i) (Lp.memLp z2) p]
        have hcoe : ((z1 + z2 : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
            =ᵐ[volume.restrict Ω]
              fun y => (z1 : EuclideanSpace ℝ (Fin n) → ℝ) y
                + (z2 : EuclideanSpace ℝ (Fin n) → ℝ) y := Lp.coeFn_add z1 z2
        have hstep : weakPairingH1Zero Ω ((z1 + z2 : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) i p.1
            = weakPairingH1Zero Ω (z1 : EuclideanSpace ℝ (Fin n) → ℝ) i p.1
              + weakPairingH1Zero Ω (z2 : EuclideanSpace ℝ (Fin n) → ℝ) i p.1 := by
          rw [weakPairingH1Zero_congr_ae hcoe i]
          exact weakPairingH1Zero_add_g (Lp.memLp z1) (Lp.memLp z2)
            (h1Submodule_memWkp0On p).toMemWkpOn
        rw [hstep]
        ring
      map_smul' := by
        intro c z
        refine ContinuousLinearMap.ext fun x => ?_
        obtain ⟨p, hp⟩ := range_eq_imgH x
        rw [hp, smul_apply]
        rw [ospVStarRep_neg_weakPairing_apply_imgH (i := i) (Lp.memLp (c • z)) p,
          ospVStarRep_neg_weakPairing_apply_imgH (i := i) (Lp.memLp z) p]
        have hcoe : ((c • z : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
            =ᵐ[volume.restrict Ω] c • (z : EuclideanSpace ℝ (Fin n) → ℝ) := Lp.coeFn_smul c z
        have hstep : weakPairingH1Zero Ω ((c • z : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) i p.1
            = c * weakPairingH1Zero Ω (z : EuclideanSpace ℝ (Fin n) → ℝ) i p.1 := by
          rw [weakPairingH1Zero_congr_ae hcoe i]
          exact weakPairingH1Zero_smul_g c (Lp.memLp z) (h1Submodule_memWkp0On p).toMemWkpOn
        rw [hstep]
        simp only [RingHom.id_apply]
        ring }
    ((n : ℝ) + 1) (fun z => by
      have hmem : MemHneg1 Ω
          (fun w => -weakPairingH1Zero Ω (z : EuclideanSpace ℝ (Fin n) → ℝ) i w) :=
        (weakPairingH1Zero_memHneg1 (Lp.memLp z)).neg
      calc ‖ospVStarRep Ω
            (fun w => -weakPairingH1Zero Ω (z : EuclideanSpace ℝ (Fin n) → ℝ) i w)‖
          ≤ (hneg1HilbertENorm Ω
              (fun w => -weakPairingH1Zero Ω (z : EuclideanSpace ℝ (Fin n) → ℝ) i w)).toReal :=
            ospVStarRep_norm_le hmem
        _ ≤ ((n : ℝ) + 1) * (hneg1ENorm Ω
              (fun w => -weakPairingH1Zero Ω (z : EuclideanSpace ℝ (Fin n) → ℝ) i w)).toReal :=
            osp_hneg1HilbertENorm_toReal_le_hneg1ENorm hmem
        _ ≤ ((n : ℝ) + 1) *
              (eLpNorm (z : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict Ω)).toReal := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc (hneg1ENorm Ω
                  (fun w => -weakPairingH1Zero Ω (z : EuclideanSpace ℝ (Fin n) → ℝ) i w)).toReal
                ≤ (ENNReal.ofReal
                    (eLpNorm (z : EuclideanSpace ℝ (Fin n) → ℝ) 2
                      (volume.restrict Ω)).toReal).toReal :=
                  ENNReal.toReal_mono ENNReal.ofReal_ne_top
                    (hneg1ENorm_neg_weakPairingH1Zero_le (Lp.memLp z))
              _ = (eLpNorm (z : EuclideanSpace ℝ (Fin n) → ℝ) 2
                    (volume.restrict Ω)).toReal := ENNReal.toReal_ofReal ENNReal.toReal_nonneg
        _ = ((n : ℝ) + 1) * ‖z‖ := by rw [Lp.norm_def])

end otherSpaces
end LeanProject.PDE
