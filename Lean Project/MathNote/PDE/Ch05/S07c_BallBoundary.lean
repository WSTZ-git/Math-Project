import MathNote.PDE.Ch05.S07b_Rellich0

/-!
# 第 5 章 §7：球的 `C^k` 边界与 Rellich 情形 (4)

对应 LaTeX：`contents/Chapter-05/section-07.tex` 第 450–457 行。

* `isCkBoundary_ball`：`IsCkBoundary (ball c R) k`（`R > 0`、`k ≥ 1`）；
* `rk_rellich_case4`：情形 (4) `W_0^{1,p}(U) ⊂⊂ L^q(U)`（`1 ≤ p ≤ ∞`、`1 ≤ q < p*`）。

球的拉平映射：取边界点 `x`，选一个坐标 `k₀` 使 `(x - c) k₀ ≠ 0`，令
`e = single k₀ 1`、`σ` 为交换 `k₀` 与 `lastCoord` 的坐标置换，
`Φ(z) = σ (z + ((R² - ‖z-c‖²) - z k₀) • e)`。
则 `Φ(z) lastCoord = R² - ‖z-c‖²`，故 `0 < Φ(z) lastCoord ⟺ z ∈ B(c,R)`，
而 `DΦ(z)` 的行列式正比于 `(z-c) k₀`，在 `(z - c) k₀ ≠ 0` 处可逆。
-/

open MeasureTheory Filter
open scoped Topology ENNReal BigOperators RealInnerProductSpace

namespace LeanProject.PDE.Ch05

open LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false

/-! ## 1. 球的 `C^k` 边界 -/

section Ball

variable [NeZero n]

/-- 第 `k` 个单位坐标向量。 -/
noncomputable def bUnit (k : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1

/-- 第 `k` 个坐标的坐标泛函，作为连续线性映射。 -/
noncomputable def bCoord (k : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (bUnit k)

/-- 坐标置换：把第 `k` 个坐标换到 `lastCoord` 的位置。 -/
noncomputable def bSwapE (k : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap k (lastCoord (n := n)))

/-- 坐标置换（作为连续线性映射）。 -/
noncomputable def bSwap (k : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (bSwapE k).toContinuousLinearEquiv.toContinuousLinearMap

omit [NeZero n] in
theorem bUnit_apply (k : Fin n) : bUnit k k = 1 := by
  simp [bUnit]

omit [NeZero n] in
theorem inner_bUnit_left (k : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪bUnit k, z⟫ = z k := by
  simp [bUnit, EuclideanSpace.inner_single_left]

omit [NeZero n] in
theorem inner_bUnit_right (k : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, bUnit k⟫ = z k := by
  simp [bUnit, EuclideanSpace.inner_single_right]

omit [NeZero n] in
theorem inner_bUnit_self (k : Fin n) : ⟪bUnit k, bUnit k⟫ = 1 := by
  simp [bUnit]

theorem bCoord_apply (k : Fin n) (z : EuclideanSpace ℝ (Fin n)) : bCoord k z = z k := by
  simp [bCoord, inner_bUnit_left]

theorem bCoord_eq (k : Fin n) :
    (bCoord k : EuclideanSpace ℝ (Fin n) → ℝ) = fun z => z k := by
  funext z
  exact bCoord_apply k z

theorem bSwap_apply (k : Fin n) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    bSwap k v i = v ((Equiv.swap k (lastCoord (n := n))).symm i) := by
  simp [bSwap, bSwapE, LinearIsometryEquiv.piLpCongrLeft_apply]

theorem bSwap_apply_last (k : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    bSwap k v (lastCoord (n := n)) = v k := by
  rw [bSwap_apply]
  simp

/-- **拉平映射**：把第 `k` 个坐标换成 `R² - ‖z-c‖²`，再作坐标置换把 `k` 换到 `lastCoord`。 -/
noncomputable def bFlat (k : Fin n) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  bSwap k (z + ((R ^ 2 - ‖z - c‖ ^ 2) - z k) • bUnit k)

/-- 拉平映射的最后一维坐标恰为 `R² - ‖z-c‖²`。 -/
theorem bFlat_coord (k : Fin n) (c z : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    bFlat k c R z (lastCoord (n := n)) = R ^ 2 - ‖z - c‖ ^ 2 := by
  rw [bFlat, bSwap_apply_last]
  simp only [PiLp.add_apply, PiLp.smul_apply, bUnit_apply]
  ring

/-- 拉平映射的导数（置换之前的部分）。 -/
noncomputable def bPreDeriv (k : Fin n) (c z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ _
    + (0 - (2 • innerSL ℝ (z - c)) - bCoord k).smulRight (bUnit k)

/-- 拉平映射的导数。 -/
noncomputable def bDeriv (k : Fin n) (c z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (bSwap k).comp (bPreDeriv k c z)

theorem bPreDeriv_apply (k : Fin n) (c z w : EuclideanSpace ℝ (Fin n)) :
    bPreDeriv k c z w = w - (2 * ⟪z - c, w⟫) • bUnit k - (w k) • bUnit k := by
  simp only [bPreDeriv, add_apply, sub_apply, zero_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    bCoord_apply, innerSL_apply_apply]
  module

/-- `bUnit k` 与 `bPreDeriv` 的内积给出 `-2⟪z-c,w⟫`（用于证明可逆性）。 -/
theorem inner_bUnit_bPreDeriv (k : Fin n) (c z w : EuclideanSpace ℝ (Fin n)) :
    ⟪bUnit k, bPreDeriv k c z w⟫ = -(2 * ⟪z - c, w⟫) := by
  rw [bPreDeriv_apply, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_bUnit_left, inner_bUnit_self]
  ring

theorem bPreDeriv_eq_zero {k : Fin n} {c z : EuclideanSpace ℝ (Fin n)}
    (hz : (z - c) k ≠ 0) {w : EuclideanSpace ℝ (Fin n)}
    (hw : bPreDeriv k c z w = 0) : w = 0 := by
  -- 由 `⟪e, bPreDeriv w⟫ = -2⟪z-c,w⟫ = 0` 得 `⟪z-c,w⟫ = 0`
  have ha : ⟪z - c, w⟫ = 0 := by
    have h := inner_bUnit_bPreDeriv k c z w
    rw [hw, inner_zero_right] at h
    linarith
  -- 于是 `w = (w k) • e`
  have hsub : w - (2 * ⟪z - c, w⟫) • bUnit k - (w k) • bUnit k = 0 := by
    rw [← bPreDeriv_apply]; exact hw
  have hw' : w = (w k) • bUnit k := by
    calc w = (w - (2 * ⟪z - c, w⟫) • bUnit k - (w k) • bUnit k)
          + ((2 * ⟪z - c, w⟫) • bUnit k + (w k) • bUnit k) := by abel
      _ = 0 + ((2 * ⟪z - c, w⟫) • bUnit k + (w k) • bUnit k) := by rw [hsub]
      _ = (w k) • bUnit k := by rw [ha]; simp
  -- 取内积得 `(w k) ((z-c) k) = 0`
  have hinner : ⟪z - c, w⟫ = (w k) * ((z - c) k) := by
    conv_lhs => rw [hw']
    rw [inner_smul_right, inner_bUnit_right]
  rw [ha] at hinner
  have hwk0 : w k = 0 := by
    rcases mul_eq_zero.mp hinner.symm with h | h
    · exact h
    · exact absurd h hz
  rw [hw', hwk0]
  simp

theorem bDeriv_eq_zero {k : Fin n} {c z : EuclideanSpace ℝ (Fin n)}
    (hz : (z - c) k ≠ 0) {w : EuclideanSpace ℝ (Fin n)}
    (hw : bDeriv k c z w = 0) : w = 0 := by
  have h1 : bPreDeriv k c z w = 0 := by
    have h := congrArg (fun u => (bSwapE k).symm u) hw
    simpa [bDeriv, bSwap] using h
  exact bPreDeriv_eq_zero hz h1

theorem bDeriv_injective {k : Fin n} {c z : EuclideanSpace ℝ (Fin n)}
    (hz : (z - c) k ≠ 0) : Function.Injective (bDeriv k c z) := by
  intro u v huv
  have h0 : bDeriv k c z (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have h1 : u - v = 0 := bDeriv_eq_zero hz h0
  rwa [sub_eq_zero] at h1

/-- `(z-c) k ≠ 0` 时导数的线性等价形式。 -/
noncomputable def bEquiv {k : Fin n} {c z : EuclideanSpace ℝ (Fin n)}
    (hz : (z - c) k ≠ 0) : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearEquiv.ofInjectiveEndo (bDeriv k c z).toLinearMap (bDeriv_injective hz))
    |>.toContinuousLinearEquiv

theorem bEquiv_coe {k : Fin n} {c z : EuclideanSpace ℝ (Fin n)}
    (hz : (z - c) k ≠ 0) :
    (bEquiv hz : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = bDeriv k c z := by
  ext w
  simp [bEquiv]

theorem bFlat_contDiff (k : Fin n) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (bFlat k c R) := by
  have hnorm : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun z : EuclideanSpace ℝ (Fin n) => ‖z - c‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hcoord : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : EuclideanSpace ℝ (Fin n) => z k) := by
    have h := ContinuousLinearMap.contDiff (n := ↑(⊤ : ℕ∞)) (bCoord k)
    simpa [bCoord_eq] using h
  have hinner : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun z : EuclideanSpace ℝ (Fin n) => ((R ^ 2 - ‖z - c‖ ^ 2) - z k)) :=
    (contDiff_const.sub hnorm).sub hcoord
  have h1 : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun z : EuclideanSpace ℝ (Fin n) =>
        z + ((R ^ 2 - ‖z - c‖ ^ 2) - z k) • bUnit k) :=
    contDiff_id.add (hinner.smul_const _)
  have h2 : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun z : EuclideanSpace ℝ (Fin n) =>
        bSwap k (z + ((R ^ 2 - ‖z - c‖ ^ 2) - z k) • bUnit k)) :=
    (ContinuousLinearMap.contDiff (n := ↑(⊤ : ℕ∞)) (bSwap k)).comp h1
  exact h2

theorem bFlat_hasFDerivAt (k : Fin n) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (bFlat k c R) (bDeriv k c z) z := by
  have hid : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z)
      (ContinuousLinearMap.id ℝ _) z := hasFDerivAt_id z
  have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => ‖z - c‖ ^ 2)
      (2 • innerSL ℝ (z - c)) z := by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z - c)
        (ContinuousLinearMap.id ℝ _) z := by
      exact (hasFDerivAt_id (𝕜 := ℝ) (x := z)).sub_const c
    have h2 := h1.norm_sq
    simpa using h2
  have hcoord : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z k) (bCoord k) z := by
    have h := ContinuousLinearMap.hasFDerivAt (bCoord k) (x := z)
    simpa [bCoord_eq] using h
  have hfun : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) => ((R ^ 2 - ‖z - c‖ ^ 2) - z k))
      (0 - (2 • innerSL ℝ (z - c)) - bCoord k) z :=
    ((hasFDerivAt_const (𝕜 := ℝ) (R ^ 2) z).sub hnorm).sub hcoord
  have hsm : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) => ((R ^ 2 - ‖z - c‖ ^ 2) - z k) • bUnit k)
      ((0 - (2 • innerSL ℝ (z - c)) - bCoord k).smulRight (bUnit k)) z :=
    hfun.smul_const (𝕜' := ℝ) (F := EuclideanSpace ℝ (Fin n)) (bUnit k)
  have hadd : HasFDerivAt
      ((fun z : EuclideanSpace ℝ (Fin n) => z)
        + fun z : EuclideanSpace ℝ (Fin n) => ((R ^ 2 - ‖z - c‖ ^ 2) - z k) • bUnit k)
      (ContinuousLinearMap.id ℝ _
        + (0 - (2 • innerSL ℝ (z - c)) - bCoord k).smulRight (bUnit k)) z :=
    hid.add hsm
  have hmain : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) => z + ((R ^ 2 - ‖z - c‖ ^ 2) - z k) • bUnit k)
      (bPreDeriv k c z) z := hadd
  have h6 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => bSwap k
      (z + ((R ^ 2 - ‖z - c‖ ^ 2) - z k) • bUnit k))
      ((bSwap k).comp (bPreDeriv k c z)) z :=
    (ContinuousLinearMap.hasFDerivAt (bSwap k)).comp z hmain
  exact h6

/-- R² - ‖z-c‖² > 0 等价于 z 落在球 B(c,R) 内（R > 0）。 -/
theorem bFlat_coord_pos_iff {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {z : EuclideanSpace ℝ (Fin n)} : (0:ℝ) < R ^ 2 - ‖z - c‖ ^ 2 ↔ z ∈ Metric.ball c R := by
  rw [Metric.mem_ball, dist_eq_norm]
  constructor
  · intro h
    nlinarith [norm_nonneg (z - c), sq_nonneg (‖z - c‖ - R), sq_nonneg (‖z - c‖ + R)]
  · intro h
    nlinarith [norm_nonneg (z - c), sq_nonneg (‖z - c‖ - R), sq_nonneg (‖z - c‖ + R)]

/-- **球的边界是 C^k 的**（R > 0、k ≥ 1）。 -/
theorem isCkBoundary_ball (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {k : ℕ} (hk : 1 ≤ k) : IsCkBoundary (Metric.ball c R) k := by
  classical
  intro x hx
  -- 边界点满足 ‖x - c‖ = R
  have hxsphere : x ∈ Metric.sphere c R := Metric.frontier_ball_subset_sphere hx
  have hxR : ‖x - c‖ = R := by
    have h := hxsphere
    rw [Metric.mem_sphere, dist_eq_norm] at h
    exact h
  have hxc : x - c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hxR
    linarith
  -- 取坐标 k₀ 使 (x - c) k₀ ≠ 0
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, (x - c) k₀ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hxc (by ext i; exact h i)
  -- Ω = {z | (z - c) k₀ ≠ 0}
  set Ω : Set (EuclideanSpace ℝ (Fin n)) := {z | (z - c) k₀ ≠ 0} with hΩdef
  have hΩopen : IsOpen Ω := by
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin n) => (z - c) k₀ := by
      have h1 : Continuous fun z : EuclideanSpace ℝ (Fin n) => bCoord k₀ (z - c) :=
        (bCoord k₀).continuous.comp (continuous_id.sub continuous_const)
      simpa [bCoord_apply] using h1
    have h2 : Ω = (fun z : EuclideanSpace ℝ (Fin n) => (z - c) k₀) ⁻¹' ({0}ᶜ) := by
      ext z
      simp [Ω]
    rw [h2]
    exact isOpen_compl_singleton.preimage hcont
  have hxΩ : x ∈ Ω := hk₀
  have hle : ((k : ℕ∞) : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hkne : ((k : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    have hk0 : k ≠ 0 := by omega
    have h1 : (k : ℕ∞) ≠ 0 := by
      simpa using hk0
    simpa using h1
  -- 反函数定理
  have hcd : ContDiffAt ℝ ((k : ℕ∞) : WithTop ℕ∞) (bFlat k₀ c R) x :=
    ((bFlat_contDiff k₀ c R).of_le hle).contDiffAt
  have hDs : HasFDerivAt (bFlat k₀ c R)
      (bEquiv hk₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x := by
    rw [bEquiv_coe]
    exact bFlat_hasFDerivAt k₀ c R x
  set Ψ₀ := hcd.toOpenPartialHomeomorph (bFlat k₀ c R) hDs hkne with hΨ₀def
  have hxsrc : x ∈ Ψ₀.source := hcd.mem_toOpenPartialHomeomorph_source hDs hkne
  have hΨ₀coe : (Ψ₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = bFlat k₀ c R :=
    hcd.toOpenPartialHomeomorph_coe hDs hkne
  set Ψ := Ψ₀.restrOpen Ω hΩopen with hΨdef
  have hΨcoe : (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = bFlat k₀ c R := by
    rw [hΨdef, OpenPartialHomeomorph.coe_restrOpen]
    exact hΨ₀coe
  have hΨeq : (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      = (Ψ₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
    rw [hΨcoe, hΨ₀coe]
  have hΨsymm : (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      = (Ψ₀.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
    rw [hΨdef, OpenPartialHomeomorph.coe_restrOpen_symm]
  have hlast : ∀ z : EuclideanSpace ℝ (Fin n),
      (Ψ z) (lastCoord (n := n)) = R ^ 2 - ‖z - c‖ ^ 2 := by
    intro z
    rw [hΨcoe]
    exact bFlat_coord k₀ c z R
  refine ⟨Ψ.source, Ψ.open_source, ?_, Ψ, subset_rfl, ?_, ?_, ?_⟩
  · -- x ∈ Ψ.source
    rw [hΨdef, OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hxsrc, hxΩ⟩
  · -- ContDiffOn Ψ
    rw [hΨcoe]
    exact ((bFlat_contDiff k₀ c R).of_le hle).contDiffOn
  · -- ContDiffOn Ψ.symm
    rw [hΨsymm]
    intro b hb
    -- 取 z = Ψ.symm b
    set z : EuclideanSpace ℝ (Fin n) := Ψ.symm b with hzdef
    have hzb : Ψ z = b := Ψ.right_inv hb
    have hzV : z ∈ Ψ.source := Ψ.map_target hb
    have hzV' : z ∈ Ψ₀.source ∧ z ∈ Ω := by
      rw [hΨdef, OpenPartialHomeomorph.restrOpen_source] at hzV
      exact hzV
    have hzΩ : (z - c) k₀ ≠ 0 := hzV'.2
    have hbT : b ∈ Ψ₀.target := by
      rw [← hzb, hΨeq]
      exact Ψ₀.map_source hzV'.1
    have hsymmb : Ψ₀.symm b = z := by
      rw [← hzb, hΨeq]
      exact Ψ₀.left_inv hzV'.1
    have hDa : HasFDerivAt
        (Ψ₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (bEquiv hzΩ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (Ψ₀.symm b) := by
      rw [hsymmb, hΨ₀coe, bEquiv_coe]
      exact bFlat_hasFDerivAt k₀ c R z
    have hca : ContDiffAt ℝ ((k : ℕ∞) : WithTop ℕ∞)
        (Ψ₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Ψ₀.symm b) := by
      rw [hsymmb, hΨ₀coe]
      exact ((bFlat_contDiff k₀ c R).of_le hle).contDiffAt
    exact (Ψ₀.contDiffAt_symm hbT hDa hca).contDiffWithinAt
  · -- 像集条件
    ext y
    constructor
    · rintro ⟨z, ⟨hzU, hzV⟩, rfl⟩
      refine ⟨Ψ.map_source hzV, ?_⟩
      rw [hlast z]
      exact (bFlat_coord_pos_iff hR).mpr hzU
    · rintro ⟨hyT, hypos⟩
      refine ⟨Ψ.symm y, ⟨?_, Ψ.map_target hyT⟩, Ψ.right_inv hyT⟩
      have hpos : (0:ℝ) < R ^ 2 - ‖Ψ.symm y - c‖ ^ 2 := by
        rw [← hlast (Ψ.symm y), Ψ.right_inv hyT]
        exact hypos
      exact (bFlat_coord_pos_iff hR).mp hpos

end Ball


/-! ## 2. 情形 (4)：W₀^{1,p}(U) ⊂⊂ L^q(U) -/

/-- Sobolev 共轭指数 p*（ℝ≥0∞ 版本）：p < n 时为 np/(n-p)，p ≥ n 时为 ∞
（`theorem:Rellich--Kondrachov紧性定理`（`section-07.tex` 第 87–109 行）陈述中对 p* 的约定）。 -/
noncomputable def rkPstar (n : ℕ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p < ENNReal.ofReal (n : ℝ) then
    ENNReal.ofReal (sobolevIneq.conjugateExponent n p.toReal)
  else ⊤

/-- **情形 (4)**（LaTeX 450–457 行）：U 为 ℝⁿ 的有界开子集、1 ≤ p ≤ ∞、
1 ≤ q < p* 时 W₀^{1,p}(U) ⊂⊂ L^q(U)。

证明按笔记：取包含 U 的足够大的球 V = B(0, |S|+1)（isCkBoundary_ball 给出 V 的
C¹ 边界），由情形 (1)(2)(3) 得 RkEmbedding p q V，再用 rk_rellich0_of_rk
（零延拓 + 拉回）得到 W₀^{1,p}(U) ⊂⊂ L^q(U)。

n = 1 的缺口：情形 (2)（p = n = 1）的证明需要 max{1, nq/(n+q)} < p' < n，
n = 1 时该区间为空（1 ≤ p' 与 p' < 1 矛盾），故本陈述只对 2 ≤ n 给出。 -/
theorem rk_rellich_case4 [NeZero n] (hn2 : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hpq : q < rkPstar n p) :
    RkEmbedding0 p q U := by
  classical
  -- 包含 U 的球 V
  obtain ⟨S, hS⟩ := hUb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set V : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (|S| + 1) with hVdef
  have hUV : U ⊆ V := by
    rw [hVdef]
    intro z hz
    have h1 : dist z (0 : EuclideanSpace ℝ (Fin n)) ≤ S := by
      have h := hS hz
      rwa [Metric.mem_closedBall] at h
    rw [Metric.mem_ball]
    have h2 : S ≤ |S| := le_abs_self S
    linarith
  have hVopen : IsOpen V := by rw [hVdef]; exact Metric.isOpen_ball
  have hVb : Bornology.IsBounded V := by rw [hVdef]; exact Metric.isBounded_ball
  have hC1 : IsCkBoundary V 1 := by
    rw [hVdef]
    exact isCkBoundary_ball (n := n) 0 (by positivity) (k := 1) le_rfl
  have hqtop : q ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hpq le_top)
  have hq1' : (1:ℝ) ≤ q.toReal := by
    have h := ENNReal.toReal_mono hqtop hq1
    simpa using h
  have hEmb : RkEmbedding p q V := by
    rcases lt_trichotomy p (ENNReal.ofReal (n : ℝ)) with hlt | heq | hgt
    · -- p < n：情形 (1)
      have hptop : p ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt le_top)
      have hp1' : (1:ℝ) ≤ p.toReal := by
        have h := ENNReal.toReal_mono hptop hp1
        simpa using h
      have hpn : p.toReal < (n:ℝ) := by
        have h := (ENNReal.toReal_lt_toReal hptop ENNReal.ofReal_ne_top).mpr hlt
        simpa using h
      have hpstar : rkPstar n p
          = ENNReal.ofReal (sobolevIneq.conjugateExponent n p.toReal) := by
        rw [rkPstar, ite_eq_left hlt]
      have hqlt : q.toReal < sobolevIneq.conjugateExponent n p.toReal := by
        have h := hpq
        rw [hpstar] at h
        have hc0 : 0 ≤ sobolevIneq.conjugateExponent n p.toReal :=
          le_of_lt (sobolevIneq.conjugateExponent_pos (by linarith) hpn)
        have h' := (ENNReal.toReal_lt_toReal hqtop ENNReal.ofReal_ne_top).mpr h
        simpa [ENNReal.toReal_ofReal hc0] using h'
      have hres := rk_rellich_case1 hVopen hVb hC1 hp1' hpn hq1' hqlt
      simpa only [ENNReal.ofReal_toReal hptop, ENNReal.ofReal_toReal hqtop] using hres
    · -- p = n：情形 (2)
      rw [heq]
      have hres := rk_rellich_case2 hVopen hVb hC1 hn2 hq1'
      simpa only [ENNReal.ofReal_toReal hqtop] using hres
    · -- p > n：情形 (3)
      exact rk_rellich_case3 hVopen hVb hC1 hgt q hq1
  exact rk_rellich0_of_rk hUo hUb hUV hVopen hp1 hq1 hEmb

end LeanProject.PDE.Ch05
