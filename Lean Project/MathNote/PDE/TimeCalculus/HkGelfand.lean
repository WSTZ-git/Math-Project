import MathNote.PDE.TimeCalculus.HkDensity

/-!
# Gelfand 三元组 `H² ⊂ H¹ ⊂ (H²)*` 的第二条腿

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`）。

`HkSpace.lean` 给出非零迹 bundled `H¹`、`H²` 与压缩嵌入
`hkToPrev : HkHilb Ω 2 →L[ℝ] HkHilb Ω 1`；`HkDensity.lean` 证明 `H²` 在 `H¹` 中稠密
（等价地 `hkToPrev` 的像稠密）。本文补上三元组的**第二条腿**：

* `hkToDual : HkHilb Ω 1 →L[ℝ] StrongDual ℝ (HkHilb Ω 2)`，
  `hkToDual x = (y ↦ ⟪x, hkToPrev y⟫_{H¹})`（即 `H¹` 经内积连续线性地映入 `(H²)*`）；
* `hkToDual_injective`：它是**单射**。证明正是稠密性的用处：
  `hkToDual x = 0` ⟹ 内积在 `range hkToPrev` 上为零 ⟹ 由连续性在
  `closure (range) = univ` 上为零 ⟹ 取 `z = x` 得 `⟪x, x⟫ = 0` ⟹ `x = 0`。

有了这两条，`V = HkHilb Ω 2`、`H = HkHilb Ω 1`、`V* = StrongDual ℝ V` 构成
Gelfand 三元组（`V ↪ H` 压缩嵌入 + `H ↪ V*` 单射）。下一步（未做）是
「`u ∈ L²(0,T;V)`、`u' ∈ L²(0,T;V*)` ⟹ `u` 有 `V*` 值连续代表元」。
-/

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

set_option maxHeartbeats 1000000

/-- **三元组的第二条腿**：`H¹(Ω)` 经内积连续线性映入 `(H²(Ω))*`，
`x ↦ (y ↦ ⟪x, hkToPrev y⟫_{H¹})`。

算子范数 `≤ 1`：用 Cauchy–Schwarz `‖⟪x, w⟫‖ ≤ ‖x‖‖w‖` 与 `hkToPrev` 的压缩性，
不经过 `toDualMap` 的等距性。 -/
noncomputable def hkToDual (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    HkHilb Ω 1 →L[ℝ] StrongDual ℝ (HkHilb Ω 2) :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        (InnerProductSpace.toDualMap ℝ (HkHilb Ω 1) x).comp (hkToPrev Ω 1)
      map_add' := by
        intro x y
        ext z
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
          InnerProductSpace.toDualMap_apply_apply, inner_add_left]
      map_smul' := by
        intro c x
        ext z
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
          InnerProductSpace.toDualMap_apply_apply, inner_smul_left, RingHom.id_apply,
          smul_eq_mul]
        have hc : (starRingEnd ℝ) c = c := by simp
        rw [hc] }
    1
    (fun x => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun z => ?_)
      calc ‖(InnerProductSpace.toDualMap ℝ (HkHilb Ω 1) x).comp (hkToPrev Ω 1) z‖
          = ‖inner ℝ x (hkToPrev Ω 1 z)‖ := rfl
        _ ≤ ‖x‖ * ‖hkToPrev Ω 1 z‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * ‖z‖ := by
            gcongr
            exact hk_norm_toPrev_le z
        _ = (1 * ‖x‖) * ‖z‖ := by ring)

/-- `hkToDual` 的求值公式：`(hkToDual x) y = ⟪x, hkToPrev y⟫`。 -/
@[simp]
theorem hkToDual_apply (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : HkHilb Ω 1) (z : HkHilb Ω 2) :
    hkToDual Ω x z = inner ℝ x (hkToPrev Ω 1 z) := rfl

/-- **三元组第二条腿的单射性**：`H¹ ↪ (H²)*`。

证明：若 `hkToDual x = 0`，则对一切 `y`，`⟪x, hkToPrev y⟫ = 0`；
集合 `F ⁻¹' {0}`（`F y = ⟪x, y⟫`）闭（内积连续）且包含 `range hkToPrev`，
故包含其闭包 —— 由 `hk_range_toPrev_dense` 这是全空间；
取 `y = x` 得 `⟪x, x⟫ = 0`，于是 `x = 0`。 -/
theorem hkToDual_injective [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hC1 : IsC1Boundary Ω) :
    Function.Injective (hkToDual Ω) := by
  intro x y hxy
  -- `hkToDual (x - y) = 0`
  have hzero : hkToDual Ω (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  -- 内积在 `range hkToPrev` 上为零
  set F : HkHilb Ω 1 → ℝ := fun z => inner ℝ (x - y) z with hF
  have hsub : Set.range (hkToPrev Ω 1) ⊆ F ⁻¹' ({0} : Set ℝ) := by
    rintro _ ⟨w, rfl⟩
    have hw : hkToDual Ω (x - y) w = 0 := by
      have h := congrArg (fun f : StrongDual ℝ (HkHilb Ω 2) => f w) hzero
      simpa using h
    rw [hkToDual_apply] at hw
    simpa [hF] using hw
  -- 闭包 = 全空间
  have hdense : closure (Set.range (hkToPrev Ω 1)) = Set.univ :=
    dense_iff_closure_eq.mp (hk_range_toPrev_dense hΩo hb hC1)
  have hclosed : IsClosed (F ⁻¹' ({0} : Set ℝ)) := by
    rw [hF]
    exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hinner : ∀ z : HkHilb Ω 1, inner ℝ (x - y) z = 0 := by
    intro z
    have hz : z ∈ closure (Set.range (hkToPrev Ω 1)) := by
      rw [hdense]
      exact Set.mem_univ z
    have hzF : z ∈ F ⁻¹' ({0} : Set ℝ) := closure_minimal hsub hclosed hz
    simpa [hF] using hzF
  -- 取 `z = x - y`
  have hself : inner ℝ (x - y) (x - y) = 0 := hinner (x - y)
  have hsub0 : x - y = 0 := inner_self_eq_zero.mp hself
  exact sub_eq_zero.mp hsub0

end otherSpaces

end LeanProject.PDE
