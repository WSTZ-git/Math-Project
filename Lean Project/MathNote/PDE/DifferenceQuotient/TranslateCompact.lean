import Mathlib

/-!
# 紧集平移的紧性与小幅平移保持在内（§4 的初等拓扑事实）

对应 LaTeX：`Chapter-05/section-04.tex`

* `proposition:紧集平移与紧参数平移集`（行 176）
* `proposition:开集内部小幅平移后仍在原本开集中`（行 244）

本文件把这两条初等命题形式化，补上 `DifferenceQuotient` 中缺失的陈述。
`DifferenceQuotient.precompact_translate` 只证明了「坐标方向的小步长平移仍落在 `U` 内」，
既没有 `K + A` 的紧性，也没有相对紧（`⋐`）的结论，故不能替代本文件的命题。

为避免 `Set` 的点式加法实例带来的合一问题，Minkowski 和一律写成
笔记中的集合构造式 `{y | ∃ x ∈ K, ∃ a ∈ A, x + a = y}`。
-/

open Set

namespace LeanProject.PDE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Minkowski 和 `K + A`（笔记的定义式）。 -/
def minkowskiSum (K A : Set E) : Set E := {y : E | ∃ x ∈ K, ∃ a ∈ A, x + a = y}

omit [NormedSpace ℝ E] in
/-- `minkowskiSum K A` 是 `K × A` 在加法下的像。 -/
theorem minkowskiSum_eq_image (K A : Set E) :
    minkowskiSum K A = (fun p : E × E => p.1 + p.2) '' (K ×ˢ A) := by
  ext y
  constructor
  · rintro ⟨x, hx, a, ha, rfl⟩
    exact ⟨(x, a), ⟨hx, ha⟩, rfl⟩
  · rintro ⟨⟨x, a⟩, ⟨hx, ha⟩, rfl⟩
    exact ⟨x, hx, a, ha, rfl⟩

/-! ## 1. 紧集平移的紧性 -/

/-- **两个紧集的 Minkowski 和仍紧**（`proposition:紧集平移与紧参数平移集` 的第一句）。

即 `K + A = {x + a : x ∈ K, a ∈ A}` 紧。 -/
theorem isCompact_minkowskiSum {K A : Set E} (hK : IsCompact K) (hA : IsCompact A) :
    IsCompact (minkowskiSum K A) := by
  rw [minkowskiSum_eq_image]
  exact (hK.prod hA).image (by fun_prop)

/-- **固定向量的平移保持紧性**（`proposition:紧集平移与紧参数平移集` (1)）：

`K + a = {x + a : x ∈ K}` 紧。 -/
theorem isCompact_translate_of_isCompact {K : Set E} (hK : IsCompact K) (a : E) :
    IsCompact (minkowskiSum K {a}) :=
  isCompact_minkowskiSum hK isCompact_singleton

/-- **有限条「紧集 × 线段」的并仍紧**（`proposition:紧集平移与紧参数平移集` (2)）：

对有限个向量 `a_1,…,a_m`，`⋃_j {x + t a_j : x ∈ K, t ∈ [0,1]}` 紧。 -/
theorem isCompact_iUnion_segments {K : Set E} (hK : IsCompact K) {m : ℕ} (a : Fin m → E) :
    IsCompact (⋃ j : Fin m, {y : E | ∃ x ∈ K, ∃ t ∈ Icc (0 : ℝ) 1, x + t • a j = y}) := by
  have hset : (⋃ j : Fin m, {y : E | ∃ x ∈ K, ∃ t ∈ Icc (0 : ℝ) 1, x + t • a j = y})
      = ⋃ j : Fin m, (fun p : E × ℝ => p.1 + p.2 • a j) '' (K ×ˢ Icc (0 : ℝ) 1) := by
    ext y
    simp only [mem_iUnion, mem_ofPred_eq, mem_image, mem_prod, mem_Icc]
    constructor
    · rintro ⟨j, x, hx, t, ht, rfl⟩
      exact ⟨j, ⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    · rintro ⟨j, ⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      exact ⟨j, x, hx, t, ht, rfl⟩
  rw [hset]
  exact isCompact_iUnion (fun j => (hK.prod isCompact_Icc).image (by fun_prop))

/-! ## 2. 小幅平移后仍在开集中 -/

/-- **开集内部小幅平移后仍在原本开集中**（`proposition:开集内部小幅平移后仍在原本开集中`）。

设 `U` 开、`V ⋐ U`（即 `closure V` 紧且 `closure V ⊆ U`，对应笔记的 `∅ ≠ V ⊂⊂ U`；
非空性在陈述中不用）。则存在 `δ > 0`，使对任意有限族 `a_1,…,a_m` 满足
`|a_j| < δ`，集合
`⋃_j {x + t a_j : x ∈ closure V, t ∈ [0,1]}` 仍紧且含于 `U`。

`δ` 即「`V` 到 `∂U` 的距离」，本证明用 `cthickening δ (closure V) ⊆ U` 刻画。
特别地取单元素族与 `t = 1` 得 `closure V + a ⊆ U`（见下一条）。 -/
theorem exists_segments_subset_of_isCompact_subset_open {U V : Set E} (hUo : IsOpen U)
    (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U) :
    ∃ δ > 0, ∀ (m : ℕ) (a : Fin m → E), (∀ j, ‖a j‖ < δ) →
      IsCompact (⋃ j : Fin m, {y : E | ∃ x ∈ closure V, ∃ t ∈ Icc (0 : ℝ) 1,
        x + t • a j = y}) ∧
      (⋃ j : Fin m, {y : E | ∃ x ∈ closure V, ∃ t ∈ Icc (0 : ℝ) 1, x + t • a j = y}) ⊆ U := by
  obtain ⟨δ, hδ0, hδU⟩ := hVc.exists_cthickening_subset_open hUo hVU
  refine ⟨δ, hδ0, fun m a ha => ⟨isCompact_iUnion_segments hVc a, ?_⟩⟩
  intro y hy
  rw [mem_iUnion] at hy
  obtain ⟨j, x, hx, t, ht, rfl⟩ := hy
  have ht0 : 0 ≤ t := ht.1
  have hnorm : ‖t • a j‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    calc t * ‖a j‖ ≤ 1 * ‖a j‖ := by gcongr; exact ht.2
      _ = ‖a j‖ := one_mul _
      _ < δ := ha j
  have hdist : dist (x + t • a j) x < δ := by
    rw [dist_eq_norm]
    have hsub : x + t • a j - x = t • a j := add_sub_cancel_left _ _
    rw [hsub]
    exact hnorm
  have hmem : x + t • a j ∈ Metric.thickening δ (closure V) :=
    Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa [dist_comm] using hdist⟩
  exact hδU (Metric.thickening_subset_cthickening δ (closure V) hmem)

/-- 上一命题的单向量特例（`|a| < δ` 时 `closure V + a ⊆ U` 且紧）。 -/
theorem exists_translate_subset_of_isCompact_subset_open {U V : Set E} (hUo : IsOpen U)
    (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U) :
    ∃ δ > 0, ∀ a : E, ‖a‖ < δ →
      minkowskiSum (closure V) {a} ⊆ U ∧ IsCompact (minkowskiSum (closure V) {a}) := by
  obtain ⟨δ, hδ0, hδU⟩ := hVc.exists_cthickening_subset_open hUo hVU
  refine ⟨δ, hδ0, fun a ha => ⟨?_, ?_⟩⟩
  · rintro y ⟨x, hx, a', ha', rfl⟩
    have haa : a' = a := by simpa using ha'
    rw [haa]
    have hdist : dist (x + a) x < δ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact ha
    have hmem : x + a ∈ Metric.thickening δ (closure V) :=
      Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa [dist_comm] using hdist⟩
    exact hδU (Metric.thickening_subset_cthickening δ (closure V) hmem)
  · exact isCompact_translate_of_isCompact hVc a

end LeanProject.PDE
