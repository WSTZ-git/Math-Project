import MathNote.PDE.DifferenceQuotient.DqwMollifyLocal
import MathNote.PDE.DifferenceQuotient.DqwSliceFatou
import MathNote.PDE.DifferenceQuotient.DqwW1pAe
import MathNote.PDE.Approximation.Approximation
import MathNote.PDE.Tools.LineIntegral

/-!
# `memW1p_of_diffQuot_bounded` 收尾：差商有界 ⟹ 弱导数（dq-69）

本文件承接 `DqwMollifyLocal.lean` / `DqwSliceFatou.lean` / `DqwW1pAe.lean`，为
Evans 5.8.2 定理 (ii) ⟹ (i) 的多维情形补砖。核心是一条**全局化技巧**：

## 全局化：乘光滑截断

局部差商界只在 `U` 的内部成立，而 `D^h ũ`（`ũ = U.indicator u`）在 `∂U` 附近有
`1/h` 量级的尖峰，故 `D^h ũ ∉ L^p(ℝⁿ)`。为此，对给定的检验函数取光滑截断
`ζ ∈ C_c^∞(U)`，令 `w = ζ · ũ`。于是 `w ∈ L^p(ℝⁿ)` 具紧支撑，且

`D^h w = ζ(·+h) · D^h ũ + ũ · D^h ζ`，

从而 `‖D^h w‖_{L^p} ≤ C + ‖ζ'‖_∞ ‖ũ‖_{L^p}` 对一切小 `|h|` 成立——**全局**界。
有了全局界，逐线论证（磨光 + liminf + 一维定理）可以整块地在 `ℝⁿ` 上做，
不需要任何局部化，也不需要**可测选取**（关键：`g := limsup_k D^{h_k}w` 自动可测，
而逐线代表元的导数只以「与 `g` 沿该线 a.e. 相等」的形式使用）。

## 本文件第 1 部分：基础可测性与切片搬运

* `aemeasurable_indicator_of_memLp`：`u ∈ L^p(↾U) ⟹ ũ = 1_U u` 关于全空间 a.e. 可测；
* `aemeasurable_translate` / `aemeasurable_diffQuot`：平移与差商保持 a.e. 可测；
* `eLpNorm_mul_le_of_ae_norm_le`：有界乘子的 `L^p` 估计；
* `ae_ae_bndPoint_of_ae` / `ae_of_ae_ae_bndPoint`：沿 `bndPoint` 的 a.e. 命题在
  `volume` 与 `volume.prod volume` 之间互相搬运（用 Tonelli 与
  `lintegral_eq_zero_iff`，不依赖 `MeasurePreserving` 的 a.e. 搬运 API）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal Convolution Pointwise

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 基础可测性：零延拓与平移 -/

/-- **零延拓的 a.e. 可测性**：若 `u ∈ L^p(volume.restrict U)`（`U` 可测），则
`U.indicator u` 关于全空间 `volume` a.e. 可测。 -/
theorem aemeasurable_indicator_of_memLp {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) {p : ℝ≥0∞} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u p (volume.restrict U)) :
    AEMeasurable (U.indicator u) volume := by
  classical
  set u' : EuclideanSpace ℝ (Fin n) → ℝ := hu.aestronglyMeasurable.mk u with hu'def
  have hu'm : Measurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : u =ᵐ[volume.restrict U] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hae' : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ U → u x = u' x :=
    (MeasureTheory.ae_restrict_iff' hU).mp hae
  have heq : U.indicator u =ᵐ[volume] U.indicator u' := by
    filter_upwards [hae'] with x hx
    by_cases hxU : x ∈ U
    · rw [Set.indicator_of_mem hxU, Set.indicator_of_mem hxU, hx hxU]
    · rw [Set.indicator_of_notMem hxU, Set.indicator_of_notMem hxU]
  exact (Measurable.indicator hu'm hU).aemeasurable.congr heq.symm

/-- **平移保持 a.e. 可测**。 -/
theorem aemeasurable_translate {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEMeasurable f volume) (c : EuclideanSpace ℝ (Fin n)) :
    AEMeasurable (fun x => f (x + c)) volume := by
  have hmp : QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) => x + c)
      volume volume :=
    (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) c)
      |>.quasiMeasurePreserving
  exact hf.comp_quasiMeasurePreserving hmp

/-- **差商的 a.e. 可测性**（`f` 全空间 a.e. 可测时）。 -/
theorem aemeasurable_diffQuot {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEMeasurable f volume)
    (i : Fin n) (h : ℝ) : AEMeasurable (diffQuot i h f) volume := by
  have h1 : AEMeasurable (fun x => f (translate i h x)) volume := aemeasurable_translate hf _
  have h2 : AEMeasurable (fun x => f (translate i h x) - f x) volume := h1.sub hf
  exact h2.div_const h

/-! ## 2. 有界乘子的 `L^p` 估计 -/

/-- **有界乘子**：若 `‖φ‖ ≤ M` a.e.，则 `‖φ · f‖_{L^p} ≤ M ‖f‖_{L^p}`。 -/
theorem eLpNorm_mul_le_of_ae_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {φ f : α → ℝ} {M : ℝ} (hφ : AEStronglyMeasurable φ μ)
    (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) :
    eLpNorm (fun x => φ x * f x) p μ ≤ ENNReal.ofReal M * eLpNorm f p μ := by
  have h1 : eLpNorm (fun x => φ x * f x) p μ ≤ eLpNorm φ ∞ μ * eLpNorm f p μ :=
    eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm p hφ
  have h2 : eLpNorm φ ∞ μ ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top hφ]
    exact eLpNormEssSup_le_of_ae_bound hM
  calc eLpNorm (fun x => φ x * f x) p μ
      ≤ eLpNorm φ ∞ μ * eLpNorm f p μ := h1
    _ ≤ ENNReal.ofReal M * eLpNorm f p μ := mul_le_mul h2 le_rfl bot_le bot_le

/-! ## 3. 切片搬运：`volume` 与 `volume.prod volume` 上的 a.e. 命题 -/

/-- 固定 `y` 时 `t ↦ bndPoint i t y` 可测。 -/
theorem measurable_bndPoint_in_t {m : ℕ} (i : Fin (m + 1)) (y : bndParam m) :
    Measurable fun t : ℝ => bndPoint (n := m) i t y := by
  have hpair : Measurable fun p : bndParam m × ℝ => bndPoint (n := m) i p.2 p.1 :=
    measurable_bndPoint_pair' i
  have h2 : Measurable fun t : ℝ => (y, t) := by fun_prop
  have h : (fun t : ℝ => bndPoint (n := m) i t y)
      = (fun p : bndParam m × ℝ => bndPoint (n := m) i p.2 p.1) ∘ (fun t => (y, t)) := rfl
  rw [h]
  exact hpair.comp h2

/-- `S.indicator 1` 沿 `bndPoint` 的内层函数关于 `t` 可测。 -/
theorem measurable_indicator_one_comp_bndPoint {m : ℕ} (i : Fin (m + 1))
    {S : Set (traceRn (m + 1))} (hS : MeasurableSet S) (y : bndParam m) :
    Measurable fun t : ℝ => (S.indicator fun _ => (1 : ℝ≥0∞)) (bndPoint (n := m) i t y) :=
  (Measurable.indicator measurable_const hS).comp (measurable_bndPoint_in_t i y)

/-- **`∀ᵐ x` ⟹ `∀ᵐ y, ∀ᵐ t`**（沿 `bndPoint` 分解）。 -/
theorem ae_ae_bndPoint_of_ae {m : ℕ} (i : Fin (m + 1))
    {P : traceRn (m + 1) → Prop} (hP : MeasurableSet {x | P x})
    (h : ∀ᵐ x ∂(volume : Measure (traceRn (m + 1))), P x) :
    ∀ᵐ y ∂(volume : Measure (bndParam m)), ∀ᵐ t, P (bndPoint (n := m) i t y) := by
  set S : Set (traceRn (m + 1)) := {x | ¬ P x} with hSdef
  have hSmeas : MeasurableSet S := hP.compl
  have hS0 : volume S = 0 := by
    rw [MeasureTheory.ae_iff (μ := (volume : Measure (traceRn (m + 1)))) (p := P)] at h
    exact h
  have hmeas1 : Measurable (S.indicator fun _ => (1 : ℝ≥0∞)) :=
    Measurable.indicator measurable_const hSmeas
  have hFmeas : Measurable fun y : bndParam m =>
      ∫⁻ t, (S.indicator fun _ => (1 : ℝ≥0∞)) (bndPoint (n := m) i t y) :=
    Measurable.lintegral_prod_right (ν := volume) (hmeas1.comp (measurable_bndPoint_pair' i))
  have hleft : ∫⁻ y, ∫⁻ t, (S.indicator fun _ => (1 : ℝ≥0∞)) (bndPoint (n := m) i t y) = 0 := by
    rw [← bnd_lintegral_split' i hmeas1, lintegral_indicator hSmeas, setLIntegral_one, hS0]
  have hy : ∀ᵐ y ∂(volume : Measure (bndParam m)),
      ∫⁻ t, (S.indicator fun _ => (1 : ℝ≥0∞)) (bndPoint (n := m) i t y) = 0 :=
    (MeasureTheory.lintegral_eq_zero_iff hFmeas).mp hleft
  filter_upwards [hy] with y hyy
  have h2 : ∀ᵐ t ∂(volume : Measure ℝ),
      (S.indicator fun _ => (1 : ℝ≥0∞)) (bndPoint (n := m) i t y) = 0 :=
    (MeasureTheory.lintegral_eq_zero_iff
      (measurable_indicator_one_comp_bndPoint i hSmeas y)).mp hyy
  filter_upwards [h2] with t ht
  by_contra hcon
  rw [Set.indicator_of_mem (show bndPoint (n := m) i t y ∈ S from hcon)] at ht
  exact one_ne_zero ht

/-- **`∀ᵐ y, ∀ᵐ t` ⟹ `∀ᵐ x`**（沿 `bndPoint` 分解）。 -/
theorem ae_of_ae_ae_bndPoint {m : ℕ} (i : Fin (m + 1))
    {P : traceRn (m + 1) → Prop} (hP : MeasurableSet {x | P x})
    (h : ∀ᵐ y ∂(volume : Measure (bndParam m)), ∀ᵐ t, P (bndPoint (n := m) i t y)) :
    ∀ᵐ x ∂(volume : Measure (traceRn (m + 1))), P x := by
  set S : Set (traceRn (m + 1)) := {x | ¬ P x} with hSdef
  have hSmeas : MeasurableSet S := hP.compl
  have hmeas1 : Measurable (S.indicator fun _ => (1 : ℝ≥0∞)) :=
    Measurable.indicator measurable_const hSmeas
  have hFmeas : Measurable fun y : bndParam m =>
      ∫⁻ t, (S.indicator fun _ => (1 : ℝ≥0∞)) (bndPoint (n := m) i t y) :=
    Measurable.lintegral_prod_right (ν := volume) (hmeas1.comp (measurable_bndPoint_pair' i))
  have h1 : ∀ᵐ y ∂(volume : Measure (bndParam m)),
      ∫⁻ t, (S.indicator fun _ => (1 : ℝ≥0∞)) (bndPoint (n := m) i t y) = 0 := by
    filter_upwards [h] with y hy
    rw [MeasureTheory.lintegral_eq_zero_iff
      (measurable_indicator_one_comp_bndPoint i hSmeas y)]
    filter_upwards [hy] with t ht
    exact Set.indicator_of_notMem (f := fun _ => (1 : ℝ≥0∞))
      (show bndPoint (n := m) i t y ∉ S from by simpa [hSdef] using ht)
  have h2 : ∫⁻ y, ∫⁻ t, (S.indicator fun _ => (1 : ℝ≥0∞)) (bndPoint (n := m) i t y) = 0 :=
    (MeasureTheory.lintegral_eq_zero_iff hFmeas).mpr h1
  have h3 : ∫⁻ x, (S.indicator fun _ => (1 : ℝ≥0∞)) x = 0 := by
    rw [bnd_lintegral_split' i hmeas1]; exact h2
  rw [lintegral_indicator hSmeas, setLIntegral_one] at h3
  have h4 : volume {x : traceRn (m + 1) | ¬ P x} = 0 := by simpa [hSdef] using h3
  exact (MeasureTheory.ae_iff (F := Measure (traceRn (m + 1)))
    (μ := (volume : Measure (traceRn (m + 1)))) (p := P)).mpr h4

/-! ## 5. 关键 API 卡点的解决：`D^h ũ` 是**全空间** a.e. 可测的

`dq-68` 留下的唯一 API 卡点是：把 `eLpNorm_mollify_restrict_le` 用于
`f = D^h ũ`（`ũ = U.indicator u`）时，需要 `AEMeasurable f volume`，而 `ũ`
只由 `MemLp u p (volume.restrict U)` 给出。**该卡点不需要改动
`eLpNorm_mollify_restrict_le` 的假设**：`ũ` 本来就是全空间 a.e. 可测的
（`aemeasurable_indicator_of_memLp`），而差商与平移保持 a.e. 可测
（`aemeasurable_diffQuot`、`aemeasurable_translate`）。更强地，`ũ` 是全空间
**局部可积**的（`memLp_indicator_of_memLp`），故 `LocallyIntegrable.aestronglyMeasurable`
也给出同一结论。

这比 `dq-68` 的方案 1（把假设弱化成 `AEMeasurable f (volume.restrict W)`）更省：
后者会在 216 行证明的 Tonelli 步（`volume.prod volume` 上的
`AEMeasurable Ψ`）处引入新的麻烦，因为 `f` 在 `W` 外的可测性无从获得；
而 `ũ` 在 `W` 外**恒为 0**，本就没有这个问题。 -/

/-- **`ũ` 属于 `L^p(ℝⁿ)`**（零延拓）。 -/
theorem memLp_indicator_of_memLp {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) {p : ℝ≥0∞} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u p (volume.restrict U)) :
    MemLp (U.indicator u) p volume :=
  (MeasureTheory.memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr hu

/-- **API 卡点（已解决）**：零延拓的差商 `D^h ũ` 关于**全空间** `volume` a.e. 可测。

这正是 `eLpNorm_mollify_restrict_le`（用于 `f = D^h ũ`）所缺的那条假设。 -/
theorem aemeasurable_diffQuot_indicator {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) {p : ℝ≥0∞} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u p (volume.restrict U)) (i : Fin n) (h : ℝ) :
    AEMeasurable (diffQuot i h (U.indicator u)) volume :=
  aemeasurable_diffQuot (aemeasurable_indicator_of_memLp hU hu) i h

end LeanProject.PDE
