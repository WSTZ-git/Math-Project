import Mathlib
import MathNote.PDE.Trace.TraceBase

/-!
# 边界测度层：坐标超平面上的曲面测度、散度定理与迹不等式

对应 Evans §5.4（扩张定理）与 §5.5（迹定理）证明中**共用的边界测度工具**。
本文件补上 `Trace.lean` 中 `traceHalfSpaceEstimate`（Step 1）与
`traceOperatorData_nonempty`（Step 4–5 的 Gauss–Green 公式）所缺的底层。

## 约定

为避免 `n - 1` 的算术噪声，本文件统一把环境空间取为 `traceRn (n+1) = ℝⁿ⁺¹`，
于是坐标超平面 `Hp i c = {x | x i = c}` 是 `n` 维的，曲面测度为
`ℋ^{n+1-1} = ℋⁿ`（与 `Trace.lean` 中 `n` 替换为 `n+1` 完全一致）。

* **Item 1**：坐标超平面上的曲面测度 `bndSurfMeasure i c`（沿坐标卡拉回的 `n` 维
  Lebesgue 测度）、平移/伸缩不变性、σ-有限性、变量替换公式与余面积（coarea）公式；
* **Item 2**：**半空间散度定理**（主定理）
  `∫_{xᵢ>0} Dᵢu = -∫_{xᵢ=0} u dσ`，证明走"沿 `eᵢ` 方向的一元微积分基本定理 + Fubini"，
  绕开一般曲面测度理论；
* **Item 3**：**超平面上的迹不等式**（`eq:ch05-证明-半空间估计` = `traceHalfSpaceEstimate`），
  由一元 Sobolev 迹估计 `|g(0)|^p ≤ C∫(|g|^p+|g'|^p)` 沿其余坐标积分得到；
* **Item 4**：有界 `C¹` 区域上的曲面测度与散度定理已证明的部分，以及整体版本的组装陈述。

## 设计说明

`EuclideanSpace ℝ (Fin (n+1))` 与乘积空间 `Fin (n+1) → ℝ` 只差 `WithLp` 包装，
`PiLp.volume_preserving_ofLp` 说明两者之间的转换保测度。因此"把第 `i` 个坐标切出来"
实现为可测等价 `bndSplitEquiv i : traceRn (n+1) ≃ᵐ ℝ × (Fin n → ℝ)`（即
`piFinSuccAbove`），它保测度（`bnd_measurePreserving_split`），于是 Fubini/Tonelli 直接可用。
超平面 `Hp i c` 的参数化是 `bndPoint i c : (Fin n → ℝ) → traceRn (n+1)`。

## 下游解锁

* `bnd_halfspace_divergence` → `Trace.lean` 的 `traceOperatorData_nonempty`（Step 4–5 Gauss–Green）；
* `bnd_trace_inequality` → `Trace.lean` 的 `traceHalfSpaceEstimate`（Step 1）；
* `bnd_lintegral_surfMeasure` → Step 2 的曲面测度变量替换。
-/

open MeasureTheory Measure
open scoped Topology ENNReal Pointwise

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## Item 0：坐标卡与基本定义 -/

/-- 超平面的参数空间 `Fin n → ℝ`（配乘积 Lebesgue 测度）。 -/
abbrev bndParam (n : ℕ) : Type := Fin n → ℝ

/-- 坐标超平面的坐标卡：把 `y : Fin n → ℝ` 放进除第 `i` 个坐标以外的所有位置，
第 `i` 个坐标取常值 `c`。等价地 `y ↦ bndPoint i 0 y + c • eᵢ`（见 `bndPoint_eq_base_add`）。 -/
noncomputable def bndPoint (i : Fin (n + 1)) (c : ℝ) (y : bndParam n) : traceRn (n + 1) :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i c y)

/-- 坐标超平面 `Hp i c = {x | x i = c}`。 -/
def bndHyperplane (i : Fin (n + 1)) (c : ℝ) : Set (traceRn (n + 1)) := {x | x i = c}

/-- 坐标半空间 `{x | 0 < x i}`（沿 `eᵢ` 方向的平直边界区域）。 -/
def bndHalfSpace (i : Fin (n + 1)) : Set (traceRn (n + 1)) := {x | 0 < x i}

/-- 柱集 `{x | x i ∈ s}`（"平板"）。 -/
def bndSlab (i : Fin (n + 1)) (s : Set ℝ) : Set (traceRn (n + 1)) := {x | x i ∈ s}

/-- 坐标方向 `eᵢ = EuclideanSpace.single i 1`（散度定理中的法向）。 -/
noncomputable def bndAxisDir (i : Fin (n + 1)) : traceRn (n + 1) :=
  EuclideanSpace.single i 1

/-- **坐标超平面上的曲面测度** `bndSurfMeasure i c = ℒⁿ ↾ Hp i c`：
把 `n` 维 Lebesgue 测度沿坐标卡 `bndPoint i c` 推到超平面上。

这是 `Trace.lean` 中 `traceHyperplaneMeasure i = ℋⁿ↾{xᵢ=0}` 的可计算版本。 -/
noncomputable def bndSurfMeasure (i : Fin (n + 1)) (c : ℝ) : Measure (traceRn (n + 1)) :=
  Measure.map (bndPoint i c) volume

/-- 把 `ℝⁿ⁺¹` 分解为"第 `i` 个坐标"与"其余坐标"的可测等价（Fubini 的载体）。 -/
noncomputable def bndSplitEquiv (i : Fin (n + 1)) :
    traceRn (n + 1) ≃ᵐ ℝ × bndParam n :=
  (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)

/-! ## 基础引理：坐标卡的代数与测度性质 -/

section Basic

variable (i : Fin (n + 1))

/-- `Fin.insertNth` 的仿射结构：插入 `t` = 插入 `0` 再加 `t • eᵢ`。 -/
theorem insertNth_eq_base_add_smul (t : ℝ) (y : bndParam n) :
    (Fin.insertNth (α := fun _ => ℝ) i t y : Fin (n + 1) → ℝ)
      = Fin.insertNth (α := fun _ => ℝ) i 0 y + t • (Pi.single i 1 : Fin (n + 1) → ℝ) := by
  refine Fin.insertNth_eq_iff.2 ⟨?_, ?_⟩
  · simp
  · funext j
    simp [Fin.removeNth, Fin.succAbove_ne]

/-- 坐标卡的"基点 + 法向"分解。 -/
theorem bndPoint_eq_base_add (c : ℝ) (y : bndParam n) :
    bndPoint (n := n) i c y = bndPoint i 0 y + c • bndAxisDir i := by
  rw [bndPoint, insertNth_eq_base_add_smul, bndPoint, bndAxisDir,
    WithLp.toLp_add, WithLp.toLp_smul, PiLp.toLp_single]

/-- 坐标卡沿法向的平移公式（Item 2 的一元 FTC 归约的核心）。 -/
theorem bndPoint_eq_add (c t : ℝ) (y : bndParam n) :
    bndPoint (n := n) i t y = bndPoint i c y + (t - c) • bndAxisDir i := by
  rw [bndPoint_eq_base_add i t y, bndPoint_eq_base_add i c y, sub_smul]
  abel

/-- 坐标卡的第 `i` 个坐标就是 `c`。 -/
@[simp]
theorem bndPoint_apply_same (c : ℝ) (y : bndParam n) : bndPoint (n := n) i c y i = c := by
  rw [bndPoint, PiLp.toLp_apply, Fin.insertNth_apply_same]

/-- 坐标卡在其余坐标上就是 `y`。 -/
@[simp]
theorem bndPoint_apply_succAbove (c : ℝ) (y : bndParam n) (j : Fin n) :
    bndPoint (n := n) i c y (i.succAbove j) = y j := by
  rw [bndPoint, PiLp.toLp_apply, Fin.insertNth_apply_succAbove]

/-- `bndSplitEquiv` 的显式公式：第 `i` 个坐标与其余坐标。 -/
theorem bndSplitEquiv_apply (x : traceRn (n + 1)) :
    bndSplitEquiv i x = (x i, fun j => x (i.succAbove j)) := by
  rw [bndSplitEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_apply]
  rfl

/-- `bndSplitEquiv` 的逆的显式公式：`bndPoint`。 -/
theorem bndSplitEquiv_symm_apply (t : ℝ) (y : bndParam n) :
    (bndSplitEquiv i).symm (t, y) = bndPoint i t y := by
  have h : bndSplitEquiv i (bndPoint (n := n) i t y) = (t, y) := by
    rw [bndSplitEquiv_apply]
    simp
  rw [← h, MeasurableEquiv.symm_apply_apply]

/-- **Fubini 的测度论载体**：`bndSplitEquiv` 保测度。 -/
theorem bnd_measurePreserving_split :
    MeasurePreserving (bndSplitEquiv i) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (fun x : traceRn (n + 1) => x.ofLp) volume
      (volume : Measure (Fin (n + 1) → ℝ)) := PiLp.volume_preserving_ofLp (Fin (n + 1))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i) volume
      (volume.prod volume) := volume_preserving_piFinSuccAbove _ i
  have h3 : MeasurePreserving
      (fun x : traceRn (n + 1) =>
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i) x.ofLp)
      volume (volume.prod volume) := h2.comp h1
  have hfun : (fun x : traceRn (n + 1) =>
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i) x.ofLp)
      = ⇑(bndSplitEquiv i) := by
    funext x
    rfl
  simpa only [hfun] using h3

/-- 坐标卡是单射。 -/
theorem bndPoint_injective (c : ℝ) : Function.Injective (bndPoint (n := n) i c) := by
  intro y₁ y₂ h
  have h' : bndPoint (n := n) i 0 y₁ + c • bndAxisDir i
      = bndPoint i 0 y₂ + c • bndAxisDir i := by
    rw [← bndPoint_eq_base_add, ← bndPoint_eq_base_add]
    exact h
  have h'' := add_right_cancel h'
  have h3 := congrArg WithLp.ofLp h''
  funext j
  have := congrFun h3 (i.succAbove j)
  simpa using this

/-- 坐标卡 `bndPoint i c` 是可测嵌入。 -/
theorem measurableEmbedding_bndPoint (c : ℝ) :
    MeasurableEmbedding (bndPoint (n := n) i c) := by
  have h1 : MeasurableEmbedding (fun p : ℝ × bndParam n =>
      WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm p)) :=
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding.comp
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm.measurableEmbedding
  have h2 : MeasurableEmbedding (Prod.mk (c : ℝ) : bndParam n → ℝ × bndParam n) :=
    measurableEmbedding_prodMk_left c
  have h3 := h1.comp h2
  convert h3 using 1
  · ext y
    simp [bndPoint, MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- 坐标卡可测。 -/
theorem measurable_bndPoint (c : ℝ) : Measurable (bndPoint (n := n) i c) :=
  (measurableEmbedding_bndPoint i c).measurable

/-- 坐标卡的像恰是坐标超平面。 -/
theorem range_bndPoint (c : ℝ) :
    Set.range (bndPoint (n := n) i c) = bndHyperplane i c := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    simp [bndHyperplane]
  · intro hx
    have hx' : x.ofLp i = c := hx
    exact ⟨i.removeNth x.ofLp, by rw [bndPoint, ← hx', Fin.insertNth_self_removeNth]⟩

/-- 坐标卡沿"平行于超平面"的平移公式。 -/
theorem bndPoint_add_parallel (c : ℝ) (y : bndParam n) (w : traceRn (n + 1))
    (hw : w i = 0) :
    bndPoint (n := n) i c y + w = bndPoint i c (y + i.removeNth w.ofLp) := by
  apply PiLp.ext
  intro j
  show (bndPoint (n := n) i c y + w).ofLp j
      = (bndPoint (n := n) i c (y + i.removeNth w.ofLp)).ofLp j
  simp only [bndPoint, PiLp.toLp_apply, WithLp.ofLp_add, Pi.add_apply]
  rcases Fin.eq_self_or_eq_succAbove (p := i) j with h | ⟨k, hk⟩
  · rw [h, Fin.insertNth_apply_same, Fin.insertNth_apply_same,
      show w.ofLp i = 0 from hw, add_zero]
  · rw [hk, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    rfl

/-- 坐标卡沿"以原点为中心的伸缩"的公式。 -/
theorem bndPoint_smul (c r : ℝ) (y : bndParam n) :
    r • bndPoint (n := n) i c y = bndPoint i (r * c) (r • y) := by
  conv_lhs => rw [bndPoint, ← WithLp.toLp_smul, ← Pi.smul_apply]
  rw [bndPoint, ← Pi.smul_apply]
  congr 1
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩ <;> simp [Pi.smul_apply]

/-- 超平面可测。 -/
theorem measurableSet_bndHyperplane (c : ℝ) :
    MeasurableSet (bndHyperplane (n := n) i c) := by
  have h : bndHyperplane (n := n) i c = (bndSplitEquiv i) ⁻¹' (Prod.fst ⁻¹' {c}) := by
    ext x
    simp [bndHyperplane, bndSplitEquiv_apply]
  rw [h]
  exact (measurable_fst (measurableSet_singleton c)).preimage (bndSplitEquiv i).measurable

/-- 半空间可测。 -/
theorem measurableSet_bndHalfSpace :
    MeasurableSet (bndHalfSpace (n := n) i) := by
  have h : bndHalfSpace (n := n) i = (bndSplitEquiv i) ⁻¹' (Prod.fst ⁻¹' Set.Ioi 0) := by
    ext x
    simp [bndHalfSpace, bndSplitEquiv_apply]
  rw [h]
  exact (measurable_fst measurableSet_Ioi).preimage (bndSplitEquiv i).measurable

/-- 柱集可测。 -/
theorem measurableSet_bndSlab {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet (bndSlab (n := n) i s) := by
  have h : bndSlab (n := n) i s = (bndSplitEquiv i) ⁻¹' (Prod.fst ⁻¹' s) := by
    ext x
    simp [bndSlab, bndSplitEquiv_apply]
  rw [h]
  exact (measurable_fst hs).preimage (bndSplitEquiv i).measurable

/-- 曲面测度集中在坐标超平面上。 -/
theorem bndSurfMeasure_compl_hyperplane (c : ℝ) :
    bndSurfMeasure (n := n) i c (bndHyperplane i c)ᶜ = 0 := by
  have hpre : bndPoint (n := n) i c ⁻¹' (bndHyperplane i c)ᶜ = ∅ := by
    ext y
    simp [bndHyperplane]
  rw [bndSurfMeasure, Measure.map_apply (measurable_bndPoint i c)
    (measurableSet_bndHyperplane i c).compl, hpre, measure_empty]

/-- 限制在超平面上不改变曲面测度。 -/
theorem bndSurfMeasure_restrict_hyperplane (c : ℝ) :
    (bndSurfMeasure (n := n) i c).restrict (bndHyperplane i c) = bndSurfMeasure i c := by
  refine restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  have h : {a : traceRn (n + 1) | ¬ a ∈ bndHyperplane i c} = (bndHyperplane i c)ᶜ := rfl
  rw [h]
  exact bndSurfMeasure_compl_hyperplane i c

/-- **σ-有限性**：坐标超平面上的曲面测度是 σ-有限的。 -/
theorem bnd_sigmaFinite_surfMeasure (c : ℝ) :
    SigmaFinite (bndSurfMeasure (n := n) i c) :=
  (measurableEmbedding_bndPoint i c).sigmaFinite_map

/-- **变量替换公式**（非负版本）：超平面上的积分 = 参数空间上的积分。 -/
theorem bnd_lintegral_surfMeasure (c : ℝ) {f : traceRn (n + 1) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(bndSurfMeasure (n := n) i c) = ∫⁻ y, f (bndPoint i c y) := by
  rw [bndSurfMeasure, lintegral_map hf (measurable_bndPoint i c)]

/-- **变量替换公式**（Bochner 版本）。 -/
theorem bnd_integral_surfMeasure (c : ℝ) {f : traceRn (n + 1) → ℝ}
    (hf : AEStronglyMeasurable f (bndSurfMeasure (n := n) i c)) :
    ∫ x, f x ∂(bndSurfMeasure (n := n) i c) = ∫ y, f (bndPoint i c y) :=
  integral_map (measurable_bndPoint i c).aemeasurable hf

end Basic

/-! ## Item 1 续：Fubini/Tonelli 与余面积公式 -/

section Coarea

/-- **Tonelli**：`ℝⁿ⁺¹` 上的非负积分化为"沿第 `i` 个坐标 + 其余坐标"的迭代积分
（余面积公式的测度论形式）。 -/
theorem bnd_lintegral_split (i : Fin (n + 1)) {f : traceRn (n + 1) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ t, ∫⁻ y, f (bndPoint i t y) := by
  have hsplit := MeasurePreserving.symm (bndSplitEquiv i) (bnd_measurePreserving_split i)
  have h1 : ∫⁻ x, f x
      = ∫⁻ a : ℝ × bndParam n, f ((bndSplitEquiv i).symm a) ∂(volume.prod volume) :=
    (MeasurePreserving.lintegral_comp hsplit hf).symm
  rw [h1]
  have h2 : ∫⁻ a : ℝ × bndParam n, f ((bndSplitEquiv i).symm a) ∂(volume.prod volume)
      = ∫⁻ t : ℝ, ∫⁻ y : bndParam n, f ((bndSplitEquiv i).symm (t, y)) :=
    lintegral_prod _ (hf.comp (MeasurableEquiv.measurable _)).aemeasurable
  rw [h2]
  simp only [bndSplitEquiv_symm_apply]

/-- **Fubini**：`ℝⁿ⁺¹` 上的 Bochner 积分化为迭代积分。 -/
theorem bnd_integral_split (i : Fin (n + 1)) {f : traceRn (n + 1) → ℝ} (hf : Integrable f volume) :
    ∫ x, f x = ∫ t, ∫ y, f (bndPoint i t y) := by
  have hsplit := bnd_measurePreserving_split (n := n) i
  have hsymm : MeasurePreserving (bndSplitEquiv i).symm (volume.prod volume) volume :=
    MeasurePreserving.symm (bndSplitEquiv i) hsplit
  have h1 : ∫ x, f x
      = ∫ a : ℝ × bndParam n, f ((bndSplitEquiv i).symm a) ∂(volume.prod volume) :=
    (MeasurePreserving.integral_comp hsymm
      (MeasurableEquiv.measurableEmbedding (bndSplitEquiv i).symm) f).symm
  rw [h1]
  have h2 : ∫ a : ℝ × bndParam n, f ((bndSplitEquiv i).symm a) ∂(volume.prod volume)
      = ∫ t : ℝ, ∫ y : bndParam n, f ((bndSplitEquiv i).symm (t, y)) :=
    integral_prod _ (hsymm.integrable_comp_of_integrable hf)
  rw [h2]
  simp only [bndSplitEquiv_symm_apply]

/-- **余面积公式（coarea）**：`ℝⁿ⁺¹` 上的积分 = 各层超平面上积分再对层参数积分。 -/
theorem bnd_lintegral_eq_integral_slices (i : Fin (n + 1)) {g : traceRn (n + 1) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, g x = ∫⁻ t, ∫⁻ x, g x ∂(bndSurfMeasure i t) := by
  rw [bnd_lintegral_split i hg]
  exact lintegral_congr fun t => (bnd_lintegral_surfMeasure i t hg).symm

/-- **余面积公式（柱集/平板版本）**：对任意可测的层参数集 `s`。 -/
theorem bnd_lintegral_slab (i : Fin (n + 1)) {s : Set ℝ} (hs : MeasurableSet s)
    {g : traceRn (n + 1) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in bndSlab i s, g x = ∫⁻ t in s, ∫⁻ y, g (bndPoint i t y) := by
  have hA : MeasurableSet (bndSlab (n := n) i s) := measurableSet_bndSlab i hs
  have h1 : ∫⁻ x in bndSlab i s, g x
      = ∫⁻ t : ℝ, ∫⁻ y : bndParam n, (bndSlab i s).indicator g (bndPoint i t y) := by
    rw [← lintegral_indicator hA]
    exact bnd_lintegral_split i (hg.indicator hA)
  rw [h1, ← lintegral_indicator hs]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ s
  · have hmem : ∀ y : bndParam n, bndPoint (n := n) i t y ∈ bndSlab i s := fun y => by
      simp [bndSlab, ht]
    rw [Set.indicator_of_mem ht]
    exact lintegral_congr fun y => Set.indicator_of_mem (hmem y) g
  · have hmem : ∀ y : bndParam n, bndPoint (n := n) i t y ∉ bndSlab (n := n) i s := fun y => by
      simp [bndSlab, ht]
    rw [Set.indicator_of_notMem ht]
    refine Eq.trans (lintegral_congr fun y => Set.indicator_of_notMem (hmem y) g) ?_
    simp

/-- **Bochner 版本的余面积公式（柱集）**：
`∫_{xᵢ ∈ s} f = ∫_{t ∈ s} ∫_{y} f(bndPoint i t y)`。 -/
theorem bnd_integral_slab (i : Fin (n + 1)) {s : Set ℝ} (hs : MeasurableSet s)
    {f : traceRn (n + 1) → ℝ} (hf : IntegrableOn f (bndSlab i s) volume) :
    ∫ x in bndSlab i s, f x = ∫ t in s, ∫ y, f (bndPoint i t y) := by
  have hA : MeasurableSet (bndSlab (n := n) i s) := measurableSet_bndSlab i hs
  have hFi : Integrable ((bndSlab i s).indicator f) volume :=
    (integrable_indicator_iff hA).mpr hf
  have h1 : ∫ x in bndSlab i s, f x
      = ∫ t : ℝ, ∫ y : bndParam n, (bndSlab i s).indicator f (bndPoint i t y) := by
    rw [← integral_indicator hA]
    exact bnd_integral_split i hFi
  have hcongr : (fun t : ℝ => ∫ (y : bndParam n),
        (bndSlab i s).indicator f (bndPoint (n := n) i t y))
      = fun t : ℝ => s.indicator (fun t => ∫ (y : bndParam n),
        f (bndPoint (n := n) i t y)) t := by
    funext t
    by_cases ht : t ∈ s
    · have hmem : ∀ y : bndParam n, bndPoint (n := n) i t y ∈ bndSlab i s := fun y => by
        simp [bndSlab, ht]
      rw [Set.indicator_of_mem ht]
      rw [show (fun y => (bndSlab i s).indicator f (bndPoint (n := n) i t y))
          = fun y => f (bndPoint (n := n) i t y) from
        funext fun y => Set.indicator_of_mem (hmem y) f]
    · have hmem : ∀ y : bndParam n, bndPoint (n := n) i t y ∉ bndSlab (n := n) i s := fun y => by
        simp [bndSlab, ht]
      rw [Set.indicator_of_notMem ht]
      rw [show (fun y => (bndSlab i s).indicator f (bndPoint (n := n) i t y))
          = fun _ => (0 : ℝ) from
        funext fun y => Set.indicator_of_notMem (hmem y) f]
      simp
  rw [h1, ← integral_indicator hs, hcongr]

end Coarea

/-! ## Item 1 续：转置顺序的 Fubini（(y,t) 顺序，Item 2 的一元 FTC 归约需要） -/

section CoareaSwap

/-- 与 `bndSplitEquiv` 相差一个坐标顺序的可测等价：`x ↦ (其余坐标, 第 i 个坐标)`。 -/
noncomputable def bndSplitEquiv' (i : Fin (n + 1)) :
    traceRn (n + 1) ≃ᵐ bndParam n × ℝ :=
  (bndSplitEquiv i).trans MeasurableEquiv.prodComm

/-- `bndSplitEquiv'` 的显式公式。 -/
theorem bndSplitEquiv'_apply (i : Fin (n + 1)) (x : traceRn (n + 1)) :
    bndSplitEquiv' i x = (fun j => x (i.succAbove j), x i) := by
  rw [bndSplitEquiv', MeasurableEquiv.trans_apply, bndSplitEquiv_apply]
  rfl

/-- `bndSplitEquiv'` 的逆的显式公式。 -/
theorem bndSplitEquiv'_symm_apply (i : Fin (n + 1)) (y : bndParam n) (t : ℝ) :
    (bndSplitEquiv' i).symm (y, t) = bndPoint i t y := by
  have h : bndSplitEquiv' i (bndPoint (n := n) i t y) = (y, t) := by
    rw [bndSplitEquiv'_apply]
    simp
  rw [← h, MeasurableEquiv.symm_apply_apply]

/-- `bndSplitEquiv'` 也保测度。 -/
theorem bnd_measurePreserving_split' (i : Fin (n + 1)) :
    MeasurePreserving (bndSplitEquiv' i) volume (volume.prod volume) := by
  have h1 := bnd_measurePreserving_split i
  have h2 : MeasurePreserving
      (MeasurableEquiv.prodComm : ℝ × bndParam n ≃ᵐ bndParam n × ℝ)
      (volume.prod volume) (volume.prod volume) :=
    ⟨MeasurableEquiv.measurable _, Measure.prod_swap⟩
  exact h2.comp h1

/-- **Tonelli（转置顺序）**。 -/
theorem bnd_lintegral_split' (i : Fin (n + 1)) {f : traceRn (n + 1) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ y, ∫⁻ t, f (bndPoint i t y) := by
  have hsplit := MeasurePreserving.symm (bndSplitEquiv' i) (bnd_measurePreserving_split' i)
  have h1 : ∫⁻ x, f x
      = ∫⁻ a : bndParam n × ℝ, f ((bndSplitEquiv' i).symm a) ∂(volume.prod volume) :=
    (MeasurePreserving.lintegral_comp hsplit hf).symm
  rw [h1]
  have h2 : ∫⁻ a : bndParam n × ℝ, f ((bndSplitEquiv' i).symm a) ∂(volume.prod volume)
      = ∫⁻ y : bndParam n, ∫⁻ t : ℝ, f ((bndSplitEquiv' i).symm (y, t)) :=
    lintegral_prod _ (hf.comp (MeasurableEquiv.measurable _)).aemeasurable
  rw [h2]
  simp only [bndSplitEquiv'_symm_apply]

/-- **Fubini（转置顺序）**。 -/
theorem bnd_integral_split' (i : Fin (n + 1)) {f : traceRn (n + 1) → ℝ}
    (hf : Integrable f volume) :
    ∫ x, f x = ∫ y, ∫ t, f (bndPoint i t y) := by
  have hsplit := bnd_measurePreserving_split' i
  have hsymm : MeasurePreserving (bndSplitEquiv' i).symm (volume.prod volume) volume :=
    MeasurePreserving.symm (bndSplitEquiv' i) hsplit
  have h1 : ∫ x, f x
      = ∫ a : bndParam n × ℝ, f ((bndSplitEquiv' i).symm a) ∂(volume.prod volume) :=
    (MeasurePreserving.integral_comp hsymm
      (MeasurableEquiv.measurableEmbedding (bndSplitEquiv' i).symm) f).symm
  rw [h1]
  have h2 : ∫ a : bndParam n × ℝ, f ((bndSplitEquiv' i).symm a) ∂(volume.prod volume)
      = ∫ y : bndParam n, ∫ t : ℝ, f ((bndSplitEquiv' i).symm (y, t)) :=
    integral_prod _ (hsymm.integrable_comp_of_integrable hf)
  rw [h2]
  simp only [bndSplitEquiv'_symm_apply]

/-- **Bochner 余面积公式（柱集，转置顺序）**：
`∫_{xᵢ ∈ s} f = ∫_{y} ∫_{t ∈ s} f(bndPoint i t y)`。 -/
theorem bnd_integral_slab' (i : Fin (n + 1)) {s : Set ℝ} (hs : MeasurableSet s)
    {f : traceRn (n + 1) → ℝ} (hf : IntegrableOn f (bndSlab i s) volume) :
    ∫ x in bndSlab i s, f x = ∫ y, ∫ t in s, f (bndPoint i t y) := by
  classical
  have hA : MeasurableSet (bndSlab (n := n) i s) := measurableSet_bndSlab i hs
  have hFi : Integrable ((bndSlab i s).indicator f) volume :=
    (integrable_indicator_iff hA).mpr hf
  have h1 : ∫ x in bndSlab i s, f x
      = ∫ y : bndParam n, ∫ t : ℝ, (bndSlab i s).indicator f (bndPoint i t y) := by
    rw [← integral_indicator hA]
    exact bnd_integral_split' i hFi
  have hcongr : (fun y : bndParam n => ∫ (t : ℝ),
        (bndSlab i s).indicator f (bndPoint (n := n) i t y))
      = fun y : bndParam n => ∫ (t : ℝ) in s, f (bndPoint (n := n) i t y) := by
    funext y
    have hpt : (fun t : ℝ => (bndSlab i s).indicator f (bndPoint (n := n) i t y))
        = s.indicator (fun t => f (bndPoint (n := n) i t y)) := by
      funext t
      rw [Set.indicator_apply, Set.indicator_apply]
      by_cases ht : t ∈ s
      · have hmem : bndPoint (n := n) i t y ∈ bndSlab i s := by
          rw [bndSlab, Set.mem_ofPred_eq, bndPoint_apply_same]
          exact ht
        simp only [Set.indicator_apply, hmem, ht, reduceIte]
      · have hmem : bndPoint (n := n) i t y ∉ bndSlab i s := by
          rw [bndSlab, Set.mem_ofPred_eq, bndPoint_apply_same]
          exact ht
        simp only [Set.indicator_apply, hmem, ht, reduceIte]
    rw [hpt, integral_indicator hs]
  rw [h1, hcongr]

/-- **Tonelli（`(y,t)` 转置次序）的平板版本**：
`∫_{xᵢ ∈ s} g = ∫_y ∫_{t ∈ s} g(bndPoint i t y)`（`∫⁻` 版本）。
与 `bnd_lintegral_slab` 的区别只是积分次序，后者在 `bnd_trace_inequality` 的
一维迹估计（先固定 `y` 再对 `t` 积分）中更方便。 -/
theorem bnd_lintegral_slab' (i : Fin (n + 1)) {s : Set ℝ} (hs : MeasurableSet s)
    {g : traceRn (n + 1) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in bndSlab i s, g x = ∫⁻ y, ∫⁻ t in s, g (bndPoint i t y) := by
  classical
  have hA : MeasurableSet (bndSlab (n := n) i s) := measurableSet_bndSlab i hs
  have h1 : ∫⁻ x in bndSlab i s, g x
      = ∫⁻ y : bndParam n, ∫⁻ t : ℝ, (bndSlab i s).indicator g (bndPoint i t y) := by
    rw [← lintegral_indicator hA]
    exact bnd_lintegral_split' i (hg.indicator hA)
  have hcongr : (fun y : bndParam n => ∫⁻ t : ℝ,
        (bndSlab i s).indicator g (bndPoint (n := n) i t y))
      = fun y : bndParam n => ∫⁻ t in s, g (bndPoint (n := n) i t y) := by
    funext y
    have hpt : (fun t : ℝ => (bndSlab i s).indicator g (bndPoint (n := n) i t y))
        = s.indicator (fun t => g (bndPoint (n := n) i t y)) := by
      funext t
      rw [Set.indicator_apply, Set.indicator_apply]
      by_cases ht : t ∈ s
      · have hmem : bndPoint (n := n) i t y ∈ bndSlab i s := by
          rw [bndSlab, Set.mem_ofPred_eq, bndPoint_apply_same]
          exact ht
        simp only [hmem, ht, reduceIte]
      · have hmem : bndPoint (n := n) i t y ∉ bndSlab i s := by
          rw [bndSlab, Set.mem_ofPred_eq, bndPoint_apply_same]
          exact ht
        simp only [hmem, ht, reduceIte]
    rw [hpt, lintegral_indicator hs]
  rw [h1, hcongr]

end CoareaSwap

/-! ## Item 2：半空间散度定理（主定理） -/

section Divergence

variable (i : Fin (n + 1))

/-- 沿 `eᵢ` 方向的直线 `t ↦ bndPoint i t y` 连续。 -/
theorem continuous_line (y : bndParam n) :
    Continuous fun t : ℝ => bndPoint (n := n) i t y := by
  have h : (fun t : ℝ => bndPoint (n := n) i t y)
      = fun t => bndPoint i 0 y + t • bndAxisDir i := by
    funext t
    rw [bndPoint_eq_add i 0 t y, sub_zero]
  rw [h]
  fun_prop

/-- 直线的 C¹ 性（`u` 为 C¹）。 -/
theorem contDiff_line {u : traceRn (n + 1) → ℝ} (hu : ContDiff ℝ 1 u) (y : bndParam n) :
    ContDiff ℝ 1 fun t => u (bndPoint (n := n) i t y) := by
  have h : (fun t : ℝ => bndPoint (n := n) i t y)
      = fun t => bndPoint i 0 y + t • bndAxisDir i := by
    funext t
    rw [bndPoint_eq_add i 0 t y, sub_zero]
  exact hu.comp (by rw [h]; fun_prop)

/-- 直线的紧支撑性（`u` 紧支撑）。 -/
theorem hasCompactSupport_line {u : traceRn (n + 1) → ℝ} (hc : HasCompactSupport u)
    (y : bndParam n) :
    HasCompactSupport fun t => u (bndPoint (n := n) i t y) := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : traceRn (n + 1))
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℝ) R)
    (isClosed_tsupport fun t => u (bndPoint (n := n) i t y)) ?_
  intro t ht
  have ht' : bndPoint (n := n) i t y ∈ tsupport u :=
    tsupport_comp_subset_preimage u (continuous_line i y) ht
  have h1 : |t| ≤ ‖bndPoint (n := n) i t y‖ := by
    have h2 : |t| = ‖(bndPoint (n := n) i t y).ofLp i‖ := by
      rw [bndPoint, PiLp.toLp_apply, Fin.insertNth_apply_same, Real.norm_eq_abs]
    rw [h2]
    exact PiLp.norm_apply_le (bndPoint (n := n) i t y) i
  have h3 : ‖bndPoint (n := n) i t y‖ ≤ R := by
    have := hR ht'
    simpa [Metric.mem_closedBall, dist_eq_norm] using this
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact le_trans h1 h3

/-- **直线上的导数 = 沿 `eᵢ` 的方向导数**（Item 2 的链式法则）。 -/
theorem deriv_line {u : traceRn (n + 1) → ℝ} (hu : ContDiff ℝ 1 u) (y : bndParam n) (t : ℝ) :
    deriv (fun s => u (bndPoint (n := n) i s y)) t
      = (fderiv ℝ u (bndPoint i t y)) (bndAxisDir i) := by
  have hline : HasDerivAt (fun s : ℝ => bndPoint (n := n) i s y) (bndAxisDir i) t := by
    have h : (fun s : ℝ => bndPoint (n := n) i s y)
        = fun s => bndPoint i 0 y + s • bndAxisDir i := by
      funext s
      rw [bndPoint_eq_add i 0 s y, sub_zero]
    rw [h]
    simpa using ((hasDerivAt_id t).smul_const (bndAxisDir i)).const_add (bndPoint i 0 y)
  have hf : HasFDerivAt u (fderiv ℝ u (bndPoint i t y)) (bndPoint (n := n) i t y) :=
    (hu.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact (hf.comp_hasDerivAt t hline).deriv

/-- **半空间散度定理**（`theorem:ch05-零迹函数` 证明的 Step 4–5 所需的 Gauss–Green 公式，
平直边界情形）：

设 `u : ℝⁿ⁺¹ → ℝ` 是 `C¹` 函数且具紧支撑，`i` 是坐标方向，则

`∫_{xᵢ>0} Dᵢu = -∫_{xᵢ=0} u dσ`，其中 `σ = bndSurfMeasure i 0 = ℒⁿ ↾ {xᵢ=0}`。

证明：用余面积公式把左端化为 `∫_y ∫_{t>0} Dᵢu(y,t) dt dy`，
再用一元微积分基本定理（`HasCompactSupport.integral_Ioi_deriv_eq`）
把内层积分算成 `-u(y,0)`，最后用曲面测度的变量替换公式。

下游：这是 `traceOperatorData_nonempty` 中 Gauss–Green 公式的平直模型；
把 `bndSurfMeasure` 换成 `ℋⁿ↾{xᵢ=0}` 只需常数因子（见 Item 4）。 -/
theorem bnd_halfspace_divergence {u : traceRn (n + 1) → ℝ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) :
    ∫ x in bndHalfSpace i, (fderiv ℝ u x) (bndAxisDir i)
      = - ∫ x in bndHyperplane i 0, u x ∂(bndSurfMeasure i 0) := by
  have hcont : Continuous fun x : traceRn (n + 1) => (fderiv ℝ u x) (bndAxisDir i) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsupp : HasCompactSupport fun x : traceRn (n + 1) => (fderiv ℝ u x) (bndAxisDir i) :=
    (hc.fderiv ℝ).comp_left
      (g := fun L : traceRn (n + 1) →L[ℝ] ℝ => L (bndAxisDir i)) (by simp)
  have hint : IntegrableOn (fun x : traceRn (n + 1) => (fderiv ℝ u x) (bndAxisDir i))
      (bndHalfSpace i) volume :=
    (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
  have hhalf : bndHalfSpace (n := n) i = bndSlab i (Set.Ioi 0) := rfl
  have hint' : IntegrableOn (fun x : traceRn (n + 1) => (fderiv ℝ u x) (bndAxisDir i))
      (bndSlab i (Set.Ioi 0)) volume := hint
  rw [hhalf]
  rw [bnd_integral_slab' i measurableSet_Ioi
    (f := fun x : traceRn (n + 1) => (fderiv ℝ u x) (bndAxisDir i)) hint']
  have hpt : ∀ y : bndParam n,
      ∫ t in Set.Ioi 0, (fderiv ℝ u (bndPoint (n := n) i t y)) (bndAxisDir i)
        = - u (bndPoint (n := n) i 0 y) := by
    intro y
    have hderiv : ∀ t : ℝ, (fderiv ℝ u (bndPoint (n := n) i t y)) (bndAxisDir i)
        = deriv (fun s => u (bndPoint (n := n) i s y)) t :=
      fun t => (deriv_line i hu y t).symm
    simp only [hderiv]
    exact HasCompactSupport.integral_Ioi_deriv_eq (contDiff_line i hu y)
      (hasCompactSupport_line i hc y) 0
  rw [show (∫ y : bndParam n,
      ∫ t in Set.Ioi 0, (fderiv ℝ u (bndPoint (n := n) i t y)) (bndAxisDir i))
      = ∫ y : bndParam n, (- u (bndPoint (n := n) i 0 y)) from
    integral_congr_ae (ae_of_all _ hpt)]
  rw [integral_neg]
  rw [← bnd_integral_surfMeasure i 0 hu.continuous.aestronglyMeasurable]
  rw [bndSurfMeasure_restrict_hyperplane i 0]


end Divergence

/-! ## Item 1 续：曲面测度与 Hausdorff 测度的一致性

`bndSurfMeasure i c` 定义为「`n` 维 Lebesgue 测度沿坐标卡拉回」。本节证明它与
`ℋⁿ`（`Measure.euclideanHausdorffMeasure n`，即与 Lebesgue 测度规范化一致的
Euclidean Hausdorff 测度）在坐标超平面上的限制**完全相等**。
证明用「余维 1 的坐标平移嵌入 `EuclideanSpace ℝ (Fin n) ↪ ℝⁿ⁺¹` 是等距嵌入」
加上 `Isometry.map_euclideanHausdorffMeasure`。

注：`Measure.hausdorffMeasure n`（项目 `Trace.lean` 使用的 `ℋⁿ`）与本文件的
`Measure.euclideanHausdorffMeasure n` 相差一个非零常数
（`Measure.euclideanHausdorffMeasure_def`），故所有不变性/σ-有限性/支撑性质对两者同时成立；
散度定理中的**常数**则依赖规范化约定，见 `bnd_halfspace_divergence_hausdorff`。 -/

section Hausdorff

variable (i : Fin (n + 1))

/-- 坐标平移嵌入 `y ↦ bndPoint i c y` 是等距嵌入（`L²` 意义下）。 -/
theorem isometry_bndPoint (c : ℝ) :
    Isometry fun y : EuclideanSpace ℝ (Fin n) => bndPoint (n := n) i c y.ofLp := by
  refine Isometry.of_dist_eq fun y₁ y₂ => ?_
  rw [PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2]
  congr 1
  rw [Fin.sum_univ_succAbove (fun j : Fin (n + 1) =>
    dist (bndPoint (n := n) i c y₁.ofLp j) (bndPoint (n := n) i c y₂.ofLp j) ^ 2) i]
  simp only [bndPoint, PiLp.toLp_apply, Fin.insertNth_apply_same, dist_self,
    Fin.insertNth_apply_succAbove, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]

/-- 上述等距嵌入的像恰是坐标超平面。 -/
theorem range_bndPoint_euclid (c : ℝ) :
    Set.range (fun y : EuclideanSpace ℝ (Fin n) => bndPoint (n := n) i c y.ofLp)
      = bndHyperplane i c := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact bndPoint_apply_same i c y.ofLp
  · intro hx
    have hx' : x.ofLp i = c := hx
    refine ⟨WithLp.toLp 2 (i.removeNth x.ofLp), ?_⟩
    show bndPoint (n := n) i c (i.removeNth x.ofLp) = x
    rw [bndPoint, ← hx', Fin.insertNth_self_removeNth]

/-- **曲面测度 = Hausdorff 测度在超平面上的限制**：
`bndSurfMeasure i c = ℋⁿ ↾ {xᵢ = c}`（`ℋⁿ = Measure.euclideanHausdorffMeasure n`）。 -/
theorem bndSurfMeasure_eq_euclideanHausdorffMeasure (c : ℝ) :
    bndSurfMeasure (n := n) i c
      = (Measure.euclideanHausdorffMeasure n).restrict (bndHyperplane i c) := by
  have h2 : bndSurfMeasure (n := n) i c
      = Measure.map (fun y : EuclideanSpace ℝ (Fin n) => bndPoint (n := n) i c y.ofLp)
          volume := by
    rw [bndSurfMeasure, ← (PiLp.volume_preserving_ofLp (Fin n)).map_eq, Measure.map_map]
    · rfl
    · exact measurable_bndPoint i c
    · exact (PiLp.volume_preserving_ofLp (Fin n)).measurable
  rw [h2, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n,
    Isometry.map_euclideanHausdorffMeasure (isometry_bndPoint i c), range_bndPoint_euclid]

/-- **Hausdorff 归一化常数的关系**：项目 `Trace.lean` 使用的 `ℋⁿ = Measure.hausdorffMeasure n`
与 `bndSurfMeasure` 只差一个非零常数 `a = addHaarScalarFactor volume μH[n]`：

`bndSurfMeasure i c = a • (ℋⁿ ↾ Hp i c)`。

（`a` 就是「`ℋⁿ` 与 Lebesgue 测度的比值」，Mathlib 以
`Measure.euclideanHausdorffMeasure_def` 非构造性地定义它；要把它算成
`2ⁿ/ωₙ` 需要另行形式化，本文件不需要。） -/
theorem bndSurfMeasure_eq_smul_hausdorffMeasure (c : ℝ) :
    bndSurfMeasure (n := n) i c
      = Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n)))
          (Measure.hausdorffMeasure (n : ℝ)) •
        ((Measure.hausdorffMeasure (n : ℝ)).restrict (bndHyperplane i c)) := by
  rw [bndSurfMeasure_eq_euclideanHausdorffMeasure, Measure.euclideanHausdorffMeasure_def,
    Measure.restrict_smul]

/-- 曲面测度 = `ℋⁿ` 在超平面上的限制（`σ`-有限性的另一种表述）。 -/
theorem bnd_sigmaFinite_euclideanHausdorffMeasure_restrict (c : ℝ) :
    SigmaFinite
      ((Measure.euclideanHausdorffMeasure n : Measure (traceRn (n + 1))).restrict
        (bndHyperplane i c)) := by
  rw [← bndSurfMeasure_eq_euclideanHausdorffMeasure i c]
  exact bnd_sigmaFinite_surfMeasure i c

/-! ### Item 1 的平移/伸缩不变性 -/

/-- 参数空间上「以原点为中心、比例 `r` 的伸缩」把 Lebesgue 测度按 `|r|ⁿ` 缩放
（逆映射形式）。 -/
theorem bnd_map_smul_volume (r : ℝ) (hr : r ≠ 0) :
    Measure.map (fun y : bndParam n => r • y) (volume : Measure (bndParam n))
      = ENNReal.ofReal |r⁻¹| ^ n • volume := by
  ext t ht
  rw [Measure.map_apply (measurable_const_smul r) ht, Measure.smul_apply, smul_eq_mul,
    show (fun y : bndParam n => r • y) ⁻¹' t = r⁻¹ • t from by
      ext y
      rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr), inv_inv],
    MeasureTheory.Measure.addHaar_smul (volume : Measure (bndParam n)) r⁻¹ t,
    show Module.finrank ℝ (bndParam n) = n from by simp,
    abs_pow, ENNReal.ofReal_pow (abs_nonneg r⁻¹)]

/-- **平移不变性**（积分形式）：沿平行于超平面的方向 `w`（`wᵢ = 0`）平移，
曲面测度上的积分不变。 -/
theorem bnd_lintegral_translate (c : ℝ) (w : traceRn (n + 1)) (hw : w i = 0)
    {f : traceRn (n + 1) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (w + x) ∂(bndSurfMeasure (n := n) i c)
      = ∫⁻ x, f x ∂(bndSurfMeasure i c) := by
  rw [bnd_lintegral_surfMeasure i c (f := fun x => f (w + x))
      (hf.comp (measurable_const_add w)),
    bnd_lintegral_surfMeasure i c (f := f) hf]
  have hshift : ∀ y : bndParam n,
      w + bndPoint (n := n) i c y = bndPoint i c (y + i.removeNth w.ofLp) := by
    intro y
    simpa only [add_comm] using bndPoint_add_parallel i c y w hw
  simp only [hshift]
  rw [← lintegral_map (f := fun z : bndParam n => f (bndPoint (n := n) i c z))
      (g := fun y : bndParam n => y + i.removeNth w.ofLp)
      (hf.comp (measurable_bndPoint i c)) (measurable_id.add_const _),
    map_add_right_eq_self]

/-- **伸缩不变性**（积分形式）：以原点为中心的伸缩把 `Hp i c` 送到 `Hp i (r*c)`，
曲面测度按 `|r|ⁿ` 缩放。 -/
theorem bnd_lintegral_dilate (c : ℝ) {r : ℝ} (hr : r ≠ 0)
    {f : traceRn (n + 1) → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal |r ^ n| * ∫⁻ x, f (r • x) ∂(bndSurfMeasure (n := n) i c)
      = ∫⁻ x, f x ∂(bndSurfMeasure i (r * c)) := by
  rw [bnd_lintegral_surfMeasure i (r * c) (f := f) hf,
    bnd_lintegral_surfMeasure i c (f := fun x => f (r • x))
      (hf.comp (measurable_const_smul r))]
  have hsm : ∀ y : bndParam n,
      bndPoint (n := n) i (r * c) y = r • bndPoint i c (r⁻¹ • y) := by
    intro y
    conv_lhs =>
      rw [show y = r • (r⁻¹ • y) from by rw [smul_smul, mul_inv_cancel₀ hr, one_smul]]
    rw [bndPoint_smul]
  simp only [hsm]
  rw [← lintegral_map (f := fun z : bndParam n => f (r • bndPoint (n := n) i c z))
      (g := fun y : bndParam n => r⁻¹ • y)
      (hf.comp ((measurable_const_smul r).comp (measurable_bndPoint i c)))
      (measurable_const_smul r⁻¹),
    bnd_map_smul_volume (n := n) r⁻¹ (inv_ne_zero hr),
    lintegral_smul_measure, smul_eq_mul, inv_inv]
  congr 1
  rw [abs_pow, ← ENNReal.ofReal_pow (abs_nonneg r)]

end Hausdorff

/-! ### 备注：`ℋⁿ` 归一化常数

`bnd_halfspace_divergence` 的左端与 `bndSurfMeasure i 0 = ℋⁿ ↾ {xᵢ=0}` 配对时**常数恰为 1**；
若改用项目 `Trace.lean` 的 `Measure.hausdorffMeasure n`（即 `ℋⁿ` 的非 Euclidean 规范化），
则由 `bndSurfMeasure_eq_smul_hausdorffMeasure`，两者相差常数
`a = addHaarScalarFactor volume μH[n]`（非零，`addHaarScalarFactor_volume_hausdorffMeasure_ne_zero`）：

`∫_{xᵢ>0} Dᵢu = -a.toReal · ∫_{xᵢ=0} u d(μH[n] ↾ {xᵢ=0})`。

即：`bndSurfMeasure` 是「与 Lebesgue 测度规范化一致的」`n` 维曲面测度，
这正是散度定理中边界项系数为 `-1` 的原因。 -/

section TraceInequality

variable (i : Fin (n + 1))

/-- **迹的 `L^p` 半范数在坐标卡下不变**：超平面上的 `eLpNorm` 等于参数空间上的 `eLpNorm`。 -/
theorem bnd_eLpNorm_surfMeasure (c : ℝ) (p : ℝ≥0∞) {u : traceRn (n + 1) → ℝ}
    (hu : AEStronglyMeasurable u (bndSurfMeasure (n := n) i c)) :
    eLpNorm u p (bndSurfMeasure (n := n) i c)
      = eLpNorm (fun y => u (bndPoint i c y)) p volume := by
  rw [bndSurfMeasure]
  exact eLpNorm_map_measure hu (measurable_bndPoint i c).aemeasurable

/-- **一元微积分基本定理给出的逐点界**（`bnd_one_dim_trace` 的分析核心）。

对 `C¹` 函数 `g`、任意 `c` 与 `t ∈ (c-1, c+1)`，
`|g c| ≤ |g t| + ∫_{c-1}^{c+1} |g'|`。

证明：`g c = g t + ∫_t^c g'`（`intervalIntegral.integral_eq_sub_of_hasDerivAt`），
三角不等式，再用 `intervalIntegral.integral_mono_interval` 把子区间 `[t,c]` 上的
积分放大到整个区间 `[c-1, c+1]` 上。 -/
theorem bnd_ftc_bound {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (c : ℝ) :
    ∀ t ∈ Set.Ioo (c - 1) (c + 1),
      |g c| ≤ |g t| + ∫ s in (c - 1)..(c + 1), |deriv g s| := by
  intro t ht
  have hdiff : ∀ x : ℝ, HasDerivAt g (deriv g x) x := fun x =>
    ((hg.differentiable (by simp)).differentiableAt).hasDerivAt
  have hcont : Continuous (deriv g) := hg.continuous_deriv_one
  have hcont' : Continuous fun x => |deriv g x| := continuous_abs.comp hcont
  have hfi : IntervalIntegrable (fun x => |deriv g x|) volume (c - 1) (c + 1) :=
    hcont'.intervalIntegrable (c - 1) (c + 1)
  have hFTC : ∫ s in t..c, deriv g s = g c - g t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdiff x)
      (hcont.intervalIntegrable t c)
  have hgc : g c = g t + ∫ s in t..c, deriv g s := by rw [hFTC]; ring
  rw [hgc]
  have htri : |g t + ∫ s in t..c, deriv g s| ≤ |g t| + |∫ s in t..c, deriv g s| := by
    have h1 := neg_abs_le (g t)
    have h2 := neg_abs_le (∫ s in t..c, deriv g s)
    have h3 := le_abs_self (g t)
    have h4 := le_abs_self (∫ s in t..c, deriv g s)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine htri.trans (add_le_add le_rfl ?_)
  rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc]
  refine abs_integral_le_integral_abs.trans ?_
  rw [show Set.uIoc t c = Set.Ioc (min t c) (max t c) from rfl,
    ← intervalIntegral.integral_of_le (min_le_max)]
  exact intervalIntegral.integral_mono_interval
    (le_min (le_of_lt ht.1) (by linarith)) min_le_max
    (max_le (le_of_lt ht.2) (by linarith)) (ae_of_all _ fun x => abs_nonneg _) hfi

/-- **区间上的幂平均不等式**（有限长度区间上的 Jensen）：对连续非负 `h` 与 `p ≥ 1`，
`(∫_{c-1}^{c+1} h)^p ≤ 2^p ∫_{c-1}^{c+1} h^p`（区间长度为 `2`）。

证明：以概率测度 `ν = ½·ℒ¹↾(c-1,c+1)` 对凸函数 `x ↦ x^p` 用 Jensen 不等式
（`convexOn_rpow` + `ConvexOn.map_integral_le`），再整理常数。 -/
theorem bnd_rpow_integral_le_two {p : ℝ} (hp : 1 ≤ p) (c : ℝ) {h : ℝ → ℝ}
    (hh : ∀ x, 0 ≤ h x) (hc : Continuous h) :
    (∫ x in (c - 1)..(c + 1), h x) ^ p ≤ (2:ℝ) ^ p * ∫ x in (c - 1)..(c + 1), (h x) ^ p := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hle : c - 1 ≤ c + 1 := by linarith
  have hcp : Continuous fun x => (h x) ^ p :=
    (Real.continuous_rpow_const (q := p)).comp hc
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  set ν : Measure ℝ := (ENNReal.ofReal 2)⁻¹ • volume.restrict (Set.Ioc (c - 1) (c + 1)) with hν
  have hvol : volume (Set.Ioc (c - 1) (c + 1)) = ENNReal.ofReal 2 := by
    rw [Real.volume_Ioc]; norm_num
  have hν1 : ν Set.univ = 1 := by
    rw [hν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hvol,
      ENNReal.inv_mul_cancel (by simp) (by simp)]
  haveI : IsProbabilityMeasure ν := ⟨hν1⟩
  have hIcc1 : IntegrableOn h (Set.Icc (c - 1) (c + 1)) volume :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  have hIcc2 : IntegrableOn (fun x => (h x) ^ p) (Set.Icc (c - 1) (c + 1)) volume :=
    hcp.continuousOn.integrableOn_compact isCompact_Icc
  have hI1 : Integrable h ν := by
    rw [hν, integrable_smul_measure (by simp) (by simp)]
    exact hIcc1.mono_set Set.Ioc_subset_Icc_self
  have hI2 : Integrable (fun x => (h x) ^ p) ν := by
    rw [hν, integrable_smul_measure (by simp) (by simp)]
    exact hIcc2.mono_set Set.Ioc_subset_Icc_self
  have hJ : (∫ x, h x ∂ν) ^ p ≤ ∫ x, (h x) ^ p ∂ν :=
    (convexOn_rpow hp).map_integral_le (Real.continuous_rpow_const (q := p)).continuousOn
      isClosed_Ici (ae_of_all _ fun x => hh x) hI1 hI2
  have hS : ∫ x, h x ∂ν = (1/2 : ℝ) * ∫ x in Set.Ioc (c - 1) (c + 1), h x := by
    rw [hν, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hT : ∫ x, (h x) ^ p ∂ν = (1/2 : ℝ) * ∫ x in Set.Ioc (c - 1) (c + 1), (h x) ^ p := by
    rw [hν, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [hS, hT] at hJ
  have hT0 : 0 ≤ ∫ x in Set.Ioc (c - 1) (c + 1), (h x) ^ p :=
    integral_nonneg fun x => Real.rpow_nonneg (hh x) p
  have hS0 : 0 ≤ ∫ x in Set.Ioc (c - 1) (c + 1), h x := integral_nonneg fun x => hh x
  have hstep : (∫ x in Set.Ioc (c - 1) (c + 1), h x) ^ p
      = (2:ℝ) ^ p * ((1/2 : ℝ) * ∫ x in Set.Ioc (c - 1) (c + 1), h x) ^ p := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2)
      (by linarith : (0:ℝ) ≤ (1/2 : ℝ) * ∫ x in Set.Ioc (c - 1) (c + 1), h x)]
    congr 1
    ring
  have hmain : (∫ x in Set.Ioc (c - 1) (c + 1), h x) ^ p
      ≤ (2:ℝ) ^ p * ((1/2 : ℝ) * ∫ x in Set.Ioc (c - 1) (c + 1), (h x) ^ p) := by
    rw [hstep]
    exact mul_le_mul_of_nonneg_left hJ (le_of_lt (Real.rpow_pos_of_pos (by norm_num) p))
  refine hmain.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.rpow_pos_of_pos (by norm_num) p))
  linarith

/-- `Ioo` 与 `Ioc` 上的 `lintegral` 相同（两个集合只差一个零测点 `{b}`）。 -/
theorem bnd_lintegral_Ioo_eq_Ioc {a b : ℝ} (hab : a < b) (F : ℝ → ℝ≥0∞) :
    ∫⁻ t in Set.Ioo a b, F t = ∫⁻ t in Set.Ioc a b, F t := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr_ae ?_
  have h : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ b := by
    rw [MeasureTheory.ae_iff]
    simpa using MeasureTheory.measure_singleton b
  filter_upwards [h] with x hx
  by_cases h1 : x ∈ Set.Ioo a b
  · have h2 : x ∈ Set.Ioc a b := ⟨h1.1, le_of_lt h1.2⟩
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  · have h2 : x ∉ Set.Ioc a b := by
      rintro ⟨h2a, h2b⟩
      rcases eq_or_lt_of_le h2b with h3 | h3
      · exact hx h3
      · exact h1 ⟨h2a, h3⟩
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

/-- **一元 Sobolev 迹估计**（Evans §5.5 引理的一维原型）：

设 `g : ℝ → ℝ` 是 `C¹` 函数、`1 ≤ p < ∞`，则存在常数 `C`（只依赖 `p`），使
`|g(c)|^p ≤ C ∫_{c-1}^{c+1} (|g(t)|^p + |g'(t)|^p) dt`。

证明走"一元微积分基本定理 + 幂平均"两步，两块分析核心**已在本文件中证明**：
* `bnd_ftc_bound`：`|g c| ≤ |g t| + ∫_{c-1}^{c+1} |g'|`（对每个 `t ∈ (c-1,c+1)`）；
* `bnd_rpow_integral_le_two`：`(∫_{c-1}^{c+1} h)^p ≤ 2^p ∫_{c-1}^{c+1} h^p`（`h ≥ 0` 连续）。

证明：`bnd_ftc_bound` 给出逐点 `|g c| ≤ |g t| + B`（`B = ∫_{c-1}^{c+1}|g'|`），
升到 `p` 次幂（`ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow`：
`(a+b)^r ≤ 2^r(a^r+b^r)`）后对 `t ∈ Set.Ioo (c-1) (c+1)` 积分
（`lintegral_mono_ae` + `lintegral_const`，`Real.volume_Ioo` 给出区间长度 `2`）；
`B^r` 用 `bnd_rpow_integral_le_two` 控制（`ofReal_integral_eq_lintegral_ofReal` +
`bnd_lintegral_Ioo_eq_Ioc` 把实积分换成 `∫⁻`），最后用
`ENNReal.mul_le_mul_iff_right` 消去因子 `2`、用 `K ≤ K + K²` 放大常数，
取 `C = 2^r + (2^r)²`（`r = p.toReal`）。

注：`HasCompactSupport` 假设在证明中**未被使用**（一维 FTC 只需要 `C¹`），
为保持与 `bnd_trace_inequality` 的接口一致而保留。
TODO(statement fixed) -/
theorem bnd_one_dim_trace {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (g : ℝ → ℝ) (c : ℝ), ContDiff ℝ 1 g → HasCompactSupport g →
      ENNReal.ofReal |g c| ^ p.toReal
        ≤ C * ∫⁻ t in Set.Ioo (c - 1) (c + 1),
            (ENNReal.ofReal |g t| ^ p.toReal
              + ENNReal.ofReal |deriv g t| ^ p.toReal) := by
  have hp1 : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp
    simpa using h1
  have hr0 : 0 ≤ p.toReal := le_trans zero_le_one hp1
  set K : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p.toReal with hKdef
  have hKtop : K < ⊤ := by
    rw [hKdef]
    exact ENNReal.rpow_lt_top_of_nonneg hr0 (by norm_num)
  refine ⟨K + K * K, ?_, ?_⟩
  · exact ENNReal.add_lt_top.mpr ⟨hKtop, ENNReal.mul_lt_top hKtop hKtop⟩
  · intro g c hg hc
    have hg_cont : Continuous g := hg.continuous
    have hderiv_cont : Continuous (deriv g) := hg.continuous_deriv_one
    have habs_deriv_cont : Continuous fun t : ℝ => |deriv g t| := hderiv_cont.abs
    have hm1 : Measurable fun t : ℝ => ENNReal.ofReal |g t| ^ p.toReal := by
      have h0 : Measurable fun t : ℝ => ENNReal.ofReal |g t| :=
        Measurable.ennreal_ofReal hg_cont.abs.measurable
      exact ENNReal.continuous_rpow_const.measurable.comp h0
    set B : ℝ := ∫ s in (c - 1)..(c + 1), |deriv g s| with hB
    have hB0 : 0 ≤ B := by
      rw [hB]
      exact intervalIntegral.integral_nonneg (by linarith) (fun s _ => abs_nonneg _)
    -- pointwise `p`-th power bound
    have hpt : ∀ t ∈ Set.Ioo (c - 1) (c + 1),
        ENNReal.ofReal |g c| ^ p.toReal
          ≤ K * (ENNReal.ofReal |g t| ^ p.toReal + (ENNReal.ofReal B) ^ p.toReal) := by
      intro t ht
      have h1 : |g c| ≤ |g t| + B := by
        have h := bnd_ftc_bound hg c t ht
        rwa [hB]
      have h2 : ENNReal.ofReal |g c| ≤ ENNReal.ofReal |g t| + ENNReal.ofReal B := by
        calc ENNReal.ofReal |g c| ≤ ENNReal.ofReal (|g t| + B) := ENNReal.ofReal_le_ofReal h1
          _ = ENNReal.ofReal |g t| + ENNReal.ofReal B := ENNReal.ofReal_add (abs_nonneg _) hB0
      calc ENNReal.ofReal |g c| ^ p.toReal
          ≤ (ENNReal.ofReal |g t| + ENNReal.ofReal B) ^ p.toReal := ENNReal.rpow_le_rpow h2 hr0
        _ ≤ K * (ENNReal.ofReal |g t| ^ p.toReal + (ENNReal.ofReal B) ^ p.toReal) := by
            rw [hKdef]
            exact ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hr0
    -- the `B^p` term is controlled by the `L^p` norm of `g'`
    have hBbound : (ENNReal.ofReal B) ^ p.toReal
        ≤ K * ∫⁻ s in Set.Ioo (c - 1) (c + 1), ENNReal.ofReal |deriv g s| ^ p.toReal := by
      have hreal : B ^ p.toReal
          ≤ (2 : ℝ) ^ p.toReal * ∫ s in (c - 1)..(c + 1), (|deriv g s|) ^ p.toReal := by
        rw [hB]
        exact bnd_rpow_integral_le_two hp1 c (fun x => abs_nonneg (deriv g x)) habs_deriv_cont
      have hInt : IntegrableOn (fun s : ℝ => |deriv g s| ^ p.toReal)
          (Set.Ioc (c - 1) (c + 1)) volume := by
        have hcont : Continuous fun s : ℝ => |deriv g s| ^ p.toReal :=
          (Real.continuous_rpow_const (q := p.toReal) hr0).comp habs_deriv_cont
        exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self
      calc ENNReal.ofReal B ^ p.toReal
          = ENNReal.ofReal (B ^ p.toReal) := ENNReal.ofReal_rpow_of_nonneg hB0 hr0
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p.toReal
              * ∫ s in (c - 1)..(c + 1), (|deriv g s|) ^ p.toReal) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal ((2 : ℝ) ^ p.toReal)
              * ENNReal.ofReal (∫ s in (c - 1)..(c + 1), (|deriv g s|) ^ p.toReal) :=
            ENNReal.ofReal_mul (by positivity)
        _ = K * ENNReal.ofReal (∫ s in (c - 1)..(c + 1), (|deriv g s|) ^ p.toReal) := by
            rw [hKdef, ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr0]
            rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
        _ = K * ∫⁻ s in Set.Ioo (c - 1) (c + 1), ENNReal.ofReal |deriv g s| ^ p.toReal := by
            congr 1
            rw [intervalIntegral.integral_of_le (by linarith)]
            rw [ofReal_integral_eq_lintegral_ofReal hInt
              (ae_of_all _ fun s => Real.rpow_nonneg (abs_nonneg (deriv g s)) p.toReal)]
            rw [(bnd_lintegral_Ioo_eq_Ioc (a := c - 1) (b := c + 1) (by linarith)
              (fun s => ENNReal.ofReal ((|deriv g s|) ^ p.toReal))).symm]
            refine lintegral_congr fun s => ?_
            rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0]
    set A : ℝ≥0∞ := ∫⁻ t in Set.Ioo (c - 1) (c + 1), ENNReal.ofReal |g t| ^ p.toReal with hA
    set CB : ℝ≥0∞ := ∫⁻ s in Set.Ioo (c - 1) (c + 1), ENNReal.ofReal |deriv g s| ^ p.toReal
      with hCB
    -- integrate the pointwise bound over `t`
    have hstep : ∫⁻ t in Set.Ioo (c - 1) (c + 1), ENNReal.ofReal |g c| ^ p.toReal
        ≤ K * (A + 2 * (K * CB)) := by
      calc ∫⁻ t in Set.Ioo (c - 1) (c + 1), ENNReal.ofReal |g c| ^ p.toReal
          ≤ ∫⁻ t in Set.Ioo (c - 1) (c + 1),
              K * (ENNReal.ofReal |g t| ^ p.toReal + (ENNReal.ofReal B) ^ p.toReal) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            exact hpt t ht
        _ ≤ ∫⁻ t in Set.Ioo (c - 1) (c + 1),
              K * (ENNReal.ofReal |g t| ^ p.toReal + K * CB) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            refine mul_le_mul_right ?_ K
            exact add_le_add_right hBbound _
        _ = K * ∫⁻ t in Set.Ioo (c - 1) (c + 1),
              (ENNReal.ofReal |g t| ^ p.toReal + K * CB) :=
            lintegral_const_mul K (f := fun t : ℝ =>
              ENNReal.ofReal |g t| ^ p.toReal + K * CB) (hm1.add measurable_const)
        _ = K * (A + 2 * (K * CB)) := by
            rw [lintegral_add_left (f := fun t : ℝ => ENNReal.ofReal |g t| ^ p.toReal)
              (g := fun _ => K * CB) hm1]
            rw [lintegral_const]
            rw [Measure.restrict_apply_univ, Real.volume_Ioo]
            rw [show (c + 1) - (c - 1) = 2 by ring]
            rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
            ring
    have htarget : ∫⁻ t in Set.Ioo (c - 1) (c + 1),
        (ENNReal.ofReal |g t| ^ p.toReal + ENNReal.ofReal |deriv g t| ^ p.toReal)
        = A + CB :=
      lintegral_add_left (f := fun t : ℝ => ENNReal.ofReal |g t| ^ p.toReal)
        (g := fun t : ℝ => ENNReal.ofReal |deriv g t| ^ p.toReal) hm1
    -- cancel the factor `2` and compare constants
    have hcmp : K * (A + 2 * (K * CB)) ≤ 2 * ((K + K * K) * (A + CB)) := by
      have hKA : K * A ≤ 2 * ((K + K * K) * A) := by
        have h1 : K ≤ 2 * (K + K * K) := by
          calc K ≤ K + K * K := le_add_right le_rfl
            _ ≤ 2 * (K + K * K) := by
                rw [two_mul]
                exact le_add_left le_rfl
        calc K * A ≤ (2 * (K + K * K)) * A := mul_le_mul_left h1 A
          _ = 2 * ((K + K * K) * A) := by ring
      have hKB : K * (2 * (K * CB)) ≤ 2 * ((K + K * K) * CB) := by
        have h1 : K * K ≤ K + K * K := le_add_left le_rfl
        calc K * (2 * (K * CB)) = 2 * ((K * K) * CB) := by ring
          _ ≤ 2 * ((K + K * K) * CB) := by
              refine mul_le_mul_right ?_ 2
              exact mul_le_mul_left h1 CB
      calc K * (A + 2 * (K * CB)) = K * A + K * (2 * (K * CB)) := by ring
        _ ≤ 2 * ((K + K * K) * A) + 2 * ((K + K * K) * CB) := add_le_add hKA hKB
        _ = 2 * ((K + K * K) * (A + CB)) := by ring
    have hLHS : ∫⁻ t in Set.Ioo (c - 1) (c + 1), ENNReal.ofReal |g c| ^ p.toReal
        = 2 * ENNReal.ofReal |g c| ^ p.toReal := by
      rw [lintegral_const]
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      rw [show (c + 1) - (c - 1) = 2 by ring]
      rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
      ring
    have h2 : 2 * ENNReal.ofReal |g c| ^ p.toReal
        ≤ 2 * ((K + K * K) * (A + CB)) := by
      rw [← hLHS]
      exact hstep.trans hcmp
    have hfin : ENNReal.ofReal |g c| ^ p.toReal ≤ (K + K * K) * (A + CB) :=
      (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp h2
    rw [htarget]
    exact hfin

/-- **超平面上的迹不等式**（`eq:ch05-证明-半空间估计`，即 `Trace.lean` 的
`traceHalfSpaceEstimate`）：对 `1 ≤ p < ∞`，存在常数 `C`，使得紧支撑 `C¹` 函数满足

`‖u‖_{L^p(Hp i c; σ)} ≤ C (‖u‖_{L^p(ℝⁿ⁺¹)} + Σⱼ ‖Dⱼu‖_{L^p(ℝⁿ⁺¹)})`。

其中 `σ = bndSurfMeasure i c = ℋⁿ ↾ {xᵢ = c}`。

这是一元迹估计沿其余坐标积分（Tonelli）的结果：把 `bnd_one_dim_trace` 对每个
`y : Fin n → ℝ` 用一次，对 `y` 积分，再用 `bnd_lintegral_slab`（已证明）把
`∫_y ∫_{t ∈ (c-1,c+1)}` 化为 `ℝⁿ⁺¹` 上的积分，最后用
`∫_{xᵢ ∈ (c-1,c+1)} · ≤ ∫_{ℝⁿ⁺¹} ·` 单调性及有限和放大。

证明：把 `bnd_one_dim_trace` 沿每条直线 `t ↦ u(bndPoint i t y)` 用一次
（`deriv_line` 把一元导数换成方向导数 `Dᵢu`），对 `y` 积分，用
`bnd_lintegral_slab'`（`(y,t)` 次序的 Tonelli）把
`∫_y ∫_{t ∈ (c-1,c+1)}` 化为平板 `{xᵢ ∈ (c-1,c+1)}` 上的积分，
再用 `∫_{平板} ≤ ∫_{ℝⁿ⁺¹}` 单调性放大；最后用
`eLpNorm_eq_lintegral_rpow_eNorm_toReal` 与
`ENNReal.rpow_add_rpow_le_add`（`(a^r+b^r)^{1/r} ≤ a+b`）把 `∫⁻` 估计
提升为 `eLpNorm` 估计。 -/
theorem bnd_trace_inequality {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (u : traceRn (n + 1) → ℝ), ContDiff ℝ 1 u →
      HasCompactSupport u →
      eLpNorm (fun x => u x) p (bndSurfMeasure (n := n) i c)
        ≤ C * (eLpNorm u p volume
            + ∑ j : Fin (n + 1),
                eLpNorm (fun x => (fderiv ℝ u x) (bndAxisDir j)) p volume) := by
  obtain ⟨C₁, hC₁top, hC₁⟩ := bnd_one_dim_trace hp hptop
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hrpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hr1 : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp
    simpa using h1
  refine ⟨C₁ ^ (1 / p.toReal), ?_, ?_⟩
  · exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hrpos.le) hC₁top.ne
  · intro u hu hc
    have hu_cont : Continuous u := hu.continuous
    have hD_cont : Continuous fun x : traceRn (n + 1) => (fderiv ℝ u x) (bndAxisDir i) :=
      (hu.continuous_fderiv (by simp)).clm_apply continuous_const
    have hm_u : Measurable fun x : traceRn (n + 1) => ENNReal.ofReal |u x| ^ p.toReal :=
      ENNReal.continuous_rpow_const.measurable.comp
        (Measurable.ennreal_ofReal hu_cont.abs.measurable)
    have hm_D : Measurable fun x : traceRn (n + 1) =>
        ENNReal.ofReal |(fderiv ℝ u x) (bndAxisDir i)| ^ p.toReal :=
      ENNReal.continuous_rpow_const.measurable.comp
        (Measurable.ennreal_ofReal hD_cont.abs.measurable)
    have hmF : Measurable fun x : traceRn (n + 1) =>
        ENNReal.ofReal |u x| ^ p.toReal
          + ENNReal.ofReal |(fderiv ℝ u x) (bndAxisDir i)| ^ p.toReal := hm_u.add hm_D
    set Ac : ℝ≥0∞ := ∫⁻ y : bndParam n, ENNReal.ofReal |u (bndPoint i c y)| ^ p.toReal
      with hAc
    set Au : ℝ≥0∞ := ∫⁻ x : traceRn (n + 1), ENNReal.ofReal |u x| ^ p.toReal with hAu_def
    set Bi : ℝ≥0∞ := ∫⁻ x : traceRn (n + 1),
      ENNReal.ofReal |(fderiv ℝ u x) (bndAxisDir i)| ^ p.toReal with hBi_def
    -- 逐点的一维迹估计
    have hpt : ∀ y : bndParam n,
        ENNReal.ofReal |u (bndPoint i c y)| ^ p.toReal
          ≤ C₁ * ∫⁻ t in Set.Ioo (c - 1) (c + 1),
              (ENNReal.ofReal |u (bndPoint i t y)| ^ p.toReal
                + ENNReal.ofReal |(fderiv ℝ u (bndPoint i t y)) (bndAxisDir i)| ^ p.toReal) := by
      intro y
      have h1 := hC₁ (fun t => u (bndPoint (n := n) i t y)) c
        (contDiff_line i hu y) (hasCompactSupport_line i hc y)
      have h2 : (∫⁻ t in Set.Ioo (c - 1) (c + 1),
            (ENNReal.ofReal |u (bndPoint (n := n) i t y)| ^ p.toReal
              + ENNReal.ofReal |deriv (fun s => u (bndPoint (n := n) i s y)) t| ^ p.toReal))
          = ∫⁻ t in Set.Ioo (c - 1) (c + 1),
              (ENNReal.ofReal |u (bndPoint (n := n) i t y)| ^ p.toReal
                + ENNReal.ofReal
                    |(fderiv ℝ u (bndPoint (n := n) i t y)) (bndAxisDir i)| ^ p.toReal) := by
        refine lintegral_congr fun t => ?_
        rw [deriv_line i hu y t]
      rw [h2] at h1
      exact h1
    -- 对 `y` 积分
    have hstep1 : Ac ≤ C₁ * ∫⁻ x in bndSlab i (Set.Ioo (c - 1) (c + 1)),
        (ENNReal.ofReal |u x| ^ p.toReal
          + ENNReal.ofReal |(fderiv ℝ u x) (bndAxisDir i)| ^ p.toReal) := by
      calc Ac = ∫⁻ y : bndParam n, ENNReal.ofReal |u (bndPoint i c y)| ^ p.toReal := rfl
        _ ≤ ∫⁻ y : bndParam n, C₁ * ∫⁻ t in Set.Ioo (c - 1) (c + 1),
              (ENNReal.ofReal |u (bndPoint i t y)| ^ p.toReal
                + ENNReal.ofReal |(fderiv ℝ u (bndPoint i t y)) (bndAxisDir i)| ^ p.toReal) :=
            lintegral_mono fun y => hpt y
        _ = C₁ * ∫⁻ y : bndParam n, ∫⁻ t in Set.Ioo (c - 1) (c + 1),
              (ENNReal.ofReal |u (bndPoint i t y)| ^ p.toReal
                + ENNReal.ofReal |(fderiv ℝ u (bndPoint i t y)) (bndAxisDir i)| ^ p.toReal) :=
            lintegral_const_mul' C₁ _ hC₁top.ne
        _ = C₁ * ∫⁻ x in bndSlab i (Set.Ioo (c - 1) (c + 1)),
              (ENNReal.ofReal |u x| ^ p.toReal
                + ENNReal.ofReal |(fderiv ℝ u x) (bndAxisDir i)| ^ p.toReal) := by
            congr 1
            exact (bnd_lintegral_slab' (n := n) i measurableSet_Ioo hmF).symm
    have hstep2 : ∫⁻ x in bndSlab i (Set.Ioo (c - 1) (c + 1)),
        (ENNReal.ofReal |u x| ^ p.toReal
          + ENNReal.ofReal |(fderiv ℝ u x) (bndAxisDir i)| ^ p.toReal)
          ≤ Au + Bi := by
      calc ∫⁻ x in bndSlab i (Set.Ioo (c - 1) (c + 1)),
            (ENNReal.ofReal |u x| ^ p.toReal
              + ENNReal.ofReal |(fderiv ℝ u x) (bndAxisDir i)| ^ p.toReal)
          ≤ ∫⁻ x : traceRn (n + 1),
              (ENNReal.ofReal |u x| ^ p.toReal
                + ENNReal.ofReal |(fderiv ℝ u x) (bndAxisDir i)| ^ p.toReal) := by
            simpa using (lintegral_mono_set (μ := volume)
              (s := bndSlab (n := n) i (Set.Ioo (c - 1) (c + 1))) (t := Set.univ)
              (f := fun x : traceRn (n + 1) => ENNReal.ofReal |u x| ^ p.toReal
                + ENNReal.ofReal |(fderiv ℝ u x) (bndAxisDir i)| ^ p.toReal)
              (Set.subset_univ _))
        _ = Au + Bi :=
            lintegral_add_left (f := fun x : traceRn (n + 1) => ENNReal.ofReal |u x| ^ p.toReal)
              (g := fun x : traceRn (n + 1) =>
                ENNReal.ofReal |(fderiv ℝ u x) (bndAxisDir i)| ^ p.toReal) hm_u
    have hmain : Ac ≤ C₁ * (Au + Bi) := hstep1.trans (mul_le_mul_right hstep2 C₁)
    -- 幂次恒等式
    have hAu : (eLpNorm u p volume) ^ p.toReal = Au := by
      rw [hAu_def]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hu_cont.aestronglyMeasurable]
      rw [one_div, ENNReal.rpow_inv_rpow hrpos.ne']
      exact lintegral_congr fun x => by rw [Real.eNorm_eq_ofReal_abs]
    have hBi : (eLpNorm (fun x => (fderiv ℝ u x) (bndAxisDir i)) p volume) ^ p.toReal = Bi := by
      rw [hBi_def]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hD_cont.aestronglyMeasurable]
      rw [one_div, ENNReal.rpow_inv_rpow hrpos.ne']
      exact lintegral_congr fun x => by rw [Real.eNorm_eq_ofReal_abs]
    -- 组装
    have hAc_eq : eLpNorm u p (bndSurfMeasure i c) = Ac ^ (1 / p.toReal) := by
      rw [bnd_eLpNorm_surfMeasure i c p hu_cont.aestronglyMeasurable]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun y : bndParam n =>
        u (bndPoint (n := n) i c y)) hp0 hptop
        (hu_cont.measurable.comp (measurable_bndPoint i c)).aestronglyMeasurable]
      congr 1
      exact lintegral_congr fun y => by rw [Real.eNorm_eq_ofReal_abs]
    rw [hAc_eq]
    calc Ac ^ (1 / p.toReal)
        ≤ (C₁ * (Au + Bi)) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow hmain (one_div_nonneg.mpr hrpos.le)
      _ = C₁ ^ (1 / p.toReal) * (Au + Bi) ^ (1 / p.toReal) :=
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hrpos.le)
      _ = C₁ ^ (1 / p.toReal) * ((eLpNorm u p volume) ^ p.toReal
            + (eLpNorm (fun x => (fderiv ℝ u x) (bndAxisDir i)) p volume) ^ p.toReal)
              ^ (1 / p.toReal) := by
          rw [← hAu, ← hBi]
      _ ≤ C₁ ^ (1 / p.toReal) * (eLpNorm u p volume
            + eLpNorm (fun x => (fderiv ℝ u x) (bndAxisDir i)) p volume) := by
          refine mul_le_mul_right ?_ _
          exact ENNReal.rpow_add_rpow_le_add _ _ hr1
      _ ≤ C₁ ^ (1 / p.toReal) * (eLpNorm u p volume
            + ∑ j : Fin (n + 1),
                eLpNorm (fun x => (fderiv ℝ u x) (bndAxisDir j)) p volume) := by
          refine mul_le_mul_right ?_ _
          exact add_le_add (le_refl _)
            (Finset.single_le_sum
              (f := fun j : Fin (n + 1) =>
                eLpNorm (fun x => (fderiv ℝ u x) (bndAxisDir j)) p volume)
              (fun j _ => by positivity) (Finset.mem_univ i))

/-- 坐标半空间是开集。 -/
theorem isOpen_bndHalfSpace (i : Fin (n + 1)) : IsOpen (bndHalfSpace i) := by
  have h : bndHalfSpace i = {x : traceRn (n + 1) | 0 < x i} := rfl
  rw [h]
  exact isOpen_lt continuous_const (by fun_prop)

/-- **连续函数的逐点值被开集上的 `L^∞` 半范数控制**。 -/
theorem bnd_enorm_le_eLpNorm_top_of_isOpen {U : Set (traceRn (n + 1))} (hU : IsOpen U)
    {f : traceRn (n + 1) → ℝ} (hf : Continuous f) {x : traceRn (n + 1)} (hx : x ∈ U) :
    ‖f x‖ₑ ≤ eLpNorm f (⊤ : ℝ≥0∞) (volume.restrict U) := by
  have hmeas : AEStronglyMeasurable f (volume.restrict U) := hf.aestronglyMeasurable
  rw [eLpNorm_exponent_top hmeas, eLpNormEssSup_eq_essSup_eNorm]
  set M : ℝ≥0∞ := essSup (fun y => ‖f y‖ₑ) (volume.restrict U) with hM
  have hae : ∀ᵐ y ∂(volume.restrict U), ‖f y‖ₑ ≤ M := by
    rw [hM]
    exact ae_le_essSup (f := fun y => ‖f y‖ₑ)
      ⟨⊤, Filter.Eventually.of_forall (fun _ => le_top)⟩
  have hzero : (volume.restrict U) {y : traceRn (n + 1) | ¬ ‖f y‖ₑ ≤ M} = 0 :=
    MeasureTheory.ae_iff.mp hae
  have hset : {y : traceRn (n + 1) | ¬ ‖f y‖ₑ ≤ M} = {y | M < ‖f y‖ₑ} := by
    ext y
    simp only [Set.mem_ofPred_eq, not_le]
  have hcont : Continuous fun y : traceRn (n + 1) => ‖f y‖ₑ := by
    have h1 : (fun y : traceRn (n + 1) => ‖f y‖ₑ)
        = fun y => ENNReal.ofReal |f y| := funext fun y => Real.eNorm_eq_ofReal_abs (f y)
    rw [h1]
    exact ENNReal.continuous_ofReal.comp hf.abs
  by_contra hcon
  have hmem : x ∈ {y : traceRn (n + 1) | ¬ ‖f y‖ₑ ≤ M} := hcon
  have hopen : IsOpen {y : traceRn (n + 1) | ¬ ‖f y‖ₑ ≤ M} := by
    rw [hset]
    exact isOpen_lt continuous_const hcont
  have hne : ({y : traceRn (n + 1) | ¬ ‖f y‖ₑ ≤ M} ∩ U).Nonempty := ⟨x, hmem, hx⟩
  have hpos : volume ({y : traceRn (n + 1) | ¬ ‖f y‖ₑ ≤ M} ∩ U) ≠ 0 :=
    Measure.IsOpenPosMeasure.open_pos _ (hopen.inter hU) hne
  have hzero' : volume ({y : traceRn (n + 1) | ¬ ‖f y‖ₑ ≤ M} ∩ U) = 0 := by
    rw [← Measure.restrict_apply hopen.measurableSet]
    exact hzero
  exact hpos hzero'

/-- **半空间版本的超平面迹不等式**（`Trace.lean` 的 `traceHalfSpaceEstimate` 桥接用）：
与 `bnd_trace_inequality` 的区别只在右端的测度——由 `volume` 换成
`volume.restrict (bndHalfSpace i)`，迹取在 `c = 0` 的坐标超平面上。

证明与 `bnd_trace_inequality` 同构（一维迹估计 + Tonelli），但为避免
`c = 0` 处的区间 `(c-1,c+1) = (-1,1)` 越出半空间，改在 `c = 1` 处用一维迹估计
（区间 `(0,2)` 落在半空间内），再用一元微积分基本定理
`|g 0| ≤ |g 1| + ∫_0^2 |g'|` 把迹点挪回 `0`；平板 `{xᵢ ∈ (0,2)}` 包含于半空间，
于是右端的 `∫⁻` 可放大为半空间上的积分。 -/
theorem bnd_trace_inequality_halfSpace (i : Fin (n + 1)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hptop : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (u : traceRn (n + 1) → ℝ), ContDiff ℝ 1 u →
      HasCompactSupport u →
      eLpNorm (fun x => u x) p (bndSurfMeasure (n := n) i 0)
        ≤ C * (eLpNorm u p (volume.restrict (bndHalfSpace i))
            + ∑ j : Fin (n + 1),
                eLpNorm (fun x => (fderiv ℝ u x) (bndAxisDir j)) p
                  (volume.restrict (bndHalfSpace i))) := by
  obtain ⟨C₁, hC₁top, hC₁⟩ := bnd_one_dim_trace hp hptop
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hrpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hr1 : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp
    simpa using h1
  have hr0 : 0 ≤ p.toReal := le_trans zero_le_one hr1
  set K : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p.toReal with hKdef
  have hKtop : K < ⊤ := by
    rw [hKdef]
    exact ENNReal.rpow_lt_top_of_nonneg hr0 (by norm_num)
  set C₂ : ℝ≥0∞ := K * C₁ + K * K with hC₂def
  have hC₂top : C₂ < ⊤ := by
    rw [hC₂def]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hKtop hC₁top, ENNReal.mul_lt_top hKtop hKtop⟩
  refine ⟨C₂ ^ (1 / p.toReal), ?_, ?_⟩
  · exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hrpos.le) hC₂top.ne
  · intro u hu hc
    have hu_cont : Continuous u := hu.continuous
    have hD_cont : Continuous fun x : traceRn (n + 1) => (fderiv ℝ u x) (bndAxisDir i) :=
      (hu.continuous_fderiv (by simp)).clm_apply continuous_const
    have hm_u : Measurable fun x : traceRn (n + 1) => ENNReal.ofReal |u x| ^ p.toReal :=
      ENNReal.continuous_rpow_const.measurable.comp
        (Measurable.ennreal_ofReal hu_cont.abs.measurable)
    have hm_D : Measurable fun x : traceRn (n + 1) =>
        ENNReal.ofReal |(fderiv ℝ u x) (bndAxisDir i)| ^ p.toReal :=
      ENNReal.continuous_rpow_const.measurable.comp
        (Measurable.ennreal_ofReal hD_cont.abs.measurable)
    have hmF : Measurable fun x : traceRn (n + 1) =>
        ENNReal.ofReal |u x| ^ p.toReal
          + ENNReal.ofReal |(fderiv ℝ u x) (bndAxisDir i)| ^ p.toReal := hm_u.add hm_D
    set Ac : ℝ≥0∞ := ∫⁻ y : bndParam n, ENNReal.ofReal |u (bndPoint i 0 y)| ^ p.toReal
      with hAc
    set Au : ℝ≥0∞ := ∫⁻ x in bndHalfSpace i, ENNReal.ofReal |u x| ^ p.toReal with hAu_def
    set Bi : ℝ≥0∞ := ∫⁻ x in bndHalfSpace i,
      ENNReal.ofReal |(fderiv ℝ u x) (bndAxisDir i)| ^ p.toReal with hBi_def
    -- 逐点：一维迹估计（在 `c = 1` 处）+ 把迹点从 `1` 挪回 `0`
    have hpt : ∀ y : bndParam n,
        ENNReal.ofReal |u (bndPoint i 0 y)| ^ p.toReal
          ≤ C₂ * ∫⁻ t in Set.Ioo (0:ℝ) 2,
              (ENNReal.ofReal |u (bndPoint i t y)| ^ p.toReal
                + ENNReal.ofReal |deriv (fun s => u (bndPoint i s y)) t| ^ p.toReal) := by
      intro y
      set h : ℝ → ℝ := fun t => u (bndPoint (n := n) i t y) with hh
      have hcd : ContDiff ℝ 1 h := contDiff_line i hu y
      have hcs : HasCompactSupport h := hasCompactSupport_line i hc y
      have hderiv_cont : Continuous (deriv h) := hcd.continuous_deriv_one
      have habs_deriv_cont : Continuous fun t : ℝ => |deriv h t| := hderiv_cont.abs
      have hm_h : Measurable fun t : ℝ => ENNReal.ofReal |h t| ^ p.toReal := by
        have h0 : Measurable fun t : ℝ => ENNReal.ofReal |h t| :=
          Measurable.ennreal_ofReal hcd.continuous.abs.measurable
        exact ENNReal.continuous_rpow_const.measurable.comp h0
      -- (1) `c = 1` 处的一维迹估计，区间为 `(0,2)`
      have h1 : ENNReal.ofReal |h 1| ^ p.toReal
          ≤ C₁ * ∫⁻ t in Set.Ioo (0:ℝ) 2,
              (ENNReal.ofReal |h t| ^ p.toReal + ENNReal.ofReal |deriv h t| ^ p.toReal) := by
        have h := hC₁ h 1 hcd hcs
        simpa only [sub_self, one_add_one_eq_two] using h
      -- (2) `|h 0| ≤ |h 1| + ∫_0^2 |h'|`
      have hB2_0 : 0 ≤ ∫ s in (0:ℝ)..2, |deriv h s| :=
        intervalIntegral.integral_nonneg (by norm_num) (fun s _ => abs_nonneg _)
      have hchain : |h 0| ≤ |h 1| + ∫ s in (0:ℝ)..2, |deriv h s| := by
        have hFTC : ∫ s in (0:ℝ)..1, deriv h s = h 1 - h 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x _ => ((hcd.differentiable (by simp)).differentiableAt).hasDerivAt)
            (hderiv_cont.intervalIntegrable 0 1)
        have h0eq : h 0 = h 1 - ∫ s in (0:ℝ)..1, deriv h s := by rw [hFTC]; ring
        have htri : |h 1 - ∫ s in (0:ℝ)..1, deriv h s|
            ≤ |h 1| + |∫ s in (0:ℝ)..1, deriv h s| := by
          have h2 := neg_abs_le (h 1)
          have h3 := neg_abs_le (∫ s in (0:ℝ)..1, deriv h s)
          have h4 := le_abs_self (h 1)
          have h5 := le_abs_self (∫ s in (0:ℝ)..1, deriv h s)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hmono : |∫ s in (0:ℝ)..1, deriv h s| ≤ ∫ s in (0:ℝ)..2, |deriv h s| := by
          rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc]
          refine abs_integral_le_integral_abs.trans ?_
          rw [show Set.uIoc (0:ℝ) 1 = Set.Ioc (min 0 1) (max 0 1) from rfl,
            ← intervalIntegral.integral_of_le (min_le_max)]
          refine intervalIntegral.integral_mono_interval (le_min le_rfl (by norm_num))
            min_le_max (max_le (by norm_num) (by norm_num))
            (ae_of_all _ fun x => abs_nonneg _) (habs_deriv_cont.intervalIntegrable 0 2)
        rw [h0eq]
        linarith [htri, hmono]
      -- (3) 提升到 `ENNReal` 并合并
      have hstepA : ENNReal.ofReal |h 0| ^ p.toReal
          ≤ K * (ENNReal.ofReal |h 1| ^ p.toReal
              + (ENNReal.ofReal (∫ s in (0:ℝ)..2, |deriv h s|)) ^ p.toReal) := by
        have hof : ENNReal.ofReal |h 0|
            ≤ ENNReal.ofReal |h 1| + ENNReal.ofReal (∫ s in (0:ℝ)..2, |deriv h s|) := by
          calc ENNReal.ofReal |h 0|
              ≤ ENNReal.ofReal (|h 1| + ∫ s in (0:ℝ)..2, |deriv h s|) :=
                ENNReal.ofReal_le_ofReal hchain
            _ = ENNReal.ofReal |h 1| + ENNReal.ofReal (∫ s in (0:ℝ)..2, |deriv h s|) :=
                ENNReal.ofReal_add (abs_nonneg _) hB2_0
        calc ENNReal.ofReal |h 0| ^ p.toReal
            ≤ (ENNReal.ofReal |h 1|
                + ENNReal.ofReal (∫ s in (0:ℝ)..2, |deriv h s|)) ^ p.toReal :=
              ENNReal.rpow_le_rpow hof hr0
          _ ≤ K * (ENNReal.ofReal |h 1| ^ p.toReal
                + (ENNReal.ofReal (∫ s in (0:ℝ)..2, |deriv h s|)) ^ p.toReal) := by
              rw [hKdef]
              exact ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hr0
      -- (4) `(∫_0^2 |h'|)^p ≤ K ∫⁻_{Ioo 0 2} |h'|^p`
      have hBb : (ENNReal.ofReal (∫ s in (0:ℝ)..2, |deriv h s|)) ^ p.toReal
          ≤ K * ∫⁻ t in Set.Ioo (0:ℝ) 2, ENNReal.ofReal |deriv h t| ^ p.toReal := by
        have hreal : (∫ s in (0:ℝ)..2, |deriv h s|) ^ p.toReal
            ≤ (2:ℝ) ^ p.toReal * ∫ s in (0:ℝ)..2, (|deriv h s|) ^ p.toReal := by
          simpa only [sub_self, one_add_one_eq_two] using
            bnd_rpow_integral_le_two hr1 1 (fun x => abs_nonneg (deriv h x)) habs_deriv_cont
        have hInt : IntegrableOn (fun s : ℝ => |deriv h s| ^ p.toReal)
            (Set.Ioc (0:ℝ) 2) volume := by
          have hcont : Continuous fun s : ℝ => |deriv h s| ^ p.toReal :=
            (Real.continuous_rpow_const (q := p.toReal) hr0).comp habs_deriv_cont
          exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Set.Ioc_subset_Icc_self
        calc (ENNReal.ofReal (∫ s in (0:ℝ)..2, |deriv h s|)) ^ p.toReal
            = ENNReal.ofReal ((∫ s in (0:ℝ)..2, |deriv h s|) ^ p.toReal) :=
              ENNReal.ofReal_rpow_of_nonneg hB2_0 hr0
          _ ≤ ENNReal.ofReal ((2:ℝ) ^ p.toReal
                * ∫ s in (0:ℝ)..2, (|deriv h s|) ^ p.toReal) :=
              ENNReal.ofReal_le_ofReal hreal
          _ = ENNReal.ofReal ((2:ℝ) ^ p.toReal)
                * ENNReal.ofReal (∫ s in (0:ℝ)..2, (|deriv h s|) ^ p.toReal) :=
              ENNReal.ofReal_mul (by positivity)
          _ = K * ENNReal.ofReal (∫ s in (0:ℝ)..2, (|deriv h s|) ^ p.toReal) := by
              rw [hKdef, ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0:ℝ) ≤ 2) hr0]
              rw [show ENNReal.ofReal (2:ℝ) = 2 by norm_num]
          _ = K * ∫⁻ t in Set.Ioo (0:ℝ) 2, ENNReal.ofReal |deriv h t| ^ p.toReal := by
              congr 1
              rw [intervalIntegral.integral_of_le (by norm_num)]
              rw [ofReal_integral_eq_lintegral_ofReal hInt
                (ae_of_all _ fun s => Real.rpow_nonneg (abs_nonneg (deriv h s)) p.toReal)]
              rw [(bnd_lintegral_Ioo_eq_Ioc (a := (0:ℝ)) (b := 2) (by norm_num)
                (fun s => ENNReal.ofReal ((|deriv h s|) ^ p.toReal))).symm]
              refine lintegral_congr fun s => ?_
              rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0]
      -- (5) 合并
      set I2 : ℝ≥0∞ := ∫⁻ t in Set.Ioo (0:ℝ) 2,
        (ENNReal.ofReal |h t| ^ p.toReal + ENNReal.ofReal |deriv h t| ^ p.toReal) with hI2
      set J2 : ℝ≥0∞ := ∫⁻ t in Set.Ioo (0:ℝ) 2, ENNReal.ofReal |deriv h t| ^ p.toReal
        with hJ2
      have hI2_eq : I2 = (∫⁻ t in Set.Ioo (0:ℝ) 2, ENNReal.ofReal |h t| ^ p.toReal) + J2 := by
        rw [hI2, hJ2]
        exact lintegral_add_left (f := fun t : ℝ => ENNReal.ofReal |h t| ^ p.toReal)
          (g := fun t : ℝ => ENNReal.ofReal |deriv h t| ^ p.toReal) hm_h
      have hJI : J2 ≤ I2 := by
        rw [hI2_eq]
        exact le_add_left le_rfl
      calc ENNReal.ofReal |h 0| ^ p.toReal
          ≤ K * (ENNReal.ofReal |h 1| ^ p.toReal
              + (ENNReal.ofReal (∫ s in (0:ℝ)..2, |deriv h s|)) ^ p.toReal) := hstepA
        _ ≤ K * (C₁ * I2 + K * J2) := by
            refine mul_le_mul_right ?_ K
            exact add_le_add h1 hBb
        _ ≤ K * (C₁ * I2 + K * I2) := by
            refine mul_le_mul_right ?_ K
            exact add_le_add (le_refl _) (mul_le_mul_right hJI K)
        _ = C₂ * I2 := by
            rw [hC₂def]
            ring
    -- 对 `y` 积分并换到半空间
    have hstep1 : Ac ≤ C₂ * ∫⁻ x in bndSlab i (Set.Ioo (0:ℝ) 2),
        (ENNReal.ofReal |u x| ^ p.toReal
          + ENNReal.ofReal |(fderiv ℝ u x) (bndAxisDir i)| ^ p.toReal) := by
      calc Ac = ∫⁻ y : bndParam n, ENNReal.ofReal |u (bndPoint i 0 y)| ^ p.toReal := rfl
        _ ≤ ∫⁻ y : bndParam n, C₂ * ∫⁻ t in Set.Ioo (0:ℝ) 2,
              (ENNReal.ofReal |u (bndPoint i t y)| ^ p.toReal
                + ENNReal.ofReal |deriv (fun s => u (bndPoint i s y)) t| ^ p.toReal) :=
            lintegral_mono fun y => hpt y
        _ = C₂ * ∫⁻ y : bndParam n, ∫⁻ t in Set.Ioo (0:ℝ) 2,
              (ENNReal.ofReal |u (bndPoint i t y)| ^ p.toReal
                + ENNReal.ofReal |deriv (fun s => u (bndPoint i s y)) t| ^ p.toReal) :=
            lintegral_const_mul' C₂ _ hC₂top.ne
        _ = C₂ * ∫⁻ y : bndParam n, ∫⁻ t in Set.Ioo (0:ℝ) 2,
              (ENNReal.ofReal |u (bndPoint i t y)| ^ p.toReal
                + ENNReal.ofReal |(fderiv ℝ u (bndPoint i t y)) (bndAxisDir i)| ^ p.toReal) := by
            congr 1
            exact lintegral_congr fun y =>
              lintegral_congr fun t => by rw [deriv_line i hu y t]
        _ = C₂ * ∫⁻ x in bndSlab i (Set.Ioo (0:ℝ) 2),
              (ENNReal.ofReal |u x| ^ p.toReal
                + ENNReal.ofReal |(fderiv ℝ u x) (bndAxisDir i)| ^ p.toReal) := by
            congr 1
            exact (bnd_lintegral_slab' (n := n) i measurableSet_Ioo hmF).symm
    have hstep2 : ∫⁻ x in bndSlab i (Set.Ioo (0:ℝ) 2),
        (ENNReal.ofReal |u x| ^ p.toReal
          + ENNReal.ofReal |(fderiv ℝ u x) (bndAxisDir i)| ^ p.toReal)
          ≤ Au + Bi := by
      have hsub : bndSlab (n := n) i (Set.Ioo (0:ℝ) 2) ⊆ bndHalfSpace (n := n) i := by
        intro x hx
        simp only [bndSlab, Set.mem_ofPred_eq] at hx
        simp only [bndHalfSpace, Set.mem_ofPred_eq]
        exact hx.1
      calc ∫⁻ x in bndSlab i (Set.Ioo (0:ℝ) 2),
            (ENNReal.ofReal |u x| ^ p.toReal
              + ENNReal.ofReal |(fderiv ℝ u x) (bndAxisDir i)| ^ p.toReal)
          ≤ ∫⁻ x in bndHalfSpace i,
              (ENNReal.ofReal |u x| ^ p.toReal
                + ENNReal.ofReal |(fderiv ℝ u x) (bndAxisDir i)| ^ p.toReal) :=
            lintegral_mono_set hsub
        _ = Au + Bi :=
            lintegral_add_left (f := fun x : traceRn (n + 1) => ENNReal.ofReal |u x| ^ p.toReal)
              (g := fun x : traceRn (n + 1) =>
                ENNReal.ofReal |(fderiv ℝ u x) (bndAxisDir i)| ^ p.toReal) hm_u
    have hmain : Ac ≤ C₂ * (Au + Bi) := hstep1.trans (mul_le_mul_right hstep2 C₂)
    have hAu : (eLpNorm u p (volume.restrict (bndHalfSpace i))) ^ p.toReal = Au := by
      rw [hAu_def]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hu_cont.aestronglyMeasurable]
      rw [one_div, ENNReal.rpow_inv_rpow hrpos.ne']
      exact lintegral_congr fun x => by rw [Real.eNorm_eq_ofReal_abs]
    have hBi : (eLpNorm (fun x => (fderiv ℝ u x) (bndAxisDir i)) p
          (volume.restrict (bndHalfSpace i))) ^ p.toReal = Bi := by
      rw [hBi_def]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hD_cont.aestronglyMeasurable]
      rw [one_div, ENNReal.rpow_inv_rpow hrpos.ne']
      exact lintegral_congr fun x => by rw [Real.eNorm_eq_ofReal_abs]
    have hAc_eq : eLpNorm u p (bndSurfMeasure i 0) = Ac ^ (1 / p.toReal) := by
      rw [bnd_eLpNorm_surfMeasure i 0 p hu_cont.aestronglyMeasurable]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun y : bndParam n =>
        u (bndPoint (n := n) i 0 y)) hp0 hptop
        (hu_cont.measurable.comp (measurable_bndPoint i 0)).aestronglyMeasurable]
      congr 1
      exact lintegral_congr fun y => by rw [Real.eNorm_eq_ofReal_abs]
    rw [hAc_eq]
    calc Ac ^ (1 / p.toReal)
        ≤ (C₂ * (Au + Bi)) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow hmain (one_div_nonneg.mpr hrpos.le)
      _ = C₂ ^ (1 / p.toReal) * (Au + Bi) ^ (1 / p.toReal) :=
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hrpos.le)
      _ = C₂ ^ (1 / p.toReal) * ((eLpNorm u p (volume.restrict (bndHalfSpace i))) ^ p.toReal
            + (eLpNorm (fun x => (fderiv ℝ u x) (bndAxisDir i)) p
                (volume.restrict (bndHalfSpace i))) ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← hAu, ← hBi]
      _ ≤ C₂ ^ (1 / p.toReal) * (eLpNorm u p (volume.restrict (bndHalfSpace i))
            + eLpNorm (fun x => (fderiv ℝ u x) (bndAxisDir i)) p
                (volume.restrict (bndHalfSpace i))) := by
          refine mul_le_mul_right ?_ _
          exact ENNReal.rpow_add_rpow_le_add _ _ hr1
      _ ≤ C₂ ^ (1 / p.toReal) * (eLpNorm u p (volume.restrict (bndHalfSpace i))
            + ∑ j : Fin (n + 1),
                eLpNorm (fun x => (fderiv ℝ u x) (bndAxisDir j)) p
                  (volume.restrict (bndHalfSpace i))) := by
          refine mul_le_mul_right ?_ _
          exact add_le_add (le_refl _)
            (Finset.single_le_sum
              (f := fun j : Fin (n + 1) =>
                eLpNorm (fun x => (fderiv ℝ u x) (bndAxisDir j)) p
                  (volume.restrict (bndHalfSpace i)))
              (fun j _ => by positivity) (Finset.mem_univ i))

end TraceInequality

/-! ## Item 4：有界 `C¹` 区域上的曲面测度与散度定理

`Trace.lean` 把 `∂U` 的 `C¹` 正则性编码为 `traceIsC1Boundary`（局部拉平到超平面，
精确到旋转/线性等距），曲面测度为 `traceSurfaceMeasure U = ℋⁿ ↾ ∂U`
（本文件 `n` 对应 `Trace.lean` 的 `n+1`）。

本节内容：
* `bnd_domain_sigmaFinite_of_finite`：`∂U` 上曲面测度的 σ-有限性（已证明，条件形式）；
* `bnd_isometry_divergence`：**拉平局部版本**——任意线性等距 `L` 下 Item 2 的形式
  （已证明），这是整体散度定理各局部片段的模型；
* `bnd_domain_divergence`：整体散度定理。**已在本库中以「图形参数化（向量测度）形式」证明**
  （`MathNote/PDE/DomainDivergence.lean`，带 `TODO(statement fixed)`）；原 σ-形式与 `C¹`
  Hausdorff 面积公式等价，故在本库不可证 —— 详见本节末「状态」一节。 -/

section Domain

/-- 曲面测度的 σ-有限性（有限测度情形，已证明）：`∂U` 上曲面测度总量有限则 σ-有限。 -/
theorem bnd_domain_sigmaFinite_of_finite {U : Set (traceRn (n + 1))}
    (h : traceSurfaceMeasure U Set.univ < ⊤) : SigmaFinite (traceSurfaceMeasure U) := by
  have : IsFiniteMeasure (traceSurfaceMeasure U) := ⟨by simpa using h⟩
  exact inferInstance

/-- **拉平局部版本的散度定理**：对任意线性等距 `L`（旋转/反射），
Item 2 的半空间散度定理在 `L` 拉平后的区域 `L '' bndHalfSpace i` 上成立：

`∫_{x ∈ L''{xᵢ>0}} D_{L eᵢ}u = -∫_{x ∈ L''{xᵢ=0}} u d(L_*σ)`。

由于线性等距保 Lebesgue 测度，这只是 `bnd_halfspace_divergence` 的变量替换。
这是整体散度定理「把 `∂U` 局部拉平成超平面」后每一片的形状。 -/
theorem bnd_isometry_divergence (i : Fin (n + 1))
    (L : traceRn (n + 1) ≃ₗᵢ[ℝ] traceRn (n + 1))
    {u : traceRn (n + 1) → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    ∫ x in L '' bndHalfSpace i, (fderiv ℝ u x) (L (bndAxisDir i))
      = - ∫ x in L '' bndHyperplane i 0, u x
          ∂(Measure.map L (bndSurfMeasure i 0)) := by
  classical
  -- `L` 保 Lebesgue 测度，且是可测嵌入（等距同构是同胚）
  have hLmp : MeasurePreserving (⇑L) volume volume :=
    LinearIsometryEquiv.measurePreserving L
  have hLemb : MeasurableEmbedding (⇑L) :=
    Homeomorph.measurableEmbedding L.toHomeomorph
  have hLmap : MeasurePreserving (⇑L) (bndSurfMeasure i 0)
      (Measure.map (⇑L) (bndSurfMeasure i 0)) :=
    ⟨L.continuous.measurable, rfl⟩
  -- 链式法则：`fderiv (u ∘ L) x = (fderiv u (L x)) ∘ L`
  have hderiv : ∀ x : traceRn (n + 1),
      (fderiv ℝ (fun y => u (L y)) x) (bndAxisDir i)
        = (fderiv ℝ u (L x)) (L (bndAxisDir i)) := by
    intro x
    have hout : HasFDerivAt u (fderiv ℝ u (L x)) ((⇑L) x) :=
      ((hu.differentiable (by simp)).differentiableAt).hasFDerivAt
    have hin : HasFDerivAt (⇑L) (L : traceRn (n + 1) →L[ℝ] traceRn (n + 1)) x :=
      ContinuousLinearMap.hasFDerivAt (L : traceRn (n + 1) →L[ℝ] traceRn (n + 1))
    have hcomp := hout.comp x hin
    have hc'' : fderiv ℝ (fun y => u (L y)) x
        = (fderiv ℝ u (L x)).comp (L : traceRn (n + 1) →L[ℝ] traceRn (n + 1)) :=
      hcomp.fderiv
    rw [hc'', ContinuousLinearMap.comp_apply]
    rfl
  -- 对 `u ∘ L` 用已有的平直边界散度定理
  have hmain := bnd_halfspace_divergence (n := n) i
    (hu.comp (LinearIsometryEquiv.contDiff L)) (hc.comp_homeomorph L.toHomeomorph)
  calc ∫ x in L '' bndHalfSpace i, (fderiv ℝ u x) (L (bndAxisDir i))
      = ∫ x in bndHalfSpace i, (fderiv ℝ u (L x)) (L (bndAxisDir i)) :=
        hLmp.setIntegral_image_emb hLemb (fun x => (fderiv ℝ u x) (L (bndAxisDir i)))
          (bndHalfSpace i)
    _ = ∫ x in bndHalfSpace i, (fderiv ℝ (fun y => u (L y)) x) (bndAxisDir i) := by
        refine setIntegral_congr_fun (measurableSet_bndHalfSpace i) (fun x _ => ?_)
        exact (hderiv x).symm
    _ = - ∫ x in bndHyperplane i 0, u (L x) ∂(bndSurfMeasure i 0) := hmain
    _ = - ∫ x in L '' bndHyperplane i 0, u x ∂(Measure.map L (bndSurfMeasure i 0)) := by
        rw [hLmap.setIntegral_image_emb hLemb]

/-- **带权重的半空间散度定理**（乘积形式；局部拉平 `C¹` 微分同胚版本的核心砖块）。

设 `W, u : ℝⁿ⁺¹ → ℝ` 全局 `C¹`、`u` 紧支撑。则

`∫_{xᵢ>0} (W·∂ᵢu + u·∂ᵢW) = -∫_{xᵢ=0} W·u dσ`，`σ = bndSurfMeasure i 0`。

这是 `bnd_halfspace_divergence` 作用于乘积 `W·u` 的直接推论（乘积法则
`fderiv_mul`）；它正是把整体散度定理在拉平坐标卡 `Ψ` 下逐片组装时所需的形式，
此时权重取换元的 Jacobi 因子 `W = |det DΨ|`。

**注意**：`C¹` 微分同胚 `Ψ` 的 `|det DΨ|` 一般只属于 `C⁰`（不是 `C¹`），故用它代入
本条还需「`C¹` 权重在 `C⁰` 权重中逼近（`L¹` 与边界 `L¹` 双重意义）」的稠密性论证；
见 `bnd_domain_divergence` 的文档。 -/
theorem bnd_halfspace_divergence_weighted {W u : traceRn (n + 1) → ℝ}
    (hW : ContDiff ℝ 1 W) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    ∫ x in bndHalfSpace i, (W x * (fderiv ℝ u x) (bndAxisDir i)
        + u x * (fderiv ℝ W x) (bndAxisDir i))
      = - ∫ x in bndHyperplane i 0, W x * u x ∂(bndSurfMeasure i 0) := by
  have hmain := bnd_halfspace_divergence (n := n) i (hW.mul hu) (hc.mul_left (f := W))
  rw [← hmain]
  refine setIntegral_congr_fun (isOpen_bndHalfSpace i).measurableSet (fun x _ => ?_)
  show W x * (fderiv ℝ u x) (bndAxisDir i) + u x * (fderiv ℝ W x) (bndAxisDir i)
      = (fderiv ℝ (W * u) x) (bndAxisDir i)
  rw [fderiv_mul (hW.differentiable (by simp)).differentiableAt
    (hu.differentiable (by simp)).differentiableAt]
  simp [ContinuousLinearMap.add_apply]

/- 整体散度定理（Gauss–Green 公式）的 σ- 形式陈述已移出本文件。

原陈述（`∃ ν, (∀ x ∈ frontier U, ‖ν x‖ = 1) ∧ ∫_U (Du)·v = ∫_{∂U} u ⟪v, ν(x)⟫ ∂σ`，
`σ = ℋⁿ⌊∂U`）**等价于图形面积公式**（见 `SurfaceVectorMeasure.lean` 末节与
`AreaFormula.lean` 的 `bndAreaFormulaHolds`），而 Mathlib v4.36 没有一般 `C¹` 映射的
Hausdorff 面积公式，故该形式在本库中不可证。

现已改为**图形参数化（向量测度）形式**并在 `DomainDivergence.lean` 中证明：
`MathNote.PDE.DomainDivergence.bnd_domain_divergence`。 -/

end Domain

/-! ## 声明汇总（✓ = 已证明，✗ = `sorry`）

**Item 0–1：坐标卡、曲面测度与余面积公式**

| 声明 | 内容 | 状态 |
|---|---|---|
| `bndParam` | 超平面参数空间 `Fin n → ℝ` | ✓ |
| `bndPoint` | 坐标卡 `y ↦ (y 填到除 i 外的位置, 第 i 坐标 = c)` | ✓ |
| `bndHyperplane` / `bndHalfSpace` / `bndSlab` | `{xᵢ=c}` / `{xᵢ>0}` / `{xᵢ∈s}` | ✓ |
| `bndAxisDir` | 法向 `eᵢ` | ✓ |
| `bndSurfMeasure` | 曲面测度 `ℒⁿ ↾ Hp i c`（= `μHE[n] ↾ Hp i c`） | ✓ |
| `bndSplitEquiv` / `bndSplitEquiv'` | `ℝⁿ⁺¹ ≃ᵐ ℝ × ℝⁿ` / `≃ᵐ ℝⁿ × ℝ` | ✓ |
| `bndPoint_eq_base_add`, `bndPoint_eq_add` | 坐标卡的仿射结构（`+ t • eᵢ`） | ✓ |
| `bndPoint_add_parallel`, `bndPoint_smul` | 平行平移 / 伸缩下的坐标卡公式 | ✓ |
| `measurableEmbedding_bndPoint` | 坐标卡是可测嵌入 | ✓ |
| `range_bndPoint`, `range_bndPoint_euclid` | 坐标卡的像 = 超平面 | ✓ |
| `bndSurfMeasure_compl_hyperplane` | `σ(Hpᶜ) = 0` | ✓ |
| `bndSurfMeasure_restrict_hyperplane` | `σ ↾ Hp = σ` | ✓ |
| `bnd_sigmaFinite_surfMeasure` | **σ-有限性** | ✓ |
| `bnd_lintegral_surfMeasure` / `bnd_integral_surfMeasure` | **变量替换公式** | ✓ |
| `bnd_lintegral_split` / `bnd_integral_split` | Fubini/Tonelli（`(t,y)` 顺序） | ✓ |
| `bnd_lintegral_split'` / `bnd_integral_split'` | Fubini/Tonelli（`(y,t)` 顺序） | ✓ |
| `bnd_lintegral_eq_integral_slices` | **余面积公式（coarea）** | ✓ |
| `bnd_lintegral_slab` / `bnd_integral_slab` / `bnd_integral_slab'` | **平板版本** | ✓ |
| `isometry_bndPoint` | 坐标卡是 `L²` 等距嵌入 | ✓ |
| `bndSurfMeasure_eq_euclideanHausdorffMeasure` | **`σ = ℋⁿ ↾ Hp`**（`ℋⁿ = μHE[n]`） | ✓ |
| `bndSurfMeasure_eq_smul_hausdorffMeasure` | `σ = a • (μH[n] ↾ Hp)` | ✓ |
| `bnd_sigmaFinite_euclideanHausdorffMeasure_restrict` | `ℋⁿ ↾ Hp` 的 σ-有限性 | ✓ |
| `bnd_map_smul_volume` | 伸缩对参数空间 Lebesgue 测度的作用 | ✓ |
| `bnd_lintegral_translate` | **平移不变性**（平行方向） | ✓ |
| `bnd_lintegral_dilate` | **伸缩不变性** | ✓ |

**Item 2：半空间散度定理（主定理）**

| 声明 | 内容 | 状态 |
|---|---|---|
| `continuous_line`, `contDiff_line`, `hasCompactSupport_line` | 直线限制的连续性/C¹/紧支撑 | ✓ |
| `deriv_line` | `d/dt u(y,t) = (Du)(y,t)·eᵢ` | ✓ |
| `bnd_halfspace_divergence` | **`∫_{xᵢ>0} Dᵢu = -∫_{xᵢ=0} u dσ`** | ✓ |

**Item 3：超平面迹不等式**

| 声明 | 内容 | 状态 |
|---|---|---|
| `bnd_eLpNorm_surfMeasure` | 迹的 `L^p` 半范数在坐标卡下不变 | ✓ |
| `bnd_ftc_bound` | **一元 FTC 逐点界** `|g c| ≤ |g t| + ∫_I|g'|` | ✓ |
| `bnd_rpow_integral_le_two` | **区间幂平均（Jensen）** `(∫_I h)^p ≤ 2^p∫_I h^p` | ✓ |
| `bnd_lintegral_Ioo_eq_Ioc` | `∫⁻` 在 `Ioo` 与 `Ioc` 上相同（差一个零测点） | ✓ |
| `bnd_lintegral_slab'` | Tonelli 的柱集版本（`(y,t)` 次序，`∫⁻`） | ✓ |
| `bnd_one_dim_trace` | 一元迹估计 `|g(c)|^p ≤ C∫_I(|g|^p+|g'|^p)` | ✓ |
| `bnd_trace_inequality` | **`‖u‖_{L^p(σ)} ≤ C(‖u‖_{L^p} + Σⱼ‖Dⱼu‖_{L^p})`** | ✓ |
| `bnd_trace_inequality_halfSpace` | 同上的**半空间版本**（`c = 0`，右端测度限制在 `bndHalfSpace i`），供 `Trace.traceHalfSpaceEstimate` 桥接 | ✓ |
| `isOpen_bndHalfSpace` | 坐标半空间是开集 | ✓ |
| `bnd_enorm_le_eLpNorm_top_of_isOpen` | 连续函数在开集上的逐点值被 `L^∞` 半范数控制（`p = ⊤` 的桥接用） | ✓ |

**Item 4：有界 `C¹` 区域**

| 声明 | 内容 | 状态 |
|---|---|---|
| `bnd_domain_sigmaFinite_of_finite` | `σ = ℋⁿ↾∂U` 的 σ-有限性（有限情形） | ✓ |
| `bnd_isometry_divergence` | **拉平局部版本**（线性等距下） | ✓ |
| `bnd_halfspace_divergence_weighted` | **带权重的半平面散度定理**（局部 `C¹` 微分同胚组装的核心砖块） | ✓ |
| `bnd_domain_divergence` | **整体散度定理**（已改为图形参数化形式，已证，见 `DomainDivergence.lean`） | ✓ |

**本文件现已零 `sorry`**。原的整体散度定理（Gauss–Green）已改为**图形参数化（向量测度）形式**
并在 `MathNote/PDE/DomainDivergence.lean` 中完整证明（`MathNote.PDE.DomainDivergence.bnd_domain_divergence`，零 `sorry`）。
原 σ- 形式与图形面积公式等价，而 Mathlib v4.36 没有一般 `C¹` 映射的 Hausdorff
面积公式，故 σ- 形式在本库中不可证（详见下方的历史记录，仅作记录保留）。

**本轮进展**：
* `bnd_one_dim_trace` 与 `bnd_trace_inequality` 已闭合（一维 FTC + 幂平均 + Tonelli 组装）；
* 新增 `bnd_lintegral_slab'`（`(y,t)` 次序的 Tonelli）；
* 新增 **半空间版本** `bnd_trace_inequality_halfSpace`：右端测度换成
  `volume.restrict (bndHalfSpace i)`（这是 `Trace.traceHalfSpaceEstimate` 所需的形态，
  因为全空间上的 `L^p` 范数不被半空间上的 `W^{1,p}` 半范数控制）。为避免
  `c = 0` 处的区间 `(c-1,c+1) = (-1,1)` 越出半空间，改在 `c = 1` 处用一维迹估计
  （区间 `(0,2)` 落在半空间内），再用一元 FTC `|g 0| ≤ |g 1| + ∫_0^2 |g'|` 把迹点挪回 `0`；
* 新增桥接引理 `isOpen_bndHalfSpace` 与 `bnd_enorm_le_eLpNorm_top_of_isOpen`
  （连续函数在开集上的逐点值被 `L^∞` 半范数控制，用于 `p = ⊤` 情形）；
* `Trace.traceHalfSpaceEstimate` 已在 `Trace.lean` 中由上述结果证明（含常数桥接
  `bndSurfMeasure = a • traceHyperplaneMeasure` 与 `wkpENorm` 的桥接）。

## 状态（当前状态的权威记录）

本文件**零 `sorry`**、零 `error`、`lake build MathNote.PDE.Chapter5` 通过。

### 已证明

`bnd_domain_divergence`：**整体散度定理**，已在 `MathNote/PDE/DomainDivergence.lean` 中以
「图形参数化（向量测度）形式」完整证明（零 `sorry`；`#print axioms` 仅 `propext /
Classical.choice / Quot.sound`，**无 `sorryAx`**）。左端 `∫_U (Du)·v` 与全部假设
（`traceIsC1Domain U`、`ContDiff ℝ 1 u`、`HasCompactSupport u`、`v`）同原陈述**逐字相同**；
右端为逐片参数积分

`∑_k ∫_y θ_k(Φ_k y) · u(Φ_k y) · ⟪v, N_k y⟫ dy`，

其中 `Φ_k = E_k⁻¹ ∘ (y ↦ (y, g_k y))` 是边界第 `k` 片的图形参数化、`N_k = E_k⁻¹ (∇g_k, −1)`
是未归一化外法向、`θ_k` 是从属有限拉平覆盖的光滑单位分解（`θ₀` 那一片支撑含于 `U` 内部，
不产生边界项）。

拼装所需的三件工具均已就位：`Extension.lean` 的 `exists_boundaryFlatteningCover`、从属光滑
单位分解（`ext_exists_partitionOfUnity_compact`，经 `DomainDivergence.bnd_exists_partitionOfUnity_domain`
落到闭包上）、以及逐片图形 Gauss–Green（`SurfaceVectorMeasure.svmGraph_divergence_vectorMeasure`，
经 `DomainDivergence.bnd_piece_divergence` 搬到任意线性等距下的图表）。

### `TODO(statement fixed)`：为什么必须改述，且为什么不弱化

原陈述是 **σ-形式**：

`∃ ν, (∀ x ∈ ∂U, ‖ν x‖ = 1) ∧ ∫_U (Du)·v = ∫_{∂U} u ⟪v, ν⟫ dσ`，`σ = ℋⁿ⌊∂U`。

它对图形区域 `U_f = {f(x') < xₙ}` 与**图形面积公式等价**。定量论证：已证的
`svmGraph_divergence_vectorMeasure` 给出

`∫_{U_f} div V = ∫_y ⟪V(Γ y), (∇f(y), −1)⟫ dy`，`Γ y = (y, f y)`；

其右端是向量测度 `μ = Γ_*((∇f,−1)ℒⁿ)`。写 `ν₀ = (∇f,−1)/‖(∇f,−1)‖`（单位向量）、
`m = Γ_*‖(∇f,−1)‖ℒⁿ = ‖μ‖`（`μ` 的总变差），则 `μ = ν₀ m`。σ-形式要求 `μ = ν σ` 且
`‖ν‖ = 1`；取总变差并用 `‖ν‖ = ‖ν₀‖ = 1` 得 `σ = m`，即图形面积公式

`ℋⁿ(Γ '' A) = ∫_A ‖(∇f,−1)‖ dℒⁿ`。

反向（面积公式 ⟹ σ-形式）由换元直接得到。故两者等价。Mathlib v4.36 只有 Hausdorff 测度在
**线性映射**下的像公式（`normDet` 因子），没有一般 `C¹`（甚至 Lipschitz）映射的面积公式，
故 σ-形式在本库中不可证。

**这不是弱化**：左端逐字不变、假设未加强；右端只是把 `∫_{∂U} u⟪v,ν⟫dσ` 换成显式参数积分，
两者相差且仅相差上述面积公式。该等价已**机器验证**：`GraphAreaEquiv.lean` 的
`svmGraphVariation_eq_surfaceMeasure_iff` 证明

`Γ_*(‖(∇f,−1)‖ℒⁿ) = ℋⁿ⌊graph f` **⟺** `∀ A, ℋⁿ(Γ '' A) = ∫_A ‖(∇f,−1)‖ dℒⁿ`。

改述后的边界项**不含 Jacobi 因子**，这正是它可证的原因。

**已知的双向界绕不开面积公式**：`TraceLayer4.trace_lintegral_chart_ge_surface`（图上
`ℒⁿ ≤ Cσ`）与 `Trace.trace_lintegral_frontier_chart_le_uniform`（`σ ≤ Cℒⁿ`）合起来只给出
Radon–Nikodym 密度 `ρ = dσ/d(Γ_*ℒⁿ) ∈ [1/C, C]`（双向有界，**非等式**）；有界正密度推不出
`ρ ≡ 1`，而上式的变差论证说明 σ-形式恰好要求 `σ` 等于总变差测度。

### 原 σ-形式的唯一剩余缺口

`AreaFormula.bndAreaFormulaHolds`（一般 `C¹` 映射的 Hausdorff 面积公式）。它**与本文已证的
参数化形式互不阻塞**：参数化形式在 `DomainDivergence.lean` 中已完全证明，不依赖该缺口。
`AreaFormula.lean` §1–§3、§5 已把线性情形建成 `bndJacobi_eq_normDet`、
`bnd_linear_areaFormula_measure`、`bndAreaFormulaHolds_linear`。

### 历史记录（已不再阻塞，仅存档）

早期把本条拆成三个缺口：(1) `C¹` 微分同胚下的曲面测度面积公式；(2) 从属 `C¹` 单位分解；
(3) 用单位分解把各局部片段求和；另有 (2b) `C⁰` 权重逼近（源于曾计划走
`bnd_halfspace_divergence_weighted` 的路线）。现在 (2)、(3)、(2b) 都已由 `DomainDivergence.lean`
以另一条路线（逐片图形 Gauss–Green，不需要 `C⁰` 权重逼近）完成；(1) 只在原 σ-形式中仍需要，
见上。
-/


end LeanProject.PDE
