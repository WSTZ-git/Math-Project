import Mathlib
import MathNote.PDE.WeakDeriv.WeakDerivOn
import MathNote.PDE.WeakDeriv.WkpNormLoc
import MathNote.PDE.WeakDeriv.WkpNorm

/-!
# `proposition:ch05-复合Wkp` 的 `k = 1` 情形（一般 `u ∈ W^{1,p}`）

对应 LaTeX：`Chapter-05/section-03.tex`，`proposition:ch05-复合Wkp`（:1791）。

## 结论

设 `W = Φ.source`、`B = Φ.target`，`Φ` 与 `Φ.symm` 均为 `C¹`，`1 ≤ p < ∞`，
`u ∈ W^{1,p}(B)`。则 `u∘Φ ∈ W^{1,p}(W)`，且逐多重指标给出弱导数公式
`D_i(u∘Φ) = Σ_k (D_k u)(Φ·)·D_iΦ_k`。

由于 `OpenPartialHomeomorph` 的强制转型在 `source` 外取**无用值**（`junk value`），
`u∘Φ` 在 `W` 外无法控制，故结论用本库的**内蕴**编码 `extMemWkpOnLoc p 1 Φ.source`
（检验函数的 `tsupport` 含于 `Φ.source` 的局部弱导数），而不是要求全空间弱导数的
`MemWkpOn`。二者在 `W` 上定义同一个 `W^{1,p}(W)`；`MemWkpOn ⟹ extMemWkpOnLoc`
（`extMemWkpOnLoc.of_memWkpOn`），反向一般不真（见 `WkpComplete.lean` 文件头）。

## 状态：`k = 1` 已证，`k ≥ 2` 未证

本文件只处理 `k = 1`。主定理 `extMemWkpOnLoc.comp_one_of_memWkp` 给出一般
`u ∈ W^{1,p}(B)`（**不要求** `u` 光滑）的成员性与弱导数链式法则，
`wkpENormLoc_comp_one_le` 给出 `(eq:ch05-复合估计)` 在 `k = 1` 时的显式常数版本
`‖u∘Φ‖_{W^{1,p}(W)} ≤ (C^{1/p} + n·M·C^{1/p})·‖u‖_{W^{1,p}(B)}`。

**`k ≥ 2` 待一般 Faà di Bruno 公式**：本库 `FaDiBruno.lean` 只证了 `|α| = 1`
（`iterDeriv_one_comp`），`SecondOrder.lean` 的 `comp_two_of_contDiff` 只有 `k = 2`
且要求 `u` 整体光滑。补齐 `k ≥ 2` 至少还需要：

1. **一般 Faà di Bruno 恒等式**（`(eq:ch05-复合显式)`，`|α| ≥ 2`）及其弱导数形式；
2. **`HasWeakDerivMulti` 层面的高阶链式法则**（把 `k = 1` 的局部链式法则沿方向迭代，
   需要高阶乘积法则）；
3. **高阶逼近的统一定界**（`exists_contDiffOn_approx_memWkp` 只给 `ContDiffOn ℝ ⊤ B uₘ`，
   逐阶 `Lᵖ` 收敛需要一致的范数估计）；
4. **`D^αΦ`（`2 ≤ |α| ≤ k`）的有界性输入**及相应的逐项 `Lᵖ` 换元估计。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 工具 -/

/-- **紧集上的光滑截断**：`K` 紧、`U` 开、`K ⊆ U` 时，存在 `θ ∈ C_c^∞` 使
`θ = 1` 于 `K`、`tsupport θ ⊆ U`。 -/
theorem ext_exists_contDiff_tsupport_subset_compact
    {K U : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ U ∧ ∀ x ∈ K, θ x = 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨f, hfcd, -, hfsupp, hfone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) (s := Metric.thickening (δ/2) K)
      (t := K) Metric.isOpen_thickening hK.isClosed
      (Metric.self_subset_thickening (by linarith) K)
  refine ⟨f, hfcd, ?_, ?_, fun x hx => (hfone x).mp hx⟩
  · rw [HasCompactSupport, tsupport, hfsupp]
    exact (hK.isBounded.thickening).isCompact_closure
  · rw [tsupport, hfsupp]
    exact (Metric.closure_thickening_subset_cthickening _ _).trans
      ((Metric.cthickening_mono (by linarith : δ / 2 ≤ δ) K).trans hδU)

/-- 若 `f` 在 `x` 的邻域内恒等于常数 `c`，则 `fderiv f x = 0`。 -/
theorem ext_fderiv_eq_zero_of_eventuallyEq_const
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : f =ᶠ[𝓝 x] fun _ => c) : fderiv ℝ f x = 0 := by
  have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin n) => c)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x := hasFDerivAt_const c x
  have h2 : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
    h1.congr_of_eventuallyEq h
  rw [h2.fderiv]

/-! ## 2. 局部链式法则（弱导数恒等式） -/

/-- **`k = 1` 的局部链式法则**：`u ∈ W^{1,p}(B)`、`Φ` 为 `C¹` 微分同胚时，
`u∘Φ` 在 `Φ.source` 上有局部弱导数
`D_i(u∘Φ)(x) = Σ_k (D_k u)(Φ x)·(D_iΦ(x))_k`。

证明：对每个试验函数 `φ`（`tsupport φ ⊆ Φ.source`）取紧集 `tsupport φ` 上的光滑截断
`θ`（`θ = 1` 于 `tsupport φ`、`tsupport θ ⊆ Φ.source`），则 `θ·(u∘Φ)` 在全空间有弱导数
（`ext_hasWeakDeriv_mul_comp_of_memWkp`），把它作用到 `φ` 上，再用「`φ` 的支撑上
`θ ≡ 1`、`fderiv θ = 0`」消去 `θ` 即得。 -/
theorem ext_hasWeakDerivOn_comp_of_memWkp
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ 1 (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (huLp : MemLp u p (volume.restrict Φ.target))
    {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ k, HasWeakDerivMulti u [k] (g k))
    (hgp : ∀ k, MemLp (g k) p (volume.restrict Φ.target)) (i : Fin n) :
    extHasWeakDerivOn (fun x => u (Φ x))
      (fun x => ∑ k, g k (Φ x) * ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k)
      Φ.source i := by
  classical
  intro φ hφ hc hsub
  set G : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => ∑ k, g k (Φ x) * ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k with hG
  -- 截断函数
  obtain ⟨θ, hθcd, hθc, hθs, hθone⟩ :=
    ext_exists_contDiff_tsupport_subset_compact hc.isCompact Φ.open_source hsub
  -- 截断后的全空间弱导数
  have hweak := ext_hasWeakDeriv_mul_comp_of_memWkp (Ω := Φ.source) (W := Φ.target)
    Φ.open_source Φ.open_target Φ (subset_refl _) hΦ hΦsymm
    (by rw [OpenPartialHomeomorph.image_source_eq_target]) (subset_refl _)
    hC hCtop hfinT hp1 hp huLp hg hgp hθcd hθc hθs i
  have hInt := hweak.integral_eq_neg hφ hc
  -- 第一处：`tsupport φ` 上 `θ = 1`
  have hpt1 : ∀ x, (θ x * u (Φ x)) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = u (Φ x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · rw [hθone x hx, one_mul]
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hev : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hd : (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
        rw [ext_fderiv_eq_zero_of_eventuallyEq_const hev]; rfl
      rw [hd, mul_zero, mul_zero]
  -- 第二处：`φ ≠ 0` 处 `θ = 1` 且 `fderiv θ = 0`
  have hpt2 : ∀ x, (θ x * G x + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u (Φ x)) * φ x
      = G x * φ x := by
    intro x
    by_cases hx : φ x = 0
    · rw [hx, mul_zero, mul_zero]
    · have hxsupp : x ∈ Function.support φ := by simpa [Function.mem_support] using hx
      have hxint : x ∈ interior (tsupport φ) :=
        interior_maximal (subset_tsupport φ) hφ.continuous.isOpen_support hxsupp
      have hK : interior (tsupport φ) ⊆ tsupport φ := interior_subset
      have hev : θ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
        filter_upwards [isOpen_interior.mem_nhds hxint] with y hy
        exact hθone y (hK hy)
      have hdθ : (fderiv ℝ θ x) (EuclideanSpace.single i 1) = 0 := by
        rw [ext_fderiv_eq_zero_of_eventuallyEq_const hev]; rfl
      rw [hdθ, zero_mul, add_zero, hθone x (hK hxint), one_mul]
  have hLHS : ∫ x, (θ x * u (Φ x)) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x, u (Φ x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
    integral_congr_ae (Filter.Eventually.of_forall hpt1)
  have hRHS : ∫ x, (θ x * G x + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u (Φ x)) * φ x
      = ∫ x, G x * φ x :=
    integral_congr_ae (Filter.Eventually.of_forall hpt2)
  rw [hLHS, hRHS] at hInt
  simpa only [hG] using hInt

/-! ## 3. 逆映射的逐点可微性 -/

/-- `C¹` 微分同胚的逆映射在 `Φ.target` 上逐点可微（`HasFDerivAt` 形式）。 -/
theorem ext_hasFDerivAt_symm_of_contDiffOn
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target) :
    ∀ y ∈ Φ.symm.source, HasFDerivAt (⇑Φ.symm) (fderiv ℝ (⇑Φ.symm) y) y := by
  intro y hy
  have hy' : y ∈ Φ.target := by rwa [Φ.symm_source] at hy
  exact ((hΦsymm.contDiffAt (Φ.open_target.mem_nhds hy')).differentiableAt (by simp)).hasFDerivAt

/-! ## 4. 候选导数的 `Lᵖ` 归属 -/

/-- **候选导数属于 `Lᵖ(W)`**：`Σ_k (D_k u)(Φ·)·(D_iΦ)_k ∈ Lᵖ(Φ.source)`。

逐项拆开：`(D_iΦ)_k` 在 `Φ.source` 上有界（`M`），故
`‖(D_k u)(Φ·)·(D_iΦ)_k‖_{Lᵖ(W)} ≤ M·‖(D_k u)∘Φ‖_{Lᵖ(W)} ≤ M·C^{1/p}‖D_k u‖_{Lᵖ(B)}`，
再用有限和的次可加性。 -/
theorem ext_memLp_comp_fderiv_sum
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source) (volume.restrict Φ.target))
    (hdet : ∀ y ∈ Φ.symm.source, HasFDerivAt (⇑Φ.symm) (fderiv ℝ (⇑Φ.symm) y) y)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hΦ : ContDiffOn ℝ 1 (⇑Φ) Φ.source)
    {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgp : ∀ k, MemLp (g k) p (volume.restrict Φ.target))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Φ.source, ∀ k : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single k 1)‖ ≤ M)
    (i : Fin n) :
    MemLp (fun x => ∑ k, g k (Φ x) * ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k)
      p (volume.restrict Φ.source) := by
  classical
  have hcoord : ∀ (k : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
      |((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k| ≤ M := by
    intro k x hx
    have h := PiLp.norm_apply_le (p := 2)
      ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)) k
    rw [Real.norm_eq_abs] at h
    exact h.trans (hM x hx i)
  have hck : ∀ k : Fin n, AEStronglyMeasurable
      (fun x => ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k)
      (volume.restrict Φ.source) := by
    intro k
    exact (ext_continuousOn_fderiv_coord Φ.open_source hΦ i k).aestronglyMeasurable
      Φ.open_source.measurableSet
  have hmem : ∀ k : Fin n, MemLp (fun x =>
      ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k * g k (Φ x))
      p (volume.restrict Φ.source) := by
    intro k
    have hcomp : MemLp (fun x => g k (Φ x)) p (volume.restrict Φ.source) := by
      refine lt_of_le_of_lt
        (ext_eLpNorm_comp_le Φ hqmp hdet hC hCtop hp0 hp (hgp k).aestronglyMeasurable) ?_
      exact ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCtop) (hgp k).eLpNorm_lt_top
    exact ext_memLp_mul_of_abs_le hM0 hcomp (hck k)
      (by
        filter_upwards [ae_restrict_mem Φ.open_source.measurableSet] with x hx
        exact hcoord k x hx)
  have hstep : MemLp (∑ k : Fin n, fun x =>
      ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k * g k (Φ x))
      p (volume.restrict Φ.source) := by
    refine lt_of_le_of_lt (eLpNorm_sum_le (p := p) (μ := volume.restrict Φ.source)
      (f := fun k x => ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k * g k (Φ x))
      (s := Finset.univ) hp1) ?_
    rw [ENNReal.sum_lt_top]
    intro k _
    exact (hmem k).eLpNorm_lt_top
  refine MemLp.ae_eq (Filter.Eventually.of_forall fun x => ?_) hstep
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-! ## 5. 主定理：`k = 1`、一般 `u ∈ W^{1,p}(B)` -/

/-- **`proposition:ch05-复合Wkp` 的 `k = 1` 情形（一般 `u ∈ W^{1,p}(B)`）。

设 `Φ : W → B` 是 `C¹` 微分同胚（`W = Φ.source`、`B = Φ.target`），`1 ≤ p < ∞`，
`u ∈ W^{1,p}(B)`。则 `u∘Φ ∈ W^{1,p}(W)`，且对每个 `i`
`D_i(u∘Φ)(x) = Σ_k (D_k u)(Φ x)·(D_iΦ(x))_k` 在 `W` 上弱意义下成立。

结论用局部（`tsupport ⊆ W` 的试验函数）编码 `extMemWkpOnLoc`，理由见文件头：
`OpenPartialHomeomorph` 在 `source` 外取无用值，故 `u∘Φ` 在 `W` 外的行为不可控，
全空间弱导数形式 `MemWkpOn p 1 W (u∘Φ)` 一般不成立。

**范围**：`k = 1` 已证（一般 `u ∈ W^{1,p}(B)`，不要求 `u` 光滑）；
`k ≥ 2` 待一般 Faà di Bruno（`FaDiBruno.lean` 只有 `|α| = 1`，见文件头「状态」节）。 -/
theorem extMemWkpOnLoc.comp_one_of_memWkp
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ 1 (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 Φ.target u)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Φ.source, ∀ k : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single k 1)‖ ≤ M) :
    extMemWkpOnLoc p 1 Φ.source (fun x => u (Φ x)) := by
  classical
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  have hdet := ext_hasFDerivAt_symm_of_contDiffOn Φ hΦsymm
  have hqmp := ext_quasiMeasurePreserving_chart Φ hdet
  have hder : ∀ k : Fin n, ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      HasWeakDerivMulti u [k] g ∧ MemLp g p (volume.restrict Φ.target) :=
    fun k => hu [k] (by simp)
  choose g hg hgp using hder
  have huLp : MemLp u p (volume.restrict Φ.target) := by
    obtain ⟨g0, hg0, h0⟩ := hu [] (by simp)
    rwa [show g0 = u from hg0] at h0
  have hucomp : MemLp (fun x => u (Φ x)) p (volume.restrict Φ.source) := by
    refine lt_of_le_of_lt
      (ext_eLpNorm_comp_le Φ hqmp hdet hC hCtop hp0 hp huLp.aestronglyMeasurable) ?_
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCtop)
      huLp.eLpNorm_lt_top
  refine extMemWkpOnLoc_one hucomp (fun i => ?_)
  exact ⟨fun x => ∑ k, g k (Φ x) * ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k,
    ext_hasWeakDerivOn_comp_of_memWkp Φ hΦ hΦsymm hC hCtop hfinT hp1 hp huLp hg hgp i,
    ext_memLp_comp_fderiv_sum Φ hqmp hdet hC hCtop hp0 hp1 hp hΦ hgp hM0 hM i⟩

/-! ## 6. 半范数的展开 -/

/-- 长度不超过 `1` 的方向列表恰为 `[]` 与所有 `[i]`。 -/
theorem listsUpTo_one_eq :
    listsUpTo (n := n) 1 = insert [] (Finset.univ.image (fun i : Fin n => [i])) := by
  ext l
  rw [mem_listsUpTo]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    match l with
    | [] => exact Or.inl rfl
    | [i] => exact Or.inr ⟨i, rfl⟩
    | _ :: _ :: _ => simp at h
  · rintro (rfl | ⟨i, rfl⟩)
    · simp
    · simp

/-- `listsUpTo 1` 上的求和展开为「零阶项 + 一阶项之和」。 -/
theorem sum_listsUpTo_one {A : Type*} [AddCommMonoid A] (f : List (Fin n) → A) :
    ∑ l ∈ listsUpTo (n := n) 1, f l = f [] + ∑ i : Fin n, f [i] := by
  rw [listsUpTo_one_eq, Finset.sum_insert (by simp)]
  congr 1
  rw [Finset.sum_image]
  intro i _ j _ hij
  simpa using hij

/-- `MemWkpOn` 的**统一代表**：对每个方向列表取 `Classical.choose`，长度越界时取 `0`。
引入它是为了消去 `wkpENorm` 定义中依附于 `Finset.attach` 的证明项。 -/
noncomputable def wkpRep {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k Ω u) (l : List (Fin n)) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  if hl : l.length ≤ k then Classical.choose (h l hl) else 0

theorem wkpRep_spec {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k Ω u) {l : List (Fin n)}
    (hl : l.length ≤ k) :
    HasWeakDerivMulti u l (wkpRep h l) ∧ MemLp (wkpRep h l) p (volume.restrict Ω) := by
  rw [wkpRep, dite_eq_left hl]
  exact Classical.choose_spec (h l hl)

/-- `wkpENorm` 写成对 `listsUpTo` 的普通求和。 -/
theorem wkpENorm_eq_sum_rep {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k Ω u) :
    wkpENorm p k Ω u h
      = ∑ l ∈ listsUpTo (n := n) k, eLpNorm (wkpRep h l) p (volume.restrict Ω) := by
  rw [wkpENorm]
  refine (Finset.sum_congr rfl ?_).trans (Finset.sum_attach (listsUpTo (n := n) k)
    (fun l => eLpNorm (wkpRep h l) p (volume.restrict Ω)))
  intro is _
  rw [wkpRep, dite_eq_left (mem_listsUpTo.mp is.2)]

/-- **`k = 1` 的局部半范数展开**：`‖u‖ = ‖u‖_{Lᵖ} + Σ_i ‖D_i u‖_{Lᵖ}`。 -/
theorem wkpENormLocJet_one_eq {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p 1 Ω u) :
    wkpENormLocJet p 1 Ω J = eLpNorm (J.jet []) p (volume.restrict Ω)
      + ∑ i : Fin n, eLpNorm (J.jet [i]) p (volume.restrict Ω) := by
  rw [wkpENormLocJet,
    sum_listsUpTo_one (f := fun l => eLpNorm (J.jet l) p (volume.restrict Ω))]

/-- **单个一阶分量的 `Lᵖ` 估计**：
`‖Σ_k (D_k u)(Φ·)(D_iΦ)_k‖_{Lᵖ(W)} ≤ n·M·C^{1/p}·Σ_k ‖D_k u‖_{Lᵖ(B)}`。 -/
theorem ext_eLpNorm_comp_fderiv_sum_le
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source) (volume.restrict Φ.target))
    (hdet : ∀ y ∈ Φ.symm.source, HasFDerivAt (⇑Φ.symm) (fderiv ℝ (⇑Φ.symm) y) y)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hΦ : ContDiffOn ℝ 1 (⇑Φ) Φ.source)
    {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgp : ∀ k, MemLp (g k) p (volume.restrict Φ.target))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Φ.source, ∀ k : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single k 1)‖ ≤ M)
    (i : Fin n) :
    eLpNorm (fun x => ∑ k, g k (Φ x) * ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k)
      p (volume.restrict Φ.source)
      ≤ (ENNReal.ofReal M * C ^ (1 / p.toReal))
          * ∑ k, eLpNorm (g k) p (volume.restrict Φ.target) := by
  classical
  set μ := volume.restrict Φ.source with hμ
  have hcoord : ∀ (k : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
      |((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k| ≤ M := by
    intro k x hx
    have h := PiLp.norm_apply_le (p := 2)
      ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)) k
    rw [Real.norm_eq_abs] at h
    exact h.trans (hM x hx i)
  have hck : ∀ k : Fin n, AEStronglyMeasurable
      (fun x => ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k) μ := by
    intro k
    exact (ext_continuousOn_fderiv_coord Φ.open_source hΦ i k).aestronglyMeasurable
      Φ.open_source.measurableSet
  have hcomp : ∀ k : Fin n, MemLp (fun x => g k (Φ x)) p μ := by
    intro k
    refine lt_of_le_of_lt
      (ext_eLpNorm_comp_le Φ hqmp hdet hC hCtop hp0 hp (hgp k).aestronglyMeasurable) ?_
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCtop)
      (hgp k).eLpNorm_lt_top
  -- 逐项：`‖c_k·(g_k∘Φ)‖ ≤ M ‖g_k∘Φ‖`
  have hterm : ∀ k : Fin n,
      eLpNorm (fun x => ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k * g k (Φ x))
        p μ ≤ ENNReal.ofReal M * C ^ (1 / p.toReal)
          * eLpNorm (g k) p (volume.restrict Φ.target) := by
    intro k
    have hbdd : ∀ᵐ x ∂μ, |((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k| ≤ M := by
      filter_upwards [ae_restrict_mem Φ.open_source.measurableSet] with x hx
      exact hcoord k x hx
    have hstep : eLpNorm (fun x =>
        ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k * g k (Φ x)) p μ
        ≤ eLpNorm (M • fun x => g k (Φ x)) p μ := by
      apply eLpNorm_mono_ae ((hck k).mul (hcomp k).aestronglyMeasurable)
      filter_upwards [hbdd] with x hx
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg hM0]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    calc eLpNorm (fun x =>
          ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k * g k (Φ x)) p μ
        ≤ eLpNorm (M • fun x => g k (Φ x)) p μ := hstep
      _ = ENNReal.ofReal M * eLpNorm (fun x => g k (Φ x)) p μ := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM0]
      _ ≤ ENNReal.ofReal M * (C ^ (1 / p.toReal) * eLpNorm (g k) p (volume.restrict Φ.target)) := by
          gcongr
          exact ext_eLpNorm_comp_le Φ hqmp hdet hC hCtop hp0 hp (hgp k).aestronglyMeasurable
      _ = ENNReal.ofReal M * C ^ (1 / p.toReal) * eLpNorm (g k) p (volume.restrict Φ.target) := by
          ring
  -- 求和
  have hfun : (fun x => ∑ k, g k (Φ x) * ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k)
      = ∑ k : Fin n, fun x =>
          ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k * g k (Φ x) := by
    funext x
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hfun]
  calc eLpNorm (∑ k : Fin n, fun x =>
        ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k * g k (Φ x)) p μ
      ≤ ∑ k : Fin n, eLpNorm (fun x =>
          ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k * g k (Φ x)) p μ :=
        eLpNorm_sum_le hp1
    _ ≤ ∑ _k : Fin n, ENNReal.ofReal M * C ^ (1 / p.toReal)
          * eLpNorm (g _k) p (volume.restrict Φ.target) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (ENNReal.ofReal M * C ^ (1 / p.toReal))
          * ∑ k, eLpNorm (g k) p (volume.restrict Φ.target) := by
        rw [← Finset.mul_sum]

/-- **`k = 1` 的显式范数估计（分量形式）**。

`‖u∘Φ‖_{Lᵖ(W)} + Σ_i ‖D_i(u∘Φ)‖_{Lᵖ(W)}
 ≤ (C^{1/p} + n·M·C^{1/p})·(‖u‖_{Lᵖ(B)} + Σ_k ‖D_k u‖_{Lᵖ(B)})`。

这正是 `(eq:ch05-复合估计)` 在 `k = 1` 时的内容（`‖·‖_{W^{1,p}}` 是各分量 `Lᵖ` 范数之和），
常数只依赖 `n, M, C, p`（`C` 是逆映射 Jacobi 行列式的 `L^∞` 界）。 -/
theorem ext_eLpNorm_comp_one_sum_le
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source) (volume.restrict Φ.target))
    (hdet : ∀ y ∈ Φ.symm.source, HasFDerivAt (⇑Φ.symm) (fderiv ℝ (⇑Φ.symm) y) y)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hΦ : ContDiffOn ℝ 1 (⇑Φ) Φ.source)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (huLp : MemLp u p (volume.restrict Φ.target))
    {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgp : ∀ k, MemLp (g k) p (volume.restrict Φ.target))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Φ.source, ∀ k : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single k 1)‖ ≤ M) :
    eLpNorm (fun x => u (Φ x)) p (volume.restrict Φ.source)
      + ∑ i : Fin n, eLpNorm (fun x =>
          ∑ k, g k (Φ x) * ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k)
          p (volume.restrict Φ.source)
    ≤ (C ^ (1 / p.toReal) + (n : ℝ≥0∞) * (ENNReal.ofReal M * C ^ (1 / p.toReal)))
        * (eLpNorm u p (volume.restrict Φ.target)
          + ∑ k, eLpNorm (g k) p (volume.restrict Φ.target)) := by
  classical
  set S : ℝ≥0∞ := ∑ k, eLpNorm (g k) p (volume.restrict Φ.target) with hS
  set A : ℝ≥0∞ := ENNReal.ofReal M * C ^ (1 / p.toReal) with hA
  have h0 : eLpNorm (fun x => u (Φ x)) p (volume.restrict Φ.source)
      ≤ C ^ (1 / p.toReal) * eLpNorm u p (volume.restrict Φ.target) :=
    ext_eLpNorm_comp_le Φ hqmp hdet hC hCtop hp0 hp huLp.aestronglyMeasurable
  have h1 : ∑ i : Fin n, eLpNorm (fun x =>
        ∑ k, g k (Φ x) * ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k)
        p (volume.restrict Φ.source)
      ≤ (n : ℝ≥0∞) * A * S := by
    calc ∑ i : Fin n, eLpNorm (fun x =>
          ∑ k, g k (Φ x) * ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k)
          p (volume.restrict Φ.source)
        ≤ ∑ _i : Fin n, A * S := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (ext_eLpNorm_comp_fderiv_sum_le Φ hqmp hdet hC hCtop hp0 hp1 hp hΦ hgp
            hM0 hM i).trans_eq ?_
          rw [hA, hS]
      _ = (n : ℝ≥0∞) * A * S := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc eLpNorm (fun x => u (Φ x)) p (volume.restrict Φ.source)
        + ∑ i : Fin n, eLpNorm (fun x =>
            ∑ k, g k (Φ x) * ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k)
            p (volume.restrict Φ.source)
      ≤ C ^ (1 / p.toReal) * eLpNorm u p (volume.restrict Φ.target)
          + (n : ℝ≥0∞) * A * S := add_le_add h0 h1
    _ ≤ (C ^ (1 / p.toReal) + (n : ℝ≥0∞) * A)
          * (eLpNorm u p (volume.restrict Φ.target) + S) := by
        rw [add_mul]
        exact add_le_add
          (mul_le_mul' (le_refl (C ^ (1 / p.toReal))) (le_add_right le_rfl))
          (mul_le_mul' (le_refl ((n : ℝ≥0∞) * A)) (le_add_left le_rfl))
    _ = (C ^ (1 / p.toReal) + (n : ℝ≥0∞) * (ENNReal.ofReal M * C ^ (1 / p.toReal)))
          * (eLpNorm u p (volume.restrict Φ.target)
            + ∑ k, eLpNorm (g k) p (volume.restrict Φ.target)) := by
        rw [hA, hS]

/-! ## 7. 射流形式与 `W^{1,p}` 范数估计 -/

/-- **复合函数的 `W^{1,p}` 射流**（`k = 1`）：零阶取 `u∘Φ`，一阶取链式法则的候选导数
`D_i(u∘Φ) = Σ_k (D_k u)(Φ·)·(D_iΦ)_k`。 -/
noncomputable def extCompJet
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ 1 (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 Φ.target u)
    {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ k, HasWeakDerivMulti u [k] (g k))
    (hgp : ∀ k, MemLp (g k) p (volume.restrict Φ.target))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Φ.source, ∀ k : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single k 1)‖ ≤ M) :
    ExtWkpJet p 1 Φ.source (fun x => u (Φ x)) where
  jet is := match is with
    | [] => fun x => u (Φ x)
    | [i] => fun x => ∑ k, g k (Φ x) * ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k
    | _ => 0
  nil := rfl
  memLp is his := by
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
    have hdet := ext_hasFDerivAt_symm_of_contDiffOn Φ hΦsymm
    have hqmp := ext_quasiMeasurePreserving_chart Φ hdet
    have huLp : MemLp u p (volume.restrict Φ.target) := by
      obtain ⟨g0, hg0, h0⟩ := hu [] (by simp)
      rwa [show g0 = u from hg0] at h0
    match is with
    | [] =>
        exact lt_of_le_of_lt
          (ext_eLpNorm_comp_le Φ hqmp hdet hC hCtop hp0 hp huLp.aestronglyMeasurable)
          (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCtop)
            huLp.eLpNorm_lt_top)
    | [i] => exact ext_memLp_comp_fderiv_sum Φ hqmp hdet hC hCtop hp0 hp1 hp hΦ hgp hM0 hM i
    | _ :: _ :: _ => simp only [List.length_cons] at his; omega
  step is i his := by
    have hdet := ext_hasFDerivAt_symm_of_contDiffOn Φ hΦsymm
    have huLp : MemLp u p (volume.restrict Φ.target) := by
      obtain ⟨g0, hg0, h0⟩ := hu [] (by simp)
      rwa [show g0 = u from hg0] at h0
    match is with
    | [] =>
        exact ext_hasWeakDerivOn_comp_of_memWkp Φ hΦ hΦsymm hC hCtop hfinT hp1 hp huLp hg hgp i
    | _ :: _ => simp only [List.length_cons] at his; omega

/-- `extCompJet` 的零阶分量是 `u∘Φ`。 -/
@[simp] theorem extCompJet_jet_nil
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ 1 (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 Φ.target u)
    {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ k, HasWeakDerivMulti u [k] (g k))
    (hgp : ∀ k, MemLp (g k) p (volume.restrict Φ.target))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Φ.source, ∀ k : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single k 1)‖ ≤ M) :
    (extCompJet Φ hΦ hΦsymm hC hCtop hfinT hp1 hp hu hg hgp hM0 hM).jet []
      = fun x => u (Φ x) := rfl

/-- `extCompJet` 的一阶分量是链式法则的候选导数。 -/
@[simp] theorem extCompJet_jet_cons
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ 1 (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 Φ.target u)
    {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ k, HasWeakDerivMulti u [k] (g k))
    (hgp : ∀ k, MemLp (g k) p (volume.restrict Φ.target))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Φ.source, ∀ k : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single k 1)‖ ≤ M)
    (i : Fin n) :
    (extCompJet Φ hΦ hΦsymm hC hCtop hfinT hp1 hp hu hg hgp hM0 hM).jet [i]
      = fun x => ∑ k, g k (Φ x) * ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k := rfl

/-- **`proposition:ch05-复合Wkp` 的 `k = 1` 范数估计**（`(eq:ch05-复合估计)`）：

`‖u∘Φ‖_{W^{1,p}(W)} ≤ (C^{1/p} + n·M·C^{1/p})·‖u‖_{W^{1,p}(B)}`，

其中 `C` 是逆映射 Jacobi 行列式的 `L^∞` 界、`M` 是 `DΦ` 的界。
常数只依赖 `n, M, C, p`（与 `u` 无关）。 -/
theorem wkpENormLoc_comp_one_le
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ 1 (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 Φ.target u)
    (hcomp : extMemWkpOnLoc p 1 Φ.source (fun x => u (Φ x)))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Φ.source, ∀ k : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single k 1)‖ ≤ M) :
    wkpENormLoc p 1 Φ.source (fun x => u (Φ x)) hcomp
      ≤ (C ^ (1 / p.toReal) + (n : ℝ≥0∞) * (ENNReal.ofReal M * C ^ (1 / p.toReal)))
          * wkpENorm p 1 Φ.target u hu := by
  classical
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  have hdet := ext_hasFDerivAt_symm_of_contDiffOn Φ hΦsymm
  have hqmp := ext_quasiMeasurePreserving_chart Φ hdet
  have hder : ∀ k : Fin n, ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      HasWeakDerivMulti u [k] g ∧ MemLp g p (volume.restrict Φ.target) :=
    fun k => hu [k] (by simp)
  choose g hg hgp using hder
  have huLp : MemLp u p (volume.restrict Φ.target) := by
    obtain ⟨g0, hg0, h0⟩ := hu [] (by simp)
    rwa [show g0 = u from hg0] at h0
  -- 右端（`B` 侧）的半范数展开
  have hRHS : wkpENorm p 1 Φ.target u hu
      = eLpNorm u p (volume.restrict Φ.target)
        + ∑ k : Fin n, eLpNorm (g k) p (volume.restrict Φ.target) := by
    rw [wkpENorm_eq_sum_rep, sum_listsUpTo_one
      (f := fun l => eLpNorm (wkpRep hu l) p (volume.restrict Φ.target))]
    congr 1
    · rw [show wkpRep hu [] = u from (wkpRep_spec hu (l := []) (by simp)).1]
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact eLpNorm_congr_ae (ae_restrict_of_ae
        ((wkpRep_spec hu (l := [k]) (by simp)).1.ae_eq (hg k)))
  -- 左端（`W` 侧）的半范数展开
  have hLHS : wkpENormLoc p 1 Φ.source (fun x => u (Φ x)) hcomp
      = eLpNorm (fun x => u (Φ x)) p (volume.restrict Φ.source)
        + ∑ i : Fin n, eLpNorm (fun x =>
            ∑ k, g k (Φ x) * ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k)
            p (volume.restrict Φ.source) := by
    rw [wkpENormLoc_eq_jet Φ.open_source hp1 hcomp
      (extCompJet Φ hΦ hΦsymm hC hCtop hfinT hp1 hp hu hg hgp hM0 hM),
      wkpENormLocJet_one_eq]
    simp
  rw [hLHS, hRHS]
  exact ext_eLpNorm_comp_one_sum_le Φ hqmp hdet hC hCtop hp0 hp1 hp hΦ huLp hgp hM0 hM

end LeanProject.PDE
