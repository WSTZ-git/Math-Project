import MathNote.PDE.Approximation.PartitionOfUnityFinite

/-!
# 开集上的光滑单位分解（局部有限开覆盖）

对应 LaTeX：`contents/Chapter-05/section-03.tex` 的
`lemma:ch05-光滑单位分解-p7R3`（行 345--563），按笔记的构造逐句翻译：

1. `a_i(x) = dist(x, ℝⁿ ∖ V_i)`、`A(x) = max_i a_i(x)`（行 430--452）；
2. `K_i = {x ∈ U : a_i(x) ≥ A(x)/2}`（行 454--465）；
3. `b_i = dist(K_i, ℝⁿ ∖ V_i) > 0`、`r_i = b_i/4`、`E_i = {y : dist(y,K_i) < 2 r_i}`（行 484--492）；
4. `φ_i = η_{r_i} * χ_{E_i}`（行 494--522）；
5. `Φ = ∑_i φ_i`（行 526--539）；
6. `ζ_i = φ_i / Φ`（行 543--561）。

## 载体

`V : ℕ → Set ℝⁿ` 是笔记的 `{V_i}_{i=0}^∞`；局部有限性表述为
`hloc : ∀ x ∈ U, ∃ I W, W 开 ∧ x ∈ W ⊆ U ∧ ∀ i ∉ I, W ∩ V_i = ∅`
（笔记行 444--447 的 `I_x`）。`V_i ⊂⊂ U` 表述为 `hVc`（`closure (V i)` 紧）
与 `hVU`（`closure (V i) ⊆ U`）；`hVne` 是「`V_i` 有界 ⟹ `ℝⁿ ∖ V_i` 非空」
在 Lean 中需要显式写出的部分。

## 核尺度约定

笔记的 `η_r` 支撑在 `B(0,r)`；本工程的 `molKernel ε` 支撑在 `B(0,2ε)`
（见 `S03_Approximation.lean` 文件头）。故笔记的 `η_{r_i}` 对应 `molKernel (r_i/2)`。
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Function
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 零、磨光的三个基本性质 -/

theorem mollify_nonneg {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ y, 0 ≤ u y)
    {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ mollify (n := n) ε hε u x := by
  simp only [mollify]
  exact integral_nonneg fun y => mul_nonneg (molKernel_nonneg ε hε _) (hu y)

theorem mollify_le_one {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu0 : ∀ y, 0 ≤ u y)
    (hu1 : ∀ y, u y ≤ 1) {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    mollify (n := n) ε hε u x ≤ 1 := by
  simp only [mollify]
  have hmem : Integrable (fun y => molKernel (n := n) ε hε (x - y)) :=
    (integrable_molKernel ε hε).comp_sub_left x
  have h1 : ∫ y, molKernel (n := n) ε hε (x - y) = 1 := integral_molKernel_sub x ε hε
  rw [← h1]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_) hmem
    (Eventually.of_forall fun y => ?_)
  · exact mul_nonneg (molKernel_nonneg ε hε _) (hu0 y)
  · have hk := molKernel_nonneg ε hε (x - y)
    nlinarith [hu1 y]

theorem mollify_eq_one_of_eq_one_on_ball {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin n)}
    (h : ∀ y, ‖x - y‖ < 2 * ε → u y = 1) :
    mollify (n := n) ε hε u x = 1 := by
  have hcongr : ∀ y, molKernel (n := n) ε hε (x - y) * u y
      = molKernel (n := n) ε hε (x - y) := by
    intro y
    by_cases hy : ‖x - y‖ < 2 * ε
    · rw [h y hy, mul_one]
    · rw [molKernel_eq_zero_of_le_dist ε hε (le_of_not_gt hy), zero_mul]
  simp only [mollify]
  rw [show (fun y => molKernel (n := n) ε hε (x - y) * u y)
        = (fun y => molKernel (n := n) ε hε (x - y)) from funext hcongr]
  exact integral_molKernel_sub x ε hε

/-! ## 一、`a_i`、`A`、`K_i`（笔记 Step 1） -/

/-- 笔记的 `a_i(x) = dist(x, ℝⁿ ∖ V_i)`（行 432）。 -/
noncomputable def pouDist (V : ℕ → Set (EuclideanSpace ℝ (Fin n))) (i : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Metric.infDist x (V i)ᶜ

/-- 笔记的 `A(x) = max_i a_i(x)`（行 440）。 -/
noncomputable def pouA (V : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup (Set.range fun i => pouDist V i x)

/-- 笔记的 `K_i = {x ∈ U : a_i(x) ≥ A(x)/2}`（行 456）。 -/
def pouK (V : ℕ → Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin n)))
    (i : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ U ∧ pouA V x ≤ 2 * pouDist V i x}

theorem continuous_pouDist (V : ℕ → Set (EuclideanSpace ℝ (Fin n))) (i : ℕ) :
    Continuous (pouDist V i) :=
  Metric.continuous_infDist_pt _

theorem pouDist_nonneg (V : ℕ → Set (EuclideanSpace ℝ (Fin n))) (i : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ pouDist V i x :=
  Metric.infDist_nonneg

theorem pouDist_eq_zero_of_notMem {V : ℕ → Set (EuclideanSpace ℝ (Fin n))} {i : ℕ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∉ V i) : pouDist V i y = 0 :=
  Metric.infDist_zero_of_mem hy

/-- `0 < a_i(x) ↔ x ∈ V_i`（行 436）。 -/
theorem pouDist_pos_iff {V : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hVo : ∀ i, IsOpen (V i))
    {i : ℕ} (hne : (V i)ᶜ.Nonempty) {y : EuclideanSpace ℝ (Fin n)} :
    0 < pouDist V i y ↔ y ∈ V i := by
  have h2 : (0 < Metric.infDist y (V i)ᶜ) ↔ y ∉ closure (V i)ᶜ :=
    (Metric.infDist_pos_iff_notMem_closure hne).symm
  rw [(hVo i).isClosed_compl.closure_eq] at h2
  simpa [pouDist] using h2

theorem pouDist_le_dist_of_mem {V : ℕ → Set (EuclideanSpace ℝ (Fin n))} {i : ℕ}
    {y x : EuclideanSpace ℝ (Fin n)} (hy : y ∉ V i) : pouDist V i x ≤ dist x y :=
  Metric.infDist_le_dist_of_mem hy

/-- 行 444--452：局部有限时 `A` 在每点附近是有限个 `a_i` 的最大值。 -/
theorem pouA_eq_finset_sup (V : ℕ → Set (EuclideanSpace ℝ (Fin n))) {I : Finset ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hne : I.Nonempty)
    (hI : ∀ i ∉ I, pouDist V i x = 0) :
    pouA V x = I.sup' hne (fun i => pouDist V i x) := by
  classical
  have hle : ∀ i, pouDist V i x ≤ I.sup' hne (fun j => pouDist V j x) := by
    intro i
    by_cases hi : i ∈ I
    · exact Finset.le_sup' (fun j => pouDist V j x) hi
    · rw [hI i hi]
      obtain ⟨j, hj⟩ := hne
      exact (pouDist_nonneg V j x).trans (Finset.le_sup' (fun j => pouDist V j x) hj)
  have hbdd : BddAbove (Set.range fun i => pouDist V i x) :=
    ⟨_, by rintro _ ⟨i, rfl⟩; exact hle i⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨pouDist V 0 x, Set.mem_range_self 0⟩ ?_
    rintro _ ⟨i, rfl⟩
    exact hle i
  · exact Finset.sup'_le (s := I) (H := hne) (f := fun i => pouDist V i x)
      (a := sSup (Set.range fun i => pouDist V i x))
      (fun i _ => le_csSup hbdd (Set.mem_range_self i))

/-- 笔记行 444--447 的有限指标集非空（因为 `x ∈ U` 且 `{V_i}` 覆盖 `U`）。 -/
theorem pouIdx_nonempty {U : Set (EuclideanSpace ℝ (Fin n))}
    {V : ℕ → Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {I : Finset ℕ} {W : Set (EuclideanSpace ℝ (Fin n))}
    (hcov : U ⊆ ⋃ i, V i) (hxU : x ∈ U) (hxW : x ∈ W)
    (hdisj : ∀ i ∉ I, Disjoint W (V i)) : I.Nonempty := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hxU)
  refine Finset.nonempty_iff_ne_empty.mpr fun hem => ?_
  have hjI : j ∉ I := by simp [hem]
  exact Set.disjoint_left.mp (hdisj j hjI) hxW hj

variable {U : Set (EuclideanSpace ℝ (Fin n))} {V : ℕ → Set (EuclideanSpace ℝ (Fin n))}
variable (hUo : IsOpen U) (hVo : ∀ i, IsOpen (V i))
variable (hVc : ∀ i, IsCompact (closure (V i))) (hVU : ∀ i, closure (V i) ⊆ U)
variable (hcov : U ⊆ ⋃ i, V i) (hVne : ∀ i, (V i)ᶜ.Nonempty)
variable (hloc : ∀ x ∈ U, ∃ (I : Finset ℕ) (W : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ∀ i ∉ I, Disjoint W (V i))

include hUo hVo hVc hVU hcov hVne hloc

/-- `i ∉ I_x ⟹ a_i ≡ 0` 于 `W_x` 上。 -/
theorem pouDist_eq_zero_on_nhd {I : Finset ℕ} {W : Set (EuclideanSpace ℝ (Fin n))}
    (hdisj : ∀ i ∉ I, Disjoint W (V i)) :
    ∀ i ∉ I, ∀ y ∈ W, pouDist V i y = 0 :=
  fun i hi y hy => pouDist_eq_zero_of_notMem (Set.disjoint_left.mp (hdisj i hi) hy)

/-- 行 452：`A` 在 `U` 上连续。 -/
theorem continuousAt_pouA {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ContinuousAt (pouA V) x := by
  obtain ⟨I, W, hWo, hxW, -, hdisj⟩ := hloc x hx
  have hIne : I.Nonempty := pouIdx_nonempty hcov hx hxW hdisj
  have hEq : pouA V =ᶠ[𝓝 x] (fun y => I.sup' hIne (fun i => pouDist V i y)) := by
    filter_upwards [hWo.mem_nhds hxW] with y hy
    exact pouA_eq_finset_sup V hIne
      (fun i hi => pouDist_eq_zero_on_nhd hUo hVo hVc hVU hcov hVne hloc hdisj i hi y hy)
  exact (Continuous.finset_sup'_apply hIne
    (fun i _ => continuous_pouDist V i)).continuousAt.congr_of_eventuallyEq hEq

/-- 行 450：`A` 在 `U` 上处处为正。 -/
theorem pouA_pos {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) : 0 < pouA V x := by
  obtain ⟨I, W, hWo, hxW, -, hdisj⟩ := hloc x hx
  have hIne : I.Nonempty := pouIdx_nonempty hcov hx hxW hdisj
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hx)
  have hjI : j ∈ I := by
    by_contra hjI
    exact Set.disjoint_left.mp (hdisj j hjI) hxW hj
  rw [pouA_eq_finset_sup V hIne
    (fun i hi => pouDist_eq_zero_on_nhd hUo hVo hVc hVU hcov hVne hloc hdisj i hi x hxW)]
  exact ((pouDist_pos_iff hVo (hVne j)).mpr hj).trans_le
    (Finset.le_sup' (fun i => pouDist V i x) hjI)

/-- 行 458：`K_i ⊆ V_i`。 -/
theorem pouK_subset (i : ℕ) : pouK V U i ⊆ V i := by
  intro x hx
  have hA := pouA_pos hUo hVo hVc hVU hcov hVne hloc hx.1
  have hai : 0 < pouDist V i x := by linarith [hx.2]
  exact (pouDist_pos_iff hVo (hVne i)).mp hai

/-- 行 460：`K_i` 是闭集。 -/
theorem isClosed_pouK (i : ℕ) : IsClosed (pouK V U i) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have hxV : x ∈ closure (V i) := closure_mono (pouK_subset hUo hVo hVc hVU hcov hVne hloc i) hx
  have hxU : x ∈ U := hVU i hxV
  refine ⟨hxU, ?_⟩
  have hne : (𝓝[pouK V U i] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  haveI hneNL : (𝓝 x ⊓ 𝓟 (pouK V U i)).NeBot := hne
  have hAc : ContinuousAt (pouA V) x := continuousAt_pouA hUo hVo hVc hVU hcov hVne hloc hxU
  have hdc : ContinuousAt (fun y => 2 * pouDist V i y) x :=
    ((continuous_pouDist V i).const_mul 2).continuousAt
  have hev : ∀ᶠ y in 𝓝[pouK V U i] x, pouA V y ≤ 2 * pouDist V i y :=
    eventually_nhdsWithin_of_forall fun y hy => hy.2
  exact le_of_tendsto_of_tendsto (hAc.mono_left inf_le_left) (hdc.mono_left inf_le_left) hev

/-- 行 460：`K_i` 紧。 -/
theorem isCompact_pouK (i : ℕ) : IsCompact (pouK V U i) :=
  (hVc i).of_isClosed_subset (isClosed_pouK hUo hVo hVc hVU hcov hVne hloc i)
    ((pouK_subset hUo hVo hVc hVU hcov hVne hloc i).trans subset_closure)

/-- 行 462--465：`U = ⋃_i K_i`。 -/
theorem subset_iUnion_pouK : U ⊆ ⋃ i, pouK V U i := by
  intro x hx
  obtain ⟨I, W, hWo, hxW, -, hdisj⟩ := hloc x hx
  have hIne : I.Nonempty := pouIdx_nonempty hcov hx hxW hdisj
  have hrep : pouA V x = I.sup' hIne (fun i => pouDist V i x) :=
    pouA_eq_finset_sup V hIne
      (fun i hi => pouDist_eq_zero_on_nhd hUo hVo hVc hVU hcov hVne hloc hdisj i hi x hxW)
  obtain ⟨j, hjI, hj⟩ := I.exists_mem_eq_sup' hIne (fun i => pouDist V i x)
  refine Set.mem_iUnion.mpr ⟨j, hx, ?_⟩
  have hA := pouA_pos hUo hVo hVc hVU hcov hVne hloc hx
  rw [hrep, hj]
  linarith

/-! ## 二、`b_i`、`r_i`、`E_i`、`φ_i`（笔记 Step 2） -/

/-- 笔记的 `b_i = dist(K_i, ℝⁿ ∖ V_i)`（行 486）。 -/
noncomputable def pouB (V : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin n))) (i : ℕ) : ℝ :=
  sInf (pouDist V i '' pouK V U i)

/-- 笔记的 `r_i = b_i/4`（行 490）。 -/
noncomputable def pouR (V : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin n))) (i : ℕ) : ℝ :=
  pouB V U i / 4

/-- 笔记的 `E_i = {y : dist(y,K_i) < 2 r_i}`（行 491）。 -/
noncomputable def pouE (V : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin n))) (i : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | Metric.infDist y (pouK V U i) < 2 * pouR V U i}

/-- 笔记的 `φ_i = η_{r_i} * χ_{E_i}`（行 494--497）。`K_i = ∅` 时取 `φ_i = 0`（行 484）。 -/
noncomputable def pouPhi (V : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin n))) (i : ℕ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => if h : 0 < pouR V U i / 2 then
    mollify (n := n) (pouR V U i / 2) h ((pouE V U i).indicator (fun _ => 1)) x
  else (0 : ℝ)

/-- 行 486--487：`b_i > 0` 且 `b_i ≤ dist(k, ℝⁿ∖V_i)` 对 `k ∈ K_i`。 -/
theorem pouB_spec (i : ℕ) (hne : (pouK V U i).Nonempty) :
    0 < pouB V U i ∧ ∀ k ∈ pouK V U i, pouB V U i ≤ pouDist V i k := by
  have hpos : ∀ k ∈ pouK V U i, 0 < pouDist V i k := by
    intro k hk
    exact (pouDist_pos_iff hVo (hVne i)).mpr (pouK_subset hUo hVo hVc hVU hcov hVne hloc i hk)
  obtain ⟨b, hb0, hble⟩ :=
    (isCompact_pouK hUo hVo hVc hVU hcov hVne hloc i).exists_forall_le'
      (continuous_pouDist V i).continuousOn hpos
  have hbdd : BddBelow (pouDist V i '' pouK V U i) :=
    ⟨0, by rintro _ ⟨k, _, rfl⟩; exact pouDist_nonneg V i k⟩
  have hne' : (pouDist V i '' pouK V U i).Nonempty := hne.image _
  refine ⟨lt_of_lt_of_le hb0 (le_csInf hne' ?_), fun k hk => ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact hble k hk
  · exact csInf_le hbdd ⟨k, hk, rfl⟩

/-- 行 490：`r_i > 0`。 -/
theorem pouR_pos (i : ℕ) (hne : (pouK V U i).Nonempty) : 0 < pouR V U i := by
  have h := (pouB_spec hUo hVo hVc hVU hcov hVne hloc i hne).1
  simp only [pouR]
  linarith

theorem pouR_half_pos (i : ℕ) (hne : (pouK V U i).Nonempty) : 0 < pouR V U i / 2 := by
  have h := pouR_pos hUo hVo hVc hVU hcov hVne hloc i hne
  linarith

/-- `K_i = ∅ ⟹ b_i = 0`（笔记行 484 的 `φ_i = 0` 分支）。 -/
theorem pouB_eq_zero_of_empty (i : ℕ) (h : pouK V U i = ∅) : pouB V U i = 0 := by
  simp [pouB, h]

theorem pouR_eq_zero_of_empty (i : ℕ) (h : pouK V U i = ∅) : pouR V U i = 0 := by
  simp [pouR, pouB_eq_zero_of_empty hUo hVo hVc hVU hcov hVne hloc i h]

theorem pouPhi_def_of_nonempty (i : ℕ) (hne : (pouK V U i).Nonempty) :
    pouPhi V U i
      = mollify (n := n) (pouR V U i / 2)
          (pouR_half_pos hUo hVo hVc hVU hcov hVne hloc i hne)
          ((pouE V U i).indicator fun _ => 1) := by
  funext x
  simp only [pouPhi, dif_pos (pouR_half_pos hUo hVo hVc hVU hcov hVne hloc i hne)]

theorem pouPhi_eq_zero_of_not_pos (i : ℕ) (h : ¬ 0 < pouR V U i / 2) :
    pouPhi V U i = 0 := by
  funext x
  simp only [pouPhi]
  exact dif_neg h

/-- `K_i = ∅ ⟹ φ_i = 0`。 -/
theorem pouPhi_eq_zero_of_empty (i : ℕ) (h : pouK V U i = ∅) : pouPhi V U i = 0 := by
  refine pouPhi_eq_zero_of_not_pos hUo hVo hVc hVU hcov hVne hloc i fun hpos => ?_
  have hpos' : 0 < pouR V U i := by linarith
  rw [pouR_eq_zero_of_empty hUo hVo hVc hVU hcov hVne hloc i h] at hpos'
  exact lt_irrefl _ hpos'

/-- `E_i` 可测。 -/
theorem measurableSet_pouE (i : ℕ) : MeasurableSet (pouE (n := n) V U i) :=
  (isOpen_lt (Metric.continuous_infDist_pt (pouK V U i)) continuous_const).measurableSet

/-- `E_i` 有界（含于 `K_i` 的 `2r_i`-加厚）。 -/
theorem isBounded_pouE (i : ℕ) (hne : (pouK V U i).Nonempty) :
    Bornology.IsBounded (pouE (n := n) V U i) := by
  obtain ⟨c, hc⟩ := Metric.isBounded_iff.mp
    (isCompact_pouK hUo hVo hVc hVU hcov hVne hloc i).isBounded
  obtain ⟨k, hk⟩ := hne
  have hne' : (pouK V U i).Nonempty := ⟨k, hk⟩
  refine Metric.isBounded_iff_subset_closedBall k |>.mpr ⟨2 * pouR V U i + c, ?_⟩
  intro y hy
  simp only [pouE, Set.mem_setOf_eq] at hy
  obtain ⟨k', hk', hkz⟩ := (Metric.infDist_lt_iff hne').mp hy
  rw [Metric.mem_closedBall]
  have h1 : dist k' k ≤ c := hc hk' hk
  linarith [dist_triangle y k' k]

/-- 行 498：`φ_i ∈ C^∞`（`χ_{E_i} ∈ L¹` 用 `E_i` 有界）。 -/
theorem contDiff_pouPhi (i : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (pouPhi V U i) := by
  by_cases hne : (pouK V U i).Nonempty
  · rw [pouPhi_def_of_nonempty hUo hVo hVc hVU hcov hVne hloc i hne]
    have hfin : volume (pouE V U i) < ∞ :=
      (isBounded_pouE hUo hVo hVc hVU hcov hVne hloc i hne).measure_lt_top
    have hms : MeasurableSet (pouE V U i) := measurableSet_pouE hUo hVo hVc hVU hcov hVne hloc i
    have hint : Integrable ((pouE V U i).indicator (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ))) := by
      rw [integrable_indicator_iff hms]
      simpa using hfin
    exact mollify_contDiff hint.locallyIntegrable _
      (pouR_half_pos hUo hVo hVc hVU hcov hVne hloc i hne)
  · rw [pouPhi_eq_zero_of_empty hUo hVo hVc hVU hcov hVne hloc i
      (Set.not_nonempty_iff_eq_empty.mp hne)]
    exact contDiff_const

/-- 行 498--501：`0 ≤ φ_i ≤ 1`。 -/
theorem pouPhi_nonneg (i : ℕ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ pouPhi V U i x := by
  simp only [pouPhi]
  split_ifs with h
  · exact mollify_nonneg (fun y => by
      by_cases hy : y ∈ pouE V U i
      · rw [Set.indicator_of_mem hy]
        exact zero_le_one
      · rw [Set.indicator_of_notMem hy]) h x
  · exact le_rfl

theorem pouPhi_le_one (i : ℕ) (x : EuclideanSpace ℝ (Fin n)) : pouPhi V U i x ≤ 1 := by
  simp only [pouPhi]
  split_ifs with h
  · refine mollify_le_one (fun y => ?_) (fun y => ?_) h x
    · by_cases hy : y ∈ pouE V U i
      · rw [Set.indicator_of_mem hy]
        exact zero_le_one
      · rw [Set.indicator_of_notMem hy]
    · by_cases hy : y ∈ pouE V U i
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        norm_num
  · exact zero_le_one

/-- 行 502--514：`φ_i = 1` 于 `K_i` 上。 -/
theorem pouPhi_eq_one_of_mem (i : ℕ) {k : EuclideanSpace ℝ (Fin n)}
    (hk : k ∈ pouK V U i) : pouPhi V U i k = 1 := by
  have hne : (pouK V U i).Nonempty := ⟨k, hk⟩
  have hr := pouR_half_pos hUo hVo hVc hVU hcov hVne hloc i hne
  have hrp := pouR_pos hUo hVo hVc hVU hcov hVne hloc i hne
  simp only [pouPhi, dif_pos hr]
  refine mollify_eq_one_of_eq_one_on_ball hr ?_
  intro y hy
  have hmem : Metric.infDist y (pouK V U i) < 2 * pouR V U i := by
    have h1 : Metric.infDist y (pouK V U i) ≤ dist y k := Metric.infDist_le_dist_of_mem hk
    have h2 : dist y k = ‖k - y‖ := by rw [dist_eq_norm, norm_sub_rev]
    linarith
  rw [Set.indicator_of_mem (show y ∈ pouE V U i from hmem)]

/-- 行 516--522：`spt φ_i ⊂⊂ V_i`，即 `φ_i ∈ C_c^∞(V_i)`。 -/
theorem pouPhi_tsupport_subset (i : ℕ) : tsupport (pouPhi V U i) ⊆ V i := by
  classical
  by_cases hne : (pouK V U i).Nonempty
  · have hrp := pouR_pos hUo hVo hVc hVU hcov hVne hloc i hne
    have hb := (pouB_spec hUo hVo hVc hVU hcov hVne hloc i hne).2
    have hb4 : pouB V U i = 4 * pouR V U i := by
      have h4 : pouR V U i = pouB V U i / 4 := rfl
      rw [h4]; ring
    -- 行 502--507：`x₀ ∉ V_i` 时 `φ_i` 在 `x₀` 的 `r_i`-球上为零
    have hzero : ∀ x₀ ∉ V i, ∀ x', dist x' x₀ < pouR V U i → pouPhi V U i x' = 0 := by
      intro x₀ hxV x' hx'
      simp only [pouPhi, dif_pos (pouR_half_pos hUo hVo hVc hVU hcov hVne hloc i hne)]
      refine mollify_eq_zero_of_eq_zero_on_ball (by linarith) ?_
      intro z hz
      have hzE : z ∉ pouE V U i := by
        intro hzE
        obtain ⟨k, hk, hkz⟩ := (Metric.infDist_lt_iff hne).mp hzE
        have hkx : pouB V U i ≤ dist k x₀ :=
          (hb k hk).trans (Metric.infDist_le_dist_of_mem (show x₀ ∈ (V i)ᶜ from hxV))
        have hkzB : dist z k < pouB V U i / 2 := by
          have h : pouB V U i / 2 = 2 * pouR V U i := by
            rw [pouR]; ring
          rw [h]; exact hkz
        have hkeyB : pouB V U i / 2 ≤ dist z x₀ := by
          linarith [hkx, dist_triangle k z x₀, dist_comm k z, hkzB]
        have hzB : ‖x' - z‖ < pouB V U i / 4 := by
          have h : pouB V U i / 4 = 2 * (pouR V U i / 2) := by
            rw [pouR]; ring
          rw [h]; exact hz
        have hxB : dist x' x₀ < pouB V U i / 4 := by
          have h : pouB V U i / 4 = pouR V U i := rfl
          rw [h]; exact hx'
        have hltB : dist z x₀ < pouB V U i / 2 := by
          have ht2 : dist z x₀ ≤ dist z x' + dist x' x₀ := dist_triangle z x' x₀
          have hn : dist z x' = ‖x' - z‖ := by rw [dist_eq_norm, norm_sub_rev]
          rw [hn] at ht2
          linarith
        linarith
      rw [Set.indicator_of_notMem hzE]
    intro x₀ hxts
    by_contra hxV
    have hsub : support (pouPhi V U i) ⊆ {x' : EuclideanSpace ℝ (Fin n) | pouR V U i ≤ dist x' x₀} := by
      intro x' hx'
      by_contra hlt
      rw [Set.mem_setOf_eq, not_le] at hlt
      exact hx' (hzero x₀ hxV x' hlt)
    have hcl : IsClosed {x' : EuclideanSpace ℝ (Fin n) | pouR V U i ≤ dist x' x₀} :=
      isClosed_le continuous_const (continuous_id.dist continuous_const)
    have hxS : x₀ ∉ {x' : EuclideanSpace ℝ (Fin n) | pouR V U i ≤ dist x' x₀} := by
      simp only [Set.mem_setOf_eq, dist_self, not_le]
      exact hrp
    exact hxS ((closure_mono hsub).trans hcl.closure_subset hxts)
  · rw [pouPhi_eq_zero_of_empty hUo hVo hVc hVU hcov hVne hloc i
      (Set.not_nonempty_iff_eq_empty.mp hne)]
    simp

/-! ## 三、`Φ = ∑_i φ_i` 与 `ζ_i = φ_i/Φ`（笔记 Step 3--4） -/

/-- 笔记的 `Φ = ∑_i φ_i`（行 528）。 -/
noncomputable def pouPhiSum (V : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => ∑' i, pouPhi V U i x

/-- `i ∉ I_x ⟹ φ_i ≡ 0` 于 `W_x`。 -/
theorem pouPhi_eq_zero_on_nhd {I : Finset ℕ} {W : Set (EuclideanSpace ℝ (Fin n))}
    (hdisj : ∀ i ∉ I, Disjoint W (V i)) :
    ∀ i ∉ I, ∀ y ∈ W, pouPhi V U i y = 0 := by
  intro i hi y hy
  have hyV : y ∉ V i := Set.disjoint_left.mp (hdisj i hi) hy
  have hts : y ∉ tsupport (pouPhi V U i) :=
    fun h => hyV (pouPhi_tsupport_subset hUo hVo hVc hVU hcov hVne hloc i h)
  exact Function.notMem_support.mp fun h => hts (subset_closure h)

/-- 行 530--534：`Φ` 在 `U` 上光滑。 -/
theorem contDiffAt_pouPhiSum {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (pouPhiSum V U) x := by
  obtain ⟨I, W, hWo, hxW, -, hdisj⟩ := hloc x hx
  have hEq : pouPhiSum V U =ᶠ[𝓝 x] (fun y => ∑ i ∈ I, pouPhi V U i y) := by
    filter_upwards [hWo.mem_nhds hxW] with y hy
    exact tsum_eq_sum fun i hi =>
      pouPhi_eq_zero_on_nhd hUo hVo hVc hVU hcov hVne hloc hdisj i hi y hy
  exact (ContDiff.sum (fun i _ => contDiff_pouPhi hUo hVo hVc hVU hcov hVne hloc i)).contDiffAt
    |>.congr_of_eventuallyEq hEq

/-- 行 536--539：`Φ ≥ 1` 于 `U` 上。 -/
theorem one_le_pouPhiSum {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    1 ≤ pouPhiSum V U x := by
  obtain ⟨I, W, hWo, hxW, -, hdisj⟩ := hloc x hx
  have hEq : pouPhiSum V U x = ∑ i ∈ I, pouPhi V U i x :=
    tsum_eq_sum fun i hi =>
      pouPhi_eq_zero_on_nhd hUo hVo hVc hVU hcov hVne hloc hdisj i hi x hxW
  obtain ⟨j, hjK⟩ : ∃ j : ℕ, x ∈ pouK V U j :=
    Set.mem_iUnion.mp (subset_iUnion_pouK hUo hVo hVc hVU hcov hVne hloc hx)
  have hjI : j ∈ I := by
    by_contra hjI
    have h0 := pouPhi_eq_zero_on_nhd hUo hVo hVc hVU hcov hVne hloc hdisj j hjI x hxW
    rw [pouPhi_eq_one_of_mem hUo hVo hVc hVU hcov hVne hloc j hjK] at h0
    exact one_ne_zero h0
  have hle : pouPhi V U j x ≤ ∑ i ∈ I, pouPhi V U i x :=
    Finset.single_le_sum (f := fun i => pouPhi V U i x)
      (fun i _ => pouPhi_nonneg hUo hVo hVc hVU hcov hVne hloc i x) hjI
  rw [pouPhi_eq_one_of_mem hUo hVo hVc hVU hcov hVne hloc j hjK] at hle
  rw [hEq]
  exact hle

theorem pouPhiSum_pos {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    0 < pouPhiSum V U x :=
  lt_of_lt_of_le zero_lt_one (one_le_pouPhiSum hUo hVo hVc hVU hcov hVne hloc hx)

/-- 行 530--532：`Φ` 的有限和表示给出 `φ_i ≤ Φ`。 -/
theorem pouPhi_le_pouPhiSum (i : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    pouPhi V U i x ≤ pouPhiSum V U x := by
  obtain ⟨I, W, hWo, hxW, -, hdisj⟩ := hloc x hx
  simp only [pouPhiSum]
  rw [tsum_eq_sum fun j hj =>
    pouPhi_eq_zero_on_nhd hUo hVo hVc hVU hcov hVne hloc hdisj j hj x hxW]
  by_cases hiI : i ∈ I
  · exact Finset.single_le_sum (f := fun j => pouPhi V U j x)
      (fun j _ => pouPhi_nonneg hUo hVo hVc hVU hcov hVne hloc j x) hiI
  · rw [pouPhi_eq_zero_on_nhd hUo hVo hVc hVU hcov hVne hloc hdisj i hiI x hxW]
    exact Finset.sum_nonneg fun j _ => pouPhi_nonneg hUo hVo hVc hVU hcov hVne hloc j x

/-- 笔记的 `ζ_i = φ_i/Φ`（行 545），在 `U` 外延拓为零。 -/
noncomputable def pouZeta (V : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin n))) (i : ℕ) : EuclideanSpace ℝ (Fin n) → ℝ := by
  classical
  exact fun x => if h : x ∈ U then pouPhi V U i x / pouPhiSum V U x else 0

theorem pouZeta_apply_of_mem {i : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    pouZeta V U i x = pouPhi V U i x / pouPhiSum V U x := by
  simp only [pouZeta]
  exact dif_pos hx

theorem pouZeta_apply_of_not_mem {i : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ U) :
    pouZeta V U i x = 0 := by
  simp only [pouZeta]
  exact dif_neg hx

/-- 行 547--549：`spt ζ_i ⊆ spt φ_i ⊂⊂ V_i`。 -/
theorem tsupport_pouZeta_subset (i : ℕ) : tsupport (pouZeta V U i) ⊆ V i := by
  have h : support (pouZeta V U i) ⊆ support (pouPhi V U i) := by
    intro y hy
    have hyne : pouZeta V U i y ≠ 0 := by simpa [support] using hy
    by_cases hyU : y ∈ U
    · rw [pouZeta_apply_of_mem hUo hVo hVc hVU hcov hVne hloc hyU] at hyne
      simp only [support]
      intro hzero
      exact hyne (by rw [hzero]; simp)
    · rw [pouZeta_apply_of_not_mem hUo hVo hVc hVU hcov hVne hloc hyU] at hyne
      exact absurd rfl hyne
  exact (closure_mono h).trans (pouPhi_tsupport_subset hUo hVo hVc hVU hcov hVne hloc i)

/-- 行 547：`ζ_i ∈ C^∞`。 -/
theorem contDiff_pouZeta (i : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (pouZeta V U i) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hxV : x ∈ V i
  · have hxU : x ∈ U := hVU i (subset_closure hxV)
    have hnum : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (pouPhi V U i) x :=
      (contDiff_pouPhi hUo hVo hVc hVU hcov hVne hloc i).contDiffAt
    have hden : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (pouPhiSum V U) x :=
      contDiffAt_pouPhiSum hUo hVo hVc hVU hcov hVne hloc hxU
    have hne : pouPhiSum V U x ≠ 0 :=
      (pouPhiSum_pos hUo hVo hVc hVU hcov hVne hloc hxU).ne'
    refine (hnum.div hden hne).congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds hxU] with y hy
    exact pouZeta_apply_of_mem hUo hVo hVc hVU hcov hVne hloc hy
  · have hxS : x ∉ tsupport (pouZeta V U i) :=
      fun h => hxV (tsupport_pouZeta_subset hUo hVo hVc hVU hcov hVne hloc i h)
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport (pouZeta V U i)).isOpen_compl.mem_nhds hxS] with y hy
    exact Function.notMem_support.mp fun h => hy (subset_closure h)

/-- 行 550：`ζ_i ∈ C_c^∞(V_i)`（紧支撑）。 -/
theorem hasCompactSupport_pouZeta (i : ℕ) : HasCompactSupport (pouZeta V U i) :=
  (hVc i).of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_pouZeta_subset hUo hVo hVc hVU hcov hVne hloc i).trans subset_closure)

/-- 行 552：`0 ≤ ζ_i ≤ 1`。 -/
theorem pouZeta_nonneg (i : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ pouZeta V U i x := by
  by_cases hx : x ∈ U
  · rw [pouZeta_apply_of_mem hUo hVo hVc hVU hcov hVne hloc hx]
    exact div_nonneg (pouPhi_nonneg hUo hVo hVc hVU hcov hVne hloc i x)
      (pouPhiSum_pos hUo hVo hVc hVU hcov hVne hloc hx).le
  · rw [pouZeta_apply_of_not_mem hUo hVo hVc hVU hcov hVne hloc hx]

theorem pouZeta_le_one (i : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    pouZeta V U i x ≤ 1 := by
  by_cases hx : x ∈ U
  · have hle : pouPhi V U i x ≤ pouPhiSum V U x :=
      pouPhi_le_pouPhiSum hUo hVo hVc hVU hcov hVne hloc i hx
    rw [pouZeta_apply_of_mem hUo hVo hVc hVU hcov hVne hloc hx]
    exact (div_le_one (pouPhiSum_pos hUo hVo hVc hVU hcov hVne hloc hx)).mpr hle
  · rw [pouZeta_apply_of_not_mem hUo hVo hVc hVU hcov hVne hloc hx]
    exact zero_le_one

/-- 行 553--555：`∑_i ζ_i = 1` 于 `U` 上。 -/
theorem tsum_pouZeta {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ∑' i, pouZeta V U i x = 1 := by
  obtain ⟨I, W, hWo, hxW, -, hdisj⟩ := hloc x hx
  have hz : ∀ i ∉ I, pouZeta V U i x = 0 := by
    intro i hi
    rw [pouZeta_apply_of_mem hUo hVo hVc hVU hcov hVne hloc hx,
      pouPhi_eq_zero_on_nhd hUo hVo hVc hVU hcov hVne hloc hdisj i hi x hxW, zero_div]
  have hsum : pouPhiSum V U x = ∑ i ∈ I, pouPhi V U i x :=
    tsum_eq_sum fun i hi =>
      pouPhi_eq_zero_on_nhd hUo hVo hVc hVU hcov hVne hloc hdisj i hi x hxW
  rw [tsum_eq_sum hz]
  simp only [pouZeta_apply_of_mem hUo hVo hVc hVU hcov hVne hloc hx]
  rw [← Finset.sum_div, ← hsum]
  exact div_self (pouPhiSum_pos hUo hVo hVc hVU hcov hVne hloc hx).ne'

/-! ## 四、`lemma:ch05-光滑单位分解-p7R3` 的完整陈述 -/

/-- **开集上的光滑单位分解**（`lemma:ch05-光滑单位分解-p7R3`，行 345--563）。

`U` 开、`{V_i}` 是 `U` 的可数开覆盖、`V_i ⊂⊂ U`、且在 `U` 中局部有限。
则存在 `ζ_i ∈ C_c^∞(V_i)`，`0 ≤ ζ_i ≤ 1`，`∑_i ζ_i = 1` 于 `U`，
且每个紧集 `K ⊆ U` 只与有限多个 `spt ζ_i` 相交。 -/
theorem exists_smoothPartitionOfUnity_locallyFinite :
    ∃ ζ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (ζ i)) ∧
      (∀ i, HasCompactSupport (ζ i)) ∧
      (∀ i, tsupport (ζ i) ⊆ V i) ∧
      (∀ i x, 0 ≤ ζ i x) ∧
      (∀ i x, ζ i x ≤ 1) ∧
      (∀ x ∈ U, ∑' i, ζ i x = 1) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U →
        {i : ℕ | (K ∩ tsupport (ζ i)).Nonempty}.Finite) := by
  classical
  refine ⟨pouZeta V U, fun i => contDiff_pouZeta hUo hVo hVc hVU hcov hVne hloc i,
    fun i => hasCompactSupport_pouZeta hUo hVo hVc hVU hcov hVne hloc i,
    fun i => tsupport_pouZeta_subset hUo hVo hVc hVU hcov hVne hloc i,
    fun i x => pouZeta_nonneg hUo hVo hVc hVU hcov hVne hloc i x,
    fun i x => pouZeta_le_one hUo hVo hVc hVU hcov hVne hloc i x,
    fun x hx => tsum_pouZeta hUo hVo hVc hVU hcov hVne hloc hx, ?_⟩
  intro K hK hKU
  have hloc' := hloc
  choose I W hWo hxW hWU hdisj using hloc'
  have hpt : ∀ x : ↥K, x.1 ∈ U := fun x => hKU x.2
  have hcovK : K ⊆ ⋃ x : ↥K, W (x : EuclideanSpace ℝ (Fin n)) (hKU x.2) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨(⟨y, hy⟩ : ↥K), hxW y (hKU hy)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x : ↥K => W (x : EuclideanSpace ℝ (Fin n)) (hKU x.2))
    (fun x => hWo (x : EuclideanSpace ℝ (Fin n)) (hKU x.2)) hcovK
  refine Set.Finite.subset (t.finite_toSet.biUnion fun x _ => (I x (hpt x)).finite_toSet) ?_
  intro i hi
  obtain ⟨y, hyK, hyS⟩ := hi
  obtain ⟨x, hxt, hxy⟩ := Set.mem_iUnion₂.mp (ht hyK)
  refine Set.mem_iUnion₂.mpr ⟨x, hxt, ?_⟩
  by_contra hiI
  exact Set.disjoint_left.mp (hdisj x (hpt x) i hiI) hxy
    (tsupport_pouZeta_subset hUo hVo hVc hVU hcov hVne hloc i hyS)

end LeanProject.PDE
