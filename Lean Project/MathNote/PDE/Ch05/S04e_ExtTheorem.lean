import MathNote.PDE.Ch05.S04d_ExtTheorem
import MathNote.PDE.Approximation.PartitionOfUnityFinite

/-!
# 第 5 章 §4 定量扩张定理（`k = 1`、`1 ≤ p < ∞`）：缺口 B 与主定理组装

对应 LaTeX：`contents/Chapter-05/section-04.tex`

* `theorem:ch05-扩张定理`：L2508–2918
* `\textbf{Step 1}` 边界拉直覆盖：L2525–2550
* `\textbf{Step 2}` 局部高阶反射与复合：L2551–2626（`eq:ch05-统一-反射估计`、`eqnhjNHJNJZZZ`）
* `\textbf{Step 3}` 单位分解与整体估计：L2627–2757（`eq:ch05-统一-zeta`、`eq:ch05-统一-smooth估计`、`eq:ch05-统一-等于u`）

本文件在 `S04b_QuantExt.lean`（截断、坐标拉回的定量估计）、`S04c_Reflection.lean`
（跨界面偶反射的定量估计，常数 `2`）与 `S04d_ExtTheorem.lean`（缺口 A：目标侧
push-forward）之上，补齐**缺口 B**（沿卡拉回）并把各片估计组装成主定理。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| 截断的射流与定量估计（常数显式 `M + ∑ Mᵢ`） | `ext_exists_truncation_jet_le_const` |
| 局部射流升级为全空间载体并保持半范数 | `ext_exists_memWkpOn_univ_norm_of_jet` |
| **缺口 B**：沿卡拉回 `‖θ·(v∘Ψ)‖ ≤ C‖v‖`（常数显式、与 `v` 无关） | `ext_exists_comp_truncation_le` |
| 边界片（缺口 A + 目标侧截断 + 反射 + 缺口 B） | `ext_exists_chart_piece_norm` |
| 内部片（`eq:ch05-统一-zeta` 的 `k = 1` 形式） | `ext_exists_interior_piece` |
| 主定理 `theorem:ch05-扩张定理` 的定量形式 | `extension_exists_norm` |

## 常数

按 `NOTES_ISSUES.md` 第 15 条，正向（推前，缺口 A）与反向（拉回，缺口 B）各用
**一个独立的常数** `C₁`、`C̃₁`，不假设二者相等；逐片的常数取它们与
`2`（反射）、`C_χ`（目标侧截断）之积，最终常数取各片常数之和加一。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 截断的射流与定量估计（常数显式）

笔记 L2678–2697（`eq:ch05-统一-zeta`）：`‖ζ_i \overline u_i‖_{W^{k,p}(W_i)} ≤ M_i'‖\overline u_i‖`。
这里取 `k = 1`，并把常数 `M + ∑ᵢ Mᵢ` 显式写成参数（`M` 界 `|θ|`、`Mᵢ` 界 `|∂ᵢθ|`），
以便逐片常数与 `u` 无关。 -/

set_option maxHeartbeats 2000000 in
/-- **截断的射流与定量估计（常数显式）**：`θ ∈ C_c^∞(Ω)`、`u ∈ W^{1,p}(Ω)`（笔记载体）、
`|θ| ≤ M`、`|∂ᵢθ| ≤ Mᵢ` 时，`θ·u` 有局部射流 `J`，其各阶支撑含于 `tsupport θ`，且
`∑_{|α|≤1} ‖D^α(θu)‖_{Lᵖ(Ω)} ≤ (M + ∑ᵢ Mᵢ)‖u‖_{W^{1,p}(Ω)}`。 -/
theorem ext_exists_truncation_jet_le_const {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p 1 Ω u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ Ω)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |θ x| ≤ M)
    {Md : Fin n → ℝ} (hMd0 : ∀ i, 0 ≤ Md i)
    (hMd : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin n)),
      |(fderiv ℝ θ x) (EuclideanSpace.single i 1)| ≤ Md i) :
    ∃ (J : ExtWkpJet p 1 Ω (fun x => θ x * u x)),
      (∀ is : MultiIndex n, is.length ≤ 1 → tsupport (J.jet is) ⊆ tsupport θ) ∧
      (∀ is : MultiIndex n, is.length ≤ 1 → HasCompactSupport (J.jet is)) ∧
      wkpENormLocJet p 1 Ω J
        ≤ ENNReal.ofReal (M + ∑ i : Fin n, Md i) * wkpENormLoc p 1 Ω u hu := by
  classical
  -- ── 记号：`u` 的射流与截断后的候选导数族（与 `ext_exists_truncation_jet_le` 相同）
  set J : ExtWkpJet p 1 Ω u := extWkpJetOf hu with hJdef
  have huLp : MemLp u p (volume.restrict Ω) := by
    have h := J.memLp ([] : MultiIndex n) (by simp)
    rwa [J.nil] at h
  set Jt : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := fun is =>
    match is with
    | [] => fun x => θ x * u x
    | [i] => fun x => θ x * J.jet [i] x
        + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u x
    | _ => 0 with hJtdef
  have hJt0 : Jt [] = fun x => θ x * u x := rfl
  have hJt1 : ∀ i : Fin n, Jt [i] = fun x => θ x * J.jet [i] x
      + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u x := fun i => rfl
  -- 相邻两阶的局部弱导数（Leibniz 公式）
  have hstep : ∀ (is : MultiIndex n) (i : Fin n), (i :: is).length ≤ 1 →
      extHasWeakDerivOn (Jt is) (Jt (i :: is)) Ω i := by
    intro is i hle
    match is, hle with
    | [], _ =>
        rw [hJt0, hJt1 i]
        refine extHasWeakDerivOn.of_hasWeakDeriv ?_
        have h := (J.step ([] : MultiIndex n) i (by simp)).hasWeakDeriv_mul hΩ
          (J.locallyIntegrableOn hp1 (by simp)) (J.locallyIntegrableOn hp1 (by simp))
          hθ hθs
        simpa only [J.nil] using h
    | _ :: _ :: _, hle => simp at hle
  -- 各阶的 `Lᵖ` 归属
  have hmem : ∀ (is : MultiIndex n), is.length ≤ 1 → MemLp (Jt is) p (volume.restrict Ω) := by
    intro is his
    match is, his with
    | [], _ =>
        rw [hJt0]
        exact ext_memLp_mul_of_abs_le hM0 huLp hθ.continuous.aestronglyMeasurable.restrict
          (Filter.Eventually.of_forall hM)
    | [i], _ =>
        rw [hJt1 i]
        exact (ext_memLp_mul_of_abs_le hM0 (J.memLp [i] (by simp))
          hθ.continuous.aestronglyMeasurable.restrict
          (Filter.Eventually.of_forall hM)).add
          (ext_memLp_mul_of_abs_le (hMd0 i) huLp
            (ext_contDiff_fderiv_apply hθ _).continuous.aestronglyMeasurable.restrict
            (Filter.Eventually.of_forall (hMd i)))
    | _ :: _ :: _, his => simp at his
  -- ── 组装射流
  set Jfull : ExtWkpJet p 1 Ω (fun x => θ x * u x) :=
    { jet := Jt
      nil := hJt0
      memLp := hmem
      step := hstep } with hJfulldef
  have hsuppJ : ∀ is : MultiIndex n, is.length ≤ 1 →
      tsupport (Jfull.jet is) ⊆ tsupport θ := by
    intro is his
    change tsupport (Jt is) ⊆ tsupport θ
    match is, his with
    | [], _ =>
        rw [hJt0]
        exact ext_tsupport_mul_subset_left
    | [i], _ =>
        rw [hJt1 i]
        refine (tsupport_add_subset (f := fun x => θ x * J.jet [i] x)
          (g := fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u x)).trans
          (Set.union_subset ?_ ?_)
        · exact ext_tsupport_mul_subset_left
        · exact (ext_tsupport_mul_subset_left (A := fun x => u x)
            (ψ := fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1))).trans
            (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1))
    | _ :: _ :: _, his => simp at his
  refine ⟨Jfull, hsuppJ, ?_, ?_⟩
  · intro is his
    exact hθc.isCompact.of_isClosed_subset (isClosed_tsupport _) (hsuppJ is his)
  -- ── 范数：两边都用射流展开
  rw [wkpENormLoc_eq_jet hΩ hp1 hu J, wkpENormLocJet_one_eq (J := Jfull),
    wkpENormLocJet_one_eq (J := J), J.nil]
  -- 缩写
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict Ω with hμdef
  set A : ℝ≥0∞ := eLpNorm u p μ with hAdef
  set B : Fin n → ℝ≥0∞ := fun i => eLpNorm (J.jet [i]) p μ with hBdef
  -- 零阶项
  have h0 : eLpNorm (fun x => θ x * u x) p μ ≤ ENNReal.ofReal M * A := by
    rw [hAdef]
    exact ext_eLpNorm_mul_le_of_abs_le hM0 huLp.aestronglyMeasurable
      hθ.continuous.aestronglyMeasurable.restrict hM
  -- 一阶项
  have h1 : ∀ i : Fin n, eLpNorm (fun x => θ x * J.jet [i] x
      + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u x) p μ
      ≤ ENNReal.ofReal M * B i + ENNReal.ofReal (Md i) * A := by
    intro i
    refine (eLpNorm_add_le (μ := μ) (f := fun x => θ x * J.jet [i] x)
      (g := fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u x) hp1).trans ?_
    refine add_le_add ?_ ?_
    · rw [hBdef]
      exact ext_eLpNorm_mul_le_of_abs_le hM0 (J.memLp [i] (by simp)).aestronglyMeasurable
        hθ.continuous.aestronglyMeasurable.restrict hM
    · rw [hAdef]
      exact ext_eLpNorm_mul_le_of_abs_le (hMd0 i) huLp.aestronglyMeasurable
        (ext_contDiff_fderiv_apply hθ _).continuous.aestronglyMeasurable.restrict (hMd i)
  -- 常数
  have hCeq : ENNReal.ofReal (M + ∑ i : Fin n, Md i)
      = ENNReal.ofReal M + ∑ i : Fin n, ENNReal.ofReal (Md i) := by
    rw [ENNReal.ofReal_add hM0 (Finset.sum_nonneg (fun i _ => hMd0 i)),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hMd0 i)]
  -- 组装求和
  calc eLpNorm (fun x => θ x * u x) p μ
        + ∑ i : Fin n, eLpNorm (Jt [i]) p μ
      = eLpNorm (fun x => θ x * u x) p μ
        + ∑ i : Fin n, eLpNorm (fun x => θ x * J.jet [i] x
            + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u x) p μ := by
        exact congrArg (fun z => eLpNorm (fun x => θ x * u x) p μ + z)
          (Finset.sum_congr rfl (fun i _ => by rw [hJt1 i]))
    _ ≤ ENNReal.ofReal M * A
          + ∑ i : Fin n, (ENNReal.ofReal M * B i + ENNReal.ofReal (Md i) * A) :=
        add_le_add h0 (Finset.sum_le_sum (fun i _ => h1 i))
    _ = ENNReal.ofReal M * A + (ENNReal.ofReal M * ∑ i : Fin n, B i
          + (∑ i : Fin n, ENNReal.ofReal (Md i)) * A) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    _ = (ENNReal.ofReal M + ∑ i : Fin n, ENNReal.ofReal (Md i)) * A
          + ENNReal.ofReal M * ∑ i : Fin n, B i := by
        ring
    _ ≤ (ENNReal.ofReal M + ∑ i : Fin n, ENNReal.ofReal (Md i)) * A
          + (ENNReal.ofReal M + ∑ i : Fin n, ENNReal.ofReal (Md i))
            * ∑ i : Fin n, B i := by
        refine add_le_add le_rfl ?_
        exact mul_le_mul' (le_add_right le_rfl) le_rfl
    _ = (ENNReal.ofReal M + ∑ i : Fin n, ENNReal.ofReal (Md i))
          * (A + ∑ i : Fin n, B i) := by ring
    _ = ENNReal.ofReal (M + ∑ i : Fin n, Md i) * (A + ∑ i : Fin n, B i) := by
        rw [← hCeq]

/-! ## 1.2 局部射流升级为全空间载体并保持半范数 -/

/-- **局部射流升级为全空间载体**：`φ ∈ W^{1,p}(Ω)`（笔记载体，由射流给出）、
`φ` 紧支撑且 `tsupport φ ⊆ Ω`、射流各阶也紧支撑且支撑含于 `Ω` 时，`φ ∈ W^{1,p}(ℝⁿ)`
（全空间载体），且两个半范数相等（后者用射流计算）。

证明照搬 `ext_exists_wkpENorm_truncation_le` 的「全空间族 + 零延拓」一段：
由 `extHasWeakDerivOn.of_tsupport_subset` 把 `Ω` 上的恒等式升级到全空间，
再用 `extJetENorm_congr_of_tsupport_subset` 把 `extJetENorm` 收缩回 `Ω`。 -/
theorem ext_exists_memWkpOn_univ_norm_of_jet {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω)
    (J : ExtWkpJet p 1 Ω φ)
    (hJsupp : ∀ is : MultiIndex n, is.length ≤ 1 → tsupport (J.jet is) ⊆ Ω)
    (hJc : ∀ is : MultiIndex n, is.length ≤ 1 → HasCompactSupport (J.jet is)) :
    ∃ h : MemWkpOn p 1 Set.univ φ, wkpENorm p 1 Set.univ φ h = wkpENormLocJet p 1 Ω J := by
  classical
  have hglob : MemWkpOn p 1 Set.univ φ :=
    J.extMemWkpOnLoc.memWkpOn_of_hasCompactSupport hΩ hp1 hφc hφs
  -- ── 全空间相干族
  have hG : ∀ is : MultiIndex n, is.length ≤ 1 → HasWeakDerivMulti φ is (J.jet is) := by
    intro is his
    match is, his with
    | [], _ => exact J.nil
    | [i], _ =>
        have hloc_step : extHasWeakDerivOn (J.jet []) (J.jet [i]) Ω i :=
          J.step ([] : MultiIndex n) i (by simp)
        have hglob_step : extHasWeakDerivOn (J.jet []) (J.jet [i]) Set.univ i := by
          refine extHasWeakDerivOn.of_tsupport_subset hΩ (hJc [] (by simp)) (hJc [i] (by simp))
            (hJsupp [] (by simp)) (hJsupp [i] (by simp)) ?_
          simpa using hloc_step
        have hLI1 : LocallyIntegrable (J.jet []) volume :=
          ext_locallyIntegrable_of_memLp_restrict_of_tsupport_subset hp1 hΩ.measurableSet
            (hJsupp [] (by simp)) (J.memLp [] (by simp))
        have hLI2 : LocallyIntegrable (J.jet [i]) volume :=
          ext_locallyIntegrable_of_memLp_restrict_of_tsupport_subset hp1 hΩ.measurableSet
            (hJsupp [i] (by simp)) (J.memLp [i] (by simp))
        have hwd : HasWeakDeriv (J.jet []) (J.jet [i]) i :=
          (extHasWeakDerivOn_iff_hasWeakDeriv hLI1 hLI2).mp hglob_step
        simpa [J.nil] using hasWeakDerivMulti_singleton hwd
    | _ :: _ :: _, his => exact absurd his (by simp)
  refine ⟨hglob, ?_⟩
  rw [extJetENorm_eq_wkpENorm hG hglob]
  rw [← extJetENorm_congr_of_tsupport_subset hΩ.measurableSet MeasurableSet.univ
    (Set.subset_univ Ω) hJsupp]
  rw [extJetENorm, wkpENormLocJet]
  exact Finset.sum_attach (s := listsUpTo (n := n) 1)
    (f := fun is => eLpNorm (J.jet is) p (volume.restrict Ω))

/-! ## 2. 缺口 B：沿卡拉回

`v ∈ W^{1,p}(ℝⁿ)`、`θ ∈ C_c^∞`、`tsupport θ ⊆ V ⊆ Ψ.source` 时
`θ·(v∘Ψ) ∈ W^{1,p}(ℝⁿ)` 且 `‖θ·(v∘Ψ)‖ ≤ C‖v‖`，`C` 只依赖 `θ, Ψ`（及 `p`），与 `v` 无关。

路线（上一轮定下）：把缺口 A 的复合估计 `ext_exists_wkpENormLoc_comp_le_loc` 用在
`Φ := Ψ.restr V'`（方向 `v ↦ v∘Φ`）上，再与截断的定量估计串联，常数取二者之积。
限制到 `V' = thickening ε (tsupport θ)` 是为了让 `|det DΦ.symm|` 在 `Φ.target` 上有界、
`volume Φ.target < ⊤`（这是缺口 A 的假设）。 -/

set_option maxHeartbeats 4000000 in
/-- **缺口 B：沿卡拉回的定量估计**（`theorem:ch05-扩张定理` L2598 的
`‖ū'_i∘Φ_i‖ ≤ C₁‖ū'_i‖` 与 L2695 的截断估计的合成，常数显式且与 `v` 无关）。

设 `v ∈ W^{1,p}(ℝⁿ)`、`Ψ` 是双向 `C¹` 的拉平卡、`V` 开且被紧集 `K ⊆ Ψ.source` 夹住、
`θ ∈ C_c^∞`、`tsupport θ ⊆ V`。则 `θ·(v∘Ψ) ∈ W^{1,p}(ℝⁿ)`（笔记载体），且存在
`C ≥ 0`（只依赖 `n, p, θ, Ψ, V, K`）使对一切这样的 `v`、
```
‖θ·(v∘Ψ)‖_{W^{1,p}(ℝⁿ)} ≤ C ‖v‖_{W^{1,p}(ℝⁿ)}.
``` -/
theorem ext_exists_comp_truncation_le [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V) (hVsub : V ⊆ Ψ.source)
    (hΨ : ContDiffOn ℝ 1 (⇑Ψ) Ψ.source)
    (hΨs : ContDiffOn ℝ 1 (⇑Ψ.symm) Ψ.target)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : MemWkpOn p 1 Set.univ v),
      ∃ h : MemWkpOn p 1 Set.univ (fun x => θ x * v (Ψ x)),
        wkpENorm p 1 Set.univ (fun x => θ x * v (Ψ x)) h
          ≤ ENNReal.ofReal C * wkpENorm p 1 Set.univ v hv := by
  classical
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  -- ═══ 几何准备：把卡限制到 `V' = thickening ε (tsupport θ)` ═══
  obtain ⟨ε, hε0, hε⟩ := hθc.isCompact.exists_cthickening_subset_open hVo hθs
  set V' : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening ε (tsupport θ) with hV'def
  have hV'open : IsOpen V' := Metric.isOpen_thickening
  have hV'V : V' ⊆ V := (Metric.thickening_subset_cthickening ε _).trans hε
  have hV'sub : V' ⊆ Ψ.source := hV'V.trans hVsub
  have hθV' : tsupport θ ⊆ V' := Metric.self_subset_thickening hε0 _
  have hKcpt : IsCompact (closure V') :=
    (hθc.isCompact.cthickening (r := ε)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening ε _)
  have hVK : V' ⊆ closure V' := subset_closure
  have hKO : closure V' ⊆ Ψ.source :=
    (Metric.closure_thickening_subset_cthickening ε _).trans (hε.trans hVsub)
  set Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    Ψ.restr V' with hΦdef
  have hΦcoe : ⇑Φ = ⇑Ψ := by rw [hΦdef]; simp [OpenPartialHomeomorph.restr]
  have hΦcoes : ⇑Φ.symm = ⇑Ψ.symm := by rw [hΦdef]; simp [OpenPartialHomeomorph.restr]
  have hΦsrc : Φ.source = Ψ.source ∩ V' := by
    rw [hΦdef, OpenPartialHomeomorph.restr_source' Ψ V' hV'open]
  have hΦtgt : Φ.target = Ψ.target ∩ Ψ.symm ⁻¹' V' := by
    rw [hΦdef, OpenPartialHomeomorph.restr_toPartialEquiv' Ψ V' hV'open,
      PartialEquiv.restr_target]
    rfl
  have hΦtgtK : Φ.target ⊆ Ψ '' closure V' := by
    intro y hy
    rw [hΦtgt] at hy
    exact ⟨Ψ.symm y, hVK hy.2, Ψ.right_inv hy.1⟩
  -- 行列式界（在 `Ψ '' K` 上）
  set Kd : Set (EuclideanSpace ℝ (Fin n)) := ⇑Ψ '' closure V' with hKddef
  have hKdcpt : IsCompact Kd := hKcpt.image_of_continuousOn (hΨ.continuousOn.mono hKO)
  have hKdT : Kd ⊆ Ψ.target := by
    rw [hKddef, ← OpenPartialHomeomorph.image_source_eq_target]
    exact Set.image_mono hKO
  obtain ⟨Cdet, hCdet0, hCdet⟩ :=
    ext_exists_det_fderiv_bound Ψ.open_target hΨs hKdcpt hKdT
  -- `DΦ = DΨ` 在 `Φ.source ⊆ K` 上的界
  have hbddK : ∀ k : Fin n, ∃ Mk : ℝ,
      ∀ x ∈ closure V', ‖(fderiv ℝ (⇑Ψ) x) (EuclideanSpace.single k 1)‖ ≤ Mk := by
    intro k
    have hcont : ContinuousOn
        (fun x => ‖(fderiv ℝ (⇑Ψ) x) (EuclideanSpace.single k 1)‖) Ψ.source := by
      have h1 : ContinuousOn (fun x => fderiv ℝ (⇑Ψ) x) Ψ.source :=
        hΨ.continuousOn_fderiv_of_isOpen Ψ.open_source (by simp)
      exact (h1.clm_apply continuousOn_const).norm
    obtain ⟨Mk, hMk⟩ := hKcpt.exists_bound_of_continuousOn (hcont.mono hKO)
    exact ⟨Mk, fun x hx => by simpa using hMk x hx⟩
  choose Mb hMb using hbddK
  set M : ℝ := ∑ k : Fin n, max (Mb k) 0 with hMdef
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun k _ => le_max_right _ _)
  have hM : ∀ x ∈ Φ.source, ∀ k : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single k 1)‖ ≤ M := by
    intro x hx k
    have hxK : x ∈ closure V' := by
      rw [hΦsrc] at hx
      exact hVK hx.2
    rw [hΦcoe]
    calc ‖(fderiv ℝ (⇑Ψ) x) (EuclideanSpace.single k 1)‖ ≤ max (Mb k) 0 :=
          le_trans (hMb k x hxK) (le_max_left _ _)
      _ ≤ M := Finset.single_le_sum (f := fun k => max (Mb k) 0)
          (fun i _ => le_max_right _ _) (Finset.mem_univ k)
  -- 逆卡的行列式界、体积有限
  have hCfun : ∀ y ∈ Φ.symm.source,
      ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ ENNReal.ofReal Cdet := by
    intro y hy
    have hy' : y ∈ Φ.target := by rwa [OpenPartialHomeomorph.symm_source] at hy
    rw [hΦcoes]
    exact ENNReal.ofReal_le_ofReal (hCdet y (hΦtgtK hy'))
  have hfinT : volume Φ.target ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hΦtgtK) hKdcpt.measure_lt_top)
  -- 卡与逆卡的 `C¹`
  have hΦcd : ContDiffOn ℝ 1 (⇑Φ) Φ.source := by
    rw [hΦcoe, hΦsrc]
    exact hΨ.mono Set.inter_subset_left
  have hΦsymmcd : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target := by
    rw [hΦcoes, hΦtgt]
    exact hΨs.mono Set.inter_subset_left
  -- ═══ 常数：截断常数 × 缺口 A 的常数 ═══
  obtain ⟨Mθ, hMθ0, hMθ⟩ := ext_exists_abs_bound_of_continuous hθ.continuous hθc
  have hdθ : ∀ i : Fin n, ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1)) :=
    fun i => ext_contDiff_fderiv_apply hθ _
  have hdθc : ∀ i : Fin n, HasCompactSupport
      (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1)) :=
    fun i => hasCompactSupport_fderiv_apply hθc _
  choose Mdθ hMdθ0 hMdθ using fun i : Fin n =>
    ext_exists_abs_bound_of_continuous (hdθ i).continuous (hdθc i)
  set Ctr : ℝ := Mθ + ∑ i : Fin n, Mdθ i with hCtrdef
  have hCtr0 : 0 ≤ Ctr := add_nonneg hMθ0 (Finset.sum_nonneg (fun i _ => hMdθ0 i))
  set CA : ℝ := Cdet ^ (1 / p.toReal) + (n : ℝ) * (M * Cdet ^ (1 / p.toReal)) with hCAdef
  have hCA0 : 0 ≤ CA := by
    rw [hCAdef]
    have h1 : (0:ℝ) ≤ Cdet ^ (1 / p.toReal) := Real.rpow_nonneg hCdet0 _
    have h2 : (0:ℝ) ≤ M * Cdet ^ (1 / p.toReal) := mul_nonneg hM0 h1
    have h3 : (0:ℝ) ≤ (n : ℝ) * (M * Cdet ^ (1 / p.toReal)) :=
      mul_nonneg (Nat.cast_nonneg n) h2
    linarith
  have hpow : ENNReal.ofReal Cdet ^ (1 / p.toReal)
      = ENNReal.ofReal (Cdet ^ (1 / p.toReal)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (x := Cdet) (p := 1 / p.toReal) hCdet0
      (by positivity : (0:ℝ) ≤ 1 / p.toReal)]
  have hΛ : ENNReal.ofReal Cdet ^ (1 / p.toReal)
        + (n : ℝ≥0∞) * (ENNReal.ofReal M * ENNReal.ofReal Cdet ^ (1 / p.toReal))
      = ENNReal.ofReal CA := by
    have h1 : (0:ℝ) ≤ Cdet ^ (1 / p.toReal) := Real.rpow_nonneg hCdet0 _
    have h2 : (0:ℝ) ≤ M * Cdet ^ (1 / p.toReal) := mul_nonneg hM0 h1
    have h3 : (0:ℝ) ≤ (n:ℝ) * (M * Cdet ^ (1 / p.toReal)) :=
      mul_nonneg (Nat.cast_nonneg n) h2
    rw [hpow, hCAdef, ENNReal.ofReal_add h1 h3]
    congr 1
    rw [show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) from (ENNReal.ofReal_natCast n).symm,
      ← ENNReal.ofReal_mul hM0,
      ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (n:ℝ))]
  refine ⟨Ctr * CA, mul_nonneg hCtr0 hCA0, ?_⟩
  intro v hv
  -- ═══ 缺口 A：`v∘Φ` 的成员性与范数 ═══
  have hvloc : extMemWkpOnLoc p 1 Φ.target v :=
    extMemWkpOnLoc.of_memWkpOn (hv.mono_set (Set.subset_univ Φ.target))
  obtain ⟨hcomp, hcomp_le⟩ :=
    ext_exists_wkpENormLoc_comp_le_loc hp1 hp Φ hΦcd hΦsymmcd hCfun ENNReal.ofReal_ne_top
      hfinT hvloc hM0 hM
  -- ═══ 截断的定量估计 ═══
  have hθΦsrc : tsupport θ ⊆ Φ.source := by
    rw [hΦsrc]
    exact fun a ha => ⟨hθs.trans hVsub ha, hθV' ha⟩
  obtain ⟨Jtr, hJtrsupp, hJtrc, hJtrle⟩ :=
    ext_exists_truncation_jet_le_const hp1 Φ.open_source hcomp hθ hθc hθΦsrc hMθ0 hMθ
      hMdθ0 hMdθ
  -- ═══ 升级到全空间载体，范数用射流计算 ═══
  have hcpt : HasCompactSupport (fun x => θ x * v (Φ x)) := hθc.mul_right
  have hsupp : tsupport (fun x => θ x * v (Φ x)) ⊆ Φ.source :=
    (ext_tsupport_mul_subset_left (A := fun x => v (Φ x)) (ψ := θ)).trans hθΦsrc
  have hJtrsupp' : ∀ is : MultiIndex n, is.length ≤ 1 → tsupport (Jtr.jet is) ⊆ Φ.source :=
    fun is his => (hJtrsupp is his).trans hθΦsrc
  obtain ⟨hglob, hglobeq⟩ :=
    ext_exists_memWkpOn_univ_norm_of_jet hp1 Φ.open_source hcpt hsupp Jtr hJtrsupp' hJtrc
  -- ═══ 范数链条 ═══
  have hvtgt : wkpENormLoc p 1 Φ.target v hvloc
      = wkpENorm p 1 Φ.target v (hv.mono_set (Set.subset_univ Φ.target)) :=
    ext_wkpENormLoc_eq_wkpENorm hp1 Φ.open_target hvloc _
  have hmono : wkpENorm p 1 Φ.target v (hv.mono_set (Set.subset_univ Φ.target))
      ≤ wkpENorm p 1 Set.univ v hv :=
    ext_wkpENorm_mono_set (Set.subset_univ Φ.target) hv _
  have hchain : wkpENormLocJet p 1 Φ.source Jtr
      ≤ ENNReal.ofReal (Ctr * CA) * wkpENorm p 1 Set.univ v hv := by
    calc wkpENormLocJet p 1 Φ.source Jtr
        ≤ ENNReal.ofReal Ctr * wkpENormLoc p 1 Φ.source (fun x => v (Φ x)) hcomp := hJtrle
      _ ≤ ENNReal.ofReal Ctr
            * ((ENNReal.ofReal Cdet ^ (1 / p.toReal)
                + (n : ℝ≥0∞) * (ENNReal.ofReal M * ENNReal.ofReal Cdet ^ (1 / p.toReal)))
              * wkpENormLoc p 1 Φ.target v hvloc) := by
          exact mul_le_mul' le_rfl hcomp_le
      _ = ENNReal.ofReal Ctr
            * (ENNReal.ofReal CA * wkpENormLoc p 1 Φ.target v hvloc) := by rw [hΛ]
      _ = ENNReal.ofReal Ctr
            * (ENNReal.ofReal CA * wkpENorm p 1 Φ.target v (hv.mono_set (Set.subset_univ Φ.target))) := by
          rw [hvtgt]
      _ ≤ ENNReal.ofReal Ctr
            * (ENNReal.ofReal CA * wkpENorm p 1 Set.univ v hv) := by
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hmono)
      _ = ENNReal.ofReal (Ctr * CA) * wkpENorm p 1 Set.univ v hv := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCtr0]
  refine ⟨hglob, ?_⟩
  have hmain : wkpENorm p 1 Set.univ (fun x => θ x * v (Φ x)) hglob
      ≤ ENNReal.ofReal (Ctr * CA) * wkpENorm p 1 Set.univ v hv := by
    rw [hglobeq]
    exact hchain
  simpa only [hΦcoe] using hmain

/-! ## 2.2 常数合并工具 -/

/-- 四个非负实常数的 `ofReal` 乘积合并：`∏ ofReal aᵢ * X = ofReal (∏ aᵢ) * X`。 -/
theorem ext_ofReal_four_mul {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (_hd : 0 ≤ d)
    (X : ℝ≥0∞) :
    ENNReal.ofReal a * (ENNReal.ofReal b * (ENNReal.ofReal c * (ENNReal.ofReal d * X)))
      = ENNReal.ofReal (a * (b * (c * d))) * X := by
  set P1 : ℝ := a * b with hP1def
  set P2 : ℝ := P1 * c with hP2def
  set P3 : ℝ := P2 * d with hP3def
  have hP1' : ENNReal.ofReal a * ENNReal.ofReal b = ENNReal.ofReal P1 :=
    (ENNReal.ofReal_mul ha).symm
  have hP2' : ENNReal.ofReal P1 * ENNReal.ofReal c = ENNReal.ofReal P2 :=
    (ENNReal.ofReal_mul (by rw [hP1def]; positivity)).symm
  have hP3' : ENNReal.ofReal P2 * ENNReal.ofReal d = ENNReal.ofReal P3 :=
    (ENNReal.ofReal_mul (by rw [hP2def]; positivity)).symm
  calc ENNReal.ofReal a * (ENNReal.ofReal b * (ENNReal.ofReal c * (ENNReal.ofReal d * X)))
      = (ENNReal.ofReal a * ENNReal.ofReal b)
          * (ENNReal.ofReal c * (ENNReal.ofReal d * X)) := by rw [← mul_assoc]
    _ = ENNReal.ofReal P1 * (ENNReal.ofReal c * (ENNReal.ofReal d * X)) := by rw [hP1']
    _ = (ENNReal.ofReal P1 * ENNReal.ofReal c) * (ENNReal.ofReal d * X) := by rw [← mul_assoc]
    _ = ENNReal.ofReal P2 * (ENNReal.ofReal d * X) := by rw [hP2']
    _ = (ENNReal.ofReal P2 * ENNReal.ofReal d) * X := by rw [← mul_assoc]
    _ = ENNReal.ofReal P3 * X := by rw [hP3']
    _ = ENNReal.ofReal (a * (b * (c * d))) * X := by
        rw [show P3 = a * (b * (c * d)) from by rw [hP3def, hP2def, hP1def]; ring]

/-! ## 3. 边界片：缺口 A + 目标侧截断 + 反射 + 缺口 B

笔记 L2553–2626（Step 2）与 L2629–2707（Step 3 的边界片）：对拉平卡 `Ψ`，把
`w = u∘Ψ.symm` 推到目标侧（缺口 A，常数 `C₁`），乘目标侧截断 `χ`（跨界面，`tsupport χ ∩ H ⊆ Ω`
由 `Ψ''(U ∩ V) = Ψ.target ∩ H` 保证），作偶反射（常数 `2`），再沿卡乘 `θ` 拉回
（缺口 B，常数 `C̃₁`）。最终 `P = θ·(vext∘Ψ)`，常数 `C̃₁·2·C_χ·C₁`。

`P` 在 `U` 上等于 `θ·u`：`x ∈ U` 且 `θ x ≠ 0` 时 `Ψ x ∈ Ψ''(U ∩ V)` 落在 `H` 内，
反射回到 `w`，`χ = 1` 且 `u(Ψ.symm(Ψ x)) = u x`。 -/

set_option maxHeartbeats 8000000 in
/-- **边界片的定量估计**（`theorem:ch05-扩张定理` Step 2 + Step 3 的边界片）。

`U` 开、`u ∈ W^{1,p}(U)`（笔记载体）、`Ψ` 双向 `C¹` 的拉平卡、
`Ψ '' (U ∩ V) = Ψ.target ∩ {0 < y_t}`、`θ ∈ C_c^∞`、`tsupport θ ⊆ V`。则存在
`C ≥ 0`（只依赖 `n, p, Ψ, V, θ`）与 `P ∈ W^{1,p}(ℝⁿ)`，使 `P = θ·u` 于 `U`，且
`‖P‖_{W^{1,p}(ℝⁿ)} ≤ C ‖u‖_{W^{1,p}(U)}`，常数与 `u` 无关。 -/
theorem ext_exists_chart_piece_norm [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V) (hVsub : V ⊆ Ψ.source)
    (hΨ : ContDiffOn ℝ 1 (⇑Ψ) Ψ.source)
    (hΨs : ContDiffOn ℝ 1 (⇑Ψ.symm) Ψ.target)
    (hflat : Ψ '' (U ∩ V) = {y | y ∈ Ψ.target ∧ 0 < y (lastCoord (n := n))})
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθV : tsupport θ ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc p 1 U u),
      ∃ (P : EuclideanSpace ℝ (Fin n) → ℝ) (hP : MemWkpOn p 1 Set.univ P),
        (∀ x ∈ U, P x = θ x * u x) ∧
        wkpENorm p 1 Set.univ P hP ≤ ENNReal.ofReal C * wkpENormLoc p 1 U u hu := by
  classical
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < x (lastCoord (n := n))} with hHdef
  have hHmeas : MeasurableSet H := by
    rw [hHdef]
    exact measurableSet_lt measurable_const (by fun_prop)
  -- ═══ 1. 收紧到 `V' = thickening ε (tsupport θ)`
  obtain ⟨ε, hε0, hε⟩ := hθc.isCompact.exists_cthickening_subset_open hVo hθV
  set V' : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening ε (tsupport θ) with hV'def
  have hV'open : IsOpen V' := Metric.isOpen_thickening
  have hV'V : V' ⊆ V := (Metric.thickening_subset_cthickening ε _).trans hε
  have hV'sub : V' ⊆ Ψ.source := hV'V.trans hVsub
  have hθV' : tsupport θ ⊆ V' := Metric.self_subset_thickening hε0 _
  have hKcpt : IsCompact (closure V') :=
    (hθc.isCompact.cthickening (r := ε)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening ε _)
  have hclV : closure V' ⊆ V :=
    (Metric.closure_thickening_subset_cthickening ε _).trans hε
  have hclsrc : closure V' ⊆ Ψ.source := hclV.trans hVsub
  -- ═══ 2. 限制卡 `ΦA = (Ψ ↾ (U ∩ V'))^{-1}`，目标区域 `Ω = ΦA.source = Ψ '' (U ∩ V')`
  --     （LaTeX L2554–2558：`u_i' := u∘Ψ_i` 于 `B_i^+`）
  set ΦA : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    (Ψ.restr (U ∩ V')).symm with hΦAdef
  have hΦAcoe : ⇑ΦA = ⇑Ψ.symm := by rw [hΦAdef]; simp [OpenPartialHomeomorph.restr]
  have hΦAcoes : ⇑ΦA.symm = ⇑Ψ := by rw [hΦAdef]; simp [OpenPartialHomeomorph.restr]
  have hΦAtgt : ΦA.target = U ∩ V' := by
    rw [hΦAdef, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.restr_source' Ψ (U ∩ V') (hUo.inter hV'open)]
    exact Set.inter_eq_right.mpr (Set.inter_subset_right.trans hV'sub)
  have hΦAsrc : ΦA.source = ⇑Ψ '' (U ∩ V') := by
    rw [hΦAdef, OpenPartialHomeomorph.symm_source]
    exact ext_restr_target_eq_image Ψ (hUo.inter hV'open)
      (Set.inter_subset_right.trans hV'sub)
  have hΦAsrcT : ΦA.source ⊆ Ψ.target := by
    rw [hΦAsrc, ← OpenPartialHomeomorph.image_source_eq_target]
    exact Set.image_mono (Set.inter_subset_right.trans hV'sub)
  set Ω : Set (EuclideanSpace ℝ (Fin n)) := ΦA.source with hΩdef
  have hΩopen : IsOpen Ω := ΦA.open_source
  have hΩmeas : MeasurableSet Ω := hΩopen.measurableSet
  have hΩeq : Ω = ⇑Ψ '' (U ∩ V') := hΩdef.trans hΦAsrc
  have hΩH : Ω ⊆ H := by
    rw [hΩeq]
    have h1 : ⇑Ψ '' (U ∩ V') ⊆ ⇑Ψ '' (U ∩ V) :=
      Set.image_mono (fun x hx => ⟨hx.1, hV'V hx.2⟩)
    have h2 : ⇑Ψ '' (U ∩ V) ⊆ H := by
      rw [hflat, hHdef]
      exact fun y hy => hy.2
    exact h1.trans h2
  -- ═══ 3. 几何常数：`|det DΨ|` 在 `closure V'` 上、`DΨ.symm` 在 `Ψ '' closure V'` 上
  obtain ⟨Cdet, hCdet0, hCdet⟩ := ext_exists_det_fderiv_bound Ψ.open_source hΨ hKcpt hclsrc
  set Kd : Set (EuclideanSpace ℝ (Fin n)) := ⇑Ψ '' closure V' with hKddef
  have hKdcpt : IsCompact Kd := hKcpt.image_of_continuousOn (hΨ.continuousOn.mono hclsrc)
  have hKdT : Kd ⊆ Ψ.target := by
    rw [hKddef, ← OpenPartialHomeomorph.image_source_eq_target]
    exact Set.image_mono hclsrc
  have hΦAsrcK : Ω ⊆ Kd := by
    rw [hΩeq]
    exact Set.image_mono (Set.inter_subset_right.trans subset_closure)
  have hbdd : ∀ k : Fin n, ∃ Mk : ℝ,
      ∀ y ∈ Kd, ‖(fderiv ℝ (⇑Ψ.symm) y) (EuclideanSpace.single k 1)‖ ≤ Mk := by
    intro k
    have hcont : ContinuousOn
        (fun y => ‖(fderiv ℝ (⇑Ψ.symm) y) (EuclideanSpace.single k 1)‖) Ψ.target := by
      have h1 : ContinuousOn (fun y => fderiv ℝ (⇑Ψ.symm) y) Ψ.target :=
        hΨs.continuousOn_fderiv_of_isOpen Ψ.open_target (by simp)
      exact (h1.clm_apply continuousOn_const).norm
    obtain ⟨Mk, hMk⟩ := hKdcpt.exists_bound_of_continuousOn (hcont.mono hKdT)
    exact ⟨Mk, fun y hy => by simpa using hMk y hy⟩
  choose Mb hMb using hbdd
  set M : ℝ := ∑ k : Fin n, max (Mb k) 0 with hMdef
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun k _ => le_max_right _ _)
  have hM : ∀ x ∈ ΦA.source, ∀ k : Fin n,
      ‖(fderiv ℝ (⇑ΦA) x) (EuclideanSpace.single k 1)‖ ≤ M := by
    intro x hx k
    have hxK : x ∈ Kd := hΦAsrcK hx
    rw [hΦAcoe]
    calc ‖(fderiv ℝ (⇑Ψ.symm) x) (EuclideanSpace.single k 1)‖ ≤ max (Mb k) 0 :=
          le_trans (hMb k x hxK) (le_max_left _ _)
      _ ≤ M := Finset.single_le_sum (f := fun k => max (Mb k) 0)
          (fun i _ => le_max_right _ _) (Finset.mem_univ k)
  have hCfun : ∀ y ∈ ΦA.symm.source,
      ENNReal.ofReal |(fderiv ℝ (⇑ΦA.symm) y).det| ≤ ENNReal.ofReal Cdet := by
    intro y hy
    have hy' : y ∈ ΦA.target := by rwa [OpenPartialHomeomorph.symm_source] at hy
    have hyK : y ∈ closure V' := by
      rw [hΦAtgt] at hy'
      exact subset_closure hy'.2
    rw [hΦAcoes]
    exact ENNReal.ofReal_le_ofReal (hCdet y hyK)
  have hfinT : volume ΦA.target ≠ ⊤ := by
    rw [hΦAtgt]
    exact ne_of_lt (lt_of_le_of_lt
      (measure_mono (Set.inter_subset_right.trans subset_closure)) hKcpt.measure_lt_top)
  have hΦAcd : ContDiffOn ℝ 1 (⇑ΦA) ΦA.source := by
    rw [hΦAcoe]
    exact hΨs.mono hΦAsrcT
  have hΦAsymmcd : ContDiffOn ℝ 1 (⇑ΦA.symm) ΦA.target := by
    rw [hΦAcoes, hΦAtgt]
    exact hΨ.mono (Set.inter_subset_right.trans hV'sub)
  -- ═══ 4. 常数 `C_A`（缺口 A；LaTeX L2588–2600 的 `C₁`）
  set CA : ℝ := Cdet ^ (1 / p.toReal) + (n : ℝ) * (M * Cdet ^ (1 / p.toReal)) with hCAdef
  have hCA0 : 0 ≤ CA := by
    rw [hCAdef]
    have h1 : (0:ℝ) ≤ Cdet ^ (1 / p.toReal) := Real.rpow_nonneg hCdet0 _
    have h2 : (0:ℝ) ≤ M * Cdet ^ (1 / p.toReal) := mul_nonneg hM0 h1
    have h3 : (0:ℝ) ≤ (n : ℝ) * (M * Cdet ^ (1 / p.toReal)) :=
      mul_nonneg (Nat.cast_nonneg n) h2
    linarith
  have hpow : ENNReal.ofReal Cdet ^ (1 / p.toReal)
      = ENNReal.ofReal (Cdet ^ (1 / p.toReal)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (x := Cdet) (p := 1 / p.toReal) hCdet0
      (by positivity : (0:ℝ) ≤ 1 / p.toReal)]
  have hΛ : ENNReal.ofReal Cdet ^ (1 / p.toReal)
        + (n : ℝ≥0∞) * (ENNReal.ofReal M * ENNReal.ofReal Cdet ^ (1 / p.toReal))
      = ENNReal.ofReal CA := by
    have h1 : (0:ℝ) ≤ Cdet ^ (1 / p.toReal) := Real.rpow_nonneg hCdet0 _
    have h2 : (0:ℝ) ≤ M * Cdet ^ (1 / p.toReal) := mul_nonneg hM0 h1
    have h3 : (0:ℝ) ≤ (n:ℝ) * (M * Cdet ^ (1 / p.toReal)) :=
      mul_nonneg (Nat.cast_nonneg n) h2
    rw [hpow, hCAdef, ENNReal.ofReal_add h1 h3]
    congr 1
    rw [show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) from (ENNReal.ofReal_natCast n).symm,
      ← ENNReal.ofReal_mul hM0,
      ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (n:ℝ))]
  -- ═══ 5. 目标侧截断 `χ`（LaTeX L2629–2633 的 `ζ_i ∈ C_c^∞(W_i)`）
  have hSimg : IsCompact (⇑Ψ '' tsupport θ) :=
    hθc.isCompact.image_of_continuousOn (hΨ.continuousOn.mono (hθV.trans hVsub))
  have hV'imgopen : IsOpen (⇑Ψ '' V') := by
    have h := (Ψ.restr V').open_target
    rwa [ext_restr_target_eq_image Ψ hV'open hV'sub] at h
  obtain ⟨Wχ, -, hSsubW, -, χ, hχ, hχc, hχs, -, -, hχ1⟩ :=
    exists_smoothPartitionOfUnity_compact hV'imgopen hSimg (Set.image_mono hθV')
  -- `tsupport χ ∩ H ⊆ Ω`
  have hsub0 : H ∩ (⇑Ψ '' V') ⊆ Ω := by
    intro y hy
    obtain ⟨hyH, x, hxV', rfl⟩ := hy
    have hxsrc : x ∈ Ψ.source := hV'sub hxV'
    have hytgt : Ψ x ∈ Ψ.target := Ψ.map_source hxsrc
    have hxU : x ∈ U := by
      have h1 : Ψ x ∈ {y | y ∈ Ψ.target ∧ 0 < y (lastCoord (n := n))} := ⟨hytgt, hyH⟩
      rw [← hflat] at h1
      obtain ⟨z, hz, hzx⟩ := h1
      have hzsrc : z ∈ Ψ.source := hVsub hz.2
      have hzx' : z = x := by
        rw [← OpenPartialHomeomorph.left_inv Ψ hzsrc, hzx,
          OpenPartialHomeomorph.left_inv Ψ hxsrc]
      rw [← hzx']
      exact hz.1
    rw [hΩeq]
    exact ⟨x, ⟨hxU, hxV'⟩, rfl⟩
  have hsupp : tsupport χ ∩ H ⊆ Ω := fun y hy => hsub0 ⟨hy.2, hχs hy.1⟩
  obtain ⟨Mχ, hMχ0, hMχ⟩ := ext_exists_abs_bound_of_continuous hχ.continuous hχc
  have hdχ : ∀ i : Fin n, ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun y => (fderiv ℝ χ y) (EuclideanSpace.single i 1)) :=
    fun i => ext_contDiff_fderiv_apply hχ _
  have hdχc : ∀ i : Fin n, HasCompactSupport
      (fun y => (fderiv ℝ χ y) (EuclideanSpace.single i 1)) :=
    fun i => hasCompactSupport_fderiv_apply hχc _
  choose Mdχ hMdχ0 hMdχ using fun i : Fin n =>
    ext_exists_abs_bound_of_continuous (hdχ i).continuous (hdχc i)
  set Cχ : ℝ := Mχ + ∑ i : Fin n, Mdχ i with hCχdef
  have hCχ0 : 0 ≤ Cχ := add_nonneg hMχ0 (Finset.sum_nonneg (fun i _ => hMdχ0 i))
  -- ═══ 6. 缺口 B 的常数
  obtain ⟨CB, hCB0, hCB⟩ :=
    ext_exists_comp_truncation_le hp1 hp Ψ hVo hVsub hΨ hΨs hθ hθc hθV
  refine ⟨CB * (2 * (Cχ * CA)), mul_nonneg hCB0
    (mul_nonneg two_pos.le (mul_nonneg hCχ0 hCA0)), ?_⟩
  intro u hu
  -- ═══ 7. 缺口 A：`w = u∘ΦA` 的射流与范数
  have hsubU : ΦA.target ⊆ U := by
    rw [hΦAtgt]
    exact Set.inter_subset_left
  have huA : extMemWkpOnLoc p 1 ΦA.target u := hu.mono le_rfl hsubU
  obtain ⟨hcomp, hcomp_le⟩ :=
    ext_exists_wkpENormLoc_comp_le_loc hp1 hp ΦA hΦAcd hΦAsymmcd hCfun ENNReal.ofReal_ne_top
      hfinT huA hM0 hM
  set J : ExtWkpJet p 1 Ω (fun x => u (ΦA x)) := extWkpJetOf hcomp with hJdef
  have hJnl : J.jet [] = fun x => u (ΦA x) := J.nil
  have hAle : wkpENormLoc p 1 ΦA.target u huA ≤ wkpENormLoc p 1 U u hu :=
    ext_wkpENormLoc_mono_set hp1 ΦA.open_target hUo hsubU hu
  have hJle : wkpENormLocJet p 1 Ω J ≤ ENNReal.ofReal CA * wkpENormLoc p 1 U u hu := by
    have h1 : wkpENormLoc p 1 Ω (fun x => u (ΦA x)) hcomp
        ≤ ENNReal.ofReal CA * wkpENormLoc p 1 U u hu := by
      refine hcomp_le.trans ?_
      rw [hΛ]
      exact mul_le_mul' le_rfl hAle
    rwa [← wkpENormLoc_eq_jet ΦA.open_source hp1 hcomp J]
  -- ═══ 8. `χ·w` 与候选导数的 `Lᵖ` 与范数（在 `Ω` 上；LaTeX L2678–2697 的 `eq:ch05-统一-zeta`）
  have hwLp : MemLp (J.jet []) p (volume.restrict Ω) := J.memLp [] (by simp)
  have hχwΩ : MemLp (fun y => χ y * J.jet [] y) p (volume.restrict Ω) :=
    ext_memLp_mul_of_abs_le hMχ0 hwLp hχ.continuous.aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall hMχ)
  have hdχwΩ : ∀ i : Fin n, MemLp
      (fun y => (fderiv ℝ χ y) (EuclideanSpace.single i 1) * J.jet [] y)
      p (volume.restrict Ω) := by
    intro i
    exact ext_memLp_mul_of_abs_le (hMdχ0 i) hwLp
      (hdχ i).continuous.aestronglyMeasurable.restrict (Filter.Eventually.of_forall (hMdχ i))
  have hGΩ : ∀ i : Fin n, MemLp (fun y => χ y * J.jet [i] y
      + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * J.jet [] y) p (volume.restrict Ω) := by
    intro i
    exact (ext_memLp_mul_of_abs_le hMχ0 (J.memLp [i] (by simp))
      hχ.continuous.aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall hMχ)).add (hdχwΩ i)
  have h0n : eLpNorm (fun y => χ y * J.jet [] y) p (volume.restrict Ω)
      ≤ ENNReal.ofReal Mχ * eLpNorm (J.jet []) p (volume.restrict Ω) :=
    ext_eLpNorm_mul_le_of_abs_le hMχ0 hwLp.aestronglyMeasurable
      hχ.continuous.aestronglyMeasurable.restrict hMχ
  have h1n : ∀ i : Fin n, eLpNorm (fun y => χ y * J.jet [i] y
      + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * J.jet [] y) p (volume.restrict Ω)
      ≤ ENNReal.ofReal Mχ * eLpNorm (J.jet [i]) p (volume.restrict Ω)
        + ENNReal.ofReal (Mdχ i) * eLpNorm (J.jet []) p (volume.restrict Ω) := by
    intro i
    refine (eLpNorm_add_le (μ := volume.restrict Ω) (f := fun y => χ y * J.jet [i] y)
      (g := fun y => (fderiv ℝ χ y) (EuclideanSpace.single i 1) * J.jet [] y) hp1).trans ?_
    refine add_le_add ?_ ?_
    · exact ext_eLpNorm_mul_le_of_abs_le hMχ0 (J.memLp [i] (by simp)).aestronglyMeasurable
        hχ.continuous.aestronglyMeasurable.restrict hMχ
    · exact ext_eLpNorm_mul_le_of_abs_le (hMdχ0 i) hwLp.aestronglyMeasurable
        (hdχ i).continuous.aestronglyMeasurable.restrict (hMdχ i)
  have hCχeq : ENNReal.ofReal Cχ
      = ENNReal.ofReal Mχ + ∑ i : Fin n, ENNReal.ofReal (Mdχ i) := by
    rw [hCχdef, ENNReal.ofReal_add hMχ0 (Finset.sum_nonneg (fun i _ => hMdχ0 i)),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hMdχ0 i)]
  have hCn : eLpNorm (fun y => χ y * J.jet [] y) p (volume.restrict Ω)
        + ∑ i : Fin n, eLpNorm (fun y => χ y * J.jet [i] y
            + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * J.jet [] y) p (volume.restrict Ω)
      ≤ ENNReal.ofReal Cχ * wkpENormLocJet p 1 Ω J := by
    rw [wkpENormLocJet_one_eq (J := J), hCχeq]
    calc eLpNorm (fun y => χ y * J.jet [] y) p (volume.restrict Ω)
          + ∑ i : Fin n, eLpNorm (fun y => χ y * J.jet [i] y
              + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * J.jet [] y) p (volume.restrict Ω)
        ≤ ENNReal.ofReal Mχ * eLpNorm (J.jet []) p (volume.restrict Ω)
            + ∑ i : Fin n, (ENNReal.ofReal Mχ * eLpNorm (J.jet [i]) p (volume.restrict Ω)
              + ENNReal.ofReal (Mdχ i) * eLpNorm (J.jet []) p (volume.restrict Ω)) :=
          add_le_add h0n (Finset.sum_le_sum (fun i _ => h1n i))
      _ = ENNReal.ofReal Mχ * eLpNorm (J.jet []) p (volume.restrict Ω)
            + (ENNReal.ofReal Mχ * ∑ i : Fin n, eLpNorm (J.jet [i]) p (volume.restrict Ω)
              + (∑ i : Fin n, ENNReal.ofReal (Mdχ i))
                * eLpNorm (J.jet []) p (volume.restrict Ω)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      _ = (ENNReal.ofReal Mχ + ∑ i : Fin n, ENNReal.ofReal (Mdχ i))
            * eLpNorm (J.jet []) p (volume.restrict Ω)
          + ENNReal.ofReal Mχ * ∑ i : Fin n, eLpNorm (J.jet [i]) p (volume.restrict Ω) := by
          ring
      _ ≤ (ENNReal.ofReal Mχ + ∑ i : Fin n, ENNReal.ofReal (Mdχ i))
            * eLpNorm (J.jet []) p (volume.restrict Ω)
          + (ENNReal.ofReal Mχ + ∑ i : Fin n, ENNReal.ofReal (Mdχ i))
            * ∑ i : Fin n, eLpNorm (J.jet [i]) p (volume.restrict Ω) := by
          refine add_le_add le_rfl ?_
          exact mul_le_mul' (le_add_right le_rfl) le_rfl
      _ = (ENNReal.ofReal Mχ + ∑ i : Fin n, ENNReal.ofReal (Mdχ i))
            * (eLpNorm (J.jet []) p (volume.restrict Ω)
              + ∑ i : Fin n, eLpNorm (J.jet [i]) p (volume.restrict Ω)) := by
          ring
  -- ═══ 9. 搬到半空间 `H` 上
  have hzero : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, (∀ y ∈ H, y ∉ Ω → f y = 0) →
      eLpNorm f p (volume.restrict H) = eLpNorm f p (volume.restrict Ω) :=
    fun f hf => ext_eLpNorm_restrict_eq_of_eq_zero_off hΩmeas hHmeas hΩH hf
  have hχwzero : ∀ y ∈ H, y ∉ Ω → (fun y => χ y * J.jet [] y) y = 0 := by
    intro y hyH hyΩ
    have hy' : y ∉ tsupport χ := fun hc => hyΩ (hsub0 ⟨hyH, hχs hc⟩)
    show χ y * J.jet [] y = 0
    rw [image_eq_zero_of_notMem_tsupport hy']
    ring
  have hGzero : ∀ (i : Fin n) (y : EuclideanSpace ℝ (Fin n)), y ∈ H → y ∉ Ω →
      (fun y => χ y * J.jet [i] y
        + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * J.jet [] y) y = 0 := by
    intro i y hyH hyΩ
    have hy' : y ∉ tsupport χ := fun hc => hyΩ (hsub0 ⟨hyH, hχs hc⟩)
    have hy'' : y ∉ tsupport (fun y => (fderiv ℝ χ y) (EuclideanSpace.single i 1)) :=
      fun hc => hy' ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)) hc)
    show χ y * J.jet [i] y
      + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * J.jet [] y = 0
    rw [image_eq_zero_of_notMem_tsupport hy', image_eq_zero_of_notMem_tsupport hy'']
    ring
  have hχwH : MemLp (fun y => χ y * J.jet [] y) p (volume.restrict H) :=
    ext_memLp_restrict_of_eq_zero_off hΩmeas hHmeas hΩH hχwzero hχwΩ
  have hGH : ∀ i : Fin n, MemLp (fun y => χ y * J.jet [i] y
      + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * J.jet [] y) p (volume.restrict H) :=
    fun i => ext_memLp_restrict_of_eq_zero_off hΩmeas hHmeas hΩH (hGzero i) (hGΩ i)
  have hweaks : ∀ i : Fin n, extHasWeakDerivOn (fun y => χ y * J.jet [] y)
      (fun y => χ y * J.jet [i] y
        + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * J.jet [] y) H i :=
    fun i => (J.step ([] : MultiIndex n) i (by simp)).mul_local_halfspace
      (J.locallyIntegrableOn hp1 (by simp)) (J.locallyIntegrableOn hp1 (by simp)) hχ hsupp
  -- ═══ 10. 偶反射（常数 `2`；LaTeX L2574–2582 的 `eq:ch05-统一-反射估计`）
  have hreflEx :=
    ext_exists_halfspaceOn_reflection_norm (n := n) (p := p) hp1 hχwH hGH hweaks
  -- 反射后的函数（`u` 取 `f = χ·w`）；用 `Classical.choose` 取出反射定理的见证，
  -- 避免对含 `≤` 的目标做依赖消去
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    if 0 ≤ y (lastCoord (n := n)) then χ y * J.jet [] y
    else χ (extShear (1 : ℝ) y) * J.jet [] (extShear (1 : ℝ) y) with hFdef
  have hvext : MemWkpOn p 1 Set.univ F := Classical.choose hreflEx
  have hvexteq : Set.EqOn F (fun y => χ y * J.jet [] y) H := (Classical.choose_spec hreflEx).1
  have hvextnorm : wkpENorm p 1 Set.univ F hvext
      ≤ ENNReal.ofReal 2 * (eLpNorm (fun y => χ y * J.jet [] y) p (volume.restrict H)
        + ∑ i : Fin n, eLpNorm (fun y => χ y * J.jet [i] y
          + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * J.jet [] y) p (volume.restrict H)) :=
    (Classical.choose_spec hreflEx).2
  -- ═══ 11. 沿卡拉回（缺口 B；LaTeX L2594–2600 的 `C₁` 那一步）
  obtain ⟨hP, hPnorm⟩ := hCB F hvext
  refine ⟨fun x => θ x * F (Ψ x), hP, ?_, ?_⟩
  · -- `P = θ·u` 于 `U`
    intro x hxU
    by_cases hx0 : θ x = 0
    · show θ x * F (Ψ x) = θ x * u x
      rw [hx0]
      ring
    · have hxS : x ∈ tsupport θ :=
        subset_tsupport θ (by rw [Function.mem_support]; exact hx0)
      have hxV : x ∈ V := hθV hxS
      have hxsrc : x ∈ Ψ.source := hVsub hxV
      have hxH : Ψ x ∈ H := by
        have h1 : Ψ x ∈ {y | y ∈ Ψ.target ∧ 0 < y (lastCoord (n := n))} := by
          rw [← hflat]
          exact ⟨x, ⟨hxU, hxV⟩, rfl⟩
        exact h1.2
      have hχ1x : χ (Ψ x) = 1 := hχ1 (Ψ x) (hSsubW ⟨x, hxS, rfl⟩)
      have hveq : F (Ψ x) = χ (Ψ x) * J.jet [] (Ψ x) := hvexteq hxH
      show θ x * F (Ψ x) = θ x * u x
      rw [hveq, hχ1x, one_mul, hJnl]
      beta_reduce
      rw [hΦAcoe, OpenPartialHomeomorph.left_inv Ψ hxsrc]
  · -- ═══ 12. 范数链条与常数打包
    have hHsum : (∑ i : Fin n, eLpNorm (fun y => χ y * J.jet [i] y
          + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * J.jet [] y) p (volume.restrict H))
        = ∑ i : Fin n, eLpNorm (fun y => χ y * J.jet [i] y
          + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * J.jet [] y) p (volume.restrict Ω) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact hzero _ (hGzero i)
    have hHnorm : wkpENorm p 1 Set.univ F hvext
        ≤ ENNReal.ofReal 2 * (eLpNorm (fun y => χ y * J.jet [] y) p (volume.restrict Ω)
            + ∑ i : Fin n, eLpNorm (fun y => χ y * J.jet [i] y
              + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * J.jet [] y)
                p (volume.restrict Ω)) := by
      refine hvextnorm.trans ?_
      rw [hzero _ hχwzero, hHsum]
    calc wkpENorm p 1 Set.univ (fun x => θ x * F (Ψ x)) hP
        ≤ ENNReal.ofReal CB * wkpENorm p 1 Set.univ F hvext := hPnorm
      _ ≤ ENNReal.ofReal CB * (ENNReal.ofReal 2
            * (eLpNorm (fun y => χ y * J.jet [] y) p (volume.restrict Ω)
              + ∑ i : Fin n, eLpNorm (fun y => χ y * J.jet [i] y
                + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * J.jet [] y)
                  p (volume.restrict Ω))) := by
          exact mul_le_mul' le_rfl hHnorm
      _ ≤ ENNReal.ofReal CB * (ENNReal.ofReal 2 * (ENNReal.ofReal Cχ * wkpENormLocJet p 1 Ω J)) := by
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hCn)
      _ ≤ ENNReal.ofReal CB * (ENNReal.ofReal 2
            * (ENNReal.ofReal Cχ * (ENNReal.ofReal CA * wkpENormLoc p 1 U u hu))) := by
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hJle))
      _ = ENNReal.ofReal (CB * (2 * (Cχ * CA))) * wkpENormLoc p 1 U u hu :=
          ext_ofReal_four_mul hCB0 two_pos.le hCχ0 hCA0 _

/-! ## 4. 内部片（`i = 0`）：截断后零延拓

笔记 L2621–2625：`\overline u_0 = u`，`ζ_0 ∈ C_c^∞(W_0)`、`W_0 ⊂⊂ U`，
`‖ζ_0 u‖_{W^{1,p}(ℝⁿ)} ≤ C‖u‖_{W^{1,p}(U)}`（L2695 的 `i = 0` 项）。
走桥 `S00_Carrier` + 截断。 -/

/-- **内部片的定量估计**：`θ ∈ C_c^∞(U)`、`u ∈ W^{1,p}(U)`（笔记载体）时，
`θ·u`（零延拓）属于 `W^{1,p}(ℝⁿ)`，且 `‖θ·u‖ ≤ C(θ)‖u‖`，`C(θ)` 与 `u` 无关。 -/
theorem ext_exists_interior_piece {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc p 1 U u),
      ∃ h : MemWkpOn p 1 Set.univ (fun x => θ x * u x),
        wkpENorm p 1 Set.univ (fun x => θ x * u x) h
          ≤ ENNReal.ofReal C * wkpENormLoc p 1 U u hu := by
  classical
  obtain ⟨M, hM0, hM⟩ := ext_exists_abs_bound_of_continuous hθ.continuous hθc
  have hdθ : ∀ i : Fin n, ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1)) :=
    fun i => ext_contDiff_fderiv_apply hθ _
  have hdθc : ∀ i : Fin n, HasCompactSupport
      (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1)) :=
    fun i => hasCompactSupport_fderiv_apply hθc _
  choose Md hMd0 hMd using fun i : Fin n =>
    ext_exists_abs_bound_of_continuous (hdθ i).continuous (hdθc i)
  refine ⟨M + ∑ i : Fin n, Md i,
    add_nonneg hM0 (Finset.sum_nonneg (fun i _ => hMd0 i)), ?_⟩
  intro u hu
  obtain ⟨J, hJsupp, hJc, hJle⟩ :=
    ext_exists_truncation_jet_le_const hp1 hUo hu hθ hθc hθs hM0 hM hMd0 hMd
  have hφc : HasCompactSupport (fun x => θ x * u x) := hθc.mul_right
  have hφs : tsupport (fun x => θ x * u x) ⊆ U :=
    (ext_tsupport_mul_subset_left (A := u)).trans hθs
  obtain ⟨h, heq⟩ :=
    ext_exists_memWkpOn_univ_norm_of_jet hp1 hUo hφc hφs J
      (fun is his => (hJsupp is his).trans hθs) hJc
  refine ⟨h, ?_⟩
  rw [heq]
  exact hJle

/-! ## 5. 主定理组装（`theorem:ch05-扩张定理` 的定量形式）

按笔记 Step 1–4：拉平覆盖 → 单位分解 → 逐片（内部片截断 / 边界片反射+截断+拉回）
→ 求和与常数打包。 -/

set_option maxHeartbeats 8000000 in
/-- **扩张定理（定量形式）**（`theorem:ch05-扩张定理`，`k = 1`、`1 ≤ p < ∞`）：
有界 `C¹` 区域 `U` 上的 `u ∈ W^{1,p}(U)` 可延拓为 `ũ ∈ W^{1,p}(ℝⁿ)`，`ũ = u` 于 `U`，
且 `‖ũ‖_{W^{1,p}(ℝⁿ)} ≤ C‖u‖_{W^{1,p}(U)}`，`C > 0` 只依赖 `n, p, U`。 -/
theorem extension_exists_norm [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc p 1 U u),
      ∃ (ũ : EuclideanSpace ℝ (Fin n) → ℝ) (hũ : extMemWkpOnLoc p 1 Set.univ ũ),
        Set.EqOn ũ u U ∧
        wkpENormLoc p 1 Set.univ ũ hũ ≤ ENNReal.ofReal C * wkpENormLoc p 1 U u hu := by
  classical
  -- ── Step 1（LaTeX L2525–2550）边界拉直覆盖
  obtain ⟨m, Ψ, V, hVo, hcov, hVsub, hΨcd, hΨscd, hflat⟩ :=
    ext_exists_boundaryFlatteningCover_data (n := n) hUo hUb hC1
  have hKcpt : IsCompact (closure U) := hUb.isCompact_closure
  -- ── Step 2（LaTeX L2627–2633）单位分解（覆盖 `closure U`）
  have hcov' : closure U ⊆ ⋃ o : Option (Fin m),
      (match o with | none => U | some i => V i) := by
    intro x hx
    have hx' : x ∈ U ∪ frontier U := by
      have h1 : x ∈ interior U ∪ frontier U := by
        rw [← closure_eq_interior_union_frontier]
        exact hx
      rwa [hUo.interior_eq] at h1
    rcases hx' with hxU | hxF
    · exact Set.mem_iUnion.2 ⟨none, hxU⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hxF)
      exact Set.mem_iUnion.2 ⟨some i, hi⟩
  have hWopen : ∀ o : Option (Fin m), IsOpen (match o with | none => U | some i => V i) := by
    intro o
    cases o with
    | none => simpa using hUo
    | some i => simpa using hVo i
  obtain ⟨N, j, θ, hθcd, hθc, hθs, hθsum⟩ :=
    ext_exists_partitionOfUnity_compact
      (W := fun o : Option (Fin m) => match o with | none => U | some i => V i) hWopen hKcpt hcov'
  -- ── Step 3（LaTeX L2551–2707）逐片：内部片 / 边界片，常数先于 `u` 取定
  have hpiece : ∀ k : Fin N, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc p 1 U u),
        ∃ (P : EuclideanSpace ℝ (Fin n) → ℝ) (hP : MemWkpOn p 1 Set.univ P),
          (∀ x ∈ U, P x = θ k x * u x) ∧
          wkpENorm p 1 Set.univ P hP ≤ ENNReal.ofReal C * wkpENormLoc p 1 U u hu := by
    intro k
    cases hjk : j k with
    | none =>
        -- 内部片：走桥 + 截断（`S00_Carrier` 的载体策略）
        have hθU : tsupport (θ k) ⊆ U := by
          have h := hθs k
          rw [hjk] at h
          simpa using h
        obtain ⟨C, hC0, hC⟩ := ext_exists_interior_piece hp1 hUo (hθcd k) (hθc k) hθU
        exact ⟨C, hC0, fun u hu => by
          obtain ⟨h, hle⟩ := hC u hu
          exact ⟨fun x => θ k x * u x, h, fun x _ => rfl, hle⟩⟩
    | some i =>
        -- 边界片：反射 + 截断 + 拉回
        have hθV : tsupport (θ k) ⊆ V i := by
          have h := hθs k
          rw [hjk] at h
          simpa using h
        obtain ⟨C, hC0, hC⟩ :=
          ext_exists_chart_piece_norm (n := n) hp1 hp hUo (Ψ i) (hVo i) (hVsub i)
            (hΨcd i) (hΨscd i) (hflat i) (hθcd k) (hθc k) hθV
        exact ⟨C, hC0, hC⟩
  choose Ck hCk0 hCk using hpiece
  -- ── Step 4（LaTeX L2698–2707）求和与常数打包
  set Ctot : ℝ := (∑ k : Fin N, Ck k) + 1 with hCtotdef
  have hCtot0 : 0 < Ctot := by
    rw [hCtotdef]
    have h1 : (0:ℝ) ≤ ∑ k : Fin N, Ck k := Finset.sum_nonneg (fun k _ => hCk0 k)
    linarith
  refine ⟨Ctot, hCtot0, ?_⟩
  intro u hu
  -- 逐片取 `P k`
  choose P hP rest using fun k : Fin N => hCk k u hu
  have hPeq : ∀ k : Fin N, ∀ x ∈ U, P k x = θ k x * u x := fun k => (rest k).1
  have hPle : ∀ k : Fin N, wkpENorm p 1 Set.univ (P k) (hP k)
      ≤ ENNReal.ofReal (Ck k) * wkpENormLoc p 1 U u hu := fun k => (rest k).2
  -- 求和
  have hsumMem : MemWkpOn p 1 Set.univ (fun x => ∑ k : Fin N, P k x) :=
    ext_memWkpOn_sum Finset.univ P (fun k _ => hP k)
  refine ⟨fun x => ∑ k : Fin N, P k x, extMemWkpOnLoc.of_memWkpOn hsumMem, ?_, ?_⟩
  · -- `ũ = u` 于 `U`
    intro x hxU
    have hxcl : x ∈ closure U := subset_closure hxU
    calc ∑ k : Fin N, P k x = ∑ k : Fin N, θ k x * u x :=
          Finset.sum_congr rfl (fun k _ => hPeq k x hxU)
      _ = (∑ k : Fin N, θ k x) * u x := (Finset.sum_mul ..).symm
      _ = 1 * u x := by rw [hθsum x hxcl]
      _ = u x := one_mul _
  · -- 范数：`‖∑ P k‖ ≤ ∑ ‖P k‖ ≤ (∑ C k)‖u‖ ≤ Ctot‖u‖`
    have hnorm : wkpENorm p 1 Set.univ (fun x => ∑ k : Fin N, P k x) hsumMem
        ≤ ∑ k : Fin N, wkpENorm p 1 Set.univ (P k) (hP k) :=
      ext_wkpENorm_finset_sum_le hp1 Finset.univ (fun k => hP k) hsumMem
    have hloc : wkpENormLoc p 1 Set.univ (fun x => ∑ k : Fin N, P k x)
          (extMemWkpOnLoc.of_memWkpOn hsumMem)
        = wkpENorm p 1 Set.univ (fun x => ∑ k : Fin N, P k x) hsumMem :=
      ext_wkpENormLoc_eq_wkpENorm hp1 isOpen_univ _ hsumMem
    rw [hloc]
    refine hnorm.trans ?_
    have h2 : (∑ k : Fin N, wkpENorm p 1 Set.univ (P k) (hP k))
        ≤ ∑ k : Fin N, ENNReal.ofReal (Ck k) * wkpENormLoc p 1 U u hu :=
      Finset.sum_le_sum (fun k _ => hPle k)
    refine h2.trans ?_
    rw [← Finset.sum_mul]
    have hsumC : ENNReal.ofReal (∑ k : Fin N, Ck k)
        = ∑ k : Fin N, ENNReal.ofReal (Ck k) :=
      ENNReal.ofReal_sum_of_nonneg (fun k _ => hCk0 k)
    rw [← hsumC]
    refine mul_le_mul' ?_ le_rfl
    have hle : (∑ k : Fin N, Ck k) ≤ Ctot := by
      rw [hCtotdef]
      linarith
    exact ENNReal.ofReal_le_ofReal hle

end LeanProject.PDE
