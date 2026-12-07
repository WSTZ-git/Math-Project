import MathNote.PDE.Ch05.S04_Extension

/-!
# 第 5 章 §4 扩张定理的定量部分（`theorem:ch05-扩张定理` (iii)）

对应 LaTeX：`contents/Chapter-05/section-04.tex`

* `theorem:ch05-扩张定理`：L2508–2918
* `eq:ch05-统一-smooth估计`：L2698–2707
* `eq:ch05-统一-zeta`：L2688–2696
* `eq:ch05-复合估计` 的使用：L2580–2600

本文件在 `S04_Extension.lean` 的定性机器（半空间反射、拉平覆盖、载体桥）之上，
补齐 `k = 1`、`1 ≤ p < ∞` 的**定量**扩张定理所需的估计层。

## 环境清单

| 内容 | Lean 声明 | 状态 |
|---|---|---|
| 支撑含于子集时 `eLpNorm` 在两种限制测度下相同 | `ext_eLpNorm_restrict_congr_of_tsupport_subset` | ✅ |
| 有界因子乘 `Lᵖ` 元的范数估计 | `ext_eLpNorm_mul_le_of_abs_le` | ✅ |
| 射流沿子集收缩、局部/全局半范数比较 | `ExtWkpJet.restrictTo`、`ext_wkpENormLocJet_restrictTo_eq`、`ext_wkpENorm_mono_set` | ✅ |
| **缺口 1**：局部载体截断 `extMemWkpOnLoc p 1 Ω (θu)` 且 `‖θu‖ ≤ C(θ)‖u‖` | `ext_exists_truncation_jet_le`、`ext_exists_wkpENormLoc_truncation_le` | ✅ |
| **缺口 2**：内部片 `‖θu‖_{W^{1,p}(ℝⁿ)} ≤ C(θ)‖u‖_{W^{1,p}(U)}` | `ext_exists_wkpENorm_truncation_le` | ✅ |
| **缺口 3**：坐标拉回 `u∘Φ` 的局部成员性与 `L^p` 界 | `ext_exists_wkpENormLoc_comp_le` | ✅ |
| **缺口 5**：逐片常数打包的求和步 `‖Σ f_i‖ ≤ Σ‖f_i‖` | `ext_wkpENorm_finset_sum_le` | ✅ |
| **缺口 4**：拉平片 ↔ 半空间载体对接（跨界面偶反射的定量版） | `ext_exists_halfspaceOn_reflection_norm`（`Ch05/S04c_Reflection.lean`） | ✅ |
| **缺口 6**：逐片组装与主定理 `extension_exists_norm` | 见下「剩余缺口」 | ⬜ |

## 剩余缺口（`theorem:ch05-扩张定理` 的 `k = 1`、`1 ≤ p < ∞` 情形）

按笔记 Step 2–3 的逐片构造，还差两块（均在「定量估计」层）：

1. ~~**跨界面反射的定量版**。~~ 已完成：`Ch05/S04c_Reflection.lean` 的 `ext_exists_halfspaceOn_reflection_norm` 给出不需任何支撑条件的定量偶反射（常数 `2`，`1 ≤ p ≤ ∞` 统一），`ext_exists_reflectHalfSpace_mul_norm` 给出乘跨界面截断 `χ` 的形式。原来的描述保留于下：笔记 Step 2 的拉平片是 `θ·(ū∘Ψ_i)`，其中 `ū` 是
   `χ·(u∘Ψ_i^{-1})` 的反射；`χ` 的支撑跨在界面 `{y_t = 0}` 两侧
   （`tsupport χ ⊆ Ψ_i'' V'`，而只有 `Ψ_i''(U∩V')` 落在 `{0 < y_t}` 内），
   故 `χ·(u∘Ψ_i^{-1})` **不能**取成支撑含于开半空间 `{0 < y_t}` 的函数
   （它在该集合的边界上取非零值，连续性排除了这种截断）。
   现有的定量反射 `ext_exists_reflectHalfSpace_loc_norm`（`S04_Extension.lean`）
   要求 `tsupport ⊆ {0 < y_t}`，而定性版
   `ext_exists_halfspaceOn_reflection_memWkp`（`WeakDerivOn.lean:1271`）虽不要求支撑条件，
   却只给归属、不给范数。缺的是它的定量形式：
   `‖v‖_{W^{1,p}(ℝⁿ)} ≤ 2^{1/p}(‖u‖_{L^p(H)} + Σ_i ‖g_i‖_{L^p(H)})`
   （`v` 为偶反射 `y ↦ if 0 ≤ y_t then u y else u(y', -y_t)`）。
   证明路线：照搬该引理的显式构造（`v` 与候选导数 `G i` 的公式已在该证明中给出），
   把其中的 `MemLp` 归属换成 `eLpNorm` 的分解估计（上半空间 + 反射下半空间两块）。
2. **逐片组装**：对每个单位分解片调用 1（边界片）或缺口 2（内部片），
   用缺口 3 把 `u` 沿 `Ψ_i` 推到目标侧、用缺口 5 求和，再用
   `extMemWkpOnLoc.of_memWkpOn` 回到笔记载体；常数取各片常数之和。
   现状：反射（缺口 4）已可用；剩下的两块都是**纯组合估计**（不涉及新的分析输入）：
   (i) 目标侧 push-forward `‖u∘Ψ⁻¹‖_{W^{1,p}} ≤ C‖u‖`：现有缺口 3 的输入是 `MemWkpOn p 1 Φ.target`，
   故须先按 `ext_exists_wkpENormLoc_truncation_le` 截断、过桥（`S00_Carrier`），或把缺口 3 改写成局部载体版本；
   (ii) 沿卡拉回 `‖θ·(v∘Ψ)‖_{W^{1,p}(ℝⁿ)} ≤ C‖v‖`：`ext_exists_wkpENormLoc_comp_one_le` 对 `MemWkpOn p 1 univ v` 可直接用，
   再乘 `θ`、过桥。

本文件不涉及 `k ≥ 2`（需 `C^k` 链式法则，库中缺失）与 `p = ∞`
（需 `corollary:ch05-Wkinfty代表元` 的 `⟹` 方向）的定量估计。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 范数工具 -/

/-- 支撑含于 `U ⊆ Ω` 时，`eLpNorm` 在 `volume.restrict Ω` 与 `volume.restrict U` 下相同。
（两个限制测度上的积分都只看 `tsupport f ⊆ U`。） -/
theorem ext_eLpNorm_restrict_congr_of_tsupport_subset {p : ℝ≥0∞}
    {U Ω : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U) (hΩ : MeasurableSet Ω)
    (hUΩ : U ⊆ Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : tsupport f ⊆ U) :
    eLpNorm f p (volume.restrict Ω) = eLpNorm f p (volume.restrict U) := by
  rw [← ext_eLpNorm_eq_restrict_of_tsupport_subset hΩ (hf.trans hUΩ),
    ext_eLpNorm_eq_restrict_of_tsupport_subset hU hf]

/-- **有界因子不增 `Lᵖ` 范数**：`|ψ| ≤ M` 时
`‖ψ·f‖_{Lᵖ(μ)} ≤ M‖f‖_{Lᵖ(μ)}`。 -/
theorem ext_eLpNorm_mul_le_of_abs_le {p : ℝ≥0∞}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {f ψ : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : AEStronglyMeasurable f μ) (hψ : AEStronglyMeasurable ψ μ)
    (h : ∀ x, |ψ x| ≤ M) :
    eLpNorm (fun x => ψ x * f x) p μ ≤ ENNReal.ofReal M * eLpNorm f p μ := by
  have h1 : eLpNorm (fun x => ψ x * f x) p μ ≤ eLpNorm (fun x => M * f x) p μ := by
    refine eLpNorm_mono (hψ.mul hf) (fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)
  have h2 : eLpNorm (fun x => M * f x) p μ = ENNReal.ofReal M * eLpNorm f p μ := by
    have hsmul : (fun x => M * f x) = M • f := by
      funext x
      rw [Pi.smul_apply, smul_eq_mul]
    rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM]
  rw [← h2]
  exact h1

namespace ExtWkpJet

/-- **射流限制到更小的开集**：弱导数恒等式与 Lᵖ 归属都沿子集收缩。 -/
noncomputable def restrictTo {p : ℝ≥0∞} {k : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hUΩ : U ⊆ Ω) (J : ExtWkpJet p k Ω u) :
    ExtWkpJet p k U u where
  jet := J.jet
  nil := J.nil
  memLp is his := MemLp.mono_measure (Measure.restrict_mono hUΩ le_rfl) (J.memLp is his)
  step is i hle := (J.step is i hle).mono hUΩ

end ExtWkpJet

/-- **支撑含于 U ⊆ Ω 的射流在两种限制测度下有相同的半范数**。 -/
theorem ext_wkpENormLocJet_restrictTo_eq {p : ℝ≥0∞}
    {U Ω : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U) (hΩ : MeasurableSet Ω)
    (hUΩ : U ⊆ Ω) {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p 1 Ω u)
    (hJ : ∀ is : MultiIndex n, is.length ≤ 1 → tsupport (J.jet is) ⊆ U) :
    wkpENormLocJet p 1 U (J.restrictTo hUΩ) = wkpENormLocJet p 1 Ω J := by
  rw [wkpENormLocJet, wkpENormLocJet]
  refine Finset.sum_congr rfl (fun is his => ?_)
  exact (ext_eLpNorm_restrict_congr_of_tsupport_subset hU hΩ hUΩ
    (hJ is (mem_listsUpTo.mp his))).symm

/-- **全空间半范数沿子集单调**：Ω' ⊆ Ω 时 ‖u‖_{W^{k,p}(Ω')} ≤ ‖u‖_{W^{k,p}(Ω)}。 -/
theorem ext_wkpENorm_mono_set {p : ℝ≥0∞} {k : ℕ}
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω' ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u) (hu' : MemWkpOn p k Ω' u) :
    wkpENorm p k Ω' u hu' ≤ wkpENorm p k Ω u hu := by
  have hG : ∀ is : MultiIndex n, is.length ≤ k → HasWeakDerivMulti u is (wkpRep hu is) :=
    fun is his => (wkpRep_spec hu his).1
  rw [extJetENorm_eq_wkpENorm hG hu', extJetENorm_eq_wkpENorm hG hu]
  refine Finset.sum_le_sum (fun is _ => ?_)
  exact eLpNorm_mono_measure _ (Measure.restrict_mono hΩ le_rfl)

/-! ## 2. 局部载体的截断定量估计（Leibniz 公式的范数版）

笔记 L2660–2696：`v_i := ζ_i \overline{u}_i`，Leibniz 公式给出
`D^α v_i = ∑_{β≤α} C(α,β) D^β ζ_i · D^{α-β}\overline{u}_i`，
于是 `‖v_i‖_{W^{k,p}} ≤ M_i' ‖\overline{u}_i‖_{W^{k,p}}`。

本节实现 `k = 1`：
`‖θ·u‖_{W^{1,p}(Ω)} ≤ (‖θ‖_{L^∞} + ∑_i ‖∂_iθ‖_{L^∞}) ‖u‖_{W^{1,p}(Ω)}`，
其中 `θ ∈ C_c^∞(Ω)`、`u ∈ W^{1,p}(Ω)`（笔记载体）。 -/

/-- **局部载体上的截断定量估计**。

设 `Ω` 开、`u ∈ W^{1,p}(Ω)`（笔记载体）、`θ` 光滑紧支撑且 `tsupport θ ⊆ Ω`。
则 `θ·u ∈ W^{1,p}(Ω)`，且存在常数 `C ≥ 0`（只依赖 `θ`）使
`‖θ·u‖_{W^{1,p}(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}`。

弱导数为 Leibniz 公式 `∂ᵢ(θu) = θ∂ᵢu + (∂ᵢθ)u`；`C` 取
`‖θ‖_{L^∞} + ∑_i ‖∂ᵢθ‖_{L^∞}`。 -/
theorem ext_exists_truncation_jet_le {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p 1 Ω u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ Ω) :
    ∃ (J : ExtWkpJet p 1 Ω (fun x => θ x * u x)) (C : ℝ), 0 ≤ C ∧
      (∀ is : MultiIndex n, is.length ≤ 1 → tsupport (J.jet is) ⊆ tsupport θ) ∧
      wkpENormLocJet p 1 Ω J
        ≤ ENNReal.ofReal C * wkpENormLoc p 1 Ω u hu := by
  classical
  -- ── 记号：`u` 的射流与截断后的候选导数族
  set J : ExtWkpJet p 1 Ω u := extWkpJetOf hu with hJdef
  -- `θ` 与其方向导数的界
  obtain ⟨M, hM0, hM⟩ := ext_exists_abs_bound_of_continuous hθ.continuous hθc
  have hdθ : ∀ i : Fin n, ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1)) :=
    fun i => ext_contDiff_fderiv_apply hθ _
  have hdθc : ∀ i : Fin n, HasCompactSupport
      (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1)) :=
    fun i => hasCompactSupport_fderiv_apply hθc _
  choose Md hMd0 hMd using fun i : Fin n =>
    ext_exists_abs_bound_of_continuous (hdθ i).continuous (hdθc i)
  -- `u` 的 `Lᵖ` 归属与各方向弱导数
  have huLp : MemLp u p (volume.restrict Ω) := by
    have h := J.memLp ([] : MultiIndex n) (by simp)
    rwa [J.nil] at h
  -- ── 截断后的射流：`[]` 阶 `θu`，`[i]` 阶 `θ∂ᵢu + (∂ᵢθ)u`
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
            (hdθ i).continuous.aestronglyMeasurable.restrict
            (Filter.Eventually.of_forall (hMd i)))
    | _ :: _ :: _, his => simp at his
  -- ── 组装射流
  set Jfull : ExtWkpJet p 1 Ω (fun x => θ x * u x) :=
    { jet := Jt
      nil := hJt0
      memLp := hmem
      step := hstep } with hJfulldef
  refine ⟨Jfull, M + ∑ i : Fin n, Md i,
    add_nonneg hM0 (Finset.sum_nonneg (fun i _ => hMd0 i)), ?_, ?_⟩
  · -- 每个候选导数的支撑含于 	support θ
    intro is his
    change tsupport (Jt is) ⊆ tsupport θ
    match is, his with
    | [], _ =>
        rw [hJt0]
        exact ext_tsupport_mul_subset_left
    | [i], _ =>
        rw [hJt1 i]
        refine ext_tsupport_add_subset.trans (Set.union_subset ?_ ?_)
        · exact ext_tsupport_mul_subset_left
        · exact (ext_tsupport_mul_subset_left (A := fun x => u x)
            (ψ := fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1))).trans
            (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1))
    | _ :: _ :: _, his => simp at his
  -- ── 范数：两边都用射流展开
  rw [wkpENormLoc_eq_jet hΩ hp1 hu J, wkpENormLocJet_one_eq (J := Jfull),
    wkpENormLocJet_one_eq (J := J), J.nil]
  -- 缩写
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict Ω with hμdef
  set A : ℝ≥0∞ := eLpNorm u p μ with hAdef
  set B : Fin n → ℝ≥0∞ := fun i => eLpNorm (J.jet [i]) p μ with hBdef
  have hA : eLpNorm (J.jet []) p μ = A := by rw [J.nil, hAdef]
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
        (hdθ i).continuous.aestronglyMeasurable.restrict (hMd i)
  -- 常数
  have hsum_nonneg : ∀ i : Fin n, 0 ≤ Md i := hMd0
  have hCeq : ENNReal.ofReal (M + ∑ i : Fin n, Md i)
      = ENNReal.ofReal M + ∑ i : Fin n, ENNReal.ofReal (Md i) := by
    rw [ENNReal.ofReal_add hM0 (Finset.sum_nonneg (fun i _ => hsum_nonneg i)),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hsum_nonneg i)]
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

/-- **局部载体上的截断定量估计**（eq:ch05-统一-zeta 的 k = 1 形式）：
θ ∈ C_c^∞(Ω)、u ∈ W^{1,p}(Ω)（笔记载体）时 θ·u ∈ W^{1,p}(Ω) 且
‖θ·u‖_{W^{1,p}(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}，C 只依赖 θ。 -/
theorem ext_exists_wkpENormLoc_truncation_le {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p 1 Ω u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ Ω) :
    ∃ (C : ℝ) (h : extMemWkpOnLoc p 1 Ω (fun x => θ x * u x)), 0 ≤ C ∧
      wkpENormLoc p 1 Ω (fun x => θ x * u x) h
        ≤ ENNReal.ofReal C * wkpENormLoc p 1 Ω u hu := by
  obtain ⟨J, C, hC0, -, hC⟩ := ext_exists_truncation_jet_le hp1 hΩ hu hθ hθc hθs
  refine ⟨C, J.extMemWkpOnLoc, hC0, ?_⟩
  rwa [wkpENormLoc_eq_jet hΩ hp1 _ J]

/-! ## 3. 全空间载体的截断定量估计（内部片，	heorem:ch05-扩张定理 的 i = 0）

u ∈ W^{1,p}(U)、θ ∈ C_c^∞(U) 时 θ·u 零延拓到 W^{1,p}(ℝⁿ)，
且 ‖θu‖_{W^{1,p}(ℝⁿ)} = ‖θu‖_{W^{1,p}(U)} ≤ C(θ)‖u‖_{W^{1,p}(U)}。

这就是笔记 L2688–2696 的 eq:ch05-统一-zeta 在内部片上的形式：
‖ζ_i \overline{u}_i‖_{W^{k,p}(W_i)} ≤ M_i' ‖\overline{u}_i‖_{W^{k,p}(W_i)}。 -/

/-- **射流半范数在支撑含于子集时只看该子集**。 -/
theorem extJetENorm_congr_of_tsupport_subset {p : ℝ≥0∞} {k : ℕ}
    {U Ω : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U) (hΩ : MeasurableSet Ω)
    (hUΩ : U ⊆ Ω) {G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ∀ is : MultiIndex n, is.length ≤ k → tsupport (G is) ⊆ U) :
    extJetENorm p k U G = extJetENorm p k Ω G := by
  rw [extJetENorm, extJetENorm]
  refine Finset.sum_congr rfl (fun is _ => ?_)
  exact (ext_eLpNorm_restrict_congr_of_tsupport_subset hU hΩ hUΩ
    (hG is.1 (mem_listsUpTo.mp is.2))).symm

/-- 支撑含于 U、在 U 上 Lᵖ 的函数全局局部可积（1 ≤ p）。 -/
theorem ext_locallyIntegrable_of_memLp_restrict_of_tsupport_subset {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : tsupport f ⊆ U)
    (h : MemLp f p (volume.restrict U)) : LocallyIntegrable f volume :=
  (ext_memLp_of_memLp_restrict_of_tsupport_subset hU hf h).locallyIntegrable hp1

/-- **内部片的定量估计**：θ ∈ C_c^∞(U)、u ∈ W^{1,p}(U) 时
θ·u（零延拓）属于 W^{1,p}(ℝⁿ)，且范数被 C(θ)‖u‖_{W^{1,p}(U)} 控制。 -/
theorem ext_exists_wkpENorm_truncation_le {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 U u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ U) :
    ∃ (C : ℝ) (h : MemWkpOn p 1 Set.univ (fun x => θ x * u x)), 0 ≤ C ∧
      wkpENorm p 1 Set.univ (fun x => θ x * u x) h
        ≤ ENNReal.ofReal C * wkpENorm p 1 U u hu := by
  classical
  have hloc : extMemWkpOnLoc p 1 U u := extMemWkpOnLoc.of_memWkpOn hu
  obtain ⟨J, C, hC0, hJsupp, hC⟩ := ext_exists_truncation_jet_le hp1 hUo hloc hθ hθc hθs
  have hsupp : ∀ is : MultiIndex n, is.length ≤ 1 → tsupport (J.jet is) ⊆ U :=
    fun is his => (hJsupp is his).trans hθs
  have hcpt : HasCompactSupport (fun x => θ x * u x) := hθc.mul_right
  have hglob : MemWkpOn p 1 Set.univ (fun x => θ x * u x) := by
    refine J.extMemWkpOnLoc.memWkpOn_of_hasCompactSupport hUo hp1 hcpt ?_
    exact J.nil ▸ hsupp [] (by simp)
  -- ── 全局相干族：J 的每一阶都紧支撑于 U，局部恒等式升为全空间恒等式
  have hG : ∀ is : MultiIndex n, is.length ≤ 1 →
      HasWeakDerivMulti (fun x => θ x * u x) is (J.jet is) := by
    intro is his
    match is, his with
    | [], _ => exact J.nil
    | [i], _ =>
        have hloc_step : extHasWeakDerivOn (J.jet []) (J.jet [i]) U i :=
          J.step ([] : MultiIndex n) i (by simp)
        have hglob_step : extHasWeakDerivOn (J.jet []) (J.jet [i]) Set.univ i := by
          refine extHasWeakDerivOn.of_tsupport_subset hUo ?_ ?_
            (hsupp [] (by simp)) (hsupp [i] (by simp)) ?_
          · exact J.nil.symm ▸ hcpt
          · exact hθc.isCompact.of_isClosed_subset (isClosed_tsupport _)
              (hJsupp [i] (by simp))
          · simpa using hloc_step
        have hLI1 : LocallyIntegrable (J.jet []) volume :=
          ext_locallyIntegrable_of_memLp_restrict_of_tsupport_subset hp1 hUo.measurableSet
            (hsupp [] (by simp)) (J.memLp [] (by simp))
        have hLI2 : LocallyIntegrable (J.jet [i]) volume :=
          ext_locallyIntegrable_of_memLp_restrict_of_tsupport_subset hp1 hUo.measurableSet
            (hsupp [i] (by simp)) (J.memLp [i] (by simp))
        have hwd : HasWeakDeriv (J.jet []) (J.jet [i]) i :=
          (extHasWeakDerivOn_iff_hasWeakDeriv hLI1 hLI2).mp hglob_step
        simpa [J.nil] using hasWeakDerivMulti_singleton hwd
  refine ⟨C, hglob, hC0, ?_⟩
  rw [extJetENorm_eq_wkpENorm hG hglob]
  rw [← extJetENorm_congr_of_tsupport_subset hUo.measurableSet MeasurableSet.univ
    (Set.subset_univ U) hsupp]
  have hje : extJetENorm p 1 U J.jet = wkpENormLocJet p 1 U J := by
    rw [extJetENorm, wkpENormLocJet]
    exact Finset.sum_attach (s := listsUpTo (n := n) 1)
      (f := fun is => eLpNorm (J.jet is) p (volume.restrict U))
  rw [hje]
  calc wkpENormLocJet p 1 U J
      ≤ ENNReal.ofReal C * wkpENormLoc p 1 U u hloc := hC
    _ = ENNReal.ofReal C * wkpENorm p 1 U u hu := by
        rw [ext_wkpENormLoc_eq_wkpENorm hp1 hUo hloc hu]

/-! ## 4. 有限和的定量估计（eq:ch05-统一-smooth估计 的求和步）

笔记 L2698–2707：E_0u = ∑_{i=0}^N ζ_i\overline{u}_i，
‖E_0u‖ ≤ ∑_i ‖ζ_i\overline{u}_i‖ ≤ (M_0' + C'∑_{i≥1}M_i')‖u‖。
本节给出 k = 1 的求和步：‖∑_i f_i‖_{W^{1,p}} ≤ ∑_i ‖f_i‖_{W^{1,p}}。 -/

/-- **W^{1,p}(ℝⁿ) 半范数的有限次可加性**。 -/
theorem ext_wkpENorm_finset_sum_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) {ι : Type*}
    (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (g : ∀ i, MemWkpOn p 1 Set.univ (f i))
    (hsum : MemWkpOn p 1 Set.univ (fun x => ∑ i ∈ s, f i x)) :
    wkpENorm p 1 Set.univ (fun x => ∑ i ∈ s, f i x) hsum
      ≤ ∑ i ∈ s, wkpENorm p 1 Set.univ (f i) (g i) := by
  classical
  -- 每个分量的相干弱导数族
  set G : ι → MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := fun i => wkpRep (g i) with hGdef
  have hGspec : ∀ (i : ι) (is : MultiIndex n), is.length ≤ 1 →
      HasWeakDerivMulti (f i) is (G i is) :=
    fun i is his => (wkpRep_spec (g i) his).1
  -- 和函数的相干族：对有限和归纳
  have hsum_coh : ∀ is : MultiIndex n, is.length ≤ 1 → ∀ t : Finset ι,
      HasWeakDerivMulti (fun x => ∑ i ∈ t, f i x) is (fun x => ∑ i ∈ t, G i is x) := by
    intro is his t
    induction t using Finset.induction_on with
    | empty =>
        have h0 : (fun x : EuclideanSpace ℝ (Fin n) => ∑ i ∈ (∅ : Finset ι), f i x)
            = (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by funext x; simp
        rw [h0]
        exact hasWeakDerivMulti_zero is
    | insert a t ha ih =>
        have h1 : HasWeakDerivMulti (f a) is (G a is) := hGspec a is his
        have h2 : HasWeakDerivMulti (fun x => ∑ i ∈ t, f i x) is
            (fun x => ∑ i ∈ t, G i is x) := ih
        have hgoal : HasWeakDerivMulti (fun x => f a x + ∑ i ∈ t, f i x) is
            (fun x => G a is x + ∑ i ∈ t, G i is x) := h1.add h2
        simpa only [Finset.sum_insert ha] using hgoal
  calc wkpENorm p 1 Set.univ (fun x => ∑ i ∈ s, f i x) hsum
      = extJetENorm p 1 Set.univ (fun is x => ∑ i ∈ s, G i is x) :=
        extJetENorm_eq_wkpENorm (fun is his => hsum_coh is his s) hsum
    _ ≤ ∑ i ∈ s, extJetENorm p 1 Set.univ (G i) :=
        extJetENorm_sum_le (k := 1) hp1 s (fun is => by
          funext x
          simp only [Finset.sum_apply])
    _ = ∑ i ∈ s, wkpENorm p 1 Set.univ (f i) (g i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact (extJetENorm_eq_wkpENorm (fun is his => hGspec i is his) (g i)).symm

/-! ## 5. 拉平卡上的复合定量估计（`proposition:ch05-复合Wkp` 的 `k = 1` 定量形式）

笔记 L2580–2600：`\overline{u}_i := \overline{u_i'} ∘ \Phi_i`，由复合 Wkp 命题
`‖\overline{u}_i‖_{W^{k,p}(W_i)} ≤ C_1 ‖\overline{u_i'}‖_{W^{k,p}(B_i)}`。
反向（把 `u` 沿 `Ψ_i` 推到目标侧）同样需要这个估计：`‖u ∘ Ψ_i‖ ≤ C_1 ‖u‖`。

定量内容已在 `Approximation/CompositionWkp.lean` 证明
（`wkpENormLoc_comp_one_le`，常数 `C^{1/p} + n·M·C^{1/p}`）；本节把它的假设
（复合函数的局部成员性 `hcomp`）补齐，给出完整的「存在性 + 范数」形式，
供扩张定理的逐片组装调用。 -/

/-- **拉平卡复合的定量估计**（`eq:ch05-复合估计` 的 `k = 1` 形式）。

`Φ` 双向 `C¹`、`|det DΦ^{-1}| ≤ C`、`DΦ` 有界 `M`、`volume Φ.target < ⊤`，
`u ∈ W^{1,p}(Φ.target)`（`1 ≤ p < ∞`）时，`u∘Φ ∈ W^{1,p}(Φ.source)`（笔记载体），且
```
‖u∘Φ‖_{W^{1,p}(Φ.source)}
  ≤ (C^{1/p} + n·M·C^{1/p}) ‖u‖_{W^{1,p}(Φ.target)}.
```
常数只依赖 `n, p, M, C`，与 `u` 无关。 -/
theorem ext_exists_wkpENormLoc_comp_le [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ 1 (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source,
      ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 Φ.target u)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Φ.source, ∀ k : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single k 1)‖ ≤ M) :
    ∃ hcomp : extMemWkpOnLoc p 1 Φ.source (fun x => u (Φ x)),
      wkpENormLoc p 1 Φ.source (fun x => u (Φ x)) hcomp
        ≤ (C ^ (1 / p.toReal) + (n : ℝ≥0∞) * (ENNReal.ofReal M * C ^ (1 / p.toReal)))
            * wkpENorm p 1 Φ.target u hu := by
  classical
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  have hdet := ext_hasFDerivAt_symm_of_contDiffOn Φ hΦsymm
  have hqmp := ext_quasiMeasurePreserving_chart Φ hdet
  -- u 的 Lᵖ 归属与各方向弱导数
  have huLp : MemLp u p (volume.restrict Φ.target) := by
    obtain ⟨g0, hg0, h0⟩ := hu [] (by simp)
    rwa [show g0 = u from hg0] at h0
  choose g hg hgp using fun k : Fin n => hu [k] (by simp)
  -- 复合函数在源的局部成员性
  have hcomp : extMemWkpOnLoc p 1 Φ.source (fun x => u (Φ x)) := by
    refine extMemWkpOnLoc_one ?_ ?_
    · have h1 : eLpNorm (fun x => u (Φ x)) p (volume.restrict Φ.source)
          ≤ C ^ (1 / p.toReal) * eLpNorm u p (volume.restrict Φ.target) :=
        ext_eLpNorm_comp_le Φ hqmp hdet hC hCtop hp0 hp huLp.aestronglyMeasurable
      exact memLp_iff.mpr (lt_of_le_of_lt h1 (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity : (0:ℝ) ≤ 1 / p.toReal) hCtop)
        huLp.eLpNorm_lt_top))
    · intro i
      exact ⟨fun x => ∑ k, g k (Φ x) * ((fderiv ℝ (⇑Φ) x)
          (EuclideanSpace.single i 1)).ofLp k,
        ext_hasWeakDerivOn_comp_of_memWkp Φ hΦ hΦsymm hC hCtop hfinT hp1 hp huLp hg hgp i,
        ext_memLp_comp_fderiv_sum Φ hqmp hdet hC hCtop hp0 hp1 hp hΦ hgp hM0 hM i⟩
  exact ⟨hcomp, wkpENormLoc_comp_one_le Φ hΦ hΦsymm hC hCtop hfinT hp1 hp hu hcomp hM0 hM⟩

end LeanProject.PDE

