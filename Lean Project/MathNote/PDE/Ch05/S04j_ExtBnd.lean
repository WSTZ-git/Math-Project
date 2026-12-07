import MathNote.PDE.Ch05.S04i_ExtGenK
import MathNote.PDE.Ch05.S04c_Reflection
import MathNote.PDE.Ch05.S04b_QuantExt

/-!
# 第 5 章 §4 定量扩张定理（一般 `k`）：边界片

对应 LaTeX：`contents/Chapter-05/section-04.tex`

* `theorem:ch05-扩张定理`：L2508–2918
* `\textbf{Step 2}` 局部高阶反射与复合：L2551–2626
* `\textbf{Step 3}` 单位分解与整体估计：L2627–2757

本文件补齐一般 `k`（`1 ≤ p ≤ ∞`）的**边界片**。逐片组装的边界片形如
`P = ζ_i · (χ · ū_i) ∘ Ψ_i`，其中 `ū_i` 是拉平后（目标侧开半空间上）的反射延拓。
`S04i_ExtGenK.lean` 的「剩余缺口」第 3 条指出：跨界面截断 `χ · w` 的支撑不可能含于
开半空间，故 `S04_Extension.lean` 的 `ext_exists_reflectHalfSpace_loc_norm`
（要求 `tsupport u ⊆ {0 < x_t}`）不能直接用。

本文件给出的边界片反射定理把这一步拆成：

1. 在目标侧半空间**内部**取截断 `ρ ∈ C_c^∞(Ω)`（`Ω ⊆ {0 < x_t}` 开、`K ⊆ Ω` 紧），
   它在 `K` 上等于 `1`；这样 `ρ · w` 的支撑就落在开半空间内的紧集上；
2. 用 `S04i` 的 `k` 阶截断估计得到 `ρ·w` 的射流与半范数界；
3. 用 `S04i` 的 `ext_exists_memWkpOn_univ_norm_of_jet_k`（载体桥的射流版）把
   `ρ·w` 升到全空间载体并**用同一个射流**计算半范数；
4. 用 `S04_Extension.lean` 的 `k` 阶半空间反射
   `ext_exists_reflectHalfSpace_memWkp_norm`（它只要求闭半空间上的 `MemWkpOn`）；
5. 反射后的函数在开半空间上等于 `ρ·w`，故在 `K` 上等于 `w`。

这一步**不需要**平移不变性：截断函数直接取在半空间内部即可（`Ω` 是开集、
`K ⊆ Ω` 紧，故 `exists_smoothPartitionOfUnity_compact` 给出这样的 `ρ`）。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| **局部载体上的 `k` 阶反射（边界片核心）** | `ext_exists_reflect_local_piece_k` |
| `Lᵖ` 半范数在平移下不变 | `ext_eLpNorm_add_right` |
| `MemLp` 在平移下不变 | `ext_memLp_add_right` |
| 局部可积性在平移下不变 | `ext_locallyIntegrable_add_right` |
| 一步弱导数在平移下不变 | `ext_hasWeakDeriv_add_right` |
| 迭代弱导数在平移下不变 | `ext_hasWeakDerivMulti_add_right` |
| **`W^{k,p}(ℝⁿ)` 在平移下不变** | `MemWkpOn.add_right` |
| **`W^{k,p}(ℝⁿ)` 半范数在平移下不变** | `ext_wkpENorm_add_right` |
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 局部载体上的 `k` 阶反射（边界片核心）

笔记 `\textbf{Step 2}`（L2551–2582，`eq:ch05-统一-反射`、`eq:ch05-统一-反射估计`）
把 `u_i' = u∘Ψ_i` 从 `B_i^+` 反射到 `B_i`。在拉平坐标下 `B_i^+` 是开半空间
`H⁰ = {0 < y_t}`，逐片组装的输入 `w = u∘Ψ_i` 只在 `H⁰` 上有意义（笔记载体
`extMemWkpOnLoc`）。

本定理的输入是一个**在 `H⁰` 内部紧集上受限**的局部 `W^{k,p}` 函数 `w`（在应用中它是
`ρ·(u∘Ψ_i)`，`ρ` 在半空间内部取 `1`），输出是它在全空间上的 `W^{k,p}` 延拓 `R`，
且 `R` 在指定紧集 `K` 上等于 `w`、半范数被 `‖w‖_{W^{k,p}(Ω)}` 控制。

证明的五步见文件头。关键点是第 2–3 步用的射流 `Jt` 同时给出：
`tsupport (Jt.jet is) ⊆ tsupport ρ ⊆ Ω`（故可过桥）、`HasCompactSupport (Jt.jet is)`、
以及 `wkpENormLocJet p k Ω Jt ≤ C_ρ ‖w‖`；桥的射流版再把
`‖ρ·w‖_{W^{k,p}(ℝⁿ)}` 写成同一个 `wkpENormLocJet p k Ω Jt`。 -/
set_option maxHeartbeats 4000000 in
theorem ext_exists_reflect_local_piece_k [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    (hk : 1 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    (hΩH : Ω ⊆ {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))})
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : IsCompact K) (hKΩ : K ⊆ Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : extMemWkpOnLoc p k Ω w) :
    ∃ (C : ℝ) (R : EuclideanSpace ℝ (Fin n) → ℝ) (hR : MemWkpOn p k Set.univ R),
      0 ≤ C ∧ Set.EqOn R w K ∧
        wkpENorm p k Set.univ R hR ≤ ENNReal.ofReal C * wkpENormLoc p k Ω w hw := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  -- ═══ 第 1 步（LaTeX L2629–2633 的 `ζ_i ∈ C_c^∞(W_i)`）：半空间**内部**的截断 `ρ` ═══
  obtain ⟨V, hVo, hKV, -, ρ, hρcd, hρc, hρs, hρ0, hρle, hρV⟩ :=
    exists_smoothPartitionOfUnity_compact hΩo hKc hKΩ
  -- ═══ 第 2 步（`eq:ch05-统一-zeta`）：`ρ·w` 的射流与半范数界 ═══
  set J : ExtWkpJet p (m + 1) Ω w := extWkpJetOf hw with hJdef
  have hdρ : ∀ γ : MultiIndex n, ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv ρ γ) :=
    fun γ => contDiff_iterDeriv hρcd γ
  have hdρc : ∀ γ : MultiIndex n, HasCompactSupport (iterDeriv ρ γ) :=
    fun γ => hasCompactSupport_iterDeriv hρc γ
  choose Mder hMder0 hMder using fun γ : MultiIndex n =>
    ext_exists_abs_bound_of_continuous (hdρ γ).continuous (hdρc γ)
  obtain ⟨hJsupp, hJc, hJle⟩ :=
    ext_exists_truncation_jet_le_kcf hp1 hΩo J hρcd hρc hMder0 hMder
  set Jt : ExtWkpJet p (m + 1) Ω (fun x => ρ x * w x) := extTruncJetKcf hp1 J hρcd hρc
    with hJtdef
  -- ═══ 第 3 步（载体桥的射流版）：升到全空间载体，半范数用同一个射流 ═══
  have hφc : HasCompactSupport (fun x => ρ x * w x) := hρc.mul_right
  have hφs : tsupport (fun x => ρ x * w x) ⊆ Ω :=
    (ext_tsupport_mul_subset_left (A := w) (ψ := ρ)).trans hρs
  obtain ⟨hglob, hglobeq⟩ :=
    ext_exists_memWkpOn_univ_norm_of_jet_k hp1 hΩo hφc hφs Jt
      (fun is his => (hJsupp is his).trans hρs) hJc
  -- ═══ 第 4 步（`eq:ch05-统一-反射估计`）：半空间高阶反射 ═══
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ x (lastCoord (n := n))} with hHdef
  have hH : MemWkpOn p (m + 1) H (fun x => ρ x * w x) := hglob.mono_set (Set.subset_univ H)
  have hHle : wkpENorm p (m + 1) H (fun x => ρ x * w x) hH
      ≤ wkpENormLocJet p (m + 1) Ω Jt := by
    calc wkpENorm p (m + 1) H (fun x => ρ x * w x) hH
        ≤ wkpENorm p (m + 1) Set.univ (fun x => ρ x * w x) hglob :=
          ext_wkpENorm_mono_set (Set.subset_univ _) hglob hH
      _ = wkpENormLocJet p (m + 1) Ω Jt := hglobeq
  obtain ⟨c, hū, heqf, hnorm⟩ :=
    ext_exists_reflectHalfSpace_memWkp_norm (n := n) (m := m) (p := p) hp1 hH
  -- ═══ 第 5 步：常数打包 ═══
  set C0 : ℝ := 1 + ∑ j : Fin (m + 1), |c j| * ((j : ℝ) + 1) ^ (1 / p.toReal) with hC0def
  have hC00 : 0 ≤ C0 := by
    rw [hC0def]
    have hterm : ∀ j : Fin (m + 1), 0 ≤ |c j| * ((j : ℝ) + 1) ^ (1 / p.toReal) :=
      fun j => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
    have hsum : 0 ≤ ∑ j : Fin (m + 1), |c j| * ((j : ℝ) + 1) ^ (1 / p.toReal) :=
      Finset.sum_nonneg (fun j _ => hterm j)
    linarith
  set Cρ : ℝ := ∑ α ∈ listsUpTo (n := n) (m + 1), ∑ σ : Mask α, Mder (subIdx α σ) with hCρdef
  have hCρ0 : 0 ≤ Cρ :=
    Finset.sum_nonneg (fun α _ => Finset.sum_nonneg (fun σ _ => hMder0 _))
  refine ⟨C0 * Cρ, reflectHalfSpace m c (fun x => ρ x * w x), hū, mul_nonneg hC00 hCρ0,
    ?_, ?_⟩
  · -- `R = w` 于 `K`：`K ⊆ Ω ⊆ H⁰ ⊆ H` 上反射不动，`ρ = 1` 于 `K`
    intro x hxK
    have hxΩ : x ∈ Ω := hKΩ hxK
    have hxH : x ∈ H := by
      rw [hHdef]
      simpa only [Set.mem_ofPred_eq] using le_of_lt (hΩH hxΩ)
    show reflectHalfSpace m c (fun x => ρ x * w x) x = w x
    rw [heqf hxH]
    show ρ x * w x = w x
    rw [hρV x (hKV hxK), one_mul]
  · -- 范数链条
    have hJeq : wkpENormLocJet p (m + 1) Ω J = wkpENormLoc p (m + 1) Ω w hw :=
      (wkpENormLoc_eq_jet hΩo hp1 hw J).symm
    calc wkpENorm p (m + 1) Set.univ (reflectHalfSpace m c (fun x => ρ x * w x)) hū
        ≤ ENNReal.ofReal C0 * wkpENorm p (m + 1) H (fun x => ρ x * w x) hH := hnorm
      _ ≤ ENNReal.ofReal C0 * wkpENormLocJet p (m + 1) Ω Jt := mul_le_mul' le_rfl hHle
      _ ≤ ENNReal.ofReal C0 * (ENNReal.ofReal Cρ * wkpENormLocJet p (m + 1) Ω J) :=
          mul_le_mul' le_rfl hJle
      _ = ENNReal.ofReal C0 * (ENNReal.ofReal Cρ * wkpENormLoc p (m + 1) Ω w hw) := by
          rw [hJeq]
      _ = ENNReal.ofReal (C0 * Cρ) * wkpENormLoc p (m + 1) Ω w hw := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC00]

/-! ## 2. 平移不变性

W^{k,p}(ℝⁿ) 在平移  ↦ f(· + a) 下不变、半范数不变。这一条在库中未单列；
它是「沿法向平移 δ 再用 S04_Extension.lean 的高阶反射」那条绕法的最后一环，
本身也是 Sobolev 空间的换元性质（平移是 |det| = 1 的仿射换元）。

证明路线：弱导数恒等式在试验函数 φ 上作换元 φ ↦ φ(· - a)；
半范数的等式用 eLpNorm_comp_measurePreserving（平移是保测变换）。 -/

/-- **Lᵖ 半范数在平移下不变**（ ↦ f(· + a)）。 -/
theorem ext_eLpNorm_add_right (p : ℝ≥0∞) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f volume) (a : EuclideanSpace ℝ (Fin n)) :
    eLpNorm (fun x => f (x + a)) p volume = eLpNorm f p volume := by
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) => x + a) volume volume :=
    measurePreserving_add_right volume a
  simpa only [Function.comp_def] using
    eLpNorm_comp_measurePreserving (f := fun x : EuclideanSpace ℝ (Fin n) => x + a)
      (μ := volume) (ν := volume) (g := f) hf hmp

/-- **MemLp 在平移下不变**。 -/
theorem ext_memLp_add_right {p : ℝ≥0∞} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f p volume) (a : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun x => f (x + a)) p volume := by
  show eLpNorm (fun x => f (x + a)) p volume < ⊤
  rw [ext_eLpNorm_add_right p hf.aestronglyMeasurable a]
  exact hf

/-- **局部可积性在平移下不变**。

把 IntegrableOn f K 换成 IntegrableOn f (K + a)（平移保持紧性），再沿保测平移
T = (· + a) 拉回：Integrable ((K+a).indicator f ∘ T) ↔ Integrable ((K+a).indicator f)。 -/
theorem ext_locallyIntegrable_add_right {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyIntegrable f volume) (a : EuclideanSpace ℝ (Fin n)) :
    LocallyIntegrable (fun x => f (x + a)) volume := by
  rw [locallyIntegrable_iff] at hf ⊢
  intro K hK
  classical
  set T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => x + a with hT
  have hmp : MeasurePreserving T volume volume := measurePreserving_add_right volume a
  have hTinj : Function.Injective T := fun x y hxy => add_right_cancel hxy
  have hTKc : IsCompact (T '' K) := hK.image (by rw [hT]; fun_prop)
  have hTKmeas : MeasurableSet (T '' K) := hTKc.isClosed.measurableSet
  have hLI : IntegrableOn f (T '' K) volume := hf (T '' K) hTKc
  have hind : Integrable ((T '' K).indicator f) volume :=
    (integrable_indicator_iff hTKmeas).2 hLI
  have hcomp : Integrable ((T '' K).indicator f ∘ T) volume :=
    (hmp.integrable_comp hind.aestronglyMeasurable).2 hind
  have hpre : T ⁻¹' (T '' K) = K := Set.preimage_image_eq K hTinj
  have hfun : ((T '' K).indicator f ∘ T) = K.indicator (fun x => f (T x)) := by
    funext x
    rw [Function.comp_apply, ← Set.indicator_comp_right (f := T) (s := T '' K) (g := f), hpre]
    rfl
  rw [hfun] at hcomp
  exact (integrable_indicator_iff hK.isClosed.measurableSet).1 hcomp

/-- **一步弱导数在平移下不变**：D_i u = g ⟹ D_i(u(·+a)) = g(·+a)。 -/
theorem ext_hasWeakDeriv_add_right {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) (a : EuclideanSpace ℝ (Fin n)) :
    HasWeakDeriv (fun x => u (x + a)) (fun x => g (x + a)) i := by
  obtain ⟨huLI, hgLI, hint⟩ := h
  refine ⟨ext_locallyIntegrable_add_right huLI a, ext_locallyIntegrable_add_right hgLI a, ?_⟩
  intro φ hφ hφc
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => φ (y - a) with hψdef
  have hψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ := by
    rw [hψdef]
    exact hφ.comp (contDiff_id.sub contDiff_const)
  have hψc : HasCompactSupport ψ := by
    rw [hψdef]
    have h := hφc.comp_homeomorph (Homeomorph.subRight a)
    simpa only [Function.comp_def, Homeomorph.subRight_apply] using h
  have hψderiv : ∀ y, (fderiv ℝ ψ y) (EuclideanSpace.single i 1)
      = (fderiv ℝ φ (y - a)) (EuclideanSpace.single i 1) := by
    intro y
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z - a)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y := hasFDerivAt_sub_const a
    have h2 : HasFDerivAt ψ (fderiv ℝ φ (y - a)) y := by
      have h3 : HasFDerivAt (φ ∘ fun z : EuclideanSpace ℝ (Fin n) => z - a)
          ((fderiv ℝ φ (y - a)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) y :=
        HasFDerivAt.comp y
          (DifferentiableAt.hasFDerivAt
            ((hφ.differentiable (by simp)).differentiableAt (x := y - a))) h1
      simpa only [hψdef, Function.comp_def, ContinuousLinearMap.comp_id] using h3
    rw [h2.fderiv]
  have hL : ∫ x, u (x + a) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ y, u y * (fderiv ℝ ψ y) (EuclideanSpace.single i 1) := by
    calc ∫ x, u (x + a) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
        = ∫ x, (fun y => u y * (fderiv ℝ φ (y - a)) (EuclideanSpace.single i 1)) (x + a) := by
          refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
          simp only [add_sub_cancel_right]
      _ = ∫ y, u y * (fderiv ℝ φ (y - a)) (EuclideanSpace.single i 1) :=
          integral_add_right_eq_self
            (fun y : EuclideanSpace ℝ (Fin n) =>
              u y * (fderiv ℝ φ (y - a)) (EuclideanSpace.single i 1)) a
      _ = ∫ y, u y * (fderiv ℝ ψ y) (EuclideanSpace.single i 1) :=
          integral_congr_ae (Filter.Eventually.of_forall (fun y => by simp only [hψderiv]))
  have hR : ∫ y, g y * ψ y = ∫ x, g (x + a) * φ x := by
    have h1 : ∫ y, g y * ψ y
        = ∫ y, (fun z => g z * φ (z - a)) y := by
      refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
      rw [hψdef]
    rw [h1]
    calc ∫ y, g y * φ (y - a)
        = ∫ y, (fun z => g z * φ (z - a)) y := rfl
      _ = ∫ x, (fun z => g z * φ (z - a)) (x + a) :=
          (integral_add_right_eq_self
            (fun z : EuclideanSpace ℝ (Fin n) => g z * φ (z - a)) a).symm
      _ = ∫ x, g (x + a) * φ x := by
          refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
          simp only [add_sub_cancel_right]
  have hmain := hint ψ hψcd hψc
  rw [hL, hmain, hR]

/-- **迭代弱导数在平移下不变**。 -/
theorem ext_hasWeakDerivMulti_add_right {is : MultiIndex n}
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} (h : HasWeakDerivMulti u is g)
    (a : EuclideanSpace ℝ (Fin n)) :
    HasWeakDerivMulti (fun x => u (x + a)) is (fun x => g (x + a)) := by
  induction is generalizing g with
  | nil => exact congrArg (fun z : EuclideanSpace ℝ (Fin n) → ℝ => fun x => z (x + a)) h
  | cons i is ih =>
      obtain ⟨h', hh', hg'⟩ := h
      exact ⟨fun x => h' (x + a), ih hh', ext_hasWeakDeriv_add_right hg' a⟩

/-- **W^{k,p}(ℝⁿ) 在平移下不变**。 -/
theorem MemWkpOn.add_right {p : ℝ≥0∞} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k Set.univ u)
    (a : EuclideanSpace ℝ (Fin n)) :
    MemWkpOn p k Set.univ (fun x => u (x + a)) := by
  intro is his
  obtain ⟨g, hg, hl⟩ := h is his
  refine ⟨fun x => g (x + a), ext_hasWeakDerivMulti_add_right hg a, ?_⟩
  rw [Measure.restrict_univ] at hl ⊢
  exact ext_memLp_add_right hl a

/-- **W^{k,p}(ℝⁿ) 半范数在平移下不变**。 -/
theorem ext_wkpENorm_add_right {p : ℝ≥0∞} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k Set.univ u)
    (h' : MemWkpOn p k Set.univ (fun x => u (x + a))) :
    wkpENorm p k Set.univ (fun x => u (x + a)) h' = wkpENorm p k Set.univ u h := by
  have hG : ∀ is : MultiIndex n, is.length ≤ k → HasWeakDerivMulti u is (wkpRep h is) :=
    fun is his => (wkpRep_spec h his).1
  have hG' : ∀ is : MultiIndex n, is.length ≤ k →
      HasWeakDerivMulti (fun x => u (x + a)) is (fun x => wkpRep h is (x + a)) :=
    fun is his => ext_hasWeakDerivMulti_add_right (hG is his) a
  rw [extJetENorm_eq_wkpENorm hG' h', extJetENorm_eq_wkpENorm hG h]
  refine Finset.sum_congr rfl (fun is _ => ?_)
  rw [Measure.restrict_univ]
  exact ext_eLpNorm_add_right p
    (by
      simpa only [Measure.restrict_univ] using
        (wkpRep_spec h (mem_listsUpTo.mp is.2)).2.aestronglyMeasurable) a

end LeanProject.PDE
