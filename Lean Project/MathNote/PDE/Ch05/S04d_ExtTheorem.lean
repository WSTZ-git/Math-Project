import MathNote.PDE.Ch05.S04c_Reflection

/-!
# 第 5 章 §4 定量扩张定理（`k = 1`、`1 ≤ p < ∞`）

对应 LaTeX：`contents/Chapter-05/section-04.tex`

* `theorem:ch05-扩张定理`：L2508–2918
* `\textbf{Step 1}` 边界拉直覆盖：L2525–2550
* `\textbf{Step 2}` 局部高阶反射与复合：L2551–2626（`eq:ch05-统一-反射估计`、`eqnhjNHJNJZZZ`）
* `\textbf{Step 3}` 单位分解与整体估计：L2627–2757（`eq:ch05-统一-zeta`、`eq:ch05-统一-smooth估计`、`eq:ch05-统一-等于u`）

本文件在 `S04b_QuantExt.lean`（截断、坐标拉回的定量估计）与
`S04c_Reflection.lean`（跨界面偶反射的定量估计，常数 `2`）之上，补齐逐片组装所需的
最后两块纯组合估计，并组装出主定理。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| 缺口 A：目标侧 push-forward 的弱导数恒等式（局部载体） | `ext_hasWeakDerivOn_comp_of_memWkpLoc` |
| 缺口 A：目标侧 push-forward 的射流与范数估计 | `extCompJetLoc`、`ext_exists_wkpENormLoc_comp_le_loc` |
| 缺口 A（拉平卡形式，含行列式与体积的几何准备） | `ext_exists_chart_target_jet_le` |
| 缺口 B：沿卡拉回的射流与范数估计 | `ext_exists_comp_truncation_jet_le` |
| 内部片（`eq:ch05-统一-zeta` 的 `k = 1` 形式，全空间射流） | `ext_exists_interior_piece` |
| 边界片（反射 + 截断 + 拉回） | `ext_exists_chart_piece_jet_le` |
| 主定理 `theorem:ch05-扩张定理` 的定量形式 | `extension_exists_norm` |

## 证明结构

笔记 `\textbf{Step 2}`–`\textbf{Step 3}` 的定量内容在 Lean 中分成三块：

1. **缺口 A**（`ext_exists_wkpENormLoc_comp_le_loc`）：把 `u ∈ W^{1,p}(U)` 沿拉平卡
   `Ψ` 推到目标侧，得 `w = u∘Ψ^{-1}` 的 `L^p` 归属、局部弱导数与半范数估计
   `≤ (C^{1/p} + nMC^{1/p})‖u‖`。弱导数恒等式用「在 `U ∩ V` 内取截断 `ζ`、把 `ζu`
   过桥成全局 `W^{1,p}`、再用全空间链式法则」实现（截断只改变 `tsupport φ` 之外的值）。
2. **缺口 B**（`ext_exists_comp_truncation_jet_le`）：`v ∈ W^{1,p}(ℝⁿ)`、`θ ∈ C_c^∞(V)`、
   `tsupport θ ⊆ V ⊆ Ψ.source` 时 `θ·(v∘Ψ)` 的显式弱导数族与范数估计。
3. **组装**：拉平覆盖（内部片 `W_0 ⊂⊂ U`，边界片 `W_i` 配卡 `Ψ_i`）→ 单位分解
   `{θ_k}` → 逐片估计 → `extJetENorm_sum_le` 求和 → 常数打包。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 缺口 A：目标侧 push-forward（局部载体）

笔记 L2580–2600：`\overline{u_i} := \overline{u_i'} ∘ \Phi_i`，`\overline{u_i'} := u_i'` 的反射，
而 `u_i' := u ∘ Ψ_i`。这里先把 `u ∘ Ψ^{-1}` 的定量性质做出来。 -/

/-- **`L^p` 在「`H` 上于 `S` 外为零」的函数的两种限制测度下相同**：
`S ⊆ H` 且 `f` 在 `H \ S` 上为 `0` 时
`‖f‖_{Lᵖ(H)} = ‖f‖_{Lᵖ(S)}`。

逐片组装时 `f = χ·w`（`w` 是拉平片在目标侧的像），它在 `H \ Ω` 上为 `0`，
但 `tsupport (χ·w)` 未必含于 `Ω`（`χ` 的支撑跨界面），故不能用
`ext_eLpNorm_restrict_congr_of_tsupport_subset`。 -/
theorem ext_eLpNorm_restrict_eq_of_eq_zero_off {p : ℝ≥0∞}
    {S H : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) (hH : MeasurableSet H) (hSH : S ⊆ H)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ x ∈ H, x ∉ S → f x = 0) :
    eLpNorm f p (volume.restrict H) = eLpNorm f p (volume.restrict S) := by
  have hae : f =ᵐ[volume.restrict H] S.indicator f := by
    filter_upwards [ae_restrict_mem hH] with x hx
    by_cases hxs : x ∈ S
    · rw [Set.indicator_of_mem hxs]
    · rw [Set.indicator_of_notMem hxs]
      exact hf x hx hxs
  calc eLpNorm f p (volume.restrict H)
      = eLpNorm (S.indicator f) p (volume.restrict H) := eLpNorm_congr_ae hae
    _ = eLpNorm f p ((volume.restrict H).restrict S) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet
    _ = eLpNorm f p (volume.restrict S) := by rw [Measure.restrict_restrict_of_subset hSH]

set_option maxHeartbeats 4000000 in
/-- **局部载体上的链式法则（弱导数恒等式）**：`D_i(u∘Φ) = Σ_k (D_k u)(Φ·)·(D_iΦ)_k`。

对应 LaTeX L2588–2600（`proposition:ch05-复合Wkp` 的 `k = 1` 情形）。与
`CompositionWkp.ext_hasWeakDerivOn_comp_of_memWkp` 的差别只有输入载体：那里要求
`u` 在全空间有弱导数（`HasWeakDerivMulti`），这里只要求 `u ∈ W^{1,p}(Φ.target)`
是笔记载体 `extMemWkpOnLoc`。

证明（截断 + 过桥）：固定试验函数 `φ`（`tsupport φ ⊆ Φ.source`），
`K := Φ '' tsupport φ` 紧且含于开集 `Φ.target`。取 `ζ ∈ C_c^∞(Φ.target)`、`ζ ≡ 1`
于 `K` 的一个开邻域。于是

* `v := ζ·u` 的全局弱导数可**显式**写出（`extHasWeakDerivOn.hasWeakDeriv_mul`：
  `G_k = ζ·D_ku + (∂_kζ)·u`），不需要过桥；
* 对 `v` 用 `ext_integral_comp_of_memWkp` 得
  `∫ (ζu)(Φx)·∂_iφ = -∫ (Σ_k G_k(Φx)(DΦx)_k)·φ`；
* 在 `tsupport φ` 上 `Φx ∈ K ⊆ {ζ = 1}`，故 `ζ(Φx) = 1`、`∂_kζ(Φx) = 0`，
  即 `(ζu)(Φx) = u(Φx)`、`G_k(Φx) = D_ku(Φx)`（**逐点**，无需 a.e. 论证）。

这正是笔记在 `W_i ∩ U` 上用 `Φ_i` 把 `u` 与 `Ψ_i` 对齐的那一步。 -/
theorem ext_hasWeakDerivOn_comp_of_memWkpLoc {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ 1 (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p 1 Φ.target u)
    (J : ExtWkpJet p 1 Φ.target u) (i : Fin n) :
    extHasWeakDerivOn (fun x => u (Φ x))
      (fun x => ∑ k : Fin n, J.jet [k] (Φ x)
        * ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k) Φ.source i := by
  classical
  have huLp : MemLp u p (volume.restrict Φ.target) := by
    have h := J.memLp ([] : MultiIndex n) (by simp)
    rwa [J.nil] at h
  have hgLp : ∀ k : Fin n, MemLp (J.jet [k]) p (volume.restrict Φ.target) :=
    fun k => J.memLp [k] (by simp)
  have hLIu : LocallyIntegrableOn u Φ.target volume := ext_locallyIntegrableOn_of_memLp huLp hp1
  have hLIg : ∀ k : Fin n, LocallyIntegrableOn (J.jet [k]) Φ.target volume :=
    fun k => ext_locallyIntegrableOn_of_memLp (hgLp k) hp1
  intro φ hφ hc hsub
  -- ── 1. 紧集 `K = Φ '' tsupport φ ⊆ Φ.target`（对应笔记的 `W_i ∩ U` 像）
  set K : Set (EuclideanSpace ℝ (Fin n)) := ⇑Φ '' tsupport φ with hKdef
  have hKc : IsCompact K := hc.isCompact.image_of_continuousOn (hΦ.continuousOn.mono hsub)
  have hKt : K ⊆ Φ.target := by
    rintro y ⟨x, hx, rfl⟩
    exact Φ.map_source (hsub hx)
  -- ── 2. 截断函数 `ζ ≡ 1` 于 `K` 的开邻域，`tsupport ζ ⊆ Φ.target`
  obtain ⟨Vζ, hVζo, hKVζ, -, ζ, hζcd, hζc, hζs, -, -, hζV⟩ :=
    exists_smoothPartitionOfUnity_compact Φ.open_target hKc hKt
  -- ── 3. `ζ·u` 的全局弱导数族（Leibniz，显式）
  have hwk : ∀ k : Fin n, HasWeakDerivMulti (fun x => ζ x * u x) [k]
      (fun x => ζ x * J.jet [k] x
        + (fderiv ℝ ζ x) (EuclideanSpace.single k 1) * u x) := by
    intro k
    refine hasWeakDerivMulti_singleton ?_
    have hLIu' : LocallyIntegrableOn (J.jet []) Φ.target volume := by
      rw [J.nil]; exact hLIu
    have hmain := extHasWeakDerivOn.hasWeakDeriv_mul (Ω := Φ.target) (w := J.jet [])
      (g := J.jet [k]) (i := k) (θ := ζ) Φ.open_target hLIu' (hLIg k)
      (J.step ([] : MultiIndex n) k (by simp)) hζcd hζs
    simpa only [J.nil] using hmain
  -- ── 4. 各阶 `Lᵖ` 归属
  obtain ⟨Mζ, hMζ0, hMζ⟩ := ext_exists_abs_bound_of_continuous hζcd.continuous hζc
  have hdζcd : ∀ k : Fin n, ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x => (fderiv ℝ ζ x) (EuclideanSpace.single k 1)) :=
    fun k => ext_contDiff_fderiv_apply hζcd _
  have hdζc : ∀ k : Fin n, HasCompactSupport
      (fun x => (fderiv ℝ ζ x) (EuclideanSpace.single k 1)) :=
    fun k => hasCompactSupport_fderiv_apply hζc _
  choose Md hMd0 hMd using fun k : Fin n =>
    ext_exists_abs_bound_of_continuous (hdζcd k).continuous (hdζc k)
  have hζuLp : MemLp (fun x => ζ x * u x) p (volume.restrict Φ.target) :=
    ext_memLp_mul_of_abs_le hMζ0 huLp hζcd.continuous.aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall hMζ)
  have hGLp : ∀ k : Fin n, MemLp (fun x => ζ x * J.jet [k] x
      + (fderiv ℝ ζ x) (EuclideanSpace.single k 1) * u x)
      p (volume.restrict Φ.target) := by
    intro k
    exact (ext_memLp_mul_of_abs_le hMζ0 (hgLp k) hζcd.continuous.aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall hMζ)).add
      (ext_memLp_mul_of_abs_le (hMd0 k) huLp
        (hdζcd k).continuous.aestronglyMeasurable.restrict
        (Filter.Eventually.of_forall (hMd k)))
  -- ── 5. 对 `v = ζ·u` 用全空间链式法则（换元 + 分部积分）
  have hkey := ext_integral_comp_of_memWkp (Ω := Φ.source) (W := Φ.target)
    (Φ := Φ) (v := fun x => ζ x * u x)
    (g := fun k x => ζ x * J.jet [k] x
      + (fderiv ℝ ζ x) (EuclideanSpace.single k 1) * u x) (i := i) (φ := φ)
    Φ.open_source Φ.open_target (subset_refl _) hΦ hΦsymm
    (by rw [OpenPartialHomeomorph.image_source_eq_target]) (subset_refl _)
    hC hCtop hfinT hp1 hp hζuLp hwk hGLp hφ hc hsub
  -- ── 6. 左端：`tsupport φ` 上 `ζ(Φx) = 1`
  have hL : ∫ x, (fun y => ζ y * u y) (⇑Φ x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x, u (⇑Φ x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simp only []
    by_cases hx : x ∈ tsupport φ
    · have hxK : ⇑Φ x ∈ K := ⟨x, hx, rfl⟩
      have h1 : ζ (⇑Φ x) = 1 := hζV _ (hKVζ hxK)
      rw [h1, one_mul]
    · have hev : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hx
      have hd0 : (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
        rw [ext_fderiv_eq_zero_of_eventuallyEq_const hev]; rfl
      rw [hd0, mul_zero, mul_zero]
  -- ── 7. 右端：`tsupport φ` 上 `G_k(Φx) = D_ku(Φx)`
  have hR : ∫ x, (∑ k : Fin n, (ζ (⇑Φ x) * J.jet [k] (⇑Φ x)
        + (fderiv ℝ ζ (⇑Φ x)) (EuclideanSpace.single k 1) * u (⇑Φ x))
        * (fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1) k) * φ x
      = ∫ x, (∑ k : Fin n, J.jet [k] (⇑Φ x)
        * (fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1) k) * φ x := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simp only []
    by_cases hx : x ∈ tsupport φ
    · have hxK : ⇑Φ x ∈ K := ⟨x, hx, rfl⟩
      have h1 : ζ (⇑Φ x) = 1 := hζV _ (hKVζ hxK)
      have hzero : ∀ k : Fin n,
          (fderiv ℝ ζ (⇑Φ x)) (EuclideanSpace.single k 1) = 0 := by
        intro k
        have hev : ζ =ᶠ[𝓝 (⇑Φ x)] (fun _ => (1 : ℝ)) := by
          filter_upwards [hVζo.mem_nhds (hKVζ hxK)] with y hy
          exact hζV y hy
        rw [ext_fderiv_eq_zero_of_eventuallyEq_const hev]; rfl
      have hpt : ∀ k : Fin n, (ζ (⇑Φ x) * J.jet [k] (⇑Φ x)
          + (fderiv ℝ ζ (⇑Φ x)) (EuclideanSpace.single k 1) * u (⇑Φ x))
          = J.jet [k] (⇑Φ x) := by
        intro k
        rw [h1, hzero k, one_mul, zero_mul, add_zero]
      rw [Finset.sum_congr rfl (fun k _ => by rw [hpt k])]
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hφ0, mul_zero, mul_zero]
  -- ── 8. 拼接
  calc ∫ x, u (⇑Φ x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x, (fun y => ζ y * u y) (⇑Φ x)
          * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := hL.symm
    _ = -∫ x, (∑ k : Fin n, (ζ (⇑Φ x) * J.jet [k] (⇑Φ x)
          + (fderiv ℝ ζ (⇑Φ x)) (EuclideanSpace.single k 1) * u (⇑Φ x))
          * (fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1) k) * φ x := hkey
    _ = -∫ x, (∑ k : Fin n, J.jet [k] (⇑Φ x)
          * (fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1) k) * φ x := by rw [hR]

/-! ## 1.2 复合函数的射流与半范数估计 -/

/-- **复合函数的射流**（`k = 1`、局部载体）：零阶取 `u∘Φ`，一阶取链式法则的候选导数
`D_i(u∘Φ) = Σ_k (D_k u)(Φ·)·(D_iΦ)_k`。

与 `CompositionWkp.extCompJet` 的差别只在输入载体：那里是 `MemWkpOn`，这里是笔记载体
`extMemWkpOnLoc`，因此 `step` 用本文件 §1.1 的链式法则而不是库里的全空间版本。 -/
noncomputable def extCompJetLoc {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ 1 (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p 1 Φ.target u)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Φ.source, ∀ k : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single k 1)‖ ≤ M) :
    ExtWkpJet p 1 Φ.source (fun x => u (Φ x)) where
  jet is := match is with
    | [] => fun x => u (Φ x)
    | [i] => fun x => ∑ k, (extWkpJetOf hu).jet [k] (Φ x)
        * ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k
    | _ => 0
  nil := rfl
  memLp is his := by
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
    have hdet := ext_hasFDerivAt_symm_of_contDiffOn Φ hΦsymm
    have hqmp := ext_quasiMeasurePreserving_chart Φ hdet
    have huLp : MemLp u p (volume.restrict Φ.target) := by
      have h := (extWkpJetOf hu).memLp ([] : MultiIndex n) (by simp)
      rwa [(extWkpJetOf hu).nil] at h
    have hgLp : ∀ k : Fin n, MemLp ((extWkpJetOf hu).jet [k]) p (volume.restrict Φ.target) :=
      fun k => (extWkpJetOf hu).memLp [k] (by simp)
    match is, his with
    | [], _ =>
        exact lt_of_le_of_lt
          (ext_eLpNorm_comp_le Φ hqmp hdet hC hCtop hp0 hp huLp.aestronglyMeasurable)
          (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCtop)
            huLp.eLpNorm_lt_top)
    | [i], _ => exact ext_memLp_comp_fderiv_sum Φ hqmp hdet hC hCtop hp0 hp1 hp hΦ hgLp hM0 hM i
    | _ :: _ :: _, his => exact absurd his (by simp)
  step is i his := by
    match is, his with
    | [], _ =>
        exact ext_hasWeakDerivOn_comp_of_memWkpLoc hp1 hp Φ hΦ hΦsymm hC hCtop hfinT hu
          (extWkpJetOf hu) i
    | _ :: _, his => exact absurd his (by simp)

set_option maxHeartbeats 2000000 in
/-- **缺口 A：目标侧 push-forward 的定量估计（局部载体）**。

`u ∈ W^{1,p}(Φ.target)`（笔记载体）、`Φ` 双向 `C¹`、`|det DΦ^{-1}| ≤ C`、`DΦ` 有界 `M`、
`volume Φ.target < ⊤` 时，`u∘Φ ∈ W^{1,p}(Φ.source)`（笔记载体），且
```
‖u∘Φ‖_{W^{1,p}(Φ.source)}
  ≤ (C^{1/p} + n·M·C^{1/p}) ‖u‖_{W^{1,p}(Φ.target)}。
```
这是 `eq:ch05-复合估计`（L2588–2600）的 `k = 1` 定量形式，常数与 `u` 无关。
与 `CompositionWkp.ext_exists_wkpENormLoc_comp_le` 的差别只在输入载体。 -/
theorem ext_exists_wkpENormLoc_comp_le_loc {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ 1 (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p 1 Φ.target u)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Φ.source, ∀ k : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single k 1)‖ ≤ M) :
    ∃ hcomp : extMemWkpOnLoc p 1 Φ.source (fun x => u (Φ x)),
      wkpENormLoc p 1 Φ.source (fun x => u (Φ x)) hcomp
        ≤ (C ^ (1 / p.toReal) + (n : ℝ≥0∞) * (ENNReal.ofReal M * C ^ (1 / p.toReal)))
            * wkpENormLoc p 1 Φ.target u hu := by
  classical
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  have hdet := ext_hasFDerivAt_symm_of_contDiffOn Φ hΦsymm
  have hqmp := ext_quasiMeasurePreserving_chart Φ hdet
  have huLp : MemLp u p (volume.restrict Φ.target) := by
    have h := (extWkpJetOf hu).memLp ([] : MultiIndex n) (by simp)
    rwa [(extWkpJetOf hu).nil] at h
  have hgLp : ∀ k : Fin n, MemLp ((extWkpJetOf hu).jet [k]) p (volume.restrict Φ.target) :=
    fun k => (extWkpJetOf hu).memLp [k] (by simp)
  set Jc : ExtWkpJet p 1 Φ.source (fun x => u (Φ x)) :=
    extCompJetLoc hp1 hp Φ hΦ hΦsymm hC hCtop hfinT hu hM0 hM with hJcdef
  refine ⟨Jc.extMemWkpOnLoc, ?_⟩
  have hLHS : wkpENormLoc p 1 Φ.source (fun x => u (Φ x)) Jc.extMemWkpOnLoc
      = eLpNorm (fun x => u (⇑Φ x)) p (volume.restrict Φ.source)
        + ∑ i : Fin n, eLpNorm (fun x => ∑ k : Fin n, (extWkpJetOf hu).jet [k] (⇑Φ x)
            * ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp k)
            p (volume.restrict Φ.source) := by
    rw [wkpENormLoc_eq_jet Φ.open_source hp1 _ Jc, wkpENormLocJet_one_eq]
    rfl
  have hRHS : wkpENormLoc p 1 Φ.target u hu
      = eLpNorm u p (volume.restrict Φ.target)
        + ∑ k : Fin n, eLpNorm ((extWkpJetOf hu).jet [k]) p (volume.restrict Φ.target) := by
    rw [wkpENormLoc_eq_jet Φ.open_target hp1 hu (extWkpJetOf hu), wkpENormLocJet_one_eq,
      (extWkpJetOf hu).nil]
  rw [hLHS, hRHS]
  exact ext_eLpNorm_comp_one_sum_le Φ hqmp hdet hC hCtop hp0 hp1 hp hΦ huLp hgLp hM0 hM

/-! ## 1.3 局部半范数沿子集的单调性 -/

/-- **局部半范数沿子集单调**：`Ω ⊆ Ω'` 时 `‖u‖_{W^{k,p}(Ω)} ≤ ‖u‖_{W^{k,p}(Ω')}`。

两边的半范数都用**同一个**射流计算（`wkpENormLoc_eq_jet` 对任意射流成立）：把 `Ω'` 上的射流
用 `ExtWkpJet.restrictTo` 限制到 `Ω`，再逐项用 `eLpNorm_mono_measure`。 -/
theorem ext_wkpENormLoc_mono_set {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hΩΩ' : Ω ⊆ Ω')
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : extMemWkpOnLoc p k Ω' u) :
    wkpENormLoc p k Ω u (h.mono le_rfl hΩΩ') ≤ wkpENormLoc p k Ω' u h := by
  classical
  rw [wkpENormLoc_eq_jet (h := h.mono le_rfl hΩΩ') hΩ hp1
      (J := (extWkpJetOf h).restrictTo hΩΩ'),
    wkpENormLoc_eq_jet (h := h) hΩ' hp1 (J := extWkpJetOf h)]
  refine Finset.sum_le_sum (fun is _ => ?_)
  exact eLpNorm_mono_measure _ (Measure.restrict_mono hΩΩ' le_rfl)

/-! ## 1.4 缺口 A 的拉平卡形式 -/

set_option maxHeartbeats 4000000 in
/-- **缺口 A（拉平卡形式）**：把 `u ∈ W^{1,p}(U)` 沿拉平卡 `Ψ` 推到目标侧。

设 `u ∈ W^{1,p}(U)`（笔记载体）、`V` 开、`V ⊆ Ψ.source`、`V` 被紧集 `K ⊆ Ψ.source` 夹住。
令 `Φ := (Ψ ↾ (U ∩ V))^{-1}`、`Ω := Ψ '' (U ∩ V)`，则 `w := u∘Ψ^{-1} = u∘Φ` 在 `Ω` 上有射流
`J`（零阶 `w`，一阶 `D_i w = Σ_k (D_k u)(Ψ^{-1}·)·(D_iΨ^{-1})_k`），且

```
‖w‖_{W^{1,p}(Ω)} = Σ_{|α|≤1} ‖D^α w‖_{L^p(Ω)} ≤ C ‖u‖_{W^{1,p}(U)}
```

其中 `C = C_0^{1/p} + n·M·C_0^{1/p}`，`C_0` 是 `|det DΨ^{-1}|` 在 `Ψ '' K` 上的界、
`M` 是 `DΨ^{-1}` 在 `Ψ '' K` 上的界，二者只依赖 `Ψ` 与 `K`（论证见 §1.1–1.2）。 -/
theorem ext_exists_chart_target_jet_le [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p 1 U u)
    (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V) (hVsub : V ⊆ Ψ.source)
    (hΨ : ContDiffOn ℝ 1 (⇑Ψ) Ψ.source)
    (hΨs : ContDiffOn ℝ 1 (⇑Ψ.symm) Ψ.target)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hVK : V ⊆ K) (hKO : K ⊆ Ψ.source) :
    ∃ (C : ℝ) (J : ExtWkpJet p 1 (⇑Ψ '' (U ∩ V)) (fun y => u (Ψ.symm y))), 0 ≤ C ∧
      wkpENormLocJet p 1 (⇑Ψ '' (U ∩ V)) J ≤ ENNReal.ofReal C * wkpENormLoc p 1 U u hu := by
  classical
  have hsopen : IsOpen (U ∩ V) := hUo.inter hVo
  have hssub : U ∩ V ⊆ Ψ.source := fun x hx => hVsub hx.2
  -- 限制卡 `Φ = (Ψ ↾ (U ∩ V))^{-1}`
  set Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    (Ψ.restr (U ∩ V)).symm with hΦdef
  have hΦcoe : ⇑Φ = ⇑Ψ.symm := by
    rw [hΦdef]; simp [OpenPartialHomeomorph.restr]
  have hΦcoes : ⇑Φ.symm = ⇑Ψ := by
    rw [hΦdef]; simp [OpenPartialHomeomorph.restr]
  have hΦtgt : Φ.target = U ∩ V := by
    rw [hΦdef, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.restr_source' Ψ (U ∩ V) hsopen]
    exact Set.inter_eq_right.mpr hssub
  have hΦsrc : Φ.source = ⇑Ψ '' (U ∩ V) := by
    rw [hΦdef, OpenPartialHomeomorph.symm_source]
    exact ext_restr_target_eq_image Ψ hsopen hssub
  have hΦsrcT : Φ.source ⊆ Ψ.target := by
    rw [hΦsrc, ← OpenPartialHomeomorph.image_source_eq_target]
    exact Set.image_mono hssub
  -- 目标体积有限
  have hfinT : volume Φ.target ≠ ⊤ := by
    rw [hΦtgt]
    exact ne_of_lt (lt_of_le_of_lt
      (measure_mono (fun x hx => hVK hx.2)) hK.measure_lt_top)
  -- 逆映射 Jacobi 行列式的界
  obtain ⟨Mdet, hMdet0, hMdet⟩ := ext_exists_det_fderiv_bound Ψ.open_source hΨ hK hKO
  have hC : ∀ y ∈ Φ.symm.source,
      ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ ENNReal.ofReal Mdet := by
    intro y hy
    rw [hΦcoes]
    have hys : y ∈ U ∩ V := by
      rw [OpenPartialHomeomorph.symm_source, hΦtgt] at hy
      exact hy
    exact ENNReal.ofReal_le_ofReal (hMdet y (hVK hys.2))
  -- `DΦ` 在 `Φ.source` 上的界
  set Kimg : Set (EuclideanSpace ℝ (Fin n)) := ⇑Ψ '' K with hKimgdef
  have hKimgc : IsCompact Kimg := hK.image_of_continuousOn (hΨ.continuousOn.mono hKO)
  have hKimgT : Kimg ⊆ Ψ.target := by
    rw [hKimgdef, ← OpenPartialHomeomorph.image_source_eq_target]
    exact Set.image_mono hKO
  have hΦsrcK : Φ.source ⊆ Kimg := by
    rw [hΦsrc]
    exact Set.image_mono (fun x hx => hVK hx.2)
  have hbdd : ∀ k : Fin n, ∃ Mk : ℝ,
      ∀ y ∈ Kimg, ‖(fderiv ℝ (⇑Ψ.symm) y) (EuclideanSpace.single k 1)‖ ≤ Mk := by
    intro k
    have hcont : ContinuousOn
        (fun y => ‖(fderiv ℝ (⇑Ψ.symm) y) (EuclideanSpace.single k 1)‖) Ψ.target := by
      have h1 : ContinuousOn (fun y => fderiv ℝ (⇑Ψ.symm) y) Ψ.target :=
        hΨs.continuousOn_fderiv_of_isOpen Ψ.open_target (by simp)
      exact (h1.clm_apply continuousOn_const).norm
    obtain ⟨Mk, hMk⟩ := hKimgc.exists_bound_of_continuousOn (hcont.mono hKimgT)
    exact ⟨Mk, fun y hy => by simpa using hMk y hy⟩
  choose Mb hMb using hbdd
  set M : ℝ := ∑ k : Fin n, max (Mb k) 0 with hMdef
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun k _ => le_max_right _ _)
  have hM : ∀ x ∈ Φ.source, ∀ k : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single k 1)‖ ≤ M := by
    intro x hx k
    have hxK : x ∈ Kimg := hΦsrcK hx
    rw [hΦcoe]
    calc ‖(fderiv ℝ (⇑Ψ.symm) x) (EuclideanSpace.single k 1)‖ ≤ max (Mb k) 0 :=
          le_trans (hMb k x hxK) (le_max_left _ _)
      _ ≤ M := Finset.single_le_sum (f := fun k => max (Mb k) 0)
          (fun i _ => le_max_right _ _) (Finset.mem_univ k)
  -- 局部载体在目标侧
  have hus : extMemWkpOnLoc p 1 Φ.target u :=
    hΦtgt.symm ▸ (hu.mono le_rfl Set.inter_subset_left)
  -- 卡与逆卡的光滑性
  have hΦcd : ContDiffOn ℝ 1 (⇑Φ) Φ.source := by
    rw [hΦcoe]
    exact hΨs.mono hΦsrcT
  have hΦscd : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target := by
    rw [hΦcoes, hΦtgt]
    exact hΨ.mono hssub
  -- 常数：`C = C₀^{1/p} + n·M·C₀^{1/p}`
  set C : ℝ := Mdet ^ (1 / p.toReal) + (n : ℝ) * (M * Mdet ^ (1 / p.toReal)) with hCdef
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    have h1 : (0:ℝ) ≤ Mdet ^ (1 / p.toReal) := Real.rpow_nonneg hMdet0 _
    have h2 : (0:ℝ) ≤ M * Mdet ^ (1 / p.toReal) := mul_nonneg hM0 h1
    have h3 : (0:ℝ) ≤ (n : ℝ) * (M * Mdet ^ (1 / p.toReal)) :=
      mul_nonneg (Nat.cast_nonneg n) h2
    linarith
  -- 常数换算：`ofReal C₀^{1/p} + n·(ofReal M·ofReal C₀^{1/p}) = ofReal C`
  have hpow : ENNReal.ofReal Mdet ^ (1 / p.toReal)
      = ENNReal.ofReal (Mdet ^ (1 / p.toReal)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (x := Mdet) (p := 1 / p.toReal) hMdet0
      (by positivity : (0:ℝ) ≤ 1 / p.toReal)]
  have hΛ : ENNReal.ofReal Mdet ^ (1 / p.toReal)
        + (n : ℝ≥0∞) * (ENNReal.ofReal M * ENNReal.ofReal Mdet ^ (1 / p.toReal))
      = ENNReal.ofReal C := by
    have h1 : (0:ℝ) ≤ Mdet ^ (1 / p.toReal) := Real.rpow_nonneg hMdet0 _
    have h2 : (0:ℝ) ≤ M * Mdet ^ (1 / p.toReal) := mul_nonneg hM0 h1
    have h3 : (0:ℝ) ≤ (n:ℝ) * (M * Mdet ^ (1 / p.toReal)) :=
      mul_nonneg (Nat.cast_nonneg n) h2
    rw [hpow, hCdef, ENNReal.ofReal_add h1 h3]
    congr 1
    rw [show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) from (ENNReal.ofReal_natCast n).symm,
      ← ENNReal.ofReal_mul hM0,
      ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (n:ℝ))]
  -- 复合射流
  set J : ExtWkpJet p 1 Φ.source (fun x => u (Φ x)) :=
    extCompJetLoc hp1 hp Φ hΦcd hΦscd hC ENNReal.ofReal_ne_top hfinT hus hM0 hM with hJdef
  -- 半范数估计
  obtain ⟨hcomp, hle⟩ := ext_exists_wkpENormLoc_comp_le_loc hp1 hp Φ hΦcd hΦscd hC
    ENNReal.ofReal_ne_top hfinT hus hM0 hM
  have hJle : wkpENormLocJet p 1 Φ.source J
      ≤ ENNReal.ofReal C * wkpENormLoc p 1 U u hu := by
    rw [← wkpENormLoc_eq_jet Φ.open_source hp1 hcomp J]
    refine hle.trans ?_
    rw [hΛ]
    exact mul_le_mul' le_rfl
      (ext_wkpENormLoc_mono_set (k := 1) hp1 Φ.open_target hUo
        (by rw [hΦtgt]; exact Set.inter_subset_left) (h := hu))
  have hJcoe : (fun y => u (Ψ.symm y)) = (fun x => u (Φ x)) := by rw [← hΦcoe]
  rw [← hΦsrc, hJcoe]
  exact ⟨C, J, hC0, hJle⟩

end LeanProject.PDE
