import MathNote.PDE.WeakDeriv.WeakDerivOn

/-!
# Evans §5.4：扩张定理的 `k = 1` 存在性形式（`extension_exists`）

本文件完成 `Extension.extension_exists` 的**弱形式**（无范数估计、`k = 1`）：

> `U ⊆ ℝⁿ` 有界开、`∂U ∈ C¹`、`u ∈ W^{1,p}(U)`、`1 ≤ p < ∞`
> ⟹ 存在 `ũ ∈ W^{1,p}(ℝⁿ)` 使 `ũ = u` 于 `U`。

（`TODO(statement fixed): 限 k=1 与存在性形式`。）

## 组装的四块

1. **目标侧局部弱导数**（`WeakDerivOn.ext_halfspace_target_wkp`，已证）：把 `u ∈ W^{1,p}(U)`
   沿拉平卡 `Ψ` 推到目标侧，得到 `w = u∘Ψ.symm` 在 `Ψ '' (U ∩ V)` 上的 `Lᵖ` 归属与
   `extHasWeakDerivOn` 意义下的局部弱导数。
2. **沿卡把 `W^{1,p}(ℝⁿ)` 拉回**（`WeakDerivOn.ext_memWkpOn_comp_restr`，已证）：
   `tsupport θ ⊆ Ψ.source` 时 `θ·(v∘Ψ) ∈ W^{1,p}(ℝⁿ)`。
3. **局部偶反射**（`WeakDerivOn.ext_exists_halfspaceOn_reflection_memWkp`，已证）：
   开半空间 `H = {0 < y_t}` 上 `Lᵖ` 且局部弱可导的函数可偶延拓到全空间。
4. **拼接**（本文件）：拉平覆盖 + 单位分解 + 上述三块。

## 本文件新增的关键点

第 1 块给出的是 `w` 在 `Ψ '' (U ∩ V)` 上的局部弱导数，而第 3 块要求**整个半空间** `H`
上的局部弱导数。桥梁是**目标侧截断**：取 `χ ∈ C_c^∞`、`tsupport χ ⊆ Ψ.target`，
由局部弱导数的乘积法则得 `χ·w` 在 `H` 上有局部弱导数
`χ·g_i + (∂_iχ)·w`（`extHasWeakDerivOn.mul_local_halfspace`），
再对 `χ·w` 用第 3 块。截断 `χ` 的目的正是把「`w` 在 `Ψ.target` 外的无用值」屏蔽掉；
由于 `tsupport χ` 不必落在 `H` 内，乘积法则需要在「`tsupport χ ∩ H ⊆ Ω`」的形式下使用
（`Ω = Ψ '' (U ∩ V)` 是已知弱导数恒等式的开集）。
-/

open MeasureTheory
open scoped Topology ENNReal Pointwise

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 支撑搬运：`Lᵖ` 从子集升到半空间 -/

/-- 若 `f` 在 `H` 上于 `S` 外恒为零、且 `f ∈ Lᵖ(S)`（`S ⊆ H`），则 `f ∈ Lᵖ(H)`。

组装中 `f` 是 `χ·w`（`w` 在 `χ` 的支撑外是拉平卡的无用值）：`χ·w` 在 `H` 上只在
`Ω = Ψ '' (U ∩ V)` 内可能非零，故 `Lᵖ` 归属可从 `Ω` 搬到整个半空间。 -/
theorem ext_memLp_restrict_of_eq_zero_off {p : ℝ≥0∞}
    {S H : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) (hH : MeasurableSet H) (hSH : S ⊆ H)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ x ∈ H, x ∉ S → f x = 0)
    (h : MemLp f p (volume.restrict S)) :
    MemLp f p (volume.restrict H) := by
  rw [memLp_iff] at h ⊢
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
    _ < ⊤ := h

/-- 拉平卡限制到开集 `s ⊆ Ψ.source` 后，其目标恰为像 `Ψ '' s`。 -/
theorem ext_restr_target_eq_image
    (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s) (hsub : s ⊆ Ψ.source) :
    (Ψ.restr s).target = Ψ '' s := by
  rw [OpenPartialHomeomorph.restr_toPartialEquiv' _ _ hs, PartialEquiv.restr_target]
  ext y
  constructor
  · rintro ⟨hyt, hys⟩
    exact ⟨Ψ.symm y, hys, Ψ.right_inv hyt⟩
  · rintro ⟨x, hxs, rfl⟩
    refine ⟨Ψ.map_source (hsub hxs), ?_⟩
    show Ψ.symm (Ψ x) ∈ s
    rw [OpenPartialHomeomorph.left_inv Ψ (hsub hxs)]
    exact hxs

/-! ## 2. 局部弱导数乘目标侧截断（半空间形式） -/

/-- **局部弱导数乘光滑紧支撑因子**（半空间形式）。

设 `w` 在开集 `Ω` 上有局部弱导数 `g`，`χ ∈ C_c^∞` 且 `tsupport χ ∩ H ⊆ Ω`
（`H = {0 < y_t}`）。则 `χ·w` 在**整个** `H` 上有局部弱导数
`χ·g + (∂_iχ)·w`。

证明：对支撑含于 `H` 的试验函数 `φ`，乘积 `χφ` 的支撑含于 `tsupport χ ∩ H ⊆ Ω`，
故可用 `w` 在 `Ω` 上的恒等式；再用乘积法则 `fderiv_mul` 与积分拆分即得。
`tsupport χ` 不必含于 `H`，这正是本引理与 `extHasWeakDerivOn.hasWeakDeriv_mul`
（要求 `tsupport χ ⊆ Ω`）的差别。 -/
theorem extHasWeakDerivOn.mul_local_halfspace [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {w g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : extHasWeakDerivOn w g Ω i) (hLIw : LocallyIntegrableOn w Ω)
    (hLIg : LocallyIntegrableOn g Ω)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχs : tsupport χ ∩ {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} ⊆ Ω) :
    extHasWeakDerivOn (fun x => χ x * w x)
      (fun x => χ x * g x + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x)
      {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} i := by
  classical
  intro φ hφ hφc hφs
  -- ## 乘积 `χφ` 是落进 `Ω` 的试验函数
  have hχφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => χ x * φ x) := hχ.mul hφ
  have hχφsub : tsupport (fun x => χ x * φ x) ⊆ tsupport φ :=
    ext_tsupport_mul_subset_right (A := χ) (ψ := φ)
  have hχφc : HasCompactSupport (fun x => χ x * φ x) :=
    hφc.isCompact.of_isClosed_subset (isClosed_tsupport _) hχφsub
  have hχφs : tsupport (fun x => χ x * φ x) ⊆ Ω := fun y hy => by
    have h1 : y ∈ tsupport χ := ext_tsupport_mul_subset_left (A := φ) (ψ := χ) hy
    exact hχs ⟨h1, hφs (hχφsub hy)⟩
  have hmain := h (fun x => χ x * φ x) hχφcd hχφc hχφs
  -- ## 逐点乘积法则
  have hpt : ∀ z : EuclideanSpace ℝ (Fin n),
      (fderiv ℝ (fun x => χ x * φ x) z) (EuclideanSpace.single i 1)
        = χ z * (fderiv ℝ φ z) (EuclideanSpace.single i 1)
          + (fderiv ℝ χ z) (EuclideanSpace.single i 1) * φ z := by
    intro z
    rw [show (fun x => χ x * φ x)
      = ((χ : EuclideanSpace ℝ (Fin n) → ℝ)
        * (φ : EuclideanSpace ℝ (Fin n) → ℝ)) from rfl]
    rw [fderiv_mul (hχ.differentiable (by simp)).differentiableAt
      (hφ.differentiable (by simp)).differentiableAt]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  -- ## 可积性
  have hI_A : Integrable (fun x => w x * (fderiv ℝ (fun y => χ y * φ y) x)
      (EuclideanSpace.single i 1)) :=
    ext_integrable_mul_fderiv_of_locallyIntegrableOn hLIw hχφcd hχφc hχφs _
  have hdχ : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1)) :=
    ext_contDiff_fderiv_apply hχ _
  have hdχsub : tsupport (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1) * φ x) ⊆ Ω :=
    fun y hy => by
      have h1 : y ∈ tsupport (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1)) :=
        ext_tsupport_mul_subset_left (A := φ)
          (ψ := fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1)) hy
      have h2 : y ∈ tsupport φ :=
        ext_tsupport_mul_subset_right
          (A := fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1)) (ψ := φ) hy
      exact hχs ⟨(tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)) h1, hφs h2⟩
  have hdχc : HasCompactSupport
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1) * φ x) :=
    hφc.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (ext_tsupport_mul_subset_right
        (A := fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1)) (ψ := φ))
  have hdχcd : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1) * φ x) := hdχ.mul hφ
  have hI_C : Integrable
      (fun x => w x * ((fderiv ℝ χ x) (EuclideanSpace.single i 1) * φ x)) :=
    ext_integrable_mul_of_locallyIntegrableOn hLIw hdχcd hdχc hdχsub
  have hI_B : Integrable
      (fun x => w x * (χ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))) := by
    have h1 : Integrable (fun x => w x * (fderiv ℝ (fun y => χ y * φ y) x)
        (EuclideanSpace.single i 1)
        - w x * ((fderiv ℝ χ x) (EuclideanSpace.single i 1) * φ x)) := hI_A.sub hI_C
    refine h1.congr (Filter.Eventually.of_forall (fun x => ?_))
    simp only [hpt x]
    ring
  have hI_E1 : Integrable
      (fun x => χ x * g x * φ x) := by
    have h1 : Integrable (fun x => g x * (χ x * φ x)) :=
      ext_integrable_mul_of_locallyIntegrableOn hLIg hχφcd hχφc hχφs
    exact h1.congr (Filter.Eventually.of_forall (fun x => by ring))
  have hI_E2 : Integrable
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x * φ x) := by
    refine hI_C.congr (Filter.Eventually.of_forall (fun x => ?_))
    ring
  -- ## 积分恒等式
  have hA : ∫ x, w x * (fderiv ℝ (fun x => χ x * φ x) x) (EuclideanSpace.single i 1)
      = -∫ x, g x * (χ x * φ x) := hmain
  have hAeq : ∫ x, w x * (fderiv ℝ (fun x => χ x * φ x) x) (EuclideanSpace.single i 1)
      = (∫ x, w x * (χ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)))
        + ∫ x, w x * ((fderiv ℝ χ x) (EuclideanSpace.single i 1) * φ x) := by
    rw [← integral_add hI_B hI_C]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by
      simp only [hpt x]; ring))
  have hE1eq : ∫ x, g x * (χ x * φ x) = ∫ x, χ x * g x * φ x :=
    integral_congr_ae (Filter.Eventually.of_forall (fun x => by ring))
  have hE2eq : ∫ x, w x * ((fderiv ℝ χ x) (EuclideanSpace.single i 1) * φ x)
      = ∫ x, (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x * φ x :=
    integral_congr_ae (Filter.Eventually.of_forall (fun x => by ring))
  have hsum : (∫ x, (χ x * g x + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x) * φ x)
      = (∫ x, χ x * g x * φ x)
        + (∫ x, (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x * φ x) := by
    rw [show (fun x => (χ x * g x + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x) * φ x)
        = (fun x => χ x * g x * φ x
          + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x * φ x) from by
      funext x; ring]
    exact integral_add hI_E1 hI_E2
  have hB : (∫ x, w x * (χ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)))
      = -((∫ x, χ x * g x * φ x)
        + (∫ x, (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x * φ x)) := by
    have h1 := hAeq
    rw [hA, hE1eq, hE2eq] at h1
    linarith
  calc ∫ x, (χ x * w x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x, w x * (χ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
        integral_congr_ae (Filter.Eventually.of_forall (fun x => by ring))
    _ = -((∫ x, χ x * g x * φ x)
          + (∫ x, (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x * φ x)) := hB
    _ = -∫ x, (χ x * g x + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x) * φ x := by
        rw [hsum]

/-! ## 3. 拉平卡上的延拓片 -/

set_option maxHeartbeats 2000000 in
/-- **拉平卡上的延拓片**（组装的核心）。

`U` 开、`u ∈ W^{1,p}(U)`、`Ψ` 是双向 `C¹` 的拉平卡、`V` 是 `Ψ.source` 中的开集且
`Ψ '' (U ∩ V) = Ψ.target ∩ {0 < y_t}`（`IsC1Boundary` 给出的标准形状）。
设 `θ` 紧支撑且 `tsupport θ ⊆ V`。则存在 `vext ∈ W^{1,p}(ℝⁿ)`，使

`x ∈ tsupport θ`、`x ∈ U` ⟹ `vext (Ψ x) = u x`。

## 构造

* 取 `ε > 0` 使 `cthickening ε (tsupport θ) ⊆ V`，令 `V' := thickening ε (tsupport θ)`、
  `Ω := Ψ '' (U ∩ V')`。则 `closure V'` 紧且含于 `Ψ.source`，故步 D-1
  （`ext_halfspace_target_wkp`）在 `V'` 上给出 `w = u∘Ψ.symm` 在 `Ω` 上的 `Lᵖ` 归属与
  局部弱导数 `g`。
* 取 `χ ∈ C_c^∞`，`tsupport χ ⊆ Ψ '' V'`、`χ ≡ 1` 于 `Ψ '' tsupport θ` 附近。
  `Ω ⊆ H` 且「`Ψ '' V' ∩ H ⊆ Ω`」（因为 `V' ⊆ V`、`y_t > 0` 的点必来自 `U`），
  故 `tsupport χ ∩ H ⊆ Ω`，乘积法则 `mul_local_halfspace` 给出 `χ·w` 在 `H` 上的局部弱导数。
* 对 `χ·w` 用局部偶反射（步 C），得 `vext ∈ W^{1,p}(ℝⁿ)`、`vext = χ·w` 于 `H`。
  在 `x ∈ tsupport θ ∩ U` 处 `Ψ x ∈ H` 且 `χ (Ψ x) = 1`，故 `vext (Ψ x) = u x`。 -/
theorem ext_exists_chart_piece [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 U u)
    (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V) (hVsub : V ⊆ Ψ.source)
    (hΨ : ContDiffOn ℝ 1 (⇑Ψ) Ψ.source)
    (hΨs : ContDiffOn ℝ 1 (⇑Ψ.symm) Ψ.target)
    (hflat : Ψ '' (U ∩ V) = {y | y ∈ Ψ.target ∧ 0 < y (lastCoord (n := n))})
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθc : HasCompactSupport θ) (hθV : tsupport θ ⊆ V) :
    ∃ vext : EuclideanSpace ℝ (Fin n) → ℝ, MemWkpOn p 1 Set.univ vext ∧
      ∀ x : EuclideanSpace ℝ (Fin n), x ∈ tsupport θ → x ∈ U → vext (Ψ x) = u x := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < x (lastCoord (n := n))} with hHdef
  have hHmeas : MeasurableSet H := by
    rw [hHdef]
    exact measurableSet_lt measurable_const (by fun_prop)
  set S : Set (EuclideanSpace ℝ (Fin n)) := tsupport θ with hSdef
  -- ## 1. 收紧到 `V' = thickening ε S`
  obtain ⟨ε, hε0, hε⟩ := hθc.isCompact.exists_cthickening_subset_open hVo hθV
  set V' : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening ε S with hV'def
  have hV'open : IsOpen V' := Metric.isOpen_thickening
  have hSV' : S ⊆ V' := Metric.self_subset_thickening hε0 S
  have hV'V : V' ⊆ V :=
    (Metric.thickening_subset_cthickening ε S).trans hε
  have hV'sub : V' ⊆ Ψ.source := hV'V.trans hVsub
  have hcthick : IsCompact (Metric.cthickening ε S) := hθc.isCompact.cthickening
  have hclc : closure V' ⊆ Metric.cthickening ε S :=
    Metric.closure_thickening_subset_cthickening ε S
  have hKcpt : IsCompact (closure V') :=
    hcthick.of_isClosed_subset isClosed_closure hclc
  -- ## 2. 步 D-1：目标侧的 `Lᵖ` 与局部弱导数
  obtain ⟨w, g, hw, hwLp, hweak, hgLp⟩ :=
    ext_halfspace_target_wkp (n := n) hp1 hp hUo hu Ψ hV'open hV'sub hΨ hΨs hKcpt
      subset_closure (hclc.trans (hε.trans hVsub))
  -- ## 3. 目标区域改写成 `Ω = Ψ '' (U ∩ V')`
  set Ω : Set (EuclideanSpace ℝ (Fin n)) := Ψ '' (U ∩ V') with hΩdef
  have hΩeq : (Ψ.restr (U ∩ V')).target = Ω :=
    ext_restr_target_eq_image Ψ (hUo.inter hV'open)
      (Set.inter_subset_right.trans hV'sub)
  have hΩopen : IsOpen Ω := by
    rw [← hΩeq]
    exact (Ψ.restr (U ∩ V')).open_target
  have hΩmeas : MeasurableSet Ω := hΩopen.measurableSet
  have hΩH : Ω ⊆ H := by
    have h1 : Ψ '' (U ∩ V') ⊆ Ψ '' (U ∩ V) :=
      Set.image_mono (fun x hx => ⟨hx.1, hV'V hx.2⟩)
    have h2 : Ψ '' (U ∩ V) ⊆ H := by
      rw [hflat, hHdef]
      exact fun y hy => hy.2
    rw [hΩdef]
    exact h1.trans h2
  have hwLp' : MemLp w p (volume.restrict Ω) := by
    rw [← hΩeq]
    exact hwLp
  have hweak' : ∀ i, extHasWeakDerivOn w (g i) Ω i := by
    intro i
    rw [← hΩeq]
    exact hweak i
  have hgLp' : ∀ i, MemLp (g i) p (volume.restrict Ω) := by
    intro i
    rw [← hΩeq]
    exact hgLp i
  have hLIw : LocallyIntegrableOn w Ω := ext_locallyIntegrableOn_of_memLp hwLp' hp1
  have hLIg : ∀ i, LocallyIntegrableOn (g i) Ω :=
    fun i => ext_locallyIntegrableOn_of_memLp (hgLp' i) hp1
  -- ## 4. 目标侧截断 `χ`
  have hSimg : IsCompact (Ψ '' S) :=
    hθc.isCompact.image_of_continuousOn (hΨ.continuousOn.mono (hθV.trans hVsub))
  have hV'imgopen : IsOpen (Ψ '' V') := by
    have h := (Ψ.restr V').open_target
    rwa [ext_restr_target_eq_image Ψ hV'open hV'sub] at h
  obtain ⟨Wχ, -, hSsubW, -, χ, hχ, hχc, hχs, -, -, hχ1⟩ :=
    exists_smoothPartitionOfUnity_compact hV'imgopen hSimg (Set.image_mono hSV')
  -- ## 5. `tsupport χ ∩ H ⊆ Ω`
  have hsupp : tsupport χ ∩ H ⊆ Ω := by
    intro y hy
    obtain ⟨hychi, hyH⟩ := hy
    obtain ⟨x, hxV', rfl⟩ := hχs hychi
    have hxsrc : x ∈ Ψ.source := hV'sub hxV'
    have hxV : x ∈ V := hV'V hxV'
    have hytgt : Ψ x ∈ Ψ.target := Ψ.map_source hxsrc
    -- `y_t (Ψ x) > 0` 与拉平等式给出 `x ∈ U`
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
    rw [hΩdef]
    exact ⟨x, ⟨hxU, hxV'⟩, rfl⟩
  -- ## 6. `Lᵖ` 归属
  obtain ⟨Mχ, hMχ0, hMχ⟩ := ext_exists_abs_bound_of_continuous hχ.continuous hχc
  have hχwΩ : MemLp (fun y => χ y * w y) p (volume.restrict Ω) :=
    ext_memLp_mul_of_abs_le hMχ0 hwLp' hχ.continuous.aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall hMχ)
  have hχgΩ : ∀ i, MemLp (fun y => χ y * g i y) p (volume.restrict Ω) := by
    intro i
    exact ext_memLp_mul_of_abs_le hMχ0 (hgLp' i)
      hχ.continuous.aestronglyMeasurable.restrict (Filter.Eventually.of_forall hMχ)
  have hdχwΩ : ∀ i, MemLp
      (fun y => (fderiv ℝ χ y) (EuclideanSpace.single i 1) * w y) p (volume.restrict Ω) := by
    intro i
    have hdχ : ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun y => (fderiv ℝ χ y) (EuclideanSpace.single i 1)) :=
      ext_contDiff_fderiv_apply hχ _
    obtain ⟨Mdi, hMdi0, hMdi⟩ := ext_exists_abs_bound_of_continuous hdχ.continuous
      (hasCompactSupport_fderiv_apply hχc _)
    exact ext_memLp_mul_of_abs_le hMdi0 hwLp' hdχ.continuous.aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall hMdi)
  have htransfer : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, MemLp f p (volume.restrict Ω) →
      tsupport f ⊆ tsupport χ → MemLp f p (volume.restrict H) := by
    intro f hf hfs
    refine ext_memLp_restrict_of_eq_zero_off hΩmeas hHmeas hΩH ?_ hf
    intro y hy hyΩ
    have hy' : y ∉ tsupport f := fun hc => hyΩ (hsupp ⟨hfs hc, hy⟩)
    exact image_eq_zero_of_notMem_tsupport hy'
  have hχwLp : MemLp (fun y => χ y * w y) p (volume.restrict H) :=
    htransfer _ hχwΩ (ext_tsupport_mul_subset_left (A := w) (ψ := χ))
  have hGLp : ∀ i, MemLp
      (fun y => χ y * g i y + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * w y)
      p (volume.restrict H) := by
    intro i
    have h1 : MemLp (fun y => χ y * g i y) p (volume.restrict H) :=
      htransfer _ (hχgΩ i) (ext_tsupport_mul_subset_left (A := g i) (ψ := χ))
    have h2 : MemLp (fun y => (fderiv ℝ χ y) (EuclideanSpace.single i 1) * w y)
        p (volume.restrict H) :=
      htransfer _ (hdχwΩ i)
        ((ext_tsupport_mul_subset_left (A := w)
            (ψ := fun y => (fderiv ℝ χ y) (EuclideanSpace.single i 1))).trans
          (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)))
    exact h1.add h2
  -- ## 7. 局部弱导数与反射
  have hweaks : ∀ i, extHasWeakDerivOn (fun y => χ y * w y)
      (fun y => χ y * g i y + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * w y) H i :=
    fun i => (hweak' i).mul_local_halfspace hLIw (hLIg i) hχ hsupp
  obtain ⟨vext, hvext, hvexteq⟩ :=
    ext_exists_halfspaceOn_reflection_memWkp (n := n) hp1 hχwLp hGLp hweaks
  -- ## 8. 取值
  refine ⟨vext, hvext, ?_⟩
  intro x hxS hxU
  have hxV' : x ∈ V' := hSV' hxS
  have hxV : x ∈ V := hV'V hxV'
  have hxsrc : x ∈ Ψ.source := hV'sub hxV'
  have hxT : Ψ x ∈ Ψ.target := Ψ.map_source hxsrc
  have hxH : Ψ x ∈ H := by
    have h1 : Ψ x ∈ {y | y ∈ Ψ.target ∧ 0 < y (lastCoord (n := n))} := by
      rw [← hflat]
      exact ⟨x, ⟨hxU, hxV⟩, rfl⟩
    exact h1.2
  have hχ1' : χ (Ψ x) = 1 := hχ1 (Ψ x) (hSsubW ⟨x, hxS, rfl⟩)
  calc vext (Ψ x) = χ (Ψ x) * w (Ψ x) := by simpa using hvexteq hxH
    _ = 1 * w (Ψ x) := by rw [hχ1']
    _ = w (Ψ x) := one_mul _
    _ = u (Ψ.symm (Ψ x)) := by rw [hw]
    _ = u x := by rw [OpenPartialHomeomorph.left_inv Ψ hxsrc]

/-! ## 4. 拼接：`k = 1` 扩张定理的存在性形式 -/

set_option maxHeartbeats 4000000 in
/-- **Evans §5.4 扩张定理**（`k = 1`、存在性形式，无范数估计）。

设 `U ⊆ ℝⁿ` 是有界开集、`∂U` 为 `C¹`、`1 ≤ p < ∞`、`u ∈ W^{1,p}(U)`，
则存在 `ũ ∈ W^{1,p}(ℝⁿ)` 使 `ũ = u` 于 `U`。

`TODO(statement fixed): 限 k=1 与存在性形式`：`Extension.extension_exists` 的本体陈述
还要求任意 `k` 与 `wkpNormReal` 范数估计（`k ≥ 2` 需 `C^k` 微分同胚下的链式法则，
本库只到 `k = 1`），本定理只覆盖 `k = 1` 的存在性形式，但已足够解锁
`CbarDensity.cbApprox_of_isC1Boundary`、`Trace` 与 `Hardy` 的球上一般版本。

## 证明

取拉平覆盖 `{V i}`（`frontier U ⊆ ⋃ V i`，`Ψ i '' (U ∩ V i) = target ∩ {0 < y_t}`）
与从属于 `{U} ∪ {V i}` 的单位分解 `{θ k}`（覆盖紧集 `closure U`），令

`ũ := ∑ k, P k`，其中 `P k = θ k · u`（`tsupport (θ k) ⊆ U`，内部片，
`ext_memWkpOn_truncation`）；若 `tsupport (θ k) ⊆ V i`（边界片），则
`P k = θ k · (vext k ∘ Ψ i)`，`vext k` 由 `ext_exists_chart_piece` 给出。
边界片属于 `W^{1,p}(ℝⁿ)` 由 `ext_memWkpOn_comp_restr` 保证；
逐点 `∑ k, P k x = (∑ k, θ k x) · u x = u x`（`x ∈ U ⊆ closure U`）。 -/
theorem extension_exists [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hC1 : IsC1Boundary U) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 U u) :
    ∃ ũ : EuclideanSpace ℝ (Fin n) → ℝ, MemWkpOn p 1 Set.univ ũ ∧ Set.EqOn ũ u U := by
  classical
  -- ## 1. 拉平覆盖
  obtain ⟨m, Ψ, V, hVo, hcov, hVsub, hΨcd, hΨscd, hflat⟩ :=
    ext_exists_boundaryFlatteningCover_data (n := n) hUo hUb hC1
  -- ## 2. 用 `{U} ∪ {V i}` 覆盖 `closure U`
  have hKcpt : IsCompact (closure U) := hUb.isCompact_closure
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
  -- ## 3. 每片都延拓到 `W^{1,p}(ℝⁿ)`
  have hpiece : ∀ k : Fin N, ∃ P : EuclideanSpace ℝ (Fin n) → ℝ,
      MemWkpOn p 1 Set.univ P ∧ ∀ x ∈ U, P x = θ k x * u x := by
    intro k
    cases hjk : j k with
    | none =>
        -- 内部片：`tsupport (θ k) ⊆ U`
        have hθU : tsupport (θ k) ⊆ U := by
          have h := hθs k
          rw [hjk] at h
          simpa using h
        exact ⟨fun x => θ k x * u x,
          ext_memWkpOn_truncation (n := n) hp1 hUo hu (hθcd k) (hθc k) hθU,
          fun x _ => rfl⟩
    | some i =>
        -- 边界片：沿拉平卡 `Ψ i` 反射
        have hθV : tsupport (θ k) ⊆ V i := by
          have h := hθs k
          rw [hjk] at h
          simpa using h
        obtain ⟨vext, hvext, hvexteq⟩ :=
          ext_exists_chart_piece (n := n) hp1 hp hUo hu (Ψ i) (hVo i) (hVsub i)
            (hΨcd i) (hΨscd i) (hflat i) (hθc k) hθV
        -- 拉回片用的小开集 `Vk ⊂⊂ V i`
        obtain ⟨ε, hε0, hε⟩ :=
          (hθc k).isCompact.exists_cthickening_subset_open (hVo i) hθV
        set Vk : Set (EuclideanSpace ℝ (Fin n)) :=
          Metric.thickening ε (tsupport (θ k)) with hVkdef
        have hVkopen : IsOpen Vk := Metric.isOpen_thickening
        have hVksub : Vk ⊆ (Ψ i).source :=
          (Metric.thickening_subset_cthickening ε _).trans (hε.trans (hVsub i))
        have hcthick : IsCompact (Metric.cthickening ε (tsupport (θ k))) :=
          (hθc k).isCompact.cthickening
        have hclsub : closure Vk ⊆ Metric.cthickening ε (tsupport (θ k)) :=
          Metric.closure_thickening_subset_cthickening ε _
        have hKcpt' : IsCompact (closure Vk) :=
          hcthick.of_isClosed_subset isClosed_closure hclsub
        have hθVk : tsupport (θ k) ⊆ Vk := Metric.self_subset_thickening hε0 _
        refine ⟨fun x => θ k x * vext (Ψ i x), ?_, ?_⟩
        · exact ext_memWkpOn_comp_restr (n := n) hp1 hp hvext (Ψ i) hVkopen hVksub
            (hΨcd i) (hΨscd i) (K := closure Vk) hKcpt' subset_closure
            (hclsub.trans (hε.trans (hVsub i))) (hθcd k) (hθc k) hθVk
        · intro x hxU
          by_cases hx : θ k x = 0
          · show θ k x * vext (Ψ i x) = θ k x * u x
            rw [hx]
            ring
          · have hxs : x ∈ tsupport (θ k) :=
              subset_tsupport (θ k) (by rw [Function.mem_support]; exact hx)
            show θ k x * vext (Ψ i x) = θ k x * u x
            rw [hvexteq x hxs hxU]
  choose P hP hPeq using hpiece
  -- ## 4. 求和
  refine ⟨fun x => ∑ k, P k x, ?_, ?_⟩
  · have h := ext_memWkpOn_sum (p := p) (k := 1) (Ω := Set.univ) (Finset.univ : Finset (Fin N))
      P (fun k _ => hP k)
    simpa using h
  · intro x hxU
    calc ∑ k, P k x = ∑ k, θ k x * u x := Finset.sum_congr rfl (fun k _ => hPeq k x hxU)
      _ = (∑ k, θ k x) * u x := (Finset.sum_mul ..).symm
      _ = 1 * u x := by rw [hθsum x (subset_closure hxU)]
      _ = u x := one_mul _

end LeanProject.PDE
