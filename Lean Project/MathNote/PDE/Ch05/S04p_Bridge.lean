import MathNote.PDE.Ch05.S04o_Cycle
import MathNote.PDE.Extension.GraphFlatten
import MathNote.PDE.Approximation.CbarDensity

/-!
# 第 5 章 §4 反向边界编码桥：`IsC1Boundary → traceIsC1Boundary`

对应 LaTeX：`contents/Chapter-05/section-04.tex`，`theorem:ch05-扩张定理` 的前置基础设施
（**不是**笔记里的定理，而是两种「`∂U` 为 `C¹`」编码之间的桥）。

## 背景

库里有两套边界正则性编码：

* `Extension.IsCkBoundary U k`（`Extension/Extension.lean:86`）：逐点给**抽象** `C^k`
  拉平微分同胚 `Ψ`（`Ψ '' (U ∩ V) = {y ∈ target | 0 < y_t}`）；
* `Trace.traceIsC1Boundary U`（`Trace/TraceBase.lean:48`）：逐点给**显式图形表示**
  （正交线性 `e`、半径 `r`、只沿切向变化的 `C¹` 函数 `f`，`e '' (U ∩ ball x r) = {f < y_i} ∩ ball (e x) r`）。

库中只有 `traceIsC1Boundary.to_isC1Boundary`（正向）。本文件补上**反向**：
由抽象拉平卡造出图形表示，路线是

`ψ := Ψ_t`（`∇ψ ≠ 0`、`ψ x = 0`）→ Riesz 向量 `w` → 正交 `Q`（`Q w = ‖w‖ e_t`）→
对 `F (y,s) = ψ (Q⁻¹ (P y + s e_t))` 用隐函数定理（`ContDiffAt.implicitFunction`）得
`C¹` 图像 `s = Γ y` → 用光滑截断把 `Γ` 整体化成 `C¹` 的 `f` → 用截面严格单调性定出
`U` 的侧（`f < y_t`）。

## 内容

* `bridgeNormalVec` / `bridgeProj`：法向基向量 `e_t` 与切向投影 `y ↦ y - y_t e_t`；
* `exists_isometry_map_to_normal`：把非零向量转到 `‖w‖ e_t` 的正交变换；
* `bridge_chart_mem_iff` / `bridge_psi_data`：从拉平卡抽出 `ψ = Ψ_t` 的 `C¹` 性、
  `ψ x = 0`、`DΨ x` 可逆（从而 `dψ x ≠ 0`）；
* `bridge_slice_mono`：`C¹` 函数在法向切片上的严格单调性（隐函数定理给出图像后定侧用）；
* `bridge_local_graph`：局部图像表示（线性等距 `Q`、整体 `C¹` 且切向不变的 `f`）；
* **`isC1Boundary_to_traceIsC1Boundary`**：`IsC1Boundary U → traceIsC1Boundary U`（反向桥）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- 法向基向量 e_t（	 = lastCoord）。 -/
noncomputable def bridgeNormalVec [NeZero n] : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single (lastCoord (n := n)) 1

/-- 切向投影 y ↦ y - y_t e_t。 -/
noncomputable def bridgeProj [NeZero n] (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  y - y (lastCoord (n := n)) • bridgeNormalVec (n := n)

theorem bridgeNormalVec_ofLp_apply [NeZero n] (i : Fin n) :
    (bridgeNormalVec (n := n)).ofLp i = if i = lastCoord (n := n) then (1:ℝ) else 0 := by
  show (EuclideanSpace.single (lastCoord (n := n)) (1:ℝ)).ofLp i = _
  exact PiLp.single_apply (p := 2) (𝕜 := ℝ) (i := lastCoord (n := n)) (a := (1:ℝ)) (j := i)

/-- 切向投影的坐标公式。 -/
theorem bridgeProj_apply [NeZero n] (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (bridgeProj (n := n) y).ofLp i
      = y.ofLp i - y.ofLp (lastCoord (n := n)) * (if i = lastCoord (n := n) then (1:ℝ) else 0) := by
  simp only [bridgeProj, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, bridgeNormalVec_ofLp_apply]

theorem bridgeProj_add_normal [NeZero n] (y : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    bridgeProj (n := n) (y + c • bridgeNormalVec (n := n)) = bridgeProj (n := n) y := by
  refine PiLp.ext (fun i => ?_)
  rw [bridgeProj_apply, bridgeProj_apply]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    bridgeNormalVec_ofLp_apply]
  by_cases hi : i = lastCoord (n := n) <;> simp [hi]

theorem bridgeProj_idem [NeZero n] (y : EuclideanSpace ℝ (Fin n)) :
    bridgeProj (n := n) (bridgeProj (n := n) y) = bridgeProj (n := n) y := by
  refine PiLp.ext (fun i => ?_)
  rw [bridgeProj_apply, bridgeProj_apply, bridgeProj_apply]
  have h : y.ofLp (lastCoord (n := n))
      - y.ofLp (lastCoord (n := n))
        * (if lastCoord (n := n) = lastCoord (n := n) then (1:ℝ) else 0) = 0 := by
    simp
  rw [h, zero_mul, sub_zero]

/-- **关键旋转**：把非零向量 w 转到 ‖w‖ • e_t 的正交变换。 -/
theorem exists_isometry_map_to_normal [NeZero n] (w : EuclideanSpace ℝ (Fin n)) (hw : w ≠ 0) :
    ∃ Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      Q w = ‖w‖ • bridgeNormalVec (n := n) ∧
      Q.symm (bridgeNormalVec (n := n)) = ‖w‖⁻¹ • w := by
  classical
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  set u : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w with hu
  have hwu : w = ‖w‖ • u := by rw [hu, smul_smul, mul_inv_cancel₀ hwn, one_smul]
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn]
  set v : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j => if j = lastCoord (n := n) then u else 0 with hv
  have horth : Orthonormal ℝ ((({lastCoord (n := n)} : Set (Fin n))).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    have hit : ((i : Fin n)) = lastCoord (n := n) := Set.mem_singleton_iff.mp i.2
    simp [Set.domRestrict, hv, hit, inner_self_eq_norm_sq_to_K, hu1]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin n)) (ι := Fin n) (v := v)
    (s := ({lastCoord (n := n)} : Set (Fin n))) (by simp) horth
  have hbt : b (lastCoord (n := n)) = u := by
    have h1 : b (lastCoord (n := n)) = v (lastCoord (n := n)) :=
      hb _ (Set.mem_singleton _)
    rw [h1, hv]
    simp
  have horthb : ∀ i j : Fin n, inner ℝ (b i) (b j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have hsingle : b.repr u = bridgeNormalVec (n := n) := by
    refine PiLp.ext (fun i => ?_)
    rw [OrthonormalBasis.repr_apply_apply, ← hbt, horthb i (lastCoord (n := n))]
    show (if i = lastCoord (n := n) then (1:ℝ) else 0)
      = (EuclideanSpace.single (lastCoord (n := n)) (1:ℝ)).ofLp i
    exact (PiLp.single_apply (p := 2) (𝕜 := ℝ) (i := lastCoord (n := n)) (a := (1:ℝ))
      (j := i)).symm
  refine ⟨b.repr, ?_, ?_⟩
  · conv_lhs => rw [hwu]
    rw [map_smul, hsingle]
  · rw [← hsingle, LinearIsometryEquiv.symm_apply_apply]


/-! ## 2. 从抽象拉平卡抽出边界函数 ψ = Ψ_t -/

/-- 拉平卡在 V 上的「内部/外部」刻画。 -/
theorem bridge_chart_mem_iff [NeZero n] {V : Set (EuclideanSpace ℝ (Fin n))}
    {Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (hVsub : V ⊆ Ψ.source)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (himg : Ψ '' (U ∩ V) = {y : EuclideanSpace ℝ (Fin n) |
      y ∈ Ψ.target ∧ 0 < y (lastCoord (n := n))})
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ V) :
    (z ∈ U ↔ 0 < (Ψ z) (lastCoord (n := n))) := by
  constructor
  · intro hzU
    have hmem : Ψ z ∈ Ψ '' (U ∩ V) := ⟨z, ⟨hzU, hz⟩, rfl⟩
    rw [himg] at hmem
    exact hmem.2
  · intro hpos
    have htgt : Ψ z ∈ Ψ.target := Ψ.map_source (hVsub hz)
    have hmem : Ψ z ∈ Ψ '' (U ∩ V) := by
      rw [himg]
      exact ⟨htgt, hpos⟩
    obtain ⟨w, hw, hwe⟩ := hmem
    have hwz : w = z := Ψ.injOn (hVsub hw.2) (hVsub hz) hwe
    rw [← hwz]
    exact hw.1

/-- **边界函数 ψ = Ψ_t 在边界点处的事实**：C¹、取零、DΨ x 可逆
（从而 dψ x ≠ 0）。 -/
theorem bridge_psi_data [NeZero n] {V : Set (EuclideanSpace ℝ (Fin n))}
    {Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (hVo : IsOpen V) {x : EuclideanSpace ℝ (Fin n)} (hxV : x ∈ V) (hVsub : V ⊆ Ψ.source)
    (hΨcd : ContDiffOn ℝ (1 : ℕ∞) (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      Ψ.source)
    (hΨsymmcd : ContDiffOn ℝ (1 : ℕ∞)
      (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) Ψ.target)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (himg : Ψ '' (U ∩ V) = {y : EuclideanSpace ℝ (Fin n) |
      y ∈ Ψ.target ∧ 0 < y (lastCoord (n := n))})
    (hx : x ∈ frontier U) :
    ContDiffAt ℝ (1 : ℕ∞) (fun z => (Ψ z) (lastCoord (n := n))) x ∧
    (Ψ x) (lastCoord (n := n)) = 0 ∧
    Function.Bijective (fderiv ℝ (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) ∧
    fderiv ℝ (fun z => (Ψ z) (lastCoord (n := n))) x ≠ 0 := by
  classical
  let p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (lastCoord (n := n))
  have hp_apply : ∀ y : EuclideanSpace ℝ (Fin n), p y = y (lastCoord (n := n)) := by
    intro y
    exact PiLp.proj_apply (p := 2) (β := fun _ : Fin n => ℝ) (i := lastCoord (n := n)) (x := y)
  have hfun_eq : (fun z : EuclideanSpace ℝ (Fin n) => (Ψ z) (lastCoord (n := n)))
      = fun z => p (Ψ z) := by
    funext z
    exact (hp_apply (Ψ z)).symm
  have hxsrc : x ∈ Ψ.source := hVsub hxV
  have hxtgt : Ψ x ∈ Ψ.target := Ψ.map_source hxsrc
  have hcont : ContinuousAt (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x :=
    hΨcd.continuousOn.continuousAt (Ψ.open_source.mem_nhds hxsrc)
  have hxcl : x ∈ closure U ∩ closure Uᶜ := by
    rw [← frontier_eq_closure_inter_closure]
    exact hx
  have hclU : x ∈ closure (U ∩ V) := IsOpen.closure_inter hVo ⟨hxcl.1, hxV⟩
  have hclUc : x ∈ closure (Uᶜ ∩ V) := IsOpen.closure_inter hVo ⟨hxcl.2, hxV⟩
  have hclimm : ∀ (s : Set (EuclideanSpace ℝ (Fin n))), x ∈ closure s →
      Ψ x ∈ closure (Ψ '' s) := by
    intro s hs
    have hs' := mem_closure_iff_nhds.mp hs
    rw [mem_closure_iff]
    intro o ho hxo
    have hpre : (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹' o ∈ 𝓝 x :=
      hcont.preimage_mem_nhds (ho.mem_nhds hxo)
    obtain ⟨z, hzo, hzs⟩ := hs' _ hpre
    exact ⟨Ψ z, hzo, z, hzs, rfl⟩
  have hle : 0 ≤ p (Ψ x) := by
    have himgcl : Ψ x ∈ closure (Ψ '' (U ∩ V)) := hclimm _ hclU
    have hsub : Ψ '' (U ∩ V) ⊆ {y : EuclideanSpace ℝ (Fin n) | 0 ≤ p y} := by
      rintro y ⟨z, hz, rfl⟩
      have h3 : Ψ z ∈ Ψ '' (U ∩ V) := ⟨z, hz, rfl⟩
      rw [himg] at h3
      show 0 ≤ p (Ψ z)
      rw [hp_apply]
      exact le_of_lt h3.2
    exact closure_minimal hsub (isClosed_le continuous_const p.continuous) himgcl
  have hge : p (Ψ x) ≤ 0 := by
    have himgcl : Ψ x ∈ closure (Ψ '' (Uᶜ ∩ V)) := hclimm _ hclUc
    have hsub : Ψ '' (Uᶜ ∩ V) ⊆ {y : EuclideanSpace ℝ (Fin n) | p y ≤ 0} := by
      rintro y ⟨z, hz, rfl⟩
      have h4 : ¬ (0 < (Ψ z) (lastCoord (n := n))) := by
        intro hpos
        have hmem : Ψ z ∈ Ψ '' (U ∩ V) := by
          rw [himg]
          exact ⟨Ψ.map_source (hVsub hz.2), hpos⟩
        obtain ⟨w, hw, hwe⟩ := hmem
        have hwz : w = z := Ψ.injOn (hVsub hw.2) (hVsub hz.2) hwe
        rw [hwz] at hw
        exact hz.1 hw.1
      show p (Ψ z) ≤ 0
      rw [hp_apply]
      exact not_lt.mp h4
    exact closure_minimal hsub (isClosed_le p.continuous continuous_const) himgcl
  have hψx : p (Ψ x) = 0 := le_antisymm hge hle
  have hΨat : ContDiffAt ℝ (1 : ℕ∞) (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x :=
    hΨcd.contDiffAt (Ψ.open_source.mem_nhds hxsrc)
  have hψcd : ContDiffAt ℝ (1 : ℕ∞) (fun z => p (Ψ z)) x :=
    (ContinuousLinearMap.contDiff p).contDiffAt.comp x hΨat
  have hΨsymmAt : ContDiffAt ℝ (1 : ℕ∞)
      (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Ψ x) :=
    hΨsymmcd.contDiffAt (Ψ.open_target.mem_nhds hxtgt)
  have h1 : HasFDerivAt (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (fderiv ℝ (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Ψ x))
      (Ψ x) := (hΨsymmAt.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (fderiv ℝ (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) x :=
    (hΨat.differentiableAt (by simp)).hasFDerivAt
  have h2x : HasFDerivAt (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (fderiv ℝ (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)
      ((Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Ψ x)) := by
    rwa [Ψ.left_inv hxsrc]
  have hleft : (fderiv ℝ (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Ψ x)).comp
      (fderiv ℝ (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)
      = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    have hcomp := h1.comp x h2
    have heq : (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        ∘ (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᶠ[𝓝 x] id := by
      filter_upwards [Ψ.open_source.mem_nhds hxsrc] with y hy
      exact Ψ.left_inv hy
    exact (hcomp.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id x)
  have hright : (fderiv ℝ (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x).comp
      (fderiv ℝ (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Ψ x))
      = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    have hcomp := h2x.comp (Ψ x) h1
    have heq : (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        ∘ (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᶠ[𝓝 (Ψ x)] id := by
      filter_upwards [Ψ.open_target.mem_nhds hxtgt] with y hy
      exact Ψ.right_inv hy
    exact (hcomp.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id (Ψ x))
  have hbij : Function.Bijective
      (fderiv ℝ (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have ha : (fderiv ℝ (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Ψ x))
          (fderiv ℝ (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x a) = a := by
        have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L a) hleft
        simpa using this
      have hb : (fderiv ℝ (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Ψ x))
          (fderiv ℝ (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x b) = b := by
        have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L b) hleft
        simpa using this
      rw [← ha, ← hb, hab]
    · intro b
      refine ⟨(fderiv ℝ (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Ψ x)) b, ?_⟩
      have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L b) hright
      simpa using this
  have hψne : fderiv ℝ (fun z => p (Ψ z)) x ≠ 0 := by
    intro hzero
    have hcomp : HasFDerivAt (fun z => p (Ψ z))
        (p.comp (fderiv ℝ (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)) x :=
      (ContinuousLinearMap.hasFDerivAt p).comp x h2
    have hderiv : p.comp (fderiv ℝ (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)
        = fderiv ℝ (fun z => p (Ψ z)) x :=
      hcomp.unique (hψcd.differentiableAt (by simp)).hasFDerivAt
    rw [← hderiv] at hzero
    obtain ⟨v, hv⟩ := hbij.2 (EuclideanSpace.single (lastCoord (n := n)) (1 : ℝ))
    have hv0 : p ((fderiv ℝ (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) v) = 0 := by
      have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) hzero
      simpa using this
    rw [hv, hp_apply] at hv0
    simp at hv0
  refine ⟨?_, ?_, hbij, ?_⟩
  · rw [hfun_eq]; exact hψcd
  · exact (hp_apply (Ψ x)).symm.trans hψx
  · rw [hfun_eq]; exact hψne

/-! ## 3. 隐函数定理：把 ∂U 写成图像的局部形式 -/

theorem bridgeProj_add_normal_self [NeZero n] (y : EuclideanSpace ℝ (Fin n)) :
    bridgeProj (n := n) y + y (lastCoord (n := n)) • bridgeNormalVec (n := n) = y := by
  simp only [bridgeProj]
  abel

/-- 坐标的绝对值不超过范数。 -/
theorem bridge_abs_apply_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ ‖x‖ := by
  have h1 : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun j _ => sq_nonneg (x j))
      (Finset.mem_univ i)
  calc |x i| = Real.sqrt ((x i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = ‖x‖ := Real.sqrt_sq (norm_nonneg x)

/-- **切片的严格单调性**：F 在 u 处 C¹ 且法向导数 c > 0 时，存在 δ > 0，
使每个 y（‖y - u.1‖ < δ）的截面 τ ↦ F (y, τ) 在 Icc (u.2 - δ) (u.2 + δ) 上严格增。 -/
theorem bridge_slice_mono [NeZero n]
    {F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ} {c : ℝ} (hc : 0 < c)
    (hFcd : ContDiffAt ℝ (1 : ℕ∞) F u)
    (hFd : (fderiv ℝ F u) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) = c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : EuclideanSpace ℝ (Fin n), ‖y - u.1‖ < δ →
      StrictMonoOn (fun τ : ℝ => F (y, τ)) (Set.Icc (u.2 - δ) (u.2 + δ)) := by
  classical
  obtain ⟨s, hs, hson⟩ := hFcd.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨δs, hδs, hball⟩ := Metric.mem_nhds_iff.mp hs
  have hso : IsOpen (Metric.ball u δs) := Metric.isOpen_ball
  have hson' : ContDiffOn ℝ (1 : ℕ∞) F (Metric.ball u δs) := hson.mono hball
  have hderivcont : ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ => (fderiv ℝ F z) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)))
      (Metric.ball u δs) := by
    have h1 := hson'.continuousOn_fderiv_of_isOpen hso le_rfl
    exact h1.clm_apply continuousOn_const
  have hderivAt : ContinuousAt
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ => (fderiv ℝ F z) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))) u :=
    hderivcont.continuousAt (Metric.ball_mem_nhds u hδs)
  have hgt : ∀ᶠ z in 𝓝 u, c / 2 < (fderiv ℝ F z) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by
    have hopen : IsOpen {t : ℝ | c / 2 < t} := isOpen_lt continuous_const continuous_id
    refine hderivAt.preimage_mem_nhds (hopen.mem_nhds ?_)
    show c / 2 < (fderiv ℝ F u) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))
    rw [hFd]; linarith
  obtain ⟨δ1, hδ1, hball1⟩ := Metric.mem_nhds_iff.mp hgt
  refine ⟨min δ1 δs / 2, by positivity, ?_⟩
  intro y hy
  have hy1 : ‖y - u.1‖ < min δ1 δs := lt_of_lt_of_le hy (by
    have : 0 < min δ1 δs := lt_min hδ1 hδs
    linarith)
  have hmem : ∀ τ ∈ Set.Icc (u.2 - min δ1 δs / 2) (u.2 + min δ1 δs / 2),
      ((y, τ) : EuclideanSpace ℝ (Fin n) × ℝ) ∈ Metric.ball u (min δ1 δs) := by
    intro τ hτ
    rw [Metric.mem_ball, Prod.dist_eq]
    have h2 : dist τ u.2 ≤ min δ1 δs / 2 := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    exact max_lt hy1 (lt_of_le_of_lt h2 (by linarith [lt_min hδ1 hδs]))
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · have hcontF : ContinuousOn F (Metric.ball u (min δ1 δs)) :=
      (hson'.mono (Metric.ball_subset_ball (min_le_right _ _))).continuousOn
    exact hcontF.comp (by fun_prop) (fun τ hτ => hmem τ hτ)
  · intro τ hτ
    rw [interior_Icc] at hτ
    have hmem' : ((y, τ) : EuclideanSpace ℝ (Fin n) × ℝ) ∈ Metric.ball u (min δ1 δs) :=
      hmem τ (Set.Ioo_subset_Icc_self hτ)
    have hin : HasDerivAt (fun τ : ℝ => ((y, τ) : EuclideanSpace ℝ (Fin n) × ℝ))
        ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) τ :=
      (hasDerivAt_const τ y).prodMk (hasDerivAt_id τ)
    have hout : HasFDerivAt F (fderiv ℝ F (y, τ)) (y, τ) :=
      ((hson'.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (min_le_right _ _) hmem'))).differentiableAt (by simp)).hasFDerivAt
    have hderiv : deriv (fun τ : ℝ => F (y, τ)) τ
        = (fderiv ℝ F (y, τ)) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) :=
      (hout.comp_hasDerivAt τ hin).deriv
    rw [hderiv]
    have hthis : c / 2 < (fderiv ℝ F (y, τ)) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) :=
      hball1 (Metric.ball_subset_ball (min_le_left _ _) hmem')
    linarith

/-- **局部图像表示**：由 ψ（边界函数）在 x 处的 C¹ 性与非零导数，得到
线性等距 Q、整体 C¹ 且切向不变的 、以及球 all x ρ，使
 ∈ U ↔ f (Q v) < (Q v)_t。 -/
theorem bridge_local_graph [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V)
    {x : EuclideanSpace ℝ (Fin n)} (hxV : x ∈ V)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hchart : ∀ z ∈ V, (z ∈ U ↔ 0 < ψ z))
    (hψcd : ContDiffAt ℝ (1 : ℕ∞) ψ x) (hψx : ψ x = 0)
    (hψne : fderiv ℝ ψ x ≠ 0) :
    ∃ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (f : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ),
      0 < ρ ∧ ContDiff ℝ (1 : ℕ∞) f ∧
      (∀ (y : EuclideanSpace ℝ (Fin n)) (c : ℝ),
        f (y + c • bridgeNormalVec (n := n)) = f y) ∧
      (∀ v ∈ Metric.ball x ρ, (v ∈ U ↔ f (Q v) < (Q v) (lastCoord (n := n)))) := by
  classical
  -- 1. Riesz 向量 w
  set w : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ ψ x) with hw
  have hwinner : ∀ v : EuclideanSpace ℝ (Fin n), fderiv ℝ ψ x v = inner ℝ w v := by
    intro v
    rw [hw]
    exact (InnerProductSpace.toDual_symm_apply (x := v) (y := fderiv ℝ ψ x)).symm
  have hwne : w ≠ 0 := by
    intro h
    apply hψne
    have h0 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) w = 0 := by rw [h]; simp
    rwa [hw, LinearIsometryEquiv.apply_symm_apply] at h0
  obtain ⟨Q, hQw, hQe⟩ := exists_isometry_map_to_normal (n := n) w hwne
  have hQderiv : fderiv ℝ ψ x (Q.symm (bridgeNormalVec (n := n))) = ‖w‖ := by
    rw [hwinner, hQe, inner_smul_right, inner_self_eq_norm_sq_to_K]
    have hwn : (‖w‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hwne
    field_simp
    norm_num
  -- 2. 线性映射 Φ 与 F = ψ ∘ Φ
  set p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (lastCoord (n := n)) with hp
  have hp_apply : ∀ y : EuclideanSpace ℝ (Fin n), p y = y (lastCoord (n := n)) := by
    intro y
    exact PiLp.proj_apply (p := 2) (β := fun _ : Fin n => ℝ) (i := lastCoord (n := n)) (x := y)
  set Pclm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
      - p.smulRight (bridgeNormalVec (n := n)) with hPclm
  have hPclm_apply : ∀ y : EuclideanSpace ℝ (Fin n), Pclm y = bridgeProj (n := n) y := by
    intro y
    simp [hPclm, bridgeProj, hp_apply]
  have hPclm_add : ∀ (y : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      Pclm (y + c • bridgeNormalVec (n := n)) = Pclm y := by
    intro y c
    rw [hPclm_apply, hPclm_apply]
    exact bridgeProj_add_normal y c
  set Φ : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Q.symm : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)).toContinuousLinearMap.comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
      + ContinuousLinearMap.smulRight
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ - p.comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
          (Q.symm (bridgeNormalVec (n := n))) with hΦ
  have hΦapply : ∀ y : EuclideanSpace ℝ (Fin n) × ℝ,
      Φ y = Q.symm y.1 + (y.2 - y.1 (lastCoord (n := n))) • Q.symm (bridgeNormalVec (n := n)) := by
    intro y
    simp [hΦ, hp_apply]
  set F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun y => ψ (Φ y) with hF
  set u : EuclideanSpace ℝ (Fin n) × ℝ :=
    (bridgeProj (n := n) (Q x), (Q x) (lastCoord (n := n))) with hu
  have hΦu : Φ u = x := by
    rw [hΦapply]
    have h1 : (bridgeProj (n := n) (Q x)) (lastCoord (n := n)) = 0 := by
      simp [bridgeProj, bridgeNormalVec]
    rw [h1, sub_zero]
    have h2 : bridgeProj (n := n) (Q x) + (Q x) (lastCoord (n := n)) • bridgeNormalVec (n := n) = Q x :=
      bridgeProj_add_normal_self (Q x)
    have := congrArg (Q.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) h2
    simpa using this
  have hFcd : ContDiffAt ℝ (1 : ℕ∞) F u := by
    have h1 : ContDiffAt ℝ (1 : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) × ℝ => Φ y) u :=
      (ContinuousLinearMap.contDiff Φ).contDiffAt
    have h2 : ContDiffAt ℝ (1 : ℕ∞) ψ (Φ u) := by rw [hΦu]; exact hψcd
    exact h2.comp u h1
  have hFu : F u = 0 := by
    simp only [hF, hΦu, hψx]
  have hψat : HasFDerivAt ψ (fderiv ℝ ψ x) (Φ u) := by
    rw [hΦu]
    exact (hψcd.differentiableAt (by simp)).hasFDerivAt
  have hFderiv_u : fderiv ℝ F u = (fderiv ℝ ψ x).comp Φ := by
    have h1 : HasFDerivAt F ((fderiv ℝ ψ x).comp Φ) u :=
      hψat.comp u (ContinuousLinearMap.hasFDerivAt Φ)
    exact (h1.unique (hFcd.differentiableAt (by simp)).hasFDerivAt).symm
  have hFu1 : (fderiv ℝ F u) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) = ‖w‖ := by
    rw [hFderiv_u]
    simp only [ContinuousLinearMap.comp_apply]
    have h1 : Φ ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))
        = Q.symm (bridgeNormalVec (n := n)) := by
      rw [hΦapply]
      simp
    rw [h1, hQderiv]
  have hFs : (fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ).IsInvertible := by
    have hc : (0 : ℝ) < ‖w‖ := norm_pos_iff.mpr hwne
    set L : ℝ →L[ℝ] ℝ := fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ
      with hL
    have hL1 : L 1 = ‖w‖ := by
      simp only [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
      convert hFu1 using 2
    have hLmul : ∀ s : ℝ, L s = s * ‖w‖ := by
      intro s
      calc L s = L (s • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
        _ = s • L 1 := by rw [map_smul]
        _ = s * ‖w‖ := by rw [hL1, smul_eq_mul]
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (‖w‖)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · ext
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, hLmul]
      field_simp
    · ext
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, hLmul]
      field_simp
  -- 3. 隐函数 Γ
  have hpn : ((1 : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨Γ, hΓcd, hΓu, hΓev⟩ : ∃ Γ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffAt ℝ (1 : ℕ∞) Γ u.1 ∧ Γ u.1 = u.2 ∧
      (∀ᶠ v in 𝓝 u, F v = F u ↔ Γ v.1 = v.2) :=
    ⟨hFcd.implicitFunction hpn hFs, hFcd.contDiffAt_implicitFunction hpn hFs,
      hFcd.implicitFunction_apply_self hpn hFs,
      hFcd.eventually_apply_eq_iff_implicitFunction hpn hFs⟩
  have hΓu' : Γ u.1 = u.2 := hΓu
  have hΓcont : Tendsto Γ (𝓝 u.1) (𝓝 u.2) := by
    have h : Tendsto Γ (𝓝 u.1) (𝓝 (Γ u.1)) := hΓcd.continuousAt
    rwa [hΓu'] at h
  -- 4. Γ 的 C¹ 邻域
  obtain ⟨sΓ, hsΓmem, hΓon⟩ := hΓcd.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨ρΓ, hρΓ, hballΓ⟩ := Metric.mem_nhds_iff.mp hsΓmem
  have hsΓo : IsOpen (Metric.ball u.1 ρΓ) := Metric.isOpen_ball
  have hΓon' : ContDiffOn ℝ (1 : ℕ∞) Γ (Metric.ball u.1 ρΓ) := hΓon.mono hballΓ
  -- 5. 光滑截断 χ（在 u.1 附近为 1，支集落在 Γ 的 C¹ 邻域内）
  obtain ⟨Vχ, hVχo, hKχV, hVχU, χ, hχcd, hχc, hχts, hχ0, hχ1, hχone⟩ :=
    exists_smoothPartitionOfUnity_compact (n := n) (U := Metric.ball u.1 (ρΓ / 4))
      Metric.isOpen_ball (K := Metric.closedBall u.1 (ρΓ / 8))
      (isCompact_closedBall _ _) (Metric.closedBall_subset_ball (by linarith))
  have hts_sub : tsupport χ ⊆ Metric.ball u.1 ρΓ := hχts.trans (Metric.ball_subset_ball (by linarith))
  -- 6. 整体 
  set f : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y => χ (Pclm y) * Γ (Pclm y) with hf
  have hfinv : ∀ (y : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      f (y + c • bridgeNormalVec (n := n)) = f y := by
    intro y c
    simp only [hf, hPclm_add]
  have hf_eq : ∀ y : EuclideanSpace ℝ (Fin n),
      Pclm y ∈ Metric.closedBall u.1 (ρΓ / 8) → f y = Γ (Pclm y) := by
    intro y hy
    have h1 : χ (Pclm y) = 1 := hχone _ (hKχV hy)
    simp [hf, h1]
  have hfcd : ContDiff ℝ (1 : ℕ∞) f := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : Pclm y ∈ Metric.ball u.1 ρΓ
    · have hopen : IsOpen (Pclm ⁻¹' Metric.ball u.1 ρΓ) := hsΓo.preimage Pclm.continuous
      have hmem : y ∈ Pclm ⁻¹' Metric.ball u.1 ρΓ := hy
      refine ContDiffOn.contDiffAt ?_ (hopen.mem_nhds hmem)
      have h1 : ContDiffOn ℝ (1 : ℕ∞) (fun z : EuclideanSpace ℝ (Fin n) => χ (Pclm z))
          (Pclm ⁻¹' Metric.ball u.1 ρΓ) :=
        ((hχcd.comp Pclm.contDiff).of_le (by simp)).contDiffOn
      have h2 : ContDiffOn ℝ (1 : ℕ∞) (fun z : EuclideanSpace ℝ (Fin n) => Γ (Pclm z))
          (Pclm ⁻¹' Metric.ball u.1 ρΓ) :=
        hΓon'.comp (Pclm.contDiff.contDiffOn) (fun z hz => hz)
      exact h1.mul h2
    · have hnotin : Pclm y ∉ tsupport χ := fun h => hy (hts_sub h)
      have hopen : IsOpen (Pclm ⁻¹' (tsupport χ)ᶜ) := (isClosed_tsupport χ).isOpen_compl.preimage
        Pclm.continuous
      have hmem : y ∈ Pclm ⁻¹' (tsupport χ)ᶜ := hnotin
      have hzero : ∀ z ∈ Pclm ⁻¹' (tsupport χ)ᶜ, f z = 0 := by
        intro z hz
        simp only [hf, Set.mem_preimage, Set.mem_compl_iff] at hz ⊢
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      exact ContDiffAt.congr_of_eventuallyEq contDiffAt_const
        (Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) hzero)
  -- 7. 切片单调性
  obtain ⟨δm, hδm, hmono⟩ := bridge_slice_mono (F := F) (u := u) (c := ‖w‖)
    (norm_pos_iff.mpr hwne) hFcd hFu1
  -- 8. `Γ` 的图性质邻域
  obtain ⟨ε1, hε1, hε1'⟩ := Metric.mem_nhds_iff.mp hΓev
  -- 9. 连续性半径
  have hΓnear : ∀ η > 0, ∃ δ > 0, ∀ y : EuclideanSpace ℝ (Fin n), ‖y - u.1‖ < δ →
      |Γ y - u.2| < η := by
    intro η hη
    have hev : ∀ᶠ y in 𝓝 u.1, dist (Γ y) u.2 < η :=
      hΓcont.eventually (Metric.ball_mem_nhds u.2 hη)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp hev
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have h1 : y ∈ Metric.ball u.1 δ := by
      rw [Metric.mem_ball]
      rwa [dist_eq_norm]
    have h2 := hδ' h1
    simpa [Real.dist_eq] using h2
  have hPcont : ∀ η > 0, ∃ δ > 0, ∀ z : EuclideanSpace ℝ (Fin n), ‖z - Q x‖ < δ →
      ‖Pclm z - u.1‖ < η := by
    intro η hη
    have hPx : Pclm (Q x) = u.1 := by rw [hPclm_apply]
    have hev : ∀ᶠ z in 𝓝 (Q x), dist (Pclm z) (Pclm (Q x)) < η :=
      Pclm.continuous.continuousAt.eventually (Metric.ball_mem_nhds (Pclm (Q x)) hη)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp hev
    refine ⟨δ, hδ, fun z hz => ?_⟩
    have h1 : z ∈ Metric.ball (Q x) δ := by
      rw [Metric.mem_ball]
      rwa [dist_eq_norm]
    have h2 := hδ' h1
    simpa [hPx, dist_eq_norm] using h2
  set η : ℝ := min δm (min (ρΓ / 8) ε1) with hη
  have hηpos : 0 < η := lt_min hδm (lt_min (by positivity) hε1)
  obtain ⟨δΓ, hδΓ, hΓsmall⟩ := hΓnear η hηpos
  obtain ⟨δP, hδP, hPsmall⟩ := hPcont (min δΓ (min δm (min (ρΓ / 8) ε1)))
    (lt_min hδΓ (lt_min hδm (lt_min (by positivity) hε1)))
  obtain ⟨δV, hδV, hδV'⟩ := Metric.isOpen_iff.mp hVo x hxV
  refine ⟨Q, f, min (min δP δm) δV, by positivity, hfcd, hfinv, ?_⟩
  intro v hv
  rw [Metric.mem_ball, dist_eq_norm] at hv
  -- 基本半径关系
  have hvV : v ∈ V := hδV' (by rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hv (min_le_right _ _))
  have hQv : ‖Q v - Q x‖ < min δP δm := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact lt_of_lt_of_le hv (min_le_left _ _)
  have hQvδP : ‖Q v - Q x‖ < δP := lt_of_lt_of_le hQv (min_le_left _ _)
  have hQvδm : ‖Q v - Q x‖ < δm := lt_of_lt_of_le hQv (min_le_right _ _)
  have hPv : ‖Pclm (Q v) - u.1‖ < min δΓ (min δm (min (ρΓ / 8) ε1)) := hPsmall _ hQvδP
  have hPv1 : ‖Pclm (Q v) - u.1‖ < δΓ := lt_of_lt_of_le hPv (min_le_left _ _)
  have hPv2 : ‖Pclm (Q v) - u.1‖ < min δm (min (ρΓ / 8) ε1) := lt_of_lt_of_le hPv (min_le_right _ _)
  have hPv3 : ‖Pclm (Q v) - u.1‖ < δm := lt_of_lt_of_le hPv2 (min_le_left _ _)
  have hPv4 : ‖Pclm (Q v) - u.1‖ < min (ρΓ / 8) ε1 := lt_of_lt_of_le hPv2 (min_le_right _ _)
  have hPv5 : ‖Pclm (Q v) - u.1‖ < ρΓ / 8 := lt_of_lt_of_le hPv4 (min_le_left _ _)
  have hPv6 : ‖Pclm (Q v) - u.1‖ < ε1 := lt_of_lt_of_le hPv4 (min_le_right _ _)
  have hfv : f (Q v) = Γ (Pclm (Q v)) := by
    refine hf_eq _ ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_of_lt hPv5
  have hΓs : |Γ (Pclm (Q v)) - u.2| < η := hΓsmall _ hPv1
  have hΓs1 : |Γ (Pclm (Q v)) - u.2| < δm := lt_of_lt_of_le hΓs (min_le_left _ _)
  have hΓs2 : |Γ (Pclm (Q v)) - u.2| < ε1 :=
    lt_of_lt_of_le hΓs (le_trans (min_le_right _ _) (min_le_right _ _))
  -- 坐标差
  have hcoord : |(Q v) (lastCoord (n := n)) - u.2| < δm := by
    have h1 : |(Q v) (lastCoord (n := n)) - (Q x) (lastCoord (n := n))| ≤ ‖Q v - Q x‖ :=
      bridge_abs_apply_le_norm (Q v - Q x) (lastCoord (n := n))
    have h2 : |(Q v) (lastCoord (n := n)) - (Q x) (lastCoord (n := n))| < δm :=
      lt_of_le_of_lt h1 hQvδm
    simpa [u] using h2
  -- 图表与 `ψ v = F (P (Q v), (Q v)_t)`
  have hΦQv : Φ (Pclm (Q v), (Q v) (lastCoord (n := n))) = v := by
    rw [hΦapply]
    have h1 : (Pclm (Q v)) (lastCoord (n := n)) = 0 := by
      rw [hPclm_apply]
      simp [bridgeProj, bridgeNormalVec]
    rw [h1, sub_zero]
    have h2 : Pclm (Q v) + (Q v) (lastCoord (n := n)) • bridgeNormalVec (n := n) = Q v := by
      rw [hPclm_apply]
      exact bridgeProj_add_normal_self (Q v)
    have := congrArg (Q.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) h2
    simpa using this
  have hFval : F (Pclm (Q v), (Q v) (lastCoord (n := n))) = ψ v := by
    simp only [hF, hΦQv]
  have hzero : F (Pclm (Q v), Γ (Pclm (Q v))) = 0 := by
    have hmem1 : ((Pclm (Q v), Γ (Pclm (Q v))) : EuclideanSpace ℝ (Fin n) × ℝ) ∈ Metric.ball u ε1 := by
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [dist_eq_norm]; exact hPv6
      · rw [Real.dist_eq]; exact hΓs2
    have h := hε1' hmem1
    exact (h.mpr rfl).trans hFu
  have hsm : Γ (Pclm (Q v)) ∈ Set.Icc (u.2 - δm) (u.2 + δm) := by
    rw [Set.mem_Icc]
    have h := abs_lt.mp hΓs1
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hst : (Q v) (lastCoord (n := n)) ∈ Set.Icc (u.2 - δm) (u.2 + δm) := by
    rw [Set.mem_Icc]
    have h := abs_lt.mp hcoord
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hmono' := hmono (Pclm (Q v)) hPv3
  rw [hchart v hvV, ← hFval, hfv]
  constructor
  · intro hpos
    by_contra hcon
    push_neg at hcon
    rcases lt_or_eq_of_le hcon with hlt | heq
    · have h := hmono' hst hsm hlt
      have h' : F (Pclm (Q v), (Q v) (lastCoord (n := n)))
          < F (Pclm (Q v), Γ (Pclm (Q v))) := h
      rw [hzero] at h'
      linarith
    · rw [heq] at hpos
      rw [hzero] at hpos
      linarith
  · intro hlt
    have h := hmono' hsm hst hlt
    have h' : F (Pclm (Q v), Γ (Pclm (Q v)))
        < F (Pclm (Q v), (Q v) (lastCoord (n := n))) := h
    rw [hzero] at h'
    exact h'

/-! ## 4. 反向边界编码桥 -/

/-- **`IsC1Boundary` 蕴含 `traceIsC1Boundary`**（反向桥）。 -/
theorem isC1Boundary_to_traceIsC1Boundary [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hC1 : IsC1Boundary U) :
    traceIsC1Boundary U := by
  classical
  intro x hx
  obtain ⟨V, hVo, hxV, Ψ, hVsub, hΨcd, hΨsymmcd, himg⟩ := hC1 x hx
  have hψcd : ContDiffAt ℝ (1 : ℕ∞) (fun z => (Ψ z) (lastCoord (n := n))) x :=
    (bridge_psi_data hVo hxV hVsub hΨcd hΨsymmcd himg hx).1
  have hψx : (Ψ x) (lastCoord (n := n)) = 0 :=
    (bridge_psi_data hVo hxV hVsub hΨcd hΨsymmcd himg hx).2.1
  have hψne : fderiv ℝ (fun z => (Ψ z) (lastCoord (n := n))) x ≠ 0 :=
    (bridge_psi_data hVo hxV hVsub hΨcd hΨsymmcd himg hx).2.2.2
  have hchart : ∀ z ∈ V, (z ∈ U ↔ 0 < (fun z => (Ψ z) (lastCoord (n := n))) z) :=
    fun z hz => bridge_chart_mem_iff hVsub himg hz
  obtain ⟨Q, f, ρ, hρ, hfcd, hfinv, hball⟩ :=
    bridge_local_graph hVo hxV hchart hψcd hψx hψne
  -- 法向单位向量在 `Q.symm` 下的原像
  set w : EuclideanSpace ℝ (Fin n) := Q.symm (bridgeNormalVec (n := n)) with hwdef
  have hwnorm : ‖w‖ = 1 := by
    rw [hwdef, LinearIsometryEquiv.norm_map]
    simp [bridgeNormalVec]
  have hQw : ∀ (v : EuclideanSpace ℝ (Fin n)) (s : ℝ),
      Q (v + s • w) = Q v + s • bridgeNormalVec (n := n) := by
    intro v s
    rw [map_add, map_smul, hwdef, Q.apply_symm_apply]
  -- `g y = y_t - f y`
  set g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y => y (lastCoord (n := n)) - f y with hg
  have hgcont : Continuous g := by
    have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin n) => y (lastCoord (n := n))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (lastCoord (n := n))).continuous
    exact h1.sub hfcd.continuous
  have hgadd : ∀ (y : EuclideanSpace ℝ (Fin n)) (s : ℝ),
      g (y + s • bridgeNormalVec (n := n)) = g y + s := by
    intro y s
    have h1 : (y + s • bridgeNormalVec (n := n)) (lastCoord (n := n))
        = y (lastCoord (n := n)) + s := by
      simp [bridgeNormalVec]
    simp only [hg, h1, hfinv y s]
    ring
  have hgchar : ∀ v ∈ Metric.ball x ρ, (v ∈ U ↔ 0 < g (Q v)) := by
    intro v hv
    rw [hball v hv]
    simp only [hg]
    constructor <;> intro h <;> linarith
  -- 边界点的刻画
  have hfront : ∀ v ∈ Metric.ball x ρ, (v ∈ frontier U ↔ g (Q v) = 0) := by
    intro v hv
    constructor
    · intro hvf
      have hnotU : v ∉ U := by
        intro h
        exact hvf.2 (by rwa [hUo.interior_eq])
      have hle : g (Q v) ≤ 0 := not_lt.mp (fun h => hnotU ((hgchar v hv).mpr h))
      have hcont' : Continuous (fun v : EuclideanSpace ℝ (Fin n) => g (Q v)) :=
        hgcont.comp Q.continuous
      have hcl : v ∈ closure (U ∩ Metric.ball x ρ) :=
        IsOpen.closure_inter Metric.isOpen_ball ⟨hvf.1, hv⟩
      have himgcl : g (Q v) ∈ closure ((fun v : EuclideanSpace ℝ (Fin n) => g (Q v)) ''
          (U ∩ Metric.ball x ρ)) :=
        image_closure_subset_closure_image hcont' ⟨v, hcl, rfl⟩
      have hsub : (fun v : EuclideanSpace ℝ (Fin n) => g (Q v)) '' (U ∩ Metric.ball x ρ)
          ⊆ Set.Ici (0 : ℝ) := by
        rintro _ ⟨u, hu, rfl⟩
        exact le_of_lt ((hgchar u hu.2).mp hu.1)
      have hge : 0 ≤ g (Q v) := closure_minimal hsub (isClosed_Ici : IsClosed (Set.Ici (0 : ℝ)))
        himgcl
      linarith
    · intro hg0
      have hnotU : v ∉ U := by
        intro h
        have := (hgchar v hv).mp h
        linarith
      have hcl : v ∈ closure U := by
        rw [mem_closure_iff]
        intro o ho hvo
        obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.isOpen_iff.mp ho v hvo
        obtain ⟨δ2, hδ2, hδ2'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball v hv
        set s : ℝ := min δ1 δ2 / 2 with hsdef
        have hs : 0 < s := by
          rw [hsdef]
          have : 0 < min δ1 δ2 := lt_min hδ1 hδ2
          linarith
        refine ⟨v + s • w, ?_, ?_⟩
        · apply hδ1'
          rw [Metric.mem_ball, dist_eq_norm]
          have hdist : ‖v + s • w - v‖ = s := by
            rw [add_sub_cancel_left, norm_smul, hwnorm, mul_one, Real.norm_eq_abs,
              abs_of_pos hs]
          rw [hdist, hsdef]
          have hmin : 0 < min δ1 δ2 := lt_min hδ1 hδ2
          linarith [min_le_left δ1 δ2]
        · have hb : v + s • w ∈ Metric.ball x ρ := by
            apply hδ2'
            rw [Metric.mem_ball, dist_eq_norm]
            have hdist : ‖v + s • w - v‖ = s := by
              rw [add_sub_cancel_left, norm_smul, hwnorm, mul_one, Real.norm_eq_abs,
                abs_of_pos hs]
            rw [hdist, hsdef]
            have hmin : 0 < min δ1 δ2 := lt_min hδ1 hδ2
            linarith [min_le_right δ1 δ2]
          exact (hgchar _ hb).mpr (by
            rw [hQw, hgadd, hg0]
            simpa using hs)
      exact ⟨hcl, by rw [hUo.interior_eq]; exact hnotU⟩
  refine ⟨lastCoord (n := n), Q, ρ, f, hρ, hfcd, ?_, ?_, ?_⟩
  · intro y c
    exact hfinv y c
  · -- `Q '' (U ∩ ball x ρ) = {y | f y < y_t} ∩ ball (Q x) ρ`
    ext y
    constructor
    · rintro ⟨v, ⟨hvU, hvb⟩, rfl⟩
      refine ⟨(hball v hvb).mp hvU, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hvb ⊢
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      exact hvb
    · rintro ⟨hfy, hyb⟩
      have hb : Q.symm y ∈ Metric.ball x ρ := by
        rw [Metric.mem_ball, dist_eq_norm] at hyb ⊢
        rw [show Q.symm y - x = Q.symm (y - Q x) by
          rw [map_sub, LinearIsometryEquiv.symm_apply_apply], LinearIsometryEquiv.norm_map]
        exact hyb
      exact ⟨Q.symm y, ⟨(hball _ hb).mpr (by
        rw [Q.apply_symm_apply]; exact hfy), hb⟩, Q.apply_symm_apply y⟩
  · -- `Q '' (frontier U ∩ ball x ρ) = {y | y_t = f y} ∩ ball (Q x) ρ`
    ext y
    constructor
    · rintro ⟨v, ⟨hvf, hvb⟩, rfl⟩
      have h1 : g (Q v) = 0 := (hfront v hvb).mp hvf
      refine ⟨?_, ?_⟩
      · show (Q v) (lastCoord (n := n)) = f (Q v)
        simp only [hg] at h1
        linarith
      · rw [Metric.mem_ball, dist_eq_norm] at hvb ⊢
        rw [← map_sub, LinearIsometryEquiv.norm_map]
        exact hvb
    · rintro ⟨hfy, hyb⟩
      have hb : Q.symm y ∈ Metric.ball x ρ := by
        rw [Metric.mem_ball, dist_eq_norm] at hyb ⊢
        rw [show Q.symm y - x = Q.symm (y - Q x) by
          rw [map_sub, LinearIsometryEquiv.symm_apply_apply], LinearIsometryEquiv.norm_map]
        exact hyb
      have hfy' : y (lastCoord (n := n)) = f y := hfy
      have hg0 : g y = 0 := by
        simp only [hg]
        linarith
      have hQy : Q (Q.symm y) = y := Q.apply_symm_apply y
      refine ⟨Q.symm y, ⟨?_, hb⟩, hQy⟩
      exact (hfront _ hb).mpr (by rw [hQy]; exact hg0)

/-! ## 5. 用反向桥无条件化 `cbApprox_of_isC1Boundary` -/

/-- **`k ≥ 1` 时 `cbApprox_of_isC1Boundary` 的全局延拓假设可以消去**。

`CbarDensity.cbApprox_of_isC1Boundary` 把 Evans §5.4 的扩张定理当作假设 `hext`。
有了反向边界编码桥，`CbarDensity` 的结论可以**不经延拓**、直接由 §3 的直到边界逼近定理
（`S03d` 的 `memWkpOn_exists_contDiffOn_approx`，只要求 `traceIsC1Boundary`）得到。 -/
theorem cbApprox_of_isC1Boundary_uncond [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : IsC1Boundary U) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k U u) :
    ∃ uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (uₘ m)) ∧
      (∀ m, MemWkpOn p k U (uₘ m)) ∧
      ∀ α : MultiIndex n, α.length ≤ k → ∃ g, HasWeakDerivMulti u α g ∧
        Tendsto (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p
          (volume.restrict U)) atTop (nhds 0) := by
  classical
  have hC1' : traceIsC1Boundary U := isC1Boundary_to_traceIsC1Boundary hUo hC1
  have hu_loc : extMemWkpOnLoc p k U u := extMemWkpOnLoc.of_memWkpOn hu
  have hpos : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m => by positivity
  choose v hv using fun m : ℕ =>
    memWkpOn_exists_contDiffOn_approx (n := n) hUo hUb hC1' hp1 hp hu_loc (hpos m)
  have hsum : Tendsto (fun m => ∑ α ∈ listsUpTo (n := n) k,
      eLpNorm (fun x => iterDeriv (v m) α x - (extWkpJetOf hu_loc).jet α x) p
        (volume.restrict U)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      have hreal : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      change Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) at hcomp
      exact hcomp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) (fun m => le_of_lt ((hv m).2.2.2.2))
  refine ⟨v, (fun m => (hv m).1), (fun m => ?_), ?_⟩
  · exact memWkpOn_of_contDiff_of_hasCompactSupport (hv m).1 (hv m).2.1 p k U
  · intro α hα
    refine ⟨(extWkpJetOfMemWkp hu).jet α, ?_, ?_⟩
    · have h := (Classical.choose_spec (hu α hα)).1
      have hjet : (extWkpJetOfMemWkp hu).jet α = Classical.choose (hu α hα) := by
        simp only [extWkpJetOfMemWkp]
        exact dif_pos hα
      rwa [hjet]
    · have hae : (extWkpJetOf hu_loc).jet α =ᵐ[volume.restrict U]
          (extWkpJetOfMemWkp hu).jet α :=
        ExtWkpJet.eq_jet hUo hp1 (extWkpJetOf hu_loc) (extWkpJetOfMemWkp hu) α hα
      have hsingle : Tendsto (fun m => eLpNorm (fun x => iterDeriv (v m) α x -
            (extWkpJetOf hu_loc).jet α x) p (volume.restrict U)) atTop (𝓝 0) := by
        have hle : (fun m => eLpNorm (fun x => iterDeriv (v m) α x -
              (extWkpJetOf hu_loc).jet α x) p (volume.restrict U))
            ≤ (fun m => ∑ β ∈ listsUpTo (n := n) k,
              eLpNorm (fun x => iterDeriv (v m) β x -
                (extWkpJetOf hu_loc).jet β x) p (volume.restrict U)) := by
          intro m
          exact Finset.single_le_sum
            (s := listsUpTo (n := n) k)
            (f := fun β => eLpNorm (fun x => iterDeriv (v m) β x -
              (extWkpJetOf hu_loc).jet β x) p (volume.restrict U))
            (fun _ _ => zero_le) (mem_listsUpTo.mpr hα)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
          (fun _ => zero_le) hle
      have heqfun : (fun m => eLpNorm (fun x => iterDeriv (v m) α x -
            (extWkpJetOfMemWkp hu).jet α x) p (volume.restrict U))
          = (fun m => eLpNorm (fun x => iterDeriv (v m) α x -
            (extWkpJetOf hu_loc).jet α x) p (volume.restrict U)) := by
        funext m
        exact eLpNorm_congr_ae (hae.mono (fun x hx => by
          show iterDeriv (v m) α x - (extWkpJetOfMemWkp hu).jet α x
            = iterDeriv (v m) α x - (extWkpJetOf hu_loc).jet α x
          rw [hx]))
      rw [heqfun]
      exact hsingle

end LeanProject.PDE
