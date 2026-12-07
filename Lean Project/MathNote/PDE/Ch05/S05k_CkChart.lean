import MathNote.PDE.Ch05.S05j_Sup
import MathNote.PDE.Ch05.S04y_PatchK
import MathNote.PDE.Ch05.S04k_CkComp
import MathNote.PDE.Extension.GraphFlatten

/-!
# 第 5 章 §5.5 `C^k` 拉平卡基础设施

对应 LaTeX：`contents/Chapter-05/section-05.tex`，Step 2（第 105–161 行）与
Step 5（第 360–483 行）、Step 8（第 752–837 行）。

## 缺口（任务书的精确定位）

笔记 Step 2 第 107 行要求

> 存在 `N ∈ ℕ`，开集 `W₀,…,W_N`，半径 `r_i > 0`，以及 **`C^k` 微分同胚**
> `Φ_i : W_i → B(0,r_i)`、`Ψ_i := Φ_i^{-1}`（`i = 1,…,N`），

并记录 `Φ_i(W_i ∩ U) = B⁺(0,r_i)`、`Φ_i(W_i ∩ ∂U) = B⁰(0,r_i)`、
`|det DΦ_i| = |det DΨ_i| = 1`。而 §4 的 `ext_exists_boundaryFlatteningChart`
（`S04y_PatchK.lean`）只记录到「连续 + 三个像集」，**没有记录 `C^k` 正则性、
行列式与各阶导数界**；它由 `IsC1Boundary`（即 `IsCkBoundary U 1`）构造。

笔记 Step 5 第 406 行对 `v_i := (ζ_i u)∘Ψ_i` 用 `proposition:ch05-复合Wkp`，
该命题的假设正是「`Ψ_i` 与 `Ψ_i^{-1}` 为 `C^k` 微分同胚」；因此拉平卡的
`C^k` 正则性是 Step 5 两部分（`T_k⁺v_i = 0` 与 `v_i ∈ X_k`）以及 Step 8
（拉平覆盖 + 单位分解）的**共同前置**。

## 内容与顺序

1. **§一 `C^k` 拉平卡的构造**（任务 1）：
   * `bridge_psi_data_ck`：边界函数 `ψ = Ψ_t` 在 `x` 处的 `C^k` 性、`ψ x = 0`、
     `DΨ x` 可逆、`dψ x ≠ 0`（`bridge_psi_data` 的 `C^k` 升级）；
   * `bridge_local_graph_ck`：`∃ Q`（线性等距）、`∃ f`（**整体 `C^k`**、沿法向不变）、
     `∃ ρ > 0`，使 `ball x ρ` 上 `U = {f(Q·) < (Q·)_t}`（`bridge_local_graph` 的 `C^k` 升级，
     用 `ContDiffAt.implicitFunction` 的 `n : ℕ∞ω` 参数）；
   * `ExtCkChart`：拉平卡的数据结构（`C^k` 双向、三个像集、`|det| = 1`、各阶导数界）；
   * `ext_exists_ckChart`：由 `IsCkBoundary U k` 造出 `ExtCkChart`；
   * `ExtCkChart.toOpenPartialHomeomorph`：打包成 `OpenPartialHomeomorph`（供 `S04k` 使用）。
2. **§二 复合弱导数**（任务 2）：用 §一的卡 + `S04k` 的复合估计得
   `v = u∘Ψ` 的 `W^{k,p}` 归属与显式链式法则。
3. **§三 回接 §5.5**（任务 3）：**本文件未交付**，缺口的精确定位见文末 §三。

## 与 `S04y_PatchK.lean` 的关系

`S04y` 的 `ext_exists_boundaryFlatteningChart` 与 `ext_exists_boundaryFlatteningChart_subset`
在本文件被 `ext_exists_ckChart` 的 `k = 1` 特例覆盖（同一构造，只把 `1` 换成 `k`
并补上行列式与导数界）。`S04y` 的 `bridge_frontier_graph_iff` 等工具直接复用。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal Pointwise

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、`C^k` 拉平卡的构造（任务 1） -/

/-! ### 1.1 边界函数 `ψ = Ψ_t` 的 `C^k` 数据 -/

/-- **边界函数 `ψ = Ψ_t` 在边界点处的事实（`C^k` 版）**：`ψ` 在 `x` 处 `C^k`、取零、
`DΨ x` 可逆（从而 `dψ x ≠ 0`）。

`S04p_Bridge.lean` 的 `bridge_psi_data` 是本定理 `k = 1` 的特例；两者的证明逐行相同，
只把 `(1 : ℕ∞)` 换成 `(k : ℕ∞)`（`ContDiffOn` 的层级参数不影响任何一步的论证）。 -/
theorem bridge_psi_data_ck [NeZero n] {k : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    {Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (hVo : IsOpen V) {x : EuclideanSpace ℝ (Fin n)} (hxV : x ∈ V) (hVsub : V ⊆ Ψ.source)
    (hΨcd : ContDiffOn ℝ (k : ℕ∞) (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      Ψ.source)
    (hΨsymmcd : ContDiffOn ℝ (k : ℕ∞)
      (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) Ψ.target)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (himg : Ψ '' (U ∩ V) = {y : EuclideanSpace ℝ (Fin n) |
      y ∈ Ψ.target ∧ 0 < y (lastCoord (n := n))})
    (hx : x ∈ frontier U) (hk : 1 ≤ k) :
    ContDiffAt ℝ (k : ℕ∞) (fun z => (Ψ z) (lastCoord (n := n))) x ∧
    (Ψ x) (lastCoord (n := n)) = 0 ∧
    Function.Bijective (fderiv ℝ (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) ∧
    fderiv ℝ (fun z => (Ψ z) (lastCoord (n := n))) x ≠ 0 := by
  classical
  have hk0 : ((k : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    simp [show k ≠ 0 by omega]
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
  have hΨat : ContDiffAt ℝ (k : ℕ∞) (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x :=
    hΨcd.contDiffAt (Ψ.open_source.mem_nhds hxsrc)
  have hψcd : ContDiffAt ℝ (k : ℕ∞) (fun z => p (Ψ z)) x :=
    (ContinuousLinearMap.contDiff p).contDiffAt.comp x hΨat
  have hΨsymmAt : ContDiffAt ℝ (k : ℕ∞)
      (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Ψ x) :=
    hΨsymmcd.contDiffAt (Ψ.open_target.mem_nhds hxtgt)
  have h1 : HasFDerivAt (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (fderiv ℝ (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Ψ x))
      (Ψ x) := (hΨsymmAt.differentiableAt hk0).hasFDerivAt
  have h2 : HasFDerivAt (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (fderiv ℝ (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) x :=
    (hΨat.differentiableAt hk0).hasFDerivAt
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
      hcomp.unique (hψcd.differentiableAt hk0).hasFDerivAt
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

/-! ### 1.2 隐函数定理：把 `∂U` 写成 `C^k` 图像

`S04p_Bridge.lean` 的 `bridge_local_graph` 做的是 `k = 1` 的情形。本小节把它升级到
一般 `k`：隐函数定理的 `ContDiffAt.implicitFunction` 带层级参数 `n : ℕ∞ω`，
`C^k` 的隐函数仍是 `C^k`（`ContDiffAt.contDiffAt_implicitFunction`）。
构造路线与 `k = 1` 完全一致：

`ψ`（`∇ψ x ≠ 0`）→ Riesz 向量 `w` → 正交 `Q`（`Q w = ‖w‖ e_t`）→
对 `F (y,s) = ψ (Q⁻¹ (P y + s e_t))` 解隐函数 `s = Γ y` →
光滑截断 `χ` 把 `Γ` 整体化成 `C^k` 且沿法向不变的 `f`。 -/

/-- **局部图像表示（`C^k` 版）**：由 `ψ`（边界函数）在 `x` 处的 `C^k` 性与非零导数，得到
线性等距 `Q`、整体 `C^k` 且沿法向不变的 `f`、以及球 `ball x ρ`，使
`v ∈ U ↔ f (Q v) < (Q v)_t`。

`S04p_Bridge.lean` 的 `bridge_local_graph` 是本定理 `k = 1` 的特例；证明的每一步都
只用到 `C^k` 的隐函数定理与「`C^k` 卡的复合仍是 `C^k`」，层级参数 `k` 直接透传。 -/
theorem bridge_local_graph_ck [NeZero n] {k : ℕ} (hk : 1 ≤ k)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V)
    {x : EuclideanSpace ℝ (Fin n)} (hxV : x ∈ V)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hchart : ∀ z ∈ V, (z ∈ U ↔ 0 < ψ z))
    (hψcd : ContDiffAt ℝ (k : ℕ∞) ψ x) (hψx : ψ x = 0)
    (hψne : fderiv ℝ ψ x ≠ 0) :
    ∃ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (f : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ),
      0 < ρ ∧ ContDiff ℝ (k : ℕ∞) f ∧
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
  have hk0 : ((k : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    simp [show k ≠ 0 by omega]
  have hFcd : ContDiffAt ℝ (k : ℕ∞) F u := by
    have h1 : ContDiffAt ℝ (k : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) × ℝ => Φ y) u :=
      (ContinuousLinearMap.contDiff Φ).contDiffAt
    have h2 : ContDiffAt ℝ (k : ℕ∞) ψ (Φ u) := by rw [hΦu]; exact hψcd
    exact h2.comp u h1
  have hFu : F u = 0 := by
    simp only [hF, hΦu, hψx]
  have hψat : HasFDerivAt ψ (fderiv ℝ ψ x) (Φ u) := by
    rw [hΦu]
    exact (hψcd.differentiableAt hk0).hasFDerivAt
  have hFderiv_u : fderiv ℝ F u = (fderiv ℝ ψ x).comp Φ := by
    have h1 : HasFDerivAt F ((fderiv ℝ ψ x).comp Φ) u :=
      hψat.comp u (ContinuousLinearMap.hasFDerivAt Φ)
    exact (h1.unique (hFcd.differentiableAt hk0).hasFDerivAt).symm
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
  obtain ⟨Γ, hΓcd, hΓu, hΓev⟩ : ∃ Γ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffAt ℝ (k : ℕ∞) Γ u.1 ∧ Γ u.1 = u.2 ∧
      (∀ᶠ v in 𝓝 u, F v = F u ↔ Γ v.1 = v.2) :=
    ⟨hFcd.implicitFunction hk0 hFs, hFcd.contDiffAt_implicitFunction hk0 hFs,
      hFcd.implicitFunction_apply_self hk0 hFs,
      hFcd.eventually_apply_eq_iff_implicitFunction hk0 hFs⟩
  have hΓu' : Γ u.1 = u.2 := hΓu
  have hΓcont : Tendsto Γ (𝓝 u.1) (𝓝 u.2) := by
    have h : Tendsto Γ (𝓝 u.1) (𝓝 (Γ u.1)) := hΓcd.continuousAt
    rwa [hΓu'] at h
  -- 4. Γ 的 C^k 邻域
  obtain ⟨sΓ, hsΓmem, hΓon⟩ := hΓcd.contDiffOn (m := (k : ℕ∞)) le_rfl (by simp)
  obtain ⟨ρΓ, hρΓ, hballΓ⟩ := Metric.mem_nhds_iff.mp hsΓmem
  have hsΓo : IsOpen (Metric.ball u.1 ρΓ) := Metric.isOpen_ball
  have hΓon' : ContDiffOn ℝ (k : ℕ∞) Γ (Metric.ball u.1 ρΓ) := hΓon.mono hballΓ
  -- 5. 光滑截断 χ（在 u.1 附近为 1，支集落在 Γ 的 C^k 邻域内）
  obtain ⟨Vχ, hVχo, hKχV, hVχU, χ, hχcd, hχc, hχts, hχ0, hχ1, hχone⟩ :=
    exists_smoothPartitionOfUnity_compact (n := n) (U := Metric.ball u.1 (ρΓ / 4))
      Metric.isOpen_ball (K := Metric.closedBall u.1 (ρΓ / 8))
      (isCompact_closedBall _ _) (Metric.closedBall_subset_ball (by linarith))
  have hts_sub : tsupport χ ⊆ Metric.ball u.1 ρΓ := hχts.trans (Metric.ball_subset_ball (by linarith))
  -- 6. 整体 C^k 的 f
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
  have hfcd : ContDiff ℝ (k : ℕ∞) f := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : Pclm y ∈ Metric.ball u.1 ρΓ
    · have hopen : IsOpen (Pclm ⁻¹' Metric.ball u.1 ρΓ) := hsΓo.preimage Pclm.continuous
      have hmem : y ∈ Pclm ⁻¹' Metric.ball u.1 ρΓ := hy
      refine ContDiffOn.contDiffAt ?_ (hopen.mem_nhds hmem)
      have h1 : ContDiffOn ℝ (k : ℕ∞) (fun z : EuclideanSpace ℝ (Fin n) => χ (Pclm z))
          (Pclm ⁻¹' Metric.ball u.1 ρΓ) :=
        ((hχcd.comp Pclm.contDiff).of_le (by simp)).contDiffOn
      have h2 : ContDiffOn ℝ (k : ℕ∞) (fun z : EuclideanSpace ℝ (Fin n) => Γ (Pclm z))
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
  -- 7. 切片单调性（只需 C¹，取 k = 1 的特例）
  have hFcd1 : ContDiffAt ℝ (1 : ℕ∞) F u := hFcd.of_le (by exact_mod_cast hk)
  obtain ⟨δm, hδm, hmono⟩ := bridge_slice_mono (F := F) (u := u) (c := ‖w‖)
    (norm_pos_iff.mpr hwne) hFcd1 hFu1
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

/-- **正交变换的行列式绝对值为 1**：Q : E ≃ₗᵢ[ℝ] E 时 |det Q| = 1。

证明：LinearIsometry.normDet_eq_one 给出 Q（作为线性映射）的「范数行列式」为 1，
而 LinearMap.normDet_eq_norm_det 说它等于 ‖det Q‖。剪切
extGraphFlatten f 的行列式为 1，故 Φ₀ = extGraphFlatten f ∘ Q 的行列式绝对值为 1
（笔记第 126 行的 |det DΦ_i| = 1）。 -/
theorem ext_abs_det_linearIsometryEquiv_chart {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    |(Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| = 1 := by
  have h1 : (Q.toLinearIsometry.toLinearMap).normDet = 1 := LinearIsometry.normDet_eq_one _
  have h2 : ‖LinearMap.det (Q.toLinearIsometry.toLinearMap)‖ = (1 : ℝ) := by
    rw [← LinearMap.normDet_eq_norm_det, h1]
  have h3 : (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det
      = LinearMap.det (Q.toLinearIsometry.toLinearMap) := rfl
  simp only [h3, Real.norm_eq_abs] at h2 ⊢
  exact h2

/-- **两个绝对值为 `1` 的线性映射，其复合的行列式绝对值仍为 `1`**。 -/
theorem ext_abs_det_comp_clm {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : |A.det| = 1) (hB : |B.det| = 1) : |(A.comp B).det| = 1 := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, abs_mul,
    show |LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| = 1 from hA,
    show |LinearMap.det (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| = 1 from hB]
  simp


/-! ### 1.3 拉平卡的数据结构 -/

/-- **`C^k` 拉平卡**：`lemma:ch05-边界拉直覆盖` Step 1–4 在 `C^k` 层级上的完整数据。

字段与笔记 Step 2 第 107–127 行逐条对应（`Φ = toFun`、`Ψ = invFun`、`W = W_i`）：

* `r_pos`：半径 `r_i > 0`；
* `W_open`：`W_i` 开；`x_mem`、`toFun_zero`：`x ∈ W_i`、`Φ_i x = 0`；
* `left_inv`、`right_inv`：`Ψ_i = Φ_i^{-1}`（互逆）；
* `contDiff_toFun`、`contDiff_invFun`：**`Φ_i`、`Ψ_i` 都是 `C^k`**（笔记的「`C^k` 微分同胚」，
  这是本文件相对 `S04y_PatchK.lean` 的 `ext_exists_boundaryFlatteningChart` 的升级点）；
* `image_ball`：`Φ_i '' W_i = B(0,r_i)`；
* `image_inter`、`image_front`：`Φ_i '' (W_i ∩ U) = B⁺(0,r_i)`、
  `Φ_i '' (W_i ∩ ∂U) = B⁰(0,r_i)`；
* `mem_iff`、`front_iff`：逐点刻画；
* `det_toFun`、`det_invFun`：**`|det DΦ_i| = |det DΨ_i| = 1`**（笔记第 126 行）；
* `deriv_bound`：**各阶导数界**（笔记第 148 行 `M_i` 的对应物，
  也是 `proposition:ch05-复合Wkp` 的常数所依赖的量）。 -/
structure ExtCkChart [NeZero n] (k : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) where
  /-- 拉平卡的源（笔记的 `W_i`）。 -/
  W : Set (EuclideanSpace ℝ (Fin n))
  /-- 目标球的半径（笔记的 `r_i`）。 -/
  r : ℝ
  /-- 拉平映射 `Φ_i`。 -/
  toFun : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- 拉平映射的逆 `Ψ_i`。 -/
  invFun : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- `r_i > 0`。 -/
  r_pos : 0 < r
  /-- `W_i` 开。 -/
  W_open : IsOpen W
  /-- `W_i` 有界（保证 `volume W_i < ⊤`，供 `S04k` 的 `hfinT` 用）。 -/
  W_bounded : Bornology.IsBounded W
  /-- `x ∈ W_i`。 -/
  x_mem : x ∈ W
  /-- `Φ_i x = 0`。 -/
  toFun_zero : toFun x = 0
  /-- `Ψ_i ∘ Φ_i = id`。 -/
  left_inv : ∀ y, invFun (toFun y) = y
  /-- `Φ_i ∘ Ψ_i = id`。 -/
  right_inv : ∀ y, toFun (invFun y) = y
  /-- `Φ_i` 是 `C^k`。 -/
  contDiff_toFun : ContDiff ℝ (k : ℕ∞) toFun
  /-- `Ψ_i` 是 `C^k`。 -/
  contDiff_invFun : ContDiff ℝ (k : ℕ∞) invFun
  /-- `Φ_i '' W_i = B(0,r_i)`。 -/
  image_ball : toFun '' W = Metric.ball 0 r
  /-- `Φ_i '' (W_i ∩ U) = B⁺(0,r_i)`。 -/
  image_inter : toFun '' (U ∩ W) = Metric.ball 0 r ∩ {y | 0 < y (lastCoord (n := n))}
  /-- `Φ_i '' (W_i ∩ ∂U) = B⁰(0,r_i)`。 -/
  image_front : toFun '' (frontier U ∩ W) =
    Metric.ball 0 r ∩ {y | y (lastCoord (n := n)) = 0}
  /-- 逐点刻画：`y ∈ W_i` 时 `y ∈ U ↔ 0 < (Φ_i y)_t`。 -/
  mem_iff : ∀ y ∈ W, (y ∈ U ↔ 0 < toFun y (lastCoord (n := n)))
  /-- 逐点刻画：`y ∈ W_i` 时 `y ∈ ∂U ↔ (Φ_i y)_t = 0`。 -/
  front_iff : ∀ y ∈ W, (y ∈ frontier U ↔ toFun y (lastCoord (n := n)) = 0)
  /-- **`|det DΦ_i| = 1`**（笔记第 126 行）。 -/
  det_toFun : ∀ y, |(fderiv ℝ toFun y).det| = 1
  /-- **`|det DΨ_i| = 1`**（笔记第 126 行）。 -/
  det_invFun : ∀ y, |(fderiv ℝ invFun y).det| = 1
  /-- 各阶导数界 `M_i`（`1 ≤ |γ| ≤ k`）。 -/
  deriv_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
    ∀ (l : Fin n) (y : EuclideanSpace ℝ (Fin n)), y ∈ W → |iterDeriv (fun z => toFun z l) γ y| ≤ M

namespace ExtCkChart

variable {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}

/-- 拉平卡打包成 `OpenPartialHomeomorph`（`source = W`、`target = B(0,r)`），
供 `S04k_CkComp.lean` 的复合估计使用。 -/
noncomputable def toOpenPartialHomeomorph [NeZero n] (C : ExtCkChart k U x) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) where
  toFun := C.toFun
  invFun := C.invFun
  source := C.W
  target := Metric.ball 0 C.r
  map_source' := by
    intro y hy
    have h : C.toFun y ∈ C.toFun '' C.W := ⟨y, hy, rfl⟩
    rwa [C.image_ball] at h
  map_target' := by
    intro y hy
    have hy' : y ∈ C.toFun '' C.W := by rw [C.image_ball]; exact hy
    obtain ⟨z, hz, hzy⟩ := hy'
    rw [← hzy, C.left_inv]
    exact hz
  left_inv' := by
    intro y _
    exact C.left_inv y
  right_inv' := by
    intro y _
    exact C.right_inv y
  open_source := C.W_open
  open_target := Metric.isOpen_ball
  continuousOn_toFun := C.contDiff_toFun.continuous.continuousOn
  continuousOn_invFun := C.contDiff_invFun.continuous.continuousOn

@[simp]
theorem toOpenPartialHomeomorph_apply [NeZero n] (C : ExtCkChart k U x)
    (y : EuclideanSpace ℝ (Fin n)) :
    (C.toOpenPartialHomeomorph : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y
      = C.toFun y := rfl

@[simp]
theorem toOpenPartialHomeomorph_symm_apply [NeZero n] (C : ExtCkChart k U x)
    (y : EuclideanSpace ℝ (Fin n)) :
    (C.toOpenPartialHomeomorph.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y
      = C.invFun y := rfl

/-- `C^k` 卡在 `source` 上的 `ContDiffOn`（`S04k` 的 `hΦ` 假设）。 -/
theorem contDiffOn_toFun [NeZero n] (C : ExtCkChart k U x) :
    ContDiffOn ℝ (k : ℕ∞)
      ((C.toOpenPartialHomeomorph : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      C.toOpenPartialHomeomorph.source := by
  rw [show C.toOpenPartialHomeomorph.source = C.W from rfl]
  exact C.contDiff_toFun.contDiffOn

/-- `C^k` 卡的逆在 `target` 上的 `ContDiffOn`（`S04k` 的 `hΦsymm` 假设，取 `C^1` 即可）。 -/
theorem contDiffOn_one_invFun [NeZero n] (C : ExtCkChart k U x) (hk : 1 ≤ k) :
    ContDiffOn ℝ 1
      ((C.toOpenPartialHomeomorph.symm : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      C.toOpenPartialHomeomorph.target := by
  rw [show C.toOpenPartialHomeomorph.target = Metric.ball 0 C.r from rfl]
  exact (C.contDiff_invFun.of_le (by exact_mod_cast hk)).contDiffOn

/-- `|det DΨ_i| ≤ 1`（`S04k` 的 `hC` 假设，`C = 1`）。 -/
theorem abs_det_fderiv_symm_le_one [NeZero n] (C : ExtCkChart k U x)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ C.toOpenPartialHomeomorph.symm.source) :
    ENNReal.ofReal |(fderiv ℝ ((C.toOpenPartialHomeomorph.symm :
      OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y).det| ≤ 1 := by
  have h : |(fderiv ℝ (C.toOpenPartialHomeomorph.symm :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y).det| = 1 := C.det_invFun y
  rw [h]
  simp

/-- `volume (B(0,r)) ≠ ⊤`（`S04k` 的 `hfinT` 假设）。 -/
theorem volume_target_ne_top [NeZero n] (C : ExtCkChart k U x) :
    volume C.toOpenPartialHomeomorph.target ≠ ⊤ := by
  rw [show C.toOpenPartialHomeomorph.target = Metric.ball 0 C.r from rfl]
  exact (Metric.isBounded_ball.measure_lt_top).ne



/-- **有限族连续函数的和仍连续**（本文件用来对 `∑_{|γ|≤k} ∑_l |D^γ Φ_l|` 取紧集上的最大值）。 -/
theorem ext_continuous_finset_sum {ι : Type*} {s : Finset ι} {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have h1 : Continuous (f a) := h a (Finset.mem_insert_self a s)
      have h2 : Continuous (fun x => ∑ i ∈ s, f i x) :=
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have h3 : Continuous (f a + fun x => ∑ i ∈ s, f i x) := h1.add h2
      have h4 : Continuous (fun x => f a x + ∑ i ∈ s, f i x) := h3
      simpa only [Finset.sum_insert ha] using h4

/-- `volume W ≠ ⊤`（`S04k` 的 `hfinT`）。 -/
theorem volume_source_ne_top {n : ℕ} [NeZero n] {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (C : ExtCkChart (n := n) k U x) : volume C.W ≠ ⊤ :=
  (C.W_bounded.measure_lt_top (μ := volume)).ne

/-- `|det DΦ_i| ≤ 1`（`S04k` 的 `hC` 假设，`C = 1`）。 -/
theorem abs_det_fderiv_toFun_le_one {n : ℕ} [NeZero n] {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (C : ExtCkChart (n := n) k U x)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ C.toOpenPartialHomeomorph.source) :
    ENNReal.ofReal |(fderiv ℝ ((C.toOpenPartialHomeomorph :
      OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y).det| ≤ 1 := by
  have h : |(fderiv ℝ (C.toOpenPartialHomeomorph :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y).det| = 1 := C.det_toFun y
  rw [h]
  simp

/-- `C^1` 的 `ContDiffOn`（`S04k` 的 `hΦsymm` 假设）。 -/
theorem contDiffOn_one_toFun {n : ℕ} [NeZero n] {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (C : ExtCkChart (n := n) k U x) (hk : 1 ≤ k) :
    ContDiffOn ℝ 1
      ((C.toOpenPartialHomeomorph : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      C.toOpenPartialHomeomorph.source :=
  (C.contDiff_toFun.of_le (by exact_mod_cast hk)).contDiffOn

/-- **紧集上的各阶导数界**：`C^k` 映射在紧集 `s` 上的 `1 ≤ |γ| ≤ k` 阶分量导数
有公共界（对一切 `γ`、`l`、`y ∈ s`）。 -/
theorem exists_deriv_bound_on_compact {n : ℕ} [NeZero n] {k : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiff ℝ (k : ℕ∞) Φ)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsCompact s) (hne : s.Nonempty) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (y : EuclideanSpace ℝ (Fin n)), y ∈ s →
        |iterDeriv (fun z => Φ z l) γ y| ≤ M := by
  classical
  have hΦon : ContDiffOn ℝ (k : ℕ∞) Φ Set.univ := hΦ.contDiffOn
  have hcomp_cont : ∀ (γ : MultiIndex n), γ.length ≤ k → ∀ (l : Fin n),
      Continuous (fun y => |iterDeriv (fun z => Φ z l) γ y|) := by
    intro γ hγ l
    have h1 : ContDiffOn ℝ ((0 : ℕ)) (fun y => iterDeriv (fun z => Φ z l) γ y) Set.univ :=
      ext_contDiffOn_iterDeriv_fin_phi isOpen_univ hΦon l γ 0 (by simpa using hγ)
    exact continuousOn_univ.mp h1.continuousOn.abs
  have hgcont : Continuous (fun y => ∑ γ ∈ listsUpTo (n := n) k,
      ∑ l : Fin n, |iterDeriv (fun z => Φ z l) γ y|) :=
    ExtCkChart.ext_continuous_finset_sum (fun γ hγ =>
      ExtCkChart.ext_continuous_finset_sum (fun l _ => hcomp_cont γ (mem_listsUpTo.mp hγ) l))
  obtain ⟨y₀, -, hmax⟩ := hs.exists_isMaxOn hne hgcont.continuousOn
  refine ⟨∑ γ ∈ listsUpTo (n := n) k, ∑ l : Fin n, |iterDeriv (fun z => Φ z l) γ y₀|,
    Finset.sum_nonneg (fun γ _ => Finset.sum_nonneg (fun l _ => abs_nonneg _)), ?_⟩
  intro γ hγ1 hγ2 l y hy
  have h1 : |iterDeriv (fun z => Φ z l) γ y|
      ≤ ∑ l' : Fin n, |iterDeriv (fun z => Φ z l') γ y| :=
    Finset.single_le_sum (f := fun l' : Fin n => |iterDeriv (fun z => Φ z l') γ y|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ l)
  have h2 : (∑ l' : Fin n, |iterDeriv (fun z => Φ z l') γ y|)
      ≤ ∑ γ' ∈ listsUpTo (n := n) k, ∑ l' : Fin n,
          |iterDeriv (fun z => Φ z l') γ' y| :=
    Finset.single_le_sum
      (f := fun γ' : MultiIndex n => ∑ l' : Fin n, |iterDeriv (fun z => Φ z l') γ' y|)
      (fun i _ => Finset.sum_nonneg (fun l' _ => abs_nonneg _))
      (mem_listsUpTo.mpr hγ2)
  have hmax' : (∑ γ' ∈ listsUpTo (n := n) k, ∑ l' : Fin n,
      |iterDeriv (fun z => Φ z l') γ' y|)
      ≤ ∑ γ' ∈ listsUpTo (n := n) k, ∑ l' : Fin n,
          |iterDeriv (fun z => Φ z l') γ' y₀| := hmax hy
  exact le_trans h1 (le_trans h2 hmax')

end ExtCkChart

/-! ### 1.4 由 `IsCkBoundary U k` 造出 `C^k` 拉平卡 -/

/-- **`C^k` 拉平卡的构造**（`lemma:ch05-边界拉直覆盖` Step 1–4 的 `C^k` 形式）。

对 `∂U` 的每一点 `x`，存在 `C^k` 拉平卡 `ExtCkChart k U x`。

构造与 `S04y_PatchK.lean` 的 `ext_exists_boundaryFlatteningChart` 逐段相同，
只把两处 `C^1` 输入换成 `C^k`（`bridge_psi_data_ck`、`bridge_local_graph_ck`），
并补上行列式与各阶导数界：

① 由 `IsCkBoundary U k` 的拉平卡取边界函数 `ψ = Ψ_t`（`C^k` at `x`、`ψ x = 0`、`∇ψ x ≠ 0`）；
② `bridge_local_graph_ck` 给出线性等距 `Q` 与整体 `C^k` 的切向不变函数 `f`，使
  `U` 在 `ball x ρ` 内由 `f(Qv) < (Qv)_t` 刻画；
③ 剪切 `Φ₀ = extGraphFlatten f ∘ Q`（`det DΦ₀ = det Q`，`|det DΦ₀| = 1`）把该区域拉成上半空间；
④ 平移到以原点为心的目标球：`Φ := Φ₀ − Φ₀ x`（`(Φ₀ x)_t = 0`）、`W := Φ⁻¹(B(0,r))`；
⑤ 导数界 `M`：`Φ` 的各阶分量导数在紧集 `closedBall x ρ ⊇ W` 上取最大。 -/
theorem ext_exists_ckChart [NeZero n] {k : ℕ} (hk : 1 ≤ k)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hCk : IsCkBoundary U k)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier U) :
    Nonempty (ExtCkChart k U x) := by
  classical
  -- ① 抽象拉平卡 → 边界函数 `ψ = Ψ_t`
  obtain ⟨V, hVo, hxV, Ψc, hVsub, hΨcd, hΨsymmcd, himg⟩ := hCk x hx
  obtain ⟨hψcd, hψx, -, hψne⟩ :=
    bridge_psi_data_ck (n := n) hVo hxV hVsub hΨcd hΨsymmcd himg hx hk
  have hchart : ∀ z ∈ V, (z ∈ U ↔ 0 < (Ψc z) (lastCoord (n := n))) :=
    fun z hz => bridge_chart_mem_iff hVsub himg hz
  -- ② 显式图像表示（C^k）
  obtain ⟨Q, f, ρ, hρ, hfcd, hfinv0, hball⟩ :=
    bridge_local_graph_ck (n := n) hk hVo hxV hchart hψcd hψx hψne
  have hfinv : ExtTangentialInvariant (n := n) f := hfinv0
  -- ③ 剪切 `Φ₀`、其逆 `Ψ₀`
  set Φ₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => extGraphFlatten (n := n) f (Q y) with hΦ₀
  set Ψ₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => Q.symm (extGraphUnflatten (n := n) f y) with hΨ₀
  have hΦ₀Ψ₀ : ∀ y, Φ₀ (Ψ₀ y) = y := by
    intro y
    rw [hΦ₀, hΨ₀]
    simp only []
    rw [Q.apply_symm_apply, extGraphFlatten_unflatten hfinv]
  have hΨ₀Φ₀ : ∀ y, Ψ₀ (Φ₀ y) = y := by
    intro y
    rw [hΦ₀, hΨ₀]
    simp only []
    rw [extGraphUnflatten_flatten hfinv, Q.symm_apply_apply]
  -- ④ 平移到原点
  set c : EuclideanSpace ℝ (Fin n) := Φ₀ x with hc
  set Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => Φ₀ y - c with hΦ
  set Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => Ψ₀ (y + c) with hΨ
  have hΦx : Φ x = 0 := by
    rw [hΦ, hc]; exact sub_self _
  have hΨΦ : ∀ y, Ψ (Φ y) = y := by
    intro y
    rw [hΦ, hΨ]
    simp only []
    rw [show Φ₀ y - c + c = Φ₀ y from sub_add_cancel _ _]
    exact hΨ₀Φ₀ y
  have hΦΨ : ∀ y, Φ (Ψ y) = y := by
    intro y
    rw [hΦ, hΨ]
    simp only []
    rw [hΦ₀Ψ₀ (y + c)]
    abel
  -- ⑤ 连续性
  have hflatten : Continuous (extGraphFlatten (n := n) f) := by
    have h2 : Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
        y - f y • extNormalVec (n := n)) :=
      continuous_id.sub (hfcd.continuous.smul continuous_const)
    exact h2
  have hunflatten : Continuous (extGraphUnflatten (n := n) f) := by
    have h2 : Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
        y + f y • extNormalVec (n := n)) :=
      continuous_id.add (hfcd.continuous.smul continuous_const)
    exact h2
  have hΦ₀c : Continuous Φ₀ := hflatten.comp Q.continuous
  have hΨ₀c : Continuous Ψ₀ := Q.symm.continuous.comp hunflatten
  have hΦcd : Continuous Φ := hΦ₀c.sub continuous_const
  have hΨcd : Continuous Ψ := hΨ₀c.comp (continuous_id.add continuous_const)
  -- ⑥ 法向坐标：`(Φ y)_t = (Q y)_t − f(Q y)`
  have hΦ₀val : ∀ y, (Φ₀ y) (lastCoord (n := n))
      = (Q y) (lastCoord (n := n)) - f (Q y) := by
    intro y
    rw [hΦ₀]
    exact extGraphFlatten_coord f (Q y)
  have hfrontball := bridge_frontier_graph_iff (n := n) hUo hρ hfcd.continuous hfinv0 hball
  have hc_t : c (lastCoord (n := n)) = 0 := by
    have h2 : f (Q x) = (Q x) (lastCoord (n := n)) :=
      hfrontball x (Metric.mem_ball_self hρ) |>.mp hx
    rw [hc, hΦ₀val x]
    linarith
  have hval : ∀ y, Φ y (lastCoord (n := n))
      = (Q y) (lastCoord (n := n)) - f (Q y) := by
    intro y
    show (Φ₀ y) (lastCoord (n := n)) - c (lastCoord (n := n)) = _
    rw [hΦ₀val y, hc_t, sub_zero]
  -- ⑦ 目标球
  have hΦopen : IsOpenMap Φ := by
    intro o ho
    have h1 : Φ '' o = Ψ ⁻¹' o := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        show Ψ (Φ z) ∈ o
        rw [hΨΦ z]; exact hz
      · intro hy
        exact ⟨Ψ y, hy, hΦΨ y⟩
    rw [h1]
    exact hΨcd.isOpen_preimage o ho
  obtain ⟨r, hr, hrsub⟩ : ∃ r : ℝ, 0 < r ∧ Metric.ball 0 r ⊆ Φ '' Metric.ball x ρ := by
    have hopen : IsOpen (Φ '' Metric.ball x ρ) := hΦopen _ Metric.isOpen_ball
    have hmem0 : Φ x ∈ Φ '' Metric.ball x ρ := ⟨x, Metric.mem_ball_self hρ, rfl⟩
    rw [hΦx] at hmem0
    exact Metric.isOpen_iff.mp hopen 0 hmem0
  -- ⑧ 包含关系
  have hWsub : Φ ⁻¹' Metric.ball 0 r ⊆ Metric.ball x ρ := by
    intro y hy
    have hyB : Φ y ∈ Metric.ball 0 r := by simpa only [Set.mem_preimage] using hy
    have hy' : Φ y ∈ Φ '' Metric.ball x ρ := hrsub hyB
    obtain ⟨u, hu, huy⟩ := hy'
    have huy' : u = y := by
      have h := congrArg Ψ huy
      rwa [hΨΦ u, hΨΦ y] at h
    rwa [huy'] at hu
  have hmem : ∀ y, y ∈ Φ ⁻¹' Metric.ball 0 r →
      (y ∈ U ↔ 0 < Φ y (lastCoord (n := n))) := by
    intro y hy
    have hyb : y ∈ Metric.ball x ρ := hWsub hy
    have h1 := hball y hyb
    rw [hval y]
    constructor
    · intro h; linarith [h1.mp h]
    · intro h; exact h1.mpr (by linarith)
  have hfront : ∀ y, y ∈ Φ ⁻¹' Metric.ball 0 r →
      (y ∈ frontier U ↔ Φ y (lastCoord (n := n)) = 0) := by
    intro y hy
    have hyb : y ∈ Metric.ball x ρ := hWsub hy
    have h1 := hfrontball y hyb
    rw [hval y]
    constructor
    · intro h; linarith [h1.mp h]
    · intro h; exact h1.mpr (by linarith)
  -- ⑨ 三个像集
  have hImW : Φ '' (Φ ⁻¹' Metric.ball 0 r) = Metric.ball 0 r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [Set.mem_preimage] using hz
    · intro hy
      have h1 : Φ (Ψ y) ∈ Metric.ball 0 r := by rw [hΦΨ y]; exact hy
      exact ⟨Ψ y, by simpa only [Set.mem_preimage] using h1, hΦΨ y⟩
  have hImU : Φ '' (U ∩ Φ ⁻¹' Metric.ball 0 r)
      = Metric.ball 0 r ∩ {y : EuclideanSpace ℝ (Fin n) |
          0 < y (lastCoord (n := n))} := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzU, hzW⟩, rfl⟩
      exact ⟨by simpa only [Set.mem_preimage] using hzW, (hmem z hzW).mp hzU⟩
    · rintro ⟨hyB, hyt⟩
      have hyW : Ψ y ∈ Φ ⁻¹' Metric.ball 0 r := by
        have h1 : Φ (Ψ y) ∈ Metric.ball 0 r := by rw [hΦΨ y]; exact hyB
        simpa only [Set.mem_preimage] using h1
      have hyU : Ψ y ∈ U := (hmem (Ψ y) hyW).mpr (by
        rw [hΦΨ y]; exact hyt)
      exact ⟨Ψ y, ⟨hyU, hyW⟩, hΦΨ y⟩
  have hImF : Φ '' (frontier U ∩ Φ ⁻¹' Metric.ball 0 r)
      = Metric.ball 0 r ∩ {y : EuclideanSpace ℝ (Fin n) |
          y (lastCoord (n := n)) = 0} := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzF, hzW⟩, rfl⟩
      exact ⟨by simpa only [Set.mem_preimage] using hzW, (hfront z hzW).mp hzF⟩
    · rintro ⟨hyB, hyt⟩
      have hyW : Ψ y ∈ Φ ⁻¹' Metric.ball 0 r := by
        have h1 : Φ (Ψ y) ∈ Metric.ball 0 r := by rw [hΦΨ y]; exact hyB
        simpa only [Set.mem_preimage] using h1
      have hyF : Ψ y ∈ frontier U := (hfront (Ψ y) hyW).mpr (by
        rw [hΦΨ y]; exact hyt)
      exact ⟨Ψ y, ⟨hyF, hyW⟩, hΦΨ y⟩
  -- ⑩ 开集与 `x ∈ W`
  have hWbdd : Bornology.IsBounded (Φ ⁻¹' Metric.ball 0 r) :=
    (Metric.isBounded_ball (x := x) (r := ρ)).subset hWsub
  have hWopen : IsOpen (Φ ⁻¹' Metric.ball 0 r) :=
    hΦcd.isOpen_preimage _ Metric.isOpen_ball
  have hxW : x ∈ Φ ⁻¹' Metric.ball 0 r := by
    have h1 : Φ x ∈ Metric.ball 0 r := by rw [hΦx]; exact Metric.mem_ball_self hr
    simpa only [Set.mem_preimage] using h1
  -- ⑪ `C^k` 正则性
  have hfd : Differentiable ℝ f := hfcd.differentiable (by
    simp [show k ≠ 0 by omega])
  have hflatten_cd : ContDiff ℝ (k : ℕ∞) (extGraphFlatten (n := n) f) :=
    contDiff_id.sub (hfcd.smul contDiff_const)
  have hunflatten_cd : ContDiff ℝ (k : ℕ∞) (extGraphUnflatten (n := n) f) :=
    contDiff_id.add (hfcd.smul contDiff_const)
  have hQcd : ContDiff ℝ (k : ℕ∞)
      (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    ContinuousLinearMap.contDiff (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hQscd : ContDiff ℝ (k : ℕ∞)
      (Q.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    ContinuousLinearMap.contDiff
      (Q.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hΦ₀cd : ContDiff ℝ (k : ℕ∞) Φ₀ := hflatten_cd.comp hQcd
  have hΦcd' : ContDiff ℝ (k : ℕ∞) Φ := hΦ₀cd.sub contDiff_const
  have hshiftcd : ContDiff ℝ (k : ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin n) => y + c) := contDiff_id.add contDiff_const
  have hΨcd' : ContDiff ℝ (k : ℕ∞) Ψ :=
    hQscd.comp (hunflatten_cd.comp hshiftcd)
  -- ⑫ 行列式
  have hk0' : ((k : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    simp [show k ≠ 0 by omega]
  have hdetFlat : ∀ z, (fderiv ℝ (extGraphFlatten (n := n) f) z).det = 1 :=
    fun z => ext_det_fderiv_extGraphFlatten_clm hfinv hfd z
  have hdetUnflat : ∀ z, (fderiv ℝ (extGraphUnflatten (n := n) f) z).det = 1 :=
    fun z => ext_det_fderiv_extGraphUnflatten hfinv hfd z
  have hderivΦ : ∀ y : EuclideanSpace ℝ (Fin n), fderiv ℝ Φ y
      = (fderiv ℝ (extGraphFlatten (n := n) f) (Q y)).comp
        (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
    intro y
    have hQd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) z) (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) y :=
      ContinuousLinearMap.hasFDerivAt _
    have hcompd : HasFDerivAt (extGraphFlatten (n := n) f ∘ fun z : EuclideanSpace ℝ (Fin n) =>
        (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) z)
        ((fderiv ℝ (extGraphFlatten (n := n) f) (Q y)).comp (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) y :=
      ((hflatten_cd.differentiable hk0' (Q y)).hasFDerivAt).comp y hQd
    have h4 : HasFDerivAt ((extGraphFlatten (n := n) f ∘ fun z : EuclideanSpace ℝ (Fin n) =>
        (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) z) - fun _ : EuclideanSpace ℝ (Fin n) => c)
        ((fderiv ℝ (extGraphFlatten (n := n) f) (Q y)).comp (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) - 0) y :=
      hcompd.sub (hasFDerivAt_const (x := y) c)
    rw [sub_zero] at h4
    have h3 : HasFDerivAt (fun z => extGraphFlatten (n := n) f (Q z) - c)
        ((fderiv ℝ (extGraphFlatten (n := n) f) (Q y)).comp (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) y := h4
    refine (h3.unique ?_).symm
    exact (((hflatten_cd.comp (ContinuousLinearMap.contDiff (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))).sub
      contDiff_const).differentiable hk0' y).hasFDerivAt
  have hderivΨ : ∀ y : EuclideanSpace ℝ (Fin n), fderiv ℝ Ψ y
      = (Q.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
        ((fderiv ℝ (extGraphUnflatten (n := n) f) (y + c)).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) := by
    intro y
    have hid : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z + c) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
      (hasFDerivAt_id y).add_const c
    have hunfd : HasFDerivAt (extGraphUnflatten (n := n) f)
        (fderiv ℝ (extGraphUnflatten (n := n) f) (y + c)) (y + c) :=
      (hunflatten_cd.differentiable hk0' (y + c)).hasFDerivAt
    have hcompd : HasFDerivAt (extGraphUnflatten (n := n) f ∘ fun z : EuclideanSpace ℝ (Fin n) => z + c)
        ((fderiv ℝ (extGraphUnflatten (n := n) f) (y + c)).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) y :=
      hunfd.comp y hid
    have h2 : HasFDerivAt ((Q.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘
        (extGraphUnflatten (n := n) f ∘ fun z : EuclideanSpace ℝ (Fin n) => z + c))
        ((Q.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
          ((fderiv ℝ (extGraphUnflatten (n := n) f) (y + c)).comp
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) y :=
      (ContinuousLinearMap.hasFDerivAt (Q.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).comp y hcompd
    refine (h2.unique ?_).symm
    exact (((hQscd.comp (hunflatten_cd.comp (contDiff_id.add contDiff_const))) :
      ContDiff ℝ (k : ℕ∞) Ψ).differentiable hk0' y).hasFDerivAt
  have hdetΦ : ∀ y, |(fderiv ℝ Φ y).det| = 1 := by
    intro y
    rw [hderivΦ y]
    exact ext_abs_det_comp_clm (by rw [hdetFlat (Q y)]; simp) (ext_abs_det_linearIsometryEquiv_chart Q)
  have hdetΨ : ∀ y, |(fderiv ℝ Ψ y).det| = 1 := by
    intro y
    rw [hderivΨ y]
    refine ext_abs_det_comp_clm ?_ ?_
    · exact ext_abs_det_linearIsometryEquiv_chart Q.symm
    · rw [ContinuousLinearMap.comp_id]
      rw [hdetUnflat (y + c)]
      simp
  -- ⑬ 各阶导数界
  have hΦon : ContDiffOn ℝ (k : ℕ∞) Φ Set.univ := hΦcd'.contDiffOn
  have hcomp_cont : ∀ (γ : MultiIndex n), γ.length ≤ k → ∀ (l : Fin n),
      Continuous (fun y => |iterDeriv (fun z => Φ z l) γ y|) := by
    intro γ hγ l
    have h1 : ContDiffOn ℝ ((0 : ℕ)) (fun y => iterDeriv (fun z => Φ z l) γ y) Set.univ :=
      ext_contDiffOn_iterDeriv_fin_phi isOpen_univ hΦon l γ 0 (by simpa using hγ)
    exact continuousOn_univ.mp h1.continuousOn.abs
  have hgcont : Continuous (fun y => ∑ γ ∈ listsUpTo (n := n) k,
      ∑ l : Fin n, |iterDeriv (fun z => Φ z l) γ y|) :=
    ExtCkChart.ext_continuous_finset_sum (fun γ hγ =>
      ExtCkChart.ext_continuous_finset_sum (fun l _ => hcomp_cont γ (mem_listsUpTo.mp hγ) l))
  obtain ⟨y₀, hy₀, hmax⟩ := (isCompact_closedBall x ρ).exists_isMaxOn
    ⟨x, Metric.mem_closedBall_self (le_of_lt hρ)⟩ hgcont.continuousOn
  refine ⟨⟨Φ ⁻¹' Metric.ball 0 r, r, Φ, Ψ, hr, hWopen, hWbdd, hxW, hΦx, hΨΦ, hΦΨ,
    hΦcd', hΨcd', hImW, hImU, hImF, hmem, hfront, hdetΦ, hdetΨ,
    ∑ γ ∈ listsUpTo (n := n) k, ∑ l : Fin n, |iterDeriv (fun z => Φ z l) γ y₀|,
    Finset.sum_nonneg (fun γ _ => Finset.sum_nonneg (fun l _ => abs_nonneg _)),
    ?_⟩⟩
  intro γ hγ1 hγ2 l y hy
  have hycl : y ∈ Metric.closedBall x ρ :=
    Metric.ball_subset_closedBall (hWsub hy)
  have h1 : |iterDeriv (fun z => Φ z l) γ y|
      ≤ ∑ l' : Fin n, |iterDeriv (fun z => Φ z l') γ y| :=
    Finset.single_le_sum (f := fun l' : Fin n => |iterDeriv (fun z => Φ z l') γ y|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ l)
  have h2 : (∑ l' : Fin n, |iterDeriv (fun z => Φ z l') γ y|)
      ≤ ∑ γ' ∈ listsUpTo (n := n) k, ∑ l' : Fin n,
          |iterDeriv (fun z => Φ z l') γ' y| :=
    Finset.single_le_sum
      (f := fun γ' : MultiIndex n => ∑ l' : Fin n, |iterDeriv (fun z => Φ z l') γ' y|)
      (fun i _ => Finset.sum_nonneg (fun l' _ => abs_nonneg _))
      (mem_listsUpTo.mpr hγ2)
  have hmax' : (∑ γ' ∈ listsUpTo (n := n) k, ∑ l' : Fin n,
      |iterDeriv (fun z => Φ z l') γ' y|)
      ≤ ∑ γ' ∈ listsUpTo (n := n) k, ∑ l' : Fin n,
          |iterDeriv (fun z => Φ z l') γ' y₀| := hmax hycl
  exact le_trans h1 (le_trans h2 hmax')

/-! ## 二、复合弱导数（任务 2）

用 §一的 `C^k` 拉平卡 + `S04k` 的复合估计，得 `u∘Φ` 与 `u∘Ψ` 的 `W^{k,p}` 归属
与显式链式法则（`proposition:ch05-复合Wkp` 在本文件拉平卡上的实例）。

两个方向都是 `ext_exists_wkpENormLoc_comp_le_kck` 的**直接实例化**：
卡的正向用于拉回（`u ↦ u∘Φ`）、卡的逆用于推前（`u ↦ u∘Ψ`）。 -/

namespace ExtCkChart

set_option maxHeartbeats 2000000 in
/-- **拉回**：`u ∈ W^{k,p}(B(0,r))` 时 `u∘Φ_i ∈ W^{k,p}(W_i)`，且半范数
`≤ (项数)·(1+M+⋯+M^k)·‖u‖`（常数 `M` 只依赖于卡，与 `u` 无关）。 -/
theorem exists_comp_memWkp {n : ℕ} [NeZero n] {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hk : 1 ≤ k) (C : ExtCkChart (n := n) k U x)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemWkpOn p k (Metric.ball 0 C.r) u),
        ∃ hcomp : extMemWkpOnLoc p k C.W (fun y => u (C.toFun y)),
          wkpENormLoc p k C.W (fun y => u (C.toFun y)) hcomp
            ≤ ENNReal.ofReal (extCompConstK n k M)
                * wkpENorm p k (Metric.ball 0 C.r) u hu := by
  obtain ⟨M, hM0, hM⟩ := C.deriv_bound
  refine ⟨M, hM0, fun u hu => ?_⟩
  obtain ⟨hcomp, hle⟩ :=
    ext_exists_wkpENormLoc_comp_le_kck hk C.toOpenPartialHomeomorph C.contDiffOn_toFun
      (C.contDiffOn_one_invFun hk) (fun y hy => C.abs_det_fderiv_symm_le_one hy) (by simp)
      C.volume_target_ne_top hp1 hp hu hM0 hM
  refine ⟨hcomp, ?_⟩
  refine hle.trans (le_of_eq ?_)
  rw [ENNReal.one_rpow, one_mul]
  rfl

set_option maxHeartbeats 2000000 in
/-- **推前**：`u ∈ W^{k,p}(W_i)` 时 `u∘Ψ_i ∈ W^{k,p}(B(0,r))`，半范数不增大。

对卡的**逆** `Ψ_i` 应用 `ext_exists_wkpENormLoc_comp_le_kck`：它的 `source` 是 `B(0,r)`、
`target` 是 `W_i`；所需的 `volume W_i < ⊤` 由 `W_bounded` 提供，导数界由
`exists_deriv_bound_on_compact`（取 `s = closedBall 0 r ⊇ B(0,r)`）提供。 -/
theorem exists_comp_memWkp_symm {n : ℕ} [NeZero n] {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hk : 1 ≤ k) (C : ExtCkChart (n := n) k U x)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemWkpOn p k C.W u),
        ∃ hcomp : extMemWkpOnLoc p k (Metric.ball 0 C.r) (fun y => u (C.invFun y)),
          wkpENormLoc p k (Metric.ball 0 C.r) (fun y => u (C.invFun y)) hcomp
            ≤ ENNReal.ofReal (extCompConstK n k M) * wkpENorm p k C.W u hu := by
  classical
  obtain ⟨M, hM0, hM⟩ :=
    exists_deriv_bound_on_compact (n := n) C.contDiff_invFun
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) C.r)
      ⟨_, Metric.mem_closedBall_self (le_of_lt C.r_pos)⟩
  refine ⟨M, hM0, fun u hu => ?_⟩
  have hsymmcd : ContDiffOn ℝ (k : ℕ∞)
      ((C.toOpenPartialHomeomorph.symm : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      C.toOpenPartialHomeomorph.symm.source :=
    (C.contDiff_invFun.of_le le_rfl).contDiffOn
  have hsymmsymm : ContDiffOn ℝ 1
      ((C.toOpenPartialHomeomorph.symm.symm : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      C.toOpenPartialHomeomorph.symm.target := by
    rw [OpenPartialHomeomorph.symm_symm]
    exact C.contDiffOn_one_toFun hk
  have hdet : ∀ y ∈ C.toOpenPartialHomeomorph.symm.symm.source,
      ENNReal.ofReal |(fderiv ℝ ((C.toOpenPartialHomeomorph.symm.symm :
        OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y).det| ≤ 1 := by
    rw [OpenPartialHomeomorph.symm_symm]
    intro y hy
    exact C.abs_det_fderiv_toFun_le_one hy
  have hfin : volume C.toOpenPartialHomeomorph.symm.target ≠ ⊤ := by
    rw [show C.toOpenPartialHomeomorph.symm.target = C.W from rfl]
    exact C.volume_source_ne_top
  have hMM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (y : EuclideanSpace ℝ (Fin n)),
        y ∈ C.toOpenPartialHomeomorph.symm.source →
        |iterDeriv (fun z => (C.toOpenPartialHomeomorph.symm :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z l) γ y| ≤ M := by
    intro γ h1 h2 l y hy
    exact hM γ h1 h2 l y (Metric.ball_subset_closedBall hy)
  obtain ⟨hcomp, hle⟩ :=
    ext_exists_wkpENormLoc_comp_le_kck hk C.toOpenPartialHomeomorph.symm hsymmcd hsymmsymm
      hdet (by simp) hfin hp1 hp hu hM0 hMM
  refine ⟨hcomp, ?_⟩
  refine hle.trans (le_of_eq ?_)
  rw [ENNReal.one_rpow, one_mul]
  rfl

set_option maxHeartbeats 2000000 in
/-- **显式链式法则**：`u∘Φ_i` 的 `α` 阶弱导数由 Faà di Bruno 式
`compWkpJet (wkpRep hu) Φ_i α` 给出（`S04k` 的 `extCompJetKck` 的 `jet`）。 -/
theorem exists_comp_jet {n : ℕ} [NeZero n] {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hk : 1 ≤ k) (C : ExtCkChart (n := n) k U x)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k (Metric.ball 0 C.r) u) :
    ∃ hcomp : extMemWkpOnLoc p k C.W (fun y => u (C.toFun y)),
      ∀ (α : MultiIndex n), α.length ≤ k →
        (extWkpJetOf hcomp).jet α
          =ᵐ[volume.restrict C.W]
            compWkpJet (wkpRep hu) (⇑C.toOpenPartialHomeomorph) α := by
  obtain ⟨M, hM0, hM⟩ := C.deriv_bound
  have hdetC : ∀ y ∈ C.toOpenPartialHomeomorph.symm.source,
      ENNReal.ofReal |(fderiv ℝ ((C.toOpenPartialHomeomorph.symm :
        OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y).det| ≤ 1 :=
    fun y hy => C.abs_det_fderiv_symm_le_one hy
  have hMs : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (y : EuclideanSpace ℝ (Fin n)), y ∈ C.toOpenPartialHomeomorph.source →
        |iterDeriv (fun z => (C.toOpenPartialHomeomorph :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z l) γ y| ≤ M :=
    fun γ h1 h2 l y hy => hM γ h1 h2 l y hy
  refine ⟨(extCompJetKck hk C.toOpenPartialHomeomorph C.contDiffOn_toFun
    (C.contDiffOn_one_invFun hk) hdetC (by simp)
    C.volume_target_ne_top hp1 hp hu hM0 hMs).extMemWkpOnLoc, fun α hα => ?_⟩
  exact ExtWkpJet.eq_jet C.W_open hp1 (extWkpJetOf _)
    (extCompJetKck hk C.toOpenPartialHomeomorph C.contDiffOn_toFun
      (C.contDiffOn_one_invFun hk) hdetC (by simp)
      C.volume_target_ne_top hp1 hp hu hM0 hMs) α hα

end ExtCkChart

/-! ## 三、回接 §5.5：状态与剩余缺口

### 3.1 已可用（供 §5.5 Step 5 的前提）

* **拉平卡的 `C^k` 双向正则性**：`ExtCkChart.contDiff_toFun`、
  `ExtCkChart.contDiff_invFun`（即 `Φ_i`、`Ψ_i` 都是 `C^k`）；
* **`|det DΦ_i| = |det DΨ_i| = 1`**（`det_toFun`、`det_invFun`）；
* **各阶导数界**（`deriv_bound`，即笔记第 148 行的 `M_i`）；
* **复合**：`u ∈ W^{k,p}(B(0,r)) ⇒ u∘Φ ∈ W^{k,p}(W)`（`exists_comp_memWkp`）、
  `u ∈ W^{k,p}(W) ⇒ u∘Ψ ∈ W^{k,p}(B(0,r))`（`exists_comp_memWkp_symm`），
  均带与 `u` 无关的半范数估计；显式链式法则为
  `compWkpJet (wkpRep hu) Φ α`（`S04k` 的 `extCompJetKck`）；
* `S05h_KderTrace` 已给出 `T_k⁺ v_i = 0` 的分析内核
  （`tendsto_eLpNorm_iterDeriv_comp`、`ext_iterDeriv_comp_eq_sum_chart`）；
  `S05j_Sup` 已给出 `i = 0` 的内部片。

### 3.2 卡点（一个，两项共用）

笔记 Step 5 的 `v_i := (ζ_i u)∘Ψ_i` 定义在**半空间片** `B_i⁺ = Φ_i(W_i ∩ U)` 上，
其中 `ζ_i u ∈ W^{k,p}(U ∩ W_i)`（笔记载体 `extMemWkpOnLoc p k U`）。把
`proposition:ch05-复合Wkp` 用到它上面，需要的输入是

    MemWkpOn p k (U ∩ W_i) (ζ_i u)              （全空间载体，Ω = U ∩ W_i）

而 §一、§二 能给出的是

    MemWkpOn p k C.W u  ⇒  MemWkpOn p k (ball 0 C.r) (u∘Ψ)

（以及拉回方向），两个方向都不是所需的：`ζ_i u` 只在 `U` 上有意义，
其支集**跨过 `∂U`**（`tsupport ζ_i ⊆ W_i`，但 `∂U ∩ W_i ≠ ∅`），故零延拓后在全空间
弱导数意义下不属于 `W^{k,p}`；而 `MemWkpOn p k (U ∩ W_i)` 比局部载体
`extMemWkpOnLoc p k U` 强，库里没有这条桥（`S00_Carrier` 的桥要求
`tsupport u ⊆ U`，此处不成立）。

**因此**：要接上 §5.5 第 2、3 项，还差一条「**局部载体的推前**」：

    u ∈ extMemWkpOnLoc p k (U ∩ W_i) u、 ζ ∈ C_c^∞(W_i)
      ⇒ (ζ·u)∘Ψ_i ∈ extMemWkpOnLoc p k (B_i⁺)，且带显式链式法则与范数估计。

这正是 `S04r_HalfComp.lean` §5.2 记下的未交付主定理 `ext_exists_comp_loc_le_k`。
本文件 §一、§二 是它的**前置**（`C^k` 卡与卡上的复合估计），不是它的替代；
它的证明路线与已备砖块见 `S04r` §5.2–§5.3。
-/

end LeanProject.PDE
