import MathNote.PDE.WeakDeriv.WeakDerivOn
import MathNote.PDE.WeakDeriv.Uniqueness
import MathNote.PDE.Approximation.Approximation

/-!
# 局部 Sobolev 理论的地基（一）：开集上的变分法基本引理

对应 LaTeX：`Chapter-05/section-02.tex` 中 `proposition:ch05-Winftyp` 的 (1)
（`W^{∞,p}(Ω)` 的完备性）所依赖的底层工具。

## 为什么需要这一层

`WeakDeriv/WeakDerivOn.lean` 定义的**开集上的局部弱导数**

`extHasWeakDerivOn u g Ω i := ∀ φ, C^∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
  ∫ u ∂ᵢφ = -∫ g φ`

只对「支集落在 `Ω` 内」的试验函数提出要求。`Uniqueness.lean` 的变分法基本引理
`ae_eq_zero_of_forall_integral_mul_eq_zero` 要求 `g` 在**全空间**上局部可积，
不能直接用于局部弱导数（例如 `g(x) = 1/x` 在 `Ω = (0,1)` 上局部可积，
但 `g · 1_Ω` 在 `0` 附近不可积），因此局部弱导数的 a.e. 唯一性
不能由它直接得到。

本文件证明**局部版本**：

* `ext_ae_eq_zero_of_forall_integral_mul_eq_zero`：开集 `Ω` 上局部可积的函数
  若与一切支集落在 `Ω` 内的试验函数积分为零，则它在 `Ω` 上 a.e. 为零。
* `extHasWeakDerivOn.ae_eq_restrict`：同方向的局部弱导数在 `Ω` 上 a.e. 唯一。

## 证明路线

1. 对每个 `x ∈ Ω` 取紧球 `K = closedBall x (ε/2) ⊆ Ω`，用
   `exists_smoothPartitionOfUnity_compact` 取光滑截断 `ζ`：`ζ ≡ 1` 于 `K` 的邻域、
   `tsupport ζ ⊆ Ω`。
2. `ζ · g` 在**全空间**上局部可积（`ext_locallyIntegrable_mul_of_locallyIntegrableOn`），
   且与一切试验函数积分为零（把试验函数 `ψ` 换成 `ζ · ψ`），
   故由全局基本引理 `ζ · g =ᵐ 0`，从而 `g` 在 `K` 附近 a.e. 为零。
3. 于是每点有一个 `g` 在其上 a.e. 为零的开邻域；由第二可数性
   （`isOpen_sUnion_countable`）取出**可数**子覆盖，再用可数交
   `ae_all_iff` 拼起来。
-/

open MeasureTheory
open scoped Topology ENNReal

set_option linter.style.haveILetI false

namespace LeanProject.PDE

variable {n : ℕ}

/-- **局部变分法基本引理**：若 `g` 在开集 `Ω` 上局部可积，且与一切支集落在 `Ω`
之内的光滑紧支撑函数的积分为零，则 `g` 在 `Ω` 上几乎处处为零。

证明见文件开头的路线说明。注意假设只是 `LocallyIntegrableOn g Ω`（不是全局局部可积），
这正是局部弱导数层所需的形式。 -/
theorem ext_ae_eq_zero_of_forall_integral_mul_eq_zero
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hg : LocallyIntegrableOn g Ω)
    (h : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ω → ∫ x, g x * φ x = 0) :
    g =ᵐ[volume.restrict Ω] 0 := by
  classical
  -- 第一步：每点附近有开邻域，`g` 在其上 a.e. 为零
  have hlocal : ∀ x ∈ Ω, ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ g =ᵐ[volume.restrict U] 0 := by
    intro x hx
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hΩ x hx
    have hε2 : (0 : ℝ) < ε / 2 := by linarith
    have hK : IsCompact (Metric.closedBall x (ε / 2)) := isCompact_closedBall x (ε / 2)
    have hKsub : Metric.closedBall x (ε / 2) ⊆ Ω :=
      (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hεsub
    obtain ⟨V, hVo, hKV, hVcl, ζ, hζcd, hζc, hζs, -, -, hζV⟩ :=
      exists_smoothPartitionOfUnity_compact hΩ hK hKsub
    refine ⟨V, hVo, hKV (Metric.mem_closedBall_self hε2.le), ?_, ?_⟩
    · exact Set.Subset.trans subset_closure hVcl
    · -- `ζ · g` 在全空间上局部可积，且与一切试验函数积分为零
      have hLI : LocallyIntegrable (fun y => ζ y * g y) volume :=
        ext_locallyIntegrable_mul_of_locallyIntegrableOn hg hζcd hζs
      have hzero : (fun y => ζ y * g y) =ᵐ[volume] 0 := by
        refine ae_eq_zero_of_forall_integral_mul_eq_zero hLI ?_
        intro ψ hψ hψc
        have hψ' : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => ζ y * ψ y) := hζcd.mul hψ
        have hψc' : HasCompactSupport (fun y => ζ y * ψ y) := hζc.mul_right (f' := ψ)
        have hψs' : tsupport (fun y => ζ y * ψ y) ⊆ Ω :=
          (ext_tsupport_mul_subset_left (A := ψ) (ψ := ζ)).trans hζs
        have h0 := h (fun y => ζ y * ψ y) hψ' hψc' hψs'
        rw [show (∫ y, (ζ y * g y) * ψ y) = ∫ y, g y * (ζ y * ψ y) from
          integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)]
        exact h0
      have hrestrict : (fun y => ζ y * g y) =ᵐ[volume.restrict V] 0 :=
        ae_mono Measure.restrict_le_self hzero
      filter_upwards [hrestrict, ae_restrict_mem hVo.measurableSet] with y hy hyV
      have h1 : ζ y * g y = 0 := hy
      rw [hζV y hyV, one_mul] at h1
      exact h1
  -- 第二步：可数子覆盖
  set S : Set (Set (EuclideanSpace ℝ (Fin n))) :=
    {U | IsOpen U ∧ U ⊆ Ω ∧ g =ᵐ[volume.restrict U] 0} with hS
  obtain ⟨T, hTc, hTS, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable S (fun U hU => hU.1)
  have hcover : ⋃₀ T = Ω := by
    rw [hTU]
    refine Set.Subset.antisymm (Set.sUnion_subset fun U hU => hU.2.1) ?_
    intro x hx
    obtain ⟨U, hUo, hxU, hUsub, hUae⟩ := hlocal x hx
    exact Set.mem_sUnion.mpr ⟨U, ⟨hUo, hUsub, hUae⟩, hxU⟩
  -- 第三步：可数交拼起来
  haveI : Countable T := hTc.to_subtype
  have key : ∀ᵐ x ∂volume, x ∈ Ω → g x = 0 := by
    have hall : ∀ᵐ x ∂volume, ∀ U : T, x ∈ (U : Set (EuclideanSpace ℝ (Fin n))) → g x = 0 := by
      rw [ae_all_iff]
      intro U
      have h1 : g =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] 0 := (hTS U.2).2.2
      exact (ae_restrict_iff' (hTS U.2).1.measurableSet).mp h1
    filter_upwards [hall] with x hx hxΩ
    have hxU : x ∈ ⋃₀ T := by rw [hcover]; exact hxΩ
    obtain ⟨U, hUT, hxU'⟩ := Set.mem_sUnion.mp hxU
    exact hx ⟨U, hUT⟩ hxU'
  exact (ae_restrict_iff' hΩ.measurableSet).mpr key

/-- **局部弱导数的 a.e. 唯一性**：若 `g₁`、`g₂` 都是 `u` 沿 `i` 方向在开集 `Ω` 上的
局部弱导数，且二者都在 `Ω` 上局部可积，则它们在 `Ω` 上几乎处处相等。 -/
theorem extHasWeakDerivOn.ae_eq_restrict {u g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {i : Fin n}
    (h₁ : extHasWeakDerivOn u g₁ Ω i) (h₂ : extHasWeakDerivOn u g₂ Ω i)
    (hl₁ : LocallyIntegrableOn g₁ Ω) (hl₂ : LocallyIntegrableOn g₂ Ω) :
    g₁ =ᵐ[volume.restrict Ω] g₂ := by
  have hzero : (fun x => g₁ x - g₂ x) =ᵐ[volume.restrict Ω] 0 := by
    refine ext_ae_eq_zero_of_forall_integral_mul_eq_zero hΩ (hl₁.sub hl₂) ?_
    intro φ hφ hc hsub
    have h1 := h₁ φ hφ hc hsub
    have h2 := h₂ φ hφ hc hsub
    have hi1 : Integrable (fun x => g₁ x * φ x) :=
      ext_integrable_mul_of_locallyIntegrableOn hl₁ hφ hc hsub
    have hi2 : Integrable (fun x => g₂ x * φ x) :=
      ext_integrable_mul_of_locallyIntegrableOn hl₂ hφ hc hsub
    have hpt : (fun x => (g₁ x - g₂ x) * φ x)
        = fun x => g₁ x * φ x - g₂ x * φ x := by
      funext x; ring
    rw [hpt, integral_sub hi1 hi2]
    linarith
  filter_upwards [hzero] with x hx
  have hx' : g₁ x - g₂ x = 0 := hx
  linarith

end LeanProject.PDE
