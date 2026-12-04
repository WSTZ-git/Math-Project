import MathNote.PDE.WeakDeriv.LocalFundLemma

/-!
# 局部 Sobolev 理论的地基（二）：迭代局部弱导数的唯一性

对应 LaTeX：`Chapter-05/section-02.tex` 中 `proposition:ch05-Winftyp` 的 (1)
所依赖的底层工具。

本文件在 `WeakDeriv/LocalFundLemma.lean` 的局部变分法基本引理之上，
证明 `WeakDerivOn.lean` 的**迭代**局部弱导数 `extHasWeakDerivMultiOn` 的唯一性。

## 为什么需要几种强弱不同的唯一性

`extHasWeakDerivMultiOn u is g Ω` 是一个纯「分布意义」的谓词，**不含任何可积性假设**。
因此不能期望「两个 `is` 阶局部弱导数 a.e. 相等」无条件成立（积分在不可积时取值为 `0`，
恒等式会失去信息）。本文件给出三层结论：

* `extHasWeakDerivMultiOn.integral_eq`：**无条件**——两个 `is` 阶局部弱导数与一切
  支集在 `Ω` 内的试验函数的积分相同（「作为分布相等」）。证明是对多指标长度的归纳：
  关键一步是把 `∫ g φ = -∫ h ∂ᵢφ` 中的 `∂ᵢφ` 当作新的试验函数用归纳假设。
* `extHasWeakDerivOn.congr_restrict`：局部弱导数只依赖 `u`、`g` 在 `Ω` 上的 a.e. 类。
* `extHasWeakDerivMultiOn.ae_eq_restrict`：**需要两个函数在 `Ω` 上局部可积**——此时
  「作为分布相等」升级为 `=ᵐ[volume.restrict Ω]`。

注意：`extHasWeakDerivMultiOn` 的 `[]` 阶（即 `g = u`）是**函数相等**而非 a.e. 相等，
所以迭代层不能沿分布相等搬运；搬运只在**单步**（`extHasWeakDerivOn`）层面成立。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 分布意义下的唯一性 -/

/-- **迭代局部弱导数的分布唯一性**：若 `g₁`、`g₂` 都是 `u` 在开集 `Ω` 上的 `is` 阶
局部弱导数，则它们与一切支集落在 `Ω` 内的光滑紧支撑函数的积分相同。

不需要任何可积性假设。 -/
theorem extHasWeakDerivMultiOn.integral_eq {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    ∀ {is : MultiIndex n} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ},
      extHasWeakDerivMultiOn u is g₁ Ω → extHasWeakDerivMultiOn u is g₂ Ω →
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
        HasCompactSupport φ → tsupport φ ⊆ Ω → ∫ x, g₁ x * φ x = ∫ x, g₂ x * φ x := by
  intro is
  induction is with
  | nil =>
      rintro g₁ g₂ h₁ h₂ φ hφ hc hsub
      have e1 : g₁ = u := h₁
      have e2 : g₂ = u := h₂
      rw [e1, e2]
  | cons i is ih =>
      rintro g₁ g₂ h₁ h₂ φ hφ hc hsub
      obtain ⟨h₁', hh₁, hg₁⟩ := h₁
      obtain ⟨h₂', hh₂, hg₂⟩ := h₂
      have hd : ContDiff ℝ (↑(⊤ : ℕ∞))
          (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
        ext_contDiff_fderiv_apply hφ _
      have hdc : HasCompactSupport
          (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
        hasCompactSupport_fderiv_apply hc _
      have hds : tsupport (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) ⊆ Ω :=
        (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hsub
      have hih := ih hh₁ hh₂ _ hd hdc hds
      have e1 := hg₁ φ hφ hc hsub
      have e2 := hg₂ φ hφ hc hsub
      linarith

/-- 沿「在 `Ω` 上与一切试验函数的积分相同」的关系搬运**单步**局部弱导数（`u` 槽）。 -/
theorem extHasWeakDerivOn.congr_of_integral_eq {u₁ u₂ g : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {i : Fin n}
    (hu : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ω → ∫ x, u₁ x * φ x = ∫ x, u₂ x * φ x)
    (h : extHasWeakDerivOn u₁ g Ω i) : extHasWeakDerivOn u₂ g Ω i := by
  intro φ hφ hc hsub
  have hd : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
    ext_contDiff_fderiv_apply hφ _
  have hdc : HasCompactSupport (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
    hasCompactSupport_fderiv_apply hc _
  have hds : tsupport (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hsub
  rw [← hu _ hd hdc hds]
  exact h φ hφ hc hsub

/-! ## a.e. 意义下的唯一性 -/

/-- 两个在 `Ω` 上 a.e. 相等的函数，与任一「支集落在 `Ω` 内」的函数的积分相同。 -/
theorem ext_integral_congr_ae_restrict {f₁ f₂ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : f₁ =ᵐ[volume.restrict Ω] f₂)
    (hψ : ∀ x ∉ Ω, ψ x = 0) :
    ∫ x, f₁ x * ψ x = ∫ x, f₂ x * ψ x := by
  have h1 : ∫ x, f₁ x * ψ x = ∫ x in Ω, f₁ x * ψ x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [hψ x hx])).symm
  have h2 : ∫ x, f₂ x * ψ x = ∫ x in Ω, f₂ x * ψ x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [hψ x hx])).symm
  rw [h1, h2]
  exact integral_congr_ae (h.mul (Filter.EventuallyEq.refl _ ψ))

/-- **局部弱导数只依赖 `u`、`g` 在 `Ω` 上的 a.e. 类**。 -/
theorem extHasWeakDerivOn.congr_restrict {u₁ g₁ u₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {i : Fin n}
    (hu : u₁ =ᵐ[volume.restrict Ω] u₂) (hg : g₁ =ᵐ[volume.restrict Ω] g₂)
    (h : extHasWeakDerivOn u₁ g₁ Ω i) : extHasWeakDerivOn u₂ g₂ Ω i := by
  intro φ hφ hc hsub
  have hψ : ∀ x ∉ Ω, φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hcon => hx (hsub hcon))
  have hψ' : ∀ x ∉ Ω, (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
    intro x hx
    have hsupp : tsupport (fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) ⊆ Ω :=
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hsub
    by_contra hne
    exact hx (hsupp (subset_tsupport _ (by simpa [Function.mem_support] using hne)))
  rw [← ext_integral_congr_ae_restrict hu hψ', ← ext_integral_congr_ae_restrict hg hψ]
  exact h φ hφ hc hsub

/-- **迭代局部弱导数的 a.e. 唯一性**（需要两个函数在 `Ω` 上局部可积）。 -/
theorem extHasWeakDerivMultiOn.ae_eq_restrict {u g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {is : MultiIndex n}
    (h₁ : extHasWeakDerivMultiOn u is g₁ Ω) (h₂ : extHasWeakDerivMultiOn u is g₂ Ω)
    (hl₁ : LocallyIntegrableOn g₁ Ω) (hl₂ : LocallyIntegrableOn g₂ Ω) :
    g₁ =ᵐ[volume.restrict Ω] g₂ := by
  have hzero : (fun x => g₁ x - g₂ x) =ᵐ[volume.restrict Ω] 0 := by
    refine ext_ae_eq_zero_of_forall_integral_mul_eq_zero hΩ (hl₁.sub hl₂) ?_
    intro φ hφ hc hsub
    have h12 := extHasWeakDerivMultiOn.integral_eq h₁ h₂ φ hφ hc hsub
    have hi1 : Integrable (fun x => g₁ x * φ x) :=
      ext_integrable_mul_of_locallyIntegrableOn hl₁ hφ hc hsub
    have hi2 : Integrable (fun x => g₂ x * φ x) :=
      ext_integrable_mul_of_locallyIntegrableOn hl₂ hφ hc hsub
    have hpt : (fun x => (g₁ x - g₂ x) * φ x)
        = fun x => g₁ x * φ x - g₂ x * φ x := by
      funext x; ring
    rw [hpt, integral_sub hi1 hi2, h12, sub_self]
  filter_upwards [hzero] with x hx
  have hx' : g₁ x - g₂ x = 0 := hx
  linarith

end LeanProject.PDE
