import MathNote.PDE.Fourier.FourierHs

/-!
# `H^s` 的 Hilbert 结构与 `C_c^∞` 稠密性

对应 LaTeX：`Chapter-05/section-08.tex`
（`theorem:ch05-Hs基本性质` 的 (iii) 与 `theorem:ch05-Hs稠密`）。

本库用 mathlib 的 bundled 空间 `BesselPotentialSpace E ℂ s 2`（记作 `H^{s,2}`）承载
`H^s` 的范数/Hilbert 结构：
* `toLp : H^{s,2} → L²` 正是 LaTeX 的 `Φ_s : u ↦ w_s 𝓕u`；
* `BesselPotentialSpace.toLpₗᵢ` 是**线性等距同构**（`≃ₗᵢ[ℂ]`），即 LaTeX 的等距同构；
* `CompleteSpace` 与 `InnerProductSpace ℂ` 实例由 `toLpₗᵢ` 搬运，即 LaTeX 的完备性与内积公式。

`memHs`（分布层面的谓词）与 bundled 空间的关系由
`memHs_iff_exists_hspace` 给出：`memHs s f ↔ ∃ u : H^{s,2}, u.toDistr = f`。

稠密性 `theorem:ch05-Hs稠密`（`schwartz_dense_memHs`）的证明：
`toLpₗᵢ` 把 `H^s` 等距送到 `L²`，而 `L²` 中 Schwartz 函数稠密
（`SchwartzMap.denseRange_toLpCLM`）；取 `v := ofLp s ψ`（`ψ` 为逼近 `u.toLp` 的
Schwartz 函数），则 `v.toDistr = besselPotential (-s) ψ`，它仍是 Schwartz 函数
（Fourier 乘子 `(1+‖ξ‖²)^{-s/2}` 保持 Schwartz 空间，
`TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq`）。
-/

open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace LeanProject.PDE

/-- 打包的 `H^s(ℝⁿ)`（`p = 2`）：mathlib 的 Bessel 位势空间。 -/
abbrev HSpace (n : ℕ) (s : ℝ) :=
  BesselPotentialSpace (EuclideanSpace ℝ (Fin n)) ℂ s 2

variable {n : ℕ}

/-- **`memHs` 与 bundled `H^{s,2}` 的桥**：分布 `f` 属于 `H^s` 当且仅当它是某个
bundled 元素 `u : H^{s,2}` 的底层分布 `u.toDistr`。 -/
theorem memHs_iff_exists_hspace {s : ℝ} {f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} :
    memHs s f ↔ ∃ u : HSpace n s, u.toDistr = f := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨⟨f, g, hg⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u.toLp, u.bessel_toDistr_eq_toLp⟩

/-- **`theorem:ch05-Hs基本性质` (iii)（等距同构部分）**：
存在线性等距同构 `Φ : H^{s} → L²`，且 `Φ u = u.toLp = w_s 𝓕u`。

这正是 LaTeX 的 `Φ_s : u ↦ w_s û`；`BesselPotentialSpace.toLpₗᵢ` 即此同构。 -/
theorem memHs_isometric_isomorphism (s : ℝ) :
    ∃ Φ : HSpace n s ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∀ u : HSpace n s, Φ u = u.toLp :=
  ⟨BesselPotentialSpace.toLpₗᵢ _ _ s 2, fun _ => rfl⟩

/-- **`theorem:ch05-Hs基本性质` (iii)（内积公式）**：
bundled `H^s` 的内积就是 `L²` 中 `Φ_s` 像的内积，即
`⟨u,v⟩_{H^s} = ∫ w_s² û \overline{w_s² v̂}`。 -/
theorem memHs_inner_eq (s : ℝ) (u v : HSpace n s) :
    inner ℂ u v = inner ℂ u.toLp v.toLp := rfl

/-- **`theorem:ch05-Hs基本性质` (iii)（完备性）**：`H^s` 是完备的（因而是 Hilbert 空间）。 -/
instance memHs_completeSpace (s : ℝ) : CompleteSpace (HSpace n s) := inferInstance

/-- **`theorem:ch05-Hs稠密`**：Schwartz 函数（从而 `C_c^∞`）在 `H^s(ℝⁿ)` 中稠密。

对每个 `u : H^{s,2}` 与 `ε > 0`，存在 Schwartz 函数 `φ` 与 `v : H^{s,2}`，
使 `v` 的底层分布就是 `φ`（即 `v` 是 `φ` 在 `H^s` 中的类），且 `‖u - v‖ < ε`。 -/
theorem schwartz_dense_memHs (s : ℝ) (u : HSpace n s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (v : HSpace n s),
      v.toDistr = (φ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) ∧ ‖u - v‖ < ε := by
  classical
  -- `L²` 中 Schwartz 函数稠密
  obtain ⟨ψ, hψ⟩ := Metric.denseRange_iff.mp
    (SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2) (μ := volume)
      (E := EuclideanSpace ℝ (Fin n)) ENNReal.ofNat_ne_top) u.toLp ε hε
  -- 取 `v = ofLp s ψ`，则 `v.toLp = ψ`
  refine ⟨SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ : EuclideanSpace ℝ (Fin n) => (((1 + ‖ξ‖ ^ 2 : ℝ) ^ (-s / 2) : ℝ) : ℂ)) ψ,
    BesselPotentialSpace.ofLp s (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
    ?_, ?_⟩
  · -- 底层分布的计算：`besselPotential (-s) ψ` 正是 Fourier 乘子作用在 `ψ` 上
    rw [BesselPotentialSpace.toDistr_ofLp]
    rw [TemperedDistribution.besselPotential]
    simp only [Lp.toTemperedDistribution_toLp_eq]
    rw [TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq (by fun_prop)]
  · -- 范数：`toLp` 是等距
    have h1 : ‖u - BesselPotentialSpace.ofLp s
        (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))‖
        = ‖u.toLp - (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))‖ := by
      rw [← BesselPotentialSpace.norm_toLp_eq
        (u - BesselPotentialSpace.ofLp s
          (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))))]
      rfl
    rw [h1]
    have h2 : dist u.toLp (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) < ε := by
      simpa [dist_comm] using hψ
    rwa [dist_eq_norm] at h2

end LeanProject.PDE
