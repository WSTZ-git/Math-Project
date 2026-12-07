import MathNote.PDE.Ch05.S08b_FourierHk
import MathNote.PDE.Fourier.HsHilbert

/-!
# 第 5 章 §8 附加课题（续）：实数阶 Sobolev 空间 `H^s`

对应 LaTeX：`Chapter-05/section-08.tex` 第 625–715 行。

* `definition:ch05-Hs`（629–635）→ `MemHsDist`、`MemHsDist.iff_weight`、`hsLp`、`hsNorm`
* `theorem:ch05-H0`（640–645）→ `hsZero`、`hsLp_zero`、`hsZero_norm`
* `theorem:ch05-Hs稠密`（677–715）→ `hs_cc_infty_subset`、`hs_dense`
* `theorem:ch05-Hs基本性质`(iii)（663–666）→ `hs_isometric_isomorphism`、`hs_inner_eq`
-/

open MeasureTheory Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## `definition:ch05-Hs`（LaTeX 629–635） -/

/-- **`H^s(ℝⁿ)`（分布层面）**（`definition:ch05-Hs`）：`u ∈ 𝓢'(ℝⁿ)` 且 `w_s û ∈ L²(ℝⁿ)`，
其中 `w_s` 是 `definition:ch05-Bessel权` 的 Bessel 权、`û = 𝓕u` 是分布意义下的
Fourier 变换。

本库用 mathlib 的 `TemperedDistribution.MemSobolev s 2`（Bessel 位势定义）承载；
两者的等价即 `MemHsDist.iff_weight`（下面一条）。 -/
abbrev MemHsDist (s : ℝ) (f : 𝓢'(fourierEuc n, ℂ)) : Prop := memHs s f

/-- **`definition:ch05-Hs` 的等价刻画**：`u ∈ H^s ⟺ w_s û ∈ L²`。 -/
theorem MemHsDist.iff_weight (s : ℝ) (f : 𝓢'(fourierEuc n, ℂ)) :
    MemHsDist s f ↔ ∃ g : Lp ℂ 2 (volume : Measure (fourierEuc n)),
      TemperedDistribution.smulLeftCLM ℂ (fun y : fourierEuc n => ((besselWeight s y : ℝ) : ℂ))
        (𝓕 f) = (g : 𝓢'(fourierEuc n, ℂ)) := by
  have h : (fun y : fourierEuc n => ((besselWeight s y : ℝ) : ℂ))
      = fun y : fourierEuc n => ((fourierWeight s y : ℝ) : ℂ) := rfl
  rw [h]
  exact memHs_iff_fourierWeight

/-- `w_s û` 的 `L²` 类（`definition:ch05-Hs` 中 `eq:ch05-Hs-范数` 的对象）。 -/
noncomputable def hsLp (s : ℝ) (f : 𝓢'(fourierEuc n, ℂ)) (hf : MemHsDist s f) :
    Lp ℂ 2 (volume : Measure (fourierEuc n)) :=
  Classical.choose ((MemHsDist.iff_weight s f).mp hf)

/-- `hsLp` 的特征性质：`w_s û = hsLp s f hf`（作为分布）。 -/
theorem hsLp_spec (s : ℝ) (f : 𝓢'(fourierEuc n, ℂ)) (hf : MemHsDist s f) :
    TemperedDistribution.smulLeftCLM ℂ (fun y : fourierEuc n => ((besselWeight s y : ℝ) : ℂ))
      (𝓕 f) = (hsLp s f hf : 𝓢'(fourierEuc n, ℂ)) :=
  Classical.choose_spec ((MemHsDist.iff_weight s f).mp hf)

/-- **`‖u‖_{H^s}`**（`definition:ch05-Hs` 的 `eq:ch05-Hs-范数`）：
`‖u‖_{H^s(ℝⁿ)} = ‖w_s û‖_{L²(ℝⁿ)}`。 -/
noncomputable def hsNorm (s : ℝ) (f : 𝓢'(fourierEuc n, ℂ)) (hf : MemHsDist s f) : ℝ :=
  ‖hsLp s f hf‖

/-! ## `theorem:ch05-H0`（LaTeX 640–645） -/

/-- **`theorem:ch05-H0`（集合部分）**：`H^0(ℝⁿ) = L²(ℝⁿ)`。

`w_0 ≡ 1`，故 `u ∈ H^0` 当且仅当 `û ∈ L²`，由 `theorem:ch05-Fourier-L2等距反演`(i)
（`𝓕` 在 `L²` 上是等距同构）又等价于 `u ∈ L²`。 -/
theorem hsZero {f : 𝓢'(fourierEuc n, ℂ)} :
    MemHsDist 0 f ↔ ∃ g : Lp ℂ 2 (volume : Measure (fourierEuc n)),
      f = (g : 𝓢'(fourierEuc n, ℂ)) :=
  memHs_zero_iff

/-- `hsLp` 在 `s = 0` 时就是 `𝓕g`（`g` 为 `f` 的 `L²` 类）。 -/
theorem hsLp_zero (g : Lp ℂ 2 (volume : Measure (fourierEuc n)))
    (hf : MemHsDist 0 (g : 𝓢'(fourierEuc n, ℂ))) :
    hsLp 0 (g : 𝓢'(fourierEuc n, ℂ)) hf = 𝓕 g := by
  -- `w_0 ≡ 1`，故 `hsLp` 是 `𝓕 g` 的 `L²` 类
  have hspec := hsLp_spec 0 (g : 𝓢'(fourierEuc n, ℂ)) hf
  have hone : (fun y : fourierEuc n => ((besselWeight 0 y : ℝ) : ℂ))
      = fun _ : fourierEuc n => (1 : ℂ) := by
    funext y
    simp [besselWeight]
  rw [hone, TemperedDistribution.smulLeftCLM_const, one_smul,
    Lp.fourier_toTemperedDistribution_eq] at hspec
  refine LinearMap.ker_eq_bot.mp
    (Lp.ker_toTemperedDistributionCLM_eq_bot (E := fourierEuc n) (F := ℂ) (μ := volume)
      (p := 2)) ?_
  show Lp.toTemperedDistribution (hsLp 0 (g : 𝓢'(fourierEuc n, ℂ)) hf) =
    Lp.toTemperedDistribution (𝓕 g)
  exact hspec.symm

/-- **`theorem:ch05-H0`（范数部分）**：`‖u‖_{H^0(ℝⁿ)} = ‖u‖_{L²(ℝⁿ)}`。 -/
theorem hsZero_norm (g : Lp ℂ 2 (volume : Measure (fourierEuc n)))
    (hf : MemHsDist 0 (g : 𝓢'(fourierEuc n, ℂ))) :
    hsNorm 0 (g : 𝓢'(fourierEuc n, ℂ)) hf = ‖g‖ := by
  rw [hsNorm, hsLp_zero g hf, Lp.norm_fourier_eq]

/-! ## `theorem:ch05-Hs稠密`（`section-08.tex` 第 768–807 行） -/

/-- **`theorem:ch05-Hs稠密` 第一步**：`C_c^∞(ℝⁿ) ⊆ H^s(ℝⁿ)`。

`C_c^∞ ⊆ 𝓢`，故只需 Schwartz 情形：`φ ∈ 𝓢 ⟹ φ̂ ∈ 𝓢`，而 `w_s φ̂ ∈ 𝓢 ⊆ L²`。 -/
theorem hs_cc_infty_subset (s : ℝ) (f : 𝓢(fourierEuc n, ℂ)) :
    MemHsDist s (f : 𝓢'(fourierEuc n, ℂ)) :=
  schwartz_memHs (s := s) f

/-- **`theorem:ch05-Hs稠密`**：`C_c^∞(ℝⁿ)`（从而 `𝓢(ℝⁿ)`）在 `H^s(ℝⁿ)` 中稠密。

对每个 `u ∈ H^s` 与每个 `ε > 0`，存在 `φ ∈ C_c^∞` 使 `‖u - φ‖_{H^s} < ε`；
这里用打包空间 `HSpace n s` 承载 `H^s`，`v.toDistr = φ` 表示 `v` 就是 `φ` 在 `H^s` 中的类。 -/
theorem hs_dense (s : ℝ) (u : HSpace n s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : 𝓢(fourierEuc n, ℂ)) (v : HSpace n s),
      v.toDistr = (φ : 𝓢'(fourierEuc n, ℂ)) ∧ ‖u - v‖ < ε :=
  schwartz_dense_memHs s u hε

/-! ## `theorem:ch05-Hs基本性质`(iii)（LaTeX 663–666） -/

/-- **`theorem:ch05-Hs基本性质`(iii)（等距同构）**：
`Φ_s : u ↦ w_s û` 是 `H^s(ℝⁿ)` 到 `L²(ℝⁿ)` 的等距同构。 -/
theorem hs_isometric_isomorphism (s : ℝ) :
    ∃ Φ : HSpace n s ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∀ u : HSpace n s, Φ u = u.toLp :=
  memHs_isometric_isomorphism s

/-- **`theorem:ch05-Hs基本性质`(iii)（完备性）**：`H^s(ℝⁿ)` 是 Hilbert 空间。 -/
instance hs_completeSpace (s : ℝ) : CompleteSpace (HSpace n s) := memHs_completeSpace s

/-- **`theorem:ch05-Hs基本性质`(iii)（内积公式）**：
`⟨u,v⟩_{H^s(ℝⁿ)} = ⟨Φ_s u, Φ_s v⟩_{L²}`，即
`∫ w_s(y)² û(y) \overline{v̂(y)} dy`。 -/
theorem hs_inner_eq (s : ℝ) (u v : HSpace n s) :
    inner ℂ u v = inner ℂ u.toLp v.toLp :=
  memHs_inner_eq s u v

end

end LeanProject.PDE
