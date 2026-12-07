import MathNote.PDE.Ch05.S08k_HsEvans3

/-!
# 第 5 章 §8（续）：Evans 归一化 `H^s` 与 mathlib `memHs` 的等价、范数公理与 `H^0`

对应 LaTeX：`Chapter-05/section-08.tex` 第 637–739 行。

## 本文件完成

* **(2) 第 4 条 + 组装 `memHsEvans_iff_memHs`**（第 1–6 节）：
  * 分布级 `𝓕ₑ = C·𝓕∘S_c`（`fourierEvansDistCLM_eq_smul_fourier_dilateDist`）；
  * `smulLeftCLM` 与 `dilateDist` 的交换（`smulLeftCLM_dilateSchwartz`、
    `dilateDist_smulLeftCLM`）；
  * `dilateDist` 保持 `L²` 性（`dilateDist_memLp_iff`）；
  * 权的伸缩比 `B(ξ) = w_s((2π)⁻¹ξ)·w_{-s}(ξ) = w_s((2π)⁻¹ξ)/w_s(ξ)` 的**上界**
    （`besselWRatio_le`：`s/2 ≥ 0` 用幂单调、`s/2 < 0` 用幂反单调）；
  * 有界乘子保持 `L²` 性（`exists_smulLeftCLM_of_bound`、
    `exists_smulLeftCLM_of_mul_bound`）；
  * 组装 `memHsEvans_iff_memHs : MemHsEvans s f ↔ memHs s f`。
* **(3) 部分**：
  * `theorem:ch05-H0` 的**范数等式**（`hsNormEvans_zero_eq`：`‖G‖_{H^0} = ‖G‖_{L²}`）；
  * `theorem:ch05-Hs基本性质`(ii) 的范数公理（`hsNormEvans_axioms`：
    `hsLpEvans` 的唯一性 `hsLpEvans_eq_of_spec` 与线性 `hsLpEvans_add`／`hsLpEvans_smul`）；
  * `theorem:ch05-Hs稠密` 第一步 `C_c^∞ ⊆ H^s`（`schwartz_memHsEvans`）。

## 后续文件

本文件末原先登记的 1–3 条已由 `S08m_HsEvans5.lean` 完成：`Φ_s` 的满射性
（`fourierEvansCLE` 与分布级同构 `fourierEvansDistCLE`）、打包空间 `HSpaceEvans` 及其
`CompleteSpace`/`InnerProductSpace`、以及 `theorem:ch05-Hs稠密` 的 Schwartz 稠密性。
状态见 `Ch05/ENV_AUDIT.md` §8 #24、#25。
-/

set_option maxHeartbeats 4000000

open MeasureTheory Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology LineDeriv

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## 0. 工具：线性伸缩复合后的缓增性 -/

/-- `ξ ↦ g(a•ξ)` 缓增（`a ≠ 0`）。 -/
theorem hasTemperateGrowth_comp_smulCLE {g : fourierEuc n → ℂ} (hg : g.HasTemperateGrowth)
    (a : ℝ) (ha : a ≠ 0) : (fun ξ : fourierEuc n => g (a • ξ)).HasTemperateGrowth := by
  have hfun : (fun ξ : fourierEuc n => g (a • ξ)) = g ∘ ⇑(smulCLE a ha) := by
    funext ξ
    exact congrArg g (smulCLE_apply a ha ξ).symm
  rw [hfun]
  exact hg.comp (ContinuousLinearEquiv.hasTemperateGrowth (smulCLE a ha))

/-! ## 1. 分布级 `𝓕ₑ = C · 𝓕 ∘ S_c` -/

/-- **分布级 `𝓕ₑ = C·𝓕∘S_c`**：`𝓕ₑT = (2π)^{-n/2} · 𝓕(S_{(2π)⁻¹}T)`。 -/
theorem fourierEvansDistCLM_eq_smul_fourier_dilateDist (f : 𝓢'(fourierEuc n, ℂ)) :
    fourierEvansDistCLM n f
      = ((evansConst n : ℝ) : ℂ) •
        𝓕 (dilateDist (2 * Real.pi)⁻¹ two_pi_inv_ne_zero f) := by
  ext φ
  rw [fourierEvansDistCLM_apply, fourierEvansCLM_eq, map_smul, smul_apply,
    TemperedDistribution.fourier_apply, dilateDist_apply]

/-! ## 2. `smulLeftCLM` 与 `dilateDist` 的交换 -/

/-- **Schwartz 级交换**：`g·(S_aψ) = S_a((g∘(a⁻¹•·))·ψ)`。 -/
theorem smulLeftCLM_dilateSchwartz (a : ℝ) (ha : a ≠ 0) {g : fourierEuc n → ℂ}
    (hg : g.HasTemperateGrowth) (hga : (fun ξ => g (a⁻¹ • ξ)).HasTemperateGrowth)
    (ψ : 𝓢(fourierEuc n, ℂ)) :
    SchwartzMap.smulLeftCLM ℂ g (dilateSchwartz a ha ψ)
      = dilateSchwartz a ha (SchwartzMap.smulLeftCLM ℂ (fun ξ => g (a⁻¹ • ξ)) ψ) := by
  ext y
  simp only [dilateSchwartz_apply, SchwartzMap.smulLeftCLM_apply hg,
    SchwartzMap.smulLeftCLM_apply hga, inv_smul_smul₀ ha]

/-- **分布级交换**：`S_a(g·T) = (g∘(a⁻¹•·))·(S_aT)`。 -/
theorem dilateDist_smulLeftCLM (a : ℝ) (ha : a ≠ 0) {g : fourierEuc n → ℂ}
    (hg : g.HasTemperateGrowth) (T : 𝓢'(fourierEuc n, ℂ)) :
    dilateDist a ha (TemperedDistribution.smulLeftCLM ℂ g T)
      = TemperedDistribution.smulLeftCLM ℂ (fun ξ => g (a⁻¹ • ξ)) (dilateDist a ha T) := by
  ext φ
  rw [dilateDist_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, dilateDist_apply,
    smulLeftCLM_dilateSchwartz a ha hg
      (hasTemperateGrowth_comp_smulCLE hg a⁻¹ (inv_ne_zero ha)) φ]

/-- `dilateDist` 与 `a` 的具体取值无关（允许把 `((2π)⁻¹)⁻¹` 换成 `2π`）。 -/
theorem dilateDist_congr_eq {a d : ℝ} (h : a = d) (h1 : a ≠ 0) (h2 : d ≠ 0)
    (T : 𝓢'(fourierEuc n, ℂ)) : dilateDist a h1 T = dilateDist d h2 T := by
  subst h
  exact congrArg (fun hh : a ≠ 0 => dilateDist a hh T) (Subsingleton.elim h1 h2)

/-! ## 3. `dilateDist` 保持 `L²` 性 -/

/-- `lpScale` 与 `c` 的具体取值无关。 -/
theorem lpScale_congr {c d : ℝ} (h : c = d) (h1 : c ≠ 0) (h2 : d ≠ 0) (V : HkL2 n) :
    lpScale c h1 V = lpScale d h2 V := by
  subst h
  exact congrArg (fun hh : c ≠ 0 => lpScale c hh V) (Subsingleton.elim h1 h2)

/-- **`S_a` 保持 `L²` 性**：`S_aT` 是 `L²` 函数当且仅当 `T` 是。 -/
theorem dilateDist_memLp_iff (a : ℝ) (ha : a ≠ 0) (T : 𝓢'(fourierEuc n, ℂ)) :
    (∃ H : HkL2 n, dilateDist a ha T = (H : 𝓢'(fourierEuc n, ℂ)))
      ↔ ∃ G : HkL2 n, T = (G : 𝓢'(fourierEuc n, ℂ)) := by
  constructor
  · rintro ⟨H, hH⟩
    refine ⟨(((|((a⁻¹) ^ n)⁻¹| : ℝ) : ℂ) • lpScale (a⁻¹)⁻¹
      (inv_ne_zero (inv_ne_zero ha)) H), ?_⟩
    rw [← dilateDist_inv_cancel a ha T, hH, dilateDist_toLp]
  · rintro ⟨G, rfl⟩
    exact ⟨_, dilateDist_toLp a ha G⟩

/-! ## 4. 权的伸缩比 `w_s(c⁻¹ξ)·w_{-s}(ξ) = w_s(c⁻¹ξ)/w_s(ξ)` 的上界 -/

/-- Bessel 权的伸缩比：`w_s(c⁻¹ξ)·w_{-s}(ξ) = w_s(c⁻¹ξ)/w_s(ξ)`。 -/
noncomputable def besselWRatio (s : ℝ) (c : ℝ) (ξ : fourierEuc n) : ℝ :=
  besselW s (c⁻¹ • ξ) * besselW (-s) ξ

/-- 复值化的伸缩比。 -/
noncomputable def besselWRatioC (s : ℝ) (c : ℝ) (ξ : fourierEuc n) : ℂ :=
  ((besselWRatio s c ξ : ℝ) : ℂ)

theorem besselWRatioC_apply (s : ℝ) (c : ℝ) (ξ : fourierEuc n) :
    besselWRatioC s c ξ = ((besselW s (c⁻¹ • ξ) * besselW (-s) ξ : ℝ) : ℂ) := rfl

/-- `w_s(c⁻¹ξ) = w_s(ξ)·(伸缩比)`。 -/
theorem besselW_smul_inv_eq_mul_ratio (s : ℝ) (c : ℝ) (ξ : fourierEuc n) :
    besselW s (c⁻¹ • ξ) = besselW s ξ * besselWRatio s c ξ := by
  have h : besselW s ξ * besselW (-s) ξ = 1 := besselW_neg_mul s ξ
  simp only [besselWRatio]
  calc besselW s (c⁻¹ • ξ)
      = besselW s (c⁻¹ • ξ) * (besselW s ξ * besselW (-s) ξ) := by rw [h, mul_one]
    _ = besselW s ξ * (besselW s (c⁻¹ • ξ) * besselW (-s) ξ) := by ring

/-- `w_s(ξ) = w_s(c⁻¹ξ)·(符号取反的伸缩比)`。 -/
theorem besselW_eq_smul_ratio_neg (s : ℝ) (c : ℝ) (ξ : fourierEuc n) :
    besselW s ξ = besselW s (c⁻¹ • ξ) * besselWRatio (-s) c ξ := by
  have h : besselW s (c⁻¹ • ξ) * besselW (-s) (c⁻¹ • ξ) = 1 := besselW_neg_mul s (c⁻¹ • ξ)
  simp only [besselWRatio, neg_neg]
  calc besselW s ξ
      = (besselW s (c⁻¹ • ξ) * besselW (-s) (c⁻¹ • ξ)) * besselW s ξ := by rw [h, one_mul]
    _ = besselW s (c⁻¹ • ξ) * (besselW (-s) (c⁻¹ • ξ) * besselW s ξ) := by ring

/-- 复值形式：`w_s(c⁻¹ξ) = w_s(ξ)·(伸缩比)`。 -/
theorem besselWC_smul_inv_eq_mul_ratio (s : ℝ) (c : ℝ) (ξ : fourierEuc n) :
    besselWC s (c⁻¹ • ξ) = besselWC s ξ * besselWRatioC s c ξ := by
  rw [besselWC, besselWC, besselWRatioC, ← Complex.ofReal_mul, besselW_smul_inv_eq_mul_ratio]

/-- 复值形式：`w_s(ξ) = w_s(c⁻¹ξ)·(符号取反的伸缩比)`。 -/
theorem besselWC_eq_mul_ratio_neg (s : ℝ) (c : ℝ) (ξ : fourierEuc n) :
    besselWC s ξ = besselWC s (c⁻¹ • ξ) * besselWRatioC (-s) c ξ := by
  rw [besselWC, besselWC, besselWRatioC, ← Complex.ofReal_mul, besselW_eq_smul_ratio_neg]

/-- 伸缩比（复值）是缓增的：它是 `(w_s∘(c⁻¹•·))·w_{-s}`。 -/
theorem hasTemperateGrowth_besselWRatioC (s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    (besselWRatioC (n := n) s c).HasTemperateGrowth := by
  have hcomp : (fun ξ : fourierEuc n => besselWC s (c⁻¹ • ξ)).HasTemperateGrowth :=
    hasTemperateGrowth_comp_smulCLE (hasTemperateGrowth_besselWC s) c⁻¹ (inv_ne_zero hc)
  have heq : besselWRatioC (n := n) s c
      = (fun ξ : fourierEuc n => besselWC s (c⁻¹ • ξ)) * besselWC (-s) := by
    funext ξ
    simp only [Pi.mul_apply, besselWRatioC, besselWRatio, besselWC, besselW, Complex.ofReal_mul]
  rw [heq]
  exact hcomp.mul (hasTemperateGrowth_besselWC (-s))

/-- **伸缩比的上界**：`∃ M, ∀ ξ, w_s(c⁻¹ξ)·w_{-s}(ξ) ≤ M`。 -/
theorem besselWRatio_le (s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ∃ M : ℝ, ∀ ξ : fourierEuc n, besselWRatio s c ξ ≤ M := by
  set A : ℝ := (c⁻¹) ^ 2 with hAdef
  have hA : 0 < A := by positivity
  have hmxpos : 0 < max 1 A⁻¹ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hub : ∀ t : ℝ, 0 ≤ t → 1 + A * t ≤ max 1 A * (1 + t) := by
    intro t ht
    have h1 : (1 : ℝ) ≤ max 1 A := le_max_left _ _
    have h2 : A ≤ max 1 A := le_max_right _ _
    have h3 : A * t ≤ max 1 A * t := mul_le_mul_of_nonneg_right h2 ht
    nlinarith
  have hlb : ∀ t : ℝ, 0 ≤ t → 1 + t ≤ max 1 A⁻¹ * (1 + A * t) := by
    intro t ht
    have h1 : (1 : ℝ) ≤ max 1 A⁻¹ := le_max_left _ _
    have hAmx : (1 : ℝ) ≤ A * max 1 A⁻¹ := by
      have h2 : A⁻¹ ≤ max 1 A⁻¹ := le_max_right _ _
      have h3 : A * A⁻¹ = 1 := mul_inv_cancel₀ hA.ne'
      nlinarith
    have h2 : t ≤ A * max 1 A⁻¹ * t := by
      simpa using mul_le_mul_of_nonneg_right hAmx ht
    nlinarith
  have hlb' : ∀ t : ℝ, 0 ≤ t → (max 1 A⁻¹)⁻¹ * (1 + t) ≤ 1 + A * t := by
    intro t ht
    have h := mul_le_mul_of_nonneg_left (hlb t ht) (le_of_lt (inv_pos.mpr hmxpos))
    rw [← mul_assoc, inv_mul_cancel₀ hmxpos.ne', one_mul] at h
    exact h
  have hnorm : ∀ ξ : fourierEuc n, ‖c⁻¹ • ξ‖ ^ 2 = A * ‖ξ‖ ^ 2 := by
    intro ξ
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hratio : ∀ ξ : fourierEuc n, besselWRatio s c ξ
      = (1 + A * ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ (-(s / 2)) := by
    intro ξ
    have hneg : (-s) / 2 = -(s / 2) := by ring
    simp only [besselWRatio, besselW, hnorm ξ, hneg]
  rcases le_or_gt 0 (s / 2) with hs | hs
  · refine ⟨(max 1 A) ^ (s / 2), fun ξ => ?_⟩
    rw [hratio ξ]
    have hbase : (1 : ℝ) + A * ‖ξ‖ ^ 2 ≤ max 1 A * (1 + ‖ξ‖ ^ 2) := hub _ (sq_nonneg _)
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    have hmono : (1 + A * ‖ξ‖ ^ 2) ^ (s / 2) ≤ (max 1 A * (1 + ‖ξ‖ ^ 2)) ^ (s / 2) :=
      Real.rpow_le_rpow (by positivity) hbase hs
    calc (1 + A * ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ (-(s / 2))
        ≤ (max 1 A * (1 + ‖ξ‖ ^ 2)) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ (-(s / 2)) :=
          mul_le_mul_of_nonneg_right hmono (by positivity)
      _ = (max 1 A) ^ (s / 2) := by
          rw [Real.mul_rpow (by positivity) (le_of_lt hpos), mul_assoc,
            ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, mul_one]
  · refine ⟨((max 1 A⁻¹)⁻¹) ^ (s / 2), fun ξ => ?_⟩
    rw [hratio ξ]
    have hbase : (max 1 A⁻¹)⁻¹ * (1 + ‖ξ‖ ^ 2) ≤ 1 + A * ‖ξ‖ ^ 2 := hlb' _ (sq_nonneg _)
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    have hpos' : (0 : ℝ) < (max 1 A⁻¹)⁻¹ * (1 + ‖ξ‖ ^ 2) := by positivity
    have hanti : (1 + A * ‖ξ‖ ^ 2) ^ (s / 2) ≤ ((max 1 A⁻¹)⁻¹ * (1 + ‖ξ‖ ^ 2)) ^ (s / 2) :=
      Real.rpow_le_rpow_of_nonpos hpos' hbase hs.le
    calc (1 + A * ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ (-(s / 2))
        ≤ ((max 1 A⁻¹)⁻¹ * (1 + ‖ξ‖ ^ 2)) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ (-(s / 2)) :=
          mul_le_mul_of_nonneg_right hanti (by positivity)
      _ = ((max 1 A⁻¹)⁻¹) ^ (s / 2) := by
          rw [Real.mul_rpow (by positivity) (le_of_lt hpos), mul_assoc,
            ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, mul_one]

/-- 伸缩比的上界（复值形式，用范数书写）。 -/
theorem besselWRatioC_bound (s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ∃ M : ℝ, ∀ ξ : fourierEuc n, ‖besselWRatioC s c ξ‖ ≤ M := by
  obtain ⟨M, hM⟩ := besselWRatio_le (n := n) s hc
  exact ⟨M, fun ξ => by
    rw [besselWRatioC_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (besselW_pos s (c⁻¹ • ξ)) (besselW_pos (-s) ξ))]
    exact hM ξ⟩

/-! ## 5. 有界乘子保持 `L²` 性 -/

/-- **有界乘子作用在 `L²` 函数上仍是 `L²` 函数**（作为分布）。 -/
theorem exists_smulLeftCLM_of_bound {g : fourierEuc n → ℂ} (hgT : g.HasTemperateGrowth)
    {M : ℝ} (hM : ∀ ξ, ‖g ξ‖ ≤ M) (G : HkL2 n) :
    ∃ H : HkL2 n, TemperedDistribution.smulLeftCLM ℂ g (G : 𝓢'(fourierEuc n, ℂ))
      = (H : 𝓢'(fourierEuc n, ℂ)) := by
  have hmem : MemLp g ⊤ (volume : Measure (fourierEuc n)) :=
    memLp_top_of_bound hgT.1.continuous.aestronglyMeasurable M (ae_of_all _ hM)
  refine ⟨(hmem.toLp g) • G, ?_⟩
  exact (Lp.toTemperedDistribution_smul_eq (p := ⊤) (q := 2) (r := 2) hgT hmem G).symm

/-- **有界因子可以「提出」**：`w = g·B`、`B` 有界、`g·T` 是 `L²` 函数 ⟹ `w·T` 也是。 -/
theorem exists_smulLeftCLM_of_mul_bound {w g B : fourierEuc n → ℂ}
    (hBg : B.HasTemperateGrowth) (hgT : g.HasTemperateGrowth)
    (hM : ∃ M : ℝ, ∀ ξ, ‖B ξ‖ ≤ M) (hfac : ∀ ξ, w ξ = g ξ * B ξ)
    (T : 𝓢'(fourierEuc n, ℂ))
    (hT : ∃ G : HkL2 n, TemperedDistribution.smulLeftCLM ℂ g T
      = (G : 𝓢'(fourierEuc n, ℂ))) :
    ∃ H : HkL2 n, TemperedDistribution.smulLeftCLM ℂ w T
      = (H : 𝓢'(fourierEuc n, ℂ)) := by
  obtain ⟨M, hM⟩ := hM
  obtain ⟨G, hG⟩ := hT
  have hwg : w = g * B := by funext ξ; rw [Pi.mul_apply, hfac ξ]
  rw [hwg, ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hgT hBg, hG]
  exact exists_smulLeftCLM_of_bound hBg hM G

/-- 非零纯量倍不影响「是否为 `L²` 函数的分布」。 -/
theorem exists_coe_smul_iff (K : ℂ) (hK : K ≠ 0) (X : 𝓢'(fourierEuc n, ℂ)) :
    (∃ g : HkL2 n, K • X = (g : 𝓢'(fourierEuc n, ℂ))) ↔
      ∃ H : HkL2 n, X = (H : 𝓢'(fourierEuc n, ℂ)) := by
  have hcoe : ∀ (c : ℂ) (G : HkL2 n),
      ((c • G : HkL2 n) : 𝓢'(fourierEuc n, ℂ)) = c • (G : 𝓢'(fourierEuc n, ℂ)) :=
    fun c G => map_smul (Lp.toTemperedDistributionCLM ℂ (volume : Measure (fourierEuc n)) 2) c G
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨K⁻¹ • g, ?_⟩
    rw [hcoe, ← hg, smul_smul, inv_mul_cancel₀ hK, one_smul]
  · rintro ⟨H, hH⟩
    refine ⟨K • H, ?_⟩
    rw [hcoe, hH]

/-! ## 6. `memHsEvans_iff_memHs` -/

/-- **`MemHsEvans` 的展开形式**：把 `𝓕ₑ` 拆成 `𝓕∘S_c`，并把伸缩搬到 `𝓕f` 上。 -/
theorem memHsEvans_iff_dilateDist (s : ℝ) (f : 𝓢'(fourierEuc n, ℂ)) :
    MemHsEvans s f ↔ ∃ H : HkL2 n,
      dilateDist (2 * Real.pi) two_pi_pos_lt.ne'
        (TemperedDistribution.smulLeftCLM ℂ (fun ξ => besselWC s ((2 * Real.pi) • ξ)) (𝓕 f))
        = (H : 𝓢'(fourierEuc n, ℂ)) := by
  have hc : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := two_pi_inv_ne_zero
  have hhT : (fun ξ : fourierEuc n => besselWC s ((2 * Real.pi) • ξ)).HasTemperateGrowth :=
    hasTemperateGrowth_comp_smulCLE (hasTemperateGrowth_besselWC s) (2 * Real.pi)
      two_pi_pos_lt.ne'
  have hmain : TemperedDistribution.smulLeftCLM ℂ (fun ξ => besselWC s ξ)
        (fourierEvansDistCLM n f)
      = ((((evansConst n : ℝ) : ℂ) * ((|(((2 * Real.pi)⁻¹) ^ n)⁻¹| : ℝ) : ℂ))) •
        dilateDist (2 * Real.pi) two_pi_pos_lt.ne'
          (TemperedDistribution.smulLeftCLM ℂ
            (fun ξ => besselWC s ((2 * Real.pi) • ξ)) (𝓕 f)) := by
    have h1 : TemperedDistribution.smulLeftCLM ℂ (fun ξ => besselWC s ξ) (fourierEvansDistCLM n f)
        = ((evansConst n : ℝ) : ℂ) • TemperedDistribution.smulLeftCLM ℂ (fun ξ => besselWC s ξ)
            (𝓕 (dilateDist (2 * Real.pi)⁻¹ two_pi_inv_ne_zero f)) := by
      rw [fourierEvansDistCLM_eq_smul_fourier_dilateDist, map_smul]
    have h2 : TemperedDistribution.smulLeftCLM ℂ (fun ξ => besselWC s ξ)
          (𝓕 (dilateDist (2 * Real.pi)⁻¹ two_pi_inv_ne_zero f))
        = ((|(((2 * Real.pi)⁻¹) ^ n)⁻¹| : ℝ) : ℂ) •
            TemperedDistribution.smulLeftCLM ℂ (fun ξ => besselWC s ξ)
              (dilateDist (((2 * Real.pi)⁻¹)⁻¹) (inv_ne_zero hc) (𝓕 f)) := by
      rw [fourier_dilateDist, map_smul]
    have h3 : TemperedDistribution.smulLeftCLM ℂ (fun ξ => besselWC s ξ)
          (dilateDist (((2 * Real.pi)⁻¹)⁻¹) (inv_ne_zero hc) (𝓕 f))
        = dilateDist (2 * Real.pi) two_pi_pos_lt.ne'
            (TemperedDistribution.smulLeftCLM ℂ
              (fun ξ => besselWC s ((2 * Real.pi) • ξ)) (𝓕 f)) := by
      rw [dilateDist_congr_eq (inv_inv (2 * Real.pi)) (inv_ne_zero hc)
        two_pi_pos_lt.ne']
      have hcomm := dilateDist_smulLeftCLM (a := 2 * Real.pi) two_pi_pos_lt.ne'
        (g := fun ξ : fourierEuc n => besselWC s ((2 * Real.pi) • ξ)) hhT (𝓕 f)
      have hcomp : (fun ξ : fourierEuc n =>
            besselWC s ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ)))
          = fun ξ : fourierEuc n => besselWC s ξ := by
        funext ξ
        rw [smul_smul, mul_inv_cancel₀ two_pi_pos_lt.ne', one_smul]
      rw [hcomp] at hcomm
      exact hcomm.symm
    rw [h1, h2, h3, smul_smul]
  have hdef : MemHsEvans s f ↔ ∃ g : HkL2 n,
      TemperedDistribution.smulLeftCLM ℂ (fun ξ => besselWC s ξ) (fourierEvansDistCLM n f)
        = (g : 𝓢'(fourierEuc n, ℂ)) := Iff.rfl
  have hK : ((((evansConst n : ℝ) : ℂ)) * ((|(((2 * Real.pi)⁻¹) ^ n)⁻¹| : ℝ) : ℂ)) ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast evansConst_ne_zero n
    · rw [Ne, Complex.ofReal_eq_zero]
      exact abs_ne_zero.mpr (inv_ne_zero (pow_ne_zero n two_pi_inv_ne_zero))
  rw [hdef, hmain]
  exact exists_coe_smul_iff _ hK _

/-- `h = w_s(2π·)` 与 `w_s` 只差一个**有界**因子。 -/
theorem exists_smulLeftCLM_iff_besselWC_comp (s : ℝ) (f : 𝓢'(fourierEuc n, ℂ)) :
    (∃ G : HkL2 n, TemperedDistribution.smulLeftCLM ℂ
        (fun ξ => besselWC s ((2 * Real.pi) • ξ)) (𝓕 f) = (G : 𝓢'(fourierEuc n, ℂ)))
      ↔ ∃ G : HkL2 n, TemperedDistribution.smulLeftCLM ℂ (fun ξ => besselWC s ξ) (𝓕 f)
        = (G : 𝓢'(fourierEuc n, ℂ)) := by
  have hc : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := two_pi_inv_ne_zero
  have hsinv : (((2 * Real.pi)⁻¹ : ℝ)⁻¹) = 2 * Real.pi := inv_inv _
  have hhT : (fun ξ : fourierEuc n => besselWC s ((2 * Real.pi) • ξ)).HasTemperateGrowth :=
    hasTemperateGrowth_comp_smulCLE (hasTemperateGrowth_besselWC s) (2 * Real.pi)
      two_pi_pos_lt.ne'
  have hwsT : (fun ξ : fourierEuc n => besselWC s ξ).HasTemperateGrowth :=
    hasTemperateGrowth_besselWC s
  constructor
  · intro hH
    refine exists_smulLeftCLM_of_mul_bound (B := besselWRatioC (-s) ((2 * Real.pi)⁻¹))
      (hasTemperateGrowth_besselWRatioC (-s) hc) hhT
      (besselWRatioC_bound (-s) hc) ?_ (𝓕 f) hH
    intro ξ
    have harg : (((2 * Real.pi)⁻¹ : ℝ)⁻¹) • ξ = (2 * Real.pi) • ξ := by rw [hsinv]
    show besselWC s ξ = besselWC s ((2 * Real.pi) • ξ) * besselWRatioC (-s) ((2 * Real.pi)⁻¹) ξ
    rw [besselWC_eq_mul_ratio_neg s ((2 * Real.pi)⁻¹) ξ, harg]
  · intro hH
    refine exists_smulLeftCLM_of_mul_bound (B := besselWRatioC s ((2 * Real.pi)⁻¹))
      (hasTemperateGrowth_besselWRatioC s hc) hwsT
      (besselWRatioC_bound s hc) ?_ (𝓕 f) hH
    intro ξ
    have harg : (2 * Real.pi) • ξ = (((2 * Real.pi)⁻¹ : ℝ)⁻¹) • ξ := by rw [hsinv]
    show besselWC s ((2 * Real.pi) • ξ) = besselWC s ξ * besselWRatioC s ((2 * Real.pi)⁻¹) ξ
    rw [harg, besselWC_smul_inv_eq_mul_ratio s ((2 * Real.pi)⁻¹) ξ]

/-- **`memHsEvans_iff_memHs`（第 (2) 段的主定理）**：`H^s(ℝⁿ)` 的 Evans 归一化定义
（`MemHsEvans`）与 mathlib 的分布定义（`memHs = MemSobolev s 2`）刻画同一个集合。 -/
theorem memHsEvans_iff_memHs (s : ℝ) (f : 𝓢'(fourierEuc n, ℂ)) :
    MemHsEvans s f ↔ memHs s f := by
  refine (memHsEvans_iff_dilateDist s f).trans ?_
  refine (dilateDist_memLp_iff (2 * Real.pi) two_pi_pos_lt.ne'
    (TemperedDistribution.smulLeftCLM ℂ (fun ξ => besselWC s ((2 * Real.pi) • ξ))
      (𝓕 f))).trans ?_
  refine (exists_smulLeftCLM_iff_besselWC_comp s f).trans ?_
  have hw : (fun ξ : fourierEuc n => besselWC s ξ)
      = fun ξ => ((fourierWeight s ξ : ℝ) : ℂ) := rfl
  rw [hw]
  exact (memHs_iff_fourierWeight (s := s) (f := f)).symm

/-! ## 7. `hsLpEvans` 的唯一性、线性、范数公理与 `theorem:ch05-H0` 的范数等式 -/

/-- `L²` 到 `𝓢'` 的嵌入保持加法。 -/
theorem coe_lp_add (G₁ G₂ : HkL2 n) :
    ((G₁ + G₂ : HkL2 n) : 𝓢'(fourierEuc n, ℂ))
      = (G₁ : 𝓢'(fourierEuc n, ℂ)) + (G₂ : 𝓢'(fourierEuc n, ℂ)) :=
  map_add (Lp.toTemperedDistributionCLM ℂ (volume : Measure (fourierEuc n)) 2) G₁ G₂

/-- `L²` 到 `𝓢'` 的嵌入保持纯量乘。 -/
theorem coe_lp_smul (c : ℂ) (G : HkL2 n) :
    ((c • G : HkL2 n) : 𝓢'(fourierEuc n, ℂ)) = c • (G : 𝓢'(fourierEuc n, ℂ)) :=
  map_smul (Lp.toTemperedDistributionCLM ℂ (volume : Measure (fourierEuc n)) 2) c G

/-- `L²` 到 `𝓢'` 的嵌入保持零元。 -/
theorem coe_lp_zero : ((0 : HkL2 n) : 𝓢'(fourierEuc n, ℂ)) = 0 :=
  map_zero (Lp.toTemperedDistributionCLM ℂ (volume : Measure (fourierEuc n)) 2)

/-- **`hsLpEvans` 由特征性质唯一确定**。 -/
theorem hsLpEvans_eq_of_spec {s : ℝ} {f : 𝓢'(fourierEuc n, ℂ)} (hf : MemHsEvans (n := n) s f)
    {G : HkL2 n} (hG : TemperedDistribution.smulLeftCLM ℂ
      (fun ξ : fourierEuc n => ((besselW s ξ : ℝ) : ℂ))
      (fourierEvansDistCLM n f) = (G : 𝓢'(fourierEuc n, ℂ))) :
    hsLpEvans s f hf = G := by
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (E := fourierEuc n)
    (F := ℂ) (μ := volume) (p := 2)) ?_
  show Lp.toTemperedDistribution (hsLpEvans s f hf) = Lp.toTemperedDistribution G
  rw [← hsLpEvans_spec s f hf]
  exact hG

theorem memHsEvans_add {s : ℝ} {f g : 𝓢'(fourierEuc n, ℂ)} (hf : MemHsEvans s f)
    (hg : MemHsEvans s g) : MemHsEvans s (f + g) :=
  (memHsEvans_iff_memHs s (f + g)).mpr
    (memHs.add ((memHsEvans_iff_memHs s f).mp hf) ((memHsEvans_iff_memHs s g).mp hg))

theorem memHsEvans_smul {s : ℝ} (c : ℂ) {f : 𝓢'(fourierEuc n, ℂ)} (hf : MemHsEvans s f) :
    MemHsEvans s (c • f) :=
  (memHsEvans_iff_memHs s (c • f)).mpr (memHs.smul c ((memHsEvans_iff_memHs s f).mp hf))

theorem memHsEvans_zero (s : ℝ) : MemHsEvans (n := n) s 0 :=
  (memHsEvans_iff_memHs s 0).mpr (memHs_zero s)

theorem hsLpEvans_add {s : ℝ} {f g : 𝓢'(fourierEuc n, ℂ)} (hf : MemHsEvans s f)
    (hg : MemHsEvans s g) (hfg : MemHsEvans s (f + g)) :
    hsLpEvans s (f + g) hfg = hsLpEvans s f hf + hsLpEvans s g hg := by
  refine hsLpEvans_eq_of_spec hfg ?_
  rw [map_add (fourierEvansDistCLM n) f g,
    map_add (TemperedDistribution.smulLeftCLM ℂ
      (fun ξ : fourierEuc n => ((besselW s ξ : ℝ) : ℂ))) _ _,
    hsLpEvans_spec s f hf, hsLpEvans_spec s g hg, coe_lp_add]

theorem hsLpEvans_smul {s : ℝ} (c : ℂ) {f : 𝓢'(fourierEuc n, ℂ)} (hf : MemHsEvans s f)
    (hcf : MemHsEvans s (c • f)) :
    hsLpEvans s (c • f) hcf = c • hsLpEvans s f hf := by
  refine hsLpEvans_eq_of_spec hcf ?_
  rw [map_smul (fourierEvansDistCLM n) c f,
    map_smul (TemperedDistribution.smulLeftCLM ℂ
      (fun ξ : fourierEuc n => ((besselW s ξ : ℝ) : ℂ))) c _,
    hsLpEvans_spec s f hf, coe_lp_smul]

theorem hsLpEvans_zero_lp (s : ℝ) (hf : MemHsEvans (n := n) s 0) :
    hsLpEvans s 0 hf = 0 := by
  refine hsLpEvans_eq_of_spec hf ?_
  rw [map_zero, map_zero, coe_lp_zero]

/-- `w_s ≠ 0` 逐点成立，故 `w_s·T = 0 ⟹ T = 0`。 -/
theorem eq_zero_of_smulLeftCLM_besselWC_eq_zero {s : ℝ}
    {T : 𝓢'(fourierEuc n, ℂ)}
    (h : TemperedDistribution.smulLeftCLM ℂ (fun ξ => besselWC s ξ) T = 0) : T = 0 := by
  have hprod : (fun ξ : fourierEuc n => besselWC s ξ) * (fun ξ => besselWC (-s) ξ)
      = fun _ => (1 : ℂ) := by
    funext ξ
    simp only [Pi.mul_apply, besselWC, ← Complex.ofReal_mul, besselW_neg_mul, Complex.ofReal_one]
  have hmul : TemperedDistribution.smulLeftCLM ℂ
      ((fun ξ : fourierEuc n => besselWC s ξ) * (fun ξ => besselWC (-s) ξ)) T = 0 := by
    rw [← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
      (hasTemperateGrowth_besselWC s) (hasTemperateGrowth_besselWC (-s)), h, map_zero]
  rwa [hprod, TemperedDistribution.smulLeftCLM_const, one_smul] at hmul

/-- **`theorem:ch05-H0` 的范数等式**：`‖G‖_{H^0} = ‖G‖_{L²}`。 -/
theorem hsLpEvans_zero_eq_fourierEvansIso (G : HkL2 n)
    (hf : MemHsEvans (n := n) 0 (G : 𝓢'(fourierEuc n, ℂ))) :
    hsLpEvans 0 (G : 𝓢'(fourierEuc n, ℂ)) hf = fourierEvansIso G := by
  refine hsLpEvans_eq_of_spec hf ?_
  have hone : (fun ξ : fourierEuc n => ((besselW 0 ξ : ℝ) : ℂ)) = fun _ => (1 : ℂ) := by
    funext ξ
    simp only [besselW, zero_div, Real.rpow_zero, Complex.ofReal_one]
  rw [hone, TemperedDistribution.smulLeftCLM_const, one_smul, fourierEvansDistCLM_toLp]

theorem hsNormEvans_zero_eq (G : HkL2 n)
    (hf : MemHsEvans (n := n) 0 (G : 𝓢'(fourierEuc n, ℂ))) :
    hsNormEvans 0 (G : 𝓢'(fourierEuc n, ℂ)) hf = ‖G‖ := by
  rw [hsNormEvans, hsLpEvans_zero_eq_fourierEvansIso G hf, norm_fourierEvansIso]

/-- `‖u‖_{H^s} = 0 ⟹ u = 0`。 -/
theorem eq_zero_of_hsNormEvans_eq_zero {s : ℝ} {f : 𝓢'(fourierEuc n, ℂ)}
    (hf : MemHsEvans (n := n) s f) (h : hsNormEvans s f hf = 0) : f = 0 := by
  have h0 : hsLpEvans s f hf = 0 := norm_eq_zero.mp h
  have hspec := hsLpEvans_spec s f hf
  rw [h0, coe_lp_zero] at hspec
  have h2 : fourierEvansDistCLM n f = 0 := eq_zero_of_smulLeftCLM_besselWC_eq_zero hspec
  exact fourierEvansDistCLM_injective (by rw [h2, map_zero])

theorem hsNormEvans_zero (s : ℝ) (hf : MemHsEvans (n := n) s 0) :
    hsNormEvans s 0 hf = 0 := by
  show ‖hsLpEvans s 0 hf‖ = 0
  rw [hsLpEvans_zero_lp s hf, norm_zero]

/-- `theorem:ch05-Hs基本性质`(ii)：`eq:ch05-Hs-范数` 是 `H^s` 上的范数。 -/
theorem hsNormEvans_axioms (s : ℝ) :
    (∀ (f : 𝓢'(fourierEuc n, ℂ)) (hf : MemHsEvans s f), 0 ≤ hsNormEvans s f hf) ∧
      (∀ (f : 𝓢'(fourierEuc n, ℂ)) (hf : MemHsEvans s f), hsNormEvans s f hf = 0 ↔ f = 0) ∧
      (∀ (c : ℂ) (f : 𝓢'(fourierEuc n, ℂ)) (hf : MemHsEvans s f) (hcf : MemHsEvans s (c • f)),
        hsNormEvans s (c • f) hcf = ‖c‖ * hsNormEvans s f hf) ∧
      (∀ (f g : 𝓢'(fourierEuc n, ℂ)) (hf : MemHsEvans s f) (hg : MemHsEvans s g)
        (hfg : MemHsEvans s (f + g)),
        hsNormEvans s (f + g) hfg ≤ hsNormEvans s f hf + hsNormEvans s g hg) := by
  refine ⟨fun f hf => norm_nonneg _, fun f hf => ⟨fun h => eq_zero_of_hsNormEvans_eq_zero hf h,
    fun h0 => ?_⟩, fun c f hf hcf => ?_, fun f g hf hg hfg => ?_⟩
  · subst h0
    exact hsNormEvans_zero s _
  · rw [hsNormEvans, hsNormEvans, hsLpEvans_smul c hf hcf, norm_smul]
  · rw [hsNormEvans, hsNormEvans, hsNormEvans, hsLpEvans_add hf hg hfg]
    exact norm_add_le _ _

/-- `theorem:ch05-Hs稠密` 第一步：`C_c^∞ ⊆ H^s`（Schwartz 函数属于每个 `H^s`）。 -/
theorem schwartz_memHsEvans (s : ℝ) (φ : 𝓢(fourierEuc n, ℂ)) :
    MemHsEvans s (φ : 𝓢'(fourierEuc n, ℂ)) :=
  (memHsEvans_iff_memHs s _).mpr (schwartz_memHs (s := s) φ)

end

end LeanProject.PDE
