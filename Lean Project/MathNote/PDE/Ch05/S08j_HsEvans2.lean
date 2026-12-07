import MathNote.PDE.Ch05.S08i_HsEvans

/-!
# 第 5 章 §8（续）：Evans 归一化 `H^s` 的等价、各条重述与整数阶等价

对应 LaTeX：`Chapter-05/section-08.tex` 第 637–739 行。

本文件承接 `S08i_HsEvans.lean`（分布级 Evans 变换已建成），完成：

* **(4)** `theorem:ch05-Hk-整数阶等价` 的 `⟸`（LaTeX 第 809–818 行）：分布意义
  `H^k` ⟹ 弱导数意义 `H^k`（`memHkComplex_of_memHs`），以及完整双向的
  `memHkComplex_iff_memHs`；
* **(3) 的前半**：Evans 归一化 `H^s` 的定义（`MemHsEvans`）、范数
  （`hsNormEvans`，即 `eq:ch05-Hs-范数`）、`H^0` 中 `w_0 ≡ 1` 的那一半
  （`memHsEvans_zero_iff`）、`theorem:ch05-Hs基本性质`(i) 的单调性
  （`memHsEvans_mono`）；
* 伸缩算子对 `a ≠ 0` 的证明项无关性（`smulCLE_congr`／`dilateSchwartz_congr`／
  `dilateDist_congr`），为 (2) 中常数 `|a^{-n}|` 与 `|((a^{-1})^n)^{-1}|` 的
  相消铺路。

其余各条（(2) 等价 `memHsEvans_iff_memHs`、(3) 的范数等式与稠密性）在
`S08l_HsEvans4`–`S08m_HsEvans5`。
-/

set_option maxHeartbeats 4000000

open MeasureTheory Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology LineDeriv

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## (4) `theorem:ch05-Hk-整数阶等价` 的 `⟸`

LaTeX 第 738 行：「反之若 `w_k û ∈ L²`，则由 `theorem:Fourier刻画Hk-严谨` 的
"当且仅当"部分及 `theorem:Fourier刻画Hk` 得 `u` 按弱导数意义属于 `H^k`」。

Lean 侧的落地：`definition:ch05-Hk-复值` 把复值 `H^k` 定成实部/虚部分量都属于
`W^{k,2}`（`memHkComplex`），故须把「复值 `u ∈ H^k`（分布意义）」拆成
「`Re u`、`Im u` 各自属于 `H^k`」。对偶地，这意味着：分布 `↑u` 的每个迭代分布导数
`∂^α (↑u)` 的 `L²` 代表元，其**实部**正是 `∂^α` 作用在 `Re u` 上所得的 `L²` 代表元
（`lineDeriv_lpRe`）——这正是 LaTeX 第 738 行所引「逐分量套用 Fourier 刻画」的内容。 -/

/-- `F : L²(ℂ)` 的实部（作为实值函数）属于 `L²`。 -/
theorem memLp_cplxRe_lp (F : HkL2 n) : MemLp (cplxRe (⇑F)) 2 volume :=
  Complex.reCLM.comp_memLp (p := 2) (μ := volume) F

/-- `F : L²(ℂ)` 的虚部（作为实值函数）属于 `L²`。 -/
theorem memLp_cplxIm_lp (F : HkL2 n) : MemLp (cplxIm (⇑F)) 2 volume :=
  Complex.imCLM.comp_memLp (p := 2) (μ := volume) F

/-- `F : L²(ℂ)` 的实部作为 `L²(ℂ)` 元素（复值化）。 -/
noncomputable def lpRe (F : HkL2 n) : HkL2 n :=
  fsCplx (memLp_cplxRe_lp F)

/-- `F : L²(ℂ)` 的虚部作为 `L²(ℂ)` 元素（复值化）。 -/
noncomputable def lpIm (F : HkL2 n) : HkL2 n :=
  fsCplx (memLp_cplxIm_lp F)

/-- `↑(lpRe F)` 就是 `F` 的实部所对应的分布。 -/
theorem lpRe_dist (F : HkL2 n) :
    (lpRe F : 𝓢'(fourierEuc n, ℂ)) = fsDist (memLp_cplxRe_lp F) := rfl

/-- `↑(lpIm F)` 就是 `F` 的虚部所对应的分布。 -/
theorem lpIm_dist (F : HkL2 n) :
    (lpIm F : 𝓢'(fourierEuc n, ℂ)) = fsDist (memLp_cplxIm_lp F) := rfl

/-- **实值试验函数上配对的实部**：`Re ⟨G, φ⟩ = ∫ φ · Re G`。

LaTeX 第 738 行的「逐分量」在 Lean 侧就是把配对拆成实部与虚部。 -/
theorem reCLM_lpDist_realTest (G : HkL2 n) {φ : fourierEuc n → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ) :
    Complex.reCLM ((G : 𝓢'(fourierEuc n, ℂ)) (fsRealTest hφ hφc))
      = ∫ x, φ x * (⇑G x).re := by
  rw [fs_lpDist_apply]
  set ψ : fourierEuc n → ℂ :=
    fun x => (fsRealTest hφ hφc : fourierEuc n → ℂ) x * (⇑G x) with hψ
  have hint : Integrable ψ :=
    ((fsRealTest hφ hφc).memLp 2 volume).integrable_mul (Lp.memLp G)
  rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM (φ := ψ) hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hψ, fsRealTest_coe, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- **实值试验函数上配对的虚部**：`Im ⟨G, φ⟩ = ∫ φ · Im G`。 -/
theorem imCLM_lpDist_realTest (G : HkL2 n) {φ : fourierEuc n → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ) :
    Complex.imCLM ((G : 𝓢'(fourierEuc n, ℂ)) (fsRealTest hφ hφc))
      = ∫ x, φ x * (⇑G x).im := by
  rw [fs_lpDist_apply]
  set ψ : fourierEuc n → ℂ :=
    fun x => (fsRealTest hφ hφc : fourierEuc n → ℂ) x * (⇑G x) with hψ
  have hint : Integrable ψ :=
    ((fsRealTest hφ hφc).memLp 2 volume).integrable_mul (Lp.memLp G)
  rw [← ContinuousLinearMap.integral_comp_comm Complex.imCLM (φ := ψ) hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hψ, fsRealTest_coe, Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]

/-- `∂_m` 作用在实值试验函数上仍取实值。 -/
theorem lineDeriv_realTest_apply {φ : fourierEuc n → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ) (m : fourierEuc n)
    (x : fourierEuc n) :
    ((∂_{m} (fsRealTest hφ hφc) : 𝓢(fourierEuc n, ℂ)) : fourierEuc n → ℂ) x
      = ((fderiv ℝ φ x) m : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fsRealTest_coe, fs_fderiv_ofReal hφ x m]

/-- **复值分布配对的实部**：对实值试验函数 `φ`，
`Re ⟨∂_m G, φ⟩ = -∫ (∂_m φ) · Re G`。

这是 LaTeX 第 738 行「逐分量套用」的解析核心：分布导数与实部提取可交换。 -/
theorem reCLM_lineDeriv_lpDist_realTest (G : HkL2 n) {φ : fourierEuc n → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ) (m : fourierEuc n) :
    Complex.reCLM ((∂_{m} (G : 𝓢'(fourierEuc n, ℂ))) (fsRealTest hφ hφc))
      = -(∫ x, (fderiv ℝ φ x) m * (⇑G x).re) := by
  rw [TemperedDistribution.lineDerivOp_apply_apply, fs_lpDist_apply]
  set ψ : fourierEuc n → ℂ :=
    fun x => (-(∂_{m} (fsRealTest hφ hφc)) : 𝓢(fourierEuc n, ℂ)) x * (⇑G x) with hψ
  have hint : Integrable ψ :=
    ((-(∂_{m} (fsRealTest hφ hφc))).memLp 2 volume).integrable_mul (Lp.memLp G)
  rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM (φ := ψ) hint]
  have hcongr : ∫ x, Complex.reCLM (ψ x) = ∫ x, -((fderiv ℝ φ x) m * (⇑G x).re) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hψ, neg_apply, lineDeriv_realTest_apply hφ hφc m x, Complex.reCLM_apply,
      Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, neg_mul]
  rw [hcongr, integral_neg]

/-- **复值分布配对的虚部**：对实值试验函数 `φ`，
`Im ⟨∂_m G, φ⟩ = -∫ (∂_m φ) · Im G`。 -/
theorem imCLM_lineDeriv_lpDist_realTest (G : HkL2 n) {φ : fourierEuc n → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ) (m : fourierEuc n) :
    Complex.imCLM ((∂_{m} (G : 𝓢'(fourierEuc n, ℂ))) (fsRealTest hφ hφc))
      = -(∫ x, (fderiv ℝ φ x) m * (⇑G x).im) := by
  rw [TemperedDistribution.lineDerivOp_apply_apply, fs_lpDist_apply]
  set ψ : fourierEuc n → ℂ :=
    fun x => (-(∂_{m} (fsRealTest hφ hφc)) : 𝓢(fourierEuc n, ℂ)) x * (⇑G x) with hψ
  have hint : Integrable ψ :=
    ((-(∂_{m} (fsRealTest hφ hφc))).memLp 2 volume).integrable_mul (Lp.memLp G)
  rw [← ContinuousLinearMap.integral_comp_comm Complex.imCLM (φ := ψ) hint]
  have hcongr : ∫ x, Complex.imCLM (ψ x) = ∫ x, -((fderiv ℝ φ x) m * (⇑G x).im) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hψ, neg_apply, lineDeriv_realTest_apply hφ hφc m x, Complex.imCLM_apply,
      Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, neg_mul]
  rw [hcongr, integral_neg]

/-- **分布导数与实部提取可交换**：若 `∂_m ↑G = ↑G'`，则 `∂_m ↑(lpRe G) = ↑(lpRe G')`。

证：由 `fs_integral_iff_lineDerivOp`，只需对一切实值光滑紧支 `φ` 验证
`∫ (Re G)·∂_m φ = -∫ (Re G')·φ`；这由 `reCLM_lineDeriv_lpDist_realTest`
（把 `∂_m ↑G` 的配对实部写成 `-∫ (∂_mφ)·Re G`）与 `reCLM_lpDist_realTest`
（把 `↑G'` 的配对实部写成 `∫ φ·Re G'`）以及假设 `∂_m ↑G = ↑G'` 直接得到。 -/
theorem lineDeriv_lpRe {G G' : HkL2 n} {m : fourierEuc n}
    (h : ∂_{m} (G : 𝓢'(fourierEuc n, ℂ)) = (G' : 𝓢'(fourierEuc n, ℂ))) :
    ∂_{m} ((lpRe G : 𝓢'(fourierEuc n, ℂ))) = (lpRe G' : 𝓢'(fourierEuc n, ℂ)) := by
  rw [lpRe_dist, lpRe_dist]
  refine (fs_integral_iff_lineDerivOp (memLp_cplxRe_lp G) (memLp_cplxRe_lp G') m).mp ?_
  intro φ hφ hφc
  show ∫ x, (⇑G x).re * (fderiv ℝ φ x) m = -∫ x, (⇑G' x).re * φ x
  have h1 := reCLM_lineDeriv_lpDist_realTest G hφ hφc m
  rw [h, reCLM_lpDist_realTest G' hφ hφc] at h1
  -- `h1 : ∫ x, φ x * (⇑G' x).re = -∫ x, (fderiv ℝ φ x) m * (⇑G x).re`
  have e1 : ∫ x, (⇑G x).re * (fderiv ℝ φ x) m
      = ∫ x, (fderiv ℝ φ x) m * (⇑G x).re :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have e2 : ∫ x, (⇑G' x).re * φ x = ∫ x, φ x * (⇑G' x).re :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  rw [e1, e2, h1, neg_neg]

/-- **分布导数与虚部提取可交换**：若 `∂_m ↑G = ↑G'`，则 `∂_m ↑(lpIm G) = ↑(lpIm G')`。 -/
theorem lineDeriv_lpIm {G G' : HkL2 n} {m : fourierEuc n}
    (h : ∂_{m} (G : 𝓢'(fourierEuc n, ℂ)) = (G' : 𝓢'(fourierEuc n, ℂ))) :
    ∂_{m} ((lpIm G : 𝓢'(fourierEuc n, ℂ))) = (lpIm G' : 𝓢'(fourierEuc n, ℂ)) := by
  rw [lpIm_dist, lpIm_dist]
  refine (fs_integral_iff_lineDerivOp (memLp_cplxIm_lp G) (memLp_cplxIm_lp G') m).mp ?_
  intro φ hφ hφc
  show ∫ x, (⇑G x).im * (fderiv ℝ φ x) m = -∫ x, (⇑G' x).im * φ x
  have h1 := imCLM_lineDeriv_lpDist_realTest G hφ hφc m
  rw [h, imCLM_lpDist_realTest G' hφ hφc] at h1
  have e1 : ∫ x, (⇑G x).im * (fderiv ℝ φ x) m
      = ∫ x, (fderiv ℝ φ x) m * (⇑G x).im :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have e2 : ∫ x, (⇑G' x).im * φ x = ∫ x, φ x * (⇑G' x).im :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  rw [e1, e2, h1, neg_neg]

/-! ### 组装：分布意义 `H^k` ⟹ `memHkComplex` -/

/-- **`theorem:ch05-Hk-整数阶等价`（⟸ 方向）**：设 `k` 为非负整数、`u ∈ L²(ℝⁿ)`。
若 `u` 按分布意义属于 `H^k`（`definition:ch05-Hs`，即 `w_k û ∈ L²`），则 `u` 按弱导数
意义属于 `H^k`（`definition:ch05-Hk-复值`，即 `memHkComplex k u`）。

LaTeX 第 738 行：「反之若 `w_k û ∈ L²`，则由 `theorem:Fourier刻画Hk-严谨` 的
"当且仅当"部分及 `theorem:Fourier刻画Hk` 得 `u` 按弱导数意义属于 `H^k`」。

证明（`definition:ch05-Hk-复值` 的分量形式）：对每个迭代分布导数 `∂^α (↑u)`，
由 `memHs` 得它在 `L²` 中有代表元 `F_α`（`fs_memSobolev_iterDeriv_exists_lp`）；
由 `lineDeriv_lpRe`／`lineDeriv_lpIm` 对 `α` 归纳得 `∂^α (↑(Re u))`、`∂^α (↑(Im u))`
的代表元分别是 `Re F_α`、`Im F_α`（均属 `L²`）；再由
`fs_memWkpOn_of_iterDeriv_lp` 即得 `Re u, Im u ∈ W^{k,2}`。 -/
theorem memHkComplex_of_memHs (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ))) :
    memHkComplex (n := n) k (⇑U) := by
  have hre : MemLp (cplxRe (⇑U)) 2 volume := memLp_cplxRe_lp U
  have him : MemLp (cplxIm (⇑U)) 2 volume := memLp_cplxIm_lp U
  have hMs : TemperedDistribution.MemSobolev (k : ℝ) 2 (U : 𝓢'(fourierEuc n, ℂ)) := hU
  -- ── 实部：迭代分布导数的 `L²` 代表元逐层取实部
  have keyRe : ∀ is : MultiIndex n, is.length ≤ k →
      ∃ G₀ : HkL2 n, fsIterDeriv (U : 𝓢'(fourierEuc n, ℂ)) is
          = (G₀ : 𝓢'(fourierEuc n, ℂ)) ∧
        fsIterDeriv (fsDist hre) is = (lpRe G₀ : 𝓢'(fourierEuc n, ℂ)) := by
    intro is
    induction is with
    | nil =>
        intro _
        exact ⟨U, rfl, rfl⟩
    | cons i is ih =>
        intro his
        have his' : is.length ≤ k := by
          simp only [List.length_cons] at his
          omega
        obtain ⟨G₀, hG₀, hG₀re⟩ := ih his'
        obtain ⟨F, hF⟩ := fs_memSobolev_iterDeriv_exists_lp (k := (k : ℝ)) hMs
          (is := i :: is) (by exact_mod_cast his)
        refine ⟨F, hF, ?_⟩
        have hd : ∂_{(EuclideanSpace.single i (1 : ℝ))} (G₀ : 𝓢'(fourierEuc n, ℂ))
            = (F : 𝓢'(fourierEuc n, ℂ)) := by
          rw [← hG₀, ← fsIterDeriv_cons]
          exact hF
        rw [fsIterDeriv_cons, hG₀re]
        exact lineDeriv_lpRe hd
  -- ── 虚部：同一套论证（把 `lpRe` 换成 `lpIm`）
  have keyIm : ∀ is : MultiIndex n, is.length ≤ k →
      ∃ G₀ : HkL2 n, fsIterDeriv (U : 𝓢'(fourierEuc n, ℂ)) is
          = (G₀ : 𝓢'(fourierEuc n, ℂ)) ∧
        fsIterDeriv (fsDist him) is = (lpIm G₀ : 𝓢'(fourierEuc n, ℂ)) := by
    intro is
    induction is with
    | nil =>
        intro _
        exact ⟨U, rfl, rfl⟩
    | cons i is ih =>
        intro his
        have his' : is.length ≤ k := by
          simp only [List.length_cons] at his
          omega
        obtain ⟨G₀, hG₀, hG₀im⟩ := ih his'
        obtain ⟨F, hF⟩ := fs_memSobolev_iterDeriv_exists_lp (k := (k : ℝ)) hMs
          (is := i :: is) (by exact_mod_cast his)
        refine ⟨F, hF, ?_⟩
        have hd : ∂_{(EuclideanSpace.single i (1 : ℝ))} (G₀ : 𝓢'(fourierEuc n, ℂ))
            = (F : 𝓢'(fourierEuc n, ℂ)) := by
          rw [← hG₀, ← fsIterDeriv_cons]
          exact hF
        rw [fsIterDeriv_cons, hG₀im]
        exact lineDeriv_lpIm hd
  refine ⟨?_, ?_⟩
  · exact fs_memWkpOn_of_iterDeriv_lp hre (fun is his => by
      obtain ⟨G₀, _, h⟩ := keyRe is his
      exact ⟨lpRe G₀, h⟩)
  · exact fs_memWkpOn_of_iterDeriv_lp him (fun is his => by
      obtain ⟨G₀, _, h⟩ := keyIm is his
      exact ⟨lpIm G₀, h⟩)

/-- **`theorem:ch05-Hk-整数阶等价`（完整双向）**：设 `k` 为非负整数、`u ∈ L²(ℝⁿ)`。
则 `u` 按弱导数意义属于 `H^k`（`definition:ch05-Hk-复值`）当且仅当 `u` 按分布意义
属于 `H^k`（`definition:ch05-Hs`）。

* `⟹`：`memHs_of_memHkComplex`（`S08h_HkInteger.lean`，逐分量用实值双向定理
  `memWkpOn_iff_memHs` 的 `⟹`）；
* `⟸`：`memHkComplex_of_memHs`（本文件，逐分量的迭代分布导数取实部/虚部）。 -/
theorem memHkComplex_iff_memHs (k : ℕ) (U : HkL2 n) :
    memHkComplex (n := n) k (⇑U) ↔ memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ)) :=
  ⟨memHs_of_memHkComplex k U, memHkComplex_of_memHs k U⟩

/-! ## (3) Evans 归一化 `H^s` 的定义、范数与单调性 -/

/-- **`definition:ch05-Hs`（Evans 归一化，LaTeX 第 641–647 行）**：设 `s ∈ ℝ`、
`u ∈ 𝓢'(ℝⁿ)`。若 `w_s û ∈ L²(ℝⁿ)`，其中 `w_s` 是 `definition:ch05-Bessel权` 的 Bessel 权
`w_s(y) = (1+|y|²)^{s/2}`、`û = 𝓕ₑu` 是**分布意义下 Evans 归一化的** Fourier 变换
（`fourierEvansDistCLM`），则称 `u ∈ H^s(ℝⁿ)`，并令
`‖u‖_{H^s} = ‖w_s û‖_{L²}`（`hsNormEvans`，即 `eq:ch05-Hs-范数`）。

假设对应：
  - 笔记「`s ∈ ℝ`、`u ∈ 𝓢'(ℝⁿ)`」↔ `s : ℝ`、`f : 𝓢'(fourierEuc n, ℂ)`；
  - 笔记「`û = 𝓕u` 为分布意义下的 Fourier 变换」↔ `fourierEvansDistCLM n f`
    （`⟨𝓕ₑT, φ⟩ = ⟨T, 𝓕ₑφ⟩`，`S08i_HsEvans.lean`）；
  - 笔记「`w_s û ∈ L²(ℝⁿ)`」↔ `∃ g : L², smulLeftCLM w_s (𝓕ₑ f) = ↑g`。
结论对应：`f ∈ H^s(ℝⁿ)` ↔ `MemHsEvans s f`。 -/
def MemHsEvans (s : ℝ) (f : 𝓢'(fourierEuc n, ℂ)) : Prop :=
  ∃ g : HkL2 n, TemperedDistribution.smulLeftCLM ℂ
    (fun ξ : fourierEuc n => ((besselW s ξ : ℝ) : ℂ)) (fourierEvansDistCLM n f)
      = (g : 𝓢'(fourierEuc n, ℂ))

/-- `w_s û` 的 `L²` 类（`eq:ch05-Hs-范数` 中 `‖w_s û‖_{L²}` 的对象）。 -/
noncomputable def hsLpEvans (s : ℝ) (f : 𝓢'(fourierEuc n, ℂ))
    (hf : MemHsEvans (n := n) s f) : HkL2 n :=
  Classical.choose hf

/-- `hsLpEvans` 的特征性质：`w_s û = hsLpEvans s f hf`（作为分布）。 -/
theorem hsLpEvans_spec (s : ℝ) (f : 𝓢'(fourierEuc n, ℂ))
    (hf : MemHsEvans (n := n) s f) :
    TemperedDistribution.smulLeftCLM ℂ (fun ξ : fourierEuc n => ((besselW s ξ : ℝ) : ℂ))
      (fourierEvansDistCLM n f) = (hsLpEvans s f hf : 𝓢'(fourierEuc n, ℂ)) :=
  Classical.choose_spec hf

/-- **`‖u‖_{H^s(ℝⁿ)} = ‖w_s û‖_{L²(ℝⁿ)}`**（`eq:ch05-Hs-范数`，LaTeX 第 643–646 行）。 -/
noncomputable def hsNormEvans (s : ℝ) (f : 𝓢'(fourierEuc n, ℂ))
    (hf : MemHsEvans (n := n) s f) : ℝ :=
  ‖hsLpEvans s f hf‖

/-- **`theorem:ch05-H0` 的第一半（LaTeX 第 656 行）**：`w_0 ≡ 1`，故 `u ∈ H^0(ℝⁿ)`
当且仅当 `û = 𝓕ₑu` 本身是 `L²(ℝⁿ)` 函数。 -/
theorem memHsEvans_zero_iff {f : 𝓢'(fourierEuc n, ℂ)} :
    MemHsEvans (n := n) 0 f ↔ ∃ g : HkL2 n, fourierEvansDistCLM n f = (g : 𝓢'(fourierEuc n, ℂ)) := by
  have hone : (fun ξ : fourierEuc n => ((besselW 0 ξ : ℝ) : ℂ)) = fun _ : fourierEuc n => (1 : ℂ) := by
    funext ξ
    simp [besselW]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, by rw [hone, TemperedDistribution.smulLeftCLM_const, one_smul] at hg; exact hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, by rw [hone, TemperedDistribution.smulLeftCLM_const, one_smul]; exact hg⟩

/-- Bessel 权关于 `s` 单调不减（`lemma:ch05-Bessel权性质`(ii)，LaTeX 第 682 行引用的
`0 < w_{s'}(y) ≤ w_s(y)`）。 -/
theorem besselW_mono {s s' : ℝ} (h : s' ≤ s) (ξ : fourierEuc n) :
    besselW s' ξ ≤ besselW s ξ := by
  rw [besselW, besselW]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) (by linarith)

/-- **`theorem:ch05-Hs基本性质`(i)（单调性，LaTeX 第 662–665、682 行）**：
若 `s' ≤ s`，则 `H^s(ℝⁿ) ⊆ H^{s'}(ℝⁿ)`。

证明按笔记第 682 行：`0 < w_{s'}(y) ≤ w_s(y)` 逐点成立，故 `w_{s'}û = (w_{s'}/w_s)·w_sû`；
比值 `w_{s'}/w_s = w_{s'-s}` 有界（`s'-s ≤ 0` 时 `w_{s'-s} ≤ 1`），故 `w_{s'}û ∈ L²`。 -/
theorem memHsEvans_mono {s s' : ℝ} (h : s' ≤ s) {f : 𝓢'(fourierEuc n, ℂ)}
    (hf : MemHsEvans (n := n) s f) : MemHsEvans (n := n) s' f := by
  obtain ⟨g, hg⟩ := hf
  -- 比值 `r = w_{s'-s} = w_{s'}/w_s`，满足 `w_s · r = w_{s'}`
  have hr_mul : ∀ ξ : fourierEuc n,
      ((besselW s ξ : ℝ) : ℂ) * besselWC (n := n) (s' - s) ξ
        = ((besselW s' ξ : ℝ) : ℂ) := by
    intro ξ
    simp only [besselWC, ← Complex.ofReal_mul, besselW_add]
    congr 2
    ring
  have hbdd : ∀ ξ : fourierEuc n, ‖besselWC (n := n) (s' - s) ξ‖ ≤ 1 := by
    intro ξ
    rw [norm_besselWC]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖]) (by linarith)
  have hrtg : (besselWC (n := n) (s' - s)).HasTemperateGrowth :=
    hasTemperateGrowth_besselWC (s' - s)
  have hmem : MemLp (fun ξ : fourierEuc n => besselWC (n := n) (s' - s) ξ * (⇑g) ξ) 2 volume := by
    refine MemLp.of_le (Lp.memLp g)
      (hrtg.1.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)) ?_
    filter_upwards with ξ
    rw [norm_mul]
    calc ‖besselWC (n := n) (s' - s) ξ‖ * ‖(⇑g) ξ‖ ≤ 1 * ‖(⇑g) ξ‖ :=
          mul_le_mul_of_nonneg_right (hbdd ξ) (norm_nonneg _)
      _ = ‖(⇑g) ξ‖ := one_mul _
  have hg' : TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) s) (fourierEvansDistCLM n f)
      = (g : 𝓢'(fourierEuc n, ℂ)) := hg
  refine ⟨MemLp.toLp _ hmem, ?_⟩
  show TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) s') (fourierEvansDistCLM n f)
      = ((MemLp.toLp (fun ξ : fourierEuc n => besselWC (n := n) (s' - s) ξ * (⇑g) ξ) hmem) :
          𝓢'(fourierEuc n, ℂ))
  rw [show besselWC (n := n) s' = besselWC (n := n) s * besselWC (n := n) (s' - s) from by
    funext ξ
    exact (hr_mul ξ).symm]
  rw [← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
    (hasTemperateGrowth_besselWC (n := n) s) hrtg]
  rw [hg']
  exact (toTemperedDistribution_toLp_mul (besselWC (n := n) (s' - s)) hrtg g hmem).symm

/-! ## 伸缩算子对 `a ≠ 0` 的证明项无关性

为 (2) 中 `𝓕(S_aT) = |a^{-n}|·S_{a^{-1}}(𝓕T)` 的常数整理铺路：该恒等式的两端分别以
`a` 与 `a⁻¹` 的「非零性」为参数，最后还要把 `(a⁻¹)⁻¹` 与 `a` 对齐。若 `dilateSchwartz`／
`dilateDist` 依赖 `a ≠ 0` 的**具体证明项**，重写就会失败。下面三条说明它们不依赖。 -/

/-- `smulCLE` 与 `a ≠ 0` 的证明项无关。 -/
theorem smulCLE_congr (a : ℝ) (h1 h2 : a ≠ 0) :
    smulCLE (n := n) a h1 = smulCLE a h2 := by
  cases Subsingleton.elim h1 h2
  rfl

/-- `dilateSchwartz` 与 `a ≠ 0` 的证明项无关。 -/
theorem dilateSchwartz_congr (a : ℝ) (h1 h2 : a ≠ 0) :
    dilateSchwartz (n := n) a h1 = dilateSchwartz a h2 := by
  cases Subsingleton.elim h1 h2
  rfl

/-- `dilateDist` 与 `a ≠ 0` 的证明项无关。 -/
theorem dilateDist_congr (a : ℝ) (h1 h2 : a ≠ 0) :
    dilateDist (n := n) a h1 = dilateDist a h2 := by
  cases Subsingleton.elim h1 h2
  rfl

/-! ## 后续文件

本文件原先在此登记的缺口已关闭：(2) 等价 `memHsEvans_iff_memHs`、`H^0` 的范数等式与范数公理
在 `S08l_HsEvans4.lean`；打包空间 `HSpaceEvans`、`Φ_s` 满射与 Schwartz 稠密在
`S08m_HsEvans5.lean`。状态见 `Ch05/ENV_AUDIT.md` §8 #19、#23、#24、#25。
-/

end

end LeanProject.PDE
