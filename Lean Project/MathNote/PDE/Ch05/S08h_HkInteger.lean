import MathNote.PDE.Ch05.S08g_FourierL2Iso

/-!
# 第 5 章 §8 附加课题（续）：`theorem:ch05-Hk-整数阶等价`

对应 LaTeX：`Chapter-05/section-08.tex` 的 `theorem:ch05-Hk-整数阶等价`。

笔记的陈述：设 `k ≥ 0`、`u ∈ L²(ℝⁿ)`，则 `u` 按**弱导数**意义属于 `H^k`
（`definition:ch05-Hk-复值`，Lean 侧 `memHkComplex`）当且仅当 `u` 按**分布**意义属于
`H^k`（`definition:ch05-Hs`，Lean 侧 `memHs`）。

本文件给出其中 (⟹) 方向：

* `memHs_of_memHkComplex`：`memHkComplex k ⇑U ⟹ memHs k ↑U`。

证明即笔记「若 `u` 按弱导数意义属于 `H^k`，则由 `theorem:Fourier刻画Hk-严谨`
得 `w_k û ∈ L²`，故 `u` 按分布意义属于 `H^k`」的实部/虚部分解版本：
弱导数意义下 `H^k` 按实部、虚部分量定义（`definition:ch05-Hk-复值`），
逐分量用 `FourierHs.memWkpOn_iff_memHs`（即 `theorem:Fourier刻画Hk` 的实值版，
已在库内由 `fourierCharacterizationHk` 证成），
再由 `↑u = ↑(Re u) + i·↑(Im u)` 与 `H^s` 对线性组合封闭合并。

**(⟸) 方向（分布意义 ⟹ 弱导数意义）在 `S08j_HsEvans2.lean`**：笔记的做法是由
`theorem:Fourier刻画Hk` 的第 5 步构造 `u_α = 𝓕⁻¹((iy)^αû)` 并验证弱导数恒等式；
Lean 版在 `S08j` 中经实部/虚部分量与 `lineDeriv` 落成，完整双向为
`memHkComplex_iff_memHs`。本文件只承担 (⟹) 方向与其分解引理。
-/

set_option maxHeartbeats 2000000

open MeasureTheory Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-- 由 `cplxRe u ∈ W^{k,2}` 得 `cplxRe u ∈ L²`（取零阶指标）。 -/
theorem memLp_cplxRe_of_memWkpOn {k : ℕ} {u : fourierEuc n → ℂ}
    (h : MemWkpOn 2 k Set.univ (cplxRe u)) : MemLp (cplxRe u) 2 volume := by
  obtain ⟨g, hg, hmem⟩ := h [] (Nat.zero_le k)
  rw [show cplxRe u = g from hg.symm]
  simpa [Measure.restrict_univ] using hmem

/-- 由 `cplxIm u ∈ W^{k,2}` 得 `cplxIm u ∈ L²`（取零阶指标）。 -/
theorem memLp_cplxIm_of_memWkpOn {k : ℕ} {u : fourierEuc n → ℂ}
    (h : MemWkpOn 2 k Set.univ (cplxIm u)) : MemLp (cplxIm u) 2 volume := by
  obtain ⟨g, hg, hmem⟩ := h [] (Nat.zero_le k)
  rw [show cplxIm u = g from hg.symm]
  simpa [Measure.restrict_univ] using hmem

/-- `u` 的 `L²` 类等于「实部 + i·虚部」的 `L²` 类。 -/
theorem eq_add_I_smul_components (U : HkL2 n) (huRe : MemLp (cplxRe (⇑U)) 2 volume)
    (huIm : MemLp (cplxIm (⇑U)) 2 volume) :
    U = fsCplx huRe + Complex.I • fsCplx huIm := by
  refine Lp.ext ?_
  filter_upwards [fsCplx_coeFn huRe, fsCplx_coeFn huIm,
    Lp.coeFn_add (fsCplx huRe) (Complex.I • fsCplx huIm),
    Lp.coeFn_smul Complex.I (fsCplx huIm)] with x h1 h2 h3 h4
  rw [h3, Pi.add_apply, h1, h4, Pi.smul_apply, h2]
  rw [smul_eq_mul]
  have hre : cplxRe (⇑U) x = ((⇑U) x).re := rfl
  have him : cplxIm (⇑U) x = ((⇑U) x).im := rfl
  rw [hre, him,
    show Complex.I * ↑((⇑U) x).im = ↑((⇑U) x).im * Complex.I from mul_comm _ _]
  exact (Complex.re_add_im ((⇑U) x)).symm

/-- **`theorem:ch05-Hk-整数阶等价`（(⟹) 方向）**：弱导数意义下 `u ∈ H^k` ⟹
分布意义下 `u ∈ H^k`。

按笔记的分解（`definition:ch05-Hk-复值` 的实部/虚部）：逐分量
`cplxRe u`、`cplxIm u ∈ W^{k,2}`，由 `FourierHs.memWkpOn_iff_memHs` 得
各自在分布意义下属于 `H^k`；再由 `↑u = ↑(Re u) + i·↑(Im u)` 合并。 -/
theorem memHs_of_memHkComplex (k : ℕ) (U : HkL2 n)
    (h : memHkComplex (n := n) k (⇑U)) :
    memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ)) := by
  obtain ⟨hre, him⟩ := h
  -- ── 分量属于 `L²`
  have huRe : MemLp (cplxRe (⇑U)) 2 volume := memLp_cplxRe_of_memWkpOn hre
  have huIm : MemLp (cplxIm (⇑U)) 2 volume := memLp_cplxIm_of_memWkpOn him
  -- ── 逐分量：分布意义下属于 `H^k`
  have hRe : memHs (k : ℝ) (fsDist huRe) := (memWkpOn_iff_memHs huRe).mp hre
  have hIm : memHs (k : ℝ) (fsDist huIm) := (memWkpOn_iff_memHs huIm).mp him
  -- ── 分解 `↑U = ↑(Re u) + i·↑(Im u)`
  have hLp : U = fsCplx huRe + Complex.I • fsCplx huIm :=
    eq_add_I_smul_components U huRe huIm
  have hdecomp : (U : 𝓢'(fourierEuc n, ℂ))
      = fsDist huRe + Complex.I • fsDist huIm := by
    have hEq := congrArg
      (Lp.toTemperedDistributionCLM (E := fourierEuc n) (F := ℂ) volume (2 : ℝ≥0∞)) hLp
    simpa [fsDist, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul] using hEq
  rw [hdecomp]
  exact memHs.add hRe (memHs.smul Complex.I hIm)

end

end LeanProject.PDE
