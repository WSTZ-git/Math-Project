import MathNote.PDE.Fourier.Fourier
import MathNote.PDE.Fourier.FourierSobolev

/-!
# 实数阶 Sobolev 空间 `H^s`（Evans §5.8.4 重写版的 Lean 侧）

对应 LaTeX 文件 `Chapter-05/section-08.tex` 中 `\subsection{Fourier变换方法}`
（第 310 行起的重写版）。

重写版把 `H^s(ℝⁿ)`（`s ∈ ℝ`）统一为**分布意义**下的 Bessel 权刻画

`u ∈ H^s  ⟺  (1+|ξ|²)^{s/2} 𝓕u ∈ L²`，

其中 `𝓕u` 是缓增分布意义下的 Fourier 变换。这样 `s < 0` 的情形也被包含
（此时 `H^s ⊄ L²`：例如 `n = 1` 时 Dirac 测度 `δ ∈ H^s` 当且仅当 `s < -1/2`）。
Lean 侧直接使用 mathlib 的 `TemperedDistribution.MemSobolev`（Bessel 位势定义），
它与上述 Bessel 权刻画等价，见 `memHs_iff_fourierWeight`。

## Lean 声明 ↔ LaTeX 标签

* `memHs` ↔ `definition:ch05-Hs`（配合 `eq:ch05-Hs-范数`）
* `memHs_iff_fourierWeight` ↔ `eq:ch05-Hs-范数`（Bessel 权刻画）
* `memHs_zero_iff` ↔ `theorem:ch05-H0`
* `memHs_mono` ↔ `theorem:ch05-Hs基本性质`(i)，即 `eq:ch05-Hs-单调`
* `memHs.add`、`memHs.neg`、`memHs.sub`、`memHs.smul`、`memHs_zero`
  ↔ `theorem:ch05-Hs基本性质`(ii)（线性结构与 `eq:ch05-Hs-范数公理`）
* `schwartz_memHs` ↔ `theorem:ch05-Hs稠密` 第一步（`C_c^∞ ⊆ H^s`）
* `memWkpOn_iff_memHs` ↔ `theorem:ch05-Hk-整数阶等价`（整数阶衔接，核心接点）
* `memWkpOn_imp_memHs` ↔ `theorem:ch05-Hs基本性质`(i) 与
  `theorem:Fourier刻画Hk` 合用得到的推论
* `fourierWeight` ↔ `definition:ch05-Bessel权` / `eq:ch05-Bessel权`
* `fourierWeight_mono` ↔ `lemma:ch05-Bessel权性质`(ii)
* `fourierWeight_nat_eq_sqrt`、`one_add_norm_pow_le_two_mul_fourierWeight`
  ↔ `lemma:ch05-Bessel权性质`(iii)，即 `eq:ch05-Bessel权-多项式控制`
* `memHkComplex`、`memHkComplex_ofReal` ↔ `definition:ch05-Hk-复值`（配合 `eq:ch05-Hk-范数`）
* `tendsto_fourierWeight_atTop_zero`、`one_add_rpow_unbounded_of_neg`
  ↔ `remark:ch05-Hs-负指数`（LaTeX 侧已同步改正，见下）
* `orderGrouping_counterexample`（在 `PolyEquiv.lean`）：`|y|^{2k} ≠ ∑_{|α|=k}|y^α|²`
  的数值反例（`n=2`、`k=2`、`y=(1,1)`：`3 < 4`）。笔记中**没有**
  `remark:ch05-阶数分组` 这一环境；对应的不等式是 `eq:齐次控制`
  （`section-08.tex:423`，`lemma:多项式等价` 证明的 Step 2）

**关于对照表**：笔记里**没有** `remark:ch05-Fourier-Lean对照` 这一环境（`.tex` 中不出现
关于 Lean / mathlib 的任何讨论）。本模块 docstring 上面那一节「Lean 声明 ↔ LaTeX 标签」
是本文件自带的对照表，只为阅读方便，不对应笔记的任何环境或 label。
-/

open MeasureTheory Filter
open scoped SchwartzMap FourierTransform ENNReal RealInnerProductSpace Topology

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ### `H^s` 的定义与线性结构 -/

/-- **`H^s(ℝⁿ)`（分布意义）**：`u ∈ H^s` 当且仅当 Bessel 位势
`(1+|ξ|²)^{s/2}𝓕u` 是 `L²` 函数。

对应 LaTeX `\label{definition:ch05-Hs}` 与 `\eqref{eq:ch05-Hs-范数}`；
这里采用 mathlib 的 `TemperedDistribution.MemSobolev`，其定义正是
「存在 `g ∈ L²` 使 `besselPotential s g = u`」。 -/
abbrev memHs (s : ℝ) (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) : Prop :=
  TemperedDistribution.MemSobolev s 2 f

/-- `H^0 = L²`：对应 LaTeX `\label{theorem:ch05-H0}`。 -/
theorem memHs_zero_iff {f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} :
    memHs 0 f ↔ ∃ g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      f = (g : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  simpa [memHs] using (TemperedDistribution.memSobolev_zero_iff (p := 2) (f := f))

/-- **单调性**：`s' ≤ s ⇒ H^s ⊆ H^{s'}`。

对应 LaTeX `\label{theorem:ch05-Hs基本性质}`(i) 与 `\eqref{eq:ch05-Hs-单调}`
（范数不增那部分见 LaTeX 中的 `w_{s'} ≤ w_s`）。 -/
theorem memHs_mono {s s' : ℝ} (h : s' ≤ s) {f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (hf : memHs s f) : memHs s' f :=
  TemperedDistribution.MemSobolev.mono h hf

/-- `H^s` 对加法封闭：对应 LaTeX `\label{theorem:ch05-Hs基本性质}`(ii)。 -/
theorem memHs.add {s : ℝ} {f g : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (hf : memHs s f) (hg : memHs s g) : memHs s (f + g) :=
  TemperedDistribution.MemSobolev.add hf hg

/-- `H^s` 对取负封闭：对应 LaTeX `\label{theorem:ch05-Hs基本性质}`(ii)。 -/
theorem memHs.neg {s : ℝ} {f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (hf : memHs s f) : memHs s (-f) :=
  TemperedDistribution.MemSobolev.neg hf

/-- `H^s` 对减法封闭：对应 LaTeX `\label{theorem:ch05-Hs基本性质}`(ii)。 -/
theorem memHs.sub {s : ℝ} {f g : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (hf : memHs s f) (hg : memHs s g) : memHs s (f - g) :=
  TemperedDistribution.MemSobolev.sub hf hg

/-- `H^s` 对数乘封闭：对应 LaTeX `\eqref{eq:ch05-Hs-范数公理}` 中的齐次性。 -/
theorem memHs.smul {s : ℝ} (c : ℂ) {f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (hf : memHs s f) : memHs s (c • f) :=
  TemperedDistribution.MemSobolev.smul c hf

/-- 零元属于每个 `H^s`。 -/
theorem memHs_zero (s : ℝ) : memHs s (0 : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :=
  TemperedDistribution.memSobolev_fun_zero (EuclideanSpace ℝ (Fin n)) ℂ s 2

/-- **Bessel 权刻画**：`u ∈ H^s` 当且仅当 `w_s 𝓕u` 是 `L²` 函数，其中
`w_s(ξ) = (1+‖ξ‖²)^{s/2}`。

对应 LaTeX `\label{definition:ch05-Hs}` 中的条件与 `\eqref{eq:ch05-Hs-范数}`。 -/
theorem memHs_iff_fourierWeight {s : ℝ} {f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} :
    memHs s f ↔ ∃ g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      TemperedDistribution.smulLeftCLM ℂ (fun ξ : fourierEuc n => (fourierWeight s ξ : ℂ))
        (𝓕 f) = (g : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  simpa [memHs, fourierWeight] using
    (TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier
      (s := s) (f := f) (E := EuclideanSpace ℝ (Fin n)) (F := ℂ))

/-! ### 与 `W^{k,2}` 的衔接（整数阶） -/

/-- **整数阶衔接定理**：对 `u ∈ L²(ℝⁿ)`，
`u ∈ W^{k,2}(ℝⁿ)`（弱导数意义，即 `MemWkpOn 2 k univ`）当且仅当
`u ∈ H^k(ℝⁿ)`（分布意义 / Bessel 权意义）。

对应 LaTeX `\label{theorem:ch05-Hk-整数阶等价}`；证明是已有的
`fourierCharacterizationHk`（见 `FourierSobolev.lean`），它建立了
弱导数框架 `MemWkpOn` 与 Bessel 位势框架 `MemSobolev` 之间的完整等价。 -/
theorem memWkpOn_iff_memHs {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 volume) :
    MemWkpOn 2 k Set.univ u ↔ memHs (k : ℝ) (fsDist hu) :=
  fourierCharacterizationHk hu

/-- **推论**：`W^{k,2}(ℝⁿ) ⊆ H^s(ℝⁿ)`，只要 `s ≤ k`。

对应 LaTeX `\label{theorem:ch05-Hs基本性质}`(i)（单调性）与
`\label{theorem:ch05-Hk-整数阶等价}` 合用。 -/
theorem memWkpOn_imp_memHs {k : ℕ} {s : ℝ} (hsk : s ≤ (k : ℝ))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume)
    (h : MemWkpOn 2 k Set.univ u) : memHs s (fsDist hu) :=
  memHs_mono hsk ((memWkpOn_iff_memHs hu).mp h)

/-- **Schwartz 函数属于每个 `H^s`**：对应 LaTeX
`\label{theorem:ch05-Hs稠密}` 的第一步 `C_c^∞ ⊆ H^s`
（光滑紧支函数是 Schwartz 函数，故只需证 Schwartz 情形）。 -/
theorem schwartz_memHs {s : ℝ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    memHs s (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :=
  SchwartzMap.memSobolev (p := 2) f

/-! ### Bessel 权的初等性质 -/

/-- Bessel 权 `w_s` 关于 `s` 单调不减：`s' ≤ s ⇒ w_{s'} ≤ w_s`。

对应 LaTeX 引理 5.9 `\label{lemma:ch05-Bessel权性质-2}` 的第二句
（同一标签的第一句 `s ≥ 0 ⇒ w_s ≥ 1` 见 `Fourier/Fourier.lean` 的
`one_le_fourierWeight`）。 -/
theorem fourierWeight_mono {s s' : ℝ} (h : s' ≤ s) (ξ : fourierEuc n) :
    fourierWeight s' ξ ≤ fourierWeight s ξ := by
  rw [fourierWeight, fourierWeight]
  exact Real.rpow_le_rpow_of_exponent_le
    (by linarith [sq_nonneg ‖ξ‖] : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2) (by linarith)

/-- `w_k(ξ) = sqrt((1+‖ξ‖²)^k)`（`k` 为非负整数）。

对应 LaTeX `\label{definition:ch05-Bessel权}` 中的权函数在整数阶的显式形式。 -/
theorem fourierWeight_nat_eq_sqrt (k : ℕ) (ξ : fourierEuc n) :
    fourierWeight (k : ℝ) ξ = Real.sqrt ((1 + ‖ξ‖ ^ 2) ^ k) := by
  rw [fourierWeight, Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 + ‖ξ‖ ^ 2) k,
    ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- **LaTeX 引理 5.9 `\label{lemma:ch05-Bessel权性质-3}` 的左半**：
`1 + ‖ξ‖^k ≤ 2 w_k(ξ)`，即 `\eqref{eq:ch05-Bessel权-多项式控制}` 的第一个不等号。

同一标签的**右半** `2 w_k(ξ) ≤ 2^{k/2+1}(1+‖ξ‖^k)` 由 `PolyEquiv.lean` 的
`two_mul_fourierWeight_le` 形式化（其平方形式即 `fourierWeight_sq_le`）。 -/
theorem one_add_norm_pow_le_two_mul_fourierWeight {k : ℕ} (ξ : fourierEuc n) :
    1 + ‖ξ‖ ^ k ≤ 2 * fourierWeight (k : ℝ) ξ := by
  rw [fourierWeight_nat_eq_sqrt]
  have h₁ : (1 : ℝ) ≤ Real.sqrt ((1 + ‖ξ‖ ^ 2) ^ k) := by
    rw [Real.one_le_sqrt]
    exact one_le_pow₀ (by linarith [sq_nonneg ‖ξ‖])
  have h₂ : ‖ξ‖ ^ k ≤ Real.sqrt ((1 + ‖ξ‖ ^ 2) ^ k) := by
    rw [Real.le_sqrt (pow_nonneg (norm_nonneg ξ) k) (by positivity), pow_two]
    calc ‖ξ‖ ^ k * ‖ξ‖ ^ k = (‖ξ‖ ^ 2) ^ k := by rw [← mul_pow, ← pow_two]
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg ‖ξ‖]) k
  linarith

end

/-! ## 复值 `H^k`（`definition:ch05-Hk-复值`） -/

/-- 复值函数的实部。 -/
def cplxRe (u : fourierEuc n → ℂ) : fourierEuc n → ℝ := fun x => (u x).re

/-- 复值函数的虚部。 -/
def cplxIm (u : fourierEuc n → ℂ) : fourierEuc n → ℝ := fun x => (u x).im

/-- **`definition:ch05-Hk-复值`**：复值 `H^k(ℝⁿ)`，即实部与虚部都属于实值
`H^k = W^{k,2}(ℝⁿ)`。

LaTeX 的定义是「`u ∈ L²(ℂ)` 且一切 `|α| ≤ k` 的弱导数 `D^αu` 存在且属 `L²(ℂ)`」。
复值弱导数按实部/虚部逐分量定义，故该定义等价于
`Re u ∈ H^k ∧ Im u ∈ H^k`——本库的弱导数理论（`HasWeakDerivMulti`/`MemWkpOn`）
只对实值函数建立，因此这里采用这个等价的**分量形式**作为定义。

`eq:ch05-Hk-范数` 的半范数在分量形式下就是两个 `wkpENorm 2 k` 之和；
对实值函数本条退化为 `MemWkpOn 2 k Set.univ`（`memHkComplex_ofReal`），
与 `definition:ch05-Wkp`/`definition:ch05-Wkp范数` 一致（`remark:ch05-Hk-与Wk2`）。 -/
def memHkComplex (k : ℕ) (u : fourierEuc n → ℂ) : Prop :=
  MemWkpOn 2 k Set.univ (cplxRe u) ∧ MemWkpOn 2 k Set.univ (cplxIm u)

/-- **复值 `H^k` 与实值 `H^k` 的一致性**：实值函数 `v` 作为复值函数属于复值 `H^k`
当且仅当 `v ∈ W^{k,2}`。

这正是 `remark:ch05-Hk-与Wk2` 的第一句（`H^k(ℝⁿ) = W^{k,2}(ℝⁿ)`）在复值定义下的
精确表述。 -/
theorem memHkComplex_ofReal {k : ℕ} {v : fourierEuc n → ℝ} :
    memHkComplex k (fun x => (v x : ℂ)) ↔ MemWkpOn 2 k Set.univ v := by
  have hre : cplxRe (fun x => (v x : ℂ)) = v := by
    funext x; exact Complex.ofReal_re (v x)
  have him : cplxIm (fun x => (v x : ℂ)) = (0 : fourierEuc n → ℝ) := by
    funext x; exact Complex.ofReal_im (v x)
  unfold memHkComplex
  rw [hre, him]
  exact ⟨fun h => h.1, fun h => ⟨h, memWkpOn_zero 2 k Set.univ⟩⟩

/-- 复值 `H^k` 对复线性组合封闭（逐分量）。 -/
theorem memHkComplex_zero (k : ℕ) :
    memHkComplex (n := n) k (0 : fourierEuc n → ℂ) := by
  have h0 : (0 : fourierEuc n → ℂ) = fun x => ((0 : fourierEuc n → ℝ) x : ℂ) := rfl
  rw [h0]
  exact memHkComplex_ofReal.mpr (memWkpOn_zero 2 k Set.univ)


/-! ## `remark:ch05-Hs-负指数`：为什么 Bessel 权不能写成 `1+\|y\|^s` -/

/-- **`remark:ch05-Hs-负指数` 的定量核心**：`s < 0` 时 Bessel 权
`w_s(y) = (1+|y|^2)^{s/2}`（`fourierWeight s`）在无穷远处**趋于 0**：
`(1+r^2)^{s/2} → 0`（`r → ∞`）。

这正是 `eq:ch05-Hs-范数` 为什么必须用 `(1+|y|^2)^{s/2}` 而不是 `1+|y|^s` 的原因：
`w_s → 0` 使加权条件随 `s` 减小而**变弱**，故 `H^s` 随 `s` 减小而增大
（与 `H^{-1} \supsetneq L^2` 相容）。

**对 LaTeX 原文的勘误（`remark:ch05-Hs-负指数`，Lean 侧已与 LaTeX 同步）**：
LaTeX 原文曾称 `s < 0` 时 `0 < 1+|y|^s \le 2`。该不等式只在
`|y| \ge 1` 成立；对 `|y| < 1`（`s < 0`）有 `|y|^s > 1`，且 `|y| \to 0^+` 时
`1+|y|^s \to +\infty`。故朴素权 `1+|y|^s` 在 `s<0` 时**无界**、并不是一个可用的权；
LaTeX 侧现已按此改正：`remark:ch05-Hs-负指数` 明确写出 `1\le 1+|y|^s\le 2` 只在
`|y|\ge 1` 上成立，并改按 Bessel 权（`w_s\le 1`、`w_s(y)\to 0`）论证。
「`1+|y|^s` 不能替代 Bessel 权」这一结论由本引理的衰减行为与
`one_add_rpow_unbounded_of_neg`（`1+|y|^s` 在 `|y|<1` 上无界）共同支持。 -/
theorem tendsto_fourierWeight_atTop_zero {s : ℝ} (hs : s < 0) :
    Tendsto (fun r : ℝ => (1 + r ^ 2) ^ (s / 2)) atTop (𝓝 0) := by
  have hy : 0 < -(s / 2) := by linarith
  have hev : (id : ℝ → ℝ) ≤ᶠ[atTop] fun r : ℝ => r ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    show r ≤ r ^ 2
    have h0 : (0 : ℝ) ≤ r * (r - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h2 : Tendsto (fun r : ℝ => r ^ 2) atTop atTop :=
    tendsto_atTop_mono' atTop hev tendsto_id
  have hbase : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 h2
  have hpow : Tendsto (fun r : ℝ => (1 + r ^ 2) ^ (-(s / 2))) atTop atTop :=
    (tendsto_rpow_atTop hy).comp hbase
  have hpos : ∀ r : ℝ, (0 : ℝ) < 1 + r ^ 2 := fun r => by positivity
  have heq : (fun r : ℝ => (1 + r ^ 2) ^ (s / 2))
      = fun r : ℝ => ((1 + r ^ 2) ^ (-(s / 2)))⁻¹ := by
    funext r
    simpa using (Real.rpow_neg (le_of_lt (hpos r)) (-(s / 2)))
  rw [heq]
  exact hpow.inv_tendsto_atTop

/-- **`remark:ch05-Hs-负指数` 的第二半：朴素权 `1+|y|^s` 在 `|y|<1` 上无界**。

`s < 0` 时对任意 `M` 都存在 `r ∈ (0,1)` 使 `M < 1 + r^s`；这正是
`1+|y|^s` **不能**替代 Bessel 权 `w_s(y) = (1+|y|^2)^{s/2}` 的原因：
LaTeX `remark:ch05-Hs-负指数` 指出 `1 \le 1+|y|^s \le 2` 只在 `|y| \ge 1` 上成立，
而本引理说明它在 `|y| < 1` 上无界（`|y| \to 0^+` 时 `1+|y|^s \to +\infty`）。

证明：`s < 0` 时 `r ^ s → +∞`（`r → 0^+`，`tendsto_rpow_neg_nhdsGT_zero`），
故在 `𝓝[>] 0` 中最终同时满足 `M - 1 < r^s`、`0 < r`、`r < 1`；该滤子非平凡，
取其中一点即得。 -/
theorem one_add_rpow_unbounded_of_neg {s : ℝ} (hs : s < 0) :
    ∀ M : ℝ, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ M < 1 + r ^ s := by
  intro M
  have hlim : Tendsto (fun r : ℝ => r ^ s) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_rpow_neg_nhdsGT_zero hs
  have hlt1 : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < 1 :=
    nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hr0 : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < r := self_mem_nhdsWithin
  have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), M - 1 < r ^ s ∧ 0 < r ∧ r < 1 :=
    (hlim.eventually (eventually_gt_atTop (M - 1))).and (hr0.and hlt1)
  obtain ⟨r, hrM, hr0', hr1⟩ := hev.exists
  exact ⟨r, hr0', hr1, by linarith⟩


end LeanProject.PDE
