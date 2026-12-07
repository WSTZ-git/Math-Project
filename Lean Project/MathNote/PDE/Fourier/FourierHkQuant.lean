import Mathlib
import MathNote.PDE.Fourier.PolyEquiv
import MathNote.PDE.WeakDeriv.WkpNorm

/-!
# Evans §5.8.4 的定量部分：多重指标求导-变换交换、弱导数代表对齐、整数阶范数等价

对应 LaTeX `Chapter-05/section-08.tex` 第 310 行起的重写版（`subsection:ch05-Fourier`）。

## 本文件的内容

### ① 多重指标求导与 Fourier 变换的交换

LaTeX `theorem:ch05-Fourier-L2等距反演` 之 (iii)，即 `eq:ch05-Fourier-求导交换`：
`\widehat{D^\alpha u} = (iy)^\alpha\widehat{u}`。

mathlib 只提供单方向的 `TemperedDistribution.fourier_lineDerivOp_eq`
`\mathcal{F}(\partial_m f) = 2\pi i\,\langle\cdot,m\rangle\,\mathcal{F}f`；
本文件对方向列表 `is : MultiIndex n = List (Fin n)` 归纳，得到
`fourier_fsIterDeriv`：`\mathcal{F}(\partial^{is} U) = \mathrm{sym}(is)\cdot\mathcal{F}U`，
其中 `fourierSymbol is` 是乘子 `\prod_{i\in is} 2\pi i\,\langle\xi,e_i\rangle`。

**关于 `2\pi` 的说明**：本工程用 mathlib 的 `Real.fourierIntegral`（约定 `\int e^{-2\pi i\xi\cdot x}`），
而 Evans / 本笔记的约定 `\eqref{eq:ch05-Fourier-约定}` 是 `(2\pi)^{-n/2}\int e^{-ix\cdot y}`。
两者相差 `\xi \mapsto 2\pi\xi` 的伸缩，故本文件中的符号带 `2\pi` 因子；
笔记里的 `(iy)^\alpha` 对应本文件的 `(2\pi i\xi)^\alpha`。绝对值
`|(2\pi i\xi)^\alpha| = (2\pi)^{|\alpha|}|\xi^\alpha|`，
这一因子在 `hkNorm_compare_fourierWeight` 的常数中显式出现。

### ② 弱导数代表与 `fsDist` 的 `L^2` 元素对齐

`fs_iterDeriv_eq_fsCplx`：`W^{k,2}` 中函数沿 `is` 的迭代分布导数
`fsIterDeriv (fsDist hu) is` 恰是**弱导数任一代表元** `g` 的复值化 `fsCplx hg`
（而 `fsDist hg = ↑(fsCplx hg)` 按定义）。这打通了 `wkpENorm` 里 `Classical.choose`
选出的 a.e. 类与 `fsDist` 的 `L^2` 元素，是定量不等式的前置。

### ③ 整数阶双边范数等价

* `fourierWeight_sq_le`、`one_add_norm_pow_sq_le_four_mul_fourierWeight_sq`
  （`PolyEquiv.lean`）= `eq:Fourier-Hk-222`、`eq:Fourier-Hk-211`；
* `polyConstA_mul_sq_le_polySum`、`polySum_le_polyConstB_mul_sq`（`PolyEquiv.lean`）
  = `eq:多项式等价`；
* `hkNormC1`、`hkNormC2` = LaTeX `theorem:Fourier刻画Hk-严谨` 证明中的
  `C_1 = \frac{1}{2\sqrt{B_{n,k}}}`、`C_2 = 2^{\frac{k}{2}}\sqrt{2(1+k!)}`；
* `fourierWeight_sq_compare_polySum` = `eq:ch05-整数阶-范数等价` 的**权函数层面**内容：
  `C_1^2\,\|u\|_{H^k}^2 \le \|w_k\widehat u\|^2 \le C_2^2\,\|u\|_{H^k}^2`
  在逐点意义下的三个权 `w_k^2`、`\sum_{|\alpha|\le k}|\xi^\alpha|^2`、
  `(1+\|\xi\|^k)^2` 之间的双向控制；
* `fourierHk_norm_constants` = `eq:Fourier-Hk-20` 的两个常数
  `\frac{1}{\sqrt{B_{n,k}}}` 与 `\sqrt{2(1+k!)}`。
* `polyConstUnif`、`polyEquiv_unif`（④ 节）= `eq:多项式等价` 的**统一常数**版：
  `C_{n,k}=\max\{N_{n,k},2(1+k!)\}`，对一切 `k\ge0` 用**同一个**常数给出双边估计；
  与 `polyConstA`/`polyConstB` 的关系见 ④ 节开头（并已形式化）；
* `fourierWeight_sq_compare_polySum_unif`（④ 节）= 上述统一常数在 **Bessel 权层面**的版本。

**积分化的进展**：逐点控制"积分化"成 `L^2` 范数不等式的**单侧**已在
`FourierHkNorm.lean` 中完成（`norm_fsCplx_le_bessel`），其中
`‖D^\alpha u‖_{L^2} \le (2\pi)^{|\alpha|}\|u\|_{H^k}`。
关键技巧是把无界符号 `\xi^\alpha` 除进 Bessel 权（`hkQuotSymbol`），使之有界，
从而 `Lp.toTemperedDistribution_smul_eq` 可用。
反方向 `\|u\|_{H^k} \le C\sum_{|\alpha|\le k}\|D^\alpha u\|_{L^2}` 已在
`FourierHkReverseMain.lean` 中完成（`norm_hsBesselLp_le_sum_iterDeriv`，常数 `C = 2^{(k+2)/2}`）。
-/

set_option maxHeartbeats 1000000

open MeasureTheory Filter Finset
open scoped SchwartzMap FourierTransform ENNReal RealInnerProductSpace Topology

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ### ① 多重指标求导与 Fourier 变换的交换 -/

/-- 单方向线性乘子 `\xi \mapsto \langle\xi, e_i\rangle`（复值化）。 -/
def lineInner (i : Fin n) : fourierEuc n → ℂ :=
  fun ξ => (inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℂ)

/-- 单方向的 Fourier 符号 `\xi \mapsto 2\pi i\,\langle\xi,e_i\rangle`
（mathlib 的 `Real.fourierIntegral` 约定下 `\mathcal{F}(\partial_{e_i}f)` 的乘子）。 -/
def lineSymbol (i : Fin n) : fourierEuc n → ℂ :=
  fun ξ => 2 * (Real.pi : ℂ) * Complex.I * lineInner i ξ

/-- 方向列表 `is` 对应的 Fourier 符号 `\prod_{i\in is} 2\pi i\langle\xi,e_i\rangle`。 -/
def fourierSymbol (is : MultiIndex n) : fourierEuc n → ℂ :=
  fun ξ => (is.map (fun i => lineSymbol i ξ)).prod

theorem lineInner_hasTemperateGrowth (i : Fin n) :
    Function.HasTemperateGrowth (lineInner i) := by
  unfold lineInner
  fun_prop

theorem lineSymbol_hasTemperateGrowth (i : Fin n) :
    Function.HasTemperateGrowth (lineSymbol i) := by
  unfold lineSymbol lineInner
  fun_prop

theorem fourierSymbol_hasTemperateGrowth (is : MultiIndex n) :
    Function.HasTemperateGrowth (fourierSymbol is) := by
  induction is with
  | nil =>
      have h : fourierSymbol (n := n) [] = fun _ => (1 : ℂ) := rfl
      rw [h]
      fun_prop
  | cons i is ih =>
      have h : fourierSymbol (n := n) (i :: is) =
          fun ξ => fourierSymbol is ξ * lineSymbol i ξ := by
        funext ξ
        simp only [fourierSymbol, List.map_cons, List.prod_cons]
        ring
      rw [h]
      exact ih.mul (lineSymbol_hasTemperateGrowth i)

theorem fourierSymbol_nil : fourierSymbol (n := n) [] = fun _ => (1 : ℂ) := rfl

theorem fourierSymbol_cons (i : Fin n) (is : MultiIndex n) :
    fourierSymbol (n := n) (i :: is) = fun ξ => fourierSymbol is ξ * lineSymbol i ξ := by
  funext ξ
  simp only [fourierSymbol, List.map_cons, List.prod_cons]
  ring

/-- **① 多重指标求导-变换交换**：
`\mathcal{F}(\partial^{is}U) = \bigl(\prod_{i \in is} 2\pi i\langle\xi,e_i\rangle\bigr)\cdot\mathcal{F}U`。

对应 LaTeX `theorem:ch05-Fourier-L2等距反演` 之 (iii)（`eq:ch05-Fourier-求导交换`）的
多重指标形式，即 `\label{theorem:ch05-Fourier-L2等距反演-3}`。
证明对方向列表 `is` 归纳，每步用 mathlib 的单方向公式
`TemperedDistribution.fourier_lineDerivOp_eq` 与乘子的复合公式
`TemperedDistribution.smulLeftCLM_smulLeftCLM_apply`、`smulLeftCLM_smul`。 -/
theorem fourier_fsIterDeriv (U : 𝓢'(fourierEuc n, ℂ)) (is : MultiIndex n) :
    𝓕 (fsIterDeriv U is) =
      TemperedDistribution.smulLeftCLM ℂ (fourierSymbol is) (𝓕 U) := by
  induction is with
  | nil =>
      rw [fsIterDeriv_nil, fourierSymbol_nil, TemperedDistribution.smulLeftCLM_const,
        one_smul]
  | cons i is ih =>
      have hinner_tg : Function.HasTemperateGrowth
          (fun x : fourierEuc n => (inner ℝ x (EuclideanSpace.single i (1 : ℝ)) : ℂ)) := by
        fun_prop
      have hsym : ((2 * (Real.pi : ℂ) * Complex.I) •
          (fun x : fourierEuc n => (inner ℝ x (EuclideanSpace.single i (1 : ℝ)) : ℂ)))
          = lineSymbol i := by
        funext ξ
        simp only [Pi.smul_apply, smul_eq_mul, lineSymbol, lineInner]
      rw [fsIterDeriv_cons, TemperedDistribution.fourier_lineDerivOp_eq, ih,
        fourierSymbol_cons]
      have hstep : (2 * (Real.pi : ℂ) * Complex.I) •
          (TemperedDistribution.smulLeftCLM ℂ
            (fun x : fourierEuc n => (inner ℝ x (EuclideanSpace.single i (1 : ℝ)) : ℂ)))
            ((TemperedDistribution.smulLeftCLM ℂ (fourierSymbol is)) (𝓕 U))
          = (TemperedDistribution.smulLeftCLM ℂ (lineSymbol i))
            ((TemperedDistribution.smulLeftCLM ℂ (fourierSymbol is)) (𝓕 U)) := by
        rw [← smul_apply,
          ← TemperedDistribution.smulLeftCLM_smul hinner_tg
            (2 * (Real.pi : ℂ) * Complex.I), hsym]
      rw [hstep]
      exact TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
        (fourierSymbol_hasTemperateGrowth is) (lineSymbol_hasTemperateGrowth i) (𝓕 U)

/-! ### ② 弱导数代表与 `fsDist` 的 `L^2` 元素对齐 -/

/-- **② 弱导数的复值化就是迭代分布导数的 `L^2` 代表**：
若 `u ∈ W^{k,2}` 且 `g` 是 `u` 沿 `is` 的任一弱导数代表（`|is| ≤ k`），
则 `fsIterDeriv (fsDist hu) is = ↑(fsCplx hg)`。

这是 `fs_iterDeriv_eq_fsDist` 的复值化改写：`wkpENorm` 中 `Classical.choose`
选出的 a.e. 类与 `fsDist` 给出的 `L^2` 元素由此对应起来。

对应 LaTeX `theorem:ch05-Fourier-L2等距反演`(iii) 与 `eq:Fourier-Hk-21` 之间的对照。 -/
theorem fs_iterDeriv_eq_fsCplx {m : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 volume) (h : MemWkpOn 2 m Set.univ u) {is : MultiIndex n}
    (his : is.length ≤ m) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g 2 volume)
    (hgm : HasWeakDerivMulti u is g) :
    fsIterDeriv (fsDist hu) is =
      ((fsCplx hg : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :=
  (fs_iterDeriv_eq_fsDist hu h is his g hg hgm).trans rfl

/-- **②′ `wkpENorm` 的加项对齐**：`wkpENorm` 中 `Classical.choose` 取出的弱导数代表
`g` 与 `fsIterDeriv (fsDist hu) is` 的 `L^2` 代表 `fsCplx hg` 在 `α` 意义下逐点一致，
因此二者给出同一个 `L^2` 元素（`Lp` 由 a.e. 类决定）。

这把 `WeakDeriv/WkpNorm.lean` 的 `wkpENorm` 与 Bessel 位势侧的 `L^2` 元素直接对齐。 -/
theorem fsCplx_iterDeriv_rep_ae_eq {m : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume)
    (h : MemWkpOn 2 m Set.univ u) {is : MultiIndex n} (his : is.length ≤ m)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g 2 volume)
    (hgm : HasWeakDerivMulti u is g) :
    fsIterDeriv (fsDist hu) is =
        ((fsCplx hg : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
          𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) ∧
      (∀ᵐ x : EuclideanSpace ℝ (Fin n), (fsCplx hg : EuclideanSpace ℝ (Fin n) → ℂ) x
        = (g x : ℂ)) :=
  ⟨fs_iterDeriv_eq_fsCplx hu h his hg hgm, fsCplx_coeFn hg⟩

/-! ### ③ 整数阶范数等价：权函数层面的常数 -/

/-- `eq:多项式等价-常数` 中的 `A_{n,k} = \dfrac{1}{1+\sqrt{k!}+k!}`。 -/
def polyConstA (k : ℕ) : ℝ :=
  1 / (1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ))

/-- `eq:多项式等价-常数` 中的 `B_{n,k} = 2^{2k}N_{n,k}`。 -/
def polyConstB (n : ℕ) (k : ℕ) : ℝ := (2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ)

/-- `eq:Fourier-Hk-等价范数11` 的下方常数 `C_1 = \dfrac{1}{2\sqrt{B_{n,k}}}`
（LaTeX `theorem:Fourier刻画Hk-严谨` 证明末尾）。 -/
def hkNormC1 (k : ℕ) : ℝ :=
  1 / (2 * Real.sqrt ((2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ)))

/-- `eq:Fourier-Hk-等价范数11` 的上方常数
`C_2 = 2^{\frac{k}{2}}\sqrt{2(1+k!)}`（LaTeX `theorem:Fourier刻画Hk-严谨` 证明末尾）。 -/
def hkNormC2 (k : ℕ) : ℝ :=
  (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (2 * (1 + (Nat.factorial k : ℝ)))

/-- `eq:Fourier-Hk-20` 右端的常数 `\sqrt{2(1+k!)}`。 -/
def hkNormUpperConst (k : ℕ) : ℝ := Real.sqrt (2 * (1 + (Nat.factorial k : ℝ)))

/-- `eq:Fourier-Hk-20` 左端的常数 `\dfrac{1}{\sqrt{B_{n,k}}}`，
其中 `B_{n,k} = 2^{2k}N_{n,k}`。 -/
def hkNormLowerConst (k : ℕ) : ℝ :=
  1 / Real.sqrt ((2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ))

theorem hkNormUpperConst_nonneg (k : ℕ) : 0 ≤ hkNormUpperConst k :=
  Real.sqrt_nonneg _

theorem multiIndexCount_pos (k : ℕ) : 0 < multiIndexCount (n := n) k :=
  Finset.card_pos.mpr ⟨0, zero_mem_multiIndexBox k⟩

theorem polyConstB_pos (k : ℕ) :
    (0 : ℝ) < (2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ) := by
  have h1 : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := by positivity
  have h2 : (0 : ℝ) < (multiIndexCount (n := n) k : ℝ) := by
    exact_mod_cast multiIndexCount_pos (n := n) k
  exact mul_pos h1 h2

theorem hkNormLowerConst_pos (k : ℕ) : 0 < hkNormLowerConst (n := n) k := by
  unfold hkNormLowerConst
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (polyConstB_pos (n := n) k))

/-- **`eq:Fourier-Hk-20` 的右半不等式（权函数层面）**：
`\bigl(1+|\xi|^k\bigr)^2 \le 2(1+k!)\,\sum_{|\alpha|\le k}|\xi^\alpha|^2`。

即 `\bigl(1+|\xi|^k\bigr) \le \sqrt{2(1+k!)}\;\Bigl(\sum_{|\alpha|\le k}|\xi^\alpha|^2\Bigr)^{1/2}`，
逐点成立；与 `eq:Fourier-Hk-21`（`\int|y^\alpha|^2|\widehat u|^2 = \int|D^\alpha u|^2`）
合用即得 `eq:Fourier-Hk-20` 的右半。 -/
theorem one_add_norm_pow_le_upperConst_mul_sqrt_polySum (k : ℕ) (ξ : fourierEuc n) :
    1 + ‖ξ‖ ^ k ≤ hkNormUpperConst k * Real.sqrt (polySum k ξ) := by
  have hP : (0 : ℝ) ≤ polySum k ξ := polySum_nonneg k ξ
  have h := one_add_norm_pow_sq_le_two_mul_factorial_mul_polySum (n := n) k ξ
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ k := by positivity
  have hC : (0 : ℝ) ≤ hkNormUpperConst k := hkNormUpperConst_nonneg k
  have hsq : (hkNormUpperConst k * Real.sqrt (polySum k ξ)) ^ 2
      = 2 * (1 + (Nat.factorial k : ℝ)) * polySum k ξ := by
    rw [mul_pow, Real.sq_sqrt hP]
    unfold hkNormUpperConst
    rw [Real.sq_sqrt (by positivity)]
  have hsq2 : (1 + ‖ξ‖ ^ k) ^ 2
      ≤ (hkNormUpperConst k * Real.sqrt (polySum k ξ)) ^ 2 := by
    rw [hsq]; exact h
  exact (pow_le_pow_iff_left₀ (le_of_lt hpos) (mul_nonneg hC (Real.sqrt_nonneg _)) (by norm_num)).mp
    hsq2

/-- **`eq:Fourier-Hk-20` 的左半不等式（权函数层面）**：
`\sum_{|\alpha|\le k}|\xi^\alpha|^2 \le B_{n,k}\bigl(1+|\xi|^k\bigr)^2`，
即 `\dfrac{1}{\sqrt{B_{n,k}}}\Bigl(\sum_{|\alpha|\le k}|\xi^\alpha|^2\Bigr)^{1/2}
\le 1+|\xi|^k`。 -/
theorem lowerConst_mul_sqrt_polySum_le_one_add_norm_pow (k : ℕ) (ξ : fourierEuc n) :
    hkNormLowerConst (n := n) k * Real.sqrt (polySum k ξ) ≤ 1 + ‖ξ‖ ^ k := by
  have hP : (0 : ℝ) ≤ polySum k ξ := polySum_nonneg k ξ
  have h := polySum_le_polyConstB_mul_sq (n := n) k ξ
  have hB : (0 : ℝ) < (2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ) :=
    polyConstB_pos (n := n) k
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ k := by positivity
  have hsq : (hkNormLowerConst (n := n) k * Real.sqrt (polySum k ξ)) ^ 2
      = polySum k ξ / ((2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt hP]
    unfold hkNormLowerConst
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hB)]
    ring
  have hbound : polySum k ξ / ((2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ))
      ≤ (1 + ‖ξ‖ ^ k) ^ 2 := by
    rw [div_le_iff₀ hB]
    calc polySum k ξ
        ≤ (2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ) * (1 + ‖ξ‖ ^ k) ^ 2 := h
      _ = (1 + ‖ξ‖ ^ k) ^ 2 * ((2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ)) := by
          ring
  have hsq2 : (hkNormLowerConst (n := n) k * Real.sqrt (polySum k ξ)) ^ 2
      ≤ (1 + ‖ξ‖ ^ k) ^ 2 := by
    rw [hsq]; exact hbound
  exact (pow_le_pow_iff_left₀ (mul_nonneg (le_of_lt (hkNormLowerConst_pos k)) (Real.sqrt_nonneg _))
    (le_of_lt hpos) (by norm_num)).mp hsq2

/-- **`eq:ch05-整数阶-范数等价`（权函数层面）**：三个权
`w_k^2`、`\sum_{|\alpha|\le k}|\xi^\alpha|^2`、`(1+|\xi|^k)^2` 之间的双向控制。

即存在只依赖于 `n,k` 的显式常数使
`\frac{1}{4B_{n,k}}w_k^2 \le \sum_{|\alpha|\le k}|\xi^\alpha|^2 \le 4B_{n,k}w_k^2`
（`k\ge1`）。 -/
theorem fourierWeight_sq_compare_polySum {k : ℕ} (hk : 1 ≤ k) (ξ : fourierEuc n) :
    polyConstA k / (2 : ℝ) ^ k * fourierWeight (k : ℝ) ξ ^ 2 ≤ polySum k ξ ∧
      polySum k ξ ≤ 4 * ((2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ)) *
        fourierWeight (k : ℝ) ξ ^ 2 := by
  have hA := polyConstA_mul_sq_le_polySum (n := n) hk ξ
  have hB := polySum_le_polyConstB_mul_sq (n := n) k ξ
  have h1 := one_add_norm_pow_sq_le_four_mul_fourierWeight_sq (n := n) k ξ
  have h2 := fourierWeight_sq_le (n := n) k ξ
  have hQ : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ k) ^ 2 := by positivity
  have hW : (0 : ℝ) ≤ fourierWeight (k : ℝ) ξ ^ 2 := by positivity
  have hA0 : (0 : ℝ) < 1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ) := by
    positivity
  have hAeq : polyConstA k = 1 / (1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ)) :=
    rfl
  have hA' : polyConstA k * (1 + ‖ξ‖ ^ k) ^ 2 ≤ polySum k ξ := by
    rw [hAeq]
    exact hA
  constructor
  · -- `A/2^k · w_k^2 ≤ P`
    have hAk : polyConstA k / (2 : ℝ) ^ k * fourierWeight (k : ℝ) ξ ^ 2
        ≤ polyConstA k / (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (1 + ‖ξ‖ ^ k) ^ 2) := by
      have hc : (0 : ℝ) ≤ polyConstA k / (2 : ℝ) ^ k := by
        have : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have : (0 : ℝ) < polyConstA k := by
          rw [hAeq]; positivity
        positivity
      exact mul_le_mul_of_nonneg_left h2 hc
    have hsimp : polyConstA k / (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (1 + ‖ξ‖ ^ k) ^ 2)
        = polyConstA k * (1 + ‖ξ‖ ^ k) ^ 2 := by
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp
    rw [hsimp] at hAk
    linarith [hAk, hA']
  · -- `P ≤ 4B · w_k^2`
    have h4B : polySum k ξ ≤ 4 * ((2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ)) *
        fourierWeight (k : ℝ) ξ ^ 2 := by
      have hB' : polySum k ξ
          ≤ ((2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ)) * (1 + ‖ξ‖ ^ k) ^ 2 := hB
      have hB0 : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ) := by positivity
      calc polySum k ξ
          ≤ ((2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ)) * (1 + ‖ξ‖ ^ k) ^ 2 := hB'
        _ ≤ ((2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ)) *
              (4 * fourierWeight (k : ℝ) ξ ^ 2) := mul_le_mul_of_nonneg_left h1 hB0
        _ = 4 * ((2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ)) *
              fourierWeight (k : ℝ) ξ ^ 2 := by ring
    exact h4B

/-! ### ④ 统一常数 `C_{n,k}`：一个常数覆盖一切 `k\ge0`

LaTeX 侧 `lemma:多项式等价`（`eq:多项式等价`）已改用**单一常数**

$$C_{n,k}:=\max\{N_{n,k},\,2(1+k!)\},$$

使同一个不等式对**一切** `k\ge0` 成立（`k=0` 不再单列）：

$$\frac{1}{C_{n,k}}\bigl(1+\|\xi\|^k\bigr)^2\ \le\
\sum_{|\alpha|\le k}|\xi^\alpha|^2\ \le\ C_{n,k}\bigl(1+\|\xi\|^k\bigr)^2.$$

本节新增 `polyConstUnif`、`polyEquiv_unif`；**原有的 `polyConstA`、`polyConstB`、
`polyEquiv_constants`（⑤ 节）一律不动**，以免破坏下游。两者的关系（均已在
`#### `C_{n,k}` 与 `polyConstA`/`polyConstB` 的定量关系` 小节形式化）：

* **上界**：`N_{n,k}\le C_{n,k}`（`multiIndexCount_le_polyConstUnif`，`le_max_left`）。
  因 `polyConstB n k = 2^{2k}N_{n,k}\ge N_{n,k}`（`multiIndexCount_le_polyConstB`），
  `polyEquiv_constants` 的上界由 `polyEquiv_unif` 的右半**蕴含**——统一版在
  `N_{n,k}` 一侧其实更紧；
* **下界**：`\sqrt{k!}\le k!`（`sqrt_factorial_le_factorial`，因 `k!\ge1`）给出
  `1+\sqrt{k!}+k!\le1+2k!\le2(1+k!)\le C_{n,k}`
  （`one_add_sqrt_factorial_add_factorial_le_polyConstUnif`），故
  `1/C_{n,k}\le A_{n,k}`（`inv_polyConstUnif_le_polyConstA`），
  `polyEquiv_constants` 的下界（`k\ge1`）由 `polyEquiv_unif` 的左半**蕴含**；
* 即统一版的常数比旧版**更粗**（下界一侧），但**对 `k=0` 也有效**且**只用一个常数**；
  两者只差常数，所有下游结论不受影响。

`k=0` 时 `N_{n,0}=1`、`2(1+0!)=4`，故 `C_{n,0}=4`，与 `remark:ch05-常数反例`
（`one_add_norm_pow_sq_zero_eq_four_mul_polySum`：此时 `Q=4P`）一致。 -/

/-- 统一常数
$$C_{n,k}=\max\{N_{n,k},\,2(1+k!)\},$$
同时充当 `eq:多项式等价` 的上、下界常数，对一切 `k\ge0` 有效。

与 `polyConstA`（下界常数，仅 `k\ge1`）、`polyConstB`（上界常数 `2^{2k}N_{n,k}`）的
关系见本节开头：旧的两条陈述都可由 `polyEquiv_unif` 蕴含（只差常数）。 -/
noncomputable def polyConstUnif (n : ℕ) (k : ℕ) : ℝ :=
  max (multiIndexCount (n := n) k : ℝ) (2 * (1 + (Nat.factorial k : ℝ)))

theorem polyConstUnif_pos (n k : ℕ) : 0 < polyConstUnif n k := by
  have h : (0 : ℝ) < 2 * (1 + (Nat.factorial k : ℝ)) := by positivity
  exact lt_of_lt_of_le h (le_max_right _ _)

/-! #### `C_{n,k}` 与 `polyConstA`/`polyConstB` 的定量关系 -/

/-- `N_{n,k} ≤ C_{n,k}`：统一常数不小于指标个数。 -/
theorem multiIndexCount_le_polyConstUnif (n k : ℕ) :
    (multiIndexCount (n := n) k : ℝ) ≤ polyConstUnif n k := by
  rw [polyConstUnif]
  exact le_max_left _ _

/-- `2(1+k!) ≤ C_{n,k}`：统一常数不小于 LaTeX 中的第二项。 -/
theorem two_mul_one_add_factorial_le_polyConstUnif (n k : ℕ) :
    2 * (1 + (Nat.factorial k : ℝ)) ≤ polyConstUnif n k := by
  rw [polyConstUnif]
  exact le_max_right _ _

/-- `√(k!) ≤ k!`（因 `k! ≥ 1`）。 -/
theorem sqrt_factorial_le_factorial (k : ℕ) :
    Real.sqrt (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) := by
  rw [Real.sqrt_le_iff]
  have h1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by
    have h := Nat.factorial_pos k
    exact_mod_cast h
  exact ⟨by linarith, by nlinarith⟩

/-- `1 + √(k!) + k! ≤ 2(1+k!)`。 -/
theorem one_add_sqrt_factorial_add_factorial_le_two_mul_one_add_factorial (k : ℕ) :
    1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ)
      ≤ 2 * (1 + (Nat.factorial k : ℝ)) := by
  have h := sqrt_factorial_le_factorial k
  linarith

/-- `1 + √(k!) + k! ≤ C_{n,k}`。 -/
theorem one_add_sqrt_factorial_add_factorial_le_polyConstUnif (n k : ℕ) :
    1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ) ≤ polyConstUnif n k :=
  le_trans (one_add_sqrt_factorial_add_factorial_le_two_mul_one_add_factorial k)
    (two_mul_one_add_factorial_le_polyConstUnif n k)

/-- **`polyEquiv_constants` 的下界被统一常数蕴含**：`(C_{n,k})⁻¹ ≤ A_{n,k}`。 -/
theorem inv_polyConstUnif_le_polyConstA (n k : ℕ) :
    (polyConstUnif n k)⁻¹ ≤ polyConstA k := by
  have hK : (0 : ℝ) < 1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ) := by
    positivity
  have hKC := one_add_sqrt_factorial_add_factorial_le_polyConstUnif n k
  have h := one_div_le_one_div_of_le hK hKC
  simpa [polyConstA, one_div] using h

/-- **`polyEquiv_constants` 的上界被统一常数蕴含**：`N_{n,k} ≤ B_{n,k} = 2^{2k}N_{n,k}`。 -/
theorem multiIndexCount_le_polyConstB (n k : ℕ) :
    (multiIndexCount (n := n) k : ℝ) ≤ polyConstB n k := by
  rw [polyConstB]
  have hN : (0 : ℝ) ≤ (multiIndexCount (n := n) k : ℝ) := by positivity
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := one_le_pow₀ (by norm_num)
  nlinarith

/-- `eq:多项式等价` 统一形式的**下界方向**：`(1+\|\xi\|^k)^2 \le C_{n,k}\,P(\xi)`，
对一切 `k\ge0` 成立（由 `2(1+k!)\le C_{n,k}` 与统一形式的引理直接乘出）。 -/
theorem one_add_norm_pow_sq_le_polyConstUnif_mul_polySum (n k : ℕ) (ξ : fourierEuc n) :
    (1 + ‖ξ‖ ^ k) ^ 2 ≤ polyConstUnif n k * polySum k ξ := by
  have h1 := one_add_norm_pow_sq_le_two_mul_factorial_mul_polySum (n := n) k ξ
  have h2 : 2 * (1 + (Nat.factorial k : ℝ)) ≤ polyConstUnif n k :=
    two_mul_one_add_factorial_le_polyConstUnif n k
  exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (polySum_nonneg k ξ))

/-- **统一形式的多项式等价**（对一切 `k\ge0`，**一个**常数）：
$$\frac{1}{C_{n,k}}\bigl(1+\|\xi\|^k\bigr)^2\ \le\ \sum_{|\alpha|\le k}|\xi^\alpha|^2
\ \le\ C_{n,k}\bigl(1+\|\xi\|^k\bigr)^2.$$

这是 `eq:多项式等价` 的统一常数版：右半用 `polySum_le_card_mul` 与 `N_{n,k}\le C_{n,k}`，
左半用 `one_add_norm_pow_sq_le_polyConstUnif_mul_polySum` 与 `C_{n,k}>0`。

`k=0` 时 `Q=(1+\|\xi\|^0)^2=4`、`P\equiv1`、`C_{n,0}=\max\{1,4\}=4`，故**左半取等号**
（`Q/C_{n,0}=1=P`），而右半此时是 `1\le16`，**不**取等号（`remark:ch05-常数反例` 说的是
`Q=4P` 这个等式，即 `one_add_norm_pow_sq_zero_eq_four_mul_polySum`，与本条的右半不冲突）。 -/
theorem polyEquiv_unif (n k : ℕ) (ξ : fourierEuc n) :
    (polyConstUnif n k)⁻¹ * (1 + ‖ξ‖ ^ k) ^ 2 ≤ polySum k ξ ∧
      polySum k ξ ≤ polyConstUnif n k * (1 + ‖ξ‖ ^ k) ^ 2 := by
  have hC : (0 : ℝ) < polyConstUnif n k := polyConstUnif_pos n k
  have hQ : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ k) ^ 2 := by positivity
  constructor
  · -- 左半：`Q ≤ C·P`，两边乘 `C⁻¹ > 0`
    have hQC := one_add_norm_pow_sq_le_polyConstUnif_mul_polySum n k ξ
    calc (polyConstUnif n k)⁻¹ * (1 + ‖ξ‖ ^ k) ^ 2
        ≤ (polyConstUnif n k)⁻¹ * (polyConstUnif n k * polySum k ξ) :=
          mul_le_mul_of_nonneg_left hQC (inv_nonneg.mpr hC.le)
      _ = polySum k ξ := by
          rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
  · -- 右半：`N_{n,k} ≤ C_{n,k}`
    have h1 := polySum_le_card_mul (n := n) k ξ
    have h2 : (multiIndexCount (n := n) k : ℝ) ≤ polyConstUnif n k :=
      multiIndexCount_le_polyConstUnif n k
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hQ)

/-- **Fourier 刻画（Bessel 权层面）的统一常数版**：Bessel 权 `w_k` 与多项式权
`P(\xi)=\sum_{|\alpha|\le k}|\xi^\alpha|^2` 由**同一个** `C_{n,k}` 双向控制：
$$\frac{1}{2^kC_{n,k}}\,w_k(\xi)^2\ \le\ P(\xi)\ \le\ 4\,C_{n,k}\,w_k(\xi)^2,$$
对一切 `k\ge0` 成立。

这是 `fourierWeight_sq_compare_polySum`（两个常数、仅 `k\ge1`）的统一常数版：
`eq:Fourier-Hk-222`（`w_k^2\le2^k(1+\|\xi\|^k)^2`）与
`eq:Fourier-Hk-211`（`(1+\|\xi\|^k)^2\le4w_k^2`）把 `polyEquiv_unif` 搬到 `w_k` 上。
右侧因子 `4`、左侧因子 `2^k` 来自这两条权比较，与 `C_{n,k}` 本身无关。 -/
theorem fourierWeight_sq_compare_polySum_unif (n k : ℕ) (ξ : fourierEuc n) :
    ((2 : ℝ) ^ k * polyConstUnif n k)⁻¹ * fourierWeight (k : ℝ) ξ ^ 2 ≤ polySum k ξ ∧
      polySum k ξ ≤ 4 * polyConstUnif n k * fourierWeight (k : ℝ) ξ ^ 2 := by
  have hC : (0 : ℝ) < polyConstUnif n k := polyConstUnif_pos n k
  have hQC := one_add_norm_pow_sq_le_polyConstUnif_mul_polySum n k ξ
  constructor
  · -- `w_k^2 ≤ 2^k·Q ≤ 2^k·(C·P) = (2^k C)·P`
    have hw := fourierWeight_sq_le (n := n) k ξ
    have hmain : fourierWeight (k : ℝ) ξ ^ 2
        ≤ ((2 : ℝ) ^ k * polyConstUnif n k) * polySum k ξ := by
      calc fourierWeight (k : ℝ) ξ ^ 2 ≤ (2 : ℝ) ^ k * (1 + ‖ξ‖ ^ k) ^ 2 := hw
        _ ≤ (2 : ℝ) ^ k * (polyConstUnif n k * polySum k ξ) :=
            mul_le_mul_of_nonneg_left hQC (by positivity)
        _ = ((2 : ℝ) ^ k * polyConstUnif n k) * polySum k ξ := by ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k * polyConstUnif n k := by positivity
    calc ((2 : ℝ) ^ k * polyConstUnif n k)⁻¹ * fourierWeight (k : ℝ) ξ ^ 2
        ≤ ((2 : ℝ) ^ k * polyConstUnif n k)⁻¹ *
            (((2 : ℝ) ^ k * polyConstUnif n k) * polySum k ξ) :=
          mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hpos.le)
      _ = polySum k ξ := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  · -- `P ≤ C·Q ≤ C·(4 w_k^2) = 4·C·w_k^2`
    have hQw := one_add_norm_pow_sq_le_four_mul_fourierWeight_sq (n := n) k ξ
    have hPle : polySum k ξ ≤ polyConstUnif n k * (1 + ‖ξ‖ ^ k) ^ 2 :=
      (polyEquiv_unif n k ξ).2
    calc polySum k ξ ≤ polyConstUnif n k * (1 + ‖ξ‖ ^ k) ^ 2 := hPle
      _ ≤ polyConstUnif n k * (4 * fourierWeight (k : ℝ) ξ ^ 2) :=
          mul_le_mul_of_nonneg_left hQw hC.le
      _ = 4 * polyConstUnif n k * fourierWeight (k : ℝ) ξ ^ 2 := by ring


/-! ### ⑤ `remark:ch05-常数反例`：`k = 0` 时常数恰为 `2` -/

/-- **`lemma:多项式等价`（用 LaTeX 的常数符号表述）**：
`A_{n,k}\bigl(1+|\xi|^k\bigr)^2 \le \sum_{|\alpha|\le k}|\xi^\alpha|^2
\le B_{n,k}\bigl(1+|\xi|^k\bigr)^2`
（`k\ge1`），`A_{n,k}=1/(1+\sqrt{k!}+k!)`、`B_{n,k}=2^{2k}N_{n,k}`。

**对应关系**：笔记里只有**一条** `lemma:多项式等价`（`section-08.tex:369--380`），
没有 4 条独立的子引理；下面四个子项都是该引理证明中的步骤，故不属于任何
独立 label：

* 上界 `P\le N_{n,k}Q`（`lemma:多项式等价` 证明的 Step 1，`section-08.tex:397--409`）：
  右半部分对**一切** `k\ge0` 成立 —— `polySum_le_polyConstB_mul_sq`（无 `k\ge1` 限制）；
* 下界 `Q\le 2(1+k!)P`（同一证明的 Step 2，`section-08.tex:410--448`）：
  左半部分对一切 `k\ge1` 成立 —— 本条所用的 `polyConstA_mul_sq_le_polySum`；
* `k=0` 的情形（同一证明的 Step 3，`section-08.tex:449--454`）：
  `k=0` 时 `Q\equiv4`、`A` 可取 `1/4` —— `polySum_zero_eq_one` 与
  `hkNormUpperConst_zero`（常数恰为 `2`）；
* 统一常数（`C_{n,k}=\max\{N_{n,k},2(1+k!)\}`，即 `eq:多项式等价-常数`、`eq:多项式等价`）：
  `A_{n,k}(1+|\xi|^k)^2\le P\le B_{n,k}(1+|\xi|^k)^2` 对一切 `k\ge0` 的统一形式 ——
  本条（`k\ge1`）与 `k=0` 分支合并即得。 -/
theorem polyEquiv_constants {k : ℕ} (hk : 1 ≤ k) (ξ : fourierEuc n) :
    polyConstA k * (1 + ‖ξ‖ ^ k) ^ 2 ≤ polySum k ξ ∧
      polySum k ξ ≤ polyConstB n k * (1 + ‖ξ‖ ^ k) ^ 2 := by
  refine ⟨?_, ?_⟩
  · have h := polyConstA_mul_sq_le_polySum (n := n) hk ξ
    simpa only [polyConstA] using h
  · have h := polySum_le_polyConstB_mul_sq (n := n) k ξ
    simpa only [polyConstB] using h

/-- `eq:Fourier-Hk-20` 右端的常数在 `k=0` 时恰为 `2`：`\sqrt{2(1+0!)} = 2`。 -/
theorem hkNormUpperConst_zero : hkNormUpperConst 0 = 2 := by
  unfold hkNormUpperConst
  norm_num

/-- `remark:ch05-常数反例`：`k=0` 时 `1+|\xi|^0 = 2`，故
`\bigl(1+|\xi|^0\bigr)^2 = 4 = 4\,P(\xi)`（因 `P\equiv 1`）。
于是 `eq:Fourier-Hk-20` 的右端在 `k=0` 时为等式，比值恰为 `2`，
且 `\sqrt{2(1+0!)} = 2` 是精确常数（`\sqrt2` 不成立）。 -/
theorem one_add_norm_pow_sq_zero_eq_four_mul_polySum (ξ : fourierEuc n) :
    (1 + ‖ξ‖ ^ (0 : ℕ)) ^ 2 = 4 * polySum 0 ξ := by
  rw [polySum_zero]
  norm_num

/-- **⑤ `remark:ch05-常数反例` 的 `L^2` 层面定量形式**：`k=0` 时权 `1+|\xi|^0 = 2` 是常数，
故在 `L^2` 上 `\|(1+|\xi|^0)\widehat{u}\|_{L^2} = 2\|\widehat{u}\|_{L^2} = 2\|u\|_{L^2}`，
即 `eq:Fourier-Hk-20` 在 `k=0` 时右端的比值恰为 `2`（而 `\sqrt2 < 2`，故 `\sqrt2` 不成立）。

这里 `\widehat{\cdot}` 由 `Lp` 上的 Fourier 等距 `Lp.norm_fourier_eq` 实现。 -/
theorem norm_two_mul_fourier_eq (F : Lp ℂ 2 (volume : Measure (fourierEuc n))) :
    ‖(2 : ℂ) • (𝓕 F)‖ = 2 * ‖F‖ := by
  rw [norm_smul, Lp.norm_fourier_eq]
  norm_num

/-- `k=0` 时 `P\equiv 1` 且 `\bigl(1+|\xi|^0\bigr)^2\equiv 4`，
故 `\sum_{|\alpha|\le 0}|\xi^\alpha|^2 = 1`、
`\bigl(1+|\xi|^0\bigr)^2 = 4`，二者之比恒为 `4`，开方后为 `2 > \sqrt2`。 -/
theorem polySum_zero_eq_one (ξ : fourierEuc n) : polySum 0 ξ = 1 := polySum_zero ξ


/-! ### `theorem:ch05-Fourier-L2等距反演` 的 (i)、(ii)：`L²` 上的等距性与反演

LaTeX 的 (i)、(ii) 在本库直接由 mathlib 的 `Lp` 上的 Fourier 等距同构
`Lp.fourierTransformₗᵢ` 实现（`Fourier.lean` 文件头已记录这一选型）。
下面两条薄封装把它的三条代数性质按 LaTeX 的编号整理出来，便于交叉引用。 -/

/-- **`theorem:ch05-Fourier-L2等距反演`(i)** —— `\label{theorem:ch05-Fourier-L2等距反演-1}`
（`eq:ch05-Fourier-L2-等距`）：
`\mathcal{F}u,\mathcal{F}^{-1}u\in L^{2}`，且
`\|\mathcal{F}u\|=\|u\|=\|\mathcal{F}^{-1}u\|`，内积也保持不变。

`\mathcal{F}` 在 `L^{2}` 上由线性等距同构 `Lp.fourierTransformₗᵢ` 实现；三条等式分别是
`Lp.norm_fourier_eq`、其 `symm` 形式（`𝓕⁻ = e.symm` 仍是等距）与
`LinearIsometryEquiv.inner_map_map`。 -/
theorem fourier_isometry_L2 (F G : Lp ℂ 2 (volume : Measure (fourierEuc n))) :
    ‖𝓕 F‖ = ‖F‖ ∧ ‖𝓕⁻ F‖ = ‖F‖ ∧ inner ℂ (𝓕 F) (𝓕 G) = inner ℂ F G := by
  refine ⟨Lp.norm_fourier_eq F, ?_, ?_⟩
  · simpa using (Lp.norm_fourier_eq (𝓕⁻ F)).symm
  · exact LinearIsometryEquiv.inner_map_map
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ) F G

/-- **`theorem:ch05-Fourier-L2等距反演`(ii)** —— `\label{theorem:ch05-Fourier-L2等距反演-2}`
（`eq:ch05-Fourier-L2-反演`）：
`\mathcal{F}^{-1}\mathcal{F}u=u` 且 `\mathcal{F}\mathcal{F}^{-1}u=u`。

即 `Lp.fourierTransformₗᵢ` 的 `symm_apply_apply` 与 `apply_symm_apply`。 -/
theorem fourier_inversion_L2 (F : Lp ℂ 2 (volume : Measure (fourierEuc n))) :
    𝓕⁻ (𝓕 F) = F ∧ 𝓕 (𝓕⁻ F) = F := by
  constructor <;> simp

end

end LeanProject.PDE
