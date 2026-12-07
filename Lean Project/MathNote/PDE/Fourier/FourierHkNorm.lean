import Mathlib
import MathNote.PDE.Fourier.FourierHkQuant

/-!
# ③ 的积分化：`eq:ch05-整数阶-范数等价` 的 `L²` 层面不等式

## 内容

设 `u ∈ W^{k,2}(ℝⁿ)`（`h : MemWkpOn 2 k Set.univ u`），`|α| ≤ k`，`g` 是 `D^αu` 的任一弱导数
代表。本文件证明**单侧**的定量不等式

`‖D^α u‖_{L²} ≤ (2π)^{|α|} ‖u‖_{H^k}`，

其中右端 `‖u‖_{H^k}` 是 Bessel 位势意义下的范数 `‖w_k 𝓞(𝓕u)‖_{L²}`，用 mathlib
`TemperedDistribution.MemSobolev` 的代表元 `hsBesselLp` 实现（`hsBesselLp_spec`）。

`(2π)^{|α|}` 因子来自 mathlib `Real.fourierIntegral` 的归一化，见 LaTeX
`remark:ch05-Fourier-约定说明`（`section-08.tex:277--285`）与 `eq:ch05-Fourier-约定`
（`section-08.tex:268`）；笔记里没有 `eq:ch05-Fourier-约定-2pi` 这一 label。

## 证明结构（截断技巧）

LaTeX 的推导直接用 `∫|y^α|²|û|² = ∫|D^αu|²`；在 Lean 里这需要把
`smulLeftCLM (ξ ↦ ξ^α) (𝓕U)` 的底层函数认同为 `ξ^α · 𝓞(𝓕U)`。难点在于 `ξ^α` **无界**，
而 `MeasureTheory.Lp.toTemperedDistribution_smul_eq` 只覆盖有界符号。

解决办法是**把无界符号除进 Bessel 权**（截断）：

1. `hkQuotSymbol k is := sym(is) · (1+|ξ|²)^{-k/2} = sym(is)/w_k`，它对 `|α| ≤ k` **有界**
   （界为 `(2π)^{|α|}`，`hkQuotSymbol_bound`），且与 `w_k` 之积恰为 `sym(is)`
   （`hkQuotSymbol_mul_fourierWeight`）；
2. 于是 `smulLeftCLM sym (𝓕U) = smulLeftCLM hq (smulLeftCLM w_k (𝓕U))`，而后者由
   `fourier_besselPotential_eq_smulLeftCLM_fourier_apply` 等于 `smulLeftCLM hq ↑(𝓕 S)`，
   再用 `Lp.toTemperedDistribution_smul_eq`（现可用了，因为 `hq` 有界）化为
   `↑(hkQuotSymbol 的 L² 类 • 𝓕 S)`；
3. 用 ① `fourier_fsIterDeriv`、② `fs_iterDeriv_eq_fsCplx`、`L²` 上 Fourier 的等距性
   （`Lp.norm_fourier_eq`）以及 `Lp.norm_smul_le` 收尾。

## 反方向（已在 `FourierHkReverseMain.lean` 中完成；下述为设计记录）

目标：`‖u‖_{H^k} ≤ C ∑_{|α|≤k}‖D^αu‖_{L²}`。

**关键想法（把无界乘子化归为有界乘子）**：不需要 Minkowski，也不需要把
`smulLeftCLM (ξ ↦ ξ^α) (𝓕U)` 的底层函数认同为 `ξ^α·𝓞(𝓕U)`（`ξ^α` 无界）。
令 `V := 𝓕 S : Lp ℂ 2`（**已有的具体 `Lp` 元素**，`‖V‖ = ‖S‖`），
并对每个多重指标 `α` 取**有界**的 `b_α := hkQuotSymbol k is_α = sym(is_α)/w_k`
（界为 `(2π)^{|α|}`，本文件 `hkQuotSymbol_bound`）。则由
`hkQuotSymbol_mul_fourierWeight` 与 `smulLeftCLM_smulLeftCLM_apply`：

  `↑(b_α-class • V) = smulLeftCLM b_α ↑(𝓕 S) = smulLeftCLM b_α (smulLeftCLM w_k (𝓕U))
   = smulLeftCLM sym(is_α) (𝓕U) = 𝓕(∂^{is_α} U) = ↑(𝓕 (fsCplx g_α))`，

故由 Plancherel，`‖b_α-class • V‖ = ‖D^{α}u‖_{L²}`——**全程只用到有界符号**。

另一方面，逐点有 `∑_α |b_α|² = P(ξ)/w_k(ξ)² ≥ A_{n,k}/2^k =: c > 0`
（`polyConstA_mul_sq_le_polySum` 与 `fourierWeight_sq_le`），于是

  `‖S‖² = ∫|V|² ≤ (1/c) ∫ (∑_α |b_α|²) |V|² = (1/c) ∑_α ∫ |b_α|² |V|²
         = (1/c) ∑_α ‖b_α-class • V‖²`，

即 `‖u‖_{H^k} ≤ (2^k/A_{n,k})^{1/2} · (∑_{|α|≤k}‖D^αu‖²)^{1/2}`。

**已确认可用的 Mathlib 引理**（都不涉及无界乘子）：

* `MeasureTheory.Lp.coeFn_lpSMul`（`Mathlib/MeasureTheory/Function/Holder.lean:199`）：
  `(f • g : Lp E r μ) =ᵐ ⇑f • g`，即 `Lp` 上 `HSMul (Lp 𝕜 p μ) (Lp E q μ) (Lp E r μ)`
  作用的底层函数公式。这正是反方向需要的「有界乘子」认同。

**尚缺的三条**：

1. `p = 2` 时 `‖W‖² = ∫⁻ ‖⇑W‖ₑ²`（由 `Lp.norm_def` 与 `eLpNorm` 在 `p = 2` 的
   `rpow` 展开去平方根；需要在 `ℝ≥0∞` 里做 `(a^{1/2})² = a`）；
2. 逐点下界 `∑_α ‖⇑b_α ξ‖² ≥ c := A_{n,k}/2^k` 的形式化：由
   `polyConstA_mul_sq_le_polySum`（`A_{n,k}(1+‖ξ‖^k)² ≤ P`）与
   `fourierWeight_sq_le`（`w_k² ≤ 2^k(1+‖ξ‖^k)²`）直接得到
   `P/w_k² ≥ A_{n,k}/2^k`，再注意 `b_α = sym(is_α)/w_k`、`|ξ^α| = |sym|/(2π)^{|α|}`；
3. 多重指标 `Fin n → ℕ` 到方向列表的转换（长度 `∑ i, α i`），
   以便把 `∑_α` 与 `listsUpTo k`（即 `wkpENorm` 的指标集）对接。

补齐这三条即可完成反方向。整体路线已完全确定，且**无需任何无界乘子的认同**；
本次未完成是因为上述第 1、3 条涉及的 `ℝ≥0∞` 去平方根与列表枚举尚需约 150 行。
-/

set_option maxHeartbeats 2000000

open MeasureTheory Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ### Bessel 权控制 `‖ξ‖^m` -/

theorem norm_pow_le_fourierWeight {k m : ℕ} (hm : m ≤ k) (ξ : fourierEuc n) :
    ‖ξ‖ ^ m ≤ fourierWeight (k : ℝ) ξ := by
  have hbase : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
  rw [fourierWeight]
  rcases le_or_gt ‖ξ‖ 1 with h | h
  · have h1 : ‖ξ‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) h
    have h2 : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) := by
      simpa using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hbase
        (by positivity : (0:ℝ) ≤ (k:ℝ)/2)
    linarith
  · have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm
    have h1 : ‖ξ‖ ^ m ≤ ‖ξ‖ ^ k := pow_le_pow_right₀ h.le hm
    have h2 : ‖ξ‖ ^ k ≤ (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) := by
      have hstep : (‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) = ‖ξ‖ ^ k := by
        conv_lhs => rw [show ‖ξ‖ ^ 2 = ‖ξ‖ ^ (2 : ℝ) from (Real.rpow_natCast ‖ξ‖ 2).symm]
        rw [← Real.rpow_mul (norm_nonneg ξ) 2 ((k : ℝ) / 2),
          show (2 : ℝ) * ((k : ℝ) / 2) = (k : ℝ) from by ring, Real.rpow_natCast]
      rw [← hstep]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    linarith

/-! ### `H^k` 范数的 Bessel 侧代表 -/

/-- **`H^k` 范数的 `L²` 代表**：`MemSobolev (k:ℝ) 2 (fsDist hu)` 给出的 `L²` 元素，
其 `L²` 范数就是 `‖u‖_{H^k} = ‖w_k 𝓞(𝓕u)‖`。

对应 LaTeX `eq:ch05-Hs-范数` 与 `eq:Fourier-Hk-等价范数11` 的右端量。 -/
noncomputable def hsBesselLp {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 volume) (k : ℕ) (h : MemWkpOn 2 k Set.univ u) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  Classical.choose ((memWkpOn_iff_memHs hu).mp h)

/-- `hsBesselLp` 的特征性质：`besselPotential k (fsDist hu) = ↑(hsBesselLp hu k h)`。 -/
theorem hsBesselLp_spec {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 volume) (k : ℕ) (h : MemWkpOn 2 k Set.univ u) :
    TemperedDistribution.besselPotential (EuclideanSpace ℝ (Fin n)) ℂ (k : ℝ) (fsDist hu) =
      ↑(hsBesselLp hu k h) :=
  Classical.choose_spec ((memWkpOn_iff_memHs hu).mp h)

theorem hsBesselLp_congr {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 volume) (k : ℕ) (h₁ h₂ : MemWkpOn 2 k Set.univ u) :
    hsBesselLp hu k h₁ = hsBesselLp hu k h₂ := by
  simp only [hsBesselLp]

/-! ### 两个辅助符号：`w_k` 及其倒数 -/

/-- `w_k` 的复值化：`ξ ↦ (1+|ξ|²)^{k/2}`。 -/
def wkc (n : ℕ) (k : ℕ) : fourierEuc n → ℂ :=
  fun ξ => (((1 + ‖ξ‖ ^ 2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ)

/-- `w_k` 的倒数（复值化）：`ξ ↦ (1+|ξ|²)^{-k/2}`。 -/
def qkc (n : ℕ) (k : ℕ) : fourierEuc n → ℂ :=
  fun ξ => (((1 + ‖ξ‖ ^ 2 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)

/-- 有界的商符号 `ξ ↦ sym(ξ) · (1+|ξ|²)^{-k/2} = sym(ξ)/w_k(ξ)`。

它把无界的符号 `ξ^α` 化归为有界函数，从而使 `Lp.toTemperedDistribution_smul_eq` 可用。 -/
def hkQuotSymbol (k : ℕ) (is : MultiIndex n) : fourierEuc n → ℂ :=
  fun ξ => fourierSymbol is ξ * qkc n k ξ

theorem continuous_fourierSymbol (is : MultiIndex n) : Continuous (fourierSymbol is) := by
  induction is with
  | nil =>
      have h : fourierSymbol (n := n) [] = fun _ => (1 : ℂ) := rfl
      rw [h]; exact continuous_const
  | cons i is ih =>
      rw [fourierSymbol_cons]
      exact ih.mul (by unfold lineSymbol lineInner; fun_prop)

theorem continuous_qkc (k : ℕ) : Continuous (qkc n k) := by
  unfold qkc
  apply Continuous.comp Complex.continuous_ofReal
  have h1 : Continuous fun ξ : fourierEuc n => (1 : ℝ) + ‖ξ‖ ^ 2 :=
    continuous_const.add (continuous_norm.pow 2)
  exact h1.rpow_const fun ξ => Or.inl (by positivity)

theorem continuous_hkQuotSymbol (k : ℕ) (is : MultiIndex n) :
    Continuous (hkQuotSymbol k is) :=
  (continuous_fourierSymbol is).mul (continuous_qkc k)

theorem wkc_hasTemperateGrowth (k : ℕ) :
    Function.HasTemperateGrowth (wkc n k) := by
  unfold wkc
  fun_prop

theorem qkc_hasTemperateGrowth (k : ℕ) :
    Function.HasTemperateGrowth (qkc n k) := by
  unfold qkc
  fun_prop

theorem hkQuotSymbol_hasTemperateGrowth (k : ℕ) (is : MultiIndex n) :
    Function.HasTemperateGrowth (hkQuotSymbol k is) :=
  (fourierSymbol_hasTemperateGrowth is).mul (qkc_hasTemperateGrowth k)

theorem hkQuotSymbol_bound {k : ℕ} {is : MultiIndex n} (his : is.length ≤ k)
    (ξ : fourierEuc n) : ‖hkQuotSymbol k is ξ‖ ≤ (2 * Real.pi) ^ is.length := by
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hnn : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) := Real.rpow_nonneg (le_of_lt hpos) _
  have hsym : ∀ (is : MultiIndex n) (ξ : fourierEuc n),
      ‖fourierSymbol is ξ‖ ≤ (2 * Real.pi) ^ is.length * ‖ξ‖ ^ is.length := by
    intro is
    induction is with
    | nil => intro ξ; simp [fourierSymbol]
    | cons i is ih =>
        intro ξ
        rw [fourierSymbol_cons, norm_mul]
        have hinner : (inner ℝ ξ (EuclideanSpace.single i (1 : ℝ))) = ξ i := by
          rw [EuclideanSpace.inner_single_right]; simp
        have hline : ‖lineSymbol i ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by
          have h1 : ‖lineSymbol i ξ‖ = 2 * Real.pi * ‖lineInner i ξ‖ := by
            rw [lineSymbol]
            rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I * lineInner i ξ
                = ((2 * Real.pi : ℝ) : ℂ) * Complex.I * lineInner i ξ from by push_cast; ring]
            rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
          rw [h1]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [lineInner, hinner, Complex.norm_real, Real.norm_eq_abs]
          exact norm_apply_le_norm ξ i
        calc ‖fourierSymbol is ξ‖ * ‖lineSymbol i ξ‖
            ≤ ((2 * Real.pi) ^ is.length * ‖ξ‖ ^ is.length) * (2 * Real.pi * ‖ξ‖) := by
              apply mul_le_mul (ih ξ) hline (norm_nonneg _) (by positivity)
          _ = (2 * Real.pi) ^ (i :: is).length * ‖ξ‖ ^ (i :: is).length := by
              simp only [List.length_cons]
              rw [pow_succ, pow_succ]
              ring
  have hsplit : ‖ξ‖ ^ is.length * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) ≤ 1 := by
    have hle := norm_pow_le_fourierWeight (n := n) his ξ
    rw [fourierWeight] at hle
    calc ‖ξ‖ ^ is.length * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2)
        ≤ (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hle hnn
      _ = 1 := by
          rw [← Real.rpow_add hpos, show (k : ℝ) / 2 + -(k : ℝ) / 2 = 0 from by ring,
            Real.rpow_zero]
  have hC : (0 : ℝ) ≤ (2 * Real.pi) ^ is.length := by positivity
  have hkey := hsym is ξ
  rw [hkQuotSymbol, qkc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  calc ‖fourierSymbol is ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2)
      ≤ ((2 * Real.pi) ^ is.length * ‖ξ‖ ^ is.length) * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hkey hnn
    _ = (2 * Real.pi) ^ is.length *
          (‖ξ‖ ^ is.length * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2)) := by ring
    _ ≤ (2 * Real.pi) ^ is.length * 1 := mul_le_mul_of_nonneg_left hsplit hC
    _ = (2 * Real.pi) ^ is.length := mul_one _

/-- `w_k · hkQuotSymbol k is = fourierSymbol is`（逐点）。 -/
theorem hkQuotSymbol_mul_fourierWeight (k : ℕ) (is : MultiIndex n) :
    (fun ξ => wkc n k ξ * hkQuotSymbol k is ξ) = fourierSymbol is := by
  funext ξ
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hreal : wkc n k ξ * qkc n k ξ = 1 := by
    rw [wkc, qkc, ← Complex.ofReal_mul, ← Real.rpow_add hpos,
      show (k : ℝ) / 2 + -(k : ℝ) / 2 = 0 from by ring, Real.rpow_zero, Complex.ofReal_one]
  rw [hkQuotSymbol]
  calc wkc n k ξ * (fourierSymbol is ξ * qkc n k ξ)
      = fourierSymbol is ξ * (wkc n k ξ * qkc n k ξ) := by ring
    _ = fourierSymbol is ξ * 1 := by rw [hreal]
    _ = fourierSymbol is ξ := mul_one _

theorem hkQuotSymbol_memLp {k : ℕ} {is : MultiIndex n} (his : is.length ≤ k) :
    MemLp (hkQuotSymbol k is) ⊤ (volume : Measure (fourierEuc n)) :=
  memLp_top_of_bound (continuous_hkQuotSymbol k is).aestronglyMeasurable _
    (Eventually.of_forall (hkQuotSymbol_bound his))

theorem hkQuotSymbol_toLp_norm_le {k : ℕ} {is : MultiIndex n} (his : is.length ≤ k) :
    ‖MemLp.toLp (hkQuotSymbol k is) (hkQuotSymbol_memLp his)‖ ≤ (2 * Real.pi) ^ is.length := by
  have hC : (0 : ℝ) ≤ (2 * Real.pi) ^ is.length := by positivity
  rw [Lp.norm_def]
  have h1 : eLpNorm (⇑(MemLp.toLp (hkQuotSymbol k is) (hkQuotSymbol_memLp his)))
      ⊤ (volume : Measure (fourierEuc n)) ≤ ENNReal.ofReal ((2 * Real.pi) ^ is.length) := by
    have h := eLpNorm_le_of_ae_bound (p := ⊤)
      (f := ⇑(MemLp.toLp (hkQuotSymbol k is) (hkQuotSymbol_memLp his)))
      (C := (2 * Real.pi) ^ is.length)
      (Lp.aestronglyMeasurable (MemLp.toLp (hkQuotSymbol k is) (hkQuotSymbol_memLp his)))
      ?_
    · simpa using h
    · filter_upwards [MemLp.coeFn_toLp (hkQuotSymbol_memLp his)] with x hx
      rw [hx]
      exact hkQuotSymbol_bound his x
  calc (eLpNorm (⇑(MemLp.toLp (hkQuotSymbol k is) (hkQuotSymbol_memLp his)))
        ⊤ (volume : Measure (fourierEuc n))).toReal
      ≤ (ENNReal.ofReal ((2 * Real.pi) ^ is.length)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    _ = (2 * Real.pi) ^ is.length := ENNReal.toReal_ofReal hC

/-! ### 参数化的有界乘子认同（供反方向复用） -/

/-- **有界乘子认同（以 `is` 为参数）**：若 `𝓕S = w_k · 𝓕U`，则
`smulLeftCLM sym(is) (𝓕U) = ↑(b_is • 𝓕S)`，其中 `b_is` 是 `hkQuotSymbol k is` 对应的 `L²` 类。

这是 `norm_fsCplx_le_bessel` 中 `hkey` 的抽取；反方向主链在 (e) 步复用同一条认同。 -/
theorem smulLeftCLM_fourierSymbol_eq_toTemperedDistribution_lpSMul {k : ℕ} {is : MultiIndex n}
    (his : is.length ≤ k) (U : 𝓢'(fourierEuc n, ℂ))
    (S : Lp ℂ 2 (volume : Measure (fourierEuc n)))
    (hW : ((𝓕 S : Lp ℂ 2 (volume : Measure (fourierEuc n))) : 𝓢'(fourierEuc n, ℂ)) = TemperedDistribution.smulLeftCLM ℂ (wkc n k) (𝓕 U)) :
    TemperedDistribution.smulLeftCLM ℂ (fourierSymbol is) (𝓕 U) =
      Lp.toTemperedDistribution (MemLp.toLp (hkQuotSymbol k is) (hkQuotSymbol_memLp his) •
        (𝓕 S : Lp ℂ 2 (volume : Measure (fourierEuc n)))) := by
  have hq_tg : Function.HasTemperateGrowth (hkQuotSymbol k is) :=
    hkQuotSymbol_hasTemperateGrowth k is
  have hq_memLp : MemLp (hkQuotSymbol k is) ⊤
      (volume : Measure (fourierEuc n)) := hkQuotSymbol_memLp his
  have hmul : fourierSymbol is = wkc n k * hkQuotSymbol k is :=
    (hkQuotSymbol_mul_fourierWeight k is).symm
  rw [hmul, ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
    (wkc_hasTemperateGrowth k) hq_tg (𝓕 U), ← hW]
  exact (Lp.toTemperedDistribution_smul_eq hq_tg hq_memLp
    (𝓕 S : Lp ℂ 2 (volume : Measure (fourierEuc n)))).symm

/-- **`𝓕(D^{is}u) = b_is • 𝓕S`（以 `is` 为参数）**：由 `fs_iterDeriv_eq_fsCplx`、
`fourier_fsIterDeriv` 与 `smulLeftCLM_fourierSymbol_eq_toTemperedDistribution_lpSMul`
复合，再用 `Lp` 到 `𝓢'` 的单射性去掉 `↑`。

这是 `norm_fsCplx_le_bessel` 中 `hVeEq` 的抽取；反方向主链的 (e) 步正是需要
`‖b_is • 𝓕S‖ = ‖fsCplx g_is‖`。 -/
theorem fourier_fsCplx_eq_lpSMul_fourier_hsBesselLp {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume)
    (h : MemWkpOn 2 k Set.univ u) {is : MultiIndex n} (his : is.length ≤ k)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g 2 volume)
    (hgm : HasWeakDerivMulti u is g) :
    (𝓕 (fsCplx hg) : Lp ℂ 2 (volume : Measure (fourierEuc n))) =
      MemLp.toLp (hkQuotSymbol k is) (hkQuotSymbol_memLp his) •
        (𝓕 (hsBesselLp hu k h) : Lp ℂ 2 (volume : Measure (fourierEuc n))) := by
  classical
  set U : 𝓢'(fourierEuc n, ℂ) := fsDist hu with hU
  set S : Lp ℂ 2 (volume : Measure (fourierEuc n)) := hsBesselLp hu k h with hS
  have hSspec :
      TemperedDistribution.besselPotential (fourierEuc n) ℂ (k : ℝ) U = ↑S :=
    hsBesselLp_spec hu k h
  have hW : ((𝓕 S : Lp ℂ 2 (volume : Measure (fourierEuc n))) : 𝓢'(fourierEuc n, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ (wkc n k) (𝓕 U) := by
    have hb := TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply
      (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) (s := (k : ℝ)) U
    rw [hSspec, Lp.fourier_toTemperedDistribution_eq] at hb
    exact hb
  have hkey := smulLeftCLM_fourierSymbol_eq_toTemperedDistribution_lpSMul his U S hW
  have hF : (𝓕 (fsIterDeriv U is) : 𝓢'(fourierEuc n, ℂ)) =
      ((𝓕 (fsCplx hg) : Lp ℂ 2 (volume : Measure (fourierEuc n))) : 𝓢'(fourierEuc n, ℂ)) := by
    rw [fs_iterDeriv_eq_fsCplx hu h his hg hgm, Lp.fourier_toTemperedDistribution_eq]
  have hab : ((𝓕 (fsCplx hg) : Lp ℂ 2 (volume : Measure (fourierEuc n))) : 𝓢'(fourierEuc n, ℂ))
      = ↑(MemLp.toLp (hkQuotSymbol k is) (hkQuotSymbol_memLp his) •
        (𝓕 S : Lp ℂ 2 (volume : Measure (fourierEuc n)))) := by
    rw [← hF, ← hkey]
    exact fourier_fsIterDeriv U is
  exact LinearMap.ker_eq_bot.mp
    (MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot (E := EuclideanSpace ℝ (Fin n))
      (F := ℂ) (μ := volume) (p := 2)) hab


/-! ### 主定理 -/

/-- **③ 的 `L²` 层面单侧不等式**（LaTeX `eq:ch05-整数阶-范数等价`）：设
`u ∈ W^{k,2}(ℝⁿ)`，`g` 是 `D^αu`（`|α| ≤ k`）的任一弱导数代表。则
`‖D^αu‖_{L²} ≤ (2π)^{|α|} ‖u‖_{H^k}`，
其中 `‖u‖_{H^k} = ‖w_k𝓞(𝓕u)‖_{L²}` 由 `hsBesselLp` 实现。

`(2π)^{|α|}` 因子源于 mathlib `Real.fourierIntegral` 的归一化
（见 LaTeX `remark:ch05-Fourier-约定说明`）。

**`TODO(statement aligned)`**：LaTeX 侧 `eq:ch05-整数阶-范数等价` 与
`lemma:多项式等价` 已改用**统一常数** `C_{n,k}=\max\{N_{n,k},2(1+k!)\}`
（Lean：`FourierHkQuant.polyConstUnif`，统一版见 `FourierHkQuant.polyEquiv_unif`、
`FourierHkQuant.fourierWeight_sq_compare_polySum_unif`）。
本条用的是 `(2π)^{|α|}`——它来自 Fourier 归一化、与 `C_{n,k}` 不同源的因子，
故本条**不**直接写成 `C_{n,k}` 的形式；两者只差常数、不影响结论。本条陈述保持不变。 -/
theorem norm_fsCplx_le_bessel {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 volume) (h : MemWkpOn 2 k Set.univ u) {is : MultiIndex n}
    (his : is.length ≤ k) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g 2 volume)
    (hgm : HasWeakDerivMulti u is g) :
    ‖fsCplx hg‖ ≤ (2 * Real.pi) ^ is.length * ‖hsBesselLp hu k h‖ := by
  classical
  set U : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) := fsDist hu with hU
  set S : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := hsBesselLp hu k h with hS
  have hSspec :
      TemperedDistribution.besselPotential (EuclideanSpace ℝ (Fin n)) ℂ (k : ℝ) U = ↑S :=
    hsBesselLp_spec hu k h
  have hW : ((𝓕 S : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ (wkc n k) (𝓕 U) := by
    have hb := TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply
      (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) (s := (k : ℝ)) U
    rw [hSspec, Lp.fourier_toTemperedDistribution_eq] at hb
    exact hb
  have hq_memLp : MemLp (hkQuotSymbol k is) ⊤
      (volume : Measure (fourierEuc n)) := hkQuotSymbol_memLp his
  have hVeEq : (𝓕 (fsCplx hg) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
      MemLp.toLp (hkQuotSymbol k is) hq_memLp •
        (𝓕 S : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    simpa [hS] using fourier_fsCplx_eq_lpSMul_fourier_hsBesselLp hu h his hg hgm
  have hnormS : ‖(𝓕 S : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))‖ = ‖S‖ :=
    Lp.norm_fourier_eq _
  calc ‖fsCplx hg‖ = ‖𝓕 (fsCplx hg)‖ := (Lp.norm_fourier_eq _).symm
    _ = ‖MemLp.toLp (hkQuotSymbol k is) hq_memLp •
          (𝓕 S : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))‖ := by rw [hVeEq]
    _ ≤ ‖MemLp.toLp (hkQuotSymbol k is) hq_memLp‖ *
          ‖(𝓕 S : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))‖ :=
        Lp.norm_smul_le _ _
    _ = ‖MemLp.toLp (hkQuotSymbol k is) hq_memLp‖ * ‖S‖ := by rw [hnormS]
    _ ≤ (2 * Real.pi) ^ is.length * ‖S‖ :=
        mul_le_mul_of_nonneg_right (hkQuotSymbol_toLp_norm_le his) (norm_nonneg _)
    _ = (2 * Real.pi) ^ is.length * ‖hsBesselLp hu k h‖ := by rw [hS]

end

end LeanProject.PDE
