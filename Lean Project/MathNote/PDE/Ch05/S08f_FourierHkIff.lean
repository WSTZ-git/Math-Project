import MathNote.PDE.Ch05.S08b_FourierHk

/-!
# 第 5 章 §8 附加课题（续）：`theorem:Fourier刻画Hk` 的「当且仅当」

对应 LaTeX：`Chapter-05/section-08.tex` 第 470–579 行（`theorem:Fourier刻画Hk`）。

上一轮（`FourierEvansHkL2.norm_hkEvans_equiv_l2`）完成了 `u ∈ H^k` 时的定量双向不等式
`eq:Fourier-Hk-20`。本文件补齐「当且仅当」中缺的**充分方向**（LaTeX 第 553–578 行）：
由加权 `L²` 条件 `(1+|y|^k)û ∈ L²` 反推 `u ∈ H^k`，并组装成完整定理。

## 载体

* `u ∈ L²(ℝⁿ)` 用 `U : Lp ℂ 2 volume`；
* `u ∈ H^k(ℝⁿ)` 用本库的 `memHs (k:ℝ) (U : 𝓢')`（Bessel 位势 / 分布定义，
  `definition:ch05-Hs`）。与笔记的弱导数载体 `definition:ch05-Hk-复值`
  （`memHkComplex`）的衔接正是 `theorem:ch05-Hk-整数阶等价`；
  这与上一轮 `norm_hkEvans_equiv_l2` 的载体选择一致；
* `û` 用 Evans 归一化的 `fourierEvansLp U`（`eq:ch05-Fourier-约定`）；
* `‖(1+|y|^k)û‖_{L²}` 用 `eLpNorm (fun y => (1+‖y‖^k) * ‖fourierEvansLp U y‖) 2 volume`。

## 主要结果

* `toTemperedDistribution_toLp_mul`：工具——对缓增符号 `g`，
  `↑(g·𝓕U 的 L² 类) = smulLeftCLM g (𝓕U)`（`smulLeftCLM` 与 `L²` 认同的桥）；
* `lintegral_weighted_le`：LaTeX 第 515–530 行（`eq:Fourier-Hk-21` 与第 3 步的积分链），
  `∫ W²|û|² ≤ C_{n,k}·‖u‖²_{H^k}`；
* `memHs_of_weighted_fourierEvansLp`：**充分方向**（LaTeX 第 553–578 行）——
  加权 `L²` 条件 ⟹ `u ∈ H^k`。证明把「加权 `L²` 函数」认同为
  `smulLeftCLM w_k (𝓕u)` 的 `L²` 类：先由 `𝓕ₑ` 的伸缩关系把 `(1+|y|^k)|𝓕ₑu|` 的
  `L²` 性转成 `w_k·𝓕u` 的 `L²` 性（两权互相控制、伸缩是拟测度保持），
  再用上述认同得到 `memHs`；
* `fourierHk_iff`：`u ∈ H^k ⟺ (1+|y|^k)û ∈ L²`；
* `fourierHk_characterization`：`theorem:Fourier刻画Hk` 的整体组装（「当且仅当」
  `+ eq:Fourier-Hk-20`，常数 `√C_{n,k}`）。
-/

set_option maxHeartbeats 2000000

open MeasureTheory Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## 工具：缓增符号乘子与 `L²` 认同 -/

/-- **`smulLeftCLM` 的 `L²` 认同**：对缓增符号 `g` 与 `F : L²`，若逐点乘积
`ξ ↦ g ξ · F ξ` 属于 `L²`，则它的 `L²` 类（作为分布）恰是 `smulLeftCLM g (𝓕F)`。

这是 `Lp.toTemperedDistribution_smul_eq` 的无界符号版本：那里要求符号本身有界
（`MemLp g ⊤`），这里符号只缓增，代价是把「乘子作用」写成逐点乘积的 `L²` 类。 -/
theorem toTemperedDistribution_toLp_mul (g : fourierEuc n → ℂ) (hg : g.HasTemperateGrowth)
    (F : HkL2 n) (h : MemLp (fun ξ : fourierEuc n => g ξ * (⇑F) ξ) 2 volume) :
    Lp.toTemperedDistribution (MemLp.toLp (fun ξ : fourierEuc n => g ξ * (⇑F) ξ) h)
      = TemperedDistribution.smulLeftCLM ℂ g (Lp.toTemperedDistribution F) := by
  ext u
  rw [Lp.toTemperedDistribution_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply, SchwartzMap.smulLeftCLM_apply hg]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp h] with x hx
  rw [hx, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- `wkc n k` 逐点就是 Bessel 权 `w_k` 的复值化（定义展开即得）。 -/
theorem wkc_eq_fourierWeight_complex (k : ℕ) :
    wkc n k = fun ξ : fourierEuc n => ((fourierWeight (k : ℝ) ξ : ℝ) : ℂ) :=
  rfl

/-- `wkc n k` 连续。 -/
theorem continuous_wkc (k : ℕ) : Continuous (wkc n k) := by
  rw [wkc_eq_fourierWeight_complex]
  apply Continuous.comp Complex.continuous_ofReal
  have h1 : Continuous fun ξ : fourierEuc n => (1 : ℝ) + ‖ξ‖ ^ 2 :=
    continuous_const.add (continuous_norm.pow 2)
  exact h1.rpow_const fun ξ => Or.inl (by positivity)

/-- **`ℝ≥0∞` 的「非零左因子可约」**：若 `0 < a` 且 `ofReal a * x < ⊤`，则 `x < ⊤`。 -/
theorem lt_top_of_ofReal_mul_lt_top {a : ℝ} (ha : 0 < a) {x : ℝ≥0∞}
    (h : ENNReal.ofReal a * x < ⊤) : x < ⊤ := by
  by_contra hx
  have hx' : ¬ x ≠ ⊤ := fun hne => hx (lt_top_iff_ne_top.mpr hne)
  have hxtop : x = ⊤ := by
    by_contra hne
    exact hx' hne
  rw [hxtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne'] at h
  exact absurd h (lt_irrefl _)

/-! ## 加权 `L²` 范数的两种写法 -/

/-- 逐点：`‖(1+‖y‖^k)·‖𝓕ₑu y‖‖ₑ^(2:ℝ) = ofReal((1+‖y‖^k)²)·‖𝓕ₑu y‖ₑ^(2:ℝ)`。

即 LaTeX 第 525 行「`‖Wû‖²_{L²} = ∫ W²|û|²`」（`W ≥ 0` 实值）在 `ℝ≥0∞` 层面的逐点形式。 -/
theorem eNorm_weighted_sq_eq (k : ℕ) (U : HkL2 n) (y : fourierEuc n) :
    ‖(1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖‖ₑ ^ (2 : ℝ)
      = ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2) * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ) := by
  have h1 : (0 : ℝ) ≤ 1 + ‖y‖ ^ k := by positivity
  have h2 : (0 : ℝ) ≤ ‖fourierEvansLp U y‖ := norm_nonneg _
  have hg : (‖(1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖‖ₑ : ℝ≥0∞)
      = ENNReal.ofReal ((1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖) := by
    have h1' : (‖(1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖‖ₑ : ℝ≥0∞)
        = ENNReal.ofReal ‖(1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖‖ := by
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
      rfl
    rw [h1', Real.norm_of_nonneg (mul_nonneg h1 h2)]
  rw [hg, eNorm_rpow_two_eq_ofReal_norm_sq (fourierEvansLp U y),
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (mul_nonneg h1 h2), mul_pow, ENNReal.ofReal_mul (pow_nonneg h1 2)]

/-- 加权函数 `y ↦ (1+‖y‖^k)·‖𝓕ₑu y‖` 几乎强可测。 -/
theorem aestronglyMeasurable_weighted_fourierEvansLp (k : ℕ) (U : HkL2 n) :
    AEStronglyMeasurable (fun y : fourierEuc n =>
      (1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖) volume :=
  ((continuous_const.add (continuous_norm.pow k)).aestronglyMeasurable).mul
    (aestronglyMeasurable_fourierEvansLp U).norm

/-! ## LaTeX 第 515–530 行：`∫ W²|û|² ≤ C_{n,k}‖u‖²_{H^k}` -/

/-- **LaTeX 第 515–530 行**（第 3 步「积分」）：若 `u ∈ H^k`，则
`∫ (1+|y|^k)²·|𝓕ₑu|² ≤ C_{n,k}·∑_{|α|≤k}‖D^αu‖²_{L²} = C_{n,k}‖u‖²_{H^k}`。

用的是 `eq:Fourier-Hk-21`（`lintegral_polySum_mul_eNorm_sq_fourierEvansLp`）与
`lemma:多项式等价` 的左半 `(1+|y|^k)² ≤ C_{n,k}·P(y)`。 -/
theorem lintegral_weighted_le (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ))) :
    ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2) * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ)
      ≤ ENNReal.ofReal (polyConstUnif n k) * ENNReal.ofReal (evansHkNormSqL2 k U hU) := by
  have hC := polyConstUnif_pos n k
  have hC0 : (0 : ℝ) ≤ polyConstUnif n k := hC.le
  have hP := lintegral_polySum_mul_eNorm_sq_fourierEvansLp (n := n) k U hU
  have hle : ∀ y : fourierEuc n,
      (1 + ‖y‖ ^ k) ^ 2 ≤ polyConstUnif n k * polySum k y := by
    intro y
    have h1 : (polyConstUnif n k)⁻¹ * (1 + ‖y‖ ^ k) ^ 2 ≤ polySum k y :=
      (polyEquiv_unif n k y).1
    calc (1 + ‖y‖ ^ k) ^ 2
        = polyConstUnif n k * ((polyConstUnif n k)⁻¹ * (1 + ‖y‖ ^ k) ^ 2) :=
          (mul_inv_cancel_left₀ hC.ne' _).symm
      _ ≤ polyConstUnif n k * polySum k y := mul_le_mul_of_nonneg_left h1 hC0
  calc ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2) * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ y, ENNReal.ofReal (polyConstUnif n k * polySum k y)
          * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ) :=
        lintegral_mono fun y =>
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hle y)) bot_le
    _ = ∫⁻ y, ENNReal.ofReal (polyConstUnif n k)
          * (ENNReal.ofReal (polySum k y) * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ)) := by
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_mul hC0, mul_assoc]
    _ = ENNReal.ofReal (polyConstUnif n k)
          * ∫⁻ y, ENNReal.ofReal (polySum k y) * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (polyConstUnif n k) * ENNReal.ofReal (evansHkNormSqL2 k U hU) := by
        rw [hP]

/-! ## LaTeX 第 553–578 行：充分方向（加权 `L²` ⟹ `u ∈ H^k`） -/

/-- **充分方向**（LaTeX 第 553–578 行）：若 `u ∈ L²` 且 `(1+|y|^k)û ∈ L²`，则 `u ∈ H^k`。

证明（按笔记第 553–578 行的分解，但把「构造 `u_α = 𝓕⁻¹((iy)^αû)` 并验证弱导数恒等式」
换成等价的 Bessel 位势形式，即 `definition:ch05-Hs` 的 `w_k û ∈ L²`）：

1. 加权 `L²` 的 `L²`–`eLpNorm` 形式（笔记第 525 行的 `∫W²|û|²`）有限；
2. `𝓕ₑu = (2π)^{-n/2}·𝓕u((2π)^{-1}·)`，故把 `(1+|y|^k)²` 换元到 `𝓕u` 上：
   `∫(1+|y|^k)²|𝓕ₑu|² = C²(2π)^n·∫(1+‖2πξ‖^k)²|𝓕u(ξ)|²`；
3. 两个权互相控制：`w_k(ξ)² ≤ 2^k(1+‖2πξ‖^k)²`（`lemma:ch05-Bessel权性质`(iii) 与
   `‖ξ‖ ≤ ‖2πξ‖`），故 `w_k·𝓕u ∈ L²`；
4. 把 `w_k·𝓕u` 的 `L²` 类认同为 `smulLeftCLM w_k (𝓕u)`，即 `memHs k u`
   （`memHs_iff_fourierWeight`）。 -/
theorem memHs_of_weighted_fourierEvansLp (k : ℕ) (U : HkL2 n)
    (hU : eLpNorm (fun y : fourierEuc n =>
      (1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖) 2 volume < ⊤) :
    memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ)) := by
  classical
  -- ── 记号
  obtain hCpos : (0 : ℝ) < evansConst n := evansConst_pos n
  have hCnn : (0 : ℝ) ≤ evansConst n := hCpos.le
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hane : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := (inv_pos.mpr hpi).ne'
  -- ── 第 1 步：加权 `L²` 条件的 `ℝ≥0∞` 形式有限
  have hI1 : ∫⁻ y, ‖(1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖‖ₑ ^ (2 : ℝ) < ⊤ :=
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) hU
  have hI2 : ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2) * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ)
      < ⊤ := by
    rw [lintegral_congr fun y => eNorm_weighted_sq_eq k U y] at hI1
    exact hI1
  -- ── 第 2 步：换元 `y = 2πξ`
  set φ : fourierEuc n → ℝ≥0∞ := fun ξ =>
    ENNReal.ofReal ((1 + ‖(2 * Real.pi) • ξ‖ ^ k) ^ 2)
      * ‖(⇑(𝓕 U : HkL2 n)) ξ‖ₑ ^ (2 : ℝ) with hφ
  set J : ℝ≥0∞ := ∫⁻ ξ, φ ξ with hJ
  have hmeasF : AEMeasurable
      (fun ξ : fourierEuc n => ‖(⇑(𝓕 U : HkL2 n)) ξ‖ₑ ^ (2 : ℝ)) volume :=
    (Lp.aestronglyMeasurable (𝓕 U : HkL2 n)).eNorm.pow aemeasurable_const
  have hcont : Continuous fun ξ : fourierEuc n =>
      ENNReal.ofReal ((1 + ‖(2 * Real.pi) • ξ‖ ^ k) ^ 2) := by
    apply Continuous.comp ENNReal.continuous_ofReal
    fun_prop
  have hscale := lintegral_comp_smul (n := n) (a := (2 * Real.pi)⁻¹) hane φ
    (hcont.aemeasurable.mul hmeasF)
  have hpin : |(((2 * Real.pi)⁻¹) ^ n)⁻¹| = (2 * Real.pi) ^ n := by
    rw [abs_of_pos (by positivity), inv_pow, inv_inv]
  have hY : ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2)
        * ‖(⇑(𝓕 U : HkL2 n)) ((2 * Real.pi)⁻¹ • y)‖ₑ ^ (2 : ℝ)
      = ENNReal.ofReal ((2 * Real.pi) ^ n) * J := by
    have hcongr : ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2)
          * ‖(⇑(𝓕 U : HkL2 n)) ((2 * Real.pi)⁻¹ • y)‖ₑ ^ (2 : ℝ)
        = ∫⁻ y, φ ((2 * Real.pi)⁻¹ • y) := by
      refine lintegral_congr fun y => ?_
      simp only [hφ, smul_smul, mul_inv_cancel₀ hpi.ne', one_smul]
    rw [hcongr, hscale, hpin, hJ]
  have hIeq : ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2) * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ)
      = ENNReal.ofReal ((evansConst n) ^ 2)
        * (ENNReal.ofReal ((2 * Real.pi) ^ n) * J) := by
    have hpt : ∀ y : fourierEuc n,
        ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2) * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ)
          = ENNReal.ofReal ((evansConst n) ^ 2)
            * (ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2)
              * ‖(⇑(𝓕 U : HkL2 n)) ((2 * Real.pi)⁻¹ • y)‖ₑ ^ (2 : ℝ)) := by
      intro y
      rw [fourierEvansLp_apply, eNorm_const_mul_rpow_two (evansConst n) hCnn]
      exact mul_left_comm _ _ _
    calc ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2) * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ)
        = ∫⁻ y, ENNReal.ofReal ((evansConst n) ^ 2)
            * (ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2)
              * ‖(⇑(𝓕 U : HkL2 n)) ((2 * Real.pi)⁻¹ • y)‖ₑ ^ (2 : ℝ)) :=
          lintegral_congr hpt
      _ = ENNReal.ofReal ((evansConst n) ^ 2)
            * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2)
              * ‖(⇑(𝓕 U : HkL2 n)) ((2 * Real.pi)⁻¹ • y)‖ₑ ^ (2 : ℝ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((evansConst n) ^ 2)
            * (ENNReal.ofReal ((2 * Real.pi) ^ n) * J) := by rw [hY]
  -- `J < ⊤`
  have hJlt : J < ⊤ := by
    have h1 : ENNReal.ofReal ((evansConst n) ^ 2)
        * (ENNReal.ofReal ((2 * Real.pi) ^ n) * J) < ⊤ := by
      rw [← hIeq]; exact hI2
    exact lt_top_of_ofReal_mul_lt_top (by positivity)
      (lt_top_of_ofReal_mul_lt_top (by positivity) h1)
  -- ── 第 3 步：两个权互相控制
  have hpoint : ∀ ξ : fourierEuc n, ‖wkc n k ξ * (⇑(𝓕 U : HkL2 n)) ξ‖ₑ ^ (2 : ℝ)
      ≤ ENNReal.ofReal ((2 : ℝ) ^ k)
        * (ENNReal.ofReal ((1 + ‖(2 * Real.pi) • ξ‖ ^ k) ^ 2)
          * ‖(⇑(𝓕 U : HkL2 n)) ξ‖ₑ ^ (2 : ℝ)) := by
    intro ξ
    have hnorm : ‖wkc n k ξ‖ = fourierWeight (k : ℝ) ξ := by
      rw [wkc_eq_fourierWeight_complex]
      simp only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (fourierWeight_pos (k : ℝ) ξ).le]
    have hnormξ : ‖ξ‖ ≤ ‖(2 * Real.pi) • ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpi]
      calc ‖ξ‖ = 1 * ‖ξ‖ := (one_mul _).symm
        _ ≤ (2 * Real.pi) * ‖ξ‖ :=
            mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (norm_nonneg ξ)
    have hkey : ‖wkc n k ξ‖ ^ 2 ≤ (2 : ℝ) ^ k * (1 + ‖(2 * Real.pi) • ξ‖ ^ k) ^ 2 := by
      rw [hnorm]
      have h1 := fourierWeight_sq_le (n := n) k ξ
      have h3 : ‖ξ‖ ^ k ≤ ‖(2 * Real.pi) • ξ‖ ^ k := by
        have h := Real.rpow_le_rpow (norm_nonneg ξ) hnormξ (Nat.cast_nonneg k)
        simpa [Real.rpow_natCast] using h
      have h2 : (1 + ‖ξ‖ ^ k) ^ 2 ≤ (1 + ‖(2 * Real.pi) • ξ‖ ^ k) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hpk : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      calc fourierWeight (k : ℝ) ξ ^ 2 ≤ (2 : ℝ) ^ k * (1 + ‖ξ‖ ^ k) ^ 2 := h1
        _ ≤ (2 : ℝ) ^ k * (1 + ‖(2 * Real.pi) • ξ‖ ^ k) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 hpk
    have h1 : ‖wkc n k ξ * (⇑(𝓕 U : HkL2 n)) ξ‖ₑ ^ (2 : ℝ)
        = ENNReal.ofReal (‖wkc n k ξ‖ ^ 2)
          * ‖(⇑(𝓕 U : HkL2 n)) ξ‖ₑ ^ (2 : ℝ) := by
      rw [eNorm_mul_rpow_two]
      congr 1
      exact eNorm_rpow_two_eq_ofReal_norm_sq _
    rw [h1]
    have hpk : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    calc ENNReal.ofReal (‖wkc n k ξ‖ ^ 2) * ‖(⇑(𝓕 U : HkL2 n)) ξ‖ₑ ^ (2 : ℝ)
        ≤ ENNReal.ofReal ((2 : ℝ) ^ k * (1 + ‖(2 * Real.pi) • ξ‖ ^ k) ^ 2)
            * ‖(⇑(𝓕 U : HkL2 n)) ξ‖ₑ ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hkey) bot_le
      _ = ENNReal.ofReal ((2 : ℝ) ^ k)
            * (ENNReal.ofReal ((1 + ‖(2 * Real.pi) • ξ‖ ^ k) ^ 2)
              * ‖(⇑(𝓕 U : HkL2 n)) ξ‖ₑ ^ (2 : ℝ)) := by
          rw [ENNReal.ofReal_mul hpk, mul_assoc]
  -- ── 第 4 步：`w_k·𝓕u ∈ L²`
  have hfin : ∫⁻ ξ, ‖wkc n k ξ * (⇑(𝓕 U : HkL2 n)) ξ‖ₑ ^ (2 : ℝ) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono hpoint) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hJ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJlt
  have hmeasW : AEStronglyMeasurable
      (fun ξ : fourierEuc n => wkc n k ξ * (⇑(𝓕 U : HkL2 n)) ξ) volume :=
    (continuous_wkc k).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  have hmem : MemLp (fun ξ : fourierEuc n => wkc n k ξ * (⇑(𝓕 U : HkL2 n)) ξ) 2 volume := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (p := 2) (by norm_num) (by norm_num) hmeasW]
    exact hfin
  -- ── 第 5 步：认同为 `memHs`
  refine (memHs_iff_fourierWeight (s := (k : ℝ))
    (f := (U : 𝓢'(fourierEuc n, ℂ)))).mpr ?_
  refine ⟨MemLp.toLp (fun ξ : fourierEuc n => wkc n k ξ * (⇑(𝓕 U : HkL2 n)) ξ) hmem, ?_⟩
  have hFourier : 𝓕 (U : 𝓢'(fourierEuc n, ℂ))
      = ((𝓕 U : HkL2 n) : 𝓢'(fourierEuc n, ℂ)) := Lp.fourier_toTemperedDistribution_eq U
  rw [show (fun ξ : fourierEuc n => ((fourierWeight (k : ℝ) ξ : ℝ) : ℂ)) = wkc n k from
    (wkc_eq_fourierWeight_complex k).symm, hFourier]
  exact (toTemperedDistribution_toLp_mul (wkc n k) (wkc_hasTemperateGrowth k)
    (𝓕 U : HkL2 n) hmem).symm

/-! ## LaTeX 第 548–552 行 + 470–482：`theorem:Fourier刻画Hk` -/

/-- **`theorem:Fourier刻画Hk`（「当且仅当」部分）**：
`u ∈ H^k(ℝⁿ) ⟺ (1+|y|^k)û ∈ L²(ℝⁿ)`。

* (⟹)（LaTeX 第 548–552 行）：由 `eq:Fourier-Hk-20` 的右半不等式
  `‖Wû‖_{L²} ≤ √C_{n,k}‖u‖_{H^k} < ∞`；
* (⟸)（LaTeX 第 553–578 行）：`memHs_of_weighted_fourierEvansLp`。 -/
theorem fourierHk_iff (k : ℕ) (U : HkL2 n) :
    memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ)) ↔
      eLpNorm (fun y : fourierEuc n =>
        (1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖) 2 volume < ⊤ := by
  refine ⟨fun hU => ?_, fun hU => memHs_of_weighted_fourierEvansLp k U hU⟩
  have hIlt : ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2) * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ)
      < ⊤ :=
    lt_of_le_of_lt (lintegral_weighted_le k U hU)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2)
    (by norm_num) (by norm_num) (aestronglyMeasurable_weighted_fourierEvansLp k U)]
  have hEq : ∫⁻ (a : fourierEuc n), ‖(1 + ‖a‖ ^ k) * ‖fourierEvansLp U a‖‖ₑ ^ ENNReal.toReal 2
      = ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2) * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ) := by
    refine lintegral_congr fun y => ?_
    exact eNorm_weighted_sq_eq k U y
  rw [hEq]
  exact hIlt

/-- **`theorem:Fourier刻画Hk`（整体组装）**：LaTeX 第 470–482 行的完整陈述，
即「当且仅当」`+` 定量双向不等式 `eq:Fourier-Hk-20`（常数 `√C_{n,k}`，
`C_{n,k} = polyConstUnif n k`）。

定量部分即上一轮的 `norm_hkEvans_equiv_l2`；「当且仅当」部分是 `fourierHk_iff`。 -/
theorem fourierHk_characterization (k : ℕ) (U : HkL2 n) :
    (memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ)) ↔
        eLpNorm (fun y : fourierEuc n =>
          (1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖) 2 volume < ⊤) ∧
      (∀ hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ)),
        (1 / Real.sqrt (polyConstUnif n k)) * evansHkNormL2 k U hU
            ≤ (eLpNorm (fun y : fourierEuc n =>
                (1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖) 2 volume).toReal ∧
          (eLpNorm (fun y : fourierEuc n =>
                (1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖) 2 volume).toReal
            ≤ Real.sqrt (polyConstUnif n k) * evansHkNormL2 k U hU) :=
  ⟨fourierHk_iff k U, fun hU => norm_hkEvans_equiv_l2 k U hU⟩

end

end LeanProject.PDE
