import MathNote.PDE.DifferenceQuotient.DqwLimit
import MathNote.PDE.DifferenceQuotient.DqwW1pAe

/-!
# 路线图第 7 步：配对收敛砖（弱导数恒等式取极限的定量核心）

主定理 `memW1p_of_diffQuot_bounded` 的第 7 步是「让 `h → 0`」。所需的一半是现成的
`tendsto_integral_mul_diffQuot`（`∫ u · D^h φ → ∫ u · ∂ᵢ φ`）；另一半是

`∫ D^{h_k} w · φ → ∫ g · φ`（`φ` 光滑紧支撑），

其中 `w` 紧支撑、`‖D^{h_k}w‖_{Lᵖ} ≤ B` 对一切 `k` 成立、`D^{h_k}w → g` 几乎处处。

**关键是只需与固定的 `φ` 配对**：由差商分部积分
`∫ D^{h}u · φ = -∫ u · D^{-h}φ`（`integral_diffQuot_mul` 取 `-h`），
故 `∫ ũ D^{h_k}φ = -∫ D^{h_k}ũ φ`，右端只需 `∫ D^{h_k}ũ · φ → ∫ g · φ`。
不需要 `φ(· + h_k eᵢ) → φ` 的一致收敛估计。

**这一半的本质是**「一致 `Lᵖ` 界 + a.e. 收敛 ⟹ 与有界函数配对收敛」，即局部 `L¹`
强收敛；它不是 `Lᵖ` 强收敛（后者一般不成立），而是 Vitali 型结论。Mathlib v4.36
**没有** `UniformIntegrable` 与 Vitali 收敛定理，故本文件直接给出证明。

## 证明梗概（高度截断 + 控制收敛；不用 Hölder、不用对偶）

设 `μ` 是有限测度（`μ univ ≠ ⊤`），`h_k := f k - g`，`r := p.toReal ∈ (1, ∞)`。

1. `‖h_k‖_{Lᵖ} ≤ 2B`（`eLpNorm_sub_le`），故 `∫⁻ ‖h_k‖ₑ ^ r ≤ (2B)^r`；
2. 逐点恒等式 `‖h_k x‖ = min ‖h_k x‖ M + max (‖h_k x‖ - M) 0`：
   * 低层 `ENNReal.ofReal (min ‖h_k x‖ M)` 被常数 `ofReal M` 控制、逐点收敛到 `0`，
     由 `lintegral` 版控制收敛得 `∫⁻ → 0`；
   * 高层逐点满足 `max (‖h_k x‖ - M) 0 ≤ M ^ (1 - r) · ‖h_k x‖ ^ r`
     （`dqw_max_sub_le_rpow_mul`），故其积分被 `M ^ (1 - r) · (2B)^r` 控制，
     令 `M → ∞` 即为 `0`（`Real.tendsto_rpow_neg_atTop`）。
3. 于是 `∫⁻ x, ‖f k x - g x‖ₑ → 0`（`ENNReal.tendsto_atTop_zero`）；
4. 由 `‖χ‖ ≤ L` 得 `‖∫ (f k - g) χ‖ ≤ L · ∫ ‖f k - g‖ = L · (∫⁻ ‖f k - g‖ₑ).toReal → 0`。

## 与主定理的接口

主定理中取 `μ := volume.restrict K`（`K` 紧致，故有限），`f k := D^{-h_k}(ζ_m · ũ)` 在
`K` 上等于 `D^{-h_k}ũ`。本文件的陈述要求 `Measurable`（而非 `AEStronglyMeasurable`），
故主定理中的 `g` 取**可测**版本（`exists_stronglyMeasurable_limit_of_tendsto_ae`）。

## 本轮（dq-72）对草稿的修补

* 新增全显式参数的包装 `dqw_rpow_eLpNorm_eq_ex`（`μ` 与 `f` 均为显式参数），
  绕开 `dqw_rpow_eLpNorm_eq'` 的测度元变量合一失败；
* `ENNReal.ofReal_add` 在本版 Mathlib 的参数名是 `p`/`q`，本文件一律用位置参数；
* `L¹` 成员性改用 Hölder 插值 `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`
  一步得到，不再需要 `dqw_le_one_add_rpow` 那条长链；
* `eLpNorm_one_eq_lintegral_eNorm`（大写 `N`）；
* `Tendsto` 目标为 `∀ᶠ ≤ ε` 处显式给出元素类型（`∃ N, ∀ n ≥ N` 形式）。

本文件零 `sorry`。 -/

open MeasureTheory Filter
open scoped Topology ENNReal Convolution Pointwise

namespace LeanProject.PDE

/-! ## 0. `dqw_rpow_eLpNorm_eq'` 的全显式参数包装 -/

/-- **`eLpNorm` 的 `p` 次幂的积分表示**（`μ` 与 `f` 均为显式参数）。

这是 `dqw_rpow_eLpNorm_eq'` 的包装：后者把 `μ`、`f` 写成隐式参数时，`∂?m` 形式的
测度元变量在 `rw`/`.symm` 中经常合一失败（见路线图 §6）。显式给出后类型是确定的。 -/
theorem dqw_rpow_eLpNorm_eq_ex {α : Type*} [MeasureSpace α] (μ : Measure α) (f : α → ℝ)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f p μ) ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ :=
  dqw_rpow_eLpNorm_eq' (μ := μ) (f := f) hp0 hptop hf

/-! ## 1. 实数层的初等估计 -/

set_option maxHeartbeats 1000000 in
/-- **高度截断的幂次估计**：`max (x - M) 0 ≤ M ^ (1 - r) · max x 0 ^ r`（`M > 0`、`r ≥ 1`）。

证明：`x ≤ M` 时左边为 `0`；`x > M` 时令 `t := x / M ≥ 1`，由 `t - 1 ≤ t ≤ t ^ r`
得 `x - M = M (t - 1) ≤ M t ^ r`，而 `M t ^ r = M · (x/M)^r = M ^ (1 - r) x ^ r`。 -/
theorem dqw_max_sub_le_rpow_mul {x M r : ℝ} (hM : 0 < M) (hr : 1 ≤ r) :
    max (x - M) 0 ≤ M ^ (1 - r) * (max x 0) ^ r := by
  by_cases hx : x ≤ M
  · rw [max_eq_right (by linarith : x - M ≤ 0)]
    exact mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg (le_max_right _ _) _)
  · have hx' : M < x := lt_of_not_ge hx
    have hx0 : 0 < x := lt_trans hM hx'
    have hdiv : 1 ≤ x / M := by rw [le_div_iff₀ hM]; linarith
    have ht : x / M - 1 ≤ (x / M) ^ r := by
      have h1 : (x / M) ^ (1 : ℝ) ≤ (x / M) ^ r :=
        Real.rpow_le_rpow_of_exponent_le hdiv hr
      rw [Real.rpow_one] at h1
      linarith
    have hstep : x - M ≤ M * (x / M) ^ r := by
      have h2 : x - M = M * (x / M - 1) := by
        field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_left ht hM.le
    have hkey : M ^ (1 - r) * x ^ r = M * (x / M) ^ r := by
      rw [Real.rpow_sub hM 1 r, Real.rpow_one, Real.div_rpow hx0.le hM.le,
        div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [max_eq_left (show (0 : ℝ) ≤ x - M by linarith),
      max_eq_left (show (0 : ℝ) ≤ x from le_of_lt hx0), hkey]
    exact hstep

/-- `ofReal (‖y‖ ^ r) = ‖y‖ₑ ^ r`（`r ≥ 0`）。 -/
theorem dqw_ofReal_norm_rpow (y : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (‖y‖ ^ r) = ‖y‖ₑ ^ r := by
  rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg y) hr]

/-- **`1 < p < ∞` 时 `Lᵖ` 函数属于 `L¹`**（有限测度下的 Hölder 插值）。

`‖f‖_{L¹} ≤ ‖f‖_{Lᵖ} · (μ univ) ^ (1 - 1/p)`；因 `1 - 1/p > 0` 且 `μ univ ≠ ⊤`，
右端有限。这条替换了草稿里 `1 + ‖y‖ₑ ^ p.toReal` 那条较长的控制链。 -/
theorem dqw_memLp_one_of_memLp {α : Type*} [MeasureSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) (hμ : μ Set.univ ≠ ⊤)
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hb : eLpNorm f p μ ≠ ⊤) :
    MemLp f 1 μ := by
  have hr1 : 1 < p.toReal := by
    have h' := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp1
    simpa using h'
  have hexp : (0 : ℝ) ≤ (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    have h1 : ((1 : ℝ≥0∞)).toReal = 1 := by simp
    rw [h1, one_div_one]
    have h2 : 1 / p.toReal < 1 := by
      rw [div_lt_one (by linarith)]
      exact hr1
    linarith
  have hle : eLpNorm f 1 μ
      ≤ eLpNorm f p μ * μ Set.univ ^ ((1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (le_of_lt hp1) hf
  exact memLp_iff.mpr (lt_of_le_of_lt hle
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hb)
      (ENNReal.rpow_lt_top_of_nonneg hexp hμ)))

/-! ## 2. 一致 `Lᵖ` 界 + a.e. 收敛 ⟹ `‖f k - g‖_{L¹} → 0` -/

set_option maxHeartbeats 3000000 in
/-- **路线图第 7 步的核心砖**：有限测度上，`‖f k‖_{Lᵖ} ≤ B`、`‖g‖_{Lᵖ} ≤ B`、
`f k → g` a.e.，则 `∫⁻ x, ‖f k x - g x‖ₑ → 0`（即 `f k → g` 于 `L¹`）。 -/
theorem dqw_tendsto_lintegral_sub_of_ae {α : Type*} [MeasureSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) {f : ℕ → α → ℝ} {g : α → ℝ}
    {B : ℝ} (hB0 : 0 ≤ B) (hμ : μ Set.univ ≠ ⊤)
    (hf : ∀ k, Measurable (f k))
    (hb : ∀ k, eLpNorm (f k) p μ ≤ ENNReal.ofReal B)
    (hg : Measurable g)
    (hgb : eLpNorm g p μ ≤ ENNReal.ofReal B)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (nhds (g x))) :
    Tendsto (fun k => ∫⁻ x, ‖f k x - g x‖ₑ ∂μ) atTop (nhds 0) := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp1)
  have hr1 : 1 < p.toReal := by
    have h' := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp1
    simpa using h'
  have hrpos : (0 : ℝ) < p.toReal := lt_trans zero_lt_one hr1
  have h2B : (0 : ℝ) ≤ 2 * B := by linarith
  have hmeask : ∀ k, Measurable (fun x => f k x - g x) := fun k => (hf k).sub hg
  have hΔ : ∀ k, eLpNorm (fun x => f k x - g x) p μ ≤ ENNReal.ofReal (2 * B) := by
    intro k
    calc eLpNorm (fun x => f k x - g x) p μ ≤ eLpNorm (f k) p μ + eLpNorm g p μ :=
          eLpNorm_sub_le hp1.le
      _ ≤ ENNReal.ofReal B + ENNReal.ofReal B := add_le_add (hb k) hgb
      _ = ENNReal.ofReal (2 * B) := by
          rw [← ENNReal.ofReal_add hB0 hB0]
          congr 1
          ring
  have hmeasPow : ∀ k, Measurable fun x => ‖f k x - g x‖ₑ ^ p.toReal := fun k =>
    (ENNReal.continuous_rpow_const (y := p.toReal)).measurable.comp (hmeask k).eNorm
  have hpow : ∀ k, ∫⁻ x, ‖f k x - g x‖ₑ ^ p.toReal ∂μ
      ≤ ENNReal.ofReal ((2 * B) ^ p.toReal) := by
    intro k
    have hEq : (eLpNorm (fun x => f k x - g x) p μ) ^ p.toReal
        = ∫⁻ x, ‖f k x - g x‖ₑ ^ p.toReal ∂μ :=
      dqw_rpow_eLpNorm_eq_ex μ (fun x => f k x - g x) hp0 hptop
        (hmeask k).aestronglyMeasurable
    rw [← hEq]
    exact (ENNReal.rpow_le_rpow (hΔ k) hrpos.le).trans
      (le_of_eq (ENNReal.ofReal_rpow_of_nonneg h2B hrpos.le))
  -- 目标形式化为「对一切 `ε > 0`，最终 `∫⁻ ≤ ε`」
  refine ENNReal.tendsto_atTop_zero.mpr (fun ε hε => ?_)
  rcases eq_or_ne ε ⊤ with htop | hεtop
  · exact ⟨0, fun k _ => htop.symm ▸ le_top⟩
  · have hεpos : (0 : ℝ) < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
    -- 取 `M > 0` 使 `M ^ (1 - r) * (2B)^r ≤ ε.toReal / 2`
    have hlim0 : Tendsto (fun M : ℝ => M ^ (1 - p.toReal) * (2 * B) ^ p.toReal)
        atTop (nhds 0) := by
      have h := (tendsto_rpow_neg_atTop
        (show (0 : ℝ) < p.toReal - 1 by linarith)).mul_const ((2 * B) ^ p.toReal)
      simpa [neg_sub] using h
    have hhalf : (0 : ℝ) < ε.toReal / 2 := by linarith
    have hevM : ∀ᶠ M : ℝ in atTop, 0 < M ∧
        M ^ (1 - p.toReal) * (2 * B) ^ p.toReal ≤ ε.toReal / 2 := by
      have h1 : ∀ᶠ M : ℝ in atTop,
          M ^ (1 - p.toReal) * (2 * B) ^ p.toReal < ε.toReal / 2 :=
        hlim0.eventually (eventually_lt_nhds hhalf)
      filter_upwards [h1, eventually_gt_atTop (0 : ℝ)] with M hM1 hM2
      exact ⟨hM2, le_of_lt hM1⟩
    obtain ⟨M, hM0, hMbig⟩ := hevM.exists
    have hεhalf : ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal (ε.toReal / 2) = ε := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      rw [show ε.toReal / 2 + ε.toReal / 2 = ε.toReal by ring, ENNReal.ofReal_toReal hεtop]
    -- 低层：控制收敛到 `0`
    have hlow : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (min ‖f k x - g x‖ M) ∂μ) atTop
        (nhds 0) := by
      have h : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (min ‖f k x - g x‖ M) ∂μ) atTop
          (nhds (∫⁻ _x, (0 : ℝ≥0∞) ∂μ)) := by
        refine tendsto_lintegral_filter_of_dominated_convergence
          (bound := fun _ => ENNReal.ofReal M) ?_ ?_ ?_ ?_
        · filter_upwards with k
          exact (((hf k).sub hg).norm.min measurable_const).ennreal_ofReal
        · filter_upwards with k
          exact Filter.Eventually.of_forall (fun x => ENNReal.ofReal_mono (min_le_right _ _))
        · rw [lintegral_const]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ
        · filter_upwards [hlim] with x hx
          have h1 : Tendsto (fun k => ‖f k x - g x‖) atTop (nhds 0) := by
            have h2 : Tendsto (fun k => f k x - g x) atTop (nhds (g x - g x)) :=
              hx.sub_const (g x)
            simpa using h2.norm
          have h3 : Tendsto (fun k => min ‖f k x - g x‖ M) atTop (nhds 0) := by
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
              (fun k => le_min (norm_nonneg _) hM0.le) (fun k => min_le_left _ _)
          have h5 : Tendsto (fun k => ENNReal.ofReal (min ‖f k x - g x‖ M)) atTop
              (nhds (ENNReal.ofReal 0)) :=
            (ENNReal.continuous_ofReal.tendsto 0).comp h3
          simpa only [ENNReal.ofReal_zero] using h5
      simpa using h
    -- 高层：一致小
    have hhigh : ∀ k, ∫⁻ x, ENNReal.ofReal (max (‖f k x - g x‖ - M) 0) ∂μ
        ≤ ENNReal.ofReal (ε.toReal / 2) := by
      intro k
      have h1 : ∫⁻ x, ENNReal.ofReal (max (‖f k x - g x‖ - M) 0) ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal (M ^ (1 - p.toReal) * ‖f k x - g x‖ ^ p.toReal) ∂μ := by
        refine lintegral_mono (fun x => ENNReal.ofReal_mono ?_)
        have hm : max ‖f k x - g x‖ 0 = ‖f k x - g x‖ := max_eq_left (norm_nonneg _)
        simpa only [hm] using dqw_max_sub_le_rpow_mul (x := ‖f k x - g x‖) hM0 hr1.le
      have h2 : ∫⁻ x, ENNReal.ofReal (M ^ (1 - p.toReal) * ‖f k x - g x‖ ^ p.toReal) ∂μ
          = ENNReal.ofReal (M ^ (1 - p.toReal)) *
              ∫⁻ x, ‖f k x - g x‖ₑ ^ p.toReal ∂μ := by
        calc ∫⁻ x, ENNReal.ofReal (M ^ (1 - p.toReal) * ‖f k x - g x‖ ^ p.toReal) ∂μ
            = ∫⁻ x, ENNReal.ofReal (M ^ (1 - p.toReal)) *
                ENNReal.ofReal (‖f k x - g x‖ ^ p.toReal) ∂μ := by
              refine lintegral_congr (fun x => ?_)
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg hM0.le _)]
          _ = ∫⁻ x, ENNReal.ofReal (M ^ (1 - p.toReal)) *
                ‖f k x - g x‖ₑ ^ p.toReal ∂μ := by
              refine lintegral_congr (fun x => ?_)
              rw [dqw_ofReal_norm_rpow (f k x - g x) hrpos.le]
          _ = ENNReal.ofReal (M ^ (1 - p.toReal)) *
                ∫⁻ x, ‖f k x - g x‖ₑ ^ p.toReal ∂μ :=
              lintegral_const_mul'' _ (hmeasPow k).aemeasurable
      have h3 : ENNReal.ofReal (M ^ (1 - p.toReal)) *
            ∫⁻ x, ‖f k x - g x‖ₑ ^ p.toReal ∂μ
          ≤ ENNReal.ofReal (M ^ (1 - p.toReal)) * ENNReal.ofReal ((2 * B) ^ p.toReal) :=
        mul_le_mul_of_nonneg_left (hpow k) (by positivity)
      have h4 : ENNReal.ofReal (M ^ (1 - p.toReal)) * ENNReal.ofReal ((2 * B) ^ p.toReal)
          ≤ ENNReal.ofReal (ε.toReal / 2) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM0.le _)]
        exact ENNReal.ofReal_mono hMbig
      exact h1.trans (h2 ▸ (h3.trans h4))
    obtain ⟨N, hN⟩ : ∃ N, ∀ k ≥ N,
        ∫⁻ x, ENNReal.ofReal (min ‖f k x - g x‖ M) ∂μ ≤ ENNReal.ofReal (ε.toReal / 2) :=
      ENNReal.tendsto_atTop_zero.mp hlow (ENNReal.ofReal (ε.toReal / 2)) (by positivity)
    refine ⟨N, fun k hk => ?_⟩
    calc ∫⁻ x, ‖f k x - g x‖ₑ ∂μ
        ≤ ∫⁻ x, (ENNReal.ofReal (min ‖f k x - g x‖ M)
            + ENNReal.ofReal (max (‖f k x - g x‖ - M) 0)) ∂μ := by
          refine lintegral_mono (fun x => ?_)
          have hnn : (0 : ℝ) ≤ |f k x - g x| := abs_nonneg _
          have hdec : |f k x - g x| = min |f k x - g x| M
              + max (|f k x - g x| - M) 0 := by
            rcases le_total |f k x - g x| M with h1 | h1
            · rw [min_eq_left h1, max_eq_right (by linarith)]; ring
            · rw [min_eq_right h1, max_eq_left (by linarith)]; ring
          have hEq : ‖f k x - g x‖ₑ = ENNReal.ofReal (min ‖f k x - g x‖ M)
              + ENNReal.ofReal (max (‖f k x - g x‖ - M) 0) := by
            rw [Real.eNorm_eq_ofReal_abs]
            simp only [Real.norm_eq_abs]
            conv_lhs => rw [hdec]
            exact ENNReal.ofReal_add (by positivity) (by positivity)
          exact le_of_eq hEq
      _ = ∫⁻ x, ENNReal.ofReal (min ‖f k x - g x‖ M) ∂μ
            + ∫⁻ x, ENNReal.ofReal (max (‖f k x - g x‖ - M) 0) ∂μ :=
          lintegral_add_left ((((hf k).sub hg).norm.min measurable_const).ennreal_ofReal) _
      _ ≤ ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal (ε.toReal / 2) :=
          add_le_add (hN k hk) (hhigh k)
      _ = ε := hεhalf

/-! ## 3. 与有界函数配对的收敛 -/

set_option maxHeartbeats 3000000 in
/-- **路线图第 7 步**：`‖f k‖_{Lᵖ} ≤ B`、`‖g‖_{Lᵖ} ≤ B`、`f k → g` a.e.、`‖χ‖ ≤ L`，
则 `∫ f k · χ → ∫ g · χ`（`μ` 有限测度）。 -/
theorem dqw_tendsto_integral_mul_of_ae {α : Type*} [MeasureSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) {f : ℕ → α → ℝ} {g χ : α → ℝ}
    {B L : ℝ} (hB0 : 0 ≤ B) (hμ : μ Set.univ ≠ ⊤)
    (hf : ∀ k, Measurable (f k))
    (hb : ∀ k, eLpNorm (f k) p μ ≤ ENNReal.ofReal B)
    (hg : Measurable g)
    (hgb : eLpNorm g p μ ≤ ENNReal.ofReal B)
    (hχ : Measurable χ) (hχb : ∀ x, ‖χ x‖ ≤ L)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (nhds (g x))) :
    Tendsto (fun k => ∫ x, f k x * χ x ∂μ) atTop (nhds (∫ x, g x * χ x ∂μ)) := by
  classical
  have hBtop : eLpNorm g p μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgb
  have hBtop' : ∀ k, eLpNorm (f k) p μ ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb k)
  have hfint : ∀ k, Integrable (f k) μ := fun k =>
    memLp_one_iff_integrable.mp
      (dqw_memLp_one_of_memLp hp1 hptop hμ (hf k).aestronglyMeasurable (hBtop' k))
  have hgint : Integrable g μ :=
    memLp_one_iff_integrable.mp
      (dqw_memLp_one_of_memLp hp1 hptop hμ hg.aestronglyMeasurable hBtop)
  have hmul : ∀ k, Integrable (fun x => f k x * χ x) μ := fun k =>
    (hfint k).mul_bdd hχ.aestronglyMeasurable (Filter.Eventually.of_forall hχb)
  have hmulg : Integrable (fun x => g x * χ x) μ :=
    hgint.mul_bdd hχ.aestronglyMeasurable (Filter.Eventually.of_forall hχb)
  have hmain := dqw_tendsto_lintegral_sub_of_ae hp1 hptop hB0 hμ hf hb hg hgb hlim
  have hreal : Tendsto (fun k => (∫⁻ x, ‖f k x - g x‖ₑ ∂μ).toReal) atTop (nhds 0) := by
    have h1 : Tendsto (fun k => (∫⁻ x, ‖f k x - g x‖ₑ ∂μ).toReal) atTop
        (nhds ((0 : ℝ≥0∞).toReal)) :=
      (ENNReal.tendsto_toReal (a := (0 : ℝ≥0∞)) (by simp)).comp hmain
    simpa using h1
  have hnorm : ∀ k, ‖∫ x, f k x * χ x ∂μ - ∫ x, g x * χ x ∂μ‖
      ≤ L * (∫⁻ x, ‖f k x - g x‖ₑ ∂μ).toReal := by
    intro k
    have hsub : ∫ x, f k x * χ x ∂μ - ∫ x, g x * χ x ∂μ
        = ∫ x, (f k x - g x) * χ x ∂μ := by
      rw [← integral_sub (hmul k) hmulg]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by ring))
    have hInt1 : Integrable (fun x => ‖(f k x - g x) * χ x‖) μ := by
      have h' : Integrable (fun x => f k x * χ x - g x * χ x) μ := (hmul k).sub hmulg
      simpa only [sub_mul] using h'.norm
    have hInt2 : Integrable (fun x => ‖f k x - g x‖ * L) μ := by
      have h' : Integrable (fun x => f k x - g x) μ := (hfint k).sub hgint
      simpa only using h'.norm.mul_const L
    have h4 : ∫ x, ‖f k x - g x‖ ∂μ = (∫⁻ x, ‖f k x - g x‖ₑ ∂μ).toReal := by
      have hInt : Integrable (fun x => ‖f k x - g x‖) μ := by
        have h' : Integrable (fun x => f k x - g x) μ := (hfint k).sub hgint
        exact h'.norm
      have h1 : ENNReal.ofReal (∫ x, ‖f k x - g x‖ ∂μ) = ∫⁻ x, ‖f k x - g x‖ₑ ∂μ := by
        rw [ofReal_integral_eq_lintegral_ofReal (f := fun x => ‖f k x - g x‖) hInt
          (Filter.Eventually.of_forall (fun x => norm_nonneg _))]
        exact lintegral_congr (fun x => by
          rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs])
      rw [← h1, ENNReal.toReal_ofReal (integral_nonneg (fun x => norm_nonneg _))]
    rw [hsub]
    calc ‖∫ x, (f k x - g x) * χ x ∂μ‖
        ≤ ∫ x, ‖(f k x - g x) * χ x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖f k x - g x‖ * L ∂μ := by
          refine integral_mono hInt1 hInt2 (fun x => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hχb x) (norm_nonneg _)
      _ = L * ∫ x, ‖f k x - g x‖ ∂μ := by rw [integral_mul_const, mul_comm]
      _ = L * (∫⁻ x, ‖f k x - g x‖ₑ ∂μ).toReal := by rw [h4]
  have hzero : Tendsto (fun k => ‖∫ x, f k x * χ x ∂μ - ∫ x, g x * χ x ∂μ‖)
      atTop (nhds 0) := by
    have hbnd : Tendsto (fun k => L * (∫⁻ x, ‖f k x - g x‖ₑ ∂μ).toReal) atTop (nhds 0) := by
      have h := hreal.const_mul L
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbnd
      (fun k => norm_nonneg _) hnorm
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  simpa [dist_eq_norm] using hzero

end LeanProject.PDE
