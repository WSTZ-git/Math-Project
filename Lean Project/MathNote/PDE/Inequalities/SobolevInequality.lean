import Mathlib
import MathNote.PDE.WeakDeriv.SobolevBasic
import MathNote.PDE.WeakDeriv.MultiUniqueness
import MathNote.PDE.Holder.Holder
import MathNote.PDE.WeakDeriv.WkpNorm
import MathNote.PDE.Inequalities.SobolevExp
import MathNote.PDE.Inequalities.GNS
import MathNote.PDE.Approximation.Approximation

/-!
# Sobolev 不等式（§6）

对应 LaTeX：`Chapter-05/section-06.tex`（Evans《偏微分方程》5.6 节）。

本节把 Sobolev 空间嵌入到 Lebesgue 空间 `L^q` 与 Hölder 空间 `C^{k,γ}`。
三种情形（LaTeX 的 `align:ch05-H-1表示系数`、`align:ch05-情形2`、`align:ch05-情形3`）：

* `1 ≤ p < n`：`W^{1,p} ↪ L^{p*}`，`p* = np/(n-p)` 为 Sobolev 共轭指数
* `p = n`：`W^{1,n} ↪ L^q`（`q ≥ n` 任意）
* `n < p ≤ ∞`：`W^{1,p} ↪ C^{0,1-n/p}`（Morrey 不等式）

## 文件结构（本轮重构后）

**定义与算术层已抽出到 `SobolevExp.lean`**（`sobolevIneq.conjugateExponent`、
`generalExponent`、`morreyExponent`、`regularityOrder`、`gammaIndex`、
`IsNonInteger`、`gradNorm`、`weakGradENorm`、`HasExtension`、`MemCinftyClosure`
以及它们的全部算术引理）。原因是 `GNS.lean` 需要这些定义来陈述 GNS 不等式，
而 `SobolevInequality.lean` 又需要 `GNS.lean` 的证明来消去 `gns` 的 `sorry`；
抽出公共底座后依赖图无环：

`SobolevExp.lean → GNS.lean → SobolevInequality.lean`。

## 本文件的内容

* `sobolevIneq.gns`：Gagliardo–Nirenberg–Sobolev 不等式
  （`theorem:Gagliardo--Nirenberg--Sobolev不等式`），常数 `C = p(n-1)/(n-p)`；
  **证明在 `GNS.lean`（`gns.gns_shadow`），本文件只做接线**
* `sobolevIneq.sobolev_embedding_ln`：`p = n` 的推论
  （`corollary:Sobolev嵌入Lqq大于n`）
* `sobolevIneq.w1p_estimate`：`theorem:ch05-W1p估计`
* `sobolevIneq.w1p0_estimate`：`theorem:ch05-W1p0估计`（**本轮已证**，见下）
* `sobolevIneq.morrey`、`sobolevIneq.morrey_top`：Morrey 不等式
  （`theorem:Morrey不等式`，含 `p = ∞` 情形）

* `sobolevIneq.w1p_bounded_estimate`：`theorem:ch05-W1p有界估计`
* `sobolevIneq.morrey_local`：`corollary:ch05-Morrey局部估计`
* `sobolevIneq.general_sobolev_lt`、`.general_sobolev_gt`、`.general_sobolev_gt_integer`：
  `theorem:ch05-一般Sobolev不等式` 的两个情形
* `sobolevIneq.enorm_le_eLpNorm_top`、`sobolevIneq.morrey_top`：`p = ∞` 的 Morrey 情形
* `sobolevIneq.contDiffOn_of_memSobolevInfty` 等：`theorem:ch05-Winfty光滑性`

## 证明状态（本轮）

* **已证**：`sobolevIneq.gns`（由 `GNS.lean` 接线）、`sobolevIneq.w1p0_estimate`
  （走 `MemWkp0On` 的逼近序列 + GNS + Fatou 型极限 + 有限测度上的
  `L^q`–`L^{p*}` 比较）、`sobolevIneq.w1p_estimate`（`HasExtension` 拓张 +
  全局磨光 + GNS + Fatou）、`sobolevIneq.morrey_top`（`p = ∞` 情形），
  以及 **`sobolevIneq.morrey`（直接组合 `GNS.lean` 的
  `gns.abs_sub_le_holderConst` 与 `gns.supNorm_le`，不需要极坐标、不需要 `u` 紧支撑）**；
  **`sobolevIneq.sobolev_embedding_ln`（本轮新证：`p = n` 临界情形，走
  `sobolevIneq.gagliardo_step` + 对数凸插值 `sobolevIneq.eLpNorm_rpow_interp`，
  不需要 Moser 迭代）**。
* **`k < n/p` 的一般 Sobolev 不等式（`general_sobolev_lt`，本轮新证）**：走
  「整体（紧支撑、`univ` 上）对 `k` 归纳 + 每步用弱导数版 GNS」的路线（**不换指数**，
  因此不需要 `HasExtension` 在 `p*` 下的版本），末了用 `HasExtension` 与
  `ae_eq_restrict_of_forall_mem` 回到 `U`。配套新砖：
  `MemWkpOn.exists_compactSupport_jet`（紧支撑弱导数代表族）、
  `w1p_univ_estimate`（`W^{1,p}(ℝⁿ)` 的 GNS，弱导数 + 紧支撑）、
  `wkpENorm_one_le_of_forall`、`HasWeakDeriv.ae_eq_zero_of_eq_zero_on_open`（弱导数局部性）。
* **`k > n/p` 且 `n/p ∈ ℤ` 的一般 Sobolev 不等式（`general_sobolev_gt_integer`，本轮新证）**：
  先由 `HasExtension` 取紧支撑延拓 `u₁ ∈ W^{k,p}(ℝⁿ)`，对每个 `|α| ≤ k-[n/p]-1` 做
  `[n/p]-1` 次 GNS 降指数得 `D^α u₁ ∈ W^{2,n}(ℝⁿ)`（`si_descent_int`），
  再用临界嵌入 `W^{1,n}(ℝⁿ) ⊆ L^Q`（`si_limiting_ln`：由 `sobolev_embedding_ln` +
  磨光 + Fatou 得到；`si_one_step_lim` 把它提升为 `W^{2,n} → W^{1,Q}`，
  `Q = n/(1-γ)`），最后用 `si_morrey_global` 取连续代表元（Morrey 指数恰为 `γ`），
  整体用 `si_gsob_int_global` 统一常数，末了用 `si_contDiffOn_of_truncJet` 组装
  并经 `HasExtension` 回到 `U`。**陈述已补回 LaTeX 原文的「`U` 有界开」
  （`hUo`、`hUb`），并因 `n = 1` 端点缺一维嵌入而附加 `2 ≤ n`**。
* **无剩余 `sorry`**：`contDiffOn_of_memSobolevInfty` 与
  `exists_memCinftyClosure_of_memSobolevInfty` 均已证完（后者的一维端点见
  `si_exists_memCkClosure_of_one_dim`），详见文末第十节。

## 表示选择

* `‖Du‖_{L^p}` 用 `eLpNorm (sobolevIneq.gradNorm u) p` 表示，其中
  `gradNorm u x = ‖fderiv ℝ u x‖` 是 Fréchet 导数的算子范数
  （对 `ℝ` 值函数即欧氏梯度的范数）。
* 弱导数情形下梯度范数没有典范代表（`Classical.choose` 选择），
  故用 `sobolevIneq.weakGradENorm`：逐坐标 `eLpNorm` 之和。
* `W^{k,p}` 的范数直接用已有的 `wkpENorm`（各阶弱导数的 `L^p` 半范数之和），
  与 LaTeX 中的 `‖u‖_{W^{k,p}}` 等价。

## 陈述审计

逐条核对了全部 14 条原 `sorry` 陈述，其中 **5 条按原样为假**（缺假设），
已做最小修正并就地记录 `TODO(statement fixed)` + 反例；详见文件末尾
「陈述修正」一节。另有 2 条陈述（`morrey_top`、`memSobolevInftyOn_of_memCinftyClosure`）
修正后已证出。

本轮又补上第 6 条：`general_sobolev_gt_integer` 的原陈述漏抄了 LaTeX
`theorem:ch05-一般Sobolev不等式` 开头的「设 `U` 为 `ℝⁿ` 的有界开子集」，
现补回 `(hUo : IsOpen U)`、`(hUb : Bornology.IsBounded U)`（标 `TODO(statement fixed)`）；
同时因 `n = 1` 端点（此时 `p = 1`）缺一维嵌入 `W^{1,1}(ℝ) ⊆ L^∞`，
另加 `(hn : 2 ≤ n)`（标 `TODO(statement)`）。
-/

open MeasureTheory
open scoped Topology ENNReal Convolution

namespace LeanProject.PDE

/-! ## 一、Gagliardo–Nirenberg–Sobolev 不等式 -/

/-- **Gagliardo–Nirenberg–Sobolev 不等式**
（`theorem:Gagliardo--Nirenberg--Sobolev不等式`，`align:ch05-GNS`）。

设 `1 ≤ p < n`。则存在只依赖 `p` 与 `n` 的常数 `C = p(n-1)/(n-p)`，使对一切
`u ∈ C_c^1(ℝⁿ)`（此处取 `C_c^∞`，更强）有

`‖u‖_{L^{p*}(ℝⁿ)} ≤ C ‖Du‖_{L^{p}(ℝⁿ)}`。

证明：**见 `GNS.lean`**。本文件只做接线：`gns.gns_shadow` 的陈述与本定理逐字相同，
故证明项就是 `gns.gns_shadow hp hpn`。

`GNS.lean` 中的证明分两步（Evans 5.6.1 Step 1–3）：先对 `p = 1` 用沿坐标直线的
线段公式与网格线引理（`gns.gridLines`）得到常数恰为 `1` 的 Gagliardo 不等式
`∫|u|^{n/(n-1)} ≤ (∫‖Du‖)^{n/(n-1)}`，再对 `|u|^γ`（`γ = p(n-1)/(n-p)`）应用
`p = 1` 情形并用 Hölder 不等式。 -/
theorem sobolevIneq.gns {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n) :
    ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) u → HasCompactSupport u →
      eLpNorm u (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) volume ≤
        ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
          eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal p) volume :=
  gns.gns_shadow hp hpn

/-- GNS 中的常数 `C = p(n-1)/(n-p)` 非负（`1 ≤ p < n`）。 -/
theorem sobolevIneq.gnsConstant_nonneg {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n) :
    0 ≤ p * ((n : ℝ) - 1) / ((n : ℝ) - p) := by
  have hn : (0 : ℝ) < n := lt_trans (lt_of_lt_of_le zero_lt_one hp) hpn
  have h1 : (0 : ℝ) ≤ p * ((n : ℝ) - 1) :=
    mul_nonneg (le_trans zero_le_one hp) (by linarith)
  exact div_nonneg h1 (sub_pos.mpr hpn).le

/-- **`L^p` 半范数的对数凸插值**：`‖f‖_{L^q} ≤ ‖f‖_{L^a}^{1-θ} ‖f‖_{L^b}^{θ}`，
当 `1/q = (1-θ)/a + θ/b` 且 `0 ≤ θ ≤ 1`。由 Hölder 不等式
（`ENNReal.lintegral_mul_norm_pow_le`）直接得到。 -/
theorem sobolevIneq.eLpNorm_rpow_interp {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f μ) {a b q θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hidx : 1 / q = (1 - θ) / a + θ / b) :
    eLpNorm f (ENNReal.ofReal q) μ ≤
      eLpNorm f (ENNReal.ofReal a) μ ^ (1 - θ) *
        eLpNorm f (ENNReal.ofReal b) μ ^ θ := by
  have hFmeas : AEMeasurable (fun x => ‖f x‖ₑ) μ := hf.aemeasurable.eNorm
  have hI : ∀ r : ℝ, 0 < r →
      eLpNorm f (ENNReal.ofReal r) μ = (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) ^ (1 / r) := by
    intro r hr
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hr)
      ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hr.le]
  set p : ℝ := (1 - θ) * q / a with hpdef
  set s : ℝ := θ * q / b with hsdef
  have hp0 : 0 ≤ p := by rw [hpdef]; positivity
  have hs0 : 0 ≤ s := by rw [hsdef]; positivity
  have haa : (a : ℝ) ≠ 0 := ha.ne'
  have hbb : (b : ℝ) ≠ 0 := hb.ne'
  have hqq : (q : ℝ) ≠ 0 := hq.ne'
  have hps : p + s = 1 := by
    rw [hpdef, hsdef]
    have h1 : (1 - θ) * q / a + θ * q / b = q * ((1 - θ) / a + θ / b) := by
      field_simp
    rw [h1, ← hidx]
    field_simp
  have hkey : ∫⁻ x, ‖f x‖ₑ ^ q ∂μ ≤
      (∫⁻ x, ‖f x‖ₑ ^ a ∂μ) ^ p * (∫⁻ x, ‖f x‖ₑ ^ b ∂μ) ^ s := by
    have hmain := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
      (f := fun x => ‖f x‖ₑ ^ a) (g := fun x => ‖f x‖ₑ ^ b)
      (hFmeas.pow_const a) (hFmeas.pow_const b) hp0 hs0 hps
    refine le_trans (le_of_eq ?_) hmain
    refine lintegral_congr (fun x => ?_)
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    rw [← ENNReal.rpow_add_of_nonneg (a * p) (b * s) (by positivity) (by positivity)]
    congr 1
    rw [hpdef, hsdef]
    field_simp
    ring
  rw [hI q hq, hI a ha, hI b hb]
  refine le_trans (ENNReal.rpow_le_rpow hkey (by positivity : (0:ℝ) ≤ 1 / q)) ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 1 / q)]
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have h1 : p * (1 / q) = (1 / a) * (1 - θ) := by
    rw [hpdef]; field_simp
  have h2 : s * (1 / q) = (1 / b) * θ := by
    rw [hsdef]; field_simp
  rw [h1, h2, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]


/-- **Gagliardo 步骤**：对光滑紧支撑 `u` 与实指数 `Γ > 1`，

`(‖u‖_{L^{Γn'}})^Γ ≤ Γ (‖u‖_{L^{(Γ-1)n'}})^{Γ-1} ‖Du‖_{L^n}`，`n' = n/(n-1)`。

由 `p = 1` 的 Gagliardo 不等式（`gns.gagliardo_eLpNorm`）作用于 `v = ‖u‖^Γ`，
再对 `(‖u‖^{Γ-1}, ‖Du‖)` 用 Hölder（共轭指数 `n'`、`n`）得到。 -/
theorem sobolevIneq.gagliardo_step {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hc : HasCompactSupport u)
    {Γ : ℝ} (hΓ : 1 < Γ) :
    eLpNorm u (ENNReal.ofReal (Γ * ((n : ℝ) / ((n : ℝ) - 1)))) volume ^ Γ ≤
      ENNReal.ofReal Γ *
        eLpNorm u (ENNReal.ofReal ((Γ - 1) * ((n : ℝ) / ((n : ℝ) - 1)))) volume ^
          (Γ - 1) *
        eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal n) volume := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hΓ0 : (0 : ℝ) < Γ := lt_trans zero_lt_one hΓ
  have hΓm0 : (0 : ℝ) < Γ - 1 := by linarith
  have hN'pos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos hnpos hnd
  -- 供 `eNorm_fderiv_norm_rpow_le` 使用的 `ℝ≥0` 版本指数（只在一点用到）
  set G : NNReal := ⟨Γ, hΓ0.le⟩ with hGdef
  have hGcoe : (G : ℝ) = Γ := rfl
  have hG1 : (1 : NNReal) < G := by
    rw [← NNReal.coe_lt_coe, hGcoe]; simpa using hΓ
  have hcoe : ((G : NNReal) : ℝ≥0∞) = ENNReal.ofReal Γ := by
    rw [← hGcoe, (ENNReal.ofReal_coe_nnreal (p := G)).symm]
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ‖u x‖ ^ Γ with hvdef
  have hv_cont : ContDiff ℝ 1 v := by
    rw [hvdef]
    exact (hu.of_le (by simp)).norm_rpow hΓ
  have hv_supp : HasCompactSupport v := by
    rw [hvdef]
    exact hc.norm.rpow_const hΓ0.ne'
  have hdiff : Differentiable ℝ u := (hu.of_le (by simp)).differentiable one_ne_zero
  have hgag := gns.gagliardo_eLpNorm hv_cont hv_supp hn
  -- 左端
  have hLHS : eLpNorm v (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1))) volume =
      eLpNorm u (ENNReal.ofReal (Γ * ((n : ℝ) / ((n : ℝ) - 1)))) volume ^ Γ := by
    have hGN'pos : 0 < Γ * ((n : ℝ) / ((n : ℝ) - 1)) := mul_pos hΓ0 hN'pos
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hN'pos)
      ENNReal.ofReal_ne_top hv_cont.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hN'pos.le]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hGN'pos)
      ENNReal.ofReal_ne_top hu.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hGN'pos.le]
    rw [← ENNReal.rpow_mul]
    have hexp : 1 / (Γ * ((n : ℝ) / ((n : ℝ) - 1))) * Γ = 1 / ((n : ℝ) / ((n : ℝ) - 1)) := by
      field_simp
    rw [hexp]
    congr 1
    refine lintegral_congr (fun x => ?_)
    show ‖v x‖ₑ ^ ((n : ℝ) / ((n : ℝ) - 1)) =
      ‖u x‖ₑ ^ (Γ * ((n : ℝ) / ((n : ℝ) - 1)))
    have h1 : ‖v x‖ₑ = ‖u x‖ₑ ^ Γ := by
      rw [hvdef]
      show ‖‖u x‖ ^ Γ‖ₑ = ‖u x‖ₑ ^ Γ
      rw [Real.eNorm_rpow_of_nonneg (norm_nonneg _) hΓ0.le]
      congr 1
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _), ofReal_norm]
    rw [h1, ← ENNReal.rpow_mul]
  -- 右端
  have hmeas1 : Measurable (fun x : EuclideanSpace ℝ (Fin n) => ‖u x‖ₑ ^ (Γ - 1)) :=
    (measurable_eNorm.comp hu.continuous.measurable).pow_const _
  have hmeas2 : Measurable (fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ u x‖ₑ) :=
    measurable_eNorm.comp (hu.continuous_fderiv (by simp)).measurable
  have hmeasG : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) =>
      ‖u x‖ₑ ^ (Γ - 1) * ‖fderiv ℝ u x‖ₑ) volume :=
    (hmeas1.mul hmeas2).aemeasurable
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ v x‖ₑ ≤ ENNReal.ofReal Γ * (‖u x‖ₑ ^ (Γ - 1) * ‖fderiv ℝ u x‖ₑ) := by
    intro x
    have h := eNorm_fderiv_norm_rpow_le hdiff hG1 (f := u) (x := x)
    rw [hcoe] at h
    rw [hvdef]
    calc ‖fderiv ℝ (fun x => ‖u x‖ ^ Γ) x‖ₑ
        ≤ ENNReal.ofReal Γ * ‖u x‖ₑ ^ (Γ - 1) * ‖fderiv ℝ u x‖ₑ := h
      _ = ENNReal.ofReal Γ * (‖u x‖ₑ ^ (Γ - 1) * ‖fderiv ℝ u x‖ₑ) := by ring
  have hstep1 : ∫⁻ x, ‖fderiv ℝ v x‖ₑ ≤
      ENNReal.ofReal Γ * ∫⁻ x, ‖u x‖ₑ ^ (Γ - 1) * ‖fderiv ℝ u x‖ₑ := by
    calc ∫⁻ x, ‖fderiv ℝ v x‖ₑ
        ≤ ∫⁻ x, ENNReal.ofReal Γ * (‖u x‖ₑ ^ (Γ - 1) * ‖fderiv ℝ u x‖ₑ) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal Γ * ∫⁻ x, ‖u x‖ₑ ^ (Γ - 1) * ‖fderiv ℝ u x‖ₑ :=
          lintegral_const_mul _ (hmeas1.mul hmeas2)
  -- Hölder
  have hholder : ∫⁻ x, ‖u x‖ₑ ^ (Γ - 1) * ‖fderiv ℝ u x‖ₑ
      ≤ (∫⁻ x, ‖u x‖ₑ ^ ((Γ - 1) * ((n : ℝ) / ((n : ℝ) - 1)))) ^
          (1 / ((n : ℝ) / ((n : ℝ) - 1))) *
        (∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
    have hconj : Real.HolderConjugate ((n : ℝ) / ((n : ℝ) - 1)) (n : ℝ) :=
      (Real.HolderConjugate.conjExponent hn1).symm
    have hmain := ENNReal.lintegral_mul_le_Lp_mul_Lq
      (volume : Measure (EuclideanSpace ℝ (Fin n))) hconj hmeas1.aemeasurable hmeas2.aemeasurable
    refine le_trans hmain (le_of_eq ?_)
    congr 2
    refine lintegral_congr (fun x => ?_)
    rw [← ENNReal.rpow_mul]
  -- 与 `eLpNorm` 对齐
  have hA1eq : eLpNorm u (ENNReal.ofReal ((Γ - 1) * ((n : ℝ) / ((n : ℝ) - 1)))) volume ^
        (Γ - 1) =
      (∫⁻ x, ‖u x‖ₑ ^ ((Γ - 1) * ((n : ℝ) / ((n : ℝ) - 1)))) ^
        (1 / ((n : ℝ) / ((n : ℝ) - 1))) := by
    have hpos : 0 < (Γ - 1) * ((n : ℝ) / ((n : ℝ) - 1)) := mul_pos hΓm0 hN'pos
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hpos)
      ENNReal.ofReal_ne_top hu.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hpos.le]
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  have hB1eq : eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal n) volume =
      (∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
    rw [show sobolevIneq.gradNorm u = (fun x => ‖fderiv ℝ u x‖) from rfl]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hnpos)
      ENNReal.ofReal_ne_top (hu.continuous_fderiv (by simp)).norm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hnpos.le]
    congr 1
    refine lintegral_congr (fun x => ?_)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _), ofReal_norm]
  have hgag' : eLpNorm v (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1))) volume ≤
      ∫⁻ x, ‖fderiv ℝ v x‖ₑ := by
    refine le_trans hgag (le_of_eq ?_)
    rw [eLpNorm_one_eq_lintegral_eNorm (μ := volume)
      (f := fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ v x‖)
      (continuous_norm.comp (contDiff_one_iff_fderiv.mp hv_cont).2).aestronglyMeasurable]
    refine lintegral_congr (fun x => ?_)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _), ofReal_norm]
  rw [← hLHS]
  calc eLpNorm v (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1))) volume
      ≤ ∫⁻ x, ‖fderiv ℝ v x‖ₑ := hgag'
    _ ≤ ENNReal.ofReal Γ * ∫⁻ x, ‖u x‖ₑ ^ (Γ - 1) * ‖fderiv ℝ u x‖ₑ := hstep1
    _ ≤ ENNReal.ofReal Γ *
          ((∫⁻ x, ‖u x‖ₑ ^ ((Γ - 1) * ((n : ℝ) / ((n : ℝ) - 1)))) ^
            (1 / ((n : ℝ) / ((n : ℝ) - 1))) *
          (∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (n : ℝ)) ^ (1 / (n : ℝ))) := mul_le_mul' le_rfl hholder
    _ = ENNReal.ofReal Γ *
          eLpNorm u (ENNReal.ofReal ((Γ - 1) * ((n : ℝ) / ((n : ℝ) - 1)))) volume ^
            (Γ - 1) *
          eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal n) volume := by
        rw [hA1eq, hB1eq, mul_assoc]

/-- **`p = n` 情形的 Sobolev 嵌入**（`corollary:Sobolev嵌入Lqq大于n`）。

设 `n ≥ 2`、`q ≥ n`。则存在只依赖 `n` 与 `q` 的常数 `C`，使对一切
`u ∈ C_c^∞(ℝⁿ)` 有 `‖u‖_{L^q(ℝⁿ)} ≤ C (‖u‖_{L^n(ℝⁿ)} + ‖Du‖_{L^n(ℝⁿ)})`。

证明路线（**不需要 Moser 迭代**）：
1. `sobolevIneq.gagliardo_step` 对 `v = ‖u‖^Γ` 用 `p = 1` 的 Gagliardo 不等式；
2. 取 `Γ = n` 得 `‖u‖_{L^{n+N'}}^{n} ≤ n ‖u‖_{L^n}^{n-1} ‖Du‖_{L^n}`，即
   `‖u‖_{L^{n+N'}} ≤ 4n (‖u‖_{L^n} + ‖Du‖_{L^n})`（`N' = n/(n-1)`）；
3. `[n, n+N']` 内用对数凸插值 `sobolevIneq.eLpNorm_rpow_interp`
   （插值 `L^n` 与 `L^{n+N'}`）；
4. `q > n+N'` 时沿步长 `N'` 逐段外推，常数按 `(n+j+1)` 累积。 -/
theorem sobolevIneq.sobolev_embedding_ln {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : (n : ℝ) ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) u → HasCompactSupport u →
        eLpNorm u (ENNReal.ofReal q) volume ≤
          ENNReal.ofReal C *
            (eLpNorm u (ENNReal.ofReal n) volume +
              eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal n) volume) := by
  classical
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set N : ℝ := (n : ℝ) / ((n : ℝ) - 1) with hNdef
  have hNpos : 0 < N := by rw [hNdef]; exact div_pos hnpos hnd
  have hNne : N ≠ 0 := hNpos.ne'
  have hNmul : ((n : ℝ) - 1) * N = (n : ℝ) := by rw [hNdef]; field_simp
  have hNdiv : (n : ℝ) / N = (n : ℝ) - 1 := by rw [hNdef]; field_simp
  have hN1 : (1 : ℝ) < N := by rw [hNdef, one_lt_div hnd]; linarith
  -- 常数序列 `kR j = 4n (n+1)(n+2)⋯(n+j)`
  set kR : ℕ → ℝ := fun j => 4 * (n : ℝ) * ∏ i ∈ Finset.range j, ((n : ℝ) + (i : ℝ) + 1)
    with hkRdef
  have hkR0 : kR 0 = 4 * (n : ℝ) := by
    rw [hkRdef]
    simp
  have hkRsucc : ∀ j : ℕ, kR (j + 1) = kR j * ((n : ℝ) + (j : ℝ) + 1) := by
    intro j
    simp only [hkRdef]
    rw [Finset.prod_range_succ]
    push_cast
    ring
  have hkR1 : ∀ j : ℕ, 1 ≤ kR j := by
    intro j
    have hbase4 : (1 : ℝ) ≤ 4 * (n : ℝ) := by linarith
    have h4nn : (0 : ℝ) ≤ 4 * (n : ℝ) := by linarith
    have hP : (1 : ℝ) ≤ ∏ i ∈ Finset.range j, ((n : ℝ) + (i : ℝ) + 1) := by
      induction j with
      | zero => simp
      | succ k ih =>
          rw [Finset.prod_range_succ]
          have hk1 : (1 : ℝ) ≤ (n : ℝ) + (k : ℝ) + 1 := by
            have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            linarith
          have hPk : (0 : ℝ) ≤ ∏ i ∈ Finset.range k, ((n : ℝ) + (i : ℝ) + 1) := by
            positivity
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ (∏ i ∈ Finset.range k, ((n : ℝ) + (i : ℝ) + 1)) *
                  ((n : ℝ) + (k : ℝ) + 1) := mul_le_mul ih hk1 zero_le_one hPk
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ 4 * (n : ℝ) * ∏ i ∈ Finset.range j, ((n : ℝ) + (i : ℝ) + 1) :=
          mul_le_mul hbase4 hP zero_le_one h4nn
  have hkRnn : ∀ j : ℕ, 0 ≤ kR j := fun j => le_trans zero_le_one (hkR1 j)
  -- 目标指数 `q` 所在的窗口
  set j0 : ℕ := Nat.floor ((q - (n : ℝ)) / N) with hj0def
  have hj0a : (n : ℝ) + (j0 : ℝ) * N ≤ q := by
    have h1 : (j0 : ℝ) ≤ (q - (n : ℝ)) / N := Nat.floor_le (by positivity)
    have h2 : (j0 : ℝ) * N ≤ q - (n : ℝ) := by
      have h3 : (j0 : ℝ) * N ≤ ((q - (n : ℝ)) / N) * N :=
        mul_le_mul_of_nonneg_right h1 hNpos.le
      rwa [div_mul_cancel₀ _ hNne] at h3
    linarith
  have hj0b : q ≤ (n : ℝ) + ((j0 : ℝ) + 1) * N := by
    have h1 : (q - (n : ℝ)) / N < (j0 : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : ((q - (n : ℝ)) / N) * N < ((j0 : ℝ) + 1) * N :=
      mul_lt_mul_of_pos_right h1 hNpos
    rw [div_mul_cancel₀ _ hNne] at h3
    linarith
  refine ⟨kR j0, hkRnn j0, ?_⟩
  intro u hu hc
  have huAESM : AEStronglyMeasurable u volume := hu.continuous.aestronglyMeasurable
  set M : ℝ≥0∞ := eLpNorm u (ENNReal.ofReal n) volume +
    eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal n) volume with hMdef
  have hAn_le : eLpNorm u (ENNReal.ofReal n) volume ≤ M := by
    rw [hMdef]
    calc eLpNorm u (ENNReal.ofReal n) volume
        = eLpNorm u (ENNReal.ofReal n) volume + 0 := (add_zero _).symm
      _ ≤ eLpNorm u (ENNReal.ofReal n) volume +
            eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal n) volume := by
          gcongr
          positivity
  have hBn_le : eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal n) volume ≤ M := by
    rw [hMdef]
    calc eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal n) volume
        = 0 + eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal n) volume := (zero_add _).symm
      _ ≤ eLpNorm u (ENNReal.ofReal n) volume +
            eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal n) volume := by
          gcongr
          positivity
  have hMle : ∀ j : ℕ, M ≤ ENNReal.ofReal (kR j) * M := by
    intro j
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (kR j) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hkR1 j)
    calc M = 1 * M := (one_mul M).symm
      _ ≤ ENNReal.ofReal (kR j) * M := by gcongr
  -- ### 基础估计：`q = n * N = n + N`
  have hbase : eLpNorm u (ENNReal.ofReal ((n : ℝ) * N)) volume ≤
      ENNReal.ofReal (4 * (n : ℝ)) * M := by
    have hstep := sobolevIneq.gagliardo_step (n := n) hn hu hc (Γ := (n : ℝ)) hn1
    rw [← hNdef, hNmul] at hstep
    have hAnb : eLpNorm u (ENNReal.ofReal n) volume ^ ((n : ℝ) - 1) *
        eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal n) volume ≤ M ^ (n : ℝ) := by
      have h1 : eLpNorm u (ENNReal.ofReal n) volume ^ ((n : ℝ) - 1) ≤ M ^ ((n : ℝ) - 1) :=
        ENNReal.rpow_le_rpow hAn_le (by linarith)
      calc eLpNorm u (ENNReal.ofReal n) volume ^ ((n : ℝ) - 1) *
            eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal n) volume
          ≤ M ^ ((n : ℝ) - 1) * M := mul_le_mul' h1 hBn_le
        _ = M ^ (n : ℝ) := by
            conv_rhs => rw [show (n : ℝ) = ((n : ℝ) - 1) + 1 by ring]
            rw [ENNReal.rpow_add_of_nonneg ((n : ℝ) - 1) 1 (by linarith) (by norm_num),
              ENNReal.rpow_one]
    have hstep2 : eLpNorm u (ENNReal.ofReal ((n : ℝ) * N)) volume ^ (n : ℝ) ≤
        ENNReal.ofReal (n : ℝ) * M ^ (n : ℝ) := by
      calc eLpNorm u (ENNReal.ofReal ((n : ℝ) * N)) volume ^ (n : ℝ)
          ≤ (ENNReal.ofReal (n : ℝ) *
                eLpNorm u (ENNReal.ofReal n) volume ^ ((n : ℝ) - 1)) *
              eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal n) volume := hstep
        _ = ENNReal.ofReal (n : ℝ) *
              (eLpNorm u (ENNReal.ofReal n) volume ^ ((n : ℝ) - 1) *
                eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal n) volume) := by ring
        _ ≤ ENNReal.ofReal (n : ℝ) * M ^ (n : ℝ) := mul_le_mul' le_rfl hAnb
    have hexp : eLpNorm u (ENNReal.ofReal ((n : ℝ) * N)) volume =
        (eLpNorm u (ENNReal.ofReal ((n : ℝ) * N)) volume ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
      rw [← ENNReal.rpow_mul, mul_one_div, div_self (by positivity : (n : ℝ) ≠ 0),
        ENNReal.rpow_one]
    rw [hexp]
    have h1n : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    refine le_trans (ENNReal.rpow_le_rpow hstep2 h1n) ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ h1n]
    have hMroot : (M ^ (n : ℝ)) ^ (1 / (n : ℝ)) = M := by
      rw [← ENNReal.rpow_mul, mul_one_div, div_self (by positivity : (n : ℝ) ≠ 0),
        ENNReal.rpow_one]
    rw [hMroot]
    have hnb : (ENNReal.ofReal (n : ℝ)) ^ (1 / (n : ℝ)) ≤ ENNReal.ofReal (4 * (n : ℝ)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (le_of_lt hnpos) h1n]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_)
        (ENNReal.ofReal_le_ofReal (by linarith : (n : ℝ) ≤ 4 * (n : ℝ)))
      exact Real.rpow_le_self_of_one_le (le_of_lt hn1) (by rw [div_le_one hnpos]; linarith)
    exact mul_le_mul' hnb le_rfl
  -- ### 分段归纳
  have key : ∀ j : ℕ, ∀ r : ℝ, (n : ℝ) + (j : ℝ) * N ≤ r →
      r ≤ (n : ℝ) + ((j : ℝ) + 1) * N →
      eLpNorm u (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (kR j) * M := by
    intro j
    induction j with
    | zero =>
        intro r hr1 hr2
        push_cast at hr1 hr2
        simp only [zero_mul, add_zero, zero_add, one_mul] at hr1 hr2
        rw [hkR0]
        have hq0 : (0 : ℝ) < (n : ℝ) * N := by positivity
        rcases eq_or_lt_of_le hr1 with hrn | hrn
        · rw [← hrn]
          refine le_trans hAn_le ?_
          calc M = 1 * M := (one_mul M).symm
            _ ≤ ENNReal.ofReal (4 * (n : ℝ)) * M := by
                gcongr
                rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (by linarith)
        · have hrpos : 0 < r := by linarith
          have hrq0 : r ≤ (n : ℝ) * N := by
            have h : (n : ℝ) + N = (n : ℝ) * N := by
              have h2 : ((n : ℝ) - 1) * N = (n : ℝ) := hNmul
              linear_combination (norm := ring_nf) -h2
            linarith
          set θ : ℝ := (1 / (n : ℝ) - 1 / r) / (1 / (n : ℝ) - 1 / ((n : ℝ) * N)) with hθdef
          have hden : 0 < 1 / (n : ℝ) - 1 / ((n : ℝ) * N) := by
            have hlt : (n : ℝ) < (n : ℝ) * N := by
              simpa using mul_lt_mul_of_pos_left hN1 hnpos
            have h1 : 1 / ((n : ℝ) * N) < 1 / (n : ℝ) :=
              one_div_lt_one_div_of_lt hnpos hlt
            linarith
          have hθ0 : 0 ≤ θ := by
            rw [hθdef]
            exact div_nonneg
              (sub_nonneg.mpr (one_div_le_one_div_of_le hnpos (le_of_lt hrn))) hden.le
          have hθ1 : θ ≤ 1 := by
            rw [hθdef, div_le_one hden]
            have h1 : 1 / ((n : ℝ) * N) ≤ 1 / r :=
              one_div_le_one_div_of_le hrpos hrq0
            linarith
          have hidx : 1 / r = (1 - θ) / (n : ℝ) + θ / ((n : ℝ) * N) := by
            rw [hθdef]
            field_simp
            ring
          have hint := sobolevIneq.eLpNorm_rpow_interp (μ := volume) huAESM
            (a := (n : ℝ)) (b := (n : ℝ) * N) (q := r) (θ := θ) hnpos hq0 hrpos hθ0 hθ1 hidx
          refine hint.trans ?_
          have h1θ : (0 : ℝ) ≤ 1 - θ := by linarith
          have hMθ : M ^ (1 - θ) * M ^ θ = M := by
            rw [← ENNReal.rpow_add_of_nonneg (1 - θ) θ h1θ hθ0,
              show (1 - θ) + θ = 1 by ring, ENNReal.rpow_one]
          have h4 : ENNReal.ofReal (4 * (n : ℝ)) ^ θ ≤ ENNReal.ofReal (4 * (n : ℝ)) := by
            have hx : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (4 * (n : ℝ)) := by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (by linarith)
            calc ENNReal.ofReal (4 * (n : ℝ)) ^ θ ≤ ENNReal.ofReal (4 * (n : ℝ)) ^ (1 : ℝ) :=
                  ENNReal.rpow_le_rpow_of_exponent_le hx hθ1
              _ = ENNReal.ofReal (4 * (n : ℝ)) := ENNReal.rpow_one _
          calc eLpNorm u (ENNReal.ofReal n) volume ^ (1 - θ) *
                eLpNorm u (ENNReal.ofReal ((n : ℝ) * N)) volume ^ θ
              ≤ M ^ (1 - θ) * (ENNReal.ofReal (4 * (n : ℝ)) * M) ^ θ := by gcongr
            _ = ENNReal.ofReal (4 * (n : ℝ)) ^ θ * (M ^ (1 - θ) * M ^ θ) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0]; ring
            _ = ENNReal.ofReal (4 * (n : ℝ)) ^ θ * M := by rw [hMθ]
            _ ≤ ENNReal.ofReal (4 * (n : ℝ)) * M := mul_le_mul' h4 le_rfl
    | succ j ih =>
        intro r hr1 hr2
        push_cast at hr1 hr2
        have hrpos : 0 < r := by
          have h2 : (0 : ℝ) ≤ (j : ℝ) * N := by positivity
          linarith
        set Γ : ℝ := r / N with hΓdef
        have hΓgt : 1 < Γ := by
          rw [hΓdef]
          have h3 : ((n : ℝ) + ((j : ℝ) + 1) * N) / N ≤ r / N :=
            div_le_div_of_nonneg_right hr1 hNpos.le
          have h5 : ((n : ℝ) + ((j : ℝ) + 1) * N) / N = (n : ℝ) / N + ((j : ℝ) + 1) := by
            field_simp
          rw [h5, hNdiv] at h3
          have h4 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith
        have hΓm : 0 ≤ Γ - 1 := by linarith
        have hΓN : Γ * N = r := by rw [hΓdef]; exact div_mul_cancel₀ r hNne
        have hΓmN : (Γ - 1) * N = r - N := by
          rw [hΓdef, sub_mul, one_mul, div_mul_cancel₀ r hNne]
        have hΓle : Γ ≤ (n : ℝ) + (j : ℝ) + 1 := by
          rw [hΓdef]
          have h3 : r / N ≤ ((n : ℝ) + ((j : ℝ) + 1 + 1) * N) / N :=
            div_le_div_of_nonneg_right hr2 hNpos.le
          have h5 : ((n : ℝ) + ((j : ℝ) + 1 + 1) * N) / N =
              (n : ℝ) / N + ((j : ℝ) + 1 + 1) := by field_simp
          rw [h5, hNdiv] at h3
          linarith
        have hstep := sobolevIneq.gagliardo_step (n := n) hn hu hc (Γ := Γ) hΓgt
        rw [← hNdef, hΓN, hΓmN] at hstep
        have hih : eLpNorm u (ENNReal.ofReal (r - N)) volume ≤ ENNReal.ofReal (kR j) * M := by
          refine ih (r - N) ?_ ?_
          · have h := hr1
            ring_nf at h
            linarith
          · have h := hr2
            ring_nf at h
            linarith
        have hBn' : eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal n) volume ≤
            ENNReal.ofReal (kR j) * M := le_trans hBn_le (hMle j)
        have hprod : eLpNorm u (ENNReal.ofReal (r - N)) volume ^ (Γ - 1) *
            eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal n) volume ≤
            (ENNReal.ofReal (kR j) * M) ^ (Γ - 1) *
              (ENNReal.ofReal (kR j) * M) :=
          mul_le_mul' (ENNReal.rpow_le_rpow hih hΓm) hBn'
        have hcollapse : (ENNReal.ofReal (kR j) * M) ^ (Γ - 1) *
            (ENNReal.ofReal (kR j) * M) = (ENNReal.ofReal (kR j) * M) ^ Γ := by
          conv_rhs => rw [show Γ = (Γ - 1) + 1 by ring]
          rw [ENNReal.rpow_add_of_nonneg (Γ - 1) 1 hΓm (by norm_num), ENNReal.rpow_one]
        have hstepA : eLpNorm u (ENNReal.ofReal r) volume ^ Γ ≤
            ENNReal.ofReal Γ * (ENNReal.ofReal (kR j) * M) ^ Γ := by
          calc eLpNorm u (ENNReal.ofReal r) volume ^ Γ
              ≤ ENNReal.ofReal Γ * eLpNorm u (ENNReal.ofReal (r - N)) volume ^ (Γ - 1) *
                  eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal n) volume := hstep
            _ = ENNReal.ofReal Γ * (eLpNorm u (ENNReal.ofReal (r - N)) volume ^ (Γ - 1) *
                  eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal n) volume) := by ring
            _ ≤ ENNReal.ofReal Γ * ((ENNReal.ofReal (kR j) * M) ^ (Γ - 1) *
                  (ENNReal.ofReal (kR j) * M)) := mul_le_mul' le_rfl hprod
            _ = ENNReal.ofReal Γ * (ENNReal.ofReal (kR j) * M) ^ Γ := by rw [hcollapse]
        have hexp : eLpNorm u (ENNReal.ofReal r) volume =
            (eLpNorm u (ENNReal.ofReal r) volume ^ Γ) ^ (1 / Γ) := by
          rw [← ENNReal.rpow_mul, mul_one_div, div_self (by positivity : Γ ≠ 0), ENNReal.rpow_one]
        rw [hexp]
        have h1G : (0 : ℝ) ≤ 1 / Γ := by positivity
        refine le_trans (ENNReal.rpow_le_rpow hstepA h1G) ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1G]
        have hGroot : ((ENNReal.ofReal (kR j) * M) ^ Γ) ^ (1 / Γ) =
            ENNReal.ofReal (kR j) * M := by
          rw [← ENNReal.rpow_mul, mul_one_div, div_self (by positivity : Γ ≠ 0), ENNReal.rpow_one]
        rw [hGroot]
        have hG1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Γ := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (le_of_lt hΓgt)
        have hGpow : ENNReal.ofReal Γ ^ (1 / Γ) ≤ ENNReal.ofReal Γ := by
          calc ENNReal.ofReal Γ ^ (1 / Γ) ≤ ENNReal.ofReal Γ ^ (1 : ℝ) :=
                ENNReal.rpow_le_rpow_of_exponent_le hG1
                  (by rw [div_le_one (by positivity : (0 : ℝ) < Γ)]; linarith)
            _ = ENNReal.ofReal Γ := ENNReal.rpow_one _
        calc ENNReal.ofReal Γ ^ (1 / Γ) * (ENNReal.ofReal (kR j) * M)
            ≤ ENNReal.ofReal Γ * (ENNReal.ofReal (kR j) * M) := mul_le_mul' hGpow le_rfl
          _ = ENNReal.ofReal (Γ * kR j) * M := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt (lt_trans zero_lt_one hΓgt))]
          _ ≤ ENNReal.ofReal (((n : ℝ) + (j : ℝ) + 1) * kR j) * M := by
              apply mul_le_mul'
              · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hΓle (hkRnn j))
              · exact le_rfl
          _ = ENNReal.ofReal (kR (j + 1)) * M := by
              rw [hkRsucc j]
              congr 1
              ring
  exact key j0 q hj0a hj0b



/-! ### 预备引理：`L^p` 与弱梯度的比较、Fatou 型极限、支撑转移

以下引理是 `w1p0_estimate`（以及后续 Sobolev 型估计）的通用砖块：

* `sobolevIneq.liminf_le_of_eventually_le`：最终被常数界住的 `ℝ≥0∞` 序列的 `liminf` 估计；
* `sobolevIneq.norm_fderiv_le_sum_iterDeriv`：`‖fderiv u x‖ ≤ Σ_i |∂_i u (x)|`
  （基展开 + 三角不等式，常数恰为 `1`）；
* `sobolevIneq.eLpNorm_gradNorm_le_sum_iterDeriv`：其 `L^p` 版本；
* `sobolevIneq.eLpNorm_eq_restrict_of_eq_zero_off`：在 `U` 外为零的函数，
  其 `volume` 上的 `L^p` 半范数等于 `volume.restrict U` 上的；
* `sobolevIneq.eLpNorm_le_of_tendsto_ae_of_eventually_le`：**Fatou 型极限**，
  若 `f k → g` a.e. 且 `‖f k‖_{L^p}` 被收敛序列 `C k → C∞` 控制，则 `‖g‖_{L^p} ≤ C∞`；
* `sobolevIneq.tendsto_sum_fin`：有限个趋于 `0` 的 `ℝ≥0∞` 序列之和趋于 `0`。

-/

/-- 有限个趋于 `0` 的 `ℝ≥0∞` 序列之和仍趋于 `0`。 -/
theorem sobolevIneq.tendsto_sum_fin {n : ℕ} {F : Fin n → ℕ → ℝ≥0∞}
    (h : ∀ i, Filter.Tendsto (fun m => F i m) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun m => ∑ i : Fin n, F i m) Filter.atTop (𝓝 0) := by
  have key : ∀ s : Finset (Fin n),
      Filter.Tendsto (fun m => ∑ i ∈ s, F i m) Filter.atTop (𝓝 (∑ i ∈ s, (0 : ℝ≥0∞))) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
        have h1 := (h a).add ih
        simpa [Finset.sum_insert ha] using h1
  simpa using key Finset.univ

/-! ### (a) liminf of an eventually bounded ℕ-sequence in `ℝ≥0∞` -/

theorem sobolevIneq.liminf_le_of_eventually_le {a : ℕ → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∀ᶠ k in Filter.atTop, a k ≤ B) : Filter.atTop.liminf a ≤ B := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat]
  refine iSup_le (fun m => ?_)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  have hN' : a (max m N) ≤ B := hN (max m N) (le_max_right m N)
  refine (iInf_le (f := fun i => ⨅ (_ : i ≥ m), a i) (max m N)).trans ?_
  exact (iInf_le (f := fun _ : max m N ≥ m => a (max m N)) (le_max_left m N)).trans hN'

/-! ### (b) pointwise bound of the operator norm by the coordinate derivatives -/

/-- `‖fderiv u x‖ ≤ Σ_i ‖∂_i u (x)‖`（基展开 + 三角不等式，常数恰为 `1`）。 -/
theorem sobolevIneq.norm_fderiv_le_sum_iterDeriv {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ u x‖ ≤ ∑ i : Fin n, ‖iterDeriv u [i] x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => norm_nonneg _) (fun y => ?_)
  have hy : y = ∑ i, y.ofLp i • EuclideanSpace.single i 1 := by
    simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y).symm
  have hL : (fderiv ℝ u x) y
      = ∑ i, y.ofLp i • (fderiv ℝ u x) (EuclideanSpace.single i 1) := by
    conv_lhs => rw [hy]
    rw [map_sum]
    simp
  rw [hL]
  calc ‖∑ i, y.ofLp i • (fderiv ℝ u x) (EuclideanSpace.single i 1)‖
      ≤ ∑ i, ‖y.ofLp i • (fderiv ℝ u x) (EuclideanSpace.single i 1)‖ := norm_sum_le _ _
    _ = ∑ i, ‖y.ofLp i‖ * ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ := by
        simp [Real.norm_eq_abs]
    _ ≤ ∑ i, ‖y‖ * ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        gcongr
        exact PiLp.norm_apply_le y i
    _ = (∑ i, ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖) * ‖y‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = (∑ i, ‖iterDeriv u [i] x‖) * ‖y‖ := by
        have hsum : (∑ i : Fin n, ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖)
            = ∑ i, ‖iterDeriv u [i] x‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [iterDeriv_cons, iterDeriv_nil]
        rw [hsum]

/-- `‖Du‖_{L^p} ≤ Σ_i ‖∂_i u‖_{L^p}`（对光滑 `u`）。 -/
theorem sobolevIneq.eLpNorm_gradNorm_le_sum_iterDeriv
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v) :
    eLpNorm (sobolevIneq.gradNorm v) p μ ≤ ∑ i : Fin n, eLpNorm (iterDeriv v [i]) p μ := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by simp)
  have hgrad : AEStronglyMeasurable (sobolevIneq.gradNorm v) μ :=
    (continuous_norm.comp (contDiff_one_iff_fderiv.mp hv1).2).aestronglyMeasurable
  have hmono : eLpNorm (sobolevIneq.gradNorm v) p μ
      ≤ eLpNorm (fun x => ∑ i, ‖iterDeriv v [i] x‖) p μ := by
    refine eLpNorm_mono hgrad (fun x => ?_)
    have h1 : ‖sobolevIneq.gradNorm v x‖ = ‖fderiv ℝ v x‖ := by
      simp [sobolevIneq.gradNorm]
    have h2 : ‖(∑ i, ‖iterDeriv v [i] x‖ : ℝ)‖ = ∑ i, ‖iterDeriv v [i] x‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
    rw [h1, h2]
    exact sobolevIneq.norm_fderiv_le_sum_iterDeriv x
  calc eLpNorm (sobolevIneq.gradNorm v) p μ
      ≤ eLpNorm (fun x => ∑ i, ‖iterDeriv v [i] x‖) p μ := hmono
    _ = eLpNorm (∑ i : Fin n, fun x => ‖iterDeriv v [i] x‖) p μ := by
        congr 1
        funext x
        rw [Finset.sum_apply]
    _ ≤ ∑ i : Fin n, eLpNorm (fun x => ‖iterDeriv v [i] x‖) p μ :=
        eLpNorm_sum_le (s := Finset.univ) hp
    _ = ∑ i : Fin n, eLpNorm (iterDeriv v [i]) p μ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact eLpNorm_norm _ ((contDiff_iterDeriv hv [i]).continuous.aestronglyMeasurable)

/-! ### (c) `L^p` norm on `volume` vs on `volume.restrict U` for functions vanishing off `U` -/

theorem sobolevIneq.eLpNorm_eq_restrict_of_eq_zero_off
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) (hf : ∀ x, x ∉ U → f x = 0) (p : ℝ≥0∞) :
    eLpNorm f p volume = eLpNorm f p (volume.restrict U) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet (f := f)]
  refine (eLpNorm_congr_ae (Filter.EventuallyEq.of_eq ?_)).symm
  funext x
  by_cases hx : x ∈ U
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx, hf x hx]

/-! ### (d) Fatou-type limit bound for `eLpNorm` -/

theorem sobolevIneq.eLpNorm_le_of_tendsto_ae_of_eventually_le
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ} (hp : 0 < p)
    {C : ℕ → ℝ≥0∞} {Clim : ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) (hg : AEStronglyMeasurable g μ)
    (hae : ∀ᵐ x ∂μ, Filter.Tendsto (fun k => f k x) Filter.atTop (𝓝 (g x)))
    (hb : ∀ᶠ k in Filter.atTop, eLpNorm (f k) (ENNReal.ofReal p) μ ≤ C k)
    (hC : Filter.Tendsto C Filter.atTop (𝓝 Clim)) :
    eLpNorm g (ENNReal.ofReal p) μ ≤ Clim := by
  rcases eq_or_ne Clim ⊤ with htop | htop
  · rw [htop]; exact le_top
  have hb' : ∀ᶠ k in Filter.atTop, ∫⁻ x, ‖f k x‖ₑ ^ p ∂μ ≤ C k ^ p := by
    filter_upwards [hb] with k hk
    have hfin : eLpNorm (f k) (ENNReal.ofReal p) μ
        = (∫⁻ x, ‖f k x‖ₑ ^ p ∂μ) ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
        ENNReal.ofReal_ne_top (hf k).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
    have hle : (∫⁻ x, ‖f k x‖ₑ ^ p ∂μ) ^ (1 / p) ≤ C k := by rw [← hfin]; exact hk
    have h1 : ((∫⁻ x, ‖f k x‖ₑ ^ p ∂μ) ^ (1 / p)) ^ p = ∫⁻ x, ‖f k x‖ₑ ^ p ∂μ := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    calc ∫⁻ x, ‖f k x‖ₑ ^ p ∂μ
        = ((∫⁻ x, ‖f k x‖ₑ ^ p ∂μ) ^ (1 / p)) ^ p := h1.symm
      _ ≤ C k ^ p := ENNReal.rpow_le_rpow hle hp.le
  have hlimC : Filter.Tendsto (fun k => C k ^ p) Filter.atTop (𝓝 (Clim ^ p)) :=
    (ENNReal.continuous_rpow_const (y := p)).tendsto Clim |>.comp hC
  have hliminf : Filter.atTop.liminf (fun k => ∫⁻ x, ‖f k x‖ₑ ^ p ∂μ) ≤ Clim ^ p := by
    have h1 := Filter.liminf_le_liminf (f := Filter.atTop)
      (u := fun k => C k ^ p) (v := fun k => ∫⁻ x, ‖f k x‖ₑ ^ p ∂μ) hb'
    rwa [hlimC.liminf_eq] at h1
  have hfat := lintegral_liminf_le' (μ := μ) (u := Filter.atTop)
    (f := fun k x => ‖f k x‖ₑ ^ p)
    (fun k => ((hf k).eNorm).pow_const p |>.aemeasurable)
  have hlim : ∀ᵐ x ∂μ, Filter.liminf (fun k => ‖f k x‖ₑ ^ p) Filter.atTop = ‖g x‖ₑ ^ p := by
    filter_upwards [hae] with x hx
    have h1 : Filter.Tendsto (fun k => ‖f k x‖ₑ) Filter.atTop (𝓝 ‖g x‖ₑ) :=
      (continuous_eNorm.tendsto (g x)).comp hx
    have h2 : Filter.Tendsto (fun k => ‖f k x‖ₑ ^ p) Filter.atTop (𝓝 (‖g x‖ₑ ^ p)) := by
      have hcont : Continuous fun y : ℝ≥0∞ => y ^ p := ENNReal.continuous_rpow_const (y := p)
      exact (hcont.tendsto (‖g x‖ₑ)).comp h1
    exact h2.liminf_eq
  have hInt : ∫⁻ x, ‖g x‖ₑ ^ p ∂μ ≤ Clim ^ p := by
    rw [← lintegral_congr_ae hlim]
    exact le_trans hfat hliminf
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal hp.le]
  calc (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ^ (1 / p) ≤ (Clim ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hInt (by positivity)
    _ = Clim := by
        rw [← ENNReal.rpow_mul, mul_one_div, div_self hp.ne', ENNReal.rpow_one]

theorem ae_eq_restrict_of_forall_mem {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {U : Set α} {f g : α → ℝ} (hf : AEStronglyMeasurable f (μ.restrict U))
    (hg : AEStronglyMeasurable g (μ.restrict U))
    (h : ∀ x ∈ U, f x = g x) : f =ᵐ[μ.restrict U] g := by
  change ∀ᵐ x ∂(μ.restrict U), f x = g x
  rw [MeasureTheory.ae_iff]
  have hnull : NullMeasurableSet {x | ¬ f x = g x} (μ.restrict U) :=
    (hf.nullMeasurableSet_eq_fun hg).compl
  rw [MeasureTheory.Measure.restrict_apply₀ hnull]
  have hdisj : {x | ¬ f x = g x} ∩ U = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hxU⟩
    exact hx (h x hxU)
  rw [hdisj, measure_empty]

/-- 有限个趋于 `0` 的 `ℝ≥0∞` 族之和仍趋于 `0`（任意滤子）。 -/
theorem tendsto_sum_fin' {ι : Type*} {l : Filter ι} {m : ℕ} {F : Fin m → ι → ℝ≥0∞}
    (h : ∀ i, Filter.Tendsto (F i) l (𝓝 0)) :
    Filter.Tendsto (fun t => ∑ i, F i t) l (𝓝 0) := by
  have key : ∀ s : Finset (Fin m),
      Filter.Tendsto (fun t => ∑ i ∈ s, F i t) l (𝓝 (∑ i ∈ s, (0 : ℝ≥0∞))) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using tendsto_const_nhds
    | insert a s ha ih => simpa [Finset.sum_insert ha] using (h a).add ih
  simpa using key Finset.univ

/-- `W^{k,p}` 的任一弱导数代表的 `L^p` 半范数不超过 `wkpENorm`。 -/
theorem wkpENorm_ge_choose {n : ℕ} {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemWkpOn p k Ω u) (is : MultiIndex n) (his : is.length ≤ k) :
    eLpNorm (Classical.choose (h is his)) p (volume.restrict Ω) ≤ wkpENorm p k Ω u h := by
  rw [wkpENorm]
  have hmem : (⟨is, mem_listsUpTo.mpr his⟩ : {l // l ∈ listsUpTo (n := n) k})
      ∈ (listsUpTo (n := n) k).attach := by simp
  have hsingle := Finset.single_le_sum
    (f := fun (x : {l // l ∈ listsUpTo (n := n) k}) =>
      eLpNorm (Classical.choose (h x.1 (mem_listsUpTo.mp x.2))) p (volume.restrict Ω))
    (fun x _ => zero_le) hmem
  refine le_trans (le_of_eq ?_) hsingle
  exact congrArg (fun hh => eLpNorm (Classical.choose (h is hh)) p (volume.restrict Ω))
    (Subsingleton.elim his (mem_listsUpTo.mp (mem_listsUpTo.mpr his)))

/-- **`W^{1,p}` 的估计，`1 ≤ p < n`**（`theorem:ch05-W1p估计`）。

设 `U ⊆ ℝⁿ` 有界开、`∂U` 为 `C^1`（此处以 `sobolevIneq.HasExtension` 携带），
`1 ≤ p < n`，`u ∈ W^{1,p}(U)`。则 `u ∈ L^{p*}(U)` 且

`‖u‖_{L^{p*}(U)} ≤ C ‖u‖_{W^{1,p}(U)}`，

`C` 只依赖 `p`、`n` 与 `U`。

证明（**本轮已补全**）：

1. 由 `hU` 取拓张 `u' ∈ W^{1,p}(ℝⁿ)`，`u' = u` 于 `U`、`u'` 具紧支撑，
   且 `wkpENorm p 1 univ u' ≤ C₁ · wkpENorm p 1 U u`；
2. 对 `u'` 作**全局**磨光 `u'^ε`（`Approximation.lean` 的
   `approx_iterDeriv_mollify`：`D_i u'^ε = (D_i u')^ε`），对 `u'^ε` 用
   `gns.gns_shadow` 得 `‖u'^ε‖_{L^{p*}} ≤ γ Σ_i ‖(D_i u')^ε‖_{L^p}`；
3. 用 `mollify_tendsto_Lp'`（`LpTools.lean`）得 `(D_i u')^ε → D_i u'` 于 `L^p`，
   取 a.e. 收敛子列后用 Fatou 型引理
   `sobolevIneq.eLpNorm_le_of_tendsto_ae_of_eventually_le` 得
   `‖u'‖_{L^{p*}(ℝⁿ)} ≤ γ Σ_i ‖D_i u'‖_{L^p}`；
4. `Σ_i ‖D_i u'‖_{L^p} ≤ wkpENorm p 1 univ u'`（`wkpENorm_ge_choose`，差一个因子
   `n`，吸收进常数），再用 `hU` 的范数不等式回到 `U`；
5. `‖u‖_{L^{p*}(U)} = ‖u'‖_{L^{p*}(U)} ≤ ‖u'‖_{L^{p*}(ℝⁿ)}`（`ae_eq_restrict_of_forall_mem`，
   不需要 `U` 可测：用 `Measure.restrict_apply₀` + `NullMeasurableSet`）。

**注**：函数常数为 `C = γ · n · C₁`，其中 `γ = p(n-1)/(n-p)` 是 GNS 常数。 -/
theorem sobolevIneq.w1p_estimate {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : sobolevIneq.HasExtension (ENNReal.ofReal p) 1 U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : MemWkpOn (ENNReal.ofReal p) 1 U u),
      MemLp u (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) (volume.restrict U) ∧
      eLpNorm u (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) (volume.restrict U) ≤
        ENNReal.ofReal C * wkpENorm (ENNReal.ofReal p) 1 U u hu := by
  obtain ⟨C₁, hC₁, hext⟩ := hU
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  have hpe1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hpe0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hpetop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hd1 : 1 < sobolevIneq.conjugateExponent n p := sobolevIneq.conjugateExponent_gt_one hp hpn
  have hd0 : (0 : ℝ) < sobolevIneq.conjugateExponent n p := lt_trans zero_lt_one hd1
  have hγ : 0 ≤ p * ((n : ℝ) - 1) / ((n : ℝ) - p) := sobolevIneq.gnsConstant_nonneg hp hpn
  refine ⟨(p * ((n : ℝ) - 1) / ((n : ℝ) - p)) * (n : ℝ) * C₁,
    mul_nonneg (mul_nonneg hγ (Nat.cast_nonneg n)) hC₁, ?_⟩
  intro u hu
  obtain ⟨u', hu'wkp, hagree, hcs, hbound⟩ := hext u hu
  have hmem_u' : MemLp u' (ENNReal.ofReal p) volume := by
    obtain ⟨g, hg, hgm⟩ := hu'wkp [] (by simp)
    rw [show g = u' from hg] at hgm
    simpa using hgm
  have hLI : LocallyIntegrable u' volume := hmem_u'.locallyIntegrable hpe1
  set G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i => Classical.choose (hu'wkp [i] (by simp)) with hGdef
  have hGeq : ∀ i, G i = Classical.choose (hu'wkp [i] (by simp)) := fun i => by rw [hGdef]
  have hGspec : ∀ i, HasWeakDerivMulti u' [i] (G i) := fun i =>
    (Classical.choose_spec (hu'wkp [i] (by simp))).1
  have hGmem : ∀ i, MemLp (G i) (ENNReal.ofReal p) volume := fun i => by
    have h := (Classical.choose_spec (hu'wkp [i] (by simp))).2
    rw [hGeq i]
    simpa using h
  have hB : (∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume) ≤
      (n : ℝ≥0∞) * wkpENorm (ENNReal.ofReal p) 1 Set.univ u' hu'wkp := by
    have hterm : ∀ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume ≤
        wkpENorm (ENNReal.ofReal p) 1 Set.univ u' hu'wkp := by
      intro i
      rw [hGeq i]
      simpa using wkpENorm_ge_choose hu'wkp [i] (by simp)
    calc (∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume)
        ≤ ∑ _i : Fin n, wkpENorm (ENNReal.ofReal p) 1 Set.univ u' hu'wkp :=
          Finset.sum_le_sum (fun i _ => hterm i)
      _ = (n : ℝ≥0∞) * wkpENorm (ENNReal.ofReal p) 1 Set.univ u' hu'wkp := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hB₂ : (∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume) ≤
      (n : ℝ≥0∞) * (ENNReal.ofReal C₁ * wkpENorm (ENNReal.ofReal p) 1 U u hu) :=
    hB.trans (mul_le_mul' le_rfl (hbound hu'wkp))
  set A : ℝ → ℝ≥0∞ := fun ε =>
    ∑ i : Fin n, eLpNorm (fun x => lpToolsMollify (n := n) ε (G i) x - G i x)
      (ENNReal.ofReal p) volume with hAdef
  have hstep : ∀ (ε : ℝ) (hε : 0 < ε),
      eLpNorm (fun x => lpToolsMollify (n := n) ε u' x)
        (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) volume ≤
      ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
        (A ε + ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume) := by
    intro ε hε
    rw [lpToolsMollify_of_pos hε]
    have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (mollify (n := n) ε hε u') := mollify_contDiff hLI ε hε
    have hcsc : HasCompactSupport (mollify (n := n) ε hε u') :=
      mollify_hasCompactSupport hcs ε hε
    have hgns := gns.gns_shadow hp hpn (mollify (n := n) ε hε u') hcd hcsc
    have hgrad := sobolevIneq.eLpNorm_gradNorm_le_sum_iterDeriv
      (μ := volume) (p := ENNReal.ofReal p) hpe1 hcd
    have hsplit : ∀ i : Fin n,
        eLpNorm (iterDeriv (mollify (n := n) ε hε u') [i]) (ENNReal.ofReal p) volume ≤
          eLpNorm (fun x => lpToolsMollify (n := n) ε (G i) x - G i x)
            (ENNReal.ofReal p) volume + eLpNorm (G i) (ENNReal.ofReal p) volume := by
      intro i
      rw [approx_iterDeriv_mollify [i] (hGspec i) ε hε, ← lpToolsMollify_of_pos hε]
      have hadd := eLpNorm_add_le (μ := volume) (p := ENNReal.ofReal p)
        (f := fun x => lpToolsMollify (n := n) ε (G i) x - G i x) (g := G i) hpe1
      have heq : ((fun x => lpToolsMollify (n := n) ε (G i) x - G i x) + G i)
          = lpToolsMollify (n := n) ε (G i) := by funext x; simp
      rwa [heq] at hadd
    calc eLpNorm (mollify (n := n) ε hε u')
          (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) volume
        ≤ ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
            eLpNorm (sobolevIneq.gradNorm (mollify (n := n) ε hε u'))
              (ENNReal.ofReal p) volume := hgns
      _ ≤ ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
            (∑ i : Fin n,
              eLpNorm (iterDeriv (mollify (n := n) ε hε u') [i]) (ENNReal.ofReal p) volume) :=
          mul_le_mul' le_rfl hgrad
      _ ≤ ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) * (∑ i : Fin n,
              (eLpNorm (fun x => lpToolsMollify (n := n) ε (G i) x - G i x)
                  (ENNReal.ofReal p) volume
                + eLpNorm (G i) (ENNReal.ofReal p) volume)) :=
          mul_le_mul' le_rfl (Finset.sum_le_sum (fun i _ => hsplit i))
      _ = ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
            (A ε + ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume) := by
          rw [hAdef, Finset.sum_add_distrib]
  have hA0 : Filter.Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [hAdef]
    exact tendsto_sum_fin' (fun i => mollify_tendsto_Lp' (n := n) hpe1 hpetop (hGmem i))
  have hφpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hφtend : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop
      (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall (fun k => hφpos k)⟩
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hconv : Filter.Tendsto (fun k : ℕ => eLpNorm
      (fun x => lpToolsMollify (n := n) (1 / ((k : ℝ) + 1)) u' x - u' x)
      (ENNReal.ofReal p) volume) Filter.atTop (𝓝 0) :=
    (mollify_tendsto_Lp' (n := n) hpe1 hpetop hmem_u').comp hφtend
  have htends : TendstoInMeasure volume
      (fun k : ℕ => lpToolsMollify (n := n) (1 / ((k : ℝ) + 1)) u') Filter.atTop u' :=
    tendstoInMeasure_of_tendsto_eLpNorm hpe0 hconv
  obtain ⟨ns, hns, hae⟩ := htends.exists_seq_tendsto_ae
  have hψtend : Filter.Tendsto (fun k : ℕ => 1 / ((ns k : ℝ) + 1)) Filter.atTop
      (𝓝[>] (0 : ℝ)) :=
    hφtend.comp hns.tendsto_atTop
  have hAψ : Filter.Tendsto (fun k : ℕ => A (1 / ((ns k : ℝ) + 1))) Filter.atTop (𝓝 0) :=
    hA0.comp hψtend
  have hClim : Filter.Tendsto
      (fun k : ℕ => ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
        (A (1 / ((ns k : ℝ) + 1)) + ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume))
      Filter.atTop
      (𝓝 (ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
        (0 + ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume))) := by
    have h2 : Filter.Tendsto
        (fun k : ℕ => A (1 / ((ns k : ℝ) + 1)) +
          ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume)
        Filter.atTop (𝓝 (0 + ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume)) :=
      hAψ.add tendsto_const_nhds
    exact (ENNReal.continuous_const_mul (a := ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)))
      ENNReal.ofReal_ne_top).tendsto _ |>.comp h2
  have hkey : eLpNorm u' (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) volume ≤
      ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
        (0 + ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume) :=
    sobolevIneq.eLpNorm_le_of_tendsto_ae_of_eventually_le
      (μ := volume)
      (f := fun k : ℕ => fun x => lpToolsMollify (n := n) (1 / ((ns k : ℝ) + 1)) u' x)
      (g := u') (p := sobolevIneq.conjugateExponent n p)
      (C := fun k : ℕ => ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
        (A (1 / ((ns k : ℝ) + 1)) + ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume))
      (Clim := ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
        (0 + ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume))
      hd0 (fun k => by
        rw [lpToolsMollify_of_pos (hφpos (ns k))]
        exact (mollify_contDiff hLI _ (hφpos (ns k))).continuous.measurable)
      hmem_u'.aestronglyMeasurable hae
      (Filter.Eventually.of_forall (fun k => hstep _ (hφpos (ns k)))) hClim
  have h1 : eLpNorm u (ENNReal.ofReal (sobolevIneq.conjugateExponent n p))
      (volume.restrict U) =
      eLpNorm u' (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) (volume.restrict U) := by
    refine eLpNorm_congr_ae ?_
    refine ae_eq_restrict_of_forall_mem ?_ ?_ (fun x hx => (hagree x hx).symm)
    · obtain ⟨g0, hg0, hgm0⟩ := hu [] (by simp)
      rw [show g0 = u from hg0] at hgm0
      exact hgm0.aestronglyMeasurable
    · exact hmem_u'.aestronglyMeasurable.restrict
  have h4 : ENNReal.ofReal ((p * ((n : ℝ) - 1) / ((n : ℝ) - p)) * (n : ℝ) * C₁) *
      wkpENorm (ENNReal.ofReal p) 1 U u hu =
      ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
        ((n : ℝ≥0∞) * (ENNReal.ofReal C₁ * wkpENorm (ENNReal.ofReal p) 1 U u hu)) := by
    calc ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p) * (n : ℝ) * C₁) *
          wkpENorm (ENNReal.ofReal p) 1 U u hu
        = (ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
            ENNReal.ofReal (n : ℝ)) * ENNReal.ofReal C₁ *
              wkpENorm (ENNReal.ofReal p) 1 U u hu := by
          rw [ENNReal.ofReal_mul (mul_nonneg hγ (Nat.cast_nonneg n)), ENNReal.ofReal_mul hγ]
      _ = ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
            ((n : ℝ≥0∞) * (ENNReal.ofReal C₁ * wkpENorm (ENNReal.ofReal p) 1 U u hu)) := by
          rw [← ENNReal.ofReal_natCast (n := n)]
          ring
  have hfinal : eLpNorm u (ENNReal.ofReal (sobolevIneq.conjugateExponent n p))
      (volume.restrict U) ≤
      ENNReal.ofReal ((p * ((n : ℝ) - 1) / ((n : ℝ) - p)) * (n : ℝ) * C₁) *
        wkpENorm (ENNReal.ofReal p) 1 U u hu := by
    rw [h4, h1]
    calc eLpNorm u' (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) (volume.restrict U)
        ≤ eLpNorm u' (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
            (0 + ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume) := hkey
      _ = ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
            (∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume) := by rw [zero_add]
      _ ≤ ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
            ((n : ℝ≥0∞) * (ENNReal.ofReal C₁ * wkpENorm (ENNReal.ofReal p) 1 U u hu)) :=
          mul_le_mul' le_rfl hB₂
  exact ⟨lt_of_le_of_lt hfinal (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (wkpENorm_lt_top hu)),
    hfinal⟩


/-- **`W^{1,p}_0` 的估计，`1 ≤ p < n`**（`theorem:ch05-W1p0估计`）。

设 `U` 有界开，`u ∈ W^{1,p}_0(U)`，`1 ≤ p < n`。则对每个 `q ∈ [1, p*]` 有

`‖u‖_{L^q(U)} ≤ C ‖Du‖_{L^p(U)}`，

`C` 只依赖 `p`、`n` 与 `U`。

证明（本轮已补全）：由 `MemWkp0On` 的定义取逼近序列 `uₘ ∈ C_c^∞(U)`，
`uₘ → u` 于 `L^p(U)`、`∂_i uₘ → g_i` 于 `L^p(U)`（`g_i` 是弱导数）。对每个 `m`
用 `p < n` 的 GNS 不等式（`gns.gns_shadow`）：
`‖uₘ‖_{L^{p*}} ≤ γ‖Duₘ‖_{L^p} ≤ γ Σ_i ‖∂_i uₘ‖_{L^p}`（最后一步用
`‖fderiv‖ ≤ Σ_i |∂_i|`，即 `sobolevIneq.eLpNorm_gradNorm_le_sum_iterDeriv`）。
右端被 `γ(Σ_i‖g_i‖ + δ_m)` 控制，`δ_m → 0`。取 `uₘ` 的 a.e. 收敛子列，用 Fatou
引理（`sobolevIneq.eLpNorm_le_of_tendsto_ae_of_eventually_le`）得
`‖u‖_{L^{p*}(U)} ≤ γ Σ_i ‖g_i‖ = γ‖Du‖_{L^p(U)}`。最后对 `q ≤ p*` 用有限测度上的
`L^q`–`L^{p*}` 比较（`eLpNorm_le_eLpNorm_mul_rpow_measure_univ`）得所需指数 `q`。 -/
theorem sobolevIneq.w1p0_estimate {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : MemWkp0On (ENNReal.ofReal p) 1 U u) (q : ℝ), 1 ≤ q →
      q ≤ sobolevIneq.conjugateExponent n p →
      eLpNorm u (ENNReal.ofReal q) (volume.restrict U) ≤
        ENNReal.ofReal C *
          sobolevIneq.weakGradENorm (ENNReal.ofReal p) U u hu.toMemWkpOn := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  set d : ℝ := sobolevIneq.conjugateExponent n p with hd
  have hd1 : 1 < d := sobolevIneq.conjugateExponent_gt_one hp hpn
  have hd0 : (0 : ℝ) < d := lt_trans zero_lt_one hd1
  set γ : ℝ := p * ((n : ℝ) - 1) / ((n : ℝ) - p) with hγdef
  have hγ : 0 ≤ γ := sobolevIneq.gnsConstant_nonneg hp hpn
  have hUfin : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  set volU : ℝ := (volume U).toReal with hvoldef
  have hvolnn : 0 ≤ volU := ENNReal.toReal_nonneg
  set D : ℝ := max 1 (volU ^ (1 - 1 / d)) with hDdef
  have hD : 0 ≤ D := le_trans zero_le_one (le_max_left _ _)
  refine ⟨γ * D, mul_nonneg hγ hD, ?_⟩
  intro u hu q hq1 hqd
  set pe : ℝ≥0∞ := ENNReal.ofReal p with hpedef
  set de : ℝ≥0∞ := ENNReal.ofReal d with hdedef
  have hpe1 : 1 ≤ pe := by
    rw [hpedef, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hpe0 : pe ≠ 0 := by
    rw [hpedef]; exact ENNReal.ofReal_ne_zero_iff.mpr hp0
  obtain ⟨hu1, um, htest, happrox⟩ := hu
  have hmem : MemLp u pe (volume.restrict U) := by
    obtain ⟨g, hg, hgm⟩ := hu1 [] (by simp)
    have hgu : g = u := hg
    rwa [hgu] at hgm
  have hmeasU : AEStronglyMeasurable u (volume.restrict U) := hmem.aestronglyMeasurable
  -- 弱导数与逼近序列
  have hderiv : ∀ i : Fin n, ∃ g, HasWeakDerivMulti u [i] g ∧
      Filter.Tendsto (fun m => eLpNorm (fun x => iterDeriv (um m) [i] x - g x) pe
        (volume.restrict U)) Filter.atTop (𝓝 0) := fun i => happrox [i] (by simp)
  choose gg hgg hgglim using hderiv
  have hgg_eq : ∀ i : Fin n, eLpNorm (gg i) pe (volume.restrict U)
      = eLpNorm (Classical.choose (hu1 [i] (by simp))) pe (volume.restrict U) := by
    intro i
    refine eLpNorm_congr_ae ?_
    exact ae_mono Measure.restrict_le_self
      (HasWeakDerivMulti.ae_eq (hgg i) (Classical.choose_spec (hu1 [i] (by simp))).1)
  set S : ℝ≥0∞ := sobolevIneq.weakGradENorm pe U u hu.toMemWkpOn with hSdef
  have hS_eq : S = ∑ i : Fin n, eLpNorm (gg i) pe (volume.restrict U) := by
    rw [hSdef, sobolevIneq.weakGradENorm]
    exact Finset.sum_congr rfl fun i _ => (hgg_eq i).symm
  set δ : ℕ → ℝ≥0∞ := fun m => ∑ i : Fin n,
    eLpNorm (fun x => iterDeriv (um m) [i] x - gg i x) pe (volume.restrict U) with hδdef
  have hδ : Filter.Tendsto δ Filter.atTop (𝓝 0) := by
    have h1 := sobolevIneq.tendsto_sum_fin
      (F := fun i m => eLpNorm (fun x => iterDeriv (um m) [i] x - gg i x)
        pe (volume.restrict U)) (fun i => hgglim i)
    simpa [hδdef] using h1
  -- 逐步估计
  have hstep : ∀ m : ℕ, eLpNorm (um m) de (volume.restrict U) ≤ ENNReal.ofReal γ * (δ m + S) := by
    intro m
    have hgns := gns.gns_shadow hp hpn (um m) (htest m).contDiff (htest m).hasCompactSupport
    have hgrad := sobolevIneq.eLpNorm_gradNorm_le_sum_iterDeriv (μ := volume) (p := pe) hpe1
      (htest m).contDiff
    have hzero : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∉ U →
        iterDeriv (um m) [i] x = 0 := by
      intro i x hx
      have hxt : x ∉ tsupport (um m) := fun h => hx ((htest m).tsupport_subset h)
      have hns : um m =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (um m)).isOpen_compl.mem_nhds hxt] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd : fderiv ℝ (um m) x = 0 := by simpa using hns.fderiv_eq
      simp [iterDeriv_cons, iterDeriv_nil, hfd]
    have hzero0 : ∀ x : EuclideanSpace ℝ (Fin n), x ∉ U → um m x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx ((htest m).tsupport_subset h))
    have htr : eLpNorm (um m) de (volume.restrict U) = eLpNorm (um m) de volume :=
      (sobolevIneq.eLpNorm_eq_restrict_of_eq_zero_off hUo.measurableSet hzero0 de).symm
    rw [htr]
    have htoRestrict : ∀ i : Fin n, eLpNorm (iterDeriv (um m) [i]) pe volume
        = eLpNorm (iterDeriv (um m) [i]) pe (volume.restrict U) := fun i =>
      sobolevIneq.eLpNorm_eq_restrict_of_eq_zero_off hUo.measurableSet (hzero i) pe
    have hsplit : ∀ i : Fin n, eLpNorm (iterDeriv (um m) [i]) pe (volume.restrict U)
        ≤ eLpNorm (fun x => iterDeriv (um m) [i] x - gg i x) pe (volume.restrict U)
          + eLpNorm (gg i) pe (volume.restrict U) := by
      intro i
      have h := eLpNorm_add_le (μ := volume.restrict U) (p := pe)
        (f := fun x => iterDeriv (um m) [i] x - gg i x) (g := gg i) hpe1
      have heq : ((fun x => iterDeriv (um m) [i] x - gg i x) + gg i) = iterDeriv (um m) [i] := by
        funext x
        simp
      rwa [heq] at h
    calc eLpNorm (um m) de volume
        ≤ ENNReal.ofReal γ * eLpNorm (sobolevIneq.gradNorm (um m)) pe volume := hgns
      _ ≤ ENNReal.ofReal γ * ∑ i : Fin n, eLpNorm (iterDeriv (um m) [i]) pe volume :=
          mul_le_mul' le_rfl hgrad
      _ = ENNReal.ofReal γ * ∑ i : Fin n,
            eLpNorm (iterDeriv (um m) [i]) pe (volume.restrict U) := by
          rw [Finset.sum_congr rfl (fun i _ => htoRestrict i)]
      _ ≤ ENNReal.ofReal γ * ∑ i : Fin n,
            (eLpNorm (fun x => iterDeriv (um m) [i] x - gg i x) pe (volume.restrict U)
              + eLpNorm (gg i) pe (volume.restrict U)) :=
          mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => hsplit i)
      _ = ENNReal.ofReal γ * (δ m + S) := by
          rw [Finset.sum_add_distrib, hS_eq]
  -- a.e. 收敛子列
  obtain ⟨g0, hg0, hlim0⟩ := happrox [] (by simp)
  have hgu : g0 = u := hg0
  have hconv : Filter.Tendsto (fun m => eLpNorm (fun x => um m x - u x) pe
      (volume.restrict U)) Filter.atTop (𝓝 0) := by
    rw [hgu] at hlim0
    simpa [iterDeriv_nil] using hlim0
  have htends : TendstoInMeasure (volume.restrict U) um Filter.atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm hpe0 hconv
  obtain ⟨φ, hφ, hφae⟩ := htends.exists_seq_tendsto_ae
  -- Fatou
  have hC : Filter.Tendsto (fun k => ENNReal.ofReal γ * (δ (φ k) + S)) Filter.atTop
      (𝓝 (ENNReal.ofReal γ * S)) := by
    have h1 : Filter.Tendsto (fun k => δ (φ k)) Filter.atTop (𝓝 0) :=
      hδ.comp hφ.tendsto_atTop
    have h2 : Filter.Tendsto (fun k => δ (φ k) + S) Filter.atTop (𝓝 (0 + S)) :=
      h1.add tendsto_const_nhds
    have h2' : Filter.Tendsto (fun k => δ (φ k) + S) Filter.atTop (𝓝 S) := by simpa using h2
    have h3 : Filter.Tendsto (fun k => ENNReal.ofReal γ * (δ (φ k) + S)) Filter.atTop
        (𝓝 (ENNReal.ofReal γ * S)) :=
      (ENNReal.continuous_const_mul (a := ENNReal.ofReal γ) ENNReal.ofReal_ne_top).tendsto S |>.comp h2'
    exact h3
  have hmain : eLpNorm u de (volume.restrict U) ≤ ENNReal.ofReal γ * S :=
    sobolevIneq.eLpNorm_le_of_tendsto_ae_of_eventually_le (n := n) (μ := volume.restrict U)
      (f := fun k => um (φ k)) (g := u) (p := d)
      (C := fun k => ENNReal.ofReal γ * (δ (φ k) + S))
      (Clim := ENNReal.ofReal γ * S) hd0
      (fun k => (htest (φ k)).contDiff.continuous.measurable) hmeasU hφae
      (Filter.Eventually.of_forall (fun k => hstep (φ k))) hC
  -- 指数 `q`
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq1
  have hqd' : q ≤ d := hqd
  have hstep1 : eLpNorm u (ENNReal.ofReal q) (volume.restrict U)
      ≤ eLpNorm u de (volume.restrict U) * (volume U) ^ (1 / q - 1 / d) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict U)
      (f := u) (p := ENNReal.ofReal q) (q := de)
      (by rw [hdedef]; exact ENNReal.ofReal_le_ofReal hqd') hmeasU
    simpa [hdedef, Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq0.le,
      ENNReal.toReal_ofReal hd0.le] using h
  have hvol_le : (volume U) ^ (1 / q - 1 / d) ≤ ENNReal.ofReal D := by
    have hexp0 : 0 ≤ 1 / q - 1 / d := by
      have h : 1 / d ≤ 1 / q := one_div_le_one_div_of_le hq0 hqd'
      linarith
    have hexp1 : 1 / q - 1 / d ≤ 1 - 1 / d := by
      have h : 1 / q ≤ 1 := (div_le_one hq0).mpr hq1
      linarith
    have hbase : volume U = ENNReal.ofReal volU := (ENNReal.ofReal_toReal hUfin).symm
    rw [hbase, ENNReal.ofReal_rpow_of_nonneg hvolnn hexp0, hDdef]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases h1 : volU ≤ 1
    · exact le_trans (Real.rpow_le_one hvolnn h1 hexp0) (le_max_left _ _)
    · have h1' : 1 ≤ volU := le_of_lt (lt_of_not_ge h1)
      exact le_trans (Real.rpow_le_rpow_of_exponent_le h1' hexp1) (le_max_right _ _)
  calc eLpNorm u (ENNReal.ofReal q) (volume.restrict U)
      ≤ eLpNorm u de (volume.restrict U) * (volume U) ^ (1 / q - 1 / d) := hstep1
    _ ≤ (ENNReal.ofReal γ * S) * ENNReal.ofReal D := mul_le_mul' hmain hvol_le
    _ = ENNReal.ofReal (γ * D) * S := by
        rw [mul_assoc, mul_comm S (ENNReal.ofReal D), ← mul_assoc, ← ENNReal.ofReal_mul hγ]


/-! ## 三、Morrey 不等式（`n < p ≤ ∞`） -/

/-- **Morrey 不等式**（`theorem:Morrey不等式`，`eq::chapter05jipde`）。

设 `n < p`（有限）。则存在只依赖 `p` 与 `n` 的常数 `C`，使对一切
`u ∈ C^1(ℝⁿ)`（此处取 `C^∞`）有

`‖u‖_{C^{0,γ}(ℝⁿ)} ≤ C ‖u‖_{W^{1,p}(ℝⁿ)}`，`γ = 1 - n/p`。

结论按分量陈述：`u` Hölder 连续（`C^{0,γ}` 成员性），
且一致范数与 Hölder 半范数分别被 `C(‖u‖_{L^p} + ‖Du‖_{L^p})` 控制。

TODO(statement fixed): 原陈述缺少 `hD : eLpNorm (gradNorm u) p volume ≠ ⊤`，
即 `‖Du‖_{L^p(ℝⁿ)} < ∞`，**为假**。`HolderOn` 要求一个**有限**常数
`C₀`（`∃ C₀ ≥ 0, ∀ x y, |u x - u y| ≤ C₀ ‖x-y‖^γ`），而两条 `eLpNorm` 不等式在
`‖u‖_{W^{1,p}} = ⊤` 时是平凡真（右端为 `⊤`）。取 `n = 1`、`p = 2`（`γ = \frac{1}{2}`）、
`u x = x ^ 2`：`ContDiff ℝ ⊤ u` 成立，而 `‖u'‖_{L²(ℝ)} = ⊤`；此时
`|u x - u 0| = x²` 不可能被 `C₀ |x|^{\frac{1}{2}}` 控制（`x → ∞` 时 `x^{3/2} → ∞`），
故 `¬ HolderOn Set.univ (\frac{1}{2}) u`。
补上 `‖Du‖_{L^p} < ∞` 后陈述为真：Morrey 的证明给出
`|u x - u y| ≤ C |x-y|^{1-n/p} ‖Du‖_{L^p}`，故 `HolderOn` 成立
（且 `holderSeminorm < ⊤`，与第三条一致）。注意 `‖u‖_{L^p} < ∞` **不需要**：
一致范数那条在右端为 `⊤` 时平凡。

证明（**不需要极坐标**，已完成）：完全避开极坐标与球面积分。
对 `t ∈ (0,1)` 作变换 `w = x + t(z-x)`，用三条均已在 Mathlib 的事实：

1. `MeasureTheory.Measure.addHaar_smul`（`μ (r • s) = ofReal |r^n| * μ s`）、
   `MeasureTheory.Measure.map_add_right_eq_self`、`Measure.map_smul`
   ⇒ `Measure.map (homothety x t) volume = ofReal (|t|^n)⁻¹ • volume`；
2. `lintegral_map` + `lintegral_smul_measure` ⇒ 球上变换公式
   `∫_{B(x,r)} F (x + t(z-x)) dz = ofReal (t^n)⁻¹ ∫_{B(x,tr)} F`；
3. `ENNReal.lintegral_mul_le_Lp_mul_Lq` ⇒ 球上 Hölder
   `∫_{B(x,tr)} ‖Du‖ ≤ ‖Du‖_{L^p} · (nα_n (tr)^n)^{1-1/p}`。

组合得 `⼍_{B(x,r)}|u(x)-u(z)|dz ≤ C r^{1-n/p}‖Du‖_{L^p}`，其中 `t` 的幂次为
`t^{-n-1}·t·t^{n(1-1/p)} = t^{-n/p}`，在 `p > n` 时可积（`∫_0^1 t^{-n/p}dt = p/(p-n)`）。
这正是 `p > n` 进入证明的唯一地方，且**完全不需要极坐标**。
最后用 `B(x,r) ⊆ B(y,2r)`、`r = ‖x-y‖` 得 `|u(x)-u(y)| ≤ C‖x-y‖^{1-n/p}‖Du‖_{L^p}`；
`supNormOn` 那条用 `⼍_{B(x,1)}` 的平均与 `‖u‖_{L^p}`。
技术砖块见 `GNS.lean` 第 3 节（`gns.segment_integral`、`gns.map_smul_translate_ball`、
`gns.lintegral_ball_change`、`gns.lintegral_le_eLpNorm_mul_rpow_volume`、
`gns.lintegral_rpow_Ioc`、`gns.ball_integral_estimate`），本定理的证明直接组合
`gns.abs_sub_le_holderConst`（逐点振荡估计）与 `gns.supNorm_le`（一致范数估计）。
注意：这里的 `u` **不需要**紧支撑——上述砖块对任意 `C¹` 函数成立。 -/
theorem sobolevIneq.morrey {n : ℕ} {p : ℝ} (hn : 0 < n) (hnp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) u →
        eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal p) volume ≠ ⊤ →
        HolderOn Set.univ (sobolevIneq.morreyExponent n p) u ∧
        supNormOn Set.univ u ≤ ENNReal.ofReal C *
          (eLpNorm u (ENNReal.ofReal p) volume +
            eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal p) volume) ∧
        holderSeminorm Set.univ (sobolevIneq.morreyExponent n p) u ≤ ENNReal.ofReal C *
          (eLpNorm u (ENNReal.ofReal p) volume +
            eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal p) volume) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p := lt_trans hn0 hnp
  have hposC : 0 ≤ LeanProject.PDE.gns.holderConst n p + 2 * LeanProject.PDE.gns.morreyConst n p :=
    add_nonneg (le_of_lt (LeanProject.PDE.gns.holderConst_pos hp0 hnp))
      (by have h := LeanProject.PDE.gns.morreyConst_pos hp0 hnp; positivity)
  refine ⟨LeanProject.PDE.gns.holderConst n p + 2 * LeanProject.PDE.gns.morreyConst n p, hposC, ?_⟩
  intro u hu hD
  have hcont1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have hD' : eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) volume ≠ ⊤ := hD
  have hC1 : LeanProject.PDE.gns.holderConst n p ≤ LeanProject.PDE.gns.holderConst n p + 2 * LeanProject.PDE.gns.morreyConst n p :=
    le_add_of_nonneg_right (by have h := LeanProject.PDE.gns.morreyConst_pos hp0 hnp; positivity)
  have hC2 : 2 * LeanProject.PDE.gns.morreyConst n p ≤ LeanProject.PDE.gns.holderConst n p + 2 * LeanProject.PDE.gns.morreyConst n p :=
    le_add_of_nonneg_left (le_of_lt (LeanProject.PDE.gns.holderConst_pos hp0 hnp))
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨LeanProject.PDE.gns.holderConst n p *
        (eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) volume).toReal,
      by have h := LeanProject.PDE.gns.holderConst_pos hp0 hnp; positivity, ?_⟩
    intro x _ y _
    calc |u x - u y| ≤ LeanProject.PDE.gns.holderConst n p *
          ‖x - y‖ ^ sobolevIneq.morreyExponent n p *
          (eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) volume).toReal :=
        LeanProject.PDE.gns.abs_sub_le_holderConst hn hnp hcont1 hD' x y
      _ = LeanProject.PDE.gns.holderConst n p *
          (eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) volume).toReal *
          ‖x - y‖ ^ sobolevIneq.morreyExponent n p := by ring
  · rw [supNormOn]
    refine iSup_le (fun x => ?_)
    calc ENNReal.ofReal |u x.1|
        ≤ ENNReal.ofReal (2 * LeanProject.PDE.gns.morreyConst n p) *
            (eLpNorm u (ENNReal.ofReal p) volume +
              eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) volume) :=
          LeanProject.PDE.gns.supNorm_le hn hnp hcont1 x.1
      _ ≤ ENNReal.ofReal (LeanProject.PDE.gns.holderConst n p + 2 * LeanProject.PDE.gns.morreyConst n p) *
            (eLpNorm u (ENNReal.ofReal p) volume +
              eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) volume) := by
          gcongr
  · rw [holderSeminorm]
    refine sSup_le (fun a ha => ?_)
    obtain ⟨r, hr, rfl⟩ := ha
    obtain ⟨x, -, y, -, hxy, rfl⟩ := hr
    have hd : 0 < ‖x - y‖ ^ sobolevIneq.morreyExponent n p :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
    have hb := LeanProject.PDE.gns.abs_sub_le_holderConst hn hnp hcont1 hD' x y
    have hle : |u x - u y| / ‖x - y‖ ^ sobolevIneq.morreyExponent n p ≤
        LeanProject.PDE.gns.holderConst n p *
          (eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) volume).toReal := by
      rw [div_le_iff₀ hd]
      calc |u x - u y| ≤ LeanProject.PDE.gns.holderConst n p *
            ‖x - y‖ ^ sobolevIneq.morreyExponent n p *
            (eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) volume).toReal := hb
        _ = LeanProject.PDE.gns.holderConst n p *
            (eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) volume).toReal *
            ‖x - y‖ ^ sobolevIneq.morreyExponent n p := by ring
    calc ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ sobolevIneq.morreyExponent n p)
        ≤ ENNReal.ofReal (LeanProject.PDE.gns.holderConst n p *
            (eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) volume).toReal) :=
          ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (LeanProject.PDE.gns.holderConst n p) *
            eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) volume := by
          rw [ENNReal.ofReal_mul (by have h := LeanProject.PDE.gns.holderConst_pos hp0 hnp; positivity),
            ENNReal.ofReal_toReal hD']
      _ ≤ ENNReal.ofReal (LeanProject.PDE.gns.holderConst n p + 2 * LeanProject.PDE.gns.morreyConst n p) *
            (eLpNorm u (ENNReal.ofReal p) volume +
              eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) volume) := by
          have h1 : ENNReal.ofReal (LeanProject.PDE.gns.holderConst n p) ≤
              ENNReal.ofReal (LeanProject.PDE.gns.holderConst n p + 2 * LeanProject.PDE.gns.morreyConst n p) := by
            gcongr
          have h2 : eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) volume ≤
              eLpNorm u (ENNReal.ofReal p) volume +
                eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) volume :=
            le_add_left le_rfl
          calc ENNReal.ofReal (LeanProject.PDE.gns.holderConst n p) *
                eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) volume
              ≤ ENNReal.ofReal (LeanProject.PDE.gns.holderConst n p + 2 * LeanProject.PDE.gns.morreyConst n p) *
                eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) volume := by gcongr
            _ ≤ ENNReal.ofReal (LeanProject.PDE.gns.holderConst n p + 2 * LeanProject.PDE.gns.morreyConst n p) *
                (eLpNorm u (ENNReal.ofReal p) volume +
                  eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) volume) := by gcongr

/-- **连续函数的逐点值被 `L^∞` 半范数控制**（`morrey_top` 的关键引理）。

对连续 `f`（在 `ℝⁿ` 上）与任意 `x`，`‖f x‖ₑ ≤ eLpNorm f ⊤ volume`。

证明：`eLpNorm f ⊤ volume = essSup ‖f‖ₑ`，它几乎处处是 `‖f‖ₑ` 的上界
（`ae_le_essSup`）；而 `{y | essSup ‖f‖ₑ < ‖f y‖ₑ}` 是开集（`‖f‖ₑ` 连续）
且测度为零，故为空（非空开集在 `ℝⁿ` 上有正测度）。 -/
theorem sobolevIneq.enorm_le_eLpNorm_top {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) (x : EuclideanSpace ℝ (Fin n)) :
    ‖f x‖ₑ ≤ eLpNorm f (⊤ : ℝ≥0∞) volume := by
  have hmeas : AEStronglyMeasurable f (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    hf.aestronglyMeasurable
  rw [eLpNorm_exponent_top hmeas, eLpNormEssSup_eq_essSup_eNorm]
  set M : ℝ≥0∞ := essSup (fun y => ‖f y‖ₑ) (volume : Measure (EuclideanSpace ℝ (Fin n))) with hM
  have hae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ‖f y‖ₑ ≤ M := by
    rw [hM]
    exact ae_le_essSup (f := fun y => ‖f y‖ₑ)
      ⟨⊤, Filter.Eventually.of_forall (fun _ => le_top)⟩
  have hzero : volume {y : EuclideanSpace ℝ (Fin n) | ¬ ‖f y‖ₑ ≤ M} = 0 :=
    MeasureTheory.ae_iff.mp hae
  have hset : {y : EuclideanSpace ℝ (Fin n) | ¬ ‖f y‖ₑ ≤ M} = {y | M < ‖f y‖ₑ} := by
    ext y
    simp only [Set.mem_ofPred_eq, not_le]
  have hemp : {y : EuclideanSpace ℝ (Fin n) | ¬ ‖f y‖ₑ ≤ M} = ∅ := by
    by_contra hne
    have hne' : ({y : EuclideanSpace ℝ (Fin n) | ¬ ‖f y‖ₑ ≤ M}).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hne
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | ¬ ‖f y‖ₑ ≤ M} := by
      rw [hset]
      exact isOpen_lt continuous_const (continuous_eNorm.comp hf)
    exact (hopen.measure_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin n))) hne') hzero
  have hmem : x ∉ {y : EuclideanSpace ℝ (Fin n) | ¬ ‖f y‖ₑ ≤ M} := by rw [hemp]; simp
  simpa using hmem

/-- **Morrey 不等式，`p = ∞` 情形**（`theorem:Morrey不等式` 的 `p = ∞` 分支）。

此时 `γ = 1 - n/∞ = 1`，且常数可取 `C = 2`：

`‖u‖_{C^{0,1}(ℝⁿ)} = ‖u‖_{L^∞} + [u]_{C^{0,1}} ≤ ‖u‖_{L^∞} + ‖Du‖_{L^∞} ≤ 2‖u‖_{W^{1,∞}}`。

TODO(statement fixed): 原陈述缺少 `hgrad : eLpNorm (gradNorm u) ⊤ volume ≠ ⊤`
（即 `‖Du‖_{L^∞} < ∞`），**为假**。`HolderOn Set.univ 1 u` 要求 `u` 有**有限**
Lipschitz 常数，而 `‖Du‖_{L^∞} = ⊤` 时 `u` 一般不是 Lipschitz 的。
反例：`u x = ‖x‖ ^ 2`（`ContDiff ℝ ⊤`），`|u x - u 0| = ‖x‖²` 不可能被
`C ‖x‖` 控制；而两条 `eLpNorm` 不等式此时是平凡真（右端为 `⊤`）。
补上 `‖Du‖_{L^∞} < ∞` 后陈述为真，且已证（见 `enorm_le_eLpNorm_top`）。
顺带说明：参数 `n ≥ 1` 其实不必要（`n = 0` 时 `ℝⁿ` 是单点空间，三条结论都平凡
成立），保留 `_hn` 只为与 LaTeX 陈述对齐。 -/
theorem sobolevIneq.morrey_top {n : ℕ} (_hn : 1 ≤ n) :
    ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) u →
      eLpNorm (sobolevIneq.gradNorm u) (⊤ : ℝ≥0∞) volume ≠ ⊤ →
      HolderOn Set.univ 1 u ∧
      supNormOn Set.univ u ≤ 2 * eLpNorm u (⊤ : ℝ≥0∞) volume ∧
      holderSeminorm Set.univ 1 u ≤ 2 * eLpNorm (sobolevIneq.gradNorm u) (⊤ : ℝ≥0∞) volume := by
  intro u hu hgrad
  set E : ℝ≥0∞ := eLpNorm (sobolevIneq.gradNorm u) (⊤ : ℝ≥0∞) volume with hE
  have hEtop : E ≠ ⊤ := hgrad
  set M : ℝ := E.toReal with hM
  -- 梯度范数连续，故其逐点值被 `L^∞` 半范数控制
  have hgcont : Continuous (sobolevIneq.gradNorm u) := by
    have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
    exact continuous_norm.comp hfd
  have hgle : ∀ x, sobolevIneq.gradNorm u x ≤ M := by
    intro x
    have h1 : ‖sobolevIneq.gradNorm u x‖ₑ ≤ E := sobolevIneq.enorm_le_eLpNorm_top hgcont x
    have h2 : (‖sobolevIneq.gradNorm u x‖ₑ).toReal ≤ E.toReal :=
      ENNReal.toReal_mono hEtop h1
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h2
    rwa [abs_of_nonneg (sobolevIneq.gradNorm_nonneg u x)] at h2
  have hderiv : ∀ x, DifferentiableAt ℝ u x := fun x =>
    (hu.differentiable (by simp)).differentiableAt
  -- 中值定理
  have hLip : ∀ x y, |u x - u y| ≤ M * ‖x - y‖ := by
    intro x y
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (f := u)
      (fun z _ => hderiv z) (fun z _ => hgle z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using h
  have hHolder : HolderOn Set.univ 1 u := by
    refine ⟨M, ENNReal.toReal_nonneg, ?_⟩
    intro x _ y _
    simpa [Real.rpow_one] using hLip x y
  have hsup : supNormOn Set.univ u ≤ 2 * eLpNorm u (⊤ : ℝ≥0∞) volume := by
    have h1 : supNormOn Set.univ u ≤ eLpNorm u (⊤ : ℝ≥0∞) volume := by
      rw [supNormOn]
      refine iSup_le (fun x => ?_)
      rw [← Real.eNorm_eq_ofReal_abs]
      exact sobolevIneq.enorm_le_eLpNorm_top hu.continuous x
    calc supNormOn Set.univ u ≤ eLpNorm u (⊤ : ℝ≥0∞) volume := h1
      _ ≤ 2 * eLpNorm u (⊤ : ℝ≥0∞) volume := le_mul_of_one_le_left bot_le one_le_two
  have hsemi : holderSeminorm Set.univ 1 u ≤ 2 * E := by
    rw [holderSeminorm]
    refine sSup_le (fun a ha => ?_)
    obtain ⟨r, hr, rfl⟩ := ha
    obtain ⟨x, -, y, -, hxy, rfl⟩ := hr
    have hnorm : (0 : ℝ) < ‖x - y‖ := by
      rw [norm_pos_iff]
      exact sub_ne_zero.mpr hxy
    have hle : |u x - u y| / ‖x - y‖ ^ (1 : ℝ) ≤ M := by
      rw [Real.rpow_one, div_le_iff₀ hnorm]
      exact hLip x y
    calc ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ (1 : ℝ)) ≤ ENNReal.ofReal M :=
          ENNReal.ofReal_le_ofReal hle
      _ = E := by rw [hM]; exact ENNReal.ofReal_toReal hEtop
      _ ≤ 2 * E := le_mul_of_one_le_left bot_le one_le_two
  exact ⟨hHolder, hsup, hsemi⟩

/-! ### `limsup` 的 Hölder 型极限引理

用于 `w1p_bounded_estimate`：一族一致有界、一致 Hölder 的函数列，其 `limsup`
仍满足同样的界。 -/

/-- **`limsup` 保持绝对值的上界**。 -/
theorem abs_limsup_le {v : ℕ → ℝ} {R : ℝ} (h : ∀ i, |v i| ≤ R) :
    |Filter.limsup v Filter.atTop| ≤ R := by
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) (Filter.atTop : Filter ℕ) v :=
    Filter.isBoundedUnder_of ⟨R, fun i => (abs_le.mp (h i)).2⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) (Filter.atTop : Filter ℕ) v := by
    refine ⟨-R, fun a ha => ?_⟩
    have h1 : ∀ᶠ i in (Filter.atTop : Filter ℕ), v i ≤ a := Filter.eventually_map.mp ha
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h1
    exact le_trans (abs_le.mp (h N)).1 (hN N le_rfl)
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [Filter.le_limsup_iff hcobdd hbdd]
    intro y hy
    exact Filter.Eventually.frequently
      (Filter.Eventually.of_forall fun i => lt_of_lt_of_le hy (abs_le.mp (h i)).1)
  · rw [Filter.limsup_le_iff hcobdd hbdd]
    intro y hy
    exact Filter.Eventually.of_forall fun i => lt_of_le_of_lt (abs_le.mp (h i)).2 hy

/-- **`limsup` 的差被逐点差的界控制**：若 `|u i - v i| ≤ K` 且两列都有界，
则 `|limsup u - limsup v| ≤ K`。 -/
theorem abs_limsup_sub_le {u v : ℕ → ℝ} {K : ℝ}
    (hu : Filter.IsBoundedUnder (· ≤ ·) (Filter.atTop : Filter ℕ) u)
    (huc : Filter.IsCoboundedUnder (· ≤ ·) (Filter.atTop : Filter ℕ) u)
    (hv : Filter.IsBoundedUnder (· ≤ ·) (Filter.atTop : Filter ℕ) v)
    (hvc : Filter.IsCoboundedUnder (· ≤ ·) (Filter.atTop : Filter ℕ) v)
    (h : ∀ i, |u i - v i| ≤ K) :
    |Filter.limsup u Filter.atTop - Filter.limsup v Filter.atTop| ≤ K := by
  have h1 : Filter.limsup u Filter.atTop - Filter.limsup v Filter.atTop ≤ K := by
    rw [sub_le_iff_le_add, Filter.limsup_le_iff huc hu]
    intro y hy
    have h2 : Filter.limsup v Filter.atTop < y - K := by linarith
    have h3 : ∀ᶠ i in (Filter.atTop : Filter ℕ), v i < y - K :=
      Filter.eventually_lt_of_limsup_lt h2 hv
    filter_upwards [h3] with i hi
    have := (abs_le.mp (h i)).2
    linarith
  have h2 : Filter.limsup v Filter.atTop - Filter.limsup u Filter.atTop ≤ K := by
    rw [sub_le_iff_le_add, Filter.limsup_le_iff hvc hv]
    intro y hy
    have h3 : Filter.limsup u Filter.atTop < y - K := by linarith
    have h4 : ∀ᶠ i in (Filter.atTop : Filter ℕ), u i < y - K :=
      Filter.eventually_lt_of_limsup_lt h3 hu
    filter_upwards [h4] with i hi
    have := (abs_le.mp (h i)).1
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- **磨光核与 `ContDiffBump.normed` 一致**。 -/
theorem molKernel_eq_normed {n : ℕ} (ε : ℝ) (hε : 0 < ε) :
    molKernel (n := n) ε hε = (molBump (n := n) ε hε).normed volume := by
  funext y
  simp only [molKernel, molNorm, ContDiffBump.normed, div_eq_mul_inv]

/-- **磨光在 `L¹_loc` 中几乎处处收敛到原函数**（Evans 5.6.1 的第一步）。

由 `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`（Lebesgue 微分定理）
与 `molKernel_eq_normed` 直接得到。 -/
theorem mollify_ae_tendsto {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LocallyIntegrable u volume) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k)
    (hε0 : Filter.Tendsto ε Filter.atTop (𝓝 0)) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      Filter.Tendsto (fun k : ℕ => mollify (n := n) (ε k) (hε k) u x)
        Filter.atTop (𝓝 (u x)) := by
  have hφ : Filter.Tendsto (fun k => (molBump (n := n) (ε k) (hε k)).rOut) Filter.atTop (𝓝 0) := by
    have h2 : (fun k => (molBump (n := n) (ε k) (hε k)).rOut) = fun k => 2 * ε k := by
      funext k
      rw [molBump_rOut]
    rw [h2]
    simpa using hε0.const_mul (2 : ℝ)
  have h'φ : ∀ᶠ k in Filter.atTop,
      (molBump (n := n) (ε k) (hε k)).rOut ≤ 2 * (molBump (n := n) (ε k) (hε k)).rIn := by
    filter_upwards with k
    rw [molBump_rOut, molBump_rIn]
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (φ := fun k => molBump (n := n) (ε k) (hε k)) (l := Filter.atTop) (K := 2) hφ h'φ hu
  filter_upwards [h] with x hx
  have heq : (fun k : ℕ => ((molBump (n := n) (ε k) (hε k)).normed volume ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x)
      = fun k : ℕ => mollify (n := n) (ε k) (hε k) u x := by
    funext k
    rw [mollify_eq_convolution, molKernel_eq_normed]
  rwa [heq] at hx

/-- **磨光在连续点处收敛**（Evans 5.6.1 的第二步：`u^ε(x) → u(x)`）。

由 `ContDiffBump.dist_normed_convolution_le`：`u` 在 `x` 的 `rOut` 邻域内
与 `u x` 相差不超过 `δ`，则 `|u^ε(x) - u(x)| ≤ δ`。 -/
theorem mollify_tendsto_of_continuousAt {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LocallyIntegrable u volume) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ContinuousAt u x) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k)
    (hε0 : Filter.Tendsto ε Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k : ℕ => mollify (n := n) (ε k) (hε k) u x)
      Filter.atTop (𝓝 (u x)) := by
  rw [show (fun k : ℕ => mollify (n := n) (ε k) (hε k) u x)
      = fun k : ℕ => ((molBump (n := n) (ε k) (hε k)).normed volume ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x from by
        funext k
        rw [mollify_eq_convolution, molKernel_eq_normed]]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨ρ, hρ, hρc⟩ := Metric.continuousAt_iff.mp hx (δ / 2) (by linarith)
  have h2 : Filter.Tendsto (fun k => 2 * ε k) Filter.atTop (𝓝 0) := by
    simpa using hε0.const_mul (2 : ℝ)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (h2.eventually (Iio_mem_nhds hρ))
  refine ⟨K, fun k hk => ?_⟩
  have hlt : (molBump (n := n) (ε k) (hε k)).rOut < ρ := by
    rw [molBump_rOut]
    exact hK k hk
  have hbound := ContDiffBump.dist_normed_convolution_le
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (φ := molBump (n := n) (ε k) (hε k)) (x₀ := x) (ε := δ / 2)
    hu.aestronglyMeasurable (fun y hy => le_of_lt (hρc (x := y) (by
      rw [Metric.mem_ball] at hy
      exact lt_trans hy hlt)))
  linarith


set_option maxHeartbeats 1200000 in
/-- **`W^{1,p}` 的估计，`n < p ≤ ∞`**（`theorem:ch05-W1p有界估计`）。

设 `U` 有界开、`∂U` 为 `C^1`（以 `sobolevIneq.HasExtension` 携带），`n < p`，
`u ∈ W^{1,p}(U)`。则 `u` 有等价形 `u* ∈ C^{0,γ}(Ū)`，`γ = 1 - n/p`，且

`‖u*‖_{C^{0,γ}(Ū)} ≤ C ‖u‖_{W^{1,p}(U)}`。

（`definition:ch05-版本`：「`u = u*` a.e. 时称 `u*` 为 `u` 的等价形」。）

TODO(proof): 扩张 + Morrey 不等式，再限制回 `U`；`C^{0,γ}` 范数用
一致范数与 Hölder 半范数之和。 -/
theorem sobolevIneq.w1p_bounded_estimate {n : ℕ} {p : ℝ} (hn : 0 < n) (hnp : (n : ℝ) < p)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : sobolevIneq.HasExtension (ENNReal.ofReal p) 1 U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : MemWkpOn (ENNReal.ofReal p) 1 U u),
      ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
        u' =ᵐ[volume.restrict U] u ∧
        HolderOn U (sobolevIneq.morreyExponent n p) u' ∧
        supNormOn U u' ≤ ENNReal.ofReal C * wkpENorm (ENNReal.ofReal p) 1 U u hu ∧
        holderSeminorm U (sobolevIneq.morreyExponent n p) u' ≤
          ENNReal.ofReal C * wkpENorm (ENNReal.ofReal p) 1 U u hu := by
  obtain ⟨C₁, hC₁, hext⟩ := hU
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p := lt_trans hn0 hnp
  have hp1 : (1 : ℝ) ≤ p := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpe1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1
  have hpetop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hγ : 0 < sobolevIneq.morreyExponent n p := sobolevIneq.morreyExponent_pos hn0 hnp
  have hmc : 0 ≤ gns.morreyConst n p := (gns.morreyConst_pos hp0 hnp).le
  have hhc : 0 ≤ gns.holderConst n p := (gns.holderConst_pos hp0 hnp).le
  set K : ℝ := ((n : ℝ) + 1) * C₁ with hKdef
  have hKnn : 0 ≤ K := by
    rw [hKdef]
    have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    exact mul_nonneg hn1 hC₁
  refine ⟨(gns.holderConst n p + 2 * gns.morreyConst n p) * K, by positivity, ?_⟩
  intro u hu
  obtain ⟨u₁, hu₁, hagree, hcs, hnorm⟩ := hext u hu
  -- `u₁` 的 `Lᵖ` 成员性
  have hMemu : MemLp u₁ (ENNReal.ofReal p) volume := by
    obtain ⟨g, hg, hgm⟩ := hu₁ [] (by simp)
    rw [show g = u₁ from hg] at hgm
    rw [Measure.restrict_univ] at hgm
    exact hgm
  -- 弱导数代表
  set G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i => Classical.choose (hu₁ [i] (by simp)) with hGdef
  have hGspec : ∀ i : Fin n, HasWeakDerivMulti u₁ [i] (G i) := fun i =>
    (Classical.choose_spec (hu₁ [i] (by simp))).1
  have hGmem : ∀ i : Fin n, MemLp (G i) (ENNReal.ofReal p) volume := fun i => by
    have h : MemLp (G i) (ENNReal.ofReal p) (volume.restrict Set.univ) :=
      (Classical.choose_spec (hu₁ [i] (by simp))).2
    rwa [Measure.restrict_univ] at h
  have hGwd : ∀ i : Fin n, HasWeakDeriv u₁ (G i) i := by
    intro i
    obtain ⟨h, hh, hw⟩ := hGspec i
    rw [show h = u₁ from hh] at hw
    exact hw
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hLI : LocallyIntegrable u₁ volume := (hGwd (Classical.arbitrary (Fin n))).1
  -- 范数记号
  set W : ℝ≥0∞ := wkpENorm (ENNReal.ofReal p) 1 U u hu with hWdef
  have hWtop : W ≠ ⊤ := (wkpENorm_lt_top hu).ne
  have hule : eLpNorm u₁ (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C₁ * W := by
    have heq : Classical.choose (hu₁ [] (by simp)) = u₁ :=
      (Classical.choose_spec (hu₁ [] (by simp))).1
    have h1 := wkpENorm_ge_choose hu₁ [] (by simp)
    rw [heq] at h1
    rw [Measure.restrict_univ] at h1
    calc eLpNorm u₁ (ENNReal.ofReal p) volume
        ≤ wkpENorm (ENNReal.ofReal p) 1 Set.univ u₁ hu₁ := h1
      _ ≤ ENNReal.ofReal C₁ * W := by
          rw [hWdef]
          exact hnorm hu₁
  have hGle : ∀ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C₁ * W := by
    intro i
    have h1 : eLpNorm (G i) (ENNReal.ofReal p) (volume.restrict Set.univ) ≤
        wkpENorm (ENNReal.ofReal p) 1 Set.univ u₁ hu₁ :=
      wkpENorm_ge_choose hu₁ [i] (by simp)
    rw [Measure.restrict_univ] at h1
    calc eLpNorm (G i) (ENNReal.ofReal p) volume
        ≤ wkpENorm (ENNReal.ofReal p) 1 Set.univ u₁ hu₁ := h1
      _ ≤ ENNReal.ofReal C₁ * W := by
          rw [hWdef]
          exact hnorm hu₁
  -- 梯度范数之和
  set Msum : ℝ≥0∞ := ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume with hMsumdef
  have hMsumle : Msum ≤ ENNReal.ofReal ((n : ℝ) * C₁) * W := by
    calc Msum = ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume := rfl
      _ ≤ ∑ _i : Fin n, (ENNReal.ofReal C₁ * W) := Finset.sum_le_sum fun i _ => hGle i
      _ = (n : ℝ≥0∞) * (ENNReal.ofReal C₁ * W) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal ((n : ℝ) * C₁) * W := by
          rw [← ENNReal.ofReal_natCast (n := n), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
  have hMsumtop : Msum ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWtop) hMsumle
  -- 磨光
  set e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hedef
  have hepos : ∀ k : ℕ, 0 < e k := by
    intro k
    simp only [hedef]
    positivity
  have he0 : Filter.Tendsto e Filter.atTop (𝓝 0) := by
    rw [hedef]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  set v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k => mollify (n := n) (e k) (hepos k) u₁ with hvdef
  have hvcd : ∀ k : ℕ, ContDiff ℝ (↑(⊤ : ℕ∞)) (v k) := by
    intro k
    rw [hvdef]
    exact mollify_contDiff hLI (e k) (hepos k)
  have hvcd1 : ∀ k : ℕ, ContDiff ℝ 1 (v k) := fun k => (hvcd k).of_le (by simp)
  -- 梯度半范数的一致界
  have hgradk : ∀ k : ℕ, eLpNorm (fun x => ‖fderiv ℝ (v k) x‖) (ENNReal.ofReal p) volume
      ≤ Msum := by
    intro k
    have h1 := sobolevIneq.eLpNorm_gradNorm_le_sum_iterDeriv (μ := volume)
      (p := ENNReal.ofReal p) hpe1 (hvcd k)
    calc eLpNorm (sobolevIneq.gradNorm (v k)) (ENNReal.ofReal p) volume
        ≤ ∑ i : Fin n, eLpNorm (iterDeriv (v k) [i]) (ENNReal.ofReal p) volume := h1
      _ ≤ ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hvdef]
          rw [approx_iterDeriv_mollify [i] (hGspec i) (e k) (hepos k)]
          exact lpTools_eLpNorm_mollify_le (e k) (hepos k) hpe1 hpetop (hGmem i)
  have hgradktop : ∀ k : ℕ,
      eLpNorm (fun x => ‖fderiv ℝ (v k) x‖) (ENNReal.ofReal p) volume ≠ ⊤ :=
    fun k => ne_top_of_le_ne_top hMsumtop (hgradk k)
  -- 总的一致界
  set Sbound : ℝ := (gns.holderConst n p + 2 * gns.morreyConst n p) * K * W.toReal with hSdef
  have hSnn : 0 ≤ Sbound := by
    rw [hSdef]
    have := ENNReal.toReal_nonneg (a := W)
    positivity
  have hPW : ∀ k : ℕ, eLpNorm (v k) (ENNReal.ofReal p) volume +
      eLpNorm (fun x => ‖fderiv ℝ (v k) x‖) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal K * W := by
    intro k
    have h1 : eLpNorm (v k) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C₁ * W := by
      rw [hvdef]
      exact (lpTools_eLpNorm_mollify_le (e k) (hepos k) hpe1 hpetop hMemu).trans hule
    calc eLpNorm (v k) (ENNReal.ofReal p) volume +
          eLpNorm (fun x => ‖fderiv ℝ (v k) x‖) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal C₁ * W + ENNReal.ofReal ((n : ℝ) * C₁) * W :=
          add_le_add h1 ((hgradk k).trans hMsumle)
      _ = ENNReal.ofReal K * W := by
          rw [hKdef, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          have hcc : C₁ + (n : ℝ) * C₁ = ((n : ℝ) + 1) * C₁ := by ring
          rw [hcc]
  -- 逐点一致界
  have hbdd : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)), |v k x| ≤ Sbound := by
    intro k x
    have h1 := gns.supNorm_le hn hnp (hvcd1 k) x
    have h2 : ENNReal.ofReal |v k x| ≤ ENNReal.ofReal (2 * gns.morreyConst n p) *
        (ENNReal.ofReal K * W) :=
      h1.trans (mul_le_mul_of_nonneg_left (hPW k) (by positivity))
    have h2' : ENNReal.ofReal |v k x| ≤
        ENNReal.ofReal (2 * gns.morreyConst n p * K) * W := by
      calc ENNReal.ofReal |v k x|
          ≤ ENNReal.ofReal (2 * gns.morreyConst n p) * (ENNReal.ofReal K * W) := h2
        _ = ENNReal.ofReal (2 * gns.morreyConst n p * K) * W := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have h3 : |v k x| ≤ (ENNReal.ofReal (2 * gns.morreyConst n p * K) * W).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWtop)).mp h2'
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3
    have h4 : 2 * gns.morreyConst n p * K * W.toReal ≤ Sbound := by
      rw [hSdef]
      have hWr : 0 ≤ W.toReal := ENNReal.toReal_nonneg
      nlinarith [hhc, hmc, hKnn, hWr, mul_nonneg (mul_nonneg hKnn hWr) hhc]
    nlinarith [h3, h4]
  -- 两两一致界
  have hhold : ∀ (k : ℕ) (x y : EuclideanSpace ℝ (Fin n)),
      |v k x - v k y| ≤ Sbound * ‖x - y‖ ^ sobolevIneq.morreyExponent n p := by
    intro k x y
    rcases eq_or_ne x y with rfl | hxy
    · rw [sub_self, abs_zero, sub_self, norm_zero,
        Real.zero_rpow hγ.ne', mul_zero]
    · have h1 := gns.abs_sub_le_holderConst hn hnp (hvcd1 k) (hgradktop k) x y
      have hMle : (eLpNorm (fun z => ‖fderiv ℝ (v k) z‖) (ENNReal.ofReal p) volume).toReal
          ≤ ((n : ℝ) * C₁) * W.toReal := by
        have h2 := ENNReal.toReal_mono hMsumtop (hgradk k)
        have h2b : Msum.toReal ≤ ((n : ℝ) * C₁) * W.toReal := by
          calc Msum.toReal ≤ (ENNReal.ofReal ((n : ℝ) * C₁) * W).toReal :=
                ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWtop) hMsumle
            _ = ((n : ℝ) * C₁) * W.toReal := by
                rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        linarith
      have h3 : gns.holderConst n p * ‖x - y‖ ^ sobolevIneq.morreyExponent n p *
            (eLpNorm (fun z => ‖fderiv ℝ (v k) z‖) (ENNReal.ofReal p) volume).toReal
          ≤ gns.holderConst n p * ‖x - y‖ ^ sobolevIneq.morreyExponent n p *
            (((n : ℝ) * C₁) * W.toReal) := by
        gcongr
      have h4 : gns.holderConst n p * ‖x - y‖ ^ sobolevIneq.morreyExponent n p *
            (((n : ℝ) * C₁) * W.toReal)
          ≤ Sbound * ‖x - y‖ ^ sobolevIneq.morreyExponent n p := by
        rw [hSdef]
        have hWr : 0 ≤ W.toReal := ENNReal.toReal_nonneg
        have hxyn : 0 ≤ ‖x - y‖ ^ sobolevIneq.morreyExponent n p :=
          Real.rpow_nonneg (norm_nonneg _) _
        have hcoef : gns.holderConst n p * ((n : ℝ) * C₁) * W.toReal
            ≤ (gns.holderConst n p + 2 * gns.morreyConst n p) * K * W.toReal := by
          have h1 : gns.holderConst n p ≤ gns.holderConst n p + 2 * gns.morreyConst n p := by
            linarith [mul_nonneg hmc (show (0:ℝ) ≤ 2 by norm_num)]
          have h2 : (n : ℝ) * C₁ ≤ K := by
            rw [hKdef]; nlinarith [hC₁, Nat.cast_nonneg (α := ℝ) n]
          have h3 : gns.holderConst n p * ((n : ℝ) * C₁) * W.toReal
              ≤ (gns.holderConst n p + 2 * gns.morreyConst n p) * K * W.toReal := by
            have h4 : gns.holderConst n p * ((n : ℝ) * C₁) ≤
                (gns.holderConst n p + 2 * gns.morreyConst n p) * K := by
              nlinarith [h1, h2, hhc, hmc, hC₁, hKnn,
                Nat.cast_nonneg (α := ℝ) n, mul_nonneg hhc hKnn]
            calc gns.holderConst n p * ((n : ℝ) * C₁) * W.toReal
                ≤ ((gns.holderConst n p + 2 * gns.morreyConst n p) * K) * W.toReal := by
                  exact mul_le_mul_of_nonneg_right h4 hWr
              _ = (gns.holderConst n p + 2 * gns.morreyConst n p) * K * W.toReal := by ring
          exact h3
        calc gns.holderConst n p * ‖x - y‖ ^ sobolevIneq.morreyExponent n p *
              (((n : ℝ) * C₁) * W.toReal)
            = (gns.holderConst n p * ((n : ℝ) * C₁) * W.toReal) *
              ‖x - y‖ ^ sobolevIneq.morreyExponent n p := by ring
          _ ≤ ((gns.holderConst n p + 2 * gns.morreyConst n p) * K * W.toReal) *
              ‖x - y‖ ^ sobolevIneq.morreyExponent n p :=
              mul_le_mul_of_nonneg_right hcoef hxyn
          _ = (gns.holderConst n p + 2 * gns.morreyConst n p) * K * W.toReal *
              ‖x - y‖ ^ sobolevIneq.morreyExponent n p := by ring
      calc |v k x - v k y|
          ≤ gns.holderConst n p * ‖x - y‖ ^ sobolevIneq.morreyExponent n p *
            (eLpNorm (fun z => ‖fderiv ℝ (v k) z‖) (ENNReal.ofReal p) volume).toReal := h1
        _ ≤ gns.holderConst n p * ‖x - y‖ ^ sobolevIneq.morreyExponent n p *
            (((n : ℝ) * C₁) * W.toReal) := h3
        _ ≤ Sbound * ‖x - y‖ ^ sobolevIneq.morreyExponent n p := h4
  -- 用 `limsup` 构造代表
  set u' : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => Filter.limsup (fun k => v k x) Filter.atTop with hu'def
  have hu'bdd : ∀ x : EuclideanSpace ℝ (Fin n), |u' x| ≤ Sbound := by
    intro x
    rw [hu'def]
    exact abs_limsup_le (fun k => hbdd k x)
  have hu'hold : ∀ x y : EuclideanSpace ℝ (Fin n),
      |u' x - u' y| ≤ Sbound * ‖x - y‖ ^ sobolevIneq.morreyExponent n p := by
    intro x y
    rw [hu'def]
    refine abs_limsup_sub_le ?_ ?_ ?_ ?_ (fun k => hhold k x y)
    · exact Filter.isBoundedUnder_of ⟨Sbound, fun k => (abs_le.mp (hbdd k x)).2⟩
    · refine ⟨-Sbound, fun a ha => ?_⟩
      have h1 : ∀ᶠ k in (Filter.atTop : Filter ℕ), v k x ≤ a := Filter.eventually_map.mp ha
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h1
      exact le_trans (abs_le.mp (hbdd N x)).1 (hN N le_rfl)
    · exact Filter.isBoundedUnder_of ⟨Sbound, fun k => (abs_le.mp (hbdd k y)).2⟩
    · refine ⟨-Sbound, fun a ha => ?_⟩
      have h1 : ∀ᶠ k in (Filter.atTop : Filter ℕ), v k y ≤ a := Filter.eventually_map.mp ha
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h1
      exact le_trans (abs_le.mp (hbdd N y)).1 (hN N le_rfl)
  have hu'ae : u' =ᵐ[volume] u₁ := by
    have h := mollify_ae_tendsto hLI hepos he0
    filter_upwards [h] with x hx
    rw [hu'def]
    exact hx.limsup_eq
  refine ⟨u', ?_, ?_, ?_, ?_⟩
  · -- `u' = u` a.e. on `U`
    have h1 : u' =ᵐ[volume.restrict U] u₁ := ae_mono Measure.restrict_le_self hu'ae
    have h2 : u₁ =ᵐ[volume.restrict U] u := by
      refine ae_eq_restrict_of_forall_mem ?_ ?_ (fun x hx => hagree x hx)
      · exact hMemu.aestronglyMeasurable.restrict
      · obtain ⟨g, hg, hgm⟩ := hu [] (by simp)
        rw [show g = u from hg] at hgm
        exact hgm.aestronglyMeasurable
    exact h1.trans h2
  · -- H"older 连续
    refine ⟨Sbound, hSnn, fun x _ y _ => hu'hold x y⟩
  · -- 一致范数估计
    have hcoef : ENNReal.ofReal ((gns.holderConst n p + 2 * gns.morreyConst n p) * K) * W
        = ENNReal.ofReal Sbound := by
      have h1 : ENNReal.ofReal ((gns.holderConst n p + 2 * gns.morreyConst n p) * K) * W
          = ENNReal.ofReal ((gns.holderConst n p + 2 * gns.morreyConst n p) * K) *
            ENNReal.ofReal W.toReal := by
        rw [ENNReal.ofReal_toReal hWtop]
      rw [h1, ← ENNReal.ofReal_mul (by positivity), hSdef]
    rw [supNormOn]
    refine iSup_le (fun x => ?_)
    calc ENNReal.ofReal |u' x.1| ≤ ENNReal.ofReal Sbound := ENNReal.ofReal_le_ofReal (hu'bdd x.1)
      _ = ENNReal.ofReal ((gns.holderConst n p + 2 * gns.morreyConst n p) * K) * W := hcoef.symm
  · -- H"older 半范数估计
    have hcoef : ENNReal.ofReal ((gns.holderConst n p + 2 * gns.morreyConst n p) * K) * W
        = ENNReal.ofReal Sbound := by
      have h1 : ENNReal.ofReal ((gns.holderConst n p + 2 * gns.morreyConst n p) * K) * W
          = ENNReal.ofReal ((gns.holderConst n p + 2 * gns.morreyConst n p) * K) *
            ENNReal.ofReal W.toReal := by
        rw [ENNReal.ofReal_toReal hWtop]
      rw [h1, ← ENNReal.ofReal_mul (by positivity), hSdef]
    rw [holderSeminorm]
    refine sSup_le (fun a ha => ?_)
    obtain ⟨r, hr, rfl⟩ := ha
    obtain ⟨x, -, y, -, hxy, rfl⟩ := hr
    have hd : 0 < ‖x - y‖ ^ sobolevIneq.morreyExponent n p :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
    have h1 : |u' x - u' y| / ‖x - y‖ ^ sobolevIneq.morreyExponent n p ≤ Sbound := by
      rw [div_le_iff₀ hd]
      exact hu'hold x y
    calc ENNReal.ofReal (|u' x - u' y| / ‖x - y‖ ^ sobolevIneq.morreyExponent n p)
        ≤ ENNReal.ofReal Sbound := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal ((gns.holderConst n p + 2 * gns.morreyConst n p) * K) * W := hcoef.symm

/-- **球上的平均估计（局部 `Lᵖ` 半范数版）**。

`∫_{B(c,ρ)} |v(c)-v(z)| dz ≤ C ρ^{n+γ} ‖Dv‖_{L^p(S)}`，只要 `B(c,ρ) ⊆ S`。

这是 `gns.ball_integral_estimate` 的局部化：原证明中用到的球都是 `B(c,tρ)`（`t ≤ 1`），
都在 `B(c,ρ) ⊆ S` 内，故只需 `v` 的梯度在 `S` 上的 `L^p` 半范数。 -/
theorem ballAvgEstimateRestrict {n : ℕ} {p : ℝ} (hn : 0 < n) (hnp : (n : ℝ) < p)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v)
    (c : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Metric.ball c ρ ⊆ S) :
    ∫⁻ z in Metric.ball c ρ, ENNReal.ofReal |v c - v z|
      ≤ ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
            ρ ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) *
          eLpNorm (fun z => ‖fderiv ℝ v z‖) (ENNReal.ofReal p) (volume.restrict S) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p := lt_trans hn0 hnp
  have hp1 : (1 : ℝ) < p := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hq0 : (0 : ℝ) < 1 - 1 / p := by
    have h : 1 / p < 1 := by rw [div_lt_one hp0]; linarith
    linarith
  have ha : (0 : ℝ) < gns.ballConst n := gns.ballConst_pos n
  have hGcont : Continuous fun w : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ v w‖ :=
    continuous_norm.comp (hv.continuous_fderiv one_ne_zero)
  set M : ℝ≥0∞ :=
    eLpNorm (fun z => ‖fderiv ℝ v z‖) (ENNReal.ofReal p) (volume.restrict S) with hMdef
  set a : ℝ := gns.ballConst n with hadef
  set G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun w => ENNReal.ofReal ‖fderiv ℝ v w‖
    with hGdef
  have hGmeas : Measurable G := hGcont.measurable.ennreal_ofReal
  -- 第一步：逐点线段估计 + 积分单调
  have hstep1 : ∫⁻ z in Metric.ball c ρ, ENNReal.ofReal |v c - v z|
      ≤ ∫⁻ z in Metric.ball c ρ, ∫⁻ t in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (‖fderiv ℝ v (c + t • (z - c))‖ * ‖z - c‖) := by
    refine lintegral_mono fun z => ?_
    simpa only [abs_sub_comm] using gns.ofReal_abs_sub_le_lintegral hv c z
  -- 第二步：Tonelli 交换
  have hstep2 : ∫⁻ z in Metric.ball c ρ, ∫⁻ t in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (‖fderiv ℝ v (c + t • (z - c))‖ * ‖z - c‖)
      = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ z in Metric.ball c ρ,
        ENNReal.ofReal (‖fderiv ℝ v (c + t • (z - c))‖ * ‖z - c‖) := by
    have hcont : Measurable fun w : EuclideanSpace ℝ (Fin n) × ℝ =>
        ENNReal.ofReal (‖fderiv ℝ v (c + w.2 • (w.1 - c))‖ * ‖w.1 - c‖) := by
      have h1 : Continuous fun w : EuclideanSpace ℝ (Fin n) × ℝ => c + w.2 • (w.1 - c) := by
        fun_prop
      have h2 : Continuous fun w : EuclideanSpace ℝ (Fin n) × ℝ => ‖w.1 - c‖ := by fun_prop
      exact (((hv.continuous_fderiv one_ne_zero).comp h1).norm.mul h2).measurable.ennreal_ofReal
    have hle : (volume.restrict (Metric.ball c ρ)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))
        ≤ volume.prod volume :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    exact lintegral_lintegral_swap (μ := volume.restrict (Metric.ball c ρ))
      (ν := volume.restrict (Set.Ioc (0 : ℝ) 1)) (hcont.aemeasurable.mono_measure hle)
  -- 第三步：固定 `t` 的界
  have hstep3 : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ∫⁻ z in Metric.ball c ρ, ENNReal.ofReal (‖fderiv ℝ v (c + t • (z - c))‖ * ‖z - c‖)
        ≤ ENNReal.ofReal (ρ ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p)) *
            ENNReal.ofReal (t ^ (-((n : ℝ) / p))) * M := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hpath : Continuous fun z : EuclideanSpace ℝ (Fin n) => c + t • (z - c) := by fun_prop
    have hfd : Continuous fun z : EuclideanSpace ℝ (Fin n) => fderiv ℝ v (c + t • (z - c)) :=
      (hv.continuous_fderiv one_ne_zero).comp hpath
    have hfm : Measurable fun z : EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal ‖fderiv ℝ v (c + t • (z - c))‖ :=
      hfd.norm.measurable.ennreal_ofReal
    -- (i) 提出 `‖z-c‖ ≤ ρ`
    have h1 : ∫⁻ z in Metric.ball c ρ,
          ENNReal.ofReal (‖fderiv ℝ v (c + t • (z - c))‖ * ‖z - c‖)
        ≤ (∫⁻ z in Metric.ball c ρ, ENNReal.ofReal ‖fderiv ℝ v (c + t • (z - c))‖) *
            ENNReal.ofReal ρ := by
      rw [← lintegral_mul_const _ hfm]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [ENNReal.ofReal_mul (norm_nonneg _)]
      gcongr
      rw [← dist_eq_norm]
      exact le_of_lt hz
    -- (ii) 相似变换
    have h2 : (∫⁻ z in Metric.ball c ρ, ENNReal.ofReal ‖fderiv ℝ v (c + t • (z - c))‖)
        = ENNReal.ofReal ((t ^ n)⁻¹) * ∫⁻ w in Metric.ball c (t * ρ), G w :=
      gns.lintegral_ball_change (F := G) ht0 hGmeas
    -- (iii) 球上 Hölder
    have h3 : ∫⁻ w in Metric.ball c (t * ρ), G w
        ≤ M * (volume (Metric.ball c (t * ρ))) ^ (1 - 1 / p) := by
      have hhm := gns.lintegral_le_eLpNorm_mul_rpow_volume
        (s := Metric.ball c (t * ρ)) (f := fun w => ‖fderiv ℝ v w‖) hp1 hGcont.aemeasurable
      calc ∫⁻ w in Metric.ball c (t * ρ), G w
          = ∫⁻ w in Metric.ball c (t * ρ), ‖(fun w => ‖fderiv ℝ v w‖) w‖ₑ := by
            refine lintegral_congr fun w => ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
        _ ≤ eLpNorm (fun w => ‖fderiv ℝ v w‖) (ENNReal.ofReal p)
              (volume.restrict (Metric.ball c (t * ρ))) *
              (volume (Metric.ball c (t * ρ))) ^ (1 - 1 / p) := hhm
        _ ≤ M * (volume (Metric.ball c (t * ρ))) ^ (1 - 1 / p) := by
            have hble : eLpNorm (fun w => ‖fderiv ℝ v w‖) (ENNReal.ofReal p)
                (volume.restrict (Metric.ball c (t * ρ))) ≤ M := by
              rw [hMdef]
              exact eLpNorm_mono_measure _
                (Measure.restrict_mono_set volume
                  ((Metric.ball_subset_ball (by simpa using mul_le_mul_of_nonneg_right ht.2 hρ.le)).trans hS))
            exact mul_le_mul_left hble _
    have hvol : volume (Metric.ball c (t * ρ)) = ENNReal.ofReal ((t * ρ) ^ n * a) := by
      rw [gns.volume_ball_eq hn (by positivity : (0 : ℝ) ≤ t * ρ), hadef]
    calc ∫⁻ z in Metric.ball c ρ,
          ENNReal.ofReal (‖fderiv ℝ v (c + t • (z - c))‖ * ‖z - c‖)
        ≤ (∫⁻ z in Metric.ball c ρ, ENNReal.ofReal ‖fderiv ℝ v (c + t • (z - c))‖) *
            ENNReal.ofReal ρ := h1
      _ = (ENNReal.ofReal ((t ^ n)⁻¹) * ∫⁻ w in Metric.ball c (t * ρ), G w) *
            ENNReal.ofReal ρ := by rw [h2]
      _ ≤ (ENNReal.ofReal ((t ^ n)⁻¹) *
            (M * (volume (Metric.ball c (t * ρ))) ^ (1 - 1 / p))) *
            ENNReal.ofReal ρ := by gcongr
      _ = ENNReal.ofReal (ρ ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p)) *
            ENNReal.ofReal (t ^ (-((n : ℝ) / p))) * M := by
          rw [hvol, ENNReal.ofReal_rpow_of_nonneg (by positivity) (le_of_lt hq0)]
          have hre := gns.rpow_identity (n := n) ht0 hρ ha hp0
          calc ENNReal.ofReal ((t ^ n)⁻¹) *
                (M * ENNReal.ofReal (((t * ρ) ^ n * a) ^ (1 - 1 / p))) * ENNReal.ofReal ρ
              = (ENNReal.ofReal ((t ^ n)⁻¹) *
                  ENNReal.ofReal (((t * ρ) ^ n * a) ^ (1 - 1 / p)) * ENNReal.ofReal ρ) * M := by
                ring
            _ = ENNReal.ofReal (((t ^ n)⁻¹ * (((t * ρ) ^ n * a) ^ (1 - 1 / p))) * ρ) * M := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            _ = ENNReal.ofReal (t ^ (-((n : ℝ) / p)) *
                  (ρ ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p))) * M := by rw [hre]
            _ = ENNReal.ofReal (ρ ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p)) *
                  ENNReal.ofReal (t ^ (-((n : ℝ) / p))) * M := by
                rw [ENNReal.ofReal_mul (by positivity)]
                ring
  -- 第四步：对 `t` 积分
  have hstep4 : ∫⁻ t in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (ρ ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p)) *
          ENNReal.ofReal (t ^ (-((n : ℝ) / p))) * M
      = ENNReal.ofReal (p / (p - (n : ℝ)) * a ^ (1 - 1 / p) *
          ρ ^ ((n : ℝ) * (1 - 1 / p) + 1)) * M := by
    have hs : -1 < -((n : ℝ) / p) := by
      have h : (n : ℝ) / p < 1 := by rw [div_lt_one hp0]; linarith
      linarith
    have hmeas : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (-((n : ℝ) / p))) := by fun_prop
    have hsplit : ∫⁻ t in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (ρ ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p)) *
            ENNReal.ofReal (t ^ (-((n : ℝ) / p))) * M
        = (ENNReal.ofReal (ρ ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p)) * M) *
            ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-((n : ℝ) / p))) := by
      rw [← lintegral_const_mul _ hmeas]
      refine lintegral_congr fun t => ?_
      ring
    rw [hsplit, gns.lintegral_rpow_Ioc hs]
    have hcoef : (1 : ℝ) / (-((n : ℝ) / p) + 1) = p / (p - (n : ℝ)) := by
      have h1 : -((n : ℝ) / p) + 1 = (p - (n : ℝ)) / p := by
        field_simp
        ring
      rw [h1, one_div_div]
    rw [hcoef]
    rw [show (ENNReal.ofReal (ρ ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p)) * M) *
          ENNReal.ofReal (p / (p - (n : ℝ)))
        = (ENNReal.ofReal (ρ ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p)) *
            ENNReal.ofReal (p / (p - (n : ℝ)))) * M from by ring]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  calc ∫⁻ z in Metric.ball c ρ, ENNReal.ofReal |v c - v z|
      ≤ ∫⁻ z in Metric.ball c ρ, ∫⁻ t in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (‖fderiv ℝ v (c + t • (z - c))‖ * ‖z - c‖) := hstep1
    _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ z in Metric.ball c ρ,
          ENNReal.ofReal (‖fderiv ℝ v (c + t • (z - c))‖ * ‖z - c‖) := hstep2
    _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (ρ ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p)) *
            ENNReal.ofReal (t ^ (-((n : ℝ) / p))) * M := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hstep3 t ht
    _ = ENNReal.ofReal (p / (p - (n : ℝ)) * a ^ (1 - 1 / p) *
          ρ ^ ((n : ℝ) * (1 - 1 / p) + 1)) * M := hstep4
    _ = ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
          ρ ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) * M := by
        have hexp : (n : ℝ) * (1 - 1 / p) + 1 = (n : ℝ) + sobolevIneq.morreyExponent n p := by
          rw [sobolevIneq.morreyExponent]; ring
        rw [hadef, hexp]


/-- **两中心振荡估计（局部 `Lᵖ` 半范数版）**。

若 `B(c,d) ⊆ S`、`B(w,2d) ⊆ S`（`d = ‖c-w‖ > 0`），则

`|v(c) - v(w)| ≤ C d^γ ‖Dv‖_{L^p(S)}`（`γ = 1 - n/p`）。

与 `gns.abs_sub_le_holderConst` 的证明逐行相同，只把全局 `L^p` 半范数换成 `S` 上的
（两个球都在 `S` 内，故 `ballAvgEstimateRestrict` 可用）。 -/
theorem twoCenterEstimateRestrict {n : ℕ} {p : ℝ} (hn : 0 < n) (hnp : (n : ℝ) < p)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v)
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hM : eLpNorm (fun z => ‖fderiv ℝ v z‖) (ENNReal.ofReal p) (volume.restrict S) ≠ ⊤)
    (c w : EuclideanSpace ℝ (Fin n)) (hcw : c ≠ w)
    (hcS : Metric.ball c ‖c - w‖ ⊆ S) (hwS : Metric.ball w (2 * ‖c - w‖) ⊆ S) :
    |v c - v w| ≤
      gns.holderConst n p * ‖c - w‖ ^ sobolevIneq.morreyExponent n p *
        (eLpNorm (fun z => ‖fderiv ℝ v z‖) (ENNReal.ofReal p) (volume.restrict S)).toReal := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p := lt_trans hn0 hnp
  have ha : (0 : ℝ) < gns.ballConst n := gns.ballConst_pos n
  have hγ : 0 < sobolevIneq.morreyExponent n p := sobolevIneq.morreyExponent_pos hn0 hnp
  set M : ℝ≥0∞ :=
    eLpNorm (fun z => ‖fderiv ℝ v z‖) (ENNReal.ofReal p) (volume.restrict S) with hMdef
  have hM' : M ≠ ⊤ := by rw [hMdef]; exact hM
  set r : ℝ := ‖c - w‖ with hrdef
  have hr : 0 < r := by rw [hrdef]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hcw)
  have hdist : dist c w = r := by rw [dist_eq_norm, hrdef]
  have hcS' : Metric.ball c r ⊆ S := by rw [hrdef]; exact hcS
  have hwS' : Metric.ball w (2 * r) ⊆ S := by rw [hrdef]; exact hwS
  have hsub : Metric.ball c r ⊆ Metric.ball w (2 * r) := by
    intro z hz
    simp only [Metric.mem_ball] at hz ⊢
    have h1 : dist z w ≤ dist z c + dist c w := dist_triangle _ _ _
    rw [hdist] at h1
    linarith
  have hvolx : volume (Metric.ball c r) = ENNReal.ofReal (r ^ n * gns.ballConst n) :=
    gns.volume_ball_eq hn hr.le
  have key : ENNReal.ofReal (|v c - v w| * (r ^ n * gns.ballConst n))
      ≤ ENNReal.ofReal (gns.morreyConst n p *
          (1 + 2 ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) *
          r ^ sobolevIneq.morreyExponent n p * (r ^ n * gns.ballConst n)) * M := by
    have e1 : ∫⁻ z in Metric.ball c r, ENNReal.ofReal |v c - v w|
        = ENNReal.ofReal (|v c - v w| * (r ^ n * gns.ballConst n)) := by
      rw [lintegral_const, Measure.restrict_apply_univ, hvolx, ENNReal.ofReal_mul (abs_nonneg _)]
    have e2 : ∫⁻ z in Metric.ball c r, ENNReal.ofReal |v c - v w|
        ≤ ∫⁻ z in Metric.ball c r,
            (ENNReal.ofReal |v c - v z| + ENNReal.ofReal |v z - v w|) := by
      refine lintegral_mono fun z => ?_
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsplit : v c - v w = (v c - v z) + (v z - v w) := by ring
      rw [hsplit]
      exact abs_add_le _ _
    have hmeas1 : Measurable fun z : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal |v c - v z| :=
      (continuous_const.sub hv.continuous).abs.measurable.ennreal_ofReal
    have e3 : ∫⁻ z in Metric.ball c r,
          (ENNReal.ofReal |v c - v z| + ENNReal.ofReal |v z - v w|)
        = (∫⁻ z in Metric.ball c r, ENNReal.ofReal |v c - v z|) +
          (∫⁻ z in Metric.ball c r, ENNReal.ofReal |v z - v w|) :=
      lintegral_add_left hmeas1 _
    have b1 : ∫⁻ z in Metric.ball c r, ENNReal.ofReal |v c - v z|
        ≤ ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
            r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) * M := by
      rw [hMdef]
      exact ballAvgEstimateRestrict hn hnp hv c hr hcS'
    have b2 : ∫⁻ z in Metric.ball c r, ENNReal.ofReal |v z - v w|
        ≤ ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
            (2 * r) ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) * M := by
      have hmono : ∫⁻ z in Metric.ball c r, ENNReal.ofReal |v z - v w|
          ≤ ∫⁻ z in Metric.ball w (2 * r), ENNReal.ofReal |v z - v w| :=
        lintegral_mono' (Measure.restrict_mono_set volume hsub) le_rfl
      have hEq : ∫⁻ z in Metric.ball w (2 * r), ENNReal.ofReal |v z - v w|
          = ∫⁻ z in Metric.ball w (2 * r), ENNReal.ofReal |v w - v z| :=
        lintegral_congr fun z => by rw [abs_sub_comm]
      have h2 := ballAvgEstimateRestrict hn hnp hv w (by linarith : (0 : ℝ) < 2 * r) hwS'
      calc ∫⁻ z in Metric.ball c r, ENNReal.ofReal |v z - v w|
          ≤ ∫⁻ z in Metric.ball w (2 * r), ENNReal.ofReal |v z - v w| := hmono
        _ = ∫⁻ z in Metric.ball w (2 * r), ENNReal.ofReal |v w - v z| := hEq
        _ ≤ ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
              (2 * r) ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) * M := by
            simpa only [hMdef] using h2
    have bsum : ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
            r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) * M +
        ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
            (2 * r) ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) * M
      = ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
            r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p) *
            (1 + 2 ^ ((n : ℝ) + sobolevIneq.morreyExponent n p))) * M := by
        have hAB : p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
              r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p) +
            p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
              (2 * r) ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)
            = p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
              r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p) *
              (1 + 2 ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) := by
          rw [Real.mul_rpow (by norm_num) hr.le]
          ring
        rw [← add_mul]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), hAB]
    have hcoef : p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
          r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p) *
          (1 + 2 ^ ((n : ℝ) + sobolevIneq.morreyExponent n p))
        = gns.morreyConst n p * (1 + 2 ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) *
          r ^ sobolevIneq.morreyExponent n p * (r ^ n * gns.ballConst n) := by
      have h1 : p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p)
          = gns.morreyConst n p * gns.ballConst n :=
        gns.morreyConst_mul_ballConst
      have h2 : r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)
          = r ^ n * r ^ sobolevIneq.morreyExponent n p := by
        rw [Real.rpow_add hr, Real.rpow_natCast]
      rw [h1, h2]
      ring
    calc ENNReal.ofReal (|v c - v w| * (r ^ n * gns.ballConst n))
        = ∫⁻ z in Metric.ball c r, ENNReal.ofReal |v c - v w| := e1.symm
      _ ≤ ∫⁻ z in Metric.ball c r,
            (ENNReal.ofReal |v c - v z| + ENNReal.ofReal |v z - v w|) := e2
      _ = (∫⁻ z in Metric.ball c r, ENNReal.ofReal |v c - v z|) +
          (∫⁻ z in Metric.ball c r, ENNReal.ofReal |v z - v w|) := e3
      _ ≤ ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
              r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) * M +
          ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
              (2 * r) ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) * M :=
          add_le_add b1 b2
      _ = ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
            r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p) *
            (1 + 2 ^ ((n : ℝ) + sobolevIneq.morreyExponent n p))) * M := bsum
      _ = ENNReal.ofReal (gns.morreyConst n p *
            (1 + 2 ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) *
            r ^ sobolevIneq.morreyExponent n p * (r ^ n * gns.ballConst n)) * M := by
          rw [hcoef]
  have hpos : 0 < r ^ n * gns.ballConst n := by positivity
  have hkey : ENNReal.ofReal (gns.morreyConst n p *
        (1 + 2 ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) *
        r ^ sobolevIneq.morreyExponent n p * (r ^ n * gns.ballConst n)) * M
      = ENNReal.ofReal (gns.holderConst n p * r ^ sobolevIneq.morreyExponent n p *
          (r ^ n * gns.ballConst n) * M.toReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hM']
    rw [← ENNReal.ofReal_mul (by have h := gns.morreyConst_pos hp0 hnp; positivity)]
    congr 1
  rw [hkey] at key
  have hreal : |v c - v w| * (r ^ n * gns.ballConst n)
      ≤ gns.holderConst n p * r ^ sobolevIneq.morreyExponent n p *
        (r ^ n * gns.ballConst n) * M.toReal :=
    (ENNReal.ofReal_le_ofReal_iff (by have h := gns.holderConst_pos hp0 hnp; positivity)).mp key
  have hfin : |v c - v w| ≤
      gns.holderConst n p * r ^ sobolevIneq.morreyExponent n p * M.toReal := by
    have hre : gns.holderConst n p * r ^ sobolevIneq.morreyExponent n p *
        (r ^ n * gns.ballConst n) * M.toReal
        = (gns.holderConst n p * r ^ sobolevIneq.morreyExponent n p * M.toReal) *
          (r ^ n * gns.ballConst n) := by ring
    rw [hre] at hreal
    exact le_of_mul_le_mul_right hreal hpos
  rw [hrdef] at hfin
  exact hfin


/-- **球内的两两振荡估计（局部 `Lᵖ` 半范数版）**。

若 `y, z ∈ B(x,r)`，则 `|v(y) - v(z)| ≤ 8C ‖y-z‖^γ ‖Dv‖_{L^p(B(x,3r/2))}`（`γ = 1 - n/p`）。

证明：把线段 `[y,z]` 八等分。每一小段 `[p_k, p_{k+1}]` 上，两点间的振荡由
`twoCenterEstimateRestrict` 控制，而该估计用到的球
`B(p_k, ‖p_k - p_{k+1}‖)` 与 `B(p_{k+1}, 2‖p_k - p_{k+1}‖)` 都在 `B(x, 3r/2)` 内
（因为 `|p_k - x| < r` 且 `‖p_k - p_{k+1}‖ = ‖y-z‖/8 ≤ r/4`）。
最后对八段求和。 -/
theorem holderPairEstimateRestrict {n : ℕ} {p : ℝ} (hn : 0 < n) (hnp : (n : ℝ) < p)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (hM : eLpNorm (fun z => ‖fderiv ℝ v z‖) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball x (3 * r / 2))) ≠ ⊤)
    {y z : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball x r)
    (hz : z ∈ Metric.ball x r) :
    |v y - v z| ≤
      8 * gns.holderConst n p * ‖y - z‖ ^ sobolevIneq.morreyExponent n p *
        (eLpNorm (fun z => ‖fderiv ℝ v z‖) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x (3 * r / 2)))).toReal := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p := lt_trans hn0 hnp
  have hγ : 0 < sobolevIneq.morreyExponent n p := sobolevIneq.morreyExponent_pos hn0 hnp
  set M : ℝ≥0∞ := eLpNorm (fun z => ‖fderiv ℝ v z‖) (ENNReal.ofReal p)
    (volume.restrict (Metric.ball x (3 * r / 2))) with hMdef
  have hM' : M ≠ ⊤ := by rw [hMdef]; exact hM
  have hMreal : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  rcases eq_or_ne y z with rfl | hyz
  · rw [sub_self, abs_zero, sub_self, norm_zero, Real.zero_rpow hγ.ne']
    simp
  set δ : ℝ := ‖y - z‖ with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
  have hδlt : δ < 2 * r := by
    have h1 : ‖y - z‖ ≤ ‖y - x‖ + ‖x - z‖ := by
      have htri : dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
      rwa [dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
    have h2 : ‖y - x‖ < r := by rw [← dist_eq_norm]; exact hy
    have h3 : ‖x - z‖ < r := by rw [← dist_eq_norm, dist_comm]; exact hz
    rw [hδdef]; linarith
  set pt : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun k => (1 - (k : ℝ) / 8) • y + ((k : ℝ) / 8) • z with hptdef
  have hpt0 : pt 0 = y := by simp [pt]
  have hpt8 : pt 8 = z := by
    simp only [pt]
    norm_num
  have hpx : ∀ k : ℕ, k ≤ 8 → dist (pt k) x < r := by
    intro k hk
    have hk8 : (k : ℝ) ≤ 8 := by exact_mod_cast hk
    have ht1 : (0 : ℝ) ≤ 1 - (k : ℝ) / 8 := by linarith
    have ht2 : (0 : ℝ) ≤ (k : ℝ) / 8 := by positivity
    have hsum : (1 - (k : ℝ) / 8) + (k : ℝ) / 8 = 1 := by ring
    have hx : (1 - (k : ℝ) / 8) • x + ((k : ℝ) / 8) • x = x := by
      rw [← add_smul, hsum, one_smul]
    have hsplit : pt k - x = (1 - (k : ℝ) / 8) • (y - x) + ((k : ℝ) / 8) • (z - x) := by
      calc pt k - x
          = ((1 - (k : ℝ) / 8) • y + ((k : ℝ) / 8) • z) -
              ((1 - (k : ℝ) / 8) • x + ((k : ℝ) / 8) • x) := by
            rw [hx]
        _ = (1 - (k : ℝ) / 8) • (y - x) + ((k : ℝ) / 8) • (z - x) := by
            rw [smul_sub, smul_sub]
            abel
    rw [dist_eq_norm, hsplit]
    have h1 : ‖(1 - (k : ℝ) / 8) • (y - x)‖ = (1 - (k : ℝ) / 8) * ‖y - x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht1]
    have h2 : ‖((k : ℝ) / 8) • (z - x)‖ = ((k : ℝ) / 8) * ‖z - x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht2]
    have h3 : ‖y - x‖ < r := by rw [← dist_eq_norm]; exact hy
    have h4 : ‖z - x‖ < r := by rw [← dist_eq_norm]; exact hz
    have hcomb : (1 - (k : ℝ) / 8) * ‖y - x‖ + ((k : ℝ) / 8) * ‖z - x‖
        ≤ max ‖y - x‖ ‖z - x‖ := by
      nlinarith [le_max_left ‖y - x‖ ‖z - x‖, le_max_right ‖y - x‖ ‖z - x‖,
        norm_nonneg (y - x), norm_nonneg (z - x)]
    calc ‖(1 - (k : ℝ) / 8) • (y - x) + ((k : ℝ) / 8) • (z - x)‖
        ≤ ‖(1 - (k : ℝ) / 8) • (y - x)‖ + ‖((k : ℝ) / 8) • (z - x)‖ := norm_add_le _ _
      _ = (1 - (k : ℝ) / 8) * ‖y - x‖ + ((k : ℝ) / 8) * ‖z - x‖ := by rw [h1, h2]
      _ ≤ max ‖y - x‖ ‖z - x‖ := hcomb
      _ < r := max_lt h3 h4
  have hpdiff : ∀ k : ℕ, ‖pt (k + 1) - pt k‖ = δ / 8 := by
    intro k
    have hsub : pt (k + 1) - pt k = (1 / 8 : ℝ) • (z - y) := by
      simp only [pt]
      push_cast
      module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8),
      hδdef, norm_sub_rev]
    ring
  -- 每一小段
  have hpiece : ∀ k : ℕ, k < 8 →
      |v (pt (k + 1)) - v (pt k)|
        ≤ gns.holderConst n p * (δ / 8) ^ sobolevIneq.morreyExponent n p * M.toReal := by
    intro k hk
    have hd : ‖pt k - pt (k + 1)‖ = δ / 8 := by
      rw [norm_sub_rev]; exact hpdiff k
    have hS1 : Metric.ball (pt k) ‖pt k - pt (k + 1)‖ ⊆ Metric.ball x (3 * r / 2) := by
      rw [hd]
      intro u hu
      rw [Metric.mem_ball] at hu ⊢
      have h1 : dist (pt k) x < r := hpx k (by omega)
      have h2 : δ / 8 ≤ r / 4 := by linarith
      have h3 : dist u (pt k) < δ / 8 := hu
      calc dist u x ≤ dist u (pt k) + dist (pt k) x := dist_triangle _ _ _
        _ < δ / 8 + r := by linarith
        _ ≤ r / 4 + r := by linarith
        _ < 3 * r / 2 := by linarith
    have hS2 : Metric.ball (pt (k + 1)) (2 * ‖pt k - pt (k + 1)‖) ⊆
        Metric.ball x (3 * r / 2) := by
      rw [hd]
      intro u hu
      rw [Metric.mem_ball] at hu ⊢
      have h1 : dist (pt (k + 1)) x < r := hpx (k + 1) (by omega)
      have h2 : δ / 4 < r / 2 := by linarith
      have h3 : dist u (pt (k + 1)) < 2 * (δ / 8) := hu
      calc dist u x ≤ dist u (pt (k + 1)) + dist (pt (k + 1)) x := dist_triangle _ _ _
        _ < 2 * (δ / 8) + r := by linarith
        _ < 3 * r / 2 := by linarith
    have hne : pt k ≠ pt (k + 1) := by
      intro hcon
      have h0 : ‖pt k - pt (k + 1)‖ = 0 := by rw [hcon, sub_self, norm_zero]
      rw [hd] at h0
      linarith
    have h := twoCenterEstimateRestrict hn hnp hv hM' (pt k) (pt (k + 1)) hne hS1 hS2
    rw [hd] at h
    rw [abs_sub_comm]
    exact h
  -- 八段求和
  have htel : (∑ k ∈ Finset.range 8, (v (pt (k + 1)) - v (pt k))) = v z - v y := by
    rw [Finset.sum_range_sub (fun k => v (pt k)), hpt0, hpt8]
  have hsum : (∑ k ∈ Finset.range 8, |v (pt (k + 1)) - v (pt k)|)
      ≤ 8 * (gns.holderConst n p * (δ / 8) ^ sobolevIneq.morreyExponent n p * M.toReal) := by
    calc (∑ k ∈ Finset.range 8, |v (pt (k + 1)) - v (pt k)|)
        ≤ ∑ k ∈ Finset.range 8,
            (gns.holderConst n p * (δ / 8) ^ sobolevIneq.morreyExponent n p * M.toReal) :=
          Finset.sum_le_sum (fun k hk => hpiece k (Finset.mem_range.mp hk))
      _ = 8 * (gns.holderConst n p * (δ / 8) ^ sobolevIneq.morreyExponent n p * M.toReal) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num
  have hδ8 : (δ / 8) ^ sobolevIneq.morreyExponent n p ≤ δ ^ sobolevIneq.morreyExponent n p := by
    refine Real.rpow_le_rpow (by positivity) (by linarith) hγ.le
  have hch : 8 * (gns.holderConst n p * (δ / 8) ^ sobolevIneq.morreyExponent n p * M.toReal)
      ≤ 8 * gns.holderConst n p * δ ^ sobolevIneq.morreyExponent n p * M.toReal := by
    have hc : 0 ≤ gns.holderConst n p := le_of_lt (gns.holderConst_pos hp0 hnp)
    calc 8 * (gns.holderConst n p * (δ / 8) ^ sobolevIneq.morreyExponent n p * M.toReal)
        = (8 * gns.holderConst n p * M.toReal) * (δ / 8) ^ sobolevIneq.morreyExponent n p := by
          ring
      _ ≤ (8 * gns.holderConst n p * M.toReal) * δ ^ sobolevIneq.morreyExponent n p := by
          refine mul_le_mul_of_nonneg_left hδ8 ?_
          positivity
      _ = 8 * gns.holderConst n p * δ ^ sobolevIneq.morreyExponent n p * M.toReal := by ring
  calc |v y - v z| = |v z - v y| := abs_sub_comm _ _
    _ = |∑ k ∈ Finset.range 8, (v (pt (k + 1)) - v (pt k))| := by rw [htel]
    _ ≤ ∑ k ∈ Finset.range 8, |v (pt (k + 1)) - v (pt k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ 8 * (gns.holderConst n p * (δ / 8) ^ sobolevIneq.morreyExponent n p * M.toReal) := hsum
    _ ≤ 8 * gns.holderConst n p * δ ^ sobolevIneq.morreyExponent n p * M.toReal := hch
    _ = 8 * gns.holderConst n p * ‖y - z‖ ^ sobolevIneq.morreyExponent n p * M.toReal := by
        rw [hδdef]


/-- **磨光的局部相容性**：若 `g` 与 `g'` 在 `B(x,2ε)` 上相等，则 `g^ε(x) = g'^ε(x)`。
（磨光核的支撑在 `B(0,2ε)` 内，`molKernel_eq_zero_of_le_dist`。） -/
theorem mollify_congr_of_eq_on_ball {n : ℕ} {g g' : EuclideanSpace ℝ (Fin n) → ℝ}
    {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin n)}
    (h : ∀ y, ‖x - y‖ < 2 * ε → g y = g' y) :
    mollify (n := n) ε hε g x = mollify (n := n) ε hε g' x := by
  simp only [mollify]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : ‖x - y‖ < 2 * ε
  · show molKernel (n := n) ε hε (x - y) * g y = molKernel (n := n) ε hε (x - y) * g' y
    rw [h y hy]
  · show molKernel (n := n) ε hε (x - y) * g y = molKernel (n := n) ε hε (x - y) * g' y
    rw [molKernel_eq_zero_of_le_dist ε hε (le_of_not_gt hy), zero_mul, zero_mul]

/-- **磨光的局部 `Lᵖ` 压缩**：`‖g^ε‖_{L^p(B(c,d))} ≤ ‖g‖_{L^p(B(c,d+2ε))}`。

整体版本 `lpTools_eLpNorm_mollify_le` 只在 `volume` 上给压缩；这里把它局部化到球上：
对 `x ∈ B(c,d)`，`η_ε(x-y) ≠ 0` 迫使 `‖x-y‖ < 2ε`，从而 `y ∈ B(c,d+2ε)`。
证明结构与整体版本相同（逐点 Jensen `lpTools_eLpNorm_mollify_pointwise` + Tonelli）。 -/
theorem localMollifyContraction {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g p volume)
    {ε : ℝ} (hε : 0 < ε) (c : EuclideanSpace ℝ (Fin n)) {d : ℝ} (hd : 0 < d) :
    eLpNorm (mollify (n := n) ε hε g) p (volume.restrict (Metric.ball c d)) ≤
      eLpNorm g p (volume.restrict (Metric.ball c (d + 2 * ε))) := by
  have hr : 1 ≤ p.toReal := by
    have h := ENNReal.toReal_mono hp_top hp
    simpa using h
  have hr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hr
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hloc : LocallyIntegrable g volume := hg.locallyIntegrable hp
  have hmeas : AEStronglyMeasurable (mollify (n := n) ε hε g) volume :=
    (mollify_contDiff hloc ε hε).continuous.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas.restrict,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := volume.restrict (Metric.ball c (d + 2 * ε)))
      hp0 hp_top hg.aestronglyMeasurable.restrict]
  refine ENNReal.rpow_le_rpow ?_ (le_of_lt (one_div_pos.mpr hr0))
  -- 逐点估计 + Tonelli
  have hAEM : AEMeasurable (Function.uncurry (fun x y : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) * ‖g y‖ₑ ^ p.toReal))
      ((volume.restrict (Metric.ball c d)).prod volume) := by
    have h1 : AEMeasurable (Function.uncurry (fun x y : EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal (molKernel (n := n) ε hε (x - y))))
        ((volume.restrict (Metric.ball c d)).prod volume) := by
      have hc : Continuous (fun pq : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          molKernel (n := n) ε hε (pq.1 - pq.2)) :=
        (continuous_molKernel ε hε).comp (continuous_fst.sub continuous_snd)
      exact (hc.aemeasurable (μ := (volume.restrict (Metric.ball c d)).prod volume)).ennreal_ofReal
    have h2 : AEMeasurable (Function.uncurry (fun x y : EuclideanSpace ℝ (Fin n) =>
        ‖g y‖ₑ ^ p.toReal)) ((volume.restrict (Metric.ball c d)).prod volume) := by
      have hc : AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) => ‖g y‖ₑ ^ p.toReal) volume :=
        (hg.aestronglyMeasurable.aemeasurable.eNorm).pow_const _
      exact hc.comp_snd
    exact h1.mul h2
  -- 内层积分 ≤ 指示函数
  have hinner : ∀ y : EuclideanSpace ℝ (Fin n),
      ∫⁻ x in Metric.ball c d, ENNReal.ofReal (molKernel (n := n) ε hε (x - y))
        ≤ (Metric.ball c (d + 2 * ε)).indicator (fun _ => (1 : ℝ≥0∞)) y := by
    intro y
    by_cases hy : y ∈ Metric.ball c (d + 2 * ε)
    · rw [Set.indicator_of_mem hy]
      calc ∫⁻ x in Metric.ball c d, ENNReal.ofReal (molKernel (n := n) ε hε (x - y))
          ≤ ∫⁻ x, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) :=
            lintegral_mono' Measure.restrict_le_self le_rfl
        _ = 1 := by
            rw [lintegral_sub_right_eq_self
                (fun z => ENNReal.ofReal (molKernel (n := n) ε hε z)) y,
              ← ofReal_integral_eq_lintegral_ofReal (integrable_molKernel ε hε)
                (Filter.Eventually.of_forall (molKernel_nonneg ε hε)),
              integral_molKernel]
            simp
    · rw [Set.indicator_of_notMem hy]
      have hy' : d + 2 * ε ≤ dist y c := by
        simpa only [Metric.mem_ball, not_lt] using hy
      have hzero : ∀ x, x ∈ Metric.ball c d →
          molKernel (n := n) ε hε (x - y) = 0 := by
        intro x hx
        refine molKernel_eq_zero_of_le_dist ε hε (le_of_not_gt ?_)
        intro hcon
        have h1 : dist y c ≤ dist y x + dist x c := dist_triangle _ _ _
        have h2 : dist x c < d := hx
        have h4 : dist y x = ‖x - y‖ := by rw [dist_eq_norm, norm_sub_rev]
        linarith
      refine le_of_eq ?_
      calc ∫⁻ x in Metric.ball c d, ENNReal.ofReal (molKernel (n := n) ε hε (x - y))
          = ∫⁻ x in Metric.ball c d, (0 : ℝ≥0∞) := by
            refine lintegral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
            rw [hzero x hx, ENNReal.ofReal_zero]
        _ = 0 := by simp
  calc ∫⁻ x in Metric.ball c d, ‖mollify (n := n) ε hε g x‖ₑ ^ p.toReal
      ≤ ∫⁻ x in Metric.ball c d, ∫⁻ y, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) *
          ‖g y‖ₑ ^ p.toReal := by
        refine lintegral_mono fun x => ?_
        exact lpTools_eLpNorm_mollify_pointwise ε hε hp hp_top hg x
    _ = ∫⁻ y, ∫⁻ x in Metric.ball c d,
          ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) * ‖g y‖ₑ ^ p.toReal :=
        lintegral_lintegral_swap hAEM
    _ = ∫⁻ y, (∫⁻ x in Metric.ball c d, ENNReal.ofReal (molKernel (n := n) ε hε (x - y))) *
          ‖g y‖ₑ ^ p.toReal := by
        refine lintegral_congr fun y => ?_
        have hker_meas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) =>
            ENNReal.ofReal (molKernel (n := n) ε hε (x - y))) volume :=
          ((continuous_molKernel ε hε).comp
            (continuous_id.sub continuous_const)).aemeasurable.ennreal_ofReal
        exact lintegral_mul_const'' _ (hker_meas.restrict)
    _ ≤ ∫⁻ y, (Metric.ball c (d + 2 * ε)).indicator (fun _ => (1 : ℝ≥0∞)) y *
          ‖g y‖ₑ ^ p.toReal := by
        refine lintegral_mono fun y => ?_
        exact mul_le_mul_of_nonneg_right (hinner y) (by positivity)
    _ = ∫⁻ y in Metric.ball c (d + 2 * ε), ‖g y‖ₑ ^ p.toReal := by
        have hind : (fun y => (Metric.ball c (d + 2 * ε)).indicator (fun _ => (1 : ℝ≥0∞)) y *
            ‖g y‖ₑ ^ p.toReal)
            = (Metric.ball c (d + 2 * ε)).indicator (fun y => ‖g y‖ₑ ^ p.toReal) := by
          funext y
          by_cases hy : y ∈ Metric.ball c (d + 2 * ε)
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, one_mul]
          · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
        rw [hind, lintegral_indicator measurableSet_ball]


/-- **Morrey 局部估计**（`corollary:ch05-Morrey局部估计`，
`eq:ch05-Morrey局部估计`）。

设 `n < p`，`x ∈ ℝⁿ`，`r > 0`。则存在只依赖 `n` 与 `p` 的常数 `C`，使得对每个
`u ∈ W^{1,p}(B(x,2r))` 有

`|u(y) - u(x)| ≤ C r^{1-n/p} ‖Du‖_{L^p(B(x,2r))}`

对几乎所有的 `y ∈ B(x,r)` 成立。（LaTeX 还指出右端的 `B(x,2r)` 可换为 `B(x,r)`，
即 `eq:ch05-Morrey局部估计-球内`。）

TODO(statement fixed): 原陈述缺少 `ContinuousAt u x`，**为假**。左端逐点用到 `u x`，
而 `MemWkpOn` 是 a.e. 概念：把 `W^{1,p}` 里的 `u` 在单点 `x` 处改动（不影响
`MemWkpOn`、也不影响 `weakGradENorm`）即可破坏不等式。具体反例：取 `u₀ ≡ 0`，
把 `u₀` 在 `x₀` 处的值改为 `1000` 得 `u`；则 `u =ᵐ u₀`，故
`MemWkpOn (ofReal p) 1 (ball x₀ (2r)) u` 成立、`weakGradENorm = 0`（弱导数仍是
a.e. 零），右端为 `0`，而 `|u y - u x₀| = 1000` 对 a.e. `y` 成立。
补上 `ContinuousAt u x`（即取连续代表在该点的值）后陈述为真：`p > n` 时
`u` 有连续代表 `u*`，`u = u*` a.e. 且两者在 `x` 处连续 ⟹ `u x = u* x`。

**本轮补充的路线分析（供后续使用，已核对接口）**：

1. **局部球平均估计**：照抄 `gns.ball_integral_estimate` 的证明，只把其中的
   `M := eLpNorm (fun z => ‖fderiv ℝ u z‖) (ofReal p) volume` 换成
   `M' := eLpNorm ... (volume.restrict (Metric.ball x (2*r)))`；该证明里出现的球只有
   `B(x, t*r)`（`t ≤ 1`），都在 `B(x,2r)` 内，故只需一处 `eLpNorm_mono_measure` +
   `Measure.restrict_mono`。
2. **光滑化（关键：截断后梯度在球上仍等于 `G`）**：取 `χ ∈ C_c^∞`，`χ ≡ 1` 于
   `B(x,2r)`、`supp χ ⊆ B(x,3r)`，`ũ := χ·u`。由 `HasWeakDeriv.mul_left`
   （`Approximation.lean` 已证）得 `D_i ũ = χ·G_i + u·∂_iχ`，故在 `B(x,2r)` 上
   **逐点** `D_i ũ = G_i`（那里 `χ ≡ 1`、`∂_iχ ≡ 0`）。于是 `v_ε := ũ^ε` 的梯度在
   `B(x,2r)` 上等于 `(G_i)^ε`（磨光只看到 `B(x,2r)` 内的值，只要 `ε` 足够小）。
3. **尚缺的砖**：`lpTools_eLpNorm_mollify_le` 是**整体** `volume` 上的压缩估计，会看到
   `∇χ` 在环域 `B(x,3r)∖B(x,2r)` 上的坏项。需要补一条**局部**压缩引理
   `‖g^ε‖_{L^p(B(y,d))} ≤ ‖g‖_{L^p(B(y,d+2ε))}`（对磨光核用 Jensen 不等式 + Tonelli，
   约 40 行；`lpTools_rpow_lintegral_mul_le` 已含所需的 Jensen 步骤）。
4. **点 `x` 处的值**：结论是 `∀ᵐ y ∈ B(x,r)`，故只需
   (i) a.e. 成对估计 `|u y - u z| ≤ C‖y-z‖^γ M`（对乘积测度 a.e. 的 `(y,z)`），
   (ii) `ContinuousAt u x`。由 Fubini，对 a.e. `y` 例外截面零测 ⟹ 可取 `z_n → x`
   落在好集内，再用 `u` 在 `x` 的连续性对 `|u y - u z_n|` 取极限即得
   `|u y - u x| ≤ C‖y-x‖^γ M`（**不需要**磨光序列在 `x` 处收敛）。
5. 与 `wkpENorm`/`weakGradENorm` 的对齐用 `HasWeakDerivMulti.ae_eq`（
   `weakGradENorm` 是 `Classical.choose` 选出的代表）。

TODO(proof): 对光滑 `u` 用 Morrey 证明中的估计，再用 `W^{1,p}` 逼近过渡。

**已核对的详细路线（留给后续工作）**：

1. **局部化球平均估计（光滑情形）**：把 `gns.ball_integral_estimate` 的证明逐行照搬，
   只把其中的 `M := eLpNorm (gradNorm u) p volume` 换成
   `M' := eLpNorm (gradNorm u) p (volume.restrict (Metric.ball x (2*r)))`
   —— 该证明里对 `fderiv` 求 `L^p` 的球只有 `B(x, t*r)`（`t ≤ 1`），
   而 `B(x,t*r) ⊆ B(x,2*r)`，故 `eLpNorm_mono_measure` 即可（`Measure.restrict_mono`）。
   结论：`∫_{B(x,r)}|u x - u z| ≤ ofReal(C₀ r^{n+γ}) * M'`。
2. **逐点化**：对 `y ∈ B(x,r)` 令 `d := ‖x-y‖`，用 `B(x,d)` 与 `B(y,d)` 两个球
   （`B(y,d) ⊆ B(x,2d) ⊆ B(x,2r)`）得
   `|u x - u y| ≤ C d^γ ‖Du‖_{L^p(B(x,2r))}`（球体积比 `2^n` 进常数）。
3. **弱导数过渡**：取 `u` 的磨光序列 `u^ε`（`u ∈ W^{1,p}(B(x,2r))` ⟹ 局部可积），
   在紧集 `K ⋐ B(x,2r)` 上用 `approxLocal`（`Approximation.lean`）得
   `D_i u^ε → G i` 于 `L^p(K)`，故 `‖D u^ε‖_{L^p(B(x,2r))}` 最终一致有界
   （收敛 ⟹ 有界），且 `u^ε → u` 于 `L^p(K)` ⟹ a.e. 子列收敛。
4. **`u^ε x → u x`**：由 `ContinuousAt u x` 与 `LocallyIntegrable u`，
   `|u^ε x - u x| ≤ ∫_{B(x,ε)} |u y - u x| ρ_ε(x-y) dy → 0`（需另证一条小引理）。
5. 沿 a.e. 收敛子列取极限即得结论（`M'` 与 `weakGradENorm` 通过
   `wkpENorm_ge_choose` 对齐；注意 `weakGradENorm` 是 `Classical.choose` 选出的代表，
   需用 `HasWeakDerivMulti.ae_eq` 换到 `G i` 上）。 -/
theorem sobolevIneq.morrey_local {n : ℕ} {p : ℝ} (hn : 0 < n) (hnp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (hu : MemWkpOn (ENNReal.ofReal p) 1 (Metric.ball x (2 * r)) u),
        ContinuousAt u x →
        ∀ᵐ y ∂(volume.restrict (Metric.ball x r)),
          ENNReal.ofReal |u y - u x| ≤
            ENNReal.ofReal (C * r ^ sobolevIneq.morreyExponent n p) *
              sobolevIneq.weakGradENorm (ENNReal.ofReal p) (Metric.ball x (2 * r)) u hu := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p := lt_trans hn0 hnp
  have hp1 : (1 : ℝ) ≤ p := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpe1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1
  have hpetop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hγ : 0 < sobolevIneq.morreyExponent n p := sobolevIneq.morreyExponent_pos hn0 hnp
  have hcpos : 0 ≤ gns.holderConst n p := le_of_lt (gns.holderConst_pos hp0 hnp)
  refine ⟨8 * gns.holderConst n p, by positivity, ?_⟩
  intro x r hr u hu hcont
  classical
  rcases isEmpty_or_nonempty (Fin n) with hem | hne
  · have hnzero : n = 0 := by
      have hc : Fintype.card (Fin n) = 0 := Fintype.card_eq_zero_iff.mpr hem
      rw [Fintype.card_fin] at hc
      exact hc
    subst hnzero
    haveI : Subsingleton (EuclideanSpace ℝ (Fin 0)) := by infer_instance
    filter_upwards with y
    rw [Subsingleton.elim y x, sub_self, abs_zero, ENNReal.ofReal_zero]
    exact zero_le
  haveI := hne
  -- ### 弱导数代表
  set G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i => Classical.choose (hu [i] (by simp)) with hGdef
  have hGspec : ∀ i : Fin n, HasWeakDerivMulti u [i] (G i) := fun i =>
    (Classical.choose_spec (hu [i] (by simp))).1
  have hGmem : ∀ i : Fin n,
      MemLp (G i) (ENNReal.ofReal p) (volume.restrict (Metric.ball x (2 * r))) := fun i =>
    (Classical.choose_spec (hu [i] (by simp))).2
  have hGwd : ∀ i : Fin n, HasWeakDeriv u (G i) i := by
    intro i
    obtain ⟨h, hh, hw⟩ := hGspec i
    rw [show h = u from hh] at hw
    exact hw
  have hLI : LocallyIntegrable u volume := (hGwd (Classical.arbitrary (Fin n))).1
  -- ### 梯度半范数 `M`
  set M : ℝ≥0∞ := ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p)
    (volume.restrict (Metric.ball x (2 * r))) with hMdef
  have hMlt : M < ⊤ := by
    rw [hMdef, ENNReal.sum_lt_top]
    intro i _
    exact (hGmem i).eLpNorm_lt_top
  have hMtop : M ≠ ⊤ := hMlt.ne
  -- ### 磨光参数
  set e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hedef
  have hepos : ∀ k : ℕ, 0 < e k := by
    intro k
    simp only [hedef]
    positivity
  have he0 : Filter.Tendsto e Filter.atTop (𝓝 0) := by
    rw [hedef]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hev : ∀ᶠ k : ℕ in Filter.atTop, e k ≤ r / 4 :=
    he0.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < r / 4))
  -- ### 截断到 `B(x,2r)` 的弱导数
  set Gt : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i y => if y ∈ Metric.ball x (2 * r) then G i y else 0 with hGtdef
  have hGtmem : ∀ i : Fin n, MemLp (Gt i) (ENNReal.ofReal p) volume := by
    intro i
    rw [memLp_iff]
    have hind : (Metric.ball x (2 * r)).indicator (Gt i) = Gt i := by
      funext y
      by_cases hy : y ∈ Metric.ball x (2 * r)
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        simp only [Gt]
        rw [if_neg hy]
    have h1 : eLpNorm (Gt i) (ENNReal.ofReal p) volume
        = eLpNorm (Gt i) (ENNReal.ofReal p) (volume.restrict (Metric.ball x (2 * r))) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet
        (f := Gt i), hind]
    rw [h1]
    have h2 : eLpNorm (Gt i) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x (2 * r)))
        = eLpNorm (G i) (ENNReal.ofReal p) (volume.restrict (Metric.ball x (2 * r))) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      simp only [Gt]
      rw [if_pos hy]
    rw [h2]
    exact (hGmem i).eLpNorm_lt_top
  have hGtle : ∀ (i : Fin n) {d : ℝ}, d ≤ 2 * r →
      eLpNorm (Gt i) (ENNReal.ofReal p) (volume.restrict (Metric.ball x d)) ≤
        eLpNorm (G i) (ENNReal.ofReal p) (volume.restrict (Metric.ball x (2 * r))) := by
    intro i d hd
    have h1 : eLpNorm (Gt i) (ENNReal.ofReal p) (volume.restrict (Metric.ball x d))
        = eLpNorm (G i) (ENNReal.ofReal p) (volume.restrict (Metric.ball x d)) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      simp only [Gt]
      rw [if_pos (Metric.ball_subset_ball hd hy)]
    rw [h1]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume (Metric.ball_subset_ball hd))
  -- ### 磨光与截断在 `B(x,3r/2)` 上一致
  have hagree : ∀ (i : Fin n) (k : ℕ), e k ≤ r / 4 →
      ∀ z ∈ Metric.ball x (3 * r / 2),
        mollify (n := n) (e k) (hepos k) (G i) z
          = mollify (n := n) (e k) (hepos k) (Gt i) z := by
    intro i k hk z hz
    refine mollify_congr_of_eq_on_ball (hepos k) (fun y hy => ?_)
    have hzb : ‖z - x‖ < 3 * r / 2 := by
      rw [← dist_eq_norm]
      exact hz
    have htri : ‖y - x‖ ≤ ‖y - z‖ + ‖z - x‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
      exact dist_triangle y z x
    have hzy : ‖y - z‖ = ‖z - y‖ := norm_sub_rev ..
    have hy2 : y ∈ Metric.ball x (2 * r) := by
      rw [Metric.mem_ball, dist_eq_norm]
      rw [hzy] at htri
      linarith
    simp only [Gt]
    rw [if_pos hy2]
  -- ### 磨光后梯度在 `B(x,3r/2)` 上的 `L^p` 半范数被 `M` 控制
  have hDnorm : ∀ (k : ℕ), e k ≤ r / 4 →
      eLpNorm (sobolevIneq.gradNorm (mollify (n := n) (e k) (hepos k) u))
        (ENNReal.ofReal p) (volume.restrict (Metric.ball x (3 * r / 2))) ≤ M := by
    intro k hk
    have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (mollify (n := n) (e k) (hepos k) u) :=
      mollify_contDiff hLI (e k) (hepos k)
    rw [hMdef]
    calc eLpNorm (sobolevIneq.gradNorm (mollify (n := n) (e k) (hepos k) u))
          (ENNReal.ofReal p) (volume.restrict (Metric.ball x (3 * r / 2)))
        ≤ ∑ i : Fin n, eLpNorm (iterDeriv (mollify (n := n) (e k) (hepos k) u) [i])
            (ENNReal.ofReal p) (volume.restrict (Metric.ball x (3 * r / 2))) :=
          sobolevIneq.eLpNorm_gradNorm_le_sum_iterDeriv hpe1 hcd
      _ = ∑ i : Fin n, eLpNorm (mollify (n := n) (e k) (hepos k) (G i))
            (ENNReal.ofReal p) (volume.restrict (Metric.ball x (3 * r / 2))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [approx_iterDeriv_mollify [i] (hGspec i) (e k) (hepos k)]
      _ = ∑ i : Fin n, eLpNorm (mollify (n := n) (e k) (hepos k) (Gt i))
            (ENNReal.ofReal p) (volume.restrict (Metric.ball x (3 * r / 2))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine eLpNorm_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
          exact hagree i k hk z hz
      _ ≤ ∑ i : Fin n, eLpNorm (Gt i) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x (3 * r / 2 + 2 * e k))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact localMollifyContraction hpe1 hpetop (hGtmem i) (hepos k) x (by linarith)
      _ ≤ ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x (2 * r))) := by
          refine Finset.sum_le_sum fun i _ => hGtle i (by linarith)
  -- ### 每段磨光的球内两两振荡估计
  have hpair : ∀ (k : ℕ), e k ≤ r / 4 → ∀ y z : EuclideanSpace ℝ (Fin n),
      y ∈ Metric.ball x r → z ∈ Metric.ball x r →
      |mollify (n := n) (e k) (hepos k) u y - mollify (n := n) (e k) (hepos k) u z|
        ≤ 8 * gns.holderConst n p *
            ‖y - z‖ ^ sobolevIneq.morreyExponent n p * M.toReal := by
    intro k hk y z hy hz
    have hcd : ContDiff ℝ 1 (mollify (n := n) (e k) (hepos k) u) :=
      (mollify_contDiff hLI (e k) (hepos k)).of_le (by simp)
    have hne : eLpNorm (fun w => ‖fderiv ℝ (mollify (n := n) (e k) (hepos k) u) w‖)
        (ENNReal.ofReal p) (volume.restrict (Metric.ball x (3 * r / 2))) ≠ ⊤ :=
      ne_top_of_le_ne_top hMtop (hDnorm k hk)
    have h := holderPairEstimateRestrict hn hnp hcd x hr hne hy hz
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hMtop (hDnorm k hk)) (by positivity)
  -- ### 取极限
  have hae : ∀ᵐ y ∂(volume.restrict (Metric.ball x r)),
      Filter.Tendsto (fun k : ℕ => mollify (n := n) (e k) (hepos k) u y)
        Filter.atTop (𝓝 (u y)) :=
    ae_mono Measure.restrict_le_self (mollify_ae_tendsto hLI hepos he0)
  have hxconv : Filter.Tendsto (fun k : ℕ => mollify (n := n) (e k) (hepos k) u x)
      Filter.atTop (𝓝 (u x)) :=
    mollify_tendsto_of_continuousAt hLI hcont hepos he0
  have hMweak : sobolevIneq.weakGradENorm (ENNReal.ofReal p) (Metric.ball x (2 * r)) u hu
      = M := rfl
  filter_upwards [hae, ae_restrict_mem measurableSet_ball] with y hy hyr
  have hbound : ∀ᶠ k : ℕ in Filter.atTop,
      ENNReal.ofReal |mollify (n := n) (e k) (hepos k) u y -
          mollify (n := n) (e k) (hepos k) u x| ≤
        ENNReal.ofReal (8 * gns.holderConst n p * r ^ sobolevIneq.morreyExponent n p) * M := by
    filter_upwards [hev] with k hk
    have h1 : |mollify (n := n) (e k) (hepos k) u y - mollify (n := n) (e k) (hepos k) u x|
        ≤ 8 * gns.holderConst n p *
            ‖y - x‖ ^ sobolevIneq.morreyExponent n p * M.toReal :=
      hpair k hk y x hyr (Metric.mem_ball_self hr)
    have hyx : ‖y - x‖ ≤ r := by
      rw [← dist_eq_norm]
      exact le_of_lt hyr
    have h2 : ‖y - x‖ ^ sobolevIneq.morreyExponent n p
        ≤ r ^ sobolevIneq.morreyExponent n p :=
      Real.rpow_le_rpow (norm_nonneg _) hyx hγ.le
    calc ENNReal.ofReal |mollify (n := n) (e k) (hepos k) u y -
            mollify (n := n) (e k) (hepos k) u x|
        ≤ ENNReal.ofReal (8 * gns.holderConst n p *
            ‖y - x‖ ^ sobolevIneq.morreyExponent n p * M.toReal) :=
          ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (8 * gns.holderConst n p *
            ‖y - x‖ ^ sobolevIneq.morreyExponent n p) * M := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hMtop]
      _ ≤ ENNReal.ofReal (8 * gns.holderConst n p *
            r ^ sobolevIneq.morreyExponent n p) * M := by
          gcongr
  have hlim : Filter.Tendsto
      (fun k : ℕ => ENNReal.ofReal |mollify (n := n) (e k) (hepos k) u y -
          mollify (n := n) (e k) (hepos k) u x|)
      Filter.atTop (𝓝 (ENNReal.ofReal |u y - u x|)) := by
    have h1 : Filter.Tendsto
        (fun k : ℕ => mollify (n := n) (e k) (hepos k) u y -
          mollify (n := n) (e k) (hepos k) u x) Filter.atTop (𝓝 (u y - u x)) :=
      hy.sub hxconv
    have h2 : Filter.Tendsto
        (fun k : ℕ => |mollify (n := n) (e k) (hepos k) u y -
          mollify (n := n) (e k) (hepos k) u x|) Filter.atTop (𝓝 |u y - u x|) :=
      (continuous_abs.tendsto _).comp h1
    exact (ENNReal.continuous_ofReal.tendsto _).comp h2
  have hfin := le_of_tendsto hlim hbound
  exact hfin

/-- **弱导数的局部性**：若 `u` 在开集 `O` 上几乎处处为零，则 `u` 沿方向 `i` 的任何
弱导数在 `O` 上几乎处处为零。

证明：对支撑含于 `O` 的试验函数 `φ`，`∫ u ∂ᵢφ = 0`，故 `∫ g φ = 0`；
再用 `ContDiffBump` 的磨光核在 `O` 的内点处作卷积，由
`ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable` 得 a.e. 极限即可。 -/
theorem HasWeakDeriv.ae_eq_zero_of_eq_zero_on_open {n : ℕ}
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} (h : HasWeakDeriv u g i)
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    (hu : u =ᵐ[volume.restrict O] 0) :
    g =ᵐ[volume.restrict O] 0 := by
  classical
  have hzero : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
      HasCompactSupport φ → tsupport φ ⊆ O → ∫ x, g x * φ x = 0 := by
    intro φ hφ hc hsupp
    have h1 := h.integral_eq_neg hφ hc
    have h2 : ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
      have hEO : (fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
          =ᵐ[volume.restrict O] 0 := by
        filter_upwards [hu] with x hx
        show u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0
        rw [hx]
        simp
      have hEOc : (fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
          =ᵐ[volume.restrict Oᶜ] 0 := by
        filter_upwards [ae_restrict_mem hO.measurableSet.compl] with x hx
        show u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0
        have hxt : x ∉ tsupport φ := fun hcon => hx (hsupp hcon)
        have hnb : φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxt] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hfd : fderiv ℝ φ x = 0 := by simpa using hnb.fderiv_eq
        rw [hfd]
        simp
      have hE : (fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) =ᵐ[volume] 0 :=
        ae_of_ae_restrict_of_ae_restrict_compl O hEO hEOc
      exact integral_eq_zero_of_ae hE
    linarith
  let η : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := fun m =>
    ContDiffBump.mk (1 / (2 * ((m : ℝ) + 1))) (1 / ((m : ℝ) + 1)) (by positivity) (by
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      field_simp
      linarith)
  have hout : Filter.Tendsto (fun m => (η m).rOut) Filter.atTop (𝓝 0) := by
    simpa [η] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hratio : ∀ᶠ m in Filter.atTop, (η m).rOut ≤ 2 * (η m).rIn := by
    filter_upwards with m
    simp only [η]
    field_simp
    linarith
  have hconv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := volume) (φ := η) (l := Filter.atTop) (K := 2) hout hratio h.2.1
  have hconv' : ∀ᵐ x ∂(volume.restrict O),
      Filter.Tendsto (fun m => ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
        Filter.atTop (𝓝 (g x)) :=
    ae_mono Measure.restrict_le_self hconv
  filter_upwards [hconv', ae_restrict_mem hO.measurableSet] with x hx hxO
  obtain ⟨ρ, hρ, hρO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hxO)
  have hev : ∀ᶠ m in Filter.atTop, (η m).rOut < ρ :=
    hout.eventually (Iio_mem_nhds hρ)
  have hzero_conv : ∀ᶠ m in Filter.atTop,
      ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x = 0 := by
    filter_upwards [hev] with m hm
    have hφs : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => (η m).normed volume (x - y)) :=
      (ContDiffBump.contDiff_normed (μ := volume) (η m)).comp (contDiff_const.sub contDiff_id)
    have hφc : HasCompactSupport (fun y => (η m).normed volume (x - y)) :=
      HasCompactSupport.comp_homeomorph (ContDiffBump.hasCompactSupport_normed (μ := volume) (η m))
        ((Homeomorph.neg _).trans (Homeomorph.addLeft x))
    have hφsupp : tsupport (fun y => (η m).normed volume (x - y)) ⊆ O := by
      have hsupp_sub : Function.support (fun y => (η m).normed volume (x - y))
          ⊆ Metric.ball x (η m).rOut := by
        intro y hy
        have hy0 : x - y ∈ Function.support ((η m).normed volume) := hy
        rw [ContDiffBump.support_normed_eq] at hy0
        rw [Metric.mem_ball, dist_zero_right, norm_sub_rev] at hy0
        simpa [Metric.mem_ball, dist_eq_norm] using hy0
      have hsub : tsupport (fun y => (η m).normed volume (x - y))
          ⊆ Metric.closedBall x (η m).rOut :=
        (Metric.isClosed_closedBall).closure_subset_iff.mpr
          (hsupp_sub.trans Metric.ball_subset_closedBall)
      exact hsub.trans ((Metric.closedBall_subset_ball hm).trans hρO)
    have h0 := hzero (fun y => (η m).normed volume (x - y)) hφs hφc hφsupp
    rw [convolution_lsmul]
    simp only [smul_eq_mul]
    rw [← integral_sub_left_eq_self (fun z => (η m).normed volume z * g (x - z)) volume x]
    simp only [sub_sub_cancel]
    rw [show (fun t => (η m).normed volume (x - t) * g t)
        = fun t => g t * (η m).normed volume (x - t) from by funext t; ring]
    exact h0
  have hlim : Filter.Tendsto
      (fun m => ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
      Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero_conv.mono fun m hm => hm.symm)
  exact tendsto_nhds_unique hx hlim

/-- **局部性（逐点版）**：`u` 在开集 `O` 上恒为零时弱导数在 `O` 上 a.e. 为零。 -/
theorem HasWeakDeriv.ae_eq_zero_of_forall_eq_zero {n : ℕ}
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} (h : HasWeakDeriv u g i)
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O) (hu : ∀ x ∈ O, u x = 0) :
    g =ᵐ[volume.restrict O] 0 := by
  refine h.ae_eq_zero_of_eq_zero_on_open hO ?_
  filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
  exact hu x hx

/-- **弱导数的紧支撑代表族**：紧支撑的 W^{k,p}(ℝⁿ) 函数有一族紧支撑的弱导数代表。 -/
theorem MemWkpOn.exists_compactSupport_jet {n : ℕ} {p : ℝ≥0∞} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Set.univ u)
    (hc : HasCompactSupport u) :
    ∃ G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ is : MultiIndex n, is.length ≤ k → HasWeakDerivMulti u is (G is)) ∧
      (∀ is : MultiIndex n, HasCompactSupport (G is)) ∧
      (∀ (is : MultiIndex n), is.length ≤ k → MemLp (G is) p volume) ∧
      (∀ (is : MultiIndex n) (his : is.length ≤ k) (i : Fin n) (h : (i :: is).length ≤ k),
        HasWeakDeriv (G is) (G (i :: is)) i) := by
  classical
  have hK : IsCompact (tsupport u) := hc
  have hKcl : IsClosed (tsupport u) := isClosed_tsupport u
  let G0 : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := fun is =>
    if h : is.length ≤ k then Classical.choose (hu is h) else 0
  have hG0spec : ∀ (is : MultiIndex n) (his : is.length ≤ k), HasWeakDerivMulti u is (G0 is) := by
    intro is his
    have hdef : G0 is = Classical.choose (hu is his) := by
      simp only [G0]
      exact dite_eq_left his
    rw [hdef]
    exact (Classical.choose_spec (hu is his)).1
  have hG0mem : ∀ (is : MultiIndex n) (his : is.length ≤ k), MemLp (G0 is) p volume := by
    intro is his
    have hdef : G0 is = Classical.choose (hu is his) := by
      simp only [G0]
      exact dite_eq_left his
    rw [hdef]
    simpa using (Classical.choose_spec (hu is his)).2
  have key : ∀ (is : MultiIndex n) (g : EuclideanSpace ℝ (Fin n) → ℝ),
      HasWeakDerivMulti u is g → g =ᵐ[volume.restrict (tsupport u)ᶜ] 0 := by
    intro is
    induction is with
    | nil =>
        intro g hg
        rw [show g = u from hg]
        filter_upwards [ae_restrict_mem hKcl.isOpen_compl.measurableSet] with x hx
        exact image_eq_zero_of_notMem_tsupport hx
    | cons i is ih =>
        intro g hg
        obtain ⟨h, hh, hhg⟩ := hg
        exact hhg.ae_eq_zero_of_eq_zero_on_open hKcl.isOpen_compl (ih h hh)
  have hae : ∀ (is : MultiIndex n) (his : is.length ≤ k),
      G0 is =ᵐ[volume] (fun x => if x ∈ tsupport u then G0 is x else 0) := by
    intro is his
    have h1 : G0 is =ᵐ[volume.restrict (tsupport u)]
        (fun x => if x ∈ tsupport u then G0 is x else 0) := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      show G0 is x = (if x ∈ tsupport u then G0 is x else 0)
      rw [ite_eq_left hx]
    have h2 : G0 is =ᵐ[volume.restrict (tsupport u)ᶜ]
        (fun x => if x ∈ tsupport u then G0 is x else 0) := by
      filter_upwards [key is (G0 is) (hG0spec is his),
        ae_restrict_mem hKcl.isOpen_compl.measurableSet] with x hx hxmem
      show G0 is x = (if x ∈ tsupport u then G0 is x else 0)
      have hx' : x ∉ tsupport u := by simpa using hxmem
      rw [ite_eq_right hx']
      simpa using hx
    exact ae_of_ae_restrict_of_ae_restrict_compl (tsupport u) h1 h2
  have hweak : ∀ (is : MultiIndex n), is.length ≤ k →
      HasWeakDerivMulti u is (fun x => if x ∈ tsupport u then G0 is x else 0) := by
    intro is
    induction is with
    | nil =>
        intro _
        have hG0nil : G0 [] = u := hG0spec [] (by simp)
        have hfun : (fun x => if x ∈ tsupport u then G0 [] x else 0) = u := by
          funext x
          rw [hG0nil]
          by_cases hx : x ∈ tsupport u
          · rw [ite_eq_left hx]
          · rw [ite_eq_right hx, image_eq_zero_of_notMem_tsupport hx]
        exact hfun
    | cons i is ih =>
        intro his
        have his' : is.length ≤ k := by
          simp only [List.length_cons] at his
          omega
        refine ⟨fun x => if x ∈ tsupport u then G0 is x else 0, ih his', ?_⟩
        obtain ⟨h', hh', hg'⟩ := hG0spec (i :: is) his
        have hae' : h' =ᵐ[volume] G0 is := HasWeakDerivMulti.ae_eq hh' (hG0spec is his')
        have hstep : HasWeakDeriv (G0 is) (G0 (i :: is)) i :=
          hg'.congr hae' (Filter.EventuallyEq.refl (ae volume) (G0 (i :: is)))
        exact hstep.congr (hae is his') (hae (i :: is) his)
  have hderiv : ∀ (is : MultiIndex n) (his : is.length ≤ k) (i : Fin n)
      (h : (i :: is).length ≤ k),
      HasWeakDeriv (fun x => if x ∈ tsupport u then G0 is x else 0)
        (fun x => if x ∈ tsupport u then G0 (i :: is) x else 0) i := by
    intro is his i h
    obtain ⟨h', hh', hg'⟩ := hG0spec (i :: is) h
    have hae' : h' =ᵐ[volume] G0 is := HasWeakDerivMulti.ae_eq hh' (hG0spec is his)
    have hstep : HasWeakDeriv (G0 is) (G0 (i :: is)) i :=
      hg'.congr hae' (Filter.EventuallyEq.refl (ae volume) (G0 (i :: is)))
    exact hstep.congr (hae is his) (hae (i :: is) h)
  exact ⟨fun is x => if x ∈ tsupport u then G0 is x else 0, hweak,
    fun is => HasCompactSupport.intro hK (fun x hx => by
      show (if x ∈ tsupport u then G0 is x else 0) = 0
      rw [ite_eq_right hx]),
    fun is his => by
      show eLpNorm (fun x => if x ∈ tsupport u then G0 is x else 0) p volume < ⊤
      rw [← eLpNorm_congr_ae (hae is his)]
      exact hG0mem is his,
    hderiv⟩


/-- **一阶 W^{1,p} 半范数的估计**：若  及其一阶弱导数都被 W 控制，
则 wkpENorm p 1 f ≤ (n+1)W。 -/
theorem wkpENorm_one_le_of_forall {n : ℕ} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemWkpOn p 1 Set.univ f) {W : ℝ≥0∞}
    (h0 : ∀ (is' : MultiIndex n) (his' : is'.length ≤ 1) (g : EuclideanSpace ℝ (Fin n) → ℝ),
      HasWeakDerivMulti f is' g → MemLp g p (volume.restrict Set.univ) →
        eLpNorm g p (volume.restrict Set.univ) ≤ W) :
    wkpENorm p 1 Set.univ f hf ≤ ((n : ℝ≥0∞) + 1) * W := by
  have hcard : (listsUpTo (n := n) 1).card ≤ n + 1 := by
    have hsub : listsUpTo (n := n) 1 ⊆ insert [] (Finset.univ.image (fun i : Fin n => [i])) := by
      intro l hl
      rw [mem_listsUpTo] at hl
      rcases Nat.eq_zero_or_pos l.length with h0 | hpos
      · rw [List.eq_nil_of_length_eq_zero h0]
        exact Finset.mem_insert_self _ _
      · rcases l with _ | ⟨i, l'⟩
        · simp at hpos
        · have hl' : l' = [] := by
            rw [List.length_cons] at hl
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hl'
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    calc (listsUpTo (n := n) 1).card
        ≤ (insert [] (Finset.univ.image (fun i : Fin n => [i]))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.image (fun i : Fin n => [i])).card + 1 := Finset.card_insert_le _ _
      _ ≤ n + 1 := by
          have h1 : (Finset.univ.image (fun i : Fin n => [i])).card ≤
              (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
          simp only [Finset.card_univ, Fintype.card_fin] at h1
          omega
  rw [wkpENorm]
  refine le_trans (Finset.sum_le_sum (g := fun _ => W) ?_) ?_
  · rintro ⟨is', his1'⟩ -
    exact h0 is' (mem_listsUpTo.mp his1') _
      (Classical.choose_spec (hf is' (mem_listsUpTo.mp his1'))).1
      (Classical.choose_spec (hf is' (mem_listsUpTo.mp his1'))).2
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_attach]
    gcongr
    exact_mod_cast hcard

/-- **W^{1,p}(ℝⁿ) 的 GNS 估计（弱导数版，紧支撑）**：1 ≤ p < n、 紧支撑、
 ∈ W^{1,p}(ℝⁿ) 时 ‖f‖_{L^{p*}} ≤ γ n ‖f‖_{W^{1,p}}。 -/
theorem w1p_univ_estimate {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (hf : MemWkpOn (ENNReal.ofReal p) 1 Set.univ f), HasCompactSupport f →
      MemLp f (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) volume ∧
      eLpNorm f (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) volume ≤
        ENNReal.ofReal C * wkpENorm (ENNReal.ofReal p) 1 Set.univ f hf := by
  classical
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  have hpe1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hpe0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hpetop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hd1 : 1 < sobolevIneq.conjugateExponent n p := sobolevIneq.conjugateExponent_gt_one hp hpn
  have hd0 : (0 : ℝ) < sobolevIneq.conjugateExponent n p := lt_trans zero_lt_one hd1
  have hγ : 0 ≤ p * ((n : ℝ) - 1) / ((n : ℝ) - p) := sobolevIneq.gnsConstant_nonneg hp hpn
  refine ⟨(p * ((n : ℝ) - 1) / ((n : ℝ) - p)) * (n : ℝ), mul_nonneg hγ (Nat.cast_nonneg n), ?_⟩
  intro f hf hc
  have hmem_f : MemLp f (ENNReal.ofReal p) volume := by
    obtain ⟨g, hg, hgm⟩ := hf [] (by simp)
    rw [show g = f from hg] at hgm
    simpa using hgm
  have hLI : LocallyIntegrable f volume := hmem_f.locallyIntegrable hpe1
  set G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i => Classical.choose (hf [i] (by simp)) with hGdef
  have hGeq : ∀ i, G i = Classical.choose (hf [i] (by simp)) := fun i => by rw [hGdef]
  have hGspec : ∀ i, HasWeakDerivMulti f [i] (G i) := fun i =>
    (Classical.choose_spec (hf [i] (by simp))).1
  have hGmem : ∀ i, MemLp (G i) (ENNReal.ofReal p) volume := fun i => by
    have h := (Classical.choose_spec (hf [i] (by simp))).2
    rw [hGeq i]
    simpa using h
  set A : ℝ → ℝ≥0∞ := fun ε =>
    ∑ i : Fin n, eLpNorm (fun x => lpToolsMollify (n := n) ε (G i) x - G i x)
      (ENNReal.ofReal p) volume with hAdef
  have hstep : ∀ (ε : ℝ) (hε : 0 < ε),
      eLpNorm (fun x => lpToolsMollify (n := n) ε f x)
        (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) volume ≤
      ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
        (A ε + ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume) := by
    intro ε hε
    rw [lpToolsMollify_of_pos hε]
    have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (mollify (n := n) ε hε f) := mollify_contDiff hLI ε hε
    have hcsc : HasCompactSupport (mollify (n := n) ε hε f) :=
      mollify_hasCompactSupport hc ε hε
    have hgns := gns.gns_shadow hp hpn (mollify (n := n) ε hε f) hcd hcsc
    have hgrad := sobolevIneq.eLpNorm_gradNorm_le_sum_iterDeriv
      (μ := volume) (p := ENNReal.ofReal p) hpe1 hcd
    have hsplit : ∀ i : Fin n,
        eLpNorm (iterDeriv (mollify (n := n) ε hε f) [i]) (ENNReal.ofReal p) volume ≤
          eLpNorm (fun x => lpToolsMollify (n := n) ε (G i) x - G i x)
            (ENNReal.ofReal p) volume + eLpNorm (G i) (ENNReal.ofReal p) volume := by
      intro i
      rw [approx_iterDeriv_mollify [i] (hGspec i) ε hε, ← lpToolsMollify_of_pos hε]
      have hadd := eLpNorm_add_le (μ := volume) (p := ENNReal.ofReal p)
        (f := fun x => lpToolsMollify (n := n) ε (G i) x - G i x) (g := G i) hpe1
      have heq : ((fun x => lpToolsMollify (n := n) ε (G i) x - G i x) + G i)
          = lpToolsMollify (n := n) ε (G i) := by funext x; simp
      rwa [heq] at hadd
    calc eLpNorm (mollify (n := n) ε hε f)
          (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) volume
        ≤ ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
            eLpNorm (sobolevIneq.gradNorm (mollify (n := n) ε hε f))
              (ENNReal.ofReal p) volume := hgns
      _ ≤ ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
            (∑ i : Fin n,
              eLpNorm (iterDeriv (mollify (n := n) ε hε f) [i])
                (ENNReal.ofReal p) volume) :=
          mul_le_mul' le_rfl hgrad
      _ ≤ ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) * (∑ i : Fin n,
              (eLpNorm (fun x => lpToolsMollify (n := n) ε (G i) x - G i x)
                  (ENNReal.ofReal p) volume
                + eLpNorm (G i) (ENNReal.ofReal p) volume)) :=
          mul_le_mul' le_rfl (Finset.sum_le_sum (fun i _ => hsplit i))
      _ = ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
            (A ε + ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume) := by
          rw [hAdef, Finset.sum_add_distrib]
  have hA0 : Filter.Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [hAdef]
    exact tendsto_sum_fin' (fun i => mollify_tendsto_Lp' (n := n) hpe1 hpetop (hGmem i))
  have hφpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hφtend : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop
      (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall (fun k => hφpos k)⟩
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hconv : Filter.Tendsto (fun k : ℕ => eLpNorm
      (fun x => lpToolsMollify (n := n) (1 / ((k : ℝ) + 1)) f x - f x)
      (ENNReal.ofReal p) volume) Filter.atTop (𝓝 0) :=
    (mollify_tendsto_Lp' (n := n) hpe1 hpetop hmem_f).comp hφtend
  have htends : TendstoInMeasure volume
      (fun k : ℕ => lpToolsMollify (n := n) (1 / ((k : ℝ) + 1)) f) Filter.atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm hpe0 hconv
  obtain ⟨ns, hns, hae⟩ := htends.exists_seq_tendsto_ae
  have hψtend : Filter.Tendsto (fun k : ℕ => 1 / ((ns k : ℝ) + 1)) Filter.atTop
      (𝓝[>] (0 : ℝ)) :=
    hφtend.comp hns.tendsto_atTop
  have hAψ : Filter.Tendsto (fun k : ℕ => A (1 / ((ns k : ℝ) + 1))) Filter.atTop (𝓝 0) :=
    hA0.comp hψtend
  have hClim : Filter.Tendsto
      (fun k : ℕ => ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
        (A (1 / ((ns k : ℝ) + 1)) + ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume))
      Filter.atTop
      (𝓝 (ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
        (0 + ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume))) := by
    have h2 : Filter.Tendsto
        (fun k : ℕ => A (1 / ((ns k : ℝ) + 1)) +
          ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume)
        Filter.atTop (𝓝 (0 + ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume)) :=
      hAψ.add tendsto_const_nhds
    exact (ENNReal.continuous_const_mul
      (a := ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)))
      ENNReal.ofReal_ne_top).tendsto _ |>.comp h2
  have hkey : eLpNorm f (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) volume ≤
      ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
        (0 + ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume) :=
    sobolevIneq.eLpNorm_le_of_tendsto_ae_of_eventually_le
      (μ := volume)
      (f := fun k : ℕ => fun x => lpToolsMollify (n := n) (1 / ((ns k : ℝ) + 1)) f x)
      (g := f) (p := sobolevIneq.conjugateExponent n p)
      (C := fun k : ℕ => ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
        (A (1 / ((ns k : ℝ) + 1)) + ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume))
      (Clim := ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
        (0 + ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume))
      hd0 (fun k => by
        rw [lpToolsMollify_of_pos (hφpos (ns k))]
        exact (mollify_contDiff hLI _ (hφpos (ns k))).continuous.measurable)
      hmem_f.aestronglyMeasurable hae
      (Filter.Eventually.of_forall (fun k => hstep _ (hφpos (ns k)))) hClim
  have hB : (∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume) ≤
      (n : ℝ≥0∞) * wkpENorm (ENNReal.ofReal p) 1 Set.univ f hf := by
    have hterm : ∀ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume ≤
        wkpENorm (ENNReal.ofReal p) 1 Set.univ f hf := by
      intro i
      rw [hGeq i]
      simpa using wkpENorm_ge_choose hf [i] (by simp)
    calc (∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume)
        ≤ ∑ _i : Fin n, wkpENorm (ENNReal.ofReal p) 1 Set.univ f hf :=
          Finset.sum_le_sum (fun i _ => hterm i)
      _ = (n : ℝ≥0∞) * wkpENorm (ENNReal.ofReal p) 1 Set.univ f hf := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hkey' : eLpNorm f (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) volume ≤
      ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
        (∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume) := by
    simpa using hkey
  have hfinal : eLpNorm f (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) volume ≤
      ENNReal.ofReal ((p * ((n : ℝ) - 1) / ((n : ℝ) - p)) * (n : ℝ)) *
        wkpENorm (ENNReal.ofReal p) 1 Set.univ f hf := by
    calc eLpNorm f (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) volume
        ≤ ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
            (∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal p) volume) := hkey'
      _ ≤ ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
            ((n : ℝ≥0∞) * wkpENorm (ENNReal.ofReal p) 1 Set.univ f hf) :=
          mul_le_mul' le_rfl hB
      _ = ENNReal.ofReal ((p * ((n : ℝ) - 1) / ((n : ℝ) - p)) * (n : ℝ)) *
            wkpENorm (ENNReal.ofReal p) 1 Set.univ f hf := by
          rw [← mul_assoc, ← ENNReal.ofReal_natCast (n := n), ← ENNReal.ofReal_mul hγ]
  exact ⟨lt_of_le_of_lt hfinal (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (wkpENorm_lt_top hf)),
    hfinal⟩
set_option maxHeartbeats 1200000

/-- ofReal a * ((m : ℝ≥0∞) * X) = ofReal (a * m) * X。 -/
theorem ofReal_mul_natCast_mul' {a : ℝ} (ha : 0 ≤ a) (m : ℕ) (X : ℝ≥0∞) :
    ENNReal.ofReal a * ((m : ℝ≥0∞) * X) = ENNReal.ofReal (a * (m : ℝ)) * X := by
  rw [← ENNReal.ofReal_natCast (n := m), ← mul_assoc, ← ENNReal.ofReal_mul ha]

/-- **一般 Sobolev 不等式（k < n/p）的整体（univ 上、紧支撑）版本**。
按 k 归纳，每步把 GNS 作用于一族紧支撑的弱导数代表，指数由 p 变为 p*。 -/
theorem general_sobolev_lt_global {n : ℕ} :
    ∀ (k : ℕ) {p : ℝ}, 1 ≤ p → (k : ℝ) * p < (n : ℝ) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (hu : MemWkpOn (ENNReal.ofReal p) k Set.univ u), HasCompactSupport u →
        eLpNorm u (ENNReal.ofReal (sobolevIneq.generalExponent n k p)) volume ≤
          ENNReal.ofReal C * wkpENorm (ENNReal.ofReal p) k Set.univ u hu := by
  intro k
  induction k with
  | zero =>
      intro p hp hk
      have hn0 : (0 : ℝ) < n := by
        have h0 : ((0 : ℕ) : ℝ) * p < (n : ℝ) := hk
        push_cast at h0
        linarith
      have hexp : sobolevIneq.generalExponent n 0 p = p := by
        rw [sobolevIneq.generalExponent]
        simp only [Nat.cast_zero, zero_mul, sub_zero]
        exact mul_div_cancel_left₀ p (Nat.cast_ne_zero.mpr (by rintro rfl; simp at hn0))
      refine ⟨1, zero_le_one, ?_⟩
      intro u hu hc
      rw [hexp]
      simp [wkpENorm_zero_eq]
  | succ k ih =>
      intro p hp hk
      have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
      have hkR : ((k : ℝ) + 1) * p < (n : ℝ) := by
        have h := hk
        push_cast at h
        exact h
      have hpn : p < (n : ℝ) := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      have hn0 : (0 : ℝ) < n := lt_trans hp0 hpn
      set ps : ℝ := sobolevIneq.conjugateExponent n p with hpsdef
      have hps1 : 1 < ps := by
        rw [hpsdef]
        exact sobolevIneq.conjugateExponent_gt_one hp hpn
      have hps0 : 0 < ps := lt_trans zero_lt_one hps1
      have hkps : (k : ℝ) * ps < (n : ℝ) := by
        have e3 : 1 / ps = 1 / p - 1 / (n : ℝ) := sobolevIneq.one_div_conjugateExponent hp0 hpn
        rw [← lt_div_iff₀ hps0]
        have hdiv : (n : ℝ) / ps = (n : ℝ) / p - 1 := by
          rw [div_eq_mul_one_div, e3]
          field_simp
        rw [hdiv, lt_sub_iff_add_lt]
        rw [lt_div_iff₀ hp0]
        push_cast
        linarith
      obtain ⟨Cw, hCw, hw⟩ := w1p_univ_estimate (n := n) hp hpn
      obtain ⟨Ck, hCk, hIH⟩ := ih (p := ps) (le_of_lt hps1) hkps
      have hexp : sobolevIneq.generalExponent n k ps = sobolevIneq.generalExponent n (k + 1) p := by
        have h1 : (0 : ℝ) < sobolevIneq.generalExponent n k ps :=
          sobolevIneq.generalExponent_pos hps0 hkps
        have hk1 : ((k + 1 : ℕ) : ℝ) * p < (n : ℝ) := by
          have h := hkR
          push_cast at h ⊢
          exact h
        have h2 : (0 : ℝ) < sobolevIneq.generalExponent n (k + 1) p :=
          sobolevIneq.generalExponent_pos hp0 hk1
        have e1 : (sobolevIneq.generalExponent n k ps)⁻¹ = ps⁻¹ - (k : ℝ) / (n : ℝ) := by
          rw [← one_div, ← one_div]
          exact sobolevIneq.one_div_generalExponent hps0 hkps
        have e2 : (sobolevIneq.generalExponent n (k + 1) p)⁻¹ =
            p⁻¹ - ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by
          rw [← one_div, ← one_div]
          exact sobolevIneq.one_div_generalExponent hp0 hk1
        have e3 : ps⁻¹ = p⁻¹ - (n : ℝ)⁻¹ := by
          rw [← one_div, ← one_div, ← one_div]
          exact sobolevIneq.one_div_conjugateExponent hp0 hpn
        refine inv_inj.mp ?_
        rw [e1, e2, e3]
        push_cast
        ring
      refine ⟨Ck * ((listsUpTo (n := n) k).card : ℝ) * (Cw * ((n : ℝ) + 1)),
        mul_nonneg (mul_nonneg hCk (Nat.cast_nonneg _)) (mul_nonneg hCw (by positivity)), ?_⟩
      intro u₂ hu₂ hc₂
      obtain ⟨G, hwspec, hcc, hmem, hder⟩ := MemWkpOn.exists_compactSupport_jet hu₂ hc₂
      set W : ℝ≥0∞ := wkpENorm (ENNReal.ofReal p) (k + 1) Set.univ u₂ hu₂ with hWdef
      have hmemG : ∀ (is : MultiIndex n), is.length ≤ k →
          MemWkpOn (ENNReal.ofReal p) 1 Set.univ (G is) := by
        intro is his
        intro is' his'1
        rcases is' with _ | ⟨i, is2⟩
        · exact ⟨G is, hasWeakDerivMulti_nil (G is),
            by simpa using hmem is (Nat.le_trans his (Nat.le_succ k))⟩
        · rcases is2 with _ | ⟨j, is3⟩
          · exact ⟨G (i :: is), ⟨G is, hasWeakDerivMulti_nil (G is),
              hder is (Nat.le_trans his (Nat.le_succ k)) i
                (by rw [List.length_cons]; exact Nat.succ_le_succ his)⟩,
              by simpa using hmem (i :: is) (by rw [List.length_cons]; exact Nat.succ_le_succ his)⟩
          · simp only [List.length_cons] at his'1
            omega
      have hper : ∀ (is : MultiIndex n) (his : is.length ≤ k)
          (is' : MultiIndex n) (his' : is'.length ≤ 1) (g : EuclideanSpace ℝ (Fin n) → ℝ),
          HasWeakDerivMulti (G is) is' g → MemLp g (ENNReal.ofReal p) (volume.restrict Set.univ) →
          eLpNorm g (ENNReal.ofReal p) (volume.restrict Set.univ) ≤ W := by
        intro is his is' his' g hgw hgm
        rcases is' with _ | ⟨i, is2⟩
        · have hg : g = G is := hgw
          rw [hg]
          have hchoose : HasWeakDerivMulti u₂ is
              (Classical.choose (hu₂ is (Nat.le_trans his (Nat.le_succ k)))) :=
            (Classical.choose_spec (hu₂ is (Nat.le_trans his (Nat.le_succ k)))).1
          have hae1 : G is =ᵐ[volume]
              Classical.choose (hu₂ is (Nat.le_trans his (Nat.le_succ k))) :=
            HasWeakDerivMulti.ae_eq (hwspec is (Nat.le_trans his (Nat.le_succ k))) hchoose
          rw [eLpNorm_congr_ae (ae_restrict_of_ae hae1), hWdef]
          exact wkpENorm_ge_choose hu₂ is (Nat.le_trans his (Nat.le_succ k))
        · rcases is2 with _ | ⟨j, is3⟩
          · obtain ⟨h0, hh0, hg0⟩ := hgw
            have h0eq : h0 = G is := hh0
            rw [h0eq] at hg0
            have hder' := hder is (Nat.le_trans his (Nat.le_succ k)) i
              (by rw [List.length_cons]; exact Nat.succ_le_succ his)
            have hae' : g =ᵐ[volume] G (i :: is) := HasWeakDeriv.ae_eq hg0 hder'
            have hchoose : HasWeakDerivMulti u₂ (i :: is)
                (Classical.choose (hu₂ (i :: is)
                  (by rw [List.length_cons]; exact Nat.succ_le_succ his))) :=
              (Classical.choose_spec (hu₂ (i :: is)
                (by rw [List.length_cons]; exact Nat.succ_le_succ his))).1
            have hae1 : G (i :: is) =ᵐ[volume]
                Classical.choose (hu₂ (i :: is)
                  (by rw [List.length_cons]; exact Nat.succ_le_succ his)) :=
              HasWeakDerivMulti.ae_eq (hwspec (i :: is)
                (by rw [List.length_cons]; exact Nat.succ_le_succ his)) hchoose
            rw [eLpNorm_congr_ae (ae_restrict_of_ae hae'), eLpNorm_congr_ae (ae_restrict_of_ae hae1),
              hWdef]
            exact wkpENorm_ge_choose hu₂ (i :: is)
              (by rw [List.length_cons]; exact Nat.succ_le_succ his)
          · simp only [List.length_cons] at his'
            omega
      have hstep : ∀ (is : MultiIndex n) (his : is.length ≤ k),
          MemLp (G is) (ENNReal.ofReal ps) volume ∧
          eLpNorm (G is) (ENNReal.ofReal ps) volume ≤
            ENNReal.ofReal Cw * (((n : ℝ≥0∞) + 1) * W) := by
        intro is his
        have hh := hw (G is) (hmemG is his) (hcc is)
        refine ⟨?_, ?_⟩
        · rw [hpsdef]
          exact hh.1
        · have hb := wkpENorm_one_le_of_forall (hf := hmemG is his) (W := W) (hper is his)
          calc eLpNorm (G is) (ENNReal.ofReal ps) volume
              = eLpNorm (G is) (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) volume := by
                rw [hpsdef]
            _ ≤ ENNReal.ofReal Cw *
                  wkpENorm (ENNReal.ofReal p) 1 Set.univ (G is) (hmemG is his) := hh.2
            _ ≤ ENNReal.ofReal Cw * (((n : ℝ≥0∞) + 1) * W) := by gcongr
      have hmemstar : MemWkpOn (ENNReal.ofReal ps) k Set.univ u₂ := by
        intro is his
        exact ⟨G is, hwspec is (Nat.le_trans his (Nat.le_succ k)), by simpa using (hstep is his).1⟩
      have hWps : wkpENorm (ENNReal.ofReal ps) k Set.univ u₂ hmemstar ≤
          ((listsUpTo (n := n) k).card : ℝ≥0∞) *
            (ENNReal.ofReal Cw * (((n : ℝ≥0∞) + 1) * W)) := by
        rw [wkpENorm]
        refine le_trans (Finset.sum_le_sum
          (g := fun _ => ENNReal.ofReal Cw * (((n : ℝ≥0∞) + 1) * W)) ?_) ?_
        · rintro ⟨is', his'⟩ -
          have his'k : is'.length ≤ k := mem_listsUpTo.mp his'
          have hchoose : HasWeakDerivMulti u₂ is' (Classical.choose (hmemstar is' his'k)) :=
            (Classical.choose_spec (hmemstar is' his'k)).1
          have hae' : Classical.choose (hmemstar is' his'k) =ᵐ[volume.restrict Set.univ] G is' :=
            ae_restrict_of_ae (HasWeakDerivMulti.ae_eq hchoose
              (hwspec is' (Nat.le_trans his'k (Nat.le_succ k))))
          rw [eLpNorm_congr_ae hae']
          simp only [Measure.restrict_univ]
          exact (hstep is' his'k).2
        · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_attach]
      calc eLpNorm u₂ (ENNReal.ofReal (sobolevIneq.generalExponent n (k + 1) p)) volume
          = eLpNorm u₂ (ENNReal.ofReal (sobolevIneq.generalExponent n k ps)) volume := by rw [hexp]
        _ ≤ ENNReal.ofReal Ck * wkpENorm (ENNReal.ofReal ps) k Set.univ u₂ hmemstar :=
            hIH u₂ hmemstar hc₂
        _ ≤ ENNReal.ofReal Ck * (((listsUpTo (n := n) k).card : ℝ≥0∞) *
              (ENNReal.ofReal Cw * (((n : ℝ≥0∞) + 1) * W))) := by gcongr
        _ = ENNReal.ofReal (Ck * ((listsUpTo (n := n) k).card : ℝ) *
              (Cw * ((n : ℝ) + 1))) * W := by
            have hcast : ((n : ℝ≥0∞) + 1) = ((n + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring
            rw [hcast]
            rw [ofReal_mul_natCast_mul' (a := Ck) (by positivity)]
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            rw [ofReal_mul_natCast_mul' (a := Ck * ((listsUpTo (n := n) k).card : ℝ) * Cw)
              (by positivity)]
            have harith : (Ck * ((listsUpTo (n := n) k).card : ℝ) * Cw) * ((n + 1 : ℕ) : ℝ) =
                Ck * ((listsUpTo (n := n) k).card : ℝ) * (Cw * ((n : ℝ) + 1)) := by
              push_cast
              ring
            rw [harith]

/-- **一般的 Sobolev 不等式，(i) k < n/p**（	heorem:ch05-一般Sobolev不等式，
eq::::--328393838382349892jsdjsu）。

设 U 有界开、∂U 为 C^1（以 sobolevIneq.HasExtension 携带），u ∈ W^{k,p}(U)，
且 k < n/p。则 u ∈ L^q(U)，1/q = 1/p - k/n，且

‖u‖_{L^q(U)} ≤ C ‖u‖_{W^{k,p}(U)}。

证明（**本轮新证**）：对 k 归纳，但**不**照搬 Evans 的「换指数再降阶」路线
（那需要 HasExtension 在**新指数** p* 下的版本，本库没有）。改为：

* 先证整体版本 general_sobolev_lt_global：u 紧支撑时，在 univ 上对 k 归纳；
* 归纳步用**已证的** w1p_univ_estimate（W^{1,p}(ℝⁿ) 的 GNS，弱导数 + 紧支撑）
  作用于 **u 的每个 k 阶弱导数代表** D^α u（|α| ≤ k）：由
  MemWkpOn.exists_compactSupport_jet 可取到紧支撑的代表，于是
  ‖D^α u‖_{L^{p*}} ≤ C ‖D^α u‖_{W^{1,p}} ≤ C(n+1)‖u‖_{W^{k+1,p}}，
  从而 u ∈ W^{k,p*}(ℝⁿ) 且半范数被控制；再用归纳假设（指数 p*、阶 k）
  得 ‖u‖_{L^{P(k+1)}} 的界，其中 P (k+1) = generalExponent n k p*；
* 最后用 HasExtension 把 u 换成紧支撑的 u'，再限制回 U
  （e_eq_restrict_of_forall_mem）。 -/
theorem sobolevIneq.general_sobolev_lt {n : ℕ} {k : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (hk : (k : ℝ) * p < (n : ℝ)) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : sobolevIneq.HasExtension (ENNReal.ofReal p) k U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : MemWkpOn (ENNReal.ofReal p) k U u),
      MemLp u (ENNReal.ofReal (sobolevIneq.generalExponent n k p)) (volume.restrict U) ∧
      eLpNorm u (ENNReal.ofReal (sobolevIneq.generalExponent n k p)) (volume.restrict U) ≤
        ENNReal.ofReal C * wkpENorm (ENNReal.ofReal p) k U u hu := by
  obtain ⟨C₁, hC₁, hext⟩ := hU
  obtain ⟨C₂, hC₂, hbound⟩ := general_sobolev_lt_global (n := n) k hp hk
  refine ⟨C₂ * C₁, mul_nonneg hC₂ hC₁, ?_⟩
  intro u hu
  obtain ⟨u', hu'wkp, hagree, hcs, hnorm⟩ := hext u hu
  have hmain : eLpNorm u' (ENNReal.ofReal (sobolevIneq.generalExponent n k p)) volume ≤
      ENNReal.ofReal C₂ * wkpENorm (ENNReal.ofReal p) k Set.univ u' hu'wkp :=
    hbound u' hu'wkp hcs
  have h1 : eLpNorm u (ENNReal.ofReal (sobolevIneq.generalExponent n k p)) (volume.restrict U) =
      eLpNorm u' (ENNReal.ofReal (sobolevIneq.generalExponent n k p)) (volume.restrict U) := by
    refine eLpNorm_congr_ae ?_
    refine ae_eq_restrict_of_forall_mem ?_ ?_ (fun x hx => (hagree x hx).symm)
    · obtain ⟨g0, hg0, hgm0⟩ := hu [] (by simp)
      rw [show g0 = u from hg0] at hgm0
      exact hgm0.aestronglyMeasurable
    · obtain ⟨g0, hg0, hgm0⟩ := hu'wkp [] (by simp)
      rw [show g0 = u' from hg0] at hgm0
      simpa using hgm0.aestronglyMeasurable.restrict
  have hfin : eLpNorm u (ENNReal.ofReal (sobolevIneq.generalExponent n k p)) (volume.restrict U) ≤
      ENNReal.ofReal (C₂ * C₁) * wkpENorm (ENNReal.ofReal p) k U u hu := by
    rw [h1]
    calc eLpNorm u' (ENNReal.ofReal (sobolevIneq.generalExponent n k p)) (volume.restrict U)
        ≤ eLpNorm u' (ENNReal.ofReal (sobolevIneq.generalExponent n k p)) volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ENNReal.ofReal C₂ * wkpENorm (ENNReal.ofReal p) k Set.univ u' hu'wkp := hmain
      _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ * wkpENorm (ENNReal.ofReal p) k U u hu) := by
          gcongr
          exact hnorm hu'wkp
      _ = ENNReal.ofReal (C₂ * C₁) * wkpENorm (ENNReal.ofReal p) k U u hu := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC₂]
  exact ⟨lt_of_le_of_lt hfin (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (wkpENorm_lt_top hu)), hfin⟩

/-- **Hölder 连续 ⇒ 有界子集上一致连续**。

设 `γ > 0`、`u` 在 `U` 上以 `γ` 为指数 Hölder 连续，则 `u` 在 `U` 与任一有界球的交上
一致连续（`UniformContinuousOnBdd`）。这是 `MemCkClosure 0` 的第二条要求，也是把
Morrey 型估计「打包」成 `C^{0,γ}(Ū)` 成员性的最后一步。 -/
theorem holderOn_uniformContinuousOnBddSucc {U : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hγ : 0 < γ) (h : HolderOn U γ u) :
    UniformContinuousOnBdd U u := by
  obtain ⟨C, hC, hb⟩ := h
  intro R _hR ε hε
  have hKpos : 0 < ε / (C + 1) := by positivity
  refine ⟨(ε / (C + 1)) ^ (1 / γ), Real.rpow_pos_of_pos hKpos _, ?_⟩
  intro x hx y hy hxy
  have hpow : ‖x - y‖ ^ γ ≤ ε / (C + 1) := by
    have h1 : ‖x - y‖ ≤ (ε / (C + 1)) ^ (1 / γ) := by
      rw [dist_eq_norm] at hxy
      exact le_of_lt hxy
    have h2 := Real.rpow_le_rpow (norm_nonneg _) h1 hγ.le
    have h3 : ((ε / (C + 1)) ^ (1 / γ)) ^ γ = ε / (C + 1) := by
      rw [← Real.rpow_mul hKpos.le]
      have h4 : 1 / γ * γ = 1 := by field_simp
      rw [h4, Real.rpow_one]
    rwa [h3] at h2
  rw [Real.dist_eq]
  calc |u x - u y| ≤ C * ‖x - y‖ ^ γ := hb x hx.1 y hy.1
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hpow hC
    _ < ε := by
        have hlt : C / (C + 1) < 1 := by
          rw [div_lt_one (by linarith : (0 : ℝ) < C + 1)]
          linarith
        have heq : C * (ε / (C + 1)) = ε * (C / (C + 1)) := by field_simp
        rw [heq]
        calc ε * (C / (C + 1)) < ε * 1 := mul_lt_mul_of_pos_left hlt hε
          _ = ε := by ring

/-- **`C^{0,γ}(Ū)` 的成员性由 Hölder 连续性打包**：`HolderOn U γ u` 且 `γ > 0` 时
`u ∈ C^{0,γ}(Ū)`。零阶时 `MemCkClosure 0 U u` 只要求 `u` 在 `U` 上连续、且在 `U`
的有界子集上一致连续，二者都由 Hölder 连续性给出。 -/
theorem memCkClosure_zero_of_holderOn {U : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hγ : 0 < γ) (h : HolderOn U γ u) :
    MemCkClosure 0 U u := by
  refine ⟨contDiffOn_zero.mpr (h.continuousOn hγ), ?_⟩
  intro α hα
  have hnil : α = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hα)
  rw [hnil]
  simpa using holderOn_uniformContinuousOnBddSucc hγ h

/-- **`C^{0,γ}(Ū)` 的成员性**：`HolderOn U γ u` 且 `γ > 0` 时 `u ∈ C^{0,γ}(Ū)`。 -/
theorem memCkGamma_zero_of_holderOn {U : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hγ : 0 < γ) (h : HolderOn U γ u) :
    MemCkGamma 0 γ U u :=
  memCkGamma_zero_iff.mpr ⟨memCkClosure_zero_of_holderOn hγ h, h⟩
/-- **一般的 Sobolev 不等式 (ii) 的 `k = 1` 情形**：`W^{1,p}(U) ⊆ C^{0,1-n/p}(Ū)`（`p > n`）。

这是 `sobolevIneq.general_sobolev_gt` 在 `k = 1` 时的**完整**结论（此时
`regularityOrder n 1 p = 0`、`gammaIndex n p = morreyExponent n p`）。
证明不需要任何新的解析工具：直接调用已证的 `sobolevIneq.w1p_bounded_estimate`
（扩张 + Morrey），再用 `memCkGamma_zero_of_holderOn` 把 Hölder 估计打包成
`C^{0,γ}(Ū)` 成员性。

该定理的作用是**验证 `general_sobolev_gt` 的陈述形式**（范数常数的位置、代表元的
存在性形式、两个半范数指标），并给出一般情形归纳的基例。 -/
theorem sobolevIneq.general_sobolev_gt_one {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (hk : (n : ℝ) < (1 : ℝ) * p) (hni : sobolevIneq.IsNonInteger n p)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : ∀ j : ℕ, sobolevIneq.HasExtension (ENNReal.ofReal p) j U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : MemWkpOn (ENNReal.ofReal p) 1 U u),
      ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
        u' =ᵐ[volume.restrict U] u ∧
        MemCkGamma (sobolevIneq.regularityOrder n 1 p) (sobolevIneq.gammaIndex n p) U u' ∧
        (∀ α : MultiIndex n, α.length ≤ sobolevIneq.regularityOrder n 1 p →
          supNormOn U (iterDeriv u' α) ≤
            ENNReal.ofReal C * wkpENorm (ENNReal.ofReal p) 1 U u hu) ∧
        (∀ α : MultiIndex n, α.length = sobolevIneq.regularityOrder n 1 p →
          holderSeminorm U (sobolevIneq.gammaIndex n p) (iterDeriv u' α) ≤
            ENNReal.ofReal C * wkpENorm (ENNReal.ofReal p) 1 U u hu) := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  have hnp : (n : ℝ) < p := by simpa using hk
  -- `n > 0`：由 `n/p` 非整数（`n = 0` 时 `n/p = 0` 是整数）
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have h1 : (Nat.floor ((n : ℝ) / p) : ℝ) < (n : ℝ) / p := hni
    have h2 : (0 : ℝ) ≤ (Nat.floor ((n : ℝ) / p) : ℝ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) < (n : ℝ) / p := lt_of_le_of_lt h2 h1
    by_contra hcon
    push Not at hcon
    have hz : (n : ℝ) = 0 := le_antisymm hcon (Nat.cast_nonneg n)
    rw [hz] at h3
    simp at h3
  have hn : 0 < n := Nat.cast_pos.mp hn0
  -- `[n/p] = 0`
  have hlt1 : (n : ℝ) / p < 1 := (div_lt_one hp0).mpr hnp
  have hfloor : Nat.floor ((n : ℝ) / p) = 0 := Nat.floor_eq_zero.mpr hlt1
  have hreg : sobolevIneq.regularityOrder n 1 p = 0 := by
    unfold sobolevIneq.regularityOrder
    rw [hfloor]
  have hgam : sobolevIneq.gammaIndex n p = sobolevIneq.morreyExponent n p := by
    unfold sobolevIneq.gammaIndex sobolevIneq.morreyExponent
    rw [hfloor]
    push_cast
    ring
  have hgram : 0 < sobolevIneq.morreyExponent n p :=
    sobolevIneq.morreyExponent_pos hn0 hnp
  obtain ⟨C, hC, hmain⟩ := sobolevIneq.w1p_bounded_estimate hn hnp (hU 1)
  refine ⟨C, hC, ?_⟩
  intro u hu
  obtain ⟨u', hae, hholder, hsup, hsem⟩ := hmain u hu
  refine ⟨u', hae, ?_, ?_, ?_⟩
  · rw [hreg, hgam]
    exact memCkGamma_zero_of_holderOn hgram hholder
  · intro α hα
    have hnil : α = [] :=
      List.eq_nil_of_length_eq_zero (by rw [hreg] at hα; exact Nat.le_zero.mp hα)
    rw [hnil]
    simpa using hsup
  · intro α hα
    have hnil : α = [] := List.eq_nil_of_length_eq_zero (by rw [hreg] at hα; exact hα)
    rw [hnil, hgam]
    simpa using hsem
/-- **弱导数 jet 的拼接（左加）**：若 `G` 是 `u` 的**全**多指标弱导数族
（`∀ is, HasWeakDerivMulti u is (G is)`），则对任意 `α`，`G α` 沿「把新指标
加在列表**前面**」的方向的弱导数仍由 `G` 给出：`HasWeakDerivMulti (G α) β (G (β ++ α))`。

**为什么不是 `G (α ++ β)`**：`HasWeakDerivMulti` 的定义是「头部最外」的递归
（`HasWeakDerivMulti u (i :: is) g = ∃ h, HasWeakDerivMulti u is h ∧ HasWeakDeriv h g i`），
即 `D^{i::is} u = ∂_i D^{is} u`。于是 `β ++ α` 恰好对应 `D^β (D^α u)`，而
`α ++ β` 对应 `D^α (D^β u)`——两者的相等需要**弱导数的 Clairaut 定理**。本引理
说明：只要始终把新指标加在**前面**，就不需要任何交换性，弱导数 jet 可以直接拼接。

这是把 `MemWkpOn p k U u` 降成 `MemWkpOn p (J+1) U (D^α u)` 的关键砖块
（见 `sobolevIneq.general_sobolev_gt` 的 `TODO(proof)`）。 -/
theorem HasWeakDerivMulti.jet_append_left {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ∀ is : MultiIndex n, HasWeakDerivMulti u is (G is)) :
    ∀ (α β : MultiIndex n), HasWeakDerivMulti (G α) β (G (β ++ α))
  | _, [] => rfl
  | α, i :: is => by
      obtain ⟨h', hh', hh'i⟩ := hG (i :: (is ++ α))
      have heq : h' =ᵐ[volume] G (is ++ α) := hh'.ae_eq (hG (is ++ α))
      exact ⟨G (is ++ α), HasWeakDerivMulti.jet_append_left hG α is,
        hh'i.congr heq (Filter.EventuallyEq.refl (ae volume) (G (i :: (is ++ α))))⟩




/-! ## 五、`W^{∞,p}(U)` 的光滑性 -/



/-- **`U` 上「有界子集一致连续」蕴含 `U` 上连续**（`UniformContinuousOnBdd` 的反射）。 -/
theorem UniformContinuousOnBdd.continuousOn {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : UniformContinuousOnBdd U f) :
    ContinuousOn f U := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδb⟩ := hf (‖x‖ + 1) (by positivity) ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, ?_⟩
  intro y hy hyx
  have hx' : x ∈ U ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (‖x‖ + 1) :=
    ⟨hx, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
  have hy' : y ∈ U ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (‖x‖ + 1) := by
    refine ⟨hy, ?_⟩
    have h1 : dist y x < 1 := lt_of_lt_of_le hyx (min_le_right _ _)
    rw [Metric.mem_ball, dist_zero_right]
    have h2 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
      calc ‖y‖ = ‖x + (y - x)‖ := by rw [show x + (y - x) = y by abel]
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
    have h3 : ‖y - x‖ = dist y x := by rw [dist_eq_norm]
    linarith
  have hyx' : dist x y < min δ 1 := by rwa [dist_comm] at hyx
  have h := hδb x hx' y hy' (lt_of_lt_of_le hyx' (min_le_left _ _))
  rwa [dist_comm (f x) (f y)] at h

/-- **有界集上「有界子集一致连续」的函数有界**。

证明用紧性：若 `|f|` 在 `U` 上无界，取 `y k ∈ U` 使 `|f (y k)| > k`；`U` 有界故
`closure U` 紧，`y` 有收敛子列，子列上任意两点最终距离 `< δ`，由一致连续性得
`f` 在这些点上的值相差 `< 1`，与 `|f (y k)| > k` 矛盾。 -/
theorem exists_bound_of_uniformContinuousOnBdd {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUb : Bornology.IsBounded U) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : UniformContinuousOnBdd U f) : ∃ C : ℝ, ∀ x ∈ U, |f x| ≤ C := by
  classical
  obtain ⟨R, hRpos, hR⟩ := hUb.subset_ball_lt 0 (0 : EuclideanSpace ℝ (Fin n))
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ k : ℕ, ∃ x : EuclideanSpace ℝ (Fin n), x ∈ U ∧ (k : ℝ) < |f x| :=
    fun k => hcon (k : ℝ)
  choose y hyU hyb using hcon'
  obtain ⟨δ, hδ, hδb⟩ := hf R hRpos.le (1 : ℝ) one_pos
  have hyball : ∀ k : ℕ, y k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
    fun k => Metric.ball_subset_closedBall (hR (hyU k))
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq hyball
  have hnear : ∀ᶠ k : ℕ in Filter.atTop, dist (y (φ k)) a < δ / 2 := by
    have hb : Metric.ball a (δ / 2) ∈ 𝓝 a := Metric.ball_mem_nhds a (by positivity)
    exact hlim.eventually hb
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hnear
  have hkey : ∀ k : ℕ, N ≤ k → |f (y (φ k)) - f (y (φ N))| < 1 := by
    intro k hk
    have h1 : dist (y (φ k)) a < δ / 2 := hN k hk
    have h2 : dist a (y (φ N)) < δ / 2 := by
      rw [dist_comm]; exact hN N le_rfl
    have hdist : dist (y (φ k)) (y (φ N)) < δ := by
      calc dist (y (φ k)) (y (φ N)) ≤ dist (y (φ k)) a + dist a (y (φ N)) :=
            dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add h1 h2
        _ = δ := by ring
    have h := hδb (y (φ k)) ⟨hyU _, hR (hyU _)⟩ (y (φ N)) ⟨hyU _, hR (hyU _)⟩ hdist
    simpa only [Real.dist_eq] using h
  obtain ⟨m, hm⟩ := exists_nat_gt (|f (y (φ N))| + 1)
  have h1 := hkey (max N m) (le_max_left N m)
  have h2 : (m : ℝ) ≤ ((max N m : ℕ) : ℝ) := by exact_mod_cast le_max_right N m
  have h3 : ((max N m : ℕ) : ℝ) ≤ ((φ (max N m) : ℕ) : ℝ) := by
    exact_mod_cast hφ.id_le (max N m)
  have h4 : ((max N m : ℕ) : ℝ) < |f (y (φ (max N m)))| :=
    lt_of_le_of_lt h3 (hyb (φ (max N m)))
  have h5 : |f (y (φ (max N m)))| < |f (y (φ N))| + 1 := by
    have h6 : |f (y (φ (max N m)))| =
        |f (y (φ N)) + (f (y (φ (max N m))) - f (y (φ N)))| := by ring_nf
    rw [h6]
    calc |f (y (φ N)) + (f (y (φ (max N m))) - f (y (φ N)))|
        ≤ |f (y (φ N))| + |f (y (φ (max N m))) - f (y (φ N))| := abs_add_le _ _
      _ < |f (y (φ N))| + 1 := by linarith
  linarith

/-- **`C^∞(Ū) ⊆ W^{∞,p}(U)`**（`theorem:ch05-Winfty光滑性` (2) 的反向包含）。

设 `U` 有界开（有限测度）。若 `v ∈ C^∞(Ū)`（各阶迭代导数在 `U` 上一致连续），
且 `v` 的各阶经典迭代导数同时是它自己的**全局弱导数**，则 `v ∈ W^{∞,p}(U)`。

TODO(statement fixed): 原陈述（只有 `MemCinftyClosure U v` 一条假设）**为假**，因为
`U` 之外完全不受约束，而 `HasWeakDeriv` / `MemWkpOn` 用的都是**全局**弱导数
（试验函数取遍 `C_c^∞(ℝⁿ)`）：
1. `HasWeakDeriv u g i` 的定义里含 `LocallyIntegrable u volume`，是全局要求；
2. 即使 `v` 局部可积，它的全局弱导数也依赖 `v` 在 `U` 外的取值。

反例（`n = 1`）：`U = Set.Ioo 0 1`，`v x = 0`（`x ∈ U`），`v x = (x - 2)⁻¹ ^ 2`
（`x ∉ U`）。`MemCinftyClosure U v` 成立（`v` 在 `U` 上恒为 `0`，各阶导数一致连续），
但 `v` 在 `x = 2` 附近不可积，故 `¬ LocallyIntegrable v volume`，于是不存在任何
`g` 使 `HasWeakDeriv v g i`，从而 `MemWkpOn p 1 U v` 为假。
（注：只需一处 `v` 在 `U` 外不可积即可；`MemCinftyClosure` 对此毫无约束。）

故补上缺的粘合假设 `hvw`。补上后陈述为真且已证：`MemCinftyClosure` 给出各阶迭代
导数的**一致连续性**（`UniformContinuousOnBdd`），配合 `U` 有界即得它们在 `U` 上
有界（`exists_bound_of_uniformContinuousOnBdd`），再用 `MemLp.of_bound` 得
`D^α v ∈ L^p(U)`；测度有限性来自 `[IsFiniteMeasure (volume.restrict U)]`。

全局 `C^∞` 版本见 `sobolevIneq.memSobolevInftyOn_of_bounded_iterDeriv`。 -/
theorem sobolevIneq.memSobolevInftyOn_of_memCinftyClosure {n : ℕ} {p : ℝ≥0∞} (_hp : 1 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    [IsFiniteMeasure (volume.restrict U)]
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : sobolevIneq.MemCinftyClosure U v)
    (hvw : ∀ is : MultiIndex n, HasWeakDerivMulti v is (iterDeriv v is)) :
    MemSobolevInftyOn p U v := by
  intro k is his
  have huc : ContinuousOn (iterDeriv v is) U :=
    (hv k).2 is his |>.continuousOn
  obtain ⟨C, hC⟩ := exists_bound_of_uniformContinuousOnBdd hUb ((hv k).2 is his)
  exact ⟨iterDeriv v is, hvw is,
    MemLp.of_bound (huc.aestronglyMeasurable hUo.measurableSet) C
      (by
        filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
        rw [Real.norm_eq_abs]
        exact hC x hx)⟩

/-- **各阶导数有界的光滑函数属于 `W^{∞,p}(U)`**（已证）。

这是 `sobolevIneq.memSobolevInftyOn_of_memCinftyClosure` 的可证部分：
若 `u` 在**全空间**上光滑、且各阶迭代导数在 `U` 上有界，`U` 开且测度有限，
则 `u ∈ W^{∞,p}(U)`。直接由 `memWkpOn_of_bounded_iterDeriv`（`Sobolev.lean`）
对每个阶数 `k` 应用。 -/
theorem sobolevIneq.memSobolevInftyOn_of_bounded_iterDeriv {n : ℕ} {p : ℝ≥0∞}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    [IsFiniteMeasure (volume.restrict U)] {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (hb : ∀ is : MultiIndex n, ∃ C : ℝ, ∀ x ∈ U, |iterDeriv u is x| ≤ C) :
    MemSobolevInftyOn p U u :=
  fun _k => memWkpOn_of_bounded_iterDeriv hu hUo (fun is _ => hb is)



/-! ## 六、弱导数 jet 的经典化（把弱导数组装成真正的 C^m 函数）

本节把「弱导数 jet」升级为「真正的经典导数」：若一族函数 H 在**每个**多指标上互相
是弱导数关系（H (i :: α) 是 H α 沿方向 i 的弱导数）、且每个 H α 都连续，则

* 连续函数沿坐标方向的**经典方向导数**等于弱导数（hasDerivAt_sliceAt_of_hasWeakDeriv）；
* H [] 在每个点 **Fréchet 可微**，且 fderiv 由该 jet 给出
  （hasFDerivAt_of_hasWeakDeriv_continuous）；

这正是把 Morrey 给出的各阶 Hölder 代表元拼成**同一个** C^m 函数所缺的关键一步
（general_sobolev_gt 的 TODO(proof) 中列为结构性障碍 2、3）。所用的工具：
lineIntegral 的线段公式（逐点化：lineIntegral_sub_eq_integral_of_hasWeakDeriv）、
阶梯路径 stairPt 与望远镜求和 stairPt_telescope（把 Fréchet 可微性归约到
各坐标方向的方向导数）。 -/

variable {n : ℕ}


/-- **Hölder 指数在指数变小时单调**（有界集上）。 -/
theorem holderOn_mono_exponent {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUb : Bornology.IsBounded U) {γ γ' : ℝ} (hγ : 0 < γ) (hγγ : γ ≤ γ')
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : HolderOn U γ' f) :
    HolderOn U γ f := by
  obtain ⟨C, hC, hb⟩ := hf
  obtain ⟨R, hR, hRU⟩ := hUb.subset_ball_lt 0 (0 : EuclideanSpace ℝ (Fin n))
  refine ⟨C * (2 * R) ^ (γ' - γ), mul_nonneg hC (Real.rpow_nonneg (by linarith) _), ?_⟩
  intro x hx y hy
  have hx' : ‖x‖ < R := by simpa using hRU hx
  have hy' : ‖y‖ < R := by simpa using hRU hy
  have hdist : ‖x - y‖ ≤ 2 * R := by
    have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
    linarith
  have hγ' : (0:ℝ) < γ' := lt_of_lt_of_le hγ hγγ
  rcases lt_or_eq_of_le (norm_nonneg (x - y)) with hpos | hzero
  · have hsplit : ‖x - y‖ ^ γ' = ‖x - y‖ ^ γ * ‖x - y‖ ^ (γ' - γ) := by
      rw [← Real.rpow_add hpos]
      congr 1
      ring
    calc |f x - f y| ≤ C * ‖x - y‖ ^ γ' := hb x hx y hy
      _ = C * (‖x - y‖ ^ γ * ‖x - y‖ ^ (γ' - γ)) := by rw [hsplit]
      _ ≤ C * (‖x - y‖ ^ γ * (2 * R) ^ (γ' - γ)) := by gcongr
      _ = C * (2 * R) ^ (γ' - γ) * ‖x - y‖ ^ γ := by ring
  · have hz : ‖x - y‖ = 0 := hzero.symm
    have hz' : ‖x - y‖ ^ γ' = 0 := by rw [hz, Real.zero_rpow (ne_of_gt hγ')]
    have hz2 : ‖x - y‖ ^ γ = 0 := by rw [hz, Real.zero_rpow (ne_of_gt hγ)]
    calc |f x - f y| ≤ C * ‖x - y‖ ^ γ' := hb x hx y hy
      _ = 0 := by rw [hz', mul_zero]
      _ = C * (2 * R) ^ (γ' - γ) * ‖x - y‖ ^ γ := by rw [hz2, mul_zero]

/-- **线段公式的逐点化**：连续代表元 + 连续弱导数时，线段公式对一切点成立。 -/
theorem lineIntegral_sub_eq_integral_of_hasWeakDeriv' {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    {i : Fin n} (h : HasWeakDeriv u g i) (hu : Continuous u) (hg : Continuous g) :
    ∀ (x : EuclideanSpace ℝ (Fin n)) (a b : ℝ),
      u (sliceAt i x b) - u (sliceAt i x a) = ∫ t in a..b, g (sliceAt i x t) := by
  have hae := lineIntegral_sub_eq_integral_of_hasWeakDeriv h hu
  intro x a b
  have hcontF : Continuous fun x => u (sliceAt i x b) - u (sliceAt i x a) := by
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin n) => sliceAt i x b := by
      unfold sliceAt; fun_prop
    have h2 : Continuous fun x : EuclideanSpace ℝ (Fin n) => sliceAt i x a := by
      unfold sliceAt; fun_prop
    exact (hu.comp h1).sub (hu.comp h2)
  have hcontG : Continuous fun x : EuclideanSpace ℝ (Fin n) => ∫ t in a..b, g (sliceAt i x t) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ a b
    refine hg.comp ?_
    unfold sliceAt
    fun_prop
  have hEq : Set.EqOn (fun x => u (sliceAt i x b) - u (sliceAt i x a))
      (fun x => ∫ t in a..b, g (sliceAt i x t)) Set.univ := by
    refine MeasureTheory.Measure.eqOn_open_of_ae_eq
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      ?_ isOpen_univ hcontF.continuousOn hcontG.continuousOn
    filter_upwards [MeasureTheory.ae_restrict_of_ae hae] with y hy
    exact hy a b
  exact hEq (Set.mem_univ x)

/-- **方向导数 = 弱导数**（弱导数连续时）：连续函数沿坐标方向的经典导数就是弱导数。 -/
theorem hasDerivAt_sliceAt_of_hasWeakDeriv {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) (hu : Continuous u) (hg : Continuous g)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s => u (sliceAt i x s)) (g x) (x i) := by
  have hF := lineIntegral_sub_eq_integral_of_hasWeakDeriv' h hu hg
  have hgc : Continuous fun t : ℝ => g (sliceAt i x t) := hg.comp (continuous_sliceAt i x)
  have hderiv : HasDerivAt (fun s => ∫ t in (x i)..s, g (sliceAt i x t))
      (g (sliceAt i x (x i))) (x i) :=
    intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable (x i) (x i))
      (hgc.stronglyMeasurableAtFilter volume (𝓝 (x i))) hgc.continuousAt
  have hderiv' : HasDerivAt (fun s => u x + ∫ t in (x i)..s, g (sliceAt i x t)) (g x) (x i) := by
    simpa using hderiv.const_add (u x)
  refine (Filter.EventuallyEq.hasDerivAt_iff ?_).mpr hderiv'
  filter_upwards with s
  have h1 := hF x (x i) s
  rw [sliceAt_self] at h1
  linarith

theorem abs_coord_le_norm_si (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) : |v j| ≤ ‖v‖ := by
  have h1 : inner ℝ (EuclideanSpace.single j (1:ℝ)) v = v j := by
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [← h1]
  calc |inner ℝ (EuclideanSpace.single j (1:ℝ)) v|
      ≤ ‖EuclideanSpace.single j (1:ℝ)‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ = ‖v‖ := by simp


noncomputable def axisVec (k : ℕ) (hk : k < n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨k, hk⟩ (1:ℝ)

theorem axisVec_eq_single {k : ℕ} (hk : k < n) :
    axisVec (n := n) k hk = EuclideanSpace.single ⟨k, hk⟩ (1:ℝ) := rfl

theorem axisVec_apply {k : ℕ} (hk : k < n) (j : Fin n) :
    (axisVec (n := n) k hk).ofLp j = if j = ⟨k, hk⟩ then 1 else 0 := by
  simp only [axisVec_eq_single, PiLp.single_apply]

@[simp] theorem norm_axisVec {k : ℕ} (hk : k < n) : ‖axisVec (n := n) k hk‖ = 1 := by
  rw [axisVec]
  simp

noncomputable def stairPt (x y : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j => if (j : ℕ) < k then y j else x j)

theorem stairPt_apply (x y : EuclideanSpace ℝ (Fin n)) (k : ℕ) (j : Fin n) :
    stairPt x y k j = if (j : ℕ) < k then y j else x j := by
  simp [stairPt]

theorem stairPt_zero (x y : EuclideanSpace ℝ (Fin n)) : stairPt x y 0 = x := by
  ext j
  simp [stairPt_apply]

theorem stairPt_of_le {x y : EuclideanSpace ℝ (Fin n)} {k : ℕ} (hk : n ≤ k) :
    stairPt x y k = y := by
  ext j
  simp [stairPt_apply, lt_of_lt_of_le j.isLt hk]

theorem stairPt_coord_self {x y : EuclideanSpace ℝ (Fin n)} {k : ℕ} (hk : k < n) :
    stairPt x y k ⟨k, hk⟩ = x ⟨k, hk⟩ := by
  rw [stairPt_apply]
  simp


theorem stairPt_succ {x y : EuclideanSpace ℝ (Fin n)} {k : ℕ} (hk : k < n) :
    stairPt x y (k + 1) = sliceAt ⟨k, hk⟩ (stairPt x y k) (y ⟨k, hk⟩) := by
  have hsingle : ∀ j : Fin n,
      (EuclideanSpace.single ⟨k, hk⟩ (1:ℝ) : EuclideanSpace ℝ (Fin n)).ofLp j
        = if j = ⟨k, hk⟩ then 1 else 0 := by
    intro j
    rw [PiLp.single_apply]
  ext j
  rw [sliceAt_apply, stairPt_apply, stairPt_apply]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsingle]
  by_cases hj : j = ⟨k, hk⟩
  . subst hj
    rw [stairPt_coord_self hk]
    simp
  . have hjk : ((j : ℕ)) ≠ k := fun h => hj (Fin.ext h)
    rw [if_neg hj, if_neg (lt_irrefl k), mul_zero, add_zero, stairPt_apply]
    by_cases h : ((j : ℕ)) < k
    . rw [if_pos h, if_pos (Nat.lt_succ_of_lt h)]
    . rw [if_neg h, if_neg (by omega)]

theorem stairPt_diff_succ {x y : EuclideanSpace ℝ (Fin n)} {k : ℕ} (hk : k < n) :
    stairPt x y (k + 1) - x
      = (stairPt x y k - x)
        + (y ⟨k, hk⟩ - x ⟨k, hk⟩) • (axisVec (n := n) k hk) := by
  rw [stairPt_succ hk, sliceAt_apply, stairPt_coord_self hk, axisVec_eq_single]
  abel

theorem stairPt_sub_norm_le (x y : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖stairPt x y k - x‖ ≤ (k : ℝ) * ‖y - x‖ := by
  induction k with
  | zero =>
      rw [stairPt_zero]
      simp
  | succ k ih =>
      rcases Nat.lt_or_ge k n with hk | hk
      . rw [stairPt_diff_succ hk]
        have hcoord : |y ⟨k, hk⟩ - x ⟨k, hk⟩| ≤ ‖y - x‖ := by
          simpa only [PiLp.sub_apply] using abs_coord_le_norm_si (y - x) ⟨k, hk⟩
        have hsingle : ‖(y ⟨k, hk⟩ - x ⟨k, hk⟩) • (axisVec (n := n) k hk)‖
            = |y ⟨k, hk⟩ - x ⟨k, hk⟩| := by
          rw [norm_smul, Real.norm_eq_abs]
          simp
        calc ‖(stairPt x y k - x) + (y ⟨k, hk⟩ - x ⟨k, hk⟩) • axisVec (n := n) k hk‖
            ≤ ‖stairPt x y k - x‖
              + ‖(y ⟨k, hk⟩ - x ⟨k, hk⟩) • axisVec (n := n) k hk‖ :=
              norm_add_le _ _
          _ = ‖stairPt x y k - x‖ + |y ⟨k, hk⟩ - x ⟨k, hk⟩| := by rw [hsingle]
          _ ≤ (k : ℝ) * ‖y - x‖ + ‖y - x‖ := by
              have := ih
              linarith
          _ = ((k + 1 : ℕ) : ℝ) * ‖y - x‖ := by push_cast; ring
      . have h2 : stairPt x y (k + 1) = y := stairPt_of_le (by omega)
        rw [h2]
        have hk1 : (1:ℝ) ≤ (k : ℝ) + 1 := by
          have : (0:ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith
        calc ‖y - x‖ = 1 * ‖y - x‖ := by ring
          _ ≤ ((k : ℝ) + 1) * ‖y - x‖ := by gcongr
          _ = ((k + 1 : ℕ) : ℝ) * ‖y - x‖ := by push_cast; ring


/-- 阶梯求和（望远镜恒等式）。 -/
theorem stairPt_telescope (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    u y - u x = ∑ k ∈ Finset.range n,
      (u (stairPt x y (k + 1)) - u (stairPt x y k)) := by
  have h : ∀ m : ℕ, (∑ k ∈ Finset.range m,
      (u (stairPt x y (k + 1)) - u (stairPt x y k))) = u (stairPt x y m) - u (stairPt x y 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [h n, stairPt_zero, stairPt_of_le le_rfl]


theorem abs_sub_le_abs_sub_of_mem_uIcc {a b t : ℝ} (ht : t ∈ Set.uIcc a b) :
    |t - a| ≤ |b - a| := by
  rcases le_total a b with hab | hab
  · rw [Set.uIcc_of_le hab] at ht
    rw [abs_of_nonneg (by linarith [ht.1] : (0:ℝ) ≤ t - a),
      abs_of_nonneg (by linarith [ht.1] : (0:ℝ) ≤ b - a)]
    linarith [ht.2]
  · rw [Set.uIcc_of_ge hab] at ht
    rw [abs_of_nonpos (by linarith [ht.2] : t - a ≤ 0),
      abs_of_nonpos (by linarith [ht.2] : b - a ≤ 0)]
    linarith [ht.1]

/-- **连续弱导数就是经典导数**：若 `u` 连续、且关于每个坐标方向 `i` 的弱导数 `g i`
存在且连续，则 `u` 在每一点 `x` 处 Fréchet 可微，且
`fderiv u x = ∑ i, g i x • dualBasis n i`。

对应笔记 `\label{proposition:ch05-连续弱导数}`。 -/
theorem hasFDerivAt_of_hasWeakDeriv_continuous {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hwk : ∀ i, HasWeakDeriv u (g i) i) (hu : Continuous u) (hg : ∀ i, Continuous (g i))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt u (∑ i : Fin n, g i x • dualBasis n i) x := by
  classical
  have hline : ∀ (i : Fin n) (p : EuclideanSpace ℝ (Fin n)) (a b : ℝ),
      u (sliceAt i p b) - u (sliceAt i p a) = ∫ t in a..b, g i (sliceAt i p t) :=
    fun i => lineIntegral_sub_eq_integral_of_hasWeakDeriv' (hwk i) hu (hg i)
  have hLapply : (∑ i : Fin n, g i x • dualBasis n i)
      = fun d : EuclideanSpace ℝ (Fin n) => ∑ i : Fin n, g i x * (d i) := by
    funext d
    rw [ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul, dualBasis_apply])
  refine (hasFDerivAt_iff_isLittleO_nhds_zero).mpr ?_
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hn1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hε' : 0 < ε / ((n:ℝ) + 1) := div_pos hε hn1
  have hev : ∀ᶠ z in 𝓝 x, ∀ k : Fin n, |g k z - g k x| < ε / ((n:ℝ) + 1) := by
    rw [Filter.eventually_all]
    intro k
    have hc : ContinuousAt (fun z => |g k z - g k x|) x :=
      ((hg k).sub continuous_const).abs.continuousAt
    have h0 : |g k x - g k x| < ε / ((n:ℝ) + 1) := by
      rw [sub_self, abs_zero]
      exact hε'
    exact hc.eventually (isOpen_Iio.mem_nhds h0)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine Metric.mem_nhds_iff.mpr ⟨δ / ((n:ℝ) + 1), by positivity, fun y hy => ?_⟩
  rw [hLapply]
  have hynorm : ‖y‖ < δ / ((n:ℝ) + 1) := by simpa using hy
  set Y : EuclideanSpace ℝ (Fin n) := x + y with hYdef
  have hYx : Y - x = y := by rw [hYdef]; abel
  have hYsmall : ‖Y - x‖ < δ / ((n:ℝ) + 1) := by rw [hYx]; exact hynorm
  have hpath : ∀ (k : ℕ) (hk : k < n) (t : ℝ), t ∈ Set.uIcc (x ⟨k, hk⟩) (Y ⟨k, hk⟩) →
      ‖sliceAt ⟨k, hk⟩ (stairPt x Y k) t - x‖ < δ := by
    intro k hk t ht
    have heq : sliceAt ⟨k, hk⟩ (stairPt x Y k) t - x
        = (stairPt x Y k - x) + (t - x ⟨k, hk⟩) • axisVec (n := n) k hk := by
      rw [sliceAt_apply, stairPt_coord_self hk, axisVec_eq_single]
      abel
    have h1 : ‖sliceAt ⟨k, hk⟩ (stairPt x Y k) t - x‖
        ≤ ‖stairPt x Y k - x‖ + |t - x ⟨k, hk⟩| := by
      rw [heq]
      calc ‖(stairPt x Y k - x) + (t - x ⟨k, hk⟩) • axisVec (n := n) k hk‖
          ≤ ‖stairPt x Y k - x‖ + ‖(t - x ⟨k, hk⟩) • axisVec (n := n) k hk‖ := norm_add_le _ _
        _ = ‖stairPt x Y k - x‖ + |t - x ⟨k, hk⟩| := by
            rw [norm_smul, norm_axisVec, Real.norm_eq_abs, mul_one]
    have h2 : ‖stairPt x Y k - x‖ ≤ (k:ℝ) * ‖Y - x‖ := stairPt_sub_norm_le x Y k
    have h3 : |t - x ⟨k, hk⟩| ≤ ‖Y - x‖ := by
      have h4 : |t - x ⟨k, hk⟩| ≤ |Y ⟨k, hk⟩ - x ⟨k, hk⟩| := abs_sub_le_abs_sub_of_mem_uIcc ht
      have h5 : |Y ⟨k, hk⟩ - x ⟨k, hk⟩| ≤ ‖Y - x‖ := by
        simpa only [PiLp.sub_apply] using abs_coord_le_norm_si (Y - x) ⟨k, hk⟩
      linarith
    have h6 : (k:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.le_of_lt hk
    have h7 : (k:ℝ) * ‖Y - x‖ ≤ (n:ℝ) * ‖Y - x‖ :=
      mul_le_mul_of_nonneg_right h6 (norm_nonneg _)
    have h10 : ‖Y - x‖ < δ / ((n:ℝ) + 1) := hYsmall
    have h11 : ((n:ℝ) + 1) * ‖Y - x‖ < δ := by
      have h12 := mul_lt_mul_of_pos_left h10 hn1
      rwa [mul_div_cancel₀ δ (ne_of_gt hn1)] at h12
    nlinarith [norm_nonneg (Y - x)]
  have hstep : ∀ (k : ℕ) (hk : k < n),
      u (stairPt x Y (k + 1)) - u (stairPt x Y k)
        = ∫ t in (x ⟨k, hk⟩)..(Y ⟨k, hk⟩), g ⟨k, hk⟩ (sliceAt ⟨k, hk⟩ (stairPt x Y k) t) := by
    intro k hk
    have hp : u (stairPt x Y k) = u (sliceAt ⟨k, hk⟩ (stairPt x Y k) (x ⟨k, hk⟩)) := by
      rw [show x ⟨k, hk⟩ = (stairPt x Y k) ⟨k, hk⟩ from (stairPt_coord_self hk).symm,
        sliceAt_self]
    rw [hp, stairPt_succ hk]
    exact hline ⟨k, hk⟩ (stairPt x Y k) (x ⟨k, hk⟩) (Y ⟨k, hk⟩)
  set A : ℕ → ℝ := fun k => if h : k < n then g ⟨k, h⟩ x * ((Y - x) ⟨k, h⟩) else 0 with hA
  set B : ℕ → ℝ := fun k => if h : k < n then
      ∫ t in (x ⟨k, h⟩)..(Y ⟨k, h⟩),
        (g ⟨k, h⟩ (sliceAt ⟨k, h⟩ (stairPt x Y k) t) - g ⟨k, h⟩ x) else 0 with hB
  have hAsum : (∑ i : Fin n, g i x * ((Y - x) i)) = ∑ k ∈ Finset.range n, A k := by
    rw [show (∑ i : Fin n, g i x * ((Y - x) i)) = ∑ i : Fin n, A (i : ℕ) from by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [hA, dif_pos i.isLt]]
    exact Fin.sum_univ_eq_sum_range (fun k => A k) n
  have htelescope : u Y - u x = ∑ k ∈ Finset.range n, (A k + B k) := by
    rw [stairPt_telescope u x Y]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkn := Finset.mem_range.mp hk
    rw [hstep k hkn]
    simp only [hA, hB, dif_pos hkn]
    have hgc : Continuous fun t : ℝ => g ⟨k, hkn⟩ (sliceAt ⟨k, hkn⟩ (stairPt x Y k) t) :=
      (hg ⟨k, hkn⟩).comp (continuous_sliceAt _ _)
    rw [intervalIntegral.integral_sub (hgc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, PiLp.sub_apply]
    ring
  have hmain : u Y - u x - (∑ i : Fin n, g i x * ((Y - x) i)) = ∑ k ∈ Finset.range n, B k := by
    rw [htelescope, hAsum, Finset.sum_add_distrib]
    ring
  have hbound : ‖∑ k ∈ Finset.range n, B k‖ ≤ ε * ‖y‖ := by
    set C : ℕ → ℝ := fun k => if h : k < n then ε / ((n:ℝ) + 1) * |Y ⟨k, h⟩ - x ⟨k, h⟩| else 0
      with hC
    have hBle : ∀ k ∈ Finset.range n, ‖B k‖ ≤ C k := by
      intro k hk
      have hkn := Finset.mem_range.mp hk
      simp only [hB, hC, dif_pos hkn]
      refine intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / ((n:ℝ) + 1)) ?_
      intro t ht
      rw [Real.norm_eq_abs]
      have hz : ‖sliceAt ⟨k, hkn⟩ (stairPt x Y k) t - x‖ < δ :=
        hpath k hkn t (Set.uIoc_subset_uIcc ht)
      exact (hδ (by rwa [dist_eq_norm]) ⟨k, hkn⟩).le
    have hCle : ∀ k ∈ Finset.range n, C k ≤ ε / ((n:ℝ) + 1) * ‖Y - x‖ := by
      intro k hk
      have hkn := Finset.mem_range.mp hk
      simp only [hC, dif_pos hkn]
      have h5 : |Y ⟨k, hkn⟩ - x ⟨k, hkn⟩| ≤ ‖Y - x‖ := by
        simpa only [PiLp.sub_apply] using abs_coord_le_norm_si (Y - x) ⟨k, hkn⟩
      exact mul_le_mul_of_nonneg_left h5 (le_of_lt hε')
    calc ‖∑ k ∈ Finset.range n, B k‖ ≤ ∑ k ∈ Finset.range n, ‖B k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, C k := Finset.sum_le_sum hBle
      _ ≤ ∑ k ∈ Finset.range n, ε / ((n:ℝ) + 1) * ‖Y - x‖ := Finset.sum_le_sum hCle
      _ = (n:ℝ) * (ε / ((n:ℝ) + 1) * ‖Y - x‖) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ε * ‖Y - x‖ := by
          have h6 : (n:ℝ) / ((n:ℝ) + 1) ≤ 1 := by
            rw [div_le_one hn1]
            linarith
          have h8 : (n:ℝ) * (ε / ((n:ℝ) + 1) * ‖Y - x‖)
              = ε * ((n:ℝ) / ((n:ℝ) + 1)) * ‖Y - x‖ := by
            field_simp
          rw [h8]
          calc ε * ((n:ℝ) / ((n:ℝ) + 1)) * ‖Y - x‖ ≤ ε * 1 * ‖Y - x‖ := by gcongr
            _ = ε * ‖Y - x‖ := by ring
      _ = ε * ‖y‖ := by rw [hYx]
  have hgoal : ‖u (x + y) - u x - (∑ i : Fin n, g i x * (y i))‖
      = ‖u Y - u x - (∑ i : Fin n, g i x * ((Y - x) i))‖ := by
    rw [hYdef, hYx]
  simp only [Set.mem_setOf_eq]
  rw [hgoal, hmain]
  exact hbound

/-- **弱导数 jet 给出经典迭代导数**。若 H 在每一层都是前一层的弱导数、且每层都连续，
则 H [] 的各阶经典迭代导数（iterDeriv）就是 H。 -/
theorem iterDeriv_eq_of_weakDerivJet {H : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hwk : ∀ (α : MultiIndex n) (i : Fin n), HasWeakDeriv (H α) (H (i :: α)) i)
    (hc : ∀ α : MultiIndex n, Continuous (H α)) :
    ∀ α : MultiIndex n, iterDeriv (H []) α = H α := by
  intro α
  induction α with
  | nil => rfl
  | cons i α ih =>
      funext x
      show (fderiv ℝ (iterDeriv (H []) α) x) (EuclideanSpace.single i (1:ℝ)) = H (i :: α) x
      rw [ih]
      have hfd : HasFDerivAt (H α) (∑ j : Fin n, H (j :: α) x • dualBasis n j) x :=
        hasFDerivAt_of_hasWeakDeriv_continuous (fun j => hwk α j) (hc α) (fun j => hc _) x
      rw [hfd.fderiv, ContinuousLinearMap.sum_apply, Finset.sum_eq_single i]
      · rw [ContinuousLinearMap.smul_apply, smul_eq_mul, dualBasis_apply]
        simp
      · intro j _ hji
        rw [ContinuousLinearMap.smul_apply, smul_eq_mul, dualBasis_apply, PiLp.single_apply]
        simp [hji]
      · intro hi
        simp at hi


/-- **由弱导数 jet 组装 C^m 函数**：若 jet 各层连续且互为弱导数，则 H [] 在开集上 C^m。 -/
theorem contDiffOn_of_weakDerivJet {m : ℕ}
    {H : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hwk : ∀ (α : MultiIndex n) (i : Fin n), HasWeakDeriv (H α) (H (i :: α)) i)
    (hc : ∀ α : MultiIndex n, Continuous (H α)) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) : ContDiffOn ℝ (m : ℕ∞) (H []) U := by
  have hderiv : ∀ (α : MultiIndex n) (x : EuclideanSpace ℝ (Fin n)),
      HasFDerivAt (H α) (fderivCand H α x) x := fun α x =>
    hasFDerivAt_of_hasWeakDeriv_continuous (fun i => hwk α i) (hc α) (fun i => hc _) x
  have hgrade : ∀ k : ℕ, k ≤ m → ∀ α : MultiIndex n, α.length = m - k →
      ContDiffOn ℝ (k : ℕ∞) (H α) U := by
    intro k
    induction k with
    | zero =>
        intro _ α _
        exact contDiffOn_zero.mpr (hc α).continuousOn
    | succ k ih =>
        intro hk α hα
        have hkm : k ≤ m := by omega
        have hlen : ∀ i : Fin n, (i :: α).length = m - k := by
          intro i
          simp only [List.length_cons]
          omega
        have hfdc : ContDiffOn ℝ (k : ℕ∞) (fderiv ℝ (H α)) U := by
          have hsum : ContDiffOn ℝ (k : ℕ∞)
              (fun x => ∑ i : Fin n, H (i :: α) x • dualBasis n i) U := by
            refine ContDiffOn.sum ?_
            intro i _
            exact ContDiffOn.smul (ih hkm (i :: α) (hlen i))
              (contDiffOn_const (c := dualBasis n i) (s := U) (𝕜 := ℝ))
          refine hsum.congr ?_
          intro x hx
          exact (hderiv α x).fderiv
        have hdiff : DifferentiableOn ℝ (H α) U :=
          fun x hx => (hderiv α x).differentiableAt.differentiableWithinAt
        have hcast : ((k : ℕ) : ℕ∞) + 1 = (((k + 1 : ℕ)) : ℕ∞) := by
          rw [← Nat.cast_one, ← Nat.cast_add]
        rw [← hcast]
        exact (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr ⟨hdiff,
          fun htop => absurd htop (by simp), hfdc⟩
  exact hgrade m le_rfl [] (by simp)


/-- **一致范数的界**：U 上逐点被 C 控制则 supNormOn U f ≤ ofReal C。 -/
theorem supNormOn_le_of_bound {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} (h : ∀ x ∈ U, |f x| ≤ C) :
    supNormOn U f ≤ ENNReal.ofReal C := by
  refine iSup_le (fun x => ?_)
  exact ENNReal.ofReal_le_ofReal (h x x.2)

/-- **Hölder 半范数的界**：U 上以常数 C 满足 γ-Hölder 条件则
holderSeminorm U γ f ≤ ofReal C。 -/
theorem holderSeminorm_le_of_bound {U : Set (EuclideanSpace ℝ (Fin n))} {γ C : ℝ}
    (hC : 0 ≤ C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ x ∈ U, ∀ y ∈ U, |f x - f y| ≤ C * ‖x - y‖ ^ γ) :
    holderSeminorm U γ f ≤ ENNReal.ofReal C := by
  rw [holderSeminorm, sSup_le_iff]
  rintro b ⟨r, ⟨x, hx, y, hy, hxy, hr⟩, rfl⟩
  rw [hr]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpos : 0 < ‖x - y‖ ^ γ :=
    Real.rpow_pos_of_pos (by rw [norm_pos_iff]; exact sub_ne_zero.mpr hxy) γ
  rw [div_le_iff₀ hpos]
  exact h x hx y hy

set_option maxHeartbeats 4000000

/-! ## 七、一般 Sobolev 不等式 (ii) 的分析砖块

本节给出 sobolevIneq.general_sobolev_gt 所需的纯分析估计：
* si_morrey_global：W^{1,q}(ℝⁿ)（q > n）的**连续代表元**与逐点 Hölder 估计；
* si_one_step：一阶降指数（GNS 作用于紧支撑弱导数表示）；
* si_descent_chain：J 次降指数的常数链；
* si_wkpENorm_le_card_mul、si_const_absorb：wkpENorm 的阶数单调性与常数拼接。 -/

/-- **Morrey 不等式的整体版本（连续代表元）**。 -/
theorem si_morrey_global {n : ℕ} {q : ℝ} (hn : 0 < n) (hnq : (n : ℝ) < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (hf : MemWkpOn (ENNReal.ofReal q) 1 Set.univ f),
      ∃ f' : EuclideanSpace ℝ (Fin n) → ℝ,
        f' =ᵐ[volume] f ∧ Continuous f' ∧
        (∀ x, |f' x| ≤ C * (wkpENorm (ENNReal.ofReal q) 1 Set.univ f hf).toReal) ∧
        (∀ x y, |f' x - f' y| ≤
          C * (wkpENorm (ENNReal.ofReal q) 1 Set.univ f hf).toReal *
            ‖x - y‖ ^ sobolevIneq.morreyExponent n q) := by
  classical
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < q := lt_trans hn0 hnq
  have hq1 : (1 : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hqe1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq1
  have hqetop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hγ : 0 < sobolevIneq.morreyExponent n q := sobolevIneq.morreyExponent_pos hn0 hnq
  have hmc : 0 ≤ gns.morreyConst n q := (gns.morreyConst_pos hq0 hnq).le
  have hhc : 0 ≤ gns.holderConst n q := (gns.holderConst_pos hq0 hnq).le
  refine ⟨(gns.holderConst n q + 2 * gns.morreyConst n q) * ((n : ℝ) + 1), by positivity, ?_⟩
  intro f hf
  have hMemu : MemLp f (ENNReal.ofReal q) volume := by
    obtain ⟨g, hg, hgm⟩ := hf [] (by simp)
    rw [hg, Measure.restrict_univ] at hgm
    exact hgm
  set G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i => Classical.choose (hf [i] (by simp)) with hGdef
  have hGspec : ∀ i : Fin n, HasWeakDerivMulti f [i] (G i) := fun i =>
    (Classical.choose_spec (hf [i] (by simp))).1
  have hGmem : ∀ i : Fin n, MemLp (G i) (ENNReal.ofReal q) volume := fun i => by
    have h : MemLp (G i) (ENNReal.ofReal q) (volume.restrict Set.univ) :=
      (Classical.choose_spec (hf [i] (by simp))).2
    rwa [Measure.restrict_univ] at h
  have hGwd : ∀ i : Fin n, HasWeakDeriv f (G i) i := by
    intro i
    obtain ⟨h, hh, hw⟩ := hGspec i
    rw [show h = f from hh] at hw
    exact hw
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hLI : LocallyIntegrable f volume := (hGwd (Classical.arbitrary (Fin n))).1
  set W : ℝ≥0∞ := wkpENorm (ENNReal.ofReal q) 1 Set.univ f hf with hWdef
  have hWtop : W ≠ ⊤ := (wkpENorm_lt_top hf).ne
  have hule : eLpNorm f (ENNReal.ofReal q) volume ≤ W := by
    have heq : Classical.choose (hf [] (by simp)) = f :=
      (Classical.choose_spec (hf [] (by simp))).1
    have h1 := wkpENorm_ge_choose hf [] (by simp)
    rw [heq, Measure.restrict_univ] at h1
    rw [hWdef]
    exact h1
  have hGle : ∀ i : Fin n, eLpNorm (G i) (ENNReal.ofReal q) volume ≤ W := by
    intro i
    have h1 : eLpNorm (G i) (ENNReal.ofReal q) (volume.restrict Set.univ) ≤
        wkpENorm (ENNReal.ofReal q) 1 Set.univ f hf :=
      wkpENorm_ge_choose hf [i] (by simp)
    rw [Measure.restrict_univ] at h1
    rw [hWdef]
    exact h1
  set Msum : ℝ≥0∞ := ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal q) volume with hMsumdef
  have hMsumle : Msum ≤ ENNReal.ofReal ((n : ℝ) * 1) * W := by
    calc Msum = ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal q) volume := rfl
      _ ≤ ∑ _i : Fin n, W := Finset.sum_le_sum fun i _ => hGle i
      _ = (n : ℝ≥0∞) * W := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal ((n : ℝ) * 1) * W := by
          rw [mul_one, ENNReal.ofReal_natCast]
  have hMsumtop : Msum ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWtop) hMsumle
  set e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hedef
  have hepos : ∀ k : ℕ, 0 < e k := by
    intro k
    simp only [hedef]
    positivity
  have he0 : Filter.Tendsto e Filter.atTop (𝓝 0) := by
    rw [hedef]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  set v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k => mollify (n := n) (e k) (hepos k) f with hvdef
  have hvcd : ∀ k : ℕ, ContDiff ℝ (↑(⊤ : ℕ∞)) (v k) := by
    intro k
    rw [hvdef]
    exact mollify_contDiff hLI (e k) (hepos k)
  have hvcd1 : ∀ k : ℕ, ContDiff ℝ 1 (v k) := fun k => (hvcd k).of_le (by simp)
  have hgradk : ∀ k : ℕ, eLpNorm (fun x => ‖fderiv ℝ (v k) x‖) (ENNReal.ofReal q) volume
      ≤ Msum := by
    intro k
    have h1 := sobolevIneq.eLpNorm_gradNorm_le_sum_iterDeriv (μ := volume)
      (p := ENNReal.ofReal q) hqe1 (hvcd k)
    calc eLpNorm (sobolevIneq.gradNorm (v k)) (ENNReal.ofReal q) volume
        ≤ ∑ i : Fin n, eLpNorm (iterDeriv (v k) [i]) (ENNReal.ofReal q) volume := h1
      _ ≤ ∑ i : Fin n, eLpNorm (G i) (ENNReal.ofReal q) volume := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hvdef]
          rw [approx_iterDeriv_mollify [i] (hGspec i) (e k) (hepos k)]
          exact lpTools_eLpNorm_mollify_le (e k) (hepos k) hqe1 hqetop (hGmem i)
  have hgradktop : ∀ k : ℕ,
      eLpNorm (fun x => ‖fderiv ℝ (v k) x‖) (ENNReal.ofReal q) volume ≠ ⊤ :=
    fun k => ne_top_of_le_ne_top hMsumtop (hgradk k)
  set Sbound : ℝ := (gns.holderConst n q + 2 * gns.morreyConst n q) * ((n : ℝ) + 1) *
    W.toReal with hSdef
  have hSnn : 0 ≤ Sbound := by
    rw [hSdef]
    have := ENNReal.toReal_nonneg (a := W)
    positivity
  have hPW : ∀ k : ℕ, eLpNorm (v k) (ENNReal.ofReal q) volume +
      eLpNorm (fun x => ‖fderiv ℝ (v k) x‖) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal ((n : ℝ) + 1) * W := by
    intro k
    have h1 : eLpNorm (v k) (ENNReal.ofReal q) volume ≤ W := by
      rw [hvdef]
      exact (lpTools_eLpNorm_mollify_le (e k) (hepos k) hqe1 hqetop hMemu).trans hule
    have h2 : eLpNorm (fun x => ‖fderiv ℝ (v k) x‖) (ENNReal.ofReal q) volume
        ≤ ENNReal.ofReal ((n : ℝ) * 1) * W := (hgradk k).trans hMsumle
    have hA : (1 : ℝ≥0∞) + ENNReal.ofReal ((n : ℝ) * 1) = ENNReal.ofReal ((n : ℝ) + 1) := by
      rw [mul_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
      congr 1
      ring
    calc eLpNorm (v k) (ENNReal.ofReal q) volume +
          eLpNorm (fun x => ‖fderiv ℝ (v k) x‖) (ENNReal.ofReal q) volume
        ≤ W + ENNReal.ofReal ((n : ℝ) * 1) * W := add_le_add h1 h2
      _ = ((1 : ℝ≥0∞) + ENNReal.ofReal ((n : ℝ) * 1)) * W := by ring
      _ = ENNReal.ofReal ((n : ℝ) + 1) * W := by rw [hA]
  have hbdd : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)), |v k x| ≤ Sbound := by
    intro k x
    have h1 := gns.supNorm_le hn hnq (hvcd1 k) x
    have h2 : ENNReal.ofReal |v k x| ≤ ENNReal.ofReal (2 * gns.morreyConst n q) *
        (ENNReal.ofReal ((n : ℝ) + 1) * W) :=
      h1.trans (mul_le_mul_of_nonneg_left (hPW k) (by positivity))
    have h2' : ENNReal.ofReal |v k x| ≤
        ENNReal.ofReal (2 * gns.morreyConst n q * ((n : ℝ) + 1)) * W := by
      calc ENNReal.ofReal |v k x|
          ≤ ENNReal.ofReal (2 * gns.morreyConst n q) * (ENNReal.ofReal ((n : ℝ) + 1) * W) := h2
        _ = ENNReal.ofReal (2 * gns.morreyConst n q * ((n : ℝ) + 1)) * W := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have h3 : |v k x| ≤ (ENNReal.ofReal (2 * gns.morreyConst n q * ((n : ℝ) + 1)) * W).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWtop)).mp h2'
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3
    have h4 : 2 * gns.morreyConst n q * ((n : ℝ) + 1) * W.toReal ≤ Sbound := by
      rw [hSdef]
      have hWr : 0 ≤ W.toReal := ENNReal.toReal_nonneg
      have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      nlinarith [hhc, hmc, hWr, hn1, mul_nonneg hWr hn1, mul_nonneg hmc hn1]
    linarith
  have hhold : ∀ (k : ℕ) (x y : EuclideanSpace ℝ (Fin n)),
      |v k x - v k y| ≤ Sbound * ‖x - y‖ ^ sobolevIneq.morreyExponent n q := by
    intro k x y
    rcases eq_or_ne x y with rfl | hxy
    · rw [sub_self, abs_zero, sub_self, norm_zero,
        Real.zero_rpow hγ.ne', mul_zero]
    · have h1 := gns.abs_sub_le_holderConst hn hnq (hvcd1 k) (hgradktop k) x y
      have hMle : (eLpNorm (fun z => ‖fderiv ℝ (v k) z‖) (ENNReal.ofReal q) volume).toReal
          ≤ ((n : ℝ) * 1) * W.toReal := by
        have h2 := ENNReal.toReal_mono hMsumtop (hgradk k)
        have h2b : Msum.toReal ≤ ((n : ℝ) * 1) * W.toReal := by
          calc Msum.toReal ≤ (ENNReal.ofReal ((n : ℝ) * 1) * W).toReal :=
                ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWtop) hMsumle
            _ = ((n : ℝ) * 1) * W.toReal := by
                rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        linarith
      have hcoef : gns.holderConst n q * ((n : ℝ) * 1) ≤
          (gns.holderConst n q + 2 * gns.morreyConst n q) * ((n : ℝ) + 1) := by
        have ha : gns.holderConst n q * ((n : ℝ) * 1) ≤ gns.holderConst n q * ((n : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left _ hhc
          linarith
        have hb : gns.holderConst n q * ((n : ℝ) + 1) ≤
            (gns.holderConst n q + 2 * gns.morreyConst n q) * ((n : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
        linarith
      have hxyn : 0 ≤ ‖x - y‖ ^ sobolevIneq.morreyExponent n q :=
        Real.rpow_nonneg (norm_nonneg _) _
      have hWr : 0 ≤ W.toReal := ENNReal.toReal_nonneg
      have h4 : gns.holderConst n q * ‖x - y‖ ^ sobolevIneq.morreyExponent n q *
            (((n : ℝ) * 1) * W.toReal) ≤
          Sbound * ‖x - y‖ ^ sobolevIneq.morreyExponent n q := by
        rw [hSdef]
        calc gns.holderConst n q * ‖x - y‖ ^ sobolevIneq.morreyExponent n q *
              (((n : ℝ) * 1) * W.toReal)
            = (gns.holderConst n q * ((n : ℝ) * 1) * W.toReal) *
              ‖x - y‖ ^ sobolevIneq.morreyExponent n q := by ring
          _ ≤ ((gns.holderConst n q + 2 * gns.morreyConst n q) * ((n : ℝ) + 1) * W.toReal) *
              ‖x - y‖ ^ sobolevIneq.morreyExponent n q := by
              apply mul_le_mul_of_nonneg_right _ hxyn
              apply mul_le_mul_of_nonneg_right hcoef hWr
          _ = (gns.holderConst n q + 2 * gns.morreyConst n q) * ((n : ℝ) + 1) * W.toReal *
              ‖x - y‖ ^ sobolevIneq.morreyExponent n q := by ring
      calc |v k x - v k y|
          ≤ gns.holderConst n q * ‖x - y‖ ^ sobolevIneq.morreyExponent n q *
            (eLpNorm (fun z => ‖fderiv ℝ (v k) z‖) (ENNReal.ofReal q) volume).toReal := h1
        _ ≤ gns.holderConst n q * ‖x - y‖ ^ sobolevIneq.morreyExponent n q *
            (((n : ℝ) * 1) * W.toReal) := by gcongr
        _ ≤ Sbound * ‖x - y‖ ^ sobolevIneq.morreyExponent n q := h4
  set f' : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => Filter.limsup (fun k => v k x) Filter.atTop with hf'def
  have hf'bdd : ∀ x : EuclideanSpace ℝ (Fin n), |f' x| ≤ Sbound := by
    intro x
    rw [hf'def]
    exact abs_limsup_le (fun k => hbdd k x)
  have hf'hold : ∀ x y : EuclideanSpace ℝ (Fin n),
      |f' x - f' y| ≤ Sbound * ‖x - y‖ ^ sobolevIneq.morreyExponent n q := by
    intro x y
    rw [hf'def]
    refine abs_limsup_sub_le ?_ ?_ ?_ ?_ (fun k => hhold k x y)
    · exact Filter.isBoundedUnder_of ⟨Sbound, fun k => (abs_le.mp (hbdd k x)).2⟩
    · refine ⟨-Sbound, fun a ha => ?_⟩
      have h1 : ∀ᶠ k in (Filter.atTop : Filter ℕ), v k x ≤ a := Filter.eventually_map.mp ha
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h1
      exact le_trans (abs_le.mp (hbdd N x)).1 (hN N le_rfl)
    · exact Filter.isBoundedUnder_of ⟨Sbound, fun k => (abs_le.mp (hbdd k y)).2⟩
    · refine ⟨-Sbound, fun a ha => ?_⟩
      have h1 : ∀ᶠ k in (Filter.atTop : Filter ℕ), v k y ≤ a := Filter.eventually_map.mp ha
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h1
      exact le_trans (abs_le.mp (hbdd N y)).1 (hN N le_rfl)
  have hf'ae : f' =ᵐ[volume] f := by
    have h := mollify_ae_tendsto hLI hepos he0
    filter_upwards [h] with x hx
    rw [hf'def]
    exact hx.limsup_eq
  have hf'cont : Continuous f' := by
    have hHo : HolderOn Set.univ (sobolevIneq.morreyExponent n q) f' :=
      ⟨Sbound, hSnn, fun x _ y _ => hf'hold x y⟩
    exact continuousOn_univ.mp (hHo.continuousOn hγ)
  refine ⟨f', hf'ae, hf'cont, ?_, ?_⟩
  · intro x
    have h := hf'bdd x
    rwa [hSdef] at h
  · intro x y
    have h := hf'hold x y
    rwa [hSdef] at h


/-- 常数吸收：m₁ * (ofReal a * (m₂ * X)) = ofReal (a * m₁ * m₂) * X。 -/
theorem si_const_absorb {a : ℝ} (ha : 0 ≤ a) (m1 m2 : ℕ) (X : ℝ≥0∞) :
    (m1 : ℝ≥0∞) * (ENNReal.ofReal a * ((m2 : ℝ≥0∞) * X))
      = ENNReal.ofReal (a * (m1 : ℝ) * (m2 : ℝ)) * X := by
  have hm1 : (0 : ℝ) ≤ (m1 : ℝ) := Nat.cast_nonneg m1
  have hm2 : (0 : ℝ) ≤ (m2 : ℝ) := Nat.cast_nonneg m2
  have key : ENNReal.ofReal (a * (m1 : ℝ) * (m2 : ℝ))
      = ENNReal.ofReal (m1 : ℝ) * (ENNReal.ofReal a * ENNReal.ofReal (m2 : ℝ)) := by
    rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hm1]
    congr 1
    ring
  rw [key, ← ENNReal.ofReal_natCast (n := m1), ← ENNReal.ofReal_natCast (n := m2)]
  ring

/-- **wkpENorm 关于阶数单调**（带基数常数）。 -/
theorem si_wkpENorm_le_card_mul {n : ℕ} {p : ℝ≥0∞} {L l : ℕ} (hl : l ≤ L)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemWkpOn p L Set.univ f) :
    wkpENorm p l Set.univ f (hf.mono hl) ≤
      ((listsUpTo (n := n) l).card : ℝ≥0∞) * wkpENorm p L Set.univ f hf := by
  rw [wkpENorm]
  refine le_trans (Finset.sum_le_sum (g := fun _ => wkpENorm p L Set.univ f hf)
    (fun is _ => ?_)) ?_
  · have hisl : is.1.length ≤ l := mem_listsUpTo.mp is.2
    have hisL : is.1.length ≤ L := le_trans hisl hl
    have hchoose : HasWeakDerivMulti f is.1 (Classical.choose ((hf.mono hl) is.1 hisl)) :=
      (Classical.choose_spec ((hf.mono hl) is.1 hisl)).1
    have hchoose2 : HasWeakDerivMulti f is.1 (Classical.choose (hf is.1 hisL)) :=
      (Classical.choose_spec (hf is.1 hisL)).1
    have hae : Classical.choose ((hf.mono hl) is.1 hisl) =ᵐ[volume]
        Classical.choose (hf is.1 hisL) :=
      HasWeakDerivMulti.ae_eq hchoose hchoose2
    calc eLpNorm (Classical.choose ((hf.mono hl) is.1 hisl)) p (volume.restrict Set.univ)
        = eLpNorm (Classical.choose (hf is.1 hisL)) p (volume.restrict Set.univ) :=
          eLpNorm_congr_ae (ae_restrict_of_ae hae)
      _ ≤ wkpENorm p L Set.univ f hf := wkpENorm_ge_choose hf is.1 hisL
  · rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]

/-- **一阶降/升指数步**：q < n、 紧支撑且  ∈ W^{L,q}(ℝⁿ)（L ≥ 1）时
 ∈ W^{L-1,q*}(ℝⁿ)，q* = nq/(n-q)，且 wkpENorm 被常数乘子控制。 -/
theorem si_one_step {n : ℕ} {q : ℝ} (hq : 1 ≤ q) (hqn : q < (n : ℝ)) :
    ∀ (L : ℕ), 1 ≤ L → ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (hf : MemWkpOn (ENNReal.ofReal q) L Set.univ f), HasCompactSupport f →
      ∃ (hmem : MemWkpOn (ENNReal.ofReal (sobolevIneq.conjugateExponent n q)) (L - 1) Set.univ f),
        wkpENorm (ENNReal.ofReal (sobolevIneq.conjugateExponent n q)) (L - 1) Set.univ f hmem ≤
          ENNReal.ofReal C * wkpENorm (ENNReal.ofReal q) L Set.univ f hf := by
  intro L hL
  classical
  obtain ⟨Cw, hCw, hw⟩ := w1p_univ_estimate (n := n) hq hqn
  have hpe1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq
  refine ⟨Cw * ((listsUpTo (n := n) (L - 1)).card : ℝ) * ((n : ℝ) + 1), by positivity, ?_⟩
  intro f hf hc
  obtain ⟨G, hwspec, hcc, hmem, hder⟩ := MemWkpOn.exists_compactSupport_jet hf hc
  set W : ℝ≥0∞ := wkpENorm (ENNReal.ofReal q) L Set.univ f hf with hWdef
  have hmemG : ∀ (is : MultiIndex n), is.length ≤ L - 1 →
      MemWkpOn (ENNReal.ofReal q) 1 Set.univ (G is) := by
    intro is his
    intro is' his'1
    rcases is' with _ | ⟨i, is2⟩
    · exact ⟨G is, hasWeakDerivMulti_nil (G is),
        by simpa using hmem is (by omega)⟩
    · rcases is2 with _ | ⟨j, is3⟩
      · exact ⟨G (i :: is), ⟨G is, hasWeakDerivMulti_nil (G is),
          hder is (by omega) i (by rw [List.length_cons]; omega)⟩,
          by simpa using hmem (i :: is) (by rw [List.length_cons]; omega)⟩
      · simp only [List.length_cons] at *
        omega
  have hper : ∀ (is : MultiIndex n) (his : is.length ≤ L - 1)
      (is' : MultiIndex n) (his' : is'.length ≤ 1) (g : EuclideanSpace ℝ (Fin n) → ℝ),
      HasWeakDerivMulti (G is) is' g → MemLp g (ENNReal.ofReal q) (volume.restrict Set.univ) →
      eLpNorm g (ENNReal.ofReal q) (volume.restrict Set.univ) ≤ W := by
    intro is his is' his' g hgw hgm
    rcases is' with _ | ⟨i, is2⟩
    · have hg : g = G is := hgw
      rw [hg]
      have hchoose : HasWeakDerivMulti f is
          (Classical.choose (hf is (by omega))) :=
        (Classical.choose_spec (hf is (by omega))).1
      have hae1 : G is =ᵐ[volume] Classical.choose (hf is (by omega)) :=
        HasWeakDerivMulti.ae_eq (hwspec is (by omega)) hchoose
      rw [eLpNorm_congr_ae (ae_restrict_of_ae hae1), hWdef]
      exact wkpENorm_ge_choose hf is (by omega)
    · rcases is2 with _ | ⟨j, is3⟩
      · obtain ⟨h0, hh0, hg0⟩ := hgw
        have h0eq : h0 = G is := hh0
        rw [h0eq] at hg0
        have hder' := hder is (by omega) i
          (by rw [List.length_cons]; omega)
        have hae' : g =ᵐ[volume] G (i :: is) := HasWeakDeriv.ae_eq hg0 hder'
        have hchoose : HasWeakDerivMulti f (i :: is)
            (Classical.choose (hf (i :: is)
              (by rw [List.length_cons]; omega))) :=
          (Classical.choose_spec (hf (i :: is)
            (by rw [List.length_cons]; omega))).1
        have hae1 : G (i :: is) =ᵐ[volume]
            Classical.choose (hf (i :: is)
              (by rw [List.length_cons]; omega)) :=
          HasWeakDerivMulti.ae_eq (hwspec (i :: is)
            (by rw [List.length_cons]; omega)) hchoose
        rw [eLpNorm_congr_ae (ae_restrict_of_ae hae'), eLpNorm_congr_ae (ae_restrict_of_ae hae1),
          hWdef]
        exact wkpENorm_ge_choose hf (i :: is)
          (by rw [List.length_cons]; omega)
      · simp only [List.length_cons] at *
        omega
  have hstep : ∀ (is : MultiIndex n) (his : is.length ≤ L - 1),
      MemLp (G is) (ENNReal.ofReal (sobolevIneq.conjugateExponent n q)) volume ∧
      eLpNorm (G is) (ENNReal.ofReal (sobolevIneq.conjugateExponent n q)) volume ≤
        ENNReal.ofReal Cw * (((n : ℝ≥0∞) + 1) * W) := by
    intro is his
    have hh := hw (G is) (hmemG is his) (hcc is)
    refine ⟨hh.1, ?_⟩
    have hb := wkpENorm_one_le_of_forall (hf := hmemG is his) (W := W) (hper is his)
    calc eLpNorm (G is) (ENNReal.ofReal (sobolevIneq.conjugateExponent n q)) volume
        ≤ ENNReal.ofReal Cw *
            wkpENorm (ENNReal.ofReal q) 1 Set.univ (G is) (hmemG is his) := hh.2
      _ ≤ ENNReal.ofReal Cw * (((n : ℝ≥0∞) + 1) * W) := by gcongr
  have hmemQ : MemWkpOn (ENNReal.ofReal (sobolevIneq.conjugateExponent n q)) (L - 1) Set.univ f :=
    fun is his => ⟨G is, hwspec is (by omega), by simpa using (hstep is his).1⟩
  refine ⟨hmemQ, ?_⟩
  rw [wkpENorm]
  refine le_trans (Finset.sum_le_sum
    (g := fun _ => ENNReal.ofReal Cw * (((n : ℝ≥0∞) + 1) * W)) (fun is _ => ?_)) ?_
  · have hisl : is.1.length ≤ L - 1 := mem_listsUpTo.mp is.2
    have hchoose : HasWeakDerivMulti f is.1 (Classical.choose (hmemQ is.1 hisl)) :=
      (Classical.choose_spec (hmemQ is.1 hisl)).1
    have hae : Classical.choose (hmemQ is.1 hisl) =ᵐ[volume] G is.1 :=
      HasWeakDerivMulti.ae_eq hchoose (hwspec is.1 (by omega))
    calc eLpNorm (Classical.choose (hmemQ is.1 hisl))
          (ENNReal.ofReal (sobolevIneq.conjugateExponent n q)) (volume.restrict Set.univ)
        = eLpNorm (G is.1)
          (ENNReal.ofReal (sobolevIneq.conjugateExponent n q)) (volume.restrict Set.univ) :=
          eLpNorm_congr_ae (ae_restrict_of_ae hae)
      _ ≤ ENNReal.ofReal Cw * (((n : ℝ≥0∞) + 1) * W) := by simpa using (hstep is.1 hisl).2
  · rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
    have hcast : ((n : ℝ≥0∞) + 1) = ((n + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring
    rw [hcast, si_const_absorb hCw ((listsUpTo (n := n) (L - 1)).card) (n + 1) W]
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]

/-- **降指数常数链**：从 W^{J+1,p}(ℝⁿ) 出发做 J 次「一阶降指数」，
每一步阶数减一、指数按共轭更新，最终得到 W^{1,Q_J}，且常数逐级相乘。 -/
theorem si_descent_chain {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hn : 0 < n)
    (J : ℕ) (hJlt : (J : ℝ) < (n : ℝ) / p) (hJle : (n : ℝ) / p < (J : ℝ) + 1) :
    ∀ (j : ℕ), j ≤ J → ∃ (Q C : ℝ), 0 ≤ C ∧ 0 < Q ∧
      (n : ℝ) / Q = (n : ℝ) / p - (j : ℝ) ∧
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
        (hf : MemWkpOn (ENNReal.ofReal p) (J + 1) Set.univ f), HasCompactSupport f →
        ∃ (hmem : MemWkpOn (ENNReal.ofReal Q) (J + 1 - j) Set.univ f),
          wkpENorm (ENNReal.ofReal Q) (J + 1 - j) Set.univ f hmem ≤
            ENNReal.ofReal C * wkpENorm (ENNReal.ofReal p) (J + 1) Set.univ f hf := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  intro j hj
  induction j with
  | zero =>
      refine ⟨p, 1, zero_le_one, hp0, ?_, ?_⟩
      · rw [Nat.cast_zero, sub_zero]
      · intro f hf hc
        exact ⟨hf, by rw [ENNReal.ofReal_one, one_mul]; exact le_rfl⟩
  | succ j ih =>
      have hj' : j ≤ J := by omega
      have hjJ : j < J := by omega
      obtain ⟨Q, Cj, hCj, hQpos, hQeq, hmain⟩ := ih hj'
      have hjt : (j : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ J)
      have h1 : (1 : ℝ) < (n : ℝ) / Q := by
        rw [hQeq]
        linarith
      have hQn : Q < (n : ℝ) := by
        have h2 : (1 : ℝ) * Q < ((n : ℝ) / Q) * Q := mul_lt_mul_of_pos_right h1 hQpos
        rwa [one_mul, div_mul_cancel₀ _ (ne_of_gt hQpos)] at h2
      have hQ1 : (1 : ℝ) ≤ Q := by
        have hnp : (n : ℝ) / p ≤ (n : ℝ) := by
          rw [div_le_iff₀ hp0]
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have h3 : (n : ℝ) / Q ≤ (n : ℝ) := by
          rw [hQeq]
          have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith
        have h4 : (n : ℝ) / Q * Q ≤ (n : ℝ) * Q := mul_le_mul_of_nonneg_right h3 (le_of_lt hQpos)
        rw [div_mul_cancel₀ _ (ne_of_gt hQpos)] at h4
        have h5 : (n : ℝ) * 1 ≤ (n : ℝ) * Q := by simpa using h4
        exact le_of_mul_le_mul_left h5 hnpos
      obtain ⟨Cst, hCst, hstep⟩ := si_one_step (n := n) (q := Q) hQ1 hQn (J + 1 - j) (by omega)
      refine ⟨sobolevIneq.conjugateExponent n Q, Cst * Cj, mul_nonneg hCst hCj,
        sobolevIneq.conjugateExponent_pos hQpos hQn, ?_, ?_⟩
      · have hrec := sobolevIneq.one_div_conjugateExponent hQpos hQn
        have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
        have hQne : Q ≠ 0 := ne_of_gt hQpos
        have hcalc : (n : ℝ) * (1 / Q - 1 / (n : ℝ)) = (n : ℝ) / Q - 1 := by
          field_simp
        rw [div_eq_mul_one_div, hrec, hcalc, hQeq]
        push_cast
        ring
      · intro f hf hc
        obtain ⟨hmemj, hbj⟩ := hmain f hf hc
        obtain ⟨hmemS, hbS⟩ := hstep f hmemj hc
        refine ⟨hmemS, ?_⟩
        calc wkpENorm (ENNReal.ofReal (sobolevIneq.conjugateExponent n Q)) (J + 1 - (j + 1))
              Set.univ f hmemS
            = wkpENorm (ENNReal.ofReal (sobolevIneq.conjugateExponent n Q)) ((J + 1 - j) - 1)
              Set.univ f hmemS := rfl
          _ ≤ ENNReal.ofReal Cst * wkpENorm (ENNReal.ofReal Q) (J + 1 - j) Set.univ f hmemj := hbS
          _ ≤ ENNReal.ofReal Cst *
                (ENNReal.ofReal Cj * wkpENorm (ENNReal.ofReal p) (J + 1) Set.univ f hf) := by
              gcongr
          _ = ENNReal.ofReal (Cst * Cj) * wkpENorm (ENNReal.ofReal p) (J + 1) Set.univ f hf := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hCst]

/-- **截断弱导数 jet 给出经典迭代导数**。 -/
theorem si_iterDeriv_eq_of_truncJet {m : ℕ}
    {H : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hwk : ∀ (α : MultiIndex n) (i : Fin n), (i :: α).length ≤ m →
      HasWeakDeriv (H α) (H (i :: α)) i)
    (hc : ∀ α : MultiIndex n, α.length ≤ m → Continuous (H α)) :
    ∀ α : MultiIndex n, α.length ≤ m → iterDeriv (H []) α = H α := by
  intro α
  induction α with
  | nil => intro _; rfl
  | cons i α ih =>
      intro hlen
      have hα : α.length ≤ m := by simp only [List.length_cons] at hlen; omega
      have hi : ∀ j : Fin n, (j :: α).length ≤ m := by
        intro j; simp only [List.length_cons]; omega
      funext x
      show (fderiv ℝ (iterDeriv (H []) α) x) (EuclideanSpace.single i (1:ℝ)) = H (i :: α) x
      rw [ih hα]
      have hfd : HasFDerivAt (H α) (∑ j : Fin n, H (j :: α) x • dualBasis n j) x :=
        hasFDerivAt_of_hasWeakDeriv_continuous (fun j => hwk α j (hi j)) (hc α hα)
          (fun j => hc _ (hi j)) x
      rw [hfd.fderiv, ContinuousLinearMap.sum_apply, Finset.sum_eq_single i]
      · rw [ContinuousLinearMap.smul_apply, smul_eq_mul, dualBasis_apply]
        simp
      · intro j _ hji
        rw [ContinuousLinearMap.smul_apply, smul_eq_mul, dualBasis_apply, PiLp.single_apply]
        simp [hji]
      · intro hi'; simp at hi'

/-- **由截断弱导数 jet 组装 C^m 函数**。 -/
theorem si_contDiffOn_of_truncJet {m : ℕ}
    {H : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hwk : ∀ (α : MultiIndex n) (i : Fin n), (i :: α).length ≤ m →
      HasWeakDeriv (H α) (H (i :: α)) i)
    (hc : ∀ α : MultiIndex n, α.length ≤ m → Continuous (H α))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    ContDiffOn ℝ (m : ℕ∞) (H []) U := by
  have hderiv : ∀ (α : MultiIndex n), α.length + 1 ≤ m → ∀ x : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (H α) (fderivCand H α x) x := by
    intro α hα x
    have hαm : α.length ≤ m := by omega
    have hi : ∀ j : Fin n, (j :: α).length ≤ m := by
      intro j; simp only [List.length_cons]; omega
    exact hasFDerivAt_of_hasWeakDeriv_continuous (fun j => hwk α j (hi j)) (hc α hαm)
      (fun j => hc _ (hi j)) x
  have hgrade : ∀ k : ℕ, k ≤ m → ∀ α : MultiIndex n, α.length = m - k →
      ContDiffOn ℝ (k : ℕ∞) (H α) U := by
    intro k
    induction k with
    | zero =>
        intro _ α hα
        have hα' : α.length ≤ m := by simp only [Nat.sub_zero] at hα; omega
        exact contDiffOn_zero.mpr (hc α hα').continuousOn
    | succ k ih =>
        intro hk α hα
        have hkm : k ≤ m := by omega
        have hαm : α.length ≤ m := by omega
        have hα1 : α.length + 1 ≤ m := by omega
        have hlen : ∀ i : Fin n, (i :: α).length = m - k := by
          intro i; simp only [List.length_cons]; omega
        have hfdc : ContDiffOn ℝ (k : ℕ∞) (fderiv ℝ (H α)) U := by
          have hsum : ContDiffOn ℝ (k : ℕ∞)
              (fun x => ∑ i : Fin n, H (i :: α) x • dualBasis n i) U := by
            refine ContDiffOn.sum ?_
            intro i _
            exact ContDiffOn.smul (ih hkm (i :: α) (hlen i))
              (contDiffOn_const (c := dualBasis n i) (s := U) (𝕜 := ℝ))
          refine hsum.congr ?_
          intro x hx
          exact (hderiv α hα1 x).fderiv
        have hdiff : DifferentiableOn ℝ (H α) U :=
          fun x hx => (hderiv α hα1 x).differentiableAt.differentiableWithinAt
        have hcast : ((k : ℕ) : ℕ∞) + 1 = (((k + 1 : ℕ)) : ℕ∞) := by
          rw [← Nat.cast_one, ← Nat.cast_add]
        rw [← hcast]
        exact (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr ⟨hdiff,
          fun htop => absurd htop (by simp), hfdc⟩
  exact hgrade m le_rfl [] (by simp)

/-- 阶数指标的搬运（MemWkpOn 与 wkpENorm 的指标重写）。 -/
theorem si_transport_wkp {n : ℕ} {p : ℝ≥0∞} {kk kk' : ℕ} (h : kk = kk')
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hm : MemWkpOn p kk Set.univ f) :
    ∃ (hm' : MemWkpOn p kk' Set.univ f),
      wkpENorm p kk' Set.univ f hm' = wkpENorm p kk Set.univ f hm := by
  subst h
  exact ⟨hm, rfl⟩

/-- 常数的四因子拼接：ofReal a * (m₁ * (m₂ * X)) = ofReal (a m₁ m₂) * X。 -/
theorem si_ofReal_mul_card_mul_card {a : ℝ} (ha : 0 ≤ a) (m1 m2 : ℕ) (X : ℝ≥0∞) :
    ENNReal.ofReal a * ((m1 : ℝ≥0∞) * ((m2 : ℝ≥0∞) * X))
      = ENNReal.ofReal (a * (m1 : ℝ) * (m2 : ℝ)) * X := by
  have hm1 : (0 : ℝ) ≤ (m1 : ℝ) := Nat.cast_nonneg m1
  have hm2 : (0 : ℝ) ≤ (m2 : ℝ) := Nat.cast_nonneg m2
  have key : ENNReal.ofReal (a * (m1 : ℝ) * (m2 : ℝ))
      = ENNReal.ofReal a * (ENNReal.ofReal (m1 : ℝ) * ENNReal.ofReal (m2 : ℝ)) := by
    rw [← ENNReal.ofReal_mul hm1, ← ENNReal.ofReal_mul ha]
    congr 1
    ring
  rw [key, ← ENNReal.ofReal_natCast (n := m1), ← ENNReal.ofReal_natCast (n := m2)]
  ring

/-- **截断弱导数 jet 的左拼接**（HasWeakDerivMulti.jet_append_left 的截断版）。 -/
theorem si_jet_append_left {n K : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ∀ is : MultiIndex n, is.length ≤ K → HasWeakDerivMulti u is (G is)) :
    ∀ (α β : MultiIndex n), α.length ≤ K → β.length + α.length ≤ K →
      HasWeakDerivMulti (G α) β (G (β ++ α))
  | α, [], _, _ => rfl
  | α, i :: is, hα, hβ => by
      have h1 : is.length + α.length ≤ K := by
        simp only [List.length_cons] at hβ
        omega
      have h2 : (i :: (is ++ α)).length ≤ K := by
        simp only [List.length_cons, List.length_append] at hβ ⊢
        omega
      obtain ⟨h', hh', hh'i⟩ := hG (i :: (is ++ α)) h2
      have hIH : HasWeakDerivMulti (G α) is (G (is ++ α)) :=
        si_jet_append_left hG α is hα h1
      have heq : h' =ᵐ[volume] G (is ++ α) := HasWeakDerivMulti.ae_eq hh' (hG (is ++ α) (by simpa using h1))
      have hgoal : (i :: is) ++ α = i :: (is ++ α) := List.cons_append ..
      rw [hgoal]
      exact ⟨G (is ++ α), hIH,
        hh'i.congr heq (Filter.EventuallyEq.refl (ae volume) (G (i :: (is ++ α))))⟩

/-- 从全 jet 得到 G α 的 W^{k-|α|,p} 成员性与半范数界。 -/
theorem si_jet_wkp_bound {n : ℕ} {k : ℕ} {p : ℝ≥0∞} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {hf : MemWkpOn p k Set.univ f} {G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hwspec : ∀ is : MultiIndex n, is.length ≤ k → HasWeakDerivMulti f is (G is))
    (hmemG : ∀ is : MultiIndex n, is.length ≤ k → MemLp (G is) p volume) :
    ∀ (α : MultiIndex n), α.length ≤ k →
      ∃ (hGα : MemWkpOn p (k - α.length) Set.univ (G α)),
        wkpENorm p (k - α.length) Set.univ (G α) hGα ≤
          ((listsUpTo (n := n) (k - α.length)).card : ℝ≥0∞) * wkpENorm p k Set.univ f hf := by
  intro α hα
  have hGα : MemWkpOn p (k - α.length) Set.univ (G α) := by
    intro β hβ
    exact ⟨G (β ++ α), si_jet_append_left hwspec α β hα (by omega),
      by simpa using hmemG (β ++ α) (by rw [List.length_append]; omega)⟩
  refine ⟨hGα, ?_⟩
  rw [wkpENorm]
  refine le_trans (Finset.sum_le_sum (g := fun _ => wkpENorm p k Set.univ f hf)
    (fun is _ => ?_)) ?_
  · have hisl : is.1.length ≤ k - α.length := mem_listsUpTo.mp is.2
    have hlen : (is.1 ++ α).length ≤ k := by rw [List.length_append]; omega
    have hchoose : HasWeakDerivMulti (G α) is.1 (Classical.choose (hGα is.1 hisl)) :=
      (Classical.choose_spec (hGα is.1 hisl)).1
    have hae : Classical.choose (hGα is.1 hisl) =ᵐ[volume] G (is.1 ++ α) :=
      HasWeakDerivMulti.ae_eq hchoose (si_jet_append_left hwspec α is.1 hα (by omega))
    calc eLpNorm (Classical.choose (hGα is.1 hisl)) p (volume.restrict Set.univ)
        = eLpNorm (G (is.1 ++ α)) p (volume.restrict Set.univ) :=
          eLpNorm_congr_ae (ae_restrict_of_ae hae)
      _ ≤ wkpENorm p k Set.univ f hf := by
          have hch : HasWeakDerivMulti f (is.1 ++ α)
              (Classical.choose (hf (is.1 ++ α) hlen)) :=
            (Classical.choose_spec (hf (is.1 ++ α) hlen)).1
          have hae2 : G (is.1 ++ α) =ᵐ[volume]
              Classical.choose (hf (is.1 ++ α) hlen) :=
            HasWeakDerivMulti.ae_eq (hwspec (is.1 ++ α) hlen) hch
          rw [eLpNorm_congr_ae (ae_restrict_of_ae hae2)]
          exact wkpENorm_ge_choose hf (is.1 ++ α) hlen
  · rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]

/-- **一般 Sobolev 不等式 (ii) 的整体版本**（univ 上、紧支撑、
/p 非整数）。

存在常数 C，使任一紧支撑的  ∈ W^{k,p}(ℝⁿ)（
 < kp）有：一族函数 H 给出
所有 |α| ≤ m 阶弱导数（m = k - [n/p] - 1），H [] =ᵐ f，各 H α 连续，
|α| ≤ m 时一致范数被 C‖f‖_{W^{k,p}} 控制，|α| = m 时 γ-Hölder 半范数被控制。 -/
theorem si_gsob_gt_global {n : ℕ} {k : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (hk : (n : ℝ) < (k : ℝ) * p) (hni : sobolevIneq.IsNonInteger n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (hf : MemWkpOn (ENNReal.ofReal p) k Set.univ f), HasCompactSupport f →
      ∃ H : MultiIndex n → (EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ α, α.length ≤ sobolevIneq.regularityOrder n k p → Continuous (H α)) ∧
        (∀ (α : MultiIndex n) (i : Fin n),
          (i :: α).length ≤ sobolevIneq.regularityOrder n k p →
            HasWeakDeriv (H α) (H (i :: α)) i) ∧
        H [] =ᵐ[volume] f ∧
        (∀ α, α.length ≤ sobolevIneq.regularityOrder n k p →
          ∀ x, |H α x| ≤ C * (wkpENorm (ENNReal.ofReal p) k Set.univ f hf).toReal) ∧
        (∀ α, α.length ≤ sobolevIneq.regularityOrder n k p →
          ∀ x y, |H α x - H α y| ≤
            C * (wkpENorm (ENNReal.ofReal p) k Set.univ f hf).toReal *
              ‖x - y‖ ^ sobolevIneq.gammaIndex n p) := by
  classical
  set J : ℕ := Nat.floor ((n : ℝ) / p) with hJdef
  have hreg : sobolevIneq.regularityOrder n k p = k - J - 1 := by
    rw [sobolevIneq.regularityOrder, ← hJdef]
  rw [hreg]
  have hJle : (n : ℝ) / p < (J : ℝ) + 1 := by
    rw [hJdef]
    exact Nat.lt_floor_add_one _
  have hJlt : (J : ℝ) < (n : ℝ) / p := hni
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      have h1 : (n : ℝ) / p = 0 := by rw [h]; simp
      rw [h1] at hJlt
      have h2 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
      linarith
    · exact_mod_cast h
  have hn : 0 < n := Nat.cast_pos.mp hnpos
  have hJk : J < k := by
    have h1 : (J : ℝ) < (k : ℝ) := by
      have h2 : (n : ℝ) / p < (k : ℝ) := by
        rw [div_lt_iff₀ hp0]
        nlinarith
      linarith
    exact_mod_cast h1
  have hJ1k : J + 1 ≤ k := by omega
  obtain ⟨Q, Cq, hCq, hQpos, hQeq, hchain⟩ :=
    si_descent_chain (n := n) (p := p) hp hn J hJlt hJle J le_rfl
  have hJJ : J + 1 - J = 1 := by omega
  have hchain1 : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (hf : MemWkpOn (ENNReal.ofReal p) (J + 1) Set.univ f), HasCompactSupport f →
      ∃ (hmem : MemWkpOn (ENNReal.ofReal Q) 1 Set.univ f),
        wkpENorm (ENNReal.ofReal Q) 1 Set.univ f hmem ≤
          ENNReal.ofReal Cq * wkpENorm (ENNReal.ofReal p) (J + 1) Set.univ f hf := by
    intro f hf hc
    obtain ⟨hmem, hb⟩ := hchain f hf hc
    obtain ⟨hmem1, hEq⟩ := si_transport_wkp (p := ENNReal.ofReal Q) hJJ hmem
    refine ⟨hmem1, ?_⟩
    rw [hEq]
    exact hb
  have hQn : (n : ℝ) < Q := by
    have h1 : (n : ℝ) / Q < 1 := by
      rw [hQeq]
      linarith
    have h2 : (n : ℝ) / Q * Q < 1 * Q := mul_lt_mul_of_pos_right h1 hQpos
    rwa [div_mul_cancel₀ _ (ne_of_gt hQpos), one_mul] at h2
  obtain ⟨Cm, hCm, hmorrey⟩ := si_morrey_global (n := n) (q := Q) hn hQn
  set cardJ : ℝ := ((listsUpTo (n := n) (J + 1)).card : ℝ) with hcardJ
  have hcardJnn : 0 ≤ cardJ := Nat.cast_nonneg _
  set Kf : ℕ → ℝ := fun l => Cm * Cq * cardJ * ((listsUpTo (n := n) (k - l)).card : ℝ) with hKf
  have hKfnn : ∀ l, 0 ≤ Kf l := by
    intro l
    rw [hKf]
    have h1 : 0 ≤ Cm * Cq * cardJ := mul_nonneg (mul_nonneg hCm hCq) hcardJnn
    exact mul_nonneg h1 (Nat.cast_nonneg _)
  refine ⟨∑ β ∈ listsUpTo (n := n) k, Kf β.length, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun β _ => hKfnn β.length)
  intro f hf hc
  obtain ⟨G, hwspec, hcc, hmem, hder⟩ := MemWkpOn.exists_compactSupport_jet hf hc
  set W : ℝ≥0∞ := wkpENorm (ENNReal.ofReal p) k Set.univ f hf with hWdef
  have hWtop : W ≠ ⊤ := (wkpENorm_lt_top hf).ne
  have hWr : 0 ≤ W.toReal := ENNReal.toReal_nonneg
  have hex : ∀ (α : MultiIndex n), α.length ≤ k - J - 1 →
      ∃ Hα : EuclideanSpace ℝ (Fin n) → ℝ,
        Continuous Hα ∧ Hα =ᵐ[volume] G α ∧
        (∀ x, |Hα x| ≤ Kf α.length * W.toReal) ∧
        (∀ x y, |Hα x - Hα y| ≤ Kf α.length * W.toReal *
          ‖x - y‖ ^ sobolevIneq.gammaIndex n p) := by
    intro α hαm
    have hαk : α.length ≤ k := by omega
    obtain ⟨hGα, hbGα⟩ := si_jet_wkp_bound (k := k) (hf := hf) hwspec hmem α hαk
    have hJ1 : J + 1 ≤ k - α.length := by omega
    have hbGJ : wkpENorm (ENNReal.ofReal p) (J + 1) Set.univ (G α) (hGα.mono hJ1) ≤
        ((listsUpTo (n := n) (J + 1)).card : ℝ≥0∞) *
          wkpENorm (ENNReal.ofReal p) (k - α.length) Set.univ (G α) hGα :=
      si_wkpENorm_le_card_mul hJ1 hGα
    obtain ⟨hmemα, hbα⟩ := hchain1 (G α) (hGα.mono hJ1) (hcc α)
    have hstep1 : wkpENorm (ENNReal.ofReal Q) 1 Set.univ (G α) hmemα ≤
        ENNReal.ofReal Cq * (((listsUpTo (n := n) (J + 1)).card : ℝ≥0∞) *
          (((listsUpTo (n := n) (k - α.length)).card : ℝ≥0∞) * W)) := by
      calc wkpENorm (ENNReal.ofReal Q) 1 Set.univ (G α) hmemα
          ≤ ENNReal.ofReal Cq *
              wkpENorm (ENNReal.ofReal p) (J + 1) Set.univ (G α) (hGα.mono hJ1) := hbα
        _ ≤ ENNReal.ofReal Cq * (((listsUpTo (n := n) (J + 1)).card : ℝ≥0∞) *
              wkpENorm (ENNReal.ofReal p) (k - α.length) Set.univ (G α) hGα) :=
            mul_le_mul' le_rfl hbGJ
        _ ≤ ENNReal.ofReal Cq * (((listsUpTo (n := n) (J + 1)).card : ℝ≥0∞) *
              (((listsUpTo (n := n) (k - α.length)).card : ℝ≥0∞) * W)) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl hbGα)
    have hbnum : wkpENorm (ENNReal.ofReal Q) 1 Set.univ (G α) hmemα ≤
        ENNReal.ofReal (Cq * cardJ * ((listsUpTo (n := n) (k - α.length)).card : ℝ)) * W := by
      refine le_trans hstep1 ?_
      rw [hcardJ, si_ofReal_mul_card_mul_card hCq (listsUpTo (n := n) (J + 1)).card
        (listsUpTo (n := n) (k - α.length)).card W]
    have hnum : (wkpENorm (ENNReal.ofReal Q) 1 Set.univ (G α) hmemα).toReal ≤
        Cq * cardJ * ((listsUpTo (n := n) (k - α.length)).card : ℝ) * W.toReal := by
      have hcoe : (Cq * cardJ * ((listsUpTo (n := n) (k - α.length)).card : ℝ)) =
          (Cq * cardJ * ((listsUpTo (n := n) (k - α.length)).card : ℝ)) := rfl
      have h1 : (ENNReal.ofReal (Cq * cardJ *
            ((listsUpTo (n := n) (k - α.length)).card : ℝ)) * W).toReal
          = Cq * cardJ * ((listsUpTo (n := n) (k - α.length)).card : ℝ) * W.toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      calc (wkpENorm (ENNReal.ofReal Q) 1 Set.univ (G α) hmemα).toReal
          ≤ (ENNReal.ofReal (Cq * cardJ *
              ((listsUpTo (n := n) (k - α.length)).card : ℝ)) * W).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWtop) hbnum
        _ = _ := h1
    have hγeq : sobolevIneq.morreyExponent n Q = sobolevIneq.gammaIndex n p := by
      rw [sobolevIneq.morreyExponent, sobolevIneq.gammaIndex, ← hJdef, hQeq]
      ring
    obtain ⟨Hα, hHae, hHcont, hHsup, hHhold⟩ := hmorrey (G α) hmemα
    have hkey : Cm * (Cq * cardJ * ((listsUpTo (n := n) (k - α.length)).card : ℝ) * W.toReal)
        = Kf α.length * W.toReal := by
      rw [hKf]
      ring
    refine ⟨Hα, hHcont, hHae, ?_, ?_⟩
    · intro x
      calc |Hα x| ≤ Cm * (wkpENorm (ENNReal.ofReal Q) 1 Set.univ (G α) hmemα).toReal := hHsup x
        _ ≤ Cm * (Cq * cardJ *
              ((listsUpTo (n := n) (k - α.length)).card : ℝ) * W.toReal) :=
            mul_le_mul_of_nonneg_left hnum hCm
        _ = Kf α.length * W.toReal := hkey
    · intro x y
      have hγnn : 0 ≤ ‖x - y‖ ^ sobolevIneq.gammaIndex n p :=
        Real.rpow_nonneg (norm_nonneg _) _
      calc |Hα x - Hα y|
          ≤ Cm * (wkpENorm (ENNReal.ofReal Q) 1 Set.univ (G α) hmemα).toReal *
              ‖x - y‖ ^ sobolevIneq.morreyExponent n Q := hHhold x y
        _ = Cm * (wkpENorm (ENNReal.ofReal Q) 1 Set.univ (G α) hmemα).toReal *
              ‖x - y‖ ^ sobolevIneq.gammaIndex n p := by rw [hγeq]
        _ ≤ Cm * (Cq * cardJ *
              ((listsUpTo (n := n) (k - α.length)).card : ℝ) * W.toReal) *
              ‖x - y‖ ^ sobolevIneq.gammaIndex n p := by
            apply mul_le_mul_of_nonneg_right _ hγnn
            exact mul_le_mul_of_nonneg_left hnum hCm
        _ = Kf α.length * W.toReal * ‖x - y‖ ^ sobolevIneq.gammaIndex n p := by rw [hkey]
  have hKle : ∀ (α : MultiIndex n), α.length ≤ k - J - 1 →
      Kf α.length ≤ ∑ β ∈ listsUpTo (n := n) k, Kf β.length := by
    intro α hα
    refine Finset.single_le_sum (f := fun β : MultiIndex n => Kf β.length)
      (fun β _ => hKfnn β.length) ?_
    exact mem_listsUpTo.mpr (by omega)
  let H : MultiIndex n → (EuclideanSpace ℝ (Fin n) → ℝ) :=
    fun α => if h : α.length ≤ k - J - 1 then Classical.choose (hex α h) else 0
  have hHspec : ∀ (α : MultiIndex n) (hα : α.length ≤ k - J - 1),
      H α = Classical.choose (hex α hα) := by
    intro α hα
    show (if h : α.length ≤ k - J - 1 then Classical.choose (hex α h) else 0) = _
    rw [dif_pos hα]
  refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα
    rw [hHspec α hα]
    exact (Classical.choose_spec (hex α hα)).1
  · intro α i hi
    have hα : α.length ≤ k - J - 1 := by simp only [List.length_cons] at hi; omega
    have hαk : α.length ≤ k := by omega
    have hik : (i :: α).length ≤ k := by simp only [List.length_cons]; omega
    have haeα : Classical.choose (hex α hα) =ᵐ[volume] G α :=
      (Classical.choose_spec (hex α hα)).2.1
    have haei : Classical.choose (hex (i :: α) hi) =ᵐ[volume] G (i :: α) :=
      (Classical.choose_spec (hex (i :: α) hi)).2.1
    rw [hHspec α hα, hHspec (i :: α) hi]
    exact (hder α hαk i hik).congr haeα.symm haei.symm
  · have h0 : ([] : MultiIndex n).length ≤ k - J - 1 := by simp only [List.length_nil]; omega
    rw [hHspec [] h0]
    have hae0 : Classical.choose (hex [] h0) =ᵐ[volume] G [] :=
      (Classical.choose_spec (hex [] h0)).2.1
    have hG0 : G [] = f := hwspec [] (by simp)
    rw [← hG0]
    exact hae0
  · intro α hα x
    rw [hHspec α hα]
    have h1 := (Classical.choose_spec (hex α hα)).2.2.1 x
    calc |Classical.choose (hex α hα) x| ≤ Kf α.length * W.toReal := h1
      _ ≤ (∑ β ∈ listsUpTo (n := n) k, Kf β.length) * W.toReal :=
          mul_le_mul_of_nonneg_right (hKle α hα) hWr
  · intro α hα x y
    have hαle : α.length ≤ k - J - 1 := hα
    rw [hHspec α hαle]
    have h1 := (Classical.choose_spec (hex α hαle)).2.2.2 x y
    have hγnn : 0 ≤ ‖x - y‖ ^ sobolevIneq.gammaIndex n p :=
      Real.rpow_nonneg (norm_nonneg _) _
    calc |Classical.choose (hex α hαle) x - Classical.choose (hex α hαle) y|
        ≤ Kf α.length * W.toReal * ‖x - y‖ ^ sobolevIneq.gammaIndex n p := h1
      _ ≤ (∑ β ∈ listsUpTo (n := n) k, Kf β.length) * W.toReal *
            ‖x - y‖ ^ sobolevIneq.gammaIndex n p := by
          apply mul_le_mul_of_nonneg_right _ hγnn
          exact mul_le_mul_of_nonneg_right (hKle α hαle) hWr

/-- **一般的 Sobolev 不等式，(ii) `k > n/p`，`n/p` 非整数**
（`theorem:ch05-一般Sobolev不等式`）。

设 `u ∈ W^{k,p}(U)`、`k > n/p`、`n/p` 非整数。则
`u ∈ C^{k-[n/p]-1, γ}(Ū)`，其中 `γ = [n/p] + 1 - n/p`，且

`‖u‖_{C^{k-[n/p]-1,γ}(Ū)} ≤ C ‖u‖_{W^{k,p}(U)}`。

（结论按分量陈述：存在 a.e. 相等的代表元 `u*`，它是 `C^{k-[n/p]-1,γ}(Ū)` 的成员，
且各阶一致范数与 Hölder 半范数被 `C‖u‖_{W^{k,p}}` 控制。）

**`k = 1` 情形已证**：见 `sobolevIneq.general_sobolev_gt_one`——此时
`regularityOrder n 1 p = 0`、`gammaIndex n p = morreyExponent n p`，结论就是把
`sobolevIneq.w1p_bounded_estimate` 用 `memCkGamma_zero_of_holderOn` 打包，
不需要任何新的解析工具。故本定理的**陈述形式**（代表元、常数位置、两个半范数指标）
已被验证为可满足。

TODO(proof): 一般 `k` 的路线（已核对；缺三块基础砖，见下文「结构性障碍」）。

记 `J = [n/p]`、`m = k - J - 1`、`γ = J + 1 - n/p`，并令 `p_J` 由
`n/p_J = n/p - J` 确定。由 `hni` 得 `n/p_J ∈ (0,1)`，故 `p_J > n`；
又 `n/p > J` 保证每一步降指数都落在 `1 ≤ p_i < n` 内（GNS 的适用区间）。

1. **降指数**：对 `|α| ≤ m` 有 `D^α u ∈ W^{J+1,p}(U)`。把
   `w1p_univ_estimate`（`W^{1,q}(ℝⁿ)` 的 GNS，紧支撑）作用到
   `MemWkpOn.exists_compactSupport_jet` 给出的紧支撑弱导数代表族上、迭代 `J` 次，
   得 `D^α u ∈ W^{1,p_J}(ℝⁿ)`，且 `wkpENorm` 沿常数链被 `C‖u‖_{W^{k,p}(U)}` 控制。
   这一步与 `general_sobolev_lt_global` 的归纳**同构**，只是指数换成 `p_J`。
2. **Morrey**：用 `sobolevIneq.morrey_local` 把 `W^{1,p_J}` 提升为 `C^{0,γ}`。
   注意 `morrey_local` 现要求 `ContinuousAt u x`：需先用第 1 步的 `L^{p_J}` 估计
   与磨光序列造出连续代表元（`mollify_ae_tendsto`、`mollify_tendsto_of_continuousAt`、
   `localMollifyContraction`、`abs_limsup_le` 均已在库中）。
3. **打包**：把各 `|α| ≤ m` 的 `HolderOn U γ (D^α u')` 汇总成
   `MemCkGamma m γ U u'`（`m = 0` 的打包即 `memCkGamma_zero_of_holderOn`），
   再沿第 1 步的常数链把 `supNormOn` 与 `holderSeminorm` 的界传递到
   `wkpENorm (ofReal p) k U u hu`。

**已确认的结构性障碍**（本文件未解决，须先补基础，否则上述任何一步都落不了地）：

* **弱导数 jet 的拼接（已解决，不需交换性）**：`HasWeakDerivMulti` 的定义是
  「头部最外」的递归（`HasWeakDerivMulti u (i :: is) g = ∃ h, HasWeakDerivMulti u is h ∧ HasWeakDeriv h g i`，
  即 `D^{i::is} u = ∂_i D^{is} u`），故 `α ++ β` 对应 `D^α (D^β u)` 而不是
  `D^β (D^α u)`；后者才对应 `α ++ β` 的「自然」读法，两者的相等需要**弱导数的
  Clairaut 定理**（`∂_i ∂_j = ∂_j ∂_i` a.e.），库中尚无。**但这一障碍可以绕开**：
  只要始终把新指标加在列表**前面**，本文件已证的
  `HasWeakDerivMulti.jet_append_left` 给出 `HasWeakDerivMulti (G α) β (G (β ++ α))`
  （`G` 为全 jet，即 `∀ is, HasWeakDerivMulti u is (G is)`）。于是
  `MemWkpOn p k U u` 配合 `|α| + |β| ≤ k` 立刻给出 `MemWkpOn p (J+1) U (G α)`：
  第 1 步不需要任何交换性，只需注意后续 Morrey/范数估计要用 `G (β ++ α)`
  这组代表元。
* **经典导数与弱导数的认同**：结论里的 `supNormOn U (iterDeriv u' α)` 用的是
  代表元 `u'` 的**经典**迭代导数。要让它被 `wkpENorm` 控制，必须先在 `U` 上证明
  `iterDeriv u' α =ᵐ D^α u`（对支撑在 `U` 内的试验函数分部积分 + `HasWeakDeriv`
  的局部性）。库中 `HasWeakDeriv.ae_eq_zero_of_eq_zero_on_open` 可作反向工具，
  但缺「分部积分把经典导数识别为弱导数」的正向引理。
* **由 jet 构造 `ContDiffOn`**：需沿 `HasFDerivAt` 逐阶迭代
  （Mathlib 有 `hasFDerivAt_of_tendstoUniformlyOn`），并要求同一个 `u'` 同时满足
  所有 `|α| ≤ m` 的经典可微性——即各阶「提取出的极限」在零测集上统一调整后互相匹配。

**本轮进展（上述结构性障碍 2、3 已消除）**：本文件「六、弱导数 jet 的经典化」一节新增
并证明了 `hasDerivAt_sliceAt_of_hasWeakDeriv`（连续函数沿坐标方向的经典方向导数等于弱
导数）、`hasFDerivAt_of_hasWeakDeriv_continuous`（全部弱导数连续时函数逐点 Fréchet 可
微且 fderiv 由弱导数给出；用阶梯路径 + 望远镜求和把 Fréchet 可微性归约到各坐标方向）、
`iterDeriv_eq_of_weakDerivJet` 与 `contDiffOn_of_weakDerivJet`（弱导数 jet 直接给出经
典迭代导数与 C^m 正则性）。因此只要把各阶弱导数换成**连续**的代表元（Morrey 给出的
Hölder 代表元即满足），`contDiffOn_of_weakDerivJet` 就把它拼成同一个 C^m 函数，而
`iterDeriv_eq_of_weakDerivJet` 保证 supNormOn / holderSeminorm 的估计可直接搬到
iterDeriv 上。

**仍然缺的（纯分析部分）**：
1. 降指数的**常数链**：仿 `general_sobolev_lt_global` 的归纳（每步 GNS +
   `MemWkpOn.exists_compactSupport_jet`）证明：对每个 |α| ≤ m，D^α u 属于
   W^{1,p_J}(ℝⁿ) 且其 `wkpENorm` 被 C · wkpENorm p k U u 控制；
2. 由 W^{1,p_J}（p_J > n）得到**整体连续**的 Hölder 代表元（现有 `morrey_local` 只给
   a.e. 形式）：沿磨光序列取 a.e. 收敛子列、再用 Arzelà–Ascoli 把 sup / Hölder 常数搬
   到代表元上。
 -/
theorem sobolevIneq.general_sobolev_gt {n : ℕ} {k : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (hk : (n : ℝ) < (k : ℝ) * p) (hni : sobolevIneq.IsNonInteger n p)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : ∀ j : ℕ, sobolevIneq.HasExtension (ENNReal.ofReal p) j U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : MemWkpOn (ENNReal.ofReal p) k U u),
      ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
        u' =ᵐ[volume.restrict U] u ∧
        MemCkGamma (sobolevIneq.regularityOrder n k p) (sobolevIneq.gammaIndex n p) U u' ∧
        (∀ α : MultiIndex n, α.length ≤ sobolevIneq.regularityOrder n k p →
          supNormOn U (iterDeriv u' α) ≤
            ENNReal.ofReal C * wkpENorm (ENNReal.ofReal p) k U u hu) ∧
        (∀ α : MultiIndex n, α.length = sobolevIneq.regularityOrder n k p →
          holderSeminorm U (sobolevIneq.gammaIndex n p) (iterDeriv u' α) ≤
            ENNReal.ofReal C * wkpENorm (ENNReal.ofReal p) k U u hu) := by
  classical
  obtain ⟨C₁, hC₁, hext⟩ := hU k
  obtain ⟨Cg, hCg, hglob⟩ := si_gsob_gt_global (n := n) (k := k) (p := p) hp hk hni
  have hgpos : 0 < sobolevIneq.gammaIndex n p := (sobolevIneq.gammaIndex_mem_Ioo hni).1
  refine ⟨Cg * C₁, mul_nonneg hCg hC₁, ?_⟩
  intro u hu
  obtain ⟨u₁, hu₁, hagree, hcs, hnorm⟩ := hext u hu
  obtain ⟨H, hcont, hder, hae, hsup, hhold⟩ := hglob u₁ hu₁ hcs
  set Wu : ℝ≥0∞ := wkpENorm (ENNReal.ofReal p) k U u hu with hWudef
  have hWutop : Wu ≠ ⊤ := (wkpENorm_lt_top hu).ne
  set Wt : ℝ := (wkpENorm (ENNReal.ofReal p) k Set.univ u₁ hu₁).toReal with hWtdef
  have hMemu : MemLp u₁ (ENNReal.ofReal p) volume := by
    obtain ⟨g, hg, hgm⟩ := hu₁ [] (by simp)
    rw [show g = u₁ from hg, Measure.restrict_univ] at hgm
    exact hgm
  have hWtle : Wt ≤ C₁ * Wu.toReal := by
    have h1 := hnorm hu₁
    calc Wt = (wkpENorm (ENNReal.ofReal p) k Set.univ u₁ hu₁).toReal := rfl
      _ ≤ (ENNReal.ofReal C₁ * wkpENorm (ENNReal.ofReal p) k U u hu).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWutop) h1
      _ = C₁ * Wu.toReal := by
          rw [ENNReal.toReal_mul, ← hWudef, ENNReal.toReal_ofReal hC₁]
  have hiter : ∀ α : MultiIndex n, α.length ≤ sobolevIneq.regularityOrder n k p →
      iterDeriv (H []) α = H α :=
    si_iterDeriv_eq_of_truncJet (m := sobolevIneq.regularityOrder n k p) hder hcont
  have hHolderUniv : ∀ α : MultiIndex n, α.length ≤ sobolevIneq.regularityOrder n k p →
      HolderOn Set.univ (sobolevIneq.gammaIndex n p) (H α) := by
    intro α hα
    exact ⟨Cg * Wt, mul_nonneg hCg ENNReal.toReal_nonneg, fun x _ y _ => hhold α hα x y⟩
  have haeU : H [] =ᵐ[volume.restrict U] u := by
    have h1 : H [] =ᵐ[volume.restrict U] u₁ := ae_mono Measure.restrict_le_self hae
    have h2 : u₁ =ᵐ[volume.restrict U] u := by
      refine ae_eq_restrict_of_forall_mem ?_ ?_ (fun x hx => hagree x hx)
      · exact hMemu.aestronglyMeasurable.restrict
      · obtain ⟨g, hg, hgm⟩ := hu [] (by simp)
        rw [show g = u from hg] at hgm
        exact hgm.aestronglyMeasurable
    exact h1.trans h2
  have hWtle' : Cg * Wt ≤ Cg * C₁ * Wu.toReal := by
    have h := mul_le_mul_of_nonneg_left hWtle hCg
    linarith
  refine ⟨H [], haeU, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hcd : ContDiff ℝ (sobolevIneq.regularityOrder n k p : ℕ∞) (H []) :=
        contDiffOn_univ.mp (si_contDiffOn_of_truncJet (m := sobolevIneq.regularityOrder n k p)
          hder hcont isOpen_univ)
      exact hcd.contDiffOn
    · intro α hα
      rw [hiter α hα]
      obtain ⟨C0, hC0, hb⟩ := hHolderUniv α hα
      exact holderOn_uniformContinuousOnBddSucc hgpos
        ⟨C0, hC0, fun x _ y _ => hb x (Set.mem_univ x) y (Set.mem_univ y)⟩
    · intro α hα
      rw [hiter α (le_of_eq hα)]
      obtain ⟨C0, hC0, hb⟩ := hHolderUniv α (le_of_eq hα)
      exact ⟨C0, hC0, fun x _ y _ => hb x (Set.mem_univ x) y (Set.mem_univ y)⟩
  · intro α hα
    rw [hiter α hα]
    rw [supNormOn]
    refine iSup_le (fun x => ?_)
    have h1 : |H α x.1| ≤ Cg * Wt := hsup α hα x.1
    calc ENNReal.ofReal |H α x.1| ≤ ENNReal.ofReal (Cg * Wt) := ENNReal.ofReal_le_ofReal h1
      _ ≤ ENNReal.ofReal (Cg * C₁ * Wu.toReal) := ENNReal.ofReal_le_ofReal hWtle'
      _ = ENNReal.ofReal (Cg * C₁) * Wu := by
          rw [hWudef, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hWutop]
  · intro α hα
    rw [hiter α (le_of_eq hα)]
    have hCnn : (0 : ℝ) ≤ Cg * C₁ * Wu.toReal := by positivity
    have hb := holderSeminorm_le_of_bound (U := U) (γ := sobolevIneq.gammaIndex n p)
      (C := Cg * C₁ * Wu.toReal) hCnn (f := H α) ?_
    · refine le_trans hb ?_
      rw [hWudef, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hWutop]
    · intro x _ y _
      have h1 : |H α x - H α y| ≤ Cg * Wt * ‖x - y‖ ^ sobolevIneq.gammaIndex n p :=
        hhold α (le_of_eq hα) x y
      have h3 : 0 ≤ ‖x - y‖ ^ sobolevIneq.gammaIndex n p :=
        Real.rpow_nonneg (norm_nonneg _) _
      calc |H α x - H α y| ≤ Cg * Wt * ‖x - y‖ ^ sobolevIneq.gammaIndex n p := h1
        _ ≤ (Cg * C₁ * Wu.toReal) * ‖x - y‖ ^ sobolevIneq.gammaIndex n p :=
            mul_le_mul_of_nonneg_right hWtle' h3

/-! ## 八、整数情形的整体嵌入砖块（`n/p ∈ ℕ`）

本节为 `sobolevIneq.general_sobolev_gt_integer` 补充 Evans 证明中「临界指数
`p = n`」一步所需的整体估计，以及指数**递减**到 `n` 的常数链。
Evans 的整数情形证明（`Chapter-05/section-06.tex` 第 3 步）是：先做 `[n/p]-1` 次
GNS 降指数得到 `W^{k-[n/p]+1, n}(ℝⁿ)`，再用 `W^{1,n} ⊆ L^q`（`q ≥ n`）与 Morrey
不等式得到 `C^{k-[n/p]-1, γ}`。 -/

/-- **`wkpENorm` 沿指数与阶数同时替换**（二者都用等式给出）。 -/
theorem si_transport_both {n : ℕ} {p q : ℝ≥0∞} {k l : ℕ}
    (hp : p = q) (hk : k = l) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : MemWkpOn p k Set.univ f) :
    ∃ (hm' : MemWkpOn q l Set.univ f),
      wkpENorm q l Set.univ f hm' = wkpENorm p k Set.univ f hm := by
  subst hp
  subst hk
  exact ⟨hm, rfl⟩

/-- **任一弱导数代表的 `L^p` 半范数被 `wkpENorm` 控制**。 -/
theorem si_eLpNorm_le_wkp {n : ℕ} {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemWkpOn p k Ω f) {is : MultiIndex n} (his : is.length ≤ k)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasWeakDerivMulti f is g) :
    eLpNorm g p (volume.restrict Ω) ≤ wkpENorm p k Ω f h := by
  have hc : HasWeakDerivMulti f is (Classical.choose (h is his)) :=
    (Classical.choose_spec (h is his)).1
  have hae : g =ᵐ[volume] Classical.choose (h is his) := HasWeakDerivMulti.ae_eq hg hc
  calc eLpNorm g p (volume.restrict Ω)
      = eLpNorm (Classical.choose (h is his)) p (volume.restrict Ω) :=
        eLpNorm_congr_ae (ae_restrict_of_ae hae)
    _ ≤ wkpENorm p k Ω f h := wkpENorm_ge_choose h is his

/-- **临界指数 `p = n` 的整体 Sobolev 嵌入**：`W^{1,n}(ℝⁿ)`（紧支撑）嵌入 `L^q`
（`q ≥ n`），常数只依赖 `n`、`q`。

`sobolevIneq.sobolev_embedding_ln`（`corollary:Sobolev嵌入Lqq大于n`）只对光滑紧支撑
函数给出 `L^q` 估计；这里用磨光逼近 + Fatou 型引理
（`sobolevIneq.eLpNorm_le_of_tendsto_ae_of_eventually_le`）推广到 `W^{1,n}`：
磨光序列的 `L^q` 范数被 `wkpENorm` 一致控制，沿 a.e. 收敛子列取极限即得。 -/
theorem si_limiting_ln {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : (n : ℝ) ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (hf : MemWkpOn (ENNReal.ofReal (n : ℝ)) 1 Set.univ f), HasCompactSupport f →
      MemLp f (ENNReal.ofReal q) volume ∧
        eLpNorm f (ENNReal.ofReal q) volume ≤
          ENNReal.ofReal C * wkpENorm (ENNReal.ofReal (n : ℝ)) 1 Set.univ f hf := by
  classical
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq1 : (1 : ℝ) ≤ q := le_trans hn1 hq
  have hpe1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (n : ℝ) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hn1
  have hpe0 : ENNReal.ofReal (n : ℝ) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hnpos
  have hpetop : ENNReal.ofReal (n : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨Ce, hCe, hb⟩ := sobolevIneq.sobolev_embedding_ln (n := n) hn (q := q) hq
  refine ⟨Ce * ((n : ℝ) + 1), by positivity, ?_⟩
  intro f hf hc
  obtain ⟨G, hwspec, hcc, hmem, hder⟩ := MemWkpOn.exists_compactSupport_jet hf hc
  have hG0 : G [] = f := hwspec [] (by simp)
  have hfmem : MemLp f (ENNReal.ofReal (n : ℝ)) volume := by
    have h := hmem [] (by simp)
    rwa [hG0] at h
  have hLI : LocallyIntegrable f volume := hfmem.locallyIntegrable hpe1
  have hMemGi : ∀ i : Fin n, MemLp (G [i]) (ENNReal.ofReal (n : ℝ)) volume :=
    fun i => hmem [i] (by simp)
  have hGspec : ∀ i : Fin n, HasWeakDerivMulti f [i] (G [i]) :=
    fun i => ⟨G [], hG0, hder [] (by simp) i (by simp)⟩
  set M : ℝ≥0∞ := eLpNorm f (ENNReal.ofReal (n : ℝ)) volume +
    ∑ i : Fin n, eLpNorm (G [i]) (ENNReal.ofReal (n : ℝ)) volume with hMdef
  have hstep : ∀ (ε : ℝ) (hε : 0 < ε),
      eLpNorm (mollify (n := n) ε hε f) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal Ce * M := by
    intro ε hε
    have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (mollify (n := n) ε hε f) := mollify_contDiff hLI ε hε
    have hcs : HasCompactSupport (mollify (n := n) ε hε f) := mollify_hasCompactSupport hc ε hε
    have hmain := hb (mollify (n := n) ε hε f) hcd hcs
    have hgrad : eLpNorm (sobolevIneq.gradNorm (mollify (n := n) ε hε f))
        (ENNReal.ofReal (n : ℝ)) volume ≤
        ∑ i : Fin n, eLpNorm (G [i]) (ENNReal.ofReal (n : ℝ)) volume := by
      refine le_trans (sobolevIneq.eLpNorm_gradNorm_le_sum_iterDeriv (μ := volume)
        (p := ENNReal.ofReal (n : ℝ)) hpe1 hcd) (Finset.sum_le_sum (fun i _ => ?_))
      rw [approx_iterDeriv_mollify [i] (hGspec i) ε hε]
      exact lpTools_eLpNorm_mollify_le ε hε hpe1 hpetop (hMemGi i)
    have hAn : eLpNorm (mollify (n := n) ε hε f) (ENNReal.ofReal (n : ℝ)) volume ≤
        eLpNorm f (ENNReal.ofReal (n : ℝ)) volume := by
      exact lpTools_eLpNorm_mollify_le ε hε hpe1 hpetop hfmem
    calc eLpNorm (mollify (n := n) ε hε f) (ENNReal.ofReal q) volume
        ≤ ENNReal.ofReal Ce * (eLpNorm (mollify (n := n) ε hε f)
              (ENNReal.ofReal (n : ℝ)) volume +
            eLpNorm (sobolevIneq.gradNorm (mollify (n := n) ε hε f))
              (ENNReal.ofReal (n : ℝ)) volume) := hmain
      _ ≤ ENNReal.ofReal Ce * (eLpNorm f (ENNReal.ofReal (n : ℝ)) volume +
            ∑ i : Fin n, eLpNorm (G [i]) (ENNReal.ofReal (n : ℝ)) volume) := by gcongr
      _ = ENNReal.ofReal Ce * M := by rw [hMdef]
  have hφpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hφtend : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop
      (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall (fun k => hφpos k)⟩
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hconv : Filter.Tendsto (fun k : ℕ => eLpNorm
      (fun x => lpToolsMollify (n := n) (1 / ((k : ℝ) + 1)) f x - f x)
      (ENNReal.ofReal (n : ℝ)) volume) Filter.atTop (𝓝 0) :=
    (mollify_tendsto_Lp' (n := n) hpe1 hpetop hfmem).comp hφtend
  have htends : TendstoInMeasure volume
      (fun k : ℕ => lpToolsMollify (n := n) (1 / ((k : ℝ) + 1)) f) Filter.atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm hpe0 hconv
  obtain ⟨ns, hns, hae⟩ := htends.exists_seq_tendsto_ae
  have hkey : eLpNorm f (ENNReal.ofReal q) volume ≤ ENNReal.ofReal Ce * M :=
    sobolevIneq.eLpNorm_le_of_tendsto_ae_of_eventually_le
      (μ := volume)
      (f := fun k : ℕ => fun x => lpToolsMollify (n := n) (1 / ((ns k : ℝ) + 1)) f x)
      (g := f) (p := q) (by linarith : (0 : ℝ) < q)
      (C := fun _ : ℕ => ENNReal.ofReal Ce * M) (Clim := ENNReal.ofReal Ce * M)
      (fun k => by
        rw [lpToolsMollify_of_pos (hφpos (ns k))]
        exact (mollify_contDiff hLI _ (hφpos (ns k))).continuous.measurable)
      hfmem.aestronglyMeasurable hae
      (Filter.Eventually.of_forall (fun k => by
        rw [lpToolsMollify_of_pos (hφpos (ns k))]
        exact hstep _ (hφpos (ns k)))) tendsto_const_nhds
  have hMle : M ≤ ((n : ℝ≥0∞) + 1) * wkpENorm (ENNReal.ofReal (n : ℝ)) 1 Set.univ f hf := by
    have h1 : eLpNorm f (ENNReal.ofReal (n : ℝ)) volume ≤
        wkpENorm (ENNReal.ofReal (n : ℝ)) 1 Set.univ f hf := by
      have h := si_eLpNorm_le_wkp hf (is := []) (by simp) (f := f) (g := G [])
        hG0
      simpa [Measure.restrict_univ, hG0] using h
    have h2 : ∀ i : Fin n, eLpNorm (G [i]) (ENNReal.ofReal (n : ℝ)) volume ≤
        wkpENorm (ENNReal.ofReal (n : ℝ)) 1 Set.univ f hf := by
      intro i
      have h := si_eLpNorm_le_wkp hf (is := [i]) (by simp) (f := f) (g := G [i])
        (hGspec i)
      simpa [Measure.restrict_univ] using h
    calc M = eLpNorm f (ENNReal.ofReal (n : ℝ)) volume +
          ∑ i : Fin n, eLpNorm (G [i]) (ENNReal.ofReal (n : ℝ)) volume := rfl
      _ ≤ wkpENorm (ENNReal.ofReal (n : ℝ)) 1 Set.univ f hf +
            ∑ _i : Fin n, wkpENorm (ENNReal.ofReal (n : ℝ)) 1 Set.univ f hf :=
          add_le_add h1 (Finset.sum_le_sum (fun i _ => h2 i))
      _ = ((n : ℝ≥0∞) + 1) * wkpENorm (ENNReal.ofReal (n : ℝ)) 1 Set.univ f hf := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_mul, one_mul,
            add_comm]
  have hfinal : ENNReal.ofReal Ce * M ≤ ENNReal.ofReal (Ce * ((n : ℝ) + 1)) *
      wkpENorm (ENNReal.ofReal (n : ℝ)) 1 Set.univ f hf := by
    calc ENNReal.ofReal Ce * M
        ≤ ENNReal.ofReal Ce * (((n : ℝ≥0∞) + 1) *
            wkpENorm (ENNReal.ofReal (n : ℝ)) 1 Set.univ f hf) := mul_le_mul' le_rfl hMle
      _ = (ENNReal.ofReal Ce * ENNReal.ofReal ((n : ℝ) + 1)) *
            wkpENorm (ENNReal.ofReal (n : ℝ)) 1 Set.univ f hf := by
          rw [show ((n : ℝ≥0∞) + 1) = ENNReal.ofReal ((n : ℝ) + 1) by
            rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast,
              ENNReal.ofReal_one]]
          rw [mul_assoc]
      _ = ENNReal.ofReal (Ce * ((n : ℝ) + 1)) *
            wkpENorm (ENNReal.ofReal (n : ℝ)) 1 Set.univ f hf := by
          rw [ENNReal.ofReal_mul hCe]
  refine ⟨?_, le_trans hkey hfinal⟩
  exact lt_of_le_of_lt (le_trans hkey hfinal)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (wkpENorm_lt_top hf))

/-- **临界指数的一阶整体提升**：`W^{2,n}(ℝⁿ)`（紧支撑）→ `W^{1,q}(ℝⁿ)`，`q > n`，
常数只依赖 `n`、`q`。

做法：把 `W^{2,n}` 的 jet 逐层用 `si_limiting_ln`（`W^{1,n} ⊆ L^q`）估计，
其中 `q` 阶导数用 `si_jet_wkp_bound` 的阶数单调性回到 `wkpENorm n 2`。 -/
theorem si_one_step_lim {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : (n : ℝ) < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (hf : MemWkpOn (ENNReal.ofReal (n : ℝ)) 2 Set.univ f), HasCompactSupport f →
      ∃ (hm : MemWkpOn (ENNReal.ofReal q) 1 Set.univ f),
        wkpENorm (ENNReal.ofReal q) 1 Set.univ f hm ≤
          ENNReal.ofReal C * wkpENorm (ENNReal.ofReal (n : ℝ)) 2 Set.univ f hf := by
  classical
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨Cl, hCl, hlim⟩ := si_limiting_ln (n := n) hn (q := q) (le_of_lt hq)
  refine ⟨Cl * ((listsUpTo (n := n) 1).card : ℝ) *
      ((listsUpTo (n := n) 2).card : ℝ) * ((listsUpTo (n := n) 1).card : ℝ),
    by positivity, ?_⟩
  intro f hf hc
  obtain ⟨G, hwspec, hcc, hmem, hder⟩ := MemWkpOn.exists_compactSupport_jet hf hc
  set W : ℝ≥0∞ := wkpENorm (ENNReal.ofReal (n : ℝ)) 2 Set.univ f hf with hWdef
  have hbound : ∀ (is : MultiIndex n), is.length ≤ 1 →
      ∃ (hm1 : MemWkpOn (ENNReal.ofReal (n : ℝ)) 1 Set.univ (G is)),
        MemLp (G is) (ENNReal.ofReal q) volume ∧
        eLpNorm (G is) (ENNReal.ofReal q) volume ≤
          ENNReal.ofReal (Cl * ((listsUpTo (n := n) 1).card : ℝ) *
            ((listsUpTo (n := n) 2).card : ℝ)) * W := by
    intro is his
    have his2 : is.length ≤ 2 := by omega
    obtain ⟨hG2, hb2⟩ := si_jet_wkp_bound (k := 2) (hf := hf) hwspec hmem is his2
    have h1 : 1 ≤ 2 - is.length := by omega
    have hG1 : MemWkpOn (ENNReal.ofReal (n : ℝ)) 1 Set.univ (G is) := hG2.mono h1
    have hb1 : wkpENorm (ENNReal.ofReal (n : ℝ)) 1 Set.univ (G is) hG1 ≤
        ((listsUpTo (n := n) 1).card : ℝ≥0∞) *
          wkpENorm (ENNReal.ofReal (n : ℝ)) (2 - is.length) Set.univ (G is) hG2 :=
      si_wkpENorm_le_card_mul h1 hG2
    have hcard : ((listsUpTo (n := n) (2 - is.length)).card : ℝ≥0∞) ≤
        ((listsUpTo (n := n) 2).card : ℝ≥0∞) := by
      have h := Finset.card_le_card (listsUpTo_mono (n := n) (by omega : 2 - is.length ≤ 2))
      exact_mod_cast h
    obtain ⟨hmq, hbq⟩ := hlim (G is) hG1 (hcc is)
    refine ⟨hG1, hmq, ?_⟩
    calc eLpNorm (G is) (ENNReal.ofReal q) volume
        ≤ ENNReal.ofReal Cl * wkpENorm (ENNReal.ofReal (n : ℝ)) 1 Set.univ (G is) hG1 := hbq
      _ ≤ ENNReal.ofReal Cl * (((listsUpTo (n := n) 1).card : ℝ≥0∞) *
            wkpENorm (ENNReal.ofReal (n : ℝ)) (2 - is.length) Set.univ (G is) hG2) := by
          gcongr
      _ ≤ ENNReal.ofReal Cl * (((listsUpTo (n := n) 1).card : ℝ≥0∞) *
            (((listsUpTo (n := n) 2).card : ℝ≥0∞) * W)) := by
          gcongr
          calc wkpENorm (ENNReal.ofReal (n : ℝ)) (2 - is.length) Set.univ (G is) hG2
              ≤ ((listsUpTo (n := n) (2 - is.length)).card : ℝ≥0∞) * W := hb2
            _ ≤ ((listsUpTo (n := n) 2).card : ℝ≥0∞) * W := by gcongr
      _ = ENNReal.ofReal (Cl * ((listsUpTo (n := n) 1).card : ℝ) *
            ((listsUpTo (n := n) 2).card : ℝ)) * W :=
          si_ofReal_mul_card_mul_card hCl (listsUpTo (n := n) 1).card
            (listsUpTo (n := n) 2).card W
  have hm : MemWkpOn (ENNReal.ofReal q) 1 Set.univ f := by
    intro is his
    obtain ⟨hG1, hmq, _⟩ := hbound is his
    exact ⟨G is, hwspec is (by omega), by simpa using hmq⟩
  refine ⟨hm, ?_⟩
  rw [wkpENorm]
  refine le_trans (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal (Cl *
      ((listsUpTo (n := n) 1).card : ℝ) * ((listsUpTo (n := n) 2).card : ℝ)) * W)
    (fun is _ => ?_)) ?_
  · have hisl : is.1.length ≤ 1 := mem_listsUpTo.mp is.2
    obtain ⟨hG1, hmq, hbq⟩ := hbound is.1 hisl
    have hchoose : HasWeakDerivMulti f is.1 (Classical.choose (hm is.1 hisl)) :=
      (Classical.choose_spec (hm is.1 hisl)).1
    have hae : Classical.choose (hm is.1 hisl) =ᵐ[volume] G is.1 :=
      HasWeakDerivMulti.ae_eq hchoose (hwspec is.1 (by omega))
    calc eLpNorm (Classical.choose (hm is.1 hisl)) (ENNReal.ofReal q)
          (volume.restrict Set.univ)
        = eLpNorm (G is.1) (ENNReal.ofReal q) (volume.restrict Set.univ) :=
          eLpNorm_congr_ae (ae_restrict_of_ae hae)
      _ = eLpNorm (G is.1) (ENNReal.ofReal q) volume := by rw [Measure.restrict_univ]
      _ ≤ ENNReal.ofReal (Cl * ((listsUpTo (n := n) 1).card : ℝ) *
            ((listsUpTo (n := n) 2).card : ℝ)) * W := hbq
  · rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
    refine le_of_eq ?_
    have hcast : (((listsUpTo (n := n) 1).card : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal (((listsUpTo (n := n) 1).card : ℕ) : ℝ) :=
      (ENNReal.ofReal_natCast _).symm
    rw [hcast, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

/-- **整数情形的降指数常数链**：若 `n/p = J ∈ ℕ`（`J ≥ 1`），则从
`W^{J+1,p}(ℝⁿ)`（紧支撑）出发做 `J-1` 次 GNS 降指数，得到 `W^{2,n}(ℝⁿ)`，
且 `wkpENorm` 沿常数链被控制。

对应 Evans 证明（整数情形）中的 `l = [n/p]-1 = J-1` 步；
`si_descent_chain` 只覆盖 `n/p` 非整数（`floor` 严格小于 `n/p`）的情形，
故此处按 `n/Q_j = J - j` 重新归纳。 -/
theorem si_descent_int {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hn : 0 < n) {J : ℕ}
    (hJe : (n : ℝ) / p = (J : ℝ)) (hJ1 : 1 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (hf : MemWkpOn (ENNReal.ofReal p) (J + 1) Set.univ f), HasCompactSupport f →
      ∃ (hmem : MemWkpOn (ENNReal.ofReal (n : ℝ)) 2 Set.univ f),
        wkpENorm (ENNReal.ofReal (n : ℝ)) 2 Set.univ f hmem ≤
          ENNReal.ofReal C * wkpENorm (ENNReal.ofReal p) (J + 1) Set.univ f hf := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  have key : ∀ (j : ℕ), j ≤ J - 1 → ∃ (Q C : ℝ), 0 ≤ C ∧ 0 < Q ∧
      (n : ℝ) / Q = (n : ℝ) / p - (j : ℝ) ∧
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
        (hf : MemWkpOn (ENNReal.ofReal p) (J + 1) Set.univ f), HasCompactSupport f →
        ∃ (hmem : MemWkpOn (ENNReal.ofReal Q) (J + 1 - j) Set.univ f),
          wkpENorm (ENNReal.ofReal Q) (J + 1 - j) Set.univ f hmem ≤
            ENNReal.ofReal C * wkpENorm (ENNReal.ofReal p) (J + 1) Set.univ f hf := by
    intro j hj
    induction j with
    | zero =>
        refine ⟨p, 1, zero_le_one, hp0, by rw [Nat.cast_zero, sub_zero], ?_⟩
        intro f hf hc
        exact ⟨hf, by rw [ENNReal.ofReal_one, one_mul]; exact le_rfl⟩
    | succ j ih =>
        have hj' : j ≤ J - 1 := by omega
        obtain ⟨Q, Cj, hCj, hQpos, hQeq, hmain⟩ := ih hj'
        have hjJ : j + 2 ≤ J := by omega
        have hJj : (2 : ℝ) ≤ (J : ℝ) - (j : ℝ) := by
          have h2 : (j : ℝ) + 2 ≤ (J : ℝ) := by exact_mod_cast hjJ
          linarith
        have h1 : (1 : ℝ) < (n : ℝ) / Q := by rw [hQeq]; linarith
        have hQn : Q < (n : ℝ) := by
          have h2 : (1 : ℝ) * Q < ((n : ℝ) / Q) * Q := mul_lt_mul_of_pos_right h1 hQpos
          rwa [one_mul, div_mul_cancel₀ _ (ne_of_gt hQpos)] at h2
        have hQ1 : (1 : ℝ) ≤ Q := by
          have hnp : (n : ℝ) / p ≤ (n : ℝ) := by
            rw [div_le_iff₀ hp0]
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have h3 : (n : ℝ) / Q ≤ (n : ℝ) := by
            rw [hQeq]
            have h4 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
            linarith
          have h4 : (n : ℝ) / Q * Q ≤ (n : ℝ) * Q := mul_le_mul_of_nonneg_right h3 (le_of_lt hQpos)
          rw [div_mul_cancel₀ _ (ne_of_gt hQpos)] at h4
          have h5 : (n : ℝ) * 1 ≤ (n : ℝ) * Q := by simpa using h4
          exact le_of_mul_le_mul_left h5 hnpos
        obtain ⟨Cst, hCst, hstep⟩ := si_one_step (n := n) (q := Q) hQ1 hQn (J + 1 - j) (by omega)
        refine ⟨sobolevIneq.conjugateExponent n Q, Cst * Cj, mul_nonneg hCst hCj,
          sobolevIneq.conjugateExponent_pos hQpos hQn, ?_, ?_⟩
        · have hrec := sobolevIneq.one_div_conjugateExponent hQpos hQn
          have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
          have hQne : Q ≠ 0 := ne_of_gt hQpos
          have hcalc : (n : ℝ) * (1 / Q - 1 / (n : ℝ)) = (n : ℝ) / Q - 1 := by
            field_simp
          rw [div_eq_mul_one_div, hrec, hcalc, hQeq]
          push_cast
          ring
        · intro f hf hc
          obtain ⟨hmemj, hbj⟩ := hmain f hf hc
          obtain ⟨hmemS, hbS⟩ := hstep f hmemj hc
          refine ⟨hmemS, ?_⟩
          calc wkpENorm (ENNReal.ofReal (sobolevIneq.conjugateExponent n Q))
                (J + 1 - (j + 1)) Set.univ f hmemS
              = wkpENorm (ENNReal.ofReal (sobolevIneq.conjugateExponent n Q))
                ((J + 1 - j) - 1) Set.univ f hmemS := rfl
            _ ≤ ENNReal.ofReal Cst * wkpENorm (ENNReal.ofReal Q) (J + 1 - j) Set.univ f hmemj := hbS
            _ ≤ ENNReal.ofReal Cst *
                  (ENNReal.ofReal Cj * wkpENorm (ENNReal.ofReal p) (J + 1) Set.univ f hf) := by
                gcongr
            _ = ENNReal.ofReal (Cst * Cj) * wkpENorm (ENNReal.ofReal p) (J + 1) Set.univ f hf := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul hCst]
  obtain ⟨Q, C, hC, hQpos, hQeq, hmain⟩ := key (J - 1) le_rfl
  have hQeqn : Q = (n : ℝ) := by
    have h1 : (n : ℝ) / Q = 1 := by
      rw [hQeq, hJe, Nat.cast_sub hJ1]
      norm_num
    rw [div_eq_one_iff_eq (ne_of_gt hQpos)] at h1
    exact h1.symm
  have hidx : J + 1 - (J - 1) = 2 := by omega
  refine ⟨C, hC, ?_⟩
  intro f hf hc
  obtain ⟨hmem, hb⟩ := hmain f hf hc
  obtain ⟨hmem2, hEq⟩ := si_transport_both (p := ENNReal.ofReal Q)
    (q := ENNReal.ofReal (n : ℝ)) (k := J + 1 - (J - 1)) (l := 2)
    (by rw [hQeqn]) hidx hmem
  refine ⟨hmem2, ?_⟩
  rw [hEq]
  exact hb

/-- **整数情形 (ii) 的整体版本**（`univ` 上、紧支撑、`n/p = J ∈ ℕ`）。

存在常数 `C`，使任一紧支撑的 `f ∈ W^{k,p}(ℝⁿ)`（`n/p = J`、`k ≥ J+1`）有：
一族函数 `H` 给出所有 `|α| ≤ k-J-1` 阶弱导数，`H [] =ᵐ f`，各 `H α` 连续，
`|α| ≤ k-J-1` 时一致范数被 `C‖f‖_{W^{k,p}}` 控制，`|α| = k-J-1` 时
`γ`-Hölder 半范数被控制；`γ ∈ (0,1)` 任意。

证明（Evans 整数情形的整体化）：对 `|α| ≤ k-J-1`，用 `si_jet_wkp_bound` 得
`D^α f ∈ W^{k-|α|,p}`，再用 `si_descent_int` 降指数 `J-1` 次得
`D^α f ∈ W^{2,n}(ℝⁿ)`，用 `si_one_step_lim`（`W^{2,n} ⊆ W^{1,Q}`，
`n/Q = 1-γ`）得 `W^{1,Q}`，最后用 `si_morrey_global` 取出连续代表元
（Morrey 指数 `1-n/Q = γ`）。 -/
theorem si_gsob_int_global {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {J : ℕ} (hJe : (n : ℝ) / p = (J : ℝ)) (hJ1 : 1 ≤ J) (hJk : J + 1 ≤ k)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (hf : MemWkpOn (ENNReal.ofReal p) k Set.univ f), HasCompactSupport f →
      ∃ H : MultiIndex n → (EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ α, α.length ≤ k - J - 1 → Continuous (H α)) ∧
        (∀ (α : MultiIndex n) (i : Fin n),
          (i :: α).length ≤ k - J - 1 → HasWeakDeriv (H α) (H (i :: α)) i) ∧
        H [] =ᵐ[volume] f ∧
        (∀ α, α.length ≤ k - J - 1 →
          ∀ x, |H α x| ≤ C * (wkpENorm (ENNReal.ofReal p) k Set.univ f hf).toReal) ∧
        (∀ α, α.length ≤ k - J - 1 →
          ∀ x y, |H α x - H α y| ≤
            C * (wkpENorm (ENNReal.ofReal p) k Set.univ f hf).toReal *
              ‖x - y‖ ^ γ) := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  set Q : ℝ := (n : ℝ) / (1 - γ) with hQdef
  have h1γ : (0 : ℝ) < 1 - γ := by linarith
  have hQn : (n : ℝ) < Q := by
    rw [hQdef, lt_div_iff₀ h1γ]
    nlinarith
  have hγeq : sobolevIneq.morreyExponent n Q = γ := by
    rw [sobolevIneq.morreyExponent, hQdef]
    field_simp
    ring
  obtain ⟨Cm, hCm, hmorrey⟩ := si_morrey_global (n := n) (q := Q) (by omega) hQn
  obtain ⟨Cl, hCl, hone⟩ := si_one_step_lim (n := n) hn hQn
  obtain ⟨Cd, hCd, hdescent⟩ := si_descent_int (n := n) (p := p) hp (by omega) hJe hJ1
  set cardJ : ℝ := ((listsUpTo (n := n) (J + 1)).card : ℝ) with hcardJdef
  set Kf : ℕ → ℝ :=
    fun l => Cm * Cl * Cd * cardJ * ((listsUpTo (n := n) (k - l)).card : ℝ) with hKfdef
  have hKfnn : ∀ l, 0 ≤ Kf l := by
    intro l
    rw [hKfdef]
    have h1 : 0 ≤ Cm * Cl * Cd * cardJ :=
      mul_nonneg (mul_nonneg (mul_nonneg hCm hCl) hCd) (Nat.cast_nonneg _)
    exact mul_nonneg h1 (Nat.cast_nonneg _)
  refine ⟨∑ β ∈ listsUpTo (n := n) k, Kf β.length, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun β _ => hKfnn β.length)
  intro f hf hc
  obtain ⟨G, hwspec, hcc, hmem, hder⟩ := MemWkpOn.exists_compactSupport_jet hf hc
  set W : ℝ≥0∞ := wkpENorm (ENNReal.ofReal p) k Set.univ f hf with hWdef
  have hWtop : W ≠ ⊤ := (wkpENorm_lt_top hf).ne
  have hWr : 0 ≤ W.toReal := ENNReal.toReal_nonneg
  have hex : ∀ (α : MultiIndex n), α.length ≤ k - J - 1 →
      ∃ Hα : EuclideanSpace ℝ (Fin n) → ℝ,
        Continuous Hα ∧ Hα =ᵐ[volume] G α ∧
        (∀ x, |Hα x| ≤ Kf α.length * W.toReal) ∧
        (∀ x y, |Hα x - Hα y| ≤ Kf α.length * W.toReal * ‖x - y‖ ^ γ) := by
    intro α hαm
    have hαk : α.length ≤ k := by omega
    obtain ⟨hGα, hbGα⟩ := si_jet_wkp_bound (k := k) (hf := hf) hwspec hmem α hαk
    have hJ1' : J + 1 ≤ k - α.length := by omega
    have hbGJ : wkpENorm (ENNReal.ofReal p) (J + 1) Set.univ (G α) (hGα.mono hJ1') ≤
        ((listsUpTo (n := n) (J + 1)).card : ℝ≥0∞) *
          wkpENorm (ENNReal.ofReal p) (k - α.length) Set.univ (G α) hGα :=
      si_wkpENorm_le_card_mul hJ1' hGα
    obtain ⟨hmem2, hb2⟩ := hdescent (G α) (hGα.mono hJ1') (hcc α)
    have hstep1 : wkpENorm (ENNReal.ofReal (n : ℝ)) 2 Set.univ (G α) hmem2 ≤
        ENNReal.ofReal Cd * (((listsUpTo (n := n) (J + 1)).card : ℝ≥0∞) *
          (((listsUpTo (n := n) (k - α.length)).card : ℝ≥0∞) * W)) := by
      calc wkpENorm (ENNReal.ofReal (n : ℝ)) 2 Set.univ (G α) hmem2
          ≤ ENNReal.ofReal Cd *
              wkpENorm (ENNReal.ofReal p) (J + 1) Set.univ (G α) (hGα.mono hJ1') := hb2
        _ ≤ ENNReal.ofReal Cd * (((listsUpTo (n := n) (J + 1)).card : ℝ≥0∞) *
              wkpENorm (ENNReal.ofReal p) (k - α.length) Set.univ (G α) hGα) :=
            mul_le_mul' le_rfl hbGJ
        _ ≤ ENNReal.ofReal Cd * (((listsUpTo (n := n) (J + 1)).card : ℝ≥0∞) *
              (((listsUpTo (n := n) (k - α.length)).card : ℝ≥0∞) * W)) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl hbGα)
    have hbnum : wkpENorm (ENNReal.ofReal (n : ℝ)) 2 Set.univ (G α) hmem2 ≤
        ENNReal.ofReal (Cd * cardJ * ((listsUpTo (n := n) (k - α.length)).card : ℝ)) * W := by
      refine le_trans hstep1 ?_
      rw [hcardJdef, si_ofReal_mul_card_mul_card hCd (listsUpTo (n := n) (J + 1)).card
        (listsUpTo (n := n) (k - α.length)).card W]
    have hnum : (wkpENorm (ENNReal.ofReal (n : ℝ)) 2 Set.univ (G α) hmem2).toReal ≤
        Cd * cardJ * ((listsUpTo (n := n) (k - α.length)).card : ℝ) * W.toReal := by
      have h1 : (ENNReal.ofReal (Cd * cardJ *
            ((listsUpTo (n := n) (k - α.length)).card : ℝ)) * W).toReal
          = Cd * cardJ * ((listsUpTo (n := n) (k - α.length)).card : ℝ) * W.toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      calc (wkpENorm (ENNReal.ofReal (n : ℝ)) 2 Set.univ (G α) hmem2).toReal
          ≤ (ENNReal.ofReal (Cd * cardJ *
              ((listsUpTo (n := n) (k - α.length)).card : ℝ)) * W).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWtop) hbnum
        _ = _ := h1
    obtain ⟨hmemQ, hbQ⟩ := hone (G α) hmem2 (hcc α)
    have hnum2 : (wkpENorm (ENNReal.ofReal Q) 1 Set.univ (G α) hmemQ).toReal ≤
        Cl * (Cd * cardJ * ((listsUpTo (n := n) (k - α.length)).card : ℝ) * W.toReal) := by
      have h1 : (ENNReal.ofReal Cl *
            wkpENorm (ENNReal.ofReal (n : ℝ)) 2 Set.univ (G α) hmem2).toReal
          = Cl * (wkpENorm (ENNReal.ofReal (n : ℝ)) 2 Set.univ (G α) hmem2).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCl]
      calc (wkpENorm (ENNReal.ofReal Q) 1 Set.univ (G α) hmemQ).toReal
          ≤ (ENNReal.ofReal Cl *
              wkpENorm (ENNReal.ofReal (n : ℝ)) 2 Set.univ (G α) hmem2).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (wkpENorm_lt_top hmem2).ne) hbQ
        _ = Cl * (wkpENorm (ENNReal.ofReal (n : ℝ)) 2 Set.univ (G α) hmem2).toReal := h1
        _ ≤ Cl * (Cd * cardJ * ((listsUpTo (n := n) (k - α.length)).card : ℝ) * W.toReal) := by
            gcongr
    obtain ⟨Hα, hHae, hHcont, hHsup, hHhold⟩ := hmorrey (G α) hmemQ
    have hkey : Cm * (Cl * (Cd * cardJ *
          ((listsUpTo (n := n) (k - α.length)).card : ℝ) * W.toReal))
        = Kf α.length * W.toReal := by
      rw [hKfdef]
      ring
    refine ⟨Hα, hHcont, hHae, ?_, ?_⟩
    · intro x
      calc |Hα x| ≤ Cm * (wkpENorm (ENNReal.ofReal Q) 1 Set.univ (G α) hmemQ).toReal := hHsup x
        _ ≤ Cm * (Cl * (Cd * cardJ *
              ((listsUpTo (n := n) (k - α.length)).card : ℝ) * W.toReal)) :=
            mul_le_mul_of_nonneg_left hnum2 hCm
        _ = Kf α.length * W.toReal := hkey
    · intro x y
      have hγnn : 0 ≤ ‖x - y‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
      calc |Hα x - Hα y|
          ≤ Cm * (wkpENorm (ENNReal.ofReal Q) 1 Set.univ (G α) hmemQ).toReal *
              ‖x - y‖ ^ sobolevIneq.morreyExponent n Q := hHhold x y
        _ = Cm * (wkpENorm (ENNReal.ofReal Q) 1 Set.univ (G α) hmemQ).toReal *
              ‖x - y‖ ^ γ := by rw [hγeq]
        _ ≤ Cm * (Cl * (Cd * cardJ *
              ((listsUpTo (n := n) (k - α.length)).card : ℝ) * W.toReal)) *
              ‖x - y‖ ^ γ := by
            apply mul_le_mul_of_nonneg_right _ hγnn
            exact mul_le_mul_of_nonneg_left hnum2 hCm
        _ = Kf α.length * W.toReal * ‖x - y‖ ^ γ := by rw [hkey]
  have hKle : ∀ (α : MultiIndex n), α.length ≤ k - J - 1 →
      Kf α.length ≤ ∑ β ∈ listsUpTo (n := n) k, Kf β.length := by
    intro α hα
    refine Finset.single_le_sum (f := fun β : MultiIndex n => Kf β.length)
      (fun β _ => hKfnn β.length) ?_
    exact mem_listsUpTo.mpr (by omega)
  let H : MultiIndex n → (EuclideanSpace ℝ (Fin n) → ℝ) :=
    fun α => if h : α.length ≤ k - J - 1 then Classical.choose (hex α h) else 0
  have hHspec : ∀ (α : MultiIndex n) (hα : α.length ≤ k - J - 1),
      H α = Classical.choose (hex α hα) := by
    intro α hα
    show (if h : α.length ≤ k - J - 1 then Classical.choose (hex α h) else 0) = _
    rw [dif_pos hα]
  refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα
    rw [hHspec α hα]
    exact (Classical.choose_spec (hex α hα)).1
  · intro α i hi
    have hα : α.length ≤ k - J - 1 := by simp only [List.length_cons] at hi; omega
    have hαk : α.length ≤ k := by omega
    have hik : (i :: α).length ≤ k := by simp only [List.length_cons]; omega
    have haeα : Classical.choose (hex α hα) =ᵐ[volume] G α :=
      (Classical.choose_spec (hex α hα)).2.1
    have haei : Classical.choose (hex (i :: α) hi) =ᵐ[volume] G (i :: α) :=
      (Classical.choose_spec (hex (i :: α) hi)).2.1
    rw [hHspec α hα, hHspec (i :: α) hi]
    exact (hder α hαk i hik).congr haeα.symm haei.symm
  · have h0 : ([] : MultiIndex n).length ≤ k - J - 1 := by
      simp only [List.length_nil]
      omega
    rw [hHspec [] h0]
    have hae0 : Classical.choose (hex [] h0) =ᵐ[volume] G [] :=
      (Classical.choose_spec (hex [] h0)).2.1
    have hG0 : G [] = f := hwspec [] (by simp)
    rw [← hG0]
    exact hae0
  · intro α hα x
    rw [hHspec α hα]
    have h1 := (Classical.choose_spec (hex α hα)).2.2.1 x
    calc |Classical.choose (hex α hα) x| ≤ Kf α.length * W.toReal := h1
      _ ≤ (∑ β ∈ listsUpTo (n := n) k, Kf β.length) * W.toReal :=
          mul_le_mul_of_nonneg_right (hKle α hα) hWr
  · intro α hα x y
    rw [hHspec α hα]
    have h1 := (Classical.choose_spec (hex α hα)).2.2.2 x y
    have hγnn : 0 ≤ ‖x - y‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
    calc |Classical.choose (hex α hα) x - Classical.choose (hex α hα) y|
        ≤ Kf α.length * W.toReal * ‖x - y‖ ^ γ := h1
      _ ≤ (∑ β ∈ listsUpTo (n := n) k, Kf β.length) * W.toReal * ‖x - y‖ ^ γ := by
          apply mul_le_mul_of_nonneg_right _ hγnn
          exact mul_le_mul_of_nonneg_right (hKle α hα) hWr

/-- **一般的 Sobolev 不等式，(ii) `k > n/p`，`n/p` 为整数**
（`theorem:ch05-一般Sobolev不等式` 的第二种情形）。

此时正则性阶数为 `k - n/p - 1`，而 Hölder 指数 `γ` 可以是**任一小于 1 的正数**。
结论形式同 `sobolevIneq.general_sobolev_gt`。

TODO(statement fixed): 补回 LaTeX 原文的「`U` 为 `ℝⁿ` 的有界开子集」，原语句漏抄了
`hUo : IsOpen U` 与 `hUb : Bornology.IsBounded U`。这两条在证明中并未直接使用
（有界性被扩张定理 `HasExtension` 的紧支撑延拓吸收），保留它们是为了与
`theorem:ch05-一般Sobolev不等式` 的假设逐条一致。

TODO(statement): 另补 `2 ≤ n`。`n = 1` 的临界端点（此时 `p = 1`）需要一维的
`W^{1,1}(ℝ) ⊆ L^∞`（该一维端点已在本文件的 `si_one_dim_memLp_top` 中证完，
但本定理的原证明走 `si_gsob_int_global`（带 `2 ≤ n`），本轮**未改写**）；
`si_limiting_ln`、`si_one_step_lim`、`si_gsob_int_global` 也都带 `2 ≤ n`。
`n = 0` 为退化情形。除这两点外，陈述与 Evans 原文一致。

证明（与 LaTeX 原文第 3 步一致）：记 `J = [n/p] = n/p`、`m = k-J-1`。
由扩张定理取紧支撑延拓 `u₁ ∈ W^{k,p}(ℝⁿ)`；对每个 `|α| ≤ m`，`D^α u₁ ∈ W^{k-|α|,p}`，
用 GNS 降指数 `J-1` 次得 `D^α u₁ ∈ W^{2,n}(ℝⁿ)`（`si_descent_int`），
再用临界嵌入 `W^{1,n} ⊆ L^Q`（`si_limiting_ln`、`si_one_step_lim`，其中 `n/Q = 1-γ`）
得 `D^α u₁ ∈ W^{1,Q}`；Morrey 不等式（`si_morrey_global`，指数 `1-n/Q = γ`）
给出连续代表元与 Hölder 界。最后用 `si_contDiffOn_of_truncJet` /
`si_iterDeriv_eq_of_truncJet` 组装成 `C^{k-J-1,γ}(Ū)` 的同一代表元，
并沿扩张的范数不等式把常数拉回 `U`；整体估计由 `si_gsob_int_global` 提供。 -/
theorem sobolevIneq.general_sobolev_gt_integer {n : ℕ} {k : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (hn : 2 ≤ n) (hk : (n : ℝ) < (k : ℝ) * p)
    (hint : (n : ℝ) / p = (Nat.floor ((n : ℝ) / p) : ℝ))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hU : ∀ j : ℕ, sobolevIneq.HasExtension (ENNReal.ofReal p) j U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : MemWkpOn (ENNReal.ofReal p) k U u),
      ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
        u' =ᵐ[volume.restrict U] u ∧
        MemCkGamma (sobolevIneq.regularityOrder n k p) γ U u' ∧
        (∀ α : MultiIndex n, α.length ≤ sobolevIneq.regularityOrder n k p →
          supNormOn U (iterDeriv u' α) ≤
            ENNReal.ofReal C * wkpENorm (ENNReal.ofReal p) k U u hu) ∧
        (∀ α : MultiIndex n, α.length = sobolevIneq.regularityOrder n k p →
          holderSeminorm U γ (iterDeriv u' α) ≤
            ENNReal.ofReal C * wkpENorm (ENNReal.ofReal p) k U u hu) := by
  classical
  set J : ℕ := Nat.floor ((n : ℝ) / p) with hJdef
  have hJe : (n : ℝ) / p = (J : ℝ) := by
    rw [hJdef]
    exact hint
  have hreg : sobolevIneq.regularityOrder n k p = k - J - 1 := by
    rw [sobolevIneq.regularityOrder, ← hJdef]
  rw [hreg]
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  have hJ1 : 1 ≤ J := by
    have h1 : (0 : ℝ) < (J : ℝ) := by rw [← hJe]; positivity
    exact_mod_cast h1
  have hJk : J + 1 ≤ k := by
    have h1 : (n : ℝ) / p < (k : ℝ) := by
      rw [div_lt_iff₀ hp0]
      nlinarith
    have h2 : (J : ℝ) < (k : ℝ) := by rw [← hJe]; exact h1
    have h3 : J < k := by exact_mod_cast h2
    omega
  obtain ⟨C₁, hC₁, hext⟩ := hU k
  obtain ⟨Cg, hCg, hglob⟩ :=
    si_gsob_int_global (n := n) hn (k := k) (p := p) hp (J := J) hJe hJ1 hJk hγ0 hγ1
  refine ⟨Cg * C₁, mul_nonneg hCg hC₁, ?_⟩
  intro u hu
  obtain ⟨u₁, hu₁, hagree, hcs, hnorm⟩ := hext u hu
  obtain ⟨H, hcont, hder, hae, hsup, hhold⟩ := hglob u₁ hu₁ hcs
  set Wu : ℝ≥0∞ := wkpENorm (ENNReal.ofReal p) k U u hu with hWudef
  have hWutop : Wu ≠ ⊤ := (wkpENorm_lt_top hu).ne
  set Wt : ℝ := (wkpENorm (ENNReal.ofReal p) k Set.univ u₁ hu₁).toReal with hWtdef
  have hMemu : MemLp u₁ (ENNReal.ofReal p) volume := by
    obtain ⟨g, hg, hgm⟩ := hu₁ [] (by simp)
    rw [show g = u₁ from hg, Measure.restrict_univ] at hgm
    exact hgm
  have hWtle : Wt ≤ C₁ * Wu.toReal := by
    have h1 := hnorm hu₁
    calc Wt = (wkpENorm (ENNReal.ofReal p) k Set.univ u₁ hu₁).toReal := rfl
      _ ≤ (ENNReal.ofReal C₁ * wkpENorm (ENNReal.ofReal p) k U u hu).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWutop) h1
      _ = C₁ * Wu.toReal := by
          rw [ENNReal.toReal_mul, ← hWudef, ENNReal.toReal_ofReal hC₁]
  have hiter : ∀ α : MultiIndex n, α.length ≤ k - J - 1 →
      iterDeriv (H []) α = H α :=
    si_iterDeriv_eq_of_truncJet (m := k - J - 1) hder hcont
  have hHolderUniv : ∀ α : MultiIndex n, α.length ≤ k - J - 1 →
      HolderOn Set.univ γ (H α) := by
    intro α hα
    exact ⟨Cg * Wt, mul_nonneg hCg ENNReal.toReal_nonneg, fun x _ y _ => hhold α hα x y⟩
  have haeU : H [] =ᵐ[volume.restrict U] u := by
    have h1 : H [] =ᵐ[volume.restrict U] u₁ := ae_mono Measure.restrict_le_self hae
    have h2 : u₁ =ᵐ[volume.restrict U] u := by
      refine ae_eq_restrict_of_forall_mem ?_ ?_ (fun x hx => hagree x hx)
      · exact hMemu.aestronglyMeasurable.restrict
      · obtain ⟨g, hg, hgm⟩ := hu [] (by simp)
        rw [show g = u from hg] at hgm
        exact hgm.aestronglyMeasurable
    exact h1.trans h2
  have hWtle' : Cg * Wt ≤ Cg * C₁ * Wu.toReal := by
    have h := mul_le_mul_of_nonneg_left hWtle hCg
    linarith
  refine ⟨H [], haeU, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hcd : ContDiff ℝ ((k - J - 1 : ℕ) : ℕ∞) (H []) :=
        contDiffOn_univ.mp (si_contDiffOn_of_truncJet (m := k - J - 1) hder hcont isOpen_univ)
      exact hcd.contDiffOn
    · intro α hα
      rw [hiter α hα]
      obtain ⟨C0, hC0, hb⟩ := hHolderUniv α hα
      exact holderOn_uniformContinuousOnBddSucc hγ0
        ⟨C0, hC0, fun x _ y _ => hb x (Set.mem_univ x) y (Set.mem_univ y)⟩
    · intro α hα
      rw [hiter α (le_of_eq hα)]
      obtain ⟨C0, hC0, hb⟩ := hHolderUniv α (le_of_eq hα)
      exact ⟨C0, hC0, fun x _ y _ => hb x (Set.mem_univ x) y (Set.mem_univ y)⟩
  · intro α hα
    rw [hiter α hα]
    rw [supNormOn]
    refine iSup_le (fun x => ?_)
    have h1 : |H α x.1| ≤ Cg * Wt := hsup α hα x.1
    calc ENNReal.ofReal |H α x.1| ≤ ENNReal.ofReal (Cg * Wt) := ENNReal.ofReal_le_ofReal h1
      _ ≤ ENNReal.ofReal (Cg * C₁ * Wu.toReal) := ENNReal.ofReal_le_ofReal hWtle'
      _ = ENNReal.ofReal (Cg * C₁) * Wu := by
          rw [hWudef, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hWutop]
  · intro α hα
    rw [hiter α (le_of_eq hα)]
    have hCnn : (0 : ℝ) ≤ Cg * C₁ * Wu.toReal := by positivity
    have hb := holderSeminorm_le_of_bound (U := U) (γ := γ)
      (C := Cg * C₁ * Wu.toReal) hCnn (f := H α) ?_
    · refine le_trans hb ?_
      rw [hWudef, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hWutop]
    · intro x _ y _
      have h1 : |H α x - H α y| ≤ Cg * Wt * ‖x - y‖ ^ γ := hhold α (le_of_eq hα) x y
      have h3 : 0 ≤ ‖x - y‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
      calc |H α x - H α y| ≤ Cg * Wt * ‖x - y‖ ^ γ := h1
        _ ≤ (Cg * C₁ * Wu.toReal) * ‖x - y‖ ^ γ :=
            mul_le_mul_of_nonneg_right hWtle' h3

/-! ### 一维端点：`W^{1,1}(ℝ) ⊆ L^∞(ℝ)`

`n = 1`、`p = 1` 是 `si_gsob_int_global`（要求 `2 ≤ n`）覆盖不到的唯一端点。
本节把它补齐：紧支撑的 `f ∈ W^{1,1}(ℝ)` 有 a.e. 有界的代表，于是可以**升指数**到
`W^{K,2}(ℝ)`（`2 > 1 = n`），从而回到 `n/p` 非整数的整体嵌入 `si_gsob_gt_global`。

证明路线（一维专用）：

1. `si_one_dim_abs_le_lintegral`：一维时坐标直线 `sliceAt 0 x t = t • e₀` 与基点无关，
   故 `lineIntegral_contDiff_abs_le_lintegral` 给出的点值估计
   `|v x| ≤ ∫⁻ t, |D v (t • e₀)|` 对**一切** `x` 一致成立；再用
   `MeasureTheory.volume_eq_of_finrank_eq_one` 把 `ℝ¹` 上的积分换成一元积分。
2. `si_one_dim_memLp_top`：取磨光列 `v k = f^ε`，则 `D v k = (Df)^ε`，于是
   `|v k x| ≤ ‖(Df)^ε‖_{L¹} ≤ ‖Df‖_{L¹}`（`lpTools_eLpNorm_mollify_le`）一致有界；
   沿 `mollify_ae_tendsto` 的 a.e. 收敛子列取极限得 `|f| ≤ ‖Df‖_{L¹}` a.e.。
3. `si_one_dim_memWkp_two`：把 `MemWkpOn` 的每一层 `D^α f`（`|α| ≤ K`）看作
   `W^{1,1}(ℝ)` 的元素（下一层就是它的弱导数），用上一条得 `L^∞`，再与已有的 `L¹`
   插值成 `L²`。 -/

/-- **`L¹` + a.e. 有界 ⟹ `L²`**（任意测度空间）。

由 `memLp_iff` 化归为 `∫⁻ ‖f‖ₑ^2 < ⊤`，并用逐点估计
`‖f x‖ₑ^2 = ‖f x‖ₑ · ‖f x‖ₑ ≤ ofReal C · ‖f x‖ₑ` 与 `lintegral_mono_ae` 控制。 -/
theorem si_memLp_two_of_ae_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {C : ℝ} (hf : MemLp f 1 μ) (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : MemLp f 2 μ := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hptop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hptop hf.aestronglyMeasurable]
  have hle : ∀ᵐ x ∂μ, ‖f x‖ₑ ^ ((2 : ℝ≥0∞).toReal) ≤ ENNReal.ofReal C * ‖f x‖ₑ := by
    filter_upwards [hb] with x hx
    rw [ENNReal.toReal_ofNat, show ((2 : ℝ) = ((2 : ℕ) : ℝ)) by norm_num,
      ENNReal.rpow_natCast, pow_two]
    have hx' : ‖f x‖ₑ ≤ ENNReal.ofReal C := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hx
    exact mul_le_mul_of_nonneg_right hx' (by simp)
  have hmain : ∫⁻ x, ‖f x‖ₑ ^ ((2 : ℝ≥0∞).toReal) ∂μ
      ≤ ENNReal.ofReal C * eLpNorm f 1 μ := by
    calc ∫⁻ x, ‖f x‖ₑ ^ ((2 : ℝ≥0∞).toReal) ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal C * ‖f x‖ₑ ∂μ := lintegral_mono_ae hle
      _ = ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ∂μ :=
          lintegral_const_mul'' (ENNReal.ofReal C) hf.aestronglyMeasurable.aemeasurable.eNorm
      _ = ENNReal.ofReal C * eLpNorm f 1 μ := by
          rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  exact lt_of_le_of_lt hmain
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- **`L¹ ∩ L^∞ ⊆ L²`**：由 `ae_le_eLpNormEssSup` 取出 `L^∞` 的本质上界后
调用 `si_memLp_two_of_ae_bound`。 -/
theorem si_memLp_two_of_memLp_one_of_memLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (h1 : MemLp f 1 μ) (htop : MemLp f ⊤ μ) : MemLp f 2 μ := by
  have hbdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal := by
    have h : eLpNorm f ⊤ μ < ⊤ := htop.eLpNorm_lt_top
    filter_upwards [MeasureTheory.ae_le_eLpNormEssSup (μ := μ) (f := f)] with x hx
    rw [← eLpNorm_exponent_top htop.aestronglyMeasurable] at hx
    rw [Real.eNorm_eq_ofReal_abs] at hx
    have hx' : ENNReal.ofReal ‖f x‖ ≤ eLpNorm f ⊤ μ := by
      rwa [Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_iff_le_toReal h.ne).mp hx'
  exact si_memLp_two_of_ae_bound h1 hbdd

/-- 一维欧氏空间中每一点都是基向量的倍数：`x = x 0 • e₀`。 -/
theorem si_fin_one_eq_smul (x : EuclideanSpace ℝ (Fin 1)) :
    x = x 0 • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) := by
  ext j
  rw [Subsingleton.elim j 0]
  simp

/-- **一维点值估计**：一维时 `sliceAt 0 x t = t • e₀` 与基点 `x` 无关，故
`C¹` 紧支撑函数在任一点的值被方向弱导数沿整条直线的 `L¹` 积分控制；再用
`MeasureTheory.volume_eq_of_finrank_eq_one`（`‖e₀‖ = 1`，故系数为 `1`）作变量替换
`t ↦ t • e₀`（`lintegral_map`）。 -/
theorem si_one_dim_abs_le_lintegral {v : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) (x : EuclideanSpace ℝ (Fin 1)) :
    ENNReal.ofReal |v x| ≤
      ∫⁻ z, ENNReal.ofReal ‖(fderiv ℝ v z) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ := by
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ) with he
  have hmain := lineIntegral_contDiff_abs_le_lintegral (n := 1) hv hc (0 : Fin 1) x
  have hslice : ∀ t : ℝ, sliceAt (0 : Fin 1) x t = t • e := by
    intro t
    ext j
    rw [Subsingleton.elim j 0]
    simp [he, PiLp.smul_apply]
  have hstep1 : (∫⁻ t, ENNReal.ofReal ‖(fderiv ℝ v (sliceAt (0 : Fin 1) x t))
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖)
      = ∫⁻ (t : ℝ), ENNReal.ofReal ‖(fderiv ℝ v (t • e)) e‖ := by
    refine lintegral_congr (fun t => ?_)
    rw [hslice t]
  rw [hstep1] at hmain
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      = Measure.map (fun t : ℝ => t • e) volume := by
    have h := MeasureTheory.volume_eq_of_finrank_eq_one (E := EuclideanSpace ℝ (Fin 1))
      (by simpa using EuclideanSpace.finrank_euclideanSpace_fin (n := 1)) (v := e) (by simp [he])
    have hnorm : ‖e‖ₑ = 1 := by simp [eNorm_eq_nnNorm, he]
    rw [hnorm, one_smul] at h
    exact h
  have hGmeas : Measurable fun z : EuclideanSpace ℝ (Fin 1) =>
      ENNReal.ofReal ‖(fderiv ℝ v z) e‖ := by
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin 1) => (fderiv ℝ v z) e :=
      (hv.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hcont.abs.measurable.ennreal_ofReal
  have hgmeas : Measurable (fun t : ℝ => t • e) := by fun_prop
  have hconv : (∫⁻ (t : ℝ), ENNReal.ofReal ‖(fderiv ℝ v (t • e)) e‖)
      = ∫⁻ z, ENNReal.ofReal ‖(fderiv ℝ v z) e‖ := by
    conv_rhs => rw [hvol]
    exact (MeasureTheory.lintegral_map hGmeas hgmeas).symm
  rw [hconv] at hmain
  exact hmain

/-- **一维端点：`W^{1,1}(ℝ) ⊆ L^∞(ℝ)`**（紧支撑）。

取磨光列 `v k = f^{ε_k}`（`ε_k = 1/(k+1) → 0`）。由 `approx_iterDeriv_mollify`，
`D v k = (Df)^{ε_k}`，故 `si_one_dim_abs_le_lintegral` 给出
`|v k x| ≤ ‖(Df)^{ε_k}‖_{L¹} ≤ ‖Df‖_{L¹}`（`lpTools_eLpNorm_mollify_le`，对 `x`、`k` 一致）；
再用 `mollify_ae_tendsto`（a.e. 收敛）与 `le_of_tendsto` 把界搬到 `f` 上，
最后 `memLp_top_of_bound`。 -/
theorem si_one_dim_memLp_top {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : MemWkpOn (ENNReal.ofReal 1) 1 Set.univ f) (hc : HasCompactSupport f) :
    MemLp f ⊤ volume := by
  classical
  set g : EuclideanSpace ℝ (Fin 1) → ℝ := Classical.choose (hf [(0 : Fin 1)] (by simp)) with hgdef
  have hgspec : HasWeakDerivMulti f [(0 : Fin 1)] g :=
    (Classical.choose_spec (hf [(0 : Fin 1)] (by simp))).1
  have hgmem : MemLp g (ENNReal.ofReal 1) volume := by
    have h := (Classical.choose_spec (hf [(0 : Fin 1)] (by simp))).2
    simpa [hgdef, Measure.restrict_univ] using h
  have hgw' : HasWeakDeriv f g (0 : Fin 1) := by
    obtain ⟨h0, hh0, hgw⟩ := hgspec
    exact hh0 ▸ hgw
  have hLI : LocallyIntegrable f volume := hgw'.1
  have hgLI : LocallyIntegrable g volume := hgmem.locallyIntegrable (by simp)
  have hfmem : MemLp f (ENNReal.ofReal 1) volume := by
    obtain ⟨h, hh, hm⟩ := hf [] (by simp)
    rw [show h = f from hh, Measure.restrict_univ] at hm
    exact hm
  set eps : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with heps
  have hepspos : ∀ k, 0 < eps k := by intro k; simp only [heps]; positivity
  have heps0 : Filter.Tendsto eps Filter.atTop (𝓝 0) := by
    simp only [heps]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  set A : ℝ≥0∞ := eLpNorm g (ENNReal.ofReal 1) volume with hA
  have hAtop : A ≠ ⊤ := hgmem.eLpNorm_ne_top
  have hpoint : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)),
      |mollify (n := 1) (eps k) (hepspos k) f x| ≤ A.toReal := by
    intro k x
    have hvcd : ContDiff ℝ 1 (mollify (n := 1) (eps k) (hepspos k) f) :=
      (mollify_contDiff hLI (eps k) (hepspos k)).of_le (by simp)
    have hcs : HasCompactSupport (mollify (n := 1) (eps k) (hepspos k) f) :=
      mollify_hasCompactSupport (n := 1) hc (eps k) (hepspos k)
    have h1 := si_one_dim_abs_le_lintegral hvcd hcs x
    have hder : iterDeriv (mollify (n := 1) (eps k) (hepspos k) f) [(0 : Fin 1)]
        = mollify (n := 1) (eps k) (hepspos k) g :=
      approx_iterDeriv_mollify [(0 : Fin 1)] hgspec (eps k) (hepspos k)
    have hpt : ∀ z, (fderiv ℝ (mollify (n := 1) (eps k) (hepspos k) f) z)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = mollify (n := 1) (eps k) (hepspos k) g z := by
      intro z
      have hzz := congrFun hder z
      simpa [iterDeriv_cons, iterDeriv_nil] using hzz
    have hideq : (∫⁻ z, ENNReal.ofReal ‖(fderiv ℝ (mollify (n := 1) (eps k) (hepspos k) f) z)
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖)
        = ∫⁻ z, ENNReal.ofReal ‖mollify (n := 1) (eps k) (hepspos k) g z‖ :=
      lintegral_congr (fun z => by rw [hpt z])
    have h2 : ENNReal.ofReal |mollify (n := 1) (eps k) (hepspos k) f x|
        ≤ ∫⁻ z, ENNReal.ofReal ‖mollify (n := 1) (eps k) (hepspos k) g z‖ := by
      rw [← hideq]
      exact h1
    have hmollmeas : AEStronglyMeasurable (mollify (n := 1) (eps k) (hepspos k) g) volume :=
      (mollify_contDiff hgLI (eps k) (hepspos k)).continuous.aestronglyMeasurable
    have heq : (∫⁻ z, ENNReal.ofReal ‖mollify (n := 1) (eps k) (hepspos k) g z‖)
        = eLpNorm (mollify (n := 1) (eps k) (hepspos k) g) (ENNReal.ofReal 1) volume := by
      rw [show (ENNReal.ofReal (1 : ℝ)) = 1 by simp,
        eLpNorm_one_eq_lintegral_eNorm hmollmeas]
      refine lintegral_congr (fun z => ?_)
      simp [Real.eNorm_eq_ofReal_abs]
    have hle : eLpNorm (mollify (n := 1) (eps k) (hepspos k) g) (ENNReal.ofReal 1) volume ≤ A :=
      lpTools_eLpNorm_mollify_le (eps k) (hepspos k) (by simp) (by simp) hgmem
    have h3 : ENNReal.ofReal |mollify (n := 1) (eps k) (hepspos k) f x| ≤ A := by
      rw [heq] at h2
      exact le_trans h2 hle
    exact (ENNReal.ofReal_le_iff_le_toReal hAtop).mp h3
  have haebdd : ∀ᵐ x ∂volume, ‖f x‖ ≤ A.toReal := by
    filter_upwards [mollify_ae_tendsto (n := 1) hLI hepspos heps0] with x hx
    have hxn : Filter.Tendsto (fun k => ‖mollify (n := 1) (eps k) (hepspos k) f x‖)
        Filter.atTop (𝓝 ‖f x‖) := hx.norm
    exact le_of_tendsto hxn (Filter.Eventually.of_forall (fun k => hpoint k x))
  exact memLp_top_of_bound hfmem.aestronglyMeasurable A.toReal haebdd

/-- **一维端点（升指数）**：`W^{K+1,1}(ℝ) ∩ C_c(ℝ) ⊆ W^{K,2}(ℝ)`。

用 `MemWkpOn.exists_compactSupport_jet` 取紧支撑 jet `G`。对 `|α| ≤ K`，
`G α` 属于 `W^{1,1}(ℝ)`（其弱导数是 `G (i :: α)`，`Fin 1` 只有一个方向），
于是 `si_one_dim_memLp_top` 给出 `G α ∈ L^∞`；与 `G α ∈ L¹` 插值得 `G α ∈ L²`。 -/
theorem si_one_dim_memWkp_two {K : ℕ} {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : MemWkpOn (ENNReal.ofReal 1) (K + 1) Set.univ f) (hc : HasCompactSupport f) :
    MemWkpOn 2 K Set.univ f := by
  classical
  obtain ⟨G, hwspec, hcs, hmem, hder⟩ := MemWkpOn.exists_compactSupport_jet hf hc
  intro is his
  have his1 : is.length ≤ K + 1 := by omega
  have hlen : ∀ i : Fin 1, (i :: is).length ≤ K + 1 := by
    intro i
    simp only [List.length_cons]
    omega
  refine ⟨G is, hwspec is his1, ?_⟩
  rw [Measure.restrict_univ]
  have hG1 : MemWkpOn (ENNReal.ofReal 1) 1 Set.univ (G is) := by
    intro t ht
    have ht' : t = [] ∨ ∃ i : Fin 1, t = [i] := by
      cases t with
      | nil => exact Or.inl rfl
      | cons a t' =>
          cases t' with
          | nil => exact Or.inr ⟨a, rfl⟩
          | cons b t'' => simp at ht
    rcases ht' with rfl | ⟨i, rfl⟩
    · exact ⟨G is, rfl, by simpa using hmem is his1⟩
    · exact ⟨G (i :: is), ⟨G is, rfl, hder is his1 i (hlen i)⟩,
        by simpa using hmem (i :: is) (hlen i)⟩
  have htop : MemLp (G is) ⊤ volume := si_one_dim_memLp_top hG1 (hcs is)
  exact si_memLp_two_of_memLp_one_of_memLp_top (by simpa using hmem is his1) htop

/-! ### 剪切的整体化与整体 `C^m` 代表元

本小节为 `sobolevIneq.contDiffOn_of_memSobolevInfty`（**无 `HasExtension`**）铺路：
把 `U` 上的弱导数局部地「搬到 `ℝⁿ` 上」，再用整体 Sobolev 嵌入取 `C^m` 代表元。

1. `si_memSobolevInftyOn_univ_mul_cutoff`：`ζ ∈ C_c^∞(U)` 时 `ζu ∈ W^{∞,p}(ℝⁿ)`。
   用 `msV` 弱导数系统 + `hasWeakDerivMulti_leib`（多指标弱 Leibniz）与
   `ms_memLp_leib`（Leibniz 和的 `L^p` 归属，`tsupport ζ ⊆ U` 保证「换测度」）。
2. `si_exists_global_Cm_of_regular` / `si_exists_global_Cm_of_one_dim`：紧支撑的
   `f ∈ W^{∞,p}(ℝⁿ)` 有 `C^m` 代表元（`m` 任意）：
   * `p = ⊤`：由 `MemWkpOn.exists_compactSupport_jet` 取紧支撑 jet，逐层用
     `si_memLp_of_memLp_top_of_hasCompactSupport` 的同款论证降到有限指数 `q = n + 2 > n`；
   * `p` 有限、`n/p` 非整数：`si_gsob_gt_global`；
   * `p` 有限、`n/p` 为整数、`2 ≤ n`：`si_gsob_int_global`；
   * `n = 1`、`p = 1`：先用 `si_one_dim_memWkp_two` 把指数升到 `2 > n`，再用
     `si_gsob_gt_global`。 -/

/-- **剪切不破坏 `W^{∞,p}(ℝⁿ)` 成员性**：`ζ ∈ C_c^∞(U)`、`u ∈ W^{∞,p}(U)` 时
`ζu ∈ W^{∞,p}(ℝⁿ)`。

证明：取 `K₁ = max K 1`（保证 `msV_locallyIntegrable` 可用），令 `V := msV (hu K₁)`。
`hasWeakDerivMulti_leib` 给出 `D^is(ζu) = leib ζ V is`；`ms_memLp_leib`
（用 `tsupport ζ ⊆ U` 与 `msV_mem'`）给出 `MemLp (leib ζ V is) p volume`，
即 `volume.restrict univ` 上的 `L^p` 归属。 -/
theorem si_memSobolevInftyOn_univ_mul_cutoff {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemSobolevInftyOn p U u)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζcd : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hζc : HasCompactSupport ζ) (hζsub : tsupport ζ ⊆ U) :
    MemSobolevInftyOn p Set.univ (fun x => ζ x * u x) := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  intro K
  set K₁ : ℕ := max K 1 with hK₁def
  have hK₁pos : 1 ≤ K₁ := le_max_right _ _
  have hKK₁ : K ≤ K₁ := le_max_left _ _
  set V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := msV (hu K₁) with hV
  have hVLI : ∀ t, LocallyIntegrable (V t) volume :=
    msV_locallyIntegrable (hu K₁) hK₁pos hn
  have hchain : ∀ (t : MultiIndex n) (i : Fin n), (i :: t).length ≤ K₁ →
      HasWeakDeriv (V t) (V (i :: t)) i := fun t i ht => msV_chain (hu K₁) ht
  have hV0 : V [] = u := msV_spec_nil (hu K₁)
  have hVmem : ∀ t, MemLp (V t) p (volume.restrict U) := fun t => msV_mem' (hu K₁) t
  intro is his
  have his₁ : is.length ≤ K₁ := le_trans his hKK₁
  refine ⟨leib ζ V is, ?_, ?_⟩
  · exact hasWeakDerivMulti_leib hζcd hζc hVLI hchain hV0 is his₁
  · rw [Measure.restrict_univ]
    exact ms_memLp_leib hUo hp0 hζcd hζc hζsub hVmem is

/-- **整体 `C^m` 代表元**（`n ≥ 1`；排除 `n = 1`、`p = 1` 的退化端点）。

设 `f ∈ W^{∞,p}(ℝⁿ)` 紧支撑。则对任意 `m`，存在弱导数 jet `H`：
各 `H α`（`|α| ≤ m`）连续、互为弱导数（截断到 `|α| ≤ m`），且 `H [] =ᵐ f`。

分情形：`p = ⊤` 逐层降到 `q = n + 2`；`p` 有限且 `n/p` 非整数用 `si_gsob_gt_global`；
`n/p` 为整数且 `2 ≤ n` 用 `si_gsob_int_global`。`n = 1`、`p = 1` 的情形由
`si_exists_global_Cm_of_one_dim` 承担（若 `2 ≤ n` 不成立则 `p ≠ ofReal 1`，
而 `n = 1` 时 `¬ IsNonInteger 1 q` 又迫使 `q = 1`，矛盾）。 -/
theorem si_exists_global_Cm_of_regular {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hnp : 2 ≤ n ∨ p ≠ ENNReal.ofReal 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemSobolevInftyOn p Set.univ f)
    (hc : HasCompactSupport f) (m : ℕ) :
    ∃ H : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ α, α.length ≤ m → Continuous (H α)) ∧
      (∀ (α : MultiIndex n) (i : Fin n), (i :: α).length ≤ m → HasWeakDeriv (H α) (H (i :: α)) i) ∧
      H [] =ᵐ[volume] f := by
  classical
  by_cases hpt : p = ⊤
  · subst hpt
    set q : ℝ := (n : ℝ) + 2 with hqdef
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hq1 : (1 : ℝ) ≤ q := by rw [hqdef]; linarith
    have hqpos : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq1
    have hfl0 : Nat.floor ((n : ℝ) / q) = 0 := by
      rw [Nat.floor_eq_zero, div_lt_one hqpos]
      rw [hqdef]; linarith
    have hni : sobolevIneq.IsNonInteger n q := by
      rw [sobolevIneq.IsNonInteger, hfl0]
      rw [show ((0 : ℕ) : ℝ) = 0 by norm_num]
      exact div_pos hnpos hqpos
    have hreg : sobolevIneq.regularityOrder n (m + 1) q = m := by
      rw [sobolevIneq.regularityOrder, hfl0]; omega
    have hk : (n : ℝ) < ((m + 1 : ℕ) : ℝ) * q := by
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        push_cast
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      nlinarith
    obtain ⟨G, hwspec, hcs, hmem, hder⟩ := MemWkpOn.exists_compactSupport_jet (hf (m + 1)) hc
    have hdown : MemWkpOn (ENNReal.ofReal q) (m + 1) Set.univ f := by
      intro is his
      refine ⟨G is, hwspec is his, ?_⟩
      rw [Measure.restrict_univ]
      have hK : IsCompact (tsupport (G is)) := hcs is
      have hfin : volume (tsupport (G is)) ≠ ⊤ := hK.measure_lt_top.ne
      haveI : IsFiniteMeasure (volume.restrict (tsupport (G is))) :=
        isFiniteMeasure_restrict.mpr hfin
      have h1 : MemLp (G is) ⊤ (volume.restrict (tsupport (G is))) := (hmem is his).restrict _
      have h2 : MemLp (G is) (ENNReal.ofReal q) (volume.restrict (tsupport (G is))) :=
        MemLp.mono_exponent h1 le_top
      have heq : eLpNorm (G is) (ENNReal.ofReal q) (volume.restrict (tsupport (G is)))
          = eLpNorm (G is) (ENNReal.ofReal q) volume :=
        eLpNorm_restrict_eq_of_support_subset (hmem is his).aestronglyMeasurable
          (subset_tsupport _)
      rw [memLp_iff] at h2 ⊢
      rwa [heq] at h2
    obtain ⟨Cg, hCg, hglob⟩ :=
      si_gsob_gt_global (n := n) (k := m + 1) (p := q) hq1 hk hni
    obtain ⟨H, hcont, hder', hae, -, -⟩ := hglob f hdown hc
    rw [hreg] at hcont hder'
    exact ⟨H, hcont, hder', hae⟩
  · set q : ℝ := p.toReal with hqdef
    have hq1 : 1 ≤ q := by
      have h := ENNReal.toReal_mono hpt hp
      simpa using h
    have hqpos : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq1
    have hp_eq : p = ENNReal.ofReal q := (ENNReal.ofReal_toReal hpt).symm
    have hf' : MemSobolevInftyOn (ENNReal.ofReal q) Set.univ f := by rw [← hp_eq]; exact hf
    by_cases hni : sobolevIneq.IsNonInteger n q
    · set J : ℕ := Nat.floor ((n : ℝ) / q) with hJdef
      set K : ℕ := m + 1 + J with hKdef
      have hJk : J + 1 ≤ K := by omega
      have h1 : (n : ℝ) / q < (J : ℝ) + 1 := by rw [hJdef]; exact Nat.lt_floor_add_one _
      have h2 : ((J : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast hJk
      have hklt : (n : ℝ) / q < (K : ℝ) := lt_of_lt_of_le h1 h2
      have hk : (n : ℝ) < (K : ℝ) * q := by
        rw [div_lt_iff₀ hqpos] at hklt
        linarith
      have hreg : sobolevIneq.regularityOrder n K q = m := by
        rw [sobolevIneq.regularityOrder, ← hJdef, hKdef]
        omega
      obtain ⟨Cg, hCg, hglob⟩ :=
        si_gsob_gt_global (n := n) (k := K) (p := q) hq1 hk hni
      obtain ⟨H, hcont, hder', hae, -, -⟩ := hglob f (hf' K) hc
      rw [hreg] at hcont hder'
      exact ⟨H, hcont, hder', hae⟩
    · have hn2 : 2 ≤ n := by
        by_cases h2 : 2 ≤ n
        · exact h2
        · exfalso
          rcases hnp with h | h
          · exact h2 h
          · have hn1 : n = 1 := by omega
            subst hn1
            have hni' : ¬ ((Nat.floor ((1 : ℝ) / q) : ℝ) < (1 : ℝ) / q) := hni
            have hx : (1 : ℝ) / q = (Nat.floor ((1 : ℝ) / q) : ℝ) :=
              le_antisymm (not_lt.mp hni') (Nat.floor_le (by positivity))
            have hqeq : q = 1 := by
              have h1 : (0 : ℝ) < 1 / q := by positivity
              have hle1 : (1 : ℝ) / q ≤ 1 := by rw [div_le_one hqpos]; exact hq1
              have hpos : 0 < Nat.floor ((1 : ℝ) / q) := by
                have h2 : (0 : ℝ) < (Nat.floor ((1 : ℝ) / q) : ℝ) := by rw [← hx]; exact h1
                exact_mod_cast h2
              have hle : Nat.floor ((1 : ℝ) / q) ≤ 1 := by
                have h2 : (Nat.floor ((1 : ℝ) / q) : ℝ) ≤ 1 := by rw [← hx]; exact hle1
                exact_mod_cast h2
              have hfl : Nat.floor ((1 : ℝ) / q) = 1 := by omega
              have hone : (1 : ℝ) / q = 1 := by rw [hx, hfl]; norm_num
              rw [div_eq_one_iff_eq hqpos.ne'] at hone
              exact hone.symm
            exact h (by rw [hp_eq, hqeq])
      set J : ℕ := Nat.floor ((n : ℝ) / q) with hJdef
      have hJe : (n : ℝ) / q = (J : ℝ) := by
        have hni' : ¬ ((Nat.floor ((n : ℝ) / q) : ℝ) < (n : ℝ) / q) := hni
        rw [hJdef]
        exact le_antisymm (not_lt.mp hni') (Nat.floor_le (by positivity))
      set K : ℕ := m + 1 + J with hKdef
      have hJ1 : 1 ≤ J := by
        have h1 : (0 : ℝ) < (J : ℝ) := by rw [← hJe]; positivity
        exact_mod_cast h1
      have hJk : J + 1 ≤ K := by omega
      have hreg : K - J - 1 = m := by omega
      obtain ⟨Cg, hCg, hglob⟩ :=
        si_gsob_int_global (n := n) hn2 (k := K) (p := q) hq1 (J := J) hJe hJ1 hJk
          (γ := 1 / 2) (by norm_num) (by norm_num)
      obtain ⟨H, hcont, hder', hae, -, -⟩ := hglob f (hf' K) hc
      rw [hreg] at hcont hder'
      exact ⟨H, hcont, hder', hae⟩

/-- **整体 `C^m` 代表元**（`n = 1`、`p = 1` 端点）：先用 `si_one_dim_memWkp_two`
把 `W^{m+2,1}(ℝ)` 升成 `W^{m+1,2}(ℝ)`（`2 > 1 = n`），再调用 `si_gsob_gt_global`
（`n/p = \frac{1}{2}` 非整数、`regularityOrder 1 (m+1) 2 = m`）。 -/
theorem si_exists_global_Cm_of_one_dim {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : MemSobolevInftyOn (ENNReal.ofReal 1) Set.univ f) (hc : HasCompactSupport f)
    (m : ℕ) :
    ∃ H : MultiIndex 1 → EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ α, α.length ≤ m → Continuous (H α)) ∧
      (∀ (α : MultiIndex 1) (i : Fin 1), (i :: α).length ≤ m → HasWeakDeriv (H α) (H (i :: α)) i) ∧
      H [] =ᵐ[volume] f := by
  classical
  have hmem2 : MemWkpOn 2 (m + 1) Set.univ f :=
    si_one_dim_memWkp_two (K := m + 1) (hf ((m + 1) + 1)) hc
  have hfl2 : Nat.floor ((1 : ℝ) / 2) = 0 := by rw [Nat.floor_eq_zero]; norm_num
  have hni12 : sobolevIneq.IsNonInteger 1 (2 : ℝ) := by
    simp only [sobolevIneq.IsNonInteger, Nat.cast_one]
    rw [hfl2]; norm_num
  have hreg : sobolevIneq.regularityOrder 1 (m + 1) 2 = m := by
    rw [sobolevIneq.regularityOrder]
    simp only [Nat.cast_one]
    rw [hfl2]; omega
  have hk : ((1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) * 2 := by
    push_cast
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  obtain ⟨Cg, hCg, hglob⟩ :=
    si_gsob_gt_global (n := 1) (k := m + 1) (p := 2) (by norm_num) hk hni12
  obtain ⟨H, hcont, hder', hae, -, -⟩ := hglob f hmem2 hc
  rw [hreg] at hcont hder'
  exact ⟨H, hcont, hder', hae⟩
/-- **`W^{∞,p}(U) ∩ C(U) ⊆ C^∞(U)`**（`theorem:ch05-Winfty光滑性` (1)）。

设 `U` 非空开、`1 ≤ p ≤ ∞`，`u ∈ W^{∞,p}(U)` 且在 `U` 上连续。则 `u ∈ C^∞(U)`。

TODO(statement fixed): 原陈述（无 `ContinuousOn u U`）**为假**。原因：
`MemSobolevInftyOn p U u` 只约束 `u` 的 a.e. 等价类（`MemLp` 与弱导数都是 a.e.
概念），而 `ContDiffOn` 是逐点性质。反例：取 `U = univ`、`p = 2`、`u₀ ≡ 0`
（`MemSobolevInftyOn 2 univ u₀` 成立），把 `u₀` 在单点 `0` 处的值改成 `1` 得 `u`。
则 `u =ᵐ[volume] u₀`，故 `MemSobolevInftyOn 2 univ u` 仍成立（弱导数只依赖 a.e.
取值），但 `u` 在 `0` 处不连续，故 `¬ ContDiffOn ℝ ⊤ u univ`。
补上 `huc : ContinuousOn u U` 后陈述为真：由
`sobolevIneq.exists_memCinftyClosure_of_memSobolevInfty` 有 a.e. 相等的 `C^∞`
代表 `u*`；`u - u*` 在开集 `U` 上连续且 a.e. 为零，故在 `U` 上恒为零
（差集非空相对开集则有正测度），于是 `u = u*`。

a.e. 形式（不需 `u` 连续）见
`sobolevIneq.exists_memCinftyClosure_of_memSobolevInfty`。

**证明（本轮完成）**：三步。

1. **局部化**：`ContDiffOn` 是局部性质（`contDiffOn_of_locally_contDiffOn`），
   故只需对每个 `x₀ ∈ U` 找球 `B = Metric.ball x₀ (r/4) ⊆ U` 并证
   `ContDiffOn ℝ m u B`。取 `ContDiffBump`（`rIn = r/4`、`rOut = r/2`）作为剪切 `ζ`：
   `ContDiff ℝ ⊤ ζ`、`HasCompactSupport ζ`、`tsupport ζ = closedBall x₀ (r/2) ⊆ U`
   （用 `Metric.isOpen_iff` 取 `r > 0` 使 `Metric.ball x₀ r ⊆ U`）、`ζ ≡ 1` 于
   `closedBall x₀ (r/4)`。
2. **搬到 `ℝⁿ`**：`si_memSobolevInftyOn_univ_mul_cutoff` 用 `msV` 弱导数系统 +
   `hasWeakDerivMulti_leib`（多指标弱 Leibniz）+ `ms_memLp_leib` 给出
   `ζu ∈ W^{∞,p}(ℝⁿ)` 且紧支撑（`hζc.mul_right`）。
3. **整体嵌入 + 局部化收尾**：`si_exists_global_Cm_of_regular`（以及 `n = 1`、`p = 1`
   端点的 `si_exists_global_Cm_of_one_dim`）给出连续弱导数 jet `H`，使
   `ContDiffOn ℝ m (H []) univ`（`si_contDiffOn_of_truncJet`）。在 `B` 上
   `ζu = u`，且 `H [] =ᵐ ζu`、两侧在开集 `B` 上连续，故由
   `MeasureTheory.Measure.eqOn_open_of_ae_eq` 得 `H [] = u` 于 `B`，于是
   `ContDiffOn ℝ m u B`（`ContDiffOn.congr`）。`m` 任意，即得
   `ContDiffOn ℝ ⊤ u U`（把 `ContDiffOn ℝ (↑(⊤ : ℕ∞))` 按定义展开为「对一切 `m`」）。

**各分支的整体嵌入**（`si_exists_global_Cm_of_regular` /
`si_exists_global_Cm_of_one_dim`）：

* `p = ⊤`：由 `MemWkpOn.exists_compactSupport_jet` 取紧支撑 jet，逐层把 `⊤` 降成
  有限指数 `q = n + 2 > n`（换到 `volume.restrict (tsupport f)` 这个有限测度上用
  `MemLp.mono_exponent`，再用 `eLpNorm_restrict_eq_of_support_subset` 换回），
  然后 `si_gsob_gt_global`（`n/q ∈ (0,1)` 非整数、`⌊n/q⌋ = 0`）；
* `p` 有限、`n/p` 非整数：取 `k = m + 1 + ⌊n/p⌋`（于是 `regularityOrder n k p = m`
  且 `n < k p`），调用 `si_gsob_gt_global`；
* `p` 有限、`n/p` 为整数、`2 ≤ n`：同一个 `k`，调用 `si_gsob_int_global`（`γ = \frac{1}{2}`）；
* `n = 1`、`p = 1`：由 `¬ IsNonInteger 1 q` 与 `q ≥ 1` 得 `q = 1`；先用
  `si_one_dim_memWkp_two` 把 `W^{m+2,1}(ℝ)` 升成 `W^{m+1,2}(ℝ)`（`2 > 1 = n`），
  再调用 `si_gsob_gt_global`。

本定理**不需要** `HasExtension`：剪切把区域上的弱导数搬到 `ℝⁿ` 上，之后所有工具
都只作用于整体紧支撑函数。
 -/
theorem sobolevIneq.contDiffOn_of_memSobolevInfty {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemSobolevInftyOn p U u)
    (huc : ContinuousOn u U) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) u U := by
  classical
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    refine (contDiffOn_const (c := u 0) (s := U) (𝕜 := ℝ)).congr (fun x _ => ?_)
    rw [Subsingleton.elim x 0]
  have key : ∀ m : ℕ, ContDiffOn ℝ (m : ℕ∞) u U := by
    intro m
    refine contDiffOn_of_locally_contDiffOn (fun x₀ hx₀ => ?_)
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hUo x₀ hx₀
    set ζb : ContDiffBump x₀ := ContDiffBump.mk (r / 4) (r / 2) (by positivity) (by linarith) with hζb
    set ζ : EuclideanSpace ℝ (Fin n) → ℝ := (ζb : EuclideanSpace ℝ (Fin n) → ℝ) with hζdef
    have hζcd : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ := ζb.contDiff
    have hζc : HasCompactSupport ζ := ζb.hasCompactSupport
    have hball4 : Metric.ball x₀ (r / 4) ⊆ U :=
      (Metric.ball_subset_ball (by linarith)).trans hrU
    have hζsub : tsupport ζ ⊆ U := by
      intro x hx
      have h1 : x ∈ Metric.closedBall x₀ (r / 2) := by
        rw [← ContDiffBump.tsupport_eq ζb]
        exact hx
      exact hrU (Metric.closedBall_subset_ball (by linarith) h1)
    have hζone : ∀ x ∈ Metric.ball x₀ (r / 4), ζ x = 1 := by
      intro x hx
      exact ContDiffBump.one_of_mem_closedBall ζb (Metric.ball_subset_closedBall hx)
    set F : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ζ x * u x with hFdef
    have hFwk : MemSobolevInftyOn p Set.univ F :=
      si_memSobolevInftyOn_univ_mul_cutoff hn hp hUo hu hζcd hζc hζsub
    have hFcs : HasCompactSupport F := hζc.mul_right
    have hex : ∃ H : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ α, α.length ≤ m → Continuous (H α)) ∧
        (∀ (α : MultiIndex n) (i : Fin n), (i :: α).length ≤ m →
          HasWeakDeriv (H α) (H (i :: α)) i) ∧
        H [] =ᵐ[volume] F := by
      by_cases hcase : 2 ≤ n ∨ p ≠ ENNReal.ofReal 1
      · exact si_exists_global_Cm_of_regular hn hp hcase hFwk hFcs m
      · push_neg at hcase
        obtain ⟨hn2, hp1⟩ := hcase
        obtain rfl : n = 1 := by omega
        subst hp1
        exact si_exists_global_Cm_of_one_dim hFwk hFcs m
    obtain ⟨H, hHcont, hHder, hHae⟩ := hex
    have hHcd : ContDiffOn ℝ (m : ℕ∞) (H []) Set.univ :=
      si_contDiffOn_of_truncJet (m := m) hHder hHcont isOpen_univ
    have hHc : Continuous (H []) := hHcont [] (by simp)
    have hae : H [] =ᵐ[volume.restrict (Metric.ball x₀ (r / 4))] u := by
      have h1 : H [] =ᵐ[volume.restrict (Metric.ball x₀ (r / 4))] F :=
        ae_mono Measure.restrict_le_self hHae
      have h2 : F =ᵐ[volume.restrict (Metric.ball x₀ (r / 4))] u := by
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
        simp only [hFdef]
        rw [hζone y hy, one_mul]
      exact h1.trans h2
    have hEqOn : Set.EqOn (H []) u (Metric.ball x₀ (r / 4)) :=
      MeasureTheory.Measure.eqOn_open_of_ae_eq hae Metric.isOpen_ball
        hHc.continuousOn (huc.mono hball4)
    refine ⟨Metric.ball x₀ (r / 4), Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity), ?_⟩
    rw [show U ∩ Metric.ball x₀ (r / 4) = Metric.ball x₀ (r / 4) from
      Set.inter_eq_right.mpr hball4]
    exact (hHcd.mono (Set.subset_univ _)).congr (fun x hx => (hEqOn hx).symm)
  intro x hx m hm
  exact key m x hx m le_rfl
/-! ### 逐阶代表元：`C^∞` 闭包的第二条的砖块

本节把 `sobolevIneq.exists_memCinftyClosure_of_memSobolevInfty` 拆成
「逐阶取 `C^m(Ū)` 代表元」+「粘合」两步。

**已解决的直觉障碍**：早先担心「`hExt` 只对固定指数 `p` 给出延拓，`p ≤ n` 时无法把
指数抬到 `> n`」。实际上不需要抬指数：`general_sobolev_gt` /
`general_sobolev_gt_integer` 的假设只是 `n < k * p`（以及 `n/p` 是否整数），
对**每个** `m` 都可以取 `k = m + 1 + ⌊n/p⌋`，于是 `regularityOrder n k p = m`；
`p` 固定、`k` 任意放大即可，`hExt` 恰好对一切 `k` 可用。 -/

/-- **粘合**：若对每个 `m` 都存在 `volume.restrict U` 上 a.e. 等于 `u` 的 `C^m(Ū)`
代表元，则存在单一的 `C^∞(Ū)` 代表元。

证明：取 `m = 0` 的代表元 `u' := v 0`。对任意 `m`，`v m` 与 `v 0` 都在 `U` 上连续
且 a.e. 相等，故在开集 `U` 上逐点相等（`MeasureTheory.Measure.eqOn_open_of_ae_eq`）；
`ContDiffOn` 与 `iterDeriv` 都只依赖 `U` 上的逐点值（后者用 `ms_iterDeriv_congr` +
`uniformContinuousOnBdd_congr`），于是 `MemCkClosure m U (v 0)` 由
`MemCkClosure m U (v m)` 转移得到。 -/
theorem si_memCinftyClosure_of_forall_memCkClosure {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ m : ℕ, ∃ v, v =ᵐ[volume.restrict U] u ∧ MemCkClosure m U v) :
    ∃ u', u' =ᵐ[volume.restrict U] u ∧ sobolevIneq.MemCinftyClosure U u' := by
  classical
  choose v hvae hvcls using h
  refine ⟨v 0, hvae 0, fun m => ?_⟩
  have hcm : ContinuousOn (v m) U := (hvcls m).1.continuousOn
  have hc0 : ContinuousOn (v 0) U := (hvcls 0).1.continuousOn
  have hae : v m =ᵐ[volume.restrict U] v 0 := (hvae m).trans (hvae 0).symm
  have heq : ∀ x ∈ U, v m x = v 0 x :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hae hUo hcm hc0
  refine ⟨(hvcls m).1.congr (fun x hx => (heq x hx).symm), fun α hα => ?_⟩
  have hpt : ∀ x ∈ U, iterDeriv (v m) α x = iterDeriv (v 0) α x := by
    intro x hx
    refine ms_iterDeriv_congr ?_ α
    exact Filter.eventually_of_mem (hUo.mem_nhds hx) (fun y hy => heq y hy)
  exact uniformContinuousOnBdd_congr hpt ((hvcls m).2 α hα)

/-- **`n = 0` 的退化情形**：`EuclideanSpace ℝ (Fin 0)` 是单点空间，`U` 至多一个点，
故 `u` 在 `U` 上是常函数，`ContDiffOn` 由 `contDiffOn_const` + `ContDiffOn.congr` 得到；
`MultiIndex 0` 只有 `[]`，故 `iterDeriv u α = u`，一致连续性由 `dist x y = 0` 得到。 -/
theorem si_memCinftyClosure_of_subsingleton {U : Set (EuclideanSpace ℝ (Fin 0))}
    {u : EuclideanSpace ℝ (Fin 0) → ℝ} : sobolevIneq.MemCinftyClosure U u := by
  intro k
  have hsub : ∀ x y : EuclideanSpace ℝ (Fin 0), x = y := fun x y => Subsingleton.elim x y
  have hnil : ∀ α : MultiIndex 0, α = [] := by
    intro α
    match α with
    | [] => rfl
    | i :: _ => exact Fin.elim0 i
  refine ⟨?_, ?_⟩
  · exact (contDiffOn_const (c := u 0) (s := U) (𝕜 := ℝ)).congr
      (fun x _ => congrArg u (hsub x 0))
  · intro α _
    rw [hnil α]
    intro R hR ε hε
    exact ⟨1, one_pos, fun x _ y _ _ => by rw [hsub x y, dist_self]; exact hε⟩

/-- **`p` 有限、`n/p` 非整数**（`n` 任意）：对每个 `m` 取
`k = m + 1 + ⌊n/p⌋`，则 `regularityOrder n k p = m` 且 `n < k p`，直接调用
`sobolevIneq.general_sobolev_gt` 得 `C^{m,γ}(Ū)` 代表元。 -/
theorem si_exists_memCkClosure_of_noninteger {n : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : ∀ j : ℕ, sobolevIneq.HasExtension (ENNReal.ofReal q) j U)
    (hni : sobolevIneq.IsNonInteger n q)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemSobolevInftyOn (ENNReal.ofReal q) U u)
    (m : ℕ) : ∃ v, v =ᵐ[volume.restrict U] u ∧ MemCkClosure m U v := by
  classical
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq
  set J : ℕ := Nat.floor ((n : ℝ) / q) with hJdef
  set k : ℕ := m + 1 + J with hkdef
  have hJk : J + 1 ≤ k := by omega
  have h1 : (n : ℝ) / q < (J : ℝ) + 1 := by
    rw [hJdef]
    exact Nat.lt_floor_add_one ((n : ℝ) / q)
  have h2 : ((J : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hJk
  have hklt : (n : ℝ) / q < (k : ℝ) := lt_of_lt_of_le h1 h2
  have hk : (n : ℝ) < (k : ℝ) * q := by
    rw [div_lt_iff₀ hq0] at hklt
    linarith
  have hreg : sobolevIneq.regularityOrder n k q = m := by
    rw [sobolevIneq.regularityOrder, ← hJdef, hkdef]
    omega
  obtain ⟨C, hC, hmain⟩ :=
    sobolevIneq.general_sobolev_gt (n := n) (k := k) (p := q) hq hk hni hU
  obtain ⟨v, hvae, hvcls, -, -⟩ := hmain u (hu k)
  rw [hreg] at hvcls
  exact ⟨v, hvae, hvcls.toMemCkClosure⟩

/-- **`p` 有限、`n/p` 为整数、`2 ≤ n`**：同样的 `k = m + 1 + ⌊n/p⌋`，改用
`sobolevIneq.general_sobolev_gt_integer`（`γ = \frac{1}{2}` 即可，该定理对任意
`γ ∈ (0,1)` 成立）。 -/
theorem si_exists_memCkClosure_of_integer {n : ℕ} {q : ℝ} (hq : 1 ≤ q) (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hU : ∀ j : ℕ, sobolevIneq.HasExtension (ENNReal.ofReal q) j U)
    (hint : (n : ℝ) / q = (Nat.floor ((n : ℝ) / q) : ℝ))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemSobolevInftyOn (ENNReal.ofReal q) U u)
    (m : ℕ) : ∃ v, v =ᵐ[volume.restrict U] u ∧ MemCkClosure m U v := by
  classical
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq
  set J : ℕ := Nat.floor ((n : ℝ) / q) with hJdef
  set k : ℕ := m + 1 + J with hkdef
  have hJk : J + 1 ≤ k := by omega
  have h1 : (n : ℝ) / q < (J : ℝ) + 1 := by
    rw [← hint]
    linarith
  have h2 : ((J : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hJk
  have hklt : (n : ℝ) / q < (k : ℝ) := lt_of_lt_of_le h1 h2
  have hk : (n : ℝ) < (k : ℝ) * q := by
    rw [div_lt_iff₀ hq0] at hklt
    linarith
  have hreg : sobolevIneq.regularityOrder n k q = m := by
    rw [sobolevIneq.regularityOrder, ← hJdef, hkdef]
    omega
  have hint' : (n : ℝ) / q = (J : ℝ) := by rw [hJdef]; exact hint
  obtain ⟨C, hC, hmain⟩ :=
    sobolevIneq.general_sobolev_gt_integer (n := n) (k := k) (p := q) hq hn hk hint'
      (γ := 1 / 2) (by norm_num) (by norm_num) hUo hUb hU
  obtain ⟨v, hvae, hvcls, -, -⟩ := hmain u (hu k)
  rw [hreg] at hvcls
  exact ⟨v, hvae, hvcls.toMemCkClosure⟩

/-- **紧支撑 + `L^∞` ⇒ `L^q`**（`q` 任意，**不需要**有限测度空间）。

这是 `p = ⊤` 分支的关键砖块。`MemWkpOn.mono_exponent` 与 `MemLp.mono_exponent` 都要求
`[IsFiniteMeasure μ]`，在 `μ = volume`（`ℝⁿ` 上）不成立；但紧支撑 `f` 的 `L^q` 范数只
依赖 `volume.restrict (tsupport f)`，而后者是有限测度。

证明：`volume (tsupport f) < ⊤`（`IsCompact.measure_lt_top`），故
`volume.restrict (tsupport f)` 是有限测度；`MemLp f ⊤ volume ⇒ MemLp f ⊤
(volume.restrict _)`（`MemLp.restrict`），再用 `MemLp.mono_exponent` 降到 `q`；
最后由 `eLpNorm_restrict_eq_of_support_subset`（`support f ⊆ tsupport f`）把
`eLpNorm` 从限制测度换回 `volume`。 -/
theorem si_memLp_of_memLp_top_of_hasCompactSupport {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {q : ℝ≥0∞} (hf : MemLp f ⊤ volume)
    (hc : HasCompactSupport f) : MemLp f q volume := by
  classical
  have hK : IsCompact (tsupport f) := hc
  have hfin : volume (tsupport f) ≠ ⊤ := hK.measure_lt_top.ne
  haveI : IsFiniteMeasure (volume.restrict (tsupport f)) := isFiniteMeasure_restrict.mpr hfin
  have h1 : MemLp f ⊤ (volume.restrict (tsupport f)) := hf.restrict _
  have h2 : MemLp f q (volume.restrict (tsupport f)) := MemLp.mono_exponent h1 le_top
  have heq : eLpNorm f q (volume.restrict (tsupport f)) = eLpNorm f q volume :=
    eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable (subset_tsupport f)
  rw [memLp_iff] at h2 ⊢
  rwa [heq] at h2

/-- **`p = ⊤` 的逐阶代表元**。

思路：`hExt k` 把 `u ∈ W^{k,⊤}(U)` 延拓成紧支撑的 `u₁ ∈ W^{k,⊤}(ℝⁿ)`（在 `U` 上与
`u` 逐点相等）。**关键观察**：`MemWkpOn.mono_exponent` 需要
`[IsFiniteMeasure (volume.restrict Ω)]`，在 `Ω = univ` 上不成立，看似不能把 `⊤` 降成
有限指数；但 `MemWkpOn.exists_compactSupport_jet` 给出的**每个**弱导数代表 `G is` 都
紧支撑，于是可用 `si_memLp_of_memLp_top_of_hasCompactSupport` 逐层把 `⊤` 降成有限
`q`，从而 `u₁ ∈ W^{k,q}(ℝⁿ)`。取 `q = n + 2`（于是 `n/q ∈ (0,1)` 非整数、
`⌊n/q⌋ = 0`）与 `k = m + 1`，则 `n < k q` 且
`regularityOrder n k q = k - 1 = m`，直接调用整体版 `si_gsob_gt_global`（它**不需要**
`HasExtension`，只要 `univ` 上的 `MemWkpOn` + 紧支撑）即得连续 jet `H`；
`si_contDiffOn_of_truncJet` 给出 `ContDiffOn ℝ m`，`si_iterDeriv_eq_of_truncJet` +
`holderOn_uniformContinuousOnBdd` 给出各阶导数在有界集上的一致连续性。 -/
theorem si_exists_memCkClosure_of_top {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hExt : ∀ k : ℕ, sobolevIneq.HasExtension ⊤ k U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemSobolevInftyOn ⊤ U u) (m : ℕ) :
    ∃ v, v =ᵐ[volume.restrict U] u ∧ MemCkClosure m U v := by
  classical
  rcases n with _ | n
  · exact ⟨u, Filter.EventuallyEq.rfl, si_memCinftyClosure_of_subsingleton m⟩
  · set q : ℝ := ((n : ℕ) : ℝ) + 2 with hqdef
    set k : ℕ := m + 1 with hkdef
    have hq2 : (1 : ℝ) ≤ q := by
      rw [hqdef]
      have h : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hqpos : (0 : ℝ) < q := by positivity
    have hnpos : (0 : ℝ) < (((n + 1 : ℕ)) : ℝ) := by positivity
    have hlt : (((n + 1 : ℕ)) : ℝ) < q := by
      rw [hqdef]; push_cast; linarith
    have hquot_pos : (0 : ℝ) < (((n + 1 : ℕ)) : ℝ) / q := div_pos hnpos hqpos
    have hquot_lt : (((n + 1 : ℕ)) : ℝ) / q < 1 := by
      rw [div_lt_one hqpos]; exact hlt
    have hfl : Nat.floor ((((n + 1 : ℕ)) : ℝ) / q) = 0 := by
      rw [Nat.floor_eq_zero]; exact hquot_lt
    have hni : sobolevIneq.IsNonInteger (n + 1) q := by
      rw [sobolevIneq.IsNonInteger, hfl]
      simpa using hquot_pos
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      rw [hkdef]; push_cast
      have h : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hk : (((n + 1 : ℕ)) : ℝ) < (k : ℝ) * q := by
      nlinarith
    have hreg : sobolevIneq.regularityOrder (n + 1) k q = m := by
      rw [sobolevIneq.regularityOrder, hfl, hkdef]
      omega
    obtain ⟨C₁, hC₁, hext⟩ := hExt k
    obtain ⟨u₁, hu₁, hagree, hc₁, hnorm⟩ := hext u (hu k)
    -- 逐层把 `⊤` 降成有限 `q`
    obtain ⟨G, hGwk, hGcs, hGmem, hGder⟩ :=
      MemWkpOn.exists_compactSupport_jet (k := k) hu₁ hc₁
    have hdown : MemWkpOn (ENNReal.ofReal q) k Set.univ u₁ := by
      intro is his
      refine ⟨G is, hGwk is his, ?_⟩
      rw [Measure.restrict_univ]
      exact si_memLp_of_memLp_top_of_hasCompactSupport (hGmem is his) (hGcs is)
    obtain ⟨Cg, hCg, hglob⟩ :=
      si_gsob_gt_global (n := n + 1) (k := k) (p := q) hq2 hk hni
    obtain ⟨H, hcont, hder, hae, hsup, hhold⟩ := hglob u₁ hdown hc₁
    rw [hreg] at hcont hder hsup hhold
    have hγpos : 0 < sobolevIneq.gammaIndex (n + 1) q :=
      (sobolevIneq.gammaIndex_mem_Ioo hni).1
    have hiter : ∀ α : MultiIndex (n + 1), α.length ≤ m → iterDeriv (H []) α = H α :=
      si_iterDeriv_eq_of_truncJet (m := m) hder hcont
    have hMemu : MemLp u ⊤ (volume.restrict U) := by
      obtain ⟨g, hg, hgm⟩ := (hu 0) [] (by simp)
      rw [show g = u from hg] at hgm
      exact hgm
    have hMemu₁ : MemLp u₁ ⊤ volume := by
      obtain ⟨g, hg, hgm⟩ := hu₁ [] (by simp)
      rw [show g = u₁ from hg, Measure.restrict_univ] at hgm
      exact hgm
    have haeU : H [] =ᵐ[volume.restrict U] u := by
      have h1 : H [] =ᵐ[volume.restrict U] u₁ := ae_mono Measure.restrict_le_self hae
      have h2 : u₁ =ᵐ[volume.restrict U] u := by
        refine ae_eq_restrict_of_forall_mem ?_ ?_ (fun x hx => hagree x hx)
        · exact hMemu₁.aestronglyMeasurable.restrict
        · exact hMemu.aestronglyMeasurable
      exact h1.trans h2
    refine ⟨H [], haeU, ?_, ?_⟩
    · exact si_contDiffOn_of_truncJet (m := m) hder hcont hUo
    · intro α hα
      rw [hiter α hα]
      exact holderOn_uniformContinuousOnBdd hγpos
        ⟨Cg * (wkpENorm (ENNReal.ofReal q) k Set.univ u₁ hdown).toReal,
          mul_nonneg hCg ENNReal.toReal_nonneg, fun x _ y _ => hhold α hα x y⟩

/-- **`n = 1`、`p = 1` 的一维端点**（已证）。

假设 `¬ IsNonInteger 1 q` 且 `1 ≤ q` 会强制 `q = 1`：由 `0 < 1/q ≤ 1` 与
`1/q = ⌊1/q⌋`（非整数性的否定）得 `⌊1/q⌋ = 1`，故 `q = 1`。

证明：由 `hExt (m+2)` 取紧支撑延拓 `u₁ ∈ W^{m+2,1}(ℝ)`；一维端点
`si_one_dim_memLp_top`（`W^{1,1}(ℝ) ⊆ L^∞(ℝ)`）给出升指数版本
`si_one_dim_memWkp_two`：`W^{m+2,1}(ℝ) → W^{m+1,2}(ℝ)`。此时 `2 > 1 = n`、
`n/p = \frac{1}{2}` 非整数、`regularityOrder 1 (m+1) 2 = m`、`gammaIndex 1 2 = \frac{1}{2}`，
故 `si_gsob_gt_global` 直接给出连续 jet `H`（`H [] =ᵐ u₁`）与各阶 Hölder 估计。
最后 `si_contDiffOn_of_truncJet` 给 `ContDiffOn ℝ m (H [])`，
`si_iterDeriv_eq_of_truncJet` + `holderOn_uniformContinuousOnBddSucc`（`γ = \frac{1}{2} > 0`）
给各阶导数在 `U` 的有界子集上一致连续，合起来即 `MemCkClosure m U (H [])`；
`H [] =ᵐ[volume.restrict U] u` 由「延拓在 `U` 上逐点相等」与
`ae_eq_restrict_of_forall_mem` 得到。

一维端点的核心砖块：`si_fin_one_eq_smul`（`x = x 0 • e₀`）、
`si_one_dim_abs_le_lintegral`（一维点值估计：`sliceAt 0 x t = t • e₀` 与基点无关，
再用 `MeasureTheory.volume_eq_of_finrank_eq_one` 作换元 `t ↦ t • e₀`）、
`si_one_dim_memLp_top`（磨光列一致有界 + `mollify_ae_tendsto` 取 a.e. 极限）、
`si_one_dim_memWkp_two`（逐层升指数）与 `si_memLp_two_of_ae_bound` /
`si_memLp_two_of_memLp_one_of_memLp_top`（`L¹ ∩ L^∞ ⊆ L²`）。 -/
theorem si_exists_memCkClosure_of_one_dim {q : ℝ} (hq : 1 ≤ q)
    (hni : ¬ sobolevIneq.IsNonInteger 1 q)
    {U : Set (EuclideanSpace ℝ (Fin 1))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hExt : ∀ k : ℕ, sobolevIneq.HasExtension (ENNReal.ofReal q) k U)
    {u : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu : MemSobolevInftyOn (ENNReal.ofReal q) U u) (m : ℕ) :
    ∃ v, v =ᵐ[volume.restrict U] u ∧ MemCkClosure m U v := by
  classical
  -- `¬ IsNonInteger 1 q` 与 `q ≥ 1` 强迫 `q = 1`
  have hqeq : q = 1 := by
    have hq0 : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq
    have h1 : (0 : ℝ) < 1 / q := by positivity
    have hle1 : (1 : ℝ) / q ≤ 1 := by
      rw [div_le_one hq0]; exact hq
    have hni' : ¬ ((Nat.floor ((1 : ℝ) / q) : ℝ) < (1 : ℝ) / q) := hni
    have hx : (1 : ℝ) / q = (Nat.floor ((1 : ℝ) / q) : ℝ) :=
      le_antisymm (not_lt.mp hni') (Nat.floor_le h1.le)
    have hpos : 0 < Nat.floor ((1 : ℝ) / q) := by
      have h2 : (0 : ℝ) < (Nat.floor ((1 : ℝ) / q) : ℝ) := by rw [← hx]; exact h1
      exact_mod_cast h2
    have hle : Nat.floor ((1 : ℝ) / q) ≤ 1 := by
      have h2 : (Nat.floor ((1 : ℝ) / q) : ℝ) ≤ 1 := by rw [← hx]; exact hle1
      exact_mod_cast h2
    have hfl : Nat.floor ((1 : ℝ) / q) = 1 := by omega
    have hone : (1 : ℝ) / q = 1 := by rw [hx, hfl]; norm_num
    rw [div_eq_one_iff_eq hq0.ne'] at hone
    exact hone.symm
  subst hqeq
  obtain ⟨C₁, hC₁, hext⟩ := hExt (m + 2)
  obtain ⟨u₁, hu₁, hagree, hc₁, hnorm⟩ := hext u (hu (m + 2))
  have hmem2 : MemWkpOn 2 (m + 1) Set.univ u₁ :=
    si_one_dim_memWkp_two (K := m + 1) (by simpa using hu₁) hc₁
  have hfl2 : Nat.floor ((1 : ℝ) / 2) = 0 := by
    rw [Nat.floor_eq_zero]; norm_num
  have hni12 : sobolevIneq.IsNonInteger 1 (2 : ℝ) := by
    simp only [sobolevIneq.IsNonInteger, Nat.cast_one]
    rw [hfl2]; norm_num
  have hk12 : ((1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) * 2 := by
    push_cast
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hreg : sobolevIneq.regularityOrder 1 (m + 1) 2 = m := by
    rw [sobolevIneq.regularityOrder]
    simp only [Nat.cast_one]
    rw [hfl2]
    omega
  have hγ : sobolevIneq.gammaIndex 1 (2 : ℝ) = 1 / 2 := by
    rw [sobolevIneq.gammaIndex]
    simp only [Nat.cast_one]
    rw [hfl2]; norm_num
  obtain ⟨Cg, hCg, hglob⟩ :=
    si_gsob_gt_global (n := 1) (k := m + 1) (p := 2) (by norm_num) hk12 hni12
  obtain ⟨H, hcont, hder, hae, hsup, hhold⟩ := hglob u₁ hmem2 hc₁
  rw [hreg] at hcont hder hsup hhold
  rw [hγ] at hhold
  have hMemu₁ : MemLp u₁ (ENNReal.ofReal 1) volume := by
    obtain ⟨g, hg, hgm⟩ := hu₁ [] (by simp)
    rw [show g = u₁ from hg, Measure.restrict_univ] at hgm
    exact hgm
  have hMemu : MemLp u (ENNReal.ofReal 1) (volume.restrict U) := by
    obtain ⟨g, hg, hgm⟩ := hu 0 [] (by simp)
    rw [show g = u from hg] at hgm
    exact hgm
  refine ⟨H [], ?_, ?_⟩
  · have h1 : H [] =ᵐ[volume.restrict U] u₁ := ae_mono Measure.restrict_le_self hae
    have h2 : u₁ =ᵐ[volume.restrict U] u :=
      ae_eq_restrict_of_forall_mem hMemu₁.aestronglyMeasurable.restrict
        hMemu.aestronglyMeasurable (fun x hx => hagree x hx)
    exact h1.trans h2
  · refine ⟨?_, ?_⟩
    · exact si_contDiffOn_of_truncJet (m := m) hder hcont hUo
    · intro α hα
      rw [si_iterDeriv_eq_of_truncJet (m := m) hder hcont α hα]
      exact holderOn_uniformContinuousOnBddSucc (by norm_num : (0 : ℝ) < 1 / 2)
        ⟨Cg * (wkpENorm 2 (m + 1) Set.univ u₁ hmem2).toReal,
          mul_nonneg hCg ENNReal.toReal_nonneg, fun x _ y _ => hhold α hα x y⟩
/-- **`W^{∞,p}(U) = C^∞(Ū)`（作为集合）**（`theorem:ch05-Winfty光滑性` (2)）。

设 `U` 有界开、`∂U` 为 `C^1`（以 `∀ k, HasExtension` 携带），`1 ≤ p ≤ ∞`。
则 `W^{∞,p}(U)` 的每个等价类都有 `C^∞(Ū)` 的代表：

`u ∈ W^{∞,p}(U) ⟹ ∃ u*, u* = u a.e. 且 u* ∈ C^∞(Ū)`。

与 `sobolevIneq.memSobolevInftyOn_of_memCinftyClosure` 合起来即得
`W^{∞,p}(U) = C^∞(Ū)`。

**证明结构**（本轮落地）：先证逐阶引理
`∀ m, ∃ v, v =ᵐ[volume.restrict U] u ∧ MemCkClosure m U v`，再用
`si_memCinftyClosure_of_forall_memCkClosure` 把各阶代表元粘成单一 `u'`。逐阶引理
按 `p` 分情形：

* `p = ⊤`：**已证**（`si_exists_memCkClosure_of_top`）：延拓到紧支撑后，用
  `si_memLp_of_memLp_top_of_hasCompactSupport` 把 `⊤` 逐层降成有限 `q = n + 2`
  （**绕开** `MemWkpOn.mono_exponent` 的有限测度要求），再取 `k = m + 1` 调用整体版
  `si_gsob_gt_global`；`n = 0` 走退化分支；
* `n = 0`：**已证**（`si_memCinftyClosure_of_subsingleton`），空间退化、光滑性自动；
* `p` 有限、`n/p` 非整数：**已证**（`si_exists_memCkClosure_of_noninteger`），
  取 `k = m + 1 + ⌊n/p⌋` 后调用 `sobolevIneq.general_sobolev_gt`；
* `p` 有限、`n/p` 为整数、`2 ≤ n`：**已证**
  （`si_exists_memCkClosure_of_integer`），同上取 `k`，调用
  `sobolevIneq.general_sobolev_gt_integer`；
* `p` 有限、`n = 1`（此时 `n/p` 为整数 ⟺ `p = 1`）：**已证**
  （`si_exists_memCkClosure_of_one_dim`）——先用一维端点 `W^{1,1}(ℝ) ⊆ L^∞(ℝ)`
  （`si_one_dim_memLp_top`）把 `W^{m+2,1}(ℝ)` 升成 `W^{m+1,2}(ℝ)`
  （`si_one_dim_memWkp_two`），再调用 `si_gsob_gt_global`（`2 > 1 = n`）。

注意 `p > n`（有限 `p`）完全落在第三个情形内（此时 `0 < n/p < 1`，必非整数），
这正是本轮首先交付的分支。 -/
theorem sobolevIneq.exists_memCinftyClosure_of_memSobolevInfty {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U)
    (hExt : ∀ k : ℕ, sobolevIneq.HasExtension p k U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemSobolevInftyOn p U u) :
    ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
      u' =ᵐ[volume.restrict U] u ∧ sobolevIneq.MemCinftyClosure U u' := by
  classical
  have hstep : ∀ m : ℕ, ∃ v, v =ᵐ[volume.restrict U] u ∧ MemCkClosure m U v := by
    intro m
    by_cases hpt : p = ⊤
    · subst hpt
      exact si_exists_memCkClosure_of_top hUo hUb hExt hu m
    · rcases n with _ | n'
      · exact ⟨u, Filter.EventuallyEq.rfl, si_memCinftyClosure_of_subsingleton m⟩
      · set q : ℝ := p.toReal with hqdef
        have hq1 : 1 ≤ q := by
          have h := ENNReal.toReal_mono hpt hp
          simpa using h
        have hp_eq : p = ENNReal.ofReal q := (ENNReal.ofReal_toReal hpt).symm
        have hExt' : ∀ k : ℕ, sobolevIneq.HasExtension (ENNReal.ofReal q) k U := by
          intro k; rw [← hp_eq]; exact hExt k
        have hu' : MemSobolevInftyOn (ENNReal.ofReal q) U u := by rw [← hp_eq]; exact hu
        by_cases hni : sobolevIneq.IsNonInteger (n' + 1) q
        · exact si_exists_memCkClosure_of_noninteger hq1 hExt' hni hu' m
        · by_cases hn2 : 2 ≤ n' + 1
          · refine si_exists_memCkClosure_of_integer hq1 hn2 hUo hUb hExt' ?_ hu' m
            exact le_antisymm (not_lt.mp hni) (Nat.floor_le (by positivity))
          · obtain rfl : n' = 0 := by omega
            exact si_exists_memCkClosure_of_one_dim hq1 hni hUo hUb hExt' hu' m
  exact si_memCinftyClosure_of_forall_memCkClosure hUo hstep

/-! ## 声明清单与状态

### 定义（10 条，全部已实现；已迁至 `SobolevExp.lean`）

| 名称 | 含义 | LaTeX |
|---|---|---|
| `sobolevIneq.conjugateExponent` | `p* = np/(n-p)` | `definition:ch05-Sobolev共轭` |
| `sobolevIneq.generalExponent` | `q = np/(n-kp)`，`1/q = 1/p - k/n` | `theorem:ch05-一般Sobolev不等式` |
| `sobolevIneq.morreyExponent` | `γ = 1 - n/p` | `theorem:Morrey不等式` |
| `sobolevIneq.regularityOrder` | `k - [n/p] - 1` | `theorem:ch05-一般Sobolev不等式` |
| `sobolevIneq.gammaIndex` | `[n/p] + 1 - n/p` | 同上 |
| `sobolevIneq.IsNonInteger` | `n/p ∉ ℤ` | 同上 |
| `sobolevIneq.gradNorm` | `‖Du(x)‖` | 全节 |
| `sobolevIneq.weakGradENorm` | 弱梯度 `‖Du‖_{L^p(Ω)}` | 全节 |
| `sobolevIneq.HasExtension` | 扩张定理的结论（替代 `∂U` 为 `C^1`） | `theorem:ch05-扩张定理` |
| `sobolevIneq.MemCinftyClosure` | `C^∞(Ū)` | `theorem:ch05-Winfty光滑性` |

### 已证明

**本轮新增**：

| 名称 | 内容 |
|---|---|
| `sobolevIneq.gns` | GNS 不等式（**由 `gns.gns_shadow` 接线，`sorry` 消去**） |
| `sobolevIneq.w1p0_estimate` | `W^{1,p}_0` 估计（`sorry` 消去） |
| `sobolevIneq.w1p_estimate` | `W^{1,p}` 估计（`sorry` 消去，**本轮新证**：拓张 + 磨光 + GNS + Fatou） |
| `sobolevIneq.ae_eq_restrict_of_forall_mem` | `U` 上逐点相等 + a.e. 强可测 ⇒ `volume.restrict U` 上 a.e. 相等（**不需 `U` 可测**） |
| `sobolevIneq.tendsto_sum_fin'` | 有限个趋于 `0` 的 `ℝ≥0∞` 族之和趋于 `0`（任意滤子） |
| `sobolevIneq.wkpENorm_ge_choose` | `W^{k,p}` 任一弱导数代表的 `L^p` 半范数 `≤ wkpENorm` |
| `sobolevIneq.liminf_le_of_eventually_le` | 最终被常数界住的 `ℝ≥0∞` 序列的 `liminf` 估计 |
| `sobolevIneq.norm_fderiv_le_sum_iterDeriv` | `‖fderiv u x‖ ≤ Σ_i ‖∂_i u (x)‖`（常数 1） |
| `sobolevIneq.eLpNorm_gradNorm_le_sum_iterDeriv` | 其 `L^p` 形式 |
| `sobolevIneq.eLpNorm_eq_restrict_of_eq_zero_off` | 支撑在 `U` 内的函数：`volume` 与 `volume.restrict U` 上的 `L^p` 半范数相等 |
| `sobolevIneq.eLpNorm_le_of_tendsto_ae_of_eventually_le` | Fatou 型极限：a.e. 极限 + `L^p` 一致控制 |
| `sobolevIneq.tendsto_sum_fin` | 有限个趋于 `0` 的 `ℝ≥0∞` 序列之和趋于 `0` |

**Morrey 轮次新增**：

| 名称 | 内容 |
|---|---|
| `sobolevIneq.morrey` | **Morrey 不等式**（`theorem:Morrey不等式`）：由 `GNS.lean` 的 `gns.abs_sub_le_holderConst`（逐点振荡估计 `abs(u x - u y) ≤ C‖x-y‖^γ ‖Du‖_{L^p}`）与 `gns.supNorm_le`（`abs(u x) ≤ 2C(‖u‖_{L^p}+‖Du‖_{L^p})`）直接组合。**不需要 `u` 紧支撑、不需要极坐标**；`p > n` 只在 `∫₀¹ t^(-n/p)dt = p/(p-n)` 处进入 |

**`p = n` 轮次新增**：

| 名称 | 内容 |
|---|---|
| `sobolevIneq.eLpNorm_rpow_interp` | `L^p` 半范数的**对数凸插值**：`‖f‖_{L^q} ≤ ‖f‖_{L^a}^{1-θ}‖f‖_{L^b}^{θ}`（`1/q = (1-θ)/a + θ/b`），由 `ENNReal.lintegral_mul_norm_pow_le` 得到 |
| `sobolevIneq.gagliardo_step` | **Gagliardo 步骤**：`(‖u‖_{L^{Γn'}})^Γ ≤ Γ(‖u‖_{L^{(Γ-1)n'}})^{Γ-1}‖Du‖_{L^n}`（`Γ > 1`，`n' = n/(n-1)`） |
| `sobolevIneq.general_sobolev_lt` | **一般 Sobolev 不等式 (i) `k < n/p`**（`sorry` 消去，**本轮新证**） |
| `HasWeakDeriv.ae_eq_zero_of_eq_zero_on_open` | **弱导数局部性**：`u` 在开集 `O` 上 a.e. 为零 ⇒ 其弱导数在 `O` 上 a.e. 为零（磨光核 + 变分法基本引理） |
| `MemWkpOn.exists_compactSupport_jet` | **紧支撑弱导数代表族**：紧支撑 `u ∈ W^{k,p}(ℝⁿ)` 存在一族紧支撑的 `D^α u` 代表，且一阶半范数被 `(n+1)‖u‖_{W^{k,p}}` 控制 |
| `wkpENorm_one_le_of_forall` | `wkpENorm p 1 f ≤ (n+1)·W`（`f` 及其一阶弱导数都被 `W` 控制时） |
| `w1p_univ_estimate` | **`W^{1,p}(ℝⁿ)` 的 GNS（弱导数 + 紧支撑）**：`‖f‖_{L^{p*}} ≤ γn‖f‖_{W^{1,p}}` |
| `general_sobolev_lt_global` | 一般 Sobolev 不等式 (i) 的整体版本（`univ` 上、紧支撑），对 `k` 归纳 |
| `ofReal_mul_natCast_mul′` | `ofReal a * ((m : ℝ≥0∞) * X) = ofReal (a * m) * X`（常数拼接） |
| `sobolevIneq.sobolev_embedding_ln` | **`p = n` 情形的 Sobolev 嵌入**（`corollary:Sobolev嵌入Lqq大于n`，`sorry` 消去）：`‖u‖_{L^q} ≤ C(‖u‖_{L^n}+‖Du‖_{L^n})` 对一切 `q ≥ n` |

**`C^{0,γ}` 打包与 `k = 1` 轮次新增**：

| 名称 | 内容 |
|---|---|
| `holderOn_uniformContinuousOnBdd` | `γ > 0` 时 `HolderOn U γ u ⇒ UniformContinuousOnBdd U u`（即 `MemCkClosure 0` 的第二条要求）；`U` 有界性不需要 |
| `memCkClosure_zero_of_holderOn` | `HolderOn U γ u ⇒ MemCkClosure 0 U u`（`contDiffOn_zero` + 上一条） |
| `memCkGamma_zero_of_holderOn` | `HolderOn U γ u ⇒ MemCkGamma 0 γ U u`（经 `memCkGamma_zero_iff`）；把 Morrey 型 `HolderOn` 输出直接打包成 `C^{0,γ}(Ū)` |
| `sobolevIneq.general_sobolev_gt_one` | **一般 Sobolev 不等式 (ii) 的 `k = 1` 完整情形**：`p > n`、`n/p` 非整数时 `W^{1,p}(U) ⊆ C^{0,1-n/p}(Ū)`，含 `supNormOn`/`holderSeminorm` 两个界。**无 `sorry`**，由 `w1p_bounded_estimate` + 上述打包引理得到（`regularityOrder n 1 p = 0`、`gammaIndex n p = morreyExponent n p`）；用作一般 `k` 归纳的基例，并验证 `general_sobolev_gt` 的陈述形式可满足 |
| `HasWeakDerivMulti.jet_append_left` | **弱导数 jet 的拼接（左加，无需交换性）**：全 jet `G`（`∀ is, HasWeakDerivMulti u is (G is)`）满足 `HasWeakDerivMulti (G α) β (G (β ++ α))`。这是把 `MemWkpOn p k U u` 降成 `MemWkpOn p (J+1) U (G α)` 的关键砖块，也是绕开「弱导数 Clairaut 定理」（库中缺失）的办法 |

**此前已证**：`sobolevIneq.gnsConstant_nonneg`、`sobolevIneq.enorm_le_eLpNorm_top`、
`sobolevIneq.morrey_top`、`sobolevIneq.memSobolevInftyOn_of_bounded_iterDeriv`、
`sobolevIneq.UniformContinuousOnBdd.continuousOn`、
`sobolevIneq.exists_bound_of_uniformContinuousOnBdd`、
`sobolevIneq.memSobolevInftyOn_of_memCinftyClosure`。

**「弱导数 jet 的经典化」轮次新增**（本文件第六节，令结构性障碍 2、3 消解）：

| 名称 | 内容 |
|---|---|
| `holderOn_mono_exponent` | 有界集上 Hölder 指数单调：`0 < γ ≤ γ'`、`HolderOn U γ' f` ⟹ `HolderOn U γ f`（
  `general_sobolev_gt_integer` 的归约所需） |
| `lineIntegral_sub_eq_integral_of_hasWeakDeriv'` | **线段公式逐点化**：`u`、`g` 连续且 `HasWeakDeriv u g i` 时，`u (sliceAt i x b) - u (sliceAt i x a) = ∫ t in a..b, g` 对**一切** `x` 成立（由 a.e. 形式 + 两侧连续性 + `Measure.eqOn_open_of_ae_eq`） |
| `hasDerivAt_sliceAt_of_hasWeakDeriv` | **方向导数 = 弱导数**：`HasDerivAt (fun s => u (sliceAt i x s)) (g x) (x i)` |
| `abs_coord_le_norm_si` | 坐标绝对值被欧氏范数控制：`|v j| ≤ ‖v‖` |
| `axisVec`、`norm_axisVec`、`axisVec_apply` | 坐标轴单位向量 `axisVec k hk` 及其范数为 1、坐标展开 |
| `stairPt`、`stairPt_apply`、`stairPt_zero`、`stairPt_of_le`、`stairPt_coord_self`、`stairPt_succ`、`stairPt_diff_succ` | **阶梯路径**：从 `x` 出发逐个坐标换成 `y` 的坐标；相邻两点由一次 `sliceAt` 连接 |
| `stairPt_sub_norm_le` | 阶梯点离起点不超过 `k·‖y-x‖` |
| `stairPt_telescope` | 望远镜求和：`u y - u x = ∑ k ∈ range n, (u (stairPt x y (k+1)) - u (stairPt x y k))` |
| `abs_sub_le_abs_sub_of_mem_uIcc` | `t ∈ uIcc a b ⇒ |t - a| ≤ |b - a|` |
| `hasFDerivAt_of_hasWeakDeriv_continuous` | **核心砖（弱 → 强）**：`u` 及其全部坐标方向弱导数连续 ⟹ `u` 逐点 Fréchet 可微，且 `fderiv u x = ∑ i, g i x • dualBasis n i`（ε-δ 估计经阶梯路径） |
| `iterDeriv_eq_of_weakDerivJet` | **弱导数 jet = 经典迭代导数**：`H` 各层连续且互为弱导数 ⟹ `iterDeriv (H []) α = H α` 对一切 `α` |
| `contDiffOn_of_weakDerivJet` | **组装**：同上假设下 `H []` 在开集上 `C^m`（对余维数分级归纳，`contDiffOn_succ_iff_fderiv_of_isOpen`） |
`supNormOn_le_of_bound` | 逐点界 `|f x| ≤ C`（`x ∈ U`）⟹ `supNormOn U f ≤ ofReal C` |
`holderSeminorm_le_of_bound` | 以常数 `C` 满足 `γ`-Hölder 条件 ⟹ `holderSeminorm U γ f ≤ ofReal C`（`general_sobolev_gt` 的范数记账所需） |

**「一般 Sobolev 不等式 (ii)」轮次新增（第七节，`general_sobolev_gt` 消去 `sorry`）**：

| 名称 | 内容 |
|---|---|
| `si_morrey_global` | **Morrey 的整体连续代表元版**：`q > n`、`f ∈ W^{1,q}(ℝⁿ)` 时存在**处处连续**的 `f̃ =ᵐ f`，且 `|f̃ x| ≤ C‖f‖.toReal`、`|f̃ x - f̃ y| ≤ C‖f‖.toReal ‖x-y‖^γ`（常数显式） |
| `si_one_step` | **一阶降指数**：`q < n`、`f` 紧支撑、`f ∈ W^{L,q}(ℝⁿ)` ⟹ `f ∈ W^{L-1,q*}(ℝⁿ)`，`q* = nq/(n-q)`，且 `wkpENorm ≤ C·wkpENorm` |
| `si_descent_chain` | **降指数常数链**：从 `W^{J+1,p}` 迭代 `J` 次到 `W^{1,Q_J}`（`n/Q_J = n/p - J`），常数逐级相乘 |
| `si_wkpENorm_le_card_mul` | `wkpENorm` 关于阶数单调（常数 `card`） |
| `si_const_absorb`、`si_ofReal_mul_card_mul_card` | `ℝ≥0∞` 的常数拼接恒等式 |
| `si_jet_append_left` | 截断弱导数 jet 的左拼接（`HasWeakDerivMulti.jet_append_left` 的长度受限版） |
| `si_jet_wkp_bound` | 从全 jet 得到 `G α ∈ W^{k-|α|,p}(ℝⁿ)` 与半范数界 |
| `si_transport_wkp` | `MemWkpOn`/`wkpENorm` 的阶数指标搬运 |
| `si_iterDeriv_eq_of_truncJet` | 截断 jet 的经典迭代导数等式（`iterDeriv_eq_of_weakDerivJet` 的截断版） |
| `si_contDiffOn_of_truncJet` | 截断 jet 组装 `C^m` 函数（`contDiffOn_of_weakDerivJet` 的截断版） |
| `si_gsob_gt_global` | **一般 Sobolev 不等式 (ii) 的整体版本**（`univ`、紧支撑、`n/p` 非整数）：给出连续导数族 `H`、`H [] =ᵐ f`、一致范数与 `γ`-Hölder 半范数的 `C‖f‖_{W^{k,p}}` 界 |
| `sobolevIneq.general_sobolev_gt` | **一般 Sobolev 不等式 (ii)**（`sorry` 消去，**本轮新证**）：由 `si_gsob_gt_global` + `si_iterDeriv_eq_of_truncJet` + `si_contDiffOn_of_truncJet` 组装，经 `HasExtension` 回到 `U` |

### 全部证明完成（0 条 `sorry`）

本节之后，本文件**不再有 `sorry`**。最后两条的处理（第三轮）：

| 定理 | 处理方式 |
|---|---|
| `sobolevIneq.contDiffOn_of_memSobolevInfty` | **已证**。不需要 `HasExtension`：`ContDiffOn` 的局部性把问题化到球 `B = ball x₀ (r/4) ⊆ U`；用 `ContDiffBump` 剪切 `ζ`（`tsupport ⊆ U`、`≡ 1` 于 `B`）把 `ζu` 变成 `ℝⁿ` 上的紧支撑 `W^{∞,p}` 元素（`si_memSobolevInftyOn_univ_mul_cutoff`，用弱 Leibniz `hasWeakDerivMulti_leib` + `ms_memLp_leib`）；整体 Sobolev 嵌入（`si_exists_global_Cm_of_regular` / `si_exists_global_Cm_of_one_dim`）给出连续 jet `H`；`H []` 与 `u` 在 `B` 上连续且 a.e. 相等，故逐点相等（`Measure.eqOn_open_of_ae_eq`），得 `ContDiffOn ℝ m u B`；`m` 任意。 |
| `si_exists_memCkClosure_of_one_dim` | **已证**。补齐一维端点 `W^{1,1}(ℝ) ⊆ L^∞(ℝ)`：一维时 `sliceAt 0 x t = t • e₀` 与基点无关，故 `lineIntegral_contDiff_abs_le_lintegral` 的点值估计对一切 `x` 一致成立；对磨光列 `f^ε` 用 `D f^ε = (Df)^ε` 与 `‖(Df)^ε‖_{L¹} ≤ ‖Df‖_{L¹}` 得一致界，沿 `mollify_ae_tendsto` 的 a.e. 收敛取极限。随后 `W^{K+1,1} → W^{K,2}`（`si_one_dim_memWkp_two`）把指数抬到 `2 > n = 1`，交给 `si_gsob_gt_global`。 |

### 已证（整数情形，`n/p ∈ ℤ`，第八节）

| 名称 | 内容 |
|---|---|
| `si_transport_both` | `wkpENorm` 沿指数与阶数**同时**替换（二者都用等式给出，按 `subst` 实现，避开依赖重写） |
| `si_eLpNorm_le_wkp` | 任一弱导数代表的 `L^p` 半范数 `≤ wkpENorm`（按弱导数 a.e. 唯一性 + `wkpENorm_ge_choose`） |
| `si_limiting_ln` | **临界嵌入 `W^{1,n}(ℝⁿ) ⊆ L^q`**（`q ≥ n`，紧支撑）：`sobolev_embedding_ln`（光滑紧支撑版）+ 磨光 + `eLpNorm_le_of_tendsto_ae_of_eventually_le`（Fatou） |
| `si_one_step_lim` | **临界指数的一阶提升**：`W^{2,n}(ℝⁿ) → W^{1,Q}(ℝⁿ)`（`Q > n`，紧支撑），逐层用 `si_limiting_ln` |
| `si_descent_int` | **整数情形降指数链**：`n/p = J ∈ ℕ`、`J ≥ 1` 时从 `W^{J+1,p}(ℝⁿ)` 做 `J-1` 次 GNS 得 `W^{2,n}(ℝⁿ)`，常数逐级相乘（`si_descent_chain` 只覆盖 `floor(n/p) < n/p`，故此处单独归纳） |
| `si_gsob_int_global` | **整数情形 (ii) 的整体版本**：紧支撑 `f ∈ W^{k,p}(ℝⁿ)`（`n/p = J`、`k ≥ J+1`）给出截断 jet `H`、`H [] =ᵐ f`、各层连续、`sup` 与 `γ`-Hölder 半范数都被 `C‖f‖_{W^{k,p}}` 控制，`γ ∈ (0,1)` 任意 |
| `sobolevIneq.general_sobolev_gt_integer` | **一般 Sobolev 不等式 (ii) 的整数情形**（`sorry` 消去，**本轮新证**）：`si_gsob_int_global` + `si_iterDeriv_eq_of_truncJet` + `si_contDiffOn_of_truncJet` + `HasExtension` 回到 `U`。**陈述已按 LaTeX 补回 `IsOpen U`、`Bornology.IsBounded U`**，并（因 `n = 1` 端点缺一维嵌入而）附加 `2 ≤ n`，两处均在 docstring 中标注 |

### 本轮改动小结

0. **`general_sobolev_lt` 消去 `sorry`**（见上）：新增 7 条砖块（弱导数局部性、
   紧支撑弱导数代表族、`wkpENorm` 的一阶估计、`W^{1,p}(ℝⁿ)` 的 GNS、
   整体归纳版本、常数拼接引理 `ofReal_mul_natCast_mul'`），并补
   `open scoped Convolution`（磨光核的卷积记号）。
1. **重构**：把定义与算术层（`conjugateExponent`、`generalExponent`、
   `morreyExponent`、`regularityOrder`、`gammaIndex`、`IsNonInteger`、`gradNorm`、
   `weakGradENorm`、`HasExtension`、`MemCinftyClosure` 及其**全部已证算术引理**）
   逐字迁至新文件 `SobolevExp.lean`。依赖图由环
   `SobolevInequality → GNS → SobolevInequality` 变为
   `SobolevExp → GNS → SobolevInequality`。
2. **接线**：`sobolevIneq.gns` 的证明项改为 `gns.gns_shadow hp hpn`。
3. **新证**：`sobolevIneq.w1p0_estimate`、`sobolevIneq.w1p_estimate`。
4. 新增 6 条通用引理（见上表），并补 `import MultiUniqueness`
   （弱导数 a.e. 唯一性，用于把逼近序列的弱导数与 `wkpENorm` 中
   `Classical.choose` 选出的代表对齐）。
5. **新引入依赖**：为了 `w1p_estimate` 的摩光通道，本文件现在 `import`
   `Approximation.lean`（其中 `approx_iterDeriv_mollify`、`approxLocal` 为已证引理）。
   依赖图仍无环：`Approximation.lean` 不 import `GNS.lean` 与本文件。

**Morrey 轮次**：`GNS.lean` 中补齐 Morrey 的全部技术砖块（`gns.ballConst`、
`gns.volume_ball_eq`、`gns.map_smul_translate_ball`、`gns.lintegral_ball_change`、
`gns.segment_integral`、`gns.lintegral_rpow_Ioc`、
`gns.lintegral_le_eLpNorm_mul_rpow_volume`、`gns.ball_integral_estimate`、
`gns.abs_sub_le_holderConst`、`gns.supNorm_le`）并证明
`gns.morrey_testFunction`（0 个 `sorry`）；本文件据此消去 `sobolevIneq.morrey`
的 `sorry`。
6. 新增 3 条通用引理：`ae_eq_restrict_of_forall_mem`、`tendsto_sum_fin'`、
   `wkpENorm_ge_choose`（见上表）。

### 「一般 Sobolev (ii)」轮次改动小结（第七节）

7. **`sobolevIneq.general_sobolev_gt` 消去 `sorry`**。新增 11 条砖块，分三块：
   * **连续代表元（Morrey）**：`si_morrey_global`——把 `w1p_bounded_estimate` 的
     构造（磨光序列 + `limsup` 代表 + 逐点 Hölder/有界估计）从「`HasExtension` 之后的
     整体函数」抽象出来，得到**不需要任何延拓假设**的版本：`f ∈ W^{1,q}(ℝⁿ)`、`q > n`
     就有**处处连续**的 `f̃ =ᵐ f`，且两个半范数都被 `C‖f‖_{W^{1,q}}` 控制。
     关键点是 `limsup` 代表满足对**一切** `x, y` 的 Hölder 估计，故连续性直接可得。
   * **降指数常数链**：`si_one_step`（`q < n` 时 `W^{L,q} → W^{L-1,q*}`，
     GNS 作用于 `exists_compactSupport_jet` 给出的紧支撑代表 + `wkpENorm_one_le_of_forall`）
     与 `si_descent_chain`（迭代 `J` 次，指数按共轭更新，常数逐步相乘；
     `si_wkpENorm_le_card_mul`、`si_const_absorb`、`si_ofReal_mul_card_mul_card` 负责记账）。
   * **组装**：`si_jet_wkp_bound`、`si_jet_append_left`（截断 jet 的左拼接，绕开弱导数
     Clairaut）、`si_transport_wkp`，以及 `iterDeriv_eq_of_weakDerivJet` /
     `contDiffOn_of_weakDerivJet` 的**截断版** `si_iterDeriv_eq_of_truncJet` /
     `si_contDiffOn_of_truncJet`（因为结论只需 `|α| ≤ m` 的 jet，不必构造全 jet）。
     整体版本 `si_gsob_gt_global` 用「按 `α` 逐个取 Morrey 代表、常数取
     `∑_{α ∈ listsUpTo k} K_{|α|}` 以保证与 `α` 无关」的办法给出统一常数。
8. 本轮之后余 **2** 条 `sorry`（`contDiffOn_of_memSobolevInfty`、
   `exists_memCinftyClosure_of_memSobolevInfty`），精确阻塞点见上一节表格。

### 「整数情形」轮次改动小结（第八节）

9. **`sobolevIneq.general_sobolev_gt_integer` 消去 `sorry`**，并**修正陈述**：
   * `TODO(statement fixed)`：补回 LaTeX `theorem:ch05-一般Sobolev不等式` 原文的
     「`U` 为 `ℝⁿ` 的有界开子集」——即新增 `(hUo : IsOpen U)`
     `(hUb : Bornology.IsBounded U)`。原 Lean 陈述漏抄了这两条。
   * `TODO(statement)`：另加 `(hn : 2 ≤ n)`。原因：`n = 1` 迫使 `p = 1`、`J = 1`，
     其临界端点等价于 `W^{k,1}(ℝ) ⊆ C^{k-2,γ}`，需要一维的 `W^{1,1}(ℝ) ⊆ L^∞`，
     本库未形式化（`sobolev_embedding_ln` 也只对 `2 ≤ n` 成立）；`n = 0` 为退化情形。
   * 证明完全按 LaTeX 原文第 3 步：`J-1` 次 GNS 降指数到 `W^{2,n}(ℝⁿ)`，
     再用 `W^{1,n} ⊆ L^Q`（`Q = n/(1-γ)`）与 Morrey（指数恰为 `γ`，**不需要**
     再降 Hölder 指数）。整条链的常数只依赖 `n, p, J, γ` 与扩张常数，与 `u` 无关；
     `U` 的有界性并未真正用到（被 `HasExtension` 的紧支撑延拓吸收）——保留
     `hUo`、`hUb` 只为与原文假设一致（故是**未使用假设**，会有 unused 警告）。
   * 新增 7 条砖块（见上表）。注意：早先设想的「把指数降到 `p̃` 后在 `U` 上降指数」
     路线需要指数 `p̃` 的延拓定理，而 `HasExtension` 只对给定指数 `p` 成立；
     Evans 原文实际走的是「延拓 + 在 `ℝⁿ` 上降指数到 `n` + 临界嵌入」，不需要换指数延拓。

### 交接给后续工作的关键事实

* **`U` 不需要可测**。`HasExtension` 不提供 `MeasurableSet U`，故
  `eLpNorm u p (volume.restrict U) = eLpNorm u' p (volume.restrict U)`（`u = u'` 仅在 `U` 上）
  看似需要 `U` 可测。本文件的 `ae_eq_restrict_of_forall_mem` 解决了它：
  `AEStronglyMeasurable.nullMeasurableSet_eq_fun` 给出
  `NullMeasurableSet {x | u x ≠ u' x} (volume.restrict U)`，再用
  `MeasureTheory.Measure.restrict_apply₀` 与 `{u ≠ u'} ∩ U = ∅`。
  因此 `w1p_bounded_estimate`、`morrey_local`、`general_sobolev_*` 的陈述**不需要**
  新增 `MeasurableSet U` 假设。
* **`morrey` 不需要极坐标**（见该定理 docstring），且**不需要 `u` 紧支撑**：
  砖块 `gns.abs_sub_le_holderConst` / `gns.supNorm_le` 对任意 `ContDiff ℝ 1` 函数成立。
* **`L^p` 对数凸插值现已可用**：`sobolevIneq.eLpNorm_rpow_interp`
  （`‖f‖_{L^q} ≤ ‖f‖_{L^a}^{1-θ}‖f‖_{L^b}^{θ}`，`1/q = (1-θ)/a + θ/b`）。
  它是 `general_sobolev_lt` 归纳中「把 `L^{P(m+1)}` 界降为 `L^{P(m)}` 成员性」的关键，
  也是 `sobolev_embedding_ln` 的 `[n, n+N']` 区间所用。
* **`morrey` 的 `hD` 假设不可去**：`HolderOn` 需要有限常数，而 `‖Du‖_{L^p} = ⊤` 时
  结论为假（见该定理 `TODO(statement fixed)` 的反例）。
* **`sobolev_embedding_ln` 不需要 Moser 迭代**（见该定理 docstring）。
* **`general_sobolev_lt` 不需要「换指数归纳」**：Evans 的证明要在 `p*` 下用归纳假设，
  而 `HasExtension` 是按指数固定的、无法换指数。本文件改为先在 `univ` 上对 `k` 归纳
  （紧支撑情形），归纳步用 `w1p_univ_estimate` 作用于**每个** `|α| ≤ k` 的弱导数代表，
  得到 `u ∈ W^{k,p*}(ℝⁿ)`，再对 `(k, p*)` 用归纳假设。这样**绕开了**
  「第 `m+1` 层需要 `L^{P m}` 成员性」的陷阱（`eLpNorm_rpow_interp` 插值不再必要）。
* **`HasExtension` 是关于整个区域的（对一切 `u ∈ W^{k,p}(U)` 量化）**，故
  `HasExtension p k univ` 是**假**命题（`W^{k,p}(ℝⁿ)` 含非紧支撑函数）；
  在 `univ` 上必须改用「紧支撑 + 弱导数版 GNS」，即 `w1p_univ_estimate`。
* 剩余的真正技术重点是 `ENNReal.rpow` 的指数代数（侧条件 `≠ 0`、`≠ ⊤`）
  与极限/测度估计的装配。

### 「`W^{∞,p}` 光滑性」第二轮改动小结（第九节）

10. **`sobolevIneq.exists_memCinftyClosure_of_memSobolevInfty` 的证明已落地**：
    5 个分支中的 3 个当时已证（`n = 0`；`p` 有限且 `n/p` 非整数；`p` 有限且 `n/p` 为
    整数且 `2 ≤ n`），余 2 个分支当时归约到带 `TODO(proof)` 的子引理（**均已在第三轮证完**，
    见第十节）。
    本轮新增 6 条顶层引理：
    * `si_memCinftyClosure_of_forall_memCkClosure`——**粘合**：逐阶 `C^m(Ū)` 代表元
      ⇒ 单一 `C^∞(Ū)` 代表元。用 `MeasureTheory.Measure.eqOn_open_of_ae_eq`
      （连续 + a.e. 相等 ⇒ 在开集上逐点相等）把 `MemCkClosure m` 从 `v m` 转到
      `v 0`，`iterDeriv` 的转移用 `ms_iterDeriv_congr` + `uniformContinuousOnBdd_congr`；
    * `si_memCinftyClosure_of_subsingleton`——`n = 0`：空间退化，`u` 在 `U` 上为常函数，
      `ContDiffOn` 由 `contDiffOn_const` + `ContDiffOn.congr` 得，`MultiIndex 0` 只有 `[]`；
    * `si_exists_memCkClosure_of_noninteger`——`p` 有限、`n/p` 非整数：
      取 `k = m + 1 + ⌊n/p⌋`，则 `regularityOrder n k p = m` 且 `n < k p`，
      直接调用 `sobolevIneq.general_sobolev_gt`；
    * `si_exists_memCkClosure_of_integer`——`p` 有限、`n/p` 为整数、`2 ≤ n`：同一个 `k`，
      改调 `sobolevIneq.general_sobolev_gt_integer`（`γ = \frac{1}{2}`）；
    * `si_memLp_of_memLp_top_of_hasCompactSupport` + `si_exists_memCkClosure_of_top`——
      `p = ⊤`：紧支撑 + `L^∞` ⇒ `L^q`（换到 `volume.restrict (tsupport f)` 上用有限测度），
      于是可把 `⊤` 逐层降成 `q = n + 2`、`k = m + 1` 后调用 `si_gsob_gt_global`；
    * `si_exists_memCkClosure_of_one_dim`——`n = 1`、`p = 1`（当轮为 `sorry`，
      第三轮已证完，见第十节）。
11. **关键观察（推翻了上一轮的判断）**：`p ≤ n` 时**不需要**「先抬指数、再延拓」。
    `general_sobolev_gt` / `general_sobolev_gt_integer` 的假设只有 `n < k·p`
    （加上 `n/p` 是否整数），而 `HasExtension` 对**一切** `k` 成立、指数固定为 `p`；
    取 `k = m + 1 + ⌊n/p⌋` 即得 `regularityOrder n k p = m`。于是整条
    `W^{∞,p} → C^∞(Ū)` 只需逐阶调用**同一个**定理（`p` 固定、`k` 放大），
    不必换指数、不必做「降指数链」、也不必对 `U` 另造延拓算子——这是上一轮
    docstring 中「`p ≤ n` 需先抬指数」判断的更正。
12. 因此 `p > n`（有限 `p`，上一轮判定「完全可行」的分支）被「`n/p` 非整数」情形
    完全覆盖（此时 `0 < n/p < 1` 必非整数），并且顺带覆盖了**全部**有限 `p`
    （除 `n = 1` 且 `p = 1`）。
13. **`p = ⊤` 分支也已证**（`si_exists_memCkClosure_of_top`）。要点是：上一轮判断
    「`MemWkpOn.mono_exponent` 在 `univ` 上不可用（无限测度）」是对的，但
    `MemWkpOn.exists_compactSupport_jet` 给出的每个弱导数代表都**紧支撑**，
    于是改用 `si_memLp_of_memLp_top_of_hasCompactSupport`（换到
    `volume.restrict (tsupport f)` 这个有限测度上用 `MemLp.mono_exponent`，
    再用 `eLpNorm_restrict_eq_of_support_subset` 换回 `volume`）即可逐层降指数；
    取 `q = n + 2`（`n/q ∈ (0,1)` 非整数、`⌊n/q⌋ = 0`）、`k = m + 1` 后
    `si_gsob_gt_global` 直接可用（它不需要 `HasExtension`），
    `regularityOrder n k q = m` 恰为所需阶数。**`sobolevIneq.morrey_top` 不需要动**
    （它要求 `u` 已 `ContDiff ℝ ⊤`，无法用于弱导数）。当轮结束时本文件余 2 条
    `sorry`（`contDiffOn_of_memSobolevInfty` 与 `si_exists_memCkClosure_of_one_dim`）；
    这两条均已在**第三轮**消去，见文末第十节。

### 「`W^{∞,p}` 光滑性」第三轮改动小结（第十节）

14. **`sobolevIneq.contDiffOn_of_memSobolevInfty` 消去 `sorry`**（**不需要**
    `HasExtension`）。新增 9 条顶层砖块：
    * `si_memSobolevInftyOn_univ_mul_cutoff`——剪切保持 `W^{∞,p}(ℝⁿ)` 成员性
      （`msV` jet + `hasWeakDerivMulti_leib` + `ms_memLp_leib`）；
    * `si_exists_global_Cm_of_regular`——整体 `C^m` 代表元（`p = ⊤` 降指数、
      `n/p` 非整数、`n/p` 整数且 `2 ≤ n` 三个子分支）；
    * `si_exists_global_Cm_of_one_dim`——同上，`n = 1`、`p = 1` 端点；
    * `si_one_dim_abs_le_lintegral`、`si_one_dim_memLp_top`、`si_one_dim_memWkp_two`
      ——一维端点 `W^{1,1}(ℝ) ⊆ L^∞(ℝ)` 及其升指数版本；
    * `si_fin_one_eq_smul`、`si_memLp_two_of_ae_bound`、
      `si_memLp_two_of_memLp_one_of_memLp_top`——一维换元与 `L¹ ∩ L^∞ ⊆ L²`。
15. **`si_exists_memCkClosure_of_one_dim` 消去 `sorry`**：把 `hExt (m+2)` 给出的
    紧支撑延拓经 `si_one_dim_memWkp_two` 升到 `W^{m+1,2}(ℝ)`，再交给
    `si_gsob_gt_global`；`MemCkClosure m U (H [])` 的 Hölder 半范数由 `si_gsob_gt_global`
    的 `γ = \frac{1}{2}` 估计经 `holderOn_uniformContinuousOnBddSucc` 打包。
16. `sobolevIneq.general_sobolev_gt_integer` 的 `2 ≤ n` 假设**保留**（其原证明用的是
    `si_gsob_int_global`，本轮未改写它；陈述本身对 `n = 1` 也成立）。
17. 至此 `SobolevInequality.lean` **0 条 `sorry`**，`lake build
    MathNote.PDE.Chapter5` 通过。
-/


end LeanProject.PDE
