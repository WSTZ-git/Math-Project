import MathNote.PDE.Ch05.S00_Carrier
import MathNote.PDE.Inequalities.SobolevInequality
import MathNote.PDE.AdditionalTopics.AdditionalTopics

/-!
# 第 5 章 §6 Sobolev 不等式

对应 LaTeX：`LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/Chapter-05/section-06.tex`。

本文件承载共轭指数、GNS 不等式、Morrey 不等式、`W^{1,p}_0` 估计、可微性定义与
Rademacher 定理；其余环境（`W^{1,p}` 估计与有界估计、Sobolev 嵌入、一般 Sobolev 不等式、
Morrey 局部估计、`p = ∞` 与 `W^{∞,p}` 光滑性等）在 `S06b`–`S06m` 与 `S04aa`。
逐环境的笔记 label ↔ Lean 声明对照（含行号与六条标准判定）以 `Ch05/ENV_AUDIT.md` §6（v4）
为权威来源，本文件不再手抄行号与状态。

## 依赖关系

`theorem:ch05-W1p估计`、`theorem:ch05-W1p有界估计`（`n < p < ∞` 部分）、
`corollary:Sobolev嵌入Lqq大于n`（`n ≥ 2` 的主嵌入）在 `S06b_SobolevEmbedding.lean`，
建在定量扩张定理（`S04e_ExtTheorem.extension_exists_norm`）之上。

## 笔记问题备忘

见文件末尾。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、Sobolev 共轭指数（`definition:ch05-Sobolev共轭`，LaTeX 66–75 行） -/

/-- **Sobolev 共轭**（`definition:ch05-Sobolev共轭`）：`1 ≤ p < n` 时 `p* := np/(n-p)`。 -/
noncomputable def s06SobolevConjugate (n : ℕ) (p : ℝ) : ℝ :=
  (n : ℝ) * p / ((n : ℝ) - p)

/-- 与库内 `sobolevIneq.conjugateExponent` 是同一函数（定义展开即得）。 -/
theorem s06SobolevConjugate_eq (n : ℕ) (p : ℝ) :
    s06SobolevConjugate n p = sobolevIneq.conjugateExponent n p := rfl

/-- **`1/p* = 1/p - 1/n`**（`definition:ch05-Sobolev共轭` 第二式，LaTeX 73 行）。

证明：`1/(np/(n-p)) = (n-p)/(np) = 1/p - 1/n`，交叉相乘即得。 -/
theorem s06SobolevConjugate_one_div {p : ℝ} (hp : 0 < p) (hpn : p < n) :
    1 / s06SobolevConjugate n p = 1 / p - 1 / (n : ℝ) := by
  have hn : (0 : ℝ) < n := lt_trans hp hpn
  have hne : (n : ℝ) - p ≠ 0 := (sub_pos.mpr hpn).ne'
  have hnp : (n : ℝ) * p ≠ 0 := (mul_pos hn hp).ne'
  rw [s06SobolevConjugate]
  field_simp

/-- **`p* > p`**（`definition:ch05-Sobolev共轭` 第二式后半，LaTeX 73 行）。

证明：`p* - p = np/(n-p) - p = p²/(n-p) > 0`。 -/
theorem s06SobolevConjugate_gt_self {p : ℝ} (hp : 0 < p) (hpn : p < n) :
    p < s06SobolevConjugate n p := by
  have hn : (0 : ℝ) < n := lt_trans hp hpn
  rw [s06SobolevConjugate, lt_div_iff₀ (sub_pos.mpr hpn)]
  nlinarith [hp, hn]

/-! ## 二、Gagliardo–Nirenberg–Sobolev 不等式

（`theorem:Gagliardo--Nirenberg--Sobolev不等式`，LaTeX 80–164 行）

笔记的证明分两步：

* **Step 1**（LaTeX 92–141 行，`p = 1`）：由微积分基本定理
  `|u(x)| ≤ ∫ |Du(x_1,…,y_i,…,x_n)| dy_i`，对 `i = 1,…,n` 连乘并用
  `n` 次广义 Hölder + Fubini，得 `∫|u|^{n/(n-1)} ≤ (∫|Du|)^{n/(n-1)}`，常数 `1`；
* **Step 2**（LaTeX 143–163 行，`1 < p < n`）：把 Step 1 用于
  `v = |u|^γ`，`γ = p(n-1)/(n-p)`，用链式法则与 Hölder 得
  `‖u‖_{L^{p*}}^γ ≤ γ‖u‖_{L^{p*}}^{γ-1}‖Du‖_{L^p}`，约去 `‖u‖^{γ-1}` 即得
  `‖u‖_{L^{p*}} ≤ γ‖Du‖_{L^p}`。

`Step 1` 的完整形式化是 `gns.gagliardo_eLpNorm`（`Inequalities/GNS.lean`，常数 1），
其证明正是上述「沿线积分 + 网格线引理」。本文件把该结论接到笔记的 `C^1_c` 载体上：
笔记只要求 `u ∈ C^1_c(ℝⁿ)`，故下面陈述的假设是 `ContDiff ℝ 1 u` 与 `HasCompactSupport u`。 -/

/-- **Gagliardo–Nirenberg–Sobolev 不等式**
（`theorem:Gagliardo--Nirenberg--Sobolev不等式`，`align:ch05-GNS`，LaTeX 80–86 行）。

设 `n ≥ 2`、`1 ≤ p < n`、`u ∈ C_c^1(ℝⁿ)`。则
`‖u‖_{L^{p*}(ℝⁿ)} ≤ (p(n-1)/(n-p)) ‖Du‖_{L^{p}(ℝⁿ)}`，`p* = np/(n-p)`。 -/
theorem s06_gns {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n) :
    ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      eLpNorm u (ENNReal.ofReal (s06SobolevConjugate n p)) volume ≤
        ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
          eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal p) volume := by
  intro u hu hc
  rw [s06SobolevConjugate]
  rw [show sobolevIneq.gradNorm u = (fun x => ‖fderiv ℝ u x‖) from rfl]
  have hN1 : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt hp hpn
  have hN0 : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hN1
  have hn2 : 2 ≤ n := by
    have h2 : 1 < n := by exact_mod_cast hN1
    omega
  rcases eq_or_lt_of_le hp with hp1 | hp1
  · -- ── Step 1（LaTeX 92–141 行）：`p = 1` 情形，常数退化为 `1`
    rw [← hp1]
    have hconst : (1 : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) - 1) = 1 := by
      have h : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [mul_one, hconst, ENNReal.ofReal_one, one_mul]
    exact gns.gagliardo_eLpNorm hu hc hn2
  · -- ── Step 2（LaTeX 143–163 行）：`1 < p`，对 `v = |u|^γ` 用 `p = 1` 的估计
    have hp0 : (0 : ℝ) < p := lt_trans zero_lt_one hp1
    have hnp : (0 : ℝ) < (n : ℝ) - p := sub_pos.mpr hpn
    have hNp' : (n : ℝ) - 1 ≠ 0 := by linarith
    have hpn' : p - 1 ≠ 0 := by linarith
    have hN0' : (n : ℝ) ≠ 0 := hN0.ne'
    have hNp : (n : ℝ) - p ≠ 0 := hnp.ne'
    -- `γ = p(n-1)/(n-p)` 作为 `ℝ≥0`，`v = |u|^γ`
    set Γ : NNReal := ⟨p * ((n : ℝ) - 1) / ((n : ℝ) - p), by positivity⟩ with hΓ
    have hΓcoe : (Γ : ℝ) = p * ((n : ℝ) - 1) / ((n : ℝ) - p) := rfl
    have hΓpos : (0 : ℝ) < (Γ : ℝ) := by rw [hΓcoe]; positivity
    have h1Γ : 1 < (Γ : ℝ) := by
      rw [hΓcoe, one_lt_div hnp]
      nlinarith
    set v : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ‖u x‖ ^ (Γ : ℝ) with hv
    have hv_cont : ContDiff ℝ 1 v := hu.norm_rpow h1Γ
    have hv_supp : HasCompactSupport v := hc.norm.rpow_const hΓpos.ne'
    -- 指数别名
    set N' : ℝ := (n : ℝ) / ((n : ℝ) - 1) with hN'def
    set pStar : ℝ := (n : ℝ) * p / ((n : ℝ) - p) with hpStardef
    set q : ℝ := p / (p - 1) with hqdef
    have hpStar_pos : 0 < pStar := by rw [hpStardef]; positivity
    have hN'pos : 0 < N' := by rw [hN'def]; positivity
    have hq_eq : q = Real.conjExponent p := rfl
    have hqpos : 0 < q := by rw [hqdef]; positivity
    -- 三个指数恒等式
    have hγN : (Γ : ℝ) * N' = pStar := by
      rw [hΓcoe, hN'def, hpStardef]
      field_simp
    have h3γ : ((Γ : ℝ) - 1) * q = pStar := by
      rw [hΓcoe, hqdef, hpStardef]
      field_simp
      ring
    have h2q : 1 / N' - 1 / q = 1 / pStar := by
      rw [hN'def, hqdef, hpStardef]
      field_simp
      ring
    -- 核心 `lintegral`
    set A : ℝ≥0∞ := ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖u x‖ₑ ^ pStar with hAdef
    set B : ℝ≥0∞ := ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ u x‖ₑ ^ p with hBdef
    set Cc : ℝ≥0∞ := ∫⁻ x : EuclideanSpace ℝ (Fin n),
      ‖u x‖ₑ ^ ((Γ : ℝ) - 1) * ‖fderiv ℝ u x‖ₑ with hCdef
    -- `eLpNorm u p* = A^{1/p*}`
    have hφaesm : AEStronglyMeasurable u (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      hu.continuous.aestronglyMeasurable
    have hfdiff : Differentiable ℝ u := hu.differentiable one_ne_zero
    have hfdcont : Continuous fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ u x‖ :=
      continuous_norm.comp (contDiff_one_iff_fderiv.mp hu).2
    have hAeLp : eLpNorm u (ENNReal.ofReal pStar) volume = A ^ (1 / pStar) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (ENNReal.ofReal_ne_zero_iff.mpr hpStar_pos) ENNReal.ofReal_ne_top hφaesm,
        ENNReal.toReal_ofReal hpStar_pos.le]
    have hBeLp : eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal p) volume = B ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top hfdcont.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
      congr 1
      rw [hBdef]
      refine lintegral_congr (fun x => ?_)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _), ofReal_norm]
    -- `A` 有限
    have hAfin : A ≠ ⊤ := by
      have hEq : eLpNorm u (ENNReal.ofReal pStar) volume = eLpNorm' u pStar volume := by
        rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_ne_zero_iff.mpr hpStar_pos)
          ENNReal.ofReal_ne_top hφaesm, ENNReal.toReal_ofReal hpStar_pos.le]
      have hmem : eLpNorm' u pStar volume < ⊤ := by
        rw [← hEq]
        exact hu.continuous.memLp_of_hasCompactSupport hc |>.eLpNorm_lt_top
      have := lintegral_rpow_eNorm_lt_top_of_eLpNorm'_lt_top hpStar_pos hmem
      rw [hAdef]
      exact this.ne
    by_cases hA0 : A = 0
    · rw [hAeLp, hA0, ENNReal.zero_rpow_of_pos (by positivity : (0:ℝ) < 1 / pStar), hBeLp]
      positivity
    -- `p = 1` 的 Gagliardo 不等式应用于 `v`（笔记 Step 2 的第一行）
    have hgns := gns.gagliardo_eLpNorm hv_cont hv_supp hn2
    have hveLp : eLpNorm v (ENNReal.ofReal N') volume = A ^ (1 / N') := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (ENNReal.ofReal_ne_zero_iff.mpr hN'pos) ENNReal.ofReal_ne_top
        hv_cont.continuous.aestronglyMeasurable,
        ENNReal.toReal_ofReal hN'pos.le]
      congr 1
      rw [hAdef]
      refine lintegral_congr (fun x => ?_)
      have h1 : ‖v x‖ₑ = ‖u x‖ₑ ^ (Γ : ℝ) := by
        rw [hv]
        show ‖‖u x‖ ^ (Γ : ℝ)‖ₑ = ‖u x‖ₑ ^ (Γ : ℝ)
        rw [Real.eNorm_rpow_of_nonneg (norm_nonneg _) hΓpos.le]
        congr 1
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _), ofReal_norm]
      rw [h1, ← ENNReal.rpow_mul, hγN]
    -- 链式法则的逐点导数估计（笔记 LaTeX 147 行：`D|u|^γ = γ|u|^{γ-1} sgn(u) Du`）
    have hstep1 : ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ v x‖ₑ ≤ (Γ : ℝ≥0∞) * Cc := by
      have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
          ‖fderiv ℝ v x‖ₑ ≤ (Γ : ℝ≥0∞) * (‖u x‖ₑ ^ ((Γ : ℝ) - 1) * ‖fderiv ℝ u x‖ₑ) := by
        intro x
        calc ‖fderiv ℝ v x‖ₑ
            ≤ (Γ : ℝ≥0∞) * ‖u x‖ₑ ^ ((Γ : ℝ) - 1) * ‖fderiv ℝ u x‖ₑ :=
              eNorm_fderiv_norm_rpow_le hfdiff h1Γ
          _ = (Γ : ℝ≥0∞) * (‖u x‖ₑ ^ ((Γ : ℝ) - 1) * ‖fderiv ℝ u x‖ₑ) := by ring
      calc ∫⁻ x, ‖fderiv ℝ v x‖ₑ
          ≤ ∫⁻ x, (Γ : ℝ≥0∞) * (‖u x‖ₑ ^ ((Γ : ℝ) - 1) * ‖fderiv ℝ u x‖ₑ) :=
            lintegral_mono hpt
        _ = (Γ : ℝ≥0∞) * Cc := lintegral_const_mul _ (by
            refine Measurable.mul ?_ ?_
            · exact (measurable_eNorm.comp hu.continuous.measurable).pow_const _
            · exact measurable_eNorm.comp ((contDiff_one_iff_fderiv.mp hu).2).measurable)
    -- Hölder（笔记 LaTeX 148–149 行，指数 `q = p/(p-1)` 与 `p`）
    have hholder : Cc ≤ A ^ (1 / q) * B ^ (1 / p) := by
      have hqp : Real.HolderConjugate q p := by
        rw [hq_eq]
        exact (Real.HolderConjugate.conjExponent hp1).symm
      have hfmeas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) =>
          ‖u x‖ₑ ^ ((Γ : ℝ) - 1)) volume :=
        (measurable_eNorm.comp hu.continuous.measurable).pow_const _ |>.aemeasurable
      have hgmeas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ u x‖ₑ) volume :=
        (measurable_eNorm.comp ((contDiff_one_iff_fderiv.mp hu).2).measurable).aemeasurable
      have hmain := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure (EuclideanSpace ℝ (Fin n)))
        hqp hfmeas hgmeas
      calc Cc = ∫⁻ x : EuclideanSpace ℝ (Fin n),
            (fun x => ‖u x‖ₑ ^ ((Γ : ℝ) - 1)) x * (fun x => ‖fderiv ℝ u x‖ₑ) x := by
            rw [hCdef]
        _ ≤ _ := hmain
        _ = A ^ (1 / q) * B ^ (1 / p) := by
            have h1 : (∫⁻ x : EuclideanSpace ℝ (Fin n),
                (‖u x‖ₑ ^ ((Γ : ℝ) - 1)) ^ q) = A := by
              rw [hAdef]
              refine lintegral_congr (fun x => ?_)
              rw [← ENNReal.rpow_mul, h3γ]
            rw [h1, hBdef]
    -- 组装：`A^{1/N'} ≤ γ A^{1/q} B^{1/p}`，除以 `A^{1/q}`
    have hstep : A ^ (1 / N') ≤ (Γ : ℝ≥0∞) * (A ^ (1 / q) * B ^ (1 / p)) := by
      calc A ^ (1 / N') = eLpNorm v (ENNReal.ofReal N') volume := hveLp.symm
        _ ≤ eLpNorm (fun x => ‖fderiv ℝ v x‖) (1 : ℝ≥0∞) volume := hgns
        _ = ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ v x‖ₑ := by
            rw [eLpNorm_one_eq_lintegral_eNorm (μ := volume)
              (f := fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ v x‖)
              (continuous_norm.comp (contDiff_one_iff_fderiv.mp hv_cont).2).aestronglyMeasurable]
            refine lintegral_congr (fun x => ?_)
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _), ofReal_norm]
        _ ≤ (Γ : ℝ≥0∞) * Cc := hstep1
        _ ≤ (Γ : ℝ≥0∞) * (A ^ (1 / q) * B ^ (1 / p)) := by
            exact mul_le_mul_right hholder (Γ : ℝ≥0∞)
    have hAq0 : A ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hAfin).ne'
    have hAqt : A ^ (1 / q) ≠ ⊤ := by
      intro h
      rw [ENNReal.rpow_eq_top_iff] at h
      rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · exact hA0 h
      · exact hAfin h
    have hfinal : A ^ (1 / pStar) ≤ (Γ : ℝ≥0∞) * B ^ (1 / p) := by
      have hsub : (1 : ℝ) / pStar = 1 / N' - 1 / q := h2q.symm
      rw [hsub, ENNReal.rpow_sub _ _ hA0 hAfin, ENNReal.div_le_iff hAq0 hAqt]
      calc A ^ (1 / N')
          ≤ (Γ : ℝ≥0∞) * (A ^ (1 / q) * B ^ (1 / p)) := hstep
        _ = (Γ : ℝ≥0∞) * B ^ (1 / p) * A ^ (1 / q) := by ring
    have hΓeq : (Γ : ℝ≥0∞) = ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) := by
      conv_rhs => rw [← hΓcoe]
      rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hΓpos.le]
      rfl
    rw [← hAeLp, ← hBeLp, hΓeq] at hfinal
    exact hfinal

/-! ## 三、Morrey 不等式

（`theorem:Morrey不等式`，`section-06.tex` 第 524–671 行）

设 `n < p ≤ ∞`。则存在只依赖 `n` 与 `p` 的常数 `C`，使对一切 `u ∈ C¹(ℝⁿ)`

`‖u‖_{C^{0,γ}(ℝⁿ)} ≤ C‖u‖_{W^{1,p}(ℝⁿ)}`，`γ = 1 - n/p`。

`‖u‖_{C^{0,γ}} = ‖u‖_{L^∞} + [u]_{C^{0,γ}}` 用 `supNormOn + holderSeminorm` 表示；
`p = ∞` 时 `γ = 1`（`∞` 的 `toReal` 为 `0`，Lean 的 `x/0 = 0` 约定恰好给出 `1 - 0 = 1`）。
右端 `‖u‖_{W^{1,p}} = ‖u‖_{L^p} + ‖Du‖_{L^p}`（`p = ∞` 时是 `L^∞` 范数之和）。 -/

/-- **Morrey 指数** `γ = 1 - n/p`（`theorem:Morrey不等式`，LaTeX 434 行）。

`p = ∞` 时约定 `γ = 1`：`(⊤ : ℝ≥0∞).toReal = 0`，Lean 的 `x / 0 = 0` 给出 `1 - 0 = 1`。 -/
noncomputable def s06MorreyExponent (n : ℕ) (p : ℝ≥0∞) : ℝ :=
  1 - (n : ℝ) / p.toReal

/-- 有限 `p` 时 `γ = 1 - n/p`。 -/
theorem s06MorreyExponent_ofReal {n : ℕ} {q : ℝ} (hq : 0 ≤ q) :
    s06MorreyExponent n (ENNReal.ofReal q) = 1 - (n : ℝ) / q := by
  rw [s06MorreyExponent, ENNReal.toReal_ofReal hq]

/-- `p = ∞` 时 `γ = 1`。 -/
@[simp]
theorem s06MorreyExponent_top (n : ℕ) : s06MorreyExponent n ⊤ = 1 := by
  simp [s06MorreyExponent]

/-- **Morrey 不等式**（`theorem:Morrey不等式`、`eq:ch05-Morrey不等式`，`section-06.tex` 第 524–530 行）。

设 `n < p ≤ ∞`。则存在只依赖 `p`、`n` 的常数 `C`，使对一切 `u ∈ C¹(ℝⁿ)`，
`‖u‖_{C^{0,γ}(ℝⁿ)} ≤ C‖u‖_{W^{1,p}(ℝⁿ)}`，`γ = 1 - n/p`。

`p < ∞` 时的证明即笔记第 436–576 行：球平均估计 `eqwLJKjioefjioejw2io3`
（`gns.ball_integral_estimate`）、`Hölder` 型估计 `eq::jijjswiiowioeioi3329iwiswiosmfc-1`、`eq::jijjswiiowioeioi3329iwiswiosmfc-2`（`section-06.tex` 第 581–604 行）、
两球振荡 `|u(x)-u(y)| ≤ 2C₁|x-y|^{1-n/p}‖Du‖_{L^p}` 与一致范数估计
（`gns.abs_sub_le_holderConst`、`gns.supNorm_le`）。
`p = ∞` 时用微积分基本定理：`|u(y)-u(x)| ≤ ‖Du‖_{L^∞}|x-y|`（`theorem:Morrey不等式`，`section-06.tex` 第 650–670 行）。 -/
theorem s06_morrey {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} (hnp : (n : ℝ≥0∞) < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u →
      supNormOn Set.univ u + holderSeminorm Set.univ (s06MorreyExponent n p) u ≤
        ENNReal.ofReal C *
          (eLpNorm u p volume + eLpNorm (sobolevIneq.gradNorm u) p volume) := by
  have hgrad : sobolevIneq.gradNorm (n := n) = fun u : EuclideanSpace ℝ (Fin n) → ℝ =>
      fun z => ‖fderiv ℝ u z‖ := rfl
  rcases eq_or_ne p ⊤ with hp | hp
  · -- ── `p = ∞`（`theorem:Morrey不等式`，`section-06.tex` 第 650–670 行）：`γ = 1`，常数 `C = 1`
    subst hp
    refine ⟨1, by norm_num, ?_⟩
    intro u hu
    rw [s06MorreyExponent_top, ENNReal.ofReal_one, one_mul]
    by_cases hE : eLpNorm (sobolevIneq.gradNorm u) ⊤ volume = ⊤
    · -- 右端为 `∞`，结论平凡
      rw [hE, add_top]
      exact le_top
    · -- `‖Du‖_{L^∞} < ∞`：逐点 `‖fderiv u‖ ≤ M`，再用中值不等式
      have hcont : Continuous fun z : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ u z‖ :=
        continuous_norm.comp (hu.continuous_fderiv one_ne_zero)
      set M : ℝ := (eLpNorm (sobolevIneq.gradNorm u) ⊤ volume).toReal with hMdef
      have hMbound : ∀ z : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ u z‖ ≤ M := by
        intro z
        have h1 : ‖(fun z : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ u z‖) z‖ₑ
            ≤ eLpNorm (fun z : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ u z‖) ⊤ volume :=
          sobolevIneq.enorm_le_eLpNorm_top hcont z
        have h2 : ENNReal.ofReal ‖fderiv ℝ u z‖
            ≤ eLpNorm (fun z : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ u z‖) ⊤ volume := by
          simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)] using h1
        have h2' : ENNReal.ofReal ‖fderiv ℝ u z‖
            ≤ eLpNorm (sobolevIneq.gradNorm u) ⊤ volume := by
          rw [hgrad]; exact h2
        have h3 := ENNReal.toReal_mono hE h2'
        rw [ENNReal.toReal_ofReal (norm_nonneg _)] at h3
        rwa [hMdef]
      -- 笔记 `theorem:Morrey不等式`（`section-06.tex` 第 654–661 行）：中值不等式
      have hlip : ∀ x y : EuclideanSpace ℝ (Fin n), |u y - u x| ≤ M * ‖y - x‖ := by
        intro x y
        have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := u) (s := Set.univ)
          (fun z _ => (hu.differentiable one_ne_zero).differentiableAt)
          (fun z _ => hMbound z) convex_univ (Set.mem_univ x) (Set.mem_univ y)
        simpa [Real.norm_eq_abs] using h
      -- 一致范数（LaTeX 573 行）
      have hsup : supNormOn Set.univ u ≤ eLpNorm u ⊤ volume := by
        rw [supNormOn]
        refine iSup_le (fun x => ?_)
        have h := sobolevIneq.enorm_le_eLpNorm_top hu.continuous x.1
        simpa [Real.eNorm_eq_ofReal_abs] using h
      -- Hölder 半范数（`theorem:Morrey不等式`，`section-06.tex` 第 663–664 行）
      have hhol : holderSeminorm Set.univ 1 u ≤ eLpNorm (sobolevIneq.gradNorm u) ⊤ volume := by
        rw [holderSeminorm]
        refine sSup_le (fun a ha => ?_)
        obtain ⟨r, hr, rfl⟩ := ha
        obtain ⟨x, -, y, -, hxy, rfl⟩ := hr
        have hd : 0 < ‖x - y‖ := by rw [norm_pos_iff]; exact sub_ne_zero.mpr hxy
        have hle : |u x - u y| / ‖x - y‖ ^ (1 : ℝ) ≤ M := by
          rw [Real.rpow_one, div_le_iff₀ hd]
          calc |u x - u y| = |u y - u x| := abs_sub_comm ..
            _ ≤ M * ‖y - x‖ := hlip x y
            _ = M * ‖x - y‖ := by rw [norm_sub_rev]
        calc ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ (1 : ℝ))
            ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hle
          _ = eLpNorm (sobolevIneq.gradNorm u) ⊤ volume := by
              rw [hMdef, ENNReal.ofReal_toReal hE]
      exact add_le_add hsup hhol
  · -- ── `n < p < ∞`（`theorem:Morrey不等式`，`section-06.tex` 第 574–648 行）
    have hpne : p ≠ ⊤ := hp
    set q : ℝ := p.toReal with hq
    have hpq : ENNReal.ofReal q = p := by
      rw [hq]; exact ENNReal.ofReal_toReal hpne
    have hq_gt : (n : ℝ) < q := by
      have h1 : (n : ℝ≥0∞) < ENNReal.ofReal q := by rw [hpq]; exact hnp
      have h2 : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
      have h3 : (ENNReal.ofReal q) ≠ ⊤ := ENNReal.ofReal_ne_top
      have h4 := (ENNReal.toReal_lt_toReal h2 h3).mpr h1
      simpa [hq] using h4
    have hq0 : 0 < q := lt_trans (by exact_mod_cast hn) hq_gt
    have hmor : 0 < gns.morreyConst n q := gns.morreyConst_pos hq0 hq_gt
    have hholc : 0 < gns.holderConst n q := gns.holderConst_pos hq0 hq_gt
    set H : ℝ := gns.holderConst n q + 2 * gns.morreyConst n q with hH
    have hHpos : 0 < H := by
      rw [hH]; positivity
    refine ⟨2 * H, by positivity, ?_⟩
    intro u hu
    have hγeq : s06MorreyExponent n p = sobolevIneq.morreyExponent n q := by
      rw [s06MorreyExponent, hq, sobolevIneq.morreyExponent]
    rw [hγeq, ← hpq]
    by_cases hD : eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal q) volume = ⊤
    · -- 右端为 `∞`，结论平凡
      rw [hD, add_top,
        ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity : (0 : ℝ) < 2 * H))]
      exact le_top
    · -- `‖Du‖_{L^p} < ∞`
      have hC1 : gns.holderConst n q ≤ H := by rw [hH]; linarith
      have hC2 : 2 * gns.morreyConst n q ≤ H := by rw [hH]; linarith
      -- 一致范数（`theorem:Morrey不等式`，`section-06.tex` 第 612–615 行）
      have hsup : supNormOn Set.univ u ≤
          ENNReal.ofReal H * (eLpNorm u (ENNReal.ofReal q) volume +
            eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal q) volume) := by
        rw [supNormOn]
        refine iSup_le (fun x => ?_)
        have h0 := gns.supNorm_le hn hq_gt hu x.1
        have h1 : ENNReal.ofReal |u x.1| ≤
            ENNReal.ofReal (2 * gns.morreyConst n q) *
              (eLpNorm u (ENNReal.ofReal q) volume +
                eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal q) volume) := by
          have hmul : ENNReal.ofReal (2 * gns.morreyConst n q)
              = 2 * ENNReal.ofReal (gns.morreyConst n q) := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          simpa only [hgrad, hmul] using h0
        calc ENNReal.ofReal |u x.1|
            ≤ ENNReal.ofReal (2 * gns.morreyConst n q) *
                (eLpNorm u (ENNReal.ofReal q) volume +
                  eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal q) volume) := h1
          _ ≤ ENNReal.ofReal H *
                (eLpNorm u (ENNReal.ofReal q) volume +
                  eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal q) volume) := by
              gcongr
      -- Hölder 半范数（`theorem:Morrey不等式`，`section-06.tex` 第 616–640 行）
      have hhol : holderSeminorm Set.univ (sobolevIneq.morreyExponent n q) u ≤
          ENNReal.ofReal H * (eLpNorm u (ENNReal.ofReal q) volume +
            eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal q) volume) := by
        rw [holderSeminorm]
        refine sSup_le (fun a ha => ?_)
        obtain ⟨r, hr, rfl⟩ := ha
        obtain ⟨x, -, y, -, hxy, rfl⟩ := hr
        have hd : 0 < ‖x - y‖ ^ sobolevIneq.morreyExponent n q :=
          Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
        have hD' : eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal q) volume ≠ ⊤ := by
          rw [hgrad] at hD; exact hD
        have hb := gns.abs_sub_le_holderConst hn hq_gt hu hD' x y
        have hle : |u x - u y| / ‖x - y‖ ^ sobolevIneq.morreyExponent n q ≤
            gns.holderConst n q *
              (eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal q) volume).toReal := by
          rw [div_le_iff₀ hd]
          calc |u x - u y| ≤ gns.holderConst n q *
                ‖x - y‖ ^ sobolevIneq.morreyExponent n q *
                (eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal q) volume).toReal := hb
            _ = gns.holderConst n q *
                (eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal q) volume).toReal *
                ‖x - y‖ ^ sobolevIneq.morreyExponent n q := by ring
        calc ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ sobolevIneq.morreyExponent n q)
            ≤ ENNReal.ofReal (gns.holderConst n q *
                (eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal q) volume).toReal) :=
              ENNReal.ofReal_le_ofReal hle
          _ = ENNReal.ofReal (gns.holderConst n q) *
                eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal q) volume := by
              rw [ENNReal.ofReal_mul hholc.le, ENNReal.ofReal_toReal hD']
          _ ≤ ENNReal.ofReal H *
                (eLpNorm u (ENNReal.ofReal q) volume +
                  eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal q) volume) := by
              have h1 : ENNReal.ofReal (gns.holderConst n q) ≤ ENNReal.ofReal H := by
                gcongr
              have h2 : eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal q) volume ≤
                  eLpNorm u (ENNReal.ofReal q) volume +
                    eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal q) volume := by
                rw [hgrad]
                exact le_add_left le_rfl
              calc ENNReal.ofReal (gns.holderConst n q) *
                    eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal q) volume
                  ≤ ENNReal.ofReal H *
                      eLpNorm (fun x => ‖fderiv ℝ u x‖) (ENNReal.ofReal q) volume := by
                    gcongr
                _ ≤ ENNReal.ofReal H *
                      (eLpNorm u (ENNReal.ofReal q) volume +
                        eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal q) volume) := by
                    gcongr
      -- 两条相加，常数 `2H`
      have hdouble : ENNReal.ofReal H *
            (eLpNorm u (ENNReal.ofReal q) volume +
              eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal q) volume) +
          ENNReal.ofReal H *
            (eLpNorm u (ENNReal.ofReal q) volume +
              eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal q) volume) =
          ENNReal.ofReal (2 * H) *
            (eLpNorm u (ENNReal.ofReal q) volume +
              eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal q) volume) := by
        have h2H : (2 : ℝ) * H = H + H := by ring
        rw [← add_mul, ← ENNReal.ofReal_add hHpos.le hHpos.le, ← h2H]
      calc supNormOn Set.univ u + holderSeminorm Set.univ (sobolevIneq.morreyExponent n q) u
          ≤ ENNReal.ofReal H * (eLpNorm u (ENNReal.ofReal q) volume +
              eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal q) volume) +
            ENNReal.ofReal H * (eLpNorm u (ENNReal.ofReal q) volume +
              eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal q) volume) :=
            add_le_add hsup hhol
        _ = ENNReal.ofReal (2 * H) * (eLpNorm u (ENNReal.ofReal q) volume +
              eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal q) volume) := hdouble

/-! ## 四、`W^{1,p}_0` 的估计（`theorem:ch05-W1p0估计`，`section-06.tex` 第 406–450 行） -/

/-- **`W^{1,p}_0` 的估计**（`theorem:ch05-W1p0估计`，`section-06.tex` 第 406–412 行）。

设 `U ⊂ ℝⁿ` 有界开、`1 ≤ p < n`、`u ∈ W^{1,p}_0(U)`。则对每个 `q ∈ [1,p*]` 有
`‖u‖_{L^q(U)} ≤ C‖Du‖_{L^p(U)}`，`C` 只依赖 `p`、`q`、`n` 与 `U`。

右端用 `weakGradENorm`（逐坐标弱导数的 `L^p` 半范数之和）表示 `‖Du‖_{L^p(U)}`：
弱导数只在 a.e. 意义下确定、没有典范的逐点代表，故用射流代表之和替代
（它与 `(Σ_i‖D_i u‖_{L^p}^p)^{1/p}` 只差常数因子）。

笔记的证明（`theorem:ch05-W1p0估计`，`section-06.tex` 第 420–450 行）：取 `u_m ∈ C_c^∞(U)` 在 `W^{1,p}(U)` 中逼近 `u`，
零延拓后用 GNS 得 `‖u_m‖_{L^{p*}(U)} ≤ C‖Du_m‖_{L^p(U)}`；`{u_m}` 在 `L^{p*}` 中
Cauchy（由 GNS 的差估计），故收敛到 `v ∈ L^{p*}`；另一方面 `u_m → u` 于 `L^p`，
有限测度上 `L^{p*}` 收敛蕴含 `L^p` 收敛，故 `v = u` a.e.；最后对 `q ≤ p*` 用 Hölder。 -/
theorem s06_w1p0_estimate {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : MemWkp0On (ENNReal.ofReal p) 1 U u) (q : ℝ), 1 ≤ q →
      q ≤ s06SobolevConjugate n p →
      eLpNorm u (ENNReal.ofReal q) (volume.restrict U) ≤
        ENNReal.ofReal C *
          sobolevIneq.weakGradENorm (ENNReal.ofReal p) U u hu.toMemWkpOn := by
  obtain ⟨C, hC, h⟩ := sobolevIneq.w1p0_estimate hp hpn hUo hUb
  refine ⟨C, hC, ?_⟩
  intro u hu q hq1 hqd
  apply h u hu q hq1
  rw [← s06SobolevConjugate_eq]
  exact hqd

/-! ## 五、等价形（`definition:ch05-版本`，`section-02.tex` 第 1410–1412 行） -/

/-- **等价形**（`definition:ch05-版本`）：若 `u* = u` a.e. 于 `U`，则称 `u*` 为给定函数
`u` 的一个**等价形**（Evans 的 *version*）。 -/
def s06IsVersion {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (u u' : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  u' =ᵐ[volume.restrict U] u

/-- 等价形关系自反。 -/
theorem s06IsVersion_refl {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : s06IsVersion U u u :=
  Filter.EventuallyEq.refl _ _

/-- 等价形关系对称。 -/
theorem s06IsVersion_symm {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u u' : EuclideanSpace ℝ (Fin n) → ℝ} (h : s06IsVersion U u u') :
    s06IsVersion U u' u := h.symm

/-- 等价形关系传递。 -/
theorem s06IsVersion_trans {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u u' u'' : EuclideanSpace ℝ (Fin n) → ℝ} (h1 : s06IsVersion U u u')
    (h2 : s06IsVersion U u' u'') : s06IsVersion U u u'' := h2.trans h1

/-- 同一等价类的两个代表元互为等价形。 -/
theorem s06IsVersion_iff_ae_eq {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u u' : EuclideanSpace ℝ (Fin n) → ℝ} :
    s06IsVersion U u u' ↔ u' =ᵐ[volume.restrict U] u := Iff.rfl

/-! ## 六、可微性（`definition:ch05-可微`，`section-06.tex` 第 921–931 行） -/

/-- **可微**（`definition:ch05-可微`）：`u` 在 `x` 处可微，若存在 `a ∈ ℝⁿ` 使当 `y → x` 时
`u(y) = u(x) + a·(y-x) + o(|y-x|)`；用 Fréchet 导数写就是 `HasFDerivAt u (innerSL ℝ a) x`。 -/
def s06DifferentiableAt {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ a : EuclideanSpace ℝ (Fin n), HasFDerivAt u (innerSL ℝ a) x

/-- **`definition:ch05-可微` 与 `DifferentiableAt` 等价**（Little-o 条件的标准形式）。 -/
theorem s06DifferentiableAt_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    s06DifferentiableAt u x ↔ DifferentiableAt ℝ u x := by
  constructor
  · rintro ⟨a, h⟩
    exact h.differentiableAt
  · intro h
    refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ u x), ?_⟩
    have h1 : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          (fderiv ℝ u x)) = fderiv ℝ u x :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply _
    have h2 : ∀ a : EuclideanSpace ℝ (Fin n),
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) a = innerSL ℝ a := by
      intro a
      ext y
      rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    rw [← h2, h1]
    exact h.hasFDerivAt

/-- **可微点处 `a` 唯一**（`definition:ch05-可微`：「容易验证 `a` 若存在则唯一」）。 -/
theorem s06DifferentiableAt_unique {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {a a' : EuclideanSpace ℝ (Fin n)}
    (h : HasFDerivAt u (innerSL ℝ a) x) (h' : HasFDerivAt u (innerSL ℝ a') x) :
    a = a' := by
  have heq : innerSL ℝ a = innerSL ℝ a' := h.fderiv.symm.trans h'.fderiv
  have hsub : innerSL ℝ (a - a') = 0 := by rw [map_sub, heq, sub_self]
  have hnorm : ‖a - a'‖ = 0 := by
    rw [← innerSL_apply_norm (𝕜 := ℝ) (x := a - a'), hsub, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-! ## 七、Rademacher 定理（`theorem:ch05-Rademacher`，`section-06.tex` 第 974–979 行） -/

/-- **Rademacher 定理**（`theorem:ch05-Rademacher`）。

`u` 在开集 `U` 上局部 Lipschitz 连续 ⟹ `u` 在 `U` 中几乎处处可微。
「局部 Lipschitz」按字面写成：每点 `x ∈ U` 有一个球 `B(x,r)`（`r>0`）与常数 `C ≥ 0`
使 `|u(y)-u(z)| ≤ C‖y-z‖` 对一切 `y,z ∈ B(x,r)` 成立。

证明：开球族 `{B(x, r x/2)}` 覆盖 `U`，由第二可数空间的 Lindelöf 性取可数子覆盖
`{x_k}`；在每个开球 `B(x_k, r x_k/2)` 上用 `rademacher`（Mathlib 的
`LipschitzOnWith.ae_differentiableWithinAt`），再取可数并。 -/
theorem s06_rademacher {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r, |u y - u z| ≤ C * ‖y - z‖) :
    ∀ᵐ x ∂(volume.restrict U), DifferentiableAt ℝ u x := by
  classical
  -- 每点选一个球（`U` 外取 `r = 1`）
  set r : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => if hx : x ∈ U then (hu x hx).choose else 1 with hrdef
  have hrpos : ∀ x ∈ U, 0 < r x := by
    intro x hx
    simp only [hrdef]
    rw [dite_eq_left hx]
    exact (hu x hx).choose_spec.1
  have hrbdd : ∀ x ∈ U, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ Metric.ball x (r x), ∀ z ∈ Metric.ball x (r x), |u y - u z| ≤ C * ‖y - z‖ := by
    intro x hx
    simp only [hrdef]
    rw [dite_eq_left hx]
    exact (hu x hx).choose_spec.2
  set W : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun x => Metric.ball x (r x / 2) with hW
  have hWnhds : ∀ x ∈ U, W x ∈ 𝓝 x := by
    intro x hx
    exact Metric.ball_mem_nhds x (by linarith [hrpos x hx])
  have hWlip : ∀ x ∈ U, LipschitzOn (W x) u := by
    intro x hx
    obtain ⟨C, hC, hCb⟩ := hrbdd x hx
    refine ⟨C, hC, ?_⟩
    intro y hy z hz
    have hy' : y ∈ Metric.ball x (r x) := by
      simp only [W, Metric.mem_ball] at hy ⊢
      calc dist y x < r x / 2 := hy
        _ < r x := by linarith [hrpos x hx]
    have hz' : z ∈ Metric.ball x (r x) := by
      simp only [W, Metric.mem_ball] at hz ⊢
      calc dist z x < r x / 2 := hz
        _ < r x := by linarith [hrpos x hx]
    exact hCb y hy' z hz'
  -- Lindelöf：可数子覆盖
  obtain ⟨t, htcount, htU, htcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof U).elim_nhds_subcover W hWnhds
  -- 每个球上几乎处处可微
  have h_each : ∀ x ∈ t, volume (W x ∩ {y : EuclideanSpace ℝ (Fin n) |
      ¬ DifferentiableAt ℝ u y}) = 0 := by
    intro x hx
    have hxU : x ∈ U := htU x hx
    have h1 : ∀ᵐ y ∂(volume.restrict (W x)), DifferentiableAt ℝ u y := by
      have h2 : ∀ᵐ y ∂(volume.restrict (W x)), DifferentiableAtReal u y :=
        rademacher (n := n) (Metric.isOpen_ball) (hWlip x hxU)
      simpa [DifferentiableAtReal] using h2
    have h3 : volume.restrict (W x) {y | ¬ DifferentiableAt ℝ u y} = 0 :=
      MeasureTheory.ae_iff.mp h1
    rwa [Measure.restrict_apply' measurableSet_ball, Set.inter_comm] at h3
  have h_union : volume (⋃ x ∈ t, (W x ∩ {y : EuclideanSpace ℝ (Fin n) |
      ¬ DifferentiableAt ℝ u y})) = 0 := by
    rw [measure_biUnion_null_iff htcount]
    exact h_each
  have hsub : U ∩ {y : EuclideanSpace ℝ (Fin n) | ¬ DifferentiableAt ℝ u y} ⊆
      ⋃ x ∈ t, (W x ∩ {y : EuclideanSpace ℝ (Fin n) | ¬ DifferentiableAt ℝ u y}) := by
    intro y hy
    obtain ⟨x, hxt, hyW⟩ := Set.mem_iUnion₂.mp (htcover hy.1)
    exact Set.mem_iUnion₂.mpr ⟨x, hxt, ⟨hyW, hy.2⟩⟩
  have hUbad : volume (U ∩ {y : EuclideanSpace ℝ (Fin n) |
      ¬ DifferentiableAt ℝ u y}) = 0 :=
    measure_mono_null hsub h_union
  rw [MeasureTheory.ae_iff, Measure.restrict_apply' hUo.measurableSet]
  rwa [Set.inter_comm]

/-! ## 笔记问题备忘（这些问题已在当前笔记中修正）

早期版本的三处问题与其现行处理：

1. **`theorem:ch05-a.e.可微`**：早期陈述只对 `u` 逐点断言「几乎处处可微」，而
   `W^{1,p}_{loc}` 只确定 a.e. 等价类，逐点陈述不成立。反例：取 `N ⊆ ℝⁿ` 为稠密 `G_δ`
   零测集，`u = 1_N`，则 `u = 0` a.e.（`u ∈ W^{1,p}`，弱导数 `0`），但 `u` 处处不连续、
   处处不可微。现行陈述（`section-06.tex` 第 933–935 行）已改为「存在 `u` 的连续等价形
   `u*`，`u*` 在 `U` 中几乎处处可微且梯度 a.e. 等于弱梯度」，与 Lean 的
   `ae_differentiable_loc` 一致；第 936–938 行的 remark 给出了代表元约定。
2. **`corollary:Sobolev嵌入Lqq大于n` 证明第 3 步**：早期版本把 Step 2 对
   `u ∈ C_c^1(ℝⁿ)` 的估计直接用于磨光列 `u_ε`（一般无紧支集）。现行证明（第 327 行起）
   改为「截断 `ζ_R` + 磨光 + 令 `R → ∞` 用 Fatou」，与 Lean 的
   `s06_sobolev_embedding_ln` 路线一致。
3. **`theorem:ch05-W1p有界估计` 的 `p = ∞` 分支**：早期版本把 Morrey 不等式
   （假设 `u ∈ C^1(ℝⁿ)`）直接用于 `ū ∈ W^{1,∞}(ℝⁿ)`。现行证明（第 737 行起）先证
   `W^{1,∞}` 的 Lipschitz 代表元（沿坐标线的绝对连续性 + 弱导数的一致界），与 Lean 的
   `ext_w1p_bounded_estimate_infty` 路线一致。
-/

end LeanProject.PDE
