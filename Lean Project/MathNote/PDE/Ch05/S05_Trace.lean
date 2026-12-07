import MathNote.PDE.Trace.TraceKernel
import MathNote.PDE.Trace.AreaFormula

/-!
# 第 5 章 §5 迹

对应 LaTeX：`LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/Chapter-05/section-05.tex`

## 环境清单（`grep -n '\\begin{'` 实测）

`section-05.tex` 的数学环境只有三个（其余 `\begin{align*}`/`\begin{cases}`/`\begin{enumerate}`
是行间公式与列表，不构成独立命题）：

| LaTeX | 内容 |
|---|---|
| `\begin{theorem}[$W^{k,p}$ 的迹与零迹刻画]` `\label{theorem:ch05-零迹函数-一般}` | 主定理：`T_k` 的存在性、(1) 与 $C^k(\overline U)$ 一致、(2) 迹估计、(3) 核刻画 |
| `\begin{proof}` | Step 1–9 |
| `\begin{remark}` | $p=\infty$ 时零迹刻画失效的反例 |

主定理的 9 步与 Lean 的对应：

| 步骤 | 内容 | 本文件 |
|---|---|---|
| Step 1 | 半空间上的基本迹估计，常数 $c_p = 2^{(p-1)/p}$ | 部分 ✅（见下 §1、§3） |
| Step 2 | 拉平覆盖 + 单位分解 + 曲面 Jacobi + 复合估计，对 $C^k(\overline U)$ 建立迹估计 | ✅ 已完成（`S05*` 链；权威登记 `Ch05/ENV_AUDIT.md` §5） |
| Step 3 | 稠密性把 $T_k$ 延拓到 $W^{k,p}(U)$；半空间迹算子 $T_m^+$ | ✅ `S05d_TraceGeneralK.lean` |
| Step 4 | $W^{k,p}_0(U)\subseteq\ker T_k$ | 库内已证（`traceOperatorCore_kernel_forward`，含 $p=\infty$） |
| Step 5 | 把 $\ker T_k$ 局部化到半空间 | ✅ `S05j_Sup.lean`–`S05r_End.lean` |
| Step 6 | Gauss–Green 公式与半空间零延拓 | ✅ `S05e_GaussGreen.lean` |
| Step 7 | 半空间上的高阶零迹（平移–磨光逼近 + 对 $m$ 归纳） | ✅ `S05e`–`S05h` |
| Step 8 | 完成 $\ker T_k\subseteq W^{k,p}_0(U)$ 与 (3) | ✅ `S05r_End.lean` |
| Step 9 | $p=\infty$ 时 (1)(2) | 仍缺（见「阻塞 3」） |
| remark | $p=\infty$ 的反例 | ✅ `Trace.lean` 的 `trace_linfty_kernel_strict` |

## 本文件建成的部分

* **§1 常数 $c_p$**：`step1Cp`、`step1Cp_pos`、`step1Cp_rpow`（$c_p^p=2^{p-1}$，笔记第 203 行
  「注意 $c_p^p=2^{p-1}$」）、`step1Cp_one`（$c_1=1$，第 103 行）。
* **§2 半空间高阶迹算子的常数**：`step3Cm`（$C_m^+=c_p(n+1)^{1/p}$，第 347 行）与
  `step3Cm_rpow`（$(C_m^+)^p=2^{p-1}(n+1)$，对应第 333–335 行的
  $\le c_p^p(n+1)\|v\|^p_{W^{m,p}}$）。
* **§3 Step 1 的 Hölder 步**（`eq:ch05-证明-半空间逐点` 第二行，第 69–70 行）：
  `step1_holder_one_dim` 给出
  $\left(\int_0^s h\right)^p\le s^{p-1}\int_0^s h^p$（$h\ge0$ 连续，$s>0$），
  `step1_holder_one_dim_abs` 给出笔记的字面形式
  $\left|\int_0^s f\right|^p\le s^{p-1}\int_0^s|f|^p$。
  这正是笔记把
  $\left|\int_0^{x_n}\partial_ng(x',t)\,\mathrm dt\right|^p$ 化为
  $x_n^{p-1}\int_0^{x_n}|\partial_ng(x',t)|^p\,\mathrm dt$ 的那一步。

## 阻塞说明（缺口逐条，均在本库实测）

### 阻塞 1：一般 `C¹` 映射的 Hausdorff 面积公式（Step 2 的 `eq:ch05-证明-曲面Jacobi`）

笔记第 136–142 行：

> 由曲面测度的变量替换公式（即 $\mathcal H^{n-1}$ 在 $C^1$ 参数化下的面积公式），
> 存在连续正函数 $J_i:B^0(0,r_i)\to(0,\infty)$，使得对每个 $f\in L^1(\partial U\cap W_i;\sigma)$，
> $\int_{\partial U\cap W_i}f\,\mathrm d\sigma=\int_{B^0(0,r_i)}f(\Psi_i(y',0))J_i(y')\,\mathrm dy'$。

库内现状：`Trace/AreaFormula.lean:266` 把这条公式隔离成 `Prop`：

```lean
def bndAreaFormulaHolds (i : Fin (n + 1)) (Ψ : traceRn (n + 1) → traceRn (n + 1))
    (J : traceRn n → ℝ) : Prop := ...
```

只有线性映射情形 `bndAreaFormulaHolds_linear` 被证明（`AreaFormula.lean:273`）。
一般 `C¹`（甚至 Lipschitz）映射的 Hausdorff 测度面积公式在 Mathlib v4.36 中**不存在**
（`AreaFormula.lean:29–32` 的评估，与 `BoundaryTools.lean:1654`、`GraphAreaEquiv.lean:42`
一致）。按 FIDELITY §一「不许加笔记没有的假设」，不能把
`bndAreaFormulaHolds` 写进假设；本文件也无法按笔记的证明补出它（笔记此处只是**引用**
面积公式，没有给出它自己的证明）。因此 Step 2 的第 136–142 行无法翻译。

### 阻塞 2：一般 `k` 的 $C^k(\overline U)$ 在 $W^{k,p}(U)$ 中的稠密性（Step 3、Step 5、Step 8）

笔记第 274 行（Step 3 第一步）：

> 由\hyperref[theorem:ch05-直到边界光滑的函数整体逼近定理]{直到边界光滑的函数整体逼近定理}，
> $C^{\infty}(\overline{U})$ 在 $W^{k,p}(U)$ 中稠密。

**已关闭**：整条稠密性（一般 $k$、$1\le p<\infty$）由 `Ch05/S04p_Bridge.lean` 的
`cbApprox_of_isC1Boundary_uncond` 无条件给出（走 §5.3 的直到边界逼近定理，不用扩张定理）。
本节的 `S05b`–`S05o` 是沿 §5.3 原有证明路线的分件实现。Step 3 起的所有构造
（$T_k$ 的延拓、$T_k$ 与 $T(D^\alpha u)$ 的相容性、Step 5 的 $T_ku_m\to0$、
Step 8 的 $\zeta_iu\in W^{k,p}_0(U)$）因此不再以此为缺口。

### 阻塞 3：$p=\infty$ 的迹估计（Step 9）

笔记第 725–737 行用 §5.4 的扩张定理的**定量**形式：

> 存在有界线性算子 $E_k:W^{k,\infty}(U)\to W^{k,\infty}(\mathbb R^n)$，使得
> $\operatorname{spt}(E_ku)\subset\subset V$、$\|E_ku\|_{W^{k,\infty}(\mathbb R^n)}
> \le C_{\mathrm{ext}}\|u\|_{W^{k,\infty}(U)}$。

库内现状：`Extension/ExtensionExists.lean:414` 的 `Extension.extension_exists` 只有
**存在性**（$\exists\tilde u,\ \mathrm{MemWkpOn}\ p\ 1\ \mathrm{univ}\ \tilde u\wedge
\tilde u = u$ 于 $U$），没有范数估计、没有紧支撑；定量形式在库中只以**假设**
`sobolevIneq.HasExtension` 出现。笔记 §5.4 的扩张定理证明不在 `section-05.tex` 内，
本文件无法补；而按 FIDELITY §一不能把 `HasExtension` 加进假设。

### 阻塞 4：载体（`extMemWkpOnLoc`）与库内迹算子的载体（`MemWkpOn`）不对齐

FIDELITY §二·五要求陈述一律用笔记载体 `extMemWkpOnLoc p k U`。库内的
`traceOperatorData`（`Trace/Trace.lean:150`）整个建在 `MemWkpOn p k U` 上。
`Ch05/S00_Carrier.lean` 的桥
`extMemWkpOnLoc.memWkpOn_of_hasCompactSupport` 需要 `HasCompactSupport u` 与
`1 ≤ p`；而迹算子要作用在**任意** $u\in W^{k,p}(U)$ 上（不紧支撑），
因此把迹算子搬到笔记载体必须先做「逐片截断 + 逐片过桥 + 各片常数求和」的**定量**版本
（`S00_Carrier.lean` 文件末「本文件不负责的部分」第 1–5 条，估计 ~650–1000 行，
且其中第 1 条本身依赖阻塞 1 的面积公式）。这一步未建成。

### 与库内已有版本的关系（供交叉核对，不改变本文件的陈述）

库内已证的迹定理：

* 一般 `k` 的 (1)(2)：`Ch05/S05d_TraceGeneralK.lean` 的 `traceOperatorCore_nonempty_generalK`；
* 一般 `k` 的 (3)：`Ch05/S05r_End.lean` 的 `memWkp0On_iff_traceOperator_eq_zero`
  （输入是 `IsCkBoundary U k` 与笔记 Step 2 引用的曲面面积公式 `SurfaceAreaFormula`）；
* `k = 1` 的无条件版本在 `Trace/TraceKernel.lean`：`traceOperatorData_nonempty`、
  `traceBounded`、`trace_eq_of_contDiff`、`memWkp0On_iff_zeroTrace`。

与笔记的差别只有两处（均为登记项）：`p = ∞` 的 (1)(2) 仍未形式化（阻塞 3）；
(iii) ⊇ 的证明以曲面面积公式为输入（Mathlib v4.36 无此公式，见阻塞 1）。

## 2026-12-06：缺口 2 的 §5.3 基础件（`S05b_Density.lean`）

缺口 2（一般 `k` 的 $C^\infty(\overline U)$ 在 $W^{k,p}(U)$ 中的稠密性）按 §5.3 的证明拆成
下列已证的件（`Ch05/S05b_Density.lean`）：

* `cbJet`：`MemWkpOn` 的一致弱导数射流（含相邻层相容性 `cbJet_step`）；
* `memWkpOn_truncation_general`：一般 `k` 的紧支撑截断 `θu ∈ W^{k,p}(ℝⁿ)`（原文 Step 2 的
  「弱导数零延拓」在 Lean 中的替代，用多指标 Leibniz 公式）；
* `trace_shift_ball_subset`：原文 Step 1 的平移球包含
  `closedBall (x + (L+2)ε a) ε ⊆ U`；
* `iterDeriv_comp_add`、`trace_iterDeriv_mollify_shift`、`trace_eLpNorm_mollify_shift_le`：
  原文 Step 2–3 的「磨光–平移交换」与 `L^p` 误差估计；
* `trace_localApprox_of_shift`：原文 Step 2–3 的局部逼近定理（三项三角不等式），
  已证成：给定截断 `θ` 与位移 `c`，存在光滑 `v` 使各阶导数在局部区域上 `< δ`。

**Step 3 的稠密性**：整条 `C^k(\overline U)` 稠密性由 `Ch05/S04p_Bridge.lean` 的
`cbApprox_of_isC1Boundary_uncond` 无条件给出；本段是它在 §5.3 原路线下的分件。

-/

open MeasureTheory Measure
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. Step 1 的常数 `c_p`（`eq:ch05-证明-常数cp`，LaTeX 第 92–95 行） -/

/-- 笔记的常数 `c_p := 2^((p-1)/p)`（`eq:ch05-证明-常数cp`，第 93 行）。 -/
noncomputable def step1Cp (p : ℝ) : ℝ := 2 ^ ((p - 1) / p)

/-- `c_p > 0`（`1 ≤ p`）。 -/
theorem step1Cp_pos {p : ℝ} (_hp : 1 ≤ p) : 0 < step1Cp p := by
  rw [step1Cp]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- **`c_p^p = 2^{p-1}`**：笔记第 203 行「注意 $c_p^p=2^{p-1}$」，
也是 `eq:ch05-证明-半空间估计` 中 $c_p$ 取 $2^{(p-1)/p}$ 的理由。 -/
theorem step1Cp_rpow {p : ℝ} (hp : 1 ≤ p) : step1Cp p ^ p = 2 ^ (p - 1) := by
  have hp0 : p ≠ 0 := by linarith
  rw [step1Cp, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  field_simp

/-- 笔记第 103 行：「当 $p=1$ 时 $c_1=1$」。 -/
theorem step1Cp_one : step1Cp 1 = 1 := by
  rw [step1Cp]
  norm_num

/-! ## 2. 半空间高阶迹算子的常数（`eq:ch05-证明-半空间迹估计`，LaTeX 第 327–349 行）

第 333–335 行由 Step 1 对每个 $|\alpha|\le m-1$ 求和得到

$$\|(D^\alpha v(\cdot,0))_{|\alpha|\le m-1}\|^p\le c_p^p(n+1)\|v\|^p_{W^{m,p}},$$

第 347 行据此令 $C_m^+:=c_p(n+1)^{1/p}$。 -/

/-- 笔记第 347 行的常数 `C_m^+ = c_p (n+1)^{1/p}`（`n` 为环境维数，即坐标个数 `m+1`）。 -/
noncomputable def step3Cm (p : ℝ) (m : ℕ) : ℝ := step1Cp p * ((m : ℝ) + 1) ^ (1 / p)

/-- **`(C_m^+)^p = c_p^p (n+1) = 2^{p-1}(n+1)`**：`eq:ch05-证明-半空间迹估计`
（第 342–348 行）中常数取 $C_m^+=c_p(n+1)^{1/p}$ 的验证。 -/
theorem step3Cm_rpow {p : ℝ} (hp : 1 ≤ p) (m : ℕ) :
    step3Cm p m ^ p = 2 ^ (p - 1) * ((m : ℝ) + 1) := by
  have hp0 : p ≠ 0 := by linarith
  have hm : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ (1 / p) :=
    Real.rpow_nonneg (by positivity) _
  rw [step3Cm, Real.mul_rpow (le_of_lt (step1Cp_pos hp)) hm, step1Cp_rpow hp,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
  have h1 : (1 / p) * p = 1 := by field_simp
  rw [h1, Real.rpow_one]

/-- `C_m^+ > 0`。 -/
theorem step3Cm_pos {p : ℝ} (hp : 1 ≤ p) (m : ℕ) : 0 < step3Cm p m := by
  rw [step3Cm]
  exact mul_pos (step1Cp_pos hp) (Real.rpow_pos_of_pos (by positivity) _)

/-! ## 3. Step 1 的 Hölder 步（`eq:ch05-证明-半空间逐点` 第二行，LaTeX 第 69–70 行）

笔记对 $x_n>0$ 写
$$\left|\int_0^{x_n}\partial_ng(x',t)\,\mathrm dt\right|^p
\le x_n^{p-1}\int_0^{x_n}|\partial_ng(x',t)|^p\,\mathrm dt .$$
这是有限区间上幂平均（Hölder/Jensen）不等式。下面先把 $x_n$ 记作一般的 `s` 证成。 -/

/-- **区间上的幂平均不等式**（笔记的 Hölder 步）：对连续非负 `h`、`s > 0`、`p ≥ 1`，

`(∫_0^s h)^p ≤ s^(p-1) · ∫_0^s h^p`。

证明：以概率测度 `ν = s⁻¹ · ℒ¹↾(0,s)` 对凸函数 `x ↦ x^p` 用 Jensen 不等式
（`convexOn_rpow` + `ConvexOn.map_integral_le`），再把 `ν` 换回 Lebesgue 积分。 -/
theorem step1_holder_one_dim {p : ℝ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s) {h : ℝ → ℝ}
    (hh : ∀ x, 0 ≤ h x) (hc : Continuous h) :
    (∫ x in (0 : ℝ)..s, h x) ^ p ≤ s ^ (p - 1) * ∫ x in (0 : ℝ)..s, (h x) ^ p := by
  have hle : (0 : ℝ) ≤ s := le_of_lt hs
  have hcp : Continuous fun x => (h x) ^ p :=
    (Real.continuous_rpow_const (q := p)).comp hc
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  set ν : Measure ℝ := (ENNReal.ofReal s)⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) s) with hν
  have hvol : volume (Set.Ioc (0 : ℝ) s) = ENNReal.ofReal s := by
    rw [Real.volume_Ioc, sub_zero]
  have hsne : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hstop : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
  have hν1 : ν Set.univ = 1 := by
    rw [hν, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hvol,
      ENNReal.inv_mul_cancel hsne hstop]
  have hprob : IsProbabilityMeasure ν := ⟨hν1⟩
  have hIcc1 : IntegrableOn h (Set.Icc (0 : ℝ) s) volume :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  have hIcc2 : IntegrableOn (fun x => (h x) ^ p) (Set.Icc (0 : ℝ) s) volume :=
    hcp.continuousOn.integrableOn_compact isCompact_Icc
  have hI1 : Integrable h ν := by
    rw [hν, integrable_smul_measure (ENNReal.inv_ne_zero.mpr hstop)
      (ENNReal.inv_ne_top.mpr hsne)]
    exact hIcc1.mono_set Set.Ioc_subset_Icc_self
  have hI2 : Integrable (fun x => (h x) ^ p) ν := by
    rw [hν, integrable_smul_measure (ENNReal.inv_ne_zero.mpr hstop)
      (ENNReal.inv_ne_top.mpr hsne)]
    exact hIcc2.mono_set Set.Ioc_subset_Icc_self
  have hJ : (∫ x, h x ∂ν) ^ p ≤ ∫ x, (h x) ^ p ∂ν :=
    (convexOn_rpow hp).map_integral_le (Real.continuous_rpow_const (q := p)).continuousOn
      isClosed_Ici (ae_of_all _ fun x => hh x) hI1 hI2
  have hS : ∫ x, h x ∂ν = s⁻¹ * ∫ x in Set.Ioc (0 : ℝ) s, h x := by
    rw [hν, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hle, smul_eq_mul]
  have hT : ∫ x, (h x) ^ p ∂ν = s⁻¹ * ∫ x in Set.Ioc (0 : ℝ) s, (h x) ^ p := by
    rw [hν, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hle, smul_eq_mul]
  rw [hS, hT] at hJ
  -- 记 `I = ∫_{(0,s)} h`、`J = ∫_{(0,s)} h^p`，`hJ : (s⁻¹ I)^p ≤ s⁻¹ J`
  set I : ℝ := ∫ x in Set.Ioc (0 : ℝ) s, h x with hIdef
  set J : ℝ := ∫ x in Set.Ioc (0 : ℝ) s, (h x) ^ p with hJdef
  have hI0 : 0 ≤ I := integral_nonneg fun x => hh x
  have hJ0 : 0 ≤ J := integral_nonneg fun x => Real.rpow_nonneg (hh x) p
  have hsp : (0 : ℝ) < s ^ p := Real.rpow_pos_of_pos hs p
  -- `(s⁻¹ I)^p = (s^p)⁻¹ I^p`
  have hsI : s ^ p * (s⁻¹ * I) ^ p = I ^ p := by
    rw [← Real.mul_rpow (x := s) (y := s⁻¹ * I) (le_of_lt hs) (by positivity)]
    congr 1
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hs), one_mul]
  have hkey : I ^ p ≤ s ^ p * (s⁻¹ * J) := by
    calc I ^ p = s ^ p * (s⁻¹ * I) ^ p := hsI.symm
      _ ≤ s ^ p * (s⁻¹ * J) := mul_le_mul_of_nonneg_left hJ (le_of_lt hsp)
  have hfin : s ^ p * (s⁻¹ * J) = s ^ (p - 1) * J := by
    have hsp1 : s ^ (p - 1) = s ^ p / s := by
      rw [Real.rpow_sub hs p 1, Real.rpow_one]
    rw [hsp1, div_eq_mul_inv]
    ring
  rwa [hfin] at hkey

/-- **笔记的 Hölder 步（字面形式）**：对连续 `f`、`s > 0`、`p ≥ 1`，
`|∫_0^s f|^p ≤ s^(p-1) ∫_0^s |f|^p`。

这是 `eq:ch05-证明-半空间逐点` 第 69–70 行把
`|∫_0^{x_n} ∂_n g|^p` 化为 `x_n^{p-1}∫_0^{x_n}|∂_n g|^p` 的那一步。 -/
theorem step1_holder_one_dim_abs {p : ℝ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : Continuous f) :
    |∫ x in (0 : ℝ)..s, f x| ^ p ≤ s ^ (p - 1) * ∫ x in (0 : ℝ)..s, |f x| ^ p := by
  have hle : (0 : ℝ) ≤ s := le_of_lt hs
  have h1 : |∫ x in (0 : ℝ)..s, f x| ≤ ∫ x in (0 : ℝ)..s, |f x| :=
    intervalIntegral.abs_integral_le_integral_abs hle
  have h2 : |∫ x in (0 : ℝ)..s, f x| ^ p ≤ (∫ x in (0 : ℝ)..s, |f x|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) h1 (le_trans zero_le_one hp)
  refine h2.trans (step1_holder_one_dim hp hs (fun x => abs_nonneg _) hf.abs)

end LeanProject.PDE
