import Mathlib
import MathNote.PDE.WeakDeriv.Sobolev
import MathNote.PDE.WeakDeriv.SobolevBasic
import MathNote.PDE.Holder.Holder
import MathNote.PDE.Extension.Extension
import MathNote.PDE.Approximation.Approximation
import MathNote.PDE.Compactness.Compactness
import MathNote.PDE.AdditionalTopics.AdditionalTopics
import MathNote.PDE.DifferenceQuotient.DifferenceQuotient
import MathNote.PDE.Tools.ScalarChain
import MathNote.PDE.TimeCalculus.OtherSpaces
import MathNote.PDE.Fourier.Fourier
import MathNote.PDE.Fourier.FourierAlgebra
import MathNote.PDE.Inequalities.SobolevInequality
import MathNote.PDE.Approximation.HEqualsW
import MathNote.PDE.Ch05.S08j_BallHardy

/-!
# 习题（§10）

对应 LaTeX：`Chapter-05/section-10.tex`（`section:ch05-习题`）的 **16 个** `\item`
（本文件按 15 组组织：第 15、16 项合并为「习题 15(a)(b)」）。

每题给出一个 Lean 定理（或若干定理），尽量保持与 LaTeX 陈述一致。
本题解的通用假设：`U` 是 `ℝⁿ` 的开子集，`∂U` 光滑。

* 习题 1：Hölder 范数插值不等式
* 习题 2：正方形上的分段线性函数属于 `W^{1,p}` 的 `p` 范围
* 习题 3：`V ⊂⊂ U` 上的截断函数的磨光构造
* 习题 4：用 Gauss--Green 定理导出的迹不等式
* 习题 5：`L^p(U)` 中「典型」函数没有迹
* 习题 6：`‖Du‖_{L²} ≤ C‖u‖^{\frac{1}{2}}‖D²u‖^{\frac{1}{2}}`
* 习题 7：`L^p` 与 `L^{2p}`/`L^∞` 版本的插值不等式
* 习题 8：差商 `L¹` 有界不蕴含 `W^{1,1}`
* 习题 9：`W^{1,∞}(U)` 不必 Lipschitz
* 习题 10：`log log(1 + 1/|x|) ∈ W^{1,n}`
* 习题 11：零集测度为正时的 Poincaré 型不等式
* 习题 12：Hardy 不等式（`n ≥ 3`，`H¹(ℝⁿ)` 版本）
* 习题 13：`|u|, u⁺, u⁻ ∈ W^{1,p}`
* 习题 14：`Du = 0` a.e. 于 `{u = 0}`（习题 13 另一证明的思路）
* 习题 15：`H^s`（`s > n/2`）嵌入 `L^∞` 与 `H^s` 是代数

## 状态

各习题的完成情况见各节与各定理 docstring；本章环境 ↔ 主声明的对应与核验见
`Ch05/ENV_AUDIT.md`。

其中习题 2（`exercise2_square_pyramid`）的证明依赖
`DifferenceQuotient.hasWeakDeriv_fderiv_of_lipschitzOn`（本文件因此新增了
`import MathNote.PDE.DifferenceQuotient`）：金字塔函数
`x ↦ 1 - max_i |x_i|` 是 1-Lipschitz 的，故其弱导数存在且由几乎处处经典导数
给出；再用 `‖fderiv u‖ ≤ 1` 得弱导数在单位球上本质有界。

习题 4 已做成**真定理**（$1\le p\le\infty$）：`exercise4_traceBounded` 把 $\sigma$、$T$
实例化为库内的 `traceSurfaceMeasure`、`traceOperator`，对 $1\le p<\infty$ 证出
$\|Tu\|_{L^p(\sigma)}\le C\|u\|_{W^{1,p}(U)}$（走迹定理，不是 $\boldsymbol{\alpha}\cdot$Gauss--Green）；
$p=\infty$ 分支由 **`AdditionalTopics/ExercisesTrace.lean` 的
`exercise4_traceBounded_top`** 给出（独立的 $L^\infty$ 迹估计，不需要面积公式）。
原来那个对任意 $(\sigma,T)$ 为假的示意性 `def` 已删除。
**习题原要求的 $\boldsymbol{\alpha}\cdot$Gauss--Green 新证明仍未形式化**：它需要
$\sigma$-形式的 $\mathrm{C}^1$ 区域散度定理，而库内 `bnd_domain_divergence` 只给图形参数化
（向量测度）形式；转回 $\sigma$-形式需要 `Trace/AreaFormula.lean` 的
`bndAreaFormulaHolds`（仍是 `Prop`，Mathlib 无一般 $\mathrm{C}^1$ 映射的 Hausdorff 面积公式）。
详见习题 4 的 docstring。

习题 11 本轮升级为**强形式**：右端只含梯度项 `weakGradENormLoc 2 B u`（即
`∑_i ‖D_i u‖_{L²(B)}`），不再含 `‖u‖_{L²}`；证明用珠上均值 Poincaré
（`Ch05/S08j_BallHardy.lean` 的 `ch05_ballPoincareInequality`，本文件因此新增了
`import MathNote.PDE.Ch05.S08j_BallHardy`；该模块不 import 本文件，无循环）
加零集均值论证。旧的弱形式（右端是完整 `wkpENorm`，`C = 1`）已被取代。

**范围说明（§10 与 §11）**：`section-10.tex` 不是空文件——它是 `section:ch05-习题`
下一个含 16 个 `\item` 的 `enumerate`（第 15、16 项对应本文件的「习题 15(a)(b)」）。
由于没有 `theorem`/`proposition` 等 statement 环境，`Ch05/ENV_AUDIT.md` v4 将 §10
记为「0 个环境」，这 16 题**不在**全章 112 个环境台账内（`section-11.tex` 才是空文件，
8 行、仅导言）。因此本文件的习题形式化属**台账之外**的附加内容：已证的照旧保留。
就本轮而言：习题 11 已证成（强形式）；习题 4 证成了结论（$1\le p\le\infty$、库内
$(\sigma,T)$；$p=\infty$ 分支见 `ExercisesTrace.exercise4_traceBounded_top`）但未走
Gauss--Green 路线，$\boldsymbol{\alpha}\cdot$Gauss--Green 仍缺；
习题 5 仍为示意性 `def`（缺边界面测度下界 + $L^p$ 算子框架）。
各自的缺口与估计行数见 docstring。

**标量链式法则已建成（本轮）**：`ScalarChain.lean` 现在**可以编译**
（`lake build MathNote.PDE.ScalarChain` 成功），
主定理为

`hasWeakDeriv_comp_scalar : HasWeakDeriv u g i → ContDiff ℝ 1 F → F 0 = 0 →
  (∀ t, |F' t| ≤ C) → (∀ t, HasDerivAt F (F' t) t) →
  HasWeakDeriv (fun x => F (u x)) (fun x => F' (u x) * g x) i`

（`u`、`g` 只需**局部可积**，与 Evans §5.2 定理 3 的标量特化一致）。
性能瓶颈的解决办法：把磨光序列 `τ : ℕ → {ε // 0 < ε}` 作为**自由变量**传给辅助引理
`hasWeakDeriv_comp_scalar_of_memLp_aux`，使 `mollify (τ k).1 (τ k).2` 的 `whnf`
停在投影上，不再展开证明项；具体序列 `scalarChainTau` 只在最后一处实例化一次。

本轮由此闭合 **习题 13(a)(b)**（见 `exercise13a_abs_memWkp` /
`exercise13b_posPart_memWkp` 及辅助引理 `hasWeakDeriv_of_tendsto_scalar`：
把 `F_δ(t) = √(t²+δ²) − δ` 代入链式法则后对 `δ → 0` 用两次控制收敛）。

下列各条曾长期未证，其缺口与本轮（2026-11-28）的解决情况逐一记录如下（详见各定理 docstring）：

* **习题 6**（`exercise6_gradient_interpolation`，`‖Du‖_{L²} ≤ C‖u‖^{\frac{1}{2}}‖D²u‖^{\frac{1}{2}}`）：
  **本轮已闭合**。核心是二阶分部积分 `∫_U D^i u · D^i u = -∫_U u · D^i D^i u`：
  用 `MemWkp0On` 定义中自带的试验函数列（`W^{1,2}` 收敛）配合 `h2` 给出的二阶
  弱导数取极限即可，**不需要** `C_c^∞` 在 `W^{2,2}` 范数下的稠密性
  （即不需要 `Approximation.exists_contDiff_approx_memWkp`）。
  辅助引理：`exercise6_hasWeakDeriv_integral`（限制测度上的分部积分）、
  `exercise6_tendsto_integral_mul`（`L²` 收敛 ⟹ 积分收敛，Hölder）、
  `exercise6_ibp`（二阶分部积分）、`exercise6_l2_interp`（`L²` 插值，
  含 `ℝ≥0∞`/rpow 记账）。
* **习题 10**（`exercise10_loglog_memWkp`）：**本轮已闭合**。
  `u = log log(1+1/|x|) ∈ W^{1,n}(B)`，显式弱导数
  `exercise10_g i x = -x_i/(‖x‖²(‖x‖+1)log(1+1/‖x‖))`。
  * **`L^n` 可积性（原先的真正缺口）**用**二进壳分解**绕过极坐标：
    `exercise10_shell k = B(0,2^{-k}) \ B(0,2^{-(k+1)})`，壳上
    `|∇u| ≲ 2^{k+3}/(k+1)`、`|B(0,2^{-k})| ≍ 2^{-kn}`，故每壳
    `≲ 1/(k+1)^n`，`n > 1` 时 `∑(k+1)^{-n} < ∞`；工具引理
    `exercise10_lintegral_ball_le_tsum`（`lintegral_iUnion` + 球体积公式），
    覆盖引理 `exercise10_ball_sdiff_subset_iUnion_shell`（用 `Nat.find`）。
  * `|u|^n` 那一半不需要壳：球内 `|u| ≲ ‖x‖^{-\frac{1}{2}}`，走
    `integrableOn_ball_of_norm_le_rpow`（`exercise10_u_bound`：
    `|log log(1+1/r)| ≤ 4(√r + 1/√r)`，含 `log t ≤ 2√t` 等一元估计）。
  * 弱导数恒等式走与 `SobolevBasic.radial_hasWeakDeriv` 相同的模板：
    光滑核 `K_ε(x) = log log(1 + (‖x‖²+ε²)^{-\frac{1}{2}})`
    （`exercise10_contDiff_K`、导数公式 `exercise10_iterDeriv_K`），
    对 `ε → 0` 两次控制收敛
    （左端支配 `(|u|+C_R)|∂_iφ|`，`exercise10_K_abs_le`；右端支配
    `‖x‖^{-1}|φ|`，`exercise10_iterDeriv_K_abs_le`）。
* **习题 12**（`exercise12_hardy`）：**本轮已闭合**（全空间 `ℝⁿ`、`p = 2`、`n ≥ 3`）。
  路线：`H = W`（`HEqualsW.hw_memWkp0On_of_memWkpOn_univ`）→ 试验函数逼近
  （`MemWkp0On.exists_testFunction_approx`）→ 对每个试验函数用
  `Hardy.hardySharp_contDiff_of_hasCompactSupport`（全空间最优 Hardy，无需支集假设）
  → Fatou 取极限。辅助引理见 `exercise12_clm_norm_sq_eq_sum`、
  `exercise12_integrable_div_norm_sq`、`exercise12_enorm_sq`、
  `exercise12_lintegral_norm_fderiv_sq`、`exercise12_tendsto_sq_zero`、
  `exercise12_add_sq_le`。
* **习题 13(a)(b)**：**本轮已闭合**（原先缺的正是上面的标量链式法则）。
  13(a) 取 `F_δ(t) = √(t²+δ²) − δ`，`F_δ'(t) = t/√(t²+δ²)`，
  `|F_δ'| ≤ 1`、`|F_δ t| ≤ |t|`、`F_δ t → |t|`、`F_δ' t → t/|t|`（`t=0` 时为 `0`）；
  由 `hasWeakDeriv_of_tendsto_scalar` 得 `|u|` 的弱导数为 `u/|u|·g`。
  13(b) 由 `u⁺ = (u+|u|)/2`、`u⁻ = (|u|−u)/2` 与 `MemWkpOn.add/const_mul` 得到。
* **习题 13(c)**（`Du = 0` a.e. 于 `{u = 0}`）：**本轮已闭合**。取
  `F_δ(t) = t³/(3(t²+δ²))`（`F_δ(0)=0`、`|F_δ t| ≤ |t|`、
  `F_δ' = t²(t²+3δ²)/(3(t²+δ²)²) ∈ [0, 3/8]`、`F_δ t → t/3`、
  `F_δ' t → 1/3`（`t ≠ 0`）/ `0`（`t = 0`）），用链式法则 +
  `hasWeakDeriv_of_tendsto_scalar` 得
  `HasWeakDeriv (u/3) (1_{u≠0}/3 · g) i`；与 `hu.const_mul (1/3)` 用弱导数唯一性
  `HasWeakDeriv.ae_eq` 比较得 `g = 0` a.e. 于 `{u = 0}`。收尾用
  `ae_restrict_iff'₀`（`{u=0}` 只是零可测）与 `Measure.restrict_mono`（`U` 未必可测）。
  注：习题 14（`exercise14_truncation_argument`）由本题直接转述。
* **习题 15(a)**（`H^s ⊆ L^∞`）：已在 `Fourier.lean` 中以 `exercise15a_hs_embeds_Linfty` 证明。
  原陈述以参数 `𝓕` 与公理化的 `IsFourierTransform` 为框架，且 `∃ C` 与 `u` 无关不可能成立；
  现已按 `TODO(statement fixed)` 改用 `Real.fourierIntegral`，并补上 `u ∈ L¹`、`u` 连续两个假设。
* **习题 15(b)**（`H^s` 是 Sobolev 代数）：已在 `FourierAlgebra.lean` 中证明（主定理 `fs_hs_mul`）。
  原陈述的两条 `IsFourierTransform` 公理不涉及 `𝓕(u·v)`，推不出结论；本文件只保留改述后的陈述并转调。
-/

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 习题 1：Hölder 范数插值 -/

/-- **习题 1**：H"older 指数的单调性（插值不等式的一半）。

`0 < β ≤ γ ≤ 1` 且 `U` 有界时，`C^{0,γ}(U) ⊆ C^{0,β}(U)`。
严格的插值不等式
`[u]_{γ} ≤ [u]_{β}^{(1-γ)/(1-β)} [u]_{1}^{(γ-β)/(1-β)}`
可由 `holderSeminorm` 的 `ℝ≥0∞` 幂表达。 -/
theorem exercise1_holder_mono [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {β γ : ℝ} (hβ : 0 < β) (hβγ : β ≤ γ) (hUb : Bornology.IsBounded U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : HolderOn U γ u) : HolderOn U β u := by
  obtain ⟨C, hC, hb⟩ := hu
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mp hUb
  -- `U` 含于闭球 `closedBall 0 R`，故 `U` 中两点的距离不超过 `2 * max R 1`
  have hRnorm : ∀ x ∈ U, ‖x‖ ≤ max R 1 := by
    intro x hx
    have h := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact le_trans h (le_max_left _ _)
  refine ⟨C * (2 * max R 1) ^ (γ - β), ?_, ?_⟩
  · have h0 : (0 : ℝ) ≤ 2 * max R 1 := by
      have : (1 : ℝ) ≤ max R 1 := le_max_right _ _
      linarith
    exact mul_nonneg hC (Real.rpow_nonneg h0 _)
  · intro x hx y hy
    have hd : ‖x - y‖ ≤ 2 * max R 1 := by
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ 2 * max R 1 := by
              have h1 := hRnorm x hx
              have h2 := hRnorm y hy
              linarith
    rcases eq_or_ne x y with rfl | hxy
    · have h1 : |u x - u x| = 0 := by rw [sub_self, abs_zero]
      have h2 : ‖x - x‖ = 0 := by rw [sub_self, norm_zero]
      rw [h1, h2, Real.zero_rpow hβ.ne']
      simp
    · have hdpos : 0 < ‖x - y‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        exact hxy
      have hsplit : ‖x - y‖ ^ γ = ‖x - y‖ ^ (γ - β) * ‖x - y‖ ^ β := by
        rw [← Real.rpow_add hdpos]
        ring_nf
      calc |u x - u y| ≤ C * ‖x - y‖ ^ γ := hb x hx y hy
        _ = C * (‖x - y‖ ^ (γ - β) * ‖x - y‖ ^ β) := by rw [hsplit]
        _ ≤ C * ((2 * max R 1) ^ (γ - β) * ‖x - y‖ ^ β) := by
              refine mul_le_mul_of_nonneg_left ?_ hC
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (norm_nonneg _) hd (by linarith))
                (Real.rpow_nonneg (norm_nonneg _) _)
        _ = C * (2 * max R 1) ^ (γ - β) * ‖x - y‖ ^ β := by ring

/-! ## 习题 2：分段线性函数 -/

/-- 金字塔函数 `x ↦ 1 - max_i |x_i|` 是 `1`-Lipschitz 的。 -/
theorem pyramid_lipschitz [NeZero n] (x y : EuclideanSpace ℝ (Fin n)) :
    |(1 - (⨆ i : Fin n, |x i|)) - (1 - (⨆ i : Fin n, |y i|))| ≤ 1 * ‖x - y‖ := by
  have hbd : ∀ z : EuclideanSpace ℝ (Fin n), BddAbove (Set.range fun i : Fin n => |z i|) :=
    fun z => Set.finite_range _ |>.bddAbove
  have key : ∀ z w : EuclideanSpace ℝ (Fin n),
      (⨆ i : Fin n, |z i|) ≤ (⨆ i : Fin n, |w i|) + ‖z - w‖ := by
    intro z w
    refine ciSup_le (fun i => ?_)
    have h2 : |z i - w i| ≤ ‖z - w‖ := by
      have h3 := PiLp.norm_apply_le (p := 2) (x := z - w) i
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using h3
    have h4 : |w i| ≤ ⨆ j : Fin n, |w j| := le_ciSup (hbd w) i
    calc |z i| = |w i + (z i - w i)| := by ring_nf
      _ ≤ |w i| + |z i - w i| := abs_add_le _ _
      _ ≤ (⨆ j : Fin n, |w j|) + ‖z - w‖ := by linarith
  have h1 : (⨆ i : Fin n, |x i|) - (⨆ i : Fin n, |y i|) ≤ ‖x - y‖ := by
    linarith [key x y]
  have h2 : (⨆ i : Fin n, |y i|) - (⨆ i : Fin n, |x i|) ≤ ‖x - y‖ := by
    have h3 := key y x
    rw [norm_sub_rev] at h3
    linarith
  have h4 : |(⨆ i : Fin n, |x i|) - (⨆ i : Fin n, |y i|)| ≤ ‖x - y‖ := by
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have h5 : (1 - (⨆ i : Fin n, |x i|)) - (1 - (⨆ i : Fin n, |y i|)) =
      (⨆ i : Fin n, |y i|) - (⨆ i : Fin n, |x i|) := by ring
  rw [h5]
  calc |(⨆ i : Fin n, |y i|) - (⨆ i : Fin n, |x i|)| ≤ ‖x - y‖ := by
        rw [abs_sub_comm]; exact h4
    _ = 1 * ‖x - y‖ := by ring

/-- 金字塔函数可测。 -/
theorem pyramid_aestronglyMeasurable [NeZero n]
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => 1 - (⨆ i : Fin n, |x i|)) μ := by
  have h1 : Measurable fun x : EuclideanSpace ℝ (Fin n) => (⨆ i : Fin n, |x i|) := by
    refine Measurable.iSup (fun i => ?_)
    exact ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) => x i)).measurable.abs
  exact (measurable_const.sub h1).aestronglyMeasurable

/-- 金字塔函数在开单位球内的界。 -/
theorem pyramid_bound [NeZero n] {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    ‖(1 : ℝ) - (⨆ i : Fin n, |x i|)‖ ≤ 1 := by
  have hbd : BddAbove (Set.range fun i : Fin n => |x i|) := Set.finite_range _ |>.bddAbove
  have hle : (⨆ i : Fin n, |x i|) ≤ ‖x‖ := by
    refine ciSup_le (fun i => ?_)
    have h3 := PiLp.norm_apply_le (p := 2) (x := x) i
    simpa [Real.norm_eq_abs] using h3
  have hnn : (0 : ℝ) ≤ ⨆ i : Fin n, |x i| := le_trans (abs_nonneg _) (le_ciSup hbd 0)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- **习题 2**：正方形上的「金字塔」函数。

`u(x) = 1 - max(|x₁|, |x₂|)` 在 `U = (-1,1)²` 上属于 `W^{1,p}(U)` 当且仅当 `1 ≤ p < ∞`；
在 `p = ∞` 时不是 Lipschitz 的（在棱线上梯度不连续）。 -/
theorem exercise2_square_pyramid [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    MemWkpOn p 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun x => 1 - (⨆ i : Fin n, |x i|)) := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        (isCompact_closedBall _ _).measure_lt_top⟩
  have hloc : ∀ x : EuclideanSpace ℝ (Fin n), ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε,
        |(1 - (⨆ i : Fin n, |y i|)) - (1 - (⨆ i : Fin n, |z i|))| ≤ C * ‖y - z‖ := by
    intro x
    exact ⟨1, one_pos, 1, zero_le_one, fun y _ z _ => pyramid_lipschitz y z⟩
  have hmem_u : MemLp (fun x : EuclideanSpace ℝ (Fin n) => 1 - (⨆ i : Fin n, |x i|)) p
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    refine MemLp.of_bound pyramid_aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact pyramid_bound hx
  have hmem_g : ∀ i : Fin n,
      MemLp (fun x => (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => 1 - (⨆ j : Fin n, |y j|)) x)
        (EuclideanSpace.single i 1)) p
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    intro i
    have hmeas : AEStronglyMeasurable
        (fun x => (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => 1 - (⨆ j : Fin n, |y j|)) x)
          (EuclideanSpace.single i 1))
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
      (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable
    refine MemLp.of_bound hmeas 1 ?_
    filter_upwards with x
    have hnorm : ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => 1 - (⨆ j : Fin n, |y j|)) x‖ ≤ 1 := by
      refine norm_fderiv_le_of_lip' (𝕜 := ℝ) (C := 1) zero_le_one ?_
      filter_upwards with y
      exact pyramid_lipschitz y x
    calc ‖(fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => 1 - (⨆ j : Fin n, |y j|)) x)
          (EuclideanSpace.single i 1)‖
        ≤ ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => 1 - (⨆ j : Fin n, |y j|)) x‖ *
            ‖EuclideanSpace.single i (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => 1 - (⨆ j : Fin n, |y j|)) x‖ := by
          rw [PiLp.norm_single, norm_one, mul_one]
      _ ≤ 1 := hnorm
  intro is his
  match is, his with
  | [], _ => exact ⟨_, rfl, hmem_u⟩
  | [i], _ =>
      exact ⟨_, ⟨_, rfl, hasWeakDeriv_fderiv_of_lipschitzOn hloc i⟩, hmem_g i⟩
  | _ :: _ :: _, hh => exact absurd hh (by simp)

/-! ## 习题 3：截断函数 -/

/-- **辅助引理**（习题 3 的局部构造）：开集 `s` 中每一点 `y` 都有一个光滑「bump」，
它在一个以 `y` 为心、半径 `r > 0` 的闭球上恒等于 `1`，支撑含于 `s`，取值于 `[0,1]`。 -/
theorem exercise3_bump_of_mem_open {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hso : IsOpen s) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ s) :
    ∃ (g : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ), 0 < r ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧ HasCompactSupport g ∧ tsupport g ⊆ s ∧
      (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧ ∀ x ∈ Metric.closedBall y r, g x = 1 := by
  obtain ⟨ε, hε, hεs⟩ := (Metric.isOpen_iff.mp hso) y hy
  let f : ContDiffBump y := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  refine ⟨f, ε / 4, by linarith, ContDiffBump.contDiff f, ContDiffBump.hasCompactSupport f,
    ?_, ?_, ?_, ?_⟩
  · have hts : tsupport f = Metric.closedBall y (ε / 2) := ContDiffBump.tsupport_eq f
    rw [hts]
    exact (Metric.closedBall_subset_ball (by linarith)).trans hεs
  · exact fun x => ContDiffBump.nonneg f (x := x)
  · exact fun x => ContDiffBump.le_one f (x := x)
  · intro x hx
    exact ContDiffBump.one_of_mem_closedBall f hx

/-- **习题 3**：`V ⊂⊂ U` 时存在截断函数 `ζ ∈ C_c^∞(U)`，`ζ ≡ 1` 于 `V`。 -/
theorem exercise3_cutoff [NeZero n] {U V : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (hVo : IsOpen V) (hVU : closure V ⊆ U) (hVb : Bornology.IsBounded V) :
    ∃ ζ : EuclideanSpace ℝ (Fin n) → ℝ,
      TestFunction U ζ ∧ (∀ x ∈ V, ζ x = 1) ∧ (∀ x, 0 ≤ ζ x) ∧ (∀ x, ζ x ≤ 1) := by
  classical
  -- `V` 有界，故 `closure V` 紧
  have hKc : IsCompact (closure V) := by
    rw [Metric.isCompact_iff_isClosed_bounded]
    exact ⟨isClosed_closure, hVb.closure⟩
  -- 对每一点取一个 bump
  have hex : ∀ y : (closure V), ∃ (g : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ), 0 < r ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧ ∀ x ∈ Metric.closedBall (y : EuclideanSpace ℝ (Fin n)) r,
        g x = 1 :=
    fun y => exercise3_bump_of_mem_open hUo (hVU y.2)
  choose g r hpos hcd hcs hts hnn hle hone using hex
  -- `closure V` 被 `{ball y (r y)}` 覆盖
  have hcov : closure V ⊆ ⋃ y : (closure V), Metric.ball (y : EuclideanSpace ℝ (Fin n)) (r y) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hpos ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover
    (fun y : (closure V) => Metric.ball (y : EuclideanSpace ℝ (Fin n)) (r y))
    (fun _ => Metric.isOpen_ball) hcov
  -- 截断乘积 `∏ (1 - g y)` 的界
  have hprod : ∀ (s : Finset (closure V)) (x : EuclideanSpace ℝ (Fin n)),
      (0 : ℝ) ≤ ∏ y ∈ s, (1 - g y x) ∧ (∏ y ∈ s, (1 - g y x)) ≤ 1 := by
    intro s x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have h1 : (0 : ℝ) ≤ 1 - g a x := by linarith [hle a x]
        have h2 : (1 : ℝ) - g a x ≤ 1 := by linarith [hnn a x]
        refine ⟨mul_nonneg h1 ih.1, ?_⟩
        calc (1 - g a x) * ∏ y ∈ s, (1 - g y x) ≤ 1 * (∏ y ∈ s, (1 - g y x)) :=
              mul_le_mul_of_nonneg_right h2 ih.1
          _ = ∏ y ∈ s, (1 - g y x) := one_mul _
          _ ≤ 1 := ih.2
  -- 乘积光滑
  have hcont : ∀ (s : Finset (closure V)),
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ∏ y ∈ s, (1 - g y x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const (c := (1 : ℝ))
    | insert a s ha ih =>
        have hfun : (fun x : EuclideanSpace ℝ (Fin n) => ∏ y ∈ insert a s, (1 - g y x))
            = fun x => (1 - g a x) * ∏ y ∈ s, (1 - g y x) := by
          funext x
          rw [Finset.prod_insert ha]
        rw [hfun]
        exact (contDiff_const.sub (hcd a)).mul ih
  -- 支撑落在有限个 bump 的支撑之并中
  have hsupp : Function.support (fun x => 1 - ∏ y ∈ t, (1 - g y x))
      ⊆ ⋃ y ∈ t, tsupport (g y) := by
    intro x hx
    by_contra hcon
    have hzero : ∀ y ∈ t, g y x = 0 := by
      intro y hyt
      by_contra hgy
      have hmem : x ∈ tsupport (g y) :=
        subset_tsupport (g y) (by simpa [Function.mem_support] using hgy)
      exact hcon (Set.mem_iUnion₂.mpr ⟨y, hyt, hmem⟩)
    refine hx ?_
    have hP : (∏ y ∈ t, (1 - g y x)) = 1 :=
      Finset.prod_eq_one fun y hyt => by rw [hzero y hyt]; ring
    show 1 - ∏ y ∈ t, (1 - g y x) = 0
    rw [hP]
    ring
  have hclosed : IsClosed (⋃ y ∈ t, tsupport (g y)) :=
    t.finite_toSet.isClosed_biUnion (fun y _ => isClosed_tsupport (g y))
  have hK : IsCompact (⋃ y ∈ t, tsupport (g y)) :=
    t.finite_toSet.isCompact_biUnion (fun y _ => hcs y)
  refine ⟨fun x => 1 - ∏ y ∈ t, (1 - g y x), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact contDiff_const.sub (hcont t)
  · exact HasCompactSupport.of_support_subset_isCompact hK hsupp
  · exact (closure_minimal hsupp hclosed).trans (Set.iUnion₂_subset fun y _ => hts y)
  · intro x hx
    have hxK : x ∈ closure V := subset_closure hx
    obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (ht hxK)
    have hgy : g y x = 1 := hone y x (Metric.ball_subset_closedBall hxy)
    have hP : (∏ y ∈ t, (1 - g y x)) = 0 := Finset.prod_eq_zero hyt (by rw [hgy]; ring)
    show 1 - ∏ y ∈ t, (1 - g y x) = 1
    rw [hP]
    ring
  · intro x
    exact sub_nonneg.mpr (hprod t x).2
  · intro x
    exact sub_le_self _ (hprod t x).1

/-! ## 习题 4：迹不等式（Gauss--Green） -/

/-- **习题 4**（`section-10.tex` 第 30–34 行，`enumerate` 第 4 项）

笔记原文：
> 设 $U$ 有界，且存在光滑向量场 $\boldsymbol{\alpha}$，使沿 $\partial U$ 有
> $\boldsymbol{\alpha}\cdot\boldsymbol{\nu}\geqslant 1$，其中 $\boldsymbol{\nu}$ 如常表示单位外法向。
> 设 $1\leqslant p<\infty$。对 $\int_{\partial U}|u|^{p}\boldsymbol{\alpha}\cdot\boldsymbol{\nu}\,\mathrm{d}S$
> 应用 Gauss--Green 定理，导出迹不等式
> $$\int_{\partial U}|u|^{p}\,\mathrm{d}S\leqslant C\int_{U}|Du|^{p}+|u|^{p}\,\mathrm{d}x$$
> 的一个新证明，对一切 $u\in C^{1}(\overline{U})$ 成立。

**结论已对 $1\le p\le\infty$ 证成，但走的路不是习题要求的 Gauss--Green**：
下方 `exercise4_traceBounded` 把 $\sigma$、$T$ 实例化为库内的 `traceSurfaceMeasure`、
`traceOperator`，给出 $\|Tu\|_{L^p(\sigma)}\le C\|u\|_{W^{1,p}(U)}$（$1\le p<\infty$），
走的是**迹定理**而非 $\boldsymbol{\alpha}\cdot$Gauss--Green；
$p=\infty$ 分支由 `AdditionalTopics/ExercisesTrace.lean` 的
**`exercise4_traceBounded_top`** 给出：迹算子 `ex4Trace` 取 $u$ 的连续代表元、在边界点上
取该代表元沿 $U$ 的上极限，满足 $\|Tu\|_{L^\infty(\sigma)}\le\|u\|_{W^{1,\infty}(U)}$，
且 $u\in C^1(\overline U)$ 时 $Tu=u|_{\partial U}$（$\sigma$-a.e.）；
该分支是逐点估计，不需要面积公式。

**未做的部分与原因**：

1. **习题要求的 $\boldsymbol{\alpha}\cdot$Gauss--Green 新证明**：笔记要证的是
   $\int_{\partial U}|u|^p\,\mathrm{d}S
   \le \int_{\partial U}|u|^p\boldsymbol{\alpha}\cdot\boldsymbol{\nu}\,\mathrm{d}S
   = \int_U \operatorname{div}(|u|^p\boldsymbol{\alpha})\,\mathrm{d}x
   \le C\int_U(|Du|^p+|u|^p)$。
   第一步用 $\boldsymbol{\alpha}\cdot\boldsymbol{\nu}\ge1$，中间一步是
   **$\sigma$-形式的 $\mathrm{C}^1$ 区域散度定理**
   $\int_U \operatorname{div}v\,\mathrm{d}x=\int_{\partial U}v\cdot\boldsymbol{\nu}\,\mathrm{d}S$。
   库内 `Trace/DomainDivergence.lean` 的 `bnd_domain_divergence` **已证明**散度定理的
   **图形参数化（向量测度）形式**：右端写成
   $\sum_k\int \theta_k(\Phi_k y)\,u(\Phi_k y)\,\llangle v,N_k y\rrangle\,\mathrm{d}y$。
   把它换回 $\int_{\partial U}v\cdot\boldsymbol{\nu}\,\mathrm{d}S$ 需要**图形面积公式**
   $\sum_k(\Phi_k)_*(\theta_k\|N_k\|\mathcal{L}^n)=\mathcal{H}^{n-1}\llcorner\partial U$；
   而 `Trace/AreaFormula.lean` 中 `bndAreaFormulaHolds` 仍是 `Prop`
   （Mathlib v4.36 没有一般 $\mathrm{C}^1$ 映射的 Hausdorff 面积公式）。
   故这一条**受面积公式限制**无法在此闭合，估计 500–1000 行
   （含面积公式本身）。
2. 本条不把「$\mathrm{C}^1$ 区域散度定理」加进假设：那会把笔记的定理变成条件命题。 -/
theorem exercise4_traceBounded [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsC1Boundary U)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (h : MemWkpOn p 1 U u),
      eLpNorm (traceOperator (p := p) (k := 1) (U := U)
          ⟨le_rfl, hUo, hUb, isC1Boundary_to_traceIsC1Boundary hUo hC1, hp1⟩ rfl hptop u [])
          p (traceSurfaceMeasure U) ≤ ENNReal.ofReal C * wkpENorm p 1 U u h := by
  classical
  set H : traceHyp p 1 U :=
    ⟨le_rfl, hUo, hUb, isC1Boundary_to_traceIsC1Boundary hUo hC1, hp1⟩ with hH
  obtain ⟨C, hCtop, hC⟩ := traceBounded (p := p) (k := 1) (U := U) H rfl hptop
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun u h => ?_⟩
  have h1 := hC u h
  rw [traceTupleENorm_one] at h1
  rwa [← ENNReal.ofReal_toReal hCtop.ne] at h1

/-! ## 习题 5：`L^p` 中没有迹 -/

/-- **习题 5**（`section-10.tex` 第 36–40 行，`enumerate` 第 5 项）

笔记原文：
> 设 $U$ 有界，边界为 $C^{1}$。证明 $L^{p}(U)$（$1\leqslant p<\infty$）中一个"典型"的
> 函数 $u$ 在 $\partial U$ 上没有迹。更确切地说，证明不存在有界线性算子
> $$T:L^{p}(U)\to L^{p}(\partial U)$$
> 使每当 $u\in C(\overline{U})\cap L^{p}(U)$ 时 $Tu=u|_{\partial U}$。

**状态：未证，仍是示意性 `def`。** 本 `def` 中 `σ`、`T` 是任意输入，`U`
也不带「有界 + `C¹` 边界」假设；取 `σ = 0` 时命题为假。因此它不能作为定理陈述。

**缺什么**（按依赖排序）：

1. **边界曲面测度的下界**：反证要用一列
   $u_\varepsilon(x)=\varphi((x-x_0)/\varepsilon)$（$x_0\in\partial U$、$\varphi\in C_c^\infty$、
   $\varphi(x_0)\ne0$），需要 $\sigma(\partial U\cap B(x_0,\varepsilon))\ge c\,\varepsilon^{n-1}$
   （$\sigma$ = `traceSurfaceMeasure U`，`Trace/TraceBase.lean:90`）。库内只有**上界**
   （`traceSurfaceMeasure_compact_le`、`traceSurfaceMeasure_lt_top_of_isCompact`），
   没有下界；下界等价于图形面积公式的 Jacobian 下界估计，
   与习题 4 同源，受 `Trace/AreaFormula.lean` 的
   `bndAreaFormulaHolds : Prop` 限制。
2. **$L^p(U)$ 上有界线性算子的形式化框架**：`T` 定义在 `L^p` 的等价类上
   （本库 `MemLp` / `eLpNorm` 是函数层面的，商空间 `Lp` 另有一套 API），
   「$Tu=u|_{\partial U}$ 对一切 $u\in C(\overline{U})\cap L^p(U)$」要在商空间上表述。
3. 把上面两条接起来（线性 + 有界 $\Rightarrow$ 与 $\varepsilon^{-1/p}\to\infty$ 矛盾）。

**为什么必需**：$\varepsilon$-族论证的全部内容就是「$|u_\varepsilon|$ 的边界质量
与内部质量之比随 $\varepsilon\to0$ 发散」，这正是曲面测度按
$\varepsilon^{n-1}$ 缩放的定量事实；没有它，结论「不存在有界迹算子」无从谈起。

**估计**：1 约 200–400 行（需先证面积公式的一小块），2 约 150 行，
3 约 50 行；合计 400–600 行。 -/
def exercise5_noTraceOnLp [NeZero n] (U : Set (EuclideanSpace ℝ (Fin n)))
    (σ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ¬ ∃ (T : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ) (C : ℝ),
      0 ≤ C ∧
      (∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        TestFunction Set.univ u → T u = u) ∧
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        eLpNorm (T u) 2 σ ≤ ENNReal.ofReal C * eLpNorm u 2 (volume.restrict U)

/-! ## 习题 6：`‖Du‖_{L²}` 插值 -/

/-- 若函数在 `U` 外恒为零，则全空间积分等于限制到 `U` 的积分。 -/
theorem exercise6_integral_eq_integral_restrict {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUm : MeasurableSet U) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ x ∉ U, f x = 0) :
    ∫ x, f x = ∫ x, f x ∂(volume.restrict U) := by
  rw [← integral_indicator hUm]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hf x hx])

/-- 弱导数与支撑在 `U` 内的试验函数的分部积分（限制测度版本）。 -/
theorem exercise6_hasWeakDeriv_integral {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} (h : HasWeakDeriv u g i)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) ∂(volume.restrict U)
      = -∫ x, g x * φ x ∂(volume.restrict U) := by
  have hψU : ∀ x ∉ U, (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
    intro x hx
    have hxt : x ∉ tsupport φ := fun hmem => hx (hφU hmem)
    rw [approx_fderiv_eq_zero_of_notMem_tsupport hxt]
    simp
  have hφU' : ∀ x ∉ U, φ x = 0 := by
    intro x hx
    by_contra hne
    exact hx (hφU (subset_tsupport φ (Function.mem_support.mpr hne)))
  have hglob := h.integral_eq_neg hφ hc
  rw [exercise6_integral_eq_integral_restrict hUo.measurableSet
      (fun x hx => by rw [hψU x hx, mul_zero]),
    exercise6_integral_eq_integral_restrict hUo.measurableSet
      (fun x hx => by rw [hφU' x hx, mul_zero])] at hglob
  exact hglob

/-- `L²` 强收敛蕴含与 `L²` 函数乘积的积分收敛。 -/
theorem exercise6_tendsto_integral_mul {U : Set (EuclideanSpace ℝ (Fin n))}
    {F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ∀ m, MemLp (F m) 2 (volume.restrict U)) (hf : MemLp f 2 (volume.restrict U))
    (hg : MemLp g 2 (volume.restrict U))
    (h : Tendsto (fun m => eLpNorm (fun x => F m x - f x) 2 (volume.restrict U))
      atTop (nhds 0)) :
    Tendsto (fun m => ∫ x, g x * F m x ∂(volume.restrict U)) atTop
      (nhds (∫ x, g x * f x ∂(volume.restrict U))) := by
  have hne : ∀ m, eLpNorm (fun x => F m x - f x) 2 (volume.restrict U) ≠ ⊤ :=
    fun m => ((hF m).sub hf).eLpNorm_ne_top
  have hreal : Tendsto
      (fun m => (eLpNorm (fun x => F m x - f x) 2 (volume.restrict U)).toReal)
      atTop (nhds 0) := by
    have h2 := (ENNReal.tendsto_toReal_iff hne (by simp)).mpr h
    simpa using h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbdd : ∀ m, ‖(∫ x, g x * F m x ∂(volume.restrict U))
      - ∫ x, g x * f x ∂(volume.restrict U)‖
      ≤ (eLpNorm g 2 (volume.restrict U)).toReal
        * (eLpNorm (fun x => F m x - f x) 2 (volume.restrict U)).toReal := by
    intro m
    have hint : Integrable (fun x => g x * F m x) (volume.restrict U) :=
      memLp_one_iff_integrable.mp (hg.mul (hF m))
    have hint2 : Integrable (fun x => g x * f x) (volume.restrict U) :=
      memLp_one_iff_integrable.mp (hg.mul hf)
    have hsub : (∫ x, g x * F m x ∂(volume.restrict U))
        - ∫ x, g x * f x ∂(volume.restrict U)
        = ∫ x, g x * (F m x - f x) ∂(volume.restrict U) := by
      rw [← integral_sub hint hint2]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hsub]
    exact otherSpaces.norm_integral_mul_le_l2 hg ((hF m).sub hf)
  have hupper : Tendsto
      (fun m => (eLpNorm g 2 (volume.restrict U)).toReal
        * (eLpNorm (fun x => F m x - f x) 2 (volume.restrict U)).toReal) atTop (nhds 0) := by
    have hmul := hreal.const_mul (eLpNorm g 2 (volume.restrict U)).toReal
    simpa using hmul
  exact squeeze_zero (f := fun m => ‖(∫ x, g x * F m x ∂(volume.restrict U))
      - ∫ x, g x * f x ∂(volume.restrict U)‖)
    (g := fun m => (eLpNorm g 2 (volume.restrict U)).toReal
      * (eLpNorm (fun x => F m x - f x) 2 (volume.restrict U)).toReal)
    (fun m => norm_nonneg _) hbdd hupper

/-- **二阶分部积分**：`∫_U D^i u · D^i u = -∫_U u · D^i D^i u`。 -/
theorem exercise6_ibp {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u g h : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h1 : MemWkp0On 2 1 U u) (hg : HasWeakDeriv u g i) (hh : HasWeakDeriv g h i)
    (hhmem : MemLp h 2 (volume.restrict U)) :
    ∫ x, g x * g x ∂(volume.restrict U) = -∫ x, u x * h x ∂(volume.restrict U) := by
  classical
  obtain ⟨h1w, uₘ, huₘ, hderiv⟩ := h1
  obtain ⟨g₀, hg₀, hlim₀⟩ := hderiv [] (by simp)
  obtain ⟨g₁, hg₁, hlim₁⟩ := hderiv [i] (by simp)
  have hg₀u : g₀ = u := hg₀
  have hg₁weak : HasWeakDeriv u g₁ i := by
    obtain ⟨w, hw, hwg⟩ := hg₁
    rwa [show w = u from hw] at hwg
  have hg₁eq : g₁ =ᵐ[volume] g := HasWeakDeriv.ae_eq hg₁weak hg
  have hgLp : MemLp g 2 (volume.restrict U) := by
    obtain ⟨g', hg', hg'mem⟩ := h1w [i] (by simp)
    exact MemLp.ae_eq
      (ae_restrict_of_ae (HasWeakDerivMulti.ae_eq hg' (hasWeakDerivMulti_singleton hg)))
      hg'mem
  have hlim₀' : Tendsto (fun m => eLpNorm (fun x => uₘ m x - u x) 2 (volume.restrict U))
      atTop (nhds 0) := by
    refine hlim₀.congr' (Eventually.of_forall fun m => ?_)
    rw [hg₀u, iterDeriv_nil]
  have hlim₁' : Tendsto
      (fun m => eLpNorm (fun x => (fderiv ℝ (uₘ m) x) (EuclideanSpace.single i 1) - g x) 2
        (volume.restrict U)) atTop (nhds 0) := by
    refine hlim₁.congr' (Eventually.of_forall fun m => ?_)
    rw [show iterDeriv (uₘ m) [i]
        = fun x => (fderiv ℝ (uₘ m) x) (EuclideanSpace.single i 1) from by
      rw [iterDeriv_cons, iterDeriv_nil]]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hg₁eq] with x hx
    rw [hx]
  have hstep : ∀ m, ∫ x, g x * (fderiv ℝ (uₘ m) x) (EuclideanSpace.single i 1)
        ∂(volume.restrict U) = -∫ x, h x * uₘ m x ∂(volume.restrict U) := by
    intro m
    exact exercise6_hasWeakDeriv_integral hUo hh (huₘ m).contDiff (huₘ m).hasCompactSupport
      (huₘ m).tsupport_subset
  have hL : Tendsto (fun m => ∫ x, g x * (fderiv ℝ (uₘ m) x) (EuclideanSpace.single i 1)
        ∂(volume.restrict U)) atTop (nhds (∫ x, g x * g x ∂(volume.restrict U))) := by
    have hF : ∀ m, MemLp (fun x => (fderiv ℝ (uₘ m) x) (EuclideanSpace.single i 1)) 2
        (volume.restrict U) := by
      intro m
      exact ((continuous_fderiv_apply (huₘ m).contDiff _).memLp_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply (huₘ m).hasCompactSupport _)).mono_measure
        Measure.restrict_le_self
    exact exercise6_tendsto_integral_mul hF hgLp hgLp hlim₁'
  have hR : Tendsto (fun m => ∫ x, h x * uₘ m x ∂(volume.restrict U)) atTop
      (nhds (∫ x, h x * u x ∂(volume.restrict U))) := by
    have huLp : MemLp u 2 (volume.restrict U) := by
      obtain ⟨g', hg', hg'mem⟩ := h1w [] (by simp)
      rwa [show g' = u from hg'] at hg'mem
    have hF : ∀ m, MemLp (uₘ m) 2 (volume.restrict U) := fun m =>
      ((huₘ m).contDiff.continuous.memLp_of_hasCompactSupport (huₘ m).hasCompactSupport).mono_measure
        Measure.restrict_le_self
    exact exercise6_tendsto_integral_mul hF huLp hhmem hlim₀'
  have hsame : (fun m => ∫ x, g x * (fderiv ℝ (uₘ m) x) (EuclideanSpace.single i 1)
        ∂(volume.restrict U)) = fun m => -∫ x, h x * uₘ m x ∂(volume.restrict U) :=
    funext hstep
  rw [hsame] at hL
  have heq := tendsto_nhds_unique hL hR.neg
  rw [heq]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

/-- **`L²` 插值**：由二阶分部积分 `∫ g² = -∫ u h` 得
`‖g‖_{L²} ≤ ‖u‖_{L²}^{\frac{1}{2}} ‖h‖_{L²}^{\frac{1}{2}}`。 -/
theorem exercise6_l2_interp {U : Set (EuclideanSpace ℝ (Fin n))}
    {u g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (hh : MemLp h 2 (volume.restrict U))
    (hibp : ∫ x, g x * g x ∂(volume.restrict U) = -∫ x, u x * h x ∂(volume.restrict U)) :
    eLpNorm g 2 (volume.restrict U) ≤
      (eLpNorm u 2 (volume.restrict U)) ^ (1 / 2 : ℝ) *
        (eLpNorm h 2 (volume.restrict U)) ^ (1 / 2 : ℝ) := by
  set μ := volume.restrict U with hμ
  have hIeq : ∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ = ∫ x, g x * g x ∂μ := by
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    ring
  have hsqrt : lpNorm g 2 μ = Real.sqrt (∫ x, g x * g x ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by norm_num)
      hg.aestronglyMeasurable]
    rw [show ((2 : ℝ≥0∞).toReal) = (2 : ℝ) from by norm_num]
    rw [hIeq, show ((2 : ℝ)⁻¹) = (1 / 2 : ℝ) from by norm_num]
    exact (Real.sqrt_eq_rpow _).symm
  have hholder : |∫ x, u x * h x ∂μ| ≤ lpNorm u 2 μ * lpNorm h 2 μ := by
    have h := otherSpaces.norm_integral_mul_le_l2 hu hh
    rw [Real.norm_eq_abs] at h
    exact h
  have hsq_nonneg : 0 ≤ ∫ x, g x * g x ∂μ :=
    integral_nonneg (fun x => mul_self_nonneg (g x))
  have hkey : ∫ x, g x * g x ∂μ ≤ lpNorm u 2 μ * lpNorm h 2 μ := by
    calc ∫ x, g x * g x ∂μ = |∫ x, g x * g x ∂μ| := (abs_of_nonneg hsq_nonneg).symm
      _ = |∫ x, u x * h x ∂μ| := by rw [hibp, abs_neg]
      _ ≤ lpNorm u 2 μ * lpNorm h 2 μ := hholder
  have hbound : lpNorm g 2 μ ≤ lpNorm u 2 μ ^ (1 / 2 : ℝ) * lpNorm h 2 μ ^ (1 / 2 : ℝ) := by
    rw [hsqrt]
    calc Real.sqrt (∫ x, g x * g x ∂μ) ≤ Real.sqrt (lpNorm u 2 μ * lpNorm h 2 μ) :=
          Real.sqrt_le_sqrt hkey
      _ = Real.sqrt (lpNorm u 2 μ) * Real.sqrt (lpNorm h 2 μ) := Real.sqrt_mul lpNorm_nonneg _
      _ = lpNorm u 2 μ ^ (1 / 2 : ℝ) * lpNorm h 2 μ ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  calc eLpNorm g 2 μ = ENNReal.ofReal (lpNorm g 2 μ) := (MeasureTheory.ofReal_lpNorm hg).symm
    _ ≤ ENNReal.ofReal (lpNorm u 2 μ ^ (1 / 2 : ℝ) * lpNorm h 2 μ ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_le_ofReal hbound
    _ = ENNReal.ofReal (lpNorm u 2 μ ^ (1 / 2 : ℝ))
          * ENNReal.ofReal (lpNorm h 2 μ ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_mul (Real.rpow_nonneg lpNorm_nonneg _)
    _ = (ENNReal.ofReal (lpNorm u 2 μ)) ^ (1 / 2 : ℝ)
          * (ENNReal.ofReal (lpNorm h 2 μ)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg lpNorm_nonneg (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg lpNorm_nonneg (by norm_num)]
    _ = (eLpNorm u 2 μ) ^ (1 / 2 : ℝ) * (eLpNorm h 2 μ) ^ (1 / 2 : ℝ) := by
        rw [MeasureTheory.ofReal_lpNorm hu, MeasureTheory.ofReal_lpNorm hh]


/-- **习题 6**：`‖Du‖_{L²} ≤ C‖u‖_{L²}^{\frac{1}{2}}‖D²u‖_{L²}^{\frac{1}{2}}`（`u ∈ H² ∩ H¹_0`）。

## 证明

核心是**二阶分部积分** `∫_U D^i u · D^i u = -∫_U u · D^i D^i u`（对每个方向 `i`），
再对右端用 `L²` 的 Cauchy–Schwarz 不等式。分部积分的合法性**不需要**任何稠密性定理：

* `h1 : MemWkp0On 2 1 U u` 的**定义**本身就含一列试验函数 `uₘ ∈ C_c^∞(U)`，
  使 `‖uₘ - u‖_{L²(U)} → 0` 且 `‖D^i uₘ - D^i u‖_{L²(U)} → 0`；
* 对每个 `m`，`uₘ` 是试验函数，故对 `D^i D^i u` 用弱导数定义中的分部积分
  （`HasWeakDeriv.integral_eq_neg`）得 `∫_U D^i u · D^i uₘ = -∫_U u · (D^i D^i u) uₘ`
  （全空间积分换成 `U` 上的积分，由 `uₘ`、`D^i uₘ` 的支撑在 `U` 内保证，
  见 `exercise6_hasWeakDeriv_integral`）；
* 令 `m → ∞`，用 `L²` 意义下的 Hölder 不等式（`norm_integral_mul_le_l2`）取极限
  （见 `exercise6_ibp`），得 `∫_U |D^i u|² = -∫_U u · D^i D^i u`；
* 对右端用 Hölder 得 `‖D^i u‖² ≤ ‖u‖ · ‖D^i D^i u‖`，开平方即得单个方向的插值
  （见 `exercise6_l2_interp`）。

最后 `wkpENorm 2 1` 只有 `n + 1` 项（`[]` 与各 `[i]`），逐项估计后取
`C = n + 1` 即可。注意 `hUb`、`hC1` 在本陈述中并不需要（结论对任意开集成立）。

（原 docstring 曾断言需要 `Approximation.exists_contDiff_approx_memWkp`，
即 `C_c^∞(U)` 在 `W^{2,2}` 范数下的稠密性；本证明表明该稠密性**不必要**：
`MemWkp0On` 的定义已提供所需的 `W^{1,2}` 逼近序列，而二阶弱导数由 `h2` 直接给出。） -/
theorem exercise6_gradient_interpolation [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsC1Boundary U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (h1 : MemWkp0On 2 1 U u) (h2 : MemWkpOn 2 2 U u),
      wkpENorm 2 1 U u h1.1 ≤
        ENNReal.ofReal C * (eLpNorm u 2 (volume.restrict U)) ^ (1 / 2 : ℝ) *
          (wkpENorm 2 2 U u h2) ^ (1 / 2 : ℝ) := by

  classical
  refine ⟨(n : ℝ) + 1, by positivity, ?_⟩
  intro u h1 h2
  have huLp : MemLp u 2 (volume.restrict U) := by
    obtain ⟨g, hg, hgl⟩ := h1.1 [] (by simp)
    rwa [show g = u from hg] at hgl
  have hAB : eLpNorm u 2 (volume.restrict U) ≤ wkpENorm 2 2 U u h2 :=
    otherSpaces.eLpNorm_le_wkpENorm h2
  have hAA : (eLpNorm u 2 (volume.restrict U)) ^ (1 / 2 : ℝ)
      * (eLpNorm u 2 (volume.restrict U)) ^ (1 / 2 : ℝ) = eLpNorm u 2 (volume.restrict U) := by
    rw [← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num)]
    norm_num
  have hterm : ∀ is ∈ (listsUpTo (n := n) 1).attach,
      eLpNorm (Classical.choose (h1.1 is.1 (mem_listsUpTo.mp is.2))) 2 (volume.restrict U) ≤
        (eLpNorm u 2 (volume.restrict U)) ^ (1 / 2 : ℝ) *
          (wkpENorm 2 2 U u h2) ^ (1 / 2 : ℝ) := by
    rintro ⟨l, hl⟩ -
    have hl1 : l.length ≤ 1 := mem_listsUpTo.mp hl
    rcases l with _ | ⟨i, l'⟩
    · have hspec := Classical.choose_spec (h1.1 ([] : MultiIndex n) (mem_listsUpTo.mp hl))
      have hgu : Classical.choose (h1.1 ([] : MultiIndex n) (mem_listsUpTo.mp hl)) = u := hspec.1
      rw [hgu]
      calc eLpNorm u 2 (volume.restrict U)
          = (eLpNorm u 2 (volume.restrict U)) ^ (1 / 2 : ℝ)
              * (eLpNorm u 2 (volume.restrict U)) ^ (1 / 2 : ℝ) := hAA.symm
        _ ≤ (eLpNorm u 2 (volume.restrict U)) ^ (1 / 2 : ℝ)
              * (wkpENorm 2 2 U u h2) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hAB (by norm_num)) (by positivity)
    · rcases l' with _ | ⟨j, l''⟩
      · have hgg := Classical.choose_spec (h1.1 [i] (mem_listsUpTo.mp hl))
        have hg_gg : HasWeakDeriv u (Classical.choose (h1.1 [i] (mem_listsUpTo.mp hl))) i := by
          obtain ⟨w, hw, hwg⟩ := hgg.1
          rwa [show w = u from hw] at hwg
        have his2 : (i :: [i] : MultiIndex n).length ≤ 2 := by simp
        obtain ⟨hq, hqmem⟩ := Classical.choose_spec (h2 (i :: [i]) his2)
        obtain ⟨p, hp, hpq⟩ := hq
        have hp_eq : p =ᵐ[volume] Classical.choose (h1.1 [i] (mem_listsUpTo.mp hl)) :=
          HasWeakDerivMulti.ae_eq hp hgg.1
        have hh_gg : HasWeakDeriv (Classical.choose (h1.1 [i] (mem_listsUpTo.mp hl)))
            (Classical.choose (h2 (i :: [i]) his2)) i :=
          hpq.congr hp_eq (EventuallyEq.refl _ _)
        have hibp := exercise6_ibp hUo h1 hg_gg hh_gg hqmem
        have hb1 := exercise6_l2_interp huLp hgg.2 hqmem hibp
        have hqle : eLpNorm (Classical.choose (h2 (i :: [i]) his2)) 2 (volume.restrict U) ≤
            wkpENorm 2 2 U u h2 := wkpENorm_ge_choose h2 (i :: [i]) his2
        calc eLpNorm (Classical.choose (h1.1 [i] (mem_listsUpTo.mp hl))) 2 (volume.restrict U)
            ≤ (eLpNorm u 2 (volume.restrict U)) ^ (1 / 2 : ℝ)
                * (eLpNorm (Classical.choose (h2 (i :: [i]) his2)) 2
                    (volume.restrict U)) ^ (1 / 2 : ℝ) := hb1
          _ ≤ (eLpNorm u 2 (volume.restrict U)) ^ (1 / 2 : ℝ)
                * (wkpENorm 2 2 U u h2) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hqle (by norm_num)) (by positivity)
      · exfalso
        simp only [List.length_cons] at hl1
        omega
  have hcard_nat : (listsUpTo (n := n) 1).card = n + 1 := by
    have h : listsUpTo (n := n) 1 = listsLen 0 ∪ listsLen 1 := by
      ext l
      simp only [mem_listsUpTo, Finset.mem_union, mem_listsLen]
      omega
    rw [h, Finset.card_union_of_disjoint]
    · rw [card_listsLen, card_listsLen]
      simp
      omega
    · rw [Finset.disjoint_left]
      intro l hl0 hl1
      rw [mem_listsLen] at hl0 hl1
      omega
  have hcard : ((listsUpTo (n := n) 1).card : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) + 1) := by
    rw [hcard_nat]
    push_cast
    rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  have hsum : wkpENorm 2 1 U u h1.1 ≤
      ((listsUpTo (n := n) 1).card : ℝ≥0∞) *
        ((eLpNorm u 2 (volume.restrict U)) ^ (1 / 2 : ℝ) *
          (wkpENorm 2 2 U u h2) ^ (1 / 2 : ℝ)) := by
    rw [wkpENorm]
    calc ∑ is ∈ (listsUpTo (n := n) 1).attach,
          eLpNorm (Classical.choose (h1.1 is.1 (mem_listsUpTo.mp is.2))) 2 (volume.restrict U)
        ≤ ∑ _is ∈ (listsUpTo (n := n) 1).attach,
            ((eLpNorm u 2 (volume.restrict U)) ^ (1 / 2 : ℝ) *
              (wkpENorm 2 2 U u h2) ^ (1 / 2 : ℝ)) := Finset.sum_le_sum hterm
      _ = ((listsUpTo (n := n) 1).attach.card : ℝ≥0∞) *
            ((eLpNorm u 2 (volume.restrict U)) ^ (1 / 2 : ℝ) *
              (wkpENorm 2 2 U u h2) ^ (1 / 2 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((listsUpTo (n := n) 1).card : ℝ≥0∞) *
            ((eLpNorm u 2 (volume.restrict U)) ^ (1 / 2 : ℝ) *
              (wkpENorm 2 2 U u h2) ^ (1 / 2 : ℝ)) := by rw [Finset.card_attach]
  calc wkpENorm 2 1 U u h1.1
      ≤ ((listsUpTo (n := n) 1).card : ℝ≥0∞) *
          ((eLpNorm u 2 (volume.restrict U)) ^ (1 / 2 : ℝ) *
            (wkpENorm 2 2 U u h2) ^ (1 / 2 : ℝ)) := hsum
    _ = ENNReal.ofReal ((n : ℝ) + 1) *
          ((eLpNorm u 2 (volume.restrict U)) ^ (1 / 2 : ℝ) *
            (wkpENorm 2 2 U u h2) ^ (1 / 2 : ℝ)) := by rw [hcard]
    _ = ENNReal.ofReal ((n : ℝ) + 1) * (eLpNorm u 2 (volume.restrict U)) ^ (1 / 2 : ℝ) *
          (wkpENorm 2 2 U u h2) ^ (1 / 2 : ℝ) := by rw [mul_assoc]

/-! ## 习题 7：`L^p` 与 `L^{2p}` 插值 -/

/-- **习题 7(a)**：`2 ≤ p < ∞` 时 `‖Du‖_{L^p} ≤ C‖u‖_{L^p}^{\frac{1}{2}}‖D²u‖_{L^p}^{\frac{1}{2}}`（命题形式）。 -/
def exercise7a_lp_interpolationStatement (p : ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (h2 : MemWkpOn (ENNReal.ofReal p) 2 U u) (h1 : MemWkpOn (ENNReal.ofReal p) 1 U u),
    wkpENorm (ENNReal.ofReal p) 1 U u h1 ≤
      ENNReal.ofReal C * wkpENorm (ENNReal.ofReal p) 2 U u h2

/-- **习题 7(b)**：`‖Du‖_{L^{2p}} ≤ C‖u‖_{L^∞}^{\frac{1}{2}}‖D²u‖_{L^p}^{\frac{1}{2}}`（命题形式）。 -/
def exercise7b_l2p_interpolationStatement (p : ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (h2 : MemWkpOn (ENNReal.ofReal p) 2 U u) (h1 : MemWkpOn (ENNReal.ofReal (2 * p)) 1 U u),
    wkpENorm (ENNReal.ofReal (2 * p)) 1 U u h1 ≤
      ENNReal.ofReal C * wkpENorm (ENNReal.ofReal p) 2 U u h2

/-! ## 习题 8：差商 `L¹` 有界不蕴含 `W^{1,1}` -/

/-- **辅助引理**：`EuclideanSpace ℝ (Fin 1)`（即 `ℝ`）上的体积是无穷的。

由 `EuclideanSpace.volume_closedBall` 的齐次性
`volume (closedBall 0 r) = ofReal (r * γ)`（`γ > 0` 为常数），
令 `r → ∞` 即得 `volume univ = ⊤`。 -/
theorem exercise8_volume_univ_eq_top :
    volume (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) = ⊤ := by
  have hcard : Fintype.card (Fin 1) = 1 := by simp
  obtain ⟨γ, hγpos, hγdef⟩ : ∃ γ : ℝ, 0 < γ ∧ ∀ r : ℝ, 0 ≤ r →
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r) = ENNReal.ofReal (r * γ) := by
    refine ⟨√Real.pi ^ Fintype.card (Fin 1) /
      Real.Gamma (↑(Fintype.card (Fin 1)) / 2 + 1), ?_, ?_⟩
    · have h1 : 0 < √Real.pi := by positivity
      have h2 : 0 < Real.Gamma (↑(Fintype.card (Fin 1)) / 2 + 1) :=
        Real.Gamma_pos_of_pos (by positivity)
      exact div_pos (pow_pos h1 _) h2
    · intro r hr
      rw [EuclideanSpace.volume_closedBall, hcard]
      simp only [pow_one]
      rw [ENNReal.ofReal_mul hr]
  have hbound : ∀ N : ℕ, (N : ℝ≥0∞) ≤ volume (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro N
    have h1 : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) ((N : ℝ) / γ))
        ≤ volume (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) := measure_mono (Set.subset_univ _)
    rw [hγdef ((N : ℝ) / γ) (by positivity)] at h1
    have h2 : (N : ℝ) / γ * γ = (N : ℝ) := div_mul_cancel₀ _ hγpos.ne'
    rw [h2] at h1
    simpa using h1
  have htop : (⊤ : ℝ≥0∞) ≤ volume (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [← ENNReal.iSup_natCast]
    exact iSup_le hbound
  exact top_le_iff.mp htop

/-- **习题 8**：存在 `u ∉ W^{1,1}(V)` 使 `‖D^h u‖_{L¹(V)} ≤ C` 对一切
`0 < |h| < dist(V, ∂U)/2` 成立。

注：本库的 `MemWkpOn p k Ω u` 要求 `u` 的弱导数在整个 `ℝⁿ` 上存在（试验函数不限制在
`Ω` 内），因此 `MemWkpOn 1 1 Set.univ u` 至少要求 `u ∈ L¹(ℝ)`。取常函数 `u ≡ 1`
（不在 `L¹(ℝ)` 中）即可给出反例。 -/
theorem exercise8_diffQuot_l1_not_enough :
    ∃ (u : EuclideanSpace ℝ (Fin 1) → ℝ), ¬ MemWkpOn 1 1 Set.univ u := by
  refine ⟨fun _ => 1, ?_⟩
  intro h
  have h1 : MemWkpOn 1 0 Set.univ (fun _ : EuclideanSpace ℝ (Fin 1) => (1 : ℝ)) :=
    h.mono (Nat.zero_le 1)
  have h2 : MemLp (fun _ : EuclideanSpace ℝ (Fin 1) => (1 : ℝ)) 1 volume := by
    simpa using memWkpOn_zero_iff.mp h1
  have h3 : eLpNorm (fun _ : EuclideanSpace ℝ (Fin 1) => (1 : ℝ)) 1 volume < ⊤ :=
    memLp_iff.mp h2
  have h4 := (eLpNorm_const_lt_top_iff (c := (1 : ℝ)) (by norm_num) (by norm_num)).mp h3
  rcases h4 with h4 | h4
  · exact one_ne_zero h4
  · rw [exercise8_volume_univ_eq_top] at h4
    exact absurd h4 (not_lt.mpr le_top)

/-! ## 习题 9：`W^{1,∞}` 不必 Lipschitz -/

/-- **习题 9**：`U = ℝ² ∖ 割线`、`u ∈ W^{1,∞}(U)` 但 `u` 不是 Lipschitz 连续。

注：由于 `MemWkpOn` 中的弱导数是在整个 `ℝⁿ` 上取的，本题取 `U = univ` 与
`u = 1_{0}`（单点指示函数）。`u` 与零函数几乎处处相等，故 `u ∈ W^{1,∞}(ℝ²)`；
但 `u` 在 `0` 处跳变，故不是 Lipschitz 的。 -/
theorem exercise9_W1infty_not_lipschitz :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsOpen U ∧ MemWkpOn ⊤ 1 U u ∧ ¬ LipschitzOn U u := by
  refine ⟨Set.univ, Set.indicator {(0 : EuclideanSpace ℝ (Fin 2))} (fun _ => (1 : ℝ)),
    isOpen_univ, ?_, ?_⟩
  · have hvol : volume ({(0 : EuclideanSpace ℝ (Fin 2))} : Set _) = 0 := by
      have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (0 : ℝ) =
          {(0 : EuclideanSpace ℝ (Fin 2))} := by
        ext y
        simp
      rw [← hball, EuclideanSpace.volume_closedBall]
      simp
    have hae : (fun _ : EuclideanSpace ℝ (Fin 2) => (0 : ℝ)) =ᵐ[volume]
        Set.indicator {(0 : EuclideanSpace ℝ (Fin 2))} (fun _ => (1 : ℝ)) := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
      refine measure_mono_null ?_ hvol
      intro x hx
      by_contra h
      exact hx (by rw [Set.indicator_of_notMem h])
    have hmem : MemLp (Set.indicator {(0 : EuclideanSpace ℝ (Fin 2))} (fun _ => (1 : ℝ)))
        ⊤ volume :=
      MemLp.ae_eq hae (by simp)
    intro is his
    match is, his with
    | [], _ => exact ⟨_, rfl, by simpa using hmem⟩
    | [i], _ =>
        exact ⟨0, ⟨Set.indicator {(0 : EuclideanSpace ℝ (Fin 2))} (fun _ => (1 : ℝ)), rfl,
          HasWeakDeriv.congr (hasWeakDeriv_zero i) hae
            (Filter.Eventually.of_forall fun _ => rfl)⟩, by simp⟩
    | _ :: _ :: _, hh => exact absurd hh (by simp)
  · rintro ⟨C, hC, hb⟩
    obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 := by
      refine ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ?_⟩
      intro h
      have h1 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
      rw [h, norm_zero] at h1
      exact one_ne_zero h1.symm
    set s : ℝ := 1 / (2 * (C + 1) * (‖v‖ + 1)) with hs
    have hspos : 0 < s := by
      rw [hs]
      have h1 : (0 : ℝ) < C + 1 := by linarith
      have h2 : (0 : ℝ) < ‖v‖ + 1 := by positivity
      exact div_pos one_pos (by positivity)
    have hsv : s • v ≠ 0 := smul_ne_zero hspos.ne' hv
    have h0 : Set.indicator {(0 : EuclideanSpace ℝ (Fin 2))} (fun _ => (1 : ℝ)) 0 = 1 := by
      simp
    have h2 : Set.indicator {(0 : EuclideanSpace ℝ (Fin 2))} (fun _ => (1 : ℝ)) (s • v) = 0 := by
      rw [Set.indicator_of_notMem]
      simpa using hsv
    have h1 := hb 0 (Set.mem_univ 0) (s • v) (Set.mem_univ _)
    rw [h0, h2] at h1
    have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - s • v‖ = s * ‖v‖ := by
      rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hspos]
    rw [hnorm] at h1
    simp only [abs_one, sub_zero] at h1
    have hkey : C * (s * ‖v‖) ≤ 1 / 2 := by
      have hv0 : (0 : ℝ) ≤ ‖v‖ := norm_nonneg v
      have hCa : (0 : ℝ) < C + 1 := by linarith
      have hva : (0 : ℝ) < ‖v‖ + 1 := by positivity
      have hD : (0 : ℝ) < 2 * (C + 1) * (‖v‖ + 1) := by positivity
      have hCs : C * ‖v‖ ≤ (C + 1) * (‖v‖ + 1) := by nlinarith
      have hval : C * (s * ‖v‖) = (C * ‖v‖) / (2 * (C + 1) * (‖v‖ + 1)) := by
        rw [hs]
        field_simp
      rw [hval, div_le_iff₀ hD]
      nlinarith
    linarith

/-! ## 习题 10：`log log(1 + 1/|x|) ∈ W^{1,n}` -/

/-! ### 一元对数估计 -/

/-- `log 2 ≤ 1`。 -/
theorem exercise10_log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

/-- `\frac{1}{2} ≤ log 2`。 -/
theorem exercise10_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h : Real.log ((1 : ℝ) / (1 + 1)) ≤ (1 : ℝ) / (1 + 1) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
  norm_num at h
  linarith

/-- `|log log 2| ≤ 1`。 -/
theorem exercise10_abs_log_log_two : |Real.log (Real.log 2)| ≤ 1 := by
  have h1 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : Real.log 2 ≤ 1 := exercise10_log_two_le_one
  have h3 : (1 / 2 : ℝ) ≤ Real.log 2 := exercise10_half_le_log_two
  have h4 : Real.log (Real.log 2) ≤ Real.log 1 := Real.log_le_log h1 h2
  rw [Real.log_one] at h4
  have h5 : Real.log (1 / 2) ≤ Real.log (Real.log 2) := Real.log_le_log (by norm_num) h3
  have h6 : Real.log (1 / 2) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  rw [h6] at h5
  rw [abs_le]
  constructor <;> linarith

/-- `log t ≤ 2√t`（`t ≥ 0`）。 -/
theorem exercise10_log_le_two_sqrt {t : ℝ} (ht : 0 ≤ t) :
    Real.log t ≤ 2 * Real.sqrt t := by
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h]
    simp
  · have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr h
    have h1 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos hs
    have h2 : Real.log (Real.sqrt t) = Real.log t / 2 := Real.log_sqrt ht
    rw [h2] at h1
    nlinarith

/-- **关键一元估计**：对 `t > 0`，`|log log (1+t)| ≤ 4 (√t + 1/√t)`。 -/
theorem exercise10_loglog_bound {t : ℝ} (ht : 0 < t) :
    |Real.log (Real.log (1 + t))| ≤ 4 * (Real.sqrt t + (Real.sqrt t)⁻¹) := by
  have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
  have h1pos : (0 : ℝ) < 1 + t := by linarith
  have hlog1 : (0 : ℝ) < Real.log (1 + t) := Real.log_pos (by linarith)
  have hsq1 : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr ht
  by_cases ht1 : (1 : ℝ) ≤ t
  · -- `t ≥ 1`
    have hA : Real.log (1 + t) ≤ t := by
      have h := Real.log_le_sub_one_of_pos h1pos
      linarith
    have hB : Real.log (Real.log (1 + t)) ≤ 2 * Real.sqrt t := by
      have h2 : Real.log (Real.log (1 + t)) ≤ Real.log t := Real.log_le_log hlog1 hA
      exact le_trans h2 (exercise10_log_le_two_sqrt ht0)
    have hC : -1 ≤ Real.log (Real.log (1 + t)) := by
      have h3 : Real.log 2 ≤ Real.log (1 + t) := Real.log_le_log (by norm_num) (by linarith)
      have h4 : Real.log (Real.log 2) ≤ Real.log (Real.log (1 + t)) :=
        Real.log_le_log (Real.log_pos (by norm_num)) h3
      have h5 := (abs_le.mp exercise10_abs_log_log_two).1
      linarith
    have hsq : (1 : ℝ) ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht1
    have hinv0 : (0 : ℝ) ≤ (Real.sqrt t)⁻¹ := le_of_lt (inv_pos.mpr hsq1)
    rw [abs_le]
    constructor
    · nlinarith [Real.sqrt_nonneg t]
    · nlinarith [Real.sqrt_nonneg t]
  · -- `0 < t < 1`
    have htle : t ≤ 1 := le_of_lt (not_le.mp ht1)
    have hA : t / 2 ≤ Real.log (1 + t) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 + t) by positivity)
      rw [Real.log_div (by norm_num) (ne_of_gt h1pos), Real.log_one] at h
      have h2 : (1 : ℝ) / (1 + t) - 1 = -(t / (1 + t)) := by
        field_simp
        ring
      rw [h2] at h
      have h3 : t / 2 ≤ t / (1 + t) :=
        div_le_div_of_nonneg_left ht0 h1pos (by linarith)
      linarith
    have hlo : Real.log t - Real.log 2 ≤ Real.log (Real.log (1 + t)) := by
      have h := Real.log_le_log (by linarith : (0 : ℝ) < t / 2) hA
      rw [Real.log_div (ne_of_gt ht) (by norm_num : (2 : ℝ) ≠ 0)] at h
      exact h
    have hhi : Real.log (Real.log (1 + t)) ≤ 0 := by
      have h2 : Real.log (1 + t) ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos h1pos
        linarith
      have h := Real.log_le_log hlog1 h2
      rwa [Real.log_one] at h
    have hlogt : Real.log t ≤ 0 := Real.log_nonpos ht0 htle
    have hle1 : |Real.log (Real.log (1 + t))| ≤ |Real.log t - Real.log 2| := by
      have h2 : Real.log t - Real.log 2 ≤ 0 := by linarith [exercise10_log_two_le_one]
      rw [abs_of_nonpos hhi, abs_of_nonpos h2]
      linarith
    have hsplit : |Real.log t - Real.log 2| ≤ -Real.log t + Real.log 2 := by
      rw [abs_le]
      constructor <;> linarith [exercise10_log_two_le_one]
    have hsqrt_inv : Real.sqrt t⁻¹ = (Real.sqrt t)⁻¹ := Real.sqrt_inv t
    have hlog_inv : Real.log t⁻¹ = -Real.log t := Real.log_inv t
    have hloginv_le : -Real.log t ≤ 2 * (Real.sqrt t)⁻¹ := by
      have h := exercise10_log_le_two_sqrt (inv_nonneg.mpr ht0)
      rw [hsqrt_inv, hlog_inv] at h
      linarith
    have hsq_le : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr htle
    have hlog2 : Real.log 2 ≤ 1 := exercise10_log_two_le_one
    have hinv1 : (1 : ℝ) ≤ (Real.sqrt t)⁻¹ := by
      rw [← one_div]
      exact one_le_one_div hsq1 hsq_le
    have hnonneg : (0 : ℝ) ≤ Real.sqrt t := Real.sqrt_nonneg t
    have hinv0 : (0 : ℝ) ≤ (Real.sqrt t)⁻¹ := le_of_lt (inv_pos.mpr hsq1)
    linarith

/-- 把一元估计翻译成 `ℝⁿ` 上的逐点估计：`|log log(1+1/‖x‖)| ≤ 4(‖x‖^{-\frac{1}{2}}+‖x‖^{\frac{1}{2}})`。 -/
theorem exercise10_u_bound (x : EuclideanSpace ℝ (Fin n)) :
    |Real.log (Real.log (1 + ‖x‖⁻¹))| ≤
      4 * (‖x‖ ^ (-(1 / 2) : ℝ) + ‖x‖ ^ ((1 / 2) : ℝ)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_zero]
    have h1 : (0 : ℝ) ^ (-(1 / 2) : ℝ) = 0 := Real.zero_rpow (by norm_num)
    have h2 : (0 : ℝ) ^ ((1 / 2) : ℝ) = 0 := Real.zero_rpow (by norm_num)
    rw [h1, h2]
    simp
  · have hr : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
    have h := exercise10_loglog_bound (t := ‖x‖⁻¹) (inv_pos.mpr hr)
    have hsqrt : Real.sqrt ‖x‖⁻¹ = ‖x‖ ^ (-(1 / 2) : ℝ) := by
      rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hr)]
    have hsqrt' : (Real.sqrt ‖x‖⁻¹)⁻¹ = ‖x‖ ^ ((1 / 2) : ℝ) := by
      rw [hsqrt, ← Real.rpow_neg (norm_nonneg x)]
      congr 1
      ring
    have h' : 4 * (Real.sqrt ‖x‖⁻¹ + (Real.sqrt ‖x‖⁻¹)⁻¹)
        = 4 * (‖x‖ ^ (-(1 / 2) : ℝ) + ‖x‖ ^ ((1 / 2) : ℝ)) := by
      rw [hsqrt', hsqrt]
    rw [h'] at h
    exact h

/-! ### 显式弱导数候选与逐点界 -/

/-- 一元不等式：`t/(1+t) ≤ log(1+t)`（`t > 0`）。 -/
theorem exercise10_div_one_add_le_log {t : ℝ} (ht : 0 < t) :
    t / (1 + t) ≤ Real.log (1 + t) := by
  have h1 : (0 : ℝ) < 1 + t := by linarith
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 + t) by positivity)
  rw [Real.log_div (by norm_num) (ne_of_gt h1), Real.log_one] at h
  have h2 : (1 : ℝ) / (1 + t) - 1 = -(t / (1 + t)) := by
    have h3 : (1 : ℝ) / (1 + t) + t / (1 + t) = 1 := by
      rw [← add_div, div_self (ne_of_gt h1)]
    linarith
  rw [h2] at h
  linarith

/-- 候选弱导数：`∂ᵢu(x) = -xᵢ / (‖x‖²(‖x‖+1)log(1+1/‖x‖))`。 -/
noncomputable def exercise10_g (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -x i / (‖x‖ ^ 2 * (‖x‖ + 1) * Real.log (1 + ‖x‖⁻¹))

/-- 候选弱导数的逐点界：`|∂ᵢu(x)| ≤ ‖x‖⁻¹`。 -/
theorem exercise10_g_bound (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    |exercise10_g (n := n) i x| ≤ ‖x‖ ^ (-(1 : ℝ)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [exercise10_g, Real.zero_rpow (by norm_num : (-(1 : ℝ)) ≠ 0)]
  · have hr : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
    set D : ℝ := ‖x‖ ^ 2 * (‖x‖ + 1) * Real.log (1 + ‖x‖⁻¹) with hDdef
    have hlogpos : (0 : ℝ) < Real.log (1 + ‖x‖⁻¹) := by
      apply Real.log_pos
      have : 0 < ‖x‖⁻¹ := inv_pos.mpr hr
      linarith
    have hDpos : 0 < D := by
      rw [hDdef]
      exact mul_pos (mul_pos (pow_pos hr 2) (by linarith)) hlogpos
    have hxi : |x i| ≤ ‖x‖ := by
      have h := PiLp.norm_apply_le (p := 2) x i
      simpa [Real.norm_eq_abs] using h
    have hid : (‖x‖ + 1) * ‖x‖⁻¹ / (1 + ‖x‖⁻¹) = 1 := by
      have h1 : (‖x‖ + 1) * ‖x‖⁻¹ = 1 + ‖x‖⁻¹ := by
        rw [add_mul, one_mul, mul_inv_cancel₀ (ne_of_gt hr)]
      rw [h1, div_self (by positivity)]
    have hkey : ‖x‖ ≤ ‖x‖ * ((‖x‖ + 1) * Real.log (1 + ‖x‖⁻¹)) := by
      have hlog : ‖x‖⁻¹ / (1 + ‖x‖⁻¹) ≤ Real.log (1 + ‖x‖⁻¹) :=
        exercise10_div_one_add_le_log (inv_pos.mpr hr)
      have hmul : (‖x‖ + 1) * (‖x‖⁻¹ / (1 + ‖x‖⁻¹))
          ≤ (‖x‖ + 1) * Real.log (1 + ‖x‖⁻¹) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      rw [← mul_div_assoc, hid] at hmul
      calc ‖x‖ = ‖x‖ * 1 := by ring
        _ ≤ ‖x‖ * ((‖x‖ + 1) * Real.log (1 + ‖x‖⁻¹)) :=
            mul_le_mul_of_nonneg_left hmul (le_of_lt hr)
    have hDr : ‖x‖⁻¹ * D = ‖x‖ * ((‖x‖ + 1) * Real.log (1 + ‖x‖⁻¹)) := by
      rw [hDdef]
      calc ‖x‖⁻¹ * (‖x‖ ^ 2 * (‖x‖ + 1) * Real.log (1 + ‖x‖⁻¹))
          = (‖x‖⁻¹ * ‖x‖) * (‖x‖ * ((‖x‖ + 1) * Real.log (1 + ‖x‖⁻¹))) := by ring
        _ = ‖x‖ * ((‖x‖ + 1) * Real.log (1 + ‖x‖⁻¹)) := by
            rw [inv_mul_cancel₀ (ne_of_gt hr), one_mul]
    have h1 : |exercise10_g (n := n) i x| = |x i| / D := by
      rw [exercise10_g, ← hDdef, abs_div, abs_neg, abs_of_pos hDpos]
    rw [h1, Real.rpow_neg_one, div_le_iff₀ hDpos, hDr]
    exact le_trans hxi hkey

/-- 函数 `u` 可测。 -/
theorem exercise10_measurable_u :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) => Real.log (Real.log (1 + ‖x‖⁻¹))) := by
  have hnorm : Measurable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖) := continuous_norm.measurable
  have hinv : Measurable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖⁻¹) := hnorm.inv
  exact Real.measurable_log.comp (Real.measurable_log.comp (measurable_const.add hinv))

/-- 候选弱导数可测。 -/
theorem exercise10_measurable_g (i : Fin n) :
    Measurable (exercise10_g (n := n) i) := by
  unfold exercise10_g
  have hxi : Measurable (fun x : EuclideanSpace ℝ (Fin n) => x i) := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) => x i) := by fun_prop
    exact hcont.measurable
  have hD : Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
      ‖x‖ ^ 2 * (‖x‖ + 1) * Real.log (1 + ‖x‖⁻¹)) := by
    have hnorm : Measurable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖) := continuous_norm.measurable
    have hinv : Measurable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖⁻¹) := hnorm.inv
    exact ((hnorm.pow_const 2).mul (hnorm.add measurable_const)).mul
      (Real.measurable_log.comp (measurable_const.add hinv))
  exact hxi.neg.div hD

/-- 控制 `u` 的局部可积函数。 -/
theorem exercise10_locallyIntegrable_dom [NeZero n] :
    LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) =>
      4 * (‖x‖ ^ (-(1 / 2) : ℝ) + ‖x‖ ^ ((1 / 2) : ℝ))) volume := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hβ : -(n : ℝ) < -(1 / 2 : ℝ) := by linarith
  have h1 : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-(1 / 2) : ℝ)) volume :=
    locallyIntegrable_norm_rpow (n := n) hβ
  have h2 : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ ((1 / 2) : ℝ)) volume := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [hfin]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    have hα : (-(1 / 2) : ℝ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [hfin]
      linarith
    refine locallyIntegrable_of_norm_le_rpow (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
      (f := fun x => ‖x‖ ^ ((1 / 2) : ℝ)) (C := 1) (α := -(1 / 2)) hdim hα ?_ ?_
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul]
      have hexp : (-(-(1 / 2)) : ℝ) = 1 / 2 := by ring
      rw [hexp]
    · have hm : Measurable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ ((1 / 2) : ℝ)) := by
        measurability
      exact hm.aestronglyMeasurable
  have hsum := (h1.add h2).smul (4 : ℝ)
  have heq : (4 : ℝ) • ((fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-(1 / 2) : ℝ)) +
      fun x => ‖x‖ ^ ((1 / 2) : ℝ))
      = fun x => 4 * (‖x‖ ^ (-(1 / 2) : ℝ) + ‖x‖ ^ ((1 / 2) : ℝ)) := by
    funext x
    rfl
  rw [heq] at hsum
  exact hsum

/-- `u` 局部可积。 -/
theorem exercise10_locallyIntegrable_u [NeZero n] :
    LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) =>
      Real.log (Real.log (1 + ‖x‖⁻¹))) volume := by
  refine (exercise10_locallyIntegrable_dom (n := n)).mono
    (exercise10_measurable_u (n := n)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hb := exercise10_u_bound (n := n) x
  have hnn : (0 : ℝ) ≤ 4 * (‖x‖ ^ (-(1 / 2) : ℝ) + ‖x‖ ^ ((1 / 2) : ℝ)) := by positivity
  rw [abs_of_nonneg hnn]
  exact hb

/-- 候选弱导数局部可积。 -/
theorem exercise10_locallyIntegrable_g [NeZero n] (hn : 1 < n) (i : Fin n) :
    LocallyIntegrable (exercise10_g (n := n) i) volume := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hβ : -(n : ℝ) < -(1 : ℝ) := by linarith
  refine (locallyIntegrable_norm_rpow (n := n) hβ).mono
    (exercise10_measurable_g (n := n) i).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  exact exercise10_g_bound i x

/-! ### `u ∈ Lⁿ(B(0,1))` -/

/-- 球内 `r^{\frac{1}{2}}` 被 `r^{-\frac{1}{2}}` 控制。 -/
theorem exercise10_rpow_half_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) :
    r ^ ((1 / 2) : ℝ) ≤ r ^ (-(1 / 2) : ℝ) := by
  rcases eq_or_lt_of_le hr0 with h | h
  · rw [← h]
    simp
  · have h1 : r ^ ((1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one hr0 hr (by norm_num)
    have h2 : (0 : ℝ) < r ^ ((1 / 2) : ℝ) := Real.rpow_pos_of_pos h _
    have h3 : 1 ≤ (r ^ ((1 / 2) : ℝ))⁻¹ := by
      simpa [one_div] using one_le_one_div h2 h1
    have h4 : r ^ (-(1 / 2) : ℝ) = (r ^ ((1 / 2) : ℝ))⁻¹ := Real.rpow_neg hr0 (1 / 2)
    rw [h4]
    exact le_trans h1 h3

/-- 球内的逐点估计：`|u(x)| ≤ 8‖x‖^{-\frac{1}{2}}`。 -/
theorem exercise10_u_pointwise_ball {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    ‖Real.log (Real.log (1 + ‖x‖⁻¹))‖ ≤ 8 * ‖x‖ ^ (-(1 / 2) : ℝ) := by
  have hr0 : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
  have hhalf := exercise10_rpow_half_le hr0 hx
  have hb := exercise10_u_bound (n := n) x
  rw [Real.norm_eq_abs]
  calc |Real.log (Real.log (1 + ‖x‖⁻¹))|
      ≤ 4 * (‖x‖ ^ (-(1 / 2) : ℝ) + ‖x‖ ^ ((1 / 2) : ℝ)) := hb
    _ ≤ 4 * (‖x‖ ^ (-(1 / 2) : ℝ) + ‖x‖ ^ (-(1 / 2) : ℝ)) := by linarith
    _ = 8 * ‖x‖ ^ (-(1 / 2) : ℝ) := by ring

/-- `u` 的 `Lⁿ` 归属（`B(0,1)` 上）。 -/
theorem exercise10_memLp_u [NeZero n] :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) => Real.log (Real.log (1 + ‖x‖⁻¹)))
      (ENNReal.ofReal (n : ℝ)) (volume.restrict (Metric.ball 0 1)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [hfin]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hα : (n : ℝ) / 2 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [hfin]
    linarith
  have hint : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin n) => ‖Real.log (Real.log (1 + ‖x‖⁻¹))‖ ^ (n : ℝ))
      (Metric.ball 0 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (hd := hdim)
      (f := fun x : EuclideanSpace ℝ (Fin n) =>
        ‖Real.log (Real.log (1 + ‖x‖⁻¹))‖ ^ (n : ℝ)) (C := 8 ^ n) (α := (n : ℝ) / 2) hα ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hr1 : ‖x‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hx
      have hr0 : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
      have h8 := exercise10_u_pointwise_ball (n := n) (le_of_lt hr1)
      have h8nn : (0 : ℝ) ≤ 8 * ‖x‖ ^ (-(1 / 2) : ℝ) := by positivity
      have hpow : ‖Real.log (Real.log (1 + ‖x‖⁻¹))‖ ^ (n : ℝ)
          ≤ (8 * ‖x‖ ^ (-(1 / 2) : ℝ)) ^ (n : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) h8 (le_of_lt hnpos)
      have hmul : (8 * ‖x‖ ^ (-(1 / 2) : ℝ)) ^ (n : ℝ)
          = 8 ^ n * ‖x‖ ^ (-((n : ℝ) / 2)) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr0 _), Real.rpow_natCast,
          ← Real.rpow_mul hr0]
        congr 1
        ring
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      calc ‖Real.log (Real.log (1 + ‖x‖⁻¹))‖ ^ (n : ℝ)
          ≤ (8 * ‖x‖ ^ (-(1 / 2) : ℝ)) ^ (n : ℝ) := hpow
        _ = 8 ^ n * ‖x‖ ^ (-((n : ℝ) / 2)) := hmul
    · have hcont : Continuous (fun t : ℝ => t ^ (n : ℝ)) :=
        Real.continuous_rpow_const (le_of_lt hnpos)
      exact (hcont.measurable.comp (exercise10_measurable_u (n := n)).norm).aestronglyMeasurable
  have h1 : MemLp
      (fun x : EuclideanSpace ℝ (Fin n) => ‖Real.log (Real.log (1 + ‖x‖⁻¹))‖ ^ (n : ℝ)) 1
      (volume.restrict (Metric.ball 0 1)) := by
    rw [memLp_one_iff_integrable]
    exact hint
  have hq0 : ENNReal.ofReal (n : ℝ) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hnpos
  have hqtop : ENNReal.ofReal (n : ℝ) ≠ ∞ := ENNReal.ofReal_ne_top
  have hp : MemLp
      (fun x : EuclideanSpace ℝ (Fin n) =>
        ‖Real.log (Real.log (1 + ‖x‖⁻¹))‖ ^ (ENNReal.ofReal (n : ℝ)).toReal)
      ((ENNReal.ofReal (n : ℝ)) / (ENNReal.ofReal (n : ℝ)))
      (volume.restrict (Metric.ball 0 1)) := by
    rw [ENNReal.toReal_ofReal (le_of_lt hnpos), ENNReal.div_self hq0 hqtop]
    exact h1
  exact (memLp_norm_rpow_iff (p := ENNReal.ofReal (n : ℝ))
    (exercise10_measurable_u (n := n)).aestronglyMeasurable hq0 hqtop).mp hp

/-! ### 二进壳分解 -/

/-- 二进壳 `{2^{-(k+1)} ≤ ‖x‖ < 2^{-k}}`。 -/
noncomputable def exercise10_shell (k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((1 / 2 : ℝ) ^ k) \
    Metric.ball 0 ((1 / 2 : ℝ) ^ (k + 1))

/-- 二进壳可测。 -/
theorem exercise10_shell_measurable (k : ℕ) :
    MeasurableSet (exercise10_shell (n := n) k) :=
  measurableSet_ball.diff measurableSet_ball

/-- 二进壳两两不交。 -/
theorem exercise10_shell_disjoint :
    Pairwise (fun a b =>
      Disjoint (exercise10_shell (n := n) a) (exercise10_shell (n := n) b)) := by
  intro k l hkl
  rw [Set.disjoint_left]
  intro x hx hxl
  simp only [exercise10_shell, Set.mem_diff, Metric.mem_ball, dist_zero_right] at hx hxl
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hxl1, hxl2⟩ := hxl
  rcases lt_or_gt_of_ne hkl with h | h
  · have h1 : (1 / 2 : ℝ) ^ l ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      omega
    linarith
  · have h1 : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (l + 1) := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      omega
    linarith

/-- 单位球挖去原点后是各二进壳的并。 -/
theorem exercise10_ball_sdiff_subset_iUnion_shell :
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0} ⊆
      ⋃ k, exercise10_shell (n := n) k := by
  intro x hx
  obtain ⟨hxball, hx0⟩ := hx
  have hxlt : ‖x‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hxball
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have htend : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hev : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ^ k < ‖x‖ :=
    htend.eventually (isOpen_Iio.mem_nhds hxpos)
  obtain ⟨K, hK⟩ := hev.exists
  set P : ℕ → Prop := fun k => ‖x‖ < (1 / 2 : ℝ) ^ k
  have hP0 : P 0 := by
    simp only [P]
    simpa using hxlt
  have hQ : ∃ j, ¬ P j := ⟨K, by
    simp only [P]
    exact not_lt.mpr (le_of_lt hK)⟩
  have hj1 : 0 < Nat.find hQ := by
    rcases Nat.eq_zero_or_pos (Nat.find hQ) with h | h
    · exfalso
      have hspec := Nat.find_spec hQ
      rw [h] at hspec
      exact hspec hP0
    · exact h
  set k : ℕ := Nat.find hQ - 1
  have hk_succ : k + 1 = Nat.find hQ := by omega
  have hPk : P k := by
    have hlt : k < Nat.find hQ := by omega
    exact not_not.mp (Nat.find_min hQ hlt)
  have hPk1 : ¬ P (k + 1) := by
    rw [hk_succ]
    exact Nat.find_spec hQ
  refine Set.mem_iUnion.mpr ⟨k, ?_⟩
  simp only [exercise10_shell, Set.mem_diff, Metric.mem_ball, dist_zero_right]
  exact ⟨hPk, hPk1⟩

/-- 原点单点测度为零。 -/
theorem exercise10_volume_singleton_zero [NeZero n] :
    volume ({(0 : EuclideanSpace ℝ (Fin n))} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  have hb : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (0 : ℝ)
      = {(0 : EuclideanSpace ℝ (Fin n))} := by
    ext y
    simp
  rw [← hb, EuclideanSpace.volume_closedBall, Fintype.card_fin, ENNReal.ofReal_zero]
  have h0 : (0 : ℝ≥0∞) ^ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact absurd h (NeZero.ne n)
    · exact zero_pow h.ne'
  rw [h0, zero_mul]

/-- **二进壳上的 `lintegral` 估计**：若 `F` 在每个壳上被常数 `c k` 控制，则
`∫⁻_{B(0,1)} F ≤ ∑' k, c k · |B(0,2^{-k})|`。 -/
theorem exercise10_lintegral_ball_le_tsum [NeZero n] {F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {c : ℕ → ℝ≥0∞}
    (h : ∀ k, ∀ x ∈ exercise10_shell (n := n) k, F x ≤ c k) :
    ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, F x ≤
      ∑' k, c k * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((1 / 2 : ℝ) ^ k)) := by
  have hmeas : ∀ k, MeasurableSet (exercise10_shell (n := n) k) :=
    exercise10_shell_measurable
  have hdisj : Pairwise (fun a b =>
      Disjoint (exercise10_shell (n := n) a) (exercise10_shell (n := n) b)) :=
    exercise10_shell_disjoint
  have hcover : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0} ⊆
      ⋃ k, exercise10_shell (n := n) k := exercise10_ball_sdiff_subset_iUnion_shell
  have hsing := exercise10_volume_singleton_zero (n := n)
  have hzero : ∫⁻ x in ({0} : Set (EuclideanSpace ℝ (Fin n))), F x = 0 := by
    have h : volume.restrict ({0} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
      rw [Measure.restrict_eq_zero]
      exact hsing
    rw [h]
    exact lintegral_zero_measure F
  have hunion : ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, F x
      = ∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0}), F x := by
    have h := lintegral_union (μ := volume) (f := F)
      (A := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0})
      (B := {0}) (measurableSet_singleton 0) Set.disjoint_sdiff_left
    have hun : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0}) ∪ {0}
        = Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      ext y
      simp only [Set.mem_union, Set.mem_diff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨h1, _⟩ | rfl)
        · exact h1
        · exact Metric.mem_ball_self zero_lt_one
      · intro h1
        by_cases hy : y = 0
        · exact Or.inr hy
        · exact Or.inl ⟨h1, hy⟩
    rw [hun, hzero, add_zero] at h
    exact h
  calc ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, F x
      = ∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0}), F x := hunion
    _ ≤ ∫⁻ x in (⋃ k, exercise10_shell (n := n) k), F x := lintegral_mono_set hcover
    _ = ∑' k, ∫⁻ x in exercise10_shell (n := n) k, F x := lintegral_iUnion hmeas hdisj F
    _ ≤ ∑' k, c k * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((1 / 2 : ℝ) ^ k)) := by
        apply ENNReal.tsum_le_tsum
        intro k
        calc ∫⁻ x in exercise10_shell (n := n) k, F x
            ≤ ∫⁻ x in exercise10_shell (n := n) k, (fun _ => c k) x := by
              apply lintegral_mono_ae
              filter_upwards [ae_restrict_mem (hmeas k)] with x hx
              exact h k x hx
          _ = c k * volume (exercise10_shell (n := n) k) := by
              rw [lintegral_const]
              simp
          _ ≤ c k * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((1 / 2 : ℝ) ^ k)) := by
              gcongr
              exact Set.diff_subset

/-! ### 候选弱导数的 `Lⁿ` 归属 -/

/-- 候选弱导数的更精细逐点界：`|∂ᵢu(x)| ≤ 1/(‖x‖ log(1+1/‖x‖))`。 -/
theorem exercise10_g_bound' (i : Fin n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    |exercise10_g (n := n) i x| ≤ 1 / (‖x‖ * Real.log (1 + ‖x‖⁻¹)) := by
  have hr : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
  set D : ℝ := ‖x‖ ^ 2 * (‖x‖ + 1) * Real.log (1 + ‖x‖⁻¹) with hDdef
  have hlogpos : (0 : ℝ) < Real.log (1 + ‖x‖⁻¹) := by
    apply Real.log_pos
    have : 0 < ‖x‖⁻¹ := inv_pos.mpr hr
    linarith
  have hDpos : 0 < D := by
    rw [hDdef]
    exact mul_pos (mul_pos (pow_pos hr 2) (by linarith)) hlogpos
  have hxi : |x i| ≤ ‖x‖ := by
    have h := PiLp.norm_apply_le (p := 2) x i
    simpa [Real.norm_eq_abs] using h
  have h1 : |exercise10_g (n := n) i x| = |x i| / D := by
    rw [exercise10_g, ← hDdef, abs_div, abs_neg, abs_of_pos hDpos]
  rw [h1, div_le_iff₀ hDpos]
  have hval : (1 / (‖x‖ * Real.log (1 + ‖x‖⁻¹))) * D = ‖x‖ * (‖x‖ + 1) := by
    rw [hDdef, one_div]
    rw [show ‖x‖ ^ 2 * (‖x‖ + 1) * Real.log (1 + ‖x‖⁻¹)
        = (‖x‖ * Real.log (1 + ‖x‖⁻¹)) * (‖x‖ * (‖x‖ + 1)) by ring]
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (mul_pos hr hlogpos)), one_mul]
  rw [hval]
  nlinarith [hr, hxi]

/-- 二进壳上的候选弱导数估计：`|∂ᵢu| ≤ 2^{k+3}/(k+1)`。 -/
theorem exercise10_g_shell_bound (i : Fin n) {k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ exercise10_shell (n := n) k) :
    ‖exercise10_g (n := n) i x‖ ≤ (2 : ℝ) ^ (k + 3) / ((k + 1 : ℕ) : ℝ) := by
  simp only [exercise10_shell, Set.mem_sdiff, Metric.mem_ball, dist_zero_right] at hx
  obtain ⟨hx1, hx2⟩ := hx
  have hx2' : (1 / 2 : ℝ) ^ (k + 1) ≤ ‖x‖ := by
    by_contra h
    exact hx2 (not_le.mp h)
  have hr : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx2'
  have hxne : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hr
    exact lt_irrefl (0 : ℝ) hr
  -- `log(1+‖x‖⁻¹) ≥ (k+1)/4`
  have hlog_lb : ((k + 1 : ℕ) : ℝ) / 4 ≤ Real.log (1 + ‖x‖⁻¹) := by
    have h2k : ((1 / 2 : ℝ) ^ k)⁻¹ = (2 : ℝ) ^ k := by
      rw [div_pow, one_pow, inv_div, div_one]
    have hinv_lb : (2 : ℝ) ^ k ≤ ‖x‖⁻¹ := by
      rw [← h2k, ← one_div, ← one_div]
      exact one_div_le_one_div_of_le hr (le_of_lt hx1)
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have hlt : ‖x‖ < 1 := by simpa using hx1
      have hgt : (1 : ℝ) < ‖x‖⁻¹ := by
        rw [← one_div]
        exact one_lt_one_div hr hlt
      have h2 : Real.log 2 ≤ Real.log (1 + ‖x‖⁻¹) := by
        apply Real.log_le_log (by norm_num)
        linarith
      have hgoal : ((0 + 1 : ℕ) : ℝ) / 4 ≤ Real.log (1 + ‖x‖⁻¹) := by
        push_cast
        linarith [exercise10_half_le_log_two]
      exact hgoal
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hhalf := exercise10_half_le_log_two
      have hlog_pow : (k : ℝ) * Real.log 2 ≤ Real.log (1 + ‖x‖⁻¹) := by
        have hmono : Real.log ((2 : ℝ) ^ k) ≤ Real.log (1 + ‖x‖⁻¹) := by
          apply Real.log_le_log (by positivity)
          linarith
        rwa [Real.log_pow] at hmono
      have hgoal : ((k + 1 : ℕ) : ℝ) / 4 ≤ Real.log (1 + ‖x‖⁻¹) := by
        push_cast
        nlinarith
      exact hgoal
  -- 分母下界
  have hdenpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) / 4) := by positivity
  have hden : (1 / 2 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) / 4)
      ≤ ‖x‖ * Real.log (1 + ‖x‖⁻¹) := by
    apply mul_le_mul hx2' hlog_lb (by positivity) (le_of_lt hr)
  have hrL : (0 : ℝ) < ‖x‖ * Real.log (1 + ‖x‖⁻¹) := by
    apply mul_pos hr
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / 4 := by positivity
    linarith
  have hg := exercise10_g_bound' (n := n) i hxne
  have halg : (1 : ℝ) / ((1 / 2 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) / 4))
      = (2 : ℝ) ^ (k + 3) / ((k + 1 : ℕ) : ℝ) := by
    have hp : ((1 / 2 : ℝ) ^ (k + 1))⁻¹ = (2 : ℝ) ^ (k + 1) := by
      rw [div_pow, one_pow, inv_div, div_one]
    have h8 : (2 : ℝ) ^ (k + 3) = (2 : ℝ) ^ (k + 1) * 4 := by
      rw [show k + 3 = (k + 1) + 2 by ring, pow_add]
      norm_num
    rw [h8, ← div_div, one_div, hp, div_div_eq_mul_div]
  calc ‖exercise10_g (n := n) i x‖ = |exercise10_g (n := n) i x| := Real.norm_eq_abs _
    _ ≤ 1 / (‖x‖ * Real.log (1 + ‖x‖⁻¹)) := hg
    _ ≤ 1 / ((1 / 2 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) / 4)) :=
        one_div_le_one_div_of_le hdenpos hden
    _ = (2 : ℝ) ^ (k + 3) / ((k + 1 : ℕ) : ℝ) := halg

/-- 候选弱导数的 `Lⁿ(B(0,1))` 归属。 -/
theorem exercise10_memLp_g [NeZero n] (hn : 1 < n) (i : Fin n) :
    MemLp (exercise10_g (n := n) i) (ENNReal.ofReal (n : ℝ))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set K : ℝ≥0∞ := ENNReal.ofReal (√Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) with hKdef
  have hK : K ≠ ⊤ := by
    rw [hKdef]
    exact ENNReal.ofReal_ne_top
  have hvol : ∀ k : ℕ, volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((1 / 2 : ℝ) ^ k))
      = ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ (n : ℝ)) * K := by
    intro k
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity),
      ← Real.rpow_natCast]
  have hshell : ∀ k, ∀ x ∈ exercise10_shell (n := n) k,
      ENNReal.ofReal (‖exercise10_g (n := n) i x‖ ^ (n : ℝ))
        ≤ ENNReal.ofReal (((2 : ℝ) ^ (k + 3) / ((k + 1 : ℕ) : ℝ)) ^ (n : ℝ)) := by
    intro k x hx
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (norm_nonneg _) (exercise10_g_shell_bound i hx) (le_of_lt hnpos))
  have hmain := exercise10_lintegral_ball_le_tsum (n := n)
    (F := fun x : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (‖exercise10_g (n := n) i x‖ ^ (n : ℝ)))
    (c := fun k => ENNReal.ofReal (((2 : ℝ) ^ (k + 3) / ((k + 1 : ℕ) : ℝ)) ^ (n : ℝ)))
    hshell
  have h8 : ∀ k : ℕ, (2 : ℝ) ^ (k + 3) * (1 / 2 : ℝ) ^ k = 8 := by
    intro k
    have h1 : (1 / 2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := by rw [div_pow, one_pow]
    have h2 : (2 : ℝ) ^ (k + 3) = (2 : ℝ) ^ k * 8 := by
      rw [pow_add]
      norm_num
    have hp : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    calc (2 : ℝ) ^ (k + 3) * (1 / 2 : ℝ) ^ k
        = ((2 : ℝ) ^ k * 8) * (1 / (2 : ℝ) ^ k) := by rw [h1, h2]
      _ = 8 * ((2 : ℝ) ^ k * (1 / (2 : ℝ) ^ k)) := by ring
      _ = 8 * 1 := by rw [mul_one_div, div_self hp]
      _ = 8 := by ring
  have hAB : ∀ k : ℕ, ((2 : ℝ) ^ (k + 3) / ((k + 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ k
      = 8 / ((k + 1 : ℕ) : ℝ) := by
    intro k
    calc ((2 : ℝ) ^ (k + 3) / ((k + 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ k
        = ((2 : ℝ) ^ (k + 3) * (1 / 2 : ℝ) ^ k) / ((k + 1 : ℕ) : ℝ) := by ring
      _ = 8 / ((k + 1 : ℕ) : ℝ) := by rw [h8 k]
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal (((2 : ℝ) ^ (k + 3) / ((k + 1 : ℕ) : ℝ)) ^ (n : ℝ)) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((1 / 2 : ℝ) ^ k))
      = ENNReal.ofReal ((8 / ((k + 1 : ℕ) : ℝ)) ^ (n : ℝ)) * K := by
    intro k
    rw [hvol k, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity), hAB k]
  have hbase : Summable (fun k : ℕ => (1 / ((k + 1 : ℕ) : ℝ)) ^ (n : ℝ)) := by
    have h1 : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ n) := by
      have h2 : Summable (fun j : ℕ => 1 / (j : ℝ) ^ n) :=
        (Real.summable_one_div_nat_pow (p := n)).mpr hn
      have h3 := (summable_nat_add_iff (G := ℝ) 1).mpr h2
      simpa only [Nat.cast_add, Nat.cast_one] using h3
    refine h1.congr (fun k => ?_)
    rw [one_div, one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
    norm_num
  have hsumm : Summable (fun k : ℕ => (8 / ((k + 1 : ℕ) : ℝ)) ^ (n : ℝ)) := by
    have h1 : (fun k : ℕ => (8 / ((k + 1 : ℕ) : ℝ)) ^ (n : ℝ))
        = fun k => (8 : ℝ) ^ (n : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) ^ (n : ℝ) := by
      funext k
      rw [show (8 : ℝ) / ((k + 1 : ℕ) : ℝ) = 8 * (1 / ((k + 1 : ℕ) : ℝ)) by ring]
      rw [Real.mul_rpow (by norm_num) (by positivity)]
    rw [h1]
    exact hbase.mul_left _
  have hfin_tsum : (∑' k : ℕ, ENNReal.ofReal ((8 / ((k + 1 : ℕ) : ℝ)) ^ (n : ℝ)) * K) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_right,
      ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK
  have hne : (∑' k, ENNReal.ofReal (((2 : ℝ) ^ (k + 3) / ((k + 1 : ℕ) : ℝ)) ^ (n : ℝ)) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((1 / 2 : ℝ) ^ k))) ≠ ⊤ := by
    have hEq : (∑' k, ENNReal.ofReal (((2 : ℝ) ^ (k + 3) / ((k + 1 : ℕ) : ℝ)) ^ (n : ℝ)) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((1 / 2 : ℝ) ^ k)))
        = ∑' k : ℕ, ENNReal.ofReal ((8 / ((k + 1 : ℕ) : ℝ)) ^ (n : ℝ)) * K := by
      apply tsum_congr
      intro k
      exact hterm k
    rw [hEq]
    exact hfin_tsum
  have hbound_lt : ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ENNReal.ofReal (‖exercise10_g (n := n) i x‖ ^ (n : ℝ)) < ⊤ :=
    lt_of_le_of_lt hmain (lt_top_iff_ne_top.mpr hne)
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) => ‖exercise10_g (n := n) i x‖ ^ (n : ℝ))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    have hcont : Continuous (fun t : ℝ => t ^ (n : ℝ)) :=
      Real.continuous_rpow_const (le_of_lt hnpos)
    exact (hcont.measurable.comp (exercise10_measurable_g (n := n) i).norm).aestronglyMeasurable
  have hint : Integrable
      (fun x : EuclideanSpace ℝ (Fin n) => ‖exercise10_g (n := n) i x‖ ^ (n : ℝ))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hcongr : (fun x : EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal ‖‖exercise10_g (n := n) i x‖ ^ (n : ℝ)‖)
        = fun x => ENNReal.ofReal (‖exercise10_g (n := n) i x‖ ^ (n : ℝ)) := by
      funext x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [hcongr]
    exact hbound_lt
  have hLp1 : MemLp (fun x : EuclideanSpace ℝ (Fin n) => ‖exercise10_g (n := n) i x‖ ^ (n : ℝ)) 1
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    memLp_one_iff_integrable.mpr hint
  have hq0 : ENNReal.ofReal (n : ℝ) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hnpos
  have hqtop : ENNReal.ofReal (n : ℝ) ≠ ∞ := ENNReal.ofReal_ne_top
  have hp : MemLp (fun x : EuclideanSpace ℝ (Fin n) =>
        ‖exercise10_g (n := n) i x‖ ^ (ENNReal.ofReal (n : ℝ)).toReal)
      ((ENNReal.ofReal (n : ℝ)) / (ENNReal.ofReal (n : ℝ)))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    rw [ENNReal.toReal_ofReal (le_of_lt hnpos), ENNReal.div_self hq0 hqtop]
    exact hLp1
  exact (memLp_norm_rpow_iff (p := ENNReal.ofReal (n : ℝ))
    (exercise10_measurable_g (n := n) i).aestronglyMeasurable hq0 hqtop).mp hp

set_option maxHeartbeats 1000000

/-! ### 光滑逼近核与弱导数恒等式 -/

/-- 光滑径向核：`Φ_ε(s) = log log(1 + (s+ε²)^{-\frac{1}{2}})`。 -/
noncomputable def exercise10_Phi (ε s : ℝ) : ℝ :=
  Real.log (Real.log (1 + (s + ε ^ 2) ^ (-(1 / 2) : ℝ)))

/-- `K_ε(x) = log log(1 + (‖x‖²+ε²)^{-\frac{1}{2}})`。 -/
noncomputable def exercise10_K (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  exercise10_Phi ε (‖x‖ ^ 2)

/-- `Φ_ε` 在 `s ≥ 0` 处光滑。 -/
theorem exercise10_contDiffAt_Phi {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (exercise10_Phi ε) s := by
  have hpos : (0 : ℝ) < s + ε ^ 2 := by positivity
  have h1 : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun s : ℝ => s + ε ^ 2) s :=
    contDiffAt_id.add contDiffAt_const
  have h2 : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun s : ℝ => (s + ε ^ 2) ^ (-(1 / 2) : ℝ)) s :=
    h1.rpow_const_of_ne (ne_of_gt hpos)
  have h3 : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun s : ℝ => 1 + (s + ε ^ 2) ^ (-(1 / 2) : ℝ)) s :=
    contDiffAt_const.add h2
  have h3pos : (0 : ℝ) < 1 + (s + ε ^ 2) ^ (-(1 / 2) : ℝ) := by
    have := Real.rpow_pos_of_pos hpos (-(1 / 2) : ℝ)
    linarith
  have h4 : ContDiffAt ℝ (↑(⊤ : ℕ∞))
      (fun s : ℝ => Real.log (1 + (s + ε ^ 2) ^ (-(1 / 2) : ℝ))) s :=
    h3.log (ne_of_gt h3pos)
  exact h4.log (by
    apply ne_of_gt
    exact Real.log_pos (by
      have := Real.rpow_pos_of_pos hpos (-(1 / 2) : ℝ)
      linarith))

/-- `K_ε` 光滑。 -/
theorem exercise10_contDiff_K {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (exercise10_K (n := n) ε) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hsq : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) x :=
    (contDiff_norm_sq (𝕜 := ℝ) (n := (⊤ : ℕ∞))).contDiffAt
  have h := (exercise10_contDiffAt_Phi hε (s := ‖x‖ ^ 2) (by positivity)).comp x hsq
  exact h

/-- `Φ_ε` 的导数。 -/
theorem exercise10_hasDerivAt_Phi {ε : ℝ} (s : ℝ) (hs : 0 < s + ε ^ 2) :
    HasDerivAt (exercise10_Phi ε)
      (-(1 / 2) * (s + ε ^ 2) ^ (-(3 / 2) : ℝ) *
        ((1 + (s + ε ^ 2) ^ (-(1 / 2) : ℝ)) *
          Real.log (1 + (s + ε ^ 2) ^ (-(1 / 2) : ℝ)))⁻¹) s := by
  have hpos : (0 : ℝ) < s + ε ^ 2 := hs
  have hb : HasDerivAt (fun s : ℝ => s + ε ^ 2) 1 s := by
    simpa using (hasDerivAt_id s).add_const (ε ^ 2)
  have h1 : HasDerivAt (fun s : ℝ => (s + ε ^ 2) ^ (-(1 / 2) : ℝ))
      (1 * (-(1 / 2) : ℝ) * (s + ε ^ 2) ^ ((-(1 / 2) : ℝ) - 1)) s :=
    hb.rpow_const (p := (-(1 / 2) : ℝ)) (Or.inl (ne_of_gt hpos))
  have h2 : HasDerivAt (fun s : ℝ => 1 + (s + ε ^ 2) ^ (-(1 / 2) : ℝ))
      (1 * (-(1 / 2) : ℝ) * (s + ε ^ 2) ^ ((-(1 / 2) : ℝ) - 1)) s :=
    h1.const_add 1
  have hq : (0 : ℝ) < 1 + (s + ε ^ 2) ^ (-(1 / 2) : ℝ) := by
    have := Real.rpow_pos_of_pos hpos (-(1 / 2) : ℝ)
    linarith
  have h3 : HasDerivAt (fun s : ℝ => Real.log (1 + (s + ε ^ 2) ^ (-(1 / 2) : ℝ)))
      ((1 * (-(1 / 2) : ℝ) * (s + ε ^ 2) ^ ((-(1 / 2) : ℝ) - 1)) /
        (1 + (s + ε ^ 2) ^ (-(1 / 2) : ℝ))) s :=
    h2.log (ne_of_gt hq)
  have h4 : HasDerivAt (exercise10_Phi ε)
      (((1 * (-(1 / 2) : ℝ) * (s + ε ^ 2) ^ ((-(1 / 2) : ℝ) - 1)) /
        (1 + (s + ε ^ 2) ^ (-(1 / 2) : ℝ))) /
        Real.log (1 + (s + ε ^ 2) ^ (-(1 / 2) : ℝ))) s := by
    have hlog : (0 : ℝ) < Real.log (1 + (s + ε ^ 2) ^ (-(1 / 2) : ℝ)) := by
      apply Real.log_pos
      have hq' : (0 : ℝ) < (s + ε ^ 2) ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hpos _
      linarith
    exact h3.log (ne_of_gt hlog)
  convert h4 using 1
  rw [show ((-(1 / 2) : ℝ) - 1) = -(3 / 2) by ring]
  field_simp

/-- `K_ε` 沿坐标方向的经典导数公式。 -/
theorem exercise10_iterDeriv_K (i : Fin n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (ε : ℝ) :
    (fderiv ℝ (exercise10_K (n := n) ε) x) (EuclideanSpace.single i 1)
      = -x i * (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2) : ℝ) *
          ((1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) *
            Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)))⁻¹ := by
  have hN : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2)
      (2 • innerSL ℝ x) x := by
    have hsq : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) :=
      contDiff_norm_sq (𝕜 := ℝ) (n := (⊤ : ℕ∞))
    have h := (hsq.differentiable (by simp) x).hasFDerivAt
    rwa [fderiv_norm_sq_apply] at h
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + ε ^ 2 := by
    have := norm_pos_iff.mpr hx
    positivity
  have hPhi := exercise10_hasDerivAt_Phi (ε := ε) (‖x‖ ^ 2) hpos
  have hcomp : HasFDerivAt (exercise10_K (n := n) ε)
      ((-(1 / 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2) : ℝ) *
          ((1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) *
            Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)))⁻¹) •
        (2 • innerSL ℝ x)) x := by
    have := hPhi.comp_hasFDerivAt x hN
    exact this
  rw [hcomp.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, one_mul]
  simp
  ring

/-! ### 逐点极限与可积控制 -/

/-- `K_ε → u` 逐点（`x ≠ 0`）。 -/
theorem exercise10_tendsto_K {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ => exercise10_K (n := n) ε x) (𝓝 0)
      (𝓝 (Real.log (Real.log (1 + ‖x‖⁻¹)))) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hq : Tendsto (fun ε : ℝ => (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) (𝓝 0) (𝓝 (‖x‖⁻¹)) := by
    have h := tendsto_radial_smooth (n := n) (α := 1) (x := x) hx
    have h2 : ‖x‖ ^ (-(1 : ℝ)) = ‖x‖⁻¹ := by
      rw [show (-(1 : ℝ)) = -1 by ring, Real.rpow_neg_one]
    rw [h2] at h
    have h' : (fun ε : ℝ => (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ))
        = fun ε => (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 2) := by
      funext ε
      congr 1
      ring
    rw [h']
    exact h
  have hcont : ContinuousAt (fun s : ℝ => Real.log (Real.log (1 + s))) (‖x‖⁻¹) := by
    have hinv : (0 : ℝ) < ‖x‖⁻¹ := inv_pos.mpr hr
    have hp : (0 : ℝ) < 1 + ‖x‖⁻¹ := by linarith
    have hl : (0 : ℝ) < Real.log (1 + ‖x‖⁻¹) := Real.log_pos (by linarith)
    have hinner : ContinuousAt (fun s : ℝ => Real.log (1 + s)) (‖x‖⁻¹) :=
      (continuousAt_const.add continuousAt_id).log (ne_of_gt hp)
    exact hinner.log (ne_of_gt hl)
  have hmain := hcont.tendsto.comp hq
  have hfun : (fun ε : ℝ => exercise10_K (n := n) ε x)
      = fun ε => Real.log (Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ))) := by
    funext ε
    rfl
  rw [hfun]
  exact hmain

/-- 候选弱导数的极限：`∂ᵢK_ε(x) → ∂ᵢu(x)`（`x ≠ 0`）。 -/
theorem exercise10_tendsto_iterDeriv_K {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (i : Fin n) :
    Tendsto (fun ε : ℝ => (fderiv ℝ (exercise10_K (n := n) ε) x) (EuclideanSpace.single i 1))
      (𝓝 0) (𝓝 (exercise10_g (n := n) i x)) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hq : Tendsto (fun ε : ℝ => (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) (𝓝 0) (𝓝 (‖x‖⁻¹)) := by
    have h := tendsto_radial_smooth (n := n) (α := 1) (x := x) hx
    have h2 : ‖x‖ ^ (-(1 : ℝ)) = ‖x‖⁻¹ := by
      rw [show (-(1 : ℝ)) = -1 by ring, Real.rpow_neg_one]
    rw [h2] at h
    have h' : (fun ε : ℝ => (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ))
        = fun ε => (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 2) := by
      funext ε
      congr 1
      ring
    rw [h']
    exact h
  have h3 : Tendsto (fun ε : ℝ => (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2) : ℝ)) (𝓝 0)
      (𝓝 (‖x‖ ^ (-(3 : ℝ)))) := by
    have h := tendsto_radial_smooth (n := n) (α := 3) (x := x) hx
    have h' : (fun ε : ℝ => (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2) : ℝ))
        = fun ε => (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 : ℝ) / 2) := by
      funext ε
      congr 1
      ring
    rw [h']
    exact h
  have hB : Tendsto (fun ε : ℝ => (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) *
      Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ))) (𝓝 0)
      (𝓝 ((1 + ‖x‖⁻¹) * Real.log (1 + ‖x‖⁻¹))) := by
    have hinv : (0 : ℝ) < ‖x‖⁻¹ := inv_pos.mpr hr
    have hp : (0 : ℝ) < 1 + ‖x‖⁻¹ := by linarith
    have hcont : ContinuousAt (fun s : ℝ => (1 + s) * Real.log (1 + s)) (‖x‖⁻¹) := by
      have hl : ContinuousAt (fun s : ℝ => Real.log (1 + s)) (‖x‖⁻¹) :=
        (continuousAt_const.add continuousAt_id).log (ne_of_gt hp)
      exact (continuousAt_const.add continuousAt_id).mul hl
    exact hcont.tendsto.comp hq
  have hB0 : (1 + ‖x‖⁻¹) * Real.log (1 + ‖x‖⁻¹) ≠ 0 := by
    have hinv : (0 : ℝ) < ‖x‖⁻¹ := inv_pos.mpr hr
    have hp : (0 : ℝ) < 1 + ‖x‖⁻¹ := by linarith
    have hl : (0 : ℝ) < Real.log (1 + ‖x‖⁻¹) := Real.log_pos (by linarith)
    positivity
  have hlim : Tendsto (fun ε : ℝ => -x i * (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2) : ℝ) *
      ((1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) *
        Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)))⁻¹) (𝓝 0)
      (𝓝 (-x i * ‖x‖ ^ (-(3 : ℝ)) * ((1 + ‖x‖⁻¹) * Real.log (1 + ‖x‖⁻¹))⁻¹)) := by
    have h1 : Tendsto (fun ε : ℝ => -x i * (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2) : ℝ)) (𝓝 0)
        (𝓝 (-x i * ‖x‖ ^ (-(3 : ℝ)))) := h3.const_mul (-x i)
    have h2 : Tendsto (fun ε : ℝ => ((1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) *
        Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)))⁻¹) (𝓝 0)
        (𝓝 (((1 + ‖x‖⁻¹) * Real.log (1 + ‖x‖⁻¹))⁻¹)) := hB.inv₀ hB0
    have := h1.mul h2
    simpa only [mul_assoc] using this
  have hE : -x i * ‖x‖ ^ (-(3 : ℝ)) * ((1 + ‖x‖⁻¹) * Real.log (1 + ‖x‖⁻¹))⁻¹
      = exercise10_g (n := n) i x := by
    have hrne : (‖x‖ : ℝ) ≠ 0 := ne_of_gt hr
    have h1 : ‖x‖ ^ (-(3 : ℝ)) = ((‖x‖ : ℝ) ^ 3)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hr)]
      norm_num
    have hlogne : Real.log (1 + ‖x‖⁻¹) ≠ 0 := by
      apply ne_of_gt
      exact Real.log_pos (by
        have := inv_pos.mpr hr
        linarith)
    have h1ne : (1 : ℝ) + ‖x‖⁻¹ ≠ 0 := by
      have := inv_pos.mpr hr
      positivity
    rw [h1, exercise10_g]
    field_simp
  have hfun : ∀ ε : ℝ, (fderiv ℝ (exercise10_K (n := n) ε) x) (EuclideanSpace.single i 1)
      = -x i * (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2) : ℝ) *
          ((1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) *
            Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)))⁻¹ :=
    fun ε => exercise10_iterDeriv_K i hx ε
  rw [show (fun ε : ℝ => (fderiv ℝ (exercise10_K (n := n) ε) x)
        (EuclideanSpace.single i 1))
      = fun ε => -x i * (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2) : ℝ) *
          ((1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) *
            Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)))⁻¹ from funext hfun]
  rw [← hE]
  exact hlim

/-- 闭球上的控制：`|K_ε| ≤ |u| + C_R`（`0 < ε ≤ 1`，`‖x‖ ≤ R`，`x ≠ 0`）。 -/
theorem exercise10_K_abs_le {ε R : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hxR : ‖x‖ ≤ R) :
    |exercise10_K (n := n) ε x| ≤
      |Real.log (Real.log (1 + ‖x‖⁻¹))| +
        |Real.log (Real.log (1 + (R ^ 2 + 1) ^ (-(1 / 2) : ℝ)))| := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hinvpos : (0 : ℝ) < ‖x‖⁻¹ := inv_pos.mpr hr
  have hR2 : (0 : ℝ) < R ^ 2 + 1 := by positivity
  have hx2eps : ‖x‖ ^ 2 + ε ^ 2 ≤ R ^ 2 + 1 := by
    nlinarith [hxR, hε0, hε1, norm_nonneg x, sq_nonneg ε]
  have hq_ge : (R ^ 2 + 1) ^ (-(1 / 2) : ℝ) ≤ (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < ‖x‖ ^ 2 + ε ^ 2) hx2eps
      (by norm_num)
  have hq_le : (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ) ≤ ‖x‖⁻¹ := by
    have h1 : (0 : ℝ) < ‖x‖ ^ 2 := by positivity
    have h2 : ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg ε]
    have h := Real.rpow_le_rpow_of_nonpos h1 h2 (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
    rwa [norm_sq_rpow_eq, show 2 * (-(1 / 2) : ℝ) = -1 by ring, Real.rpow_neg_one] at h
  have h1c : (0 : ℝ) < 1 + (R ^ 2 + 1) ^ (-(1 / 2) : ℝ) := by positivity
  have h1q : (0 : ℝ) < 1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ) := by positivity
  have h1r : (0 : ℝ) < 1 + ‖x‖⁻¹ := by linarith
  have hstep1 : Real.log (1 + (R ^ 2 + 1) ^ (-(1 / 2) : ℝ)) ≤
      Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) :=
    Real.log_le_log h1c (by linarith)
  have hstep2 : Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) ≤
      Real.log (1 + ‖x‖⁻¹) :=
    Real.log_le_log h1q (by linarith)
  have hAc : (0 : ℝ) < Real.log (1 + (R ^ 2 + 1) ^ (-(1 / 2) : ℝ)) :=
    Real.log_pos (by linarith [Real.rpow_pos_of_pos hR2 (-(1 / 2) : ℝ)])
  have hAq : (0 : ℝ) < Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) :=
    Real.log_pos (by
      linarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < ‖x‖ ^ 2 + ε ^ 2)
        (-(1 / 2) : ℝ)])
  have hle1 : Real.log (Real.log (1 + (R ^ 2 + 1) ^ (-(1 / 2) : ℝ))) ≤
      Real.log (Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ))) :=
    Real.log_le_log hAc hstep1
  have hle2 : Real.log (Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ))) ≤
      Real.log (Real.log (1 + ‖x‖⁻¹)) :=
    Real.log_le_log hAq hstep2
  have hK : exercise10_K (n := n) ε x
      = Real.log (Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ))) := rfl
  rw [hK, abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (Real.log (1 + (R ^ 2 + 1) ^ (-(1 / 2) : ℝ)))),
      neg_abs_le (Real.log (Real.log (1 + ‖x‖⁻¹))), hle1,
      abs_nonneg (Real.log (Real.log (1 + ‖x‖⁻¹)))]
  · linarith [le_abs_self (Real.log (Real.log (1 + ‖x‖⁻¹))),
      le_abs_self (Real.log (Real.log (1 + (R ^ 2 + 1) ^ (-(1 / 2) : ℝ)))),
      abs_nonneg (Real.log (Real.log (1 + (R ^ 2 + 1) ^ (-(1 / 2) : ℝ))))]

/-- 候选弱导数的控制：`|∂ᵢK_ε(x)| ≤ ‖x‖⁻¹`。 -/
theorem exercise10_iterDeriv_K_abs_le (i : Fin n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (ε : ℝ) :
    |(fderiv ℝ (exercise10_K (n := n) ε) x) (EuclideanSpace.single i 1)| ≤
      ‖x‖ ^ (-(1 : ℝ)) := by
  rw [exercise10_iterDeriv_K i hx ε]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  have hqpos : (0 : ℝ) < (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hpos _
  have hlogpos : (0 : ℝ) < Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) :=
    Real.log_pos (by linarith)
  have hdenpos : (0 : ℝ) < (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) *
      Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) :=
    mul_pos (by linarith) hlogpos
  have hlogq : (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ) ≤
      (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) *
        Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) := by
    have h := exercise10_div_one_add_le_log hqpos
    have h1 : (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ) /
        (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) *
          (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) =
        (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ) := by
      field_simp
    calc (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)
        = (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ) /
            (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) *
              (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) := h1.symm
      _ ≤ Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) *
            (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_right h (by linarith)
      _ = (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) *
            Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) := by ring
  have hinv : ((1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) *
      Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)))⁻¹ ≤
      ((‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ))⁻¹ := by
    rw [inv_le_inv₀ hdenpos hqpos]
    exact hlogq
  have hqinv : ((‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ))⁻¹
      = (‖x‖ ^ 2 + ε ^ 2) ^ ((1 / 2) : ℝ) := by
    rw [← Real.rpow_neg (le_of_lt hpos)]
    norm_num
  have hxi : |x i| ≤ ‖x‖ := by
    have h := PiLp.norm_apply_le (p := 2) x i
    simpa [Real.norm_eq_abs] using h
  have hpow : (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2) : ℝ) * (‖x‖ ^ 2 + ε ^ 2) ^ ((1 / 2) : ℝ)
      = (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hpos]
    congr 1
    ring
  have hA0 : (0 : ℝ) ≤ (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2) : ℝ) :=
    Real.rpow_nonneg (le_of_lt hpos) _
  have hkey : |x i| * (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2) : ℝ) *
      ((1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) *
        Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)))⁻¹
      ≤ ‖x‖ * (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 : ℝ)) := by
    calc |x i| * (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2) : ℝ) *
          ((1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) *
            Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)))⁻¹
        ≤ ‖x‖ * (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2) : ℝ) *
            ((‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ))⁻¹ := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hxi hA0) hinv
            (le_of_lt (inv_pos.mpr hdenpos)) (by positivity)
      _ = ‖x‖ * (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 : ℝ)) := by
          rw [hqinv, ← hpow]
          ring
  have hle : ‖x‖ * (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 : ℝ)) ≤ ‖x‖ * (‖x‖ ^ 2) ^ (-(1 : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg x)
    apply Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg ε])
      (by norm_num : (-(1 : ℝ)) ≤ 0)
  have hfin : ‖x‖ * (‖x‖ ^ 2) ^ (-(1 : ℝ)) = ‖x‖ ^ (-(1 : ℝ)) := by
    have hne : (‖x‖ : ℝ) ≠ 0 := ne_of_gt hr
    have h2 : (‖x‖ ^ 2 : ℝ) = ‖x‖ * ‖x‖ := by ring
    rw [Real.rpow_neg_one, Real.rpow_neg_one, h2, mul_inv_rev,
      show ‖x‖ * (‖x‖⁻¹ * ‖x‖⁻¹) = ‖x‖ * ‖x‖⁻¹ * ‖x‖⁻¹ by ring,
      mul_inv_cancel₀ hne, one_mul]
  have habs : |(-x i * (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2) : ℝ) *
        ((1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) *
          Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)))⁻¹)|
      = |x i| * (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2) : ℝ) *
          ((1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)) *
            Real.log (1 + (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2) : ℝ)))⁻¹ := by
    rw [abs_mul, abs_mul, abs_neg, abs_inv, abs_of_pos hdenpos, abs_of_nonneg hA0]
  rw [habs]
  exact le_trans (le_trans hkey hle) (le_of_eq hfin)

/-! ### 弱导数恒等式与主定理 -/

/-- **习题 10 的弱导数**：`∂ᵢu(x) = -xᵢ/(‖x‖²(‖x‖+1)log(1+1/‖x‖))`。 -/
theorem exercise10_hasWeakDeriv [NeZero n] (hn : 1 < n) (i : Fin n) :
    HasWeakDeriv (fun x : EuclideanSpace ℝ (Fin n) => Real.log (Real.log (1 + ‖x‖⁻¹)))
      (exercise10_g (n := n) i) i := by
  refine ⟨exercise10_locallyIntegrable_u, exercise10_locallyIntegrable_g hn i, ?_⟩
  intro φ hφ hc
  classical
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)
    with hψdef
  have hψ_cont : Continuous ψ := continuous_fderiv_apply hφ _
  have hψ_supp : HasCompactSupport ψ := hasCompactSupport_fderiv_apply hc _
  -- 支撑落在某闭球内
  obtain ⟨R₀, hR₀⟩ : ∃ R : ℝ, tsupport ψ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
    (hψ_supp.isCompact.isBounded).subset_closedBall 0
  set R : ℝ := max R₀ 1 with hRdef
  have hR1 : (1 : ℝ) ≤ R := le_max_right _ _
  have hR : tsupport ψ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  -- 常数与支配函数
  set C : ℝ := |Real.log (Real.log (1 + (R ^ 2 + 1) ^ (-(1 / 2) : ℝ)))| with hCdef
  have hCnn : (0 : ℝ) ≤ C := abs_nonneg _
  -- 左端支配函数可积
  have hψ_abs_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) => |ψ x|) :=
    continuous_abs.comp hψ_cont
  have hψ_abs_supp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) => |ψ x|) :=
    hψ_supp.abs
  have hψ_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) => |ψ x|) volume :=
    hψ_abs_cont.integrable_of_hasCompactSupport hψ_abs_supp
  have hu_abs : LocallyIntegrable
      (fun x : EuclideanSpace ℝ (Fin n) => |Real.log (Real.log (1 + ‖x‖⁻¹))|) volume :=
    (exercise10_locallyIntegrable_u (n := n)).mono
      (exercise10_measurable_u (n := n)).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simp)
  have hLu : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      |Real.log (Real.log (1 + ‖x‖⁻¹))| * |ψ x|) volume := by
    have h := hu_abs.integrable_smul_right_of_hasCompactSupport hψ_abs_cont hψ_abs_supp
    simpa only [smul_eq_mul] using h
  have hLC : Integrable (fun x : EuclideanSpace ℝ (Fin n) => C * |ψ x|) volume := by
    have h := hψ_int.const_mul C
    simpa only [smul_eq_mul] using h
  have hboundL : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (|Real.log (Real.log (1 + ‖x‖⁻¹))| + C) * |ψ x|) volume := by
    have := hLu.add hLC
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    ring
  -- 右端支配函数可积
  have hnorm_abs : LocallyIntegrable
      (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-(1 : ℝ))) volume := by
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact locallyIntegrable_norm_rpow (n := n) (by linarith)
  have hφ_abs_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) => |φ x|) :=
    continuous_abs.comp hφ.continuous
  have hφ_abs_supp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) => |φ x|) := hc.abs
  have hboundR : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      ‖x‖ ^ (-(1 : ℝ)) * |φ x|) volume := by
    have h := hnorm_abs.integrable_smul_right_of_hasCompactSupport hφ_abs_cont hφ_abs_supp
    simpa only [smul_eq_mul] using h
  -- 序列 `ε_k = 1/(k+1)`
  set e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with he
  have hepos : ∀ k, 0 < e k := by
    intro k
    simp only [he]
    positivity
  have he1 : ∀ k, e k ≤ 1 := by
    intro k
    simp only [he]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [he] using h1
  -- 左端取极限
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simp only [not_not, Set.mem_setOf_eq]
    exact exercise10_volume_singleton_zero (n := n)
  have hL : Tendsto (fun k : ℕ => ∫ x, exercise10_K (n := n) (e k) x * ψ x) atTop
      (𝓝 (∫ x, Real.log (Real.log (1 + ‖x‖⁻¹)) * ψ x)) := by
    refine tendsto_integral_of_dominated_convergence (μ := volume)
      (fun x => (|Real.log (Real.log (1 + ‖x‖⁻¹))| + C) * |ψ x|)
      (fun k => ((exercise10_contDiff_K (hepos k)).continuous.aestronglyMeasurable).mul
        hψ_cont.aestronglyMeasurable) hboundL (fun k => ?_) ?_
    · filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hψ0 : ψ x = 0
      · rw [hψ0, abs_zero, mul_zero]
        positivity
      · have hxmem : x ∈ tsupport ψ := subset_tsupport ψ hψ0
        have hxR : ‖x‖ ≤ R := by
          have := hR hxmem
          rwa [Metric.mem_closedBall, dist_zero_right] at this
        have hK := exercise10_K_abs_le (hepos k) (he1 k) hx hxR
        simpa only [hCdef] using mul_le_mul_of_nonneg_right hK (abs_nonneg _)
    · filter_upwards [hae] with x hx
      have h1 : Tendsto (fun k : ℕ => exercise10_K (n := n) (e k) x) atTop
          (𝓝 (Real.log (Real.log (1 + ‖x‖⁻¹)))) :=
        (exercise10_tendsto_K hx).comp he0
      exact h1.mul tendsto_const_nhds
  -- 右端取极限
  have hR : Tendsto (fun k : ℕ => ∫ x,
      ((fderiv ℝ (exercise10_K (n := n) (e k)) x) (EuclideanSpace.single i 1)) * φ x) atTop
      (𝓝 (∫ x, exercise10_g (n := n) i x * φ x)) := by
    refine tendsto_integral_of_dominated_convergence (μ := volume)
      (fun x => ‖x‖ ^ (-(1 : ℝ)) * |φ x|)
      (fun k => (continuous_fderiv_apply (exercise10_contDiff_K (hepos k)) _).aestronglyMeasurable.mul
        hφ.continuous.aestronglyMeasurable) hboundR (fun k => ?_) ?_
    · filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (exercise10_iterDeriv_K_abs_le i hx (e k)) (abs_nonneg _)
    · filter_upwards [hae] with x hx
      have h1 : Tendsto (fun k : ℕ => (fderiv ℝ (exercise10_K (n := n) (e k)) x)
          (EuclideanSpace.single i 1)) atTop (𝓝 (exercise10_g (n := n) i x)) :=
        (exercise10_tendsto_iterDeriv_K hx i).comp he0
      exact h1.mul tendsto_const_nhds
  -- 每个 `k` 的弱导数恒等式
  have hkey : ∀ k : ℕ, (∫ x, exercise10_K (n := n) (e k) x * ψ x)
      = -∫ x, ((fderiv ℝ (exercise10_K (n := n) (e k)) x)
          (EuclideanSpace.single i 1)) * φ x := by
    intro k
    have hwd := hasWeakDeriv_of_contDiff (exercise10_contDiff_K (hepos k)) i
    have h := hwd.integral_eq_neg hφ hc
    simpa only [hψdef] using h
  have hEq : (fun k : ℕ => -∫ x, ((fderiv ℝ (exercise10_K (n := n) (e k)) x)
        (EuclideanSpace.single i 1)) * φ x)
      = fun k : ℕ => ∫ x, exercise10_K (n := n) (e k) x * ψ x := by
    funext k
    rw [hkey k]
  rw [← hEq] at hL
  exact tendsto_nhds_unique hL hR.neg

/-- **习题 10**：`n > 1` 时 `u(x) = log log(1 + 1/|x|)` 属于 `W^{1,n}(B(0,1))`，
尽管它是无界的（`x → 0` 时 `u → +∞`）。 -/
theorem exercise10_loglog_memWkp [NeZero n] (hn : 1 < n) :
    MemWkpOn (ENNReal.ofReal n) 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun x => Real.log (Real.log (1 + ‖x‖⁻¹))) := by
  rw [memWkpOn_one_iff]
  exact ⟨exercise10_memLp_u, fun i =>
    ⟨exercise10_g (n := n) i, exercise10_hasWeakDeriv hn i, exercise10_memLp_g hn i⟩⟩


/-! ## 习题 11：零集测度为正的 Poincaré 不等式 -/

set_option maxHeartbeats 2400000 in
/-- **习题 11**（`section-10.tex` 第 67–74 行，`enumerate` 第 11 项）
对应笔记 `exercise:ch05-11强形式`（`section-10.tex` 第 136–146 行）

笔记原文：
> 固定 $\alpha>0$，令 $U=B^{0}(0,1)$。证明存在常数 $C$，只依赖于 $n$ 与 $\alpha$，使
> $$\int_{U}u^{2}\,\mathrm{d}x\leqslant C\int_{U}|Du|^{2}\,\mathrm{d}x,$$
> 只要
> $$|\{x\in U\mid u(x)=0\}|\geqslant\alpha,\qquad u\in H^{1}(U).$$

陈述对照（$B=B(0,1)$，$\mu=\mathrm{vol}\llcorner B$）：
  - 笔记「$u\in H^{1}(U)$」↔ `h : MemHkOn 1 B u`（本库 `H^1 = W^{1,2}`）；
  - 笔记「$|\{x\mid u(x)=0\}|\geqslant\alpha$」↔
    `ENNReal.ofReal α ≤ volume {x ∈ B | u x = 0}`；
  - 笔记左端「$\int_U u^2\,\mathrm{d}x$」↔ `eLpNorm u 2 μ`
    （即 $(\int_U u^2)^{1/2}$；两边开平方等价）；
  - 笔记右端「$C\int_U|Du|^2\,\mathrm{d}x$」↔
    `ENNReal.ofReal C * weakGradENormLoc 2 B u _`，其中 `weakGradENormLoc` 是
    $\sum_i\|D_iu\|_{L^2(B)}$。它与 $\|Du\|_{L^2(B)}$ 只差 $\sqrt n$ 的因子，
    故与笔记的 $\int_U|Du|^2$ 等价；
  - 常数 $C$ 只依赖 $n$ 与 $\alpha$：本证明取
    $C=\bigl(1+\sqrt{|B|/\alpha}\bigr)C_0$，$C_0$ 是球上均值 Poincaré 的常数（只依赖 $n$）。

右端**不含** $\|u\|_{L^2}$ 项，这正是笔记的强形式。

**证明**：
1. 球上均值 Poincaré（`ch05_ballPoincareInequality`，$p=2$銆$x=0$銆$r=1$，常数 $C_0$）
   给出 $\|u-(u)_B\|_{L^2(B)}\le C_0\|Du\|_{L^2(B)}$；
2. 零集给出均值界：在 $\{u=0\}\cap B$ 上 $(u-(u)_B)^2=(u)_B^2$，故
   $\alpha (u)_B^2\le\int_B(u-(u)_B)^2$，即
   $|(u)_B|\le\alpha^{-1/2}\|u-(u)_B\|_{L^2}$，从而
   $\|(u)_B\|_{L^2(B)}\le\sqrt{|B|/\alpha}\,\|u-(u)_B\|_{L^2(B)}$；
3. 三角不等式 $\|u\|_{L^2}\le\|u-(u)_B\|_{L^2}+\|(u)_B\|_{L^2}$ 合并。

零集只对几乎处处可测的 `u` 有意义，而 `MemHkOn` 只给出 a.e. 强可测；
证明取 `u` 的一个可测代表元 `u'`，并证两个零集只差一个零测集
（`hZe`），从而把它们的测度对齐。 -/
theorem exercise11_poincare_zero_set [NeZero n] {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (h : MemHkOn 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) u),
      ENNReal.ofReal α ≤ volume {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 | u x = 0} →
      eLpNorm u 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ≤
        ENNReal.ofReal C *
          weakGradENormLoc 2 (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) u
            (extMemWkpOnLoc.of_memWkpOn h) := by
  classical
  set B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1 with hBdef
  have hBopen : IsOpen B := by rw [hBdef]; exact Metric.isOpen_ball
  have hBmeas : MeasurableSet B := hBopen.measurableSet
  have hBtop : volume B < ⊤ := by
    rw [hBdef]
    exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).measure_lt_top
  have hBne : volume B ≠ 0 := by
    rw [hBdef]; exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne'
  have hBvpos : 0 < (volume B).toReal := ENNReal.toReal_pos hBne hBtop.ne
  haveI : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hBtop⟩
  obtain ⟨C₀, hC₀pos, hC₀⟩ := ch05_ballPoincareInequality (n := n) (p := 2) (by norm_num)
  refine ⟨(1 + Real.sqrt ((volume B).toReal / α)) * C₀, by positivity, ?_⟩
  intro u h hZmem
  set μ := volume.restrict B with hμdef
  have huext : extMemWkpOnLoc 2 1 B u := extMemWkpOnLoc.of_memWkpOn h
  have huLp : MemLp u 2 μ := by
    obtain ⟨g, hg, hgl⟩ := h [] (by simp : ([] : MultiIndex n).length ≤ 1)
    rw [show g = u from hg] at hgl
    exact hgl
  set M : ℝ := ⨍ z in B, u z with hMdef
  have hsubLp : MemLp (fun x => u x - M) 2 μ := huLp.sub (memLp_const M)
  -- ── 球上均值 Poincaré（右端只含 `Du`）
  have hP : eLpNorm (fun y => u y - M) 2 μ ≤
      ENNReal.ofReal C₀ * weakGradENormLoc 2 B u huext := by
    have h := hC₀ (0 : EuclideanSpace ℝ (Fin n)) 1 one_pos u huext
    simpa [hBdef, hMdef, hμdef, ENNReal.ofReal_one, mul_one] using h
  -- ── 可测代表元
  have huAEm : AEMeasurable u μ := huLp.aestronglyMeasurable.aemeasurable
  obtain ⟨u', hu'meas, -, hu'eq⟩ := huAEm.exists_ae_eq_range_subset (t := Set.univ)
    (Filter.Eventually.of_forall fun x => Set.mem_univ x) ⟨0, Set.mem_univ 0⟩
  -- ── 零集
  set Z : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ B | u x = 0} with hZdef
  set Z' : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ B | u' x = 0} with hZ'def
  have hZ'meas : MeasurableSet Z' := by
    rw [hZ'def]
    exact hBmeas.inter (hu'meas (measurableSet_singleton 0))
  set N : Set (EuclideanSpace ℝ (Fin n)) := B ∩ {x | u x ≠ u' x} with hNdef
  have hN : volume N = 0 := by
    have h1 : μ {x : EuclideanSpace ℝ (Fin n) | u x ≠ u' x} = 0 := by
      rw [← MeasureTheory.ae_iff]
      exact hu'eq
    have h2 : μ {x : EuclideanSpace ℝ (Fin n) | u x ≠ u' x} = volume N := by
      rw [hμdef, Measure.restrict_apply₀' hBmeas.nullMeasurableSet, hNdef]
      exact congrArg volume (Set.inter_comm _ _)
    rw [h2] at h1
    exact h1
  have hZe : volume Z = volume Z' := by
    have hsub1 : Z ⊆ Z' ∪ N := by
      intro x hx
      simp only [hZdef, Set.mem_ofPred_eq, Set.mem_union, hNdef, Set.mem_inter_iff] at hx ⊢
      by_cases hux : u x = u' x
      · exact Or.inl ⟨hx.1, by rw [← hux]; exact hx.2⟩
      · exact Or.inr ⟨hx.1, hux⟩
    have hsub2 : Z' ⊆ Z ∪ N := by
      intro x hx
      simp only [hZ'def, Set.mem_ofPred_eq, Set.mem_union, hNdef, Set.mem_inter_iff] at hx ⊢
      by_cases hux : u x = u' x
      · exact Or.inl ⟨hx.1, by rw [hux]; exact hx.2⟩
      · exact Or.inr ⟨hx.1, hux⟩
    have h1 : volume Z ≤ volume Z' := by
      calc volume Z ≤ volume (Z' ∪ N) := measure_mono hsub1
        _ ≤ volume Z' + volume N := measure_union_le _ _
        _ = volume Z' := by rw [hN, add_zero]
    have h2 : volume Z' ≤ volume Z := by
      calc volume Z' ≤ volume (Z ∪ N) := measure_mono hsub2
        _ ≤ volume Z + volume N := measure_union_le _ _
        _ = volume Z := by rw [hN, add_zero]
    exact le_antisymm h1 h2
  have hZmem' : ENNReal.ofReal α ≤ volume Z' := by rw [← hZe]; exact hZmem
  have hZ'zero : ∀ᵐ x ∂(volume.restrict Z'), u x = 0 := by
    have h1 : ∀ᵐ x ∂(volume.restrict Z'), u' x = 0 := by
      rw [ae_restrict_iff' hZ'meas]
      exact Filter.Eventually.of_forall fun x hx => hx.2
    have h2 : u =ᵐ[(volume.restrict B).restrict Z'] u' := ae_restrict_of_ae hu'eq
    have h3 : (volume.restrict B).restrict Z' = volume.restrict Z' := by
      rw [Measure.restrict_restrict hZ'meas]
      congr 1
      exact Set.inter_eq_left.mpr (fun x hx => hx.1)
    rw [h3] at h2
    filter_upwards [h2, h1] with x hx1 hx2
    rw [hx1, hx2]
  -- ── 零集上的质量下界
  have hkey : ENNReal.ofReal (α * M ^ 2) ≤ ∫⁻ x in B, ENNReal.ofReal ((u x - M) ^ 2) := by
    have h1 : ENNReal.ofReal (α * M ^ 2) = ENNReal.ofReal (M ^ 2) * ENNReal.ofReal α := by
      rw [ENNReal.ofReal_mul hα.le, mul_comm]
    rw [h1]
    calc ENNReal.ofReal (M ^ 2) * ENNReal.ofReal α
        ≤ ENNReal.ofReal (M ^ 2) * volume Z' := by gcongr
      _ = ∫⁻ x in Z', ENNReal.ofReal (M ^ 2) := by
          rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ = ∫⁻ x in Z', ENNReal.ofReal ((u x - M) ^ 2) := by
          apply lintegral_congr_ae
          filter_upwards [hZ'zero] with x hx
          rw [hx]
          congr 1
          ring
      _ ≤ ∫⁻ x in B, ENNReal.ofReal ((u x - M) ^ 2) := lintegral_mono_set (fun x hx => hx.1)
  have hsubInt : Integrable (fun x => (u x - M) ^ 2) μ := hsubLp.integrable_sq
  have hnn : 0 ≤ᵐ[μ] fun x => (u x - M) ^ 2 :=
    Filter.Eventually.of_forall fun x => sq_nonneg _
  have hreal : α * M ^ 2 ≤ ∫ x, (u x - M) ^ 2 ∂μ := by
    have hof : ENNReal.ofReal (∫ x, (u x - M) ^ 2 ∂μ)
        = ∫⁻ x in B, ENNReal.ofReal ((u x - M) ^ 2) := by
      rw [show (∫⁻ x in B, ENNReal.ofReal ((u x - M) ^ 2))
          = ∫⁻ x, ENNReal.ofReal ((u x - M) ^ 2) ∂μ from rfl]
      exact ofReal_integral_eq_lintegral_ofReal hsubInt hnn
    rw [← hof] at hkey
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => sq_nonneg _)).mp hkey
  -- ── `L²` 范数与均值
  set A : ℝ := lpNorm (fun x => u x - M) 2 μ with hAdef
  have hAnonneg : 0 ≤ A := lpNorm_nonneg
  have hAeq : ENNReal.ofReal A = eLpNorm (fun x => u x - M) 2 μ := by
    rw [hAdef]
    exact ofReal_lpNorm hsubLp
  have hAsq : A ^ 2 = ∫ x, (u x - M) ^ 2 ∂μ := by
    have hIeq : ∫ x, ‖u x - M‖ ^ (2 : ℝ) ∂μ = ∫ x, (u x - M) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have hsqrt : lpNorm (fun x => u x - M) 2 μ = Real.sqrt (∫ x, (u x - M) ^ 2 ∂μ) := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by norm_num)
        hsubLp.aestronglyMeasurable]
      rw [show ((2 : ℝ≥0∞).toReal) = (2 : ℝ) from by norm_num]
      rw [hIeq, show ((2 : ℝ)⁻¹) = (1 / 2 : ℝ) from by norm_num]
      exact (Real.sqrt_eq_rpow _).symm
    rw [hAdef, hsqrt, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]
  have hWtop : weakGradENormLoc 2 B u huext < ⊤ := weakGradENormLoc_lt_top huext
  have hAle : A ≤ C₀ * (weakGradENormLoc 2 B u huext).toReal := by
    have h1 : ENNReal.ofReal A ≤ ENNReal.ofReal C₀ * weakGradENormLoc 2 B u huext := by
      rw [hAeq]; exact hP
    have hmul : ENNReal.ofReal C₀ * weakGradENormLoc 2 B u huext ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWtop.ne
    have h2 := ENNReal.toReal_mono hmul h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀pos.le, ENNReal.toReal_ofReal hAnonneg] at h2
    exact h2
  -- ── 均值由零集控制
  have hMsq : M ^ 2 * (volume B).toReal ≤ A ^ 2 * ((volume B).toReal / α) := by
    have hprod : α * M ^ 2 * (volume B).toReal
        ≤ (∫ x, (u x - M) ^ 2 ∂μ) * (volume B).toReal :=
      mul_le_mul_of_nonneg_right hreal (le_of_lt hBvpos)
    rw [hAsq, ← mul_div_assoc, le_div_iff₀ hα]
    calc M ^ 2 * (volume B).toReal * α = α * M ^ 2 * (volume B).toReal := by ring
      _ ≤ (∫ x, (u x - M) ^ 2 ∂μ) * (volume B).toReal := hprod
  have hBd : |M| * Real.sqrt ((volume B).toReal) ≤
      Real.sqrt ((volume B).toReal / α) * A := by
    have h1 : Real.sqrt (M ^ 2 * (volume B).toReal) ≤
        Real.sqrt (A ^ 2 * ((volume B).toReal / α)) := Real.sqrt_le_sqrt hMsq
    rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg A),
      Real.sqrt_sq_eq_abs, abs_of_nonneg hAnonneg] at h1
    exact le_trans h1 (le_of_eq (mul_comm _ _))
  have hconst : eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) => M) 2 μ
      = ENNReal.ofReal (|M| * Real.sqrt ((volume B).toReal)) := by
    have hμne : μ ≠ 0 := by
      intro h0
      have h1 : μ Set.univ = 0 := by rw [h0]; simp
      rw [hμdef, Measure.restrict_apply_univ] at h1
      exact hBne h1
    rw [eLpNorm_const M (by norm_num : (2 : ℝ≥0∞) ≠ 0) hμne]
    have hexp : (1 : ℝ) / ENNReal.toReal (2 : ℝ≥0∞) = (1 / 2 : ℝ) := by
      rw [show ENNReal.toReal (2 : ℝ≥0∞) = 2 from by norm_num]
    rw [hexp]
    have hnorm : ‖M‖ₑ = ENNReal.ofReal |M| := by
      rw [← ofReal_norm, Real.norm_eq_abs]
    rw [hnorm]
    have hmuuniv : μ Set.univ = volume B := by rw [hμdef, Measure.restrict_apply_univ]
    rw [hmuuniv]
    have hpow : (volume B) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt ((volume B).toReal)) := by
      conv_lhs => rw [show volume B = ENNReal.ofReal (volume B).toReal from
        (ENNReal.ofReal_toReal hBtop.ne).symm]
      rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        show (volume B).toReal ^ (1 / 2 : ℝ) = Real.sqrt ((volume B).toReal) from
        (Real.sqrt_eq_rpow _).symm]
    rw [hpow, ENNReal.ofReal_mul (abs_nonneg M)]
  -- ── 组装
  have htri : eLpNorm u 2 μ ≤ eLpNorm (fun x => u x - M) 2 μ
      + eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) => M) 2 μ := by
    have h := eLpNorm_add_le (μ := μ) (p := 2)
      (f := fun x => u x - M) (g := fun _ : EuclideanSpace ℝ (Fin n) => M)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rwa [show (fun x => u x - M) + (fun _ : EuclideanSpace ℝ (Fin n) => M) = u from by
      funext x; simp] at h
  calc eLpNorm u 2 μ
      ≤ eLpNorm (fun x => u x - M) 2 μ
          + eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) => M) 2 μ := htri
    _ = ENNReal.ofReal A + ENNReal.ofReal (|M| * Real.sqrt ((volume B).toReal)) := by
        rw [hAeq, hconst]
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal (Real.sqrt ((volume B).toReal / α) * A) := by
        exact add_le_add (le_refl (ENNReal.ofReal A)) (ENNReal.ofReal_le_ofReal hBd)
    _ = ENNReal.ofReal (A + Real.sqrt ((volume B).toReal / α) * A) := by
        rw [ENNReal.ofReal_add hAnonneg (by positivity)]
    _ = ENNReal.ofReal ((1 + Real.sqrt ((volume B).toReal / α)) * A) := by
        congr 1; ring
    _ ≤ ENNReal.ofReal ((1 + Real.sqrt ((volume B).toReal / α)) *
          (C₀ * (weakGradENormLoc 2 B u huext).toReal)) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left hAle (by positivity)
    _ = ENNReal.ofReal ((1 + Real.sqrt ((volume B).toReal / α)) * C₀) *
          ENNReal.ofReal (weakGradENormLoc 2 B u huext).toReal := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ = ENNReal.ofReal ((1 + Real.sqrt ((volume B).toReal / α)) * C₀) *
          weakGradENormLoc 2 B u huext := by
        rw [ENNReal.ofReal_toReal hWtop.ne]

/-! ## 习题 12：Hardy 不等式（`n ≥ 3`） -/

/-! **习题 12**：`n ≥ 3` 时
`∫_{ℝⁿ} u²/|x|² dx ≤ C ∫_{ℝⁿ} |Du|² dx` 对 `u ∈ H¹(ℝⁿ)` 成立。

**TODO(statement fixed)：原陈述为假（齐次性不匹配），已最小修复。**

原陈述右端是 `ENNReal.ofReal C * wkpENorm 2 1 Set.univ u h`（关于 `u` **一次齐次**），
左端 `∫⁻ u²/|x|²` 是**二次齐次**的。反例：取定 `u ∈ C_c^∞` 且
`I := ∫⁻ u²/|x|² > 0`（例如 `u` 在原点附近为 `1`，此时 `1/|x|²` 在 `n ≥ 3` 时可积），
令 `u_λ := λ • u`。则 `MemHkOn 1 univ u_λ` 成立、
`wkpENorm 2 1 univ u_λ = ENNReal.ofReal λ * wkpENorm 2 1 univ u`、而左端
`= ENNReal.ofReal (λ²) * I`。于是原不等式蕴含对一切 `λ > 0`
`λ² I ≤ C λ W`，即 `λ I ≤ C W`；令 `λ → ∞` 得 `I = 0`，矛盾。
修复：右端改为 `(wkpENorm ...) ^ 2`（即 Evans 原式的
`∫u²/|x|² ≤ C ∫|Du|²` 的正确齐次性）。

**证明路线**：标准路线：`div(x/|x|²) = (n-2)/|x|²` 给出
`∫u²/|x|² = (2/(n-2))∫u(x·∇u)/|x|²`，再用 Cauchy–Schwarz
`|u (x·∇u)|/|x|² ≤ |u|/|x| · |∇u|/|x|` 与 Hölder 得
`‖u/|x|‖ ≤ (2/(n-2))‖∇u‖`。当时的缺口：(i) 全空间上的散度定理（本库只有
`C_c^1` 分部积分与半空间版 `BoundaryTools.bnd_halfspace_divergence`）；
(ii) 奇异向量场 `x/|x|²` 在 `0` 处不可微，须挖去 `{|x|<ε}` 并证球面通量 `→ 0`；
(iii) 第一步要先把 `u` 用紧支撑光滑函数逼近（`H¹` 的截断 + 磨光）。
右端是完整 `wkpENorm`（含 `‖u‖_{L²}`），但奇异权 `1/|x|²` 在 `n ≥ 3` 时是临界的，
仍必须走上面的 Hardy 论证。

**2026-11-28 进度**：`Hardy.lean` 中两条基础砖已闭合（仅依赖
`propext, Classical.choice, Quot.sound`）：

* `hardySharp_memWkp0On_of_hasCompactSupport`：`HasCompactSupport u` +
  `tsupport u ⊆ U` + `MemWkpOn p 1 U u` ⟹ `MemWkp0On p 1 U u`（`U` 开、`p ≠ ⊤`；
  磨光逼近 `Approximation.exists_testFunction_approx_of_hasCompactSupport` +
  弱导数局部性 `HasWeakDeriv.ae_eq_zero_of_eq_zero_on_open`）。这正是下面缺口
  (iii) 里"归约到 `W^{1,p}_0`"那一步。
* `hardySharp_hasWeakDeriv_smul`：伸缩的弱导数链式法则。
* `hardyInequality_sharp_contDiff`：Evans 球上形式
  `∫_{B(0,r)}u²/|x|² ≤ 4∫_{B(0,r)}(|Du|² + C u²/r²)`（常数
  `hardyEvansC n = n/(2(n-2+√((n-3)(n-1))))`），但需附加 `tsupport u ⊆ B(0,r)`。

**2026-11-28（本 agent）新闭合的缺口 1**：`Hardy.hardySharp_contDiff_of_hasCompactSupport`
——**去掉「支集远离原点」的全空间最优 Hardy**：

```
theorem hardySharp_contDiff_of_hasCompactSupport (hn : 3 ≤ n) {u}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∫ x, u x ^ 2 / ‖x‖ ^ 2 ≤ (2 / ((n : ℝ) - 2)) ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2
```

只依赖 `propext, Classical.choice, Quot.sound`。证明就是上面的路线 (b)：
取 `ContDiffBump`（`rIn = 1`、`rOut = 2`）`θ`，令 `c_k = k+1`、
`v_k = u·(1 - θ(c_k ·))`。则 `v_k` 在 `B(0, 1/c_k)` 上为零、紧支撑 `C^∞`，故
`hardySharp_contDiff` 给出 `∫v_k²/|x|² ≤ K∫|Dv_k|²`；
`‖Dv_k‖ ≤ ‖Du‖(1-θ_k) + |u|·c_k·‖Dθ(c_k·)‖`、`‖Du‖` 与 `|u|` 有紧支撑一致界、
`∫‖Dθ(c_k·)‖² = c_k^{-n}∫‖Dθ‖²`（`Measure.integral_comp_smul`）与
`∫‖Dθ(c_k·)‖ = c_k^{-n}∫‖Dθ‖` 给出 `∫|Dv_k|² ≤ ∫|Du|² + O(c_k^{-(n-1)})`；
最后 `v_k → u` 于每个 `x ≠ 0`（`θ(c_k x) = 0` 当 `c_k‖x‖ ≥ 2`）+
`MeasureTheory.lintegral_liminf_le`（Fatou）取 `k → ∞`。
配套工具：`hardySharp_exists_abs_le`（紧支撑连续函数的一致界）、
`hardySharpBump*`、`hardySharpC*`、`hardySharpCut*`、`hardySharpTrunc*`、
`hardySharpC_mul_inv_pow`、`hardySharpC_sq_mul_inv_pow`。

由此 `Hardy.hardyInequality_sharp_contDiff`（Evans 球上形式）的 `hδ`（`u` 在 `0` 附近为零）
假设**已删除**，只剩 `hsupp`（`u` 在 `B(0,r)` 外为零）。

**剩余阻塞（已于 2026-11-28 全部清除）**：原来列出的三件「记账」都已补齐：

1. **一般 `u ∈ H¹(ℝⁿ)`**：由 `HEqualsW.hw_memWkp0On_of_memWkpOn_univ`（`H = W`）
   得 `MemWkp0On 2 1 univ u`，再用 `MemWkp0On.exists_testFunction_approx`
   取试验函数列 `uₘ ∈ C_c^∞`，使 `D^α uₘ → D^α u` 于 `L²`（`|α| ≤ 1`）。
2. **`‖L‖² = Σ_i (L e_i)²`**：`exercise12_clm_norm_sq_eq_sum`。证明用 Fréchet–Riesz
   表示 `L = ⟪y, ·⟫`（`InnerProductSpace.toDual`）与
   `OrthonormalBasis.sum_sq_inner_left`（取 `EuclideanSpace.basisFun`）。
3. **`fderiv` 与 `wkpENorm` 的对照**：`exercise12_lintegral_norm_fderiv_sq`
   给出 `∫⁻ x, ofReal ‖fderiv u x‖² = Σ_i (eLpNorm (D_i u) 2)²`；
   配合 `ofReal_integral_eq_lintegral_ofReal`（`exercise12_integrable_div_norm_sq`
   给出 `u²/|x|²` 的可积性，用 `integrableOn_ball_norm_rpow`（`-n < -2`）在球内、
   球外用 `u²` 控制）把 Hardy 的**实**积分不等式转成 `∫⁻` 形式。

最终常数取 `C = 4 n (2/(n-2))²`：每个 `‖D_i uₘ‖` 用三角不等式拆成
`d_{m,i} + a_i`（`a_i = ‖D_i u‖_{L²}`、`d_{m,i} = ‖D_i uₘ - D_i u‖_{L²} → 0`），
平方后用 `(p+q)² ≤ 4(p²+q²)`（`exercise12_add_sq_le`），
再把 `Σ_i a_i² ≤ n · (wkpENorm 2 1 univ u)²`（`wkpENorm_ge_choose`）吸收进常数。
左端的极限用 `sobolevIneq.eLpNorm_le_of_tendsto_ae_of_eventually_le`
（`L²` 收敛 ⟹ 依测度收敛 ⟹ a.e. 收敛子列，`TendstoInMeasure.exists_seq_tendsto_ae`），
即 Fatou。常数比较见定理末尾的 `calc`。 -/

/-! ### 习题 12 的辅助引理 -/

/-- `‖L‖ ^ 2 = Σ_i (L e_i) ^ 2`（`e_i` 为标准正交基）。 -/
theorem exercise12_clm_norm_sq_eq_sum (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ i : Fin n, (L (EuclideanSpace.single i 1)) ^ 2 := by
  classical
  set y : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm L with hy
  have hL : ‖L‖ = ‖y‖ := by
    rw [hy]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map L).symm
  have hinner : ∀ v : EuclideanSpace ℝ (Fin n), ⟪y, v⟫ = L v := by
    intro v
    rw [hy]
    exact InnerProductSpace.toDual_symm_apply
  rw [hL, ← OrthonormalBasis.sum_sq_inner_left (EuclideanSpace.basisFun (Fin n) ℝ) y]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [EuclideanSpace.basisFun_apply, hinner]

set_option maxHeartbeats 1000000 in
/-- 紧支撑 `C^∞` 函数满足 `u²/|x|² ∈ L¹(ℝⁿ)`（`n ≥ 3`）。 -/
theorem exercise12_integrable_div_norm_sq (hn : 3 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (hc : HasCompactSupport u) :
    Integrable (fun x => u x ^ 2 / ‖x‖ ^ 2) := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun x => u x ^ 2 / ‖x‖ ^ 2 with hF
  -- 闭球上 `|u| ≤ M`
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_bound_of_continuousOn
      hu.continuous.continuousOn
  -- 可测性
  have hmeas : Measurable F := by
    have h1 : Continuous u := hu.continuous
    measurability
  -- 代数：`‖u x ^ 2 / ‖x‖ ^ 2‖ = |u x| ^ 2 * ((‖x‖) ^ 2)⁻¹`
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ‖F x‖ = |u x| ^ 2 * ((‖x‖ : ℝ) ^ 2)⁻¹ := by
    intro x hx
    rw [hF, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (u x)),
      abs_of_nonneg (sq_nonneg (‖x‖)), ← sq_abs (u x), div_eq_mul_inv]
  have hinv_eq : ∀ x : EuclideanSpace ℝ (Fin n), ((‖x‖ : ℝ) ^ 2)⁻¹ = ‖x‖ ^ (-2 : ℝ) := by
    intro x
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (norm_nonneg x), Real.rpow_two]
  -- 球上：`≤ M ^ 2 * ‖x‖ ^ (-2)`
  have hball : IntegrableOn F (Metric.ball 0 1) := by
    have hbase : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => M ^ 2 * ‖x‖ ^ (-2 : ℝ))
        (Metric.ball 0 1) :=
      (integrableOn_ball_norm_rpow (n := n) (β := -2) (by
        have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith)).const_mul (M ^ 2)
    refine Integrable.mono' hbase hmeas.aestronglyMeasurable ?_
    have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ≠ 0 := by
      rw [MeasureTheory.ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem Metric.isOpen_ball.measurableSet]
      with x hx0 hx
    have hx1 : ‖x‖ ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact le_of_lt hx
    have hux : |u x| ≤ M := by
      have h := hM x (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx1)
      simpa [Real.norm_eq_abs] using h
    have hpow : |u x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hux 2
    rw [hnorm x hx0, hinv_eq x]
    exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (norm_nonneg x) _)
  -- 球外：`≤ u x ^ 2`
  have hcomp : IntegrableOn F (Metric.ball 0 1)ᶜ := by
    have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin n) => u x ^ 2) := by
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) => u x ^ 2) := hu.continuous.pow 2
      have hcs : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) => u x ^ 2) :=
        hc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
      exact hcont.integrable_of_hasCompactSupport hcs
    refine Integrable.mono' hsq.integrableOn hmeas.aestronglyMeasurable ?_
    have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ≠ 0 := by
      rw [MeasureTheory.ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hae,
      ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx0 hx
    have hx1 : (1 : ℝ) ≤ ‖x‖ := by
      rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_zero_right] at hx
      exact hx
    have hx2 : (1 : ℝ) ≤ (‖x‖ : ℝ) ^ 2 := by nlinarith
    have hinv : ((‖x‖ : ℝ) ^ 2)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      exact hx2
    rw [hnorm x hx0]
    calc |u x| ^ 2 * ((‖x‖ : ℝ) ^ 2)⁻¹ ≤ |u x| ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = u x ^ 2 := by rw [mul_one, sq_abs]
  have hunion := hball.union hcomp
  rw [Set.union_compl_self] at hunion
  rwa [integrableOn_univ] at hunion


/-- `‖t‖ₑ ^ 2 = ofReal (t ^ 2)`（实数情形）。 -/
theorem exercise12_enorm_sq (t : ℝ) : ‖t‖ₑ ^ 2 = ENNReal.ofReal (t ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg t), sq_abs]

/-- `∫⁻ x, ‖fderiv u x‖ ^ 2 = Σ_i (eLpNorm (D_i u) 2) ^ 2`。 -/
theorem exercise12_lintegral_norm_fderiv_sq (hn : 3 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (hc : HasCompactSupport u) :
    ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ 2)
      = ∑ i : Fin n, (eLpNorm (iterDeriv u [i]) 2 volume) ^ 2 := by
  classical
  -- 逐点恒等式
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖fderiv ℝ u x‖ ^ 2)
      = ∑ i : Fin n, ‖iterDeriv u [i] x‖ₑ ^ 2 := by
    intro x
    rw [exercise12_clm_norm_sq_eq_sum (fderiv ℝ u x),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    exact Finset.sum_congr rfl (fun i _ => (exercise12_enorm_sq (iterDeriv u [i] x)).symm)
  have hA : ∀ i : Fin n,
      AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) => ‖iterDeriv u [i] x‖ₑ ^ 2) volume := by
    intro i
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin n) => (iterDeriv u [i] x) ^ 2) :=
      (contDiff_iterDeriv hu [i]).continuous.pow 2
    have hc2 : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal ((iterDeriv u [i] x) ^ 2)) := ENNReal.continuous_ofReal.comp hc1
    have hcongr : (fun x : EuclideanSpace ℝ (Fin n) => ‖iterDeriv u [i] x‖ₑ ^ 2)
        = fun x => ENNReal.ofReal ((iterDeriv u [i] x) ^ 2) := by
      funext x
      exact exercise12_enorm_sq _
    rw [hcongr]
    exact hc2.measurable.aemeasurable
  calc ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ 2)
      = ∫⁻ x, ∑ i : Fin n, ‖iterDeriv u [i] x‖ₑ ^ 2 := lintegral_congr hpt
    _ = ∫⁻ x, ∑' i : Fin n, ‖iterDeriv u [i] x‖ₑ ^ 2 := by
        simp [tsum_fintype]
    _ = ∑' i : Fin n, ∫⁻ x, ‖iterDeriv u [i] x‖ₑ ^ 2 := lintegral_tsum hA
    _ = ∑ i : Fin n, ∫⁻ x, ‖iterDeriv u [i] x‖ₑ ^ 2 := tsum_fintype _
    _ = ∑ i : Fin n, (eLpNorm (iterDeriv u [i]) 2 volume) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have h2 := fk_rpow_eLpNorm_eq_lintegral (p := 2) (by norm_num) (by norm_num)
          (contDiff_iterDeriv hu [i]).continuous.aestronglyMeasurable
        norm_num at h2
        exact h2.symm

/-- `f → 0` 时 `f² → 0`（`ℝ≥0∞` 中）。 -/
theorem exercise12_tendsto_sq_zero {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun m => f m ^ 2) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero] at h ⊢
  intro a ha
  have h1 : ∀ᶠ m in atTop, f m ≤ 1 := h 1 zero_lt_one
  rcases eq_or_ne a ⊤ with rfl | hatop
  · filter_upwards [h1] with m hm
    calc f m ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ bot_le hm 2
      _ = 1 := one_pow 2
      _ ≤ ⊤ := le_top
  · filter_upwards [h1, h a ha] with m hm h2
    calc f m ^ 2 = f m * f m := pow_two _
      _ ≤ 1 * f m := by gcongr
      _ = f m := one_mul _
      _ ≤ a := h2

/-- `(p + q) ^ 2 ≤ 4 * (p ^ 2 + q ^ 2)`（`ℝ≥0∞`）。 -/
theorem exercise12_add_sq_le (p q : ℝ≥0∞) : (p + q) ^ 2 ≤ 4 * (p ^ 2 + q ^ 2) := by
  have h1 : p + q ≤ 2 * max p q := by
    calc p + q ≤ max p q + max p q := add_le_add (le_max_left p q) (le_max_right p q)
      _ = 2 * max p q := by ring
  calc (p + q) ^ 2 ≤ (2 * max p q) ^ 2 := pow_le_pow_left₀ bot_le h1 2
    _ = 4 * (max p q * max p q) := by ring
    _ ≤ 4 * (p ^ 2 + q ^ 2) := by
        gcongr
        rcases le_total p q with h | h
        · rw [max_eq_right h]
          calc q * q = q ^ 2 := (pow_two q).symm
            _ ≤ p ^ 2 + q ^ 2 := by simp
        · rw [max_eq_left h]
          calc p * p = p ^ 2 := (pow_two p).symm
            _ ≤ p ^ 2 + q ^ 2 := by simp

set_option maxHeartbeats 4000000 in
/-- **习题 12（Hardy 不等式，`H¹(ℝⁿ)` 版本，`n ≥ 3`）**：
`∫ u²/|x|² ≤ C ∫ |Du|²`，右端用完整半范数 `wkpENorm 2 1 univ u` 的平方控制。 -/
theorem exercise12_hardy [NeZero n] (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (h : MemHkOn 1 Set.univ u),
      ∫⁻ x, ENNReal.ofReal (u x ^ 2 / ‖x‖ ^ 2) ≤
        ENNReal.ofReal C * (wkpENorm 2 1 Set.univ u h) ^ 2 := by
  classical
  have hp1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hptop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  set K : ℝ := (2 / ((n : ℝ) - 2)) ^ 2 with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨4 * (n : ℝ) * K, by positivity, ?_⟩
  intro u h
  set W : ℝ≥0∞ := wkpENorm 2 1 Set.univ u h with hWdef
  -- `u` 可测
  have hu_memLp : MemLp u 2 volume := by
    obtain ⟨g0, hg0, hg0m⟩ := h [] (by simp)
    rw [← show g0 = u from hg0]
    simpa using hg0m
  have hg_aesm : AEStronglyMeasurable (fun x => u x ^ 2 / ‖x‖ ^ 2) volume := by
    have h1 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => u x * u x) volume :=
      hu_memLp.aestronglyMeasurable.mul hu_memLp.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => ((‖x‖ : ℝ) ^ 2)⁻¹) volume :=
      ((continuous_norm (E := EuclideanSpace ℝ (Fin n))).pow 2).measurable.inv.aestronglyMeasurable
    have := h1.mul h2
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, div_eq_mul_inv, pow_two]
  -- `H = W` 与试验函数逼近
  obtain ⟨um, hum_test, hum_approx⟩ :=
    MemWkp0On.exists_testFunction_approx hp1 hptop
      (hw_memWkp0On_of_memWkpOn_univ hp1 hptop h)
  -- 一阶弱导数代表
  have hex : ∀ i : Fin n, ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, HasWeakDerivMulti u [i] g ∧
      Tendsto (fun m => eLpNorm (fun x => iterDeriv (um m) [i] x - g x) 2 volume)
        atTop (𝓝 0) := by
    intro i
    obtain ⟨g, hg, hgt⟩ := hum_approx [i] (by simp)
    exact ⟨g, hg, by simpa using hgt⟩
  set gD : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i => Classical.choose (hex i) with hgDdef
  have hgD_deriv : ∀ i, HasWeakDerivMulti u [i] (gD i) :=
    fun i => (Classical.choose_spec (hex i)).1
  have hD_tend : ∀ i, Tendsto
      (fun m => eLpNorm (fun x => iterDeriv (um m) [i] x - gD i x) 2 volume) atTop (𝓝 0) :=
    fun i => (Classical.choose_spec (hex i)).2
  set a : Fin n → ℝ≥0∞ := fun i => eLpNorm (gD i) 2 volume with hadef
  set d : ℕ → Fin n → ℝ≥0∞ := fun m i =>
    eLpNorm (fun x => iterDeriv (um m) [i] x - gD i x) 2 volume with hddef
  -- `a i ≤ W`
  have haW : ∀ i, a i ≤ W := by
    intro i
    have hch : HasWeakDerivMulti u [i] (Classical.choose (h [i] (by simp))) :=
      (Classical.choose_spec (h [i] (by simp))).1
    have hae : gD i =ᵐ[volume] Classical.choose (h [i] (by simp)) := (hgD_deriv i).ae_eq hch
    have h1 : eLpNorm (gD i) 2 (volume.restrict Set.univ)
        = eLpNorm (Classical.choose (h [i] (by simp))) 2 (volume.restrict Set.univ) :=
      eLpNorm_congr_ae (ae_restrict_of_ae hae)
    have h2 : eLpNorm (Classical.choose (h [i] (by simp))) 2 (volume.restrict Set.univ)
        ≤ W := wkpENorm_ge_choose h [i] (by simp)
    have h3 : a i = eLpNorm (gD i) 2 (volume.restrict Set.univ) := by
      simp [hadef]
    rw [h3, h1]
    exact h2
  -- `d m i → 0`，故 `(d m i) ^ 2 → 0`
  have hd2 : ∀ i, Tendsto (fun m => (d m i) ^ 2) atTop (𝓝 0) := by
    intro i
    have h := exercise12_tendsto_sq_zero (hD_tend i)
    simpa only [hddef] using h
  -- 每个试验函数的 Hardy 界
  have hstep : ∀ m : ℕ, eLpNorm (fun x => (um m) x ^ 2 / ‖x‖ ^ 2) 1 volume
      ≤ ENNReal.ofReal K *
        (4 * (∑ i : Fin n, (d m i) ^ 2) + 4 * (∑ i : Fin n, (a i) ^ 2)) := by
    intro m
    have hdm : ContDiff ℝ (↑(⊤ : ℕ∞)) (um m) := (hum_test m).contDiff
    have hcm : HasCompactSupport (um m) := (hum_test m).hasCompactSupport
    have haesm : AEStronglyMeasurable (fun x => (um m) x ^ 2 / ‖x‖ ^ 2) volume :=
      (exercise12_integrable_div_norm_sq hn hdm hcm).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm haesm]
    have hcongr : (fun x : EuclideanSpace ℝ (Fin n) => ‖(um m) x ^ 2 / ‖x‖ ^ 2‖ₑ)
        = fun x => ENNReal.ofReal ((um m) x ^ 2 / ‖x‖ ^ 2) := by
      funext x
      exact Real.eNorm_eq_ofReal (by positivity)
    rw [hcongr]
    -- 实积分形式
    have hint : Integrable (fun x => (um m) x ^ 2 / ‖x‖ ^ 2) :=
      exercise12_integrable_div_norm_sq hn hdm hcm
    have hnn : 0 ≤ᵐ[volume] (fun x => (um m) x ^ 2 / ‖x‖ ^ 2) :=
      Eventually.of_forall fun x => by positivity
    have hA : ∫⁻ x, ENNReal.ofReal ((um m) x ^ 2 / ‖x‖ ^ 2)
        = ENNReal.ofReal (∫ x, (um m) x ^ 2 / ‖x‖ ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    have hH : ∫ x, (um m) x ^ 2 / ‖x‖ ^ 2 ≤ K * ∫ x, ‖fderiv ℝ (um m) x‖ ^ 2 :=
      hardySharp_contDiff_of_hasCompactSupport (n := n) hn hdm hcm
    have hC : ENNReal.ofReal (∫ x, ‖fderiv ℝ (um m) x‖ ^ 2)
        = ∑ i : Fin n, (eLpNorm (iterDeriv (um m) [i]) 2 volume) ^ 2 := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_hardy_norm_sq hdm hcm)
        (Eventually.of_forall fun x => by positivity)]
      exact exercise12_lintegral_norm_fderiv_sq hn hdm hcm
    have htri : ∀ i : Fin n, eLpNorm (iterDeriv (um m) [i]) 2 volume ≤ d m i + a i := by
      intro i
      have heq : iterDeriv (um m) [i]
          = (fun x => iterDeriv (um m) [i] x - gD i x) + gD i := by
        funext x
        simp
      rw [heq]
      exact eLpNorm_add_le hp1
    calc ∫⁻ x, ENNReal.ofReal ((um m) x ^ 2 / ‖x‖ ^ 2)
        = ENNReal.ofReal (∫ x, (um m) x ^ 2 / ‖x‖ ^ 2) := hA
      _ ≤ ENNReal.ofReal (K * ∫ x, ‖fderiv ℝ (um m) x‖ ^ 2) := ENNReal.ofReal_le_ofReal hH
      _ = ENNReal.ofReal K * ENNReal.ofReal (∫ x, ‖fderiv ℝ (um m) x‖ ^ 2) :=
          ENNReal.ofReal_mul hK0
      _ = ENNReal.ofReal K *
            ∑ i : Fin n, (eLpNorm (iterDeriv (um m) [i]) 2 volume) ^ 2 := by rw [hC]
      _ ≤ ENNReal.ofReal K * ∑ i : Fin n, (d m i + a i) ^ 2 := by
          gcongr with i
          exact htri i
      _ ≤ ENNReal.ofReal K *
            (4 * (∑ i : Fin n, (d m i) ^ 2) + 4 * (∑ i : Fin n, (a i) ^ 2)) := by
          gcongr
          calc ∑ i : Fin n, (d m i + a i) ^ 2
              ≤ ∑ i : Fin n, 4 * ((d m i) ^ 2 + (a i) ^ 2) :=
                Finset.sum_le_sum fun i _ => exercise12_add_sq_le (d m i) (a i)
            _ = 4 * (∑ i : Fin n, (d m i) ^ 2) + 4 * (∑ i : Fin n, (a i) ^ 2) := by
                simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- 收敛的子列
  have hconv0 : Tendsto (fun m => eLpNorm (fun x => um m x - u x) 2 volume) atTop (𝓝 0) := by
    obtain ⟨g, hg, hgt⟩ := hum_approx [] (by simp)
    rw [show g = u from hg] at hgt
    simpa using hgt
  have htends : TendstoInMeasure volume um atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 hconv0
  obtain ⟨ns, hns, hae⟩ := htends.exists_seq_tendsto_ae
  -- a.e. 极限
  have hgoal : eLpNorm (fun x => u x ^ 2 / ‖x‖ ^ 2) 1 volume
      ≤ ENNReal.ofReal K * (4 * (∑ i : Fin n, (a i) ^ 2)) := by
    refine sobolevIneq.eLpNorm_le_of_tendsto_ae_of_eventually_le (p := 1) (by norm_num)
      (μ := volume) (f := fun k => fun x => (um (ns k)) x ^ 2 / ‖x‖ ^ 2)
      (g := fun x => u x ^ 2 / ‖x‖ ^ 2)
      (C := fun k => ENNReal.ofReal K *
        (4 * (∑ i : Fin n, (d (ns k) i) ^ 2) + 4 * (∑ i : Fin n, (a i) ^ 2)))
      (Clim := ENNReal.ofReal K * (4 * (∑ i : Fin n, (a i) ^ 2))) ?_ ?_ ?_ ?_ ?_
    · exact fun k => by
        have h1 : Continuous (um (ns k)) := (hum_test (ns k)).contDiff.continuous
        measurability
    · exact hg_aesm
    · filter_upwards [hae] with x hx
      exact (hx.pow 2).div_const _
    · exact Filter.Eventually.of_forall fun k => hstep (ns k)
    · -- `C` 的极限
      have hsum : Tendsto (fun m => ∑ i : Fin n, (d m i) ^ 2) atTop (𝓝 0) :=
        tendsto_sum_fin' hd2
      have h4 : Tendsto (fun m => 4 * (∑ i : Fin n, (d m i) ^ 2)) atTop (𝓝 0) := by
        have hmul : Tendsto (fun x : ℝ≥0∞ => 4 * x) (𝓝 0) (𝓝 0) := by
          simpa using (ENNReal.continuous_const_mul (a := (4 : ℝ≥0∞)) (by norm_num)).tendsto
            (0 : ℝ≥0∞)
        exact hmul.comp hsum
      have hsum2 : Tendsto (fun m => 4 * (∑ i : Fin n, (d m i) ^ 2)
          + 4 * (∑ i : Fin n, (a i) ^ 2)) atTop (𝓝 (0 + 4 * (∑ i : Fin n, (a i) ^ 2))) :=
        h4.add tendsto_const_nhds
      have hmul2 : Tendsto (fun x : ℝ≥0∞ => ENNReal.ofReal K * x)
          (𝓝 (0 + 4 * (∑ i : Fin n, (a i) ^ 2)))
          (𝓝 (ENNReal.ofReal K * (0 + 4 * (∑ i : Fin n, (a i) ^ 2)))) :=
        (ENNReal.continuous_const_mul (a := ENNReal.ofReal K) ENNReal.ofReal_ne_top).tendsto _
      have hfin := (hmul2.comp hsum2).comp hns.tendsto_atTop
      simpa [Function.comp_def] using hfin
  -- 转回 `∫⁻` 形式
  have hmain : ∫⁻ x, ENNReal.ofReal (u x ^ 2 / ‖x‖ ^ 2)
      ≤ ENNReal.ofReal K * (4 * (∑ i : Fin n, (a i) ^ 2)) := by
    have hconv : eLpNorm (fun x => u x ^ 2 / ‖x‖ ^ 2) 1 volume
        = ∫⁻ x, ENNReal.ofReal (u x ^ 2 / ‖x‖ ^ 2) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hg_aesm]
      congr 1
      funext x
      exact Real.eNorm_eq_ofReal (by positivity)
    rwa [hconv] at hgoal
  refine hmain.trans ?_
  -- 常数比较
  have hsum_a : ∑ i : Fin n, (a i) ^ 2 ≤ (n : ℝ≥0∞) * W ^ 2 := by
    calc ∑ i : Fin n, (a i) ^ 2 ≤ ∑ i : Fin n, W ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ bot_le (haW i) 2
      _ = (n : ℝ≥0∞) * W ^ 2 := by simp
  calc ENNReal.ofReal K * (4 * (∑ i : Fin n, (a i) ^ 2))
      ≤ ENNReal.ofReal K * (4 * ((n : ℝ≥0∞) * W ^ 2)) := by gcongr
    _ = ENNReal.ofReal (4 * (n : ℝ) * K) * W ^ 2 := by
        have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) := by norm_num
        have hn' : ((n : ℝ≥0∞)) = ENNReal.ofReal ((n : ℝ)) := by simp
        rw [h4, hn']
        have hassoc : ENNReal.ofReal K *
            (ENNReal.ofReal (4 : ℝ) * (ENNReal.ofReal ((n : ℝ)) * W ^ 2))
            = (ENNReal.ofReal K * ENNReal.ofReal (4 : ℝ) *
                ENNReal.ofReal ((n : ℝ))) * W ^ 2 := by ring
        rw [hassoc, ← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_mul (by positivity)]
        rw [show K * 4 * (n : ℝ) = 4 * (n : ℝ) * K by ring]

/-! ## 习题 13：`|u|, u⁺, u⁻ ∈ W^{1,p}` -/

/-- `u⁺ = max(u, 0)`。 -/
noncomputable def posPart (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => max (u x) 0

/-- `u⁻ = max(-u, 0)`。 -/
noncomputable def negPart (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => max (-u x) 0

/-- `MemWkpOn` 只依赖函数的逐点取值（用于把 `max (u x) 0` 改写成 `posPart u` 等形式）。 -/
theorem memWkpOn_congr_pt {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k U u) (huv : ∀ x, u x = v x) :
    MemWkpOn p k U v := by
  have hv : v = u := funext fun x => (huv x).symm
  rw [hv]
  exact h

/-- `|t / |t|| ≤ 1`（约定 `t = 0` 时 `t / |t| = 0`）。 -/
theorem div_abs_le_one (t : ℝ) : |t / (|t|)| ≤ 1 := by
  rcases eq_or_ne t 0 with ht | ht
  · rw [ht]; simp
  · rw [abs_div, abs_of_nonneg (abs_nonneg t), div_self (abs_ne_zero.mpr ht)]

/-- **逐点极限形式的标量链式法则**。

设 `F k` 是一列 `C^1` 函数，`F k 0 = 0`、`|F' k| ≤ 1`、`|F k t| ≤ |t|`，
`F k → f`、`F' k → f'` 逐点收敛，且 `f ∘ u`、`f' ∘ u · g` 局部可积；
若对每个 `k` 都有链式法则（`ScalarChain.hasWeakDeriv_comp_scalar`），
则极限 `f ∘ u` 的弱导数为 `f' ∘ u · g`。

证明：对试验函数 `φ` 写出第 `k` 个分部积分恒等式，再两次控制收敛
（控制函数分别为 `|u|·|∂ᵢφ|` 与 `|g|·|φ|`，都由紧支撑保证可积）。 -/
theorem hasWeakDeriv_of_tendsto_scalar {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) {F F' : ℕ → ℝ → ℝ} {f f' : ℝ → ℝ}
    (hF0 : ∀ k, F k 0 = 0) (hF : ∀ k, ContDiff ℝ 1 (F k))
    (hF'c : ∀ k, Continuous (F' k))
    (hFb : ∀ k t, |F' k t| ≤ 1)
    (hderiv : ∀ k t, HasDerivAt (F k) (F' k t) t)
    (hFpt : ∀ t, Tendsto (fun k => F k t) atTop (nhds (f t)))
    (hFbd : ∀ k t, |F k t| ≤ |t|)
    (hF'pt : ∀ t, Tendsto (fun k => F' k t) atTop (nhds (f' t)))
    (hfloc : LocallyIntegrable (fun x => f (u x)) volume)
    (hf'loc : LocallyIntegrable (fun x => f' (u x) * g x) volume) :
    HasWeakDeriv (fun x => f (u x)) (fun x => f' (u x) * g x) i := by
  refine ⟨hfloc, hf'loc, ?_⟩
  intro φ hφ hc
  have hφd_cont : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
      (fderiv ℝ φ x) (EuclideanSpace.single i 1) := continuous_fderiv_apply hφ _
  have hφd_supp : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) =>
      (fderiv ℝ φ x) (EuclideanSpace.single i 1) := hasCompactSupport_fderiv_apply hc _
  have hk : ∀ k : ℕ, ∫ x, F k (u x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = -∫ x, F' k (u x) * g x * φ x := fun k =>
    (hasWeakDeriv_comp_scalar h (hF0 k) (hF k) (C := 1) (hFb k) (hderiv k)).integral_eq_neg
      hφ hc
  have hA : Tendsto (fun k => ∫ x, F k (u x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      atTop (nhds (∫ x, f (u x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1))) := by
    have hint : Integrable fun x : EuclideanSpace ℝ (Fin n) =>
        u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
      simpa only [smul_eq_mul] using
        h.1.integrable_smul_right_of_hasCompactSupport hφd_cont hφd_supp
    have hdom : Integrable fun x : EuclideanSpace ℝ (Fin n) =>
        |u x| * |(fderiv ℝ φ x) (EuclideanSpace.single i 1)| := by
      refine hint.norm.congr ?_
      filter_upwards with x
      simp only [norm_mul, Real.norm_eq_abs]
    refine tendsto_integral_of_dominated_convergence
      (fun x => |u x| * |(fderiv ℝ φ x) (EuclideanSpace.single i 1)|)
      (fun k => ?_) hdom (fun k => ?_) (Eventually.of_forall fun x => ?_)
    · exact ((hF k).continuous.comp_aestronglyMeasurable h.1.aestronglyMeasurable).mul
        hφd_cont.aestronglyMeasurable
    · filter_upwards with x
      simp only [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (hFbd k (u x)) (le_refl _) (abs_nonneg _) (abs_nonneg _)
    · have h1 : Tendsto (fun k => F k (u x)) atTop (nhds (f (u x))) := hFpt (u x)
      exact h1.mul_const _
  have hB : Tendsto (fun k => ∫ x, F' k (u x) * g x * φ x)
      atTop (nhds (∫ x, f' (u x) * g x * φ x)) := by
    have hint : Integrable fun x : EuclideanSpace ℝ (Fin n) => g x * φ x := by
      simpa only [smul_eq_mul] using
        h.2.1.integrable_smul_right_of_hasCompactSupport hφ.continuous hc
    have hdom : Integrable fun x : EuclideanSpace ℝ (Fin n) => |g x| * |φ x| := by
      refine hint.norm.congr ?_
      filter_upwards with x
      simp only [norm_mul, Real.norm_eq_abs]
    refine tendsto_integral_of_dominated_convergence
      (fun x => |g x| * |φ x|) (fun k => ?_) hdom (fun k => ?_)
      (Eventually.of_forall fun x => ?_)
    · exact ((((hF'c k).comp_aestronglyMeasurable
        h.1.aestronglyMeasurable).mul h.2.1.aestronglyMeasurable).mul
        hφ.continuous.aestronglyMeasurable)
    · filter_upwards with x
      have h1 : |F' k (u x)| ≤ 1 := hFb k (u x)
      simp only [norm_mul, Real.norm_eq_abs]
      calc |F' k (u x)| * |g x| * |φ x| ≤ 1 * |g x| * |φ x| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (abs_nonneg (g x))) (abs_nonneg (φ x))
        _ = |g x| * |φ x| := by ring
    · have h1 : Tendsto (fun k => F' k (u x)) atTop (nhds (f' (u x))) := hF'pt (u x)
      simpa only [mul_assoc] using ((h1.mul_const (g x)).mul_const (φ x))
  have hBneg : Tendsto (fun k => -∫ x, F' k (u x) * g x * φ x) atTop
      (nhds (-∫ x, f' (u x) * g x * φ x)) := hB.neg
  have hsame : (fun k => -∫ x, F' k (u x) * g x * φ x)
      = (fun k => ∫ x, F k (u x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) := by
    funext k
    exact (hk k).symm
  rw [hsame] at hBneg
  exact (tendsto_nhds_unique hBneg hA).symm

/-- **习题 13(a)**：`u ∈ W^{1,p}` ⟹ `|u| ∈ W^{1,p}`。

**证明路线**：取 `F_δ(t) = √(t²+δ²) − δ`（`δ→0`），
它满足 `F_δ(0)=0`、`|F_δ'| ≤ 1`、`|F_δ t| ≤ |t|`、`F_δ t → |t|`、
`F_δ' t = t/√(t²+δ²) → t/|t|`（`= sign t`，`t=0` 时为 `0`）。
于是只要对每个 `δ` 有链式法则（`ScalarChain.hasWeakDeriv_comp_scalar`），
就可以用「试验函数 + 两次控制收敛」直接取 `δ → 0` 的极限得到
`HasWeakDeriv (|u|) (fun x => u x / |u x| * g x) i`（`u/|u|` 与 `sign` 逐点相等，
且 `u=0` 时按 Lean 的除法取 `0`，正好与 `sign 0 = 0` 一致）。
本文件已按此写好全部 `δ → 0` 的极限论证。`ScalarChain.lean` 曾无法编译，
现已修复（见文件头「状态」），证明见下。 -/
theorem exercise13a_abs_memWkp {U : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 U u) :
    MemWkpOn p 1 U (fun x => |u x|) := by
  classical
  set δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hδ
  have hδpos : ∀ k : ℕ, 0 < δ k := by
    intro k; rw [hδ]; positivity
  have hδtend : Tendsto δ atTop (nhds 0) := by
    rw [hδ]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hsqrt_tend : ∀ t : ℝ, Tendsto (fun k => Real.sqrt (t ^ 2 + δ k ^ 2)) atTop
      (nhds |t|) := by
    intro t
    have h1 : Tendsto (fun k => t ^ 2 + δ k ^ 2) atTop (nhds (t ^ 2)) := by
      have h := (tendsto_const_nhds (x := t ^ 2)).add (hδtend.pow 2)
      simpa using h
    have h2 : Tendsto (fun k => Real.sqrt (t ^ 2 + δ k ^ 2)) atTop
        (nhds (Real.sqrt (t ^ 2))) := (Real.continuous_sqrt.tendsto _).comp h1
    simpa [Real.sqrt_sq_eq_abs] using h2
  rw [memWkpOn_one_iff] at hu ⊢
  refine ⟨?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using hu.1.norm
  · intro i
    obtain ⟨g, hg, hglp⟩ := hu.2 i
    have habs_meas : AEStronglyMeasurable (fun x => |u x|) volume :=
      continuous_abs.comp_aestronglyMeasurable hg.1.aestronglyMeasurable
    have hdiv : AEMeasurable (fun x => u x / |u x|) volume :=
      hg.1.aestronglyMeasurable.aemeasurable.div habs_meas.aemeasurable
    have hmeas : AEStronglyMeasurable (fun x => u x / |u x| * g x) volume :=
      (hdiv.mul hg.2.1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have hbd : ∀ x, ‖u x / |u x| * g x‖ ≤ ‖g x‖ := by
      intro x
      simp only [norm_mul, Real.norm_eq_abs]
      calc |u x / (|u x|)| * |g x| ≤ 1 * |g x| :=
            mul_le_mul_of_nonneg_right (div_abs_le_one (u x)) (abs_nonneg (g x))
        _ = |g x| := by ring
    have hsign_loc : LocallyIntegrable (fun x => u x / |u x| * g x) volume :=
      hg.2.1.mono hmeas (Eventually.of_forall hbd)
    have huabs_loc : LocallyIntegrable (fun x => |u x|) volume := by
      intro x
      exact (hg.1 x).norm.congr
        (Eventually.of_forall fun y => by simp only [Real.norm_eq_abs])
    refine ⟨fun x => u x / |u x| * g x, ?_, ?_⟩
    · refine hasWeakDeriv_of_tendsto_scalar hg
        (F := fun k t => Real.sqrt (t ^ 2 + δ k ^ 2) - δ k)
        (F' := fun k t => t / Real.sqrt (t ^ 2 + δ k ^ 2))
        (f := fun t => |t|) (f' := fun t => t / |t|)
        (hF0 := ?_) (hF := ?_) (hF'c := ?_) (hFb := ?_) (hderiv := ?_)
        (hFpt := ?_) (hFbd := ?_) (hF'pt := ?_) (hfloc := huabs_loc) (hf'loc := hsign_loc)
      · intro k
        rw [show (0:ℝ) ^ 2 + δ k ^ 2 = δ k ^ 2 by ring,
          Real.sqrt_sq (le_of_lt (hδpos k))]
        ring
      · intro k
        have hsq : ContDiff ℝ 1 (fun t : ℝ => t ^ 2 + δ k ^ 2) :=
          (contDiff_id.pow 2).add contDiff_const
        have hne : ∀ t : ℝ, t ^ 2 + δ k ^ 2 ≠ 0 := fun t => by
          have h := hδpos k; positivity
        exact (ContDiff.sqrt hsq hne).sub contDiff_const
      · intro k
        have hsq : Continuous fun t : ℝ => t ^ 2 + δ k ^ 2 :=
          (continuous_id.pow 2).add continuous_const
        refine continuous_id.div (Real.continuous_sqrt.comp hsq) (fun t => ?_)
        exact ne_of_gt (Real.sqrt_pos.mpr (by have h := hδpos k; positivity))
      · intro k t
        have hpos : (0:ℝ) < Real.sqrt (t ^ 2 + δ k ^ 2) :=
          Real.sqrt_pos.mpr (by have h := hδpos k; positivity)
        rw [abs_div, abs_of_pos hpos, div_le_one hpos]
        calc |t| = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
          _ ≤ Real.sqrt (t ^ 2 + δ k ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (δ k)])
      · intro k t
        have hpos : (0:ℝ) < t ^ 2 + δ k ^ 2 := by have h := hδpos k; positivity
        have hp := (hasDerivAt_id (x := t)).pow 2
        have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + δ k ^ 2) (2 * t) t := by
          have hq := hp.add_const (δ k ^ 2)
          simpa using hq
        have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (t ^ 2 + δ k ^ 2)))
            (t ^ 2 + δ k ^ 2) := Real.hasDerivAt_sqrt (ne_of_gt hpos)
        have h3 : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + δ k ^ 2))
            (1 / (2 * Real.sqrt (t ^ 2 + δ k ^ 2)) * (2 * t)) t := h2.comp t h1
        have h4 := h3.sub_const (δ k)
        have hval : 1 / (2 * Real.sqrt (t ^ 2 + δ k ^ 2)) * (2 * t)
            = t / Real.sqrt (t ^ 2 + δ k ^ 2) := by
          field_simp
        rwa [hval] at h4
      · intro t
        have h3 := (hsqrt_tend t).sub hδtend
        simpa using h3
      · intro k t
        have hd : (0:ℝ) < δ k := hδpos k
        have hge : δ k ≤ Real.sqrt (t ^ 2 + δ k ^ 2) := by
          calc δ k = Real.sqrt (δ k ^ 2) := (Real.sqrt_sq (le_of_lt hd)).symm
            _ ≤ Real.sqrt (t ^ 2 + δ k ^ 2) :=
                Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
        have hle : Real.sqrt (t ^ 2 + δ k ^ 2) ≤ |t| + δ k := by
          have h1 : Real.sqrt (t ^ 2 + δ k ^ 2) ≤ Real.sqrt ((|t| + δ k) ^ 2) := by
            apply Real.sqrt_le_sqrt
            nlinarith [abs_nonneg t, sq_abs t]
          rwa [Real.sqrt_sq (by positivity)] at h1
        rw [abs_of_nonneg (by linarith)]
        linarith
      · intro t
        rcases eq_or_ne t 0 with ht | ht
        · subst ht
          have hzero : ∀ k : ℕ, (0:ℝ) / Real.sqrt (0 ^ 2 + δ k ^ 2) = 0 := by
            intro k; simp
          simp only [hzero]
          simpa using tendsto_const_nhds (x := (0:ℝ))
        · have hpos : (0:ℝ) < |t| := abs_pos.mpr ht
          have hinv : ContinuousAt (fun y : ℝ => y⁻¹) |t| :=
            continuousAt_inv₀ (ne_of_gt hpos)
          have hmul : ContinuousAt (fun y : ℝ => t * y⁻¹) |t| :=
            continuousAt_const.mul hinv
          have hcont : ContinuousAt (fun y : ℝ => t / y) |t| := by
            simpa only [div_eq_mul_inv] using hmul
          exact hcont.tendsto.comp (hsqrt_tend t)
    · refine MemLp.of_le hglp (hmeas.mono_measure Measure.restrict_le_self) ?_
      exact Eventually.of_forall hbd

/-- **习题 13(b)**：`u ∈ W^{1,p}` ⟹ `u⁺, u⁻ ∈ W^{1,p}`，且导数公式成立。

**只需 13(a)**：`posPart u = (u + |u|)/2`、`negPart u = (|u| − u)/2`，
用 `MemWkpOn.add`、`MemWkpOn.const_mul`、`memWkpOn_one_iff` 以及
逐点等式 `max a 0 = (a + |a|)/2`、`max (−a) 0 = (|a| − a)/2` 即可；
最后一条合取项由 `memWkpOn_one_iff` 分别取出三个方向的弱导数即可。
（本轮已写好完整证明，只等 13(a)。） -/
theorem exercise13b_posPart_memWkp {U : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 U u) :
    MemWkpOn p 1 U (posPart u) ∧ MemWkpOn p 1 U (negPart u) ∧
      (∀ i : Fin n, ∃ gu gp gm, HasWeakDeriv u gu i ∧ HasWeakDeriv (posPart u) gp i ∧
        HasWeakDeriv (fun x => |u x|) gm i) := by
  have habs : MemWkpOn p 1 U (fun x => |u x|) := exercise13a_abs_memWkp hu
  have hpos : MemWkpOn p 1 U (posPart u) := by
    refine memWkpOn_congr_pt ((hu.add habs).const_mul (1 / 2 : ℝ)) ?_
    intro x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, posPart]
    rcases le_total 0 (u x) with hx | hx
    · rw [abs_of_nonneg hx, max_eq_left hx]; ring
    · rw [abs_of_nonpos hx, max_eq_right hx]; ring
  have hneg : MemWkpOn p 1 U (negPart u) := by
    refine memWkpOn_congr_pt ((habs.sub hu).const_mul (1 / 2 : ℝ)) ?_
    intro x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, negPart]
    rcases le_total 0 (u x) with hx | hx
    · rw [abs_of_nonneg hx, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos hx, max_eq_left (by linarith)]; ring
  refine ⟨hpos, hneg, fun i => ?_⟩
  rw [memWkpOn_one_iff] at hu habs hpos
  obtain ⟨gu, hgu, -⟩ := hu.2 i
  obtain ⟨gm, hgm, -⟩ := habs.2 i
  obtain ⟨gp, hgp, -⟩ := hpos.2 i
  exact ⟨gu, gp, gm, hgu, hgp, hgm⟩

/-- **习题 13(c)**：`u ∈ W^{1,p}` ⟹ `Du = 0` a.e. 于 `{u = 0}`。

**证明**（本轮已闭合）。取 `F_δ(t) = t³/(3(t²+δ²))`，则

* `F_δ(0) = 0`，`|F_δ t| = |t|·t²/(3(t²+δ²)) ≤ |t|`；
* `F_δ'(t) = t²(t²+3δ²)/(3(t²+δ²)²)`，代 `s = t²/δ²` 得
  `F_δ' = (1/3)·s(s+3)/(s+1)² ≤ 3/8 ≤ 1`（`s(s+3) ≤ 3(s+1)²`）；
* `F_δ t → t/3`，且 `F_δ' t → 1/3`（`t ≠ 0`）、`→ 0`（`t = 0`），即
  `f' = 1_{t≠0}/3`。

由 `ScalarChain.hasWeakDeriv_comp_scalar` 对每个 `δ` 得弱导数恒等式；对 `δ → 0`
用 `hasWeakDeriv_of_tendsto_scalar`（两次控制收敛，控制函数分别为 `|u|·|∂ᵢφ|`
与 `|g|·|φ|`）得

`HasWeakDeriv (fun x => u x / 3) (fun x => (if u x = 0 then 0 else 1/3) * g x) i`。

另一方面 `hu.const_mul (1/3)` 给出 `HasWeakDeriv (fun x => u x / 3)
(fun x => (1/3) * g x) i`；由弱导数唯一性 `HasWeakDeriv.ae_eq`
（基于磨光的变分法基本引理 `ae_eq_zero_of_forall_integral_mul_eq_zero`）两者 a.e. 相等，
故 `u x = 0` 时 `0 = (1/3)·g x`，即 `g x = 0`。

最后一步把 `∀ᵐ x ∂volume, u x = 0 → g x = 0` 收紧为 `{u = 0}` 上的限制测度：
`{x | u x = 0}` 是**零可测**集（`AEStronglyMeasurable.nullMeasurableSet_eq_fun`），
用 `ae_restrict_iff'₀` 与 `Measure.restrict_mono`（`U ∩ {u=0} ⊆ {u=0}`）即可。
（`U` 是一般集合、未必可测，故不能直接用 `ae_restrict_iff'`。）

注：本题的「另一证明」见习题 14（`exercise14_truncation_argument`），由本题直接转述。 -/
theorem exercise13c_deriv_zero_on_zero_set {U : Set (EuclideanSpace ℝ (Fin n))}
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} (hu : HasWeakDeriv u g i) :
    ∀ᵐ x ∂(volume.restrict (U ∩ {x | u x = 0})), g x = 0 := by
  classical
  set δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hδdef
  have hδpos : ∀ k : ℕ, 0 < δ k := by intro k; rw [hδdef]; positivity
  have hδtend : Tendsto δ atTop (nhds 0) := by
    rw [hδdef]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hδ2 : Tendsto (fun k => δ k ^ 2) atTop (nhds 0) := by
    simpa using hδtend.pow 2
  have hchain : HasWeakDeriv (fun x => u x / 3)
      (fun x => (if u x = 0 then (0 : ℝ) else 1 / 3) * g x) i := by
    refine hasWeakDeriv_of_tendsto_scalar hu
      (F := fun k t => t ^ 3 / (3 * (t ^ 2 + δ k ^ 2)))
      (F' := fun k t => t ^ 2 * (t ^ 2 + 3 * δ k ^ 2) / (3 * (t ^ 2 + δ k ^ 2) ^ 2))
      (f := fun t => t / 3) (f' := fun t => if t = 0 then (0 : ℝ) else 1 / 3)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro k
      simp
    · intro k
      have hden : ∀ t : ℝ, 3 * (t ^ 2 + δ k ^ 2) ≠ 0 := fun t => by
        have h := hδpos k
        positivity
      exact ContDiff.div (contDiff_id.pow 3)
        (contDiff_const.mul ((contDiff_id.pow 2).add contDiff_const)) hden
    · intro k
      refine Continuous.div (((continuous_id.pow 2).mul
        ((continuous_id.pow 2).add continuous_const))) ?_ ?_
      · exact continuous_const.mul (((continuous_id.pow 2).add continuous_const).pow 2)
      · intro t
        have h := hδpos k
        have h2 : (0 : ℝ) < 3 * (t ^ 2 + δ k ^ 2) ^ 2 := by positivity
        exact ne_of_gt h2
    · intro k t
      have hd : (0 : ℝ) < δ k ^ 2 := by have h := hδpos k; positivity
      have hden : (0 : ℝ) < 3 * (t ^ 2 + δ k ^ 2) ^ 2 := by positivity
      have hnn : (0 : ℝ) ≤ t ^ 2 * (t ^ 2 + 3 * δ k ^ 2) := by positivity
      have hkey : t ^ 2 * (t ^ 2 + 3 * δ k ^ 2) ≤ 3 * (t ^ 2 + δ k ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (t ^ 2), sq_nonneg (δ k ^ 2), sq_nonneg (t * δ k)]
      rw [abs_of_nonneg (div_nonneg hnn hden.le), div_le_one hden]
      exact hkey
    · intro k t
      have hd : (0 : ℝ) < δ k ^ 2 := by have h := hδpos k; positivity
      have hden : 3 * (t ^ 2 + δ k ^ 2) ≠ 0 := by positivity
      have hnum : HasDerivAt (fun t : ℝ => t ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      have hden' : HasDerivAt (fun t : ℝ => 3 * (t ^ 2 + δ k ^ 2)) (3 * (2 * t)) t := by
        have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + δ k ^ 2) (2 * t) t := by
          have h := hasDerivAt_pow 2 t
          simpa using h.add_const (δ k ^ 2)
        exact h1.const_mul 3
      have h := hnum.div hden' hden
      have hval : (3 * t ^ 2 * (3 * (t ^ 2 + δ k ^ 2)) - t ^ 3 * (3 * (2 * t)))
            / (3 * (t ^ 2 + δ k ^ 2)) ^ 2
          = t ^ 2 * (t ^ 2 + 3 * δ k ^ 2) / (3 * (t ^ 2 + δ k ^ 2) ^ 2) := by
        field_simp
        ring
      rw [hval] at h
      exact h
    · intro t
      rcases eq_or_ne t 0 with ht | ht
      · subst ht
        simp
      · have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
        have h1 : Tendsto (fun k => 3 * (t ^ 2 + δ k ^ 2)) atTop (nhds (3 * t ^ 2)) := by
          have h2 : Tendsto (fun k => t ^ 2 + δ k ^ 2) atTop (nhds (t ^ 2)) := by
            simpa using (tendsto_const_nhds (x := t ^ 2)).add hδ2
          simpa using h2.const_mul 3
        have hne : 3 * t ^ 2 ≠ 0 := by positivity
        have h2 : Tendsto (fun k => t ^ 3 / (3 * (t ^ 2 + δ k ^ 2))) atTop
            (nhds (t ^ 3 / (3 * t ^ 2))) :=
          tendsto_const_nhds.div h1 hne
        have hval : t ^ 3 / (3 * t ^ 2) = t / 3 := by
          field_simp
        rw [hval] at h2
        exact h2
    · intro k t
      have hd : (0 : ℝ) < δ k ^ 2 := by have h := hδpos k; positivity
      have hden : (0 : ℝ) < 3 * (t ^ 2 + δ k ^ 2) := by positivity
      rw [abs_div, abs_of_pos hden, abs_pow, div_le_iff₀ hden]
      have h1 : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith [abs_nonneg t, h1]
    · intro t
      rcases eq_or_ne t 0 with ht | ht
      · subst ht
        simp
      · have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
        have hnum : Tendsto (fun k => t ^ 2 * (t ^ 2 + 3 * δ k ^ 2)) atTop (nhds (t ^ 4)) := by
          have h4 : Tendsto (fun k => t ^ 2 + 3 * δ k ^ 2) atTop (nhds (t ^ 2)) := by
            simpa using (tendsto_const_nhds (x := t ^ 2)).add (hδ2.const_mul 3)
          have h5 : Tendsto (fun k => t ^ 2 * (t ^ 2 + 3 * δ k ^ 2)) atTop
              (nhds (t ^ 2 * t ^ 2)) := tendsto_const_nhds.mul h4
          have h6 : t ^ 2 * t ^ 2 = t ^ 4 := by ring
          rw [h6] at h5
          exact h5
        have hden : Tendsto (fun k => 3 * (t ^ 2 + δ k ^ 2) ^ 2) atTop (nhds (3 * t ^ 4)) := by
          have h4 : Tendsto (fun k => t ^ 2 + δ k ^ 2) atTop (nhds (t ^ 2)) := by
            simpa using (tendsto_const_nhds (x := t ^ 2)).add hδ2
          have h5 : Tendsto (fun k => (t ^ 2 + δ k ^ 2) ^ 2) atTop (nhds (t ^ 4)) := by
            have h6 := h4.pow 2
            have h7 : (t ^ 2) ^ 2 = t ^ 4 := by ring
            rw [h7] at h6
            exact h6
          exact tendsto_const_nhds.mul h5
        have hne : (3 * t ^ 4 : ℝ) ≠ 0 := by positivity
        have h3 := hnum.div hden hne
        have hval : t ^ 4 / (3 * t ^ 4) = 1 / 3 := by
          field_simp
        rw [hval] at h3
        have h3' : Tendsto (fun k => t ^ 2 * (t ^ 2 + 3 * δ k ^ 2)
            / (3 * (t ^ 2 + δ k ^ 2) ^ 2)) atTop (nhds (1 / 3)) :=
          h3.congr' (EventuallyEq.of_eq (by funext k; rfl))
        split_ifs with h0
        · exact absurd h0 ht
        · exact h3'
    · have hfun : (fun x : EuclideanSpace ℝ (Fin n) => (fun t : ℝ => t / 3) (u x))
          = fun x => u x * (1 / 3) := by
        funext x
        show u x / 3 = u x * (1 / 3)
        ring
      rw [hfun]
      refine hu.1.mono ?_ (Eventually.of_forall (fun x => ?_))
      · exact (continuous_id.mul continuous_const).comp_aestronglyMeasurable
          hu.1.aestronglyMeasurable
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
        nlinarith [abs_nonneg (u x)]
    · have hfun : (fun x : EuclideanSpace ℝ (Fin n) =>
          (fun t : ℝ => if t = 0 then (0 : ℝ) else 1 / 3) (u x) * g x)
          = fun x => (1 / 3) * (u x / u x) * g x := by
        funext x
        rcases eq_or_ne (u x) 0 with h | h <;> simp [h]
      rw [hfun]
      have haesm : AEStronglyMeasurable
          (fun x : EuclideanSpace ℝ (Fin n) => (1 / 3) * (u x / u x) * g x) volume := by
        have hu' : AEMeasurable u volume := hu.1.aestronglyMeasurable.aemeasurable
        have hdiv : AEMeasurable (fun x => u x / u x) volume := AEMeasurable.div hu' hu'
        have h1 : AEMeasurable (fun x => (1 / 3 : ℝ) * (u x / u x)) volume :=
          AEMeasurable.const_mul hdiv (1 / 3)
        exact (AEMeasurable.mul h1 hu.2.1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      refine hu.2.1.mono haesm (Eventually.of_forall (fun x => ?_))
      have hle : |(1 / 3 : ℝ) * (u x / u x)| ≤ 1 := by
        rcases eq_or_ne (u x) 0 with h | h
        · simp [h]
        · rw [div_self h]; norm_num
      calc ‖(1 / 3 : ℝ) * (u x / u x) * g x‖
          = |(1 / 3 : ℝ) * (u x / u x)| * |g x| := by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 1 * |g x| := by gcongr
        _ = ‖g x‖ := by rw [one_mul, Real.norm_eq_abs]
  have hscale : HasWeakDeriv (fun x => u x / 3) (fun x => (1 / 3 : ℝ) * g x) i := by
    have hs : HasWeakDeriv ((1 / 3 : ℝ) • u) ((1 / 3 : ℝ) • g) i := hu.const_mul (1 / 3)
    have hfun : ((1 / 3 : ℝ) • u) = fun x => u x / 3 := by
      funext x
      show (1 / 3 : ℝ) • u x = u x / 3
      rw [smul_eq_mul]
      ring
    rw [hfun] at hs
    exact hs
  have hae : (fun x => (if u x = 0 then (0 : ℝ) else 1 / 3) * g x)
      =ᵐ[volume] fun x => (1 / 3) * g x := hchain.ae_eq hscale
  have hzero : ∀ᵐ x ∂volume, u x = 0 → g x = 0 := by
    filter_upwards [hae] with x hx hxu
    rw [hxu] at hx
    simp only [ite_true] at hx
    linarith [hx]
  have hNM : NullMeasurableSet {x : EuclideanSpace ℝ (Fin n) | u x = 0} volume :=
    hu.1.aestronglyMeasurable.nullMeasurableSet_eq_fun aestronglyMeasurable_const
  have hmain : ∀ᵐ x ∂(volume.restrict {x : EuclideanSpace ℝ (Fin n) | u x = 0}), g x = 0 := by
    rw [ae_restrict_iff'₀ hNM]
    filter_upwards [hzero] with x hx hxu
    exact hx hxu
  exact ae_mono (Measure.restrict_mono (Set.inter_subset_right) (le_refl volume)) hmain

/-! ## 习题 14：习题 13(c) 的另一证明 -/

/-- **习题 14**：用截断 `u_ε = ε φ(u/ε)` 弱收敛的方法证明 `Du = 0` a.e. 于 `{u = 0}`。 -/
theorem exercise14_truncation_argument {U : Set (EuclideanSpace ℝ (Fin n))}
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} (hu : HasWeakDeriv u g i) :
    ∀ᵐ x ∂(volume.restrict (U ∩ {x | u x = 0})), g x = 0 :=
  exercise13c_deriv_zero_on_zero_set hu

/-! ## 习题 15：H^s（s > n/2）嵌入 L^∞ 与代数性质

* 15(a)（H^s ⊆ L^∞）：见 Fourier.lean 的 exercise15a_hs_embeds_Linfty。
* 15(b)（`H^s` 是 Sobolev 代数）：见 `FourierAlgebra.lean` 的 `fs_hs_mul`；下面只保留改述后的陈述。
-/

/-- **习题 15(b)**：`s > n/2` 时 `H^s` 对逐点乘法封闭，且
`‖u·v‖_{H^s} ≤ C ‖u‖_{H^s} ‖v‖_{H^s}`。

**`TODO(statement fixed)`**：原陈述以参数 `𝓕` 与公理化的 `IsFourierTransform`
（Plancherel + `𝓕² = 反射`）为框架，该框架不涉及 `𝓕(u·v)`，推不出结论。
此处改用 mathlib 的 `Real.fourierIntegral` 与 `Fourier.lean` 的
`fourierMemHs`／`fourierHsNorm`。为使卷积定理 `𝓕(u·v) = 𝓕u * 𝓕v` 可用，
需 `u, v ∈ L¹` 且连续（与 15(a) 的假设一致；`s > n/2` 时 `H^s ⊆ L^∞` 由 15(a) 提供）。
完整证明见 `FourierAlgebra.lean` 的 `fs_hs_mul`。 -/
theorem exercise15b_hs_mul {s : ℝ} (hs : (n : ℝ) / 2 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : EuclideanSpace ℝ (Fin n) → ℂ,
      fourierMemHs (n := n) s u → fourierMemHs (n := n) s v →
      Integrable u volume → Continuous u → Integrable v volume → Continuous v →
      fourierMemHs (n := n) s (fun x => u x * v x) ∧
      fourierHsNorm (n := n) s (fun x => u x * v x)
        ≤ C * fourierHsNorm (n := n) s u * fourierHsNorm (n := n) s v :=
  fs_hs_mul hs

end LeanProject.PDE
