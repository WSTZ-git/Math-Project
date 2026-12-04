import Mathlib
import MathNote.PDE.Inequalities.Hardy
import MathNote.PDE.Approximation.Approximation
import MathNote.PDE.WeakDeriv.Product
import MathNote.PDE.WeakDeriv.SobolevBasic

/-!
# 一般 `p` 的 Hardy 不等式：散度定理与正则化权（Evans §5.8.2）

对应 LaTeX：`Chapter-05/section-08.tex` 中 `theorem:ch05-Hardy`；
Lean 主陈述为 `AdditionalTopics.hardyInequality`（`AdditionalTopics.lean`）。

## 背景：为什么 `p = 2` 的引擎推不出 `p > 2`

`Hardy.lean` 已经严格证明了全空间最优 `L²` Hardy 不等式

`∫ u² |x|⁻² ≤ (2/(n-2))² ∫ |Du|²`（`u ∈ C_c^∞`，`hardySharp_contDiff_of_hasCompactSupport`）

以及球上的 Evans 形式（`hardyInequality_sharp_contDiff`）。一般 `p` 的标准证明必须使用向量场
`x|x|^{-p}` 的散度恒等式

`div(x|x|^{-p}) = (n-p)|x|^{-p},   x ≠ 0`,

配合对 `u^p` 的分部积分与 Hölder。**不能用 `L²` 引擎直接推出 `p > 2` 的情形**：

* 取 `v = u^{p/2}` 代入 `L²` Hardy 只能得到 `∫ u^p |x|⁻² ≤ (2/(n-2))² (p/2)² ∫ u^{p-2}|Du|²`；
  而 `|x|^{-p} ≥ |x|^{-2}`（`|x| ≤ 1`、`p ≥ 2`），故这个估计**不能**控制 `∫ u^p |x|^{-p}`。
* 改用权 `w = u^{p/2}|x|^{1-p/2}` 代入，得到的是「自指」不等式
  `A ≤ c₁ A^{(p-2)/p} B^{2/p} + c₂ A`（`A = ∫ u^p|x|^{-p}`、`B = ∫ |Du|^p`），
  其中 `c₂ = 2(p-2)²/(n-2)²`；只有 `(p-2)² < (n-2)²/2` 时才能解出 `A ≲ B`，
  不能覆盖 `2 ≤ p < n` 的全部范围。
* 若 `1 ≤ p < 2`，则连 `u^{p/2} ∈ H¹` 都不成立（`W^{1,p}_0 ⊄ H¹_0`），
  且 `∫(u/|x|)^{p-2}|Du|²` 是**反向** Hölder（`p-2 < 0`），无法由上方的量控制。

因此 `1 ≤ p < n` 的一般情形必须走「`x|x|^{-p}` 的散度定理」这一条路。本文件交付该路线所需的
两块**与 `p` 无关**的独立砖块（均零 `sorry`）：

* `hardyP_integral_fderiv_single_eq_zero`：**全空间散度定理**
  `∫ ∂ᵢf = 0`（`f ∈ C_c^∞(ℝⁿ)`），**去掉了** `Hardy.integral_fderiv_single_eq_zero` 中
  「`f` 在原点附近为零」的假设 `hδ`，因而可以直接用于带正则化权
  `(‖x‖² + ε²)^{-p/2}`（它在 `0` 处不为零）的向量场。
* `hardyP_hasFDerivAt_weight`：正则化权 `φ_ε(x) = (‖x‖² + ε²)^{-p/2}` 的导数
  `Dφ_ε(x) = (-p (‖x‖²+ε²)^{-p/2-1}) • innerSL x`，以及它在 `x` 方向的取值
  `Dφ_ε(x)(x) = -p ‖x‖² (‖x‖²+ε²)^{-p/2-1}`
  （`hardyP_weight_fderiv_apply_self`）。
* `hardyP_hasFDerivAt_vecField` / `hardyP_div_vecField`：向量场
  `V_i(x) = φ_ε(x) x_i` 的偏导数与**散度恒等式**
  `∑ᵢ ∂ᵢV_i(x) = n φ_ε(x) - p ‖x‖² (‖x‖²+ε²)^{-p/2-1}`
  `= ((n-p)‖x‖² + nε²)(‖x‖²+ε²)^{-p/2-1}`。

## 已完成（本文件，零 `sorry`）

1. **实指数链式法则**（`hardyP_hasDerivAt_rpow`、`hardyP_hasFDerivAt_rpow`、
   `hardyP_fderiv_rpow`、`hardyP_fderiv_rpow_apply`、`hardyP_contDiff_rpow`）：
   `p ≥ 1` 时 `t ↦ t^p` 在**所有** `t ∈ ℝ`（含 `t = 0`）满足通常导数公式，
   故 `D(u^p)(x) = p u(x)^{p-1} · Du(x)` 无需分情形；`u^p` 还保持 `C¹`。
2. **`C¹` 版全空间散度定理**（`hardyP_hasWeakDeriv_of_contDiff_one`、
   `hardyP_integral_fderiv_single_eq_zero_one`）：把光滑性从 `C^∞` 降到 `C¹`，
   因为 `u ∈ C_c^∞` 时 `u^p`（`p` 非整数）一般只是 `C¹`。
3. **散度恒等式**（`hardyPDiv`、`hardyPDiv_ge`、`hardyP_div_vecField_pow`、
   `hardyP_integral_div_eq`）：`∑ᵢ ∂ᵢ(u^p φ_ε x_i) = u^p div(x φ_ε) + p u^{p-1}(x·Du)φ_ε`，
   积分形式 `∫ u^p div(x φ_ε) = -p ∫ u^{p-1}(x·Du)φ_ε`，且
   `div(x φ_ε) ≥ (n-p) φ_ε`。
4. **`ε` 版本的 Hardy 不等式**（`hardyP_eps_inequality`）：
   `u ∈ C_c^∞`、`u ≥ 0`、`p ≥ 1`、`ε > 0` 时
   `(n-p) ∫ u^p φ_ε ≤ p ∫ u^{p-1} ‖x‖ ‖Du‖ φ_ε`。
5. **`ε → 0` 的分析核心（部分）**（`hardyPWeight_mono`）：
   `ε ↦ φ_ε(x)` 单调减（`ε` 越小权越大），故沿 `ε_k = 1/(k+1)` 有 `φ_{ε_k}(x) ↑ |x|^{-p}`
   （`x ≠ 0`）。逐点极限的 `Filter.Tendsto` 形式本轮未落地，原因见下。

## 仍未完成的部分（精确缺口）

在以上砖块之上，`hardyInequality` 还需要（按依赖顺序）：

0. **逐点极限的 `Filter.Tendsto` 形式**：需要
   `Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0)`。
   mathlib 的 `tendsto_one_div_add_atTop_nhds_zero_nat` 陈述为（`𝕜 = ℝ` 时）
   `Filter.Tendsto (fun n : ℕ => (↑n + 1)⁻¹) atTop (𝓝 0)`，与上式只差 `one_div` 与
   `Nat.cast` 的规范化；但 `simpa using ...` 报类型不匹配（两项在 `simp` 后打印完全相同，
   差异来自隐式类型类参数），说明需先用 `convert`/显式 `Nat.cast` 桥接。
   这与下面的测度论装配无关，是独立的一步。

1. **`ε → 0` 的测度论装配**：把 `hardyP_eps_inequality` 沿 `ε_k = 1/(k+1)` 取极限。技术点：
   (a) 两端都只含非负函数且关于 `k` 单调增，须用 `lintegral_iSup`（或
   `lintegral_tendsto_of_tendsto_of_monotone`）在 `ℝ≥0∞` 中取极限，避免预先证明
   `∫u^p|x|^{-p} < ∞`（那正是要证的结论之一）；
   (b) `φ_{ε_k}(0) = ε_k^{-p} → ∞` 而 `|0|^{-p} = 0`，故逐点收敛只在 `x ≠ 0` 成立，
   须用 `{0}` 是零测集（需要 `[NeZero n]`，因为 `n = 0` 时空间是单点、`volume` 非零）；
   (c) 把 Bochner 积分换成 `lintegral`：非负且可积时
   `ENNReal.ofReal (∫ f) = ∫⁻ ENNReal.ofReal f`（`ofReal_integral_eq_lintegral_ofReal`）。
   结论形式应为 `(n-p) ∫⁻ u^p |x|^{-p} ≤ p ∫⁻ u^{p-1} ‖x‖ ‖Du‖ |x|^{-p}`（`p < n` 保证 `n-p > 0`）。
2. **Hölder 收尾**：`(n-p)∫u^p|x|^{-p} ≤ p ∫(u|x|^{-1})^{p-1}|Du|`
   `≤ p (∫u^p|x|^{-p})^{(p-1)/p}(∫|Du|^p)^{1/p}`，再用 Young 吸收。
3. **从 `C_c^∞` 到 `W^{1,p}(B(0,1))`**：`u ∈ W^{1,p}(B)` 与 `u ≥ 0` 时，取光滑截断 `χ`
   （`χ ≡ 1` 于 `B(0,\frac{1}{2})`、`tsupport χ ⊆ B(0,1)`），
   `χu ∈ W^{1,p}_0(B)`（`Hardy.hardySharp_memWkp0On_of_hasCompactSupport`），
   再用 `MemWkp0On.exists_testFunction_approx` 逼近、Fatou 取极限；
   在 `{|x| ≥ \frac{1}{2}}` 上 `|x|^{-p} ≤ 2^p` 处理 `(1-χ)u` 部分。
   `χu` 的 `W^{1,p}` 归属需要弱导数 Leibniz 法则
   （`Product.HasWeakDeriv.mul_left`）与 `L^p` 估计。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 全空间散度定理（去掉「原点附近为零」假设） -/

/-- **全空间散度定理**：`C_c^∞(ℝⁿ)` 函数沿坐标方向的偏导数积分为零。

与 `Hardy.integral_fderiv_single_eq_zero` 的区别：那里额外要求 `f` 在 `0` 附近的一个球上恒为零
（`hδ`，来自 `hardyVi` 的 `|x|^{-2}` 奇点处理）。本版本**不需要**该假设，故可直接用于在 `0` 处
不为零的向量场（例如带正则化权 `(‖x‖²+ε²)^{-p/2}` 的向量场）。

证明：取光滑截断 `ζ`（`ContDiff`、紧支撑、在 `tsupport f` 的某个邻域 `V` 上恒等于 `1`，
由 `exists_smoothPartitionOfUnity_compact` 以 `U = univ` 得到）。由弱导数的分部积分
（`hasWeakDeriv_of_contDiff`）

`∫ f ∂ᵢζ = -∫ ∂ᵢf · ζ`.

左端被积函数处处为零：在 `tsupport f` 上 `ζ ≡ 1`（故 `∂ᵢζ = 0`），其外 `f = 0`。
右端因 `ζ = 1` 于 `tsupport f`、而 `∂ᵢf` 在 `tsupport f` 之外为零，故 `∫ ∂ᵢf · ζ = ∫ ∂ᵢf`。 -/
theorem hardyP_integral_fderiv_single_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hc : HasCompactSupport f) (i : Fin n) :
    ∫ x, (fderiv ℝ f x) (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  classical
  obtain ⟨V, hVo, hKV, -, ζ, hζcd, hζc, -, -, -, hζone⟩ :=
    exists_smoothPartitionOfUnity_compact (U := Set.univ) isOpen_univ hc.isCompact
      (Set.subset_univ _)
  have hwd : HasWeakDeriv f (fun x => (fderiv ℝ f x) (EuclideanSpace.single i (1 : ℝ))) i :=
    hasWeakDeriv_of_contDiff hf i
  have hibp := hwd.integral_eq_neg hζcd hζc
  -- 左端为零
  have hL0 : ∀ x, f x * (fderiv ℝ ζ x) (EuclideanSpace.single i (1 : ℝ)) = 0 := by
    intro x
    by_cases hx : x ∈ tsupport f
    · have hxV : x ∈ V := hKV hx
      have heq : ζ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [hVo.mem_nhds hxV] with y hy
        exact hζone y hy
      have hd : fderiv ℝ ζ x = 0 := by
        rw [heq.fderiv_eq]
        exact fderiv_const_apply 1
      rw [hd]
      simp
    · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hz]
      simp
  have hL : ∫ x, f x * (fderiv ℝ ζ x) (EuclideanSpace.single i (1 : ℝ)) = 0 := by
    rw [show (fun x => f x * (fderiv ℝ ζ x) (EuclideanSpace.single i (1 : ℝ)))
        = fun _ => (0 : ℝ) from funext hL0]
    simp
  -- 右端去掉 `ζ`
  have hR : ∫ x, (fderiv ℝ f x) (EuclideanSpace.single i (1 : ℝ)) * ζ x
      = ∫ x, (fderiv ℝ f x) (EuclideanSpace.single i (1 : ℝ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (fderiv ℝ f x) (EuclideanSpace.single i (1 : ℝ)) * ζ x
      = (fderiv ℝ f x) (EuclideanSpace.single i (1 : ℝ))
    by_cases hx : x ∈ tsupport f
    · rw [hζone x (hKV hx), mul_one]
    · have hz : fderiv ℝ f x = 0 := by
        have heq : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        rw [heq.fderiv_eq]
        exact fderiv_const_apply 0
      rw [hz]
      simp
  rw [hL, hR] at hibp
  linarith [hibp]

/-! ## 正则化权 `φ_ε(x) = (‖x‖² + ε²)^{-p/2}` -/

/-- 正则化权 `φ_ε(x) = (‖x‖² + ε²)^{-p/2}`（`ε > 0`，故在 `ℝⁿ` 上光滑且严格正）。 -/
noncomputable def hardyPWeight (p ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖x‖ ^ 2 + ε ^ 2) ^ (-p / 2)

theorem hardyPWeight_apply (p ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hardyPWeight p ε x = (‖x‖ ^ 2 + ε ^ 2) ^ (-p / 2) := rfl

/-- 正则化权光滑（`ε > 0`）。 -/
theorem hardyPWeight_contDiff {p : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (hardyPWeight (n := n) p ε) := by
  have hbase : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2 + ε ^ 2) :=
    (contDiff_norm_sq (𝕜 := ℝ) (n := (⊤ : ℕ∞))).add contDiff_const
  refine hbase.rpow_const_of_ne (fun y => ?_)
  have h1 : (0 : ℝ) ≤ ‖y‖ ^ 2 := by positivity
  have h2 : (0 : ℝ) < ε ^ 2 := by positivity
  positivity

/-- 正则化权严格正。 -/
theorem hardyPWeight_pos {p : ℝ} {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    0 < hardyPWeight p ε x := by
  have h1 : (0 : ℝ) ≤ ‖x‖ ^ 2 := by positivity
  have h2 : (0 : ℝ) < ε ^ 2 := by positivity
  have h3 : (0 : ℝ) < ‖x‖ ^ 2 + ε ^ 2 := by linarith
  exact Real.rpow_pos_of_pos h3 _

/-- `‖y‖²` 的导数：`D(‖·‖²)(x) = 2 • innerSL x`。 -/
theorem hardyP_hasFDerivAt_norm_sq (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2)
      (2 • innerSL ℝ x) x := by
  have hsq : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) :=
    contDiff_norm_sq (𝕜 := ℝ) (n := (⊤ : ℕ∞))
  have h := (hsq.differentiable (by simp) x).hasFDerivAt
  rwa [fderiv_norm_sq_apply] at h

/-- **正则化权的导数**：`Dφ_ε(x) = (-p (‖x‖²+ε²)^{-p/2-1}) • innerSL x`。 -/
theorem hardyP_hasFDerivAt_weight {p : ℝ} {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (hardyPWeight (n := n) p ε)
      ((-p * (‖x‖ ^ 2 + ε ^ 2) ^ (-p / 2 - 1)) • innerSL ℝ x) x := by
  have hbase : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2 + ε ^ 2)
      (2 • innerSL ℝ x) x :=
    (hardyP_hasFDerivAt_norm_sq x).add_const (ε ^ 2)
  have hne : (‖x‖ ^ 2 + ε ^ 2) ≠ 0 := by
    have h1 : (0 : ℝ) ≤ ‖x‖ ^ 2 := by positivity
    have h2 : (0 : ℝ) < ε ^ 2 := by positivity
    positivity
  have h2 := hbase.rpow_const (p := -p / 2) (Or.inl hne)
  have h2' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => (‖y‖ ^ 2 + ε ^ 2) ^ (-p / 2))
      ((-p * (‖x‖ ^ 2 + ε ^ 2) ^ (-p / 2 - 1)) • innerSL ℝ x) x := by
    convert h2 using 1
    ext v
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  exact h2'

/-- **正则化权沿径向的导数**：`Dφ_ε(x)(x) = -p ‖x‖² (‖x‖²+ε²)^{-p/2-1}`。 -/
theorem hardyP_weight_fderiv_apply_self {p : ℝ} {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (hardyPWeight (n := n) p ε) x) x
      = -p * ‖x‖ ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ (-p / 2 - 1) := by
  have h := hardyP_hasFDerivAt_weight (p := p) hε x
  rw [h.fderiv]
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply,
    real_inner_self_eq_norm_sq]
  ring

/-! ## 正则化权下的向量场与 Leibniz 法则 -/

/-- 正则化权下的向量场分量 `V_i(x) = g(x) φ_ε(x) x_i`。 -/
noncomputable def hardyPVec (p ε : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := g x * (hardyPWeight p ε x * x i)

/-- `y ↦ y i` 的导数是 `innerSL (single i 1)`。 -/
theorem hardyP_hasFDerivAt_coord (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y i)
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) x := by
  have h : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) => (innerSL ℝ (EuclideanSpace.single i (1:ℝ))) y)
      (innerSL ℝ (EuclideanSpace.single i (1:ℝ))) x :=
    (innerSL ℝ (EuclideanSpace.single i (1:ℝ))).hasFDerivAt
  convert h using 1
  funext y
  rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  simp

/-- **正则化权下向量场的 Leibniz 法则**：`V_i` 沿第 `i` 个方向的偏导数。 -/
theorem hardyP_vec_fderiv_apply {p ε : ℝ} (hε : 0 < ε)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 1 g)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (fderiv ℝ (hardyPVec (n := n) p ε g i) x) (EuclideanSpace.single i (1 : ℝ))
      = hardyPWeight p ε x * (x i * (fderiv ℝ g x) (EuclideanSpace.single i (1 : ℝ)))
        + g x * hardyPWeight p ε x
        + g x * (-p * (‖x‖ ^ 2 + ε ^ 2) ^ (-p / 2 - 1)) * x i ^ 2 := by
  have hd : HasFDerivAt g (fderiv ℝ g x) x := ((hg.differentiable (by norm_num)) x).hasFDerivAt
  have hφ : HasFDerivAt (hardyPWeight (n := n) p ε)
      ((-p * (‖x‖ ^ 2 + ε ^ 2) ^ (-p / 2 - 1)) • innerSL ℝ x) x :=
    hardyP_hasFDerivAt_weight hε x
  have hproj := hardyP_hasFDerivAt_coord (n := n) i x
  have hφi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => hardyPWeight p ε y * y i)
      (hardyPWeight p ε x • innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
        + x i • ((-p * (‖x‖ ^ 2 + ε ^ 2) ^ (-p / 2 - 1)) • innerSL ℝ x)) x :=
    hφ.mul hproj
  have hmain := hd.mul hφi
  have hfun : hardyPVec (n := n) p ε g i
      = g * fun y : EuclideanSpace ℝ (Fin n) => hardyPWeight p ε y * y i := rfl
  rw [hfun, hmain.fderiv]
  have hii : (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single i (1 : ℝ)) = 1 := by
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]
    simp
  have hxi : (innerSL ℝ x) (EuclideanSpace.single i (1 : ℝ)) = x i := by
    rw [innerSL_apply_apply, real_inner_comm, EuclideanSpace.inner_single_left]
    simp
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    hii, hxi]
  ring

/-- **散度恒等式**：`\sum_i \partial_i V_i` 的显式表达式。 -/
theorem hardyP_div_vecField {p ε : ℝ} (hε : 0 < ε)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 1 g)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i, (fderiv ℝ (hardyPVec (n := n) p ε g i) x) (EuclideanSpace.single i (1 : ℝ))
      = (fderiv ℝ g x) x * hardyPWeight p ε x
        + (n : ℝ) * (g x * hardyPWeight p ε x)
        + g x * (-p * (‖x‖ ^ 2 + ε ^ 2) ^ (-p / 2 - 1)) * ‖x‖ ^ 2 := by
  have hsum : ∑ i, x i * (fderiv ℝ g x) (EuclideanSpace.single i (1 : ℝ))
      = (fderiv ℝ g x) x := by
    rw [clm_apply_eq_sum_single]
  have hsq : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
    have h := OrthonormalBasis.sum_sq_inner_right (EuclideanSpace.basisFun (Fin n) ℝ) x
    simpa [EuclideanSpace.inner_single_left] using h
  have hexp : ∀ i, (fderiv ℝ (hardyPVec (n := n) p ε g i) x)
        (EuclideanSpace.single i (1 : ℝ))
      = hardyPWeight p ε x * (x i * (fderiv ℝ g x) (EuclideanSpace.single i (1 : ℝ)))
        + g x * hardyPWeight p ε x
        + g x * (-p * (‖x‖ ^ 2 + ε ^ 2) ^ (-p / 2 - 1)) * x i ^ 2 := fun i =>
    hardyP_vec_fderiv_apply hε hg x i
  have h1 : ∑ i, hardyPWeight p ε x * (x i * (fderiv ℝ g x) (EuclideanSpace.single i (1 : ℝ)))
      = hardyPWeight p ε x * (fderiv ℝ g x) x := by
    rw [← Finset.mul_sum, hsum]
  have h2 : ∑ _i : Fin n, g x * hardyPWeight p ε x
      = (n : ℝ) * (g x * hardyPWeight p ε x) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : ∑ i : Fin n, g x * (-p * (‖x‖ ^ 2 + ε ^ 2) ^ (-p / 2 - 1)) * x i ^ 2
      = g x * (-p * (‖x‖ ^ 2 + ε ^ 2) ^ (-p / 2 - 1)) * ‖x‖ ^ 2 := by
    rw [← Finset.mul_sum, hsq]
  simp only [hexp, Finset.sum_add_distrib]
  rw [h1, h2, h3]
  ring


/-! ## 实指数链式法则（`p ≥ 1`，含 `u = 0` 处）

一般 `p` 的 Hardy 不等式需要对 `x ↦ u x ^ p`（`p` 为实数）求导。mathlib 的
`Real.hasDerivAt_rpow_const` 需要条件 `x ≠ 0 ∨ 1 ≤ p`；在 Hardy 不等式的假设 `1 ≤ p` 下，
该条件由 `Or.inr` 直接满足，**不需要**对 `u x = 0` 单独做差商估计：
`p = 1` 时 `p * 0 ^ (p - 1) = 1 * 0 ^ 0 = 1`，`p > 1` 时 `p * 0 ^ (p - 1) = 0`，
两种情形右端都恰好是 `t = 0` 处的导数。 -/

/-- `t ↦ t ^ p`（`p ≥ 1`）在**所有**实数处满足通常的导数公式 `p * t ^ (p - 1)`。 -/
theorem hardyP_hasDerivAt_rpow {p : ℝ} (hp1 : 1 ≤ p) (t : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ p) (p * t ^ (p - 1)) t :=
  Real.hasDerivAt_rpow_const (Or.inr hp1)

/-- **实指数链式法则**（`fderiv` 形式）：`p ≥ 1`、`u` 在 `x` 处可微时，
`y ↦ u y ^ p` 在 `x` 处的导数为 `(p * u x ^ (p - 1)) • fderiv u x`。 -/
theorem hardyP_hasFDerivAt_rpow {p : ℝ} (hp1 : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {u' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : HasFDerivAt u u' x) :
    HasFDerivAt (fun y => u y ^ p) ((p * u x ^ (p - 1)) • u') x := by
  have h := (hardyP_hasDerivAt_rpow hp1 (u x)).comp_hasFDerivAt x hu
  simpa only [Function.comp_def] using h

/-- `p ≥ 1` 时 `y ↦ u y ^ p` 的 `fderiv` 的显式表达式。 -/
theorem hardyP_fderiv_rpow {p : ℝ} (hp1 : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (fun y => u y ^ p) x = (p * u x ^ (p - 1)) • fderiv ℝ u x :=
  (hardyP_hasFDerivAt_rpow hp1 hu.hasFDerivAt).fderiv

/-- 上式沿第 `i` 个坐标方向的取值：`∂ᵢ(u^p) = p u^{p-1} ∂ᵢu`。 -/
theorem hardyP_fderiv_rpow_apply {p : ℝ} (hp1 : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : DifferentiableAt ℝ u x) (i : Fin n) :
    (fderiv ℝ (fun y => u y ^ p) x) (EuclideanSpace.single i (1 : ℝ))
      = p * u x ^ (p - 1) * (fderiv ℝ u x) (EuclideanSpace.single i (1 : ℝ)) := by
  rw [hardyP_fderiv_rpow hp1 hu, ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- `p ≥ 1` 时 `u ^ p` 仍是 `C¹`（`u` 只需 `C¹`，无正性假设）。 -/
theorem hardyP_contDiff_rpow {p : ℝ} (hp1 : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (fun y => u y ^ p) :=
  ContDiff.rpow_const_of_le hu (by simpa using hp1)

/-- 坐标函数 `y ↦ y i` 是 `C¹`。 -/
theorem hardyP_contDiff_coord (i : Fin n) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) => y i) := by
  have h : ContDiff ℝ 1 (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) :=
    (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff
  convert h using 1
  funext y
  rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  simp

/-! ## `C¹` 情形的弱导数与全空间散度定理

上一节 `hardyP_integral_fderiv_single_eq_zero` 要求 `f` 为 `C^∞`。对 `u ∈ C_c^∞`
与实数 `p ≥ 1`，`u ^ p` 一般**只是** `C¹`（例如 `u(x) = x₁²`、`p = 3/2` 时 `u^p = |x₁|³`），
故散度定理必须降到 `C¹` 假设。下面把 `WeakDeriv.hasWeakDeriv_of_contDiff` 的证明
（分部积分，只用到 `u` 的 `C¹` 性与 `fderiv` 的连续性）适配到 `C¹`。 -/

/-- `C¹` 函数（不要求紧支撑）的弱导数等于其经典偏导数。 -/
theorem hardyP_hasWeakDeriv_of_contDiff_one {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) (i : Fin n) :
    HasWeakDeriv u (fun x => (fderiv ℝ u x) (EuclideanSpace.single i (1 : ℝ))) i := by
  have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
      (fderiv ℝ u x) (EuclideanSpace.single i (1 : ℝ)) :=
    hfd.clm_apply continuous_const
  refine ⟨hu.continuous.locallyIntegrable, hcont.locallyIntegrable, ?_⟩
  intro φ hφ hc
  have hv_cont : Continuous fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hv_supp : HasCompactSupport fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
    hasCompactSupport_fderiv_apply hc _
  have hu_int : Integrable fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    simpa only [smul_eq_mul] using
      hu.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hv_cont hv_supp
  have hdu_int : Integrable fun x =>
      (fderiv ℝ u x) (EuclideanSpace.single i 1) * φ x := by
    simpa only [smul_eq_mul] using
      hcont.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
        hφ.continuous hc
  have huphi_int : Integrable fun x => u x * φ x := by
    simpa only [smul_eq_mul] using
      hu.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
        hφ.continuous hc
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume)
    (f := u) (f' := fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1))
    (g := φ) (g' := fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1))
    (B := ContinuousLinearMap.mul ℝ ℝ) (v := EuclideanSpace.single i 1)
    hdu_int hu_int huphi_int
    (fun x _ => ((hu.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt.hasLineDerivAt _)
    (fun x _ => ((hφ.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt.hasLineDerivAt _)
  exact h

/-- **全空间散度定理（`C¹` 版）**：`C¹` 且紧支撑的函数沿坐标方向的偏导数积分为零。

与 `hardyP_integral_fderiv_single_eq_zero` 相比，光滑性从 `C^∞` 降到 `C¹`；
这正是 `u ^ p`（`p ≥ 1` 实数）所需要的形式。 -/
theorem hardyP_integral_fderiv_single_eq_zero_one {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin n) :
    ∫ x, (fderiv ℝ f x) (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  classical
  obtain ⟨V, hVo, hKV, -, ζ, hζcd, hζc, -, -, -, hζone⟩ :=
    exists_smoothPartitionOfUnity_compact (U := Set.univ) isOpen_univ hc.isCompact
      (Set.subset_univ _)
  have hwd : HasWeakDeriv f (fun x => (fderiv ℝ f x) (EuclideanSpace.single i (1 : ℝ))) i :=
    hardyP_hasWeakDeriv_of_contDiff_one hf i
  have hibp := hwd.integral_eq_neg hζcd hζc
  have hL0 : ∀ x, f x * (fderiv ℝ ζ x) (EuclideanSpace.single i (1 : ℝ)) = 0 := by
    intro x
    by_cases hx : x ∈ tsupport f
    · have hxV : x ∈ V := hKV hx
      have heq : ζ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [hVo.mem_nhds hxV] with y hy
        exact hζone y hy
      have hd : fderiv ℝ ζ x = 0 := by
        rw [heq.fderiv_eq]
        exact fderiv_const_apply 1
      rw [hd]
      simp
    · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hz]
      simp
  have hL : ∫ x, f x * (fderiv ℝ ζ x) (EuclideanSpace.single i (1 : ℝ)) = 0 := by
    rw [show (fun x => f x * (fderiv ℝ ζ x) (EuclideanSpace.single i (1 : ℝ)))
        = fun _ => (0 : ℝ) from funext hL0]
    simp
  have hR : ∫ x, (fderiv ℝ f x) (EuclideanSpace.single i (1 : ℝ)) * ζ x
      = ∫ x, (fderiv ℝ f x) (EuclideanSpace.single i (1 : ℝ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (fderiv ℝ f x) (EuclideanSpace.single i (1 : ℝ)) * ζ x
      = (fderiv ℝ f x) (EuclideanSpace.single i (1 : ℝ))
    by_cases hx : x ∈ tsupport f
    · rw [hζone x (hKV hx), mul_one]
    · have hz : fderiv ℝ f x = 0 := by
        have heq : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        rw [heq.fderiv_eq]
        exact fderiv_const_apply 0
      rw [hz]
      simp
  rw [hL, hR] at hibp
  linarith [hibp]



/-! ## `u ^ p` 的散度恒等式（正则化权）

取 `u : ℝⁿ → ℝ` 为 `C¹`、`p ≥ 1`、`ε > 0`，向量场分量为
`V_i(x) = u(x)^p φ_ε(x) x_i`。逐点散度为

`∑ᵢ ∂ᵢVᵢ = u^p div(x φ_ε) + p u^{p-1} (x · Du) φ_ε`，

其中 `div(x φ_ε) = n φ_ε - p ‖x‖² (‖x‖² + ε²)^{-p/2-1}`，并且 `div(x φ_ε) ≥ (n-p) φ_ε`。 -/

/-- 正则化权下向量场 `x φ_ε` 的散度 `div(x φ_ε) = n φ_ε - p ‖x‖² (‖x‖²+ε²)^{-p/2-1}`。 -/
noncomputable def hardyPDiv (p ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (n : ℝ) * hardyPWeight p ε x + (-p) * (‖x‖ ^ 2 + ε ^ 2) ^ (-p / 2 - 1) * ‖x‖ ^ 2

theorem hardyPDiv_apply (p ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hardyPDiv p ε x = (n : ℝ) * hardyPWeight p ε x
      + (-p) * (‖x‖ ^ 2 + ε ^ 2) ^ (-p / 2 - 1) * ‖x‖ ^ 2 := rfl

/-- **散度下界**：`div(x φ_ε) ≥ (n - p) φ_ε`（`p ≥ 0`、`ε > 0`）。

等价于 `p φ_ε ≥ p ‖x‖² (‖x‖²+ε²)^{-p/2-1}`，而后者由
`‖x‖² (‖x‖²+ε²)^{-p/2-1} ≤ (‖x‖²+ε²)(‖x‖²+ε²)^{-p/2-1} = (‖x‖²+ε²)^{-p/2}` 得到。 -/
theorem hardyPDiv_ge {p : ℝ} (hp : 0 ≤ p) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    (n - p) * hardyPWeight p ε x ≤ hardyPDiv p ε x := by
  rw [hardyPDiv, hardyPWeight]
  set t : ℝ := ‖x‖ ^ 2 with ht
  set s : ℝ := ε ^ 2 with hs
  have hs0 : 0 < s := by rw [hs]; positivity
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  set b : ℝ := t + s with hb
  have hbpos : 0 < b := by rw [hb]; linarith
  set φb : ℝ := b ^ (-p / 2) with hφb
  set cb : ℝ := b ^ (-p / 2 - 1) with hcb
  have hcb0 : 0 ≤ cb := by rw [hcb]; exact Real.rpow_nonneg hbpos.le _
  have hkey : t * cb ≤ φb := by
    have hle : t ≤ b := by rw [hb]; linarith
    have h1 : t * cb ≤ b * cb := mul_le_mul_of_nonneg_right hle hcb0
    have h2 : b * cb = φb := by
      rw [hcb, hφb, mul_comm, ← Real.rpow_add_one hbpos.ne']
      congr 1
      ring
    linarith
  have h2 : p * (t * cb) ≤ p * φb := mul_le_mul_of_nonneg_left hkey hp
  calc (n - p) * φb = (n : ℝ) * φb - p * φb := by ring
    _ ≤ (n : ℝ) * φb - p * (t * cb) := by linarith
    _ = (n : ℝ) * φb + (-p) * cb * t := by ring

/-- 散度 `div(x φ_ε)` 光滑（`ε > 0`），故连续。 -/
theorem hardyPDiv_contDiff {p ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (hardyPDiv (n := n) p ε) := by
  have hbase : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2 + ε ^ 2) :=
    (contDiff_norm_sq (𝕜 := ℝ) (n := (⊤ : ℕ∞))).add contDiff_const
  have hψ : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun y : EuclideanSpace ℝ (Fin n) => (‖y‖ ^ 2 + ε ^ 2) ^ (-p / 2 - 1)) := by
    refine hbase.rpow_const_of_ne (fun y => ?_)
    have h1 : (0 : ℝ) ≤ ‖y‖ ^ 2 := by positivity
    have h2 : (0 : ℝ) < ε ^ 2 := by positivity
    linarith
  have hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) (hardyPWeight (n := n) p ε) := hardyPWeight_contDiff hε
  have hnorm2 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) :=
    contDiff_norm_sq (𝕜 := ℝ) (n := (⊤ : ℕ∞))
  unfold hardyPDiv
  exact (contDiff_const.mul hφ).add ((contDiff_const.mul hψ).mul hnorm2)

/-- `u ^ p` 沿 `x` 方向的导数：`D(u^p)(x)(x) = p u^{p-1} (Du(x)(x))`。 -/
theorem hardyP_fderiv_rpow_self {p : ℝ} (hp1 : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : DifferentiableAt ℝ u x) :
    (fderiv ℝ (fun y => u y ^ p) x) x = p * u x ^ (p - 1) * ((fderiv ℝ u x) x) := by
  rw [hardyP_fderiv_rpow hp1 hu, ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- **`u ^ p` 的散度恒等式（逐点）**：

`∑ᵢ ∂ᵢ(u^p φ_ε x_i) = u^p div(x φ_ε) + p u^{p-1} (x · Du) φ_ε`。 -/
theorem hardyP_div_vecField_pow {p ε : ℝ} (hp1 : 1 ≤ p) (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i, (fderiv ℝ (hardyPVec (n := n) p ε (fun y => u y ^ p) i) x)
        (EuclideanSpace.single i (1 : ℝ))
      = (u x) ^ p * hardyPDiv p ε x
        + p * u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x := by
  have hg : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) => u y ^ p) :=
    hardyP_contDiff_rpow hp1 hu
  have h := hardyP_div_vecField (n := n) (p := p) (ε := ε) hε hg x
  have hdu : (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => u y ^ p) x) x
      = p * u x ^ (p - 1) * ((fderiv ℝ u x) x) :=
    hardyP_fderiv_rpow_self hp1 ((hu.differentiable (by simp)).differentiableAt)
  rw [hdu] at h
  rw [h, hardyPDiv]
  ring

/-- `u ^ p` 的 `C¹` 性（用于散度定理）。 -/
theorem hardyP_contDiff_vecField_pow {p ε : ℝ} (hp1 : 1 ≤ p) (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin n) :
    ContDiff ℝ 1 (hardyPVec (n := n) p ε (fun y => u y ^ p) i) := by
  have h1 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) => u y ^ p) :=
    hardyP_contDiff_rpow hp1 hu
  have h2 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) => hardyPWeight p ε y * y i) :=
    ((hardyPWeight_contDiff (n := n) hε).of_le (by simp)).mul (hardyP_contDiff_coord i)
  unfold hardyPVec
  exact h1.mul h2

/-- `u ^ p` 的紧支撑性（`p ≥ 1`，故 `0 ^ p = 0`）。 -/
theorem hardyP_hasCompactSupport_rpow {p : ℝ} (hp1 : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hc : HasCompactSupport u) :
    HasCompactSupport fun y : EuclideanSpace ℝ (Fin n) => u y ^ p :=
  hc.comp_left (g := fun t : ℝ => t ^ p) (Real.zero_rpow (by linarith : p ≠ 0))

/-- 向量场 `u^p φ_ε x` 的紧支撑性。 -/
theorem hardyP_hasCompactSupport_vecField_pow {p ε : ℝ} (hp1 : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hc : HasCompactSupport u) (i : Fin n) :
    HasCompactSupport (hardyPVec (n := n) p ε (fun y => u y ^ p) i) := by
  refine hc.mono' ?_
  intro x hx
  by_contra hcon
  have hz : u x = 0 := image_eq_zero_of_notMem_tsupport hcon
  have hup : u x ^ p = 0 := by rw [hz]; exact Real.zero_rpow (by linarith : p ≠ 0)
  exact hx (by simp [hardyPVec, hup])

/-- **`x ↦ (Du)(x)(x)` 的紧支撑性**：`u` 在 `tsupport u` 之外局部为零，故 `Du = 0`。 -/
theorem hardyP_hasCompactSupport_fderiv_apply_self {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : HasCompactSupport u) :
    HasCompactSupport fun x => (fderiv ℝ u x) x := by
  refine hc.mono' ?_
  intro x hx
  by_contra hcon
  have heq : u =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hcon] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have h0 : fderiv ℝ u x = 0 := by
    rw [heq.fderiv_eq]
    exact fderiv_const_apply 0
  exact hx (by simp [h0])



/-! ## 散度恒等式的积分形式与 `ε` 版本的 Hardy 不等式 -/

/-- `u` 在 `tsupport u` 之外局部为零。 -/
theorem hardyP_eventuallyEq_zero_of_notMem_tsupport {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ tsupport u) :
    u =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
  filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hx] with y hy
  exact image_eq_zero_of_notMem_tsupport hy

/-- `u` 在 `tsupport u` 之外 `fderiv` 为零。 -/
theorem hardyP_fderiv_eq_zero_of_notMem_tsupport {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ tsupport u) : fderiv ℝ u x = 0 := by
  rw [(hardyP_eventuallyEq_zero_of_notMem_tsupport hx).fderiv_eq]
  exact fderiv_const_apply 0

set_option maxHeartbeats 2000000 in
/-- **散度恒等式的积分形式**：`u ∈ C¹` 紧支撑、`p ≥ 1`、`ε > 0` 时

`∫ u^p div(x φ_ε) = -p ∫ u^{p-1} (x · Du) φ_ε`。 -/
theorem hardyP_integral_div_eq {p ε : ℝ} (hp1 : 1 ≤ p) (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    ∫ x, (u x) ^ p * hardyPDiv p ε x
      = -p * ∫ x, u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp1
  have hpne : p ≠ 0 := by linarith
  have hcont_pow : Continuous fun x : EuclideanSpace ℝ (Fin n) => u x ^ p :=
    hu.continuous.rpow_const (fun _ => Or.inr hp0)
  have hcont_powm1 : Continuous fun x : EuclideanSpace ℝ (Fin n) => u x ^ (p - 1) :=
    hu.continuous.rpow_const (fun _ => Or.inr (by linarith))
  have hcont_φ : Continuous fun x : EuclideanSpace ℝ (Fin n) => hardyPWeight p ε x :=
    (hardyPWeight_contDiff (n := n) hε).continuous
  have hcont_Du : Continuous fun x : EuclideanSpace ℝ (Fin n) => (fderiv ℝ u x) x :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_id
  have hcont_div : Continuous fun x : EuclideanSpace ℝ (Fin n) => hardyPDiv p ε x :=
    (hardyPDiv_contDiff (n := n) hε).continuous
  -- 逐点恒等式
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin n),
      (u x) ^ p * hardyPDiv p ε x
        + p * u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x
      = ∑ i, (fderiv ℝ (hardyPVec (n := n) p ε (fun y => u y ^ p) i) x)
          (EuclideanSpace.single i (1 : ℝ)) := fun x =>
    (hardyP_div_vecField_pow hp1 hε hu x).symm
  have hzero : ∀ i : Fin n,
      ∫ x, (fderiv ℝ (hardyPVec (n := n) p ε (fun y => u y ^ p) i) x)
          (EuclideanSpace.single i (1 : ℝ)) = 0 := fun i =>
    hardyP_integral_fderiv_single_eq_zero_one (hardyP_contDiff_vecField_pow hp1 hε hu i)
      (hardyP_hasCompactSupport_vecField_pow hp1 hc i) i
  have hFin : ∀ i : Fin n, Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (fderiv ℝ (hardyPVec (n := n) p ε (fun y => u y ^ p) i) x)
        (EuclideanSpace.single i (1 : ℝ))) volume := fun i =>
    (((hardyP_contDiff_vecField_pow hp1 hε hu i).continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply (hardyP_hasCompactSupport_vecField_pow hp1 hc i)
        (EuclideanSpace.single i (1 : ℝ)))
  -- 总积分为零
  have hInt : ∫ x, ((u x) ^ p * hardyPDiv p ε x
      + p * u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x) = 0 := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) =>
        (u x) ^ p * hardyPDiv p ε x
          + p * u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x)
        = fun x => ∑ i, (fderiv ℝ (hardyPVec (n := n) p ε (fun y => u y ^ p) i) x)
            (EuclideanSpace.single i (1 : ℝ)) := funext hpoint
    rw [hfun, integral_finsetSum Finset.univ (fun i _ => hFin i)]
    simp only [hzero, Finset.sum_const_zero]
  -- 两项分别可积
  have hcs1 : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) =>
      (u x) ^ p * hardyPDiv p ε x := by
    refine hc.mono' ?_
    intro x hx
    by_contra hcon
    have hz : u x = 0 := image_eq_zero_of_notMem_tsupport hcon
    have hup : u x ^ p = 0 := by rw [hz]; exact Real.zero_rpow hpne
    exact hx (by simp [hup])
  have hI1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (u x) ^ p * hardyPDiv p ε x) volume :=
    (hcont_pow.mul hcont_div).integrable_of_hasCompactSupport hcs1
  have hcs2 : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) =>
      p * u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x := by
    refine hc.mono' ?_
    intro x hx
    by_contra hcon
    have hfd : fderiv ℝ u x = 0 := hardyP_fderiv_eq_zero_of_notMem_tsupport hcon
    exact hx (by simp [hfd])
  have hcont2 : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
      p * u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
        (p * u x ^ (p - 1) * ((fderiv ℝ u x) x)) * hardyPWeight p ε x :=
      ((continuous_const.mul hcont_powm1).mul hcont_Du).mul hcont_φ
    exact h0.congr (fun x => by ring)
  have hI2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      p * u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x) volume :=
    hcont2.integrable_of_hasCompactSupport hcs2
  have hI2' : ∫ x, p * u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x
      = p * ∫ x, u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x := by
    have hcongr : (fun x : EuclideanSpace ℝ (Fin n) =>
          p * u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x)
        = fun x => p * (u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x) := by
      funext x; ring
    rw [hcongr, integral_const_mul]
  have hsplit : (∫ x, (u x) ^ p * hardyPDiv p ε x)
      + (∫ x, p * u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x) = 0 := by
    rw [← integral_add hI1 hI2]
    exact hInt
  rw [hI2'] at hsplit
  linarith [hsplit]

set_option maxHeartbeats 2000000 in
/-- **`ε` 版本的 Hardy 不等式**（Evans §5.8.2 的中间不等式）：设
`u ∈ C_c^∞(ℝⁿ)`、`u ≥ 0`、`1 ≤ p`、`ε > 0`，则

`(n - p) ∫ u^p φ_ε ≤ p ∫ u^{p-1} ‖x‖ ‖Du‖ φ_ε`，

其中 `φ_ε(x) = (‖x‖² + ε²)^{-p/2}`。 -/
theorem hardyP_eps_inequality {p ε : ℝ} (hp1 : 1 ≤ p) (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (hc : HasCompactSupport u) (hnn : ∀ x, 0 ≤ u x) :
    ((n : ℝ) - p) * ∫ x, (u x) ^ p * hardyPWeight p ε x
      ≤ p * ∫ x, u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * hardyPWeight p ε x := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have hp0 : 0 ≤ p := le_trans zero_le_one hp1
  have hpne : p ≠ 0 := by linarith
  have hpm10 : 0 ≤ p - 1 := by linarith
  have hcont_pow : Continuous fun x : EuclideanSpace ℝ (Fin n) => u x ^ p :=
    hu.continuous.rpow_const (fun _ => Or.inr hp0)
  have hcont_powm1 : Continuous fun x : EuclideanSpace ℝ (Fin n) => u x ^ (p - 1) :=
    hu.continuous.rpow_const (fun _ => Or.inr hpm10)
  have hcont_φ : Continuous fun x : EuclideanSpace ℝ (Fin n) => hardyPWeight p ε x :=
    (hardyPWeight_contDiff (n := n) hε).continuous
  have hcont_norm : Continuous fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ := continuous_norm
  have hcont_Du : Continuous fun x : EuclideanSpace ℝ (Fin n) => (fderiv ℝ u x) x :=
    (hu1.continuous_fderiv (by simp)).clm_apply continuous_id
  have hcont_nDu : Continuous fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ u x‖ :=
    (hu1.continuous_fderiv (by simp)).norm
  have hcont_div : Continuous fun x : EuclideanSpace ℝ (Fin n) => hardyPDiv p ε x :=
    (hardyPDiv_contDiff (n := n) hε).continuous
  -- 紧支撑
  have hcs1 : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) =>
      (u x) ^ p * hardyPWeight p ε x := by
    refine hc.mono' ?_
    intro x hx
    by_contra hcon
    have hz : u x = 0 := image_eq_zero_of_notMem_tsupport hcon
    have hup : u x ^ p = 0 := by rw [hz]; exact Real.zero_rpow hpne
    exact hx (by simp [hup])
  have hcs2 : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) =>
      (u x) ^ p * hardyPDiv p ε x := by
    refine hc.mono' ?_
    intro x hx
    by_contra hcon
    have hz : u x = 0 := image_eq_zero_of_notMem_tsupport hcon
    have hup : u x ^ p = 0 := by rw [hz]; exact Real.zero_rpow hpne
    exact hx (by simp [hup])
  have hcs3 : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) =>
      u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x := by
    refine hc.mono' ?_
    intro x hx
    by_contra hcon
    have hfd : fderiv ℝ u x = 0 := hardyP_fderiv_eq_zero_of_notMem_tsupport hcon
    exact hx (by simp [hfd])
  have hcs4 : HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) =>
      u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * hardyPWeight p ε x := by
    refine hc.mono' ?_
    intro x hx
    by_contra hcon
    have hfd : fderiv ℝ u x = 0 := hardyP_fderiv_eq_zero_of_notMem_tsupport hcon
    exact hx (by simp [hfd])
  -- 连续性（把 `p *` 提到最外层）
  have hcont2 : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
      p * u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
        (p * u x ^ (p - 1) * ((fderiv ℝ u x) x)) * hardyPWeight p ε x :=
      ((continuous_const.mul hcont_powm1).mul hcont_Du).mul hcont_φ
    exact h0.congr (fun x => by ring)
  -- 可积性
  have hI1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (u x) ^ p * hardyPWeight p ε x) volume :=
    (hcont_pow.mul hcont_φ).integrable_of_hasCompactSupport hcs1
  have hI2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (u x) ^ p * hardyPDiv p ε x) volume :=
    (hcont_pow.mul hcont_div).integrable_of_hasCompactSupport hcs2
  have hI3 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x) volume :=
    ((hcont_powm1.mul hcont_Du).mul hcont_φ).integrable_of_hasCompactSupport hcs3
  have hI4 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * hardyPWeight p ε x) volume :=
    (((hcont_powm1.mul hcont_norm).mul hcont_nDu).mul hcont_φ).integrable_of_hasCompactSupport
      hcs4
  have hIntL : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      ((n : ℝ) - p) * ((u x) ^ p * hardyPWeight p ε x)) volume := hI1.const_mul _
  -- (a) 散度下界 `div(x φ_ε) ≥ (n-p) φ_ε`
  have hstep1 : ((n : ℝ) - p) * ∫ x, (u x) ^ p * hardyPWeight p ε x
      ≤ ∫ x, (u x) ^ p * hardyPDiv p ε x := by
    have hnn' : 0 ≤ ∫ x, ((u x) ^ p * hardyPDiv p ε x
        - ((n : ℝ) - p) * ((u x) ^ p * hardyPWeight p ε x)) := by
      refine integral_nonneg (f := fun x : EuclideanSpace ℝ (Fin n) =>
        (u x) ^ p * hardyPDiv p ε x
          - ((n : ℝ) - p) * ((u x) ^ p * hardyPWeight p ε x)) ?_
      intro x
      show (0 : ℝ) ≤ (u x) ^ p * hardyPDiv p ε x
        - ((n : ℝ) - p) * ((u x) ^ p * hardyPWeight p ε x)
      have hp' : 0 ≤ (u x) ^ p := Real.rpow_nonneg (hnn x) p
      have hge := hardyPDiv_ge hp0 hε x
      have hsub : 0 ≤ hardyPDiv p ε x - ((n : ℝ) - p) * hardyPWeight p ε x := by linarith
      calc (0 : ℝ)
          ≤ (u x) ^ p * (hardyPDiv p ε x - ((n : ℝ) - p) * hardyPWeight p ε x) :=
            mul_nonneg hp' hsub
        _ = (u x) ^ p * hardyPDiv p ε x
              - ((n : ℝ) - p) * ((u x) ^ p * hardyPWeight p ε x) := by ring
    have hsub' : ∫ x, ((u x) ^ p * hardyPDiv p ε x
          - ((n : ℝ) - p) * ((u x) ^ p * hardyPWeight p ε x))
        = (∫ x, (u x) ^ p * hardyPDiv p ε x)
          - ((n : ℝ) - p) * (∫ x, (u x) ^ p * hardyPWeight p ε x) := by
      rw [integral_sub hI2 hIntL, integral_const_mul]
    rw [hsub'] at hnn'
    linarith
  -- (b) 散度恒等式
  have hdiv_eq := hardyP_integral_div_eq (n := n) hp1 hε hu1 hc
  -- (c) 用 `‖x‖ ‖Du‖` 控制 `x · Du`
  have hstep3 : -p * ∫ x, u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x
      ≤ p * ∫ x, u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * hardyPWeight p ε x := by
    have hnn' : 0 ≤ ∫ x, (u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x
        + u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * hardyPWeight p ε x) := by
      refine integral_nonneg (f := fun x : EuclideanSpace ℝ (Fin n) =>
        u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x
          + u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * hardyPWeight p ε x) ?_
      intro x
      show (0 : ℝ) ≤ u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x
        + u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * hardyPWeight p ε x
      have hA : 0 ≤ u x ^ (p - 1) := Real.rpow_nonneg (hnn x) (p - 1)
      have hφ : 0 ≤ hardyPWeight p ε x := (hardyPWeight_pos hε x).le
      have hop : ‖(fderiv ℝ u x) x‖ ≤ ‖fderiv ℝ u x‖ * ‖x‖ := (fderiv ℝ u x).le_opNorm x
      have h1 : -(‖fderiv ℝ u x‖ * ‖x‖) ≤ (fderiv ℝ u x) x := by
        rw [Real.norm_eq_abs] at hop
        linarith [neg_abs_le ((fderiv ℝ u x) x)]
      have hsum : 0 ≤ (fderiv ℝ u x) x + ‖fderiv ℝ u x‖ * ‖x‖ := by linarith
      have hprod : 0 ≤ u x ^ (p - 1) * hardyPWeight p ε x := mul_nonneg hA hφ
      have hval : u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x
            + u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * hardyPWeight p ε x
          = u x ^ (p - 1) * hardyPWeight p ε x
            * ((fderiv ℝ u x) x + ‖fderiv ℝ u x‖ * ‖x‖) := by ring
      rw [hval]
      exact mul_nonneg hprod hsum
    have hsplit : (∫ x, (u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x
          + u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * hardyPWeight p ε x))
        = (∫ x, u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x)
          + (∫ x, u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * hardyPWeight p ε x) :=
      integral_add hI3 hI4
    rw [hsplit] at hnn'
    have h4 : 0 ≤ p * ((∫ x, u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x)
        + (∫ x, u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * hardyPWeight p ε x)) :=
      mul_nonneg hp0 hnn'
    rw [mul_add] at h4
    have hgoal : -p * ∫ x, u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x
        = -(p * ∫ x, u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x) := by ring
    rw [hgoal]
    linarith [h4]
  calc ((n : ℝ) - p) * ∫ x, (u x) ^ p * hardyPWeight p ε x
      ≤ ∫ x, (u x) ^ p * hardyPDiv p ε x := hstep1
    _ = -p * ∫ x, u x ^ (p - 1) * ((fderiv ℝ u x) x) * hardyPWeight p ε x := hdiv_eq
    _ ≤ p * ∫ x, u x ^ (p - 1) * ‖x‖ * ‖fderiv ℝ u x‖ * hardyPWeight p ε x := hstep3



/-! ## `ε → 0`：正则化权关于 `ε` 的单调性与逐点极限

这一节给出 `hardyP_eps_inequality` 取 `ε → 0` 所需的**单调性**：

* `hardyPWeight_mono`：`ε` 越小，权 `φ_ε(x) = (‖x‖²+ε²)^{-p/2}` 越大（`p ≥ 0`）。

配合 `ε_k = 1/(k+1) ↓ 0` 便有 `φ_{ε_k}(x) ↑ |x|^{-p}`（`x ≠ 0`），
再由 `lintegral_iSup` 即得 `∫⁻ u^p φ_{ε_k} ↑ ∫⁻ u^p |x|^{-p}`。
逐点极限本身（`(‖x‖²)^{-p/2} = ‖x‖^{-p}` 由 `Real.rpow_mul` 给出）尚未在此文件中写成
`Filter.Tendsto` 形式，原因见文件头「仍未完成」第 1 条。 -/

/-- **权关于 `ε` 单调**：`0 < ε' ≤ ε` 时 `φ_ε(x) ≤ φ_{ε'}(x)`（`p ≥ 0`）。

因 `-p/2 ≤ 0`，而 `‖x‖² + ε'² ≤ ‖x‖² + ε²`，负指数幂反转不等号。 -/
theorem hardyPWeight_mono {p : ℝ} (hp : 0 ≤ p) {ε ε' : ℝ} (hε' : 0 < ε') (hεε' : ε' ≤ ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    hardyPWeight p ε x ≤ hardyPWeight p ε' x := by
  show (‖x‖ ^ 2 + ε ^ 2) ^ (-p / 2) ≤ (‖x‖ ^ 2 + ε' ^ 2) ^ (-p / 2)
  have hpos : 0 < ‖x‖ ^ 2 + ε' ^ 2 := by positivity
  have hle : ‖x‖ ^ 2 + ε' ^ 2 ≤ ‖x‖ ^ 2 + ε ^ 2 := by
    have hsq : ε' ^ 2 ≤ ε ^ 2 := by nlinarith
    linarith
  exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)


end LeanProject.PDE
