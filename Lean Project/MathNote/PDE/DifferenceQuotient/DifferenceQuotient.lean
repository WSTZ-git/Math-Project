import Mathlib
import MathNote.PDE.WeakDeriv.Sobolev
import MathNote.PDE.WeakDeriv.SobolevBasic
import MathNote.PDE.Approximation.Approximation
import MathNote.PDE.Holder.Holder

/-!
# 差商与 `W^{1,p}` 的刻画（§4 上半）

对应 LaTeX：`Chapter-05/section-04.tex` 第 1 小节
（`subsubsection:ch05-差商W1p`，行 1--1390）。

* `diffQuot h u i x`：差商 `D_i^h u(x) = (u(x + h eᵢ) - u(x)) / h`
  （`definition:ch05-差商`）
* `exists_dist_pos_of_isCompact_subset_open`：紧集到边界有正距离
* `precompact_translate`：紧集平移的紧性（`proposition:紧集平移与紧参数平移集`）
* `translate_mem_of_mem_of_small`：开集内部小幅平移仍在原开集中
  （`proposition:开集内部小幅平移后仍在原本开集中`）
* `integral_diffQuot_mul`：差商的分部积分公式
  （`theorem:ch05-差商的分部积分公式`）
* `memW1p_of_diffQuot_bounded`：差商有界 ⟹ 弱导数存在
  （`theorem:ch05-差商弱导数`）
* `tangential_diffQuot_estimate_of_bound`：平直边界附近的切向差商估计的
  旧同名版（真证明见 `DifferenceQuotient/TangentialEstimate.lean` 的
  `TangentialDQ.tangential_diffQuot_estimate`，笔记版见
  `Ch05/S04g_DiffQuot.tangential_diffQuot_estimate_note`；见 `Ch05/ENV_AUDIT.md` §4 #8）
* `hasWeakDeriv_locallyBounded_of_locallyLip`：`W^{1,∞}` 局部刻画的 `⟸` 方向
  （`theorem:ch05-W1infty局部刻画`；双向版见 `Ch05/S04f_W1infty.lean`）

## 状态

已完全证明：`exists_dist_pos_of_isCompact_subset_open`、
`precompact_translate`、`translate_mem_of_mem_of_small`、`integral_diffQuot_mul`、
`hasWeakDeriv_of_lipschitzOn` / `hasWeakDeriv_fderiv_of_lipschitzOn`（利用
`AdditionalTopics.rademacher` 与差商的分部积分公式，
见下方「Lipschitz 函数的弱导数」一节）、
`hasWeakDeriv_locallyBounded_of_locallyLip`。

另已证明：

* `TangentialDQ.tangential_diffQuot_estimate`：**不需要 ACL 理论**。逐点有
  `‖iterDeriv u [i] x‖ₑ^p ≤ liminf_k ‖D^{h_k} u x‖ₑ^p`（可微点用
  `tendsto_diffQuot_nhdsNE`，不可微点 `fderiv` 取零），再对 `volume.restrict U` 用 Fatou
  引理与差商在 `Lᵖ(U)` 上的一致界。
* `hasWeakDerivMulti_iterDeriv_of_ae_eq`、`memWkpOn_of_ae_eq_contDiff_bounded`：
  用于替换原 `memWkinfty_iff_contDiffOn_lipschitz`（其 `↔` 为假，反例见该节）。
* `avg_lintegral_le`、`lintegral_restrict_add_right_le`、
  `diffQuot_eq_intervalIntegral_of_contDiff`：`diffQuot_tendsto_weakDeriv` 的三块技术件
  （Jensen+Tonelli、平移换元、光滑情形的微积分基本定理）。

另已证明（本轮新增，均在 `section DiffQuotHelpers` 中，服务于
`diffQuot_tendsto_weakDeriv`）：

* `diffQuot_avg_lintegral_le_ae`：**可测版 Jensen + Tonelli**
  `∫⁻_K ‖∫_0^1 F x t dt‖^r ≤ ∫⁻_t ∫⁻_x ‖F x t‖^r`
  （把 `avg_lintegral_le` 的连续性假设换成截面可测 + 联合可测）。
* `diffQuot_abs_add_rpow_le`、`diffQuot_eNorm_add_rpow_le`：`|a+b|^r ≤ 2^r(|a|^r+|b|^r)`。
* `diffQuot_smooth_step`：**光滑情形的单步估计**
  `∫⁻_K ‖D^h v - g‖^r ≤ 2^r(∫⁻_{K₂}‖∂_i v - g‖^r + ∫⁻_{(0,1]}∫⁻_K ‖g(·+th eᵢ) - g‖^r)`。
  这是 `diffQuot_tendsto_weakDeriv` 的**数学核心**（Jensen + Tonelli + 平移换元）。
* `diffQuot_mollify_congr_of_eq_on_ball`、`diffQuot_mollify_ae_tendsto`：
  磨光的局部相容性与几乎处处收敛（本文件不能导入 `SobolevInequality`，故独立给出）。
* `diffQuot_ae_shift`、`diffQuot_ae_translate`：`∀ᵐ` 命题与 a.e. 等式的平移搬运
  （`QuasiMeasurePreserving` 的实例展开在 `EuclideanSpace` 上开销很大，
  故单独成引理并给足 heartbeats —— 直接内联会触发 `whnf` 超时）。

另已证明（本轮新增，位于 `section DiffQuotHelpers` **之后**，供主定理收尾）：

* `diffQuot_rpow_eLpNorm_eq_lintegral`：`(eLpNorm g p μ)^r = ∫⁻ ‖g‖^r ∂μ`（`r = p.toReal`，
  对任意测度 `μ`）；
* `diffQuot_tendsto_lintegral_sub_translation`：`∫⁻ x, ‖f (x + s) - f x‖^r → 0`（`s → 0`）。
  二者是 `Compactness.lean` 中 `fk_rpow_eLpNorm_eq_lintegral` /
  `fk_tendsto_lintegral_sub_translation` 的本地副本，原因见下。

`memW1p_of_diffQuot_bounded` 已整体移到 `DifferenceQuotientW1p.lean`（`Compactness.lean`
之后，见该处模块 docstring；对应笔记环境 `theorem:ch05-差商弱导数` 的核验见
`Ch05/ENV_AUDIT.md` §4）。

## 移到 `DifferenceQuotientW1p.lean` 的部分

`memW1p_of_diffQuot_bounded`（`theorem:ch05-差商弱导数`）因导入环
`DifferenceQuotient.lean → Extension.lean → Compactness.lean` 不能留在本文件，
已移到 `DifferenceQuotientW1p.lean`。该文件同时给出：

* 原陈述为**假**的反例（`n = 1`、`U = (0,1)`、`u = 1_U`、`C = 0`）：差商界在
  `U` 内部成立而全局弱导数不存在；加 `hout` 也不够；
* 修正后的陈述 `memW1p_of_diffQuot_bounded`（检验函数限制为 `TestFunction U`）；
* 已证的「取极限第一步」`tendsto_integral_mul_diffQuot`：`∫ u · D^h φ → ∫ u · ∂_i φ`
  （控制收敛定理；配合本文的 `integral_diffQuot_mul`，弱导数恒等式取极限的两半
  都在 `DifferenceQuotientW1p.lean` 所引的 `DqwPairing` 链中完成）。

## 修改过的陈述

`TODO(statement fixed)`: 原定理 `W1infty_iff_lipschitzOn` 原陈述为 `↔`，但其
「弱导数局部有界 ⇒ 局部 Lipschitz」方向是**假**的：
取 `n ≥ 1`、`u = 1_{0}`（单点指示函数），则 `g = 0` 是它的弱导数且
局部有界，但 `u` 在 `0` 处不连续，故不局部 Lipschitz。
因此把该定理修改为真的方向（局部 Lipschitz ⇒ 弱导数存在且局部有界）
并给出完整证明；名字中的 `iff` 与陈述不符，已随陈述一并改名为
`hasWeakDeriv_locallyBounded_of_locallyLip`。

`TODO(statement fixed)`: 原定理 `memWkinfty_iff_contDiffOn_lipschitz` 已**删除**，
因为它的 `↔` 按字面为假（两处独立缺陷，各给反例；详见文末
「`W^{k,∞}` 与 `C^{k-1,1}`：反例与可证方向」一节）：
`k = 0`、`U = (0,1)`、`u x = 1/x` 给出 `⟸` 的反例（右端只要求局部 Lipschitz，
不控制 `U` 上的有界性）；右端只要求 `u =ᵐ[volume.restrict U] v` 而 `HasWeakDeriv`
是全空间概念，`u = 1_{[2,3]}`、`v ≡ 0`、`U = ball 0 1` 给出另一反例。
现以 `memWkpOn_of_ae_eq_contDiff_bounded`（可证方向，已证明）取代之。
-/

open MeasureTheory
open Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 差商 -/

/-- 沿 `eᵢ` 方向、步长 `h` 的平移向量。 -/
noncomputable def shiftVec (i : Fin n) (h : ℝ) : EuclideanSpace ℝ (Fin n) :=
  h • EuclideanSpace.single i 1

@[simp] theorem shiftVec_zero (i : Fin n) : shiftVec i 0 = 0 := by
  simp [shiftVec]

/-- 沿 `eᵢ` 方向的平移。 -/
noncomputable def translate (i : Fin n) (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x + shiftVec i h

/-- **差商** `D_i^h u(x)`（`definition:ch05-差商`）。 -/
noncomputable def diffQuot (i : Fin n) (h : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (u (translate i h x) - u x) / h

/-- 向后差商 `D_i^{-h} u(x)`。 -/
noncomputable def diffQuotBack (i : Fin n) (h : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (u x - u (translate i (-h) x)) / h

theorem diffQuot_def (i : Fin n) (h : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    diffQuot i h u x = (u (x + shiftVec i h) - u x) / h := rfl

/-- 平移向量的范数就是步长的绝对值：`‖h • eᵢ‖ = |h|`。 -/
theorem shiftVec_norm (i : Fin n) (h : ℝ) : ‖shiftVec i h‖ = |h| := by
  rw [shiftVec, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

/-- 平移前后两点的距离就是步长的绝对值：`dist x (x + h eᵢ) = |h|`。 -/
theorem translate_dist (i : Fin n) (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    dist x (translate i h x) = |h| := by
  rw [dist_eq_norm]
  have h1 : x - translate i h x = -shiftVec i h := by
    simp only [translate]
    abel
  rw [h1, norm_neg]
  exact shiftVec_norm i h

/-! ## 平移的紧性 -/

/-- 紧集到闭集（边界）有正距离：`K` 紧、`K ⊆ U`、`U` 开 ⟹ `dist(K, ∂U) > 0`。 -/
theorem exists_dist_pos_of_isCompact_subset_open {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ d > 0, ∀ x ∈ K, ∀ y, y ∉ U → d ≤ dist x y := by
  obtain ⟨d, hd, hdU⟩ := hK.exists_thickening_subset_open hUo hKU
  refine ⟨d, hd, fun x hx y hy => ?_⟩
  by_contra hcon
  have hcon' : dist x y < d := not_le.mp hcon
  exact hy (hdU (Metric.mem_thickening_iff.mpr ⟨x, hx, by rwa [dist_comm] at hcon'⟩))

/-- **紧集平移的紧性**（`proposition:紧集平移与紧参数平移集`）。 -/
theorem precompact_translate {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ δ > 0, ∀ i : Fin n, ∀ h : ℝ, |h| < δ → ∀ x ∈ K, translate i h x ∈ U := by
  obtain ⟨d, hd, hdK⟩ := exists_dist_pos_of_isCompact_subset_open hUo hK hKU
  refine ⟨d, hd, fun i h hh x hx => ?_⟩
  by_contra hcon
  have h1 := hdK x hx (translate i h x) hcon
  rw [translate_dist] at h1
  linarith

/-- **开集内部小幅平移后仍在原本开集中**
（`proposition:开集内部小幅平移后仍在原本开集中`）。 -/
theorem translate_mem_of_mem_of_small {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ∃ δ > 0, ∀ i : Fin n, ∀ h : ℝ, |h| < δ → translate i h x ∈ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hUo x hx
  refine ⟨ε, hε, fun i h hh => hεU ?_⟩
  rw [Metric.mem_ball, dist_comm, translate_dist]
  exact hh

/-! ## 差商的分部积分公式 -/

/-- 紧支撑函数平移后仍具紧支撑：`φ ∈ C_c` ⟹ `x ↦ φ (x + s) ∈ C_c`。 -/
theorem translate_hasCompactSupport {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : HasCompactSupport φ) (s : EuclideanSpace ℝ (Fin n)) :
    HasCompactSupport fun x => φ (x + s) :=
  h.comp_homeomorph (Homeomorph.addRight s)

/-- **差商的分部积分公式**（`theorem:ch05-差商的分部积分公式`）。

`∫ u · D_i^h v = -∫ D_i^{-h} u · v`（差商版的「分部积分」）。 -/
theorem integral_diffQuot_mul {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (i : Fin n) {h : ℝ} (hh : h ≠ 0) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ : TestFunction Set.univ φ) :
    ∫ x, u x * diffQuot i h φ x = -∫ x, diffQuotBack i h u x * φ x := by
  -- 记 `s = h • eᵢ`。核心是平移不变性 `∫ x, u (x - s) φ x = ∫ x, u x φ (x + s)`。
  have hφc : Continuous φ := hφ.contDiff.continuous
  have hφk : HasCompactSupport φ := hφ.hasCompactSupport
  have hs : shiftVec i (-h) = -shiftVec i h := by
    simp [shiftVec, neg_smul]
  have hψc : Continuous fun x => φ (x + shiftVec i h) :=
    hφc.comp (continuous_id.add continuous_const)
  have hψk : HasCompactSupport fun x => φ (x + shiftVec i h) :=
    translate_hasCompactSupport hφk _
  have hA : Integrable (fun x => u x * φ (x + shiftVec i h)) volume := by
    simpa only [smul_eq_mul] using hu.integrable_smul_right_of_hasCompactSupport hψc hψk
  have hB : Integrable (fun x => u x * φ x) volume := by
    simpa only [smul_eq_mul] using hu.integrable_smul_right_of_hasCompactSupport hφc hφk
  have hC : Integrable (fun x => u (x - shiftVec i h) * φ x) volume := by
    have h' := Integrable.comp_sub_right (μ := volume)
      (f := fun x => u x * φ (x + shiftVec i h)) hA (shiftVec i h)
    simpa only [sub_add_cancel] using h'
  have hshift : ∫ x, u (x - shiftVec i h) * φ x = ∫ x, u x * φ (x + shiftVec i h) := by
    have h' := integral_sub_right_eq_self (μ := volume)
      (f := fun y => u y * φ (y + shiftVec i h)) (shiftVec i h)
    simpa only [sub_add_cancel] using h'
  -- 左端 `= (A - B) / h`
  have hL : ∫ x, u x * diffQuot i h φ x
      = ((∫ x, u x * φ (x + shiftVec i h)) - ∫ x, u x * φ x) / h := by
    have e1 : (fun x => u x * diffQuot i h φ x)
        = fun x => u x * ((φ (x + shiftVec i h) - φ x) / h) := rfl
    rw [e1]
    have e2 : (fun x => u x * ((φ (x + shiftVec i h) - φ x) / h))
        = fun x => (u x * φ (x + shiftVec i h) - u x * φ x) / h := by
      funext x; ring
    rw [e2, integral_div, integral_sub hA hB]
  -- 右端的积分 `= (B - A) / h`
  have hR : ∫ x, diffQuotBack i h u x * φ x
      = ((∫ x, u x * φ x) - ∫ x, u x * φ (x + shiftVec i h)) / h := by
    have e1 : (fun x => diffQuotBack i h u x * φ x)
        = fun x => ((u x - u (x - shiftVec i h)) / h) * φ x := by
      funext x
      simp only [diffQuotBack, translate, hs, sub_eq_add_neg]
    rw [e1]
    have e2 : (fun x => ((u x - u (x - shiftVec i h)) / h) * φ x)
        = fun x => (u x * φ x - u (x - shiftVec i h) * φ x) / h := by
      funext x; ring
    rw [e2, integral_div, integral_sub hB hC, hshift]
  rw [hL, hR]
  ring

/-- 差商的 Leibniz 型乘积估计（`theorem:ch05-差商的分部积分公式` 之后的推论）。 -/
theorem diffQuot_add (i : Fin n) (h : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    diffQuot i h (fun y => u y + v y) x = diffQuot i h u x + diffQuot i h v x := by
  simp only [diffQuot]
  field_simp
  ring

theorem diffQuot_const_mul (i : Fin n) (h : ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diffQuot i h (fun y => c * u y) x = c * diffQuot i h u x := by
  simp only [diffQuot]
  ring_nf

/-! ## 差商与弱导数 -/

/-! ### 为 `diffQuot_tendsto_weakDeriv` 准备的三块技术件

这三条把 `diffQuot_tendsto_weakDeriv` 的证明缺口从「测度论管道」压缩到「组装」：
`diffQuot_eq_intervalIntegral_of_contDiff`（光滑情形的微积分基本定理）、
`avg_lintegral_le`（Jensen + Tonelli）、`lintegral_restrict_add_right_le`（平移换元）。 -/

/-- **Jensen + Tonelli**：`‖∫_0^1 F x t dt‖^r` 在 `K` 上的 `L^r` 积分被 `F` 的 `L^r`
二重积分控制（`r ≥ 1`）。

证明：逐点用 `eNorm_integral_le_lintegral_eNorm`（Bochner 积分的三角不等式）与
`lpTools_rpow_lintegral_mul_le`（取 `Φ ≡ 1`、`μ = volume.restrict (Set.Ioc 0 1)`，
其总质量为 `1`，即 Jensen 不等式）；再对测度 `volume.restrict K` 用
`lintegral_lintegral_swap`（Tonelli）交换 `x` 与 `t`。 -/
lemma avg_lintegral_le {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hF : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ => F p.1 p.2)
    {K : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ x in K, ‖∫ t in (0:ℝ)..1, F x t‖ₑ ^ r
      ≤ ∫⁻ t in Set.Ioc (0:ℝ) 1, ∫⁻ x in K, ‖F x t‖ₑ ^ r := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖∫ t in (0:ℝ)..1, F x t‖ₑ ^ r
        ≤ ∫⁻ t in Set.Ioc (0:ℝ) 1, ‖F x t‖ₑ ^ r := by
    intro x
    have hcont : Continuous fun t : ℝ => F x t := by
      have h2 : Continuous fun t : ℝ => (x, t) := by fun_prop
      exact hF.comp h2
    have hrepr : ∫ t in (0:ℝ)..1, F x t
        = ∫ t, F x t ∂(volume.restrict (Set.Ioc (0:ℝ) 1)) :=
      intervalIntegral.integral_of_le (by norm_num)
    rw [hrepr]
    refine le_trans (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by linarith)) ?_
    have hmass : ∫⁻ t, (1 : ℝ≥0∞) ∂(volume.restrict (Set.Ioc (0:ℝ) 1)) = 1 := by
      simp [Real.volume_Ioc]
    have ha : AEMeasurable (fun t : ℝ => ‖F x t‖ₑ) (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
      hcont.aemeasurable.eNorm
    simpa using lpTools_rpow_lintegral_mul_le (μ := volume.restrict (Set.Ioc (0:ℝ) 1))
      aemeasurable_const ha hmass hr
  refine le_trans (lintegral_mono_ae (Eventually.of_forall hpt)) (le_of_eq ?_)
  have hmeas : AEMeasurable (Function.uncurry fun x (t : ℝ) => ‖F x t‖ₑ ^ r)
      ((volume.restrict K).prod (volume.restrict (Set.Ioc (0:ℝ) 1))) :=
    (hF.aemeasurable.eNorm).pow_const r
  exact lintegral_lintegral_swap hmeas

/-- **限制积分下的平移换元（不等式形式）**：若 `x ∈ K ⟹ x + s ∈ K'`，则
`∫⁻ x in K, f (x + s) ≤ ∫⁻ y in K', f y`。

证明：`K.indicator (fun x => f (x + s))` 逐点等于
`((· + s) '' K).indicator f (· + s)`，用 `lintegral_add_right_eq_self` 去掉平移，
再用 `lintegral_mono`（由 `(· + s) '' K ⊆ K'`）。 -/
lemma lintegral_restrict_add_right_le {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {K K' : Set (EuclideanSpace ℝ (Fin n))} (hK : MeasurableSet K) (hK' : MeasurableSet K')
    (s : EuclideanSpace ℝ (Fin n))
    (hsub : ∀ x ∈ K, x + s ∈ K') :
    ∫⁻ x in K, f (x + s) ≤ ∫⁻ y in K', f y := by
  rw [← lintegral_indicator hK (fun x => f (x + s)), ← lintegral_indicator hK' f]
  have hfun : K.indicator (fun x => f (x + s))
      = fun y => ((fun z : EuclideanSpace ℝ (Fin n) => z + s) '' K).indicator f (y + s) := by
    funext y
    by_cases hy : y ∈ K
    · have hy' : y + s ∈ (fun z : EuclideanSpace ℝ (Fin n) => z + s) '' K :=
        Set.mem_image_of_mem _ hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
    · have hy' : y + s ∉ (fun z : EuclideanSpace ℝ (Fin n) => z + s) '' K := by
        rintro ⟨z, hz, hzs⟩
        have hzy : z = y := add_right_cancel hzs
        exact hy (by rwa [hzy] at hz)
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  rw [hfun, lintegral_add_right_eq_self]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ (fun z : EuclideanSpace ℝ (Fin n) => z + s) '' K
  · obtain ⟨z, hz, hzy⟩ := hy
    have hmemimg : y ∈ (fun z : EuclideanSpace ℝ (Fin n) => z + s) '' K := ⟨z, hz, hzy⟩
    have hy' : y ∈ K' := by
      rw [← hzy]
      exact hsub z hz
    rw [Set.indicator_of_mem hmemimg, Set.indicator_of_mem hy']
  · rw [Set.indicator_of_notMem hy]
    exact bot_le

/-- **光滑函数的差商等于导数的平均**（微积分基本定理；不需要 ACL，也不需要
`LineIntegral.lean`）：

`D_i^h v(x) = ∫_0^1 ∂_i v (x + t h eᵢ) dt = ∫_0^1 iterDeriv v [i] (x + t • shiftVec i h) dt`。

证明：对 `t ↦ v (x + t • shiftVec i h)` 用链式法则，其导数为
`(fderiv ℝ v (x + t • shiftVec i h)) (shiftVec i h) = h * iterDeriv v [i] (x + t • shiftVec i h)`
（`shiftVec i h = h • eᵢ` 与 `fderiv` 的线性性），再对 `[0,1]` 用
`intervalIntegral.integral_eq_sub_of_hasDerivAt`，最后除以 `h ≠ 0`。
注意等式对**一切** `x` 成立（不是几乎处处）。 -/
theorem diffQuot_eq_intervalIntegral_of_contDiff {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v) {i : Fin n} {h : ℝ} (hh : h ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    diffQuot i h v x = ∫ t in (0:ℝ)..1, iterDeriv v [i] (x + t • shiftVec i h) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => v (x + s • shiftVec i h))
      (h * iterDeriv v [i] (x + t • shiftVec i h)) t := by
    intro t
    have hcurve : HasDerivAt (fun s : ℝ => x + s • shiftVec i h) (shiftVec i h) t := by
      simpa using ((hasDerivAt_id (x := t)).smul_const (shiftVec i h)).const_add x
    have hF : HasFDerivAt v (fderiv ℝ v (x + t • shiftVec i h)) (x + t • shiftVec i h) :=
      (hv.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hcomp := hF.comp_hasDerivAt t hcurve
    have hval : (fderiv ℝ v (x + t • shiftVec i h)) (shiftVec i h)
        = h * iterDeriv v [i] (x + t • shiftVec i h) := by
      rw [shiftVec, map_smul, smul_eq_mul]
      rfl
    rwa [hval] at hcomp
  have hcont : Continuous fun t : ℝ => h * iterDeriv v [i] (x + t • shiftVec i h) :=
    ((contDiff_iterDeriv hv [i]).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).const_mul h
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => v (x + s • shiftVec i h))
    (f' := fun t : ℝ => h * iterDeriv v [i] (x + t • shiftVec i h))
    (fun t _ => hderiv t) (hcont.intervalIntegrable 0 1)
  have hFTC' : ∫ t in (0:ℝ)..1, h * iterDeriv v [i] (x + t • shiftVec i h)
      = v (x + shiftVec i h) - v x := by
    simpa [translate] using hFTC
  rw [diffQuot_def, ← hFTC', intervalIntegral.integral_const_mul,
    mul_div_cancel_left₀ _ hh]

/-! **差商与弱导数**（`theorem:ch05-差商弱导数`）——已移到
`LeanProject/MathNote/PDE/DifferenceQuotientW1p.lean`。

`TODO(moved)`：本定理整体移到 `DifferenceQuotientW1p.lean`（该文件排在
`Compactness.lean` 之后，可同时引用 `Compactness.fk_exists_subseq_tendsto`
与本文的 `integral_diffQuot_mul`），由此解开导入环
`DifferenceQuotient.lean → Extension.lean → Compactness.lean`。

* 原陈述（要求全局 `HasWeakDeriv u g i`）为**假**，且上一轮添加的
  `hout : ∀ x, x ∉ U → u x = 0` 仍不足以补救：反例 `n = 1`、`U = (0,1)`、
  `u = 1_U`、`C = 0`，论证见该文件模块 docstring 第一、二节。
* 修正后的陈述（检验函数限制为 `TestFunction U`）见
  `DifferenceQuotientW1p.memW1p_of_diffQuot_bounded`。
* 早期评估的剩余缺口（`Lᵖ` 弱紧性 / Riesz 表示 `(L^{p'})* ≃ L^p`，Mathlib v4.36 无）
  已被绕开：该定理最终经「磨光 + liminf + 对角线」路线在 `DifferenceQuotientW1p.lean`
  中完整证明，详见该文件 4.4–4.7 节。 -/


/-! ### 为 `diffQuot_tendsto_weakDeriv` 准备的辅助引理

以下引理均已完整证明，直接服务于 `diffQuot_tendsto_weakDeriv`：

* `diffQuot_avg_lintegral_le_ae`：**可测版 Jensen + Tonelli**（`avg_lintegral_le`
  的截面可测推广，供只可测的被积函数使用）；
* `diffQuot_abs_add_rpow_le`、`diffQuot_eNorm_add_rpow_le`：`|a+b|^r ≤ 2^r(|a|^r+|b|^r)`；
* `diffQuot_smooth_step`：**光滑情形的单步估计**
  `∫⁻_K ‖D^h v - g‖^r ≤ 2^r (∫⁻_{K₂}‖∂_i v - g‖^r + ∫⁻_{(0,1]}∫⁻_K ‖g(·+theᵢ) - g‖^r)`，
  由 `diffQuot_eq_intervalIntegral_of_contDiff`、`|a+b|^r ≤ 2^r(…)`、
  `diffQuot_avg_lintegral_le_ae`（Jensen + Tonelli）与
  `lintegral_restrict_add_right_le`（平移换元）得到；
* `diffQuot_mollify_congr_of_eq_on_ball`、`diffQuot_mollify_ae_tendsto`：
  磨光的局部相容性与几乎处处收敛（本文件不能导入 `SobolevInequality`，故独立给出）；
* `diffQuot_ae_shift`、`diffQuot_ae_translate`：`∀ᵐ` 命题与 a.e. 等式的平移搬运
  （`QuasiMeasurePreserving` 的实例展开在 `EuclideanSpace` 上开销很大，
  故单独成引理并给足 heartbeats）。 -/

section DiffQuotHelpers
open scoped Convolution


/-- **可测版本的 Jensen + Tonelli**：`‖∫_0^1 F x t dt‖^r` 在 `K` 上的 `L^r` 积分被
`F` 的 `L^r` 二重积分控制。

与 `avg_lintegral_le` 相同，但把 `(x,t) ↦ F x t` 的**连续性**换成（逐点）截面可测与
联合可测，供只具可测性的被积函数使用（如 `(x,t) ↦ (Γ - g)(x + t • h)`，
其中 `g` 只局部可积/可测）。 -/
lemma diffQuot_avg_lintegral_le_ae {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ} (hr : 1 ≤ r)
    (hsec : ∀ x, AEMeasurable (fun t : ℝ => ‖F x t‖ₑ) (volume.restrict (Set.Ioc (0:ℝ) 1)))
    (hjoint : AEMeasurable
      (Function.uncurry fun (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) => ‖F x t‖ₑ ^ r)
      ((volume.restrict K).prod (volume.restrict (Set.Ioc (0:ℝ) 1)))) :
    ∫⁻ x in K, ‖∫ t in (0:ℝ)..1, F x t‖ₑ ^ r
      ≤ ∫⁻ t in Set.Ioc (0:ℝ) 1, ∫⁻ x in K, ‖F x t‖ₑ ^ r := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖∫ t in (0:ℝ)..1, F x t‖ₑ ^ r
        ≤ ∫⁻ t in Set.Ioc (0:ℝ) 1, ‖F x t‖ₑ ^ r := by
    intro x
    have hrepr : ∫ t in (0:ℝ)..1, F x t
        = ∫ t, F x t ∂(volume.restrict (Set.Ioc (0:ℝ) 1)) :=
      intervalIntegral.integral_of_le (by norm_num)
    rw [hrepr]
    refine le_trans (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by linarith)) ?_
    have hmass : ∫⁻ t, (1 : ℝ≥0∞) ∂(volume.restrict (Set.Ioc (0:ℝ) 1)) = 1 := by
      simp [Real.volume_Ioc]
    simpa using lpTools_rpow_lintegral_mul_le (μ := volume.restrict (Set.Ioc (0:ℝ) 1))
      aemeasurable_const (hsec x) hmass hr
  refine le_trans (lintegral_mono_ae (Eventually.of_forall hpt)) (le_of_eq ?_)
  exact lintegral_lintegral_swap hjoint

/-- `|a + b|^r ≤ 2^r (|a|^r + |b|^r)`（`r ≥ 1`）。 -/
lemma diffQuot_abs_add_rpow_le {a b : ℝ} {r : ℝ} (hr : 1 ≤ r) :
    |a + b| ^ r ≤ 2 ^ r * (|a| ^ r + |b| ^ r) := by
  have hr0 : (0:ℝ) < r := lt_of_lt_of_le zero_lt_one hr
  have hab : |a + b| ≤ |a| + |b| := abs_add_le a b
  have h0 : (0:ℝ) ≤ |a| + |b| := by positivity
  have hmax0 : (0:ℝ) ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  have hstep : |a| + |b| ≤ 2 * max |a| |b| := by
    have h3 := le_max_left |a| |b|
    have h4 := le_max_right |a| |b|
    linarith
  have h4 : (max |a| |b|) ^ r ≤ |a| ^ r + |b| ^ r := by
    rcases le_total |a| |b| with hle | hle
    · rw [max_eq_right hle]
      have : (0:ℝ) ≤ |a| ^ r := Real.rpow_nonneg (abs_nonneg a) _
      linarith
    · rw [max_eq_left hle]
      have : (0:ℝ) ≤ |b| ^ r := Real.rpow_nonneg (abs_nonneg b) _
      linarith
  have h2r : (0:ℝ) ≤ 2 ^ r := Real.rpow_nonneg (by norm_num) _
  calc |a + b| ^ r ≤ (|a| + |b|) ^ r := Real.rpow_le_rpow (abs_nonneg _) hab hr0.le
    _ ≤ (2 * max |a| |b|) ^ r := Real.rpow_le_rpow h0 hstep hr0.le
    _ = 2 ^ r * (max |a| |b|) ^ r := Real.mul_rpow (by norm_num) hmax0
    _ ≤ 2 ^ r * (|a| ^ r + |b| ^ r) :=
        mul_le_mul_of_nonneg_left h4 h2r

/-- `‖a + b‖ₑ^r ≤ ofReal (2^r) * (‖a‖ₑ^r + ‖b‖ₑ^r)`（`r ≥ 1`）。 -/
lemma diffQuot_eNorm_add_rpow_le {a b : ℝ} {r : ℝ} (hr : 1 ≤ r) :
    ‖a + b‖ₑ ^ r ≤ ENNReal.ofReal (2 ^ r) * (‖a‖ₑ ^ r + ‖b‖ₑ ^ r) := by
  have hr0 : (0:ℝ) < r := lt_of_lt_of_le zero_lt_one hr
  have h2r : (0:ℝ) ≤ 2 ^ r := Real.rpow_nonneg (by norm_num) _
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le,
    ← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
    ← ENNReal.ofReal_mul h2r]
  exact ENNReal.ofReal_le_ofReal (diffQuot_abs_add_rpow_le hr)




/-- **磨光的局部相容性**（本文件不导入 `SobolevInequality`，故独立给出）：
若 `g` 与 `g'` 在 `B(x, 2ε)` 上相等，则 `g^ε(x) = g'^ε(x)`。 -/
lemma diffQuot_mollify_congr_of_eq_on_ball {g G : EuclideanSpace ℝ (Fin n) → ℝ}
    {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin n)}
    (h : ∀ y, ‖x - y‖ < 2 * ε → g y = G y) :
    mollify (n := n) ε hε g x = mollify (n := n) ε hε G x := by
  simp only [mollify]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : ‖x - y‖ < 2 * ε
  · show molKernel (n := n) ε hε (x - y) * g y = molKernel (n := n) ε hε (x - y) * G y
    rw [h y hy]
  · show molKernel (n := n) ε hε (x - y) * g y = molKernel (n := n) ε hε (x - y) * G y
    rw [molKernel_eq_zero_of_le_dist ε hε (le_of_not_gt hy), zero_mul, zero_mul]

set_option maxHeartbeats 2000000 in
/-- **磨光几乎处处收敛**（Lebesgue 微分定理的 `mollify` 形式）。

与 `SobolevInequality.mollify_ae_tendsto` 相同，但本文件不能导入 `SobolevInequality`
（会形成循环导入），故在此独立给出。 -/
lemma diffQuot_mollify_ae_tendsto {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LocallyIntegrable u volume) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k)
    (hε0 : Tendsto ε atTop (nhds 0)) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      Tendsto (fun k : ℕ => mollify (n := n) (ε k) (hε k) u x) atTop (nhds (u x)) := by
  have hφ : Tendsto (fun k => (molBump (n := n) (ε k) (hε k)).rOut) atTop (nhds 0) := by
    have h2 : (fun k => (molBump (n := n) (ε k) (hε k)).rOut) = fun k => 2 * ε k := by
      funext k
      rw [molBump_rOut]
    rw [h2]
    simpa using hε0.const_mul (2 : ℝ)
  have h'φ : ∀ᶠ k in atTop,
      (molBump (n := n) (ε k) (hε k)).rOut ≤ 2 * (molBump (n := n) (ε k) (hε k)).rIn := by
    filter_upwards with k
    rw [molBump_rOut, molBump_rIn]
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (φ := fun k => molBump (n := n) (ε k) (hε k)) (l := atTop) (K := 2) hφ h'φ hu
  filter_upwards [h] with x hx
  have heq : (fun k : ℕ => ((molBump (n := n) (ε k) (hε k)).normed volume ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x)
      = fun k : ℕ => mollify (n := n) (ε k) (hε k) u x := by
    funext k
    have hker : molKernel (n := n) (ε k) (hε k) = (molBump (n := n) (ε k) (hε k)).normed volume := by
      funext y
      simp only [molKernel, molNorm, ContDiffBump.normed, div_eq_mul_inv]
    rw [mollify_eq_convolution, hker]
  rwa [heq] at hx

set_option maxHeartbeats 8000000 in
/-- **几乎处处性质的平移搬运**：`∀ᵐ x, P x ⟹ ∀ᵐ x, P (x + s)`。

（`QuasiMeasurePreserving` 的实例展开在 `EuclideanSpace` 上开销很大，
故单独成引理并给足 heartbeats。） -/
lemma diffQuot_ae_shift {P : EuclideanSpace ℝ (Fin n) → Prop}
    (h : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), P x)
    (s : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), P (x + s) := by
  have hmp : MeasureTheory.QuasiMeasurePreserving
      (fun x : EuclideanSpace ℝ (Fin n) => x + s) volume volume :=
    (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) s).quasiMeasurePreserving
  exact hmp.ae h

set_option maxHeartbeats 8000000 in
/-- **几乎处处等式的平移搬运**：`u =ᵐ u' ⟹ u(· + s) =ᵐ u'(· + s)`。 -/
lemma diffQuot_ae_translate {u u' : EuclideanSpace ℝ (Fin n) → ℝ} (h : u =ᵐ[volume] u')
    (s : EuclideanSpace ℝ (Fin n)) :
    (fun x => u (x + s)) =ᵐ[volume] (fun x => u' (x + s)) := by
  have hmp : MeasureTheory.QuasiMeasurePreserving
      (fun x : EuclideanSpace ℝ (Fin n) => x + s) volume volume :=
    (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) s).quasiMeasurePreserving
  exact hmp.ae_eq_comp h

/-- **光滑情形的单步估计**。 -/
lemma diffQuot_smooth_step {r : ℝ} (hr : 1 ≤ r) {i : Fin n}
    {v Γ g : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v)
    (hΓ : iterDeriv v [i] = Γ) (hgmeas : Measurable g)
    {K K₂ : Set (EuclideanSpace ℝ (Fin n))} (hK : MeasurableSet K) (hK₂ : MeasurableSet K₂)
    {h : ℝ} (hh : h ≠ 0)
    (hsub : ∀ x ∈ K, ∀ t ∈ Set.Ioc (0:ℝ) 1, x + t • shiftVec i h ∈ K₂) :
    ∫⁻ x in K, ‖diffQuot i h v x - g x‖ₑ ^ r
      ≤ ENNReal.ofReal (2 ^ r) * ((∫⁻ y in K₂, ‖Γ y - g y‖ₑ ^ r)
          + ∫⁻ t in Set.Ioc (0:ℝ) 1, ∫⁻ x in K, ‖g (x + t • shiftVec i h) - g x‖ₑ ^ r) := by
  classical
  have hr0 : (0:ℝ) < r := lt_of_lt_of_le zero_lt_one hr
  have hΓcont : Continuous Γ := by
    rw [← hΓ]
    exact (contDiff_iterDeriv hv [i]).continuous
  -- 记号
  set Cst : ℝ≥0∞ := ∫⁻ y in K₂, ‖Γ y - g y‖ₑ ^ r with hCstdef
  set Bf : ℝ → ℝ≥0∞ :=
    fun t => ∫⁻ x in K, ‖g (x + t • shiftVec i h) - g x‖ₑ ^ r with hBfdef
  set G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t => Γ (x + t • shiftVec i h) - g x with hGdef
  -- 逐点恒等式
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n), diffQuot i h v x - g x = ∫ t in (0:ℝ)..1, G x t := by
    intro x
    rw [diffQuot_eq_intervalIntegral_of_contDiff hv hh x]
    simp only [hΓ, hGdef]
    have hcont : Continuous fun t : ℝ => Γ (x + t • shiftVec i h) :=
      hΓcont.comp (by fun_prop)
    have hsubst : ∫ t in (0:ℝ)..1, (Γ (x + t • shiftVec i h) - g x)
        = (∫ t in (0:ℝ)..1, Γ (x + t • shiftVec i h)) - g x := by
      rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1) intervalIntegrable_const,
        intervalIntegral.integral_const]
      norm_num
    rw [hsubst]
  -- Jensen + Tonelli
  have hG_meas : ∀ x : EuclideanSpace ℝ (Fin n),
      AEMeasurable (fun t : ℝ => ‖G x t‖ₑ) (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
    intro x
    exact ((hΓcont.comp (by fun_prop)).sub continuous_const).aemeasurable.eNorm
  have hG_joint : AEMeasurable
      (Function.uncurry fun (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) => ‖G x t‖ₑ ^ r)
      ((volume.restrict K).prod (volume.restrict (Set.Ioc (0:ℝ) 1))) := by
    have hc : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.1 + p.2 • shiftVec i h := by
      fun_prop
    have hmeas1 : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        Γ (p.1 + p.2 • shiftVec i h) - g p.1 :=
      (hΓcont.measurable.comp hc.measurable).sub (hgmeas.comp measurable_fst)
    exact ((hmeas1.aemeasurable).eNorm).pow_const r
  have hstep1 : ∫⁻ x in K, ‖∫ t in (0:ℝ)..1, G x t‖ₑ ^ r
      ≤ ∫⁻ t in Set.Ioc (0:ℝ) 1, ∫⁻ x in K, ‖G x t‖ₑ ^ r :=
    diffQuot_avg_lintegral_le_ae hr hG_meas hG_joint
  -- 逐 `t` 的拆分
  have hB : ∀ t ∈ Set.Ioc (0:ℝ) 1,
      ∫⁻ x in K, ‖G x t‖ₑ ^ r ≤ ENNReal.ofReal (2 ^ r) * (Cst + Bf t) := by
    intro t ht
    have hsh : Continuous fun x : EuclideanSpace ℝ (Fin n) => x + t • shiftVec i h := by fun_prop
    have hmeasA : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) =>
        ‖(Γ - g) (x + t • shiftVec i h)‖ₑ ^ r) (volume.restrict K) := by
      have h1 : Measurable fun x : EuclideanSpace ℝ (Fin n) => (Γ - g) (x + t • shiftVec i h) :=
        (hΓcont.measurable.sub hgmeas).comp hsh.measurable
      exact (h1.aemeasurable.eNorm).pow_const r
    have hpt2 : ∀ x : EuclideanSpace ℝ (Fin n),
        ‖G x t‖ₑ ^ r ≤ ENNReal.ofReal (2 ^ r) *
          (‖(Γ - g) (x + t • shiftVec i h)‖ₑ ^ r + ‖g (x + t • shiftVec i h) - g x‖ₑ ^ r) := by
      intro x
      have heq : G x t = (Γ - g) (x + t • shiftVec i h) + (g (x + t • shiftVec i h) - g x) := by
        simp only [hGdef, Pi.sub_apply]
        ring
      rw [heq]
      exact diffQuot_eNorm_add_rpow_le hr
    have hA_le : (∫⁻ x in K, ‖(Γ - g) (x + t • shiftVec i h)‖ₑ ^ r) ≤ Cst := by
      have h1 := lintegral_restrict_add_right_le (f := fun y => ‖(Γ - g) y‖ₑ ^ r) hK hK₂
        (t • shiftVec i h) (fun x hx => hsub x hx t ht)
      rw [hCstdef]
      simpa using h1
    have hB_eq : (∫⁻ x in K, ‖g (x + t • shiftVec i h) - g x‖ₑ ^ r) = Bf t := by
      rw [hBfdef]
    calc ∫⁻ x in K, ‖G x t‖ₑ ^ r
        ≤ ∫⁻ x in K, ENNReal.ofReal (2 ^ r) *
            (‖(Γ - g) (x + t • shiftVec i h)‖ₑ ^ r
              + ‖g (x + t • shiftVec i h) - g x‖ₑ ^ r) := lintegral_mono hpt2
      _ = ENNReal.ofReal (2 ^ r) * (∫⁻ x in K,
            (‖(Γ - g) (x + t • shiftVec i h)‖ₑ ^ r
              + ‖g (x + t • shiftVec i h) - g x‖ₑ ^ r)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (2 ^ r) * ((∫⁻ x in K, ‖(Γ - g) (x + t • shiftVec i h)‖ₑ ^ r)
            + (∫⁻ x in K, ‖g (x + t • shiftVec i h) - g x‖ₑ ^ r)) := by
          rw [lintegral_add_left' (g := fun x : EuclideanSpace ℝ (Fin n) =>
            ‖g (x + t • shiftVec i h) - g x‖ₑ ^ r) hmeasA]
      _ = ENNReal.ofReal (2 ^ r) * ((∫⁻ x in K, ‖(Γ - g) (x + t • shiftVec i h)‖ₑ ^ r) + Bf t) := by
          rw [hB_eq]
      _ ≤ ENNReal.ofReal (2 ^ r) * (Cst + Bf t) := by
          exact mul_le_mul_of_nonneg_left (add_le_add hA_le le_rfl) zero_le
  -- 对 `t` 积分
  have hmass : (volume.restrict (Set.Ioc (0:ℝ) 1)) Set.univ = 1 := by
    simp [Real.volume_Ioc]
  have hCst_int : (∫⁻ t in Set.Ioc (0:ℝ) 1, Cst) = Cst := by
    rw [lintegral_const, hmass, mul_one]
  have hfin : (∫⁻ t in Set.Ioc (0:ℝ) 1, (Cst + Bf t)) = Cst + (∫⁻ t in Set.Ioc (0:ℝ) 1, Bf t) := by
    rw [lintegral_add_left' (f := fun _ : ℝ => Cst) (g := Bf) aemeasurable_const, hCst_int]
  calc ∫⁻ x in K, ‖diffQuot i h v x - g x‖ₑ ^ r
      = ∫⁻ x in K, ‖∫ t in (0:ℝ)..1, G x t‖ₑ ^ r := by
        refine lintegral_congr fun x => ?_
        rw [hpt x]
    _ ≤ ∫⁻ t in Set.Ioc (0:ℝ) 1, ∫⁻ x in K, ‖G x t‖ₑ ^ r := hstep1
    _ ≤ ∫⁻ t in Set.Ioc (0:ℝ) 1, ENNReal.ofReal (2 ^ r) * (Cst + Bf t) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hB t ht
    _ = ENNReal.ofReal (2 ^ r) * (∫⁻ t in Set.Ioc (0:ℝ) 1, (Cst + Bf t)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 ^ r) * (Cst + (∫⁻ t in Set.Ioc (0:ℝ) 1, Bf t)) := by rw [hfin]

end DiffQuotHelpers

set_option maxHeartbeats 1600000 in
/-- `eLpNorm` 的 `r` 次幂等于 `∫⁻ ‖·‖^r`（`r = p.toReal`）。

这是 `Compactness.fk_rpow_eLpNorm_eq_lintegral` 的本地副本（但对任意测度 `μ` 陈述）：
`DifferenceQuotient.lean` 不能导入 `Compactness.lean`（后者经 `Extension.lean`
反向依赖本文件），故独立给出。 -/
lemma diffQuot_rpow_eLpNorm_eq_lintegral {μ : Measure (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ⊤) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : AEStronglyMeasurable g μ) :
    (eLpNorm g p μ) ^ p.toReal = ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg]
  rw [show (1 : ℝ) / p.toReal = p.toReal⁻¹ by ring]
  exact ENNReal.rpow_inv_rpow hr.ne' _

set_option maxHeartbeats 1600000 in
/-- **平移连续性的 `∫⁻` 形式**：`∫⁻ x, ‖f (x + s) - f x‖^r → 0`（`s → 0`）。

这是 `Compactness.fk_tendsto_lintegral_sub_translation` 的本地副本（原因同上）：
由 `lpTools_tendsto_eLpNorm_sub_translation`（`eLpNorm` 形式）经
`diffQuot_rpow_eLpNorm_eq_lintegral` 换算得到。 -/
lemma diffQuot_tendsto_lintegral_sub_translation {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f p volume) :
    Tendsto (fun s : EuclideanSpace ℝ (Fin n) =>
        ∫⁻ x, ‖f (x + s) - f x‖ₑ ^ p.toReal ∂(volume : Measure (EuclideanSpace ℝ (Fin n))))
      (nhds 0) (nhds 0) := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hr : 1 ≤ p.toReal := by
    have h := ENNReal.toReal_mono hptop hp1
    simpa using h
  have hr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hr
  set A : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun s => eLpNorm (fun x => f (x + s) - f x) p volume with hA
  have hbase : Tendsto A (nhds 0) (nhds 0) := by
    have h1 : Tendsto (fun t : EuclideanSpace ℝ (Fin n) =>
        eLpNorm (fun x => f (x - t) - f x) p volume) (nhds 0) (nhds 0) :=
      lpTools_tendsto_eLpNorm_sub_translation hp1 hptop hf
    have h2 : Tendsto (fun s : EuclideanSpace ℝ (Fin n) => -s) (nhds 0) (nhds 0) := by
      simpa using (continuous_neg (G := EuclideanSpace ℝ (Fin n))).tendsto (0 : _)
    have h3 := h1.comp h2
    refine h3.congr' ?_
    filter_upwards with s
    simp only [Function.comp_apply, hA, sub_neg_eq_add]
  have hpt : ∀ s : EuclideanSpace ℝ (Fin n),
      ∫⁻ x, ‖f (x + s) - f x‖ₑ ^ p.toReal ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))
        = A s ^ p.toReal := by
    intro s
    have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => f (x + s) - f x) volume := by
      have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) => x + s) volume volume :=
        measurePreserving_add_right volume s
      exact (hf.aestronglyMeasurable.comp_measurePreserving hmp).sub hf.aestronglyMeasurable
    exact (diffQuot_rpow_eLpNorm_eq_lintegral hp0 hptop hmeas).symm
  simp only [hpt]
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  by_cases hatop : a = ⊤
  · exact Eventually.of_forall fun s => by simp [hatop]
  · have ha0 : a ≠ 0 := ha.ne'
    have hbase_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 hatop
    set c : ℝ≥0∞ := ENNReal.ofReal ((a.toReal) ^ (p.toReal)⁻¹) with hc
    have hxx : ((a.toReal) ^ (p.toReal)⁻¹) ^ p.toReal = a.toReal := by
      rw [← Real.rpow_mul (le_of_lt hbase_pos), inv_mul_cancel₀ hr0.ne', Real.rpow_one]
    have hstep : ENNReal.ofReal (a.toReal ^ (p.toReal)⁻¹) ^ p.toReal
        = ENNReal.ofReal ((a.toReal ^ (p.toReal)⁻¹) ^ p.toReal) :=
      ENNReal.ofReal_rpow_of_nonneg (x := a.toReal ^ (p.toReal)⁻¹) (p := p.toReal)
        (Real.rpow_nonneg (le_of_lt hbase_pos) _) hr0.le
    have hcval : c ^ p.toReal = a := by
      rw [hc, hstep, hxx, ENNReal.ofReal_toReal hatop]
    have hcpos : (0 : ℝ≥0∞) < c := by
      rw [hc]
      exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hbase_pos _)
    filter_upwards [hbase.eventually (Iio_mem_nhds hcpos)] with s hs
    exact le_trans (ENNReal.rpow_le_rpow (le_of_lt hs) hr0.le) (le_of_eq hcval)

section DiffQuotMain

open scoped Pointwise

set_option maxHeartbeats 1600000 in
/-- **弱导数由差商逼近**：`D_i^h u → D_i u` 于 `L^p`（`1 ≤ p < ∞`）。

这是 `theorem:ch05-差商弱导数` 的反方向。

## 证明（已完成）

`TODO(statement fixed)`：已把假设加强为 `hp1 : 1 ≤ p`。理由：
三角不等式与 Jensen（`avg_lintegral_le`）都要求 `r = p.toReal ≥ 1`；
`p = 0` 时结论平凡（`eLpNorm _ 0 = 0`），而 `0 < p < 1` 需改用次可加不等式
`(a+b)^p ≤ a^p + b^p`，本库的 `lpTools_mollify_tendsto_Lp`、`avg_lintegral_le`、
`exists_testFunction_approx_of_hasCompactSupport` 等件都带 `1 ≤ p`，
故按 Evans 原文（`1 ≤ p ≤ ∞`）把假设写明。

固定紧集 `K ⊆ U`，记 `r = p.toReal`（故 `1 ≤ r < ∞`）。

1. **归约到可测代表元**。`HasWeakDeriv u g i` 只给 `LocallyIntegrable`，故取
   `u' = (hg.1.aestronglyMeasurable).mk u`、`g' = (hg.2.1.aestronglyMeasurable).mk g`
   （二者 `Measurable`，且 `u =ᵐ u'`、`g =ᵐ g'`），由 `HasWeakDeriv.congr` 得
   `HasWeakDeriv u' g' i`。又 `D^h u - g = D^h u' - g'` 于 a.e. 成立
   （`diffQuot_ae_translate` 搬运平移项的 a.e. 等式），故 `eLpNorm` 不变
   （`eLpNorm_congr_ae`），可把 `u, g` 换成 `u', g'`。
2. **几何准备**。由 `exists_dist_pos_of_isCompact_subset_open` 取 `d > 0` 使
   `x ∈ K, y ∉ U ⟹ d ≤ dist x y`。令 `K₂ = K + closedBall 0 (d/4)`，则 `K₂` 紧、可测，
   且 `y ∈ K₂, ‖z‖ < d/4 ⟹ y + z ∈ U`；又 `x ∈ K, ‖z‖ ≤ d/4 ⟹ x + z ∈ K₂`。
3. **光滑情形的单步估计**（`diffQuot_smooth_step`，本文件已证）。对 `δ > 0` 令
   `u^δ = mollify δ u'`、`Γ^δ = iterDeriv u^δ [i]`，则 `Γ^δ = mollify δ g'`
   （`approx_iterDeriv_mollify_single`），且
   `D^h u^δ x = ∫_0^1 Γ^δ (x + t h eᵢ) dt` 对**一切** `x` 成立
   （`diffQuot_eq_intervalIntegral_of_contDiff`）。再由 `|a+b|^r ≤ 2^r(|a|^r + |b|^r)`、
   Jensen + Tonelli（`diffQuot_avg_lintegral_le_ae`）与平移换元
   （`lintegral_restrict_add_right_le`）得
   `∫⁻_K ‖D^h u^δ - g'‖^r ≤ 2^r (∫⁻_{K₂}‖Γ^δ - g'‖^r
     + ∫⁻_{t∈(0,1]}∫⁻_K ‖g'(· + t h eᵢ) - g'‖^r)`。
4. **磨光项趋于零**。令 `ĝ = U.indicator g' ∈ L^p(volume)`。当 `2δ ≤ d/4` 时在 `K₂` 上
   `mollify δ g' = mollify δ ĝ`（`diffQuot_mollify_congr_of_eq_on_ball`）；对
   `δ_k = 1/(k+1)` 有 `‖mollify δ_k ĝ - ĝ‖_{L^p(volume)} → 0`（`mollify_tendsto_Lp'`），
   故 `∫⁻_{K₂}‖Γ^{δ_k} - g'‖^r → 0`。
5. **Fatou**。`mollify δ_k u' → u'` a.e.（`diffQuot_mollify_ae_tendsto`），且由
   `diffQuot_ae_shift` 同时有 `mollify δ_k u'(· + h eᵢ) → u'(· + h eᵢ)` a.e.，
   故 `D^h u^{δ_k} → D^h u'` a.e.。`lintegral_liminf_le'` 给出
   `∫⁻_K ‖D^h u' - g'‖^r ≤ liminf_k ∫⁻_K ‖D^h u^{δ_k} - g'‖^r
     ≤ 2^r ∫⁻_{t∈(0,1]}∫⁻_K ‖g'(· + t h eᵢ) - g'‖^r`。
6. **平移项趋于零**。由 `diffQuot_tendsto_lintegral_sub_translation`（`L^p` 中平移连续性）
   取 `δ_t > 0` 使 `‖z‖ < δ_t ⟹ ∫⁻ ‖ĝ(· + z) - ĝ‖^r ≤ η`。对 `|h| < min δ_t (d/4)`
   与 `t ∈ (0,1]` 有 `‖t h eᵢ‖ ≤ |h| < δ_t`，且 `x ∈ K ⟹ x + t h eᵢ ∈ U`，
   于是 `∫⁻_K ‖g'(· + t h eᵢ) - g'‖^r ≤ ∫⁻ ‖ĝ(· + t h eᵢ) - ĝ‖^r ≤ η`，
   再对 `t` 积分得 `∫⁻_{t∈(0,1]}∫⁻_K ‖g'(· + t h eᵢ) - g'‖^r ≤ η`。
7. **收尾**。由 `(eLpNorm F p μ)^r = ∫⁻ ‖F‖^r ∂μ`
   （`diffQuot_rpow_eLpNorm_eq_lintegral`）与 `x ↦ x^r`（`r > 0`）的严格单调性
   （`ENNReal.rpow_le_rpow_iff`），把 `∫⁻_K ‖·‖^r ≤ a^r` 换成 `eLpNorm _ p _ ≤ a`；
   最后按 `ENNReal.tendsto_nhds_zero` 对每个 `a ≠ 0` 给出最终成立的邻域。

注：`Compactness.lean` 中与本文件同名的两条 `fk_*` 件不能直接引用——该文件经
`Extension.lean` **反向依赖**本文件——故以 `diffQuot_` 前缀在本文件内独立给出。
-/
theorem diffQuot_tendsto_weakDeriv {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hg : HasWeakDeriv u g i) (hgL : MemLp g p (volume.restrict U)) (K : Set _)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    Filter.Tendsto (fun h : ℝ =>
        eLpNorm (fun x => diffQuot i h u x - g x) p (volume.restrict K))
      (nhdsWithin (0 : ℝ) {h : ℝ | h ≠ 0} ⊓ Filter.principal {h : ℝ | |h| < 1})
      (nhds 0) := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hr1 : 1 ≤ p.toReal := by
    have h := ENNReal.toReal_mono hp hp1
    simpa using h
  have hr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hr1
  -- ---------- 可测代表元 ----------
  set u' : EuclideanSpace ℝ (Fin n) → ℝ := hg.1.aestronglyMeasurable.mk u with hu'def
  set g' : EuclideanSpace ℝ (Fin n) → ℝ := hg.2.1.aestronglyMeasurable.mk g with hg'def
  have hu'meas : Measurable u' := hg.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg'meas : Measurable g' := hg.2.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hueq : u =ᵐ[volume] u' := hg.1.aestronglyMeasurable.ae_eq_mk
  have hgeq : g =ᵐ[volume] g' := hg.2.1.aestronglyMeasurable.ae_eq_mk
  have hg' : HasWeakDeriv u' g' i := hg.congr hueq hgeq
  have hg'L : MemLp g' p (volume.restrict U) :=
    (memLp_congr_ae (hgeq.filter_mono (ae_mono Measure.restrict_le_self))).mp hgL
  -- ---------- 目标替换 ----------
  have hgoal : (fun h : ℝ => eLpNorm (fun x => diffQuot i h u x - g x) p (volume.restrict K))
      = fun h : ℝ => eLpNorm (fun x => diffQuot i h u' x - g' x) p (volume.restrict K) := by
    funext h
    apply eLpNorm_congr_ae
    have h1 : (fun x : EuclideanSpace ℝ (Fin n) => u (x + shiftVec i h))
        =ᵐ[volume] (fun x => u' (x + shiftVec i h)) :=
      diffQuot_ae_translate hueq (shiftVec i h)
    have h2 : (fun x : EuclideanSpace ℝ (Fin n) => diffQuot i h u x)
        =ᵐ[volume] (fun x => diffQuot i h u' x) := by
      filter_upwards [hueq, h1] with x hx hx1
      simp only [diffQuot, translate]
      rw [hx, hx1]
    filter_upwards [h2.filter_mono (ae_mono Measure.restrict_le_self),
      hgeq.filter_mono (ae_mono Measure.restrict_le_self)] with x hx hxg
    rw [hx, hxg]
  rw [hgoal]
  -- ---------- 距离与 `K₂` ----------
  obtain ⟨d, hdpos, hdU⟩ := exists_dist_pos_of_isCompact_subset_open hUo hK hKU
  set K₂ : Set (EuclideanSpace ℝ (Fin n)) :=
    (K + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (d/4) : Set _) with hK₂def
  have hK₂c : IsCompact K₂ := hK.add (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (d/4))
  have hK₂meas : MeasurableSet K₂ := hK₂c.measurableSet
  have hK₂U : ∀ y ∈ K₂, ∀ z, ‖z‖ < d/4 → y + z ∈ U := by
    intro y hy z hz
    obtain ⟨x, hx, w, hw, rfl⟩ := Set.mem_add.mp hy
    have hw' : ‖w‖ ≤ d / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    by_contra hcon
    have h1 := hdU x hx (x + w + z) hcon
    rw [dist_eq_norm, show x - (x + w + z) = -(w + z) by abel, norm_neg] at h1
    have h3 : ‖w + z‖ ≤ ‖w‖ + ‖z‖ := norm_add_le _ _
    linarith
  have hsubK : ∀ x ∈ K, ∀ z, ‖z‖ ≤ d/4 → x + z ∈ K₂ := by
    intro x hx z hz
    refine Set.mem_add.mpr ⟨x, hx, z, ?_, rfl⟩
    rwa [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  -- ---------- 主估计：`Ψ h ≤ 2^r · D h` ----------
  have hmain : ∀ h : ℝ, h ≠ 0 → |h| < d/4 →
      (∫⁻ x in K, ‖diffQuot i h u' x - g' x‖ₑ ^ p.toReal)
        ≤ ENNReal.ofReal (2 ^ p.toReal) * (∫⁻ t in Set.Ioc (0:ℝ) 1,
            ∫⁻ x in K, ‖g' (x + t • shiftVec i h) - g' x‖ₑ ^ p.toReal) := by
    intro h hh hhd
    set δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hδdef
    have hδpos : ∀ k, 0 < δ k := by
      intro k
      rw [hδdef]
      positivity
    have hδ0 : Tendsto δ atTop (nhds 0) := by
      rw [hδdef]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    -- 每一项的估计
    have hstep : ∀ k, (∫⁻ x in K,
          ‖diffQuot i h (mollify (n := n) (δ k) (hδpos k) u') x - g' x‖ₑ ^ p.toReal)
        ≤ ENNReal.ofReal (2 ^ p.toReal)
          * ((∫⁻ y in K₂, ‖mollify (n := n) (δ k) (hδpos k) g' y - g' y‖ₑ ^ p.toReal)
            + (∫⁻ t in Set.Ioc (0:ℝ) 1,
                ∫⁻ x in K, ‖g' (x + t • shiftVec i h) - g' x‖ₑ ^ p.toReal)) := by
      intro k
      have hiter : iterDeriv (mollify (n := n) (δ k) (hδpos k) u') [i]
          = mollify (n := n) (δ k) (hδpos k) g' :=
        approx_iterDeriv_mollify_single hg' (δ k) (hδpos k)
      have hsub : ∀ x ∈ K, ∀ t ∈ Set.Ioc (0:ℝ) 1, x + t • shiftVec i h ∈ K₂ := by
        intro x hx t ht
        have ht1 : |t| ≤ 1 := by
          rw [abs_of_pos ht.1]
          linarith [ht.2]
        refine hsubK x hx _ ?_
        rw [norm_smul, shiftVec_norm]
        calc |t| * |h| ≤ 1 * (d/4) := by
              refine mul_le_mul ht1 (le_of_lt hhd) (abs_nonneg _) ?_
              norm_num
          _ = d/4 := one_mul _
      exact diffQuot_smooth_step hr1 (mollify_contDiff hg'.1 _ _) hiter hg'meas
        hK.measurableSet hK₂meas hh hsub
    -- Fatou
    have hlim : ∀ᵐ x ∂(volume.restrict K),
        ‖diffQuot i h u' x - g' x‖ₑ ^ p.toReal =
          liminf (fun k => ‖diffQuot i h (mollify (n := n) (δ k) (hδpos k) u') x - g' x‖ₑ ^ p.toReal)
            atTop := by
      have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
          Tendsto (fun k => mollify (n := n) (δ k) (hδpos k) u' x) atTop (nhds (u' x)) :=
        diffQuot_mollify_ae_tendsto hg'.1 hδpos hδ0
      have hshift : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
          Tendsto (fun k => mollify (n := n) (δ k) (hδpos k) u' (x + shiftVec i h))
            atTop (nhds (u' (x + shiftVec i h))) :=
        diffQuot_ae_shift hae (shiftVec i h)
      have hcomb : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
          Tendsto (fun k => diffQuot i h (mollify (n := n) (δ k) (hδpos k) u') x)
            atTop (nhds (diffQuot i h u' x)) := by
        filter_upwards [hae, hshift] with x hx hx1
        have h2 : Tendsto (fun k => (mollify (n := n) (δ k) (hδpos k) u' (x + shiftVec i h)
            - mollify (n := n) (δ k) (hδpos k) u' x)) atTop
            (nhds (u' (x + shiftVec i h) - u' x)) := hx1.sub hx
        simpa only [diffQuot, translate] using h2.div_const h
      filter_upwards [hcomb.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
      have h3 : Tendsto (fun k => ‖diffQuot i h (mollify (n := n) (δ k) (hδpos k) u') x - g' x‖ₑ
          ^ p.toReal) atTop (nhds (‖diffQuot i h u' x - g' x‖ₑ ^ p.toReal)) := by
        have h4 : Tendsto (fun k => ‖diffQuot i h (mollify (n := n) (δ k) (hδpos k) u') x - g' x‖ₑ)
            atTop (nhds (‖diffQuot i h u' x - g' x‖ₑ)) :=
          (continuous_eNorm.tendsto _).comp (hx.sub_const (g' x))
        exact (ENNReal.continuous_rpow_const.tendsto _).comp h4
      exact h3.liminf_eq.symm
    have hfatou : (∫⁻ x in K, ‖diffQuot i h u' x - g' x‖ₑ ^ p.toReal)
        ≤ liminf (fun k => ∫⁻ x in K,
            ‖diffQuot i h (mollify (n := n) (δ k) (hδpos k) u') x - g' x‖ₑ ^ p.toReal) atTop := by
      have hmeas : ∀ k, AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) =>
          ‖diffQuot i h (mollify (n := n) (δ k) (hδpos k) u') x - g' x‖ₑ ^ p.toReal)
          (volume.restrict K) := by
        intro k
        have h1 : Measurable fun x : EuclideanSpace ℝ (Fin n) =>
            diffQuot i h (mollify (n := n) (δ k) (hδpos k) u') x - g' x := by
          have hc : Continuous fun x : EuclideanSpace ℝ (Fin n) => x + shiftVec i h := by fun_prop
          have hm : Measurable (mollify (n := n) (δ k) (hδpos k) u') :=
            (mollify_contDiff hg'.1 _ _).continuous.measurable
          exact ((hm.comp hc.measurable).sub hm).div_const h |>.sub hg'meas
        exact (h1.aemeasurable.eNorm).pow_const _
      calc (∫⁻ x in K, ‖diffQuot i h u' x - g' x‖ₑ ^ p.toReal)
          = ∫⁻ x in K, liminf (fun k =>
              ‖diffQuot i h (mollify (n := n) (δ k) (hδpos k) u') x - g' x‖ₑ ^ p.toReal) atTop :=
            lintegral_congr_ae hlim
        _ ≤ liminf (fun k => ∫⁻ x in K,
              ‖diffQuot i h (mollify (n := n) (δ k) (hδpos k) u') x - g' x‖ₑ ^ p.toReal) atTop :=
            lintegral_liminf_le' hmeas
    -- `C_k → 0`
    set ĝ : EuclideanSpace ℝ (Fin n) → ℝ := U.indicator g' with hĝdef
    have hĝL : MemLp ĝ p volume := by
      rw [hĝdef]
      exact (memLp_indicator_iff_restrict hUo.measurableSet.nullMeasurableSet).mpr hg'L
    have hĝeq : ∀ y ∈ U, ĝ y = g' y := by
      intro y hy
      show U.indicator g' y = g' y
      exact Set.indicator_of_mem hy g'
    have hCsmall : Tendsto (fun k => ∫⁻ y in K₂,
        ‖mollify (n := n) (δ k) (hδpos k) g' y - g' y‖ₑ ^ p.toReal) atTop (nhds 0) := by
      -- 最终与 `ĝ` 的磨光一致
      have heq : ∀ᶠ k in atTop,
          (∫⁻ y in K₂, ‖mollify (n := n) (δ k) (hδpos k) g' y - g' y‖ₑ ^ p.toReal)
            = ∫⁻ y in K₂, ‖mollify (n := n) (δ k) (hδpos k) ĝ y - ĝ y‖ₑ ^ p.toReal := by
        have hsmall : ∀ᶠ k in atTop, 2 * δ k ≤ d/4 := by
          have h1 : ∀ᶠ k in atTop, δ k < d/8 :=
            hδ0.eventually (Iio_mem_nhds (by linarith : (0:ℝ) < d/8))
          filter_upwards [h1] with k hk
          linarith
        filter_upwards [hsmall] with k hk
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem hK₂meas] with y hy
        have hball : ∀ z, ‖y - z‖ < 2 * δ k → g' z = ĝ z := by
          intro z hz
          have hzU : z ∈ U := by
            have hyz : y + (z - y) = z := by abel
            rw [← hyz]
            exact hK₂U y hy (z - y) (by rw [norm_sub_rev]; linarith)
          exact (hĝeq z hzU).symm
        have hyU : y ∈ U := by
          have h1 := hK₂U y hy 0 (by simpa using hdpos)
          simpa using h1
        rw [diffQuot_mollify_congr_of_eq_on_ball (hδpos k) hball, hĝeq y hyU]
      have hbound : ∀ᶠ k in atTop, (∫⁻ y in K₂,
          ‖mollify (n := n) (δ k) (hδpos k) ĝ y - ĝ y‖ₑ ^ p.toReal)
            ≤ (eLpNorm (fun y => mollify (n := n) (δ k) (hδpos k) ĝ y - ĝ y) p volume) ^ p.toReal := by
        filter_upwards with k
        have hInt : (eLpNorm (fun y => mollify (n := n) (δ k) (hδpos k) ĝ y - ĝ y) p volume)
              ^ p.toReal
            = ∫⁻ y, ‖mollify (n := n) (δ k) (hδpos k) ĝ y - ĝ y‖ₑ ^ p.toReal :=
          diffQuot_rpow_eLpNorm_eq_lintegral (μ := volume) hp0 hp
            ((mollify_contDiff (hĝL.locallyIntegrable hp1) _ _).continuous.aestronglyMeasurable.sub
              hĝL.aestronglyMeasurable)
        rw [hInt]
        exact lintegral_mono' Measure.restrict_le_self le_rfl
      have hconv : Tendsto (fun k => (eLpNorm (fun y =>
          mollify (n := n) (δ k) (hδpos k) ĝ y - ĝ y) p volume) ^ p.toReal) atTop (nhds 0) := by
        rw [ENNReal.tendsto_nhds_zero]
        intro a ha
        rcases eq_or_ne a ⊤ with haeq | hatop2
        · exact Eventually.of_forall fun k => by simp [haeq]
        have hb : 0 < a.toReal := ENNReal.toReal_pos ha.ne' hatop2
        set c : ℝ≥0∞ := ENNReal.ofReal ((a.toReal) ^ (p.toReal)⁻¹) with hcdef
        have hxx : ((a.toReal) ^ (p.toReal)⁻¹) ^ p.toReal = a.toReal := by
          rw [← Real.rpow_mul (le_of_lt hb), inv_mul_cancel₀ hr0.ne', Real.rpow_one]
        have hcval : c ^ p.toReal = a := by
          rw [hcdef, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (le_of_lt hb) _) hr0.le,
            hxx, ENNReal.ofReal_toReal hatop2]
        have hcpos : (0 : ℝ≥0∞) < c := by
          rw [hcdef]
          exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hb _)
        have hε : Tendsto δ atTop (nhdsWithin 0 (Set.Ioi 0)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨hδ0, Eventually.of_forall fun k => hδpos k⟩
        have hbase : Tendsto (fun k : ℕ => eLpNorm (fun x =>
            mollify (n := n) (δ k) (hδpos k) ĝ x - ĝ x) p volume) atTop (nhds 0) := by
          have hcomp := (mollify_tendsto_Lp' hp1 hp hĝL).comp hε
          refine hcomp.congr' ?_
          filter_upwards with k
          show eLpNorm (fun x => lpToolsMollify (n := n) (δ k) ĝ x - ĝ x) p volume
              = eLpNorm (fun x => mollify (n := n) (δ k) (hδpos k) ĝ x - ĝ x) p volume
          rw [lpToolsMollify_of_pos (hδpos k)]
        filter_upwards [hbase.eventually (Iio_mem_nhds hcpos)] with k hk
        refine le_trans (ENNReal.rpow_le_rpow (le_of_lt hk) hr0.le) (le_of_eq hcval)
      have hnonneg : ∀ᶠ k : ℕ in atTop,
          (0 : ℝ≥0∞) ≤ ∫⁻ y in K₂, ‖mollify (n := n) (δ k) (hδpos k) ĝ y - ĝ y‖ₑ ^ p.toReal :=
        Eventually.of_forall fun _ => zero_le
      have hsqueeze : Tendsto (fun k => ∫⁻ y in K₂,
          ‖mollify (n := n) (δ k) (hδpos k) ĝ y - ĝ y‖ₑ ^ p.toReal) atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconv hnonneg hbound
      exact hsqueeze.congr' (EventuallyEq.symm heq)
    -- 取 liminf
    have hliminf_le : liminf (fun k => ∫⁻ x in K,
          ‖diffQuot i h (mollify (n := n) (δ k) (hδpos k) u') x - g' x‖ₑ ^ p.toReal) atTop
        ≤ ENNReal.ofReal (2 ^ p.toReal)
          * (∫⁻ t in Set.Ioc (0:ℝ) 1,
              ∫⁻ x in K, ‖g' (x + t • shiftVec i h) - g' x‖ₑ ^ p.toReal) := by
      have hbdd : ∀ k, (∫⁻ x in K,
            ‖diffQuot i h (mollify (n := n) (δ k) (hδpos k) u') x - g' x‖ₑ ^ p.toReal)
          ≤ ENNReal.ofReal (2 ^ p.toReal)
            * ((∫⁻ y in K₂, ‖mollify (n := n) (δ k) (hδpos k) g' y - g' y‖ₑ ^ p.toReal)
              + (∫⁻ t in Set.Ioc (0:ℝ) 1,
                  ∫⁻ x in K, ‖g' (x + t • shiftVec i h) - g' x‖ₑ ^ p.toReal)) := hstep
      have hlim2 : Tendsto (fun k => ENNReal.ofReal (2 ^ p.toReal)
          * ((∫⁻ y in K₂, ‖mollify (n := n) (δ k) (hδpos k) g' y - g' y‖ₑ ^ p.toReal)
            + (∫⁻ t in Set.Ioc (0:ℝ) 1,
                ∫⁻ x in K, ‖g' (x + t • shiftVec i h) - g' x‖ₑ ^ p.toReal))) atTop
          (nhds (ENNReal.ofReal (2 ^ p.toReal)
            * (0 + (∫⁻ t in Set.Ioc (0:ℝ) 1,
                ∫⁻ x in K, ‖g' (x + t • shiftVec i h) - g' x‖ₑ ^ p.toReal)))) := by
        have h1 : Tendsto (fun k => (∫⁻ y in K₂,
            ‖mollify (n := n) (δ k) (hδpos k) g' y - g' y‖ₑ ^ p.toReal)
              + (∫⁻ t in Set.Ioc (0:ℝ) 1,
                  ∫⁻ x in K, ‖g' (x + t • shiftVec i h) - g' x‖ₑ ^ p.toReal)) atTop
            (nhds (0 + (∫⁻ t in Set.Ioc (0:ℝ) 1,
                  ∫⁻ x in K, ‖g' (x + t • shiftVec i h) - g' x‖ₑ ^ p.toReal))) :=
          hCsmall.add_const _
        exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto _ |>.comp h1
      calc liminf (fun k => ∫⁻ x in K,
              ‖diffQuot i h (mollify (n := n) (δ k) (hδpos k) u') x - g' x‖ₑ ^ p.toReal) atTop
          ≤ liminf (fun k => ENNReal.ofReal (2 ^ p.toReal)
              * ((∫⁻ y in K₂, ‖mollify (n := n) (δ k) (hδpos k) g' y - g' y‖ₑ ^ p.toReal)
                + (∫⁻ t in Set.Ioc (0:ℝ) 1,
                    ∫⁻ x in K, ‖g' (x + t • shiftVec i h) - g' x‖ₑ ^ p.toReal))) atTop :=
            Filter.liminf_le_liminf (Eventually.of_forall hbdd)
        _ = ENNReal.ofReal (2 ^ p.toReal)
              * (0 + (∫⁻ t in Set.Ioc (0:ℝ) 1,
                  ∫⁻ x in K, ‖g' (x + t • shiftVec i h) - g' x‖ₑ ^ p.toReal)) := hlim2.liminf_eq
        _ = ENNReal.ofReal (2 ^ p.toReal)
              * (∫⁻ t in Set.Ioc (0:ℝ) 1,
                  ∫⁻ x in K, ‖g' (x + t • shiftVec i h) - g' x‖ₑ ^ p.toReal) := by rw [zero_add]
    exact le_trans hfatou hliminf_le
  -- ---------- 平移项的界 ----------
  set ĝ2 : EuclideanSpace ℝ (Fin n) → ℝ := U.indicator g' with hĝ2def
  have hĝ2L : MemLp ĝ2 p volume := by
    rw [hĝ2def]
    exact (memLp_indicator_iff_restrict hUo.measurableSet.nullMeasurableSet).mpr hg'L
  have hĝ2eq : ∀ y ∈ U, ĝ2 y = g' y := by
    intro y hy
    show U.indicator g' y = g' y
    exact Set.indicator_of_mem hy g'
  -- 目标：`η`
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  rcases eq_or_ne a ⊤ with haeq | hatop
  · rw [haeq]
    exact Eventually.of_forall fun h => le_top
  set A2 : ℝ≥0∞ := a ^ p.toReal with hA2def
  have hA2ne : A2 ≠ ⊤ := by
    rw [hA2def]
    exact ENNReal.rpow_ne_top_of_nonneg hr0.le hatop
  have hA2pos : A2 ≠ 0 := by
    rw [hA2def]
    exact fun h => ha.ne' ((ENNReal.rpow_eq_zero_iff_of_pos hr0).mp h)
  set η : ℝ≥0∞ := ENNReal.ofReal (A2.toReal / 2 ^ p.toReal) with hηdef
  have h2r : (0:ℝ) < 2 ^ p.toReal := Real.rpow_pos_of_pos (by norm_num) _
  have hηA : ENNReal.ofReal (2 ^ p.toReal) * η = A2 := by
    rw [hηdef, ← ENNReal.ofReal_mul (le_of_lt h2r)]
    rw [show (2:ℝ) ^ p.toReal * (A2.toReal / 2 ^ p.toReal) = A2.toReal by
      rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt h2r)]]
    exact ENNReal.ofReal_toReal hA2ne
  -- 平移连续
  have hηpos : (0 : ℝ≥0∞) < η := by
    rw [hηdef]
    exact ENNReal.ofReal_pos.mpr (div_pos (ENNReal.toReal_pos hA2pos hA2ne) h2r)
  have htrans : ∀ᶠ z : EuclideanSpace ℝ (Fin n) in nhds 0,
      (∫⁻ x, ‖ĝ2 (x + z) - ĝ2 x‖ₑ ^ p.toReal) ≤ η := by
    have hbase := diffQuot_tendsto_lintegral_sub_translation hp1 hp hĝ2L
    rw [ENNReal.tendsto_nhds_zero] at hbase
    exact hbase η hηpos
  -- 距离条件
  have hnear : ∀ᶠ h : ℝ in (nhdsWithin (0:ℝ) {h : ℝ | h ≠ 0} ⊓ Filter.principal {h : ℝ | |h| < 1}),
      |h| < d/4 := by
    refine Filter.Eventually.filter_mono inf_le_left ?_
    have hball : Metric.ball (0:ℝ) (d/4) ∈ nhds (0:ℝ) :=
      Metric.ball_mem_nhds _ (by linarith)
    filter_upwards [nhdsWithin_le_nhds hball] with h hh
    simpa [Real.dist_eq, sub_zero] using hh
  have htrans' : ∀ᶠ h : ℝ in nhds (0:ℝ),
      (∫⁻ t in Set.Ioc (0:ℝ) 1,
        ∫⁻ x in K, ‖g' (x + t • shiftVec i h) - g' x‖ₑ ^ p.toReal) ≤ η := by
    rw [Metric.eventually_nhds_iff] at htrans
    obtain ⟨δt, hδt, hδtP⟩ := htrans
    have hsmall : ∀ᶠ h : ℝ in nhds (0:ℝ), |h| < min δt (d / 4) := by
      have hb : Metric.ball (0:ℝ) (min δt (d / 4)) ∈ nhds (0:ℝ) :=
        Metric.ball_mem_nhds _ (lt_min hδt (by linarith : (0:ℝ) < d / 4))
      filter_upwards [hb] with h hh
      simpa [Real.dist_eq, sub_zero] using hh
    filter_upwards [hsmall] with h hh
    have hmass : (volume.restrict (Set.Ioc (0:ℝ) 1)) Set.univ = 1 := by
      simp [Real.volume_Ioc]
    have hper : ∀ t ∈ Set.Ioc (0:ℝ) 1,
        (∫⁻ x in K, ‖g' (x + t • shiftVec i h) - g' x‖ₑ ^ p.toReal) ≤ η := by
      intro t ht
      have ht1 : |t| ≤ 1 := by
        rw [abs_of_pos ht.1]
        linarith [ht.2]
      have hz : ‖t • shiftVec i h‖ < δt := by
        rw [norm_smul, shiftVec_norm]
        calc |t| * |h| ≤ 1 * |h| := mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
          _ = |h| := one_mul _
          _ < min δt (d / 4) := hh
          _ ≤ δt := min_le_left _ _
      have hz2 : ‖t • shiftVec i h‖ < d/4 := by
        rw [norm_smul, shiftVec_norm]
        calc |t| * |h| ≤ 1 * |h| := mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
          _ = |h| := one_mul _
          _ < d / 4 := lt_of_lt_of_le hh (min_le_right δt (d / 4))
      -- 换到全空间
      have h1 : (∫⁻ x in K, ‖g' (x + t • shiftVec i h) - g' x‖ₑ ^ p.toReal)
          ≤ ∫⁻ x, ‖ĝ2 (x + t • shiftVec i h) - ĝ2 x‖ₑ ^ p.toReal := by
        rw [← lintegral_indicator hK.measurableSet]
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ K
        · have hxU : x ∈ U := hKU hx
          have hxK₂ : x ∈ K₂ := by
            have h0 := hsubK x hx 0 (by simpa using (show (0:ℝ) ≤ d / 4 by linarith))
            simpa using h0
          have hx2 : x + t • shiftVec i h ∈ U := hK₂U x hxK₂ (t • shiftVec i h) hz2
          rw [Set.indicator_of_mem hx, hĝ2eq x hxU, hĝ2eq (x + t • shiftVec i h) hx2]
        · rw [Set.indicator_of_notMem hx]
          exact zero_le
      exact le_trans h1 (hδtP (y := t • shiftVec i h) (by simpa [dist_eq_norm] using hz))
    calc (∫⁻ t in Set.Ioc (0:ℝ) 1,
          ∫⁻ x in K, ‖g' (x + t • shiftVec i h) - g' x‖ₑ ^ p.toReal)
        ≤ ∫⁻ t in Set.Ioc (0:ℝ) 1, η := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact hper t ht
      _ = η := by
          rw [lintegral_const, hmass, mul_one]

  have hne : ∀ᶠ h : ℝ in (nhdsWithin (0:ℝ) {h : ℝ | h ≠ 0} ⊓ Filter.principal {h : ℝ | |h| < 1}),
      h ≠ 0 :=
    Filter.Eventually.filter_mono inf_le_left
      (self_mem_nhdsWithin (s := {h : ℝ | h ≠ 0}))
  have htrans'' : ∀ᶠ h : ℝ in (nhdsWithin (0:ℝ) {h : ℝ | h ≠ 0} ⊓ Filter.principal {h : ℝ | |h| < 1}),
      (∫⁻ t in Set.Ioc (0:ℝ) 1,
        ∫⁻ x in K, ‖g' (x + t • shiftVec i h) - g' x‖ₑ ^ p.toReal) ≤ η :=
    Filter.Eventually.filter_mono (le_trans inf_le_left nhdsWithin_le_nhds) htrans'
  -- ---------- 组合 ----------
  have hfin : ∀ᶠ h : ℝ in (nhdsWithin (0:ℝ) {h : ℝ | h ≠ 0} ⊓ Filter.principal {h : ℝ | |h| < 1}),
      eLpNorm (fun x => diffQuot i h u' x - g' x) p (volume.restrict K) ≤ a := by
    filter_upwards [hnear, htrans'', hne] with h hhd hD hhne
    have hΨ : (∫⁻ x in K, ‖diffQuot i h u' x - g' x‖ₑ ^ p.toReal) ≤ A2 := by
      refine le_trans (hmain h hhne hhd) ?_
      refine le_trans (mul_le_mul_of_nonneg_left hD zero_le) ?_
      rw [hηA]
    have hAESM : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin n) => diffQuot i h u' x - g' x) (volume.restrict K) := by
      have hc : Continuous fun x : EuclideanSpace ℝ (Fin n) => x + shiftVec i h := by fun_prop
      exact ((((hu'meas.comp hc.measurable).sub hu'meas).div_const h).sub hg'meas).aestronglyMeasurable
    have heq : (eLpNorm (fun x => diffQuot i h u' x - g' x) p (volume.restrict K)) ^ p.toReal
        = ∫⁻ x in K, ‖diffQuot i h u' x - g' x‖ₑ ^ p.toReal :=
      diffQuot_rpow_eLpNorm_eq_lintegral hp0 hp hAESM
    have h2 : (eLpNorm (fun x => diffQuot i h u' x - g' x) p (volume.restrict K)) ^ p.toReal
        ≤ a ^ p.toReal := by
      rw [heq]
      exact hΨ
    exact (ENNReal.rpow_le_rpow_iff hr0).mp h2
  exact hfin

end DiffQuotMain

/-! ## 差商的逐点收敛 -/

/-- 可微点处，差商沿 `𝓝[≠] 0` 收敛到方向导数。 -/
theorem tendsto_diffQuot_nhdsNE {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hd : DifferentiableAt ℝ u x) (i : Fin n) :
    Filter.Tendsto (fun h : ℝ => diffQuot i h u x) (𝓝[≠] (0 : ℝ))
      (𝓝 ((fderiv ℝ u x) (EuclideanSpace.single i 1))) := by
  have hcurve : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single i (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) 0 :=
      (hasDerivAt_id (x := (0 : ℝ))).smul_const _
    simpa using h1.const_add x
  have hF : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa using hd.hasFDerivAt
  have hderiv : HasDerivAt (fun t : ℝ => u (x + t • EuclideanSpace.single i (1 : ℝ)))
      ((fderiv ℝ u x) (EuclideanSpace.single i (1 : ℝ))) 0 :=
    hF.comp_hasDerivAt 0 hcurve
  refine hderiv.tendsto_slope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  rw [slope_def_field, diffQuot_def, sub_zero]
  simp only [translate, shiftVec, zero_smul, add_zero]

/-- 向后差商与向前差商的符号关系。 -/
theorem diffQuotBack_eq_diffQuot_neg (i : Fin n) (h : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diffQuotBack i h u x = diffQuot i (-h) u x := by
  simp only [diffQuotBack, diffQuot, translate, shiftVec]
  ring

/-- 可微点处，向后差商沿 `𝓝[≠] 0` 收敛到方向导数。 -/
theorem tendsto_diffQuotBack_nhdsNE {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hd : DifferentiableAt ℝ u x) (i : Fin n) :
    Filter.Tendsto (fun h : ℝ => diffQuotBack i h u x) (𝓝[≠] (0 : ℝ))
      (𝓝 ((fderiv ℝ u x) (EuclideanSpace.single i 1))) := by
  have hneg : Filter.Tendsto (fun h : ℝ => -h) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (continuous_neg (G := ℝ)).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact neg_ne_zero.mpr hh
  have hcomp := (tendsto_diffQuot_nhdsNE hd i).comp hneg
  refine hcomp.congr' ?_
  exact Filter.Eventually.of_forall fun h => (diffQuotBack_eq_diffQuot_neg i h u x).symm

/-! ## 平直边界附近的切向差商 -/

/-- **平直边界附近的切向差商估计**
（`proposition:ch05-平直边界附近的切向差商估计`）。

**注意：本条把要证的估计作为假设携带（`h`），不是 LaTeX 命题的证明；
本条原名 `tangential_diffQuot_estimate`，与 `TangentialDQ.tangential_diffQuot_estimate`
（`DifferenceQuotient/TangentialEstimate.lean`，真证明）及笔记版
`tangential_diffQuot_estimate_note`（`Ch05/S04g_DiffQuot.lean`）重名易误用，
现改名为 `tangential_diffQuot_estimate_of_bound`。LaTeX 环境
`proposition:ch05-平直边界附近的切向差商估计` 的对应声明是
`S04g_DiffQuot.tangential_diffQuot_estimate_note`，**不是**本条。**

在平直边界（`∂U` 落在超平面 `x_n = 0` 上）附近，切向差商 `D_i^h u`
（`i < n`）可以由法向差商控制。

本条**已完整证明**，且**不需要 ACL 理论**。设 `G = iterDeriv u [i]`，取步长序列
`h_k = 1/(k+1) → 0`：

1. 逐点：在 `u` 可微的点差商沿 `𝓝[≠] 0` 收敛到 `G x`（`tendsto_diffQuot_nhdsNE`），故沿
   `h_k` 收敛；在 `u` 不可微的点由 `fderiv` 的约定有 `G x = 0`。于是对**一切** `x`，
   `‖G x‖ₑ^p ≤ liminf_k ‖D^{h_k} u x‖ₑ^p`。
2. 对测度 `volume.restrict U` 用 Fatou 引理（`lintegral_liminf_le'`）：
   `∫⁻_U ‖G‖^p ≤ liminf_k ∫⁻_U ‖D^{h_k} u‖^p`。
3. 假设 `h` 给出差商在 `Lᵖ(U)` 上的一致界 `‖D^{h_k} u‖_{Lᵖ(U)} ≤ C`，即
   `∫⁻_U ‖D^{h_k} u‖^p ≤ (ofReal C)^p`（`eLpNorm_eq_lintegral_rpow_eNorm_toReal`），
   故 `∫⁻_U ‖G‖^p ≤ (ofReal C)^p`，从而 `‖G‖_{Lᵖ(U)} ≤ C < ∞`。

结论中的 `iterDeriv` 在不可微点取零，故本条对**任意代表元** `u` 成立，不需要 `u` 连续
或沿直线绝对连续。假设 `hu : MemWkpOn p 1 U u` 在本证明中未被用到（条件 `h` 已足够）。 -/
theorem tangential_diffQuot_estimate_of_bound {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U)
    {p : ℝ≥0∞} (hp : p ≠ ⊤) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p 1 U u) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : Fin n, ∀ (hi : (i : ℕ) + 1 < n), ∀ hh : ℝ, hh ≠ 0 →
      eLpNorm (diffQuot i hh u) p (volume.restrict U) ≤ ENNReal.ofReal C) :
    ∀ i : Fin n, (i : ℕ) + 1 < n → MemLp (iterDeriv u [i]) p (volume.restrict U) := by
  intro i hi
  have hGmeas : Measurable (iterDeriv u [i]) := by
    show Measurable fun x => (fderiv ℝ u x) (EuclideanSpace.single i (1 : ℝ))
    exact measurable_fderiv_apply_const ℝ u _
  rcases eq_or_ne p 0 with hp0 | hp0
  · rw [memLp_iff, hp0, eLpNorm_exponent_zero hGmeas.aestronglyMeasurable]
    exact ENNReal.zero_lt_top
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hkne : ∀ k : ℕ, (1 / ((k : ℝ) + 1) : ℝ) ≠ 0 := by
    intro k; positivity
  have hktend : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1) : ℝ)) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      Filter.Eventually.of_forall hkne⟩
  -- 逐点界：`‖G x‖ₑ ^ p ≤ liminf_k ‖D^{h_k} u x‖ₑ ^ p`
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖iterDeriv u [i] x‖ₑ ^ p.toReal ≤
        atTop.liminf (fun k : ℕ => ‖diffQuot i (1 / ((k : ℝ) + 1)) u x‖ₑ ^ p.toReal) := by
    intro x
    by_cases hd : DifferentiableAt ℝ u x
    · have h1 : Tendsto (fun hh : ℝ => diffQuot i hh u x) (𝓝[≠] (0 : ℝ))
          (𝓝 (iterDeriv u [i] x)) := tendsto_diffQuot_nhdsNE hd i
      have h2 : Tendsto (fun k : ℕ => diffQuot i (1 / ((k : ℝ) + 1)) u x) atTop
          (𝓝 (iterDeriv u [i] x)) := h1.comp hktend
      have hcont : Continuous fun y : ℝ => ‖y‖ₑ ^ p.toReal :=
        ENNReal.continuous_rpow_const.comp continuous_id.eNorm
      have h3 : Tendsto (fun k : ℕ => ‖diffQuot i (1 / ((k : ℝ) + 1)) u x‖ₑ ^ p.toReal) atTop
          (𝓝 (‖iterDeriv u [i] x‖ₑ ^ p.toReal)) :=
        (hcont.tendsto (iterDeriv u [i] x)).comp h2
      rw [h3.liminf_eq]
    · have hzero : iterDeriv u [i] x = 0 := by
        show (fderiv ℝ u x) (EuclideanSpace.single i (1 : ℝ)) = 0
        rw [fderiv_zero_of_not_differentiableAt hd]
        rfl
      rw [hzero, eNorm_zero, ENNReal.zero_rpow_of_pos hr0]
      exact bot_le
  -- 每个 `k` 的几乎处处强可测性与积分界
  have hAESM : ∀ k : ℕ, AEStronglyMeasurable (diffQuot i (1 / ((k : ℝ) + 1)) u)
      (volume.restrict U) := fun k =>
    aestronglyMeasurable_of_eLpNorm_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h i hi _ (hkne k)))
  have hexp : 1 / p.toReal * p.toReal = 1 := div_mul_cancel₀ 1 hr0.ne'
  have hlint : ∀ k : ℕ,
      ∫⁻ x, ‖diffQuot i (1 / ((k : ℝ) + 1)) u x‖ₑ ^ p.toReal ∂(volume.restrict U)
        ≤ (ENNReal.ofReal C) ^ p.toReal := by
    intro k
    have hb := h i hi (1 / ((k : ℝ) + 1)) (hkne k)
    calc ∫⁻ x, ‖diffQuot i (1 / ((k : ℝ) + 1)) u x‖ₑ ^ p.toReal ∂(volume.restrict U)
        = (eLpNorm (diffQuot i (1 / ((k : ℝ) + 1)) u) p (volume.restrict U)) ^ p.toReal := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hAESM k), ← ENNReal.rpow_mul,
            hexp, ENNReal.rpow_one]
      _ ≤ (ENNReal.ofReal C) ^ p.toReal := ENNReal.rpow_le_rpow hb hr0.le
  -- `liminf` 的上界
  have hbound :
      atTop.liminf (fun k : ℕ =>
        ∫⁻ x, ‖diffQuot i (1 / ((k : ℝ) + 1)) u x‖ₑ ^ p.toReal ∂(volume.restrict U))
        ≤ (ENNReal.ofReal C) ^ p.toReal := by
    rw [Filter.liminf_eq_iSup_iInf_of_nat]
    refine iSup_le fun m => ?_
    refine le_trans ?_ (hlint m)
    refine le_trans (iInf_le (fun k : ℕ => ⨅ (_ : k ≥ m),
      ∫⁻ x, ‖diffQuot i (1 / ((k : ℝ) + 1)) u x‖ₑ ^ p.toReal ∂(volume.restrict U)) m) ?_
    exact iInf_le (fun _ : m ≥ m => ∫⁻ x, ‖diffQuot i (1 / ((m : ℝ) + 1)) u x‖ₑ ^ p.toReal
      ∂(volume.restrict U)) le_rfl
  -- Fatou 引理
  have hFatou :
      ∫⁻ x, atTop.liminf (fun k : ℕ => ‖diffQuot i (1 / ((k : ℝ) + 1)) u x‖ₑ ^ p.toReal)
        ∂(volume.restrict U) ≤ (ENNReal.ofReal C) ^ p.toReal := by
    refine le_trans (lintegral_liminf_le' (μ := volume.restrict U) (u := atTop) ?_) hbound
    intro k
    exact ((hAESM k).aemeasurable.eNorm).pow_const _
  have hmain : ∫⁻ x, ‖iterDeriv u [i] x‖ₑ ^ p.toReal ∂(volume.restrict U)
      ≤ (ENNReal.ofReal C) ^ p.toReal :=
    le_trans (lintegral_mono hpoint) hFatou
  rw [memLp_iff,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hGmeas.aestronglyMeasurable]
  calc (∫⁻ x, ‖iterDeriv u [i] x‖ₑ ^ p.toReal ∂(volume.restrict U)) ^ (1 / p.toReal)
      ≤ ((ENNReal.ofReal C) ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hmain (by positivity)
    _ = ENNReal.ofReal C := by
        rw [← ENNReal.rpow_mul,
          show p.toReal * (1 / p.toReal) = 1 from by field_simp, ENNReal.rpow_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-! ## `W^{1,∞}` 的刻画 -/

/-- `u` 在 `U` 上 Lipschitz。 -/
def LipschitzOn (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ y ∈ U, |u x - u y| ≤ C * ‖x - y‖

/-- Lipschitz 就是 `γ = 1` 的 Hölder。 -/
theorem holderOn_one_iff_lipschitzOn {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} : HolderOn U 1 u ↔ LipschitzOn U u := by
  simp only [HolderOn, LipschitzOn, Real.rpow_one]

/-! ## 局部 Lipschitz 性 -/

/-- 用球刻画的局部 Lipschitz 性。 -/
def LocallyLip (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n), ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧
    ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε, |u y - u z| ≤ C * ‖y - z‖

/-- 局部 Lipschitz ⟹ 连续。 -/
theorem LocallyLip.continuous {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : LocallyLip u) :
    Continuous u := by
  have hLL : LocallyLipschitz u := by
    intro x
    obtain ⟨eps, heps, C, hC, hb⟩ := h x
    exact ⟨Real.toNNReal C, Metric.ball x eps, Metric.ball_mem_nhds x heps,
      LipschitzOnWith.of_dist_le_mul fun y hy z hz => by
        rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC]
        exact hb y hy z hz⟩
  exact hLL.continuous

/-- 局部 Lipschitz 函数在紧集上有一致的 Lipschitz 常数与半径。 -/
theorem LocallyLip.exists_lipschitz_const_of_compact
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : LocallyLip u)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ del : ℝ, 0 < del ∧
      ∀ y ∈ K, ∀ z, ‖z - y‖ < del → |u z - u y| ≤ C * ‖z - y‖ := by
  classical
  by_cases hne : K.Nonempty
  · have hex : ∀ x : EuclideanSpace ℝ (Fin n), ∃ eps : ℝ, eps > 0 ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ y ∈ Metric.ball x eps, ∀ z ∈ Metric.ball x eps, |u y - u z| ≤ C * ‖y - z‖ := h
    choose eps heps Cv hCv hbv using hex
    have hcov : K ⊆ ⋃ x : EuclideanSpace ℝ (Fin n), Metric.ball x (eps x / 2) := by
      intro y hy
      exact Set.mem_iUnion.2 ⟨y, Metric.mem_ball_self (by linarith [heps y])⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover
      (fun x : EuclideanSpace ℝ (Fin n) => Metric.ball x (eps x / 2))
      (fun x => Metric.isOpen_ball) hcov
    have htne : t.Nonempty := by
      obtain ⟨y, hy⟩ := hne
      obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.1 (ht hy)
      exact ⟨x, hx⟩
    have hpos : 0 < t.inf' htne (fun x => eps x / 2) := by
      refine Finset.inf'_mem (Set.Ioi (0 : ℝ)) ?_ t htne (fun x => eps x / 2) (fun x _ => ?_)
      · intro a ha b hb
        rw [Set.mem_Ioi] at ha hb ⊢
        exact lt_min ha hb
      · rw [Set.mem_Ioi]
        linarith [heps x]
    refine ⟨t.sup' htne Cv, ?_, t.inf' htne (fun x => eps x / 2), hpos, ?_⟩
    · obtain ⟨x, hx⟩ := htne
      exact le_trans (hCv x) (Finset.le_sup' Cv hx)
    · intro y hy z hz
      obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (ht hy)
      have hdel_le : t.inf' htne (fun x => eps x / 2) ≤ eps x / 2 := Finset.inf'_le _ hxt
      have hCx : Cv x ≤ t.sup' htne Cv := Finset.le_sup' Cv hxt
      have hyx' : ‖y - x‖ < eps x / 2 := by
        rw [Metric.mem_ball, dist_eq_norm] at hyx; exact hyx
      have hzx : ‖z - x‖ < eps x := by
        have h1 : ‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖ := by
          have h2 : z - x = (z - y) + (y - x) := by abel
          rw [h2]; exact norm_add_le _ _
        linarith
      have h1 : z ∈ Metric.ball x (eps x) := by rwa [Metric.mem_ball, dist_eq_norm]
      have h2 : y ∈ Metric.ball x (eps x) := by
        rw [Metric.mem_ball, dist_eq_norm]; linarith
      have h3 := hbv x z h1 y h2
      have h4 : Cv x * ‖z - y‖ ≤ t.sup' htne Cv * ‖z - y‖ := by
        have hnn := norm_nonneg (z - y); nlinarith
      linarith
  · refine ⟨0, le_refl 0, 1, one_pos, ?_⟩
    intro y hy
    exact absurd ⟨y, hy⟩ hne

/-- 局部 Lipschitz 函数在闭球上满足统一的 Lipschitz 不等式。 -/
theorem LocallyLip.exists_lipschitz_on_closedBall {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : LocallyLip u) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r,
      |u x - u y| ≤ C * ‖x - y‖ := by
  obtain ⟨C0, hC0, del, hdel, hb⟩ := h.exists_lipschitz_const_of_compact (isCompact_closedBall c r)
  obtain ⟨M, hM⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn
    h.continuous.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM c (Metric.mem_closedBall_self hr))
  refine ⟨max C0 (2 * M / del), le_trans hC0 (le_max_left _ _), fun x hx y hy => ?_⟩
  by_cases hxy : ‖x - y‖ < del
  · have h1 : |u x - u y| ≤ C0 * ‖x - y‖ := by
      have h := hb x hx y (by rwa [norm_sub_rev])
      rwa [abs_sub_comm, norm_sub_rev] at h
    have h2 : C0 ≤ max C0 (2 * M / del) := le_max_left _ _
    calc |u x - u y| ≤ C0 * ‖x - y‖ := h1
      _ ≤ max C0 (2 * M / del) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  · push_neg at hxy
    have h2 : |u x - u y| ≤ 2 * M := by
      have h1 : |u x - u y| ≤ |u x| + |u y| := by
        have h3 := abs_sub_le (u x) 0 (u y)
        simpa using h3
      have h4 : |u x| ≤ M := by
        rw [← Real.norm_eq_abs]; exact hM x hx
      have h5 : |u y| ≤ M := by
        rw [← Real.norm_eq_abs]; exact hM y hy
      linarith
    have h3 : 0 ≤ 2 * M / del := div_nonneg (by linarith) (le_of_lt hdel)
    have h4 : 2 * M ≤ (2 * M / del) * ‖x - y‖ := by
      have h5 : (2 * M / del) * del = 2 * M := by field_simp
      calc 2 * M = (2 * M / del) * del := h5.symm
        _ ≤ (2 * M / del) * ‖x - y‖ := mul_le_mul_of_nonneg_left hxy h3
    calc |u x - u y| ≤ 2 * M := h2
      _ ≤ (2 * M / del) * ‖x - y‖ := h4
      _ ≤ max C0 (2 * M / del) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- 局部 Lipschitz 函数在球上是 Lipschitz 的（本文件的 `LipschitzOn`）。 -/
theorem LocallyLip.lipschitzOn_ball {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : LocallyLip u) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    LipschitzOn (Metric.ball c r) u := by
  obtain ⟨C, hC0, hC⟩ := h.exists_lipschitz_on_closedBall c (le_of_lt hr)
  exact ⟨C, hC0, fun x hx y hy =>
    hC x (Metric.ball_subset_closedBall hx) y (Metric.ball_subset_closedBall hy)⟩

/-- Lipschitz 函数的几乎处处可微性（不带 `NeZero n` 的 `rademacher`）。 -/
theorem lipschitzOn_ae_differentiableAt {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ y ∈ U, |u x - u y| ≤ C * ‖x - y‖) :
    ∀ᵐ x ∂(volume.restrict U), DifferentiableAt ℝ u x := by
  obtain ⟨C, hC, hLip⟩ := hu
  have hLip' : LipschitzOnWith (Real.toNNReal C) u U :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC]
      exact hLip x hx y hy
  filter_upwards [LipschitzOnWith.ae_differentiableWithinAt (μ := volume) hLip'
      hUo.measurableSet, ae_restrict_mem hUo.measurableSet] with x hx hxU
  exact hx.differentiableAt (hUo.mem_nhds hxU)

/-- 局部 Lipschitz 函数几乎处处可微。 -/
theorem LocallyLip.ae_differentiableAt {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : LocallyLip u) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), DifferentiableAt ℝ u x := by
  rw [MeasureTheory.ae_iff]
  have hEq : {x : EuclideanSpace ℝ (Fin n) | ¬ DifferentiableAt ℝ u x}
      = ⋃ m : ℕ, {x : EuclideanSpace ℝ (Fin n) |
          x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1) ∧
            ¬ DifferentiableAt ℝ u x} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Metric.mem_ball, dist_zero_right]
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
      exact ⟨m, by linarith, hx⟩
    · rintro ⟨m, -, hx⟩; exact hx
  rw [hEq]
  refine MeasureTheory.measure_iUnion_null fun m => ?_
  have hrad : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1))),
      DifferentiableAt ℝ u x :=
    lipschitzOn_ae_differentiableAt Metric.isOpen_ball (u := u)
      (h.lipschitzOn_ball 0 (by positivity))
  have h := MeasureTheory.ae_iff.1 hrad
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ¬ DifferentiableAt ℝ u x} :=
    (measurableSet_of_differentiableAt ℝ u).compl
  rw [Measure.restrict_apply hmeas] at h
  have h' : volume ({x : EuclideanSpace ℝ (Fin n) | ¬ DifferentiableAt ℝ u x} ∩
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1)) = 0 := h
  rw [Set.inter_comm] at h'
  simpa only [Set.setOf_and, Set.setOf_mem_eq] using h'

/-- **Lipschitz 函数的 `W^{1,∞}` 正则性**
（`corollary:ch05-Lipschitz-W1infty`）。

全局局部 Lipschitz ⟹ 各一阶弱导数存在。

证明路线（本文件「Lipschitz 函数的弱导数」一节）：
1. `LocallyLip.ae_differentiableAt`：局部 Lipschitz ⇙ 几乎处处可微
   （Mathlib 的 `LipschitzOnWith.ae_differentiableWithinAt`，不需要 `NeZero n`）；
2. `tendsto_diffQuot_nhdsNE` / `tendsto_diffQuotBack_nhdsNE`：在可微点处差商收敛到方向导数；
3. 对差商的分部积分公式 `integral_diffQuot_mul` 取极限（控制收敛）。注意陈述必须是**全空间**的局部 Lipschitz：若只假设 `LipschitzOn U u`，
则反例成立（`n = 1`、`U = (0,1)`、`u x = x` 于 `U`、`u x = (x-1)⁻²` 于 `(1,2)`、
`u x = 0` 于其它；`u` 在 `U` 上 Lipschitz 但在 `x = 1` 附近不局部可积，
`LocallyIntegrable u volume` 失败）。 -/
theorem hasWeakDeriv_fderiv_of_lipschitzOn {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ x : EuclideanSpace ℝ (Fin n), ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε, |u y - u z| ≤ C * ‖y - z‖)
    (i : Fin n) :
    HasWeakDeriv u (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1)) i := by
  have hlip : LocallyLip u := h
  have hcont : Continuous u := hlip.continuous
  have huli : LocallyIntegrable u volume := hcont.locallyIntegrable
  set g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1) with hgdef
  have hg_meas : Measurable g := measurable_fderiv_apply_const ℝ u _
  have hgli : LocallyIntegrable g volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨C, hC0, del, hdel, hb⟩ := hlip.exists_lipschitz_const_of_compact hK
    haveI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    refine Integrable.of_bound hg_meas.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hnorm : ‖fderiv ℝ u x‖ ≤ C := by
      refine norm_fderiv_le_of_lip' ℝ hC0 ?_
      filter_upwards [Metric.ball_mem_nhds x hdel] with y hy
      exact hb x hx y hy
    calc ‖g x‖ = ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ := rfl
      _ ≤ ‖fderiv ℝ u x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ u x‖ := by rw [PiLp.norm_single, norm_one, mul_one]
      _ ≤ C := hnorm
  refine ⟨huli, hgli, ?_⟩
  intro φ hφ hc
  have hnormshift : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  obtain ⟨R0, hR0⟩ := hc.exists_bound_of_continuousOn (continuous_norm (E := EuclideanSpace ℝ (Fin n))).continuousOn
  set R : ℝ := max R0 0 with hRdef
  have hR0le : R0 ≤ R := le_max_left _ _
  have hRnonneg : 0 ≤ R := le_max_right _ _
  have hφzero : ∀ x, R < ‖x‖ → φ x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hne)
    have h1 : ‖x‖ ≤ R0 := by
      have h2 := hR0 x hmem
      simpa using h2
    linarith
  have hfdc : Continuous (fun x => fderiv ℝ φ x) := hφ.continuous_fderiv (by simp)
  obtain ⟨Cf0, hCf0⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hfdc
  set Cf : ℝ := max Cf0 0 with hCfdef
  have hCf_nonneg : 0 ≤ Cf := le_max_right _ _
  have hCf : ∀ x, ‖fderiv ℝ φ x‖ ≤ Cf := fun x => le_trans (hCf0 x) (le_max_left _ _)
  have hbdd_in : ∀ (hh : ℝ), hh ≠ 0 → |hh| ≤ 1 → ∀ x, ‖x‖ ≤ R + 1 →
      |diffQuot i hh φ x| ≤ Cf := by
    intro hh hhne hhh x hx
    have hconv : Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 2)) :=
      convex_closedBall _ _
    have hdiff : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 2),
        DifferentiableAt ℝ φ y := fun y _ => (hφ.differentiable (by simp)).differentiableAt
    have hbound : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 2),
        ‖fderiv ℝ φ y‖ ≤ Cf := fun y _ => hCf y
    have hx1 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hnormv : ‖hh • EuclideanSpace.single i (1 : ℝ)‖ = |hh| := by
      rw [norm_smul, hnormshift, mul_one, Real.norm_eq_abs]
    have hx2 : x + hh • EuclideanSpace.single i (1 : ℝ) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖x + hh • EuclideanSpace.single i (1 : ℝ)‖ ≤
          ‖x‖ + ‖hh • EuclideanSpace.single i (1 : ℝ)‖ := norm_add_le _ _
      rw [hnormv] at h1
      linarith
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound hconv hx1 hx2
    have hdist : ‖(x + hh • EuclideanSpace.single i (1 : ℝ)) - x‖ = |hh| := by
      rw [add_sub_cancel_left]
      exact hnormv
    have h1 : |φ (x + hh • EuclideanSpace.single i (1 : ℝ)) - φ x| ≤ Cf * |hh| := by
      have h2 := hmvt
      rw [hdist, Real.norm_eq_abs] at h2
      exact h2
    rw [diffQuot_def]
    have hshift : shiftVec i hh = hh • EuclideanSpace.single i (1 : ℝ) := rfl
    rw [hshift, abs_div, div_le_iff₀ (abs_pos.mpr hhne)]
    exact h1
  have hbdd_out : ∀ (hh : ℝ), |hh| ≤ 1 → ∀ x, R + 1 < ‖x‖ → diffQuot i hh φ x = 0 := by
    intro hh hhh x hx
    have h1 : φ x = 0 := hφzero x (by linarith)
    have h2 : φ (x + hh • EuclideanSpace.single i (1 : ℝ)) = 0 := by
      apply hφzero
      have hnormv : ‖hh • EuclideanSpace.single i (1 : ℝ)‖ = |hh| := by
        rw [norm_smul, hnormshift, mul_one, Real.norm_eq_abs]
      have h4 : ‖x‖ ≤ ‖x + hh • EuclideanSpace.single i (1 : ℝ)‖ +
          ‖hh • EuclideanSpace.single i (1 : ℝ)‖ := by
        have h5 : (x + hh • EuclideanSpace.single i (1 : ℝ)) -
            hh • EuclideanSpace.single i (1 : ℝ) = x := by abel
        calc ‖x‖ = ‖(x + hh • EuclideanSpace.single i (1 : ℝ)) -
              hh • EuclideanSpace.single i (1 : ℝ)‖ := by rw [h5]
          _ ≤ _ := norm_sub_le _ _
      rw [hnormv] at h4
      linarith
    rw [diffQuot_def]
    have hshift : shiftVec i hh = hh • EuclideanSpace.single i (1 : ℝ) := rfl
    rw [hshift, h1, h2, sub_zero, zero_div]
  set K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (R + 1) with hKdef
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hbound_int : Integrable (K.indicator (fun y => ‖u y‖ * Cf)) volume :=
    MeasureTheory.IntegrableOn.integrable_indicator
      ((huli.integrableOn_isCompact hKc).norm.mul_const Cf) hKc.measurableSet
  have hbdd : ∀ (hh : ℝ), hh ≠ 0 → |hh| ≤ 1 → ∀ x,
      ‖u x * diffQuot i hh φ x‖ ≤ K.indicator (fun y => ‖u y‖ * Cf) x := by
    intro hh hhne hhh x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      have hx' : ‖x‖ ≤ R + 1 := by
        rw [hKdef, Metric.mem_closedBall, dist_zero_right] at hx; exact hx
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hbdd_in hh hhne hhh x hx') (abs_nonneg _)
    · rw [Set.indicator_of_notMem hx]
      have hx' : R + 1 < ‖x‖ := by
        rw [hKdef, Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx
      rw [hbdd_out hh hhh x hx', mul_zero, norm_zero]
  obtain ⟨C, hC0, del, hdel, hb⟩ := hlip.exists_lipschitz_const_of_compact hKc
  have hcpos : (0 : ℝ) < min del 1 / 2 := by
    have h1 : (0 : ℝ) < min del 1 := lt_min hdel one_pos
    linarith
  have hclt : min del 1 / 2 < del := by
    have h1 : min del 1 ≤ del := min_le_left _ _
    linarith
  set s : ℕ → ℝ := fun k => (min del 1 / 2) * (1 / ((k : ℝ) + 1)) with hsdef
  have hsne : ∀ k, s k ≠ 0 := by
    intro k
    have h2 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    simp only [hsdef]
    exact ne_of_gt (mul_pos hcpos h2)
  have hslt : ∀ k, |s k| < del := by
    intro k
    have h2 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h6 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have h4 : (0 : ℝ) < s k := by
      simp only [hsdef]; exact mul_pos hcpos h2
    rw [abs_of_pos h4]
    have h5 : s k ≤ min del 1 / 2 := by
      simp only [hsdef]
      calc (min del 1 / 2) * (1 / ((k : ℝ) + 1)) ≤ (min del 1 / 2) * 1 :=
            mul_le_mul_of_nonneg_left h3 (le_of_lt hcpos)
        _ = min del 1 / 2 := by ring
    linarith
  have hsone : ∀ k, |s k| ≤ 1 := by
    intro k
    have h2 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h6 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have h4 : (0 : ℝ) < s k := by
      simp only [hsdef]; exact mul_pos hcpos h2
    rw [abs_of_pos h4]
    have h5 : s k ≤ min del 1 / 2 := by
      simp only [hsdef]
      calc (min del 1 / 2) * (1 / ((k : ℝ) + 1)) ≤ (min del 1 / 2) * 1 :=
            mul_le_mul_of_nonneg_left h3 (le_of_lt hcpos)
        _ = min del 1 / 2 := by ring
    have h6 : min del 1 / 2 ≤ 1 := by
      have h7 : min del 1 ≤ 1 := min_le_right _ _
      linarith
    linarith
  have hstendsto : Filter.Tendsto s Filter.atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h1 : Filter.Tendsto (fun k : ℕ => (min del 1 / 2) * (1 / ((k : ℝ) + 1)))
          Filter.atTop (𝓝 ((min del 1 / 2) * 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (min del 1 / 2)
      simpa [hsdef] using h1
    · exact Filter.Eventually.of_forall hsne
  have hmeas1 : ∀ k : ℕ, AEStronglyMeasurable (fun x => u x * diffQuot i (s k) φ x) volume := by
    intro k
    have hcd : Continuous fun x : EuclideanSpace ℝ (Fin n) => diffQuot i (s k) φ x := by
      simp only [diffQuot, translate, shiftVec]
      exact (hφ.continuous.comp (continuous_id.add continuous_const)).sub hφ.continuous
        |>.div_const _
    exact (hcont.mul hcd).aestronglyMeasurable
  have hlim1 : Filter.Tendsto (fun k : ℕ => ∫ x, u x * diffQuot i (s k) φ x) Filter.atTop
      (𝓝 (∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))) := by
    refine tendsto_integral_of_dominated_convergence _ hmeas1 hbound_int
      (fun k => Filter.Eventually.of_forall (hbdd (s k) (hsne k) (hsone k))) ?_
    filter_upwards with x
    exact ((tendsto_diffQuot_nhdsNE (hφ.differentiable (by simp)).differentiableAt i).comp
      hstendsto).const_mul (u x)
  have hbdd2 : ∀ (hh : ℝ), hh ≠ 0 → |hh| < del → ∀ x,
      ‖diffQuotBack i hh u x * φ x‖ ≤ C * ‖φ x‖ := by
    intro hh hhne hhh x
    by_cases hx : x ∈ K
    · have h6 : |u x - u (translate i (-hh) x)| ≤ C * |hh| := by
        have h3 : ‖translate i (-hh) x - x‖ < del := by
          rw [← dist_eq_norm, dist_comm, translate_dist]
          simpa using hhh
        have h4 : |u (translate i (-hh) x) - u x| ≤ C * ‖translate i (-hh) x - x‖ :=
          hb x hx _ h3
        have h5 : ‖translate i (-hh) x - x‖ = |hh| := by
          rw [← dist_eq_norm, dist_comm, translate_dist, abs_neg]
        rw [h5] at h4
        rwa [abs_sub_comm]
      have h1 : |diffQuotBack i hh u x| ≤ C := by
        rw [diffQuotBack, abs_div, div_le_iff₀ (abs_pos.mpr hhne)]
        exact h6
      calc ‖diffQuotBack i hh u x * φ x‖ = |diffQuotBack i hh u x| * ‖φ x‖ := by
            rw [norm_mul, Real.norm_eq_abs]
        _ ≤ C * ‖φ x‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · have hx' : R + 1 < ‖x‖ := by
        rw [hKdef, Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx
      have hφx : φ x = 0 := hφzero x (by linarith)
      simp [hφx]
  have hmeas2 : ∀ k : ℕ, AEStronglyMeasurable (fun x => diffQuotBack i (s k) u x * φ x) volume := by
    intro k
    have hcd : Continuous fun x : EuclideanSpace ℝ (Fin n) => diffQuotBack i (s k) u x := by
      simp only [diffQuotBack, translate, shiftVec]
      exact (hcont.sub (hcont.comp (continuous_id.add continuous_const))).div_const _
    exact (hcd.mul hφ.continuous).aestronglyMeasurable
  have haeK : ∀ᵐ x ∂(volume.restrict K), DifferentiableAt ℝ u x := by
    have h1 : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R + 2))),
        DifferentiableAt ℝ u x :=
      lipschitzOn_ae_differentiableAt Metric.isOpen_ball (u := u)
        (hlip.lipschitzOn_ball 0 (by positivity))
    refine ae_mono ?_ h1
    rw [hKdef]
    refine Measure.restrict_mono (fun x hx => ?_) (le_refl volume)
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    linarith
  have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ K → DifferentiableAt ℝ u x :=
    (MeasureTheory.ae_restrict_iff' hKc.measurableSet).1 haeK
  have hlim2 : Filter.Tendsto (fun k : ℕ => ∫ x, diffQuotBack i (s k) u x * φ x) Filter.atTop
      (𝓝 (∫ x, g x * φ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => C * ‖φ x‖) hmeas2
      ((hφ.continuous.norm.integrable_of_hasCompactSupport hc.norm).const_mul C)
      (fun k => Filter.Eventually.of_forall (hbdd2 (s k) (hsne k) (hslt k))) ?_
    filter_upwards [hae] with x hxd
    by_cases hx : x ∈ K
    · exact ((tendsto_diffQuotBack_nhdsNE (hxd hx) i).comp hstendsto).mul_const (φ x)
    · have hx' : R + 1 < ‖x‖ := by
        rw [hKdef, Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx
      have hφx : φ x = 0 := hφzero x (by linarith)
      simp only [hφx, mul_zero]
      exact tendsto_const_nhds
  have hEq : ∀ k : ℕ, ∫ x, u x * diffQuot i (s k) φ x =
      -∫ x, diffQuotBack i (s k) u x * φ x := by
    intro k
    exact integral_diffQuot_mul huli hφ.continuous.locallyIntegrable i (hsne k) φ
      ⟨hφ, hc, Set.subset_univ _⟩
  refine tendsto_nhds_unique hlim1 ?_
  refine hlim2.neg.congr' ?_
  exact Filter.Eventually.of_forall fun k => (hEq k).symm

/-- **Lipschitz 函数的 `W^{1,∞}` 正则性**
（`corollary:ch05-Lipschitz-W1infty`）。

全局局部 Lipschitz 函数沿每个坐标方向的弱导数存在（具体形式见
`hasWeakDeriv_fderiv_of_lipschitzOn`）。 -/
theorem hasWeakDeriv_of_lipschitzOn {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ x : EuclideanSpace ℝ (Fin n), ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε, |u y - u z| ≤ C * ‖y - z‖) :
    ∀ i : Fin n, ∃ g, HasWeakDeriv u g i :=
  fun i => ⟨_, hasWeakDeriv_fderiv_of_lipschitzOn h i⟩

/-- **局部 Lipschitz ⇒ 一阶弱导数存在且局部本质有界**
（`theorem:ch05-W1infty局部刻画` 的 `⟸` 方向）。

设 `u` 在全空间上局部 Lipschitz 连续且局部可积。则存在一阶弱导数族
`g : Fin n → (ℝⁿ → ℝ)`，使每个 `g i` 是 `u` 沿 `eᵢ` 的弱导数，且 `g i` 在
每个紧集上几乎处处有界（即 `g i ∈ L^∞_loc`）。

**只证 `⟸`，名字里不再带 `iff`**：反向「弱导数局部本质有界 ⇒ `u` 本身
局部 Lipschitz」**为假**，故本陈述不能写成 `↔`。正确反例：

取 `n ≥ 1`、`x₀ ∈ ℝⁿ`、`u := 1_{x₀}`（单点指示函数）、`g := 0`。
因 `{x₀}` 是 Lebesgue 零测集，`u = 0` 几乎处处，故对一切
`φ ∈ C_c^∞(ℝⁿ)` 有 `∫ u ∂ᵢφ = 0 = -∫ g φ`，即 `g = 0` 是 `u` 沿每个方向的
弱导数，且 `|g| ≤ 0` 处处成立，故 `g` 局部本质有界。但 `u` 在 `x₀` 不连续：
`u x₀ = 1` 而 `x₀` 的任一去心邻域内的点都取 `0`；于是对任意 `C ≥ 0` 与任意
`ε > 0`，取 `y ≠ x₀`、`‖y - x₀‖ < ε` 且 `‖y - x₀‖ < 1/C`（`C > 0` 时），
得 `|u x₀ - u y| = 1 > C‖x₀ - y‖`，即 `u` 不局部 Lipschitz。

**双向版在哪**：把反向结论弱化为「存在局部 Lipschitz 的**代表元**」后，
双向刻画就是笔记的 `theorem:ch05-W1infty局部刻画`（`section-04.tex:918--1010`，
第 (2) 条给出代表元 `f̃` 与 `Lip(f̃|_B) ≤ ‖Df‖_{L^∞(W)}`）。它的 Lean 版本在
`Ch05/S04f_W1infty.lean`：`⟸` 是 `W1infty_local_part_one`、`⟹` 是
`W1infty_local_part_two`，载体都是 `extMemWkpOnLoc ⊤ 1 U`（局部弱导数），
底层为 `WeakDeriv/LipschitzOnRep.lean` 的
`extMemWkpOnLoc_exists_lipschitzOn_rep`。本文件这一条只覆盖 `⟸` 的**全空间**
`HasWeakDeriv` 形式。

**更精确的刻画**（含代表元、闭球上的 Lipschitz 常数、`extMemWkpOnLoc` 载体）
见 `Ch05/` 下的载体版本：`Ch05/S04f_W1infty.lean` 的 `W1infty_local_part_two`
（即笔记 `theorem:ch05-W1infty局部刻画` 的第 (2) 条），底层为
`WeakDeriv/LipschitzOnRep.lean` 的 `extMemWkpOnLoc_exists_lipschitzOn_rep`
与 `WeakDeriv/W1inftyFull.lean` 的 `extMemWkpOnLoc_exists_lipschitzOn_rep_ball`。

注意：本陈述用**全空间**的局部 Lipschitz 性，而不是「`u` 在 `U` 上 Lipschitz」。
后者不足：`HasWeakDeriv` 是全空间概念（试验函数可取支集在 `U` 之外），
反例见下方 `hasWeakDeriv_of_lipschitzOn` 的说明。 -/
theorem hasWeakDeriv_locallyBounded_of_locallyLip {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LocallyIntegrable u volume)
    (h : ∀ x : EuclideanSpace ℝ (Fin n), ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε, |u y - u z| ≤ C * ‖y - z‖) :
    ∃ g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, HasWeakDeriv u (g i) i) ∧
      (∀ i, ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
        ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict K), |g i x| ≤ C) := by
  refine ⟨fun i x => (fderiv ℝ u x) (EuclideanSpace.single i 1), fun i => ?_, fun i K hK => ?_⟩
  · exact hasWeakDeriv_fderiv_of_lipschitzOn h i
  · have hlip : LocallyLip u := h
    obtain ⟨C, hC0, del, hdel, hb⟩ := hlip.exists_lipschitz_const_of_compact hK
    refine ⟨C, ?_⟩
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hnorm : ‖fderiv ℝ u x‖ ≤ C := by
      refine norm_fderiv_le_of_lip' (𝕜 := ℝ) hC0 ?_
      filter_upwards [Metric.ball_mem_nhds x hdel] with y hy
      exact hb x hx y hy
    calc |(fderiv ℝ u x) (EuclideanSpace.single i 1)|
        = ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ u x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ u x‖ := by rw [PiLp.norm_single, norm_one, mul_one]
      _ ≤ C := hnorm

/-! `W^{k,∞}` 与 `C^{k-1,1}`：反例与可证方向

原定理 `memWkinfty_iff_contDiffOn_lipschitz` 断言 `MemWkpOn ⊤ k U u ↔`「`u` 在 `U` 上
几乎处处等于某个 `C^{k-1}` 且其 `k-1` 阶导数局部 Lipschitz 的函数」，**按字面为假**。
两处独立缺陷（各自给出反例）：

* `k = 0`：`U = Metric.ball 0 1 ⊆ ℝ`、`u x = 1/x`（`U` 外任取）、`v = u`。右端要求
  `ContDiffOn ℝ 0 v U`（即连续）与 `v` 在 `U` 上局部 Lipschitz，二者对 `1/x` 在
  `(0,1)` 上都成立，且 `v =ᵐ[volume.restrict U] v`；但 `u ∉ L^∞(U)`，而左端
  `MemWkpOn ⊤ 0 U u` 等价于 `MemLp u ⊤ (volume.restrict U)`，故左端为假。
* 右端只要求 `u =ᵐ[volume.restrict U] v`，而 `HasWeakDeriv` 是**全空间**概念
  （试验函数可以取支集在 `U` 之外），因此完全不能控制 `u` 在 `U` 外的取值。
  取 `U = Metric.ball 0 1 ⊆ ℝ`、`u = 1_{[2,3]}`（`u` 在 `U` 上恒为 `0`）、`v ≡ 0`：
  右端成立，但 `u = 1_{[2,3]}` 的弱导数是一阶跃测度而非函数，故左端不成立。

下面给出 (⟸) 方向的一个**可证**版本：把「`U` 上几乎处处相等」加强为全空间几乎处处相等，
并把「局部 Lipschitz」换成各阶迭代导数的整体有界性（由中值定理，后者蕴涵前者）。
反方向 (⟹)（`k` 阶弱导数本质有界 ⟹ `k-1` 阶导数 Lipschitz）需要迭代的
ACL/Rademacher 定理，本库目前没有，故不再陈述。 -/

/-- **迭代弱导数沿全空间几乎处处相等的传递**。

若 `u =ᵐ v`（全空间）且 `v` 光滑，则对每个非空多指标 `is`，`iterDeriv v is` 也是 `u`
的 `is` 阶迭代弱导数。证明沿列表归纳：单指标情形把 `v` 的弱导数用 `HasWeakDeriv.congr`
搬到 `u` 上；多指标情形取链条中间的 `iterDeriv v (j :: rest)` 作见证。 -/
theorem hasWeakDerivMulti_iterDeriv_of_ae_eq {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (huv : u =ᵐ[volume] v) (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v) :
    ∀ is : MultiIndex n, is ≠ [] → HasWeakDerivMulti u is (iterDeriv v is) := by
  intro is
  induction is with
  | nil => intro h; exact absurd rfl h
  | cons i rest ih =>
      intro _
      cases rest with
      | nil =>
          refine ⟨u, rfl, ?_⟩
          have h1 : HasWeakDeriv v (iterDeriv v [i]) i :=
            hasWeakDeriv_of_contDiff (contDiff_iterDeriv hv []) i
          exact h1.congr huv.symm (Filter.EventuallyEq.refl _ _)
      | cons j rest' =>
          refine ⟨iterDeriv v (j :: rest'), ih (by simp), ?_⟩
          exact hasWeakDeriv_of_contDiff (contDiff_iterDeriv hv (j :: rest')) i

/-- **`W^{k,∞}(U)` 的充分条件**（原 `memWkinfty_iff_contDiffOn_lipschitz` 的可证方向）。

设 `volume U < ∞`，`u` 在全空间几乎处处等于光滑函数 `v`，且 `v` 的各阶（不超过 `k` 阶）
迭代导数在全空间有界，则 `u ∈ W^{k,∞}(U)`。

证明：对每个 `|α| ≤ k` 取 `g = iterDeriv v α`，由
`hasWeakDerivMulti_iterDeriv_of_ae_eq` 它是 `u` 的迭代弱导数，由整体有界性得
`MemLp g ⊤ (volume.restrict U)`（`MemLp.of_bound`，需要 `volume U < ∞`）。 -/
theorem memWkpOn_of_ae_eq_contDiff_bounded {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUfin : volume U < ⊤) {k : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (huv : u =ᵐ[volume] v) (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v)
    (hb : ∀ α : MultiIndex n, α.length ≤ k → ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      |iterDeriv v α x| ≤ C) :
    MemWkpOn ⊤ k U u := by
  haveI : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hUfin⟩
  have hbdd : ∀ α : MultiIndex n, α.length ≤ k → ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict U),
      ‖iterDeriv v α x‖ ≤ C := by
    intro α hα
    obtain ⟨C, hC⟩ := hb α hα
    exact ⟨C, Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x⟩
  intro is his
  by_cases hnil : is = []
  · subst hnil
    obtain ⟨C, hC⟩ := hbdd [] (by simp)
    refine ⟨u, rfl, ?_⟩
    refine MemLp.of_bound ?_ C ?_
    · exact hv.continuous.aestronglyMeasurable.congr
        (MeasureTheory.ae_mono Measure.restrict_le_self huv.symm)
    · filter_upwards [hC, MeasureTheory.ae_mono Measure.restrict_le_self huv] with x hCx hx
      rw [hx]
      simpa using hCx
  · refine ⟨iterDeriv v is, hasWeakDerivMulti_iterDeriv_of_ae_eq huv hv is hnil, ?_⟩
    obtain ⟨C, hC⟩ := hbdd is his
    exact MemLp.of_bound (contDiff_iterDeriv hv is).continuous.aestronglyMeasurable C hC
end LeanProject.PDE
