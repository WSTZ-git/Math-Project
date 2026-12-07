import MathNote.PDE.Extension.ExtensionBricks
import MathNote.PDE.Ch05.S00_Carrier

/-!
# 第 5 章 §4 差商与扩张定理

对应 LaTeX：`LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/Chapter-05/section-04.tex`
（3382 行，`\label{section:ch05-延拓}`）。

本文件是 §4 的**逐句忠实形式化**入口。本轮聚焦 §4.2「扩张定理」的关键前置：
`lemma:ch05-高阶反射`（L1941–2143）的**定量 `L^p` 估计**。该估计是
`theorem:ch05-扩张定理`（L2508–2918）第 (iii) 条
`‖E_k u‖_{W^{k,p}(ℝⁿ)} ≤ C‖u‖_{W^{k,p}(U)}` 的必需砖块，而旧代码
（`Extension/Extension.lean`、`Extension/ExtensionExists.lean`）从未给出它：
`exists_reflectHalfSpace_memWkp` 只给归属，不给常数。

## 环境清单

| # | LaTeX `\label` | 行 | Lean 声明 | 状态 |
|---|---|---|---|---|
| 1 | `definition:ch05-差商` | 10–175 | `diffQuot`（`DifferenceQuotient/DifferenceQuotient.lean:117`） | ✅ 逐字对应；已有，本文件不重复声明 |
| 2 | `proposition:紧集平移与紧参数平移集` | 176–243 | `isCompact_minkowskiSum`(:43)、`isCompact_translate_of_isCompact`(:51)、`isCompact_iUnion_segments`(:58)（`DifferenceQuotient/TranslateCompact.lean`） | ✅ 逐字对应 |
| 3 | `proposition:开集内部小幅平移后仍在原本开集中` | 244–365 | `exists_segments_subset_of_isCompact_subset_open`(:83)、`exists_translate_subset_of_isCompact_subset_open`(:110)（同上） | ✅（`δ` 用 `cthickening δ (closure V) ⊆ U` 刻画） |
| 4 | `theorem:ch05-差商的分部积分公式` | 366–398 | `integral_diffQuot_mul`(`DifferenceQuotient.lean:200`) | ✅（全空间 `L¹_loc` 形式，比笔记的 `L¹_loc(U)` + `spt v ⋐ U` 更强） |
| 5 | `theorem:ch05-差商弱导数` | 399–748 | `memW1p_of_diffQuot_bounded`(`DifferenceQuotient/DifferenceQuotientW1p.lean:322`) | ⚠ 载体修正（B 类，见偏离清单）；(i) 的定量估计 `‖D^h u‖ ≤ n‖Du‖` 仍缺 |
| 6 | `proposition:ch05-平直边界附近的切向差商估计` | 749–917 | `tangential_diffQuot_estimate_note`（`Ch05/S04g_DiffQuot.lean:164`，按笔记陈述的真证明）；旧版（把要证的 `L^p` 估计当假设）已改名 `tangential_diffQuot_estimate_of_bound` | ✅ 按笔记陈述 |
| 7 | `theorem:ch05-W1infty局部刻画` | 918–1010 | `hasWeakDeriv_locallyBounded_of_locallyLip`（只有 (1)）；(2) 的局部层版本 `extMemWkpOnLoc_exists_lipschitzOn_rep` | 部分 |
| 8 | `corollary:ch05-Lipschitz-W1infty` | 1011–1106 | `hasWeakDeriv_of_lipschitzOn`、`memWkpOn_of_locallyLip`、`eLpNorm_fderiv_le_of_lipschitzOn`（`Extension/W1inftyNorm.lean`） | 部分（缺「`U` 上 Lipschitz ⟹ `W^{1,∞}(U)`」整体陈述） |
| 9 | `corollary:ch05-Wkinfty代表元` | 1107–1405 | `memWkpOn_of_ck_lipschitz`（只有 `⟸`） | 部分 |
| 10 | `lemma:ch05-片状Wkp` | 1406–1940 | `memWkpOn_patch` | ⚠ 严重弱化（只是限制到子集），未补齐 |
| 11 | `lemma:ch05-高阶反射` | 1941–2143 | **本文件新增**：`ext_exists_reflectHalfSpace_memWkp_norm`（定量主定理）、`extJetENorm_reflFamily_le`、`ext_eLpNorm_reflFamily_le`、`ext_eLpNorm_comp_extShear_le`、`ext_map_extShear_restrict_neg`；基础（存在性）`exists_reflectHalfSpace_memWkp`（`Extension.lean:3072`） | ✅ 半空间模型的**定量**估计（显式常数）；⚠ 球 `B` 版本与 `C^{k-1}` 正则性见偏离清单 |
| 12 | `lemma:ch05-边界拉直覆盖` | 2144–2507 | `exists_boundaryFlatteningCover`、`ext_exists_boundaryFlatteningCover_data`、`GraphFlatten.ext_det_fderiv_extGraphFlatten`（`|det DΦ|=1`）、`ext_exists_open_between_of_isCompact_subset_open` | 部分（缺目标球与 `Φ_i(W_i∩∂U)=B^0`） |
| 13 | `theorem:ch05-扩张定理` | 2508–2918 | `extension_exists`（`Extension/ExtensionExists.lean:414`，`k=1`、存在性、无范数估计） | ⚠ **定量估计未证成**（逐条缺口见文末） |
| 14 | `theorem:ch05-W1infty刻画` | 2919–3078 | `memWkpOn_of_locallyLip`（只有 `⟸`） | 部分 |
| 15 | `corollary:ch05-Wkinfty刻画` | 3079–3381 | `memWkpOn_of_ck_lipschitz`（只有 `⟸`） | 部分 |

## 本轮新增内容的对应关系（#11 的定量部分）

LaTeX: `lemma:ch05-高阶反射`（`section-04.tex` 第 2299–2343 行，`\textbf{Step 4}`）：

```
‖D^α ū‖_{L^p(B⁻)} ≤ (∑_{j=1}^{k+1} |c_j| j^{1/p}) ‖D^α u‖_{L^p(B⁺)},
C := 1 + ∑_{j=1}^{k+1} |c_j| j^{1/p}.
```

Lean 的对应（`H = {0 ≤ x_t}`，半空间模型；`Fin (m+1)` 编号即笔记的 `j = 1,…,k+1`）：

* `ext_map_extShear_restrict_neg`：`map (extShear a) (volume|_{x_t<0}) = a⁻¹ • volume|_{0<x_t}`，
  即笔记「变量替换 `y'=x'`、`y_n=-x_n/j`，`dx_n = j dy_n`」（第 2105–2113 行）；
* `ext_eLpNorm_comp_extShear_le`：单项换元 `‖w∘A_a‖_{L^p(x_t<0)} ≤ (a⁻¹)^{1/p}‖w‖_{L^p(0<x_t)}`；
* `ext_eLpNorm_reflFamily_le`：反射族逐多指标估计，常数 `1 + ∑_j|c_j|(j+1)^{1/p}`
  （第 2115–2127 行；注意本文件用 `(j+1)` 是因为 `Fin (m+1)` 从 0 编号，与笔记的 `j` 平移一位）；
* `extJetENorm_reflFamily_le`：把逐多指标估计按 `|α| ≤ k` 求和（第 2122–2127 行「将对 `|α|≤k` 的估计相加」）；
* `ext_exists_reflectHalfSpace_memWkp_norm`：`∃ c, ∃ ū ∈ W^{m+1,p}(ℝⁿ), ū|_H = u ∧
  ‖ū‖_{W^{m+1,p}(ℝⁿ)} ≤ (1+∑_j|c_j|(j+1)^{1/p}) ‖u‖_{W^{m+1,p}(H)}`（第 1971–1976 行
  `eq:ch05-反射估计`）。

## 偏离清单（FIDELITY §六）

1. **⚠（#11，载体）半空间代替球。** 笔记 `lemma:ch05-高阶反射` 在球
   `B = B(0,r)` 上陈述（`B^± = B ∩ {±x_n>0}`），要求 `ū ∈ C^{k-1}(B)`、`ū|_{B^±} ∈ C^k(B^±)`。
   本文件的形式化载体是**半空间** `H = {0 ≤ x_t}`，理由是库中已有的
   `exists_reflectHalfSpace_memWkp` 就取这个载体，且 `eq:ch05-反射估计`（第 1971–1976 行）
   的证明只用 `H` 上的积分与 `x' ↦ -x_n/(j+1)` 换元，与 `B` 的半径无关。
   从 `H` 版本到 `B` 版本需再把 `ū` 限制到球并验证 `W^{k,p}(B)` 归属；该搬运（笔记
   `\textbf{Step 4}` 用 `lemma:ch05-片状Wkp` 的那一步）尚未做，属剩余缺口。
2. **⚠（#11，正则性）`C^{k-1}` 部分未做。** 笔记第 2026–2082 行（`\textbf{Step 3}`）用归纳法
   证明 `ū ∈ C^{k-1}(B)`：逐阶求导、在 `B^0` 上用差分中值定理证偏导数存在且连续。
   本文件只补 `W^{k,p}` 的**定量**估计（第 1971–1976 行），未证 `C^{k-1}` 正则性。
   理由：该部分与 `W^{k,p}` 范数估计的证明相互独立（笔记自己也把它单列为 Step 3），
   且不影响 `theorem:ch05-扩张定理` 的 `L^p` 估计（Step 2 只用 `W^{k,p}` 与 `L^p` 界）。
3. **⚠（#11，常数形式）** 笔记写 `C = C(k,n,p)`（存在性形式），本文件给**显式**常数
   `C = 1 + ∑_{j<k+1} |c_j| (j+1)^{1/p}`，其中 `c` 是 Vandermonde 方程组
   `∑_j c_j (-1/(j+1))^m = 1`（`m = 0,…,k`）的唯一解（`ext_existsUnique_reflectCoeff`）。
   这与笔记第 2125 行逐字一致；显式常数比「存在 `C`」强，故仅为形式差异。
4. **⚠（#5，陈述层，B 类）** 笔记断言 (ii) 的结论是 `u ∈ W^{1,p}(V)` 且
   `‖Du‖_{L^p(V)} ≤ C`（局部弱导数）。旧代码 `memW1p_of_diffQuot_bounded` 把弱导数
   限制在 `TestFunction V`（即笔记的局部语义）；若按字面译为**全空间**
   `HasWeakDeriv` 则为**假**，反例见 `DifferenceQuotientW1p.lean` 模块 docstring
   （`n=1`、`U=(0,1)`、`u = 1_U`、`C=0`）。本节要求的载体
   `extMemWkpOnLoc`（局部弱导数）与笔记语义一致，但把旧定理改写到该载体、
   并补上 (i) 的定量估计 `‖D^h u‖_{L^p(V)} ≤ n‖Du‖_{L^p(U)}`，本轮未做。
5. **⚠（#10）** 见环境清单：旧同名定理（把结论换成了假设）已改名 `tangential_diffQuot_estimate_of_bound`，它不是本环境的对应声明（对应声明见 `Ch05/S04g_DiffQuot.lean:164` 的 `tangential_diffQuot_estimate_note`）；
   `memWkpOn_patch` 只是「全局 `W^{k,p}` 限制到子集」，与笔记的「分片 `W^{k,p}` 拼接」
   不是同一命题。二者均需重做，本轮未动。
6. **⚠（#12）** `ext_exists_boundaryFlatteningCover_data` 给的是 `Ψ_i '' (U ∩ V_i) =
   target ∩ {0 < y_t}`；笔记要求的「目标球 `B(0,r_i)`」与 `Φ_i(W_i ∩ ∂U) = B^0(0,r_i)`
   未组装。`|det DΦ_i| = 1` 在 `GraphFlatten.lean` 中已有
   （`ext_det_fderiv_extGraphFlatten`，针对图拉平映射）。
7. **⚠（#13）** 定量估计未证成，缺口逐条列在文末。
8. **⚠（#11、#13 的载体：MemWkpOn vs extMemWkpOnLoc）** 本文件的定量估计（以及库中既有的
   exists_reflectHalfSpace_memWkp）使用的载体是 MemWkpOn p k Ω u（**全空间**弱导数）；
   而笔记 §4 的 W^{k,p}(U) 是「U 上的函数 + **局部**弱导数」，正确载体是
   extMemWkpOnLoc p k Ω u（WeakDeriv/WeakDerivOn.lean:364）。二者的差别不是记号问题：
   MemWkpOn 要求弱导数恒等式对**一切** φ ∈ C_c^∞(ℝⁿ) 成立，对边界附近的函数更强。
   本文件未能改用正确载体的原因是：半空间反射的整个证明链
   （msV 相容导数族、ext_hasWeakDeriv_reflFamily、半空间分部积分
   ext_integral_halfspace_eq_neg）都建立在 HasWeakDeriv（全空间）上；
   若要按 extMemWkpOnLoc 重做，需要把「弱导数」换成 extHasWeakDerivOn、
   把分部积分换成 extHasWeakDerivMultiOn.integral_eq（对   support φ ⊆ H 的试验函数），
   并重新验证 extReflFamily 的每条估计。这与第 3 节的定量估计本身独立，
   是**下一轮必须先做的一步**（否则 #13 的陈述不满足「载体与笔记一致」）。
   注意 extMemWkpOnLoc.of_memWkpOn 只给 MemWkpOn → extMemWkpOnLoc，反向不真
   （WeakDerivOn.lean:362 的注释），所以不能靠它把本文件的结论搬过去。
-/

open MeasureTheory
open scoped Topology ENNReal Pointwise

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 剪切映射把下半空间映到上半空间：测度像的显式计算

这是 `lemma:ch05-高阶反射` 的定量 `L^p` 估计的核心换元公式。`extShear a`
（`a > 0`）把 `{x_t < 0}` 双射到 `{0 < x_t}`，Jacobi 行列式绝对值为 `a`，
故 `Measure.map (extShear a) (volume.restrict {x_t < 0}) = a⁻¹ • volume.restrict {0 < x_t}`。 -/

/-- **剪切映射的测度像**：`a > 0` 时
`map (extShear a) (volume|_{x_t<0}) = ofReal a⁻¹ • (volume|_{0<x_t})`。 -/
theorem ext_map_extShear_restrict_neg [NeZero n] {a : ℝ} (ha : 0 < a) :
    Measure.map (extShear a) (volume.restrict {x : EuclideanSpace ℝ (Fin n)
        | x (lastCoord (n := n)) < 0})
      = ENNReal.ofReal a⁻¹ • volume.restrict {x : EuclideanSpace ℝ (Fin n)
        | 0 < x (lastCoord (n := n))} := by
  classical
  have ha0 : a ≠ 0 := ha.ne'
  set A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := extShearEquiv ha0 with hAdef
  have hAfun : (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = extShear a := rfl
  have hAmeas : Measurable (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurable
  have hdet : LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    (LinearEquiv.isUnit_det' A).ne_zero
  have hdetval : LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) = -a := by
    rw [hAdef]
    exact extShear_det (n := n) a
  have hmap : Measure.map (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) volume
      = ENNReal.ofReal |(-a)⁻¹| • volume := by
    have h0 := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) hdet
    rw [hdetval] at h0
    exact h0
  have hH : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hpre : (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹'
      {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}
      = {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0} := by
    ext x
    have hx : (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = extShear a x := rfl
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hx, extShear_self_coord]
    constructor
    · intro h
      by_contra hc
      have hc' : 0 ≤ x (lastCoord (n := n)) := le_of_not_gt hc
      have h2 : -a * x (lastCoord (n := n)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hc'
      linarith
    · intro h
      exact mul_pos_of_neg_of_neg (by linarith) h
  have habs : |(-a)⁻¹| = a⁻¹ := by rw [abs_inv, abs_neg, abs_of_pos ha]
  have h1 : Measure.map (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (volume.restrict ((A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹'
        {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}))
      = (Measure.map (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) volume).restrict
        {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} :=
    (Measure.restrict_map hAmeas hH).symm
  calc Measure.map (extShear a) (volume.restrict {x : EuclideanSpace ℝ (Fin n)
        | x (lastCoord (n := n)) < 0})
      = Measure.map (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          (volume.restrict ((A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹'
            {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))})) := by
        rw [hpre]; rfl
    _ = (Measure.map (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) volume).restrict
          {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} := h1
    _ = (ENNReal.ofReal |(-a)⁻¹| • (volume : Measure (EuclideanSpace ℝ (Fin n)))).restrict
          {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} := by rw [hmap]
    _ = ENNReal.ofReal a⁻¹ • volume.restrict {x : EuclideanSpace ℝ (Fin n)
          | 0 < x (lastCoord (n := n))} := by rw [Measure.restrict_smul, habs]


/-! ## 2. 剪切换元的 `L^p` 定量估计

`lemma:ch05-高阶反射` 的反射公式在 `B⁻` 上为
`ū(x) = ∑_j c_j u(x', -x_n/j)`；作变量替换 `y' = x'`、`y_n = -x_n/j`
（即 `x = A_j y`，`A_j = extShear (1/(j+1))`）后 Jacobi 行列式的绝对值为 `j`，
故每一项的 `L^p` 范数放大 `j^{1/p}`。这正是 `lemma:ch05-高阶反射`（`section-04.tex` 第 2321–2337 行）的计算。 -/


/-- **测度缩放下 `eLpNorm` 的定量估计**（`p = ∞` 与 `p < ∞` 统一写法）。

`c ≠ 0` 时 `‖f‖_{Lᵖ(c·μ)} ≤ c^{1/p} ‖f‖_{Lᵖ(μ)}`；`p = ∞` 时右端系数为
`c^0 = 1`（`eLpNormEssSup` 对非零倍测度不变），故公式统一。 -/
theorem ext_eLpNorm_smul_measure_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) {c : ℝ≥0∞} (hc : c ≠ 0)
    (hctop : c ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p (c • μ) ≤ c ^ (1 / p).toReal * eLpNorm f p μ := by
  rcases eq_or_ne p ⊤ with hp | hp
  · subst hp
    rw [eLpNorm_exponent_top (hf.smul_measure c), eLpNorm_exponent_top hf,
      eLpNormEssSup_ennreal_smul_measure hc]
    simp
  · rw [eLpNorm_smul_measure_of_ne_top hp f c hf]
    exact le_of_eq (smul_eq_mul _ _)

/-- **剪切换元的 `eLpNorm` 估计**（半空间版，`a > 0`）：
`‖w ∘ A_a‖_{Lᵖ(x_t<0)} ≤ (a⁻¹)^{1/p} ‖w‖_{Lᵖ(0<x_t)}`。

对应 `lemma:ch05-高阶反射`（`section-04.tex` 第 2321–2331 行）的变量替换（`|det DA_a| = a`）。 -/
theorem ext_eLpNorm_comp_extShear_le [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {a : ℝ} (ha : 0 < a) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : MemLp w p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
      | 0 < x (lastCoord (n := n))})) :
    eLpNorm (fun x => w (extShear a x)) p
        (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0})
      ≤ (ENNReal.ofReal a⁻¹) ^ (1 / p).toReal *
        eLpNorm w p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
          | 0 < x (lastCoord (n := n))}) := by
  have hmap := ext_map_extShear_restrict_neg (n := n) ha
  have hwmap : AEStronglyMeasurable w
      (Measure.map (extShear a) (volume.restrict {x : EuclideanSpace ℝ (Fin n)
        | x (lastCoord (n := n)) < 0})) := by
    rw [hmap]
    exact hw.aestronglyMeasurable.smul_measure _
  have hmeas : AEMeasurable (extShear a) (volume.restrict {x : EuclideanSpace ℝ (Fin n)
      | x (lastCoord (n := n)) < 0}) :=
    (extShear a).continuous.measurable.aemeasurable
  have h1 : eLpNorm (fun x => w (extShear a x)) p
      (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0})
      = eLpNorm w p (Measure.map (extShear a) (volume.restrict
          {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0})) :=
    (eLpNorm_map_measure hwmap hmeas).symm
  rw [h1, hmap]
  exact ext_eLpNorm_smul_measure_le (n := n) hp1
    (by positivity : ENNReal.ofReal a⁻¹ ≠ 0) ENNReal.ofReal_ne_top
    hw.aestronglyMeasurable

/-! ## 3. 反射族的定量 `L^p` 估计（`lemma:ch05-高阶反射` 的核心估计）

`extReflFamily m c g is` 在上半空间等于 `g is`、在下半空间等于
`∑_j c_j (-1/(j+1))^{a(is)} · (g is) ∘ A_j`。用上节的换元估计逐项放大，
即得 `lemma:ch05-高阶反射`（`section-04.tex` 第 2299–2343 行）的估计

`‖D^α ū‖_{L^p(B)} ≤ (1 + ∑_j |c_j| j^{1/p}) ‖D^α u‖_{L^p(B^+)}`

（把 `j` 换成 `j+1` 只是指标平移；本文件按 Lean 的 `Fin (m+1)` 编号，
第 `j` 个镜像点为 `x' ↦ -x_n/(j+1)`，故常数中为 `(j+1)^{1/p}`）。 -/

/-- **反射候选族的定量 `L^p` 估计**（对应 `lemma:ch05-高阶反射`，`section-04.tex` 第 2299–2343 行）。

`MemLp (g is) p (volume.restrict {0 ≤ x_t})` 时
```
‖extReflFamily m c g is‖_{Lᵖ(ℝⁿ)}
  ≤ (1 + ∑_{j< m+1} |c_j| (j+1)^{1/p}) ‖g is‖_{Lᵖ({0 ≤ x_t})}.
```
常数只依赖于 `m, p`（只与 `|c_j|` 有关，与 `g` 无关）。 -/
theorem ext_eLpNorm_reflFamily_le [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p)
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ} {is : MultiIndex n}
    (hg : MemLp (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
      | 0 ≤ x (lastCoord (n := n))})) :
    eLpNorm (extReflFamily m c g is) p volume
      ≤ ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |c j| * ((j : ℝ) + 1) ^ (1 / p.toReal)) *
        eLpNorm (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
          | 0 ≤ x (lastCoord (n := n))}) := by
  classical
  have hHmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin n)
      | 0 ≤ x (lastCoord (n := n))} :=
    measurableSet_le measurable_const (by fun_prop)
  have hHcmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin n)
      | x (lastCoord (n := n)) < 0} := measurableSet_lt (by fun_prop) measurable_const
  have hg' : MemLp (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
      | 0 < x (lastCoord (n := n))}) := by
    rw [← ext_restrict_le_lt]
    exact hg
  -- ① 上支：反射族与 `g is` 在 `H` 上逐点相等
  have hup : eLpNorm (extReflFamily m c g is) p
      (volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))})
      = eLpNorm (g is) p
        (volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))}) :=
    eLpNorm_congr_ae (by
      filter_upwards [ae_restrict_mem hHmeas] with x hx
      simp only [extReflFamily, if_pos hx])
  -- ② 下支：逐项估计
  have hterm : ∀ j : Fin (m + 1),
      eLpNorm (fun x => extReflCoeff c is j * g is (extShear (((j : ℝ) + 1)⁻¹) x)) p
        (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0})
      ≤ ENNReal.ofReal |c j| * ENNReal.ofReal (((j : ℝ) + 1) ^ (1 / p.toReal)) *
        eLpNorm (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
          | 0 ≤ x (lastCoord (n := n))}) := by
    intro j
    have ha : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := by positivity
    have hcoeff : ENNReal.ofReal |extReflCoeff c is j| ≤ ENNReal.ofReal |c j| := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : |(-(((j : ℝ) + 1)⁻¹)) ^ (is.count (lastCoord (n := n)))| ≤ 1 := by
        rw [abs_pow, abs_neg,
          abs_of_pos (by positivity : (0 : ℝ) < ((j : ℝ) + 1)⁻¹)]
        refine pow_le_one₀ (by positivity) ?_
        rw [inv_le_one₀ (by linarith)]
        linarith
      rw [extReflCoeff, abs_mul]
      calc |c j| * |(-(((j : ℝ) + 1)⁻¹)) ^ (is.count (lastCoord (n := n)))|
          ≤ |c j| * 1 := by gcongr
        _ = |c j| := mul_one _
    have hshear := ext_eLpNorm_comp_extShear_le (n := n) (p := p) hp1 ha hg'
    rw [inv_inv] at hshear
    have hexp1 : (1 / p).toReal = 1 / p.toReal := by
      rw [one_div, ENNReal.toReal_inv, one_div]
    have hrewrite : (ENNReal.ofReal ((j : ℝ) + 1)) ^ (1 / p).toReal
        = ENNReal.ofReal (((j : ℝ) + 1) ^ (1 / p.toReal)) := by
      rw [hexp1, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    have hswap : eLpNorm (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
        | 0 < x (lastCoord (n := n))})
        = eLpNorm (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
          | 0 ≤ x (lastCoord (n := n))}) := by
      rw [← ext_restrict_le_lt]
    have hsmul : (fun x => extReflCoeff c is j * g is (extShear (((j : ℝ) + 1)⁻¹) x))
        = (extReflCoeff c is j) • (fun x => g is (extShear (((j : ℝ) + 1)⁻¹) x)) := rfl
    rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
    calc ENNReal.ofReal |extReflCoeff c is j| *
          eLpNorm (fun x => g is (extShear (((j : ℝ) + 1)⁻¹) x)) p
            (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0})
        ≤ ENNReal.ofReal |c j| *
            ((ENNReal.ofReal ((j : ℝ) + 1)) ^ (1 / p).toReal *
              eLpNorm (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
                | 0 < x (lastCoord (n := n))})) := by
          exact mul_le_mul' hcoeff hshear
      _ = ENNReal.ofReal |c j| * (ENNReal.ofReal (((j : ℝ) + 1) ^ (1 / p.toReal)) *
            eLpNorm (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
              | 0 ≤ x (lastCoord (n := n))})) := by
          rw [hrewrite, hswap]
      _ = ENNReal.ofReal |c j| * ENNReal.ofReal (((j : ℝ) + 1) ^ (1 / p.toReal)) *
            eLpNorm (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
              | 0 ≤ x (lastCoord (n := n))}) := by ring
  -- ③ 下支：反射族展开为有限和
  have hlow : eLpNorm (extReflFamily m c g is) p
      (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0})
      ≤ ∑ j : Fin (m + 1), ENNReal.ofReal |c j| *
          ENNReal.ofReal (((j : ℝ) + 1) ^ (1 / p.toReal)) *
          eLpNorm (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
            | 0 ≤ x (lastCoord (n := n))}) := by
    have hexp : eLpNorm (extReflFamily m c g is) p
        (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0})
        = eLpNorm (fun x => ∑ j : Fin (m + 1),
            extReflCoeff c is j * g is (extShear (((j : ℝ) + 1)⁻¹) x)) p
          (volume.restrict {x : EuclideanSpace ℝ (Fin n)
            | x (lastCoord (n := n)) < 0}) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem hHcmeas] with x hx
      rw [ext_extReflFamily_apply]
      exact if_neg (not_le.mpr hx)
    rw [hexp]
    calc eLpNorm (fun x => ∑ j : Fin (m + 1),
            extReflCoeff c is j * g is (extShear (((j : ℝ) + 1)⁻¹) x)) p
          (volume.restrict {x : EuclideanSpace ℝ (Fin n)
            | x (lastCoord (n := n)) < 0})
        ≤ ∑ j : Fin (m + 1),
            eLpNorm (fun x => extReflCoeff c is j * g is (extShear (((j : ℝ) + 1)⁻¹) x)) p
              (volume.restrict {x : EuclideanSpace ℝ (Fin n)
                | x (lastCoord (n := n)) < 0}) := by
          have hsum_fun : (∑ i : Fin (m + 1), (fun x =>
              extReflCoeff c is i * g is (extShear (((i : ℝ) + 1)⁻¹) x)))
              = (fun x => ∑ i : Fin (m + 1),
                extReflCoeff c is i * g is (extShear (((i : ℝ) + 1)⁻¹) x)) := by
            funext x
            simp only [Finset.sum_apply]
          have h := eLpNorm_sum_le (p := p) (μ := volume.restrict
            {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0})
            (s := Finset.univ)
            (f := fun j : Fin (m + 1) => fun x =>
              extReflCoeff c is j * g is (extShear (((j : ℝ) + 1)⁻¹) x)) hp1
          rwa [hsum_fun] at h
      _ ≤ ∑ j : Fin (m + 1), ENNReal.ofReal |c j| *
            ENNReal.ofReal (((j : ℝ) + 1) ^ (1 / p.toReal)) *
            eLpNorm (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
              | 0 ≤ x (lastCoord (n := n))}) :=
          Finset.sum_le_sum (fun j _ => hterm j)
  -- ④ 拼接两个半空间
  have hsplit : eLpNorm (extReflFamily m c g is) p volume
      ≤ eLpNorm (extReflFamily m c g is) p
          (volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))})
        + eLpNorm (extReflFamily m c g is) p
          (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0}) := by
    have hfun : (extReflFamily m c g is)
        = ({x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))}).indicator
            (extReflFamily m c g is)
          + ({x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0}).indicator
            (extReflFamily m c g is) := by
      funext x
      by_cases hx : 0 ≤ x (lastCoord (n := n))
      · rw [Pi.add_apply,
          Set.indicator_of_mem (show x ∈ {x : EuclideanSpace ℝ (Fin n)
            | 0 ≤ x (lastCoord (n := n))} from hx),
          Set.indicator_of_notMem (by simp [hx]), add_zero]
      · rw [Pi.add_apply,
          Set.indicator_of_notMem (show x ∉ {x : EuclideanSpace ℝ (Fin n)
            | 0 ≤ x (lastCoord (n := n))} from hx),
          Set.indicator_of_mem (by simpa using not_le.mp hx), zero_add]
    have hcongr : eLpNorm (extReflFamily m c g is) p volume
        = eLpNorm (({x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))}).indicator
            (extReflFamily m c g is)
          + ({x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0}).indicator
            (extReflFamily m c g is)) p volume :=
      eLpNorm_congr_ae (Filter.Eventually.of_forall (congrFun hfun))
    rw [hcongr]
    calc eLpNorm (({x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))}).indicator
            (extReflFamily m c g is)
          + ({x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0}).indicator
            (extReflFamily m c g is)) p volume
        ≤ eLpNorm (({x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))}).indicator
            (extReflFamily m c g is)) p volume
          + eLpNorm (({x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0}).indicator
            (extReflFamily m c g is)) p volume := eLpNorm_add_le hp1
      _ = eLpNorm (extReflFamily m c g is) p
            (volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))})
          + eLpNorm (extReflFamily m c g is) p
            (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0}) := by
          rw [eLpNorm_indicator_eq_eLpNorm_restrict hHmeas.nullMeasurableSet,
            eLpNorm_indicator_eq_eLpNorm_restrict hHcmeas.nullMeasurableSet]
  -- ⑤ 常数汇总
  have hsum_eq : ∑ j : Fin (m + 1), ENNReal.ofReal |c j| *
        ENNReal.ofReal (((j : ℝ) + 1) ^ (1 / p.toReal)) *
        eLpNorm (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
          | 0 ≤ x (lastCoord (n := n))})
      = (∑ j : Fin (m + 1), ENNReal.ofReal |c j| *
          ENNReal.ofReal (((j : ℝ) + 1) ^ (1 / p.toReal))) *
        eLpNorm (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
          | 0 ≤ x (lastCoord (n := n))}) := by
    rw [Finset.sum_mul]
  have hconst : (1 : ℝ≥0∞) + ∑ j : Fin (m + 1), ENNReal.ofReal |c j| *
        ENNReal.ofReal (((j : ℝ) + 1) ^ (1 / p.toReal))
      = ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |c j| *
          ((j : ℝ) + 1) ^ (1 / p.toReal)) := by
    have hnonneg : ∀ j : Fin (m + 1), 0 ≤ |c j| * ((j : ℝ) + 1) ^ (1 / p.toReal) :=
      fun j => by positivity
    rw [ENNReal.ofReal_add (by positivity)
      (Finset.sum_nonneg (fun j _ => hnonneg j)), ENNReal.ofReal_one]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hnonneg j)]
    exact Finset.sum_congr rfl (fun j _ => by
      rw [ENNReal.ofReal_mul (abs_nonneg _)])
  calc eLpNorm (extReflFamily m c g is) p volume
      ≤ eLpNorm (extReflFamily m c g is) p
          (volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))})
        + eLpNorm (extReflFamily m c g is) p
          (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0}) := hsplit
    _ ≤ eLpNorm (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
          | 0 ≤ x (lastCoord (n := n))})
        + ∑ j : Fin (m + 1), ENNReal.ofReal |c j| *
          ENNReal.ofReal (((j : ℝ) + 1) ^ (1 / p.toReal)) *
          eLpNorm (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
            | 0 ≤ x (lastCoord (n := n))}) := by
          rw [hup]
          exact add_le_add le_rfl hlow
    _ = (1 + ∑ j : Fin (m + 1), ENNReal.ofReal |c j| *
          ENNReal.ofReal (((j : ℝ) + 1) ^ (1 / p.toReal))) *
        eLpNorm (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
          | 0 ≤ x (lastCoord (n := n))}) := by
          rw [hsum_eq, add_mul, one_mul]
    _ = ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |c j| *
          ((j : ℝ) + 1) ^ (1 / p.toReal)) *
        eLpNorm (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
          | 0 ≤ x (lastCoord (n := n))}) := by rw [hconst]


/-! ## 4. 反射族的射流（`W^{k,p}`）定量估计

把上节的逐多指标 `L^p` 估计按 `|α| ≤ k` 求和，即得 `lemma:ch05-高阶反射`
中 `eq:ch05-反射估计` 的射流形式：

`extJetENorm p k ℝⁿ (extReflFamily m c g) ≤ C · extJetENorm p k H g`，

其中 `C = 1 + ∑_j |c_j| (j+1)^{1/p}`。 -/

/-- **反射族射流半范数的定量估计**（对应 LaTeX `eq:ch05-反射估计`，`section-04.tex` 第 2187–2191 行）。

对 `|α| ≤ k` 逐项用 `ext_eLpNorm_reflFamily_le` 并求和。注意每个镜像点
`x' ↦ -x_n/(j+1)` 都使 `L^p` 范数放大 `(j+1)^{1/p}`，故常数与 `k` 无关
（只依赖 `c, m, p`）。 -/
theorem extJetENorm_reflFamily_le [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) {k : ℕ} (hk : k ≤ m + 1)
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ is : MultiIndex n, is.length ≤ k →
      MemLp (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
        | 0 ≤ x (lastCoord (n := n))})) :
    extJetENorm p k Set.univ (extReflFamily m c g)
      ≤ ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |c j| * ((j : ℝ) + 1) ^ (1 / p.toReal)) *
        extJetENorm p k {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))} g := by
  classical
  rw [extJetENorm, extJetENorm, Finset.mul_sum]
  refine Finset.sum_le_sum (fun is _ => ?_)
  simpa using ext_eLpNorm_reflFamily_le (n := n) (m := m) (c := c) hp1
    (hg is.1 (mem_listsUpTo.mp is.2))

/-! ## 5. 半空间高阶反射的定量形式（`lemma:ch05-高阶反射` 的范数估计）

`exists_reflectHalfSpace_memWkp` 只给出归属 `ū ∈ W^{k,p}(ℝⁿ)`；本节的定理补上
LaTeX `eq:ch05-反射估计` 的范数估计

`‖ū‖_{W^{k,p}(ℝⁿ)} ≤ (1 + ∑_j |c_j| (j+1)^{1/p}) ‖u‖_{W^{k,p}(H)}`。

证明完全按笔记 `\textbf{Step 4}`：反射的候选导数族 `extReflFamily m c (msV hu)`
的每个分量由第 3 节估界，再用 `extJetENorm_eq_wkpENorm` 把射流半范数换回
`wkpENorm`。 -/

/-- **半空间高阶反射的定量形式**（LaTeX `lemma:ch05-高阶反射`，`eq:ch05-反射估计`）。

`H = {0 ≤ x_t}`、`u ∈ W^{m+1,p}(H)`（`1 ≤ p ≤ ∞`）时，存在反射系数 `c` 使
`ū = reflectHalfSpace m c u ∈ W^{m+1,p}(ℝⁿ)`、`ū = u` 于 `H`，且
```
‖ū‖_{W^{m+1,p}(ℝⁿ)} ≤ (1 + ∑_{j<m+1} |c_j| (j+1)^{1/p}) ‖u‖_{W^{m+1,p}(H)}.
```
常数只依赖于 `m, p`（通过 `c`）——与 `u` 无关。 -/
theorem ext_exists_reflectHalfSpace_memWkp_norm [NeZero n] {m : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p (m + 1) {x : EuclideanSpace ℝ (Fin n)
      | 0 ≤ x (lastCoord (n := n))} u) :
    ∃ c : Fin (m + 1) → ℝ,
      ∃ hū : MemWkpOn p (m + 1) Set.univ (reflectHalfSpace m c u),
        Set.EqOn (reflectHalfSpace m c u) u
            {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))} ∧
          wkpENorm p (m + 1) Set.univ (reflectHalfSpace m c u) hū
            ≤ ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |c j| *
                ((j : ℝ) + 1) ^ (1 / p.toReal)) *
              wkpENorm p (m + 1) {x : EuclideanSpace ℝ (Fin n)
                | 0 ≤ x (lastCoord (n := n))} u hu := by
  classical
  obtain ⟨c, hmatch⟩ := ext_exists_reflectCoeff_neg m
  -- 反射的候选导数族
  set G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := extReflFamily m c (msV hu) with hGdef
  have hG0 : G [] = reflectHalfSpace m c u := ext_extReflFamily_nil m c (msV_spec_nil hu)
  -- 相邻两阶的弱导数（笔记的「对称化试验函数」论证，即 `ext_hasWeakDeriv_reflFamily`）
  have hstep : ∀ (is : MultiIndex n) (i : Fin n), is.length ≤ m →
      HasWeakDeriv (G is) (G (i :: is)) i := by
    intro is i hlen
    exact ext_hasWeakDeriv_reflFamily (m := m) (c := c) hmatch hlen
      (msV_chain hu (by simp only [List.length_cons]; omega))
  -- 各阶 `L^p` 归属
  have hLp : ∀ is : MultiIndex n, is.length ≤ m + 1 → MemLp (G is) p volume := by
    intro is hlen
    exact ext_memLp_reflFamily (m := m) (c := c) (msV_mem hu (by omega))
  have hū : MemWkpOn p (m + 1) Set.univ (reflectHalfSpace m c u) :=
    memWkpOn_of_hasWeakDeriv hG0 hstep hLp
  refine ⟨c, hū, ?_, ?_⟩
  · intro x hx
    exact if_pos hx
  · -- 候选导数族与 `ū` 的相容性（用于 `extJetENorm_eq_wkpENorm`）
    have hmulti : ∀ is : MultiIndex n, is.length ≤ m + 1 →
        HasWeakDerivMulti (reflectHalfSpace m c u) is (G is) := by
      intro is
      induction is with
      | nil => intro _; exact hG0
      | cons i is ih =>
          intro his
          have hlen : is.length ≤ m := by simp only [List.length_cons] at his; omega
          have hlen' : is.length ≤ m + 1 := by omega
          exact ⟨G is, ih hlen', hstep is i hlen⟩
    -- 左侧：`ū` 的 `W^{m+1,p}` 半范数 = 射流半范数
    have hL : wkpENorm p (m + 1) Set.univ (reflectHalfSpace m c u) hū
        = extJetENorm p (m + 1) Set.univ G :=
      extJetENorm_eq_wkpENorm hmulti hū
    -- 右侧：`u` 的 `W^{m+1,p}` 半范数 = 射流半范数
    have hR : wkpENorm p (m + 1) {x : EuclideanSpace ℝ (Fin n)
          | 0 ≤ x (lastCoord (n := n))} u hu
        = extJetENorm p (m + 1) {x : EuclideanSpace ℝ (Fin n)
            | 0 ≤ x (lastCoord (n := n))} (msV hu) :=
      extJetENorm_eq_wkpENorm (fun is _ => msV_spec hu (by omega)) hu
    rw [hL, hR]
    exact extJetENorm_reflFamily_le (m := m) (c := c) hp1 (le_refl (m + 1))
      (fun is hlen => msV_mem hu (by omega))


/-! ## 剩余缺口（`theorem:ch05-扩张定理`，`section-04.tex` 第 2749–3171 行）

按笔记证明的五步（拉平覆盖 L2525 → 单位分解 L2627 → 半空间反射 L2551 → 链式法则 L2588 →
求和估计 L2698）核对，`k = 1`、`1 ≤ p < ∞` 的定量扩张定理还缺以下四件（按依赖序）：

1. **载体桥（本轮审计后的真实瓶颈）**：`CompositionWkp.lean` 已经给出
   `k = 1` 的**定量复合估计** `wkpENormLoc_comp_one_le`（`Approximation/CompositionWkp.lean:577`）：
   `‖u∘Φ‖_{W^{1,p}(Φ.source)} ≤ (C^{1/p} + n·M·C^{1/p})·‖u‖_{W^{1,p}(Φ.target)}`，
   常数显式且与 `u` 无关。但它的左边是**局部载体** `wkpENormLoc`（`extMemWkpOnLoc`），
   而本文件 #11 的反射估计与 `extension_exists` 用的是 `MemWkpOn` / `wkpENorm`。
   因此缺的是双向桥：
   (a) `extMemWkpOnLoc p 1 Ω f ∧ tsupport f ⊆ Ω（紧） ⟹ MemWkpOn p 1 univ f`；
   (b) 此时 `wkpENorm p 1 univ f = wkpENormLoc p 1 Ω f`。
   现有只有反方向 `extMemWkpOnLoc.of_memWkpOn`。估计 **150–250 行**。
   替代路线：把 #11 的反射在局部载体上重做（`extHasWeakDerivOn` + 半空间分部积分），
   估计 **400–600 行**。两条路线殊途同归；建议先做 (a)(b)，因其可同时服务 §5.5 的迹定理。
2. **反射与复合的载体统一**：有了 1，即可把
   `ext_exists_reflectHalfSpace_memWkp_norm`（本文件）与 `wkpENormLoc_comp_one_le`
   串成「拉回 → 截断 → 反射 → 推前」的逐片估计；每片的常数由 1 与
   `ext_memLp_mul_of_abs_le`（截断）给出。估计 **150–250 行**。
3. **单位分解求和的定量版**（笔记 L2698–2707 的 `eq:ch05-统一-smooth估计`）。
   射流层已有 `extJetENorm_sum_le`（`Extension/ExtensionBricks.lean:164`）与
   `wkpENormLocJet_add_le`（`WeakDeriv/WkpNormLoc.lean:245`）；还缺
   `extMemWkpOnLoc` 对有限和的封闭性与范数次可加性（`extMemWkpOnLoc.sum`），
   再用 `wkpENormLoc_eq_jet` 组装，估计 **100–150 行**。
4. **各片常数打包**：把 `C'' = M₀' + C'∑_{i≥1} M_i'` 显式化为
   `∃ C, ∀ u, wkpENormLoc p 1 Set.univ (E u) ≤ C * wkpENormLoc p 1 U u`，
   保证 `C` 与 `u` 无关（只依赖 `n,p,U,V`），并让 `E` 显式（线性性另计），
   估计 **100–200 行**。

合计约 **500–850 行**。与上一版审计（`Archive/audit-ch05-sec03-04.md` §4.21 的 5 条估计）
相比，第 1 条「定量复合」已由 `CompositionWkp.lean` 补齐，主要缺口已收缩为载体桥与组装。

另有两类**超出本轮范围**的缺口：

5. **`k ≥ 2`**：需要 `proposition:ch05-复合Wkp`（`section-03.tex`，审计 §4.8 判 **D**）
   的 `k` 阶链式法则与范数估计（Faà di Bruno 显式公式 + `C^k` 微分同胚的
   Jacobi 行列式界）。该引理在库中**完全缺失**，且 `theorem:ch05-WkpBanach`
   级别的完备性也要重新组装，估计 **1500+ 行**。
6. **p = ∞**：需要 corollary:ch05-Wkinfty代表元 的双侧形式
   （审计 §4.17：只有 ⟸），才能把 u ∈ W^{k,∞}(U) 化为 C^{k-1,1}(U̅)
   代表元、再走 Step 5 的反射路线。本文件已完成 #11 的 p = ∞ 定量换元估计
   （ext_eLpNorm_reflFamily_le 对 p = ∞ 统一成立，常数中 (j+1)^{1/∞}=1，
   即笔记 eq:ch05-反射估计-pinfty 的 ∑_j|c_j|），故 p = ∞ 只差代表元与组装。

因此本轮交付的是：**半空间模型上 1 ≤ p ≤ ∞、任意阶 k 的定量扩张估计**
（`ext_exists_reflectHalfSpace_memWkp_norm`），即笔记 `\textbf{Step 2}` 的平直模型；
一般有界 `C¹` 区域的 `k = 1` 量化还差上面 1–4。
-/

/-! ## 7. 半空间模型：笔记载体上的定量扩张（笔记 `\textbf{Step 2}`）

笔记 `theorem:ch05-扩张定理` 的证明第 2 步是半空间反射 `lemma:ch05-高阶反射`
（L1941–2143）及其定量估计 `eq:ch05-反射估计`（L1971–1976）。库中对应的定量版
`ext_exists_reflectHalfSpace_memWkp_norm`（`Ch05/S04_Extension.lean:514`）建在**全空间载体**
`MemWkpOn` 上，而笔记的 `u ∈ W^{k,p}(H)` 是**局部载体** `extMemWkpOnLoc`。
本节用 `S00_Carrier.lean` §5 的桥把两者接通，给出笔记语义下的定量反射定理。

这也是「用桥把证明转给现有机器」的完整示范：
桥（`S00_Carrier.lean` §5）→ 现有反射估计（本文件 §5）→ 半范数互换（`S00_Carrier.lean` §6）。 -/

/-- **半空间反射的定量估计（笔记载体）**：`u` 紧支撑于开半空间
`H⁰ = {x | 0 < x_t}`、`u ∈ W^{m+1,p}(H⁰)`（笔记载体），则存在反射系数 `c` 使
`ū = reflectHalfSpace m c u` 满足

* `ū ∈ W^{m+1,p}(ℝⁿ)`（笔记载体，`Ω = univ`）；
* `ū = u` 于 `H⁰`；
* `‖ū‖_{W^{m+1,p}(ℝⁿ)} ≤ (1 + ∑_j |c_j| (j+1)^{1/p}) ‖u‖_{W^{m+1,p}(H⁰)}`，
  **两端都是笔记载体的局部半范数** `wkpENormLoc`。

证明（三步，全部按笔记的 Step 2）：
1. 桥 `extMemWkpOnLoc.memWkpOn_of_hasCompactSupport` 把 `u` 送到全空间载体；
   `MemWkpOn.mono_set` 再限制到闭半空间 `H = {0 ≤ x_t}`（反射估计的载体）；
2. 现有定量反射 `ext_exists_reflectHalfSpace_memWkp_norm`（S04）给出 `c`、`ū`
   与常数 `1 + ∑_j |c_j|(j+1)^{1/p}`；
3. 半范数互换：`ext_wkpENormLoc_eq_wkpENorm`（`S00_Carrier.lean` §6）把两端的局部半范数换成全空间半范数，
   再用 `ext_restrict_le_lt`（`restrict {0 ≤ x_t} = restrict {0 < x_t}`）把闭半空间的
   半范数换回开半空间。 -/
theorem ext_exists_reflectHalfSpace_loc_norm [NeZero n] {m : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : extMemWkpOnLoc p (m + 1)
      {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} u)
    (hc : HasCompactSupport u)
    (hsub : tsupport u ⊆ {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}) :
    ∃ c : Fin (m + 1) → ℝ,
      ∃ hū : extMemWkpOnLoc p (m + 1) Set.univ (reflectHalfSpace m c u),
        Set.EqOn (reflectHalfSpace m c u) u
            {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} ∧
          wkpENormLoc p (m + 1) Set.univ (reflectHalfSpace m c u) hū
            ≤ ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |c j| *
                ((j : ℝ) + 1) ^ (1 / p.toReal)) *
              wkpENormLoc p (m + 1)
                {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} u hu := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ x (lastCoord (n := n))} with hHdef
  set H0 : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < x (lastCoord (n := n))} with hH0def
  have hH0sub : H0 ⊆ H := by
    intro x hx
    simp only [hHdef, hH0def, Set.mem_ofPred_eq] at hx ⊢
    exact le_of_lt hx
  have hH0open : IsOpen H0 := isOpen_lt continuous_const (by fun_prop)
  -- ── 第 1 步：过桥
  have hU : MemWkpOn p (m + 1) Set.univ u :=
    hu.memWkpOn_of_hasCompactSupport hH0open hp1 hc hsub
  have hH : MemWkpOn p (m + 1) H u := hU.mono_set (Set.subset_univ H)
  have hH0 : MemWkpOn p (m + 1) H0 u := hU.mono_set (Set.subset_univ H0)
  -- ── 第 2 步：现有定量反射估计（全空间载体、闭半空间）
  obtain ⟨c, hū, heq, hnorm⟩ := ext_exists_reflectHalfSpace_memWkp_norm (m := m) hp1 hH
  -- ── 第 3 步：半范数互换
  have hRH : wkpENorm p (m + 1) H u hH = wkpENormLoc p (m + 1) H0 u hu := by
    set G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := (extWkpJetOfMemWkp hH).jet
      with hGdef
    have hG : ∀ (is : MultiIndex n), is.length ≤ m + 1 → HasWeakDerivMulti u is (G is) := by
      intro is his
      have hval : (extWkpJetOfMemWkp hH).jet is = Classical.choose (hH is his) :=
        dite_eq_left his
      rw [hGdef, hval]
      exact (Classical.choose_spec (hH is his)).1
    have e1 : wkpENorm p (m + 1) H u hH = extJetENorm p (m + 1) H G :=
      extJetENorm_eq_wkpENorm hG hH
    have e2 : wkpENorm p (m + 1) H0 u hH0 = extJetENorm p (m + 1) H0 G :=
      extJetENorm_eq_wkpENorm hG hH0
    have e3 : extJetENorm p (m + 1) H G = extJetENorm p (m + 1) H0 G := by
      have hmeas : volume.restrict H = volume.restrict H0 := by
        rw [hHdef, hH0def]
        exact ext_restrict_le_lt
      simp only [extJetENorm, hmeas]
    have e4 : wkpENorm p (m + 1) H0 u hH0 = wkpENormLoc p (m + 1) H0 u hu :=
      (ext_wkpENormLoc_eq_wkpENorm hp1 hH0open hu hH0).symm
    rw [e1, e3, ← e2, e4]
  refine ⟨c, extMemWkpOnLoc.of_memWkpOn hū, heq.mono hH0sub, ?_⟩
  rw [ext_wkpENormLoc_eq_wkpENorm (Ω := Set.univ) hp1 isOpen_univ _ hū]
  calc wkpENorm p (m + 1) Set.univ (reflectHalfSpace m c u) hū
      ≤ ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |c j| *
          ((j : ℝ) + 1) ^ (1 / p.toReal)) * wkpENorm p (m + 1) H u hH := hnorm
    _ = ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |c j| *
          ((j : ℝ) + 1) ^ (1 / p.toReal)) *
          wkpENormLoc p (m + 1) H0 u hu := by rw [hRH]

end LeanProject.PDE
