import MathNote.PDE.Ch05.S04ab_W1infIff

/-!
# §5.4 `theorem:ch05-W1infty刻画` 的合成 `↔`，以及 `corollary:ch05-Wkinfty代表元` 的 `⟸`

对应 LaTeX：`Chapter-05/section-04.tex`

* `theorem:ch05-W1infty刻画`（第 3173–3199 行，证明 3200–3331 行）
* `corollary:ch05-Wkinfty代表元`（第 1303–1333 行，证明 1334–1615 行）

## 本文件补的两处缺口

### (1) `theorem:ch05-W1infty刻画`：把两个方向合成一条 `↔`

`S04ab_W1infIff.lean` 已交付：代表元存在 + 唯一性 + 线性性 + 双向范数估计
（`W1infty_rep_norm_two_sided`、`W1infty_rep_unique`、`W1infty_rep_add/smul`）。
但那两条方向**没有合成一条 `↔`**：`⟹` 给 `LocallyLipschitzOn U v`，
而库里的 `⟸`（`extMemWkpOnLoc_one_of_lipschitzOn_le`）要 `LipschitzOnWith L v U`。
本文件补上桥（`lipschitzOnWith_of_holderSeminorm_lt_top`：从
`holderSeminorm U 1 v < ⊤` 抽出有限 Lipschitz 常数，常数恰为
`(holderSeminorm U 1 v).toReal`，与笔记 `[v]_{C^{0,1}(U̅)}` 一致），
再合成与笔记逐字对应的双向定理 `W1infty_iff_cLipNorm_rep` 与带双向范数估计的
`W1infty_iff_cLipNorm_rep_norm`。

笔记原文（第 3175 行）：
> 设 `U ⊆ ℝⁿ` 是有界开集，`∂U` 为 `C¹` 类。则 `W^{1,∞}(U)` 的每个等价类含有唯一的
> `C^{0,1}(U̅)` 代表元，即 `u ↦ ũ` 是 `W^{1,∞}(U)` 到 `C^{0,1}(U̅)` 的线性双射；并且
> 存在常数 `C = C(U,n) > 0`，使得对每个 `u ∈ W^{1,∞}(U)`，其 `C^{0,1}(U̅)` 代表元 `ũ` 满足
> `C^{-1}‖ũ‖_{C^{0,1}(U̅)} ≤ ‖u‖_{W^{1,∞}(U)} ≤ C‖ũ‖_{C^{0,1}(U̅)}`。

反向（第 3302–3321 行）：
> 反之，若 `ũ ∈ C^{0,1}(U̅)`，则由 `corollary:ch05-Lipschitz-W1infty` 知
> `ũ ∈ W^{1,∞}(U)`，`‖Dũ‖_{L^∞(U)} ≤ [ũ]_{C^{0,1}(U̅)}`。

假设/结论对照（`W1infty_iff_cLipNorm_rep`）：
  - 笔记「`U` 有界开」   ↔ `hUo : IsOpen U`、`hUb : Bornology.IsBounded U`
  - 笔记「`∂U` 为 `C¹`」 ↔ `hC1 : IsCkBoundary U 1`
  - 笔记「`u ∈ W^{1,∞}(U)`」 ↔ `extMemWkpOnLoc ⊤ 1 U u`（局部载体，Evans 的 `W^{1,∞}(U)`）
  - 笔记「`u` 有代表元 `ũ ∈ C^{0,1}(U̅)`」 ↔ `∃ v, v =ᵐ[volume.restrict U] u ∧ cLipNorm 1 U v < ⊤`
    （`cLipNorm 1 U v` 即 `‖v‖_{C(\bar U)} + [v]_{C^{0,1}(\bar U)}`，见 `WeakDeriv/WkinftyNorm.lean`；
    `cLipNorm < ⊤` 就是「`C^{0,1}(U̅)` 范数有限」）
  - 笔记「`C = C(U,n)`」 ↔ 显式常数，见 `W1infty_iff_cLipNorm_rep_norm`

**关于「唯一」与「线性双射」**：唯一性已在 `S04ab_W1infIff.lean` 的
`W1infty_rep_unique` 中给出（`U` 上 a.e. 相等的两个 `U` 上局部 Lipschitz 函数在 `U` 上处处
相等），线性性在 `W1infty_rep_add` / `W1infty_rep_smul`。本文件只合成「存在 ⟺ 属于」这一
半，不在同一条定理里重复声明唯一性与线性性（笔记把三者写在同一句里，Lean 里拆成三条
声明并各自与笔记的一小句对应）。

### (2) `corollary:ch05-Wkinfty代表元` 的 `⟸`（`k ≥ 2` 的跳步）

笔记第 1532–1615 行（Step 6）：
> 设 `ũ ∈ C^{k-1,1}(U̅)`。对 `|α| ≤ k-1`，由 Hölder 范数的定义有
> `‖D^α ũ‖_{L^∞(U)} ≤ ‖D^α ũ‖_{C(U̅)} ≤ ‖ũ‖_{C^{k-1,1}(U̅)}`。
> 对 `|α| = k`，记 `α = β + eᵢ`（`|β| = k-1`）。由 `ũ ∈ C^{k-1,1}(U̅)` 知 `D^α ũ` 是
> Lipschitz 函数……由 `corollary:ch05-Lipschitz-W1infty` 得 `D_iD^β ũ ∈ L^∞(U)`，
> 并且 `‖D_iD^βũ‖_{L^∞(U)} ≤ Lip(D^βũ) = [D^βũ]_{C^{0,1}(U̅)} ≤ ‖ũ‖_{C^{k-1,1}(U̅)}`。
> 因此对一切 `|α| ≤ k` 有 …。结合两式知 `ũ ∈ W^{k,∞}(U)`。

**笔记的跳步**：Step 6 对 `|α| ≤ k-1` 只说了「`D^α ũ ∈ L^∞`」，对 `|α| = k` 才真正证明
（用 Lipschitz 版推论）。而要断言 `ũ ∈ W^{k,∞}(U)`，必须对每个 `|α| ≤ k` 给出
**弱导数** `D^αũ` 并证明它能由低一阶的 `D^βũ` 经一次弱微分得到 —— 即
「`D^βũ` 在 `U` 上关于 `x_i` 的**弱**导数等于 `D_iD^βũ`」。笔记对 `|β| ≥ 1` 时
只说了 `D^αũ` 是 Lipschitz 函数（经典意义），没有说明它同时是其低阶导数在**弱意义**下的
导数。这一步不是「显然」：`C^{k-1,1} ⟹ W^{k,∞}` 需要一次**局部分部积分**
（ACL/Rademacher 型；经典导数 a.e. 存在 ⟹ 它就是弱导数）。

**补法**（`k = 1` 的局部 IBP 引理在本文件 §5：`extHasWeakDerivOn_fderiv_of_locallyLipschitzOn`；`k ≥ 1` 的一般形式见 `S04ad_ACL.lean` 的新增引理 `extHasWeakDerivMultiOn_iterDeriv_of_locallyLipschitzOn`）：
若 `f` 在开集 `U` 上局部 Lipschitz，则 `f` 在 `U` 上有局部弱导数，且弱导数就是
`x ↦ (fderiv f x) eᵢ`（`fderiv` 在不可微点为 `0`，与经典偏导数 a.e. 一致）。
证明用**局部分部积分**：对试验函数 `φ`，取 `δ > 0` 使 `cthickening δ (tsupport φ) ⊆ U`；
`f` 在该紧集上 `K`-Lipschitz，用 `LipschitzOnWith.extend_real` 延拓为全空间 `K`-Lipschitz 的
`V`；`DifferenceQuotient.hasWeakDeriv_fderiv_of_lipschitzOn` 给出 `V` 的全空间弱导数
`(fderiv V) eᵢ`；在 `φ` 的支集上 `V = f`，且在 `tsupport φ` 的邻域内 `V ≡ f`，故
`fderiv V = fderiv f`（`EventuallyEq.fderiv_eq`，**不需要** `f` 处处可微）。
于是 `∫_U f ∂ᵢφ = -∫_U (fderiv f eᵢ) φ`。

**与笔记 Step 6 的差别（是补全，不是改路线）**：笔记 Step 6 用
`corollary:ch05-Lipschitz-W1infty` 处理 `|α| = k`；本文件对该推论的 Lean 形式
`extMemWkpOnLoc_one_of_lipschitzOn_le` 只在**有界** `U` 上可用（它要 `MemLp u ⊤` 从有界性
导出），而 `corollary:ch05-Wkinfty代表元` 的 `U` 不必有界。改用局部 IBP 引理后
`MemLp` 由「`C^{k-1,1}` 范数有限」直接给出（`supNormOn < ⊤` / Lipschitz 常数控制
`fderiv`），不再需要 `U` 有界。结论与笔记完全一致。

### (3) `corollary:ch05-Wkinfty刻画`（非凸 `U`）—— 本轮未做，但**不需要**加强假设

`corollary:ch05-Wkinfty刻画`（`section-04.tex` 第 3398–3430 行，证明 3431–3692 行）的假设是
「`U` 有界开、`∂U` 为 `C¹`、`k ≥ 1`」。

**核对笔记证明后的结论：不需要 `IsCkBoundary U k`。** 笔记 Step 2 的「必要性」
（第 3522–3535 行）走的是

> 对每个 `|α| ≤ k-1`，有 `D^α u ∈ W^{1,∞}(U)`。由 `theorem:ch05-W1infty刻画` 知……
> `D^α u` 有 Lipschitz 连续的代表元 `u_α ∈ C^{0,1}(U̅)`，并且
> `‖u_α‖_{C^{0,1}(U̅)} ≤ C‖D^α u‖_{W^{1,∞}(U)}`。

即它只把 **`k = 1` 的定理**（`theorem:ch05-W1infty刻画`，其假设恰为「`U` 有界开、`∂U` 为
`C¹`」，本文件 `W1infty_iff_cLipNorm_rep_norm` 已证）逐个用在 `D^α u`（`|α| ≤ k-1`）上，
**没有**用 `p = ∞` 的 `k` 阶扩张定理（`theorem:ch05-扩张定理` 才需要 `∂U` 为 `C^k`）。
「充分性」（第 3608–3644 行）同样只用 `k = 1` 的定理处理 `D^αũ`（`|α| = k-1`）。

因此该推论在本轮**可以**在笔记原假设下完成，无需加强为 `IsCkBoundary U k`。本轮未做的
原因只是工作量：缺的是笔记 Step 1（第 3433–3518 行）的**代表元拼装** —— 把各 D^α u 的
`C^{0,1}(U̅)` 代表元 `u_α` 拼成同一个函数 `ũ` 使 `D^αũ = u_α`（逐阶归纳 +
`proposition:ch05-连续弱导数`），再把 `supNormOn`/`holderSeminorm` 换成 `‖u_α‖_{C^{0,1}}` 的界。
`WeakDeriv/CkLipschitzRep.lean` 的 `extMemWkpOnLoc_exists_iterDeriv_locallyLipschitzOn` 已给出
`LocallyLipschitzOn` 版拼装（并附 `iterDeriv ṽ α =ᵐ jet α`），但 `cLipNorm` 用的是**真上确界**
`supNormOn` 而非本质上确界，`=ᵐ` 不够，需按 Step 1 重做逐点拼装。估计 150–200 行。

## 完成状态（如实记录）

* (1) `theorem:ch05-W1infty刻画` 的 `↔` + 双向范数估计：**已完成**
  （`W1infty_iff_cLipNorm_rep`、`W1infty_iff_cLipNorm_rep_norm`）。
* (2) `corollary:ch05-Wkinfty代表元` 的 `⟸`：**已完成**，但**已移到 `S04ad_ACL.lean`**
  —— 现在它由一条新增引理（`lemma:ch05-局部弱导数分部积分`）直接推出：
  `extHasWeakDerivMultiOn_iterDeriv_of_locallyLipschitzOn`（一般 `k`）⟹
  `extMemWkpOnLoc_of_cLipNorm_lt_top` ⟹ `Wkinfty_iff_cLipNorm_rep`。
  本文件 §5 保留 `k = 1` 的局部 IBP 引理（即新增引理在 `k = 1` 时的情形）。
* (3) `corollary:ch05-Wkinfty刻画`：**未做**；已在笔记原假设（`∂U` 为 `C¹`）下确认可行，
  无需加强假设，缺口是 Step 1 的逐点代表元拼装，估计 150–200 行。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

set_option linter.style.haveILetI false

variable {n : ℕ}

/-! ## 0. `L^∞` 归属与 `MemLp` 的工具 -/

/-- **一致界 ⟹ `MemLp ⊤`**（不需要 `μ` 是有限测度）。 -/
theorem w1iff_memLp_top_of_ae_bound {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hm : AEStronglyMeasurable f μ) {C : ℝ}
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : MemLp f ⊤ μ := by
  rw [memLp_iff, eLpNorm_exponent_top hm]
  exact lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound h) ENNReal.ofReal_lt_top

/-! ## 1. 桥：`holderSeminorm U 1 v < ⊤` ⟹ 有限 Lipschitz 常数

笔记 `theorem:ch05-W1infty刻画` 的 `⟸`（第 3302–3311 行）用
`corollary:ch05-Lipschitz-W1infty`，其假设是「`ũ` 在 `U` 上 Lipschitz」。
笔记的 `ũ ∈ C^{0,1}(U̅)` 给出的正是 `[ũ]_{C^{0,1}(U̅)} = holderSeminorm U 1 ũ < ⊤`。
`WeakDeriv/LipBound.lean` 的 `abs_sub_le_toReal_holderSeminorm_one` 指出
`(holderSeminorm U 1 v).toReal` **本身**就是一个 Lipschitz 常数 —— 本节的桥就是把
它包装成 `LipschitzOnWith`。 -/

/-- **桥**：`holderSeminorm U 1 v < ⊤` 时，`v` 在 `U` 上以
`(holderSeminorm U 1 v).toReal` 为 Lipschitz 常数。

这与笔记 `[v]_{C^{0,1}(\overline U)} := sup_{x≠y∈U} |v x - v y|/|x - y|`
（第 3192–3197 行）逐字对应：常数取实值版本，且由 `sSup` 的上界性质直接可达。 -/
theorem lipschitzOnWith_of_holderSeminorm_lt_top
    {U : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : holderSeminorm U 1 v < ⊤) :
    LipschitzOnWith (Real.toNNReal (holderSeminorm U 1 v).toReal) v U := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  exact abs_sub_le_toReal_holderSeminorm_one h hx hy

/-! ## 2. `theorem:ch05-W1infty刻画` 的 `⟸` -/

/-- **`theorem:ch05-W1infty刻画` 的 `⟸`**（`section-04.tex` 第 3302–3321 行）：

设 `U ⊆ ℝⁿ` 有界开，`v` 在 `U` 上 Lipschitz（`holderSeminorm U 1 v < ⊤`，即
`v ∈ C^{0,1}(U̅)` 的 Lipschitz 半范数部分），且 `v = u` a.e. 于 `U`。则
`u ∈ W^{1,∞}(U)`（局部层 `extMemWkpOnLoc ⊤ 1 U`）。

证明按笔记第 3306 行：由 `corollary:ch05-Lipschitz-W1infty`
（Lean 的 `extMemWkpOnLoc_one_of_lipschitzOn_le`）得 `v ∈ W^{1,∞}(U)`，
再沿 `U` 上的 a.e. 相等换到 `u`（`extMemWkpOnLoc.congrOn`）。

笔记第 3314–3320 行的范数估计
`‖u‖_{W^{1,∞}(U)} ≤ ‖ũ‖_{C(\bar U)} + [ũ]_{C^{0,1}(\bar U)} = ‖ũ‖_{C^{0,1}(\bar U)}`
由 `W1infty_iff_cLipNorm_rep_norm` 给出（`C` 为两个方向共用的那个常数）。 -/
theorem extMemWkpOnLoc_one_of_holderSeminorm_lt_top
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hvae : v =ᵐ[volume.restrict U] u)
    (h : holderSeminorm U 1 v < ⊤) : extMemWkpOnLoc ⊤ 1 U u := by
  obtain ⟨-, hmem, -⟩ :=
    extMemWkpOnLoc_one_of_lipschitzOn_le (n := n) hUo hUb
      (u := v) (lipschitzOnWith_of_holderSeminorm_lt_top h)
  exact extMemWkpOnLoc.congrOn hUo hvae hmem

/-! ## 3. 从 `cLipNorm` 抽出 `holderSeminorm`

`cLipNorm 1 U v = supNormOn U v + holderSeminorm U 1 v`（`k = 1` 时 `listsUpTo 0 = {[]}`），
故 `holderSeminorm U 1 v ≤ cLipNorm 1 U v`。 -/

/-- `k = 1` 时 `cLipNorm` 的展开式：`supNormOn U v + holderSeminorm U 1 v`。 -/
theorem cLipNorm_one_eq {U : Set (EuclideanSpace ℝ (Fin n))}
    (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    cLipNorm 1 U v = supNormOn U v + holderSeminorm U 1 v := by
  rw [cLipNorm_def]
  have h1 : listsUpTo (n := n) (1 - 1) = {[]} := by
    ext l
    rw [mem_listsUpTo, Finset.mem_singleton]
    exact ⟨fun h => List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h),
      fun h => by rw [h]; simp⟩
  have h2 : (∑ x ∈ ({[]} : Finset (MultiIndex n)).filter (fun α => α.length = 1 - 1),
      holderSeminorm U 1 (iterDeriv v x)) = holderSeminorm U 1 v := by
    have hsub : ({[]} : Finset (MultiIndex n)).filter (fun α => α.length = 1 - 1) ⊆ {[]} :=
      Finset.filter_subset _ _
    have hmem : ([] : MultiIndex n) ∈
        ({[]} : Finset (MultiIndex n)).filter (fun α => α.length = 1 - 1) := by
      simp
    have heq : ({[]} : Finset (MultiIndex n)).filter (fun α => α.length = 1 - 1) = {[]} :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
    rw [heq, Finset.sum_singleton]
    simp
  rw [h1, h2, Finset.sum_singleton]
  simp

/-- `holderSeminorm U 1 v ≤ cLipNorm 1 U v`（`C^{0,1}` 半范数被 `C^{0,1}` 范数控制）。 -/
theorem holderSeminorm_le_cLipNorm_one {U : Set (EuclideanSpace ℝ (Fin n))}
    (v : EuclideanSpace ℝ (Fin n) → ℝ) : holderSeminorm U 1 v ≤ cLipNorm 1 U v := by
  rw [cLipNorm_one_eq]
  exact le_add_left le_rfl

/-! ## 4. `theorem:ch05-W1infty刻画`：合成 `↔` -/

/-- **`theorem:ch05-W1infty刻画`（`section-04.tex` 第 3173–3199 行）的双向形式**：

设 `U ⊆ ℝⁿ` 有界开、`∂U` 为 `C¹` 类。则
`u ∈ W^{1,∞}(U)` **当且仅当** `u` 有代表元 `ṽ` 使 `‖ṽ‖_{C^{0,1}(U̅)} < ∞`
（Lean：`cLipNorm 1 U ṽ < ⊤`）。

`⟹` 用 `W1infty_rep_norm_two_sided`（代表元 `ṽ` 及其 `cLipNorm` 的有限性由
`cLipNorm 1 U ṽ ≤ cLipConst 1 · ‖u‖_{W^{1,∞}(U)}` 得出，注意 `cLipConst 1 < ⊤`）；
`⟸` 用 `extMemWkpOnLoc_one_of_holderSeminorm_lt_top`。

笔记同句中「唯一的 `C^{0,1}(U̅)` 代表元」由 `W1infty_rep_unique` 给出，
「线性双射」的线性性由 `W1infty_rep_add`、`W1infty_rep_smul` 给出。 -/
theorem W1infty_iff_cLipNorm_rep [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : IsCkBoundary U 1) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    extMemWkpOnLoc ⊤ 1 U u ↔ ∃ v, v =ᵐ[volume.restrict U] u ∧ cLipNorm 1 U v < ⊤ := by
  constructor
  · -- ⟹：取 `W1infty_rep_norm_two_sided` 给出的代表元
    intro hu
    obtain ⟨C, -, hC⟩ := W1infty_rep_norm_two_sided (n := n) hUo hUb hC1
    obtain ⟨v, hvae, -, -, hge⟩ := hC u hu
    exact ⟨v, hvae, lt_of_le_of_lt hge
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (wkpENormLocJet_lt_top (extWkpJetOf hu)))⟩
  · -- ⟸：`C^{0,1}(U̅)` 代表元 ⟹ `W^{1,∞}`
    rintro ⟨v, hvae, hvfin⟩
    exact extMemWkpOnLoc_one_of_holderSeminorm_lt_top hUo hUb hvae
      (lt_of_le_of_lt (holderSeminorm_le_cLipNorm_one v) hvfin)

/-- **`theorem:ch05-W1infty刻画`（`section-04.tex` 第 3173–3199 行）：`↔` + 双向范数估计**

设 `U ⊆ ℝⁿ` 有界开、`∂U` 为 `C¹` 类。则存在常数 `C = C(U,n) > 0`，使

1. 对每个 `u`：`u ∈ W^{1,∞}(U)` ⟺ `u` 有代表元 `ṽ` 且 `‖ṽ‖_{C^{0,1}(U̅)} < ∞`；
2. 对每个 `u ∈ W^{1,∞}(U)`，存在代表元 `ṽ`（`ṽ = u` a.e. 于 `U`，
   `‖ṽ‖_{C^{0,1}(U̅)} < ∞`），且

   `‖u‖_{W^{1,∞}(U)} ≤ C‖ṽ‖_{C^{0,1}(U̅)}`，`‖ṽ‖_{C^{0,1}(U̅)} ≤ C‖u‖_{W^{1,∞}(U)}`。

这正是笔记第 3175–3182 行的 `C^{-1}‖ũ‖ ≤ ‖u‖ ≤ C‖ũ‖`（两边的 `C` 取同一个
`max C' C_lo`；笔记第 3323 行取 `C = max {C', 1}` 是同一手法）。 -/
theorem W1infty_iff_cLipNorm_rep_norm [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : IsCkBoundary U 1) :
    ∃ C : ℝ, 0 < C ∧
      (∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        extMemWkpOnLoc ⊤ 1 U u ↔ ∃ v, v =ᵐ[volume.restrict U] u ∧ cLipNorm 1 U v < ⊤) ∧
      (∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc ⊤ 1 U u),
        ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
          v =ᵐ[volume.restrict U] u ∧ cLipNorm 1 U v < ⊤ ∧
          wkpENormLoc ⊤ 1 U u hu ≤ ENNReal.ofReal C * cLipNorm 1 U v ∧
          cLipNorm 1 U v ≤ ENNReal.ofReal C * wkpENormLoc ⊤ 1 U u hu) := by
  classical
  -- 两个方向各自的常数：`C₁`（`W1infty_rep_norm_two_sided`）与 `Clo`
  -- （`W1infty_cLipNorm_le_wkpENormLoc`）；取 `C := max C₁ Clo`，与笔记第 3323 行
  -- 「取 C := max {C', 1}」同一手法。
  obtain ⟨C₁, hC₁pos, hC₁⟩ := W1infty_rep_norm_two_sided (n := n) hUo hUb hC1
  obtain ⟨Clo, hClo0, hClo⟩ := W1infty_cLipNorm_le_wkpENormLoc (n := n) hUo hUb hC1
  refine ⟨max C₁ Clo, lt_of_lt_of_le hC₁pos (le_max_left _ _), ?_, ?_⟩
  · -- (1) 双向刻画
    intro u
    exact W1infty_iff_cLipNorm_rep hUo hUb hC1 u
  · -- (2) 双向范数估计
    intro u hu
    obtain ⟨v, hvae, -, hle, hge⟩ := hC₁ u hu
    have hfin : cLipNorm 1 U v < ⊤ :=
      lt_of_le_of_lt hge (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (wkpENormLocJet_lt_top (extWkpJetOf hu)))
    refine ⟨v, hvae, hfin, ?_, ?_⟩
    · exact hle.trans (mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (le_max_left _ _)) bot_le)
    · exact hge.trans (mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (le_max_left _ _)) bot_le)

/-! ## 5. 局部弱导数：`U` 上局部 Lipschitz 的函数在 `U` 上有局部弱导数

这是 `corollary:ch05-Wkinfty代表元` 的 `⟸`（笔记 Step 6）缺的那一步：
`C^{k-1,1}(U̅) ⟹ W^{k,∞}(U)` 需要「经典导数就是弱导数」的局部分部积分。 -/

/-- **局部 IBP 引理**：设 `U` 开，`f` 在 `U` 上局部 Lipschitz。则 `f` 在 `U` 上关于 `xᵢ`
有局部弱导数，且弱导数就是 `x ↦ (fderiv f x) eᵢ`。

证明（局部分部积分）：取试验函数 `φ`（`tsupport φ ⊆ U`）。
1. `tsupport φ` 紧、`⊆ U`、`U` 开，故有 `δ > 0` 使 `cthickening δ (tsupport φ) ⊆ U`
   （`IsCompact.exists_cthickening_subset_open`）；
2. `K := cthickening δ (tsupport φ)` 紧且 `⊆ U`，`LocallyLipschitzOn K f`
   （`LocallyLipschitzOn.mono`），由 `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact`
   得 `f` 在 `K` 上 `L`-Lipschitz；
3. `LipschitzOnWith.extend_real` 把 `f|_K` 延拓成全空间 `L`-Lipschitz 的 `V`
   （`V = f` 于 `K`）；
4. `hasWeakDeriv_fderiv_of_lipschitzOn` 给出 `V` 的全空间弱导数 `(fderiv V) eᵢ`；
5. 在 `tsupport φ` 上 `V = f`，且 `thickening δ (tsupport φ)`（开、含 `tsupport φ`）
   上 `V ≡ f`，故 `fderiv V = fderiv f` 于 `tsupport φ`；于是两个积分都被换回 `f`。

**注意**：全程**没有**用到 Rademacher 定理，也**没有**要求 `f` 处处可微 ——
`fderiv f` 在不可微点取 `0` 是数学上正确的（弱导数只在 a.e. 意义下确定），
而第 5 步的替换只在 `V ≡ f` 的邻域内进行，用到的是 `EventuallyEq.fderiv_eq`。 -/
theorem extHasWeakDerivOn_fderiv_of_locallyLipschitzOn
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitzOn U f) (i : Fin n) :
    extHasWeakDerivOn f (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) U i := by
  classical
  intro φ hφ hc hsub
  -- (1) 紧集 `tsupport φ ⊆ U` 的 `δ`-加厚，留在 `U` 内
  obtain ⟨δ, hδ, hδU⟩ := hc.isCompact.exists_cthickening_subset_open hUo hsub
  -- (2) `f` 在加厚紧集上 Lipschitz
  have hlocK : LocallyLipschitzOn (Metric.cthickening δ (tsupport φ)) f := hf.mono hδU
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hc.isCompact.cthickening (r := δ)) hlocK
  -- (3) 延拓为全空间 `L`-Lipschitz 的 `V`，在 `K` 上与 `f` 一致
  obtain ⟨V, hVLip, hVeq⟩ := hL.extend_real
  -- (4) `V` 的全空间弱导数
  have hwd : HasWeakDeriv V (fun x => (fderiv ℝ V x) (EuclideanSpace.single i 1)) i :=
    hasWeakDeriv_fderiv_of_lipschitzOn (lipOn_locallyLip_of_lipschitzWith hVLip) i
  have hkey := hwd.integral_eq_neg hφ hc
  -- `thickening δ (tsupport φ)` 是含 `tsupport φ` 的开集，其上 `V ≡ f`
  have hVeq' : ∀ x ∈ Metric.thickening δ (tsupport φ), f x = V x := fun x hx =>
    hVeq (Metric.thickening_subset_cthickening δ (tsupport φ) hx)
  -- (5) 两边的被积函数在 `U` 上（更准确：在全空间）a.e. 相等
  have hLeft : ∫ x, V x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x, f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ tsupport φ
    · rw [← hVeq' x (Metric.self_subset_thickening hδ (tsupport φ) hx)]
    · have hmem : x ∉ tsupport (fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) :=
        fun h => hx ((tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := φ)
          (EuclideanSpace.single i 1)) h)
      rw [image_eq_zero_of_notMem_tsupport hmem, mul_zero, mul_zero]
  have hRight : ∫ x, (fderiv ℝ V x) (EuclideanSpace.single i 1) * φ x
      = ∫ x, (fderiv ℝ f x) (EuclideanSpace.single i 1) * φ x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ tsupport φ
    · have hev : f =ᶠ[𝓝 x] V := by
        filter_upwards [Metric.isOpen_thickening.mem_nhds
          (Metric.self_subset_thickening hδ (tsupport φ) hx)] with y hy
        exact hVeq' y hy
      rw [(Filter.EventuallyEq.fderiv_eq hev).symm]
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [h0, mul_zero, mul_zero]
  rw [← hLeft, ← hRight, hkey]

end LeanProject.PDE
