import MathNote.PDE.Ch05.S04ac_WkinfIff

/-!
# §5.4 新增引理 `lemma:ch05-局部弱导数分部积分`：`C^{k-1,1}` ⟹ `W^{k,∞}` 的局部分部积分

对应 LaTeX：`Chapter-05/section-04.tex`（新增，位于 `corollary:ch05-Wkinfty代表元` **之前**）

## 为什么需要这条引理

`corollary:ch05-Wkinfty代表元` 的 `⟸`（笔记 Step 6）写「由 `ũ ∈ C^{k-1,1}(U̅)` 得
`ũ ∈ W^{k,∞}(U)`」，但 `C^{k-1,1}` 只给出**经典**导数信息，而 `W^{k,∞}` 要求**弱**导数。
经典导数 `D^αũ`（`|α| = k`）是 `D^βũ`（`|β| = k-1`）的经典一阶偏导数；断言它同时是
弱导数需要一次**局部分部积分**（ACL/Rademacher 型结论：连续 + 局部 Lipschitz ⟹ 弱可微）。
笔记与 Evans 原文都默认了这一步。本文件把它补成一条独立引理并证成，再用它重证 `⟸`。

## 引用白名单说明

`k = 1` 的局部分部积分（经典偏导数就是弱导数）在 `S04ac_WkinfIff.lean` §5 已证
（`extHasWeakDerivOn_fderiv_of_locallyLipschitzOn`），本文件直接引用；其内部用到的
`DifferenceQuotient.hasWeakDeriv_fderiv_of_lipschitzOn` 依靠 mathlib 的 Rademacher 定理
（`LipschitzOnWith.ae_differentiableWithinAt`），属白名单第 1 条（mathlib 实分析）。
本文件不引入其他外部定理。

## 与笔记的对应

| 笔记环境 | Lean 声明 |
|---|---|
| `lemma:ch05-局部弱导数分部积分`（迭代弱导数形式） | `extHasWeakDerivMultiOn_iterDeriv_of_locallyLipschitzOn` |
| 同上，按 `definition:ch05-弱偏导数` 的积分形式 | `hasWeakDerivByParts_iterDeriv_of_locallyLipschitzOn` |
| 引理中「弱导数在经典导数存在处等于经典导数」 | `iterDeriv_cons_apply_eq_of_hasFDerivAt` |
| `corollary:ch05-Wkinfty代表元` 的 `⟸` | `extMemWkpOnLoc_of_cLipNorm_lt_top` |
| `corollary:ch05-Wkinfty代表元` 的 `↔` | `Wkinfty_iff_cLipNorm_rep` |

`extMemWkpOnLoc_of_cLipNorm_lt_top` 与 `Wkinfty_iff_cLipNorm_rep`（及其用到的
`cLipNorm_components`、`w1iff_memLp_of_supNormOn_lt_top`、
`w1iff_memLp_fderiv_of_holderSeminorm_lt_top`）从 `S04ac_WkinfIff.lean` §6 移入本文件，
并把其中的「弱导数链」改为调用本文件的新引理（原来是主定理内部用一个 `have` 重做同一归纳）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

set_option linter.style.haveILetI false

variable {n : ℕ}

/-! ## 1. 新增引理：`C^{k-1,1}` ⟹ `k` 阶弱导数（迭代形式） -/

/-- **新增引理 `lemma:ch05-局部弱导数分部积分`**（`section-04.tex` 第 1108–1301 行：
陈述 1108–1131、证明 1132–1301；位于 `corollary:ch05-Wkinfty代表元`（第 1303 行）之前）

笔记原文（新增陈述）：
> 设 `U ⊆ ℝⁿ` 是开集，`k ≥ 1`，`v : U → ℝ`。设对每个满足 `|α| ≤ k-1` 的多重指标 `α`，
> `v` 的 `α` 阶经典偏导数 `D^α v` 在 `U` 上处处存在，并且在 `U` 中局部 Lipschitz 连续
> （`|α| = 0` 时即 `v` 本身在 `U` 中局部 Lipschitz 连续）。则对每个满足 `|α| ≤ k` 的
> 多重指标 `α`，`v` 在 `U` 上有 `α` 阶弱导数 `g_α`，即对一切 `φ ∈ C_c^∞(U)`，
> `∫_U v D^αφ dx = (-1)^{|α|} ∫_U g_α φ dx`。并且 `g_α` 可以取成「在经典偏导数可微的
> 点处取该偏导数、在其余点取零」，因而与经典偏导数在后者存在的每一点相等。确切地说：
> (i) 当 `|α| ≤ k-1` 时，`g_α = D^α v` 于 `U` 上处处成立；(ii) 当 `|α| = k` 时，
> 写 `α = β + e_i`（`|β| = k-1`），则 `g_α(x) = ∂_i(D^β v)(x)` 若 `D^β v` 在 `x` 处
> 可微，否则 `g_α(x) = 0`；由于 `D^β v` 在 `U` 中局部 Lipschitz 连续，由 Rademacher
> 定理它在 `U` 中几乎处处可微，故此时 `g_α = D^α v` 于 `U` 上几乎处处成立。

假设对应：
  - 笔记「`U` 开」 ↔ `hUo : IsOpen U`；
  - 笔记「`k ≥ 1`」 ↔ `hk : 1 ≤ k`；
  - 笔记「`D^α v` 在 `U` 上存在且局部 Lipschitz（`|α| ≤ k-1`）」 ↔
    `hjet : ∀ α, α.length ≤ k - 1 → LocallyLipschitzOn U (iterDeriv v α)`。
    说明：Lean 的 `iterDeriv v α` 是迭代 `fderiv` 给出的**全函数**，它在经典 `α` 阶偏导数
    存在处与之相等（`iterDeriv_cons_apply_eq_of_hasFDerivAt`）；故在「经典导数处处存在」
    的前提下，`LocallyLipschitzOn U (iterDeriv v α)` 与笔记的「`D^α v` 局部 Lipschitz」
    是同一件事。`α = []` 时即 `v` 本身局部 Lipschitz，故笔记假设中的「`v ∈ C(U)`」
    是这条假设（`|α| = 0`）的推论，不另列。
结论对应：
  - 笔记「`v` 在 `U` 上有 `α` 阶弱导数」 ↔ `extHasWeakDerivMultiOn v α (iterDeriv v α) U`
    （迭代弱导数；按 `definition:ch05-弱偏导数` 的积分形式见 §3）；
  - 笔记「弱导数在经典导数存在处等于经典导数」（(ii) 的点点部分）↔
    `iterDeriv_cons_apply_eq_of_hasFDerivAt`；
  - 笔记 (ii) 末尾「由 Rademacher 定理它在 `U` 中几乎处处可微，故 `g_α = D^α v` a.e.」
    ↔ 笔记引用 `theorem:ch05-Rademacher`（笔记 §5.6 已证）的**标准推论**：
    Lean 端 `iterDeriv` 在不可微点取 `0`，故 a.e. 相等只需「局部 Lipschitz 函数的
    可微点集是满测集」，本文件不使用、也不重复形式化这一步（与 `⟸` 的证明无关）；
    Lean 能直接给出的是点点版本 `iterDeriv_cons_apply_eq_of_hasFDerivAt`。
量词顺序：笔记「对每个 `|α| ≤ k-1`（假设）」先于「对每个 `|α| ≤ k`（结论）」，
Lean 的 `(∀ α, α.length ≤ k - 1 → _) → ∀ α, α.length ≤ k → _` 未交换。
常数：无（引理不含常数）。

证明按笔记：`k = 1` 即 `S04ac_WkinfIff.lean` §5 的局部分部积分；一般 `k` 对多指标归纳：
若 `iterDeriv v β` 是 `v` 的 `β` 阶弱导数且它在 `U` 上局部 Lipschitz，则由 `k = 1` 情形，
它关于 `xᵢ` 的弱导数就是 `x ↦ (fderiv (iterDeriv v β) x) eᵢ = iterDeriv v (i :: β) x`。 -/
theorem extHasWeakDerivMultiOn_iterDeriv_of_locallyLipschitzOn
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) {k : ℕ} (hk : 1 ≤ k)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hjet : ∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn U (iterDeriv v α)) :
    ∀ α : MultiIndex n, α.length ≤ k → extHasWeakDerivMultiOn v α (iterDeriv v α) U := by
  -- ── 笔记「Step 1：`k = 1` 是局部分部积分，`Step 2：对 `|α|` 归纳」
  intro α
  induction α with
  | nil =>
      -- `|α| = 0`：`g_[] = v`，定义展开
      intro _
      exact rfl
  | cons i β ih =>
      -- 笔记：`α = eᵢ + β`，`D^α v` 是 `D^β v` 的经典一阶偏导数，用 `k = 1` 情形
      intro hα
      simp only [List.length_cons] at hα
      have hβk : β.length ≤ k := by omega
      have hβ : β.length ≤ k - 1 := by omega
      exact ⟨iterDeriv v β, ih hβk,
        extHasWeakDerivOn_fderiv_of_locallyLipschitzOn hUo (hjet β hβ) i⟩

/-! ## 2. 经典导数与 `iterDeriv`：经典导数存在处两者相等 -/

/-- **新增引理中「弱导数等于经典导数」那一句**：若 `iterDeriv v β` 在 `x` 处以 `L` 为
Fréchet 导数（即 `β` 阶经典偏导数在 `x` 处存在，且低阶的相应导数由 `iterDeriv v β` 给出），
则 `α = i :: β` 阶的 `iterDeriv` 在 `x` 处的值恰为经典偏导数 `L eᵢ`。

只需 `iterDeriv` 的定义展开与 `fderiv` 在可微点等于导数（`HasFDerivAt.fderiv`），
不含任何附加假设。 -/
theorem iterDeriv_cons_apply_eq_of_hasFDerivAt
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {β : MultiIndex n}
    {x : EuclideanSpace ℝ (Fin n)} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (h : HasFDerivAt (iterDeriv v β) L x) (i : Fin n) :
    iterDeriv v (i :: β) x = L (EuclideanSpace.single i 1) := by
  show (fderiv ℝ (iterDeriv v β) x) (EuclideanSpace.single i 1)
    = L (EuclideanSpace.single i 1)
  rw [h.fderiv]

/-! ## 3. 新增引理的积分形式（`definition:ch05-弱偏导数` 的定义） -/

/-- 新增引理按笔记 `definition:ch05-弱偏导数` 的**积分形式**：对每个 `|α| ≤ k`，
`iterDeriv v α` 满足弱导数的分部积分恒等式
`∫_U v · D^αφ = (-1)^{|α|} ∫_U (iterDeriv v α) · φ`（`φ ∈ C_c^∞(U)`）。

次序说明：库的 `HasWeakDerivByParts` 的试验函数一侧用 `iterDeriv φ α.reverse`
（见 `WeakDeriv/Ch05Def.lean` 文件头：本库未证光滑函数的混合偏导可交换）；
笔记里的 `D^αφ` 对 `φ ∈ C_c^∞` 与求导次序无关，故两种写法是同一件事
（`|α| ≤ 1` 时两序完全一致，见 `hasWeakDeriv_iff_byParts_one`）。 -/
theorem hasWeakDerivByParts_iterDeriv_of_locallyLipschitzOn
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) {k : ℕ} (hk : 1 ≤ k)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hjet : ∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn U (iterDeriv v α)) :
    ∀ α : MultiIndex n, α.length ≤ k → HasWeakDerivByParts v (iterDeriv v α) α U :=
  fun α hα =>
    extHasWeakDerivMultiOn.integral_byParts α (iterDeriv v α)
      (extHasWeakDerivMultiOn_iterDeriv_of_locallyLipschitzOn hUo hk hjet α hα)

/-! ## 4. `cLipNorm` 有限时的逐项控制与 `L^∞` 归属

（本节从 `S04ac_WkinfIff.lean` §6.1–6.2 移入，内容未改，只是因为下面的 `⟸`
改为调用 §1 的新引理而随之移动。） -/

/-- `cLipNorm k U v < ⊤` 分解为：所有 `|α| ≤ k-1` 的 `supNormOn` 有限，
以及所有 `|α| = k-1` 的 `holderSeminorm` 有限。

（`cLipNorm k U v = ∑_{|α|≤k-1} supNormOn U (D^αv) + ∑_{|α|=k-1} [D^αv]_{C^{0,1}(U̅)}`，
见 `WeakDeriv/WkinftyNorm.lean`；这正是笔记中 `‖v‖_{C^{k-1,1}(U̅)}` 的定义。） -/
theorem cLipNorm_components {U : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (h : cLipNorm k U v < ⊤) :
    (∀ α : MultiIndex n, α.length ≤ k - 1 → supNormOn U (iterDeriv v α) < ⊤) ∧
    (∀ α : MultiIndex n, α.length = k - 1 → holderSeminorm U 1 (iterDeriv v α) < ⊤) := by
  rw [cLipNorm_def] at h
  have h2 := ENNReal.add_lt_top.mp h
  refine ⟨fun α hα => ENNReal.sum_lt_top.mp h2.1 α (mem_listsUpTo.mpr hα), fun α hα => ?_⟩
  exact ENNReal.sum_lt_top.mp h2.2 α
    (Finset.mem_filter.mpr ⟨mem_listsUpTo.mpr (le_of_eq hα), hα⟩)

/-- `supNormOn` 有限 ⟹ `MemLp ⊤`（即 `‖f‖_{L^∞(U)} ≤ ‖f‖_{C(\bar U)}`）。 -/
theorem w1iff_memLp_of_supNormOn_lt_top {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict U)) (h : supNormOn U f < ⊤) :
    MemLp f ⊤ (volume.restrict U) := by
  refine w1iff_memLp_top_of_ae_bound hm (C := (supNormOn U f).toReal) ?_
  filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
  rw [Real.norm_eq_abs]
  have h1 : ENNReal.ofReal |f x| ≤ supNormOn U f :=
    le_iSup (fun y : U => ENNReal.ofReal |f y|) ⟨x, hx⟩
  rw [← ENNReal.ofReal_toReal h.ne] at h1
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1

/-- `holderSeminorm U 1 f < ⊤` ⟹ `(fderiv f) eᵢ` 在 `U` 上本质有界，即
`‖Dᵢf‖_{L^∞(U)} ≤ [f]_{C^{0,1}(U̅)}`。

证明：`f` 在 `U` 上 `K`-Lipschitz（`S04ac_WkinfIff.lean` §1 的桥），故
`‖fderiv f x‖ ≤ K`（`norm_fderiv_le_of_lip'`；不可微点 `fderiv = 0`，这正是弱导数
只依赖 a.e. 值的地方）。 -/
theorem w1iff_memLp_fderiv_of_holderSeminorm_lt_top {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ} (i : Fin n)
    (h : holderSeminorm U 1 f < ⊤) :
    MemLp (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) ⊤ (volume.restrict U) := by
  have hLip := lipschitzOnWith_of_holderSeminorm_lt_top h
  refine w1iff_memLp_top_of_ae_bound
    (measurable_fderiv_apply_const ℝ f (EuclideanSpace.single i 1)).aestronglyMeasurable
    (C := ((Real.toNNReal (holderSeminorm U 1 f).toReal : ℝ≥0) : ℝ)) ?_
  filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
  have hK : ‖fderiv ℝ f x‖ ≤ ((Real.toNNReal (holderSeminorm U 1 f).toReal : ℝ≥0) : ℝ) := by
    refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
    filter_upwards [hUo.mem_nhds hx] with y hy
    have h1 := hLip.dist_le_mul y hy x hx
    rw [Real.dist_eq, dist_eq_norm] at h1
    rwa [Real.norm_eq_abs]
  calc ‖(fderiv ℝ f x) (EuclideanSpace.single i 1)‖
      ≤ ‖fderiv ℝ f x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ f x‖ := by rw [PiLp.norm_single, norm_one, mul_one]
    _ ≤ _ := hK

/-! ## 5. `corollary:ch05-Wkinfty代表元` 的 `⟸`：用新增引理

笔记 Step 6 的跳步在此补全：弱导数链整段由 §1 的新引理给出，本定理只负责
`L^∞` 归属与沿 a.e. 相等换回 `u`。 -/

/-- **`corollary:ch05-Wkinfty代表元` 的 `⟸`**（`section-04.tex` 第 1532–1615 行，Step 6）：

设 `U ⊆ ℝⁿ` 开、`k ≥ 1`，`v` 与 `u` 在 `U` 上 a.e. 相等，
`v` 的各阶迭代导数 `iterDeriv v α`（`|α| ≤ k-1`）在 `U` 上局部 Lipschitz
（即 `v ∈ C^{k-1,1}(U̅)`），且 `‖v‖_{C^{k-1,1}(U̅)} < ∞`（`cLipNorm k U v < ⊤`）。
则 `u ∈ W^{k,∞}(U)`（局部层 `extMemWkpOnLoc ⊤ k U`）。

证明：
* **弱导数存在**：§1 的新引理（`extHasWeakDerivMultiOn_iterDeriv_of_locallyLipschitzOn`）
  对每个 `|α| ≤ k` 给出 `iterDeriv v α` 是 `v` 的 `α` 阶局部弱导数；
* **`L^∞` 界**（`|α| ≤ k-1`）：由 `cLipNorm < ⊤` 得 `supNormOn U (iterDeriv v α) < ⊤`，
  即 `‖D^αv‖_{L^∞(U)} ≤ ‖D^αv‖_{C(\bar U)}` 有限；
* **`L^∞` 界**（`|α| = k`）：写 `α = eᵢ + β`（`|β| = k-1`），由
  `holderSeminorm U 1 (iterDeriv v β) < ⊤` 与 `norm_fderiv_le_of_lip'` 得
  `‖DᵢD^βv‖_{L^∞(U)} ≤ [D^βv]_{C^{0,1}(U̅)}`；
* 最后 `extMemWkpOnLoc.congrOn` 沿 `v =ᵐ u` 于 `U` 换回 `u`。

**`U` 不必有界**：与 `extMemWkpOnLoc_of_ck_lipschitz`（`WeakDeriv/LipschitzRepK.lean`，
要求全空间 `LocallyLip` 与 `U` 有界）不同，本节只用 `U` 开，与笔记
`corollary:ch05-Wkinfty代表元` 的假设（非空凸开集）一致；
`MemLp` 由 `cLipNorm` 有限的逐项控制直接给出，不依赖 `U` 有界。 -/
theorem extMemWkpOnLoc_of_cLipNorm_lt_top
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) {k : ℕ} (hk : 1 ≤ k)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hvae : v =ᵐ[volume.restrict U] u)
    (hjet : ∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn U (iterDeriv v α))
    (hfin : cLipNorm k U v < ⊤) :
    extMemWkpOnLoc ⊤ k U u := by
  obtain ⟨hsup, hholder⟩ := cLipNorm_components hfin
  -- (1) 弱导数链：整段用 §1 的新引理
  have hmulti : ∀ α : MultiIndex n, α.length ≤ k →
      extHasWeakDerivMultiOn v α (iterDeriv v α) U :=
    extHasWeakDerivMultiOn_iterDeriv_of_locallyLipschitzOn hUo hk hjet
  -- (2) `L^∞` 归属
  have hmem : ∀ α : MultiIndex n, α.length ≤ k →
      MemLp (iterDeriv v α) ⊤ (volume.restrict U) := by
    intro α hα
    rcases lt_or_eq_of_le hα with hlt | heq
    · -- `|α| ≤ k-1`
      have hα' : α.length ≤ k - 1 := by omega
      exact w1iff_memLp_of_supNormOn_lt_top hUo
        ((hjet α hα').continuousOn.aestronglyMeasurable hUo.measurableSet) (hsup α hα')
    · -- `|α| = k`
      obtain ⟨i, β, rfl⟩ : ∃ i β, α = i :: β := by
        cases α with
        | nil => simp only [List.length_nil] at heq; omega
        | cons i β => exact ⟨i, β, rfl⟩
      have hβ : β.length = k - 1 := by
        simp only [List.length_cons] at heq
        omega
      exact w1iff_memLp_fderiv_of_holderSeminorm_lt_top hUo i (hholder β hβ)
  -- (3) 组装并沿 `v =ᵐ u` 换回 `u`
  exact extMemWkpOnLoc.congrOn hUo hvae
    (fun is his => ⟨iterDeriv v is, hmulti is his, hmem is his⟩)

/-! ## 6. `corollary:ch05-Wkinfty代表元`：合成 `↔` -/

/-- **`corollary:ch05-Wkinfty代表元` 的双向形式**（`section-04.tex` 第 1303–1333 行，
证明 1334–1615 行）：

设 `U ⊆ ℝⁿ` 是非空凸开集、`k ≥ 1`。则
`u ∈ W^{k,∞}(U)` **当且仅当** `u` 有代表元 `ṽ ∈ C^{k-1,1}(U̅)`，即存在 `ṽ` 使
`ṽ = u` a.e. 于 `U`、`‖ṽ‖_{C^{k-1,1}(U̅)} < ∞`（`cLipNorm k U ṽ < ⊤`）、
且各阶迭代导数 `iterDeriv ṽ α`（`|α| ≤ k-1`）在 `U` 上局部 Lipschitz。

假设/结论对照：
  - 笔记「`U` 非空凸开」 ↔ `hUo : IsOpen U`、`hUc : Convex ℝ U`
  - 笔记「`k ≥ 1`」 ↔ `hk : 1 ≤ k`
  - 笔记「`u ∈ W^{k,∞}(U)`」 ↔ `extMemWkpOnLoc ⊤ k U u`
  - 笔记「代表元 `ũ ∈ C^{k-1,1}(U̅)`」 ↔ `cLipNorm k U v < ⊤` 且
    `∀ α, |α| ≤ k-1 → LocallyLipschitzOn U (iterDeriv v α)`（与
    `S04ab_W1infIff.lean` 对 `C^{k-1,1}` 的编码一致）
  - 笔记「`ũ = u` a.e.」 ↔ `v =ᵐ[volume.restrict U] u`（**在 `U` 上**）

`⟹` 用 `Wkinfty_rep_norm_two_sided`（双向范数估计已在 `S04ab_W1infIff.lean` 完成）；
`⟸` 用 `extMemWkpOnLoc_of_cLipNorm_lt_top`（其中调用 §1 的新引理）。 -/
theorem Wkinfty_iff_cLipNorm_rep [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUc : Convex ℝ U)
    {k : ℕ} (hk : 1 ≤ k) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    extMemWkpOnLoc ⊤ k U u ↔
      ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
        v =ᵐ[volume.restrict U] u ∧ cLipNorm k U v < ⊤ ∧
        (∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn U (iterDeriv v α)) := by
  constructor
  · rintro hu
    obtain ⟨v, hvae, hlip, -, hge⟩ := Wkinfty_rep_norm_two_sided (n := n) hUo hUc hk hu
    exact ⟨v, hvae,
      lt_of_le_of_lt hge (ENNReal.mul_lt_top (cLipConst_lt_top (n := n) k)
        (wkpENormLocJet_lt_top (extWkpJetOf hu))), hlip⟩
  · rintro ⟨v, hvae, hfin, hjet⟩
    exact extMemWkpOnLoc_of_cLipNorm_lt_top hUo hk hvae hjet hfin

end LeanProject.PDE
