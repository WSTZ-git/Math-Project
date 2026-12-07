import MathNote.MeasureTheory.Ch01.Basic

/-!
# 测度论笔记 §1.2「Borel σ-代数」

对应 LaTeX：`MathNote/Measure Theory and Nonlinear Evolution Equations/contents/Chapter-01/section-02.tex`
第 228–265 行。

本文件包含两个环境：

* `proposition:ch01-GdeltaFsigma`（第 228–238 行，证明 239–241 行）：`G_δ`、`F_σ` 都含于 Borel σ-代数；
* `remark:ch01-实直线Borel`（第 246–248 行，证明 249–265 行）：`B(ℝ)` 由有界开区间族（也由半直线族）
  生成；`B(ℝ^N)` 由有界开盒族（也由半空间族）生成。

所有集合族一律写成 `Set (Set X)`，`⋂ n, U n` 表示可数交，`⋃ n, U n` 表示可数并。
-/

open Set
open scoped Topology MeasureTheory

namespace LeanProject.MeasureNotes

variable {X : Type*}

/-! ═══════════════════════════════════════════════════════════════════════════
## 环境 1：`proposition:ch01-GdeltaFsigma`（LaTeX 第 228–241 行）
═══════════════════════════════════════════════════════════════════════════ -/

/-- 开集属于 Borel σ-代数（把 `IsOpen U` 转成 `U ∈ borelFamily` 的桥梁）。

`borelFamily` 定义为 `σ₀({U | IsOpen U})`，故只需开集属于生成族。 -/
private lemma mem_borelFamily_of_isOpen {α : Type*} [TopologicalSpace α] {U : Set α}
    (hU : IsOpen U) : U ∈ borelFamily (X := α) := by
  have h : U ∈ sigmaGenOf {V : Set α | IsOpen V} :=
    subset_sigmaGenOf {V : Set α | IsOpen V} (by simpa only [Set.mem_ofPred_eq] using hU)
  rwa [borelFamily]

/-- LaTeX: `proposition:ch01-GdeltaFsigma`（`section-02.tex` 第 228–238 行；证明 239–241 行）

笔记原文：

> 开集的可数交族 `G_δ := {⋂_{n=1}^∞ U_n | U_n ∈ T (n ∈ ℕ)}`
> 与闭集的可数并族 `F_σ := {⋃_{n=1}^∞ F_n | F_n 为闭集 (n ∈ ℕ)}`
> 都包含于 `B`。

证明原文（第 240 行）：

> 每个开集属于 `B`，而 `B` 对可数交封闭，故 `G_δ ⊆ B`。每个闭集是开集的补集，故属于 `B`；
> 而 `B` 对可数并封闭，故 `F_σ ⊆ B`。

假设对应：
  - 笔记「设 `(X,T)` 为一拓扑空间」（由 `definition:ch01-Borel代数` 提供）↔ `[TopologicalSpace X]`；
  - 笔记 `G_δ`（开集的可数交族）↔ `GDelta`（`Basic.lean:160`）；
  - 笔记 `F_σ`（闭集的可数并族）↔ `FSigma`（`Basic.lean:164`）；
  - 笔记 `B`（由拓扑生成的 σ-代数）↔ `borelFamily`（`Basic.lean:150`，即 `σ₀({U | IsOpen U})`）。

结论对应：
  - 笔记 `G_δ ⊆ B` ↔ `∀ G ∈ GDelta, G ∈ borelFamily`；
  - 笔记 `F_σ ⊆ B` ↔ `∀ F ∈ FSigma, F ∈ borelFamily`。

量词顺序：笔记对两个族同时断言包含；Lean 用合取，顺序与笔记一致（先 `G_δ` 后 `F_σ`）。
常数依赖：无参数，结论只依赖拓扑空间 `(X,T)`。
（陈述中的 `(X := X)` 只是把 `GDelta`/`FSigma`/`borelFamily` 的隐式参数显式写出，命题不变。） -/
theorem proposition_ch01_GdeltaFsigma [TopologicalSpace X] :
    (∀ G ∈ GDelta (X := X), G ∈ borelFamily (X := X)) ∧
      ∀ F ∈ FSigma (X := X), F ∈ borelFamily (X := X) := by
  constructor
  · -- LaTeX 第 240 行前半：「每个开集属于 B，而 B 对可数交封闭，故 G_δ ⊆ B」
    intro G hG
    obtain ⟨U, hUopen, rfl⟩ := hG
    -- LaTeX 第 240 行：「每个开集属于 B」
    have step_open : ∀ n, U n ∈ borelFamily (X := X) := fun n =>
      mem_borelFamily_of_isOpen (hUopen n)
    -- LaTeX 第 240 行：「B 对可数交封闭」（`IsSigmaAlgebra.iInter_mem`）
    have step_iInter : (⋂ n, U n) ∈ borelFamily (X := X) :=
      (sigmaGenOf_isSigmaAlgebra {V : Set X | IsOpen V}).iInter_mem step_open
    exact step_iInter
  · -- LaTeX 第 240 行后半：「每个闭集是开集的补集，故属于 B；而 B 对可数并封闭，故 F_σ ⊆ B」
    intro F hF
    obtain ⟨Fn, hFnclosed, rfl⟩ := hF
    -- LaTeX 第 240 行：「每个闭集是开集的补集，故属于 B」
    have step_closed : ∀ n, Fn n ∈ borelFamily (X := X) := fun n => by
      have hcompl : (Fn n)ᶜ ∈ borelFamily (X := X) :=
        mem_borelFamily_of_isOpen (hFnclosed n).isOpen_compl
      have hdouble : Fn n = ((Fn n)ᶜ)ᶜ := by
        ext x
        simp
      rw [hdouble]
      exact (sigmaGenOf_isSigmaAlgebra {V : Set X | IsOpen V}).2.1 _ hcompl
    -- LaTeX 第 240 行：「B 对可数并封闭」（σ-代数公理的第三条）
    have step_iUnion : (⋃ n, Fn n) ∈ borelFamily (X := X) :=
      (sigmaGenOf_isSigmaAlgebra {V : Set X | IsOpen V}).2.2 Fn step_closed
    exact step_iUnion

/-! ═══════════════════════════════════════════════════════════════════════════
## 环境 2：`remark:ch01-实直线Borel`（LaTeX 第 246–265 行）
═══════════════════════════════════════════════════════════════════════════ -/

/-- **有界开区间族**（LaTeX 第 251 行「有界开区间族」）。 -/
def BoundedOpenIntervals : Set (Set ℝ) := {I | ∃ a b : ℝ, a < b ∧ I = Set.Ioo a b}

/-- **半直线族** `{(a,∞) | a ∈ ℝ}`（LaTeX 第 253 行）。 -/
def HalfLines : Set (Set ℝ) := {I | ∃ a : ℝ, I = Set.Ioi a}

/-- **有界开盒族** `(a,b) = ∏_{i=1}^N (a_i,b_i)`（LaTeX 第 259 行）。 -/
def BoundedOpenBoxes (n : ℕ) : Set (Set (Fin n → ℝ)) :=
  {B | ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ B = {x | ∀ i, a i < x i ∧ x i < b i}}

/-- **半空间族** `{x | x_i > a}`、`{x | x_i < a}`（LaTeX 第 262 行）。 -/
def HalfSpaces (n : ℕ) : Set (Set (Fin n → ℝ)) :=
  {B | ∃ i : Fin n, ∃ a : ℝ, B = {x | a < x i} ∨ B = {x | x i < a}}

/-! ### 辅助引理（不单独对应笔记环境，只服务于上面的两个声明） -/

/-- 若 `F ⊆ G`，则 `σ₀(F) ⊆ σ₀(G)`（生成 σ-代数的单调性）。 -/
private theorem sigmaGenOf_mono {α : Type*} {F G : Set (Set α)} (h : F ⊆ G) :
    sigmaGenOf F ⊆ sigmaGenOf G :=
  sigmaGenOf_minimal (sigmaGenOf_isSigmaAlgebra G) (h.trans (subset_sigmaGenOf G))

/-- σ-代数对**可数族之并**封闭：若 `s` 是可数族且 `s ⊆ A`（`A` 为 σ-代数），则 `⋃₀ s ∈ A`。

这是把「可数个集合之并」与笔记里的可数并公理接通的工具：可数族可以写成 `range f`。 -/
private lemma sUnion_mem_of_countable {α : Type*} {A : Set (Set α)} (hA : IsSigmaAlgebra A)
    {s : Set (Set α)} (hsc : s.Countable) (hs : s ⊆ A) : ⋃₀ s ∈ A := by
  rcases Set.eq_empty_or_nonempty s with rfl | hne
  · rw [sUnion_empty]
    exact hA.1
  · obtain ⟨f, rfl⟩ := hsc.exists_eq_range hne
    rw [sUnion_range]
    exact hA.2.2 f fun n => hs (mem_range_self n)

/-- 「每个开集都是族 `B` 中可数个元素之并」⟹ 每个开集属于 `σ₀(B)`。

这是笔记第 251 行「每个开集 `U ⊆ ℝ` 是可数个有界开区间之并（取端点为有理数的区间）」
与第 259 行「每个开集是可数个有界开盒之并」两处论证的共同形式：
逐点找到 `B` 中满足 `x ∈ b ⊆ U` 的元素，于是 `U = ⋃₀ {b ∈ B | b ⊆ U}`，最后用 `B` 的可数性
与 σ-代数对可数并的封闭性。 -/
private theorem isOpen_subset_sigmaGenOf_of_pointwise {α : Type*} [TopologicalSpace α]
    {B : Set (Set α)} (hBc : B.Countable)
    (hpt : ∀ (u : Set α), IsOpen u → ∀ x ∈ u, ∃ b ∈ B, x ∈ b ∧ b ⊆ u) :
    {u : Set α | IsOpen u} ⊆ sigmaGenOf B := by
  intro u hu
  have hunion : u = ⋃₀ {b | b ∈ B ∧ b ⊆ u} := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, hbB, hxb, hbu⟩ := hpt u hu x hx
      exact mem_sUnion.mpr ⟨b, ⟨hbB, hbu⟩, hxb⟩
    · intro hx
      obtain ⟨b, hb, hxb⟩ := mem_sUnion.mp hx
      have hbu : b ⊆ u := hb.2
      exact hbu hxb
  have hcount : ({b | b ∈ B ∧ b ⊆ u} : Set (Set α)).Countable := by
    refine Set.Countable.mono ?_ hBc
    intro b hb
    have hb' : b ∈ B ∧ b ⊆ u := by simpa only [Set.mem_ofPred_eq] using hb
    exact hb'.1
  have hmem : ⋃₀ {b | b ∈ B ∧ b ⊆ u} ∈ sigmaGenOf B := by
    refine sUnion_mem_of_countable (sigmaGenOf_isSigmaAlgebra B) hcount ?_
    intro b hb
    have hb' : b ∈ B ∧ b ⊆ u := by simpa only [Set.mem_ofPred_eq] using hb
    exact subset_sigmaGenOf B hb'.1
  rw [hunion]
  exact hmem

/-! ### (1) 有界开区间族（LaTeX 第 251 行）

用有理端点的开区间族 `{Ioo (a:ℝ) b | a b : ℚ, a < b}` 作桥梁：它可数，每个都是开集，
且构成 `ℝ` 的拓扑基（`Real.isTopologicalBasis_Ioo_rat`）。 -/

/-- 有理端点的有界开区间族（`Real.isTopologicalBasis_Ioo_rat` 中出现的族）。 -/
private abbrev RatIntervals : Set (Set ℝ) := {I | ∃ a b : ℚ, a < b ∧ I = Set.Ioo (a : ℝ) b}

/-- 有理端点的开区间族是 `ℝ` 的拓扑基（由 `Real.isTopologicalBasis_Ioo_rat` 与 `a < b` 得到）。 -/
private lemma ratIntervals_basis : TopologicalSpace.IsTopologicalBasis RatIntervals := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro I ⟨a, b, -, rfl⟩
    exact isOpen_Ioo
  · intro x u hx hu
    obtain ⟨v, hv, hxv, hvu⟩ := Real.isTopologicalBasis_Ioo_rat.exists_subset_of_mem_open hx hu
    simp only [mem_iUnion, mem_singleton_iff] at hv
    obtain ⟨a, b, hab, rfl⟩ := hv
    exact ⟨_, ⟨a, b, hab, rfl⟩, hxv, hvu⟩

/-- 有理端点的开区间族可数（`ℚ × ℚ` 可数）。 -/
private lemma ratIntervals_countable : RatIntervals.Countable := by
  have hsub : RatIntervals ⊆
      (fun p : ℚ × ℚ => Set.Ioo (p.1 : ℝ) p.2) '' (univ : Set (ℚ × ℚ)) := by
    rintro I ⟨a, b, -, rfl⟩
    exact (mem_image _ _ _).mpr ⟨(a, b), mem_univ _, rfl⟩
  exact Set.Countable.mono hsub (Set.Countable.image Set.countable_univ _)

/-- 有理端点的开区间是有界开区间（`a < b` 在 `ℚ` 中成立，故在 `ℝ` 中也成立）。 -/
private lemma ratIntervals_subset : RatIntervals ⊆ BoundedOpenIntervals := by
  rintro I ⟨a, b, hab, rfl⟩
  rw [BoundedOpenIntervals]
  exact ⟨(a : ℝ), (b : ℝ), by exact_mod_cast hab, rfl⟩

/-- 修正笔记第 255 行后的关键一步：`(-∞, b)` 属于半直线族生成的 σ-代数。

笔记写作 `(b,∞)^c`，但 `(b,∞)^c = (-∞,b] = Iic b`，比 `Iio b` 多一个点 `b`。正确的分解是
`(-∞,b) = ⋃_{q ∈ ℚ, q < b} (q,∞)^c`：右向由有理数的稠密性（`exists_rat_btwn`）得到，
左向由 `q < b` 与 `x ≤ q` 得 `x < b`。 -/
private lemma iio_mem_sigmaGenOf_halfLines (b : ℝ) : Set.Iio b ∈ sigmaGenOf HalfLines := by
  have hset : Set.Iio b = ⋃₀ ((fun q : ℚ => (Set.Ioi (q : ℝ))ᶜ) '' {q : ℚ | (q : ℝ) < b}) := by
    ext x
    simp only [Set.mem_Iio]
    constructor
    · intro hx
      obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn hx
      refine mem_sUnion.mpr ⟨(Set.Ioi (q : ℝ))ᶜ, ?_, ?_⟩
      · exact (mem_image _ _ _).mpr ⟨q, by simpa only [Set.mem_ofPred_eq] using hqb, rfl⟩
      · simp only [Set.mem_compl_iff, Set.mem_Ioi, not_lt]
        exact le_of_lt hxq
    · intro hx
      rw [mem_sUnion] at hx
      obtain ⟨t, ht, hxt⟩ := hx
      rw [mem_image] at ht
      obtain ⟨q, hqb, rfl⟩ := ht
      have hqb' : (q : ℝ) < b := by simpa only [Set.mem_ofPred_eq] using hqb
      simp only [Set.mem_compl_iff, Set.mem_Ioi, not_lt] at hxt
      exact lt_of_le_of_lt hxt hqb'
  rw [hset]
  refine sUnion_mem_of_countable (sigmaGenOf_isSigmaAlgebra HalfLines) ?_ ?_
  · refine Set.Countable.mono ?_
      (Set.Countable.image Set.countable_univ (fun q : ℚ => (Set.Ioi (q : ℝ))ᶜ))
    intro x hx
    rw [mem_image] at hx ⊢
    obtain ⟨q, -, rfl⟩ := hx
    exact ⟨q, mem_univ _, rfl⟩
  · rintro _ ⟨q, -, rfl⟩
    have hmem : Set.Ioi (q : ℝ) ∈ HalfLines := by
      rw [HalfLines]
      exact ⟨(q : ℝ), rfl⟩
    exact (sigmaGenOf_isSigmaAlgebra HalfLines).2.1 _ (subset_sigmaGenOf HalfLines hmem)

/-! ### (3) 有界开盒族（LaTeX 第 259–264 行）

用有理端点的开盒族作桥梁：它可数，每个都是开集，且每个点都被某个这样的开盒包住且含于给定开集。 -/

/-- 有理端点的有界开盒族。 -/
private abbrev RatBoxes (n : ℕ) : Set (Set (Fin n → ℝ)) :=
  {B | ∃ a b : Fin n → ℚ, (∀ i, a i < b i) ∧
    B = {x | ∀ i, (a i : ℝ) < x i ∧ x i < (b i : ℝ)}}

/-- 有理端点的有界开盒族可数。 -/
private lemma ratBoxes_countable (n : ℕ) : (RatBoxes n).Countable := by
  have hsub : RatBoxes n ⊆
      (fun p : (Fin n → ℚ) × (Fin n → ℚ) =>
        {y : Fin n → ℝ | ∀ i, (p.1 i : ℝ) < y i ∧ y i < (p.2 i : ℝ)}) ''
        (univ : Set ((Fin n → ℚ) × (Fin n → ℚ))) := by
    rintro B ⟨a, b, -, rfl⟩
    exact (mem_image _ _ _).mpr ⟨(a, b), mem_univ _, rfl⟩
  exact Set.Countable.mono hsub (Set.Countable.image Set.countable_univ _)

/-- 有理端点的有界开盒是有界开盒（把有理端点经 `ℚ → ℝ` 强制后仍是实端点）。 -/
private lemma ratBoxes_subset (n : ℕ) : RatBoxes n ⊆ BoundedOpenBoxes n := by
  rintro B ⟨a, b, hab, rfl⟩
  rw [BoundedOpenBoxes]
  refine ⟨fun i => (a i : ℝ), fun i => (b i : ℝ), ?_, rfl⟩
  intro i
  show (a i : ℝ) < (b i : ℝ)
  exact_mod_cast hab i

/-- 有界开盒是开集（有限个坐标开区间的交）。 -/
private lemma isOpen_boundedBox {n : ℕ} (a b : Fin n → ℝ) :
    IsOpen {x : Fin n → ℝ | ∀ i, a i < x i ∧ x i < b i} := by
  have h : {x : Fin n → ℝ | ∀ i, a i < x i ∧ x i < b i}
      = Set.pi univ (fun i => Set.Ioo (a i) (b i)) := by
    ext y
    simp
  rw [h]
  exact isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo

/-- LaTeX 第 259 行：「每个开集是可数个有界开盒 `(a,b) = ∏_{i=1}^N (a_i,b_i)` 之并」。

逐点论证：取 `ε > 0` 使 `ball x ε ⊆ U`（`Metric.isOpen_iff`）；开球等于坐标开区间的乘积
（`ball_pi` + `Real.ball_eq_Ioo`）；在每个坐标的 `(x_i - ε, x_i + ε)` 内取有理端点
（`exists_rat_btwn`），得到有理端点的开盒 `B` 满足 `x ∈ B ⊆ ball x ε ⊆ U`。 -/
private lemma isOpen_subset_sigmaGenOf_ratBoxes (n : ℕ) :
    {u : Set (Fin n → ℝ) | IsOpen u} ⊆ sigmaGenOf (RatBoxes n) := by
  refine isOpen_subset_sigmaGenOf_of_pointwise (ratBoxes_countable n) ?_
  intro u hu x hx
  -- 步 1：取 `ε > 0` 使开球 `ball x ε ⊆ U`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu x hx
  -- 步 2：每个坐标上取有理端点，落在 `(x_i - ε, x_i + ε)` 内
  have hex : ∀ i : Fin n,
      ∃ a b : ℚ, x i - ε < (a : ℝ) ∧ (a : ℝ) < x i ∧ x i < (b : ℝ) ∧ (b : ℝ) < x i + ε := by
    intro i
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x i - ε < x i by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x i < x i + ε by linarith)
    exact ⟨a, b, ha1, ha2, hb1, hb2⟩
  choose a b ha1 ha2 hb1 hb2 using hex
  refine ⟨{y : Fin n → ℝ | ∀ i, (a i : ℝ) < y i ∧ y i < (b i : ℝ)}, ⟨a, b, ?_, rfl⟩, ?_, ?_⟩
  · -- 步 3：`a i < b i`（有理数序，由 `a i < x i < b i` 得到）
    intro i
    have h1 : (a i : ℝ) < x i := ha2 i
    have h2 : x i < (b i : ℝ) := hb1 i
    exact_mod_cast lt_trans h1 h2
  · -- 步 4：`x` 在盒中
    intro i
    exact ⟨ha2 i, hb1 i⟩
  · -- 步 5：盒含于开球，从而含于 `U`
    intro y hy
    apply hball
    rw [ball_pi x hε]
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Real.ball_eq_Ioo, Set.mem_Ioo]
    intro i
    exact ⟨lt_trans (ha1 i) (hy i).1, lt_trans (hy i).2 (hb2 i)⟩

/-- LaTeX: `remark:ch01-实直线Borel`（`section-02.tex` 第 246–248 行；证明 249–265 行）

笔记原文：

> 设 `X = ℝ`，`T = T(ℝ)` 为实拓扑。Borel σ-代数 `B(ℝ)` 与由有界开区间族生成的 σ-代数重合。
> 它也可由其他区间族生成，例如由半直线族 `{(a,∞) | a ∈ ℝ}` 生成。类似的结论对
> Borel σ-代数 `B(ℝ^N)`（`N ≥ 2`）也成立。

证明原文见第 251、253–257、259–264 行。

假设对应：
  - 笔记「`X = ℝ`，`T = T(ℝ)` 为实拓扑」↔ `ℝ` 上的实拓扑实例（`TopologicalSpace ℝ`）；
  - 笔记「有界开区间族」↔ `BoundedOpenIntervals`（本文件）；
  - 笔记「半直线族 `{(a,∞) | a ∈ ℝ}`」↔ `HalfLines`（本文件）；
  - 笔记「有界开盒 `(a,b) = ∏(a_i,b_i)`」↔ `BoundedOpenBoxes N`（本文件）；
  - 笔记「半空间 `{x | x_i > a_i}`、`{x | x_i < a_i}`」↔ `HalfSpaces N`（本文件）；
  - 笔记「`B(ℝ)`」「`B(ℝ^N)`」↔ `borelFamily`；「由 `F` 生成的 σ-代数」↔ `sigmaGenOf F`。

结论对应：
  - 笔记「`B(ℝ)` 与由有界开区间族生成的 σ-代数重合」↔ `borelFamily (X := ℝ) = sigmaGenOf BoundedOpenIntervals`；
  - 笔记「也可由半直线族生成」↔ `borelFamily (X := ℝ) = sigmaGenOf HalfLines`；
  - 笔记「类似的结论对 `B(ℝ^N)` 也成立」↔ 对一切 `N : ℕ`，
    `borelFamily (X := Fin N → ℝ) = sigmaGenOf (BoundedOpenBoxes N)` 且
    `= sigmaGenOf (HalfSpaces N)`。

量词顺序：笔记先结论 (1)（有界开区间），再 (2)（半直线），再 (3)（`ℝ^N`）；Lean 的合取按同一顺序。
`N` 的依赖：`BoundedOpenBoxes`、`HalfSpaces` 只依赖 `N`，不存在其他隐藏参数。

⚠ 与笔记陈述的差异（1 处，是加强而非弱化）：笔记第 247 行把 `ℝ^N` 的结论限制在 `N ≥ 2`；
本声明按任务要求对一切 `N : ℕ` 陈述，证明对 `N = 0, 1` 同样有效（`N = 0` 时 `Fin 0 → ℝ` 是单点空间，
`⋂ i : Fin 0, ...` 是全集，证明的同一路线照常通过）。 -/
theorem remark_ch01_realBorel :
    (borelFamily (X := ℝ) = sigmaGenOf BoundedOpenIntervals) ∧
      (borelFamily (X := ℝ) = sigmaGenOf HalfLines) ∧
        (∀ N : ℕ,
          (borelFamily (X := Fin N → ℝ) = sigmaGenOf (BoundedOpenBoxes N)) ∧
            (borelFamily (X := Fin N → ℝ) = sigmaGenOf (HalfSpaces N))) := by
  -- ═══════════════ (1) 有界开区间族（LaTeX 第 251 行）═══════════════
  -- 「有界开区间是开集，故 Σ₁ ⊆ B(ℝ)」
  have h1_fwd : sigmaGenOf BoundedOpenIntervals ⊆ borelFamily (X := ℝ) := by
    refine sigmaGenOf_minimal (sigmaGenOf_isSigmaAlgebra {U : Set ℝ | IsOpen U}) ?_
    rintro I hI
    rw [BoundedOpenIntervals] at hI
    obtain ⟨a, b, -, rfl⟩ := hI
    exact mem_borelFamily_of_isOpen isOpen_Ioo
  -- 「反之，每个开集 U ⊆ ℝ 是可数个有界开区间之并（取端点为有理数的区间），故 U ∈ Σ₁」
  have h1_bwd : borelFamily (X := ℝ) ⊆ sigmaGenOf BoundedOpenIntervals := by
    refine sigmaGenOf_minimal (sigmaGenOf_isSigmaAlgebra BoundedOpenIntervals) ?_
    have hopen : {U : Set ℝ | IsOpen U} ⊆ sigmaGenOf RatIntervals :=
      isOpen_subset_sigmaGenOf_of_pointwise ratIntervals_countable
        (fun u hu x hx => ratIntervals_basis.exists_subset_of_mem_open hx hu)
    exact hopen.trans (sigmaGenOf_mono ratIntervals_subset)
  have h1 : borelFamily (X := ℝ) = sigmaGenOf BoundedOpenIntervals :=
    le_antisymm h1_bwd h1_fwd

  -- ═══════════════ (2) 半直线族（LaTeX 第 253–257 行）═══════════════
  -- 「半直线是开集，故 Σ₂ ⊆ B(ℝ)」
  have h2_fwd : sigmaGenOf HalfLines ⊆ borelFamily (X := ℝ) := by
    refine sigmaGenOf_minimal (sigmaGenOf_isSigmaAlgebra {U : Set ℝ | IsOpen U}) ?_
    rintro I hI
    rw [HalfLines] at hI
    obtain ⟨a, rfl⟩ := hI
    exact mem_borelFamily_of_isOpen isOpen_Ioi
  -- 「反之，对 a < b 有 (a,b) = (a,∞) ∩ (-∞,b) ∈ Σ₂，故有界开区间族包含于 Σ₂」
  have h2_bwd : BoundedOpenIntervals ⊆ sigmaGenOf HalfLines := by
    rintro I hI
    rw [BoundedOpenIntervals] at hI
    obtain ⟨a, b, -, rfl⟩ := hI
    have hA : IsSigmaAlgebra (sigmaGenOf HalfLines) := sigmaGenOf_isSigmaAlgebra HalfLines
    have hIoi_mem : Set.Ioi a ∈ HalfLines := by
      rw [HalfLines]
      exact ⟨a, rfl⟩
    have hIoi : Set.Ioi a ∈ sigmaGenOf HalfLines := subset_sigmaGenOf HalfLines hIoi_mem
    -- `(-∞,b)` 属于 Σ₂（笔记第 255 行写作 `(b,∞)^c`，修正见 `iio_mem_sigmaGenOf_halfLines`）
    have hIio : Set.Iio b ∈ sigmaGenOf HalfLines := iio_mem_sigmaGenOf_halfLines b
    have hIoo : Set.Ioo a b = Set.Ioi a ∩ Set.Iio b := by
      ext x
      simp only [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio]
    rw [hIoo]
    exact hA.inter_mem hIoi hIio
  have h2 : borelFamily (X := ℝ) = sigmaGenOf HalfLines := by
    refine le_antisymm ?_ h2_fwd
    calc borelFamily (X := ℝ) = sigmaGenOf BoundedOpenIntervals := h1
      _ ⊆ sigmaGenOf HalfLines := sigmaGenOf_minimal (sigmaGenOf_isSigmaAlgebra HalfLines) h2_bwd

  refine ⟨h1, h2, fun N => ?_⟩

  -- ═══════════════ (3) ℝ^N：有界开盒族（LaTeX 第 259–264 行）═══════════════
  -- 「每个开集是可数个有界开盒之并」
  have hbox_bwd : borelFamily (X := Fin N → ℝ) ⊆ sigmaGenOf (BoundedOpenBoxes N) := by
    refine sigmaGenOf_minimal (sigmaGenOf_isSigmaAlgebra (BoundedOpenBoxes N)) ?_
    have hopen : {u : Set (Fin N → ℝ) | IsOpen u} ⊆ sigmaGenOf (RatBoxes N) :=
      isOpen_subset_sigmaGenOf_ratBoxes N
    exact hopen.trans (sigmaGenOf_mono (ratBoxes_subset N))
  -- 「每个有界开盒是开集，故生成 σ-代数含于 B(ℝ^N)」
  have hbox_fwd : sigmaGenOf (BoundedOpenBoxes N) ⊆ borelFamily (X := Fin N → ℝ) := by
    refine sigmaGenOf_minimal (sigmaGenOf_isSigmaAlgebra {U : Set (Fin N → ℝ) | IsOpen U}) ?_
    rintro B hB
    rw [BoundedOpenBoxes] at hB
    obtain ⟨a, b, -, rfl⟩ := hB
    exact mem_borelFamily_of_isOpen (isOpen_boundedBox a b)
  have hbox : borelFamily (X := Fin N → ℝ) = sigmaGenOf (BoundedOpenBoxes N) :=
    le_antisymm hbox_bwd hbox_fwd

  -- ═══════════════ (3') ℝ^N：半空间族（LaTeX 第 261–264 行）═══════════════
  -- 「每个半空间是开集」
  have hhalf_fwd : sigmaGenOf (HalfSpaces N) ⊆ borelFamily (X := Fin N → ℝ) := by
    refine sigmaGenOf_minimal (sigmaGenOf_isSigmaAlgebra {U : Set (Fin N → ℝ) | IsOpen U}) ?_
    rintro B hB
    rw [HalfSpaces] at hB
    obtain ⟨i, a, hB | hB⟩ := hB
    · rw [hB]
      have hset : {x : Fin N → ℝ | a < x i} = (fun p : Fin N → ℝ => p i) ⁻¹' (Set.Ioi a) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
      rw [hset]
      exact mem_borelFamily_of_isOpen ((isOpen_Ioi (a := a)).preimage (continuous_apply i))
    · rw [hB]
      have hset : {x : Fin N → ℝ | x i < a} = (fun p : Fin N → ℝ => p i) ⁻¹' (Set.Iio a) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
      rw [hset]
      exact mem_borelFamily_of_isOpen ((isOpen_Iio (a := a)).preimage (continuous_apply i))
  -- 「有界开盒 = ⋂_i {x | x_i ∈ (a_i,b_i)}，而 {x | x_i ∈ (a_i,b_i)} = {x_i > a_i} ∩ {x_i < b_i}」
  have hhalf_bwd : borelFamily (X := Fin N → ℝ) ⊆ sigmaGenOf (HalfSpaces N) := by
    rw [hbox]
    refine sigmaGenOf_minimal (sigmaGenOf_isSigmaAlgebra (HalfSpaces N)) ?_
    rintro B hB
    rw [BoundedOpenBoxes] at hB
    obtain ⟨a, b, -, rfl⟩ := hB
    have hA : IsSigmaAlgebra (sigmaGenOf (HalfSpaces N)) :=
      sigmaGenOf_isSigmaAlgebra (HalfSpaces N)
    -- 每个坐标带 `{x | x_i ∈ (a_i,b_i)} = {x_i > a_i} ∩ {x_i < b_i}` 属于 Σ
    have hcoord : ∀ i : Fin N,
        ({x : Fin N → ℝ | a i < x i} ∩ {x : Fin N → ℝ | x i < b i}) ∈
          sigmaGenOf (HalfSpaces N) := by
      intro i
      refine hA.inter_mem ?_ ?_
      · refine subset_sigmaGenOf (HalfSpaces N) ?_
        rw [HalfSpaces]
        exact ⟨i, a i, Or.inl rfl⟩
      · refine subset_sigmaGenOf (HalfSpaces N) ?_
        rw [HalfSpaces]
        exact ⟨i, b i, Or.inr rfl⟩
    -- 有界开盒是这些坐标带的有限交
    have hbox_eq : {x : Fin N → ℝ | ∀ i, a i < x i ∧ x i < b i}
        = ⋂ i : Fin N, ({x : Fin N → ℝ | a i < x i} ∩ {x : Fin N → ℝ | x i < b i}) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    rw [hbox_eq]
    -- σ-代数对 `Fin N` 指标族的交封闭（经由 `generateFrom` 的可测集语言）
    have hcoord' : ∀ i : Fin N, MeasurableSet[MeasurableSpace.generateFrom (HalfSpaces N)]
        ({x : Fin N → ℝ | a i < x i} ∩ {x : Fin N → ℝ | x i < b i}) := by
      intro i
      have h := hcoord i
      simpa only [sigmaGenOf_eq_generateFrom, Set.mem_ofPred_eq] using h
    have hgoal : MeasurableSet[MeasurableSpace.generateFrom (HalfSpaces N)]
        (⋂ i : Fin N, ({x : Fin N → ℝ | a i < x i} ∩ {x : Fin N → ℝ | x i < b i})) :=
      MeasurableSet.iInter hcoord'
    simpa only [sigmaGenOf_eq_generateFrom, Set.mem_ofPred_eq] using hgoal
  exact ⟨hbox, le_antisymm hhalf_bwd hhalf_fwd⟩

end LeanProject.MeasureNotes
