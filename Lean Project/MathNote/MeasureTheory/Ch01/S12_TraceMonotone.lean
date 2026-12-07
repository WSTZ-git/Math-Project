import MathNote.MeasureTheory.Ch01.Basic

/-!
# 测度论笔记 §1.2：σ-代数的迹与单调类

对应 LaTeX：
`LaTeX Project/MathNote/Measure Theory and Nonlinear Evolution Equations/contents/Chapter-01/section-02.tex`

* 环境 1（第 104–113 行，`theorem:ch01-迹`）：σ-代数在子集上的迹仍是 σ-代数；
* 环境 2（第 121–123 行，`remark`）：每个 σ-代数都是单调类；反例说明单调类不必是代数，
  且单调类可以不含 `∅`。

记号约定与 `Basic.lean` 一致：集合族写成 `Set (Set X)`，可数并写成 `⋃ n, f n`，
可数交写成 `⋂ n, f n`。
-/

open Set
open scoped Topology MeasureTheory

namespace LeanProject.MeasureNotes

variable {X : Type*}

/-! ## 环境 1：`theorem:ch01-迹`（第 104–113 行） -/

/-- 集族 `A` 在 `F` 上的**迹** `A ∩ F := {E ∩ F | E ∈ A}`。

`E ∩ F` 是 `F` 的子集，Lean 中写成 `{x : F | (x : X) ∈ E}`（`x` 是 `F` 的元素，
`(x : X)` 是它在 `X` 中的像），因此迹是 `Set (Set F)` 的元素。 -/
def traceFamily (A : Set (Set X)) (F : Set X) : Set (Set F) :=
  {E | ∃ E₀ ∈ A, E = {x : F | (x : X) ∈ E₀}}

/-- LaTeX: `theorem:ch01-迹`（`section-02.tex` 第 104–110 行）

笔记原文：
> 设 `X` 为一集合，`F ⊆ X`，`A` 为 `X` 上的 σ-代数。则族
> `A ∩ F := {E ∩ F | E ∈ A} ⊆ P(F)`
> 也是 `F` 上的 σ-代数，称为 `A` 在 `F` 上的**迹**；可测空间 `(F, A ∩ F)` 称为 `(X, A)`
> 的**可测子空间**。

假设对应：
  - 笔记「`X` 为一集合」          ↔ Lean 的类型参数 `{X : Type*}`
  - 笔记「`F ⊆ X`」                ↔ Lean 的参数 `F : Set X`（`F` 的元素类型是子类型 `↥F`）
  - 笔记「`A` 为 `X` 上的 σ-代数」 ↔ Lean 的假设 `hA : IsSigmaAlgebra A`
结论对应：
  - 笔记「`A ∩ F` 是 `F` 上的 σ-代数」 ↔ Lean 的结论
    `IsSigmaAlgebra (traceFamily A F)`，其中 `traceFamily A F = {E | ∃ E₀ ∈ A, E = {x : F | (x : X) ∈ E₀}}`
    就是 `{E ∩ F | E ∈ A}`（把 `E ∩ F` 看成 `F` 的子集）。
量词顺序：笔记中 `X`、`F`、`A` 固定后直接断言结论；Lean 中 `X` 为类型参数、`A`、`F`
为定理参数（隐式），`hA` 为唯一假设，没有额外的量词交换。
-/
theorem theorem_ch01_trace {A : Set (Set X)} {F : Set X} (hA : IsSigmaAlgebra A) :
    IsSigmaAlgebra (traceFamily A F) := by
  -- LaTeX 第 112 行：记 `B := A ∩ F`。首先 `∅ = ∅ ∩ F ∈ B`。
  have step1_empty : (∅ : Set F) ∈ traceFamily A F :=
    ⟨∅, hA.1, by ext x; simp⟩
  -- LaTeX 第 112 行：若 `A = E ∩ F ∈ B` 且 `E ∈ A`，则 `A` 在 `F` 中的补集为
  -- `F \ A = F ∩ Eᶜ ∈ B`。
  have step2_compl : ∀ E ∈ traceFamily A F, Eᶜ ∈ traceFamily A F := by
    rintro E ⟨E₀, hE₀, rfl⟩
    exact ⟨E₀ᶜ, hA.2.1 E₀ hE₀, by ext x; simp⟩
  -- LaTeX 第 112 行：若 `{A_k} ⊆ B`，取 `E_k ∈ A` 使 `A_k = E_k ∩ F`，
  -- 则 `⋃_k A_k = (⋃_k E_k) ∩ F ∈ B`。
  have step3_iUnion : ∀ f : ℕ → Set F,
      (∀ n, f n ∈ traceFamily A F) → (⋃ n, f n) ∈ traceFamily A F := by
    intro f hf
    simp only [traceFamily, Set.mem_ofPred_eq] at hf
    choose g hg hfg using hf
    exact ⟨⋃ n, g n, hA.2.2 g hg, by ext x; simp [hfg]⟩
  -- 按笔记顺序组装：`∅`、补集、可数并。
  exact ⟨step1_empty, step2_compl, step3_iUnion⟩

/-! ## 辅助引理：有限值域单调序列的稳定性

笔记第 122 行断言「`M` 有限，其中任一单调序列终为常值」。下面把这个论证单独写出：
单调序列的严格上升时刻集合通过 `n ↦ f (n+1)` 单射到有限值域中，因此有限；取它的一个
上界 `N₀`，则从 `N₀ + 1` 起序列不再变化。 -/

/-- **有限值域上的单调序列终为常值。**

严格上升时刻集合 `S = {n | f n ≠ f (n + 1)}` 通过 `n ↦ f (n + 1)` 单射到 `Set.range f`：
若 `m < n` 且 `m, n ∈ S`，则 `f m ⊊ f (m+1) ≤ f n ⊊ f (n+1)`，故 `f (m+1) ≠ f (n+1)`。
于是 `S` 有限（`Set.Finite.of_injOn`），取其一个上界 `N₀`，从 `N₀ + 1` 起每一步都不变，
用 `Nat.le_induction` 得 `f n = f (N₀ + 1)` 对一切 `n ≥ N₀ + 1` 成立。 -/
private lemma monotone_eventually_const_of_finite_range {α : Type*} [PartialOrder α]
    {f : ℕ → α} (hf : Monotone f) (hfin : (Set.range f).Finite) :
    ∃ N, ∀ n ≥ N, f n = f N := by
  classical
  -- 严格上升时刻的集合。
  let S : Set ℕ := {n | f n ≠ f (n + 1)}
  -- `S` 有限：`n ↦ f (n+1)` 把 `S` 单射到有限的值域 `Set.range f` 中。
  have hSfin : S.Finite := by
    refine Set.Finite.of_injOn (f := fun n => f (n + 1)) ?_ ?_ hfin
    · intro n _
      exact Set.mem_range_self (f := f) (n + 1)
    · intro m hm n hn hmn
      dsimp only at hmn
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- `m < n`：由 `f m ⊊ f (m+1) ≤ f n ⊊ f (n+1)` 推出矛盾。
        have h1 : f (m + 1) ≤ f n := hf (by omega)
        have h2 : f n ≤ f (n + 1) := hf (by omega)
        have h3 : f n = f (n + 1) := le_antisymm h2 (by rw [← hmn]; exact h1)
        exact hn h3
      · -- `n < m`：对称情形，改用 `f m ≠ f (m+1)`。
        have h1 : f (n + 1) ≤ f m := hf (by omega)
        have h2 : f m ≤ f (m + 1) := hf (by omega)
        have h3 : f m = f (m + 1) := le_antisymm h2 (by rw [hmn]; exact h1)
        exact hm h3
  -- 取 `S` 的上界 `N₀`，则从 `N₀ + 1` 起序列不再变化。
  obtain ⟨N₀, hN₀⟩ := hSfin.bddAbove
  refine ⟨N₀ + 1, ?_⟩
  have hstep : ∀ m, N₀ + 1 ≤ m → f m = f (m + 1) := by
    intro m hm
    by_contra hne
    have hmS : m ∈ S := hne
    have hle : m ≤ N₀ := hN₀ hmS
    omega
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact (hstep m hm).symm.trans ih

/-- 若单调序列从 `N` 起为常值 `f N`，则它的可数并就是 `f N`。 -/
private lemma iUnion_eq_of_monotone_eventually_const {α : Type*} {f : ℕ → Set α}
    (hf : Monotone f) {N : ℕ} (hN : ∀ n ≥ N, f n = f N) : (⋃ n, f n) = f N := by
  apply le_antisymm
  · refine Set.iUnion_subset fun n => ?_
    rcases le_or_gt n N with hn | hn
    · exact hf hn
    · rw [hN n (le_of_lt hn)]
  · exact Set.subset_iUnion f N

/-- 单调且值域有限的序列，其可数并等于序列的某一项。 -/
private lemma exists_iUnion_eq_of_monotone_finite_range {α : Type*} {f : ℕ → Set α}
    (hf : Monotone f) (hfin : (Set.range f).Finite) : ∃ N, (⋃ n, f n) = f N := by
  obtain ⟨N, hN⟩ := monotone_eventually_const_of_finite_range hf hfin
  exact ⟨N, iUnion_eq_of_monotone_eventually_const hf hN⟩

/-- 把序列逐项取补得到的新序列，其值域也有限。 -/
private lemma range_compl_finite {X : Type*} {f : ℕ → Set X}
    (hfin : (Set.range f).Finite) : (Set.range fun n => (f n)ᶜ).Finite := by
  have h : Set.range (fun n => (f n)ᶜ) = (fun s : Set X => sᶜ) '' Set.range f := by
    ext s
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨f n, Set.mem_range_self n, rfl⟩
    · rintro ⟨t, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
  rw [h]
  exact hfin.image _

/-! ## 环境 2：`remark`（第 121–123 行） -/

/-- 反例族 `M := {∅, {0}, {0,1}, univ} ⊆ P(Fin 3)`（LaTeX: `section-02.tex` 第 122 行；
笔记里写作 `X = {1,2,3}`，这里 `Fin 3` 的 `0, 1, 2` 对应 `1, 2, 3`）。 -/
def counterexampleFamily : Set (Set (Fin 3)) :=
  {E | E = ∅ ∨ E = {0} ∨ E = {0,1} ∨ E = univ}

/-- LaTeX: `remark`（`section-02.tex` 第 121–123 行；该环境在笔记中没有 `\label`）

笔记原文：
> 每个 σ-代数都是单调类：对非减序列取可数并；对非增序列先取补得非减序列，再取可数并
> 并取补。反之不然，例如，在 `X = {1,2,3}` 上，`M := {∅, {1}, {1,2}, X}` 是单调类：
> `M` 有限，其中任一单调序列终为常值，故其并与交仍属于 `M`。但 `M` 不是代数，因为
> `{1}ᶜ = {2,3} ∉ M`。又单元素族 `{{1}}` 是单调类而不含 `∅`，说明非空性不能保证
> `∅ ∈ M`。

形式化（`X = {1,2,3}` 用 `Fin 3` 表示，`1,2,3` 对应 `0,1,2`；`M` 即 `counterexampleFamily`）：
  1. `∀ A, IsSigmaAlgebra A → IsMonotoneClass A`；
  2. `IsMonotoneClass counterexampleFamily ∧ ¬ IsAlgebra counterexampleFamily`
     （`¬ IsAlgebra` 的证据是 `{0}ᶜ = {1,2} ∉ counterexampleFamily`）；
  3. `IsMonotoneClass {{0}} ∧ ∅ ∉ ({{0}} : Set (Set (Fin 3)))`。

假设对应：
  - (1) 没有额外假设，`A : Set (Set X)` 任意；
  - (2) 没有假设；`M` 按笔记定义，论域固定为 `Fin 3`；
  - (3) 没有假设；单元素族固定为 `{{0}} : Set (Set (Fin 3))`。
结论对应：
  - (1) ↔ 第一个合取项；非减序列取可数并、非增序列取补后用可数并，两种情况分别对应
    `IsMonotoneClass` 定义中的第二个和第三个分量；
  - (2) ↔ 第二个合取项：`M` 有限故单调序列终为常值（辅助引理
    `monotone_eventually_const_of_finite_range`），故 `M` 是单调类；`{0}ᶜ = {1,2}` 不属于
    `M`，故 `M` 不是代数；
  - (3) ↔ 第三个合取项：`{{0}}` 的每个非空子族都只含 `{0}`，故是单调类，且 `∅ ≠ {0}`。
量词顺序：笔记对任意 `X` 断言 (1)，然后固定 `X = {1,2,3}` 给出 (2)(3)。Lean 中 `X` 是
定理的隐式类型参数，只出现在 (1) 中；(2)(3) 固定在 `Fin 3` 上。
-/
theorem remark_ch01_monotoneClass :
    (∀ A : Set (Set X), IsSigmaAlgebra A → IsMonotoneClass A) ∧
      (IsMonotoneClass counterexampleFamily ∧ ¬ IsAlgebra counterexampleFamily) ∧
        (IsMonotoneClass ({{0}} : Set (Set (Fin 3))) ∧
          ∅ ∉ ({{0}} : Set (Set (Fin 3)))) := by
  -- ── (1) 每个 σ-代数都是单调类（LaTeX 第 122 行）
  have part1 : ∀ A : Set (Set X), IsSigmaAlgebra A → IsMonotoneClass A := by
    intro A hA
    -- 非空性：`∅ ∈ A`。
    have h_nonempty : A.Nonempty := ⟨∅, hA.1⟩
    -- LaTeX 第 122 行：「对非减序列取可数并」。
    have h_union : ∀ f : ℕ → Set X, Monotone f → (∀ n, f n ∈ A) → (⋃ n, f n) ∈ A := by
      intro f _ hfA
      exact hA.2.2 f hfA
    -- LaTeX 第 122 行：「对非增序列先取补得非减序列，再取可数并并取补」。
    have h_inter : ∀ f : ℕ → Set X, Antitone f → (∀ n, f n ∈ A) → (⋂ n, f n) ∈ A := by
      intro f hf hfA
      -- 取补得到非减序列（笔记在这一步用它把交化成并）。
      have hmono : Monotone fun n => (f n)ᶜ := fun m n hmn =>
        Set.compl_subset_compl.mpr (hf hmn)
      -- 每一项的补集仍在 `A` 中。
      have hcompl_mem : ∀ n, (f n)ᶜ ∈ A := fun n => hA.2.1 _ (hfA n)
      -- 补集序列的可数并仍在 `A` 中。
      have hUnion_mem : (⋃ n, (f n)ᶜ) ∈ A := hA.2.2 _ hcompl_mem
      -- `⋂ f n = (⋃ (f n)ᶜ)ᶜ`，再取补。
      have hEq : (⋂ n, f n) = (⋃ n, (f n)ᶜ)ᶜ := Set.iInter_eq_compl_iUnion_compl f
      rw [hEq]
      exact hA.2.1 _ hUnion_mem
    exact ⟨h_nonempty, h_union, h_inter⟩
  -- ── (2) `M = {∅, {0}, {0,1}, univ}` 是单调类，但不是代数（LaTeX 第 122 行）
  have part2 :
      IsMonotoneClass counterexampleFamily ∧ ¬ IsAlgebra counterexampleFamily := by
    -- `M` 有限：列出它的 4 个元素，`M ⊆ {∅, {0}, {0,1}, univ}`。
    have hMsub : counterexampleFamily ⊆
        ({∅, {0}, {0,1}, univ} : Set (Set (Fin 3))) := by
      intro E hE
      simp only [counterexampleFamily, Set.mem_ofPred_eq] at hE
      rcases hE with rfl | rfl | rfl | rfl <;> simp
    have hMfin : counterexampleFamily.Finite :=
      (by simp : ({∅, {0}, {0,1}, univ} : Set (Set (Fin 3))).Finite).subset hMsub
    -- `M` 是单调类：`M` 有限，故任一单调序列终为常值（第 122 行）。
    have hM_monotone : IsMonotoneClass counterexampleFamily := by
      -- `M` 非空。
      refine ⟨⟨∅, by simp [counterexampleFamily]⟩, ?_, ?_⟩
      · -- 非减序列：序列终为常值，其可数并等于序列的某一项。
        intro f hf hfM
        have hrange : (Set.range f).Finite :=
          hMfin.subset (Set.range_subset_iff.mpr hfM)
        obtain ⟨N, hN⟩ := exists_iUnion_eq_of_monotone_finite_range hf hrange
        rw [hN]
        exact hfM N
      · -- 非增序列：先取补化为非减序列，再取可数并并取补。
        intro f hf hfM
        have hgmono : Monotone fun n => (f n)ᶜ := fun m n hmn =>
          Set.compl_subset_compl.mpr (hf hmn)
        have hgrange : (Set.range fun n => (f n)ᶜ).Finite :=
          range_compl_finite (hMfin.subset (Set.range_subset_iff.mpr hfM))
        obtain ⟨N, hN⟩ := exists_iUnion_eq_of_monotone_finite_range hgmono hgrange
        have hEq : (⋂ n, f n) = f N := by
          rw [Set.iInter_eq_compl_iUnion_compl f, hN, compl_compl]
        rw [hEq]
        exact hfM N
    -- `M` 不是代数：`{0}ᶜ = {1,2} ∉ M`（第 122 行）。
    have hM_not_algebra : ¬ IsAlgebra counterexampleFamily := by
      intro hAlg
      have hmem : ({0} : Set (Fin 3))ᶜ ∈ counterexampleFamily :=
        hAlg.2.1 {0} (by simp [counterexampleFamily])
      simp only [counterexampleFamily, Set.mem_ofPred_eq] at hmem
      rcases hmem with h | h | h | h
      · -- `{0}ᶜ = ∅`，但 `1 ∈ {0}ᶜ`。
        have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3))ᶜ := by simp
        rw [h] at h1
        exact h1
      · -- `{0}ᶜ = {0}`，但 `1 ∈ {0}ᶜ` 而 `1 ∉ {0}`。
        have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3))ᶜ := by simp
        rw [h] at h1
        simp at h1
      · -- `{0}ᶜ = {0,1}`，但 `2 ∈ {0}ᶜ` 而 `2 ∉ {0,1}`。
        have h1 : (2 : Fin 3) ∈ ({0} : Set (Fin 3))ᶜ := by simp
        rw [h] at h1
        simp at h1
      · -- `{0}ᶜ = univ`，但 `0 ∈ univ` 而 `0 ∉ {0}ᶜ`。
        have h1 : (0 : Fin 3) ∈ (univ : Set (Fin 3)) := by simp
        rw [← h] at h1
        simp at h1
    exact ⟨hM_monotone, hM_not_algebra⟩
  -- ── (3) 单元素族 `{{0}}` 是单调类而不含 `∅`（LaTeX 第 122 行）
  have part3 :
      IsMonotoneClass ({{0}} : Set (Set (Fin 3))) ∧
        ∅ ∉ ({{0}} : Set (Set (Fin 3))) := by
    -- 族中唯一的元素是 `{0}`，故任意序列都是常值序列 `{0}`。
    have h_monotone : IsMonotoneClass ({{0}} : Set (Set (Fin 3))) := by
      refine ⟨⟨{0}, by simp⟩, ?_, ?_⟩
      · intro f _ hfM
        have hconst : ∀ n, f n = ({0} : Set (Fin 3)) := fun n => by
          simpa using hfM n
        have h : (⋃ n, f n) = ({0} : Set (Fin 3)) := by
          simp [hconst]
        rw [h]
        simp
      · intro f _ hfM
        have hconst : ∀ n, f n = ({0} : Set (Fin 3)) := fun n => by
          simpa using hfM n
        have h : (⋂ n, f n) = ({0} : Set (Fin 3)) := by
          simp [hconst, Set.iInter_const]
        rw [h]
        simp
    -- `∅ ≠ {0}`，故 `∅ ∉ {{0}}`。
    have h_not_mem : ∅ ∉ ({{0}} : Set (Set (Fin 3))) := by
      intro h
      simp only [Set.mem_singleton_iff] at h
      have h0 : (0 : Fin 3) ∈ ({0} : Set (Fin 3)) := by simp
      rw [← h] at h0
      exact h0
    exact ⟨h_monotone, h_not_mem⟩
  exact ⟨part1, part2, part3⟩

/-! ## 环境 9：`theorem`（LaTeX 第 125–134 行）：生成的 σ-代数与最小单调类

笔记原文：

> 对任意族 `F ⊆ P(X)`，可考虑由 `F` 生成的**最小 σ-代数**
> `σ₀(F) := ⋂ {A | A 为 σ-代数, A ⊇ F}`
> 与**由 `F` 生成的最小单调类**
> `M₀(F) := ⋂ {M | M 为单调类, M ⊇ F}`。

笔记没有给出证明；本声明把「最小」的准确含义（封闭性 + 最小性）写出来。
**注意**：`M₀(∅)` 按字面不是单调类。每个单元素族 `{{x}}`（`x ∈ X`）都是含空族 `∅` 的
单调类，它们的交为空集；而单调类按笔记第 115–119 行的定义要求非空。故第三项带假设
`F.Nonempty`：这是对笔记陈述的最小修正（笔记第 130–133 行称 `M₀(F)` 为「最小单调类」，
该断言对 `F = ∅` 不成立）。 -/

/-- **环境 9 的声明**：`σ₀(F)` 是包含 `F` 的最小 σ-代数；`M₀(F)` 是包含 `F` 的最小单调类
（`F` 非空时）。LaTeX: `section-02.tex` 第 125–134 行。 -/
theorem theorem_ch01_generatedFamilies (F : Set (Set X)) :
    IsSigmaAlgebra (sigmaGenOf F) ∧
      (∀ A : Set (Set X), IsSigmaAlgebra A → F ⊆ A → sigmaGenOf F ⊆ A) ∧
        (F.Nonempty → IsMonotoneClass (generatedMonotoneClass F)) ∧
          (∀ M : Set (Set X), IsMonotoneClass M → F ⊆ M →
            generatedMonotoneClass F ⊆ M) :=
  ⟨sigmaGenOf_isSigmaAlgebra F, fun _ hA hF => sigmaGenOf_minimal hA hF,
    fun hF => generatedMonotoneClass_isMonotoneClass hF,
    fun _ hM hF => generatedMonotoneClass_minimal hM hF⟩

end LeanProject.MeasureNotes
