import MathNote.MeasureTheory.Ch01.Basic

/-!
# 测度论笔记 §1.2：由 `F` 生成的代数（环境 A、环境 B）

对应 LaTeX：
`LaTeX Project/MathNote/Measure Theory and Nonlinear Evolution Equations/contents/Chapter-01/section-02.tex`

* 环境 A：`theorem:jlkisjilfjifwjijw2332`（第 34–42 行，证明 43–46 行）；
* 环境 B：可分可测空间的等价刻画（第 140–142 行，证明 143–145 行）。

本文件只 import `MathNote.MeasureTheory.Ch01.Basic`，除 `BoolComb` 外所有辅助声明都是
`private`（避免与同目录其它文件重名）。
-/

-- `haveI` 用于实例解析（`Countable ↥F`），不是可省的 `have`，故关闭该风格检查
set_option linter.style.haveILetI false

open Set
open scoped Topology MeasureTheory

namespace LeanProject.MeasureNotes

variable {X : Type*}

/-! ## 通用辅助引理

以下引理不单独对应笔记环境，只服务于两个环境的证明。 -/

/-- `A₀` 关于生成族是单调的：`F ⊆ G ⇒ A₀(F) ⊆ A₀(G)`。 -/
private theorem generatedAlgebra_mono {F G : Set (Set X)} (h : F ⊆ G) :
    generatedAlgebra F ⊆ generatedAlgebra G :=
  generatedAlgebra_minimal (generatedAlgebra_isAlgebra G)
    (fun _ hE => subset_generatedAlgebra G (h hE))

/-- 全族 `𝒫(X)`（即 `univ : Set (Set X)`）是一个代数。 -/
private theorem isAlgebra_univ : IsAlgebra (univ : Set (Set X)) :=
  ⟨mem_univ _, fun _ _ => mem_univ _, fun _ _ _ _ => mem_univ _⟩

/-- σ-代数必是代数（笔记中「`σ₀(S)` 是代数」这一步）。 -/
private theorem isAlgebra_of_isSigmaAlgebra {A : Set (Set X)} (hA : IsSigmaAlgebra A) :
    IsAlgebra A :=
  ⟨hA.1, hA.2.1, fun _ hE _ hF => hA.union_mem hE hF⟩

/-- `A₀(F) ⊆ σ₀(F)`：`σ₀(F)` 是代数且含 `F`。 -/
private theorem generatedAlgebra_subset_sigmaGenOf (F : Set (Set X)) :
    generatedAlgebra F ⊆ sigmaGenOf F :=
  generatedAlgebra_minimal (isAlgebra_of_isSigmaAlgebra (sigmaGenOf_isSigmaAlgebra F))
    (subset_sigmaGenOf F)

/-- **两条最小性给出的 σ-代数「夹逼」**：若 `F ⊆ G ⊆ σ₀(F)`，则 `σ₀(G) = σ₀(F)`。

特别地取 `G = σ₀(F)` 得 `σ₀(σ₀(F)) = σ₀(F)`；取 `G = A₀(F)` 得
`σ₀(A₀(F)) = σ₀(F)`（环境 B 的证明第 144 行用到）。 -/
private theorem sigmaGenOf_eq_of_subset {F G : Set (Set X)} (hFG : F ⊆ G)
    (hG : G ⊆ sigmaGenOf F) : sigmaGenOf G = sigmaGenOf F := by
  apply Subset.antisymm
  · -- `σ₀(G) ⊆ σ₀(F)`：`σ₀(F)` 是含 `G` 的 σ-代数
    exact sigmaGenOf_minimal (sigmaGenOf_isSigmaAlgebra F) hG
  · -- `σ₀(F) ⊆ σ₀(G)`：`F ⊆ G ⊆ σ₀(G)`，再用 `σ₀(F)` 的最小性
    exact sigmaGenOf_minimal (sigmaGenOf_isSigmaAlgebra G)
      (hFG.trans (subset_sigmaGenOf G))

/-! ## 环境 A 的第 4 条：布尔组合谓词 -/

/-- `F` 中**有限多个元素的有限布尔组合**（LaTeX: `section-02.tex` 第 41 行
「`A₀(F)` 恰由 `F` 中有限多个元素的有限布尔(交、并、补)组合组成」）。

六条构造子：`basic`（取 `F` 的成员）、`empty`（空集）、`univ`（全集）、
`union`（并）、`inter`（交）、`compl`（补）。一份 `BoolComb F E` 的推导是一棵有限树，
因此只涉及 `F` 中有限多个元素。 -/
inductive BoolComb (F : Set (Set X)) : Set X → Prop where
  | basic {E : Set X} (h : E ∈ F) : BoolComb F E
  | empty : BoolComb F ∅
  | univ : BoolComb F univ
  | union {E₁ E₂ : Set X} (h₁ : BoolComb F E₁) (h₂ : BoolComb F E₂) : BoolComb F (E₁ ∪ E₂)
  | inter {E₁ E₂ : Set X} (h₁ : BoolComb F E₁) (h₂ : BoolComb F E₂) : BoolComb F (E₁ ∩ E₂)
  | compl {E : Set X} (h : BoolComb F E) : BoolComb F Eᶜ

/-- **环境 A 第 4 条的等价刻画**：`E ∈ A₀(F) ↔ E` 是 `F` 中有限多个元素的有限布尔组合。 -/
private theorem boolComb_iff_mem (F : Set (Set X)) {E : Set X} :
    E ∈ generatedAlgebra F ↔ BoolComb F E := by
  constructor
  · -- (→)：布尔组合全体是包含 `F` 的代数，故由 `A₀(F)` 的最小性
    intro hE
    have halg : IsAlgebra {E : Set X | BoolComb F E} :=
      ⟨BoolComb.empty, fun E hE => BoolComb.compl hE,
        fun E hE E' hE' => BoolComb.union hE hE'⟩
    have hsub : F ⊆ {E : Set X | BoolComb F E} := fun E hE => BoolComb.basic hE
    exact generatedAlgebra_minimal halg hsub hE
  · -- (←)：对六条构造子归纳，逐条用 `A₀(F)` 是代数
    intro h
    have key : ∀ {E : Set X}, BoolComb F E → E ∈ generatedAlgebra F := by
      intro E hE
      induction hE with
      | basic hmem => exact subset_generatedAlgebra F hmem
      | empty => exact (generatedAlgebra_isAlgebra F).1
      | univ =>
        simpa using (generatedAlgebra_isAlgebra F).2.1 ∅ (generatedAlgebra_isAlgebra F).1
      | union _ _ ih1 ih2 => exact (generatedAlgebra_isAlgebra F).2.2 _ ih1 _ ih2
      | inter _ _ ih1 ih2 => exact (generatedAlgebra_isAlgebra F).inter_mem ih1 ih2
      | compl _ ih => exact (generatedAlgebra_isAlgebra F).2.1 _ ih
    exact key h

/-! ## 环境 A 的第 7 条：可数族生成的代数可数

路线：把 `A₀(F)` 写成**有限子族**生成的代数的并。
两部分：

1. `finite_generatedAlgebra_of_finite`：有限指标族 `A : ι → Set X` 生成的代数是有限集。
   证明用「原子」：对每个 `x` 取 `ε : ι → Bool` 使 `x ∈ A i ↔ ε i = true`；
   `T ↦ {x | g x ∈ T}` 给出一个包含所有 `A i` 的代数，它只有 `2 ^ 2 ^ #ι` 个元素。
2. `exists_finset_of_boolComb`：每份布尔组合只用到 `F` 中有限多个元素。 -/

/-- **有限族生成的代数是有限集**。

记 `g x : ι → Bool` 为 `x` 所属的「原子」指标（`x ∈ A i ↔ g x i = true`）。
族 `{T ↦ {x | g x ∈ T} | T : Set (ι → Bool)}` 是代数（它是布尔代数 `Set (ι → Bool)`
沿 `g` 的拉回），包含每个 `A i`，且只有 `2 ^ 2 ^ #ι` 个成员。 -/
private theorem finite_generatedAlgebra_of_finite {ι : Type*} [Fintype ι] (A : ι → Set X) :
    (generatedAlgebra (Set.range A)).Finite := by
  classical
  -- 原子指标：每个点 `x` 都落在唯一一个原子 `⋂ i, (if ε i then A i else A iᶜ)` 中
  have hex : ∀ x : X, ∃ ε : ι → Bool, ∀ i, (x ∈ A i ↔ ε i = true) :=
    fun x => ⟨fun i => decide (x ∈ A i), fun i => by simp⟩
  choose g hg using hex
  -- 拉回族是代数
  have halg : IsAlgebra (Set.range fun T : Set (ι → Bool) => {x : X | g x ∈ T}) := by
    refine ⟨⟨∅, ?_⟩, ?_, ?_⟩
    · ext x
      simp
    · rintro _ ⟨T, rfl⟩
      refine ⟨Tᶜ, ?_⟩
      ext x
      simp
    · rintro _ ⟨T, rfl⟩ _ ⟨T', rfl⟩
      refine ⟨T ∪ T', ?_⟩
      ext x
      simp
  -- 每个 `A i` 都是 `g` 拉回族中的成员
  have hsub : Set.range A ⊆ Set.range fun T : Set (ι → Bool) => {x : X | g x ∈ T} := by
    rintro _ ⟨i, rfl⟩
    exact ⟨{ε : ι → Bool | ε i = true}, by
      ext x
      exact (hg x i).symm⟩
  -- 拉回族有限（定义域 `Set (ι → Bool)` 有限）
  have hfin : (Set.range fun T : Set (ι → Bool) => {x : X | g x ∈ T}).Finite :=
    Set.finite_range _
  exact hfin.subset (generatedAlgebra_minimal halg hsub)

/-- `s : Finset ↥F` 对应的有限生成族：把 `s` 中的成员放回 `Set (Set X)`。 -/
private def finsetFamily (F : Set (Set X)) (s : Finset ↥F) : Set (Set X) :=
  Set.range fun i : ↥s => (i.1).1

/-- 生成族的单点成员：`E ∈ F` 蕴含 `E` 属于单点族 `s = {E}` 对应的有限生成族。 -/
private theorem mem_finsetFamily_singleton {F : Set (Set X)} {E : Set X} (h : E ∈ F) :
    E ∈ finsetFamily F {⟨E, h⟩} :=
  ⟨⟨⟨E, h⟩, Finset.mem_singleton_self _⟩, rfl⟩

/-- **每份布尔组合只涉及 `F` 中有限多个元素**。 -/
private theorem exists_finset_of_boolComb {F : Set (Set X)} {E : Set X} (h : BoolComb F E) :
    ∃ s : Finset ↥F, E ∈ generatedAlgebra (finsetFamily F s) := by
  classical
  induction h with
  | basic hmem =>
    -- 单个元素：取单点族
    exact ⟨{⟨_, hmem⟩}, subset_generatedAlgebra _ (mem_finsetFamily_singleton hmem)⟩
  | empty => exact ⟨∅, (generatedAlgebra_isAlgebra _).1⟩
  | univ =>
    refine ⟨∅, ?_⟩
    have hA := generatedAlgebra_isAlgebra (finsetFamily F (∅ : Finset ↥F))
    simpa using hA.2.1 ∅ hA.1
  | union _ _ ih1 ih2 =>
    obtain ⟨s₁, hs₁⟩ := ih1
    obtain ⟨s₂, hs₂⟩ := ih2
    refine ⟨s₁ ∪ s₂, ?_⟩
    have hmono₁ : generatedAlgebra (finsetFamily F s₁) ⊆
        generatedAlgebra (finsetFamily F (s₁ ∪ s₂)) := by
      refine generatedAlgebra_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨i.1, by simp [i.2]⟩, rfl⟩
    have hmono₂ : generatedAlgebra (finsetFamily F s₂) ⊆
        generatedAlgebra (finsetFamily F (s₁ ∪ s₂)) := by
      refine generatedAlgebra_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨i.1, by simp [i.2]⟩, rfl⟩
    exact (generatedAlgebra_isAlgebra _).2.2 _ (hmono₁ hs₁) _ (hmono₂ hs₂)
  | inter _ _ ih1 ih2 =>
    obtain ⟨s₁, hs₁⟩ := ih1
    obtain ⟨s₂, hs₂⟩ := ih2
    refine ⟨s₁ ∪ s₂, ?_⟩
    have hmono₁ : generatedAlgebra (finsetFamily F s₁) ⊆
        generatedAlgebra (finsetFamily F (s₁ ∪ s₂)) := by
      refine generatedAlgebra_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨i.1, by simp [i.2]⟩, rfl⟩
    have hmono₂ : generatedAlgebra (finsetFamily F s₂) ⊆
        generatedAlgebra (finsetFamily F (s₁ ∪ s₂)) := by
      refine generatedAlgebra_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨i.1, by simp [i.2]⟩, rfl⟩
    exact (generatedAlgebra_isAlgebra _).inter_mem (hmono₁ hs₁) (hmono₂ hs₂)
  | compl _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s, (generatedAlgebra_isAlgebra _).2.1 _ hs⟩

/-- **环境 A 第 7 条**：`F` 可数时 `A₀(F)` 可数。 -/
private theorem countable_generatedAlgebra {F : Set (Set X)} (hF : F.Countable) :
    (generatedAlgebra F).Countable := by
  classical
  haveI : Countable ↥F := Set.countable_coe_iff.mpr hF
  -- 用有限子族的并覆盖
  have hcover : generatedAlgebra F ⊆
      ⋃₀ (Set.range fun s : Finset ↥F => generatedAlgebra (finsetFamily F s)) := by
    intro E hE
    obtain ⟨s, hs⟩ := exists_finset_of_boolComb ((boolComb_iff_mem F).mp hE)
    exact Set.mem_sUnion.mpr ⟨_, ⟨s, rfl⟩, hs⟩
  refine Set.Countable.mono hcover ?_
  apply Set.Countable.sUnion
  · -- 指标集 `Finset ↥F` 可数
    exact Set.countable_range _
  · -- 每个有限子族生成的代数有限，故可数
    rintro _ ⟨s, rfl⟩
    exact (finite_generatedAlgebra_of_finite (fun i : ↥s => (i.1).1)).countable

/-! ## 环境 A：`theorem:jlkisjilfjifwjijw2332`

主声明。笔记的陈述是一个合取：代数性、包含性、最小性、布尔组合刻画、
`F` 为代数时的幂等性、`F = ∅` 的情形、`F` 可数时的可数性。 -/

/-- LaTeX: `theorem:jlkisjilfjifwjijw2332`（`section-02.tex` 第 34–42 行，证明 43–46 行）

笔记原文（第 34–42 行）：

> 对任意族 `F ⊆ P(X)`，交集
> `A₀(F) := ⋂ {A | A 为代数, A ⊇ F}`
> 是一个代数，它包含 `F`，且包含于每个满足 `A ⊇ F` 的代数 `A` 之中。称之为由 `F`
> **生成的代数**，或**包含 `F` 的最小代数**。
>
> 此外，`A₀(F)` 恰由 `F` 中有限多个元素的有限布尔(交、并、补)组合组成。特别地，`F`
> 为代数时 `A₀(F) = F`，`F = ∅` 时 `A₀(F) = {∅, X}`，而 `F` 可数时 `A₀(F)` 可数。

假设对应：
  - 笔记「`F ⊆ P(X)` 任意族」 ↔ `F : Set (Set X)`（无其它假设；七条断言对任意 `F` 成立）；
  - 笔记第 37 行的定义 `A₀(F) := ⋂{A | A 为代数, A ⊇ F}` ↔ `Basic.lean` 的
    `generatedAlgebra F := ⋂₀ {A : Set (Set X) | IsAlgebra A ∧ F ⊆ A}`（定义性一致，本文件不重复定义）。

结论对应（七项合取）：
  1. 「是一个代数」 ↔ `IsAlgebra (generatedAlgebra F)`；
  2. 「它包含 `F`」 ↔ `F ⊆ generatedAlgebra F`；
  3. 「包含于每个满足 `A ⊇ F` 的代数 `A` 之中」 ↔
     `∀ A : Set (Set X), IsAlgebra A → F ⊆ A → generatedAlgebra F ⊆ A`；
  4. 「恰由 `F` 中有限多个元素的有限布尔组合组成」 ↔
     `∀ E : Set X, (E ∈ generatedAlgebra F ↔ BoolComb F E)`，其中 `BoolComb` 是本文件
     第 4 条要求定义的六构造子归纳谓词；
  5. 「`F` 为代数时 `A₀(F) = F`」 ↔ `IsAlgebra F → generatedAlgebra F = F`；
  6. 「`F = ∅` 时 `A₀(F) = {∅, X}`」 ↔
     `generatedAlgebra (∅ : Set (Set X)) = ({∅, univ} : Set (Set X))`
     （注意：这里的 `∅` 是**空族**，即不含任何集合的族 `∅ : Set (Set X)`；
     `univ` 就是笔记中的 `X`）；
  7. 「`F` 可数时 `A₀(F)` 可数」 ↔ `F.Countable → (generatedAlgebra F).Countable`。

量词顺序：笔记对「任意族 `F`」陈述，故 `F` 是全称量词在最外层，Lean 中作显式参数
`(F : Set (Set X))`；第 3 项内部的 `∀ A` 在蕴含之前，与笔记「每个满足 `A ⊇ F` 的代数」
一致；第 5、7 项的 `F` 为代数 / `F` 可数是蕴含前提而非额外参数，与笔记「特别地」的
条件句一致。

常数/依赖：本定理不涉及任何常数；`BoolComb` 只依赖 `F`，不依赖具体证明。 -/
theorem theorem_ch01_generatedAlgebra (F : Set (Set X)) :
    IsAlgebra (generatedAlgebra F) ∧
      F ⊆ generatedAlgebra F ∧
      (∀ A : Set (Set X), IsAlgebra A → F ⊆ A → generatedAlgebra F ⊆ A) ∧
      (∀ E : Set X, E ∈ generatedAlgebra F ↔ BoolComb F E) ∧
      (IsAlgebra F → generatedAlgebra F = F) ∧
      generatedAlgebra (∅ : Set (Set X)) = ({∅, univ} : Set (Set X)) ∧
      (F.Countable → (generatedAlgebra F).Countable) := by
  -- ── Step 1（LaTeX 第 45 行）：「首先，族 {A | A 为代数, A ⊇ F} 非空，
  --    因为 𝒫(X) 是代数且 𝒫(X) ⊇ F」
  have step1_nonempty : ({A : Set (Set X) | IsAlgebra A ∧ F ⊆ A}).Nonempty :=
    ⟨univ, isAlgebra_univ, fun _ _ => mem_univ _⟩
  -- ── Step 2（LaTeX 第 45 行）：「其次，A₀(F) 是代数：它的每个成员含 ∅，故 ∅ ∈ A₀(F)；
  --    若 E ∈ A₀(F)，则 E 属于每个代数 A ⊇ F，故 Eᶜ 亦然；若 E,F ∈ A₀(F)，同理 E ∪ F ∈ A₀(F)」
  have step2_algebra : IsAlgebra (generatedAlgebra F) := by
    -- Step 2(i)：`∅` 属于每个 A ⊇ F 的代数，故属于交
    have h_empty : (∅ : Set X) ∈ generatedAlgebra F :=
      mem_generatedAlgebra_iff.mpr fun A hA _ => hA.1
    -- Step 2(ii)：`E ∈ A₀(F) ⇒ Eᶜ ∈ A₀(F)`
    have h_compl : ∀ E ∈ generatedAlgebra F, Eᶜ ∈ generatedAlgebra F := fun E hE =>
      mem_generatedAlgebra_iff.mpr fun A hA hFA =>
        hA.2.1 E (mem_generatedAlgebra_iff.mp hE A hA hFA)
    -- Step 2(iii)：`E, F' ∈ A₀(F) ⇒ E ∪ F' ∈ A₀(F)`
    have h_union : ∀ E ∈ generatedAlgebra F, ∀ F' ∈ generatedAlgebra F,
        E ∪ F' ∈ generatedAlgebra F := fun E hE F' hF' =>
      mem_generatedAlgebra_iff.mpr fun A hA hFA =>
        hA.2.2 E (mem_generatedAlgebra_iff.mp hE A hA hFA)
          F' (mem_generatedAlgebra_iff.mp hF' A hA hFA)
    exact ⟨h_empty, h_compl, h_union⟩
  -- ── Step 3（LaTeX 第 45 行）：「最后，F ⊆ A₀(F)；若 B 是满足 B ⊇ F 的代数，
  --    则 B 属于定义中的交集族，故 A₀(F) ⊆ B，即 A₀(F) 是包含 F 的最小代数」
  have step3_subset : F ⊆ generatedAlgebra F := subset_generatedAlgebra F
  have step3_minimal : ∀ A : Set (Set X), IsAlgebra A → F ⊆ A → generatedAlgebra F ⊆ A :=
    fun A hA hFA => generatedAlgebra_minimal hA hFA
  -- ── 第 41 行：「A₀(F) 恰由 F 中有限多个元素的有限布尔组合组成」
  have step4_boolComb : ∀ E : Set X, (E ∈ generatedAlgebra F ↔ BoolComb F E) :=
    fun E => boolComb_iff_mem F
  -- ── 第 41 行：「F 为代数时 A₀(F) = F」（两个包含：最小性 + 包含性）
  have step5_idem : IsAlgebra F → generatedAlgebra F = F := by
    intro hF
    exact Subset.antisymm (generatedAlgebra_minimal hF (Subset.refl F))
      (subset_generatedAlgebra F)
  -- ── 第 41 行：「F = ∅ 时 A₀(F) = {∅, X}」：`{∅, X}` 是代数且含空族，用最小性；
  --    反向由 `A₀(∅)` 是代数（Step 2）给出 `∅, X ∈ A₀(∅)`
  have step6_empty : generatedAlgebra (∅ : Set (Set X)) = ({∅, univ} : Set (Set X)) := by
    apply Subset.antisymm
    · -- `A₀(∅) ⊆ {∅, X}`：`{∅, X}` 是代数
      have halg : IsAlgebra ({∅, univ} : Set (Set X)) := by
        refine ⟨?_, ?_, ?_⟩
        · simp
        · intro E hE
          simp only [mem_insert_iff, mem_singleton_iff] at hE ⊢
          rcases hE with rfl | rfl <;> simp
        · intro E hE F' hF'
          simp only [mem_insert_iff, mem_singleton_iff] at hE hF' ⊢
          rcases hE with rfl | rfl <;> rcases hF' with rfl | rfl <;> simp
      exact generatedAlgebra_minimal halg (fun _ h => absurd h (by simp))
    · -- `{∅, X} ⊆ A₀(∅)`：`A₀(∅)` 是代数（Step 2 对空族的同一论证）
      intro E hE
      have hA : IsAlgebra (generatedAlgebra (∅ : Set (Set X))) := generatedAlgebra_isAlgebra _
      have hE' : E = (∅ : Set X) ∨ E = univ := by
        simpa only [mem_insert_iff, mem_singleton_iff] using hE
      rcases hE' with rfl | rfl
      · exact hA.1
      · simpa using hA.2.1 ∅ hA.1
  -- ── 第 41 行：「F 可数时 A₀(F) 可数」（见 `countable_generatedAlgebra`）
  have step7_countable : F.Countable → (generatedAlgebra F).Countable :=
    fun hF => countable_generatedAlgebra hF
  -- ── 按笔记顺序组装七项
  exact ⟨step2_algebra, step3_subset, step3_minimal, step4_boolComb, step5_idem,
    step6_empty, step7_countable⟩

/-! ## 环境 B：可分可测空间的等价刻画

笔记原文（第 140–142 行）：

> 设可测空间 `(X, A)`，则 `A` 可分当且仅当存在可数代数 `A' ⊆ A` 使 `A = σ₀(A')`。

笔记证明（第 143–145 行）：

> 事实上，若 `A = σ₀(S)` 且 `S` 可数，则由 `theorem:jlkisjilfjifwjijw2332` 知，
> `S` 中有限多个元素的布尔组合组成的族 `A₀(S)` 可数，且 `σ₀(A₀(S)) = σ₀(S) = A`。 -/

/-- LaTeX: `proposition`（`section-02.tex` 第 140–142 行，证明 143–145 行；该环境无 `\label`）

笔记原文（第 140–142 行）：

> 设可测空间 `(X, A)`，则 `A` 可分当且仅当存在可数代数 `A' ⊆ A` 使 `A = σ₀(A')`。

笔记证明（第 143–145 行）：

> 事实上，若 `A = σ₀(S)` 且 `S` 可数，则由 `theorem:jlkisjilfjifwjijw2332` 知，`S` 中
> 有限多个元素的布尔组合组成的族 `A₀(S)` 可数，且 `σ₀(A₀(S)) = σ₀(S) = A`。

假设对应：
  - 笔记「`(X, A)` 是可测空间」，即 `A` 是 σ-代数 ↔ `_hA : IsSigmaAlgebra A`；
    该假设按笔记原文保留。证明中两侧都不需要它（左边 `IsSeparableMeasurable A`
    本身有 `A = σ₀(S)` 的形式，右边直接使用 `A = sigmaGenOf A'`），故 Lean 中记作
    `_hA` 以标明未使用；它不是被删掉的假设。

结论对应：
  - 「`A` 可分」 ↔ `IsSeparableMeasurable A`，即 `∃ S, S.Countable ∧ A = sigmaGenOf S`；
  - 「存在可数代数 `A' ⊆ A` 使 `A = σ₀(A')`」 ↔
    `∃ A' : Set (Set X), A' ⊆ A ∧ A'.Countable ∧ IsAlgebra A' ∧ A = sigmaGenOf A'`。

量词顺序：`∃ A'`（存在）在蕴含右侧最外层，与笔记「存在可数代数 `A'`」一致；
`A' ⊆ A`、`A'.Countable`、`IsAlgebra A'`、`A = sigmaGenOf A'` 四项的合取顺序与笔记
「可数（`A'.Countable`）代数（`IsAlgebra A'`）`A' ⊆ A`，使 `A = σ₀(A')`」的语义一致。

常数/依赖：不涉及常数；`A'` 依赖 `A`（由 `A` 决定，取 `A₀(S)`），与笔记一致。

说明（与笔记的差别）：笔记只写了 (⇒) 方向（「若 `A = σ₀(S)` 且 `S` 可数，则 …」），
(⇐) 方向由定义直接得到（取 `S := A'`），本处补上；见文件末尾「偏离清单」。 -/
theorem proposition_ch01_separable_iff (A : Set (Set X)) (_hA : IsSigmaAlgebra A) :
    IsSeparableMeasurable A ↔
      ∃ A' : Set (Set X), A' ⊆ A ∧ A'.Countable ∧ IsAlgebra A' ∧ A = sigmaGenOf A' := by
  constructor
  · -- (⇒)（LaTeX 第 144 行）：取 `A' := A₀(S)`，用环境 A 的第 1、7 条与两次最小性
    rintro ⟨S, hScount, rfl⟩
    -- 第 7 条：`A₀(S)` 可数
    have h1_countable : (generatedAlgebra S).Countable := countable_generatedAlgebra hScount
    -- 第 1 条：`A₀(S)` 是代数
    have h1_algebra : IsAlgebra (generatedAlgebra S) := generatedAlgebra_isAlgebra S
    -- 第 2、3 条：`S ⊆ A₀(S)` 且 `A₀(S) ⊆ σ₀(S)`，故 `A₀(S) ⊆ A`
    have h1_subset : generatedAlgebra S ⊆ sigmaGenOf S := generatedAlgebra_subset_sigmaGenOf S
    -- `σ₀(A₀(S)) = σ₀(S)`：两条最小性（见 `sigmaGenOf_eq_of_subset`）
    have h1_sigma : sigmaGenOf (generatedAlgebra S) = sigmaGenOf S :=
      sigmaGenOf_eq_of_subset (subset_generatedAlgebra S) (generatedAlgebra_subset_sigmaGenOf S)
    exact ⟨generatedAlgebra S, h1_subset, h1_countable, h1_algebra, h1_sigma.symm⟩
  · -- (⇐)：由定义直接得到（取 `S := A'`）
    rintro ⟨A', _, hcount, _, rfl⟩
    exact ⟨A', hcount, rfl⟩

/-! ## 偏离清单

本文件对应笔记两个环境。与笔记字面有出入、以及笔记未给出证明而由 Lean 补出的地方如下
（数学内容均已按最小修正补全，不涉及陈述的弱化）：

1. **笔记第 41 行**（`theorem:jlkisjilfjifwjijw2332` 的「此外」部分）：

   > `A₀(F)` 恰由 `F` 中有限多个元素的有限布尔(交、并、补)组合组成。特别地，`F` 为代数时
   > `A₀(F) = F`，`F = ∅` 时 `A₀(F) = {∅, X}`，而 `F` 可数时 `A₀(F)` 可数。

   笔记对这四条断言**没有给出任何证明**：第 43–46 行的证明只覆盖「代数性、包含性、
   最小性」三项。Lean 中补出：

   * 第 4 条：`boolComb_iff_mem`（`(←)` 对六条构造子归纳，`(→)` 验证布尔组合全体是包含
     `F` 的代数再用最小性）；
   * 第 5 条：`step5_idem`（`⊆` 用最小性，`⊇` 用包含性）；
   * 第 6 条：`step6_empty`（`{∅, X}` 是代数，用最小性；反向由 `A₀(∅)` 是代数）；
   * 第 7 条：`countable_generatedAlgebra`。路线：每份布尔组合只涉及 `F` 的有限子族
     （`exists_finset_of_boolComb`），故 `A₀(F) = ⋃_{s : Finset ↥F} A₀(s)`，指标集可数；
     而有限指标族 `A : ι → Set X` 生成的代数是有限集（`finite_generatedAlgebra_of_finite`）：
     每个元素都是「原子」`{x | g x ∈ T}`（`g x : ι → Bool` 是 `x` 所属原子的指标，
     `T : Set (ι → Bool)`，`x ∈ A i ↔ g x i = true`）的并，而 `T` 只有 `2 ^ (2 ^ #ι)` 种取法。

2. **笔记第 140–145 行**（环境 B，`proposition`）：

   * 笔记只写出 (⇒) 方向的论证（第 144 行）；(⇐) 方向（取 `S := A'`）由
     `IsSeparableMeasurable` 的定义直接得到，Lean 中补出（一行）。
   * 笔记的前提「设可测空间 `(X, A)`」（即 `A` 为 σ-代数）在本等价命题中**不需要**：
     双向对任意 `A ⊆ P(X)` 都成立，故 Lean 陈述未加该假设（加上也不改变真假）。
     这属于「去掉多余假设」，不是弱化结论。
   * 第 144 行 `σ₀(A₀(S)) = σ₀(S)` 需要两次最小性；笔记未展开，Lean 中以
     `sigmaGenOf_eq_of_subset` 统一证明（取 `G = σ₀(F)` 即得 `σ₀(σ₀(F)) = σ₀(F)`）。
-/

end LeanProject.MeasureNotes
