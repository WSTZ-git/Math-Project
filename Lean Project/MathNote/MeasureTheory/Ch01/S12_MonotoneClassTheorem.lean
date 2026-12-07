import MathNote.MeasureTheory.Ch01.Basic

/-!
# §1.2 单调类定理（`theorem:ch01-单调类定理`）

对应 LaTeX：`LaTeX Project/MathNote/Measure Theory and Nonlinear Evolution Equations/
contents/Chapter-01/section-02.tex` 第 147–179 行。

本文件只含笔记中这一个定理环境；其证明严格按笔记的五步展开，
每一步对应一个具名 `have`，注释标明笔记行号。
-/

open Set
open scoped Topology MeasureTheory

namespace LeanProject.MeasureNotes

variable {X : Type*}

/-- **单调类定理**（LaTeX: `theorem:ch01-单调类定理`，`section-02.tex` 第 147–149 行，
证明第 150–179 行）。

笔记原文：

> 设 `A ⊆ P(X)` 为一代数。则最小单调类 `M₀(A)` 与最小 σ-代数 `σ₀(A)` 重合。

假设对应：
  - 笔记「`A ⊆ P(X)`」          ↔ `A : Set (Set X)`；
  - 笔记「`A` 为一代数」         ↔ `hA : IsAlgebra A`（`Basic.lean` 中 `IsAlgebra A` 即笔记
    第 26–31 行的定义：`∅ ∈ A`、对补集封闭、对二元并封闭）。

结论对应：
  - 笔记「`M₀(A)` 与 `σ₀(A)` 重合」 ↔ `generatedMonotoneClass A = sigmaGenOf A`。
    其中 `generatedMonotoneClass A = ⋂₀ {M | IsMonotoneClass M ∧ A ⊆ M}`、
    `sigmaGenOf A = ⋂₀ {S | IsSigmaAlgebra S ∧ A ⊆ S}`，与笔记第 125–133 行的定义一致。

量词顺序：笔记的「对任意代数 `A`」 ↔ Lean 的 `∀ {A : Set (Set X)}, IsAlgebra A → ...`
（`A` 与 `X` 都是全称量化，没有交换或特化）。

证明按笔记五步组织：第一步（第 152 行）、第二步（第 154–158 行）、第三步（第 160–170 行）、
第四步（第 172–176 行）、第五步（第 178 行）。 -/
theorem theorem_ch01_monotoneClassTheorem :
    ∀ {A : Set (Set X)}, IsAlgebra A → generatedMonotoneClass A = sigmaGenOf A := by
  intro A hA
  -- `A` 非空（由 `hA.1 : ∅ ∈ A` 给出），这是 `M₀(A)` 为单调类所必需的。
  have hAne : A.Nonempty := ⟨∅, hA.1⟩
  have hM0mono : IsMonotoneClass (generatedMonotoneClass A) :=
    generatedMonotoneClass_isMonotoneClass (F := A) hAne

  -- ── 第一步（LaTeX 第 152 行）：∅ ∈ M₀(A)
  -- 「由 A 为代数得 ∅ ∈ A，而 A ⊆ M₀(A)。」
  have step1_empty : ∅ ∈ generatedMonotoneClass A :=
    subset_generatedMonotoneClass A hA.1

  -- ── 第二步（LaTeX 第 154–158 行）：M₀(A) 对补集封闭
  -- 令 Ã := {E ∈ M₀(A) | Eᶜ ∈ M₀(A)}。
  -- 先证 A ⊆ Ã：「由 A 对补集封闭及 A ⊆ M₀(A) 得 A ⊆ Ã。」
  have step2_subset :
      A ⊆ {E : Set X | E ∈ generatedMonotoneClass A ∧ Eᶜ ∈ generatedMonotoneClass A} := by
    intro E hE
    exact ⟨subset_generatedMonotoneClass A hE,
      subset_generatedMonotoneClass A (hA.2.1 E hE)⟩

  -- 其次证 Ã 是单调类。非空性由 ∅ ∈ A ⊆ Ã 给出（注意此时还不能用「∅ 的补集在 M₀(A)」，
  -- 那正是本步要证的内容）。
  have step2_isMonotoneClass :
      IsMonotoneClass {E : Set X | E ∈ generatedMonotoneClass A ∧ Eᶜ ∈ generatedMonotoneClass A} := by
    refine ⟨⟨∅, step2_subset hA.1⟩, ?_, ?_⟩
    · -- 非减情形：设 {E_k} ⊆ Ã 非减。则 ⋃ E_k ∈ M₀(A)，且 {E_kᶜ} 非增于 M₀(A)，
      -- 故 (⋃ E_k)ᶜ = ⋂ E_kᶜ ∈ M₀(A)。
      intro f hf hfT
      have hfM : ∀ n, f n ∈ generatedMonotoneClass A := fun n => (hfT n).1
      have hfComplM : ∀ n, (f n)ᶜ ∈ generatedMonotoneClass A := fun n => (hfT n).2
      have hComplAnti : Antitone fun n => (f n)ᶜ :=
        fun a b hab => Set.compl_subset_compl_of_subset (hf hab)
      refine ⟨hM0mono.2.1 f hf hfM, ?_⟩
      rw [Set.compl_iUnion]
      exact hM0mono.2.2 (fun n => (f n)ᶜ) hComplAnti hfComplM
    · -- 非增情形（「{E_k} 非增的情形同理」）：此时 {E_kᶜ} 非减，
      -- (⋂ E_k)ᶜ = ⋃ E_kᶜ。
      intro f hf hfT
      have hfM : ∀ n, f n ∈ generatedMonotoneClass A := fun n => (hfT n).1
      have hfComplM : ∀ n, (f n)ᶜ ∈ generatedMonotoneClass A := fun n => (hfT n).2
      have hComplMono : Monotone fun n => (f n)ᶜ :=
        fun a b hab => Set.compl_subset_compl_of_subset (hf hab)
      refine ⟨hM0mono.2.2 f hf hfM, ?_⟩
      rw [Set.compl_iInter]
      exact hM0mono.2.1 (fun n => (f n)ᶜ) hComplMono hfComplM

  -- 「由 M₀(A) 的最小性得 M₀(A) ⊆ Ã，结合 Ã ⊆ M₀(A) 得 Ã = M₀(A)。」
  have step2_M0_subset :
      generatedMonotoneClass A ⊆
        {E : Set X | E ∈ generatedMonotoneClass A ∧ Eᶜ ∈ generatedMonotoneClass A} :=
    generatedMonotoneClass_minimal step2_isMonotoneClass step2_subset

  -- 「故 E ∈ M₀(A) 蕴含 Eᶜ ∈ M₀(A)。」
  have step2_compl : ∀ E ∈ generatedMonotoneClass A, Eᶜ ∈ generatedMonotoneClass A :=
    fun E hE => (step2_M0_subset hE).2

  -- ── 第三步（LaTeX 第 160–170 行）：M₀(A) 对有限并封闭
  -- 第一段（第 160–164 行）：先固定 E ∈ A，令 M_E := {F ∈ M₀(A) | E ∪ F ∈ M₀(A)}。
  -- 「由 A 对有限并封闭得 A ⊆ M_E。」
  have step3_fixE_subset : ∀ E ∈ A,
      A ⊆ {F : Set X | F ∈ generatedMonotoneClass A ∧ E ∪ F ∈ generatedMonotoneClass A} := by
    intro E hE F hF
    exact ⟨subset_generatedMonotoneClass A hF,
      subset_generatedMonotoneClass A (hA.2.2 E hE F hF)⟩

  -- 「又 M_E 是单调类：设 {F_k} ⊆ M_E 非减，则 F := ⋃ F_k ∈ M₀(A)，
  --  且 {E ∪ F_k} 非减于 M₀(A)，故 E ∪ F = ⋃ (E ∪ F_k) ∈ M₀(A)；非增情形同理。」
  have step3_fixE_isMonotoneClass : ∀ E ∈ A,
      IsMonotoneClass
        {F : Set X | F ∈ generatedMonotoneClass A ∧ E ∪ F ∈ generatedMonotoneClass A} := by
    intro E hE
    -- 非空性：由 A 非空（第一步已给 ∅ ∈ A）及 A ⊆ M_E 得。
    refine ⟨⟨∅, step3_fixE_subset E hE hA.1⟩, ?_, ?_⟩
    · -- 非减情形
      intro f hf hfME
      have hfM : ∀ n, f n ∈ generatedMonotoneClass A := fun n => (hfME n).1
      have hUnionM : ∀ n, E ∪ f n ∈ generatedMonotoneClass A := fun n => (hfME n).2
      have hMono : Monotone fun n => E ∪ f n :=
        fun a b hab => Set.union_subset_union_right E (hf hab)
      refine ⟨hM0mono.2.1 f hf hfM, ?_⟩
      rw [Set.union_iUnion]
      exact hM0mono.2.1 (fun n => E ∪ f n) hMono hUnionM
    · -- 非增情形
      intro f hf hfME
      have hfM : ∀ n, f n ∈ generatedMonotoneClass A := fun n => (hfME n).1
      have hInterM : ∀ n, E ∪ f n ∈ generatedMonotoneClass A := fun n => (hfME n).2
      have hAnti : Antitone fun n => E ∪ f n :=
        fun a b hab => Set.union_subset_union_right E (hf hab)
      refine ⟨hM0mono.2.2 f hf hfM, ?_⟩
      rw [Set.union_iInter]
      exact hM0mono.2.2 (fun n => E ∪ f n) hAnti hInterM

  -- 「由最小性得 M₀(A) ⊆ M_E，即对任意 E ∈ A、F ∈ M₀(A) 有 E ∪ F ∈ M₀(A)。」
  have step3_fixE_min : ∀ E ∈ A,
      generatedMonotoneClass A ⊆
        {F : Set X | F ∈ generatedMonotoneClass A ∧ E ∪ F ∈ generatedMonotoneClass A} :=
    fun E hE =>
      generatedMonotoneClass_minimal (step3_fixE_isMonotoneClass E hE)
        (step3_fixE_subset E hE)

  have step3_union_A_M0 : ∀ E ∈ A, ∀ F ∈ generatedMonotoneClass A,
      E ∪ F ∈ generatedMonotoneClass A :=
    fun E hE F hF => (step3_fixE_min E hE hF).2

  -- 第二段（第 166–170 行）：现固定 F ∈ M₀(A)，令 N_F := {E ∈ M₀(A) | E ∪ F ∈ M₀(A)}。
  -- 「由上一段得 A ⊆ N_F。」
  have step3_fixF_subset : ∀ F ∈ generatedMonotoneClass A,
      A ⊆ {E : Set X | E ∈ generatedMonotoneClass A ∧ E ∪ F ∈ generatedMonotoneClass A} := by
    intro F hF E hE
    exact ⟨subset_generatedMonotoneClass A hE, step3_union_A_M0 E hE F hF⟩

  -- 「与 M_E 相同的论证给出 N_F 是单调类」：此处仍把两个情形都写出来。
  have step3_fixF_isMonotoneClass : ∀ F ∈ generatedMonotoneClass A,
      IsMonotoneClass
        {E : Set X | E ∈ generatedMonotoneClass A ∧ E ∪ F ∈ generatedMonotoneClass A} := by
    intro F hF
    refine ⟨⟨∅, step1_empty, ?_⟩, ?_, ?_⟩
    · -- ∅ ∪ F = F ∈ M₀(A)
      simpa using hF
    · -- 非减情形
      intro f hf hfNF
      have hfM : ∀ n, f n ∈ generatedMonotoneClass A := fun n => (hfNF n).1
      have hUnionM : ∀ n, f n ∪ F ∈ generatedMonotoneClass A := fun n => (hfNF n).2
      have hMono : Monotone fun n => f n ∪ F :=
        fun a b hab => Set.union_subset_union_left F (hf hab)
      refine ⟨hM0mono.2.1 f hf hfM, ?_⟩
      rw [Set.iUnion_union]
      exact hM0mono.2.1 (fun n => f n ∪ F) hMono hUnionM
    · -- 非增情形
      intro f hf hfNF
      have hfM : ∀ n, f n ∈ generatedMonotoneClass A := fun n => (hfNF n).1
      have hInterM : ∀ n, f n ∪ F ∈ generatedMonotoneClass A := fun n => (hfNF n).2
      have hAnti : Antitone fun n => f n ∪ F :=
        fun a b hab => Set.union_subset_union_left F (hf hab)
      refine ⟨hM0mono.2.2 f hf hfM, ?_⟩
      rw [Set.iInter_union]
      exact hM0mono.2.2 (fun n => f n ∪ F) hAnti hInterM

  -- 「故 M₀(A) ⊆ N_F。于是对任意 E, F ∈ M₀(A) 有 E ∪ F ∈ M₀(A)。」
  have step3_fixF_min : ∀ F ∈ generatedMonotoneClass A,
      generatedMonotoneClass A ⊆
        {E : Set X | E ∈ generatedMonotoneClass A ∧ E ∪ F ∈ generatedMonotoneClass A} :=
    fun F hF =>
      generatedMonotoneClass_minimal (step3_fixF_isMonotoneClass F hF)
        (step3_fixF_subset F hF)

  have step3_union_M0 : ∀ E ∈ generatedMonotoneClass A, ∀ F ∈ generatedMonotoneClass A,
      E ∪ F ∈ generatedMonotoneClass A :=
    fun E hE F hF => (step3_fixF_min F hF hE).2

  -- 第三步的推论（第四步要用）：任意有限族的并仍在 M₀(A) 中。
  -- 用 `Finset.induction` 对有限族归纳，空并即 ∅ ∈ M₀(A)（第一步），
  -- 插入一个元素用已证的二元并封闭。
  have step3_finite_union : ∀ (s : Finset ℕ) (E : ℕ → Set X),
      (∀ k, E k ∈ generatedMonotoneClass A) →
        (⋃ k ∈ s, E k) ∈ generatedMonotoneClass A := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro E _
      have h : (⋃ k ∈ (∅ : Finset ℕ), E k) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        simp only [Set.mem_iUnion] at hx
        obtain ⟨k, hk, _⟩ := hx
        exact Finset.notMem_empty k hk
      rw [h]
      exact step1_empty
    | insert a s ha ih =>
      intro E hE
      have h : (⋃ k ∈ insert a s, E k) = E a ∪ (⋃ k ∈ s, E k) := by
        ext x
        simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop, Set.mem_union]
        constructor
        · rintro ⟨k, hk | hk, hx⟩
          · subst hk
            exact Or.inl hx
          · exact Or.inr ⟨k, hk, hx⟩
        · rintro (hx | ⟨k, hk, hx⟩)
          · exact ⟨a, Or.inl rfl, hx⟩
          · exact ⟨k, Or.inr hk, hx⟩
      rw [h]
      exact step3_union_M0 (E a) (hE a) (⋃ k ∈ s, E k) (ih E hE)

  -- ── 第四步（LaTeX 第 172–176 行）：M₀(A) 是 σ-代数
  -- 「设 {E_k} ⊆ M₀(A)，令 F_j := ⋃_{k≤j} E_k。由第三步，{F_j} ⊆ M₀(A) 且非减，
  --  故由单调类性质得 ⋃ E_k = ⋃ F_j ∈ M₀(A)。
  --  结合第一步与第二步，M₀(A) 是 σ-代数。」
  have step4_sigma : IsSigmaAlgebra (generatedMonotoneClass A) := by
    refine ⟨step1_empty, step2_compl, ?_⟩
    intro E hE
    -- F_j := ⋃_{k≤j} E_k（用 `Finset.range (j+1)` 表示 k ≤ j）。
    have hFmem : ∀ j : ℕ,
        (⋃ k ∈ Finset.range (j + 1), E k) ∈ generatedMonotoneClass A :=
      fun j => step3_finite_union (Finset.range (j + 1)) E hE
    -- {F_j} 非减。
    have hFmono : Monotone fun j : ℕ => ⋃ k ∈ Finset.range (j + 1), E k := by
      intro a b hab x hx
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hx ⊢
      obtain ⟨k, hk, hkx⟩ := hx
      exact ⟨k, by omega, hkx⟩
    -- ⋃ E_k = ⋃ F_j。
    have hFunion : (⋃ j : ℕ, ⋃ k ∈ Finset.range (j + 1), E k) = ⋃ k, E k := by
      apply le_antisymm
      · -- ⋃_j F_j ⊆ ⋃_k E_k：F_j 中每个元素来自某个 E_k（k ≤ j）。
        intro x hx
        simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hx ⊢
        obtain ⟨j, k, hk, hkx⟩ := hx
        exact ⟨k, hkx⟩
      · -- ⋃_k E_k ⊆ ⋃_j F_j：E_k ⊆ F_k。
        intro x hx
        simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hx ⊢
        obtain ⟨k, hkx⟩ := hx
        exact ⟨k, k, by omega, hkx⟩
    rw [← hFunion]
    exact hM0mono.2.1 (fun j : ℕ => ⋃ k ∈ Finset.range (j + 1), E k) hFmono hFmem

  -- ── 第五步（LaTeX 第 178 行）：两向包含
  -- 「M₀(A) 是包含 A 的 σ-代数，而 σ₀(A) 是包含 A 的最小 σ-代数，
  --  故 M₀(A) ⊇ σ₀(A)。」
  have step5_sigma_subset_M0 : sigmaGenOf A ⊆ generatedMonotoneClass A :=
    sigmaGenOf_minimal step4_sigma (subset_generatedMonotoneClass A)

  -- 「另一方面，σ-代数 σ₀(A) 是包含 A 的单调类」（σ-代数对非减并、非增交都封闭）。
  have step5_sigma_isMonotoneClass : IsMonotoneClass (sigmaGenOf A) := by
    have hσ : IsSigmaAlgebra (sigmaGenOf A) := sigmaGenOf_isSigmaAlgebra A
    refine ⟨⟨∅, hσ.1⟩, ?_, ?_⟩
    · intro f _ hfS
      exact hσ.2.2 f hfS
    · intro f _ hfS
      exact hσ.iInter_mem hfS

  -- 「由 M₀(A) 的最小性得 σ₀(A) ⊇ M₀(A)。」
  have step5_M0_subset_sigma : generatedMonotoneClass A ⊆ sigmaGenOf A :=
    generatedMonotoneClass_minimal step5_sigma_isMonotoneClass (subset_sigmaGenOf A)

  -- 「于是 M₀(A) = σ₀(A)。」
  exact Subset.antisymm step5_M0_subset_sigma step5_sigma_subset_M0

end LeanProject.MeasureNotes
