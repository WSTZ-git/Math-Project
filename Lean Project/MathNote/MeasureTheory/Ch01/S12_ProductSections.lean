import MathNote.MeasureTheory.Ch01.Basic

/-!
# 测度论笔记 §1.2：乘积空间中截面的可测性

对应 LaTeX：`section-02.tex` 第 199–220 行，环境 `proposition:ch01-截面可测`
（同时带标签 `proposition:ch01-截口`、`proposition:ch01-截面`）。

本文件按笔记的证明路线逐步形式化：

1. 令 `Ω := {E | ∀ x₁, E_{x₁} ∈ A₂}`，验证 `Ω` 是 σ-代数（第 207–211 行）；
2. 验证可测矩形族 `R ⊆ Ω`（第 213 行）；
3. 由 `σ₀(R)` 的最小性得 `σ₀(R) ⊆ Ω`（第 215 行）；
4. 由 `E ∈ σ₀(R)` 得 `∀ x₁, E_{x₁} ∈ A₂`（第 217 行）；
5. 交换下标 `1` 与 `2`，对 `x₂`-截面重复上述论证（第 219 行）。

## 编码说明（第 207–217 行）

笔记第 209 行把 Ω 定义为

> Ω := {E ∈ A₁ × A₂ | E_{x₁} ∈ A₂ 对每个 x₁ ∈ X₁}，

即 Ω 本身带载体条件 E ∈ A₁ × A₂。本文件的 Lean 证明先对**去掉载体条件**的更大族
Ω∞ := {E | ∀ x₁, E_{x₁} ∈ A₂} 验证 σ-代数性与 R ⊆ Ω∞，由最小性得
σ₀(R) ⊆ Ω∞；再补一步 Ω = A₁ × A₂（见 hOmega_note_eq）：Ω ⊆ A₁ × A₂ 按定义成立，
而 A₁ × A₂ = σ₀(R) ⊆ Ω 由 hprod_subset 与载体的补回得到。因此笔记第 215 行的
σ₀(R) ⊆ Ω ⊆ A₁ × A₂ = σ₀(R) 完整成立，笔记没有错误；用 Ω∞ 只是省去载体条件的重复检查。
-/

open Set
open scoped Topology MeasureTheory

namespace LeanProject.MeasureNotes

variable {X₁ X₂ : Type*}

/-! ## 辅助引理：截面的基本恒等式

这些等式是集合层面的恒等式，对任意 `E`、`F` 都成立，不依赖可测性；
笔记第 211 行和第 213 行把它们当作已知的等式使用。 -/

/-- 空集的 `x₁`-截面是空集：`∅_{x₁} = ∅`。 -/
private lemma section1_empty (x₁ : X₁) :
    section1 (∅ : Set (X₁ × X₂)) x₁ = ∅ := by
  ext x₂
  simp [section1]

/-- `x₁`-截面与补集交换：`(Eᶜ)_{x₁} = (E_{x₁})ᶜ`。 -/
private lemma section1_compl (E : Set (X₁ × X₂)) (x₁ : X₁) :
    section1 (Eᶜ) x₁ = (section1 E x₁)ᶜ := by
  ext x₂
  simp [section1]

/-- `x₁`-截面与可数并交换：`(⋃ₙ Eₙ)_{x₁} = ⋃ₙ (Eₙ)_{x₁}`。 -/
private lemma section1_iUnion (F : ℕ → Set (X₁ × X₂)) (x₁ : X₁) :
    section1 (⋃ n, F n) x₁ = ⋃ n, section1 (F n) x₁ := by
  ext x₂
  simp [section1]

/-- 矩形在 `x₁ ∈ E₁` 处的 `x₁`-截面是 `E₂`：`(E₁ × E₂)_{x₁} = E₂`。 -/
private lemma section1_prod_of_mem {E₁ : Set X₁} {E₂ : Set X₂} {x₁ : X₁}
    (hx : x₁ ∈ E₁) : section1 (E₁ ×ˢ E₂) x₁ = E₂ := by
  ext x₂
  simp [section1, hx]

/-- 矩形在 `x₁ ∉ E₁` 处的 `x₁`-截面是空集：`(E₁ × E₂)_{x₁} = ∅`。 -/
private lemma section1_prod_of_not_mem {E₁ : Set X₁} {E₂ : Set X₂} {x₁ : X₁}
    (hx : x₁ ∉ E₁) : section1 (E₁ ×ˢ E₂) x₁ = ∅ := by
  ext x₂
  simp [section1, hx]

/-- 空集的 `x₂`-截面是空集：`∅_{x₂} = ∅`。 -/
private lemma section2_empty (x₂ : X₂) :
    section2 (∅ : Set (X₁ × X₂)) x₂ = ∅ := by
  ext x₁
  simp [section2]

/-- `x₂`-截面与补集交换：`(Eᶜ)_{x₂} = (E_{x₂})ᶜ`。 -/
private lemma section2_compl (E : Set (X₁ × X₂)) (x₂ : X₂) :
    section2 (Eᶜ) x₂ = (section2 E x₂)ᶜ := by
  ext x₁
  simp [section2]

/-- `x₂`-截面与可数并交换：`(⋃ₙ Eₙ)_{x₂} = ⋃ₙ (Eₙ)_{x₂}`。 -/
private lemma section2_iUnion (F : ℕ → Set (X₁ × X₂)) (x₂ : X₂) :
    section2 (⋃ n, F n) x₂ = ⋃ n, section2 (F n) x₂ := by
  ext x₁
  simp [section2]

/-- 矩形在 `x₂ ∈ E₂` 处的 `x₂`-截面是 `E₁`：`(E₁ × E₂)_{x₂} = E₁`。 -/
private lemma section2_prod_of_mem {E₁ : Set X₁} {E₂ : Set X₂} {x₂ : X₂}
    (hx : x₂ ∈ E₂) : section2 (E₁ ×ˢ E₂) x₂ = E₁ := by
  ext x₁
  simp [section2, hx]

/-- 矩形在 `x₂ ∉ E₂` 处的 `x₂`-截面是空集：`(E₁ × E₂)_{x₂} = ∅`。 -/
private lemma section2_prod_of_not_mem {E₁ : Set X₁} {E₂ : Set X₂} {x₂ : X₂}
    (hx : x₂ ∉ E₂) : section2 (E₁ ×ˢ E₂) x₂ = ∅ := by
  ext x₁
  simp [section2, hx]

/-! ## 主命题 -/

/-- LaTeX: `proposition:ch01-截面可测`（`section-02.tex` 第 199–220 行）

笔记原文（第 199–204 行）：

> 设 `(X₁,A₁)` 与 `(X₂,A₂)` 为可测空间，`E ∈ A₁ × A₂`。则对任意 `x₁ ∈ X₁` 有
> `E_{x₁} ∈ A₂`，且对任意 `x₂ ∈ X₂` 有 `E_{x₂} ∈ A₁`。并且
> `(Eᶜ)_{x_i} = (E_{x_i})ᶜ`，`(⋃_{n=1}^∞ E_n)_{x_i} = ⋃_{n=1}^∞ (E_n)_{x_i}`（`i = 1,2`）。

假设对应：
  - 笔记「`(X₁,A₁)` 为可测空间」      ↔ `h₁ : IsSigmaAlgebra A₁`
  - 笔记「`(X₂,A₂)` 为可测空间」      ↔ `h₂ : IsSigmaAlgebra A₂`
  - 笔记「`E ∈ A₁ × A₂`」              ↔ `hE : E ∈ prodSigma A₁ A₂`

结论对应（合取，共 4 项；笔记的 `i = 1,2` 展开为 `x₁`、`x₂` 两版）：
  1. 笔记「`∀ x₁ ∈ X₁`，`E_{x₁} ∈ A₂`」
       ↔ `∀ x₁, section1 E x₁ ∈ A₂`
  2. 笔记「`∀ x₂ ∈ X₂`，`E_{x₂} ∈ A₁`」
       ↔ `∀ x₂, section2 E x₂ ∈ A₁`
  3. 笔记「`(Eᶜ)_{x₁} = (E_{x₁})ᶜ`」
       ↔ `∀ x₁, section1 Eᶜ x₁ = (section1 E x₁)ᶜ`；
     笔记「`(Eᶜ)_{x₂} = (E_{x₂})ᶜ`」
       ↔ `∀ x₂, section2 Eᶜ x₂ = (section2 E x₂)ᶜ`
  4. 笔记「`(⋃ₙ Eₙ)_{x₁} = ⋃ₙ (Eₙ)_{x₁}`」
       ↔ `∀ F x₁, section1 (⋃ n, F n) x₁ = ⋃ n, section1 (F n) x₁`；
     笔记「`(⋃ₙ Eₙ)_{x₂} = ⋃ₙ (Eₙ)_{x₂}`」
       ↔ `∀ F x₂, section2 (⋃ n, F n) x₂ = ⋃ n, section2 (F n) x₂`

量词顺序：笔记先对 `x₁` 断言、再对 `x₂` 断言；Lean 合取的第 1、2 项顺序与此一致，
第 3、4 项内先 `x₁` 后 `x₂`，与笔记 `(i = 1,2)` 的书写顺序一致。`E` 是固定参数，
不在任何量词辖域内；`F` 在每一项内都受 `∀` 约束。合取各项之间没有依赖关系。

常数：命题不含任何常数。
-/
theorem proposition_ch01_sections (A₁ : Set (Set X₁)) (A₂ : Set (Set X₂))
    (E : Set (X₁ × X₂)) (h₁ : IsSigmaAlgebra A₁) (h₂ : IsSigmaAlgebra A₂)
    (hE : E ∈ prodSigma A₁ A₂) :
    (∀ x₁, section1 E x₁ ∈ A₂) ∧
      (∀ x₂, section2 E x₂ ∈ A₁) ∧
        (∀ x₁, section1 (Eᶜ) x₁ = (section1 E x₁)ᶜ) ∧
          (∀ x₂, section2 (Eᶜ) x₂ = (section2 E x₂)ᶜ) ∧
            (∀ (F : ℕ → Set (X₁ × X₂)) (x₁),
              section1 (⋃ n, F n) x₁ = ⋃ n, section1 (F n) x₁) ∧
              (∀ (F : ℕ → Set (X₁ × X₂)) (x₂),
                section2 (⋃ n, F n) x₂ = ⋃ n, section2 (F n) x₂) := by
  -- ═══════════════ 第一部分：x₁-截面（LaTeX 第 205–217 行）═══════════════
  -- ── LaTeX 第 207–210 行：令 Ω := {E | 对每个 x₁ ∈ X₁，E_{x₁} ∈ A₂}
  -- ── LaTeX 第 211 行：Ω 是 σ-代数。下面把三个子论断分别写成具名 have。
  -- 子论断 (a)：∅ ∈ Ω，因为 ∅_{x₁} = ∅ ∈ A₂
  have hΩ_empty :
      (∅ : Set (X₁ × X₂)) ∈ {E : Set (X₁ × X₂) | ∀ x₁, section1 E x₁ ∈ A₂} := by
    intro x₁
    rw [section1_empty]
    exact h₂.1
  -- 子论断 (b)：E ∈ Ω ⇒ Eᶜ ∈ Ω，因为 (Eᶜ)_{x₁} = (E_{x₁})ᶜ ∈ A₂
  have hΩ_compl :
      ∀ E ∈ {E : Set (X₁ × X₂) | ∀ x₁, section1 E x₁ ∈ A₂},
        Eᶜ ∈ {E : Set (X₁ × X₂) | ∀ x₁, section1 E x₁ ∈ A₂} := by
    intro E hE
    show ∀ x₁, section1 Eᶜ x₁ ∈ A₂
    intro x₁
    rw [section1_compl]
    exact h₂.2.1 (section1 E x₁) (hE x₁)
  -- 子论断 (c)：{Eₖ} ⊆ Ω ⇒ ⋃ₖ Eₖ ∈ Ω，因为 (⋃ₖ Eₖ)_{x₁} = ⋃ₖ (Eₖ)_{x₁} ∈ A₂
  have hΩ_union :
      ∀ f : ℕ → Set (X₁ × X₂),
        (∀ n, f n ∈ {E : Set (X₁ × X₂) | ∀ x₁, section1 E x₁ ∈ A₂}) →
          (⋃ n, f n) ∈ {E : Set (X₁ × X₂) | ∀ x₁, section1 E x₁ ∈ A₂} := by
    intro f hf
    show ∀ x₁, section1 (⋃ n, f n) x₁ ∈ A₂
    intro x₁
    rw [section1_iUnion]
    exact h₂.2.2 (fun n => section1 (f n) x₁) (fun n => hf n x₁)
  -- 组装：Ω 满足 σ-代数定义的三条
  have hΩ_sigma :
      IsSigmaAlgebra {E : Set (X₁ × X₂) | ∀ x₁, section1 E x₁ ∈ A₂} :=
    ⟨hΩ_empty, hΩ_compl, hΩ_union⟩

  -- ── LaTeX 第 213 行：R ⊆ Ω。矩形的截面只有两种情形：E₂ 或 ∅
  have hR_subset :
      rectangles A₁ A₂ ⊆ {E : Set (X₁ × X₂) | ∀ x₁, section1 E x₁ ∈ A₂} := by
    rintro E ⟨E₁, hE₁, E₂, hE₂, rfl⟩ x₁
    by_cases hx : x₁ ∈ E₁
    · -- 情形 x₁ ∈ E₁：(E₁ × E₂)_{x₁} = E₂ ∈ A₂
      rw [section1_prod_of_mem hx]
      exact hE₂
    · -- 情形 x₁ ∉ E₁：(E₁ × E₂)_{x₁} = ∅ ∈ A₂
      rw [section1_prod_of_not_mem hx]
      exact h₂.1

  -- ── LaTeX 第 215 行：由 σ₀(R) 的最小性得 σ₀(R) ⊆ Ω（只证这一半，见文件头的订正）
  have hprod_subset :
      prodSigma A₁ A₂ ⊆ {E : Set (X₁ × X₂) | ∀ x₁, section1 E x₁ ∈ A₂} :=
    sigmaGenOf_minimal hΩ_sigma hR_subset

  -- ── LaTeX 第 215 行：补回笔记 Ω 定义中的载体条件，验证笔记的 Ω = A₁ × A₂
  have hOmega_note_eq :
      {E : Set (X₁ × X₂) | E ∈ prodSigma A₁ A₂ ∧ ∀ x₁, section1 E x₁ ∈ A₂}
        = prodSigma A₁ A₂ := by
    apply Subset.antisymm
    · rintro E ⟨hE, -⟩
      exact hE
    · intro E hE
      exact ⟨hE, hprod_subset hE⟩

  -- ── LaTeX 第 217 行：E ∈ σ₀(R) = A₁ × A₂，故对每个 x₁ 有 E_{x₁} ∈ A₂
  have hsec1 : ∀ x₁, section1 E x₁ ∈ A₂ := fun x₁ => hprod_subset hE x₁

  -- ═══════════════ 第二部分：x₂-截面（LaTeX 第 219 行：交换下标 1 与 2）═══════════════
  -- 令 Ω' := {E | 对每个 x₂ ∈ X₂，E_{x₂} ∈ A₁}，把上面的每个子论断对称地重做一遍。
  -- 子论断 (a)：∅ ∈ Ω'，因为 ∅_{x₂} = ∅ ∈ A₁
  have hΩ'_empty :
      (∅ : Set (X₁ × X₂)) ∈ {E : Set (X₁ × X₂) | ∀ x₂, section2 E x₂ ∈ A₁} := by
    intro x₂
    rw [section2_empty]
    exact h₁.1
  -- 子论断 (b)：E ∈ Ω' ⇒ Eᶜ ∈ Ω'，因为 (Eᶜ)_{x₂} = (E_{x₂})ᶜ ∈ A₁
  have hΩ'_compl :
      ∀ E ∈ {E : Set (X₁ × X₂) | ∀ x₂, section2 E x₂ ∈ A₁},
        Eᶜ ∈ {E : Set (X₁ × X₂) | ∀ x₂, section2 E x₂ ∈ A₁} := by
    intro E hE
    show ∀ x₂, section2 Eᶜ x₂ ∈ A₁
    intro x₂
    rw [section2_compl]
    exact h₁.2.1 (section2 E x₂) (hE x₂)
  -- 子论断 (c)：{Eₖ} ⊆ Ω' ⇒ ⋃ₖ Eₖ ∈ Ω'，因为 (⋃ₖ Eₖ)_{x₂} = ⋃ₖ (Eₖ)_{x₂} ∈ A₁
  have hΩ'_union :
      ∀ f : ℕ → Set (X₁ × X₂),
        (∀ n, f n ∈ {E : Set (X₁ × X₂) | ∀ x₂, section2 E x₂ ∈ A₁}) →
          (⋃ n, f n) ∈ {E : Set (X₁ × X₂) | ∀ x₂, section2 E x₂ ∈ A₁} := by
    intro f hf
    show ∀ x₂, section2 (⋃ n, f n) x₂ ∈ A₁
    intro x₂
    rw [section2_iUnion]
    exact h₁.2.2 (fun n => section2 (f n) x₂) (fun n => hf n x₂)
  -- 组装：Ω' 满足 σ-代数定义的三条
  have hΩ'_sigma :
      IsSigmaAlgebra {E : Set (X₁ × X₂) | ∀ x₂, section2 E x₂ ∈ A₁} :=
    ⟨hΩ'_empty, hΩ'_compl, hΩ'_union⟩

  -- ── 对应 LaTeX 第 213 行（交换下标）：R ⊆ Ω'。矩形的截面只有两种情形：E₁ 或 ∅
  have hR_subset' :
      rectangles A₁ A₂ ⊆ {E : Set (X₁ × X₂) | ∀ x₂, section2 E x₂ ∈ A₁} := by
    rintro E ⟨E₁, hE₁, E₂, hE₂, rfl⟩ x₂
    by_cases hx : x₂ ∈ E₂
    · -- 情形 x₂ ∈ E₂：(E₁ × E₂)_{x₂} = E₁ ∈ A₁
      rw [section2_prod_of_mem hx]
      exact hE₁
    · -- 情形 x₂ ∉ E₂：(E₁ × E₂)_{x₂} = ∅ ∈ A₁
      rw [section2_prod_of_not_mem hx]
      exact h₁.1

  -- ── 对应 LaTeX 第 215 行（交换下标）：由 σ₀(R) 的最小性得 σ₀(R) ⊆ Ω'
  have hprod_subset' :
      prodSigma A₁ A₂ ⊆ {E : Set (X₁ × X₂) | ∀ x₂, section2 E x₂ ∈ A₁} :=
    sigmaGenOf_minimal hΩ'_sigma hR_subset'

  -- ── 对应 LaTeX 第 217 行（交换下标）：E ∈ σ₀(R)，故对每个 x₂ 有 E_{x₂} ∈ A₁
  have hsec2 : ∀ x₂, section2 E x₂ ∈ A₁ := fun x₂ => hprod_subset' hE x₂

  -- ═══════════════ 第三部分：补集与可数并的交换等式（笔记第 202 行，`i = 1,2`）═══════════════
  -- 这些等式在集合层面成立（见本文件开头的辅助引理），无需可测性
  have hcompl1 : ∀ x₁, section1 (Eᶜ) x₁ = (section1 E x₁)ᶜ := fun x₁ => section1_compl E x₁
  have hcompl2 : ∀ x₂, section2 (Eᶜ) x₂ = (section2 E x₂)ᶜ := fun x₂ => section2_compl E x₂
  have hunion1 :
      ∀ (F : ℕ → Set (X₁ × X₂)) (x₁),
        section1 (⋃ n, F n) x₁ = ⋃ n, section1 (F n) x₁ :=
    fun F x₁ => section1_iUnion F x₁
  have hunion2 :
      ∀ (F : ℕ → Set (X₁ × X₂)) (x₂),
        section2 (⋃ n, F n) x₂ = ⋃ n, section2 (F n) x₂ :=
    fun F x₂ => section2_iUnion F x₂

  -- 按笔记结论的顺序组装
  exact ⟨hsec1, hsec2, hcompl1, hcompl2, hunion1, hunion2⟩

end LeanProject.MeasureNotes
