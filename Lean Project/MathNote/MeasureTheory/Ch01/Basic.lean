import Mathlib

/-!
# 测度论笔记 §1.2「集族」：公共定义与基础引理

对应 LaTeX：
`LaTeX Project/MathNote/Measure Theory and Nonlinear Evolution Equations/contents/Chapter-01/section-02.tex`
（295 行）。本文件只放各环境共用的定义与最基础的封闭性引理；每个笔记环境的正式声明
放在 `MathNote/MeasureTheory/Ch01/` 下的单独文件中，声明与证明按笔记原文逐条对应。

记号约定（与笔记一致）：

* 集合族一律写成 `Set (Set X)`（即 `𝒫(𝒫(X))` 的元素）；
* `Eᶜ` 是 `E` 在 `X` 中的补集；
* 可数并写成 `⋃ n, f n`，可数交写成 `⋂ n, f n`；
* 有限族用 `Fin n → Set X` 表示，`n = 0` 时并集为空集（对应 §1.1 注记中「划分允许 `n=0`」的约定）。
-/

open Set
open scoped Topology MeasureTheory

namespace LeanProject.MeasureNotes

variable {X : Type*}

/-! ## 环境 1：`definition`（`definition:ch01-半代数代数`，LaTeX 行 20–32）

笔记原文：

> 设 `X` 为一集合。非空族 `S ⊆ P(X)` 称为**半代数**，若：
> (i) `E,F ∈ S ⇒ E ∩ F ∈ S`；
> (ii) 对任意 `E ∈ S`，存在 `E` 的补集 `E^c = X \ E` 的划分 `{F_1,⋯,F_n} ⊆ S`，
> 即 `F_j ∩ F_k = ∅`（`j ≠ k`）且 `E^c = ⋃_{j=1}^n F_j`。
>
> 族 `A ⊆ P(X)` 称为**代数**，若：
> (i) `∅ ∈ A`；(ii) `E ∈ A ⇒ E^c ∈ A`；(iii) `E,F ∈ A ⇒ E ∪ F ∈ A`。

§1.1 的注记（`section-01.tex` 第 46 行）明确：划分允许 `n = 0`，此时被划分的集合为空集。
因此 `Fin n` 中的 `n` 取 `ℕ`，`n = 0` 对应空并。 -/

/-- **半代数**（LaTeX: `section-02.tex:20-25`）。 -/
def IsSemialgebra (S : Set (Set X)) : Prop :=
  S.Nonempty ∧
    (∀ E ∈ S, ∀ F ∈ S, E ∩ F ∈ S) ∧
      ∀ E ∈ S, ∃ n : ℕ, ∃ F : Fin n → Set X,
        (∀ i, F i ∈ S) ∧ Pairwise (fun i j => Disjoint (F i) (F j)) ∧ Eᶜ = ⋃ i, F i

/-- **代数**（LaTeX: `section-02.tex:26-31`）。 -/
def IsAlgebra (A : Set (Set X)) : Prop :=
  ∅ ∈ A ∧ (∀ E ∈ A, Eᶜ ∈ A) ∧ ∀ E ∈ A, ∀ F ∈ A, E ∪ F ∈ A

/-! ## 环境 4：`definition`（`definition:ch01-sigma代数`，LaTeX 行 91–98）

笔记原文：

> 族 `A ⊆ P(X)` 称为一个 **σ-代数**，若：
> (i) `∅ ∈ A`；(ii) `E ∈ A ⇒ E^c ∈ A`；
> (iii) 对任意序列 `{E_k} ⊆ A`，有 `⋃_{k=1}^∞ E_k ∈ A`。 -/

/-- **σ-代数**（LaTeX: `section-02.tex:91-97`）。 -/
def IsSigmaAlgebra (A : Set (Set X)) : Prop :=
  ∅ ∈ A ∧ (∀ E ∈ A, Eᶜ ∈ A) ∧
    ∀ f : ℕ → Set X, (∀ n, f n ∈ A) → (⋃ n, f n) ∈ A

/-! ## 环境 5：`definition`（`definition:ch01-可测空间`，LaTeX 行 100–102）

笔记原文：

> 设 `X` 为一集合，`A ⊆ P(X)` 为一 σ-代数。偶 `(X, A)` 称为一个**可测空间**，
> `A` 的元素称为**可测集**。 -/

/-- **可测空间** `(X, A)`：`A` 是 `X` 上的 σ-代数（LaTeX: `section-02.tex:100-101`）。

笔记把它写成偶 `(X, A)`；Lean 中 `X` 是类型参数，故结构只打包集合族 `A` 及其
σ-代数性质。`A` 的元素就是可测集。 -/
structure MeasurableSpaceData (X : Type*) where
  /-- 全体可测集。 -/
  sets : Set (Set X)
  /-- 可测集族是 σ-代数。 -/
  isSigmaAlgebra : IsSigmaAlgebra sets

/-! ## 环境 7：`definition`（`definition:ch01-单调类`，LaTeX 行 115–120）

笔记原文：

> 设 `X` 为一集合，非空族 `M ⊆ P(X)` 称为一个**单调类**，若对任意非减（或非增）序列
> `{E_k} ⊆ M` 成立 `⋃_{k=1}^∞ E_k ∈ M`（或 `⋂_{k=1}^∞ E_k ∈ M`）。 -/

/-- **单调类**（LaTeX: `section-02.tex:115-119`）。 -/
def IsMonotoneClass (M : Set (Set X)) : Prop :=
  M.Nonempty ∧
    (∀ f : ℕ → Set X, Monotone f → (∀ n, f n ∈ M) → (⋃ n, f n) ∈ M) ∧
      ∀ f : ℕ → Set X, Antitone f → (∀ n, f n ∈ M) → (⋂ n, f n) ∈ M

/-! ## 环境 2、9 中的生成族

笔记原文（环境 2，`section-02.tex:37`）：

> `A_0(F) := ⋂ {A | A 为代数, A ⊇ F}`。

笔记原文（环境 9，`section-02.tex:125-133`）：

> 对任意族 `F ⊆ P(X)`，可考虑由 `F` 生成的**最小 σ-代数**
> `σ_0(F) := ⋂ {A | A 为 σ-代数, A ⊇ F}`
> 与**由 `F` 生成的最小单调类**
> `M_0(F) := ⋂ {M | M 为单调类, M ⊇ F}`。

在 Lean 中用 `Set.sInter`（记作 `⋂₀`）表示这些交。 -/

/-- 由 `F` **生成的代数** `A₀(F)`（LaTeX: `section-02.tex:37`）。 -/
def generatedAlgebra (F : Set (Set X)) : Set (Set X) :=
  ⋂₀ {A : Set (Set X) | IsAlgebra A ∧ F ⊆ A}

/-- 由 `F` **生成的 σ-代数** `σ₀(F)`（LaTeX: `section-02.tex:128`）。 -/
def sigmaGenOf (F : Set (Set X)) : Set (Set X) :=
  ⋂₀ {A : Set (Set X) | IsSigmaAlgebra A ∧ F ⊆ A}

/-- 由 `F` **生成的最小单调类** `M₀(F)`（LaTeX: `section-02.tex:132`）。 -/
def generatedMonotoneClass (F : Set (Set X)) : Set (Set X) :=
  ⋂₀ {M : Set (Set X) | IsMonotoneClass M ∧ F ⊆ M}

/-! ## 环境 10：`definition`（`definition:ch01-可分可测空间`，LaTeX 行 136–138）

笔记原文：

> 可测空间 `(X, A)` 称为**可分的**，若存在可数族 `S ⊆ P(X)` 使得 `A = σ_0(S)`。 -/

/-- **可分可测空间**（LaTeX: `section-02.tex:136-137`）。 -/
def IsSeparableMeasurable (A : Set (Set X)) : Prop :=
  ∃ S : Set (Set X), S.Countable ∧ A = sigmaGenOf S

/-! ## 环境 13：`definition`（`definition:ch01-乘积sigma代数`，LaTeX 行 181–197）

笔记原文：

> 设 `(X₁,A₁)` 与 `(X₂,A₂)` 为可测空间。定义可测矩形族
> `R := {E₁ × E₂ | E₁ ∈ A₁, E₂ ∈ A₂}`。
> 最小 σ-代数 `σ₀(R)` 记为 `A₁ × A₂`，称为**乘积 σ-代数**。
>
> 设 `E ⊆ X₁ × X₂`，集合 `E_{x₁} := {x₂ ∈ X₂ | (x₁,x₂) ∈ E}` 称为 `E` 的 **x₁-截面**；
> 对 `x₂ ∈ X₂`，`E_{x₂} := {x₁ ∈ X₁ | (x₁,x₂) ∈ E}` 类似地定义。 -/

/-- 可测矩形族 `R`（LaTeX: `section-02.tex:184`）。 -/
def rectangles (A₁ : Set (Set X)) {Y : Type*} (A₂ : Set (Set Y)) : Set (Set (X × Y)) :=
  {E | ∃ E₁ ∈ A₁, ∃ E₂ ∈ A₂, E = E₁ ×ˢ E₂}

/-- 乘积 σ-代数 `A₁ × A₂ := σ₀(R)`（LaTeX: `section-02.tex:186`）。 -/
def prodSigma (A₁ : Set (Set X)) {Y : Type*} (A₂ : Set (Set Y)) : Set (Set (X × Y)) :=
  sigmaGenOf (rectangles A₁ A₂)

/-- `E` 的 `x₁`-截面 `E_{x₁}`（LaTeX: `section-02.tex:190`）。 -/
def section1 {Y : Type*} (E : Set (X × Y)) (x : X) : Set Y :=
  {y | (x, y) ∈ E}

/-- `E` 的 `x₂`-截面 `E_{x₂}`（LaTeX: `section-02.tex:194`）。 -/
def section2 {Y : Type*} (E : Set (X × Y)) (y : Y) : Set X :=
  {x | (x, y) ∈ E}

/-! ## 环境 15：`definition`（`definition:ch01-Borel代数`，LaTeX 行 224–226）

笔记原文：

> 设 `(X,T)` 为一拓扑空间。由拓扑 `T` 生成的 σ-代数 `σ₀(T)`，记为 `B ≡ B(X) ≡ B(X,T)`，
> 称为 **Borel σ-代数**。每个集合 `E ∈ B` 称为一个 **Borel 集**。 -/

/-- **Borel σ-代数**（作为集合族；LaTeX: `section-02.tex:224-225`）。 -/
def borelFamily [TopologicalSpace X] : Set (Set X) := sigmaGenOf {U | IsOpen U}

/-! ## 环境 16：`proposition`（LaTeX 行 228–238）中的两个族

笔记原文：

> 开集的可数交族 `G_δ := {⋂_{n=1}^∞ U_n | U_n ∈ T (n ∈ ℕ)}`
> 与闭集的可数并族 `F_σ := {⋃_{n=1}^∞ F_n | F_n 为闭集 (n ∈ ℕ)}` 都包含于 `B`。 -/

/-- 开集的可数交族 `G_δ`（LaTeX: `section-02.tex:231`）。 -/
def GDelta [TopologicalSpace X] : Set (Set X) :=
  {G | ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ G = ⋂ n, U n}

/-- 闭集的可数并族 `F_σ`（LaTeX: `section-02.tex:235`）。 -/
def FSigma [TopologicalSpace X] : Set (Set X) :=
  {F | ∃ Fn : ℕ → Set X, (∀ n, IsClosed (Fn n)) ∧ F = ⋃ n, Fn n}

/-! ## 环境 17：`definition`（`definition:ch01-Baire代数`，LaTeX 行 243–245）

笔记原文：

> 设 `(X,T)` 为一紧拓扑空间，`G_δ` 为开集的可数交族，`G_δ ⊆ G_δ` 为其中紧集组成的族。
> 由族 `G_δ` 生成的 σ-代数，记为 `B_a(X)`，称为 **Baire σ-代数**。 -/

/-- 紧 `G_δ` 集组成的族（LaTeX: `section-02.tex:244`）。 -/
def GDeltaCompact [TopologicalSpace X] : Set (Set X) :=
  {G | G ∈ GDelta ∧ IsCompact G}

/-- **Baire σ-代数**（LaTeX: `section-02.tex:244`）。笔记在紧拓扑空间上定义，故加
`[CompactSpace X]`；`GDeltaCompact` 本身不依赖紧性。 -/
def baireFamily [TopologicalSpace X] [CompactSpace X] : Set (Set X) := sigmaGenOf GDeltaCompact

/-! ## 基础封闭性引理

以下引理是各环境证明共用的工具：任意多个代数（σ-代数）之交仍是代数（σ-代数），
生成的族是最小的，等等。它们不单独对应笔记环境，只服务于环境的证明。 -/

/-- 任意多个代数之交是代数。 -/
theorem isAlgebra_sInter {S : Set (Set (Set X))} (hS : ∀ A ∈ S, IsAlgebra A) :
    IsAlgebra (⋂₀ S) := by
  refine ⟨?_, ?_, ?_⟩
  · exact mem_sInter.mpr fun A hA => (hS A hA).1
  · intro E hE
    rw [mem_sInter] at hE
    exact mem_sInter.mpr fun A hA => (hS A hA).2.1 E (hE A hA)
  · intro E hE F hF
    rw [mem_sInter] at hE hF
    exact mem_sInter.mpr fun A hA => (hS A hA).2.2 E (hE A hA) F (hF A hA)

/-- 任意多个 σ-代数之交是 σ-代数。 -/
theorem isSigmaAlgebra_sInter {S : Set (Set (Set X))} (hS : ∀ A ∈ S, IsSigmaAlgebra A) :
    IsSigmaAlgebra (⋂₀ S) := by
  refine ⟨?_, ?_, ?_⟩
  · exact mem_sInter.mpr fun A hA => (hS A hA).1
  · intro E hE
    rw [mem_sInter] at hE
    exact mem_sInter.mpr fun A hA => (hS A hA).2.1 E (hE A hA)
  · intro f hf
    refine mem_sInter.mpr fun A hA => (hS A hA).2.2 f ?_
    intro n
    exact mem_sInter.mp (hf n) A hA

/-- 任意多个单调类之交，只要交非空，仍是单调类。

注意与代数/σ-代数不同，「单调类」的定义含非空性，而单调类之交可以因互不相交而变空
（例如 `{{1}}` 与 `{{2}}` 都是单元素单调类，其交为空）。故这里必须把非空性作为假设。 -/
theorem isMonotoneClass_sInter {S : Set (Set (Set X))} (hne : (⋂₀ S).Nonempty)
    (hS : ∀ M ∈ S, IsMonotoneClass M) : IsMonotoneClass (⋂₀ S) := by
  refine ⟨hne, ?_, ?_⟩
  · intro f hf hfM
    refine mem_sInter.mpr fun M hM => (hS M hM).2.1 f hf ?_
    intro n
    exact mem_sInter.mp (hfM n) M hM
  · intro f hf hfM
    refine mem_sInter.mpr fun M hM => (hS M hM).2.2 f hf ?_
    intro n
    exact mem_sInter.mp (hfM n) M hM

/-- `A₀(F)` 包含 `F`。 -/
theorem subset_generatedAlgebra (F : Set (Set X)) : F ⊆ generatedAlgebra F := by
  intro E hE
  exact mem_sInter.mpr fun A hA => hA.2 hE

/-- `A₀(F)` 是代数。 -/
theorem generatedAlgebra_isAlgebra (F : Set (Set X)) : IsAlgebra (generatedAlgebra F) :=
  isAlgebra_sInter fun _ hA => hA.1

/-- `A₀(F)` 的最小性：任何包含 `F` 的代数都包含 `A₀(F)`。 -/
theorem generatedAlgebra_minimal {F : Set (Set X)} {A : Set (Set X)} (hA : IsAlgebra A)
    (hF : F ⊆ A) : generatedAlgebra F ⊆ A :=
  sInter_subset_of_mem ⟨hA, hF⟩

/-- `σ₀(F)` 包含 `F`。 -/
theorem subset_sigmaGenOf (F : Set (Set X)) : F ⊆ sigmaGenOf F := by
  intro E hE
  exact mem_sInter.mpr fun A hA => hA.2 hE

/-- `σ₀(F)` 是 σ-代数。 -/
theorem sigmaGenOf_isSigmaAlgebra (F : Set (Set X)) : IsSigmaAlgebra (sigmaGenOf F) :=
  isSigmaAlgebra_sInter fun _ hA => hA.1

/-- `σ₀(F)` 的最小性：任何包含 `F` 的 σ-代数都包含 `σ₀(F)`。 -/
theorem sigmaGenOf_minimal {F : Set (Set X)} {A : Set (Set X)} (hA : IsSigmaAlgebra A)
    (hF : F ⊆ A) : sigmaGenOf F ⊆ A :=
  sInter_subset_of_mem ⟨hA, hF⟩

/-- `M₀(F)` 包含 `F`。 -/
theorem subset_generatedMonotoneClass (F : Set (Set X)) :
    F ⊆ generatedMonotoneClass F := by
  intro E hE
  exact mem_sInter.mpr fun M hM => hM.2 hE

/-- `M₀(F)` 是单调类（要求 `F` 非空；`F = ∅` 时 `M₀(∅)` 可以是空集，
例如所有单调类之交可能为空，故非空性必须作为假设）。 -/
theorem generatedMonotoneClass_isMonotoneClass {F : Set (Set X)} (hF : F.Nonempty) :
    IsMonotoneClass (generatedMonotoneClass F) :=
  isMonotoneClass_sInter (hF.mono (subset_generatedMonotoneClass F))
    fun _ hM => hM.1

/-- `M₀(F)` 的最小性：任何包含 `F` 的单调类都包含 `M₀(F)`。 -/
theorem generatedMonotoneClass_minimal {F : Set (Set X)} {M : Set (Set X)}
    (hM : IsMonotoneClass M) (hF : F ⊆ M) : generatedMonotoneClass F ⊆ M :=
  sInter_subset_of_mem ⟨hM, hF⟩

/-- σ-代数与 `MeasurableSpace` 的对应：`A` 是 σ-代数当且仅当它是某个可测空间的全体可测集。 -/
theorem isSigmaAlgebra_iff_exists_measurableSpace (A : Set (Set X)) :
    IsSigmaAlgebra A ↔ ∃ m : MeasurableSpace X, A = {s : Set X | m.MeasurableSet' s} := by
  constructor
  · rintro ⟨h0, hc, hu⟩
    refine ⟨{ MeasurableSet' := fun s => s ∈ A
              measurableSet_empty := h0
              measurableSet_compl := hc
              measurableSet_iUnion := hu }, ?_⟩
    ext E
    rfl
  · rintro ⟨m, rfl⟩
    exact ⟨m.measurableSet_empty, m.measurableSet_compl, m.measurableSet_iUnion⟩

/-- **σ₀(F) 就是 Mathlib 的 `MeasurableSpace.generateFrom F` 的可测集族**。

这条引理把笔记的「交集定义」与 Mathlib 的「最小可测空间」接通；两个方向都用最小性：
`⋂{σ-代数 ⊇ F}` 是最小的，`generateFrom F` 也是最小的。 -/
theorem sigmaGenOf_eq_generateFrom (F : Set (Set X)) :
    sigmaGenOf F = {s : Set X | MeasurableSet[MeasurableSpace.generateFrom F] s} := by
  apply Subset.antisymm
  · apply sigmaGenOf_minimal
    · exact ⟨(MeasurableSpace.generateFrom F).measurableSet_empty,
        (MeasurableSpace.generateFrom F).measurableSet_compl,
        (MeasurableSpace.generateFrom F).measurableSet_iUnion⟩
    · intro E hE
      exact MeasurableSpace.measurableSet_generateFrom hE
  · intro E hE
    let m : MeasurableSpace X :=
      { MeasurableSet' := fun s => s ∈ sigmaGenOf F
        measurableSet_empty := (sigmaGenOf_isSigmaAlgebra F).1
        measurableSet_compl := (sigmaGenOf_isSigmaAlgebra F).2.1
        measurableSet_iUnion := (sigmaGenOf_isSigmaAlgebra F).2.2 }
    have hle : MeasurableSpace.generateFrom F ≤ m :=
      MeasurableSpace.generateFrom_le fun E hE => subset_sigmaGenOf F hE
    exact hle E hE

/-- **Borel σ-代数就是拓扑空间的全体 Borel 集**。 -/
theorem borelFamily_eq_borel [TopologicalSpace X] :
    borelFamily = {s : Set X | MeasurableSet[borel X] s} := by
  rw [borelFamily, sigmaGenOf_eq_generateFrom, borel]

/-- 代数对有限交封闭（由对补集与并封闭推出）。 -/
theorem IsAlgebra.inter_mem {A : Set (Set X)} (hA : IsAlgebra A) {E F : Set X}
    (hE : E ∈ A) (hF : F ∈ A) : E ∩ F ∈ A := by
  have h : E ∩ F = (Eᶜ ∪ Fᶜ)ᶜ := by ext x; simp
  rw [h]
  exact hA.2.1 _ (hA.2.2 Eᶜ (hA.2.1 E hE) Fᶜ (hA.2.1 F hF))

/-- 代数对差集封闭。 -/
theorem IsAlgebra.diff_mem {A : Set (Set X)} (hA : IsAlgebra A) {E F : Set X}
    (hE : E ∈ A) (hF : F ∈ A) : E \ F ∈ A := by
  rw [Set.sdiff_eq]
  exact hA.inter_mem hE (hA.2.1 F hF)

/-- σ-代数对可数交封闭。 -/
theorem IsSigmaAlgebra.iInter_mem {A : Set (Set X)} (hA : IsSigmaAlgebra A)
    {f : ℕ → Set X} (hf : ∀ n, f n ∈ A) : (⋂ n, f n) ∈ A := by
  have h : (⋂ n, f n) = (⋃ n, (f n)ᶜ)ᶜ := by ext x; simp
  rw [h]
  exact hA.2.1 _ (hA.2.2 _ fun n => hA.2.1 _ (hf n))

/-- σ-代数对有限并封闭。 -/
theorem IsSigmaAlgebra.union_mem {A : Set (Set X)} (hA : IsSigmaAlgebra A) {E F : Set X}
    (hE : E ∈ A) (hF : F ∈ A) : E ∪ F ∈ A := by
  have h : E ∪ F = ⋃ n, (fun k : ℕ => if k = 0 then E else F) n := by
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (hx | hx)
      · exact ⟨0, by simpa using hx⟩
      · exact ⟨1, by simpa using hx⟩
    · rintro ⟨n, hn⟩
      by_cases hn0 : n = 0
      · left; simpa [hn0] using hn
      · right; simpa [hn0] using hn
  rw [h]
  exact hA.2.2 _ fun n => by by_cases h : n = 0 <;> simp [h, hE, hF]

/-- σ-代数对有限交封闭。 -/
theorem IsSigmaAlgebra.inter_mem {A : Set (Set X)} (hA : IsSigmaAlgebra A) {E F : Set X}
    (hE : E ∈ A) (hF : F ∈ A) : E ∩ F ∈ A := by
  have h : E ∩ F = (Eᶜ ∪ Fᶜ)ᶜ := by ext x; simp
  rw [h]
  exact hA.2.1 _ (hA.union_mem (hA.2.1 E hE) (hA.2.1 F hF))

/-- σ-代数对差集封闭。 -/
theorem IsSigmaAlgebra.diff_mem {A : Set (Set X)} (hA : IsSigmaAlgebra A) {E F : Set X}
    (hE : E ∈ A) (hF : F ∈ A) : E \ F ∈ A := by
  rw [Set.sdiff_eq]
  exact hA.inter_mem hE (hA.2.1 F hF)

/-- `⋂₀` 中元素的判别式（便于各文件展开）。 -/
theorem mem_generatedAlgebra_iff {F : Set (Set X)} {E : Set X} :
    E ∈ generatedAlgebra F ↔ ∀ A : Set (Set X), IsAlgebra A → F ⊆ A → E ∈ A := by
  simp [generatedAlgebra, mem_sInter]

/-- `⋂₀` 中元素的判别式（σ-代数版本）。 -/
theorem mem_sigmaGenOf_iff {F : Set (Set X)} {E : Set X} :
    E ∈ sigmaGenOf F ↔ ∀ A : Set (Set X), IsSigmaAlgebra A → F ⊆ A → E ∈ A := by
  simp [sigmaGenOf, mem_sInter]

/-- `⋂₀` 中元素的判别式（单调类版本）。 -/
theorem mem_generatedMonotoneClass_iff {F : Set (Set X)} {E : Set X} :
    E ∈ generatedMonotoneClass F ↔
      ∀ M : Set (Set X), IsMonotoneClass M → F ⊆ M → E ∈ M := by
  simp [generatedMonotoneClass, mem_sInter]

end LeanProject.MeasureNotes
