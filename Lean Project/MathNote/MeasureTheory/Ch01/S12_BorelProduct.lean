import MathNote.MeasureTheory.Ch01.Basic

/-!
# 测度论笔记 §1.2：Borel 乘积定理

对应 LaTeX：`section-02.tex` 第 267–289 行（环境 `theorem`，标签
`theorem:ch01-Borel乘积` / `theorem:ch01-Borel积`）。

本文件的结构与笔记证明的结构一一对应：

* 第 276–280 行（第一向 `B(X₁) × B(X₂) ⊆ B(X₁ × X₂)`）：`Σ := {E | π₁⁻¹(E) ∈ B(X₁ × X₂)}`
  是 σ-代数的三步论证封装在辅助引理 `borelFamily_preimage_of_continuous` 中
  （该引理的证明逐字就是笔记的 `Σ` 构造、`T₁ ⊆ Σ` 与最小性），主定理里再用
  「矩形 = 两个柱集之交」与 `σ₀(R)` 的最小性收尾；
* 第 282–286 行（第二向 `B(X₁ × X₂) ⊆ B(X₁) × B(X₂)`）：取两个拓扑的可数基，
  乘积基可数、每个乘积开集是可数个基元素之并、每个基元素属于乘积 σ-代数；
* 第 288 行（`R^M × R^N = R^{M+N}`）：两侧类型不同，用规范同胚 `Fin.appendHomeomorph`
  表述为 Borel 集的双向对应，见 `theorem_ch01_borelProduct_real`。

`rectangles`、`prodSigma`、`borelFamily` 的定义见 `MathNote/MeasureTheory/Ch01/Basic.lean`
（分别对应笔记第 184、186、224–225 行）。
-/

open Set TopologicalSpace
open scoped Topology MeasureTheory

namespace LeanProject.MeasureNotes

/-! ## 辅助引理（服务本文件的证明，不单独对应笔记环境） -/

/-- `borelFamily` 是 σ-代数：因为 `borelFamily = σ₀({U | IsOpen U})`，而 `σ₀(F)` 是 σ-代数。 -/
private theorem isSigmaAlgebra_borelFamily {X : Type*} [TopologicalSpace X] :
    IsSigmaAlgebra (borelFamily (X := X)) :=
  sigmaGenOf_isSigmaAlgebra {U : Set X | IsOpen U}

/-- 开集属于 `borelFamily`：因为 `{U | IsOpen U} ⊆ σ₀({U | IsOpen U}) = borelFamily`。 -/
private theorem isOpen_mem_borelFamily {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) : U ∈ borelFamily (X := X) :=
  subset_sigmaGenOf {U : Set X | IsOpen U} hU

/-- **连续映射的原像保持 `borelFamily`**：若 `f : X → Y` 连续、`E ⊆ Y` 是 Borel 集，
则 `f ⁻¹' E` 是 `X` 中的 Borel 集。

证明就是笔记第 276–280 行第一向使用的 `Σ` 论证：
`Σ := {E ⊆ Y | f⁻¹(E) ∈ B(X)}` 是 σ-代数，且由 `f` 连续知所有开集属于 `Σ`，
于是 `B(Y) = σ₀(T_Y) ⊆ Σ`。 -/
private theorem borelFamily_preimage_of_continuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) {E : Set Y}
    (hE : E ∈ borelFamily (X := Y)) : f ⁻¹' E ∈ borelFamily (X := X) := by
  -- 笔记第 276–280 行：Σ := {E ⊆ Y | f⁻¹(E) ∈ B(X)} 是 σ-代数
  have step_sigma : IsSigmaAlgebra {E : Set Y | f ⁻¹' E ∈ borelFamily (X := X)} := by
    refine ⟨?_, ?_, ?_⟩
    · -- ∅ ∈ Σ：f⁻¹(∅) = ∅
      show f ⁻¹' (∅ : Set Y) ∈ borelFamily (X := X)
      rw [Set.preimage_empty]
      exact isSigmaAlgebra_borelFamily.1
    · -- 补集：f⁻¹(Eᶜ) = (f⁻¹(E))ᶜ
      intro E hE
      show f ⁻¹' Eᶜ ∈ borelFamily (X := X)
      rw [Set.preimage_compl]
      exact isSigmaAlgebra_borelFamily.2.1 (f ⁻¹' E) hE
    · -- 可数并：f⁻¹(⋃ n, g n) = ⋃ n, f⁻¹(g n)
      intro g hg
      show f ⁻¹' (⋃ n, g n) ∈ borelFamily (X := X)
      rw [Set.preimage_iUnion]
      exact isSigmaAlgebra_borelFamily.2.2 (fun n => f ⁻¹' g n) hg
  -- 笔记第 280 行：由 f 连续得 T_Y ⊆ Σ（开集的原像是开集）
  have step_open : {U : Set Y | IsOpen U} ⊆ {E : Set Y | f ⁻¹' E ∈ borelFamily (X := X)} := by
    intro U hU
    exact isOpen_mem_borelFamily (hU.preimage hf)
  -- 笔记第 280 行：故 B(Y) = σ₀(T_Y) ⊆ Σ
  exact sigmaGenOf_minimal step_sigma step_open hE

/-- σ-代数对可数并（写成 `⋃₀` 的形式）封闭。 -/
private theorem isSigmaAlgebra_sUnion_mem {X : Type*} {A : Set (Set X)} (hA : IsSigmaAlgebra A)
    {T : Set (Set X)} (hT : T.Countable) (hTA : T ⊆ A) : (⋃₀ T) ∈ A := by
  rcases Set.eq_empty_or_nonempty T with h | hne
  · rw [h, sUnion_empty]
    exact hA.1
  · obtain ⟨g, rfl⟩ := hT.exists_eq_range hne
    rw [Set.sUnion_range]
    exact hA.2.2 g fun n => hTA ⟨n, rfl⟩

/-- 同胚把 `borelFamily` 双向对应起来：`e '' E` 是 `Y` 中的 Borel 集当且仅当 `E` 是 `X`
中的 Borel 集。两个方向都用 `borelFamily_preimage_of_continuous`（同胚的两个方向都连续），
再用 `E = e ⁻¹' (e '' E)` 与 `e.symm ⁻¹' E = e '' E`。 -/
private theorem borelFamily_image_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (E : Set X) :
    e '' E ∈ borelFamily (X := Y) ↔ E ∈ borelFamily (X := X) := by
  constructor
  · -- E = e ⁻¹' (e '' E)，而 e 连续
    intro h
    have h' : e ⁻¹' (e '' E) ∈ borelFamily (X := X) :=
      borelFamily_preimage_of_continuous e.continuous h
    rwa [Set.preimage_image_eq E e.injective] at h'
  · -- e.symm ⁻¹' E = e '' E，而 e.symm 连续
    intro h
    have h' : e.symm ⁻¹' E ∈ borelFamily (X := Y) :=
      borelFamily_preimage_of_continuous e.continuous_symm h
    have himg : e.symm ⁻¹' E = e '' E := by
      ext y
      constructor
      · intro hy
        exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
    rwa [himg] at h'

/-! ## 主定理：Borel 乘积定理 -/

/-- LaTeX: `theorem:ch01-Borel乘积`（`section-02.tex` 第 267–273 行；证明 274–289 行）

笔记原文：
> 设 $(X_1,\mathcal{T}_1)$ 与 $(X_2,\mathcal{T}_2)$ 为具有可数基的拓扑空间，
> $(X_1\times X_2,\mathcal{T}_1\times\mathcal{T}_2)$ 为乘积拓扑空间。则
> \begin{align*}
> \mathcal{B}(X_1,\mathcal{T}_1)\times\mathcal{B}(X_2,\mathcal{T}_2)=\mathcal{B}(X_1\times X_2,\mathcal{T}_1\times\mathcal{T}_2).
> \end{align*}

（同一环境的「特别地，$\mathcal{B}(\mathbb{R}^M)\times\mathcal{B}(\mathbb{R}^N)
=\mathcal{B}(\mathbb{R}^{M+N})$」见 `theorem_ch01_borelProduct_real`。）

假设对应：
  - 笔记「$(X_1,\mathcal{T}_1)$ 为拓扑空间」 ↔ `[TopologicalSpace X₁]`
  - 笔记「$(X_2,\mathcal{T}_2)$ 为拓扑空间」 ↔ `[TopologicalSpace X₂]`
  - 笔记「$X_1$ 具有可数基」        ↔ `[SecondCountableTopology X₁]`
  - 笔记「$X_2$ 具有可数基」        ↔ `[SecondCountableTopology X₂]`
  - 笔记「$(X_1\times X_2,\mathcal{T}_1\times\mathcal{T}_2)$ 为乘积拓扑空间」
    ↔ `X₁ × X₂` 上的实例 `instTopologicalSpaceProd`（由类型类自动合成，无额外参数）

结论对应：
  - 笔记「$\mathcal{B}(X_1,\mathcal{T}_1)\times\mathcal{B}(X_2,\mathcal{T}_2)$」
    ↔ `prodSigma (borelFamily (X := X₁)) (borelFamily (X := X₂))`（乘积 σ-代数，笔记第 186 行）
  - 笔记「$\mathcal{B}(X_1\times X_2,\mathcal{T}_1\times\mathcal{T}_2)$」
    ↔ `borelFamily (X := X₁ × X₂)`（乘积拓扑的 Borel σ-代数，笔记第 224 行）
  - 笔记的「$=$」 ↔ Lean 的 `=`

量词顺序：笔记对固定的两个拓扑空间陈述集合等式，没有额外的存在量词或全称量词；
Lean 同样把 $X_1,X_2$ 与它们的拓扑、第二可数结构作为固定的类型类参数。
常数依赖：无常数，结论不依赖任何附加数据。 -/
theorem theorem_ch01_borelProduct {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂]
    [SecondCountableTopology X₁] [SecondCountableTopology X₂] :
    prodSigma (borelFamily (X := X₁)) (borelFamily (X := X₂)) = borelFamily (X := X₁ × X₂) := by
  -- ── 第一向（LaTeX 第 276–280 行）：B(X₁) × B(X₂) ⊆ B(X₁ × X₂) ──────────────
  -- 笔记第 276–280 行：对 E₁ ∈ B(X₁)，取 Σ := {E ⊆ X₁ | π₁⁻¹(E) ∈ B(X₁×X₂)}，
  -- Σ 是 σ-代数、T₁ ⊆ Σ，故 B(X₁) ⊆ Σ，即 E₁ × X₂ = π₁⁻¹(E₁) ∈ B(X₁×X₂)。
  -- 该 Σ 论证见 `borelFamily_preimage_of_continuous`（下文直接引用）。
  have step1_fst : ∀ {E₁ : Set X₁}, E₁ ∈ borelFamily (X := X₁) →
      E₁ ×ˢ (univ : Set X₂) ∈ borelFamily (X := X₁ × X₂) := by
    intro E₁ hE₁
    -- E₁ × X₂ = π₁⁻¹(E₁)
    rw [Set.prod_univ]
    exact borelFamily_preimage_of_continuous continuous_fst hE₁
  -- 笔记第 280 行「同理 X₁ × E₂ ∈ B(X₁×X₂) 对 E₂ ∈ B(X₂) 成立」：
  -- 把 π₁ 换成 π₂、X₁ 换成 X₂、Set.prod_univ 换成 Set.univ_prod。
  have step1_snd : ∀ {E₂ : Set X₂}, E₂ ∈ borelFamily (X := X₂) →
      (univ : Set X₁) ×ˢ E₂ ∈ borelFamily (X := X₁ × X₂) := by
    intro E₂ hE₂
    -- X₁ × E₂ = π₂⁻¹(E₂)
    rw [Set.univ_prod]
    exact borelFamily_preimage_of_continuous continuous_snd hE₂
  -- 笔记第 280 行：每个可测矩形 E₁ × E₂ = (E₁ × X₂) ∩ (X₁ × E₂) 属于 B(X₁×X₂)
  have step1_rectangles : rectangles (borelFamily (X := X₁)) (borelFamily (X := X₂)) ⊆
      borelFamily (X := X₁ × X₂) := by
    rintro E ⟨E₁, hE₁, E₂, hE₂, rfl⟩
    have h := (isSigmaAlgebra_borelFamily (X := X₁ × X₂)).inter_mem
      (step1_fst hE₁) (step1_snd hE₂)
    rwa [Set.prod_inter_prod, inter_univ, univ_inter] at h
  -- 笔记第 280 行：故 B(X₁) × B(X₂) = σ₀(R) ⊆ B(X₁×X₂)（用 σ₀ 的最小性）
  have step1_direction : prodSigma (borelFamily (X := X₁)) (borelFamily (X := X₂)) ⊆
      borelFamily (X := X₁ × X₂) :=
    sigmaGenOf_minimal (isSigmaAlgebra_borelFamily (X := X₁ × X₂)) step1_rectangles
  -- ── 第二向（LaTeX 第 282–286 行）：B(X₁ × X₂) ⊆ B(X₁) × B(X₂) ──────────────
  have step2_direction : borelFamily (X := X₁ × X₂) ⊆
      prodSigma (borelFamily (X := X₁)) (borelFamily (X := X₂)) := by
    -- 笔记第 282 行：设 E_i 为 T_i 的可数基（i = 1,2）
    obtain ⟨b₁, hb₁_count, -, hb₁_basis⟩ := TopologicalSpace.exists_countable_basis X₁
    obtain ⟨b₂, hb₂_count, -, hb₂_basis⟩ := TopologicalSpace.exists_countable_basis X₂
    -- 笔记第 282 行：{V₁ × V₂ | Vᵢ ∈ Eᵢ} 可数
    have step2_basis_countable : (image2 (fun V₁ V₂ => V₁ ×ˢ V₂) b₁ b₂).Countable :=
      hb₁_count.image2 hb₂_count _
    -- 笔记第 282 行：{V₁ × V₂ | Vᵢ ∈ Eᵢ} 是乘积拓扑的基
    have step2_basis : IsTopologicalBasis (image2 (fun V₁ V₂ => V₁ ×ˢ V₂) b₁ b₂) :=
      hb₁_basis.prod hb₂_basis
    -- 「可数 + 基」给出乘积空间第二可数，这正是下面 `isOpen_sUnion_countable` 的前提
    have step2_secondCountable : SecondCountableTopology (X₁ × X₂) :=
      step2_basis.secondCountableTopology step2_basis_countable
    haveI : SecondCountableTopology (X₁ × X₂) := step2_secondCountable
    -- 笔记第 283–286 行：V₁ × V₂ = (V₁ × X₂) ∩ (X₁ × V₂) ∈ B(X₁) × B(X₂)
    have step2_basis_mem : image2 (fun V₁ V₂ => V₁ ×ˢ V₂) b₁ b₂ ⊆
        prodSigma (borelFamily (X := X₁)) (borelFamily (X := X₂)) := by
      rintro V ⟨V₁, hV₁, V₂, hV₂, rfl⟩
      -- Vᵢ 是开集，故是 Borel 集
      have hV₁_borel : V₁ ∈ borelFamily (X := X₁) :=
        isOpen_mem_borelFamily (hb₁_basis.isOpen hV₁)
      have hV₂_borel : V₂ ∈ borelFamily (X := X₂) :=
        isOpen_mem_borelFamily (hb₂_basis.isOpen hV₂)
      -- V₁ × X₂ = π₁⁻¹(V₁) 与 X₁ × V₂ = π₂⁻¹(V₂) 是可测矩形
      have hcyl₁ : V₁ ×ˢ (univ : Set X₂) ∈
          prodSigma (borelFamily (X := X₁)) (borelFamily (X := X₂)) :=
        subset_sigmaGenOf _ ⟨V₁, hV₁_borel, univ, isOpen_mem_borelFamily isOpen_univ, rfl⟩
      have hcyl₂ : (univ : Set X₁) ×ˢ V₂ ∈
          prodSigma (borelFamily (X := X₁)) (borelFamily (X := X₂)) :=
        subset_sigmaGenOf _ ⟨univ, isOpen_mem_borelFamily isOpen_univ, V₂, hV₂_borel, rfl⟩
      -- 乘积 σ-代数是 σ-代数，故对交封闭
      have h := (sigmaGenOf_isSigmaAlgebra _).inter_mem hcyl₁ hcyl₂
      rwa [Set.prod_inter_prod, inter_univ, univ_inter] at h
    -- 笔记第 282 行：每个乘积开集 U 是基中元素之并，由可数性取出可数子族 T
    have step2_open : {U : Set (X₁ × X₂) | IsOpen U} ⊆
        prodSigma (borelFamily (X := X₁)) (borelFamily (X := X₂)) := by
      intro U hU
      -- U = ⋃₀ {V ∈ 基 | V ⊆ U}
      have hU_sUnion : U =
          ⋃₀ {V : Set (X₁ × X₂) | V ∈ image2 (fun V₁ V₂ => V₁ ×ˢ V₂) b₁ b₂ ∧ V ⊆ U} :=
        step2_basis.open_eq_sUnion' hU
      -- 用第二可数性取出可数子族 T ⊆ 基，使 U = ⋃₀ T
      obtain ⟨T, hT_count, hT_sub, hT_sUnion⟩ :=
        isOpen_sUnion_countable
          {V : Set (X₁ × X₂) | V ∈ image2 (fun V₁ V₂ => V₁ ×ˢ V₂) b₁ b₂ ∧ V ⊆ U}
          (fun V hV => step2_basis.isOpen hV.1)
      have hU_T : U = ⋃₀ T := hU_sUnion.trans hT_sUnion.symm
      -- T 的每个元素属于乘积 σ-代数
      have hT_mem : T ⊆ prodSigma (borelFamily (X := X₁)) (borelFamily (X := X₂)) :=
        fun V hV => step2_basis_mem (hT_sub hV).1
      -- 乘积 σ-代数对可数并封闭
      rw [hU_T]
      exact isSigmaAlgebra_sUnion_mem (sigmaGenOf_isSigmaAlgebra _) hT_count hT_mem
    -- 笔记第 286 行：乘积拓扑的每个开集属于 B(X₁) × B(X₂)，
    -- 故 B(X₁ × X₂) = σ₀(T_{乘积}) ⊆ B(X₁) × B(X₂)（用 σ₀ 的最小性）
    exact sigmaGenOf_minimal (sigmaGenOf_isSigmaAlgebra _) step2_open
  -- ── 合并：两个包含给出等式 ─────────────────────────────────────────────────
  exact Subset.antisymm step1_direction step2_direction

/-! ## 「特别地」：`B(ℝ^M) × B(ℝ^N) = B(ℝ^{M+N})` -/

/-- LaTeX: `theorem:ch01-Borel乘积`（`section-02.tex` 第 272 行，「特别地」一句）

笔记原文：
> 特别地，$\mathcal{B}(\mathbb{R}^M)\times\mathcal{B}(\mathbb{R}^N)
> =\mathcal{B}(\mathbb{R}^{M+N})$（$M,N\in\mathbb{N}$）。

笔记第 288 行的论证：$\mathbb{R}^k$ 具有可数基（有理端点的开盒），且
$\mathbb{R}^M\times\mathbb{R}^N=\mathbb{R}^{M+N}$，故取 $X_1=\mathbb{R}^M$、
$X_2=\mathbb{R}^N$ 即得。

Lean 中的困难只在最后一句的类型识别：`(Fin M → ℝ) × (Fin N → ℝ)` 与
`Fin (M + N) → ℝ` 不是同一个类型。用规范同胚
`e := Fin.appendHomeomorph (X := ℝ) M N : (Fin M → ℝ) × (Fin N → ℝ) ≃ₜ (Fin (M+N) → ℝ)`
（把 `Fin M`、`Fin N` 两段函数拼接成 `Fin (M+N)` 上的函数）表述：同一个集合 `E`
属于左端的乘积 σ-代数，当且仅当它在 `e` 下的像 `e '' E` 属于 `B(ℝ^{M+N})`。
`e` 是双连续双射，故 Borel 结构被双向保持；这正是笔记等式在类型识别下的含义。

假设对应：
  - 笔记「$M,N\in\mathbb{N}$」 ↔ 显式参数 `M N : ℕ`
  - 笔记「$\mathbb{R}^k$ 具有可数基」 ↔ 实例 `SecondCountableTopology (Fin k → ℝ)`
    （`Fin k` 有限、`ℝ` 第二可数，由类型类自动合成）

结论对应：
  - 笔记「$E\in\mathcal{B}(\mathbb{R}^M)\times\mathcal{B}(\mathbb{R}^N)$」
    ↔ `E ∈ prodSigma (borelFamily (X := Fin M → ℝ)) (borelFamily (X := Fin N → ℝ))`
  - 笔记「同一集合（在 $\mathbb{R}^M\times\mathbb{R}^N=\mathbb{R}^{M+N}$ 的识别下）
    属于 $\mathcal{B}(\mathbb{R}^{M+N})$」
    ↔ `(Fin.appendHomeomorph (X := ℝ) M N) '' E ∈ borelFamily (X := Fin (M + N) → ℝ)`
  - 笔记的集合等式（逐点相等）↔ 这里的 `∀ E, (_ ↔ _)`

量词顺序：`∀ E, (E ∈ 左端 ↔ e '' E ∈ 右端)`，全称量词在外，与笔记的集合等式一致。
常数依赖：`e` 依赖 `M, N`（笔记的 $M,N$ 也是等式的固定参数），无其他依赖。 -/
theorem theorem_ch01_borelProduct_real (M N : ℕ) :
    ∀ E : Set ((Fin M → ℝ) × (Fin N → ℝ)),
      (E ∈ prodSigma (borelFamily (X := Fin M → ℝ)) (borelFamily (X := Fin N → ℝ)) ↔
        (Fin.appendHomeomorph (X := ℝ) M N) '' E ∈ borelFamily (X := Fin (M + N) → ℝ)) := by
  intro E
  -- 笔记第 288 行：ℝ^k 具有可数基，故主定理适用于 X₁ = ℝ^M、X₂ = ℝ^N
  rw [theorem_ch01_borelProduct (X₁ := Fin M → ℝ) (X₂ := Fin N → ℝ)]
  -- 剩下的是规范同胚 e : ℝ^M × ℝ^N ≃ₜ ℝ^{M+N} 双向保持 Borel 集
  exact (borelFamily_image_homeomorph (Fin.appendHomeomorph (X := ℝ) M N) E).symm

end LeanProject.MeasureNotes
