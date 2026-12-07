import MathNote.MeasureTheory.Ch01.Basic

/-!
# §1.2 命题 `example:ch01-N胞腔`（`section-02.tex` 第 49–89 行）

本文件完整形式化笔记中的命题：`N`-胞腔族 `I_n` 是半代数，且由 `I_n` 生成的代数
`A₀(I_n)` 恰由 `N`-胞腔的有限不交并组成。证明严格按笔记 Step 1–3 分步。

## 编码说明

笔记第 50–53 行把 `N`-胞腔写成
`(a,b] = {x | x_i ∈ [-∞,∞], a_i < x_i ≤ b_i}`，端点 `a_i,b_i ∈ [-∞,∞]`。
但笔记第 71 行计算交时写的是 `x ∈ ℝ^n`，第 80 行又说 `a_k = -∞` 时 `C_k^- = ∅`。
这两处只在「点 `x` 是有限实向量」时成立：若允许 `x_i = -∞`，则 `(-∞,b]^n` 的补集
含有坐标取 `-∞` 的点，而任何胞腔 `(a,b]` 都要求 `a_i < x_i`，故不含坐标取 `-∞`
的点，于是补集不能写成有限个胞腔之并，`I_n` 甚至不是半代数。
因此本文件按笔记第 71 行的 `x ∈ ℝ^n` 取载体 `Fin n → ℝ`，只把端点放在
`EReal = [-∞,+∞]` 中；这是笔记内部唯一自洽的读法（已在报告中登记）。
-/

open Set
open scoped BigOperators

namespace LeanProject.MeasureNotes

variable {n : ℕ}

/-- `N`-胞腔 `(a,b]`（LaTeX 第 50–53 行）：
`{x : Fin n → ℝ | ∀ i, a i < x i ≤ b i}`，端点取 `EReal = [-∞,+∞]`。 -/
def Cell (a b : Fin n → EReal) : Set (Fin n → ℝ) :=
  {x | ∀ i, a i < (x i : EReal) ∧ (x i : EReal) ≤ b i}

/-- `N`-胞腔族 `I_n`（LaTeX 第 58 行）。

按笔记 Step 1（第 73 行）的修正，把空集并入 `I_n`：原定义只含 `a < b` 的胞腔时，
两个胞腔之交可能为空集，故 `I_n` 对交不封闭；并入空集后才对有限交封闭。 -/
def NCell : Set (Set (Fin n → ℝ)) :=
  {C | C = ∅ ∨ ∃ a b : Fin n → EReal, (∀ i, a i < b i) ∧ C = Cell a b}

/-- `N`-胞腔的体积（LaTeX 第 54–57 行）：`vol((a,b]) = ∏ i, (b i - a i)`。

笔记只给出体积的定义，命题本身不涉及体积的任何性质，故此处只作定义。 -/
noncomputable def cellVolume (a b : Fin n → EReal) : EReal :=
  ∏ i, (b i - a i)

/-! ## 胞腔的基本引理 -/

@[simp]
theorem mem_Cell {a b : Fin n → EReal} {x : Fin n → ℝ} :
    x ∈ Cell a b ↔ ∀ i, a i < (x i : EReal) ∧ (x i : EReal) ≤ b i :=
  Iff.rfl

/-- 两个胞腔之交仍是胞腔（LaTeX 第 65–73 行，Step 1 的集合等式）：
`(a,b] ∩ (c,d] = (max a c, min b d]`。 -/
theorem Cell_inter (a b c d : Fin n → EReal) :
    Cell a b ∩ Cell c d =
      Cell (fun i => max (a i) (c i)) (fun i => min (b i) (d i)) := by
  ext x
  simp only [mem_Cell, Set.mem_inter_iff, max_lt_iff, le_min_iff]
  constructor
  · rintro ⟨h₁, h₂⟩ i
    exact ⟨⟨(h₁ i).1, (h₂ i).1⟩, (h₁ i).2, (h₂ i).2⟩
  · intro h
    exact ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩, fun i => ⟨(h i).1.2, (h i).2.2⟩⟩

/-- 若某个坐标上 `b i ≤ a i`，则胞腔 `(a,b]` 为空集。 -/
theorem Cell_eq_empty_of_exists_le {a b : Fin n → EReal} (h : ∃ i, b i ≤ a i) :
    Cell a b = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_Cell] at hx
  obtain ⟨i, hi⟩ := h
  exact (not_lt_of_ge (le_trans (hx i).2 hi)) (hx i).1

/-- 若并非 `a i < b i` 对每个 `i` 成立，则胞腔 `(a,b]` 为空集。 -/
theorem Cell_eq_empty_of_not_lt {a b : Fin n → EReal} (h : ¬ ∀ i, a i < b i) :
    Cell a b = ∅ := by
  rw [not_forall] at h
  obtain ⟨i, hi⟩ := h
  exact Cell_eq_empty_of_exists_le ⟨i, le_of_not_gt hi⟩

/-- 全空间是胞腔 `(-∞,+∞]^n`。 -/
theorem Cell_bot_top :
    Cell (fun _ : Fin n => (⊥ : EReal)) (fun _ => ⊤) = univ := by
  ext x
  simp only [mem_Cell, Set.mem_univ, iff_true]
  intro i
  exact ⟨EReal.bot_lt_coe _, le_top⟩

/-! ## Step 1：`I_n` 对有限交封闭（LaTeX 第 65–73 行） -/

/-- 空集属于 `I_n`（笔记 Step 1 的修正：把空集并入退化情形）。 -/
theorem empty_mem_NCell : (∅ : Set (Fin n → ℝ)) ∈ NCell :=
  Or.inl rfl

/-- 非退化胞腔属于 `I_n`。 -/
theorem cell_mem_NCell {a b : Fin n → EReal} (h : ∀ i, a i < b i) :
    Cell a b ∈ NCell :=
  Or.inr ⟨a, b, h, rfl⟩

/-- **Step 1**：`I_n` 对二元交封闭（LaTeX 第 65–73 行）。

设 `(a,b],(c,d] ∈ I_n`，令 `u_i = max(a_i,c_i)`、`v_i = min(b_i,d_i)`；
当 `u_i < v_i` 对每个 `i` 成立时交为胞腔 `(u,v]`，否则为空集。 -/
theorem inter_mem_NCell {C D : Set (Fin n → ℝ)} (hC : C ∈ NCell) (hD : D ∈ NCell) :
    C ∩ D ∈ NCell := by
  rcases hC with hC | ⟨a, b, hab, hCab⟩
  · rw [hC, Set.empty_inter]
    exact empty_mem_NCell
  rcases hD with hD | ⟨c, d, hcd, hDcd⟩
  · rw [hD, Set.inter_empty]
    exact empty_mem_NCell
  rw [hCab, hDcd, Cell_inter]
  by_cases h : ∀ i, max (a i) (c i) < min (b i) (d i)
  · exact cell_mem_NCell h
  · rw [Cell_eq_empty_of_not_lt h]
    exact empty_mem_NCell

/-! ## Step 2：补集的有限不交分解（LaTeX 第 75–82 行） -/

/-- 第 `k` 个「左块」`C_k^-`（LaTeX 第 75–78 行）：
前 `k-1` 个坐标在 `(a_j,b_j]` 中，第 `k` 个坐标 `≤ a_k`，其余坐标任意。 -/
def CellLeft (a b : Fin n → EReal) (k : Fin n) : Set (Fin n → ℝ) :=
  {x | (∀ j : Fin n, j < k → a j < (x j : EReal) ∧ (x j : EReal) ≤ b j) ∧
    (x k : EReal) ≤ a k}

/-- 第 `k` 个「右块」`C_k^+`（LaTeX 第 75–78 行）：
前 `k-1` 个坐标在 `(a_j,b_j]` 中，第 `k` 个坐标 `> b_k`，其余坐标任意。 -/
def CellRight (a b : Fin n → EReal) (k : Fin n) : Set (Fin n → ℝ) :=
  {x | (∀ j : Fin n, j < k → a j < (x j : EReal) ∧ (x j : EReal) ≤ b j) ∧
    b k < (x k : EReal)}

/-- `C_k^-` 作为胞腔的左端点。 -/
noncomputable def leftLo (a b : Fin n → EReal) (k : Fin n) : Fin n → EReal :=
  fun j => if j < k then a j else ⊥

/-- `C_k^-` 作为胞腔的右端点。 -/
noncomputable def leftHi (a b : Fin n → EReal) (k : Fin n) : Fin n → EReal :=
  fun j => if j < k then b j else if j = k then a k else ⊤

/-- `C_k^+` 作为胞腔的左端点。 -/
noncomputable def rightLo (a b : Fin n → EReal) (k : Fin n) : Fin n → EReal :=
  fun j => if j < k then a j else if j = k then b k else ⊥

/-- `C_k^+` 作为胞腔的右端点。 -/
noncomputable def rightHi (a b : Fin n → EReal) (k : Fin n) : Fin n → EReal :=
  fun j => if j < k then b j else ⊤

/-- `C_k^-` 等于胞腔 `(leftLo, leftHi]`（当 `a_k ≠ -∞` 时是真胞腔，否则为空集）。

注意等式本身是无条件成立的：第 `k` 个坐标处的 `⊥ < x_k` 对实点恒真，
所以即使 `a_k = -∞`，`Cell leftLo leftHi` 与 `C_k^-` 仍然相同（此时两者都是空集）。 -/
theorem CellLeft_eq_Cell (a b : Fin n → EReal) (k : Fin n) :
    CellLeft a b k = Cell (leftLo a b k) (leftHi a b k) := by
  ext x
  simp only [CellLeft, mem_Cell, leftLo, leftHi]
  constructor
  · rintro ⟨h₁, h₂⟩ j
    by_cases hjk : j < k
    · simpa [hjk] using h₁ j hjk
    · by_cases hje : j = k
      · subst hje
        simp only [leftLo, leftHi, lt_self_iff_false, if_false, if_pos rfl]
        exact ⟨EReal.bot_lt_coe _, h₂⟩
      · simp [hjk, hje]
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · have hj' := h j
      simpa [hj] using hj'
    · have hk' := h k
      simpa using hk'.2

/-- `C_k^+` 等于胞腔 `(rightLo, rightHi]`（当 `b_k ≠ +∞` 时是真胞腔，否则为空集）。 -/
theorem CellRight_eq_Cell (a b : Fin n → EReal) (k : Fin n) :
    CellRight a b k = Cell (rightLo a b k) (rightHi a b k) := by
  ext x
  simp only [CellRight, mem_Cell, rightLo, rightHi]
  constructor
  · rintro ⟨h₁, h₂⟩ j
    by_cases hjk : j < k
    · simpa [hjk] using h₁ j hjk
    · by_cases hje : j = k
      · subst hje
        simp only [rightLo, rightHi, lt_self_iff_false, if_false, if_pos rfl]
        exact ⟨h₂, le_top⟩
      · simp [hjk, hje]
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · have hj' := h j
      simpa [hj] using hj'
    · have hk' := h k
      simpa using hk'.1

/-- `C_k^- ∈ I_n`（LaTeX 第 80 行：`a_k = -∞` 时 `C_k^- = ∅`，空的情形舍去）。 -/
theorem CellLeft_mem_NCell {a b : Fin n → EReal} (hab : ∀ i, a i < b i) (k : Fin n) :
    CellLeft a b k ∈ NCell := by
  by_cases h : a k = ⊥
  · have hempty : CellLeft a b k = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [CellLeft] at hx
      rw [h] at hx
      exact (not_le_of_gt (EReal.bot_lt_coe (x k))) hx.2
    rw [hempty]
    exact empty_mem_NCell
  · have hlt : ∀ i, leftLo a b k i < leftHi a b k i := by
      intro i
      by_cases hik : i < k
      · simp only [leftLo, leftHi, if_pos hik]
        exact hab i
      · by_cases hie : i = k
        · subst hie
          simp only [leftLo, leftHi, lt_self_iff_false, if_false, if_pos rfl]
          exact bot_lt_iff_ne_bot.mpr h
        · simp only [leftLo, leftHi, if_neg hik, if_neg hie]
          exact bot_lt_top
    rw [CellLeft_eq_Cell]
    exact cell_mem_NCell hlt

/-- `C_k^+ ∈ I_n`（LaTeX 第 80 行：`b_k = +∞` 时 `C_k^+ = ∅`，空的情形舍去）。 -/
theorem CellRight_mem_NCell {a b : Fin n → EReal} (hab : ∀ i, a i < b i) (k : Fin n) :
    CellRight a b k ∈ NCell := by
  by_cases h : b k = ⊤
  · have hempty : CellRight a b k = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [CellRight] at hx
      rw [h] at hx
      exact (not_lt_of_ge le_top) hx.2
    rw [hempty]
    exact empty_mem_NCell
  · have hlt : ∀ i, rightLo a b k i < rightHi a b k i := by
      intro i
      by_cases hik : i < k
      · simp only [rightLo, rightHi, if_pos hik]
        exact hab i
      · by_cases hie : i = k
        · subst hie
          simp only [rightLo, rightHi, lt_self_iff_false, if_false, if_pos rfl]
          exact lt_top_iff_ne_top.mpr h
        · simp only [rightLo, rightHi, if_neg hik, if_neg hie]
          exact bot_lt_top
    rw [CellRight_eq_Cell]
    exact cell_mem_NCell hlt

/-- `C_k^-` 与 `C_k^+` 不交（同一 `k`）。 -/
theorem disjoint_CellLeft_CellRight_same {a b : Fin n → EReal} (hab : ∀ i, a i < b i)
    (k : Fin n) : Disjoint (CellLeft a b k) (CellRight a b k) := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact (not_lt_of_ge (le_of_lt (hab k))) (lt_of_lt_of_le hy.2 hx.2)

/-- 不同 `k` 的 `C_k^-` 两两不交。 -/
theorem disjoint_CellLeft_CellLeft {a b : Fin n → EReal} {k l : Fin n} (hkl : k ≠ l) :
    Disjoint (CellLeft a b k) (CellLeft a b l) := by
  rcases lt_or_gt_of_ne hkl with h | h
  · rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge hx.2) (hy.1 k h).1
  · rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge hy.2) (hx.1 l h).1

/-- 不同 `k` 的 `C_k^-` 与 `C_l^+` 不交。 -/
theorem disjoint_CellLeft_CellRight {a b : Fin n → EReal} {k l : Fin n} (hkl : k ≠ l) :
    Disjoint (CellLeft a b k) (CellRight a b l) := by
  rcases lt_or_gt_of_ne hkl with h | h
  · rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge hx.2) (hy.1 k h).1
  · rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge (hx.1 l h).2) hy.2

/-- 不同 `k` 的 `C_k^+` 两两不交。 -/
theorem disjoint_CellRight_CellRight {a b : Fin n → EReal} {k l : Fin n} (hkl : k ≠ l) :
    Disjoint (CellRight a b k) (CellRight a b l) := by
  rcases lt_or_gt_of_ne hkl with h | h
  · rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge (hy.1 k h).2) hx.2
  · rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge (hx.1 l h).2) hy.2

/-- 取最小的不满足坐标（LaTeX 第 82 行「取最小的 `k` 使 `x_k ∉ (a_k,b_k]`」）。 -/
theorem exists_min_violation {a b : Fin n → EReal} {x : Fin n → ℝ}
    (hx : x ∉ Cell a b) :
    ∃ k : Fin n,
      (∀ j : Fin n, j < k → a j < (x j : EReal) ∧ (x j : EReal) ≤ b j) ∧
        ((x k : EReal) ≤ a k ∨ b k < (x k : EReal)) := by
  classical
  have h : ∃ i : Fin n, ¬(a i < (x i : EReal) ∧ (x i : EReal) ≤ b i) := by
    simpa only [mem_Cell, not_forall] using hx
  let S : Finset (Fin n) :=
    Finset.univ.filter fun i => ¬(a i < (x i : EReal) ∧ (x i : EReal) ≤ b i)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  refine ⟨S.min' hS, ?_, ?_⟩
  · intro j hj
    have hjS : j ∉ S := by
      intro hjs
      exact absurd hj (not_lt.mpr (Finset.min'_le S j hjs))
    have hP : a j < (x j : EReal) ∧ (x j : EReal) ≤ b j := by
      by_contra hcon
      exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcon⟩)
    exact hP
  · have hkS : S.min' hS ∈ S := Finset.min'_mem S hS
    have hPk : ¬(a (S.min' hS) < (x (S.min' hS) : EReal) ∧
        (x (S.min' hS) : EReal) ≤ b (S.min' hS)) :=
      (Finset.mem_filter.mp hkS).2
    by_cases hle : (x (S.min' hS) : EReal) ≤ a (S.min' hS)
    · exact Or.inl hle
    · have hag : a (S.min' hS) < (x (S.min' hS) : EReal) := not_le.mp hle
      have hnb : ¬(x (S.min' hS) : EReal) ≤ b (S.min' hS) := fun hb => hPk ⟨hag, hb⟩
      exact Or.inr (not_le.mp hnb)

/-- `C^c ⊆ ⋃_k (C_k^- ∪ C_k^+)`（LaTeX 第 82 行前半）。 -/
theorem compl_Cell_subset (a b : Fin n → EReal) :
    (Cell a b)ᶜ ⊆ ⋃ k : Fin n, (CellLeft a b k ∪ CellRight a b k) := by
  intro x hx
  obtain ⟨k, hpre, hviol⟩ := exists_min_violation hx
  rw [Set.mem_iUnion]
  refine ⟨k, ?_⟩
  rcases hviol with h | h
  · exact Or.inl ⟨hpre, h⟩
  · exact Or.inr ⟨hpre, h⟩

/-- `C_k^- ⊆ C^c`。 -/
theorem CellLeft_subset_compl {a b : Fin n → EReal} {k : Fin n} :
    CellLeft a b k ⊆ (Cell a b)ᶜ := by
  intro x hx hxc
  exact (not_lt_of_ge hx.2) ((hxc k).1)

/-- `C_k^+ ⊆ C^c`。 -/
theorem CellRight_subset_compl {a b : Fin n → EReal} {k : Fin n} :
    CellRight a b k ⊆ (Cell a b)ᶜ := by
  intro x hx hxc
  exact (not_lt_of_ge ((hxc k).2)) hx.2

/-- **Step 2 的补集等式**：`C^c = ⋃_k (C_k^- ∪ C_k^+)`（LaTeX 第 82 行）。 -/
theorem compl_Cell_eq (a b : Fin n → EReal) :
    (Cell a b)ᶜ = ⋃ k : Fin n, (CellLeft a b k ∪ CellRight a b k) := by
  refine Set.Subset.antisymm (compl_Cell_subset a b) ?_
  intro x hx
  rw [Set.mem_iUnion] at hx
  obtain ⟨k, hk⟩ := hx
  rcases hk with hk | hk
  · exact CellLeft_subset_compl hk
  · exact CellRight_subset_compl hk

/-- 把 `C_k^-`、`C_k^+` 统一编号为 `Fin n × Bool` 上的族（`false` 对应 `-`，`true` 对应 `+`）。 -/
def complFamily (a b : Fin n → EReal) : Fin n × Bool → Set (Fin n → ℝ)
  | (k, false) => CellLeft a b k
  | (k, true) => CellRight a b k

/-- `complFamily` 的每个成员属于 `I_n`。 -/
theorem complFamily_mem {a b : Fin n → EReal} (hab : ∀ i, a i < b i) (p : Fin n × Bool) :
    complFamily a b p ∈ NCell := by
  rcases p with ⟨k, bl⟩
  cases bl
  · exact CellLeft_mem_NCell hab k
  · exact CellRight_mem_NCell hab k

/-- `complFamily` 两两不交（LaTeX 第 82 行末：「各 `C_k^±` 两两不交」）。 -/
theorem complFamily_pairwise_disjoint {a b : Fin n → EReal} (hab : ∀ i, a i < b i) :
    Pairwise fun p q : Fin n × Bool => Disjoint (complFamily a b p) (complFamily a b q) := by
  rintro ⟨k, bk⟩ ⟨l, bl⟩ hne
  cases bk <;> cases bl
  · exact disjoint_CellLeft_CellLeft fun h => hne (by simp [h])
  · by_cases hkl : k = l
    · subst hkl
      exact disjoint_CellLeft_CellRight_same hab k
    · exact disjoint_CellLeft_CellRight hkl
  · by_cases hkl : k = l
    · subst hkl
      exact (disjoint_CellLeft_CellRight_same hab k).symm
    · exact (disjoint_CellLeft_CellRight (k := l) (l := k) fun h => hkl h.symm).symm
  · exact disjoint_CellRight_CellRight fun h => hne (by simp [h])

theorem complFamily_iUnion (a b : Fin n → EReal) :
    (⋃ p : Fin n × Bool, complFamily a b p) =
      ⋃ k : Fin n, (CellLeft a b k ∪ CellRight a b k) := by
  ext x
  simp only [Set.mem_iUnion, complFamily]
  constructor
  · rintro ⟨⟨k, bl⟩, hx⟩
    cases bl
    · exact ⟨k, Or.inl hx⟩
    · exact ⟨k, Or.inr hx⟩
  · rintro ⟨k, hx | hx⟩
    · exact ⟨(k, false), hx⟩
    · exact ⟨(k, true), hx⟩

/-- 补集的有限不交并分解（`Fin n × Bool` 编号版，LaTeX 第 75–82 行）。 -/
theorem compl_Cell_eq_iUnion_family (a b : Fin n → EReal) :
    (Cell a b)ᶜ = ⋃ p : Fin n × Bool, complFamily a b p := by
  rw [compl_Cell_eq, complFamily_iUnion]

/-! ## Step 3：生成代数的刻画（LaTeX 第 84–88 行） -/

/-- `E` 是 `I_n` 中有限多个两两不交成员之并（笔记 Step 3 中定义的族 `D`）。

笔记原文（第 84 行）：「令 `D` 为由 `∅` 与 `N`-胞腔的有限不交并组成的族。」
这里 `p = 0` 对应空并 `⋃ k : Fin 0, C k = ∅`。 -/
def IsFDU (E : Set (Fin n → ℝ)) : Prop :=
  ∃ p : ℕ, ∃ C : Fin p → Set (Fin n → ℝ),
    (∀ k, C k ∈ NCell) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧ E = ⋃ k, C k

/-- 把任意有限类型 `ι` 编号的族改写成 `Fin p` 编号的族（笔记的 `p` 是任取的有限数）。 -/
theorem exists_fin_family {α : Type*} {ι : Type*} [Fintype ι] {S : Set (Set α)}
    {G : ι → Set α} (hG : ∀ i, G i ∈ S)
    (hdisj : Pairwise fun i j => Disjoint (G i) (G j)) {E : Set α}
    (hE : E = ⋃ i, G i) :
    ∃ p : ℕ, ∃ F : Fin p → Set α,
      (∀ j, F j ∈ S) ∧ Pairwise (fun i j => Disjoint (F i) (F j)) ∧ E = ⋃ j, F j := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => G (e.symm j), ?_, ?_, ?_⟩
  · intro j
    exact hG _
  · intro i j hij
    exact hdisj fun h => hij (e.symm.injective h)
  · rw [hE]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e i, by simpa using hi⟩
    · rintro ⟨j, hj⟩
      exact ⟨e.symm j, hj⟩

/-- `∅ ∈ D`（LaTeX 第 84 行：「则 `∅ ∈ D`」，取 `p = 0`）。 -/
theorem fdu_empty : IsFDU (∅ : Set (Fin n → ℝ)) := by
  refine ⟨0, Fin.elim0, ?_, ?_, ?_⟩
  · intro k
    exact k.elim0
  · intro i
    exact i.elim0
  · simp

/-- `univ ∈ D`（LaTeX 第 84 行：`ℝ^n = (-∞,+∞]^n ∈ I_n ⊆ D`）。 -/
theorem fdu_univ : IsFDU (univ : Set (Fin n → ℝ)) := by
  refine ⟨1, fun _ => univ, ?_, ?_, ?_⟩
  · intro _
    rw [← Cell_bot_top]
    exact cell_mem_NCell fun _ => bot_lt_top
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · ext x
    simp

/-- 每个 `I_n` 成员属于 `D`（单元素不交并）。 -/
theorem fdu_cell {C : Set (Fin n → ℝ)} (hC : C ∈ NCell) : IsFDU C := by
  refine ⟨1, fun _ => C, ?_, ?_, ?_⟩
  · intro _
    exact hC
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · ext x
    simp

/-- 有限多个两两不交的 `D` 成员之并仍属于 `D`（把各自的胞腔分解拼接起来）。 -/
theorem fdu_iUnion_of_disjoint {ι : Type*} [Fintype ι] {A : ι → Set (Fin n → ℝ)}
    (hA : ∀ i, IsFDU (A i)) (hdisj : Pairwise fun i j => Disjoint (A i) (A j)) :
    IsFDU (⋃ i, A i) := by
  classical
  choose p C hC using hA
  let G : (Σ i, Fin (p i)) → Set (Fin n → ℝ) := fun s => C s.1 s.2
  have hGmem : ∀ s, G s ∈ NCell := fun s => (hC s.1).1 s.2
  have hGdisj : Pairwise fun s t => Disjoint (G s) (G t) := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hne
    by_cases hij : i = j
    · subst hij
      have hkl : k ≠ l := fun h => hne (by subst h; rfl)
      exact (hC i).2.1 hkl
    · have hsub_i : G ⟨i, k⟩ ⊆ A i := by
        rw [(hC i).2.2]
        exact subset_iUnion (fun k => C i k) k
      have hsub_j : G ⟨j, l⟩ ⊆ A j := by
        rw [(hC j).2.2]
        exact subset_iUnion (fun l => C j l) l
      exact Disjoint.mono hsub_i hsub_j (hdisj hij)
  have hunion : (⋃ i, A i) = ⋃ s : Σ i, Fin (p i), G s := by
    ext x
    simp only [Set.mem_iUnion, G]
    constructor
    · rintro ⟨i, hx⟩
      rw [(hC i).2.2] at hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      exact ⟨⟨i, k⟩, hk⟩
    · rintro ⟨⟨i, k⟩, hx⟩
      refine ⟨i, ?_⟩
      rw [(hC i).2.2]
      exact Set.mem_iUnion.mpr ⟨k, hx⟩
  exact exists_fin_family hGmem hGdisj hunion

/-- `D` 对有限交封闭（LaTeX 第 84 行：「两个有限不交并之交为 `⋃_{i,j}(A_i ∩ B_j)`，
其中每个 `A_i ∩ B_j` 是胞腔或空集，且两两不交」）。 -/
theorem fdu_inter {E F : Set (Fin n → ℝ)} (hE : IsFDU E) (hF : IsFDU F) :
    IsFDU (E ∩ F) := by
  obtain ⟨p, C, hC, hCdisj, rfl⟩ := hE
  obtain ⟨q, D, hD, hDdisj, rfl⟩ := hF
  have hEq : (⋃ k : Fin p, C k) ∩ (⋃ l : Fin q, D l)
      = ⋃ kl : Fin p × Fin q, (C kl.1 ∩ D kl.2) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
      exact ⟨(k, l), hk, hl⟩
    · rintro ⟨⟨k, l⟩, hk, hl⟩
      exact ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
  rw [hEq]
  apply fdu_iUnion_of_disjoint
  · intro kl
    exact fdu_cell (inter_mem_NCell (hC kl.1) (hD kl.2))
  · rintro ⟨k, l⟩ ⟨k', l'⟩ hne
    by_cases hk : k = k'
    · subst hk
      have hl : l ≠ l' := fun h => hne (by subst h; rfl)
      exact Disjoint.mono (Set.inter_subset_right) (Set.inter_subset_right) (hDdisj hl)
    · exact Disjoint.mono (Set.inter_subset_left) (Set.inter_subset_left) (hCdisj hk)

/-- `D` 对有限交封闭（`Fin m` 编号版；`m = 0` 时交集为 `univ`）。 -/
theorem fdu_iInter_fin : ∀ (m : ℕ) (A : Fin m → Set (Fin n → ℝ)),
    (∀ i, IsFDU (A i)) → IsFDU (⋂ i, A i)
  | 0, A, _ => by
      have h : (⋂ i : Fin 0, A i) = univ := by
        ext x
        simp
      rw [h]
      exact fdu_univ
  | m + 1, A, hA => by
      have hEq : (⋂ i : Fin (m + 1), A i) = A 0 ∩ ⋂ i : Fin m, A i.succ := by
        ext x
        simp only [Set.mem_iInter, Set.mem_inter_iff]
        constructor
        · intro h
          exact ⟨h 0, fun i => h i.succ⟩
        · rintro ⟨h0, h⟩ k
          rcases Fin.eq_zero_or_eq_succ k with hk | ⟨j, hj⟩
          · simpa [hk] using h0
          · simpa [hj] using h j
      rw [hEq]
      exact fdu_inter (hA 0) (fdu_iInter_fin m (fun i => A i.succ) (fun i => hA i.succ))

/-- 一个胞腔与一个 `I_n` 成员之差属于 `D`（LaTeX 第 84、88 行：
`C_k \ D_l = C_k ∩ D_l^c`，由 Step 2 是 `D` 中的有限不交并）。 -/
theorem fdu_sdiff_cell {C D : Set (Fin n → ℝ)} (hC : C ∈ NCell) (hD : D ∈ NCell) :
    IsFDU (C \ D) := by
  rcases hC with hC0 | ⟨a, b, hab, hCab⟩
  · rw [hC0, Set.empty_sdiff]
    exact fdu_empty
  rcases hD with hD0 | ⟨c, d, hcd, hDcd⟩
  · rw [hD0, Set.sdiff_empty, hCab]
    exact fdu_cell (cell_mem_NCell hab)
  · rw [hCab, hDcd, Set.sdiff_eq, compl_Cell_eq_iUnion_family, Set.inter_iUnion]
    apply fdu_iUnion_of_disjoint
    · intro p
      exact fdu_cell (inter_mem_NCell (cell_mem_NCell hab) (complFamily_mem hcd p))
    · intro p q hpq
      exact Disjoint.mono (Set.inter_subset_right) (Set.inter_subset_right)
        (complFamily_pairwise_disjoint hcd hpq)

/-- `D` 对差集封闭（LaTeX 第 84–88 行）：
`E \ F = ⋃_k ⋂_l (C_k \ D_l)`，右侧是两两不交的有限不交并。 -/
theorem fdu_diff {E F : Set (Fin n → ℝ)} (hE : IsFDU E) (hF : IsFDU F) :
    IsFDU (E \ F) := by
  obtain ⟨p, C, hC, hCdisj, rfl⟩ := hE
  obtain ⟨q, D, hD, hDdisj, rfl⟩ := hF
  have hA : ∀ k : Fin p, IsFDU (C k ∩ ⋂ l : Fin q, (C k \ D l)) := by
    intro k
    exact fdu_inter (fdu_cell (hC k))
      (fdu_iInter_fin q (fun l => C k \ D l) (fun l => fdu_sdiff_cell (hC k) (hD l)))
  have hEq : (⋃ k : Fin p, C k) \ (⋃ l : Fin q, D l)
      = ⋃ k : Fin p, (C k ∩ ⋂ l : Fin q, (C k \ D l)) := by
    ext x
    constructor
    · intro hx
      rw [Set.mem_sdiff] at hx
      obtain ⟨hxU, hxF⟩ := hx
      rw [Set.mem_iUnion] at hxU
      obtain ⟨k, hk⟩ := hxU
      rw [Set.mem_iUnion]
      refine ⟨k, ?_⟩
      rw [Set.mem_inter_iff]
      refine ⟨hk, ?_⟩
      rw [Set.mem_iInter]
      intro l
      rw [Set.mem_sdiff]
      exact ⟨hk, fun hl => hxF (Set.mem_iUnion.mpr ⟨l, hl⟩)⟩
    · intro hx
      rw [Set.mem_iUnion] at hx
      obtain ⟨k, hk⟩ := hx
      rw [Set.mem_inter_iff] at hk
      obtain ⟨hkC, hkI⟩ := hk
      rw [Set.mem_sdiff]
      refine ⟨Set.mem_iUnion.mpr ⟨k, hkC⟩, ?_⟩
      intro hFmem
      rw [Set.mem_iUnion] at hFmem
      obtain ⟨l, hl⟩ := hFmem
      exact (Set.mem_iInter.mp hkI l).2 hl
  rw [hEq]
  apply fdu_iUnion_of_disjoint
  · exact hA
  · intro k k' hkk'
    exact Disjoint.mono (Set.inter_subset_left) (Set.inter_subset_left) (hCdisj hkk')

/-- `D` 对并封闭（LaTeX 第 88 行：`E ∪ F = E ∪ (F \ E)` 的右侧为不交并）。 -/
theorem fdu_union {E F : Set (Fin n → ℝ)} (hE : IsFDU E) (hF : IsFDU F) :
    IsFDU (E ∪ F) := by
  have hEq : E ∪ F = ⋃ b : Bool, (if b then F \ E else E) := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (h | h)
      · exact ⟨false, h⟩
      · by_cases hxE : x ∈ E
        · exact ⟨false, hxE⟩
        · exact ⟨true, ⟨h, hxE⟩⟩
    · rintro ⟨b, hb⟩
      cases b
      · exact Or.inl hb
      · exact Or.inr ((Set.mem_sdiff x).mp hb).1
  rw [hEq]
  apply fdu_iUnion_of_disjoint
  · intro b
    cases b
    · exact hE
    · exact fdu_diff hF hE
  · intro b c hbc
    cases b <;> cases c
    · exact absurd rfl hbc
    · rw [Set.disjoint_left]
      intro x hx hx'
      exact ((Set.mem_sdiff x).mp hx').2 hx
    · rw [Set.disjoint_left]
      intro x hx hx'
      exact ((Set.mem_sdiff x).mp hx).2 hx'
    · exact absurd rfl hbc

/-- `D` 对补集封闭（`E^c = univ \ E`）。 -/
theorem fdu_compl {E : Set (Fin n → ℝ)} (hE : IsFDU E) : IsFDU Eᶜ := by
  have h : Eᶜ = univ \ E := by
    ext x
    simp
  rw [h]
  exact fdu_diff fdu_univ hE

/-- **Step 3**：`D` 是代数（LaTeX 第 84–88 行：「因此 `D` 是代数」）。 -/
theorem isAlgebra_fdu : IsAlgebra {E : Set (Fin n → ℝ) | IsFDU E} := by
  refine ⟨?_, ?_, ?_⟩
  · exact fdu_empty
  · intro E hE
    exact fdu_compl hE
  · intro E hE F hF
    exact fdu_union hE hF

/-- 代数对 `Fin p` 编号的有限并封闭。 -/
private theorem iUnion_fin_mem {A : Set (Set α)} (hA : IsAlgebra A) :
    ∀ (p : ℕ) (C : Fin p → Set α), (∀ k, C k ∈ A) → (⋃ k, C k) ∈ A
  | 0, C, _ => by
      simpa using hA.1
  | m + 1, C, hC => by
      have hEq : (⋃ k : Fin (m + 1), C k) = C 0 ∪ ⋃ k : Fin m, C k.succ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨k, hk⟩
          rcases Fin.eq_zero_or_eq_succ k with hk0 | ⟨j, hj⟩
          · exact Or.inl (by simpa [hk0] using hk)
          · exact Or.inr ⟨j, by simpa [hj] using hk⟩
        · rintro (h | ⟨j, hj⟩)
          · exact ⟨0, h⟩
          · exact ⟨j.succ, hj⟩
      rw [hEq]
      exact hA.2.2 _ (hC 0) _ (iUnion_fin_mem hA m (fun k => C k.succ) (fun k => hC k.succ))

/-- 代数对 `Fin p` 编号的有限并封闭。 -/
theorem IsAlgebra.iUnion_fin {A : Set (Set α)} (hA : IsAlgebra A) {p : ℕ}
    {C : Fin p → Set α} (hC : ∀ k, C k ∈ A) : (⋃ k, C k) ∈ A :=
  iUnion_fin_mem hA p C hC

/-! ## 主命题 -/

/-- LaTeX: `example:ch01-N胞腔`（`section-02.tex` 第 49–89 行）

笔记原文（第 49–62 行）：

> 设 `a ≡ (a_1,⋯,a_n)`、`b ≡ (b_1,⋯,b_n)`，其中 `a_i,b_i ∈ [-∞,∞]` 且对每个
> `i = 1,⋯,n`（`n ∈ ℕ`）有 `a_i < b_i`。考虑 `N`-胞腔
> `(a,b] := {x ≡ (x_1,⋯,x_n) | x_i ∈ [-∞,∞], a_i < x_i ≤ b_i ∀ i = 1,⋯,n}`，
> 其体积为 `vol((a,b]) := ∏_{i=1}^n (b_i - a_i) ≤ ∞`。
> `N`-胞腔族 `I_n` 是半代数，且由 `I_n` 生成的代数 `A_0(I_n)` 由 `N`-胞腔的有限不交并
> 组成，即对每个 `E ∈ A_0(I_n)`，存在两两不交的 `(a_1,b_1],⋯,(a_p,b_p]` 使得
> `E = ⋃_{k=1}^p (a_k,b_k]`。

证明按笔记分为三步（第 65–88 行）：Step 1 有限交封闭；Step 2 补集的有限不交分解；
Step 3 生成代数的刻画。

假设对应：
  - 笔记「`n ∈ ℕ`」 ↔ Lean 的显式参数 `(n : ℕ)`；
  - 笔记「`a_i,b_i ∈ [-∞,∞]`」 ↔ `a b : Fin n → EReal`；
  - 笔记「`a_i < b_i` 对每个 `i`」 ↔ `(∀ i, a i < b i)`（在 `NCell` 的存在量词内）；
  - 笔记「`x_i ∈ [-∞,∞]`」（第 52 行）与「`x ∈ ℝ^n`」（第 71 行）在笔记内部不一致；
    Lean 取 `x : Fin n → ℝ`（第 71 行的读法，也是第 80 行 `a_k = -∞ ⇒ C_k^- = ∅`
    唯一成立的读法），详见文件头的编码说明与交付报告。

结论对应：
  - 笔记「`I_n` 是半代数」 ↔ `IsSemialgebra (NCell (n := n))`；
  - 笔记「`A_0(I_n)` 由 `N`-胞腔的有限不交并组成，即对每个 `E ∈ A_0(I_n)`，存在两两
    不交的 `(a_1,b_1],⋯,(a_p,b_p]` 使 `E = ⋃_{k=1}^p (a_k,b_k]`」
    ↔ `∀ E, E ∈ generatedAlgebra NCell ↔ ∃ p, ∃ C : Fin p → Set (Fin n → ℝ),
        (∀ k, C k ∈ NCell) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧ E = ⋃ k, C k`。
    这里 `p = 0` 对应笔记中「有限不交并」的空并（即 `∅`）；笔记未显式写出 `p = 0` 的
    情形，Lean 的 `Fin 0` 并集为空集，恰好与 `∅ ∈ D` 对应。

量词顺序与常数依赖：`n` 是命题的固定参数，`a,b` 在 `NCell` 的存在量词内，
`E` 与 `p,C` 的顺序为 `∀ E, (E ∈ … ↔ ∃ p, ∃ C, …)`，与笔记「对每个 `E`，存在……」一致；
`p` 只依赖 `E`，不依赖其它量词。 -/
theorem proposition_ch01_NCell (n : ℕ) :
    IsSemialgebra (NCell (n := n)) ∧
      ∀ E : Set (Fin n → ℝ),
        E ∈ generatedAlgebra (NCell (n := n)) ↔
          ∃ p : ℕ, ∃ C : Fin p → Set (Fin n → ℝ),
            (∀ k, C k ∈ NCell) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
              E = ⋃ k, C k := by
  constructor
  · -- (1) `I_n` 是半代数：非空、对二元交封闭、每个成员的补集有有限不交分解。
    -- 非空：`∅ ∈ I_n`（LaTeX 第 73 行「把空集并入退化情形」）。
    refine ⟨⟨∅, empty_mem_NCell⟩, ?_, ?_⟩
    -- LaTeX 第 65–73 行：Step 1，`I_n` 对二元交封闭。
    · intro E hE F hF
      exact inter_mem_NCell hE hF
    -- LaTeX 第 75–82 行：Step 2，每个胞腔的补集是有限个 `C_k^±` 的不交并。
    · intro E hE
      rcases hE with hE0 | ⟨a, b, hab, hEab⟩
      · -- `E = ∅` 时补集为 `univ = (-∞,+∞]^n`，单个胞腔。
        rw [hE0, Set.compl_empty]
        refine ⟨1, fun _ => Cell (fun _ : Fin n => ⊥) (fun _ => ⊤), ?_, ?_, ?_⟩
        · intro _
          exact cell_mem_NCell fun _ => bot_lt_top
        · intro i j hij
          exact absurd (Subsingleton.elim i j) hij
        · rw [Cell_bot_top]
          ext x
          simp
      · -- `E = (a,b]` 时用 Step 2 的 `C_k^-`、`C_k^+`。
        rw [hEab]
        obtain ⟨p, F, hFmem, hFdisj, hFunion⟩ :=
          exists_fin_family (S := NCell) (G := complFamily a b)
            (fun q => complFamily_mem hab q) (complFamily_pairwise_disjoint hab)
            (compl_Cell_eq_iUnion_family a b)
        exact ⟨p, F, hFmem, hFdisj, hFunion⟩
  · -- LaTeX 第 84–88 行：Step 3，证明 `D` 是代数，再由最小性得到两个包含。
    intro E
    constructor
    · -- `A_0(I_n) ⊆ D`（LaTeX 第 88 行）：由 `D` 是代数与 `I_n ⊆ D`，用 `A_0` 的最小性。
      intro hE
      exact generatedAlgebra_minimal isAlgebra_fdu (fun C hC => fdu_cell hC) hE
    · -- `D ⊆ A_0(I_n)`（LaTeX 第 88 行）：每个胞腔属于 `A_0(I_n)`，而代数对有限并封闭。
      rintro ⟨p, C, hC, hdisj, hEeq⟩
      rw [hEeq]
      exact (generatedAlgebra_isAlgebra (NCell (n := n))).iUnion_fin
        (fun k => subset_generatedAlgebra NCell (hC k))

end LeanProject.MeasureNotes
