import MathNote.PDE.Ch05.S09h_Meas
import MathNote.PDE.Ch05.S04w_LinOp
import MathNote.PDE.Ch05.S04u_ReflTouch
import MathNote.PDE.Ch05.S04v_Asm

/-!
# 第 5 章 §9 定理 4：扩张算子 `E` 的显式射流（路线 ①）

对应 LaTeX：`contents/Chapter-05/section-09.tex`，`theorem:ch05-更好空间映射`（L327–379），
及其证明 `\textbf{Step 1}`（L344–356）、`\textbf{Step 2}`（L358–370）、`\textbf{Step 3}`（L372–376）。

`S09h_Meas.lean` 把可测性定理写成「只要给出显式弱导数族 `P`（逐阶固定公式 + `t`-可测）」
的形式，并留下缺口：`E` 的射流在库里只有逐函数存在性（代表元由 `Classical.choose` 取出），
没有与 `t` 无关的固定公式。本文件按路线 ① 逐层造这个固定公式。

## `E` 的逐层结构（`S04w_LinOp.lean:113`）

```text
E u = ∑_i  θ_i · ( 𝟙_U u  或  reflect(χ_i · (𝟙_U u ∘ Ψ_i^{-1})) ∘ Ψ_i )
```

故 `D^α(Eu)`（`|α| ≤ m+2`）由四层运算拼成：

| 层 | 公式 | 本库已有 |
|---|---|---|
| 有限和 | `∑_i D^α(P_i u)` | `ExtWkpJet.add`、`ext_memWkpOn_sum` |
| 乘光滑截断（Leibniz） | `leib θ (D^· w) α` | `extTruncJetKcf`（`S04i:53`） |
| 复合（Faà di Bruno） | `compWkpJet (D^· w) Φ α` | `extCompJetKck`（`S04k:1056`） |
| 反射（Evans 剪切和） | `extReflFamily m c (D^· w) α` | —（本文件 `extReflJet`） |

## 本文件交付

| 内容 | Lean 声明 |
|---|---|
| **反射层的显式射流**（公式 `extReflFamily`，全空间） | `extReflJet` |
| 上一行的逐点公式 | `extReflJet_apply` |
| 反射射流在开半空间上等于原射流 | `extReflJet_eqOn` |
| **零延拓层**：开集 `Ω` 上的射流（支撑条件）⟹ 更大开集上的射流 | `extWkpJet_extend` |
| **内部片的显式射流**（`θ_i·u`，`tsupport θ_i ⊆ U`） | `extPieceJetNone` |
| **全空间射流 ⟹ 整体弱导数**（喂给复合层 `extCompJetKck`） | `extWkpJet_hasWeakDerivMulti_univ` |
| 上一行的 `MemWkpOn` 形式（任意 `Ω`） | `memWkpOn_of_extWkpJet_univ` |
| **有限和层**：`E` 的射流 = 各片射流之和（有显式公式） | `extOpJet_of_pieces`、`extOpJet_of_pieces_apply` |

## 与 `S09h` 的接口

`extReflJet` 的 `jet` 字段是**与输入函数无关的固定公式**：只依赖输入射流 `G.jet` 与固定系数 `c`。
把各层拼装后得到的 `P α t` 代入 `S09h` 的
`aestronglyMeasurable_hmzDerivRep_of_family` / `extOp_memL2HmTime_of_family`
即得 `t ↦ D^α ū(t)` 的类强可测性；`hwk`、`hLp` 两条件由射流定义直接给出。

## 仍然剩下的缺口（诚实声明）

1. **边界片的复合层只有全局载体版本**。`extCompJetKck`（显式公式）要求被复合函数在
   **整个** `Φ.target` 上是 `MemWkpOn`（整体弱导数），而 `S04w` 边界片实际用的是
   局部载体 `extMemWkpOnLoc` + 受限卡 `Θ`；后者的显式射流版本
   （`ext_exists_comp_loc_le_k` 是密度序列取极限，不含固定代表元）当时尚未造出；
   其射流形式的后续实现见 `S09v_JetCLM.lean`–`S09z_OpDone.lean`。
   本文件的 `memWkpOn_of_extWkpJet_univ` 把「反射后的函数 + `Ψ`」这一支接上了
   （反射射流在全空间，故整体弱导数可用），**但「`u ∘ Θ`」这一支仍只有局部载体**。
2. **输入射流在 `t` 上的可测性**：`P α t` 依赖 `u(t)` 的射流 `J t`（各阶弱导数代表）。
   要把 `hmeas` 化到 `u` 自己的可测性假设（`HmDerivLpTime.hmzDerivRep` 的类强可测性），
   还需要「强可测的 `L²` 类值函数有联合可测的代表元」这一测量论选择引理 —— 本库没有。
-/

set_option maxHeartbeats 2000000

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace ch05s09

open otherSpaces

/-! ## 1. 反射层：显式射流 -/

/-- 开半空间 `H⁰ = {0 < x_last}`（`S04u`／`S04v` 的记号）。 -/
abbrev extHpos (n : ℕ) [NeZero n] : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 < x (lastCoord (n := n))}

/-- **反射层的显式射流**（路线 ① 的第 4 层，对应 Evans §5.4 的高阶反射）。

输入是 `w` 在开半空间 `H⁰` 上的射流 `G`（阶数 `m+1`），且各阶支撑含于 `H⁰`
（于是每阶可看作全空间上在 `H⁰` 外为零的函数，故整体局部可积）。
输出是 `w̄ = reflectHalfSpace m c w` 在整个 `ℝⁿ` 上的射流，`α` 阶分量是**固定公式**

```text
extReflFamily m c G.jet α  =  if 0 ≤ x_t then G.jet α x
                              else ∑_j c_j (-((j+1)⁻¹))^{α_t} · G.jet α (剪切 (j+1)⁻¹ x)
```

其中 `α_t = α.count (lastCoord n)` 是 `α` 中法向出现的次数，`c` 由 Vandermonde 矩条件
`hmatch` 给出（`S04u.ext_exists_reflectCoeff_neg`）。这是
`ext_reflect_halfspaceOn_loc_k_fixed`（只给存在性）的**公式版**：弱导数代表被固定下来，
不再经 `Classical.choose`。 -/
noncomputable def extReflJet [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {m : ℕ}
    {c : Fin (m + 1) → ℝ}
    (hmatch : ∀ l : ℕ, l ≤ m → ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (G : ExtWkpJet p (m + 1) (extHpos n) w)
    (hsupp : ∀ is : MultiIndex n, is.length ≤ m + 1 →
      Function.support (G.jet is) ⊆ extHpos n) :
    ExtWkpJet p (m + 1) Set.univ (reflectHalfSpace m c w) where
  jet is := extReflFamily m c G.jet is
  nil := ext_extReflFamily_nil m c G.nil
  memLp is his := by
    rw [Measure.restrict_univ]
    exact ext_memLp_reflFamily (m := m) (c := c) (is := is) (by
      rw [ext_restrict_le_lt]
      exact G.memLp is his)
  step is i his := by
    classical
    have hlen : is.length ≤ m := by
      simp only [List.length_cons] at his
      omega
    -- 各阶支撑含于 `H⁰` ⟹ 每阶整体 `Lᵖ` ⟹ 整体局部可积
    have hmemLpGlobal : ∀ {is' : MultiIndex n}, is'.length ≤ m + 1 →
        MemLp (G.jet is') p volume := by
      intro is' his'
      have hHmeas : MeasurableSet (extHpos n) :=
        measurableSet_lt measurable_const (by fun_prop)
      have hind : (extHpos n).indicator (G.jet is') = G.jet is' := by
        funext x
        by_cases hx : x ∈ extHpos n
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          have hx' : ¬ x ∈ Function.support (G.jet is') := fun h => hx (hsupp is' his' h)
          exact (Function.notMem_support.mp hx').symm
      rw [← hind]
      exact (memLp_indicator_iff_restrict hHmeas.nullMeasurableSet).mpr (G.memLp is' his')
    have hLI : LocallyIntegrable (G.jet is) volume :=
      (hmemLpGlobal (Nat.le_of_succ_le his)).locallyIntegrable hp1
    have hLI' : LocallyIntegrable (G.jet (i :: is)) volume :=
      (hmemLpGlobal his).locallyIntegrable hp1
    exact extHasWeakDerivOn.of_hasWeakDeriv
      (ext_hasWeakDeriv_reflFamily_loc (p := p) (m := m) (c := c) (is := is) (i := i)
        hp1 hmatch hlen hLI hLI' (G.memLp is (Nat.le_of_succ_le his)) (G.memLp (i :: is) his)
        (G.step is i his))

/-- **`extReflJet` 的逐点公式**：`α` 阶分量就是 Evans 反射公式 `extReflFamily`。 -/
theorem extReflJet_apply [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {m : ℕ}
    {c : Fin (m + 1) → ℝ}
    (hmatch : ∀ l : ℕ, l ≤ m → ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (G : ExtWkpJet p (m + 1) (extHpos n) w)
    (hsupp : ∀ is : MultiIndex n, is.length ≤ m + 1 →
      Function.support (G.jet is) ⊆ extHpos n)
    (is : MultiIndex n) :
    (extReflJet hp1 hmatch G hsupp).jet is = extReflFamily m c G.jet is := rfl

/-- **反射射流在开半空间上等于原射流**：`0 < x_t` 时逐阶取 `G` 的分量。 -/
theorem extReflJet_eqOn [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {m : ℕ}
    {c : Fin (m + 1) → ℝ}
    (hmatch : ∀ l : ℕ, l ≤ m → ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (G : ExtWkpJet p (m + 1) (extHpos n) w)
    (hsupp : ∀ is : MultiIndex n, is.length ≤ m + 1 →
      Function.support (G.jet is) ⊆ extHpos n)
    {is : MultiIndex n} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ extHpos n) :
    (extReflJet hp1 hmatch G hsupp).jet is x = G.jet is x := by
  rw [extReflJet_apply]
  simp only [extReflFamily]
  split_ifs with h
  · rfl
  · exact absurd (le_of_lt (show (0 : ℝ) < x (lastCoord (n := n)) from hx)) h

/-! ## 2. 零延拓层：开集上的射流 ⟹ 更大开集上的射流 -/

/-- **零延拓层**（路线 ① 的「载体提升」，`S04v` `exists_halfSpace_jet` 的公式版）。

设 `Ω ⊆ H` 都是开集，`w` 在 `Ω` 上有射流 `J`，`w` 的支撑含于 `H`，
且 `tsupport w ∩ H ⊆ Ω`（允许支撑触及 `∂Ω`：此时 `Ω` 上的弱导数恒等式只在 `Ω` 内成立）。
则 `w` 在 `H` 上有射流，`α` 阶分量取**固定公式**

```text
if α = [] then w else (tsupport w ∩ H).indicator (J.jet α)
```

即「`[]` 阶保留 `w`（射流的 `nil` 要求逐点相等），其余阶沿用 `Ω` 上的公式、在 `Ω` 外截断为零」。
与 `S04v` 原引理的差别：那里 `Ω` 上的射流是 `extWkpJetOf`（`Classical.choose`），
这里的射流是**输入的 `J`**，故输出公式对 `J` 显式。 -/
noncomputable def extWkpJet_extend [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {H Ω : Set (EuclideanSpace ℝ (Fin n))} (hH : IsOpen H) (hΩ : IsOpen Ω) (hΩH : Ω ⊆ H)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k Ω w)
    (hsuppH : Function.support w ⊆ H) (hsub : tsupport w ∩ H ⊆ Ω) :
    ExtWkpJet p k H w := by
  classical
  set S : Set (EuclideanSpace ℝ (Fin n)) := tsupport w ∩ H with hSdef
  set G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun is => if is = [] then w else S.indicator (J.jet is) with hGdef
  have hSmeas : MeasurableSet S := (isClosed_tsupport w).measurableSet.inter hH.measurableSet
  have hSΩ : S ⊆ Ω := hsub
  have hsuppΩ : Function.support w ⊆ Ω := fun x hx => hsub ⟨subset_tsupport w hx, hsuppH hx⟩
  have hzero : ∀ (is : MultiIndex n), is.length ≤ k →
      J.jet is =ᵐ[volume.restrict (Ω \ tsupport w)] 0 :=
    fun is his => J.ae_eq_zero_sdiff_tsupport hp1 hΩ is his
  have hGnil : G [] = w := by
    rw [hGdef]
    simp
  have hGis : ∀ (is : MultiIndex n), is ≠ [] → G is = S.indicator (J.jet is) := by
    intro is hnil
    rw [hGdef]
    simp [hnil]
  -- ── `G` 各阶的支撑含于 `Ω` ──
  have hGsup : ∀ is : MultiIndex n, Function.support (G is) ⊆ Ω := by
    intro is
    by_cases hnil : is = []
    · subst hnil
      rw [hGnil]
      exact hsuppΩ
    · rw [hGis is hnil]
      intro x hx
      have hxS : x ∈ S := by
        by_contra hxS
        exact hx (Set.indicator_of_notMem hxS (J.jet is))
      exact hSΩ hxS
  -- ── `G` 各阶在 `H` 上 `Lᵖ` ──
  have hGmemLp : ∀ (is : MultiIndex n), is.length ≤ k →
      MemLp (G is) p (volume.restrict H) := by
    intro is his
    by_cases hnil : is = []
    · subst hnil
      rw [hGnil]
      have hΩmem : MemLp w p (volume.restrict Ω) := by
        rw [← J.nil]
        exact J.memLp [] his
      have hind : Ω.indicator w = w := by
        funext x
        by_cases hx : x ∈ Ω
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          have hx' : ¬ x ∈ Function.support w := fun h => hx (hsuppΩ h)
          exact (Function.notMem_support.mp hx').symm
      have hvol : MemLp w p volume := by
        rw [← hind]
        exact (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hΩmem
      exact hvol.mono_measure Measure.restrict_le_self
    · rw [hGis is hnil]
      have hvol : MemLp (S.indicator (J.jet is)) p volume := by
        rw [memLp_indicator_iff_restrict hSmeas.nullMeasurableSet]
        exact (J.memLp is his).mono_measure (Measure.restrict_mono hSΩ le_rfl)
      exact hvol.mono_measure Measure.restrict_le_self
  -- ── `G` 各阶与输入射流在 `Ω` 上 a.e. 相等 ──
  have hGae : ∀ (is : MultiIndex n), is.length ≤ k →
      G is =ᵐ[volume.restrict Ω] J.jet is := by
    intro is his
    by_cases hnil : is = []
    · subst hnil
      rw [hGnil, J.nil]
    · rw [hGis is hnil]
      have hzall : ∀ᵐ x ∂volume, x ∈ Ω \ tsupport w → J.jet is x = 0 :=
        (ae_restrict_iff'
          (hΩ.measurableSet.diff (isClosed_tsupport w).measurableSet)).mp (hzero is his)
      filter_upwards [ae_restrict_of_ae hzall, ae_restrict_mem hΩ.measurableSet]
        with x hx hxΩ
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS]
      · rw [Set.indicator_of_notMem hxS]
        refine (hx ⟨hxΩ, fun hxt => hxS ?_⟩).symm
        rw [hSdef]
        exact ⟨hxt, hΩH hxΩ⟩
  -- ── `G` 各阶在 `H \ tsupport w` 上为零 ──
  have hGzero : ∀ (is : MultiIndex n) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ H \ tsupport w → G is x = 0 := by
    intro is x hx
    by_cases hnil : is = []
    · subst hnil
      rw [hGnil]
      exact image_eq_zero_of_notMem_tsupport hx.2
    · rw [hGis is hnil]
      refine Set.indicator_of_notMem ?_ _
      intro hxS
      have hx1 : x ∈ tsupport w := by
        have h := hxS
        rw [hSdef] at h
        exact h.1
      exact hx.2 hx1
  -- ── 逐方向的弱导数恒等式（`Ω` 上的恒等式 + 零段，用局部化拼接） ──
  have hstep : ∀ (is : MultiIndex n) (i : Fin n), (i :: is).length ≤ k →
      extHasWeakDerivOn (G is) (G (i :: is)) H i := by
    intro is i his
    have hlen : is.length ≤ k := by
      simp only [List.length_cons] at his
      omega
    have hΩid : extHasWeakDerivOn (G is) (G (i :: is)) Ω i :=
      extHasWeakDerivOn.congr_restrict (hGae is hlen).symm (hGae (i :: is) his).symm
        (J.step is i his)
    set U : Bool → Set (EuclideanSpace ℝ (Fin n)) :=
      fun b => if b then H \ tsupport w else Ω with hUdef
    have hUo : ∀ b : Bool, IsOpen (U b) := by
      intro b
      cases b
      · simpa [hUdef] using hΩ
      · simpa [hUdef] using hH.sdiff (isClosed_tsupport w)
    have hUnion : (⋃ b : Bool, U b) = H := by
      ext x
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨b, hb⟩
        cases b
        · exact hΩH (by simpa [hUdef] using hb)
        · exact (by simpa [hUdef] using hb : x ∈ H \ tsupport w).1
      · intro hx
        by_cases hxt : x ∈ tsupport w
        · exact ⟨false, by simpa [hUdef] using hsub ⟨hxt, hx⟩⟩
        · exact ⟨true, by simpa [hUdef] using (show x ∈ H \ tsupport w from ⟨hx, hxt⟩)⟩
    have hLIu : LocallyIntegrableOn (G is) (⋃ b : Bool, U b) volume := by
      rw [hUnion]
      exact ext_locallyIntegrableOn_of_memLp_restrict hp1 (hGmemLp is hlen)
    have hLIg : LocallyIntegrableOn (G (i :: is)) (⋃ b : Bool, U b) volume := by
      rw [hUnion]
      exact ext_locallyIntegrableOn_of_memLp_restrict hp1 (hGmemLp (i :: is) his)
    have hkey : extHasWeakDerivOn (G is) (G (i :: is)) (⋃ b : Bool, U b) i := by
      refine extHasWeakDerivOn_iUnion hUo hLIu hLIg (fun b => ?_)
      cases b
      · simpa [hUdef] using hΩid
      · simpa [hUdef] using extHasWeakDerivOn.of_eq_zero_on
          (hH.sdiff (isClosed_tsupport w)) (hGzero is) (hGzero (i :: is))
    simpa [hUnion] using hkey
  exact { jet := G, nil := hGnil, memLp := hGmemLp, step := hstep }

/-! ## 3. 内部片的显式射流（`θ_i · u`） -/

/-- **内部片的显式射流**：`j i = none` 时 `D.piece i u = θ_i · u`，且 `tsupport θ_i ⊆ U`。

`θ_i·u` 在 `U` 上的射流由截断层给出（`extTruncJetKcf`，公式 `leib θ_i (D^· u) α`），
再由零延拓层（`extWkpJet_extend`，`Ω = U`、`H = univ`）搬到全空间。
两层都是**固定公式**：输出只依赖输入射流 `J` 与固定数据 `D`。 -/
noncomputable def extPieceJetNone [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (hji : D.j i = none) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u) :
    ExtWkpJet (2 : ℝ≥0∞) k Set.univ (D.piece i u) := by
  classical
  have hp1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hθU : tsupport (D.θ i) ⊆ D.U := by simpa [hji] using D.θs i
  have hpiece : D.piece i u = fun x => D.θ i x * u x := by
    funext x
    simp only [ExtOpData.piece, hji]
  have hsupp : Function.support (fun x => D.θ i x * u x) ⊆ Function.support (D.θ i) := by
    intro x hx h0
    exact hx (by simp [h0])
  have htsupp : tsupport (fun x => D.θ i x * u x) ⊆ D.U :=
    (closure_mono hsupp).trans hθU
  have hsub : tsupport (fun x => D.θ i x * u x) ∩ Set.univ ⊆ D.U := by
    simpa using htsupp
  have hsuppH : Function.support (fun x => D.θ i x * u x) ⊆
      (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
    Set.subset_univ _
  have hmain : ExtWkpJet (2 : ℝ≥0∞) k Set.univ (fun x => D.θ i x * u x) :=
    extWkpJet_extend hp1 isOpen_univ D.Uopen (Set.subset_univ _)
      (extTruncJetKcf hp1 J (D.θcd i) (D.θc i)) hsuppH hsub
  exact hpiece.symm ▸ hmain

/-! ## 4. 全空间射流 ⟹ 整体弱导数（喂给复合层 `extCompJetKck`） -/

/-- **全空间射流给出整体弱导数**：`J` 在 `univ` 上时，`J.jet is` 就是 `u` 的 `is` 阶
**整体**弱导数（`HasWeakDerivMulti`，而非 `extHasWeakDerivOn` 的开集局部形式）。

`extCompJetKck`（显式复合公式）要求的正是整体形式 `MemWkpOn p k Φ.target u`，
故这条把反射层的输出接到复合层上。 -/
theorem extWkpJet_hasWeakDerivMulti_univ {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k Set.univ u) :
    ∀ (is : MultiIndex n), is.length ≤ k → HasWeakDerivMulti u is (J.jet is) := by
  intro is
  induction is with
  | nil =>
      intro _
      rw [J.nil]
      exact hasWeakDerivMulti_nil u
  | cons i is ih =>
      intro his
      have hlen : is.length ≤ k := by
        simp only [List.length_cons] at his
        omega
      have hmemLp : ∀ {is' : MultiIndex n}, is'.length ≤ k → MemLp (J.jet is') p volume := by
        intro is' his'
        have h := J.memLp is' his'
        rwa [Measure.restrict_univ] at h
      refine ⟨J.jet is, ih hlen, ?_⟩
      exact ⟨(hmemLp hlen).locallyIntegrable hp1, (hmemLp his).locallyIntegrable hp1,
        fun φ hφ hc => J.step is i his φ hφ hc (Set.subset_univ _)⟩

/-- **全空间射流给出任意 `Ω` 上的 `MemWkpOn`**：`u` 的整体弱导数由 `J.jet` 给出，
`Lᵖ(Ω)` 归属由 `volume.restrict Ω ≤ volume` 从 `Lᵖ(ℝⁿ)` 推出。 -/
theorem memWkpOn_of_extWkpJet_univ {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k Set.univ u)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : MemWkpOn p k Ω u := by
  intro is his
  have hmemLp : MemLp (J.jet is) p volume := by
    have h := J.memLp is his
    rwa [Measure.restrict_univ] at h
  exact ⟨J.jet is, extWkpJet_hasWeakDerivMulti_univ hp1 J is his,
    hmemLp.mono_measure Measure.restrict_le_self⟩


/-! ## 5. 有限和层：`E` 的射流 = 各片射流之和 -/

/-- **有限和层**（路线 (1) 的最外层，对应 `E u = sum_i theta_i * (...)`）。

若每一片 `D.piece i u` 都有显式射流 `P i`，则 `E u = sum_i D.piece i u` 有显式射流，
`alpha` 阶分量就是各片 `alpha` 阶分量的（逐点）有限和。这把 `E` 的射流问题化成
**逐片**的射流问题；逐点和的弱导数由 `extHasWeakDerivOn.add` 经 `Finset` 归纳给出。 -/
noncomputable def extOpJet_of_pieces [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (P : ∀ i : Fin D.N, ExtWkpJet (2 : ℝ≥0∞) k Set.univ (D.piece i u)) :
    ExtWkpJet (2 : ℝ≥0∞) k Set.univ (D.op u) where
  jet α := fun x => ∑ i : Fin D.N, (P i).jet α x
  nil := by
    funext x
    show (∑ i : Fin D.N, (P i).jet [] x) = ∑ i : Fin D.N, D.piece i u x
    exact Finset.sum_congr rfl (fun i _ => congrFun (P i).nil x)
  memLp α hα := by
    have h := memLp_finset_sum (s := Finset.univ)
      (f := fun i : Fin D.N => (P i).jet α) (fun i _ => (P i).memLp α hα)
    simpa using h
  step is i his := by
    classical
    have hp1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
    have hlen : is.length ≤ k := Nat.le_of_succ_le his
    have key : ∀ s : Finset (Fin D.N),
        extHasWeakDerivOn (fun x => ∑ j ∈ s, (P j).jet is x)
          (fun x => ∑ j ∈ s, (P j).jet (i :: is) x) Set.univ i := by
      intro s
      induction s using Finset.induction with
      | empty =>
          have h0 : (fun x => ∑ j ∈ (∅ : Finset (Fin D.N)), (P j).jet is x) = 0 := by
            funext x
            simp
          have h0' : (fun x => ∑ j ∈ (∅ : Finset (Fin D.N)), (P j).jet (i :: is) x) = 0 := by
            funext x
            simp
          rw [h0, h0']
          exact extHasWeakDerivOn.of_eq_zero_on isOpen_univ (fun x _ => rfl) (fun x _ => rfl)
      | insert a s ha ih =>
          have e1 : (fun x => ∑ j ∈ insert a s, (P j).jet is x)
              = ((P a).jet is + fun x => ∑ j ∈ s, (P j).jet is x) := by
            funext x
            simp [Finset.sum_insert ha, Pi.add_apply]
          have e2 : (fun x => ∑ j ∈ insert a s, (P j).jet (i :: is) x)
              = ((P a).jet (i :: is) + fun x => ∑ j ∈ s, (P j).jet (i :: is) x) := by
            funext x
            simp [Finset.sum_insert ha, Pi.add_apply]
          rw [e1, e2]
          refine extHasWeakDerivOn.add ?_ ?_ ?_ ?_ ((P a).step is i his) ih
          · exact ext_locallyIntegrableOn_of_memLp_restrict hp1 ((P a).memLp is hlen)
          · exact ext_locallyIntegrableOn_of_memLp_restrict hp1
              (memLp_finset_sum s (fun j _ => (P j).memLp is hlen))
          · exact ext_locallyIntegrableOn_of_memLp_restrict hp1 ((P a).memLp (i :: is) his)
          · exact ext_locallyIntegrableOn_of_memLp_restrict hp1
              (memLp_finset_sum s (fun j _ => (P j).memLp (i :: is) his))
    exact key Finset.univ

/-- `extOpJet_of_pieces` 的逐点公式：`alpha` 阶分量是各片射流 `alpha` 阶分量的和。 -/
theorem extOpJet_of_pieces_apply [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (P : ∀ i : Fin D.N, ExtWkpJet (2 : ℝ≥0∞) k Set.univ (D.piece i u))
    (α : MultiIndex n) (x : EuclideanSpace ℝ (Fin n)) :
    (extOpJet_of_pieces D P).jet α x = ∑ i : Fin D.N, (P i).jet α x := rfl

end ch05s09

end LeanProject.PDE
