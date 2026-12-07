import MathNote.PDE.Ch05.S04u_ReflTouch

/-!
# 第 5 章 §4 载体提升、触及界面的边界片与主定理（`S04v`）

对应 LaTeX：`contents/Chapter-05/section-04.tex`

* `lemma:ch05-高阶反射`：L1942–2143；
* `theorem:ch05-扩张定理` 的 `\textbf{Step 2}`：L2551–2626
  （`eq:ch05-统一-反射`、`eq:ch05-统一-反射估计`）；
* `theorem:ch05-扩张定理` 的 `\textbf{Step 3}`–`\textbf{Step 4}`：L2627–2757。

## 本文件补的内容

* **§1 载体提升**：`w ∈ W^{k,p}(Ω)`（`Ω ⊆ H⁰` 开）且 `tsupport w ∩ H⁰ ⊆ Ω` 时，
  把 `w` 提升为**开半空间** `H⁰` 上的局部载体，且半范数不增。
  关键是「射流在支撑外 a.e. 为零」（局部变分法基本引理）与紧支撑截断。
* **§2 边界片（支撑触及界面）**：用 `S04u` 的局部载体反射 + §1 的载体提升，
  得到边界片的定量估计 `R ∈ W^{k,p}(ℝⁿ)`、`R = w` 于整个 `H⁰`、
  `‖R‖ ≤ C‖w‖_{W^{k,p}(Ω)}`。这里**不要求** `tsupport w` 离开界面；
  反射系数显式给出，使常数与输入无关。
* **§3 组装**：`theorem:ch05-扩张定理` 的定量形式 `extension_exists_norm_gen`
  （边界片 `ext_exists_boundary_piece_k_touch` + 内部片 + 逐片求和）。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| 两侧为零处的弱导数恒等式 | `extHasWeakDerivOn.of_eq_zero_on` |
| **射流在支撑外 a.e. 为零** | `ExtWkpJet.ae_eq_zero_sdiff_tsupport` |
| **载体提升（`Ω` → 开半空间 `H`，射流版）** | `extMemWkpOnLoc.exists_halfSpace_jet` |
| 载体提升（半范数形式） | `extMemWkpOnLoc.exists_halfSpace_carrier` |
| 固定系数的高阶反射 | `ext_reflect_halfspaceOn_loc_k_fixed` |
| **边界片（支撑触及界面，固定系数）** | `ext_exists_reflCoeff_local_piece_k_touch` |
| **边界片（拉平坐标，定量）** | `ext_exists_boundary_piece_k_touch` |
| **扩张定理（一般 `k`，定量）** | `extension_exists_norm_gen` |
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 载体提升：`Ω` 上的局部载体 ⟹ 开半空间 `H` 上的局部载体 -/

/-- **两侧都在开集上为零时的弱导数恒等式**：`u`、`g` 在开集 `O` 上逐点为零时，
`g` 是 `u` 沿任意方向在 `O` 上的局部弱导数（两侧积分都为零）。 -/
theorem extHasWeakDerivOn.of_eq_zero_on {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hu : ∀ x ∈ O, u x = 0) (hg : ∀ x ∈ O, g x = 0) :
    extHasWeakDerivOn u g O i := by
  intro φ hφ hc hsub
  have hD : Function.support (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) ⊆ O :=
    (subset_tsupport _).trans
      ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hsub)
  have hsuppφ : Function.support φ ⊆ O := (subset_tsupport φ).trans hsub
  have h1 : ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards with x
    by_cases hxO : x ∈ O
    · simp [hu x hxO]
    · have hx' : ¬ (x ∈ Function.support
          (fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1))) := fun h => hxO (hD h)
      simp only [Function.mem_support, ne_eq, not_not] at hx'
      simp [hx']
  have h2 : ∫ x, g x * φ x = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards with x
    by_cases hxO : x ∈ O
    · simp [hg x hxO]
    · have hx' : ¬ (x ∈ Function.support φ) := fun h => hxO (hsuppφ h)
      simp only [Function.mem_support, ne_eq, not_not] at hx'
      simp [hx']
  rw [h1, h2, neg_zero]

/-- **射流在函数支撑外 a.e. 为零**：`J` 是 `u` 在开集 `Ω` 上的 `W^{k,p}` 射流、
`tsupport u ⊆ Ω` 时，`J` 的每一阶都在 `Ω \ tsupport u` 上 a.e. 为零。

证明：对 `|α|` 归纳。`α = []` 时 `J.jet [] = u` 在 `Ω \ tsupport u` 上**逐点**为零；
一步把弱导数恒等式限制到开集 `Ω \ tsupport u`，再用局部变分法基本引理
（`extHasWeakDerivOn.ae_eq_zero_of_ae_eq_zero`）。 -/
theorem ExtWkpJet.ae_eq_zero_sdiff_tsupport {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k Ω u) :
    ∀ (is : MultiIndex n), is.length ≤ k →
      J.jet is =ᵐ[volume.restrict (Ω \ tsupport u)] 0 := by
  intro is
  induction is with
  | nil =>
      intro _
      have hmeas : MeasurableSet (Ω \ tsupport u) :=
        hΩ.measurableSet.diff (isClosed_tsupport u).measurableSet
      filter_upwards [ae_restrict_mem hmeas] with x hx
      rw [J.nil]
      exact image_eq_zero_of_notMem_tsupport hx.2
  | cons i is ih =>
      intro his
      have hlen : is.length ≤ k := by
        simp only [List.length_cons] at his
        omega
      have hmono : extHasWeakDerivOn (J.jet is) (J.jet (i :: is)) (Ω \ tsupport u) i :=
        extHasWeakDerivOn.mono Set.sdiff_subset (J.step is i his)
      exact extHasWeakDerivOn.ae_eq_zero_of_ae_eq_zero (hΩ.sdiff (isClosed_tsupport u))
        (ih hlen) ((J.locallyIntegrableOn hp1 his).mono_set Set.sdiff_subset) hmono

/-- **载体提升（`Ω` 上的局部载体 ⟹ 开半空间 `H` 上的局部载体）**。

设 `H`、`Ω` 开、`Ω ⊆ H`、`w` 是 `Ω` 上的 `W^{k,p}` 局部载体、紧支撑，
`tsupport w ∩ H ⊆ Ω`、且 `w` 在 `H` 外为零（`Function.support w ⊆ H`）。
则 `w` 是 `H` 上的 `W^{k,p}` 局部载体，且**半范数不增**：
`‖w‖_{W^{k,p}(H)} = ‖w‖_{W^{k,p}(Ω)}`。

这里 `tsupport w ∩ H ⊆ Ω`（而非 `tsupport w ⊆ Ω`）正是「支撑触及界面」的形状：
`w` 作为半空间边界片的函数，在界面另一侧的取值无意义，故界面的跳跃不影响
`H` 上的局部载体。做法是：把射流在 `H \ tsupport w` 上**截断为零**，
用 `extHasWeakDerivOn_iUnion` 把 `Ω` 上的弱导数恒等式与「两侧都为零」的部分拼起来。 -/
theorem extMemWkpOnLoc.exists_halfSpace_jet [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {H Ω : Set (EuclideanSpace ℝ (Fin n))} (hH : IsOpen H) (hΩ : IsOpen Ω) (hΩH : Ω ⊆ H)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : extMemWkpOnLoc p k Ω w)
    (hc : HasCompactSupport w) (hsuppH : Function.support w ⊆ H)
    (hsub : tsupport w ∩ H ⊆ Ω) :
    ∃ G : ExtWkpJet p k H w,
      (∀ is : MultiIndex n, Function.support (G.jet is) ⊆ Ω) ∧
      wkpENormLoc p k H w G.extMemWkpOnLoc ≤ wkpENormLoc p k Ω w hw := by
  classical
  set J : ExtWkpJet p k Ω w := extWkpJetOf hw with hJdef
  set S : Set (EuclideanSpace ℝ (Fin n)) := tsupport w ∩ H with hSdef
  have hSmeas : MeasurableSet S := (isClosed_tsupport w).measurableSet.inter hH.measurableSet
  have hSΩ : S ⊆ Ω := hsub
  have hsuppΩ : Function.support w ⊆ Ω := fun x hx => hsub ⟨subset_tsupport w hx, hsuppH hx⟩
  -- ── 射流在 `Ω \ tsupport w` 上 a.e. 为零 ──
  have hzero : ∀ (is : MultiIndex n), is.length ≤ k →
      J.jet is =ᵐ[volume.restrict (Ω \ tsupport w)] 0 :=
    fun is his => J.ae_eq_zero_sdiff_tsupport hp1 hΩ is his
  -- ── 截断射流族：`[]` 阶保留 `w`（射流的 `nil` 要求逐点相等），其余阶截断到 `S` ──
  set G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun is => if is = [] then w else S.indicator (J.jet is) with hGdef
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
          have hx' : ¬ (x ∈ Function.support w) := fun h => hx (hsuppΩ h)
          simp only [Function.mem_support, ne_eq, not_not] at hx'
          simp [hx']
      have hvol : MemLp w p volume := by
        rw [← hind]
        exact (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hΩmem
      exact hvol.mono_measure Measure.restrict_le_self
    · rw [hGis is hnil]
      have hvol : MemLp (S.indicator (J.jet is)) p volume := by
        rw [memLp_indicator_iff_restrict hSmeas.nullMeasurableSet]
        exact (J.memLp is his).mono_measure (Measure.restrict_mono hSΩ le_rfl)
      exact hvol.mono_measure Measure.restrict_le_self
  -- ── `G` 各阶与射流在 `Ω` 上 a.e. 相等 ──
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
  -- ── 组装射流并比较半范数 ──
  let hJet : ExtWkpJet p k H w :=
    { jet := G
      nil := hGnil
      memLp := hGmemLp
      step := hstep }
  refine ⟨hJet, hGsup, ?_⟩
  have hnorm : wkpENormLoc p k H w hJet.extMemWkpOnLoc = wkpENormLoc p k Ω w hw := by
    rw [wkpENormLoc_eq_jet hH hp1 _ hJet, wkpENormLoc_eq_jet hΩ hp1 hw J]
    refine Finset.sum_congr rfl (fun is hmem => ?_)
    have his : is.length ≤ k := mem_listsUpTo.mp hmem
    have hjetval : hJet.jet = G := rfl
    rw [hjetval]
    calc eLpNorm (G is) p (volume.restrict H)
        = eLpNorm (G is) p (volume.restrict (H ∩ Ω)) :=
          ext_eLpNorm_restrict_eq_of_support_subset hH.measurableSet hΩ.measurableSet p
            (hGsup is)
      _ = eLpNorm (G is) p (volume.restrict Ω) := by
          rw [Set.inter_eq_self_of_subset_right hΩH]
      _ = eLpNorm (J.jet is) p (volume.restrict Ω) := eLpNorm_congr_ae (hGae is his)
  rw [hnorm]

/-- **载体提升（半范数形式）**：§1 主引理的存在性包装。 -/
theorem extMemWkpOnLoc.exists_halfSpace_carrier [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {H Ω : Set (EuclideanSpace ℝ (Fin n))} (hH : IsOpen H) (hΩ : IsOpen Ω) (hΩH : Ω ⊆ H)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : extMemWkpOnLoc p k Ω w)
    (hc : HasCompactSupport w) (hsuppH : Function.support w ⊆ H)
    (hsub : tsupport w ∩ H ⊆ Ω) :
    ∃ hHw : extMemWkpOnLoc p k H w,
      wkpENormLoc p k H w hHw ≤ wkpENormLoc p k Ω w hw := by
  obtain ⟨G, -, hle⟩ :=
    extMemWkpOnLoc.exists_halfSpace_jet hp1 hH hΩ hΩH hw hc hsuppH hsub
  exact ⟨G.extMemWkpOnLoc, hle⟩

/-! ### 1.5 固定反射系数的高阶反射 -/

set_option maxHeartbeats 4000000 in
/-- **固定反射系数的高阶反射（局部载体，支撑可触及界面）**：把
`S04u` 的 `ext_exists_reflect_halfspaceOn_loc_k` 的系数 `c` 提为参数，
使常数 `1 + ∑_j |c_j|(j+1)^{1/p}` **与输入无关**（§2、§3 需要常数的这种一致性）。 -/
theorem ext_reflect_halfspaceOn_loc_k_fixed [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {m : ℕ}
    {c : Fin (m + 1) → ℝ}
    (hmatch : ∀ l : ℕ, l ≤ m → ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1)
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgLI : ∀ is : MultiIndex n, is.length ≤ m + 1 → LocallyIntegrable (g is) volume)
    (hgLp : ∀ is : MultiIndex n, is.length ≤ m + 1 →
      MemLp (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
        | 0 < x (lastCoord (n := n))}))
    (hstep : ∀ (is : MultiIndex n) (i : Fin n), (i :: is).length ≤ m + 1 →
      extHasWeakDerivOn (g is) (g (i :: is))
        {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} i) :
    ∃ hū : MemWkpOn p (m + 1) Set.univ (reflectHalfSpace m c (g [])),
      Set.EqOn (reflectHalfSpace m c (g [])) (g [])
          {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} ∧
        wkpENorm p (m + 1) Set.univ (reflectHalfSpace m c (g [])) hū
          ≤ ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |c j| *
              ((j : ℝ) + 1) ^ (1 / p.toReal)) *
            ∑ is ∈ (listsUpTo (n := n) (m + 1)).attach,
              eLpNorm (g is.1) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
                | 0 < x (lastCoord (n := n))}) := by
  classical
  set G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := extReflFamily m c g with hGdef
  have hG0 : G [] = reflectHalfSpace m c (g []) := ext_extReflFamily_nil m c rfl
  have hstepG : ∀ (is : MultiIndex n) (i : Fin n), is.length ≤ m →
      HasWeakDeriv (G is) (G (i :: is)) i := by
    intro is i hlen
    exact ext_hasWeakDeriv_reflFamily_loc (m := m) (c := c) hp1 hmatch hlen
      (hgLI is (by omega)) (hgLI (i :: is) (by simp only [List.length_cons]; omega))
      (hgLp is (by omega))
      (hgLp (i :: is) (by simp only [List.length_cons]; omega))
      (hstep is i (by simp only [List.length_cons]; omega))
  have hLp : ∀ is : MultiIndex n, is.length ≤ m + 1 → MemLp (G is) p volume := by
    intro is hlen
    refine ext_memLp_reflFamily (m := m) (c := c) ?_
    rw [ext_restrict_le_lt]
    exact hgLp is hlen
  have hū : MemWkpOn p (m + 1) Set.univ (reflectHalfSpace m c (g [])) :=
    memWkpOn_of_hasWeakDeriv hG0 hstepG hLp
  refine ⟨hū, ?_, ?_⟩
  · intro x hx
    exact if_pos hx.le
  · have hmulti : ∀ is : MultiIndex n, is.length ≤ m + 1 →
        HasWeakDerivMulti (reflectHalfSpace m c (g [])) is (G is) := by
      intro is
      induction is with
      | nil => intro _; exact hG0
      | cons i is ih =>
          intro his
          have hlen : is.length ≤ m := by simp only [List.length_cons] at his; omega
          have hlen' : is.length ≤ m + 1 := by omega
          exact ⟨G is, ih hlen', hstepG is i hlen⟩
    have hL : wkpENorm p (m + 1) Set.univ (reflectHalfSpace m c (g [])) hū
        = extJetENorm p (m + 1) Set.univ G :=
      extJetENorm_eq_wkpENorm hmulti hū
    have hR : extJetENorm p (m + 1) {x : EuclideanSpace ℝ (Fin n)
          | 0 ≤ x (lastCoord (n := n))} g
        = ∑ is ∈ (listsUpTo (n := n) (m + 1)).attach,
            eLpNorm (g is.1) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
              | 0 < x (lastCoord (n := n))}) := by
      rw [extJetENorm]
      refine Finset.sum_congr rfl (fun is _ => ?_)
      rw [ext_restrict_le_lt]
    rw [hL, ← hR]
    simpa only [hGdef] using
      (extJetENorm_reflFamily_le (m := m) (c := c) hp1 (k := m + 1) (le_refl (m + 1))
        (fun is hlen => by rw [ext_restrict_le_lt]; exact hgLp is hlen))

set_option maxHeartbeats 4000000 in
/-- **边界片的定量估计（支撑可触及界面，固定系数）** —— `\textbf{Step 2}`
（L2551–2626，`eq:ch05-统一-反射`、`eq:ch05-统一-反射估计`）。

输出**固定**的反射系数 `c` 与常数 `C = 1 + ∑_j |c_j|(j+1)^{1/p}`，然后对每个满足
`Function.support w ⊆ H⁰`、`tsupport w ∩ H⁰ ⊆ Ω` 的局部载体 `w` 给出
`R ∈ W^{k,p}(ℝⁿ)`：`R = w` 于整个 `H⁰`、`‖R‖ ≤ C‖w‖_{W^{k,p}(Ω)}`。
**不要求** `tsupport w` 离开界面。 -/
theorem ext_exists_reflCoeff_local_piece_k_touch [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ (c : Fin k → ℝ) (Cf : ℝ), 0 ≤ Cf ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
        (hΩH : Ω ⊆ {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))})
        {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : extMemWkpOnLoc p k Ω w)
        (hc : HasCompactSupport w)
        (hsuppH : Function.support w ⊆
          {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))})
        (hsub : tsupport w ∩
          {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} ⊆ Ω),
        ∃ (R : EuclideanSpace ℝ (Fin n) → ℝ) (hR : MemWkpOn p k Set.univ R),
          Set.EqOn R w {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} ∧
          wkpENorm p k Set.univ R hR ≤ ENNReal.ofReal Cf * wkpENormLoc p k Ω w hw := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨c, hmatch⟩ := ext_exists_reflectCoeff_neg m
  refine ⟨c, 1 + ∑ j : Fin (m + 1), |c j| * ((j : ℝ) + 1) ^ (1 / p.toReal), ?_, ?_⟩
  · have hnn : 0 ≤ ∑ j : Fin (m + 1), |c j| * ((j : ℝ) + 1) ^ (1 / p.toReal) :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _)
        (Real.rpow_nonneg (by positivity) _))
    linarith
  · intro Ω hΩo hΩH w hw hc hsuppH hsub
    set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < x (lastCoord (n := n))} with hHdef
    have hHopen : IsOpen H := isOpen_lt continuous_const (by fun_prop)
    have hΩH' : Ω ⊆ H := hΩH
    have hsuppH' : Function.support w ⊆ H := hsuppH
    have hsub' : tsupport w ∩ H ⊆ Ω := hsub
    -- ═══ 第 1 步（§1）：载体提升到开半空间 ═══
    obtain ⟨G, hGsup, hGle⟩ :=
      extMemWkpOnLoc.exists_halfSpace_jet (H := H) (Ω := Ω) hp1 hHopen hΩo hΩH' hw hc
        hsuppH' hsub'
    -- ═══ 第 2 步：射流各阶在 `H` 上 `Lᵖ` ⟹ 全局局部可积（支撑含于 `Ω ⊆ H`）═══
    have hGLI : ∀ (is : MultiIndex n), is.length ≤ m + 1 → LocallyIntegrable (G.jet is) volume := by
      intro is his
      have hsuppH'' : Function.support (G.jet is) ⊆ H := (hGsup is).trans hΩH'
      have hind : H.indicator (G.jet is) = G.jet is := by
        funext x
        by_cases hx : x ∈ H
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          have hx' : ¬ (x ∈ Function.support (G.jet is)) := fun h => hx (hsuppH'' h)
          simp only [Function.mem_support, ne_eq, not_not] at hx'
          exact hx'.symm
      have hvol : MemLp (G.jet is) p volume := by
        rw [← hind]
        exact (memLp_indicator_iff_restrict hHopen.measurableSet.nullMeasurableSet).mpr
          (G.memLp is his)
      exact hvol.locallyIntegrable hp1
    -- ═══ 第 3 步：固定系数的反射 ═══
    obtain ⟨hR, hEq, hnorm⟩ :=
      ext_reflect_halfspaceOn_loc_k_fixed (n := n) (p := p) (m := m) (c := c) hp1 hmatch
        (g := G.jet) hGLI (fun is his => G.memLp is his) (fun is i his => G.step is i his)
    -- ═══ 第 4 步：常数打包 ═══
    refine ⟨reflectHalfSpace m c (G.jet []), hR, ?_, ?_⟩
    · have hEq' : Set.EqOn (reflectHalfSpace m c (G.jet [])) w H := by
        intro x hx
        rw [show reflectHalfSpace m c (G.jet []) x = G.jet [] x from hEq hx, G.nil]
      simpa [hHdef] using hEq'
    · have hnorm' : wkpENorm p (m + 1) Set.univ (reflectHalfSpace m c (G.jet [])) hR
          ≤ ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |c j| * ((j : ℝ) + 1) ^ (1 / p.toReal)) *
              ∑ is ∈ (listsUpTo (n := n) (m + 1)).attach,
                eLpNorm (G.jet is.1) p (volume.restrict H) := hnorm
      have hsum : (∑ is ∈ (listsUpTo (n := n) (m + 1)).attach,
            eLpNorm (G.jet is.1) p (volume.restrict H))
          = wkpENormLoc p (m + 1) H w G.extMemWkpOnLoc := by
        rw [wkpENormLoc_eq_jet hHopen hp1 G.extMemWkpOnLoc G, wkpENormLocJet]
        exact Finset.sum_attach (s := listsUpTo (n := n) (m + 1))
          (f := fun is => eLpNorm (G.jet is) p (volume.restrict H))
      calc wkpENorm p (m + 1) Set.univ (reflectHalfSpace m c (G.jet [])) hR
          ≤ ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |c j| *
                ((j : ℝ) + 1) ^ (1 / p.toReal)) *
              (∑ is ∈ (listsUpTo (n := n) (m + 1)).attach,
                eLpNorm (G.jet is.1) p (volume.restrict H)) := hnorm'
        _ = ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |c j| *
                ((j : ℝ) + 1) ^ (1 / p.toReal)) *
              wkpENormLoc p (m + 1) H w G.extMemWkpOnLoc := by rw [hsum]
        _ ≤ ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |c j| *
                ((j : ℝ) + 1) ^ (1 / p.toReal)) * wkpENormLoc p (m + 1) Ω w hw :=
            mul_le_mul' le_rfl hGle

/-- 四个非负实常数的 `ofReal` 乘积合并。 -/
theorem ext_ofReal_mul_four {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (X : ℝ≥0∞) :
    ENNReal.ofReal a * (ENNReal.ofReal b * (ENNReal.ofReal c * (ENNReal.ofReal d * X)))
      = ENNReal.ofReal (a * (b * (c * d))) * X := by
  have h1 : ENNReal.ofReal (a * (b * (c * d)))
      = ENNReal.ofReal a * (ENNReal.ofReal b * (ENNReal.ofReal c * ENNReal.ofReal d)) := by
    rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul ha]
  rw [h1, ← mul_assoc (ENNReal.ofReal c) (ENNReal.ofReal d) X,
    ← mul_assoc (ENNReal.ofReal b) (ENNReal.ofReal c * ENNReal.ofReal d) X,
    ← mul_assoc (ENNReal.ofReal a)
      (ENNReal.ofReal b * (ENNReal.ofReal c * ENNReal.ofReal d)) X]

set_option maxHeartbeats 4000000 in
/-- **边界片（支撑触及界面，一般 `k`，定量）** —— `\textbf{Step 2}` 的拉平坐标版本。

设 `∂U` 为 `C¹`、`Ψ` 是把 `U ∩ V` 拉平成半空间的开卡（`Ψ '' (U ∩ V) = target ∩ H⁰`）、
`θ ∈ C_c^∞(V)`。则存在常数 `C ≥ 0`，使对每个 `u ∈ W^{k,p}(U)` 存在 `P ∈ W^{k,p}(ℝⁿ)`
（全空间载体），满足

* `P = θ·u` 于 `U`（逐点）；
* `‖P‖_{W^{k,p}(ℝⁿ)} ≤ C‖u‖_{W^{k,p}(U)}`。

构造（Evans 的 `\textbf{Step 2}`–`\textbf{Step 3}` 逐片）：把 `u` 沿卡拉回成
`B = U₀ ∩ H⁰` 上的局部载体（`U₀` 是 `tsupport χ` 的加厚，`χ` 在 `Ψ '' tsupport θ`
附近取 `1`）→ 截断 → §1 提升到整个 `H⁰` → §2 反射到 `ℝⁿ` → 用 `Ψ` 与 `θ` 推回。
关键是**只用 `u` 在 `U` 上的射流**（复合估计给的是 `‖u∘Θ‖ ≤ C‖u‖_{W^{k,p}(U)}`），
故不需要 `tsupport u ⊆ U`，这正是密度序列无法提供的。 -/
theorem ext_exists_boundary_piece_k_touch [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {k : ℕ} (hk : 1 ≤ k)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U)
    (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V) (hVsub : V ⊆ Ψ.source)
    (hΨcd : ContDiffOn ℝ (k : ℕ∞) (⇑Ψ) Ψ.source)
    (hΨscd : ContDiffOn ℝ (k : ℕ∞) (⇑Ψ.symm) Ψ.target)
    (hflat : Ψ '' (U ∩ V) = {y | y ∈ Ψ.target ∧ 0 < y (lastCoord (n := n))})
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθcd : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc p k U u),
      ∃ (P : EuclideanSpace ℝ (Fin n) → ℝ) (hP : MemWkpOn p k Set.univ P),
        (∀ x ∈ U, P x = θ x * u x) ∧
        wkpENorm p k Set.univ P hP ≤ ENNReal.ofReal C * wkpENormLoc p k U u hu := by
  classical
  -- ── 第 1 步（`eq:ch05-统一-zeta`）：目标侧的截断 `χ`，`χ = 1` 于 `Ψ '' tsupport θ` 附近 ──
  have hSk : tsupport θ ⊆ Ψ.source := hθs.trans hVsub
  have hKc : IsCompact (Ψ '' tsupport θ) :=
    hθc.isCompact.image_of_continuousOn (hΨcd.continuousOn.mono hSk)
  have hKsub : Ψ '' tsupport θ ⊆ Ψ.target := by
    rintro y ⟨x, hx, rfl⟩
    exact Ψ.map_source (hSk hx)
  obtain ⟨Wχ, hWχo, hKWχ, -, χ, hχcd, hχc, hχs, hχ0, hχle, hχone⟩ :=
    exists_smoothPartitionOfUnity_compact Ψ.open_target hKc hKsub
  -- ── 第 2 步：加厚 `U₀`、半空间 `B` 与受限卡 `Θ = Ψ.symm|_B` ──
  obtain ⟨ε, hε0, hε⟩ := hχc.isCompact.exists_cthickening_subset_open Ψ.open_target hχs
  set H0 : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 < y (lastCoord (n := n))} with hH0def
  have hH0open : IsOpen H0 := isOpen_lt continuous_const (by fun_prop)
  set U0 : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening ε (tsupport χ) with hU0def
  set B : Set (EuclideanSpace ℝ (Fin n)) := U0 ∩ H0 with hBdef
  have hU0open : IsOpen U0 := Metric.isOpen_thickening
  have hBopen : IsOpen B := hU0open.inter hH0open
  have hBU0 : B ⊆ U0 := Set.inter_subset_left
  have hBH0 : B ⊆ H0 := Set.inter_subset_right
  have hχU0 : tsupport χ ⊆ U0 := Metric.self_subset_thickening hε0 _
  have hU0tgt : U0 ⊆ Ψ.target := (Metric.thickening_subset_cthickening ε _).trans hε
  have hBtgt : B ⊆ Ψ.target := hBU0.trans hU0tgt
  set Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    Ψ.symm.restrOpen B hBopen with hΘdef
  have hΘsrc : Θ.source = B := by
    rw [hΘdef, OpenPartialHomeomorph.restrOpen_source]
    exact Set.inter_eq_self_of_subset_right hBtgt
  have hΘtgt : Θ.target = Ψ.source ∩ Ψ ⁻¹' B := by
    rw [hΘdef, OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target]
    simp
  have hΘcoe : ⇑Θ = ⇑Ψ.symm := rfl
  have hΘcoes : ⇑Θ.symm = ⇑Ψ := rfl
  have hΩH : Θ.source ⊆ H0 := by
    rw [hΘsrc]
    exact hBH0
  have hΘcd : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source := by
    rw [hΘsrc, hΘcoe]
    exact hΨscd.mono (fun y hy => hU0tgt (hBU0 hy))
  have h1cd : ContDiffOn ℝ 1 (⇑Ψ) Ψ.source := hΨcd.of_le (by exact_mod_cast hk)
  have hΘsymmcd : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target := by
    rw [hΘcoes]
    exact h1cd.mono (fun y hy => hy.1)
  have hΘtgtU : Θ.target ⊆ U := by
    intro y hy
    rw [hΘtgt] at hy
    obtain ⟨hysrc, hyB⟩ := hy
    have hymem : Ψ y ∈ Ψ '' (U ∩ V) := by
      rw [hflat]
      exact ⟨hBtgt hyB, hBH0 hyB⟩
    obtain ⟨x, hxUV, hxy⟩ := hymem
    have h1 : Ψ.symm (Ψ y) = y := Ψ.left_inv hysrc
    have h2 : Ψ.symm (Ψ x) = x := Ψ.left_inv (hVsub hxUV.2)
    rw [← h1, ← hxy, h2]
    exact hxUV.1
  -- ── 第 3 步：行列式界与卡的 `k` 阶导数界（都在紧集上取） ──
  set Kc : Set (EuclideanSpace ℝ (Fin n)) := Ψ.symm '' Metric.cthickening ε (tsupport χ)
    with hKcdef
  have hKcpt : IsCompact Kc :=
    (hχc.isCompact.cthickening (r := ε)).image_of_continuousOn (hΨscd.continuousOn.mono hε)
  have hKsrc : Kc ⊆ Ψ.source := by
    rintro y ⟨z, hz, rfl⟩
    exact Ψ.map_target (hε hz)
  obtain ⟨Cdet, hCdet0, hCdet⟩ :=
    ext_exists_det_fderiv_bound (Ψ := ⇑Ψ) Ψ.open_source h1cd hKcpt hKsrc
  have hCbd : ∀ y ∈ Θ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Θ.symm) y).det|
      ≤ ENNReal.ofReal Cdet := by
    intro y hy
    have hy' : y ∈ Θ.target := by rwa [OpenPartialHomeomorph.symm_source] at hy
    rw [hΘtgt] at hy'
    obtain ⟨hysrc, hyB⟩ := hy'
    have hyK : y ∈ Kc := by
      refine ⟨Ψ y, ?_, ?_⟩
      · exact Metric.thickening_subset_cthickening ε _ (hBU0 hyB)
      · exact Ψ.left_inv hysrc
    rw [hΘcoes]
    exact ENNReal.ofReal_le_ofReal (hCdet y hyK)
  have hBtgt' : closure B ⊆ Ψ.target :=
    (closure_mono hBU0).trans ((Metric.closure_thickening_subset_cthickening ε _).trans hε)
  have hBcpt : IsCompact (closure B) :=
    (hχc.isCompact.cthickening (r := ε)).of_isClosed_subset isClosed_closure
      ((closure_mono hBU0).trans (Metric.closure_thickening_subset_cthickening ε _))
  have hex : ∀ (γ : MultiIndex n), γ.length ≤ k → ∀ l : Fin n, ∃ Mb : ℝ, 0 ≤ Mb ∧
      ∀ x ∈ closure B, |iterDeriv (fun y => (Ψ.symm : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)) y l) γ x| ≤ Mb := by
    intro γ hγ l
    have hcd : ContDiffOn ℝ (k : ℕ∞) (fun y => Ψ.symm y l) Ψ.target := by
      rw [ext_phi_component_eq l]
      exact (ContinuousLinearMap.contDiff _).comp_contDiffOn hΨscd
    have hcont : ContDiffOn ℝ ((0 : ℕ) : ℕ∞)
        (fun x => iterDeriv (fun y => Ψ.symm y l) γ x) Ψ.target :=
      ext_contDiffOn_iterDeriv_fin Ψ.open_target hcd γ 0 (by simpa using hγ)
    have hcont' : ContinuousOn (fun x => iterDeriv (fun y => Ψ.symm y l) γ x) Ψ.target := by
      simpa using hcont.continuousOn
    obtain ⟨Mb, hMb⟩ := hBcpt.exists_bound_of_continuousOn (hcont'.mono hBtgt')
    exact ⟨max Mb 0, le_max_right _ _, fun x hx => (hMb x hx).trans (le_max_left _ _)⟩
  set Mf : MultiIndex n → Fin n → ℝ := fun γ l =>
    if h : γ.length ≤ k then Classical.choose (hex γ h l) else 0 with hMfdef
  have hMfnonneg : ∀ (γ : MultiIndex n) (hγ : γ.length ≤ k) (l : Fin n), 0 ≤ Mf γ l := by
    intro γ hγ l
    simp only [hMfdef]
    rw [dite_eq_left hγ]
    exact (Classical.choose_spec (hex γ hγ l)).1
  set M : ℝ := ∑ γ ∈ listsUpTo (n := n) k, ∑ l : Fin n, Mf γ l with hMdef
  have hM0 : 0 ≤ M :=
    Finset.sum_nonneg (fun γ hγ =>
      Finset.sum_nonneg (fun l _ => hMfnonneg γ (mem_listsUpTo.mp hγ) l))
  have hMb : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => Θ y l) γ x| ≤ M := by
    intro γ _ hγk l x hx
    have hx' : x ∈ closure B := subset_closure (by rwa [hΘsrc] at hx)
    have hfun : (fun y => Θ y l) = (fun y => Ψ.symm y l) := by rw [hΘcoe]
    have h1 : |iterDeriv (fun y => Θ y l) γ x| ≤ Classical.choose (hex γ hγk l) := by
      rw [hfun]
      exact (Classical.choose_spec (hex γ hγk l)).2 x hx'
    have h2 : Classical.choose (hex γ hγk l) ≤ Mf γ l := by
      simp only [hMfdef]
      rw [dite_eq_left hγk]
    have h3 : Mf γ l ≤ ∑ l' : Fin n, Mf γ l' :=
      Finset.single_le_sum (f := fun l' : Fin n => Mf γ l')
        (fun l' _ => hMfnonneg γ hγk l') (Finset.mem_univ l)
    have h4 : (∑ l' : Fin n, Mf γ l') ≤ M :=
      Finset.single_le_sum (f := fun γ' : MultiIndex n => ∑ l' : Fin n, Mf γ' l')
        (fun γ' hmem => Finset.sum_nonneg (fun l' _ => hMfnonneg γ' (mem_listsUpTo.mp hmem) l'))
        (mem_listsUpTo.mpr hγk)
    exact h1.trans (h2.trans (h3.trans h4))
  -- ── 第 4 步：截断常数（只依赖 `χ`）与固定反射系数 ──
  have hdχ : ∀ γ : MultiIndex n, ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv χ γ) :=
    fun γ => contDiff_iterDeriv hχcd γ
  have hdχc : ∀ γ : MultiIndex n, HasCompactSupport (iterDeriv χ γ) :=
    fun γ => hasCompactSupport_iterDeriv hχc γ
  choose Mder hMder0 hMder using fun γ : MultiIndex n =>
    ext_exists_abs_bound_of_continuous (hdχ γ).continuous (hdχc γ)
  set Ctr : ℝ := ∑ α ∈ listsUpTo (n := n) k, ∑ σ : Mask α, Mder (subIdx α σ) with hCtrdef
  have hCtr0 : 0 ≤ Ctr :=
    Finset.sum_nonneg (fun α _ => Finset.sum_nonneg (fun σ _ => hMder0 _))
  have hComp0 : 0 ≤ extCompConstK n k M := by
    rw [extCompConstK]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun j _ => pow_nonneg hM0 j))
  have hD0 : 0 ≤ Cdet ^ (1 / p.toReal) := Real.rpow_nonneg hCdet0 _
  obtain ⟨c, Cf, hCf0, hRpiece⟩ :=
    ext_exists_reflCoeff_local_piece_k_touch (n := n) (p := p) hp1 hk
  obtain ⟨Cpf, hCpf0, hCpf⟩ :=
    ext_exists_comp_truncation_le_k (n := n) hp1 hp hk Ψ hVo hVsub hΨcd hΨscd hθcd hθc hθs
  -- ── 第 5 步：逐 `u` 的估计 ──
  refine ⟨Cpf * (Cf * (Ctr * (extCompConstK n k M * Cdet ^ (1 / p.toReal)))), ?_, fun u hu => ?_⟩
  · exact mul_nonneg hCpf0 (mul_nonneg hCf0 (mul_nonneg hCtr0 (mul_nonneg hComp0 hD0)))
  · -- 复合估计（拉回）
    obtain ⟨hcomp, hcomple⟩ :=
      ext_exists_comp_loc_le_k (n := n) (k := k) (Θ := Θ) hΘcd hΘsymmcd hCbd
        ENNReal.ofReal_ne_top hp1 hp hUo hUb hC1 hu hΘtgtU (M := M) hM0 hMb
    -- 截断（显式常数 `Ctr`）
    let Jt : ExtWkpJet p k Θ.source (fun x => χ x * u (Θ x)) :=
      extTruncJetKcf hp1 (extWkpJetOf hcomp) hχcd hχc
    have htrunc : extMemWkpOnLoc p k Θ.source (fun x => χ x * u (Θ x)) := Jt.extMemWkpOnLoc
    have htrle : wkpENormLoc p k Θ.source (fun x => χ x * u (Θ x)) htrunc
        ≤ ENNReal.ofReal Ctr * wkpENormLoc p k Θ.source (fun x => u (Θ x)) hcomp := by
      have h1 : wkpENormLoc p k Θ.source (fun x => χ x * u (Θ x)) htrunc
          = wkpENormLocJet p k Θ.source Jt := wkpENormLoc_eq_jet Θ.open_source hp1 htrunc Jt
      have h2 : wkpENormLoc p k Θ.source (fun x => u (Θ x)) hcomp
          = wkpENormLocJet p k Θ.source (extWkpJetOf hcomp) :=
        wkpENormLoc_eq_jet Θ.open_source hp1 hcomp (extWkpJetOf hcomp)
      obtain ⟨-, -, hle⟩ :=
        ext_exists_truncation_jet_le_kcf hp1 Θ.open_source (extWkpJetOf hcomp) hχcd hχc
          hMder0 hMder
      rw [h1, h2]
      exact hle
    -- 界面另一侧取零，并过载体提升
    set w : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y => if y ∈ H0 then χ y * u (Θ y) else 0 with hwdef
    have hae : (fun x => χ x * u (Θ x)) =ᵐ[volume.restrict Θ.source] w := by
      filter_upwards [ae_restrict_mem Θ.open_source.measurableSet] with y hy
      rw [hwdef]
      simp only [if_pos (hΩH hy)]
    have hwB : extMemWkpOnLoc p k Θ.source w :=
      extMemWkpOnLoc_congr Θ.open_source hp1 hae htrunc
    have hwsupH : Function.support w ⊆ H0 := by
      intro y hy
      simp only [hwdef, Function.mem_support] at hy
      by_contra hyH
      rw [if_neg hyH] at hy
      exact hy rfl
    have hwsupχ : Function.support w ⊆ Function.support χ := by
      intro y hy
      simp only [hwdef, Function.mem_support] at hy
      by_cases hyH : y ∈ H0
      · rw [if_pos hyH] at hy
        simp only [Function.mem_support] at hy ⊢
        exact fun hχ => hy (by rw [hχ, zero_mul])
      · rw [if_neg hyH] at hy
        exact absurd rfl hy
    have hwtsup : tsupport w ⊆ tsupport χ := closure_mono hwsupχ
    have hwc : HasCompactSupport w :=
      hχc.isCompact.of_isClosed_subset (isClosed_tsupport w) hwtsup
    have hwsub : tsupport w ∩ H0 ⊆ Θ.source := by
      intro y hy
      rw [hΘsrc]
      exact ⟨hχU0 (hwtsup hy.1), hy.2⟩
    obtain ⟨G, -, hGle⟩ :=
      extMemWkpOnLoc.exists_halfSpace_jet (H := H0) (Ω := Θ.source) hp1 hH0open
        Θ.open_source hΩH hwB hwc hwsupH hwsub
    -- 反射（§2）
    obtain ⟨R, hR, hReq, hRle⟩ := hRpiece Θ.open_source hΩH hwB hwc hwsupH hwsub
    -- 推回
    obtain ⟨hP, hPle⟩ := hCpf R hR
    refine ⟨fun x => θ x * R (Ψ x), hP, ?_, ?_⟩
    · -- `P = θ·u` 于 `U`（逐点）
      intro x hxU
      by_cases hxθ : x ∈ tsupport θ
      · have hxsrc : x ∈ Ψ.source := hSk hxθ
        have hxV : x ∈ V := hθs hxθ
        have hxflat : Ψ x ∈ Ψ '' (U ∩ V) := ⟨x, ⟨hxU, hxV⟩, rfl⟩
        rw [hflat] at hxflat
        obtain ⟨-, hxH⟩ := hxflat
        have hxH0 : Ψ x ∈ H0 := by
          rw [hH0def]
          exact hxH
        have hxW : Ψ x ∈ Wχ := hKWχ ⟨x, hxθ, rfl⟩
        have hχ1 : χ (Ψ x) = 1 := hχone (Ψ x) hxW
        have hxB : Ψ x ∈ Θ.source := by
          rw [hΘsrc]
          exact ⟨hχU0 (subset_tsupport χ (by rw [Function.mem_support, hχ1]; norm_num)), hxH⟩
        have hΘx : Θ (Ψ x) = x := by
          rw [hΘcoe]
          exact Ψ.left_inv hxsrc
        have hRval : R (Ψ x) = u x := by
          rw [hReq hxH0]
          simp only [hwdef, if_pos hxH0, hχ1, one_mul, hΘx]
        show θ x * R (Ψ x) = θ x * u x
        rw [hRval]
      · have hθ0 : θ x = 0 := image_eq_zero_of_notMem_tsupport hxθ
        show θ x * R (Ψ x) = θ x * u x
        rw [hθ0, zero_mul, zero_mul]
    · -- 范数链条
      have hweq : wkpENormLoc p k Θ.source w hwB
          = wkpENormLoc p k Θ.source (fun x => χ x * u (Θ x)) htrunc :=
        ext_wkpENormLoc_congr_ae (Ω := Θ.source)
          (u := fun x => χ x * u (Θ x)) (v := w) Θ.open_source hp1 hae htrunc hwB
      have hpow : ENNReal.ofReal (Cdet ^ (1 / p.toReal))
          = ENNReal.ofReal Cdet ^ (1 / p.toReal) :=
        (ENNReal.ofReal_rpow_of_nonneg (x := Cdet) (p := 1 / p.toReal) hCdet0
          (by positivity : (0 : ℝ) ≤ 1 / p.toReal)).symm
      have hD : 0 ≤ extCompConstK n k M * Cdet ^ (1 / p.toReal) := mul_nonneg hComp0 hD0
      calc wkpENorm p k Set.univ (fun x => θ x * R (Ψ x)) hP
          ≤ ENNReal.ofReal Cpf * wkpENorm p k Set.univ R hR := hPle
        _ ≤ ENNReal.ofReal Cpf * (ENNReal.ofReal Cf * wkpENormLoc p k Θ.source w hwB) :=
            mul_le_mul' le_rfl hRle
        _ ≤ ENNReal.ofReal Cpf * (ENNReal.ofReal Cf *
              (ENNReal.ofReal Ctr * wkpENormLoc p k Θ.source (fun x => u (Θ x)) hcomp)) := by
            rw [hweq]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl htrle)
        _ ≤ ENNReal.ofReal Cpf * (ENNReal.ofReal Cf *
              (ENNReal.ofReal Ctr * (ENNReal.ofReal (extCompConstK n k M) *
                (ENNReal.ofReal Cdet ^ (1 / p.toReal) *
                  wkpENormLoc p k U u hu)))) := by
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hcomple))
        _ = ENNReal.ofReal (Cpf * (Cf * (Ctr * (extCompConstK n k M *
                Cdet ^ (1 / p.toReal))))) * wkpENormLoc p k U u hu := by
            rw [← hpow]
            rw [← mul_assoc (ENNReal.ofReal (extCompConstK n k M))
              (ENNReal.ofReal (Cdet ^ (1 / p.toReal))) (wkpENormLoc p k U u hu)]
            rw [← ENNReal.ofReal_mul hComp0]
            rw [ext_ofReal_mul_four hCpf0 hCf0 hCtr0 hD]

/-! ## 4. 主定理：`theorem:ch05-扩张定理` 的定量形式 -/

set_option maxHeartbeats 4000000 in
/-- **扩张定理（一般 `k` 的定量形式）** —— 笔记 `theorem:ch05-扩张定理`（L2508–2918）。

`U` 有界开、`∂U` 为 `C^k`、`1 ≤ p < ∞`、`1 ≤ k` 时，存在常数 `C > 0`，使每个
`u ∈ W^{k,p}(U)`（笔记载体）都有 `ũ ∈ W^{k,p}(ℝⁿ)`（`Set.univ` 上的局部载体）满足

* `ũ = u` 于 `U`（逐点）；
* `‖ũ‖_{W^{k,p}(ℝⁿ)} ≤ C‖u‖_{W^{k,p}(U)}`。

证明：笔记 `\textbf{Step 1}`（拉平覆盖）→ `\textbf{Step 3}` 的单位分解与逐片估计：
内部片用 `ext_exists_interior_piece_k`，边界片用 §3 的
`ext_exists_boundary_piece_k_touch`（其中包含 `\textbf{Step 2}` 的反射），
最后用 `ext_assembly_from_pieces` 求和并打包常数。 -/
theorem extension_exists_norm_gen [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {k : ℕ} (hk : 1 ≤ k) (hCk : IsCkBoundary U k)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc p k U u),
      ∃ (ũ : EuclideanSpace ℝ (Fin n) → ℝ) (hũ : extMemWkpOnLoc p k Set.univ ũ),
        Set.EqOn ũ u U ∧
        wkpENormLoc p k Set.univ ũ hũ ≤ ENNReal.ofReal C * wkpENormLoc p k U u hu := by
  classical
  -- ═══ Step 1（L2525–2550）：边界拉直覆盖 ═══
  obtain ⟨L, Ψ, V, hVo, hcov, hVsub, hΨcd, hΨscd, hflat⟩ :=
    ext_exists_boundaryFlatteningCover_data_k (n := n) hUo hUb hCk
  -- `C¹` 边界的图形编码（复合估计的输入）
  have hC1 : traceIsC1Boundary U :=
    isC1Boundary_to_traceIsC1Boundary hUo (hCk.mono hk)
  -- ═══ Step 3 前置（L2627–2633）：`closure U` 的有限光滑单位分解 ═══
  have hKcpt : IsCompact (closure U) := hUb.isCompact_closure
  have hcov' : closure U ⊆ ⋃ o : Option (Fin L),
      (match o with | none => U | some i => V i) := by
    intro x hx
    have hx' : x ∈ U ∪ frontier U := by
      have h1 : x ∈ interior U ∪ frontier U := by
        rw [← closure_eq_interior_union_frontier]
        exact hx
      rwa [hUo.interior_eq] at h1
    rcases hx' with hxU | hxF
    · exact Set.mem_iUnion.2 ⟨none, hxU⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hxF)
      exact Set.mem_iUnion.2 ⟨some i, hi⟩
  have hWopen : ∀ o : Option (Fin L), IsOpen (match o with | none => U | some i => V i) := by
    intro o
    cases o with
    | none => simpa using hUo
    | some i => simpa using hVo i
  obtain ⟨N, j, θ, hθcd, hθc, hθs, hθsum⟩ :=
    ext_exists_partitionOfUnity_compact (W := fun o : Option (Fin L) =>
      match o with | none => U | some i => V i) hWopen hKcpt hcov'
  -- ═══ Step 3：逐片估计（内部片 / 边界片） ═══
  have hpiece : ∀ i : Fin N, ∃ Ck : ℝ, 0 ≤ Ck ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc p k U u),
        ∃ (P : EuclideanSpace ℝ (Fin n) → ℝ) (hP : MemWkpOn p k Set.univ P),
          (∀ x ∈ U, P x = θ i x * u x) ∧
          wkpENorm p k Set.univ P hP ≤ ENNReal.ofReal Ck * wkpENormLoc p k U u hu := by
    intro i
    cases hji : j i with
    | none =>
        have hθU : tsupport (θ i) ⊆ U := by
          have h := hθs i
          rw [hji] at h
          simpa using h
        obtain ⟨C, hC0, hC⟩ :=
          ext_exists_interior_piece_k (n := n) hp1 hUo (hθcd i) (hθc i) hθU
        refine ⟨C, hC0, fun u hu => ?_⟩
        obtain ⟨h, hle⟩ := hC u hu
        exact ⟨fun x => θ i x * u x, h, fun x _ => rfl, hle⟩
    | some l =>
        have hθV : tsupport (θ i) ⊆ V l := by
          have h := hθs i
          rw [hji] at h
          simpa using h
        obtain ⟨C, hC0, hC⟩ :=
          ext_exists_boundary_piece_k_touch (n := n) (p := p) hp1 hp hk hUo hUb hC1
            (Ψ l) (hVo l) (hVsub l) (hΨcd l) (hΨscd l) (hflat l) (hθcd i) (hθc i) hθV
        exact ⟨C, hC0, hC⟩
  choose Ck hCk0 hCkpiece using hpiece
  -- ═══ Step 3 结尾：求和与常数打包 ═══
  obtain ⟨C, hC0, hC⟩ :=
    ext_assembly_from_pieces (n := n) (p := p) hp1 (U := U) (θ := θ) hθsum Ck hCk0 hCkpiece
  refine ⟨C, hC0, fun u hu => ?_⟩
  obtain ⟨ũ, hũ, heq, hle⟩ := hC u hu
  have hũloc : extMemWkpOnLoc p k Set.univ ũ := extMemWkpOnLoc.of_memWkpOn hũ
  refine ⟨ũ, hũloc, heq, ?_⟩
  rw [ext_wkpENormLoc_eq_wkpENorm hp1 isOpen_univ hũloc hũ]
  exact hle

end LeanProject.PDE
