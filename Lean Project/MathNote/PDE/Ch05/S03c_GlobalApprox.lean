import MathNote.PDE.Ch05.S03_Approximation

/-!
# §5.3 剩余环境：Meyers–Serrin 整体逼近等

本文件承接 `S03_Approximation.lean`（局部逼近定理、紧集单位分解）与
`S03b_LocallyFinitePoU.lean`（局部有限光滑单位分解），按笔记
`contents/Chapter-05/section-03.tex` 的证明逐句翻译。

## 载体

陈述一律用笔记载体 `extMemWkpOnLoc p k U u`；每个紧支撑分片借
`S00_Carrier.lean` 的桥转成全空间载体后使用现成机器。
-/

open MeasureTheory Filter Function
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 1600000

/-! ## 一、Meyers–Serrin：Step 1 的穷竭与覆盖（笔记行 648--735） -/

/-- 笔记的 `d(x) = dist(x, ∂U)`（行 650）。

在 `U` 上它与 `dist(x, Uᶜ)` 相等：`U` 开时，从 `x ∈ U` 到 `U` 外一点 `y` 的线段
的第一个边界点 `z` 满足 `dist x z ≤ dist x y`，故 `dist(x,∂U) ≤ dist(x,Uᶜ)`；
反向由 `∂U ⊆ Uᶜ`。本节的构造只用 `d` 在 `U` 上的值，故用后者编码。 -/
noncomputable def ch5Dist (U : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Metric.infDist x Uᶜ

theorem continuous_ch5Dist (U : Set (EuclideanSpace ℝ (Fin n))) :
    Continuous (ch5Dist U) :=
  Metric.continuous_infDist_pt _

/-- 行 650--654：`U_i = {x ∈ U : d(x) > 1/(i+1)}`（`i ≥ 0`，即笔记的 `U_{i+1}`）。 -/
noncomputable def ch5Ui (U : Set (EuclideanSpace ℝ (Fin n))) (i : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ U ∧ (((i + 1 : ℕ) : ℝ))⁻¹ < ch5Dist U x}

theorem ch5Ui_subset {U : Set (EuclideanSpace ℝ (Fin n))} (i : ℕ) :
    ch5Ui U i ⊆ U := fun _ hx => hx.1

theorem isOpen_ch5Ui {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (i : ℕ) :
    IsOpen (ch5Ui U i) := by
  have hc : Continuous (fun _ : EuclideanSpace ℝ (Fin n) => (((i + 1 : ℕ) : ℝ))⁻¹) :=
    continuous_const
  exact hUo.inter (isOpen_lt hc (continuous_ch5Dist U))

/-- 行 655：`d` 在 `U` 上处处为正（`U` 开、`Uᶜ ≠ ∅`）。 -/
theorem ch5Dist_pos {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (hne : (Uᶜ).Nonempty) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    0 < ch5Dist U x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo x hx
  have hle : r ≤ ch5Dist U x := by
    refine (Metric.le_infDist hne).mpr ?_
    intro y hy
    by_contra h
    have hyb : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_comm]
      exact lt_of_not_ge h
    exact hy (hball hyb)
  linarith

/-- 行 655：`U_i ⊆ U_{i+1}`。 -/
theorem monotone_ch5Ui (U : Set (EuclideanSpace ℝ (Fin n))) :
    Monotone (ch5Ui U) := by
  intro i j hij x hx
  refine ⟨hx.1, lt_of_le_of_lt ?_ hx.2⟩
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)

/-- `closure U_i ⊆ {d ≥ 1/(i+1)}`（行 660）。 -/
theorem ch5Ui_closure_subset_dist {U : Set (EuclideanSpace ℝ (Fin n))} (i : ℕ) :
    closure (ch5Ui U i) ⊆ {x | (((i + 1 : ℕ) : ℝ))⁻¹ ≤ ch5Dist U x} :=
  closure_minimal (fun _ hx => le_of_lt hx.2)
    (isClosed_le continuous_const (continuous_ch5Dist U))

/-- 行 660--666：`closure U_i ⊆ U_{i+1}`。 -/
theorem ch5Ui_closure_subset {U : Set (EuclideanSpace ℝ (Fin n))} (i : ℕ) :
    closure (ch5Ui U i) ⊆ ch5Ui U (i + 1) := by
  intro x hx
  have hd : (((i + 1 : ℕ) : ℝ))⁻¹ ≤ ch5Dist U x := ch5Ui_closure_subset_dist i hx
  have hiinv : (0 : ℝ) < (((i + 1 : ℕ) : ℝ))⁻¹ := by
    rw [← one_div]
    exact one_div_pos.mpr (by positivity)
  have hxU : x ∈ U := by
    by_contra hxU
    have hzero : ch5Dist U x = 0 := Metric.infDist_zero_of_mem hxU
    linarith
  refine ⟨hxU, lt_of_lt_of_le ?_ hd⟩
  rw [← one_div, ← one_div]
  exact one_div_lt_one_div_of_lt (by positivity)
    (by push_cast; ring_nf; norm_num)

/-- 行 655--657：`U = ⋃_i U_i`。 -/
theorem subset_iUnion_ch5Ui {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (hne : (Uᶜ).Nonempty) : U ⊆ ⋃ i, ch5Ui U i := by
  intro x hx
  have hd : 0 < ch5Dist U x := ch5Dist_pos hUo hne hx
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd
  refine Set.mem_iUnion.mpr ⟨m, hx, ?_⟩
  have hcast : (((m + 1 : ℕ) : ℝ))⁻¹ = 1 / ((m : ℝ) + 1) := by
    rw [← one_div]; push_cast; ring
  rw [hcast]
  exact hm

/-- 笔记行 671--678：`V_0 = U_3`（本文件 `U_2`）、
`V_{i+1} = U_{i+4} ∖ closure U_{i+1}`（本文件 `U_{i+3} ∖ closure U_{i+1}`）。 -/
noncomputable def ch5V (U : Set (EuclideanSpace ℝ (Fin n))) : ℕ →
    Set (EuclideanSpace ℝ (Fin n))
  | 0 => ch5Ui U 2
  | (i + 1) => ch5Ui U (i + 3) \ closure (ch5Ui U (i + 1))

/-- 笔记行 671--678：`W_0 = U_4`（本文件 `U_3`）、
`W_{i+1} = U_{i+5} ∖ closure U_{i+1}`（本文件 `U_{i+4} ∖ closure U_i`）。 -/
noncomputable def ch5W (U : Set (EuclideanSpace ℝ (Fin n))) : ℕ →
    Set (EuclideanSpace ℝ (Fin n))
  | 0 => ch5Ui U 3
  | (i + 1) => ch5Ui U (i + 4) \ closure (ch5Ui U i)

@[simp] theorem ch5V_zero (U : Set (EuclideanSpace ℝ (Fin n))) :
    ch5V U 0 = ch5Ui U 2 := rfl

@[simp] theorem ch5V_succ (U : Set (EuclideanSpace ℝ (Fin n))) (i : ℕ) :
    ch5V U (i + 1) = ch5Ui U (i + 3) \ closure (ch5Ui U (i + 1)) := rfl

@[simp] theorem ch5W_zero (U : Set (EuclideanSpace ℝ (Fin n))) :
    ch5W U 0 = ch5Ui U 3 := rfl

@[simp] theorem ch5W_succ (U : Set (EuclideanSpace ℝ (Fin n))) (i : ℕ) :
    ch5W U (i + 1) = ch5Ui U (i + 4) \ closure (ch5Ui U i) := rfl

@[simp] theorem mem_ch5V_zero {U : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ ch5V U 0 ↔ x ∈ ch5Ui U 2 := Iff.rfl

@[simp] theorem mem_ch5V_succ {U : Set (EuclideanSpace ℝ (Fin n))} (i : ℕ)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ch5V U (i + 1) ↔ x ∈ ch5Ui U (i + 3) ∧ x ∉ closure (ch5Ui U (i + 1)) :=
  Iff.rfl

@[simp] theorem mem_ch5W_zero {U : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ ch5W U 0 ↔ x ∈ ch5Ui U 3 := Iff.rfl

@[simp] theorem mem_ch5W_succ {U : Set (EuclideanSpace ℝ (Fin n))} (i : ℕ)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ch5W U (i + 1) ↔ x ∈ ch5Ui U (i + 4) ∧ x ∉ closure (ch5Ui U i) :=
  Iff.rfl

theorem ch5V_subset_ch5Ui (U : Set (EuclideanSpace ℝ (Fin n))) (i : ℕ) :
    ch5V U i ⊆ ch5Ui U (i + 2) := by
  cases i with
  | zero => exact subset_rfl
  | succ i => rw [ch5V_succ]; exact Set.diff_subset

theorem ch5W_subset_ch5Ui (U : Set (EuclideanSpace ℝ (Fin n))) (i : ℕ) :
    ch5W U i ⊆ ch5Ui U (i + 3) := by
  cases i with
  | zero => exact subset_rfl
  | succ i => rw [ch5W_succ]; exact Set.diff_subset

theorem isOpen_ch5V {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (i : ℕ) :
    IsOpen (ch5V U i) := by
  cases i with
  | zero => rw [ch5V_zero]; exact isOpen_ch5Ui hUo 2
  | succ i => rw [ch5V_succ]; exact (isOpen_ch5Ui hUo _).sdiff isClosed_closure

theorem isOpen_ch5W {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (i : ℕ) :
    IsOpen (ch5W U i) := by
  cases i with
  | zero => rw [ch5W_zero]; exact isOpen_ch5Ui hUo 3
  | succ i => rw [ch5W_succ]; exact (isOpen_ch5Ui hUo _).sdiff isClosed_closure

/-- 行 679：`V_i ⊆ W_i`。 -/
theorem ch5V_subset_ch5W (U : Set (EuclideanSpace ℝ (Fin n))) (i : ℕ) :
    ch5V U i ⊆ ch5W U i := by
  cases i with
  | zero => rw [ch5V_zero, ch5W_zero]; exact monotone_ch5Ui U (by norm_num : 2 ≤ 3)
  | succ i =>
    intro x hx
    rw [mem_ch5V_succ] at hx
    rw [mem_ch5W_succ]
    exact ⟨monotone_ch5Ui U (by omega : i + 3 ≤ i + 4) hx.1,
      fun h => hx.2 (closure_mono (monotone_ch5Ui U (by omega : i ≤ i + 1)) h)⟩

/-- 行 679--687：`closure V_i ⊆ W_i`。 -/
theorem closure_ch5V_subset_ch5W (U : Set (EuclideanSpace ℝ (Fin n))) (i : ℕ) :
    closure (ch5V U i) ⊆ ch5W U i := by
  cases i with
  | zero => rw [ch5V_zero, ch5W_zero]; exact ch5Ui_closure_subset 2
  | succ i =>
    have hVle : ch5V U (i + 1) ⊆ {y | ch5Dist U y ≤ (((i + 2 : ℕ) : ℝ))⁻¹} := by
      intro y hy
      rw [mem_ch5V_succ] at hy
      by_contra h
      exact hy.2 (subset_closure ⟨hy.1.1, lt_of_not_ge h⟩)
    intro x hx
    rw [mem_ch5W_succ]
    refine ⟨ch5Ui_closure_subset (i + 3) (closure_mono (ch5V_subset_ch5Ui U (i + 1)) hx), ?_⟩
    intro hmem
    have hxle : ch5Dist U x ≤ (((i + 2 : ℕ) : ℝ))⁻¹ :=
      closure_minimal hVle (isClosed_le (continuous_ch5Dist U) continuous_const) hx
    have hxge : (((i + 1 : ℕ) : ℝ))⁻¹ ≤ ch5Dist U x := ch5Ui_closure_subset_dist i hmem
    have hlt : (((i + 2 : ℕ) : ℝ))⁻¹ < (((i + 1 : ℕ) : ℝ))⁻¹ := by
      rw [← one_div, ← one_div]
      exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; ring_nf; norm_num)
    linarith

/-- 行 688--691：`W_i ⊆ U`。 -/
theorem ch5W_subset_U (U : Set (EuclideanSpace ℝ (Fin n))) (i : ℕ) :
    ch5W U i ⊆ U := fun _ hx => (ch5W_subset_ch5Ui U i hx).1

theorem closure_ch5W_subset_U (U : Set (EuclideanSpace ℝ (Fin n))) (i : ℕ) :
    closure (ch5W U i) ⊆ U :=
  (closure_mono (ch5W_subset_ch5Ui U i)).trans
    ((ch5Ui_closure_subset (i + 3)).trans (ch5Ui_subset _))

/-- 行 667：`U` 有界时 `closure W_i` 紧。 -/
theorem isCompact_closure_ch5W {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUb : Bornology.IsBounded U) (i : ℕ) :
    IsCompact (closure (ch5W U i)) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure, hUb.subset (closure_ch5W_subset_U U i)⟩

/-- 行 693--703：`{V_i}` 覆盖 `U`。 -/
theorem subset_iUnion_ch5V {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (hne : (Uᶜ).Nonempty) : U ⊆ ⋃ i, ch5V U i := by
  classical
  intro x hx
  have hex : ∃ j, x ∈ ch5Ui U j := Set.mem_iUnion.mp (subset_iUnion_ch5Ui hUo hne hx)
  obtain ⟨j, hj, hjmin⟩ : ∃ j, x ∈ ch5Ui U j ∧ ∀ m < j, x ∉ ch5Ui U m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  rcases Nat.lt_or_ge j 3 with hj3 | hj3
  · exact Set.mem_iUnion.mpr ⟨0, (monotone_ch5Ui U (by omega : j ≤ 2)) hj⟩
  · -- `j ≥ 3`：由最小性得 `d(x) ≤ 1/j < 1/(j-1)`，故 `x ∉ closure U_{j-2}`
    have hj1 : 1 ≤ j := by omega
    have hj2 : 1 ≤ j - 2 := by omega
    have hxjU : x ∈ U := hj.1
    have hdj : ch5Dist U x ≤ ((j : ℕ) : ℝ)⁻¹ := by
      by_contra h
      have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hj1
      refine hjmin (j - 1) (by omega) ?_
      show x ∈ U ∧ (((j - 1 + 1 : ℕ) : ℝ))⁻¹ < ch5Dist U x
      rw [hsub]
      exact ⟨hxjU, lt_of_not_ge h⟩
    have hlt : ((j : ℕ) : ℝ)⁻¹ < (((j - 1 : ℕ) : ℝ))⁻¹ := by
      rw [← one_div, ← one_div]
      exact one_div_lt_one_div_of_lt (by exact_mod_cast (show 0 < j - 1 by omega))
        (by exact_mod_cast (show j - 1 < j by omega))
    have hxle : ch5Dist U x < (((j - 1 : ℕ) : ℝ))⁻¹ := lt_of_le_of_lt hdj hlt
    have hnot : x ∉ closure (ch5Ui U (j - 2)) := by
      intro hcl
      have hge : (((j - 2 + 1 : ℕ) : ℝ))⁻¹ ≤ ch5Dist U x :=
        ch5Ui_closure_subset_dist (j - 2) hcl
      have hsub : j - 2 + 1 = j - 1 := by omega
      rw [hsub] at hge
      linarith
    refine Set.mem_iUnion.mpr ⟨j - 2, ?_⟩
    rw [show j - 2 = (j - 3) + 1 by omega, mem_ch5V_succ]
    rw [show j - 3 + 3 = j by omega, show j - 3 + 1 = j - 2 by omega]
    exact ⟨hj, hnot⟩

/-- 行 706--719：`{V_i}` 在 `U` 中局部有限。 -/
theorem ch5V_locallyFinite {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (hne : (Uᶜ).Nonempty) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ∃ (I : Finset ℕ) (W' : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen W' ∧ x ∈ W' ∧ W' ⊆ U ∧ ∀ i ∉ I, Disjoint W' (ch5V U i) := by
  classical
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hUo x hx
  set r : ℝ := ρ / 2 with hrdef
  have hr : 0 < r := by positivity
  have hbrU : Metric.ball x r ⊆ U := (Metric.ball_subset_ball (by linarith)).trans hball
  have hKsub : Metric.closedBall x r ⊆ U := by
    intro z hz
    apply hball
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hz
    linarith
  have hK : IsCompact (Metric.closedBall x r) := isCompact_closedBall x r
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open hUo hKsub
  have hdist : ∀ y ∈ Metric.closedBall x r, δ ≤ ch5Dist U y := by
    intro y hy
    by_contra h
    have hlt : ch5Dist U y < δ := lt_of_not_ge h
    obtain ⟨z, hz, hzy⟩ := (Metric.infDist_lt_iff hne).mp hlt
    rw [dist_comm] at hzy
    have hzc : z ∈ Metric.cthickening δ (Metric.closedBall x r) :=
      Metric.mem_cthickening_of_dist_le z y δ _ hy (le_of_lt hzy)
    exact hz (hδK hzc)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨Finset.range (m + 2), Metric.ball x r, Metric.isOpen_ball,
    Metric.mem_ball_self hr, hbrU, ?_⟩
  intro i hi
  rw [Set.disjoint_left]
  intro y hyB hyV
  have hi' : m + 2 ≤ i := by
    by_contra h
    exact hi (Finset.mem_range.mpr (by omega))
  have hyK : y ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall]
    rw [Metric.mem_ball] at hyB
    linarith
  cases i with
  | zero => exact absurd (Finset.mem_range.mpr (by omega : 0 < m + 2)) hi
  | succ n =>
    refine absurd (hdist y hyK) (not_le.mpr ?_)
    rw [mem_ch5V_succ] at hyV
    have hle : ch5Dist U y ≤ (((n + 2 : ℕ) : ℝ))⁻¹ := by
      by_contra h
      exact hyV.2 (subset_closure ⟨hyV.1.1, lt_of_not_ge h⟩)
    have hinv : (((n + 2 : ℕ) : ℝ))⁻¹ ≤ (((m + 1 : ℕ) : ℝ))⁻¹ := by
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : m + 1 ≤ n + 2))
    have hδ' : (((m + 1 : ℕ) : ℝ))⁻¹ < δ := by
      have hcast : (((m + 1 : ℕ) : ℝ))⁻¹ = 1 / ((m : ℝ) + 1) := by
        rw [← one_div]; push_cast; ring
      rw [hcast]; exact hm
    linarith


/-! ## 二、局部多指标 Leibniz（笔记 `theorem:ch05-弱导数性质` (4) 的局部化）

笔记 Step 2 要用 `D^α(ζ_i u) = Σ_{β≤α} binom(α,β) D^βζ_i D^{α-β}u`
（行 756--762）。全空间版本是 `hasWeakDerivMulti_leib`；这里把它的两个假设
（`V` 的全局局部可积性、全局弱导数链）换成**在开集 `U` 上**的对应物，
结论仍是全空间弱导数（因为 `θ` 紧支撑于 `U`）。 -/

/-- **局部版单步求导**：`D_i(leib θ J is) = leib θ J (i :: is)`（弱导数意义）。 -/
theorem ext_hasWeakDeriv_leib_local {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {J : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hJLI : ∀ t, LocallyIntegrableOn (J t) U volume)
    {k : ℕ} (hJstep : ∀ (t : MultiIndex n) (i : Fin n),
      (i :: t).length ≤ k → extHasWeakDerivOn (J t) (J (i :: t)) U i)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθcd : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ U)
    (i : Fin n) (is : MultiIndex n) (his : is.length + 1 ≤ k) :
    HasWeakDeriv (leib θ J is) (leib θ J (i :: is)) i := by
  rw [leib_cons]
  have hterm : ∀ σ : Mask is, HasWeakDeriv
      (fun x => iterDeriv θ (subIdx is σ) x * J (subIdx is (cmask σ)) x)
      (fun x => iterDeriv θ (i :: subIdx is σ) x * J (subIdx is (cmask σ)) x
        + iterDeriv θ (subIdx is σ) x * J (i :: subIdx is (cmask σ)) x) i := by
    intro σ
    have hsize : (subIdx is (cmask σ)).length ≤ is.length := subIdx_length_le is _
    have hstep : extHasWeakDerivOn (J (subIdx is (cmask σ)))
        (J (i :: subIdx is (cmask σ))) U i := by
      apply hJstep
      simp only [List.length_cons]
      omega
    have hwcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv θ (subIdx is σ)) :=
      contDiff_iterDeriv hθcd _
    have hws : tsupport (iterDeriv θ (subIdx is σ)) ⊆ U :=
      (tsupport_iterDeriv_subset _).trans hθs
    have hmain := extHasWeakDerivOn.hasWeakDeriv_mul hUo (hJLI _) (hJLI _) hstep hwcd hws
    have heq : (fun x => iterDeriv θ (i :: subIdx is σ) x * J (subIdx is (cmask σ)) x
        + iterDeriv θ (subIdx is σ) x * J (i :: subIdx is (cmask σ)) x)
        = fun x => iterDeriv θ (subIdx is σ) x * J (i :: subIdx is (cmask σ)) x
          + (fderiv ℝ (iterDeriv θ (subIdx is σ)) x) (EuclideanSpace.single i 1)
            * J (subIdx is (cmask σ)) x := by
      funext x
      rw [iterDeriv_cons, add_comm]
    rw [heq]
    exact hmain
  exact hasWeakDeriv_finset_sum (s := (Finset.univ : Finset (Mask is)))
    (U := fun σ x => iterDeriv θ (subIdx is σ) x * J (subIdx is (cmask σ)) x)
    (G := fun σ x => iterDeriv θ (i :: subIdx is σ) x * J (subIdx is (cmask σ)) x
      + iterDeriv θ (subIdx is σ) x * J (i :: subIdx is (cmask σ)) x)
    (fun σ _ => hterm σ)

/-- **局部版多指标 Leibniz**。 -/
theorem ext_hasWeakDerivMulti_leib_local {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {J : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hJLI : ∀ t, LocallyIntegrableOn (J t) U volume)
    {k : ℕ} (hJstep : ∀ (t : MultiIndex n) (i : Fin n),
      (i :: t).length ≤ k → extHasWeakDerivOn (J t) (J (i :: t)) U i)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθcd : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ U) :
    ∀ is : MultiIndex n, is.length ≤ k →
      HasWeakDerivMulti (fun x => θ x * J [] x) is (leib θ J is) := by
  intro is
  induction is with
  | nil =>
    intro _
    rw [leib_nil]
    exact hasWeakDerivMulti_nil _
  | cons i is ih =>
    intro hle
    have hlen : is.length ≤ k := by simp only [List.length_cons] at hle; omega
    have hlen' : is.length + 1 ≤ k := hle
    exact ⟨leib θ J is, ih hlen,
      ext_hasWeakDeriv_leib_local hUo hJLI hJstep hθcd hθc hθs i is hlen'⟩

/-- 射流各阶（包括 `|t| > k` 的垃圾值）在 `U` 上 `L^p`。 -/
theorem extWkpJetOf_memLp {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p k U u) (t : MultiIndex n) :
    MemLp ((extWkpJetOf hu).jet t) p (volume.restrict U) := by
  by_cases ht : t.length ≤ k
  · exact (extWkpJetOf hu).memLp t ht
  · have hzero : (extWkpJetOf hu).jet t = 0 := by
      show (if his : t.length ≤ k then Classical.choose (hu t his) else 0) = 0
      rw [dite_eq_right ht]
    rw [hzero]
    exact MemLp.zero

/-- **Leibniz：`ζ u ∈ W^{k,p}(U)`**（笔记行 752--762）。

`ζ ∈ C_c^∞(U)`、`u ∈ W^{k,p}(U)`，则 `ζu ∈ W^{k,p}(U)`，且其各阶弱导数是
Leibniz 和 `leib ζ J`（`J` 是 `u` 的弱导数射流）。 -/
theorem extMemWkpOnLoc_mul_cutoff {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hUo : IsOpen U) (hp1 : 1 ≤ p)
    (hu : extMemWkpOnLoc p k U u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθcd : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ U) :
    extMemWkpOnLoc p k U (fun x => θ x * u x) := by
  classical
  set J := extWkpJetOf hu with hJdef
  have hJmem : ∀ t, MemLp (J.jet t) p (volume.restrict U) := fun t =>
    extWkpJetOf_memLp hu t
  have hJLI : ∀ t, LocallyIntegrableOn (J.jet t) U volume := fun t =>
    ext_locallyIntegrableOn_of_memLp_restrict hp1 (hJmem t)
  have hJstep : ∀ (t : MultiIndex n) (i : Fin n),
      (i :: t).length ≤ k → extHasWeakDerivOn (J.jet t) (J.jet (i :: t)) U i :=
    fun t i h => J.step t i h
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  intro is his
  have hglob : HasWeakDerivMulti (fun x => θ x * u x) is (leib θ J.jet is) := by
    have h := ext_hasWeakDerivMulti_leib_local hUo hJLI hJstep hθcd hθc hθs is his
    rwa [J.nil] at h
  refine ⟨leib θ J.jet is, extHasWeakDerivMultiOn.of_hasWeakDerivMulti hglob, ?_⟩
  exact (ms_memLp_leib hUo hp0 hθcd hθc hθs hJmem is).mono_measure Measure.restrict_le_self


/-! ## 三、局部有限级数：弱导数、光滑性、索引有限性 -/

/-- 局部弱导数对单步的级数封闭：只要求「对每个紧集 `K ⊆ U` 尾部一致为零」。 -/
theorem ext_hasWeakDeriv_tsum {U : Set (EuclideanSpace ℝ (Fin n))}
    {f g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hfg : ∀ j, HasWeakDeriv (f j) (g j) i)
    (hfinf : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U →
      ∃ m, ∀ j ≥ m, ∀ x ∈ K, f j x = 0)
    (hfing : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U →
      ∃ m, ∀ j ≥ m, ∀ x ∈ K, g j x = 0) :
    extHasWeakDerivOn (fun x => ∑' j, f j x) (fun x => ∑' j, g j x) U i := by
  classical
  intro φ hφ hc hsub
  have hK : IsCompact (tsupport φ) := hc
  obtain ⟨mf, hmf⟩ := hfinf (tsupport φ) hK hsub
  obtain ⟨mg, hmg⟩ := hfing (tsupport φ) hK hsub
  set M : ℕ := max mf mg with hMdef
  have hMf : ∀ j ≥ M, ∀ x ∈ tsupport φ, f j x = 0 :=
    fun j hj x hx => hmf j (le_trans (le_max_left _ _) hj) x hx
  have hMg : ∀ j ≥ M, ∀ x ∈ tsupport φ, g j x = 0 :=
    fun j hj x hx => hmg j (le_trans (le_max_right _ _) hj) x hx
  have htsf : ∀ x ∈ tsupport φ, (∑' j, f j x) = ∑ j ∈ Finset.range M, f j x := by
    intro x hx
    exact tsum_eq_sum (s := Finset.range M) fun j hj => by
      simp only [Finset.mem_range, not_lt] at hj
      exact hMf j hj x hx
  have htsg : ∀ x ∈ tsupport φ, (∑' j, g j x) = ∑ j ∈ Finset.range M, g j x := by
    intro x hx
    exact tsum_eq_sum (s := Finset.range M) fun j hj => by
      simp only [Finset.mem_range, not_lt] at hj
      exact hMg j hj x hx
  have hcongr1 : ∫ x, (∑' j, f j x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x, (∑ j ∈ Finset.range M, f j x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · simp only [htsf x hx]
    · have hz : (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
        rw [approx_fderiv_eq_zero_of_notMem_tsupport hx, ContinuousLinearMap.zero_apply]
      simp only [hz, mul_zero]
  have hcongr2 : ∫ x, (∑' j, g j x) * φ x
      = ∫ x, (∑ j ∈ Finset.range M, g j x) * φ x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · simp only [htsg x hx]
    · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [hz, mul_zero]
  have hstep : HasWeakDeriv (fun x => ∑ j ∈ Finset.range M, f j x)
      (fun x => ∑ j ∈ Finset.range M, g j x) i :=
    hasWeakDeriv_finset_sum (Finset.range M) (U := f) (G := g) (fun j _ => hfg j)
  have hmain := hstep.integral_eq_neg hφ hc
  rw [hcongr1, hcongr2]
  exact hmain

/-- 局部弱导数的多指标级数版本。 -/
theorem ext_hasWeakDerivMulti_tsum {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {G : ℕ → MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hnil : ∀ j, G j [] = f j)
    (hstep : ∀ (j : ℕ) (t : MultiIndex n) (i : Fin n),
      HasWeakDeriv (G j t) (G j (i :: t)) i)
    (hfin : ∀ (t : MultiIndex n) (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K → K ⊆ U →
      ∃ m, ∀ j ≥ m, ∀ x ∈ K, G j t x = 0) :
    ∀ is : MultiIndex n, extHasWeakDerivMultiOn (fun x => ∑' j, f j x) is
      (fun x => ∑' j, G j is x) U := by
  intro is
  induction is with
  | nil =>
      change (fun x => ∑' j, G j [] x) = (fun x => ∑' j, f j x)
      funext x
      simp only [hnil]
  | cons i is ih =>
      exact ⟨fun x => ∑' j, G j is x, ih,
        ext_hasWeakDeriv_tsum (fun j => hstep j is i) (hfin is) (hfin (i :: is))⟩

/-- **索引有限性**：局部有限的覆盖族，在紧集上只有有界多个成员相交。 -/
theorem exists_index_bound_of_locallyFinite {U : Set (EuclideanSpace ℝ (Fin n))}
    {W : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hloc : ∀ x ∈ U, ∃ (I : Finset ℕ) (W' : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen W' ∧ x ∈ W' ∧ W' ⊆ U ∧ ∀ i ∉ I, Disjoint W' (W i))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ m, ∀ i ≥ m, ∀ x ∈ K, x ∉ W i := by
  classical
  choose I W' hW'o hxW' hW'U hdisj using hloc
  have hcov : K ⊆ ⋃ x : ↥K, W' x.1 (hKU x.2) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxW' y (hKU hy)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : ↥K => W' x.1 (hKU x.2))
    (fun x => hW'o x.1 (hKU x.2)) hcov
  refine ⟨t.sup (fun x : ↥K => (I x.1 (hKU x.2)).sup id) + 1, ?_⟩
  intro i hi x hxK hxW
  obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (ht hxK)
  have hyI : i ∈ I y.1 (hKU y.2) := by
    by_contra h
    exact Set.disjoint_left.mp (hdisj y.1 (hKU y.2) i h) hxy hxW
  have hle1 : i ≤ (I y.1 (hKU y.2)).sup id := Finset.le_sup (f := id) hyI
  have hle2 : (I y.1 (hKU y.2)).sup id ≤ t.sup (fun x : ↥K => (I x.1 (hKU x.2)).sup id) :=
    Finset.le_sup (f := fun x : ↥K => (I x.1 (hKU x.2)).sup id) hyt
  omega


/-! ## 五、`{W_i}` 的局部有限性与级数的光滑性 -/

/-- 行 706--719（对 `W` 的版本）：`{W_i}` 在 `U` 中局部有限。 -/
theorem ch5W_locallyFinite {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (hne : (Uᶜ).Nonempty) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ∃ (I : Finset ℕ) (W' : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen W' ∧ x ∈ W' ∧ W' ⊆ U ∧ ∀ i ∉ I, Disjoint W' (ch5W U i) := by
  classical
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hUo x hx
  set r : ℝ := ρ / 2 with hrdef
  have hr : 0 < r := by positivity
  have hbrU : Metric.ball x r ⊆ U := (Metric.ball_subset_ball (by linarith)).trans hball
  have hKsub : Metric.closedBall x r ⊆ U := by
    intro z hz
    apply hball
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hz
    linarith
  have hK : IsCompact (Metric.closedBall x r) := isCompact_closedBall x r
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open hUo hKsub
  have hdist : ∀ y ∈ Metric.closedBall x r, δ ≤ ch5Dist U y := by
    intro y hy
    by_contra h
    have hlt : ch5Dist U y < δ := lt_of_not_ge h
    obtain ⟨z, hz, hzy⟩ := (Metric.infDist_lt_iff hne).mp hlt
    rw [dist_comm] at hzy
    have hzc : z ∈ Metric.cthickening δ (Metric.closedBall x r) :=
      Metric.mem_cthickening_of_dist_le z y δ _ hy (le_of_lt hzy)
    exact hz (hδK hzc)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨Finset.range (m + 2), Metric.ball x r, Metric.isOpen_ball,
    Metric.mem_ball_self hr, hbrU, ?_⟩
  intro i hi
  rw [Set.disjoint_left]
  intro y hyB hyW
  have hi' : m + 2 ≤ i := by
    by_contra h
    exact hi (Finset.mem_range.mpr (by omega))
  have hyK : y ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall]
    rw [Metric.mem_ball] at hyB
    linarith
  cases i with
  | zero => exact absurd (Finset.mem_range.mpr (by omega : 0 < m + 2)) hi
  | succ n =>
    refine absurd (hdist y hyK) (not_le.mpr ?_)
    rw [mem_ch5W_succ] at hyW
    have hle : ch5Dist U y ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := by
      by_contra h
      exact hyW.2 (subset_closure ⟨hyW.1.1, lt_of_not_ge h⟩)
    have hinv : (((n + 1 : ℕ) : ℝ))⁻¹ ≤ (((m + 1 : ℕ) : ℝ))⁻¹ := by
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : m + 1 ≤ n + 1))
    have hδ' : (((m + 1 : ℕ) : ℝ))⁻¹ < δ := by
      have hcast : (((m + 1 : ℕ) : ℝ))⁻¹ = 1 / ((m : ℝ) + 1) := by
        rw [← one_div]; push_cast; ring
      rw [hcast]; exact hm
    linarith

/-- 局部有限的 `C^∞` 级数在 `U` 上光滑。 -/
theorem ext_contDiffOn_tsum {U : Set (EuclideanSpace ℝ (Fin n))}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ∀ j, ContDiff ℝ (↑(⊤ : ℕ∞)) (φ j))
    {W : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hW : ∀ j, tsupport (φ j) ⊆ W j)
    (hloc : ∀ x ∈ U, ∃ (I : Finset ℕ) (W' : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen W' ∧ x ∈ W' ∧ W' ⊆ U ∧ ∀ i ∉ I, Disjoint W' (W i)) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x => ∑' j, φ j x) U := by
  intro x hx
  obtain ⟨I, W', hW'o, hxW', hW'U, hdisj⟩ := hloc x hx
  have heq : (fun y => ∑' j, φ j y) =ᶠ[𝓝 x] (fun y => ∑ j ∈ I, φ j y) := by
    filter_upwards [hW'o.mem_nhds hxW'] with y hy
    rw [tsum_eq_sum (L := SummationFilter.unconditional ℕ) (s := I) (fun j hj => ?_)]
    have hyW : y ∉ W j := by
      by_contra h
      exact Set.disjoint_left.mp (hdisj j hj) hy h
    exact Function.notMem_support.mp fun h => hyW (hW j (subset_closure h))
  exact ((ContDiff.sum (fun j _ => hφ j)).contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt

/-- 局部有限的 `C^∞` 级数的 `iterDeriv` 等于级数的 `iterDeriv`。 -/
theorem ext_iterDeriv_tsum {U : Set (EuclideanSpace ℝ (Fin n))}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ∀ j, ContDiff ℝ (↑(⊤ : ℕ∞)) (φ j))
    {W : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hW : ∀ j, tsupport (φ j) ⊆ W j)
    (hloc : ∀ x ∈ U, ∃ (I : Finset ℕ) (W' : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen W' ∧ x ∈ W' ∧ W' ⊆ U ∧ ∀ i ∉ I, Disjoint W' (W i))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (α : MultiIndex n) :
    iterDeriv (fun y => ∑' j, φ j y) α x = ∑' j, iterDeriv (φ j) α x := by
  obtain ⟨I, W', hW'o, hxW', hW'U, hdisj⟩ := hloc x hx
  have heq : (fun y => ∑' j, φ j y) =ᶠ[𝓝 x] (fun y => ∑ j ∈ I, φ j y) := by
    filter_upwards [hW'o.mem_nhds hxW'] with y hy
    rw [tsum_eq_sum (L := SummationFilter.unconditional ℕ) (s := I) (fun j hj => ?_)]
    have hyW : y ∉ W j := by
      by_contra h
      exact Set.disjoint_left.mp (hdisj j hj) hy h
    exact Function.notMem_support.mp fun h => hyW (hW j (subset_closure h))
  have h1 := ms_iterDeriv_congr heq α
  rw [h1, ms_iterDeriv_finset_sum I (fun j _ => hφ j) α]
  rw [tsum_eq_sum (L := SummationFilter.unconditional ℕ) (s := I) (fun j hj => ?_)]
  have hzero : φ j =ᶠ[𝓝 x] 0 := by
    filter_upwards [hW'o.mem_nhds hxW'] with y hy
    have hyW : y ∉ W j := by
      by_contra h
      exact Set.disjoint_left.mp (hdisj j hj) hy h
    exact Function.notMem_support.mp fun h => hyW (hW j (subset_closure h))
  exact (iterDeriv_eventuallyEq_zero (φ j) α hzero).eq_of_nhds

/-- 零函数有任意阶零弱导数。 -/
theorem ext_hasWeakDerivMulti_zero (is : MultiIndex n) :
    HasWeakDerivMulti (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) is
      (fun _ => 0) := by
  induction is with
  | nil => rfl
  | cons i is ih => exact ⟨fun _ => 0, ih, hasWeakDeriv_const 0 i⟩

/-- 有限和的迭代弱导数。 -/
theorem hasWeakDerivMulti_finset_sum {ι : Type*} (s : Finset ι)
    {f g : ι → EuclideanSpace ℝ (Fin n) → ℝ} {is : MultiIndex n}
    (h : ∀ j ∈ s, HasWeakDerivMulti (f j) is (g j)) :
    HasWeakDerivMulti (fun x => ∑ j ∈ s, f j x) is (fun x => ∑ j ∈ s, g j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hf0 : (fun x => ∑ j ∈ (∅ : Finset ι), f j x) = (fun _ => (0 : ℝ)) := by
        funext x; simp
      have hg0 : (fun x => ∑ j ∈ (∅ : Finset ι), g j x) = (fun _ => (0 : ℝ)) := by
        funext x; simp
      rw [hf0, hg0]
      exact ext_hasWeakDerivMulti_zero is
  | insert a s ha ih =>
      have ha' : HasWeakDerivMulti (f a) is (g a) := h a (Finset.mem_insert_self a s)
      have hs' : ∀ j ∈ s, HasWeakDerivMulti (f j) is (g j) :=
        fun j hj => h j (Finset.mem_insert_of_mem hj)
      have hsum := ha'.add (ih hs')
      have hf : (fun x => ∑ j ∈ insert a s, f j x)
          = (f a + fun x => ∑ j ∈ s, f j x) := by
        funext x; rw [Finset.sum_insert ha]; rfl
      have hg : (fun x => ∑ j ∈ insert a s, g j x)
          = (g a + fun x => ∑ j ∈ s, g j x) := by
        funext x; rw [Finset.sum_insert ha]; rfl
      rw [hf, hg]
      exact hsum


/-- `ContDiffOn` 的迭代导数仍 `ContDiffOn`。 -/
theorem ext_contDiffOn_iterDeriv {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f U)
    (is : MultiIndex n) : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (iterDeriv f is) U := by
  intro x hx
  induction is with
  | nil => simpa using hf x hx
  | cons i is ih =>
      rw [iterDeriv_cons]
      have h1 : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (iterDeriv f is) x :=
        ih.contDiffAt (hUo.mem_nhds hx)
      exact ((h1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const).contDiffWithinAt

/-- **光滑函数的经典导数是它的局部弱导数**（单步，开集上）。

对 `f ∈ C^∞(U)`，沿 `i` 的经典偏导数是 `f` 在 `U` 上的局部弱导数。 -/
theorem ext_hasWeakDerivOn_iterDeriv {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f U) (i : Fin n) :
    extHasWeakDerivOn f (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) U i := by
  classical
  intro φ hφ hc hsub
  obtain ⟨V, hVo, hKV, hclV, χ, hχcd, hχc, hχts, hχ0, hχ1, hχeq⟩ :=
    exists_smoothPartitionOfUnity_compact hUo hc.isCompact hsub
  have hVU : V ⊆ U := subset_closure.trans hclV
  have hχf : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => χ x * f x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hxU : x ∈ U := hχts hx
      exact hχcd.contDiffAt.mul (hf.contDiffAt (hUo.mem_nhds hxU))
    · have hzero : (fun y => χ y * f y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
        have hy0 : χ y = 0 := by
          by_contra h
          exact hy (subset_closure (Function.mem_support.mpr h))
        simp [hy0]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hpt : ∀ x, (fderiv ℝ (fun y => χ y * f y) x) (EuclideanSpace.single i 1)
      = χ x * ((fderiv ℝ f x) (EuclideanSpace.single i 1))
        + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * f x := by
    intro x
    by_cases hx : x ∈ U
    · have hχd : DifferentiableAt ℝ χ x := hχcd.differentiable (by simp) |>.differentiableAt
      have hfd : DifferentiableAt ℝ f x :=
        (hf.differentiableOn (by simp : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).differentiableAt (hUo.mem_nhds hx)
      change (fderiv ℝ (fun y => χ y * f y) x) (EuclideanSpace.single i 1)
        = χ x * ((fderiv ℝ f x) (EuclideanSpace.single i 1))
          + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * f x
      rw [fderiv_fun_mul hχd hfd]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    · have hx' : x ∉ tsupport χ := fun h => hx (hχts h)
      have hopen : (tsupport χ)ᶜ ∈ 𝓝 x := (isClosed_tsupport χ).isOpen_compl.mem_nhds hx'
      have hzeroχ : χ =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen] with y hy
        by_contra h
        exact hy (subset_closure (Function.mem_support.mpr h))
      have hzerof : (fun y => χ y * f y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hzeroχ] with y hy
        simp [hy]
      change (fderiv ℝ (fun y => χ y * f y) x) (EuclideanSpace.single i 1)
        = χ x * ((fderiv ℝ f x) (EuclideanSpace.single i 1))
          + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * f x
      have hχx : χ x = 0 := hzeroχ.eq_of_nhds
      have hdχ : fderiv ℝ χ x = 0 := ext_fderiv_eq_zero_of_eventuallyEq_const hzeroχ
      rw [hzerof.fderiv_eq, hdχ]
      simp [hχx]
  have hderiv : HasWeakDeriv (fun x => χ x * f x)
      (fun x => χ x * ((fderiv ℝ f x) (EuclideanSpace.single i 1))
        + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * f x) i :=
    HasWeakDeriv.congr (hasWeakDeriv_of_contDiff hχf i) (EventuallyEq.refl _ _)
      (Filter.Eventually.of_forall fun x => by
        change (fderiv ℝ (fun y => χ y * f y) x) (EuclideanSpace.single i 1)
          = χ x * ((fderiv ℝ f x) (EuclideanSpace.single i 1))
            + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * f x
        exact hpt x)
  have hI1 : ∫ x, f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x, (χ x * f x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0
    · simp [hx]
    · have hxK : x ∈ tsupport φ := by
        by_contra h
        exact hx (by rw [approx_fderiv_eq_zero_of_notMem_tsupport h,
          ContinuousLinearMap.zero_apply])
      rw [hχeq x (hKV hxK), one_mul]
  have hI2 : ∫ x, (χ x * ((fderiv ℝ f x) (EuclideanSpace.single i 1))
        + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * f x) * φ x
      = ∫ x, ((fderiv ℝ f x) (EuclideanSpace.single i 1)) * φ x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : φ x = 0
    · simp [hx]
    · have hxK : x ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hx)
      have hxV : x ∈ V := hKV hxK
      have hχx : χ x = 1 := hχeq x hxV
      have hdχ : (fderiv ℝ χ x) (EuclideanSpace.single i 1) = 0 := by
        have hloc : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
          filter_upwards [hVo.mem_nhds hxV] with y hy
          exact hχeq y hy
        rw [hloc.fderiv_eq]
        simp
      rw [hχx, hdχ, one_mul, zero_mul, add_zero, mul_comm]
  have hmain : ∫ x, (χ x * f x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = -∫ x, iterDeriv (fun y => χ y * f y) [i] x * φ x :=
    (hasWeakDeriv_of_contDiff hχf i).integral_eq_neg hφ hc
  have hcongr : ∫ x, iterDeriv (fun y => χ y * f y) [i] x * φ x
      = ∫ x, (χ x * ((fderiv ℝ f x) (EuclideanSpace.single i 1))
        + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * f x) * φ x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [show iterDeriv (fun y => χ y * f y) [i] x
        = (fderiv ℝ (fun y => χ y * f y) x) (EuclideanSpace.single i 1) from rfl]
    rw [hpt x]
  rw [hI1, hmain, hcongr, hI2]

/-- **光滑函数的经典导数是它的局部弱导数**（多指标形式）。 -/
theorem ext_hasWeakDerivMultiOn_iterDeriv {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f U) :
    ∀ is : MultiIndex n, extHasWeakDerivMultiOn f is (iterDeriv f is) U := by
  intro is
  induction is with
  | nil => rfl
  | cons i is ih =>
      exact ⟨iterDeriv f is, ih,
        ext_hasWeakDerivOn_iterDeriv hUo (ext_contDiffOn_iterDeriv hUo hf is) i⟩

/-- **`C^∞(U)` 且各阶导数在 `L^p(U)` 中 ⟹ `∈ W^{k,p}(U)`**。 -/
theorem extMemWkpOnLoc_of_contDiffOn {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f U)
    (hmem : ∀ (α : MultiIndex n), α.length ≤ k →
      MemLp (iterDeriv f α) p (volume.restrict U)) :
    extMemWkpOnLoc p k U f :=
  fun α hα => ⟨iterDeriv f α, ext_hasWeakDerivMultiOn_iterDeriv hUo hf α, hmem α hα⟩

/-! ## 六、Meyers–Serrin 整体逼近定理（笔记行 639--918） -/

/-- **光滑函数的整体逼近定理**（`theorem:ch05-光滑函数的整体逼近定理`，行 639--918）。

设 `U ⊆ ℝⁿ` 有界开、`u ∈ W^{k,p}(U)`（`1 ≤ p < ∞`）。则存在 `u_m ∈ C^∞(U) ∩ W^{k,p}(U)`
使 `u_m → u` 于 `W^{k,p}(U)` 中。

证明按笔记七步（本文件各节）：
Step 1 `U_i` 穷竭与 `V_i, W_i`（第一节）；单位分解（`S03b`）；
Step 2 逐片 Leibniz（第二节）与磨光（`exists_testFunction_approx_of_hasCompactSupport_subset`）；
Step 3 级数求和、局部有限性与误差级数。 -/
theorem theorem_ch05_approx_global
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {k : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p k U u) :
    ∃ u_m : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, ContDiffOn ℝ (↑(⊤ : ℕ∞)) (u_m m) U) ∧
      (∀ m, extMemWkpOnLoc p k U (u_m m)) ∧
      ∀ (α : MultiIndex n), α.length ≤ k →
        Filter.Tendsto
          (fun m => eLpNorm (fun x => iterDeriv (u_m m) α x - (extWkpJetOf hu).jet α x) p
            (volume.restrict U)) Filter.atTop (nhds 0) := by
  classical
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · -- ── 退化情形 `n = 0`：只有 `α = []`
    subst hn0
    refine ⟨fun _ => u, ?_, ?_, ?_⟩
    · intro m
      have hconst : u = fun _ => u 0 := by
        funext x
        rw [Subsingleton.elim x 0]
      rw [hconst]
      exact contDiffOn_const
    · intro m; exact hu
    · intro α hα
      have hnil : α = [] := by
        cases α with
        | nil => rfl
        | cons i _ => exact absurd i.isLt (by simp)
      subst hnil
      have hJu : (extWkpJetOf hu).jet [] = u := (extWkpJetOf hu).nil
      rw [hJu]
      have hfun : (fun m : ℕ => eLpNorm (fun x => iterDeriv ((fun _ => u) m) [] x - u x) p
          (volume.restrict U)) = (fun _ => (0 : ℝ≥0∞)) := by
        funext m
        simp
      rw [hfun]
      exact tendsto_const_nhds
  · -- ── 主情形 `n ≥ 1`
    have hne : (Uᶜ).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hUuniv : U = Set.univ := by
        ext x
        simp only [Set.mem_univ, iff_true]
        by_contra hx
        have hx' : x ∈ Uᶜ := hx
        rw [h] at hx'
        exact hx'
      have hb : Bornology.IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
        hUuniv ▸ hUb
      obtain ⟨C, hC⟩ := hb.exists_norm_le
      let i : Fin n := ⟨0, hn⟩
      have hpt := hC (EuclideanSpace.single i (|C| + 1)) (Set.mem_univ _)
      have hnorm : ‖EuclideanSpace.single i (|C| + 1)‖ = |C| + 1 := by
        rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos]
        positivity
      rw [hnorm] at hpt
      linarith [le_abs_self C]
    -- Step 1：单位分解（`S03b` 的引理）+ `u = Σ ζ_i u`
    obtain ⟨ζ, hζcd, hζc, hζtsV, hζ0, hζ1, hζsum, -⟩ :=
      exists_smoothPartitionOfUnity_locallyFinite (n := n) (U := U) (V := ch5V U) hUo
        (fun i => isOpen_ch5V hUo i)
        (fun i => (isCompact_closure_ch5W hUb i).of_isClosed_subset isClosed_closure
          (closure_mono (ch5V_subset_ch5W U i)))
        (fun i => (closure_ch5V_subset_ch5W U i).trans (ch5W_subset_U U i))
        (subset_iUnion_ch5V hUo hne)
        (fun i => Set.Nonempty.mono (s := Uᶜ) (t := (ch5V U i)ᶜ)
          (fun x hx hxV => hx ((ch5V_subset_ch5Ui U i).trans (ch5Ui_subset _) hxV)) hne)
        (fun x hx => ch5V_locallyFinite hUo hne hx)
    have hζVU : ∀ i, tsupport (ζ i) ⊆ U :=
      fun i => (hζtsV i).trans ((ch5V_subset_ch5Ui U i).trans (ch5Ui_subset _))
    set J := extWkpJetOf hu with hJdef
    have hJmem : ∀ t, MemLp (J.jet t) p (volume.restrict U) := fun t => extWkpJetOf_memLp hu t
    have hJLI : ∀ t, LocallyIntegrableOn (J.jet t) U volume :=
      fun t => ext_locallyIntegrableOn_of_memLp_restrict hp1 (hJmem t)
    have hJstep : ∀ (t : MultiIndex n) (i : Fin n),
        (i :: t).length ≤ k → extHasWeakDerivOn (J.jet t) (J.jet (i :: t)) U i :=
      fun t i h => J.step t i h
    set F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun i x => ζ i x * u x with hFdef
    set G : ℕ → MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun i α x => leib (ζ i) J.jet α x with hGdef
    have hGderiv : ∀ (i : ℕ) (α : MultiIndex n), α.length ≤ k →
        HasWeakDerivMulti (F i) α (G i α) := by
      intro i α hα
      have h := ext_hasWeakDerivMulti_leib_local hUo hJLI hJstep (hζcd i) (hζc i) (hζVU i) α hα
      rwa [J.nil] at h
    have hGmem : ∀ (i : ℕ) (α : MultiIndex n), α.length ≤ k → MemLp (G i α) p volume :=
      fun i α _ => ms_memLp_leib hUo (ne_of_gt (lt_of_lt_of_le zero_lt_one hp1))
        (hζcd i) (hζc i) (hζVU i) hJmem α
    have hFmem : ∀ i, extMemWkpOnLoc p k U (F i) := fun i =>
      extMemWkpOnLoc_mul_cutoff hUo hp1 hu (hζcd i) (hζc i) (hζVU i)
    have hFsum : ∀ x ∈ U, (∑' i, F i x) = u x := by
      intro x hx
      obtain ⟨I, W', hW'o, hxW', hW'U, hdisj⟩ := ch5V_locallyFinite hUo hne hx
      have hζzero : ∀ i ∉ I, ζ i x = 0 := by
        intro i hi
        have hxV : x ∉ ch5V U i := by
          by_contra h
          exact Set.disjoint_left.mp (hdisj i hi) hxW' h
        exact Function.notMem_support.mp fun h => hxV (hζtsV i (subset_closure h))
      have hζs : ∑' i, ζ i x = 1 := hζsum x hx
      calc ∑' i, F i x = ∑ i ∈ I, ζ i x * u x := by
            rw [tsum_eq_sum (L := SummationFilter.unconditional ℕ) (s := I) (fun i hi => by
              simp only [hFdef, hζzero i hi, zero_mul])]
        _ = (∑ i ∈ I, ζ i x) * u x := (Finset.sum_mul ..).symm
        _ = (∑' i, ζ i x) * u x := by
            rw [tsum_eq_sum (L := SummationFilter.unconditional ℕ) (s := I) (fun i hi => hζzero i hi)]
        _ = u x := by rw [hζs, one_mul]
    -- Step 2：`J_α = Σ_i G_{i,α}` a.e. 于 `U`
    have hJeq : ∀ α : MultiIndex n, α.length ≤ k →
        (fun x => J.jet α x) =ᵐ[volume.restrict U] (fun x => ∑' i, G i α x) := by
      intro α hα
      have hper : ∀ m : ℕ,
          (fun x => ∑' i, G i α x) =ᵐ[volume.restrict (ch5Ui U m)] (fun x => J.jet α x) := by
        intro m
        have hKUc : closure (ch5Ui U m) ⊆ U :=
          (ch5Ui_closure_subset m).trans (ch5Ui_subset _)
        have hKc : IsCompact (closure (ch5Ui U m)) :=
          Metric.isCompact_iff_isClosed_bounded.mpr
            ⟨isClosed_closure, hUb.subset hKUc⟩
        obtain ⟨M, hM⟩ := exists_index_bound_of_locallyFinite (W := ch5V U)
          (fun x hx => ch5V_locallyFinite hUo hne hx) hKc hKUc
        have hζzero : ∀ j ≥ M, ∀ x ∈ ch5Ui U m, ζ j x = 0 := by
          intro j hj x hx
          exact Function.notMem_support.mp fun h =>
            hM j hj x (subset_closure hx) (hζtsV j (subset_closure h))
        have hGzero : ∀ j ≥ M, ∀ x ∈ ch5Ui U m, G j α x = 0 := by
          intro j hj x hx
          have hsupp_sub : Function.support (ζ j) ⊆ (ch5Ui U m)ᶜ := fun y hy hyO =>
            hy (hζzero j hj y hyO)
          have hcl : tsupport (ζ j) ⊆ (ch5Ui U m)ᶜ :=
            closure_minimal hsupp_sub (isOpen_ch5Ui hUo m).isClosed_compl
          have hxnot : x ∉ tsupport (G j α) := fun hc => hcl (tsupport_leib_subset α hc) hx
          exact Function.notMem_support.mp fun h => hxnot (subset_closure h)
        -- 有限和 `H = Σ_{j<M} F_j`：弱导数与 `u` 相同（在 `O_m` 上）
        have hHderiv : HasWeakDerivMulti (fun x => ∑ j ∈ Finset.range M, F j x) α
            (fun x => ∑ j ∈ Finset.range M, G j α x) :=
          hasWeakDerivMulti_finset_sum _ (fun j _ => hGderiv j α hα)
        have hLI1 : LocallyIntegrableOn (fun x => ∑ j ∈ Finset.range M, G j α x)
            (ch5Ui U m) volume := by
          have h : ∀ j, LocallyIntegrableOn (G j α) U volume := fun j => by
            by_cases hj : α.length ≤ k
            · exact ext_locallyIntegrableOn_of_memLp_restrict hp1
                (MemLp.mono_measure Measure.restrict_le_self (hGmem j α hj))
            · exact absurd hα hj
          induction (Finset.range M) using Finset.induction_on with
          | empty =>
              simpa using (locallyIntegrableOn_zero :
                LocallyIntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ))
                  (ch5Ui U m) volume)
          | insert a s ha ih =>
              have h1 : LocallyIntegrableOn (G a α) (ch5Ui U m) volume :=
                (h a).mono_set (ch5Ui_subset m)
              have h2 : LocallyIntegrableOn (fun x => ∑ j ∈ s, G j α x) (ch5Ui U m) volume := ih
              have hsum : LocallyIntegrableOn
                  (fun x => G a α x + ∑ j ∈ s, G j α x) (ch5Ui U m) volume := h1.add h2
              have heq : (fun x => ∑ j ∈ insert a s, G j α x)
                  = (fun x => G a α x + ∑ j ∈ s, G j α x) := by
                funext x; rw [Finset.sum_insert ha]
              rwa [heq]
        have hLI2 : LocallyIntegrableOn (fun x => J.jet α x) (ch5Ui U m) volume :=
          (hJLI α).mono_set (ch5Ui_subset m)
        have hLI : LocallyIntegrableOn
            (fun x => (∑ j ∈ Finset.range M, G j α x) - J.jet α x) (ch5Ui U m) volume :=
          hLI1.sub hLI2
        have hzero : (fun x => (∑ j ∈ Finset.range M, G j α x) - J.jet α x)
            =ᵐ[volume.restrict (ch5Ui U m)] 0 := by
          refine ext_ae_eq_zero_of_forall_integral_mul_eq_zero (isOpen_ch5Ui hUo m) hLI ?_
          intro φ hφ hc hsub
          have hbp1 := extHasWeakDerivMultiOn.integral_byParts α
            (fun x => ∑ j ∈ Finset.range M, G j α x)
            (extHasWeakDerivMultiOn.of_hasWeakDerivMulti hHderiv) φ hφ hc hsub
          have hbp2 := extHasWeakDerivMultiOn.integral_byParts α (fun x => J.jet α x)
            ((J.toMultiOn α hα).mono (ch5Ui_subset m)) φ hφ hc hsub
          have hHsum : ∀ x ∈ ch5Ui U m, (∑ j ∈ Finset.range M, F j x) = u x := by
            intro x hx
            have hζs : ∑ j ∈ Finset.range M, ζ j x = 1 := by
              have h1 : ∑' j, ζ j x = 1 := hζsum x (ch5Ui_subset m hx)
              rw [← h1]
              exact (tsum_eq_sum (L := SummationFilter.unconditional ℕ)
                (s := Finset.range M) (fun j hj => by
                  simp only [Finset.mem_range, not_lt] at hj
                  exact hζzero j hj x hx)).symm
            calc ∑ j ∈ Finset.range M, F j x = (∑ j ∈ Finset.range M, ζ j x) * u x :=
                  (Finset.sum_mul ..).symm
              _ = u x := by rw [hζs, one_mul]
          have hfun : (fun x => (∑ j ∈ Finset.range M, F j x) * iterDeriv φ α.reverse x)
              = fun x => u x * iterDeriv φ α.reverse x := by
            funext x
            by_cases hx : iterDeriv φ α.reverse x = 0
            · simp [hx]
            · have hxK : x ∈ tsupport (iterDeriv φ α.reverse) :=
                subset_tsupport _ (Function.mem_support.mpr hx)
              have hxK' : x ∈ tsupport φ := tsupport_iterDeriv_subset α.reverse hxK
              rw [hHsum x (hsub hxK')]
          rw [hfun] at hbp1
          have hi1 : Integrable (fun x => (∑ j ∈ Finset.range M, G j α x) * φ x) :=
            ext_integrable_mul_of_locallyIntegrableOn hLI1 hφ hc hsub
          have hi2 : Integrable (fun x => J.jet α x * φ x) :=
            ext_integrable_mul_of_locallyIntegrableOn hLI2 hφ hc hsub
          have hpt : (fun x => ((∑ j ∈ Finset.range M, G j α x) - J.jet α x) * φ x)
              = fun x => (∑ j ∈ Finset.range M, G j α x) * φ x - J.jet α x * φ x := by
            funext x; ring
          rw [hpt, integral_sub hi1 hi2]
          have hs : (-1 : ℝ) ^ α.length ≠ 0 := pow_ne_zero _ (by norm_num)
          have hkey : (-1 : ℝ) ^ α.length * ∫ x, J.jet α x * φ x
              = (-1 : ℝ) ^ α.length * ∫ x, (∑ j ∈ Finset.range M, G j α x) * φ x := by
            rw [← hbp2, ← hbp1]
          exact sub_eq_zero.mpr (mul_left_cancel₀ hs hkey).symm
        have hfin : (fun x => ∑ j ∈ Finset.range M, G j α x)
            =ᵐ[volume.restrict (ch5Ui U m)] (fun x => J.jet α x) := by
          filter_upwards [hzero] with x hx
          exact sub_eq_zero.mp hx
        have heqtsum : (fun x => ∑' i, G i α x)
            =ᵐ[volume.restrict (ch5Ui U m)] (fun x => ∑ j ∈ Finset.range M, G j α x) := by
          rw [Filter.EventuallyEq, ae_restrict_iff' (isOpen_ch5Ui hUo m).measurableSet]
          filter_upwards with x hx
          exact tsum_eq_sum (L := SummationFilter.unconditional ℕ)
            (s := Finset.range M) (fun j hj => by
              simp only [Finset.mem_range, not_lt] at hj
              exact hGzero j hj x hx)
        exact heqtsum.trans hfin
      have hnull : ∀ m, ∀ᵐ x ∂volume, x ∈ ch5Ui U m → (∑' i, G i α x) = J.jet α x := by
        intro m
        have h := hper m
        rwa [Filter.EventuallyEq, ae_restrict_iff' (isOpen_ch5Ui hUo m).measurableSet] at h
      have hall : ∀ᵐ x ∂volume, ∀ m, (x ∈ ch5Ui U m → (∑' i, G i α x) = J.jet α x) :=
        MeasureTheory.ae_all_iff.mpr hnull
      rw [Filter.EventuallyEq, ae_restrict_iff' hUo.measurableSet]
      filter_upwards [hall] with x hx hxU
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (subset_iUnion_ch5Ui hUo hne hxU)
      exact (hx m hm).symm
    -- Step 3：逐片磨光
    have hpiece : ∀ (i : ℕ) (ε : ℝ), 0 < ε → ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
        TestFunction U φ ∧ tsupport φ ⊆ ch5W U i ∧
        ∀ α : MultiIndex n, α.length ≤ k →
          eLpNorm (fun x => iterDeriv φ α x - G i α x) p (volume.restrict U)
            ≤ ENNReal.ofReal ε := by
      intro i ε hε
      have hLIu : LocallyIntegrableOn u U volume := by
        have h := J.locallyIntegrableOn hp1 (is := []) (by simp)
        rwa [J.nil] at h
      have hFc : HasCompactSupport (F i) := (hζc i).mul_right
      have hFsub : tsupport (F i) ⊆ U := (tsupport_mul_subset_left).trans (hζVU i)
      have hFW : tsupport (F i) ⊆ ch5W U i :=
        (tsupport_mul_subset_left).trans ((hζtsV i).trans (ch5V_subset_ch5W U i))
      have hLI : LocallyIntegrable (F i) volume :=
        ext_locallyIntegrable_mul_of_locallyIntegrableOn hLIu (hζcd i) (hζVU i)
      have huMem : MemWkpOn p k U (F i) :=
        MemWkpOn.mono_set (Set.subset_univ U)
          (extMemWkpOnLoc.memWkpOn_of_hasCompactSupport hUo hp1 (hFmem i) hFc hFsub)
      have hMem : ∀ (α : MultiIndex n), α.length ≤ k → ∀ g,
          HasWeakDerivMulti (F i) α g → MemLp g p volume := by
        intro α hα g hg
        have hae : g =ᵐ[volume] G i α := HasWeakDerivMulti.ae_eq hg (hGderiv i α hα)
        exact MemLp.ae_eq hae.symm (hGmem i α hα)
      obtain ⟨φs, hφtest, hφts, hφconv⟩ :=
        exists_testFunction_approx_of_hasCompactSupport_subset hp1 hp hUo (isOpen_ch5W hUo i)
          hFc hFsub hFW hLI huMem hMem
      have hev : ∀ᶠ m in Filter.atTop, ∀ α ∈ listsUpTo (n := n) k,
          eLpNorm (fun x => iterDeriv (φs m) α x - G i α x) p (volume.restrict U)
            ≤ ENNReal.ofReal ε := by
        refine (eventually_all_finset _).mpr (fun α hα => ?_)
        have hαk : α.length ≤ k := mem_listsUpTo.mp hα
        obtain ⟨g, hg, htend⟩ := hφconv α hαk
        have hae : g =ᵐ[volume] G i α := HasWeakDerivMulti.ae_eq hg (hGderiv i α hαk)
        have htend' : Filter.Tendsto
            (fun m => eLpNorm (fun x => iterDeriv (φs m) α x - G i α x) p
              (volume.restrict U)) Filter.atTop (nhds 0) :=
          htend.congr' (Filter.Eventually.of_forall fun m =>
            eLpNorm_congr_ae (by
              filter_upwards [ae_mono Measure.restrict_le_self hae] with x hx
              rw [hx]))
        exact (ENNReal.tendsto_nhds_zero.mp htend') (ENNReal.ofReal ε)
          (ENNReal.ofReal_pos.mpr hε)
      obtain ⟨m, hm⟩ := hev.exists
      exact ⟨φs m, hφtest m, hφts m, fun α hα => hm α (mem_listsUpTo.mpr hα)⟩
    -- Step 4：级数求和与误差估计
    have hkey : ∀ δ : ℝ, 0 < δ → ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ (↑(⊤ : ℕ∞)) v U ∧ extMemWkpOnLoc p k U v ∧
        ∀ α : MultiIndex n, α.length ≤ k →
          eLpNorm (fun x => iterDeriv v α x - J.jet α x) p (volume.restrict U)
            ≤ ENNReal.ofReal δ := by
      intro δ hδ
      choose φ hφtest hφtsW hφerr using
        fun i => hpiece i (δ / 2 ^ (i + 1)) (by positivity)
      have hφcd : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (φ i) := fun i => (hφtest i).1
      have hlocW : ∀ x ∈ U, ∃ (I : Finset ℕ) (W' : Set (EuclideanSpace ℝ (Fin n))),
          IsOpen W' ∧ x ∈ W' ∧ W' ⊆ U ∧ ∀ i ∉ I, Disjoint W' (ch5W U i) :=
        fun x hx => ch5W_locallyFinite hUo hne hx
      have hvcd : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x => ∑' i, φ i x) U :=
        ext_contDiffOn_tsum hφcd hφtsW hlocW
      -- 几何级数
      have hterm : ∀ j : ℕ, δ / (2 : ℝ) ^ (j + 1) = (δ / 2) * ((1 / 2 : ℝ) ^ j) := by
        intro j
        have h2 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
        rw [h2, div_eq_mul_inv, div_eq_mul_inv,
          show ((1 : ℝ) / 2) = (2 : ℝ)⁻¹ by norm_num, inv_pow, mul_inv]
        ring
      have hsummable : Summable fun j : ℕ => δ / (2 : ℝ) ^ (j + 1) := by
        simp_rw [hterm]
        exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).mul_left (δ / 2)
      have hgeoR : (∑' j : ℕ, δ / (2 : ℝ) ^ (j + 1)) = δ := by
        simp_rw [hterm]
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
        ring
      have hgeo : (∑' j : ℕ, ENNReal.ofReal (δ / (2 : ℝ) ^ (j + 1))) = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsummable, hgeoR]
      have herr : ∀ α : MultiIndex n, α.length ≤ k →
          eLpNorm (fun x => iterDeriv (fun x => ∑' i, φ i x) α x - J.jet α x) p
            (volume.restrict U) ≤ ENNReal.ofReal δ := by
        intro α hα
        have hJae : ∀ᵐ x ∂volume, x ∈ U → J.jet α x = ∑' i, G i α x := by
          have h := hJeq α hα
          rwa [Filter.EventuallyEq, ae_restrict_iff' hUo.measurableSet] at h
        have hae : (fun x => iterDeriv (fun y => ∑' i, φ i y) α x - J.jet α x)
            =ᵐ[volume.restrict U] fun x => ∑' i, (iterDeriv (φ i) α x - G i α x) := by
          rw [Filter.EventuallyEq, ae_restrict_iff' hUo.measurableSet]
          filter_upwards [hJae] with x hxJ hxU
          rw [ext_iterDeriv_tsum hφcd hφtsW hlocW hxU α, hxJ hxU]
          obtain ⟨I, W', hW'o, hxW', hW'U, hdisj⟩ := hlocW x hxU
          have hz1 : ∀ i ∉ I, iterDeriv (φ i) α x = 0 := by
            intro i hi
            have hWzero : ∀ y ∈ W', φ i y = 0 := by
              intro y hy
              have hyW : y ∉ ch5W U i := by
                by_contra h
                exact Set.disjoint_left.mp (hdisj i hi) hy h
              exact Function.notMem_support.mp fun h => hyW (hφtsW i (subset_closure h))
            exact (iterDeriv_eventuallyEq_zero (φ i) α
              (by filter_upwards [hW'o.mem_nhds hxW'] with y hy; exact hWzero y hy)).eq_of_nhds
          have hz2 : ∀ i ∉ I, G i α x = 0 := by
            intro i hi
            have hleib0 : leib (ζ i) J.jet α =ᶠ[𝓝 x] 0 := by
              filter_upwards [hW'o.mem_nhds hxW'] with y hy
              have hy0 : ζ i =ᶠ[𝓝 y] 0 := by
                filter_upwards [hW'o.mem_nhds hy] with z hz
                have hzV : z ∉ ch5V U i := by
                  by_contra h
                  exact Set.disjoint_left.mp (hdisj i hi) hz (ch5V_subset_ch5W U i h)
                exact Function.notMem_support.mp fun h => hzV (hζtsV i (subset_closure h))
              have hiter : ∀ σ : Mask α, iterDeriv (ζ i) (subIdx α σ) y = 0 := fun σ =>
                (iterDeriv_eventuallyEq_zero (ζ i) (subIdx α σ) hy0).eq_of_nhds
              rw [leib]
              exact Finset.sum_eq_zero fun σ _ => by rw [hiter σ, zero_mul]
            exact hleib0.eq_of_nhds
          · -- 三列级数都退化为 `I` 上的有限和
            have h1 : (∑' i, iterDeriv (φ i) α x) = ∑ i ∈ I, iterDeriv (φ i) α x :=
              tsum_eq_sum (L := SummationFilter.unconditional ℕ) (s := I) (fun i hi => hz1 i hi)
            have h2 : (∑' i, G i α x) = ∑ i ∈ I, G i α x :=
              tsum_eq_sum (L := SummationFilter.unconditional ℕ) (s := I) (fun i hi => hz2 i hi)
            have h3 : (∑' i, (iterDeriv (φ i) α x - G i α x))
                = ∑ i ∈ I, (iterDeriv (φ i) α x - G i α x) :=
              tsum_eq_sum (L := SummationFilter.unconditional ℕ) (s := I) (fun i hi => by
                rw [hz1 i hi, hz2 i hi, sub_self])
            rw [h1, h2, h3, Finset.sum_sub_distrib]
        have hmemg : ∀ i, AEStronglyMeasurable
            (fun x => iterDeriv (φ i) α x - G i α x) (volume.restrict U) := fun i =>
          ((contDiff_iterDeriv (hφcd i) α).continuous.aestronglyMeasurable).sub
            ((MemLp.mono_measure Measure.restrict_le_self (hGmem i α hα)).aestronglyMeasurable)
        have hle : (∑' i : ℕ, eLpNorm (fun x => iterDeriv (φ i) α x - G i α x) p
              (volume.restrict U)) ≤ ENNReal.ofReal δ :=
          (ENNReal.tsum_le_tsum fun i => hφerr i α hα).trans (le_of_eq hgeo)
        have hne : (∑' i : ℕ, eLpNorm (fun x => iterDeriv (φ i) α x - G i α x) p
              (volume.restrict U)) ≠ ∞ :=
          ne_of_lt (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)
        calc eLpNorm (fun x => iterDeriv (fun y => ∑' i, φ i y) α x - J.jet α x) p
              (volume.restrict U)
            = eLpNorm (fun x => ∑' i, (iterDeriv (φ i) α x - G i α x)) p
                (volume.restrict U) := eLpNorm_congr_ae hae
          _ ≤ ∑' i : ℕ, eLpNorm (fun x => iterDeriv (φ i) α x - G i α x) p
                (volume.restrict U) := ms_eLpNorm_tsum_le hp1 hmemg hne
          _ ≤ ENNReal.ofReal δ := hle
      -- 成员性
      have hmemv : ∀ α : MultiIndex n, α.length ≤ k →
          MemLp (iterDeriv (fun x => ∑' i, φ i x) α) p (volume.restrict U) := by
        intro α hα
        have h1 : MemLp (fun x => iterDeriv (fun x => ∑' i, φ i x) α x - J.jet α x) p
            (volume.restrict U) :=
          lt_of_le_of_lt (herr α hα) ENNReal.ofReal_lt_top
        have h2 : MemLp (fun x => (iterDeriv (fun x => ∑' i, φ i x) α x - J.jet α x)
            + J.jet α x) p (volume.restrict U) := h1.add (hJmem α)
        refine MemLp.ae_eq (Filter.Eventually.of_forall fun x => ?_) h2
        ring
      exact ⟨fun x => ∑' i, φ i x, hvcd, extMemWkpOnLoc_of_contDiffOn hUo hvcd hmemv, herr⟩
    choose v hvcd' hvmem' hverr' using fun m : ℕ =>
      hkey (1 / ((m : ℝ) + 1)) (by positivity)
    refine ⟨v, hvcd', hvmem', ?_⟩
    intro α hα
    have hbound : Filter.Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Filter.Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1)))
          Filter.atTop (nhds (ENNReal.ofReal 0)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
      simpa using h2
    exact Filter.Tendsto.squeeze' tendsto_const_nhds hbound
      (Filter.Eventually.of_forall fun m => zero_le)
      (Filter.Eventually.of_forall fun m => hverr' m α hα)



/-! ## 四、开集上光滑函数的经典导数是弱导数 -/

end LeanProject.PDE
