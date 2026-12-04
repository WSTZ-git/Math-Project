import MathNote.PDE.WeakDeriv.LocalUniqueness
import MathNote.PDE.WeakDeriv.WkpNormCompare

/-!
# 局部 Sobolev 理论的地基（三）：局部 `W^{k,p}` 半范数

对应 LaTeX：`Chapter-05/section-02.tex` 中 `proposition:ch05-Winftyp` 的 (1)
所依赖的局部半范数层。

## 为什么用「射流」而不用 `extMemWkpOnLoc` 直接取代表

`WkpNorm.lean` 的 `wkpENorm` 用 `Classical.choose` 从 `MemWkpOn` 中取弱导数代表，
这对**全局**弱导数可行（`HasWeakDerivMulti.ae_eq` 说两个代表全局 a.e. 相等）。
在**局部**情形这样做会出问题：`extMemWkpOnLoc p k Ω u` 只对每个多指标
**单独**断言存在一条弱导数链，不同多指标之间、以及 `u - v` 的代表与 `u`、`v` 的代表之间
**没有任何相容性**，而这些相容性正是半范数三角不等式的来源；
它们只能靠 `=ᵐ[volume.restrict Ω]` 的唯一性（`LocalUniqueness.lean`）事后修正，
而那个唯一性需要两个代表都在 `Ω` 上局部可积——中间阶的链并没有这个保证。

因此这里改用**射流**（`ExtWkpJet`）：一次性给出一族相容的弱导数，
每一步用单方向局部弱导数连接，且每一阶都在 `Lᵖ(Ω)` 中。于是

* 线性运算（加、负）可以逐层做，只需单步的 `extHasWeakDerivOn.add/neg`；
* 两个射流之间的比较只需逐层的 a.e. 唯一性，而每层都有 `Lᵖ` 归属；
* 由 `extMemWkpOnLoc p k Ω u` 造射流时，不同选取之间的相容性由
  `extHasWeakDerivMultiOn.integral_eq`（分布唯一性）提供（`extWkpJetOf`）。

最后 `wkpENormLoc p k Ω u h` 取 `extWkpJetOf h` 的半范数；
`wkpENormLoc_eq_jet` 说明它与射流的选取无关，所以这个定义是良定的。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 局部 `W^{k,p}` 射流 -/

/-- 开集 `Ω` 上的局部 `W^{k,p}` **射流**：一族相容的弱导数代表，`[]` 阶是 `u` 本身，
每加一个方向用一次单方向局部弱导数，且每一阶都在 `Lᵖ(Ω)` 中。 -/
structure ExtWkpJet (p : ℝ≥0∞) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) where
  /-- 各阶弱导数代表 -/
  jet : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ
  /-- `[]` 阶就是 `u` 本身（函数相等，不是 a.e. 相等） -/
  nil : jet [] = u
  /-- 每一阶都在 `Lᵖ(Ω)` 中 -/
  memLp : ∀ (is : MultiIndex n), is.length ≤ k → MemLp (jet is) p (volume.restrict Ω)
  /-- 相邻两阶由单方向局部弱导数连接 -/
  step : ∀ (is : MultiIndex n) (i : Fin n), (i :: is).length ≤ k →
    extHasWeakDerivOn (jet is) (jet (i :: is)) Ω i

namespace ExtWkpJet

variable {p q : ℝ≥0∞} {k l m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {u v : EuclideanSpace ℝ (Fin n) → ℝ}

/-- 射流的每一阶都是 `u` 的局部弱导数。 -/
theorem toMultiOn (J : ExtWkpJet p k Ω u) :
    ∀ (is : MultiIndex n), is.length ≤ k → extHasWeakDerivMultiOn u is (J.jet is) Ω := by
  intro is
  induction is with
  | nil =>
      intro _
      exact J.nil
  | cons i is ih =>
      intro hle
      exact ⟨J.jet is, ih (Nat.le_of_succ_le hle), J.step is i hle⟩

/-- 射流给出局部 `W^{k,p}` 成员性。 -/
theorem extMemWkpOnLoc (J : ExtWkpJet p k Ω u) : extMemWkpOnLoc p k Ω u := fun is his =>
  ⟨J.jet is, J.toMultiOn is his, J.memLp is his⟩

/-- 射流各阶在 `Ω` 上局部可积（`1 ≤ p`）。 -/
theorem locallyIntegrableOn (hp : 1 ≤ p) (J : ExtWkpJet p k Ω u) {is : MultiIndex n}
    (his : is.length ≤ k) : LocallyIntegrableOn (J.jet is) Ω :=
  ext_locallyIntegrableOn_of_memLp (J.memLp is his) hp

/-- **射流比较的一般形式**：若两个射流的 `[]` 阶在 `Ω` 上 a.e. 相等、
且每一阶都在 `Ω` 上局部可积，则逐阶在 `Ω` 上 a.e. 相等。

（允许两个射流的指数 `p`、`q` 不同，因为 `extHasWeakDerivOn` 与 `p` 无关。） -/
theorem eq_jet_aux (hΩ : IsOpen Ω) (hu : u =ᵐ[volume.restrict Ω] v)
    (J : ExtWkpJet p k Ω u) (J' : ExtWkpJet q k Ω v)
    (hLI : ∀ (is : MultiIndex n), is.length ≤ k → LocallyIntegrableOn (J.jet is) Ω)
    (hLI' : ∀ (is : MultiIndex n), is.length ≤ k → LocallyIntegrableOn (J'.jet is) Ω) :
    ∀ (is : MultiIndex n), is.length ≤ k → J.jet is =ᵐ[volume.restrict Ω] J'.jet is := by
  intro is
  induction is with
  | nil =>
      intro _
      rw [J.nil, J'.nil]
      exact hu
  | cons i is ih =>
      intro hle
      have hle' : is.length ≤ k := Nat.le_of_succ_le hle
      have hIH := ih hle'
      have hstep : extHasWeakDerivOn (J'.jet is) (J.jet (i :: is)) Ω i :=
        extHasWeakDerivOn.congr_restrict hIH (Filter.EventuallyEq.refl _ _)
          (J.step is i hle)
      have h₁ : extHasWeakDerivMultiOn v (i :: is) (J.jet (i :: is)) Ω :=
        ⟨J'.jet is, J'.toMultiOn is hle', hstep⟩
      exact extHasWeakDerivMultiOn.ae_eq_restrict hΩ h₁
        (J'.toMultiOn (i :: is) hle) (hLI _ hle) (hLI' _ hle)

/-- **射流唯一性**：同一个 `u` 的两个射流逐阶在 `Ω` 上 a.e. 相等。 -/
theorem eq_jet (hΩ : IsOpen Ω) (hp : 1 ≤ p) (J J' : ExtWkpJet p k Ω u) :
    ∀ (is : MultiIndex n), is.length ≤ k → J.jet is =ᵐ[volume.restrict Ω] J'.jet is :=
  eq_jet_aux hΩ (Filter.EventuallyEq.rfl) J J' (fun _ his => J.locallyIntegrableOn hp his)
    (fun _ his => J'.locallyIntegrableOn hp his)

/-- **a.e. 相等的函数上的射流比较**。 -/
theorem eq_jet_of_ae_eq (hΩ : IsOpen Ω) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hu : u =ᵐ[volume.restrict Ω] v) (J : ExtWkpJet p k Ω u) (J' : ExtWkpJet q k Ω v) :
    ∀ (is : MultiIndex n), is.length ≤ k → J.jet is =ᵐ[volume.restrict Ω] J'.jet is :=
  eq_jet_aux hΩ hu J J' (fun _ his => J.locallyIntegrableOn hp his)
    (fun _ his => J'.locallyIntegrableOn hq his)

/-- 射流限制到更小的阶数。 -/
def restrict (hlm : l ≤ m) (J : ExtWkpJet p m Ω u) : ExtWkpJet p l Ω u where
  jet := J.jet
  nil := J.nil
  memLp is his := J.memLp is (le_trans his hlm)
  step is i his := J.step is i (le_trans his hlm)

/-- 射流的加法。 -/
noncomputable def add (hp : 1 ≤ p) (J : ExtWkpJet p k Ω u) (J' : ExtWkpJet p k Ω v) :
    ExtWkpJet p k Ω (u + v) where
  jet is := fun x => J.jet is x + J'.jet is x
  nil := by
    rw [J.nil, J'.nil]
    rfl
  memLp is his := (J.memLp is his).add (J'.memLp is his)
  step is i hle :=
    extHasWeakDerivOn.add (J.locallyIntegrableOn hp (Nat.le_of_succ_le hle))
      (J'.locallyIntegrableOn hp (Nat.le_of_succ_le hle)) (J.locallyIntegrableOn hp hle)
      (J'.locallyIntegrableOn hp hle) (J.step is i hle) (J'.step is i hle)

/-- 射流的负。 -/
noncomputable def neg (hp : 1 ≤ p) (J : ExtWkpJet p k Ω u) : ExtWkpJet p k Ω (-u) where
  jet is := fun x => -J.jet is x
  nil := by
    rw [J.nil]
    rfl
  memLp is his := (J.memLp is his).neg
  step is i hle :=
    extHasWeakDerivOn.neg (J.locallyIntegrableOn hp (Nat.le_of_succ_le hle))
      (J.locallyIntegrableOn hp hle) (J.step is i hle)

end ExtWkpJet

/-! ## 由局部成员性造射流 -/

/-- **由局部 `W^{k,p}` 成员性造射流**：逐多指标取 `extMemWkpOnLoc` 提供的代表，
相邻两阶的相容性用分布唯一性 `extHasWeakDerivMultiOn.integral_eq` 修正。 -/
noncomputable def extWkpJetOf {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : extMemWkpOnLoc p k Ω u) :
    ExtWkpJet p k Ω u where
  jet is := if his : is.length ≤ k then Classical.choose (h is his) else 0
  nil := by
    have h0 : ([] : MultiIndex n).length ≤ k := Nat.zero_le k
    rw [dite_eq_left h0]
    exact (Classical.choose_spec (h ([] : MultiIndex n) h0)).1
  memLp is his := by
    rw [dite_eq_left his]
    exact (Classical.choose_spec (h is his)).2
  step is i hle := by
    have hle' : is.length ≤ k := Nat.le_of_succ_le hle
    rw [dite_eq_left hle', dite_eq_left hle]
    obtain ⟨h', hh', hg'⟩ := (Classical.choose_spec (h (i :: is) hle)).1
    exact extHasWeakDerivOn.congr_of_integral_eq
      (fun φ hφ hc hsub =>
        extHasWeakDerivMultiOn.integral_eq hh' (Classical.choose_spec (h is hle')).1 φ hφ hc
          hsub)
      hg'

/-! ## 局部半范数 -/

/-- 射流的局部 `W^{k,p}` 半范数：`∑_{|α| ≤ k} ‖D^α u‖_{Lᵖ(Ω)}`。 -/
noncomputable def wkpENormLocJet (p : ℝ≥0∞) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k Ω u) : ℝ≥0∞ :=
  ∑ is ∈ listsUpTo (n := n) k, eLpNorm (J.jet is) p (volume.restrict Ω)

/-- **局部半范数与射流的选取无关**。 -/
theorem wkpENormLocJet_eq {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) (hp : 1 ≤ p)
    (J J' : ExtWkpJet p k Ω u) : wkpENormLocJet p k Ω J = wkpENormLocJet p k Ω J' := by
  refine Finset.sum_congr rfl ?_
  intro is his
  exact eLpNorm_congr_ae (ExtWkpJet.eq_jet hΩ hp J J' is (mem_listsUpTo.mp his))

/-- **局部 `W^{k,p}` 半范数**。 -/
noncomputable def wkpENormLoc (p : ℝ≥0∞) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (h : extMemWkpOnLoc p k Ω u) : ℝ≥0∞ :=
  wkpENormLocJet p k Ω (extWkpJetOf h)

/-- `wkpENormLoc` 可以用**任意**射流计算。 -/
theorem wkpENormLoc_eq_jet {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) (hp : 1 ≤ p)
    (h : extMemWkpOnLoc p k Ω u) (J : ExtWkpJet p k Ω u) :
    wkpENormLoc p k Ω u h = wkpENormLocJet p k Ω J :=
  wkpENormLocJet_eq hΩ hp _ J

/-! ## 基本性质 -/

section Props

variable {p q : ℝ≥0∞} {k l m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {u v : EuclideanSpace ℝ (Fin n) → ℝ}

/-- 局部半范数有限。 -/
theorem wkpENormLocJet_lt_top (J : ExtWkpJet p k Ω u) : wkpENormLocJet p k Ω J < ⊤ := by
  rw [wkpENormLocJet, ENNReal.sum_lt_top]
  intro is his
  exact (J.memLp is (mem_listsUpTo.mp his)).eLpNorm_lt_top

/-- `k = 0` 时局部半范数退化为 `Lᵖ(Ω)` 半范数。 -/
theorem wkpENormLocJet_zero_eq (J : ExtWkpJet p 0 Ω u) :
    wkpENormLocJet p 0 Ω J = eLpNorm u p (volume.restrict Ω) := by
  rw [wkpENormLocJet]
  have hcongr : ∀ is ∈ listsUpTo (n := n) 0,
      eLpNorm (J.jet is) p (volume.restrict Ω) = eLpNorm u p (volume.restrict Ω) := by
    intro is his
    have hlen : is = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (mem_listsUpTo.mp his))
    subst hlen
    rw [J.nil]
  rw [Finset.sum_congr rfl hcongr]
  have hsingle : listsUpTo (n := n) 0 = {[]} := by
    ext l
    rw [mem_listsUpTo, Finset.mem_singleton]
    exact ⟨fun h => List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h), fun h => by rw [h]; simp⟩
  rw [hsingle, Finset.sum_singleton]

/-- 负不变：`‖-u‖_{W^{k,p}(Ω)} = ‖u‖_{W^{k,p}(Ω)}`。 -/
theorem wkpENormLocJet_neg (hp : 1 ≤ p) (J : ExtWkpJet p k Ω u) :
    wkpENormLocJet p k Ω (J.neg hp) = wkpENormLocJet p k Ω J := by
  rw [wkpENormLocJet, wkpENormLocJet]
  refine Finset.sum_congr rfl ?_
  intro is his
  exact eLpNorm_neg (J.jet is) p (volume.restrict Ω)

/-- **三角不等式**（射流层）：`‖u+v‖ ≤ ‖u‖ + ‖v‖`。 -/
theorem wkpENormLocJet_add_le (hp : 1 ≤ p) (J : ExtWkpJet p k Ω u) (J' : ExtWkpJet p k Ω v) :
    wkpENormLocJet p k Ω (J.add hp J') ≤ wkpENormLocJet p k Ω J + wkpENormLocJet p k Ω J' := by
  rw [wkpENormLocJet, wkpENormLocJet, wkpENormLocJet, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro is his
  exact eLpNorm_add_le (μ := volume.restrict Ω) (f := J.jet is) (g := J'.jet is) hp

/-- 半范数随阶数单调。 -/
theorem wkpENormLocJet_mono (hlm : l ≤ m) (J : ExtWkpJet p m Ω u) :
    wkpENormLocJet p l Ω (J.restrict hlm) ≤ wkpENormLocJet p m Ω J := by
  rw [wkpENormLocJet, wkpENormLocJet]
  exact Finset.sum_le_sum_of_subset_of_nonneg (listsUpTo_mono hlm) (fun _ _ _ => bot_le)

/-- 半范数在 `Ω` 上 a.e. 相等的函数之间相同。 -/
theorem wkpENormLocJet_congr_ae (hΩ : IsOpen Ω) (hp : 1 ≤ p)
    (hu : u =ᵐ[volume.restrict Ω] v) (J : ExtWkpJet p k Ω u) (J' : ExtWkpJet p k Ω v) :
    wkpENormLocJet p k Ω J = wkpENormLocJet p k Ω J' := by
  rw [wkpENormLocJet, wkpENormLocJet]
  refine Finset.sum_congr rfl ?_
  intro is his
  exact eLpNorm_congr_ae (ExtWkpJet.eq_jet_of_ae_eq hΩ hp hp hu J J' is (mem_listsUpTo.mp his))

/-- **指数单调性**：`p ≤ q` 时 `‖u‖_{W^{k,p}(Ω)} ≤ |Ω|^{1/p-1/q} ‖u‖_{W^{k,q}(Ω)}`。 -/
theorem wkpENormLocJet_le_exponent (hΩ : IsOpen Ω) (hpq : p ≤ q) (hp1 : 1 ≤ p)
    (J : ExtWkpJet q k Ω u) (Jp : ExtWkpJet p k Ω u) :
    wkpENormLocJet p k Ω Jp ≤
      wkpENormLocJet q k Ω J * (volume Ω) ^ (1 / p.toReal - 1 / q.toReal) := by
  have hp : (0 : ℝ≥0∞) < p := lt_of_lt_of_le zero_lt_one hp1
  rw [wkpENormLocJet, wkpENormLocJet, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro is his
  have h1 : eLpNorm (Jp.jet is) p (volume.restrict Ω) ≤
      eLpNorm (Jp.jet is) q (volume.restrict Ω) *
        (volume.restrict Ω : Measure (EuclideanSpace ℝ (Fin n))) Set.univ ^
          (1 / p.toReal - 1 / q.toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := volume.restrict Ω) hpq hp
  have huniv : (volume.restrict Ω : Measure (EuclideanSpace ℝ (Fin n))) Set.univ = volume Ω := by
    simp
  rw [huniv] at h1
  have h2 : eLpNorm (Jp.jet is) q (volume.restrict Ω) =
      eLpNorm (J.jet is) q (volume.restrict Ω) :=
    eLpNorm_congr_ae
      (ExtWkpJet.eq_jet_of_ae_eq hΩ hp1 (le_trans hp1 hpq) (Filter.EventuallyEq.rfl) Jp J is
        (mem_listsUpTo.mp his))
  rw [h2] at h1
  exact h1

end Props

end LeanProject.PDE
