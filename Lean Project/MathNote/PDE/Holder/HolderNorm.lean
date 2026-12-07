import Mathlib
import MathNote.PDE.Holder.Holder
import MathNote.PDE.WeakDeriv.MultiIndex

/-!
# `C^{k,γ}(Ū)` 的范数结构与**无凸性假设**的完备性

对应 LaTeX：`Chapter-05/section-01.tex`

* `definition:ch05-holder范数`：`MemCclosure`（`C(Ū)`）、`ckGammaNorm`（`C^{k,γ}` 范数）
* `definition:ch05-Ckgamma`：`MemCinftyClosure`（`C^∞(Ū)`）与范数
* `theorem:ch05-holder空间Banach`：**完备性**

## 本文件解决的问题

`Holder.lean` 的 `MemCkGamma.banach` 是**凸区域的加强版**：多出 `Convex ℝ U` 与
`Bornology.IsBounded U`，结论只给逐点收敛。它不是笔记 `theorem:ch05-holder空间Banach`
的对应声明——笔记只要求 `U` 开，且要求「Cauchy 列按范数收敛」。该环境的忠实声明是
`Ch05/S01_Holder.lean:1521` 的 `MemCkGamma.banach_of_cauchy`。

本文件给出**去掉凸性**的版本：把 Cauchy 条件按 `C^{k,γ}` 范数的**逐项**形式陈述
（各阶导数的上确界部分一致 Cauchy、最高阶导数的 Hölder 半范数部分 Cauchy），
这正是「`{u_m}` 在 `‖·‖_{C^{k,γ}}` 下是 Cauchy 列」的展开。于是

* 一致 Cauchy 直接给出**一致收敛**（不需要等度连续性、不需要凸性）；
* 一致收敛保持一致连续性（`UniformContinuousOnBdd`）；
* 结论是完整的完备性断言：极限在 `C^{k,γ}(Ū)` 中，且**按范数收敛**（上确界部分与
  Hölder 半范数部分都收敛）。

这与 LaTeX 的「Banach 空间」断言逐项对应：完备性 = 每个 Cauchy 列收敛。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## `C(Ū)`、`C^∞(Ū)` 与 `C^{k,γ}(Ū)` 的范数 -/

/-- `C(Ū)`：`U` 上连续、且在 `U` 的每个有界子集上一致连续。

对应 `section-01.tex:10` 的定义（`C(Ū) ≜ {u ∈ C(U) | u 在 U 的任意有界子集上一致连续}`）。
一致连续性用 `UniformContinuousOnBdd`（`Holder.lean`）编码，其意义正是「`D^α u` 可唯一
连续延拓到 `Ū`」，而不必构造延拓函数。 -/
def MemCclosure (U : Set (Euclid n)) (u : Euclid n → ℝ) : Prop :=
  ContinuousOn u U ∧ UniformContinuousOnBdd U u

/-- `C^∞(Ū) = ⋂_k C^k(Ū)`（`section-01.tex:10` 的最后一条）。 -/
def MemCinftyClosure (U : Set (Euclid n)) (u : Euclid n → ℝ) : Prop :=
  ∀ k : ℕ, MemCkClosure k U u

/-- `C^k(Ū) ⊆ C^{k'}(Ū)`（`k' ≤ k`）。 -/
theorem MemCkClosure.mono {k k' : ℕ} {U : Set (Euclid n)} {u : Euclid n → ℝ}
    (hk : k' ≤ k) (h : MemCkClosure k U u) : MemCkClosure k' U u := by
  refine ⟨h.1.of_le (by exact_mod_cast hk), ?_⟩
  intro α hα
  exact h.2 α (le_trans hα hk)

/-- `C^∞(Ū) ⊆ C^k(Ū)`。 -/
theorem MemCinftyClosure.toMemCkClosure {k : ℕ} {U : Set (Euclid n)} {u : Euclid n → ℝ}
    (h : MemCinftyClosure U u) : MemCkClosure k U u := h k

/-- `C^∞(Ū)` 的引入规则。 -/
theorem MemCinftyClosure.of_forall {U : Set (Euclid n)} {u : Euclid n → ℝ}
    (h : ∀ k, MemCkClosure k U u) : MemCinftyClosure U u := h

/-- **`C^{k,γ}(Ū)` 的范数**（`definition:ch05-holder范数` (iii)）：

`‖u‖_{C^{k,γ}} = Σ_{|α|≤k} ‖D^α u‖_{C(Ū)} + Σ_{|α|=k} [D^α u]_{C^{0,γ}(Ū)}`。

取 `ℝ≥0∞` 值以便与 `supNormOn`、`holderSeminorm`（均为 `ℝ≥0∞` 值）直接相加。 -/
noncomputable def ckGammaNorm (k : ℕ) (γ : ℝ) (U : Set (Euclid n))
    (u : Euclid n → ℝ) : ℝ≥0∞ :=
  (∑ α ∈ listsUpTo (n := n) k, supNormOn U (iterDeriv u α)) +
    (∑ α ∈ (listsUpTo (n := n) k).filter (fun α => α.length = k),
      holderSeminorm U γ (iterDeriv u α))

/-- `ckGammaNorm` 的定义展开。 -/
theorem ckGammaNorm_def (k : ℕ) (γ : ℝ) (U : Set (Euclid n)) (u : Euclid n → ℝ) :
    ckGammaNorm k γ U u =
      (∑ α ∈ listsUpTo (n := n) k, supNormOn U (iterDeriv u α)) +
        (∑ α ∈ (listsUpTo (n := n) k).filter (fun α => α.length = k),
          holderSeminorm U γ (iterDeriv u α)) := rfl

/-- **Hölder 半范数有限**：`HolderOn U γ f` 的半范数是 `ℝ≥0∞` 中的有限值。 -/
theorem HolderOn.holderSeminorm_lt_top {U : Set (Euclid n)} {γ : ℝ}
    {f : Euclid n → ℝ} (h : HolderOn U γ f) : holderSeminorm U γ f < ⊤ := by
  obtain ⟨C, hC, hb⟩ := h
  rw [holderSeminorm]
  have hbound : sSup (ENNReal.ofReal ''
      {r : ℝ | ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ r = |f x - f y| / ‖x - y‖ ^ γ}) ≤ ENNReal.ofReal C := by
    refine sSup_le ?_
    rintro b ⟨a, ⟨x, hx, y, hy, hxy, hval⟩, rfl⟩
    subst hval
    refine ENNReal.ofReal_le_ofReal ?_
    have hpos : 0 < ‖x - y‖ ^ γ := by
      apply Real.rpow_pos_of_pos
      simpa [sub_ne_zero] using hxy
    rw [div_le_iff₀ hpos]
    exact hb x hx y hy
  exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top

/-! ## 只要求 `U` 上点态收敛的 Hölder 极限 -/

/-- `holderOn_of_tendsto` 的 `U` 上版本：点态收敛只需在 `U` 上成立。 -/
theorem holderOn_of_tendsto_on {U : Set (Euclid n)} {γ : ℝ}
    {u : ℕ → Euclid n → ℝ} {u₀ : Euclid n → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ m, ∀ x ∈ U, ∀ y ∈ U, |u m x - u m y| ≤ C * ‖x - y‖ ^ γ)
    (hlim : ∀ x ∈ U, Tendsto (fun m => u m x) atTop (𝓝 (u₀ x))) :
    HolderOn U γ u₀ := by
  refine ⟨C, hC, ?_⟩
  intro x hx y hy
  have h1 : Tendsto (fun m => |u m x - u m y|) atTop (𝓝 |u₀ x - u₀ y|) := by
    have h2 : Tendsto (fun m => u m x - u m y) atTop (𝓝 (u₀ x - u₀ y)) :=
      (hlim x hx).sub (hlim y hy)
    exact h2.abs
  exact le_of_tendsto h1 (Eventually.of_forall fun m => hb m x hx y hy)

/-! ## 完备性（不假设 `U` 凸）

`hc` 是「各阶导数在 `U` 上一致 Cauchy」，`hsemi` 是「最高阶导数的 Hölder 半范数
Cauchy」。二者合起来就是 `{u_m}` 在 `‖·‖_{C^{k,γ}}` 下 Cauchy。 -/

/-- **`C^{k,γ}(Ū)` 完备**（`theorem:ch05-holder空间Banach`，无凸性假设）。

设 `U` 开、`{u_m} ⊆ C^{k,γ}(Ū)` 满足

* `hc`：各阶导数 `D^α u_m`（`|α| ≤ k`）在 `U` 上**一致 Cauchy**；
* `hsemi`：最高阶导数 `D^α u_m`（`|α| = k`）的 Hölder 半范数 **Cauchy**。

则存在 `u₀ ∈ C^{k,γ}(Ū)`，使

* `D^α u_m → D^α u₀` 在 `U` 上**一致**（`|α| ≤ k`，即上确界范数收敛）；
* 最高阶导数的 Hölder 半范数 `[D^α(u₀ - u_m)] → 0`。

这正是「每个 Cauchy 列在范数下收敛」，即 `C^{k,γ}(Ū)` 的完备性。
`Holder.lean` 的 `MemCkGamma.banach` 在多出 `Convex ℝ U` 的假设下只给出逐点收敛；本定理不要求凸性，且结论是范数收敛。 -/
theorem MemCkGamma.banach_of_uniformCauchy {k : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {U : Set (Euclid n)} (hUo : IsOpen U)
    {u : ℕ → Euclid n → ℝ} (hu : ∀ m, MemCkGamma k γ U (u m))
    (hc : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N, ∀ α : MultiIndex n, α.length ≤ k →
      ∀ x ∈ U, |iterDeriv (u m) α x - iterDeriv (u l) α x| < ε)
    (hsemi : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N, ∀ α : MultiIndex n, α.length = k →
      ∀ x ∈ U, ∀ y ∈ U,
        |(iterDeriv (u m) α x - iterDeriv (u l) α x)
          - (iterDeriv (u m) α y - iterDeriv (u l) α y)| ≤ ε * ‖x - y‖ ^ γ) :
    ∃ u₀ : Euclid n → ℝ, MemCkGamma k γ U u₀ ∧
      (∀ α : MultiIndex n, α.length ≤ k → ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ U,
        |iterDeriv u₀ α x - iterDeriv (u m) α x| ≤ ε) ∧
      (∀ α : MultiIndex n, α.length = k → ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ U, ∀ y ∈ U,
        |(iterDeriv u₀ α x - iterDeriv (u m) α x)
          - (iterDeriv u₀ α y - iterDeriv (u m) α y)| ≤ ε * ‖x - y‖ ^ γ) := by
  classical
  -- 逐点极限的存在性
  have hex : ∀ (α : MultiIndex n), α.length ≤ k → ∀ x ∈ U,
      ∃ L : ℝ, Tendsto (fun m => iterDeriv (u m) α x) atTop (𝓝 L) := by
    intro α hα x hx
    have hcs : CauchySeq (fun m => iterDeriv (u m) α x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hc ε hε
      exact ⟨N, fun m hm l hl => by rw [Real.dist_eq]; exact hN m hm l hl α hα x hx⟩
    exact cauchySeq_tendsto_of_complete hcs
  -- 极限函数族
  let L : MultiIndex n → Euclid n → ℝ := fun α x =>
    if h : x ∈ U ∧ α.length ≤ k then Classical.choose (hex α h.2 x h.1) else 0
  have hL : ∀ (α : MultiIndex n) (hα : α.length ≤ k) {x : Euclid n} (hx : x ∈ U),
      Tendsto (fun m => iterDeriv (u m) α x) atTop (𝓝 (L α x)) := by
    intro α hα x hx
    simp only [L]
    rw [dif_pos (show x ∈ U ∧ α.length ≤ k from ⟨hx, hα⟩)]
    exact Classical.choose_spec (hex α hα x hx)
  -- 一致收敛（由一致 Cauchy + 逐点收敛）
  have hUnif : ∀ (α : MultiIndex n) (hα : α.length ≤ k),
      TendstoUniformlyOn (fun m => iterDeriv (u m) α) (L α) atTop U := by
    intro α hα
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc (ε / 2) (by linarith)
    filter_upwards [Filter.eventually_ge_atTop N] with m hm x hx
    rw [Real.dist_eq, abs_sub_comm]
    have htend : Tendsto (fun l => dist (iterDeriv (u m) α x) (iterDeriv (u l) α x)) atTop
        (𝓝 (dist (iterDeriv (u m) α x) (L α x))) :=
      tendsto_const_nhds.dist (hL α hα hx)
    have hle : |iterDeriv (u m) α x - L α x| ≤ ε / 2 :=
      le_of_tendsto htend (Filter.eventually_ge_atTop N |>.mono fun l hl => by
        rw [Real.dist_eq]
        exact le_of_lt (hN m hm l hl α hα x hx))
    linarith
  -- 极限的连续性
  have hCont : ∀ (α : MultiIndex n) (hα : α.length ≤ k), ContinuousOn (L α) U := by
    intro α hα
    exact continuousOn_of_tendstoUniformlyOn (hUnif α hα) fun m =>
      (contDiffOn_iterDeriv hUo (hu m).1.1 α hα).continuousOn
  -- 可微性（`L α` 的导数是 `fderivCand L α`）
  have hderiv : ∀ (α : MultiIndex n), α.length < k → ∀ x ∈ U,
      HasFDerivAt (L α) (fderivCand L α x) x := by
    intro α hα x hx
    have hαk : α.length ≤ k := le_of_lt hα
    have hfun : TendstoUniformlyOn
        (fun m y => ∑ i : Fin n, iterDeriv (u m) (i :: α) y • dualBasis n i)
        (fun y => ∑ i : Fin n, L (i :: α) y • dualBasis n i) atTop U := by
      have h1 : ∀ i : Fin n, TendstoUniformlyOn
          (fun m y => iterDeriv (u m) (i :: α) y • dualBasis n i)
          (fun y => L (i :: α) y • dualBasis n i) atTop U := by
        intro i
        exact tendstoUniformlyOn_const_smul (dualBasis n i)
          (hUnif (i :: α) (by simp only [List.length_cons]; omega))
      exact tendstoUniformlyOn_finset_sum Finset.univ (fun i _ => h1 i)
    have hm : HasFDerivAt (L α) (fderivCand L α x) x := by
      refine hasFDerivAt_of_tendstoUniformlyOn (f := fun m => iterDeriv (u m) α) (g := L α)
        hUo hfun ?_ ?_ hx
      · intro m y hy
        have hcd := contDiffOn_iterDeriv hUo (hu m).1.1 α hαk
        have hne : (((k - α.length : ℕ) : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
          have hk0 : k - α.length ≠ 0 := by omega
          intro h
          exact hk0 (by exact_mod_cast h)
        have hd : DifferentiableAt ℝ (iterDeriv (u m) α) y :=
          (hcd.differentiableOn hne).differentiableAt (hUo.mem_nhds hy)
        simpa only [fderiv_iterDeriv_eq_sum] using hd.hasFDerivAt
      · intro y hy
        exact hL α hαk hy
    simpa only [fderivCand] using hm
  -- 分级正则性（对余维数 `m = k - |α|` 归纳）
  have hgrade : ∀ m : ℕ, m ≤ k → ∀ α : MultiIndex n, α.length = k - m →
      ContDiffOn ℝ ((m : ℕ) : ℕ∞) (L α) U := by
    intro m
    induction m with
    | zero =>
        intro _ α hα
        have hz : (((0 : ℕ) : ℕ∞) : WithTop ℕ∞) = (0 : WithTop ℕ∞) := by simp
        rw [hz]
        exact contDiffOn_zero.mpr (hCont α (by omega))
    | succ m ih =>
        intro hm α hα
        have hmk : m ≤ k := by omega
        have hlt : α.length < k := by omega
        have hlen : ∀ i : Fin n, (i :: α).length = k - m := by
          intro i
          simp only [List.length_cons]
          omega
        have hfdc : ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fderiv ℝ (L α)) U := by
          have hsum : ContDiffOn ℝ ((m : ℕ) : ℕ∞)
              (fun x => ∑ i : Fin n, L (i :: α) x • dualBasis n i) U := by
            refine ContDiffOn.sum ?_
            intro i _
            exact ContDiffOn.smul (ih hmk (i :: α) (hlen i))
              (contDiffOn_const (c := dualBasis n i) (s := U) (𝕜 := ℝ))
          refine hsum.congr ?_
          intro x hx
          exact (hderiv α hlt x hx).fderiv
        have hdiffon : DifferentiableOn ℝ (L α) U :=
          fun x hx => (hderiv α hlt x hx).differentiableAt.differentiableWithinAt
        have hcast : ((m : ℕ) : ℕ∞) + 1 = (((m + 1 : ℕ) : ℕ∞)) := by
          rw [← Nat.cast_one, ← Nat.cast_add]
        rw [← hcast]
        have htop : (((m : ℕ) : ℕ∞) : WithTop ℕ∞) = ⊤ → AnalyticOn ℝ (L α) U := by
          intro h
          exact absurd h (by simp)
        exact (contDiffOn_succ_iff_fderiv_of_isOpen hUo).mpr ⟨hdiffon, htop, hfdc⟩
  -- `iterDeriv (L []) α = L α`（在 `U` 上）
  have hiter : ∀ (α : MultiIndex n), α.length ≤ k → ∀ x ∈ U, iterDeriv (L []) α x = L α x := by
    intro α
    induction α with
    | nil =>
        intro _ x _
        rfl
    | cons i α ih =>
        intro hα x hx
        have hα' : α.length ≤ k := by simp only [List.length_cons] at hα; omega
        have hlt : α.length < k := by simp only [List.length_cons] at hα; omega
        rw [iterDeriv_cons]
        beta_reduce
        have heq : iterDeriv (L []) α =ᶠ[𝓝 x] L α := by
          filter_upwards [hUo.mem_nhds hx] with y hy
          exact ih hα' y hy
        have hfdeq : fderiv ℝ (iterDeriv (L []) α) x = fderiv ℝ (L α) x := heq.fderiv_eq
        rw [hfdeq, (hderiv α hlt x hx).fderiv, fderivCand_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          rw [PiLp.single_apply]
          simp [hji]
        · intro hi
          simp at hi
  -- 最高阶导数的统一 Hölder 界
  have hboundAll : ∀ α : MultiIndex n, α.length = k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℕ) (x : Euclid n), x ∈ U → ∀ y ∈ U,
        |iterDeriv (u m) α x - iterDeriv (u m) α y| ≤ C * ‖x - y‖ ^ γ := by
    intro α hα
    obtain ⟨N, hN⟩ := hsemi 1 (by norm_num)
    have hsingle : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ y ∈ U,
        |iterDeriv (u m) α x - iterDeriv (u m) α y| ≤ C * ‖x - y‖ ^ γ :=
      fun m => (hu m).2 α hα
    choose Cs hCs using hsingle
    refine ⟨(∑ l ∈ Finset.range N, Cs l) + Cs N + 1, ?_, ?_⟩
    · have h1 : 0 ≤ ∑ l ∈ Finset.range N, Cs l :=
        Finset.sum_nonneg fun l _ => (hCs l).1
      have h2 : 0 ≤ Cs N := (hCs N).1
      linarith
    · intro m x hx y hy
      have hnorm : 0 ≤ ‖x - y‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) γ
      have hsum0 : 0 ≤ ∑ l ∈ Finset.range N, Cs l :=
        Finset.sum_nonneg fun l _ => (hCs l).1
      rcases lt_or_ge m N with hm | hm
      · have hle : Cs m ≤ ∑ l ∈ Finset.range N, Cs l :=
          Finset.single_le_sum (f := Cs) (fun l _ => (hCs l).1) (Finset.mem_range.mpr hm)
        calc |iterDeriv (u m) α x - iterDeriv (u m) α y|
            ≤ Cs m * ‖x - y‖ ^ γ := (hCs m).2 x hx y hy
          _ ≤ ((∑ l ∈ Finset.range N, Cs l) + Cs N + 1) * ‖x - y‖ ^ γ := by
              apply mul_le_mul_of_nonneg_right _ hnorm
              linarith [(hCs N).1]
      · have htri : |iterDeriv (u m) α x - iterDeriv (u m) α y| ≤
            |(iterDeriv (u m) α x - iterDeriv (u N) α x)
              - (iterDeriv (u m) α y - iterDeriv (u N) α y)|
            + |iterDeriv (u N) α x - iterDeriv (u N) α y| := by
          have heq : iterDeriv (u m) α x - iterDeriv (u m) α y =
              ((iterDeriv (u m) α x - iterDeriv (u N) α x)
                - (iterDeriv (u m) α y - iterDeriv (u N) α y))
              + (iterDeriv (u N) α x - iterDeriv (u N) α y) := by ring
          rw [heq]
          exact abs_add_le _ _
        have h1 : |(iterDeriv (u m) α x - iterDeriv (u N) α x)
              - (iterDeriv (u m) α y - iterDeriv (u N) α y)| ≤ 1 * ‖x - y‖ ^ γ :=
          hN m hm N le_rfl α hα x hx y hy
        have h2 : |iterDeriv (u N) α x - iterDeriv (u N) α y| ≤ Cs N * ‖x - y‖ ^ γ :=
          (hCs N).2 x hx y hy
        calc |iterDeriv (u m) α x - iterDeriv (u m) α y|
            ≤ |(iterDeriv (u m) α x - iterDeriv (u N) α x)
              - (iterDeriv (u m) α y - iterDeriv (u N) α y)|
              + |iterDeriv (u N) α x - iterDeriv (u N) α y| := htri
          _ ≤ 1 * ‖x - y‖ ^ γ + Cs N * ‖x - y‖ ^ γ := add_le_add h1 h2
          _ ≤ ((∑ l ∈ Finset.range N, Cs l) + Cs N + 1) * ‖x - y‖ ^ γ := by
              rw [one_mul]
              nlinarith [hnorm, hsum0, (hCs N).1]
  -- 组装
  have hContDiff : ContDiffOn ℝ (k : ℕ∞) (L []) U := by
    have h := hgrade k le_rfl [] (by simp)
    simpa using h
  have hUnifc : ∀ α : MultiIndex n, α.length ≤ k →
      UniformContinuousOnBdd U (iterDeriv (L []) α) := by
    intro α hα
    exact uniformContinuousOnBdd_congr (fun x hx => (hiter α hα x hx).symm)
      (uniformContinuousOnBdd_of_tendstoUniformlyOn (hUnif α hα) (fun m => (hu m).1.2 α hα))
  have hHolder : ∀ α : MultiIndex n, α.length = k → HolderOn U γ (iterDeriv (L []) α) := by
    intro α hα
    obtain ⟨C, hC, hb⟩ := hboundAll α hα
    have hH : HolderOn U γ (L α) :=
      holderOn_of_tendsto_on hC hb (fun x hx => hL α (le_of_eq hα) hx)
    exact holderOn_congr (fun x hx => hiter α (le_of_eq hα) x hx) hH
  refine ⟨L [], ⟨⟨hContDiff, hUnifc⟩, hHolder⟩, ?_, ?_⟩
  · -- 上确界部分按范数收敛
    intro α hα ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hUnif α hα) ε hε)
    refine ⟨N, fun m hm x hx => ?_⟩
    have h1 : dist (iterDeriv (u m) α x) (L α x) < ε := by
      rw [dist_comm]
      exact hN m hm x hx
    rw [Real.dist_eq] at h1
    rw [hiter α hα x hx, abs_sub_comm]
    exact le_of_lt h1
  · -- Hölder 半范数部分按范数收敛
    intro α hα ε hε
    obtain ⟨N, hN⟩ := hsemi (ε / 2) (by linarith)
    refine ⟨N, fun m hm x hx y hy => ?_⟩
    have htend : Tendsto
        (fun l => (iterDeriv (u l) α x - iterDeriv (u m) α x)
          - (iterDeriv (u l) α y - iterDeriv (u m) α y)) atTop
        (𝓝 ((L α x - iterDeriv (u m) α x) - (L α y - iterDeriv (u m) α y))) :=
      ((hL α (le_of_eq hα) hx).sub tendsto_const_nhds).sub
        ((hL α (le_of_eq hα) hy).sub tendsto_const_nhds)
    have hbound : ∀ᶠ l in atTop,
        |(iterDeriv (u l) α x - iterDeriv (u m) α x)
          - (iterDeriv (u l) α y - iterDeriv (u m) α y)| ≤ (ε / 2) * ‖x - y‖ ^ γ :=
      Filter.eventually_ge_atTop N |>.mono fun l hl => by
        have h := hN m hm l hl α hα x hx y hy
        rwa [show (iterDeriv (u l) α x - iterDeriv (u m) α x)
              - (iterDeriv (u l) α y - iterDeriv (u m) α y)
            = -((iterDeriv (u m) α x - iterDeriv (u l) α x)
              - (iterDeriv (u m) α y - iterDeriv (u l) α y)) by ring, abs_neg]
    have hmain := le_of_tendsto htend.abs hbound
    rw [hiter α (le_of_eq hα) x hx, hiter α (le_of_eq hα) y hy]
    calc |(L α x - iterDeriv (u m) α x) - (L α y - iterDeriv (u m) α y)|
        ≤ (ε / 2) * ‖x - y‖ ^ γ := hmain
      _ ≤ ε * ‖x - y‖ ^ γ := by
          have hnorm : 0 ≤ ‖x - y‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) γ
          nlinarith

end LeanProject.PDE
