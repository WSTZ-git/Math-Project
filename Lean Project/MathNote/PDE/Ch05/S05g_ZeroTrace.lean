import MathNote.PDE.Ch05.S05f_Step7
import MathNote.PDE.WeakDeriv.SobolevInftyLocComplete
import MathNote.PDE.WeakDeriv.LocalFundLemma
import MathNote.PDE.WeakDeriv.WeakDerivProps

/-!
# §5.5 Step 7 的归纳与 (iii)⊇

对应 LaTeX：`contents/Chapter-05/section-05.tex`

* 第 537–546 行：`eq:ch05-证明-零延拓高阶`——`W^{k,p}_0(ℝⁿ₊)` 的零延拓属于
  `W^{k,p}(ℝⁿ)`（一般 `k`，按 `NOTES_ISSUES` 第 9 条改成收敛形式）；
* 第 645–660 行：Step 7 的 `m` 归纳（基例 `m = 1` 在 `S05e_GaussGreen.lean`，
  `T_m^+` 与分量相容在 `S05f_Step7.lean`）；
* 第 650 行：`NOTES_ISSUES` 第 25 条的代表元修正（弱导数换成在 `spt v` 外为零者）；
* 第 668–721 行：Step 8 的坐标卡拼接（`ker T_k ⊆ W^{k,p}_0(U)`）。

## 内容清单

1. **零延拓的光滑性**：`w ∈ C^∞`、`tsupport w ⊆ Ω` 时 `1_Ω·w ∈ C^∞`，且
   `D^α(1_Ω·w) = 1_Ω·D^α w`（逐点）。
2. **(a) 零延拓的高阶成员性**：`v ∈ W^{k,p}_0(Ω)`（`Ω` 为半空间）时零延拓
   `1_Ω·v ∈ W^{k,p}(ℝⁿ)`（收敛形式，不预设结论）。
3. **(b) 由各方向的一阶导数提升阶数**：`V ∈ W^{1,p}` 且各 `D_iV ∈ W^{m-1,p}` ⟹
   `V ∈ W^{m,p}`。
4. **(c) 代表元修正**：弱导数在 `tsupport v` 外几乎处处为零，故其截断是同一弱导数的
   紧支撑代表元；由此得到 `MemXm`、`TmPlusZero`、`MemWkpOn` 对整体 a.e. 相等的相容性。
5. **(d) Step 7 的归纳**。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal Pointwise

set_option maxHeartbeats 3200000
set_option linter.unusedVariables false

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 零延拓的光滑性与迭代导数 -/

/-- 开半空间 `{xᵢ > 0}` 是开集。 -/
theorem isOpen_traceHalfSpaceAt (i : Fin n) : IsOpen (traceHalfSpaceAt i) :=
  isOpen_lt continuous_const (by fun_prop)

/-- 在 `tsupport w` 之外，`w` 的任意零延拓（在 `Ω` 内取 `w`、在 `Ω` 外取 `0`）取值为零。 -/
theorem indicator_eq_zero_of_notMem_tsupport {Ω : Set (traceRn n)} {w : traceRn n → ℝ}
    {x : traceRn n} (hx : x ∉ tsupport w) : Ω.indicator w x = 0 := by
  by_cases hxΩ : x ∈ Ω
  · rw [Set.indicator_of_mem hxΩ]
    exact image_eq_zero_of_notMem_tsupport hx
  · rw [Set.indicator_of_notMem hxΩ]

/-- 闭集上取零的截断的支集：`tsupport (1_s·g) ⊆ s`。 -/
theorem tsupport_indicator_subset_of_isClosed {s : Set (traceRn n)} (hs : IsClosed s)
    {g : traceRn n → ℝ} : tsupport (s.indicator g) ⊆ s :=
  closure_minimal (fun x hx => by
    by_contra hxs
    exact hx (Set.indicator_of_notMem hxs g)) hs

/-- **零延拓的光滑性**：`w ∈ C^∞(ℝⁿ)` 且 `tsupport w ⊆ Ω`（`Ω` 开）时，
`1_Ω·w` 仍是 `C^∞` 的。

证明：`Ω` 与开集 `(tsupport w)ᶜ` 覆盖 `ℝⁿ`；在前者上 `1_Ω·w = w`，在后者上它恒为 `0`。 -/
theorem contDiff_indicator_of_tsupport_subset {Ω : Set (traceRn n)} (hΩ : IsOpen Ω)
    {w : traceRn n → ℝ} (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hsub : tsupport w ⊆ Ω) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (Ω.indicator w) := by
  have hunion : Ω ∪ (tsupport w)ᶜ = Set.univ := by
    refine Set.eq_univ_of_forall (fun x => ?_)
    by_cases hx : x ∈ Ω
    · exact Or.inl hx
    · exact Or.inr (fun hc => hx (hsub hc))
  refine contDiff_of_contDiffOn_union_of_isOpen ?_ ?_ hunion hΩ
    (isClosed_tsupport w).isOpen_compl
  · refine hw.contDiffOn.congr (fun x hx => ?_)
    rw [Set.indicator_of_mem hx]
  · refine (contDiffOn_const (c := (0 : ℝ)) (s := (tsupport w)ᶜ)).congr (fun x hx => ?_)
    exact indicator_eq_zero_of_notMem_tsupport hx

/-- **零延拓的迭代导数**：`w ∈ C^∞`、`tsupport w ⊆ Ω`（`Ω` 开）时
`D^α(1_Ω·w) = 1_Ω·D^α w` 逐点成立。

证明：左边是 `C^∞` 的（`contDiff_indicator_of_tsupport_subset`）。在 `Ω` 内，
`1_Ω·w - w` 在 `x` 的一个邻域上恒为零，故其各阶导数在 `x` 处为零
（`iterDeriv_eventuallyEq_zero` + `iterDeriv_sub'`）；在 `Ω` 外，左边在 `x` 的
一个邻域（含于 `(tsupport w)ᶜ`）上恒为零，右边因 `x ∉ Ω` 也取零。 -/
theorem iterDeriv_indicator_of_tsupport_subset {Ω : Set (traceRn n)} (hΩ : IsOpen Ω)
    {w : traceRn n → ℝ} (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hsub : tsupport w ⊆ Ω)
    (is : MultiIndex n) :
    iterDeriv (Ω.indicator w) is = Ω.indicator (iterDeriv w is) := by
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞)) (Ω.indicator w) :=
    contDiff_indicator_of_tsupport_subset hΩ hw hsub
  funext x
  by_cases hx : x ∈ Ω
  · have hEq : (Ω.indicator w) - w =ᶠ[𝓝 x] 0 := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      show (Ω.indicator w) y - w y = 0
      rw [Set.indicator_of_mem hy, sub_self]
    have h1 : iterDeriv ((Ω.indicator w) - w) is x = 0 :=
      (iterDeriv_eventuallyEq_zero ((Ω.indicator w) - w) is hEq).eq_of_nhds
    rw [iterDeriv_sub' is hF hw] at h1
    rw [Set.indicator_of_mem hx]
    linarith
  · have hx' : x ∈ (tsupport w)ᶜ := fun hc => hx (hsub hc)
    have hzero1 : (Ω.indicator w) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hx'] with y hy
      exact indicator_eq_zero_of_notMem_tsupport hy
    have h2 : iterDeriv (Ω.indicator w) is x = 0 :=
      (iterDeriv_eventuallyEq_zero (Ω.indicator w) is hzero1).eq_of_nhds
    rw [h2, Set.indicator_of_notMem hx]

/-! ## 2. (a) 零延拓的高阶成员性（`eq:ch05-证明-零延拓高阶`，第 537–546 行） -/

/-- **零延拓在 `L^p(ℝⁿ)` 中的差**：`1_Ω·f - 1_Ω·g = 1_Ω·(f - g)`，故其 `L^p(ℝⁿ)` 范数
等于 `f - g` 在 `Ω` 上的 `L^p` 范数。 -/
theorem eLpNorm_indicator_sub_indicator_eq {p : ℝ≥0∞} {i : Fin n}
    {f g : traceRn n → ℝ} :
    eLpNorm ((traceHalfSpaceAt i).indicator f - (traceHalfSpaceAt i).indicator g) p volume
      = eLpNorm (f - g) p (volume.restrict (traceHalfSpaceAt i)) := by
  have hfun : ((traceHalfSpaceAt i).indicator f - (traceHalfSpaceAt i).indicator g)
      = (traceHalfSpaceAt i).indicator (f - g) := by
    funext x
    by_cases hx : x ∈ traceHalfSpaceAt i
    · simp only [Pi.sub_apply, Set.indicator_of_mem hx]
    · simp only [Pi.sub_apply, Set.indicator_of_notMem hx, sub_self]
  rw [hfun, eLpNorm_indicator_eq_eLpNorm_restrict
    (measurableSet_traceHalfSpaceAt i).nullMeasurableSet]

/-- **射流的 `L^p` 极限给出 `W^{k,p}(ℝⁿ)` 成员性**（收敛形式，不用面积公式）。

设 `Fₘ` 是 `C_c^∞` 函数列、`G` 是一族函数，使对每个 `|α| ≤ k`，
`D^α Fₘ → G_α` 于 `L^p(ℝⁿ)`。则 `G_∅ ∈ W^{k,p}(ℝⁿ)`，其各阶弱导数就是 `G_α`。

证明：逐多指标归纳。`D^α Fₘ → G_α` 的 `L^p` 收敛给 `G_α ∈ L^p`；每一步用
`extHasWeakDerivOn.of_tendsto_eLpNorm`（`L^p` 收敛下弱导数封闭）把
`HasWeakDeriv (G_is) (G_{i::is}) i` 传过去，而 `Fₘ` 的经典导数就是其弱导数
（`hasWeakDeriv_of_contDiff`）。 -/
theorem memWkpOn_of_tendsto_iterDeriv {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {G : MultiIndex n → traceRn n → ℝ} {Fm : ℕ → traceRn n → ℝ}
    (hFm : ∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (Fm m) ∧ HasCompactSupport (Fm m))
    (hconv : ∀ is : MultiIndex n, is.length ≤ k →
      Tendsto (fun m => eLpNorm (iterDeriv (Fm m) is - G is) p volume) atTop (nhds 0)) :
    MemWkpOn p k Set.univ (G []) := by
  classical
  -- `G_α` 的 `L^p` 归属
  have hGmem : ∀ is : MultiIndex n, is.length ≤ k → MemLp (G is) p volume := by
    intro is his
    obtain ⟨m, hm⟩ := (ENNReal.tendsto_nhds_zero.mp (hconv is his) 1 one_pos).exists
    have hdiff : eLpNorm (G is - iterDeriv (Fm m) is) p volume ≤ 1 := by
      rw [show G is - iterDeriv (Fm m) is = -(iterDeriv (Fm m) is - G is) from
        (neg_sub _ _).symm, eLpNorm_neg]
      exact hm
    have hiter : MemLp (iterDeriv (Fm m) is) p volume :=
      (contDiff_iterDeriv (hFm m).1 is).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_iterDeriv (hFm m).2 is)
    refine memLp_iff.mpr ?_
    calc eLpNorm (G is) p volume
        = eLpNorm ((G is - iterDeriv (Fm m) is) + iterDeriv (Fm m) is) p volume :=
          eLpNorm_congr_ae (Eventually.of_forall (fun x => by
            simp only [Pi.sub_apply, Pi.add_apply]; ring))
      _ ≤ eLpNorm (G is - iterDeriv (Fm m) is) p volume
            + eLpNorm (iterDeriv (Fm m) is) p volume := eLpNorm_add_le hp1
      _ < ⊤ := ENNReal.add_lt_top.mpr
          ⟨lt_of_le_of_lt hdiff ENNReal.one_lt_top, hiter.eLpNorm_lt_top⟩
  -- 逐多指标的弱导数
  have hmulti : ∀ is : MultiIndex n, is.length ≤ k → HasWeakDerivMulti (G []) is (G is) := by
    intro is
    induction is with
    | nil => intro _; rfl
    | cons i is ih =>
        intro his
        have hlen : is.length ≤ k := by
          simp only [List.length_cons] at his
          omega
        have hstep : HasWeakDeriv (G is) (G (i :: is)) i := by
          have hwit : ∀ m, extHasWeakDerivOn (iterDeriv (Fm m) is)
              (iterDeriv (Fm m) (i :: is)) Set.univ i := by
            intro m
            rw [iterDeriv_cons]
            exact extHasWeakDerivOn.of_hasWeakDeriv
              (hasWeakDeriv_of_contDiff (contDiff_iterDeriv (hFm m).1 is) i)
          have hres := extHasWeakDerivOn.of_tendsto_eLpNorm (n := n) hp1 (Ω := Set.univ)
            (i := i) hwit
            (fun m => (contDiff_iterDeriv (hFm m).1 is).continuous
                |>.memLp_of_hasCompactSupport (hasCompactSupport_iterDeriv (hFm m).2 is))
            (fun m => (contDiff_iterDeriv (hFm m).1 (i :: is)).continuous
                |>.memLp_of_hasCompactSupport (hasCompactSupport_iterDeriv (hFm m).2 (i :: is)))
            (by simpa only [Measure.restrict_univ] using hGmem is hlen)
            (by simpa only [Measure.restrict_univ] using hGmem (i :: is) his)
            (by simpa only [Measure.restrict_univ] using hconv is hlen)
            (by simpa only [Measure.restrict_univ] using hconv (i :: is) his)
          exact (extHasWeakDerivOn_iff_hasWeakDeriv
            ((hGmem is hlen).locallyIntegrable hp1)
            ((hGmem (i :: is) his).locallyIntegrable hp1)).mp hres
        exact ⟨G is, ih hlen, hstep⟩
  intro is his
  refine ⟨G is, hmulti is his, ?_⟩
  simpa using hGmem is his

/-- **(a) 零延拓的高阶成员性**（`eq:ch05-证明-零延拓高阶`，第 537–546 行，按
`NOTES_ISSUES` 第 9 条改成收敛形式）：

设 `Ω = {xᵢ > 0}`。若 `v ∈ W^{k,p}_0(Ω)`，则其零延拓 `1_Ω·v` 属于 `W^{k,p}(ℝⁿ)`。

证明按笔记的收敛形式：取 `v_m ∈ C_c^∞(Ω)` 使 `D^α v_m → D^α v` 于 `L^p(Ω)`
（`|α| ≤ k`）。零延拓 `1_Ω·v_m` 是 `C_c^∞(ℝⁿ)` 的，且
`D^α(1_Ω·v_m) = 1_Ω·D^α v_m → 1_Ω·D^α v` 于 `L^p(ℝⁿ)`。再用
`memWkpOn_of_tendsto_iterDeriv` 取得极限的弱导数 —— 全程不预设 `1_Ω·v` 可微。 -/
theorem memWkpOn_univ_indicator_of_memWkp0On {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {i : Fin n} {v : traceRn n → ℝ}
    (h0 : MemWkp0On p k (traceHalfSpaceAt i) v) :
    MemWkpOn p k Set.univ (Set.indicator (traceHalfSpaceAt i) v) := by
  classical
  obtain ⟨hV, uₘ, huₘ, hseq⟩ := h0
  -- 零延拓的函数列与射流
  set F : ℕ → traceRn n → ℝ := fun m => (traceHalfSpaceAt i).indicator (uₘ m) with hFdef
  set G : MultiIndex n → traceRn n → ℝ := fun is => (traceHalfSpaceAt i).indicator (cbJet hV is)
    with hGdef
  have hFm : ∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (F m) ∧ HasCompactSupport (F m) := by
    intro m
    exact ⟨contDiff_indicator_of_tsupport_subset (isOpen_traceHalfSpaceAt i)
        (huₘ m).1 (huₘ m).2.2, hasCompactSupport_indicator (huₘ m).2.1⟩
  have hGnil : G [] = (traceHalfSpaceAt i).indicator v := by
    rw [hGdef]
    simp only [cbJet_nil]
  have hconv : ∀ is : MultiIndex n, is.length ≤ k →
      Tendsto (fun m => eLpNorm (iterDeriv (F m) is - G is) p volume) atTop (nhds 0) := by
    intro is his
    have hEq : ∀ m, eLpNorm (iterDeriv (F m) is - G is) p volume
        = eLpNorm (iterDeriv (uₘ m) is - cbJet hV is) p
            (volume.restrict (traceHalfSpaceAt i)) := by
      intro m
      rw [show iterDeriv (F m) is = (traceHalfSpaceAt i).indicator (iterDeriv (uₘ m) is) from
        iterDeriv_indicator_of_tsupport_subset (isOpen_traceHalfSpaceAt i)
          (huₘ m).1 (huₘ m).2.2 is,
        show G is = (traceHalfSpaceAt i).indicator (cbJet hV is) from rfl]
      exact eLpNorm_indicator_sub_indicator_eq
    obtain ⟨g, hg, hlim⟩ := hseq is his
    have hae : g =ᵐ[volume] cbJet hV is := hg.ae_eq (cbJet_spec hV his)
    have hlim' : Tendsto (fun m => eLpNorm (iterDeriv (uₘ m) is - cbJet hV is) p
        (volume.restrict (traceHalfSpaceAt i))) atTop (nhds 0) := by
      refine hlim.congr' (Eventually.of_forall (fun m => ?_))
      exact eLpNorm_congr_ae
        ((EventuallyEq.refl _ (fun x => iterDeriv (uₘ m) is x)).sub (ae_restrict_of_ae hae))
    exact hlim'.congr' (Eventually.of_forall (fun m => (hEq m).symm))
  have hres := memWkpOn_of_tendsto_iterDeriv hp1 (k := k) (G := G) (Fm := F) hFm hconv
  rwa [hGnil] at hres

/-! ## 3. (b) 由各方向的一阶导数提升阶数 -/

/-- **(b) 阶数提升**：若 `V ∈ W^{1,p}(ℝⁿ)` 且对每个坐标方向 `i`，`D_iV`（弱导数）
属于 `W^{m-1,p}(ℝⁿ)`，则 `V ∈ W^{m,p}(ℝⁿ)`。

证明：对 `α ≠ []` 写 `α = is ++ [i]`，则 `D^α V = D^{is}(D_iV)`；由
`D_iV ∈ W^{m-1,p}` 与 `|is| = |α| - 1 ≤ m - 1`，`D^{is}(D_iV)` 是 `L^p` 的弱导数
（`MemWkpOn.exists_memLp_weakDeriv`），再由 `HasWeakDerivMulti.append_right` 合并。 -/
theorem memWkpOn_of_one_and_derivs {p : ℝ≥0∞} {m : ℕ} (hm : 1 ≤ m)
    {V : traceRn n → ℝ} (hV : MemWkpOn p 1 Set.univ V)
    {D : Fin n → traceRn n → ℝ}
    (hD : ∀ i : Fin n, HasWeakDeriv V (D i) i ∧ MemWkpOn p (m - 1) Set.univ (D i)) :
    MemWkpOn p m Set.univ V := by
  classical
  intro is his
  rcases List.eq_nil_or_concat is with rfl | ⟨is', i, rfl⟩
  · obtain ⟨g, hg, hmem⟩ := hV [] (Nat.zero_le 1)
    refine ⟨V, rfl, ?_⟩
    rw [show g = V from hg] at hmem
    exact hmem
  · have hlen : is'.length ≤ m - 1 := by
      have h : (is'.concat i).length = is'.length + 1 := by simp
      omega
    obtain ⟨w, hw, hwmem⟩ := MemWkpOn.exists_memLp_weakDeriv (hD i).2 (α := is') hlen
    refine ⟨w, ?_, hwmem⟩
    rw [List.concat_eq_append]
    exact HasWeakDerivMulti.append_right (hasWeakDerivMulti_singleton (hD i).1) hw

/-! ## 4. (c) 代表元修正与 a.e. 相容性（`NOTES_ISSUES` 第 25 条） -/

/-- **弱导数在函数取零的开集上 a.e. 为零**。

设 `u` 在开集 `O` 上逐点为零，`g` 是 `u` 的 `is` 阶弱导数，则 `g =ᵐ 0` 于 `O`。 -/
theorem HasWeakDerivMulti.ae_eq_zero_on_of_eq_zero {O : Set (traceRn n)} (hO : IsOpen O)
    {u g : traceRn n → ℝ} {is : MultiIndex n}
    (hu : ∀ x ∈ O, u x = 0) (h : HasWeakDerivMulti u is g) :
    g =ᵐ[volume.restrict O] 0 := by
  induction is generalizing g with
  | nil =>
      change g = u at h
      filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
      show g x = 0
      rw [h, hu x hx]
  | cons i is ih =>
      obtain ⟨h', hh', hg'⟩ := h
      have hzero : h' =ᵐ[volume.restrict O] 0 := ih hh'
      exact extHasWeakDerivOn.ae_eq_zero_of_ae_eq_zero hO hzero
        ((hg'.2.1).locallyIntegrableOn O) (extHasWeakDerivOn.of_hasWeakDeriv hg')

/-- **(c) 弱导数在 `tsupport v` 外几乎处处为零**（`NOTES_ISSUES` 第 25 条的内容）。 -/
theorem cbJet_ae_eq_zero_sdiff_tsupport {p : ℝ≥0∞} {m : ℕ} {i : Fin n} {v : traceRn n → ℝ}
    (hv : MemWkpOn p m (traceHalfSpaceAt i) v) {is : MultiIndex n} (his : is.length ≤ m) :
    cbJet hv is =ᵐ[volume.restrict (tsupport v)ᶜ] 0 :=
  HasWeakDerivMulti.ae_eq_zero_on_of_eq_zero (isClosed_tsupport v).isOpen_compl
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx) (cbJet_spec hv his)

/-- **(c) 紧支撑代表元**：`Set.indicator (tsupport v) (cbJet hv is)` 与 `cbJet hv is`
几乎处处相等，且具紧支撑。 -/
theorem indicator_tsupport_ae_eq_cbJet {p : ℝ≥0∞} {m : ℕ} {i : Fin n} {v : traceRn n → ℝ}
    (hv : MemWkpOn p m (traceHalfSpaceAt i) v) {is : MultiIndex n} (his : is.length ≤ m) :
    Set.indicator (tsupport v) (cbJet hv is) =ᵐ[volume] cbJet hv is := by
  have hS : MeasurableSet (tsupport v) := (isClosed_tsupport v).measurableSet
  have hg0 : ∀ᵐ x ∂volume, x ∉ tsupport v → cbJet hv is x = 0 :=
    (ae_restrict_iff' hS.compl).mp (cbJet_ae_eq_zero_sdiff_tsupport hv his)
  filter_upwards [hg0] with x hx
  by_cases hxs : x ∈ tsupport v
  · rw [Set.indicator_of_mem hxs]
  · rw [Set.indicator_of_notMem hxs, hx hxs]

/-- **非空多指标的弱导数对 a.e. 相等不变**。 -/
theorem exists_hasWeakDerivMulti_congr_ae {u u' : traceRn n → ℝ} (is : MultiIndex n)
    (hne : is ≠ []) {g : traceRn n → ℝ} (hu : u =ᵐ[volume] u')
    (h : HasWeakDerivMulti u is g) :
    ∃ g', HasWeakDerivMulti u' is g' ∧ g' =ᵐ[volume] g := by
  induction is generalizing g with
  | nil => exact absurd rfl hne
  | cons i is ih =>
      obtain ⟨h', hh', hg'⟩ := h
      rcases is with _ | ⟨j, is'⟩
      · refine ⟨g, ⟨u', rfl, ?_⟩, EventuallyEq.refl _ _⟩
        rw [show h' = u from hh'] at hg'
        exact HasWeakDeriv.congr hg' hu (EventuallyEq.refl _ _)
      · obtain ⟨h'', hh'', hh'e⟩ := ih (by simp) hh'
        exact ⟨g, ⟨h'', hh'', HasWeakDeriv.congr hg' hh'e.symm (EventuallyEq.refl _ _)⟩,
          EventuallyEq.refl _ _⟩
/-- **`MemWkpOn` 对整体 a.e. 相等不变**。 -/
theorem MemWkpOn.congr_ae {p : ℝ≥0∞} {k : ℕ} {Ω : Set (traceRn n)} {u u' : traceRn n → ℝ}
    (hu : u =ᵐ[volume] u') (h : MemWkpOn p k Ω u) : MemWkpOn p k Ω u' := by
  intro is his
  rcases is with _ | ⟨i, is'⟩
  · obtain ⟨g, hg, hmem⟩ := h [] (Nat.zero_le k)
    refine ⟨u', rfl, ?_⟩
    rw [show g = u from hg] at hmem
    exact MemLp.ae_eq (ae_restrict_of_ae hu) hmem
  · obtain ⟨g, hg, hmem⟩ := h (i :: is') his
    obtain ⟨g', hg', hge⟩ := exists_hasWeakDerivMulti_congr_ae (i :: is') (by simp) hu hg
    exact ⟨g', hg', MemLp.ae_eq (ae_restrict_of_ae hge.symm) hmem⟩

/-- **`XmAdmissible` 对整体 a.e. 相等不变**。 -/
theorem XmAdmissible.congr_ae {p : ℝ≥0∞} {m : ℕ} {i : Fin n} {v v' : traceRn n → ℝ}
    {φ : ℕ → traceRn n → ℝ} (hv : v =ᵐ[volume] v')
    (h : XmAdmissible p m i v φ) : XmAdmissible p m i v' φ := by
  refine ⟨h.1, fun is his => ?_⟩
  obtain ⟨g, hg, hlim⟩ := h.2 is his
  rcases is with _ | ⟨j, is'⟩
  · refine ⟨v', rfl, ?_⟩
    rw [show g = v from hg] at hlim
    refine hlim.congr' (Eventually.of_forall (fun t => eLpNorm_congr_ae ?_))
    filter_upwards [ae_restrict_of_ae hv.symm] with x hx
    rw [hx]
  · obtain ⟨g', hg', hge⟩ := exists_hasWeakDerivMulti_congr_ae (j :: is') (by simp) hv hg
    refine ⟨g', hg', hlim.congr' (Eventually.of_forall (fun t => eLpNorm_congr_ae ?_))⟩
    filter_upwards [ae_restrict_of_ae hge] with x hx
    rw [hx]
/-- **`MemXm` 对整体 a.e. 相等不变**。 -/
theorem MemXm.congr_ae {p : ℝ≥0∞} {m : ℕ} {i : Fin n} {v v' : traceRn n → ℝ}
    (hv : v =ᵐ[volume] v') (h : MemXm p m i v) : MemXm p m i v' :=
  ⟨MemWkpOn.congr_ae hv h.1, h.2.imp (fun _ hφ => XmAdmissible.congr_ae hv hφ)⟩

/-- **`TmPlusZero` 对整体 a.e. 相等不变**。 -/
theorem TmPlusZero.congr_ae {p : ℝ≥0∞} {m : ℕ} {i : Fin n} {v v' : traceRn n → ℝ}
    (hv : v =ᵐ[volume] v') (h : TmPlusZero p m i v) : TmPlusZero p m i v' :=
  fun φ hφ is his => h φ (XmAdmissible.congr_ae hv.symm hφ) is his

/-! ## 5. (d) Step 7 的归纳（第 641–666 行） -/

/-- **(d) Step 7**（`eq:ch05-证明-高阶零迹`）：设 `v ∈ X_m`、`T_m^+v = 0`、`v` 紧支撑，
则 `v` 的零延拓属于 `W^{m,p}_0(ℝⁿ₊)`。

归纳（`m = 1` 是 `memWkp0On_indicator_of_traceZero`）：设 `m ≥ 2` 且结论对 `m-1` 成立。
由 `T_m^+v = 0` 得 `T_1^+v = 0`，故（Step 6）`V ∈ W^{1,p}(ℝⁿ)` 且
`D_iV = 1_Ω·D_iv`。对每个 `i`，`D_iv` 换成在 `tsupport v` 外为零的代表元后仍属
`X_{m-1}`（第 25 条修正），且 `T_{m-1}^+(D_iv) = 0`（`tmPlusZero_cbJet_singleton`），
由归纳假设 `D_iv ∈ W^{m-1,p}_0`，再用 (a) 得其零延拓属 `W^{m-1,p}(ℝⁿ)`。于是
`V` 与其各方向的一阶弱导数都在 `W^{m-1,p}` 中，由 (b) 得 `V ∈ W^{m,p}(ℝⁿ)`，
最后由平移–磨光逼近断言（`memWkp0On_halfSpace_of_zeroExtension`）得 `v ∈ W^{m,p}_0`。 -/
theorem memWkp0On_indicator_of_traceZero_gen {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) :
    ∀ (m : ℕ), 1 ≤ m → ∀ {i : Fin n} {v : traceRn n → ℝ},
      MemXm p m i v → TmPlusZero p m i v → HasCompactSupport v →
      MemWkp0On p m (traceHalfSpaceAt i) (Set.indicator (traceHalfSpaceAt i) v) := by
  -- 以 `m = k + 1` 重述，便于对 `k` 作归纳
  have key : ∀ k : ℕ, ∀ {i : Fin n} {v : traceRn n → ℝ},
      MemXm p (k + 1) i v → TmPlusZero p (k + 1) i v → HasCompactSupport v →
      MemWkp0On p (k + 1) (traceHalfSpaceAt i) (Set.indicator (traceHalfSpaceAt i) v) := by
    intro k
    induction k with
    | zero =>
        intro i v hv hzero hc
        exact memWkp0On_indicator_of_traceZero hp1 hptop hv hzero hc
    | succ k ih =>
        intro i v hv hzero hc
        classical
        have hm2 : 2 ≤ k + 2 := by omega
        -- ── Step 6（第 645 行）：`T_1^+v = 0`，故 `V ∈ W^{1,p}(ℝⁿ)` ──
        have hzero1 : TmPlusZero p 1 i v :=
          TmPlusZero.mono hp1 (m := k + 2) (m' := 1) le_rfl (by omega) hv hzero
        have hV1 : MemWkpOn p 1 Set.univ (Set.indicator (traceHalfSpaceAt i) v) :=
          memWkpOn_univ_indicator_of_traceZero hp1 (MemXm.mono (by omega) hv) hzero1
        -- ── 第 650 行：`D_iv ∈ W^{m-1,p}_0`，其零延拓属 `W^{m-1,p}(ℝⁿ)` ──
        have hD : ∀ j : Fin n,
            HasWeakDeriv (Set.indicator (traceHalfSpaceAt i) v)
                (Set.indicator (traceHalfSpaceAt i) (cbJet hv.1 [j])) j ∧
              MemWkpOn p ((k + 2) - 1) Set.univ
                (Set.indicator (traceHalfSpaceAt i) (cbJet hv.1 [j])) := by
          intro j
          -- `m` 阶与 `1` 阶射流给出的 `D_jv` 只差一个零测集
          have hm1 : MemXm p 1 i v := MemXm.mono (by omega) hv
          have hjetae : cbJet hm1.1 [j] =ᵐ[volume] cbJet hv.1 [j] :=
            HasWeakDerivMulti.ae_eq (cbJet_spec hm1.1 (by simp)) (cbJet_spec hv.1 (by simp))
          have hia : Set.indicator (traceHalfSpaceAt i) (cbJet hm1.1 [j])
              =ᵐ[volume] Set.indicator (traceHalfSpaceAt i) (cbJet hv.1 [j]) := by
            filter_upwards [hjetae] with x hx
            by_cases hxΩ : x ∈ traceHalfSpaceAt i
            · rw [Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxΩ, hx]
            · rw [Set.indicator_of_notMem hxΩ, Set.indicator_of_notMem hxΩ]
          constructor
          · exact HasWeakDeriv.congr
              (hasWeakDeriv_indicator_of_traceZero hp1 hm1 hzero1 j) (EventuallyEq.refl _ _) hia
          · -- 第 25 条的修正：在 `tsupport v` 外为零的紧支撑代表元（以 `1` 阶射流为基准）
            have hXm : MemXm p (k + 1) i (cbJet hm1.1 [j]) := by
              have h := memXm_cbJet_singleton (j := j) (m := k + 2) hm2 hv
              rw [show k + 2 - 1 = k + 1 from by omega] at h
              exact MemXm.congr_ae hjetae h
            have hZero : TmPlusZero p (k + 1) i (cbJet hm1.1 [j]) := by
              have h := tmPlusZero_cbJet_singleton (j := j) hp1 (m := k + 2) hm2 hv hzero
              rw [show k + 2 - 1 = k + 1 from by omega] at h
              exact TmPlusZero.congr_ae hjetae h
            set d : traceRn n → ℝ := Set.indicator (tsupport v) (cbJet hm1.1 [j]) with hddef
            have hdae : d =ᵐ[volume] cbJet hm1.1 [j] :=
              indicator_tsupport_ae_eq_cbJet hm1.1 (by simp)
            have hdc : HasCompactSupport d := by
              have hsub : tsupport d ⊆ tsupport v := by
                rw [hddef]
                exact tsupport_indicator_subset_of_isClosed (isClosed_tsupport v)
              exact hc.isCompact.of_isClosed_subset (isClosed_tsupport d) hsub
            have hstep : MemWkp0On p (k + 1) (traceHalfSpaceAt i)
                (Set.indicator (traceHalfSpaceAt i) d) :=
              ih (MemXm.congr_ae hdae.symm hXm) (TmPlusZero.congr_ae hdae.symm hZero) hdc
            have hmem : MemWkpOn p (k + 1) Set.univ
                (Set.indicator (traceHalfSpaceAt i) d) := by
              have h := memWkpOn_univ_indicator_of_memWkp0On hp1 hstep
              rwa [Set.indicator_indicator, Set.inter_self] at h
            have hcongr : Set.indicator (traceHalfSpaceAt i) d
                =ᵐ[volume] Set.indicator (traceHalfSpaceAt i) (cbJet hv.1 [j]) := by
              filter_upwards [hdae, hjetae] with x hx1 hx2
              by_cases hxΩ : x ∈ traceHalfSpaceAt i
              · rw [Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxΩ, hx1, hx2]
              · rw [Set.indicator_of_notMem hxΩ, Set.indicator_of_notMem hxΩ]
            rw [show k + 2 - 1 = k + 1 from by omega]
            exact MemWkpOn.congr_ae hcongr hmem
        -- ── (b)：`V ∈ W^{m,p}(ℝⁿ)` ──
        have hV : MemWkpOn p (k + 2) Set.univ (Set.indicator (traceHalfSpaceAt i) v) :=
          memWkpOn_of_one_and_derivs (m := k + 2) (by omega) hV1 hD
        -- ── 平移–磨光逼近断言（第 551–639 行） ──
        exact memWkp0On_halfSpace_of_zeroExtension hp1 hptop (by omega) hV
          (fun x hx => Set.indicator_of_notMem hx v) (hasCompactSupport_indicator hc)
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact key k

end LeanProject.PDE
