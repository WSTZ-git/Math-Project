import MathNote.PDE.Ch05.S05c_Assembly
import MathNote.PDE.Trace.TraceKernel
import MathNote.PDE.WeakDeriv.WkpNormCompare
import MathNote.PDE.TimeCalculus.BetterSpaceMapZeroTrace

/-!
# 第 5 章 §5 迹定理主定理：一般 `k` 的迹算子（Step 3–4）

对应 LaTeX：`contents/Chapter-05/section-05.tex`
`theorem:ch05-零迹函数-一般`（第 10–52 行）的证明 Step 3（第 272–350 行）与 Step 4（第 351–361 行）。

## 本文件的内容

1. **Step 3 的核心恒等式**（`eq:ch05-证明-Tk分量恒等`，第 313–325 行）：
   `T_k u` 的第 `α` 个分量等于 `T(D^α u)`（`T := T_1`）。
   据此把已在库中证成的 `k = 1` 迹算子核心 `traceOperatorCore p 1 U`
   提升为**一般 `k`** 的 `traceOperatorCore p k U`：
   存在有界线性算子 `T_k : W^{k,p}(U) → ∏_{|α|≤k-1} L^p(∂U;σ)`，满足
   * (1) `u ∈ C^k(Ū)` 时 `T_k u = (D^α u|_{∂U})_{|α|≤k-1}`（`eq:ch05-证明-Ck一致`）；
   * (2) `‖T_k u‖ ≤ C‖u‖_{W^{k,p}(U)}`（`eq:ch05-一般零迹-迹估计`）。
2. **Step 4**（第 351–361 行）：`W^{k,p}_0(U) ⊆ ker T_k`，即 `eq:ch05-证明-包含1`。

## 关于面积公式

笔记 Step 2（第 136–142 行）用一般 `C¹` 映射的 Hausdorff 面积公式
（`eq:ch05-证明-曲面Jacobi`）把边界积分化为 `ℝ^{n-1}` 上的 Lebesgue 积分。
**本文件的路线不使用该公式**：`T_k` 由 Step 3 的恒等式
`T_k u = (T(D^α u))_{|α|≤k-1}` 直接定义，(2) 由 `T` 的 (2) 与半范数的单调性得到。
故本文件不需要任何面积公式假设。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

/-! ## 1. 有限阶 `C^k` 函数的经典导数就是弱导数 -/

/-- 有限阶：`u ∈ C^m` 时 `iterDeriv u is` 是 `C^r` 的（`|is| + r ≤ m`）。 -/
theorem contDiff_iterDeriv_fin {m : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (m : ℕ∞) u) :
    ∀ (is : MultiIndex n) (r : ℕ), is.length + r ≤ m →
      ContDiff ℝ (r : ℕ∞) (iterDeriv u is) := by
  intro is
  induction is with
  | nil =>
      intro r hr
      have hrm : r ≤ m := by simpa using hr
      simpa using hu.of_le (by exact_mod_cast hrm)
  | cons i is ih =>
      intro r hr
      rw [iterDeriv_cons]
      have hr1 : is.length + (r + 1) ≤ m := by
        simp only [List.length_cons] at hr
        omega
      have h1 : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (iterDeriv u is) := ih (r + 1) hr1
      have h3 : ContDiff ℝ ((r : ℕ∞) + 1) (iterDeriv u is) := h1
      have h2 : ContDiff ℝ (r : ℕ∞) (fderiv ℝ (iterDeriv u is)) :=
        h3.fderiv_right (m := (r : ℕ∞)) le_rfl
      exact h2.clm_apply contDiff_const

/-- **有限阶：`C^m` 函数的 `iterDeriv` 是弱导数**（`hasWeakDerivMulti_iterDeriv` 的有限阶版）。 -/
theorem hasWeakDerivMulti_iterDeriv_fin {m : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (m : ℕ∞) u) :
    ∀ (is : MultiIndex n), is.length ≤ m → HasWeakDerivMulti u is (iterDeriv u is) := by
  intro is
  induction is with
  | nil => intro _; exact rfl
  | cons i is ih =>
      intro hlen
      rw [iterDeriv_cons]
      have his : is.length ≤ m := by
        simp only [List.length_cons] at hlen
        omega
      refine ⟨iterDeriv u is, ih his, ?_⟩
      have hc1 : ContDiff ℝ (1 : ℕ∞) (iterDeriv u is) := by
        have h := contDiff_iterDeriv_fin hu is 1 (by
          simp only [List.length_cons] at hlen
          omega)
        simpa using h
      exact hasWeakDeriv_of_contDiff_one hc1 i

/-- **有限阶的紧支撑光滑函数属于 `W^{m,p}`**（`memWkpOn_of_contDiff_of_hasCompactSupport`
的有限阶版）。 -/
theorem memWkpOn_of_contDiff_fin_of_hasCompactSupport {m : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ (m : ℕ∞) w)
    (hc : HasCompactSupport w) (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    MemWkpOn p m Ω w := by
  intro is his
  refine ⟨iterDeriv w is, hasWeakDerivMulti_iterDeriv_fin hw is his, ?_⟩
  have hcont : Continuous (iterDeriv w is) := by
    have h := (contDiff_iterDeriv_fin hw is 0 (by omega)).continuous
    simpa using h
  exact (hcont.memLp_of_hasCompactSupport (hasCompactSupport_iterDeriv hc is)).mono_measure
    Measure.restrict_le_self

/-! ## 2. 截断乘积在有限阶下的整体光滑性 -/

/-- **截断乘积的整体 `C^m` 性**：`u` 在开集 `V` 上 `C^m`、`K ⊆ V` 紧，则存在开集 `V₀ ⊇ K`
与 `θ ∈ C_c^∞`，使 `θ = 1` 于 `V₀`、`tsupport θ ⊆ V`、`0 ≤ θ ≤ 1`，且 `θ·u` 整体 `C^m`。 -/
theorem exists_cutoff_mul_contDiff {m : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKV : K ⊆ V)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ (m : ℕ∞) u V) :
    ∃ (V₀ : Set (EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen V₀ ∧ K ⊆ V₀ ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ V ∧ (∀ x, 0 ≤ θ x) ∧ (∀ x, θ x ≤ 1) ∧ (∀ x ∈ V₀, θ x = 1) ∧
      ContDiff ℝ (m : ℕ∞) (fun x => θ x * u x) := by
  obtain ⟨V₀, hV₀o, hKV₀, -, θ, hθcd, hθc, hθs, hθ0, hθ1, hθν⟩ :=
    exists_smoothPartitionOfUnity_compact hV hK hKV
  refine ⟨V₀, θ, hV₀o, hKV₀, hθcd, hθc, hθs, hθ0, hθ1, hθν, ?_⟩
  have hunion : V ∪ (tsupport θ)ᶜ = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr (fun x => ?_)
    by_cases hx : x ∈ tsupport θ
    · exact Or.inl (hθs hx)
    · exact Or.inr hx
  refine contDiff_of_contDiffOn_union_of_isOpen ?_ ?_ hunion hV (isClosed_tsupport θ).isOpen_compl
  · exact (hθcd.contDiffOn.of_le (by simp)).mul hu
  · have hzero : ∀ x ∈ (tsupport θ)ᶜ, θ x * u x = (0 : ℝ) := by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    exact contDiffOn_const.congr (fun x hx => hzero x hx)

/-! ## 3. 一般 `k` 的迹算子（Step 3，`eq:ch05-证明-Tk分量恒等`） -/

/-- **`cbJet` 的一阶成员性**：`u ∈ W^{k,p}(U)`、`|is| ≤ k-1` 时 `D^{is}u ∈ W^{1,p}(U)`。 -/
theorem memWkpOn_one_cbJet {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k U u) {is : MultiIndex n}
    (hk : 1 ≤ k) (his : is.length ≤ k - 1) : MemWkpOn p 1 U (cbJet hu is) := by
  intro t ht
  cases t with
  | nil =>
      exact ⟨cbJet hu is, rfl, cbJet_memLp hu (by omega)⟩
  | cons j t' =>
      cases t' with
      | nil =>
          have hle : (j :: is).length ≤ k := by
            simp only [List.length_cons]
            omega
          exact ⟨cbJet hu (j :: is), ⟨cbJet hu is, rfl, cbJet_step hu is j hle⟩,
            cbJet_memLp hu hle⟩
      | cons j2 t2 =>
          simp only [List.length_cons] at ht
          omega

/-- **`cbJet` 各阶项被 `W^{k,p}` 半范数控制**（`wkpTerm` 是 `wkpENorm` 的单项）。 -/
theorem eLpNorm_cbJet_le {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k U u) {s : MultiIndex n}
    (hs : s.length ≤ k) :
    eLpNorm (cbJet hu s) p (volume.restrict U) ≤ wkpENorm p k U u hu := by
  have hterm : wkpTerm p k U u hu s = eLpNorm (cbJet hu s) p (volume.restrict U) := by
    rw [wkpTerm, dif_pos hs, cbJet, dite_eq_left hs]
  rw [wkpENorm_eq_sum hu, ← hterm]
  exact Finset.single_le_sum (f := fun t => wkpTerm p k U u hu t)
    (fun _ _ => by positivity) (mem_listsUpTo.mpr hs)

/-- **`W^{1,p}` 半范数被 `W^{k,p}` 半范数控制，常数取 `#(一阶多指标)`**。 -/
theorem wkpENorm_one_cbJet_le {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k U u) {is : MultiIndex n}
    (hk : 1 ≤ k) (his : is.length ≤ k - 1) (hmem : MemWkpOn p 1 U (cbJet hu is)) :
    wkpENorm p 1 U (cbJet hu is) hmem
      ≤ ((listsUpTo (n := n) 1).card : ℝ≥0∞) * wkpENorm p k U u hu := by
  have hterm : ∀ t ∈ listsUpTo (n := n) 1,
      wkpTerm p 1 U (cbJet hu is) hmem t ≤ wkpENorm p k U u hu := by
    intro t ht
    have ht1 : t.length ≤ 1 := mem_listsUpTo.mp ht
    rw [wkpTerm, dif_pos ht1]
    cases t with
    | nil =>
        have h0 : Classical.choose (hmem [] (by simp)) = cbJet hu is :=
          (Classical.choose_spec (hmem [] (by simp))).1
        rw [h0]
        exact eLpNorm_cbJet_le hu (by omega)
    | cons j t' =>
        cases t' with
        | nil =>
            have hle : (j :: is).length ≤ k := by
              simp only [List.length_cons]
              omega
            have hwit : HasWeakDerivMulti (cbJet hu is) [j] (cbJet hu (j :: is)) :=
              ⟨cbJet hu is, rfl, cbJet_step hu is j hle⟩
            have hae : Classical.choose (hmem [j] (by simp))
                =ᵐ[volume] cbJet hu (j :: is) :=
              HasWeakDerivMulti.ae_eq (Classical.choose_spec (hmem [j] (by simp))).1 hwit
            rw [eLpNorm_congr_ae (ae_restrict_of_ae hae)]
            exact eLpNorm_cbJet_le hu hle
        | cons j2 t2 =>
            simp only [List.length_cons] at ht1
            omega
  rw [wkpENorm_eq_sum hmem]
  calc ∑ t ∈ listsUpTo (n := n) 1, wkpTerm p 1 U (cbJet hu is) hmem t
      ≤ ∑ _t ∈ listsUpTo (n := n) 1, wkpENorm p k U u hu := Finset.sum_le_sum hterm
    _ = ((listsUpTo (n := n) 1).card : ℝ≥0∞) * wkpENorm p k U u hu := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **`U` 上的局部 `W^{k,p}` 载体**：`u` 在 `U` 上 `a.e.` 等于某个 `W^{k,p}(U)` 函数。 -/
def traceLocalWkp (p : ℝ≥0∞) (k : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, MemWkpOn p k U w ∧ u =ᵐ[volume.restrict U] w

theorem traceLocalWkp_of_memWkpOn {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k U u) :
    traceLocalWkp p k U u :=
  ⟨u, hu, Filter.EventuallyEq.refl _ _⟩

/-- 局部载体在 `U` 上 `a.e.` 相等下不变。 -/
theorem traceLocalWkp_congr {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (huv : u =ᵐ[volume.restrict U] v)
    (h : traceLocalWkp p k U u) : traceLocalWkp p k U v := by
  obtain ⟨w, hw, he⟩ := h
  exact ⟨w, hw, huv.symm.trans he⟩

/-- 局部载体给 `W^{k,p}` 函数的选取（`Classical.choose`）。 -/
noncomputable def traceLocalRep {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : traceLocalWkp p k U u) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  Classical.choose h

theorem traceLocalRep_mem {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : traceLocalWkp p k U u) :
    MemWkpOn p k U (traceLocalRep h) :=
  (Classical.choose_spec h).1

theorem traceLocalRep_ae {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : traceLocalWkp p k U u) :
    u =ᵐ[volume.restrict U] traceLocalRep h :=
  (Classical.choose_spec h).2

/-- 局部载体的弱导数射流与任意见证一致（`U` 上 `a.e.`）。 -/
theorem traceLocalRep_jet_ae_congr {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u w : EuclideanSpace ℝ (Fin n) → ℝ} (h : traceLocalWkp p k U u)
    (hw : MemWkpOn p k U w) (he : u =ᵐ[volume.restrict U] w)
    {is : MultiIndex n} (his : is.length ≤ k) :
    cbJet (traceLocalRep_mem h) is =ᵐ[volume.restrict U] cbJet hw is := by
  have hae : traceLocalRep h =ᵐ[volume.restrict U] w :=
    (traceLocalRep_ae h).symm.trans he
  exact cb_hasWeakDerivMulti_ae_eq_on_open hUo hae
    (cbJet_spec (traceLocalRep_mem h) his) (cbJet_spec hw his)

/-- **一般 `k` 的迹算子**（`eq:ch05-证明-Tk延拓` 与 `eq:ch05-证明-Tk分量恒等`）：
`(T_k u)_{is} := T(D^{is}u)`（`|is| ≤ k-1`），否则为零。 -/
noncomputable def traceToFunK {p : ℝ≥0∞} {U : Set (EuclideanSpace ℝ (Fin n))}
    (T : traceOperatorCore p 1 U) (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (is : MultiIndex n) : EuclideanSpace ℝ (Fin n) → ℝ := by
  classical
  exact if h : traceLocalWkp p k U u then
    (if _his : is.length ≤ k - 1 then T.toFun (cbJet (traceLocalRep_mem h) is) [] else 0)
  else 0

theorem traceToFunK_of_local {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (T : traceOperatorCore p 1 U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : traceLocalWkp p k U u) {is : MultiIndex n} (his : is.length ≤ k - 1) :
    traceToFunK T k u is = T.toFun (cbJet (traceLocalRep_mem h) is) [] := by
  classical
  simp only [traceToFunK, dif_pos h, dif_pos his]

theorem traceToFunK_of_not_local {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (T : traceOperatorCore p 1 U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ¬ traceLocalWkp p k U u) (is : MultiIndex n) :
    traceToFunK T k u is = 0 := by
  classical
  simp only [traceToFunK, dif_neg h]

theorem traceToFunK_of_length {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (T : traceOperatorCore p 1 U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : traceLocalWkp p k U u) {is : MultiIndex n} (his : ¬ is.length ≤ k - 1) :
    traceToFunK T k u is = 0 := by
  classical
  simp only [traceToFunK, dif_pos h, dif_neg his]

/-- `MemWkpOn` 情形：局部载体给出的射流可以换成 `cbJet hu`（`U` 上 `a.e.` 相同）。 -/
theorem traceToFunK_of_memWkpOn {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hk : 1 ≤ k) (T : traceOperatorCore p 1 U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k U u) {is : MultiIndex n}
    (his : is.length ≤ k - 1) :
    traceToFunK T k u is = T.toFun (cbJet hu is) [] := by
  have hloc : traceLocalWkp p k U u := traceLocalWkp_of_memWkpOn hu
  rw [traceToFunK_of_local T hloc his]
  have hae := traceLocalRep_jet_ae_congr hUo hloc hu (Filter.EventuallyEq.refl _ _)
    (is := is) (by omega)
  exact congrFun (T.congr_ae hae) []

/-- **一般 `k` 的迹算子的 (2)**（`eq:ch05-一般零迹-迹估计`，笔记第 35–41 行）。 -/
theorem traceTupleENorm_traceToFunK_le {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hk : 1 ≤ k)
    (T : traceOperatorCore p 1 U) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemWkpOn p k U u),
      traceTupleENorm p k U (traceToFunK T k u) ≤ C * wkpENorm p k U u hu := by
  obtain ⟨C₁, hC₁top, hC₁bd⟩ := T.bound
  refine ⟨C₁ * ((listsUpTo (n := n) 1).card : ℝ≥0∞)
    * ((listsUpTo (n := n) (k - 1)).card : ℝ≥0∞), ?_, ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC₁top (ENNReal.natCast_lt_top _))
      (ENNReal.natCast_lt_top _)
  · intro u hu
    have hstep : ∀ is ∈ (listsUpTo (n := n) (k - 1)).attach,
        eLpNorm (traceToFunK T k u is.1) p (traceSurfaceMeasure U)
          ≤ C₁ * ((listsUpTo (n := n) 1).card : ℝ≥0∞) * wkpENorm p k U u hu := by
      intro is _
      have his : is.1.length ≤ k - 1 := mem_listsUpTo.mp is.2
      rw [traceToFunK_of_memWkpOn hUo hk T hu his]
      have hmem : MemWkpOn p 1 U (cbJet hu is.1) := memWkpOn_one_cbJet hu hk his
      calc eLpNorm (T.toFun (cbJet hu is.1) []) p (traceSurfaceMeasure U)
          ≤ traceTupleENorm p 1 U (T.toFun (cbJet hu is.1)) :=
            trace_eLpNorm_le_tupleENorm (k := 1) (U := U) (p := p)
              (f := T.toFun (cbJet hu is.1)) (is := []) (by simp)
        _ ≤ C₁ * wkpENorm p 1 U (cbJet hu is.1) hmem := hC₁bd _ hmem
        _ ≤ C₁ * (((listsUpTo (n := n) 1).card : ℝ≥0∞) * wkpENorm p k U u hu) :=
            mul_le_mul_right (wkpENorm_one_cbJet_le hu hk his hmem) C₁
        _ = C₁ * ((listsUpTo (n := n) 1).card : ℝ≥0∞) * wkpENorm p k U u hu := by
            rw [mul_assoc]
    rw [traceTupleENorm]
    calc ∑ is ∈ (listsUpTo (n := n) (k - 1)).attach,
          eLpNorm (traceToFunK T k u is.1) p (traceSurfaceMeasure U)
        ≤ ∑ _is ∈ (listsUpTo (n := n) (k - 1)).attach,
            C₁ * ((listsUpTo (n := n) 1).card : ℝ≥0∞) * wkpENorm p k U u hu :=
          Finset.sum_le_sum hstep
      _ = ((listsUpTo (n := n) (k - 1)).attach.card : ℝ≥0∞)
            * (C₁ * ((listsUpTo (n := n) 1).card : ℝ≥0∞) * wkpENorm p k U u hu) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = C₁ * ((listsUpTo (n := n) 1).card : ℝ≥0∞)
            * ((listsUpTo (n := n) (k - 1)).card : ℝ≥0∞) * wkpENorm p k U u hu := by
          rw [Finset.card_attach]
          ring

/-- **一般 `k` 的迹算子的 (1)**（`eq:ch05-证明-Ck一致`，笔记第 294–311 行）：
`u ∈ C^k(Ū)` 时 `(T_k u)_{is} = D^{is}u|_{∂U}`。 -/
theorem traceToFunK_eq_of_memCkUpTo {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hk : 1 ≤ k) (T : traceOperatorCore p 1 U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hck : traceMemCkUpTo k U u) {is : MultiIndex n} (his : is.length ≤ k - 1) :
    traceToFunK T k u is =ᵐ[traceSurfaceMeasure U] iterDeriv u is := by
  classical
  obtain ⟨V, hVo, hUV, huV⟩ := hck
  have hcompU : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hUb.closure
  obtain ⟨V₀, θ, hV₀o, hKV₀, hθcd, hθc, hθs, hθ0, hθ1, hθν, hwcd⟩ :=
    exists_cutoff_mul_contDiff hVo hcompU hUV (u := u) huV
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun x => θ x * u x with hw
  have hwc : HasCompactSupport w := hθc.mul_right
  have hwu : ∀ x ∈ V₀, w x = u x := by
    intro x hx
    simp only [hw]
    rw [hθν x hx, one_mul]
  have hwmem : MemWkpOn p k U w :=
    memWkpOn_of_contDiff_fin_of_hasCompactSupport hwcd hwc p U
  have huw : u =ᵐ[volume.restrict U] w := by
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
    exact (hwu x (hKV₀ (subset_closure hx))).symm
  have hloc : traceLocalWkp p k U u := ⟨w, hwmem, huw⟩
  have hwjet : HasWeakDerivMulti w is (iterDeriv w is) :=
    hasWeakDerivMulti_iterDeriv_fin hwcd is (by omega)
  have hrep : cbJet (traceLocalRep_mem hloc) is =ᵐ[volume.restrict U] iterDeriv w is := by
    have hae : traceLocalRep hloc =ᵐ[volume.restrict U] w :=
      (traceLocalRep_ae hloc).symm.trans huw
    exact cb_hasWeakDerivMulti_ae_eq_on_open hUo hae
      (cbJet_spec (traceLocalRep_mem hloc) (by omega)) hwjet
  -- `iterDeriv w is = iterDeriv u is` 于 `∂U` 上 `σ`-`a.e.`
  have hiterσ : iterDeriv w is =ᵐ[traceSurfaceMeasure U] iterDeriv u is := by
    filter_upwards [ae_restrict_mem measurableSet_frontier] with x hx
    refine ms_iterDeriv_congr ?_ is
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ V₀ := hV₀o.mem_nhds (hKV₀ (frontier_subset_closure hx))
    exact h1.mono (fun y hy => hwu y hy)
  have hck1 : traceMemCkUpTo 1 U (iterDeriv w is) := by
    refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩
    rw [contDiffOn_univ]
    have h := contDiff_iterDeriv_fin hwcd is 1 (by omega)
    simpa using h
  have hTeq : T.toFun (iterDeriv w is) [] =ᵐ[traceSurfaceMeasure U] iterDeriv w is := by
    have h := T.eq_of_memCkUpTo (iterDeriv w is) hck1 [] (by simp)
    simpa using h
  rw [traceToFunK_of_local T hloc his]
  have hTcongr : T.toFun (cbJet (traceLocalRep_mem hloc) is) []
      = T.toFun (iterDeriv w is) [] :=
    congrFun (T.congr_ae hrep) []
  rw [hTcongr]
  exact hTeq.trans hiterσ

/-! ## 4. 一般 `k` 的迹算子核心（(1)(2) 的完整陈述） -/

/-- **一般 `k` 的迹算子核心存在**：`theorem:ch05-零迹函数-一般` 的 (1)(2)。 -/
theorem traceOperatorCore_nonempty_generalK {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (h : traceHyp p k U) (hptop : p ≠ ⊤) :
    Nonempty (traceOperatorCore p k U) := by
  classical
  have h1 : traceHyp p 1 U :=
    ⟨le_rfl, h.isOpen, h.isBounded, h.isC1Boundary, h.one_le_p⟩
  obtain ⟨T⟩ := traceOperatorCore_nonempty h1 rfl hptop
  have hk : 1 ≤ k := h.one_le_k
  obtain ⟨C, hCtop, hCbd⟩ := traceTupleENorm_traceToFunK_le h.isOpen hk T
  refine ⟨⟨traceToFunK T k, ?_, ?_, ?_, ⟨C, hCtop, hCbd⟩, ?_⟩⟩
  · -- `congr_ae`
    intro u v huv
    funext is
    by_cases hlu : traceLocalWkp p k U u
    · have hlv : traceLocalWkp p k U v := traceLocalWkp_congr huv hlu
      by_cases his : is.length ≤ k - 1
      · rw [traceToFunK_of_local T hlu his, traceToFunK_of_local T hlv his]
        have hae : traceLocalRep hlu =ᵐ[volume.restrict U] traceLocalRep hlv :=
          (traceLocalRep_ae hlu).symm.trans (huv.trans (traceLocalRep_ae hlv))
        have hjet := cb_hasWeakDerivMulti_ae_eq_on_open h.isOpen hae
          (cbJet_spec (traceLocalRep_mem hlu) (is := is) (by omega))
          (cbJet_spec (traceLocalRep_mem hlv) (is := is) (by omega))
        exact congrFun (T.congr_ae hjet) []
      · rw [traceToFunK_of_length T hlu his, traceToFunK_of_length T hlv his]
    · have hlv : ¬ traceLocalWkp p k U v := fun hv => hlu (traceLocalWkp_congr huv.symm hv)
      rw [traceToFunK_of_not_local T hlu is, traceToFunK_of_not_local T hlv is]
  · -- `map_add`
    intro u v hu hv
    funext is
    change traceToFunK T k (u + v) is = traceToFunK T k u is + traceToFunK T k v is
    have hluv : traceLocalWkp p k U (u + v) := traceLocalWkp_of_memWkpOn (hu.add hv)
    by_cases his : is.length ≤ k - 1
    · rw [traceToFunK_of_memWkpOn h.isOpen hk T (hu.add hv) his,
        traceToFunK_of_memWkpOn h.isOpen hk T hu his,
        traceToFunK_of_memWkpOn h.isOpen hk T hv his]
      have hsum : HasWeakDerivMulti (u + v) is (cbJet hu is + cbJet hv is) :=
        (cbJet_spec hu (by omega)).add (cbJet_spec hv (by omega))
      have hae : cbJet (hu.add hv) is =ᵐ[volume.restrict U] (cbJet hu is + cbJet hv is) :=
        ae_restrict_of_ae
          (HasWeakDerivMulti.ae_eq (cbJet_spec (hu.add hv) (by omega)) hsum)
      rw [show T.toFun (cbJet (hu.add hv) is) []
          = T.toFun (cbJet hu is + cbJet hv is) [] from congrFun (T.congr_ae hae) []]
      have hmemu : MemWkpOn p 1 U (cbJet hu is) := memWkpOn_one_cbJet hu hk his
      have hmemv : MemWkpOn p 1 U (cbJet hv is) := memWkpOn_one_cbJet hv hk his
      have hadd := T.map_add hmemu hmemv
      exact congrFun hadd []
    · rw [traceToFunK_of_length T hluv his,
        traceToFunK_of_length T (traceLocalWkp_of_memWkpOn hu) his,
        traceToFunK_of_length T (traceLocalWkp_of_memWkpOn hv) his]
      simp
  · -- `map_smul`
    intro c u hu
    funext is
    change traceToFunK T k (c • u) is = c • traceToFunK T k u is
    have hlu : traceLocalWkp p k U (c • u) := traceLocalWkp_of_memWkpOn (hu.const_mul c)
    by_cases his : is.length ≤ k - 1
    · rw [traceToFunK_of_memWkpOn h.isOpen hk T (hu.const_mul c) his,
        traceToFunK_of_memWkpOn h.isOpen hk T hu his]
      have hsm : HasWeakDerivMulti (c • u) is (c • cbJet hu is) :=
        (cbJet_spec hu (by omega)).const_mul c
      have hae : cbJet (hu.const_mul c) is =ᵐ[volume.restrict U] (c • cbJet hu is) :=
        ae_restrict_of_ae
          (HasWeakDerivMulti.ae_eq (cbJet_spec (hu.const_mul c) (by omega)) hsm)
      rw [show T.toFun (cbJet (hu.const_mul c) is) []
          = T.toFun (c • cbJet hu is) [] from congrFun (T.congr_ae hae) []]
      have hmemu : MemWkpOn p 1 U (cbJet hu is) := memWkpOn_one_cbJet hu hk his
      have hsm' := T.map_smul c hmemu
      simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hsm' []
    · rw [traceToFunK_of_length T hlu his,
        traceToFunK_of_length T (traceLocalWkp_of_memWkpOn hu) his]
      simp
  · -- `eq_of_memCkUpTo`
    intro u hu is his
    exact traceToFunK_eq_of_memCkUpTo h.isOpen h.isBounded hk T hu his

/-! ## 5. Step 4：`W^{k,p}_0(U) ⊆ ker T_k`（`eq:ch05-证明-包含1`，第 351–361 行） -/

/-- **Step 4（一般 `k`）**：`W^{k,p}_0(U) ⊆ ker T_k`。 -/
theorem traceToFunK_kernel_forward {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (h : traceHyp p k U)
    (T : traceOperatorCore p 1 U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p k U u) (hu0 : MemWkp0On p k U u) :
    ∀ is : MultiIndex n, is.length ≤ k - 1 →
      traceToFunK T k u is =ᵐ[traceSurfaceMeasure U] 0 := by
  intro is his
  have hk : 1 ≤ k := h.one_le_k
  rw [traceToFunK_of_memWkpOn h.isOpen hk T hu his]
  have hderiv : MemWkp0On p (k - is.length) U (cbJet hu is) :=
    otherSpaces.memWkp0On_iterDeriv (by omega) hu0 (cbJet_spec hu (is := is) (by omega))
  have hge : 1 ≤ k - is.length := by omega
  have hderiv1 : MemWkp0On p 1 U (cbJet hu is) :=
    MemWkp0On.mono (k := k - is.length) (k' := 1) hge hderiv
  have h1 : traceHyp p 1 U :=
    ⟨le_rfl, h.isOpen, h.isBounded, h.isC1Boundary, h.one_le_p⟩
  exact traceOperatorCore_kernel_forward h1 T (cbJet hu is)
    (memWkpOn_one_cbJet hu hk his) hderiv1 [] (by simp)

end LeanProject.PDE
