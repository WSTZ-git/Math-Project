import MathNote.PDE.Ch05.S04x_PatchFinal
import MathNote.PDE.Ch05.S04k_CkComp

/-!
# 第 5 章 §4 收尾（续）

对应 LaTeX `Chapter-05/section-04.tex`：

* `lemma:ch05-片状Wkp`（L1406–1940）的 **Step 7**（`k > 1` 归纳，L1863–1939）；
* `lemma:ch05-边界拉直覆盖`（L2144–2507）的**目标球**与**边界像**：
  `Φᵢ : Wᵢ → B(0,rᵢ)` 可逆，`Φᵢ '' (Wᵢ ∩ U) = B⁺(0,rᵢ)`、`Φᵢ '' (Wᵢ ∩ ∂U) = B⁰(0,rᵢ)`。

## 一、`lemma:ch05-片状Wkp` 的 `k > 1`

笔记 Step 7 的推理：设 `f ∈ C^{k-1}(B)`、`f|_{B^±} ∈ W^{k,p}(B^±)`。固定
`|β| = k-1`、令 `g := D^β f`（经典导数）。因 `f ∈ C^{k-1}(B)` 且 `|β| = k-1`：

1. `g ∈ C⁰(B)`（`iterDeriv f β` 连续）；
2. `g|_{B^±} = D^β(f|_{B^±})` 是 `f|_{B^±}` 的 `k-1` 阶**弱**导数（经典导数即弱导数，
   反复分部积分），故 `g|_{B^±} ∈ W^{1,p}(B^±)`（其一阶弱导数即 `f` 的 `k` 阶弱导数）。

于是 `g` 满足 `k = 1` 的全部假设，`g ∈ W^{1,p}(B)` 且 `Dᵢ g` 在 `B^±` 上分别是
`DᵢD^β(f|_{B^±})`，即 `f` 的 `k` 阶弱导数逐块成立。

Lean 侧的归纳陈述 `extMemWkpOnLoc_patch_step` 就按这条路线：
对 `m` 归纳，结论是「存在 `f` 在球上的 `(m+1)` 阶射流，它在 `B^±` 上分别与两侧射流
a.e. 相等」。归纳步对 `|β| = m+1` 取 `g = iterDeriv f β`，用 `k = 1` 的结论
`extMemWkpOnLoc_patch_one` 得到 `g` 在球上的一阶弱导数。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ} [NeZero n]

/-! ## 一、`lemma:ch05-片状Wkp`：Step 7 的工具 -/

/-- `B⁺` 是开集（`r ≤ 0` 时 `B⁺ = ∅`）。 -/
theorem ext_isOpen_extPatchPlus (r : ℝ) : IsOpen (extPatchPlus (n := n) r) := by
  by_cases hr : r ≤ 0
  · have hb : extPatchBall (n := n) r = ∅ := by
      rw [extPatchBall]; exact Metric.ball_eq_empty.mpr hr
    have hempty : extPatchPlus (n := n) r = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h1 : x ∈ extPatchBall (n := n) r := hx.1
      rw [hb] at h1
      exact h1
    rw [hempty]; exact isOpen_empty
  · exact isOpen_extPatchPlus (not_le.mp hr)

/-- `B⁻` 是开集（`r ≤ 0` 时 `B⁻ = ∅`）。 -/
theorem ext_isOpen_extPatchMinus (r : ℝ) : IsOpen (extPatchMinus (n := n) r) := by
  by_cases hr : r ≤ 0
  · have hb : extPatchBall (n := n) r = ∅ := by
      rw [extPatchBall]; exact Metric.ball_eq_empty.mpr hr
    have hempty : extPatchMinus (n := n) r = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h1 : x ∈ extPatchBall (n := n) r := hx.1
      rw [hb] at h1
      exact h1
    rw [hempty]; exact isOpen_empty
  · exact isOpen_extPatchMinus (not_le.mp hr)

/-- `B⁺`、`B⁻` 上的 `L^p` 归属拼出 `B` 上的 `L^p` 归属（`B⁰` 零测）。 -/
theorem ext_memLp_extPatchBall_of_sides {p : ℝ≥0∞} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : MemLp f p (volume.restrict (extPatchPlus (n := n) r)))
    (hm : MemLp f p (volume.restrict (extPatchMinus (n := n) r))) :
    MemLp f p (volume.restrict (extPatchBall (n := n) r)) := by
  rw [ext_restrict_ball_eq]
  exact MemLp.add_measure hp hm

/-- **同一函数在同一个开集上、不同阶数的两个 `W^{k,p}` 成员性**：射流在较小阶数上
a.e. 相等（都是 `f` 的同一阶弱导数，由局部唯一性）。 -/
theorem extWkpJetOf_ae_eq_of_le {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {k K : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : extMemWkpOnLoc p K Ω u) (hk : extMemWkpOnLoc p k Ω u) (hle : k ≤ K) :
    ∀ is : MultiIndex n, is.length ≤ k →
      (extWkpJetOf hK).jet is =ᵐ[volume.restrict Ω] (extWkpJetOf hk).jet is := by
  intro is his
  exact extHasWeakDerivMultiOn.ae_eq_restrict hΩ
    ((extWkpJetOf hK).toMultiOn is (le_trans his hle))
    ((extWkpJetOf hk).toMultiOn is his)
    ((extWkpJetOf hK).locallyIntegrableOn hp1 (le_trans his hle))
    ((extWkpJetOf hk).locallyIntegrableOn hp1 his)

/-! ## 二、`k = 1` 的射流版（Step 1–6 的封装） -/

/-- **`extMemWkpOnLoc_patch_one` 的射流形式**：`f ∈ C⁰(B)`、`f|_{B^±} ∈ W^{1,p}(B^±)`
时存在球上的 `W^{1,p}` 射流，它与两侧射流在 `B^±` 上 a.e. 相等。 -/
theorem extMemWkpOnLoc_patch_one_jet {r : ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 0 f (extPatchBall (n := n) r))
    (hplus : extMemWkpOnLoc p 1 (extPatchPlus (n := n) r) f)
    (hminus : extMemWkpOnLoc p 1 (extPatchMinus (n := n) r) f) :
    ∃ hmem : extMemWkpOnLoc p 1 (extPatchBall (n := n) r) f,
      ∀ is : MultiIndex n, is.length ≤ 1 →
        ((extWkpJetOf hmem).jet is
            =ᵐ[volume.restrict (extPatchPlus (n := n) r)] (extWkpJetOf hplus).jet is) ∧
        ((extWkpJetOf hmem).jet is
            =ᵐ[volume.restrict (extPatchMinus (n := n) r)] (extWkpJetOf hminus).jet is) := by
  classical
  obtain ⟨G, hGwd, hGLp, hGplus, hGminus⟩ :=
    extMemWkpOnLoc_patch_one (n := n) (r := r) (p := p) hp1 hf hplus hminus
  -- `f ∈ L^p(B)`
  have hfB : MemLp f p (volume.restrict (extPatchBall (n := n) r)) := by
    refine ext_memLp_extPatchBall_of_sides ?_ ?_
    · have h := (extWkpJetOf hplus).memLp ([] : MultiIndex n) (Nat.zero_le 1)
      rwa [show (extWkpJetOf hplus).jet ([] : MultiIndex n) = f from
        (extWkpJetOf hplus).nil] at h
    · have h := (extWkpJetOf hminus).memLp ([] : MultiIndex n) (Nat.zero_le 1)
      rwa [show (extWkpJetOf hminus).jet ([] : MultiIndex n) = f from
        (extWkpJetOf hminus).nil] at h
  -- 球上的成员性
  have hmem : extMemWkpOnLoc p 1 (extPatchBall (n := n) r) f := by
    intro is his
    match is with
    | [] => exact ⟨f, rfl, hfB⟩
    | [i] => exact ⟨G [i], hGwd [i] (by simp), hGLp [i] (by simp)⟩
    | a :: b :: l => simp at his
  refine ⟨hmem, ?_⟩
  -- 球上 `hmem` 的射流与 `G` 的 a.e. 相等
  have hballEq : ∀ i : Fin n,
      (extWkpJetOf hmem).jet [i]
        =ᵐ[volume.restrict (extPatchBall (n := n) r)] G [i] := by
    intro i
    exact extHasWeakDerivMultiOn.ae_eq_restrict (n := n) Metric.isOpen_ball
      ((extWkpJetOf hmem).toMultiOn [i] (by simp))
      (hGwd [i] (by simp))
      ((extWkpJetOf hmem).locallyIntegrableOn hp1 (by simp))
      (ext_locallyIntegrableOn_of_memLp (hGLp [i] (by simp)) hp1)
  intro is his
  match is with
  | [] =>
      constructor
      · rw [show (extWkpJetOf hmem).jet ([] : MultiIndex n) = f from (extWkpJetOf hmem).nil,
          show (extWkpJetOf hplus).jet ([] : MultiIndex n) = f from (extWkpJetOf hplus).nil]
      · rw [show (extWkpJetOf hmem).jet ([] : MultiIndex n) = f from (extWkpJetOf hmem).nil,
          show (extWkpJetOf hminus).jet ([] : MultiIndex n) = f from (extWkpJetOf hminus).nil]
  | [i] =>
      constructor
      · exact ((hballEq i).filter_mono
          (ae_mono (Measure.restrict_mono (extPatchPlus_subset_ball (n := n) r)
            (le_refl volume)))).trans (hGplus i)
      · exact ((hballEq i).filter_mono
          (ae_mono (Measure.restrict_mono (extPatchMinus_subset_ball (n := n) r)
            (le_refl volume)))).trans (hGminus i)
  | a :: b :: l => simp at his

/-! ## 三、归纳步（Step 7） -/

set_option maxHeartbeats 20000000 in
/-- **`lemma:ch05-片状Wkp` 的归纳陈述**（笔记 Step 7）。

对 `m` 归纳：设 `f ∈ C^m(B)`、`f|_{B^±} ∈ W^{K,p}(B^±)`（`K ≥ m+1`），则存在
`f` 在 `B` 上的 `(m+1)` 阶射流 `J`，使 `J` 的每一阶在 `B^±` 上分别与两侧射流
（`f|_{B^±}` 的 `W^{K,p}` 射流）a.e. 相等。 -/
theorem extMemWkpOnLoc_patch_step (m : ℕ) :
    ∀ (K : ℕ) (hK : m + 1 ≤ K) {r : ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
      {f : EuclideanSpace ℝ (Fin n) → ℝ}
      (hf : ContDiffOn ℝ (m : ℕ∞) f (extPatchBall (n := n) r))
      (hplus : extMemWkpOnLoc p K (extPatchPlus (n := n) r) f)
      (hminus : extMemWkpOnLoc p K (extPatchMinus (n := n) r) f),
    ∃ hmem : extMemWkpOnLoc p (m + 1) (extPatchBall (n := n) r) f,
      ∀ (is : MultiIndex n), is.length ≤ m + 1 →
        ((extWkpJetOf hmem).jet is
            =ᵐ[volume.restrict (extPatchPlus (n := n) r)] (extWkpJetOf hplus).jet is) ∧
        ((extWkpJetOf hmem).jet is
            =ᵐ[volume.restrict (extPatchMinus (n := n) r)] (extWkpJetOf hminus).jet is) := by
  induction m with
  | zero =>
      intro K hK r p hp1 f hf hplus hminus
      have hplus1 : extMemWkpOnLoc p 1 (extPatchPlus (n := n) r) f :=
        hplus.mono (by omega) (le_refl _)
      have hminus1 : extMemWkpOnLoc p 1 (extPatchMinus (n := n) r) f :=
        hminus.mono (by omega) (le_refl _)
      obtain ⟨hmem, hagree⟩ :=
        extMemWkpOnLoc_patch_one_jet (n := n) (r := r) hp1 hf hplus1 hminus1
      refine ⟨hmem, ?_⟩
      intro is his
      have hmP : (extWkpJetOf hplus).jet is
          =ᵐ[volume.restrict (extPatchPlus (n := n) r)] (extWkpJetOf hplus1).jet is :=
        extWkpJetOf_ae_eq_of_le hp1 (ext_isOpen_extPatchPlus r) hplus hplus1 (by omega) is his
      have hmM : (extWkpJetOf hminus).jet is
          =ᵐ[volume.restrict (extPatchMinus (n := n) r)] (extWkpJetOf hminus1).jet is :=
        extWkpJetOf_ae_eq_of_le hp1 (ext_isOpen_extPatchMinus r) hminus hminus1 (by omega) is his
      exact ⟨(hagree is his).1.trans hmP.symm, (hagree is his).2.trans hmM.symm⟩
  | succ m ih =>
      intro K hK r p hp1 f hf hplus hminus
      classical
      have hK' : m + 1 ≤ K := by omega
      have hf' : ContDiffOn ℝ (m : ℕ∞) f (extPatchBall (n := n) r) :=
        hf.of_le (by exact_mod_cast Nat.le_succ m)
      obtain ⟨hmem, hagree⟩ := ih K hK' hp1 hf' hplus hminus
      -- `f ∈ L^p(B)`
      have hfB : MemLp f p (volume.restrict (extPatchBall (n := n) r)) := by
        refine ext_memLp_extPatchBall_of_sides ?_ ?_
        · have h := (extWkpJetOf hplus).memLp ([] : MultiIndex n) (Nat.zero_le K)
          rwa [show (extWkpJetOf hplus).jet ([] : MultiIndex n) = f from
            (extWkpJetOf hplus).nil] at h
        · have h := (extWkpJetOf hminus).memLp ([] : MultiIndex n) (Nat.zero_le K)
          rwa [show (extWkpJetOf hminus).jet ([] : MultiIndex n) = f from
            (extWkpJetOf hminus).nil] at h
      -- `D^β f` 在球上局部可积
      have hiterli : ∀ (β : MultiIndex n), β.length = m + 1 →
          LocallyIntegrableOn (iterDeriv f β) (extPatchBall (n := n) r) := by
        intro β hβ
        have hc : ContDiffOn ℝ ((0 : ℕ)) (iterDeriv f β) (extPatchBall (n := n) r) :=
          ext_contDiffOn_iterDeriv_fin (n := n) Metric.isOpen_ball hf β 0 (by omega)
        exact hc.continuousOn.locallyIntegrableOn measurableSet_ball
      -- `D^β f` 是 `f` 在球上的 `β` 阶弱导数
      have hchainB : ∀ (β : MultiIndex n), β.length = m + 1 →
          extHasWeakDerivMultiOn f β (iterDeriv f β) (extPatchBall (n := n) r) :=
        fun β hβ => ext_hasWeakDerivMultiOn_iterDeriv_of_contDiffOn
          (n := n) Metric.isOpen_ball hf β (le_of_eq hβ)
      -- 逐 `β` 的关键事实：`D^{i::β} f` 的球上弱导数存在，且两侧 a.e. 对上
      have key : ∀ (i : Fin n) (β : MultiIndex n), β.length = m + 1 →
          ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
            extHasWeakDerivOn (iterDeriv f β) g (extPatchBall (n := n) r) i ∧
            MemLp g p (volume.restrict (extPatchBall (n := n) r)) ∧
            g =ᵐ[volume.restrict (extPatchPlus (n := n) r)]
              (extWkpJetOf hplus).jet (i :: β) ∧
            g =ᵐ[volume.restrict (extPatchMinus (n := n) r)]
              (extWkpJetOf hminus).jet (i :: β) := by
        intro i β hβ
        have hβle : β.length ≤ m + 1 := le_of_eq hβ
        have hchainP : extHasWeakDerivMultiOn f β (iterDeriv f β)
            (extPatchPlus (n := n) r) :=
          (hchainB β hβ).mono (extPatchPlus_subset_ball (n := n) r)
        have hchainM : extHasWeakDerivMultiOn f β (iterDeriv f β)
            (extPatchMinus (n := n) r) :=
          (hchainB β hβ).mono (extPatchMinus_subset_ball (n := n) r)
        have hLIiterP : LocallyIntegrableOn (iterDeriv f β) (extPatchPlus (n := n) r) :=
          (hiterli β hβ).mono_set (extPatchPlus_subset_ball (n := n) r)
        have hLIiterM : LocallyIntegrableOn (iterDeriv f β) (extPatchMinus (n := n) r) :=
          (hiterli β hβ).mono_set (extPatchMinus_subset_ball (n := n) r)
        have hLIjetP : LocallyIntegrableOn ((extWkpJetOf hplus).jet β)
            (extPatchPlus (n := n) r) :=
          (extWkpJetOf hplus).locallyIntegrableOn hp1 ((by omega : β.length ≤ K))
        have hLIjetM : LocallyIntegrableOn ((extWkpJetOf hminus).jet β)
            (extPatchMinus (n := n) r) :=
          (extWkpJetOf hminus).locallyIntegrableOn hp1 ((by omega : β.length ≤ K))
        have haeP : iterDeriv f β
            =ᵐ[volume.restrict (extPatchPlus (n := n) r)] (extWkpJetOf hplus).jet β :=
          extHasWeakDerivMultiOn.ae_eq_restrict (ext_isOpen_extPatchPlus r)
            hchainP ((extWkpJetOf hplus).toMultiOn β ((by omega : β.length ≤ K))) hLIiterP hLIjetP
        have haeM : iterDeriv f β
            =ᵐ[volume.restrict (extPatchMinus (n := n) r)] (extWkpJetOf hminus).jet β :=
          extHasWeakDerivMultiOn.ae_eq_restrict (ext_isOpen_extPatchMinus r)
            hchainM ((extWkpJetOf hminus).toMultiOn β ((by omega : β.length ≤ K))) hLIiterM hLIjetM
        -- `D^β f` 在 `B^±` 上属于 `W^{1,p}`
        have hmemP : MemLp (iterDeriv f β) p (volume.restrict (extPatchPlus (n := n) r)) :=
          MemLp.ae_eq haeP.symm ((extWkpJetOf hplus).memLp β ((by omega : β.length ≤ K)))
        have hmemM : MemLp (iterDeriv f β) p (volume.restrict (extPatchMinus (n := n) r)) :=
          MemLp.ae_eq haeM.symm ((extWkpJetOf hminus).memLp β ((by omega : β.length ≤ K)))
        have hstepP : ∀ i' : Fin n, ∃ g, extHasWeakDerivOn (iterDeriv f β) g
            (extPatchPlus (n := n) r) i' ∧
            MemLp g p (volume.restrict (extPatchPlus (n := n) r)) := by
          intro i'
          refine ⟨(extWkpJetOf hplus).jet (i' :: β),
            ?_, (extWkpJetOf hplus).memLp (i' :: β) (by
              simp only [List.length_cons]; omega)⟩
          have hstep : extHasWeakDerivOn ((extWkpJetOf hplus).jet β)
              ((extWkpJetOf hplus).jet (i' :: β)) (extPatchPlus (n := n) r) i' :=
            (extWkpJetOf hplus).step β i' (by simp only [List.length_cons]; omega)
          exact extHasWeakDerivOn.congr_restrict haeP.symm (Filter.EventuallyEq.refl _ _) hstep
        have hstepM : ∀ i' : Fin n, ∃ g, extHasWeakDerivOn (iterDeriv f β) g
            (extPatchMinus (n := n) r) i' ∧
            MemLp g p (volume.restrict (extPatchMinus (n := n) r)) := by
          intro i'
          refine ⟨(extWkpJetOf hminus).jet (i' :: β),
            ?_, (extWkpJetOf hminus).memLp (i' :: β) (by
              simp only [List.length_cons]; omega)⟩
          have hstep : extHasWeakDerivOn ((extWkpJetOf hminus).jet β)
              ((extWkpJetOf hminus).jet (i' :: β)) (extPatchMinus (n := n) r) i' :=
            (extWkpJetOf hminus).step β i' (by simp only [List.length_cons]; omega)
          exact extHasWeakDerivOn.congr_restrict haeM.symm (Filter.EventuallyEq.refl _ _) hstep
        have hplusβ : extMemWkpOnLoc p 1 (extPatchPlus (n := n) r) (iterDeriv f β) :=
          extMemWkpOnLoc_one hmemP hstepP
        have hminusβ : extMemWkpOnLoc p 1 (extPatchMinus (n := n) r) (iterDeriv f β) :=
          extMemWkpOnLoc_one hmemM hstepM
        -- 对 `g = D^β f` 用 `k = 1` 的结果
        have hgcont : ContDiffOn ℝ ((0 : ℕ)) (iterDeriv f β) (extPatchBall (n := n) r) :=
          ext_contDiffOn_iterDeriv_fin (n := n) Metric.isOpen_ball hf β 0 (by omega)
        obtain ⟨G, hGwd, hGLp, hGplus, hGminus⟩ :=
          extMemWkpOnLoc_patch_one (n := n) (r := r) (p := p) hp1 hgcont hplusβ hminusβ
        refine ⟨G [i], ?_, hGLp [i] (by simp), ?_, ?_⟩
        · obtain ⟨h, hh, hg⟩ := hGwd [i] (by simp)
          rw [show h = iterDeriv f β from hh] at hg
          exact hg
        · have h1 : G [i] =ᵐ[volume.restrict (extPatchPlus (n := n) r)]
              (extWkpJetOf hplusβ).jet [i] := hGplus i
          have h2 : (extWkpJetOf hplusβ).jet [i]
              =ᵐ[volume.restrict (extPatchPlus (n := n) r)]
              (extWkpJetOf hplus).jet (i :: β) := by
            refine extHasWeakDerivMultiOn.ae_eq_restrict (u := f)
              (g₁ := (extWkpJetOf hplusβ).jet [i])
              (g₂ := (extWkpJetOf hplus).jet (i :: β)) (is := i :: β)
              (ext_isOpen_extPatchPlus r) ?_ ?_ ?_ ?_
            · refine ⟨iterDeriv f β, hchainP, ?_⟩
              have h := (extWkpJetOf hplusβ).step ([] : MultiIndex n) i (by simp)
              rwa [show (extWkpJetOf hplusβ).jet ([] : MultiIndex n) = iterDeriv f β from
                (extWkpJetOf hplusβ).nil] at h
            · exact (extWkpJetOf hplus).toMultiOn (i :: β) (by
                simp only [List.length_cons]; omega)
            · exact (extWkpJetOf hplusβ).locallyIntegrableOn hp1 (by simp)
            · exact (extWkpJetOf hplus).locallyIntegrableOn hp1 (by
                simp only [List.length_cons]; omega)
          exact h1.trans h2
        · have h1 : G [i] =ᵐ[volume.restrict (extPatchMinus (n := n) r)]
              (extWkpJetOf hminusβ).jet [i] := hGminus i
          have h2 : (extWkpJetOf hminusβ).jet [i]
              =ᵐ[volume.restrict (extPatchMinus (n := n) r)]
              (extWkpJetOf hminus).jet (i :: β) := by
            refine extHasWeakDerivMultiOn.ae_eq_restrict (u := f)
              (g₁ := (extWkpJetOf hminusβ).jet [i])
              (g₂ := (extWkpJetOf hminus).jet (i :: β)) (is := i :: β)
              (ext_isOpen_extPatchMinus r) ?_ ?_ ?_ ?_
            · refine ⟨iterDeriv f β, hchainM, ?_⟩
              have h := (extWkpJetOf hminusβ).step ([] : MultiIndex n) i (by simp)
              rwa [show (extWkpJetOf hminusβ).jet ([] : MultiIndex n) = iterDeriv f β from
                (extWkpJetOf hminusβ).nil] at h
            · exact (extWkpJetOf hminus).toMultiOn (i :: β) (by
                simp only [List.length_cons]; omega)
            · exact (extWkpJetOf hminusβ).locallyIntegrableOn hp1 (by simp)
            · exact (extWkpJetOf hminus).locallyIntegrableOn hp1 (by
                simp only [List.length_cons]; omega)
          exact h1.trans h2
      -- 新成员性 `f ∈ W^{m+2,p}(B)`
      have hmem' : extMemWkpOnLoc p (m + 1 + 1) (extPatchBall (n := n) r) f := by
        intro is his
        match is with
        | [] => exact ⟨f, rfl, hfB⟩
        | i :: β =>
            by_cases hβ : β.length ≤ m
            · exact ⟨(extWkpJetOf hmem).jet (i :: β),
                (extWkpJetOf hmem).toMultiOn (i :: β) (by
                  simp only [List.length_cons]; omega),
                (extWkpJetOf hmem).memLp (i :: β) (by
                  simp only [List.length_cons]; omega)⟩
            · have hβ2 : β.length = m + 1 := by
                simp only [List.length_cons] at his; omega
              obtain ⟨g, hgwd, hgLp, -, -⟩ := key i β hβ2
              exact ⟨g, ⟨iterDeriv f β, hchainB β hβ2, hgwd⟩, hgLp⟩
      refine ⟨hmem', ?_⟩
      intro is his
      by_cases hlow : is.length ≤ m + 1
      · -- 低阶：与 `hmem` 的射流比较，再限制到 `B^±`
        have h1 : (extWkpJetOf hmem').jet is
            =ᵐ[volume.restrict (extPatchBall (n := n) r)] (extWkpJetOf hmem).jet is :=
          extWkpJetOf_ae_eq_of_le hp1 Metric.isOpen_ball hmem' hmem (by omega) is hlow
        constructor
        · refine (h1.filter_mono (ae_mono (Measure.restrict_mono
            (extPatchPlus_subset_ball (n := n) r) (le_refl volume)))).trans (hagree is hlow).1
        · refine (h1.filter_mono (ae_mono (Measure.restrict_mono
            (extPatchMinus_subset_ball (n := n) r) (le_refl volume)))).trans (hagree is hlow).2
      · -- 高阶：两边的代表都是 `f` 的 `is` 阶弱导数
        have hislen : is.length = m + 1 + 1 := by omega
        match is with
        | [] => simp at hislen
        | i :: β =>
            have hβ2 : β.length = m + 1 := by
              simp only [List.length_cons] at hislen; omega
            obtain ⟨g, hgwd, hgLp, hgplus, hgminus⟩ := key i β hβ2
            have hA : extHasWeakDerivMultiOn f (i :: β) ((extWkpJetOf hmem').jet (i :: β))
                (extPatchBall (n := n) r) :=
              (extWkpJetOf hmem').toMultiOn (i :: β) (by
                simp only [List.length_cons]; omega)
            have hB : extHasWeakDerivMultiOn f (i :: β) g (extPatchBall (n := n) r) :=
              ⟨iterDeriv f β, hchainB β hβ2, hgwd⟩
            have heq : (extWkpJetOf hmem').jet (i :: β)
                =ᵐ[volume.restrict (extPatchBall (n := n) r)] g :=
              extHasWeakDerivMultiOn.ae_eq_restrict Metric.isOpen_ball hA hB
                ((extWkpJetOf hmem').locallyIntegrableOn hp1 (by
                  simp only [List.length_cons]; omega))
                (ext_locallyIntegrableOn_of_memLp hgLp hp1)
            constructor
            · exact (heq.filter_mono (ae_mono (Measure.restrict_mono
                (extPatchPlus_subset_ball (n := n) r) (le_refl volume)))).trans hgplus
            · exact (heq.filter_mono (ae_mono (Measure.restrict_mono
                (extPatchMinus_subset_ball (n := n) r) (le_refl volume)))).trans hgminus

/-- **`lemma:ch05-片状Wkp`（`k ≥ 1`）**（L1407–1423）。

`f ∈ C^{k-1}(B)`、`f|_{B^±} ∈ W^{k,p}(B^±)` ⟹ `f ∈ W^{k,p}(B)`，且 `f` 在 `B` 上的
`W^{k,p}` 射流每一阶都在 `B^±` 上分别与两侧射流 a.e. 相等（即笔记的逐块求导公式）。 -/
theorem extMemWkpOnLoc_patch {r : ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ (((k - 1 : ℕ)) : ℕ∞) f (extPatchBall (n := n) r))
    (hplus : extMemWkpOnLoc p k (extPatchPlus (n := n) r) f)
    (hminus : extMemWkpOnLoc p k (extPatchMinus (n := n) r) f) :
    extMemWkpOnLoc p k (extPatchBall (n := n) r) f ∧
      ∃ J : ExtWkpJet p k (extPatchBall (n := n) r) f,
        (∀ is : MultiIndex n, is.length ≤ k →
          J.jet is =ᵐ[volume.restrict (extPatchPlus (n := n) r)]
            (extWkpJetOf hplus).jet is) ∧
        (∀ is : MultiIndex n, is.length ≤ k →
          J.jet is =ᵐ[volume.restrict (extPatchMinus (n := n) r)]
            (extWkpJetOf hminus).jet is) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hf' : ContDiffOn ℝ (m : ℕ∞) f (extPatchBall (n := n) r) := by
    simpa using hf
  obtain ⟨hmem, hagree⟩ :=
    extMemWkpOnLoc_patch_step (n := n) m (m + 1) (le_refl _) hp1 hf' hplus hminus
  exact ⟨hmem, extWkpJetOf hmem, fun is his => (hagree is his).1,
    fun is his => (hagree is his).2⟩

/-! ## 四、`lemma:ch05-边界拉直覆盖`：目标球与边界像 -/

/-- **图卡坐标下的界面刻画**（`lemma:ch05-边界拉直覆盖` Step 4 的坐标形式）。

设 `U` 开、`f` 连续且沿法向不变，且在 `ball x ρ` 上 `U = {f(Q·) < (Q·)_t}`。
则 `∂U` 在该球内恰是 `{f(Q·) = (Q·)_t}`。

证明：`h := (Q·)_t − f(Q·)` 连续，`U ∩ ball x ρ = {h > 0}`。
`v ∈ ∂U` 时 `v ∉ U` 给出 `h v ≤ 0`，`v ∈ closure U`（用 `closure (U ∩ ball)`，
`U` 开）与 `h` 连续给出 `h v ≥ 0`；反之 `h v = 0` 时 `v ∉ U`，而沿法向
`v + s·Q⁻¹e_t`（`s > 0` 小）满足 `h = s > 0`，故落在 `U` 中且趋于 `v`，
于是 `v ∈ closure U`。 -/
theorem bridge_frontier_graph_iff {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {x : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hfcont : Continuous f)
    (hfinv : ∀ (y : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      f (y + c • extNormalVec (n := n)) = f y)
    (hball : ∀ v ∈ Metric.ball x ρ,
      (v ∈ U ↔ f (Q v) < (Q v) (lastCoord (n := n)))) :
    ∀ v ∈ Metric.ball x ρ,
      (v ∈ frontier U ↔ f (Q v) = (Q v) (lastCoord (n := n))) := by
  intro v hv
  set h : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun w => (Q w) (lastCoord (n := n)) - f (Q w) with hh
  have hQcont : Continuous (fun w : EuclideanSpace ℝ (Fin n) =>
      (Q w) (lastCoord (n := n))) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (lastCoord (n := n))).continuous.comp Q.continuous
  have hcont : Continuous h := hQcont.sub (hfcont.comp Q.continuous)
  have hchar : ∀ u ∈ Metric.ball x ρ, (u ∈ U ↔ 0 < h u) := by
    intro u hu
    rw [hball u hu]
    simp only [hh]
    constructor <;> intro h' <;> linarith
  -- 沿法向平移把 `h` 抬高 `s`
  have hshift : ∀ (y : EuclideanSpace ℝ (Fin n)) (s : ℝ),
      h (y + s • Q.symm (extNormalVec (n := n))) = h y + s := by
    intro y s
    have h1 : Q (y + s • Q.symm (extNormalVec (n := n)))
        = Q y + s • extNormalVec (n := n) := by
      rw [map_add, map_smul, LinearIsometryEquiv.apply_symm_apply]
    have hcoord : (Q y + s • extNormalVec (n := n)) (lastCoord (n := n))
        = (Q y) (lastCoord (n := n)) + s := by
      simp [extNormalVec_self]
    simp only [hh, h1, hcoord, hfinv (Q y) s]
    ring
  have hwnorm : ‖Q.symm (extNormalVec (n := n))‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]
    simp [extNormalVec]
  constructor
  · -- `∂U` 上的点：`h v = 0`
    intro hvf
    have hnotU : v ∉ U := by
      intro hmem
      exact hvf.2 (by rwa [hUo.interior_eq])
    have hle : h v ≤ 0 := not_lt.mp (fun hlt => hnotU ((hchar v hv).mpr hlt))
    have hcl : v ∈ closure (U ∩ Metric.ball x ρ) :=
      IsOpen.closure_inter Metric.isOpen_ball ⟨hvf.1, hv⟩
    have himg : h v ∈ closure (h '' (U ∩ Metric.ball x ρ)) :=
      image_closure_subset_closure_image hcont ⟨v, hcl, rfl⟩
    have hsub : h '' (U ∩ Metric.ball x ρ) ⊆ Set.Ici (0 : ℝ) := by
      rintro _ ⟨u, hu, rfl⟩
      exact le_of_lt ((hchar u hu.2).mp hu.1)
    have hge : 0 ≤ h v := closure_minimal hsub isClosed_Ici himg
    have h0 : h v = 0 := le_antisymm hle hge
    simp only [hh] at h0 ⊢
    linarith
  · -- `h v = 0` 的点：沿法向逼近
    intro hfv
    have h0 : h v = 0 := by simp only [hh]; linarith
    have hnotU : v ∉ U := by
      intro hmem
      have hlt := (hchar v hv).mp hmem
      rw [h0] at hlt
      exact lt_irrefl 0 hlt
    have hcl : v ∈ closure U := by
      rw [mem_closure_iff_seq_limit]
      set c : ℝ := (ρ - dist v x) / 2 with hc
      have hvdist : dist v x < ρ := Metric.mem_ball.mp hv
      have hcpos : 0 < c := by rw [hc]; linarith
      have hdt : dist v x + c < ρ := by rw [hc]; linarith
      set w : EuclideanSpace ℝ (Fin n) := Q.symm (extNormalVec (n := n)) with hw
      refine ⟨fun n : ℕ => v + (c / ((n : ℝ) + 1)) • w, ?_, ?_⟩
      · intro n
        have hs0 : 0 < c / ((n : ℝ) + 1) := by positivity
        have hsle : c / ((n : ℝ) + 1) ≤ c := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
            have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            linarith
          calc c = c * 1 := by ring
            _ ≤ c * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left h1 (le_of_lt hcpos)
        have hnorm : ‖v + (c / ((n : ℝ) + 1)) • w - x‖ ≤ dist v x + c := by
          have heq : v + (c / ((n : ℝ) + 1)) • w - x
              = (v - x) + (c / ((n : ℝ) + 1)) • w := by abel
          rw [heq]
          calc ‖(v - x) + (c / ((n : ℝ) + 1)) • w‖
              ≤ ‖v - x‖ + ‖(c / ((n : ℝ) + 1)) • w‖ := norm_add_le _ _
            _ = ‖v - x‖ + (c / ((n : ℝ) + 1)) * ‖w‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
            _ ≤ ‖v - x‖ + c := by
                have h1 : (c / ((n : ℝ) + 1)) * ‖w‖ ≤ c := by
                  rw [hwnorm, mul_one]; exact hsle
                linarith [norm_nonneg (v - x)]
            _ = dist v x + c := by
                rw [dist_eq_norm v x]
        have hmem_ball : v + (c / ((n : ℝ) + 1)) • w ∈ Metric.ball x ρ := by
          rw [Metric.mem_ball]
          exact lt_of_le_of_lt hnorm hdt
        have hval : h (v + (c / ((n : ℝ) + 1)) • w) = c / ((n : ℝ) + 1) := by
          rw [hw, hshift v (c / ((n : ℝ) + 1)), h0, zero_add]
        exact (hchar _ hmem_ball).mpr (by rw [hval]; exact hs0)
      · have hs0 : Filter.Tendsto (fun n : ℕ => c / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) := by
          have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
              Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
          have h2 := h1.const_mul c
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h2
        have h4 : Filter.Tendsto (fun n : ℕ => (c / ((n : ℝ) + 1)) • w)
            Filter.atTop (𝓝 ((0 : ℝ) • w)) := hs0.smul_const w
        have h5 : Filter.Tendsto (fun n : ℕ => v + (c / ((n : ℝ) + 1)) • w)
            Filter.atTop (𝓝 (v + (0 : ℝ) • w)) := tendsto_const_nhds.add h4
        simpa using h5
    exact ⟨hcl, by rw [hUo.interior_eq]; exact hnotU⟩

set_option maxHeartbeats 1600000 in
/-- **`lemma:ch05-边界拉直覆盖` 的逐点拉直卡**（笔记 Step 1–4，L2270–2461）。

对每个边界点 `x ∈ ∂U`，存在开集 `W ∋ x`、半径 `r > 0`、互逆的 `C¹` 映射
`Φ, Ψ : ℝⁿ → ℝⁿ`，使

* `Φ '' W = B(0,r)`（即 `Φ : W → B(0,r)` 可逆、`Ψ` 是其逆）；
* `Φ '' (W ∩ U) = B⁺(0,r)`、`Φ '' (W ∩ ∂U) = B⁰(0,r)`；
* 逐点刻画：`y ∈ W` 时 `y ∈ U ↔ 0 < (Φ y)_t`、`y ∈ ∂U ↔ (Φ y)_t = 0`。

构造：由 `IsC1Boundary` 的拉平卡得边界函数 `ψ`，反向桥 `bridge_local_graph` 给出
线性等距 `Q` 与 `C¹` 切向不变函数 `f`，使 `U` 在 `ball x ρ` 内由 `f(Qv) < (Qv)_t`
刻画；剪切 `Φ₀ = extGraphFlatten f ∘ Q`（`det DΦ₀ = 1`）把该区域拉成上半空间。
最后平移到以原点为心的目标球：`Φ := Φ₀ − Φ₀ x`（`(Φ₀ x)_t = 0`），
`W := Φ⁻¹(B(0,r))`。 -/
theorem ext_exists_boundaryFlatteningChart
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hC1 : IsC1Boundary U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier U) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ)
      (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      0 < r ∧ IsOpen W ∧ x ∈ W ∧ Φ x = 0 ∧
      (∀ y, Ψ (Φ y) = y) ∧ (∀ y, Φ (Ψ y) = y) ∧
      Continuous Φ ∧ Continuous Ψ ∧
      Φ '' W = Metric.ball 0 r ∧
      Φ '' (U ∩ W) = Metric.ball 0 r ∩ {y | 0 < y (lastCoord (n := n))} ∧
      Φ '' (frontier U ∩ W) = Metric.ball 0 r ∩ {y | y (lastCoord (n := n)) = 0} ∧
      (∀ y ∈ W, (y ∈ U ↔ 0 < Φ y (lastCoord (n := n)))) ∧
      (∀ y ∈ W, (y ∈ frontier U ↔ Φ y (lastCoord (n := n)) = 0)) := by
  classical
  -- ① 抽象拉平卡 → 边界函数 `ψ = Ψ_t`
  obtain ⟨V, hVo, hxV, Ψc, hVsub, hΨcd, hΨsymmcd, himg⟩ := hC1 x hx
  obtain ⟨hψcd, hψx, -, hψne⟩ :=
    bridge_psi_data (n := n) hVo hxV hVsub hΨcd hΨsymmcd himg hx
  have hchart : ∀ z ∈ V, (z ∈ U ↔ 0 < (Ψc z) (lastCoord (n := n))) :=
    fun z hz => bridge_chart_mem_iff hVsub himg hz
  -- ② 显式图像表示
  obtain ⟨Q, f, ρ, hρ, hfcd, hfinv0, hball⟩ :=
    bridge_local_graph (n := n) hVo hxV hchart hψcd hψx hψne
  have hfinv : ExtTangentialInvariant (n := n) f := hfinv0
  -- ③ 剪切 `Φ₀`、其逆 `Ψ₀`
  set Φ₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => extGraphFlatten (n := n) f (Q y) with hΦ₀
  set Ψ₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => Q.symm (extGraphUnflatten (n := n) f y) with hΨ₀
  have hΦ₀Ψ₀ : ∀ y, Φ₀ (Ψ₀ y) = y := by
    intro y
    rw [hΦ₀, hΨ₀]
    simp only []
    rw [Q.apply_symm_apply, extGraphFlatten_unflatten hfinv]
  have hΨ₀Φ₀ : ∀ y, Ψ₀ (Φ₀ y) = y := by
    intro y
    rw [hΦ₀, hΨ₀]
    simp only []
    rw [extGraphUnflatten_flatten hfinv, Q.symm_apply_apply]
  -- ④ 平移到原点
  set c : EuclideanSpace ℝ (Fin n) := Φ₀ x with hc
  set Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => Φ₀ y - c with hΦ
  set Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => Ψ₀ (y + c) with hΨ
  have hΦx : Φ x = 0 := by
    rw [hΦ, hc]; exact sub_self _
  have hΨΦ : ∀ y, Ψ (Φ y) = y := by
    intro y
    rw [hΦ, hΨ]
    simp only []
    rw [show Φ₀ y - c + c = Φ₀ y from sub_add_cancel _ _]
    exact hΨ₀Φ₀ y
  have hΦΨ : ∀ y, Φ (Ψ y) = y := by
    intro y
    rw [hΦ, hΨ]
    simp only []
    rw [hΦ₀Ψ₀ (y + c)]
    abel
  -- ⑤ 连续性
  have hflatten : Continuous (extGraphFlatten (n := n) f) := by
    have h2 : Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
        y - f y • extNormalVec (n := n)) :=
      continuous_id.sub (hfcd.continuous.smul continuous_const)
    exact h2
  have hunflatten : Continuous (extGraphUnflatten (n := n) f) := by
    have h2 : Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
        y + f y • extNormalVec (n := n)) :=
      continuous_id.add (hfcd.continuous.smul continuous_const)
    exact h2
  have hΦ₀c : Continuous Φ₀ := hflatten.comp Q.continuous
  have hΨ₀c : Continuous Ψ₀ := Q.symm.continuous.comp hunflatten
  have hΦcd : Continuous Φ := hΦ₀c.sub continuous_const
  have hΨcd : Continuous Ψ := hΨ₀c.comp (continuous_id.add continuous_const)

  -- ⑥ 法向坐标：`(Φ y)_t = (Q y)_t − f(Q y)`
  have hΦ₀val : ∀ y, (Φ₀ y) (lastCoord (n := n))
      = (Q y) (lastCoord (n := n)) - f (Q y) := by
    intro y
    rw [hΦ₀]
    exact extGraphFlatten_coord f (Q y)
  have hfrontball := bridge_frontier_graph_iff (n := n) hUo hρ hfcd.continuous hfinv0 hball
  have hc_t : c (lastCoord (n := n)) = 0 := by
    have h2 : f (Q x) = (Q x) (lastCoord (n := n)) :=
      hfrontball x (Metric.mem_ball_self hρ) |>.mp hx
    rw [hc, hΦ₀val x]
    linarith
  have hval : ∀ y, Φ y (lastCoord (n := n))
      = (Q y) (lastCoord (n := n)) - f (Q y) := by
    intro y
    show (Φ₀ y) (lastCoord (n := n)) - c (lastCoord (n := n)) = _
    rw [hΦ₀val y, hc_t, sub_zero]
  -- ⑦ 目标球
  have hΦopen : IsOpenMap Φ := by
    intro o ho
    have h1 : Φ '' o = Ψ ⁻¹' o := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        show Ψ (Φ z) ∈ o
        rw [hΨΦ z]; exact hz
      · intro hy
        exact ⟨Ψ y, hy, hΦΨ y⟩
    rw [h1]
    exact hΨcd.isOpen_preimage o ho
  obtain ⟨r, hr, hrsub⟩ : ∃ r : ℝ, 0 < r ∧ Metric.ball 0 r ⊆ Φ '' Metric.ball x ρ := by
    have hopen : IsOpen (Φ '' Metric.ball x ρ) := hΦopen _ Metric.isOpen_ball
    have hmem0 : Φ x ∈ Φ '' Metric.ball x ρ := ⟨x, Metric.mem_ball_self hρ, rfl⟩
    rw [hΦx] at hmem0
    exact Metric.isOpen_iff.mp hopen 0 hmem0
  -- ⑧ 包含关系
  have hWsub : Φ ⁻¹' Metric.ball 0 r ⊆ Metric.ball x ρ := by
    intro y hy
    have hyB : Φ y ∈ Metric.ball 0 r := by simpa only [Set.mem_preimage] using hy
    have hy' : Φ y ∈ Φ '' Metric.ball x ρ := hrsub hyB
    obtain ⟨u, hu, huy⟩ := hy'
    have huy' : u = y := by
      have h := congrArg Ψ huy
      rwa [hΨΦ u, hΨΦ y] at h
    rwa [huy'] at hu
  have hmem : ∀ y, y ∈ Φ ⁻¹' Metric.ball 0 r →
      (y ∈ U ↔ 0 < Φ y (lastCoord (n := n))) := by
    intro y hy
    have hyb : y ∈ Metric.ball x ρ := hWsub hy
    have h1 := hball y hyb
    rw [hval y]
    constructor
    · intro h; linarith [h1.mp h]
    · intro h; exact h1.mpr (by linarith)
  have hfront : ∀ y, y ∈ Φ ⁻¹' Metric.ball 0 r →
      (y ∈ frontier U ↔ Φ y (lastCoord (n := n)) = 0) := by
    intro y hy
    have hyb : y ∈ Metric.ball x ρ := hWsub hy
    have h1 := hfrontball y hyb
    rw [hval y]
    constructor
    · intro h; linarith [h1.mp h]
    · intro h; exact h1.mpr (by linarith)
  -- ⑨ 三个像集
  have hImW : Φ '' (Φ ⁻¹' Metric.ball 0 r) = Metric.ball 0 r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [Set.mem_preimage] using hz
    · intro hy
      have h1 : Φ (Ψ y) ∈ Metric.ball 0 r := by rw [hΦΨ y]; exact hy
      exact ⟨Ψ y, by simpa only [Set.mem_preimage] using h1, hΦΨ y⟩
  have hImU : Φ '' (U ∩ Φ ⁻¹' Metric.ball 0 r)
      = Metric.ball 0 r ∩ {y : EuclideanSpace ℝ (Fin n) |
          0 < y (lastCoord (n := n))} := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzU, hzW⟩, rfl⟩
      exact ⟨by simpa only [Set.mem_preimage] using hzW, (hmem z hzW).mp hzU⟩
    · rintro ⟨hyB, hyt⟩
      have hyW : Ψ y ∈ Φ ⁻¹' Metric.ball 0 r := by
        have h1 : Φ (Ψ y) ∈ Metric.ball 0 r := by rw [hΦΨ y]; exact hyB
        simpa only [Set.mem_preimage] using h1
      have hyU : Ψ y ∈ U := (hmem (Ψ y) hyW).mpr (by
        rw [hΦΨ y]; exact hyt)
      exact ⟨Ψ y, ⟨hyU, hyW⟩, hΦΨ y⟩
  have hImF : Φ '' (frontier U ∩ Φ ⁻¹' Metric.ball 0 r)
      = Metric.ball 0 r ∩ {y : EuclideanSpace ℝ (Fin n) |
          y (lastCoord (n := n)) = 0} := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzF, hzW⟩, rfl⟩
      exact ⟨by simpa only [Set.mem_preimage] using hzW, (hfront z hzW).mp hzF⟩
    · rintro ⟨hyB, hyt⟩
      have hyW : Ψ y ∈ Φ ⁻¹' Metric.ball 0 r := by
        have h1 : Φ (Ψ y) ∈ Metric.ball 0 r := by rw [hΦΨ y]; exact hyB
        simpa only [Set.mem_preimage] using h1
      have hyF : Ψ y ∈ frontier U := (hfront (Ψ y) hyW).mpr (by
        rw [hΦΨ y]; exact hyt)
      exact ⟨Ψ y, ⟨hyF, hyW⟩, hΦΨ y⟩
  -- ⑩ 组装
  have hWopen : IsOpen (Φ ⁻¹' Metric.ball 0 r) :=
    hΦcd.isOpen_preimage _ Metric.isOpen_ball
  have hxW : x ∈ Φ ⁻¹' Metric.ball 0 r := by
    have h1 : Φ x ∈ Metric.ball 0 r := by rw [hΦx]; exact Metric.mem_ball_self hr
    simpa only [Set.mem_preimage] using h1
  exact ⟨Φ ⁻¹' Metric.ball 0 r, r, Φ, Ψ, hr, hWopen, hxW, hΦx, hΨΦ, hΦΨ, hΦcd, hΨcd,
    hImW, hImU, hImF, hmem, hfront⟩

/-- **把拉直卡收紧到给定的开邻域内**（笔记 Step 2 的 `W_i ⊂⊂ V` 前置）。

对边界点 `x` 与任意开邻域 `V ∋ x`，可以把 `ext_exists_boundaryFlatteningChart` 中的 `W`
换成一个更小的 `W ⊆ V`，其余结论全部保持：`Φ '' (W₀ ∩ V)` 是 `0` 的开邻域，
在其中取目标球 `B(0,r)` 即可。 -/
theorem ext_exists_boundaryFlatteningChart_subset
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hC1 : IsC1Boundary U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier U)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V) (hxV : x ∈ V) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ)
      (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      0 < r ∧ IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      (∀ y, Ψ (Φ y) = y) ∧ (∀ y, Φ (Ψ y) = y) ∧
      Continuous Φ ∧ Continuous Ψ ∧
      Φ '' W = Metric.ball 0 r ∧
      Φ '' (U ∩ W) = Metric.ball 0 r ∩ {y | 0 < y (lastCoord (n := n))} ∧
      Φ '' (frontier U ∩ W) = Metric.ball 0 r ∩ {y | y (lastCoord (n := n)) = 0} ∧
      (∀ y ∈ W, (y ∈ U ↔ 0 < Φ y (lastCoord (n := n)))) ∧
      (∀ y ∈ W, (y ∈ frontier U ↔ Φ y (lastCoord (n := n)) = 0)) := by
  obtain ⟨W₀, r₀, Φ, Ψ, -, hW₀o, hxW₀, hΦx, hΨΦ, hΦΨ, hΦc, hΨc,
    -, -, -, hmem₀, hfront₀⟩ :=
    ext_exists_boundaryFlatteningChart (n := n) hUo hC1 hx
  -- `Φ '' (W₀ ∩ V)` 是 `0` 的开邻域
  have hopen : IsOpen (Φ '' (W₀ ∩ V)) := by
    have h1 : Φ '' (W₀ ∩ V) = Ψ ⁻¹' (W₀ ∩ V) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        have h2 : Ψ (Φ z) ∈ W₀ ∩ V := by rw [hΨΦ z]; exact hz
        simpa only [Set.mem_preimage] using h2
      · intro hy
        exact ⟨Ψ y, hy, hΦΨ y⟩
    rw [h1]
    exact hΨc.isOpen_preimage _ (hW₀o.inter hVo)
  have hmem0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Φ '' (W₀ ∩ V) := by
    rw [← hΦx]
    exact ⟨x, ⟨hxW₀, hxV⟩, rfl⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
  -- `W := Φ⁻¹(B(0,r)) ⊆ W₀ ∩ V`
  have hWsub : Φ ⁻¹' Metric.ball 0 r ⊆ W₀ ∩ V := by
    intro y hy
    have hyB : Φ y ∈ Metric.ball 0 r := by simpa only [Set.mem_preimage] using hy
    have hy' : Φ y ∈ Φ '' (W₀ ∩ V) := hrsub hyB
    obtain ⟨u, hu, huy⟩ := hy'
    have huy' : u = y := by
      have h := congrArg Ψ huy
      rwa [hΨΦ u, hΨΦ y] at h
    rwa [huy'] at hu
  have hxW : x ∈ Φ ⁻¹' Metric.ball 0 r := by
    have h1 : Φ x ∈ Metric.ball 0 r := by rw [hΦx]; exact Metric.mem_ball_self hr
    simpa only [Set.mem_preimage] using h1
  have hmem : ∀ y ∈ Φ ⁻¹' Metric.ball 0 r,
      (y ∈ U ↔ 0 < Φ y (lastCoord (n := n))) :=
    fun y hy => hmem₀ y (hWsub hy).1
  have hfront : ∀ y ∈ Φ ⁻¹' Metric.ball 0 r,
      (y ∈ frontier U ↔ Φ y (lastCoord (n := n)) = 0) :=
    fun y hy => hfront₀ y (hWsub hy).1
  have hImW : Φ '' (Φ ⁻¹' Metric.ball 0 r) = Metric.ball 0 r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [Set.mem_preimage] using hz
    · intro hy
      have h1 : Φ (Ψ y) ∈ Metric.ball 0 r := by rw [hΦΨ y]; exact hy
      exact ⟨Ψ y, by simpa only [Set.mem_preimage] using h1, hΦΨ y⟩
  have hImU : Φ '' (U ∩ Φ ⁻¹' Metric.ball 0 r)
      = Metric.ball 0 r ∩ {y : EuclideanSpace ℝ (Fin n) |
          0 < y (lastCoord (n := n))} := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzU, hzW⟩, rfl⟩
      exact ⟨by simpa only [Set.mem_preimage] using hzW, (hmem z hzW).mp hzU⟩
    · rintro ⟨hyB, hyt⟩
      have hyW : Ψ y ∈ Φ ⁻¹' Metric.ball 0 r := by
        have h1 : Φ (Ψ y) ∈ Metric.ball 0 r := by rw [hΦΨ y]; exact hyB
        simpa only [Set.mem_preimage] using h1
      exact ⟨Ψ y, ⟨(hmem (Ψ y) hyW).mpr (by rw [hΦΨ y]; exact hyt), hyW⟩, hΦΨ y⟩
  have hImF : Φ '' (frontier U ∩ Φ ⁻¹' Metric.ball 0 r)
      = Metric.ball 0 r ∩ {y : EuclideanSpace ℝ (Fin n) |
          y (lastCoord (n := n)) = 0} := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzF, hzW⟩, rfl⟩
      exact ⟨by simpa only [Set.mem_preimage] using hzW, (hfront z hzW).mp hzF⟩
    · rintro ⟨hyB, hyt⟩
      have hyW : Ψ y ∈ Φ ⁻¹' Metric.ball 0 r := by
        have h1 : Φ (Ψ y) ∈ Metric.ball 0 r := by rw [hΦΨ y]; exact hyB
        simpa only [Set.mem_preimage] using h1
      exact ⟨Ψ y, ⟨(hfront (Ψ y) hyW).mpr (by rw [hΦΨ y]; exact hyt), hyW⟩, hΦΨ y⟩
  exact ⟨Φ ⁻¹' Metric.ball 0 r, r, Φ, Ψ, hr, hΦc.isOpen_preimage _ Metric.isOpen_ball,
    hxW, (fun y hy => (hWsub hy).2), hΨΦ, hΦΨ, hΦc, hΨc, hImW, hImU, hImF, hmem, hfront⟩

set_option maxHeartbeats 3200000 in
/-- **`lemma:ch05-边界拉直覆盖` 的边界片覆盖**（笔记 Step 1–5 的边界部分，L2270–2507）。

设 `U` 有界开、`V` 开且 `closure U ⊆ V`、`∂U` 为 `C¹`。则存在 `N`、开集
`W_1,…,W_N ⊆ V`、半径 `r_i > 0` 与互逆的 `C¹` 映射 `Φ_i, Ψ_i`，使
`∂U ⊆ ⋃_i W_i`，且每张卡都把 `W_i ∩ U` 拉成 `B⁺(0,r_i)`、把 `W_i ∩ ∂U` 拉成
`B⁰(0,r_i)`，并有 `Φ_i '' W_i = B(0,r_i)`。

（笔记的 `W_0 ⊂⊂ U` 内部片与本结论无关，见 `ext_exists_boundaryFlatteningCover_data`。） -/
theorem ext_exists_boundaryFlatteningCover_charts
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hVo : IsOpen V) (hUV : closure U ⊆ V) (hC1 : IsC1Boundary U) :
    ∃ (N : ℕ) (W : Fin N → Set (EuclideanSpace ℝ (Fin n)))
      (r : Fin N → ℝ) (Φ Ψ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      (∀ i, IsOpen (W i)) ∧ (∀ i, W i ⊆ V) ∧ frontier U ⊆ ⋃ i, W i ∧
      ∀ i, 0 < r i ∧ (∀ y, Ψ i (Φ i y) = y) ∧ (∀ y, Φ i (Ψ i y) = y) ∧
        Continuous (Φ i) ∧ Continuous (Ψ i) ∧
        Φ i '' W i = Metric.ball 0 (r i) ∧
        Φ i '' (U ∩ W i) = Metric.ball 0 (r i) ∩ {y | 0 < y (lastCoord (n := n))} ∧
        Φ i '' (frontier U ∩ W i) = Metric.ball 0 (r i) ∩
          {y | y (lastCoord (n := n)) = 0} := by
  classical
  have hbdd : Bornology.IsBounded (frontier U) := hUb.closure.subset frontier_subset_closure
  have hcomp : IsCompact (frontier U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier hbdd
  have hsel : ∀ x : frontier U,
      ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ)
        (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        0 < r ∧ IsOpen W ∧ (x : EuclideanSpace ℝ (Fin n)) ∈ W ∧ W ⊆ V ∧
        (∀ y, Ψ (Φ y) = y) ∧ (∀ y, Φ (Ψ y) = y) ∧
        Continuous Φ ∧ Continuous Ψ ∧
        Φ '' W = Metric.ball 0 r ∧
        Φ '' (U ∩ W) = Metric.ball 0 r ∩ {y | 0 < y (lastCoord (n := n))} ∧
        Φ '' (frontier U ∩ W) = Metric.ball 0 r ∩ {y | y (lastCoord (n := n)) = 0} := by
    intro x
    obtain ⟨W, r, Φ, Ψ, hr, hWo, hxW, hWV, hΨΦ, hΦΨ, hΦc, hΨc, hImW, hImU, hImF, -, -⟩ :=
      ext_exists_boundaryFlatteningChart_subset (n := n) hUo hC1 x.2 hVo
        (hUV (frontier_subset_closure x.2))
    exact ⟨W, r, Φ, Ψ, hr, hWo, hxW, hWV, hΨΦ, hΦΨ, hΦc, hΨc, hImW, hImU, hImF⟩
  choose W r Φ Ψ hr hWo hxW hWV hΨΦ hΦΨ hΦc hΨc hImW hImU hImF using hsel
  have hcov : frontier U ⊆ ⋃ x, W x := fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ :=
    hcomp.elim_finite_subcover (fun x : frontier U => W x) (fun x => hWo x) hcov
  refine ⟨Fintype.card ↥t, fun i => W ↑((Fintype.equivFin ↥t).symm i),
    fun i => r ↑((Fintype.equivFin ↥t).symm i),
    fun i => Φ ↑((Fintype.equivFin ↥t).symm i),
    fun i => Ψ ↑((Fintype.equivFin ↥t).symm i), fun i => hWo _, fun i => hWV _,
    ?_, fun i => ?_⟩
  · intro x hx
    obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
    refine Set.mem_iUnion.2 ⟨(Fintype.equivFin ↥t) ⟨y, hyt⟩, ?_⟩
    show x ∈ W ↑((Fintype.equivFin ↥t).symm ((Fintype.equivFin ↥t) ⟨y, hyt⟩))
    simpa using hxy
  · exact ⟨hr _, hΨΦ _, hΦΨ _, hΦc _, hΨc _, hImW _, hImU _, hImF _⟩
