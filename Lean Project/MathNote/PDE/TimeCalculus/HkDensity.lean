import MathNote.PDE.TimeCalculus.HkSpace
import MathNote.PDE.Approximation.CbarDensity
import MathNote.PDE.WeakDeriv.SobolevInfty

/-!
# 非零迹 `H^k` 的稠密性砖块（`C^∞` 函数在 `H^k` 中稠密）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`）。

`HkSpace.lean` 造出了非零迹的 bundled `H^k(Ω)`。要用它做 Gelfand 三元组
`H^{k+1} ⊂ H^k ⊂ (H^{k+1})*`，需要的第一条解析输入是
**`H^{k+1}(Ω)` 在 `H^k(Ω)` 中稠密**（等价于包含映射 `hkToPrev` 的像稠密，
亦即 `H^k` 按内积嵌入 `(H^{k+1})*` 的单射性）。

本文件交付这条链上的**成员性砖块**：光滑函数在**有界**开集上属于任意阶 `H^k`。

* `memHkOn_of_contDiff_of_isBounded`：`Ω` 有界开、`v` 全空间 `C^∞`
  ⟹ `v ∈ H^k(Ω)`（任意 `k`）。

理由：`v` 的各阶迭代导数在 `Ω` 上连续；`Ω` 有界故 `closure Ω` 紧，
连续函数在紧集上有界（`IsCompact.exists_bound_of_continuousOn`）；
`Ω` 有界故 `volume Ω < ⊤`（`Bornology.IsBounded.measure_lt_top`），
于是 `MemLp.of_bound` 给出各阶导数属于 `L²(Ω)`，即
`memWkpOn_of_bounded_iterDeriv`（`WeakDeriv/Sobolev.lean`）。

这条引理正是把 `CbarDensity.cbApprox_of_isC1Boundary_one`（`k = 1`、有界开、
`C¹` 边界上的 `C^∞` 逼近序列）的逼近函数升级为 `H²` 成员所需要的最后一步，
从而 `H²(Ω)` 在 `H¹(Ω)` 中稠密（对有界 `C¹` 区域，且 `n ≥ 1`）。

**注意**：`cbApprox_of_isC1Boundary_one` 要求 `[NeZero n]` 与 `IsC1Boundary Ω`；
与 Evans 原文（`∂U` 光滑）一致，而本工程 `betterSpaceMap` 的现行陈述只假设
`Ω` 开、有界（见 `OtherSpaces.lean:4457` 的审计）。一般开集上的密度需要
非零迹磨光的逼近定理，本库尚无。
-/

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-- **光滑函数在有界开集上属于任意阶 `H^k`**（非零迹，不要求紧支撑）。

`v` 全空间 `C^∞`、`Ω` 有界开 ⟹ `v ∈ H^k(Ω)` 对一切 `k`。
证明：各阶迭代导数连续且在紧集 `closure Ω` 上有界，`volume Ω < ⊤`，
故属于 `L²(Ω)`；再用 `memWkpOn_of_bounded_iterDeriv`。 -/
theorem memHkOn_of_contDiff_of_isBounded {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v) (k : ℕ) :
    MemHkOn k Ω v := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    refine ⟨?measure_univ_lt_top⟩
    have hfin : volume Ω < ⊤ := hb.measure_lt_top
    simpa using hfin
  refine memWkpOn_of_bounded_iterDeriv hv hΩo (p := 2) ?_
  intro is _
  have hcont : Continuous (iterDeriv v is) := (contDiff_iterDeriv hv is).continuous
  have hK : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  exact ⟨C, fun x hx => by
    rw [← Real.norm_eq_abs]
    exact hC x (subset_closure hx)⟩

/-! ## 二、`H²(Ω)` 在 `H¹(Ω)` 中稠密（有界开 `C¹` 区域，`n ≥ 1`） -/

/-- **`H²(Ω)` 在 `H¹(Ω)` 中稠密（`hmENorm` 形式）**。

设 `Ω` 有界开、`∂Ω` 为 `C¹`、`n ≥ 1`。对 `u ∈ H¹(Ω)` 与 `ε > 0`，存在
`v ∈ H²(Ω)` 使 `(hmENorm Ω 1 (u - v)).toReal < ε`。

证明：`cbApprox_of_isC1Boundary_one` 给出**全空间** `C^∞` 的逼近序列 `uₘ`，
它满足 `uₘ ∈ W^{1,2}(Ω)` 且每个 `|α| ≤ 1` 的 `iterDeriv (uₘ m) α` 在 `L²(Ω)` 中
收敛到 `u` 的 `α` 阶弱导数 `g α`（`CbarDensity.lean:583`）。由
`memHkOn_of_contDiff_of_isBounded` 得 `uₘ m ∈ H²(Ω)`。
取 `m` 使所有 `|α| ≤ 1` 的逼近误差 `< ε/N`（`N = card (listsUpTo 1)`，
`Filter.eventually_all` 对有限索引集取交）。对每个 `α`：
`D^α(u - uₘ m)` 的 `choose` 代表与 `D^α u - D^α uₘ m` a.e. 相等，
而 `D^α u` 的 `choose` 代表 `=ᵐ g α`、`D^α uₘ m` 的 `choose` 代表
`=ᵐ iterDeriv (uₘ m) α`（弱导数 a.e. 唯一性），故由 `eLpNorm` 的三角不等式
该坐标 `< ε/N`。最后用 `hk_hmENorm_toReal_eq_sum` 求和得 `< N · (ε/N) = ε`。 -/
theorem hk_exists_memHkOn_succ_near [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hC1 : IsC1Boundary Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemHkOn 1 Ω u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, ∃ hv : MemHkOn 2 Ω v,
      (hmENorm Ω 1 (u - v)).toReal < ε := by
  classical
  -- ① 全空间 `C^∞` 的 `W^{1,2}` 逼近序列
  obtain ⟨uₘ, hCdiff, _hmem1, hconv⟩ :=
    cbApprox_of_isC1Boundary_one hΩo hb hC1 (p := 2) (by norm_num) (by simp) hu.toMemWkpOn
  -- ② 逐 `α` 的弱导数代表 `g α` 与 `L²` 收敛
  choose g hg using fun α : ↥(listsUpTo (n := n) 1) =>
    hconv α.1 (mem_listsUpTo.mp α.2)
  -- ③ 常数 `N = card (listsUpTo 1) > 0`
  have hNpos : (0 : ℝ) < ((listsUpTo (n := n) 1).card : ℝ) := by
    have h0 : 0 < (listsUpTo (n := n) 1).card :=
      Finset.card_pos.mpr ⟨[], mem_listsUpTo.mpr (by norm_num)⟩
    exact_mod_cast h0
  have hNne : ((listsUpTo (n := n) 1).card : ℝ) ≠ 0 := ne_of_gt hNpos
  -- ④ 逐 `α`：最终逼近项 `< ε/N` 是最终成立的
  have hex : ∀ α : ↥(listsUpTo (n := n) 1), ∀ᶠ m in Filter.atTop,
      eLpNorm (fun x => iterDeriv (uₘ m) α.1 x - g α x) 2 (volume.restrict Ω)
        < ENNReal.ofReal (ε / ((listsUpTo (n := n) 1).card : ℝ)) := by
    intro α
    have hc : (0 : ℝ) < ε / ((listsUpTo (n := n) 1).card : ℝ) := div_pos hε hNpos
    exact (tendsto_order.1 (hg α).2).2 _ (by simpa using ENNReal.ofReal_pos.mpr hc)
  -- ⑤ 取一个 `M`，使所有 `|α| ≤ 1` 的逼近项同时小
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (Filter.eventually_all.mpr hex)
  have key : ∀ α : ↥(listsUpTo (n := n) 1),
      eLpNorm (fun x => iterDeriv (uₘ M) α.1 x - g α x) 2 (volume.restrict Ω)
        < ENNReal.ofReal (ε / ((listsUpTo (n := n) 1).card : ℝ)) := fun α => hM M le_rfl α
  -- ⑥ `v := uₘ M ∈ H²`
  have hv2 : MemHkOn 2 Ω (uₘ M) := memHkOn_of_contDiff_of_isBounded hΩo hb (hCdiff M) 2
  have hv1 : MemHkOn 1 Ω (uₘ M) := MemHkOn_mono (by norm_num) hv2
  refine ⟨uₘ M, hv2, ?_⟩
  have hsub : MemHkOn 1 Ω (u - uₘ M) := MemWkpOn.sub hu hv1
  rw [hk_hmENorm_toReal_eq_sum hsub]
  -- ⑦ 逐坐标估计
  have hcoord : ∀ α : ↥(listsUpTo (n := n) 1),
      (hkDerivENorm Ω hsub α).toReal < ε / ((listsUpTo (n := n) 1).card : ℝ) := by
    intro α
    have hα : α.1.length ≤ 1 := mem_listsUpTo.mp α.2
    have hlt : hkDerivENorm Ω hsub α
        < ENNReal.ofReal (ε / ((listsUpTo (n := n) 1).card : ℝ)) := by
      have hrep_sub : HasWeakDerivMulti (u - uₘ M) α.1
          (Classical.choose (hsub.toMemWkpOn α.1 hα)) :=
        (Classical.choose_spec (hsub.toMemWkpOn α.1 hα)).1
      have hrep_u : HasWeakDerivMulti u α.1
          (Classical.choose (hu.toMemWkpOn α.1 hα)) :=
        (Classical.choose_spec (hu.toMemWkpOn α.1 hα)).1
      have hrep_v : HasWeakDerivMulti (uₘ M) α.1
          (Classical.choose (hv1.toMemWkpOn α.1 hα)) :=
        (Classical.choose_spec (hv1.toMemWkpOn α.1 hα)).1
      -- `D^α(u - v) = D^α u - D^α v`（弱导数对减法封闭）
      have hdiff : HasWeakDerivMulti (u - uₘ M) α.1
          (Classical.choose (hu.toMemWkpOn α.1 hα)
            - Classical.choose (hv1.toMemWkpOn α.1 hα)) :=
        HasWeakDerivMulti.add hrep_u hrep_v.neg
      have hrep_sub_eq : Classical.choose (hsub.toMemWkpOn α.1 hα)
          =ᵐ[volume] (Classical.choose (hu.toMemWkpOn α.1 hα)
            - Classical.choose (hv1.toMemWkpOn α.1 hα)) :=
        hrep_sub.ae_eq hdiff
      have hrep_v_iter : Classical.choose (hv1.toMemWkpOn α.1 hα)
          =ᵐ[volume] iterDeriv (uₘ M) α.1 :=
        hrep_v.ae_eq (hasWeakDerivMulti_iterDeriv (hCdiff M) α.1)
      have hzero : eLpNorm (fun x => Classical.choose (hu.toMemWkpOn α.1 hα) x - g α x) 2
          (volume.restrict Ω) = 0 := by
        have hae : (fun x => Classical.choose (hu.toMemWkpOn α.1 hα) x - g α x)
            =ᵐ[volume.restrict Ω] 0 := by
          filter_upwards [ae_restrict_of_ae (hrep_u.ae_eq (hg α).1)] with x hx
          simp [hx]
        rw [eLpNorm_congr_ae hae]
        simp
      have hsecond : eLpNorm (fun x => g α x - Classical.choose (hv1.toMemWkpOn α.1 hα) x) 2
          (volume.restrict Ω)
          = eLpNorm (fun x => g α x - iterDeriv (uₘ M) α.1 x) 2 (volume.restrict Ω) := by
        apply eLpNorm_congr_ae
        filter_upwards [ae_restrict_of_ae hrep_v_iter] with x hx
        rw [hx]
      calc hkDerivENorm Ω hsub α
          = eLpNorm (Classical.choose (hsub.toMemWkpOn α.1 hα)) 2 (volume.restrict Ω) := rfl
        _ = eLpNorm (fun x => Classical.choose (hu.toMemWkpOn α.1 hα) x
              - Classical.choose (hv1.toMemWkpOn α.1 hα) x) 2 (volume.restrict Ω) :=
            eLpNorm_congr_ae (ae_restrict_of_ae hrep_sub_eq)
        _ ≤ eLpNorm (fun x => Classical.choose (hu.toMemWkpOn α.1 hα) x - g α x) 2
              (volume.restrict Ω)
            + eLpNorm (fun x => g α x - Classical.choose (hv1.toMemWkpOn α.1 hα) x) 2
              (volume.restrict Ω) := by
            have hfun : (fun x => Classical.choose (hu.toMemWkpOn α.1 hα) x
                  - Classical.choose (hv1.toMemWkpOn α.1 hα) x)
                = (fun x => Classical.choose (hu.toMemWkpOn α.1 hα) x - g α x)
                  + (fun x => g α x - Classical.choose (hv1.toMemWkpOn α.1 hα) x) := by
              funext x
              simp only [Pi.add_apply, Pi.sub_apply]
              ring
            rw [hfun]
            exact eLpNorm_add_le (by norm_num)
        _ = 0 + eLpNorm (fun x => g α x - iterDeriv (uₘ M) α.1 x) 2 (volume.restrict Ω) := by
            rw [hzero, hsecond]
        _ < ENNReal.ofReal (ε / ((listsUpTo (n := n) 1).card : ℝ)) := by
            rw [zero_add]
            have hneg : (fun x => g α x - iterDeriv (uₘ M) α.1 x)
                = -(fun x => iterDeriv (uₘ M) α.1 x - g α x) := by
              funext x
              simp only [Pi.neg_apply]
              ring
            rw [hneg, eLpNorm_neg]
            exact key α
    have hne : hkDerivENorm Ω hsub α ≠ ⊤ := by
      intro h
      rw [h] at hlt
      exact not_top_lt hlt
    rw [← ENNReal.toReal_ofReal (le_of_lt (div_pos hε hNpos))]
    exact (ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top).mpr hlt
  -- ⑧ 求和
  calc (∑ α : ↥(listsUpTo (n := n) 1), (hkDerivENorm Ω hsub α).toReal)
      < ∑ _α : ↥(listsUpTo (n := n) 1), ε / ((listsUpTo (n := n) 1).card : ℝ) := by
        refine Finset.sum_lt_sum (fun α _ => le_of_lt (hcoord α))
          ⟨⟨[], mem_listsUpTo.mpr (by norm_num)⟩, Finset.mem_univ _, hcoord _⟩
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        field_simp
/-- **`H²(Ω)` 的像在 `H¹(Ω)` 的 ℓ² 范数下稠密**。

这是 `hk_exists_memHkOn_succ_near` 的 ℓ² 形式：用坐标恒等式
`hkImgFun u - hkImgFun v = hkImgFun (u - v)`（逐坐标由弱导数对减法封闭 +
a.e. 唯一性）把差搬到 `u - v`，再用 `hk_norm_le_hmENorm_toReal`。 -/
theorem hk_exists_imgFun_near [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hC1 : IsC1Boundary Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemHkOn 1 Ω u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, ∃ hv : MemHkOn 2 Ω v,
      ‖hkImgFun Ω 1 u hu - hkImgFun Ω 1 v (MemHkOn_mono (by norm_num) hv)‖ < ε := by
  obtain ⟨v, hv2, hnear⟩ := hk_exists_memHkOn_succ_near hΩo hb hC1 hu hε
  have hv1 : MemHkOn 1 Ω v := MemHkOn_mono (by norm_num) hv2
  refine ⟨v, hv2, ?_⟩
  have hsub : MemHkOn 1 Ω (u - v) := MemWkpOn.sub hu hv1
  -- 坐标恒等式
  have hcoord : ∀ α : ↥(listsUpTo (n := n) 1),
      hkDerivLp Ω hu α - hkDerivLp Ω hv1 α = hkDerivLp Ω hsub α := by
    intro α
    have hα : α.1.length ≤ 1 := mem_listsUpTo.mp α.2
    have hrep_sub : HasWeakDerivMulti (u - v) α.1
        (Classical.choose (hsub.toMemWkpOn α.1 hα)) :=
      (Classical.choose_spec (hsub.toMemWkpOn α.1 hα)).1
    have hrep_u : HasWeakDerivMulti u α.1
        (Classical.choose (hu.toMemWkpOn α.1 hα)) :=
      (Classical.choose_spec (hu.toMemWkpOn α.1 hα)).1
    have hrep_v : HasWeakDerivMulti v α.1
        (Classical.choose (hv1.toMemWkpOn α.1 hα)) :=
      (Classical.choose_spec (hv1.toMemWkpOn α.1 hα)).1
    have hdiff : HasWeakDerivMulti (u - v) α.1
        (Classical.choose (hu.toMemWkpOn α.1 hα)
          - Classical.choose (hv1.toMemWkpOn α.1 hα)) :=
      HasWeakDerivMulti.add hrep_u hrep_v.neg
    have heq : Classical.choose (hsub.toMemWkpOn α.1 hα)
        =ᵐ[volume] (Classical.choose (hu.toMemWkpOn α.1 hα)
          - Classical.choose (hv1.toMemWkpOn α.1 hα)) :=
      hrep_sub.ae_eq hdiff
    simp only [hkDerivLp]
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (ae_restrict_of_ae heq.symm)
  have hdiff_fun : hkImgFun Ω 1 u hu - hkImgFun Ω 1 v hv1
      = hkImgFun Ω 1 (u - v) hsub := by
    refine PiLp.ext (fun α => ?_)
    rw [PiLp.sub_apply, hkImgFun_apply, hkImgFun_apply, hkImgFun_apply]
    exact hcoord α
  rw [show hkImgFun Ω 1 v (MemHkOn_mono (by norm_num) hv2) = hkImgFun Ω 1 v hv1 from
    hkImgFun_irrel _ _]
  rw [hdiff_fun]
  calc ‖hkImgFun Ω 1 (u - v) hsub‖ = ‖hkMkC Ω 1 ⟨u - v, hsub⟩‖ := rfl
    _ ≤ (hmENorm Ω 1 (u - v)).toReal := hk_norm_le_hmENorm_toReal ⟨u - v, hsub⟩
    _ < ε := hnear

/-- **`HkHilb Ω 1` 的点可由 `H²` 的像逼近**（`hkToPrev` 的像稠密）。

先由 `hkSub Ω 1` 在 `HkHilb Ω 1` 中稠密取 `y = hkImgFun u hu`，再用
`hk_exists_imgFun_near` 把 `y` 逼近成 `hkImgFun v hv`（`v ∈ H²`），
而后者是 `hkToPrev Ω 1 (hkMkC Ω 2 ⟨v, hv⟩)` 的底部元素（`hkToPrev_mkC`）。 -/
theorem hk_exists_hkToPrev_near [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hC1 : IsC1Boundary Ω)
    (x : HkHilb Ω 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : HkSubmodule Ω 2, dist x (hkToPrev Ω 1 (hkMkC Ω 2 p)) < ε := by
  have hε2 : (0 : ℝ) < ε / 2 := by positivity
  -- ① `x` 的底部元素在 `hkSub Ω 1` 的闭包中
  have hx : (x : HmHilb Ω 1) ∈ closure ((hkSub Ω 1 : Submodule ℝ (HmHilb Ω 1)) : Set _) :=
    x.2
  obtain ⟨y, hy_sub, hy_dist⟩ := Metric.mem_closure_iff.mp hx (ε / 2) hε2
  -- ② `y = hkImgFun u hu`
  obtain ⟨u, hu_eq⟩ := hkSub_mem_iff.mp hy_sub
  -- ③ 用 ℓ² 形式的密度
  obtain ⟨v, hv2, hv_near⟩ :=
    hk_exists_imgFun_near hΩo hb hC1 (u := u.1) u.2 hε2
  have hv1 : MemHkOn 1 Ω v := MemHkOn_mono (by norm_num) hv2
  refine ⟨⟨v, hv2⟩, ?_⟩
  -- ④ `hkToPrev (hkMkC ⟨v,hv2⟩)` 的底部元素是 `hkImgFun v hv1`
  have hcoe : ((hkToPrev Ω 1 (hkMkC Ω 2 ⟨v, hv2⟩) : HkHilb Ω 1) : HmHilb Ω 1)
      = hkImgFun Ω 1 v hv1 := by
    rw [hkToPrev_mkC]
    exact hkMkC_coe ⟨v, hv1⟩
  -- ⑤ 三角不等式
  have hdist1 : dist ((x : HmHilb Ω 1)) (hkImgFun Ω 1 u.1 u.2)
      = dist x (hkMkC Ω 1 u) := by
    rw [Subtype.dist_eq]
    rfl
  have hmain : dist x (hkToPrev Ω 1 (hkMkC Ω 2 ⟨v, hv2⟩))
      ≤ dist x (hkMkC Ω 1 u) + dist (hkMkC Ω 1 u) (hkToPrev Ω 1 (hkMkC Ω 2 ⟨v, hv2⟩)) :=
    dist_triangle _ _ _
  have hsecond : dist (hkMkC Ω 1 u) (hkToPrev Ω 1 (hkMkC Ω 2 ⟨v, hv2⟩))
      = ‖hkImgFun Ω 1 u.1 u.2 - hkImgFun Ω 1 v hv1‖ := by
    rw [Subtype.dist_eq, dist_eq_norm, hcoe]
    rfl
  have hfirst : dist x (hkMkC Ω 1 u) < ε / 2 := by
    rw [← hdist1, hu_eq]
    exact hy_dist
  rw [hsecond] at hmain
  have hlast : ‖hkImgFun Ω 1 u.1 u.2 - hkImgFun Ω 1 v hv1‖ < ε / 2 := by
    have hEq : hkImgFun Ω 1 v (MemHkOn_mono (by norm_num) hv2) = hkImgFun Ω 1 v hv1 :=
      hkImgFun_irrel _ _
    rw [← hEq]
    exact hv_near
  linarith
/-- **`hkToPrev` 的像在 `HkHilb Ω 1` 中稠密**（三元组第二条腿的单射性所需）。

由 `hk_exists_hkToPrev_near`（每点可由 `H²` 的像任意逼近）与
`Metric.mem_closure_iff` 直接得。 -/
theorem hk_range_toPrev_dense [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hC1 : IsC1Boundary Ω) :
    Dense (Set.range (hkToPrev Ω 1)) := by
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_of_forall
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p, hp⟩ := hk_exists_hkToPrev_near hΩo hb hC1 x hε
  exact ⟨_, Set.mem_range_self _, hp⟩
end otherSpaces

end LeanProject.PDE
