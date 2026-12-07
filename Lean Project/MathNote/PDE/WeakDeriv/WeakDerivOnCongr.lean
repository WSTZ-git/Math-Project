import MathNote.PDE.WeakDeriv.LipschitzOnRep

/-!
# 局部弱导数：只在 `Ω` 上 a.e. 相等的同余，与局部层的 `(⟸)` 方向

## 本文件要证的东西

`WeakDerivOn.lean` 的 `extHasWeakDerivOn.congr` 要求 `u`、`g` 在**全空间**上 a.e. 相等。
但局部弱导数 `extHasWeakDerivOn u g Ω i` 的试验函数只取支撑落在开集 `Ω` 内的
`C_c^∞` 函数，因此它只依赖 `u`、`g` 在 `Ω` 上的 a.e. 类。本文件补上这一条同余定理
（`extHasWeakDerivOn.congrOn`），它是局部层（而不是 `MemWkpOn` 全空间层）的对应物：
笔记 `\label{theorem:ch05-W1infty刻画}`、`\label{corollary:ch05-Wkinfty代表元}`
里用的是开集上的弱导数，**局部层 `extMemWkpOnLoc` 才是笔记 $W^{k,\infty}_{loc}$ 的对应物**。

由此得到：

* `extHasWeakDerivMultiOn.congrOn`：多指标局部弱导数沿 `Ω` 上的 a.e. 相等传递
  （注意 `[]` 情形要求函数的**精确**相等，故结论中弱导数族要换成 a.e. 相等的另一个代表元）；
* `extMemWkpOnLoc.congrOn`：`extMemWkpOnLoc p k Ω` 只依赖 `u` 在 `Ω` 上的 a.e. 类；
* `extMemWkpOnLoc_one_of_lipschitzOn`：**局部层的 `(⟸)` 方向**——
  若 `u =ᵐ v` 于有界开集 `U`、`v` 在 `closure U` 上 Lipschitz，则
  `u ∈ W^{1,∞}_{loc}(U)`（局部层）。这对应笔记
  `\label{theorem:ch05-W1infty刻画}` 的 `(⟸)` 方向。
* `extMemWkpOnLoc_one_of_locallyLipschitzOn`：把 Lipschitz 换成局部 Lipschitz 的同一结论。

**交叉引用**：`WeakDeriv/LocalUniqueness.lean:106` 已有同一结论的
`extHasWeakDerivOn.congr_restrict`（及它所依赖的局部变分法基本引理
`ext_ae_eq_zero_of_forall_integral_mul_eq_zero`）。本文件不依赖该文件，
以便 `Chapter5.lean` 的 import 图自足，并补齐多指标同余
（`extHasWeakDerivMultiOn.congrOn`）、`extMemWkpOnLoc.congrOn`
与局部层的 `(⟸)` 方向（后者是本轮真正缺失的部分）。

## 为什么 `⟸` 需要 `closure U` 上的 Lipschitz 性（而不是只在 `U` 内局部 Lipschitz）

`extMemWkpOnLoc ⊤ 1 U u` 要求 `u ∈ L^∞(U)`。只在 `U` 内局部 Lipschitz 允许在
`∂U` 附近爆破（例：`U = (0,1)`，`v(x) = 1/x`），此时 `MemLp v ⊤ (volume.restrict U)`
为假。`Extension.lean` 已记录同一现象（`memWkpOn_of_ck_lipschitz` 的 `(⟹)` 方向为假）。
因此这里假设 `v` 在 `closure U` 上 Lipschitz 或局部 Lipschitz，这是笔记
`C^{0,1}(\overline U)` 的精确形式。

## 证明要点（同余）

设 `tsupport φ ⊆ Ω`。在 `Ω` 外 `∂ᵢφ = 0`（因 `tsupport (∂ᵢφ) ⊆ tsupport φ ⊆ Ω`，
见 `tsupport_fderiv_apply_subset`），在 `Ω` 内 `u₁ = u₂`、`g₁ = g₂` a.e.。
故两个被积函数在全空间上 a.e. 相等，用 `integral_congr_ae` 搬过去即可；
**不需要任何可积性假设**（Bochner 积分对 a.e. 相等的函数总相等）。

-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 只在开集上 a.e. 相等的同余 -/

/-- **局部弱导数只依赖开集上的 a.e. 类**：若 `u₁ =ᵐ u₂`、`g₁ =ᵐ g₂` 于开集 `Ω`
（都按 `volume.restrict Ω`），则 `extHasWeakDerivOn u₁ g₁ Ω i` 等价于
`extHasWeakDerivOn u₂ g₂ Ω i`。

证明：对 `tsupport φ ⊆ Ω` 的试验函数，`∂ᵢφ` 在 `Ω` 外为 `0`
（`tsupport (∂ᵢφ) ⊆ tsupport φ`），故 `u₁·∂ᵢφ` 与 `u₂·∂ᵢφ` 在全空间 a.e. 相等；
`g₁·φ` 与 `g₂·φ` 同理（`φ` 在 `Ω` 外为 `0`）。再用 `integral_congr_ae`。 -/
theorem extHasWeakDerivOn.congrOn {u₁ g₁ u₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {i : Fin n} (hΩo : IsOpen Ω)
    (hu : u₁ =ᵐ[volume.restrict Ω] u₂) (hg : g₁ =ᵐ[volume.restrict Ω] g₂)
    (h : extHasWeakDerivOn u₁ g₁ Ω i) : extHasWeakDerivOn u₂ g₂ Ω i := by
  intro φ hφ hc hsub
  -- (a) `Ω` 外 `∂ᵢφ = 0`
  have hD : ∀ x ∉ Ω, (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ Function.support
        (fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) := hne
    exact hx (hsub ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1))
      (subset_tsupport _ hmem)))
  -- (b) `u` 侧被积函数 a.e. 相等
  have hu_ae : (fun x => u₂ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      =ᵐ[volume] fun x => u₁ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    have h1 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ Ω → u₁ x = u₂ x :=
      (ae_restrict_iff' hΩo.measurableSet).mp hu
    filter_upwards [h1] with x hx
    by_cases hxΩ : x ∈ Ω
    · rw [hx hxΩ]
    · rw [hD x hxΩ, mul_zero, mul_zero]
  -- (c) `g` 侧被积函数 a.e. 相等
  have hg_ae : (fun x => g₂ x * φ x) =ᵐ[volume] fun x => g₁ x * φ x := by
    have h1 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ Ω → g₁ x = g₂ x :=
      (ae_restrict_iff' hΩo.measurableSet).mp hg
    filter_upwards [h1] with x hx
    by_cases hxΩ : x ∈ Ω
    · rw [hx hxΩ]
    · have hφ0 : φ x = 0 := by
        by_contra hne
        exact hxΩ (hsub (subset_tsupport φ hne))
      rw [hφ0, mul_zero, mul_zero]
  rw [integral_congr_ae hu_ae, integral_congr_ae hg_ae]
  exact h φ hφ hc hsub

/-- **多指标局部弱导数沿开集上的 a.e. 相等传递**。

注意 `extHasWeakDerivMultiOn u [] g Ω` 就是**精确**的 `g = u`，故结论中弱导数族会换成
与给定 `g₂` 在 `Ω` 上 a.e. 相等的另一个函数 `g₂'`。 -/
theorem extHasWeakDerivMultiOn.congrOn {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    (hu : u₁ =ᵐ[volume.restrict Ω] u₂) :
    ∀ {is : MultiIndex n} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ},
      g₁ =ᵐ[volume.restrict Ω] g₂ →
      extHasWeakDerivMultiOn u₁ is g₁ Ω →
      ∃ g₂' : EuclideanSpace ℝ (Fin n) → ℝ,
        g₂' =ᵐ[volume.restrict Ω] g₂ ∧ extHasWeakDerivMultiOn u₂ is g₂' Ω
  | [], g₁, g₂, hg, h => ⟨u₂, (h.symm ▸ hu.symm).trans hg, rfl⟩
  | i :: is, g₁, g₂, hg, h => by
      obtain ⟨h', hh', hhg'⟩ := h
      obtain ⟨h₂, hh₂ae, hh₂⟩ :=
        extHasWeakDerivMultiOn.congrOn hΩo hu (EventuallyEq.rfl : h' =ᵐ[volume.restrict Ω] h') hh'
      exact ⟨g₂, EventuallyEq.rfl,
        ⟨h₂, hh₂, extHasWeakDerivOn.congrOn hΩo hh₂ae.symm hg hhg'⟩⟩

/-- **局部 `W^{k,p}` 只依赖开集上的 a.e. 类**。 -/
theorem extMemWkpOnLoc.congrOn {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hu : u₁ =ᵐ[volume.restrict Ω] u₂)
    (h : extMemWkpOnLoc p k Ω u₁) : extMemWkpOnLoc p k Ω u₂ := by
  intro is his
  obtain ⟨g, hg, hglp⟩ := h is his
  obtain ⟨g', hg'ae, hg'⟩ :=
    extHasWeakDerivMultiOn.congrOn hΩo hu (EventuallyEq.rfl : g =ᵐ[volume.restrict Ω] g) hg
  exact ⟨g', hg', MemLp.ae_eq hg'ae.symm hglp⟩

/-! ## 2. 局部层的 `(⟸)` 方向 -/

/-- `LipschitzWith` 蕴含本库的 `LocallyLip`（逐点 `ε`-`C` 形式）。 -/
theorem lipOn_locallyLip_of_lipschitzWith {f : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0}
    (h : LipschitzWith K f) : LocallyLip f := by
  intro x
  refine ⟨1, one_pos, (K : ℝ), K.2, fun y _ z _ => ?_⟩
  rw [← Real.dist_eq]
  exact h.dist_le_mul y z

set_option maxHeartbeats 1000000 in
/-- **局部层的 `(⟸)` 方向（`LipschitzOnWith` 版）**：设 `U` 是开的有界集，
`v` 在 `closure U` 上 `K`-Lipschitz，`u =ᵐ v` 于 `U`。则 `u ∈ W^{1,∞}_{loc}(U)`
（局部层 `extMemWkpOnLoc`），且各坐标弱导数取 `(fderiv v) eᵢ`。

对应笔记 `\label{theorem:ch05-W1infty刻画}` 的 `(⟸)` 方向与
`\label{corollary:ch05-Lipschitz-W1infty}` 的 `Lipschitz ⟹ W^{1,∞}` 方向。

证明：把 `v|_closure U` 用 `LipschitzOnWith.extend_real` 延拓为全空间 `K`-Lipschitz 的
`V`（在 `U` 上与 `v` 一致）；`hasWeakDeriv_fderiv_of_lipschitzOn` 给出 `V` 的
（全空间）弱导数 `(fderiv V) eᵢ`；用 `extHasWeakDerivOn.congrOn` 把 `V` 换成 `u`
（两者只在 `U` 上 a.e. 相等——这正是需要局部同余的地方）；`L^∞` 界由
`‖(fderiv V) eᵢ‖ ≤ ‖fderiv V‖ ≤ K` 得到。 -/
theorem extMemWkpOnLoc_one_of_lipschitzOn {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) {v u : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : ℝ≥0} (hlip : LipschitzOnWith K v (closure U)) (hae : u =ᵐ[volume.restrict U] v) :
    extMemWkpOnLoc ⊤ 1 U u := by
  classical
  -- (1) 延拓成全空间 Lipschitz 函数
  obtain ⟨V, hVLip, hVeq⟩ := hlip.extend_real
  have hVU : u =ᵐ[volume.restrict U] V := by
    have h2 : V =ᵐ[volume.restrict U] v :=
      ((hVeq.mono (subset_closure : U ⊆ closure U)).aeEq_restrict hUo.measurableSet).symm
    exact hae.trans h2.symm
  -- (2) `V` 在 `U` 上有界，故 `MemLp`
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hUb
  have hbound : ∀ x ∈ U, ‖V x‖ ≤ ‖V 0‖ + (K : ℝ) * R := by
    intro x hx
    have h1 : dist (V x) (V 0) ≤ (K : ℝ) * dist x 0 := hVLip.dist_le_mul x 0
    have h2 : dist x 0 ≤ R := by
      simpa using hR hx
    have h3 : ‖V x‖ ≤ ‖V 0‖ + ‖V x - V 0‖ := by
      have := norm_add_le (V 0) (V x - V 0)
      rwa [add_sub_cancel] at this
    have h4 : ‖V x - V 0‖ = dist (V x) (V 0) := by
      rw [Real.dist_eq, Real.norm_eq_abs]
    have h5 : dist x 0 = ‖x‖ := dist_zero_right x
    nlinarith [h1, h4, h5, K.2]
  have hfin : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hUb.measure_lt_top⟩
  have hVLp : MemLp V ⊤ (volume.restrict U) := by
    refine MemLp.of_bound hVLip.continuous.aestronglyMeasurable (‖V 0‖ + (K : ℝ) * R) ?_
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
    exact hbound x hx
  have huLp : MemLp u ⊤ (volume.restrict U) := MemLp.ae_eq hVU.symm hVLp
  -- (3) 逐坐标弱导数
  refine extMemWkpOnLoc_one huLp fun i => ?_
  refine ⟨fun x => (fderiv ℝ V x) (EuclideanSpace.single i 1), ?_, ?_⟩
  · -- 局部弱导数：先对 `V`（全局层），再沿 `U` 上的 a.e. 相等换到 `u`
    refine extHasWeakDerivOn.congrOn hUo hVU.symm (EventuallyEq.rfl) ?_
    exact extHasWeakDerivOn.of_hasWeakDeriv
      (hasWeakDeriv_fderiv_of_lipschitzOn (lipOn_locallyLip_of_lipschitzWith hVLip) i)
  · -- `L^∞` 界
    refine MemLp.of_bound
      (measurable_fderiv_apply_const ℝ V (EuclideanSpace.single i 1)).aestronglyMeasurable
      (K : ℝ) ?_
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x _
    calc ‖(fderiv ℝ V x) (EuclideanSpace.single i 1)‖
        ≤ ‖fderiv ℝ V x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ V x‖ := by rw [PiLp.norm_single, norm_one, mul_one]
      _ ≤ (K : ℝ) := norm_fderiv_le_of_lipschitz ℝ hVLip

/-- **局部层的 `(⟸)` 方向（`LocallyLipschitzOn` 版）**：设 `U` 是开的有界集，
`v` 在 `closure U` 上局部 Lipschitz，`u =ᵐ v` 于 `U`。则 `u ∈ W^{1,∞}_{loc}(U)`。

对应笔记 `\label{theorem:ch05-W1infty刻画}` 的 `(⟸)` 方向。 -/
theorem extMemWkpOnLoc_one_of_locallyLipschitzOn {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) {v u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlip : LocallyLipschitzOn (closure U) v) (hae : u =ᵐ[volume.restrict U] v) :
    extMemWkpOnLoc ⊤ 1 U u := by
  obtain ⟨K, hK⟩ := hlip.exists_lipschitzOnWith_of_compact hUb.isCompact_closure
  exact extMemWkpOnLoc_one_of_lipschitzOn hUo hUb hK hae

end LeanProject.PDE
