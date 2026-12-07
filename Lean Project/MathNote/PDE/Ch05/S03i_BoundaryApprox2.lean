import MathNote.PDE.Ch05.S03d_BoundaryDensity

/-!
# 第 5 章 §3 `theorem:ch05-直到边界光滑的函数整体逼近定理` 结论 (2)：直到边界的一致逼近

对应 LaTeX：`section-03.tex` 第 1107–1117 行（定理陈述）与第 1582–1791 行（`Step 7`）。

笔记的定理有两个结论：
* (1) 对任意 `ε > 0` 存在 `v ∈ C_c^∞(ℝⁿ)` 使 `‖v - u‖_{W^{k,p}(U)} < ε`（`S03d_BoundaryDensity.lean`
  已证：`memWkpOn_exists_contDiffOn_approx`）；
* (2) 若还有 `u ∈ C(Ū)`，则**同一**逼近列可选取使 `sup_{x∈Ū}|v(x) - u(x)| → 0`。

笔记 `Step 7` 的论证是：把 `Step 5` 的磨光半径 `ε_i` 取得更小、使
`(λ_i+1)ε_i < ρ_δ`（`ρ_δ` 是 `u` 在 `Ū` 上一致连续的模），然后在每个边界片上把
`v_i(x) - u(x)` 写成 `∫η_{ε_i}(z)[u(x + λ_iε_i a_i - z) - u(x)]dz` 并逐点估计。

## 本文件的状态

| 内容 | 笔记位置 | 状态 |
|---|---|---|
| `continuous_trunc`：截断函数 `θu` 在全空间连续 | `Step 7` (ii) 被积函数的可积性前提 | ✅ |
| `abs_mollify_sub_const_le`：磨光的**一致**误差估计 | `Step 7` (ii)(iii) 的积分估计 | ✅ |
| `trace_localApprox_of_shift_locJet_uniform`：逐片构造**同时**给出 `L^p` 与 `L^∞` 误差 | `Step 7` (i)(ii) | ✅ |
| 主定理（结论 (1)(2) 的合取）：按 `Step 7` (iv)(v) 拼接 | `Step 7` (iv)(v) | ✅ `S03j_Uniform.lean` |

主定理 `memWkpOn_exists_contDiffOn_approx_uniform` 在 `S03j_Uniform.lean`：
它按 `Step 7` 取一致连续模（`exists_uniform_modulus`）、逐片给出球半径与 `θ ≡ 1` 的开集、
调本文件的 uniform 版、再按 `Step 7` (v) 拼 `|v(x) - u(x)| ≤ Σ_o ζ_o(x)δ' = δ'`。

**注意（`Step 7` 与 `Step 5` 的半径差异）**：`Step 5` 只要求 `x + c ∈ V₀`，`Step 7` (ii) 的
积分估计却要求整个磨光球 `B(x + c, ρ) ⊆ V₀`；而 `V₀ ⊆ U`，沿内法向平移 `c` 后 `U` 在
`x + c` 附近能容纳的球半径必然**小于** `‖c‖`（`x ∈ ∂U` 时 `dist(x + c, ∂U) ≤ ‖c‖`）。
故笔记里实际有**两个**半径：球半径 `ε_i` 与 `u` 的一致连续半径 `(λ_i+1)ε_i`。
`trace_localApprox_of_shift_locJet_uniform` 因此用 `ρ`（球）与 `ρ'`（一致连续，
`‖c‖ + ρ ≤ ρ'`）两个参数；主定理取 `ρ' = ‖c‖ + ρ`。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

/-! ## 1. 截断函数的连续性

笔记 `Step 2` 取 `F_α` 为 `D^αu` 的零延拓；Lean 侧 `u` 只在 `U` 上有正则性，
故先用 `θ ∈ C_c^∞(U)`、`θ ≡ 1` 于球内截断成 `w := θu`（支撑含于 `U`）。
`u ∈ C(Ū)` 时 `w` 在全空间连续，这是下面所有积分估计的前提。 -/

/-- **`θu` 在全空间连续**：`u` 在 `cl(Ū)` 上连续、`θ` 光滑且 `tsupport θ ⊆ U`
（`U` 开），则 `θu` 连续。

逐点验证：`y ∈ U` 时 `U` 是 `y` 的邻域且 `U ⊆ interior (closure U)`，用 `u` 在
`cl(Ū)` 上的连续性；`y ∉ U` 时 `y ∉ tsupport θ`（闭集），其邻域上 `θ ≡ 0`，故 `θu ≡ 0`。 -/
theorem continuous_trunc {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hcont : ContinuousOn u (closure U))
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθs : tsupport θ ⊆ U) :
    Continuous (fun y => θ y * u y) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ U
  · -- `y ∈ U`：`U` 是 `y` 的邻域，且 `U ⊆ interior (closure U)`
    have hcontU : ContinuousOn u (closure U) := hcont
    have hnhds : closure U ∈ 𝓝 y :=
      mem_of_superset (hUo.mem_nhds hy) (subset_closure)
    exact (hθ.continuous.continuousAt.mul
      (hcontU.continuousAt hnhds))
  · -- `y ∉ U`：`y ∉ tsupport θ`，邻域上 `θ ≡ 0`
    have hnot : y ∉ tsupport θ := fun h => hy (hθs h)
    have hzero : ∀ᶠ z in 𝓝 y, θ z = 0 := by
      have hopen : IsOpen (tsupport θ)ᶜ := isClosed_tsupport θ |>.isOpen_compl
      exact eventually_of_mem (hopen.mem_nhds hnot) (fun z hz =>
        image_eq_zero_of_notMem_tsupport (by simpa using hz))
    have heq : (fun z => θ z * u z) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
      filter_upwards [hzero] with z hz
      simp [hz]
    exact (continuous_const.continuousAt).congr heq.symm

/-! ## 2. 磨光的一致误差估计

笔记 `Step 7` (ii)：
`|v_i(x) - u(x)| ≤ ∫_{B(0,ε_i)} η_{ε_i}(z)|u(x + λ_iε_i a_i - z) - u(x)|dz ≤ (δ/2)∫η = δ/2`。

Lean 侧把它提成一条与具体构造无关的引理：**磨光值与任一常数 `y₀` 的差**被
`y₀` 附近的振幅控制。 -/

/-- **磨光的一致误差估计**：若 `f` 连续、`η_ε ≥ 0`、`∫η_ε = 1`、`supp η_ε ⊆ B(0,2ε)`
（`mollify` 的定义尺度），且 `|f(x - z) - y₀| ≤ δ` 对一切 `‖z‖ ≤ 2ε` 成立，则
`|f^ε(x) - y₀| ≤ δ`（LaTeX: `section-03.tex:1640–1670` 的积分估计）。 -/
theorem abs_mollify_sub_const_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin n)} {y₀ δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ 2 * ε → |f (x - z) - y₀| ≤ δ) :
    |mollify (n := n) ε hε f x - y₀| ≤ δ := by
  have hη : ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ molKernel (n := n) ε hε z :=
    molKernel_nonneg ε hε
  -- 换元：`f^ε(x) = ∫ z, η_ε(z) f(x - z)`
  have hconv : mollify (n := n) ε hε f x
      = ∫ z, molKernel (n := n) ε hε z * f (x - z) := by
    simp only [mollify]
    simpa using integral_sub_left_eq_self (fun t : EuclideanSpace ℝ (Fin n) =>
      molKernel (n := n) ε hε t * f (x - t)) volume x
  -- `∫ z, η_ε(z) * y₀ = y₀`
  have hy₀ : ∫ z, molKernel (n := n) ε hε z * y₀ = y₀ := by
    rw [integral_mul_const, integral_molKernel, one_mul]
  -- 被积函数的可积性（连续 + 紧支撑）
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) =>
      molKernel (n := n) ε hε z * (f (x - z) - y₀)) :=
    (continuous_molKernel ε hε).mul ((hf.comp (continuous_const.sub continuous_id)).sub
      continuous_const)
  have hsupp : HasCompactSupport (fun z : EuclideanSpace ℝ (Fin n) =>
      molKernel (n := n) ε hε z * (f (x - z) - y₀)) :=
    (hasCompactSupport_molKernel (n := n) ε hε).mul_right
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin n) =>
      molKernel (n := n) ε hε z * (f (x - z) - y₀)) :=
    hcont.integrable_of_hasCompactSupport hsupp
  have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) =>
      molKernel (n := n) ε hε z * f (x - z)) := by
    have hc : Continuous (fun z : EuclideanSpace ℝ (Fin n) =>
        molKernel (n := n) ε hε z * f (x - z)) :=
      (continuous_molKernel ε hε).mul (hf.comp (continuous_const.sub continuous_id))
    exact hc.integrable_of_hasCompactSupport
      ((hasCompactSupport_molKernel (n := n) ε hε).mul_right)
  -- 拆成 `∫ η_ε(z)(f(x-z) - y₀)`
  have hsplit : mollify (n := n) ε hε f x - y₀
      = ∫ z, molKernel (n := n) ε hε z * (f (x - z) - y₀) := by
    rw [hconv]
    conv_lhs => rw [← hy₀]
    rw [← integral_sub hint2 ((integrable_molKernel ε hε).mul_const y₀)]
    congr 1
    funext z
    ring
  -- 逐点放缩
  have hbound : ∀ z : EuclideanSpace ℝ (Fin n),
      molKernel (n := n) ε hε z * (f (x - z) - y₀)
        ≤ molKernel (n := n) ε hε z * δ := by
    intro z
    by_cases hz : ‖z‖ ≤ 2 * ε
    · exact mul_le_mul_of_nonneg_left (le_of_abs_le (h z hz)) (hη z)
    · have hz' : 2 * ε ≤ ‖z‖ := le_of_lt (lt_of_not_ge hz)
      rw [molKernel_eq_zero_of_le_dist ε hε hz', zero_mul, zero_mul]
  have hbound' : ∀ z : EuclideanSpace ℝ (Fin n),
      -(molKernel (n := n) ε hε z * δ) ≤ molKernel (n := n) ε hε z * (f (x - z) - y₀) := by
    intro z
    by_cases hz : ‖z‖ ≤ 2 * ε
    · have := neg_le_of_abs_le (h z hz)
      simpa [mul_neg] using mul_le_mul_of_nonneg_left this (hη z)
    · have hz' : 2 * ε ≤ ‖z‖ := le_of_lt (lt_of_not_ge hz)
      simp [molKernel_eq_zero_of_le_dist ε hε hz']
  have hIntδ : ∫ z, molKernel (n := n) ε hε z * δ = δ := by
    rw [integral_mul_const, integral_molKernel, one_mul]
  rw [hsplit, abs_le]
  constructor
  · calc -δ = ∫ z, -(molKernel (n := n) ε hε z * δ) := by
          rw [integral_neg, hIntδ]
      _ ≤ ∫ z, molKernel (n := n) ε hε z * (f (x - z) - y₀) :=
          integral_mono ((integrable_molKernel ε hε).mul_const δ).neg hint hbound'
  · calc (∫ z, molKernel (n := n) ε hε z * (f (x - z) - y₀))
        ≤ ∫ z, molKernel (n := n) ε hε z * δ :=
          integral_mono hint ((integrable_molKernel ε hε).mul_const δ) hbound
      _ = δ := hIntδ

/-! ## 3. 逐片局部磨光逼近（笔记 `Step 7` (i)(ii) 的载体）

与 `S03d_BoundaryDensity.lean` 的 `trace_localApprox_of_shift_locJet` 同一构造
（`θ ∈ C_c^∞(U)`、`θ ≡ 1` 于 `V`、`w := θu`、`v := (η_ε * w)(· + c)`），但：
* 磨光半径取 `ε := r' / 2`，其中 `r' ≤ ρ - ‖c‖`，即原文 `Step 7` 的
  `(λ_i+1)ε_i < ρ_δ`；
* 除 `L^p` 误差外，还给出**一致**误差 `|v x - u x| ≤ δ'`（`x ∈ E₀`）。
-/

theorem trace_localApprox_of_shift_locJet_uniform [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p k U u)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ U) (hθV : ∀ y ∈ V, θ y = 1)
    {E₀ : Set (EuclideanSpace ℝ (Fin n))} (hE₀meas : MeasurableSet E₀) (hE₀U : E₀ ⊆ U)
    (c : EuclideanSpace ℝ (Fin n)) (hE₀V : ∀ x ∈ E₀, x + c ∈ V)
    {E₁ : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℝ} (hρ : 0 < ρ) {ρ' : ℝ} (hρρ' : ‖c‖ + ρ ≤ ρ')
    (hballV : ∀ x ∈ E₁, ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ ρ → x + c - z ∈ V)
    (hcontu : ContinuousOn u (closure U))
    {δ' : ℝ} (hδ' : 0 < δ')
    (huc : ∀ x ∈ E₁, ∀ y ∈ V, ‖y - x‖ ≤ ρ' → |u y - u x| ≤ δ')
    {δ : ℝ} (hδ : 0 < δ)
    (hC : ∀ is : MultiIndex n, is.length ≤ k →
      eLpNorm (fun x => U.indicator ((extWkpJetOf hu).jet is) (x + c)
        - U.indicator ((extWkpJetOf hu).jet is) x) p volume < ENNReal.ofReal (δ / 4)) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) v ∧
      HasCompactSupport v ∧
      (∀ is : MultiIndex n, is.length ≤ k →
        eLpNorm (fun x => iterDeriv v is x - (extWkpJetOf hu).jet is x) p
          (volume.restrict E₀) < ENNReal.ofReal δ) ∧
      (∀ x ∈ E₁, |v x - u x| ≤ δ') := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  -- ── 记号：`J` 是笔记载体下 `u` 的射流
  set J : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := (extWkpJetOf hu).jet with hJdef
  have hJzero : ∀ (is : MultiIndex n), ¬ is.length ≤ k → J is = 0 := by
    intro is his
    simp only [hJdef]
    exact dite_eq_right his
  have hJmem : ∀ is : MultiIndex n, is.length ≤ k → MemLp (J is) p (volume.restrict U) :=
    fun is his => (extWkpJetOf hu).memLp is his
  have hJstep : ∀ (t : MultiIndex n) (i : Fin n), (i :: t).length ≤ k →
      extHasWeakDerivOn (J t) (J (i :: t)) U i :=
    fun t i hle => (extWkpJetOf hu).step t i hle
  have hJLI : ∀ t : MultiIndex n, LocallyIntegrableOn (J t) U := by
    intro t
    by_cases ht : t.length ≤ k
    · exact ext_locallyIntegrableOn_of_memLp (hJmem t ht) hp1
    · rw [hJzero t ht]
      exact locallyIntegrableOn_zero
  -- ── 截断 `w := θ u`：由多指标 Leibniz 属于全空间 `W^{k,p}`（原文 Step 2 的零延拓）
  set w : EuclideanSpace ℝ (Fin n) → ℝ := θ * u with hwdef
  have hwloc : extMemWkpOnLoc p k U w := by
    intro is his
    refine ⟨leib θ J is, ?_, ?_⟩
    · exact extHasWeakDerivMultiOn_leib hθ hθs hJLI hJstep (extWkpJetOf hu).nil is his
    · exact memLp_leib hUo.measurableSet hθ hθc hθs (fun t => by
        by_cases ht : t.length ≤ k
        · exact hJmem t ht
        · rw [hJzero t ht]
          exact MemLp.zero) is
  have hwc : HasCompactSupport w := by
    rw [hwdef]
    exact hθc.mul_right
  have hwsub : tsupport w ⊆ U := by
    rw [hwdef]
    exact (tsupport_mul_subset_left (f := θ) (g := u)).trans hθs
  have hw' : MemWkpOn p k Set.univ w :=
    extMemWkpOnLoc.memWkpOn_of_hasCompactSupport hUo hp1 hwloc hwc hwsub
  have hwLI : LocallyIntegrable w volume := by
    obtain ⟨g0, hg0, hmem0⟩ := hw' [] (Nat.zero_le k)
    have hmem0' : MemLp w p volume := by
      rw [show g0 = w from hg0] at hmem0
      simpa using hmem0
    exact hmem0'.locallyIntegrable hp1
  have hVU : V ⊆ U := by
    intro y hy
    refine hθs (subset_tsupport θ ?_)
    rw [Function.mem_support, hθV y hy]
    exact one_ne_zero
  have huv : u =ᵐ[volume.restrict V] w := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hVo.measurableSet]
    filter_upwards with y hy
    show u y = θ y * u y
    rw [hθV y hy, one_mul]
  -- ── 弱导数在 `V` 上的局部性：`cbJet hw' is` 与 `J is` 在 `V` 上 `a.e.` 相等
  have hHF : ∀ is : MultiIndex n, is.length ≤ k →
      (fun y => cbJet hw' is y - U.indicator (J is) y) =ᵐ[volume.restrict V] 0 := by
    intro is his
    have h1 : extHasWeakDerivMultiOn w is (cbJet hw' is) V :=
      (extHasWeakDerivMultiOn.of_hasWeakDerivMulti (cbJet_spec hw' his)).mono
        (Set.subset_univ V)
    have h2 : extHasWeakDerivMultiOn u is (J is) V :=
      extHasWeakDerivMultiOn.mono hVU ((extWkpJetOf hu).toMultiOn is his)
    obtain ⟨g₂, hg₂ae, hg₂⟩ :=
      extHasWeakDerivMultiOn.congrOn hVo huv (EventuallyEq.refl _ _) h2
    have h2V : MemLp (J is) p (volume.restrict V) :=
      (hJmem is his).mono_measure (Measure.restrict_mono hVU le_rfl)
    have hLI1 : LocallyIntegrableOn (cbJet hw' is) V :=
      ext_locallyIntegrableOn_of_memLp_restrict hp1
        ((cbJet_memLp hw' his).mono_measure (Measure.restrict_mono (Set.subset_univ V) le_rfl))
    have hLI2 : LocallyIntegrableOn g₂ V :=
      ext_locallyIntegrableOn_of_memLp_restrict hp1 (MemLp.ae_eq hg₂ae.symm h2V)
    have hae : cbJet hw' is =ᵐ[volume.restrict V] g₂ :=
      extHasWeakDerivMultiOn.ae_eq_restrict hVo h1 hg₂ hLI1 hLI2
    have hJU : J is =ᵐ[volume.restrict V] U.indicator (J is) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hVo.measurableSet]
      filter_upwards with y hy
      exact (Set.indicator_of_mem (hVU hy) _).symm
    rw [Filter.EventuallyEq]
    filter_upwards [hae, hg₂ae, hJU] with y h1' h2' h3'
    show cbJet hw' is y - U.indicator (J is) y = 0
    rw [h1', h2', h3', sub_self]
  -- ── 磨光误差（原文第一项）与 `H` 的 `L^p` 归属
  have hHmem : ∀ is : MultiIndex n, is.length ≤ k → MemLp (cbJet hw' is) p volume := by
    intro is his
    rw [← Measure.restrict_univ (μ := volume)]
    exact cbJet_memLp hw' his
  have hlim : ∀ is ∈ (listsUpTo (n := n) k), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      eLpNorm (fun y => lpToolsMollify (n := n) ε (cbJet hw' is) y - cbJet hw' is y) p volume
        < ENNReal.ofReal (δ / 4) := by
    intro is his
    have hlen : is.length ≤ k := mem_listsUpTo.mp his
    have h := mollify_tendsto_Lp' (n := n) hp1 hp (hHmem is hlen)
    rw [ENNReal.tendsto_nhds_zero] at h
    have hle := h (ENNReal.ofReal (δ / 8)) (ENNReal.ofReal_pos.mpr (by positivity))
    refine hle.mono (fun ε hε => ?_)
    refine lt_of_le_of_lt hε ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ is ∈ (listsUpTo (n := n) k),
      eLpNorm (fun y => lpToolsMollify (n := n) ε (cbJet hw' is) y - cbJet hw' is y) p volume
        < ENNReal.ofReal (δ / 4) :=
    (Finset.eventually_all (listsUpTo (n := n) k)).2 hlim
  rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hall
  obtain ⟨r, hr0, hr⟩ := hall
  -- 原文 `Step 7`：除 `L^p` 小性外，还要求 `(λ_i+1)ε_i < ρ_δ`。这里把磨光半径
  -- 再压到 `r' / 2`，其中 `r' ≤ ρ - ‖c‖`，于是 `2ε + ‖c‖ ≤ ρ`。
  set r' : ℝ := min r ρ with hr'def
  have hr'pos : 0 < r' := lt_min hr0 hρ
  have hr'le : r' ≤ r := min_le_left _ _
  have hr'c : r' ≤ ρ := min_le_right _ _
  have hr'2pos : 0 < r' / 2 := by linarith
  have hr'2 : r' / 2 < r := by linarith
  have hmem_ball : r' / 2 ∈ Metric.ball (0 : ℝ) r ∧ (0 : ℝ) < r' / 2 := by
    refine ⟨?_, hr'2pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr'2pos]
    exact hr'2
  have hgood : ∀ is ∈ (listsUpTo (n := n) k),
      eLpNorm (fun y => mollify (n := n) (r' / 2) hr'2pos (cbJet hw' is) y
        - cbJet hw' is y) p volume < ENNReal.ofReal (δ / 4) := by
    intro is his
    have h := hr hmem_ball is his
    rwa [lpToolsMollify_of_pos hr'2pos] at h
  -- ── 候选 `v`：`w` 的磨光再沿 `c` 平移
  refine ⟨fun x => mollify (n := n) (r' / 2) hr'2pos w (x + c), ?_, ?_, ?_, ?_⟩
  · exact (mollify_contDiff hwLI (r' / 2) hr'2pos).comp (contDiff_id.add contDiff_const)
  · exact hasCompactSupport_comp_add (mollify_hasCompactSupport hwc (r' / 2) hr'2pos) c
  · intro is his
    have hlen : is.length ≤ k := his
    have himem : is ∈ listsUpTo (n := n) k := mem_listsUpTo.mpr his
    have hH : HasWeakDerivMulti w is (cbJet hw' is) := cbJet_spec hw' hlen
    have hshift : iterDeriv (fun x => mollify (n := n) (r' / 2) hr'2pos w (x + c)) is
        = fun x => mollify (n := n) (r' / 2) hr'2pos (cbJet hw' is) (x + c) :=
      trace_iterDeriv_mollify_shift hH hr'2pos c
    rw [hshift]
    -- 在 `E₀` 上把 `J` 换成零延拓 `F = 𝟙_U · J`
    have hFEq : (fun x => J is x)
        =ᵐ[volume.restrict E₀] (fun x => U.indicator (J is) x) := by
      filter_upwards [ae_restrict_mem hE₀meas] with x hx
      exact (Set.indicator_of_mem (hE₀U hx) _).symm
    have hEqq : eLpNorm (fun x => mollify (n := n) (r' / 2) hr'2pos (cbJet hw' is)
            (x + c) - J is x) p (volume.restrict E₀)
        = eLpNorm (fun x => mollify (n := n) (r' / 2) hr'2pos (cbJet hw' is)
            (x + c) - U.indicator (J is) x) p (volume.restrict E₀) := by
      apply eLpNorm_congr_ae
      filter_upwards [hFEq] with x hx
      rw [hx]
    rw [hEqq]
    -- 三项分解
    have hdecomp : (fun x => mollify (n := n) (r' / 2) hr'2pos (cbJet hw' is) (x + c)
          - U.indicator (J is) x)
        = fun x => (mollify (n := n) (r' / 2) hr'2pos (cbJet hw' is) (x + c)
              - cbJet hw' is (x + c))
            + ((cbJet hw' is (x + c) - U.indicator (J is) (x + c))
              + (U.indicator (J is) (x + c) - U.indicator (J is) x)) := by
      funext x
      ring
    rw [hdecomp]
    -- 第二项 `a.e.` 为零（弱导数的局部性）
    have hBzero : eLpNorm (fun x => cbJet hw' is (x + c)
        - U.indicator (J is) (x + c)) p (volume.restrict E₀) = 0 := by
      have hnull : volume (V ∩ {y : EuclideanSpace ℝ (Fin n) |
          cbJet hw' is y - U.indicator (J is) y ≠ 0}) = 0 := by
        have h1 : (volume.restrict V) {y : EuclideanSpace ℝ (Fin n) |
            cbJet hw' is y - U.indicator (J is) y ≠ 0} = 0 := by
          have := hHF is hlen
          rwa [Filter.EventuallyEq, ae_iff] at this
        rw [Set.inter_comm, ← Measure.restrict_apply₀' hVo.nullMeasurableSet]
        exact h1
      have hpre : volume ((fun x : EuclideanSpace ℝ (Fin n) => x + c) ⁻¹'
          (V ∩ {y : EuclideanSpace ℝ (Fin n) |
            cbJet hw' is y - U.indicator (J is) y ≠ 0})) = 0 := by
        have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) => x + c)
            volume volume := measurePreserving_add_right volume c
        exact hmp.quasiMeasurePreserving.preimage_null hnull
      have hsub : {x : EuclideanSpace ℝ (Fin n) | x ∈ E₀ ∧
          cbJet hw' is (x + c) - U.indicator (J is) (x + c) ≠ 0}
          ⊆ (fun x : EuclideanSpace ℝ (Fin n) => x + c) ⁻¹'
            (V ∩ {y : EuclideanSpace ℝ (Fin n) |
              cbJet hw' is y - U.indicator (J is) y ≠ 0}) := by
        rintro x ⟨hxE, hxne⟩
        exact ⟨hE₀V x hxE, hxne⟩
      have hzero : volume {x : EuclideanSpace ℝ (Fin n) | x ∈ E₀ ∧
          cbJet hw' is (x + c) - U.indicator (J is) (x + c) ≠ 0} = 0 :=
        measure_mono_null hsub hpre
      rw [eLpNorm_eq_zero_iff hp0]
      rw [Filter.EventuallyEq, ae_restrict_iff' hE₀meas]
      rw [ae_iff]
      convert hzero using 2
      ext x
      by_cases hx : x ∈ E₀ <;> simp [hx, sub_eq_zero]
    -- 第三项：原文的 `ω_α(λε)`
    have hCis : eLpNorm (fun x => U.indicator (J is) (x + c)
        - U.indicator (J is) x) p (volume.restrict E₀)
        < ENNReal.ofReal (δ / 4) :=
      lt_of_le_of_lt (eLpNorm_mono_measure _ Measure.restrict_le_self) (hC is hlen)
    -- 第一项：磨光误差
    have hA : eLpNorm (fun x => mollify (n := n) (r' / 2) hr'2pos (cbJet hw' is) (x + c)
        - cbJet hw' is (x + c)) p (volume.restrict E₀) < ENNReal.ofReal (δ / 4) :=
      lt_of_le_of_lt (trace_eLpNorm_mollify_shift_le hp1 hr'2pos (hHmem is hlen) c)
        (hgood is himem)
    -- 组装（原文 Step 3 的三项三角不等式）
    have harith : ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) = ENNReal.ofReal (δ / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    calc eLpNorm (fun x => (mollify (n := n) (r' / 2) hr'2pos (cbJet hw' is) (x + c)
            - cbJet hw' is (x + c))
          + ((cbJet hw' is (x + c) - U.indicator (J is) (x + c))
            + (U.indicator (J is) (x + c) - U.indicator (J is) x))) p
          (volume.restrict E₀)
        ≤ eLpNorm (fun x => mollify (n := n) (r' / 2) hr'2pos (cbJet hw' is) (x + c)
              - cbJet hw' is (x + c)) p (volume.restrict E₀)
            + eLpNorm (fun x => (cbJet hw' is (x + c) - U.indicator (J is) (x + c))
              + (U.indicator (J is) (x + c) - U.indicator (J is) x)) p
              (volume.restrict E₀) := eLpNorm_add_le hp1
      _ ≤ eLpNorm (fun x => mollify (n := n) (r' / 2) hr'2pos (cbJet hw' is) (x + c)
              - cbJet hw' is (x + c)) p (volume.restrict E₀)
            + (eLpNorm (fun x => cbJet hw' is (x + c)
                - U.indicator (J is) (x + c)) p (volume.restrict E₀)
              + eLpNorm (fun x => U.indicator (J is) (x + c)
                - U.indicator (J is) x) p (volume.restrict E₀)) := by
          gcongr
          exact eLpNorm_add_le hp1
      _ ≤ ENNReal.ofReal (δ / 4) + (0 + ENNReal.ofReal (δ / 4)) := by
          refine add_le_add hA.le (add_le_add hBzero.le hCis.le)
      _ = ENNReal.ofReal (δ / 2) := by rw [zero_add, harith]
      _ < ENNReal.ofReal δ := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          linarith

  · -- ══ 笔记 `Step 7` (ii)(iii)：同一磨光值的一致误差 ══
    intro x hx
    have hwx : Continuous w := continuous_trunc hUo hcontu hθ hθs
    refine abs_mollify_sub_const_le (n := n) hwx hr'2pos hδ'.le ?_
    intro z hz
    have hzρ : ‖z‖ ≤ ρ := by
      have h2 : 2 * (r' / 2) ≤ ρ := by linarith
      linarith
    have hmemV : x + c - z ∈ V := hballV x hx z hzρ
    have hθone : θ (x + c - z) = 1 := hθV _ hmemV
    have hwu : w (x + c - z) = u (x + c - z) := by
      simp only [hwdef, Pi.mul_apply, hθone, one_mul]
    have hnear : ‖(x + c - z) - x‖ ≤ ρ' := by
      have h1 : x + c - z - x = c - z := by abel
      rw [h1]
      calc ‖c - z‖ ≤ ‖c‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ ‖c‖ + 2 * (r' / 2) := by linarith
        _ ≤ ‖c‖ + ρ := by linarith
        _ ≤ ρ' := hρρ'
    rw [hwu]
    exact huc x hx _ hmemV hnear

end LeanProject.PDE
