import MathNote.PDE.Ch05.S00_Carrier
import MathNote.PDE.Ch05.S02i_ProductLeibniz
import MathNote.PDE.Ch05.S05b_Density
import MathNote.PDE.Ch05.S05c_Assembly
import MathNote.PDE.Approximation.PartitionOfUnityFinite
import MathNote.PDE.Trace.TraceBase
import MathNote.PDE.WeakDeriv.WeakDerivOnCongr
import MathNote.PDE.WeakDeriv.Ch05DensePoleSeries

/-!
# 第 5 章 §3 `theorem:ch05-直到边界光滑的函数整体逼近定理`：Step 4–6

对应 LaTeX：`contents/Chapter-05/section-03.tex`，`theorem:ch05-直到边界光滑的函数整体逼近定理`（第 1107–1791 行）。

本文件完成原文证明的 **Step 1、4–6**（内法向平移、有限覆盖与单位分解、逐片局部磨光、
拼接与范数估计），把 `trace_localApprox_of_shift`（Step 2–3，`S05b_Density.lean`）与
`cbJet`、`exists_translation_small`（`S05c_Assembly.lean`）拼成整条稠密性定理
`memWkpOn_exists_contDiffOn_approx`。

## 与原文的对应

| 原文 | 行号 | 内容 | 本文件 |
|---|---|---|---|
| Step 1 | 1120–1218 | 拉平坐标、内法向、平移球包含 | `traceIsC1Boundary.exists_inward_shift` |
| Step 2–3 | 1220–1396 | 平移–磨光、局部 `W^{k,p}` 收敛 | `S05b_Density.trace_localApprox_of_shift`（上一轮） |
| Step 4 | 1384–1429 | 有限覆盖 `{O_i}` 与光滑单位分解 `{ζ_i}` | `exists_smoothPartitionOfUnity_finite'` |
| Step 5 | 1431–1481 | 逐片构造 `v_i` 与局部误差 `< δ` | `trace_localApprox_of_shift_locJet` |
| Step 6 | 1483–1571 | 拼接 `v = Σ ζ_i v_i`，Leibniz 估计 `≤ Cδ` | `memWkpOn_exists_contDiffOn_approx` |

## 载体

陈述用笔记载体 `extMemWkpOnLoc p k U`（FIDELITY 二·五）。原文的零延拓 `F_α` 在 Lean 中
没有对应物（`u` 只在 `U` 上有 `L^p` 控制），因此逐片逼近改为：取 `θ_i ∈ C_c^∞(U)` 在
`E_i + c_i` 附近 `≡ 1`，对 `θ_i u` 作磨光；局部估计里 `D^α(θ_i u)` 与 `D^α u` 在
`{θ_i = 1} - c_i` 上 `a.e.` 相等，剩下的平移误差就是原文 Step 3 的 `ω_α(λ_iε_i)`。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

/-! ## 0. 两个坐标小引理 -/

/-- 标准基向量的范数为 `1`。 -/
theorem euclid_norm_single_one {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp

/-- 沿标准基向量平移后的末位坐标。 -/
theorem euclid_add_smul_single_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (i : Fin n) :
    ((u + t • EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) i) = u i + t := by
  simp

/-- 平移保持紧支撑。 -/
theorem hasCompactSupport_comp_add {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasCompactSupport g) (c : EuclideanSpace ℝ (Fin n)) :
    HasCompactSupport (fun x => g (x + c)) := by
  have h := tsupport_comp_add_right (n := n) c (φ := g)
  rw [HasCompactSupport, h]
  exact hg.isCompact.image (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin n) => z - c)

/-! ## 1. Step 1 的几何内容：内法向平移把边界片推进 `U` 内部

原文第 1122–1226 行在拉平坐标（正交变换 `T`、`∂U` 是 `C¹` 函数 `γ` 的图形）下证明：
沿内法向 `a = Qᵀe_n` 平移、再磨光，磨光球仍留在 `U` 内。这里只取出其中真正被
Step 5 用到的几何事实：**沿 `a` 的足够短的平移把 `closure U` 的边界片送进 `U`**。

原文用 Lipschitz 常数 `L` 与 `λ = L+2` 是为了让**整个磨光球** `B(x+λεa, ε)` 留在 `U` 内
（磨光定义在全空间上、直接卷积 `u` 的零延拓）；Lean 这一侧改为先乘截断
`θ ∈ C_c^∞(U)` 再磨光，磨光球不必留在 `U` 内，故只需 `x + c ∈ U`，`L` 与 `λ` 不再出现。 -/
theorem traceIsC1Boundary.exists_inward_shift {U : Set (EuclideanSpace ℝ (Fin n))}
    (hC1 : traceIsC1Boundary U) {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ frontier U) :
    ∃ (a : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧ ‖a‖ = 1 ∧
      ∀ x ∈ closure U, ‖x - x0‖ ≤ r / 2 → ∀ t : ℝ, 0 < t → t ≤ r / 4 → x + t • a ∈ U := by
  classical
  obtain ⟨i, e, r, f, hr, hf, hinv, himg, _⟩ := hC1 x0 hx0
  obtain ⟨a, hanorm, hea⟩ :
      ∃ a : EuclideanSpace ℝ (Fin n), ‖a‖ = 1 ∧ e a = EuclideanSpace.single i (1 : ℝ) :=
    ⟨e.symm (EuclideanSpace.single i (1 : ℝ)),
      by rw [LinearIsometryEquiv.norm_map]; exact euclid_norm_single_one i,
      e.apply_symm_apply _⟩
  refine ⟨a, r, hr, hanorm, ?_⟩
  intro x hxU hxr t ht0 htr
  -- ### 平移后的拉平坐标
  have hshift : ∀ z : EuclideanSpace ℝ (Fin n),
      e (z + t • a) = e z + t • EuclideanSpace.single i (1 : ℝ) := by
    intro z
    rw [map_add, map_smul, hea]
  -- ### 闭集论证：`closure U` 的边界片上 `f ∘ e ≤ (·) i`
  have hgc : Continuous (fun z : EuclideanSpace ℝ (Fin n) => f (e z)) :=
    hf.continuous.comp e.continuous
  have hhc : Continuous (fun z : EuclideanSpace ℝ (Fin n) => (e z) i) := by fun_prop
  have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin n) | f (e z) ≤ (e z) i} :=
    isClosed_le hgc hhc
  have hchart : ∀ z, z ∈ Metric.ball x0 r → (z ∈ U ↔ f (e z) < (e z) i) := by
    intro z hz
    have hz' : e z ∈ Metric.ball (e x0) r := by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      exact hz
    constructor
    · intro hzU
      have hmem : e z ∈ e '' (U ∩ Metric.ball x0 r) := ⟨z, ⟨hzU, hz⟩, rfl⟩
      rw [himg] at hmem
      exact hmem.1
    · intro hlt
      have hmem : e z ∈ e '' (U ∩ Metric.ball x0 r) := by
        rw [himg]
        exact ⟨hlt, hz'⟩
      obtain ⟨w, hw, hwe⟩ := hmem
      have hzw : z = w := (e.injective hwe).symm
      rw [hzw]
      exact hw.1
  have hxball : x ∈ Metric.ball x0 r := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have hxcl : x ∈ closure (U ∩ Metric.ball x0 r) := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hgap : 0 < r - ‖x - x0‖ := by linarith
    set m : ℝ := min δ (r - ‖x - x0‖) with hm
    have hmpos : 0 < m := lt_min hδ hgap
    obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hxU (m / 2) (by linarith)
    have hyd' : ‖y - x‖ < m / 2 := by
      rw [← dist_eq_norm, dist_comm]
      exact hyd
    refine ⟨y, ⟨hyU, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have h3 : m ≤ r - ‖x - x0‖ := min_le_right _ _
      calc ‖y - x0‖ ≤ ‖y - x‖ + ‖x - x0‖ := by
            rw [show y - x0 = (y - x) + (x - x0) from by abel]
            exact norm_add_le _ _
        _ < m / 2 + ‖x - x0‖ := by linarith
        _ ≤ (r - ‖x - x0‖) / 2 + ‖x - x0‖ := by linarith
        _ < r := by linarith
    · have h4 : m ≤ δ := min_le_left _ _
      show dist x y < δ
      rw [dist_eq_norm, norm_sub_rev]
      linarith
  have hsub : U ∩ Metric.ball x0 r ⊆ {z : EuclideanSpace ℝ (Fin n) | f (e z) ≤ (e z) i} := by
    intro z hz
    exact le_of_lt ((hchart z hz.2).mp hz.1)
  have hle : f (e x) ≤ (e x) i := closure_minimal hsub hclosed hxcl
  -- ### 平移点仍在 `ball x0 r` 内
  have hxball' : x + t • a ∈ Metric.ball x0 r := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖x + t • a - x0‖ ≤ ‖x - x0‖ + ‖t • a‖ := by
          rw [show x + t • a - x0 = (x - x0) + t • a from by abel]
          exact norm_add_le _ _
      _ = ‖x - x0‖ + t := by
          rw [norm_smul, Real.norm_of_nonneg ht0.le, hanorm, mul_one]
      _ < r := by linarith
  -- ### 图表判定
  refine (hchart (x + t • a) hxball').mpr ?_
  have h1 : f (e (x + t • a)) = f (e x) := by
    rw [hshift]
    exact hinv (e x) t
  have h2 : (e (x + t • a)) i = (e x) i + t := by
    rw [hshift]
    exact euclid_add_smul_single_apply (e x) t i
  rw [h1, h2]
  linarith

/-! ## 2. Step 4 的有限覆盖版本：光滑单位分解（任意有限指标集）

原文第 1422–1429 行用 `lemma:ch05-光滑单位分解-p7R3`（`section-03.tex` 第 346–353 行）；本库已证 `Fin (N+1)` 指标集的版本
`exists_smoothPartitionOfUnity_finite`。Step 4 的覆盖来自「边界点 + 半径」的 Finset，
指标集是 `Option ↥t` 而不是 `Fin (N+1)`，故先重标号。 -/
theorem exists_smoothPartitionOfUnity_finite' {ι : Type*} [Fintype ι] [Nonempty ι]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (O : ι → Set (EuclideanSpace ℝ (Fin n))) (hOo : ∀ i, IsOpen (O i))
    (hcov : K ⊆ ⋃ i, O i) :
    ∃ ζ : ι → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (ζ i)) ∧
      (∀ i, HasCompactSupport (ζ i)) ∧
      (∀ i, tsupport (ζ i) ⊆ O i) ∧
      (∀ i x, 0 ≤ ζ i x) ∧ (∀ i x, ζ i x ≤ 1) ∧
      (∀ x ∈ K, ∑ i, ζ i x = 1) := by
  classical
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  set N : ℕ := Fintype.card ι - 1 with hN
  have hN1 : N + 1 = Fintype.card ι := Nat.sub_add_cancel hcard
  let e : ι ≃ Fin (N + 1) := (Fintype.equivFin ι).trans (finCongr hN1.symm)
  have hcov' : K ⊆ ⋃ j : Fin (N + 1), O (e.symm j) := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
    exact Set.mem_iUnion.mpr ⟨e i, by simpa using hi⟩
  obtain ⟨ζ', h1, h2, h3, h4, h5, h6⟩ :=
    exists_smoothPartitionOfUnity_finite hK (fun j => O (e.symm j))
      (fun j => hOo _) hcov'
  refine ⟨fun i => ζ' (e i), fun i => h1 _, fun i => h2 _, fun i => ?_,
    fun i => h4 _, fun i => h5 _, fun x hx => ?_⟩
  · simpa [e.symm_apply_apply] using h3 (e i)
  · have hsum : ∑ i, ζ' (e i) x = 1 := by
      rw [Fintype.sum_equiv e (fun i => ζ' (e i) x) (fun j => ζ' j x) (fun i => rfl)]
      exact h6 x hx
    simpa using hsum

/-! ## 3. Step 5 的前置：平移误差的 `L^p` 小性（原文 Step 3 的 `ω_α`）

原文第 1320–1324 行用 `L^p` 范数的平均连续性：`ω_α(t) = sup_{|h|≤t} ‖F_α(·+h) - F_α‖ → 0`。
Step 5 要对**所有** `|α| ≤ k` 同时取到这个「足够小的位移」，这正是下面这条引理。 -/
theorem exists_translation_small_locJet {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUmeas : MeasurableSet U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p k U u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ c : EuclideanSpace ℝ (Fin n), ‖c‖ < η →
      ∀ is : MultiIndex n, is.length ≤ k →
        eLpNorm (fun x => U.indicator ((extWkpJetOf hu).jet is) (x + c)
          - U.indicator ((extWkpJetOf hu).jet is) x) p volume < ENNReal.ofReal (δ / 4) := by
  classical
  have hFmem : ∀ is : MultiIndex n, is.length ≤ k →
      MemLp (U.indicator ((extWkpJetOf hu).jet is)) p volume := by
    intro is his
    rw [memLp_indicator_iff_restrict hUmeas.nullMeasurableSet]
    exact (extWkpJetOf hu).memLp is his
  have hlim : ∀ is ∈ listsUpTo (n := n) k, ∀ᶠ c : EuclideanSpace ℝ (Fin n) in 𝓝 0,
      eLpNorm (fun x => U.indicator ((extWkpJetOf hu).jet is) (x + c)
        - U.indicator ((extWkpJetOf hu).jet is) x) p volume < ENNReal.ofReal (δ / 4) := by
    intro is his
    have hlen : is.length ≤ k := mem_listsUpTo.mp his
    have htend := lpTools_tendsto_eLpNorm_sub_translation (n := n) hp1 hp (hFmem is hlen)
    have hneg : Tendsto (fun c : EuclideanSpace ℝ (Fin n) => -c) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : EuclideanSpace ℝ (Fin n)))
    have hcomp := htend.comp hneg
    rw [ENNReal.tendsto_nhds_zero] at hcomp
    have hlt := hcomp (ENNReal.ofReal (δ / 8)) (ENNReal.ofReal_pos.mpr (by positivity))
    refine hlt.mono (fun c hc => ?_)
    have hc' : eLpNorm (fun x => U.indicator ((extWkpJetOf hu).jet is) (x + c)
        - U.indicator ((extWkpJetOf hu).jet is) x) p volume ≤ ENNReal.ofReal (δ / 8) := by
      simpa only [Function.comp_apply, sub_neg_eq_add] using hc
    refine lt_of_le_of_lt hc' ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  have hall : ∀ᶠ c : EuclideanSpace ℝ (Fin n) in 𝓝 0, ∀ is ∈ listsUpTo (n := n) k,
      eLpNorm (fun x => U.indicator ((extWkpJetOf hu).jet is) (x + c)
        - U.indicator ((extWkpJetOf hu).jet is) x) p volume < ENNReal.ofReal (δ / 4) :=
    (Finset.eventually_all (listsUpTo (n := n) k)).2 hlim
  rw [Filter.eventually_iff, Metric.mem_nhds_iff] at hall
  obtain ⟨η, hη0, hη⟩ := hall
  refine ⟨η, hη0, fun c hc is his => ?_⟩
  refine hη ?_ is (mem_listsUpTo.mpr his)
  rw [Metric.mem_ball, dist_eq_norm, sub_zero]
  exact hc

/-! ## 4. Step 5：逐片局部磨光逼近（笔记载体）

原文第 1431–1481 行取 `v_i := (η_{ε_i} * F_0)(· + λ_iε_i a_i)`，其中 `F_0` 是 `u` 的零延拓。
Lean 这一侧 `u` 只在 `U` 上有 `L^p` 控制，零延拓没有弱导数，因此改为：取
`θ ∈ C_c^∞(U)` 在开集 `V ⊇ E₀ + c` 上 `≡ 1`，令 `w := θu`（全空间 `W^{k,p}`，支撑含于 `U`），
磨光 `w` 并平移。原文 Step 3 的三项三角不等式照原样成立：

`D^α(η*w)(·+c) - D^αu = (η*D^αw - D^αw(·+c)) + (D^αw(·+c) - F_α(·+c)) + (F_α(·+c) - F_α)`，

第一项是磨光误差（`trace_eLpNorm_mollify_shift_le`），第二项在 `V` 上 `a.e.` 为 `0`
（弱导数的局部性，`hHF`），第三项正是原文的 `ω_α(λε)`（`hC`）。 -/
theorem trace_localApprox_of_shift_locJet [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p k U u)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ U) (hθV : ∀ y ∈ V, θ y = 1)
    {E₀ : Set (EuclideanSpace ℝ (Fin n))} (hE₀meas : MeasurableSet E₀) (hE₀U : E₀ ⊆ U)
    (c : EuclideanSpace ℝ (Fin n)) (hE₀V : ∀ x ∈ E₀, x + c ∈ V)
    {δ : ℝ} (hδ : 0 < δ)
    (hC : ∀ is : MultiIndex n, is.length ≤ k →
      eLpNorm (fun x => U.indicator ((extWkpJetOf hu).jet is) (x + c)
        - U.indicator ((extWkpJetOf hu).jet is) x) p volume < ENNReal.ofReal (δ / 4)) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) v ∧
      HasCompactSupport v ∧
      ∀ is : MultiIndex n, is.length ≤ k →
        eLpNorm (fun x => iterDeriv v is x - (extWkpJetOf hu).jet is x) p
          (volume.restrict E₀) < ENNReal.ofReal δ := by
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
  have hr2pos : 0 < r / 2 := by linarith
  have hr2 : r / 2 < r := by linarith
  have hmem_ball : r / 2 ∈ Metric.ball (0 : ℝ) r ∧ (0 : ℝ) < r / 2 := by
    refine ⟨?_, hr2pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr2pos]
    exact hr2
  have hgood : ∀ is ∈ (listsUpTo (n := n) k),
      eLpNorm (fun y => mollify (n := n) (r / 2) hr2pos (cbJet hw' is) y
        - cbJet hw' is y) p volume < ENNReal.ofReal (δ / 4) := by
    intro is his
    have h := hr hmem_ball is his
    rwa [lpToolsMollify_of_pos hr2pos] at h
  -- ── 候选 `v`：`w` 的磨光再沿 `c` 平移
  refine ⟨fun x => mollify (n := n) (r / 2) hr2pos w (x + c), ?_, ?_, ?_⟩
  · exact (mollify_contDiff hwLI (r / 2) hr2pos).comp (contDiff_id.add contDiff_const)
  · exact hasCompactSupport_comp_add (mollify_hasCompactSupport hwc (r / 2) hr2pos) c
  · intro is his
    have hlen : is.length ≤ k := his
    have himem : is ∈ listsUpTo (n := n) k := mem_listsUpTo.mpr his
    have hH : HasWeakDerivMulti w is (cbJet hw' is) := cbJet_spec hw' hlen
    have hshift : iterDeriv (fun x => mollify (n := n) (r / 2) hr2pos w (x + c)) is
        = fun x => mollify (n := n) (r / 2) hr2pos (cbJet hw' is) (x + c) :=
      trace_iterDeriv_mollify_shift hH hr2pos c
    rw [hshift]
    -- 在 `E₀` 上把 `J` 换成零延拓 `F = 𝟙_U · J`
    have hFEq : (fun x => J is x)
        =ᵐ[volume.restrict E₀] (fun x => U.indicator (J is) x) := by
      filter_upwards [ae_restrict_mem hE₀meas] with x hx
      exact (Set.indicator_of_mem (hE₀U hx) _).symm
    have hEqq : eLpNorm (fun x => mollify (n := n) (r / 2) hr2pos (cbJet hw' is)
            (x + c) - J is x) p (volume.restrict E₀)
        = eLpNorm (fun x => mollify (n := n) (r / 2) hr2pos (cbJet hw' is)
            (x + c) - U.indicator (J is) x) p (volume.restrict E₀) := by
      apply eLpNorm_congr_ae
      filter_upwards [hFEq] with x hx
      rw [hx]
    rw [hEqq]
    -- 三项分解
    have hdecomp : (fun x => mollify (n := n) (r / 2) hr2pos (cbJet hw' is) (x + c)
          - U.indicator (J is) x)
        = fun x => (mollify (n := n) (r / 2) hr2pos (cbJet hw' is) (x + c)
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
    have hA : eLpNorm (fun x => mollify (n := n) (r / 2) hr2pos (cbJet hw' is) (x + c)
        - cbJet hw' is (x + c)) p (volume.restrict E₀) < ENNReal.ofReal (δ / 4) :=
      lt_of_le_of_lt (trace_eLpNorm_mollify_shift_le hp1 hr2pos (hHmem is hlen) c)
        (hgood is himem)
    -- 组装（原文 Step 3 的三项三角不等式）
    have harith : ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) = ENNReal.ofReal (δ / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    calc eLpNorm (fun x => (mollify (n := n) (r / 2) hr2pos (cbJet hw' is) (x + c)
            - cbJet hw' is (x + c))
          + ((cbJet hw' is (x + c) - U.indicator (J is) (x + c))
            + (U.indicator (J is) (x + c) - U.indicator (J is) x))) p
          (volume.restrict E₀)
        ≤ eLpNorm (fun x => mollify (n := n) (r / 2) hr2pos (cbJet hw' is) (x + c)
              - cbJet hw' is (x + c)) p (volume.restrict E₀)
            + eLpNorm (fun x => (cbJet hw' is (x + c) - U.indicator (J is) (x + c))
              + (U.indicator (J is) (x + c) - U.indicator (J is) x)) p
              (volume.restrict E₀) := eLpNorm_add_le hp1
      _ ≤ eLpNorm (fun x => mollify (n := n) (r / 2) hr2pos (cbJet hw' is) (x + c)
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


/-! ## 5. Step 6 的工具：`leib` 与 `iterDeriv` 的相容性、支撑上的 `L^p` 半范数 -/

/-- 支撑含于 `O` 的函数，其 `eLpNorm` 在 `volume.restrict U` 与 `volume.restrict (U ∩ O)`
下相同。 -/
theorem ext_eLpNorm_restrict_eq_of_support_subset {U O : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) (hO : MeasurableSet O) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (p : ℝ≥0∞) (hf : Function.support f ⊆ O) :
    eLpNorm f p (volume.restrict U) = eLpNorm f p (volume.restrict (U ∩ O)) := by
  have h1 : eLpNorm f p (volume.restrict U)
      = eLpNorm ((U ∩ O).indicator f) p (volume.restrict U) := by
    refine eLpNorm_congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' hU]
    filter_upwards with x hx
    by_cases hxO : x ∈ O
    · rw [Set.indicator_of_mem (Set.mem_inter hx hxO)]
    · have hf0 : f x = 0 := by
        by_contra h
        exact hxO (hf (Function.mem_support.mpr h))
      rw [Set.indicator_of_notMem (s := U ∩ O) (a := x) (fun hc => hxO hc.2), hf0]
  have hinter : (U ∩ O) ∩ U = U ∩ O := by
    ext x
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2⟩, h1⟩
  rw [h1, eLpNorm_indicator_eq_eLpNorm_restrict (hU.inter hO).nullMeasurableSet,
    Measure.restrict_restrict (hU.inter hO), hinter]

/-- `leib` 的展开（函数形式）。 -/
theorem leib_fun_eq (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ) (is : MultiIndex n) :
    leib w V is
      = fun x => ∑ σ : Mask is, iterDeriv w (subIdx is σ) x * V (subIdx is (cmask σ)) x :=
  rfl

/-- `leib` 的展开（逐点形式）。 -/
theorem leib_apply_eq_sum (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ) (is : MultiIndex n)
    (x : EuclideanSpace ℝ (Fin n)) :
    leib w V is x = ∑ σ : Mask is, iterDeriv w (subIdx is σ) x * V (subIdx is (cmask σ)) x :=
  rfl

/-- **光滑函数的 `iterDeriv` 就是 Leibniz 和**：`D^α(w·v) = leib w (D^·v) α`。 -/
theorem ext_iterDeriv_mul_eq_leib {w v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w) (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v) (is : MultiIndex n) :
    iterDeriv (fun x => w x * v x) is = leib w (fun t => iterDeriv v t) is := by
  induction is with
  | nil => rw [iterDeriv_nil, leib_nil]; rfl
  | cons i is ih =>
      have hlhs : iterDeriv (fun x => w x * v x) (i :: is)
          = fun y => ∑ σ : Mask is, iterDeriv
              (fun z => iterDeriv w (subIdx is σ) z * iterDeriv v (subIdx is (cmask σ)) z)
              [i] y := by
        rw [iterDeriv_cons, ih, leib_fun_eq]
        funext y
        have hfun : (fun x => ∑ σ : Mask is,
              iterDeriv w (subIdx is σ) x * iterDeriv v (subIdx is (cmask σ)) x)
            = ∑ σ : Mask is, fun z =>
                iterDeriv w (subIdx is σ) z * iterDeriv v (subIdx is (cmask σ)) z := by
          funext z
          rw [Finset.sum_apply]
        rw [hfun, fderiv_sum (u := (Finset.univ : Finset (Mask is)))
          (A := fun σ z => iterDeriv w (subIdx is σ) z * iterDeriv v (subIdx is (cmask σ)) z)
          (fun σ _ =>
            (((contDiff_iterDeriv hw (subIdx is σ)).differentiable (by simp)).differentiableAt).mul
              (((contDiff_iterDeriv hv (subIdx is (cmask σ))).differentiable (by simp)).differentiableAt))]
        rw [sum_apply]
        simp only [iterDeriv_cons, iterDeriv_nil]
      rw [hlhs, leib_cons]
      funext x
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [iterDeriv_mul_single
        (((contDiff_iterDeriv hw _).differentiable (by simp)).differentiableAt)
        (((contDiff_iterDeriv hv _).differentiable (by simp)).differentiableAt)]
      simp only [iterDeriv_cons, iterDeriv_nil]

/-- `leib` 对 `V` 的逐点减法线性。 -/
theorem ext_leib_sub_apply (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (A B : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ) (is : MultiIndex n)
    (x : EuclideanSpace ℝ (Fin n)) :
    leib w (fun t => A t - B t) is x = leib w A is x - leib w B is x := by
  simp only [leib_apply_eq_sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- `leib` 对乘子的有限和线性。 -/
theorem ext_leib_finset_sum_apply {ι : Type*} (s : Finset ι)
    {W : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : ∀ j ∈ s, ContDiff ℝ (↑(⊤ : ℕ∞)) (W j))
    (V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ) (is : MultiIndex n)
    (x : EuclideanSpace ℝ (Fin n)) :
    leib (fun y => ∑ j ∈ s, W j y) V is x = ∑ j ∈ s, leib (W j) V is x := by
  classical
  have h1 : ∀ σ : Mask is,
      iterDeriv (fun y => ∑ j ∈ s, W j y) (subIdx is σ) x
        = ∑ j ∈ s, iterDeriv (W j) (subIdx is σ) x := by
    intro σ
    rw [ms_iterDeriv_finset_sum s hW (subIdx is σ)]
  simp only [leib_apply_eq_sum, h1, Finset.sum_mul]
  rw [Finset.sum_comm]

/-! ## 6. Step 6：拼接 `v = Σ_o ζ_o v_o` 并作 `W^{k,p}` 误差估计 -/

/-- **`theorem:ch05-直到边界光滑的函数整体逼近定理`（Step 4–6，`section-03.tex` 1384–1578）**。

设 `U ⊆ ℝⁿ` 有界开、`∂U` 为 `C¹`、`u ∈ W^{k,p}(U)`（`1 ≤ p < ∞`）。则对任意 `ε > 0`
存在全空间 `C^∞` 且紧支撑的 `v`（从而 `v ∈ C^k(U)`）使 `v ∈ W^{k,p}(U)` 且

`Σ_{|α|≤k} ‖D^αv − D^αu‖_{L^p(U)} < ε`。

证明按原文 Step 1–6：边界片的有限覆盖与单位分解（Step 4）、逐片平移–磨光（Step 5）、
拼接 `v = Σ_o ζ_o v_o` 后用 Leibniz 公式 `D^α(ζ_o v_o) = Σ_{β≤α} C(α,β) D^βζ_o D^{α-β}v_o`
展开并对 `α`、`o`、`β` 求和（Step 6）。常数即原文的 `C = Σ_o C_o`
（`C_o = Σ_{|α|≤k} Σ_{β≤α} C(α,β)‖D^βζ_o‖_∞`，在 Lean 中由 `exists_eLpNorm_leib_le`
的掩码形式给出），`δ = ε/(C·N + 1)`（`N = #{α : |α| ≤ k}`；原文取 `δ_m = 1/(mC)`）。 -/
theorem memWkpOn_exists_contDiffOn_approx [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p k U u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) v ∧ HasCompactSupport v ∧
      ContDiffOn ℝ (k : ℕ∞) v U ∧ extMemWkpOnLoc p k U v ∧
      (∑ α ∈ listsUpTo (n := n) k,
        eLpNorm (fun x => iterDeriv v α x - (extWkpJetOf hu).jet α x) p
          (volume.restrict U)) < ENNReal.ofReal ε := by
  classical
  -- ══ Step 1（原文 1120–1226）：每个边界点配一个内法向平移 ══
  have hsel : ∀ x : ↥(frontier U), ∃ (a : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      0 < r ∧ ‖a‖ = 1 ∧ ∀ y ∈ closure U, ‖y - (x : EuclideanSpace ℝ (Fin n))‖ ≤ r / 2 →
        ∀ t : ℝ, 0 < t → t ≤ r / 4 → y + t • a ∈ U :=
    fun x => traceIsC1Boundary.exists_inward_shift (n := n) hC1 x.2
  choose a r hr using hsel
  -- ══ Step 4（原文 1384–1429）：有限覆盖、内部片与光滑单位分解 ══
  have hcompU : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hUb.closure
  have hcompF : IsCompact (frontier U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hUb.closure.subset frontier_subset_closure)
  have hcoverF : frontier U ⊆ ⋃ x : ↥(frontier U),
      Metric.ball (x : EuclideanSpace ℝ (Fin n)) (r x / 2) := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    rw [Metric.mem_ball, dist_self]
    linarith [(hr ⟨y, hy⟩).1]
  obtain ⟨t, ht⟩ := hcompF.elim_finite_subcover
    (fun x : ↥(frontier U) => Metric.ball (x : EuclideanSpace ℝ (Fin n)) (r x / 2))
    (fun _ => Metric.isOpen_ball) hcoverF
  let K₀ : Set (EuclideanSpace ℝ (Fin n)) :=
    closure U \ ⋃ x ∈ t, Metric.ball (x : EuclideanSpace ℝ (Fin n)) (r x / 2)
  have hK₀c : IsCompact K₀ :=
    hcompU.diff (isOpen_biUnion (fun x _ => Metric.isOpen_ball))
  have hK₀U : K₀ ⊆ U := by
    intro y hy
    by_contra hyU
    have hyF : y ∈ frontier U := ⟨hy.1, by rw [hUo.interior_eq]; exact hyU⟩
    exact hy.2 (ht hyF)
  obtain ⟨δ₀, hδ₀, hδ₀U⟩ := hK₀c.exists_cthickening_subset_open hUo hK₀U
  let O : Option ↥t → Set (EuclideanSpace ℝ (Fin n)) :=
    fun o => match o with
      | none => Metric.thickening δ₀ K₀
      | some x => Metric.ball (x.1 : EuclideanSpace ℝ (Fin n)) (r x.1 / 2)
  have hOo : ∀ o : Option ↥t, IsOpen (O o) := by
    intro o
    match o with
    | none => exact Metric.isOpen_thickening
    | some x => exact Metric.isOpen_ball
  have hcov : closure U ⊆ ⋃ o : Option ↥t, O o := by
    intro y hy
    by_cases hmem : y ∈ ⋃ x ∈ t, Metric.ball (x : EuclideanSpace ℝ (Fin n)) (r x / 2)
    · obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp hmem
      exact Set.mem_iUnion.mpr ⟨some ⟨x, hx⟩, hxy⟩
    · exact Set.mem_iUnion.mpr ⟨none, Metric.self_subset_thickening hδ₀ K₀ ⟨hy, hmem⟩⟩
  obtain ⟨ζ, hζcd, hζc, hζts, -, -, hζsum⟩ :=
    exists_smoothPartitionOfUnity_finite' (K := closure U) hcompU O hOo hcov
  -- ══ Step 6 的常数（原文 1563–1571）：`C_o`、`C = Σ_o C_o`、`δ = ε/(C·N+1)` ══
  have hCex : ∀ o : Option ↥t, ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ t, AEStronglyMeasurable (V t) (volume.restrict (U ∩ O o))) →
        ∀ (is : MultiIndex n), is.length ≤ k →
          eLpNorm (leib (ζ o) V is) p (volume.restrict (U ∩ O o)) ≤
            C * ∑ t ∈ listsUpTo (n := n) k,
              eLpNorm (V t) p (volume.restrict (U ∩ O o)) :=
    fun o => exists_eLpNorm_leib_le (n := n) hp1 k (hζcd o) (hζc o)
  choose C hC using hCex
  have hCt : (∑ o : Option ↥t, C o) < ⊤ :=
    ENNReal.sum_lt_top.mpr (fun o _ => (hC o).1)
  let N : ℕ := (listsUpTo (n := n) k).card
  have hNpos : 0 < N :=
    Finset.card_pos.mpr ⟨[], mem_listsUpTo.mpr (Nat.zero_le k)⟩
  have hNne : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hNpos
    linarith
  let Creal : ℝ := (∑ o : Option ↥t, C o).toReal
  have hCreal0 : 0 ≤ Creal := ENNReal.toReal_nonneg
  let δ : ℝ := ε / (Creal * (N : ℝ) + 1)
  have hden : 0 < Creal * (N : ℝ) + 1 := by positivity
  have hδpos : 0 < δ := div_pos hε hden
  have hδNpos : 0 < δ / N := by
    refine div_pos hδpos ?_
    have : (0 : ℝ) < N := by exact_mod_cast hNpos
    linarith
  have hnum : (N : ℝ) * (Creal * δ) < ε := by
    have h1 : (N : ℝ) * (Creal * δ)
        = (Creal * (N : ℝ)) * ε / (Creal * (N : ℝ) + 1) := by
      rw [show δ = ε / (Creal * (N : ℝ) + 1) from rfl]
      ring
    rw [h1, div_lt_iff₀ hden]
    have h2 : (0 : ℝ) ≤ Creal * (N : ℝ) := by positivity
    nlinarith [hε]
  -- ══ Step 5（原文 1431–1481）：逐片构造 `v_o`，局部误差 `< δ/N` ══
  have hpiece : ∀ o : Option ↥t, ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) v ∧ HasCompactSupport v ∧
      ∀ is : MultiIndex n, is.length ≤ k →
        eLpNorm (fun x => iterDeriv v is x - (extWkpJetOf hu).jet is x) p
          (volume.restrict (U ∩ O o)) < ENNReal.ofReal (δ / N) := by
    intro o
    -- 平移误差的界（原文 Step 3 的 `ω_α`）
    obtain ⟨η, hηpos, hηbd⟩ :=
      exists_translation_small_locJet (n := n) hp1 hp hUo.measurableSet hu hδNpos
    match o with
    | none =>
        -- 内部片：`c = 0`，取 `θ ≡ 1` 于 `closure (U ∩ O none)` 附近
        have hEnsub : U ∩ O none ⊆ Metric.cthickening δ₀ K₀ := by
          intro z hz
          exact (Metric.closure_thickening_subset_cthickening δ₀ K₀)
            (subset_closure hz.2)
        have hEncomp : IsCompact (closure (U ∩ O none)) :=
          (hK₀c.cthickening (r := δ₀)).of_isClosed_subset isClosed_closure
            (closure_minimal hEnsub Metric.isClosed_cthickening)
        have hEnU : closure (U ∩ O none) ⊆ U :=
          (closure_minimal hEnsub Metric.isClosed_cthickening).trans hδ₀U
        obtain ⟨V₀, hV₀o, hKV₀, -, θ, hθcd, hθc, hθts, -, -, hθone⟩ :=
          exists_smoothPartitionOfUnity_compact hUo hEncomp hEnU
        have hE₀V : ∀ y ∈ U ∩ O none, y + (0 : EuclideanSpace ℝ (Fin n)) ∈ V₀ := by
          intro y hy
          have : y + (0 : EuclideanSpace ℝ (Fin n)) = y := by simp
          rw [this]
          exact hKV₀ (subset_closure hy)
        have hC0 : ∀ is : MultiIndex n, is.length ≤ k →
            eLpNorm (fun x => U.indicator ((extWkpJetOf hu).jet is)
                (x + (0 : EuclideanSpace ℝ (Fin n))) - U.indicator ((extWkpJetOf hu).jet is) x)
              p volume < ENNReal.ofReal ((δ / N) / 4) := by
          intro is _
          have hz : (fun x : EuclideanSpace ℝ (Fin n) =>
              U.indicator ((extWkpJetOf hu).jet is) (x + (0 : EuclideanSpace ℝ (Fin n)))
                - U.indicator ((extWkpJetOf hu).jet is) x) = fun _ => (0 : ℝ) := by
            funext x
            simp
          rw [hz]
          have hz0 : (fun x : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) = 0 := rfl
          rw [hz0, eLpNorm_zero]
          exact ENNReal.ofReal_pos.mpr (by linarith [hδNpos])
        exact trace_localApprox_of_shift_locJet (n := n) hUo hp1 hp hu hV₀o hθcd hθc hθts
          hθone (hUo.measurableSet.inter (hOo none).measurableSet) Set.inter_subset_left
          (0 : EuclideanSpace ℝ (Fin n)) hE₀V hδNpos hC0
    | some x =>
        -- 边界片：`c = t₀ • a x`
        have hrx : 0 < r x.1 := (hr x.1).1
        have hax : ‖a x.1‖ = 1 := (hr x.1).2.1
        have hsh : ∀ y ∈ closure U, ‖y - (x.1 : EuclideanSpace ℝ (Fin n))‖ ≤ r x.1 / 2 →
            ∀ s : ℝ, 0 < s → s ≤ r x.1 / 4 → y + s • a x.1 ∈ U := (hr x.1).2.2
        set s₀ : ℝ := min (r x.1 / 8) (η / 2) with hs₀def
        have hs₀pos : 0 < s₀ := lt_min (by linarith) (by linarith)
        have hs₀le : s₀ ≤ r x.1 / 4 := by
          have h1 : s₀ ≤ r x.1 / 8 := min_le_left _ _
          linarith
        have hs₀η : s₀ < η := by
          have h1 : s₀ ≤ η / 2 := min_le_right _ _
          linarith
        set c : EuclideanSpace ℝ (Fin n) := s₀ • a x.1 with hcdef
        have hcη : ‖c‖ < η := by
          rw [hcdef, norm_smul, hax, mul_one, Real.norm_eq_abs, abs_of_pos hs₀pos]
          exact hs₀η
        -- `closure (U ∩ O (some x)) + c ⊆ U`
        have hKsub : (fun y => y + c) '' closure (U ∩ O (some x)) ⊆ U := by
          rintro z ⟨y, hy, rfl⟩
          have hyU : y ∈ closure U := closure_mono Set.inter_subset_left hy
          have hyn : ‖y - (x.1 : EuclideanSpace ℝ (Fin n))‖ ≤ r x.1 / 2 := by
            have hsub : closure (U ∩ O (some x))
                ⊆ Metric.closedBall (x.1 : EuclideanSpace ℝ (Fin n)) (r x.1 / 2) :=
              closure_minimal
                (fun w (hw : w ∈ U ∩ O (some x)) => Metric.ball_subset_closedBall hw.2)
                Metric.isClosed_closedBall
            have := hsub hy
            rwa [Metric.mem_closedBall, dist_eq_norm] at this
          exact hsh y hyU hyn s₀ hs₀pos hs₀le
        have hEncompSome : IsCompact (closure (U ∩ O (some x))) :=
          Metric.isCompact_of_isClosed_isBounded isClosed_closure
            ((isCompact_closedBall (x.1 : EuclideanSpace ℝ (Fin n)) (r x.1 / 2)).isBounded.subset
              (closure_minimal
                (fun w (hw : w ∈ U ∩ O (some x)) => Metric.ball_subset_closedBall hw.2)
                Metric.isClosed_closedBall))
        have hKcomp : IsCompact ((fun y => y + c) '' closure (U ∩ O (some x))) :=
          hEncompSome.image (by fun_prop)
        obtain ⟨V₀, hV₀o, hKV₀, -, θ, hθcd, hθc, hθts, -, -, hθone⟩ :=
          exists_smoothPartitionOfUnity_compact hUo hKcomp hKsub
        have hE₀V : ∀ y ∈ U ∩ O (some x), y + c ∈ V₀ := by
          intro y hy
          exact hKV₀ ⟨y, subset_closure hy, rfl⟩
        exact trace_localApprox_of_shift_locJet (n := n) hUo hp1 hp hu hV₀o hθcd hθc hθts
          hθone (hUo.measurableSet.inter (hOo (some x)).measurableSet) Set.inter_subset_left
          c hE₀V hδNpos (fun is his => hηbd c hcη is his)
  choose v hv using hpiece
  -- ══ Step 6（原文 1483–1571）：拼接与 Leibniz 估计 ══
  let vsum : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ o : Option ↥t, ζ o x * v o x
  have hvsum_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) vsum :=
    ContDiff.sum (fun o _ => (hζcd o).mul ((hv o).1))
  have hvsum_c : HasCompactSupport vsum := by
    have h := HasCompactSupport.finset_sum (s := (Finset.univ : Finset (Option ↥t)))
      (f := fun o x => ζ o x * v o x) (fun o _ => (hζc o).mul_right)
    have hfun : (∑ o ∈ (Finset.univ : Finset (Option ↥t)), fun x => ζ o x * v o x) = vsum := by
      funext x
      simp only [vsum, Finset.sum_apply]
    rwa [hfun] at h
  refine ⟨vsum, hvsum_cd, hvsum_c, hvsum_cd.contDiffOn.of_le (by simp), ?_, ?_⟩
  · intro is his
    exact ⟨iterDeriv vsum is,
      extHasWeakDerivMultiOn.of_hasWeakDerivMulti (hasWeakDerivMulti_iterDeriv hvsum_cd is),
      (Continuous.memLp_of_hasCompactSupport (contDiff_iterDeriv hvsum_cd is).continuous
        (hasCompactSupport_iterDeriv hvsum_c is)).mono_measure Measure.restrict_le_self⟩
  · -- `J` 各阶在 `L^p(U)` 中
    have hJmem : ∀ t : MultiIndex n,
        MemLp ((extWkpJetOf hu).jet t) p (volume.restrict U) := by
      intro t
      by_cases ht : t.length ≤ k
      · exact (extWkpJetOf hu).memLp t ht
      · have h0 : (extWkpJetOf hu).jet t = (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
          rw [show (extWkpJetOf hu).jet t
              = (if h : t.length ≤ k then Classical.choose (hu t h) else 0) from rfl,
            dite_eq_right ht]
        rw [h0]
        exact MemLp.zero
    -- 逐点恒等式（在 `U` 上）：`D^α(v−u) = Σ_o leib ζ_o (D^·v_o − D^·u)`
    have hpt : ∀ (α : MultiIndex n), α.length ≤ k → ∀ x ∈ U,
        (∑ o : Option ↥t, leib (ζ o)
            (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α x)
          = iterDeriv vsum α x - (extWkpJetOf hu).jet α x := by
      intro α hα x hx
      have h1 : iterDeriv vsum α x
          = ∑ o : Option ↥t, leib (ζ o) (fun t => iterDeriv (v o) t) α x := by
        have hsum := ms_iterDeriv_finset_sum (s := (Finset.univ : Finset (Option ↥t)))
          (f := fun o y => ζ o y * v o y) (fun o _ => (hζcd o).mul ((hv o).1)) α
        have h2 : iterDeriv vsum α x
            = ∑ o : Option ↥t, iterDeriv (fun y => ζ o y * v o y) α x := by
          simpa [vsum] using congrFun hsum x
        rw [h2]
        refine Finset.sum_congr rfl (fun o _ => ?_)
        exact congrFun (ext_iterDeriv_mul_eq_leib (hζcd o) ((hv o).1) α) x
      have h2 : (∑ o : Option ↥t, leib (ζ o) (extWkpJetOf hu).jet α x)
          = (extWkpJetOf hu).jet α x := by
        rw [← ext_leib_finset_sum_apply (s := (Finset.univ : Finset (Option ↥t)))
          (W := ζ) (fun o _ => hζcd o) (V := (extWkpJetOf hu).jet) (is := α) (x := x)]
        exact leib_eq_jet_of_eqOn_one hUo
          (fun y hy => hζsum y (subset_closure hy)) _ α x hx
      calc (∑ o : Option ↥t, leib (ζ o)
              (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α x)
          = ∑ o : Option ↥t, (leib (ζ o) (fun t => iterDeriv (v o) t) α x
              - leib (ζ o) (extWkpJetOf hu).jet α x) := by
            refine Finset.sum_congr rfl (fun o _ => ?_)
            exact ext_leib_sub_apply (ζ o) (fun t => iterDeriv (v o) t)
              (fun t => (extWkpJetOf hu).jet t) α x
        _ = (∑ o : Option ↥t, leib (ζ o) (fun t => iterDeriv (v o) t) α x)
              - ∑ o : Option ↥t, leib (ζ o) (extWkpJetOf hu).jet α x := by
            rw [Finset.sum_sub_distrib]
        _ = iterDeriv vsum α x - (extWkpJetOf hu).jet α x := by rw [h1, h2]
    -- 支撑含于 `O o`
    have hsupp : ∀ (o : Option ↥t) (α : MultiIndex n),
        Function.support (leib (ζ o)
          (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α) ⊆ O o := by
      intro o α y hy
      by_contra hyO
      apply hy
      rw [leib_apply_eq_sum]
      refine Finset.sum_eq_zero (fun σ _ => ?_)
      have hnot : y ∉ tsupport (ζ o) := fun h => hyO (hζts o h)
      have h0 : iterDeriv (ζ o) (subIdx α σ) y = 0 :=
        image_eq_zero_of_notMem_tsupport
          (fun h => hnot ((tsupport_iterDeriv_subset (f := ζ o) (subIdx α σ)) h))
      simp [h0]
    have haeeq : ∀ α ∈ listsUpTo (n := n) k,
        (fun x => iterDeriv vsum α x - (extWkpJetOf hu).jet α x)
          =ᵐ[volume.restrict U]
        (fun x => ∑ o : Option ↥t, leib (ζ o)
          (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α x) := by
      intro α hαmem
      rw [Filter.EventuallyEq, ae_restrict_iff' hUo.measurableSet]
      filter_upwards with x hx
      exact (hpt α (mem_listsUpTo.mp hαmem) x hx).symm
    -- 逐 `α` 的界
    have hkey : ∀ α ∈ listsUpTo (n := n) k,
        eLpNorm (fun x => iterDeriv vsum α x - (extWkpJetOf hu).jet α x) p
          (volume.restrict U) ≤ ENNReal.ofReal (Creal * δ) := by
      intro α hαmem
      have hα : α.length ≤ k := mem_listsUpTo.mp hαmem
      -- (1) 对 `o` 的 `eLpNorm` 次可加性
      have hstep1 : eLpNorm (fun x => ∑ o : Option ↥t, leib (ζ o)
            (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α x) p
            (volume.restrict U)
          ≤ ∑ o : Option ↥t, eLpNorm (leib (ζ o)
            (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α) p
            (volume.restrict U) := by
        have h := eLpNorm_sum_le (p := p) (μ := volume.restrict U) hp1
          (f := fun o : Option ↥t => leib (ζ o)
            (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α)
          (s := Finset.univ)
        have hfun : (∑ o : Option ↥t, leib (ζ o)
              (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α)
            = fun x => ∑ o : Option ↥t, leib (ζ o)
              (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α x := by
          funext x
          rw [Finset.sum_apply]
        rw [hfun] at h
        exact h
      -- (2) 每条支集的 `eLpNorm` 只看到 `U ∩ O o`
      have hstep2 : (∑ o : Option ↥t, eLpNorm (leib (ζ o)
            (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α) p
            (volume.restrict U))
          = ∑ o : Option ↥t, eLpNorm (leib (ζ o)
            (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α) p
            (volume.restrict (U ∩ O o)) := by
        refine Finset.sum_congr rfl (fun o _ => ?_)
        exact ext_eLpNorm_restrict_eq_of_support_subset hUo.measurableSet
          (hOo o).measurableSet p (hsupp o α)
      -- (3) 逐片 Leibniz 界（原文 `C_i`）
      have hstep3 : (∑ o : Option ↥t, eLpNorm (leib (ζ o)
            (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α) p
            (volume.restrict (U ∩ O o)))
          ≤ ∑ o : Option ↥t, C o * ∑ t ∈ listsUpTo (n := n) k,
              eLpNorm (fun x => iterDeriv (v o) t x - (extWkpJetOf hu).jet t x) p
                (volume.restrict (U ∩ O o)) := by
        refine Finset.sum_le_sum (fun o _ => ?_)
        exact (hC o).2 _ (fun t => ((contDiff_iterDeriv ((hv o).1) t).continuous
          |>.aestronglyMeasurable).sub
          ((hJmem t).mono_measure
            (Measure.restrict_mono Set.inter_subset_left le_rfl)).aestronglyMeasurable)
          α hα
      -- (4) 逐片 Step 5 的误差 `< δ/N`，共 `N` 项
      have hstep4 : (∑ o : Option ↥t, C o * ∑ t ∈ listsUpTo (n := n) k,
              eLpNorm (fun x => iterDeriv (v o) t x - (extWkpJetOf hu).jet t x) p
                (volume.restrict (U ∩ O o)))
          ≤ ∑ o : Option ↥t, C o * ENNReal.ofReal δ := by
        refine Finset.sum_le_sum (fun o _ => ?_)
        have hδo : (∑ t ∈ listsUpTo (n := n) k,
            eLpNorm (fun x => iterDeriv (v o) t x - (extWkpJetOf hu).jet t x) p
              (volume.restrict (U ∩ O o))) ≤ ENNReal.ofReal δ := by
          have h1 : (∑ t ∈ listsUpTo (n := n) k,
                eLpNorm (fun x => iterDeriv (v o) t x - (extWkpJetOf hu).jet t x) p
                  (volume.restrict (U ∩ O o)))
              ≤ ∑ t ∈ listsUpTo (n := n) k, ENNReal.ofReal (δ / N) :=
            Finset.sum_le_sum (fun t ht' =>
              le_of_lt ((hv o).2.2 t (mem_listsUpTo.mp ht')))
          have h2 : (∑ t ∈ listsUpTo (n := n) k, ENNReal.ofReal (δ / N))
              = ENNReal.ofReal δ := by
            have hreal : (∑ t ∈ listsUpTo (n := n) k, δ / N) = δ := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard : (((listsUpTo (n := n) k).card : ℕ) : ℝ) = (N : ℝ) := rfl
              rw [hcard]
              field_simp
            rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => by positivity), hreal]
          exact h1.trans_eq h2
        exact mul_le_mul_right hδo (C o)
      -- (5) 常数提取：`Σ_o C_o = C`、`δ`
      have hstep5 : (∑ o : Option ↥t, C o * ENNReal.ofReal δ)
          = ENNReal.ofReal (Creal * δ) := by
        have hcoe : (∑ o : Option ↥t, C o) = ENNReal.ofReal Creal := by
          rw [show Creal = (∑ o : Option ↥t, C o).toReal from rfl,
            ENNReal.ofReal_toReal (ne_of_lt hCt)]
        rw [← Finset.sum_mul, hcoe, ENNReal.ofReal_mul hCreal0]
      have heq : eLpNorm (fun x => iterDeriv vsum α x - (extWkpJetOf hu).jet α x) p
            (volume.restrict U)
          = eLpNorm (fun x => ∑ o : Option ↥t, leib (ζ o)
              (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α x) p
            (volume.restrict U) :=
        eLpNorm_congr_ae (haeeq α hαmem)
      rw [heq]
      exact hstep1.trans (hstep2.trans_le (hstep3.trans (hstep4.trans_eq hstep5)))
    -- 对 `α` 求和（共 `N` 项）
    have hsumN : (∑ α ∈ listsUpTo (n := n) k,
          eLpNorm (fun x => iterDeriv vsum α x - (extWkpJetOf hu).jet α x) p
            (volume.restrict U))
        ≤ ENNReal.ofReal ((N : ℝ) * (Creal * δ)) := by
      have h1 : (∑ α ∈ listsUpTo (n := n) k,
            eLpNorm (fun x => iterDeriv vsum α x - (extWkpJetOf hu).jet α x) p
              (volume.restrict U))
          ≤ ∑ α ∈ listsUpTo (n := n) k, ENNReal.ofReal (Creal * δ) :=
        Finset.sum_le_sum hkey
      have h2 : (∑ α ∈ listsUpTo (n := n) k, ENNReal.ofReal (Creal * δ))
          = ENNReal.ofReal ((N : ℝ) * (Creal * δ)) := by
        have hreal : (∑ α ∈ listsUpTo (n := n) k, Creal * δ) = (N : ℝ) * (Creal * δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun α _ => by positivity), hreal]
      exact h1.trans_eq h2
    refine lt_of_le_of_lt hsumN ?_
    rw [ENNReal.ofReal_lt_ofReal_iff hε]
    exact hnum

end LeanProject.PDE
