import MathNote.PDE.WeakDeriv.LipschitzRep

/-!
# 整体拼接：一般开集上 `W^{1,∞}` 的 Lipschitz 代表元

## 本文件要证的东西

`WeakDeriv/LipschitzRep.lean` 证出了核心引理
`extMemWkpOnLoc_exists_lipschitz_rep`：对**每个**凸开集 `W ⊂⊂ U` 分别存在一个
`∑ᵢ‖Dᵢu‖_{L^∞(W)}`-Lipschitz 的 `v_W`，使 `v_W =ᵐ u` 于 `W`。但那里 `v_W` 依赖 `W`，
而笔记 `\label{theorem:ch05-W1infty刻画}` 与
`\label{corollary:ch05-Lipschitz-W1infty}` 要求的是**同一个**函数在整个 `U`
上局部 Lipschitz。本文件把可数个 `v_W` 拼成一个整体代表元。

对应笔记（Evans 5.8 定理 4 的 `⟹` 方向）：

* `\label{corollary:ch05-Lipschitz-W1infty}`：
  `u ∈ W^{1,∞}(U)`，`‖Dᵢu‖_{L^∞} ≤ Lᵢ` ⟹ 存在代表元在 `U` 上局部 Lipschitz
  （对每个 `W ⊂⊂ U` 有 `Lip(·|_W) ≤ ∑ᵢ Lᵢ`）；
* `\label{theorem:ch05-W1infty刻画}`：`W^{1,∞}_{loc}(U) ⊂ C^{0,1}_{loc}(U)` 的
  `(⟹)` 方向；
* `\label{corollary:ch05-Wkinfty代表元}` 中 `k = 1` 的情形。

## 用的是哪一层弱导数

笔记的 `W^{1,∞}_{\mathrm{loc}}(U)` 指**开集 `U` 上**的弱导数。
本库对应的是 `WeakDeriv/WeakDerivOn.lean` 的 `extMemWkpOnLoc` / `extHasWeakDerivOn`，
**不是** `MemWkpOn`：后者的弱导数是对全空间 `C_c^\infty(\mathbb{R}^n)` 的恒等式，
比笔记强得多（`Extension.lean` 已记录由此产生的反例）。因此本文件一律用局部层
`extMemWkpOnLoc`，**局部层 `extMemWkpOnLoc` 才是笔记 `W^{k,∞}_{loc}` 的对应物**。

## 证明路线

1. **可数凸球覆盖**：`U` 开 ⟹ 取可数稠密集 `D ⊆ ℝⁿ`，则
   `{ball q ((m+1)⁻¹) | q ∈ D, m ∈ ℕ, closedBall q ((m+1)⁻¹) ⊆ U}` 是 `U` 的可数覆盖，
   每项凸开、`closure` 紧且落在 `U` 内（`closure_ball` + `isCompact_closedBall`）。
2. **逐球取代表元**：对每个「好球」用 `extMemWkpOnLoc_exists_lipschitz_rep` 取一个
   Lipschitz 代表元。
3. **重叠处相等**：两个代表元都连续，且在球的交（开集）上同 a.e. 等于 `u`，
   由 `Measure.eqOn_open_of_ae_eq`（连续函数在开集上 a.e. 相等 ⟹ 处处相等）
   在该开集上处处相等。于是「每点取一个覆盖指标」定义的
   `x ↦ v_{i(x)} x` 在每个覆盖球上恰等于该球的代表元。
4. **局部 Lipschitz 与 a.e. 相等**：该函数在每个覆盖球上等于该球的 Lipschitz 函数，
   故局部 Lipschitz；`{代表元 ≠ u} ∩ U` 落在可数多个零测集之并内，故为零测集。

## 与 LaTeX 的差别（如实记录）

* 覆盖用「以可数稠密集为心、半径 `(m+1)⁻¹` 的球」；笔记用「每个 `W ⊂⊂ U` 单独讨论」。
  两者等价：本文件对**任意**凸开 `W`（`closure W` 紧、`⊆ U`）都给出 `Lip(·|_W)` 的
  精确常数 `∑ᵢ‖Dᵢu‖_{L^∞(W)}`（见 `extMemWkpOnLoc_exists_lipschitzOn_rep` 的最后一个合取项）。
* 常数是**坐标加权**形式 `∑ᵢ ‖Dᵢu‖_{L^∞(W)}`（作用于 `dist` 时用 `‖·‖₂` 控制坐标差），
  与笔记 `\eqref{eq:磨光导数一致界}` 一致。

## 本文件完成的内容

* `lipOn_ae_eq_iff`、`lipOn_ae_eq_restrict_mono`：`=ᵐ` 与 `∀ᵐ` 的形式转换、限制单调性
* `extMemWkpOnLoc_exists_lipschitz_rep_ball`：单球上的代表元
* `ext_exists_locallyLipschitzOn_rep_of_cover`：可数开覆盖的拼接（一般框架）
* `extMemWkpOnLoc_exists_lipschitzOn_rep`：**主定理**，同一个整体代表元在 `U` 上局部
  Lipschitz，且对每个 `W ⊂⊂ U` 凸给出 `Lip(·|_W) ≤ ∑ᵢ‖Dᵢu‖_{L^∞(W)}`
* `extMemWkpOnLoc_locallyLipschitzOn_rep`：`\label{theorem:ch05-W1infty刻画}` 的 `(⟹)` 方向

-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

set_option linter.style.haveILetI false

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 6. 形式转换与单球上的代表元 -/

/-- `=ᵐ` 形式与 `∀ᵐ` 形式是同一个命题（定义展开），用于把 `=ᵐ` 转成可用 `rw` 处理的形式。 -/
theorem lipOn_ae_eq_iff {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} :
    f =ᵐ[μ] g ↔ ∀ᵐ x ∂μ, f x = g x := Iff.rfl

/-- a.e. 相等限制到更小的集合（`=ᵐ` 形式）。 -/
theorem lipOn_ae_eq_restrict_mono {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {s t : Set (EuclideanSpace ℝ (Fin n))} (hst : s ⊆ t)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (h : f =ᵐ[μ.restrict t] g) :
    f =ᵐ[μ.restrict s] g :=
  lipOn_ae_eq_iff.mpr (ae_restrict_of_ae_restrict_of_subset hst (lipOn_ae_eq_iff.mp h))

/-- **单球上的局部代表元**：`U` 开，`u ∈ W^{1,∞}_{loc}(U)`（局部层 `extMemWkpOnLoc`），
球 `ball c r` 的闭包 `closedBall c r` 落在 `U` 内，则存在 `K` 与 `K`-Lipschitz 的
`v : ℝⁿ → ℝ`，使 `v =ᵐ u` 于该球。

直接由 `extMemWkpOnLoc_exists_lipschitz_rep` 与 `closure_ball` 得到。 -/
theorem extMemWkpOnLoc_exists_lipschitz_rep_ball {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : extMemWkpOnLoc ⊤ 1 U u) {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.closedBall c r ⊆ U) :
    ∃ (K : ℝ≥0) (v : EuclideanSpace ℝ (Fin n) → ℝ),
      LipschitzWith K v ∧ v =ᵐ[volume.restrict (Metric.ball c r)] u := by
  obtain ⟨g, v, -, -, hvLip, hvae⟩ :=
    extMemWkpOnLoc_exists_lipschitz_rep (n := n) hUo Metric.isOpen_ball (convex_ball c r)
      (by rw [closure_ball c hr.ne']; exact isCompact_closedBall c r)
      (by rw [closure_ball c hr.ne']; exact hsub) hu
  exact ⟨_, v, hvLip, hvae⟩

/-! ## 7. 可数开覆盖的拼接（一般框架） -/

/-- **可数开覆盖的拼接**：设 `U` 开，`{B i}` 是可数族开集，每项落在 `U` 内，
「好指标」（`P i`）对应的球覆盖 `U`，且好指标上有 Lipschitz 的 `v i`，
一切 `i` 上都有 `v i =ᵐ u` 于 `B i`。则存在**同一个** `vtilde : ℝⁿ → ℝ`，
使 `vtilde` 在 `U` 上局部 Lipschitz 且 `vtilde =ᵐ u` 于 `U`。

证明要点：
* 每点 `x ∈ U` 选一个好指标 `idx x`（`x ∈ B (idx x)`），令 `vtilde x = v (idx x) x`；
* 相容性：`v i`、`v k` 在开集 `B i ∩ B k` 上都同 a.e. 等于 `u`，由
  `Measure.eqOn_open_of_ae_eq`（连续函数在开集上 a.e. 相等 ⟹ 处处相等）
  在该开集上相等，故 `vtilde` 在 `B i` 上恰等于 `v i`；
* 于是 `vtilde` 在每个覆盖球上 Lipschitz（局部 Lipschitz），
  而 `{vtilde ≠ u} ∩ U ⊆ ⋃ i, {v i ≠ u} ∩ B i` 是可数多个零测集之并。 -/
theorem ext_exists_locallyLipschitzOn_rep_of_cover
    {ι : Type*} [Countable ι] [Nonempty ι]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (B : ι → Set (EuclideanSpace ℝ (Fin n))) (P : ι → Prop)
    (hBo : ∀ i, IsOpen (B i)) (hBU : ∀ i, B i ⊆ U)
    (hcover : ∀ x ∈ U, ∃ i, P i ∧ x ∈ B i)
    (v : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hLip : ∀ i, P i → ∃ K : ℝ≥0, LipschitzWith K (v i))
    (hae : ∀ i, v i =ᵐ[volume.restrict (B i)] u) :
    ∃ vtilde : EuclideanSpace ℝ (Fin n) → ℝ,
      LocallyLipschitzOn U vtilde ∧ vtilde =ᵐ[volume.restrict U] u := by
  classical
  -- (1) 每点挑一个好指标
  let idx : EuclideanSpace ℝ (Fin n) → ι :=
    fun x => if h : ∃ i, P i ∧ x ∈ B i then Classical.choose h else Classical.ofNonempty
  have hidx : ∀ x (hx : x ∈ U), P (idx x) ∧ x ∈ B (idx x) := by
    intro x hx
    have h : ∃ i, P i ∧ x ∈ B i := hcover x hx
    have hval : idx x = Classical.choose h := dite_eq_left h
    rw [hval]
    exact Classical.choose_spec h
  -- (2) 定义整体代表元
  let vtilde : EuclideanSpace ℝ (Fin n) → ℝ := fun x => v (idx x) x
  -- (3) 重叠处的相容性
  have hcompat : ∀ (i : ι), P i → ∀ y ∈ B i, v (idx y) y = v i y := by
    intro i hi y hy
    have hyU : y ∈ U := hBU i hy
    obtain ⟨hPy, hyB⟩ := hidx y hyU
    have h1 : v (idx y) =ᵐ[volume.restrict (B (idx y) ∩ B i)] u :=
      lipOn_ae_eq_restrict_mono Set.inter_subset_left (hae (idx y))
    have h2 : v i =ᵐ[volume.restrict (B (idx y) ∩ B i)] u :=
      lipOn_ae_eq_restrict_mono Set.inter_subset_right (hae i)
    have h3 : v (idx y) =ᵐ[volume.restrict (B (idx y) ∩ B i)] v i := h1.trans h2.symm
    have heq : Set.EqOn (v (idx y)) (v i) (B (idx y) ∩ B i) :=
      MeasureTheory.Measure.eqOn_open_of_ae_eq h3 (hBo (idx y) |>.inter (hBo i))
        ((hLip (idx y) hPy).choose_spec.continuous.continuousOn)
        ((hLip i hi).choose_spec.continuous.continuousOn)
    exact heq ⟨hyB, hy⟩
  have hpatch : ∀ (i : ι), P i → ∀ y ∈ B i, vtilde y = v i y :=
    fun i hi y hy => hcompat i hi y hy
  -- (4) 局部 Lipschitz
  have hloc : LocallyLipschitzOn U vtilde := by
    intro x hx
    obtain ⟨hPx, hxB⟩ := hidx x hx
    refine ⟨(hLip (idx x) hPx).choose, B (idx x),
      mem_nhdsWithin_of_mem_nhds ((hBo (idx x)).mem_nhds hxB), ?_⟩
    intro y hy z hz
    rw [hpatch (idx x) hPx y hy, hpatch (idx x) hPx z hz]
    exact (hLip (idx x) hPx).choose_spec y z
  refine ⟨vtilde, hloc, ?_⟩
  -- (5) a.e. 相等
  rw [lipOn_ae_eq_iff, MeasureTheory.ae_iff, Measure.restrict_apply' hUo.measurableSet]
  refine measure_mono_null (t := ⋃ i, ({a | v i a ≠ u a} ∩ B i)) ?_ ?_
  · -- `{vtilde ≠ u} ∩ U ⊆ ⋃ i, {v i ≠ u} ∩ B i`
    intro z hz
    obtain ⟨hzne, hzU⟩ := hz
    obtain ⟨-, hzB⟩ := hidx z hzU
    have hvne : v (idx z) z ≠ u z := fun hcon => hzne hcon
    exact Set.mem_iUnion.mpr ⟨idx z, hvne, hzB⟩
  · -- 可数多个零测集之并
    rw [measure_iUnion_null_iff]
    intro i
    rw [← Measure.restrict_apply' (hBo i).measurableSet]
    exact MeasureTheory.ae_iff.mp (lipOn_ae_eq_iff.mp (hae i))

/-! ## 8. 主定理：一般开集上的局部 Lipschitz 代表元 -/

set_option maxHeartbeats 4000000 in
/-- **主定理（局部层版）**：设 `U ⊆ ℝⁿ` 开，`u ∈ W^{1,∞}_{loc}(U)`
（局部层 `extMemWkpOnLoc ⊤ 1 U u`）。则存在 `u` 的局部弱导数族 `g = (Dᵢu)`（各在
`L^∞(U)` 内）与**同一个**函数 `vtilde : ℝⁿ → ℝ`，使

* `vtilde` 在 `U` 上局部 Lipschitz（`LocallyLipschitzOn U vtilde`）；
* `vtilde =ᵐ u` 于 `U`；
* 对每个凸开 `W` 满足 `closure W` 紧且 `closure W ⊆ U`，有
  `Lip(vtilde|_W) ≤ ∑ᵢ ‖Dᵢu‖_{L^∞(W)}`，其中 `L^∞` 范数取 `volume.restrict W`。

对应笔记 `\label{corollary:ch05-Lipschitz-W1infty}`、
`\label{corollary:ch05-Wkinfty代表元}`（`k = 1`）、
`\label{theorem:ch05-W1infty刻画}` 的 `(⟹)` 方向。

**注意**：这里用的是局部层 `extMemWkpOnLoc`，它才是笔记
`W^{1,∞}_{\mathrm{loc}}(U)` 的对应物（全空间层 `MemWkpOn` 严格更强）。 -/
theorem extMemWkpOnLoc_exists_lipschitzOn_rep {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : extMemWkpOnLoc ⊤ 1 U u) :
    ∃ (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (vtilde : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i, extHasWeakDerivOn u (g i) U i) ∧
      (∀ i, MemLp (g i) ⊤ (volume.restrict U)) ∧
      LocallyLipschitzOn U vtilde ∧
      vtilde =ᵐ[volume.restrict U] u ∧
      (∀ (W : Set (EuclideanSpace ℝ (Fin n))), IsOpen W → Convex ℝ W →
        IsCompact (closure W) → closure W ⊆ U →
        LipschitzOnWith
          (∑ i, ⟨(eLpNorm (g i) ⊤ (volume.restrict W)).toReal, ENNReal.toReal_nonneg⟩)
          vtilde W) := by
  classical
  -- (0) 取出各阶局部弱导数
  have hu0 : MemLp u ⊤ (volume.restrict U) := by
    obtain ⟨g, hg, hl⟩ := hu [] (by simp)
    rwa [show g = u from hg] at hl
  have hug : ∀ i : Fin n, ∃ g, extHasWeakDerivOn u g U i ∧ MemLp g ⊤ (volume.restrict U) := by
    intro i
    obtain ⟨g, hg, hl⟩ := hu [i] (by simp)
    obtain ⟨h, hh, hwg⟩ := hg
    exact ⟨g, hh ▸ hwg, hl⟩
  choose g hgweak hgmem using hug
  have huLI : LocallyIntegrableOn u U := ext_locallyIntegrableOn_of_memLp hu0 le_top
  have hgLI : ∀ i, LocallyIntegrableOn (g i) U := fun i =>
    ext_locallyIntegrableOn_of_memLp (hgmem i) le_top
  -- (1) 可数稠密集与覆盖球
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n))
  haveI : Countable ↥D := hDc.to_subtype
  have hDne : D.Nonempty := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (EuclideanSpace ℝ (Fin n)))
    have hx₀ : x₀ ∈ closure D := by rw [hDd.closure_eq]; trivial
    obtain ⟨q, hqD, -⟩ := Metric.mem_closure_iff.mp hx₀ 1 one_pos
    exact ⟨q, hqD⟩
  obtain ⟨q₀, hq₀⟩ := hDne
  haveI : Nonempty ↥D := ⟨⟨q₀, hq₀⟩⟩
  let c : ↥D × ℕ → EuclideanSpace ℝ (Fin n) := fun i => (i.1 : EuclideanSpace ℝ (Fin n))
  let r : ↥D × ℕ → ℝ := fun i => ((i.2 : ℝ) + 1)⁻¹
  have hrpos : ∀ i, 0 < r i := fun i => by positivity
  -- (2) 好球谓词
  let good : (↥D × ℕ) → Prop := fun i => Metric.closedBall (c i) (r i) ⊆ U
  -- (3) 覆盖性
  have hcover : ∀ x ∈ U, ∃ i : ↥D × ℕ, good i ∧ x ∈ Metric.ball (c i) (r i) := by
    intro x hx
    obtain ⟨ρ, hρ0, hρU⟩ := Metric.isOpen_iff.mp hUo x hx
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 4 / ρ < (m : ℝ) := exists_nat_gt (4 / ρ)
    have hmpos : (0 : ℝ) < (m : ℝ) := by
      have h4pos : (0 : ℝ) < 4 / ρ := by positivity
      linarith
    -- `(m+1)⁻¹ < ρ/4`
    have hrm : ((m : ℝ) + 1)⁻¹ < ρ / 4 := by
      have hmul : 4 < (m : ℝ) * ρ := by
        have h4 : 4 / ρ < (m : ℝ) := hm
        rw [div_lt_iff₀ hρ0] at h4
        linarith
      have key : ((m : ℝ))⁻¹ * 4 < ρ := by
        have hstep := mul_lt_mul_of_pos_left hmul (inv_pos.mpr hmpos)
        rwa [← mul_assoc, inv_mul_cancel₀ hmpos.ne', one_mul] at hstep
      have hinv : ((m : ℝ) + 1)⁻¹ ≤ ((m : ℝ))⁻¹ := inv_anti₀ hmpos (by linarith)
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      linarith
    -- 稠密性给出球心
    have hxcl : x ∈ closure (D : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [hDd.closure_eq]; trivial
    obtain ⟨q, hqD, hqx⟩ :=
      Metric.mem_closure_iff.mp hxcl (((m : ℝ) + 1)⁻¹ / 4) (by positivity)
    refine ⟨(⟨q, hqD⟩, m), ?_, ?_⟩
    · -- `closedBall q r ⊆ U`
      change Metric.closedBall q ((m : ℝ) + 1)⁻¹ ⊆ U
      intro z hz
      rw [Metric.mem_closedBall] at hz
      refine hρU ?_
      rw [Metric.mem_ball]
      have h2 : dist q x < ((m : ℝ) + 1)⁻¹ / 4 := by
        rw [dist_comm]; exact hqx
      have h3 : dist z x ≤ dist z q + dist q x := dist_triangle _ _ _
      linarith
    · -- `x ∈ ball q r`
      change x ∈ Metric.ball q ((m : ℝ) + 1)⁻¹
      rw [Metric.mem_ball]
      have hrp : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      linarith
  -- (4) 逐球的 Lipschitz 代表元（打包成 `ℝ≥0 × (ℝⁿ → ℝ)`，坏球取任意值）
  have hex : ∀ i : ↥D × ℕ, ∃ p : ℝ≥0 × (EuclideanSpace ℝ (Fin n) → ℝ),
      good i → LipschitzWith p.1 p.2 ∧
        p.2 =ᵐ[volume.restrict (Metric.ball (c i) (r i))] u := by
    intro i
    by_cases h : good i
    · obtain ⟨K, w, hwLip, hwae⟩ :=
        extMemWkpOnLoc_exists_lipschitz_rep_ball (n := n) hUo hu (hrpos i) h
      exact ⟨(K, w), fun _ => ⟨hwLip, hwae⟩⟩
    · exact ⟨(0, u), fun hh => absurd hh h⟩
  let K : (↥D × ℕ) → ℝ≥0 := fun i => (Classical.choose (hex i)).1
  let v : (↥D × ℕ) → EuclideanSpace ℝ (Fin n) → ℝ := fun i => (Classical.choose (hex i)).2
  have hKv : ∀ i, good i →
      LipschitzWith (K i) (v i) ∧ v i =ᵐ[volume.restrict (Metric.ball (c i) (r i))] u :=
    fun i h => Classical.choose_spec (hex i) h
  -- (5) 覆盖族：好球取球本身，坏球取空集
  let B : (↥D × ℕ) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun i => if good i then Metric.ball (c i) (r i) else ∅
  have hBg : ∀ i, good i → B i = Metric.ball (c i) (r i) := by
    intro i h
    change (if good i then Metric.ball (c i) (r i) else ∅) = Metric.ball (c i) (r i)
    exact ite_eq_left h
  have hBb : ∀ i, ¬ good i → B i = ∅ := by
    intro i h
    change (if good i then Metric.ball (c i) (r i) else ∅) = ∅
    exact ite_eq_right h
  have hBo : ∀ i, IsOpen (B i) := by
    intro i
    by_cases h : good i
    · rw [hBg i h]; exact Metric.isOpen_ball
    · rw [hBb i h]; exact isOpen_empty
  have hBU : ∀ i, B i ⊆ U := by
    intro i
    by_cases h : good i
    · rw [hBg i h]
      exact Metric.ball_subset_closedBall.trans h
    · rw [hBb i h]; exact Set.empty_subset _
  have hcoverB : ∀ x ∈ U, ∃ i : ↥D × ℕ, good i ∧ x ∈ B i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := hcover x hx
    exact ⟨i, hi, by rw [hBg i hi]; exact hxi⟩
  have haeB : ∀ i, v i =ᵐ[volume.restrict (B i)] u := by
    intro i
    by_cases h : good i
    · rw [hBg i h]
      exact (hKv i h).2
    · rw [hBb i h, Measure.restrict_empty, lipOn_ae_eq_iff]
      simp
  -- (6) 拼接
  obtain ⟨vtilde, hloc, hvtildeae⟩ :=
    ext_exists_locallyLipschitzOn_rep_of_cover (n := n) hUo B good hBo hBU hcoverB v
      (fun i h => ⟨K i, (hKv i h).1⟩) haeB
  refine ⟨g, vtilde, hgweak, hgmem, hloc, hvtildeae, ?_⟩
  -- (7) 凸紧包含集上的精确 Lipschitz 常数
  intro W hWo hWc hWk hWU
  have hWsub : W ⊆ U := subset_trans subset_closure hWU
  have hLW : ∀ i, ∀ᵐ x ∂(volume.restrict W),
      ‖g i x‖ ≤ ((⟨(eLpNorm (g i) ⊤ (volume.restrict W)).toReal,
        ENNReal.toReal_nonneg⟩ : ℝ≥0) : ℝ) := by
    intro i
    have hmono : MemLp (g i) ⊤ (volume.restrict W) :=
      MemLp.mono_measure (Measure.restrict_mono hWsub le_rfl) (hgmem i)
    simpa using lipRep_ae_le_toReal_eLpNorm_top hmono
  obtain ⟨vW, hvWlip, hvWae⟩ :=
    ext_exists_lipschitz_rep_of_convex
      (L := fun i => ⟨(eLpNorm (g i) ⊤ (volume.restrict W)).toReal, ENNReal.toReal_nonneg⟩)
      hUo hWo hWc hWk hWU huLI hgLI hgweak hLW
  -- `v_W` 与 `vtilde` 在 `W`（开集）上 a.e. 相等，故处处相等
  have haeW : vW =ᵐ[volume.restrict W] vtilde :=
    hvWae.trans (lipOn_ae_eq_restrict_mono hWsub hvtildeae).symm
  have hcontOn : ContinuousOn vtilde W := by
    have hloc' : LocallyLipschitzOn (closure W) vtilde := hloc.mono hWU
    obtain ⟨K', hK'⟩ := hloc'.exists_lipschitzOnWith_of_compact hWk
    exact hK'.continuousOn.mono subset_closure
  have heqOn : Set.EqOn vW vtilde W :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq haeW hWo hvWlip.continuous.continuousOn hcontOn
  intro y hy z hz
  rw [← heqOn hy, ← heqOn hz]
  exact hvWlip y z

/-! ## 9. `theorem:ch05-W1infty刻画` 的 `(⟹)` 方向 -/

/-- **`\label{theorem:ch05-W1infty刻画}` 的 `(⟹)` 方向**：
`u ∈ W^{1,∞}_{loc}(U)`（局部层 `extMemWkpOnLoc ⊤ 1 U u`）蕴含 `u` 有局部 Lipschitz 的
代表元，且在每个凸 `W ⊂⊂ U` 上 Lipschitz 常数不超过各坐标弱导数的 `L^∞(W)` 范数之和。

这是 `extMemWkpOnLoc_exists_lipschitzOn_rep` 的直接改写，把弱导数族隐藏掉以突出结论。 -/
theorem extMemWkpOnLoc_locallyLipschitzOn_rep {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : extMemWkpOnLoc ⊤ 1 U u) :
    ∃ vtilde : EuclideanSpace ℝ (Fin n) → ℝ,
      LocallyLipschitzOn U vtilde ∧ vtilde =ᵐ[volume.restrict U] u ∧
      (∀ (W : Set (EuclideanSpace ℝ (Fin n))), IsOpen W → Convex ℝ W →
        IsCompact (closure W) → closure W ⊆ U → ∃ K : ℝ≥0, LipschitzOnWith K vtilde W) := by
  obtain ⟨g, vtilde, -, -, hloc, hae, hW⟩ :=
    extMemWkpOnLoc_exists_lipschitzOn_rep (n := n) hUo hu
  exact ⟨vtilde, hloc, hae, fun W hWo hWc hWk hWU => ⟨_, hW W hWo hWc hWk hWU⟩⟩

end LeanProject.PDE
