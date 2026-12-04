import Mathlib
import MathNote.PDE.TimeCalculus.H1ZeroTriple
import MathNote.PDE.TimeCalculus.HmSpace

/-!
# `H^m_0(Ω)` 的闭性与 `L²` 嵌入的单射性（任意阶 `m`）

本文件补齐 `HmSpace.lean` 文末列出的第 1、2 项缺口：

1. **闭性**：`hmzSub Ω m = range (hmzImgLinear Ω m)` 在
   `HmHilb Ω m = PiLp 2 (↥(listsUpTo m) → L²(Ω))` 中闭，等价地 `H^m_0(Ω)` 在
   `H^m` 范数下完备（`hmz_isClosed_sub`、`hmzSub_eq_closedSub`、`hmzSub_completeSpace`）；
2. **`L²` 嵌入的单射性**：`hmzClosedToL2` 的核为零
   （`hmzClosedToL2_injective`、`hmzClosedToL2_eq_zero_iff`），即 `H^m_0(Ω)` 作为
   `L²(Ω)` 的子空间非退化——Gelfand 三元组 `H^m_0 ⊂ L² ⊂ (H^m_0)*` 的第二个嵌入。

## 路线（第 1 项）

`MemWkp0On` 自带试验函数逼近列，故 `hmzSub Ω m ⊆ closure (试验函数的像)`
（`hmz_mem_closure_testImage`）。于是只需证「试验函数像的极限仍在像中」
（`hmz_exists_memWkp0On_img_eq`），不需要 `h1z_isClosed_range` 那样的对角线选列
（那是为了处理任意 `H^1_0` 元素的逼近列；这里逼近列由 `MemWkp0On` 直接给出）。
主引理的技术核心是 `hmz_exists_global_limit`：支撑含于 `Ω` 使 `restrict Ω` 与
`volume` 下的 `eLpNorm` 相同，故 `L²(Ω)` 的收敛等价于 `L²(ℝⁿ)` 的收敛，
再用 `h1z_hasWeakDeriv_of_tendsto` 逐多指标归纳出弱导数相容性。

## 路线（第 2 项）

由第 1 项把闭包元素写成 `hmzImgFun U`（主引理同时给出 `U` 在 `Ωᶜ` 上 `a.e.` 为零）。
零阶 `L²` 类为零给 `U` 在 `Ω` 上 `a.e.` 为零，故 `U` 整体 `a.e.` 为零；再由弱导数
唯一性（`hmz_hasWeakDerivMulti_ae_eq_zero`）得全部 `D^αU =ᵐ 0`，故像为零
（`hmz_img_eq_zero_of_ae_zero`）。

## 状态

零 `sorry`、零 `axiom`；`lake build MathNote.PDE.Chapter5` 通过。
-/

set_option maxHeartbeats 2000000

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-! ## 九、`eLpNorm` 与 `toLp` 的收敛工具 -/

/-- `ℝ≥0∞` 值的 `eLpNorm` 收敛到零推出其 `ℝ` 值版本收敛到零。 -/
theorem hmz_tendsto_toReal_of_tendsto_eLpNorm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} {p : ℝ≥0∞}
    (h : Tendsto (fun k => eLpNorm (f k) p μ) atTop (𝓝 0)) :
    Tendsto (fun k => (eLpNorm (f k) p μ).toReal) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hev : ∀ᶠ k in atTop, eLpNorm (f k) p μ < ENNReal.ofReal ε :=
    (tendsto_order.1 h).2 _ hε'
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  calc (eLpNorm (f k) p μ).toReal < (ENNReal.ofReal ε).toReal :=
        (ENNReal.toReal_lt_toReal (ne_top_of_lt (hN k hk)) ENNReal.ofReal_ne_top).mpr (hN k hk)
    _ = ε := ENNReal.toReal_ofReal (le_of_lt hε)

/-- `eLpNorm (f k - g) → 0` 推出 `⟦f k⟧ → ⟦g⟧`（`toLp` 层的收敛）。 -/
theorem hmz_tendsto_toLp_of_tendsto_eLpNorm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ k, MemLp (f k) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun k => eLpNorm (f k - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => (hf k).toLp (f k)) atTop (𝓝 (hg.toLp g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun k => (eLpNorm (f k - g) 2 μ).toReal) atTop (𝓝 0) :=
    hmz_tendsto_toReal_of_tendsto_eLpNorm h
  refine h2.congr' (Eventually.of_forall (fun k => ?_))
  exact h1z_toReal_eLpNorm_sub_toLp (hf k) hg

/-! ## 十、试验函数的迭代导数层 -/

/-- 迭代导数的拓扑支撑含于原函数的拓扑支撑。 -/
theorem hmz_tsupport_iterDeriv_subset {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (α : MultiIndex n) : tsupport (iterDeriv u α) ⊆ tsupport u := by
  induction α with
  | nil => simp
  | cons i is ih =>
      rw [iterDeriv_cons]
      exact (tsupport_fderiv_apply_subset (𝕜 := ℝ) (EuclideanSpace.single i 1)).trans ih

/-- 试验函数的迭代导数在 `Ω` 外为零。 -/
theorem hmz_support_iterDeriv_subset {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (h : TestFunction Ω ψ) (α : MultiIndex n) :
    Function.support (iterDeriv ψ α) ⊆ Ω :=
  (subset_tsupport _).trans ((hmz_tsupport_iterDeriv_subset α).trans h.tsupport_subset)

/-- 试验函数的迭代导数属于整体 `L²(ℝⁿ)`（连续 + 紧支撑 + 有界）。 -/
theorem hmz_memLp_iterDeriv_testFunction {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (h : TestFunction Ω ψ) (α : MultiIndex n) :
    MemLp (iterDeriv ψ α) 2 volume := by
  have hc : Continuous (iterDeriv ψ α) := (contDiff_iterDeriv h.contDiff α).continuous
  obtain ⟨C, hC⟩ :=
    (hasCompactSupport_iterDeriv h.hasCompactSupport α).exists_bound_of_continuous hc
  exact memLp_of_bounded_of_hasCompactSupport (le_trans (norm_nonneg _) (hC 0))
    hc.aestronglyMeasurable hC (hasCompactSupport_iterDeriv h.hasCompactSupport α)

/-- 试验函数的迭代导数属于 `L²(Ω)`（`volume.restrict Ω` 版本）。 -/
theorem hmz_memLp_iterDeriv_testFunction_restrict {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (h : TestFunction Ω ψ) (α : MultiIndex n) :
    MemLp (iterDeriv ψ α) 2 (volume.restrict Ω) :=
  (hmz_memLp_iterDeriv_testFunction h α).mono_measure (Measure.restrict_le_self (s := Ω))

/-- 两个试验函数的迭代导数之差：`eLpNorm` 在 `volume.restrict Ω` 与 `volume` 下相同。 -/
theorem hmz_eLpNorm_iterDeriv_sub_restrict_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h₁ : TestFunction Ω ψ₁)
    (h₂ : TestFunction Ω ψ₂) (α : MultiIndex n) (p : ℝ≥0∞) :
    eLpNorm (iterDeriv ψ₁ α - iterDeriv ψ₂ α) p (volume.restrict Ω)
      = eLpNorm (iterDeriv ψ₁ α - iterDeriv ψ₂ α) p volume := by
  have hc : Continuous (iterDeriv ψ₁ α - iterDeriv ψ₂ α) :=
    (contDiff_iterDeriv h₁.contDiff α).continuous.sub
      (contDiff_iterDeriv h₂.contDiff α).continuous
  refine h1z_eLpNorm_restrict_eq_of_support_subset hc ?_ p
  intro y hy
  by_contra hyΩ
  apply hy
  have h1 : iterDeriv ψ₁ α y = 0 := by
    by_contra hne
    exact hyΩ (hmz_support_iterDeriv_subset h₁ α hne)
  have h2 : iterDeriv ψ₂ α y = 0 := by
    by_contra hne
    exact hyΩ (hmz_support_iterDeriv_subset h₂ α hne)
  simp only [Pi.sub_apply, h1, h2, sub_self]

/-- 试验函数的迭代导数在 `Ωᶜ` 上 `a.e.` 为零。 -/
theorem hmz_ae_eq_zero_iterDeriv_testFunction {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (h : TestFunction Ω ψ) (α : MultiIndex n) :
    iterDeriv ψ α =ᵐ[volume.restrict Ωᶜ] 0 := by
  rw [Filter.EventuallyEq, ae_iff]
  simp only [Pi.zero_apply]
  have hsupp : MeasurableSet (Function.support (iterDeriv ψ α)) :=
    (contDiff_iterDeriv h.contDiff α).continuous.isOpen_support.measurableSet
  rw [show {x : EuclideanSpace ℝ (Fin n) | ¬iterDeriv ψ α x = 0}
      = Function.support (iterDeriv ψ α) from rfl, Measure.restrict_apply hsupp]
  have hempty : Function.support (iterDeriv ψ α) ∩ Ωᶜ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hx, hx'⟩
    exact hx' (hmz_support_iterDeriv_subset h α hx)
  rw [hempty, measure_empty]

/-- 试验函数在坐标 `α` 处的 `hmzDerivLp` 就是 `iterDeriv ψ α` 的 `L²(Ω)` 类。 -/
theorem hmzDerivLp_testFunction {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (h : TestFunction Ω ψ)
    (α : ↥(listsUpTo (n := n) m)) :
    hmzDerivLp Ω (memWkp0On_of_testFunction h) α
      = (hmz_memLp_iterDeriv_testFunction_restrict h α.1).toLp (iterDeriv ψ α.1) := by
  refine MemLp.toLp_congr _ _ (ae_restrict_of_ae ?_)
  exact HasWeakDerivMulti.ae_eq
    (Classical.choose_spec ((memWkp0On_of_testFunction h).toMemWkpOn α.1
      (mem_listsUpTo.mp α.2))).1
    (hasWeakDerivMulti_iterDeriv h.contDiff α.1)

/-! ## 十一、`PiLp` 层的收敛判据 -/

/-- `PiLp 2` 的范数被各坐标范数之和控制。 -/
theorem hmz_norm_piLp_le_sum {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : PiLp 2 E) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  rw [PiLp.norm_eq_of_L2]
  have hnn : ∀ i, 0 ≤ ‖x i‖ := fun i => norm_nonneg _
  have hsq : (∑ i, ‖x i‖) ^ 2 = ∑ i, ∑ j, ‖x i‖ * ‖x j‖ := by
    rw [sq, Finset.sum_mul_sum]
  calc Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ Real.sqrt ((∑ i, ‖x i‖) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [hsq]
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [pow_two]
        exact Finset.single_le_sum (f := fun j => ‖x i‖ * ‖x j‖)
          (fun j _ => mul_nonneg (hnn i) (hnn j)) (Finset.mem_univ i)
    _ = ∑ i, ‖x i‖ := Real.sqrt_sq (Finset.sum_nonneg (fun i _ => hnn i))

/-- `PiLp` 空间的逐坐标收敛蕴含整体收敛（有限索引集）。 -/
theorem hmz_tendsto_piLp_of_coord {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {F : ℕ → PiLp 2 E} {x : PiLp 2 E}
    (h : ∀ i, Tendsto (fun k => F k i) atTop (𝓝 (x i))) :
    Tendsto F atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Tendsto (fun k => ∑ i, ‖F k i - x i‖) atTop (𝓝 0) := by
    have h' := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => (tendsto_iff_norm_sub_tendsto_zero).mp (h i))
    simpa using h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun k => norm_nonneg _) (fun k => ?_)
  have h1 : ‖F k - x‖ ≤ ∑ i, ‖(F k - x) i‖ := hmz_norm_piLp_le_sum (F k - x)
  simpa [PiLp.sub_apply] using h1

/-! ## 十二、试验函数列的整体 `L²(ℝⁿ)` 极限 -/

/-- **整体 `L²` 极限**：试验函数列的某个迭代导数在 `L²(Ω)` 中收敛时，
它在整体 `L²(ℝⁿ)` 中也收敛，且极限在 `Ωᶜ` 上 `a.e.` 为零。 -/
theorem hmz_exists_global_limit {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ∀ k, TestFunction Ω (ψ k))
    (α : MultiIndex n) {y : L2 Ω}
    (hy : Tendsto (fun k => (hmz_memLp_iterDeriv_testFunction_restrict (hψ k) α).toLp
      (iterDeriv (ψ k) α)) atTop (𝓝 y)) :
    ∃ G : Lp ℝ 2 volume,
      Tendsto (fun k => eLpNorm (iterDeriv (ψ k) α - (G : EuclideanSpace ℝ (Fin n) → ℝ))
        2 volume) atTop (𝓝 0) ∧
      Tendsto (fun k => (eLpNorm (iterDeriv (ψ k) α - (G : EuclideanSpace ℝ (Fin n) → ℝ))
        2 volume).toReal) atTop (𝓝 0) ∧
      (G : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ωᶜ] 0 := by
  classical
  set F : ℕ → Lp ℝ 2 volume :=
    fun k => (hmz_memLp_iterDeriv_testFunction (hψ k) α).toLp (iterDeriv (ψ k) α) with hFdef
  have hFk : ∀ k, F k = (hmz_memLp_iterDeriv_testFunction (hψ k) α).toLp (iterDeriv (ψ k) α) :=
    fun k => congrFun hFdef.symm k
  have hdiff : ∀ m l, ‖F m - F l‖
      = ‖(hmz_memLp_iterDeriv_testFunction_restrict (hψ m) α).toLp (iterDeriv (ψ m) α)
          - (hmz_memLp_iterDeriv_testFunction_restrict (hψ l) α).toLp (iterDeriv (ψ l) α)‖ := by
    intro m l
    have hvol : ‖F m - F l‖
        = (eLpNorm (iterDeriv (ψ m) α - iterDeriv (ψ l) α) 2 volume).toReal := by
      rw [hFk m, hFk l, ← MemLp.toLp_sub (hmz_memLp_iterDeriv_testFunction (hψ m) α)
        (hmz_memLp_iterDeriv_testFunction (hψ l) α), Lp.norm_toLp]
    have hres : ‖(hmz_memLp_iterDeriv_testFunction_restrict (hψ m) α).toLp (iterDeriv (ψ m) α)
          - (hmz_memLp_iterDeriv_testFunction_restrict (hψ l) α).toLp (iterDeriv (ψ l) α)‖
        = (eLpNorm (iterDeriv (ψ m) α - iterDeriv (ψ l) α) 2 (volume.restrict Ω)).toReal := by
      rw [← MemLp.toLp_sub (hmz_memLp_iterDeriv_testFunction_restrict (hψ m) α)
        (hmz_memLp_iterDeriv_testFunction_restrict (hψ l) α), Lp.norm_toLp]
    rw [hvol, hres, hmz_eLpNorm_iterDeriv_sub_restrict_eq (hψ m) (hψ l) α 2]
  have hcauchy : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hy.cauchySeq ε hε
    refine ⟨N, fun m hm l hl => ?_⟩
    simp only [dist_eq_norm] at hN ⊢
    rw [hdiff m l]
    exact hN m hm l hl
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- 整体 `toReal` 收敛
  have hGtoReal : Tendsto (fun k => (eLpNorm (iterDeriv (ψ k) α
      - (G : EuclideanSpace ℝ (Fin n) → ℝ)) 2 volume).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => ‖F k - G‖) atTop (𝓝 0) :=
      (tendsto_iff_norm_sub_tendsto_zero).mp hG
    refine h1.congr' (Eventually.of_forall (fun k => ?_))
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (F k) G, MemLp.coeFn_toLp
      (hmz_memLp_iterDeriv_testFunction (hψ k) α)] with x hx hx2
    rw [hx, Pi.sub_apply, hFk k]
    exact congrArg (fun t => t - (G : EuclideanSpace ℝ (Fin n) → ℝ) x) hx2
  -- 整体 `ℝ≥0∞` 收敛
  have hGenn : Tendsto (fun k => eLpNorm (iterDeriv (ψ k) α
      - (G : EuclideanSpace ℝ (Fin n) → ℝ)) 2 volume) atTop (𝓝 0) := by
    have hfin : ∀ k, eLpNorm (iterDeriv (ψ k) α
        - (G : EuclideanSpace ℝ (Fin n) → ℝ)) 2 volume ≠ ⊤ :=
      fun k => (MemLp.eLpNorm_lt_top ((hmz_memLp_iterDeriv_testFunction (hψ k) α).sub
        (Lp.memLp G))).ne
    have h1 : Tendsto (fun k => ENNReal.ofReal (eLpNorm (iterDeriv (ψ k) α
        - (G : EuclideanSpace ℝ (Fin n) → ℝ)) 2 volume).toReal) atTop (𝓝 0) := by
      have hc := ENNReal.continuous_ofReal.tendsto (0 : ℝ)
      simpa [Function.comp_def] using hc.comp hGtoReal
    refine h1.congr' (Eventually.of_forall (fun k => ?_))
    exact ENNReal.ofReal_toReal (hfin k)
  -- `Ωᶜ` 上的 `a.e.` 零
  have hGout : (G : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ωᶜ] 0 := by
    have hbound : ∀ k, eLpNorm (G : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict Ωᶜ)
        ≤ eLpNorm (iterDeriv (ψ k) α - (G : EuclideanSpace ℝ (Fin n) → ℝ)) 2 volume := by
      intro k
      have hzero : eLpNorm (iterDeriv (ψ k) α) 2 (volume.restrict Ωᶜ) = 0 := by
        rw [eLpNorm_congr_ae (hmz_ae_eq_zero_iterDeriv_testFunction (hψ k) α), eLpNorm_zero]
      have hdecomp : (G : EuclideanSpace ℝ (Fin n) → ℝ)
          = ((G : EuclideanSpace ℝ (Fin n) → ℝ) - iterDeriv (ψ k) α) + iterDeriv (ψ k) α := by
        funext x
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      have hstep1 : eLpNorm (G : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict Ωᶜ)
          = eLpNorm (((G : EuclideanSpace ℝ (Fin n) → ℝ) - iterDeriv (ψ k) α)
              + iterDeriv (ψ k) α) 2 (volume.restrict Ωᶜ) :=
        congrArg (fun f => eLpNorm f 2 (volume.restrict Ωᶜ)) hdecomp
      calc eLpNorm (G : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict Ωᶜ)
          = eLpNorm (((G : EuclideanSpace ℝ (Fin n) → ℝ) - iterDeriv (ψ k) α)
              + iterDeriv (ψ k) α) 2 (volume.restrict Ωᶜ) := hstep1
        _ ≤ eLpNorm ((G : EuclideanSpace ℝ (Fin n) → ℝ) - iterDeriv (ψ k) α) 2
              (volume.restrict Ωᶜ) + eLpNorm (iterDeriv (ψ k) α) 2 (volume.restrict Ωᶜ) :=
              eLpNorm_add_le (p := 2) (by norm_num)
        _ = eLpNorm ((G : EuclideanSpace ℝ (Fin n) → ℝ) - iterDeriv (ψ k) α) 2
              (volume.restrict Ωᶜ) := by rw [hzero, add_zero]
        _ ≤ eLpNorm ((G : EuclideanSpace ℝ (Fin n) → ℝ) - iterDeriv (ψ k) α) 2 volume :=
              eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = eLpNorm (iterDeriv (ψ k) α - (G : EuclideanSpace ℝ (Fin n) → ℝ)) 2 volume := by
              rw [show ((G : EuclideanSpace ℝ (Fin n) → ℝ) - iterDeriv (ψ k) α)
                  = -(iterDeriv (ψ k) α - (G : EuclideanSpace ℝ (Fin n) → ℝ)) by
                    funext x
                    simp only [Pi.sub_apply, Pi.neg_apply]
                    ring,
                eLpNorm_neg]
    have hle : eLpNorm (G : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict Ωᶜ) ≤ 0 :=
      ge_of_tendsto hGenn (Eventually.of_forall hbound)
    have hzero : eLpNorm (G : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict Ωᶜ) = 0 :=
      le_antisymm hle bot_le
    rw [eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)] at hzero
    exact hzero
  exact ⟨G, hGenn, hGtoReal, hGout⟩

/-! ## 十三、主引理：试验函数像的极限仍在 `H^m_0(Ω)` 的像中 -/

set_option maxHeartbeats 3000000 in
/-- **主引理**：若一列试验函数的 `hmzImgFun` 像收敛到 `x`，则 `x` 仍是某个
`MemWkp0On 2 m Ω` 成员的像，且该成员在 `Ωᶜ` 上 `a.e.` 为零。 -/
theorem hmz_exists_memWkp0On_img_eq {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ∀ k, TestFunction Ω (ψ k))
    {x : HmHilb Ω m}
    (hx : Tendsto (fun k => hmzImgFun Ω m (ψ k) (memWkp0On_of_testFunction (hψ k)))
      atTop (𝓝 x)) :
    ∃ U : EuclideanSpace ℝ (Fin n) → ℝ, U =ᵐ[volume.restrict Ωᶜ] 0 ∧
      ∃ hU : MemWkp0On 2 m Ω U, hmzImgFun Ω m U hU = x := by
  classical
  -- 逐坐标的 `L²(Ω)` 收敛
  have hcoord : ∀ α : ↥(listsUpTo (n := n) m),
      Tendsto (fun k => (hmz_memLp_iterDeriv_testFunction_restrict (hψ k) α.1).toLp
        (iterDeriv (ψ k) α.1)) atTop (𝓝 (x α)) := by
    intro α
    have hproj : Tendsto (fun k => hmzImgFun Ω m (ψ k) (memWkp0On_of_testFunction (hψ k)) α)
        atTop (𝓝 (x α)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm : Tendsto (fun k =>
          ‖hmzImgFun Ω m (ψ k) (memWkp0On_of_testFunction (hψ k)) - x‖) atTop (𝓝 0) :=
        (tendsto_iff_norm_sub_tendsto_zero).mp hx
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm
        (fun k => norm_nonneg _) (fun k => ?_)
      rw [← PiLp.sub_apply]
      exact PiLp.norm_apply_le _ α
    exact hproj.congr' (Eventually.of_forall (fun k =>
      (hmzImgFun_apply _ α).trans (hmzDerivLp_testFunction (hψ k) α)))
  -- 每个坐标的整体 `L²` 极限
  choose G hGenn hGtoReal hGout using fun α : ↥(listsUpTo (n := n) m) =>
    hmz_exists_global_limit hψ α.1 (hcoord α)
  -- 极限函数
  set U : EuclideanSpace ℝ (Fin n) → ℝ := (G (hmzNilIdx m) : EuclideanSpace ℝ (Fin n) → ℝ)
    with hUdef
  have hmemG : ∀ α : ↥(listsUpTo (n := n) m),
      MemLp (G α : EuclideanSpace ℝ (Fin n) → ℝ) 2 volume := fun α => Lp.memLp (G α)
  have hmemGr : ∀ α : ↥(listsUpTo (n := n) m),
      MemLp (G α : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict Ω) :=
    fun α => (hmemG α).mono_measure (Measure.restrict_le_self (s := Ω))
  -- 弱导数相容性（对多指标归纳）
  have hweak : ∀ (is : MultiIndex n) (his : is.length ≤ m),
      HasWeakDerivMulti U is (G ⟨is, mem_listsUpTo.mpr his⟩ : EuclideanSpace ℝ (Fin n) → ℝ) := by
    intro is
    induction is with
    | nil =>
        intro his
        show (G ⟨[], mem_listsUpTo.mpr his⟩ : EuclideanSpace ℝ (Fin n) → ℝ) = U
        have hidx : (⟨[], mem_listsUpTo.mpr his⟩ : ↥(listsUpTo (n := n) m)) = hmzNilIdx m :=
          Subtype.ext rfl
        rw [hidx, hUdef]
    | cons i is ih =>
        intro his
        have his' : is.length ≤ m := by
          simp only [List.length_cons] at his
          omega
        refine ⟨(G ⟨is, mem_listsUpTo.mpr his'⟩ : EuclideanSpace ℝ (Fin n) → ℝ), ih his', ?_⟩
        refine h1z_hasWeakDeriv_of_tendsto (i := i)
          (u := fun k => iterDeriv (ψ k) is) (g := fun k => iterDeriv (ψ k) (i :: is))
          (U := (G ⟨is, mem_listsUpTo.mpr his'⟩ : EuclideanSpace ℝ (Fin n) → ℝ))
          (G := (G ⟨i :: is, mem_listsUpTo.mpr his⟩ : EuclideanSpace ℝ (Fin n) → ℝ))
          ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro k
          obtain ⟨h, hh, hg⟩ := hasWeakDerivMulti_iterDeriv (hψ k).contDiff (i :: is)
          have hae : h =ᵐ[volume] iterDeriv (ψ k) is :=
            HasWeakDerivMulti.ae_eq hh (hasWeakDerivMulti_iterDeriv (hψ k).contDiff is)
          exact hg.congr hae (EventuallyEq.refl _ _)
        · exact fun k => hmz_memLp_iterDeriv_testFunction (hψ k) is
        · exact fun k => hmz_memLp_iterDeriv_testFunction (hψ k) (i :: is)
        · exact hmemG ⟨is, mem_listsUpTo.mpr his'⟩
        · exact hmemG ⟨i :: is, mem_listsUpTo.mpr his⟩
        · exact hGtoReal ⟨is, mem_listsUpTo.mpr his'⟩
        · exact hGtoReal ⟨i :: is, mem_listsUpTo.mpr his⟩
  -- 子类型版本
  have hweakS : ∀ α : ↥(listsUpTo (n := n) m),
      HasWeakDerivMulti U α.1 (G α : EuclideanSpace ℝ (Fin n) → ℝ) := by
    intro α
    have hidx : (⟨α.1, mem_listsUpTo.mpr (mem_listsUpTo.mp α.2)⟩ : ↥(listsUpTo (n := n) m)) = α :=
      Subtype.ext rfl
    rw [← hidx]
    exact hweak α.1 (mem_listsUpTo.mp α.2)
  -- `U ∈ W^{m,2}_0`
  have hU_mem : MemWkpOn 2 m Ω U := by
    intro is his
    exact ⟨(G ⟨is, mem_listsUpTo.mpr his⟩ : EuclideanSpace ℝ (Fin n) → ℝ), hweak is his,
      hmemGr ⟨is, mem_listsUpTo.mpr his⟩⟩
  have hU_wkp0 : MemWkp0On 2 m Ω U := by
    refine ⟨hU_mem, ψ, hψ, fun is his => ?_⟩
    refine ⟨(G ⟨is, mem_listsUpTo.mpr his⟩ : EuclideanSpace ℝ (Fin n) → ℝ), hweak is his, ?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hGenn ⟨is, mem_listsUpTo.mpr his⟩) (fun k => bot_le)
      (fun k => eLpNorm_mono_measure _ Measure.restrict_le_self)
  refine ⟨U, ?_, hU_wkp0, ?_⟩
  · rw [hUdef]
    exact hGout (hmzNilIdx m)
  -- 像相等
  refine PiLp.ext (fun α => ?_)
  have heq : (hmemGr α).toLp (G α : EuclideanSpace ℝ (Fin n) → ℝ) = x α := by
    have hlim : Tendsto (fun k => (hmz_memLp_iterDeriv_testFunction_restrict (hψ k) α.1).toLp
        (iterDeriv (ψ k) α.1)) atTop (𝓝 ((hmemGr α).toLp (G α : EuclideanSpace ℝ (Fin n) → ℝ))) := by
      refine hmz_tendsto_toLp_of_tendsto_eLpNorm
        (fun k => hmz_memLp_iterDeriv_testFunction_restrict (hψ k) α.1) (hmemGr α) ?_
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hGenn α)
        (fun k => bot_le) (fun k => eLpNorm_mono_measure _ Measure.restrict_le_self)
    exact tendsto_nhds_unique hlim (hcoord α)
  rw [hmzImgFun_apply]
  have hderivLp : hmzDerivLp Ω hU_wkp0 α = (hmemGr α).toLp (G α : EuclideanSpace ℝ (Fin n) → ℝ) := by
    refine MemLp.toLp_congr _ _ (ae_restrict_of_ae ?_)
    exact HasWeakDerivMulti.ae_eq
      (Classical.choose_spec (hU_wkp0.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).1 (hweakS α)
  rw [hderivLp, heq]

/-! ## 十四、试验函数的像在 `hmzSub` 中稠密 -/

/-- 试验函数的像集（`H^m_0(Ω)` 的像在 `HmHilb` 中的「试验函数部分」）。 -/
def hmzTestImage (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) : Set (HmHilb Ω m) :=
  {y | ∃ (ψ : EuclideanSpace ℝ (Fin n) → ℝ), ∃ hψ : TestFunction Ω ψ,
    hmzImgFun Ω m ψ (memWkp0On_of_testFunction hψ) = y}

/-- **稠密性**：`H^m_0(Ω)` 的像含于试验函数像的闭包。

由 `MemWkp0On` 定义中的逼近列：每个 `D^α u` 在 `L²(Ω)` 中收敛，
`hmzDerivLp` 取的代表与 `iterDeriv uₘ α` 的 `L²` 类相同，故 `hmzImgFun` 也收敛。 -/
theorem hmz_mem_closure_testImage {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {y : HmHilb Ω m} (hy : y ∈ hmzSub Ω m) : y ∈ closure (hmzTestImage Ω m) := by
  classical
  obtain ⟨p, rfl⟩ := hmzSub_mem_iff.mp hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨-, uₘ, huₘ, hder⟩ := p.2
  -- 每个坐标的收敛（弱导数代表用 `MemWkp0On` 中 `Classical.choose` 的那一个）
  have hcoord : ∀ α : ↥(listsUpTo (n := n) m),
      Tendsto (fun j => (hmz_memLp_iterDeriv_testFunction_restrict (huₘ j) α.1).toLp
        (iterDeriv (uₘ j) α.1)) atTop (𝓝 (hmzDerivLp Ω p.2 α)) := by
    intro α
    obtain ⟨g', hg', hgt⟩ := hder α.1 (mem_listsUpTo.mp α.2)
    have hspec := Classical.choose_spec (p.2.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))
    have hae : g' =ᵐ[volume]
        Classical.choose (p.2.toMemWkpOn α.1 (mem_listsUpTo.mp α.2)) :=
      HasWeakDerivMulti.ae_eq hg' hspec.1
    have hconv : Tendsto (fun j => eLpNorm (iterDeriv (uₘ j) α.1
        - Classical.choose (p.2.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))) 2
        (volume.restrict Ω)) atTop (𝓝 0) := by
      refine hgt.congr' (Eventually.of_forall (fun j => ?_))
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_of_ae hae] with x hx
      simp only [Pi.sub_apply, hx]
    exact hmz_tendsto_toLp_of_tendsto_eLpNorm
      (fun j => hmz_memLp_iterDeriv_testFunction_restrict (huₘ j) α.1) hspec.2 hconv
  have hlim : Tendsto (fun j => hmzImgFun Ω m (uₘ j) (memWkp0On_of_testFunction (huₘ j)))
      atTop (𝓝 (hmzImgFun Ω m p.1 p.2)) := by
    refine hmz_tendsto_piLp_of_coord (fun α => ?_)
    refine (hcoord α).congr' (Eventually.of_forall (fun j => ?_))
    exact ((hmzImgFun_apply _ α).trans (hmzDerivLp_testFunction (huₘ j) α)).symm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  exact ⟨hmzImgFun Ω m (uₘ N) (memWkp0On_of_testFunction (huₘ N)),
    ⟨uₘ N, huₘ N, rfl⟩, by rw [dist_comm]; exact hN N le_rfl⟩

/-! ## 十五、闭性与完备性 -/

/-- **闭性的核心**：`hmzClosedSub Ω m ≤ hmzSub Ω m`。

取闭包中的点，用稠密性换成试验函数像的极限，再用主引理。 -/
theorem hmz_closedSub_le_sub (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    hmzClosedSub Ω m ≤ hmzSub Ω m := by
  intro x hx
  have hx' : x ∈ closure ((hmzSub Ω m : Submodule ℝ (HmHilb Ω m)) : Set (HmHilb Ω m)) := hx
  have hx'' : x ∈ closure (hmzTestImage Ω m) :=
    closure_minimal (fun y hy => hmz_mem_closure_testImage hy) isClosed_closure hx'
  have hδ : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hseq : ∀ k : ℕ, ∃ y ∈ hmzTestImage Ω m, dist x y < ((k : ℝ) + 1)⁻¹ :=
    fun k => Metric.mem_closure_iff.1 hx'' _ (by positivity)
  choose y hy hdist using hseq
  choose ψ hψ hyeq using fun k => hy k
  have hconv : Tendsto (fun k => hmzImgFun Ω m (ψ k) (memWkp0On_of_testFunction (hψ k)))
      atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
      (fun k => norm_nonneg _) (fun k => ?_)
    rw [← dist_eq_norm, hyeq k, dist_comm]
    exact le_of_lt (hdist k)
  obtain ⟨U, -, hU, himg⟩ := hmz_exists_memWkp0On_img_eq hψ hconv
  rw [← himg]
  exact hmzSub_mem_iff.mpr ⟨⟨U, hU⟩, rfl⟩

/-- **`hmzSub Ω m` 是闭子模**：`H^m_0(Ω)` 在 `H^m` 范数下完备。 -/
theorem hmz_isClosed_sub (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    IsClosed (hmzSub Ω m : Set (HmHilb Ω m)) := by
  have heq : hmzSub Ω m = hmzClosedSub Ω m :=
    le_antisymm (hmzSub_le_closedSub Ω m) (hmz_closedSub_le_sub Ω m)
  rw [heq]
  exact hmzClosedSub_isClosed Ω m

/-- **闭包等于像本身**：`HmZeroHilb Ω m = HmZeroSpace Ω m`。 -/
theorem hmzSub_eq_closedSub (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    hmzSub Ω m = hmzClosedSub Ω m :=
  le_antisymm (hmzSub_le_closedSub Ω m) (hmz_closedSub_le_sub Ω m)

/-- **完备性**：`HmZeroSpace Ω m`（真正模去 `a.e.` 等价的 `H^m_0(Ω)`）完备。 -/
instance hmzSub_completeSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    CompleteSpace (HmZeroSpace Ω m) :=
  IsComplete.completeSpace_coe (hmz_isClosed_sub Ω m).isComplete

example (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) : IsClosed (hmzSub Ω m : Set (HmHilb Ω m)) :=
  hmz_isClosed_sub Ω m

/-! ## 十六、`H^m_0(Ω) → L²(Ω)` 的单射性

`hmzClosedToL2` 取零阶坐标。单射性等价于：闭包中零阶 `L²` 类为零的元素必为零。
证明用主引理把元素写成 `hmzImgFun U`，其中 `U` 在 `Ωᶜ` 上 `a.e.` 为零；
零阶类为零给出 `U` 在 `Ω` 上 `a.e.` 为零，故 `U` 整体 `a.e.` 为零；
再由弱导数唯一性得全部 `D^α U =ᵐ 0`，故像为零。 -/

/-- **`a.e.` 零函数的弱导数为零**（任意多指标，整体 `a.e.` 意义）。 -/
theorem hmz_hasWeakDerivMulti_ae_eq_zero {U g : EuclideanSpace ℝ (Fin n) → ℝ}
    {is : MultiIndex n} (h : HasWeakDerivMulti U is g) (hU : U =ᵐ[volume] 0) :
    g =ᵐ[volume] 0 := by
  induction is generalizing g with
  | nil =>
      rw [show g = U from h]
      exact hU
  | cons i is ih =>
      obtain ⟨h', hh', hg'⟩ := h
      have h'0 : h' =ᵐ[volume] 0 := ih hh'
      have hder0 : HasWeakDeriv (0 : EuclideanSpace ℝ (Fin n) → ℝ) g i :=
        hg'.congr h'0 (EventuallyEq.refl _ _)
      exact hder0.ae_eq (hasWeakDeriv_zero i)

/-- **`a.e.` 零函数的像是零**。 -/
theorem hmz_img_eq_zero_of_ae_zero {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : MemWkp0On 2 m Ω U)
    (hUvol : U =ᵐ[volume] 0) : hmzImgFun Ω m U hU = 0 := by
  refine PiLp.ext (fun α => ?_)
  rw [hmzImgFun_apply, PiLp.zero_apply]
  have hspec := Classical.choose_spec (hU.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))
  have hchosen : Classical.choose (hU.toMemWkpOn α.1 (mem_listsUpTo.mp α.2)) =ᵐ[volume] 0 :=
    hmz_hasWeakDerivMulti_ae_eq_zero hspec.1 hUvol
  rw [show hmzDerivLp Ω hU α
      = (show MemLp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict Ω) by
          simp).toLp 0 from
    MemLp.toLp_congr _ _ (ae_restrict_of_ae hchosen), MemLp.toLp_zero]

/-- 零阶（`α = []`）坐标就是 `⟦U⟧`。 -/
theorem hmzDerivLp_nilIdx {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : MemWkp0On 2 m Ω U) :
    hmzDerivLp Ω hU (hmzNilIdx m) = (MemWkpOn.memLp hU.toMemWkpOn).toLp U := by
  refine MemLp.toLp_congr _ _ ?_
  exact Filter.EventuallyEq.of_eq
    (Classical.choose_spec (hU.toMemWkpOn [] (mem_listsUpTo.mp (hmzNilIdx m).2))).1

/-- **闭包中的元素可用试验函数的像逼近**（`Metric.mem_closure_iff` 的显式化）。 -/
theorem hmz_exists_seq_testFunction {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {x : HmHilb Ω m} (hx : x ∈ hmzClosedSub Ω m) :
    ∃ (ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ), ∃ hψ : ∀ k, TestFunction Ω (ψ k),
      Tendsto (fun k => hmzImgFun Ω m (ψ k) (memWkp0On_of_testFunction (hψ k))) atTop (𝓝 x) := by
  classical
  have hx' : x ∈ closure ((hmzSub Ω m : Submodule ℝ (HmHilb Ω m)) : Set (HmHilb Ω m)) := hx
  have hx'' : x ∈ closure (hmzTestImage Ω m) :=
    closure_minimal (fun y hy => hmz_mem_closure_testImage hy) isClosed_closure hx'
  have hδ : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hseq : ∀ k : ℕ, ∃ y ∈ hmzTestImage Ω m, dist x y < ((k : ℝ) + 1)⁻¹ :=
    fun k => Metric.mem_closure_iff.1 hx'' _ (by positivity)
  choose y hy hdist using hseq
  choose ψ hψ hyeq using fun k => hy k
  refine ⟨ψ, hψ, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
    (fun k => norm_nonneg _) (fun k => ?_)
  rw [← dist_eq_norm, hyeq k, dist_comm]
  exact le_of_lt (hdist k)

/-- **核心**：闭包中的元素若零阶 `L²` 类为零，则它为零。 -/
theorem hmz_eq_zero_of_apply_zero {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {x : HmHilb Ω m} (hx : x ∈ hmzClosedSub Ω m) (h0 : x (hmzNilIdx m) = 0) :
    x = 0 := by
  classical
  obtain ⟨ψ, hψ, hconv⟩ := hmz_exists_seq_testFunction (Ω := Ω) (m := m) hx
  obtain ⟨U, hUout, hU, himg⟩ := hmz_exists_memWkp0On_img_eq hψ hconv
  have hx0 : (hmzImgFun Ω m U hU) (hmzNilIdx m) = 0 := by rw [himg, h0]
  have hnil : (MemWkpOn.memLp hU.toMemWkpOn).toLp U = 0 := by
    rw [← hmzDerivLp_nilIdx hU, ← hmzImgFun_apply]
    exact hx0
  have hUΩ : U =ᵐ[volume.restrict Ω] 0 :=
    h1z_ae_eq_zero_of_toLp_eq_zero (MemWkpOn.memLp hU.toMemWkpOn) hnil
  have hUvol : U =ᵐ[volume] 0 := h1z_ae_eq_zero_of_restrict hUΩ hUout
  rw [← himg, hmz_img_eq_zero_of_ae_zero hU hUvol]

/-- **`H^m_0(Ω) → L²(Ω)` 的核为零**（`m = 1` 时即 `h1zToL2_eq_zero_iff` 的升阶版）。 -/
theorem hmzClosedToL2_eq_zero_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    (x : HmZeroHilb Ω m) : hmzClosedToL2 Ω m x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : (x : HmHilb Ω m) (hmzNilIdx m) = 0 := h
    exact Subtype.ext (hmz_eq_zero_of_apply_zero x.2 h0)
  · intro h
    rw [h]
    exact map_zero _

/-- **`hmzClosedToL2` 是单射**：`H^m_0(Ω)` 作为 `L²(Ω)` 的子空间非退化。 -/
theorem hmzClosedToL2_injective (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    Function.Injective (hmzClosedToL2 Ω m) := by
  intro x y hxy
  have h0 : hmzClosedToL2 Ω m (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hzero : x - y = 0 := (hmzClosedToL2_eq_zero_iff (x - y)).mp h0
  exact sub_eq_zero.mp hzero

/-- **`HmZeroSpace Ω m → L²(Ω)` 的单射性**（像本身版本）。 -/
theorem hmzToL2_injective (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    Function.Injective (fun x : HmZeroSpace Ω m => (x.1 : HmHilb Ω m) (hmzNilIdx m)) := by
  intro x y hxy
  have hmem : ((x : HmZeroSpace Ω m) : HmHilb Ω m) - ((y : HmZeroSpace Ω m) : HmHilb Ω m)
      ∈ hmzClosedSub Ω m :=
    hmzSub_le_closedSub Ω m (Submodule.sub_mem (hmzSub Ω m) x.2 y.2)
  have h0 : (((x : HmZeroSpace Ω m) : HmHilb Ω m) - ((y : HmZeroSpace Ω m) : HmHilb Ω m))
      (hmzNilIdx m) = 0 := by
    simp only [PiLp.sub_apply, hxy, sub_self]
  have hzero := hmz_eq_zero_of_apply_zero hmem h0
  exact Subtype.ext (sub_eq_zero.mp hzero)

end otherSpaces

end LeanProject.PDE
