import MathNote.PDE.DifferenceQuotient.DqwGlobal
import MathNote.PDE.DifferenceQuotient.DqwBorelCantelli

/-!
# 路线图第 3 步：对角线磨光序列（Borel–Cantelli）

对 `w ∈ Lᵖ(ℝⁿ)` 与 `h k → 0`，构造**单一**的磨光参数序列 `ε j ↓ 0`，使

`D^{h_k} w^{ε_j} → D^{h_k} w`（`j → ∞`，对**一切** `k` 同时、几乎处处）。

做法：`D^h w^{ε} = (D^h w)^{ε}`（`diffQuot_mollify`），而
`(D^h w)^ε → D^h w` 于 `Lᵖ`（`mollify_tendsto_Lp'`）。对每个 `j` 取 `ε j` 使
对一切 `k ≤ j` 有 `‖D^{h_k}w^{ε_j} - D^{h_k}w‖_{Lᵖ} ≤ c_j := (2^{-j})^{1/r}`，
则 `‖·‖^r ≤ 2^{-j}`，由几何级数的 Borel–Cantelli
（`dqw_ae_tendsto_diagonal_geometric`）得到对一切 `k` 同时的 a.e. 收敛。

有限交（`k ≤ j`）用 `Finset` 归纳完成，不需要 `Classical.choose` 的依赖消去。

本文件零 `sorry`。 -/

open MeasureTheory Filter
open scoped Topology ENNReal Convolution Pointwise

namespace LeanProject.PDE

variable {n : ℕ}

/-- **`eLpNorm` 的 `p` 次幂的积分表示**（一般测度空间）：

`(‖f‖_{Lᵖ}) ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal`。 -/
theorem dqw_rpow_eLpNorm_eq' {α : Type*} [MeasureSpace α] {μ : Measure α}
    {f : α → ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f p μ) ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf]
  rw [show (1 : ℝ) / p.toReal = p.toReal⁻¹ by ring]
  exact ENNReal.rpow_inv_rpow hr.ne' (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ)

set_option maxHeartbeats 2400000 in
/-- **路线图第 3 步**：对角线磨光序列。

存在 `ε : ℕ → ℝ`（`ε j > 0`、`ε j ≤ 1/(j+1)`）使对几乎每个 `x` 与**一切** `k`，

`D^{h_k} w^{ε_j} x → D^{h_k} w x`（`j → ∞`）。 -/
theorem dqw_exists_diag_mollify {w : EuclideanSpace ℝ (Fin n) → ℝ} {q : ℝ≥0∞}
    (hq1 : 1 < q) (hqtop : q ≠ ⊤) (hw : MemLp w q volume)
    {h : ℕ → ℝ} (hh : ∀ k, h k ≠ 0) (i : Fin n)
    (hDmem : ∀ k, MemLp (diffQuot i (h k) w) q volume) :
    ∃ (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j),
      (∀ j, ε j ≤ 1 / ((j : ℝ) + 1)) ∧
        ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ∀ k,
          Tendsto (fun j => diffQuot i (h k) (mollify (n := n) (ε j) (hε j) w) x) atTop
            (nhds (diffQuot i (h k) w x)) := by
  classical
  have hp : 1 ≤ q := le_of_lt hq1
  have hq0 : q ≠ 0 := ne_of_gt (lt_trans zero_lt_one hq1)
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hwloc : LocallyIntegrable w volume := hw.locallyIntegrable hp
  -- 目标常数 `c j := (2^{-j})^{1/r}`
  set c : ℕ → ℝ := fun j => ((1 / 2 : ℝ) ^ j) ^ (q.toReal)⁻¹ with hcdef
  have hcpos : ∀ j, 0 < c j := by
    intro j
    exact Real.rpow_pos_of_pos (by positivity) _
  have hcval : ∀ j, (c j) ^ q.toReal = (1 / 2 : ℝ) ^ j := by
    intro j
    exact Real.rpow_inv_rpow (by positivity) hr.ne'
  -- 对每个 `j`、每个 `k`：`eLpNorm` 误差最终不超过 `ofReal (c j)`
  have key : ∀ j k : ℕ, ∀ᶠ e in (nhdsWithin (0 : ℝ) (Set.Ioi 0)),
      eLpNorm (fun x => diffQuot i (h k) (lpToolsMollify (n := n) e w) x
        - diffQuot i (h k) w x) q volume ≤ ENNReal.ofReal (c j) := by
    intro j k
    have ht := mollify_tendsto_Lp' (n := n) (f := diffQuot i (h k) w) (p := q) hp hqtop
      (hDmem k)
    have ht2 : Tendsto (fun e : ℝ => eLpNorm (fun x =>
        diffQuot i (h k) (lpToolsMollify (n := n) e w) x - diffQuot i (h k) w x)
        q volume) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with e he
      rw [lpToolsMollify_of_pos he w,
        diffQuot_mollify i he hwloc,
        lpToolsMollify_of_pos he (diffQuot i (h k) w)]
    refine (ht2.eventually (isOpen_Iio.mem_nhds
      (ENNReal.ofReal_pos.mpr (hcpos j)))).mono (fun e he => le_of_lt he)
  -- 有限的合取
  have hfin : ∀ j : ℕ, ∀ s : Finset ℕ, ∀ᶠ e in (nhdsWithin (0 : ℝ) (Set.Ioi 0)),
      ∀ k ∈ s, eLpNorm (fun x => diffQuot i (h k) (lpToolsMollify (n := n) e w) x
        - diffQuot i (h k) w x) q volume ≤ ENNReal.ofReal (c j) := by
    intro j s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        filter_upwards [key j a, ih] with e h1 h2 k hk
        rw [Finset.mem_insert] at hk
        rcases hk with rfl | hk
        · exact h1
        · exact h2 k hk
  -- 取 `ε j`
  have hex : ∀ j : ℕ, ∃ e : ℝ, 0 < e ∧ e ≤ 1 / ((j : ℝ) + 1) ∧
      ∀ k, k ≤ j → ∫⁻ x, ENNReal.ofReal
        (|diffQuot i (h k) (lpToolsMollify (n := n) e w) x - diffQuot i (h k) w x|
          ^ q.toReal) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
    intro j
    have h1 : (Set.Ioi (0 : ℝ)) ∈ (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := self_mem_nhdsWithin
    have h2' : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have h2 : (Set.Iio (1 / ((j : ℝ) + 1))) ∈ (nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds h2')
    have h3 : {e : ℝ | ∀ k ∈ Finset.range (j + 1),
        eLpNorm (fun x => diffQuot i (h k) (lpToolsMollify (n := n) e w) x
          - diffQuot i (h k) w x) q volume ≤ ENNReal.ofReal (c j)}
        ∈ (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
      exact hfin j (Finset.range (j + 1))
    have hmem : (Set.Ioi (0 : ℝ) ∩ Set.Iio (1 / ((j : ℝ) + 1)) ∩ {e : ℝ |
        ∀ k ∈ Finset.range (j + 1),
          eLpNorm (fun x => diffQuot i (h k) (lpToolsMollify (n := n) e w) x
            - diffQuot i (h k) w x) q volume ≤ ENNReal.ofReal (c j)})
        ∈ (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := Filter.inter_mem (Filter.inter_mem h1 h2) h3
    obtain ⟨e, he⟩ := Filter.nonempty_of_mem hmem
    obtain ⟨⟨he1, he2⟩, he3⟩ := he
    refine ⟨e, he1, le_of_lt he2, fun k hk => ?_⟩
    have hb : eLpNorm (fun x => diffQuot i (h k) (lpToolsMollify (n := n) e w) x
        - diffQuot i (h k) w x) q volume ≤ ENNReal.ofReal (c j) :=
      he3 k (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk))
    have hane : AEStronglyMeasurable (fun x => diffQuot i (h k) (lpToolsMollify (n := n) e w) x
        - diffQuot i (h k) w x) volume := by
      rw [lpToolsMollify_of_pos he1]
      exact (dqw_continuous_diffQuot (mollify_contDiff hwloc e he1).continuous (hh k)
        |>.aestronglyMeasurable).sub (hDmem k).aestronglyMeasurable
    calc ∫⁻ x, ENNReal.ofReal
          (|diffQuot i (h k) (lpToolsMollify (n := n) e w) x - diffQuot i (h k) w x|
            ^ q.toReal)
        = (eLpNorm (fun x => diffQuot i (h k) (lpToolsMollify (n := n) e w) x
            - diffQuot i (h k) w x) q volume) ^ q.toReal := by
          rw [dqw_rpow_eLpNorm_eq' hq0 hqtop hane]
          refine lintegral_congr (fun x => ?_)
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
      _ ≤ (ENNReal.ofReal (c j)) ^ q.toReal := ENNReal.rpow_le_rpow hb hr.le
      _ = ENNReal.ofReal ((c j) ^ q.toReal) :=
          ENNReal.ofReal_rpow_of_nonneg (le_of_lt (hcpos j)) hr.le
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by rw [hcval j]
  choose ε hεpos hεle hεbound using hex
  refine ⟨ε, hεpos, hεle, ?_⟩
  -- Borel–Cantelli 对角线
  have hconv := dqw_ae_tendsto_diagonal_geometric
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (r := q.toReal) hr
    (F := fun k j x => diffQuot i (h k) (lpToolsMollify (n := n) (ε j) w) x)
    (G := fun k x => diffQuot i (h k) w x)
    (fun k j => by
      rw [lpToolsMollify_of_pos (hεpos j)]
      have h1 : AEMeasurable (fun x =>
          diffQuot i (h k) (mollify (n := n) (ε j) (hεpos j) w) x) volume :=
        (dqw_continuous_diffQuot (mollify_contDiff hwloc (ε j) (hεpos j)).continuous
          (hh k)).aemeasurable
      have h2 : AEMeasurable (fun x => diffQuot i (h k) w x) volume := (hDmem k).aemeasurable
      have hgoal : (fun x => ENNReal.ofReal
            (|diffQuot i (h k) (mollify (n := n) (ε j) (hεpos j) w) x
              - diffQuot i (h k) w x| ^ q.toReal))
          = fun x => ‖diffQuot i (h k) (mollify (n := n) (ε j) (hεpos j) w) x
              - diffQuot i (h k) w x‖ₑ ^ q.toReal := by
        funext x
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
      rw [hgoal]
      exact (h1.sub h2).eNorm.pow_const q.toReal)
    (fun k j hj => hεbound j k hj)
  filter_upwards [hconv] with x hx k
  rw [show (fun j => diffQuot i (h k) (mollify (n := n) (ε j) (hεpos j) w) x)
      = (fun j => diffQuot i (h k) (lpToolsMollify (n := n) (ε j) w) x) from by
    funext j; rw [lpToolsMollify_of_pos (hεpos j)]]
  exact hx k

end LeanProject.PDE
