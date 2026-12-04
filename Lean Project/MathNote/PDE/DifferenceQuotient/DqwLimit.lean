import MathNote.PDE.DifferenceQuotient.DqwGlobal2

/-!
# 路线图第 6 步：a.e. 极限 `g` 的构造与 `‖g‖_{Lᵖ} ≤ B`

`DqwGlobal2.dqw_perline_cauchy` 已经给出 `D^{h_k}w` 的 a.e. Cauchy 性；本文件把它
变成「存在可测的 `g`、`MemLp g q`、`‖g‖_{Lᵖ} ≤ ofReal B`、且 `D^{h_k}w → g` a.e.」。

## 与草稿的差别（`whnf` 超时的修法）

上一轮的草稿（`Scratch/dqw70_draft_global_ae_limit.txt`）逻辑正确，但整条引理的
`whnf` 心跳超时（2M / 4M / 8M 均超）。根因是 `mollify (ε j) (hε j) w` 这类**含证明
参数**的项在 `∀ᵐ` / `Tendsto` / `eLpNorm` 的巨型陈述里反复出现，`isDefEq` 爆炸。

本文件的做法：

1. 第 2–5 步的接口全部改用**不含证明参数**的 `lpToolsMollify (ε j) w`
   （`LpTools.lpToolsMollify`，定义是 `if 0 < ε then mollify ε h u else 0`）；
   它与 `mollify` 的换算只在需要时用 `lpToolsMollify_of_pos` 做**一次**；
2. 每条陈述里出现的都只是短表达式，`whnf` 的展开规模从「含 `mollify` 的整棵证明项」
   降到「`if` 表达式」，超时消失；
3. `dqw_perline_cauchy` 不涉及磨光（`M` 与 `hper` 都是抽象假设），可以直接复用。

本文件零 `sorry`。 -/

open MeasureTheory Filter
open scoped Topology ENNReal Convolution Pointwise

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. `lpToolsMollify` 形式的接口 -/

/-- **路线图第 2 步（`lpToolsMollify` 形式）**：`‖∂ᵢ w^ε‖_{Lᵖ} ≤ B`，与 `ε` 无关。 -/
theorem dqw_eLpNorm_fderiv_lpToolsMoll_le {m : ℕ} {w : traceRn (m + 1) → ℝ} {q : ℝ≥0∞}
    {B : ℝ} (hq1 : 1 < q) (hqtop : q ≠ ⊤) (hB0 : 0 ≤ B) (hw : MemLp w q volume)
    {h : ℕ → ℝ} (hh : ∀ k, h k ≠ 0) (h0 : Tendsto h atTop (nhds 0)) (i : Fin (m + 1))
    (hD : ∀ k, eLpNorm (diffQuot i (h k) w) q volume ≤ ENNReal.ofReal B)
    {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (fun x => (fderiv ℝ (lpToolsMollify (n := m + 1) ε w) x)
      (EuclideanSpace.single i 1)) q volume ≤ ENNReal.ofReal B := by
  rw [lpToolsMollify_of_pos hε]
  exact dqw_eLpNorm_fderiv_mollify_le hq1 hqtop hB0 hw hh h0 i hD hε

/-- **逐线 Jensen 界（`lpToolsMollify` 形式）**。 -/
theorem dqw_jensen_bndPoint_lp {m : ℕ} (i : Fin (m + 1)) {ε : ℝ} (hε : 0 < ε)
    {f : traceRn (m + 1) → ℝ} (hf : LocallyIntegrable f volume) (y : bndParam m)
    {r : ℝ} (hr : 1 ≤ r) {hk : ℝ} (hh : 0 < hk) :
    ∫⁻ t, ‖diffQuot i hk (lpToolsMollify (n := m + 1) ε f) (bndPoint (n := m) i t y)‖ₑ ^ r
      ≤ ∫⁻ t, ‖(fderiv ℝ (lpToolsMollify (n := m + 1) ε f) (bndPoint (n := m) i t y))
          (EuclideanSpace.single i 1)‖ₑ ^ r := by
  rw [lpToolsMollify_of_pos hε]
  exact dqw_jensen_bndPoint i hε hf y hr hh

/-- **路线图第 4 步第一块（`lpToolsMollify` 形式）**：把 `∀ᵐ x` 的对角线收敛搬到每条直线。 -/
theorem dqw_perline_convergence_lp {m : ℕ} (i : Fin (m + 1))
    {w : traceRn (m + 1) → ℝ} (hw : LocallyIntegrable w volume)
    {h : ℕ → ℝ} (hh : ∀ k, h k ≠ 0) {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j)
    {W : ℕ → traceRn (m + 1) → ℝ} (hWmeas : ∀ k, Measurable (W k))
    (hconv : ∀ᵐ x ∂(volume : Measure (traceRn (m + 1))), ∀ k,
      Tendsto (fun j => diffQuot i (h k) (lpToolsMollify (n := m + 1) (ε j) w) x) atTop
        (nhds (W k x))) :
    ∀ᵐ y ∂(volume : Measure (bndParam m)), ∀ k, ∀ᵐ t,
      Tendsto (fun j => diffQuot i (h k) (lpToolsMollify (n := m + 1) (ε j) w)
        (bndPoint (n := m) i t y)) atTop (nhds (W k (bndPoint (n := m) i t y))) := by
  have hEq : ∀ j, lpToolsMollify (n := m + 1) (ε j) w
      = mollify (n := m + 1) (ε j) (hε j) w := fun j => lpToolsMollify_of_pos (hε j) w
  simp only [hEq] at hconv ⊢
  exact dqw_perline_convergence i hw hh hε hWmeas hconv

/-- **路线图第 4 步第二块（`lpToolsMollify` 形式）**：单条直线上的 Fatou + Jensen。 -/
theorem dqw_perline_fatou_lp {m : ℕ} (i : Fin (m + 1)) {q : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ⊤)
    {w : traceRn (m + 1) → ℝ} (hw : LocallyIntegrable w volume)
    {h : ℕ → ℝ} (hpos : ∀ k, 0 < h k) {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j)
    {W : ℕ → traceRn (m + 1) → ℝ} (hWmeas : ∀ k, Measurable (W k))
    (y : bndParam m) (k : ℕ)
    (hy : ∀ᵐ t, Tendsto (fun j => diffQuot i (h k) (lpToolsMollify (n := m + 1) (ε j) w)
        (bndPoint (n := m) i t y)) atTop (nhds (W k (bndPoint (n := m) i t y)))) :
    ∫⁻ t, ‖W k (bndPoint (n := m) i t y)‖ₑ ^ q.toReal
      ≤ atTop.liminf (fun j => ∫⁻ t,
          ‖(fderiv ℝ (lpToolsMollify (n := m + 1) (ε j) w) (bndPoint (n := m) i t y))
            (EuclideanSpace.single i 1)‖ₑ ^ q.toReal) := by
  have hEq : ∀ j, lpToolsMollify (n := m + 1) (ε j) w
      = mollify (n := m + 1) (ε j) (hε j) w := fun j => lpToolsMollify_of_pos (hε j) w
  simp only [hEq] at hy ⊢
  exact dqw_perline_fatou i hq1 hqtop hw hpos hε hWmeas y k hy

/-- **路线图第 3 步（`lpToolsMollify` 形式）**：对角线磨光序列。 -/
theorem dqw_exists_diag_mollify_lp {n : ℕ} {w : traceRn n → ℝ} {q : ℝ≥0∞}
    (hq1 : 1 < q) (hqtop : q ≠ ⊤) (hw : MemLp w q volume)
    {h : ℕ → ℝ} (hh : ∀ k, h k ≠ 0) (i : Fin n)
    (hDmem : ∀ k, MemLp (diffQuot i (h k) w) q volume) :
    ∃ (ε : ℕ → ℝ) (_hε : ∀ j, 0 < ε j),
      (∀ j, ε j ≤ 1 / ((j : ℝ) + 1)) ∧
        ∀ᵐ x ∂(volume : Measure (traceRn n)), ∀ k,
          Tendsto (fun j => diffQuot i (h k) (lpToolsMollify (n := n) (ε j) w) x) atTop
            (nhds (diffQuot i (h k) w x)) := by
  obtain ⟨ε, hε, hεle, hconv⟩ := dqw_exists_diag_mollify (n := n) hq1 hqtop hw hh i hDmem
  refine ⟨ε, hε, hεle, ?_⟩
  have hEq : ∀ j, lpToolsMollify (n := n) (ε j) w
      = mollify (n := n) (ε j) (hε j) w := fun j => lpToolsMollify_of_pos (hε j) w
  simp only [hEq]
  exact hconv

/-! ## 2. 第 6 步：`g` 的构造 -/

set_option maxHeartbeats 1600000 in
/-- **路线图第 6 步**：`D^{h_k} w` 的几乎处处极限 `g`。

设 `w ∈ Lᵖ(ℝⁿ)`（`1 < p < ∞`，`p ≠ ⊤`）且 `‖D^{h_k}w‖_{Lᵖ} ≤ B` 对一切 `k` 成立，
`h_k > 0`、`h_k → 0`。则存在可测的 `g`，使 `g ∈ Lᵖ`、`‖g‖_{Lᵖ} ≤ B`，且
`D^{h_k}w → g` 几乎处处。

（`p = ⊤` 的情形另作处理：把它降为 `q = 2` 后使用本条，再单独证 `|g| ≤ C` a.e.。） -/
theorem dqw_global_ae_limit {m : ℕ} (i : Fin (m + 1)) {q : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ⊤)
    {w : traceRn (m + 1) → ℝ} (hw : MemLp w q volume) (hwmeas : Measurable w)
    {B : ℝ} (hB0 : 0 ≤ B) {h : ℕ → ℝ} (hpos : ∀ k, 0 < h k)
    (h0 : Tendsto h atTop (nhds (0 : ℝ)))
    (hD : ∀ k, eLpNorm (diffQuot i (h k) w) q volume ≤ ENNReal.ofReal B) :
    ∃ g, MemLp g q volume ∧ eLpNorm g q volume ≤ ENNReal.ofReal B ∧
      ∀ᵐ x ∂(volume : Measure (traceRn (m + 1))),
        Tendsto (fun k => diffQuot i (h k) w x) atTop (nhds (g x)) := by
  classical
  have hhw : ∀ k, h k ≠ 0 := fun k => ne_of_gt (hpos k)
  have hq0 : q ≠ 0 := ne_of_gt (lt_trans zero_lt_one hq1)
  have hrpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hwloc : LocallyIntegrable w volume := hw.locallyIntegrable (le_of_lt hq1)
  have hDmem : ∀ k, MemLp (diffQuot i (h k) w) q volume := fun k =>
    memLp_iff.mpr (lt_of_le_of_lt (hD k) ENNReal.ofReal_lt_top)
  have hDmeas : ∀ k, Measurable (diffQuot i (h k) w) := fun k =>
    measurable_diffQuot_of_measurable hwmeas i (h k)
  obtain ⟨ε, hε, _hεle, hconv⟩ :=
    dqw_exists_diag_mollify_lp (n := m + 1) hq1 hqtop hw hhw i hDmem
  -- 第 2 步：磨光梯度的一致 `Lᵖ` 界
  have hgradE : ∀ j, eLpNorm (fun x =>
      (fderiv ℝ (lpToolsMollify (n := m + 1) (ε j) w) x) (EuclideanSpace.single i 1))
      q volume ≤ ENNReal.ofReal B := fun j =>
    dqw_eLpNorm_fderiv_lpToolsMoll_le hq1 hqtop hB0 hw hhw h0 i hD (hε j)
  have hgradCD : ∀ j, ContDiff ℝ (↑(⊤ : ℕ∞)) (lpToolsMollify (n := m + 1) (ε j) w) := by
    intro j
    rw [lpToolsMollify_of_pos (hε j)]
    exact mollify_contDiff hwloc (ε j) (hε j)
  have hgradmeas : ∀ j, Measurable (fun x =>
      ‖(fderiv ℝ (lpToolsMollify (n := m + 1) (ε j) w) x)
        (EuclideanSpace.single i 1)‖ₑ ^ q.toReal) := fun j =>
    (continuous_fderiv_apply (hgradCD j) (EuclideanSpace.single i 1)).measurable.eNorm.pow_const _
  have hgrad : ∀ j, ∫⁻ x, ‖(fderiv ℝ (lpToolsMollify (n := m + 1) (ε j) w) x)
      (EuclideanSpace.single i 1)‖ₑ ^ q.toReal ≤ (ENNReal.ofReal B) ^ q.toReal := by
    intro j
    have hsm : AEStronglyMeasurable (fun x =>
        (fderiv ℝ (lpToolsMollify (n := m + 1) (ε j) w) x)
          (EuclideanSpace.single i 1)) volume :=
      (continuous_fderiv_apply (hgradCD j) (EuclideanSpace.single i 1)).aestronglyMeasurable
    rw [← dqw_rpow_eLpNorm_eq' hq0 hqtop hsm]
    exact ENNReal.rpow_le_rpow (hgradE j) hrpos.le
  have hBtop : (ENNReal.ofReal B) ^ q.toReal ≠ ⊤ := by
    rw [ENNReal.ofReal_rpow_of_nonneg hB0 hrpos.le]
    exact ENNReal.ofReal_ne_top
  -- 逐线常数 `Ψ` 的有限性
  have hΨne : ∀ᵐ y ∂(volume : Measure (bndParam m)),
      (atTop.liminf (fun j => ∫⁻ t,
        ‖(fderiv ℝ (lpToolsMollify (n := m + 1) (ε j) w) (bndPoint (n := m) i t y))
          (EuclideanSpace.single i 1)‖ₑ ^ q.toReal)) ≠ ⊤ :=
    dqw_ae_liminf_slice_ne_top
      (a := fun j x => ‖(fderiv ℝ (lpToolsMollify (n := m + 1) (ε j) w) x)
        (EuclideanSpace.single i 1)‖ₑ ^ q.toReal)
      (B := (ENNReal.ofReal B) ^ q.toReal) i hgradmeas hBtop hgrad
  have hconvY : ∀ᵐ y ∂(volume : Measure (bndParam m)), ∀ k, ∀ᵐ t,
      Tendsto (fun j => diffQuot i (h k) (lpToolsMollify (n := m + 1) (ε j) w)
        (bndPoint (n := m) i t y)) atTop
        (nhds (diffQuot i (h k) w (bndPoint (n := m) i t y))) :=
    dqw_perline_convergence_lp i hwloc hhw hε hDmeas hconv
  -- 逐线 Fatou + Jensen
  have hperline : ∀ᵐ y ∂(volume : Measure (bndParam m)), ∀ k,
      ∫⁻ t, ‖diffQuot i (h k) w (bndPoint (n := m) i t y)‖ₑ ^ q.toReal
        ≤ atTop.liminf (fun j => ∫⁻ t,
          ‖(fderiv ℝ (lpToolsMollify (n := m + 1) (ε j) w) (bndPoint (n := m) i t y))
            (EuclideanSpace.single i 1)‖ₑ ^ q.toReal) := by
    filter_upwards [hconvY] with y hy k
    exact dqw_perline_fatou_lp i hq1 hqtop hwloc hpos hε hDmeas y k (hy k)
  -- 第 5 步：a.e. Cauchy
  have hPae : ∀ᵐ x ∂(volume : Measure (traceRn (m + 1))),
      DqwCauchy (fun k => diffQuot i (h k) w x) :=
    dqw_perline_cauchy i hq1 hqtop hw hwmeas hpos h0 hΨne hperline
  have hexlim : ∀ᵐ x ∂(volume : Measure (traceRn (m + 1))),
      ∃ l : ℝ, Tendsto (fun k => diffQuot i (h k) w x) atTop (nhds l) := by
    filter_upwards [hPae] with x hx
    exact exists_tendsto_of_cauchy_atTop hx
  obtain ⟨g, hgstrong, hglim⟩ :=
    exists_stronglyMeasurable_limit_of_tendsto_ae (μ := (volume : Measure (traceRn (m + 1))))
      (f := fun k x => diffQuot i (h k) w x)
      (fun k => (hDmeas k).aestronglyMeasurable) hexlim
  have hgbound : eLpNorm g q volume ≤ ENNReal.ofReal B :=
    dqw_eLpNorm_ae_limit_le (fun k => (hDmeas k).aestronglyMeasurable) hD
      hgstrong.aestronglyMeasurable hglim
  exact ⟨g, memLp_iff.mpr (lt_of_le_of_lt hgbound ENNReal.ofReal_lt_top), hgbound, hglim⟩

end LeanProject.PDE
