import MathNote.PDE.Trace.TraceLayer6
import MathNote.PDE.Inequalities.Hardy

/-!
# `traceOperatorCore_kernel` 的 `⇐` 方向：截断乘积的乘积法则与调整后的截断尺度

本文件开始组装 `traceOperatorCore_kernel` 的 `⇐` 方向（`k = 1`）。总体路线见
`TraceLayer6.lean` 的 docstring：取光滑逼近 `a_m`、截断 `ζ_m`、令 `v_m := ζ_m a_m`，
证明 `v_m ∈ W^{1,p}_0(U)` 且 `v_m → u` 于 `W^{1,p}(U)`。

## 本文件内容

1. **乘积法则**：`v_m` 光滑，故 `iterDeriv v_m α` 就是弱导数；单指标的经典乘积法则
   `∂ᵢ(ζ a) = ζ ∂ᵢa + (∂ᵢζ) a` 由 `Product.fderiv_mul_apply_single` 给出；
2. **`v_m ∈ W^{1,p}_0(U)`**：`ζ_m a_m` 光滑、紧支撑、支撑在 `U` 内，用
   `Hardy.hardySharp_memWkp0On_of_hasCompactSupport`；
3. **调整后的截断尺度** `δ̃_m = min δ_m R`：层估计只对**足够小**的 `δ`
   （`(2+L_j)δ ≤ r_j/4`）成立，而 `δ_m = ε_m + 1/(m+1)` 未必满足；令
   `δ̃_m := min δ_m R`（`R` 为满足全部卡片条件的阈值）则所有 `m` 都满足几何条件，
   且 `ε_m ≤ δ̃_m` 仍**最终**成立（因为 `ε_m → 0`），`δ̃_m → 0` 不受影响。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal NNReal Pointwise

namespace LeanProject.PDE

variable {m : ℕ}

/-! ## 一、乘积法则 -/

/-- **单指标乘积法则**：`∂ᵢ(ζ a) = ζ ∂ᵢa + (∂ᵢζ) a`。

`iterDeriv` 在单指标 `[i]` 处就是沿 `eᵢ` 的方向导数，故这就是
`fderiv_mul_apply_single`。 -/
theorem trace_iterDeriv_cutoff_mul_single {U : Set (traceRn (m + 1))} {δ : ℝ}
    (hδ : 0 < δ) {a : traceRn (m + 1) → ℝ} (ha : ContDiff ℝ (↑(⊤ : ℕ∞)) a)
    (i : Fin (m + 1)) :
    iterDeriv (fun x => traceCutoff U δ hδ x * a x) [i]
      = fun x => traceCutoff U δ hδ x * iterDeriv a [i] x
          + iterDeriv (traceCutoff U δ hδ) [i] x * a x := by
  funext x
  simp only [iterDeriv_cons, iterDeriv_nil]
  exact fderiv_mul_apply_single i
    ((traceCutoff_contDiff hδ).differentiable (by simp)).differentiableAt
    (ha.differentiable (by simp)).differentiableAt

/-- 截断乘积的 `C^∞` 性。 -/
theorem trace_contDiff_cutoff_mul {U : Set (traceRn (m + 1))} {δ : ℝ} (hδ : 0 < δ)
    {a : traceRn (m + 1) → ℝ} (ha : ContDiff ℝ (↑(⊤ : ℕ∞)) a) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => traceCutoff U δ hδ x * a x) :=
  (traceCutoff_contDiff hδ).mul ha

/-- 截断乘积的紧支撑性（`U` 有界）。 -/
theorem trace_hasCompactSupport_cutoff_mul {U : Set (traceRn (m + 1))} {δ : ℝ}
    (hδ : 0 < δ) (hUb : Bornology.IsBounded U) (a : traceRn (m + 1) → ℝ) :
    HasCompactSupport (fun x => traceCutoff U δ hδ x * a x) :=
  (traceCutoff_hasCompactSupport hδ hUb).mul_right

/-- 截断乘积的支撑落在 `U` 内。 -/
theorem trace_tsupport_cutoff_mul_subset {U : Set (traceRn (m + 1))} {δ : ℝ} (hδ : 0 < δ)
    (a : traceRn (m + 1) → ℝ) :
    tsupport (fun x => traceCutoff U δ hδ x * a x) ⊆ U :=
  (tsupport_mul_subset_left (f := traceCutoff U δ hδ) (g := a)).trans
    (traceCutoff_tsupport_subset hδ)

/-- **截断乘积属于 `W^{1,p}_0(U)`**：光滑、紧支撑、支撑在 `U` 内的函数属于
`W^{1,p}_0(U)`（`hardySharp_memWkp0On_of_hasCompactSupport`）。 -/
theorem trace_cutoff_mul_memWkp0On {p : ℝ≥0∞} {U : Set (traceRn (m + 1))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) {a : traceRn (m + 1) → ℝ} (ha : ContDiff ℝ (↑(⊤ : ℕ∞)) a) :
    MemWkp0On p 1 U (fun x => traceCutoff U δ hδ x * a x) :=
  hardySharp_memWkp0On_of_hasCompactSupport hp1 hptop hU
    (trace_hasCompactSupport_cutoff_mul hδ hUb a) (trace_tsupport_cutoff_mul_subset hδ a)
    (memWkpOn_of_contDiff_of_hasCompactSupport (trace_contDiff_cutoff_mul hδ ha)
      (trace_hasCompactSupport_cutoff_mul hδ hUb a) p 1 U)

/-- **截断乘积的弱导数**：`D^α (ζ a) = iterDeriv (ζ a) α`。 -/
theorem trace_hasWeakDerivMulti_cutoff_mul {U : Set (traceRn (m + 1))} {δ : ℝ} (hδ : 0 < δ)
    {a : traceRn (m + 1) → ℝ} (ha : ContDiff ℝ (↑(⊤ : ℕ∞)) a) (α : MultiIndex (m + 1)) :
    HasWeakDerivMulti (fun x => traceCutoff U δ hδ x * a x) α
      (iterDeriv (fun x => traceCutoff U δ hδ x * a x) α) :=
  hasWeakDerivMulti_iterDeriv (trace_contDiff_cutoff_mul hδ ha) α

/-! ## 二、截断函数在 `{d ≥ 3δ}` 上为 `1`

这给出 `|ζ - 1| ≤ 1` 且 `(ζ - 1)` 在 `{d ≥ 3δ}` 上为零，从而 `(ζ - 1) a` 的
`L^p` 质量被限制在边界层 `{d < 3δ}` 上。 -/

/-- `|ζ_δ x - 1| ≤ 1`。 -/
theorem traceCutoff_abs_sub_one_le {U : Set (traceRn (m + 1))} {δ : ℝ} (hδ : 0 < δ)
    (x : traceRn (m + 1)) : |traceCutoff U δ hδ x - 1| ≤ 1 := by
  have h1 : 0 ≤ traceCutoff U δ hδ x := traceCutoff_nonneg hδ x
  have h2 : traceCutoff U δ hδ x ≤ 1 := traceCutoff_le_one hδ x
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- `|ζ_δ x| ≤ 1`。 -/
theorem traceCutoff_abs_le_one {U : Set (traceRn (m + 1))} {δ : ℝ} (hδ : 0 < δ)
    (x : traceRn (m + 1)) : |traceCutoff U δ hδ x| ≤ 1 := by
  have h1 : 0 ≤ traceCutoff U δ hδ x := traceCutoff_nonneg hδ x
  have h2 : traceCutoff U δ hδ x ≤ 1 := traceCutoff_le_one hδ x
  rw [abs_of_nonneg h1]
  exact h2

/-- **`(ζ_δ - 1)` 在 `{d ≥ 3δ}` 上为零**。 -/
theorem traceCutoff_sub_one_eq_zero {U : Set (traceRn (m + 1))} {δ : ℝ} (hδ : 0 < δ)
    {x : traceRn (m + 1)} (hx : 3 * δ ≤ traceBndDist U x) :
    traceCutoff U δ hδ x - 1 = 0 := by
  rw [traceCutoff_eq_one hδ hx, sub_self]

/-! ## 三、调整后的截断尺度 -/

/-- **调整后的截断尺度** `δ̃_m = min δ_m R`，其中 `R > 0` 是层估计所需的几何阈值
（`(2+L_j)·3R ≤ r_j/4`）。取 `min` 保证几何条件对**所有** `m` 成立，而 `δ̃_m → 0`、
`ε_m ≤ δ̃_m` 最终成立都不受影响。 -/
noncomputable def traceDeltaCap {p : ℝ≥0∞} {U : Set (traceRn (m + 1))} (G : traceGeo p U)
    {u : traceRn (m + 1) → ℝ} (hu : MemWkpOn p 1 U u) (R : ℝ) (m : ℕ) : ℝ :=
  min (traceDelta G hu m) R

theorem traceDeltaCap_pos {p : ℝ≥0∞} {U : Set (traceRn (m + 1))} (G : traceGeo p U)
    {u : traceRn (m + 1) → ℝ} (hu : MemWkpOn p 1 U u) {R : ℝ} (hR : 0 < R) (m : ℕ) :
    0 < traceDeltaCap G hu R m :=
  lt_min (traceDelta_pos G hu m) hR

theorem traceDeltaCap_le_R {p : ℝ≥0∞} {U : Set (traceRn (m + 1))} (G : traceGeo p U)
    {u : traceRn (m + 1) → ℝ} (hu : MemWkpOn p 1 U u) (R : ℝ) (m : ℕ) :
    traceDeltaCap G hu R m ≤ R :=
  min_le_right _ _

theorem traceDeltaCap_le_delta {p : ℝ≥0∞} {U : Set (traceRn (m + 1))} (G : traceGeo p U)
    {u : traceRn (m + 1) → ℝ} (hu : MemWkpOn p 1 U u) (R : ℝ) (m : ℕ) :
    traceDeltaCap G hu R m ≤ traceDelta G hu m :=
  min_le_left _ _

theorem traceDeltaCap_tendsto_zero {p : ℝ≥0∞} {U : Set (traceRn (m + 1))} (G : traceGeo p U)
    {u : traceRn (m + 1) → ℝ} (hu : MemWkpOn p 1 U u) {R : ℝ} (hR : 0 < R)
    (h0 : traceClass G u = 0) :
    Tendsto (fun m => traceDeltaCap G hu R m) atTop (nhds 0) := by
  have hδ := traceDelta_tendsto_zero (G := G) hu h0
  have hmin : Tendsto (fun m => min (traceDelta G hu m) R) atTop (nhds (min 0 R)) :=
    hδ.min tendsto_const_nhds
  have hz : min (0 : ℝ) R = 0 := min_eq_left hR.le
  simpa only [traceDeltaCap, hz] using hmin

/-- `ε_m ≤ δ̃_m` 最终成立（因为 `ε_m → 0` 且 `ε_m ≤ δ_m`）。 -/
theorem traceEps_le_traceDeltaCap_eventually {p : ℝ≥0∞} {U : Set (traceRn (m + 1))}
    (G : traceGeo p U) {u : traceRn (m + 1) → ℝ} (hu : MemWkpOn p 1 U u) {R : ℝ} (hR : 0 < R)
    (h0 : traceClass G u = 0) :
    ∀ᶠ m in atTop, traceEps G hu m ≤ traceDeltaCap G hu R m := by
  have hε := traceEps_tendsto_zero (G := G) hu h0
  filter_upwards [hε.eventually (Iic_mem_nhds hR)] with m hm
  exact le_min (traceEps_le_delta G hu m) hm

end LeanProject.PDE
