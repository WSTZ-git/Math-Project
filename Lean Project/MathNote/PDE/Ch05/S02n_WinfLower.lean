import Mathlib
import MathNote.PDE.Ch05.S02m_WinfMain

/-!
# 第 5 章 §5.2 `proposition:ch05-Winftyp` (2)：Step 3 (ii)（下界）与主定理

对应 LaTeX：`contents/Chapter-05/section-02.tex` 的
`\label{proposition:ch05-Winftyp-2}`（第 1710 行陈述，第 1898–2305 行证明）的
**Step 3 (ii)**（笔记第 2112–2287 行）以及主定理的组装。

## 笔记原文（第 2112–2116 行）

> (ii) `\|u_N\|_{W^{k+1,p}(U)}\to\infty`. 取 `\beta=(k+1,0,\cdots,0)`。
> 则 `D^\beta=\partial_1^{k+1}`。

## 分步对应

* **Step A（笔记第 2117–2178 行）**主项分解：`D^\beta u_N = N^{1/2}\varphi\sin(Nx_1+\theta_N)+R`，
  `|R| ≤ C_\varphi N^{-1/2}`。这是 `S02m_WinfMain.lean` 的
  `abs_iterDeriv_winfOsc_sub_main_le_aux`（已证）。
* **Step B（本文件第一节，笔记第 2205–2217 行的周期平均）**
  `∫_a^b |\sin(Nt+\theta)|dt ≥ (b-a)/\pi`（`2π ≤ N(b-a)`）。
* **Step C（本文件第二节）**乘积形式检验函数 `\varphi(x)=\prod_i\psi(x_i)` 与
  `∫_{\mathbb R^n}\prod_i f_i(x_i) = \prod_i\int_{\mathbb R}f_i`（Fubini–Tonelli 的有限乘积形式）。
* **Step D（本文件第三节，笔记第 2192–2203 行）**`L^1` 下界
  `\|D^\beta u_N\|_{L^1(B)} ≥ cN^{1/2}`。
* **Step E（本文件第四节，笔记第 2205–2259 行）**把 `L^1` 下界提升到任意 `1 ≤ p ≤ ∞`。
  笔记对 `1≤p<∞` 用 Riemann–Lebesgue 引理、对 `p=∞` 用取点论证；Lean 改用
  「有限测度集上的指数单调」`eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos`
  （即 `\|f\|_{L^1(B)} ≤ \|f\|_{L^p(B)}·|B|^{1-1/p}`），这是 `L^p` 空间的标准结论
  （白名单第 4 条），且与笔记给出**同一个**结论 `c_0 > 0` 不依赖 `N`。
* **Step F（本文件第五节，笔记第 2261–2305 行）**半范数下界与主定理组装。

## 本文件的产出（全部编译通过、无 `sorry`、`#print axioms` 仅三条标准公理）

| 内容 | 声明 |
|---|---|
| 1 维周期平均 | `integral_abs_sin_mul_add_ge` |
| 乘积形式的有限乘积积分 | `integral_prod_coord` |
| 乘积形式检验函数 | `winfTest`、`tsupport_winfTest_subset_ball`、`integral_abs_winfTest_mul_sin_ge` |
| `L^1` 下界 | `exists_eLpNorm_one_lower_winfOsc` |
| `L^p` 下界（`1 ≤ p ≤ ∞`） | `exists_eLpNorm_lower_winfOsc` |
| **主定理** | `not_exists_complete_compatible_norm` |

## 记号约定

* `β` 取「长度 `k+1`、分量全为 `i₀`」的一般多指标，而不是具体的 `(k+1,0,\cdots,0)`：
  `S02m` 文件头记录了 `Mask (List.replicate (k+1) i₀)` 在类型层面触发 `whnf` 超时，
  故所有引理对一般 `β` 陈述，最后一步（第五节）才把它特化。
* 笔记的 `x_1` 对应 `x_{i₀}`（`i₀ : Fin n`），因为 `winfOsc` 用 `sin(N x_{i₀})` 定义。
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、1 维周期平均

笔记第 2205–2217 行把 `\int_{\mathrm{spt}\varphi}|\varphi|^p|\sin(Nx_1+\theta)|^p` 与
`(2\pi)^{-1}\int_0^{2\pi}|\sin t|^p` 联系起来。本文件只需要 `p = 1` 的情形（`p ≥ 1` 的提升
改由 `L^1` 与 `L^p` 在有限测度集上的比较完成，见第四节），故这里只证
`∫_a^b |\sin(Nt+\theta)|dt ≥ (b-a)/\pi`。 -/

/-- `|sin t|` 以 `π` 为周期。 -/
theorem Periodic.abs_sin : Function.Periodic (fun t : ℝ => |Real.sin t|) Real.pi := by
  intro t
  change |Real.sin (t + Real.pi)| = |Real.sin t|
  rw [Real.sin_add_pi, abs_neg]

/-- `|sin(t + θ)|` 以 `π` 为周期。 -/
theorem Periodic.abs_sin_add (θ : ℝ) :
    Function.Periodic (fun t : ℝ => |Real.sin (t + θ)|) Real.pi := by
  intro t
  change |Real.sin (t + Real.pi + θ)| = |Real.sin (t + θ)|
  rw [show t + Real.pi + θ = (t + θ) + Real.pi by ring, Real.sin_add_pi, abs_neg]

/-- **`|sin(N t + θ)|` 以 `π/N` 为周期**（`N ≠ 0`）。 -/
theorem Periodic.abs_sin_mul_add (N θ : ℝ) (hN : N ≠ 0) :
    Function.Periodic (fun t : ℝ => |Real.sin (N * t + θ)|) (Real.pi / N) := by
  intro t
  change |Real.sin (N * (t + Real.pi / N) + θ)| = |Real.sin (N * t + θ)|
  rw [show N * (t + Real.pi / N) + θ = (N * t + θ) + Real.pi by field_simp; ring,
    Real.sin_add_pi, abs_neg]

/-- 一个周期上的积分：`∫_0^{π/N} |sin(Nt+θ)| dt = N⁻¹ ∫_θ^{θ+π} |sin u| du`。 -/
theorem intervalIntegral_abs_sin_mul_add_period {N : ℝ} (hN : 0 < N) (θ : ℝ) :
    ∫ t in (0 : ℝ)..(Real.pi / N), |Real.sin (N * t + θ)|
      = (1 / N) * ∫ u in θ..θ + Real.pi, |Real.sin u| := by
  have hN' : N ≠ 0 := ne_of_gt hN
  rw [intervalIntegral.integral_comp_mul_add (f := fun u : ℝ => |Real.sin u|) hN' θ,
    smul_eq_mul]
  have h1 : N * 0 + θ = θ := by ring
  have h2 : N * (Real.pi / N) + θ = θ + Real.pi := by field_simp; ring
  rw [h1, h2, one_div]

/-- `∫_0^π |sin u| du = 2`。 -/
theorem integral_abs_sin_zero_pi : (∫ u in (0 : ℝ)..Real.pi, |Real.sin u|) = 2 := by
  have h : Set.EqOn (fun u : ℝ => |Real.sin u|) (fun u : ℝ => Real.sin u)
      (Set.uIcc (0 : ℝ) Real.pi) := by
    intro u hu
    rw [Set.uIcc_of_le Real.pi_pos.le] at hu
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)
  rw [intervalIntegral.integral_congr h, integral_sin]
  norm_num [Real.cos_pi]

/-- `∫_θ^{θ+π} |sin u| du = 2`。 -/
theorem integral_abs_sin_add_ge (θ : ℝ) :
    (∫ u in θ..θ + Real.pi, |Real.sin u|) = 2 := by
  rw [Periodic.abs_sin.intervalIntegral_add_eq θ 0, zero_add]
  exact integral_abs_sin_zero_pi

/-- **一个周期上的积分等于 `2/N`**。 -/
theorem intervalIntegral_abs_sin_mul_add_period_eq {N : ℝ} (hN : 0 < N) (θ : ℝ) :
    ∫ t in (0 : ℝ)..(Real.pi / N), |Real.sin (N * t + θ)| = 2 / N := by
  rw [intervalIntegral_abs_sin_mul_add_period hN θ, integral_abs_sin_add_ge]
  ring

/-- **周期函数在整数倍周期上的积分**：`∫_a^{a+mT} g = m ∫_a^{a+T} g`（`g` 以 `T` 为周期）。 -/
theorem intervalIntegral_add_nat_mul_period {g : ℝ → ℝ} {T : ℝ}
    (hg : Function.Periodic g T) (hgcont : Continuous g) (a : ℝ) (m : ℕ) :
    ∫ t in a..(a + (m : ℝ) * T), g t = (m : ℝ) * ∫ t in a..(a + T), g t := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hstep : a + ((m + 1 : ℕ) : ℝ) * T = (a + (m : ℝ) * T) + T := by
        push_cast; ring
      rw [hstep, ← intervalIntegral.integral_add_adjacent_intervals
          (hgcont.intervalIntegrable _ _) (hgcont.intervalIntegrable _ _)]
      rw [ih, hg.intervalIntegral_add_eq (a + (m : ℝ) * T) a]
      push_cast
      ring

/-- **1 维周期平均的下界**（笔记第 2205–2217 行的核心估计，`p = 1`）：

对 `N > 0`、`a ≤ b`、`2π ≤ N(b-a)`，有 `∫_a^b |sin(N t + θ)| dt ≥ (b-a)/π`。

证明：`g(t) = |sin(Nt+θ)|` 以 `T = π/N` 为周期，`∫_0^T g = 2/N`；
取 `m = ⌊(b-a)/T⌋`，则 `∫_a^b g ≥ ∫_a^{a+mT} g = m·(2/N)`，而 `m > (b-a)/T - 1`，
故 `m·(2/N) ≥ 2(b-a)/π - 2/N ≥ (b-a)/π`（末步用 `2/N ≤ (b-a)/π`，即 `2π ≤ N(b-a)`）。 -/
theorem integral_abs_sin_mul_add_ge {N θ : ℝ} (hN : 0 < N) {a b : ℝ} (hab : a ≤ b)
    (hNL : 2 * Real.pi ≤ N * (b - a)) :
    (b - a) / Real.pi ≤ ∫ t in a..b, |Real.sin (N * t + θ)| := by
  set T : ℝ := Real.pi / N with hT
  have hTpos : 0 < T := by rw [hT]; positivity
  have hper : Function.Periodic (fun t : ℝ => |Real.sin (N * t + θ)|) T :=
    Periodic.abs_sin_mul_add N θ (ne_of_gt hN)
  have hgcont : Continuous (fun t : ℝ => |Real.sin (N * t + θ)|) := by fun_prop
  set m : ℕ := Nat.floor ((b - a) / T) with hm
  have hx_nonneg : (0 : ℝ) ≤ (b - a) / T := div_nonneg (by linarith) hTpos.le
  have hm_le : (m : ℝ) ≤ (b - a) / T := Nat.floor_le hx_nonneg
  have hm_lt : (b - a) / T < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hamT : a + (m : ℝ) * T ≤ b := by
    have h1 : (m : ℝ) * T ≤ b - a := by
      calc (m : ℝ) * T ≤ ((b - a) / T) * T := mul_le_mul_of_nonneg_right hm_le hTpos.le
        _ = b - a := by field_simp
    linarith
  have hleib : ∫ t in a..b, |Real.sin (N * t + θ)|
      = (∫ t in a..(a + (m : ℝ) * T), |Real.sin (N * t + θ)|)
        + ∫ t in (a + (m : ℝ) * T)..b, |Real.sin (N * t + θ)| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hgcont.intervalIntegrable _ _) (hgcont.intervalIntegrable _ _)]
  have hnonneg : 0 ≤ ∫ t in (a + (m : ℝ) * T)..b, |Real.sin (N * t + θ)| :=
    intervalIntegral.integral_nonneg hamT (fun t _ => abs_nonneg _)
  have hper_int : ∫ t in a..(a + (m : ℝ) * T), |Real.sin (N * t + θ)| = (m : ℝ) * (2 / N) := by
    rw [intervalIntegral_add_nat_mul_period hper hgcont a m,
      hper.intervalIntegral_add_eq a 0, zero_add, intervalIntegral_abs_sin_mul_add_period_eq hN θ]
  have h3 : ((b - a) / T - 1) * (2 / N) = 2 * (b - a) / Real.pi - 2 / N := by
    rw [hT]; field_simp
  have h4 : 2 / N ≤ (b - a) / Real.pi := by
    rw [← sub_nonneg]
    have he : (b - a) / Real.pi - 2 / N = (N * (b - a) - 2 * Real.pi) / (N * Real.pi) := by
      field_simp
    rw [he]
    exact div_nonneg (by linarith) (by positivity)
  have hkey : (b - a) / Real.pi ≤ (m : ℝ) * (2 / N) := by
    have h2 : ((b - a) / T - 1) * (2 / N) ≤ (m : ℝ) * (2 / N) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith
    calc (b - a) / Real.pi = 2 * (b - a) / Real.pi - (b - a) / Real.pi := by ring
      _ ≤ 2 * (b - a) / Real.pi - 2 / N := by linarith [h4]
      _ = ((b - a) / T - 1) * (2 / N) := h3.symm
      _ ≤ (m : ℝ) * (2 / N) := h2
  rw [hleib]
  linarith [hkey, hper_int, hnonneg]
/-! ## 二、有限乘积积分与 `L^1` 半范数的积分表示 -/

/-- **有限乘积积分**（Fubini 的有限乘积形式）：

`∫_{ℝ^n} ∏_i f_i(x_i) dx = ∏_i ∫_{ℝ} f_i`。

用 `PiLp.volume_preserving_toLp` 把 `EuclideanSpace ℝ (Fin n)` 的 `volume` 换到
`Fin n → ℝ` 上（后者按定义是乘积测度 `Measure.pi`），再用
`integral_fintype_prod_eq_prod`。 -/
theorem integral_prod_coord {f : Fin n → ℝ → ℝ} (_hf : ∀ i, Integrable (f i) volume) :
    ∫ x : EuclideanSpace ℝ (Fin n), (∏ i, f i (x i)) = ∏ i, ∫ t, f i t := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  have hcongr : (fun x : Fin n → ℝ =>
        ∏ i, f i ((WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) i))
      = fun x : Fin n → ℝ => ∏ i, f i (x i) := by
    funext x
    exact Finset.prod_congr rfl (fun i _ => by rw [PiLp.toLp_apply])
  rw [hcongr]
  exact integral_fintype_prod_volume_eq_prod f

/-- **`L^1` 半范数即绝对值的积分**（可积函数）。 -/
theorem eLpNorm_one_eq_ofReal_integral {f : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set _}
    (hf : Integrable f (volume.restrict s)) :
    eLpNorm f 1 (volume.restrict s) = ENNReal.ofReal (∫ x in s, |f x|) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  have h1 : ∀ x, ‖f x‖ₑ = ENNReal.ofReal |f x| := fun x => Real.eNorm_eq_ofReal_abs (f x)
  simp only [h1]
  exact (ofReal_integral_eq_lintegral_ofReal hf.abs
    (Eventually.of_forall fun x => abs_nonneg (f x))).symm

/-! ## 三、乘积形式的检验函数

笔记第 2031–2036 行只要求「取非零函数 `\varphi\in C_c^\infty(B(x_0,r))`」。为了计算
`\int|\varphi|\,|\sin(Nx_1+\theta)|`，这里取**乘积形式**的特殊见证
`\varphi(x) = \prod_i\psi_i(x_i)`，其中 `\psi_i` 是 `x_{0,i}` 处的 `C^\infty` bump 函数。
这样 `|\varphi(x)| = \prod_i|\psi_i(x_i)|`，被积函数是各坐标函数之积，可以用
`integral_prod_coord` 拆成乘积（笔记只要求「取非零 `\varphi`」，取这个特殊见证即可）。 -/

/-- 乘积形式检验函数的一维因子：`c` 处、内半径 `rIn`、外半径 `rOut` 的 bump 函数。 -/
noncomputable def winfBump (c : ℝ) (rIn rOut : ℝ) (h1 : 0 < rIn) (h2 : rIn < rOut) :
    ContDiffBump c :=
  ⟨rIn, rOut, h1, h2⟩

/-- **乘积形式的检验函数** `φ(x) = ∏_i ψ_i(x_i)`
（`ψ_i` 是 `x₀ i` 处的 bump：`ψ_i ≡ 1` 于 `closedBall (x₀ i) rIn`、
`tsupport ψ_i = closedBall (x₀ i) rOut`、`0 ≤ ψ_i ≤ 1`）。 -/
noncomputable def winfTest (x₀ : EuclideanSpace ℝ (Fin n)) {rIn rOut : ℝ}
    (h1 : 0 < rIn) (h2 : rIn < rOut) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => ∏ i, winfBump (x₀ i) rIn rOut h1 h2 (x i)

/-- 有限乘积的 `C^∞` 光滑性。 -/
theorem contDiff_finset_prod {ι : Type*} {m : ℕ} (s : Finset ι) {N : ℕ∞}
    {f : ι → EuclideanSpace ℝ (Fin m) → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ N (f i)) :
    ContDiff ℝ N (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
      have h1 : ContDiff ℝ N (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : ContDiff ℝ N (fun x => ∏ i ∈ s, f i x) :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      simpa [Finset.prod_insert ha] using h1.mul h2

/-- 乘积形式检验函数光滑。 -/
theorem contDiff_winfTest (x₀ : EuclideanSpace ℝ (Fin n)) {rIn rOut : ℝ}
    (h1 : 0 < rIn) (h2 : rIn < rOut) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (winfTest x₀ h1 h2) := by
  classical
  unfold winfTest
  refine contDiff_finset_prod (Finset.univ : Finset (Fin n)) (fun i _ => ?_)
  exact (winfBump (x₀ i) rIn rOut h1 h2).contDiff.comp
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff

/-- 乘积形式检验函数非负。 -/
theorem winfTest_nonneg (x₀ : EuclideanSpace ℝ (Fin n)) {rIn rOut : ℝ}
    (h1 : 0 < rIn) (h2 : rIn < rOut) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ winfTest x₀ h1 h2 x := by
  classical
  unfold winfTest
  exact Finset.prod_nonneg (fun i _ => (winfBump (x₀ i) rIn rOut h1 h2).nonneg)

/-- 乘积形式检验函数在内立方体上等于 `1`。 -/
theorem winfTest_eq_one (x₀ : EuclideanSpace ℝ (Fin n)) {rIn rOut : ℝ}
    (h1 : 0 < rIn) (h2 : rIn < rOut) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i, x i ∈ Metric.closedBall (x₀ i) rIn) :
    winfTest x₀ h1 h2 x = 1 := by
  classical
  unfold winfTest
  exact Finset.prod_eq_one (fun i _ => (winfBump (x₀ i) rIn rOut h1 h2).one_of_mem_closedBall (hx i))

/-- **坐标方体** `{x | ∀ i, x i ∈ closedBall (x₀ i) s}`。 -/
def coordCube (x₀ : EuclideanSpace ℝ (Fin n)) (s : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Metric.closedBall (x₀ i) s}

/-- 乘积形式检验函数的支撑含于外坐标方体。 -/
theorem support_winfTest_subset (x₀ : EuclideanSpace ℝ (Fin n)) {rIn rOut : ℝ}
    (h1 : 0 < rIn) (h2 : rIn < rOut) :
    Function.support (winfTest x₀ h1 h2) ⊆ coordCube x₀ rOut := by
  classical
  intro x hx i
  by_contra hcon
  rw [Metric.mem_closedBall, not_le] at hcon
  refine hx ?_
  unfold winfTest
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    ((winfBump (x₀ i) rIn rOut h1 h2).zero_of_le_dist (le_of_lt hcon))

/-- **坐标方体含于闭球**：`{x | ∀ i, x i ∈ closedBall (x₀ i) s} ⊆ closedBall x₀ ρ`
（当 `0 ≤ s`、`√n·s ≤ ρ`）。 -/
theorem coordCube_subset_closedBall {x₀ : EuclideanSpace ℝ (Fin n)} {s ρ : ℝ}
    (hs : 0 ≤ s) (h : Real.sqrt n * s ≤ ρ) :
    coordCube x₀ s ⊆ Metric.closedBall x₀ ρ := by
  intro x hx
  rw [Metric.mem_closedBall]
  have hxi : ∀ i, |x i - x₀ i| ≤ s := by
    intro i
    have h2 := hx i
    rw [Metric.mem_closedBall, Real.dist_eq] at h2
    exact h2
  have hsum : ∑ i, (x i - x₀ i) ^ 2 ≤ (Real.sqrt n * s) ^ 2 := by
    have h1 : ∀ i, (x i - x₀ i) ^ 2 ≤ s ^ 2 := by
      intro i
      have h3 := hxi i
      nlinarith [abs_nonneg (x i - x₀ i), sq_abs (x i - x₀ i)]
    calc ∑ i, (x i - x₀ i) ^ 2 ≤ ∑ _i : Fin n, s ^ 2 := Finset.sum_le_sum (fun i _ => h1 i)
      _ = n * s ^ 2 := by simp
      _ = (Real.sqrt n * s) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc dist x x₀ = Real.sqrt (∑ i, (x i - x₀ i) ^ 2) := by
        rw [EuclideanSpace.dist_eq]
        simp [Real.dist_eq]
    _ ≤ Real.sqrt ((Real.sqrt n * s) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt n * s := Real.sqrt_sq (by positivity)
    _ ≤ ρ := h

/-- **乘积形式检验函数的闭支撑含于闭球**：`tsupport φ ⊆ closedBall x₀ ρ`
（当 `√n·rOut ≤ ρ`）。 -/
theorem tsupport_winfTest_subset_ball (x₀ : EuclideanSpace ℝ (Fin n)) {rIn rOut : ℝ}
    (h1 : 0 < rIn) (h2 : rIn < rOut) {ρ : ℝ} (h : Real.sqrt n * rOut ≤ ρ) :
    tsupport (winfTest x₀ h1 h2) ⊆ Metric.closedBall x₀ ρ :=
  closure_minimal
    ((support_winfTest_subset x₀ h1 h2).trans
      (coordCube_subset_closedBall (le_of_lt (lt_trans h1 h2)) h))
    Metric.isClosed_closedBall

/-- `|φ(x)|·|sin(N x_{i₀} + θ)|` 写成各坐标函数之积（`integral_prod_coord` 的入口）。 -/
theorem abs_winfTest_mul_sin (x₀ : EuclideanSpace ℝ (Fin n)) {rIn rOut : ℝ}
    (h1 : 0 < rIn) (h2 : rIn < rOut) (i₀ : Fin n) (N θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    |winfTest x₀ h1 h2 x| * |Real.sin (N * x i₀ + θ)|
      = ∏ i, (|winfBump (x₀ i) rIn rOut h1 h2 (x i)|
          * if i = i₀ then |Real.sin (N * x i + θ)| else 1) := by
  classical
  unfold winfTest
  rw [Finset.abs_prod, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

/-- `|φ|` 本身是各坐标绝对值之积。 -/
theorem abs_winfTest (x₀ : EuclideanSpace ℝ (Fin n)) {rIn rOut : ℝ}
    (h1 : 0 < rIn) (h2 : rIn < rOut) (x : EuclideanSpace ℝ (Fin n)) :
    |winfTest x₀ h1 h2 x| = ∏ i, |winfBump (x₀ i) rIn rOut h1 h2 (x i)| := by
  classical
  unfold winfTest
  exact Finset.abs_prod _ _
/-! ## 四、一维因子的下界与 `L^1` 下界

本节对应笔记第 2192–2203 行：`\|D^\beta u_N\|_{L^p} \geq
N^{1/2}\|\varphi\sin(N\cdot+\theta_N)\|_{L^p} - C_{\varphi,p}N^{-1/2}`。
这里先证 `p = 1`，再（第五节）用有限测度集上 `L^1`–`L^p` 的比较提升到任意 `p`。 -/

/-- **一维因子的下界（`\sin` 因子）**：`∫ |ψ(t)|\,|\sin(Nt+\theta)| dt ≥ rIn/π`。

用 `\psi \equiv 1` 于 `closedBall c rIn` 与 `∫_c^{c+rIn}|\sin(Nt+\theta)|dt ≥ rIn/π`
（第一节，条件 `2π ≤ N·rIn`）。 -/
theorem integral_winfBump_mul_sin_ge {c rIn rOut : ℝ} (h1 : 0 < rIn) (h2 : rIn < rOut)
    {N θ : ℝ} (hN : 0 < N) (hNr : 2 * Real.pi ≤ N * rIn) :
    rIn / Real.pi ≤ ∫ t, |winfBump c rIn rOut h1 h2 t| * |Real.sin (N * t + θ)| := by
  have hsin : Continuous (fun t : ℝ => |Real.sin (N * t + θ)|) := by fun_prop
  have hcont : Continuous (fun t : ℝ => |winfBump c rIn rOut h1 h2 t| * |Real.sin (N * t + θ)|) :=
    (winfBump c rIn rOut h1 h2).continuous.abs.mul hsin
  have hsupp : HasCompactSupport
      (fun t : ℝ => |winfBump c rIn rOut h1 h2 t| * |Real.sin (N * t + θ)|) :=
    (winfBump c rIn rOut h1 h2).hasCompactSupport.abs.mul_right
  have hint : Integrable (fun t : ℝ => |winfBump c rIn rOut h1 h2 t| * |Real.sin (N * t + θ)|) :=
    hcont.integrable_of_hasCompactSupport hsupp
  have hnn : 0 ≤ᵐ[volume]
      (fun t : ℝ => |winfBump c rIn rOut h1 h2 t| * |Real.sin (N * t + θ)|) :=
    Eventually.of_forall fun t => by positivity
  have hstep1 : ∫ t in c..(c + rIn), |winfBump c rIn rOut h1 h2 t| * |Real.sin (N * t + θ)|
      ≤ ∫ t, |winfBump c rIn rOut h1 h2 t| * |Real.sin (N * t + θ)| := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hint hnn
  have hstep2 : ∫ t in c..(c + rIn), |winfBump c rIn rOut h1 h2 t| * |Real.sin (N * t + θ)|
      = ∫ t in c..(c + rIn), |Real.sin (N * t + θ)| := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hmem : t ∈ Metric.closedBall c rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff]
      constructor <;> linarith [ht.1, ht.2]
    rw [(winfBump c rIn rOut h1 h2).one_of_mem_closedBall hmem]
    simp
  have hstep3 : rIn / Real.pi ≤ ∫ t in c..(c + rIn), |Real.sin (N * t + θ)| := by
    have h := integral_abs_sin_mul_add_ge (θ := θ) hN (a := c) (b := c + rIn) (by linarith)
      (by simpa using hNr)
    simpa [add_sub_cancel_left] using h
  linarith [hstep1, hstep2 ▸ hstep3]

/-- **一维因子的下界（无 `\sin` 因子）**：`∫ |ψ(t)| dt ≥ rIn/π`。 -/
theorem integral_winfBump_abs_ge {c rIn rOut : ℝ} (h1 : 0 < rIn) (h2 : rIn < rOut) :
    rIn / Real.pi ≤ ∫ t, |winfBump c rIn rOut h1 h2 t| := by
  have hcont : Continuous (fun t : ℝ => |winfBump c rIn rOut h1 h2 t|) :=
    (winfBump c rIn rOut h1 h2).continuous.abs
  have hsupp : HasCompactSupport (fun t : ℝ => |winfBump c rIn rOut h1 h2 t|) :=
    (winfBump c rIn rOut h1 h2).hasCompactSupport.abs
  have hint : Integrable (fun t : ℝ => |winfBump c rIn rOut h1 h2 t|) :=
    hcont.integrable_of_hasCompactSupport hsupp
  have hnn : 0 ≤ᵐ[volume] (fun t : ℝ => |winfBump c rIn rOut h1 h2 t|) :=
    Eventually.of_forall fun t => abs_nonneg _
  have hstep1 : ∫ t in c..(c + rIn), |winfBump c rIn rOut h1 h2 t|
      ≤ ∫ t, |winfBump c rIn rOut h1 h2 t| := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hint hnn
  have hstep2 : ∫ t in c..(c + rIn), |winfBump c rIn rOut h1 h2 t| = rIn := by
    have hcongr : ∫ t in c..(c + rIn), |winfBump c rIn rOut h1 h2 t|
        = ∫ t in c..(c + rIn), (1 : ℝ) := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le (by linarith)] at ht
      have hmem : t ∈ Metric.closedBall c rIn := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff]
        constructor <;> linarith [ht.1, ht.2]
      rw [(winfBump c rIn rOut h1 h2).one_of_mem_closedBall hmem]
      simp
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h3 : rIn / Real.pi ≤ rIn := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith
  linarith [hstep1, hstep2, h3]

/-- **乘积形式检验函数的 `|\varphi|\cdot|\sin|` 积分下界**：

`∫_{\mathbb R^n}|\varphi(x)|\,|\sin(Nx_{i_0}+\theta)|dx ≥ (rIn/π)^n`。 -/
theorem integral_abs_winfTest_mul_sin_ge {x₀ : EuclideanSpace ℝ (Fin n)} {rIn rOut : ℝ}
    (h1 : 0 < rIn) (h2 : rIn < rOut) {i₀ : Fin n} {N θ : ℝ}
    (hN : 0 < N) (hNr : 2 * Real.pi ≤ N * rIn) :
    (rIn / Real.pi) ^ n
      ≤ ∫ x, |winfTest x₀ h1 h2 x| * |Real.sin (N * x i₀ + θ)| := by
  classical
  have hint : ∀ i : Fin n, Integrable (fun t : ℝ => |winfBump (x₀ i) rIn rOut h1 h2 t|
      * if i = i₀ then |Real.sin (N * t + θ)| else 1) := by
    intro i
    by_cases hi : i = i₀
    · have hEq : (fun t : ℝ => |winfBump (x₀ i) rIn rOut h1 h2 t|
          * if i = i₀ then |Real.sin (N * t + θ)| else 1)
          = fun t => |winfBump (x₀ i) rIn rOut h1 h2 t| * |Real.sin (N * t + θ)| := by
        funext t; simp [hi]
      rw [hEq]
      have hsin : Continuous (fun t : ℝ => |Real.sin (N * t + θ)|) := by fun_prop
      exact (((winfBump (x₀ i) rIn rOut h1 h2).continuous.abs.mul hsin).integrable_of_hasCompactSupport
        ((winfBump (x₀ i) rIn rOut h1 h2).hasCompactSupport.abs.mul_right))
    · have hEq : (fun t : ℝ => |winfBump (x₀ i) rIn rOut h1 h2 t|
          * if i = i₀ then |Real.sin (N * t + θ)| else 1)
          = fun t => |winfBump (x₀ i) rIn rOut h1 h2 t| := by
        funext t; simp [hi]
      rw [hEq]
      exact (winfBump (x₀ i) rIn rOut h1 h2).continuous.abs.integrable_of_hasCompactSupport
        (winfBump (x₀ i) rIn rOut h1 h2).hasCompactSupport.abs
  have hprod : ∫ x, |winfTest x₀ h1 h2 x| * |Real.sin (N * x i₀ + θ)|
      = ∏ i, ∫ t, |winfBump (x₀ i) rIn rOut h1 h2 t|
          * (if i = i₀ then |Real.sin (N * t + θ)| else 1) := by
    rw [← integral_prod_coord (n := n) hint]
    exact integral_congr_ae
      (Eventually.of_forall fun x => abs_winfTest_mul_sin x₀ h1 h2 i₀ N θ x)
  rw [hprod]
  have hfac : ∀ i : Fin n, rIn / Real.pi
      ≤ ∫ t, |winfBump (x₀ i) rIn rOut h1 h2 t|
          * (if i = i₀ then |Real.sin (N * t + θ)| else 1) := by
    intro i
    by_cases hi : i = i₀
    · have hEq : (fun t : ℝ => |winfBump (x₀ i) rIn rOut h1 h2 t|
          * if i = i₀ then |Real.sin (N * t + θ)| else 1)
          = fun t => |winfBump (x₀ i) rIn rOut h1 h2 t| * |Real.sin (N * t + θ)| := by
        funext t; simp [hi]
      rw [hEq]
      exact integral_winfBump_mul_sin_ge h1 h2 hN hNr
    · have hEq : (fun t : ℝ => |winfBump (x₀ i) rIn rOut h1 h2 t|
          * if i = i₀ then |Real.sin (N * t + θ)| else 1)
          = fun t => |winfBump (x₀ i) rIn rOut h1 h2 t| := by
        funext t; simp [hi]
      rw [hEq]
      exact integral_winfBump_abs_ge h1 h2
  calc (rIn / Real.pi) ^ n = ∏ _i : Fin n, (rIn / Real.pi) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i, ∫ t, |winfBump (x₀ i) rIn rOut h1 h2 t|
          * (if i = i₀ then |Real.sin (N * t + θ)| else 1) :=
        Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hfac i)
/-! ## 五、`L^1` 下界（笔记第 2192–2203 行）

把第三节的乘积积分下界、`S02m` 的主项分解、第一节的误差项界拼起来。
为避免局部定义导致的大项归一化，这里拆成三条独立引理，陈述中的项都写成显式形式。 -/

/-- **Step D2 的逐点形式**（`S02m` 主项分解的专门化，相位取 `(k+1)\pi/2`）。 -/
theorem pointwise_sub_main_le {k : ℕ} {i₀ : Fin n} {x₀ : EuclideanSpace ℝ (Fin n)}
    {rIn rOut : ℝ} (h1 : 0 < rIn) (h2 : rIn < rOut) {β : MultiIndex n}
    (hβlen : β.length = k + 1) (hβcoord : ∀ j ∈ β, j = i₀) {N : ℕ} (hN : 1 ≤ N)
    (x : EuclideanSpace ℝ (Fin n)) :
    |iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β x
        - Real.sqrt (N : ℝ) * (winfTest x₀ h1 h2 x
            * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2))|
      ≤ (1 / Real.sqrt (N : ℝ)) *
          ∑ σ : Mask β, |iterDeriv (winfTest x₀ h1 h2) (subIdx β σ) x| :=
  @abs_iterDeriv_winfOsc_sub_main_le_aux n k (winfTest x₀ h1 h2) (contDiff_winfTest x₀ h1 h2)
    i₀ β hβlen hβcoord N hN x


/-- 乘积形式检验函数有紧支撑（无需关于 `ρ` 的假设：其闭支撑含于坐标方体，后者有界）。 -/
theorem hasCompactSupport_winfTest (x₀ : EuclideanSpace ℝ (Fin n)) {rIn rOut : ℝ}
    (h1 : 0 < rIn) (h2 : rIn < rOut) : HasCompactSupport (winfTest x₀ h1 h2) :=
  (isCompact_closedBall x₀ (Real.sqrt n * rOut)).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal
      ((support_winfTest_subset x₀ h1 h2).trans
        (coordCube_subset_closedBall (le_of_lt (lt_trans h1 h2)) le_rfl))
      Metric.isClosed_closedBall)

/-- 实数的三角不等式形式：`|b| ≤ |a| + |a - b|`。 -/
theorem abs_le_abs_add_abs_sub (a b : ℝ) : |b| ≤ |a| + |a - b| := by
  have h : b = a + (b - a) := by ring
  conv_lhs => rw [h]
  calc |a + (b - a)| ≤ |a| + |b - a| := abs_add_le _ _
    _ = |a| + |a - b| := by rw [abs_sub_comm]

/-- **Step D1（主项下界，笔记 (5.2) 式的 `N^{1/2}\|\varphi\sin\|` 项）**：

`∫_{closedBall x₀ ρ}|\sqrt N(\varphi(x)\sin(Nx_{i_0}+\theta))|dx ≥ \sqrt N(rIn/\pi)^n`
（条件：`tsupport φ ⊆ closedBall x₀ ρ`，即 `√n·rOut ≤ ρ`；`2π ≤ N·rIn`）。 -/
theorem integral_abs_main_lower {i₀ : Fin n} {x₀ : EuclideanSpace ℝ (Fin n)} {ρ rIn rOut : ℝ}
    (h1 : 0 < rIn) (h2 : rIn < rOut) (hrOut : Real.sqrt n * rOut ≤ ρ) {N : ℕ} (hN : 1 ≤ N)
    {θ : ℝ} (hNr : 2 * Real.pi ≤ (N : ℝ) * rIn) :
    Real.sqrt (N : ℝ) * (rIn / Real.pi) ^ n
      ≤ ∫ x in Metric.closedBall x₀ ρ,
          |Real.sqrt (N : ℝ) * (winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + θ))| := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  -- 被积函数逐点等于 `√N·(|φ|·|sin|)`
  have hg : ∀ x, |Real.sqrt (N : ℝ) * (winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + θ))|
      = Real.sqrt (N : ℝ) *
        (|winfTest x₀ h1 h2 x| * |Real.sin ((N : ℝ) * x i₀ + θ)|) := by
    intro x
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (N : ℝ))]
  -- 区间积分 = 全空间积分
  have hsuppB : ∀ x, x ∉ Metric.closedBall x₀ ρ →
      |winfTest x₀ h1 h2 x| * |Real.sin ((N : ℝ) * x i₀ + θ)| = 0 := by
    intro x hx
    have hsub : tsupport (winfTest x₀ h1 h2) ⊆ Metric.closedBall x₀ ρ :=
      tsupport_winfTest_subset_ball x₀ h1 h2 hrOut
    have hφzero : winfTest x₀ h1 h2 x = 0 := by
      by_contra hne
      exact hx (hsub (subset_tsupport _ (by simpa [Function.mem_support] using hne)))
    rw [hφzero]
    simp
  have hB_eq : ∫ x in Metric.closedBall x₀ ρ,
        (|winfTest x₀ h1 h2 x| * |Real.sin ((N : ℝ) * x i₀ + θ)|)
      = ∫ x, (|winfTest x₀ h1 h2 x| * |Real.sin ((N : ℝ) * x i₀ + θ)|) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hsuppB
  have hprod : (rIn / Real.pi) ^ n
      ≤ ∫ x, (|winfTest x₀ h1 h2 x| * |Real.sin ((N : ℝ) * x i₀ + θ)|) :=
    integral_abs_winfTest_mul_sin_ge h1 h2 hNpos hNr (i₀ := i₀) (θ := θ)
  calc Real.sqrt (N : ℝ) * (rIn / Real.pi) ^ n
      ≤ Real.sqrt (N : ℝ) *
          ∫ x, (|winfTest x₀ h1 h2 x| * |Real.sin ((N : ℝ) * x i₀ + θ)|) :=
        mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg _)
    _ = Real.sqrt (N : ℝ) *
          ∫ x in Metric.closedBall x₀ ρ,
            (|winfTest x₀ h1 h2 x| * |Real.sin ((N : ℝ) * x i₀ + θ)|) := by rw [hB_eq]
    _ = ∫ x in Metric.closedBall x₀ ρ,
          (Real.sqrt (N : ℝ) *
            (|winfTest x₀ h1 h2 x| * |Real.sin ((N : ℝ) * x i₀ + θ)|)) := by
        rw [integral_const_mul]
    _ = ∫ x in Metric.closedBall x₀ ρ,
          |Real.sqrt (N : ℝ) * (winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + θ))| := by
        rw [funext hg]

/-- **Step D2（误差项积分界，笔记第 2163–2189 行）**：

`∫_{closedBall x₀ ρ}|D^\beta u_N - N^{1/2}\varphi\sin(Nx_{i_0}+\text{相位})|dx
≤ N^{-1/2}Σ_σ∫|D^σ\varphi|`。 -/
theorem integral_abs_sub_main_le {k : ℕ} {i₀ : Fin n} {x₀ : EuclideanSpace ℝ (Fin n)}
    {rIn rOut : ℝ} (h1 : 0 < rIn) (h2 : rIn < rOut) {β : MultiIndex n}
    (hβlen : β.length = k + 1) (hβcoord : ∀ j ∈ β, j = i₀) {N : ℕ} (hN : 1 ≤ N)
    {ρ : ℝ} :
    ∫ x in Metric.closedBall x₀ ρ,
        |iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β x
          - Real.sqrt (N : ℝ) *
            (winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2))|
      ≤ (1 / Real.sqrt (N : ℝ)) *
          ∑ σ : Mask β, ∫ x, |iterDeriv (winfTest x₀ h1 h2) (subIdx β σ) x| := by
  classical
  have hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (winfTest x₀ h1 h2) := contDiff_winfTest x₀ h1 h2
  have hφc : HasCompactSupport (winfTest x₀ h1 h2) := hasCompactSupport_winfTest x₀ h1 h2
  have hFcd : ContDiff ℝ (↑(⊤ : ℕ∞))
      (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) :=
    contDiff_iterDeriv (contDiff_winfOsc hφcd k i₀ N) β
  have hFc : HasCompactSupport (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) :=
    hasCompactSupport_iterDeriv (hasCompactSupport_winfOsc hφc k i₀ N) β
  have hFintB : Integrable (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β)
      (volume.restrict (Metric.closedBall x₀ ρ)) :=
    (hFcd.continuous.integrable_of_hasCompactSupport hFc).mono_measure Measure.restrict_le_self
  have hsin : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
      Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2)) := by
    have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin n) => x i₀) :=
      (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
    have h1' : Continuous (fun x : EuclideanSpace ℝ (Fin n) => (N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2) :=
      ((continuous_const.mul hproj).add continuous_const).add continuous_const
    simpa [Function.comp_def] using Real.continuous_sin.comp h1'
  have hAint : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2)) volume :=
    (hφcd.continuous.mul hsin).integrable_of_hasCompactSupport hφc.mul_right
  have hMintB : Integrable (fun x : EuclideanSpace ℝ (Fin n) => Real.sqrt (N : ℝ) *
      (winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2)))
      (volume.restrict (Metric.closedBall x₀ ρ)) :=
    (hAint.const_mul _).mono_measure Measure.restrict_le_self
  -- 逐点误差界（`S02m` 的主项分解）
  have hRpt : ∀ x, |iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β x
        - Real.sqrt (N : ℝ) *
          (winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2))|
      ≤ (1 / Real.sqrt (N : ℝ)) *
          ∑ σ : Mask β, |iterDeriv (winfTest x₀ h1 h2) (subIdx β σ) x| :=
    fun x => pointwise_sub_main_le h1 h2 hβlen hβcoord hN x
  have hRintB : Integrable (fun x => (1 / Real.sqrt (N : ℝ)) *
      ∑ σ : Mask β, |iterDeriv (winfTest x₀ h1 h2) (subIdx β σ) x|)
      (volume.restrict (Metric.closedBall x₀ ρ)) := by
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum Finset.univ (fun σ _ => ?_)
    exact (((contDiff_iterDeriv hφcd (subIdx β σ)).continuous.abs).integrable_of_hasCompactSupport
      (hasCompactSupport_iterDeriv hφc (subIdx β σ)).abs).mono_measure Measure.restrict_le_self
  have hstep1 : ∫ x in Metric.closedBall x₀ ρ, |iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β x
        - Real.sqrt (N : ℝ) *
          (winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2))| ≤
      ∫ x in Metric.closedBall x₀ ρ, (1 / Real.sqrt (N : ℝ)) *
        ∑ σ : Mask β, |iterDeriv (winfTest x₀ h1 h2) (subIdx β σ) x| :=
    integral_mono ((hFintB.sub hMintB).abs) hRintB hRpt
  have hstep2 : ∫ x in Metric.closedBall x₀ ρ, (1 / Real.sqrt (N : ℝ)) *
        ∑ σ : Mask β, |iterDeriv (winfTest x₀ h1 h2) (subIdx β σ) x|
      = (1 / Real.sqrt (N : ℝ)) *
        ∫ x in Metric.closedBall x₀ ρ,
          ∑ σ : Mask β, |iterDeriv (winfTest x₀ h1 h2) (subIdx β σ) x| :=
    integral_const_mul _ _
  have hS_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      ∑ σ : Mask β, |iterDeriv (winfTest x₀ h1 h2) (subIdx β σ) x|) volume :=
    integrable_finsetSum (μ := volume) Finset.univ (fun σ _ =>
      Continuous.integrable_of_hasCompactSupport (μ := volume)
        ((contDiff_iterDeriv hφcd (subIdx β σ)).continuous.abs)
        (hasCompactSupport_iterDeriv hφc (subIdx β σ)).abs)
  have hstep3 : ∫ x in Metric.closedBall x₀ ρ,
        ∑ σ : Mask β, |iterDeriv (winfTest x₀ h1 h2) (subIdx β σ) x|
      ≤ ∑ σ : Mask β, ∫ x, |iterDeriv (winfTest x₀ h1 h2) (subIdx β σ) x| := by
    refine (setIntegral_le_integral hS_int
      (Eventually.of_forall fun x => Finset.sum_nonneg (fun σ _ => abs_nonneg _))).trans ?_
    exact (integral_finsetSum (μ := volume) Finset.univ (fun σ _ =>
      Continuous.integrable_of_hasCompactSupport (μ := volume)
        ((contDiff_iterDeriv hφcd (subIdx β σ)).continuous.abs)
        (hasCompactSupport_iterDeriv hφc (subIdx β σ)).abs)).le
  calc ∫ x in Metric.closedBall x₀ ρ, |iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β x
        - Real.sqrt (N : ℝ) *
          (winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2))| 
      ≤ (1 / Real.sqrt (N : ℝ)) *
        ∫ x in Metric.closedBall x₀ ρ,
          ∑ σ : Mask β, |iterDeriv (winfTest x₀ h1 h2) (subIdx β σ) x| := hstep1.trans hstep2.le
    _ ≤ (1 / Real.sqrt (N : ℝ)) *
        ∑ σ : Mask β, ∫ x, |iterDeriv (winfTest x₀ h1 h2) (subIdx β σ) x| :=
        mul_le_mul_of_nonneg_left hstep3 (by positivity)

/-- **`L^1` 下界（笔记第 2192–2203 行，`p = 1`）**：

对乘积形式的检验函数 `φ = winfTest x₀ h1 h2`（`tsupport φ ⊆ closedBall x₀ ρ ⊆ Ω`），
存在 `N₀` 使 `N ≥ N₀` 时 `‖D^β u_N‖_{L^1(Ω)} ≥ ((rIn/π)^n/2)·√N`。 -/
theorem exists_eLpNorm_one_lower_winfOsc {k : ℕ} {i₀ : Fin n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ rIn rOut : ℝ}
    (h1 : 0 < rIn) (h2 : rIn < rOut) (hrOut : Real.sqrt n * rOut ≤ ρ)
    {β : MultiIndex n} (hβlen : β.length = k + 1) (hβcoord : ∀ j ∈ β, j = i₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ((rIn / Real.pi) ^ n / 2) * Real.sqrt (N : ℝ) ≤
        (eLpNorm (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) 1
          (volume.restrict (Metric.closedBall x₀ ρ))).toReal := by
  classical
  -- 误差常数
  set C : ℝ := ∑ σ : Mask β, ∫ x, |iterDeriv (winfTest x₀ h1 h2) (subIdx β σ) x| with hCdef
  have hApos : 0 < (rIn / Real.pi) ^ n := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt
    (max (2 * C / (rIn / Real.pi) ^ n) (2 * Real.pi / rIn) + 1)
  refine ⟨N₀, fun N hN => ?_⟩
  have hNR : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNgt : max (2 * C / (rIn / Real.pi) ^ n) (2 * Real.pi / rIn) < (N : ℝ) := by linarith
  have hNr : 2 * Real.pi ≤ (N : ℝ) * rIn := by
    have h2' : 2 * Real.pi / rIn < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hNgt
    rw [div_lt_iff₀ h1] at h2'
    linarith
  have hNC : 2 * C ≤ (N : ℝ) * (rIn / Real.pi) ^ n := by
    have h2' : 2 * C / (rIn / Real.pi) ^ n < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hNgt
    rw [div_lt_iff₀ hApos] at h2'
    linarith
  have hN1 : 1 ≤ N := by
    have h1' : (1 : ℝ) < (N : ℝ) := by
      have h2' : 0 < 2 * Real.pi / rIn := by positivity
      have h2'' : 0 < max (2 * C / (rIn / Real.pi) ^ n) (2 * Real.pi / rIn) :=
        lt_of_lt_of_le h2' (le_max_right _ _)
      linarith
    exact_mod_cast le_of_lt h1'
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN1)
  have hsN : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  -- 两条积分估计
  have hA := @integral_abs_main_lower n i₀ x₀ ρ rIn rOut h1 h2 hrOut N hN1
    (k * (Real.pi / 2) + Real.pi / 2) hNr
  simp only [← add_assoc] at hA
  have hB := @integral_abs_sub_main_le n k i₀ x₀ rIn rOut h1 h2 β hβlen hβcoord N hN1 ρ
  rw [← hCdef] at hB
  -- 三角不等式
  have hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (winfTest x₀ h1 h2) := contDiff_winfTest x₀ h1 h2
  have hφc : HasCompactSupport (winfTest x₀ h1 h2) := hasCompactSupport_winfTest x₀ h1 h2
  have hFcd : ContDiff ℝ (↑(⊤ : ℕ∞))
      (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) :=
    contDiff_iterDeriv (contDiff_winfOsc hφcd k i₀ N) β
  have hFc : HasCompactSupport (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) :=
    hasCompactSupport_iterDeriv (hasCompactSupport_winfOsc hφc k i₀ N) β
  have hFintB : Integrable (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β)
      (volume.restrict (Metric.closedBall x₀ ρ)) :=
    (hFcd.continuous.integrable_of_hasCompactSupport hFc).mono_measure Measure.restrict_le_self
  have htr : ∀ x, |Real.sqrt (N : ℝ) *
        (winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2))|
      ≤ |iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β x|
        + |iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β x - Real.sqrt (N : ℝ) *
          (winfTest x₀ h1 h2 x
            * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2))| :=
    fun x => abs_le_abs_add_abs_sub _ _
  have hint3 : Integrable (fun x => |Real.sqrt (N : ℝ) *
      (winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2))|)
      (volume.restrict (Metric.closedBall x₀ ρ)) := by
    have hsin : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2)) := by
      have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin n) => x i₀) :=
        (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
      have h1' : Continuous (fun x : EuclideanSpace ℝ (Fin n) => (N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2) :=
        ((continuous_const.mul hproj).add continuous_const).add continuous_const
      simpa [Function.comp_def] using Real.continuous_sin.comp h1'
    have hM : Integrable (fun x : EuclideanSpace ℝ (Fin n) => Real.sqrt (N : ℝ) *
        (winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2))) volume :=
      ((hφcd.continuous.mul hsin).integrable_of_hasCompactSupport hφc.mul_right).const_mul _
    exact hM.abs.mono_measure Measure.restrict_le_self
  have hint2 : Integrable (fun x =>
      |iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β x - Real.sqrt (N : ℝ) *
        (winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2))|)
      (volume.restrict (Metric.closedBall x₀ ρ)) := by
    have hsin : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2)) := by
      have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin n) => x i₀) :=
        (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
      have h1' : Continuous (fun x : EuclideanSpace ℝ (Fin n) => (N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2) :=
        ((continuous_const.mul hproj).add continuous_const).add continuous_const
      simpa [Function.comp_def] using Real.continuous_sin.comp h1'
    have hM : Integrable (fun x : EuclideanSpace ℝ (Fin n) => Real.sqrt (N : ℝ) *
        (winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2))) volume :=
      ((hφcd.continuous.mul hsin).integrable_of_hasCompactSupport hφc.mul_right).const_mul _
    exact (hFcd.continuous.integrable_of_hasCompactSupport hFc).sub hM |>.abs.mono_measure
      Measure.restrict_le_self
  have hTri : ∫ x in Metric.closedBall x₀ ρ,
        |Real.sqrt (N : ℝ) * (winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2))| 
      ≤ (∫ x in Metric.closedBall x₀ ρ,
          |iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β x|)
        + ∫ x in Metric.closedBall x₀ ρ,
          |iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β x - Real.sqrt (N : ℝ) *
            (winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2))| := by
    have hmono : ∫ x in Metric.closedBall x₀ ρ,
          |Real.sqrt (N : ℝ) * (winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2))| 
        ≤ ∫ x in Metric.closedBall x₀ ρ,
          (|iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β x|
            + |iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β x - Real.sqrt (N : ℝ) *
              (winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2))|) :=
      integral_mono hint3 (hFintB.abs.add hint2) htr
    have hsplit : ∫ x in Metric.closedBall x₀ ρ,
          (|iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β x|
            + |iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β x - Real.sqrt (N : ℝ) *
              (winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2))|)
        = (∫ x in Metric.closedBall x₀ ρ,
            |iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β x|)
          + ∫ x in Metric.closedBall x₀ ρ,
            |iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β x - Real.sqrt (N : ℝ) *
              (winfTest x₀ h1 h2 x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2))| :=
      integral_add hFintB.abs hint2
    linarith [hmono, hsplit]
  -- 合成
  have hKey : Real.sqrt (N : ℝ) * (rIn / Real.pi) ^ n - (1 / Real.sqrt (N : ℝ)) * C
      ≤ ∫ x in Metric.closedBall x₀ ρ,
          |iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β x| := by
    linarith [hA, hB, hTri]
  have hCNle : (1 / Real.sqrt (N : ℝ)) * C
      ≤ (Real.sqrt (N : ℝ) / 2) * (rIn / Real.pi) ^ n := by
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := by
      rw [← pow_two, Real.sq_sqrt hNpos.le]
    have e : (1 / Real.sqrt (N : ℝ)) * C = C / Real.sqrt (N : ℝ) := by ring
    rw [e, div_le_iff₀ hsN]
    have e2 : (Real.sqrt (N : ℝ) / 2) * (rIn / Real.pi) ^ n * Real.sqrt (N : ℝ)
        = ((N : ℝ) / 2) * (rIn / Real.pi) ^ n := by
      rw [show (Real.sqrt (N : ℝ) / 2) * (rIn / Real.pi) ^ n * Real.sqrt (N : ℝ)
          = ((rIn / Real.pi) ^ n / 2) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) by ring, hsq]
      ring
    rw [e2]
    linarith
  have hfin : ((rIn / Real.pi) ^ n / 2) * Real.sqrt (N : ℝ)
      ≤ ∫ x in Metric.closedBall x₀ ρ,
          |iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β x| := by
    linarith [hKey, hCNle]
  -- 换成 `eLpNorm`
  have hEqOne : eLpNorm (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) 1
        (volume.restrict (Metric.closedBall x₀ ρ))
      = ENNReal.ofReal (∫ x in Metric.closedBall x₀ ρ,
          |iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β x|) :=
    eLpNorm_one_eq_ofReal_integral hFintB
  have hstep : ENNReal.ofReal (((rIn / Real.pi) ^ n / 2) * Real.sqrt (N : ℝ))
      ≤ eLpNorm (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) 1
        (volume.restrict (Metric.closedBall x₀ ρ)) := by
    rw [hEqOne]
    exact ENNReal.ofReal_le_ofReal hfin
  have htop : eLpNorm (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) 1
      (volume.restrict (Metric.closedBall x₀ ρ)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (eLpNorm_mono_measure _ Measure.restrict_le_self)
    exact ((hFcd.continuous.memLp_of_hasCompactSupport hFc).eLpNorm_lt_top).ne
  calc ((rIn / Real.pi) ^ n / 2) * Real.sqrt (N : ℝ)
      = (ENNReal.ofReal (((rIn / Real.pi) ^ n / 2) * Real.sqrt (N : ℝ))).toReal :=
        (ENNReal.toReal_ofReal (by positivity)).symm
    _ ≤ (eLpNorm (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) 1
          (volume.restrict (Metric.closedBall x₀ ρ))).toReal := ENNReal.toReal_mono htop hstep

/-! ## 六、从 `L^1` 提升到任意 `1 ≤ p ≤ ∞`（笔记第 2253–2287 行）

笔记对 `1 ≤ p < ∞` 用 Riemann–Lebesgue 引理、对 `p = ∞` 用取点论证。Lean 改用有限测度集上的
`L^1`–`L^p` 比较 `eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos`（`‖f‖_{L^1(B)} ≤
‖f‖_{L^p(B)}·|B|^{1-1/p}`，`L^p` 空间的标准结论），结论相同。 -/

/-- **`L^p` 下界**：存在 `c > 0` 使 `N` 充分大时 `‖D^β u_N‖_{L^p(Ω)} ≥ c√N`。 -/
theorem exists_eLpNorm_lower_winfOsc {p : ℝ≥0∞} (hp : 1 ≤ p) {k : ℕ} {i₀ : Fin n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ rIn rOut : ℝ} (hρ : 0 < ρ)
    (h1 : 0 < rIn) (h2 : rIn < rOut) (hrOut : Real.sqrt n * rOut ≤ ρ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hball : Metric.closedBall x₀ ρ ⊆ Ω)
    {β : MultiIndex n} (hβlen : β.length = k + 1) (hβcoord : ∀ j ∈ β, j = i₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * Real.sqrt (N : ℝ) ≤
        (eLpNorm (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) p
          (volume.restrict Ω)).toReal := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_eLpNorm_one_lower_winfOsc h1 h2 hrOut hβlen hβcoord
  have hBtop : volume (Metric.closedBall x₀ ρ) < ⊤ := measure_closedBall_lt_top
  have hBpos : 0 < volume (Metric.closedBall x₀ ρ) := Metric.measure_closedBall_pos volume x₀ hρ
  set K : ℝ≥0∞ := (volume (Metric.closedBall x₀ ρ)) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)
    with hKdef
  have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    rw [ENNReal.toReal_one, one_div_one]
    rcases eq_or_ne p ⊤ with hptop | hptop
    · simp [hptop]
    · have hp1 : (1 : ℝ) ≤ p.toReal := by
        have h := ENNReal.toReal_mono hptop hp
        simpa using h
      have h2' : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
      have h4' : 1 / p.toReal ≤ 1 := by
        rw [div_le_one h2']
        exact hp1
      linarith
  have hKpos : 0 < K := ENNReal.rpow_pos_of_nonneg hBpos hexp
  have hKtop : K ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hexp hBtop.ne).ne
  have hKtoReal : 0 < K.toReal := ENNReal.toReal_pos hKpos.ne' hKtop
  refine ⟨((rIn / Real.pi) ^ n / 2) / K.toReal, div_pos (by positivity) hKtoReal, N₀,
    fun N hN => ?_⟩
  have hcont : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) :=
    contDiff_iterDeriv (contDiff_winfOsc (contDiff_winfTest x₀ h1 h2) k i₀ N) β
  have hcs : HasCompactSupport (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) :=
    hasCompactSupport_iterDeriv
      (hasCompactSupport_winfOsc (hasCompactSupport_winfTest x₀ h1 h2) k i₀ N) β
  have hfin_univ : eLpNorm (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) p volume ≠ ⊤ :=
    ((hcont.continuous.memLp_of_hasCompactSupport hcs).eLpNorm_lt_top).ne
  have hBfin : eLpNorm (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) p
      (volume.restrict (Metric.closedBall x₀ ρ)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_univ (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hOfin : eLpNorm (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) p
      (volume.restrict Ω) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_univ (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hHoelder : eLpNorm (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) 1
        (volume.restrict (Metric.closedBall x₀ ρ))
      ≤ eLpNorm (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) p
          (volume.restrict (Metric.closedBall x₀ ρ)) *
        ((volume (Metric.closedBall x₀ ρ)) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
      (μ := volume.restrict (Metric.closedBall x₀ ρ))
      (f := iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) hp
      (by norm_num : (0 : ℝ≥0∞) < 1)
    simpa using h
  rw [← hKdef] at hHoelder
  have htoReal : (eLpNorm (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) 1
        (volume.restrict (Metric.closedBall x₀ ρ))).toReal
      ≤ (eLpNorm (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) p
          (volume.restrict (Metric.closedBall x₀ ρ))).toReal * K.toReal := by
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hBfin hKtop) hHoelder
  have hmain : ((rIn / Real.pi) ^ n / 2) / K.toReal * Real.sqrt (N : ℝ)
      ≤ (eLpNorm (iterDeriv (winfOsc k i₀ (winfTest x₀ h1 h2) N) β) p
          (volume.restrict (Metric.closedBall x₀ ρ))).toReal := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hKtoReal]
    exact (hN₀ N hN).trans htoReal
  exact hmain.trans (ENNReal.toReal_mono hOfin
    (eLpNorm_mono_measure _ (Measure.restrict_mono (μ := volume) (ν := volume) hball le_rfl)))

/-! ## 七、主定理：不存在与 Fréchet 拓扑相容的完备范数（笔记第 2261–2305 行） -/

/-- **`proposition:ch05-Winftyp` (2)**（笔记第 1710 行陈述、第 1898–2305 行证明）：

`W^{\infty,p}(\Omega)` 上不存在与 Fréchet 拓扑相容的完备范数，故它一般不是 Banach 空间。

`n = 0` 时 `EuclideanSpace ℝ (Fin 0)` 是单点空间，`\|u\| := |u(0)|` 就是相容的完备范数，
命题按字面为假；故假设 `1 ≤ n`（`S02l` 文件头有说明）。 -/
theorem not_exists_complete_compatible_norm (hn : 1 ≤ n) {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty) (hp : 1 ≤ p) :
    ¬ ∃ N : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ,
        (∀ u, 0 ≤ N u) ∧ (∀ (c : ℝ) (u), N (c • u) = |c| * N u) ∧
        (∀ u v, N (u + v) ≤ N u + N v) ∧
        (∀ u, N u = 0 → u =ᵐ[volume.restrict Ω] 0) ∧
        CompatibleWithFrechet p Ω N := by
  rintro ⟨N, hNnn, hNhom, hNtri, hNpd, hc⟩
  -- ── Step 1（笔记第 1907–1961 行）：单位球包含某个 `W^{k,p}`-球
  obtain ⟨k, ε, hε, hE⟩ := exists_wkpENorm_ball_subset (p := p) (Ω := Ω) hNnn hc
  -- ── Step 2（笔记第 1963–2025 行）：`‖·‖_{W^{k+1,p}} ≤ M‖·‖`
  obtain ⟨M, hMpos, hM⟩ :=
    exists_wkpENorm_succ_le_mul (p := p) (Ω := Ω) hNnn hNhom hNpd hc hp hΩo k
  -- ── 取基点、半径与指标
  obtain ⟨x₀, hx₀⟩ := hΩne
  obtain ⟨ρ, hρ, hρsub⟩ : ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall x₀ ρ ⊆ Ω := by
    obtain ⟨ε', hε'pos, hε'sub⟩ := Metric.isOpen_iff.mp hΩo x₀ hx₀
    refine ⟨ε' / 2, by linarith, ?_⟩
    intro y hy
    apply hε'sub
    rw [Metric.mem_ball]
    have hy' : dist y x₀ ≤ ε' / 2 := by
      simpa [Metric.mem_closedBall] using hy
    linarith
  obtain ⟨i₀⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set rIn : ℝ := ρ / (4 * (Real.sqrt n + 1)) with hrIn
  have hrIn_pos : 0 < rIn := by rw [hrIn]; positivity
  have hrIn_lt : rIn < 2 * rIn := by linarith
  have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg n
  have hden : (0 : ℝ) < 2 * (Real.sqrt n + 1) := by positivity
  have hfrac : Real.sqrt n / (2 * (Real.sqrt n + 1)) ≤ 1 / 2 := by
    rw [div_le_iff₀ hden]
    nlinarith
  have hrOut_le : Real.sqrt n * (2 * rIn) ≤ ρ := by
    have hprod : Real.sqrt n * (2 * rIn) = ρ * (Real.sqrt n / (2 * (Real.sqrt n + 1))) := by
      rw [hrIn]; field_simp; ring
    rw [hprod]
    nlinarith
  -- ── Step 3 (ii)：`L^p` 下界（笔记第 2112–2287 行）
  have hβlen : (List.replicate (k + 1) i₀).length = k + 1 := List.length_replicate
  have hβcoord : ∀ j ∈ List.replicate (k + 1) i₀, j = i₀ :=
    fun j hj => List.eq_of_mem_replicate hj
  obtain ⟨c, hcpos, Nlb, hNlb⟩ :=
    @exists_eLpNorm_lower_winfOsc n p hp k i₀ x₀ ρ rIn (2 * rIn) hρ hrIn_pos hrIn_lt hrOut_le
      Ω hρsub (List.replicate (k + 1) i₀) hβlen hβcoord
  -- ── Step 3 (i)：`‖u_N‖_{W^{k,p}} → 0`（笔记第 2043–2110 行）
  have htend := tendsto_wkpENorm_winfOsc (p := p) (Ω := Ω) hp
    (contDiff_winfTest x₀ hrIn_pos hrIn_lt) (hasCompactSupport_winfTest x₀ hrIn_pos hrIn_lt) k i₀
  have hev1 : ∀ᶠ N : ℕ in atTop,
      (wkpENorm p k Ω (winfOsc k i₀ (winfTest x₀ hrIn_pos hrIn_lt) N)
        (winfOscMem (p := p) (Ω := Ω) (contDiff_winfTest x₀ hrIn_pos hrIn_lt)
          (hasCompactSupport_winfTest x₀ hrIn_pos hrIn_lt) k i₀ N k)).toReal < ε :=
    (tendsto_order.1 htend).2 ε hε
  have hev2 : ∀ᶠ N : ℕ in atTop, M < c * Real.sqrt (N : ℝ) := by
    have h := tendsto_atTop.1 ((tendsto_const_mul_atTop_of_pos hcpos).mpr
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)) (M + 1)
    filter_upwards [h] with N hN
    simp only [Function.comp_apply] at hN
    linarith
  have hevAll : ∀ᶠ N : ℕ in atTop, Nlb ≤ N ∧ M < c * Real.sqrt (N : ℝ) ∧
      (wkpENorm p k Ω (winfOsc k i₀ (winfTest x₀ hrIn_pos hrIn_lt) N)
        (winfOscMem (p := p) (Ω := Ω) (contDiff_winfTest x₀ hrIn_pos hrIn_lt)
          (hasCompactSupport_winfTest x₀ hrIn_pos hrIn_lt) k i₀ N k)).toReal < ε :=
    (eventually_ge_atTop Nlb).and (hev2.and hev1)
  obtain ⟨N₁, hNN, hNM, hNε⟩ := hevAll.exists
  -- ── 矛盾：上界（Step 2）与下界（Step 3 (ii)）
  have hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (winfTest x₀ hrIn_pos hrIn_lt) :=
    contDiff_winfTest x₀ hrIn_pos hrIn_lt
  have hφcs : HasCompactSupport (winfTest x₀ hrIn_pos hrIn_lt) :=
    hasCompactSupport_winfTest x₀ hrIn_pos hrIn_lt
  have hNu : N (winfOsc k i₀ (winfTest x₀ hrIn_pos hrIn_lt) N₁) < 1 :=
    hE _ (winfOscMem (p := p) (Ω := Ω) hφcd hφcs k i₀ N₁) hNε
  have hNtop : wkpENorm p (k + 1) Ω (winfOsc k i₀ (winfTest x₀ hrIn_pos hrIn_lt) N₁)
      (winfOscMem (p := p) (Ω := Ω) hφcd hφcs k i₀ N₁ (k + 1)) ≠ ⊤ :=
    (wkpENorm_lt_top (p := p) (k := k + 1) (Ω := Ω)
      (winfOscMem (p := p) (Ω := Ω) hφcd hφcs k i₀ N₁ (k + 1))).ne
  have hupper : (eLpNorm (iterDeriv (winfOsc k i₀ (winfTest x₀ hrIn_pos hrIn_lt) N₁)
      (List.replicate (k + 1) i₀)) p (volume.restrict Ω)).toReal ≤ M := by
    refine (ENNReal.toReal_mono hNtop (eLpNorm_iterDeriv_le_wkpENorm
      (winfOscMem (p := p) (Ω := Ω) hφcd hφcs k i₀ N₁ (k + 1))
      (contDiff_winfOsc hφcd k i₀ N₁) (le_of_eq hβlen))).trans ?_
    calc (wkpENorm p (k + 1) Ω (winfOsc k i₀ (winfTest x₀ hrIn_pos hrIn_lt) N₁)
          (winfOscMem (p := p) (Ω := Ω) hφcd hφcs k i₀ N₁ (k + 1))).toReal
        ≤ M * N (winfOsc k i₀ (winfTest x₀ hrIn_pos hrIn_lt) N₁) := hM _ _
      _ ≤ M * 1 := by
          nlinarith [hNu, hNnn (winfOsc k i₀ (winfTest x₀ hrIn_pos hrIn_lt) N₁)]
      _ = M := by ring
  have hlower : M < (eLpNorm (iterDeriv (winfOsc k i₀ (winfTest x₀ hrIn_pos hrIn_lt) N₁)
      (List.replicate (k + 1) i₀)) p (volume.restrict Ω)).toReal :=
    lt_of_lt_of_le hNM (hNlb N₁ hNN)
  linarith [hupper, hlower]

end LeanProject.PDE
