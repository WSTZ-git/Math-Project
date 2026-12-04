import MathNote.PDE.WeakDeriv.WkinftyNormCompare

/-!
# `example:ch05-稠密点奇异`：稠密极点型奇异函数

对应 LaTeX：`Chapter-05/section-02.tex:1020`–`1279`，
`\label{example:ch05-稠密点奇异}`。

## 数学设定（从原文提取）

`U ⊆ B⁰(0,1)` 开、`{r_k}_{k≥1} ⊆ U` 可数稠密、`α > 0`、`p ≥ 1` 且 `α p < n`；

* `f_k(x) := |x - r_k|^(-α)`（`x ≠ r_k`）、`f_k(r_k) := 0`；
* `u_m := ∑_{k≤m} 2^(−k) f_k`；`w := lim_m u_m ∈ [0,+∞]`，Levi 定理给 `∫ w^p ≤ C₀^p`；
* `N := {r_k} ∪ {x ∈ U : w(x) = +∞}`，`|N| = 0`；`u := w·1_{U∖N}`（`N` 上取 0）；
* `g_k(x) := -α (x - r_k)/|x - r_k|^(α+2)`、`v_m := ∑_{k≤m} 2^(−k) g_k`；`v_m → v ∈ L^p`；

结论：`u ∈ W^{1,p}(U)`，但 `u` 在 `U` 的**每个非空开子集**上无界。

## 原文三处错误（本文件按正确数学处理）

1. **`section-02.tex:1176` 缺负号**。该链最后一行写作
   `= ∫_U φ_k(y) g_{k,i}(x) dx`，但要得到「`g_{k,i}` 是 `f_k` 的弱偏导数」
   必须是 `∫_U f_k D_iφ = -∫_U φ g_{k,i}`，故末行应为
   `= -∫_U φ_k(y) g_{k,i}(x) dx`。
2. **`section-02.tex:1274` 半径弄错**。写 `x_n ∈ B⁰(r_m, 1/(nρ))`，
   应为 `B⁰(r_m, ρ/n)`。因为要保证 `B⁰(r_m, rad) ⊆ V`
   （而 `V` 只给出 `B⁰(r_m,ρ) ⊆ V`）必须 `rad ≤ ρ`；
   `1/(nρ) ≤ ρ` 需要 `nρ² ≥ 1`（不自动成立），而 `ρ/n ≤ ρ` 恒成立。
3. **`section-02.tex:1276` 极限写法**。写
   `lim_{n→∞} u(x_n) ≥ (1/2^m)|x_n - r_m|^(-α) = +∞`：
   等号左端是常数、右端依赖 `n`，无意义。正确写法：
   `u(x_n) ≥ (1/2^m)|x_n - r_m|^(-α) → +∞`，故 `lim_n u(x_n) = +∞`（从而 `V` 上无界）。

## 本文件的内容

无界性部分**抽象成与级数无关的引理**
`unboundedOn_of_null_pole_dense`：
只需「极点集稠密 + 异常集零测 + 在异常集外有下界 `c m · dist x (r m)^(-α)`」即可。
「级数 ≥ 单项」这一步留给下游实例化。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 1000000 in
/-- **稠密极点 + 零测集 ⟹ 每个非空开子集上无界**（与级数无关的抽象形式）。

设 `U` 开、`r : ℕ → U` 在 `U` 中稠密、`N` 零测且包含所有极点 `r k`，
`u` 在 `U ∖ N` 上被 `c m * dist x (r m) ^ (-α)` 从下方控制（`α > 0`、`c m > 0`）。
则 `u` 在 `U` 的**每个非空开子集** `V` 上无界：`∀ M, ∃ x ∈ V, M < u x`。

证明：取极点 `r m ∈ V`（稠密性），取 `ρ > 0` 使 `ball (r m) ρ ⊆ V`；
对每个 `k`，球 `ball (r m) (min ((ρ - dist (r m) z)/2) (1/(k+1)))` 测度为正而 `N` 零测，
故可取 `x k` 在该球内且不在 `N` 中；于是 `x k ∈ V`、`dist (x k) (r m) ∈ (0, 1/(k+1))`，
由 `α > 0` 得 `dist (x k) (r m) ^ (-α) > (k+1) ^ α → +∞`，故 `u (x k) → +∞`。 -/
theorem unboundedOn_of_null_pole_dense
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)}
    (hdense : ∀ x ∈ U, ∀ ε > 0, ∃ k, dist (r k) x < ε)
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : volume N = 0)
    (hrN : ∀ k, r k ∈ N)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℕ → ℝ} (hc : ∀ m, 0 < c m)
    {α : ℝ} (hα : 0 < α)
    (hlb : ∀ x ∈ U, x ∉ N → ∀ m : ℕ, c m * dist x (r m) ^ (-α) ≤ u x) :
    ∀ (V : Set (EuclideanSpace ℝ (Fin n))), IsOpen V → V ⊆ U → V.Nonempty →
      ∀ M : ℝ, ∃ x ∈ V, M < u x := by
  intro V hVo hVU hVne M
  -- 取圆心 `z ∈ V`、半径 `ρ`，以及落在 `V` 内的极点 `r m`
  obtain ⟨z, hzV⟩ := hVne
  obtain ⟨ρ, hρ0, hρV⟩ := Metric.isOpen_iff.mp hVo z hzV
  obtain ⟨m, hm⟩ := hdense z (hVU hzV) ρ hρ0
  have hδ : 0 < ρ - dist (r m) z := by linarith
  -- 每个 `k` 取 `x k`
  have hx : ∀ k : ℕ, ∃ x : EuclideanSpace ℝ (Fin n),
      x ∈ Metric.ball (r m)
        (min ((ρ - dist (r m) z) / 2) (1 / ((k : ℝ) + 1))) ∧ x ∉ N := by
    intro k
    by_contra hcon
    push Not at hcon
    have hrad : 0 < min ((ρ - dist (r m) z) / 2) (1 / ((k : ℝ) + 1)) := by positivity
    have hpos := Metric.measure_ball_pos volume (r m) hrad
    exact hpos.ne' (measure_mono_null hcon hN)
  choose x hxball hxN using hx
  -- `x k ∈ V`
  have hxV : ∀ k : ℕ, x k ∈ V := by
    intro k
    apply hρV
    rw [Metric.mem_ball, dist_comm]
    have h1 : dist (r m) (x k) < (ρ - dist z (r m)) / 2 := by
      rw [dist_comm (r m) (x k), ← dist_comm (r m) z]
      exact lt_of_lt_of_le (Metric.mem_ball.mp (hxball k)) (min_le_left _ _)
    have h2 : dist z (r m) < ρ := by rw [dist_comm]; exact hm
    calc dist z (x k) ≤ dist z (r m) + dist (r m) (x k) := dist_triangle _ _ _
      _ < ρ := by linarith
  have hxU : ∀ k : ℕ, x k ∈ U := fun k => hVU (hxV k)
  -- 下界 `c m * (k+1)^α ≤ u (x k)`
  have hxk : ∀ k : ℕ, c m * ((k : ℝ) + 1) ^ α ≤ u (x k) := by
    intro k
    have hbx := Metric.mem_ball.mp (hxball k)
    have hlt : dist (x k) (r m) < 1 / ((k : ℝ) + 1) := lt_of_lt_of_le hbx (min_le_right _ _)
    have hne : x k ≠ r m := fun h => hxN k (h ▸ hrN m)
    have hpos : 0 < dist (x k) (r m) := by rw [dist_pos]; exact hne
    have hgt : (1 / ((k : ℝ) + 1)) ^ (-α) < dist (x k) (r m) ^ (-α) :=
      Real.rpow_lt_rpow_of_neg (by positivity) hlt (by linarith)
    have hval : (1 / ((k : ℝ) + 1)) ^ (-α) = ((k : ℝ) + 1) ^ α := by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [one_div, Real.inv_rpow hk.le, Real.rpow_neg hk.le, inv_inv]
    calc c m * ((k : ℝ) + 1) ^ α = c m * (1 / ((k : ℝ) + 1)) ^ (-α) := by rw [hval]
      _ ≤ c m * dist (x k) (r m) ^ (-α) := mul_le_mul_of_nonneg_left hgt.le (hc m).le
      _ ≤ u (x k) := hlb (x k) (hxU k) (hxN k) m
  -- `(k+1)^α → atTop`
  have hT : Tendsto (fun k : ℕ => c m * ((k : ℝ) + 1) ^ α) atTop atTop := by
    have h2 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ α) atTop atTop := by
      refine tendsto_atTop_mono (fun k => ?_)
        ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
      exact Real.rpow_le_rpow (Nat.cast_nonneg k) (by linarith) hα.le
    exact Tendsto.const_mul_atTop (hc m) h2
  have hTu : Tendsto (fun k : ℕ => u (x k)) atTop atTop := tendsto_atTop_mono hxk hT
  obtain ⟨k, hk⟩ := (hTu.eventually (eventually_gt_atTop M)).exists
  exact ⟨x k, hxV k, hk⟩

end LeanProject.PDE
