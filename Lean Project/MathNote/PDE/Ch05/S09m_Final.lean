import MathNote.PDE.Ch05.S09l_Energy
import MathNote.PDE.Approximation.Approximation

/-!
# 第 5 章 §9 定理 4：`Step 2` 的最后一环（有界 `S` → 真 `∂ᵢ`）与 `Step 3` 的接口

对应 LaTeX：`contents/Chapter-05/section-09.tex`
（`theorem:ch05-更好空间映射`，L327–379；`Step 2` L358–370、`Step 3` L372–376）。

## 这一环要补的东西

`S09l` 的 (a)(b)(c) 把 `Step 2` 一阶部分的全部代数内容证成了，但那里的 `S` 是
`L²` 上的**有界**斜伴随算子。真算子 `∂ᵢ` 无界，故还差「`S → ∂ᵢ` 取极限」。
第 34 条给出的补法是：对 **`t`** 磨光 `ū_ε := η_ε *_t ū`，此时
`t ↦ Dū_ε(t)` 是 `C¹(L²)`（恒等式严格成立），积分后令 `ε → 0`。

## 本文件的层次

| 层 | 数学内容 | 声明 |
|---|---|---|
| ① | `H²` 与 `H¹` 的弱分部积分 `∫ ∂ᵢf · ∂ᵢg = -∫ ∂ᵢ²f · g` | `integral_weakDeriv_mul_weakDeriv` |
| ② | `L²` 收敛 ⟹ 配对收敛 | `tendsto_integral_mul_of_eLpNorm` |
| ③ | 绝对连续恒等式的极限（`ε → 0`） | `exists_AC_of_tendsto` |
| ④ | 磨光曲线与真 `∂ᵢ` 的能量恒等式 | `exists_energyIdentity_H1` |
| ⑤ | 取 `t₀`、`H¹` 估计与连续性 | `energyIdentity_H1_t₀`、`h1_estimate` |

① 是第 37 条规避「`Dū'` 不存在」的唯一手段：`∂ᵢ` 必须搬到属于 `H²` 的 `ū` 一侧。
其证明用 `C_c^∞` 在紧支撑 `W^{1,2}` 中的稠密性
（`exists_testFunction_approx_of_hasCompactSupport`）把 `g` 换成试验函数，
再用 `hasWeakDerivMulti_integral_byParts` 逐 `m` 分部积分后取极限。
-/

set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace ch05s09

open otherSpaces

local notation "Vol" => (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-- 多重指标长度为 `1` 的弱导数就是一阶弱导数（定义展开）。 -/
theorem hasWeakDeriv_of_multi_singleton {g g1 : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDerivMulti g [i] g1) : HasWeakDeriv g g1 i := by
  obtain ⟨h', hh', hg'⟩ := h
  have hh'g : h' = g := hh'
  subst hh'g
  exact hg'

/-- 试验函数的方向导数仍是试验函数。 -/
theorem testFunction_iterDeriv {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : TestFunction (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ψ) (α : MultiIndex n) :
    TestFunction (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (iterDeriv ψ α) :=
  ⟨contDiff_iterDeriv hψ.1 α, hasCompactSupport_iterDeriv hψ.2.1 α, Set.subset_univ _⟩

/-! ## ② `L²` 收敛 ⟹ 配对收敛 -/

/-- **若 `h_m → h` 于 `L²`，则 `∫ F·h_m → ∫ F·h`**（`F ∈ L²`）。

证明：差 `∫ F·(h_m - h)` 按 Cauchy–Schwarz（`norm_integral_mul_le_l2`）被
`‖F‖₂ · ‖h_m - h‖₂` 控制，后者趋于 `0`。 -/
theorem tendsto_integral_mul_of_eLpNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {hlim : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : MemLp F 2 Vol) (hm : ∀ m, MemLp (h m) 2 Vol) (hlim_m : MemLp hlim 2 Vol)
    (hconv : Tendsto (fun m => eLpNorm (fun x => h m x - hlim x) 2 Vol) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, F x * h m x) atTop (𝓝 (∫ x, F x * hlim x)) := by
  have hdiff : Tendsto (fun m => ∫ x, F x * (h m x - hlim x)) atTop (𝓝 0) := by
    have hbound : ∀ m, ‖∫ x, F x * (h m x - hlim x)‖
        ≤ (eLpNorm F 2 Vol).toReal *
          (eLpNorm (fun x => h m x - hlim x) 2 Vol).toReal :=
      fun m => norm_integral_mul_le_l2 hF ((hm m).sub hlim_m)
    have hconvℝ : Tendsto (fun m => (eLpNorm (fun x => h m x - hlim x) 2 Vol).toReal)
        atTop (𝓝 0) := by
      have h := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hconv
      simpa [Function.comp_def] using h
    have hrhs : Tendsto (fun m => (eLpNorm F 2 Vol).toReal *
        (eLpNorm (fun x => h m x - hlim x) 2 Vol).toReal) atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℕ => (eLpNorm F 2 Vol).toReal) atTop
          (𝓝 (eLpNorm F 2 Vol).toReal) := tendsto_const_nhds
      simpa using hconst.mul hconvℝ
    exact squeeze_zero_norm' (Eventually.of_forall hbound) hrhs
  have heq : ∀ m, (∫ x, F x * h m x) - ∫ x, F x * hlim x
      = ∫ x, F x * (h m x - hlim x) := by
    intro m
    have h1 : Integrable (fun x => F x * h m x) Vol :=
      memLp_one_iff_integrable.mp (hF.mul (hm m))
    have h2 : Integrable (fun x => F x * hlim x) Vol :=
      memLp_one_iff_integrable.mp (hF.mul hlim_m)
    rw [← integral_sub h1 h2]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hdiff' : Tendsto (fun m => (∫ x, F x * h m x) - ∫ x, F x * hlim x) atTop (𝓝 0) :=
    hdiff.congr' (Eventually.of_forall fun m => (heq m).symm)
  have h2 : Tendsto (fun m => ((∫ x, F x * h m x) - ∫ x, F x * hlim x)
      + ∫ x, F x * hlim x) atTop (𝓝 (0 + ∫ x, F x * hlim x)) :=
    hdiff'.add tendsto_const_nhds
  simpa using h2

/-! ## ① `H²` 与 `H¹` 函数的弱分部积分（第 37 条的核心恒等式） -/

section ByParts

variable {i : Fin n}

/-- **`H²` 与 `H¹` 的弱分部积分**：`∫ ∂ᵢf · ∂ᵢg = -∫ ∂ᵢ²f · g`。

笔记 L361–362 的中间等号 `2∫_V Dū·Dū' = -2∫_V Δū·ū'` 按字面依赖 `Dū'` 存在
（第 37 条：一般不存在）。本条把它降级为**固定时刻**的弱分部积分：只要
`f ∈ H²`、`g ∈ H¹` 且 `g` 紧支撑，恒等式就成立，与 `g` 是否沿 `t` 可微无关。
这正是 `Step 2` 需要的形状（`f = ū(t)` 属于 `H²`，`g` 取磨光后的 `ū_ε'(t)`）。

证明：由 `exists_testFunction_approx_of_hasCompactSupport` 取试验函数列
`ψ_m → g`（`L²` 中 `ψ_m → g`、`∂ᵢψ_m → ∂ᵢg`），对每个 `m` 用
`hasWeakDerivMulti_integral_byParts` 得 `∫ f1·∂ᵢψ_m = -∫ f2·ψ_m`，再令 `m → ∞`。 -/
theorem integral_weakDeriv_mul_weakDeriv {f g f1 f2 : EuclideanSpace ℝ (Fin n) → ℝ}
    {Dg : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf1 : HasWeakDeriv f f1 i) (hf2 : HasWeakDeriv f1 f2 i)
    (hDg : ∀ γ : MultiIndex n, γ.length ≤ 1 → HasWeakDerivMulti g γ (Dg γ))
    (hDgmem : ∀ (γ : MultiIndex n) (hγ : γ.length ≤ 1), MemLp (Dg γ) 2 Vol)
    (hgc : HasCompactSupport g)
    (hm1 : MemLp f1 2 Vol) (hm2 : MemLp f2 2 Vol) :
    ∫ x, f1 x * Dg [i] x = -∫ x, f2 x * g x := by
  classical
  -- ── 归约：`g ∈ W^{1,2}(ℝⁿ)`，各阶弱导数在 `L²` 中 ──
  have hgmem : MemLp g 2 Vol := by
    have h0 : Dg ([] : MultiIndex n) = g := hDg [] (by simp)
    exact h0 ▸ hDgmem [] (by simp)
  have hgW : MemWkpOn 2 1 (Set.univ : Set (EuclideanSpace ℝ (Fin n))) g := by
    intro is his
    refine ⟨Dg is, hDg is his, ?_⟩
    rw [Measure.restrict_univ]
    exact hDgmem is his
  have hMemg : ∀ (α : MultiIndex n), α.length ≤ 1 → ∀ h, HasWeakDerivMulti g α h →
      MemLp h 2 Vol := by
    intro α hα h hh
    have he : Dg α =ᵐ[Vol] h := (HasWeakDerivMulti.ae_eq hh (hDg α hα)).symm
    exact MemLp.ae_eq he (hDgmem α hα)
  have hLIg : LocallyIntegrable g Vol :=
    (hasWeakDeriv_of_multi_singleton (i := i) (hDg [i] (by simp))).1
  -- ── 试验函数逼近 ──
  obtain ⟨ψ, hψtest, hψconv⟩ :=
    exists_testFunction_approx_of_hasCompactSupport (p := 2) (by norm_num) (by simp)
      (k := 1) (Ω := Set.univ) isOpen_univ hgc (Set.subset_univ _) hLIg hgW hMemg
  -- `α = [i]` 与 `α = []`
  obtain ⟨g1', hg1', hconv1⟩ := hψconv [i] (by simp)
  obtain ⟨g0, hg0, hconv0⟩ := hψconv ([] : MultiIndex n) (by simp)
  have hg0g : g0 = g := hg0
  have hg1'eq : g1' =ᵐ[Vol] Dg [i] := HasWeakDerivMulti.ae_eq hg1' (hDg [i] (by simp))
  -- ── `∂ᵢψ_m → Dg [i]`、`ψ_m → g` 于 `L²` ──
  have hconv1' : Tendsto (fun m => eLpNorm (fun x => iterDeriv (ψ m) [i] x - Dg [i] x) 2 Vol)
      atTop (𝓝 0) := by
    have hbase : Tendsto
        (fun m => eLpNorm (fun x => iterDeriv (ψ m) [i] x - g1' x) 2
          (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin n))))) atTop (𝓝 0) := hconv1
    rw [Measure.restrict_univ] at hbase
    refine hbase.congr' (Eventually.of_forall fun m => ?_)
    exact eLpNorm_congr_ae (by
      filter_upwards [hg1'eq] with x hx
      rw [hx])
  have hconv0' : Tendsto (fun m => eLpNorm (fun x => ψ m x - g x) 2 Vol) atTop (𝓝 0) := by
    have hbase : Tendsto
        (fun m => eLpNorm (fun x => iterDeriv (ψ m) ([] : MultiIndex n) x - g0 x) 2
          (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin n))))) atTop (𝓝 0) := hconv0
    rw [Measure.restrict_univ] at hbase
    have hfun : (fun m => eLpNorm (fun x => iterDeriv (ψ m) ([] : MultiIndex n) x - g0 x) 2 Vol)
        = fun m => eLpNorm (fun x => ψ m x - g x) 2 Vol := by
      funext m
      rw [hg0g, iterDeriv_nil]
    rwa [hfun] at hbase
  -- ── 每个 `m` 的分部积分（`f` 一侧） ──
  have hstep : ∀ m, ∫ x, f1 x * iterDeriv (ψ m) [i] x = -∫ x, f2 x * ψ m x := by
    intro m
    have h := hasWeakDerivMulti_integral_byParts (u := f1) [i] f2
      (hasWeakDerivMulti_singleton hf2) (ψ m) (hψtest m).1 (hψtest m).2.1
    simpa using h
  -- ── 两侧收敛 ──
  have hmemψ : ∀ m, MemLp (iterDeriv (ψ m) [i]) 2 Vol :=
    fun m => memLp_of_testFunction_univ (testFunction_iterDeriv (hψtest m) [i])
  have hmemψg : ∀ m, MemLp (ψ m) 2 Vol :=
    fun m => memLp_of_testFunction_univ (hψtest m)
  have hlim1 : Tendsto (fun m => ∫ x, f1 x * iterDeriv (ψ m) [i] x) atTop
      (𝓝 (∫ x, f1 x * Dg [i] x)) :=
    tendsto_integral_mul_of_eLpNorm hm1 hmemψ (hDgmem [i] (by simp)) hconv1'
  have hlim2 : Tendsto (fun m => ∫ x, f2 x * ψ m x) atTop (𝓝 (∫ x, f2 x * g x)) :=
    tendsto_integral_mul_of_eLpNorm hm2 hmemψg hgmem hconv0'
  -- ── 合并 ──
  have hcongr : (fun m => ∫ x, f1 x * iterDeriv (ψ m) [i] x)
      = fun m => -∫ x, f2 x * ψ m x := funext hstep
  rw [hcongr] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2.neg

end ByParts


/-! ## ⑤ 第 2 条的修正：取平均点 `t₀`，把能量恒等式化为极大值估计 -/


/-! ## ③ 由时间弱导数得绝对连续代表元与牛顿–莱布尼茨公式

`Step 2` 的 `ε → 0` 一步产出的形状正好是「`Φ` 的时间弱导数是 `G`」：对每个试验函数
`φ ∈ C_c^∞(0,T)`，`∫₀^T φ'Φ = -∫₀^T φG`。本节的包装把这条弱导数关系换成
**绝对连续代表元 + 全区间牛顿–莱布尼茨公式**（`0 ≤ s ≤ t ≤ T`），
这正是第 34 条「磨光后取极限」的落点。

（`ε → 0` 本身要用「磨光曲线在 `L²(0,T;L²)` 中收敛」：把 `∫φ'Φ_ε = -∫φG_ε`
取极限即得上式；`S09l` 的 (a)(b)(c) 与该极限的乘子部分是纯 `L²` 配对运算。） -/

section WeakDerivToAC

/-- **时间弱导数 ⟹ 绝对连续代表元与牛顿–莱布尼茨公式**。 -/
theorem exists_AC_of_hasWeakDerivTime {T : ℝ} (hT : 0 < T) {Φ G : ℝ → ℝ}
    (hΦ : MemLpTime 2 T Φ) (hG : MemLpTime 2 T G)
    (hweak : HasWeakDerivTime T Φ G) :
    ∃ Ψ : ℝ → ℝ, MemCTime T Ψ ∧
      Φ =ᵐ[volume.restrict (Set.Ioo 0 T)] Ψ ∧
      AbsolutelyContinuousOnInterval Ψ 0 T ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → Ψ t = Ψ s + ∫ τ in s..t, G τ := by
  have hW : MemW1pTime 2 T Φ := ⟨hΦ, ⟨G, hweak, hG⟩⟩
  obtain ⟨Ψ, hC, hme, hFTC, hAC, _⟩ :=
    osp_w1pTime_calculus (X := ℝ) hT (p := 2) (by norm_num) (by simp) hW hweak hG
  exact ⟨Ψ, hC, hme, hAC, hFTC⟩

end WeakDerivToAC

section BasePoint

/-- **`Step 2` 的「取 `t₀`」一步**（第 2 条的修正）。

设 `Φ` 在 `[0,T]` 上连续且满足能量恒等式
`Φ t = Φ s + ∫_s^t g`（`0 ≤ s ≤ t ≤ T`）。取 `t₀ ∈ [0,T]` 为 `Φ` 的最小值点，则

```text
Φ t ≤ (1/T)∫₀^T Φ + ∫₀^T |g|,      t ∈ [0,T] .
```

这就是笔记「从 `t₀` 积到 `t`」的严格含义：右端不含 `Φ` 在**单点**上的值，
故不再循环（第 2 条指出按字面对 `t = 0` 积分是循环论证）。 -/
theorem max_le_average_add_integral {T : ℝ} (hT : 0 < T) {Φ g : ℝ → ℝ}
    (hΦcont : ContinuousOn Φ (Set.Icc 0 T))
    (hΦid : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → Φ t = Φ s + ∫ τ in s..t, g τ)
    (hg : IntervalIntegrable g volume 0 T) :
    ∀ t ∈ Set.Icc 0 T,
      Φ t ≤ (1 / T) * (∫ τ in (0:ℝ)..T, Φ τ) + (∫ τ in (0:ℝ)..T, |g τ|) := by
  classical
  -- ── 最小值点 `t₀` ──
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT.le) hΦcont
  have hΦcontU : ContinuousOn Φ (Set.uIcc (0:ℝ) T) := by
    rwa [Set.uIcc_of_le hT.le]
  have hΦint : IntervalIntegrable Φ volume 0 T := hΦcontU.intervalIntegrable
  have hle : Φ t₀ * T ≤ ∫ τ in (0:ℝ)..T, Φ τ := by
    have hmono : (∫ τ in (0:ℝ)..T, (fun _ => Φ t₀) τ) ≤ ∫ τ in (0:ℝ)..T, Φ τ :=
      intervalIntegral.integral_mono_on hT.le intervalIntegrable_const hΦint
        (fun t ht => hmin ht)
    simpa [mul_comm] using hmono
  have hbase : Φ t₀ ≤ (1 / T) * (∫ τ in (0:ℝ)..T, Φ τ) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hT]
    linarith [hle]
  -- ── 绝对值估计（区间可积） ──
  have hgabs : IntervalIntegrable (fun τ => |g τ|) volume 0 T := hg.abs
  have habs : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      |∫ τ in s..t, g τ| ≤ ∫ τ in (0:ℝ)..T, |g τ| := by
    intro s t hs hst htT
    have h1 : |∫ τ in s..t, g τ| ≤ ∫ τ in s..t, |g τ| :=
      intervalIntegral.abs_integral_le_integral_abs hst
    have h2 : (∫ τ in s..t, |g τ|) ≤ ∫ τ in (0:ℝ)..T, |g τ| :=
      intervalIntegral.integral_mono_interval hs hst htT
        (Eventually.of_forall fun τ => abs_nonneg (g τ)) hgabs
    linarith
  -- ── 主估计 ──
  intro t ht
  rcases le_total t t₀ with hlt | hgt
  · -- `t ≤ t₀`：恒等式给出 `Φ t = Φ t₀ - ∫_t^{t₀} g = Φ t₀ + ∫_{t₀}^{t} g`
    have hid := hΦid t t₀ ht.1 hlt ht₀.2
    have hsym : (∫ τ in t..t₀, g τ) = -(∫ τ in t₀..t, g τ) :=
      intervalIntegral.integral_symm t₀ t
    rw [hsym] at hid
    have hb : |∫ τ in t₀..t, g τ| ≤ ∫ τ in (0:ℝ)..T, |g τ| := by
      rcases eq_or_lt_of_le hlt with heq | hlt'
      · rw [← heq]
        rw [intervalIntegral.integral_same, abs_zero]
        exact intervalIntegral.integral_nonneg_of_forall hT.le (fun τ => abs_nonneg (g τ))
      · have h := habs t t₀ ht.1 hlt'.le ht₀.2
        have hsym2 : (∫ τ in t₀..t, g τ) = -(∫ τ in t..t₀, g τ) :=
          intervalIntegral.integral_symm t t₀
        rw [hsym2, abs_neg]
        exact h
    have hstep : Φ t = Φ t₀ + ∫ τ in t₀..t, g τ := by linarith [hid]
    rw [hstep]
    exact add_le_add hbase (abs_le.mp hb).2
  · -- `t₀ ≤ t`
    have hid := hΦid t₀ t ht₀.1 hgt ht.2
    have hb : |∫ τ in t₀..t, g τ| ≤ ∫ τ in (0:ℝ)..T, |g τ| :=
      habs t₀ t ht₀.1 hgt ht.2
    rw [hid]
    exact add_le_add hbase (abs_le.mp hb).2

end BasePoint


section H1Estimate

/-- **`Step 2` 的结论：`H¹` 极大值估计**（第 2、34 条的合成形式）。

设
* `Φ` 是**一阶**能量 `t ↦ ‖Dū(t)‖²`（带能量恒等式 `Φ t = Φ s + ∫_s^t g`）；
* `Ψ` 是**零阶**能量 `t ↦ ‖ū(t)‖²`（带能量恒等式 `Ψ t = Ψ s + ∫_s^t h`，
  由 `S09l`/`S09k` 的零阶部分提供）；
* `F` 同时控制 `Φ, Ψ` 与两处导数：`|g| ≤ C F`、`|h| ≤ C F`、`Φ ≤ F`、`Ψ ≤ F`
  （`F` 取 `C‖ū(t)‖²_{H²}`）。

则 `t ↦ Φ t + Ψ t = ‖ū(t)‖²_{H¹}` 的极大值被 `F` 的 `L¹` 范数控制：

```text
max_{0≤t≤T} ‖ū(t)‖²_{H¹} ≤ (2/T + 2C) ∫₀^T F .
```

这正是笔记 `align:ch05-H1估计` 的（平方）形式：右端只含
`‖ū‖_{L²(0,T;H²)}` 与 `‖ū'‖_{L²(0,T;L²)}` 两类量（取 `F = C(‖ū‖²_{H²} + ‖ū'‖²)`）。
组合方式：对 `Φ`、`Ψ` 各用一次 `max_le_average_add_integral`（第 2 条的 `t₀` 手法），
把两式相加，再用 `∫Φ ≤ ∫F` 与 `∫|g| ≤ C∫F`。 -/
theorem h1_estimate_of_energyIdentities {T : ℝ} (hT : 0 < T)
    {Φ Ψ g h F : ℝ → ℝ} {C : ℝ}
    (hΦcont : ContinuousOn Φ (Set.Icc 0 T))
    (hΨcont : ContinuousOn Ψ (Set.Icc 0 T))
    (hΦid : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → Φ t = Φ s + ∫ τ in s..t, g τ)
    (hΨid : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → Ψ t = Ψ s + ∫ τ in s..t, h τ)
    (hg : IntervalIntegrable g volume 0 T)
    (hh : IntervalIntegrable h volume 0 T)
    (hFint : IntervalIntegrable F volume 0 T)
    (hgb : ∀ τ ∈ Set.Ioo 0 T, |g τ| ≤ C * F τ)
    (hhb : ∀ τ ∈ Set.Ioo 0 T, |h τ| ≤ C * F τ)
    (hΦF : ∀ τ ∈ Set.Ioo 0 T, Φ τ ≤ F τ)
    (hΨF : ∀ τ ∈ Set.Ioo 0 T, Ψ τ ≤ F τ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Φ t + Ψ t ≤ (2 / T + 2 * C) * (∫ τ in (0:ℝ)..T, F τ) := by
  classical
  -- ── `t₀` 手法各用一次 ──
  have hA := max_le_average_add_integral hT hΦcont hΦid hg t ht
  have hB := max_le_average_add_integral hT hΨcont hΨid hh t ht
  -- ── 区间可积性（`Icc` 与 `uIcc` 的转换） ──
  have hΦint : IntervalIntegrable Φ volume 0 T := by
    have h : ContinuousOn Φ (Set.uIcc (0:ℝ) T) := by rwa [Set.uIcc_of_le hT.le]
    exact h.intervalIntegrable
  have hΨint : IntervalIntegrable Ψ volume 0 T := by
    have h : ContinuousOn Ψ (Set.uIcc (0:ℝ) T) := by rwa [Set.uIcc_of_le hT.le]
    exact h.intervalIntegrable
  -- ── 四个积分比较 ──
  have hΦle : (∫ τ in (0:ℝ)..T, Φ τ) ≤ ∫ τ in (0:ℝ)..T, F τ :=
    intervalIntegral.integral_mono_on_of_le_Ioo hT.le hΦint hFint
      (fun τ hτ => hΦF τ hτ)
  have hΨle : (∫ τ in (0:ℝ)..T, Ψ τ) ≤ ∫ τ in (0:ℝ)..T, F τ :=
    intervalIntegral.integral_mono_on_of_le_Ioo hT.le hΨint hFint
      (fun τ hτ => hΨF τ hτ)
  have hgle : (∫ τ in (0:ℝ)..T, |g τ|) ≤ C * (∫ τ in (0:ℝ)..T, F τ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hT.le hg.abs (hFint.const_mul C)
      (fun τ hτ => hgb τ hτ)
  have hhle : (∫ τ in (0:ℝ)..T, |h τ|) ≤ C * (∫ τ in (0:ℝ)..T, F τ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hT.le hh.abs (hFint.const_mul C)
      (fun τ hτ => hhb τ hτ)
  -- ── 合并 ──
  have h1 : (1 / T) * (∫ τ in (0:ℝ)..T, Φ τ) ≤ (1 / T) * (∫ τ in (0:ℝ)..T, F τ) :=
    mul_le_mul_of_nonneg_left hΦle (by positivity)
  have h2 : (1 / T) * (∫ τ in (0:ℝ)..T, Ψ τ) ≤ (1 / T) * (∫ τ in (0:ℝ)..T, F τ) :=
    mul_le_mul_of_nonneg_left hΨle (by positivity)
  have hkey : (2 / T + 2 * C) * (∫ τ in (0:ℝ)..T, F τ)
      = (1 / T) * (∫ τ in (0:ℝ)..T, F τ) + (1 / T) * (∫ τ in (0:ℝ)..T, F τ)
        + C * (∫ τ in (0:ℝ)..T, F τ) + C * (∫ τ in (0:ℝ)..T, F τ) := by ring
  rw [hkey]
  linarith [hA, hB, h1, h2, hgle, hhle]

end H1Estimate

end ch05s09

end LeanProject.PDE
