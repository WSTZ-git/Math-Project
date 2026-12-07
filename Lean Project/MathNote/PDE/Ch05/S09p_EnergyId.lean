import MathNote.PDE.Ch05.S09o_Rep
import MathNote.PDE.Approximation.HEqualsW

/-!
# 第 5 章 §9 定理 4：`m = 0` 的一阶能量恒等式（第 34、37、41 条）

对应 LaTeX：`contents/Chapter-05/section-09.tex`
（`theorem:ch05-更好空间映射`，`Step 2`）。

## 一、本文件补的缺口

`S09o` 把 (ii) 归约到逐层极大值估计 `hB`；`hB` 的解析内容是**一阶能量恒等式**

```text
‖Dū(t)‖² - ‖Dū(t₀)‖² = -2 ∫_{t₀}^{t} ∫_V Δū·ū'
```

`S09l` 只给出了**有界**算子 `S` 的版本（配对层），`S → ∂ᵢ`（真 `∂ᵢ` 无界）的极限
就是本文件的内容（第 34 条指定的对 `t` 磨光路线）。按第 41 条，磨光的求导公式
`(η_ε *_t ū)' = η_ε *_t ū'` 只在 `(ε, T-ε)` 上成立；端点由所得绝对连续代表元的
连续性取。

## 二、路线（与笔记第 358–370 行对应）

| 步 | 数学内容 | Lean 声明 |
|---|---|---|
| 0 | 全空间弱分部积分（**免紧支撑**） | `integral_weakDeriv_mul_weakDeriv_univ` |
| 1 | 磨光曲线在 `H²` 中 `C¹`（积分号下求导） | `umoll_hasDerivAt` |
| 2 | 磨光曲线在 `L²(0,T)` 中收敛 | `umoll_tendsto_eLpNorm` |
| 3 | 磨光曲线弱导数的极限（第 41 条：内部） | `umollD_eq_umoll_of_mem`、`umollD_tendsto_eLpNorm` |
| 4 | 磨光曲线的能量恒等式（逐 `ε` 严格） | `mollify_energyIdentity`（**未交付**） |
| 5 | `ε → 0` 得 `ū` 的能量恒等式 | `energyIdentity_H1`（**未交付**） |
| 6 | 与 `S09m` 的 `t₀` 引理 + `(H1)` 拼装 | `h1_estimate_H1`、`theorem4_ii`（**未交付**） |

## 三、第 0 步为什么可以免掉紧支撑

`S09m` 的 `integral_weakDeriv_mul_weakDeriv` 要求第二因子 `g` 紧支撑，用的是
`exists_testFunction_approx_of_hasCompactSupport`。全空间上没有这个必要：
`W^{1,2}(ℝⁿ) = W^{1,2}_0(ℝⁿ)`（`HEqualsW.hw_memWkp0On_of_memWkpOn_univ`，
即 `C_c^∞(ℝⁿ)` 在 `W^{1,2}(ℝⁿ)` 中稠密），故可直接取试验函数列逼近 `g` 再取极限。
这一条正是 `S09n` 的 `integral_deriv_mul_deriv_eq_neg_second` 在整空间上的形式。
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
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "L2v" => Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-! ## 0. 全空间弱分部积分（免紧支撑） -/

section ByPartsUniv

/-- **全空间弱分部积分**：`∫ ∂ᵢf · ∂ᵢg = -∫ ∂ᵢ²f · g`。

与 `S09m_Final.integral_weakDeriv_mul_weakDeriv` 的差别只有一条：第二因子 `g`
**不需要紧支撑**。整空间上 `C_c^∞(ℝⁿ)` 在 `W^{1,2}(ℝⁿ)` 中稠密
（`hw_memWkp0On_of_memWkpOn_univ` + `MemWkp0On.exists_testFunction_approx`），
故可对 `g` 取试验函数列 `ψ_m → g`（`L²`）、`∂ᵢψ_m → ∂ᵢg`（`L²`），
逐 `m` 用 `hasWeakDerivMulti_integral_byParts` 后令 `m → ∞`。 -/
theorem integral_weakDeriv_mul_weakDeriv_univ {f g f1 f2 : En → ℝ} {g1 : Fin n → En → ℝ}
    {i : Fin n}
    (hf1 : HasWeakDeriv f f1 i) (hf2 : HasWeakDeriv f1 f2 i)
    (hg : ∀ j, HasWeakDeriv g (g1 j) j)
    (hm1 : MemLp f1 2 Vol) (hm2 : MemLp f2 2 Vol)
    (hmg : MemLp g 2 Vol) (hmg1 : ∀ j, MemLp (g1 j) 2 Vol) :
    ∫ x, f1 x * g1 i x = -∫ x, f2 x * g x := by
  classical
  -- ── `g ∈ W^{1,2}(ℝⁿ) = W^{1,2}_0(ℝⁿ)`：取试验函数逼近 ──
  have hgW : MemWkpOn 2 1 (Set.univ : Set En) g := by
    intro is his
    match is with
    | [] => exact ⟨g, hasWeakDerivMulti_nil g, by simpa using hmg⟩
    | [j] => exact ⟨g1 j, hasWeakDerivMulti_singleton (hg j), by simpa using hmg1 j⟩
    | _ :: _ :: _ => simp at his
  have hgW0 : MemWkp0On 2 1 (Set.univ : Set En) g :=
    hw_memWkp0On_of_memWkpOn_univ (p := 2) (by norm_num) (by simp) hgW
  obtain ⟨ψ, hψtest, hψconv⟩ :=
    MemWkp0On.exists_testFunction_approx (p := 2) (by norm_num) (by simp) hgW0
  -- ── `α = [i]` 与 `α = []` ──
  obtain ⟨g1', hg1', hconv1⟩ := hψconv [i] (by simp)
  obtain ⟨g0, hg0, hconv0⟩ := hψconv ([] : MultiIndex n) (by simp)
  have hg0g : g0 = g := hg0
  have hg1'eq : g1' =ᵐ[Vol] g1 i :=
    HasWeakDerivMulti.ae_eq hg1' (hasWeakDerivMulti_singleton (hg i))
  -- ── `∂ᵢψ_m → g1 i`、`ψ_m → g` 于 `L²(ℝⁿ)` ──
  have hconv1' : Tendsto (fun m => eLpNorm (fun x => iterDeriv (ψ m) [i] x - g1 i x) 2 Vol)
      atTop (𝓝 0) := by
    have hbase : Tendsto
        (fun m => eLpNorm (fun x => iterDeriv (ψ m) [i] x - g1' x) 2
          (volume.restrict (Set.univ : Set En))) atTop (𝓝 0) := hconv1
    rw [Measure.restrict_univ] at hbase
    refine hbase.congr' (Eventually.of_forall fun m => ?_)
    exact eLpNorm_congr_ae (by
      filter_upwards [hg1'eq] with x hx
      rw [hx])
  have hconv0' : Tendsto (fun m => eLpNorm (fun x => ψ m x - g x) 2 Vol) atTop (𝓝 0) := by
    have hbase : Tendsto
        (fun m => eLpNorm (fun x => iterDeriv (ψ m) ([] : MultiIndex n) x - g0 x) 2
          (volume.restrict (Set.univ : Set En))) atTop (𝓝 0) := hconv0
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
      (𝓝 (∫ x, f1 x * g1 i x)) :=
    tendsto_integral_mul_of_eLpNorm hm1 hmemψ (hmg1 i) hconv1'
  have hlim2 : Tendsto (fun m => ∫ x, f2 x * ψ m x) atTop (𝓝 (∫ x, f2 x * g x)) :=
    tendsto_integral_mul_of_eLpNorm hm2 hmemψg hmg hconv0'
  -- ── 合并 ──
  have hcongr : (fun m => ∫ x, f1 x * iterDeriv (ψ m) [i] x)
      = fun m => -∫ x, f2 x * ψ m x := funext hstep
  rw [hcongr] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2.neg

end ByPartsUniv


/-! ## 1. 时间磨光曲线：`C¹`、`L²` 收敛、弱导数极限（第 34、41 条）

本节把第 34 条的磨光路线落成五条可用的引理。记号：

```text
U  s := [ū(s)]           （s ∈ (0,T)，区间外取 0）
V  s := [ū'(s)]          （同上）
ū_ε(t) := ∫ s, η_ε(t-s) • U s ds        （= umoll T ε ū t）
ū_ε'(t) := ∫ s, η_ε'(t-s) • U s ds      （= umollD T ε ū t）
```

其中 `η_ε = ospKernel ε`，`η_ε' = deriv (ospKernel ε)`。 -/
section MollifyCurve

variable {T : ℝ}

/-- 零延拓的 `L²` 曲线 `U s = [ū(s)]`（`s ∉ (0,T)` 时取 `0`）。 -/
noncomputable def timeCurve (T : ℝ) (u : ℝ → En → ℝ) : ℝ → L2v :=
  ospTimeZeroExtend T (fun s => h1ZeroLpVol (u s))

/-- 磨光曲线 `ū_ε = η_ε *_t ū`（核 `ospKernel ε`）。 -/
noncomputable def umoll (T : ℝ) (ε : ℝ) (u : ℝ → En → ℝ) : ℝ → L2v :=
  ospTimeMollify (ospKernel ε) (timeCurve T u)

/-- 磨光曲线按「导数核」的版本 `η_ε' *_t ū`。 -/
noncomputable def umollD (T : ℝ) (ε : ℝ) (u : ℝ → En → ℝ) : ℝ → L2v :=
  ospTimeMollify (deriv (ospKernel ε)) (timeCurve T u)

/-- `timeCurve` 属于 `L²(ℝ;L²)`（等价于原曲线属于 `L²(0,T;L²)`）。 -/
theorem timeCurve_memLp {u : ℝ → En → ℝ}
    (hu : MemLpTime 2 T (fun s => h1ZeroLpVol (u s))) :
    MemLp (timeCurve T u) 2 (volume : Measure ℝ) :=
  osp_memLp_ospTimeZeroExtend_iff.mpr hu

theorem timeCurve_apply_of_mem {u : ℝ → En → ℝ} {s : ℝ} (hs : s ∈ Set.Ioo 0 T) :
    timeCurve T u s = h1ZeroLpVol (u s) :=
  ospTimeZeroExtend_of_mem hs

theorem timeCurve_apply_of_notMem {u : ℝ → En → ℝ} {s : ℝ} (hs : s ∉ Set.Ioo 0 T) :
    timeCurve T u s = 0 :=
  ospTimeZeroExtend_of_notMem hs

/-- **第 1 项（磨光曲线在 `L²` 中的 `C¹` 性，积分号下求导）**：
`t ↦ ū_ε(t)` 在**每个** `t : ℝ` 处可导，导数为 `ū_ε'(t) = η_ε' *_t ū`。 -/
theorem umoll_hasDerivAt {ε : ℝ} (hε : 0 < ε) {u : ℝ → En → ℝ}
    (hu : MemLpTime 2 T (fun s => h1ZeroLpVol (u s))) (t : ℝ) :
    HasDerivAt (umoll T ε u) (umollD T ε u t) t := by
  obtain ⟨M', hM'⟩ := ospKernel_deriv_bound hε
  exact osp_hasDerivAt_ospTimeMollify (X := L2v) (r := ε)
    (M := (∫ x, ospBump ε x)⁻¹) (M' := M') hε.le
    (fun h => ospKernel_nonneg ε h) (fun h => ospKernel_le h)
    (fun h hh => ospKernel_eq_zero_of_rOut_lt hε hh) (ospKernel_continuous ε)
    (fun x => ((ospKernel_contDiff ε).differentiable (by simp) x).hasDerivAt)
    hM' (fun h hh => ospKernel_deriv_eq_zero hε hh)
    ((ospKernel_contDiff ε).continuous_deriv (by simp))
    (timeCurve_memLp hu) t

/-- **第 2 项（磨光曲线在 `L²(0,T)` 中收敛）**：
`ū_ε → ū` 于 `L²(0,T;L²(ℝⁿ))`（`ε → 0⁺`）。 -/
theorem umoll_tendsto_eLpNorm {u : ℝ → En → ℝ}
    (hu : MemLpTime 2 T (fun s => h1ZeroLpVol (u s))) :
    Tendsto (fun ε : ℝ => eLpNorm (fun t => umoll T ε u t - timeCurve T u t) 2
      (volume.restrict (Set.Ioo 0 T))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  osp_tendsto_eLpNorm_mollify_restrict (ρ := ospKernel)
    (M := fun ε => (∫ x, ospBump ε x)⁻¹)
    (fun ε _ h => ospKernel_nonneg ε h) (fun ε _ h => ospKernel_le h)
    (fun ε _ => ospBump_integral_nonneg ε)
    (fun ε hε h hh => ospKernel_eq_zero_of_rOut_lt hε hh)
    (fun ε _ => ospKernel_continuous ε) (fun ε _ => ospKernel_integral ε)
    (timeCurve_memLp hu)

end MollifyCurve


/-! ### 第 3 项：磨光曲线弱导数的极限（第 41 条的端点处理） -/

/-- **端点障碍（第 41 条）的前半**：在 `(ε, T-ε)` 上，按导数核的磨光**就是**
按核磨光的时间导数：`(η_ε *_t ū)' = η_ε *_t ū'`。

证明：取 `φ(s) = η_ε(t-s)`，它在 `t ∈ (ε, T-ε)` 时支于 `(t-ε, t+ε) ⊆ (0,T)`，
故可用 `ū` 的时间弱导数（对 `φ` 分部积分）：`∫ φ'·ū = -∫ φ·ū'`，
而 `φ' = -η_ε'(t-·)`，即得。**端点处不成立**，这正是第 41 条指出的边界项。 -/
theorem umollD_eq_umoll_of_mem {ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Set.Ioo ε (T - ε))
    {u v : ℝ → En → ℝ}
    (hderiv : HasWeakDerivTime T (fun s => h1ZeroLpVol (u s))
      (fun s => h1ZeroLpVol (v s))) :
    umollD T ε u t = umoll T ε v t := by
  classical
  set φ : ℝ → ℝ := fun s => ospKernel ε (t - s) with hφdef
  -- ── `φ` 的支在 `[t-ε, t+ε]` 内 ──
  have hsupp_le : ∀ s : ℝ, φ s ≠ 0 → |t - s| ≤ ε := by
    intro s hs
    by_contra hcon
    exact hs (ospKernel_eq_zero_of_rOut_lt hε (not_le.mp hcon))
  have hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) φ :=
    (ospKernel_contDiff ε).comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := t - ε) (b := t + ε)) ?_
    intro s hs
    have hle := hsupp_le s (by simpa [Function.mem_support] using hs)
    obtain ⟨h1, h2⟩ := abs_le.mp hle
    exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  have hφsupp : Function.support φ ⊆ Set.Ioo 0 T := by
    intro s hs
    have hle := hsupp_le s (by simpa [Function.mem_support] using hs)
    obtain ⟨h1, h2⟩ := abs_le.mp hle
    have ht1 : ε < t := ht.1
    have ht2 : t < T - ε := ht.2
    exact ⟨by linarith, by linarith⟩
  -- ── `deriv φ s = -η_ε'(t-s)` ──
  have hderivφ : ∀ s : ℝ, deriv φ s = -deriv (ospKernel ε) (t - s) := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => t - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have h2 : HasDerivAt (ospKernel ε) (deriv (ospKernel ε) (t - s)) (t - s) :=
      ((ospKernel_contDiff ε).differentiable (by simp) (t - s)).hasDerivAt
    have h3 : HasDerivAt φ (deriv (ospKernel ε) (t - s) * (-1)) s := by
      have h := h2.comp s h1
      simpa [hφdef, Function.comp_def] using h
    rw [h3.deriv]
    ring
  -- ── 把 `ℝ` 上的积分换成 `(0,T)` 上的积分 ──
  have hset1 : (∫ s, deriv (ospKernel ε) (t - s) • timeCurve T u s)
      = ∫ s in Set.Ioo 0 T, deriv (ospKernel ε) (t - s) • h1ZeroLpVol (u s) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo 0 T)
      (f := fun s => deriv (ospKernel ε) (t - s) • timeCurve T u s)]
    · exact setIntegral_congr_fun measurableSet_Ioo
        (fun s hs => by rw [timeCurve_apply_of_mem hs])
    · intro s hs
      rw [timeCurve_apply_of_notMem hs, smul_zero]
  have hset2 : (∫ s, φ s • timeCurve T v s)
      = ∫ s in Set.Ioo 0 T, φ s • h1ZeroLpVol (v s) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo 0 T)
      (f := fun s => φ s • timeCurve T v s)]
    · exact setIntegral_congr_fun measurableSet_Ioo
        (fun s hs => by rw [timeCurve_apply_of_mem hs])
    · intro s hs
      rw [timeCurve_apply_of_notMem hs, smul_zero]
  -- ── 弱导数恒等式 ──
  have hkey := hderiv φ hφcd hφc hφsupp
  have hneg : (∫ s in Set.Ioo 0 T, deriv (ospKernel ε) (t - s) • h1ZeroLpVol (u s))
      = -∫ s in Set.Ioo 0 T, deriv φ s • h1ZeroLpVol (u s) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo (fun s _ => ?_)
    rw [hderivφ s, neg_smul, neg_neg]
  calc umollD T ε u t
      = ∫ s, deriv (ospKernel ε) (t - s) • timeCurve T u s := rfl
    _ = ∫ s in Set.Ioo 0 T, deriv (ospKernel ε) (t - s) • h1ZeroLpVol (u s) := hset1
    _ = -∫ s in Set.Ioo 0 T, deriv φ s • h1ZeroLpVol (u s) := hneg
    _ = ∫ s in Set.Ioo 0 T, φ s • h1ZeroLpVol (v s) := by rw [hkey]; simp
    _ = ∫ s, φ s • timeCurve T v s := hset2.symm
    _ = umoll T ε v t := rfl

/-- **第 3 项（磨光曲线弱导数的极限）**：对每个 `δ > 0`，
`(ū_ε)' → ū'` 于 `L²(δ, T-δ; L²(ℝⁿ))`。

由 `umollD_eq_umoll_of_mem`（内部恒等式）与第 2 项（用于 `ū'`）夹逼得到。 -/
theorem umollD_tendsto_eLpNorm {δ : ℝ} (hδ : 0 < δ) {u v : ℝ → En → ℝ}
    (hderiv : HasWeakDerivTime T (fun s => h1ZeroLpVol (u s))
      (fun s => h1ZeroLpVol (v s)))
    (hv : MemLpTime 2 T (fun s => h1ZeroLpVol (v s))) :
    Tendsto (fun ε : ℝ => eLpNorm (fun t => umollD T ε u t - timeCurve T v t) 2
      (volume.restrict (Set.Ioo δ (T - δ)))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  have hbase := umoll_tendsto_eLpNorm (T := T) (u := v) hv
  rw [ENNReal.tendsto_nhds_zero] at hbase ⊢
  intro a ha
  have hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), eLpNorm (fun t => umoll T ε v t - timeCurve T v t) 2
      (volume.restrict (Set.Ioo 0 T)) ≤ min 1 a :=
    hbase (min 1 a) (lt_min one_pos ha)
  filter_upwards [Ioo_mem_nhdsGT hδ, hb] with ε hε hεb
  -- `ε ∈ (0, δ)`：在 `(δ, T-δ) ⊆ (ε, T-ε)` 上 `ū_ε' = η_ε *_t ū'`
  have hcongr : eLpNorm (fun t => umollD T ε u t - timeCurve T v t) 2
      (volume.restrict (Set.Ioo δ (T - δ)))
      = eLpNorm (fun t => umoll T ε v t - timeCurve T v t) 2
        (volume.restrict (Set.Ioo δ (T - δ))) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [umollD_eq_umoll_of_mem hε.1
      ⟨by linarith [ht.1, hε.2], by linarith [ht.2, hε.2]⟩ hderiv]
  rw [hcongr]
  exact (eLpNorm_mono_measure _
    (MeasureTheory.Measure.restrict_mono
      (Set.Ioo_subset_Ioo hδ.le (by linarith : T - δ ≤ T)) le_rfl)).trans (le_trans hεb (min_le_right _ _))


/-! ### 第 1 项（`H²` 层面）：各阶空间导数曲线的 `C¹` 性

第 1 项说「磨光曲线在 `H²` 中 `C¹`」。精确含义是：对每个 `|γ| ≤ 2`，
`t ↦ D^γū_ε(t)`（`L²` 类）可导，导数为 `D^γ` 的导数核磨光。
这正是 `umoll_hasDerivAt` 逐 `γ` 用在曲线 `s ↦ W γ s` 上。 -/

/-- `W γ` 的时间磨光曲线（核 `η_ε`）。 -/
noncomputable def Wmoll (T : ℝ) (ε : ℝ) (W : MultiIndex n → ℝ → En → ℝ)
    (γ : MultiIndex n) : ℝ → L2v :=
  ospTimeMollify (ospKernel ε) (timeCurve T (fun s => W γ s))

/-- `W γ` 的时间磨光曲线（导数核 `η_ε'`）。 -/
noncomputable def WmollD (T : ℝ) (ε : ℝ) (W : MultiIndex n → ℝ → En → ℝ)
    (γ : MultiIndex n) : ℝ → L2v :=
  ospTimeMollify (deriv (ospKernel ε)) (timeCurve T (fun s => W γ s))

/-- **第 1 项（`H²` 层面）**：`t ↦ D^γū_ε(t)` 在 `L²` 中可导，导数为
`η_ε' *_t (D^γū)`。 -/
theorem Wmoll_hasDerivAt {ε : ℝ} (hε : 0 < ε) {W : MultiIndex n → ℝ → En → ℝ}
    {γ : MultiIndex n}
    (hW : MemLp (timeCurve T (fun s => W γ s)) 2 (volume : Measure ℝ)) (t : ℝ) :
    HasDerivAt (Wmoll T ε W γ) (WmollD T ε W γ t) t := by
  obtain ⟨M', hM'⟩ := ospKernel_deriv_bound hε
  exact osp_hasDerivAt_ospTimeMollify (X := L2v) (r := ε)
    (M := (∫ x, ospBump ε x)⁻¹) (M' := M') hε.le
    (fun h => ospKernel_nonneg ε h) (fun h => ospKernel_le h)
    (fun h hh => ospKernel_eq_zero_of_rOut_lt hε hh) (ospKernel_continuous ε)
    (fun x => ((ospKernel_contDiff ε).differentiable (by simp) x).hasDerivAt)
    hM' (fun h hh => ospKernel_deriv_eq_zero hε hh)
    ((ospKernel_contDiff ε).continuous_deriv (by simp)) hW t

/-- **第 1 项（`H²` 层面的 `C¹` 性）**：`t ↦ (D^γū_ε(t))_{|γ|≤2}` 的每个分量
在 `L²` 中可导（从而在 `[0,T]` 上 `C¹`），导数连续。 -/
theorem Wmoll_contDiff {ε : ℝ} (hε : 0 < ε) {W : MultiIndex n → ℝ → En → ℝ}
    {γ : MultiIndex n}
    (hW : MemLp (timeCurve T (fun s => W γ s)) 2 (volume : Measure ℝ)) :
    ∀ t : ℝ, HasDerivAt (Wmoll T ε W γ) (WmollD T ε W γ t) t :=
  fun t => Wmoll_hasDerivAt hε hW t

/-- `WmollD` 的连续性（`deriv (ospKernel ε)` 有界、紧支撑）。 -/
theorem WmollD_continuous {ε : ℝ} (hε : 0 < ε) {W : MultiIndex n → ℝ → En → ℝ}
    {γ : MultiIndex n}
    (hW : MemLp (timeCurve T (fun s => W γ s)) 2 (volume : Measure ℝ)) :
    Continuous (WmollD T ε W γ) := by
  obtain ⟨M', hM'⟩ := ospKernel_deriv_bound hε
  exact osp_continuous_ospTimeMollify_abs (X := L2v) (r := ε) (M := M') hε.le
    hM' (fun h hh => ospKernel_deriv_eq_zero hε hh)
    ((ospKernel_contDiff ε).continuous_deriv (by simp)) hW

/-!
## 四、未交付的部分（诚实声明）

第 4–6 步**未**在本文件完成，故 `S09o` 的 `hB` 接口仍在，定理 4 的 (ii) **未**证成。
具体缺口（按依赖顺序）：

1. **磨光曲线的能量恒等式**（逐 `ε`）：
   ```text
   ∑_i ‖D_iū_ε(t)‖² - ∑_i ‖D_iū_ε(s)‖² = ∫_s^t -2⟪Δū_ε(τ), ū_ε'(τ)⟫ dτ .
   ```
   需要：`W γ` 按核 `η_ε` / `η_ε'` 的时间磨光 `Wmoll`、`WmollD` 的空间弱导数
   （`S09n.hasWeakDerivMulti_bochner` 的实例化）、`t ↦ ∑_i‖Wmoll [i] t‖²` 的
   牛顿–莱布尼茨（`intervalIntegral.integral_eq_sub_of_hasDerivAt`），
   以及逐时刻弱分部积分 `⟪D_iū_ε(τ), D_iū_ε'(τ)⟫ = -⟪D_i²ū_ε(τ), ū_ε'(τ)⟫`
   （第 39 条：第二因子只属 `H¹`，由本文件第 0 节的免紧支撑分部积分给出）。

2. **`ε → 0` 的极限**：
   `Wmoll γ → W γ`（第 2 项逐 `γ`）、`umollD → ū'`（第 3 项）、
   `∑_i⟪Wmoll [i,i], umollD⟫ → ∑_i⟪W [i,i], ū'⟫`（`L²(0,T;L²)` 中的
   Cauchy–Schwarz + Hölder），再由
   `Φ_ε(t) - Φ_ε(s) = ∫_s^t g_ε` 取极限得 `Φ(t) - Φ(s) = ∫_s^t g`
   （`Φ`、`g` 分别为 `∑_i‖D_iū‖²` 与 `-2∑_i∫Δū·ū'`）。
   端点由所得绝对连续代表元的连续性取（第 41 条）。

3. **与 `S09m` 拼装**：`S09m.h1_estimate_of_energyIdentities` 需要
   `Φ`（一阶能量）、`Ψ`（零阶能量，`S09k.exists_energyIdentity_L2` 给出）
   的能量恒等式与 `|g| ≤ C F`、`|h| ≤ C F` 的界，得 (H1)，再逐 `γ` 用于
   `S09o.theorem4_ii_reduction` 的 `hB`。

-/
end ch05s09

end LeanProject.PDE
