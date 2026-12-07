import MathNote.PDE.Ch05.S02l_WinfOsc
import MathNote.PDE.Ch05.S03d_BoundaryDensity

/-!
# 第 5 章 §5.2 `proposition:ch05-Winftyp` (2)：Step 3（振荡序列）

对应 LaTeX：`contents/Chapter-05/section-02.tex` 的
`\label{proposition:ch05-Winftyp-2}`（第 1710 行陈述，第 1898–2305 行证明）的
**Step 3**（第 2027–2305 行）。

笔记原文（第 2029–2041 行）：

> 取 `x_0\in U` 和 `r>0`，使得 `\overline{B(x_0,r)}\subseteq U`。取非零函数
> `\varphi\in C_c^\infty(B(x_0,r))`。对 `N=1,2,\cdots`，定义
> `u_N(x):= N^{-k-\frac12}\varphi(x)\sin(Nx_1)`。

## 本文件状态

本文件承载 Step 3 的 (i) 上界与 (ii) 的主项分解（`proposition:ch05-Winftyp` 的
Step 3 (i)–(ii)）：`tendsto_wkpENorm_winfOsc`、`abs_iterDeriv_winfOsc_sub_main_le_aux` 等。
Step 3 (ii) 的下界与主定理组装在 `S02n_WinfLower.lean`。两条实现注记：

* `abs_iterDeriv_winfOsc_sub_main_le_aux` 特化到 `β = List.replicate (k+1) i₀` 时，
  `Mask (List.replicate (k+1) i₀)` 出现在陈述中会使 `whnf` 超时；`S02n` 因此对一般 `β`
  陈述（带 `β.length = k+1` 与「分量全为 `i₀`」两个假设）；
* `S02n` 把 `L^1` 下界提升到任意 `1 ≤ p ≤ ∞` 用的是有限测度集上的指数单调，
  不是笔记的 Riemann–Lebesgue（差异记在 `S02n` 文件头）。

-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、把 `wkpENorm` 化成 `iterDeriv` 的 `L^p` 半范数之和

`wkpENorm` 的定义里用 `Classical.choose` 取弱导数的代表。光滑函数的弱导数唯一，
故该代表与 `iterDeriv u is` 几乎处处相等，半范数因此可以用显式的 `iterDeriv` 计算。
这是 Step 3 全部估计（上界与下界）的入口。 -/

/-- **光滑函数的 `wkpTerm` 等于 `iterDeriv` 的 `L^p` 半范数**。

`wkpTerm` 内部用 `Classical.choose` 从 `MemWkpOn` 中取弱导数代表；光滑函数的
每个弱导数代表都与 `iterDeriv u is` 几乎处处相等（`HasWeakDerivMulti.ae_eq`），
而 `eLpNorm` 只依赖 a.e. 类。 -/
theorem wkpTerm_eq_eLpNorm_iterDeriv {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p k Ω u) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    {is : MultiIndex n} (his : is.length ≤ k) :
    wkpTerm p k Ω u hu is = eLpNorm (iterDeriv u is) p (volume.restrict Ω) := by
  rw [wkpTerm, dif_pos his]
  exact eLpNorm_congr_ae (ae_restrict_of_ae (HasWeakDerivMulti.ae_eq
    (Classical.choose_spec (hu is his)).1 (hasWeakDerivMulti_iterDeriv hs is)))

/-- 光滑函数的 `wkpENorm` 是 `iterDeriv` 各阶 `L^p` 半范数之和。 -/
theorem wkpENorm_eq_sum_eLpNorm_iterDeriv {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p k Ω u) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) u) :
    wkpENorm p k Ω u hu =
      ∑ is ∈ listsUpTo k, eLpNorm (iterDeriv u is) p (volume.restrict Ω) := by
  rw [wkpENorm_eq_sum]
  exact Finset.sum_congr rfl fun is his =>
    wkpTerm_eq_eLpNorm_iterDeriv hu hs (mem_listsUpTo.mp his)

/-- **单个 `iterDeriv` 的 `L^p` 半范数被 `wkpENorm` 控制**（下界估计的入口）。 -/
theorem eLpNorm_iterDeriv_le_wkpENorm {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p k Ω u) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    {is : MultiIndex n} (his : is.length ≤ k) :
    eLpNorm (iterDeriv u is) p (volume.restrict Ω) ≤ wkpENorm p k Ω u hu := by
  rw [wkpENorm_eq_sum_eLpNorm_iterDeriv hu hs]
  refine Finset.single_le_sum (f := fun t => eLpNorm (iterDeriv u t) p (volume.restrict Ω))
    (fun _ _ => bot_le) (mem_listsUpTo.mpr his)

/-! ## 二、沿单一坐标的 `iterDeriv`

笔记 Step 3 的两个方向都只需 `u_N = N^{-k-1/2}φ·sin(Nx_1)` 沿 `x_1` 方向的导数。
下面把「沿单一坐标的 `iterDeriv`」化成一元 `iteratedDeriv`。 -/

/-- 一元函数复合单个坐标后的方向导数：沿 `e_i` 求导得到 `deriv`（`i = i₀` 时）或 `0`。 -/
theorem fderiv_comp_coord_apply' {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (x : EuclideanSpace ℝ (Fin n)) (i i₀ : Fin n) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => h (y i₀)) x
        (EuclideanSpace.single i 1) = if i = i₀ then deriv h (x i₀) else 0 := by
  rw [show (fun y : EuclideanSpace ℝ (Fin n) => h (y i₀))
      = (h ∘ fun y : EuclideanSpace ℝ (Fin n) => y i₀) from rfl]
  have hfd : HasFDerivAt h (fderiv ℝ h (x i₀)) ((fun y : EuclideanSpace ℝ (Fin n) => y i₀) x) :=
    hh.differentiableAt.hasFDerivAt
  have hin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y i₀)
      (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
  have hcomp := hfd.comp x hin
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  by_cases h : i = i₀
  · subst h
    rw [if_pos rfl]
    have h1 : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.single i 1) = 1 := by
      show (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) i = 1
      simp
    rw [h1]
    show (fderiv ℝ h (x i)) 1 = deriv h (x i)
    rfl
  · rw [if_neg h]
    have h1 : (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.single i 1) = 0 := by
      show (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) i₀ = 0
      simp [h]
    rw [h1, map_zero]

/-- **沿单一坐标的桥接**：`g : ℝ → ℝ` 光滑、`l` 的每个分量都是 `i₀` 时，
`iterDeriv (g ∘ x_{i₀}) l = iteratedDeriv l.length g ∘ x_{i₀}`。 -/
theorem iterDeriv_coord_eq {g : ℝ → ℝ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (i₀ : Fin n) :
    ∀ (l : MultiIndex n), (∀ j ∈ l, j = i₀) →
      iterDeriv (fun x : EuclideanSpace ℝ (Fin n) => g (x i₀)) l
        = fun x => iteratedDeriv l.length g (x i₀) := by
  intro l
  induction l with
  | nil =>
      intro _
      simp
  | cons i is ih =>
      intro hl
      have hi : i = i₀ := hl i List.mem_cons_self
      have htail : ∀ j ∈ is, j = i₀ := fun j hj => hl j (List.mem_cons_of_mem i hj)
      rw [iterDeriv_cons, ih htail]
      funext x
      have hdiff : Differentiable ℝ (iteratedDeriv is.length g) := by
        have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) (iteratedDeriv is.length g) := by
          rw [iteratedDeriv_eq_iterate]
          exact ContDiff.iterate_deriv is.length hg
        exact hc.differentiable (by simp)
      rw [fderiv_comp_coord_apply' hdiff x i i₀, if_pos hi]
      show deriv (iteratedDeriv is.length g) (x i₀) = iteratedDeriv (i :: is).length g (x i₀)
      rw [List.length_cons, ← iteratedDeriv_succ]

/-- `sin(N·)` 的一元迭代导数：`(d/dt)^m sin(Nt) = N^m sin(Nt + mReal.pi/2)`。 -/
theorem iteratedDeriv_sin_mul (N : ℝ) (m : ℕ) :
    iteratedDeriv m (fun t : ℝ => Real.sin (N * t))
      = fun t => N ^ m * Real.sin (N * t + m * (Real.pi / 2)) := by
  induction m with
  | zero =>
      funext t
      simp
  | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      have h1 : HasDerivAt (fun s : ℝ => N * s + m * (Real.pi / 2)) N t := by
        simpa using ((hasDerivAt_id t).const_mul N).const_add (m * (Real.pi / 2))
      have h2 : HasDerivAt Real.sin (Real.cos (N * t + m * (Real.pi / 2)))
          (N * t + m * (Real.pi / 2)) := Real.hasDerivAt_sin _
      have h3 : HasDerivAt (fun s : ℝ => N ^ m * Real.sin (N * s + m * (Real.pi / 2)))
          (N ^ m * (Real.cos (N * t + m * (Real.pi / 2)) * N)) t :=
        (h2.comp t h1).const_mul (N ^ m)
      rw [h3.deriv]
      have harg : N * t + ↑m * (Real.pi / 2) + Real.pi / 2 = N * t + ↑(m + 1) * (Real.pi / 2) := by
        push_cast
        ring
      have hcos : Real.cos (N * t + ↑m * (Real.pi / 2))
          = Real.sin (N * t + ↑(m + 1) * (Real.pi / 2)) := by
        rw [← Real.sin_add_pi_div_two (N * t + ↑m * (Real.pi / 2)), harg]
      rw [hcos, pow_succ]
      ring

/-- **`sin(N x_{i₀})` 沿 `i₀` 的迭代导数**。 -/
theorem iterDeriv_sin_coord (N : ℝ) (i₀ : Fin n) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    iterDeriv (fun x : EuclideanSpace ℝ (Fin n) => Real.sin (N * x i₀))
        (List.replicate m i₀) x = N ^ m * Real.sin (N * x i₀ + m * (Real.pi / 2)) := by
  have hmem : ∀ j ∈ List.replicate m i₀, j = i₀ := fun j hj => List.eq_of_mem_replicate hj
  rw [iterDeriv_coord_eq (g := fun t : ℝ => Real.sin (N * t)) (by fun_prop) i₀ _ hmem]
  simp only [List.length_replicate, iteratedDeriv_sin_mul]

/-- **`sin(N x_{i₀})` 沿 `i₀` 的迭代导数的一致界**：`|D^{0^m} sin(Nx_{i₀})| ≤ N^m`。 -/
theorem abs_iterDeriv_sin_coord_le {N : ℝ} (hN : 0 ≤ N) (i₀ : Fin n) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    |iterDeriv (fun x : EuclideanSpace ℝ (Fin n) => Real.sin (N * x i₀))
        (List.replicate m i₀) x| ≤ N ^ m := by
  rw [iterDeriv_sin_coord]
  rw [abs_mul, abs_pow, abs_of_nonneg hN]
  exact mul_le_of_le_one_right (pow_nonneg hN m) (Real.abs_sin_le_one _)

/-! ## 三、`subIdx`（掩码对应的子多指标）的基本性质

Leibniz 公式 `ext_iterDeriv_mul_eq_leib` 把 `D^α(f·g)` 展开成对掩码 `σ : Mask α` 的
有限和，项为 `D^{subIdx α σ}f · D^{subIdx α (cmask σ)}g`。对 `α = 0^m`（全为第 `i₀` 个
坐标）的两个因子分别是 `D^{0^{|σ|}}f` 与 `D^{0^{m-|σ|}}g`，故需要「`subIdx` 的元素仍在
原多指标中」。 -/

/-- `subIdx` 保持元素：`subIdx is σ` 是 `is` 的子列表。 -/
theorem mem_subIdx : ∀ (is : MultiIndex n) (σ : Mask is) (j : Fin n),
    j ∈ subIdx is σ → j ∈ is := by
  intro is
  induction is with
  | nil =>
      intro σ j h
      rw [subIdx_nil] at h
      exact absurd h (List.not_mem_nil)
  | cons i is ih =>
      intro σ j h
      rw [← bcons_self_tail (σ := σ), subIdx_bcons] at h
      split at h
      · rcases List.mem_cons.mp h with h' | h'
        · exact h' ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem i (ih (Fin.tail σ) j h')
      · exact List.mem_cons_of_mem i (ih (Fin.tail σ) j h)

/-- 若 `is` 的每个分量都是 `i₀`，则 `subIdx is σ` 的每个分量也是 `i₀`。 -/
theorem subIdx_eq_of_coord {is : MultiIndex n} {σ : Mask is} {i₀ : Fin n}
    (h : ∀ j ∈ is, j = i₀) : ∀ j ∈ subIdx is σ, j = i₀ :=
  fun j hj => h j (mem_subIdx is σ j hj)

/-! ## 四、Step 3 的振荡序列

笔记第 2036–2041 行：`u_N(x) = N^{-k-\frac12}\varphi(x)\sin(Nx_1)`，
第 2031–2034 行取 `x_0 ∈ U`、`r > 0` 使 `\overline{B(x_0,r)} ⊆ U`，
`\varphi ∈ C_c^\infty(B(x_0,r))` 非零。

系数 `N^{-k-\frac12}` 在本文件里写成等价的 `1/(\sqrt N · N^k)`（`N ≥ 1` 时
`N^{-k-\frac12} = N^{-(k+1)}·N^{1/2} = \sqrt N/N^{k+1}`），这样两个关键恒等式
`c_N·N^m ≤ N^{-1/2}`（`m ≤ k`）与 `c_N·N^{k+1} = N^{1/2}` 都只用自然数幂。 -/

/-- Step 3 的振荡序列 `u_N(x) = (√N·N^k)^{-1} φ(x) sin(N x_{i₀})`。 -/
noncomputable def winfOsc (k : ℕ) (i₀ : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (N : ℕ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ * (φ x * Real.sin ((N : ℝ) * x i₀))

/-- 振荡序列的系数 `c_N = (√N·N^k)^{-1} ≥ 0`。 -/
theorem winfOsc_coef_nonneg (k N : ℕ) :
    0 ≤ (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ := by
  have : (0 : ℝ) ≤ Real.sqrt (N : ℝ) * (N : ℝ) ^ k := by positivity
  exact inv_nonneg.mpr this

/-- **系数与 `N^m` 的乘积**（`m ≤ k`）：`c_N N^m ≤ N^{-1/2}`。 -/
theorem winfOsc_coef_mul_pow_le {k m : ℕ} (hm : m ≤ k) {N : ℕ} (hN : 1 ≤ N) :
    (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ * (N : ℝ) ^ m ≤ 1 / Real.sqrt (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hden : (0 : ℝ) < Real.sqrt (N : ℝ) * (N : ℝ) ^ k := by positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmono : (N : ℝ) ^ m ≤ (N : ℝ) ^ k := pow_le_pow_right₀ hN1 hm
  have h1 : (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ * (N : ℝ) ^ m
      = (N : ℝ) ^ m / (Real.sqrt (N : ℝ) * (N : ℝ) ^ k) := by
    rw [inv_mul_eq_div]
  rw [h1, div_le_div_iff₀ hden hs]
  have h2 := mul_le_mul_of_nonneg_right hmono hs.le
  nlinarith [h2]

/-- **系数与 `N^{k+1}` 的乘积**：`c_N N^{k+1} = N^{1/2}`。 -/
theorem winfOsc_coef_mul_pow_succ {k N : ℕ} (hN : 1 ≤ N) :
    (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ * (N : ℝ) ^ (k + 1) = Real.sqrt (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := by
    rw [← pow_two, Real.sq_sqrt hNpos.le]
  have hden : (Real.sqrt (N : ℝ) * (N : ℝ) ^ k) ≠ 0 := by positivity
  have hNk : (N : ℝ) ^ k ≠ 0 := by positivity
  rw [inv_mul_eq_div, pow_succ]
  field_simp
  nlinarith [hsq]

/-- 振荡序列光滑（`φ` 光滑时）。 -/
theorem contDiff_winfOsc {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (k : ℕ) (i₀ : Fin n) (N : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (winfOsc k i₀ φ N) := by
  unfold winfOsc
  fun_prop

/-- 振荡序列的支撑含于 `φ` 的支撑，故紧支撑。 -/
theorem hasCompactSupport_winfOsc {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : HasCompactSupport φ) (k : ℕ) (i₀ : Fin n) (N : ℕ) :
    HasCompactSupport (winfOsc k i₀ φ N) := by
  have hcomm : winfOsc k i₀ φ N
      = fun x => φ x * ((Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ * Real.sin ((N : ℝ) * x i₀)) := by
    funext x
    unfold winfOsc
    ring
  rw [hcomm]
  exact hφ.mul_right

/-- **`sin(N x_{i₀})` 沿 `i₀` 的迭代导数的一般形式**（`l` 的每个分量都是 `i₀`）。 -/
theorem iterDeriv_sin_coord' (N : ℝ) {i₀ : Fin n} {l : MultiIndex n}
    (hl : ∀ j ∈ l, j = i₀) (x : EuclideanSpace ℝ (Fin n)) :
    iterDeriv (fun x : EuclideanSpace ℝ (Fin n) => Real.sin (N * x i₀)) l x
      = N ^ l.length * Real.sin (N * x i₀ + l.length * (Real.pi / 2)) := by
  rw [iterDeriv_coord_eq (g := fun t : ℝ => Real.sin (N * t)) (by fun_prop) i₀ l hl]
  exact congrFun (iteratedDeriv_sin_mul N l.length) _

/-- **`sin(N x_{i₀})` 沿 `i₀` 的迭代导数的一致界**：`|D^l sin(Nx_{i₀})| ≤ N^{|l|}`。 -/
theorem abs_iterDeriv_sin_coord_le' {N : ℝ} (hN : 0 ≤ N) {i₀ : Fin n} {l : MultiIndex n}
    (hl : ∀ j ∈ l, j = i₀) (x : EuclideanSpace ℝ (Fin n)) :
    |iterDeriv (fun x : EuclideanSpace ℝ (Fin n) => Real.sin (N * x i₀)) l x| ≤ N ^ l.length := by
  rw [iterDeriv_sin_coord' N hl x, abs_mul, abs_pow, abs_of_nonneg hN]
  exact mul_le_of_le_one_right (pow_nonneg hN l.length) (Real.abs_sin_le_one _)

/-- `sin(N·)` 的一元迭代导数的一致界：`|(d/dt)^m sin(Nt)| ≤ N^m`（`N ≥ 0`）。 -/
theorem abs_iteratedDeriv_sin_mul_le {N : ℝ} (hN : 0 ≤ N) (m : ℕ) (t : ℝ) :
    |iteratedDeriv m (fun t : ℝ => Real.sin (N * t)) t| ≤ N ^ m := by
  rw [iteratedDeriv_sin_mul, abs_mul, abs_pow, abs_of_nonneg hN]
  exact mul_le_of_le_one_right (pow_nonneg hN m) (Real.abs_sin_le_one _)

/-- **`D^l sin(N x_{i₀})` 的形状**：它或者是零，或者是某个一元迭代导数 `(d/dt)^m sin(Nt)`
复合 `x_{i₀}`，且 `m ≤ |l|`。

（`sin(N x_{i₀})` 只依赖第 `i₀` 个坐标：沿其它方向求导得 `0`。） -/
theorem iterDeriv_sin_coord_aux (N : ℝ) (i₀ : Fin n) :
    ∀ (l : MultiIndex n), ∃ m : ℕ, m ≤ l.length ∧
      ((iterDeriv (fun x : EuclideanSpace ℝ (Fin n) => Real.sin (N * x i₀)) l
          = fun x => iteratedDeriv m (fun t : ℝ => Real.sin (N * t)) (x i₀))
        ∨ iterDeriv (fun x : EuclideanSpace ℝ (Fin n) => Real.sin (N * x i₀)) l = 0) := by
  intro l
  induction l with
  | nil =>
      refine ⟨0, Nat.zero_le _, Or.inl ?_⟩
      simp
  | cons i l ih =>
      obtain ⟨m, hm, hcase⟩ := ih
      rcases hcase with h | h
      · -- `D^l G = (d/dt)^m sin(Nt) ∘ x_{i₀}`
        have hdiff : Differentiable ℝ (iteratedDeriv m (fun t : ℝ => Real.sin (N * t))) := by
          have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) (iteratedDeriv m (fun t : ℝ => Real.sin (N * t))) := by
            rw [iteratedDeriv_eq_iterate]
            fun_prop
          exact hc.differentiable (by simp)
        by_cases hii : i = i₀
        · refine ⟨m + 1, Nat.succ_le_succ hm, Or.inl ?_⟩
          rw [iterDeriv_cons, h]
          funext x
          rw [fderiv_comp_coord_apply' hdiff x i i₀, if_pos hii, ← iteratedDeriv_succ]
        · refine ⟨m, Nat.le_succ_of_le hm, Or.inr ?_⟩
          rw [iterDeriv_cons, h]
          funext x
          rw [fderiv_comp_coord_apply' hdiff x i i₀, if_neg hii]
          rfl
      · -- `D^l G = 0`
        refine ⟨m, Nat.le_succ_of_le hm, Or.inr ?_⟩
        rw [iterDeriv_cons, h]
        funext x
        simp

/-- **`D^l sin(N x_{i₀})` 的一致界（任意多指标）**：`|D^l sin(N x_{i₀})| ≤ N^{|l|}`。 -/
theorem abs_iterDeriv_sin_coord_le_gen {N : ℝ} (hN : 1 ≤ N) (i₀ : Fin n)
    (l : MultiIndex n) (x : EuclideanSpace ℝ (Fin n)) :
    |iterDeriv (fun x : EuclideanSpace ℝ (Fin n) => Real.sin (N * x i₀)) l x|
      ≤ N ^ l.length := by
  obtain ⟨m, hm, hcase⟩ := iterDeriv_sin_coord_aux N i₀ l
  rcases hcase with h | h
  · rw [h]
    exact (abs_iteratedDeriv_sin_mul_le (le_trans zero_le_one hN) m (x i₀)).trans
      (pow_le_pow_right₀ hN hm)
  · rw [h]
    simp [pow_nonneg (le_trans zero_le_one hN)]

/-- **Leibniz 展开后的逐点上界**（对应笔记第 2044–2064 行的估计）。

`|D^γ u_N(x)| ≤ c_N Σ_σ |D^{subIdx γ σ}φ(x)| · N^{|subIdx γ (cmask σ)|}`；
由于 `|subIdx γ (cmask σ)| ≤ k`，用 `c_N N^k ≤ N^{-1/2}` 得
`|D^γ u_N(x)| ≤ N^{-1/2} Σ_σ |D^{subIdx γ σ}φ(x)|`。 -/
theorem abs_iterDeriv_winfOsc_le (k : ℕ) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) {i₀ : Fin n} {is : MultiIndex n}
    (his : is.length ≤ k) {N : ℕ} (hN : 1 ≤ N)
    (x : EuclideanSpace ℝ (Fin n)) :
    |iterDeriv (winfOsc k i₀ φ N) is x|
      ≤ (1 / Real.sqrt (N : ℝ)) * ∑ σ : Mask is, |iterDeriv φ (subIdx is σ) x| := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun x => Real.sin ((N : ℝ) * x i₀) with hg_def
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g := by
    rw [hg_def]; fun_prop
  have hmul : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => φ x * g x) := hφ.mul hg
  have hcoef : 0 ≤ (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ := winfOsc_coef_nonneg k N
  -- 振荡序列是「常数 × 乘积」
  have hosc : iterDeriv (winfOsc k i₀ φ N) is
      = fun x => (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ * iterDeriv (fun x => φ x * g x) is x := by
    conv_lhs => rw [show winfOsc k i₀ φ N
      = fun x => (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ * (fun y => φ y * g y) x from rfl]
    exact iterDeriv_const_mul _ _ is hmul
  rw [hosc, abs_mul, abs_of_nonneg hcoef]
  -- Leibniz 展开
  have hleib : iterDeriv (fun x => φ x * g x) is
      = fun x => ∑ σ : Mask is, iterDeriv φ (subIdx is σ) x *
          iterDeriv g (subIdx is (cmask σ)) x := by
    rw [ext_iterDeriv_mul_eq_leib hφ hg is, leib_fun_eq]
  rw [hleib]
  -- 第一步：把和的绝对值换成逐项绝对值之和，并用 `|D^l sin| ≤ N^{|l|} ≤ N^k`
  have hstep : |∑ σ : Mask is, iterDeriv φ (subIdx is σ) x *
        iterDeriv g (subIdx is (cmask σ)) x|
      ≤ ∑ σ : Mask is, |iterDeriv φ (subIdx is σ) x| * (N : ℝ) ^ k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun σ _ => ?_))
    rw [abs_mul]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hb := abs_iterDeriv_sin_coord_le_gen hN1 i₀ (subIdx is (cmask σ)) x
    have hlen : (subIdx is (cmask σ)).length ≤ k :=
      le_trans (subIdx_length_le is (cmask σ)) his
    have hNk : (N : ℝ) ^ (subIdx is (cmask σ)).length ≤ (N : ℝ) ^ k :=
      pow_le_pow_right₀ (by exact_mod_cast hN) hlen
    exact mul_le_mul_of_nonneg_left (hb.trans hNk) (abs_nonneg _)
  have hCN : (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ * (N : ℝ) ^ k ≤ 1 / Real.sqrt (N : ℝ) :=
    winfOsc_coef_mul_pow_le (le_refl k) hN
  calc (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ *
        |∑ σ : Mask is, iterDeriv φ (subIdx is σ) x * iterDeriv g (subIdx is (cmask σ)) x|
      ≤ (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ *
          ∑ σ : Mask is, |iterDeriv φ (subIdx is σ) x| * (N : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hstep hcoef
    _ = ∑ σ : Mask is, (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ *
          (|iterDeriv φ (subIdx is σ) x| * (N : ℝ) ^ k) := by
        rw [Finset.mul_sum]
    _ = ∑ σ : Mask is, ((Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ * (N : ℝ) ^ k) *
          |iterDeriv φ (subIdx is σ) x| := by
        exact Finset.sum_congr rfl (fun σ _ => by ring)
    _ = ((Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ * (N : ℝ) ^ k) *
          ∑ σ : Mask is, |iterDeriv φ (subIdx is σ) x| := by
        rw [Finset.mul_sum]
    _ ≤ (1 / Real.sqrt (N : ℝ)) * ∑ σ : Mask is, |iterDeriv φ (subIdx is σ) x| :=
        mul_le_mul_of_nonneg_right hCN
          (Finset.sum_nonneg (fun σ _ => abs_nonneg _))

/-- `eLpNorm` 对取绝对值不变（实值函数）。 -/
theorem eLpNorm_abs_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) (p : ℝ≥0∞) :
    eLpNorm (fun x => |f x|) p (volume.restrict Ω) = eLpNorm f p (volume.restrict Ω) := by
  have h : (fun x => |f x|) = fun x => ‖f x‖ := by
    funext x
    rw [Real.norm_eq_abs]
  rw [h, eLpNorm_norm f hf]

/-- Step 3 (i) 的常数：`C = Σ_{|γ|≤k} Σ_σ ‖D^{subIdx γ σ}φ‖_{L^p(Ω)}`。

只依赖 `φ, k, p, Ω`，不依赖 `N`（笔记第 2066–2076 行的 `C_{\gamma,p}` 求和）。 -/
noncomputable def winfOscConst (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑ is ∈ listsUpTo (n := n) k,
    ∑ σ : Mask is, eLpNorm (iterDeriv φ (subIdx is σ)) p (volume.restrict Ω)

/-- 常数 `C` 有限（`φ` 光滑紧支撑）。 -/
theorem winfOscConst_lt_top {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hφc : HasCompactSupport φ) (k : ℕ) : winfOscConst p Ω φ k < ⊤ := by
  rw [winfOscConst]
  refine ENNReal.sum_lt_top.mpr (fun is _ => ENNReal.sum_lt_top.mpr (fun σ _ => ?_))
  exact ((contDiff_iterDeriv hφ (subIdx is σ)).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_iterDeriv hφc (subIdx is σ))).eLpNorm_lt_top

/-- **Step 3 (i) 的逐项估计**：`‖D^γ u_N‖_{L^p} ≤ N^{-1/2} Σ_σ ‖D^σφ‖_{L^p}`，
故 `‖u_N‖_{W^{k,p}} ≤ N^{-1/2}·C`（笔记第 2044–2108 行）。 -/
theorem eLpNorm_iterDeriv_winfOsc_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) {i₀ : Fin n} {k : ℕ} {is : MultiIndex n}
    (his : is.length ≤ k) {N : ℕ} (hN : 1 ≤ N) :
    eLpNorm (iterDeriv (winfOsc k i₀ φ N) is) p (volume.restrict Ω)
      ≤ ENNReal.ofReal (1 / Real.sqrt (N : ℝ)) *
          ∑ σ : Mask is, eLpNorm (iterDeriv φ (subIdx is σ)) p (volume.restrict Ω) := by
  have hcont : Continuous (iterDeriv (winfOsc k i₀ φ N) is) :=
    (contDiff_iterDeriv (contDiff_winfOsc hφ k i₀ N) is).continuous
  have hle : eLpNorm (iterDeriv (winfOsc k i₀ φ N) is) p (volume.restrict Ω)
      ≤ eLpNorm (fun x => (1 / Real.sqrt (N : ℝ)) *
          ∑ σ : Mask is, |iterDeriv φ (subIdx is σ) x|) p (volume.restrict Ω) := by
    refine eLpNorm_mono_real hcont.aestronglyMeasurable (fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_iterDeriv_winfOsc_le k hφ his hN x
  refine hle.trans ?_
  have hsmul : (fun x => (1 / Real.sqrt (N : ℝ)) *
      ∑ σ : Mask is, |iterDeriv φ (subIdx is σ) x|)
      = (1 / Real.sqrt (N : ℝ)) • (fun x => ∑ σ : Mask is, |iterDeriv φ (subIdx is σ) x|) := rfl
  rw [hsmul, eLpNorm_const_smul]
  have hnonneg : (0 : ℝ) ≤ 1 / Real.sqrt (N : ℝ) := by positivity
  have hsum : eLpNorm (fun x => ∑ σ : Mask is, |iterDeriv φ (subIdx is σ) x|) p
        (volume.restrict Ω)
      ≤ ∑ σ : Mask is, eLpNorm (fun x => |iterDeriv φ (subIdx is σ) x|) p
          (volume.restrict Ω) := by
    have h := eLpNorm_sum_le (p := p) (μ := volume.restrict Ω) (s := Finset.univ)
      (f := fun σ x => |iterDeriv φ (subIdx is σ) x|) hp
    have key : (∑ σ : Mask is, (fun x => |iterDeriv φ (subIdx is σ) x|))
        = fun x => ∑ σ : Mask is, |iterDeriv φ (subIdx is σ) x| := by
      funext x
      rw [Finset.sum_apply]
    rw [key] at h
    exact h
  refine (mul_le_mul_of_nonneg_left hsum (by simp)).trans ?_
  have hrewrite : ∀ σ : Mask is, eLpNorm (fun x => |iterDeriv φ (subIdx is σ) x|) p
        (volume.restrict Ω) = eLpNorm (iterDeriv φ (subIdx is σ)) p (volume.restrict Ω) :=
    fun σ => eLpNorm_abs_eq ((contDiff_iterDeriv hφ (subIdx is σ)).continuous.aestronglyMeasurable) p
  rw [Finset.sum_congr rfl (fun σ _ => hrewrite σ), Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnonneg]

/-- 振荡序列属于 `W^{∞,p}(Ω)`。 -/
theorem winfOscMem {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hφc : HasCompactSupport φ) (k : ℕ) (i₀ : Fin n) (N : ℕ) :
    MemSobolevInftyOn p Ω (winfOsc k i₀ φ N) :=
  fun m => memWkpOn_of_contDiff_of_hasCompactSupport (contDiff_winfOsc hφ k i₀ N)
    (hasCompactSupport_winfOsc hφc k i₀ N) p m Ω

/-- **Step 3 (i)**（笔记第 2043–2110 行）：`‖u_N‖_{W^{k,p}(Ω)} → 0`。 -/
theorem tendsto_wkpENorm_winfOsc {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ) (k : ℕ) (i₀ : Fin n) :
    Tendsto (fun N : ℕ => (wkpENorm p k Ω (winfOsc k i₀ φ N)
      (winfOscMem hφ hφc k i₀ N k)).toReal) atTop (𝓝 0) := by
  have hCtop : winfOscConst p Ω φ k < ⊤ := winfOscConst_lt_top hφ hφc k
  have hbound : ∀ᶠ N : ℕ in atTop,
      (wkpENorm p k Ω (winfOsc k i₀ φ N) (winfOscMem hφ hφc k i₀ N k)).toReal
        ≤ (1 / Real.sqrt (N : ℝ)) * (winfOscConst p Ω φ k).toReal := by
    refine Eventually.mono (eventually_ge_atTop 1) (fun N hN => ?_)
    have hmain : wkpENorm p k Ω (winfOsc k i₀ φ N) (winfOscMem hφ hφc k i₀ N k)
        ≤ ENNReal.ofReal (1 / Real.sqrt (N : ℝ)) * winfOscConst p Ω φ k := by
      rw [wkpENorm_eq_sum_eLpNorm_iterDeriv (winfOscMem hφ hφc k i₀ N k)
        (contDiff_winfOsc hφ k i₀ N)]
      calc ∑ is ∈ listsUpTo (n := n) k,
            eLpNorm (iterDeriv (winfOsc k i₀ φ N) is) p (volume.restrict Ω)
          ≤ ∑ is ∈ listsUpTo (n := n) k, ENNReal.ofReal (1 / Real.sqrt (N : ℝ)) *
              ∑ σ : Mask is, eLpNorm (iterDeriv φ (subIdx is σ)) p (volume.restrict Ω) :=
            Finset.sum_le_sum (fun is his => eLpNorm_iterDeriv_winfOsc_le hp hφ
              (mem_listsUpTo.mp his) hN)
        _ = ENNReal.ofReal (1 / Real.sqrt (N : ℝ)) * winfOscConst p Ω φ k := by
            rw [winfOscConst, Finset.mul_sum]
    calc (wkpENorm p k Ω (winfOsc k i₀ φ N) (winfOscMem hφ hφc k i₀ N k)).toReal
        ≤ (ENNReal.ofReal (1 / Real.sqrt (N : ℝ)) * winfOscConst p Ω φ k).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCtop.ne) hmain
      _ = (1 / Real.sqrt (N : ℝ)) * (winfOscConst p Ω φ k).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  refine squeeze_zero' (Eventually.of_forall (fun N => ENNReal.toReal_nonneg)) hbound ?_
  have hsqrt : Tendsto (fun N : ℕ => 1 / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    simpa [Function.comp_def] using h
  simpa using hsqrt.mul_const ((winfOscConst p Ω φ k).toReal)

/-! ## 五、Step 3 (ii) 的第一段：拆出主项

笔记第 2142–2167 行把 `D^\beta u_N`（`\beta=(k+1,0,\cdots,0)`）写成

> `D^\beta u_N(x) = N^{1/2}\varphi(x)\sin(Nx_1+\frac{(k+1)\pi}{2}) + R(x)`，
> 其中 `|R(x)| ≤ C_\varphi N^{-1/2}`。

在掩码形式下，主项正是 Leibniz 和里**所有导数都落在 `\sin` 上**的那一项
（对应掩码 `\sigma_0\equiv\mathrm{false}`）；其余项的 `\sin` 导数阶数至多 `k`，
故乘以 `c_N` 后只剩 `N^{-1/2}`。 -/

/-- `subIdx` 与补掩码的长度之和等于原多指标的长度。 -/
theorem subIdx_length_add : ∀ (is : MultiIndex n) (σ : Mask is),
    (subIdx is σ).length + (subIdx is (cmask σ)).length = is.length := by
  intro is
  induction is with
  | nil =>
      intro σ
      rw [subIdx_nil, subIdx_nil]
      rfl
  | cons i is ih =>
      intro σ
      rw [← bcons_self_tail (σ := σ), cmask_bcons, subIdx_bcons, subIdx_bcons]
      have h := ih (Fin.tail σ)
      cases hb : σ 0 <;> simp [hb] <;> omega

/-- `subIdx is σ` 为空当且仅当掩码全为 `false`。 -/
theorem subIdx_eq_nil_iff : ∀ (is : MultiIndex n) (σ : Mask is),
    subIdx is σ = [] ↔ σ = fun _ => false := by
  intro is
  induction is with
  | nil =>
      intro σ
      refine ⟨fun _ => ?_, fun h => by rw [h]; exact subIdx_nil _⟩
      funext j
      exact Fin.elim0 j
  | cons i is ih =>
      intro σ
      have hgoal : subIdx (i :: is) σ
          = (if σ 0 then i :: subIdx is (Fin.tail σ) else subIdx is (Fin.tail σ)) := by
        rw [← bcons_self_tail (σ := σ)]
        exact subIdx_bcons i is (σ 0) (Fin.tail σ)
      rw [hgoal]
      constructor
      · intro h
        have h0 : σ 0 = false := by
          rcases hb : σ 0 with _ | _
          · rfl
          · simp [hb] at h
        have htail : Fin.tail σ = fun _ => false := by
          rcases hb : σ 0 with _ | _
          · simp only [hb, Bool.false_eq_true, if_false] at h
            exact (ih (Fin.tail σ)).mp h
          · simp [hb] at h
        funext j
        cases j using Fin.cases with
        | zero => simpa using h0
        | succ k =>
            have h2 := congrFun htail k
            simpa [Fin.tail] using h2
      · intro h
        have h0 : σ 0 = false := by simpa using congrFun h 0
        have htail : Fin.tail σ = fun _ => false := by
          funext k
          simpa [Fin.tail] using congrFun h k.succ
        simp [h0, htail, (ih (fun _ => false)).mpr rfl]

/-- 全 `true` 掩码对应的子多指标就是原多指标。 -/
theorem subIdx_true_eq_self : ∀ (is : MultiIndex n), subIdx is (fun _ => true) = is := by
  intro is
  induction is with
  | nil => exact subIdx_nil _
  | cons i is ih =>
      have h1 : (fun _ => true : Fin (i :: is).length → Bool) = bcons true (fun _ => true) := by
        funext j
        cases j using Fin.cases with
        | zero => rfl
        | succ k => rfl
      rw [h1, subIdx_bcons]
      simp [ih]

/-- **Step 3 (ii) 的主项分解**（笔记第 2142–2167 行）：

`D^\beta u_N(x) - N^{1/2}\varphi(x)\sin(Nx_{i_0}+\frac{(k+1)\pi}{2})` 的绝对值不超过
`N^{-1/2} Σ_σ |D^{subIdx β σ}\varphi(x)|`，其中 `β = 0^{k+1}`。

为减轻类型检查负担，这里对**一般**多指标 `β`（满足 `β.length = k+1` 且分量全为 `i₀`）陈述；
`β = 0^{k+1}` 是其特例（`abs_iterDeriv_winfOsc_sub_main_le`）。 -/
theorem abs_iterDeriv_winfOsc_sub_main_le_aux (k : ℕ) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) {i₀ : Fin n} {β : MultiIndex n}
    (hβlen : β.length = k + 1) (hβcoord : ∀ j ∈ β, j = i₀) {N : ℕ} (hN : 1 ≤ N)
    (x : EuclideanSpace ℝ (Fin n)) :
    |iterDeriv (winfOsc k i₀ φ N) β x
        - Real.sqrt (N : ℝ) * (φ x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2))|
      ≤ (1 / Real.sqrt (N : ℝ)) * ∑ σ : Mask β, |iterDeriv φ (subIdx β σ) x| := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun y : EuclideanSpace ℝ (Fin n) => Real.sin ((N : ℝ) * y i₀)) := by fun_prop
  have hmul : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun y : EuclideanSpace ℝ (Fin n) => φ y * Real.sin ((N : ℝ) * y i₀)) := hφ.mul hg
  have hc0 : 0 ≤ (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ := winfOsc_coef_nonneg k N
  -- 逐点 Leibniz 展开
  have hleib : iterDeriv (fun y : EuclideanSpace ℝ (Fin n) =>
        φ y * Real.sin ((N : ℝ) * y i₀)) β x
      = ∑ σ : Mask β, iterDeriv φ (subIdx β σ) x *
          iterDeriv (fun y : EuclideanSpace ℝ (Fin n) => Real.sin ((N : ℝ) * y i₀))
            (subIdx β (cmask σ)) x := by
    rw [ext_iterDeriv_mul_eq_leib hφ hg β, leib_apply_eq_sum]
  -- 振荡序列 = 常数 × 乘积
  have hosc : iterDeriv (winfOsc k i₀ φ N) β x
      = (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ *
          iterDeriv (fun y : EuclideanSpace ℝ (Fin n) =>
            φ y * Real.sin ((N : ℝ) * y i₀)) β x := by
    have h : winfOsc k i₀ φ N
        = fun y => (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ *
            (fun z => φ z * Real.sin ((N : ℝ) * z i₀)) y := rfl
    rw [h, iterDeriv_const_mul _ _ β hmul]
  -- 特殊掩码 `σ₀ ≡ false`
  have hsub0 : subIdx β (fun _ => false) = [] :=
    (subIdx_eq_nil_iff β (fun _ => false)).mpr rfl
  have hcm0 : cmask (fun _ => false : Mask β) = fun _ => true := by
    funext j
    simp [cmask]
  have hsub1 : subIdx β (fun _ => true : Mask β) = β := subIdx_true_eq_self β
  -- 主项的值
  have hgval : iterDeriv (fun y : EuclideanSpace ℝ (Fin n) => Real.sin ((N : ℝ) * y i₀))
        (subIdx β (cmask (fun _ => false : Mask β))) x
      = (N : ℝ) ^ (k + 1) * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2) := by
    rw [hcm0, hsub1, iterDeriv_sin_coord' (N : ℝ) hβcoord x, hβlen]
    push_cast
    ring_nf
  have hmain : (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ *
        (iterDeriv φ (subIdx β (fun _ => false)) x *
          iterDeriv (fun y : EuclideanSpace ℝ (Fin n) => Real.sin ((N : ℝ) * y i₀))
            (subIdx β (cmask (fun _ => false : Mask β))) x)
      = Real.sqrt (N : ℝ) *
          (φ x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2)) := by
    rw [hsub0, hgval]
    simp only [iterDeriv_nil]
    have hcoef : (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ * (N : ℝ) ^ (k + 1) = Real.sqrt (N : ℝ) :=
      winfOsc_coef_mul_pow_succ hN
    calc (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ *
          (φ x * ((N : ℝ) ^ (k + 1) *
            Real.sin ((N : ℝ) * x i₀ + ↑k * (Real.pi / 2) + Real.pi / 2)))
        = ((Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ * (N : ℝ) ^ (k + 1)) *
            (φ x * Real.sin ((N : ℝ) * x i₀ + ↑k * (Real.pi / 2) + Real.pi / 2)) := by ring
      _ = Real.sqrt (N : ℝ) *
            (φ x * Real.sin ((N : ℝ) * x i₀ + ↑k * (Real.pi / 2) + Real.pi / 2)) := by
          rw [hcoef]
  -- 求和拆分
  have hsplit : ∑ σ : Mask β, iterDeriv φ (subIdx β σ) x *
        iterDeriv (fun y : EuclideanSpace ℝ (Fin n) => Real.sin ((N : ℝ) * y i₀))
          (subIdx β (cmask σ)) x
      = (∑ σ ∈ Finset.univ.erase (fun _ => false : Mask β), iterDeriv φ (subIdx β σ) x *
          iterDeriv (fun y : EuclideanSpace ℝ (Fin n) => Real.sin ((N : ℝ) * y i₀))
            (subIdx β (cmask σ)) x)
        + iterDeriv φ (subIdx β (fun _ => false)) x *
          iterDeriv (fun y : EuclideanSpace ℝ (Fin n) => Real.sin ((N : ℝ) * y i₀))
            (subIdx β (cmask (fun _ => false : Mask β))) x :=
    (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ _)).symm
  -- 余项逐项估计
  have hrem : |∑ σ ∈ Finset.univ.erase (fun _ => false : Mask β), iterDeriv φ (subIdx β σ) x *
        iterDeriv (fun y : EuclideanSpace ℝ (Fin n) => Real.sin ((N : ℝ) * y i₀))
          (subIdx β (cmask σ)) x|
      ≤ ∑ σ ∈ Finset.univ.erase (fun _ => false : Mask β),
          |iterDeriv φ (subIdx β σ) x| * (N : ℝ) ^ k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun σ hσ => ?_))
    have hne : σ ≠ (fun _ => false : Mask β) := (Finset.mem_erase.mp hσ).1
    rw [abs_mul]
    have hnil : subIdx β σ ≠ [] := fun hnil => hne ((subIdx_eq_nil_iff β σ).mp hnil)
    have hlen1 : 1 ≤ (subIdx β σ).length := by
      rcases Nat.eq_zero_or_pos (subIdx β σ).length with h0 | h0
      · exact absurd (List.eq_nil_of_length_eq_zero h0) hnil
      · omega
    have hsum := subIdx_length_add β σ
    have hlenk : (subIdx β (cmask σ)).length ≤ k := by omega
    have hb : |iterDeriv (fun y : EuclideanSpace ℝ (Fin n) => Real.sin ((N : ℝ) * y i₀))
          (subIdx β (cmask σ)) x| ≤ (N : ℝ) ^ k :=
      (abs_iterDeriv_sin_coord_le_gen hN1 i₀ (subIdx β (cmask σ)) x).trans
        (pow_le_pow_right₀ hN1 hlenk)
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  -- 组装
  have hgoal : iterDeriv (winfOsc k i₀ φ N) β x
        - Real.sqrt (N : ℝ) *
          (φ x * Real.sin ((N : ℝ) * x i₀ + k * (Real.pi / 2) + Real.pi / 2))
      = (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ *
          (∑ σ ∈ Finset.univ.erase (fun _ => false : Mask β), iterDeriv φ (subIdx β σ) x *
            iterDeriv (fun y : EuclideanSpace ℝ (Fin n) => Real.sin ((N : ℝ) * y i₀))
              (subIdx β (cmask σ)) x) := by
    rw [hosc, hleib, hsplit, mul_add, hmain]
    ring
  rw [hgoal, abs_mul, abs_of_nonneg hc0]
  have hcoefk : (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ * (N : ℝ) ^ k ≤ 1 / Real.sqrt (N : ℝ) :=
    winfOsc_coef_mul_pow_le (le_refl k) hN
  have hsummono : ∑ σ ∈ Finset.univ.erase (fun _ => false : Mask β),
        |iterDeriv φ (subIdx β σ) x| * (N : ℝ) ^ k
      ≤ (∑ σ : Mask β, |iterDeriv φ (subIdx β σ) x|) * (N : ℝ) ^ k := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun σ _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg (le_trans zero_le_one hN1) k))
  calc (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ *
        |∑ σ ∈ Finset.univ.erase (fun _ => false : Mask β), iterDeriv φ (subIdx β σ) x *
          iterDeriv (fun y : EuclideanSpace ℝ (Fin n) => Real.sin ((N : ℝ) * y i₀))
            (subIdx β (cmask σ)) x|
      ≤ (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ *
          ∑ σ ∈ Finset.univ.erase (fun _ => false : Mask β),
            |iterDeriv φ (subIdx β σ) x| * (N : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hrem hc0
    _ ≤ (Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ *
          ((∑ σ : Mask β, |iterDeriv φ (subIdx β σ) x|) * (N : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hsummono hc0
    _ = ((Real.sqrt (N : ℝ) * (N : ℝ) ^ k)⁻¹ * (N : ℝ) ^ k) *
          (∑ σ : Mask β, |iterDeriv φ (subIdx β σ) x|) := by ring
    _ ≤ (1 / Real.sqrt (N : ℝ)) * (∑ σ : Mask β, |iterDeriv φ (subIdx β σ) x|) :=
        mul_le_mul_of_nonneg_right hcoefk (Finset.sum_nonneg (fun σ _ => abs_nonneg _))

end LeanProject.PDE
