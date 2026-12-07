import MathNote.PDE.Ch05.S09ad_VSide
import MathNote.PDE.Ch05.S09o_Rep

/-!
# 第 5 章 §9 定理 4：连续代表元形式的 Lions–Magenes 砖

对应 LaTeX：`contents/Chapter-05/section-09.tex`，
`theorem:ch05-更好空间映射`（L327–379），`Step 1` L344–356、`Step 2` L358–370、
`Step 3` L372–376。

## 一、任务

把定理 4 的结论改成**连续代表元形式**（与笔记 (i) 括号里「在一个零测集上重新定义之后」
逐字对应），并消去 `theorem4_ii'_full` 的假设 `hcont`。`S09ae_Hcont` 已机器验证
`hcont` 不可由 a.e. 型假设推出（`exists_weakDeriv_preserved_not_continuousOn`），
故正确路线只能是「存在连续代表元」，不能是「给定代表元连续」。

## 二、本文件交付的砖

| 步 | 内容 | Lean 声明 |
|---|---|---|
| 3 | Radon–Riesz 内核：弱连续 + 范数连续 ⟹ 强连续 | `continuousOn_of_forall_inner_of_norm` |
| 1 | 逐层连续代表元（Hilbert 值抽象微积分）：`t ↦ [D^αū(t)]` 在 `L²(ℝⁿ)` 中有连续代表元，范数平方绝对连续，满足能量恒等式与极大值估计 | `exists_continuousRep_of_hasWeakDerivTime` |
| 2 | 顶层（`|β| = m+1`）一阶能量的连续代表元：`Φ₀(t) = ∑ᵢ‖DᵢD^αū(t)‖²` 有连续代表元并满足牛顿–莱布尼茨公式 | `exists_continuous_Phi0` |
| 3′ | 把 3 落到 §9 的层曲线上：`hcont` 由「逐层弱连续 + 逐层范数连续」推出 | `hcont_of_weak_of_norm` |

## 三、最终定理本身（**2026-12-07 已交付**，见 `S09ag_Transport.lean`）

**更新**：下面的五件编码层搬运与最终定理已由 `Ch05/S09ag_Transport.lean` 全部完成
（`betterSpaceMap_jet`）：第 1 件 `memWkp0On_extOp_W`、第 2 件
`memLp_hmENorm_extOp_of_jets`、第 3 件 `aestronglyMeasurable_h1ZeroLp_extOp_W`、
第 5 件 `hasWeakDerivTimeAgainst_extOp`；第 4 件（联合可测性）与
`MemL2HmZeroTimeMeas` 的 B 项按编码修正作为陈述层假设保留。以下保留交付前的记录。

`betterSpaceMap_final`（目标陈述）**未在本文件中证成**。按 `AGENTS.md` §2.5.4 登记：

**(1) 缺什么。** 最终定理需要 `MemCTimeHm Set.univ T (m+1) F`。按 `S09l.step3_continuity`，
`MemCTimeHm` 恰好等价于「诸层 `t ↦ [D^γū(t)]`（`|γ| ≤ m+1`）在 `L²(ℝⁿ)` 中**都有**
连续代表元」。

* `|γ| ≤ m` 的层：已由本文件 `exists_continuousRep_of_hasWeakDerivTime` 给出
  （该层时间弱导数落在 `L²`，直接套 Hilbert 值抽象微积分 `osp_hilbertMoreCalculus`）。
* `|γ| = m+1` 的层：**缺**。该层的时间弱导数是 `D^γu'`，而 `u' ∈ H^m` 只保证
  `|γ| ≤ m`，故 `|γ| = m+1` 时时间弱导数只落在 `H^{-1}`，不能对该层直接套抽象微积分。

**(2) 为什么绕不开。** 顶层只满足：
* 范数平方绝对连续（本文件 `exists_continuous_Phi0`）；
* 与**试验函数**的配对连续（`⟪[D^{i::α}ū(t)], ψ⟫ = -⟪[D^αū(t)], ∂ᵢψ⟫`，`|α| = m`，
  右端连续）。

这两条**不足以**推出连续代表元：`continuousOn_of_forall_inner_of_norm` 要求配对对
**一切** `y ∈ L²` 连续，而顶层在坏时刻（零测集）没有控制。反例：取 `X = ℓ²`、
`f t = e_{⌊1/t⌋}`，则 `‖f t‖ ≡ 1` 连续、配对沿任何 `y ∈ ℓ²` 收敛到 `0`，
但 `f` 与任何连续函数都不 a.e. 相等（每个 `e_n` 在正测集上取到）。故顶层的连续代表元
需要额外信息，正是 Lions–Magenes 三元组 `H^{m+2} ⊂ H^{m+1} ⊂ (H^{m+2})^*` 的 `V^*` 层。

**(3) 缺的机器在哪。** 本库**已有**这套机器与定理 4 的完整证明，但只在**零迹 hmz 编码**
下：TimeCalculus/BetterSpaceMapFinal.lean 的 etterSpaceMap_LMInput 与
etterSpaceMap_zeroTrace，其内核 moreCalculus 用的正是
H¹₀ ⊂ L² ⊂ H^{-1} 三元组。

关键观察（下一轮应从这条入手）：**§9 的射流就是 hmz 射流**。按定义
（S09aa_TimeMeas.extWcurve），对 |γ| ≤ m+2

extWcurve D u γ t = hmzDerivRep Set.univ (m+2) (fun _ => D.op (u t)) ⟨γ, _⟩ 0，

即 extWcurve D u γ t 恰好是常值曲线 un _ => D.op (u t) 的 γ 阶 hmz 弱导数代表。
故把 §9 数据喂给 etterSpaceMap_zeroTrace（取 Ω = Set.univ、ū t := D.op (u t)、
' t := D.op (v t)）只差下面五件**编码层**的搬运，不再需要新的分析：

1. ∀ᵐ t, MemWkp0On 2 (m+2) Set.univ (ū t)：由 MemWkpOn 与 MemWkp0On 在
   Ω = univ 上等价（C_c^∞(ℝⁿ) 在 H^{m+2}(ℝⁿ) 中稠密，见 TimeCalculus/HkDensity）；
2. MemLp (fun t => (hmENorm Set.univ (m+2) (ū t)).toReal) 2：由 hLpJu 逐层求和；
3. AEStronglyMeasurable (fun t => h1ZeroLp Set.univ (ū t))：由 hmeasJu 在 β = []；
4. AEStronglyMeasurable (Function.uncurry ū)（**联合**可测性）：§9 现有假设里**没有**，
   需按 MemL2HmZeroTimeMeas 的口径补作编码修正（Bochner 空间 L²(0,T;H^{m+2})
   的定义本来就含它，故不是数学上的新要求，与
   TimeCalculus/BetterSpaceMapMeasurable.lean 文件头 TODO(statement fixed) 同源）；
5. HasWeakDerivTimeAgainst Set.univ T ū v'：由 hderiv 在 α = [] 处与内积
   （HasWeakDerivTime.map_clm）交换得到，与 S09l.exists_AC_pairing 的推理同类。

**(4) 估计。** 上述五件搬运按 TimeCalculus/BetterSpaceMapCompat.lean（188 行）与
BetterSpaceMapZeroTrace.lean（205 行）的规模估计 **400–700 行**；其中第 4 条要在
陈述层补一个假设（与库内既有的 MemL2HmZeroTimeMeas 一致，属编码修正而非弱化）。
本文件只交付四块砖；最终定理见 `S09ag_Transport.lean`。

## 四、与笔记的对应（已交付部分）

* 笔记 Step 1（L344–356）「`ū ∈ L²(0,T;H²(V))`、`‖ū‖ ≤ C‖u‖`」：
  `exists_continuousRep_of_hasWeakDerivTime` 是它在 `L²` 尺度的抽象形式，
  逐层套用即得各阶弱导数类的连续代表元。
* 笔记 Step 2（L358–370）「一阶能量恒等式与绝对连续性」：`exists_continuous_Phi0`。
* 笔记 Step 3（L372–376）「弱连续 + 范数连续 ⟹ 强连续（Radon–Riesz）」：
  `continuousOn_of_forall_inner_of_norm`、`hcont_of_weak_of_norm`。
-/

set_option maxHeartbeats 1000000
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
local notation "L2v" => Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-! ## 1. Radon–Riesz 内核（笔记 Step 3 的抽象内容）

若 `t ↦ f t` 弱连续（与每个 `y` 的内积连续）且 `t ↦ ‖f t‖` 连续，则 `t ↦ f t`
**强**连续：由

`‖f t - f t₀‖² = ‖f t‖² - 2⟪f t, f t₀⟫ + ‖f t₀‖²`

右端两项（`‖f t‖²` 与 `⟪f t, f t₀⟫`）都在 `t₀` 连续，且在 `t = t₀` 处右端为 `0`。 -/
theorem continuousOn_of_forall_inner_of_norm {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {f : ℝ → X} {T : ℝ}
    (hpair : ∀ y : X, ContinuousOn (fun t => inner ℝ y (f t)) (Set.Icc 0 T))
    (hnorm : ContinuousOn (fun t => ‖f t‖) (Set.Icc 0 T)) :
    ContinuousOn f (Set.Icc 0 T) := by
  intro t₀ ht₀
  -- 平方距离在 `t₀` 处连续且在 `t₀` 取 `0`
  have hsq : ContinuousWithinAt (fun t => ‖f t - f t₀‖ ^ 2) (Set.Icc 0 T) t₀ := by
    have h1 : ContinuousWithinAt (fun t => ‖f t‖ ^ 2) (Set.Icc 0 T) t₀ :=
      (hnorm.continuousWithinAt ht₀).pow 2
    have h2 : ContinuousWithinAt (fun t => inner ℝ (f t₀) (f t)) (Set.Icc 0 T) t₀ :=
      (hpair (f t₀)).continuousWithinAt ht₀
    have h3 : ContinuousWithinAt
        (fun t => ‖f t‖ ^ 2 - 2 * inner ℝ (f t₀) (f t) + ‖f t₀‖ ^ 2)
        (Set.Icc 0 T) t₀ :=
      ((h1.sub (h2.const_mul 2)).add continuousWithinAt_const)
    refine h3.congr_of_eventuallyEq ?_ ?_
    · filter_upwards with t
      rw [norm_sub_sq_real, real_inner_comm (f t) (f t₀)]
    · rw [norm_sub_sq_real]
  rw [Metric.continuousWithinAt_iff] at hsq ⊢
  intro ε hε
  have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
  have hval : ‖f t₀ - f t₀‖ ^ 2 = 0 := by simp
  obtain ⟨δ, hδpos, hδ⟩ := hsq (ε ^ 2) hε2
  refine ⟨δ, hδpos, fun t ht htd => ?_⟩
  have h1 : dist (‖f t - f t₀‖ ^ 2) (‖f t₀ - f t₀‖ ^ 2) < ε ^ 2 := hδ ht htd
  rw [hval, Real.dist_eq, sub_zero] at h1
  have hnn : (0 : ℝ) ≤ ‖f t - f t₀‖ ^ 2 := by positivity
  rw [abs_of_nonneg hnn] at h1
  have h2 : ‖f t - f t₀‖ < ε := by
    nlinarith [norm_nonneg (f t - f t₀)]
  rwa [dist_eq_norm]

/-! ## 2. 笔记 Step 1：逐层连续代表元（Hilbert 值抽象微积分）

设 `X` 是实 Hilbert 空间，`u, v : ℝ → X` 属 `L²(0,T;X)`，`v` 是 `u` 的时间弱导数。
则 `u` 有连续代表元 `G`，`t ↦ ‖G t‖²` 在 `[0,T]` 上绝对连续、满足能量恒等式，且有
极大值估计。

这是笔记 Step 1 的抽象形式：把 `X` 取成 `L²(ℝⁿ)`、`u = [D^αū]`、`v = [D^αū']`
（`|α| ≤ m` 时由 `hderiv` 给出），即得该层的连续代表元。 -/
theorem exists_continuousRep_of_hasWeakDerivTime {T : ℝ} (hT : 0 < T)
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {u v : ℝ → X} (hu : MemLpTime 2 T u) (hv : MemLpTime 2 T v)
    (hderiv : HasWeakDerivTime T u v) :
    ∃ G : ℝ → X, MemCTime T G ∧
      u =ᵐ[volume.restrict (Set.Ioo 0 T)] G ∧
      AbsolutelyContinuousOnInterval (fun t => ‖G t‖ ^ 2) 0 T ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ‖G t‖ ^ 2 = ‖G s‖ ^ 2 + ∫ τ in s..t, 2 * inner ℝ (v τ) (G τ)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T, ‖G t‖ ≤ C * w1pTimeNorm 2 T u v := by
  obtain ⟨G, h1, h2, h3, _, h4, C, hCpos, hCb⟩ :=
    osp_hilbertMoreCalculus (X := X) hT ⟨hu, v, hderiv, hv⟩ hderiv hv
  exact ⟨G, h1, h2, h3, h4, C, hCpos, hCb⟩

/-! ## 3. 笔记 Step 2：顶层一阶能量的连续代表元

`Φ₀(t) = ∑ᵢ‖DᵢD^αū(t)‖²` 的时间弱导数是
`G₀(t) = -2∑ᵢ⟪Dᵢ²D^αū(t), D^αū'(t)⟫`（`S09s.energyIdentity_H1`）；两者一般只属
`L¹(0,T)`，故用 `L¹` 版的连续代表元
（`S09s.exists_continuous_of_hasWeakDerivTime_L1`）。 -/
theorem exists_continuous_Phi0 {T : ℝ} (hT : 0 < T) {α : MultiIndex n}
    {W : MultiIndex n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {V : MultiIndex n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hWmem : ∀ γ s, MemLp (W γ s) 2 Vol)
    (hWtime : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s)))
    (hVtime : MemLpTime 2 T (fun s => h1ZeroLpVol (V α s)))
    (hdW : ∀ s γ, γ.length ≤ 2 → HasWeakDerivMulti (W α s) γ (W (γ ++ α) s))
    (hderiv : HasWeakDerivTime T (fun s => h1ZeroLpVol (W α s))
      (fun s => h1ZeroLpVol (V α s))) :
    ∃ Ψ : ℝ → ℝ, MemCTime T Ψ ∧
      (fun t => Phi0 T W α t) =ᵐ[volume.restrict (Set.Ioo 0 T)] Ψ ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        Ψ t = Ψ s + ∫ τ in s..t, G0 T W (fun s => V α s) α τ := by
  have hweak : HasWeakDerivTime T (Phi0 T W α) (G0 T W (fun s => V α s) α) :=
    energyIdentity_H1 (T := T) hT hWmem hWtime hVtime hdW hderiv
  exact exists_continuous_of_hasWeakDerivTime_L1 (T := T) hT
    (integrable_limEnergy (T := T) (α := α) hWtime)
    ((integrable_limEnergyDeriv (T := T) (α := α) hWtime hVtime).const_mul (-2))
    hweak

/-! ## 4. 笔记 Step 3 落到 §9 的层曲线上

`hcont` 型陈述（每层 `L²` 类连续）由两条更弱的信息推出：逐层**弱**连续
（与每个 `y ∈ L²(ℝⁿ)` 的内积连续）与逐层**范数**连续。配合 §2（`|α| ≤ m` 层的
连续代表元）与 §3（顶层的范数连续），剩下的缺口精确地只剩「顶层的弱连续性」，
即 `V^*` 层（见模块 docstring 第三节）。 -/
theorem hcont_of_weak_of_norm {T : ℝ}
    {W : MultiIndex n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hweak : ∀ γ (y : L2v),
      ContinuousOn (fun t => inner ℝ y (h1ZeroLpVol (W γ t))) (Set.Icc 0 T))
    (hnorm : ∀ γ, ContinuousOn (fun t => ‖h1ZeroLpVol (W γ t)‖) (Set.Icc 0 T)) :
    ∀ γ, ContinuousOn (fun t => h1ZeroLpVol (W γ t)) (Set.Icc 0 T) :=
  fun γ => continuousOn_of_forall_inner_of_norm (f := fun t => h1ZeroLpVol (W γ t))
    (hweak γ) (hnorm γ)

end ch05s09

end LeanProject.PDE
