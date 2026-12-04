import MathNote.PDE.TimeCalculus.BetterSpaceMapAux
import MathNote.PDE.TimeCalculus.BetterSpaceMapNeg
import MathNote.PDE.TimeCalculus.BetterSpaceMapZeroTrace
import MathNote.PDE.WeakDeriv.SobolevInfty

/-!
# `betterSpaceMap` 的组装步：逐 `α` 连续代表元 ⟹ `C([0,T];H^{m+1})`

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`，Evans §5.9 定理 4）。

`betterSpaceMap`（`OtherSpaces.lean:4527`）要构造**同一个** `ut : ℝ → (E → ℝ)` 使得

* `∀ t ∈ [0,T]`，`ut t ∈ H^{m+1}(Ω)`；
* `t ↦ ut t` 在 `H^{m+1}` 半范数下连续；
* `u =ᵐ[volume.restrict (Ioo 0 T)] ut`；
* `max_{0≤t≤T} ‖ut t‖_{H^{m+1}} ≤ C(‖u‖_{L²H^{m+2}} + ‖u'‖_{L²H^m})`。

解析层的 Lions–Magenes 论证只逐多指标给出 `D^α u`（`|α| ≤ m+1`）在
`C([0,T];L²(Ω))` 中的连续代表元 `V α : ℝ → L²(Ω)`。本文负责**把逐 `α` 的信息
组装成单个 `ut`**，即 `OtherSpaces.lean:4503–4510` 记的第 4 项难点。组装需要的输入恰好是：

1. `hVcont`：每个 `V α` 在 `[0,T]` 上连续（Lions–Magenes 的输出）；
2. `hVderiv`：在 `(0,T)` 上 a.e. 的 `t`，`V α t` 是 `u t` 的 `α` 阶弱导数
   （弱导数与 `L²` 类的相容性；也是 Lions–Magenes 的输出）；
3. `hVcompat'`：**在每个** `t ∈ [0,T]` 处，`WithLp.toLp 2 (fun α => V α t)` 落在
   `hmzSub Ω (m+1)` 中，即诸 `V α t` 是**同一个** `H^{m+1}_0` 函数的各阶弱导数。
   这是「一致代表元选取」的**类层**形式：a.e. 的相容性来自 `hVderiv`，零测集时刻
   需要另行补（用 `V α` 的连续性与弱导数恒等式对试验函数取极限）。该假定的见证由
   `BetterSpaceMapCompat.mem_hmzSub_of_continuous_of_ae` 提供；
4. `hVbound`：逐 `α` 的极大值估计。

**结论**：`betterSpaceMap` 的结论成立，常数取 `card (listsUpTo (m+1)) * C`。

## 为什么 `ut` 与它的成员性证明必须**联合**定义

类层 `hVcompat'` 只给出「存在 `p : HmSubmodule Ω (m+1)`，其像等于 `(⟦V α t⟧)_α`」，
`p` 由 `Classical.choose` 取出。装配要在每个 `t ∈ [0,T]` 处使用
`hmzImgFun Ω (m+1) (ut t) (ut0 t)`，其**第二个参数的类型依赖第一个参数**。
若先定义 `ut`、再用 `ut t = (compat t ht).1` 这个**命题相等**去重写，Lean 必须沿
`Eq.rec` 搬运一个 `Prop` 证明；`Prop` 的证明不可互换，报
`motive is not type correct`。

因此本文把两者**同时**定义：`ut0 t` 在坏点分支的证明项由
`ut t = (compat t ht).1` 的**同一**等式给出，再用引理
`hmzImgFun_sub_irrel` / `hmzImgFun_congrFun`（两者都由 `hmzImgFun_irrel` 导出）
把「证明项不同」与「函数只命题相等」这两种差异一次性消掉，从而绕开 `Eq.rec`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

set_option maxHeartbeats 1000000

/-- **`hmzImgFun` 与函数的命题相等相容**。

`hmzImgFun Ω m u hu` 的第二个参数类型依赖 `u`，所以函数只**命题**相等时不能用 `rw`
（会报 `motive is not type correct`）。本办法对等式作 `cases`，把两个函数化为同一个，
再用 `hmzImgFun_irrel` 消去成员性证明的差异。 -/
theorem hmzImgFun_congrFun {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : u = v)
    (hu : MemWkp0On 2 m Ω u) (hv : MemWkp0On 2 m Ω v) :
    hmzImgFun Ω m u hu = hmzImgFun Ω m v hv := by
  cases h
  exact hmzImgFun_irrel hu hv

/-- **差函数的像与取哪个成员性证明无关**。

`MemWkp0On.sub'` 里的相消证明是 `norm_num` 现场生成的，与 `hmzImgFun_sub` 陈述中记录的
那个**只 defeq、不 syntactically 相同**（README 第 77 条同族）。本办法先把任意证明换成
`MemWkp0On.sub'` 给出的那个（`hmzImgFun_irrel`），再套 `hmzImgFun_sub`，
从而调用方可以拿**任何** `MemWkp0On 2 m Ω (u - v)` 的证明来用。 -/
theorem hmzImgFun_sub_irrel {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 m Ω u)
    (hv : MemWkp0On 2 m Ω v) (h : MemWkp0On 2 m Ω (u - v)) :
    hmzImgFun Ω m (u - v) h = hmzImgFun Ω m u hu - hmzImgFun Ω m v hv :=
  (hmzImgFun_irrel h (MemWkp0On.sub' (by norm_num) hu hv)).trans (hmzImgFun_sub hu hv)

/-- **`betterSpaceMap` 的组装步**。

设 `u` 的每个 `α` 阶弱导数（`|α| ≤ m+1`）都有一个 `L²(Ω)` 值的连续代表元
`V α`，它们 a.e. 是 `u` 的弱导数、且在每个 `t ∈ [0,T]` 处相容（同一 个
`H^{m+1}_0` 函数的各阶弱导数，类层形式 `hVcompat'`），并满足逐 `α` 的极大值估计。
则存在 `ut : ℝ → (E → ℝ)` 满足 `betterSpaceMap` 的全部结论。

证明要点：

* 定义 `ut t`：在「好」时刻（`t ∈ [0,T]`、`u t ∈ W^{m+1}_0`、诸 `V α t` 是它的
  弱导数）取 `u t`，其余 `t ∈ [0,T]` 取 `hVcompat'` 给出的相容函数（`[0,T]` 外取 `0`）。
  好时刻是 a.e. 的（`hu` 与 `hVderiv`），故 `u =ᵐ ut`；
* 成员性证明 `ut0 : ∀ t, MemWkp0On 2 (m+1) Ω (ut t)` 与 `ut` **联合**定义
  （理由见模块 docstring）；
* `ut t` 在 `HmHilb Ω (m+1)` 中的像 `hmzImgFun Ω (m+1) (ut t) (ut0 t)` 等于
  `toLp 2 (fun α => V α t)`：好点用 `hmzImgFun_ut_eq`，坏点用 `compat_spec`
  加 `hmzImgFun_congrFun`；
* `ut t - ut t₀` 的像是 `toLp (fun α => V α t - V α t₀)`（`hmzImgFun_sub_irrel`
  + `WithLp.toLp_sub`），于是类层的 `hmENorm_toReal_eq_sum_eLpNorm_of_ae` 给出
  `(hmENorm Ω (m+1) (ut t - ut t₀)).toReal = Σ_α ‖V α t - V α t₀‖`，
  再由每个 `V α` 的连续性与有限和得出半范数连续；
* 同一展开式把极大值估计化为逐项估计之和，常数乘上 `card (listsUpTo (m+1))`。 -/
theorem betterSpaceMap_assembly {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {m : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL2HmZeroTime Ω T (m + 2) u)
    (V : ↥(listsUpTo (n := n) (m + 1)) → ℝ → L2 Ω)
    (hVcont : ∀ α : ↥(listsUpTo (n := n) (m + 1)), Continuous (V α))
    (hVderiv : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ∀ α : ↥(listsUpTo (n := n) (m + 1)),
        ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, HasWeakDerivMulti (u t) α.1 g ∧
          g =ᵐ[volume.restrict Ω] ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ))
    (hVcompat' : ∀ t ∈ Set.Icc 0 T,
      WithLp.toLp 2 (fun α : ↥(listsUpTo (n := n) (m + 1)) => V α t) ∈ hmzSub Ω (m + 1))
    (hVbound : ∃ C : ℝ, 0 < C ∧ ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      ∀ t ∈ Set.Icc 0 T,
        ‖V α t‖ ≤
          C * ((eLpNorm (fun τ => (hmENorm Ω (m + 2) (u τ)).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal +
              (eLpNorm (fun τ => (hmENorm Ω m (v τ)).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal)) :
    ∃ ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      MemCTimeHm Ω T (m + 1) ut ∧
        u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut ∧
        ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T,
          (hmENorm Ω (m + 1) (ut t)).toReal ≤
            C * ((eLpNorm (fun τ => (hmENorm Ω (m + 2) (u τ)).toReal) 2
                  (volume.restrict (Set.Ioo 0 T))).toReal +
                (eLpNorm (fun τ => (hmENorm Ω m (v τ)).toReal) 2
                  (volume.restrict (Set.Ioo 0 T))).toReal) := by
  classical
  -- 记号：目标估计的右端括号与「好时刻」谓词
  set S : ℝ := (eLpNorm (fun τ => (hmENorm Ω (m + 2) (u τ)).toReal) 2
        (volume.restrict (Set.Ioo 0 T))).toReal +
      (eLpNorm (fun τ => (hmENorm Ω m (v τ)).toReal) 2
        (volume.restrict (Set.Ioo 0 T))).toReal with hS
  -- 「好时刻」用**零迹**成员性 `MemWkp0On 2 (m+1)`（`hut_mem` 只能给 `MemHkOn`，
  -- 而 `hmzImgFun` 必须吃 `MemWkp0On`，见 README 第 74 条）
  set Good : ℝ → Prop := fun t =>
    t ∈ Set.Icc 0 T ∧ MemWkp0On 2 (m + 1) Ω (u t) ∧
      ∀ α : ↥(listsUpTo (n := n) (m + 1)),
        ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, HasWeakDerivMulti (u t) α.1 g ∧
          g =ᵐ[volume.restrict Ω] ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
    with hGood
  -- 类层 witness：每个 `t` 处诸 `V α t` 来自同一个 `H^{m+1}_0` 函数
  let compat : ∀ t ∈ Set.Icc 0 T, HmSubmodule Ω (m + 1) :=
    fun t ht => Classical.choose (hmzSub_mem_iff.mp (hVcompat' t ht))
  have compat_spec : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
      hmzImgFun Ω (m + 1) (compat t ht).1 (compat t ht).2
        = WithLp.toLp 2 (fun α : ↥(listsUpTo (n := n) (m + 1)) => V α t) :=
    fun t ht => Classical.choose_spec (hmzSub_mem_iff.mp (hVcompat' t ht))
  -- 组装的 `ut`
  let ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t =>
    if hg : Good t then u t
    else if ht : t ∈ Set.Icc 0 T then (compat t ht).1 else 0
  -- 好时刻：`ut t = u t`
  have hut_good : ∀ t, Good t → ut t = u t := by
    intro t h
    show (if hg : Good t then u t
      else if ht : t ∈ Set.Icc 0 T then (compat t ht).1 else 0) = u t
    rw [dif_pos h]
  -- 坏时刻（但 `t ∈ [0,T]`）：取 `hVcompat'` 给出的相容函数
  have hut_bad : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T), ¬ Good t →
      ut t = (compat t ht).1 := by
    intro t ht h
    show (if hg : Good t then u t
      else if ht' : t ∈ Set.Icc 0 T then (compat t ht').1 else 0) = (compat t ht).1
    rw [dif_neg h, dif_pos ht]
  -- `[0,T]` 外：`ut t = 0`
  have hut_out : ∀ (t : ℝ), ¬ Good t → t ∉ Set.Icc 0 T → ut t = 0 := by
    intro t h hout
    show (if hg : Good t then u t
      else if ht' : t ∈ Set.Icc 0 T then (compat t ht').1 else 0) = 0
    rw [dif_neg h, dif_neg hout]
  -- `ut` 的逐点成员性，与 `ut` **联合**定义（见模块 docstring）
  let ut0 : ∀ t, MemWkp0On 2 (m + 1) Ω (ut t) := fun t => by
    by_cases hg : Good t
    · -- 好点：`ut t = u t`，把 `MemWkp0On 2 (m+2)` 降阶
      rw [hut_good t hg]
      exact hg.2.1
    · by_cases ht : t ∈ Set.Icc 0 T
      · -- 坏点：直接取 `compat t ht` 的成员性证明
        rw [hut_bad t ht hg]
        exact (compat t ht).2
      · -- `[0,T]` 外：零函数属于 `W^{m+1,2}_0`
        rw [hut_out t hg ht]
        exact memWkp0On_of_testFunction
          ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport_zero]⟩
  -- 好时刻是 a.e. 的
  have hae_good : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), Good t := by
    filter_upwards [hu.1, hVderiv, ae_restrict_mem (measurableSet_Ioo)] with t hmem hder ht
    exact ⟨Set.Ioo_subset_Icc_self ht,
      MemWkp0On.mono (show m + 1 ≤ m + 2 by omega) hmem, hder⟩
  -- a.e. 等式
  have hae_eq : u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut := by
    filter_upwards [hae_good] with t ht
    exact (hut_good t ht).symm
  -- 每个 `t` 处 `ut t ∈ H^{m+1}`（`MemWkp0On ⟹ MemWkpOn = MemHkOn`，正方向）
  have hut_mem : ∀ t, MemHkOn (m + 1) Ω (ut t) := fun t => (ut0 t).toMemWkpOn
  -- 关键：`ut t` 在 `HmHilb` 中的像就是 `toLp (fun α => V α t)`
  have hut_img : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
      hmzImgFun Ω (m + 1) (ut t) (ut0 t) = WithLp.toLp 2 (fun α => V α t) := by
    intro t ht
    by_cases hg : Good t
    · -- 好点：`hmzImgFun_ut_eq`（参数化砖）
      exact hmzImgFun_ut_eq_of_ae (ut := ut) (t := t) (ut0 t)
        (fun α => by rw [hut_good t hg]; exact hg.2.2 α)
        (fun α => Lp.memLp (V α t))
    · -- 坏点：`ut t` 与 `(compat t ht).1` 命题相等，用 `hmzImgFun_congrFun` 搬运
      exact (hmzImgFun_congrFun (hut_bad t ht hg) (ut0 t) (compat t ht).2).trans
        (compat_spec t ht)
  -- 像的坐标形式
  have hut_img_apply : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T)
      (α : ↥(listsUpTo (n := n) (m + 1))),
      hmzImgFun Ω (m + 1) (ut t) (ut0 t) α = V α t := by
    intro t ht α
    exact congrArg (fun x : HmHilb Ω (m + 1) => x α) (hut_img t ht)
  -- 有限和 `Σ_α ‖V α t - V α t₀‖` 对 `t` 连续
  have hsum_cont : ∀ t₀ : ℝ, ∀ s : Finset ↥(listsUpTo (n := n) (m + 1)),
      Continuous (fun t : ℝ => ∑ α ∈ s, ‖V α t - V α t₀‖) := by
    intro t₀ s
    induction s using Finset.induction with
    | empty => exact continuous_const
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((hVcont a).sub continuous_const).norm.add ih
  -- 关键等式：`ut t - ut t₀` 的 `H^{m+1}` 半范数展开成逐项 `L²` 范数之和
  have hstep : ∀ t ∈ Set.Icc 0 T, ∀ t₀ ∈ Set.Icc 0 T,
      (hmENorm Ω (m + 1) (fun x => ut t x - ut t₀ x)).toReal
        = ∑ α : ↥(listsUpTo (n := n) (m + 1)), ‖V α t - V α t₀‖ := by
    intro t ht t₀ ht₀
    -- 差函数的成员性（零迹、一般阶）
    have hsub : MemWkp0On 2 (m + 1) Ω (ut t - ut t₀) :=
      MemWkp0On.sub' (by norm_num) (ut0 t) (ut0 t₀)
    have hw : MemHkOn (m + 1) Ω (fun x => ut t x - ut t₀ x) := hsub.toMemWkpOn
    -- 差函数的像 = 两个像之差
    have hsub_img : hmzImgFun Ω (m + 1) (ut t - ut t₀) hsub
        = WithLp.toLp 2 (fun α : ↥(listsUpTo (n := n) (m + 1)) => V α t - V α t₀) := by
      refine (hmzImgFun_sub_irrel (ut0 t) (ut0 t₀) hsub).trans ?_
      rw [hut_img t ht, hut_img t₀ ht₀]
      exact (WithLp.toLp_sub 2
        (fun α : ↥(listsUpTo (n := n) (m + 1)) => V α t)
        (fun α : ↥(listsUpTo (n := n) (m + 1)) => V α t₀)).symm
    -- 类层展开所需的 a.e. 相等（从像坐标落到函数层，`Lp.toLp_coeFn` 这一步最容易漏）
    have hae : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
        ((V α t - V α t₀ : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
          Classical.choose (hw.toMemWkpOn α.1 (mem_listsUpTo.mp α.2)) := by
      intro α
      have hx : hmzImgFun Ω (m + 1) (ut t - ut t₀) hsub α
          = MemLp.toLp ((V α t - V α t₀ : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
              (Lp.memLp (V α t - V α t₀)) := by
        have hcoord := congrArg (fun y : HmHilb Ω (m + 1) => y α) hsub_img
        rw [hcoord]
        exact (Lp.toLp_coeFn (V α t - V α t₀) (Lp.memLp (V α t - V α t₀))).symm
      exact ae_eq_choose_of_hmzImgFun_eq hsub hsub (Lp.memLp (V α t - V α t₀)) hx
    rw [hmENorm_toReal_eq_sum_eLpNorm_of_ae (w := fun x => ut t x - ut t₀ x) hw
      (fun α : ↥(listsUpTo (n := n) (m + 1)) =>
        ((V α t - V α t₀ : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ))
      (fun α => Lp.memLp (V α t - V α t₀)) hae]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    exact (Lp.norm_def (V α t - V α t₀)).symm
  refine ⟨ut, ?_, hae_eq, ?_⟩
  · -- `MemCTimeHm Ω T (m+1) ut`：成员性 + 半范数连续性
    refine ⟨fun t _ => hut_mem t, ?_⟩
    intro t₀ ht₀ ε hε
    -- `W`：有限和，连续且在 `t₀` 处为零
    let W : ℝ → ℝ := fun t =>
      ∑ α : ↥(listsUpTo (n := n) (m + 1)), ‖V α t - V α t₀‖
    have hWcont : ContinuousAt W t₀ := (hsum_cont t₀ Finset.univ).continuousAt
    have hW0 : W t₀ = 0 := by
      show (∑ α : ↥(listsUpTo (n := n) (m + 1)), ‖V α t₀ - V α t₀‖) = 0
      apply Finset.sum_eq_zero
      intro α _
      simp
    have hWnonneg : ∀ t, 0 ≤ W t := fun t =>
      Finset.sum_nonneg (fun α _ => norm_nonneg _)
    -- 由 `W` 在 `t₀` 处连续取 `δ`
    have hb : Metric.ball (W t₀) ε ∈ 𝓝 (W t₀) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)
    have hpre : W ⁻¹' Metric.ball (W t₀) ε ∈ 𝓝 t₀ := hWcont hb
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp hpre
    refine ⟨δ, hδpos, fun t ht htd => ?_⟩
    have htball : t ∈ Metric.ball t₀ δ := by simpa [Real.dist_eq] using htd
    have hWball : W t ∈ Metric.ball (W t₀) ε := hδsub htball
    have h1 : dist (W t) (W t₀) < ε := hWball
    rw [hW0, Real.dist_eq, sub_zero] at h1
    have h2 : |W t| < ε := h1
    have h3 : W t < ε := by
      simpa [abs_of_nonneg (hWnonneg t)] using h2
    rw [hstep t ht t₀ ht₀]
    exact h3
  · -- 极大值估计
    obtain ⟨C, hCpos, hC⟩ := hVbound
    refine ⟨((listsUpTo (n := n) (m + 1)).card : ℝ) * C, ?_, ?_⟩
    · have h0 : 0 < (listsUpTo (n := n) (m + 1)).card :=
        Finset.card_pos.mpr ⟨[], mem_listsUpTo.mpr (Nat.zero_le (m + 1))⟩
      have hN : (0 : ℝ) < ((listsUpTo (n := n) (m + 1)).card : ℝ) := by exact_mod_cast h0
      exact mul_pos hN hCpos
    · intro t ht
      have hC' : ∀ α : ↥(listsUpTo (n := n) (m + 1)), ‖V α t‖ ≤ C * S :=
        fun α => hC α t ht
      have hw : MemHkOn (m + 1) Ω (ut t) := hut_mem t
      have hae : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
          ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
            Classical.choose (hw.toMemWkpOn α.1 (mem_listsUpTo.mp α.2)) := by
        intro α
        have hx : hmzImgFun Ω (m + 1) (ut t) (ut0 t) α
            = MemLp.toLp ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
                (Lp.memLp (V α t)) := by
          rw [hut_img_apply t ht α]
          exact (Lp.toLp_coeFn (V α t) (Lp.memLp (V α t))).symm
        exact ae_eq_choose_of_hmzImgFun_eq (ut0 t) (ut0 t) (Lp.memLp (V α t)) hx
      rw [hmENorm_toReal_eq_sum_eLpNorm_of_ae (w := ut t) hw
        (fun α : ↥(listsUpTo (n := n) (m + 1)) =>
          ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ))
        (fun α => Lp.memLp (V α t)) hae]
      calc (∑ α : ↥(listsUpTo (n := n) (m + 1)),
            (eLpNorm ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) 2
              (volume.restrict Ω)).toReal)
          = ∑ α : ↥(listsUpTo (n := n) (m + 1)), ‖V α t‖ := by
            refine Finset.sum_congr rfl (fun α _ => ?_)
            exact (Lp.norm_def (V α t)).symm
        _ ≤ ∑ _α : ↥(listsUpTo (n := n) (m + 1)), C * S :=
            Finset.sum_le_sum (fun α _ => hC' α)
        _ = ((listsUpTo (n := n) (m + 1)).card : ℝ) * C * S := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
            ring

end otherSpaces

end LeanProject.PDE
