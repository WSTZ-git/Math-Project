import MathNote.PDE.TimeCalculus.BetterSpaceMapHneg1Meas
import MathNote.PDE.TimeCalculus.HmSpaceClosed

/-!
# `betterSpaceMap` 装配层（续 4）：类层 `hVcompat` 的第 1 步（端点稠密）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`，Evans §5.9 定理 4）。

## 背景：`hVcompat` 的原陈述不可证（陈述层问题，已由 lead 批准改类层）

`BetterSpaceMapAssembly.betterSpaceMap_assembly` 的 `hVcompat` 原文要求

```text
∀ t ∈ Icc 0 T, ∃ g, MemHkOn (m+1) Ω g ∧ ∀ α, HasWeakDerivMulti g α.1 ((V α t : L2 Ω) : E → ℝ)
```

两条阻碍（都是**陈述与 `L²(Ω)` 类语义不匹配**，不是编码难度）：

* **(a)** `HasWeakDerivMulti u [] g` 按定义就是 `g = u`（`WeakDeriv/Sobolev.lean:45`，**不是 a.e.**），
  故 `α = []` 分量要求 `g` **逐字等于** `((V [] t : L2 Ω) : E → ℝ)`（`Lp.coeFn`），
  无法从「类相等」推出；
* **(b)** 迭代定义的第二层是**全空间** `HasWeakDeriv`（对 `volume`、对一切测试函数），
  而 `V α t` 的全部信息只在 `volume.restrict Ω` 上（`MemLp.coeFn_toLp` 只给
  `restrict Ω`-a.e. 相等），且 `Lp` 代表在 `Ω` 外完全任意；零延拓也不满足跨边界分部积分
  （差一个边界测度项）。

数学内容不变（每个 `t` 处诸 `V α t` 来自同一个 `H^{m+1}` 函数），类层表述为

```text
∀ t ∈ Icc 0 T, WithLp.toLp 2 (fun α => V α t) ∈ hmzSub Ω (m+1)
```

本文件交付四步论证的 **第 1 步：端点稠密性** —— 若 `P` 在 `(0,T)` 上 a.e. 成立，
则对**每个** `t ∈ [0,T]` 与每个 `ε > 0`，存在 `s ∈ (0,T)` 使 `P s` 且 `|s - t| < ε`。
（`t = 0`、`t = T` 时邻域只在单侧，故统一取截断区间
`J := Ioo (max 0 (t-ε)) (min T (t+ε))`：它非空、含于 `Ioo 0 T ∩ Ioo (t-ε) (t+ε)`。
注意 `P` 可以**不可测**，故全程只用外测度的单调性与 `Measure.restrict_apply`
（对开集 `J` 可用）。）

## 四步 API 核对（已 `#check`）

* `PiLp.continuous_toLp`：`Continuous (WithLp.toLp p)`（第 2 步 `x` 的连续性）；
* `tendsto_pi_nhds`：乘积空间的坐标式收敛（配 `V α` 的连续性）；
* `MemLp.toLp_congr`：`L²` 类相等的搬运（第 2 步的 `hmzImgFun` 对齐）；
* `hmzSub_mem_iff` + `hmz_isClosed_sub`：第 3 步（坏点 `t` 由闭性覆盖）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-- **第 1 步（端点稠密性，测度形式）**：设 `T > 0`、`{s | ¬ P s}` 在 `(0,T)` 上零测，
则对**每个** `t ∈ [0,T]` 与每个 `ε > 0`，存在 `s ∈ (0,T)` 使 `P s` 且 `|s - t| < ε`。

证明：取 `a := max 0 (t - ε)`、`b := min T (t + ε)`，则 `a < b`（四个线性不等式，
由 `0 < T`、`ε > 0`、`0 ≤ t ≤ T` 给出），于是 `J := Ioo a b` 是正测度开区间且
`J ⊆ Ioo 0 T ∩ Ioo (t-ε) (t+ε)`；若 `J` 内无 `P` 点，则 `J` 是零测集的子集，故
`volume J ≤ 0`，与 `volume J = ofReal (b - a) > 0` 矛盾。 -/
theorem exists_mem_of_null_of_mem_Icc {T : ℝ} (hT : 0 < T) {P : ℝ → Prop}
    (hP : (volume.restrict (Set.Ioo 0 T)) {s | ¬ P s} = 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {ε : ℝ} (hε : 0 < ε) :
    ∃ s, P s ∧ s ∈ Set.Ioo 0 T ∧ |s - t| < ε := by
  classical
  have ht0 : (0 : ℝ) ≤ t := ht.1
  have htT : t ≤ T := ht.2
  -- 截断区间 `J = Ioo a b` 非空
  have hab : max (0 : ℝ) (t - ε) < min T (t + ε) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hT, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  -- `J ⊆ Ioo 0 T`
  have hJsub : Set.Ioo (max (0 : ℝ) (t - ε)) (min T (t + ε)) ⊆ Set.Ioo 0 T :=
    fun _ hs => ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  -- `J` 内每个点都满足 `|s - t| < ε`
  have hJabs : ∀ s ∈ Set.Ioo (max (0 : ℝ) (t - ε)) (min T (t + ε)), |s - t| < ε := by
    intro s hs
    have h1 : t - ε < s := lt_of_le_of_lt (le_max_right _ _) hs.1
    have h2 : s < t + ε := lt_of_lt_of_le hs.2 (min_le_right _ _)
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  by_contra hcon
  -- `J` 内全是失败点
  have hsub : Set.Ioo (max (0 : ℝ) (t - ε)) (min T (t + ε)) ⊆ {s | ¬ P s} :=
    fun s hs hPs => hcon ⟨s, hPs, hJsub hs, hJabs s hs⟩
  -- 于是 `J` 在 `restrict (Ioo 0 T)` 下零测
  have hzero : (volume.restrict (Set.Ioo 0 T))
      (Set.Ioo (max (0 : ℝ) (t - ε)) (min T (t + ε))) = 0 :=
    le_antisymm ((measure_mono hsub).trans hP.le) bot_le
  -- 但 `volume J = (restrict (Ioo 0 T)) J > 0`（`J` 开，`restrict_apply` 可用）
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hJsub] at hzero
  have hpos : volume (Set.Ioo (max (0 : ℝ) (t - ε)) (min T (t + ε))) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
  exact hpos hzero

/-- **第 1 步（`∀ᵐ` 形式）**：`P` 在 `(0,T)` 上 a.e. 成立时的端点稠密性。 -/
theorem exists_mem_of_ae_of_mem_Icc {T : ℝ} (hT : 0 < T) {P : ℝ → Prop}
    (hP : ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)), P s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {ε : ℝ} (hε : 0 < ε) :
    ∃ s, P s ∧ s ∈ Set.Ioo 0 T ∧ |s - t| < ε :=
  exists_mem_of_null_of_mem_Icc hT (MeasureTheory.ae_iff.1 hP) ht hε

/-- **第 2–4 步（类层 `hVcompat`）**：若 `V α` 全部连续、且在 a.e. `t` 处诸 `V α t`
是同一个 `H^{m+1}_0` 函数的 `α` 阶弱导数，则对**每个** `t ∈ [0,T]`（包括零测集上的
坏点），诸 `V α t` 的 `L²(Ω)` 类仍然来自同一个 `H^{m+1}_0` 函数：

`WithLp.toLp 2 (fun α => V α t) ∈ hmzSub Ω (m+1)`。

证明四步：

1. 好时刻集 `P` 在 `(0,T)` 上 a.e. 成立（`hu` + `hVderiv`）；由
   `exists_mem_of_ae_of_mem_Icc` 取 `εₙ = 1/(n+1)`，用 `Classical.choose` 得好点列 `sₙ → t`；
2. 好点处 `x s = hmzImgFun Ω (m+1) (u s) _`（逐坐标用 `Lp.toLp_coeFn` +
   `MemLp.toLp_congr` + 弱导数的 a.e. 唯一性），故 `x s ∈ hmzSub`；
3. `x` 连续（`PiLp.continuous_toLp` 叠上坐标式连续性 `continuous_pi`），
   故 `x sₙ → x t`（`Continuous.tendsto` + `Tendsto.comp`）；
4. `hmzSub` 闭（`hmz_isClosed_sub`），故 `x t ∈ hmzSub`。**零测集上的 `t` 不需要 `u t`**。 -/
theorem mem_hmzSub_of_continuous_of_ae {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {V : ↥(listsUpTo (n := n) (m + 1)) → ℝ → L2 Ω}
    (hu : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemWkp0On 2 (m + 1) Ω (u t))
    (hVcont : ∀ α, Continuous (V α))
    (hVderiv : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, HasWeakDerivMulti (u t) α.1 g ∧
        g =ᵐ[volume.restrict Ω] ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    WithLp.toLp 2 (fun α : ↥(listsUpTo (n := n) (m + 1)) => V α t) ∈ hmzSub Ω (m + 1) := by
  classical
  set P : ℝ → Prop := fun s => MemWkp0On 2 (m + 1) Ω (u s) ∧
    ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, HasWeakDerivMulti (u s) α.1 g ∧
        g =ᵐ[volume.restrict Ω] ((V α s : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) with hPdef
  have hP : ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)), P s := by
    filter_upwards [hu, hVderiv] with s h1 h2
    exact ⟨h1, h2⟩
  set x : ℝ → HmHilb Ω (m + 1) := fun s => WithLp.toLp 2 (fun α => V α s) with hxdef
  have hxcont : Continuous x := by
    have hΦ : Continuous fun s : ℝ =>
        (fun α : ↥(listsUpTo (n := n) (m + 1)) => V α s) :=
      continuous_pi fun α => hVcont α
    rw [hxdef]
    exact (PiLp.continuous_toLp 2 (fun _ : ↥(listsUpTo (n := n) (m + 1)) => L2 Ω)).comp hΦ
  have hgood : ∀ s, P s → x s ∈ hmzSub Ω (m + 1) := by
    intro s hs
    have hxh : x s = hmzImgFun Ω (m + 1) (u s) hs.1 := by
      rw [hxdef, hmzImgFun]
      show WithLp.toLp 2 (fun α : ↥(listsUpTo (n := n) (m + 1)) => V α s)
        = WithLp.toLp 2 (fun α => hmzDerivLp Ω hs.1 α)
      congr 1
      funext α
      show V α s = hmzDerivLp Ω hs.1 α
      rw [hmzDerivLp]
      refine (Lp.toLp_coeFn (V α s) (Lp.memLp (V α s))).symm.trans ?_
      refine MemLp.toLp_congr (Lp.memLp (V α s))
        (Classical.choose_spec (hs.1.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).2 ?_
      obtain ⟨g, hg, hgae⟩ := hs.2 α
      refine hgae.symm.trans ?_
      exact ae_restrict_of_ae (HasWeakDerivMulti.ae_eq
        ((Classical.choose_spec (hs.1.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).1)
        hg).symm
    rw [hxh]
    exact hmzSub_mem_iff.mpr ⟨⟨u s, hs.1⟩, rfl⟩
  have hchoice : ∀ n : ℕ, ∃ s, P s ∧ s ∈ Set.Ioo 0 T ∧ |s - t| < 1 / ((n : ℝ) + 1) :=
    fun n => exists_mem_of_ae_of_mem_Icc hT hP ht (by positivity)
  choose s hs using hchoice
  have hbound : ∀ n : ℕ, |s n - t| < 1 / ((n : ℝ) + 1) := fun n => (hs n).2.2
  have hst : Tendsto s atTop (𝓝 t) := by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hmono : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast Nat.succ_le_succ hn
    linarith [hbound n]
  have hxt : Tendsto (fun n => x (s n)) atTop (𝓝 (x t)) :=
    (hxcont.tendsto t).comp hst
  exact (hmz_isClosed_sub Ω (m + 1)).mem_of_tendsto hxt
    (Eventually.of_forall fun n => hgood (s n) (hs n).1)

end otherSpaces

end LeanProject.PDE
