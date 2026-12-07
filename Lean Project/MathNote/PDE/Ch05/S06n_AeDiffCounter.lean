import MathNote.PDE.Ch05.S02f_DensePole
import MathNote.PDE.Ch05.S06k_AeDiff

/-!
# §5.6 反例：`W^{1,2}` 函数**不必**有 a.e. 可微的等价形（`n ≥ 3`；`n = 2` 见 `S06q_AeDiff2d.lean`）

本文件不新增笔记环境；它形式化的是 `TimeCalculus/OtherSpaces.lean` 中 `weakDerivRep`
docstring 里那条**否定性断言**（「`W^{1,2}` 函数有 a.e. 可微的等价形且经典微分 a.e. 等于
弱导数」对 `n ≥ 2` 不成立）的**反例**。该断言在笔记正文里没有对应的 `\begin{theorem}`
环境，故此处按用户要求单独给出 Lean 声明，并写清它与笔记断言的关系。

## 1. 被推翻的断言

`TimeCalculus/OtherSpaces.lean:336` 原文：

> 对 `n ≥ 2`，「`W^{1,2}` 函数有 a.e. 可微的等价形且经典微分 a.e. 等于弱导数」**不成立**。

本文件证明它的一个**强形式**：

> 设 `n ≥ 3`。则存在 `u : ℝⁿ → ℝ`，`u ∈ W^{1,2}(B⁰(0,1))`，使得**任何**与 `u` a.e. 相等的
> `u'` 都**不是** a.e. 可微的。

注意结论不是「某个代表元不可微」，而是「**不存在** a.e. 可微的代表元」——这正是断言
「有 a.e. 可微的等价形」的否定。

`n = 2` 的同类强形式由 `Ch05/S06q_AeDiff2d.lean` 的
`exists_memWkp_not_ae_differentiable_two` 证明（临界 `log log` 核），两者合起来覆盖
断言的全部 `n ≥ 2`。

## 2. 反例的构造（为什么用稠密极点而不是胖 Cantor 集）

用 `example:ch05-稠密点奇异`（`Ch05/S02f_DensePole.lean`）的思想：取 `U = B⁰(0,1) ⊆ ℝⁿ` 中
的可数稠密序列 `r_k`，令

  `u(x) = ∑_{k} 2^{-k} ‖x - r_k‖^{-α}`（`α > 0`，`(α+1)⋅2 < n`）。

则：
* 级数在 `L²(U)` 中绝对收敛，且逐项求导后的级数在 `L²(U;ℝⁿ)` 中也绝对收敛，故
  `u ∈ W^{1,2}(U)`（`example_ch05_densePoleSeries`，其证明在 `Ch05DensePoleSeries.lean`）；
* `u` 在 `U` 的**每个非空开子集上无界**（同一环境），因为 `r_k` 稠密而 `‖x-r_k‖^{-α} → ∞`。

于是 `u` 的**任何**代表元 `u'` 都在 `U` 的每个非空开子集上（a.e.）无界，从而处处不连续：
若 `u'` 在某点 `x₀` 连续，则 `u'` 在某个球 `B(x₀,ρ)` 上有界；而 `u` 在该球上 a.e. 大于任意
给定常数（第一小节的几乎处处下界 `ae_poleTerm_le_poleU`），`u' = u` a.e. 于 `U`，矛盾。
不连续必不可微。

`α` 与 `p = 2` 的可行性条件是 `(α+1)⋅2 < n`，即 `n > 2`。故本文件的幂核构造覆盖一切
`n ≥ 3`。`n = 2`（即 `p = n` 的临界情形）不能取幂函数核 `‖x-r_k‖^{-α}`
（`(α+1)⋅2 < 2` 无正解），需要用临界核 `log log(1/‖x-r_k‖)`；这一支由
`Ch05/S06q_AeDiff2d.lean` 覆盖（见第 5 节）。

## 3. 与胖 Cantor 集构造的关系

`OtherSpaces.lean` docstring 原先记的是「胖 Cantor 集 `C` + `u = dist(·,C)^α`」的论证。
按该论证的字面写法有两处不能成立（这是数学层的事实，不是 Lean 编码问题）：

1. **`∫_B dist^{2α-2} < ∞` 不成立**。`|C| > 0` 时 `dist(·,C)` 在 `C` 上为 `0`，而 `α < 1`
   时指数 `2α-2 < 0`，故被积函数在 `C` 上取 `+∞`，积分发散；因此
   `∇u = α·dist^{α-1}∇dist` **不是** `L²` 函数，不能直接作为弱梯度。要得到 `u` 的弱梯度
   必须在 `C` 上另取取值（例如 `0`），而 `u` 是否弱可微需另证（一维时可由「每个间隙上
   绝对连续 + 间隙变差和有限」验证，此时 `u ∈ W^{1,2}` 确实可以成立），这与 `C` 是否正测度
   无关，故原论证的这一步不能按字面通过。
2. **「`u` 在 `C` 上处处不可微」不成立**。`x ∈ C` 处要出现 `dist(y_k,C) ≍ |y_k - x|`，
   需要 `C` 在 `x` 处「孔隙率与距离同阶」（一致孔隙）。而正测度集在 a.e. 点处是**密度点**：
   密度点处补集的测度是 `o(rⁿ)`，装不下半径 `≍ r` 的孔洞，故这类点构成**零测集**，
   只能给出零测的不可微集，推不出「正测度集上处处不可微」。典型胖 Cantor 集的间隙
   `g_k` 远小于同尺度的保留区间长度（`l_k ≍ 2^{-k}`，而 `∑_k 2^k g_k < ∞` 迫使
   `g_k ≪ 2^{-k}`），故其上没有点满足该孔隙条件。

因此本文件采用**稠密极点**构造：它把「无界」直接做成 a.e. 性质（每个球上 `u` 都 a.e. 任意大），
不需要 Cantor 集、不需要 `dist` 的梯度、也不需要孔隙率估计。

## 4. 环境清单（本文件新增的声明）

| 内容 | Lean 声明 |
|---|---|
| `poleU` 的几乎处处逐项下界 | `ae_poleTerm_le_poleU` |
| 负指数幂函数在 `(0,∞)` 上严格递减 | `rpow_lt_rpow_of_neg_exp` |
| **主反例**：`n ≥ 3` 时存在无 a.e. 可微代表元的 `W^{1,2}` 函数 | `exists_memWkp_not_ae_differentiable` |

## 5. `n = 2` 临界情形：由 `S06q_AeDiff2d.lean` 覆盖

* **`n = 2`（临界情形 `p = n`）** 由 `Ch05/S06q_AeDiff2d.lean` 的
  `exists_memWkp_not_ae_differentiable_two` 证明：
  `∃ u, MemWkp (ofReal 2) 1 (B⁰(0,1)) u ∧ ¬∃ u', u' =ᵐ u ∧ ∀ᵐ x, DifferentiableAtReal u' x`
  （与本文件 `n ≥ 3` 的声明同形）。
  该文件用临界核 `log log(1 + 1/‖x‖)`：它在 `B⁰(0,1)` 上的 `W^{1,2}` 归属不是重做的，
  而是直接取 `AdditionalTopics/Exercises.lean` 习题 10 的
  `exercise10_loglog_memWkp [NeZero n] (hn : 1 < n)`，其陈述为
  `MemWkpOn (ofReal n) 1 (B⁰(0,1)) (x ↦ log log(1 + 1/‖x‖))`；取 `n = 2` 的值（弱梯度 `exercise10_g`；磨光核 `K_ε = log log(1+(‖x‖²+ε²)^{-1/2})`，
  二进壳分解处理 `∫_0 dr/(r log²(1/r)) < ∞`）。`S06q` 只补平移一致的 `L²` 界、级数
  Cauchy 估计、a.e. 下界与最后的反证。
* 因此「`W^{1,2}` 函数不必有 a.e. 可微的等价形」对**一切 `n ≥ 2`** 均已形式化：
  `n ≥ 3` 见本文件 `exists_memWkp_not_ae_differentiable`，`n = 2` 见
  `exists_memWkp_not_ae_differentiable_two`。
-/

open MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

set_option linter.style.haveILetI false

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、`poleU` 的几乎处处逐项下界 -/

/-- **`poleU` 的几乎处处逐项下界**：对 a.e. `x ∈ U` 与一切 `m`，
`2^{-m}‖x - r_m‖^{-α} ≤ poleU U r α x`。

`poleSup` 是部分和的上确界，`poleU` 在零测集 `poleNullSet` 外等于 `(poleSup).toReal`
（`poleU_of_notMem`），而 `poleSup` 逐点控制每个单项（`ofReal_poleTerm_le_poleSup`）。
这里的 `a.e.` 来自 `ae_notMem_poleNullSet`（`poleNullSet` 零测）与 `ae_lt_top_poleSup`。 -/
theorem ae_poleTerm_le_poleU [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUmeas : MeasurableSet U) {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞}
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (hα : 0 < α) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hαp : α * p.toReal < (n : ℝ)) :
    ∀ᵐ x ∂(volume.restrict U), ∀ m : ℕ, poleTerm r α m x ≤ poleU U r α x := by
  filter_upwards [ae_notMem_poleNullSet hUmeas hU hr hα hp hp_top hαp,
    ae_lt_top_poleSup hUmeas hU hr hα hp hp_top hαp] with x hxN hxS
  intro m
  have h1 : ENNReal.ofReal (poleTerm r α m x) ≤ poleSup r α x :=
    ofReal_poleTerm_le_poleSup r α m x
  rw [poleU_of_notMem hxN]
  calc poleTerm r α m x = (ENNReal.ofReal (poleTerm r α m x)).toReal :=
        (ENNReal.toReal_ofReal (poleTerm_nonneg r α m x)).symm
    _ ≤ (poleSup r α x).toReal := ENNReal.toReal_mono hxS.ne h1

/-! ## 二、负指数幂函数的严格单调性 -/

/-- 对 `β < 0`，`t ↦ t ^ β` 在 `(0,∞)` 上**严格递减**：
`0 < s < t` 时 `t ^ β < s ^ β`。

证明：`t^β = (t^{-β})⁻¹`（`Real.rpow_neg`），而 `-β > 0` 时 `s^{-β} < t^{-β}`
（`Real.rpow_lt_rpow`），取倒数反转不等号（`inv_lt_inv₀`）。 -/
theorem rpow_lt_rpow_of_neg_exp {s t β : ℝ} (hs : 0 < s) (hst : s < t) (hβ : β < 0) :
    t ^ β < s ^ β := by
  have ht : 0 < t := hs.trans hst
  have hneg : 0 < -β := by linarith
  have h1 : s ^ (-β) < t ^ (-β) := Real.rpow_lt_rpow hs.le hst hneg
  have h2 : 0 < s ^ (-β) := Real.rpow_pos_of_pos hs _
  have h3 : 0 < t ^ (-β) := Real.rpow_pos_of_pos ht _
  have h4 : (t ^ (-β))⁻¹ < (s ^ (-β))⁻¹ := (inv_lt_inv₀ h3 h2).2 h1
  have h5 : (s ^ (-β))⁻¹ = s ^ β := by rw [Real.rpow_neg hs.le β, inv_inv]
  have h6 : (t ^ (-β))⁻¹ = t ^ β := by rw [Real.rpow_neg ht.le β, inv_inv]
  rwa [h5, h6] at h4

/-! ## 三、主反例 -/

/-- **反例（`n ≥ 3`）**：存在 `u ∈ W^{1,2}(B⁰(0,1))`，使**不存在**与 `u` a.e. 相等且
a.e. 可微的 `u'`。

**构造**：取 `U = B⁰(0,1) ⊆ ℝⁿ` 中的可数稠密序列 `r_k`（由 `U` 作为第二可数空间的子类型
可分离性给出），`α = (n-2)/4`，`u` 是 `∑_k 2^{-k}‖x - r_k‖^{-α}` 的代表元
（`example_ch05_densePoleSeries`）。

**条件核对**（`n ≥ 3` 时）：
* `α > 0` ⟺ `n > 2` ✓；
* `(α+1)·2 < n` ⟺ `(n+2)/2 < n` ⟺ `n > 2` ✓（这正是 `example:ch05-稠密点奇异`
  的 `(α+1)p < n`，取 `p = 2`）。

**证明的四步**：
* `step1`：`u` 在 `U` 的每个球上「a.e. 任意大」（由 `ae_poleTerm_le_poleU`：单项
  `2^{-k}‖x-r_k‖^{-α}` 在 `r_k` 附近的球上一致地大，而 `r_k` 稠密）；
* `step2`：设 `u' =ᵐ u` 于 `U` 且 `u'` 在 `x₀ ∈ U` 处连续；则 `u'` 在某个球上有界，
  于是 `u` 在该球上 a.e. 有界；
* `step3`：但 `step1` 给出 `u` 在该球的某个子球上 a.e. 大于该界，矛盾；
* `step4`：故 `u'` 在 `U` 中处处不连续；而可微点必是连续点，故 `u'` 处处不可微。
  特别地不存在 a.e. 可微的代表元。 -/
theorem exists_memWkp_not_ae_differentiable [NeZero n] (hn : 3 ≤ n) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      MemWkp (ENNReal.ofReal 2) 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) u ∧
        ¬ ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
          u' =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)] u ∧
            ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)),
              DifferentiableAtReal u' x := by
  classical
  -- ── Step 0：记号与参数
  set U : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 with hUdef
  set α : ℝ := ((n : ℝ) - 2) / 4 with hαdef
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hαpos : 0 < α := by rw [hαdef]; linarith
  have hα2 : (α + 1) * 2 < (n : ℝ) := by rw [hαdef]; linarith
  have hαp : α * (2 : ℝ) < (n : ℝ) := by nlinarith
  -- ── Step 1：`U` 中的可数稠密序列 `r`
  haveI : Nonempty ↥U := ⟨⟨0, by rw [hUdef]; exact mem_ball_self one_pos⟩⟩
  let s : ℕ → ↥U := TopologicalSpace.denseSeq ↥U
  have hsdense : DenseRange s := TopologicalSpace.denseRange_denseSeq ↥U
  let r : ℕ → EuclideanSpace ℝ (Fin n) := fun k => (s k : EuclideanSpace ℝ (Fin n))
  have hr : ∀ k, r k ∈ U := fun k => (s k).2
  have hdense : ∀ x ∈ U, x ∈ closure (Set.range r) := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx' : (⟨x, hx⟩ : ↥U) ∈ closure (Set.range s) := hsdense ⟨x, hx⟩
    rw [Metric.mem_closure_iff] at hx'
    obtain ⟨y, ⟨k, rfl⟩, hxy⟩ := hx' ε hε
    exact ⟨r k, ⟨k, rfl⟩, by simpa [r, Subtype.dist_eq] using hxy⟩
  -- ── Step 2：应用 `example:ch05-稠密点奇异`
  obtain ⟨u, hconv, hwkp, _hunbdd⟩ :=
    example_ch05_densePoleSeries (n := n) (r := r) (α := α) (p := 2)
      hdense hr hαpos (by norm_num) hα2
  refine ⟨u, hwkp, ?_⟩
  -- ── Step 3：设存在 a.e. 可微的等价形 `u'`，导出矛盾
  rintro ⟨u', hu'ae, hu'diff⟩
  have hUmeas : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hUsub : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := subset_rfl
  -- 几乎处处逐项下界（对 poleU）
  have hlowP : ∀ᵐ x ∂(volume.restrict U), ∀ m : ℕ, poleTerm r α m x ≤ poleU U r α x :=
    ae_poleTerm_le_poleU (p := ENNReal.ofReal 2) hUmeas hUsub hr hαpos (by norm_num)
      ENNReal.ofReal_ne_top (by
      rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
      exact hαp)
  -- u 与 poleU 是同一个级数的 a.e. 极限，故 a.e. 相等
  have huP : u =ᵐ[volume.restrict U] poleU U r α := by
    have h2 : ∀ᵐ x ∂(volume.restrict U),
        Tendsto (fun m => polePartial r α m x) atTop (𝓝 (poleU U r α x)) :=
      tendsto_polePartial_ae (p := ENNReal.ofReal 2) hUmeas hUsub hr hαpos (by norm_num)
        ENNReal.ofReal_ne_top (by
        rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
        exact hαp)
    filter_upwards [hconv, h2] with x h1 h2
    exact tendsto_nhds_unique h1 h2
  -- 把下界搬到 u 上
  have hlow : ∀ᵐ x ∂(volume.restrict U), ∀ m : ℕ, poleTerm r α m x ≤ u x := by
    filter_upwards [hlowP, huP] with x h1 h2
    rw [h2]
    exact h1
  -- ── Step 3a：存在 `u'` 的连续点 `x₀ ∈ U`（可微 ⟹ 连续）
  have hUpos : 0 < volume U :=
    Metric.isOpen_ball.measure_pos volume ⟨0, mem_ball_self one_pos⟩
  have hex : ∃ x ∈ U, DifferentiableAtReal u' x := by
    by_contra hcon
    push Not at hcon
    have hzero : volume.restrict U {x : EuclideanSpace ℝ (Fin n) | ¬ DifferentiableAtReal u' x}
        = 0 := MeasureTheory.ae_iff.mp hu'diff
    have hsub : U ⊆ {x : EuclideanSpace ℝ (Fin n) | ¬ DifferentiableAtReal u' x} :=
      fun x hx => hcon x hx
    have hle : volume.restrict U U
        ≤ volume.restrict U {x : EuclideanSpace ℝ (Fin n) | ¬ DifferentiableAtReal u' x} :=
      MeasureTheory.measure_mono hsub
    rw [hzero, Measure.restrict_apply hUmeas, Set.inter_self] at hle
    exact absurd hle (not_le.mpr hUpos)
  obtain ⟨x₀, hx₀U, hx₀diff⟩ := hex
  have hx₀cont : ContinuousAt u' x₀ := hx₀diff.continuousAt
  -- ── Step 3b：`u'` 在某个球 `B(x₀,ρ)` 上连续且 `B(x₀,ρ) ⊆ U`
  obtain ⟨ρ, hρpos, hρU⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x₀ hx₀U
  -- 连续性给出 `B(x₀,σ)` 上的一致界
  obtain ⟨σ, hσpos, hσbd⟩ := Metric.continuousAt_iff.mp hx₀cont 1 one_pos
  -- ── Step 3c：`u ≤ M := |u' x₀| + 1` a.e. 于 `B(x₀, min ρ σ)`
  set M : ℝ := |u' x₀| + 1 with hMdef
  have hMpos : 0 < M := by rw [hMdef]; positivity
  have hτpos : 0 < min ρ σ := lt_min hρpos hσpos
  have hτU : Metric.ball x₀ (min ρ σ) ⊆ U :=
    (Metric.ball_subset_ball (min_le_left ρ σ)).trans hρU
  have hbdd : ∀ y ∈ Metric.ball x₀ (min ρ σ), |u' y| ≤ M := by
    intro y hy
    have hdist : (dist y x₀ : ℝ) < min ρ σ := hy
    have h1 : dist (u' y) (u' x₀) < 1 := hσbd (lt_of_lt_of_le hdist (min_le_right ρ σ))
    have h2 : |u' y| ≤ |u' y - u' x₀| + |u' x₀| := by
      calc |u' y| = |(u' y - u' x₀) + u' x₀| := by rw [sub_add_cancel]
        _ ≤ |u' y - u' x₀| + |u' x₀| := abs_add_le _ _
    rw [Real.dist_eq] at h1
    rw [hMdef]
    linarith
  have hle_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (min ρ σ))), u x ≤ M := by
    have haeU : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ U → u' x = u x := by
      rw [← MeasureTheory.ae_restrict_iff' hUmeas]
      exact hu'ae
    rw [MeasureTheory.ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [haeU] with x hxU hxball
    rw [← hxU (hτU hxball)]
    exact le_trans (le_abs_self (u' x)) (hbdd x hxball)
  -- ── Step 4：矛盾——某个子球上 `u > M` a.e.
  -- 取 `k` 使 `r k` 落在 `B(x₀, min ρ σ / 2)` 内
  have hx₀cl : x₀ ∈ closure (Set.range r) := hdense x₀ hx₀U
  rw [Metric.mem_closure_iff] at hx₀cl
  obtain ⟨y₀, ⟨k, rfl⟩, hdist_k⟩ := hx₀cl ((min ρ σ) / 2) (by linarith)
  -- 子球半径 `σ'`：`(1/2)^k · A > M` 且 `B(r k, σ') ⊆ B(x₀, min ρ σ)`
  set A : ℝ := M * (2 : ℝ) ^ k + 1 with hAdef
  have hA1 : 1 ≤ A := by rw [hAdef]; nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) k]
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  set σ' : ℝ := min ((min ρ σ) / 2) (A ^ (-1 / α)) with hσ'def
  have hσ'pos : 0 < σ' := by
    rw [hσ'def]
    exact lt_min (by linarith) (Real.rpow_pos_of_pos hApos _)
  have hσ'le : σ' ≤ (min ρ σ) / 2 := min_le_left _ _
  have hσ'A : σ' ≤ A ^ (-1 / α) := min_le_right _ _
  -- `2^{-k} · A = M + 2^{-k} > M`
  have hpow : ((1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hMA : ((1 / 2 : ℝ) ^ k) * A = M + (1 / 2 : ℝ) ^ k := by
    rw [hAdef]
    calc ((1 / 2 : ℝ) ^ k) * (M * (2 : ℝ) ^ k + 1)
        = M * (((1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ k) + (1 / 2 : ℝ) ^ k := by ring
      _ = M + (1 / 2 : ℝ) ^ k := by rw [hpow, mul_one]
  have hMA' : M < ((1 / 2 : ℝ) ^ k) * A := by
    rw [hMA]
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    linarith
  -- `B(r k, σ') ⊆ B(x₀, min ρ σ)`
  have hsub_ball : Metric.ball (r k) σ' ⊆ Metric.ball x₀ (min ρ σ) := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    have h1 : dist z (r k) < (min ρ σ) / 2 := lt_of_lt_of_le hz hσ'le
    calc dist z x₀ ≤ dist z (r k) + dist (r k) x₀ := dist_triangle _ _ _
      _ < (min ρ σ) / 2 + (min ρ σ) / 2 := by
        rw [dist_comm] at hdist_k
        exact add_lt_add h1 hdist_k
      _ = min ρ σ := by ring
  -- 在子球上 `u > M` a.e.
  have hgt_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball (r k) σ')), M < u x := by
    have hae_ne : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ≠ r k := by
      rw [MeasureTheory.ae_iff]
      simp
    have hlowU : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        x ∈ U → ∀ m : ℕ, poleTerm r α m x ≤ u x := by
      rw [← MeasureTheory.ae_restrict_iff' hUmeas]
      exact hlow
    have hpt : ∀ x ∈ Metric.ball (r k) σ', x ≠ r k → M < poleTerm r α k x := by
      intro x hxball hxne
      have hxσ : ‖x - r k‖ < σ' := by
        rw [← dist_eq_norm]; exact hxball
      have hpos : 0 < ‖x - r k‖ := by
        rw [norm_pos_iff]
        exact sub_ne_zero.mpr hxne
      -- `‖x - r k‖ ^ (-α) > A`
      have hAself : (A ^ (-1 / α)) ^ (-α) = A := by
        rw [← Real.rpow_mul hApos.le]
        have hExp : (-1 / α) * (-α) = 1 := by
          field_simp
        rw [hExp, Real.rpow_one]
      have hstr : A < ‖x - r k‖ ^ (-α) := by
        have h1 : ‖x - r k‖ < A ^ (-1 / α) := lt_of_lt_of_le hxσ hσ'A
        have h2 : A = (A ^ (-1 / α)) ^ (-α) := hAself.symm
        rw [h2]
        exact rpow_lt_rpow_of_neg_exp hpos h1 (by linarith)
      -- 从而 `poleTerm r α k x > M`，再用 `æ` 下界
      have hterm : M < poleTerm r α k x := by
        have hpt' : poleTerm r α k x = (1 / 2 : ℝ) ^ k * ‖x - r k‖ ^ (-α) := by
          simp only [poleTerm, poleF]
        rw [hpt']
        have hk : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
        have h1 : ((1 / 2 : ℝ) ^ k) * A < ((1 / 2 : ℝ) ^ k) * (‖x - r k‖ ^ (-α)) :=
          mul_lt_mul_of_pos_left hstr hk
        exact lt_trans hMA' h1
      exact hterm
    rw [MeasureTheory.ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [hae_ne, hlowU] with x hxne hxU hxball
    exact lt_of_lt_of_le (hpt x hxball hxne) (hxU (hτU (hsub_ball hxball)) k)
  -- ── Step 5：两个 a.e. 断言矛盾
  have hle_ae' : ∀ᵐ x ∂(volume.restrict (Metric.ball (r k) σ')), u x ≤ M :=
    hle_ae.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono hsub_ball le_rfl))
  have hfalse : ∀ᵐ x ∂(volume.restrict (Metric.ball (r k) σ')), False := by
    filter_upwards [hle_ae', hgt_ae] with x h1 h2
    linarith
  have hzero : volume (Metric.ball (r k) σ') = 0 := by
    have h0 : volume.restrict (Metric.ball (r k) σ') Set.univ = 0 := by
      rw [MeasureTheory.ae_iff] at hfalse
      simpa using hfalse
    rwa [Measure.restrict_apply_univ] at h0
  have hpos : 0 < volume (Metric.ball (r k) σ') :=
    Metric.isOpen_ball.measure_pos volume ⟨r k, mem_ball_self hσ'pos⟩
  exact absurd hzero (ne_of_gt hpos)

end LeanProject.PDE
