import MathNote.PDE.Ch05.S02_WeakDeriv
import MathNote.PDE.Ch05.S02b_WkpByParts
import MathNote.PDE.WeakDeriv.Ch05RadialGeneralP

/-!
# §2 环境 14（部分）：径向奇异函数的充分性

对应 LaTeX：`contents/Chapter-05/section-02.tex:809-1036`，
`\label{example:ch05-径向奇异}`：

> 取 `U = B⁰(0,1)`，令 `u(x) = |x|^{-α}`（`x ∈ U`，`x ≠ 0`）。对哪些 `α>0`、`n`、`p` 值，
> `u` 属于 `W^{1,p}(U)`？
>
> 断言：对 `α>0`、`n ≥ 1`、`1 ≤ p ≤ ∞`，
> `u ∈ W^{1,p}(U) ⟺ 1 ≤ p < n 且 0 < α < (n-p)/p`。

本文件只交付**充分性**（笔记行 874–980）：在 `1 ≤ p < n`、`0 < α < (n-p)/p` 下，
`u ∈ W^{1,p}(U)`。笔记的证明分三步：

1. 极坐标算出 `u ∈ L^p(U) ⟺ αp < n`、`|g| = α|x|^{-α-1} ∈ L^p(U) ⟺ (α+1)p < n`
   （`\eqref{align:ch05-径向奇异-梯度可积性}`）；
2. 由充分性假设得 `(α+1)p < n`，故 `u, g ∈ L^1(U)`，从而 `uD_iφ, φg_i ∈ L^1(U)`；
3. 在环域 `Ω_ε = {ε<|x|<1}` 上用 Green 恒等式，内边界积分由
   `α < n-1` 控制为 `O(ε^{n-1-α})`，外边界积分为零（`φ ∈ C_c^∞(U)`），
   令 `ε → 0⁺` 得 `∫_U uD_iφ = -∫_U g_iφ`。

这三步的形式化在 `WeakDeriv/Ch05RadialGeneralP.lean` 的
`radial_singular_memWkp_general` 中完成（`g` 的弱导数关系由
`Ch05DensePoleSeries.lean` 的 `radial_hasWeakDeriv_of_lt` 提供：环域 Green 恒等式
+ 内边界消失 + 极坐标可积性），本文件把它从全空间载体
`MemWkpOn` 转到笔记的局部载体 `MemWkp`。

## 必要性与 `p = ∞`

必要性（含中间情形 `αp < n ≤ (α+1)p` 与 `p = ∞` 分支）在
`S02j_RadialNecessity.lean`：非径向权 `|x_i|^p ‖x‖^{-(α+2)p}` 的发散用伸缩球计算，
不依赖只覆盖径向函数的极坐标公式；完整充要条件是
`example_ch05_radial_singular_iff`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- **`\label{example:ch05-径向奇异}` 的充分性**（`section-02.tex:874-980`）：
`α > 0`、`1 ≤ p < n`、`0 < α < (n-p)/p` ⟹
`u(x) = ‖x‖^{-α} ∈ W^{1,p}(B⁰(0,1))`（笔记载体 `MemWkp`）。

笔记的充分性还给出 `g(x) = -α x ‖x‖^{-α-2}` 是 `u` 的弱梯度
（`(α+1)p < n` 保证 `g ∈ L^p`），该弱导数关系由
`Ch05RadialGeneralP.lean` 的 `radial_singular_memWkp_general` 提供。 -/
theorem example_ch05_radial_singular_suff [NeZero n] {α p : ℝ}
    (hα : 0 < α) (hp : 1 ≤ p) (hpn : p < (n : ℝ)) (hαp : α < ((n : ℝ) - p) / p) :
    MemWkp (ENNReal.ofReal p) 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun x => ‖x‖ ^ (-α)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  -- ── 笔记行 874–880：`0 < α < (n-p)/p` 与 `p ≥ 1` 给出 `(α+1)p < n`
  have hαp1 : (α + 1) * p < (n : ℝ) := by
    rw [lt_div_iff₀ hp0] at hαp
    nlinarith
  -- ── 笔记行 882–980：极坐标给出 `u, g ∈ L^p`，Green 恒等式给出弱导数（库中已证）
  have hwkp := radial_singular_memWkp_general (n := n) hα hp hαp1
  -- ── 从全空间载体转到局部载体
  have hloc : extMemWkpOnLoc (ENNReal.ofReal p) 1
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (fun x => ‖x‖ ^ (-α)) :=
    extMemWkpOnLoc.of_memWkpOn hwkp
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  obtain ⟨g, hg, hgLp⟩ := hloc [] (Nat.zero_le 1)
  have hgu : g = fun x => ‖x‖ ^ (-α) := hg
  rw [hgu] at hgLp
  exact ⟨ext_locallyIntegrableOn_of_memLp hgLp hP1, hloc⟩

end LeanProject.PDE
