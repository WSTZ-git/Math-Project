import MathNote.PDE.Ch05.S02_WeakDeriv
import MathNote.PDE.WeakDeriv.OneDimHolder
import MathNote.PDE.WeakDeriv.Ch05Examples
import MathNote.PDE.WeakDeriv.Ch05Example2

/-!
# §2 环境 9、10：一维的两个弱导数例子

对应 LaTeX：`contents/Chapter-05/section-02.tex:472-509`（`\label{example:ch05-弱导例1}`）
与 `511-656`（`\label{example:ch05-弱导例2}`）。

## 环境 9（行 472–509）

`n = 1`、`U = (0,2)`，
`u(x) = x`（`0 < x ≤ 1`）、`u(x) = 1`（`1 ≤ x < 2`）。断言其一阶弱导数为
`v(x) = 1`（`0 < x ≤ 1`）、`v(x) = 0`（`1 < x < 2`）。

笔记的分部积分（行 499–505）：
`∫_0^2 u φ' = ∫_0^1 x φ' + ∫_1^2 φ' = -∫_0^1 φ + φ(1) - φ(1) = -∫_0^2 v φ`。

`n = 1` 时 `definition:ch05-弱偏导数` 就是 `HasWeakDerivOnInterval`（`OneDimHolder.lean`）：
`u, v` 在 `(0,2)` 上局部可积，且对一切 `ψ ∈ C_c^∞((0,2))` 有
`∫_ℝ u ψ' = -∫_ℝ v ψ`。这正是笔记的 `∫_U u D^1 φ = (-1)^1 ∫_U v φ`
（`ℝ` 与 `ℝ¹` 的等距不单独铺设，见 `Ch05Gamma.lean` 的同一约定）。

## 环境 10（行 511–656）

`n = 1`、`U = (0,2)`，
`u(x) = x`（`0 < x ≤ 1`）、`u(x) = 2`（`1 < x < 2`）。断言 `u` 没有弱导数。

笔记的反证（行 525–655）：若 `v ∈ L^1_{\mathrm{loc}}` 满足恒等式，则由分部积分得
`φ(1) = ∫_0^2 v φ - ∫_0^1 φ`（`\eqref{align:ch05-弱导例2-点值恒等式}`）；
再取磨光子 `φ_m → δ_1`（支集缩到 `1` 附近、`φ_m(1) = 1`、`0 ≤ φ_m ≤ 1`），
左端恒为 `1`，右端由控制收敛趋于 `0`，矛盾。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

/-! ## 环境 9：有尖点但有弱导数 -/

/-- `example:ch05-弱导例1` 的被求导函数在 `(0,2)` 上的第一段：`u(x) = x`（`0 < x ≤ 1`）。 -/
theorem ch05WeakEx1U_eq_left {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    ch05WeakEx1U x = x := by
  simp only [ch05WeakEx1U]
  exact if_pos hx.2

/-- `example:ch05-弱导例1` 的被求导函数在 `(0,2)` 上的第二段：`u(x) = 1`（`1 < x < 2`）。 -/
theorem ch05WeakEx1U_eq_right {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    ch05WeakEx1U x = 1 := by
  simp only [ch05WeakEx1U]
  exact if_neg (not_le.mpr hx.1)

/-- `example:ch05-弱导例1` 的弱导数在 `(0,1)` 上等于 `1`。 -/
theorem ch05WeakEx1V_eq_left {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ch05WeakEx1V x = 1 := by
  simp only [ch05WeakEx1V]
  exact if_pos hx.2

/-- `example:ch05-弱导例1` 的弱导数在 `(1,2)` 上等于 `0`。 -/
theorem ch05WeakEx1V_eq_right {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    ch05WeakEx1V x = 0 := by
  simp only [ch05WeakEx1V]
  exact if_neg (not_lt.mpr hx.1.le)

/-- **`\label{example:ch05-弱导例1}`**（`section-02.tex:472-482`）：

`n = 1`、`U = (0,2)`、`u(x) = x`（`0 < x ≤ 1`）、`u(x) = 1`（`1 ≤ x < 2`）。
则 `v(x) = 1`（`0 < x ≤ 1`）、`v(x) = 0`（`1 < x < 2`）是 `u` 的一阶弱导数：

`∀ ψ ∈ C_c^∞((0,2))`，`∫_ℝ u ψ' = -∫_ℝ v ψ`。

笔记的分部积分（行 499–505）已由 `ch05_weakDeriv_example1` 逐段实现；
`v` 在单点 `x = 1` 处的取值（笔记取 `1`，这里取 `0`）不影响积分恒等式。 -/
theorem example_ch05_weakDeriv1 : HasWeakDerivOnInterval ch05WeakEx1U ch05WeakEx1V 0 2 :=
  ch05_weakDeriv_example1

/-! ## 环境 10：跳跃间断点处没有弱导数 -/

/-- `example:ch05-弱导例2` 的被求导函数在 `(0,2)` 上的第一段：`u(x) = x`（`0 < x ≤ 1`）。 -/
theorem ch05WeakEx2U_eq_left {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    ch05WeakEx2U x = x := by
  simp only [ch05WeakEx2U]
  exact if_pos hx.2

/-- `example:ch05-弱导例2` 的被求导函数在 `(0,2)` 上的第二段：`u(x) = 2`（`1 < x < 2`）。 -/
theorem ch05WeakEx2U_eq_right {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    ch05WeakEx2U x = 2 := by
  simp only [ch05WeakEx2U]
  exact if_neg (not_le.mpr hx.1)

/-- **`\label{example:ch05-弱导例2}`**（`section-02.tex:511-520`）：

`n = 1`、`U = (0,2)`、`u(x) = x`（`0 < x ≤ 1`）、`u(x) = 2`（`1 < x < 2`）。
则 `u` 不存在由 `L^1_{\mathrm{loc}}((0,2))` 函数表示的弱导数：

`¬ ∃ v, HasWeakDerivOnInterval ch05WeakEx2U v 0 2`。

笔记的证明（行 525–655）是反证 + 磨光测试函数；这里由
`ch05_weakDeriv_example2` 提供（逐步对应笔记：点值恒等式、`φ_m` 的构造、
控制收敛、`1 = 0` 矛盾）。 -/
theorem example_ch05_weakDeriv2 :
    ¬ ∃ v : ℝ → ℝ, HasWeakDerivOnInterval ch05WeakEx2U v 0 2 :=
  ch05_weakDeriv_example2

end LeanProject.PDE
