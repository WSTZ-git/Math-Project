import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Operations
import Mathlib.Topology.MetricSpace.Lipschitz

open scoped NNReal

/-!
# §5.4 `theorem:实值-Kirszbraun扩张定理`（实值 Kirszbraun 扩张）

对应 LaTeX：`LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/Chapter-05/section-04.tex`
第 1109–1118 行（`theorem` 环境；紧随其后的 `remark` 在 1119–1121，向量值情形，笔记只陈述未证明）、
第 1122–1158 行（证明）。

## 环境清单

| LaTeX | Lean | 步数 |
|---|---|---|
| `theorem:实值-Kirszbraun扩张定理`（L1109–1118） | `kirszbraun_real` | 2（`F` 为 `L`-Lipschitz；`F` 在 `A` 上等于 `f`） |
| `remark`（L1119–1121，向量值情形） | — | 说明性，笔记未证，不形式化 |

本文件只放这一条定理。`LipschitzOnWith.extend_real` 就是实值 Kirszbraun 定理，
其内部证明用的正是笔记的 McShane 公式，故定理的 Lean 证明与笔记的证明是同一个证明。
-/

-- `hA : A.Nonempty` 逐字保留笔记的「非空」假设，但 mathlib `LipschitzOnWith.extend_real`
-- 已把 `A = ∅` 单独处理（取常函数 `0`），非空假设在证明体中不出现。为保持语句与笔记一致，
-- 绑定名不改成 `_hA`，只关掉此文件的未使用变量 linter（同 `S06p_DimZero.lean` 的做法）。
set_option linter.unusedVariables false

namespace LeanProject.PDE

/-- LaTeX: `theorem:实值-Kirszbraun扩张定理`（`section-04.tex` 第 1109–1118 行；证明第 1122–1158 行）

笔记原文：

> 设 $A\subseteq\mathbb{R}^n$ 是任意非空子集, $f:A\to\mathbb{R}$ 是 $L$-Lipschitz 函数,
> 即对任意 $x,y\in A$，$|f(x)-f(y)|\leqslant L|x-y|$。
> 则存在 $L$-Lipschitz 函数 $F:\mathbb{R}^n\to\mathbb{R}$，使得 $F|_A=f$，且对任意
> $x,y\in\mathbb{R}^n$，$|F(x)-F(y)|\leqslant L|x-y|$。

假设对应：
  - 笔记「$A\subseteq\mathbb{R}^n$ 是任意非空子集」
    ↔ `A : Set (EuclideanSpace ℝ (Fin n))`、`hA : A.Nonempty`
  - 笔记「$f:A\to\mathbb{R}$」
    ↔ `f : EuclideanSpace ℝ (Fin n) → ℝ`（在 $A$ 上的限制就是笔记的 $f$）
  - 笔记「$f$ 是 $L$-Lipschitz，即对任意 $x,y\in A$，$|f(x)-f(y)|\leqslant L|x-y|$」
    ↔ `hf : ∀ x ∈ A, ∀ y ∈ A, |f x - f y| ≤ (L : ℝ) * ‖x - y‖`
    （与 mathlib 的谓词 `LipschitzOnWith L f A` 等价：`lipschitzOnWith_iff_dist_le_mul`
    把后者展开为 `∀ x∈A, ∀ y∈A, dist (f x) (f y) ≤ L * dist x y`，再由
    `Real.dist_eq`（`dist u v = |u - v|`）与 `dist_eq_norm`（`dist x y = ‖x - y‖`）
    化为上式；证明体的 `step1_lipschitzOn` 正是这个换算）
结论对应：
  - 笔记「存在 $L$-Lipschitz 函数 $F:\mathbb{R}^n\to\mathbb{R}$」
    ↔ `∃ F : EuclideanSpace ℝ (Fin n) → ℝ, LipschitzWith L F`
    （`LipschitzWith L F` 定义为 `∀ x y, edist (F x) (F y) ≤ L * edist x y`；对实值函数，
    由 `LipschitzWith.dist_le_mul` 它等价于 `∀ x y, |F x - F y| ≤ L * ‖x - y‖`，
    即笔记结论的第二个分句）
  - 笔记「$F|_A=f$」 ↔ `Set.EqOn f F A`（即 `∀ x ∈ A, f x = F x`）
量词顺序：笔记「对任意非空 $A$、任意 $f$、任意 $L$（$f$ 为 $L$-Lipschitz），存在 $F$」↔
  Lean 的 `{A} (hA : A.Nonempty) {f} {L : ℝ≥0} (hf : ...) : ∃ F, ...`，顺序一致，未交换。
常数：笔记的 Lipschitz 常数 $L$（按惯例 $L\geqslant0$）↔ Lean 的 `L : ℝ≥0`；
  Lean 中 $L$ 原样使用（`(L : ℝ)`），没有任何常数换算。

反向读回（把 Lean 陈述译回中文）：对任意 $n$、任意非空子集 $A\subseteq\mathbb{R}^n$、
任意 $f:\mathbb{R}^n\to\mathbb{R}$ 与 $L\geqslant0$，若 $f$ 在 $A$ 上满足
$\forall x,y\in A,\ |f(x)-f(y)|\leqslant L|x-y|$，则存在 $F:\mathbb{R}^n\to\mathbb{R}$，
$F$ 为 $L$-Lipschitz 且 $F$ 在 $A$ 上等于 $f$。与笔记原文逐句一致。

证明与笔记的对应（§2.5.3 允许的打包情形）：
  - 笔记 L1124–1127 定义 $F(x)=\inf_{a\in A}\{f(a)+L|x-a|\}$（McShane 公式）；
  - 笔记 L1128–1143（「首先」）证 $F$ 是 $L$-Lipschitz：对任意 $a\in A$，由三角不等式
    得 $f(a)+L|x-a|\leqslant f(a)+L|y-a|+L|x-y|$，对 $a\in A$ 取下确界得
    $F(x)\leqslant F(y)+L|x-y|$；交换 $x$ 与 $y$ 得反向不等式；
  - 笔记 L1145–1157（「其次」）证 $F|_A=f$：由 $f$ 的 Lipschitz 性，
    $f(a)+L|b-a|\geqslant f(b)$ 对一切 $a\in A$ 成立，对 $a$ 取下确界得 $F(b)\geqslant f(b)$；
    再取 $a=b$ 得 $F(b)\leqslant f(b)$，故 $F(b)=f(b)$。
  - Lean 直接用 mathlib 的 `LipschitzOnWith.extend_real`
    （`Mathlib/Topology/MetricSpace/Lipschitz.lean:308`），其内部证明（同文件 L310–339）
    就是上述构造：取 `g y = ⨅ x : s, f x + K * dist y x`，即
    $g(y)=\inf_{a\in A}\bigl(f(a)+K|y-a|\bigr)$，与笔记的 $F$ 逐字相同（`dist` 对称）；
    其中 `Set.EqOn f g s`（L327–329）即笔记的「其次」一步，
    `LipschitzWith.of_le_add_mul`（L330–339）即笔记的「首先」一步。
    故 Lean 证明与笔记的证明是同一个证明，只是引用了 mathlib 已打包的同一条论证。
  - 唯一差别：mathlib 的定理先分 $s=\varnothing$ 与 $s\neq\varnothing$ 两支
    （L314–316，空集支取常函数 $0$）；笔记假设 $A\neq\varnothing$，只对应非空支。
    `hA` 因此在 Lean 证明体中不出现，但保留在陈述里，以逐字对应笔记的「非空子集」。
-/
theorem kirszbraun_real {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A.Nonempty)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hf : ∀ x ∈ A, ∀ y ∈ A, |f x - f y| ≤ (L : ℝ) * ‖x - y‖) :
    ∃ F : EuclideanSpace ℝ (Fin n) → ℝ, LipschitzWith L F ∧ Set.EqOn f F A := by
  -- ── 第 1110–1113 行：把笔记逐字给出的
  -- `∀ x,y∈A, |f x - f y| ≤ L‖x - y‖` 换成 mathlib 的 `LipschitzOnWith L f A`
  have step1_lipschitzOn : LipschitzOnWith L f A :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hf x hx y hy
  -- ── 第 1122–1158 行：「首先」（F 为 L-Lipschitz）与「其次」（F|_A = f）
  -- 都在 `LipschitzOnWith.extend_real` 的内部证明里，见上面对应的 docstring。
  obtain ⟨F, hF_lip, hF_eq⟩ := step1_lipschitzOn.extend_real
  exact ⟨F, hF_lip, hF_eq⟩

end LeanProject.PDE

