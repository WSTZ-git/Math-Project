import MathNote.PDE.WeakDeriv.WkpNormLoc
import MathNote.PDE.Holder.Holder

/-!
# `corollary:ch05-Wkinfty代表元`：`W^{k,∞}` 与 `C^{k-1,1}` 的范数等价（定义与缺口）

对应 LaTeX：`Chapter-05/section-04.tex:1107`，`\label{corollary:ch05-Wkinfty代表元}`。

## 笔记的陈述

设 `U ⊆ ℝⁿ` 非空凸开、`k ≥ 1`。则 `u ∈ W^{k,∞}(U)` 当且仅当 `u` 有代表元
`ṽ ∈ C^{k-1,1}(\overline U)`，且存在只依赖 `k, n` 的常数 `C_{k,n} > 0` 使

```
C_{k,n}^{-1} ‖ṽ‖_{C^{k-1,1}(\overline U)} ≤ ‖u‖_{W^{k,∞}(U)} ≤ C_{k,n} ‖ṽ‖_{C^{k-1,1}(\overline U)}
```

其中（`section-04.tex:1122`–`1136`）

```
‖v‖_{C^{k-1,1}(\overline U)} = ∑_{|α| ≤ k-1} ‖D^αv‖_{C(\overline U)} + ∑_{|α| = k-1} [D^αv]_{C^{0,1}(\overline U)},
[v]_{C^{0,1}(\overline U)} = sup_{x≠y ∈ U} |v x - v y| / ‖x - y‖.
```

## 本文件的解读（局部层）

笔记的 `W^{k,∞}` 在本库中对应**局部层** `extMemWkpOnLoc ⊤ k Ω`
（见 `WeakDeriv/LipschitzOnRep.lean` 的说明：全局层 `MemWkpOn` 含全空间弱导数，
按此解读原陈述为假 —— 因为 `u` 在 `Ω` 外的值可以任意糟，见 `Extension/Extension.lean`
中关于 `MemWkpOn` 的反例记录）。故本文件用 `extMemWkpOnLoc` 陈述。

* `cLipNorm k U v`：笔记的 `‖v‖_{C^{k-1,1}(\overline U)}`，取 `ℝ≥0∞` 值
  （由 `supNormOn` 与 `holderSeminorm U 1` 拼成，避免实值 `sup` 的存在性包袱）。
* `cLipConst k n`：笔记的 `C_{k,n}`，显式取 `n · #(listsUpTo (k-1)) + 1`，
  只依赖 `k, n`。

## 双向不等式的精确缺口（如实记录，本文件**未**证）

两个方向**不能**复合现有接口：`(⟹)`
（`extMemWkpOnLoc_exists_iterDeriv_locallyLipschitzOn`，`WeakDeriv/CkLipschitzRep.lean`）
给的是 `LocallyLipschitzOn Ω (iterDeriv ṽ α)`；而 `(⟸)`
（`extMemWkpOnLoc_of_ck_lipschitz`，`WeakDeriv/LipschitzRepK.lean`）要的是**全空间**
`LocallyLip (iterDeriv v α)`。二者之间的桥是 `Ω` 外的 Whitney 型 `C^{k-1,1}` 延拓，
本库未做。因此两个不等式必须**各自独立**证，所需的中间引理是：

1. **右向**（`‖u‖_{W^{k,∞}(Ω)} ≤ C ‖ṽ‖_{C^{k-1,1}}`）：
   需要「代表元的各阶经典导数与 `u` 的各阶弱导数在 `Ω` 上 a.e. 相等」，
   即 `∀ α, |α| ≤ k → (extWkpJetOf h).jet α =ᵐ[volume.restrict Ω] iterDeriv ṽ α`。
   现有 `(⟹)` 只给到 `LocallyLipschitzOn`（`|α| ≤ k-1`），**没有**给出这条 a.e. 等式；
   补它需要在 `CkLipschitzRep.lean` 的多指标归纳里把 `Set.EqOn` 加强为「与射流 a.e. 相等」，
   约 60–80 行。有了它，再用
   `eLpNorm ⊤ ≤ supNormOn`（`|D^αṽ| ≤ ‖D^αṽ‖_{C(\overline Ω)}`）与
   `|α| = k` 时 `|D^αṽ| = |D^{β+e_i}ṽ| ≤ [D^βṽ]_{C^{0,1}}`（`α = β + e_i`）逐项估计，
   约 80–120 行。

2. **左向**（`‖ṽ‖_{C^{k-1,1}} ≤ C ‖u‖_{W^{k,∞}(Ω)}`）：
   `‖·‖_C` 项由 `|D^βṽ(x)| ≤ ‖D^{β+e_i}u‖_{L^∞}` 逐项控制（需要同一 a.e. 等式）；
   `|β| = k-1` 的 Lipschitz 半范数沿线段用中值不等式
   `|D^βṽ(y) - D^βṽ(x)| ≤ ∑_i sup‖D^{β+e_i}ṽ‖ · |y_i - x_i|`
   （`WeakDeriv/LipschitzRep.lean` 的 `lipRep_abs_sub_le_sum`；凸性保证线段在 `U` 内），
   再把 `sSup`（`holderSeminorm`）升为 `≤`，约 100–140 行。

也就是说：**缺口不是范数定义的搭建（本文件已完成），而是「代表元导数 = 弱导数 a.e.」
这条桥**（右向 60–80 行）+ 两侧的逐项估计（80–120 / 100–140 行）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- **笔记 `\label{corollary:ch05-Wkinfty代表元}` 的 `‖v‖_{C^{k-1,1}(\overline U)}`**
（`section-04.tex:1122`–`1136`），取 `ℝ≥0∞` 值：

`∑_{|α| ≤ k-1} ‖D^αv‖_{C(\overline U)} + ∑_{|α| = k-1} [D^αv]_{C^{0,1}(\overline U)}`

（`supNormOn` 与 `holderSeminorm U 1` 分别对应 `‖·‖_{C(\overline U)}` 与
`[·]_{C^{0,1}(\overline U)}`）。 -/
noncomputable def cLipNorm (k : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  (∑ α ∈ listsUpTo (n := n) (k - 1), supNormOn U (iterDeriv v α)) +
    ∑ α ∈ (listsUpTo (n := n) (k - 1)).filter (fun α => α.length = k - 1),
      holderSeminorm U 1 (iterDeriv v α)

/-- **笔记 `\label{corollary:ch05-Wkinfty代表元}` 的常数 `C_{k,n}`**，显式取

`n · #(listsUpTo (k-1)) + 1`，

只依赖 `k` 与 `n`（与 `u`、`v`、`U` 无关）。 -/
noncomputable def cLipConst (k : ℕ) : ℝ≥0∞ :=
  (n : ℝ≥0∞) * ((listsUpTo (n := n) (k - 1)).card : ℝ≥0∞) + 1

/-- `cLipConst` 只依赖 `k`、`n`：对同一个 `(k, n)` 它是固定常数（`rfl`）。 -/
theorem cLipConst_def (k : ℕ) :
    cLipConst (n := n) k = (n : ℝ≥0∞) * ((listsUpTo (n := n) (k - 1)).card : ℝ≥0∞) + 1 :=
  rfl

/-- `cLipConst` 有限（故可作为「只依赖 `k, n` 的常数」使用）。 -/
theorem cLipConst_lt_top (k : ℕ) : cLipConst (n := n) k < ⊤ := by
  rw [cLipConst_def]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top, ENNReal.one_lt_top⟩

/-- `cLipNorm` 是 `k` 阶以下所有迭代导数的 `C` 范数与最高阶 Lipschitz 半范数之和：
展开式（用于把 `cLipNorm` 逐项估计）。 -/
theorem cLipNorm_def (k : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    cLipNorm (n := n) k U v
      = (∑ α ∈ listsUpTo (n := n) (k - 1), supNormOn U (iterDeriv v α)) +
        ∑ α ∈ (listsUpTo (n := n) (k - 1)).filter (fun α => α.length = k - 1),
          holderSeminorm U 1 (iterDeriv v α) :=
  rfl

end LeanProject.PDE
