import MathNote.PDE.WeakDeriv.WeakDerivOnCongr
import MathNote.PDE.Extension.Extension

/-!
# `corollary:ch05-Wkinfty代表元`：多指标情形（局部层）

## 本文件要证的东西

笔记 `Chapter-05/section-04.tex` 的 `\label{corollary:ch05-Wkinfty代表元}`：
`W^{k,∞}(U) ↔ C^{k-1,1}(U)` 的代表元刻画。本文件处理**局部层**
（`extMemWkpOnLoc`，它才是笔记 $W^{k,\infty}_{loc}$ 的对应物，见
`WeakDeriv/LipschitzOnRep.lean` 的说明）的 `(⟸)` 方向，即

`C^{k-1,1}` 代表元 ⟹ `u ∈ W^{k,∞}_{loc}(U)`（局部层）。

## 两个方向的实际状态（如实记录）

* **`(⟸)` 已完成**：`extMemWkpOnLoc_of_ck_lipschitz`。证明路线：把「在 `U` 上 a.e. 相等」
  改为「全空间 a.e. 相等」的辅助函数 `U.indicator u + Uᶜ.indicator v`，用
  `Extension.lean` 的全局层定理 `Wkinfty_iff_ck_lipschitz`（已证，零 `sorry`）得到
  `MemWkpOn ⊤ k U`，再由 `extMemWkpOnLoc.of_memWkpOn` 降到局部层，最后用
  `extMemWkpOnLoc.congrOn`（本轮的局部同余）把辅助函数换回 `u`。
  这正是 `WeakDeriv/WeakDerivOnCongr.lean` 的局部同余不可替代的地方：
  `Wkinfty_iff_ck_lipschitz` 要求 `=ᵐ[volume]`（全空间），而笔记的 `C^{k-1,1}` 代表元
  只在 `U` 上与 `u` 相等。

* **`(⟹)` 仍缺**，但已拆成两块并完成第一块（见下）。

## `(⟹)` 的拆分与进展

`(⟹)` 要证：`extMemWkpOnLoc ⊤ k U u` ⟹ 存在 `ṽ =ᵐ[volume.restrict U] u`，使
`∀ α, |α| ≤ k-1 → LocallyLip (iterDeriv ṽ α)`。

### ① 局部层的降阶 `D^β(D^α u) = D^{α++β}u` —— **已完成**

见 `WeakDeriv/LocalDerivAppend.lean`：

* `extHasWeakDerivMultiOn.append_right`、`extHasWeakDerivMultiOn.of_step_chain`
* `extMemWkpOnLoc.exists_deriv_chain`：**主结论**，给出相干的弱导数族
* `extMemWkpOnLoc.exists_weakDeriv_mem`：`D^α u ∈ W^{k-|α|,∞}_{loc}(U)`
* `extMemWkpOnLoc.exists_locallyLipschitzOn_derivRep`：对每个 `|α| ≤ k-1`，
  `D^α u` 有**局部 Lipschitz 代表元** `vα =ᵐ D^α u` 于 `U`

全局层对应物是 `exists_hasWeakDerivMulti_append`（`WeakDeriv/WeakDerivProps.lean`）。
局部层的真正困难在于 `extHasWeakDerivOn` 的定义**不含局部可积性**，故
`extHasWeakDerivMultiOn.ae_eq_restrict` 用不上（中间函数可能是病态的、非局部可积的）；
解决办法是改用 `extHasWeakDerivMultiOn.integral_eq`（分布唯一性，无可积性假设），
详见该文件的模块说明。

### ② ACL 重建 —— **内核第一步已完成，其余见下**

已入 `WeakDeriv/AclLineInvariant.lean`：

* `ext_slice_const_of_weakDeriv_zero_on`：**ACL 内核**——`Φ` 在开集 `Ω` 上连续、
  沿 `eᵢ` 的局部弱导数为 `0` ⟹ `Φ` 沿 `eᵢ` 在 `Ω` 内的线段上为常数。
  证明：光滑截断 `ζ`（在 segment 的邻域上 `≡ 1`）⟹ `ζΦ` 有全空间弱导数 `(∂ᵢζ)Φ`
  ⟹ 用 `nacl_ae_slice_acl` 得几乎每条直线的线段公式 ⟹ 用「两边对基点连续」把
  「几乎每个基点」升级为「每个基点」⟹ 在 segment 上 `∂ᵢζ = 0`，故积分为 `0`。

### ② 仍缺的两条（精确表述）

* `ext_partialDeriv_eq_of_weakDeriv`（纯有限维微积分，与 Sobolev 空间无关）：
  设 `Φ` 在开集上连续、每个坐标方向的单侧导数处处存在且等于连续函数 `wᵢ`
  （`HasDerivAt (fun s => Φ (sliceAt i x s)) (wᵢ x) (x i)`），则
  `fderiv Φ x` 存在且 `(fderiv Φ x) (eᵢ) = wᵢ x`。
  —— 单向版本由 `ext_slice_const_of_weakDeriv_zero_on` + 微积分基本定理给出；
  `fderiv` 的存在性由有限维 telescoping 给出。
* `iterDeriv` 的对接与组装：由上一条件得 `iterDeriv ṽ [i] = wᵢ` 于 `U` 处处成立；
  取 `ṽ` 为一阶主定理 `extMemWkpOnLoc_exists_lipschitzOn_rep` 给出的局部 Lipschitz
  代表元、`wᵢ` 为 `extMemWkpOnLoc.exists_locallyLipschitzOn_derivRep` 给出的
  `D^α u` 的局部 Lipschitz 代表元，即得 `k = 2`；一般 `k` 再对多指标归纳。

也就是说：`(⟹)` 剩下的**唯一分析内核**是「弱导数 + 连续性 ⟹ 经典导数」这一 ACL
型结论，`Extension.lean` 也把同一件事记为「Mathlib 无 ACL/Rademacher」。

## 范数（`(⟸)` 方向）

`Wkinfty_iff_ck_lipschitz` 的证明中，低阶导数用 `closure U` 上的连续性与一致界控制，
最高阶用 `closure U` 上的 Lipschitz 常数控制 `‖fderiv‖`；常数只依赖 `k`、`n` 与
`closure U` 上的界，不含 `u` 的额外信息。本文件的定理沿用同一常数结构（不重新估计）。

-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 1000000 in
/-- **`\label{corollary:ch05-Wkinfty代表元}` 的 `(⟸)` 方向（局部层）**：设 `U` 开、
有界、`C^1` 边界，`k ≥ 1`，且存在 `v` 在 `U` 上与 `u` a.e. 相等、其 `≤ k-1` 阶
迭代导数局部 Lipschitz（即 `v` 是 `C^{k-1,1}` 的）。则
`u ∈ W^{k,∞}_{loc}(U)`（**局部层** `extMemWkpOnLoc ⊤ k U`）。

证明：令 `u' := U.indicator u + Uᶜ.indicator v`，即「在 `U` 内取 `u`、在 `U` 外取 `v`」。
由 `v =ᵐ u` 于 `U` 得 `u' =ᵐ[volume] v`，故
`Wkinfty_iff_ck_lipschitz`（全局层，已证）给出 `MemWkpOn ⊤ k U u'`；
`extMemWkpOnLoc.of_memWkpOn` 降到局部层；最后 `extMemWkpOnLoc.congrOn`
（`u' =ᵐ u` 于 `U`）换回 `u`。 -/
theorem extMemWkpOnLoc_of_ck_lipschitz [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsC1Boundary U) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, v =ᵐ[volume.restrict U] u ∧
      ∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLip (iterDeriv v α)) :
    extMemWkpOnLoc ⊤ k U u := by
  classical
  obtain ⟨v, hvae, hlip⟩ := hv
  -- (1) 把 `U` 上 a.e. 相等升级为全空间 a.e. 相等的辅助函数
  set u' : EuclideanSpace ℝ (Fin n) → ℝ := fun x => if x ∈ U then u x else v x with hu'def
  have hu'v : u' =ᵐ[volume] v := by
    have h1 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ U → v x = u x :=
      (ae_restrict_iff' hUo.measurableSet).mp hvae
    filter_upwards [h1] with x hx
    by_cases hxU : x ∈ U
    · rw [hu'def]
      simp only
      rw [ite_eq_left hxU]
      exact (hx hxU).symm
    · rw [hu'def]
      simp only
      rw [ite_eq_right hxU]
  have hu'u : u' =ᵐ[volume.restrict U] u := by
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
    rw [hu'def]
    simp only
    rw [ite_eq_left hx]
  -- (2) 全局层定理
  have hmem : MemWkpOn ⊤ k U u' :=
    Wkinfty_iff_ck_lipschitz hUo hUb hC1 ⟨v, hu'v.symm, hlip⟩
  -- (3) 降到局部层，再用局部同余换回 `u`
  exact extMemWkpOnLoc.congrOn hUo hu'u (extMemWkpOnLoc.of_memWkpOn hmem)

end LeanProject.PDE
