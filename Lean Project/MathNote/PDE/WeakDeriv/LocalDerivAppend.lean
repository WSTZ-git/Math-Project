import MathNote.PDE.WeakDeriv.LipschitzOnRep
import MathNote.PDE.WeakDeriv.LocalUniqueness

/-!
# 局部层的高阶弱导数降阶：`D^β(D^α u) = D^{β++α}u`

对应笔记 `Chapter-05/section-04.tex` 的
`\label{corollary:ch05-Wkinfty代表元}`（`(⟹)` 方向的第一块砖）。

## 定位

笔记的 $W^{k,\infty}(U)$ 指**开集 `U` 上**的弱导数。本库对应的谓词是
`WeakDeriv/WeakDerivOn.lean` 的局部层 `extMemWkpOnLoc`——**局部层
`extMemWkpOnLoc` 才是笔记 $W^{k,\infty}$ 的对应物**（全空间层 `MemWkpOn`
严格更强，`Extension/Extension.lean` 已记录由此产生的反例）。

全局层已有 `exists_hasWeakDerivMulti_append`（`WeakDeriv/WeakDerivProps.lean`），
把「`gα` 的 `β` 阶弱导数」与「`u` 的 `β ++ α` 阶弱导数」在 a.e. 意义下对接。
局部层此前**没有**对应引理，本文件补上。

## 局部层的真正困难（与全局层的区别）

全局层的 `HasWeakDerivMulti` 建立在 `HasWeakDeriv` 之上，而后者的定义**含局部可积性**，
所以链上每个函数的局部可积性都是免费的，`HasWeakDerivMulti.ae_eq`（a.e. 唯一性）直接可用。
局部层的 `extHasWeakDerivOn` 的定义**不含任何可积性假设**，`extHasWeakDerivMultiOn`
的中间函数是存在量词给出的**任意**函数，可能是病态的：

* 取 `u ≡ 0`、`i` 任意、`N` 为不可测集（正外测度），则 `1_N` 满足
  `extHasWeakDerivOn 0 (1_N) Ω i`（因为 `1_N · φ` 不可强可测，Lebesgue 积分按约定取
  `0`），而 `1_N` 不是局部可积的。
* 于是「两个 `is` 阶局部弱导数 a.e. 相等」在缺少可积性时**为假**，
  `extHasWeakDerivMultiOn.ae_eq_restrict` 的前提不能省。

## 解决办法：用分布唯一性而不是 a.e. 唯一性

关键观察是 `extHasWeakDerivMultiOn.integral_eq`（`WeakDeriv/LocalUniqueness.lean`）
**不含任何可积性假设**：两个 `is` 阶局部弱导数与一切试验函数的积分相同。
据此可以**直接构造**相干的弱导数族，绕开 a.e. 唯一性：

对每个 `is`（`|is| ≤ k`）任选见证 `G is`（用 `Classical.choose`），则
`extHasWeakDerivOn (G is) (G (i :: is)) Ω i` 成立——证明只需把 `(i :: is)` 阶见证的
定义展开成 `∃ h, extHasWeakDerivMultiOn u is h Ω ∧ extHasWeakDerivOn h (G (i::is)) Ω i`，
再用 `integral_eq` 把试验函数槽从 `G is` 换成 `h`：

`∫ (G is)·∂ᵢφ = ∫ h·∂ᵢφ = -∫ (G (i::is))·φ`。

（`∂ᵢφ` 本身仍是支集落在 `Ω` 内的光滑紧支撑函数，故可以用作试验函数。）
有了这一步，`extHasWeakDerivMultiOn (G α) β (G (β ++ α)) Ω` 就对 `β` 归纳立得，
链上每项的 `L^∞` 归属也由构造给出。

## 本文件完成的内容

* `extHasWeakDerivMultiOn.append_right`：`v = D^α u`、`g = D^β v` ⟹ `g = D^{β++α}u`
* `extHasWeakDerivMultiOn.of_step_chain`：由「相邻两层互为弱导数」的族沿 `β` 归纳出整条链
* `extMemWkpOnLoc.exists_deriv_chain`：**主结论**——`extMemWkpOnLoc ⊤ k Ω u` 与
  `|α| ≤ k` 给出相干族 `G`，使 `G α` 的每个 `β` 阶弱导数（`|β| ≤ k-|α|`）恰是
  `G (β ++ α)`（**同一个函数**，不只是 a.e. 相等）
* `extMemWkpOnLoc.exists_weakDeriv_mem`：`D^α u ∈ extMemWkpOnLoc ⊤ (k-|α|) Ω`
  （笔记 `theorem:ch05-弱导数性质` 之 (1) 的局部层版本）
* `extMemWkpOnLoc.exists_locallyLipschitzOn_derivRep`：`|α| ≤ k-1` 时存在
  `v_α =ᵐ D^α u` 于 `Ω` 且 `v_α` 在 `Ω` 上局部 Lipschitz
  （`corollary:ch05-Wkinfty代表元` 的 `(⟹)` 方向所需的「各阶导数代表元」）

## 尚未完成（`(⟹)` 方向剩下的精确缺口）

上面最后一条给出的是**每个** `|α| ≤ k-1` 各自的局部 Lipschitz 代表元 `v_α`。
`corollary:ch05-Wkinfty代表元` 的 `(⟹)` 还要求这些 `v_α` 是**同一个** `C^{k-1,1}`
函数 `ṽ` 的经典迭代导数：需要存在 `ṽ` 使 `iterDeriv ṽ α = v_α`（等价地
`iterDeriv ṽ α` 在 `Ω` 上局部 Lipschitz）。

-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 链的拼接 -/

/-- **把后续弱导数合并进多指标（局部层）**：若 `v = D^α u`（局部弱意义），
且 `g = D^β v`，则 `g = D^{β ++ α}u`。

与全局版 `HasWeakDerivMulti.append_right` 逐字对应，是
`extHasWeakDerivMultiOn` 定义的直接归纳，不需要弱导数可交换。 -/
theorem extHasWeakDerivMultiOn.append_right {u v g : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : MultiIndex n}
    (hα : extHasWeakDerivMultiOn u α v Ω) {β : MultiIndex n}
    (hβ : extHasWeakDerivMultiOn v β g Ω) : extHasWeakDerivMultiOn u (β ++ α) g Ω := by
  induction β generalizing g with
  | nil => exact hβ ▸ hα
  | cons i β ih =>
      obtain ⟨h, hh, hg⟩ := hβ
      exact ⟨h, ih hh, hg⟩

/-- **由「相邻两层」的族归纳出整条链**：设 `G` 是按多指标排布的函数族，
`G is` 与 `G (i :: is)` 在 `Ω` 上互为弱导数（`i` 任意、`is` 任意，只要阶数不超界），
则 `G (β ++ α)` 是 `G α` 的 `β` 阶局部弱导数。

证明是对 `β` 的归纳：`β = []` 时是 `G α = G α`；`β = i :: β'` 时取中间函数
`G (β' ++ α)`，用归纳假设得 `extHasWeakDerivMultiOn (G α) β' (G (β' ++ α)) Ω`，
再用族的相邻关系补上最后一步。 -/
theorem extHasWeakDerivMultiOn.of_step_chain {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hstep : ∀ (i : Fin n) (is : MultiIndex n), (i :: is).length ≤ k →
      extHasWeakDerivOn (G is) (G (i :: is)) Ω i)
    (α : MultiIndex n) :
    ∀ β : MultiIndex n, (β ++ α).length ≤ k →
      extHasWeakDerivMultiOn (G α) β (G (β ++ α)) Ω := by
  intro β
  induction β with
  | nil =>
      -- `[] ++ α = α`，故 `extHasWeakDerivMultiOn (G α) [] (G α) Ω` 是 `G α = G α`
      intro _
      exact rfl
  | cons i β ih =>
      intro hβ
      have hlen : (β ++ α).length ≤ k := by
        have h2 : (β ++ α).length + 1 ≤ k := by simpa [List.length_cons] using hβ
        omega
      exact ⟨G (β ++ α), ih hlen, hstep i (β ++ α) hβ⟩

/-! ## 2. 主结论：`extMemWkpOnLoc` 的相干弱导数族 -/

set_option maxHeartbeats 1000000 in
/-- **局部层的高阶降阶（相干族形式）**：设 `u ∈ W^{k,∞}_{loc}(Ω)`（局部层
`extMemWkpOnLoc ⊤ k Ω u`），`α` 满足 `|α| ≤ k`。则存在 `gα`（`u` 的 `α` 阶局部弱导数，
在 `L^∞(Ω)` 内）使得对**每个** `β`（`|β| ≤ k - |α|`）都存在 `G`，满足

* `G` 是 `gα` 的 `β` 阶局部弱导数，
* `G` 也是 `u` 的 `β ++ α` 阶局部弱导数，
* `G ∈ L^∞(Ω)`。

换言之：`gα` 的 `β` 阶弱导数可以取成 `u` 的 `β ++ α` 阶弱导数（**同一个函数**，
不只是 a.e. 相等）。这正是笔记 `theorem:ch05-弱导数性质` 之 (1) 的局部层版本，
也是 `corollary:ch05-Wkinfty代表元` 里「降阶」那一块的完整内容。

证明不经过 a.e. 唯一性（局部层没有可积性，见文件头），而是先对每个 `is` 用
`Classical.choose` 取定见证 `G is`，再用 `extHasWeakDerivMultiOn.integral_eq`
（分布唯一性，无可积性假设）把试验函数槽从「`(i::is)` 阶见证的中间函数」
换成 `G is`，得到相邻两层的关系，最后沿 `β` 归纳。 -/
theorem extMemWkpOnLoc.exists_deriv_chain {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : extMemWkpOnLoc ⊤ k Ω u) {α : MultiIndex n} (hα : α.length ≤ k) :
    ∃ gα : EuclideanSpace ℝ (Fin n) → ℝ,
      extHasWeakDerivMultiOn u α gα Ω ∧ MemLp gα ⊤ (volume.restrict Ω) ∧
      ∀ β : MultiIndex n, (β ++ α).length ≤ k →
        ∃ G : EuclideanSpace ℝ (Fin n) → ℝ,
          extHasWeakDerivMultiOn gα β G Ω ∧ extHasWeakDerivMultiOn u (β ++ α) G Ω ∧
          MemLp G ⊤ (volume.restrict Ω) := by
  classical
  -- (0) 对每个多指标取定一个 `L^∞` 见证
  let G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := fun is =>
    if his : is.length ≤ k then Classical.choose (h is his) else 0
  have hGval : ∀ (is : MultiIndex n) (his : is.length ≤ k),
      G is = Classical.choose (h is his) := by
    intro is his
    simp only [G]
    exact dite_eq_left his
  have hG : ∀ (is : MultiIndex n) (his : is.length ≤ k),
      extHasWeakDerivMultiOn u is (G is) Ω ∧ MemLp (G is) ⊤ (volume.restrict Ω) := by
    intro is his
    rw [hGval is his]
    exact Classical.choose_spec (h is his)
  -- (1) 相邻两层互为弱导数：用分布唯一性把中间函数换成 `G is`
  have hstep : ∀ (i : Fin n) (is : MultiIndex n), (i :: is).length ≤ k →
      extHasWeakDerivOn (G is) (G (i :: is)) Ω i := by
    intro i is his φ hφ hc hsub
    -- `(i :: is)` 阶见证给出中间函数 `hmid`
    obtain ⟨hmid, hhmid, hhG⟩ := (hG (i :: is) his).1
    have hlen : is.length ≤ k := by
      have h2 : is.length + 1 ≤ k := by simpa [List.length_cons] using his
      omega
    -- 分布唯一性：`G is` 与 `hmid` 同为 `is` 阶局部弱导数
    have hdist := extHasWeakDerivMultiOn.integral_eq (Ω := Ω) (u := u)
      (is := is) (g₁ := G is) (g₂ := hmid) (hG is hlen).1 hhmid
      (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      (ext_contDiff_fderiv_apply hφ _) (hasCompactSupport_fderiv_apply hc _)
      ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hsub)
    have hgoal := hhG φ hφ hc hsub
    rw [hdist]
    exact hgoal
  -- (2) 沿 `β` 归纳出整条链
  have hchain : ∀ β : MultiIndex n, (β ++ α).length ≤ k →
      extHasWeakDerivMultiOn (G α) β (G (β ++ α)) Ω :=
    extHasWeakDerivMultiOn.of_step_chain (k := k) (Ω := Ω) G hstep α
  exact ⟨G α, (hG α hα).1, (hG α hα).2, fun β hβ =>
    ⟨G (β ++ α), hchain β hβ, (hG (β ++ α) hβ).1, (hG (β ++ α) hβ).2⟩⟩

/-! ## 3. 推论：`D^α u` 仍属于局部层 `W^{k-|α|,∞}` -/

/-- **`D^α u ∈ W^{k-|α|,∞}_{loc}(Ω)`**：笔记 `theorem:ch05-弱导数性质` 之 (1)
（子标签 `theorem:ch05-弱导数性质-1`）的局部层版本。

若 `u ∈ extMemWkpOnLoc ⊤ k Ω` 且 `|α| ≤ k`，则存在 `u` 的 `α` 阶局部弱导数 `gα`
（在 `L^∞(Ω)` 内），使 `gα ∈ extMemWkpOnLoc ⊤ (k - |α|) Ω`。

证明直接由 `extMemWkpOnLoc.exists_deriv_chain`：对每个 `β`（`|β| ≤ k - |α|`）
取 `G := G (β ++ α)`，它既是 `gα` 的 `β` 阶弱导数，又在 `L^∞` 内。 -/
theorem extMemWkpOnLoc.exists_weakDeriv_mem {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : extMemWkpOnLoc ⊤ k Ω u) {α : MultiIndex n} (hα : α.length ≤ k) :
    ∃ gα : EuclideanSpace ℝ (Fin n) → ℝ,
      extHasWeakDerivMultiOn u α gα Ω ∧ MemLp gα ⊤ (volume.restrict Ω) ∧
      extMemWkpOnLoc ⊤ (k - α.length) Ω gα := by
  obtain ⟨gα, hαd, hαm, hchain⟩ := h.exists_deriv_chain hα
  refine ⟨gα, hαd, hαm, fun β hβ => ?_⟩
  have hlen : (β ++ α).length ≤ k := by
    rw [List.length_append]
    have h1 : β.length + α.length ≤ (k - α.length) + α.length := Nat.add_le_add_right hβ _
    rwa [Nat.sub_add_cancel hα] at h1
  obtain ⟨G, hG, -, hGm⟩ := hchain β hlen
  exact ⟨G, hG, hGm⟩

/-! ## 4. 推论：各阶导数的局部 Lipschitz 代表元 -/

set_option maxHeartbeats 1000000 in
/-- **各阶导数的局部 Lipschitz 代表元**：设 `Ω` 开，`u ∈ W^{k,∞}_{loc}(Ω)`（局部层
`extMemWkpOnLoc ⊤ k Ω u`），`|α| ≤ k - 1`。则存在 `u` 的 `α` 阶局部弱导数 `gα`
（在 `L^∞(Ω)` 内）与**同一个**函数 `vα`，使

* `vα =ᵐ[volume.restrict Ω] gα`（从而 `vα` 是 `D^α u` 的代表元），
* `vα` 在 `Ω` 上局部 Lipschitz。

这把 `corollary:ch05-Wkinfty代表元` 的 `(⟹)` 方向拆成两半后的**前半**：
「每个 `|α| ≤ k-1` 阶导数都有局部 Lipschitz 代表元」。
后半（把这些 `vα` 拼成同一个 `C^{k-1,1}` 函数的迭代导数）是剩余缺口，
见文件头的说明。

证明：由 `exists_weakDeriv_mem` 把阶数从 `k` 降到 `k - |α| ≥ 1`，
再用一阶主定理 `extMemWkpOnLoc_locallyLipschitzOn_rep`
（`WeakDeriv/LipschitzOnRep.lean`，已证，`(⟹)` 方向的一阶情形）。 -/
theorem extMemWkpOnLoc.exists_locallyLipschitzOn_derivRep {k : ℕ} (hk : 1 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : extMemWkpOnLoc ⊤ k Ω u)
    {α : MultiIndex n} (hα : α.length ≤ k - 1) :
    ∃ (gα vα : EuclideanSpace ℝ (Fin n) → ℝ),
      extHasWeakDerivMultiOn u α gα Ω ∧ MemLp gα ⊤ (volume.restrict Ω) ∧
      vα =ᵐ[volume.restrict Ω] gα ∧ LocallyLipschitzOn Ω vα := by
  have hαk : α.length ≤ k := by omega
  obtain ⟨gα, hαd, hαm, hloc⟩ := h.exists_weakDeriv_mem hαk
  -- 阶数 `k - |α| ≥ 1`，降到一阶
  have h1 : extMemWkpOnLoc ⊤ 1 Ω gα := hloc.mono (by omega) (le_refl Ω)
  obtain ⟨vα, hloclip, hvαae, -⟩ := extMemWkpOnLoc_locallyLipschitzOn_rep hΩ h1
  exact ⟨gα, vα, hαd, hαm, hvαae, hloclip⟩

end LeanProject.PDE
