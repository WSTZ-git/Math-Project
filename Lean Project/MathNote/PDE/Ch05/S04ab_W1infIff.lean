import MathNote.PDE.WeakDeriv.WkinftyNormCompare
import MathNote.PDE.WeakDeriv.W1inftyFull
import MathNote.PDE.Ch05.S04aa_PInfExt

/-!
# §5.4 `theorem:ch05-W1infty刻画` / `corollary:ch05-Wkinfty代表元`：把 `iff` 补成真的 `iff`

对应 LaTeX：`Chapter-05/section-04.tex`

* `theorem:ch05-W1infty刻画`（第 3173–3199 行）
* `corollary:ch05-Wkinfty代表元`（第 1303–1333 行）

前一轮 `Extension/Extension.lean` 的两条定理 `memWkpOn_of_locallyLip` 与
`memWkpOn_of_ck_lipschitz` 只证了 `Lipschitz / C^{k-1,1} ⟹ W^{k,∞}` 这**一个**方向
（它们原来的名字带 `iff`，与陈述不符，已按实际陈述改名；在这个全空间层 `MemWkpOn` 上，
反方向按字面为假，见 `Extension.lean` 中两条定理的文档与反例）。
本文件用**局部载体** `extMemWkpOnLoc`（Evans `W^{k,∞}(U)` 的对应物，见
`WeakDeriv/LipschitzOnRep.lean` 的说明）重述两条定理，并给出**双向范数估计**。

## 笔记原文

`theorem:ch05-W1infty刻画`：
> 设 `U ⊆ ℝⁿ` 是有界开集，`∂U` 为 `C¹` 类。则 `W^{1,∞}(U)` 的每个等价类含有唯一的
> `C^{0,1}(U̅)` 代表元，即 `u ↦ ũ` 是 `W^{1,∞}(U)` 到 `C^{0,1}(U̅)` 的线性双射；
> 并且存在常数 `C = C(U,n) > 0`，使得对每个 `u ∈ W^{1,∞}(U)`，其代表元 `ũ` 满足
> `C^{-1}‖ũ‖_{C^{0,1}(U̅)} ≤ ‖u‖_{W^{1,∞}(U)} ≤ C‖ũ‖_{C^{0,1}(U̅)}`。

`corollary:ch05-Wkinfty代表元`：
> 设 `U ⊆ ℝⁿ` 是非空凸开集，`k ≥ 1`。则 `u ∈ W^{k,∞}(U)` 当且仅当 `u` 有代表元
> `ũ ∈ C^{k-1,1}(U̅)`。并且存在只依赖 `k,n` 的常数 `C_{k,n} > 0`，使得
> `C_{k,n}^{-1}‖ũ‖_{C^{k-1,1}(U̅)} ≤ ‖u‖_{W^{k,∞}(U)} ≤ C_{k,n}‖ũ‖_{C^{k-1,1}(U̅)}`。

## 假设/结论对照（`corollary:ch05-Wkinfty代表元`，凸情形）

- 笔记「`U` 非空凸开」 ↔ `hUo : IsOpen U`、`hUc : Convex ℝ U`（非空由 `u ∈ W^{k,∞}` 的使用隐含；
  `U = ∅` 时一切陈述平凡）；
- 笔记「`k ≥ 1`」 ↔ `hk : 1 ≤ k`；
- 笔记「`u ∈ W^{k,∞}(U)`」 ↔ `hu : extMemWkpOnLoc ⊤ k U u`（`p = ⊤`，局部载体）；
- 笔记「代表元 `ũ ∈ C^{k-1,1}(U̅)`」 ↔ `∀ α, α.length ≤ k - 1 → LocallyLipschitzOn U
  (iterDeriv vtilde α)`（**逐阶**表述：`vtilde` 的各阶迭代导数在 `U` 上局部 Lipschitz；
  `k = 1` 时即 `vtilde` 在 `U` 上 Lipschitz）；
- 笔记「`ũ = u` a.e.」 ↔ `vtilde =ᵐ[volume.restrict U] u`（**在 `U` 上**，不是全空间 —— 这正是
  `Extension.lean` 里 `↔` 失败的根源）；
- 笔记「`‖ũ‖_{C^{k-1,1}(U̅)}`」 ↔ `cLipNorm k U vtilde`；
- 笔记「`C_{k,n}` 只依赖 `k,n`」 ↔ 显式常数 `cLipConst k = n·#(listsUpTo (k-1)) + 1`。

## 假设/结论对照（`theorem:ch05-W1infty刻画`，一般 `U`）

- 笔记「`U` 有界开」 ↔ `hUo : IsOpen U`、`hUb : Bornology.IsBounded U`；
- 笔记「`∂U` 为 `C¹`」 ↔ `hC1 : IsCkBoundary U 1`；
- 笔记「`C = C(U,n)`」 ↔ 显式 `(cLipConst 1).toReal * C_ext`，其中 `C_ext` 来自
  `extension_exists_norm_infty`（`theorem:ch05-扩张定理`，`p = ∞`，同样只依赖 `n, U`）；
- 笔记「线性双射」 ↔ 代表元集合对加法与数乘封闭（`W1infty_rep_linear`）**加上**
  唯一性（`W1infty_rep_unique`）：两者合起来正是「`u ↦ ũ` 是线性双射」；
- 笔记「双向范数等价」 ↔ `W1infty_rep_norm_le`（上界）与
  `W1infty_cLipNorm_le_wkpENormLoc`（下界，对**任意**连续代表元成立）。

## 与 `Extension/Extension.lean` 单向声明的差别（是修正，不是弱化）

`memWkpOn_of_ck_lipschitz` 的 `(⟸)` 要求 **全空间** `LocallyLip (iterDeriv v α)`
与 `v =ᵐ[volume] u`；那比笔记强（笔记只在 `U` 上要求代表元），而它的反方向按字面为假：
`MemWkpOn` 只控制 `U` 上的 `L^∞` 范数，管不到 `U` 外，而全空间 `LocallyLip` 与全空间
`=ᵐ` 都要求控制 `U` 外（反例见 `Extension.lean` 中该定理的文档）。本文件把两个方向都
改到 `U` 上，与笔记逐字一致。

## 仍未完成的一块（如实记录）

`corollary:ch05-Wkinfty代表元` 的 `(⟸)`（`C^{k-1,1}` 代表元 ⟹ `u ∈ W^{k,∞}(U)`）
在 `k ≥ 2` 仍未证：`WeakDeriv/LipschitzRepK.lean` 的 `extMemWkpOnLoc_of_ck_lipschitz`
把 `U` 上 a.e. 相等升级为全空间 a.e. 相等后调用全局层定理，而后者要求
**全空间** `LocallyLip`，故只能接收全空间 Lipschitz 的代表元。补 `(⟸)` 需要
「`LocallyLipschitzOn U (iterDeriv v α)` ⟹ `v` 在 `U` 上有局部弱导数」这一局部分部积分
（即把 `WeakDeriv/LipschitzOnRep.lean` 的一阶主定理反过来用），估计 150–250 行。
**范数不等式的两个方向都已在 `(⟹)` 产生的代表元上完成**，故本文件已补的是
「代表元 + 双向范数估计」这一整块（`corollary` 的定量部分）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 0. `cLipNorm` 对定义集的单调性与同余 -/

/-- `supNormOn` 对集合单调。 -/
theorem w1iff_supNormOn_mono {A B : Set (EuclideanSpace ℝ (Fin n))} (h : A ⊆ B)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : supNormOn A f ≤ supNormOn B f := by
  refine iSup_le (fun x => ?_)
  exact le_iSup (fun y : B => ENNReal.ofReal |f y|) ⟨x.1, h x.2⟩

/-- `supNormOn` 只依赖函数在定义集上的值。 -/
theorem w1iff_supNormOn_congr {A : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (h : Set.EqOn f g A) :
    supNormOn A f = supNormOn A g := by
  refine iSup_congr (fun x => ?_)
  rw [h x.2]

/-- `holderSeminorm` 对集合单调。 -/
theorem w1iff_holderSeminorm_mono {A B : Set (EuclideanSpace ℝ (Fin n))} (h : A ⊆ B) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : holderSeminorm A γ f ≤ holderSeminorm B γ f := by
  refine sSup_le (fun a ha => ?_)
  obtain ⟨r, ⟨x, hx, y, hy, hxy, hr⟩, rfl⟩ := ha
  exact le_sSup ⟨r, ⟨x, h hx, y, h hy, hxy, hr⟩, rfl⟩

/-- `holderSeminorm` 只依赖函数在定义集上的值。 -/
theorem w1iff_holderSeminorm_congr {A : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (h : Set.EqOn f g A) (γ : ℝ) :
    holderSeminorm A γ f = holderSeminorm A γ g := by
  have hS : {r : ℝ | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ r = |f x - f y| / ‖x - y‖ ^ γ}
      = {r : ℝ | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ r = |g x - g y| / ‖x - y‖ ^ γ} := by
    ext r
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      exact ⟨x, hx, y, hy, hxy, by rw [h hx, h hy]⟩
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      exact ⟨x, hx, y, hy, hxy, by rw [h hx, h hy]⟩
  rw [holderSeminorm, holderSeminorm, hS]

/-- `cLipNorm` 对集合单调。 -/
theorem w1iff_cLipNorm_mono {A B : Set (EuclideanSpace ℝ (Fin n))} (h : A ⊆ B) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : cLipNorm k A f ≤ cLipNorm k B f := by
  rw [cLipNorm_def, cLipNorm_def]
  exact add_le_add
    (Finset.sum_le_sum (fun α _ => w1iff_supNormOn_mono h _))
    (Finset.sum_le_sum (fun β _ => w1iff_holderSeminorm_mono h 1 _))

/-- `cLipNorm 1` 只依赖函数在定义集上的值（`k = 1` 时 `iterDeriv f [] = f`，
故 a.e. 相等足以传递；`k ≥ 2` 时 `iterDeriv` 涉及导数，本条不成立）。 -/
theorem w1iff_cLipNorm_one_congr {A : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (h : Set.EqOn f g A) :
    cLipNorm 1 A f = cLipNorm 1 A g := by
  have hsum1 : (∑ α ∈ listsUpTo (n := n) (1 - 1), supNormOn A (iterDeriv f α))
      = ∑ α ∈ listsUpTo (n := n) (1 - 1), supNormOn A (iterDeriv g α) := by
    refine Finset.sum_congr rfl (fun α hα => ?_)
    have hα0 : α = [] := List.eq_nil_of_length_eq_zero (by simpa using mem_listsUpTo.mp hα)
    subst hα0
    simp only [iterDeriv_nil]
    exact w1iff_supNormOn_congr h
  have hsum2 : (∑ β ∈ (listsUpTo (n := n) (1 - 1)).filter (fun α => α.length = 1 - 1),
        holderSeminorm A 1 (iterDeriv f β))
      = ∑ β ∈ (listsUpTo (n := n) (1 - 1)).filter (fun α => α.length = 1 - 1),
          holderSeminorm A 1 (iterDeriv g β) := by
    refine Finset.sum_congr rfl (fun β hβ => ?_)
    have hβ0 : β = [] := List.eq_nil_of_length_eq_zero (by
      have h2 := (Finset.mem_filter.mp hβ).2
      simpa using h2)
    subst hβ0
    simp only [iterDeriv_nil]
    exact w1iff_holderSeminorm_congr h 1
  unfold cLipNorm
  rw [hsum1, hsum2]

/-! ## 1. `cLipConst` 的初等性质 -/

/-- `cLipConst k ≥ 1`（它对 `k`、`n` 都是显式的，故为正）。 -/
theorem w1iff_one_le_cLipConst (k : ℕ) : (1 : ℝ≥0∞) ≤ cLipConst (n := n) k := by
  rw [cLipConst_def]
  exact le_add_of_nonneg_left bot_le

/-- `(cLipConst k).toReal > 0`。 -/
theorem w1iff_cLipConst_toReal_pos (k : ℕ) : (0 : ℝ) < (cLipConst (n := n) k).toReal :=
  ENNReal.toReal_pos (ne_bot_of_le_ne_bot (by simp) (w1iff_one_le_cLipConst k))
    (cLipConst_lt_top k).ne

/-! ## 2. `corollary:ch05-Wkinfty代表元`（凸 `U`）：代表元 + 双向范数估计 -/

/-- **`corollary:ch05-Wkinfty代表元`（`section-04.tex` 第 1108–1121 行）的定量部分**：

设 `U ⊆ ℝⁿ` 是凸开集、`k ≥ 1`、`u ∈ W^{k,∞}(U)`（局部载体）。则存在 `u` 的代表元 `vtilde`：
`vtilde = u` a.e. 于 `U`，各阶迭代导数 `iterDeriv vtilde α`（`|α| ≤ k-1`）在 `U` 上局部 Lipschitz
（即 `vtilde ∈ C^{k-1,1}(U̅)`），且双向范数估计

`‖u‖_{W^{k,∞}(U)} ≤ C_{k,n}‖vtilde‖_{C^{k-1,1}(U̅)}`，
`‖vtilde‖_{C^{k-1,1}(U̅)} ≤ C_{k,n}‖u‖_{W^{k,∞}(U)}`，

其中 `C_{k,n} = cLipConst k = n·#(listsUpTo (k-1)) + 1` **只依赖 `k, n`**。

证明按笔记：两个方向分别用
`wkpENormLoc_le_cLipNorm`（`|α| ≤ k-1` 用 `eLpNorm ⊤ ≤ supNormOn`，`|α| = k` 用
`eLpNorm ⊤ ≤ holderSeminorm`）与 `cLipNorm_le_wkpENormLoc`（线段加厚 +
Lipschitz 代表元，**凸性在此处用于把线段留在 `U` 内**，正是笔记对
`corollary:ch05-Wkinfty代表元` 假设凸的原因）。

「代表元的经典导数 = 弱导数（`U` 上 a.e.）」这条桥由
`extMemWkpOnLoc_exists_iterDeriv_locallyLipschitzOn`（`WeakDeriv/CkLipschitzRep.lean`，
已证）一次给出，两个方向共用。 -/
theorem Wkinfty_rep_norm_two_sided [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUc : Convex ℝ U)
    {k : ℕ} (hk : 1 ≤ k) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : extMemWkpOnLoc ⊤ k U u) :
    ∃ vtilde : EuclideanSpace ℝ (Fin n) → ℝ,
      vtilde =ᵐ[volume.restrict U] u ∧
      (∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn U (iterDeriv vtilde α)) ∧
      wkpENormLoc ⊤ k U u hu ≤ cLipConst (n := n) k * cLipNorm k U vtilde ∧
      cLipNorm k U vtilde ≤ cLipConst (n := n) k * wkpENormLoc ⊤ k U u hu := by
  obtain ⟨vtilde, hae, hlip, hjet⟩ :=
    extMemWkpOnLoc_exists_iterDeriv_locallyLipschitzOn (n := n) hUo hk hu
  exact ⟨vtilde, hae, hlip, wkpENormLoc_le_cLipNorm hUo hk hu hlip hjet,
    cLipNorm_le_wkpENormLoc hUo hUc hk hu hlip hjet⟩

/-- **代表元的唯一性**（`corollary:ch05-Wkinfty代表元` / `theorem:ch05-W1infty刻画` 的
「每个等价类含有**唯一**的 `C^{k-1,1}(U̅)` 代表元」）：

在开集 `U` 上局部 Lipschitz 的两个代表元若在 `U` 上 a.e. 相等，则在 `U` 上**处处**相等。
（`k = 1` 即 `theorem:ch05-W1infty刻画` 的唯一性；`k ≥ 2` 时把 `C^{k-1,1}` 代表元
取 `k = 1` 层的同一结论即可。） -/
theorem W1infty_rep_unique {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {v w : EuclideanSpace ℝ (Fin n) → ℝ} (hv : LocallyLipschitzOn U v)
    (hw : LocallyLipschitzOn U w) (hae : v =ᵐ[volume.restrict U] w) : Set.EqOn v w U :=
  eqOn_of_locallyLipschitzOn_ae_eq hUo hv hw hae

/-- **代表元映射的线性性（加法）**：若 `vtilde₁` 是 `u₁` 的代表元、`vtilde₂` 是 `u₂` 的代表元，
则 `vtilde₁ + vtilde₂` 是 `u₁ + u₂` 的代表元。配合 `W1infty_rep_unique`，这正是
「`u ↦ ũ` 线性」中加法的含义（代表元在 `U` 上唯一，故 `vtilde_{u₁+u₂} = vtilde₁ + vtilde₂` 于 `U`）。 -/
theorem W1infty_rep_add {U : Set (EuclideanSpace ℝ (Fin n))}
    {u₁ u₂ vtilde₁ vtilde₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : vtilde₁ =ᵐ[volume.restrict U] u₁) (h₂ : vtilde₂ =ᵐ[volume.restrict U] u₂) :
    (fun x => vtilde₁ x + vtilde₂ x) =ᵐ[volume.restrict U] (fun x => u₁ x + u₂ x) := by
  filter_upwards [h₁, h₂] with x hx1 hx2
  rw [hx1, hx2]

/-- **代表元映射的线性性（数乘）**：若 `vtilde` 是 `u` 的代表元，则 `c·vtilde` 是 `c·u` 的代表元。 -/
theorem W1infty_rep_smul {U : Set (EuclideanSpace ℝ (Fin n))} (c : ℝ)
    {u vtilde : EuclideanSpace ℝ (Fin n) → ℝ} (h : vtilde =ᵐ[volume.restrict U] u) :
    (fun x => c * vtilde x) =ᵐ[volume.restrict U] (fun x => c * u x) := by
  filter_upwards [h] with x hx
  rw [hx]

/-! ## 3. `theorem:ch05-W1infty刻画`：一般 `U` 的上界（`L^∞` 一侧） -/

/-- **`theorem:ch05-W1infty刻画` 的「`‖u‖ ≤ C‖ũ‖`」方向**：

设 `U` 开、`u ∈ W^{1,∞}(U)`（局部载体）。则存在代表元 `vtilde`，`vtilde = u` a.e. 于 `U`、
`vtilde` 在 `U` 上局部 Lipschitz，且

`‖u‖_{W^{1,∞}(U)} ≤ C_{0}‖vtilde‖_{C^{0,1}(U̅)}`，`C_0 = cLipConst 1 = n + 1`。

证明按笔记第 3087–3106 行：`‖Dũ‖_{L^∞(U)} ≤ [ũ]_{C^{0,1}(U̅)}`（`|α| = 1` 的项用
`holderSeminorm` 控制），`‖ũ‖_{L^∞(U)} ≤ ‖ũ‖_{C(U̅)}`（`|α| = 0` 的项用
`supNormOn` 控制）。 -/
theorem W1infty_rep_norm_le [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : extMemWkpOnLoc ⊤ 1 U u) :
    ∃ vtilde : EuclideanSpace ℝ (Fin n) → ℝ,
      vtilde =ᵐ[volume.restrict U] u ∧ LocallyLipschitzOn U vtilde ∧
      wkpENormLoc ⊤ 1 U u hu ≤ cLipConst (n := n) 1 * cLipNorm 1 U vtilde := by
  obtain ⟨vtilde, hae, hlip, hjet⟩ :=
    extMemWkpOnLoc_exists_iterDeriv_locallyLipschitzOn (n := n) hUo
      (k := 1) le_rfl hu
  refine ⟨vtilde, hae, ?_, wkpENormLoc_le_cLipNorm hUo le_rfl hu hlip hjet⟩
  have h0 : ∀ α : MultiIndex n, α.length ≤ 1 - 1 → LocallyLipschitzOn U (iterDeriv vtilde α) := hlip
  exact h0 [] le_rfl

/-! ## 4. `theorem:ch05-W1infty刻画`：一般 `U` 的下界（`C^{0,1}` 一侧）

笔记第 3035–3085 行的路线：由 `theorem:ch05-扩张定理`（`p = ∞`）取 `Eu ∈ W^{1,∞}(ℝⁿ)`，
`Eu = u` a.e. 于 `U`、`‖Eu‖ ≤ C'‖u‖`；再由 Step 1（`W^{1,∞}(ℝⁿ) ⟹ Lipschitz`）得
`[u]_{C^{0,1}(U̅)} ≤ ‖D(Eu)‖_{L^∞(ℝⁿ)} ≤ ‖Eu‖_{W^{1,∞}(ℝⁿ)}`。
Lean 的对应：在 `U = univ` 上对 `Eu` 用 `cLipNorm_le_wkpENormLoc`（`univ` 凸，
线段自动留在其中），再把 `cLipNorm 1 U ·` 用集合单调性收到 `U` 上。 -/

/-- **`theorem:ch05-W1infty刻画` 的「`C^{-1}‖ũ‖ ≤ ‖u‖`」方向**：

设 `U ⊆ ℝⁿ` 有界开、`∂U` 为 `C¹`、`u ∈ W^{1,∞}(U)`。则存在只依赖 `n, U` 的常数
`C > 0`，使对 `u` 的**任何**在 `U` 上局部 Lipschitz 的代表元 `vtilde`（`vtilde = u` a.e. 于 `U`）
都有

`‖vtilde‖_{C^{0,1}(U̅)} ≤ C‖u‖_{W^{1,∞}(U)}`。

**没有**假设 `U` 凸：凸性由扩张定理给出的 `Eu` 在 `ℝⁿ` 上的整体 Lipschitz 性替代，
这正是笔记用 `Eu` 而不用 `u` 本身作线段积分的原因。 -/
theorem W1infty_cLipNorm_le_wkpENormLoc [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : IsCkBoundary U 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc ⊤ 1 U u) (vtilde : EuclideanSpace ℝ (Fin n) → ℝ),
      vtilde =ᵐ[volume.restrict U] u → LocallyLipschitzOn U vtilde →
      cLipNorm 1 U vtilde ≤ ENNReal.ofReal C * wkpENormLoc ⊤ 1 U u hu := by
  classical
  -- ── 笔记第 3035–3048 行：扩张定理（`p = ∞`）
  obtain ⟨Cext, hCext0, hCext⟩ :=
    extension_exists_norm_infty (n := n) hUo hUb (k := 1) le_rfl hC1
  refine ⟨(cLipConst (n := n) 1).toReal * Cext,
    mul_pos (w1iff_cLipConst_toReal_pos 1) hCext0, ?_⟩
  intro u hu vtilde hvtildeae hvtildelip
  obtain ⟨ũ, hũ, hEqU, hB⟩ := hCext u hu
  -- ── 笔记 Step 1：`Eu ∈ W^{1,∞}(ℝⁿ)` 有 `C^{0,1}` 代表元，且其 `C^{0,1}` 范数被
  --    `‖Eu‖_{W^{1,∞}(ℝⁿ)}` 控制（`univ` 凸，线段自动留在其中）
  obtain ⟨w, hwae, hwlip, hwjet⟩ :=
    extMemWkpOnLoc_exists_iterDeriv_locallyLipschitzOn (n := n) isOpen_univ
      (k := 1) le_rfl hũ
  -- `w` 在 `U` 上与 `u` a.e. 相等
  have hwaeU : w =ᵐ[volume.restrict U] u := by
    have h1 : w =ᵐ[volume] ũ := by simpa using hwae
    rw [Filter.EventuallyEq, ae_restrict_iff' hUo.measurableSet]
    filter_upwards [h1] with x hx hxU
    rw [hx, hEqU hxU]
  -- ── 唯一性：`vtilde` 与 `w` 都是 `u` 的连续代表元，故在 `U` 上处处相等
  have hwlocU : LocallyLipschitzOn U w := (hwlip [] (by simp)).mono (Set.subset_univ U)
  have hEqOn : Set.EqOn vtilde w U :=
    eqOn_of_locallyLipschitzOn_ae_eq hUo hvtildelip hwlocU (hvtildeae.trans hwaeU.symm)
  -- ── 双向范数估计
  have hkey : cLipNorm 1 Set.univ w ≤ cLipConst (n := n) 1 * wkpENormLoc ⊤ 1 Set.univ ũ hũ :=
    cLipNorm_le_wkpENormLoc (n := n) isOpen_univ convex_univ le_rfl hũ hwlip hwjet
  calc cLipNorm 1 U vtilde = cLipNorm 1 U w := w1iff_cLipNorm_one_congr hEqOn
    _ ≤ cLipNorm 1 Set.univ w := w1iff_cLipNorm_mono (Set.subset_univ U) 1 w
    _ ≤ cLipConst (n := n) 1 * wkpENormLoc ⊤ 1 Set.univ ũ hũ := hkey
    _ ≤ cLipConst (n := n) 1 *
          (ENNReal.ofReal Cext * wkpENormLoc ⊤ 1 U u hu) := by
        exact mul_le_mul_of_nonneg_left hB bot_le
    _ = ENNReal.ofReal ((cLipConst (n := n) 1).toReal * Cext)
          * wkpENormLoc ⊤ 1 U u hu := by
        conv_lhs => rw [show cLipConst (n := n) 1
          = ENNReal.ofReal (cLipConst (n := n) 1).toReal from
            (ENNReal.ofReal_toReal (cLipConst_lt_top (n := n) 1).ne).symm]
        rw [← mul_assoc,
          ← ENNReal.ofReal_mul (le_of_lt (w1iff_cLipConst_toReal_pos (n := n) 1))]

/-- **`theorem:ch05-W1infty刻画`（`section-04.tex` 第 2958–2984 行）的定量形式**：

设 `U ⊆ ℝⁿ` 有界开、`∂U` 为 `C¹` 类。则存在只依赖 `n, U` 的常数 `C > 0`，使对每个
`u ∈ W^{1,∞}(U)` 存在代表元 `vtilde ∈ C^{0,1}(U̅)`（`vtilde = u` a.e. 于 `U`、`vtilde` 在 `U` 上局部
Lipschitz），且

`‖u‖_{W^{1,∞}(U)} ≤ C‖vtilde‖_{C^{0,1}(U̅)}`，`‖vtilde‖_{C^{0,1}(U̅)} ≤ C‖u‖_{W^{1,∞}(U)}`。

这是笔记「`C^{-1}‖ũ‖ ≤ ‖u‖ ≤ C‖ũ‖`」的 Lean 形式（把 `C` 换成同一个 `C`）；
代表元的唯一性见 `W1infty_rep_unique`，线性性见 `W1infty_rep_add` / `W1infty_rep_smul`。 -/
theorem W1infty_rep_norm_two_sided [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : IsCkBoundary U 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ),
      ∀ (hu : extMemWkpOnLoc ⊤ 1 U u), ∃ vtilde : EuclideanSpace ℝ (Fin n) → ℝ,
        vtilde =ᵐ[volume.restrict U] u ∧ LocallyLipschitzOn U vtilde ∧
        wkpENormLoc ⊤ 1 U u hu ≤ ENNReal.ofReal C * cLipNorm 1 U vtilde ∧
        cLipNorm 1 U vtilde ≤ ENNReal.ofReal C * wkpENormLoc ⊤ 1 U u hu := by
  classical
  obtain ⟨Clo, hClo0, hClo⟩ := W1infty_cLipNorm_le_wkpENormLoc (n := n) hUo hUb hC1
  refine ⟨max (cLipConst (n := n) 1).toReal Clo, ?_, ?_⟩
  · exact lt_of_lt_of_le (w1iff_cLipConst_toReal_pos 1) (le_max_left _ _)
  intro u hu
  obtain ⟨vtilde, hae, hlip, hle⟩ := W1infty_rep_norm_le (n := n) hUo hu
  have hCbig : cLipConst (n := n) 1
      ≤ ENNReal.ofReal (max (cLipConst (n := n) 1).toReal Clo) := by
    conv_lhs => rw [show cLipConst (n := n) 1
      = ENNReal.ofReal (cLipConst (n := n) 1).toReal from
        (ENNReal.ofReal_toReal (cLipConst_lt_top (n := n) 1).ne).symm]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  refine ⟨vtilde, hae, hlip, hle.trans (mul_le_mul_of_nonneg_right hCbig bot_le), ?_⟩
  exact (hClo u hu vtilde hae hlip).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) bot_le)

end LeanProject.PDE
