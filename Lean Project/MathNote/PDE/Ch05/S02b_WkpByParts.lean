import MathNote.PDE.Ch05.S00_Carrier
import MathNote.PDE.Ch05.S02_WeakDeriv
import MathNote.PDE.WeakDeriv.SobolevInftyLoc

/-!
# §2 载体等价：`W^{k,p}` 的迭代形式与笔记的积分恒等式形式

对应 LaTeX：`contents/Chapter-05/section-02.tex:660-662`，`\label{definition:ch05-Wkp}`：

> 固定正整数 `k` 与 `1 ≤ p ≤ ∞`，设 `U ⊆ ℝⁿ` 是一个非空开集，**Sobolev 空间**
> `W^{k,p}(U)` 由所有局部可和函数 `u: U → ℝ` 组成，其中对每个满足 `|α| ≤ k`
> 的多重指标 `α`，`D^α u` 在弱意义下存在且属于 `L^p(U)`。

按 `definition:ch05-弱偏导数`（行 191–199），「`D^α u` 在弱意义下存在」是
**一次分部积分**的积分恒等式：存在 `g_α ∈ L^1_{\mathrm{loc}}(U)` 使
`∫_U u D^α φ = (-1)^{|α|} ∫_U g_α φ` 对一切 `φ ∈ C_c^∞(U)` 成立。

本库先把 `W^{k,p}(U)` 编码成

```lean
MemWkp p k U u := MemLloc U u ∧ extMemWkpOnLoc p k U u
```

（`S02_WeakDeriv.lean`，环境 11），其中 `extMemWkpOnLoc` 是**迭代**局部弱导数。
本文件补上两者的等价，即笔记定义与既有编码是同一个谓词：

* `MemWkpByParts p k U u`：笔记的**字面**定义（逐多指标存在积分恒等式的见证
  `g_α ∈ L^p(U)`，且 `u` 局部可和）；
* `memWkp_iff_memWkpByParts`：`U` 开、`1 ≤ p` 时
  `MemWkp p k U u ↔ MemWkpByParts p k U u`。

两个方向：

* `⟹`（迭代 ⟹ 积分恒等式）：`extHasWeakDerivMultiOn.integral_byParts`（`Ch05Def.lean`，已有）；
* `⟸`（积分恒等式 ⟹ 迭代）：**本文件补上**。对方向列表归纳。设 `is = i :: is'`，
  把 `is'` 阶恒等式用在试验函数 `∂ᵢφ` 上、把 `i :: is'` 阶恒等式用在 `φ` 上：
  两者的左端相同，因为
  `D^{i::is'}φ = iterDeriv φ (is'.reverse ++ [i]) = iterDeriv (∂ᵢφ) is'.reverse`
  （`iterDeriv_append_single`）；右端符号相差一个 `(-1)`，而 `(-1)^{|is'|} ≠ 0`，
  故 `∂ᵢ(D^{is'}u) = D^{i::is'}u`。注意**不需要**混合偏导可交换：
  `HasWeakDerivByParts` 的次序约定 `is.reverse` 已经把「最外层被求导方向」
  与「试验函数的最内层导数」配对。

## 线性运算

`MemWkp` 对加法、数乘、减法封闭（`MemWkp.add/sub/neg/const_mul/linear_combination`），
这是 `theorem:ch05-弱导数性质` (2) 的载体部分。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、笔记的字面定义 -/

/-- **笔记 `\label{definition:ch05-Wkp}` 的字面形式**（`section-02.tex:660-662`）：
`u` 在 `U` 上局部可和，且对每个 `|α| ≤ k` 存在 `g_α ∈ L^p(U)` 使
`∫_U u D^α φ = (-1)^{|α|} ∫_U g_α φ` 对一切检验函数 `φ ∈ C_c^∞(U)` 成立。

`HasWeakDerivByParts u g α U` 就是 `definition:ch05-弱偏导数`
（`\eqref{align:ch05-弱导数定义}`）的积分恒等式。 -/
def MemWkpByParts (p : ℝ≥0∞) (k : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLloc U u ∧ ∀ α : MultiIndex n, α.length ≤ k →
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      HasWeakDerivByParts u g α U ∧ MemLp g p (volume.restrict U)

/-- 从笔记定义的见证中取 `D^α u` 的代表（`α = []` 时取 `u` 本身，保证 `[]` 阶
与 `u` **函数相等**，这是迭代载体 `extHasWeakDerivMultiOn` 的 `[]` 阶要求）。 -/
noncomputable def wkpByPartsRep (p : ℝ≥0∞) (k : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (h : MemWkpByParts p k U u)
    (α : MultiIndex n) : EuclideanSpace ℝ (Fin n) → ℝ :=
  if hα : α.length ≤ k then
    (if _h0 : α = [] then u else Classical.choose (h.2 α hα))
  else 0

/-- `wkpByPartsRep` 在 `α = []` 时就是 `u`。 -/
@[simp] theorem wkpByPartsRep_nil (p : ℝ≥0∞) (k : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : MemWkpByParts p k U u) :
    wkpByPartsRep p k U u h [] = u := by
  simp [wkpByPartsRep]

/-- `wkpByPartsRep` 在非零多指标处取笔记定义的见证。 -/
theorem wkpByPartsRep_of_ne_nil (p : ℝ≥0∞) (k : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : MemWkpByParts p k U u) {α : MultiIndex n} (h0 : α ≠ [])
    (hα : α.length ≤ k) :
    wkpByPartsRep p k U u h α = Classical.choose (h.2 α hα) := by
  simp only [wkpByPartsRep, dite_eq_left hα, dite_eq_right h0]

/-! ## 二、积分恒等式形式的线性运算 -/

namespace ExtWkpJet

/-- 射流的数乘（`1 ≤ p` 用于把 `L^p` 归属换成局部可积）。 -/
noncomputable def const_mul {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hp : 1 ≤ p) (c : ℝ) (J : ExtWkpJet p k Ω u) :
    ExtWkpJet p k Ω (fun x => c * u x) where
  jet is := fun x => c * J.jet is x
  nil := by
    simp only [J.nil]
  memLp is his := (J.memLp is his).const_mul c
  step is i his :=
    extHasWeakDerivOn.const_mul c (J.locallyIntegrableOn hp (Nat.le_of_succ_le his))
      (J.locallyIntegrableOn hp his) (J.step is i his)

end ExtWkpJet

/-- 局部 `W^{k,p}(Ω)` 对加法封闭（`1 ≤ p`）。 -/
theorem extMemWkpOnLoc.add {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hp : 1 ≤ p)
    (hu : extMemWkpOnLoc p k Ω u) (hv : extMemWkpOnLoc p k Ω v) :
    extMemWkpOnLoc p k Ω (u + v) :=
  ((extWkpJetOf hu).add hp (extWkpJetOf hv)).extMemWkpOnLoc

/-- 局部 `W^{k,p}(Ω)` 对数乘封闭（`1 ≤ p`）。 -/
theorem extMemWkpOnLoc.const_mul {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hp : 1 ≤ p) (c : ℝ)
    (hu : extMemWkpOnLoc p k Ω u) :
    extMemWkpOnLoc p k Ω (fun x => c * u x) :=
  ((extWkpJetOf hu).const_mul hp c).extMemWkpOnLoc

/-- **`W^{k,p}(U)` 对加法封闭**（`section-02.tex:712`）。 -/
theorem MemWkp.add {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hp : 1 ≤ p)
    (hu : MemWkp p k U u) (hv : MemWkp p k U v) :
    MemWkp p k U (u + v) :=
  ⟨hu.1.add hv.1, extMemWkpOnLoc.add hp hu.2 hv.2⟩

/-- **`W^{k,p}(U)` 对数乘封闭**（`section-02.tex:712`）。 -/
theorem MemWkp.const_mul {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hp : 1 ≤ p) (c : ℝ) (hu : MemWkp p k U u) :
    MemWkp p k U (fun x => c * u x) :=
  ⟨hu.1.smul c, extMemWkpOnLoc.const_mul hp c hu.2⟩

/-- **`W^{k,p}(U)` 对取负封闭**（`section-02.tex:712`）。 -/
theorem MemWkp.neg {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hp : 1 ≤ p) (hu : MemWkp p k U u) :
    MemWkp p k U (-u) :=
  ⟨hu.1.neg, extMemWkpOnLoc.neg hp hu.2⟩

/-- **`W^{k,p}(U)` 对减法封闭**（`section-02.tex:712`）。 -/
theorem MemWkp.sub {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hp : 1 ≤ p)
    (hu : MemWkp p k U u) (hv : MemWkp p k U v) :
    MemWkp p k U (u - v) := by
  have h := hu.add hp (hv.neg hp)
  simpa only [sub_eq_add_neg] using h

/-- **`W^{k,p}(U)` 对线性组合封闭**（`section-02.tex:712` 的 `λu + μv`）。 -/
theorem MemWkp.linear_combination {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hp : 1 ≤ p)
    (hu : MemWkp p k U u) (hv : MemWkp p k U v) (a b : ℝ) :
    MemWkp p k U (fun x => a * u x + b * v x) := by
  have h1 : MemWkp p k U (fun x => a * u x) := hu.const_mul hp a
  have h2 : MemWkp p k U (fun x => b * v x) := hv.const_mul hp b
  have h := h1.add hp h2
  exact h

/-! ## 三、主定理：两种载体等价 -/

/-- **`\label{definition:ch05-Wkp}` 的两种形式等价**（`section-02.tex:660-662`）：
`U` 开、`1 ≤ p` 时，既有编码的迭代载体 `MemWkp` 与笔记的字面定义
`MemWkpByParts`（逐多指标的积分恒等式 + `L^p` 归属）等价。

* `⟹`：迭代弱导数给出积分恒等式（`extHasWeakDerivMultiOn.integral_byParts`）；
* `⟸`：对方向列表归纳，用「`is'` 阶恒等式作用在 `∂ᵢφ` 上」与「`i::is'` 阶恒等式
  作用在 `φ` 上」的左端相同（`iterDeriv_append_single`）来读出
  `∂ᵢ(D^{is'}u) = D^{i::is'}u`。不需要混合偏导可交换。 -/
theorem memWkp_iff_memWkpByParts {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hp : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemWkp p k U u ↔ MemWkpByParts p k U u := by
  classical
  constructor
  · -- ── 迭代 ⟹ 积分恒等式（`section-02.tex:726-731` 的那一步）
    rintro ⟨hLI, hwkp⟩
    refine ⟨hLI, fun α hα => ?_⟩
    obtain ⟨g, hg, hLp⟩ := hwkp α hα
    exact ⟨g, extHasWeakDerivMultiOn.integral_byParts α g hg, hLp⟩
  · -- ── 积分恒等式 ⟹ 迭代
    intro hbp
    have hbpkeep : MemWkpByParts p k U u := hbp
    obtain ⟨hLI, hbpp⟩ := hbp
    -- `α = []` 的恒等式给出 `u ∈ L^p(U)`（笔记 `D^0u = u`）
    have hu_memLp : MemLp u p (volume.restrict U) := by
      obtain ⟨g, hg, hgLp⟩ := hbpp [] (Nat.zero_le k)
      have hgLI : LocallyIntegrableOn g U := ext_locallyIntegrableOn_of_memLp hgLp hp
      have hsub : LocallyIntegrableOn (fun x => u x - g x) U := hLI.sub hgLI
      have hzero : (fun x => u x - g x) =ᵐ[volume.restrict U] 0 := by
        refine ext_ae_eq_zero_of_forall_integral_mul_eq_zero hU hsub ?_
        intro φ hφ hc hsub'
        have h1 : ∫ x, u x * φ x = ∫ x, g x * φ x := by
          have h := hg φ hφ hc hsub'
          simpa using h
        have hIu : Integrable (fun x => u x * φ x) :=
          ext_integrable_mul_of_locallyIntegrableOn hLI hφ hc hsub'
        have hIg : Integrable (fun x => g x * φ x) :=
          ext_integrable_mul_of_locallyIntegrableOn hgLI hφ hc hsub'
        have hpt : (fun x => (u x - g x) * φ x)
            = fun x => u x * φ x - g x * φ x := by
          funext x; ring
        rw [hpt, integral_sub hIu hIg, h1, sub_self]
      have hge : g =ᵐ[volume.restrict U] u := by
        filter_upwards [hzero] with x hx
        have hx' : u x - g x = 0 := hx
        linarith
      exact MemLp.ae_eq hge hgLp
    -- 每个 `|α| ≤ k` 的见证满足笔记的积分恒等式
    have hD_spec : ∀ (α : MultiIndex n) (hα : α.length ≤ k),
        HasWeakDerivByParts u (wkpByPartsRep p k U u hbpkeep α) α U := by
      intro α hα
      by_cases h0 : α = []
      · subst h0
        show HasWeakDerivByParts u u ([] : MultiIndex n) U
        intro φ _ _ _
        simp
      · rw [wkpByPartsRep_of_ne_nil p k U u hbpkeep h0 hα]
        exact (Classical.choose_spec (hbpp α hα)).1
    have hD_memLp : ∀ (α : MultiIndex n) (hα : α.length ≤ k),
        MemLp (wkpByPartsRep p k U u hbpkeep α) p (volume.restrict U) := by
      intro α hα
      by_cases h0 : α = []
      · subst h0
        simpa only [wkpByPartsRep_nil] using hu_memLp
      · rw [wkpByPartsRep_of_ne_nil p k U u hbpkeep h0 hα]
        exact (Classical.choose_spec (hbpp α hα)).2
    -- ── 对方向列表归纳：积分恒等式 ⟹ 迭代弱导数
    have hchain : ∀ (is : MultiIndex n), is.length ≤ k →
        extHasWeakDerivMultiOn u is (wkpByPartsRep p k U u hbpkeep is) U := by
      intro is
      induction is with
      | nil =>
          intro _
          show wkpByPartsRep p k U u hbpkeep [] = u
          exact wkpByPartsRep_nil p k U u hbpkeep
      | cons i is ih =>
          intro his
          have his' : is.length ≤ k := by
            simp only [List.length_cons] at his
            omega
          refine ⟨wkpByPartsRep p k U u hbpkeep is, ih his', ?_⟩
          intro φ hφ hc hsub
          -- 试验函数 `∂ᵢφ` 仍是检验函数
          have hψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv φ [i]) := contDiff_iterDeriv hφ [i]
          have hψc : HasCompactSupport (iterDeriv φ [i]) := hasCompactSupport_iterDeriv hc [i]
          have hψs : tsupport (iterDeriv φ [i]) ⊆ U :=
            (tsupport_iterDeriv_subset' [i]).trans hsub
          -- `is` 阶恒等式用在 `∂ᵢφ` 上
          have e1 := hD_spec is his' (iterDeriv φ [i]) hψcd hψc hψs
          -- `i :: is` 阶恒等式用在 `φ` 上；左端与 `e1` 左端相同
          have e2 := hD_spec (i :: is) his φ hφ hc hsub
          rw [List.reverse_cons, iterDeriv_append_single] at e2
          -- 符号：`(-1)^{|i::is|} = -(-1)^{|is|}`
          have hsign : (-1 : ℝ) ^ (i :: is).length = -((-1 : ℝ) ^ is.length) := by
            rw [List.length_cons, pow_succ]
            ring
          have hne : (-1 : ℝ) ^ is.length ≠ 0 := pow_ne_zero _ (by norm_num)
          have key : (-1 : ℝ) ^ is.length *
                ∫ x, wkpByPartsRep p k U u hbpkeep is x * iterDeriv φ [i] x
              = (-1 : ℝ) ^ is.length *
                (-(∫ x, wkpByPartsRep p k U u hbpkeep (i :: is) x * φ x)) := by
            rw [hsign] at e2
            rw [← e1, e2]
            ring
          exact mul_left_cancel₀ hne key
    exact ⟨hLI, fun is his =>
      ⟨wkpByPartsRep p k U u hbpkeep is, hchain is his, hD_memLp is his⟩⟩

end LeanProject.PDE
