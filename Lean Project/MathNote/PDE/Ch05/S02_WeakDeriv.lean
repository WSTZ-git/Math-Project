import MathNote.PDE.WeakDeriv.WeakDerivOn
import MathNote.PDE.WeakDeriv.Ch05Def
import MathNote.PDE.WeakDeriv.LocalFundLemma
import MathNote.PDE.WeakDeriv.LocalLp

/-!
# 第 5 章 §2 Sobolev 空间（逐句忠实形式化）

对应 LaTeX：`LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/Chapter-05/section-02.tex`。
本文件按 `FIDELITY.md` 的七条硬约束：每个 `\begin{...}` 环境翻成一个 Lean 声明，
证明按笔记的分步一一对应。

## 环境清单

本文件承载 §2 的以下声明：`CompactContainedIn`、`MemTestFun`、`HasWeakDerivLoc`、
`variational_lemma`、`weakDerivLoc_unique`、`MemWkp`、`wkpLocRep`、`wkpLocNorm`；
其余环境分别在 `S02b`–`S02q`。逐环境的笔记 label ↔ Lean 声明对照（含行号与六条标准判定）
以 `Ch05/ENV_AUDIT.md` §2（v4）为权威来源，本文件不再手抄行号与状态。

## 载体约定

* 弱导数一律用**开集上的局部形式**（检验函数的支集含于 `U`）：
  `HasWeakDerivLoc u v α U` = `u, v ∈ L^1_loc(U)` + 笔记的积分恒等式
  （`Ch05Def.lean` 的 `HasWeakDerivByParts`）。**不使用**全空间的 `HasWeakDeriv`/`MemWkpOn`。
* `|α| = 1` 时它与 `extHasWeakDerivOn u v U i` 逐字一致（`hasWeakDerivLoc_one_iff`）。
* `W^{k,p}(U)` 用 `extMemWkpOnLoc`（逐多指标的**局部**弱导数 + `L^p` 归属），
  并额外要求 `u ∈ L^1_loc(U)`（笔记「由所有局部可和函数组成」）。
  它与笔记字面定义（逐多指标的一次分部积分恒等式 + `L^p` 归属）的**等价性**
  已在 `S02b_WkpByParts.lean` 补全（`memWkp_iff_memWkpByParts`）：
  迭代 ⟹ 积分恒等式已有；反方向见 `memWkp_iff_memWkpByParts`（对方向列表归纳，用
  `iterDeriv_append_single` 对齐两条恒等式，不需要混合偏导可交换）。

## 偏离清单

见文件末尾。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 环境 1：`definition`（LaTeX 行 10–21）：紧包含 `A ⊂⊂ B` -/

/-- **紧包含 `A ⊂⊂ B`**（LaTeX: `section-02.tex:10-21`）：
`\overline A` 是紧集且 `\overline A ⊆ B`。 -/
def CompactContainedIn (A B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCompact (closure A) ∧ closure A ⊆ B

/-- 定义展开（LaTeX: `section-02.tex:12-15`）。 -/
theorem compactContainedIn_iff (A B : Set (EuclideanSpace ℝ (Fin n))) :
    CompactContainedIn A B ↔ IsCompact (closure A) ∧ closure A ⊆ B := Iff.rfl

/-! ## 环境 3：`definition`（LaTeX 行 98–118）：检验函数与 `L^p_{\mathrm{loc}}`

笔记给出两个定义：

* 行 98–100：`C_c^\infty(U)`（支集含于 `U` 的无穷可微函数，「检验函数」）；
* 行 102–114：`L^p_{\mathrm{loc}}(U)`（对每个 `V ⊂⊂ U` 有 `u ∈ L^p(V)`），
  以及商空间 `L^p_{\mathrm{loc}}(U)/\sim`（`f ~ g ⟺ f = g` a.e.）的线性空间结构。

Lean：
* `MemTestFun U φ` = `ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U`；
* `MemLpLoc p U u` = 对每个紧集 `K ⊆ U` 有 `MemLp u p (volume.restrict K)`；
  「`V ⊂⊂ U`」与「`K` 紧、`K ⊆ U`」在此等价（`\overline V` 就是这样的 `K`）；
* `MemLloc U u` 是 `p = 1` 的 `LocallyIntegrableOn`（弱导数定义直接用它）。 -/

/-- **检验函数空间 `C_c^\infty(U)`**（LaTeX: `section-02.tex:98-100`）。 -/
def MemTestFun (U : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞)) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-! 局部 `L^p` 空间用 `WeakDeriv/LocalLp.lean` 的 `MemLpLoc`
（定义完全相同，只是参数顺序为 `IsCompact K → K ⊆ U`）。 -/

/-- **`L^1_{\mathrm{loc}}(U)`**：笔记弱导数定义所用的局部可积性（`p = 1`）。 -/
def MemLloc (U : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyIntegrableOn u U

/-- **`L^1_{\mathrm{loc}}` 与 `MemLpLoc 1` 一致**（LaTeX: `section-02.tex:102-107`
「对每个 `V ⊂⊂ U`，`u ∈ L^p(V)`」在 `p = 1` 时就是局部可积）。 -/
theorem memLloc_iff_memLpLoc_one {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemLloc U u ↔ MemLpLoc 1 U u := by
  have hlc : IsLocallyClosed U := ⟨U, Set.univ, hU, isClosed_univ, by simp⟩
  rw [MemLloc, MemLpLoc, locallyIntegrableOn_iff hlc]
  constructor
  · intro h K hK hKU
    exact memLp_one_iff_integrable.mpr (h K hKU hK)
  · intro h K hKU hK
    exact memLp_one_iff_integrable.mp (h K hK hKU)

/-! ## 环境 4：`proposition:整体可积与局部可积的关系`（LaTeX 行 119–189）

> 设 `U ⊆ ℝⁿ` 可测，`1 ≤ q ≤ p ≤ ∞`。则
> (1) `L^p(U) ⊆ L^p_{\mathrm{loc}}(U) ⊆ L^q_{\mathrm{loc}}(U)`；
> (2) 存在可测集 `U` 及 `f ∈ L^p_{\mathrm{loc}}(U)`，使 `f ∉ L^p(U)`。

Lean 复用 `WeakDeriv/LocalLp.lean` 的结果（其证明路线与笔记一致：
(1) 用 `restrict` 单调性与紧集上测度有限；`L^p ⊆ L^q` 用 `MemLp.mono_exponent`）。

⚠ (2) 的**见证函数不同**：笔记取 `U = ℝ`、`f(x) = x`（`∫_ℝ |x|^p = +∞`）；
Lean 取 `U = ℝⁿ`、`f ≡ 1`（`volume(ℝⁿ) = ∞`，`memLpLoc_not_memLp_const_one`）。
命题是存在性陈述，(2) 的陈述逐字对应，仅见证不同。 -/

/-- **命题 (1)**：`L^p(U) ⊆ L^p_{\mathrm{loc}}(U) ⊆ L^q_{\mathrm{loc}}(U)`（`q ≤ p`）
（LaTeX: `section-02.tex:122`，`\label{proposition:整体可积与局部可积的关系-1}`）。 -/
theorem memLp_subset_memLpLoc_subset' {p q : ℝ≥0∞} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hpq : q ≤ p)
    (h : MemLp u p (volume.restrict U)) : MemLpLoc q U u :=
  memLp_subset_memLpLoc_subset hpq h

/-- **命题 (2)**：存在可测集 `U` 与 `f ∈ L^p_{\mathrm{loc}}(U)` 使 `f ∉ L^p(U)`
（LaTeX: `section-02.tex:125`）。 -/
theorem exists_memLpLoc_not_memLp' [NeZero n] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
      MeasurableSet U ∧ MemLpLoc p U f ∧ ¬ MemLp f p (volume.restrict U) :=
  exists_memLpLoc_not_memLp hp0 hptop

/-! ## 环境 5：`definition:ch05-弱偏导数`（LaTeX 行 191–199）

> 设 `U` 非空开、`u,v ∈ L^1_{\mathrm{loc}}(U)`、`α` 多重指标。称 `v` 为 `u` 的 `α` 阶弱偏导数，
> 记 `D^α u = v`，只要对一切检验函数 `φ ∈ C_c^\infty(U)` 都有
> `∫_U u D^α φ = (-1)^{|α|} ∫_U v φ`（`\label{align:ch05-弱导数定义}`）。

Lean 用 `HasWeakDerivByParts u v α U`（`Ch05Def.lean`，其积分写成全空间积分 —— 因
`tsupport φ ⊆ U`，两者相同），再补上笔记明写的 `u, v ∈ L^1_{\mathrm{loc}}(U)`。

次序约定：`iterDeriv φ is` 的首元是**最外层**导数，而分部积分把「最外层被求导方向」与
「试验函数的最内层导数」配对，故笔记的 `D^α φ` 在 Lean 中写 `iterDeriv φ α.reverse`
（`|α| = 1` 时无差别；见 `Ch05Def.lean` 文件头的说明）。 -/

/-- **`α` 阶弱偏导数**（LaTeX: `section-02.tex:191-199`，`\label{definition:ch05-弱偏导数}`）。 -/
def HasWeakDerivLoc (u v : EuclideanSpace ℝ (Fin n) → ℝ) (α : MultiIndex n)
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  MemLloc U u ∧ MemLloc U v ∧ HasWeakDerivByParts u v α U

/-- 定义展开（LaTeX: `section-02.tex:196`，`\eqref{align:ch05-弱导数定义}`）。 -/
theorem hasWeakDerivLoc_iff {u v : EuclideanSpace ℝ (Fin n) → ℝ} {α : MultiIndex n}
    {U : Set (EuclideanSpace ℝ (Fin n))} :
    HasWeakDerivLoc u v α U ↔
      MemLloc U u ∧ MemLloc U v ∧
        ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
          tsupport φ ⊆ U →
            ∫ x, u x * iterDeriv φ α.reverse x = (-1 : ℝ) ^ α.length * ∫ x, v x * φ x :=
  Iff.rfl

/-- **`|α| = 1` 时与局部弱导数层 `extHasWeakDerivOn` 一致**。

这是「先证局部↔局部的关系再引用」的那条桥：`HasWeakDerivLoc`
（笔记的多指标分部积分形式）在 `α = [i]` 时与 `WeakDeriv/WeakDerivOn.lean` 的
`extHasWeakDerivOn u v U i`（单方向局部弱导数）逐字相同，
故后续 `W^{k,p}` 的局部弱导数是同一个谓词，而非全空间版本。 -/
theorem hasWeakDerivLoc_one_iff {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {i : Fin n} :
    HasWeakDerivLoc u v [i] U ↔ MemLloc U u ∧ MemLloc U v ∧ extHasWeakDerivOn u v U i := by
  rw [HasWeakDerivLoc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun φ hφ hc hsub => ?_⟩
    have h := h3 φ hφ hc hsub
    simpa only [List.reverse_cons, List.reverse_nil, List.nil_append, List.length_cons,
      List.length_nil, iterDeriv_cons, iterDeriv_nil, pow_one, pow_zero, Nat.zero_add,
      mul_one, neg_one_mul] using h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun φ hφ hc hsub => ?_⟩
    have h := h3 φ hφ hc hsub
    simpa only [List.reverse_cons, List.reverse_nil, List.nil_append, List.length_cons,
      List.length_nil, iterDeriv_cons, iterDeriv_nil, pow_one, pow_zero, Nat.zero_add,
      mul_one, neg_one_mul] using h

/-! ## 环境 6：`lemma:变分法基本原理`（LaTeX 行 223–394）

> 设 `U` 非空开、`w ∈ L^1_{\mathrm{loc}}(U)`。若对任意 `φ ∈ C_c^\infty(U)` 都有
> `∫_U w φ = 0`，则 `w(x) = 0` 对几乎处处的 `x ∈ U` 成立。

⚠ 证明路线见「偏离清单」B1：Lean 复用本工程已证的局部变分法基本引理
`ext_ae_eq_zero_of_forall_integral_mul_eq_zero`
（`WeakDeriv/LocalFundLemma.lean`），它的路线是「光滑截断 + 全空间基本引理 + 可数覆盖」，
而不是笔记的「内正则性 + 积分绝对连续性 + 外正则性 + 磨光截断」。两者的结论相同。 -/

/-- **变分法基本原理**（LaTeX: `section-02.tex:223-228`，`\label{lemma:变分法基本原理}`）。 -/
theorem variational_lemma {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemLloc U w)
    (h : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, MemTestFun U φ → ∫ x, w x * φ x = 0) :
    w =ᵐ[volume.restrict U] 0 :=
  ext_ae_eq_zero_of_forall_integral_mul_eq_zero hU hw
    (fun φ hφ hc hsub => h φ ⟨hφ, hc, hsub⟩)

/-! ## 环境 7：`lemma:ch05-弱导数唯一性`（LaTeX 行 396–409）

> 设 `U` 非空开。若 `u ∈ L^1_{\mathrm{loc}}(U)` 的 `α` 阶弱偏导数存在，
> 则在相差一个零测集的意义下唯一。

笔记的证明：设 `v, ṽ` 都满足定义，则对一切 `φ` 有 `∫ (v - ṽ) φ = 0`，
由变分法基本原理得 `v - ṽ = 0` a.e.。 -/

/-- **弱导数唯一性**（LaTeX: `section-02.tex:396`，`\label{lemma:ch05-弱导数唯一性}`）。

证明按笔记：作差 `v - ṽ`，对任意检验函数 `φ` 有 `∫ (v - ṽ)φ = 0`
（由两个弱导数恒等式相减），再用环境 6。 -/
theorem weakDerivLoc_unique {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {u v w : EuclideanSpace ℝ (Fin n) → ℝ} {α : MultiIndex n}
    (hv : HasWeakDerivLoc u v α U) (hw : HasWeakDerivLoc u w α U) :
    v =ᵐ[volume.restrict U] w := by
  -- ── 笔记第 400–408 行：`∫ (v - ṽ) φ = 0`
  have hsub : MemLloc U (fun x => v x - w x) := hv.2.1.sub hw.2.1
  have hdiff : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, (v x - w x) * φ x = 0 := by
    intro φ hφ hc hsub'
    have h1 := hv.2.2 φ hφ hc hsub'
    have h2 := hw.2.2 φ hφ hc hsub'
    have hIv : Integrable (fun x => v x * φ x) :=
      ext_integrable_mul_of_locallyIntegrableOn hv.2.1 hφ hc hsub'
    have hIw : Integrable (fun x => w x * φ x) :=
      ext_integrable_mul_of_locallyIntegrableOn hw.2.1 hφ hc hsub'
    have hpt : (fun x => (v x - w x) * φ x) = fun x => v x * φ x - w x * φ x := by
      funext x; ring
    rw [hpt, integral_sub hIv hIw]
    have hsign : ((-1 : ℝ) ^ α.length) ≠ 0 := pow_ne_zero _ (by norm_num)
    have heq : ((-1 : ℝ) ^ α.length) * ∫ x, v x * φ x
        = ((-1 : ℝ) ^ α.length) * ∫ x, w x * φ x := by rw [← h1, h2]
    exact sub_eq_zero.mpr (mul_left_cancel₀ hsign heq)
  -- ── 笔记第 408 行：由变分法基本原理得 `v - ṽ = 0` a.e.
  have hzero : (fun x => v x - w x) =ᵐ[volume.restrict U] 0 :=
    ext_ae_eq_zero_of_forall_integral_mul_eq_zero hU hsub hdiff
  filter_upwards [hzero] with x hx
  have hx' : v x - w x = 0 := hx
  linarith

/-! ## 环境 11：`definition:ch05-Wkp`（LaTeX 行 660–662）

> 固定正整数 `k` 与 `1 ≤ p ≤ ∞`，设 `U ⊆ ℝⁿ` 非空开。Sobolev 空间 `W^{k,p}(U)`
> 由所有局部可和函数 `u: U → ℝ` 组成，其中对每个 `|α| ≤ k`，`D^α u` 在弱意义下
> 存在且属于 `L^p(U)`。

Lean：`MemWkp p k U u := MemLloc U u ∧ extMemWkpOnLoc p k U u`。第二项是**开集上的局部**
弱导数层（`WeakDeriv/WeakDerivOn.lean`），第一项对应笔记的「局部可和」。 -/

/-- **Sobolev 空间 `W^{k,p}(U)`**（LaTeX: `section-02.tex:660-662`，`\label{definition:ch05-Wkp}`）。 -/
def MemWkp (p : ℝ≥0∞) (k : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLloc U u ∧ extMemWkpOnLoc p k U u

/-- 定义展开（LaTeX: `section-02.tex:661`）。 -/
theorem memWkp_iff {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemWkp p k U u ↔ MemLloc U u ∧ extMemWkpOnLoc p k U u := Iff.rfl

/-! ## 环境 12：`definition:ch05-Wkp范数`（LaTeX 行 667–688）

> `‖u‖_{W^{k,p}(U)} := (∑_{|α|≤k} ∫_U |D^α u|^p)^{1/p}`（`1 ≤ p < ∞`），
> `:= ∑_{|α|≤k} ess sup_U |D^α u|`（`p = ∞`）。

Lean 用 `eLpNorm`：`eLpNorm f p μ = (∫⁻ ‖f‖^p)^{1/p}`，故
* `p < ∞`：`(∑_{|α|≤k} (eLpNorm (D^αu) p μ)^{p})^{1/p}`，其中
  `(eLpNorm f p μ)^{p} = ∫⁻ ‖f‖^p`，正是笔记的被求和项；
* `p = ∞`：`∑_{|α|≤k} (eLpNorm (D^αu) ∞ μ)`，即 `ess sup`。

弱导数只在 a.e. 意义下确定，故用 `Classical.choose` 从 `MemWkp` 中取一组代表（`wkpLocRep`）；
这与笔记把 `W^{k,p}` 的元素视为 a.e. 等价类一致。 -/

/-- 从 `u ∈ W^{k,p}(U)` 中取 `D^α u` 的一个代表（LaTeX: `section-02.tex:672` 的被求和项）。 -/
noncomputable def wkpLocRep (p : ℝ≥0∞) (k : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (h : MemWkp p k U u) (α : MultiIndex n) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  if hα : α.length ≤ k then Classical.choose (h.2 α hα) else 0

/-- **`W^{k,p}` 范数**（LaTeX: `section-02.tex:667-675`，`\label{definition:ch05-Wkp范数}`）。

`p = ∞` 时是 `∑ ess sup`；`p < ∞` 时是 `(∑ (eLpNorm)^p)^{1/p}`。 -/
noncomputable def wkpLocNorm (p : ℝ≥0∞) (k : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (h : MemWkp p k U u) : ℝ :=
  if p = ⊤ then
    ∑ α ∈ (listsUpTo (n := n) k).attach,
      (eLpNorm (wkpLocRep p k U u h α.1) ⊤ (volume.restrict U)).toReal
  else
    (∑ α ∈ (listsUpTo (n := n) k).attach,
      (eLpNorm (wkpLocRep p k U u h α.1) p (volume.restrict U)).toReal ^ p.toReal)
      ^ (1 / p.toReal)

/-! ## 偏离清单（⚠ 项，逐条对应 `FIDELITY.md` 第四节）

### A. 陈述层（与笔记不逐字一致，但等价或为编码选择）

**A1. 环境 1（行 20）**：笔记「特别地，当 `B` 是开集时，`A ⊂⊂ B` 等价于 `\overline A` 紧、
`\overline A ⊆ B`（等价地 `dist(\overline A, B^c) > 0`）」中的**距离等价**未单独形式化。
*类型：证明缺口（C）*。`CompactContainedIn` 只编码了「紧 + 含于」；距离刻画
（`Metric.infDist (closure A) Bᶜ > 0`）可在 `IsCompact` + `IsClosed` 下用 mathlib 的距离引理补上；
本文件未给出这一距离刻画，`CompactContainedIn` 只采用「紧 + 含于」的编码。

**A2. 环境 3（行 109–113）**：笔记在 `L^p_{\mathrm{loc}}(U)` 上定义了 a.e. 等价关系 `~`，
并把商空间仍记作 `L^p_{\mathrm{loc}}(U)`。Lean 未构造商空间：`MemLpLoc p U u` 是关于函数的谓词，
`HasWeakDerivLoc`/`MemWkp` 的「相等」一律写成 `u =ᵐ[volume.restrict U] v`
（如 `weakDerivLoc_unique`）。*类型：编码选择*，与笔记「把 a.e. 相等的函数视为同一个元素」一致。

**A3. 环境 5 的次序约定**：笔记写 `∫_U u D^α φ`。Lean 的 `iterDeriv φ is` 以 `is` 的
**首元为最外层**导数，而分部积分把「最外层被求导方向」与试验函数的最内层导数配对，
故 `HasWeakDerivByParts` 用 `iterDeriv φ α.reverse`。`|α| = 1` 时无差别
（`hasWeakDerivLoc_one_iff`）。对一般 `α`，两种次序的等价需要对光滑试验函数用
Clairaut 定理（混合偏导可交换）；本工程未证该定理，故不作此声明。
*类型：编码选择*（`Ch05Def.lean` 文件头已论证）。

**A4. 环境 11 的载体**：笔记的 `W^{k,p}(U)` 用「一次分部积分」的 `D^α u`（多重指标）。
Lean 用 `extMemWkpOnLoc`（**迭代**的局部弱导数 `extHasWeakDerivMultiOn` + `L^p` 归属）。
两者在 `|α| = 1` 时一致（`hasWeakDerivLoc_one_iff`），一般 `α` 时由
`extHasWeakDerivMultiOn.integral_byParts`（`Ch05Def.lean`）可知迭代形式蕴含笔记的积分恒等式；
反之（笔记形式 ⟹ 迭代形式）由 `S02b_WkpByParts.lean` 的 `memWkp_iff_memWkpByParts` 补上，两者已是同一个谓词。*类型：编码选择*。

**A5. 环境 12 的范数**：`wkpLocNorm` 取 `ℝ` 值并用 `ENNReal.toReal`；`p < ∞` 时
`(eLpNorm f p μ).toReal ^ p.toReal` 只与 `∫⁻ ‖f‖^p` 在 `f` 有界可测时一致，
一般情形 `eLpNorm f p μ ^ p` 与 `∫⁻ ‖f‖^p` 的换算是 `eLpNorm` 的定义本身（mathlib 中
`eLpNorm` 就是 `(∫⁻ ‖f‖^p)^{1/p}` 的 `ℝ≥0∞` 版本），故该式与笔记相同；但 `p = ∞` 分支
用 `eLpNorm ⊤ = ess sup` 表示，`1/p.toReal` 在 `p = ⊤` 时未定义（已用 `if` 分情形）。
*类型：编码选择*。

### B. 证明路线替换（结论已证，但用的不是笔记字面上的那一步）

**B1. 环境 6（行 230–393）**：笔记用「内正则性 + 积分绝对连续性 + 外正则性 + 磨光截断
`φ = η_ε * χ_V`」构造试验函数。Lean 复用 `WeakDeriv/LocalFundLemma.lean` 的
`ext_ae_eq_zero_of_forall_integral_mul_eq_zero`，其路线是「光滑单位分解截断 + 全空间
变分法基本引理（`Uniqueness.lean`）+ 第二可数性的可数子覆盖」。结论相同
（`w = 0` a.e. 于 `U`），但用的是截断函数而非磨光核。*类型：路线替换*。

**B2. 环境 4 (2)（行 162–185）**：笔记的反例是 `U = ℝ`、`f(x) = x`；Lean 复用
`LocalLp.lean` 的 `memLpLoc_not_memLp_const_one`，取 `U = ℝⁿ`、`f ≡ 1`
（`volume(ℝⁿ) = ⊤`）。命题 (2) 是存在性陈述，陈述逐字对应，仅见证函数不同。
*类型：路线替换（见证不同）*。

### C. 已补完的缺口与其余登记

**C1. 环境完成情况。** 具体见 `S02b`–`S02j` 各文件：

| 环境 | 状态 |
|---|---|
| 2 `proposition:紧集的相对紧开邻域` | **完成**（`S02c_RelOpen.lean`，按笔记的 `δ`、`U = thickening (δ/2) B`、`U̅ ⊆ cthickening δ B ⊆ A`） |
| 8 `proposition:ch05-连续弱导数` | **完成**（`S02d_ContinuousWeak.lean`：磨光 + FTC 得线段公式、逐点 `HasFDerivAt`、`ContDiffOn ℝ 1`；命题现位于 `section-04.tex`） |
| 9 `example:ch05-弱导例1` | **完成**（`S02e_WeakExamples.lean`，一维载体 + 笔记的逐段分部积分） |
| 10 `example:ch05-弱导例2` | **完成**（`S02e_WeakExamples.lean`，磨光测试函数 + 控制收敛） |
| 13 `theorem:ch05-弱导数性质` | **完成**（(1)(2)(3) 在 `S02g`；(4) Leibniz 在 `S02i`） |
| 14 `example:ch05-径向奇异` | **完成**（充分性 `S02h`；必要性 `S02j`，含 `p = ∞`） |
| 15 `example:ch05-稠密点奇异` | **完成**（`S02f_DensePole.lean`；证明用 `Ch05DensePoleSeries.lean` 中按笔记五步走的形式化） |

**C2. 环境 12 的其余内容**：笔记在同一环境里还定义了
(1) `u_m → u` 于 `W^{k,p}(U)`（`lim ‖u_m - u‖ = 0`）、(2) `u_m → u` 于 `W^{k,p}_{\mathrm{loc}}(U)`、
`W^{k,p}_0(U)`（`C_c^\infty(U)` 在 `W^{k,p}` 中的闭包）、`H^k(U) = W^{k,2}(U)`、`H^k_0(U) = W^{k,2}_0(U)`。
本文件给出的是 `wkpLocNorm` 本身（`ENV_AUDIT.md` §2 #20）；`W^{k,p}_0` 的载体是
`WeakDeriv/SobolevBasic.lean` 的 `MemWkp0On`（全空间 `MemWkpOn`），`H^k`、`H^k_0` 的载体是
`S02p_HkHilbert.lean` 的 `hkSub`／`hkZeroSub`（射流实现），与本节 `MemWkp` 的局部载体不同
（见偏离 A4）；本节不另设「收敛」谓词。

**C3.（已补完）环境 8 的「特别地」部分**：各 `D_i v` 都存在且连续 ⟹ `v ∈ C¹(U)`。
见 `S02d_ContinuousWeak.lean` 的 `hasFDerivAt_of_hasWeakDerivLoc`、
`contDiffOn_one_of_hasWeakDerivLoc`。

**C4.（已补完）环境 13 (4) Leibniz 公式**：`D^α(ζu) = Σ_{β≤α} C(α,β) D^βζ D^{α-β}u`。
见 `S02i_ProductLeibniz.lean`：一般开集上的局部乘积法则 `extHasWeakDerivOn.mul`、
局部多指标 Leibniz `extHasWeakDerivMultiOn_leib`、`MemLp` 归属 `memLp_leib`，
主定理 `weakDeriv_property_four`。

**C5.（已补完）环境 14 的必要性**：断言
`u = |x|^{-α} ∈ W^{1,p}(B⁰(0,1)) ⟺ 1 ≤ p < n 且 0 < α < (n-p)/p`。
见 `S02j_RadialNecessity.lean`：非径向权 `|x_i|^p ‖x‖^{-(α+2)p}` 的发散用
伸缩球 `(1/2)^k • B(z,1/8)` 计算（避开只覆盖径向函数的极坐标公式），
`p = ∞` 分支化归到 `p = n`，完整充要条件为 `example_ch05_radial_singular_iff`。

## 状态汇总

逐环境状态以 `Ch05/ENV_AUDIT.md` §2 为权威来源（v4：§2 的 23 个实质环境全部满足六条）。
本文件登记的偏差与缺口为下文的 A1、A2、A3、A4、A5、B1、B2、C1、C2。

## 笔记问题备忘（已修订）

**环境 8（`proposition:ch05-连续弱导数`，现位于 `section-04.tex`）的证明路线**：早期版本
在「弱导数 + 连续性 ⟹ 线段公式」处直接使用微积分基本定理，属跳步（此时只知 `v` 连续、
`D_i v` 是弱意义下的一阶偏导数，`v` 沿 `x_i` 方向的经典可微性未证）。修订后的笔记改为
「磨光 + FTC」路线，本文件的形式化与之一致；线段公式本身由 `Tools/LineIntegral.lean` 的
`lineIntegral_sub_eq_integral_of_hasWeakDeriv'` 给出（先截断成紧支撑、升为全空间弱导数，
再用 Fubini 与一维变分引理）。

-/

end LeanProject.PDE
