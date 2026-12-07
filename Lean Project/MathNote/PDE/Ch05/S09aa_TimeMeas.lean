import MathNote.PDE.Ch05.S09t_IIfin
import MathNote.PDE.Ch05.S09z_OpDone
import MathNote.PDE.Tools.LpValuedMeasurable
import MathNote.PDE.TimeCalculus.HmSpace

/-!
# 第 5 章 §9 定理 4：`hWtime` / `hVtime` 的消去（时间方向类强可测性与 `L²` 归属）

对应 LaTeX：`contents/Chapter-05/section-09.tex`，`theorem:ch05-更好空间映射`
（L349–431），`\textbf{Step 1}`（L366–379）。

## 一、这一环要补什么

`S09t_IIfin.theorem4_ii` 的签名里有两条假设

```text
(hWtime : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s)))
(hVtime : ∀ α, α.length ≤ m → MemLpTime 2 T (fun s => h1ZeroLpVol (V α s)))
```

`MemLpTime = MemLp _ 2 (volume.restrict (Ioo 0 T))`，而 `MemLp` 拆成两半：

* **类强可测性**：`t ↦ [W γ t]` 在 `L²(ℝⁿ)` 中强可测；
* **范数可积性**：`∫₀^T ‖[W γ t]‖² < ∞`。

本文件把这两半都从**输入侧**推出：输入是「每个时刻 `t` 的射流族 `J t`」，
只要每个阶 `β` 的类曲线 `t ↦ [J t β]` 在 `L²(U)` 中强可测且属于 `L²(0,T;L²(U))`
（即 Evans 的 `u ∈ L²(0,T;H^q(U))` 在射流层面的编码），就得到输出侧同样两条。

## 二、路线（与笔记 L370 的对应）

笔记 L370 原文：

```text
又 E 在 H² 尺度上连续，把强可测的 t↦u(t) 送成强可测的 t↦ū(t)，故 ū ∈ L²(0,T;H²(V))。
```

本文件按阶拆开，逐 `γ` 落实这句话：

1. **射流元组**：把输入射流族打包成 `ℓ²` 乘积空间
   `ExtJetHilb D q = PiLp 2 (fun _ : ↥(listsUpTo q) => L²(D.U))` 的元素
   `t ↦ (⟦D^β u(t)⟧)_{|β|≤q}`；逐坐标强可测推出元组强可测
   （`extJetTuple_aestronglyMeasurable`），逐坐标 `L²(0,T)` 推出元组 `MemLpTime`
   （`memLpTime_extJetTuple`）。这就是「输入侧」。
2. **算子层**：笔记的「`E` 在 `H^q` 尺度上连续」按阶拆成
   「`γ` 阶输出导数类是输入射流元组的一个**固定连续线性像**」
   （`ExtJetL2Layer`，一个 `ContinuousLinearMap`，与 `t`、`u`、`J` 无关）。
   这一步就是 `S09v` §五 记的缺口：逐点算子层（`S09z.extOpJet_eq_clm_full`）
   加上 `L²` 尺度的范数界。本文件把它作为**显式接口**（`ExtJetL2Layer`）保留，
   并证明：接口一旦给出，两条 `MemLpTime` 立即成立（`memLpTime_extOutDerivClass`、
   `extWcurve_memLpTime`、`extVcurve_memLpTime`）。
3. **输出侧**：由第 1、2 步得 `t ↦ [D^γ(Eu)(t)]` 强可测且 `L²(0,T)` 可积，即
   `MemLpTime`。
4. **`theorem4_ii'`**：用 `hWtime`/`hVtime` 的**推出形式**替换 `theorem4_ii` 的两条假设；
   旧的 `theorem4_ii` 原样保留。

## 三、与「笔记新增引理」的关系（`AGENTS.md` §2.5.5）

本文件对应 `NOTES_ISSUES.md` 第 36 条（`ū ∈ L²(0,T;H²(V))` 的可测性未验证）
与第 35、37 条的可测性侧；它给出的 LaTeX 表述是「定理 4 之前」的三条引理
（`lemma:ch05-代表元规范化`、`lemma:ch05-Wkp-ae不变`、`lemma:ch05-Bochner乘积可测`，`section-09.tex` 第 505、469、393 行）。

## 四、诚实的缺口声明

`ExtJetL2Layer` 本身**未**在本文件中证出。两条理由：

* 逐点算子层 `S09z.extOpJet_eq_clm_full` 的 `T` 是 `JetFam n`（**逐点收敛**
  拓扑）上的连续线性映射，它的连续性**不**推出它在 `L²` 等价类上有界
  （对固定 `x`，`T J x` 只依赖有限个点上的有限个坐标，且这些点随 `x` 变化）；
  要得到 `L²` 尺度的算子，必须把四层（反射、Leibniz、复合、截断）
  各自装成 `Lp →L Lp` 的算子，或证明射流子模 `extInSub` 在 `ℓ²` 乘积空间中闭；
* `V` 侧还需「`E` 把 `H^m(U)` 送到 `H^m(ℝⁿ)`」（库中只有 `m+2` 阶版本
  `extOp_memWkpOn_uniform_succ`），本文件将它写成显式假设 `hVext`。

`theorem4_ii'` 的假设里出现的是这两条接口，**不是** `hWtime`/`hVtime`。
-/

set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace ch05s09

open otherSpaces

/-! ## 0. 工具：有限和的 `MemLp` -/

/-- 有限个 `MemLp` 函数之和仍 `MemLp`。 -/
theorem memLp_finset_sum' {α ι X : Type*} [MeasurableSpace α] [NormedAddCommGroup X]
    {μ : Measure α} (s : Finset ι) {f : ι → α → X} (h : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun t => ∑ i ∈ s, f i t) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- `√(∑ aᵢ²) ≤ ∑ aᵢ`（`aᵢ ≥ 0`）。 -/
theorem real_sqrt_sum_sq_le_sum {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Real.sqrt (∑ i, a i ^ 2) ≤ ∑ i, a i := by
  calc Real.sqrt (∑ i, a i ^ 2) ≤ Real.sqrt ((∑ i, a i) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => ha i))
    _ = ∑ i, a i := Real.sqrt_sq (Finset.sum_nonneg fun i _ => ha i)

/-! ## 1. 射流元组：`ℓ²` 乘积空间、强可测性与 `MemLpTime` -/

section Tuple

variable [NeZero n] {M : ℕ} (D : ExtOpData (n := n) M) (q : ℕ)

/-- **输入射流元组所在的 `ℓ²` 乘积空间** `∏_{|β|≤q} L²(D.U)`，
索引集与 `wkpENormLoc 2 q D.U` 的求和索引集一致。 -/
abbrev ExtJetHilb : Type := PiLp 2 (fun _ : ↥(listsUpTo (n := n) q) => L2 D.U)

/-- **输入射流打包成元组**：`J ↦ (⟦J.jet β⟧)_{|β|≤q}`。 -/
noncomputable def extJetTuple {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (J : ExtWkpJet (2 : ℝ≥0∞) q D.U u) : ExtJetHilb D q :=
  WithLp.toLp 2 (fun α : ↥(listsUpTo (n := n) q) => h1ZeroLp D.U (J.jet α.1))

/-- 元组的坐标就是该阶射流的 `L²` 类。 -/
@[simp]
theorem extJetTuple_apply {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (J : ExtWkpJet (2 : ℝ≥0∞) q D.U u) (α : ↥(listsUpTo (n := n) q)) :
    (extJetTuple D q J).ofLp α = h1ZeroLp D.U (J.jet α.1) := by
  simp [extJetTuple]

/-- 元组的 `ℓ²` 范数不超过各坐标范数之和。 -/
theorem extJetHilb_norm_le_sum (x : ExtJetHilb D q) :
    ‖x‖ ≤ ∑ α : ↥(listsUpTo (n := n) q), ‖x.ofLp α‖ := by
  have h1 : ‖x‖ = Real.sqrt (∑ α : ↥(listsUpTo (n := n) q), ‖x.ofLp α‖ ^ 2) :=
    PiLp.norm_eq_of_L2 x
  rw [h1]
  exact real_sqrt_sum_sq_le_sum (fun α => ‖x.ofLp α‖) (fun α => norm_nonneg _)

/-- **逐坐标强可测 ⟹ 元组强可测**（`ℓ²` 乘积的 `SimpleFunc` 逼近，
见 `Tools/LpValuedMeasurable.lpv_piLp_aestronglyMeasurable`）。 -/
theorem extJetTuple_aestronglyMeasurable {μ : Measure ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (J : (t : ℝ) → ExtWkpJet (2 : ℝ≥0∞) q D.U (v t))
    (hmeas : ∀ β : ↥(listsUpTo (n := n) q),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((J t).jet β.1)) μ) :
    AEStronglyMeasurable (fun t => extJetTuple D q (J t)) μ := by
  have h := lpv_piLp_aestronglyMeasurable
    (μ := μ) (X := fun _ : ↥(listsUpTo (n := n) q) => L2 D.U)
    (f := fun α t => h1ZeroLp D.U ((J t).jet α.1)) hmeas
  simpa only [extJetTuple] using h

/-- **逐坐标 `MemLpTime` ⟹ 元组 `MemLpTime`**。

范数界用 `‖x‖ ≤ ∑_α ‖x_α‖`（`extJetHilb_norm_le_sum`），
右端是有限个 `MemLp` 函数之和。 -/
theorem memLpTime_extJetTuple {T : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (J : (t : ℝ) → ExtWkpJet (2 : ℝ≥0∞) q D.U (v t))
    (hmeas : ∀ β : ↥(listsUpTo (n := n) q),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((J t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLp : ∀ β : ↥(listsUpTo (n := n) q),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((J t).jet β.1))) :
    MemLpTime 2 T (fun t => extJetTuple D q (J t)) := by
  have hAESM : AEStronglyMeasurable (fun t => extJetTuple D q (J t))
      (volume.restrict (Set.Ioo 0 T)) := extJetTuple_aestronglyMeasurable D q J hmeas
  have hsum : MemLp (fun t => ∑ α : ↥(listsUpTo (n := n) q), ‖(extJetTuple D q (J t)).ofLp α‖) 2
      (volume.restrict (Set.Ioo 0 T)) :=
    memLp_finset_sum' (s := Finset.univ) (fun α _ => (hLp α).norm)
  refine lt_of_le_of_lt (eLpNorm_mono_ae_real hAESM ?_) hsum.eLpNorm_lt_top
  exact Filter.Eventually.of_forall fun t => extJetHilb_norm_le_sum D q (extJetTuple D q (J t))

end Tuple


/-! ## 2. `L²` 尺度的算子层（显式接口）与输出侧的 `MemLpTime` -/

section Operator

variable [NeZero n] {M : ℕ} (D : ExtOpData (n := n) M) (q : ℕ)

/-- 输出侧的 `L²(ℝⁿ)`。 -/
local notation "L2out" => Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-- **`γ` 阶输出导数类**：`u ↦ ⟦D^γ(Eu)⟧`（代表取 `hmzDerivRep`，`|γ| ≤ q`）。 -/
noncomputable def extOutDerivClass (γ : ↥(listsUpTo (n := n) q))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : L2out :=
  h1ZeroLpVol (hmzDerivRep Set.univ q (fun _ => D.op u) γ 0)

/-- **`L²` 尺度的算子层（缺口）**：存在与 `u`、`J`、`t` 都无关的连续线性映射 `Φ`，
使每个输入射流 `J : ExtWkpJet 2 q D.U u` 的 `γ` 阶输出导数类都是 `Φ` 作用在
射流元组上的像。

这就是笔记 L370「`E` 在 `H²` 尺度上连续」的逐阶 `L²` 形式：`S09z.extOpJet_eq_clm_full`
给的是**逐点**（`JetFam n →L (ℝⁿ → ℝ)`）形式，本接口要求它下降到 `L²` 等价类上
（即 `Lp →L Lp` 的范数界）。 -/
def ExtJetL2Layer (γ : ↥(listsUpTo (n := n) q)) : Prop :=
  ∃ Φ : ExtJetHilb D q →L[ℝ] L2out,
    ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (J : ExtWkpJet (2 : ℝ≥0∞) q D.U u),
      Φ (extJetTuple D q J) = extOutDerivClass (D := D) (q := q) γ u

/-- **输出侧类强可测**：接口 `ExtJetL2Layer` + 输入逐坐标强可测。 -/
theorem aesm_extOutDerivClass {μ : Measure ℝ} {γ : ↥(listsUpTo (n := n) q)}
    (hΦ : ExtJetL2Layer (D := D) (q := q) γ)
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (J : (t : ℝ) → ExtWkpJet (2 : ℝ≥0∞) q D.U (v t))
    (hmeas : ∀ β : ↥(listsUpTo (n := n) q),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((J t).jet β.1)) μ) :
    AEStronglyMeasurable (fun t => extOutDerivClass (D := D) (q := q) γ (v t)) μ := by
  obtain ⟨Φ, hΦ⟩ := hΦ
  have h1 : AEStronglyMeasurable (fun t => Φ (extJetTuple D q (J t))) μ :=
    Φ.continuous.comp_aestronglyMeasurable (extJetTuple_aestronglyMeasurable D q J hmeas)
  refine h1.congr (Filter.Eventually.of_forall fun t => ?_)
  exact hΦ (v t) (J t)

/-- **输出侧 `MemLpTime`**：接口 + 输入的逐坐标 `MemLpTime` ⟹
`t ↦ ⟦D^γ(Eu)(t)⟧` 属于 `L²(0,T;L²(ℝⁿ))`。

范数界：`‖Φ F‖ ≤ ‖Φ‖‖F‖ ≤ ‖Φ‖ ∑_β ‖F_β‖`（`extJetHilb_norm_le_sum`）。 -/
theorem memLpTime_extOutDerivClass {T : ℝ} {γ : ↥(listsUpTo (n := n) q)}
    (hΦ : ExtJetL2Layer (D := D) (q := q) γ)
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (J : (t : ℝ) → ExtWkpJet (2 : ℝ≥0∞) q D.U (v t))
    (hmeas : ∀ β : ↥(listsUpTo (n := n) q),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((J t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLp : ∀ β : ↥(listsUpTo (n := n) q),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((J t).jet β.1))) :
    MemLpTime 2 T (fun t => extOutDerivClass (D := D) (q := q) γ (v t)) := by
  obtain ⟨Φ, hΦ⟩ := hΦ
  have hAESM := aesm_extOutDerivClass D q ⟨Φ, hΦ⟩ J hmeas
  have hsum : MemLp (fun t => ∑ β : ↥(listsUpTo (n := n) q),
      ‖h1ZeroLp D.U ((J t).jet β.1)‖) 2 (volume.restrict (Set.Ioo 0 T)) :=
    memLp_finset_sum' (s := Finset.univ) (fun β _ => (hLp β).norm)
  have hdom : MemLp (fun t => ‖Φ‖ * ∑ β : ↥(listsUpTo (n := n) q),
      ‖h1ZeroLp D.U ((J t).jet β.1)‖) 2 (volume.restrict (Set.Ioo 0 T)) :=
    hsum.const_mul ‖Φ‖
  refine lt_of_le_of_lt (eLpNorm_mono_ae_real hAESM
    (Filter.Eventually.of_forall fun t => ?_)) hdom.eLpNorm_lt_top
  calc ‖extOutDerivClass (D := D) (q := q) γ (v t)‖
      = ‖Φ (extJetTuple D q (J t))‖ := by rw [hΦ (v t) (J t)]
    _ ≤ ‖Φ‖ * ‖extJetTuple D q (J t)‖ := Φ.le_opNorm _
    _ ≤ ‖Φ‖ * ∑ β : ↥(listsUpTo (n := n) q), ‖(extJetTuple D q (J t)).ofLp β‖ := by
        exact mul_le_mul_of_nonneg_left (extJetHilb_norm_le_sum D q _) (norm_nonneg _)
    _ = ‖Φ‖ * ∑ β : ↥(listsUpTo (n := n) q), ‖h1ZeroLp D.U ((J t).jet β.1)‖ := by
        simp only [extJetTuple_apply]

end Operator


/-- `h1ZeroLpVol 0 = 0`。 -/
theorem h1ZeroLpVol_zero :
    h1ZeroLpVol (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by
  have h : MemLp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := MemLp.zero
  rw [h1ZeroLpVol_eq_toLp h]
  exact MemLp.toLp_zero h

/-! ## 3. 两条时间曲线与 `hWtime` / `hVtime` 的推出 -/

section Main

variable [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m+1))

/-- **`W` 曲线**：`W γ t = D^γ(Eu)(t)` 的弱导数代表（`|γ| ≤ m+2`；更长的重指标取 `0`）。

取 `0` 是为了让 `W` 成为**全函数**（`theorem4_ii` 的 `hWtime` 量化于一切 `γ`），
而 `MemLpTime` 对恒零曲线自动成立。`theorem4_ii` 的证明只用到 `|γ| ≤ m+2` 的层。 -/
noncomputable def extWcurve (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (γ : MultiIndex n)
    (t : ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  if h : γ.length ≤ m + 1 + 1 then
    hmzDerivRep Set.univ (m + 1 + 1) (fun _ => D.op (u t)) ⟨γ, mem_listsUpTo.mpr h⟩ 0
  else 0

/-- **`V` 曲线**：`V α t = D^α(Eu')(t)` 的弱导数代表（`|α| ≤ m`；更长的重指标取 `0`）。 -/
noncomputable def extVcurve (v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (α : MultiIndex n)
    (t : ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  if h : α.length ≤ m then
    hmzDerivRep Set.univ m (fun _ => D.op (v t)) ⟨α, mem_listsUpTo.mpr h⟩ 0
  else 0

/-- 短重指标处 `extWcurve` 就是 `extOutDerivClass`。 -/
theorem extWcurve_eq_class {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {γ : MultiIndex n}
    (h : γ.length ≤ m + 1 + 1) (t : ℝ) :
    extWcurve D u γ t
      = hmzDerivRep Set.univ (m + 1 + 1) (fun _ => D.op (u t)) ⟨γ, mem_listsUpTo.mpr h⟩ 0 := by
  simp only [extWcurve, dite_eq_left h]

/-- 短重指标处 `extVcurve` 就是 `extOutDerivClass`。 -/
theorem extVcurve_eq_class {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {α : MultiIndex n}
    (h : α.length ≤ m) (t : ℝ) :
    extVcurve D v α t
      = hmzDerivRep Set.univ m (fun _ => D.op (v t)) ⟨α, mem_listsUpTo.mpr h⟩ 0 := by
  simp only [extVcurve, dite_eq_left h]

omit [NeZero n] in
/-- `hmzDerivRep` 与 finset 成员性证明的选取无关（`Prop` 证明无关性）。 -/
theorem hmzDerivRep_subtype_irrel {q : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (γ : MultiIndex n)
    (h1 h2 : γ.length ≤ q) (t : ℝ) :
    hmzDerivRep Ω q u ⟨γ, mem_listsUpTo.mpr h1⟩ t
      = hmzDerivRep Ω q u ⟨γ, mem_listsUpTo.mpr h2⟩ t := by
  have : (⟨γ, mem_listsUpTo.mpr h1⟩ : ↥(listsUpTo (n := n) q))
      = ⟨γ, mem_listsUpTo.mpr h2⟩ := Subtype.ext rfl
  rw [this]

/-- **`W` 的逐时刻 `L²` 成员性**（`hWmem` 的推出）。 -/
theorem extWcurve_memLp (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet (2 : ℝ≥0∞) (m + 1 + 1) D.U (u t)) :
    ∀ (γ : MultiIndex n) (t : ℝ), MemLp (extWcurve D u γ t) 2 volume := by
  obtain ⟨C, hC0, hC⟩ := extOp_memWkpOn_uniform_succ (n := n) (m := m) D hUb hC1
  intro γ t
  by_cases h : γ.length ≤ m + 1 + 1
  · rw [extWcurve_eq_class D h t]
    have hloc : extMemWkpOnLoc 2 (m + 1 + 1) D.U (u t) :=
      (Ju t).extMemWkpOnLoc
    have hM := (hC (u t) hloc).choose
    have hmem : MemHkOn (m + 1 + 1) Set.univ ((fun _ => D.op (u t)) 0) := hM
    have := memLp_hmzDerivRep (Ω := Set.univ) (m := m + 1 + 1)
      (u := fun _ => D.op (u t)) ⟨γ, mem_listsUpTo.mpr h⟩ (t := 0) hmem
    simpa only [Measure.restrict_univ] using this
  · rw [show extWcurve D u γ t = 0 from by simp only [extWcurve, dite_eq_right h]]
    simp

/-- **`V` 的逐时刻 `L²` 成员性**（`hVmem` 的推出）。

需要「`E` 把 `H^m(U)` 送到 `H^m(ℝⁿ)`」在下界阶的成员性 `hVext`
（库中只有 `m+2` 阶版本 `extOp_memWkpOn_uniform_succ`）。 -/
theorem extVcurve_memLp {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hVext : ∀ t, MemWkpOn 2 m Set.univ (D.op (v t))) :
    ∀ (α : MultiIndex n) (t : ℝ), MemLp (extVcurve D v α t) 2 volume := by
  intro α t
  by_cases h : α.length ≤ m
  · rw [extVcurve_eq_class D h t]
    have := memLp_hmzDerivRep (Ω := Set.univ) (m := m)
      (u := fun _ => D.op (v t)) ⟨α, mem_listsUpTo.mpr h⟩ (t := 0) (hVext t)
    simpa only [Measure.restrict_univ] using this
  · rw [show extVcurve D v α t = 0 from by simp only [extVcurve, dite_eq_right h]]
    simp

/-- **`hWtime` 的推出**：`ExtJetL2Layer`（`q = m+2`）+ 输入射流的逐坐标 `MemLpTime`。 -/
theorem extWcurve_memLpTime {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet (2 : ℝ≥0∞) (m + 1 + 1) D.U (u t))
    (hmeas : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Ju t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLp : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Ju t).jet β.1)))
    (hΦ : ∀ γ : ↥(listsUpTo (n := n) (m + 1 + 1)), ExtJetL2Layer (D := D) (q := m + 1 + 1) γ) :
    ∀ γ : MultiIndex n, MemLpTime 2 T (fun s => h1ZeroLpVol (extWcurve D u γ s)) := by
  intro γ
  by_cases h : γ.length ≤ m + 1 + 1
  · have hfun : (fun s => h1ZeroLpVol (extWcurve D u γ s))
        = fun s => extOutDerivClass (D := D) (q := m + 1 + 1)
            ⟨γ, mem_listsUpTo.mpr h⟩ (u s) := by
      funext s
      rw [extWcurve_eq_class D h s]
      rfl
    rw [hfun]
    exact memLpTime_extOutDerivClass (q := m + 1 + 1) (D := D)
      (hΦ ⟨γ, mem_listsUpTo.mpr h⟩) Ju hmeas hLp
  · have hzero : (fun s => h1ZeroLpVol (extWcurve D u γ s)) = fun _ => (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
      funext s
      rw [show extWcurve D u γ s = 0 from by simp only [extWcurve, dite_eq_right h]]
      exact h1ZeroLpVol_zero
    rw [hzero]
    exact MemLp.zero (p := (2 : ℝ≥0∞)) (μ := (volume : Measure ℝ).restrict (Set.Ioo 0 T))

/-- **`hVtime` 的推出**：`ExtJetL2Layer`（`q = m`）+ 输入射流的逐坐标 `MemLpTime`。 -/
theorem extVcurve_memLpTime {T : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (Jv : (t : ℝ) → ExtWkpJet (2 : ℝ≥0∞) m D.U (v t))
    (hmeas : ∀ β : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Jv t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLp : ∀ β : ↥(listsUpTo (n := n) m),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Jv t).jet β.1)))
    (hΦ : ∀ α : ↥(listsUpTo (n := n) m), ExtJetL2Layer (D := D) (q := m) α) :
    ∀ α : MultiIndex n, α.length ≤ m →
      MemLpTime 2 T (fun s => h1ZeroLpVol (extVcurve D v α s)) := by
  intro α hα
  have hfun : (fun s => h1ZeroLpVol (extVcurve D v α s))
      = fun s => extOutDerivClass (D := D) (q := m)
          ⟨α, mem_listsUpTo.mpr hα⟩ (v s) := by
    funext s
    rw [extVcurve_eq_class D hα s]
    rfl
  rw [hfun]
  exact memLpTime_extOutDerivClass (q := m) (D := D) (hΦ ⟨α, mem_listsUpTo.mpr hα⟩) Jv hmeas hLp

/-- **定理 4 (ii)，`hWtime`/`hVtime` 已从假设中删除**（`theorem4_ii'`）。

与 `S09t_IIfin.theorem4_ii` 相比：

* 两条时间假设 `hWtime`、`hVtime` **不再出现**；它们由
  （i）输入射流族 `Ju`（`|β| ≤ m+2`）、`Jv`（`|β| ≤ m`）的逐坐标
  `AEStronglyMeasurable` 与 `MemLpTime`，
  （ii）`L²` 尺度算子层 `hΦW`、`hΦV`（`ExtJetL2Layer`），
  （iii）`E` 在下界阶的成员性 `hVext`（`E : H^m(U) → H^m(ℝⁿ)`）
  推出（`extWcurve_memLpTime`、`extVcurve_memLpTime`）；
* `hWmem`、`hVmem` 也不再出现（`extWcurve_memLp`、`extVcurve_memLp`）；
* 结论与 `theorem4_ii` 逐字相同。

`hcont`/`hdW`/`hderiv`/`hder0` 是对 `extWcurve D u`、`extVcurve D v` 的
Step 2 接口条件（与旧签名中的同名假设一一对应）。 -/
theorem theorem4_ii' (hT : 0 < T) {m : ℕ}
    (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet (2 : ℝ≥0∞) (m + 1 + 1) D.U (u t))
    (Jv : (t : ℝ) → ExtWkpJet (2 : ℝ≥0∞) m D.U (v t))
    (hmeasJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Ju t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Ju t).jet β.1)))
    (hmeasJv : ∀ β : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Jv t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJv : ∀ β : ↥(listsUpTo (n := n) m),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Jv t).jet β.1)))
    (hΦW : ∀ γ : ↥(listsUpTo (n := n) (m + 1 + 1)),
      ExtJetL2Layer (D := D) (q := m + 1 + 1) γ)
    (hΦV : ∀ α : ↥(listsUpTo (n := n) m), ExtJetL2Layer (D := D) (q := m) α)
    (hVext : ∀ t, MemWkpOn 2 m Set.univ (D.op (v t)))
    (hcont : ∀ γ, γ.length ≤ m + 1 →
      ContinuousOn (fun s => h1ZeroLpVol (extWcurve D u γ s)) (Set.Icc 0 T))
    (hdW : ∀ α, α.length ≤ m → ∀ s γ, γ.length ≤ 2 →
      HasWeakDerivMulti (extWcurve D u α s) γ (extWcurve D u (γ ++ α) s))
    (hderiv : ∀ α, α.length ≤ m → HasWeakDerivTime T
      (fun s => h1ZeroLpVol (extWcurve D u α s))
      (fun s => h1ZeroLpVol (extVcurve D v α s)))
    (hder0 : ∀ t ∈ Set.Icc 0 T,
      ∀ γ : ↥(listsUpTo (n := n) (m + 1)),
        HasWeakDerivMulti (extWcurve D u ([] : MultiIndex n) t) γ.1
          (extWcurve D u γ.1 t)) :
    ∀ t ∈ Set.Icc 0 T,
      (hmENorm (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (m + 1)
        (extWcurve D u ([] : MultiIndex n) t)).toReal
        ≤ ((listsUpTo (n := n) (m + 1)).card : ℝ) *
          Real.sqrt (totalBound T m (extWcurve D u) (extVcurve D v)) :=
  theorem4_ii (T := T) (m := m) (n := n) hT
    (extWcurve_memLp (m := m) D hUb hC1 Ju)
    (extVcurve_memLp (m := m) D hVext)
    (extWcurve_memLpTime (m := m) D Ju hmeasJu hLpJu hΦW)
    (extVcurve_memLpTime (m := m) D Jv hmeasJv hLpJv hΦV)
    hcont hdW hderiv hder0

end Main

end ch05s09

end LeanProject.PDE
