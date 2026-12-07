import MathNote.PDE.Ch05.S09ab_L2Layer

/-!
# 第 5 章 §9 定理 4：`L²` 尺度射流算子层的 **W 侧完成**

对应 LaTeX：`contents/Chapter-05/section-09.tex`，`theorem:ch05-更好空间映射`，
`\textbf{Step 1`（笔记 L370）：

```text
又 E 在 H² 尺度上连续，把强可测的 t↦u(t) 送成强可测的 t↦ū(t)，
故 ū ∈ L²(0,T;H²(V))。
```

`S09aa_TimeMeas.lean` 把「`E` 在 `H²` 尺度上连续」写成逐阶接口
`ExtJetL2Layer γ`（射流元组 `∏_{|β|≤q} L²(D.U)` 到 `γ` 阶输出导数类
`⟦D^γ(Eu)⟧ ∈ L²(ℝⁿ)` 的**固定连续线性映射**），并把 `hΦW`／`hΦV`／`hVext`
留作 `theorem4_ii'` 的假设。`S09ab_L2Layer.lean` 证成了结构层
（`extJetSub`、`extOutDerivClass_wellDef/add/smul`、
`sum_norm_le_card_mul_norm`、`wkpENormLocJet_toReal_eq`），并留下两块纯技术件。

**本文件把这两块补完，从而在 `q = M+1`（`D : ExtOpData M`）处无条件证成
`ExtJetL2Layer`——即 `theorem4_ii'` 的 `hΦW`（`D : ExtOpData (m+1)`、`q = m+1+1`）。**

## 一、第一块：定量界 `‖Ψ F‖ ≤ C‖F‖` 的最后一步

缺的是「单个 `eLpNorm` 项 ≤ `wkpENorm`」。`wkpENorm` 的定义
（`WeakDeriv/WkpNorm.lean:27`）用 `Finset.attach` 的形式求和

```text
wkpENorm p k Ω w h = ∑ is ∈ (listsUpTo k).attach,
  eLpNorm (Classical.choose (h is.1 (mem_listsUpTo.mp is.2))) p (volume.restrict Ω)
```

直接 `simp [wkpENorm]` 展开再重组和式会耗尽 heartbeats（实测 1.6×10⁷）。
本文件改走 `HmDerivLpTime.eLpNorm_hmzDerivRep_le_hmENorm` 这条**现成的单项引理**
（它对 `attach` 形式直接套 `Finset.single_le_sum`，不展开定义），
再用 `hmz_hmENorm_eq` 把 `hmENorm` 换回 `wkpENorm`：
`eLpNorm (D^γ(Eu)) ≤ hmENorm = wkpENorm`。链条见 `extOutDerivClass_norm_le`。

## 二、第二块：连续线性扩张

`Ψ : extJetSub D q →ₗ[ℝ] L²(ℝⁿ)`（`extJetPsi`）在射流子空间上线性有界，
按「稠密子空间扩张」两步延拓：

1. `extJetSub D q` 到其闭包 `V̄` 的嵌入 `V →ₗ V̄` 有**稠密值域**
   （`denseRange_inclusion`，度量刻画：`V` 在 `V̄` 中稠密）；
2. `LinearMap.extendOfNorm` 把 `Ψ` 沿该嵌入延拓成 `Φ₀ : V̄ →L[ℝ] L²(ℝⁿ)`，
   并给出 `‖Ψ x‖ ≤ C‖e x‖` 型的界（`norm_extendOfNorm_apply_le`）；
3. `V̄` 是闭子模 ⟹ `CompleteSpace V̄` ⟹ `HasOrthogonalProjection` 实例，
   于是正交投影 `V̄.orthogonalProjectionOnto : ExtJetHilb D q →L[ℝ] V̄` 可用；
   复合得 `Φ : ExtJetHilb D q →L[ℝ] L²(ℝⁿ)`。

在每个射流元组上：投影固定 `V` 的点（`orthogonalProjectionOnto_mem_subspace_eq_self`），
`extendOfNorm` 在 `e x` 上还原 `Ψ x`（`LinearMap.extendOfNorm_eq`），
而 `Ψ` 在射流元组上的值由良定义性 `extOutDerivClass_wellDef` 给出
（`extOutDerivClass_choose_eq`：任取成员性见证都不影响输出类）。

## 三、陈述对照（§2.5.2）

本文件新增的 `extJetL2Layer_of_bound` 的假设正是 `S04w.extOp_memWkpOn`
（`theorem:ch05-扩张定理` (iii) 的算子层形式）的结论**逐字**：

```text
∃ C > 0, ∀ u ∈ W^{q,2}(U) 的射流, ∃ h : Eu ∈ W^{q,2}(ℝⁿ),
  ‖Eu‖_{W^{q,2}(ℝⁿ)} ≤ C·‖u‖_{W^{q,2}(U)}
```

结论 `ExtJetL2Layer` 逐字即笔记 L370 的逐阶 `L²` 形式，见 `S09aa` 中该定义的 docstring。

**反向检查**：读回中文 ——「若扩张算子在阶 `q` 上有成员性并把 `W^{q,2}(U)` 半范数
控制在常数倍以内，则存在一个只依赖固定数据 `D` 与重指标 `γ` 的连续线性映射，
把输入射流元组送成 `γ` 阶输出弱导数类」——与笔记「`E` 在 `H²` 尺度上连续」一致；
假设不多不少（成员性 + 定量估计恰是 `extOp_memWkpOn` 给出的两条），
结论未加强（不是「存在延拓」而是「存在连续线性映射」），量词顺序未交换
（`Φ` 在 `∀ u J` 之外）。

## 四、交付状态

**已完成（无条件）**：

* `norm_h1ZeroLpVol`：`‖h1ZeroLpVol w‖ = (eLpNorm w 2 volume).toReal`；
* `extOutDerivClass_norm_le`：定量界 `‖D^γ(Eu)‖_{L²} ≤ C·card·‖射流元组‖`；
* `extOutDerivClass_choose_eq`：射流子空间上的取值与成员性见证的选取无关；
* `extJetPsi`：射流子空间上的输出类线性映射（加法、数乘齐性）；
* `denseRange_inclusion`：`V → V̄` 的嵌入有稠密值域；
* `extJetL2Layer_of_bound`：成员性 + 定量估计 ⟹ `ExtJetL2Layer`；
* `extJetL2Layer_succ`／`extJetL2Layer_W`：`q = M+1`（定理 4 的 `q = m+2`）处
  两条前提由 `extOp_memWkpOn` 无条件给出，故 `ExtJetL2Layer` 无条件成立；
* `theorem4_ii'_W`：`theorem4_ii'` 的 `hΦW` 已从假设中**消去**
  （V 侧的 `hΦV`／`hVext` 按分工保留）。

**未做（按分工）**：V 侧（`q = m`，`hΦV`／`hVext`）需要把
`extOp_memWkpOn` 的整条逐片估计重做到阶 `m`（阶解耦），另派处理。

**待同步到 LaTeX**：笔记 L370 的「`E` 在 `H²` 尺度上连续」在原笔记里是**引用而非证明**；
本文件的 `extOutDerivClass_norm_le` + 连续线性扩张就是它的完整证明，按 `AGENTS.md`
§2.5.1 第 4 步应在 `section-09.tex` 定理 4 之前补一条引理（射流子空间上的有界性 +
稠密扩张），此处不擅自改动 LaTeX（与并行修改冲突）。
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

local notation "L2out" => Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-! ## 1. 定量界：单个 `eLpNorm` 项 ≤ `wkpENorm` -/

section NormBound

variable [NeZero n] {M : ℕ} (D : ExtOpData (n := n) M) (q : ℕ)

omit [NeZero n] in
/-- `h1ZeroLpVol` 的范数就是该函数的 `L²` 半范数。 -/
theorem norm_h1ZeroLpVol {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemLp w 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖h1ZeroLpVol w‖ = (eLpNorm w 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))).toReal := by
  rw [h1ZeroLpVol_eq_toLp h]
  exact Lp.norm_toLp w h

variable (γ : ↥(listsUpTo (n := n) q))

/-- **`γ` 阶输出导数类的定量界**：`‖D^γ(Eu)‖_{L²} ≤ C·card·‖射流元组‖`。

链条（对应笔记 L370「`E` 在 `H²` 尺度上连续」的定量部分）：

1. `‖⟦D^γ(Eu)⟧‖ = (eLpNorm (D^γ(Eu)) 2 volume).toReal`（`norm_h1ZeroLpVol`）；
2. `eLpNorm (D^γ(Eu)) ≤ hmENorm univ q (Eu)`（单项 ≤ 半范数和，
   `eLpNorm_hmzDerivRep_le_hmENorm`，**不展开** `wkpENorm` 的 `attach` 求和）；
3. `hmENorm univ q (Eu) = wkpENorm 2 q univ (Eu) h`（`hmz_hmENorm_eq`）；
4. `wkpENorm 2 q univ (Eu) h ≤ C·wkpENormLoc 2 q D.U u`（定量假设 `hC`）；
5. `wkpENormLoc 2 q D.U u = wkpENormLocJet 2 q D.U J`（`wkpENormLoc_eq_jet`，
   需要 `D.U` 开与 `1 ≤ 2`）；
6. `(wkpENormLocJet 2 q D.U J).toReal = ∑_β ‖元组第 β 坐标‖`
   （`wkpENormLocJet_toReal_eq`）；
7. `∑_β ‖元组第 β 坐标‖ ≤ card·‖元组‖`（`sum_norm_le_card_mul_norm`）。 -/
theorem extOutDerivClass_norm_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc 2 q D.U u),
      ∃ h : MemWkpOn 2 q Set.univ (D.op u),
        wkpENorm 2 q Set.univ (D.op u) h
          ≤ ENNReal.ofReal C * wkpENormLoc 2 q D.U u hu)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet (2 : ℝ≥0∞) q D.U u) :
    ‖extOutDerivClass (D := D) (q := q) γ u‖
      ≤ C * ((listsUpTo (n := n) q).card : ℝ) * ‖extJetTuple D q J‖ := by
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  classical
  obtain ⟨hW, hWle⟩ := hC u J.extMemWkpOnLoc
  have hW' : MemHkOn q Set.univ (D.op u) := hW
  -- 第 1 步：范数化为 `eLpNorm`
  have hmemg : MemLp (hmzDerivRep Set.univ q (fun _ => D.op u) γ 0) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have h := memLp_hmzDerivRep (Ω := Set.univ) (m := q) (u := fun _ => D.op u) γ
      (t := 0) hW'
    simpa only [Measure.restrict_univ] using h
  have hnorm : ‖extOutDerivClass (D := D) (q := q) γ u‖
      = (eLpNorm (hmzDerivRep Set.univ q (fun _ => D.op u) γ 0) 2
          (volume : Measure (EuclideanSpace ℝ (Fin n)))).toReal := by
    rw [extOutDerivClass]
    exact norm_h1ZeroLpVol hmemg
  rw [hnorm]
  -- 第 2、3 步：单项 ≤ `W^{q,2}` 半范数
  have hsingle : eLpNorm (hmzDerivRep Set.univ q (fun _ => D.op u) γ 0) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
      ≤ wkpENorm 2 q Set.univ (D.op u) hW := by
    have h1 := eLpNorm_hmzDerivRep_le_hmENorm (Ω := Set.univ) (m := q)
      (u := fun _ => D.op u) γ (t := 0) hW'
    rw [Measure.restrict_univ, hmz_hmENorm_eq hW'] at h1
    exact h1
  -- 第 4、5 步：定量估计 + 半范数与射流无关
  have hloc : wkpENormLoc 2 q D.U u J.extMemWkpOnLoc = wkpENormLocJet 2 q D.U J :=
    wkpENormLoc_eq_jet (Ω := D.U) D.Uopen (by norm_num) J.extMemWkpOnLoc J
  have hle2 : wkpENorm 2 q Set.univ (D.op u) hW
      ≤ ENNReal.ofReal C * wkpENormLocJet 2 q D.U J := by
    rw [← hloc]
    exact hWle
  refine (ENNReal.toReal_mono (ne_of_lt (wkpENorm_lt_top hW)) hsingle).trans ?_
  refine (ENNReal.toReal_mono ?_ hle2).trans ?_
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (wkpENormLocJet_lt_top J).ne
  -- 第 6、7 步：`attach` 求和换成子类型求和 + ℓ² 范数控制
  rw [ENNReal.toReal_ofReal_mul C _ hC0, wkpENormLocJet_toReal_eq (D := D) (q := q) J]
  calc C * ∑ β : ↥(listsUpTo (n := n) q), ‖(extJetTuple D q J).ofLp β‖
      ≤ C * (((listsUpTo (n := n) q).card : ℝ) * ‖extJetTuple D q J‖) :=
        mul_le_mul_of_nonneg_left (sum_norm_le_card_mul_norm D q _) hC0
    _ = C * ((listsUpTo (n := n) q).card : ℝ) * ‖extJetTuple D q J‖ := by ring

end NormBound

/-! ## 2. 射流子空间上的线性映射 `Ψ` -/

section Linear

variable [NeZero n] {M : ℕ} (D : ExtOpData (n := n) M) (q : ℕ)
  (γ : ↥(listsUpTo (n := n) q))

/-- **射流子空间上的取值与成员性见证的选取无关**。

`F ∈ extJetSub D q` 是存在性命题 `∃ u J, F = extJetTuple J`；
`Classical.choose` 取出的 `u` 依赖证明项，但 `extOutDerivClass_wellDef`
说明输出类只依赖元组，故任给一个显式见证 `F = extJetTuple J` 都能算出同一个值。 -/
theorem extOutDerivClass_choose_eq (hmem : ExtOpMemWkpOn (n := n) D q)
    {F : ExtJetHilb D q} (hF : F ∈ extJetSub D q)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {J : ExtWkpJet (2 : ℝ≥0∞) q D.U u}
    (hFJ : F = extJetTuple D q J) :
    extOutDerivClass (D := D) (q := q) γ (Classical.choose hF)
      = extOutDerivClass (D := D) (q := q) γ u := by
  have h1 : F = extJetTuple D q (Classical.choose (Classical.choose_spec hF)) :=
    Classical.choose_spec (Classical.choose_spec hF)
  exact extOutDerivClass_wellDef (D := D) (q := q) γ hmem (h1.symm.trans hFJ)

/-- **射流子空间上的输出类映射 `Ψ`**：`F = extJetTuple J ↦ ⟦D^γ(Eu)⟧`。

良定义性见 `extOutDerivClass_choose_eq`，线性性用
`extJetTuple_add`／`extJetTuple_smul`（元组的加法/数乘相容）与
`extOutDerivClass_add`／`extOutDerivClass_smul`（输出类的线性）。 -/
noncomputable def extJetPsi (hmem : ExtOpMemWkpOn (n := n) D q) :
    ↥(extJetSub D q) →ₗ[ℝ] L2out where
  toFun F := extOutDerivClass (D := D) (q := q) γ (Classical.choose F.2)
  map_add' := by
    intro F G
    obtain ⟨u, J, hFJ⟩ : ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (J : ExtWkpJet (2 : ℝ≥0∞) q D.U u), F.1 = extJetTuple D q J := F.2
    obtain ⟨v, J', hGJ⟩ : ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (J : ExtWkpJet (2 : ℝ≥0∞) q D.U u), G.1 = extJetTuple D q J := G.2
    have hFG : (F + G).1 = extJetTuple D q (J.add (by norm_num : (1 : ℝ≥0∞) ≤ 2) J') := by
      rw [Submodule.coe_add, hFJ, hGJ, extJetTuple_add]
    show extOutDerivClass (D := D) (q := q) γ (Classical.choose (F + G).2)
      = extOutDerivClass (D := D) (q := q) γ (Classical.choose F.2)
        + extOutDerivClass (D := D) (q := q) γ (Classical.choose G.2)
    rw [extOutDerivClass_choose_eq (D := D) (q := q) γ hmem (F + G).2 hFG,
      extOutDerivClass_choose_eq (D := D) (q := q) γ hmem F.2 hFJ,
      extOutDerivClass_choose_eq (D := D) (q := q) γ hmem G.2 hGJ]
    exact extOutDerivClass_add (D := D) (q := q) γ hmem J.extMemWkpOnLoc J'.extMemWkpOnLoc
  map_smul' := by
    intro c F
    obtain ⟨u, J, hFJ⟩ : ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (J : ExtWkpJet (2 : ℝ≥0∞) q D.U u), F.1 = extJetTuple D q J := F.2
    have hcF : (c • F).1 = extJetTuple D q (extWkpJetSmul c J) := by
      rw [Submodule.coe_smul, hFJ, extJetTuple_smul]
    show extOutDerivClass (D := D) (q := q) γ (Classical.choose (c • F).2)
      = c • extOutDerivClass (D := D) (q := q) γ (Classical.choose F.2)
    rw [extOutDerivClass_choose_eq (D := D) (q := q) γ hmem (c • F).2 hcF,
      extOutDerivClass_choose_eq (D := D) (q := q) γ hmem F.2 hFJ]
    exact extOutDerivClass_smul (D := D) (q := q) γ hmem c J.extMemWkpOnLoc

end Linear

/-! ## 3. 连续线性扩张 -/

section Extension

variable [NeZero n] {M : ℕ} (D : ExtOpData (n := n) M) (q : ℕ)

/-- **子空间到其闭包的嵌入有稠密值域**。

度量刻画：`y ∈ V̄ = closure V`，故对每个 `ε > 0` 存在 `x ∈ V` 使 `dist y x < ε`；
取 `⟨x, hx⟩ : ↥V` 即得 `dist y (e ⟨x, hx⟩) < ε`（`e` 是嵌入，子类型距离不变）。 -/
theorem denseRange_inclusion (V : Submodule ℝ (ExtJetHilb D q)) :
    DenseRange (Submodule.inclusion V.le_topologicalClosure) := by
  intro y
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  have hy : (y : ExtJetHilb D q) ∈ closure (V : Set (ExtJetHilb D q)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact y.2
  rw [Metric.mem_closure_iff] at hy
  obtain ⟨x, hxV, hdist⟩ := hy ε hε
  refine ⟨⟨x, hxV⟩, ?_⟩
  rw [Subtype.dist_eq, Submodule.inclusion_apply]
  simpa using hdist

variable (γ : ↥(listsUpTo (n := n) q))

/-- **`ExtJetL2Layer` 的充分条件**：成员性 + 定量估计。

构造：`Ψ := extJetPsi` 在 `V = extJetSub D q` 上有界
（`extOutDerivClass_norm_le`，常数 `C·card`），沿稠密嵌入 `V → V̄` 用
`LinearMap.extendOfNorm` 延拓成 `Φ₀ : V̄ →L L²(ℝⁿ)`，再与正交投影
`V̄.orthogonalProjectionOnto : ExtJetHilb D q →L V̄` 复合得 `Φ`。
`V̄` 闭 ⟹ `CompleteSpace V̄` ⟹ `HasOrthogonalProjection` 实例（`Submodule.orthogonalProjectionOnto`）。 -/
theorem extJetL2Layer_of_bound
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc 2 q D.U u),
      ∃ h : MemWkpOn 2 q Set.univ (D.op u),
        wkpENorm 2 q Set.univ (D.op u) h
          ≤ ENNReal.ofReal C * wkpENormLoc 2 q D.U u hu) :
    ExtJetL2Layer (D := D) (q := q) γ := by
  classical
  obtain ⟨C, hCpos, hC⟩ := hbound
  -- 成员性（良定义性所需）
  have hmem : ExtOpMemWkpOn (n := n) D q := fun u hu => (hC u hu).choose
  -- `Ψ` 在射流子空间上的范数界（右端用嵌入的范数写，供 `extendOfNorm` 使用）
  have hΨ : ∀ x : ↥(extJetSub D q),
      ‖extJetPsi (D := D) (q := q) γ hmem x‖
        ≤ (C * ((listsUpTo (n := n) q).card : ℝ)) *
          ‖Submodule.inclusion (extJetSub D q).le_topologicalClosure x‖ := by
    intro x
    obtain ⟨u, J, hxJ⟩ : ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (J : ExtWkpJet (2 : ℝ≥0∞) q D.U u), x.1 = extJetTuple D q J := x.2
    show ‖extOutDerivClass (D := D) (q := q) γ (Classical.choose x.2)‖ ≤ _
    rw [extOutDerivClass_choose_eq (D := D) (q := q) γ hmem x.2 hxJ]
    have h1 := extOutDerivClass_norm_le (D := D) (q := q) γ (le_of_lt hCpos) hC J
    have h2 : ‖Submodule.inclusion (extJetSub D q).le_topologicalClosure x‖
        = ‖extJetTuple D q J‖ := by
      rw [Submodule.inclusion_apply, ← hxJ]
      rfl
    rw [h2]
    exact h1
  -- 稠密嵌入 + 延拓 + 正交投影
  let e : ↥(extJetSub D q) →ₗ[ℝ] ↥((extJetSub D q).topologicalClosure) :=
    Submodule.inclusion (extJetSub D q).le_topologicalClosure
  have hdense : DenseRange e := denseRange_inclusion (D := D) (q := q) (extJetSub D q)
  let Φ₀ : ↥((extJetSub D q).topologicalClosure) →L[ℝ] L2out :=
    (extJetPsi (D := D) (q := q) γ hmem).extendOfNorm e
  let Φ : ExtJetHilb D q →L[ℝ] L2out :=
    Φ₀.comp (extJetSub D q).topologicalClosure.orthogonalProjectionOnto
  refine ⟨Φ, ?_⟩
  intro u J
  have hF : extJetTuple D q J ∈ extJetSub D q := ⟨u, J, rfl⟩
  have hproj : (extJetSub D q).topologicalClosure.orthogonalProjectionOnto
        (extJetTuple D q J)
      = ⟨extJetTuple D q J, (extJetSub D q).le_topologicalClosure hF⟩ := by
    simpa using Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (K := (extJetSub D q).topologicalClosure)
      (v := ⟨extJetTuple D q J, (extJetSub D q).le_topologicalClosure hF⟩)
  have hval : extJetPsi (D := D) (q := q) γ hmem ⟨extJetTuple D q J, hF⟩
      = extOutDerivClass (D := D) (q := q) γ u :=
    extOutDerivClass_choose_eq (D := D) (q := q) γ hmem hF rfl
  calc Φ (extJetTuple D q J)
      = Φ₀ ((extJetSub D q).topologicalClosure.orthogonalProjectionOnto
          (extJetTuple D q J)) := rfl
    _ = Φ₀ ⟨extJetTuple D q J, (extJetSub D q).le_topologicalClosure hF⟩ := by rw [hproj]
    _ = Φ₀ (e ⟨extJetTuple D q J, hF⟩) := rfl
    _ = extJetPsi (D := D) (q := q) γ hmem ⟨extJetTuple D q J, hF⟩ :=
        LinearMap.extendOfNorm_eq hdense ⟨_, hΨ⟩ ⟨extJetTuple D q J, hF⟩
    _ = extOutDerivClass (D := D) (q := q) γ u := hval

end Extension

/-! ## 4. W 侧的结算：`q = M+1` 无条件成立 -/

section W

variable [NeZero n] {M : ℕ} (D : ExtOpData (n := n) M)

/-- **W 侧**：`q = M+1` 的成员性与定量估计由 `S04w.extOp_memWkpOn`
（`theorem:ch05-扩张定理` (iii) 的算子层形式，`p = 2`）无条件给出。 -/
theorem extJetL2Layer_succ (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    (γ : ↥(listsUpTo (n := n) (M + 1))) : ExtJetL2Layer (D := D) (q := M + 1) γ :=
  extJetL2Layer_of_bound (D := D) (q := M + 1) γ
    (extOp_memWkpOn (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) D hUb hC1)

/-- **定理 4 的 `hΦW`**：`D : ExtOpData (m+1)`、射流阶 `q = m+2` 时无条件成立。 -/
theorem extJetL2Layer_W {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    (γ : ↥(listsUpTo (n := n) (m + 1 + 1))) :
    ExtJetL2Layer (D := D) (q := m + 1 + 1) γ :=
  extJetL2Layer_succ (M := m + 1) D hUb hC1 γ

end W

/-! ## 5. `hΦW` 的消去（`theorem4_ii'` 的 W 侧版本） -/

section Discharge

variable [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))

/-- **`hΦW` 已从 `theorem4_ii'` 的假设中消去**。

与 `S09aa.theorem4_ii'` 逐字相同，只把 `hΦW` 换成 `extJetL2Layer_W`
（由 `extOp_memWkpOn` 无条件给出）；V 侧的 `hΦV`／`hVext` 按分工仍保留。 -/
theorem theorem4_ii'_W (hT : 0 < T)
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
  theorem4_ii' (T := T) (m := m) (n := n) hT D hUb hC1 Ju Jv
    hmeasJu hLpJu hmeasJv hLpJv
    (fun γ => extJetL2Layer_W D hUb hC1 γ) hΦV hVext hcont hdW hderiv hder0

end Discharge

end ch05s09

end LeanProject.PDE
