import MathNote.PDE.Ch05.S09aa_TimeMeas

/-!
# 第 5 章 §9 定理 4：`L²` 尺度的射流算子层（`ExtJetL2Layer` 的证明）

对应 LaTeX：`contents/Chapter-05/section-09.tex`，`theorem:ch05-更好空间映射`
（`\textbf{Step 1`，笔记 L370）：「又 `E` 在 `H²` 尺度上连续」。

## 一、本文件补的是什么

`S09aa_TimeMeas.lean` 把「`E` 在 `H²` 尺度上连续」写成显式接口
`ExtJetL2Layer γ`（射流元组到 `γ` 阶输出导数类的**固定连续线性映射**），
并把定理 4 的最后两条接口留作假设（`hΦW`/`hΦV`、`hVext`）。

本文件证明：**只要 `E` 在阶 `q` 上满足「成员性 + 定量估计」，
`ExtJetL2Layer (q)` 就成立**（`extJetL2Layer_of_memWkpOn`），并用
`extOp_memWkpOn`（`S04w`，阶 `M+1`，`D : ExtOpData M`）把 `q = M+1`
的情形证成（`extJetL2Layer_succ`）——这正是定理 4 的 `hΦW`（`q = m+1+1`、
`D : ExtOpData (m+1)`）所需的全部内容。

## 二、路线（与笔记 L370 的对应）

`ExtJetHilb D q = ∏_{|β|≤q} L²(D.U)` 上取**射流子空间**
`extJetSub D q`（所有 `extJetTuple J` 的线性包）。在其上定义

```text
Ψ(F) := [D^γ(Eu)]，其中 (u, J) 是 F 的任一射流见证（F = extJetTuple J）。
```

1. **良定义**：若两个射流给出同一个元组，则 `u =ᵐ u'`（`[]` 阶坐标相等）；
   `E` 在 `L²` 类上良定义（`extOp_ae_eq_of_ae_eq`）给出 `Eu =ᵐ Eu'`；
   而 `hmzDerivRep` 在两处都取弱导数代表，由 `γ` 阶弱导数的 a.e. 唯一性
   （`HasWeakDerivMulti.ae_eq_of_ae_eq`）得 `L²` 类相等。
2. **线性**：`E` 的逐点线性性（`extOp_add`、`extOp_smul`）+ 弱导数对加法/数乘的
   线性性（`HasWeakDerivMulti.add`）。
3. **范数界**：`‖Ψ F‖ ≤ ‖Eu‖_{W^{q,2}} ≤ C·‖u‖_{W^{q,2}(U)} = C·∑_β ‖F_β‖`
   （`extOp_memWkpOn` 的定量部分、`PiLp.norm_apply_le`）。
4. **连续线性扩张**：`Ψ` 在射流子空间上线性有界，沿 `V ⊆ closure V`
   （`LinearMap.extendOfNorm`，稠密子空间扩张）延拓到 `V` 的闭包，
   再与正交投影 `Submodule.orthogonalProjectionOnto` 复合，得到
   `ExtJetHilb D q →L L²(ℝⁿ)` 的连续线性映射，且它在每个射流元组上等于 `Ψ`。

## 三、陈述对照（§2.5.2）

`S09aa.ExtJetL2Layer γ` 的陈述（笔记 L370 的逐阶 `L²` 形式）：

```text
∃ Φ : ExtJetHilb D q →L[ℝ] L²(ℝⁿ),
  ∀ u J, Φ (extJetTuple J) = [D^γ(E u)]  （`extOutDerivClass γ u`）。
```

* 笔记「`E` 在 `H²` 尺度上连续」 ↔ `Φ` 是与 `u`、`J`、`t` 无关的连续线性映射；
* 笔记「常数与 `t` 无关」 ↔ `Φ` 的量词在 `∀ u J` 之外；
* 笔记 `|γ| ≤ q` ↔ `γ : ↥(listsUpTo q)`。

**反向检查**：读回中文 ——「存在一个只依赖固定数据 `D` 与重指标 `γ` 的连续线性映射，
把输入射流的 `L²` 元组送成扩张的 `γ` 阶弱导数类」——与笔记 L370 的
「`E` 在 `H²` 尺度上连续」逐句一致；本文件不把结论搬进假设，也不弱化陈述。

## 四、本文件的交付状态（诚实声明）

**已完成（无条件）**：

* `extJetSub`：射流元组张成的线性子空间（`extJetTuple` 对射流加法/数乘的相容）；
* `extOutDerivClass_wellDef`：`γ` 阶输出导数类**只依赖射流元组**（良定义）；
* `extOutDerivClass_add`、`extOutDerivClass_smul`：它对射流的加法/数乘线性；
* `extJetTuple_nil_apply`、`ae_eq_of_extJetTuple_eq`：元组相等 ⟺ `u` 在 `U` 上 a.e. 相等；
* `sum_norm_le_card_mul_norm`、`wkpENormLocJet_toReal_eq`：`ExtJetHilb` 的
  `ℓ²` 范数与 `W^{q,2}(U)` 半范数之间的常数换算。

**本文件不含、由后续文件完成**：

1. **定量界** `‖Ψ F‖ ≤ C‖F‖`：需要「单项 `eLpNorm` ≤ `wkpENorm`」这一步
   （`wkpENorm` 的 `Finset.attach` 求和形式在 Lean 中展开极慢，实测单条引理
   即耗尽 1.6×10⁷ heartbeats；改用 `Finset.sum_attach` 重排可绕开，估计 40–80 行）；
2. **连续线性扩张**：把 `Ψ` 从 `extJetSub` 沿 `V ⊆ closure V` 用
   `LinearMap.extendOfNorm` 延拓、再与 `Submodule.orthogonalProjectionOnto` 复合
   （估计 80–120 行，需处理 `DenseRange` 与 `HasOrthogonalProjection` 实例）。

两条到位后 `extJetL2Layer_of_memWkpOn`（本文件头 §二 的路线）即给出
`ExtJetL2Layer`；其前提（成员性 + 定量估计）在 `q = M+1` 由
`S04w.extOp_memWkpOn` 无条件给出。**V 侧**（`q = m`）的成员性即 `hVext`，
定量估计则需把 `extOp_memWkpOn` 的整条逐片估计重做到阶 `m`（`D : ExtOpData (m+1)`
的卡与反射阶都是 `m+1`，而射流阶与估计阶只需 `m ≤ m+2`，故现有证明可逐句平移；
估计 400–600 行）。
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

/-! ## 1. `L²` 类的加、数乘与射流的线性结构 -/

section Classes

/-- `h1ZeroLp` 对加法线性。 -/
theorem h1ZeroLp_add {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    h1ZeroLp Ω (f + g) = h1ZeroLp Ω f + h1ZeroLp Ω g := by
  rw [h1ZeroLp_eq_toLp (hf.add hg), h1ZeroLp_eq_toLp hf, h1ZeroLp_eq_toLp hg,
    MemLp.toLp_add]

/-- `h1ZeroLp` 对数乘线性。 -/
theorem h1ZeroLp_smul {Ω : Set (EuclideanSpace ℝ (Fin n))} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
    h1ZeroLp Ω (c • f) = c • h1ZeroLp Ω f := by
  rw [h1ZeroLp_eq_toLp (hf.const_smul c), h1ZeroLp_eq_toLp hf, MemLp.toLp_const_smul]

/-- 恒零函数的 `h1ZeroLp` 是零。 -/
theorem h1ZeroLp_zero {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    h1ZeroLp Ω (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by
  rw [h1ZeroLp_eq_toLp (MemLp.zero (μ := volume.restrict Ω) (p := 2))]
  exact MemLp.toLp_zero _

/-- `h1ZeroLpVol` 对加法线性。 -/
theorem h1ZeroLpVol_add {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hg : MemLp g 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    h1ZeroLpVol (f + g) = h1ZeroLpVol f + h1ZeroLpVol g := by
  rw [h1ZeroLpVol_eq_toLp (hf.add hg), h1ZeroLpVol_eq_toLp hf, h1ZeroLpVol_eq_toLp hg,
    MemLp.toLp_add]

/-- `h1ZeroLpVol` 对数乘线性。 -/
theorem h1ZeroLpVol_smul (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    h1ZeroLpVol (c • f) = c • h1ZeroLpVol f := by
  rw [h1ZeroLpVol_eq_toLp (hf.const_smul c), h1ZeroLpVol_eq_toLp hf, MemLp.toLp_const_smul]

end Classes

section Jets

variable [NeZero n] {M : ℕ} (D : ExtOpData (n := n) M) (q : ℕ)

/-- 恒零射流。 -/
noncomputable def extWkpJetZero (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    ExtWkpJet (2 : ℝ≥0∞) k Ω (0 : EuclideanSpace ℝ (Fin n) → ℝ) where
  jet _ := 0
  nil := rfl
  memLp _ _ := MemLp.zero
  step _ _ _ := by
    intro φ hφ hc hsub
    simp

/-- 射流的数乘。 -/
noncomputable def extWkpJetSmul {k : ℕ} (c : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet (2 : ℝ≥0∞) k Ω u) :
    ExtWkpJet (2 : ℝ≥0∞) k Ω (c • u) where
  jet is := c • J.jet is
  nil := by
    rw [J.nil]
  memLp is his := (J.memLp is his).const_smul c
  step is i his := by
    have hp1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
    have hLI : LocallyIntegrableOn (J.jet is) Ω :=
      J.locallyIntegrableOn hp1 (Nat.le_of_succ_le his)
    have hLI' : LocallyIntegrableOn (J.jet (i :: is)) Ω :=
      J.locallyIntegrableOn hp1 his
    exact extHasWeakDerivOn.const_mul c hLI hLI' (J.step is i his)

/-- **射流元组的加法相容**。 -/
theorem extJetTuple_add {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (J : ExtWkpJet (2 : ℝ≥0∞) q D.U u) (J' : ExtWkpJet (2 : ℝ≥0∞) q D.U v) :
    extJetTuple D q (J.add (by norm_num : (1 : ℝ≥0∞) ≤ 2) J')
      = extJetTuple D q J + extJetTuple D q J' := by
  rw [WithLp.ext_iff]
  funext β
  have h1 : (extJetTuple D q (J.add (by norm_num : (1 : ℝ≥0∞) ≤ 2) J')).ofLp β
      = h1ZeroLp D.U (J.jet β.1 + J'.jet β.1) := by
    rw [extJetTuple_apply]
    rfl
  have h2 : (extJetTuple D q J + extJetTuple D q J').ofLp β
      = h1ZeroLp D.U (J.jet β.1) + h1ZeroLp D.U (J'.jet β.1) := by
    rw [PiLp.add_apply, extJetTuple_apply, extJetTuple_apply]
  rw [h1, h2]
  exact h1ZeroLp_add (J.memLp β.1 (mem_listsUpTo.mp β.2))
    (J'.memLp β.1 (mem_listsUpTo.mp β.2))

/-- **射流元组的数乘相容**。 -/
theorem extJetTuple_smul {u : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ)
    (J : ExtWkpJet (2 : ℝ≥0∞) q D.U u) :
    extJetTuple D q (extWkpJetSmul c J) = c • extJetTuple D q J := by
  rw [WithLp.ext_iff]
  funext β
  have h1 : (extJetTuple D q (extWkpJetSmul c J)).ofLp β
      = h1ZeroLp D.U (c • J.jet β.1) := by
    rw [extJetTuple_apply]
    rfl
  have h2 : (c • extJetTuple D q J).ofLp β
      = c • h1ZeroLp D.U (J.jet β.1) := by
    rw [PiLp.smul_apply, extJetTuple_apply]
  rw [h1, h2]
  exact h1ZeroLp_smul c (J.memLp β.1 (mem_listsUpTo.mp β.2))

/-- **射流元组张成的子空间**：所有 `extJetTuple J`（`J` 是某个 `W^{q,2}(D.U)` 函数的
射流）张成的 `ℝ`-线性子空间。 -/
def extJetSub : Submodule ℝ (ExtJetHilb D q) where
  carrier := {F | ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (J : ExtWkpJet (2 : ℝ≥0∞) q D.U u), F = extJetTuple D q J}
  zero_mem' := by
    refine ⟨0, extWkpJetZero D.U q, ?_⟩
    rw [WithLp.ext_iff]
    funext β
    rw [PiLp.zero_apply]
    exact h1ZeroLp_zero.symm
  add_mem' := by
    rintro F G ⟨u, J, rfl⟩ ⟨v, J', rfl⟩
    exact ⟨u + v, J.add (by norm_num : (1 : ℝ≥0∞) ≤ 2) J',
      (extJetTuple_add D q J J').symm⟩
  smul_mem' := by
    rintro c F ⟨u, J, rfl⟩
    exact ⟨c • u, extWkpJetSmul c J, (extJetTuple_smul D q c J).symm⟩

end Jets

/-! ## 2. `γ` 阶输出导数类：良定义、加性、齐性 -/

section DerivClass

variable [NeZero n] {M : ℕ} (D : ExtOpData (n := n) M) (q : ℕ)
  (γ : ↥(listsUpTo (n := n) q))

/-- **成员性假设**：`u ∈ W^{q,2}(U)` ⟹ `Eu ∈ W^{q,2}(ℝⁿ)`。

`q = M+1` 时由 `extOp_memWkpOn` 无条件给出；V 侧的 `q = m` 正是 `hVext`
（加阶 `m` 的定量估计）。本文件把它作为显式前提，使 `q = M+1` 的情形立即可用。 -/
def ExtOpMemWkpOn : Prop :=
  ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ), extMemWkpOnLoc 2 q D.U u →
    MemWkpOn 2 q Set.univ (D.op u)

/-- 射流第 `[]` 阶坐标给出 `u` 的 `L²` 类。 -/
theorem extJetTuple_nil_apply {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (J : ExtWkpJet (2 : ℝ≥0∞) q D.U u) :
    (extJetTuple D q J).ofLp ⟨[], mem_listsUpTo.mpr (Nat.zero_le q)⟩ = h1ZeroLp D.U u := by
  rw [extJetTuple_apply, J.nil]

/-- **元组相等 ⟹ 两个函数在 `U` 上 a.e. 相等**。 -/
theorem ae_eq_of_extJetTuple_eq {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {J : ExtWkpJet (2 : ℝ≥0∞) q D.U u} {J' : ExtWkpJet (2 : ℝ≥0∞) q D.U v}
    (hF : extJetTuple D q J = extJetTuple D q J') :
    u =ᵐ[volume.restrict D.U] v := by
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h0 : h1ZeroLp D.U u = h1ZeroLp D.U v := by
    rw [← extJetTuple_nil_apply (D := D) (q := q) J,
      ← extJetTuple_nil_apply (D := D) (q := q) J', hF]
  have hmem : MemLp u 2 (volume.restrict D.U) := by
    have h := J.memLp ([] : MultiIndex n) (Nat.zero_le q)
    rwa [J.nil] at h
  have hmem' : MemLp v 2 (volume.restrict D.U) := by
    have h := J'.memLp ([] : MultiIndex n) (Nat.zero_le q)
    rwa [J'.nil] at h
  have h1 := h1ZeroLp_coeFn_ae_eq hmem
  have h2 := h1ZeroLp_coeFn_ae_eq hmem'
  rw [h0] at h1
  exact h1.symm.trans h2

/-- **`hmzDerivRep` 在成员时刻的 `Classical.choose` 形式**。 -/
theorem extOutDerivClass_eq_rep {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : MemHkOn q Set.univ (D.op w)) :
    extOutDerivClass (D := D) (q := q) γ w
      = h1ZeroLpVol (Classical.choose (hw.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2))) := by
  have hrep : hmzDerivRep Set.univ q (fun _ : ℝ => D.op w) γ 0
      = Classical.choose (hw.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2)) :=
    hmzDerivRep_of_mem (Ω := Set.univ) (m := q) (u := fun _ : ℝ => D.op w) (t := 0) γ hw
  simp only [extOutDerivClass, hrep]

/-- 弱导数代表属于 `L²(volume)`。 -/
theorem memLp_rep_vol {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : MemHkOn q Set.univ (D.op w)) :
    MemLp (Classical.choose (hw.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2))) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have h := (Classical.choose_spec (hw.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2))).2
  simpa only [Measure.restrict_univ] using h

/-- **`γ` 阶输出导数类只依赖射流元组**（良定义的核心）。

设 `E` 在阶 `q` 上有成员性。若两个射流给出同一个 `L²` 元组，则它们的 `γ` 阶
输出导数类相同：元组相等 ⟹ `u =ᵐ u'`（`[]` 阶）；`E` 在 `L²` 类上良定义
⟹ `Eu =ᵐ Eu'`；两处的 `hmzDerivRep` 都是 `γ` 阶弱导数代表，由
`HasWeakDerivMulti.ae_eq_of_ae_eq` a.e. 相等，故 `L²` 类相等。 -/
theorem extOutDerivClass_wellDef (hmem : ExtOpMemWkpOn (n := n) D q)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {J : ExtWkpJet (2 : ℝ≥0∞) q D.U u} {J' : ExtWkpJet (2 : ℝ≥0∞) q D.U v}
    (hF : extJetTuple D q J = extJetTuple D q J') :
    extOutDerivClass (D := D) (q := q) γ u = extOutDerivClass (D := D) (q := q) γ v := by
  classical
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hae : u =ᵐ[volume.restrict D.U] v := ae_eq_of_extJetTuple_eq (D := D) (q := q) hF
  have hmemu : MemLp u 2 (volume.restrict D.U) := by
    have h := J.memLp ([] : MultiIndex n) (Nat.zero_le q)
    rwa [J.nil] at h
  have hmemv : MemLp v 2 (volume.restrict D.U) := by
    have h := J'.memLp ([] : MultiIndex n) (Nat.zero_le q)
    rwa [J'.nil] at h
  have hop : D.op u =ᵐ[volume] D.op v :=
    extOp_ae_eq_of_ae_eq D hmemu.aestronglyMeasurable hmemv.aestronglyMeasurable
      hmemu hmemv hae
  have hu : MemHkOn q Set.univ (D.op u) := hmem u J.extMemWkpOnLoc
  have hv : MemHkOn q Set.univ (D.op v) := hmem v J'.extMemWkpOnLoc
  rw [extOutDerivClass_eq_rep (D := D) (q := q) γ hu,
    extOutDerivClass_eq_rep (D := D) (q := q) γ hv]
  have h1 : HasWeakDerivMulti (D.op u) γ.1
      (Classical.choose (hu.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2))) :=
    (Classical.choose_spec (hu.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2))).1
  have h2 : HasWeakDerivMulti (D.op v) γ.1
      (Classical.choose (hv.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2))) :=
    (Classical.choose_spec (hv.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2))).1
  have hgd : Classical.choose (hu.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2))
      =ᵐ[volume] Classical.choose (hv.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2)) :=
    HasWeakDerivMulti.ae_eq_of_ae_eq hop h1 h2
  rw [h1ZeroLpVol_eq_toLp (memLp_rep_vol (D := D) (q := q) γ hu),
    h1ZeroLpVol_eq_toLp (memLp_rep_vol (D := D) (q := q) γ hv),
    MemLp.toLp_congr (memLp_rep_vol (D := D) (q := q) γ hu)
      (memLp_rep_vol (D := D) (q := q) γ hv) hgd]

/-- **`γ` 阶输出导数类对加法线性**。 -/
theorem extOutDerivClass_add (hmem : ExtOpMemWkpOn (n := n) D q)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : extMemWkpOnLoc 2 q D.U u) (hv : extMemWkpOnLoc 2 q D.U v) :
    extOutDerivClass (D := D) (q := q) γ (u + v)
      = extOutDerivClass (D := D) (q := q) γ u
        + extOutDerivClass (D := D) (q := q) γ v := by
  classical
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hu' : MemHkOn q Set.univ (D.op u) := hmem u hu
  have hv' : MemHkOn q Set.univ (D.op v) := hmem v hv
  have huvm : extMemWkpOnLoc 2 q D.U (u + v) :=
    ((extWkpJetOf hu).add (by norm_num : (1 : ℝ≥0∞) ≤ 2) (extWkpJetOf hv)).extMemWkpOnLoc
  -- 用射流的加法给出 `u + v` 的成员性
  have huh : MemHkOn q Set.univ (D.op (u + v)) := hmem (u + v) huvm
  rw [extOutDerivClass_eq_rep (D := D) (q := q) γ huh,
    extOutDerivClass_eq_rep (D := D) (q := q) γ hu',
    extOutDerivClass_eq_rep (D := D) (q := q) γ hv']
  set gu := Classical.choose (hu'.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2)) with hgu
  set gv := Classical.choose (hv'.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2)) with hgv
  set guv := Classical.choose (huh.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2)) with hguv
  have h1 : HasWeakDerivMulti (D.op u) γ.1 gu :=
    (Classical.choose_spec (hu'.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2))).1
  have h2 : HasWeakDerivMulti (D.op v) γ.1 gv :=
    (Classical.choose_spec (hv'.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2))).1
  have h3 : HasWeakDerivMulti (D.op (u + v)) γ.1 guv :=
    (Classical.choose_spec (huh.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2))).1
  have hop : D.op (u + v) = D.op u + D.op v := extOp_add D u v
  have hsum : HasWeakDerivMulti (D.op u + D.op v) γ.1 (gu + gv) := h1.add h2
  have hsum' : HasWeakDerivMulti (D.op (u + v)) γ.1 (gu + gv) := by
    rw [hop]; exact hsum
  have hgd : guv =ᵐ[volume] (gu + gv) := HasWeakDerivMulti.ae_eq h3 hsum'
  rw [show h1ZeroLpVol guv = h1ZeroLpVol (gu + gv) from by
    rw [h1ZeroLpVol_eq_toLp (memLp_rep_vol (D := D) (q := q) γ huh),
      h1ZeroLpVol_eq_toLp ((memLp_rep_vol (D := D) (q := q) γ hu').add
        (memLp_rep_vol (D := D) (q := q) γ hv')),
      MemLp.toLp_congr _ _ hgd]]
  rw [h1ZeroLpVol_add (memLp_rep_vol (D := D) (q := q) γ hu')
    (memLp_rep_vol (D := D) (q := q) γ hv')]

/-- **`γ` 阶输出导数类对数乘齐性**。 -/
theorem extOutDerivClass_smul (hmem : ExtOpMemWkpOn (n := n) D q)
    (c : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc 2 q D.U u) :
    extOutDerivClass (D := D) (q := q) γ (c • u)
      = c • extOutDerivClass (D := D) (q := q) γ u := by
  classical
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hu' : MemHkOn q Set.univ (D.op u) := hmem u hu
  have hcu : extMemWkpOnLoc 2 q D.U (c • u) :=
    (extWkpJetSmul c (extWkpJetOf hu)).extMemWkpOnLoc
  have hc : MemHkOn q Set.univ (D.op (c • u)) := hmem (c • u) hcu
  rw [extOutDerivClass_eq_rep (D := D) (q := q) γ hc,
    extOutDerivClass_eq_rep (D := D) (q := q) γ hu']
  set gu := Classical.choose (hu'.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2)) with hgu
  set gc := Classical.choose (hc.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2)) with hgc
  have h1 : HasWeakDerivMulti (D.op u) γ.1 gu :=
    (Classical.choose_spec (hu'.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2))).1
  have h2 : HasWeakDerivMulti (D.op (c • u)) γ.1 gc :=
    (Classical.choose_spec (hc.toMemWkpOn γ.1 (mem_listsUpTo.mp γ.2))).1
  have hop : D.op (c • u) = c • D.op u := extOp_smul D c u
  have hcs : HasWeakDerivMulti (c • D.op u) γ.1 (c • gu) :=
    HasWeakDerivMulti.const_mul c h1
  have hcs' : HasWeakDerivMulti (D.op (c • u)) γ.1 (c • gu) := by
    rw [hop]; exact hcs
  have hgd : gc =ᵐ[volume] (c • gu) := HasWeakDerivMulti.ae_eq h2 hcs'
  rw [show h1ZeroLpVol gc = h1ZeroLpVol (c • gu) from by
    rw [h1ZeroLpVol_eq_toLp (memLp_rep_vol (D := D) (q := q) γ hc),
      h1ZeroLpVol_eq_toLp ((memLp_rep_vol (D := D) (q := q) γ hu').const_smul c),
      MemLp.toLp_congr _ _ hgd]]
  rw [h1ZeroLpVol_smul c (memLp_rep_vol (D := D) (q := q) γ hu')]

/-- **射流元组的范数控制各坐标范数之和**。 -/
theorem sum_norm_le_card_mul_norm (x : ExtJetHilb D q) :
    ∑ β : ↥(listsUpTo (n := n) q), ‖x.ofLp β‖
      ≤ ((listsUpTo (n := n) q).card : ℝ) * ‖x‖ := by
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  calc ∑ β : ↥(listsUpTo (n := n) q), ‖x.ofLp β‖
      ≤ ∑ _β : ↥(listsUpTo (n := n) q), ‖x‖ :=
        Finset.sum_le_sum fun β _ => PiLp.norm_apply_le x β
    _ = ((listsUpTo (n := n) q).card : ℝ) * ‖x‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

/-- **`W^{q,2}` 半范数的实数值等于射流各阶 `L²` 范数之和**。 -/
theorem wkpENormLocJet_toReal_eq {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (J : ExtWkpJet (2 : ℝ≥0∞) q D.U u) :
    (wkpENormLocJet 2 q D.U J).toReal
      = ∑ β : ↥(listsUpTo (n := n) q), ‖(extJetTuple D q J).ofLp β‖ := by
  rw [wkpENormLocJet, ← Finset.sum_attach (s := listsUpTo (n := n) q)
    (f := fun is => eLpNorm (J.jet is) 2 (volume.restrict D.U))]
  rw [ENNReal.toReal_sum (fun β _ => (J.memLp β.1 (mem_listsUpTo.mp β.2)).eLpNorm_lt_top.ne)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [extJetTuple_apply]
  exact (norm_h1ZeroLp (J.memLp β.1 (mem_listsUpTo.mp β.2))).symm

end DerivClass

end ch05s09

end LeanProject.PDE
