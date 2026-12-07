import MathNote.PDE.Ch05.S09v_JetCLM
import MathNote.PDE.Ch05.S09f_CLM
import MathNote.PDE.Ch05.S09ad_VSide
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# §5.9 `lemma:ch05-扩张算子-H2连续`：显式 `L²` 尺度连续线性算子 `Φ_γ`

对应 LaTeX：`Chapter-05/section-09.tex`，`lemma:ch05-扩张算子-H2连续`
（陈述与证明，`\textbf{Step 1}`–`\textbf{Step 5}`）。

## 笔记原文（逐字抄录）

> `\begin{lemma}[扩张算子在 H^q 尺度上的连续性]\label{lemma:ch05-扩张算子-H2连续}`
> 设 `U ⊂ ℝⁿ` 开、有界，`q ≥ 0`，`E` 为扩张定理证明中给出的显式延拓算子；
> 设存在常数 `C₀ > 0`，使每个 `u ∈ W^{q,2}(U)` 都满足 `Eu ∈ W^{q,2}(ℝⁿ)`，且
> `‖Eu‖_{H^q(ℝⁿ)} ≤ C₀‖u‖_{H^q(U)}`。
> 则对每个满足 `|γ| ≤ q` 的多重指标 `γ`，存在连续线性算子
> `Φ_γ : ∏_{|β|≤q} L²(U) ⟶ L²(ℝⁿ)`，`‖Φ_γ‖ ≤ C₀`，
> 使对每个 `u ∈ W^{q,2}(U)` 与 `D^βu`（`|β| ≤ q`）在 `U` 上的任意弱导数代表元 `g_β`
> 都有 `Φ_γ(([g_β])_{|β|≤q}) = [D^γEu]`，其中 `[·]` 表示 `L²` 等价类；
> `C₀` 只依赖于 `n`、`q`、`U`，与 `u` 无关。

## 与工程既有声明的分工

* `extOpJet_eq_clm_apply`（`S09v_JetCLM.lean:565`）给的是**逐点函数拓扑**下的
  `T : JetFam n →L[ℝ] (ℝⁿ → ℝ)`，且只覆盖**内部片**（`hint : ∀ i, D.j i = none`）；
* `extOp_memWkpOn_V`（`S09ad_VSide.lean:650`）给的是 `L²` 范数界，但没有算子。

本条补上笔记要的**合取**：定义域是 `ℋ_q := ∏_{|β|≤q}L²(U)`（带 `ℓ²` 积范数，
即笔记的 `ℋ_q`），值域 `L²(ℝⁿ)`，算子范数 `≤ C₀`，且在射流上等于 `[D^γEu]`。

## 载体选择

`JetL2 n U q := PiLp 2 (fun _ : {β // β.length ≤ q} => Lp ℝ 2 (volume.restrict U))`。
`PiLp 2` 的范数正是 `(∑_β ‖f_β‖²)^{1/2}`，与笔记的 `ℋ_q` 范数逐字相同。

`wkpSub n U q` 把 `W^{q,2}(U)` 打包成函数空间 `ℝⁿ → ℝ` 的 `ℝ`-线性子空间
（加法、数乘封闭性由 `extMemWkpOnLoc.add`、`extMemWkpOnLoc.const_mul` 给出），
使射流嵌入成为**线性映射** `jetTuple`／`jetLM`。

## 证明结构（按笔记 Step）与当前状态

| 笔记 Step | 内容 | Lean 声明 | 状态 |
|---|---|---|---|
| Step 1 | `V_q ⊆ ℋ_q` 是线性子空间 | `wkpSub`、`jetTuple`、`jetLM` | ✅ |
| Step 2 | `V_q → L²(ℝⁿ)` 良定义（与见证无关） | `jetPsi_wd` | ✅ |
| Step 2 | 线性性 | `jetPsi_val_add`、`jetPsi_val_smul` | ✅ |
| Step 3 | `‖Ψ_γ‖ ≤ C₀` | `jetPsi_norm_le` | ✅ |
| Step 4 | 连续线性扩张 + 正交投影 `Φ_γ` | `jetPsiExt`、`jetPsiExt_norm_le`、`jetPhi`（`S09ai_JetCLMFin.lean`） | ✅ |
| Step 5 | `Φ_γ(([D^βu])) = [D^γEu]` | `jetPhi_apply_jet`、`jetPhi_apply_of_jetLM_eq`、`exists_jetPhi`（`S09ai_JetCLMFin.lean`） | ✅ |

**Step 4–5 已由 `S09ai_JetCLMFin.lean` 完成**：那里用 `LinearMap.extendOfNorm` 把
`Ψ_γ` 从 `V_q` 延拓到闭包 `V_q.topologicalClosure`、与
`Submodule.orthogonalProjectionOnto` 复合得到 `Φ_γ`，`exists_jetPhi` 打包了笔记的
`∃ Φ, ‖Φ‖ ≤ C₀ ∧ ∀u, Φ([D^βu]) = [D^γEu]`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal BigOperators

namespace LeanProject.PDE

namespace ch05s09

variable {n : ℕ}

/-- 射流指标：`|β| ≤ q` 的多重指标。 -/
abbrev JetIdx (n : ℕ) (q : ℕ) := {β : MultiIndex n // β.length ≤ q}

/-- `ℋ_q := ∏_{|β|≤q} L²(U)`，带 `ℓ²` 积范数（= 笔记 `lemma:ch05-扩张算子-H2连续`
中的 `ℋ_q`，`‖(f_β)‖ = (∑_β ‖f_β‖²_{L²(U)})^{1/2}`）。 -/
noncomputable abbrev JetL2 (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (q : ℕ) :=
  PiLp 2 (fun _ : JetIdx n q => Lp ℝ 2 (volume.restrict U))


/-- 射流指标有限：{β // β.length ≤ q} ⊆ listsUpTo q。 -/
instance jetIdxFintype (n q : ℕ) : Fintype (JetIdx n q) :=
  Fintype.ofFinset (p := {β : MultiIndex n | β.length ≤ q}) (listsUpTo (n := n) q)
    (fun β => mem_listsUpTo (n := n))
/-- `L²(ℝⁿ)`。 -/
noncomputable abbrev L2univ (n : ℕ) :=
  Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-- **`W^{q,2}(U)` 作为函数空间的线性子空间**（笔记的 `W^{q,2}(U)`）。

载体是 `extMemWkpOnLoc 2 q U u`；加法与数乘封闭性分别来自
`extMemWkpOnLoc.add` 与 `extMemWkpOnLoc.const_mul`，零元来自 `MemWkpOn.zero`。 -/
noncomputable def wkpSub (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (q : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ) where
  carrier := {u | extMemWkpOnLoc 2 q U u}
  add_mem' := by
    intro u v hu hv
    exact extMemWkpOnLoc.add (by norm_num : (1 : ℝ≥0∞) ≤ 2) hu hv
  zero_mem' := by
    simpa using extMemWkpOnLoc.of_memWkpOn (memWkpOn_zero (2 : ℝ≥0∞) q U)
  smul_mem' := by
    intro c u hu
    exact extMemWkpOnLoc.const_mul (by norm_num : (1 : ℝ≥0∞) ≤ 2) c hu

/-- `wkpSub` 的成员性（载体谓词的展开形式）。 -/
theorem wkpSub_coe_mem {U : Set (EuclideanSpace ℝ (Fin n))} {q : ℕ}
    (u : wkpSub n U q) : extMemWkpOnLoc 2 q U (u : EuclideanSpace ℝ (Fin n) → ℝ) := u.2

/-- **射流元组** `u ↦ ([D^βu])_{|β|≤q} ∈ ℋ_q`。 -/
noncomputable def jetTuple {U : Set (EuclideanSpace ℝ (Fin n))} {q : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc 2 q U u) : JetL2 n U q :=
  WithLp.toLp 2 fun β : JetIdx n q =>
    MemLp.toLp ((extWkpJetOf hu).jet β.1) ((extWkpJetOf hu).memLp β.1 β.2)

/-- **射流嵌入** `W^{q,2}(U) → ℋ_q`，`u ↦ ([D^βu])_{|β|≤q}`。 -/
noncomputable def jetLM (n : ℕ) {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (q : ℕ) : wkpSub n U q →ₗ[ℝ] JetL2 n U q where
  toFun u := jetTuple (u : EuclideanSpace ℝ (Fin n) → ℝ) (wkpSub_coe_mem u)
  map_add' u v := by
    refine PiLp.ext (fun β => ?_)
    simp only [PiLp.add_apply, jetTuple]
    rw [← MemLp.toLp_add ((extWkpJetOf (wkpSub_coe_mem u)).memLp β.1 β.2)
      ((extWkpJetOf (wkpSub_coe_mem v)).memLp β.1 β.2)]
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp ((extWkpJetOf (wkpSub_coe_mem (u + v))).memLp β.1 β.2),
      MemLp.coeFn_toLp (MemLp.add ((extWkpJetOf (wkpSub_coe_mem u)).memLp β.1 β.2)
        ((extWkpJetOf (wkpSub_coe_mem v)).memLp β.1 β.2)),
      ExtWkpJet.eq_jet (Ω := U) hUo (p := (2 : ℝ≥0∞)) (by norm_num)
        (extWkpJetOf (wkpSub_coe_mem (u + v)))
        ((extWkpJetOf (wkpSub_coe_mem u)).add (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          (extWkpJetOf (wkpSub_coe_mem v)))
        β.1 β.2] with x h1 h2 h3
    rw [h1, h2]
    exact h3
  map_smul' c u := by
    refine PiLp.ext (fun β => ?_)
    simp only [PiLp.smul_apply, jetTuple]
    rw [RingHom.id_apply,
      ← MemLp.toLp_const_smul c ((extWkpJetOf (wkpSub_coe_mem u)).memLp β.1 β.2)]
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp ((extWkpJetOf (wkpSub_coe_mem (c • u))).memLp β.1 β.2),
      MemLp.coeFn_toLp (((extWkpJetOf (wkpSub_coe_mem u)).memLp β.1 β.2).const_smul c),
      ExtWkpJet.eq_jet (Ω := U) hUo (p := (2 : ℝ≥0∞)) (by norm_num)
        (extWkpJetOf (wkpSub_coe_mem (c • u)))
        ((extWkpJetOf (wkpSub_coe_mem u)).const_mul (by norm_num : (1 : ℝ≥0∞) ≤ 2) c)
        β.1 β.2] with x h1 h2 h3
    rw [h1, h2]
    exact h3

/-! ## 主定理 -/

section Main

variable [NeZero n]

/-- 见证无关性（笔记 Step 2）：`jetLM u = jetLM v` 时 `[D^γEu] = [D^γEv]`。

证明按笔记：射流的 `[]` 阶相等（`u =ᵐ v` 于 `U`）⟹ `Eu =ᵐ Ev` 于 `ℝⁿ`
（`extOp_ae_eq_of_ae_eq`）⟹ 两个 `γ` 阶弱导数代表元 a.e. 相等
（弱导数唯一性，`ExtWkpJet.eq_jet_of_ae_eq`）。 -/
theorem jetPsi_wd (q : ℕ) (D : ExtOpData (n := n) q) (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {γ : MultiIndex n} (hγ : γ.length ≤ q) {u v : wkpSub n D.U q}
    (huv : jetLM n hUo q u = jetLM n hUo q v) :
    MemLp.toLp ((extWkpJetOf (hmem (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (wkpSub_coe_mem u))).jet γ)
        ((extWkpJetOf (hmem (u : EuclideanSpace ℝ (Fin n) → ℝ)
          (wkpSub_coe_mem u))).memLp γ hγ)
      = MemLp.toLp ((extWkpJetOf (hmem (v : EuclideanSpace ℝ (Fin n) → ℝ)
          (wkpSub_coe_mem v))).jet γ)
        ((extWkpJetOf (hmem (v : EuclideanSpace ℝ (Fin n) → ℝ)
          (wkpSub_coe_mem v))).memLp γ hγ) := by
  classical
  -- (1) 射流的 `[]` 阶相等
  have h0 : (jetTuple (u : EuclideanSpace ℝ (Fin n) → ℝ) (wkpSub_coe_mem u))
        ⟨[], Nat.zero_le q⟩
      = (jetTuple (v : EuclideanSpace ℝ (Fin n) → ℝ) (wkpSub_coe_mem v))
        ⟨[], Nat.zero_le q⟩ :=
    congrArg (fun F : JetL2 n D.U q => F ⟨[], Nat.zero_le q⟩) huv
  -- (2) `u =ᵐ v` 于 `U`
  have hfun : (u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict D.U]
      (v : EuclideanSpace ℝ (Fin n) → ℝ) := by
    have h1 := (MemLp.coeFn_toLp ((extWkpJetOf (wkpSub_coe_mem u)).memLp
      ([] : MultiIndex n) (Nat.zero_le q))).symm
    have h2 := MemLp.coeFn_toLp ((extWkpJetOf (wkpSub_coe_mem v)).memLp
      ([] : MultiIndex n) (Nat.zero_le q))
    have h3 : (extWkpJetOf (wkpSub_coe_mem u)).jet [] =ᵐ[volume.restrict D.U]
        (extWkpJetOf (wkpSub_coe_mem v)).jet [] :=
      h1.trans ((Lp.ext_iff.mp h0).trans h2)
    simpa only [(extWkpJetOf (wkpSub_coe_mem u)).nil,
      (extWkpJetOf (wkpSub_coe_mem v)).nil] using h3
  -- (3) `Eu =ᵐ Ev` 于 `ℝⁿ`
  have hu_mem : MemLp (u : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict D.U) := by
    have h := (extWkpJetOf (wkpSub_coe_mem u)).memLp ([] : MultiIndex n) (Nat.zero_le q)
    rwa [(extWkpJetOf (wkpSub_coe_mem u)).nil] at h
  have hv_mem : MemLp (v : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict D.U) := by
    have h := (extWkpJetOf (wkpSub_coe_mem v)).memLp ([] : MultiIndex n) (Nat.zero_le q)
    rwa [(extWkpJetOf (wkpSub_coe_mem v)).nil] at h
  have hop : D.op (u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      D.op (v : EuclideanSpace ℝ (Fin n) → ℝ) :=
    extOp_ae_eq_of_ae_eq D hu_mem.aestronglyMeasurable hv_mem.aestronglyMeasurable
      hu_mem hv_mem hfun
  -- (4) `γ` 阶弱导数代表元 a.e. 相等
  refine Lp.ext ?_
  filter_upwards [MemLp.coeFn_toLp ((extWkpJetOf (hmem _ (wkpSub_coe_mem u))).memLp γ hγ),
    MemLp.coeFn_toLp ((extWkpJetOf (hmem _ (wkpSub_coe_mem v))).memLp γ hγ),
    ExtWkpJet.eq_jet_of_ae_eq (Ω := Set.univ) isOpen_univ (p := (2 : ℝ≥0∞))
      (q := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) (by simpa only [Measure.restrict_univ] using hop)
      (extWkpJetOf (hmem _ (wkpSub_coe_mem u)))
      (extWkpJetOf (hmem _ (wkpSub_coe_mem v))) γ hγ] with x h1 h2 h3
  rw [h1, h2]
  exact h3

/-- `val` 对加法线性（笔记 Step 2 的线性性部分）：`[D^γE(u+v)] = [D^γEu] + [D^γEv]`。 -/
theorem jetPsi_val_add (q : ℕ) (D : ExtOpData (n := n) q) (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {γ : MultiIndex n} (hγ : γ.length ≤ q) (u v : wkpSub n D.U q) :
    MemLp.toLp ((extWkpJetOf (hmem _ (wkpSub_coe_mem (u + v)))).jet γ)
        ((extWkpJetOf (hmem _ (wkpSub_coe_mem (u + v)))).memLp γ hγ)
      = MemLp.toLp ((extWkpJetOf (hmem _ (wkpSub_coe_mem u))).jet γ)
          ((extWkpJetOf (hmem _ (wkpSub_coe_mem u))).memLp γ hγ)
        + MemLp.toLp ((extWkpJetOf (hmem _ (wkpSub_coe_mem v))).jet γ)
          ((extWkpJetOf (hmem _ (wkpSub_coe_mem v))).memLp γ hγ) := by
  classical
  rw [← MemLp.toLp_add ((extWkpJetOf (hmem _ (wkpSub_coe_mem u))).memLp γ hγ)
    ((extWkpJetOf (hmem _ (wkpSub_coe_mem v))).memLp γ hγ)]
  refine Lp.ext ?_
  have hfun : D.op ((u + v : wkpSub n D.U q) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict Set.univ]
        (D.op (u : EuclideanSpace ℝ (Fin n) → ℝ) + D.op (v : EuclideanSpace ℝ (Fin n) → ℝ)) := by
    rw [Measure.restrict_univ]
    exact Filter.EventuallyEq.of_eq (extOp_add D (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (v : EuclideanSpace ℝ (Fin n) → ℝ))
  filter_upwards [MemLp.coeFn_toLp ((extWkpJetOf (hmem _ (wkpSub_coe_mem (u + v)))).memLp γ hγ),
    MemLp.coeFn_toLp (MemLp.add ((extWkpJetOf (hmem _ (wkpSub_coe_mem u))).memLp γ hγ)
      ((extWkpJetOf (hmem _ (wkpSub_coe_mem v))).memLp γ hγ)),
    ExtWkpJet.eq_jet_of_ae_eq (Ω := Set.univ) isOpen_univ (p := (2 : ℝ≥0∞))
      (q := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hfun
      (extWkpJetOf (hmem _ (wkpSub_coe_mem (u + v))))
      ((extWkpJetOf (hmem _ (wkpSub_coe_mem u))).add (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        (extWkpJetOf (hmem _ (wkpSub_coe_mem v)))) γ hγ] with x h1 h2 h3
  rw [h1, h2]
  exact h3

/-- `val` 对数乘线性。 -/
theorem jetPsi_val_smul (q : ℕ) (D : ExtOpData (n := n) q) (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {γ : MultiIndex n} (hγ : γ.length ≤ q) (c : ℝ) (u : wkpSub n D.U q) :
    MemLp.toLp ((extWkpJetOf (hmem _ (wkpSub_coe_mem (c • u)))).jet γ)
        ((extWkpJetOf (hmem _ (wkpSub_coe_mem (c • u)))).memLp γ hγ)
      = c • MemLp.toLp ((extWkpJetOf (hmem _ (wkpSub_coe_mem u))).jet γ)
          ((extWkpJetOf (hmem _ (wkpSub_coe_mem u))).memLp γ hγ) := by
  classical
  rw [← MemLp.toLp_const_smul c ((extWkpJetOf (hmem _ (wkpSub_coe_mem u))).memLp γ hγ)]
  refine Lp.ext ?_
  have hfun : D.op ((c • u : wkpSub n D.U q) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict Set.univ] (c • D.op (u : EuclideanSpace ℝ (Fin n) → ℝ)) := by
    rw [Measure.restrict_univ]
    exact Filter.EventuallyEq.of_eq (extOp_smul D c (u : EuclideanSpace ℝ (Fin n) → ℝ))
  filter_upwards [MemLp.coeFn_toLp ((extWkpJetOf (hmem _ (wkpSub_coe_mem (c • u)))).memLp γ hγ),
    MemLp.coeFn_toLp (((extWkpJetOf (hmem _ (wkpSub_coe_mem u))).memLp γ hγ).const_smul c),
    ExtWkpJet.eq_jet_of_ae_eq (Ω := Set.univ) isOpen_univ (p := (2 : ℝ≥0∞))
      (q := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hfun
      (extWkpJetOf (hmem _ (wkpSub_coe_mem (c • u))))
      ((extWkpJetOf (hmem _ (wkpSub_coe_mem u))).const_mul (by norm_num : (1 : ℝ≥0∞) ≤ 2) c)
      γ hγ] with x h1 h2 h3
  rw [h1, h2]
  exact h3

/-- **范数界（笔记 Step 3）**：`‖[D^γEu]‖_{L²(ℝⁿ)} ≤ C₀‖([D^βu])‖_{ℋ_q}`。

由笔记的假设 `‖Eu‖_{H^q} ≤ C₀‖u‖_{H^q}` 与「`γ` 阶分量被 `H^q` 范数控制」
（`PiLp.norm_apply_le`：单个分量的 `L²` 范数不超过 `ℓ²` 积范数）。 -/
theorem jetPsi_norm_le (q : ℕ) (D : ExtOpData (n := n) q) (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {C₀ : ℝ}
    (hbound : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc 2 q D.U u),
      ‖jetTuple (D.op u) (hmem u hu)‖ ≤ C₀ * ‖jetTuple u hu‖)
    {γ : MultiIndex n} (hγ : γ.length ≤ q) (u : wkpSub n D.U q) :
    ‖MemLp.toLp ((extWkpJetOf (hmem (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (wkpSub_coe_mem u))).jet γ)
        ((extWkpJetOf (hmem (u : EuclideanSpace ℝ (Fin n) → ℝ)
          (wkpSub_coe_mem u))).memLp γ hγ)‖
      ≤ C₀ * ‖jetTuple (u : EuclideanSpace ℝ (Fin n) → ℝ) (wkpSub_coe_mem u)‖ := by
  have hcomp : ‖MemLp.toLp ((extWkpJetOf (hmem (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (wkpSub_coe_mem u))).jet γ)
        ((extWkpJetOf (hmem (u : EuclideanSpace ℝ (Fin n) → ℝ)
          (wkpSub_coe_mem u))).memLp γ hγ)‖
      ≤ ‖jetTuple (D.op (u : EuclideanSpace ℝ (Fin n) → ℝ)) (hmem _ (wkpSub_coe_mem u))‖ := by
    have h := PiLp.norm_apply_le
      (x := jetTuple (D.op (u : EuclideanSpace ℝ (Fin n) → ℝ)) (hmem _ (wkpSub_coe_mem u)))
      ⟨γ, hγ⟩
    simpa only [jetTuple, WithLp.toLp_ofLp] using h
  exact hcomp.trans (hbound _ (wkpSub_coe_mem u))

end Main

end ch05s09

end LeanProject.PDE
