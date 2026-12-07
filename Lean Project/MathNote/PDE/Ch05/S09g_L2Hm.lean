import MathNote.PDE.Ch05.S09f_CLM
import MathNote.PDE.TimeCalculus.HmSpace
import MathNote.PDE.TimeCalculus.HmDerivLpTime

/-!
# 第 5 章 §9 定理 4：`t ↦ ‖ū(t)‖_{H^{m+2}}` 的可测性与 `ū ∈ L²(0,T;H^{m+2})`

对应 LaTeX：`contents/Chapter-05/section-09.tex`，`theorem:ch05-更好空间映射`（L327–379），
以及其证明第 1 步（L344–356）。

`S09f_CLM.lean` 已把 `ū = Eu` 做成 `L²(U) →L[ℝ] L²(ℝⁿ)` 的连续线性算子，并证了
`ū' = E(u')`（`L²` 层）。本文件补它缺的最后一块：把**逐时刻**的 `H^{m+2}` 界
（`extOp_memWkpOn_uniform_succ`）升成 `t` 上的 `L²(0,T;H^{m+2})` 归属与范数估计。
按笔记的三步，这属于第 1 步的定量部分（第 350 行的不等式）。

## 本文件交付

| 内容 | Lean 声明 |
|---|---|
| **`ū = Eu` 紧支撑**（笔记 L365「延拓 `ū = Eu` 在 `V` 中有紧支集」） | `extOp_piece_hasCompactSupport`、`extOp_hasCompactSupport` |
| 逐时刻 `H^{m+2}` 成员性 | `memWkpOn_extOp_of_loc` |
| **逐时刻 `H^{m+2}` 界**（`hmENorm` 形式，常数与 `t` 无关） | `extOp_hmENorm_le` |
| `hmENorm` 的**有限和**分解（`L²` 半范数之和） | `hmENorm_toReal_eq_sum_hmzDerivRep` |
| **可测性**：各阶弱导数类强可测 ⟹ `t ↦ ‖V(t)‖_{H^k}` 可测 | `aestronglyMeasurable_hmENorm_of_derivClass` |
| 上一行在 `ū = Eu` 上的实例 | `aestronglyMeasurable_hmENorm_extOp` |
| **`L²(0,T;H^{m+2})` 归属 + 范数估计** | `extOp_memLp_hmENormTime` |
| `ū ∈ L²(0,T;H^{m+2}(ℝⁿ))`（谓词 `MemL2HmTime` 形式） | `extOp_memL2HmTime` |

## 「有限个 eLpNorm 之和」这一步（任务 1 的核心）

`H^{m+2}` 半范数在本库是 `hmENorm Ω k w`（`OtherSpaces.lean:4407`），它是
`wkpENorm 2 k Ω w` 的上确界，而 `wkpENorm` 按定义就是

```text
∑_{|α| ≤ k} ‖D^α w‖_{L²(Ω)}
```

（有限和，每项一个 `eLpNorm`，`WeakDeriv/WkpNorm.lean:27`）。故
`hmENorm_toReal_eq_sum_hmzDerivRep` 把 `t ↦ ‖ū(t)‖_{H^{m+2}}` 逐点写成
`∑_α (t ↦ ‖[D^α ū(t)]‖)` 的有限和；只要每个 `t ↦ [D^α ū(t)]` 在 `L²(ℝⁿ)` 中强可测，
由「强可测 ⟹ 范数可测」（`AEStronglyMeasurable.norm`）与有限和
（`Finset.aestronglyMeasurable_sum`）即得 `t ↦ ‖ū(t)‖_{H^{m+2}}` 可测。
这就是 `aestronglyMeasurable_hmENorm_of_derivClass`，**不建任何 bundled 空间**。

## 剩余的实质缺口（诚实声明）

`aestronglyMeasurable_hmENorm_extOp` 的类层假设

```text
∀ α, AEStronglyMeasurable (fun t => [D^α (Eu(t))]) μ
```

是把 `u` 的导数类可测性搬到 `ū` 上。这一步需要**高阶链式法则**：本库的弱导数链式法则
`proposition_ch05_weak_chain_rule`（`Ch05/S03f_ChainRule.lean:299`）只到**一阶**；
`ExtOpData.op` 的公式含 `C^{m+1}` 微分同胚 `Ψ l` 的复合、`reflectHalfSpace` 与光滑系数
的乘积（`Ch05/S04w_LinOp.lean:113`），故 `D^α(Eu)` 是有限个 `(D^β u)∘Φ` 乘光滑系数之和，
`|α| ≤ m+2` 时需要 `|β| ≤ m+2` 的链式法则。这条链式法则本库没有，故本文件把它作为
**显式假设**保留（而非并入结论）。

因此本章的结论是：任务 2 无条件成立；任务 1 归约到上述类层强可测性这一条。
-/

set_option maxHeartbeats 2000000

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

open otherSpaces

namespace ch05s09

variable {n : ℕ}

/-! ## 1. 延拓 `ū = Eu` 的紧支撑性（笔记第 365 行） -/

section Support

variable [NeZero n] {M : ℕ} (D : ExtOpData (n := n) M)

/-- 单片 `D.piece i u` 是 `θ i` 乘一个函数。 -/
theorem extOp_piece_eq_mul (i : Fin D.N) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, D.piece i u = fun x => D.θ i x * g x := by
  cases hji : D.j i with
  | none => exact ⟨u, by simp only [ExtOpData.piece, hji]⟩
  | some l =>
      exact ⟨fun x => reflectHalfSpace M D.c (D.halfFun i l u) ((D.Ψ l) x),
        by simp only [ExtOpData.piece, hji]⟩

/-- **单片紧支撑**（`P_i u = θ_i · g`，`θ_i` 紧支撑）。 -/
theorem extOp_piece_hasCompactSupport (i : Fin D.N) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasCompactSupport (D.piece i u) := by
  obtain ⟨g, hg⟩ := extOp_piece_eq_mul D i u
  rw [hg]
  refine HasCompactSupport.of_support_subset_isCompact (D.θc i).isCompact ?_
  intro x hx
  by_contra hcon
  refine hx ?_
  show D.θ i x * g x = 0
  rw [image_eq_zero_of_notMem_tsupport hcon, zero_mul]

/-- **`ū = Eu` 紧支撑**（笔记第 365 行「延拓 `ū = Eu` 在 `V` 中有紧支集」）。

`D.op u = ∑_i P_i u`，每片 `P_i u = θ_i · (…)`，故
`tsupport (D.op u) ⊆ ⋃_i tsupport (θ i)`，后者紧（有限个紧集的并）。 -/
theorem extOp_hasCompactSupport (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasCompactSupport (D.op u) := by
  refine HasCompactSupport.intro' (K := ⋃ i : Fin D.N, tsupport (D.θ i)) ?_ ?_ ?_
  · exact isCompact_iUnion (fun i => (D.θc i).isCompact)
  · exact isClosed_iUnion_of_finite (fun i => isClosed_tsupport (D.θ i))
  · intro x hx
    have hθ : ∀ i : Fin D.N, D.θ i x = 0 := fun i =>
      image_eq_zero_of_notMem_tsupport (fun hc => hx (Set.mem_iUnion.mpr ⟨i, hc⟩))
    have hpiece : ∀ i : Fin D.N, D.piece i u x = 0 := by
      intro i
      obtain ⟨g, hg⟩ := extOp_piece_eq_mul D i u
      rw [hg]
      show D.θ i x * g x = 0
      rw [hθ i, zero_mul]
    exact Finset.sum_eq_zero (fun i _ => hpiece i)

end Support

/-! ## 2. 逐时刻的 `H^{m+2}` 界（`hmENorm` 形式，常数与 `t` 无关） -/

section PerTime

variable [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))

/-- **逐时刻的 `H^{m+2}` 成员性**：`u(t) ∈ H^{m+2}(U) ⟹ ū(t) = E u(t) ∈ H^{m+2}(ℝⁿ)`。 -/
theorem memWkpOn_extOp_of_loc (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : extMemWkpOnLoc 2 (m + 1 + 1) D.U u) :
    MemWkpOn 2 (m + 1 + 1) Set.univ (D.op u) := by
  obtain ⟨_, _, hC⟩ := extOp_memWkpOn_uniform_succ (n := n) (m := m) D hUb hC1
  exact (hC u hu).choose

/-- **逐时刻的 `H^{m+2}` 界**（笔记第 350 行的定量部分，第 `t` 个时刻）。

反射阶取 `m + 1` 时 `E` 把 `H^{m+2}(U)` 送到 `H^{m+2}(ℝⁿ)`，且
`‖E u‖_{H^{m+2}(ℝⁿ)} ≤ C ‖u‖_{H^{m+2}(U)}`，`C` 只依赖 `E` 的固定数据。
这是 `extOp_memWkpOn_uniform_succ` 的 `hmENorm`（即笔记的 `‖·‖_{H^{m+2}}`）形式。 -/
theorem extOp_hmENorm_le (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc 2 (m + 1 + 1) D.U u),
      (hmENorm Set.univ (m + 1 + 1) (D.op u)).toReal
        ≤ C * (wkpENormLoc 2 (m + 1 + 1) D.U u hu).toReal := by
  obtain ⟨C, hC0, hC⟩ := extOp_memWkpOn_uniform_succ (n := n) (m := m) D hUb hC1
  refine ⟨C, hC0, fun u hu => ?_⟩
  obtain ⟨h, hle⟩ := hC u hu
  have hEq : hmENorm Set.univ (m + 1 + 1) (D.op u)
      = wkpENorm 2 (m + 1 + 1) Set.univ (D.op u) h := hmz_hmENorm_eq h
  have htop : wkpENormLoc 2 (m + 1 + 1) D.U u hu < ⊤ := by
    rw [wkpENormLoc]
    exact wkpENormLocJet_lt_top _
  have hfin : ENNReal.ofReal C * wkpENormLoc 2 (m + 1 + 1) D.U u hu ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop.ne
  rw [hEq]
  calc (wkpENorm 2 (m + 1 + 1) Set.univ (D.op u) h).toReal
      ≤ (ENNReal.ofReal C * wkpENormLoc 2 (m + 1 + 1) D.U u hu).toReal :=
        ENNReal.toReal_mono hfin hle
    _ = C * (wkpENormLoc 2 (m + 1 + 1) D.U u hu).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0.le]

end PerTime

/-! ## 3. 可测性：`H^k` 半范数是有限个 `L²` 半范数之和 -/

/-- **`hmENorm` 的有限和分解**：成员时刻处

```text
‖w‖_{H^k} = ∑_{|α| ≤ k} ‖D^α w‖_{L²}，
```

其中 `D^α w` 取 `hmzDerivRep`（与 `wkpENorm` 相同的 `Classical.choose` 代表）。 -/
theorem hmENorm_toReal_eq_sum_hmzDerivRep {k : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ}
    (ht : MemHkOn k Set.univ (V t)) :
    (hmENorm Set.univ k (V t)).toReal
      = ∑ α : ↥(listsUpTo (n := n) k),
          (l2ENorm Set.univ (hmzDerivRep Set.univ k V α t)).toReal := by
  classical
  have hsummand : ∀ is ∈ (listsUpTo (n := n) k).attach,
      eLpNorm (Classical.choose (ht.toMemWkpOn is.1 (mem_listsUpTo.mp is.2))) 2
          (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin n))))
        = l2ENorm Set.univ (hmzDerivRep Set.univ k V is t) := by
    rintro ⟨l, hl⟩ -
    rw [hmzDerivRep_of_mem (Ω := Set.univ) (u := V) ⟨l, hl⟩ ht]
    rfl
  have hfin : ∀ is ∈ (listsUpTo (n := n) k).attach,
      l2ENorm Set.univ (hmzDerivRep Set.univ k V is t) ≠ ⊤ :=
    fun is _ => (memLp_hmzDerivRep is ht).eLpNorm_lt_top.ne
  rw [hmz_hmENorm_eq ht, wkpENorm]
  rw [Finset.sum_congr rfl hsummand]
  rw [ENNReal.toReal_sum hfin]
  rw [Finset.univ_eq_attach]

/-- **`t ↦ ‖V(t)‖_{H^k}` 可测**（任务 1 的「有限和」这一步）。

设对 a.e. `t` 有 `V(t) ∈ H^k(ℝⁿ)`，且每个 `α` 阶弱导数类 `t ↦ [D^α V(t)]` 在
`L²(ℝⁿ)` 中强可测。则 `t ↦ ‖V(t)‖_{H^k}` 可测。

证明：`hmENorm_toReal_eq_sum_hmzDerivRep` 把它写成有限和
`∑_α (t ↦ ‖[D^α V(t)]‖)`；每项由「强可测 ⟹ 范数可测」得到，有限和仍可测。 -/
theorem aestronglyMeasurable_hmENorm_of_derivClass {k : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {μ : Measure ℝ}
    (hV : ∀ᵐ t ∂μ, MemHkOn k Set.univ (V t))
    (hcls : ∀ α : ↥(listsUpTo (n := n) k),
      AEStronglyMeasurable (fun t => h1ZeroLp Set.univ (hmzDerivRep Set.univ k V α t)) μ) :
    AEStronglyMeasurable (fun t => (hmENorm Set.univ k (V t)).toReal) μ := by
  classical
  have hterm : ∀ α : ↥(listsUpTo (n := n) k),
      AEStronglyMeasurable
        (fun t => (l2ENorm Set.univ (hmzDerivRep Set.univ k V α t)).toReal) μ := by
    intro α
    have h1 : AEStronglyMeasurable
        (fun t => ‖h1ZeroLp Set.univ (hmzDerivRep Set.univ k V α t)‖) μ := (hcls α).norm
    refine h1.congr ?_
    filter_upwards [hV] with t ht
    rw [norm_h1ZeroLp (memLp_hmzDerivRep α ht)]
  have hsumFun : AEStronglyMeasurable
      (∑ α : ↥(listsUpTo (n := n) k),
        fun t => (l2ENorm Set.univ (hmzDerivRep Set.univ k V α t)).toReal) μ :=
    Finset.aestronglyMeasurable_sum Finset.univ (fun α _ => hterm α)
  have hsumEq : (∑ α : ↥(listsUpTo (n := n) k),
        fun t => (l2ENorm Set.univ (hmzDerivRep Set.univ k V α t)).toReal)
      = fun t => ∑ α : ↥(listsUpTo (n := n) k),
          (l2ENorm Set.univ (hmzDerivRep Set.univ k V α t)).toReal := by
    funext t
    rw [Finset.sum_apply]
  refine (hsumEq ▸ hsumFun).congr ?_
  filter_upwards [hV] with t ht
  exact (hmENorm_toReal_eq_sum_hmzDerivRep ht).symm

/-- **任务 1 在 `ū = Eu` 上的实例**：若每个 `α` 阶弱导数类 `t ↦ [D^α ū(t)]`
在 `L²(ℝⁿ)` 中强可测，则 `t ↦ ‖ū(t)‖_{H^{m+2}}` 可测。

（这条类层假设就是文件头「剩余的实质缺口」：把 `u` 的导数类可测性搬到 `ū` 上需要
`m+2` 阶链式法则，本库只有一阶。） -/
theorem aestronglyMeasurable_hmENorm_extOp [NeZero n] {m : ℕ}
    (D : ExtOpData (n := n) (m + 1))
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {T : ℝ}
    (hV : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemHkOn (m + 1 + 1) Set.univ (D.op (u t)))
    (hcls : ∀ α : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable
        (fun t => h1ZeroLp Set.univ
          (hmzDerivRep Set.univ (m + 1 + 1) (fun t => D.op (u t)) α t))
        (volume.restrict (Set.Ioo 0 T))) :
    AEStronglyMeasurable
      (fun t => (hmENorm Set.univ (m + 1 + 1) (D.op (u t))).toReal)
      (volume.restrict (Set.Ioo 0 T)) :=
  aestronglyMeasurable_hmENorm_of_derivClass hV hcls

/-! ## 4. `L²(0,T;H^{m+2})` 归属与范数估计（任务 2） -/

section L2Hm

variable [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))

/-- **任务 2：`ū ∈ L²(0,T;H^{m+2}(ℝⁿ))` 与范数估计**（笔记第 350 行）。

设对每个 `t` 有 `u(t) ∈ H^{m+2}(U)`、`t ↦ ‖u(t)‖_{H^{m+2}(U)} ∈ L²(0,T)`，且
`t ↦ ‖ū(t)‖_{H^{m+2}(ℝⁿ)}` 可测（第 3 节）。则

```text
‖ū‖_{L²(0,T;H^{m+2}(ℝⁿ))} ≤ C ‖u‖_{L²(0,T;H^{m+2}(U))}，
```

`C` 与 `u`、`T` 无关（只依赖 `E` 的固定数据）。

证明：逐时刻界 `extOp_hmENorm_le` 加 `eLpNorm_mono_real` 与 `eLpNorm_const_smul`。 -/
theorem extOp_memLp_hmENormTime (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ t, extMemWkpOnLoc 2 (m + 1 + 1) D.U (u t))
    (hmeas : AEStronglyMeasurable
      (fun t => (hmENorm Set.univ (m + 1 + 1) (D.op (u t))).toReal)
      (volume.restrict (Set.Ioo 0 T)))
    (huLp : MemLp (fun t => (wkpENormLoc 2 (m + 1 + 1) D.U (u t) (hu t)).toReal) 2
      (volume.restrict (Set.Ioo 0 T))) :
    MemLp (fun t => (hmENorm Set.univ (m + 1 + 1) (D.op (u t))).toReal) 2
        (volume.restrict (Set.Ioo 0 T)) ∧
      ∃ C : ℝ, 0 < C ∧
        eLpNorm (fun t => (hmENorm Set.univ (m + 1 + 1) (D.op (u t))).toReal) 2
            (volume.restrict (Set.Ioo 0 T))
          ≤ ENNReal.ofReal C *
              eLpNorm (fun t => (wkpENormLoc 2 (m + 1 + 1) D.U (u t) (hu t)).toReal) 2
                (volume.restrict (Set.Ioo 0 T)) := by
  obtain ⟨C, hC0, hC⟩ := extOp_hmENorm_le (n := n) (m := m) D hUb hC1
  have hptN : ∀ t, ‖(hmENorm Set.univ (m + 1 + 1) (D.op (u t))).toReal‖
      ≤ C * ‖(wkpENormLoc 2 (m + 1 + 1) D.U (u t) (hu t)).toReal‖ := by
    intro t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg ENNReal.toReal_nonneg]
    exact hC (u t) (hu t)
  have hpt : ∀ t, ‖(hmENorm Set.univ (m + 1 + 1) (D.op (u t))).toReal‖
      ≤ C * (wkpENormLoc 2 (m + 1 + 1) D.U (u t) (hu t)).toReal := by
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact hC (u t) (hu t)
  refine ⟨MemLp.of_le_mul huLp hmeas (Filter.Eventually.of_forall hptN), C, hC0, ?_⟩
  have h1 : eLpNorm (fun t => (hmENorm Set.univ (m + 1 + 1) (D.op (u t))).toReal) 2
        (volume.restrict (Set.Ioo 0 T))
      ≤ eLpNorm (fun t => C * (wkpENormLoc 2 (m + 1 + 1) D.U (u t) (hu t)).toReal) 2
        (volume.restrict (Set.Ioo 0 T)) :=
    eLpNorm_mono_real hmeas hpt
  have h2 : eLpNorm (fun t => C * (wkpENormLoc 2 (m + 1 + 1) D.U (u t) (hu t)).toReal) 2
        (volume.restrict (Set.Ioo 0 T))
      = ENNReal.ofReal C *
          eLpNorm (fun t => (wkpENormLoc 2 (m + 1 + 1) D.U (u t) (hu t)).toReal) 2
            (volume.restrict (Set.Ioo 0 T)) := by
    have hfun : (fun t => C * (wkpENormLoc 2 (m + 1 + 1) D.U (u t) (hu t)).toReal)
        = C • (fun t => (wkpENormLoc 2 (m + 1 + 1) D.U (u t) (hu t)).toReal) := by
      funext t
      rw [Pi.smul_apply, smul_eq_mul]
    rw [hfun, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hC0.le]
  rw [h2] at h1
  exact h1

/-- **`ū` 的 `L²(0,T;H^{m+2}(ℝⁿ))` 归属（四项分开陈述）**。

即本库谓词 `MemL2HmTime Set.univ T (m+2) (fun t => D.op (u t))` 的三项内容
（a.e. 成员性、半范数 `L²`、零阶类强可测）加上 `extOp_memLp_hmENormTime` 的范数估计。
零阶类按 `volume`（而非 `volume.restrict Set.univ`）陈述，两者由 `Measure.restrict_univ`
等同。 -/
theorem extOp_memL2HmTime (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ t, MemLp (u t) 2 (volume.restrict D.U))
    (huT : otherSpaces.MemLpTime 2 T fun t => (hu t).toLp (u t))
    (huW : ∀ t, extMemWkpOnLoc 2 (m + 1 + 1) D.U (u t))
    (hmeas : AEStronglyMeasurable
      (fun t => (hmENorm Set.univ (m + 1 + 1) (D.op (u t))).toReal)
      (volume.restrict (Set.Ioo 0 T)))
    (huLp : MemLp (fun t => (wkpENormLoc 2 (m + 1 + 1) D.U (u t) (huW t)).toReal) 2
      (volume.restrict (Set.Ioo 0 T))) :
    (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemHkOn (m + 1 + 1) Set.univ (D.op (u t))) ∧
      MemLp (fun t => (hmENorm Set.univ (m + 1 + 1) (D.op (u t))).toReal) 2
          (volume.restrict (Set.Ioo 0 T)) ∧
      AEStronglyMeasurable (fun t => (extOp_memLp D (hu t)).toLp (D.op (u t)))
          (volume.restrict (Set.Ioo 0 T)) ∧
      ∃ C : ℝ, 0 < C ∧
        eLpNorm (fun t => (hmENorm Set.univ (m + 1 + 1) (D.op (u t))).toReal) 2
            (volume.restrict (Set.Ioo 0 T))
          ≤ ENNReal.ofReal C *
              eLpNorm (fun t => (wkpENormLoc 2 (m + 1 + 1) D.U (u t) (huW t)).toReal) 2
                (volume.restrict (Set.Ioo 0 T)) := by
  obtain ⟨hLp, hC, hbound⟩ := extOp_memLp_hmENormTime D hUb hC1 huW hmeas huLp
  refine ⟨?_, hLp, ?_, hC, hbound⟩
  · filter_upwards with t
    exact memWkpOn_extOp_of_loc D hUb hC1 (huW t)
  · exact extOp_aestronglyMeasurable_toLp (m := m + 1) D hu huT.aestronglyMeasurable

end L2Hm

end ch05s09

end LeanProject.PDE
