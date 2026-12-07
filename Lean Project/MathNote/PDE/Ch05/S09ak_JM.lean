import MathNote.PDE.Ch05.S09ag_Transport
import MathNote.PDE.Ch05.S09aj_ProdMeas

/-!
# §5.9 定理 4：`ū = D.op (u ·)` 的**类层** Bochner 可测桥（`S09ak`）

对应 LaTeX：`contents/Chapter-05/section-09.tex`，`theorem:ch05-更好空间映射`（L393–407）。

## 一、本文件交付什么

`S09aj_ProdMeas.exists_jointlyMeasurable_rep`（Bochner 乘积可测桥）的直接应用：
把射流编码下的**类层**资料

```text
hLpJu : ∀ β, MemLpTime 2 T (fun t => [D^βu(t)])      （hmeasJu 由 MemLp 蕴涵）
```

升成「`t ↦ [ū(t)]` 属于 `L²(0,T;L²(ℝⁿ))`」以及「该 `L²` 值映射有联合可测代表」：

| 内容 | Lean 声明 |
|---|---|
| 零阶射流 ⟹ `∀ t, u t ∈ L²(U)` | `memLp_extOp_zeroJet` |
| `t ↦ [ū(t)] ∈ L²(0,T;L²(ℝⁿ))` | `memLpTime_h1ZeroLpVol_extOp` |
| `t ↦ [v̄(t)] ∈ L²(0,T;L²(ℝⁿ))` | `memLpTime_h1ZeroLpVol_extV` |
| `ū` 的类映射有联合可测代表 | `exists_jointlyMeasurable_rep_extOp` |
| `v̄` 的类映射有联合可测代表 | `exists_jointlyMeasurable_rep_extV` |

这是笔记假设 `u ∈ L²(0,T;H^{m+2}(U))`（Bochner 空间）在类层上的全部内容，也**正是**
`S09ag` 文件头第三节 (a) 所说「mathlib 没有 `L²((0,T);L²(U)) ≅ L²((0,T)×U)`」所缺的那一半。

## 二、本文件**不能**交付什么（如实登记）

`betterSpaceMap_jet` 的四条陈述层假设里，**两条类层、两条代表层**：

* `hujoint`／`hvjoint`：`AEStronglyMeasurable (uncurry (fun t x => D.op (u t) x)) (μ ⊗ ν)`
  ——约束的是**给定的逐点代表** `t ↦ D.op (u t)`；
* `hurep`／`hvrep`：`AEStronglyMeasurable (uncurry (hmzDerivRep … α)) (μ ⊗ ν)`
  ——约束的是 `Classical.choose` 选出的代表。

**这四条都不是类层资料的推论**，因此不存在把 `hujoint`／`hvjoint`（更不必说
`hurep`／`hvrep`）从假设中删去的 `betterSpaceMap_jet_unconditional`：

1. **`hujoint` 卡在「逐 `t` 的 `ν`-a.e. 相等」升不成「乘积 `μ ⊗ ν`-a.e. 相等」**。
   桥给出 `g` 与 `∀ᵐ t ∂μ, g t =ᵐ[ν] F t`；`extOp_ae_eq_of_ae_eq` 遂给出
   `∀ᵐ t ∂μ, D.op (g t) =ᵐ[ν] D.op (u t)`——这是**逐切片**的 a.e. 相等。
   要用「乘积 a.e. 相等保持联合可测性」，需要的是
   `uncurry (D.op (g ·)) =ᵐ[μ ⊗ ν] uncurry (D.op (u ·))`，而
   mathlib 的 `Measure.ae_ae_of_ae_prod` 的**逆命题不成立**
   （`Mathlib/MeasureTheory/Measure/Prod.lean`：`ae_ae_of_ae_prod` 的 docstring 明记
   「the converse is not true … Rudin, *Real and Complex Analysis*, 8.9(c)」）；
   逆命题只在差集**可测**时成立（`Measure.ae_prod_iff_ae_ae`、`measure_prod_null`），
   而差集的可测性正是要证的 `hujoint` 本身，构成循环。
   具体的失效机制：`D.op` 的公式对 `u t` **逐点取值**（`S04w_LinOp.op`/`piece`/`halfFun`），
   而 `u t` 只在 `ν`-a.e. 意义下由类决定；把 `u t` 在一个 `ν`-零测集（可以随意依赖 `t`）
   上改掉，`[(u t)]`、射流各阶类、`hmeasJu`、`hLpJu`、`hderiv` 全不变，
   但 `D.op (u t)` 会在该零测集上被改动，于是 `uncurry (D.op (u ·))` 的联合可测性
   等价于某个「依赖 `t` 的零测集的并」的零可测性——后者对任意 `t ↦` 零测集**不成立**
   （只需把 `u t` 改成在 `d(t)` 处加一个单点尖峰，`d` 任意；此时
   `hujoint` 退化为「`d` 的图像是乘积零可测集」，而 `d` 的图像可以不是零可测的，
   e.g. CH 下的 Sierpiński 型构造）。
   即 `hujoint` **不是**类层资料的推论，它等价于额外假定「所选代表联合可测」。

2. **`hurep`／`hvrep` 卡在 `Classical.choose`**。`hmzDerivRep` 定义为
   `if h : MemHkOn m Ω (u t) then Classical.choose (h.toMemWkpOn …) else 0`
   （`TimeCalculus/HmDerivLpTime.lean:48`）：它在 `α` 阶弱导数**该类**的全体代表中
   **任取**一个。`MemHkOn` 是 a.e.-不变的，故改代表元不改变选取（这一点没问题），
   但「`t ↦` 任取的该代表」的联合可测性没有任何来源：
   桥给出的是**类映射**的一个联合可测代表，与 `Classical.choose` 选出的那个代表
   在每片 `t` 上只差 `ν`-零测集，同样卡在第 1 条的「逐切片 ⟹ 乘积」缺口上。
   要消去 `hurep`／`hvrep` 只能改 `hmzDerivRep` 本身（库内 42 处使用），
   或把下游谓词换成类层陈述。

**结论**：`betterSpaceMap_jet` 的四条可测性假设是**代表层规范化假设**，不是类层推论；
本文件只交付类层部分，且不引入任何 `sorry`／`admit`／自定义公理。

## 三、要把定理做成无条件，需要的不是「推出四条」，而是换装配

无条件版本仍可为真（`MemCTimeHm` 与定理 4 的界对代表元是 a.e.-不变的），但证明必须：

1. **规范化代表**：用本文件的 `exists_jointlyMeasurable_rep_extOp`／`_extV` 取联合可测的
   `g`（切片 a.e. 等于 `D.op (u t)`），对 `g` 证明 `MemL2HmZeroTime`——其第 4 个合取项
   正是桥的结论，**无需** `hujoint`；其余三项由 `MemWkp0On`／`hmENorm` 的 a.e.-不变性搬过来；
2. **把 `hurep`／`hvrep` 换成类层 A 项**：`betterSpaceMap_zeroTrace_of_V` 只需要
   `MemL2HmZeroTime` 与类值族 `V : ↥(listsUpTo (m+1)) → ℝ → L2 Ω`。取
   `V α t := [D^α ū(t)]` 即可：`hVderiv` 要的是**类的** a.e. 相等，`hVcont`／`hVbound`
   要的是 A 项（`aestronglyMeasurable_hmzDerivRep_extOp_W` 等，已证）——都不需要
   `Classical.choose` 代表的联合可测性。现有 `betterSpaceMap_LMInput` 走代表路线，
   才需要 B 项；
3. **搬回原代表**：令 `F t := D.op (u t)`，用 `MemHkOn`／`hmENorm`／`MemWkp0On` 的
   a.e.-不变性把 `MemCTimeHm F` 与界从 `g` 搬到 `u`；此时
   `(fun t => D.op (u t)) =ᵐ F` 是逐字相等。

所需的新基础设施（库内目前没有，欧氏载体上）：`MemWkpOn`／`MemWkp0On`／`MemHkOn`、
`hmENorm`、`HasWeakDerivTimeAgainst`、`MemCTimeHm` 的 a.e.-不变性引理
（`wkpENorm_congr_ae` 是已有的起点）。
-/

set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace ch05s09

open otherSpaces

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ## 1. 零阶射流：逐时刻 `L²(U)` 成员性与类层相等 -/

/-- **零阶射流给出逐时刻 `L²(U)` 成员性**：`ExtWkpJet.nil` 说 `jet [] = u`（逐字相等，
不是 a.e. 相等），`ExtWkpJet.memLp` 说 `jet [] ∈ L²`，故 `u t ∈ L²(U)`。 -/
theorem memLp_extOp_zeroJet [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    {u : ℝ → E → ℝ} (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t)) :
    ∀ t, MemLp (u t) 2 (volume.restrict D.U) := fun t =>
  (Ju t).nil ▸ (Ju t).memLp ([] : MultiIndex n) (Nat.zero_le _)

/-- 零阶射流给出的类就是 `u t` 的类：`[jet []] = [(u t)]`。 -/
theorem h1ZeroLp_zeroJet_eq [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    {u : ℝ → E → ℝ} (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t)) (t : ℝ) :
    h1ZeroLp D.U ((Ju t).jet ([] : MultiIndex n))
      = (memLp_extOp_zeroJet D Ju t).toLp (u t) := by
  rw [congrArg (h1ZeroLp D.U) (Ju t).nil]
  exact h1ZeroLp_eq_toLp (memLp_extOp_zeroJet D Ju t)

/-! ## 2. 类层 Bochner 成员性：`t ↦ [ū(t)] ∈ L²(0,T;L²(ℝⁿ))` -/

/-- **`ū = D.op (u ·)` 的类映射属于 `L²(0,T;L²(ℝⁿ))`**。

输入只有类层资料 `hLpJu`（各阶弱导数类在 `L²(0,T;L²(U))` 中）：
把 `[]` 阶的类换成 `[(u t)]`（`h1ZeroLp_zeroJet_eq`），用 `E` 的连续性
（`extOp_memLpTime`，即笔记第 356 行「`E` 是从 `L²(U)` 到 `L²(V)` 的有界线性算子」）
把它推到 `L²(ℝⁿ)` 上，最后把 `toLp` 写成 `h1ZeroLpVol`。 -/
theorem memLpTime_h1ZeroLpVol_extOp [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    {T : ℝ} {u : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (hLpJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Ju t).jet β.1))) :
    MemLpTime 2 T (fun t => h1ZeroLpVol (D.op (u t))) := by
  classical
  have hu := memLp_extOp_zeroJet D Ju
  have huT : MemLpTime 2 T (fun t => (hu t).toLp (u t)) :=
    MemLp.ae_eq (Filter.Eventually.of_forall (h1ZeroLp_zeroJet_eq D Ju))
      (hLpJu ⟨[], mem_listsUpTo.mpr (Nat.zero_le _)⟩)
  have h1 := (extOp_memLpTime D hu huT).1
  exact MemLp.ae_eq (Filter.Eventually.of_forall fun t =>
    (h1ZeroLpVol_eq_toLp (extOp_memLp D (hu t))).symm) h1

/-- **`v̄ = D.op (v ·)` 的类映射属于 `L²(0,T;L²(ℝⁿ))`**（`V` 侧，`q = m`）。 -/
theorem memLpTime_h1ZeroLpVol_extV [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    {T : ℝ} {v : ℝ → E → ℝ}
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (hLpJv : ∀ β : ↥(listsUpTo (n := n) m),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Jv t).jet β.1))) :
    MemLpTime 2 T (fun t => h1ZeroLpVol (D.op (v t))) := by
  classical
  have hv : ∀ t, MemLp (v t) 2 (volume.restrict D.U) := fun t =>
    (Jv t).nil ▸ (Jv t).memLp ([] : MultiIndex n) (Nat.zero_le _)
  have hkey : ∀ t, h1ZeroLp D.U ((Jv t).jet ([] : MultiIndex n)) = (hv t).toLp (v t) := by
    intro t
    rw [congrArg (h1ZeroLp D.U) (Jv t).nil]
    exact h1ZeroLp_eq_toLp (hv t)
  have hvT : MemLpTime 2 T (fun t => (hv t).toLp (v t)) :=
    MemLp.ae_eq (Filter.Eventually.of_forall hkey)
      (hLpJv ⟨[], mem_listsUpTo.mpr (Nat.zero_le _)⟩)
  have h1 := (extOp_memLpTime D hv hvT).1
  exact MemLp.ae_eq (Filter.Eventually.of_forall fun t =>
    (h1ZeroLpVol_eq_toLp (extOp_memLp D (hv t))).symm) h1

/-! ## 3. 桥：类映射的联合可测代表 -/

/-- **`ū` 的类映射有联合可测代表**（`S09aj_ProdMeas.exists_jointlyMeasurable_rep` 在
`ū` 上的实例，λ = `volume.restrict (Ioo 0 T)` 有限、ν = `volume` σ-有限）。

结论刻意写成对**逐点函数** `D.op (u t)` 的 a.e. 相等：这正是桥能给出的最强形式。
把它升级成 `hujoint`（`Function.uncurry (fun t x => D.op (u t) x)` 的乘积强可测性）
还需要「逐切片 a.e. 相等 ⟹ 乘积 a.e. 相等」，见文件头的说明。 -/
theorem exists_jointlyMeasurable_rep_extOp [NeZero n] {m : ℕ}
    (D : ExtOpData (n := n) (m + 1)) {T : ℝ} {u : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (hLpJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Ju t).jet β.1))) :
    ∃ g : ℝ → E → ℝ,
      AEStronglyMeasurable (Function.uncurry g)
        ((volume.restrict (Set.Ioo 0 T)).prod (volume : Measure E)) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        (fun x => g t x) =ᵐ[(volume : Measure E)] (fun x => D.op (u t) x) := by
  classical
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hu := memLp_extOp_zeroJet D Ju
  obtain ⟨g, hg, hgae⟩ :=
    ProdMeas.exists_jointlyMeasurable_rep
      (μ := volume.restrict (Set.Ioo 0 T)) (ν := (volume : Measure E))
      (memLpTime_h1ZeroLpVol_extOp D Ju hLpJu)
  refine ⟨g, hg, ?_⟩
  filter_upwards [hgae] with t ht
  refine ht.trans ?_
  rw [h1ZeroLpVol_eq_toLp (extOp_memLp D (hu t))]
  exact MemLp.coeFn_toLp (extOp_memLp D (hu t))

/-- **`v̄` 的类映射有联合可测代表**（`V` 侧）。 -/
theorem exists_jointlyMeasurable_rep_extV [NeZero n] {m : ℕ}
    (D : ExtOpData (n := n) (m + 1)) {T : ℝ} {v : ℝ → E → ℝ}
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (hLpJv : ∀ β : ↥(listsUpTo (n := n) m),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Jv t).jet β.1))) :
    ∃ g : ℝ → E → ℝ,
      AEStronglyMeasurable (Function.uncurry g)
        ((volume.restrict (Set.Ioo 0 T)).prod (volume : Measure E)) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        (fun x => g t x) =ᵐ[(volume : Measure E)] (fun x => D.op (v t) x) := by
  classical
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hv : ∀ t, MemLp (v t) 2 (volume.restrict D.U) := fun t =>
    (Jv t).nil ▸ (Jv t).memLp ([] : MultiIndex n) (Nat.zero_le _)
  obtain ⟨g, hg, hgae⟩ :=
    ProdMeas.exists_jointlyMeasurable_rep
      (μ := volume.restrict (Set.Ioo 0 T)) (ν := (volume : Measure E))
      (memLpTime_h1ZeroLpVol_extV D Jv hLpJv)
  refine ⟨g, hg, ?_⟩
  filter_upwards [hgae] with t ht
  refine ht.trans ?_
  rw [h1ZeroLpVol_eq_toLp (extOp_memLp D (hv t))]
  exact MemLp.coeFn_toLp (extOp_memLp D (hv t))

end ch05s09

end LeanProject.PDE
