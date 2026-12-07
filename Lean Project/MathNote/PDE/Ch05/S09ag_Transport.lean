import MathNote.PDE.Ch05.S09h_Meas
import MathNote.PDE.Ch05.S09ad_VSide
import MathNote.PDE.TimeCalculus.BetterSpaceMapFinal
import MathNote.PDE.Approximation.Approximation

/-!
# 第 5 章 §9 定理 4：**从零迹 hmz 编码搬运到射流编码**（`S09ag`）

对应 LaTeX：`contents/Chapter-05/section-09.tex`，
`theorem:ch05-更好空间映射`（其前的 `remark:ch05-Bochner强可测`
记录本文件第三节的编码修正）。

## 一、任务

`TimeCalculus/BetterSpaceMapFinal.lean` 的 `betterSpaceMap_zeroTrace` 已在**零迹 hmz 编码**下
证成 Evans 定理 4 的代表元形式：

```text
u ∈ L²(0,T;H^{m+2}_0(Ω))、u' = v ∈ L²(0,T;H^m_0(Ω))
  ⟹ ∃ F, F ∈ C([0,T];H^{m+1}(Ω)) ∧ u =ᵐ F ∧ max‖F(t)‖ ≤ C(‖u‖_{L²H^{m+2}} + ‖v‖_{L²H^m})。
```

本文件把同一结论搬到 §5.9 的**射流编码**上（`ExtOpData`、`ExtWkpJet`、`extWcurve`）：
取 `Ω = Set.univ`、`ū(t) := D.op (u t)`、`v̄(t) := D.op (v t)`。按 `S09aa_TimeMeas` 的定义，
`extWcurve D u γ t = hmzDerivRep Set.univ (m+2) (fun _ => D.op (u t)) ⟨γ,_⟩ 0`，
即 §9 的射流与零迹 `hmz` 编码是**同一批对象**。

## 二、五件编码层搬运（`S09af_LionsMagenes` 模块 docstring 第三节的清单）

| 件 | 内容 | Lean 声明 |
|---|---|---|
| 1 | `MemWkpOn ⟹ MemWkp0On`（`Ω = univ`，紧支撑情形） | `memWkp0On_univ_of_memWkpOn_hasCompactSupport`、`memWkp0On_extOp_W` |
| 2 | `hLpJu` 求和：`t ↦ ‖ū(t)‖_{H^{m+2}}` 属于 `L²` | `memLp_hmENorm_extOp_of_jets` |
| 3 | `hmeasJu`：零阶类的强可测性 | `aestronglyMeasurable_h1ZeroLp_extOp` |
| 4 | **联合**可测性 | 陈述层假设（见第三节）：`betterSpaceMap_jet` 的 `hujoint`／`hvjoint`，即 `MemL2HmZeroTime` 的第 4 个合取项 |
| 5 | `HasWeakDerivTimeAgainst Set.univ T ū v̄` | `hasWeakDerivTimeAgainst_extOp` |

## 三、关于第 4 件与 B 项：陈述层补的可测性假设（授权编码修正）

笔记的假设是 `u ∈ L²(0,T;H^{m+2}(U))` —— **Bochner 空间**，其定义本身就含
`t ↦ u(t)` 的强可测性。库内旧谓词 `MemL2HmTime` / `MemL2HmZeroTime` 是**谓词式编码**，
只约束实值半范数与零阶类，丢掉了这份取值可测性；`MemL2HmZeroTimeMeas`
（`TimeCalculus/BetterSpaceMapMeasurable.lean`）把它补回，做法是加两个合取项：

* **A 项**：`∀ α, AEStronglyMeasurable (fun t => [D^αu(t)])`（各阶弱导数**类**的强可测性）；
* **B 项**：`∀ α, AEStronglyMeasurable (Function.uncurry (hmzDerivRep … α))`
  （各阶弱导数**代表**的联合强可测性）。

补回是**恢复笔记的假设**，不是数学上的额外要求，也不是弱化。

在射流编码下：

* **A 项可由 `hmeasJu` + `ExtJetL2Layer` 推出**（`aestronglyMeasurable_hmzDerivRep_extOp`）：
  射流元组 `t ↦ (⟦D^βu(t)⟧)_{|β|≤q}` 强可测，而 `⟦D^α(Eu)(t)⟧` 是它与固定连续线性映射的复合。
* **B 项不能由 §9 数据推出**：它约束的是 `Classical.choose` 代表 `hmzDerivRep` 本身，
  而射流数据只给出 `L²` 等价类（`BetterSpaceMapMeasurable.lean` 文件头已记「B 很可能不可证」）。
  故 B 项按 `AGENTS.md` §2.5.4 在**陈述层**作为假设保留；谓词沿用库内 `MemL2HmZeroTimeMeas`
  的第二可测性合取项（**不新造谓词**）。
* **第 4 件**（`Function.uncurry ū` 的联合可测性，即 `MemL2HmZeroTime` 的第 4 个合取项）
  同样作为陈述层假设保留：它是 Bochner 空间 `L²(0,T;H^{m+2}(ℝⁿ))` 的定义本有的
  强可测性在**代表层**的体现，与 B 项同源，都是「编码修正」而非数学假设。

**为什么这四条按现有编码不可删除（`ENV_AUDIT.md` §11.1 有完整判定）**：
(a) `hujoint`／`hvjoint` 约束的是**给定代表**，而其余假设全是**类**层陈述；且 `D.op`
（`S04w_LinOp.op`）的公式对 `u t` 逐点取值，故 `hujoint` 蕴含 `(t,x) ↦ u t x` 的联合可测性，
非类层资料所能给出；mathlib 也没有 `L²((0,T);L²(U)) ≅ L²((0,T)×U)`。
(b) 更关键：`hmzDerivRep` 由 `Classical.choose` 定义、只依赖 `u t` 的**类**，
故**即便**先证出「存在联合可测代表」再换掉 `u`，`hurep`／`hvrep` 仍不会被满足——
要消去它们必须改 `hmzDerivRep` 本身（库内 42 处使用）。

## 四、最终定理

`betterSpaceMap_jet`：在射流编码下给出定理 4 的 (i)+(ii)：存在
`F ∈ C([0,T];H^{m+1}(ℝⁿ))` 使 `ū =ᵐ F`，且
`max‖F(t)‖_{H^{m+1}} ≤ C(‖ū‖_{L²H^{m+2}} + ‖v̄‖_{L²H^m})`，
`C` 只依赖 `T`、`m` 与 `D` 的固定数据；`F` 同时是 §9 零阶射流
`extWcurve D u []` 的连续代表元（`betterSpaceMap_jet_jetclass`）。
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
local notation "Vol" => (volume : Measure (EuclideanSpace ℝ (Fin n)))
local notation "L2v" => Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-! ## 0. 桥接：`h1ZeroLp Ω` 与全局 `h1ZeroLpVol`

`h1ZeroLp Ω w : L2 Ω` 的测度是 `volume.restrict Ω`，`h1ZeroLpVol w : Lp ℝ 2 volume` 的测度是
`volume`；两者只在 `Ω = Set.univ` 时由 `Measure.restrict_univ` 相差一个**命题**相等，
故类型不同，不能直接等同。本节的 `h1ZeroLpAux` 把测度抽成变量，从而可以用
「沿测度等式 `cases`」的方式搬运 `AEStronglyMeasurable`。 -/

/-- `h1ZeroLp` 的测度变量版本：属 `L²(μ)` 时取类，否则取 `0`。 -/
noncomputable def h1ZeroLpAux (μ : Measure E) (w : E → ℝ) : Lp ℝ 2 μ := by
  classical
  exact if h : MemLp w 2 μ then h.toLp w else 0

/-- `h1ZeroLp Ω` 就是 `h1ZeroLpAux (volume.restrict Ω)`。 -/
theorem h1ZeroLp_eq_aux (Ω : Set E) (w : E → ℝ) :
    h1ZeroLp Ω w = h1ZeroLpAux (volume.restrict Ω) w := rfl

/-- `h1ZeroLpVol` 就是 `h1ZeroLpAux volume`。 -/
theorem h1ZeroLpVol_eq_aux (w : E → ℝ) :
    h1ZeroLpVol w = h1ZeroLpAux (volume : Measure E) w := rfl

/-- 测度等式下 `h1ZeroLpAux` 型函数的强可测性不变。 -/
theorem aestronglyMeasurable_h1ZeroLpAux_congr {μ ν : Measure E} (h : μ = ν)
    {f : ℝ → E → ℝ} {m : Measure ℝ} :
    AEStronglyMeasurable (fun t => h1ZeroLpAux μ (f t)) m ↔
      AEStronglyMeasurable (fun t => h1ZeroLpAux ν (f t)) m := by
  cases h
  rfl

/-- **`h1ZeroLp Set.univ` 与 `h1ZeroLpVol` 的强可测性等价**（类型桥接）。 -/
theorem aestronglyMeasurable_h1ZeroLp_univ_iff {f : ℝ → E → ℝ} {m : Measure ℝ} :
    AEStronglyMeasurable (fun t => h1ZeroLp (Set.univ : Set E) (f t)) m ↔
      AEStronglyMeasurable (fun t => h1ZeroLpVol (f t)) m :=
  aestronglyMeasurable_h1ZeroLpAux_congr (μ := volume.restrict Set.univ) (ν := volume)
    Measure.restrict_univ

/-- `h1ZeroLpVol` 对 a.e. 相等相容。 -/
theorem h1ZeroLpVol_congr {f g : E → ℝ} (hf : MemLp f 2 Vol) (hg : MemLp g 2 Vol)
    (h : f =ᵐ[Vol] g) : h1ZeroLpVol f = h1ZeroLpVol g := by
  rw [h1ZeroLpVol_eq_toLp hf, h1ZeroLpVol_eq_toLp hg]
  exact MemLp.toLp_congr hf hg h

/-- `h1ZeroLpVol w` 的代表元 a.e. 等于 `w`。 -/
theorem h1ZeroLpVol_coeFn_ae_eq {w : E → ℝ} (h : MemLp w 2 Vol) :
    (h1ZeroLpVol w : E → ℝ) =ᵐ[Vol] w := by
  rw [h1ZeroLpVol_eq_toLp h]
  exact MemLp.coeFn_toLp h

/-! ## 1. 第 1 件：`MemWkpOn ⟹ MemWkp0On`（`Ω = univ`）

`MemWkp0On` 要求 `C_c^∞` 逼近列。全空间上紧支撑函数的逼近由
`Approximation.exists_testFunction_approx_of_hasCompactSupport`（磨光）给出；
`D.op u` 紧支撑（`extOp_hasCompactSupport`），故 `MemWkpOn 2 q univ (D.op u)` 可得
`MemWkp0On 2 q univ (D.op u)`。 -/

/-- **紧支撑的 `W^{k,p}(ℝⁿ)` 函数属于 `W^{k,p}_0(ℝⁿ)`**（任意阶 `k`，`1 ≤ p < ∞`）。

这是 `HEqualsW.hw_memWkp0On_of_memWkpOn_univ`（只对 `k = 1`）的任意阶版本，
在**紧支撑**情形用磨光逼近直接得到。 -/
theorem memWkp0On_univ_of_memWkpOn_hasCompactSupport {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) {k : ℕ} {u : E → ℝ} (hu : MemWkpOn p k Set.univ u)
    (hc : HasCompactSupport u) : MemWkp0On p k Set.univ u := by
  classical
  -- 零阶：`u ∈ L^p(ℝⁿ)`
  have huLp : MemLp u p Vol := by
    obtain ⟨g, hg, hgl⟩ := hu [] (by simp)
    rw [show g = u from hg] at hgl
    simpa using hgl
  have hLI : LocallyIntegrable u Vol := huLp.locallyIntegrable hp1
  -- 每个弱导数代表都在全空间 `L^p`
  have hMem : ∀ (α : MultiIndex n), α.length ≤ k → ∀ g,
      HasWeakDerivMulti u α g → MemLp g p Vol := by
    intro α hα g hg
    obtain ⟨g₀, hg₀, hg₀l⟩ := hu α hα
    exact MemLp.ae_eq (HasWeakDerivMulti.ae_eq hg₀ hg) (by simpa using hg₀l)
  obtain ⟨uₘ, htest, hconv⟩ :=
    exists_testFunction_approx_of_hasCompactSupport (p := p) hp1 hp (k := k) (Ω := Set.univ)
      isOpen_univ hc (Set.subset_univ _) hLI hu hMem
  exact ⟨hu, uₘ, htest, hconv⟩

/-- **第 1 件（`ExtOpData` 版）**：`D.op u ∈ W^{q,2}_0(ℝⁿ)`（`D.op u` 紧支撑）。 -/
theorem memWkp0On_extOp [NeZero n] {M q : ℕ} (D : ExtOpData (n := n) M) (u : E → ℝ)
    (hW : MemWkpOn 2 q Set.univ (D.op u)) :
    MemWkp0On 2 q Set.univ (D.op u) :=
  memWkp0On_univ_of_memWkpOn_hasCompactSupport (by norm_num) (by norm_num) hW
    (extOp_hasCompactSupport D u)

/-- **第 1 件在定理 4 数据上的实例**（`q = m+2`，W 侧）。 -/
theorem memWkp0On_extOp_W [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u : E → ℝ} (hu : extMemWkpOnLoc 2 (m + 1 + 1) D.U u) :
    MemWkp0On 2 (m + 1 + 1) Set.univ (D.op u) :=
  memWkp0On_extOp D u (memWkpOn_extOp_of_loc D hUb hC1 hu)

/-! ## 2. A 项：各阶弱导数**类**的强可测性（`hmeasJu` + `ExtJetL2Layer`）

`S09h` 的 `aestronglyMeasurable_hmzDerivRep_of_family` 把「显式弱导数族」的类强可测性
搬到 `hmzDerivRep` 上。本节的显式族取 0 时刻的 `hmzDerivRep`（与 `extOutDerivClass`
是同一对象），其类强可测性由 `aesm_extOutDerivClass` 给出。 -/

/-- **A 项（一般阶数）**：设射流各阶类强可测、`D.op (u t) ∈ H^q(ℝⁿ)`，
则 `hmzDerivRep` 的各阶类是强可测的。 -/
theorem aestronglyMeasurable_hmzDerivRep_extOp [NeZero n] {M q : ℕ}
    (D : ExtOpData (n := n) M) {T : ℝ} {u : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 q D.U (u t))
    (hW : ∀ t, MemWkpOn 2 q Set.univ (D.op (u t)))
    (hΦ : ∀ γ : ↥(listsUpTo (n := n) q), ExtJetL2Layer D q γ)
    (hmeasJu : ∀ β : ↥(listsUpTo (n := n) q),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Ju t).jet β.1))
        (volume.restrict (Set.Ioo 0 T))) :
    ∀ α : ↥(listsUpTo (n := n) q),
      AEStronglyMeasurable
        (fun t => h1ZeroLp Set.univ
          (hmzDerivRep Set.univ q (fun t => D.op (u t)) α t))
        (volume.restrict (Set.Ioo 0 T)) := by
  classical
  have hV : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemHkOn q Set.univ ((fun t => D.op (u t)) t) :=
    Filter.Eventually.of_forall fun t => hW t
  refine aestronglyMeasurable_hmzDerivRep_of_family hV
    (fun α t => hmzDerivRep Set.univ q (fun _ => D.op (u t)) α 0) ?_ ?_ ?_
  · intro α
    refine Filter.Eventually.of_forall fun t => ?_
    rw [hmzDerivRep_of_mem (Ω := Set.univ) (u := fun _ => D.op (u t)) α (t := 0) (hW t)]
    exact (Classical.choose_spec
      (MemHkOn.toMemWkpOn (hW t) α.1 (mem_listsUpTo.mp α.2))).1
  · intro α
    refine Filter.Eventually.of_forall fun t => ?_
    simpa using memLp_hmzDerivRep (Ω := Set.univ) (u := fun _ => D.op (u t)) α
      (t := 0) (hW t)
  · intro α
    exact (aestronglyMeasurable_h1ZeroLp_univ_iff).mpr
      (aesm_extOutDerivClass D q (hΦ α) Ju hmeasJu)

/-- **A 项（W 侧，`q = m+2`）**。 -/
theorem aestronglyMeasurable_hmzDerivRep_extOp_W [NeZero n] {m : ℕ}
    (D : ExtOpData (n := n) (m + 1)) (hUb : Bornology.IsBounded D.U)
    (hC1 : traceIsC1Boundary D.U) {T : ℝ} {u : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (hmeasJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Ju t).jet β.1))
        (volume.restrict (Set.Ioo 0 T))) :
    ∀ α : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable
        (fun t => h1ZeroLp Set.univ
          (hmzDerivRep Set.univ (m + 1 + 1) (fun t => D.op (u t)) α t))
        (volume.restrict (Set.Ioo 0 T)) :=
  aestronglyMeasurable_hmzDerivRep_extOp (M := m + 1) (q := m + 1 + 1) D Ju
    (fun t => memWkpOn_extOp_of_loc D hUb hC1 (Ju t).extMemWkpOnLoc)
    (fun γ => extJetL2Layer_W D hUb hC1 γ) hmeasJu

/-- **A 项（V 侧，`q = m`）**。 -/
theorem aestronglyMeasurable_hmzDerivRep_extOp_V [NeZero n] {m : ℕ}
    (D : ExtOpData (n := n) (m + 1)) (hUb : Bornology.IsBounded D.U)
    (hC1 : traceIsC1Boundary D.U) {T : ℝ} {v : ℝ → E → ℝ}
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (hmeasJv : ∀ β : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Jv t).jet β.1))
        (volume.restrict (Set.Ioo 0 T))) :
    ∀ α : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable
        (fun t => h1ZeroLp Set.univ
          (hmzDerivRep Set.univ m (fun t => D.op (v t)) α t))
        (volume.restrict (Set.Ioo 0 T)) :=
  aestronglyMeasurable_hmzDerivRep_extOp (M := m + 1) (q := m) D Jv
    (fun t => extOp_memWkpOn_V_mem D hUb hC1 (Jv t).extMemWkpOnLoc)
    (fun γ => extJetL2Layer_V D hUb hC1 γ) hmeasJv

/-! ## 3. 第 2 件：`hLpJu` 求和

`wkpENormLoc 2 q D.U u hu` 按定义是射流各阶的 `L²` 半范数之和（`wkpENormLocJet`），
故 `t ↦ (wkpENormLoc …).toReal` 是有限个 `t ↦ ‖[D^βu(t)]‖` 之和；后者由 `hLpJu β`
的 `.norm` 给出 `L²(0,T)`。再用 `extOp_hmENorm_le`（W 侧）或 `extOp_hmENorm_le_V`
（V 侧）逐时刻控制 `‖ū(t)‖_{H^{m+2}}`，即得 `MemLp`。 -/

/-- **`t ↦ ‖u(t)‖_{W^{q,2}(U)}` 属于 `L²(0,T)`**（由射流各阶 `L²` 数据求和）。 -/
theorem memLp_wkpENormLoc_of_jets [NeZero n] {M q : ℕ} (D : ExtOpData (n := n) M)
    {T : ℝ} {u : ℝ → E → ℝ} (Ju : (t : ℝ) → ExtWkpJet 2 q D.U (u t))
    (hLpJu : ∀ β : ↥(listsUpTo (n := n) q),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Ju t).jet β.1))) :
    MemLp (fun t => (wkpENormLoc 2 q D.U (u t) ((Ju t).extMemWkpOnLoc)).toReal) 2
      (volume.restrict (Set.Ioo 0 T)) := by
  classical
  have hsum : MemLp (fun t => ∑ β : ↥(listsUpTo (n := n) q),
      ‖(extJetTuple D q (Ju t)).ofLp β‖) 2 (volume.restrict (Set.Ioo 0 T)) :=
    memLp_finset_sum' Finset.univ (fun β _ => by simpa using (hLpJu β).norm)
  rw [show (fun t => (wkpENormLoc 2 q D.U (u t) ((Ju t).extMemWkpOnLoc)).toReal)
      = fun t => ∑ β : ↥(listsUpTo (n := n) q),
          ‖(extJetTuple D q (Ju t)).ofLp β‖ from by
    funext t
    rw [wkpENormLoc_eq_jet (Ω := D.U) D.Uopen (by norm_num)
      ((Ju t).extMemWkpOnLoc) (Ju t), wkpENormLocJet_toReal_eq]]
  exact hsum

/-- **第 2 件的定量核**：逐时刻界 + 可测性 ⟹ `MemLp`。 -/
theorem memLp_hmENorm_extOp_of_bd [NeZero n] {M q : ℕ} (D : ExtOpData (n := n) M)
    {T : ℝ} {u : ℝ → E → ℝ} (Ju : (t : ℝ) → ExtWkpJet 2 q D.U (u t))
    (hmeas : AEStronglyMeasurable
      (fun t => (hmENorm Set.univ q (D.op (u t))).toReal)
      (volume.restrict (Set.Ioo 0 T)))
    (hLpJu : ∀ β : ↥(listsUpTo (n := n) q),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Ju t).jet β.1)))
    {C : ℝ} (hC : ∀ (w : E → ℝ) (hw : extMemWkpOnLoc 2 q D.U w),
      (hmENorm Set.univ q (D.op w)).toReal ≤ C * (wkpENormLoc 2 q D.U w hw).toReal) :
    MemLp (fun t => (hmENorm Set.univ q (D.op (u t))).toReal) 2
      (volume.restrict (Set.Ioo 0 T)) := by
  have hbase := memLp_wkpENormLoc_of_jets D Ju hLpJu
  refine MemLp.of_le_mul (c := C) hbase hmeas (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    abs_of_nonneg ENNReal.toReal_nonneg]
  exact hC (u t) ((Ju t).extMemWkpOnLoc)

/-- **V 侧的逐时刻 `H^m(ℝⁿ)` 界**（`extOp_hmENorm_le` 的 V 侧对偶，
由 `extOp_memWkpOn_V` 给出）。 -/
theorem extOp_hmENorm_le_V [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : E → ℝ) (hw : extMemWkpOnLoc 2 m D.U w),
      (hmENorm Set.univ m (D.op w)).toReal
        ≤ C * (wkpENormLoc 2 m D.U w hw).toReal := by
  obtain ⟨C, hC0, hC⟩ := extOp_memWkpOn_V (n := n) (m := m) D hUb hC1
  refine ⟨C, hC0, fun w hw => ?_⟩
  obtain ⟨h, hle⟩ := hC w hw
  have hEq : hmENorm Set.univ m (D.op w) = wkpENorm 2 m Set.univ (D.op w) h :=
    hmz_hmENorm_eq h
  have htop : wkpENormLoc 2 m D.U w hw < ⊤ := by
    rw [wkpENormLoc]
    exact wkpENormLocJet_lt_top _
  have hfin : ENNReal.ofReal C * wkpENormLoc 2 m D.U w hw ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop.ne
  rw [hEq]
  calc (wkpENorm 2 m Set.univ (D.op w) h).toReal
      ≤ (ENNReal.ofReal C * wkpENormLoc 2 m D.U w hw).toReal :=
        ENNReal.toReal_mono hfin hle
    _ = C * (wkpENormLoc 2 m D.U w hw).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0.le]

/-- **第 2 件（W 侧，`q = m+2`）**：`t ↦ ‖ū(t)‖_{H^{m+2}(ℝⁿ)}` 属于 `L²(0,T)`。 -/
theorem memLp_hmENorm_extOp_of_jets [NeZero n] {m : ℕ}
    (D : ExtOpData (n := n) (m + 1)) (hUb : Bornology.IsBounded D.U)
    (hC1 : traceIsC1Boundary D.U) {T : ℝ} {u : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (hLpJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Ju t).jet β.1)))
    (hA : ∀ α : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable
        (fun t => h1ZeroLp Set.univ
          (hmzDerivRep Set.univ (m + 1 + 1) (fun t => D.op (u t)) α t))
        (volume.restrict (Set.Ioo 0 T))) :
    MemLp (fun t => (hmENorm Set.univ (m + 1 + 1) (D.op (u t))).toReal) 2
      (volume.restrict (Set.Ioo 0 T)) := by
  obtain ⟨C, -, hC⟩ := extOp_hmENorm_le (n := n) (m := m) D hUb hC1
  refine memLp_hmENorm_extOp_of_bd (q := m + 1 + 1) D Ju ?_ hLpJu hC
  exact aestronglyMeasurable_hmENorm_extOp D
    (Filter.Eventually.of_forall fun t =>
      memWkpOn_extOp_of_loc D hUb hC1 (Ju t).extMemWkpOnLoc) hA

/-- **第 2 件（V 侧，`q = m`）**：`t ↦ ‖v̄(t)‖_{H^m(ℝⁿ)}` 属于 `L²(0,T)`。 -/
theorem memLp_hmENorm_extOp_of_jets_V [NeZero n] {m : ℕ}
    (D : ExtOpData (n := n) (m + 1)) (hUb : Bornology.IsBounded D.U)
    (hC1 : traceIsC1Boundary D.U) {T : ℝ} {v : ℝ → E → ℝ}
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (hLpJv : ∀ β : ↥(listsUpTo (n := n) m),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Jv t).jet β.1)))
    (hA : ∀ α : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable
        (fun t => h1ZeroLp Set.univ
          (hmzDerivRep Set.univ m (fun t => D.op (v t)) α t))
        (volume.restrict (Set.Ioo 0 T))) :
    MemLp (fun t => (hmENorm Set.univ m (D.op (v t))).toReal) 2
      (volume.restrict (Set.Ioo 0 T)) := by
  obtain ⟨C, -, hC⟩ := extOp_hmENorm_le_V (n := n) (m := m) D hUb hC1
  refine memLp_hmENorm_extOp_of_bd (q := m) D Jv ?_ hLpJv hC
  exact aestronglyMeasurable_hmENorm_of_derivClass (k := m)
    (Filter.Eventually.of_forall fun t =>
      extOp_memWkpOn_V_mem D hUb hC1 (Jv t).extMemWkpOnLoc) hA

/-! ## 4. 第 3 件：零阶类的强可测性

`hA` 在 `α = []` 处给出 `t ↦ [D^[]u(t)]` 的类强可测性；`hmzDerivRep … [] t` 与
`D.op (u t)` 在 `volume` 上 a.e. 相等（`[]` 阶弱导数的定义就是函数本身），
故两者的 `h1ZeroLp` 类相同。 -/

/-- **第 3 件（一般阶数）**：`t ↦ [D.op (u t)]` 的类强可测性。 -/
theorem aestronglyMeasurable_h1ZeroLp_extOp [NeZero n] {M q : ℕ}
    (D : ExtOpData (n := n) M) {T : ℝ} {u : ℝ → E → ℝ}
    (hW : ∀ t, MemWkpOn 2 q Set.univ (D.op (u t)))
    (hA : ∀ α : ↥(listsUpTo (n := n) q),
      AEStronglyMeasurable
        (fun t => h1ZeroLp Set.univ
          (hmzDerivRep Set.univ q (fun t => D.op (u t)) α t))
        (volume.restrict (Set.Ioo 0 T))) :
    AEStronglyMeasurable (fun t => h1ZeroLp Set.univ (D.op (u t)))
      (volume.restrict (Set.Ioo 0 T)) := by
  classical
  have h0 := hA ⟨[], mem_listsUpTo.mpr (Nat.zero_le q)⟩
  refine h0.congr (Filter.Eventually.of_forall fun t => ?_)
  refine h1ZeroLp_congr (memLp_hmzDerivRep _ (hW t)) (MemWkpOn.memLp (hW t)) ?_
  rw [hmzDerivRep_of_mem (Ω := Set.univ) (u := fun t => D.op (u t))
    ⟨[], mem_listsUpTo.mpr (Nat.zero_le q)⟩ (t := t) (hW t)]
  exact Filter.EventuallyEq.of_eq
    (Classical.choose_spec
      (MemHkOn.toMemWkpOn (hW t) [] (by simp))).1

/-- **第 3 件（W 侧）**。 -/
theorem aestronglyMeasurable_h1ZeroLp_extOp_W [NeZero n] {m : ℕ}
    (D : ExtOpData (n := n) (m + 1)) (hUb : Bornology.IsBounded D.U)
    (hC1 : traceIsC1Boundary D.U) {T : ℝ} {u : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (hmeasJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Ju t).jet β.1))
        (volume.restrict (Set.Ioo 0 T))) :
    AEStronglyMeasurable (fun t => h1ZeroLp Set.univ (D.op (u t)))
      (volume.restrict (Set.Ioo 0 T)) :=
  aestronglyMeasurable_h1ZeroLp_extOp (q := m + 1 + 1) D
    (fun t => memWkpOn_extOp_of_loc D hUb hC1 (Ju t).extMemWkpOnLoc)
    (aestronglyMeasurable_hmzDerivRep_extOp_W D hUb hC1 Ju hmeasJu)

/-- **第 3 件（V 侧）**。 -/
theorem aestronglyMeasurable_h1ZeroLp_extOp_V [NeZero n] {m : ℕ}
    (D : ExtOpData (n := n) (m + 1)) (hUb : Bornology.IsBounded D.U)
    (hC1 : traceIsC1Boundary D.U) {T : ℝ} {v : ℝ → E → ℝ}
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (hmeasJv : ∀ β : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Jv t).jet β.1))
        (volume.restrict (Set.Ioo 0 T))) :
    AEStronglyMeasurable (fun t => h1ZeroLp Set.univ (D.op (v t)))
      (volume.restrict (Set.Ioo 0 T)) :=
  aestronglyMeasurable_h1ZeroLp_extOp (q := m) D
    (fun t => extOp_memWkpOn_V_mem D hUb hC1 (Jv t).extMemWkpOnLoc)
    (aestronglyMeasurable_hmzDerivRep_extOp_V D hUb hC1 Jv hmeasJv)

/-! ## 5. 第 5 件：`HasWeakDerivTimeAgainst Set.univ T ū v̄`

`hderiv` 在 `α = []` 处给出 `extWcurve D u []` 与 `extVcurve D v []` 的时间弱导数关系。
两条曲线在**每个** `t` 都与 `D.op (u t)` / `D.op (v t)` 相差一个零测集（`[]` 阶弱导数
就是函数本身），故 `L²` 类相等（`h1ZeroLpVol_congr`）。

对试验函数 `w ∈ C_c^∞(ℝⁿ)`，取 `y := [w] ∈ L²(ℝⁿ)`，用
`HasWeakDerivTime.map_clm` 把弱导数关系推过连续线性泛函 `⟪y, ·⟫`，
再用 `inner_toLp_eq_integral_vol` 把内积写成积分，即得笔记
`∫ φ' ∫_ℝⁿ ū w = -∫ φ ∫_ℝⁿ v̄ w` 的形式。 -/

/-- **第 5 件**：射流编码下的时间弱导数推出 `HasWeakDerivTimeAgainst Set.univ`。 -/
theorem hasWeakDerivTimeAgainst_extOp [NeZero n] {m : ℕ}
    (D : ExtOpData (n := n) (m + 1)) (hUb : Bornology.IsBounded D.U)
    (hC1 : traceIsC1Boundary D.U) {T : ℝ} {u v : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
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
    (hderiv : ∀ α, α.length ≤ m → HasWeakDerivTime T
      (fun s => h1ZeroLpVol (extWcurve D u α s))
      (fun s => h1ZeroLpVol (extVcurve D v α s))) :
    HasWeakDerivTimeAgainst Set.univ T (fun t => D.op (u t)) (fun t => D.op (v t)) := by
  classical
  -- `hderiv` 在 `α = []` 处
  have hd0 : HasWeakDerivTime T
      (fun s => h1ZeroLpVol (extWcurve D u ([] : MultiIndex n) s))
      (fun s => h1ZeroLpVol (extVcurve D v ([] : MultiIndex n) s)) :=
    hderiv [] (Nat.zero_le m)
  -- 两条曲线的 `MemLpTime`
  have hUm : MemLpTime 2 T
      (fun s => h1ZeroLpVol (extWcurve D u ([] : MultiIndex n) s)) :=
    extWcurve_memLpTime D Ju hmeasJu hLpJu
      (fun γ => extJetL2Layer_W D hUb hC1 γ) ([] : MultiIndex n)
  have hVm : MemLpTime 2 T
      (fun s => h1ZeroLpVol (extVcurve D v ([] : MultiIndex n) s)) :=
    extVcurve_memLpTime D Jv hmeasJv hLpJv
      (fun α => extJetL2Layer_V D hUb hC1 α) ([] : MultiIndex n) (Nat.zero_le m)
  -- 逐时刻的类等式：`extWcurve []` / `extVcurve []` 的类就是 `D.op (u t)` / `D.op (v t)`
  have hUcoe : ∀ s, h1ZeroLpVol (extWcurve D u ([] : MultiIndex n) s)
      = h1ZeroLpVol (D.op (u s)) := by
    intro s
    have hW : MemWkpOn 2 (m + 1 + 1) Set.univ (D.op (u s)) :=
      memWkpOn_extOp_of_loc D hUb hC1 (Ju s).extMemWkpOnLoc
    have hWk : MemHkOn (m + 1 + 1) Set.univ (D.op (u s)) := hW
    refine h1ZeroLpVol_congr (extWcurve_memLp D hUb hC1 Ju [] s)
      (by simpa using MemWkpOn.memLp hW) ?_
    rw [extWcurve_eq_class (u := u) (γ := ([] : MultiIndex n)) D
      (Nat.zero_le (m + 1 + 1)) s,
      hmzDerivRep_of_mem (Ω := Set.univ) (u := fun _ => D.op (u s))
        ⟨[], mem_listsUpTo.mpr (Nat.zero_le (m + 1 + 1))⟩ (t := 0) hWk]
    exact Filter.EventuallyEq.of_eq
      (Classical.choose_spec (MemHkOn.toMemWkpOn hWk [] (by simp))).1
  have hVcoe : ∀ s, h1ZeroLpVol (extVcurve D v ([] : MultiIndex n) s)
      = h1ZeroLpVol (D.op (v s)) := by
    intro s
    have hW : MemWkpOn 2 m Set.univ (D.op (v s)) :=
      extOp_memWkpOn_V_mem D hUb hC1 (Jv s).extMemWkpOnLoc
    have hWk : MemHkOn m Set.univ (D.op (v s)) := hW
    refine h1ZeroLpVol_congr
      (extVcurve_memLp D (fun t => extOp_memWkpOn_V_mem D hUb hC1
        (Jv t).extMemWkpOnLoc) [] s) (by simpa using MemWkpOn.memLp hW) ?_
    rw [extVcurve_eq_class (v := v) (α := ([] : MultiIndex n)) D
      (Nat.zero_le m) s,
      hmzDerivRep_of_mem (Ω := Set.univ) (u := fun _ => D.op (v s))
        ⟨[], mem_listsUpTo.mpr (Nat.zero_le m)⟩ (t := 0) hWk]
    exact Filter.EventuallyEq.of_eq
      (Classical.choose_spec (MemHkOn.toMemWkpOn hWk [] (by simp))).1
  intro φ hφ hcφ hsupp w hw
  have hwLp : MemLp w 2 Vol := memLp_of_testFunction_univ hw
  -- 内积写成积分
  have hinnerU : ∀ s, ⟪h1ZeroLpVol w, h1ZeroLpVol (extWcurve D u ([] : MultiIndex n) s)⟫
      = ∫ x, D.op (u s) x * w x := by
    intro s
    rw [hUcoe s]
    have hmem : MemLp (D.op (u s)) 2 Vol := by
      simpa using MemWkpOn.memLp (memWkpOn_extOp_of_loc D hUb hC1 (Ju s).extMemWkpOnLoc)
    rw [h1ZeroLpVol_eq_toLp hmem]
    rw [inner_toLp_eq_integral_vol (y := h1ZeroLpVol w) (f := D.op (u s)) hmem]
    refine integral_congr_ae ?_
    filter_upwards [h1ZeroLpVol_coeFn_ae_eq hwLp] with x hx
    rw [hx]
    ring
  have hinnerV : ∀ s, ⟪h1ZeroLpVol w, h1ZeroLpVol (extVcurve D v ([] : MultiIndex n) s)⟫
      = ∫ x, D.op (v s) x * w x := by
    intro s
    rw [hVcoe s]
    have hmem : MemLp (D.op (v s)) 2 Vol := by
      simpa using MemWkpOn.memLp (extOp_memWkpOn_V_mem D hUb hC1 (Jv s).extMemWkpOnLoc)
    rw [h1ZeroLpVol_eq_toLp hmem]
    rw [inner_toLp_eq_integral_vol (y := h1ZeroLpVol w) (f := D.op (v s)) hmem]
    refine integral_congr_ae ?_
    filter_upwards [h1ZeroLpVol_coeFn_ae_eq hwLp] with x hx
    rw [hx]
    ring
  -- 标量弱导数关系
  have hscal := HasWeakDerivTime.integral_eq_neg
    (HasWeakDerivTime.map_clm hUm hVm hd0 (innerSL ℝ (h1ZeroLpVol w))) hφ hcφ hsupp
  simp only [innerSL_apply_apply, smul_eq_mul] at hscal
  have h1 : (∫ t in Set.Ioo 0 T, deriv φ t *
        (∫ x in (Set.univ : Set E), (fun t => D.op (u t)) t x * w x))
      = ∫ t in Set.Ioo 0 T, deriv φ t *
          ⟪h1ZeroLpVol w, h1ZeroLpVol (extWcurve D u ([] : MultiIndex n) t)⟫ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [hinnerU t]
    simp
  have h2 : (∫ t in Set.Ioo 0 T, φ t *
        (∫ x in (Set.univ : Set E), (fun t => D.op (v t)) t x * w x))
      = ∫ t in Set.Ioo 0 T, φ t *
          ⟪h1ZeroLpVol w, h1ZeroLpVol (extVcurve D v ([] : MultiIndex n) t)⟫ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [hinnerV t]
    simp
  rw [h1, h2]
  exact hscal

/-! ## 6. 装配：`MemL2HmZeroTimeMeas` 与最终定理

第 1–4 件给出 `MemL2HmZeroTime` 的四个合取项，第 2 节的 A 项给出
`MemL2HmZeroTimeMeas` 的第一可测性合取项，B 项（陈述层假设）给出第二个。
第 5 件给出 `HasWeakDerivTimeAgainst`。于是 `betterSpaceMap_zeroTrace` 直接给出定理 4。 -/

/-- **`ū = D.op (u ·)` 的 `MemL2HmZeroTime`**（第 1/2/3/4 件）。 -/
theorem memL2HmZeroTime_extOp [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {u : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (hmeasJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Ju t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Ju t).jet β.1)))
    (hjoint : AEStronglyMeasurable (Function.uncurry (fun t x => D.op (u t) x))
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.univ : Set E)))) :
    MemL2HmZeroTime Set.univ T (m + 1 + 1) (fun t => D.op (u t)) := by
  refine ⟨?_, memLp_hmENorm_extOp_of_jets D hUb hC1 Ju hLpJu
      (aestronglyMeasurable_hmzDerivRep_extOp_W D hUb hC1 Ju hmeasJu),
    aestronglyMeasurable_h1ZeroLp_extOp_W D hUb hC1 Ju hmeasJu, hjoint⟩
  filter_upwards with t
  exact memWkp0On_extOp_W D hUb hC1 (Ju t).extMemWkpOnLoc

/-- **`v̄ = D.op (v ·)` 的 `MemL2HmZeroTime`**。 -/
theorem memL2HmZeroTime_extOp_V [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {v : ℝ → E → ℝ}
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (hmeasJv : ∀ β : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Jv t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJv : ∀ β : ↥(listsUpTo (n := n) m),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Jv t).jet β.1)))
    (hjoint : AEStronglyMeasurable (Function.uncurry (fun t x => D.op (v t) x))
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.univ : Set E)))) :
    MemL2HmZeroTime Set.univ T m (fun t => D.op (v t)) := by
  refine ⟨?_, memLp_hmENorm_extOp_of_jets_V D hUb hC1 Jv hLpJv
      (aestronglyMeasurable_hmzDerivRep_extOp_V D hUb hC1 Jv hmeasJv),
    aestronglyMeasurable_h1ZeroLp_extOp_V D hUb hC1 Jv hmeasJv, hjoint⟩
  filter_upwards with t
  exact memWkp0On_extOp D (v t) (extOp_memWkpOn_V_mem D hUb hC1 (Jv t).extMemWkpOnLoc)

/-- **`ū` 的 `MemL2HmZeroTimeMeas`**（在 `MemL2HmZeroTime` 之上补 A、B 两项）。 -/
theorem memL2HmZeroTimeMeas_extOp [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {u : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (hmeasJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Ju t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Ju t).jet β.1)))
    (hjoint : AEStronglyMeasurable (Function.uncurry (fun t x => D.op (u t) x))
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.univ : Set E))))
    (hrep : ∀ α : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable
        (Function.uncurry (hmzDerivRep Set.univ (m + 1 + 1) (fun t => D.op (u t)) α))
        ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.univ : Set E)))) :
    MemL2HmZeroTimeMeas Set.univ T (m + 1 + 1) (fun t => D.op (u t)) :=
  ⟨memL2HmZeroTime_extOp D hUb hC1 Ju hmeasJu hLpJu hjoint,
    aestronglyMeasurable_hmzDerivRep_extOp_W D hUb hC1 Ju hmeasJu, hrep⟩

/-- **`v̄` 的 `MemL2HmZeroTimeMeas`**。 -/
theorem memL2HmZeroTimeMeas_extOp_V [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {v : ℝ → E → ℝ}
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (hmeasJv : ∀ β : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Jv t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJv : ∀ β : ↥(listsUpTo (n := n) m),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Jv t).jet β.1)))
    (hjoint : AEStronglyMeasurable (Function.uncurry (fun t x => D.op (v t) x))
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.univ : Set E))))
    (hrep : ∀ α : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable
        (Function.uncurry (hmzDerivRep Set.univ m (fun t => D.op (v t)) α))
        ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.univ : Set E)))) :
    MemL2HmZeroTimeMeas Set.univ T m (fun t => D.op (v t)) :=
  ⟨memL2HmZeroTime_extOp_V D hUb hC1 Jv hmeasJv hLpJv hjoint,
    aestronglyMeasurable_hmzDerivRep_extOp_V D hUb hC1 Jv hmeasJv, hrep⟩

/-- **定理 4（射流编码下的最终定理）**。

LaTeX: `theorem:ch05-更好空间映射`（`section-09.tex`）

笔记原文（陈述）：

```text
设 U 开、有界，∂U 光滑。取 m 为非负整数。设 u ∈ L²(0,T;H^{m+2}(U))，
且 u' ∈ L²(0,T;H^m(U))。
(i) 则 u ∈ C([0,T];H^{m+1}(U))（在一个零测集上重新定义之后）；
(ii) max_{0≤t≤T}‖u(t)‖_{H^{m+1}(U)} ≤ C(‖u‖_{L²(0,T;H^{m+2}(U))} + ‖u'‖_{L²(0,T;H^m(U))})，
其中 C 只依赖于 T、U 与 m。
```

假设对应：
  - 笔记「U 开、有界」 ↔ `D.Uopen : IsOpen D.U`（`ExtOpData` 的字段）与
    `hUb : Bornology.IsBounded D.U`
  - 笔记「∂U 光滑」 ↔ `hC1 : traceIsC1Boundary D.U`（扩张算子显式公式的正则性）
  - 笔记「u ∈ L²(0,T;H^{m+2}(U))」 ↔ 射流数据 `Ju : ∀t, ExtWkpJet 2 (m+2) D.U (u t)`
    与 `hmeasJu`（各阶类强可测）、`hLpJu`（各阶 `L²(0,T;L²(U))`）；
    其中「Bochner 空间的取值强可测性」对应 `hujoint`、`hurep`（见第三节）
  - 笔记「u' = v ∈ L²(0,T;H^m(U))」 ↔ `Jv`、`hmeasJv`、`hLpJv`（+ `hvjoint`、`hvrep`）
  - 笔记「u' = u 的时间弱导数」 ↔ `hderiv`（其 `α = []` 项给出
    `HasWeakDerivTimeAgainst Set.univ T ū v̄`，即第 5 件）
结论对应：
  - (i) ↔ `∃ F, MemCTimeHm Set.univ T (m+1) F ∧ (fun t => D.op (u t)) =ᵐ F`
    （对延拓 `ū = Eu` 陈述；`D.op u` 与 `extWcurve D u []` 的 `L²` 类 a.e. 相同，
    见 `betterSpaceMap_jet_jetclass`；限制回 `U` 即得笔记形式）
  - (ii) ↔ 尾部的 `∃ C, 0 < C ∧ ∀ t ∈ Icc 0 T, (hmENorm Set.univ (m+1) (F t)).toReal ≤ C * …`，
    右端是 `L²(0,T;H^{m+2}(ℝⁿ))` 与 `L²(0,T;H^m(ℝⁿ))` 半范数（对延拓函数）
量词顺序：笔记的 `∀ u ∃ C` ↔ Lean 的 `∀ u v, … → ∃ F, … ∧ ∃ C, …`（未交换）
常数：`C` 只依赖 `T`、`m` 与 `D` 的固定数据，不出现 `u`、`v`

证明：五件搬运把 §9 数据变成 `betterSpaceMap_zeroTrace` 的三条假设，直接调用。 -/
theorem betterSpaceMap_jet [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    {T : ℝ} (hT : 0 < T) (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u v : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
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
    (hujoint : AEStronglyMeasurable (Function.uncurry (fun t x => D.op (u t) x))
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.univ : Set E))))
    (hvjoint : AEStronglyMeasurable (Function.uncurry (fun t x => D.op (v t) x))
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.univ : Set E))))
    (hurep : ∀ α : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable
        (Function.uncurry (hmzDerivRep Set.univ (m + 1 + 1) (fun t => D.op (u t)) α))
        ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.univ : Set E))))
    (hvrep : ∀ α : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable
        (Function.uncurry (hmzDerivRep Set.univ m (fun t => D.op (v t)) α))
        ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.univ : Set E))))
    (hderiv : ∀ α, α.length ≤ m → HasWeakDerivTime T
      (fun s => h1ZeroLpVol (extWcurve D u α s))
      (fun s => h1ZeroLpVol (extVcurve D v α s))) :
    ∃ F : ℝ → E → ℝ, MemCTimeHm Set.univ T (m + 1) F ∧
      (fun t => D.op (u t)) =ᵐ[volume.restrict (Set.Ioo 0 T)] F ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T,
        (hmENorm Set.univ (m + 1) (F t)).toReal ≤
          C * ((eLpNorm (fun τ => (hmENorm Set.univ (m + 1 + 1) (D.op (u τ))).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal +
              (eLpNorm (fun τ => (hmENorm Set.univ m (D.op (v τ))).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal) :=
  betterSpaceMap_zeroTrace (Ω := Set.univ) hT
    (memL2HmZeroTimeMeas_extOp D hUb hC1 Ju hmeasJu hLpJu hujoint hurep)
    (memL2HmZeroTimeMeas_extOp_V D hUb hC1 Jv hmeasJv hLpJv hvjoint hvrep)
    (hasWeakDerivTimeAgainst_extOp D hUb hC1 Ju Jv hmeasJu hLpJu hmeasJv hLpJv hderiv)

/-- **最终定理的射流形式**：`F` 同时是 §9 零阶射流 `extWcurve D u []` 的连续代表元
（`L²` 类意义下 a.e. 相等）。 -/
theorem betterSpaceMap_jet_jetclass [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    {T : ℝ} (hT : 0 < T) (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u v : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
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
    (hujoint : AEStronglyMeasurable (Function.uncurry (fun t x => D.op (u t) x))
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.univ : Set E))))
    (hvjoint : AEStronglyMeasurable (Function.uncurry (fun t x => D.op (v t) x))
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.univ : Set E))))
    (hurep : ∀ α : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable
        (Function.uncurry (hmzDerivRep Set.univ (m + 1 + 1) (fun t => D.op (u t)) α))
        ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.univ : Set E))))
    (hvrep : ∀ α : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable
        (Function.uncurry (hmzDerivRep Set.univ m (fun t => D.op (v t)) α))
        ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.univ : Set E))))
    (hderiv : ∀ α, α.length ≤ m → HasWeakDerivTime T
      (fun s => h1ZeroLpVol (extWcurve D u α s))
      (fun s => h1ZeroLpVol (extVcurve D v α s))) :
    ∃ F : ℝ → E → ℝ, MemCTimeHm Set.univ T (m + 1) F ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        h1ZeroLpVol (extWcurve D u ([] : MultiIndex n) t) = h1ZeroLpVol (F t)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T,
        (hmENorm Set.univ (m + 1) (F t)).toReal ≤
          C * ((eLpNorm (fun τ => (hmENorm Set.univ (m + 1 + 1) (D.op (u τ))).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal +
              (eLpNorm (fun τ => (hmENorm Set.univ m (D.op (v τ))).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal) := by
  obtain ⟨F, hF, hae, hbdd⟩ :=
    betterSpaceMap_jet D hT hUb hC1 Ju Jv hmeasJu hLpJu hmeasJv hLpJv
      hujoint hvjoint hurep hvrep hderiv
  refine ⟨F, hF, ?_, hbdd⟩
  -- `extWcurve []` 的类 = `D.op (u t)` 的类 = `F t` 的类（a.e. `t`）
  have hUcoe : ∀ s, h1ZeroLpVol (extWcurve D u ([] : MultiIndex n) s)
      = h1ZeroLpVol (D.op (u s)) := by
    intro s
    have hW : MemWkpOn 2 (m + 1 + 1) Set.univ (D.op (u s)) :=
      memWkpOn_extOp_of_loc D hUb hC1 (Ju s).extMemWkpOnLoc
    have hWk : MemHkOn (m + 1 + 1) Set.univ (D.op (u s)) := hW
    refine h1ZeroLpVol_congr (extWcurve_memLp D hUb hC1 Ju [] s)
      (by simpa using MemWkpOn.memLp hW) ?_
    rw [extWcurve_eq_class (u := u) (γ := ([] : MultiIndex n)) D
      (Nat.zero_le (m + 1 + 1)) s,
      hmzDerivRep_of_mem (Ω := Set.univ) (u := fun _ => D.op (u s))
        ⟨[], mem_listsUpTo.mpr (Nat.zero_le (m + 1 + 1))⟩ (t := 0) hWk]
    exact Filter.EventuallyEq.of_eq
      (Classical.choose_spec (MemHkOn.toMemWkpOn hWk [] (by simp))).1
  filter_upwards [hae] with t ht
  rw [hUcoe t, ht]

end ch05s09

end LeanProject.PDE
