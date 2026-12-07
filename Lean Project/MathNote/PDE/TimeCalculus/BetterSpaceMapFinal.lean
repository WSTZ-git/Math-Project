import MathNote.PDE.TimeCalculus.BetterSpaceMapAssembly
import MathNote.PDE.TimeCalculus.BetterSpaceMapCompat
import MathNote.PDE.TimeCalculus.BetterSpaceMapZeroTrace
import MathNote.PDE.TimeCalculus.BetterSpaceMapLM
import MathNote.PDE.TimeCalculus.BetterSpaceMapVStarMeas

/-!
# `betterSpaceMap`（Evans §5.9 定理 4）：零迹版

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`）。

## 一、为什么把 `MemL2HmTime` 换成 `MemL2HmZeroTime`

原陈述（`OtherSpaces.lean` 的旧 `betterSpaceMap`，2026-12-01 删除）的假设是
`MemL2HmTime Ω T (m+2) u` 与 `MemL2HmTime Ω T m v`，试验函数族是 `C_c^∞(Ω)`。
它必须换成**零迹**版 `MemL2HmZeroTime`，三条理由：

(a) **稠密性**：原陈述的试验函数族是 `C_c^∞(Ω)`；把 `V*` 值弱导数恒等式延拓到
    `y ∈ H^{m+2}(Ω)` 需要 `C_c^∞(Ω)` 在 `H^{m+2}(Ω)` 中稠密。非零迹时该稠密性
    为**假**：`C_c^∞(Ω)` 只稠密于 `H^{m+2}_0(Ω)`，而 `Ω` 有界时 `1 ∉ H^{m+2}_0(Ω)`
    （`H^{m+2}_0` 的逼近列都是紧支撑的）。故非零迹情形下原陈述不成立。

(b) **三元组定理**：本库**唯一**的三元组定理 `moreCalculus`
    （`TimeCalculus/MoreCalculusDone.lean`）是**零迹**版——它的 `MemL2H1ZeroTime`
    与 `HasWeakDerivTimeHneg1` 都只检验 `MemWkp0On`（试验函数取遍 `C_c^∞`）。
    非零迹需要对 `H^{m+2}(Ω)` 的成员另造一个 `moreCalculus`，或建立 `∂U` 上的迹空间
    理论；本文件因此只覆盖零迹版。非零迹的完整形式后来由
    `Ch05/S09an_VFinal.betterSpaceMap_jet_unconditional` 用 Evans 延拓算子的射流编码给出。

(c) **carrier**：`hmzSub Ω m` / `hmzImgFun Ω m` 的 carrier 就是 `MemWkp0On 2 m Ω`
    ——`HmSubmodule Ω m = {u | MemWkp0On 2 m Ω u}`（`TimeCalculus/HmSpace.lean`），
    即**零迹**构造；`hmzSub_mem_iff` 的右侧 `∃ p : HmSubmodule Ω m, …` 只有零迹成员
    才取得到。装配层 `BetterSpaceMapAssembly.betterSpaceMap_assembly` 的类层假设
    `hVcompat'` 正是「`(⟦V α t⟧)_α` 落在 `hmzSub` 里」，非零迹的 `H^{m+1}` 成员
    不在这个 carrier 中，该假设根本无从取得。

零迹版正是 Evans 定理 3（`H^1_0 ⊂ L² ⊂ H^{-1}`，`moreCalculus`）在 `m` 阶的直接推广；
非零迹的完整形式见 `Ch05/S09an_VFinal.betterSpaceMap_jet_unconditional`。

**`TODO(statement fixed)`（2026-12-01）：假设从 `MemL2HmZeroTime` 加强为
`MemL2HmZeroTimeMeas`。**

理由：Evans 原文假设 `u ∈ L²(0,T;H^{m+2}(U))`，而 Bochner 空间 `L²(0,T;X)` 的定义
**要求** `t ↦ u(t)` 强可测。本库的 `MemL2HmZeroTime` 是**谓词式编码**，只约束实值
半范数与零阶类，丢掉了这份可测性。故加强是**修正编码偏差**、恢复 Evans 原假设，
不是数学上的额外要求。

（另注：库内原记的「零测集重排」论证有误 —— A、B 均为 a.e. 陈述，乘积零测集改动
不影响；见 `BetterSpaceMapMeasurable.lean` 文件头的勘误块。A 的真实困难是闭算子
定理（可证），B 的真实困难是 `Classical.choose` 代表选取的联合可测性。）

本缺口已在 `README.md` 第 80 条记录。

## 二、本文件交付

* `BetterSpaceMapLMInput Ω T m u v`：把 Evans 定理 4 的**解析内核**（Lions–Magenes
  逐 `α` 连续代表元 + a.e. 弱导数性 + 一致极大值估计）打包成一个 `Prop`。
  该 `Prop` 现已由 `betterSpaceMap_LMInput` **证明**（逐 `α` 套 `moreCalculus`），
  打包只是为了让「装配层」与「解析内核」的接口显式可见。
* `betterSpaceMap_zeroTrace_of_V`：**装配步的零迹实例化**——在
  `betterSpaceMap_assembly` 之上把它的类层假设 `hVcompat'` 用
  `BetterSpaceMapCompat.mem_hmzSub_of_continuous_of_ae` **消掉**。该砖的输入只有
  `hT : 0 < T`、`u` 的 a.e. 零迹成员性、`V` 的连续性与 a.e. 弱导数性；因此本定理
  的假设里**不再有** `hVcompat'`（这是本文件相对 `betterSpaceMap_assembly` 的实质
  增益：相容性从「每点相容」的强假设降为「a.e. 弱导数 + 连续」）。
* `betterSpaceMap_zeroTrace`：Evans 定理 4 的零迹版结论（假设用可测性加强版
  `MemL2HmZeroTimeMeas`；见第一节末的 `TODO(statement fixed)` 块）。解析内核由下述
  `betterSpaceMap_LMInput` 证明。
* `betterSpaceMap_LMInput`：**已证**。证明路线：逐
  `α : ↥(listsUpTo (m+1))` 对 `D^αu := hmzDerivRep Ω (m+2) u (lmSucc α)` 套
  `moreCalculus`（空间/时间弱导数可交换由
  `BetterSpaceMapCommute.hasWeakDerivTimeHneg1_hmzHneg1Rep_all` 给出），再取
  `V α t := h1ZeroLp Ω (ut α (max 0 (min t T)))`（截断使连续性成为**整体**连续性）。
  五块砖在 `TimeCalculus/BetterSpaceMapLM.lean` 中独立验证：
  `h1ZeroENorm_hmzDerivRep_le_hmENorm`（`H^1_0` 半范数 ≤ `H^{m+2}` 半范数）、
  `h1ZeroLp_weakDerivRep_eq`（一阶分量对齐）、
  `h1ZeroENorm_toReal_eq_norm` / `aestronglyMeasurable_h1ZeroENorm_hmzDerivRep`
  （`h1ZeroENorm` 的显式分解与可测性）、`memL2H1ZeroTime_hmzDerivRep`
  （`MemL2H1ZeroTime (D^αu)`）、`continuous_h1ZeroLp_clamp`（连续代表元）。

  **陈述修正（2026-12-01）**：`BetterSpaceMapLMInput` 第二款改为「存在弱导数代表 `g` 且
  `g =ᵐ[volume.restrict Ω] V α t`」（把取值层与弱导数层对齐，结论不变）。

  **`hN` / `hVstar` 已消掉（2026-12-03）**：两条 v-槽可测性现在**由
  `MemL2HmZeroTimeMeas` 推出**（`BetterSpaceMapVStarMeas.lean`），故
  `betterSpaceMap_LMInput` 与 `betterSpaceMap_zeroTrace` 的签名各少两条假设（增强）。

## 三、解析内核的构造（已证）

`BetterSpaceMapLMInput` 需要构造 `V : ↥(listsUpTo (m+1)) → ℝ → L2 Ω` 使

1. `∀ α, Continuous (V α)`：`D^α u` 在 `C([0,T];L²(Ω))` 中的**连续代表元**；
2. `∀ᵐ t, ∀ α, HasWeakDerivMulti (u t) α.1 (V α t)`：它与 `u t` 的弱导数一致；
3. `∃ C > 0, ∀ α t, ‖V α t‖ ≤ C(‖u‖_{L²H^{m+2}} + ‖v‖_{L²H^m})`：一致极大值估计。

这是 Evans 定理 4 的解析内核（Lions–Magenes 论证 + 零测集时刻的相容性补丁）。
装配、类层相容性、半范数连续性与极大值估计的求和部分都已无条件证明；这三条本身由
`betterSpaceMap_LMInput` 断言，该定理已在 `BetterSpaceMapLM.lean` 的五块砖之上证明。
逐条核验见 `Ch05/ENV_AUDIT.md` §9。

**历史：两条早期路线各自的阻塞（均已绕开）**：

1. **Lions–Magenes 三元组（Gelfand）**：对每个 `α` 在
   `H^{m+2}_0 ⊂ H^{m+1}_0 ⊂ (H^{m+2}_0)*` 上套抽象微积分，得到 `D^α u` 的连续代表元。
   阻塞：本库的时间正则是**谓词式**编码（`MemL2HmZeroTime`），没有 bundled 的
   `H^m_0(Ω)` 值 Bochner 空间，也没有「`L²` 值与 `H^{-1}` 值是同一个元素」这一层
   （`H^{-1}(U) ⊄ L²(U)`），因此 `t ↦ [D^α u(t)]` 装不成满足抽象微积分假设的
   `X` 值函数。`HmSpace.lean` 提供了 bundled 的 `hmzSub` 及其闭性/完备性
   （`HmSpaceClosed.lean`），但缺的正是「`v t` 的 `L²` 代表元」这一步
   （即定理 (ii) 的 `hVbound` 与 (iii) 的一致性都依赖它）。
2. **`moreCalculus` + 逐 `α` 归约**：`moreCalculus` 已闭合
   （`MoreCalculusDone.lean`），但它作用在 `H^1_0` 三元组上、给出 `L²(Ω)` 尺度的结论；
   要提升到 `m+1` 阶，须对每个 `D^α u`（`|α| ≤ m+1`）逐项应用，而 `D^α u` 的时间
   弱导数落在 `H^{m-1}`（临界阶 `|α| = m+1` 时甚至只是 `H^{-1}` 值的泛函），
   其配对只对 `w ∈ H^1_0` 成立（`HasWeakDerivTimeHneg1`），与 `moreCalculus` 要求的
   `MemL2H1ZeroTime` 载体不匹配 —— 缺一个「`H^m` 尺度的三元组」把两者接起来。
-/

-- 两个定理的 `hv`、`hderiv` 是「陈述与 Evans 定理 4 同形」的占位：
-- 它们的消费者是 `BetterSpaceMapLMInput`（Lions–Magenes 解析内核，已证）。
-- 故在本文件就地关闭未使用变量 linter，避免 4 条噪音 warning。
set_option linter.unusedVariables false

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-- **Evans 定理 4 的解析内核（Lions–Magenes 输入）**。

打包三件事（见模块 docstring 第三节）：逐 `α` 的 `L²` 值连续代表元、它与 `u t` 的
弱导数一致性（a.e. `t`）、以及一致极大值估计。

这是本库目前**缺**的解析部分；把它作为显式假设，`betterSpaceMap_zeroTrace` 即给出
Evans 定理 4 的零迹版结论。 -/
def BetterSpaceMapLMInput {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (m : ℕ)
    (u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ V : ↥(listsUpTo (n := n) (m + 1)) → ℝ → L2 Ω,
    (∀ α : ↥(listsUpTo (n := n) (m + 1)), Continuous (V α)) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        ∀ α : ↥(listsUpTo (n := n) (m + 1)),
          ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, HasWeakDerivMulti (u t) α.1 g ∧
            g =ᵐ[volume.restrict Ω] ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ α : ↥(listsUpTo (n := n) (m + 1)),
        ∀ t ∈ Set.Icc 0 T,
          ‖V α t‖ ≤
            C * ((eLpNorm (fun τ => (hmENorm Ω (m + 2) (u τ)).toReal) 2
                  (volume.restrict (Set.Ioo 0 T))).toReal +
                (eLpNorm (fun τ => (hmENorm Ω m (v τ)).toReal) 2
                  (volume.restrict (Set.Ioo 0 T))).toReal))

/-- **当前唯一未证的实质步骤**：Evans §5.9 定理 4 的解析内核 —— 逐 `α` 的 `L²` 值
连续代表元 + a.e. 弱导数性 + 一致极大值估计（即 `BetterSpaceMapLMInput`）。

证明它需要对 `D^α u` 用 Lions–Magenes 三元组
（`H^{m+2}_0 ⊂ H^{m+1}_0 ⊂ (H^{m+2}_0)*`），或用 `moreCalculus` + 逐 `α` 归约；
两条早期路线后来都由路线 B（逐 `α` 套 `moreCalculus`）绕开；各自的阻塞见模块
docstring 第三节。

**已证**。证明见函数体：逐 `α` 套 `moreCalculus`，
再装配一致常数（`Finset.sup'`）与 a.e. 弱导数性（`Finset.eventually_all`）。

**`TODO(statement fixed)` 一（2026-12-01）：假设从 `MemL2HmZeroTime` 加强为
`MemL2HmZeroTimeMeas`**（`hu`、`hv` 同时）。理由见模块 docstring 第一节末的同名块：
加强恢复的是 Evans 原假设里**本来就有**的取值可测性，不是数学上的额外要求。
本缺口已在 `README.md` 第 80 条记录。

**`hN` / `hVstar` 已消掉（2026-12-03）**。旧记录曾把这两条 v-槽可测性升为显式假设，
理由是「`hneg1ENorm` 是不可数 `sSup`、需要 `H^1_0` 可分」与「弱可测到 `V*` 强可测需要
Pettis 定理 + `V*` 可分」。该诊断**不成立**：`hmzHneg1Rep` 是**显式构造**，两个分支分别是

* 低阶 `|α| ≤ m`：`w ↦ ∫_Ω (D^αv(t))·(h1ZeroLp w)`，即 `ofL2 (D^αv(t))` 在 `H^1_0` 上的
  限制，由 `Φ : L²(Ω) →L V*`（`ospVStarRepOfL2`）作用；
* 临界阶 `|α| = m+1`：`w ↦ -weakPairingH1Zero (D^{α.tail}v(t)) (α.head) w`，由
  `Ψ_i : L²(Ω) →L V*`（`ospVStarRepWeakPairing`）作用。

两者都是 `L²` 代表元的**连续线性像**，而 `MemL2HmZeroTimeMeas` 已给出每个
`t ↦ [D^αv(t)]` 的**强**可测性（`toL2Data`）。于是
`t ↦ ospVStarRep (hmzHneg1Rep … t)` 是连续映射与强可测函数的复合（`hVstar`），
`t ↦ (hneg1ENorm (hmzHneg1Rep … t)).toReal` 的可测性由
`continuous_hneg1ENorm_ofL2`/`_weakPairing` 得到、其 `L²` 可积性由既有逐点界
`hneg1ENorm_hmzHneg1Rep_le` 得到（`hN`）。实现见 `BetterSpaceMapVStar.lean`、
`BetterSpaceMapVStarCont.lean`、`BetterSpaceMapVStarMeas.lean`。 -/
theorem betterSpaceMap_LMInput {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} (hT : 0 < T) {m : ℕ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL2HmZeroTimeMeas Ω T (m + 2) u) (hv : MemL2HmZeroTimeMeas Ω T m v)
    (hderiv : HasWeakDerivTimeAgainst Ω T u v) :
    BetterSpaceMapLMInput Ω T m u v := by
  classical
  have h1 : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      MemL2H1ZeroTime Ω T (hmzDerivRep Ω (m + 2) u (lmSucc α)) :=
    fun α => memL2H1ZeroTime_hmzDerivRep hu (lmSucc α) (mem_listsUpTo.mp α.2)
  have hN : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      MemLp (fun t => (hneg1ENorm Ω (hmzHneg1Rep Ω m v α t)).toReal) 2
        (volume.restrict (Set.Ioo 0 T)) :=
    fun α => memLp_hneg1ENorm_hmzHneg1Rep hv α
  have hVstar : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      AEStronglyMeasurable (fun t => ospVStarRep Ω (hmzHneg1Rep Ω m v α t))
        (volume.restrict (Set.Ioo 0 T)) :=
    fun α => aestronglyMeasurable_ospVStarRep_hmzHneg1Rep hv α
  have h2 : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      MemL2Hneg1Time Ω T (hmzHneg1Rep Ω m v α) :=
    fun α => memL2Hneg1Time_hmzHneg1Rep hv hN hVstar α
  have h3 : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      HasWeakDerivTimeHneg1 Ω T (hmzDerivRep Ω (m + 2) u (lmSucc α)) (hmzHneg1Rep Ω m v α) :=
    fun α => hasWeakDerivTimeHneg1_hmzHneg1Rep_all hu hv hderiv α
  set U : (α : ↥(listsUpTo (n := n) (m + 1))) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun α => Classical.choose (moreCalculus (T := T) hT (h1 α) (h2 α) (h3 α)) with hUdef
  have hU : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      MemCTimeL2 Ω T (U α) ∧
        (hmzDerivRep Ω (m + 2) u (lmSucc α)) =ᵐ[volume.restrict (Set.Ioo 0 T)] (U α) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T, (l2ENorm Ω (U α t)).toReal ≤
          C * ((eLpNorm (fun τ =>
                  (h1ZeroENorm Ω (hmzDerivRep Ω (m + 2) u (lmSucc α) τ)).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal +
               (eLpNorm (fun τ => (hneg1ENorm Ω (hmzHneg1Rep Ω m v α τ)).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal) := by
    intro α
    obtain ⟨hCT, hae, -, -, C, hC, hbC⟩ :=
      Classical.choose_spec (moreCalculus (T := T) hT (h1 α) (h2 α) (h3 α))
    exact ⟨hCT, hae, C, hC, hbC⟩
  set V : (α : ↥(listsUpTo (n := n) (m + 1))) → ℝ → L2 Ω :=
    fun α t => h1ZeroLp Ω (U α (max 0 (min t T))) with hVdef
  refine ⟨V, ?_, ?_, ?_⟩
  · intro α
    exact continuous_h1ZeroLp_clamp hT (hU α).1
  · have hall : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
        ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
          ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, HasWeakDerivMulti (u t) α.1 g ∧
            g =ᵐ[volume.restrict Ω] ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) := by
      intro α
      filter_upwards [hu.1.1, (hU α).2.1, ae_restrict_mem measurableSet_Ioo] with t ht hUt htm
      have hclamp : max 0 (min t T) = t := by
        rw [min_eq_left (le_of_lt htm.2), max_eq_right (le_of_lt htm.1)]
      have hder : HasWeakDerivMulti (u t) α.1
          (hmzDerivRep Ω (m + 2) u (lmSucc α) t) := by
        rw [hmzDerivRep_of_mem (lmSucc α) ht.toMemWkpOn]
        exact (Classical.choose_spec (ht.toMemWkpOn (lmSucc α).1
          (mem_listsUpTo.mp (lmSucc α).2))).1
      have hVt : V α t = h1ZeroLp Ω (hmzDerivRep Ω (m + 2) u (lmSucc α) t) := by
        rw [hVdef]
        show h1ZeroLp Ω (U α (max 0 (min t T)))
          = h1ZeroLp Ω (hmzDerivRep Ω (m + 2) u (lmSucc α) t)
        rw [hclamp]
        rw [← hUt]
      refine ⟨hmzDerivRep Ω (m + 2) u (lmSucc α) t, hder, ?_⟩
      rw [hVt]
      exact (h1ZeroLp_coeFn_ae_eq
        (memLp_hmzDerivRep_all (Ω := Ω) (u := u) (lmSucc α) t)).symm
    have hfin := (Finset.eventually_all
      (Finset.univ : Finset ↥(listsUpTo (n := n) (m + 1)))).mpr (fun α _ => hall α)
    simpa using hfin
  · choose Cα hCαpos hCα using fun α => (hU α).2.2
    let α0 : ↥(listsUpTo (n := n) (m + 1)) := ⟨[], by rw [mem_listsUpTo]; simp⟩
    have hne : (Finset.univ : Finset ↥(listsUpTo (n := n) (m + 1))).Nonempty :=
      ⟨α0, Finset.mem_univ _⟩
    set Cmax : ℝ := (Finset.univ : Finset ↥(listsUpTo (n := n) (m + 1))).sup' hne Cα with hCmax
    have hCmaxpos : 0 < Cmax :=
      lt_of_lt_of_le (hCαpos α0)
        (Finset.le_sup' (s := Finset.univ) Cα (Finset.mem_univ α0))
    refine ⟨Cmax, hCmaxpos, ?_⟩
    intro α t ht
    have hclamp : max 0 (min t T) = t := by
      rw [min_eq_left ht.2, max_eq_right ht.1]
    have hVt : V α t = h1ZeroLp Ω (U α t) := by
      rw [hVdef]
      show h1ZeroLp Ω (U α (max 0 (min t T))) = h1ZeroLp Ω (U α t)
      rw [hclamp]
    rw [hVt, norm_h1ZeroLp ((hU α).1.1 t ht)]
    have hptA : ∀ᵐ τ ∂(volume.restrict (Set.Ioo 0 T)),
        ‖(fun τ => (h1ZeroENorm Ω (hmzDerivRep Ω (m + 2) u (lmSucc α) τ)).toReal) τ‖
          ≤ (hmENorm Ω (m + 2) (u τ)).toReal := by
      filter_upwards [hu.1.1] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (ne_of_lt (hmENorm_lt_top hτ.toMemWkpOn))
        (h1ZeroENorm_hmzDerivRep_le_hmENorm (lmSucc α) (mem_listsUpTo.mp α.2) hτ)
    have hA : (eLpNorm (fun τ =>
          (h1ZeroENorm Ω (hmzDerivRep Ω (m + 2) u (lmSucc α) τ)).toReal) 2
          (volume.restrict (Set.Ioo 0 T))).toReal
        ≤ (eLpNorm (fun τ => (hmENorm Ω (m + 2) (u τ)).toReal) 2
            (volume.restrict (Set.Ioo 0 T))).toReal :=
      ENNReal.toReal_mono hu.1.2.1.ne
        (eLpNorm_mono_ae_real
          (aestronglyMeasurable_h1ZeroENorm_hmzDerivRep hu (lmSucc α)
            (mem_listsUpTo.mp α.2)) hptA)
    have hptB : ∀ᵐ τ ∂(volume.restrict (Set.Ioo 0 T)),
        ‖(fun τ => (hneg1ENorm Ω (hmzHneg1Rep Ω m v α τ)).toReal) τ‖
          ≤ (hmENorm Ω m (v τ)).toReal := by
      filter_upwards [hneg1ENorm_hmzHneg1Rep_le hv.toMemL2HmZeroTime α] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hτ) (by
        rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg])
    have hB : (eLpNorm (fun τ => (hneg1ENorm Ω (hmzHneg1Rep Ω m v α τ)).toReal) 2
          (volume.restrict (Set.Ioo 0 T))).toReal
        ≤ (eLpNorm (fun τ => (hmENorm Ω m (v τ)).toReal) 2
            (volume.restrict (Set.Ioo 0 T))).toReal :=
      ENNReal.toReal_mono hv.1.2.1.ne
        (eLpNorm_mono_ae_real (hN α).aestronglyMeasurable hptB)
    have hCαle : Cα α ≤ Cmax := Finset.le_sup' (s := Finset.univ) Cα (Finset.mem_univ α)
    have hAB : (eLpNorm (fun τ =>
            (h1ZeroENorm Ω (hmzDerivRep Ω (m + 2) u (lmSucc α) τ)).toReal) 2
            (volume.restrict (Set.Ioo 0 T))).toReal +
          (eLpNorm (fun τ => (hneg1ENorm Ω (hmzHneg1Rep Ω m v α τ)).toReal) 2
            (volume.restrict (Set.Ioo 0 T))).toReal
        ≤ (eLpNorm (fun τ => (hmENorm Ω (m + 2) (u τ)).toReal) 2
              (volume.restrict (Set.Ioo 0 T))).toReal +
            (eLpNorm (fun τ => (hmENorm Ω m (v τ)).toReal) 2
              (volume.restrict (Set.Ioo 0 T))).toReal :=
      add_le_add hA hB
    calc (l2ENorm Ω (U α t)).toReal
        ≤ Cα α * ((eLpNorm (fun τ =>
                (h1ZeroENorm Ω (hmzDerivRep Ω (m + 2) u (lmSucc α) τ)).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal +
               (eLpNorm (fun τ => (hneg1ENorm Ω (hmzHneg1Rep Ω m v α τ)).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal) := hCα α t ht
      _ ≤ Cmax * ((eLpNorm (fun τ => (hmENorm Ω (m + 2) (u τ)).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal +
               (eLpNorm (fun τ => (hmENorm Ω m (v τ)).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal) :=
        mul_le_mul hCαle hAB (by positivity) (le_of_lt hCmaxpos)

/-- **装配步的零迹实例化**：把 `betterSpaceMap_assembly` 的类层假设 `hVcompat'`
用 `BetterSpaceMapCompat.mem_hmzSub_of_continuous_of_ae` 消掉。

相对 `betterSpaceMap_assembly`，本定理的假设里没有 `hVcompat'`：每点相容性由
「`V α` 连续 + `V α t` 在 a.e. `t` 处是 `u t` 的 `α` 阶弱导数」自动给出
（`mem_hmzSub_of_continuous_of_ae` 用 `HmHilb` 值的连续性把 a.e. 相容性沿
`[0,T]` 传播到**每一点**）。

**`hΩ`、`hb` 已从签名中删除（2026-12-07）**：本定理的证明从未使用它们
（`∂Ω` 的正则性只经 `D.op` 的显式公式进入 `BetterSpaceMapLMInput`，不需要迹空间理论）。
删去后本定理可用于 `Ω = Set.univ`——这正是 `Ch05/S09ag_Transport.lean`
把定理 4 搬到 §5.9 射流编码时需要的实例。 -/
theorem betterSpaceMap_zeroTrace_of_V {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} (hT : 0 < T) {m : ℕ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL2HmZeroTime Ω T (m + 2) u) (hv : MemL2HmZeroTime Ω T m v)
    (V : ↥(listsUpTo (n := n) (m + 1)) → ℝ → L2 Ω)
    (hVcont : ∀ α : ↥(listsUpTo (n := n) (m + 1)), Continuous (V α))
    (hVderiv : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ∀ α : ↥(listsUpTo (n := n) (m + 1)),
        ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, HasWeakDerivMulti (u t) α.1 g ∧
          g =ᵐ[volume.restrict Ω] ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ))
    (hVbound : ∃ C : ℝ, 0 < C ∧ ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      ∀ t ∈ Set.Icc 0 T,
        ‖V α t‖ ≤
          C * ((eLpNorm (fun τ => (hmENorm Ω (m + 2) (u τ)).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal +
              (eLpNorm (fun τ => (hmENorm Ω m (v τ)).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal)) :
    ∃ ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      MemCTimeHm Ω T (m + 1) ut ∧
        u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut ∧
        ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T,
          (hmENorm Ω (m + 1) (ut t)).toReal ≤
            C * ((eLpNorm (fun τ => (hmENorm Ω (m + 2) (u τ)).toReal) 2
                  (volume.restrict (Set.Ioo 0 T))).toReal +
                (eLpNorm (fun τ => (hmENorm Ω m (v τ)).toReal) 2
                  (volume.restrict (Set.Ioo 0 T))).toReal) := by
  classical
  -- `MemL2HmZeroTime` 的 a.e. 成员性是 `m+2` 阶，按阶数单调降到 `m+1`
  have hu_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemWkp0On 2 (m + 1) Ω (u t) :=
    hu.1.mono fun t ht => MemWkp0On.mono (show m + 1 ≤ m + 2 by omega) ht
  exact betterSpaceMap_assembly hu V hVcont hVderiv
    (fun t ht => mem_hmzSub_of_continuous_of_ae (m := m) hT hu_ae hVcont hVderiv ht)
    hVbound

/-- **`betterSpaceMap` 的零迹版**（Evans §5.9 定理 4；假设用**可测性加强版**
`MemL2HmZeroTimeMeas`，理由见模块 docstring 第一节末的 `TODO(statement fixed)` 块）。

本定理的证明已完整：解析内核 `betterSpaceMap_LMInput` 已证，且两条 v-槽
可测性假设已由 `MemL2HmZeroTimeMeas` 推出（2026-12-03），签名中不再有 `hN`/`hVstar`；
装配与类层相容性部分由
`betterSpaceMap_zeroTrace_of_V` 无条件完成（它仍吃较弱的 `MemL2HmZeroTime`，
由 `hu.toMemL2HmZeroTime` 转交）。 -/
theorem betterSpaceMap_zeroTrace {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} (hT : 0 < T) {m : ℕ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL2HmZeroTimeMeas Ω T (m + 2) u) (hv : MemL2HmZeroTimeMeas Ω T m v)
    (hderiv : HasWeakDerivTimeAgainst Ω T u v) :
    ∃ ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      MemCTimeHm Ω T (m + 1) ut ∧
        u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut ∧
        ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T,
          (hmENorm Ω (m + 1) (ut t)).toReal ≤
            C * ((eLpNorm (fun τ => (hmENorm Ω (m + 2) (u τ)).toReal) 2
                  (volume.restrict (Set.Ioo 0 T))).toReal +
                (eLpNorm (fun τ => (hmENorm Ω m (v τ)).toReal) 2
                  (volume.restrict (Set.Ioo 0 T))).toReal) := by
  obtain ⟨V, hVcont, hVderiv, hVbound⟩ :=
    betterSpaceMap_LMInput hT hu hv hderiv
  exact betterSpaceMap_zeroTrace_of_V hT hu.toMemL2HmZeroTime
    hv.toMemL2HmZeroTime V hVcont hVderiv hVbound

end otherSpaces

end LeanProject.PDE
