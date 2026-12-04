import Mathlib
import MathNote.PDE.WeakDeriv.Sobolev
import MathNote.PDE.WeakDeriv.WkpNorm
import MathNote.PDE.WeakDeriv.SobolevBasic

/-!
# 其他函数空间（Evans §5.9）

对应 LaTeX：`Chapter-05/section-09.tex`（`section:ch05-其他函数空间`）。

本文形式化 Evans《Partial Differential Equations》§5.9「其他函数空间」：

* `H^{-1}(U)`：`H^1_0(U)` 的对偶空间（`definition:ch05-H-1`）、其范数
  （`definition:ch05-H-1范数`）与刻画定理（`theorem:ch05-H-1刻画`）；
* 含时间的空间 `L^p(0,T;X)`、`C([0,T];X)`、时间弱导数、`W^{1,p}(0,T;X)`
  （`definition:ch05-Lp时间`、`definition:ch05-C时间`、`definition:ch05-时间弱导数`、
  `definition:ch05-W1p时间`）；
* 抽象微积分（`theorem:ch05-抽象微积分`）、更多微积分（`theorem:ch05-更多微积分`）、
  映入更好空间的映射（`theorem:ch05-更好空间映射`）；
* 抽象微积分的**实例化**与 Hilbert 值链式法则（本文 §二·五）：`W^{1,p}(0,T;X)`
  代表元的绝对连续性、a.e. 导数与微积分基本定理（`osp_w1pTime_calculus`），
  以及 `X` 为实 Hilbert 空间时 `t ↦ ‖u(t)‖²` 的绝对连续性与
  a.e. 导数 `2⟪u'(t),u(t)⟫`（`osp_hilbertMoreCalculus`），含
  `X = L²(Ω)`（`osp_lpMoreCalculus`）、`X = ℝ`（`osp_scalarCalculus`）、
  `X = EuclideanSpace ℝ (Fin k)`（`osp_finiteDimCalculus`、
  `osp_finiteDimMoreCalculus`）三个具体实例。

## 表示选择（务必先读）

### 1. `H^{-1}(U)`：为什么不用 `WeakDual`

LaTeX 把 `H^{-1}(U)` 定义为 `H^1_0(U)` 的对偶空间。本项目中 `H^1_0(U)` 只是
谓词 `MemWkp0On 2 1 Ω u`（`SobolevBasic.lean`），它**不是**一个
`NormedAddCommGroup` 的载体，因此无法直接写
`WeakDual ℝ {u // MemWkp0On 2 1 Ω u}`（`WeakDual` 需要拓扑向量空间结构）。
本文改用如下的**真实对偶刻画**：

`MemHneg1 Ω f` 表示 `f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ` 是 `H^1_0(U)`
上的连续线性泛函，即

* (a) 在 `H^1_0(U)` 上可加：`u, v ∈ H^1_0(U) ⟹ f (u+v) = f u + f v`；
* (b) 在 `H^1_0(U)` 上齐次：`u ∈ H^1_0(U) ⟹ f (c • u) = c * f u`；
* (c) 关于 `H^1_0` 半范数 `wkpENorm 2 1 Ω` 有界。

配对就是求值 `⟨f,u⟩ = f u`。

细节说明：

* `f` 取**总函数** `(EuclideanSpace ℝ (Fin n) → ℝ) → ℝ`，而线性性只在
  `H^1_0(U)` 上要求。这样不必为子类型 `{u // MemWkp0On 2 1 Ω u}` 构造
  `AddCommGroup`/`Module` 结构（其封闭性在 `MemWkp0On` 层已有，但没有
  bundled 空间）。这与「`f` 是 `H^1_0` 上的线性泛函」是同一件事。
* `H^{-1}` 范数 `hneg1ENorm` 取 `definition:ch05-H-1范数` 的原始形式：
  单位球 `{u ∈ H^1_0 : ‖u‖_{H^1_0} ≤ 1}` 上的上确界 `sup |⟨f,u⟩|`。
  值域取 `ℝ≥0∞`，以免为上确界的存在性加额外假设。
* `L²(U) ⊆ H^{-1}(U)` 的嵌入是 `ofL2 Ω f = fun v => ∫_Ω f v`
  （`memHneg1_of_memLp`）；此时配对 `⟨f,u⟩` 就是 `L²` 内积
  `(f,u)_{L²(U)} = ∫_U f u`（定理 `theorem:ch05-H-1刻画` (iii)，
  即 `(eq::jioj382u82ur888238jjjj)`）。
* （LaTeX 明确声明**不**把 `H^1_0` 与其对偶等同，而是
  `H^1_0(U) ⊂ L²(U) ⊂ H^{-1}(U)`；上述表示正好保留了这条链：
  三个空间都是同一底层函数类型上的谓词。）

### 2. 含时间的空间

* `L^p(0,T;X)` 直接用 Mathlib 的 Bochner 空间：
  `MemLpTime p T u := MemLp u p (volume.restrict (Set.Ioo 0 T))`，
  其中 `X` 是任意实 Banach 空间（`[NormedAddCommGroup X] [NormedSpace ℝ X]`）。
  区间按 Evans 取开区间 `(0,T)`。
* `C([0,T];X)` 用 `ContinuousOn u (Set.Icc 0 T)`（`MemCTime`），
  范数 `max_{0≤t≤T} ‖u(t)‖` 用 `iSup` 表示（`cTimeENorm`）。
* 时间弱导数 `HasWeakDerivTime T u v`：对一切实值检验函数
  `φ ∈ C_c^∞(0,T)`，有 `∫₀^T φ' u = -∫₀^T φ v`（Bochner 积分，取值于 `X`）。
* `W^{1,p}(0,T;X)`（`MemW1pTime`）：`u ∈ L^p` 且弱导数 `u' ∈ L^p`；
  范数 `w1pTimeNorm`（`1 ≤ p < ∞`）与 `w1pTimeESSupNorm`（`p = ∞`）
  分别是 `definition:ch05-W1p时间` 中的两个公式。
* `theorem:ch05-更多微积分` 中 `u'` 取值于 `H^{-1}(U)`：此时 `u'` 是
  泛函值函数，弱导数恒等式按族 `⟨u'(t), w⟩`（`w ∈ H^1_0(U)`）陈述，
  见 `HasWeakDerivTimeHneg1`。

### 3. 有界区域与 `∂U` 光滑

`theorem:ch05-更好空间映射` 在 Evans 中要求 `∂U` 光滑，其证明用扩张定理
把 `u` 扩张到更大的开集。本项目没有发展边界正则性/扩张定理，因此本文件原来那条
`betterSpaceMap` 只假设 `Ω` 开、有界（`IsOpen`、`Bornology.IsBounded`）。

**2026-12-01：该条已迁出本文件**（原陈述是 `MemL2HmTime` 非零迹版、带 `sorry`，
且非零迹时为假）。零迹版 `betterSpaceMap_zeroTrace` 现在
`TimeCalculus/BetterSpaceMapFinal.lean`，理由三条见该文件模块 docstring
（`C_c^∞` 稠密性、本库唯一三元组定理 `moreCalculus` 是零迹版、`hmzSub` 的 carrier
是 `MemWkp0On`）。**2026-12-03 更新：该零迹版已完整闭合** —— 解析内核
`betterSpaceMap_LMInput` 已由逐 `α` 套 `moreCalculus` 证明，两条 v-槽可测性
`hN`/`hVstar` 也已由 `MemL2HmZeroTimeMeas` 推出（`BetterSpaceMapVStarMeas.lean`）。
`betterSpaceMap_zeroTrace` 只剩 `MemL2HmZeroTimeMeas`（Evans 的 Bochner 空间定义本就
要求取值强可测，这是编码修正）。全工程 `sorry = 0`；非零迹版尚未形式化（缺 `∂Ω` 的
迹空间/`H^m` 尺度三元组，见 `BetterSpaceMapFinal` 模块 docstring 第一节）。

### 4. 其他弱化

* `C([0,T];L²(U))`、`C([0,T];H^m(U))` 用「`L²`/`H^m` 半范数下的连续代表元」
  陈述（`MemCTimeL2`、`MemCTimeHm`），不做 `L²` 的商空间构造。
* `H^{-1}` 范数与所有时间范数都取 `ℝ≥0∞`（或 `ℝ`，如 `w1pTimeNorm`）值，
  没有构造 bundled 的赋范空间。
* `H^{-1}` 范数有两个版本，区别只在单位球所用的 `H^1_0` 范数：
  `hneg1ENorm` 用 `WkpNorm.lean` 的求和半范数 `wkpENorm`（服务 `MemL2Hneg1Time`
  与 `moreCalculus` 的估计），`hneg1HilbertENorm` 用 Evans 的内积范数
  `(Σ_{|α|≤1}‖D^αu‖²_{L²})^{\frac{1}{2}}`。两者是等价范数但不相等，所以
  `theorem:ch05-H-1刻画` (ii) 的范数公式只对 `hneg1HilbertENorm` 陈述。
* `H^{-1}` 表示的配对 `Hneg1Rep.pairing` 中的 `∂_i v` 取**弱导数**代表
  `weakDerivRep`（Evans 的 `v_{x_i}`），不用经典微分 `fderiv`（理由见该定义的
  docstring：`fderiv` 对一般的 `L²` 函数是 junk 值且在不可微点不可加）。
* `theorem:ch05-抽象微积分` 需要 `[CompleteSpace X]`（Evans 要求 `X` 是 Banach 空间；
  不完备时 Mathlib 的 Bochner 积分恒为 `0`，微积分基本定理不成立）。
* **`moreCalculus` 的剩余阻塞**（陈述层的可测性缺口已修好；谓词层 `H^{-1}` 已桥接到
  bundled `V*`）。Evans `theorem:ch05-更多微积分` (ii) 的分析内容
  （`t ↦ ‖u(t)‖²_{L²}` 绝对连续、a.e. 导数 `2⟨u'(t),u(t)⟩`、配对恒等式）已在抽象
  Hilbert 空间层面完整证明（`osp_hilbertMoreCalculus`，以及 `X = L²(Ω)` 的
  `osp_lpMoreCalculus`）。

  **陈述层（编码层）已修好**：`MemL2H1ZeroTime` 现在有三条可测性条件——
  `t ↦ [u t]` 的 `L²(Ω)` 值强可测性、`(t,x) ↦ u(t,x)` 的乘积强可测性、以及
  **每个一阶分量 `t ↦ [∂_i u t]` 的 `L²(Ω)` 值强可测性**（`∀ i : Fin n`）；
  `MemL2Hneg1Time` 补上取值层弱可测性 `∀ w, AEMeasurable (fun t => v t w)`
  （均标 `TODO(statement fixed)`）。交货：`h1ZeroLp`（`MemLp.toLp` 的总函数版本）、
  `osp_memLpTime_h1ZeroLp`（`t ↦ [u t] ∈ L²(0,T;L²(U))`）、
  `osp_memLpTime_h1ZeroLp_deriv`（每个 `i` 有
  `t ↦ [∂_i u t] ∈ L²(0,T;L²(U))`），以及**条件化归约**
  `osp_moreCalculus_core_of_lpDeriv`：只要 `u'` 有 `L²(0,T;L²(U))` 的代表元，
  (i)(ii) 即成立。

  **谓词层 `H^{-1}` → bundled `V*` 的编码桥已就位**（`H1ZeroTriple.lean` 第四节）：
  `h1zOfHneg1 : MemHneg1 Ω f → (H1ZeroSpace Ω →L[ℝ] ℝ)`（良定义性用已有的
  `MemHneg1.congr_img`，即「`f` 只依赖 `V` 中的类」，其证明用 `MemHneg1` 的可加性、
  齐次性与 `wkpENorm` 差为零）、`h1zOfHneg1_apply_h1zMk`（配对一致）、
  `h1zOfHneg1_norm_le`（范数界），以及 `V*` 值总函数 `h1zVStarRep` 与其
  `h1zVStarRep_apply_h1zMk` / `h1zVStarRep_norm_le` / `h1zVStarRep_ae_apply`。
  另加 `hneg1ENorm_ne_top`（谓词层 `H^{-1}` 范数有限，故 `MemL2Hneg1Time` 的
  `MemLp (fun t => (hneg1ENorm Ω (v t)).toReal)` 不是空条件）。

  **（2026-11-28 第四轮更新）剩余阻塞只剩「磨光」一层**。原先的两层中：

  1. **分析层**（已处理）：`H^{-1}(U) ⊄ L²(U)` 说明 `u'` 不能当成 `L²` 值函数，
     必须走 **Lions–Magenes（Gelfand 三元组）**。该定理的**分析地基已齐**：
     * `V` 值强可测性 / `u ∈ L²(0,T;V)`：`LpValuedMeasurable.lean` 的
       `h1z_memLpTime_h1zMkTime`（`SimpleFunc` 逼近 + 完备子模投影路线）；
     * `V*` 值导数是 `L²(0,T;V*)` 的元素：`h1zVStarRep_norm_le_hneg1ENorm`
       （`‖h1zVStarRep Ω v‖_{V*} ≤ (n+1)·(hneg1ENorm Ω v).toReal`，
       用 `osp_wkpENorm_const_mul` 的齐次性与两个 `H^{-1}` 范数的常数比较）、
       `h1z_memLpTime_vstarRep`；
     * `V*` 值弱导数的 **Bochner 形式**：`h1z_gelfand_hasWeakDerivTime`
       （`∫ φ' • ι(U) = -∫ φ • F`）与 `h1z_gelfand_memW1pTime`
       （`ι ∘ U ∈ W^{1,2}(0,T;V*)`，弱导数为 `t ↦ h1zVStarRep Ω (v t)`）；
     * `t ↦ h1zVStarRep Ω (v t)` 的强可测性：已写进 `MemL2Hneg1Time` 第 4 条
       （`TODO(statement fixed)`，用与 `h1zVStarRep` 定义相等的 `ospVStarRep` 表述）。
  2. **基础设施层**（仍未做，是剩余工作的全部内容）：**磨光本身**。
     `V` 值 Bochner 卷积 `u_ε = ρ_ε * U`（`U = h1zMkTime Ω (u t)`）、
     `L²(0,T;V)` 的平移连续性、`u_ε' = riesz(ρ_ε * F)` 的识别、
     `h1z_cauchy_estimate_uniform` + Hölder 得 `C([0,T];L²)` 中的 Cauchy 性、
     取极限并把 `2⟨u_ε', u_ε⟩` 的极限与 `2 v t (u t)` 比较，以及 (iii) 的
     极大值估计。这些需要本工程尚未建立的 `V` 值 Bochner 积分/卷积基础设施。
     详见 `moreCalculus` 的 docstring。

## 记号

* `Ω`（也写作 `U`）是 `EuclideanSpace ℝ (Fin n)` 中的集合，`T : ℝ` 是时间上界；
* `wkpENorm 2 k Ω u h` 是 `W^{k,2}(Ω)` 半范数（`WkpNorm.lean`）；
* `l2ENorm Ω w = ‖w‖_{L²(Ω)}`，定义为 `eLpNorm w 2 (volume.restrict Ω)`。
-/

open MeasureTheory
open scoped Topology ENNReal Interval

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-! ## 一、空间 `H^{-1}(U)` -/

/-! ### `H^1_0(U)` 的载体与范数 -/

/-- `H^1_0(U)` 作为函数集合（`definition:ch05-H-1` 中对偶的底空间）。

`H^1_0(U)` 在本项目中是谓词 `MemWkp0On 2 1 Ω`；这里把它收集成集合，
以便陈述「`f` 是 `H^1_0(U)` 上的泛函」。 -/
def H1Zero (Ω : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {u | MemWkp0On 2 1 Ω u}

/-- `u ∈ H^1_0(U)` 的展开。 -/
theorem memH1Zero_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    u ∈ H1Zero Ω ↔ MemWkp0On 2 1 Ω u := Iff.rfl

/-- `H^1_0(U)` 的范数 `‖u‖_{H^1_0(U)} = (∫_U |u|² + Σ_i |∂_i u|²)^{\frac{1}{2}}` 的
半范数版本（即 `wkpENorm 2 1`）。

对不属 `H^1_0(U)` 的函数取 `0`（由下面的 `h1ZeroENorm_eq`：定义是
「所有成员性证明对应的 `wkpENorm` 的上确界」，非成员时集合为空）。 -/
noncomputable def h1ZeroENorm (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ (hu : MemWkp0On 2 1 Ω u), r = wkpENorm 2 1 Ω u hu.toMemWkpOn}

/-- 属 `H^1_0(U)` 时，`h1ZeroENorm` 就是 `W^{1,2}` 半范数。 -/
theorem h1ZeroENorm_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 1 Ω u) :
    h1ZeroENorm Ω u = wkpENorm 2 1 Ω u hu.toMemWkpOn := by
  apply le_antisymm
  · apply sSup_le
    rintro r ⟨hu', rfl⟩
    exact le_of_eq (wkpENorm_congr _ _)
  · exact le_sSup ⟨hu, rfl⟩

/-- **`listsUpTo 1` 的基数**：`|α| ≤ 1` 的多重指标恰有 `n + 1` 个（`[]` 与 `[i]`）。 -/
theorem osp_card_listsUpTo_one : (listsUpTo (n := n) 1).card = n + 1 := by
  rw [listsUpTo, Finset.card_biUnion]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, card_listsLen (n := n) 0,
      card_listsLen (n := n) 1, pow_zero, pow_one]
    omega
  · intro m _ m' _ hne
    change Disjoint (listsLen (n := n) m) (listsLen (n := n) m')
    rw [Finset.disjoint_left]
    intro l hl hl'
    rw [mem_listsLen] at hl hl'
    exact hne (by omega)

/-! ### 对偶空间的定义与范数 -/

/-- **`H^{-1}(U)`**（`definition:ch05-H-1`）：`H^1_0(U)` 的对偶空间。

`MemHneg1 Ω f` 表示 `f` 是 `H^1_0(U)` 上的连续线性泛函：在 `H^1_0(U)` 上可加、
齐次，且关于 `H^1_0(U)` 半范数有界。配对为求值 `⟨f,u⟩ = f u`。

（选择这个「总函数 + 条件线性」表示而不是 `WeakDual`，原因见模块 docstring。） -/
def MemHneg1 (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : Prop :=
  (∀ u v : EuclideanSpace ℝ (Fin n) → ℝ,
      MemWkp0On 2 1 Ω u → MemWkp0On 2 1 Ω v → f (u + v) = f u + f v) ∧
    (∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ),
      MemWkp0On 2 1 Ω u → f (c • u) = c * f u) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemWkp0On 2 1 Ω u),
      |f u| ≤ C * (wkpENorm 2 1 Ω u hu.toMemWkpOn).toReal

/-- **`H^{-1}` 范数**（`definition:ch05-H-1范数`）：

`‖f‖_{H^{-1}(U)} = sup { |⟨f,u⟩| : u ∈ H^1_0(U), ‖u‖_{H^1_0(U)} ≤ 1 }`。

单位球用求和半范数 `wkpENorm 2 1`（与 `MemHneg1` 有界性条件中的半范数一致）。
值域为 `ℝ≥0∞`：上确界总是有定义。

注：Evans 的 `‖u‖_{H^1_0}` 是内积范数 `(∫_U |u|² + Σ_i|∂_iu|²)^{\frac{1}{2}}`；由于两者
只是等价而非相等，对应的对偶范数也不同。内积范数版本见 `hneg1HilbertENorm`
（定理 (ii) 的范数公式必须用它陈述，见 `hneg1HilbertENorm_eq_iInf_representation`）。 -/
noncomputable def hneg1ENorm (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ |
    ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemWkp0On 2 1 Ω u),
      (wkpENorm 2 1 Ω u hu.toMemWkpOn).toReal ≤ 1 ∧ r = ENNReal.ofReal |f u|}

/-- 零泛函的 `H^{-1}` 范数为零。 -/
theorem hneg1ENorm_zero (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    hneg1ENorm Ω (fun _ => 0) = 0 := by
  apply le_antisymm
  · apply sSup_le
    rintro r ⟨u, hu, -, rfl⟩
    simp
  · exact zero_le

/-- **`MemHneg1` 元素的 `H^{-1}` 范数有限**。

有界性条件给出常数 `C ≥ 0` 使 `|f u| ≤ C·‖u‖_{W^{1,2}}`；单位球上 `‖u‖ ≤ 1`，
故定义集被 `ofReal C` 控制，`hneg1ENorm Ω f ≤ ofReal C ≠ ⊤`。

这条使 `MemL2Hneg1Time` 的第二个条件 `MemLp (fun t => (hneg1ENorm Ω (v t)).toReal)`
不是空条件：由第一个条件（a.e. `MemHneg1 Ω (v t)`）与 `ENNReal.toReal_ne_top`
即得 `t ↦ (hneg1ENorm Ω (v t)).toReal` 是**有限**实值函数，其 `L²` 可积性有内容。 -/
theorem hneg1ENorm_ne_top {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f) :
    hneg1ENorm Ω f ≠ ⊤ := by
  obtain ⟨C, hC, hb⟩ := hf.2.2
  have hle : hneg1ENorm Ω f ≤ ENNReal.ofReal C := by
    apply sSup_le
    rintro r ⟨u, hu, h1, rfl⟩
    have h2 : |f u| ≤ C := by
      calc |f u| ≤ C * (wkpENorm 2 1 Ω u hu.toMemWkpOn).toReal := hb u hu
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left h1 hC
        _ = C := mul_one C
    exact ENNReal.ofReal_le_ofReal h2
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- 零泛函属于 `H^{-1}(U)`。 -/
theorem memHneg1_zero (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    MemHneg1 Ω (fun _ => 0) := by
  refine ⟨fun u v _ _ => by simp, fun c u _ => by simp, 0, le_refl 0, ?_⟩
  intro u hu
  simp

/-- `H^{-1}(U)` 对加法封闭（对偶空间是向量空间）。 -/
theorem MemHneg1.add {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f g : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hf : MemHneg1 Ω f) (hg : MemHneg1 Ω g) : MemHneg1 Ω (fun u => f u + g u) := by
  obtain ⟨hf1, hf2, Cf, hCf, hbf⟩ := hf
  obtain ⟨hg1, hg2, Cg, hCg, hbg⟩ := hg
  refine ⟨?_, ?_, Cf + Cg, add_nonneg hCf hCg, ?_⟩
  · intro u v hu hv
    show f (u + v) + g (u + v) = (f u + g u) + (f v + g v)
    rw [hf1 u v hu hv, hg1 u v hu hv]
    ring
  · intro c u hu
    show f (c • u) + g (c • u) = c * (f u + g u)
    rw [hf2 c u hu, hg2 c u hu]
    ring
  · intro u hu
    set N : ℝ := (wkpENorm 2 1 Ω u hu.toMemWkpOn).toReal with hN
    calc |(f u + g u)| ≤ |f u| + |g u| := abs_add_le _ _
      _ ≤ Cf * N + Cg * N := add_le_add (hbf u hu) (hbg u hu)
      _ = (Cf + Cg) * N := by ring

/-- `H^{-1}(U)` 对取负封闭。 -/
theorem MemHneg1.neg {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f) :
    MemHneg1 Ω (fun u => -f u) := by
  obtain ⟨hf1, hf2, C, hC, hb⟩ := hf
  refine ⟨?_, ?_, C, hC, ?_⟩
  · intro u v hu hv
    show -(f (u + v)) = -f u + -f v
    rw [hf1 u v hu hv]
    ring
  · intro c u hu
    show -(f (c • u)) = c * -f u
    rw [hf2 c u hu]
    ring
  · intro u hu
    simpa only [abs_neg] using hb u hu

/-- `H^{-1}(U)` 对数乘封闭（`H^{-1}` 是向量空间）。 -/
theorem MemHneg1.smul {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f) (a : ℝ) :
    MemHneg1 Ω (fun u => a * f u) := by
  obtain ⟨hf1, hf2, C, hC, hb⟩ := hf
  refine ⟨?_, ?_, |a| * C, mul_nonneg (abs_nonneg a) hC, ?_⟩
  · intro u v hu hv
    show a * f (u + v) = a * f u + a * f v
    rw [hf1 u v hu hv]
    ring
  · intro c u hu
    show a * f (c • u) = c * (a * f u)
    rw [hf2 c u hu]
    ring
  · intro u hu
    set N : ℝ := (wkpENorm 2 1 Ω u hu.toMemWkpOn).toReal with hN
    calc |a * f u| = |a| * |f u| := abs_mul a (f u)
      _ ≤ |a| * (C * N) := mul_le_mul_of_nonneg_left (hb u hu) (abs_nonneg a)
      _ = (|a| * C) * N := by ring

/-- `H^{-1}(U)` 对减法封闭。 -/
theorem MemHneg1.sub {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f g : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hf : MemHneg1 Ω f) (hg : MemHneg1 Ω g) : MemHneg1 Ω (fun u => f u - g u) := by
  have h := hf.add hg.neg
  simpa only [Pi.sub_apply, Pi.neg_apply, sub_eq_add_neg] using h

/-! ### 刻画：`f = f₀ - Σ_i ∂_i f_i` -/

/-- 一个表示 `(f₀,f₁,…,fₙ)`：`theorem:ch05-H-1刻画` 中的 `n+1` 个 `L²` 函数。 -/
structure Hneg1Rep (n : ℕ) where
  /-- `f₀ ∈ L²(U)` -/
  f0 : EuclideanSpace ℝ (Fin n) → ℝ
  /-- `f₁,…,fₙ ∈ L²(U)` -/
  fi : Fin n → EuclideanSpace ℝ (Fin n) → ℝ

/-- `v` 沿第 `i` 方向的**弱导数代表**：若 `v` 有该方向的弱导数则任取其一，
否则取 `0`。

`H^{-1}` 表示中的配对必须用**弱导数**（Evans §5.9.1 的 `v_{x_i}`），而不能用经典微分
`fderiv ℝ v`：对一般的 `L²` 函数 `v`（`MemWkpOn` 只要求弱可微）`fderiv ℝ v` 是
处处取值任意的 junk 值，只有在「`W^{1,2}` 函数 a.e. 可微且经典微分 a.e. 等于弱导数」
这一本项目尚未建立的定理下才与弱导数一致；而配对必须是 `H^1_0` 上良定义、
可加、齐次的（见 `weakDerivRep_add`、`weakDerivRep_const_mul`）。
对 `v ∈ W^{1,2}` 弱导数 a.e. 唯一（`HasWeakDeriv.ae_eq`），故任取不影响积分。 -/
noncomputable def weakDerivRep {n : ℕ} (v : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) → ℝ := by
  classical
  exact if h : ∃ g, HasWeakDeriv v g i then Classical.choose h else 0

/-- 若弱导数存在，则 `weakDerivRep` 就是一个弱导数。 -/
theorem hasWeakDeriv_weakDerivRep {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : ∃ g, HasWeakDeriv v g i) : HasWeakDeriv v (weakDerivRep v i) i := by
  classical
  simp only [weakDerivRep]
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- 任意弱导数都 a.e. 等于 `weakDerivRep`。 -/
theorem weakDerivRep_ae_eq {n : ℕ} {v g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv v g i) : weakDerivRep v i =ᵐ[volume] g :=
  (hasWeakDeriv_weakDerivRep ⟨g, h⟩).ae_eq h

/-- `weakDerivRep` 属于 `L²(Ω)`（当 `v ∈ W^{1,2}(Ω)` 时）。 -/
theorem memLp_weakDerivRep {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (h : ∃ g, HasWeakDeriv v g i ∧ MemLp g 2 (volume.restrict Ω)) :
    MemLp (weakDerivRep v i) 2 (volume.restrict Ω) := by
  obtain ⟨g, hg, hgLp⟩ := h
  exact MemLp.ae_eq (ae_restrict_of_ae (weakDerivRep_ae_eq hg).symm) hgLp

/-- `weakDerivRep` 对加法 a.e. 可加。 -/
theorem weakDerivRep_add {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hu : ∃ g, HasWeakDeriv u g i) (hv : ∃ g, HasWeakDeriv v g i) :
    weakDerivRep (u + v) i =ᵐ[volume] weakDerivRep u i + weakDerivRep v i := by
  have hsum : HasWeakDeriv (u + v) (weakDerivRep u i + weakDerivRep v i) i :=
    (hasWeakDeriv_weakDerivRep hu).add (hasWeakDeriv_weakDerivRep hv)
  exact (hasWeakDeriv_weakDerivRep ⟨_, hsum⟩).ae_eq hsum

/-- `weakDerivRep` 对数乘 a.e. 齐次。 -/
theorem weakDerivRep_const_mul {n : ℕ} (c : ℝ) {v : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hv : ∃ g, HasWeakDeriv v g i) :
    weakDerivRep (c • v) i =ᵐ[volume] c • weakDerivRep v i := by
  have hc : HasWeakDeriv (c • v) (c • weakDerivRep v i) i :=
    (hasWeakDeriv_weakDerivRep hv).const_mul c
  exact (hasWeakDeriv_weakDerivRep ⟨_, hc⟩).ae_eq hc

/-- `W^{1,2}(Ω)` 成员的一阶弱导数存在且属于 `L²(Ω)`。 -/
theorem exists_hasWeakDeriv_of_memWkpOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn 2 1 Ω v) (i : Fin n) :
    ∃ g, HasWeakDeriv v g i ∧ MemLp g 2 (volume.restrict Ω) :=
  (memWkpOn_one_iff.mp h).2 i

/-- 表示 `(f₀,f₁,…,fₙ)` 给出的配对 `∫_U f₀ v + Σ_i ∫_U f_i ∂_i v`
（`theorem:ch05-H-1刻画` 的 `(eq::jiwjio3398939erJFIOEJIE)`）。

`∂_i v` 取的是**弱导数**（`weakDerivRep`），与 Evans 一致；不能换成经典微分
`fderiv`，理由见 `weakDerivRep` 的说明。 -/
noncomputable def Hneg1Rep.pairing {n : ℕ} (F : Hneg1Rep n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (∫ x in Ω, F.f0 x * v x) +
    ∑ i : Fin n, (∫ x in Ω, F.fi i x * weakDerivRep v i x)

/-- 表示的「大小」`(∫_U Σ_{i=0}^n |f_i|²)^{\frac{1}{2}}`
（`theorem:ch05-H-1刻画` (ii) 中取inf 的量）。 -/
noncomputable def Hneg1Rep.eNorm {n : ℕ} (F : Hneg1Rep n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (∫ x in Ω, ((F.f0 x) ^ 2 + ∑ i : Fin n, (F.fi i x) ^ 2)))

/-- `F` 是 `f` 的一个表示：`f₀,f_i ∈ L²(U)`，且
`⟨f,v⟩ = ∫_U f₀ v + Σ_i ∫_U f_i ∂_i v` 对一切 `v ∈ H^1_0(U)` 成立。 -/
def IsHneg1Representation {n : ℕ} (F : Hneg1Rep n)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : Prop :=
  MemLp F.f0 2 (volume.restrict Ω) ∧
    (∀ i : Fin n, MemLp (F.fi i) 2 (volume.restrict Ω)) ∧
    ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, MemWkp0On 2 1 Ω v → f v = F.pairing Ω v

/-- `H^1_0(U)` 的**内积范数**的 `ℝ≥0∞` 版本：`(Σ_{|α|≤1} ‖D^α u‖²_{L²})^{\frac{1}{2}}`
（即 `(∫_U |u|² + Σ_i |∂_i u|²)^{\frac{1}{2}}`）；非成员取 `0`。

这是 Evans `definition:ch05-H-1范数` 中单位球所用的范数。它与 `wkpENorm`（求和形式
`Σ_{|α|≤1}‖D^αu‖`）等价但**不相等**，两者诱导的对偶范数也不同——这正是
`hneg1HilbertENorm_eq_iInf_representation` 必须用本范数陈述的原因。

**写法说明（等价改写）**：`|α| ≤ 1` 的多重指标只有 `[]` 与 `[i]`（`i : Fin n`）两种，
其中 `D^{[]}u = u`、`D^{[i]}u = ∂_i u`（弱导数，取代表 `weakDerivRep`）。因此
`Σ_{|α|≤1}‖D^αu‖²_{L²}` 与 `‖u‖²_{L²} + Σ_i ‖∂_iu‖²_{L²}` 相等；这里用后者的
`Fin n` 求和形式（与原先按 `listsUpTo` 求和的定义逐项对应，见 `h1HilbertENorm_eq`），
目的是让 `H^1_0` 的内积范数能与 ℓ² 乘积空间 `PiLp 2 (fun _ : Fin (n+1) => L²(Ω))`
的范数直接比较（定理 (ii) 的证明要在该 Hilbert 空间上做 Hahn–Banach + Riesz）。 -/
noncomputable def h1HilbertENorm (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ |
    ∃ (_ : MemWkp0On 2 1 Ω u),
      r = ((eLpNorm u 2 (volume.restrict Ω)) ^ (2 : ℕ) +
            ∑ i : Fin n,
              (eLpNorm (weakDerivRep u i) 2 (volume.restrict Ω)) ^ (2 : ℕ)) ^
          (1 / 2 : ℝ)}

/-- **`H^{-1}` 范数（内积范数版本）**：内积范数 `h1HilbertENorm` 的单位球上的上确界
`sup { |⟨f,u⟩| : u ∈ H^1_0(U), (Σ_{|α|≤1}‖D^αu‖²_{L²})^{\frac{1}{2}} ≤ 1 }`。

与 `hneg1ENorm` 的区别只在单位球所用的范数：`hneg1ENorm` 用求和半范数 `wkpENorm`
（服务于 `MemL2Hneg1Time`、`moreCalculus` 的估计），本定义用 Evans 的内积范数，
故定理 (ii) 的范数公式对本定义成立。 -/
noncomputable def hneg1HilbertENorm (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ |
    ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ),
      MemWkp0On 2 1 Ω u ∧ (h1HilbertENorm Ω u).toReal ≤ 1 ∧ r = ENNReal.ofReal |f u|}

/-! **旧定义有缺陷（`TODO(statement fixed)`）**。

旧版 `hneg1HilbertENorm` 的单位球条件漏掉了成员性 `u ∈ H^1_0(Ω)`：

`sSup {r | ∃ u, (h1HilbertENorm Ω u).toReal ≤ 1 ∧ r = ofReal |f u|}`

但 `h1HilbertENorm Ω u` 对**非成员** `u ∉ H^1_0(Ω)` 取空集的上确界，即 `0`，
于是每个非成员都落进单位球，`|f u|` 可以任意大。取 `f = ofL2 g`（`0 < ‖g‖_{L²} < ∞`）
与 `u = c • g`（`g ∉ H^1_0` 时 `c • g ∉ H^1_0`），则 `f u = c ∫ g² → ∞`，
故旧版范数为 `⊤`；而定理 (ii) 右端（表示的下确界）有限（取表示 `(g,0,…,0)`），
等式不成立。这说明旧定义不是对偶范数，只是取值的 junk。

现在把「`u ∈ H^1_0(Ω)`」补回单位球条件（与 `definition:ch05-H-1范数` 及本定义的
docstring 一致），这是唯一的改动；对成员 `u`，`h1HilbertENorm` 本来就是
`(Σ_{|α|≤1}‖D^αu‖²_{L²})^{\frac{1}{2}}`。 -/

/-! 定理 (ii)（范数公式）的证明放在本节末尾（`MemHneg1.exists_representation` 之后）：
它需要 `inner_toLp_eq_integral`、`memLp_of_memWkp0On` 等在下方建立的工具。 -/


/-! ### `L²(U) ⊆ H^{-1}(U)` -/

/-- `L²(U)` 到 `H^{-1}(U)` 的嵌入：`f ↦ (v ↦ ∫_U f v)`。 -/
noncomputable def ofL2 (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ :=
  fun v => ∫ x in Ω, f x * v x

/-- 嵌入后的配对就是 `L²` 内积（`(eq::jioj382u82ur888238jjjj)`）：

`⟨f,u⟩ = ∫_U f u = (f,u)_{L²(U)}`。 -/
theorem ofL2_apply (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f v : EuclideanSpace ℝ (Fin n) → ℝ) :
    ofL2 Ω f v = ∫ x in Ω, f x * v x := rfl

/-! ### 辅助估计：Hölder 不等式与 `L²` 半范数 -/

/-- `W^{k,p}(Ω)` 的成员属于 `Lᵖ(Ω)`（零阶弱导数就是函数本身）。 -/
theorem MemWkpOn.memLp {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k Ω u) :
    MemLp u p (volume.restrict Ω) := by
  obtain ⟨g, hg, hl⟩ := h [] (Nat.zero_le k)
  rwa [show g = u from hg] at hl

/-- `Lᵖ` 半范数不超过 `W^{k,p}` 半范数：`wkpENorm` 是各项 `eLpNorm` 之和，
而 `[]`-项（零阶弱导数）恰好就是 `‖u‖_{Lᵖ}`。 -/
theorem eLpNorm_le_wkpENorm {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k Ω u) :
    eLpNorm u p (volume.restrict Ω) ≤ wkpENorm p k Ω u h := by
  classical
  have hnil : eLpNorm u p (volume.restrict Ω) =
      eLpNorm (Classical.choose (h ([] : List (Fin n)) (mem_listsUpTo.mp
        (show ([] : List (Fin n)) ∈ listsUpTo (n := n) k from
          mem_listsUpTo.mpr (Nat.zero_le k))))) p (volume.restrict Ω) := by
    congr 1
    exact (Classical.choose_spec (h [] (Nat.zero_le k))).1.symm
  rw [wkpENorm, hnil]
  exact Finset.single_le_sum
    (f := fun is : ↥(listsUpTo (n := n) k) =>
      eLpNorm (Classical.choose (h is.1 (mem_listsUpTo.mp is.2))) p (volume.restrict Ω))
    (fun _ _ => bot_le) (Finset.mem_attach _ ⟨[], mem_listsUpTo.mpr (Nat.zero_le k)⟩)

/-- **Hölder 不等式**（`L²` 情形）：`‖∫ f g‖ ≤ ‖f‖_{L²} · ‖g‖_{L²}`。

由 `eLpNorm_smul_le_mul_eLpNorm`（`ℒ¹` 中乘积的 Hölder 不等式，指数取 `2,2,1`）
与 `‖∫ h‖ ≤ ∫ ‖h‖`、`∫ ‖h‖ = ‖h‖_{ℒ¹}` 得到。 -/
theorem norm_integral_mul_le_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x * g x ∂μ‖ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hmul : MemLp (fun x => f x * g x) 1 μ := hf.mul hg
  have h1 : ‖∫ x, f x * g x ∂μ‖ ≤ ∫ x, ‖f x * g x‖ ∂μ := norm_integral_le_integral_norm _
  have h2 : ∫ x, ‖f x * g x‖ ∂μ = (eLpNorm (f * g) 1 μ).toReal := by
    rw [MeasureTheory.toReal_eLpNorm,
      MeasureTheory.lpNorm_one_eq_integral_norm (f := f * g) (MemLp.aestronglyMeasurable hmul)]
    simp only [Pi.mul_apply]
  have h3 : eLpNorm (f * g) 1 μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
    have h := eLpNorm_smul_le_mul_eLpNorm (μ := μ) (φ := f) (f := g) (p := 2) (q := 2) (r := 1)
      (MemLp.aestronglyMeasurable hf) (MemLp.aestronglyMeasurable hg)
    simpa only [smul_eq_mul] using h
  have h4 : (eLpNorm (f * g) 1 μ).toReal ≤ (eLpNorm f 2 μ * eLpNorm g 2 μ).toReal :=
    ENNReal.toReal_mono
      (ENNReal.mul_ne_top (MemLp.eLpNorm_ne_top hf) (MemLp.eLpNorm_ne_top hg)) h3
  calc ‖∫ x, f x * g x ∂μ‖ ≤ (eLpNorm (f * g) 1 μ).toReal := by
        rw [← h2]
        exact h1
    _ ≤ (eLpNorm f 2 μ * eLpNorm g 2 μ).toReal := h4
    _ = (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := ENNReal.toReal_mul

noncomputable section

open Filter
open scoped RealInnerProductSpace


/-! ### 一、`MemWkp0On` 的线性结构 -/

/-- 零函数属于 `W^{1,2}_0(Ω)`。 -/
theorem MemWkp0On.zero (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    MemWkp0On 2 1 Ω (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have h0 : ∀ α : MultiIndex n, iterDeriv (0 : EuclideanSpace ℝ (Fin n) → ℝ) α = 0 := by
    intro α
    induction α with
    | nil => rfl
    | cons i is ih =>
        rw [iterDeriv_cons, ih]
        funext x
        simp
  refine ⟨memWkpOn_zero 2 1 Ω, fun _ => 0, fun _ => ?_, ?_⟩
  · exact ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport_zero]⟩
  · intro α hα
    exact ⟨iterDeriv (0 : EuclideanSpace ℝ (Fin n) → ℝ) α,
      hasWeakDerivMulti_iterDeriv contDiff_const α, by simp [h0 α]⟩

/-- `W^{1,2}_0(Ω)` 对数乘封闭。 -/
theorem MemWkp0On.const_mul {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) (h : MemWkp0On 2 1 Ω u) :
    MemWkp0On 2 1 Ω (c • u) := by
  obtain ⟨h1, uₘ, huₘ, huₘ'⟩ := h
  refine ⟨h1.const_mul c, fun m => c • uₘ m, fun m => ?_, ?_⟩
  · refine ⟨(huₘ m).contDiff.const_smul c, ?_, ?_⟩
    · exact (huₘ m).hasCompactSupport.smul_left (f := fun _ : EuclideanSpace ℝ (Fin n) => c)
    · exact (tsupport_smul_subset_right (fun _ : EuclideanSpace ℝ (Fin n) => c)
        (uₘ m)).trans (huₘ m).tsupport_subset
  · intro α hα
    obtain ⟨g, hg, ht⟩ := huₘ' α hα
    refine ⟨c • g, hg.const_mul c, ?_⟩
    have hd : ∀ m, iterDeriv (c • uₘ m) α = fun x => c * iterDeriv (uₘ m) α x :=
      fun m => iterDeriv_const_mul c (uₘ m) α (huₘ m).contDiff
    have hp : ∀ m, (fun x => iterDeriv (c • uₘ m) α x - (c • g) x) =
        fun x => c * (iterDeriv (uₘ m) α x - g x) := by
      intro m
      funext x
      rw [hd m]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hmul : Tendsto (fun m => ‖c‖ₑ * eLpNorm
        (fun x => iterDeriv (uₘ m) α x - g x) 2 (volume.restrict Ω)) atTop (nhds 0) := by
      have h := (ENNReal.continuous_const_mul (a := ‖c‖ₑ) (by simp)).tendsto (0 : ℝ≥0∞)
      have h2 := h.comp ht
      rw [mul_zero] at h2
      exact h2
    refine tendsto_order.2 ⟨fun a ha => absurd ha (not_lt_of_ge bot_le), fun a ha => ?_⟩
    filter_upwards [((tendsto_order.1 hmul).2 a ha)] with m hm
    rw [hp m]
    have hcs : eLpNorm (fun x => c * (iterDeriv (uₘ m) α x - g x)) 2 (volume.restrict Ω)
        = ‖c‖ₑ * eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) 2 (volume.restrict Ω) :=
      eLpNorm_const_smul c (fun x => iterDeriv (uₘ m) α x - g x) 2 (volume.restrict Ω)
    rw [hcs]
    exact hm

/-- `W^{1,2}_0(Ω)` 对取负封闭。 -/
theorem MemWkp0On.neg {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkp0On 2 1 Ω u) :
    MemWkp0On 2 1 Ω (-u) := by
  have hc := MemWkp0On.const_mul (-1 : ℝ) h
  rwa [neg_one_smul] at hc

/-- `W^{1,2}_0(Ω)` 对加法封闭。 -/
theorem MemWkp0On.add' {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 1 Ω u)
    (hv : MemWkp0On 2 1 Ω v) : MemWkp0On 2 1 Ω (u + v) :=
  MemWkp0On.add (p := 2) (k := 1) (by norm_num) hu hv

/-- `W^{1,2}_0(Ω)` 对减法封闭。 -/
theorem MemWkp0On.sub {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 1 Ω u)
    (hv : MemWkp0On 2 1 Ω v) : MemWkp0On 2 1 Ω (u - v) := by
  have := MemWkp0On.add' hu (MemWkp0On.neg hv)
  simpa only [Pi.sub_apply, sub_eq_add_neg] using this

/-- `H^1_0(Ω)` 作为函数空间的子模。 -/
def H1Submodule (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ) where
  carrier := H1Zero Ω
  add_mem' := by
    intro u v hu hv
    exact MemWkp0On.add' hu hv
  zero_mem' := MemWkp0On.zero Ω
  smul_mem' := by
    intro c u hu
    exact MemWkp0On.const_mul c hu

/-! ### 二、`L²` 环境空间与嵌入映射 -/

/-- `L²(Ω)`。 -/
abbrev L2 (Ω : Set (EuclideanSpace ℝ (Fin n))) := Lp ℝ 2 (volume.restrict Ω)

/-- 环境空间 `L²(Ω) × (L²(Ω))^n`，赋以上积范数。 -/
abbrev H1Amb (Ω : Set (EuclideanSpace ℝ (Fin n))) := L2 Ω × (Fin n → L2 Ω)

/-- 同一函数的不同 `MemLp` 证明给出相同的 `Lp` 元素。 -/
theorem memLp_toLp_irrel {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h1 h2 : MemLp u 2 (volume.restrict Ω)) :
    h1.toLp u = h2.toLp u :=
  (MemLp.toLp_eq_toLp_iff h1 h2).mpr ae_eq_rfl

/-- `MemWkp0On` 蕴含 `MemLp`。 -/
theorem memLp_of_memWkp0On {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 1 Ω u) :
    MemLp u 2 (volume.restrict Ω) :=
  MemWkpOn.memLp (MemWkp0On.toMemWkpOn hu)

/-- `MemWkp0On` 蕴含一阶弱导数存在。 -/
theorem exists_hasWeakDeriv_of_memWkp0On {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 1 Ω u) (i : Fin n) :
    ∃ g, HasWeakDeriv u g i := by
  obtain ⟨g, hg, -⟩ := exists_hasWeakDeriv_of_memWkpOn (MemWkp0On.toMemWkpOn hu) i
  exact ⟨g, hg⟩

/-- `weakDerivRep` 的 `MemLp` 版本（`W^{1,2}_0` 成员）。 -/
theorem memLp_weakDerivRep_of_memWkp0On {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 1 Ω u) (i : Fin n) :
    MemLp (weakDerivRep u i) 2 (volume.restrict Ω) :=
  memLp_weakDerivRep (exists_hasWeakDeriv_of_memWkpOn (MemWkp0On.toMemWkpOn hu) i)

/-- `H^1_0(Ω)` 到环境空间的映射 `u ↦ (⟦u⟧, ⟦∂_1 u⟧, …, ⟦∂_n u⟧)`。 -/
def imgFun (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemWkp0On 2 1 Ω u) : H1Amb Ω :=
  ((memLp_of_memWkp0On hu).toLp u,
    fun i => (memLp_weakDerivRep_of_memWkp0On hu i).toLp (weakDerivRep u i))

/-- `imgFun` 与成员性证明无关。 -/
theorem imgFun_irrel {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h1 h2 : MemWkp0On 2 1 Ω u) :
    imgFun Ω u h1 = imgFun Ω u h2 := by
  simp only [imgFun]

/-- `imgFun` 保持加法。 -/
theorem imgFun_add {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 1 Ω u)
    (hv : MemWkp0On 2 1 Ω v) :
    imgFun Ω (u + v) (MemWkp0On.add' hu hv) = imgFun Ω u hu + imgFun Ω v hv := by
  simp only [imgFun]
  have hmain : (memLp_of_memWkp0On (MemWkp0On.add' hu hv)).toLp (u + v) =
      (memLp_of_memWkp0On hu).toLp u + (memLp_of_memWkp0On hv).toLp v := by
    rw [← MemLp.toLp_add (memLp_of_memWkp0On hu) (memLp_of_memWkp0On hv)]
  have hder : ∀ i : Fin n,
      (memLp_weakDerivRep_of_memWkp0On (MemWkp0On.add' hu hv) i).toLp (weakDerivRep (u + v) i)
      = (memLp_weakDerivRep_of_memWkp0On hu i).toLp (weakDerivRep u i)
        + (memLp_weakDerivRep_of_memWkp0On hv i).toLp (weakDerivRep v i) := by
    intro i
    have hae : weakDerivRep (u + v) i =ᵐ[volume]
        weakDerivRep u i + weakDerivRep v i :=
      weakDerivRep_add (exists_hasWeakDeriv_of_memWkp0On hu i)
        (exists_hasWeakDeriv_of_memWkp0On hv i)
    set h1 := memLp_weakDerivRep_of_memWkp0On (MemWkp0On.add' hu hv) i
    set h2 := memLp_weakDerivRep_of_memWkp0On hu i
    set h3 := memLp_weakDerivRep_of_memWkp0On hv i
    calc h1.toLp (weakDerivRep (u + v) i)
        = (h2.add h3).toLp (weakDerivRep u i + weakDerivRep v i) :=
          MemLp.toLp_congr h1 (h2.add h3) (ae_restrict_of_ae hae)
      _ = h2.toLp (weakDerivRep u i) + h3.toLp (weakDerivRep v i) := by
          rw [MemLp.toLp_add h2 h3]
  exact Prod.ext hmain (funext hder)

/-- `imgFun` 保持数乘。 -/
theorem imgFun_smul {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) (hu : MemWkp0On 2 1 Ω u) :
    imgFun Ω (c • u) (MemWkp0On.const_mul c hu) = c • imgFun Ω u hu := by
  simp only [imgFun]
  have hmain : (memLp_of_memWkp0On (MemWkp0On.const_mul c hu)).toLp (c • u)
      = c • (memLp_of_memWkp0On hu).toLp u := by
    rw [← MemLp.toLp_const_smul c (memLp_of_memWkp0On hu)]
  have hder : ∀ i : Fin n,
      (memLp_weakDerivRep_of_memWkp0On (MemWkp0On.const_mul c hu) i).toLp
        (weakDerivRep (c • u) i)
      = c • (memLp_weakDerivRep_of_memWkp0On hu i).toLp (weakDerivRep u i) := by
    intro i
    have hae : weakDerivRep (c • u) i =ᵐ[volume] c • weakDerivRep u i :=
      weakDerivRep_const_mul c (exists_hasWeakDeriv_of_memWkp0On hu i)
    set h1 := memLp_weakDerivRep_of_memWkp0On (MemWkp0On.const_mul c hu) i
    set h2 := memLp_weakDerivRep_of_memWkp0On hu i
    calc h1.toLp (weakDerivRep (c • u) i)
        = (h2.const_smul c).toLp (c • weakDerivRep u i) :=
          MemLp.toLp_congr h1 (h2.const_smul c) (ae_restrict_of_ae hae)
      _ = c • h2.toLp (weakDerivRep u i) := by
          rw [MemLp.toLp_const_smul c h2]
  exact Prod.ext hmain (funext hder)

/-- 零函数在环境空间中的像为零。 -/
theorem imgFun_zero (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    imgFun Ω (0 : EuclideanSpace ℝ (Fin n) → ℝ) (MemWkp0On.zero Ω) = 0 := by
  have hz : MemLp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict Ω) := by simp
  have hzrep : ∀ i : Fin n,
      weakDerivRep (0 : EuclideanSpace ℝ (Fin n) → ℝ) i =ᵐ[volume] 0 := by
    intro i
    simpa using weakDerivRep_ae_eq (hasWeakDeriv_zero i :
      HasWeakDeriv (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 i)
  simp only [imgFun]
  refine Prod.ext ?_ ?_
  · change (memLp_of_memWkp0On (MemWkp0On.zero Ω)).toLp (0 : EuclideanSpace ℝ (Fin n) → ℝ)
      = (0 : L2 Ω)
    rw [memLp_toLp_irrel (memLp_of_memWkp0On (MemWkp0On.zero Ω)) hz, MemLp.toLp_zero hz]
  · funext i
    change (memLp_weakDerivRep_of_memWkp0On (MemWkp0On.zero Ω) i).toLp
      (weakDerivRep (0 : EuclideanSpace ℝ (Fin n) → ℝ) i) = (0 : L2 Ω)
    rw [show (memLp_weakDerivRep_of_memWkp0On (MemWkp0On.zero Ω) i).toLp
          (weakDerivRep (0 : EuclideanSpace ℝ (Fin n) → ℝ) i)
        = hz.toLp 0 from
      MemLp.toLp_congr _ hz (ae_restrict_of_ae (hzrep i))]
    rw [MemLp.toLp_zero hz]

/-- 子模元素到环境空间的映射（定义在子模上以固定成员性证明）。 -/
def imgSub (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : H1Submodule Ω) : H1Amb Ω :=
  imgFun Ω p.1 p.2

/-- `imgSub` 保持加法。 -/
theorem imgSub_add (Ω : Set (EuclideanSpace ℝ (Fin n))) (p q : H1Submodule Ω) :
    imgSub Ω (p + q) = imgSub Ω p + imgSub Ω q := by
  have hpq : imgSub Ω (p + q)
      = imgFun Ω (p.1 + q.1) (MemWkp0On.add' (u := p.1) (v := q.1) p.2 q.2) := rfl
  rw [hpq, imgSub, imgSub]
  exact imgFun_add (u := p.1) (v := q.1) p.2 q.2

/-- `imgSub` 保持数乘。 -/
theorem imgSub_smul (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ) (p : H1Submodule Ω) :
    imgSub Ω (c • p) = c • imgSub Ω p := by
  have hpq : imgSub Ω (c • p) = imgFun Ω (c • p.1) (MemWkp0On.const_mul (u := p.1) c p.2) := rfl
  rw [hpq, imgSub]
  exact imgFun_smul (u := p.1) c p.2

/-- `imgSub` 把零映到零。 -/
theorem imgSub_zero (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    imgSub Ω 0 = 0 := by
  have hpq : imgSub Ω 0 = imgFun Ω (0 : EuclideanSpace ℝ (Fin n) → ℝ) (MemWkp0On.zero Ω) := rfl
  rw [hpq]
  exact imgFun_zero Ω

/-- `H^1_0(Ω)` 在环境空间中的像，作为子模。 -/
def ambientSubmodule (Ω : Set (EuclideanSpace ℝ (Fin n))) : Submodule ℝ (H1Amb Ω) where
  carrier := Set.range (imgSub Ω)
  add_mem' := by
    rintro x y ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p + q, imgSub_add Ω p q⟩
  zero_mem' := ⟨0, imgSub_zero Ω⟩
  smul_mem' := by
    rintro c x ⟨p, rfl⟩
    exact ⟨c • p, imgSub_smul Ω c p⟩

/-! ### 三、`wkpENorm` 与环境空间范数的比较 -/

/-- `eLpNorm` 在 a.e. 相等下不变（零函数版本）。 -/
theorem eLpNorm_eq_zero_of_ae_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (h : f =ᵐ[volume.restrict Ω] 0) :
    eLpNorm f 2 (volume.restrict Ω) = 0 := by
  rw [eLpNorm_congr_ae h, eLpNorm_zero]

/-- **关键比较**：`W^{1,2}_0` 半范数被环境空间范数控制。

`wkpENorm 2 1` 是 `|α| ≤ 1` 各项 `‖D^α u‖_{L²}` 之和（共 `card (listsUpTo 1)` 项），
而环境范数是各分量的最大值，故半范数 ≤ 项数 × 环境范数。 -/
theorem wkpENorm_toReal_le_card_mul_norm_img {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 1 Ω u) :
    (wkpENorm 2 1 Ω u (MemWkp0On.toMemWkpOn hu)).toReal ≤
      (((listsUpTo (n := n) 1).card : ℝ)) * ‖imgFun Ω u hu‖ := by
  classical
  have hfin : ∀ is ∈ (listsUpTo (n := n) 1).attach,
      eLpNorm (Classical.choose ((MemWkp0On.toMemWkpOn hu) is.1
        (mem_listsUpTo.mp is.2))) 2 (volume.restrict Ω) ≠ ⊤ := by
    rintro ⟨l, hl⟩ -
    exact (Classical.choose_spec ((MemWkp0On.toMemWkpOn hu) l
      (mem_listsUpTo.mp hl))).2.eLpNorm_lt_top.ne
  have hterm : ∀ is ∈ (listsUpTo (n := n) 1).attach,
      (eLpNorm (Classical.choose ((MemWkp0On.toMemWkpOn hu) is.1
        (mem_listsUpTo.mp is.2))) 2 (volume.restrict Ω)).toReal ≤ ‖imgFun Ω u hu‖ := by
    rintro ⟨l, hl⟩ -
    have hfst : ‖(imgFun Ω u hu).1‖ ≤ ‖imgFun Ω u hu‖ := by
      rw [show ‖imgFun Ω u hu‖ =
        max ‖(imgFun Ω u hu).1‖ ‖(imgFun Ω u hu).2‖ from rfl]
      exact le_max_left _ _
    have hsnd : ‖(imgFun Ω u hu).2‖ ≤ ‖imgFun Ω u hu‖ := by
      rw [show ‖imgFun Ω u hu‖ =
        max ‖(imgFun Ω u hu).1‖ ‖(imgFun Ω u hu).2‖ from rfl]
      exact le_max_right _ _
    rcases l with _ | ⟨i, l'⟩
    · -- `α = []`：弱导数代表就是 `u` 本身
      have hg : Classical.choose ((MemWkp0On.toMemWkpOn hu) [] (mem_listsUpTo.mp hl)) = u :=
        (Classical.choose_spec ((MemWkp0On.toMemWkpOn hu) [] (mem_listsUpTo.mp hl))).1
      rw [hg, ← Lp.norm_toLp u (memLp_of_memWkp0On hu)]
      calc ‖(memLp_of_memWkp0On hu).toLp u‖ = ‖(imgFun Ω u hu).1‖ := rfl
        _ ≤ ‖imgFun Ω u hu‖ := hfst
    · rcases l' with _ | ⟨j, l''⟩
      · -- `α = [i]`
        have hgd : HasWeakDeriv u (Classical.choose ((MemWkp0On.toMemWkpOn hu) [i]
            (mem_listsUpTo.mp hl))) i := by
          obtain ⟨h', hh', hg'⟩ :=
            (Classical.choose_spec ((MemWkp0On.toMemWkpOn hu) [i]
              (mem_listsUpTo.mp hl))).1
          rwa [show h' = u from hh'] at hg'
        have hae : Classical.choose ((MemWkp0On.toMemWkpOn hu) [i]
            (mem_listsUpTo.mp hl)) =ᵐ[volume] weakDerivRep u i :=
          (weakDerivRep_ae_eq hgd).symm
        rw [show eLpNorm (Classical.choose ((MemWkp0On.toMemWkpOn hu) [i]
              (mem_listsUpTo.mp hl))) 2 (volume.restrict Ω)
            = eLpNorm (weakDerivRep u i) 2 (volume.restrict Ω) from
          eLpNorm_congr_ae (ae_restrict_of_ae hae)]
        rw [← Lp.norm_toLp (weakDerivRep u i) (memLp_weakDerivRep_of_memWkp0On hu i)]
        calc ‖(memLp_weakDerivRep_of_memWkp0On hu i).toLp (weakDerivRep u i)‖
            = ‖(imgFun Ω u hu).2 i‖ := rfl
          _ ≤ ‖(imgFun Ω u hu).2‖ := by
              rw [Pi.norm_def]
              exact_mod_cast Finset.le_sup (f := fun b => ‖(imgFun Ω u hu).2 b‖₊)
                (Finset.mem_univ i)
          _ ≤ ‖imgFun Ω u hu‖ := hsnd
      · -- `α` 长度至少 2，不可能
        exfalso
        have hlen := mem_listsUpTo.mp hl
        simp only [List.length_cons] at hlen
        omega
  have hsum : (∑ is ∈ (listsUpTo (n := n) 1).attach,
      eLpNorm (Classical.choose ((MemWkp0On.toMemWkpOn hu) is.1
        (mem_listsUpTo.mp is.2))) 2 (volume.restrict Ω)).toReal
      = ∑ is ∈ (listsUpTo (n := n) 1).attach,
        (eLpNorm (Classical.choose ((MemWkp0On.toMemWkpOn hu) is.1
          (mem_listsUpTo.mp is.2))) 2 (volume.restrict Ω)).toReal :=
    ENNReal.toReal_sum hfin
  rw [wkpENorm, hsum]
  calc ∑ is ∈ (listsUpTo (n := n) 1).attach,
        (eLpNorm (Classical.choose ((MemWkp0On.toMemWkpOn hu) is.1
          (mem_listsUpTo.mp is.2))) 2 (volume.restrict Ω)).toReal
      ≤ ∑ _is ∈ (listsUpTo (n := n) 1).attach, ‖imgFun Ω u hu‖ :=
        Finset.sum_le_sum hterm
    _ = ((listsUpTo (n := n) 1).attach.card : ℝ) * ‖imgFun Ω u hu‖ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((listsUpTo (n := n) 1).card : ℝ) * ‖imgFun Ω u hu‖ := by
        rw [Finset.card_attach]

/-! ### 四、`f` 在 `H^1_0` 的 a.e. 类上下良定义 -/

/-- **`weakDerivRep (u - v)` 的 a.e. 表达式**：`D_i(u-v) = D_i u - D_i v`（a.e.）。 -/
theorem weakDerivRep_sub_ae {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 1 Ω u)
    (hv : MemWkp0On 2 1 Ω v) (i : Fin n) :
    weakDerivRep (u - v) i =ᵐ[volume] weakDerivRep u i - weakDerivRep v i := by
  have hsub : u - v = u + (-1 : ℝ) • v := by
    rw [neg_one_smul, sub_eq_add_neg]
  have h1 : weakDerivRep (u - v) i =ᵐ[volume]
      weakDerivRep (u + (-1 : ℝ) • v) i := by
    rw [hsub]
  have h2 : weakDerivRep (u + (-1 : ℝ) • v) i =ᵐ[volume]
      weakDerivRep u i + weakDerivRep ((-1 : ℝ) • v) i :=
    weakDerivRep_add (exists_hasWeakDeriv_of_memWkp0On hu i)
      (exists_hasWeakDeriv_of_memWkp0On (MemWkp0On.const_mul (-1) hv) i)
  have h3 : weakDerivRep ((-1 : ℝ) • v) i =ᵐ[volume] (-1 : ℝ) • weakDerivRep v i :=
    weakDerivRep_const_mul (-1) (exists_hasWeakDeriv_of_memWkp0On hv i)
  have h4 : weakDerivRep u i + (-1 : ℝ) • weakDerivRep v i =ᵐ[volume]
      weakDerivRep u i - weakDerivRep v i := by
    filter_upwards with x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact h1.trans (h2.trans ((EventuallyEq.add EventuallyEq.rfl h3).trans h4))

/-- `H^{-1}` 泛函在 `H^1_0` 的像上良定义：若两个函数的像相同，则泛函值相同。 -/
theorem MemHneg1.congr_img {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 1 Ω u)
    (hv : MemWkp0On 2 1 Ω v) (h : imgFun Ω u hu = imgFun Ω v hv) : f u = f v := by
  obtain ⟨hadd, hsmul, C, hC, hb⟩ := hf
  -- 第一分量相等：`u =ᵐ v`（在 `Ω` 上）
  have huv_ae : u =ᵐ[volume.restrict Ω] v := by
    have h1 : (memLp_of_memWkp0On hu).toLp u = (memLp_of_memWkp0On hv).toLp v :=
      congrArg Prod.fst h
    exact (MemLp.toLp_eq_toLp_iff (memLp_of_memWkp0On hu) (memLp_of_memWkp0On hv)).mp h1
  -- 各分量导数相等（在 `Ω` 上）
  have hder : ∀ i : Fin n,
      weakDerivRep u i =ᵐ[volume.restrict Ω] weakDerivRep v i := by
    intro i
    have h1 : (memLp_weakDerivRep_of_memWkp0On hu i).toLp (weakDerivRep u i)
        = (memLp_weakDerivRep_of_memWkp0On hv i).toLp (weakDerivRep v i) :=
      congrFun (congrArg Prod.snd h) i
    exact (MemLp.toLp_eq_toLp_iff (memLp_weakDerivRep_of_memWkp0On hu i)
      (memLp_weakDerivRep_of_memWkp0On hv i)).mp h1
  have huv : MemWkp0On 2 1 Ω (u - v) := MemWkp0On.sub hu hv
  -- `D_i(u-v)` 在 `Ω` 上 a.e. 为 `0`
  have hrep : ∀ i : Fin n, weakDerivRep (u - v) i =ᵐ[volume.restrict Ω] 0 := by
    intro i
    have hglob := weakDerivRep_sub_ae hu hv i
    have hrestrict : weakDerivRep u i - weakDerivRep v i =ᵐ[volume.restrict Ω] 0 := by
      filter_upwards [hder i] with x hx
      simp only [Pi.sub_apply, Pi.zero_apply]
      rw [hx]
      ring
    filter_upwards [ae_restrict_of_ae hglob, hrestrict] with x h1 h2
    rw [h1, h2]
  have huv_zero : u - v =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [huv_ae] with x hx
    simp only [Pi.sub_apply, Pi.zero_apply]
    rw [hx]
    ring
  have hnorm : wkpENorm 2 1 Ω (u - v) (MemWkp0On.toMemWkpOn huv) = 0 := by
    rw [wkpENorm]
    apply Finset.sum_eq_zero
    rintro ⟨l, hl⟩ -
    rcases l with _ | ⟨i, l'⟩
    · have hg : Classical.choose ((MemWkp0On.toMemWkpOn huv) [] (mem_listsUpTo.mp hl))
          = (u - v) :=
        (Classical.choose_spec ((MemWkp0On.toMemWkpOn huv) [] (mem_listsUpTo.mp hl))).1
      rw [hg]
      exact eLpNorm_eq_zero_of_ae_eq_zero huv_zero
    · rcases l' with _ | ⟨j, l''⟩
      · have hgd : HasWeakDeriv (u - v) (Classical.choose ((MemWkp0On.toMemWkpOn huv) [i]
            (mem_listsUpTo.mp hl))) i := by
          obtain ⟨h', hh', hg'⟩ :=
            (Classical.choose_spec ((MemWkp0On.toMemWkpOn huv) [i]
              (mem_listsUpTo.mp hl))).1
          rwa [show h' = u - v from hh'] at hg'
        have hae : Classical.choose ((MemWkp0On.toMemWkpOn huv) [i]
            (mem_listsUpTo.mp hl)) =ᵐ[volume.restrict Ω] 0 := by
          filter_upwards [ae_restrict_of_ae (weakDerivRep_ae_eq hgd), hrep i] with x h1 h2
          rw [← h1, h2]
        exact eLpNorm_eq_zero_of_ae_eq_zero hae
      · exfalso
        have hlen := mem_listsUpTo.mp hl
        simp only [List.length_cons] at hlen
        omega
  have hfuv : f (u - v) = 0 := by
    have hbnd := hb (u - v) huv
    rw [hnorm] at hbnd
    simp only [ENNReal.toReal_zero, mul_zero] at hbnd
    exact abs_eq_zero.mp (le_antisymm hbnd (abs_nonneg _))
  have hlin : f (u - v) = f u - f v := by
    have hsub : u - v = u + (-1 : ℝ) • v := by rw [neg_one_smul, sub_eq_add_neg]
    rw [hsub, hadd u ((-1 : ℝ) • v) hu (MemWkp0On.const_mul (-1) hv),
      hsmul (-1) v hv]
    ring
  linarith

/-! ### 五、像上的线性泛函 -/

/-- `H^{-1}` 泛函在像上的取值与代表元的选取无关。 -/
theorem repFunctional_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f)
    (p : H1Submodule Ω) (x : ambientSubmodule Ω) (hx : imgSub Ω p = x.1) :
    f (Classical.choose x.2).1 = f p.1 := by
  apply MemHneg1.congr_img hf (Classical.choose x.2).2 p.2
  have h1 : imgSub Ω (Classical.choose x.2) = imgSub Ω p := by
    rw [Classical.choose_spec x.2, hx]
  exact h1

/-- `f` 在 `H^1_0` 的像上诱导的线性泛函。 -/
noncomputable def repFunctional (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) (hf : MemHneg1 Ω f) :
    ambientSubmodule Ω →ₗ[ℝ] ℝ where
  toFun x := f (Classical.choose x.2).1
  map_add' x y := by
    obtain ⟨p, hp⟩ := x.2
    obtain ⟨q, hq⟩ := y.2
    have hx : f (Classical.choose x.2).1 = f p.1 := repFunctional_eq hf p x hp
    have hy : f (Classical.choose y.2).1 = f q.1 := repFunctional_eq hf q y hq
    have hxy : f (Classical.choose (x + y).2).1 = f (p + q).1 := by
      apply repFunctional_eq hf (p + q) (x + y)
      rw [imgSub_add, hp, hq, Submodule.coe_add]
    rw [hxy, hx, hy]
    obtain ⟨hadd, -, -⟩ := hf
    exact hadd p.1 q.1 p.2 q.2
  map_smul' c x := by
    obtain ⟨p, hp⟩ := x.2
    have hx : f (Classical.choose x.2).1 = f p.1 := repFunctional_eq hf p x hp
    have hcx : f (Classical.choose (c • x).2).1 = f (c • p).1 := by
      apply repFunctional_eq hf (c • p) (c • x)
      rw [imgSub_smul, hp, Submodule.coe_smul]
    rw [hcx, hx]
    obtain ⟨-, hsmul, -⟩ := hf
    exact hsmul c p.1 p.2

/-- `MemHneg1` 有界性常数。 -/
noncomputable def hneg1Const (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) (hf : MemHneg1 Ω f) : ℝ :=
  Classical.choose hf.2.2

theorem hneg1Const_nonneg {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f) :
    0 ≤ hneg1Const Ω f hf :=
  (Classical.choose_spec hf.2.2).1

theorem hneg1Const_spec {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemWkp0On 2 1 Ω u) :
    |f u| ≤ hneg1Const Ω f hf * (wkpENorm 2 1 Ω u (MemWkp0On.toMemWkpOn hu)).toReal :=
  (Classical.choose_spec hf.2.2).2 u hu

/-- `repFunctional` 的范数估计。 -/
theorem repFunctional_bound {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f)
    (x : ambientSubmodule Ω) :
    ‖repFunctional Ω f hf x‖ ≤
      (hneg1Const Ω f hf * ((listsUpTo (n := n) 1).card : ℝ)) * ‖x‖ := by
  obtain ⟨p, hp⟩ := x.2
  have hx : repFunctional Ω f hf x = f p.1 := repFunctional_eq hf p x hp
  have hC := hneg1Const_nonneg hf
  rw [hx, Real.norm_eq_abs]
  calc |f p.1|
      ≤ hneg1Const Ω f hf *
          (wkpENorm 2 1 Ω p.1 (MemWkp0On.toMemWkpOn p.2)).toReal :=
        hneg1Const_spec hf p.1 p.2
    _ ≤ hneg1Const Ω f hf * (((listsUpTo (n := n) 1).card : ℝ) * ‖imgSub Ω p‖) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact wkpENorm_toReal_le_card_mul_norm_img p.2
    _ = (hneg1Const Ω f hf * ((listsUpTo (n := n) 1).card : ℝ)) * ‖x‖ := by
        rw [hp]
        have hnorm : ‖((x : ambientSubmodule Ω) : H1Amb Ω)‖ = ‖x‖ := rfl
        rw [hnorm]
        ring

/-! ### 六、Riesz 表示 -/

/-- `L²` 内积与积分的关系：`⟪y, f⟫ = ∫ y·f`。 -/
theorem inner_toLp_eq_integral {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (y : L2 Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
    ⟪y, hf.toLp f⟫ = ∫ x, y x * f x ∂(volume.restrict Ω) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hf] with x hx
  rw [Real.inner_apply, hx]

/-- `Fin n → L₂` 中单个坐标分量的范数等于该分量的范数。 -/
theorem norm_pi_single_L2 {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (i : Fin n) (z : L2 Ω) :
    ‖(Pi.single i z : Fin n → L2 Ω)‖ = ‖z‖ := by
  have hsup : Finset.univ.sup (fun b => ‖(Pi.single i z : Fin n → L2 Ω) b‖₊) = ‖z‖₊ := by
    apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro j _
      by_cases hj : j = i
      · subst hj
        simp
      · rw [Pi.single_eq_of_ne hj]
        simp
    · have hb := Finset.le_sup
        (f := fun b => ‖(Pi.single i z : Fin n → L2 Ω) b‖₊) (Finset.mem_univ i)
      have hzi : (Pi.single i z : Fin n → L2 Ω) i = z := by simp
      rw [hzi] at hb
      exact hb
  rw [Pi.norm_def, hsup]
  exact Lp.coe_nnNorm z

/-- **Riesz 表示（前向）**：每个 `H^{-1}(U)` 泛函都有 `L²` 表示。 -/
theorem MemHneg1.exists_representation_aux {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f) :
    ∃ F : Hneg1Rep n, IsHneg1Representation F Ω f := by
  classical
  -- 1. 像上的线性泛函及其有界性
  set C : ℝ := hneg1Const Ω f hf * ((listsUpTo (n := n) 1).card : ℝ) with hCdef
  have hCnonneg : 0 ≤ C := by
    rw [hCdef]
    exact mul_nonneg (hneg1Const_nonneg hf) (by positivity)
  have hφbound : ∀ x : ambientSubmodule Ω, ‖repFunctional Ω f hf x‖ ≤ C * ‖x‖ := by
    intro x
    rw [hCdef]
    exact repFunctional_bound hf x
  -- 2. Hahn-Banach：把泛函扩张到环境空间
  set φL : ambientSubmodule Ω →L[ℝ] ℝ :=
    (repFunctional Ω f hf).mkContinuous C hφbound with hφLdef
  obtain ⟨φE, hφE, -⟩ := exists_extension_norm_eq (ambientSubmodule Ω) φL
  -- 3. 各坐标上的 Riesz 向量
  let F0lin : L2 Ω →ₗ[ℝ] ℝ :=
    { toFun := fun z => φE (z, 0)
      map_add' := by
        intro a b
        have h : (((a + b), (0 : Fin n → L2 Ω)) : H1Amb Ω) = (a, 0) + (b, 0) := by
          apply Prod.ext
          · simp
          · funext j; simp
        rw [h, map_add]
      map_smul' := by
        intro c a
        have h : (((c • a), (0 : Fin n → L2 Ω)) : H1Amb Ω) = c • (a, 0) := by
          apply Prod.ext
          · simp
          · funext j; simp
        rw [h, map_smul]
        rfl }
  have F0bound : ∀ z : L2 Ω, ‖F0lin z‖ ≤ ‖φE‖ * ‖z‖ := by
    intro z
    calc ‖F0lin z‖ = ‖φE (z, 0)‖ := rfl
      _ ≤ ‖φE‖ * ‖((z, 0) : H1Amb Ω)‖ := φE.le_opNorm _
      _ = ‖φE‖ * ‖z‖ := by
          congr 1
          apply le_antisymm
          · show max ‖z‖ ‖(0 : Fin n → L2 Ω)‖ ≤ ‖z‖
            exact max_le le_rfl (by simp)
          · exact le_max_left _ _
  let F0 : L2 Ω →L[ℝ] ℝ := F0lin.mkContinuous ‖φE‖ F0bound
  let y0 : L2 Ω := (InnerProductSpace.toDual ℝ (L2 Ω)).symm F0
  have hy0 : ∀ z : L2 Ω, ⟪y0, z⟫ = φE (z, 0) := by
    intro z
    rw [show ⟪y0, z⟫ = F0 z from InnerProductSpace.toDual_symm_apply]
    rfl
  let Filin : Fin n → L2 Ω →ₗ[ℝ] ℝ := fun i =>
    { toFun := fun z => φE (0, Pi.single i z)
      map_add' := by
        intro a b
        have h : (((0 : L2 Ω), Pi.single i (a + b)) : H1Amb Ω)
            = (0, Pi.single i a) + (0, Pi.single i b) := by
          apply Prod.ext
          · simp
          · funext j
            by_cases hj : j = i
            · subst hj; simp
            · simp [Pi.single_eq_of_ne hj]
        rw [h, map_add]
      map_smul' := by
        intro c a
        have h : (((0 : L2 Ω), Pi.single i (c • a)) : H1Amb Ω)
            = c • ((0 : L2 Ω), Pi.single i a) := by
          apply Prod.ext
          · simp
          · funext j
            by_cases hj : j = i
            · subst hj; simp
            · simp [Pi.single_eq_of_ne hj]
        rw [h, map_smul]
        rfl }
  have hFibound : ∀ (i : Fin n) (z : L2 Ω), ‖Filin i z‖ ≤ ‖φE‖ * ‖z‖ := by
    intro i z
    calc ‖Filin i z‖ = ‖φE (0, Pi.single i z)‖ := rfl
      _ ≤ ‖φE‖ * ‖((0, Pi.single i z) : H1Amb Ω)‖ := φE.le_opNorm _
      _ = ‖φE‖ * ‖(Pi.single i z : Fin n → L2 Ω)‖ := by
          congr 1
          apply le_antisymm
          · show max ‖(0 : L2 Ω)‖ ‖(Pi.single i z : Fin n → L2 Ω)‖
              ≤ ‖(Pi.single i z : Fin n → L2 Ω)‖
            exact max_le (by simp) le_rfl
          · exact le_max_right _ _
      _ = ‖φE‖ * ‖z‖ := by rw [norm_pi_single_L2]
  let Fi : Fin n → L2 Ω →L[ℝ] ℝ := fun i => (Filin i).mkContinuous ‖φE‖ (hFibound i)
  let yi : Fin n → L2 Ω := fun i => (InnerProductSpace.toDual ℝ (L2 Ω)).symm (Fi i)
  have hyi : ∀ (i : Fin n) (z : L2 Ω), ⟪yi i, z⟫ = φE (0, Pi.single i z) := by
    intro i z
    rw [show ⟪yi i, z⟫ = Fi i z from InnerProductSpace.toDual_symm_apply]
    rfl
  -- 4. 坐标分解
  have hdecomp : ∀ x : H1Amb Ω,
      φE x = ⟪y0, x.1⟫ + ∑ i : Fin n, ⟪yi i, x.2 i⟫ := by
    intro x
    have hsplit : x = (x.1, 0) + (0, x.2) := by
      apply Prod.ext
      · simp
      · funext j; simp
    have hpi : (((0 : L2 Ω), x.2)) = ∑ i : Fin n, (((0 : L2 Ω), Pi.single i (x.2 i))) := by
      apply Prod.ext
      · rw [Prod.fst_sum]
        simp
      · rw [Prod.snd_sum, Finset.univ_sum_single]
    have step1 : φE x = φE (x.1, 0) + φE (0, x.2) := by
      conv_lhs => rw [hsplit]
      rw [map_add]
    have step2 : φE (0, x.2) = ∑ i : Fin n, φE (((0 : L2 Ω), Pi.single i (x.2 i))) := by
      conv_lhs => rw [hpi]
      rw [map_sum]
    rw [step1, step2]
    congr 1
    · exact (hy0 x.1).symm
    · exact Finset.sum_congr rfl (fun i _ => (hyi i (x.2 i)).symm)
  -- 5. 组装表示
  refine ⟨⟨fun x => y0 x, fun i x => yi i x⟩, Lp.memLp y0, fun i => Lp.memLp (yi i), ?_⟩
  intro v hv
  have hx : repFunctional Ω f hf ⟨imgFun Ω v hv, ⟨⟨v, hv⟩, rfl⟩⟩ = f v :=
    repFunctional_eq hf ⟨v, hv⟩ ⟨imgFun Ω v hv, ⟨⟨v, hv⟩, rfl⟩⟩ rfl
  have h1 : f v = φE (imgFun Ω v hv) := by
    rw [← hx]
    exact (hφE ⟨imgFun Ω v hv, ⟨⟨v, hv⟩, rfl⟩⟩).symm
  rw [h1, hdecomp]
  simp only [Hneg1Rep.pairing]
  have hL : ⟪y0, (imgFun Ω v hv).1⟫ = ∫ x, y0 x * v x ∂(volume.restrict Ω) :=
    inner_toLp_eq_integral y0 (memLp_of_memWkp0On hv)
  have hsum : (∑ i : Fin n, ⟪yi i, (imgFun Ω v hv).2 i⟫)
      = ∑ i : Fin n, ∫ x in Ω, yi i x * weakDerivRep v i x :=
    Finset.sum_congr rfl (fun i _ =>
      inner_toLp_eq_integral (yi i) (memLp_weakDerivRep_of_memWkp0On hv i))
  rw [hL, hsum]

/-! ### 七、反向：表示给出 `H^{-1}` 泛函 -/

/-- `wkpENorm` 的每个 `[i]` 项被弱导数代表的 `L²` 半范数控制。 -/
theorem eLpNorm_weakDerivRep_le_wkpENorm {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn 2 1 Ω u) (i : Fin n) :
    eLpNorm (weakDerivRep u i) 2 (volume.restrict Ω) ≤ wkpENorm 2 1 Ω u hu := by
  classical
  set g := Classical.choose (hu [i] (by simp : [i].length ≤ 1)) with hg
  have hgd : HasWeakDerivMulti u [i] g :=
    (Classical.choose_spec (hu [i] (by simp : [i].length ≤ 1))).1
  have h1 : HasWeakDeriv u g i := by
    obtain ⟨h', hh', hg'⟩ := hgd
    rwa [show h' = u from hh'] at hg'
  have hae : weakDerivRep u i =ᵐ[volume] g := weakDerivRep_ae_eq h1
  rw [eLpNorm_congr_ae (ae_restrict_of_ae hae)]
  rw [wkpENorm]
  exact Finset.single_le_sum
    (f := fun is : {l // l ∈ listsUpTo (n := n) 1} =>
      eLpNorm (Classical.choose (hu is.1 (mem_listsUpTo.mp is.2))) 2 (volume.restrict Ω))
    (fun _ _ => bot_le) (Finset.mem_attach _ ⟨[i], mem_listsUpTo.mpr (by simp)⟩)

/-- 表示的配对对加法线性。 -/
theorem Hneg1Rep.pairing_add {Ω : Set (EuclideanSpace ℝ (Fin n))} (F : Hneg1Rep n)
    (hF0 : MemLp F.f0 2 (volume.restrict Ω))
    (hFi : ∀ i, MemLp (F.fi i) 2 (volume.restrict Ω))
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 1 Ω u)
    (hv : MemWkp0On 2 1 Ω v) :
    F.pairing Ω (u + v) = F.pairing Ω u + F.pairing Ω v := by
  have huLp := memLp_of_memWkp0On hu
  have hvLp := memLp_of_memWkp0On hv
  have h0 : (∫ x in Ω, F.f0 x * (u + v) x)
      = (∫ x in Ω, F.f0 x * u x) + ∫ x in Ω, F.f0 x * v x := by
    have h1 : Integrable (fun x => F.f0 x * u x) (volume.restrict Ω) :=
      hF0.integrable_mul huLp
    have h2 : Integrable (fun x => F.f0 x * v x) (volume.restrict Ω) :=
      hF0.integrable_mul hvLp
    calc (∫ x in Ω, F.f0 x * (u + v) x)
        = ∫ x in Ω, (F.f0 x * u x + F.f0 x * v x) := by
          apply integral_congr_ae
          filter_upwards with x
          simp only [Pi.add_apply, mul_add]
      _ = (∫ x in Ω, F.f0 x * u x) + ∫ x in Ω, F.f0 x * v x := integral_add h1 h2
  have hi : ∀ i : Fin n,
      (∫ x in Ω, F.fi i x * weakDerivRep (u + v) i x)
      = (∫ x in Ω, F.fi i x * weakDerivRep u i x)
        + ∫ x in Ω, F.fi i x * weakDerivRep v i x := by
    intro i
    have hae := weakDerivRep_add (exists_hasWeakDeriv_of_memWkp0On hu i)
      (exists_hasWeakDeriv_of_memWkp0On hv i)
    have h1 : Integrable (fun x => F.fi i x * weakDerivRep u i x) (volume.restrict Ω) :=
      (hFi i).integrable_mul (memLp_weakDerivRep_of_memWkp0On hu i)
    have h2 : Integrable (fun x => F.fi i x * weakDerivRep v i x) (volume.restrict Ω) :=
      (hFi i).integrable_mul (memLp_weakDerivRep_of_memWkp0On hv i)
    calc (∫ x in Ω, F.fi i x * weakDerivRep (u + v) i x)
        = ∫ x in Ω, (F.fi i x * weakDerivRep u i x + F.fi i x * weakDerivRep v i x) := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_of_ae hae] with x hx
          rw [hx]
          simp only [Pi.add_apply]
          ring
      _ = (∫ x in Ω, F.fi i x * weakDerivRep u i x)
            + ∫ x in Ω, F.fi i x * weakDerivRep v i x := integral_add h1 h2
  have hsum : (∑ i : Fin n, (∫ x in Ω, F.fi i x * weakDerivRep (u + v) i x))
      = (∑ i : Fin n, ∫ x in Ω, F.fi i x * weakDerivRep u i x)
        + ∑ i : Fin n, ∫ x in Ω, F.fi i x * weakDerivRep v i x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hi i)
  simp only [Hneg1Rep.pairing]
  rw [h0, hsum]
  ring

/-- 表示的配对对数乘线性。 -/
theorem Hneg1Rep.pairing_smul {Ω : Set (EuclideanSpace ℝ (Fin n))} (F : Hneg1Rep n)
    (hF0 : MemLp F.f0 2 (volume.restrict Ω))
    (hFi : ∀ i, MemLp (F.fi i) 2 (volume.restrict Ω))
    (c : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 1 Ω u) :
    F.pairing Ω (c • u) = c * F.pairing Ω u := by
  have huLp := memLp_of_memWkp0On hu
  have h0 : (∫ x in Ω, F.f0 x * (c • u) x) = c * ∫ x in Ω, F.f0 x * u x := by
    calc (∫ x in Ω, F.f0 x * (c • u) x)
        = ∫ x in Ω, c * (F.f0 x * u x) := by
          apply integral_congr_ae
          filter_upwards with x
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
      _ = c * ∫ x in Ω, F.f0 x * u x := integral_const_mul c _
  have hi : ∀ i : Fin n,
      (∫ x in Ω, F.fi i x * weakDerivRep (c • u) i x)
      = c * ∫ x in Ω, F.fi i x * weakDerivRep u i x := by
    intro i
    have hae := weakDerivRep_const_mul c (exists_hasWeakDeriv_of_memWkp0On hu i)
    calc (∫ x in Ω, F.fi i x * weakDerivRep (c • u) i x)
        = ∫ x in Ω, c * (F.fi i x * weakDerivRep u i x) := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_of_ae hae] with x hx
          rw [hx]
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
      _ = c * ∫ x in Ω, F.fi i x * weakDerivRep u i x := integral_const_mul c _
  have hsum : (∑ i : Fin n, (∫ x in Ω, F.fi i x * weakDerivRep (c • u) i x))
      = c * ∑ i : Fin n, ∫ x in Ω, F.fi i x * weakDerivRep u i x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hi i)
  simp only [Hneg1Rep.pairing]
  rw [h0, hsum]
  ring

/-- 表示的配对的绝对值被「系数和 × `W^{1,2}` 半范数」控制。 -/
theorem Hneg1Rep.abs_pairing_le {Ω : Set (EuclideanSpace ℝ (Fin n))} (F : Hneg1Rep n)
    (hF0 : MemLp F.f0 2 (volume.restrict Ω))
    (hFi : ∀ i, MemLp (F.fi i) 2 (volume.restrict Ω))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 1 Ω u) :
    |F.pairing Ω u| ≤
      ((eLpNorm F.f0 2 (volume.restrict Ω)).toReal
        + ∑ i : Fin n, (eLpNorm (F.fi i) 2 (volume.restrict Ω)).toReal)
      * (wkpENorm 2 1 Ω u (MemWkp0On.toMemWkpOn hu)).toReal := by
  have huLp := memLp_of_memWkp0On hu
  have htri : |F.pairing Ω u|
      ≤ |∫ x in Ω, F.f0 x * u x|
        + ∑ i : Fin n, |∫ x in Ω, F.fi i x * weakDerivRep u i x| := by
    simp only [Hneg1Rep.pairing]
    have h1 : |(∫ x in Ω, F.f0 x * u x)
        + ∑ i : Fin n, ∫ x in Ω, F.fi i x * weakDerivRep u i x|
        ≤ |∫ x in Ω, F.f0 x * u x|
          + |∑ i : Fin n, ∫ x in Ω, F.fi i x * weakDerivRep u i x| :=
      abs_add_le _ _
    have h2 : |∑ i : Fin n, ∫ x in Ω, F.fi i x * weakDerivRep u i x|
        ≤ ∑ i : Fin n, |∫ x in Ω, F.fi i x * weakDerivRep u i x| :=
      Finset.abs_sum_le_sum_abs _ _
    exact h1.trans (add_le_add le_rfl h2)
  have hb0 : |∫ x in Ω, F.f0 x * u x|
      ≤ (eLpNorm F.f0 2 (volume.restrict Ω)).toReal * (wkpENorm 2 1 Ω u (MemWkp0On.toMemWkpOn hu)).toReal := by
    calc |∫ x in Ω, F.f0 x * u x|
        = ‖∫ x, F.f0 x * u x ∂(volume.restrict Ω)‖ := by rw [Real.norm_eq_abs]
      _ ≤ (eLpNorm F.f0 2 (volume.restrict Ω)).toReal
            * (eLpNorm u 2 (volume.restrict Ω)).toReal :=
          norm_integral_mul_le_l2 hF0 huLp
      _ ≤ (eLpNorm F.f0 2 (volume.restrict Ω)).toReal
            * (wkpENorm 2 1 Ω u (MemWkp0On.toMemWkpOn hu)).toReal := by
          apply mul_le_mul_of_nonneg_left
          · exact ENNReal.toReal_mono (ne_of_lt (wkpENorm_lt_top (MemWkp0On.toMemWkpOn hu)))
              (eLpNorm_le_wkpENorm (MemWkp0On.toMemWkpOn hu))
          · exact ENNReal.toReal_nonneg
  have hbi : ∀ i : Fin n,
      |∫ x in Ω, F.fi i x * weakDerivRep u i x|
      ≤ (eLpNorm (F.fi i) 2 (volume.restrict Ω)).toReal * (wkpENorm 2 1 Ω u (MemWkp0On.toMemWkpOn hu)).toReal := by
    intro i
    calc |∫ x in Ω, F.fi i x * weakDerivRep u i x|
        = ‖∫ x, F.fi i x * weakDerivRep u i x ∂(volume.restrict Ω)‖ := by
          rw [Real.norm_eq_abs]
      _ ≤ (eLpNorm (F.fi i) 2 (volume.restrict Ω)).toReal
            * (eLpNorm (weakDerivRep u i) 2 (volume.restrict Ω)).toReal :=
          norm_integral_mul_le_l2 (hFi i) (memLp_weakDerivRep_of_memWkp0On hu i)
      _ ≤ (eLpNorm (F.fi i) 2 (volume.restrict Ω)).toReal
            * (wkpENorm 2 1 Ω u (MemWkp0On.toMemWkpOn hu)).toReal := by
          apply mul_le_mul_of_nonneg_left
          · exact ENNReal.toReal_mono (ne_of_lt (wkpENorm_lt_top (MemWkp0On.toMemWkpOn hu)))
              (eLpNorm_weakDerivRep_le_wkpENorm (MemWkp0On.toMemWkpOn hu) i)
          · exact ENNReal.toReal_nonneg
  calc |F.pairing Ω u|
      ≤ |∫ x in Ω, F.f0 x * u x|
        + ∑ i : Fin n, |∫ x in Ω, F.fi i x * weakDerivRep u i x| := htri
    _ ≤ (eLpNorm F.f0 2 (volume.restrict Ω)).toReal * (wkpENorm 2 1 Ω u (MemWkp0On.toMemWkpOn hu)).toReal
        + ∑ i : Fin n, (eLpNorm (F.fi i) 2 (volume.restrict Ω)).toReal
            * (wkpENorm 2 1 Ω u (MemWkp0On.toMemWkpOn hu)).toReal :=
        add_le_add hb0 (Finset.sum_le_sum (fun i _ => hbi i))
    _ = ((eLpNorm F.f0 2 (volume.restrict Ω)).toReal
          + ∑ i : Fin n, (eLpNorm (F.fi i) 2 (volume.restrict Ω)).toReal)
        * (wkpENorm 2 1 Ω u (MemWkp0On.toMemWkpOn hu)).toReal := by
        rw [add_mul, Finset.sum_mul]

/-- **反向**：若 `f` 有 `L²` 表示，则 `f ∈ H^{-1}(U)`。 -/
theorem memHneg1_of_isRepresentation {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : Hneg1Rep n} {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hF : IsHneg1Representation F Ω f) : MemHneg1 Ω f := by
  obtain ⟨hF0, hFi, hpair⟩ := hF
  refine ⟨?_, ?_, (eLpNorm F.f0 2 (volume.restrict Ω)).toReal
      + ∑ i : Fin n, (eLpNorm (F.fi i) 2 (volume.restrict Ω)).toReal, ?_, ?_⟩
  · intro u v hu hv
    rw [hpair (u + v) (MemWkp0On.add' hu hv), hpair u hu, hpair v hv]
    exact Hneg1Rep.pairing_add F hF0 hFi hu hv
  · intro c u hu
    rw [hpair (c • u) (MemWkp0On.const_mul c hu), hpair u hu]
    exact Hneg1Rep.pairing_smul F hF0 hFi c hu
  · positivity
  · intro u hu
    rw [hpair u hu]
    exact Hneg1Rep.abs_pairing_le F hF0 hFi hu

/-- **`H^{-1}` 的刻画**（`theorem:ch05-H-1刻画` (i)）：
`f ∈ H^{-1}(U)` 当且仅当存在 `f₀,f₁,…,fₙ ∈ L²(U)` 使
`⟨f,v⟩ = ∫_U f₀ v + Σ_i ∫_U f_i ∂_i v` 对一切 `v ∈ H^1_0(U)` 成立。

正向（`⟹`）用 Riesz 表示定理：在 `H^1_0(U)` 的 `L²` 像上诱导出有界线性泛函，
经 Hahn–Banach 扩张到 `L²(U) × (L²(U))^n`，再用 `L²` 的 Riesz 表示定理得到各分量。
反向（`⟸`）用 Hölder 不等式与 `weakDerivRep` 的 a.e. 线性性。 -/
theorem memHneg1_iff_exists_representation {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} :
    MemHneg1 Ω f ↔ ∃ F : Hneg1Rep n, IsHneg1Representation F Ω f := by
  constructor
  · intro hf
    exact MemHneg1.exists_representation_aux hf
  · rintro ⟨F, hF⟩
    exact memHneg1_of_isRepresentation hF

/-- 刻画 (i) 的 `→` 方向：每个 `f ∈ H^{-1}(U)` 都有 `f₀,…,fₙ ∈ L²` 表示。 -/
theorem MemHneg1.exists_representation {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f) :
    ∃ F : Hneg1Rep n, IsHneg1Representation F Ω f :=
  (memHneg1_iff_exists_representation (n := n)).mp hf

section ospHilbertInternal

variable {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- 属于 `H^1_0(Ω)` 时，内积范数就是 `(‖u‖²_{L²} + Σ_i ‖∂_i u‖²_{L²})^{\frac{1}{2}}`。

`h1HilbertENorm` 的定义是对成员性证明取上确界；由于定义中的表达式不依赖该证明
（每个 `|α| ≤ 1` 的项都由 `u` 与 `weakDerivRep u i` 决定），该上确界就是唯一的这个值。 -/
theorem h1HilbertENorm_eq {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkp0On 2 1 Ω u) :
    h1HilbertENorm Ω u =
      ((eLpNorm u 2 (volume.restrict Ω)) ^ (2 : ℕ) +
        ∑ i : Fin n,
          (eLpNorm (weakDerivRep u i) 2 (volume.restrict Ω)) ^ (2 : ℕ)) ^
        (1 / 2 : ℝ) := by
  apply le_antisymm
  · apply sSup_le
    rintro r ⟨-, rfl⟩
    exact le_rfl
  · exact le_sSup ⟨hu, rfl⟩

/-- `H^1_0(Ω)` 成员的 `L²` 半范数有限。 -/
theorem eLpNorm_ne_top_of_memWkp0On {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkp0On 2 1 Ω u) :
    eLpNorm u 2 (volume.restrict Ω) ≠ ⊤ :=
  (memLp_of_memWkp0On hu).eLpNorm_lt_top.ne

/-- `H^1_0(Ω)` 成员的一阶弱导数代表的 `L²` 半范数有限。 -/
theorem eLpNorm_weakDerivRep_ne_top_of_memWkp0On {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkp0On 2 1 Ω u) (i : Fin n) :
    eLpNorm (weakDerivRep u i) 2 (volume.restrict Ω) ≠ ⊤ :=
  (memLp_weakDerivRep_of_memWkp0On hu i).eLpNorm_lt_top.ne

/-- 内积范数中 `Σ_i ‖∂_i u‖²_{L²}` 这一项有限。 -/
theorem h1HilbertENormSq_ne_top {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkp0On 2 1 Ω u) :
    (∑ i : Fin n,
      (eLpNorm (weakDerivRep u i) 2 (volume.restrict Ω)) ^ (2 : ℕ)) ≠ ⊤ := by
  apply ENNReal.sum_ne_top.2
  intro i _
  exact ENNReal.pow_ne_top (eLpNorm_weakDerivRep_ne_top_of_memWkp0On hu i)

/-- `H^1_0(Ω)` 成员的内积范数有限（它是有限个有限项之和的平方根）。 -/
theorem h1HilbertENorm_lt_top {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkp0On 2 1 Ω u) : h1HilbertENorm Ω u < ⊤ := by
  rw [h1HilbertENorm_eq hu]
  apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
  rw [ENNReal.add_ne_top]
  exact ⟨ENNReal.pow_ne_top (eLpNorm_ne_top_of_memWkp0On hu), h1HilbertENormSq_ne_top hu⟩

/-- 内积范数的 `toReal` 形式：`(‖u‖²_{L²} + Σ_i ‖∂_i u‖²_{L²})^{\frac{1}{2}}`。

这一步把 `ℝ≥0∞` 值的平方根拆成实数的和式，供与 ℓ² 范数比较（`norm_imgH`）使用。 -/
theorem h1HilbertENorm_toReal {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkp0On 2 1 Ω u) :
    (h1HilbertENorm Ω u).toReal =
      Real.sqrt ((eLpNorm u 2 (volume.restrict Ω)).toReal ^ 2 +
        ∑ i : Fin n,
          (eLpNorm (weakDerivRep u i) 2 (volume.restrict Ω)).toReal ^ 2) := by
  rw [h1HilbertENorm_eq hu, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  congr 1
  rw [ENNReal.toReal_add (ENNReal.pow_ne_top (eLpNorm_ne_top_of_memWkp0On hu))
    (h1HilbertENormSq_ne_top hu)]
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.pow_ne_top
    (eLpNorm_weakDerivRep_ne_top_of_memWkp0On hu i))]
  simp

/-- ℓ² 乘积空间 `L²(Ω)^{n+1} = L²(Ω) × … × L²(Ω)`（`PiLp 2`，即 ℓ² 范数）。

它带有 `InnerProductSpace ℝ` 与 `CompleteSpace` 实例，故可在其上使用
`exists_extension_norm_eq` 与 `InnerProductSpace.toDual`（Fréchet–Riesz）。 -/
abbrev H1Hilb (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  PiLp 2 (fun _ : Fin (n + 1) => L2 Ω)

/-- `H^1_0(Ω) → ℓ²` 的嵌入 `u ↦ (⟦u⟧, ⟦∂₁u⟧, …, ⟦∂ₙu⟧)`（即 `imgFun` 的 ℓ² 版本）。

与 `imgFun`（上积/`max` 范数的 `L2 Ω × (Fin n → L2 Ω)`）相比，这里的目标空间是
ℓ² 乘积，其范数恰好是 `H^1_0` 的内积范数（见 `norm_imgH`）。 -/
def imgH (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : H1Submodule Ω) : H1Hilb Ω :=
  WithLp.toLp 2 (Fin.cons (imgFun Ω p.1 p.2).1 (fun i => (imgFun Ω p.1 p.2).2 i))

/-- `imgH` 的第 `0` 个坐标是 `⟦u⟧`。 -/
theorem imgH_apply_zero {p : H1Submodule Ω} :
    imgH Ω p 0 = (imgFun Ω p.1 p.2).1 := by
  simp [imgH]

/-- `imgH` 的第 `i+1` 个坐标是 `⟦∂_i u⟧`（弱导数代表）。 -/
theorem imgH_apply_succ {p : H1Submodule Ω} (i : Fin n) :
    imgH Ω p i.succ = (imgFun Ω p.1 p.2).2 i := by
  simp [imgH]

/-- **范数等式**：`‖imgH p‖_{ℓ²} = (h1HilbertENorm p).toReal`。

这是整个定理 (ii) 的关键：`H^1_0` 的内积范数正是像的 ℓ² 范数，因此
`H^1_0` 的单位球对应 `H1Hilb` 中像的单位球，两种对偶范数一致。
证明用 `PiLp.norm_eq_of_L2`（ℓ² 范数 = `√(Σ ‖x_j‖²)`）、`Lp.norm_toLp`
（`‖⟦f⟧‖ = ‖f‖_{L²}`）与 `Fin.sum_univ_succ`（把 `Fin (n+1)` 的和拆成 `0` 与后继）。 -/
theorem norm_imgH (p : H1Submodule Ω) :
    ‖imgH Ω p‖ = (h1HilbertENorm Ω p.1).toReal := by
  have h0 : ‖imgH Ω p 0‖ = (eLpNorm p.1 2 (volume.restrict Ω)).toReal := by
    rw [imgH_apply_zero]
    exact Lp.norm_toLp p.1 (memLp_of_memWkp0On p.2)
  have hs : ∀ i : Fin n, ‖imgH Ω p i.succ‖ =
      (eLpNorm (weakDerivRep p.1 i) 2 (volume.restrict Ω)).toReal := by
    intro i
    rw [imgH_apply_succ]
    exact Lp.norm_toLp (weakDerivRep p.1 i) (memLp_weakDerivRep_of_memWkp0On p.2 i)
  have harg : (∑ j : Fin (n + 1), ‖imgH Ω p j‖ ^ 2) =
      (eLpNorm p.1 2 (volume.restrict Ω)).toReal ^ 2 +
        ∑ i : Fin n,
          (eLpNorm (weakDerivRep p.1 i) 2 (volume.restrict Ω)).toReal ^ 2 := by
    rw [Fin.sum_univ_succ, h0]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by rw [hs i])
  rw [PiLp.norm_eq_of_L2, h1HilbertENorm_toReal p.2, harg]

/-- **`wkpENorm`（`W^{1,2}` 半范数）的齐次性**：`c ≥ 0` 时
`‖c • u‖_{W^{1,2}} = c · ‖u‖_{W^{1,2}}`（`ℝ≥0∞` 等式）。

证明要穿过 `Classical.choose` 取出的弱导数代表：`c • u` 在 `is` 处的任取代表与
`c •`（`u` 在 `is` 处的任取代表）都是 `c • u` 的 `is` 阶弱导数，由多指标弱导数的
a.e. 唯一性（`HasWeakDerivMulti.ae_eq`）二者 a.e. 相等；再用 `eLpNorm_congr_ae`
与 `eLpNorm_const_smul`（`‖c‖ₑ = ofReal c`，因 `c ≥ 0`）逐项过渡。 -/
theorem osp_wkpENorm_const_mul {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) (hc : 0 ≤ c) (hu : MemWkp0On 2 1 Ω u) :
    wkpENorm 2 1 Ω (c • u) (MemWkp0On.const_mul c hu).toMemWkpOn =
      ENNReal.ofReal c * wkpENorm 2 1 Ω u hu.toMemWkpOn := by
  classical
  simp only [wkpENorm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun is _ => ?_)
  have hgc : HasWeakDerivMulti (c • u) is.1
      (Classical.choose ((MemWkp0On.const_mul c hu).toMemWkpOn is.1
        (mem_listsUpTo.mp is.2))) :=
    (Classical.choose_spec ((MemWkp0On.const_mul c hu).toMemWkpOn is.1
      (mem_listsUpTo.mp is.2))).1
  have hg : HasWeakDerivMulti u is.1
      (Classical.choose (hu.toMemWkpOn is.1 (mem_listsUpTo.mp is.2))) :=
    (Classical.choose_spec (hu.toMemWkpOn is.1 (mem_listsUpTo.mp is.2))).1
  have hae : Classical.choose ((MemWkp0On.const_mul c hu).toMemWkpOn is.1
        (mem_listsUpTo.mp is.2))
      =ᵐ[volume] c • Classical.choose (hu.toMemWkpOn is.1 (mem_listsUpTo.mp is.2)) :=
    hgc.ae_eq (hg.const_mul c)
  calc eLpNorm (Classical.choose ((MemWkp0On.const_mul c hu).toMemWkpOn is.1
          (mem_listsUpTo.mp is.2))) 2 (volume.restrict Ω)
      = eLpNorm (c • Classical.choose (hu.toMemWkpOn is.1 (mem_listsUpTo.mp is.2)))
          2 (volume.restrict Ω) := eLpNorm_congr_ae (ae_restrict_of_ae hae)
    _ = ENNReal.ofReal c * eLpNorm (Classical.choose (hu.toMemWkpOn is.1
          (mem_listsUpTo.mp is.2))) 2 (volume.restrict Ω) := by
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hc]

/-- **`imgFun` 的范数被 `imgH` 的范数控制**：后者是 ℓ² 范数、前者是上积范数，
故每个坐标的范数都被 ℓ² 范数控制。 -/
theorem osp_norm_imgFun_le_norm_imgH {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 1 Ω u) :
    ‖imgFun Ω u hu‖ ≤ ‖imgH Ω ⟨u, hu⟩‖ := by
  have h0 : ‖(imgFun Ω u hu).1‖ ≤ ‖imgH Ω ⟨u, hu⟩‖ := by
    rw [← imgH_apply_zero (p := ⟨u, hu⟩)]
    exact PiLp.norm_apply_le _ 0
  have h1 : ‖(imgFun Ω u hu).2‖ ≤ ‖imgH Ω ⟨u, hu⟩‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    rw [← imgH_apply_succ (p := ⟨u, hu⟩) i]
    exact PiLp.norm_apply_le _ _
  rw [show ‖imgFun Ω u hu‖ = max ‖(imgFun Ω u hu).1‖ ‖(imgFun Ω u hu).2‖ from rfl]
  exact max_le h0 h1

/-- **`h1ZeroENorm` 与 `h1HilbertENorm` 的常数比较**：
`(h1ZeroENorm Ω u).toReal ≤ (n+1) · (h1HilbertENorm Ω u).toReal`。

`wkpENorm` 是 `n+1` 个 `L²` 半范数之和（`osp_card_listsUpTo_one`），而
`h1HilbertENorm` 是同一组量的 ℓ² 范数；这里只需**某个**常数，故用已有的
`wkpENorm_toReal_le_card_mul_norm_img`（常数 = 项数）与
`osp_norm_imgFun_le_norm_imgH` 即可，不必做 Cauchy–Schwarz 的精确常数 `√(n+1)`。 -/
theorem osp_h1ZeroENorm_toReal_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 1 Ω u) :
    (h1ZeroENorm Ω u).toReal ≤ ((n : ℝ) + 1) * (h1HilbertENorm Ω u).toReal := by
  have hcard : ((listsUpTo (n := n) 1).card : ℝ) = (n : ℝ) + 1 := by
    rw [osp_card_listsUpTo_one]
    push_cast
    ring
  rw [h1ZeroENorm_eq hu, ← hcard]
  calc (wkpENorm 2 1 Ω u hu.toMemWkpOn).toReal
      ≤ ((listsUpTo (n := n) 1).card : ℝ) * ‖imgFun Ω u hu‖ :=
        wkpENorm_toReal_le_card_mul_norm_img hu
    _ ≤ ((listsUpTo (n := n) 1).card : ℝ) * ‖imgH Ω ⟨u, hu⟩‖ :=
        mul_le_mul_of_nonneg_left (osp_norm_imgFun_le_norm_imgH hu) (by positivity)
    _ = ((listsUpTo (n := n) 1).card : ℝ) * (h1HilbertENorm Ω u).toReal := by
        rw [norm_imgH]

/-- **`hneg1HilbertENorm ≤ (n+1) · hneg1ENorm`**（`toReal` 形式）：
换用内积范数的单位球只把对偶范数放大常数倍。

证明：内积范数单位球中的 `u` 满足
`(wkpENorm 2 1 Ω u).toReal ≤ (n+1)`（`osp_h1ZeroENorm_toReal_le`）；取
`c = ((n+1))⁻¹`，则 `v = c • u` 落在**求和半范数**的单位球内，故
`|f v| ≤ (hneg1ENorm Ω f).toReal`（`hneg1ENorm` 的上确界定义）。再由 `MemHneg1`
的齐次性 `f (c • u) = c · f u` 得 `|f u| = (n+1) · |f v|`。 -/
theorem osp_hneg1HilbertENorm_toReal_le_hneg1ENorm {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f) :
    (hneg1HilbertENorm Ω f).toReal ≤ ((n : ℝ) + 1) * (hneg1ENorm Ω f).toReal := by
  classical
  have hKpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfin : hneg1ENorm Ω f ≠ ⊤ := hneg1ENorm_ne_top hf
  have hmain : hneg1HilbertENorm Ω f ≤
      ENNReal.ofReal (((n : ℝ) + 1) * (hneg1ENorm Ω f).toReal) := by
    apply sSup_le
    rintro r ⟨u, hu, h1, rfl⟩
    set c : ℝ := ((n : ℝ) + 1)⁻¹ with hc
    have hcpos : 0 < c := by rw [hc]; positivity
    have hcnonneg : 0 ≤ c := hcpos.le
    have hcu : MemWkp0On 2 1 Ω (c • u) := MemWkp0On.const_mul c hu
    have hzero_le : (h1ZeroENorm Ω u).toReal ≤ (n : ℝ) + 1 := by
      refine (osp_h1ZeroENorm_toReal_le hu).trans ?_
      exact mul_le_of_le_one_right hKpos.le h1
    have hbound : (wkpENorm 2 1 Ω (c • u) hcu.toMemWkpOn).toReal ≤ 1 := by
      rw [osp_wkpENorm_const_mul c hcnonneg hu, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hcnonneg]
      have h3 : (wkpENorm 2 1 Ω u hu.toMemWkpOn).toReal ≤ (n : ℝ) + 1 := by
        rw [← h1ZeroENorm_eq hu]
        exact hzero_le
      calc c * (wkpENorm 2 1 Ω u hu.toMemWkpOn).toReal
          ≤ c * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left h3 hcnonneg
        _ = 1 := by
            rw [hc]
            field_simp
    have hsup : ENNReal.ofReal |f (c • u)| ≤ hneg1ENorm Ω f :=
      le_sSup ⟨c • u, hcu, hbound, rfl⟩
    have hle : |f (c • u)| ≤ (hneg1ENorm Ω f).toReal := by
      have h := ENNReal.toReal_mono hfin hsup
      simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using h
    have hlin : f (c • u) = c * f u := hf.2.1 c u hu
    have hKc : ((n : ℝ) + 1) * c = 1 := by
      rw [hc]
      field_simp
    have hval : |f u| = ((n : ℝ) + 1) * |f (c • u)| := by
      rw [hlin, abs_mul, abs_of_pos hcpos, ← mul_assoc, hKc, one_mul]
    calc ENNReal.ofReal |f u|
        = ENNReal.ofReal (((n : ℝ) + 1) * |f (c • u)|) := by rw [hval]
      _ = ENNReal.ofReal ((n : ℝ) + 1) * ENNReal.ofReal |f (c • u)| :=
          ENNReal.ofReal_mul hKpos.le
      _ ≤ ENNReal.ofReal ((n : ℝ) + 1) * hneg1ENorm Ω f := mul_le_mul' le_rfl hsup
      _ = ENNReal.ofReal ((n : ℝ) + 1) * ENNReal.ofReal (hneg1ENorm Ω f).toReal := by
          rw [ENNReal.ofReal_toReal hfin]
      _ = ENNReal.ofReal (((n : ℝ) + 1) * (hneg1ENorm Ω f).toReal) :=
          (ENNReal.ofReal_mul hKpos.le).symm
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain
  rwa [ENNReal.toReal_ofReal (mul_nonneg hKpos.le ENNReal.toReal_nonneg)] at h

/-- `imgH` 保持加法。 -/
theorem imgH_add (p q : H1Submodule Ω) :
    imgH Ω (p + q) = imgH Ω p + imgH Ω q := by
  have hpq : (p + q : H1Submodule Ω) = ⟨p.1 + q.1, MemWkp0On.add' p.2 q.2⟩ :=
    Subtype.ext rfl
  rw [hpq]
  apply PiLp.ext
  intro j
  refine Fin.cases ?_ ?_ j
  · rw [imgH_apply_zero, PiLp.add_apply, imgH_apply_zero, imgH_apply_zero]
    exact congrArg Prod.fst (imgFun_add (u := p.1) (v := q.1) p.2 q.2)
  · intro i
    rw [imgH_apply_succ, PiLp.add_apply, imgH_apply_succ, imgH_apply_succ]
    exact congrFun (congrArg Prod.snd (imgFun_add (u := p.1) (v := q.1) p.2 q.2)) i

/-- `imgH` 保持数乘。 -/
theorem imgH_smul (c : ℝ) (p : H1Submodule Ω) :
    imgH Ω (c • p) = c • imgH Ω p := by
  have hpq : (c • p : H1Submodule Ω) = ⟨c • p.1, MemWkp0On.const_mul (u := p.1) c p.2⟩ :=
    Subtype.ext rfl
  rw [hpq]
  apply PiLp.ext
  intro j
  refine Fin.cases ?_ ?_ j
  · rw [imgH_apply_zero, PiLp.smul_apply, imgH_apply_zero]
    exact congrArg Prod.fst (imgFun_smul (u := p.1) c p.2)
  · intro i
    rw [imgH_apply_succ, PiLp.smul_apply, imgH_apply_succ]
    exact congrFun (congrArg Prod.snd (imgFun_smul (u := p.1) c p.2)) i

/-- `imgH` 把零映到零。 -/
theorem imgH_zero : imgH Ω (0 : H1Submodule Ω) = 0 := by
  have hpq : (0 : H1Submodule Ω) = ⟨0, MemWkp0On.zero Ω⟩ := Subtype.ext rfl
  rw [hpq]
  apply PiLp.ext
  intro j
  refine Fin.cases ?_ ?_ j
  · rw [imgH_apply_zero, PiLp.zero_apply]
    exact congrArg Prod.fst (imgFun_zero Ω)
  · intro i
    rw [imgH_apply_succ, PiLp.zero_apply]
    exact congrFun (congrArg Prod.snd (imgFun_zero Ω)) i



/-- 表示 `F = (f₀,f₁,…,fₙ)` 的系数向量 `(⟦f₀⟧, ⟦f₁⟧, …, ⟦fₙ⟧)`（ℓ² 乘积空间）。 -/
def repVec (Ω : Set (EuclideanSpace ℝ (Fin n))) (F : Hneg1Rep n)
    (hF0 : MemLp F.f0 2 (volume.restrict Ω))
    (hFi : ∀ i, MemLp (F.fi i) 2 (volume.restrict Ω)) : H1Hilb Ω :=
  WithLp.toLp 2 (Fin.cons (hF0.toLp F.f0) (fun i => (hFi i).toLp (F.fi i)))

/-- 系数向量的第 `0` 个坐标是 `⟦f₀⟧`。 -/
theorem repVec_apply_zero {F : Hneg1Rep n} {hF0 : MemLp F.f0 2 (volume.restrict Ω)}
    {hFi : ∀ i, MemLp (F.fi i) 2 (volume.restrict Ω)} :
    repVec Ω F hF0 hFi 0 = hF0.toLp F.f0 := by
  simp [repVec]

/-- 系数向量的第 `i+1` 个坐标是 `⟦f_i⟧`。 -/
theorem repVec_apply_succ {F : Hneg1Rep n} {hF0 : MemLp F.f0 2 (volume.restrict Ω)}
    {hFi : ∀ i, MemLp (F.fi i) 2 (volume.restrict Ω)} (i : Fin n) :
    repVec Ω F hF0 hFi i.succ = (hFi i).toLp (F.fi i) := by
  simp [repVec]

/-- 两个 `L²` 元素的内积等于其代表元乘积的积分。 -/
theorem inner_toLp_toLp_eq_integral {y f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hy : MemLp y 2 (volume.restrict Ω)) (hf : MemLp f 2 (volume.restrict Ω)) :
    ⟪hy.toLp y, hf.toLp f⟫ = ∫ x in Ω, y x * f x := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hy, MemLp.coeFn_toLp hf] with x h1 h2
  rw [Real.inner_apply, h1, h2]

/-- **表示的配对等于 ℓ² 内积**：`⟨F, p⟩ = ⟪系数向量, 像⟫`。

即 `∫_Ω f₀ u + Σ_i ∫_Ω f_i ∂_i u = ⟪(⟦f₀⟧,⟦f₁⟧,…), (⟦u⟧,⟦∂₁u⟧,…)⟫`
（用 `PiLp.inner_apply` 与 `Fin.sum_univ_succ` 展开，再用
`inner_toLp_toLp_eq_integral` 把每个内积写成积分）。 -/
theorem pairing_eq_inner_repVec {F : Hneg1Rep n}
    {hF0 : MemLp F.f0 2 (volume.restrict Ω)}
    {hFi : ∀ i, MemLp (F.fi i) 2 (volume.restrict Ω)} (p : H1Submodule Ω) :
    F.pairing Ω p.1 = ⟪repVec Ω F hF0 hFi, imgH Ω p⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [repVec_apply_zero, repVec_apply_succ, imgH_apply_zero, imgH_apply_succ, imgFun,
    inner_toLp_toLp_eq_integral]
  rfl

/-- `L²` 函数的平方积分等于其 `Lp` 范数的平方：`∫_Ω |g|² = ‖g‖²_{L²}`。 -/
theorem integral_sq_eq_norm_sq_toLp {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : MemLp g 2 (volume.restrict Ω)) :
    (∫ x in Ω, (g x) ^ 2) = ‖hg.toLp g‖ ^ 2 := by
  have h1 : (∫ x in Ω, (g x) ^ 2) = ∫ x in Ω, ((hg.toLp g) x) ^ 2 := by
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hg] with x hx
    rw [hx]
  rw [h1, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  rw [Real.inner_apply, sq]

/-- `L²` 函数的平方可积。 -/
theorem integrable_sq_of_memLp {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : MemLp g 2 (volume.restrict Ω)) :
    Integrable (fun x => (g x) ^ 2) (volume.restrict Ω) :=
  (hg.integrable_mul hg).congr (Filter.Eventually.of_forall fun x => by simp [sq])

/-- `∫_Ω (f₀² + Σ_i f_i²) = ∫_Ω f₀² + Σ_i ∫_Ω f_i²`。 -/
theorem integral_sq_add_sum (F : Hneg1Rep n)
    (hF0 : MemLp F.f0 2 (volume.restrict Ω))
    (hFi : ∀ i, MemLp (F.fi i) 2 (volume.restrict Ω)) :
    (∫ x in Ω, ((F.f0 x) ^ 2 + ∑ i : Fin n, (F.fi i x) ^ 2))
      = (∫ x in Ω, (F.f0 x) ^ 2) + ∑ i : Fin n, ∫ x in Ω, (F.fi i x) ^ 2 := by
  rw [integral_add (integrable_sq_of_memLp hF0)
    (integrable_finsetSum Finset.univ (fun i _ => integrable_sq_of_memLp (hFi i)))]
  congr 1
  exact integral_finsetSum Finset.univ (fun i _ => integrable_sq_of_memLp (hFi i))

/-- **表示的大小等于系数向量的 ℓ² 范数**：`(F.eNorm).toReal = ‖repVec F‖`。

由 `F.eNorm = ofReal √(∫_Ω (f₀² + Σ f_i²))`、`integral_sq_add_sum`
（把积分拆成各项）、`integral_sq_eq_norm_sq_toLp`（每项写成 `Lp` 范数平方）
与 `PiLp.norm_eq_of_L2` 得到。 -/
theorem eNorm_toReal_eq_norm_repVec (F : Hneg1Rep n)
    (hF0 : MemLp F.f0 2 (volume.restrict Ω))
    (hFi : ∀ i, MemLp (F.fi i) 2 (volume.restrict Ω)) :
    (F.eNorm Ω).toReal = ‖repVec Ω F hF0 hFi‖ := by
  have harg : (∫ x in Ω, ((F.f0 x) ^ 2 + ∑ i : Fin n, (F.fi i x) ^ 2)) =
      ‖repVec Ω F hF0 hFi 0‖ ^ 2 +
        ∑ i : Fin n, ‖repVec Ω F hF0 hFi i.succ‖ ^ 2 := by
    rw [integral_sq_add_sum F hF0 hFi]
    congr 1
    · rw [repVec_apply_zero, ← integral_sq_eq_norm_sq_toLp hF0]
    · apply Finset.sum_congr rfl
      intro i _
      rw [repVec_apply_succ, ← integral_sq_eq_norm_sq_toLp (hFi i)]
  have h1 : (F.eNorm Ω).toReal =
      Real.sqrt (∫ x in Ω, ((F.f0 x) ^ 2 + ∑ i : Fin n, (F.fi i x) ^ 2)) := by
    rw [Hneg1Rep.eNorm, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have h2 : ‖repVec Ω F hF0 hFi‖ =
      Real.sqrt (‖repVec Ω F hF0 hFi 0‖ ^ 2 +
        ∑ i : Fin n, ‖repVec Ω F hF0 hFi i.succ‖ ^ 2) := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_succ]
  rw [h1, h2, harg]


/-- **定理 (ii) 的下界方向**：任一表示的大小都不小于 `H^{-1}` 范数。

对单位球中的 `u`（`(h1HilbertENorm u).toReal ≤ 1`），
`|⟨f,u⟩| = |⟪repVec F, imgH u⟫| ≤ ‖repVec F‖ · ‖imgH u‖
= (F.eNorm).toReal · (h1HilbertENorm u).toReal ≤ (F.eNorm).toReal`，
再对 `hneg1HilbertENorm` 的定义集取上确界（`sSup_le`）。 -/
theorem hneg1HilbertENorm_le_eNorm {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    {F : Hneg1Rep n} (hF : IsHneg1Representation F Ω f) :
    hneg1HilbertENorm Ω f ≤ F.eNorm Ω := by
  obtain ⟨hF0, hFi, hpair⟩ := hF
  apply sSup_le
  rintro r ⟨u, hu, h1, rfl⟩
  have hrepr : f u = F.pairing Ω u := hpair u hu
  have hnorm : ‖imgH Ω ⟨u, hu⟩‖ = (h1HilbertENorm Ω u).toReal := norm_imgH _
  rw [hrepr, pairing_eq_inner_repVec (F := F) (hF0 := hF0) (hFi := hFi) ⟨u, hu⟩]
  calc ENNReal.ofReal |⟪repVec Ω F hF0 hFi, imgH Ω ⟨u, hu⟩⟫|
      ≤ ENNReal.ofReal (‖repVec Ω F hF0 hFi‖ * ‖imgH Ω ⟨u, hu⟩‖) :=
        ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _)
    _ = ENNReal.ofReal (‖repVec Ω F hF0 hFi‖ * (h1HilbertENorm Ω u).toReal) := by rw [hnorm]
    _ ≤ ENNReal.ofReal (‖repVec Ω F hF0 hFi‖ * 1) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = F.eNorm Ω := by
        rw [mul_one, ← eNorm_toReal_eq_norm_repVec F hF0 hFi]
        exact ENNReal.ofReal_toReal ENNReal.ofReal_ne_top



/-- `H^1_0(Ω) → ℓ²` 作为线性映射（`imgH` 的线性版本）。 -/
def imgHLin (Ω : Set (EuclideanSpace ℝ (Fin n))) : H1Submodule Ω →ₗ[ℝ] H1Hilb Ω where
  toFun := imgH Ω
  map_add' := imgH_add
  map_smul' := imgH_smul

/-- 若 `imgH p = imgH q`，则 `imgFun p = imgFun q`（逐坐标比较）。 -/
theorem imgH_eq_imgFun {p q : H1Submodule Ω} (h : imgH Ω p = imgH Ω q) :
    imgFun Ω p.1 p.2 = imgFun Ω q.1 q.2 := by
  refine Prod.ext ?_ ?_
  · rw [← imgH_apply_zero (p := p), ← imgH_apply_zero (p := q), h]
  · funext i
    rw [← imgH_apply_succ (p := p) i, ← imgH_apply_succ (p := q) i, h]

/-- `f ∈ H^{-1}` 在 `H^1_0` 的 ℓ² 像上良定义：若 `imgH p = imgH q`，则 `f p = f q`。

由 `imgH_eq_imgFun` 把 ℓ² 像的相等化为 `imgFun` 的相等，再用 `MemHneg1.congr_img`。 -/
theorem MemHneg1.congr_imgH {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f)
    {p q : H1Submodule Ω} (h : imgH Ω p = imgH Ω q) : f p.1 = f q.1 :=
  MemHneg1.congr_img hf p.2 q.2 (imgH_eq_imgFun h)

/-- 从像元素中选出的原像，其像等于该元素本身。 -/
theorem imgH_choose_spec (x : LinearMap.range (imgHLin Ω)) :
    imgH Ω (Classical.choose x.2) = x.1 :=
  Classical.choose_spec x.2

/-- `f` 在 `H^1_0` 的 ℓ² 像上诱导的线性泛函：`x = imgH p ↦ f p`。

良定义性由 `MemHneg1.congr_imgH` 保证；线性性由 `f` 在 `H^1_0` 上的可加性与齐次性
以及 `imgH` 的线性性得到。 -/
noncomputable def imgHFunctional (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) (hf : MemHneg1 Ω f) :
    LinearMap.range (imgHLin Ω) →ₗ[ℝ] ℝ where
  toFun x := f (Classical.choose x.2).1
  map_add' x y := by
    obtain ⟨p, hp⟩ := x.2
    obtain ⟨q, hq⟩ := y.2
    have hp' : imgH Ω p = x.1 := hp
    have hq' : imgH Ω q = y.1 := hq
    have hx : f (Classical.choose x.2).1 = f p.1 :=
      MemHneg1.congr_imgH hf (by rw [imgH_choose_spec x, hp'])
    have hy : f (Classical.choose y.2).1 = f q.1 :=
      MemHneg1.congr_imgH hf (by rw [imgH_choose_spec y, hq'])
    have hxy : f (Classical.choose (x + y).2).1 = f (p + q).1 := by
      apply MemHneg1.congr_imgH hf
      rw [imgH_choose_spec (x + y), imgH_add, hp', hq', Submodule.coe_add]
    rw [hxy, hx, hy]
    exact (MemHneg1.congr_img hf p.2 q.2) |> fun _ => hf.1 p.1 q.1 p.2 q.2
  map_smul' c x := by
    obtain ⟨p, hp⟩ := x.2
    have hp' : imgH Ω p = x.1 := hp
    have hx : f (Classical.choose x.2).1 = f p.1 :=
      MemHneg1.congr_imgH hf (by rw [imgH_choose_spec x, hp'])
    have hcx : f (Classical.choose (c • x).2).1 = f (c • p).1 := by
      apply MemHneg1.congr_imgH hf
      rw [imgH_choose_spec (c • x), imgH_smul, hp', Submodule.coe_smul]
    rw [hcx, hx]
    exact hf.2.1 c p.1 p.2

/-- `H^{-1}` 范数（内积范数版本）有限。

由下界方向 `hneg1HilbertENorm_le_eNorm` 与「`f` 存在表示」（`MemHneg1.exists_representation`）
得到：`hneg1HilbertENorm f ≤ F.eNorm < ⊤`。 -/
theorem hneg1HilbertENorm_ne_top {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hf : MemHneg1 Ω f) : hneg1HilbertENorm Ω f ≠ ⊤ := by
  obtain ⟨F, hF⟩ := MemHneg1.exists_representation hf
  have h1 : hneg1HilbertENorm Ω f ≤ F.eNorm Ω := hneg1HilbertENorm_le_eNorm hF
  have h2 : F.eNorm Ω ≠ ⊤ := by
    rw [Hneg1Rep.eNorm]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top h2 h1

/-- **单位球上的估计**：`|f p| ≤ (hneg1HilbertENorm f).toReal · ‖imgH p‖`。

`‖imgH p‖ ≤ 1` 时由 `hneg1HilbertENorm` 的定义（上确界）与 `toReal_mono` 直接得到；
一般情形对 `p` 乘以 `‖imgH p‖⁻¹` 归约（用 `f` 的齐次性与 `imgH_smul`）；
`imgH p = 0` 时由 `imgH_eq_imgFun` 得 `imgFun p = 0`，故 `f p = f 0 = 0`。 -/
theorem abs_apply_le_hneg1HilbertENorm {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f)
    (p : H1Submodule Ω) :
    |f p.1| ≤ (hneg1HilbertENorm Ω f).toReal * ‖imgH Ω p‖ := by
  classical
  by_cases hzero : imgH Ω p = 0
  · have himg : imgFun Ω p.1 p.2 = 0 := by
      have h1 : imgH Ω p = imgH Ω (0 : H1Submodule Ω) := by
        rw [hzero, imgH_zero]
      have h2 := imgH_eq_imgFun h1
      rw [h2]
      exact imgFun_zero Ω
    have hfp : f p.1 = 0 := by
      have h1 : f p.1 = f (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
        apply MemHneg1.congr_img hf p.2 (MemWkp0On.zero Ω)
        rw [himg]
        exact (imgFun_zero Ω).symm
      have h2 : f (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by
        have h := hf.2.1 (0 : ℝ) (0 : EuclideanSpace ℝ (Fin n) → ℝ) (MemWkp0On.zero Ω)
        simpa using h
      rw [h1, h2]
    rw [hfp, hzero, abs_zero, norm_zero, mul_zero]
  · have ht : 0 < ‖imgH Ω p‖ := by
      rw [norm_pos_iff]
      exact hzero
    set c : ℝ := ‖imgH Ω p‖⁻¹ with hc
    have hcne : c ≠ 0 := by
      rw [hc]
      exact inv_ne_zero (ne_of_gt ht)
    have hqnorm : ‖imgH Ω (c • p)‖ = 1 := by
      rw [imgH_smul, norm_smul]
      have h1 : ‖c‖ = ‖imgH Ω p‖⁻¹ := by
        rw [hc, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
      rw [h1]
      exact inv_mul_cancel₀ (ne_of_gt ht)
    have hsup : ENNReal.ofReal |f (c • p).1| ≤ hneg1HilbertENorm Ω f := by
      apply le_sSup
      refine ⟨(c • p).1, (c • p).2, ?_, rfl⟩
      rw [← norm_imgH (c • p), hqnorm]
    have hbound : |f (c • p).1| ≤ (hneg1HilbertENorm Ω f).toReal := by
      have h := ENNReal.toReal_mono (hneg1HilbertENorm_ne_top hf) hsup
      simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using h
    have hlin : f (c • p).1 = c * f p.1 := hf.2.1 c p.1 p.2
    have hval : f p.1 = c⁻¹ * f (c • p).1 := by
      rw [hlin, inv_mul_cancel_left₀ hcne]
    have hcinv : |c|⁻¹ = ‖imgH Ω p‖ := by
      rw [hc, abs_inv, abs_of_pos ht, inv_inv]
    calc |f p.1| = |c⁻¹ * f (c • p).1| := by rw [hval]
      _ = |c|⁻¹ * |f (c • p).1| := by rw [abs_mul, abs_inv]
      _ = ‖imgH Ω p‖ * |f (c • p).1| := by rw [hcinv]
      _ ≤ ‖imgH Ω p‖ * (hneg1HilbertENorm Ω f).toReal :=
          mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
      _ = (hneg1HilbertENorm Ω f).toReal * ‖imgH Ω p‖ := by ring

/-- `imgHFunctional` 的范数估计：`‖ψ x‖ ≤ (hneg1HilbertENorm f).toReal · ‖x‖`。 -/
theorem imgHFunctional_bound {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f)
    (x : LinearMap.range (imgHLin Ω)) :
    ‖imgHFunctional Ω f hf x‖ ≤ (hneg1HilbertENorm Ω f).toReal * ‖x‖ := by
  obtain ⟨p, hp⟩ := x.2
  have hp' : imgH Ω p = x.1 := hp
  have hψ : imgHFunctional Ω f hf x = f p.1 :=
    MemHneg1.congr_imgH hf (by rw [imgH_choose_spec x, hp'])
  rw [hψ, Real.norm_eq_abs]
  calc |f p.1| ≤ (hneg1HilbertENorm Ω f).toReal * ‖imgH Ω p‖ := abs_apply_le_hneg1HilbertENorm hf p
    _ = (hneg1HilbertENorm Ω f).toReal * ‖x‖ := by
        rw [hp']
        rfl



/-- 把 `H^1_0` 成员包装成子模元素（便于显式标注类型）。 -/
def h1SubMk (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemWkp0On 2 1 Ω u) : H1Submodule Ω :=
  ⟨u, hu⟩

/-- `imgHFunctional` 在像元素上的取值：`x = imgH p` 时 `ψ x = f p`。 -/
theorem imgHFunctional_apply {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f)
    {p : H1Submodule Ω} {x : LinearMap.range (imgHLin Ω)} (h : imgH Ω p = x.1) :
    imgHFunctional Ω f hf x = f p.1 := by
  show f (Classical.choose x.2).1 = f p.1
  apply MemHneg1.congr_imgH hf
  rw [imgH_choose_spec x, h]

/-! ### `V*` 值的总函数 `ospVStarRep`（`MemL2Hneg1Time` 的强可测性条件要用）

`MemL2Hneg1Time` 需要把「`t ↦ u'(t)` 作为 `V*` 值函数强可测」写进定义。但 bundled 的
`V* = H1ZeroSpace Ω →L[ℝ] ℝ` 在 `H1ZeroSpace.lean` 中才出现（`H1ZeroSpace` 依赖本文件），
故那里的总函数 `h1zVStarRep` 不能在本文件的定义里出现。本节用**同一个子模的另一种写法**
`LinearMap.range (imgHLin Ω)`（它与 `h1zSub Ω` 定义相等，见 `h1zSub_eq_imgHRange`）
造一个同构的总函数 `ospVStarRep`；`H1ZeroTriple.lean` 中证明它与 `h1zVStarRep`
逐点相等（`h1zVStarRep_eq_ospVStarRep`），从而可测性可以搬运。 -/

/-- **`V*`（像子模写法）**：`(LinearMap.range (imgHLin Ω)) →L[ℝ] ℝ`，与
`H1ZeroSpace Ω →L[ℝ] ℝ` 是同一个空间（`h1zSub` 与 `imgHLin` 的像定义相等）。 -/
abbrev H1ZeroVStar (Ω : Set (EuclideanSpace ℝ (Fin n))) : Type :=
  ↥(LinearMap.range (imgHLin Ω)) →L[ℝ] ℝ

/-- **`V*` 值的总函数（像子模写法）**：`MemHneg1` 时把 `imgHFunctional`（像上的
良定义线性泛函）按 `hneg1HilbertENorm` 打包成连续线性泛函，否则取 `0`。

与 `h1zVStarRep` 的唯一差别：后者用 `h1zSub` 的写法并多经过一个恒等搬运
`h1zToImgHRange`；两个子模定义相等，故两者是同一个 `V*` 元素。 -/
noncomputable def ospVStarRep (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (v : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : H1ZeroVStar Ω := by
  classical
  exact if h : MemHneg1 Ω v then
    LinearMap.mkContinuous (imgHFunctional Ω v h) (hneg1HilbertENorm Ω v).toReal
      (fun x => imgHFunctional_bound h x)
  else 0

/-- 属 `H^{-1}` 时 `ospVStarRep` 就是 `imgHFunctional` 的连续线性打包。 -/
theorem ospVStarRep_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : MemHneg1 Ω v) :
    ospVStarRep Ω v = LinearMap.mkContinuous (imgHFunctional Ω v hv)
      (hneg1HilbertENorm Ω v).toReal (fun x => imgHFunctional_bound hv x) := by
  classical
  rw [ospVStarRep, dite_eq_left hv]

/-- `ospVStarRep` 的求值公式。 -/
theorem ospVStarRep_apply {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : MemHneg1 Ω v)
    (x : ↥(LinearMap.range (imgHLin Ω))) :
    ospVStarRep Ω v x = imgHFunctional Ω v hv x := by
  rw [ospVStarRep_eq hv]
  rfl

/-- `ospVStarRep` 在 `imgH p` 上的取值就是 `H^{-1}`–`H^1_0` 配对 `v p.1`。 -/
theorem ospVStarRep_apply_imgH {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : MemHneg1 Ω v)
    (p : H1Submodule Ω) :
    ospVStarRep Ω v ⟨imgH Ω p, ⟨p, rfl⟩⟩ = v p.1 := by
  rw [ospVStarRep_apply hv]
  exact imgHFunctional_apply hv (x := ⟨imgH Ω p, ⟨p, rfl⟩⟩) (p := p) rfl

/-- 非 `H^{-1}` 元素的 `ospVStarRep` 是零泛函。 -/
theorem ospVStarRep_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : ¬ MemHneg1 Ω v) :
    ospVStarRep Ω v = 0 := by
  classical
  rw [ospVStarRep, dite_eq_right hv]

/-- **`ospVStarRep` 的算子范数界**：`‖ospVStarRep v‖_{V*} ≤ (hneg1HilbertENorm v).toReal`。 -/
theorem ospVStarRep_norm_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : MemHneg1 Ω v) :
    ‖ospVStarRep Ω v‖ ≤ (hneg1HilbertENorm Ω v).toReal := by
  rw [ospVStarRep_eq hv]
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg (fun x => ?_)
  change ‖imgHFunctional Ω v hv x‖ ≤ (hneg1HilbertENorm Ω v).toReal * ‖x‖
  exact imgHFunctional_bound hv x

/-- **定理 (ii) 的上界方向**：存在表示 `F` 使 `F.eNorm ≤ ‖f‖_{H^{-1}}`。

在 ℓ² 乘积 Hilbert 空间 `H1Hilb` 上做 Hahn–Banach + Fréchet–Riesz：

1. `imgHFunctional` 是像子模上的有界线性泛函，范数 `≤ (hneg1HilbertENorm f).toReal`；
2. `exists_extension_norm_eq` 把它保范扩张为 `φ : H1Hilb →L[ℝ] ℝ`；
3. `InnerProductSpace.toDual` 给出 `y` 使 `‖y‖ = ‖φ‖` 且 `φ x = ⟪y,x⟫`；
4. 取 `F = (y 0, y 1, …, y n)`，则 `repVec F = y`（`Lp.toLp_coeFn`），
   故 `(F.eNorm).toReal = ‖y‖ ≤ (hneg1HilbertENorm f).toReal`，从而
   `F.eNorm ≤ hneg1HilbertENorm f`（用 `ofReal_toReal` 与 `ofReal_toReal_le`）；
5. 并且 `F.pairing u = ⟪y, imgH u⟫ = φ (imgH u) = ψ (imgH u) = f u`
   （`u ∈ H^1_0`），即 `F` 是 `f` 的表示。 -/
theorem exists_representation_le_eNorm {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f) :
    ∃ F : Hneg1Rep n, IsHneg1Representation F Ω f ∧ F.eNorm Ω ≤ hneg1HilbertENorm Ω f := by
  classical
  set C : ℝ := (hneg1HilbertENorm Ω f).toReal with hC
  have hCnonneg : 0 ≤ C := ENNReal.toReal_nonneg
  have hbound : ∀ x : LinearMap.range (imgHLin Ω), ‖imgHFunctional Ω f hf x‖ ≤ C * ‖x‖ :=
    imgHFunctional_bound hf
  let ψ : LinearMap.range (imgHLin Ω) →L[ℝ] ℝ := (imgHFunctional Ω f hf).mkContinuous C hbound
  have hψapply : ∀ x, ψ x = imgHFunctional Ω f hf x := fun _ => rfl
  have hψnorm : ‖ψ‖ ≤ C := ContinuousLinearMap.opNorm_le_bound ψ hCnonneg hbound
  obtain ⟨φ, hφ, hφnorm⟩ := exists_extension_norm_eq (LinearMap.range (imgHLin Ω)) ψ
  set y : H1Hilb Ω := (InnerProductSpace.toDual ℝ (H1Hilb Ω)).symm φ with hy
  have hyapply : ∀ x : H1Hilb Ω, ⟪y, x⟫ = φ x := fun x => InnerProductSpace.toDual_symm_apply
  have hynorm : ‖y‖ = ‖φ‖ := (InnerProductSpace.toDual ℝ (H1Hilb Ω)).symm.norm_map φ
  have hyC : ‖y‖ ≤ C := by
    rw [hynorm, hφnorm]
    exact hψnorm
  set F : Hneg1Rep n :=
    { f0 := fun x => y 0 x, fi := fun i x => y i.succ x } with hF
  have hF0 : MemLp F.f0 2 (volume.restrict Ω) := Lp.memLp (y 0)
  have hFi : ∀ i, MemLp (F.fi i) 2 (volume.restrict Ω) := fun i => Lp.memLp (y i.succ)
  have himgF : repVec Ω F hF0 hFi = y := by
    apply PiLp.ext
    intro j
    refine Fin.cases ?_ ?_ j
    · rw [repVec_apply_zero]
      exact Lp.toLp_coeFn (y 0) (Lp.memLp (y 0))
    · intro i
      rw [repVec_apply_succ]
      exact Lp.toLp_coeFn (y i.succ) (Lp.memLp (y i.succ))
  have hpair : ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, MemWkp0On 2 1 Ω v →
      f v = F.pairing Ω v := by
    intro v hv
    let p : H1Submodule Ω := h1SubMk Ω v hv
    have hpv : p.1 = v := rfl
    have hmem : imgH Ω p ∈ LinearMap.range (imgHLin Ω) :=
      LinearMap.mem_range_self (imgHLin Ω) p
    have h2 : ⟪y, imgH Ω p⟫ = F.pairing Ω p.1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_succ]
      simp only [imgH_apply_zero, imgH_apply_succ, imgFun, inner_toLp_eq_integral]
      rfl
    have step2 : f p.1 = ψ ⟨imgH Ω p, hmem⟩ := by
      show f p.1 = imgHFunctional Ω f hf ⟨imgH Ω p, hmem⟩
      exact (imgHFunctional_apply hf rfl).symm
    have step3 : ψ ⟨imgH Ω p, hmem⟩ = φ (imgH Ω p) := (hφ _).symm
    have step4 : φ (imgH Ω p) = ⟪y, imgH Ω p⟫ := (hyapply _).symm
    calc f v = f p.1 := by rw [hpv]
      _ = ψ ⟨imgH Ω p, hmem⟩ := step2
      _ = φ (imgH Ω p) := step3
      _ = ⟪y, imgH Ω p⟫ := step4
      _ = F.pairing Ω p.1 := h2
      _ = F.pairing Ω v := by rw [hpv]
  have heNorm_toReal : (F.eNorm Ω).toReal = ‖y‖ := by
    rw [eNorm_toReal_eq_norm_repVec F hF0 hFi, himgF]
  refine ⟨F, ⟨hF0, hFi, hpair⟩, ?_⟩
  have hFne : F.eNorm Ω ≠ ⊤ := by
    rw [Hneg1Rep.eNorm]
    exact ENNReal.ofReal_ne_top
  calc F.eNorm Ω = ENNReal.ofReal (F.eNorm Ω).toReal := (ENNReal.ofReal_toReal hFne).symm
    _ ≤ ENNReal.ofReal C := by
        apply ENNReal.ofReal_le_ofReal
        rw [heNorm_toReal]
        exact hyC
    _ = ENNReal.ofReal (hneg1HilbertENorm Ω f).toReal := rfl
    _ ≤ hneg1HilbertENorm Ω f := ENNReal.ofReal_toReal_le

end ospHilbertInternal

/-- **刻画的范数公式**（`theorem:ch05-H-1刻画` (ii)）：

`‖f‖_{H^{-1}(U)} = inf { (∫_U Σ_{i=0}^n |f_i|²)^{\frac{1}{2}} :
 f = f₀ - Σ_i ∂_i f_i, f₀,…,fₙ ∈ L²(U) }`。

即 `H^{-1}` 范数是所有表示中 `(∫ Σ|f_i|²)^{\frac{1}{2}}` 的下确界；Riesz 表示给出的
那一组达到最小值。

**陈述修正（`TODO(statement fixed)`）**。原陈述左边写的是 `hneg1ENorm`，它用求和半范数
`wkpENorm 2 1 = Σ_{|α|≤1}‖D^αu‖_{L²}` 的单位球，而右边 `eNorm` 是 Hilbert 范数
`(Σ‖f_i‖²_{L²})^{\frac{1}{2}}`；两个范数只是等价而不相等，单位球不同、对偶范数也不同，
故等式对 `hneg1ENorm` 一般不成立。现改用与 Evans `definition:ch05-H-1范数` 一致的
内积范数版本 `hneg1HilbertENorm` 陈述本公式；`hneg1ENorm` 保留给时间依赖空间
`MemL2Hneg1Time`、`moreCalculus` 使用。

**证明路线（ℓ² 乘积空间上的 Hahn–Banach + Riesz）**。记
`H1Hilb = PiLp 2 (fun _ : Fin (n+1) => L²(Ω))`（ℓ² 乘积，Hilbert 空间），
`imgH : H¹₀(Ω) → H1Hilb` 为 `u ↦ (⟦u⟧, ⟦∂₁u⟧, …, ⟦∂ₙu⟧)`。核心是范数等式
`‖imgH p‖ = (h1HilbertENorm p).toReal`（`norm_imgH`），它把 `H^1_0` 的内积范数
识别为 ℓ² 范数；这正是原先用上积（`max`）范数做不到的一步。

* `≤`（`hneg1HilbertENorm_le_eNorm`）：对任一表示 `F`，由
  `F.pairing u = ⟪repVec F, imgH u⟫`（`pairing_eq_inner_repVec`）与
  `|⟪x,y⟫| ≤ ‖x‖·‖y‖` 得
  `|⟨f,u⟩| ≤ (F.eNorm).toReal · (h1HilbertENorm u).toReal ≤ (F.eNorm).toReal`，
  再对单位球取上确界（`sSup_le`）。
* `≥`（`exists_representation_le_eNorm`）：`f` 在 `imgH` 的像上诱导有界线性泛函
  `imgHFunctional`，其范数 `≤ (hneg1HilbertENorm f).toReal`（`imgHFunctional_bound`）；
  经 `exists_extension_norm_eq` 扩张为 `φ`，再由 `InnerProductSpace.toDual` 得 `y`
  使 `‖y‖ = ‖φ‖` 且 `φ x = ⟪y,x⟫`。取 `F = (y 0, y 1, …, y n)`，则 `repVec F = y`、
  `F.eNorm = ofReal ‖y‖ ≤ (hneg1HilbertENorm f).toReal`，且
  `F.pairing u = ⟪y, imgH u⟫ = φ (imgH u) = f u`，即 `F` 是 `f` 的表示。
* 两方向合并（`le_antisymm`）即得等式。 -/
theorem hneg1HilbertENorm_eq_iInf_representation {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f) :
    hneg1HilbertENorm Ω f =
      ⨅ (F : {F : Hneg1Rep n // IsHneg1Representation F Ω f}), F.1.eNorm Ω := by
  apply le_antisymm
  · exact le_iInf (fun F => hneg1HilbertENorm_le_eNorm F.2)
  · obtain ⟨F, hF, hle⟩ := exists_representation_le_eNorm hf
    calc ⨅ (F : {F : Hneg1Rep n // IsHneg1Representation F Ω f}), F.1.eNorm Ω
        ≤ (⟨F, hF⟩ : {F : Hneg1Rep n // IsHneg1Representation F Ω f}).1.eNorm Ω :=
          iInf_le _ _
      _ = F.eNorm Ω := rfl
      _ ≤ hneg1HilbertENorm Ω f := hle

end

/-- **`L²(U) ⊆ H^{-1}(U)`**（`theorem:ch05-H-1刻画` (iii)）：

Hölder 不等式给出 `|T_f(v)| ≤ ‖f‖_{L²} ‖v‖_{L²} ≤ ‖f‖_{L²} ‖v‖_{H^1_0}`，
故 `T_f = ofL2 Ω f` 是 `H^1_0(U)` 上的连续线性泛函。

线性性 (a)(b) 由 `integral_add`、`integral_const_mul` 与
`MemLp.integrable_mul`（Hölder 保证乘积可积）得到；连续性 (c) 由 Hölder 不等式
`|T_f(v)| ≤ ‖f‖_{L²} ‖v‖_{L²}` 与 `eLpNorm_le_wkpENorm`
（`‖v‖_{L²} ≤ ‖v‖_{H^1_0}`）得到，取 `C = ‖f‖_{L²}`。 -/
theorem memHneg1_of_memLp {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
    MemHneg1 Ω (ofL2 Ω f) := by
  classical
  refine ⟨?_, ?_, (eLpNorm f 2 (volume.restrict Ω)).toReal, ENNReal.toReal_nonneg, ?_⟩
  · -- (a) 可加性
    intro u v hu hv
    have huLp : MemLp u 2 (volume.restrict Ω) := MemWkpOn.memLp hu.toMemWkpOn
    have hvLp : MemLp v 2 (volume.restrict Ω) := MemWkpOn.memLp hv.toMemWkpOn
    have hi1 : Integrable (fun x => f x * u x) (volume.restrict Ω) := hf.integrable_mul huLp
    have hi2 : Integrable (fun x => f x * v x) (volume.restrict Ω) := hf.integrable_mul hvLp
    show (∫ x, f x * (u + v) x ∂(volume.restrict Ω))
        = (∫ x, f x * u x ∂(volume.restrict Ω)) + ∫ x, f x * v x ∂(volume.restrict Ω)
    rw [← integral_add hi1 hi2]
    congr 1
    funext x
    simp only [Pi.add_apply, mul_add]
  · -- (b) 齐次性
    intro c u hu
    show (∫ x, f x * (c • u) x ∂(volume.restrict Ω))
        = c * ∫ x, f x * u x ∂(volume.restrict Ω)
    rw [← integral_const_mul]
    congr 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · -- (c) 有界性（Hölder）
    intro u hu
    have huLp : MemLp u 2 (volume.restrict Ω) := MemWkpOn.memLp hu.toMemWkpOn
    have hH := norm_integral_mul_le_l2 hf huLp
    have hval : ofL2 Ω f u = ∫ x, f x * u x ∂(volume.restrict Ω) := rfl
    have hN : (eLpNorm u 2 (volume.restrict Ω)).toReal
        ≤ (wkpENorm 2 1 Ω u hu.toMemWkpOn).toReal :=
      ENNReal.toReal_mono (ne_of_lt (wkpENorm_lt_top hu.toMemWkpOn))
        (eLpNorm_le_wkpENorm hu.toMemWkpOn)
    calc |ofL2 Ω f u| = ‖∫ x, f x * u x ∂(volume.restrict Ω)‖ := by
          rw [hval, Real.norm_eq_abs]
      _ ≤ (eLpNorm f 2 (volume.restrict Ω)).toReal
            * (eLpNorm u 2 (volume.restrict Ω)).toReal := hH
      _ ≤ (eLpNorm f 2 (volume.restrict Ω)).toReal
            * (wkpENorm 2 1 Ω u hu.toMemWkpOn).toReal :=
          mul_le_mul_of_nonneg_left hN ENNReal.toReal_nonneg

/-- 嵌入 `L²(U) ↪ H^{-1}(U)` 是压缩的：`‖f‖_{H^{-1}} ≤ ‖f‖_{L²}`。

对单位球中的 `u`，Hölder 给 `|∫_U f u| ≤ ‖f‖_{L²}‖u‖_{L²} ≤ ‖f‖_{L²}‖u‖_{H^1_0} ≤ ‖f‖_{L²}`；
对 `hneg1ENorm` 的定义集取上确界（`sSup_le`），最后用 `ENNReal.ofReal_toReal`
（由 `hf : MemLp f 2` 得 `‖f‖_{L²} ≠ ⊤`）把 `ℝ` 值放回 `ℝ≥0∞`。 -/
theorem hneg1ENorm_ofL2_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
    hneg1ENorm Ω (ofL2 Ω f) ≤ eLpNorm f 2 (volume.restrict Ω) := by
  refine sSup_le ?_
  rintro r ⟨u, hu, hN, rfl⟩
  have huLp : MemLp u 2 (volume.restrict Ω) := MemWkpOn.memLp hu.toMemWkpOn
  have hH := norm_integral_mul_le_l2 hf huLp
  have hN' : (eLpNorm u 2 (volume.restrict Ω)).toReal ≤ 1 :=
    (ENNReal.toReal_mono (ne_of_lt (wkpENorm_lt_top hu.toMemWkpOn))
      (eLpNorm_le_wkpENorm hu.toMemWkpOn)).trans hN
  have hval : ofL2 Ω f u = ∫ x, f x * u x ∂(volume.restrict Ω) := rfl
  have hbound : |ofL2 Ω f u| ≤ (eLpNorm f 2 (volume.restrict Ω)).toReal := by
    calc |ofL2 Ω f u| = ‖∫ x, f x * u x ∂(volume.restrict Ω)‖ := by
          rw [hval, Real.norm_eq_abs]
      _ ≤ (eLpNorm f 2 (volume.restrict Ω)).toReal
            * (eLpNorm u 2 (volume.restrict Ω)).toReal := hH
      _ ≤ (eLpNorm f 2 (volume.restrict Ω)).toReal * 1 :=
          mul_le_mul_of_nonneg_left hN' ENNReal.toReal_nonneg
      _ = (eLpNorm f 2 (volume.restrict Ω)).toReal := mul_one _
  calc ENNReal.ofReal |ofL2 Ω f u|
      ≤ ENNReal.ofReal (eLpNorm f 2 (volume.restrict Ω)).toReal :=
        ENNReal.ofReal_le_ofReal hbound
    _ = eLpNorm f 2 (volume.restrict Ω) := ENNReal.ofReal_toReal hf.ne

/-! ## 二、含时间的空间 `L^p(0,T;X)`、`C([0,T];X)`、`W^{1,p}(0,T;X)` -/

section Time

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **`L^p(0,T;X)`**（`definition:ch05-Lp时间`）：

强可测且 `(∫_0^T ‖u(t)‖^p)^{1/p} < ∞`（`p = ∞` 时为 `ess sup`）的函数全体。
这里直接用 Bochner 空间 `MemLp`，区间取开区间 `(0,T)`。 -/
def MemLpTime (p : ℝ≥0∞) (T : ℝ) (u : ℝ → X) : Prop :=
  MemLp u p (volume.restrict (Set.Ioo 0 T))

/-- **`C([0,T];X)`**（`definition:ch05-C时间`）：`[0,T]` 上连续的 `X` 值函数。 -/
def MemCTime (T : ℝ) (u : ℝ → X) : Prop :=
  ContinuousOn u (Set.Icc 0 T)

/-- `C([0,T];X)` 的范数 `max_{0≤t≤T} ‖u(t)‖`（`definition:ch05-C时间`）。 -/
noncomputable def cTimeENorm (T : ℝ) (u : ℝ → X) : ℝ≥0∞ :=
  ⨆ (t : Set.Icc (0 : ℝ) T), ENNReal.ofReal ‖u t.1‖

/-- **时间弱导数**（`definition:ch05-时间弱导数`）：

`v` 是 `u` 的弱导数，若对一切实值检验函数 `φ ∈ C_c^∞(0,T)`，
`∫_0^T φ'(t) u(t) dt = -∫_0^T φ(t) v(t) dt`。

**关于检验函数支集的假设**（`TODO(statement fixed)`）。原定义只要求 `φ` 有紧支撑，
未要求支集落在 `(0,T)` 内。如此得到的谓词**不是** Evans 的弱导数：取 `u ≡ c ≠ 0`、
`v ≡ 0` 与 `T > 0`，则对任意检验函数
`∫_0^T φ'(t)·c dt = c(φ(T) - φ(0))`；只要 `φ(0) ≠ 0` 它就不为零，于是**非零常函数
会被判为没有弱导数**，而 `W^{1,p}(0,T;X)` 显然应含非零常函数（常数属于
`W^{1,p}` 且弱导数为 `0`）。Evans 的检验函数空间是 `C_c^∞(0,T)`，即支集落在开区间内；
故此处补上条件 `Function.support φ ⊆ Set.Ioo 0 T`。

这不是弱化结论，而是把谓词修正为 Evans 的定义：修正后弱导数为 `0` 的 `L¹` 函数
恰好是「几乎处处常数」（`otherSpaces.osp_ae_eq_const_of_hasWeakDerivTime_zero`，
一维 Bochner 值 du Bois-Reymond 引理）。原表述下该结论不成立。 -/
def HasWeakDerivTime (T : ℝ) (u v : ℝ → X) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
    Function.support φ ⊆ Set.Ioo 0 T →
    (∫ t in Set.Ioo 0 T, (deriv φ t) • u t) = -(∫ t in Set.Ioo 0 T, φ t • v t)

/-- 弱导数定义中的分部积分式（单独取出使用）。 -/
theorem HasWeakDerivTime.integral_eq_neg {T : ℝ} {u v : ℝ → X}
    (h : HasWeakDerivTime T u v) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hc : HasCompactSupport φ)
    (hsupp : Function.support φ ⊆ Set.Ioo 0 T) :
    (∫ t in Set.Ioo 0 T, (deriv φ t) • u t) = -(∫ t in Set.Ioo 0 T, φ t • v t) :=
  h φ hφ hc hsupp

/-- **`W^{1,p}(0,T;X)`**（`definition:ch05-W1p时间`）：`u ∈ L^p(0,T;X)`，
且其弱导数存在并属于 `L^p(0,T;X)`。 -/
def MemW1pTime (p : ℝ≥0∞) (T : ℝ) (u : ℝ → X) : Prop :=
  MemLpTime p T u ∧ ∃ v : ℝ → X, HasWeakDerivTime T u v ∧ MemLpTime p T v

/-- `W^{1,p}(0,T;X) ⊆ L^p(0,T;X)`。 -/
theorem MemW1pTime.toMemLpTime {p : ℝ≥0∞} {T : ℝ} {u : ℝ → X}
    (h : MemW1pTime p T u) : MemLpTime p T u :=
  h.1

/-- `W^{1,p}(0,T;X)` 的元素有属于 `L^p` 的弱导数。 -/
theorem MemW1pTime.exists_weakDeriv {p : ℝ≥0∞} {T : ℝ} {u : ℝ → X}
    (h : MemW1pTime p T u) :
    ∃ v : ℝ → X, HasWeakDerivTime T u v ∧ MemLpTime p T v :=
  h.2

/-- `W^{1,p}(0,T;X)` 的范数，`1 ≤ p < ∞` 情形（`definition:ch05-W1p时间` (i)）：

`‖u‖_{W^{1,p}} = (∫_0^T ‖u(t)‖^p + ‖u'(t)‖^p dt)^{1/p}`。 -/
noncomputable def w1pTimeNorm (p : ℝ) (T : ℝ) (u v : ℝ → X) : ℝ :=
  (∫ t in Set.Ioo 0 T, ((‖u t‖ : ℝ) ^ p + (‖v t‖ : ℝ) ^ p)) ^ (1 / p)

omit [NormedSpace ℝ X] in
/-- `W^{1,p}(0,T;X)` 的范数非负。 -/
theorem w1pTimeNorm_nonneg (p : ℝ) (T : ℝ) (u v : ℝ → X) :
    0 ≤ w1pTimeNorm p T u v := by
  have h : (0 : ℝ) ≤ ∫ t in Set.Ioo 0 T, ((‖u t‖ : ℝ) ^ p + (‖v t‖ : ℝ) ^ p) := by
    apply integral_nonneg
    intro t
    exact add_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (norm_nonneg _) p)
  exact Real.rpow_nonneg h (1 / p)

/-- `W^{1,p}(0,T;X)` 在 `p = ∞` 时的范数（`definition:ch05-W1p时间` (i)）：

`‖u‖_{W^{1,∞}} = ess sup_{0≤t≤T} (‖u(t)‖ + ‖u'(t)‖)`。 -/
noncomputable def w1pTimeESSupNorm (T : ℝ) (u v : ℝ → X) : ℝ≥0∞ :=
  eLpNorm (fun t => (‖u t‖ : ℝ) + (‖v t‖ : ℝ)) ∞ (volume.restrict (Set.Ioo 0 T))

/-- `H^1(0,T;X) = W^{1,2}(0,T;X)`（`definition:ch05-W1p时间` (ii)）。 -/
def MemH1Time (T : ℝ) (u : ℝ → X) : Prop :=
  MemW1pTime 2 T u


section

open Filter

/-! ### 一维 Bochner 值的 du Bois-Reymond 引理

这是 `theorem:ch05-抽象微积分` 证明的第 3 步，也是「弱导数为零 `⟹` 几乎处处常数」这一
独立可复用的结论。证明路线（Evans §5.9.2 定理 2 证明的标准变分法基本引理）：

1. **变分法基本引理（Bochner 值，局部化形式）**：若 `g` 对一切支集落在开集 `s` 内的
   光滑紧支撑函数的积分为零，则 `g =ᵐ 0` 于 `s`。证明用磨光：任取磨光核 `η`，
   由假设得 `g` 与 `η` 的平移的积分为零，即 `∫ η(t) • g(x - t) dt = 0`（变量替换
   `integral_sub_left_eq_self`）；另一方面
   `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable` 表明该磨光在
   `ε → 0` 时 a.e. 收敛到 `g`。对 `x ∈ s` 取 `ε` 充分小使平移后的核的支集落在 `s` 内，
   即得 `g x = 0`。
2. **原函数**：`C^∞` 紧支撑且支集在 `(0,T)` 内、积分为零的函数 `h`，其原函数
   `F t = ∫_0^t h` 仍属于 `C_c^∞(0,T)` 且 `F' = h`（`contDiff_infty_iff_deriv`
   与 `intervalIntegral.integral_hasDerivAt_of_tendsto_ae_right`）。
3. **du Bois-Reymond**：设 `∫_0^T φ' • g = 0` 对一切 `φ ∈ C_c^∞(0,T)`。取定归一化
   `ψ ∈ C_c^∞(0,T)`（`∫ ψ = 1`），对任意 `η ∈ C_c^∞(0,T)` 令
   `φ = (η - (∫η)ψ)` 的原函数，则 `φ ∈ C_c^∞(0,T)` 且 `φ' = η - (∫η)ψ`，代入得
   `∫ η • g = (∫ η) • c`，其中 `c = ∫ ψ • g`。于是 `g - c` 满足第 1 条的基本引理
   （其零延拓在 `(0,T)` 外局部可积），故 `g =ᵐ c`。 -/

/-- 平移反射保持 `C^∞`。 -/
theorem osp_contDiff_comp_sub {φ : ℝ → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (x : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => φ (x - y)) :=
  hφ.comp (contDiff_const.sub contDiff_id)

/-- 平移反射保持紧支撑。 -/
theorem osp_hasCompactSupport_comp_sub {φ : ℝ → ℝ} (h : HasCompactSupport φ) (x : ℝ) :
    HasCompactSupport (fun y => φ (x - y)) :=
  h.comp_homeomorph ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft x))

/-- 紧支撑连续函数的界（取 `max C 0` 保证非负）。 -/
theorem osp_exists_bound_of_hasCompactSupport {η : ℝ → ℝ} (hc : HasCompactSupport η)
    (hcont : Continuous η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖η x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hcont
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

/-- **磨光核平移的积分恒为零**：若 `g` 对一切支集在 `s` 内的试验函数的积分为零，
则 `g` 与任一磨光核的平移的积分也为零。 -/
theorem osp_integral_normed_smul_shift_eq_zero {g : ℝ → X} {s : Set ℝ}
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ → tsupport φ ⊆ s →
      ∫ x, φ x • g x = 0)
    (η : ContDiffBump (0 : ℝ)) {x : ℝ}
    (hx : tsupport (fun y => η.normed volume (x - y)) ⊆ s) :
    ∫ t, η.normed volume t • g (x - t) = 0 := by
  have h0 : ∫ y, η.normed volume (x - y) • g y = 0 :=
    h _ (osp_contDiff_comp_sub (η.contDiff_normed (μ := volume) (n := ⊤)) x)
      (osp_hasCompactSupport_comp_sub (η.hasCompactSupport_normed (μ := volume)) x) hx
  have h1 : ∫ t, η.normed volume (x - t) • g t = ∫ y, η.normed volume y • g (x - y) := by
    have h2 := integral_sub_left_eq_self (fun z => η.normed volume z • g (x - z)) volume x
    simpa using h2
  rw [← h1]
  exact h0

section
variable [CompleteSpace X]

/-- **Bochner 值变分法基本引理（局部化形式）**：若 `g` 对一切支集落在开集 `s` 内的
光滑紧支撑函数的积分为零，则 `g` 在 `s` 上几乎处处为零。 -/
theorem osp_ae_eq_zero_of_forall_integral_smul_eq_zero {g : ℝ → X} {s : Set ℝ}
    (hs : IsOpen s) (hg : LocallyIntegrable g volume)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ → tsupport φ ⊆ s →
      ∫ x, φ x • g x = 0) :
    g =ᵐ[volume.restrict s] 0 := by
  classical
  let η : ℕ → ContDiffBump (0 : ℝ) := fun m =>
    ContDiffBump.mk (1 / (2 * ((m : ℝ) + 1))) (1 / ((m : ℝ) + 1)) (by positivity) (by
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      field_simp
      linarith)
  have hrOut : Tendsto (fun m => (η m).rOut) atTop (𝓝 0) := by
    simpa [η] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hratio : ∀ᶠ m in atTop, (η m).rOut ≤ 2 * (η m).rIn := by
    filter_upwards with m
    simp only [η]
    have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    field_simp
    norm_num
  have hconv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := volume) (φ := η) (l := atTop) (K := 2) hrOut hratio hg
  show ∀ᵐ x ∂(volume.restrict s), g x = 0
  rw [ae_restrict_iff' hs.measurableSet]
  filter_upwards [hconv] with x hx hxs
  obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hs x hxs
  have hev : ∀ᶠ m in atTop,
      (MeasureTheory.convolution ((η m).normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume) x
        = 0 := by
    filter_upwards [hrOut.eventually (Iio_mem_nhds hδpos)] with m hm
    have hts : tsupport (fun y => (η m).normed volume (x - y)) ⊆ s := by
      refine subset_trans ?_ hδsub
      refine subset_trans ?_ (Metric.closedBall_subset_ball hm)
      apply closure_minimal _ Metric.isClosed_closedBall
      intro y hy
      have hy' : x - y ∈ Function.support ((η m).normed volume) := hy
      rw [(η m).support_normed_eq] at hy'
      rw [Metric.mem_ball, dist_zero_right] at hy'
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact hy'.le
    have h0 := osp_integral_normed_smul_shift_eq_zero h (η m) hts
    simpa [MeasureTheory.convolution, ContinuousLinearMap.lsmul_apply] using h0
  have hlim : Tendsto
      (fun m => (MeasureTheory.convolution ((η m).normed volume) g
        (ContinuousLinearMap.lsmul ℝ ℝ) volume) x) atTop (𝓝 0) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hev] with m hm using hm.symm
  exact tendsto_nhds_unique hx hlim

/-- **`C^∞` 紧支撑原函数**：若 `h` 是 `C^∞` 紧支撑函数，支集在 `(0,T)` 内且积分为 `0`，
则其原函数 `F t = ∫_0^t h` 仍属于 `C_c^∞(0,T)`，且 `F' = h`。 -/
theorem osp_exists_testFunction_deriv {T : ℝ} (hT : 0 < T) {h : ℝ → ℝ}
    (hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) h) (_hc : HasCompactSupport h)
    (hsub : Function.support h ⊆ Set.Ioo 0 T) (hint : ∫ x, h x = 0) :
    ∃ F : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) F ∧ HasCompactSupport F ∧
      Function.support F ⊆ Set.Ioo 0 T ∧ deriv F = h := by
  classical
  have hcont : Continuous h := hcd.continuous
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u => ∫ τ in (0 : ℝ)..u, h τ) (h t) t := by
    intro t
    exact intervalIntegral.integral_hasDerivAt_of_tendsto_ae_right
      (hcont.intervalIntegrable (μ := volume) 0 t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
      (hcont.continuousAt.tendsto.mono_left inf_le_left)
  have hzero_of_notMem : ∀ τ : ℝ, τ ∉ Set.Ioo 0 T → h τ = 0 := by
    intro τ hτ
    by_contra hne
    exact hτ (hsub (Function.mem_support.mpr hne))
  have hleft : ∀ t : ℝ, t ≤ 0 → (∫ τ in (0 : ℝ)..t, h τ) = 0 := by
    intro t ht
    rw [intervalIntegral.integral_of_ge ht]
    have hc0 : ∫ τ in Set.Ioc t 0, h τ = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ)) ?_]
      · simp
      · intro τ hτ
        exact hzero_of_notMem τ (fun hmem => absurd hmem.1 (not_lt.mpr hτ.2))
    rw [hc0, neg_zero]
  have hint0 : ∫ τ in (0 : ℝ)..T, h τ = 0 := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    rw [← integral_indicator measurableSet_Ioo, Set.indicator_eq_self.mpr hsub]
    exact hint
  have hright : ∀ t : ℝ, T ≤ t → (∫ τ in (0 : ℝ)..t, h τ) = 0 := by
    intro t ht
    have h1 : ∫ τ in Set.Ioc T t, h τ = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ)) ?_]
      · simp
      · intro τ hτ
        exact hzero_of_notMem τ (fun hmem => absurd hτ.1 (not_lt.mpr (le_of_lt hmem.2)))
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 T) (hcont.intervalIntegrable (μ := volume) T t)
    rw [← hadd, hint0]
    rw [intervalIntegral.integral_of_le ht, h1, add_zero]
  have hsupp : Function.support (fun t => ∫ τ in (0 : ℝ)..t, h τ) ⊆ Set.Ioo 0 T := by
    intro t ht
    rw [Function.mem_support] at ht
    refine ⟨?_, ?_⟩
    · by_contra hneg
      exact ht (hleft t (le_of_not_gt hneg))
    · by_contra hgt
      exact ht (hright t (le_of_not_gt hgt))
  refine ⟨fun t => ∫ τ in (0 : ℝ)..t, h τ, ?_, ?_, hsupp, ?_⟩
  · rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hderiv t).differentiableAt, ?_⟩
    have hd : deriv (fun t => ∫ τ in (0 : ℝ)..t, h τ) = h := funext fun t => (hderiv t).deriv
    rw [hd]
    exact hcd
  · refine HasCompactSupport.intro (K := Set.Icc (0 : ℝ) T) isCompact_Icc ?_
    intro x hx
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · exact hleft x hx.le
    · exact hright x hx.le
  · funext t
    exact (hderiv t).deriv

/-- **一维 Bochner 值的 du Bois-Reymond 引理**：若 `g ∈ L¹(0,T;X)` 且
`∫_0^T φ'(t) • g(t) dt = 0` 对一切试验函数 `φ ∈ C_c^∞(0,T)` 成立，
则 `g` 在 `(0,T)` 上几乎处处等于某个常数。 -/
theorem osp_ae_eq_const_of_forall_integral_deriv_smul_eq_zero {T : ℝ} (hT : 0 < T)
    {g : ℝ → X} (hg : Integrable g (volume.restrict (Set.Ioo 0 T)))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      Function.support φ ⊆ Set.Ioo 0 T →
      (∫ t in Set.Ioo 0 T, deriv φ t • g t) = 0) :
    ∃ c : X, g =ᵐ[volume.restrict (Set.Ioo 0 T)] (fun _ => c) := by
  classical
  -- 归一化 bump，支集在 `(0,T)` 内
  let ψ : ContDiffBump (T / 2) := ContDiffBump.mk (T / 8) (T / 4) (by linarith) (by linarith)
  let Ψ : ℝ → ℝ := ψ.normed volume
  have hΨcd : ContDiff ℝ (↑(⊤ : ℕ∞)) Ψ := ψ.contDiff_normed (μ := volume) (n := ⊤)
  have hΨc : HasCompactSupport Ψ := ψ.hasCompactSupport_normed (μ := volume)
  have hΨsupp : Function.support Ψ ⊆ Set.Ioo 0 T := by
    intro x hx
    have hx' : x ∈ Metric.ball (T / 2) (T / 4) := by
      rw [← ψ.support_normed_eq (μ := volume)]
      exact hx
    rw [Metric.mem_ball, Real.dist_eq] at hx'
    obtain ⟨h1, h2⟩ := abs_lt.mp hx'
    constructor <;> linarith
  have hΨint : ∫ x, Ψ x = 1 := ψ.integral_normed (μ := volume)
  obtain ⟨CΨ, hCΨnn, hCΨ⟩ := osp_exists_bound_of_hasCompactSupport hΨc hΨcd.continuous
  set c : X := ∫ t in Set.Ioo 0 T, Ψ t • g t with hc
  -- 关键恒等式：对一切试验函数 `η`，`∫ η • g = (∫ η) • c`
  have hkey : ∀ η : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) η → HasCompactSupport η →
      Function.support η ⊆ Set.Ioo 0 T →
      (∫ t in Set.Ioo 0 T, η t • g t) = (∫ t in Set.Ioo 0 T, η t) • c := by
    intro η hηcd hηc hηsupp
    set a : ℝ := ∫ t in Set.Ioo 0 T, η t with ha
    have hηint : ∫ x, η x = a := by
      rw [ha, ← integral_indicator measurableSet_Ioo, Set.indicator_eq_self.mpr hηsupp]
    obtain ⟨Cη, hCηnn, hCη⟩ := osp_exists_bound_of_hasCompactSupport hηc hηcd.continuous
    have hMemLpη : MemLp η ∞ (volume.restrict (Set.Ioo 0 T)) :=
      memLp_top_of_bound hηcd.continuous.aestronglyMeasurable Cη (Eventually.of_forall hCη)
    have hMemLpΨ : MemLp Ψ ∞ (volume.restrict (Set.Ioo 0 T)) :=
      memLp_top_of_bound hΨcd.continuous.aestronglyMeasurable CΨ (Eventually.of_forall hCΨ)
    have hηg : Integrable (fun t => η t • g t) (volume.restrict (Set.Ioo 0 T)) :=
      Integrable.smul_of_top_right hg hMemLpη
    -- `hh = η - a • Ψ` 是积分为零的试验函数，其原函数 `F` 满足 `F' = hh`
    set hh : ℝ → ℝ := η - a • Ψ with hhdef
    have hhcd : ContDiff ℝ (↑(⊤ : ℕ∞)) hh := hηcd.sub (hΨcd.const_smul a)
    have hhsupp : Function.support hh ⊆ Set.Ioo 0 T := by
      intro x hx
      by_contra hx'
      apply hx
      have h1 : η x = 0 := by
        by_contra h
        exact hx' (hηsupp (Function.mem_support.mpr h))
      have h2 : Ψ x = 0 := by
        by_contra h
        exact hx' (hΨsupp (Function.mem_support.mpr h))
      simp only [hhdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, h2, mul_zero, sub_zero]
    have hhc : HasCompactSupport hh := hηc.sub (hΨc.smul_left (f := fun _ : ℝ => a))
    have hηintble : Integrable η volume := hηcd.continuous.integrable_of_hasCompactSupport hηc
    have hΨintble : Integrable Ψ volume := hΨcd.continuous.integrable_of_hasCompactSupport hΨc
    have ha_intble : Integrable (fun x => a • Ψ x) volume := by
      have h := hΨintble.smul_const a
      simpa [smul_eq_mul, mul_comm] using h
    have hhint : ∫ x, hh x = 0 := by
      have hsub : (fun x => hh x) = fun x => η x - a • Ψ x := by
        funext x
        rw [hhdef]
        rfl
      have h2 : ∫ x, a • Ψ x = a • ∫ x, Ψ x := integral_smul a Ψ
      rw [hsub, integral_sub hηintble ha_intble, h2, hηint, hΨint, smul_eq_mul, mul_one]
      exact sub_self a
    obtain ⟨F, hFcd, hFc, hFsupp, hFderiv⟩ :=
      osp_exists_testFunction_deriv hT hhcd hhc hhsupp hhint
    have h0 : (∫ t in Set.Ioo 0 T, deriv F t • g t) = 0 := h F hFcd hFc hFsupp
    rw [hFderiv] at h0
    have hfun : (fun t => hh t • g t) = fun t => η t • g t - (a • Ψ t) • g t := by
      funext t
      simp only [hhdef, Pi.sub_apply, Pi.smul_apply, sub_smul]
    have hInt2 : Integrable (fun t => (a • Ψ t) • g t) (volume.restrict (Set.Ioo 0 T)) := by
      have heq : (fun t => (a • Ψ t) • g t) = a • (fun t => Ψ t • g t) := by
        funext t
        simp only [Pi.smul_apply]
        exact smul_assoc a (Ψ t) (g t)
      rw [heq]
      exact (Integrable.smul_of_top_right hg hMemLpΨ).smul a
    have hsplit : (∫ t in Set.Ioo 0 T, hh t • g t) =
        (∫ t in Set.Ioo 0 T, η t • g t) - a • (∫ t in Set.Ioo 0 T, Ψ t • g t) := by
      rw [hfun, integral_sub hηg hInt2]
      congr 1
      rw [show (fun t => (a • Ψ t) • g t) = a • (fun t => Ψ t • g t) from by
        funext t
        simp only [Pi.smul_apply]
        exact smul_assoc a (Ψ t) (g t)]
      rw [show (a • (fun t => Ψ t • g t)) = fun t => a • (Ψ t • g t) from rfl, integral_smul]
    rw [hsplit] at h0
    rw [hc]
    exact sub_eq_zero.mp h0
  -- 第 1 条基本引理：`g - c` 的零延拓满足假设
  have hg' : Integrable (fun t => g t - c) (volume.restrict (Set.Ioo 0 T)) :=
    hg.sub (integrable_const c)
  have hfund : ∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 T →
      ∫ x, φ x • (Set.Ioo 0 T).indicator (fun t => g t - c) x = 0 := by
    intro φ hφcd hφc hφts
    have hφsupp : Function.support φ ⊆ Set.Ioo 0 T := subset_trans (subset_tsupport φ) hφts
    obtain ⟨Cφ, hCφnn, hCφ⟩ := osp_exists_bound_of_hasCompactSupport hφc hφcd.continuous
    have hMemLpφ : MemLp φ ∞ (volume.restrict (Set.Ioo 0 T)) :=
      memLp_top_of_bound hφcd.continuous.aestronglyMeasurable Cφ (Eventually.of_forall hCφ)
    have hφint : Integrable (fun t => φ t • g t) (volume.restrict (Set.Ioo 0 T)) :=
      Integrable.smul_of_top_right hg hMemLpφ
    have hstep : ∫ x, φ x • (Set.Ioo 0 T).indicator (fun t => g t - c) x
        = ∫ t in Set.Ioo 0 T, φ t • (g t - c) := by
      rw [← integral_indicator measurableSet_Ioo]
      congr 1
      funext x
      by_cases hx : x ∈ Set.Ioo 0 T
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      · have hφ0 : φ x = 0 := by
          by_contra h
          exact hx (hφsupp (Function.mem_support.mpr h))
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, hφ0, zero_smul]
    rw [hstep]
    have h1 : (fun t => φ t • (g t - c)) = fun t => φ t • g t - φ t • c := by
      funext t
      rw [smul_sub]
    rw [h1]
    have hIntc : Integrable (fun t => φ t • c) (volume.restrict (Set.Ioo 0 T)) :=
      Integrable.smul_of_top_right (integrable_const c) hMemLpφ
    rw [integral_sub hφint hIntc, integral_smul_const, hkey φ hφcd hφc hφsupp]
    exact sub_self _
  have hLI : LocallyIntegrable
      (fun x => (Set.Ioo 0 T).indicator (fun t => g t - c) x) volume :=
    (IntegrableOn.integrable_indicator (s := Set.Ioo 0 T) hg' measurableSet_Ioo).locallyIntegrable
  have hzero := osp_ae_eq_zero_of_forall_integral_smul_eq_zero isOpen_Ioo hLI hfund
  refine ⟨c, ?_⟩
  show ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), g t = c
  have hzero' : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (Set.Ioo 0 T).indicator (fun t => g t - c) t = 0 := hzero
  rw [ae_restrict_iff' measurableSet_Ioo] at hzero' ⊢
  filter_upwards [hzero'] with t ht hts
  have h1 := ht hts
  rw [Set.indicator_of_mem hts, sub_eq_zero] at h1
  exact h1

/-- **弱导数为零 `⟹` 几乎处处常数**（`abstractCalculus` 第 4 步使用的形式）。 -/
theorem osp_ae_eq_const_of_hasWeakDerivTime_zero {T : ℝ} (hT : 0 < T) {g : ℝ → X}
    (hg : Integrable g (volume.restrict (Set.Ioo 0 T)))
    (h : HasWeakDerivTime T g 0) :
    ∃ c : X, g =ᵐ[volume.restrict (Set.Ioo 0 T)] (fun _ => c) := by
  refine osp_ae_eq_const_of_forall_integral_deriv_smul_eq_zero hT hg ?_
  intro φ hφcd hφc hφsupp
  have h0 := h φ hφcd hφc hφsupp
  simpa using h0

/-! ### 第 2 步：Bochner 值的绝对连续微积分 -/

/-- **可积函数的原函数绝对连续（Bochner 值版）**。

Mathlib 的 `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral` 只对
`f : ℝ → ℝ` 陈述；这里对任意实 Banach 空间值函数逐字推广：若 `f` 在 `a..b` 上区间可积、
`c ∈ uIcc a b`，则 `x ↦ ∫_c^x f` 在 `uIcc a b` 上绝对连续。证明与标量版逐步对应，只把
`Real.dist_eq`、`abs_intervalIntegral_eq`、`abs_integral_le_integral_abs` 分别换成
`dist_eq_norm`、`norm_intervalIntegral_eq`、`norm_integral_le_integral_norm`；
`const_of_ae_hasDerivAt_zero` 本身已对任意 `NormedAddCommGroup` 值成立。 -/
theorem osp_absolutelyContinuousOnInterval_intervalIntegral {f : ℝ → X} {a b c : ℝ} (h : IntervalIntegrable f volume a b)
    (hc : c ∈ Set.uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ v in c..x, f v) a b := by
  classical
  let s := fun E : ℕ × (ℕ → ℝ × ℝ) => ⋃ i ∈ Finset.range E.1, Set.uIoc (E.2 i).1 (E.2 i).2
  have h1 : Tendsto (fun i => ∫⁻ (x : ℝ) in s i, ‖f x‖ₑ ∂volume.restrict (Set.uIoc a b))
      (AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b)) (𝓝 0) :=
    tendsto_setLIntegral_zero
      (ne_of_lt <| intervalIntegrable_iff.mp h |>.hasFiniteIntegral)
      (AbsolutelyContinuousOnInterval.tendsto_volume_restrict_totalLengthFilter_disjWithin_nhds_zero _ _)
  have h2 := ENNReal.toReal_zero ▸ (ENNReal.continuousAt_toReal (by simp)).tendsto.comp h1
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards with (n, I)
    exact Finset.sum_nonneg (fun _ _ => dist_nonneg)
  simp only [Function.comp_apply, s]
  have hmem : ∀ᶠ (E : ℕ × (ℕ → ℝ × ℝ)) in
      AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b),
      E ∈ AbsolutelyContinuousOnInterval.disjWithin a b :=
    eventually_inf_principal.mpr (by simp)
  filter_upwards [hmem] with (n, I) hnI
  obtain ⟨hnI1, hnI2⟩ := Set.mem_ofPred_eq ▸ hnI
  change ∑ x ∈ Finset.range n, dist (∫ v in c..(I x).1, f v) (∫ v in c..(I x).2, f v) ≤
    (∫⁻ (x : ℝ) in ⋃ i ∈ Finset.range n, Set.uIoc (I i).1 (I i).2,
      ‖f x‖ₑ ∂volume.restrict (Set.uIoc a b)).toReal
  rw [← integral_norm_eq_lintegral_eNorm (h.aestronglyMeasurable_restrict_uIoc.restrict),
    integral_biUnion_finset _ (by simp +contextual [Set.uIoc]) hnI2]
  · refine Finset.sum_le_sum (fun i hi => ?_)
    rw [dist_eq_norm,
      intervalIntegral.integral_interval_sub_left
        (by apply IntervalIntegrable.mono_set' h; grind [Set.uIoc, Set.uIcc])
        (by apply IntervalIntegrable.mono_set' h; grind [Set.uIoc, Set.uIcc]),
      Measure.restrict_restrict_of_subset
        (AbsolutelyContinuousOnInterval.uIoc_subset_of_mem_disjWithin hnI (Finset.mem_range.mp hi)),
      intervalIntegral.integral_symm, norm_neg,
      intervalIntegral.norm_intervalIntegral_eq]
    exact norm_integral_le_integral_norm _
  · intro i hi
    unfold IntegrableOn
    have h_subset :=
      AbsolutelyContinuousOnInterval.uIoc_subset_of_mem_disjWithin hnI (Finset.mem_range.mp hi)
    rw [Measure.restrict_restrict_of_subset h_subset]
    exact IntegrableOn.mono_set h.def'.norm h_subset |>.integrable

/-- **微积分基本定理（Bochner 值版，给定 a.e. 导数）**。

若 `f : ℝ → X` 在 `uIcc a b` 上绝对连续，`f'` 在 `a..b` 上区间可积，且
`f` 在 `uIcc a b` 上几乎处处以 `f' x` 为导数，则 `∫_a^b f' = f b - f a`。

证明照搬 Mathlib 标量版 `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` 的结构：
令 `g = f - ∫_a^· f'`，则 `g` 绝对连续（用到上一条 Bochner 值原函数引理），且由
`IntervalIntegrable.ae_hasDerivAt_integral` 与假设知 `g' = 0` a.e.，故由
`AbsolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero`（该引理已对任意
NormedAddCommGroup 值成立）得 `g` 为常数，比较端点即得结论。

与标量版相比多带了 `f'` 参数：这样可以避免另证「绝对连续函数 a.e. 可微」的
Bochner 值推广（标量版的 `AbsolutelyContinuousOnInterval.ae_differentiableAt` 只对
`ℝ → ℝ` 陈述）。在 `osp_hasWeakDerivTime_intervalIntegral` 中取
`f' = deriv φ • w + φ • v` 即可。 -/
theorem osp_integral_deriv_eq_sub [CompleteSpace X] {f f' : ℝ → X} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hfi : IntervalIntegrable f' volume a b)
    (hderiv : ∀ᵐ x, x ∈ Set.uIcc a b → HasDerivAt f (f' x) x) :
    ∫ x in a..b, f' x = f b - f a := by
  have hg : AbsolutelyContinuousOnInterval (fun x => f x - ∫ t in a..x, f' t) a b :=
    hf.sub (osp_absolutelyContinuousOnInterval_intervalIntegral hfi Set.left_mem_uIcc)
  have hg' : ∀ᵐ x, x ∈ Set.uIcc a b →
      HasDerivAt (fun x => f x - ∫ t in a..x, f' t) 0 x := by
    refine (hderiv.and hfi.ae_hasDerivAt_integral).mono ?_
    rintro x ⟨h1, h2⟩ hx
    have hs : HasDerivAt f (f' x) x := h1 hx
    have hp : HasDerivAt (fun x => ∫ t in a..x, f' t) (f' x) x := h2 hx a Set.left_mem_uIcc
    have hsub : HasDerivAt (fun x => f x - ∫ t in a..x, f' t) (f' x - f' x) x := hs.sub hp
    simpa using hsub
  obtain ⟨C, hC⟩ := hg.const_of_ae_hasDerivAt_zero hg'
  have ha : f a - ∫ t in a..a, f' t = C := hC a Set.left_mem_uIcc
  have hb : f b - ∫ t in a..b, f' t = C := hC b Set.right_mem_uIcc
  rw [intervalIntegral.integral_same, sub_zero] at ha
  rw [← ha] at hb
  refine eq_sub_iff_add_eq.mpr ?_
  rw [← hb]
  abel

/-- **原函数的弱导数**：若 `v` 在 `(0,T)` 上 Bochner 可积，则
`t ↦ ∫_0^t v` 在 `(0,T)` 上的时间弱导数就是 `v`。

即对一切 `φ ∈ C_c^∞(0,T)`，`∫_0^T φ'(t) · ∫_0^t v = -∫_0^T φ(t) · v(t) dt`。
证明：令 `w t = ∫_0^t v`、`G t = φ t · w t`。`w` 绝对连续（上一条引理），`φ` 光滑故
绝对连续，故 `G` 绝对连续（`AbsolutelyContinuousOnInterval.smul`）；由
`IntervalIntegrable.ae_hasDerivAt_integral` 与乘积法则得
`G' = φ' · w + φ · v` a.e.。把
`osp_integral_deriv_eq_sub` 用于 `G`（此时 `f' = φ' • w + φ • v` 由连续性与 `v ∈ L¹` 可积）
得 `∫_0^T (φ' • w + φ • v) = G T - G 0 = 0`，端点项因 `support φ ⊆ (0,T)` 而消失；
再把积分拆成两项即得结论。 -/
theorem osp_hasWeakDerivTime_intervalIntegral [CompleteSpace X] {T : ℝ} (hT : 0 < T) {v : ℝ → X}
    (hv : Integrable v (volume.restrict (Set.Ioo 0 T))) :
    HasWeakDerivTime T (fun t => ∫ τ in (0:ℝ)..t, v τ) v := by
  intro φ hφcd hφc hφsupp
  set w : ℝ → X := fun t => ∫ τ in (0:ℝ)..t, v τ with hw
  have hvi : IntervalIntegrable v volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    exact hv
  have hwac : AbsolutelyContinuousOnInterval w 0 T := osp_absolutelyContinuousOnInterval_intervalIntegral hvi Set.left_mem_uIcc
  have hwcont : ContinuousOn w (Set.Icc 0 T) := by
    have h := hwac.uniformContinuousOn.continuousOn
    rwa [Set.uIcc_of_le hT.le] at h
  have hw0 : w 0 = 0 := by simp [hw]
  have hφdiff : ∀ t : ℝ, HasDerivAt φ (deriv φ t) t := fun t =>
    (hφcd.differentiable (by simp)).differentiableAt.hasDerivAt
  have hφac : AbsolutelyContinuousOnInterval φ 0 T :=
    (hφcd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))).contDiffOn
      |>.absolutelyContinuousOnInterval
  have hGac : AbsolutelyContinuousOnInterval (fun t => φ t • w t) 0 T := hφac.smul hwac
  have hwderiv : ∀ᵐ t, t ∈ Set.uIcc 0 T → HasDerivAt w (v t) t := by
    refine hvi.ae_hasDerivAt_integral.mono ?_
    intro t ht hmem
    exact ht hmem 0 Set.left_mem_uIcc
  have hGderiv : ∀ᵐ t, t ∈ Set.uIcc 0 T →
      HasDerivAt (fun t => φ t • w t) (deriv φ t • w t + φ t • v t) t := by
    refine hwderiv.mono ?_
    intro t ht hmem
    have h := (hφdiff t).smul (ht hmem)
    have h2 : HasDerivAt (fun t => φ t • w t) (φ t • v t + deriv φ t • w t) t := h
    have h3 : HasDerivAt (fun t => φ t • w t) (deriv φ t • w t + φ t • v t) t := by
      rw [add_comm]
      exact h2
    exact h3
  have hφ'cont : Continuous (deriv φ) := hφcd.continuous_deriv (by simp)
  have h1 : IntegrableOn (fun t => deriv φ t • w t) (Set.Ioo 0 T) volume := by
    have hc : ContinuousOn (fun t => deriv φ t • w t) (Set.Icc 0 T) :=
      hφ'cont.continuousOn.smul hwcont
    exact (ContinuousOn.integrableOn_compact isCompact_Icc hc).mono_set Set.Ioo_subset_Icc_self
  have h2 : IntegrableOn (fun t => φ t • v t) (Set.Ioo 0 T) volume := by
    obtain ⟨Cφ, hCφnn, hCφ⟩ := osp_exists_bound_of_hasCompactSupport hφc hφcd.continuous
    have hMemLpφ : MemLp φ ∞ (volume.restrict (Set.Ioo 0 T)) :=
      memLp_top_of_bound hφcd.continuous.aestronglyMeasurable Cφ (Eventually.of_forall hCφ)
    exact Integrable.smul_of_top_right hv hMemLpφ
  have hDint : IntegrableOn (fun t => deriv φ t • w t + φ t • v t) (Set.Ioo 0 T) volume :=
    h1.add h2
  have hDii : IntervalIntegrable (fun t => deriv φ t • w t + φ t • v t) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    exact hDint
  have hftoc := osp_integral_deriv_eq_sub hGac hDii hGderiv
  have hGT : φ T • w T = 0 := by
    have hT0 : φ T = 0 := by
      by_contra h
      exact absurd (hφsupp (Function.mem_support.mpr h)) (fun hmem => lt_irrefl T hmem.2)
    simp [hT0]
  have hG0 : φ 0 • w 0 = 0 := by
    have h00 : φ 0 = 0 := by
      by_contra h
      exact absurd (hφsupp (Function.mem_support.mpr h)) (fun hmem => lt_irrefl (0:ℝ) hmem.1)
    simp [h00, hw0]
  have hzero : ∫ t in (0:ℝ)..T, (deriv φ t • w t + φ t • v t) = 0 := by
    rw [hftoc, hGT, hG0, sub_zero]
  have hIoo : ∫ t in (0:ℝ)..T, (deriv φ t • w t + φ t • v t) =
      ∫ t in Set.Ioo 0 T, (deriv φ t • w t + φ t • v t) := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  rw [hIoo] at hzero
  have hsplit : ∫ t in Set.Ioo 0 T, (deriv φ t • w t + φ t • v t) =
      (∫ t in Set.Ioo 0 T, deriv φ t • w t) + ∫ t in Set.Ioo 0 T, φ t • v t :=
    integral_add h1 h2
  rw [hsplit] at hzero
  show (∫ t in Set.Ioo 0 T, deriv φ t • w t) = -(∫ t in Set.Ioo 0 T, φ t • v t)
  exact eq_neg_of_add_eq_zero_left hzero

end

end

/-- **`W^{1,p}(0,T;X)` 的连续代表元的极大值估计**（`theorem:ch05-抽象微积分` (iii)）。

设 `u ∈ L^p(0,T;X)`、`v ∈ L^p(0,T;X)`（`1 ≤ p < ∞`），`ut` 在 `[0,T]` 上与
`t ↦ ∫_0^t v + c` 相等，且 `ut =ᵐ u` 于 `(0,T)`。则存在常数 `C > 0`（只依赖于 `T` 与 `p`，
具体可取 `T^{-1/p} + T^{1-1/p} + 2`）使
`max_{0≤t≤T} ‖ut t‖ ≤ C ‖(u,v)‖_{W^{1,p}}`，其中
`‖(u,v)‖_{W^{1,p}} = (∫_0^T (‖u‖^p + ‖v‖^p))^{1/p}`（即 `w1pTimeNorm`）。

证明：取 `t₀ ∈ [0,T]` 使 `‖ut t₀‖` 最小。由 `ut ↦ ‖ut‖^p` 的逐点单调性与
`T·‖ut t₀‖^p ≤ ∫_0^T ‖ut‖^p = ∫_0^T ‖u‖^p` 得
`‖ut t₀‖ ≤ T^{-1/p}(∫‖u‖^p)^{1/p}`；另一方面由弱导数定义 `ut t = ut t₀ + ∫_{t₀}^t v`
得 `‖ut t‖ ≤ ‖ut t₀‖ + ∫_0^T ‖v‖`，再用 `eLpNorm` 的指数单调性
（`eLpNorm_le_eLpNorm_mul_rpow_measure_univ`，即 Hölder）得
`∫_0^T ‖v‖ ≤ T^{1-1/p}(∫‖v‖^p)^{1/p}`。最后用 `(∫‖u‖^p)^{1/p} ≤ W`、
`(∫‖v‖^p)^{1/p} ≤ W` 合并。 -/
theorem osp_norm_bound_of_memW1pTime [CompleteSpace X] {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hptop : p ≠ ∞) {u v ut : ℝ → X} {c : X}
    (hu : MemLp u p (volume.restrict (Set.Ioo 0 T)))
    (hv : MemLp v p (volume.restrict (Set.Ioo 0 T)))
    (hut : ∀ t : ℝ, ut t = (∫ τ in (0:ℝ)..t, v τ) + c)
    (hae : u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut)
    (hutcont : ContinuousOn ut (Set.Icc 0 T)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T, ‖ut t‖ ≤ C * w1pTimeNorm p.toReal T u v := by
  set q := p.toReal with hq
  have hp0 : p ≠ 0 := by
    intro h
    rw [h] at hp
    exact absurd hp (by simp)
  have hq1 : 1 ≤ q := by
    have h := ENNReal.toReal_mono hptop hp
    simpa [hq] using h
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hq_nonneg : 0 ≤ q := le_of_lt hq0
  set A : ℝ := ∫ t in Set.Ioo 0 T, ‖u t‖ ^ q with hA
  set B : ℝ := ∫ t in Set.Ioo 0 T, ‖v t‖ ^ q with hB
  have hAint : Integrable (fun t => ‖u t‖ ^ q) (volume.restrict (Set.Ioo 0 T)) :=
    hu.integrable_norm_rpow hp0 hptop
  have hBint : Integrable (fun t => ‖v t‖ ^ q) (volume.restrict (Set.Ioo 0 T)) :=
    hv.integrable_norm_rpow hp0 hptop
  have hAnonneg : 0 ≤ A := by
    rw [hA]
    exact integral_nonneg fun t => Real.rpow_nonneg (norm_nonneg _) q
  have hBnonneg : 0 ≤ B := by
    rw [hB]
    exact integral_nonneg fun t => Real.rpow_nonneg (norm_nonneg _) q
  have hae_norm : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), ‖u t‖ = ‖ut t‖ := by
    filter_upwards [hae] with t ht
    rw [ht]
  have honeq : (fun t => ‖ut t‖ ^ q) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      (fun t => ‖u t‖ ^ q) := by
    filter_upwards [hae_norm] with t ht
    show ‖ut t‖ ^ q = ‖u t‖ ^ q
    rw [ht]
  have hutint : Integrable (fun t => ‖ut t‖ ^ q) (volume.restrict (Set.Ioo 0 T)) :=
    hAint.congr honeq.symm
  have hvi : Integrable v (volume.restrict (Set.Ioo 0 T)) := hv.integrable hp
  have hvi_int : IntervalIntegrable v volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    exact hvi
  obtain ⟨t₀, ht₀, ht₀min⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc (0:ℝ) T).Nonempty from ⟨0, Set.left_mem_Icc.mpr hT.le⟩)
    hutcont.norm
  -- 第 1 步
  have hconst : ∫ t in Set.Ioo 0 T, (‖ut t₀‖ ^ q : ℝ) = ‖ut t₀‖ ^ q * T := by
    rw [integral_const]
    simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hT.le, smul_eq_mul, mul_comm]
  have hcA : ‖ut t₀‖ ^ q * T ≤ A := by
    have h1 : ∫ t in Set.Ioo 0 T, (‖ut t₀‖ ^ q : ℝ) ≤
        ∫ t in Set.Ioo 0 T, ‖ut t‖ ^ q := by
      refine integral_mono_ae (integrable_const (‖ut t₀‖ ^ q)) hutint ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Real.rpow_le_rpow (norm_nonneg _) (ht₀min (Set.Ioo_subset_Icc_self ht)) hq_nonneg
    have h2 : ∫ t in Set.Ioo 0 T, ‖ut t‖ ^ q = A := by
      rw [hA]
      exact integral_congr_ae honeq
    rw [hconst, h2] at h1
    exact h1
  -- 第 2 步
  have hkey : ‖ut t₀‖ ≤ T ^ (-(1/q)) * A ^ (1/q) := by
    have h1 : ‖ut t₀‖ ^ q ≤ A / T := by
      rw [le_div_iff₀ hT]
      exact hcA
    calc ‖ut t₀‖ = (‖ut t₀‖ ^ q) ^ (1/q) := by
          rw [one_div]
          exact (Real.rpow_rpow_inv (norm_nonneg _) hqne).symm
      _ ≤ (A / T) ^ (1/q) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) q) h1 (by positivity)
      _ = A ^ (1/q) * T ^ (-(1/q)) := by
          rw [Real.div_rpow hAnonneg hT.le, Real.rpow_neg hT.le, div_eq_mul_inv]
      _ = T ^ (-(1/q)) * A ^ (1/q) := by rw [mul_comm]
  -- 第 3 步
  have hHolder : ∫ t in Set.Ioo 0 T, ‖v t‖ ≤ T ^ (1 - 1/q) * B ^ (1/q) := by
    have h1q : 1 / q ≤ 1 := by
      rw [div_le_one hq0]
      simpa using hq1
    have hexp : 0 ≤ 1 - 1/q := by linarith
    have hμuniv : (volume.restrict (Set.Ioo 0 T)) Set.univ = ENNReal.ofReal T := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      norm_num
    have hstep := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := (1:ℝ≥0∞)) (q := p) hp
      hv.aestronglyMeasurable
    simp only [ENNReal.toReal_one, div_one] at hstep
    rw [hμuniv, ENNReal.ofReal_rpow_of_nonneg hT.le hexp, hq] at hstep
    have hne : eLpNorm v p (volume.restrict (Set.Ioo 0 T)) *
        ENNReal.ofReal (T ^ (1 - 1 / p.toReal)) ≠ ∞ :=
      ENNReal.mul_ne_top hv.eLpNorm_ne_top (by simp)
    have ht := ENNReal.toReal_mono hne hstep
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hT.le _)] at ht
    have hL1 : (eLpNorm v 1 (volume.restrict (Set.Ioo 0 T))).toReal =
        ∫ t in Set.Ioo 0 T, ‖v t‖ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hv.aestronglyMeasurable]
      exact (integral_norm_eq_lintegral_eNorm hv.aestronglyMeasurable).symm
    have hLp : (eLpNorm v p (volume.restrict (Set.Ioo 0 T))).toReal = B ^ (1/q) := by
      rw [hv.eLpNorm_eq_integral_rpow_norm hp0 hptop,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hBnonneg _), hB, hq]
      norm_num
    rw [hL1, hLp] at ht
    rw [mul_comm]
    exact ht
  -- 第 4 步
  have hIoc : IntegrableOn (fun τ => ‖v τ‖) (Set.Ioc (0:ℝ) T) volume := by
    have h := hvi.norm
    rwa [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0:ℝ)) (b := T))] at h
  have hstep1 : ∀ t ∈ Set.Icc 0 T, ‖ut t‖ ≤ ‖ut t₀‖ + ∫ t in Set.Ioo 0 T, ‖v t‖ := by
    intro t ht
    have hsub : Set.uIoc t₀ t ⊆ Set.Ioc (0:ℝ) T := by
      intro x hx
      rw [Set.uIoc, Set.mem_Ioc] at hx
      rw [Set.mem_Ioc]
      exact ⟨lt_of_le_of_lt (le_min ht₀.1 ht.1) hx.1, le_trans hx.2 (max_le ht₀.2 ht.2)⟩
    have hdiff : ut t - ut t₀ = ∫ τ in t₀..t, v τ := by
      have i1 : IntervalIntegrable v volume 0 t := by
        refine hvi_int.mono_set' ?_
        grind [Set.uIoc, Set.uIcc]
      have i2 : IntervalIntegrable v volume 0 t₀ := by
        refine hvi_int.mono_set' ?_
        grind [Set.uIoc, Set.uIcc]
      rw [hut t, hut t₀]
      have key : ((∫ τ in (0:ℝ)..t, v τ) + c) - ((∫ τ in (0:ℝ)..t₀, v τ) + c) =
          (∫ τ in (0:ℝ)..t, v τ) - ∫ τ in (0:ℝ)..t₀, v τ := by abel
      rw [key]
      exact intervalIntegral.integral_interval_sub_left i1 i2
    have h2 : ‖ut t - ut t₀‖ ≤ ∫ t in Set.Ioo 0 T, ‖v t‖ := by
      rw [hdiff, intervalIntegral.norm_intervalIntegral_eq]
      refine le_trans (norm_integral_le_integral_norm _) ?_
      rw [← integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set hIoc (Filter.Eventually.of_forall fun x => norm_nonneg _)
        (Filter.Eventually.of_forall hsub)
    have h3 : ut t₀ + (ut t - ut t₀) = ut t := add_sub_cancel _ _
    calc ‖ut t‖ = ‖ut t₀ + (ut t - ut t₀)‖ := by rw [h3]
      _ ≤ ‖ut t₀‖ + ‖ut t - ut t₀‖ := norm_add_le _ _
      _ ≤ ‖ut t₀‖ + ∫ t in Set.Ioo 0 T, ‖v t‖ := add_le_add le_rfl h2
  -- 组装
  have hTp1 : 0 < T ^ (-(1/q)) := Real.rpow_pos_of_pos hT _
  have hTp2 : 0 < T ^ (1 - 1/q) := Real.rpow_pos_of_pos hT _
  have hx : A ^ (1/q) ≤ (A + B) ^ (1/q) :=
    Real.rpow_le_rpow hAnonneg (le_add_of_nonneg_right hBnonneg) (by positivity)
  have hy : B ^ (1/q) ≤ (A + B) ^ (1/q) :=
    Real.rpow_le_rpow hBnonneg (le_add_of_nonneg_left hAnonneg) (by positivity)
  have hW : w1pTimeNorm q T u v = (A + B) ^ (1/q) := by
    rw [w1pTimeNorm, hA, hB, ← integral_add hAint hBint]
  refine ⟨T ^ (-(1/q)) + T ^ (1 - 1/q) + 2, by linarith, ?_⟩
  intro t ht
  have hfin : ‖ut t‖ ≤ T ^ (-(1/q)) * A ^ (1/q) + T ^ (1 - 1/q) * B ^ (1/q) := by
    have hs := hstep1 t ht
    linarith [hkey, hHolder]
  have hmid : T ^ (-(1/q)) * A ^ (1/q) + T ^ (1 - 1/q) * B ^ (1/q) ≤
      (T ^ (-(1/q)) + T ^ (1 - 1/q)) * (A + B) ^ (1/q) := by
    nlinarith [mul_le_mul_of_nonneg_left hx (le_of_lt hTp1),
      mul_le_mul_of_nonneg_left hy (le_of_lt hTp2)]
  have hWnn : 0 ≤ (A + B) ^ (1/q) := Real.rpow_nonneg (by linarith) _
  have hfinal : (T ^ (-(1/q)) + T ^ (1 - 1/q)) * (A + B) ^ (1/q) ≤
      (T ^ (-(1/q)) + T ^ (1 - 1/q) + 2) * (A + B) ^ (1/q) := by
    nlinarith [hWnn]
  rw [hW]
  linarith [hfin, hmid, hfinal]
/-- **抽象空间中的微积分**（`theorem:ch05-抽象微积分`）。

设 `u ∈ W^{1,p}(0,T;X)`，`1 ≤ p < ∞`，`v = u'`。则

(i) 在一个零测集上重新定义后 `u ∈ C([0,T];X)`；
(ii) 对一切 `0 ≤ s ≤ t ≤ T`，`u(t) = u(s) + ∫_s^t u'(τ) dτ`；
(iii) `max_{0≤t≤T} ‖u(t)‖ ≤ C ‖u‖_{W^{1,p}(0,T;X)}`，`C` 只依赖于 `T`。

结论写成「存在连续代表元 `ut`」的形式，`ut` 同时满足 (ii)(iii)。
`p = ∞` 的情形把 (iii) 中的范数换成 `w1pTimeESSupNorm`，其余相同。

**关于假设**（`TODO(statement fixed)`）：原陈述只假设 `[NormedAddCommGroup X] [NormedSpace ℝ X]`。
但 `X` 不完备时 Mathlib 的 Bochner 积分恒为 `0`（`integral_of_not_completeSpace`），
于是 (ii) 退化为「`ut` 在 `[0,T]` 上为常值」，对非平凡的 `u ∈ W^{1,p}(0,T;X)`
不成立。Evans 也要求 `X` 是 Banach 空间，故此处补上 `[CompleteSpace X]`
（加强假设，不弱化任何结论）。

**证明结构**（已完整形式化，无 `sorry`）。

记 `μ = volume.restrict (Set.Ioo 0 T)`。

1. **原函数**：`W t = ∫_0^t v`。由
   `osp_absolutelyContinuousOnInterval_intervalIntegral`（Bochner 值版本的
   「可积函数原函数绝对连续」）得 `W` 在 `[0,T]` 上绝对连续，从而连续；
   `W 0 = 0`，且 `W t - W s = ∫_s^t v`（`intervalIntegral.integral_add_adjacent_intervals`）。
2. **`W` 的弱导数是 `v`**（`osp_hasWeakDerivTime_intervalIntegral`）：令 `G t = φ t • W t`，
   由乘积法则得 `G' = φ' • W + φ • v` a.e.，再用 Bochner 值的微积分基本定理
   `osp_integral_deriv_eq_sub`（绝对连续 + 给定 a.e. 导数）得 `∫_0^T G' = G T - G 0 = 0`，
   端点项因 `support φ ⊆ (0,T)` 消失；拆分积分即得
   `∫ φ' • W = -∫ φ • v`。
3. **弱导数为零 ⇒ a.e. 常数**（一维 Bochner 值 du Bois-Reymond 引理）：见
   `osp_ae_eq_const_of_hasWeakDerivTime_zero`（连同变分法基本引理
   `osp_ae_eq_zero_of_forall_integral_smul_eq_zero` 与 `C^∞` 紧支撑原函数
   `osp_exists_testFunction_deriv`）。
4. **结论**：`u` 与 `W` 的弱导数都是 `v`（第 2 步 + 假设 `hv`），故 `u - W` 的弱导数为 `0`
   （两条等式相减，并用 `φ' • u`、`φ' • W` 在 `(0,T)` 上的可积性拆分积分），
   由第 3 步得 `u - W =ᵐ c`；令 `ut = W + c`，则 `ut` 连续、`u =ᵐ ut`，且
   `ut t = ut s + ∫_s^t v` 对一切 `0 ≤ s ≤ t ≤ T` 成立。
5. **极大值估计**（`osp_norm_bound_of_memW1pTime`）：取 `t₀` 使 `‖ut‖` 在 `[0,T]` 上最小，
   由 `T·‖ut t₀‖^p ≤ ∫_0^T ‖ut‖^p = ∫_0^T ‖u‖^p` 与 Hölder 型不等式
   `∫_0^T ‖v‖ ≤ T^{1-1/p}(∫‖v‖^p)^{1/p}`（由 `eLpNorm` 的指数单调性
   `eLpNorm_le_eLpNorm_mul_rpow_measure_univ` 得到）即得 (iii)。

**关于 `p = ∞`**：本定理的陈述带假设 `p ≠ ∞`，故只需处理有限指数。 -/
theorem abstractCalculus {T : ℝ} (hT : 0 < T) [CompleteSpace X] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hptop : p ≠ ∞) {u v : ℝ → X} (hu : MemW1pTime p T u) (hv : HasWeakDerivTime T u v)
    (hvLp : MemLpTime p T v) :
    ∃ ut : ℝ → X, MemCTime T ut ∧ u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ut t = ut s + ∫ τ in s..t, v τ) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T, ‖ut t‖ ≤ C * w1pTimeNorm p.toReal T u v := by

  have hp0 : p ≠ 0 := by
    intro h
    rw [h] at hp
    exact absurd hp (by simp)
  have huLp : MemLp u p (volume.restrict (Set.Ioo 0 T)) := hu.1
  have hvLp' : MemLp v p (volume.restrict (Set.Ioo 0 T)) := hvLp
  have huL1 : Integrable u (volume.restrict (Set.Ioo 0 T)) := huLp.integrable hp
  have hvL1 : Integrable v (volume.restrict (Set.Ioo 0 T)) := hvLp'.integrable hp
  have hvi : IntervalIntegrable v volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    exact hvL1
  set W : ℝ → X := fun t => ∫ τ in (0:ℝ)..t, v τ with hWdef
  have hWcont : ContinuousOn W (Set.Icc 0 T) := by
    have hac : AbsolutelyContinuousOnInterval W 0 T :=
      osp_absolutelyContinuousOnInterval_intervalIntegral hvi Set.left_mem_uIcc
    have h := hac.uniformContinuousOn.continuousOn
    rwa [Set.uIcc_of_le hT.le] at h
  have hWint : Integrable W (volume.restrict (Set.Ioo 0 T)) :=
    (ContinuousOn.integrableOn_compact isCompact_Icc hWcont).mono_set Set.Ioo_subset_Icc_self
  have hWweak : HasWeakDerivTime T W v := osp_hasWeakDerivTime_intervalIntegral hT hvL1
  have hzero : HasWeakDerivTime T (fun t => u t - W t) 0 := by
    intro φ hφcd hφc hφsupp
    have h1 := hv φ hφcd hφc hφsupp
    have h2 := hWweak φ hφcd hφc hφsupp
    obtain ⟨Cφ, hCφnn, hCφ⟩ := osp_exists_bound_of_hasCompactSupport hφc hφcd.continuous
    have hMemLpφ : MemLp φ ∞ (volume.restrict (Set.Ioo 0 T)) :=
      memLp_top_of_bound hφcd.continuous.aestronglyMeasurable Cφ (Filter.Eventually.of_forall hCφ)
    have hMemLpφ' : MemLp (deriv φ) ∞ (volume.restrict (Set.Ioo 0 T)) := by
      have hcont : Continuous (deriv φ) := hφcd.continuous_deriv (by simp)
      obtain ⟨C, hCnn, hC⟩ := osp_exists_bound_of_hasCompactSupport hφc.deriv hcont
      exact memLp_top_of_bound hcont.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
    have hφu : IntegrableOn (fun t => deriv φ t • u t) (Set.Ioo 0 T) volume :=
      Integrable.smul_of_top_right huL1 hMemLpφ'
    have hφW : IntegrableOn (fun t => deriv φ t • W t) (Set.Ioo 0 T) volume :=
      Integrable.smul_of_top_right hWint hMemLpφ'
    have hsplit : ∫ t in Set.Ioo 0 T, deriv φ t • (u t - W t) =
        (∫ t in Set.Ioo 0 T, deriv φ t • u t) - ∫ t in Set.Ioo 0 T, deriv φ t • W t := by
      rw [← integral_sub hφu hφW]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t => smul_sub _ _ _)
    have hgoal : ∫ t in Set.Ioo 0 T, deriv φ t • (u t - W t) = 0 := by
      rw [hsplit, h1, h2]
      simp
    simpa using hgoal
  have huw_int : Integrable (fun t => u t - W t) (volume.restrict (Set.Ioo 0 T)) :=
    huL1.sub hWint
  obtain ⟨c, hc⟩ := osp_ae_eq_const_of_hasWeakDerivTime_zero hT huw_int hzero
  have hmem : u =ᵐ[volume.restrict (Set.Ioo 0 T)] (fun t => W t + c) := by
    filter_upwards [hc] with t ht
    show u t = W t + c
    have h1 : W t + c = u t := by
      rw [← ht]
      abel
    exact h1.symm
  have hcont : ContinuousOn (fun t => W t + c) (Set.Icc 0 T) :=
    hWcont.add continuous_const.continuousOn
  have hII : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      (fun t => W t + c) t = (fun t => W t + c) s + ∫ τ in s..t, v τ := by
    intro s t hs hst htT
    have i1 : IntervalIntegrable v volume 0 s := by
      refine hvi.mono_set' ?_
      grind [Set.uIoc, Set.uIcc]
    have i2 : IntervalIntegrable v volume s t := by
      refine hvi.mono_set' ?_
      grind [Set.uIoc, Set.uIcc]
    have hadd := intervalIntegral.integral_add_adjacent_intervals i1 i2
    have hWs : W s + ∫ τ in s..t, v τ = W t := hadd
    change W t + c = (W s + c) + ∫ τ in s..t, v τ
    rw [← hWs]
    abel
  obtain ⟨C, hCpos, hC⟩ := osp_norm_bound_of_memW1pTime hT hp hptop huLp hvLp' (fun t => rfl) hmem hcont
  exact ⟨fun t => W t + c, hcont, hmem, hII, C, hCpos, hC⟩


end Time

/-- 常函数属于 `C([0,T];X)`。 -/
theorem MemCTime_const {X : Type*} [NormedAddCommGroup X] (T : ℝ) (c : X) :
    MemCTime T (fun _ => c) :=
  continuous_const.continuousOn

/-! ## 二·五、抽象微积分的实例化与 Hilbert 值链式法则

本节把 `theorem:ch05-抽象微积分`（`abstractCalculus`）的结论补全为「代表元绝对连续 +
a.e. 导数等于弱导数 + 微积分基本定理」，并在 `X` 是实 Hilbert 空间时证明 Evans
`theorem:ch05-更多微积分` (ii) 的抽象版本：`t ↦ ‖u(t)‖²` 绝对连续、a.e. 导数为
`2⟪u'(t), u(t)⟫`。

* `osp_ae_hasDerivAt_of_eq_add_intervalIntegral`：由 `f x = f a + ∫_a^x g` 得
  `f` 在 `(a,b)` 内 a.e. 以 `g` 为导数（把 `IntervalIntegrable.ae_hasDerivAt_integral`
  从内点处搬到 `f` 上；端点用零测集排除）。
* `osp_absolutelyContinuousOnInterval_of_eq_add_intervalIntegral`：同一表示给出
  `AbsolutelyContinuousOnInterval f a b`（Bochner 值原函数的绝对连续性 + 左加常数）。
* `osp_absolutelyContinuousOnInterval_norm_sq`：绝对连续函数的范数平方绝对连续
  （`|‖p‖²-‖q‖²| ≤ 2M‖p-q‖` + `ε`-`δ` 判据），这是 (ii) 中绝对连续性的核心估计。
* `osp_w1pTime_calculus`：`W^{1,p}(0,T;X)`（`X` 为 Banach 空间）的连续代表元满足
  「绝对连续 + a.e. 导数 = `v` + FTC + 极大值估计」。
* `osp_hilbertMoreCalculus`：`X` 为实 Hilbert 空间时 `t ↦ ‖ut t‖²` 的绝对连续性、
  a.e. 导数 `2 * inner ℝ (v t) (ut t)` 与配对恒等式
  `‖ut t‖² = ‖ut s‖² + ∫_s^t 2⟪v(τ),ut(τ)⟫ dτ`。
* 具体实例：`osp_scalarCalculus`（`X = ℝ`）、`osp_finiteDimCalculus`、
  `osp_finiteDimMoreCalculus`（`X = EuclideanSpace ℝ (Fin k)`）、
  `osp_lpMoreCalculus`（`X = L²(Ω)`，与 `moreCalculus` (ii) 逐字对应）。

与 Evans `theorem:ch05-更多微积分` 的差别只在于编码层：Evans 的三元组
`H^1_0 ⊂ L² ⊂ H^{-1}` 在本文件中是谓词（`MemWkp0On`、`MemHneg1`），`L²(0,T;H^1_0)`
只断言 `t ↦ ‖u(t)‖_{H^1_0}` 可积，**没有**断言 `t ↦ u(t)` 作为 `L²` 值函数强可测，
故无法把 `u` 提升为 `Lp ℝ 2 (volume.restrict Ω)` 值函数去套用下面的定理。
详见 `moreCalculus` 的 docstring。 -/

section AbstractInstances

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
/-- **左加常数的绝对连续性**（`AbsolutelyContinuousOnInterval` 是平移不变的）。

`dist (c + f x) (c + f y) = dist (f x) (f y)`（`dist_add_left`），故绝对连续性定义中
每个分割的长度和逐项相同。 -/
theorem osp_absolutelyContinuousOnInterval_const_add {f : ℝ → X} {a b : ℝ} (c : X)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => c + f x) a b := by
  have h : (fun E : ℕ × (ℕ → ℝ × ℝ) =>
      ∑ i ∈ Finset.range E.1, dist ((fun x => c + f x) (E.2 i).1) ((fun x => c + f x) (E.2 i).2))
      = (fun E : ℕ × (ℕ → ℝ × ℝ) =>
      ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)) := by
    funext E
    exact Finset.sum_congr rfl (fun i _ => dist_add_left c (f (E.2 i).1) (f (E.2 i).2))
  rw [AbsolutelyContinuousOnInterval, h]
  exact hf

/-- **由积分表示得到 a.e. 导数**（Bochner 值）。

若 `f x = f a + ∫_a^x g` 对一切 `x ∈ [a,b]` 成立、`g` 在 `a..b` 上区间可积，则 `f`
在 `[a,b]` 上几乎处处以 `g` 为导数。

证明：`IntervalIntegrable.ae_hasDerivAt_integral` 给出原函数 `x ↦ ∫_a^x g` 的 a.e. 导数，
再用 `HasDerivAt.const_add` 加上常数 `f a`，即得 `x ↦ f a + ∫_a^x g` 的 a.e. 导数；而它与 `f` 在
`uIcc a b` 的内点上局部相同（两者在 `Ioo a b` 上恒等），故由
`HasDerivAt.congr_of_eventuallyEq` 得到 `f` 自身的 a.e. 导数。端点是零测集，
用 `compl_mem_ae_iff` 排除。 -/
theorem osp_ae_hasDerivAt_of_eq_add_intervalIntegral [CompleteSpace X] {f g : ℝ → X} {a b : ℝ}
    (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ Set.Icc a b, f x = f a + ∫ t in a..x, g t) :
    ∀ᵐ x ∂volume, x ∈ Set.Icc a b → HasDerivAt f (g x) x := by
  have hg' : ∀ᵐ x ∂volume, x ∈ Set.Icc a b →
      HasDerivAt (fun x => f a + ∫ t in a..x, g t) (g x) x := by
    have h0 := hg.ae_hasDerivAt_integral
    rw [Set.uIcc_of_le hab] at h0
    filter_upwards [h0] with x hx hxmem
    exact (hx hxmem a (Set.left_mem_Icc.mpr hab)).const_add (f a)
  have hnull : volume ({a, b} : Set ℝ) = 0 := by
    apply Set.Finite.measure_zero
    exact (Set.finite_singleton b).insert a
  filter_upwards [hg', compl_mem_ae_iff.mpr hnull] with x hx hxnot hxmem
  have hxIoo : x ∈ Set.Ioo a b := by
    refine ⟨lt_of_le_of_ne hxmem.1 ?_, lt_of_le_of_ne hxmem.2 ?_⟩
    · intro hh; exact hxnot (by simp [hh])
    · intro hh; exact hxnot (by simp [hh])
  have hev : (fun x => f a + ∫ t in a..x, g t) =ᶠ[𝓝 x] f := by
    have hpos : 0 < min (x - a) (b - x) := lt_min (by linarith [hxIoo.1]) (by linarith [hxIoo.2])
    filter_upwards [Metric.ball_mem_nhds x hpos] with y hy
    have hyd : dist y x < min (x - a) (b - x) := hy
    rw [Real.dist_eq] at hyd
    have h1 := (abs_lt.mp hyd).1
    have h2 := (abs_lt.mp hyd).2
    have hy1 : a < y := by linarith [min_le_left (x - a) (b - x)]
    have hy2 : y < b := by linarith [min_le_right (x - a) (b - x)]
    exact (h y ⟨hy1.le, hy2.le⟩).symm
  exact (hx hxmem).congr_of_eventuallyEq hev.symm

/-- **由积分表示得到绝对连续性**。

若 `f x = f 0 + ∫_0^x g` 对一切 `x ∈ [0,T]` 成立、`g` 在 `0..T` 上区间可积，则
`AbsolutelyContinuousOnInterval f 0 T`。

证明：Bochner 值原函数的绝对连续性
（`osp_absolutelyContinuousOnInterval_intervalIntegral`）给出 `x ↦ ∫_0^x g` 的绝对连续性；
左加常数 `f 0` 不改变长度和（`osp_absolutelyContinuousOnInterval_const_add`）；
最后用 `AbsolutelyContinuousOnInterval.congr` 把 `[0,T]` 上的恒等式
`f = f 0 + ∫_0^· g` 搬到 `f` 上。 -/
theorem osp_absolutelyContinuousOnInterval_of_eq_add_intervalIntegral [CompleteSpace X]
    {f g : ℝ → X} {T : ℝ} (hT : 0 < T) (hg : IntervalIntegrable g volume 0 T)
    (h : ∀ x ∈ Set.Icc 0 T, f x = f 0 + ∫ t in 0..x, g t) :
    AbsolutelyContinuousOnInterval f 0 T := by
  have hbase : AbsolutelyContinuousOnInterval (fun x => f 0 + ∫ t in (0:ℝ)..x, g t) 0 T :=
    osp_absolutelyContinuousOnInterval_const_add (f 0)
      (osp_absolutelyContinuousOnInterval_intervalIntegral hg Set.left_mem_uIcc)
  refine hbase.congr ?_
  intro x hx
  rw [Set.uIcc_of_le hT.le] at hx
  exact (h x hx).symm

omit [NormedSpace ℝ X] in
/-- **绝对连续函数的范数平方绝对连续**。

若 `f` 在 `[a,b]` 上绝对连续、`‖f‖ ≤ M` 于 `uIcc a b`（`0 ≤ M`），则
`t ↦ ‖f t‖ ^ 2` 在 `[a,b]` 上绝对连续。

证明：用 `absolutelyContinuousOnInterval_iff` 的 `ε`-`δ` 判据。对每一段，
`|‖f p‖² - ‖f q‖²| = |‖f p‖ - ‖f q‖| · |‖f p‖ + ‖f q‖| ≤ 2M‖p - q‖`
（`abs_norm_sub_norm_le` 与 `‖f‖ ≤ M`），于是
`Σ |...| ≤ (2M + 2) Σ dist (f aᵢ) (f bᵢ)`；把 `f` 的绝对连续性判据用于
`ε / (2M + 2)` 即得。分母故意取 `2M + 2` 而非 `2M`，以避开 `M = 0` 的退化情形。 -/
theorem osp_absolutelyContinuousOnInterval_norm_sq [InnerProductSpace ℝ X] {f : ℝ → X} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ Set.uIcc a b, ‖f x‖ ≤ M) :
    AbsolutelyContinuousOnInterval (fun x => ‖f x‖ ^ 2) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  have hK : (0:ℝ) < 2 * M + 2 := by linarith
  obtain ⟨δ, hδpos, hδ⟩ := hf (ε / (2 * M + 2)) (div_pos hε hK)
  refine ⟨δ, hδpos, fun E hE hsum => ?_⟩
  have hstep : ∀ i ∈ Finset.range E.1,
      dist (‖f (E.2 i).1‖ ^ 2) (‖f (E.2 i).2‖ ^ 2) ≤
        (2 * M + 2) * dist (f (E.2 i).1) (f (E.2 i).2) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := hE.1 i hi
    have hb1 : ‖f (E.2 i).1‖ ≤ M := hb _ hi1
    have hb2 : ‖f (E.2 i).2‖ ≤ M := hb _ hi2
    have hsq : ‖f (E.2 i).1‖ ^ 2 - ‖f (E.2 i).2‖ ^ 2
        = (‖f (E.2 i).1‖ - ‖f (E.2 i).2‖) * (‖f (E.2 i).1‖ + ‖f (E.2 i).2‖) := by ring
    have h1 : |‖f (E.2 i).1‖ - ‖f (E.2 i).2‖| ≤ ‖f (E.2 i).1 - f (E.2 i).2‖ :=
      abs_norm_sub_norm_le _ _
    have h2 : |‖f (E.2 i).1‖ + ‖f (E.2 i).2‖| ≤ 2 * M := by
      rw [abs_of_nonneg (by positivity)]
      linarith
    have h3 : ‖f (E.2 i).1 - f (E.2 i).2‖ * (2 * M) ≤
        ‖f (E.2 i).1 - f (E.2 i).2‖ * (2 * M + 2) := by
      have h4 : (0:ℝ) ≤ ‖f (E.2 i).1 - f (E.2 i).2‖ := norm_nonneg _
      linarith
    rw [Real.dist_eq, dist_eq_norm, hsq, abs_mul]
    calc |‖f (E.2 i).1‖ - ‖f (E.2 i).2‖| * |‖f (E.2 i).1‖ + ‖f (E.2 i).2‖|
        ≤ ‖f (E.2 i).1 - f (E.2 i).2‖ * (2 * M) :=
          mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
      _ ≤ ‖f (E.2 i).1 - f (E.2 i).2‖ * (2 * M + 2) := h3
      _ = (2 * M + 2) * ‖f (E.2 i).1 - f (E.2 i).2‖ := by ring
  have h1 : ∑ i ∈ Finset.range E.1, dist (‖f (E.2 i).1‖ ^ 2) (‖f (E.2 i).2‖ ^ 2) <
      (2 * M + 2) * (ε / (2 * M + 2)) := by
    calc ∑ i ∈ Finset.range E.1, dist (‖f (E.2 i).1‖ ^ 2) (‖f (E.2 i).2‖ ^ 2)
        ≤ ∑ i ∈ Finset.range E.1, (2 * M + 2) * dist (f (E.2 i).1) (f (E.2 i).2) :=
          Finset.sum_le_sum hstep
      _ = (2 * M + 2) * ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) := by
          rw [Finset.mul_sum]
      _ < (2 * M + 2) * (ε / (2 * M + 2)) :=
          mul_lt_mul_of_pos_left (hδ E hE hsum) hK
  have heq : (2 * M + 2) * (ε / (2 * M + 2)) = ε := by field_simp
  rwa [heq] at h1

/-- **`W^{1,p}(0,T;X)` 的连续代表元：绝对连续 + a.e. 导数 = 弱导数**。

`abstractCalculus` 给出的连续代表元 `ut`（`u =ᵐ ut`）进一步满足：

* `AbsolutelyContinuousOnInterval ut 0 T`（由 FTC 表示 `ut t = ut a + ∫_a^t v`
  与 `osp_absolutelyContinuousOnInterval_of_eq_add_intervalIntegral`）；
* a.e. `HasDerivAt ut (v t) t`（由同一表示与
  `osp_ae_hasDerivAt_of_eq_add_intervalIntegral`）。

这两条正是把 (ii) 从「抽象微积分」推进到「`t ↦ ‖ut t‖²` 绝对可微」所需的桥；
极大值估计（第三条结论）直接取自 `abstractCalculus`。 -/
theorem osp_w1pTime_calculus [CompleteSpace X] {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hptop : p ≠ ∞) {u v : ℝ → X} (hu : MemW1pTime p T u) (hv : HasWeakDerivTime T u v)
    (hvLp : MemLpTime p T v) :
    ∃ ut : ℝ → X, MemCTime T ut ∧ u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ut t = ut s + ∫ τ in s..t, v τ) ∧
      AbsolutelyContinuousOnInterval ut 0 T ∧
      (∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → HasDerivAt ut (v t) t) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T, ‖ut t‖ ≤ C * w1pTimeNorm p.toReal T u v := by
  obtain ⟨ut, h1, h2, h3, C, h4, h5⟩ := abstractCalculus hT hp hptop hu hv hvLp
  have hvInt : Integrable v (volume.restrict (Set.Ioo 0 T)) := hvLp.integrable hp
  have hvi : IntervalIntegrable v volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    exact hvInt
  exact ⟨ut, h1, h2, h3, osp_absolutelyContinuousOnInterval_of_eq_add_intervalIntegral hT hvi
      (fun x hx => h3 0 x le_rfl hx.1 hx.2),
    osp_ae_hasDerivAt_of_eq_add_intervalIntegral hT.le hvi (fun x hx => h3 0 x le_rfl hx.1 hx.2),
    C, h4, h5⟩


end AbstractInstances

section HilbertInstances

variable {X : Type*} [NormedAddCommGroup X]

/-- **Hilbert 空间值的「更多微积分」**（`theorem:ch05-更多微积分` (ii) 的抽象版本）。

设 `X` 是实 Hilbert 空间，`u ∈ W^{1,2}(0,T;X)`、`v = u'`。则存在 `u` 的连续代表元
`ut`，使 `t ↦ ‖ut t‖²` 在 `[0,T]` 上绝对连续、a.e. 导数为
`2 * inner ℝ (v t) (ut t)`，并满足配对恒等式
`‖ut t‖² = ‖ut s‖² + ∫_s^t 2 * inner ℝ (v τ) (ut τ) dτ`（`0 ≤ s ≤ t ≤ T`）。

**证明**：`abstractCalculus` 给出 `ut` 与 FTC 表示；`ut` 连续故 `‖ut‖` 在 `[0,T]`
上有界（`IsCompact.exists_bound_of_continuousOn`），于是 `‖ut‖²` 绝对连续
（`osp_absolutelyContinuousOnInterval_norm_sq`）；a.e. 导数由链式法则
`HasDerivAt.norm_sq` 与 `osp_w1pTime_calculus` 的 a.e. 导数 `ut' = v` 得到；
`τ ↦ 2⟪v τ, ut τ⟫` 的可积性由 `‖v‖ ∈ L²` 与 `‖ut‖` 有界（`Integrable.mono'`）得到，
于是把 `osp_integral_deriv_eq_sub`（Bochner 值 FTC）用在子区间 `[s,t]` 上即得配对恒等式。

这是 Evans (ii) 的**全部分析内容**；降到 `H^1_0 ⊂ L² ⊂ H^{-1}` 所缺的是编码层的
强可测性，见 `moreCalculus` 的 docstring。 -/
theorem osp_hilbertMoreCalculus {T : ℝ} (hT : 0 < T) [InnerProductSpace ℝ X] [CompleteSpace X]
    {u v : ℝ → X} (hu : MemW1pTime 2 T u) (hv : HasWeakDerivTime T u v)
    (hvLp : MemLpTime 2 T v) :
    ∃ ut : ℝ → X, MemCTime T ut ∧
      u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut ∧
      AbsolutelyContinuousOnInterval (fun t => ‖ut t‖ ^ 2) 0 T ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        HasDerivAt (fun τ => ‖ut τ‖ ^ 2) (2 * inner ℝ (v t) (ut t)) t) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ‖ut t‖ ^ 2 = ‖ut s‖ ^ 2 + ∫ τ in s..t, 2 * inner ℝ (v τ) (ut τ)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T, ‖ut t‖ ≤ C * w1pTimeNorm 2 T u v := by
  obtain ⟨ut, hCtime, hme, hFTC, hac_ut, hut_deriv, C, hCpos, hCb⟩ :=
    osp_w1pTime_calculus hT (p := 2) (by norm_num) (by simp) hu hv hvLp
  have hvi : IntervalIntegrable v volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    exact hvLp.integrable (by norm_num)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hCtime
  have hMnn : (0:ℝ) ≤ max M₀ 0 := le_max_right _ _
  have hbound : ∀ t ∈ Set.uIcc (0:ℝ) T, ‖ut t‖ ≤ max M₀ 0 := by
    intro t ht
    rw [Set.uIcc_of_le hT.le] at ht
    exact (hM₀ t ht).trans (le_max_left _ _)
  have hac_sq : AbsolutelyContinuousOnInterval (fun t => ‖ut t‖ ^ 2) 0 T :=
    osp_absolutelyContinuousOnInterval_norm_sq hac_ut hMnn hbound
  have hchain : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      HasDerivAt (fun τ => ‖ut τ‖ ^ 2) (2 * inner ℝ (v t) (ut t)) t := by
    have hderiv' : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), HasDerivAt ut (v t) t := by
      filter_upwards [ae_restrict_of_ae hut_deriv, ae_restrict_mem measurableSet_Ioo] with t h1 h2
      exact h1 (Set.Ioo_subset_Icc_self h2)
    filter_upwards [hderiv'] with t ht
    have h := ht.norm_sq
    rw [real_inner_comm (v t) (ut t)] at h
    exact h
  have hmeas : AEStronglyMeasurable (fun t => 2 * inner ℝ (v t) (ut t))
      (volume.restrict (Set.Ioo 0 T)) := by
    have h1 : AEStronglyMeasurable v (volume.restrict (Set.Ioo 0 T)) := hvLp.aestronglyMeasurable
    have h2 : AEStronglyMeasurable ut (volume.restrict (Set.Ioo 0 T)) :=
      (hCtime.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    exact (h1.inner h2).const_mul 2
  have hbd : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), ‖ut t‖ ≤ max M₀ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hM₀ t (Set.Ioo_subset_Icc_self ht)).trans (le_max_left _ _)
  have hint : Integrable (fun t => 2 * inner ℝ (v t) (ut t)) (volume.restrict (Set.Ioo 0 T)) := by
    refine Integrable.mono' (g := fun t => 2 * max M₀ 0 * ‖v t‖) ?_ hmeas ?_
    · exact (hvLp.integrable (by norm_num)).norm.const_mul (2 * max M₀ 0)
    · filter_upwards [hbd] with t ht
      rw [norm_mul, Real.norm_ofNat]
      have hinner : ‖inner ℝ (v t) (ut t)‖ ≤ ‖v t‖ * ‖ut t‖ := norm_inner_le_norm _ _
      have hvnn : (0:ℝ) ≤ ‖v t‖ := norm_nonneg _
      have hstep2 : ‖v t‖ * ‖ut t‖ ≤ ‖v t‖ * max M₀ 0 :=
        mul_le_mul_of_nonneg_left ht hvnn
      have hstep3 : 2 * (‖v t‖ * max M₀ 0) = 2 * max M₀ 0 * ‖v t‖ := by ring
      nlinarith [hinner, hstep2]
  have hintI : IntervalIntegrable (fun t => 2 * inner ℝ (v t) (ut t)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    exact hint
  have hchain_glob : ∀ᵐ x ∂volume, x ∈ Set.Ioo 0 T →
      HasDerivAt (fun τ => ‖ut τ‖ ^ 2) (2 * inner ℝ (v x) (ut x)) x :=
    ae_imp_of_ae_restrict hchain
  have key : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ‖ut t‖ ^ 2 - ‖ut s‖ ^ 2 = ∫ τ in s..t, 2 * inner ℝ (v τ) (ut τ) := by
    intro s t hs hst htT
    have hsub : Set.uIcc s t ⊆ Set.uIcc (0:ℝ) T := by
      rw [Set.uIcc_of_le hst, Set.uIcc_of_le hT.le]
      exact Set.Icc_subset_Icc hs htT
    have hac : AbsolutelyContinuousOnInterval (fun τ => ‖ut τ‖ ^ 2) s t := hac_sq.mono hsub
    have hi : IntervalIntegrable (fun τ => 2 * inner ℝ (v τ) (ut τ)) volume s t := by
      refine hintI.mono_set' ?_
      rw [Set.uIoc_of_le hst, Set.uIoc_of_le hT.le]
      exact Set.Ioc_subset_Ioc hs htT
    have hd : ∀ᵐ x ∂volume, x ∈ Set.uIcc s t →
        HasDerivAt (fun τ => ‖ut τ‖ ^ 2) (2 * inner ℝ (v x) (ut x)) x := by
      have hnull : volume ({s, t} : Set ℝ) = 0 := by
        apply Set.Finite.measure_zero
        exact (Set.finite_singleton t).insert s
      filter_upwards [hchain_glob, compl_mem_ae_iff.mpr hnull] with x hx hxnot hxmem
      rw [Set.uIcc_of_le hst] at hxmem
      refine hx ?_
      have hxIoo : x ∈ Set.Ioo s t := by
        refine ⟨lt_of_le_of_ne hxmem.1 ?_, lt_of_le_of_ne hxmem.2 ?_⟩
        · intro hh; exact hxnot (by simp [hh])
        · intro hh; exact hxnot (by simp [hh])
      exact Set.Ioo_subset_Ioo hs htT hxIoo
    have h := osp_integral_deriv_eq_sub hac hi hd
    rw [h]
  refine ⟨ut, hCtime, hme, hac_sq, hchain, ?_, C, hCpos, hCb⟩
  intro s t hs hst htT
  have h := key s t hs hst htT
  linarith


end HilbertInstances

section ConcreteInstances

/-- **标量值的抽象微积分**（`theorem:ch05-抽象微积分` 在 `X = ℝ` 的显式实例）。

对 `u ∈ W^{1,2}(0,T;ℝ)`、弱导数 `v`，存在 `u` 的连续代表元 `ut`，它在 `[0,T]` 上
绝对连续、满足微积分基本定理 `ut t = ut s + ∫_s^t v`，a.e. 导数等于 `v`，
并有极大值估计。 -/
theorem osp_scalarCalculus {T : ℝ} (hT : 0 < T) {u v : ℝ → ℝ}
    (hu : MemW1pTime 2 T u) (hv : HasWeakDerivTime T u v) (hvLp : MemLpTime 2 T v) :
    ∃ ut : ℝ → ℝ, MemCTime T ut ∧ u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ut t = ut s + ∫ τ in s..t, v τ) ∧
      AbsolutelyContinuousOnInterval ut 0 T ∧
      (∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → HasDerivAt ut (v t) t) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T, ‖ut t‖ ≤ C * w1pTimeNorm 2 T u v := by
  have h := osp_w1pTime_calculus (X := ℝ) hT (p := 2) (by norm_num) (by simp) hu hv hvLp
  simpa using h

/-- **有限维值的抽象微积分**（`theorem:ch05-抽象微积分` 在
`X = EuclideanSpace ℝ (Fin k)` 的显式实例）：连续代表元在 `[0,T]` 上绝对连续、
满足微积分基本定理、a.e. 导数等于弱导数，并有极大值估计。 -/
theorem osp_finiteDimCalculus {k : ℕ} {T : ℝ} (hT : 0 < T)
    {u v : ℝ → EuclideanSpace ℝ (Fin k)} (hu : MemW1pTime 2 T u)
    (hv : HasWeakDerivTime T u v) (hvLp : MemLpTime 2 T v) :
    ∃ ut : ℝ → EuclideanSpace ℝ (Fin k), MemCTime T ut ∧
      u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ut t = ut s + ∫ τ in s..t, v τ) ∧
      AbsolutelyContinuousOnInterval ut 0 T ∧
      (∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → HasDerivAt ut (v t) t) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T, ‖ut t‖ ≤ C * w1pTimeNorm 2 T u v := by
  have h := osp_w1pTime_calculus (X := EuclideanSpace ℝ (Fin k)) hT (p := 2) (by norm_num)
    (by simp) hu hv hvLp
  simpa using h

/-- **有限维值的「更多微积分」**（`theorem:ch05-更多微积分` (ii) 在
`X = EuclideanSpace ℝ (Fin k)` 的显式实例）：`t ↦ ‖ut t‖²` 绝对连续，
a.e. 导数为 `2 * inner ℝ (v t) (ut t)`，并满足配对恒等式。 -/
theorem osp_finiteDimMoreCalculus {k : ℕ} {T : ℝ} (hT : 0 < T)
    {u v : ℝ → EuclideanSpace ℝ (Fin k)} (hu : MemW1pTime 2 T u)
    (hv : HasWeakDerivTime T u v) (hvLp : MemLpTime 2 T v) :
    ∃ ut : ℝ → EuclideanSpace ℝ (Fin k), MemCTime T ut ∧
      u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut ∧
      AbsolutelyContinuousOnInterval (fun t => ‖ut t‖ ^ 2) 0 T ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        HasDerivAt (fun τ => ‖ut τ‖ ^ 2) (2 * inner ℝ (v t) (ut t)) t) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ‖ut t‖ ^ 2 = ‖ut s‖ ^ 2 + ∫ τ in s..t, 2 * inner ℝ (v τ) (ut τ)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T, ‖ut t‖ ≤ C * w1pTimeNorm 2 T u v := by
  have h := osp_hilbertMoreCalculus (X := EuclideanSpace ℝ (Fin k)) hT hu hv hvLp
  simpa using h

end ConcreteInstances

/-! ## 三、`L²(0,T;H^1_0(U))`、`L²(0,T;H^{-1}(U))` 与正则性 -/

/-- `‖w‖_{L²(Ω)}`，定义为 `eLpNorm w 2 (volume.restrict Ω)`。 -/
noncomputable def l2ENorm (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  eLpNorm w 2 (volume.restrict Ω)

/-! ### 编码层：把 `t ↦ u t` 提升为 `L²(Ω)` 值函数

`MemL2H1ZeroTime` / `MemL2Hneg1Time` 的**旧定义**只有两个条件：逐时刻属于相应空间
（a.e.），以及实值半范数 `t ↦ ‖u(t)‖` 属于 `L²(0,T)`。这两个条件**不足以**把
`t ↦ u(t)` 看成 `L²(Ω)` 值（或 `H^{-1}` 值）函数：实值范数可测**不蕴含**取值强可测
（`AEStronglyMeasurable` 要求存在取值空间中的可测逼近序列，是关于取值的性质，
不是关于 `‖·‖` 的性质）。

本节补上取值层的可测性（`TODO(statement fixed)`），并提供
`t ↦ [u t] ∈ L²(0,T;L²(U))` 的桥接引理。 -/

/-- 把属 `L²(Ω)` 的函数提升为 `L²(Ω)` 的元素（`MemLp.toLp`）；非成员取 `0`。

`MemLp.toLp` 需要 `MemLp` 的证明作为参数，因此不能直接对 `t ↦ u t` 使用。
本定义用 `if` 把它补成**总函数**，从而可以在陈述层直接写
`AEStronglyMeasurable (fun t => h1ZeroLp Ω (u t))`（取值强可测性）。 -/
noncomputable def h1ZeroLp (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) : L2 Ω := by
  classical
  exact if h : MemLp w 2 (volume.restrict Ω) then h.toLp w else 0

/-- 属 `L²(Ω)` 时，`h1ZeroLp` 就是 `MemLp.toLp`。 -/
theorem h1ZeroLp_eq_toLp {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemLp w 2 (volume.restrict Ω)) :
    h1ZeroLp Ω w = h.toLp w := by
  classical
  rw [h1ZeroLp, dite_eq_left h]

/-- `h1ZeroLp` 的代表元 a.e. 等于原函数。 -/
theorem h1ZeroLp_coeFn_ae_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemLp w 2 (volume.restrict Ω)) :
    (h1ZeroLp Ω w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w := by
  rw [h1ZeroLp_eq_toLp h]
  exact MemLp.coeFn_toLp h

/-- `h1ZeroLp` 保持 `L²` 半范数。 -/
theorem l2ENorm_h1ZeroLp {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemLp w 2 (volume.restrict Ω)) :
    l2ENorm Ω (h1ZeroLp Ω w : EuclideanSpace ℝ (Fin n) → ℝ) = l2ENorm Ω w :=
  eLpNorm_congr_ae (h1ZeroLp_coeFn_ae_eq h)

/-- `h1ZeroLp` 的 `L²` 范数就是原函数的 `L²` 半范数。 -/
theorem norm_h1ZeroLp {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemLp w 2 (volume.restrict Ω)) :
    ‖h1ZeroLp Ω w‖ = (l2ENorm Ω w).toReal := by
  rw [Lp.norm_def]
  exact congrArg ENNReal.toReal (l2ENorm_h1ZeroLp h)

/-- 对 `L²(Ω)` 的元素 `z`，`h1ZeroLp` 取它自己的类：`h1ZeroLp Ω (z : → ℝ) = z`。 -/
theorem h1ZeroLp_coeFn {Ω : Set (EuclideanSpace ℝ (Fin n))} (z : L2 Ω) :
    h1ZeroLp Ω (z : EuclideanSpace ℝ (Fin n) → ℝ) = z := by
  rw [h1ZeroLp_eq_toLp (Lp.memLp z)]
  exact Lp.toLp_coeFn z (Lp.memLp z)

/-- **`L²(0,T;H^1_0(U))`**：对 a.e. `t` 有 `u(t) ∈ H^1_0(U)`，
`t ↦ ‖u(t)‖_{H^1_0(U)}` 属于 `L²(0,T)`，且**取值层强可测**。

**`TODO(statement fixed): 补上 `t ↦ [u t]` 的 `AEStronglyMeasurable`。**
旧定义只有前两个条件。它们只涉及实值函数 `t ↦ ‖u(t)‖_{H^1_0}`，**不蕴含**
`t ↦ [u(t)]`（`L²(Ω)` 中的类）的强可测性：强可测性是关于取值的性质，实值范数可测
完全不能推出它。缺了它就无法把 `t ↦ u(t)` 当作 `Lp ℝ 2 (volume.restrict Ω)` 值函数
使用 Bochner 空间理论（`MemLpTime`、`HasWeakDerivTime`、`osp_lpMoreCalculus`），
而这正是 `moreCalculus` 的陈述所要求的。

补的三条是：

* `AEStronglyMeasurable (fun t => h1ZeroLp Ω (u t)) (volume.restrict (Ioo 0 T))`：
  `t ↦ [u(t)]` 作为 `L²(Ω)` 值函数的强可测性
  （`h1ZeroLp` 是 `MemLp.toLp` 的总函数版本）；
* `AEStronglyMeasurable (Function.uncurry u) ((volume.restrict (Ioo 0 T)).prod
  (volume.restrict Ω))`：`(t,x) ↦ u(t,x)` 关于乘积测度的强可测性（Carathéodory
  条件），用于把 `t ↦ ∫_Ω u(t,x) w(x) dx` 这类配对看作 `t` 的可测函数；
* **`∀ i, AEStronglyMeasurable (fun t => h1ZeroLp Ω (weakDerivRep (u t) i))
  (volume.restrict (Ioo 0 T))`（`TODO(statement fixed)` 补齐的一阶分量）**：
  每一个一阶弱导数代表 `t ↦ [∂_i u(t)]` 也是 `L²(Ω)` 值强可测的。

前两条对应「零阶」类，第三条对应「一阶」类。合起来：`t ↦ imgH ⟨u t, _⟩ =
(⟦u t⟧, ⟦∂₁u t⟧, …, ⟦∂ₙu t⟧)` 的**每个坐标**都是 `L²(Ω)` 值强可测的，这正是把
`u` 看成 `V = H^1_0(Ω)` 值函数的**分量形式**（`V` 经 `imgH` 等距嵌入
`H1Hilb = PiLp 2 (Fin (n+1) → L²(Ω))`，即将进行的磨光路线需要的正是这些分量）。

三条都由自然的可测性数据满足（`u` 乘积可测、各时刻属 `H^1_0` 且弱导数取可测代表
即可），因此没有把定义变成空谓词；由第一条可推出
`MemLpTime 2 T (fun t => h1ZeroLp Ω (u t))`（`osp_memLpTime_h1ZeroLp`），
由第三条可推出每个 `i` 的 `MemLpTime 2 T (fun t => h1ZeroLp Ω (weakDerivRep (u t) i))`
（`osp_memLpTime_h1ZeroLp_deriv`），这是旧定义做不到的。 -/
def MemL2H1ZeroTime (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemWkp0On 2 1 Ω (u t)) ∧
    MemLp (fun t => (h1ZeroENorm Ω (u t)).toReal) 2 (volume.restrict (Set.Ioo 0 T)) ∧
    AEStronglyMeasurable (fun t => h1ZeroLp Ω (u t))
      (volume.restrict (Set.Ioo 0 T)) ∧
    AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω)) ∧
    ∀ i : Fin n,
      AEStronglyMeasurable (fun t => h1ZeroLp Ω (weakDerivRep (u t) i))
        (volume.restrict (Set.Ioo 0 T))

/-- **`L²(0,T;H^{-1}(U))`**：对 a.e. `t` 有 `u'(t) ∈ H^{-1}(U)`，
`t ↦ ‖u'(t)‖_{H^{-1}(U)}` 属于 `L²(0,T)`，且**取值层弱可测**、
**`V*` 值强可测**。

**`TODO(statement fixed): 把 `t ↦ h1zVStarRep (v t)` 的 `AEStronglyMeasurable`
写进 `MemL2Hneg1Time`**，因为弱可测性在本库不足以推出强可测性：从
「`∀ w, t ↦ v t w` 可测」到「`t ↦ v t`（作为 `V*` 的元素）强可测」需要
Pettis 定理 + `V*` 可分性，而 mathlib v4.36 **两者都没有**（`Lp` 没有
`MeasurableSpace`/`SeparableSpace` 实例，也没有 Pettis 定理）。

具体做法（与 `h1zVStarRep` 的兼容性）：本文件的定义早于 bundled 的
`H1ZeroSpace Ω`，故用同一子模的另一种写法
`H1ZeroVStar Ω = ↥(LinearMap.range (imgHLin Ω)) →L[ℝ] ℝ`（与
`H1ZeroSpace Ω →L[ℝ] ℝ` 定义相等）上的总函数 `ospVStarRep` 来写第 4 个合取项；
`H1ZeroTriple.h1zVStarRep_eq_ospVStarRep` 证明 `h1zVStarRep = ospVStarRep`，
因此第 4 条恰好就是「`t ↦ h1zVStarRep (v t)` 强可测」。

四条依次为：

1. a.e. `t`，`v t` 是 `H^1_0` 上的连续线性泛函（`MemHneg1 Ω (v t)`）；
2. `t ↦ ‖v t‖_{H^{-1}}` 属于 `L²(0,T)`；
3. 对每个 `w`，`t ↦ v t w` 可测（弱可测性，用于配对的可测性/积分）；
4. `t ↦ ospVStarRep Ω (v t)` 关于 `volume.restrict (Ioo 0 T)` 强可测
   （`V*` 值强可测性，磨光与 Bochner 积分的前提）。

旧定义只有 1、2、3 三条：前两条只涉及实值范数，第 3 条只是弱可测，
都推不出 `V*` 值强可测（见上）。 -/
def MemL2Hneg1Time (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : Prop :=
  (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemHneg1 Ω (v t)) ∧
    MemLp (fun t => (hneg1ENorm Ω (v t)).toReal) 2 (volume.restrict (Set.Ioo 0 T)) ∧
    (∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
      AEMeasurable (fun t => v t w) (volume.restrict (Set.Ioo 0 T))) ∧
    AEStronglyMeasurable (fun t => ospVStarRep Ω (v t))
      (volume.restrict (Set.Ioo 0 T))

/-- **编码层修复的直接交货**：`MemL2H1ZeroTime` 的取值强可测性条件推出
`t ↦ [u t]` 是 `L²(0,T;L²(U))` 的元素（`MemLpTime 2 T`）。

旧定义做不到这一步：它只有 `t ↦ ‖u(t)‖_{H^1_0}` 的 `L²` 可积性，无法构造
`Lp ℝ 2 (volume.restrict Ω)` 值函数。证明用
`‖h1ZeroLp Ω (u t)‖ = (l2ENorm Ω (u t)).toReal ≤ (h1ZeroENorm Ω (u t)).toReal`
（`norm_h1ZeroLp`、`h1ZeroENorm_eq`、`eLpNorm_le_wkpENorm`）与 a.e. 成员性。 -/
theorem osp_memLpTime_h1ZeroLp {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u) :
    MemLpTime 2 T (fun t => h1ZeroLp Ω (u t)) := by
  obtain ⟨hwkp, hLp, hAE, -, -⟩ := hu
  refine lt_of_le_of_lt (eLpNorm_mono_ae_real hAE ?_) hLp
  filter_upwards [hwkp] with t ht
  have hmem : MemLp (u t) 2 (volume.restrict Ω) := memLp_of_memWkp0On ht
  rw [norm_h1ZeroLp hmem, h1ZeroENorm_eq ht]
  exact ENNReal.toReal_mono (ne_of_lt (wkpENorm_lt_top ht.toMemWkpOn))
    (eLpNorm_le_wkpENorm ht.toMemWkpOn)

/-- **编码层修复的第二项交货（一阶分量）**：`MemL2H1ZeroTime` 的一阶分量强可测性
推出 `t ↦ [∂_i u t]` 是 `L²(0,T;L²(U))` 的元素（对每个 `i : Fin n`）。

沿 `osp_memLpTime_h1ZeroLp` 的同一路线：`‖[∂_i u t]‖ = (eLpNorm (weakDerivRep (u t) i)).toReal
≤ (h1ZeroENorm Ω (u t)).toReal`（`norm_h1ZeroLp`、`eLpNorm_weakDerivRep_le_wkpENorm`、
`h1ZeroENorm_eq`），再用 `eLpNorm_mono_ae_real` 与 `MemL2H1ZeroTime` 的第二个条件。

与 `osp_memLpTime_h1ZeroLp` 合起来：`t ↦ imgH ⟨u t, _⟩ = (⟦u t⟧, ⟦∂₁u t⟧, …, ⟦∂ₙu t⟧)`
的 `n+1` 个坐标全部属于 `L²(0,T;L²(U))`，即 `u ∈ L²(0,T;V)` 的**分量形式**
（`V = H^1_0(Ω)` 经 `imgH` 等距嵌入 `PiLp 2 (Fin (n+1) → L²(Ω))`）。 -/
theorem osp_memLpTime_h1ZeroLp_deriv {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u) (i : Fin n) :
    MemLpTime 2 T (fun t => h1ZeroLp Ω (weakDerivRep (u t) i)) := by
  obtain ⟨hwkp, hLp, -, -, hAE⟩ := hu
  refine lt_of_le_of_lt (eLpNorm_mono_ae_real (hAE i) ?_) hLp
  filter_upwards [hwkp] with t ht
  have hmem : MemLp (weakDerivRep (u t) i) 2 (volume.restrict Ω) :=
    memLp_weakDerivRep_of_memWkp0On ht i
  rw [norm_h1ZeroLp hmem, h1ZeroENorm_eq ht]
  exact ENNReal.toReal_mono (ne_of_lt (wkpENorm_lt_top ht.toMemWkpOn))
    (eLpNorm_weakDerivRep_le_wkpENorm ht.toMemWkpOn i)

/-- **`C([0,T];L²(U))`**：在 `L²(U)` 半范数下连续（且每个时刻属于 `L²(U)`）。

Evans 中 `C([0,T];L²(U))` 的元素是 `L²` 的等价类；这里不做商空间，
而用「`L²` 半范数下的连续代表元」陈述。 -/
def MemCTimeL2 (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, MemLp (ut t) 2 (volume.restrict Ω)) ∧
    ∀ t₀ ∈ Set.Icc 0 T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Set.Icc 0 T, |t - t₀| < δ →
        (l2ENorm Ω (fun x => ut t x - ut t₀ x)).toReal < ε

/-- 取值于 `H^{-1}(U)` 的时间弱导数（`theorem:ch05-更多微积分` 的假设）：

对一切 `φ ∈ C_c^∞(0,T)` 与 `w ∈ H^1_0(U)`，
`∫₀^T φ'(t) · (u(t), w)_{L²} dt = -∫₀^T φ(t) · ⟨u'(t), w⟩ dt`。

这是 `H^{-1}` 值分布的弱导数恒等式「检验」在 `w ∈ H^1_0(U)` 上得到的标量等式；
取 `w` 遍历 `H^1_0(U)` 即得 `H^{-1}` 中的等式 `∫ φ' u = -∫ φ u'`。 -/
def HasWeakDerivTimeHneg1 (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
    Function.support φ ⊆ Set.Ioo 0 T →
    ∀ w : EuclideanSpace ℝ (Fin n) → ℝ, MemWkp0On 2 1 Ω w →
      (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, u t x * w x)) =
        -(∫ t in Set.Ioo 0 T, φ t * (v t w))

/-- **`L²(Ω)` 值的「更多微积分」（与 `theorem:ch05-更多微积分` (ii) 逐字对应的形式）**。

把 `osp_hilbertMoreCalculus` 用到 `X = Lp ℝ 2 (volume.restrict Ω)`，并用
`Lp.norm_def`（`‖f‖ = (eLpNorm f 2 μ).toReal`）把 Banach 范数换回 `l2ENorm`：
若 `U : ℝ → L²(Ω)` 属于 `W^{1,2}(0,T;L²(Ω))`、弱导数 `V ∈ L²(0,T;L²(Ω))`，
则存在代表元 `Ut`，使 `t ↦ ((l2ENorm Ω (Ut t)).toReal) ^ 2` 绝对连续、
a.e. 导数为 `2 * inner ℝ (V t) (Ut t)`，且满足配对恒等式。

这正是 `moreCalculus` (ii) 的形状；两者只差「把 `u : ℝ → (Ω → ℝ)` 的每个时刻
提升为 `L²(Ω)` 的元素」这一步，而该提升需要 `t ↦ u t` 的强可测性
（见 `moreCalculus` 的 docstring 第 1 条）。 -/
theorem osp_lpMoreCalculus {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {U V : ℝ → Lp ℝ 2 (volume.restrict Ω)} (hU : MemW1pTime 2 T U)
    (hV : HasWeakDerivTime T U V) (hVLp : MemLpTime 2 T V) :
    ∃ Ut : ℝ → Lp ℝ 2 (volume.restrict Ω), MemCTime T Ut ∧
      U =ᵐ[volume.restrict (Set.Ioo 0 T)] Ut ∧
      AbsolutelyContinuousOnInterval
        (fun t => ((l2ENorm Ω (Ut t : EuclideanSpace ℝ (Fin n) → ℝ)).toReal) ^ 2) 0 T ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        HasDerivAt (fun τ => ((l2ENorm Ω (Ut τ : EuclideanSpace ℝ (Fin n) → ℝ)).toReal) ^ 2)
          (2 * inner ℝ (V t) (Ut t)) t) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ((l2ENorm Ω (Ut t : EuclideanSpace ℝ (Fin n) → ℝ)).toReal) ^ 2 =
          ((l2ENorm Ω (Ut s : EuclideanSpace ℝ (Fin n) → ℝ)).toReal) ^ 2 +
            ∫ τ in s..t, 2 * inner ℝ (V τ) (Ut τ)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T, ‖Ut t‖ ≤ C * w1pTimeNorm 2 T U V := by
  have h := osp_hilbertMoreCalculus (X := Lp ℝ 2 (volume.restrict Ω)) hT hU hV hVLp
  simpa only [l2ENorm, Lp.norm_def] using h

/-- **`moreCalculus` 的 (i)(ii) 在「`u'` 有 `L²` 代表元」假设下的条件化归约**。

设 `u ∈ L²(0,T;H^1_0(U))`，`V ∈ L²(0,T;L²(U))` 是 `t ↦ [u t]`（见 `h1ZeroLp`）
作为 `L²(Ω)` 值函数的时间弱导数，且 `V` 在 `H^1_0(U)` 上实现 `v`
（即 `v t w = ⟪V t, [w]⟫` 对 `w ∈ H^1_0(U)`、a.e. `t` 成立）。则 `moreCalculus`
的 (i)(ii) 成立：存在连续代表元 `ut`，`u =ᵐ ut`，`t ↦ ‖ut t‖²_{L²}` 绝对连续，
a.e. 导数 `2 v t (ut t)`。

这条定理把 `moreCalculus` 的剩余缺口精确隔离为「`u'` 是否有 `L²(0,T;L²(U))` 的
代表元 `V`」：有则 (i)(ii) 可直接关闭（本定理的证明只用
`osp_lpMoreCalculus` + 本轮补上的取值强可测性 `osp_memLpTime_h1ZeroLp`，
代表元 `ut` 在 `[u t] = Ut t` 的时刻取 `u t`、其余时刻取 `Ut t` 的代表元，
从而 `l2ENorm Ω (ut t) = ‖Ut t‖` 对**每个** `t` 成立，绝对连续性得以搬运）。
而 `H^{-1}(U) ⊄ L²(U)` 说明这一条不能由 `MemL2Hneg1Time` +
`HasWeakDerivTimeHneg1` 推出——那正是 Lions–Magenes 定理的内容，
见 `moreCalculus` 的 docstring。 -/
theorem osp_moreCalculus_core_of_lpDeriv {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hT : 0 < T) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) {V : ℝ → L2 Ω} (hV : MemLpTime 2 T V)
    (hderiv : HasWeakDerivTime T (fun t => h1ZeroLp Ω (u t)) V)
    (hpair : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
        MemWkp0On 2 1 Ω w → v t w = inner ℝ (V t) (h1ZeroLp Ω w)) :
    ∃ ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      MemCTimeL2 Ω T ut ∧ u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut ∧
        AbsolutelyContinuousOnInterval (fun t => ((l2ENorm Ω (ut t)).toReal) ^ 2) 0 T ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
          HasDerivAt (fun τ => ((l2ENorm Ω (ut τ)).toReal) ^ 2) (2 * v t (ut t)) t) := by
  classical
  have hwkp : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemWkp0On 2 1 Ω (u t) := hu.1
  have hU : MemW1pTime 2 T (fun t => h1ZeroLp Ω (u t)) :=
    ⟨osp_memLpTime_h1ZeroLp hu, V, hderiv, hV⟩
  obtain ⟨Ut, hCtime, hUeq, hAC, hDeriv, -⟩ :=
    osp_lpMoreCalculus (Ω := Ω) (T := T) hT hU hderiv hV
  set ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun t => if h : MemWkp0On 2 1 Ω (u t) ∧ h1ZeroLp Ω (u t) = Ut t then u t
      else (Ut t : EuclideanSpace ℝ (Fin n) → ℝ) with hutdef
  have hclass : ∀ t, h1ZeroLp Ω (ut t) = Ut t := by
    intro t
    by_cases h : MemWkp0On 2 1 Ω (u t) ∧ h1ZeroLp Ω (u t) = Ut t
    · have h1 : ut t = u t := by rw [hutdef]; exact dif_pos h
      rw [h1]
      exact h.2
    · have h1 : ut t = (Ut t : EuclideanSpace ℝ (Fin n) → ℝ) := by
        rw [hutdef]; exact dif_neg h
      rw [h1]
      exact h1ZeroLp_coeFn (Ut t)
  have hmem : ∀ t, MemLp (ut t) 2 (volume.restrict Ω) := by
    intro t
    by_cases h : MemWkp0On 2 1 Ω (u t) ∧ h1ZeroLp Ω (u t) = Ut t
    · have h1 : ut t = u t := by rw [hutdef]; exact dif_pos h
      rw [h1]
      exact memLp_of_memWkp0On h.1
    · have h1 : ut t = (Ut t : EuclideanSpace ℝ (Fin n) → ℝ) := by
        rw [hutdef]; exact dif_neg h
      rw [h1]
      exact Lp.memLp (Ut t)
  have hnorm : ∀ t, (l2ENorm Ω (ut t)).toReal =
      (l2ENorm Ω (Ut t : EuclideanSpace ℝ (Fin n) → ℝ)).toReal := by
    intro t
    calc (l2ENorm Ω (ut t)).toReal = ‖h1ZeroLp Ω (ut t)‖ :=
          (norm_h1ZeroLp (hmem t)).symm
      _ = ‖Ut t‖ := by rw [hclass t]
      _ = (l2ENorm Ω (Ut t : EuclideanSpace ℝ (Fin n) → ℝ)).toReal := Lp.norm_def (Ut t)
  have hfun : (fun t => ((l2ENorm Ω (ut t)).toReal) ^ 2) =
      (fun t => ((l2ENorm Ω (Ut t : EuclideanSpace ℝ (Fin n) → ℝ)).toReal) ^ 2) := by
    funext t
    rw [hnorm t]
  have hAC' : AbsolutelyContinuousOnInterval (fun t => ((l2ENorm Ω (ut t)).toReal) ^ 2) 0 T := by
    rw [hfun]
    exact hAC
  have hDeriv' : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      HasDerivAt (fun τ => ((l2ENorm Ω (ut τ)).toReal) ^ 2) (2 * v t (ut t)) t := by
    filter_upwards [hDeriv, hUeq, hwkp, hpair] with t hd he hw hp
    have he' : h1ZeroLp Ω (u t) = Ut t := he
    have h1 : ut t = u t := by
      rw [hutdef]
      exact dif_pos ⟨hw, he'⟩
    have hval : v t (ut t) = inner ℝ (V t) (Ut t) := by
      rw [h1, hp (u t) hw, he']
    rw [hfun, hval]
    exact hd
  have hae : ∀ t, (Ut t : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] ut t := by
    intro t
    rw [← hclass t]
    exact h1ZeroLp_coeFn_ae_eq (hmem t)
  have hsub : ∀ t t₀, (l2ENorm Ω (fun x => ut t x - ut t₀ x)).toReal = ‖Ut t - Ut t₀‖ := by
    intro t t₀
    have hfun' : (fun x => ut t x - ut t₀ x) =ᵐ[volume.restrict Ω]
        ((Ut t - Ut t₀ : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) := by
      filter_upwards [Lp.coeFn_sub (Ut t) (Ut t₀), hae t, hae t₀] with x hx h1 h2
      rw [hx]
      simp only [Pi.sub_apply]
      rw [h1, h2]
    have hEq : l2ENorm Ω (fun x => ut t x - ut t₀ x) =
        l2ENorm Ω ((Ut t - Ut t₀ : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) :=
      eLpNorm_congr_ae hfun'
    rw [hEq, Lp.norm_def, l2ENorm]
  have hCT : MemCTimeL2 Ω T ut := by
    refine ⟨fun t _ => hmem t, ?_⟩
    intro t₀ ht₀ ε hε
    have hcont := (Metric.continuousWithinAt_iff.mp (hCtime.continuousWithinAt ht₀)) ε hε
    obtain ⟨δ, hδpos, hδ⟩ := hcont
    refine ⟨δ, hδpos, ?_⟩
    intro t ht hdist
    have hdist' : ‖Ut t - Ut t₀‖ < ε := by
      have h := hδ ht (by simpa only [Real.dist_eq] using hdist)
      simpa only [dist_eq_norm] using h
    rwa [hsub t t₀]
  have hueq : u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut := by
    filter_upwards [hwkp, hUeq] with t hw he
    have he' : h1ZeroLp Ω (u t) = Ut t := he
    have h1 : ut t = u t := by
      rw [hutdef]
      exact dif_pos ⟨hw, he'⟩
    exact h1.symm
  exact ⟨ut, hCT, hueq, hAC', hDeriv'⟩

/-  **更多微积分**（`theorem:ch05-更多微积分`）。

设 `u ∈ L²(0,T;H^1_0(U))` 且 `u' ∈ L²(0,T;H^{-1}(U))`（`v = u'`）。则

(i) 在一个零测集上重新定义后 `u ∈ C([0,T];L²(U))`；
(ii) `t ↦ ‖u(t)‖²_{L²(U)}` 在 `[0,T]` 上绝对连续，且对 a.e. `t`
   `d/dt ‖u(t)‖²_{L²(U)} = 2⟨u'(t), u(t)⟩`；
(iii) `max_{0≤t≤T} ‖u(t)‖_{L²(U)} ≤ C (‖u‖_{L²(0,T;H^1_0(U))} + ‖u'‖_{L²(0,T;H^{-1}(U))})`，
   `C` 只依赖于 `T`。

结论写成「存在连续代表元 `ut`」的形式，(i)(ii)(iii) 都对 `ut` 陈述。
条件 (ii) 中的绝对连续性用 `AbsolutelyContinuousOnInterval`（`[0,T]` 上），
`L²` 内积 `⟨u'(t),u(t)⟩` 即 `v t (ut t)`（`v t` 是 `H^{-1}` 泛函）。

**2026-11-28 第三轮（`GelfandDeriv.lean`）：修正目标陈述层 + `V*` 值弱导数桥已交付**。

* **上一轮计划的「把 `h1z_memLpTime_h1zMkTime` 升级为 `MemW1pTime 2 T (fun t =>
  h1zMkTime Ω (u t))`（`V` 值弱导数）」在数学上是假的，已放弃**。
  理由：`MemW1pTime` 的 `HasWeakDerivTime` 用 `V` 的 Hilbert 内积配对，
  展开即要求 `∀ w, ∫ φ' ⟪u(t),w⟫_{H^1_0} dt = -∫ φ ⟨u'(t),w⟩ dt`；
  而 `h1zMk_inner` 给出 `⟪h1zMk p, h1zMk q⟫_V = ∫_Ω p₁q₁ + Σ_i ∫_Ω ∂_i p₁ ∂_i q₁`，
  故左端的配对是 `H^1_0` 内积，而 `HasWeakDerivTimeHneg1` 给的是 `L²` 内积。
  取 `u(t) = a(t)φ₁ + b(t)φ₂`（`φ₁, φ₂` 在 `L²` 中正交、在 `H^1_0` 中不正交）：
  `HasWeakDerivTimeHneg1` 成立（`v(t) = a'(t)φ₁ + b'(t)φ₂`），但上述 `H^1_0`
  配对恒等式要求 `L²` 与 `H^1_0` 两个 Gram 矩阵在 `span{φ₁,φ₂}` 上相等，矛盾。
  因此 `moreCalculus` 的假设**不可能**给出 `V` 值弱导数，磨光必须在 `V*` 中做。

* **`V*` 值弱导数桥已交付（`GelfandDeriv.lean`，零 `sorry`）**：
  - `osp_gelfandEmbed : V →L[ℝ] V*`（Gelfand 嵌入 `ι W = (W' ↦ ⟪W, W'⟫_{L²})`）
    及其求值公式、压缩性 `‖ι W‖_{V*} ≤ ‖W‖_V`；
  - `h1z_memLpTime_gelfandEmbed`：`t ↦ ι (h1zMkTime Ω (u t)) ∈ L²(0,T;V*)`
    （**无条件**成立，只用 `MemL2H1ZeroTime`）；
  - **`osp_h1z_gelfand_weakDeriv`（主交付）**：对一切 `φ ∈ C_c^∞(0,T)`、`W ∈ V`，
    `(∫₀^T φ'(t) • ι(U(t)) dt) W = -∫₀^T φ(t)·(F(t) W) dt`，
    其中 `U(t) = h1zMkTime Ω (u t)`、`F(t) = h1zVStarRep Ω (v t)`。
    左端是真正的 `V*` 值 Bochner 积分（可积性用 `φ'` 的常数界 +
    `t ↦ (h1ZeroENorm Ω (u t)).toReal ∈ L²` 证明），右端只要标量积分
    （`F(t) W = v t w` a.e. 由 `h1zVStarRep_ae_apply` 得到，
    再用不要求可积性的 `integral_congr_ae` 过渡）。这就是 Lions–Magenes
    论证中「`u'` 是 `ι ∘ U` 的 `V*` 值弱导数」的精确内容，且**不需要**
    `t ↦ F(t)` 的强可测性。

* **实例缺口已补**：mathlib v4.36 在 `E →L[ℝ] ℝ` 上不能自动合成
  `ContinuousENorm`（`SeminormedAddGroup.toESeminormedAddMonoid` 的
  `TopologicalSpace` 参数在实例搜索里无法确定），导致 `Integrable` 与
  `ContinuousLinearMap.integral_apply` 对 `V*` 值函数不可用。
  `GelfandDeriv.osp_vstarContinuousENorm` 补了这条局部实例
  （`eNorm = (‖·‖₊ : ℝ≥0∞)`，与 `NNNorm.toENorm` 一致）。

* **（2026-11-28 第四轮已交付）原先的两块阻塞都已补齐**：
  1. **`V*` 值导数的 `L²(0,T;V*)` 范数界**：
     `h1zVStarRep_norm_le_hneg1ENorm`（`‖h1zVStarRep Ω v‖_{V*} ≤
     (n+1)·(hneg1ENorm Ω v).toReal`）与 `h1z_memLpTime_vstarRep`
     （`t ↦ h1zVStarRep Ω (v t) ∈ L²(0,T;V*)`）。所需的两个辅助引理是
     `osp_wkpENorm_const_mul`（`wkpENorm` 的齐次性，要穿过 `Classical.choose`
     取的代表元，用 `HasWeakDerivMulti.ae_eq`）与
     `osp_h1ZeroENorm_toReal_le` / `osp_hneg1HilbertENorm_toReal_le_hneg1ENorm`
     （两种 `H^{-1}` 范数的常数比较；常数取 `n+1`，不必是最优的 `√(n+1)`）。
  2. **`t ↦ h1zVStarRep Ω (v t)` 的强可测性**：已写进 `MemL2Hneg1Time`
     第 4 条（`TODO(statement fixed)`），用同一子模写法下的 `ospVStarRep`
     表述，与 `h1zVStarRep` 定义相等（`h1zVStarRep_eq_ospVStarRep`）。
     不靠「弱可测 ⟹ 强可测」（Pettis + `V*` 可分性在 mathlib v4.36 都不存在）。

  由这两条得到 `h1z_gelfand_hasWeakDerivTime`（`V*` 值弱导数的 **Bochner 形式**）
  与 `h1z_gelfand_memW1pTime`（`ι ∘ U ∈ W^{1,2}(0,T;V*)`，见
  `GelfandDeriv.lean`）。也就是说 `ι ∘ U` 的 `V*` 值弱导数已经是
  `HasWeakDerivTime` 意义下的真等式，不再只是逐元素形式。

  **仍未做的**：真正的磨光（见本条下面第 2 块的说明）。它与上面两条无关，
  是独立的基础设施工作量。
* **第 2 块（`V` 值磨光）本轮未做，且原计划的入口需修正**：
  `h1z_translation_continuity` 的假设是 `MemW1pTime 2 T U`（`U : ℝ → V` 的
  `V` 值弱导数），而上面已说明这个前提对 `U = h1zMkTime Ω (u t)` **不成立**。
  正确入口是：由 `osp_h1z_gelfand_weakDeriv` 得 `V*` 值弱导数，再用
  `ι ∘ U ∈ L²(0,T;V*)` 的平移连续性（对 `MemLpTime 2 T (fun t => ι(U t))` 直接做，
  不经过连续代表元）证 `ρ_ε * (ι ∘ U) → ι ∘ U`，随后用
  `h1z_cauchy_estimate_uniform` 对 `u_ε = riesz(ρ_ε * (ι ∘ U))` 取 `C([0,T];L²)` 极限。

**本轮进展：分析部分已全部搬进抽象定理**（见 `二·五` 节）。

* `osp_w1pTime_calculus`：Banach 空间值 `u ∈ W^{1,p}(0,T;X)` 的连续代表元绝对连续、
  a.e. 导数等于弱导数、满足微积分基本定理。原阻塞「`AbsolutelyContinuousOnInterval`
  与 `HasDerivAt` 的桥接」已消除：
  `osp_absolutelyContinuousOnInterval_of_eq_add_intervalIntegral` 给出
  「FTC 表示 ⟹ 绝对连续」，`osp_ae_hasDerivAt_of_eq_add_intervalIntegral` 给出
  「FTC 表示 ⟹ a.e. 导数」。
* `osp_hilbertMoreCalculus`：`X` 为实 Hilbert 空间时，代表元 `ut` 满足
  `AbsolutelyContinuousOnInterval (fun t => ‖ut t‖ ^ 2) 0 T`、
  a.e. `HasDerivAt (fun τ => ‖ut τ‖ ^ 2) (2 * inner ℝ (v t) (ut t)) t`，以及配对恒等式
  `‖ut t‖ ^ 2 = ‖ut s‖ ^ 2 + ∫_s^t 2 * inner ℝ (v τ) (ut τ) dτ`。
  **这就是 (ii) 的全部数学内容**：证明只用 `abstractCalculus` 的连续代表元 +
  链式法则 `HasDerivAt.norm_sq` + 绝对连续性估计
  `osp_absolutelyContinuousOnInterval_norm_sq`，不需要空间磨光，也不需要
  `H^{-1}` 值磨光的收敛性（原阻塞中的磨光路线已被完全绕开）。
* `osp_lpMoreCalculus`：把上一条用到 `X = Lp ℝ 2 (volume.restrict Ω)`，得到 (ii) 在
  `L²(Ω)` 值函数上的**逐字版本**（`t ↦ ((l2ENorm Ω (Ut t)).toReal) ^ 2` 绝对连续、
  a.e. 导数 `2 * inner ℝ (V t) (Ut t)`、配对恒等式）。

**本轮修复了陈述层（编码层）的可测性缺口**（`TODO(statement fixed)`）：

1. `MemL2H1ZeroTime` 补了 `t ↦ [u t]` 作为 `L²(Ω)` 值函数的 `AEStronglyMeasurable`
   （用 `h1ZeroLp` 把 `MemLp.toLp` 补成总函数），以及 `(t,x) ↦ u(t,x)` 关于乘积测度
   `(volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)` 的强可测性。
   由前者可推出 `MemLpTime 2 T (fun t => h1ZeroLp Ω (u t))`
   （`osp_memLpTime_h1ZeroLp`），即 `t ↦ [u t] ∈ L²(0,T;L²(U))`。
   旧定义只有实值半范数 `t ↦ ‖u(t)‖_{H^1_0}` 的 `L²` 条件，推不出取值强可测性。
2. `MemL2Hneg1Time` 补了取值层弱可测性 `∀ w, AEMeasurable (fun t => v t w)`。
   `H^{-1}(U)` 在本项目中没有 bundled 赋范结构，故用弱可测性编码
   「`H^{-1}` 值函数强可测」。
3. **（2026-11-28 第二轮补）** `MemL2H1ZeroTime` 又补了**每个一阶分量**的强可测性
   `∀ i : Fin n, AEStronglyMeasurable (fun t => h1ZeroLp Ω (weakDerivRep (u t) i))`
   （`TODO(statement fixed)`）。第 1 条只编码了零阶类，磨光路线需要的是
   `imgH (u t) = (⟦u t⟧, ⟦∂₁u t⟧, …, ⟦∂ₙu t⟧)` 的**全部**坐标；
   由它推出 `osp_memLpTime_h1ZeroLp_deriv`：每个 `i` 有
   `MemLpTime 2 T (fun t => h1ZeroLp Ω (weakDerivRep (u t) i))`。

**剩余的精确阻塞（不是可测性，而是 `H^{-1}` 与 `L²` 之间的三元组结构）**。

必须纠正上一轮的两处判断：

* **「配对延拓到 `L²`」在数学上是错的**。`H^{-1}(U) ⊄ L²(U)`：取
  `g ∈ L²(U) \ H^1(U)`（例如 `U = (0,1)`、`g = 1_{(0,\frac{1}{2})}`），则
  `f(w) = -∫_U g ∂_1 w`（`w ∈ H^1_0(U)`）属于 `H^{-1}(U)`：
  `|f w| ≤ ‖g‖_{L²} ‖w‖_{H^1_0}`，且在 `H^1_0` 上线性；但 `f` 不是任何 `L²` 函数的
  内积——若有 `h ∈ L²` 使 `f w = ∫ h w` 对一切 `w ∈ C_c^∞(U)` 成立，则由弱导数的定义
  `∫ h w = -∫ g ∂_1 w = ∫ (∂_1 g) w` 得 `∂_1 g = h ∈ L²`，即 `g ∈ H^1`，矛盾。因此一般**不存在** `V t ∈ L²(U)`
  使 `v t w = ⟪V t, w⟫` 对一切 `w ∈ H^1_0` 成立。所以 `osp_lpMoreCalculus` 的假设
  `V : ℝ → Lp ℝ 2 (volume.restrict Ω)`（即 `u' ∈ L²(0,T;L²)`）**严格强于**
  `MemL2Hneg1Time` + `HasWeakDerivTimeHneg1`（后者只给 `u' ∈ L²(0,T;H^{-1})`）；
  它不是 (ii) 的「逐字版本」。
* **「分析部分已全部证出」也不准确**。`osp_hilbertMoreCalculus` /
  `osp_lpMoreCalculus` 证明的是「`X` 值函数的 `X` 值弱导数」的抽象微积分；
  从 `L²(0,T;H^1_0) × L²(0,T;H^{-1})` 到它的桥接正是内容为
  **Lions–Magenes（Gelfand 三元组）** 的定理：若 `u ∈ L²(0,T;V)`、
  `u' ∈ L²(0,T;V*)`（`V = H^1_0 ⊂ H = L² ⊂ V*`），则 `t ↦ ‖u(t)‖²_H` 在 `[0,T]` 上
  绝对连续、a.e. 导数 `2 ⟨u'(t), u(t)⟩_{V*,V}`。标准证明在 `V` 中磨光：
  `u_ε = ρ_ε * u ∈ C^∞([0,T];V)`、`u_ε' = ρ_ε * u'`，对 `u_ε` 用链式法则
  （`V*`–`V` 配对是标量），再由
  `‖u_ε(t) - u_δ(t)‖²_H ≤ ‖u_ε(0) - u_δ(0)‖²_H
     + 2 ∫_0^t ‖u_ε'(s) - u_δ'(s)‖_{V*} ‖u_ε(s) - u_δ(s)‖_V ds`
  得 `u_ε` 在 `C([0,T];H)` 中 Cauchy，最后把 `∫⟨u_ε', u_ε⟩` 的极限与 `∫⟨u', u⟩`
  比较（需要 `u_ε → u` 于 `L²(0,T;V)`、`u_ε' → u'` 于 `L²(0,T;V*)`）。
  整条路线把 `V = H^1_0` 当作 **bundled 赋范空间**：磨光、Bochner 积分、算子范数
  都在 `V` 上做。本文件是谓词编码——`MemWkp0On 2 1 Ω` 只是函数上的谓词，
  `wkpENorm`/`h1HilbertENorm` 只是 `ℝ≥0∞` 值半范数，没有 `H^1_0` 的
  `NormedAddCommGroup`/`InnerProductSpace`/`CompleteSpace` 实例，也没有 `V*` 的
  范数空间。**这是剩余工作的本质，不是记号问题。**

陈述本身**未被证伪**：Lions–Magenes 定理保证它为真，且配对 `v t (ut t)` 只需要
`ut t ∈ H^1_0`（a.e. `t` 成立），不需要 `v t ∈ L²`。

**已证的条件化归约（本轮新增）**：`osp_moreCalculus_core_of_lpDeriv`。它证明：若存在
`V : ℝ → L²(Ω)`（`V ∈ L²(0,T;L²(U))`）使 `t ↦ [u t]` 的时间弱导数为 `V`，且
`V` 在 `H^1_0(U)` 上实现 `v`（`v t w = ⟪V t, [w]⟫`，`w ∈ H^1_0(U)`，a.e. `t`），
则 (i)(ii) 成立。故剩余缺口**恰好**是「`u'` 是否有 `L²(0,T;L²(U))` 的代表元」，
即下面的 Lions–Magenes 论证；陈述层的可测性缺口已不再阻碍 (i)(ii)。

**2026-11-28 新增（`H1ZeroTriple.lean`：Lions–Magenes 的地基已就位）**。
`V = H1ZeroSpace Ω` 上的下列工具已证（零 `sorry`）：

* `h1zToL2 : V →L[ℝ] L²(Ω)` 及其单射性（`h1zToL2_injective`），
  即「`⟦u⟧ = 0 ⇒ u = 0`」（`h1z_eq_zero_of_apply_zero`、
  `h1z_succ_eq_zero_of_zero_eq_zero`）；`h1zClosedToL2_injective` 同理；
* `h1zL2ToDual : L²(Ω) →L[ℝ] V*`（`V* = H1ZeroSpace Ω →L[ℝ] ℝ`）与压缩性
  `‖h‖_{V*} ≤ ‖h‖_{L²}`（`h1zL2ToDual_norm_le`），三层压缩链
  `‖f‖_{V*} ≤ ‖⟦f⟧‖_{L²} ≤ ‖f‖_V`（`h1zVStarNorm_le`），
  配对界 `|⟪⟦f⟧, ⟦v⟧⟫| ≤ ‖f‖_{V*}‖v‖_V`（`h1z_abs_inner_le_vStarNorm`）；
* 磨光 Cauchy 估计的能量内核：`h1z_energy_estimate`、`h1z_cauchy_estimate`、
  `h1z_cauchy_estimate_uniform`（`L^∞(0,T;L²)` 形式）
  `‖⟦w(t)-z(t)⟧‖² ≤ ‖⟦w(0)-z(0)⟧‖² + 2∫₀^T ‖w'(s)-z'(s)‖_{V*}‖w(s)-z(s)‖_V ds`。

**磨光路线的前置条件：一阶分量的可测性已补齐（2026-11-28 第二轮）**。
`MemL2H1ZeroTime` 现在对每个 `i` 都给出 `t ↦ [∂_i u t]` 的 `L²(Ω)` 值强可测性
（第 3 条可测性条件），故 `imgH (u t)` 的全部 `n+1` 个坐标都强可测
（`osp_memLpTime_h1ZeroLp`、`osp_memLpTime_h1ZeroLp_deriv`）。

**仍缺的（按重要性排序）**：

(a) **`imgH` 层的强可测性搬运**。磨光要在 `V = H1ZeroSpace Ω` 中做，需要
    `MemLpTime 2 T (fun t => h1zMk Ω ⟨u t, hwkp t⟩)`，即 `u ∈ L²(0,T;V)`。
    现有的是「每个坐标强可测」，缺的是「分量强可测 ⟹ `PiLp 2 (Fin (n+1) → L²)` 值
    强可测」与「环境空间强可测 + 取值落在闭子模 ⟹ 子类型值强可测」两个搬运算子。
    它们不能走 `Measurable`/`BorelSpace` 路线：Mathlib v4.36 **没有**
    `MeasurableSpace` 的 `Lp` 实例（`Lp` 只有 `NormedAddCommGroup`），
    故必须用 `SimpleFunc` 逼近直接构造（子模情形还要用闭凸集上的 1-Lipschitz
    投影把简单函数的取值拉回子模）。
(b) **`ContDiffBump` 的 `V` 值 Bochner 卷积**：`Ut_ε = ρ_ε * Ut`、
    `Ut_ε' = ρ_ε * Ut'`（后者取值于 `V*`，本文件已给出 bundled `V*`：
    `h1zVStarRep`）。
(c) **平移连续性**：`‖τ_h Ut - Ut‖_{L²(0,T;V)} → 0`、`‖τ_h Ut' - Ut'‖_{L²(0,T;V*)} → 0`
    （由 (a) 才可陈述；本工程已有 `fk_translate_le`
    （`Compactness.lean`，`W^{1,p}` 的定量平移模）与
    `lpTools_tendsto_eLpNorm_sub_translation`（`LpTools.lean`）可复用）。
(d) 收敛 `Ut_ε → Ut` 于 `L²(0,T;V)`、`Ut_ε' → Ut'` 于 `L²(0,T;V*)`，
    再由 `h1z_cauchy_estimate_uniform` 得 `C([0,T];L²)` 中的 Cauchy 性。

其中 (a) 是当前唯一的**编码/基础设施**障碍，(b)(c)(d) 是在 (a) 之后的标准磨光工作。

`TODO(proof)` 的补齐路线：

1. 构造 bundled 的 `H1Zero`：以 `imgFun` 的像（`ambientSubmodule`）或
   `MemWkp0On` 子模为载体，用 `h1HilbertENorm` 的内积给出 `InnerProductSpace`，
   再由 `H1Amb` 的闭子空间 + `imgFun` 的等距性搬运完备性；
2. 在 `V` 中磨光：用本轮补上的取值强可测性定义 Bochner 积分
   `u_ε(t) = ∫ ρ_ε(t-s) • u(s) ds`，用 `MemL2Hneg1Time` 的弱可测性定义
   `u_ε'(t) = ∫ ρ_ε(t-s) • v(s) ds`，并证明 `u_ε'` 确是 `u_ε` 的时间弱导数；
3. 用上述 Cauchy 估计得 `u_ε → ut` 于 `C([0,T];H)`，把 `∫⟨u_ε', u_ε⟩` 的极限与
   `∫⟨u', u⟩` 比较，完成 (ii)；(i) 随代表元 `ut` 得到。
   **(iii) 的极大值估计必须在 `V` 尺度上做**：对 `V` 值的 `u` 用抽象微积分得
   `max ‖ut t‖_V ≤ C(‖u‖_{L²(0,T;V)} + ‖u'‖_{L²(0,T;V*)})`，再用 `‖·‖_H ≤ ‖·‖_V`。
   **不能**改用 `‖V t‖_{L²} ≤ ‖v t‖_{H^{-1}}`：这个不等式是反的——由 `H^1_0 ⊂ L²`
   稠密，`L²` 的对偶嵌入 `H^{-1}` 是**压缩**的，即 `‖v t‖_{H^{-1}} ≤ ‖V t‖_{L²}`
   （见 `hneg1ENorm_ofL2_le`），而 `‖V t‖_{L²}` 一般严格更大（`H^{-1}` 中元素可以没有
   `L²` 代表元）。

其中第 1、2 步是新增的独立工作量（bundled 空间 + `V` 中磨光），本轮不做，
故 `moreCalculus` 仍为 `sorry`。

**2026-11-28 第五轮（`LpTimeDense.lean`）：磨光的第一个前置已交付，仍为 `sorry`**。

新文件 `LpTimeDense.lean`（抽象赋范空间 `X` 上陈述，零 `sorry`）交付了
磨光路线的两个基础引理：

1. **连续紧支撑函数在 `L²(0,T;X)` 中稠密**：
   `osp_memLpTime_exists_continuous_eLpNorm_sub_le` /
   `osp_memLpTime_exists_continuous_eLpNorm_sub_lt`。
   它是 mathlib `MemLp.exists_hasCompactSupport_eLpNorm_sub_le` 在
   `α = ℝ`、`μ = volume.restrict (Ioo 0 T)` 处的实例化（关键是
   `osp_regular_restrict_Ioo`：`volume.restrict (Ioo 0 T)` 是正则测度）。
   **这同时就是原计划第 1 项（阶梯函数稠密）所需的全部内容**：连续紧支撑稠密
   严格强于阶梯函数稠密（后者是前者经逐段常值逼近的推论），而磨光只需要前者。
2. **平移连续性**：`osp_tendsto_eLpNorm_sub_translation`
   （`f ∈ L²(ℝ;X)` 时 `‖f (· - h) - f‖_{L²} → 0`）与
   `osp_tendsto_eLpNorm_sub_translation_restrict`（`U ∈ L²(0,T;X)` 的零延拓形式，
   即上面 (c) 的精确形式）；连续紧支撑情形
   `osp_tendsto_eLpNorm_sub_translation_of_continuous` 用**一致连续性 + 紧支撑**
   证明，不用控制收敛定理，也不需要 `ContinuousENorm X`。
   实例化：`h1z_tendsto_eLpNorm_sub_translation_mkTime`
   （`U = fun t => h1zMkTime Ω (u t)`，由 `h1z_memLpTime_h1zMkTime`）。

**仍然缺的（磨光本体，按依赖顺序）**：

* (b) `X` 值 Bochner 卷积 `U_ε = ρ_ε * U` 与 `U_ε' = ρ_ε * F`（`ρ_ε` 取
  `(2ε)⁻¹·1_{(-ε,ε)}` 之类的概率密度即可，不必光滑）；
* 收敛 `eLpNorm (U_ε - U) 2 → 0`：需在 `U_ε t - U t = ∫ ρ_ε (t - s) (U s - U t) ds`
  上用 Jensen（`(∫ ρ g)² ≤ ∫ ρ g²`）与 Tonelli
  （被积函数是**实值** `‖U s - U t‖²`，故只需该实值函数的可测性，
  不需要 `X` 上的可测空间结构），最后用上面第 2 条的平移连续性收尾；
* (d) `C([0,T];L²)` 中的 Cauchy 性与极限（`h1z_cauchy_estimate_uniform` + Hölder）；
* (iii) 的极大值估计（在 `V` 尺度上做）。

即：原 `TODO(proof)` 的**第 1 步（稠密性）与 (c)（平移连续性）已完成**，
剩余恰好是 `V` 值卷积本体与 `C([0,T];L²)` 收尾。

**2026-11-28 第六轮（`Minkowski.lean` + `MollifyTime.lean`）：磨光第 1 步已交付，仍为 `sorry`**。

新文件 `Minkowski.lean`（4 条，零 `sorry`）交付**加权 Jensen / Minkowski 积分不等式**
（mathlib v4.36 无；已 `grep` 确认 `MeasureTheory` 里只有要求 `IsProbabilityMeasure μ`
的无权重 `ConvexOn.map_integral_le`，而磨光需要 `volume.withDensity ρ` 形式）：

* `mink_integral_variance_eq`：`∫ ρ (f - c)² = ∫ρf² - 2c∫ρf + c²∫ρ`（方差恒等式）；
* `mink_integral_mul_sq_le`：`(∫ρf)² ≤ (∫ρ)(∫ρf²)`；
* `mink_integral_mul_sq_le_one`：`∫ρ = 1` 时 `(∫ρf)² ≤ ∫ρf²`；
* `mink_norm_integral_sq_le`（**主交付，磨光实际使用的版本**）：
  `‖∫ x, ρ x • G x‖² ≤ ∫ x, ρ x ‖G x‖²`（`ρ ≥ 0`、`∫ρ = 1`、`G` 取值于任意实赋范空间）。

证明**不用**凸性 Jensen，改用方差恒等式：对一切 `c` 有
`0 ≤ ∫ρ(f-c)² = ∫ρf² - 2c∫ρf + c²∫ρ`，取 `c = (∫ρf)/(∫ρ)` 即得；`∫ρ = 0` 时
用 `c = (F+1)/(2I)` 反证 `I = 0`。`G` 的取值空间只需
`NormedAddCommGroup` + `NormedSpace ℝ`，**不需要**可测空间结构，也不需要
`ContinuousENorm`（后者在 `V* = E →L[ℝ] ℝ` 上无法合成）。

新文件 `MollifyTime.lean`（4 条，零 `sorry`）交付磨光本体的一半：

* `osp_aestronglyMeasurable_prod_sub` / `osp_aestronglyMeasurable_prod_norm` /
  `osp_aestronglyMeasurable_prod_norm_sq`：`(t,s) ↦ ‖U s - U t‖²` 关于乘积测度
  `volume.prod volume` **强可测**。这是第二步 Tonelli 的唯一前置缺口，
  上一轮曾把它列为「必须用 `SimpleFunc` 逼近直接构造」的障碍；实际只需
  `Measure.quasiMeasurePreserving_fst` / `_snd` 与
  `AEStronglyMeasurable.comp_quasiMeasurePreserving`（`QuasiMeasurePreserving` 的
  绝对连续性 `ν univ • μ ≪ μ` 恒成立，**不要求**乘积测度有限）。值域 `X` 仍然
  不需要 `MeasurableSpace` 实例。
* `ospTimeMollify ρ U t = ∫ s, ρ (t - s) • U s ds`：Bochner 卷积本体（上一轮的 (b) 定义部分）。
* `ospTimeMollify_norm_sub_sq_le`（**点态范数压缩**，磨光的核心估计）：
  `‖(ρ*U) t - U t‖² ≤ ∫ s, ρ (t - s) ‖U s - U t‖² ds`，
  其中 `ρ ≥ 0`、`ρ ≤ M`、`ρ = 0` 当 `r < |h|`、`ρ` 连续、`∫ρ = 1`。
  **无额外可积性假设**：所需可积性全部由「`ρ` 有界 + 支在 `closedBall 0 r`」+
  `U ∈ L²` 推出（在 `I = Icc (t-r) (t+r)` 上用 `MemLp.integrable_norm_rpow` 与
  有限测度上 `L² ⊆ L¹`，区间外用 `Set.indicator` 化归）。证明用
  `∫ s, ρ(t-s) • U t = (∫ s, ρ(t-s)) • U t = U t`（`integral_sub_left_eq_self`）
  与 `mink_norm_integral_sq_le`。
* `h1z_mollify_norm_sub_sq_le`：上一条在 `V = H1ZeroSpace Ω` 上的落地形式
  （`U = ospTimeZeroExtend T (fun s => h1zMkTime Ω (u s))`，`MemLp` 由
  `osp_memLp_ospTimeZeroExtend_iff` + `h1z_memLpTime_h1zMkTime` 给出）。

**剩余的精确缺口（第六轮结束时）**，按依赖顺序：

1. **第二步的 Tonelli 与换元**：对 `t` 积分并换元 `h = t - s`，得
   `‖U_ε - U‖²_{L²(0,T;V)} ≤ ⨆_{|h| ≤ r} ‖U(·-h) - U‖²_{L²(ℝ;V)}`，
   再用 `osp_tendsto_eLpNorm_sub_translation_restrict` 取 `r → 0` 的极限。
   此步**已无概念障碍**（乘积可测性由 `osp_aestronglyMeasurable_prod_norm_sq` 给出），
   只剩 `lintegral_lintegral_swap` + `measurePreserving_sub_left` 的机械工作
   与 `ℝ≥0∞` 上 `sSup`/`rpow` 的算术。
2. **第三步**：`ContDiffBump.normed` 的具体核（`∫ = 1`、`ContDiff ℝ ⊤`、支集半径
   `ε * ψ.rOut`、界 `‖ψ‖_∞ / ∫ψ`）；`(ρ_ε * U)' = ρ_ε * F`，用
   `h1z_gelfand_hasWeakDerivTime`（`GelfandDeriv.lean` 的 `V*` 值 Bochner 形式
   弱导数）与 Riesz 同构 `V ≃ V*` 把 `V*` 值导数搬回 `V`。
3. **第四步**：`h1z_cauchy_estimate_uniform` + Hölder 取 `C([0,T];L²)` 的 Cauchy 性与
   极限（`t = 0` 处的边界项用「对 `t₀ ∈ (0,T)` 平均」处理）；比较
   `∫⟪u_ε', u_ε⟫` 与 `∫⟪u', u⟫` 的极限；(iii) 的极大值估计在 `V` 尺度上做。

即：**磨光路线的两个解析内核（Minkowski 与点态范数压缩）与全部可测性前置已就位**，
剩余是 Tonelli/换元、`ContDiffBump` 核的具体化、导数搬移与 `C([0,T];L²)` 收尾。

**2026-11-28 第七轮（`MollifyL2.lean`，577 行，零 `sorry`）：磨光第二步完成**。

新文件 `MollifyL2.lean`（`import` 已加进 `Chapter5.lean`）交付：

* `osp_integrable_of_bounded_support` / `osp_integrable_mollify_kernel_sq`：
  磨光核与加权核 `s ↦ ρ (t - s) ‖U s - U t‖²` 的可积性；
* `osp_lintegral_eNorm_sq_mollify_le`（**磨光第二步的解析核心**）：
  `∫⁻ t ‖(ρ*U) t - U t‖ₑ² ≤ ∫⁻ u, ofReal(ρ u) ∫⁻ s ‖U s - U (u+s)‖ₑ²`。
  证明链：点态压缩（`ospTimeMollify_norm_sub_sq_le`）→
  `ofReal_integral_eq_lintegral_ofReal` → `ENNReal.ofReal_mul`/`ofReal_pow` →
  Tonelli（`lintegral_prod`）→ 剪切换元（`measurePreserving_add_prod`，
  即 `(u,s) ↦ (u+s,s)`）→ `lintegral_const_mul''`；
* `osp_tendsto_lintegral_eNorm_sq_mollify`：对任意核族（`r > 0` 时 `0 ≤ ρ r ≤ M r`、
  `∫ ρ r = 1`、`r < |h| ⇒ ρ r h = 0`、连续）
  `∫⁻ t ‖(ρ r*U) t - U t‖ₑ² → 0`（`r ↓ 0`）。证明：平移连续性
  （`osp_tendsto_eLpNorm_sub_translation`）给出 `G u = ∫⁻ s ‖U s - U (u+s)‖ₑ² → 0`
  （`G u` 是 `eLpNorm` 的平方，`eLpNorm_nnreal_pow_eq_lintegral`）；对 `a > 0` 取 `δ` 使
  `|u| < δ ⇒ G u ≤ a`，则 `r < δ` 时支集内 `G u ≤ a`、支集外 `ρ r u = 0`，
  故积分 `≤ a ∫⁻ ofReal(ρ r) = a`；
* **具体核族** `ospBump ε`（`rIn = ε/2`、`rOut = ε`）与
  `ospKernel ε = (ospBump ε).normed volume`：`0 ≤ ospKernel ε`、
  `Continuous (ospKernel ε)`、`ContDiff ℝ (↑(⊤ : ℕ∞)) (ospKernel ε)`、
  `∫ h, ospKernel ε h = 1`、`ε < |h| ⇒ ospKernel ε h = 0`、
  `ospKernel ε h ≤ (∫ x, ospBump ε x)⁻¹`；
* `h1zMollifyTime T ρ u = ospTimeMollify ρ (ospTimeZeroExtend T (h1zMkTime ∘ u))`
  与 `h1z_tendsto_lintegral_eNorm_sq_mollify_bump`：上述具体核族在
  `V = H^1_0(Ω)` 上的落地形式
  `∫⁻ t ∈ (0,T), ‖h1zMollifyTime ε u t - U t‖ₑ² → 0`（`ε ↓ 0`）。

**第七轮结束时剩余的精确缺口**（按依赖顺序，第八轮的更新写在每一项下）：

1. **`eLpNorm` 形式**：把 `∫⁻ t∈(0,T) ‖·‖ₑ² → 0` 升级为
   `eLpNorm (h1zMollifyTime ε u - U) 2 (volume.restrict (Ioo 0 T)) → 0`。
   缺的引理：`t ↦ ospTimeMollify ρ U t` 的**连续性**（`ρ` 连续、`U ∈ L¹`，
   控制收敛 + 磨光核的平移有界性），由此得 `AEStronglyMeasurable`；
   以及 `eLpNorm f 2 μ = (∫⁻ ‖f‖ₑ²)^(\frac{1}{2})` 的 rpow 算术
   （由 `∫⁻ ‖f‖ₑ² ≤ min 1 a²` 推 `eLpNorm ≤ a`）。
   **→ 第八轮已完成**（`MollifyELp.lean`，311 行，零 `sorry`）：
   `osp_continuous_ospTimeMollify`、`osp_aestronglyMeasurable_ospTimeMollify`、
   `osp_eLpNorm_le_of_lintegral_rpow_le`、`osp_tendsto_eLpNorm_mollify(_restrict)`、
   `h1z_continuous_h1zMollifyTime`、`h1z_tendsto_eLpNorm_mollify_bump`
   （即 `eLpNorm (h1zMollifyTime ε u - U) 2 (volume.restrict (Ioo 0 T)) → 0`）。
2. **导数搬移**：`(ρ_ε * U)' = ρ_ε * F`。
   * **`V` 尺度的一半已完成**（第八轮，`MollifyDeriv.lean`，427 行，零 `sorry`）：
     `osp_hasDerivAt_ospTimeMollify` 给出**逐点**恒等式
     `HasDerivAt (ospTimeMollify ρ U) (ospTimeMollify (deriv ρ) U t) t`
     （对**每个** `t : ℝ`，没有边界项：`t` 只出现在核的平移里；证明是把差商写成
     积分后对 `x → t` 用控制收敛定理，控制函数用中值定理 `osp_abs_slope_le`），
     及其 `V` 值落地 `h1z_hasDerivAt_h1zMollifyTime` 与导数连续性
     `h1z_continuous_deriv_h1zMollifyTime`。这正是
     `h1z_cauchy_estimate_uniform` 的 `HasDerivAt` / `ContinuousOn w'` 假设。
     `ospKernel_deriv_eq_zero`、`ospKernel_deriv_bound` 给出导数核的支集与一致界。
   * **剩余的一半**：把 `ι (U_ε'(t))` 与 `(ρ_ε * F)(t)` 在 `V*` 中比较
     （`ι = osp_gelfandEmbed`）。**注意：逐点比较在 `t` 靠近 `0`、`T` 时不成立**：
     零延拓在边界处的跳跃贡献为 `ρ_ε(t) · W(0)`、`ρ_ε(t-T) · W(T)`
     （`W = ι ∘ U`；标量反例 `g = 1_{(0,T)}` 给出 `(ρ'*g)(t) = ρ(t) - ρ(t-T) ≠ 0`
     而 `ρ*g' = 0`）。正确的不等式是**在 `(0,T)` 上 a.e.**：对 `φ ∈ C_c^∞(0,T)`，
     `∫_t φ ι(U_ε') = ∫_t φ (ρ_ε' * W) = -∫_t φ' (ρ_ε * W) = -∫_t φ (ρ_ε * Z)`，
     最后一步用 `W` 的弱导数 `Z` 与**检验函数** `Θ = ρ_ε * φ` 作分部积分。
     **第九轮审计：上面这条「`Θ` 的支集仍含于 `(0,T)`」的论证是错的**，
     `ι(U_ε') =ᵐ[volume.restrict (Ioo 0 T)] ρ_ε * F` **为假**：`Θ = ρ_ε * φ` 把支集
     向两侧各扩张 `ε`，`supp φ ⊆ (0,T)` 推不出 `supp Θ ⊆ (0,T)`。标量反例
     （`V = H = V* = ℝ`，`T = 1`、`u = 1_{(0,T)}`、`v = 0`）：
     `U_ε(t) = ∫_{t-1}^{t} ρ_ε`，故 `U_ε'(t) = ρ_ε(t)`（`t ∈ (0,T)`），而
     `(ρ_ε * v)(t) = 0`，于是在正测度集 `(0,ε)` 上不等。
     **已交付的正确形式**（第九轮，新文件 `MollifyGelfand.lean`，零 `sorry`）：
     等式只在**离开边界层**时成立——对 `t ∈ (ε, T-ε)`，
     `h1z_gelfand_mollifyTime_deriv_eq`：
     `ι(U_ε'(t)) = ∫_{s∈(0,T)} ρ_ε(t-s) • F(s) ds`，
     以及 `h1z_vstarNorm_mollifyTime_deriv_eq`。证明直接把 `HasWeakDerivTime` 的
     检验函数取为 `φ(s) = ρ_ε(t-s)`（无需变分法基本引理）。
     **仍缺**：边界层 `(0,ε) ∪ (T-ε,T)` 上的控制。修正项 `ρ_ε(t)·ι(U(0))` 的
     `L²(0,T;V*)` 范数为 `ε^{-\frac{1}{2}}‖ρ‖_{L²(0,1)}‖ι(U(0))‖`（发散），故零延拓磨光
     在 `L²(0,T;V*)` 中**不**收敛到 `u'`；且 `C_c^∞(0,T;V)` 在 `W^{1,2}(0,T;V,V*)`
     中**不稠密**（只稠密于 `W^{1,2}_0`：`1 = (∫₀^{a_n}u_n')² ≤ a_n∫₀^{a_n}|u_n'|²`
     与 `a_n → 0` 矛盾）。因此「磨光列在 `W^{1,2}` 中 Cauchy」这条标准路线需要
     单独的边界处理，是本定理剩余的真实工作量。
3. **收尾**：`h1z_cauchy_estimate_uniform` + Hölder ⇒ `C([0,T];L²)` 的 Cauchy 性与
   极限（`t = 0` 的边界项对 `t₀ ∈ (0,T)` 平均）；`∫⟪u_ε', u_ε⟫ → ∫⟪u', u⟫`；
   (iii) 的极大值估计在 `V` 尺度上做。

注意：以上三项都只依赖**已证**内容，无需新的解析输入。

**2026-11-29 第十轮（`VStarCalculus.lean`，375 行，零 `sorry`）：对偶化交付，
`V*` 落地被实例层阻塞。**

新文件 `VStarCalculus.lean` 交付 `V*` 值微积分的**逐点对偶化**（上述缺口的编码修补）：

* `osp_absolutelyContinuousOnInterval_clm_apply`：`AC` 经连续线性泛函压到标量仍 `AC`
  （`squeeze_zero'` + `dist (W x) (W y) ≤ ‖W‖ dist x y`）；
* `osp_ae_hasDerivAt_clm_apply`：a.e. 导数压到标量（`ContinuousLinearMap.hasFDerivAt`
  + `comp_hasDerivAt`）；
* `osp_intervalIntegrable_clm_apply` / `osp_clm_eq_add_intervalIntegral_of_forall_apply`：
  区间可积性与 `ContinuousLinearMap.ext` 合一（后者用
  `ContinuousLinearMap.intervalIntegral_apply`，它直接接受 `IntervalIntegrable`，
  从而绕开 `Integrable` 的 `ContinuousENorm` 路径）；
* `osp_intervalIntegral_eq_sub_clm_apply`：**标量微积分基本定理**
  `W (w t) = W (w s) + ∫_{s..t} W (w' τ)`（可积性假设改成 `Integrable (Ioo 0 T)`，
  因为 `Integrable` 只要求 `ContinuousENorm`，在 `V*` 上可合成）；
* `osp_intervalIntegral_deriv_mul_apply_eq_sub` / `osp_integral_deriv_smul_eq_sub`：
  **`V*` 值分部积分** `∫ φ' • w = φ(b) • w b - φ(a) • w a - ∫ φ • w'`
  （逐 `W` 用 Mathlib 的 `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`，
  再 `ContinuousLinearMap.ext`）。

**落地到 `V := H1ZeroSpace Ω` 时被实例层阻塞（纯编码，非数学）**，实测：

1. `ENormedAddMonoid (H1ZeroSpace Ω →L[ℝ] ℝ)` 无法合成（`IntervalIntegrable` 的
   variable 段要求它），因此 `V*` 上不能陈述 `IntervalIntegrable`；
2. 补一条 `ENormedAddMonoid` 实例（`eNorm x = ‖x‖₊`，与 `osp_vstarContinuousENorm`
   定义相同）后 `PseudoMetrizableSpace V*` 反而不可合成（两条 `PseudoMetricSpace`
   路径分叉），故已撤回；
3. 把 `F := fun τ => h1zVStarRep Ω (v τ)` 提成独立 `def` 后，`V*` 落地的陈述可通过，
   但 elaboration 在 `isDefEq` 上超时（1M 心跳）。

**下一步（纯编码）**：把 `osp_integral_deriv_smul_eq_sub` 改写成**集合积分**形式
`∫ s in Set.Ioc a b, φ'(s) • w s = φ b • w b - φ a • w a - ∫ s in Set.Ioc a b, φ(s) • w'(s)`，
两端对偶改用 `ContinuousLinearMap.integral_apply`（只要求 `Integrable`），
可积性用 `Integrable.smul_of_top_right`；`V*` 值项一律用独立 `def` 包住。
-/
/-! **`moreCalculus` 已迁出本文件**（第十一轮，2026-12-01）。

陈述**逐字不变**，证明现位于 `MathNote/PDE/TimeCalculus/MoreCalculusDone.lean`
（路线 B：`mcGood_exists_ctimeRep` 给 `C([0,T];L²)` 代表元与 `AC` 能量，
`mcGood_moreCalculus_bound` 给极大值估计）。名字
`LeanProject.PDE.otherSpaces.moreCalculus` 与陈述完全不变；
`MathNote/PDE/Chapter5.lean` 已加 `import MathNote.PDE.TimeCalculus.MoreCalculusDone`，
故下游引用无需改动。

保留此注释是为了让交叉引用与 `git log` 能找到原位置。 -/

/-! ### 映入更好空间的映射 -/

/-- `H^m(Ω)` 的半范数 `‖w‖_{H^m}`（即 `wkpENorm 2 m`）；非成员取 `0`。 -/
noncomputable def hmENorm (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ)
    (w : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ (h : MemHkOn m Ω w), r = wkpENorm 2 m Ω w h.toMemWkpOn}

/-- **`L²(0,T;H^m(U))`**：对 a.e. `t` 有 `u(t) ∈ H^m(U)`，
`t ↦ ‖u(t)‖_{H^m(U)}` 属于 `L²(0,T)`，且 `t ↦ [u t]`（`L²(Ω)` 的类）强可测。

**`TODO(statement fixed)`：补上取值层的强可测性。** 原陈述只有前两条，
不足以套用抽象微积分：在时间方向的零测集上重排 `u` 的取值，
「`a.e. t` 有 `u t ∈ H^m(Ω)`」与「`t ↦ ‖u(t)‖_{H^m}` 属于 `L²`」都保持不变
（后者只依赖每个时刻的 `L²` 半范数），但 `t ↦ [u t]` 的强可测性会被破坏；
而抽象微积分（`osp_hilbertMoreCalculus` 等）的第一步就是要求取值强可测。
`h1ZeroLp Ω w` 是 `MemLp.toLp` 的**总函数化**（属 `L²` 时取 `L²` 类，否则取 `0`），
故第三条与 `MemL2H1ZeroTime` 中同名条件写法一致。

**仍待补（若证明需要）**：各阶弱导数类 `t ↦ [D^α u t]`（`1 ≤ |α| ≤ m`）的强可测性；
它不能由本条与 a.e. 成员性推出（弱导数代表对 `t` 的依赖没有可测性信息）。

**TODO(statement fixed)（2026-12-01）**：已按此新增加强谓词
`MemL2HmTimeMeas`（`TimeCalculus/BetterSpaceMapMeasurable.lean`）
= 本谓词 + 各阶弱导数代表 `t ↦ [D^αu(t)]` 的类强可测性
+ `Function.uncurry (hmzDerivRep Ω m u α)` 的联合强可测性；
并给出单 `α` 链所需的三条 `L²` 资料（`MemL2HmTimeMeas.toL2Data`）。
**不直接改本定义**：本谓词在 42 处被使用（含 `VStarSetIntegral.lean`），
加合取项会破坏全部使用点。 -/
def MemL2HmTime (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemHkOn m Ω (u t)) ∧
    MemLp (fun t => (hmENorm Ω m (u t)).toReal) 2 (volume.restrict (Set.Ioo 0 T)) ∧
    AEStronglyMeasurable (fun t => h1ZeroLp Ω (u t))
      (volume.restrict (Set.Ioo 0 T))

/-- **`C([0,T];H^m(U))`**：每个时刻属于 `H^m(U)`，且在 `H^m` 半范数下连续。 -/
def MemCTimeHm (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (m : ℕ)
    (ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, MemHkOn m Ω (ut t)) ∧
    ∀ t₀ ∈ Set.Icc 0 T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Set.Icc 0 T, |t - t₀| < δ →
        (hmENorm Ω m (fun x => ut t x - ut t₀ x)).toReal < ε

/-- 取值于 `H^m(U)` 的时间弱导数，对 `C_c^∞(U)` 检验：

`∫₀^T φ'(t) (u(t), w)_{L²} dt = -∫₀^T φ(t) (u'(t), w)_{L²} dt`，
对一切 `φ ∈ C_c^∞(0,T)`、`w ∈ C_c^∞(U)`。 -/
def HasWeakDerivTimeAgainst (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
    Function.support φ ⊆ Set.Ioo 0 T →
    ∀ w : EuclideanSpace ℝ (Fin n) → ℝ, TestFunction Ω w →
      (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, u t x * w x)) =
        -(∫ t in Set.Ioo 0 T, φ t * (∫ x in Ω, v t x * w x))

/-! **映入更好空间的映射**（`theorem:ch05-更好空间映射`）—— **旧陈述存档（2026-12-01）**。

⚠️ 本段原来声明的 `theorem betterSpaceMap`（`MemL2HmTime` 非零迹版，证明体是 `sorry` 占位）
已**整块删除**：该陈述在本库的编码下不可证，且非零迹时**为假**
（`C_c^∞(Ω)` 在 `H^{m+2}(Ω)` 中不稠密，见 `BetterSpaceMapFinal.lean` 模块 docstring
的三条理由）。零迹版陈述与证明已迁至 `TimeCalculus/BetterSpaceMapFinal.lean`
（`otherSpaces.betterSpaceMap_zeroTrace` / `betterSpaceMap_zeroTrace_of_V`）。

**2026-12-03 更新：本文件 0 个 `sorry`，全工程也 0 个 `sorry`。**
`BetterSpaceMapFinal.betterSpaceMap_LMInput`（Evans 定理 4 的解析内核
`BetterSpaceMapLMInput`：Lions–Magenes 逐 `α` 连续代表元 + a.e. 弱导数性 + 一致极大值
估计）**已经证明**；其两条 v-槽可测性假设 `hN`/`hVstar` 也已由
`MemL2HmZeroTimeMeas` 推出（`BetterSpaceMapVStarMeas.lean`，2026-12-03）。
`betterSpaceMap` 的零迹版**已证完**；非零迹版仍未形式化（缺迹空间/`H^m` 尺度三元组）。

以下保留删除前的 AUDIT 记录。

设 `U` 开、有界，`m ≥ 0`，`u ∈ L²(0,T;H^{m+2}(U))`，`u' ∈ L²(0,T;H^m(U))`。则

(i) 在一个零测集上重新定义后 `u ∈ C([0,T];H^{m+1}(U))`；
(ii) `max_{0≤t≤T} ‖u(t)‖_{H^{m+1}(U)} ≤ C(‖u‖_{L²(0,T;H^{m+2}(U))} + ‖u'‖_{L²(0,T;H^m(U))})`，
   `C` 只依赖于 `T`、`U`、`m`。

**关于假设**：Evans 还要求 `∂U` 光滑（用于扩张定理 `theorem:ch05-扩张定理`）。
本项目没有发展边界正则性，故此处只假设 `Ω` 开、有界；陈述因此**强于** LaTeX。

**AUDIT（假设比 Evans 弱；2026-12-03：零迹版已证，以下为历史记录）**。

* **Evans 原文的假设**（核对本工程 `LaTeX Project/MathNote/Partial Differential
  Equations(Evans)/contents/Chapter-05/section-09.tex` 中
  `theorem:ch05-更好空间映射` 一条）：`U` 开、有界、**`∂U` 光滑**，`m ≥ 0` 为整数，
  `u ∈ L²(0,T;H^{m+2}(U))`，`u' ∈ L²(0,T;H^m(U))`；结论是
  `u ∈ C([0,T];H^{m+1}(U))` 与
  `max_{0≤t≤T}‖u(t)‖_{H^{m+1}(U)} ≤ C(‖u‖_{L²H^{m+2}} + ‖u'‖_{L²H^m})`。
  本文件的陈述只假设 `Ω` 开、有界，**少了 `∂U` 光滑**。
* **旧审计的反例无效**。旧结论用「`Ω = (0,1)`、`v(x) = x`、`m = 0` 时
  `‖v'‖²_{L²} = 1` 而 `‖v‖_{L²}‖v''‖_{L²} = 0`」说明陈述为假。这个论证不成立：
  (a) `Ω = (0,1)` 的边界光滑，**满足** Evans 的全部假设，因此不可能是 Evans 定理的反例；
  (b) 上述不等式是**逐点插值不等式** `‖v'‖² ≤ ‖v‖‖v''‖`，而定理的估计是
  **时间积分**的：对 `u(t,x) = a(t)v(x)`，定理给出
  `max_t |a(t)|·‖v‖_{H¹} ≤ C(‖a‖_{L²(0,T)}‖v‖_{H²} + ‖a'‖_{L²(0,T)}‖v‖_{L²})`，
  右端含 `‖a‖_{L²}`、`‖a'‖_{L²}`，而 `max_t|a(t)| ≤ |a(0)| + ∫_0^T |a'| ≤ √T‖a'‖_{L²}`
  （当 `a(0) = 0`），故逐点插值不等式的失效被时间方向的估计吸收，不构成矛盾。
  旧审计把「某条证明路线中的一步不成立」误当成了「定理为假」。
* **真实的阻塞是工具缺失，而非陈述可能为假**。按 Hilbert 三元组
  `H^{m+1}(Ω) ⊂ H^m(Ω) ⊂ H^{m-1}(Ω)` 的标准（Lions–Magenes 型）论证：对 `|α| = m+1`，
  `D^α u ∈ L²(0,T;H¹(Ω)) = L²(0,T;V)` 且 `(D^αu)' = D^αu' ∈ L²(0,T;H^{-1}(Ω)) = L²(0,T;V*)`
  （`u' ∈ L²(0,T;H^m)` 再取 `m+1` 个导数落在 `H^{-1}`）；对 `V = H¹(Ω)` 用「抽象微积分」
  即得 `D^αu ∈ C([0,T];L²(Ω))` 及估计，对 `|α| = m+1` 求和即得结论。Evans 引入 `∂U` 光滑
  与扩张定理，只是为了把论证搬到 `H^1_0 ⊂ L² ⊂ H^{-1}` 这一具体三元组上。因此本陈述
  **未被证伪**，而且很可能**无需** `∂U` 光滑即为真。本文件不修改陈述（没有反例，也没有
  需要排除的退化情形）。**2026-12-03 更新：以下「精确阻塞」是历史记录，现均已由
  `BetterSpaceMapFinal.betterSpaceMap_LMInput` 消除（逐 `α` 套 `moreCalculus`）**：
  1. 缺 `H^m` 尺度的 Hilbert 三元组：`MemL2HmTime`/`hmENorm` 只是「`a.e.` 属于
     `MemHkOn m` + `sSup` 型半范数可积」的谓词，没有 bundled 的 Hilbert 空间、没有 `H^m`
     内积、更没有 `H^m` 与 `H^{m-1}` 的对偶配对；`hmENorm` 的三角不等式、与 `wkpENorm`
     的比较、有限性等基本性质都尚未证明，`MemCTimeHm` 的连续性因此无法入手。
  2. 缺「抽象 Hilbert 三元组版」的「更多微积分」定理。**本轮已补上抽象版本**
     `osp_hilbertMoreCalculus`（`X` 为实 Hilbert 空间：`t ↦ ‖ut t‖²` 绝对连续、
     a.e. 导数 `2⟪v(t),ut(t)⟫`、配对恒等式；`X = ℝ` 与
     `X = EuclideanSpace ℝ (Fin k)` 的实例见 `osp_scalarCalculus`、
     `osp_finiteDimCalculus`、`osp_finiteDimMoreCalculus`）。但对 `betterSpaceMap`
     仍有距离：它需要把 `D^α u`（`|α| = m+1`）视为 `X = L²(Ω)` 值函数逐项应用，
     而这与 `moreCalculus` 一样卡在编码层——`MemL2HmTime` 只断言
     `t ↦ (hmENorm Ω m (u t)).toReal` 可积，不含 `t ↦ u(t)` 作为 `L²` 值函数的
     强可测性，因此无法构造满足 `MemW1pTime` 的 `X` 值函数。
  3. 缺「试验函数族足够」的桥接：`HasWeakDerivTimeAgainst` 只对 `w ∈ C_c^∞(Ω)` 检验，
     而 `V = H¹(Ω)` 中 `C_c^∞(Ω)` 只稠密于 `H^1_0(Ω)`（`Ω` 有界时 `1 ∉ H^1_0`）。
     需要借助 `u' ∈ L²`（配对只用到 `w` 的 `L²` 范数）与 `C_c^∞ ⊂ L²` 的稠密性把恒等式
     延拓到 `w ∈ H¹(Ω)`；这一步尚未形式化。
  4. 缺「一致代表元选取」：`MemCTimeHm Ω T (m+1) ut` 的第一项要求
     `∀ t ∈ Icc 0 T, MemHkOn (m+1) Ω (ut t)`，即**每个** `t` 处 `ut t` 都是真正有
     `m+1` 阶弱导数的函数，且这些弱导数要与 `D^α u` 在该时刻的 `L²` 类对应。
     Lions–Magenes 论证只给出每个 `D^α u`（`|α| ≤ m+1`）在 `C([0,T];L²)` 中的
     连续代表元，即**模 `L²` 等价类**的信息；要把它们拼成一个逐点函数 `ut t` 并使
     弱导数相容，需要先构造 bundled 的 `L²` 空间、`D^α` 的良定义算子及其与弱导数
     的相容性（`MemHkOn` 与 `L²` 类的一致性）。本文件是谓词式编码（`MemHkOn`），
     没有这一层，故这一步本身也是独立的工作量。
  5. 若要照 Evans 的原始路线（扩张定理），还需要边界正则性与
     `theorem:ch05-扩张定理`（本文件未做）。

TODO(proof): 按上面第 1–3 条补齐 `H^m` 三元组与抽象微积分（`m = 0` 时对 `∇u` 用
`H¹ ⊂ L² ⊂ H^{-1}` 的三元组定理，一般 `m` 对 `D^αu`（`|α| = m+1`）逐项应用）。

**本轮进展（2026-11-28，`HmSpaceClosed.lean`）**：上面第 1 条中「bundled `H^m_0`、
完备性、闭性、`H^m_0 ↪ L²` 的单射性」已**全部完成**（零 `sorry`）：
`hmz_isClosed_sub`（`hmzSub` 闭）、`hmzSub_completeSpace`、
`hmzClosedToL2_injective` / `hmzClosedToL2_eq_zero_iff`（单射性）。
因此剩余阻塞只有本条目第 3 条（解析主体）与第 4 条（试验函数延拓），
外加一处**陈述层缺口**：`MemL2HmTime` 只要求
`t ↦ (hmENorm Ω m (u t)).toReal ∈ L²(0,T)` 与 `a.e. t` 的成员性，
**不含** `t ↦ [u t] ∈ L²(Ω)` 的强可测性（在时间方向零测集上重排 `u` 的取值
会保持该谓词而破坏强可测性），故在套用抽象微积分之前须先加强假设
（例如加 `AEStronglyMeasurable (fun t => (u t : L² Ω))`）。

**TODO(statement fixed)（2026-12-01）**：建议在陈述里加上 `[NeZero n]` 与
`(hC1 : IsC1Boundary Ω)`。理由：Evans 原文假设 `∂U` 光滑（见上文审计）；
非零迹三元组 `H² ⊂ H¹ ⊂ L²` 的嵌入单射性需要 `C^∞(Ω̄)` 在 `H¹(Ω)` 中稠密，
而这正是 `cbApprox_of_isC1Boundary_one` 的结论
（`Approximation/CbarDensity.lean:583`，需 `IsC1Boundary` 与 `[NeZero n]`）。
有界开 `C¹` 区域上 `H²` 在 `H¹` 中稠密已证（`TimeCalculus/HkDensity.lean` 的
`hk_exists_memHkOn_succ_near`，`hmENorm` 形式）。无 `C¹` 边界时该稠密性在本库
不可得：`exists_contDiffOn_approx_memWkp` 只给 `ContDiffOn`，不保证逼近函数
属于 `H²`；`approxGlobal` 只在 `Archive` 草稿里。

**TODO(statement weakened)（2026-12-01）**：把 `MemL2HmTime Ω T (m+2) u` /
`MemL2HmTime Ω T m v` 改为**零迹版** `MemL2HmZeroTime`（`∀ᵐ t, MemWkp0On 2 (m+2) Ω (u t)`
等，见 `TimeCalculus/BetterSpaceMapZeroTrace.lean`）。理由两条：

(a) 原陈述的试验函数族是 `C_c^∞(Ω)`，把 `V*` 值弱导数恒等式延拓到 `y ∈ H^{m+2}(Ω)`
需要 `C_c^∞(Ω)` 在 `H^{m+2}(Ω)` 中稠密；非零迹时为假（只稠密于 `H^{m+2}_0(Ω)`）；
(b) 本库唯一的三元组定理 `moreCalculus` 是零迹版（`MemL2H1ZeroTime` 与
`HasWeakDerivTimeHneg1` 都只检验 `MemWkp0On`），非零迹需另造一个 `moreCalculus`。

零迹版正是 Evans Thm 3 的直接推广；非零迹需 `∂U` 上的迹空间理论，本库未建。 -/
/-! **（已删除的定理体）**：原 `theorem betterSpaceMap`（证明体是 `sorry` 占位）位于此处；
陈述与迁移说明见本段开头。 -/

end otherSpaces

end LeanProject.PDE

/-!
## 声明清单与证明状态

### `H^{-1}(U)`（`definition:ch05-H-1`、`definition:ch05-H-1范数`、`theorem:ch05-H-1刻画`）

| 声明 | 状态 |
|---|---|
| `otherSpaces.H1Zero` | 定义（`H^1_0(U)` 作为集合） |
| `otherSpaces.memH1Zero_iff` | ✅ 已证 |
| `otherSpaces.h1ZeroENorm` | 定义（`H^1_0` 半范数，求和形式 `wkpENorm`） |
| `otherSpaces.h1ZeroENorm_eq` | ✅ 已证 |
| `otherSpaces.MemHneg1` | 定义（`H^{-1}(U)` = `H^1_0(U)` 的对偶） |
| `otherSpaces.hneg1ENorm` | 定义（`H^{-1}` 范数，求和半范数 `wkpENorm` 的单位球） |
| `otherSpaces.h1HilbertENorm` | 定义（内积范数 `(Σ_{|α|≤1}‖D^αu‖²_{L²})^{\frac{1}{2}}`） |
| `otherSpaces.hneg1HilbertENorm` | 定义（`H^{-1}` 范数，内积范数的单位球；**已修复**：单位球补上成员性 `u ∈ H^1_0`，见 `TODO(statement fixed)`） |
| `otherSpaces.hneg1ENorm_zero` | ✅ 已证 |
| `otherSpaces.memHneg1_zero` | ✅ 已证 |
| `otherSpaces.MemHneg1.add` | ✅ 已证 |
| `otherSpaces.MemHneg1.neg` | ✅ 已证 |
| `otherSpaces.MemHneg1.smul` | ✅ 已证 |
| `otherSpaces.MemHneg1.sub` | ✅ 已证 |
| `otherSpaces.Hneg1Rep` | 结构（表示 `(f₀,f₁,…,fₙ)`） |
| `otherSpaces.weakDerivRep` | 定义（弱导数代表，配对用；`TODO(statement fixed)`） |
| `otherSpaces.hasWeakDeriv_weakDerivRep` | ✅ 已证 |
| `otherSpaces.weakDerivRep_ae_eq` | ✅ 已证 |
| `otherSpaces.memLp_weakDerivRep` | ✅ 已证 |
| `otherSpaces.weakDerivRep_add` | ✅ 已证（a.e. 可加） |
| `otherSpaces.weakDerivRep_const_mul` | ✅ 已证（a.e. 齐次） |
| `otherSpaces.exists_hasWeakDeriv_of_memWkpOn` | ✅ 已证 |
| `otherSpaces.Hneg1Rep.pairing` | 定义（配对 `∫ f₀v + Σ ∫ f_i ∂_i v`，`∂_i` 取弱导数） |
| `otherSpaces.Hneg1Rep.eNorm` | 定义（`(∫ Σ|f_i|²)^{\frac{1}{2}}`） |
| `otherSpaces.IsHneg1Representation` | 定义（表示关系） |
| `otherSpaces.memHneg1_iff_exists_representation` | ✅ 已证（定理 (i)；正向 = Hahn–Banach + `L²` Riesz，反向 = Hölder + `weakDerivRep` 的 a.e. 线性性） |
| `otherSpaces.MemHneg1.exists_representation` | ✅ 已证（由上一行） |
| —— `H^1_0` 的线性结构与 `L²` 嵌入—— | |
| `otherSpaces.MemWkp0On.zero` | ✅ 已证 |
| `otherSpaces.MemWkp0On.const_mul` | ✅ 已证 |
| `otherSpaces.MemWkp0On.neg` | ✅ 已证 |
| `otherSpaces.MemWkp0On.add'` | ✅ 已证 |
| `otherSpaces.MemWkp0On.sub` | ✅ 已证 |
| `otherSpaces.H1Submodule` | 定义（`H^1_0(Ω)` 作为函数空间的子模） |
| `otherSpaces.L2` / `otherSpaces.H1Amb` | 定义（`L²(Ω)` 与环境空间 `L² × (L²)^n`，上积范数） |
| `otherSpaces.imgFun` / `otherSpaces.imgSub` | 定义（`u ↦ (⟦u⟧, ⟦∂₁u⟧, …, ⟦∂ₙu⟧)`） |
| `otherSpaces.imgFun_add` / `imgFun_smul` / `imgFun_zero` | ✅ 已证（a.e. 线性性） |
| `otherSpaces.ambientSubmodule` | 定义（`H^1_0` 在环境空间中的像，作为子模） |
| `otherSpaces.wkpENorm_toReal_le_card_mul_norm_img` | ✅ 已证（`wkpENorm ≤ 项数 × 环境范数`） |
| `otherSpaces.MemHneg1.congr_img` | ✅ 已证（`f` 在 `H^1_0` 的 a.e. 类上良定义） |
| `otherSpaces.repFunctional` / `repFunctional_bound` | ✅ 已证（像上的有界线性泛函） |
| `otherSpaces.inner_toLp_eq_integral` | ✅ 已证（`L²` 内积 = 积分） |
| `otherSpaces.MemHneg1.exists_representation_aux` | ✅ 已证（Riesz 正向） |
| `otherSpaces.eLpNorm_weakDerivRep_le_wkpENorm` | ✅ 已证 |
| `otherSpaces.Hneg1Rep.pairing_add` / `pairing_smul` / `abs_pairing_le` | ✅ 已证 |
| `otherSpaces.memHneg1_of_isRepresentation` | ✅ 已证（Riesz 反向） |
| —— 定理 (ii) 的 ℓ² 路线（内积范数下的对偶范数公式）—— | |
| `otherSpaces.h1HilbertENorm_eq` | ✅ 已证（内积范数的显式形式） |
| `otherSpaces.h1HilbertENorm_lt_top` / `h1HilbertENorm_toReal` | ✅ 已证（有限性；`toReal` 形式） |
| `otherSpaces.H1Hilb` | 定义（ℓ² 乘积空间 `PiLp 2 (Fin (n+1) → L²)`，Hilbert） |
| `otherSpaces.imgH` / `imgHLin` | 定义（`u ↦ (⟦u⟧, ⟦∂₁u⟧, …, ⟦∂ₙu⟧)`，ℓ² 版本） |
| `otherSpaces.imgH_apply_zero` / `imgH_apply_succ` | ✅ 已证（坐标） |
| `otherSpaces.norm_imgH` | ✅ 已证（**关键**：`‖imgH p‖ = (h1HilbertENorm p).toReal`） |
| `otherSpaces.imgH_add` / `imgH_smul` / `imgH_zero` | ✅ 已证（线性性） |
| `otherSpaces.repVec` | 定义（表示的系数向量） |
| `otherSpaces.inner_toLp_toLp_eq_integral` | ✅ 已证（两个 `L²` 元素的内积 = 积分） |
| `otherSpaces.pairing_eq_inner_repVec` | ✅ 已证（`F.pairing u = ⟪repVec F, imgH u⟫`） |
| `otherSpaces.integral_sq_eq_norm_sq_toLp` / `integrable_sq_of_memLp` / `integral_sq_add_sum` | ✅ 已证（`∫|g|² = ‖g‖²` 等） |
| `otherSpaces.eNorm_toReal_eq_norm_repVec` | ✅ 已证（`(F.eNorm).toReal = ‖repVec F‖`） |
| `otherSpaces.hneg1HilbertENorm_le_eNorm` | ✅ 已证（定理 (ii) 的 `≤`：Cauchy–Schwarz） |
| `otherSpaces.imgH_eq_imgFun` / `MemHneg1.congr_imgH` / `imgH_choose_spec` | ✅ 已证（ℓ² 像上的良定义性） |
| `otherSpaces.imgHFunctional` / `imgHFunctional_apply` / `imgHFunctional_bound` | ✅ 已证（像上的有界线性泛函） |
| `otherSpaces.hneg1HilbertENorm_ne_top` / `abs_apply_le_hneg1HilbertENorm` | ✅ 已证（范数有限；单位球估计） |
| `otherSpaces.h1SubMk` | 定义（包装 `H^1_0` 成员） |
| `otherSpaces.exists_representation_le_eNorm` | ✅ 已证（定理 (ii) 的 `≥`：Hahn–Banach + Riesz） |
| `otherSpaces.hneg1HilbertENorm_eq_iInf_representation` | ✅ **已证**（定理 (ii) 范数公式；`TODO(statement fixed)`） |
| `otherSpaces.ofL2` | 定义（`L² ↪ H^{-1}`，`v ↦ ∫ f v`） |
| `otherSpaces.ofL2_apply` | ✅ 已证（`rfl`，`(eq::jioj382u82ur888238jjjj)`） |
| `otherSpaces.MemWkpOn.memLp` | ✅ 已证（`W^{k,p}` 成员属于 `Lᵖ`） |
| `otherSpaces.eLpNorm_le_wkpENorm` | ✅ 已证（`‖u‖_{Lᵖ} ≤ wkpENorm`） |
| `otherSpaces.norm_integral_mul_le_l2` | ✅ 已证（`L²` 的 Hölder 不等式） |
| `otherSpaces.memHneg1_of_memLp` | ✅ 已证（定理 (iii)，`L² ⊆ H^{-1}`） |
| `otherSpaces.hneg1ENorm_ofL2_le` | ✅ 已证（嵌入是压缩的） |

### 含时间的空间（`definition:ch05-Lp时间` … `definition:ch05-W1p时间`）

| 声明 | 状态 |
|---|---|
| `otherSpaces.MemLpTime` | 定义（`L^p(0,T;X)`，Bochner `MemLp`） |
| `otherSpaces.MemCTime` | 定义（`C([0,T];X)`） |
| `otherSpaces.cTimeENorm` | 定义（`max‖u(t)‖`） |
| `otherSpaces.MemCTime_const` | ✅ 已证 |
| `otherSpaces.HasWeakDerivTime` | 定义（时间弱导数；**`TODO(statement fixed)`**：补 `support φ ⊆ Ioo 0 T`） |
| `otherSpaces.HasWeakDerivTime.integral_eq_neg` | ✅ 已证 |
| `otherSpaces.osp_contDiff_comp_sub` / `osp_hasCompactSupport_comp_sub` | ✅ 已证（平移反射保持 `C^∞`/紧支撑） |
| `otherSpaces.osp_exists_bound_of_hasCompactSupport` | ✅ 已证（紧支撑连续函数的非负界） |
| `otherSpaces.osp_integral_normed_smul_shift_eq_zero` | ✅ 已证（磨光核平移的积分为零） |
| `otherSpaces.osp_ae_eq_zero_of_forall_integral_smul_eq_zero` | ✅ **已证**（Bochner 值变分法基本引理，局部化形式） |
| `otherSpaces.osp_exists_testFunction_deriv` | ✅ **已证**（`C^∞` 紧支撑原函数：`F' = h`，`F ∈ C_c^∞(0,T)`） |
| `otherSpaces.osp_ae_eq_const_of_forall_integral_deriv_smul_eq_zero` | ✅ **已证**（**一维 Bochner 值 du Bois-Reymond 引理**） |
| `otherSpaces.osp_ae_eq_const_of_hasWeakDerivTime_zero` | ✅ **已证**（弱导数为零 ⇒ a.e. 常数） |
| `otherSpaces.MemW1pTime` | 定义（`W^{1,p}(0,T;X)`） |
| `otherSpaces.MemW1pTime.toMemLpTime` | ✅ 已证 |
| `otherSpaces.MemW1pTime.exists_weakDeriv` | ✅ 已证 |
| `otherSpaces.w1pTimeNorm` | 定义（`1 ≤ p < ∞` 的范数） |
| `otherSpaces.w1pTimeNorm_nonneg` | ✅ 已证 |
| `otherSpaces.w1pTimeESSupNorm` | 定义（`p = ∞` 的范数） |
| `otherSpaces.MemH1Time` | 定义（`H^1(0,T;X) = W^{1,2}`） |
| `otherSpaces.osp_absolutelyContinuousOnInterval_intervalIntegral` | ✅ **已证**（Bochner 值：可积函数的原函数绝对连续，Mathlib 标量版的逐字推广） |
| `otherSpaces.osp_integral_deriv_eq_sub` | ✅ **已证**（Bochner 值「绝对连续 + 给定 a.e. 导数」微积分基本定理） |
| `otherSpaces.osp_hasWeakDerivTime_intervalIntegral` | ✅ **已证**（**第 2 步**：`t ↦ ∫_0^t v` 的时间弱导数是 `v`） |
| `otherSpaces.osp_norm_bound_of_memW1pTime` | ✅ **已证**（**第 4 步的极大值估计**：`max‖ut‖ ≤ C‖(u,v)‖_{W^{1,p}}`，含 Hölder 型估计） |
| `otherSpaces.abstractCalculus` | ✅ **已证**（`theorem:ch05-抽象微积分`；已补 `[CompleteSpace X]`） |

### 抽象微积分的实例化与 Hilbert 值链式法则（本轮新增，均无 `sorry`）

| 声明 | 状态 |
|---|---|
| `otherSpaces.osp_absolutelyContinuousOnInterval_const_add` | ✅ 已证 |
| `otherSpaces.osp_ae_hasDerivAt_of_eq_add_intervalIntegral` | ✅ 已证（FTC 表示 ⟹ a.e. 导数） |
| `otherSpaces.osp_absolutelyContinuousOnInterval_of_eq_add_intervalIntegral` | ✅ 已证（FTC 表示 ⟹ 绝对连续） |
| `otherSpaces.osp_absolutelyContinuousOnInterval_norm_sq` | ✅ 已证（`‖f‖²` 的绝对连续） |
| `otherSpaces.osp_w1pTime_calculus` | ✅ 已证（`W^{1,p}(0,T;X)` 代表元：AC + a.e. 导数 + FTC + 极大值） |
| `otherSpaces.osp_hilbertMoreCalculus` | ✅ 已证（(ii) 的抽象 Hilbert 版本：AC + a.e. 导数 + 配对恒等式） |
| `otherSpaces.osp_scalarCalculus` | ✅ 已证（`X = ℝ` 实例） |
| `otherSpaces.osp_finiteDimCalculus` | ✅ 已证（`X = EuclideanSpace ℝ (Fin k)` 实例） |
| `otherSpaces.osp_finiteDimMoreCalculus` | ✅ 已证（同上的 (ii) 版本） |
| `otherSpaces.osp_lpMoreCalculus` | ✅ 已证（`X = L²(Ω)` 值、(ii) 的逐字版本，含 `l2ENorm` 换算） |

### 更多微积分与正则性（`theorem:ch05-更多微积分`、`theorem:ch05-更好空间映射`）

| 声明 | 状态 |
|---|---|
| `otherSpaces.l2ENorm` | 定义（`‖·‖_{L²}`） |
| `otherSpaces.h1ZeroLp` | 定义（`MemLp.toLp` 的总函数版本；编码层修复的服务对象） |
| `otherSpaces.h1ZeroLp_eq_toLp` | ✅ 已证 |
| `otherSpaces.h1ZeroLp_coeFn_ae_eq` | ✅ 已证 |
| `otherSpaces.l2ENorm_h1ZeroLp` | ✅ 已证（保持 `L²` 半范数） |
| `otherSpaces.norm_h1ZeroLp` | ✅ 已证（`‖[w]‖ = (l2ENorm Ω w).toReal`） |
| `otherSpaces.h1ZeroLp_coeFn` | ✅ 已证（`h1ZeroLp Ω (z : → ℝ) = z`） |
| `otherSpaces.MemL2H1ZeroTime` | 定义（`L²(0,T;H^1_0(U))`；**`TODO(statement fixed)`**：补 `t ↦ [u t]` 的取值强可测性、`(t,x) ↦ u t x` 的乘积强可测性、**以及每个一阶分量 `t ↦ [∂_i u t]` 的取值强可测性**（`∀ i : Fin n`，2026-11-28 第二轮补）） |
| `otherSpaces.MemL2Hneg1Time` | 定义（`L²(0,T;H^{-1}(U))`；**`TODO(statement fixed)`**：补取值层弱可测性 `∀ w, AEMeasurable (fun t => v t w)`） |
| `otherSpaces.osp_memLpTime_h1ZeroLp` | ✅ **已证**（`t ↦ [u t] ∈ L²(0,T;L²(U))`，编码层修复的交货） |
| `otherSpaces.osp_memLpTime_h1ZeroLp_deriv` | ✅ **已证**（每个 `i` 有 `t ↦ [∂_i u t] ∈ L²(0,T;L²(U))`，一阶分量的同业） |
| `otherSpaces.hneg1ENorm_ne_top` | ✅ **已证**（`MemHneg1` 的 `H^{-1}` 范数有限，横跨「谓词层 → `V*`」） |
| `otherSpaces.osp_moreCalculus_core_of_lpDeriv` | ✅ **已证**（`moreCalculus` 的 (i)(ii) 的条件化归约：给定 `L²` 值弱导数与配对相容性，结论为连续代表元 + 绝对连续 + a.e. 导数 `2 v t (ut t)`） |
| `otherSpaces.MemCTimeL2` | 定义（`C([0,T];L²(U))`） |
| `otherSpaces.HasWeakDerivTimeHneg1` | 定义（`H^{-1}` 值弱导数；**`TODO(statement fixed)`**：补 `support φ ⊆ Ioo 0 T`） |
| `otherSpaces.moreCalculus` | ✅ **已证**（2026-12-03：`theorem:ch05-更多微积分` 的完整证明在 `TimeCalculus/MoreCalculusDone.lean`；本文件不再声明它） |
| `otherSpaces.h1z_tendsto_translation_of_continuous` | ✅ **已证**（`V` 值平移连续性；任意实赋范空间，Heine–Cantor + 积分单调，落在 `H1ZeroTriple.lean` 第五节） |
| `otherSpaces.h1z_translation_continuity` | ✅ **已证**（`W^{1,2}(0,T;V)` 的连续代表元有 `L²(0,T;V)` 平移模为零，落在 `H1ZeroTriple.lean` 第五节） |
| `otherSpaces.h1zOfHneg1` / `h1zVStarRep` | ✅ **已证**（谓词层 `H^{-1}` → bundled `V*` 的编码桥，落在 `H1ZeroTriple.lean` 第四节） |
| `otherSpaces.hmENorm` | 定义（`‖·‖_{H^m}`） |
| `otherSpaces.MemL2HmTime` | 定义（`L²(0,T;H^m(U))`；**已加强**：补 `t ↦ [u t]` 的 `AEStronglyMeasurable`，见 `TODO(statement fixed)`） |
| `otherSpaces.MemCTimeHm` | 定义（`C([0,T];H^m(U))`） |
| `otherSpaces.HasWeakDerivTimeAgainst` | 定义（`H^m` 值弱导数；**`TODO(statement fixed)`**：补 `support φ ⊆ Ioo 0 T`） |
| `otherSpaces.betterSpaceMap` | 🚚 **已迁出**（2026-12-01；零迹版 `BetterSpaceMapFinal.otherSpaces.betterSpaceMap_zeroTrace` **已证**（2026-12-03），**无 `sorry`**；非零迹版未形式化） |

本文件 **0 个 `sorry`**；**全工程 0 个 `sorry`**（2026-12-03 复核）。
`betterSpaceMap` 的旧陈述与其 `sorry` 已于 2026-12-01 迁出本文件，其零迹版已于
2026-12-03 闭合。相对上一版：定理 (i)（Riesz 表示）、定理 (ii)（范数公式）、
`abstractCalculus`（抽象微积分，含 `p = ∞`）、`moreCalculus` 与零迹 `betterSpaceMap`
均已关闭：

1. ~~`moreCalculus`（`theorem:ch05-更多微积分`）~~ — **2026-12-03 已闭合**：完整证明在
   `TimeCalculus/MoreCalculusDone.lean`（`moreCalculus`，2243 行，零 `sorry`、零 `axiom`）。
   该文件同时补齐了 `MemL2H1ZeroTime`/`MemL2Hneg1Time` 的取值可测性（`h1ZeroLp` 等），
   走的是「弱连续 + 范数连续」路线，不依赖 `V` 值磨光。
2. ~~`betterSpaceMap`（`theorem:ch05-更好空间映射`）~~ — **2026-12-03 已闭合（零迹版）**。
   原非零迹陈述是假陈述、已删除；零迹版
   `BetterSpaceMapFinal.otherSpaces.betterSpaceMap_zeroTrace` 与 Evans 定理 4 同形，
   解析内核 `betterSpaceMap_LMInput` 已证，两条 v-槽可测性 `hN`/`hVstar` 已由
   `MemL2HmZeroTimeMeas` 推出。非零迹版仍未形式化（缺 `∂Ω` 上的迹空间与 `H^m` 尺度
   Gelfand 三元组，见 `BetterSpaceMapFinal` 模块 docstring 第一节）。

本次修复记录：

* **（2026-11-28 第二轮）三块交付：陈述层一阶分量、`H^{-1}` → bundled `V*` 编码桥、
  剩余缺口的精确定位**。

  (a) **陈述层（第一块，完成）**：`MemL2H1ZeroTime` 补上第 5 个合取项
  `∀ i : Fin n, AEStronglyMeasurable (fun t => h1ZeroLp Ω (weakDerivRep (u t) i))
  (volume.restrict (Ioo 0 T))`。理由：旧定义只编码零阶类 `t ↦ [u t]` 的强可测性，
  而磨光/`V` 值理论需要 `imgH (u t)` 的**全部** `n+1` 个坐标。
  交货 `osp_memLpTime_h1ZeroLp_deriv`：每个一阶分量属于 `L²(0,T;L²(Ω))`
  （证明路线与 `osp_memLpTime_h1ZeroLp` 相同，用
  `eLpNorm_weakDerivRep_le_wkpENorm` 把一阶分量压到 `wkpENorm`）。
  影响面：`MemL2H1ZeroTime` 的唯一解构点 `osp_memLpTime_h1ZeroLp` 已同步；
  `osp_moreCalculus_core_of_lpDeriv`（用 `hu.1`）与 `moreCalculus`（只用假设）不受影响。

  (b) **编码桥（第二块，完成，落在 `H1ZeroTriple.lean` 第四节）**：
  `h1zSub_eq_imgHRange`（`h1zSub Ω = range (imgHLin Ω)`，`V` 的两种写法一致）、
  `h1zToImgHRange`（典范线性映射）及其等距性 `h1zToImgHRange_norm`、
  `h1zOfHneg1 : MemHneg1 Ω f → (H1ZeroSpace Ω →L[ℝ] ℝ)`、
  `h1zOfHneg1_apply_h1zMk : h1zOfHneg1 hf (h1zMk p) = f p.1`（配对一致）、
  `h1zOfHneg1_abs_apply_le` / `h1zOfHneg1_norm_le`（算子界
  `≤ (hneg1HilbertENorm f).toReal`）；以及 `V*` 值的**总函数**
  `h1zVStarRep := if h : MemHneg1 Ω v then h1zOfHneg1 h else 0` 与
  `h1zVStarRep_eq` / `h1zVStarRep_apply_h1zMk` / `h1zVStarRep_norm_le` /
  `h1zVStarRep_eq_zero` / `h1zVStarRep_ae_apply`
  （后者把 `MemL2Hneg1Time` 与 bundled `V*` 接通）。
  **良定义性不需要新证明**：已由 `MemHneg1.congr_img`（「`f` 在 `H^1_0` 的 a.e. 类上
  良定义」）覆盖，其证明正是「`wkpENorm` 差为零 + 有界性」。
  另加 `hneg1ENorm_ne_top`（`MemHneg1` 的有界性常数直接给出
  `hneg1ENorm Ω f ≤ ofReal C < ⊤`）。

  (c) **第三块（`V` 值磨光）未做，但缺口已精确化**：见 `moreCalculus` 的 docstring
  `TODO(proof)` 段。(a)/(b) 完成后，磨光路线只剩一个编码障碍：
  「`n+1` 个坐标各自 `AEStronglyMeasurable`」⟹「`t ↦ imgH (u t)` /
  `t ↦ h1zMk ⟨u t, _⟩` 强可测」的搬运。Mathlib v4.36 没有 `Lp` 的
  `MeasurableSpace` 实例，故只能走 `SimpleFunc` 逼近（子模情形还要闭凸集投影），
  这是新增的大型基础设施，本轮未做。

* **已证：`abstractCalculus`（抽象空间中的微积分）**。分两步完成：

  (a) **第 2 步（Bochner 值的绝对连续微积分）**，三条新引理：
  `osp_absolutelyContinuousOnInterval_intervalIntegral` —— Mathlib 的
  `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral` 只对
  `f : ℝ → ℝ` 陈述，这里对任意实 Banach 空间值函数逐字推广（把 `Real.dist_eq`、
  `abs_intervalIntegral_eq`、`abs_integral_le_integral_abs` 换成 `dist_eq_norm`、
  `norm_intervalIntegral_eq`、`norm_integral_le_integral_norm`，其余
  `tendsto_setLIntegral_zero`、`integral_biUnion_finset`、`squeeze_zero'` 等逐步对应）；
  `osp_integral_deriv_eq_sub` —— Bochner 值的微积分基本定理
  `∫_a^b f' = f b - f a`，条件为 `f` 绝对连续、`f'` 区间可积、`f'` 是 `f` 的 a.e. 导数；
  证明用 `const_of_ae_hasDerivAt_zero`（该引理 Mathlib 已对任意 NormedAddCommGroup 值成立）
  + `IntervalIntegrable.ae_hasDerivAt_integral`，避免另证「绝对连续函数 a.e. 可微」的
  Bochner 值推广；`osp_hasWeakDerivTime_intervalIntegral` —— 由此得
  `t ↦ ∫_0^t v` 的时间弱导数是 `v`（乘积法则 + 端点项消失）。

  (b) **第 4 步（组装 + 极大值估计）**：`u - W` 的弱导数为 `0`（`W t = ∫_0^t v`），
  由 du Bois-Reymond 引理得 `u - W =ᵐ c`，令 `ut = W + c` 即得连续代表元与
  `ut t = ut s + ∫_s^t v`；极大值估计单独封装为
  `osp_norm_bound_of_memW1pTime`：取 `‖ut‖` 在 `[0,T]` 上的最小值点 `t₀`，
  得 `T‖ut t₀‖^p ≤ ∫‖u‖^p`，再用 `eLpNorm` 的指数单调性
  （`eLpNorm_le_eLpNorm_mul_rpow_measure_univ`，即 Hölder）控制 `∫_0^T ‖v‖`，
  最后用 `Real.rpow` 的运算把三项合并为 `C * w1pTimeNorm`。

* **已证：一维 Bochner 值 du Bois-Reymond 引理（8 条引理）**。
  `abstractCalculus` 证明的第 3 步（也是最有复用价值的一块）本轮完成：
  `osp_ae_eq_zero_of_forall_integral_smul_eq_zero`（Bochner 值变分法基本引理，
  局部化到任意开集：磨光 + `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`
  取极限）、`osp_exists_testFunction_deriv`（`C^∞` 紧支撑原函数，用
  `contDiff_infty_iff_deriv` + `intervalIntegral.integral_hasDerivAt_of_tendsto_ae_right`，
  并证明支集仍留在 `(0,T)` 内）、以及主定理
  `osp_ae_eq_const_of_forall_integral_deriv_smul_eq_zero`（取归一化 bump `ψ`，
  对任意试验函数 `η` 用 `η - (∫η)ψ` 的原函数作检验函数，得
  `∫ η • g = (∫ η) • c`，再对 `g - c` 用基本引理）与
  `osp_ae_eq_const_of_hasWeakDerivTime_zero`（弱导数为零的形式）。
  这些引理都是 Bochner 值（`X` 是 Banach 空间），不依赖 `p`、也不依赖 `HasWeakDerivTime`。

* **陈述修复（`TODO(statement fixed)`）：`HasWeakDerivTime` 等的检验函数条件**。
  原定义只要求 `φ` 紧支撑，未要求支集落在 `(0,T)`，使「非零常函数也没有弱导数」
  （取 `φ(0) ≠ 0` 即得 `∫_0^T φ'·c = c(φ(T) - φ(0)) ≠ 0`），与 Evans 的
  `C_c^∞(0,T)` 不符。现补上 `Function.support φ ⊆ Set.Ioo 0 T`；
  `HasWeakDerivTimeHneg1` 与 `HasWeakDerivTimeAgainst` 同步修正。
  修正后「弱导数为零 ⇒ a.e. 常数」成立（上面新证的引理），原表述下不成立。

* **已证：定理 (ii) 范数公式** `hneg1HilbertENorm_eq_iInf_representation`（原为 `sorry`）。
  原阻塞是「上积（`max`）范数 vs ℓ² 范数」：已有的 Riesz 构造
  （`MemHneg1.exists_representation_aux`）在 `L² × (L²)^n` 的上积范数下做 Hahn–Banach，
  其单位球与本定理两边的内积范数单位球不同，对偶范数也就不等（二维反例：
  `φ(x)=x₁+x₂`，`sup|φ|/max = 2` 而 `sup|φ|/√(x₁²+x₂²) = √2`）。
  本轮的解法是在 **ℓ² 乘积 Hilbert 空间** `H1Hilb = PiLp 2 (fun _ : Fin (n+1) => L²(Ω))`
  上重做 Hahn–Banach + Fréchet–Riesz：
  (a) 定义嵌入 `imgH : H¹₀(Ω) → H1Hilb`，`u ↦ (⟦u⟧,⟦∂₁u⟧,…,⟦∂ₙu⟧)`，并证明范数等式
  `‖imgH p‖ = (h1HilbertENorm p).toReal`（`norm_imgH`）——这是把 `H^1_0` 内积范数
  与 ℓ² 范数对齐的关键；
  (b) `≤` 方向：由 `F.pairing u = ⟪repVec F, imgH u⟫` 与 `|⟪x,y⟫| ≤ ‖x‖‖y‖` 得
  `|⟨f,u⟩| ≤ (F.eNorm).toReal (h1HilbertENorm u).toReal ≤ (F.eNorm).toReal`；
  (c) `≥` 方向：`f` 在像上诱导有界线性泛函 `imgHFunctional`（范数
  `≤ (hneg1HilbertENorm f).toReal`），经 `exists_extension_norm_eq` 扩张、
  `InnerProductSpace.toDual` 表示，取 `F = (y 0, y 1, …, y n)`，则
  `(F.eNorm).toReal = ‖y‖ ≤ (hneg1HilbertENorm f).toReal` 且 `F.pairing = f`；
  (d) `le_antisymm` 合并。
* **定义等价改写（`h1HilbertENorm`）**：原定义按 `listsUpTo 1` 求和并用
  `Classical.choose` 取弱导数代表；现改为 `Fin n` 求和的显式形式
  `(‖u‖²_{L²} + Σ_i ‖∂_i u‖²_{L²})^{\frac{1}{2}}`（`∂_i u` 取 `weakDerivRep`）。
  两者是同一个数学量（`|α| ≤ 1` 的多重指标只有 `[]` 与 `[i]`，且弱导数 a.e. 唯一），
  只改了写法的可操作性，不影响定理的陈述。

* **定义修复（`TODO(statement fixed)`）**：`hneg1HilbertENorm` 的单位球原先漏掉成员性
  `u ∈ H^1_0(Ω)`。由于 `h1HilbertENorm Ω u = 0` 对非成员成立，旧定义把所有非成员都算进
  单位球，使该「范数」对 `f = ofL2 g` 之类的 `f ∈ H^{-1}` 取 `⊤`，与定理 (ii) 的有限
  下确界矛盾，故旧陈述为假。现补回成员性条件（详见该定义后的说明）。

* **已证**：`memHneg1_of_memLp`（定理 (iii)）与 `hneg1ENorm_ofL2_le`（压缩嵌入），
  依赖新引理 `MemWkpOn.memLp`、`eLpNorm_le_wkpENorm`、`norm_integral_mul_le_l2`；
* **陈述修复**：`Hneg1Rep.pairing` 中的 `∂_i v` 由经典微分 `fderiv` 改为弱导数代表
  `weakDerivRep`（`TODO(statement fixed)`；理由见 `weakDerivRep` 与
  `memHneg1_iff_exists_representation` 的 docstring）；
* **陈述修复**：`abstractCalculus` 补上 `[CompleteSpace X]`
  （`TODO(statement fixed)`；不完备空间里 Bochner 积分恒为 `0`，原陈述为假）；
* **陈述修复**：范数公式改用内积范数版本 `hneg1HilbertENorm`
  （`TODO(statement fixed)`；原 `hneg1ENorm` 用求和半范数的单位球，与 `eNorm` 的
  Hilbert 范数不匹配，等式一般不成立）；
* **审计结论（本轮修正）**：`betterSpaceMap` 的陈述与 Evans 相比少了 `∂U` 光滑，
  但**没有已知反例**：旧审计用 `Ω = (0,1)`、`v(x) = x` 构造的「反例」无效——
  `(0,1)` 边界光滑、满足 Evans 全部假设，且定理的估计是时间积分型，逐点插值不等式
  `‖v'‖² ≤ ‖v‖‖v''‖` 并不是定理的断言。按 Hilbert 三元组
  `H^{m+1} ⊂ H^m ⊂ H^{m-1}` 的标准论证，本陈述很可能无需 `∂U` 光滑即为真；
  阻塞在于本文件缺少 `H^m` 尺度三元组与相应的抽象微积分（`moreCalculus` 本身仍为
  `sorry`），详见其 docstring 的 AUDIT 段。
* **审计结论（2026-12-01 更新）**：本文件那条 `betterSpaceMap` 已删除并迁至
  `BetterSpaceMapFinal.lean`。**非零迹**版本不可证：其试验函数族是 `C_c^∞(Ω)`，
  把恒等式延拓到 `y ∈ H^{m+2}(Ω)` 需要 `C_c^∞(Ω)` 在 `H^{m+2}(Ω)` 中稠密，
  而这只对 `H^{m+2}_0(Ω)` 成立（`Ω` 有界时 `1 ∉ H^{m+2}_0`）。零迹版是 Evans
  定理 3（`moreCalculus`）在 `m` 阶的直接推广，其剩余缺口见上条。

每个 `sorry` 之前都有 `TODO(proof):` 说明证明路线。
-/
