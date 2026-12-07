import MathNote.PDE.Ch05.S09i_Jet

/-!
# 第 5 章 §9 定理 4：扩张射流算子层（缺口 C）

对应 LaTeX：`contents/Chapter-05/section-09.tex`，`theorem:ch05-更好空间映射`（L349–431）。

## 一、这一节要补的是什么

笔记 `\textbf{Step 1}`（L366–379）在构造出 `ū = Eu` 之后写（L370）：

> 鉴于该节的估计，每个 `t` 有 `‖ū(t)‖_{H²(V)} ≤ C‖ū(t)‖_{H²(U)}`，且右端常数与 `t` 无关；
> 又 `E` 在 `H²` 尺度上连续，把强可测的 `t ↦ u(t)` 送成强可测的 `t ↦ ū(t)`，故
> `ū ∈ L²(0,T;H²(V))`；

同一段（L378）又写：

> 这只要注意 `E` 是从 `L²(U)` 到 `L²(V)` 的有界线性算子，即得……

「`E` 在 `H^m` 尺度上连续 / 有界线性」这句话在库里的现状是：

* `S09f_CLM.lean` 只给出 `k = 0` 尺度（`E : L²(U) →L L²(V)`，`extOpCLM`）；
* 高阶 `H^{m+1}` 尺度的运算是逐函数、逐阶的（`extOpJet_of_pieces`，`S09i_Jet.lean:405`），
  其中每一阶射流代表元由**公式**给出（不再经 `Classical.choose`），但公式的**算子性质**
  （线性、连续）从未被写出来。

下游 `S09t_IIfin.theorem4_ii` 需要的两条假设正是这个算子性质的两个侧面：

```text
hdW    : ∀ α (|α| ≤ m) ∀ s γ (|γ| ≤ 2), HasWeakDerivMulti (W α s) γ (W (γ ++ α) s)
hWtime : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s))
```

`hdW` 要求「逐阶射流就是弱导数」（已由 `S09i.extWkpJet_hasWeakDerivMulti_univ` 提供），
`hWtime` 要求「射流对 `t` 强可测」；而后者的充分条件（也是笔记 L370 实际使用的条件）是：

> **对每个 `γ`，`ū` 的 `γ` 阶射流分量是输入射流 `(D^β u)_β` 的一个固定连续线性像。**

本文件把这句话做成 Lean 算子层：给每层公式配一个 `ContinuousLinearMap`
（定义域 `JetFam n = (MultiIndex n → ℝⁿ → ℝ)`，值域 `ℝⁿ → ℝ`），并证明该层的射流分量
**逐点等于**该算子作用在输入射流族上，算子只依赖固定数据（`D`、卡、系数、重指标），
**与输入函数 `u`、输入射流 `J` 都无关**。

## 二、逐层的算子（对应 `S09i` 的四层塔）

| 层 | 公式 | 本文件的算子 |
|---|---|---|
| 反射（Evans 剪切和） | `extReflFamily m c G is` | `extReflCLM m c is` |
| 乘光滑截断（Leibniz） | `leib θ V is` | `extLeibCLM θ is` |
| 复合（Faà di Bruno） | `compWkpJet g Φ α` | `extCompCLM Φ α` |
| 有限和 | `∑_i (P i).jet γ` | `∑_i T i`（`extOpJet_of_pieces_jet_eq_clm`） |

## 三、交付清单与缺口状态

| 内容 | Lean 声明 | 状态 |
|---|---|---|
| 砖：加权复合算子 `f ↦ a·(f∘Φ)` | `extMulCompCLM`、`extMulCompCLM_apply` | 无条件 |
| 砖：射流分量求值再复合 | `extJetEvalCLM`、`extJetEvalCLM_apply` | 无条件 |
| **反射层算子** | `extReflCLM`、`extReflCLM_apply` | 无条件 |
| **反射射流 = 算子像** | `extReflJet_jet_eq_clm`、`extReflJet_exists_clm` | 无条件 |
| **Leibniz 层算子** | `extLeibCLM`、`extLeibCLM_apply` | 无条件 |
| **截断射流 = 算子像** | `extTruncJetKcf_jet_eq_clm`、`extTruncJetKcf_jet_eq_clm_apply` | 无条件 |
| **复合层算子**（Faà di Bruno） | `extCompCLM`、`extCompCLM_apply` | 无条件 |
| **复合射流 = 算子像** | `extCompJetKck_jet_eq_clm` | 无条件 |
| **内部片的固定支撑射流** | `extPieceJetFix` | 无条件 |
| **内部片 = 算子像** | `extPieceJetFix_jet_eq_clm`、`extPieceJetFix_jet_eq_clm_apply` | 无条件 |
| **有限和层的算子形式** | `extOpJet_of_pieces_jet_eq_clm` | 无条件（对「各片是算子像」这一前提） |
| **主定理：`E` 的 `γ` 阶射流是输入射流的固定连续线性像** | `extOpJet_eq_clm_apply` | 内部片情形无条件 |
| 边界片（`j i = some l`）的射流 | — | **仍缺**（见下） |

## 四、仍然缺的一件（不在本文件范围）

`D.piece i u`（`j i = some l`）是 `θ_i · (reflect (χ_i · (𝟙_U u ∘ Ψ_l^{-1})) ∘ Ψ_l)`。
把它拆成算子层需要 **`u ∘ Ψ_l^{-1}` 在开半空间上的显式射流（固定公式）**，
而库里的局部载体复合只有「密度序列取极限」的存在性路线：目标 `ext_exists_comp_loc_le_k`
在 `S04r_HalfComp.lean`／`S05k_CkChart.lean` 中仍标为**未交付**，且它即便交付也不含固定公式。
有了它，`extWkpJet_extend`（支撑提升）与 `extCompJetKck`（复合）的算子层在本文件已经就位，
`extOpJet_of_pieces_jet_eq_clm` 立即给出整条 `E` 的算子层。这是缺口 C 剩余的全部内容。

## 五、关于 `hWtime`（类强可测）还差什么

本文件给出的是**逐点**算子层：`jet γ = T(J)`，`T` 是逐点收敛拓扑下的连续线性映射。
要把「输入射流强可测」搬成「输出射流强可测」，还差两步（不属于本文件的缺口 C）：

1. **输入侧**：`t ↦ J(t)` 的可测**代表元**（缺口 A）。`hWtime` 里的对象是 `L²` 类
   `h1ZeroLpVol (W γ s)`，而 `T` 作用在逐点函数上；从类到代表元的可测选取需要额外引理。
2. **输出侧**：`T` 在 `L²` 尺度上有界（即 `T` 下降为 `Lp →L Lp` 的算子）。
   反射层的这一条由剪切的换元公式给出（`ext_memLp_reflFamily` 已含其估计机制），
   Leibniz 层由 `memLp_leib_of_hasCompactSupport` 给出，但把它们整理成 `Lp →L Lp` 的估计
   由 `S09ac_L2W.lean` 的 `extJetL2Layer_*` 补上。

两条都到位后，`hWtime` 由 `Continuous.comp_aestronglyMeasurable` 直接得到。
本文件不把它写进假设，也不假装已经得到。

## 六、陈述对照（§2.5.2）

笔记 L370 的断言（原文）：

```text
又 E 在 H² 尺度上连续，把强可测的 t↦u(t) 送成强可测的 t↦ū(t)
```

对应到本文件：笔记这句话是对**整个 `H²` 值映射**说的；把它按阶拆开，`H²` 范数由
`∑_{|γ|≤2}‖D^γ·‖` 给出，故「`E` 在 `H²` 尺度上连续」等价于
「每个 `|γ| ≤ 2` 的 `γ` 阶分量 `x ↦ D^γ(Eu)(x)` 都是 `(D^β u)_β` 的连续线性像」。
本文件的 `extOpJet_eq_clm_apply` 正是这个逐阶断言的算子形式：

* 笔记「`E` 在 `H²` 尺度上连续」 ↔ `T : JetFam n →L[ℝ] (ℝⁿ → ℝ)`（`ContinuousLinearMap`）；
* 笔记「与 `t` 无关的常数」 ↔ `T` 的量化在 `∀ u J` 之外（`T` 不依赖 `u`、`J`）；
* 笔记 `γ` 的阶数范围 `|γ| ≤ m+1` ↔ 假设 `hγ : γ.length ≤ k`（`k = m+1`，`D : ExtOpData k`）。

**量词顺序**：`∃ T, ∀ u J, jet γ = T J.jet`（`T` 在前，与「固定算子」一致；**不得交换**）。

**反向检查**：把上面三条读回中文 —— 「存在一个连续线性算子 `T`（只依赖固定数据与 `γ`），
使得对任何输入函数 `u` 和它的任何射流 `J`，扩张的 `γ` 阶弱导数代表元都等于 `T` 作用在
`J` 上」——与笔记 L370 的「`E` 在 `H²` 尺度上连续」逐句一致；且本层只断言「是线性像」，
不断言「强可测」，与缺口 A 的分工一致，没有把结论搬进假设。

## 七、记号

`JetFam n := MultiIndex n → ℝⁿ → ℝ` 就是 `ExtWkpJet.jet` 的类型；
值域用逐点收敛（积）拓扑，`: →L[ℝ]` 表示该拓扑下的连续线性映射。
-/

set_option maxHeartbeats 2000000

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace ch05s09

/-! ## 1. 两条砖：加权复合与射流分量求值 -/

/-- 输入侧的**射流族**：把 `γ ↦ D^γ u` 的各阶代表元打包成一个函数族。

这正是 `ExtWkpJet.jet` 的类型（`WeakDeriv/WkpNormLoc.lean:46`），也是本文件所有
算子的定义域。值域取逐点收敛拓扑（`Pi.topology`）。 -/
abbrev JetFam (n : ℕ) := MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ

/-- **加权复合算子** `f ↦ (x ↦ a x · f (Φ x))`。

扩张公式的每一层（反射、截断、复合）的每一项都是这个形状：乘一个固定系数 `a`、
把自变量换成固定的映射 `Φ`。它对 `f` 线性，且对逐点收敛拓扑连续
（每个 `x` 处的取值只依赖 `f (Φ x)` 一个值）。 -/
noncomputable def extMulCompCLM (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n) → ℝ) :
    (EuclideanSpace ℝ (Fin n) → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ) where
  toFun f := fun x => a x * f (Φ x)
  map_add' f g := by
    funext x
    simp [mul_add]
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  cont := by
    rw [continuous_pi_iff]
    intro x
    exact continuous_const.mul (continuous_apply (Φ x))

/-- `extMulCompCLM` 的取值公式。 -/
theorem extMulCompCLM_apply (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n) → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    extMulCompCLM Φ a f = fun x => a x * f (Φ x) := rfl

/-- **射流分量求值算子**：`V ↦ (x ↦ a x · V β (Φ x))`，即「取输入射流的 `β` 分量、
把自变量换成 `Φ`、再乘固定系数 `a`」。

每层的每一项都是若干个这种算子之和；它们就是「射流 ⟼ 射流分量」的线性像的具体形状。 -/
noncomputable def extJetEvalCLM (β : MultiIndex n)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n) → ℝ) :
    JetFam n →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ) :=
  (extMulCompCLM Φ a).comp (ContinuousLinearMap.proj β)

/-- `extJetEvalCLM` 的取值公式：只读输入射流的 `β` 分量。 -/
theorem extJetEvalCLM_apply (β : MultiIndex n)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n) → ℝ) (V : JetFam n) :
    extJetEvalCLM β Φ a V = fun x => a x * V β (Φ x) := rfl

/-- 射流分量求值算子在 `β` 分量上取原值、把其余分量丢掉。 -/
theorem extJetEvalCLM_apply_self (β : MultiIndex n) (V : JetFam n)
    (x : EuclideanSpace ℝ (Fin n)) :
    extJetEvalCLM β id (fun _ => 1) V x = V β x := by
  rw [extJetEvalCLM_apply]
  simp

/-! ## 2. 反射层：Evans 剪切和的算子形式

`extReflFamily m c g is`（`Extension/Extension.lean:2467`）的公式是

```text
if 0 ≤ x_t then g is x
else ∑_j (c_j · (-((j+1)⁻¹))^{is.count t}) · g is (extShear ((j+1)⁻¹) x)
```

它**只读输入射流的 `is` 分量**，且对该分量是剪切加权和。把它写成两个「求值 + 剪切
复合」算子之和，即得反射层的连续线性算子。 -/

/-- **反射层的算子**（`extReflFamily` 的算子形式）。

上支（`0 ≤ x_t`）取 `V is x`，下支取各剪切点的加权和；两支都用指示系数写成
`extJetEvalCLM` 的线性组合，故整层是一个连续线性算子。 -/
noncomputable def extReflCLM [NeZero n] (m : ℕ) (c : Fin (m + 1) → ℝ)
    (is : MultiIndex n) : JetFam n →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ) :=
  extJetEvalCLM is id (fun x => if 0 ≤ x (lastCoord (n := n)) then 1 else 0)
    + ∑ j : Fin (m + 1),
        (c j * (-(((j : ℝ) + 1)⁻¹)) ^ (is.count (lastCoord (n := n)))) •
          extJetEvalCLM is (⇑(extShear (((j : ℝ) + 1)⁻¹)))
            (fun x => if 0 ≤ x (lastCoord (n := n)) then 0 else 1)

/-- **反射层的算子公式**：`extReflCLM` 作用在射流族上就是 `extReflFamily` 的 `is` 分量。 -/
theorem extReflCLM_apply [NeZero n] (m : ℕ) (c : Fin (m + 1) → ℝ) (is : MultiIndex n)
    (g : JetFam n) :
    extReflCLM m c is g = extReflFamily m c g is := by
  funext x
  -- 上支：`extJetEvalCLM is id (指示系数)` 在 `x` 处的值
  have h1 : extJetEvalCLM is id (fun x => if 0 ≤ x (lastCoord (n := n)) then 1 else 0) g x
      = (if 0 ≤ x (lastCoord (n := n)) then 1 else 0) * g is x := rfl
  -- 下支：剪切加权和在 `x` 处的值
  have h2 : (∑ j : Fin (m + 1),
        (c j * (-(((j : ℝ) + 1)⁻¹)) ^ (is.count (lastCoord (n := n)))) •
          extJetEvalCLM is (⇑(extShear (((j : ℝ) + 1)⁻¹)))
            (fun x => if 0 ≤ x (lastCoord (n := n)) then 0 else 1)) g x
      = ∑ j : Fin (m + 1),
          (c j * (-(((j : ℝ) + 1)⁻¹)) ^ (is.count (lastCoord (n := n))))
            * ((if 0 ≤ x (lastCoord (n := n)) then 0 else 1)
                * g is (extShear (((j : ℝ) + 1)⁻¹) x)) := by
    rw [sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun j _ => by
      simp only [smul_apply, Pi.smul_apply, smul_eq_mul, extJetEvalCLM_apply])
  rw [extReflCLM, add_apply, Pi.add_apply, h1, h2]
  simp only [extReflFamily]
  by_cases hx : 0 ≤ x (lastCoord (n := n))
  · simp [hx]
  · simp only [hx, ite_false, zero_mul, zero_add, one_mul]

/-- **反射射流的每阶分量是输入射流的固定连续线性像**：
`(extReflJet …).jet is = extReflCLM m c is G.jet`。

注意右端的算子 `extReflCLM m c is` 只依赖反射阶数 `m`、系数 `c` 与重指标 `is`，
**与输入函数 `w`、输入射流 `G`、支撑条件 `hsupp` 都无关**。 -/
theorem extReflJet_jet_eq_clm [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {m : ℕ}
    {c : Fin (m + 1) → ℝ}
    (hmatch : ∀ l : ℕ, l ≤ m → ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (G : ExtWkpJet p (m + 1) (extHpos n) w)
    (hsupp : ∀ is : MultiIndex n, is.length ≤ m + 1 →
      Function.support (G.jet is) ⊆ extHpos n)
    (is : MultiIndex n) :
    (extReflJet hp1 hmatch G hsupp).jet is = extReflCLM m c is G.jet := by
  rw [extReflJet_apply, extReflCLM_apply]

/-- **反射射流的算子形式（`∃ T` 版）**：存在只依赖 `m`、`c`、`is` 的连续线性算子 `T`，
使得对**一切**输入函数 `w`、射流 `G` 与支撑条件，`is` 阶分量都等于 `T G.jet`。

这是 `S09i.extReflJet` 的算子层；`T` 对 `w`、`G`、`hsupp` 一致。 -/
theorem extReflJet_exists_clm [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {m : ℕ}
    {c : Fin (m + 1) → ℝ}
    (hmatch : ∀ l : ℕ, l ≤ m → ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1)
    (is : MultiIndex n) :
    ∃ T : JetFam n →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ),
      ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ)
        (G : ExtWkpJet p (m + 1) (extHpos n) w)
        (hsupp : ∀ is : MultiIndex n, is.length ≤ m + 1 →
          Function.support (G.jet is) ⊆ extHpos n),
        (extReflJet hp1 hmatch G hsupp).jet is = T G.jet :=
  ⟨extReflCLM m c is, fun _ G hsupp => extReflJet_jet_eq_clm hp1 hmatch G hsupp is⟩

/-! ## 3. Leibniz 层（乘光滑截断）的算子形式

`leib w V is`（`Approximation/Approximation.lean:773`）的公式是

```text
∑_{σ : Mask is} (D^{subIdx is σ} w)(x) · V (subIdx is (not σ))(x)
```

每个 `subIdx is (not σ)` 都是 `is` 的子重指标（`subIdx_length_le`），故整层是
「取输入射流的有限多个分量、各乘固定光滑系数、再相加」，即 `extJetEvalCLM` 的有限和。 -/

/-- **Leibniz 层的算子**（`leib` 的算子形式）：`V ↦ leib w V is`。

`is` 阶分量只读输入射流中 `is` 的**子重指标**分量；系数 `D^σ w` 是固定光滑函数。 -/
noncomputable def extLeibCLM (w : EuclideanSpace ℝ (Fin n) → ℝ) (is : MultiIndex n) :
    JetFam n →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ) :=
  ∑ σ : Mask is, extJetEvalCLM (subIdx is (cmask σ)) id (iterDeriv w (subIdx is σ))

/-- **Leibniz 层的算子公式**：`extLeibCLM w is` 作用在射流族上就是 `leib w · is`。 -/
theorem extLeibCLM_apply (w : EuclideanSpace ℝ (Fin n) → ℝ) (is : MultiIndex n)
    (V : JetFam n) :
    extLeibCLM w is V = leib w V is := by
  funext x
  rw [extLeibCLM, sum_apply, Finset.sum_apply]
  rfl

/-- **截断射流的每阶分量是输入射流的固定连续线性像**。

`extTruncJetKcf`（`S04i:53`）的 `α` 阶分量是 `leib θ (extClampJet J) α`；
钳位 `extClampJet` 只是把 `|t| > k` 的分量置零，而 `leib` 只读 `α` 的子重指标，
故整层是 `extLeibCLM θ α` 作用在输入射流上。 -/
theorem extTruncJetKcf_jet_eq_clm {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k Ω u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (is : MultiIndex n) :
    (extTruncJetKcf hp1 J hθ hθc).jet is = extLeibCLM θ is (extClampJet J) := by
  rw [extLeibCLM_apply]
  rfl

/-- **钳位不影响 `|is| ≤ k` 处的分量**：`leib` 只读 `is` 的子重指标，其阶数不超过 `|is|`。 -/
theorem extLeibCLM_extClampJet_eq {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k Ω u)
    (w : EuclideanSpace ℝ (Fin n) → ℝ) {is : MultiIndex n} (his : is.length ≤ k) :
    extLeibCLM w is (extClampJet J) = extLeibCLM w is J.jet := by
  funext x
  rw [extLeibCLM_apply, extLeibCLM_apply]
  simp only [leib]
  exact Finset.sum_congr rfl (fun σ _ => by
    rw [extClampJet_of_le J ((subIdx_length_le is (cmask σ)).trans his)])

/-- **截断射流的分量 = 输入射流的固定连续线性像**（`|is| ≤ k` 时可以直接取 `J.jet`）。 -/
theorem extTruncJetKcf_jet_eq_clm_apply {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k Ω u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) {is : MultiIndex n} (his : is.length ≤ k) :
    (extTruncJetKcf hp1 J hθ hθc).jet is = extLeibCLM θ is J.jet := by
  rw [extTruncJetKcf_jet_eq_clm, extLeibCLM_extClampJet_eq J θ his]

/-! ## 4. 内部片：固定支撑的射流，以及它的算子形式

`S09i.extPieceJetNone` 的射流是 `extWkpJet_extend` 的输出：`α` 阶（`α ≠ []`）是
`tsupport (θ_i·u) ∩ univ` 的指示函数乘上同一个截断射流。指示集依赖输入函数 `u`，故那一形式
**不是固定算子的像**，不能直接用于 `hWtime`。

本节的 `extPieceJetFix` 改用 `leib θ_i (extClampJet J) α` 本身作代表元：其支撑含于
**固定的** `tsupport θ_i ⊆ U`（`ext_tsupport_leib_subset`），于是每个分量都是固定算子
`extLeibCLM θ_i α` 的像。 -/

/-- **内部片的固定支撑射流**：`j i = none` 时 `D.piece i u = θ_i · u`，
各阶射流取 `leib θ_i (extClampJet J)`，即**不**做 `tsupport` 指示截断。 -/
noncomputable def extPieceJetFix [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (hji : D.j i = none) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u) :
    ExtWkpJet (2 : ℝ≥0∞) k Set.univ (D.piece i u) where
  jet is := leib (D.θ i) (extClampJet J) is
  nil := by
    funext x
    rw [leib_nil]
    show D.θ i x * extClampJet J [] x = D.piece i u x
    rw [extClampJet_of_le (t := ([] : MultiIndex n)) J (Nat.zero_le k), J.nil]
    simp only [ExtOpData.piece, hji]
  memLp is his := by
    have hV : ∀ t : MultiIndex n, MemLp (extClampJet J t) 2 (volume.restrict D.U) := by
      intro t
      by_cases ht : t.length ≤ k
      · rw [extClampJet_of_le J ht]
        exact J.memLp t ht
      · rw [extClampJet_eq_zero J ht]
        exact MemLp.zero
    have hU : MemLp (leib (D.θ i) (extClampJet J) is) 2 (volume.restrict D.U) :=
      memLp_leib_of_hasCompactSupport (D.θcd i) (D.θc i) hV is
    have hsupp : tsupport (leib (D.θ i) (extClampJet J) is) ⊆ D.U :=
      (ext_tsupport_leib_subset _ is).trans (by simpa [hji] using D.θs i)
    have hind : D.U.indicator (leib (D.θ i) (extClampJet J) is)
        = leib (D.θ i) (extClampJet J) is := by
      funext x
      by_cases hx : x ∈ D.U
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        exact (image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h))).symm
    rw [← hind]
    simpa using
      (memLp_indicator_iff_restrict D.Uopen.measurableSet.nullMeasurableSet).mpr hU
  step is i' his := by
    have hV : ∀ t : MultiIndex n, MemLp (extClampJet J t) 2 (volume.restrict D.U) := by
      intro t
      by_cases ht : t.length ≤ k
      · rw [extClampJet_of_le J ht]
        exact J.memLp t ht
      · rw [extClampJet_eq_zero J ht]
        exact MemLp.zero
    have hp1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
    -- `U` 上的 Leibniz 单步恒等式（乘子有界版，不要求 `tsupport θ ⊆ U` 之外的条件）
    have hUstep : extHasWeakDerivOn (leib (D.θ i) (extClampJet J) is)
        (leib (D.θ i) (extClampJet J) (i' :: is)) D.U i' := by
      refine extHasWeakDerivOn_leib_step_of_hasCompactSupport (D.θcd i) (D.θc i) hp1 hV
        (fun t j ht => ?_) i' (by simpa only [List.length_cons] using his)
      have ht' : t.length ≤ k := by
        simp only [List.length_cons] at ht
        omega
      rw [extClampJet_of_le J ht', extClampJet_of_le J ht]
      exact J.step t j ht
    -- 两个代表元的支撑都含于固定的 `tsupport θ_i ⊆ U`，故恒等式从 `U` 搬到全空间
    have hsuppU : tsupport (leib (D.θ i) (extClampJet J) is) ⊆ D.U :=
      (ext_tsupport_leib_subset _ is).trans (by simpa [hji] using D.θs i)
    have hsuppU' : tsupport (leib (D.θ i) (extClampJet J) (i' :: is)) ⊆ D.U :=
      (ext_tsupport_leib_subset _ _).trans (by simpa [hji] using D.θs i)
    have hcu : HasCompactSupport (leib (D.θ i) (extClampJet J) is) :=
      (D.θc i).isCompact.of_isClosed_subset (isClosed_tsupport _) (ext_tsupport_leib_subset _ is)
    have hcg : HasCompactSupport (leib (D.θ i) (extClampJet J) (i' :: is)) :=
      (D.θc i).isCompact.of_isClosed_subset (isClosed_tsupport _)
        (ext_tsupport_leib_subset _ _)
    refine extHasWeakDerivOn.of_tsupport_subset (U := D.U) (Ω := Set.univ) (i := i')
      D.Uopen hcu hcg hsuppU hsuppU' ?_
    simpa only [Set.inter_univ] using hUstep

/-- **内部片的射流分量 = 固定算子的像**（`extClampJet` 形式）。 -/
theorem extPieceJetFix_jet_eq_clm [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (hji : D.j i = none) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u) (is : MultiIndex n) :
    (extPieceJetFix D i hji J).jet is = extLeibCLM (D.θ i) is (extClampJet J) := by
  rw [extLeibCLM_apply]
  rfl

/-- **内部片的射流分量 = 固定算子的像**（`∃ T` 版，`|is| ≤ k`）。

`T = extLeibCLM (θ i) is` 只依赖 `D`、`i`、`is`，**与输入函数 `u`、输入射流 `J` 无关**。 -/
theorem extPieceJetFix_jet_eq_clm_apply [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (hji : D.j i = none) {is : MultiIndex n} (his : is.length ≤ k) :
    ∃ T : JetFam n →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ),
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u),
        (extPieceJetFix D i hji J).jet is = T J.jet :=
  ⟨extLeibCLM (D.θ i) is, fun u J => by
    rw [extPieceJetFix_jet_eq_clm, extLeibCLM_extClampJet_eq J (D.θ i) his]⟩

/-! ## 5. 复合层（Faà di Bruno）的算子形式 -/

/-- 列表映射后的和：加法拆分。 -/
theorem ext_list_sum_map_add {ι : Type*} (l : List ι) (a b : ι → ℝ) :
    (l.map (fun i => a i + b i)).sum = (l.map a).sum + (l.map b).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/-- 列表映射后的和：常数倍。 -/
theorem ext_list_sum_map_mul {ι : Type*} (l : List ι) (c : ℝ) (a : ι → ℝ) :
    (l.map (fun i => c * a i)).sum = c * (l.map a).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/-- 列表和的连续性：各项连续则和在逐点收敛拓扑下连续。 -/
theorem ext_continuous_list_sum_map {ι X : Type*} [TopologicalSpace X] (l : List ι)
    {F : ι → X → ℝ} (hF : ∀ i ∈ l, Continuous (F i)) :
    Continuous (fun g : X => (l.map (fun i => F i g)).sum) := by
  induction l with
  | nil => exact continuous_const
  | cons x xs ih =>
      have hx : Continuous (F x) := hF x (by simp)
      have hxs : Continuous (fun g : X => (xs.map (fun i => F i g)).sum) :=
        ih (fun i hi => hF i (by simp [hi]))
      exact hx.add hxs

/-- **复合层的算子**（`compWkpJet` 的算子形式）：`g ↦ compWkpJet g Φ α`。

它的公式是 Faà di Bruno 项表 `CompTermK.iterTerm α` 上的有限和，每项是
`(D^β u)(Φ x) · (Φ 的若干分量导数的乘积)(x)`，即「取输入射流的 `β` 分量、复合固定的 `Φ`、
乘固定系数」；故整层对 `g` 线性且连续。 -/
noncomputable def extCompCLM (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : MultiIndex n) : JetFam n →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ) where
  toFun g := compWkpJet g Φ α
  map_add' g₁ g₂ := by
    funext x
    show ((CompTermK.iterTerm α).map (fun t => (g₁ + g₂) t.beta (Φ x)
        * CompTermK.phiProd Φ t.gammas x)).sum
      = ((CompTermK.iterTerm α).map (fun t => g₁ t.beta (Φ x)
          * CompTermK.phiProd Φ t.gammas x)).sum
        + ((CompTermK.iterTerm α).map (fun t => g₂ t.beta (Φ x)
            * CompTermK.phiProd Φ t.gammas x)).sum
    rw [show (fun t : CompTermK n => (g₁ + g₂) t.beta (Φ x) * CompTermK.phiProd Φ t.gammas x)
        = fun t => (fun t => g₁ t.beta (Φ x) * CompTermK.phiProd Φ t.gammas x) t
            + (fun t => g₂ t.beta (Φ x) * CompTermK.phiProd Φ t.gammas x) t from by
      funext t
      simp only [Pi.add_apply]
      ring]
    exact ext_list_sum_map_add _ _ _
  map_smul' c g := by
    funext x
    show ((CompTermK.iterTerm α).map (fun t => (c • g) t.beta (Φ x)
        * CompTermK.phiProd Φ t.gammas x)).sum
      = c * ((CompTermK.iterTerm α).map (fun t => g t.beta (Φ x)
          * CompTermK.phiProd Φ t.gammas x)).sum
    rw [show (fun t : CompTermK n => (c • g) t.beta (Φ x) * CompTermK.phiProd Φ t.gammas x)
        = fun t => c * (g t.beta (Φ x) * CompTermK.phiProd Φ t.gammas x) from by
      funext t
      simp only [Pi.smul_apply, smul_eq_mul]
      ring]
    exact ext_list_sum_map_mul _ c _
  cont := by
    rw [continuous_pi_iff]
    intro x
    refine ext_continuous_list_sum_map (CompTermK.iterTerm (n := n) α)
      (F := fun t g => weakEval g Φ t x) (fun t _ => ?_)
    have h1 : Continuous (fun g : JetFam n => g t.beta (Φ x)) :=
      (continuous_apply (Φ x)).comp (continuous_apply t.beta)
    exact h1.mul continuous_const

/-- **复合层的算子公式**：`extCompCLM Φ α` 作用在射流族上就是 `compWkpJet · Φ α`。 -/
theorem extCompCLM_apply (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : MultiIndex n) (g : JetFam n) :
    extCompCLM Φ α g = compWkpJet g Φ α := rfl

/-- **复合射流（`extCompJetKck`）的每阶分量是输入射流的固定连续线性像**：
`α` 阶分量等于 `extCompCLM (⇑Φ) α` 作用在输入射流的选取 `wkpRep hu` 上。

`extCompCLM (⇑Φ) α` 只依赖卡 `Φ` 与重指标 `α`，与输入函数 `u`、以及
`MemWkpOn` 的选取 `wkpRep hu` 都无关。 -/
theorem extCompJetKck_jet_eq_clm {k : ℕ} (hk : 1 ≤ k)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ (k : ℕ∞) (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Φ.target u)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    (α : MultiIndex n) :
    (extCompJetKck hk Φ hΦ hΦsymm hC hCtop hfinT hp1 hp hu hM0 hM).jet α
      = extCompCLM (⇑Φ) α (wkpRep hu) := rfl

/-! ## 6. 有限和层与主定理 -/

/-- **有限和层的算子形式**：若每片的 `γ` 分量都是同一个固定算子族 `T i` 作用在
输入射流 `J` 上，则 `E = ∑_i P_i` 的 `γ` 分量是 `∑_i T i` 作用在 `J` 上。

`T' := ∑ i, T i` 只依赖各片算子，与 `u`、`P`、`J` 都无关。 -/
theorem extOpJet_of_pieces_jet_eq_clm [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (γ : MultiIndex n) (T : Fin D.N → JetFam n →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ)) :
    ∃ T' : JetFam n →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ),
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (P : ∀ i : Fin D.N, ExtWkpJet (2 : ℝ≥0∞) k Set.univ (D.piece i u))
        (J : JetFam n),
        (∀ i : Fin D.N, (P i).jet γ = T i J) →
          (extOpJet_of_pieces D P).jet γ = T' J := by
  refine ⟨∑ i : Fin D.N, T i, ?_⟩
  intro u P J hP
  funext x
  rw [extOpJet_of_pieces_apply, sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => congrFun (hP i) x)

/-- **缺口 C 的主定理（内部片情形）**：若所有片都是内部片（`j i = none`，即
`D.piece i u = θ_i · u`），则对每个 `|γ| ≤ k`，扩张 `E u` 的 `γ` 阶射流分量是
**输入射流的固定连续线性像**：

```text
∃ T : (MultiIndex n → ℝⁿ → ℝ) →L[ℝ] (ℝⁿ → ℝ), ∀ u J, (E u 的 γ 阶射流) = T J
```

`T = ∑_i extLeibCLM (θ i) γ` 只依赖固定数据 `D` 与重指标 `γ`，**与输入函数 `u`
和输入射流 `J` 无关**——这正是笔记 L370「`E` 在 `H²` 尺度上连续」的逐阶算子形式。 -/
theorem extOpJet_eq_clm_apply [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (hint : ∀ i : Fin D.N, D.j i = none) (γ : MultiIndex n) (hγ : γ.length ≤ k) :
    ∃ T : JetFam n →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ),
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u),
        (extOpJet_of_pieces D (fun i => extPieceJetFix D i (hint i) J)).jet γ = T J.jet := by
  refine ⟨∑ i : Fin D.N, extLeibCLM (D.θ i) γ, ?_⟩
  intro u J
  funext x
  rw [extOpJet_of_pieces_apply, sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [extPieceJetFix_jet_eq_clm, extLeibCLM_extClampJet_eq J (D.θ i) hγ])

/-- **`hdW` 接口**：`extOpJet_of_pieces` 的射流逐阶给出 `E u = D.op u` 的弱导数
（`S09t_IIfin.theorem4_ii` 的 `hdW` 所要的形状，只是 `hdW` 还要求对一切 `s` 成立，
这里先给出单个时刻、给定输入射流时的版本）。 -/
theorem extOpJet_hasWeakDerivMulti [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (P : ∀ i : Fin D.N, ExtWkpJet (2 : ℝ≥0∞) k Set.univ (D.piece i u))
    {γ : MultiIndex n} (hγ : γ.length ≤ k) :
    HasWeakDerivMulti (D.op u) γ ((extOpJet_of_pieces D P).jet γ) :=
  extWkpJet_hasWeakDerivMulti_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (extOpJet_of_pieces D P) γ hγ

/-- **主定理与 `hdW` 的合并形式（内部片情形）**：同时给出
（a）`γ` 阶射流是输入射流的固定连续线性像（`hWtime` 一侧的算子层），
（b）`γ` 阶射流就是 `E u` 的弱导数（`hdW` 一侧）。

两者合起来正是 `S09t_IIfin.theorem4_ii` 对 `W γ` 的全部要求中「逐时刻」的部分。 -/
theorem extOpJet_eq_clm_apply_and_hasWeakDerivMulti [NeZero n] {k : ℕ}
    (D : ExtOpData (n := n) k) (hint : ∀ i : Fin D.N, D.j i = none)
    (γ : MultiIndex n) (hγ : γ.length ≤ k) :
    (∃ T : JetFam n →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ),
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u),
        (extOpJet_of_pieces D (fun i => extPieceJetFix D i (hint i) J)).jet γ = T J.jet) ∧
    (∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u),
      HasWeakDerivMulti (D.op u) γ
        ((extOpJet_of_pieces D (fun i => extPieceJetFix D i (hint i) J)).jet γ)) :=
  ⟨extOpJet_eq_clm_apply D hint γ hγ, fun _ J =>
    extOpJet_hasWeakDerivMulti D (fun i => extPieceJetFix D i (hint i) J) hγ⟩

end ch05s09

end LeanProject.PDE
