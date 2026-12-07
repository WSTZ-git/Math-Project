import MathNote.PDE.Ch05.S09g_L2Hm
import MathNote.PDE.Ch05.S03e_CompWkp
import MathNote.PDE.Ch05.S04k_CkComp

/-!
# 第 5 章 §9 定理 4：`D^α(Eu)` 的分解与类层可测性搬运（`S09h`）

对应 LaTeX：`contents/Chapter-05/section-09.tex`，`theorem:ch05-更好空间映射`（L327–379），
证明 `\textbf{Step 1}`（L344–356）。

## 一、先核实：库里已有一般 `k` 的高阶弱链式法则（先前诊断有误）

`S09g_L2Hm.lean` 文件头原先记「本库的弱导数链式法则只到一阶」。**该诊断错误。**
核实结果（逐字对照）：

* `Ch05/S03e_CompWkp.lean:886` `extMemWkpOnLoc.comp_of_memWkp`
  —— `proposition:ch05-复合Wkp` 的**一般 `k`** 版本：`Φ` 为 `C^∞` 微分同胚、`1 ≤ p < ∞`、
  `u ∈ W^{k,p}(Φ.target)`，则 `u∘Φ ∈ W^{k,p}(Φ.source)`；并且对每个 `|α| ≤ k`，
  `D^α(u∘Φ)` 的**弱导数由 Faà di Bruno 显式公式**给出（`:838`
  `extHasWeakDerivMultiOn_compWkp`），代表元就是 `compWkpJet (wkpRep hu) Φ α`。
* `Ch05/S04k_CkComp.lean:1153` `ext_exists_wkpENormLoc_comp_le_kck`
  —— 一般 `k` 的**复合范数估计**：卡只要求 `Φ` 在 `Φ.source` 上 `C^k`、`Φ^{-1}` 在
  `Φ.target` 上 `C¹`、`|det DΦ^{-1}| ≤ C`、`volume Φ.target < ⊤`、`1 ≤ p < ∞`
  （**不再要求整体 `C^∞`**），结论是 `u∘Φ ∈ W^{k,p}(Φ.source)` 且
  `‖u∘Φ‖_{W^{k,p}(W)} ≤ (#项数)·(1+M+⋯+M^k)·C^{1/p}·‖u‖_{W^{k,p}(B)}`
  （`extCompJetKck_le`，`S04k:1089`；常数 `extCompConstK` 只依赖 `n,k,M`，与 `u` 无关）。
  同文件 `:1056` 的 `extCompJetKck` 把该射流**打包**成
  `ExtWkpJet p k Φ.source (u∘Φ)`（`WeakDeriv/WkpNormLoc.lean:43`），
  `jet α = compWkpJet (wkpRep hu) Φ α` —— 即第三节要的「固定显式公式」在**单层复合**
  情形已经就位。

## 二、`S03e` 的显式公式恰好就是任务 1 要的分解

`compWkpJet`（`S03e:494`）按定义是「项表」上的有限和，每一项
`CompTermK.weakEval g Φ t x = g t.beta (Φ x) * CompTermK.phiProd Φ t.gammas x`。
把它拆开：

```text
D^α(u∘Φ) = ∑_{t ∈ iterTerm α} [ (D^{β_t} u)∘Φ ] · [ ∏_r D^{γ_{t,r}}Φ_{l_{t,r}} ]
             ↑ 复合项（`u` 的导数）        ↑ 光滑系数（只依赖 Φ）
```

即**正是**「光滑系数 × `(D^β u)∘Φ`」的有限和；并且项的阶数受控：
`|β_t| ≤ |α| ≤ k`（`S03e:347` `iterTerm_beta_length`），故 `|α| = m+2` 时只需
`u` 的 `≤ m+2` 阶导数 —— 与 `E` 的阶数匹配（`ExtOpData (m+1)` 的反射阶为 `m`，
输出落在 `H^{m+2}`，见 `extOp_memWkpOn_uniform_succ`）。
光滑性：`S03e:114` `contDiff_phiProd`（`Φ` 整体 `C^∞` 时每个 `φ`-因子乘积 `C^∞`）。

本文件第一节把这些事实写成三条可复用的引理（`compWkpJet_apply`、
`compWkpJet_term_contDiff`、`compWkpJet_beta_length_le`）。

## 三、结论：`S03e`/`S04k` 够用，但**单靠它们不够**

它们解决的是「**一个**复合 `u∘Φ` 的弱导数」，而 `E u = ∑_i P_i u` 是**有限和**且每片形如
`θ_i · G_i(θ_i · (𝟙_U u ∘ Ψ_i^{-1})) ∘ Ψ_i`（`S04w:113`），故 `D^α(Eu)` 是
「若干层 Leibniz + 若干层复合 + 反射射流 `extReflFamily`」的嵌套，需要把这些机器
**拼装**成 `E` 的显式射流。这一步本库**没有**（`extOp_memWkpOn` 是存在性陈述，
代表元是 `Classical.choose`，不能直接用于可测性）。

## 四、本文件交付：把「缺口」从 `Classical.choose` 换成显式公式

`S09g` 的可测性定理要求

```text
hcls : ∀ α, AEStronglyMeasurable (fun t => [D^α (Eu(t))])      -- 以 hmzDerivRep 表述
```

`hmzDerivRep` 是 `Classical.choose`（`HmDerivLpTime.lean:48`），除了「是弱导数」外
对其选取**没有任何正则性**；要直接证明它关于 `t` 可测是无从下手的。
本文件证明：**只要为每个 `α` 给出任意一个显式的弱导数族 `P α t`（`t ↦ [P α t]` 可测），
`hmzDerivRep` 的可测性就自动成立** —— 因为弱导数在 `volume` 上只确定到零测集
（`HasWeakDerivMulti.ae_eq`，`WeakDeriv/MultiUniqueness.lean:23`），故两个代表在**每个**
成员时刻的 `L²` 类相同，例外集含于零测集 `{t | Eu(t) ∉ H^{m+2}}`。

| 内容 | Lean 声明 |
|---|---|
| `compWkpJet` 的逐点分解（任务 1 的陈述化） | `compWkpJet_apply` |
| 光滑系数（每项的 `Φ`-因子乘积） | `compWkpJet_term_contDiff` |
| 项的阶数受控 `|β| ≤ |α|` | `compWkpJet_beta_length_le` |
| `h1ZeroLp` 对 a.e. 相等相容 | `h1ZeroLp_congr` |
| **类层搬运（核心）**：由显式弱导数族得 `hmzDerivRep` 的类强可测性 | `aestronglyMeasurable_hmzDerivRep_of_family` |
| 上一行接 `S09g` 的可测性定理 | `aestronglyMeasurable_hmENorm_extOp_of_family` |
| 上一行接 `L²(0,T;H^{m+2})` 归属（任务 2） | `extOp_memL2HmTime_of_family` |

## 五、仍然剩下的实质缺口（诚实声明）

要把 `aestronglyMeasurable_hmENorm_extOp_of_family` 变成**无条件**定理，还差
「`E` 的显式射流」：为每个 `|α| ≤ m+2` 造出一个具体的
`P α : ℝ → ℝⁿ → ℝ`，使 `∀ᵐ t`，`P α t` 是 `Eu(t)` 的 `α` 阶弱导数。按第三节，
它是 `Leibniz（S02i）∘ 复合（S03e）∘ 反射射流（`extReflFamily`）` 的嵌套拼装，
**且每一层都要给出与 `t` 无关的固定公式**（而不是逐函数存在性）。

另有一条**替代路线**可绕开显式射流：利用 `‖D^α w‖_{L²} = sup_φ |∫ w D^α φ|`
（`φ` 取 `C_c^∞` 单位球的可数稠密子集），则 `t ↦ ‖D^α Eu(t)‖` 是可数个可测量函数的
上确界 —— 只需知道 `E` 的**形式伴随** `E^*` 使 `∫ (Eu) ψ = ∫ u (E^*ψ)` 且 `E^*ψ ∈ L²(U)`。
这条路线不需要链式法则，但需要一个可数稠密的试验函数族，同样未做。
-/

set_option maxHeartbeats 2000000

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace ch05s09

open otherSpaces

/-! ## 1. `S03e` 的显式公式：分解为「光滑系数 × `(D^β u)∘Φ`」 -/

section Decomp

/-- **`compWkpJet` 的逐点分解**（任务 1 的陈述化）。

`D^α(u∘Φ)(x)` 的候选弱导数（`S03e:494`）逐点等于项表上的有限和，每一项是

```text
g β (Φ x) · ∏_r D^{γ_r}Φ_{l_r}(x)   —— 「(D^β u)∘Φ」×「只依赖 Φ 的光滑系数」。
```

这里 `g β` 是 `D^β u` 的弱导数代表。 -/
theorem compWkpJet_apply (g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : MultiIndex n)
    (x : EuclideanSpace ℝ (Fin n)) :
    compWkpJet g Φ α x
      = ((CompTermK.iterTerm α).map
          (fun t => g t.beta (Φ x) * CompTermK.phiProd Φ t.gammas x)).sum :=
  rfl

/-- **每一项的光滑系数**：`x ↦ ∏_r D^{γ_r}Φ_{l_r}(x)` 是 `C^∞`（`Φ` 整体 `C^∞` 时）。

这就是「光滑系数 × `(D^β u)∘Φ`」分解里的光滑系数。 -/
theorem compWkpJet_term_contDiff {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ) (t : CompTermK n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => CompTermK.phiProd Φ t.gammas x) :=
  CompTermK.contDiff_phiProd hΦ t.gammas

/-- **项的阶数受控**：`|α| ≤ k` 时，展开式里出现的 `u`-导数阶数 `|β| ≤ k`。

这是「`D^α(Eu)` 只需 `u` 的 `≤ |α|` 阶弱导数」的定量根据：`|α| = m+2` 时只需
`u ∈ H^{m+2}`，与 `ExtOpData (m+1)` 的输出阶数一致。 -/
theorem compWkpJet_beta_length_le {α : MultiIndex n} {t : CompTermK n}
    (ht : t ∈ CompTermK.iterTerm α) : t.beta.length ≤ α.length :=
  CompTermK.iterTerm_beta_length ht

end Decomp

/-! ## 2. 类层搬运：把可测性从显式弱导数族搬到 `hmzDerivRep` 上 -/

section Transfer

/-- **`h1ZeroLp` 对 a.e. 相等相容**：两个 `L²` 函数 a.e. 相等时其 `L²` 类相同。 -/
theorem h1ZeroLp_congr {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    (h : f =ᵐ[volume.restrict Ω] g) : h1ZeroLp Ω f = h1ZeroLp Ω g := by
  rw [h1ZeroLp_eq_toLp hf, h1ZeroLp_eq_toLp hg]
  exact MemLp.toLp_congr hf hg h

/-- **类层搬运（本文件的核心）**。

设对 a.e. `t` 有 `V t ∈ H^k(ℝⁿ)`，且 `P` 是 `V` 的**显式弱导数族**：

* `hwk`：对每个 `α`、a.e. `t`，`P α t` 是 `V t` 的 `α` 阶弱导数；
* `hLp`：对每个 `α`、a.e. `t`，`P α t ∈ L²(ℝⁿ)`；
* `hmeas`：每个 `t ↦ [P α t]` 在 `L²(ℝⁿ)` 中强可测。

则 `hmzDerivRep`（`S09g` 中使用的 `Classical.choose` 代表）也满足同样的类强可测性。

**证明**：`hmzDerivRep Ω k V α t` 与 `P α t` 都是 `V t` 的 `α` 阶弱导数
（前者由 `Classical.choose_spec`），由弱导数唯一性 `HasWeakDerivMulti.ae_eq`
在 `volume` 上 a.e. 相等，进而在 `volume.restrict Set.univ` 上 a.e. 相等，
故两者的 `L²` 类相同（`h1ZeroLp_congr`）。这对**每个成员时刻**成立，
例外集含于零测集 `{t | V t ∉ H^k}`，故 `t ↦ [hmzDerivRep …]` 与
`t ↦ [P α t]` 关于 `μ` a.e. 相等。 -/
theorem aestronglyMeasurable_hmzDerivRep_of_family {k : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {μ : Measure ℝ}
    (hV : ∀ᵐ t ∂μ, MemHkOn k Set.univ (V t))
    (P : ↥(listsUpTo (n := n) k) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hwk : ∀ α : ↥(listsUpTo (n := n) k), ∀ᵐ t ∂μ, HasWeakDerivMulti (V t) α.1 (P α t))
    (hLp : ∀ α : ↥(listsUpTo (n := n) k), ∀ᵐ t ∂μ,
      MemLp (P α t) 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin n)))))
    (hmeas : ∀ α : ↥(listsUpTo (n := n) k),
      AEStronglyMeasurable (fun t => h1ZeroLp Set.univ (P α t)) μ) :
    ∀ α : ↥(listsUpTo (n := n) k),
      AEStronglyMeasurable
        (fun t => h1ZeroLp Set.univ (hmzDerivRep Set.univ k V α t)) μ := by
  intro α
  refine (hmeas α).congr ?_
  filter_upwards [hV, hwk α, hLp α] with t ht hw hlp
  have hrep : MemLp (hmzDerivRep Set.univ k V α t) 2
      (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    memLp_hmzDerivRep α ht
  rw [h1ZeroLp_eq_toLp hlp, h1ZeroLp_eq_toLp hrep]
  refine MemLp.toLp_congr hlp hrep ?_
  have huniq : P α t =ᵐ[volume] hmzDerivRep Set.univ k V α t := by
    rw [hmzDerivRep_of_mem α ht]
    exact HasWeakDerivMulti.ae_eq hw
      (Classical.choose_spec (ht.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).1
  simpa only [Measure.restrict_univ] using huniq

end Transfer

/-! ## 3. 接到 `S09g` 的可测性与 `L²(0,T;H^{m+2})` 归属上 -/

section ExtOp

variable [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))

/-- **任务 1 的可测性（显式公式版）**。

设 `P` 是 `ū = Eu` 的显式弱导数族（`hwk`/`hLp`/`hmeas`，见文件头第五节），则
`t ↦ ‖ū(t)‖_{H^{m+2}(ℝⁿ)}` 可测。

这是 `aestronglyMeasurable_hmENorm_extOp`（`S09g:241`）的「假设换成显式公式」版本：
类层假设 `hcls` 由 `aestronglyMeasurable_hmzDerivRep_of_family` 从 `P` 得到。 -/
theorem aestronglyMeasurable_hmENorm_extOp_of_family
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {T : ℝ}
    (huW : ∀ t, extMemWkpOnLoc 2 (m + 1 + 1) D.U (u t))
    (P : ↥(listsUpTo (n := n) (m + 1 + 1)) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hwk : ∀ α : ↥(listsUpTo (n := n) (m + 1 + 1)),
      ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), HasWeakDerivMulti (D.op (u t)) α.1 (P α t))
    (hLp : ∀ α : ↥(listsUpTo (n := n) (m + 1 + 1)),
      ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        MemLp (P α t) 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin n)))))
    (hmeas : ∀ α : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp Set.univ (P α t))
        (volume.restrict (Set.Ioo 0 T))) :
    AEStronglyMeasurable
      (fun t => (hmENorm Set.univ (m + 1 + 1) (D.op (u t))).toReal)
      (volume.restrict (Set.Ioo 0 T)) := by
  have hV : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemHkOn (m + 1 + 1) Set.univ (D.op (u t)) := by
    filter_upwards with t
    exact memWkpOn_extOp_of_loc D hUb hC1 (huW t)
  exact aestronglyMeasurable_hmENorm_extOp D hV
    (aestronglyMeasurable_hmzDerivRep_of_family hV P hwk hLp hmeas)

/-- **任务 2（`L²(0,T;H^{m+2})` 归属与范数估计）的显式公式版**。

与 `extOp_memL2HmTime`（`S09g:326`）结论相同，但把其中的
「`t ↦ ‖ū(t)‖_{H^{m+2}}` 可测」这一假设换成显式弱导数族 `P` 的可测性
（由 `aestronglyMeasurable_hmENorm_extOp_of_family` 得到）。 -/
theorem extOp_memL2HmTime_of_family
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ t, MemLp (u t) 2 (volume.restrict D.U))
    (huT : otherSpaces.MemLpTime 2 T fun t => (hu t).toLp (u t))
    (huW : ∀ t, extMemWkpOnLoc 2 (m + 1 + 1) D.U (u t))
    (P : ↥(listsUpTo (n := n) (m + 1 + 1)) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hwk : ∀ α : ↥(listsUpTo (n := n) (m + 1 + 1)),
      ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), HasWeakDerivMulti (D.op (u t)) α.1 (P α t))
    (hLp : ∀ α : ↥(listsUpTo (n := n) (m + 1 + 1)),
      ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        MemLp (P α t) 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin n)))))
    (hmeas : ∀ α : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp Set.univ (P α t))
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
                (volume.restrict (Set.Ioo 0 T)) :=
  extOp_memL2HmTime D hUb hC1 hu huT huW
    (aestronglyMeasurable_hmENorm_extOp_of_family D hUb hC1 huW P hwk hLp hmeas) huLp

end ExtOp

end ch05s09

end LeanProject.PDE
