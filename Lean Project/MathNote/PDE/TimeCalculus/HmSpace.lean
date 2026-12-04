import Mathlib
import MathNote.PDE.TimeCalculus.OtherSpaces

/-!
# bundled `H^m_0(Ω)`（$m$ 阶 Lions–Magenes 地基）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射` 的证明前提）。

## 为什么需要本文

`H1ZeroSpace.lean` 为 `m = 1` 构造了 bundled 的 `H^1_0(Ω)`：`h1zSub Ω = range (imgH Ω) ⊆
H1Hilb Ω = PiLp 2 (Fin (n+1) → L²(Ω))`，因此范数公式
`‖h1zMk p‖ = (h1HilbertENorm p.1).toReal` 成立。`betterSpaceMap`
（`OtherSpaces.lean:4430`）需要的是**三层**链
$H^{m+1}_0 \subset H^m_0 \subset H^{m-1}_0$，而 `OtherSpaces.lean` 只把 `H^m` 编成谓词
`MemHkOn m Ω`（`= MemWkpOn 2 m Ω`），`hmENorm` 只是 `ℝ≥0∞` 值的 `sSup` 型半范数，
没有 bundled 空间、没有内积、没有完备性。本文把 `m` 一般化地补齐这一层。

## 载体

对任意阶 `m : ℕ`，取索引集 `↥(listsUpTo m)`（即全部 `|α| ≤ m` 的多指标，与
`wkpENorm 2 m` 求和的索引集**完全一致**），把各阶弱导数的 `L²` 类堆成 ℓ² 乘积空间

```
HmHilb Ω m := PiLp 2 (fun _ : ↥(listsUpTo m) => L²(Ω))
```

再取像 `hmzSub Ω m = range (hmzImgLinear Ω m)`，其中
`hmzImgLinear : HmSubmodule Ω m →ₗ[ℝ] HmHilb Ω m`，`u ↦ (⟦D^α u⟧)_{|α| ≤ m}`
（`D^α u` 用 `MemWkpOn` 中 `Classical.choose` 取出的代表，与 `wkpENorm` 用的是同一组代表）。

* `HmSubmodule Ω m = {u | MemWkp0On 2 m Ω u}` 是函数空间的子模：加法用
  `MemWkp0On.add`（任意阶），零用 `hmz_MemWkp0On_zero`，数乘用
  `hmz_MemWkp0On_const_mul`（本文把 `OtherSpaces.lean` 中仅对 `m = 1` 陈述的
  `MemWkp0On.const_mul` 一般化到任意阶）；
* `HmZeroSpace Ω m = ↥(hmzSub Ω m)`：像本身，带 `NormedAddCommGroup`、
  `NormedSpace ℝ`、`InnerProductSpace ℝ`（子模实例）；
* `HmZeroHilb Ω m = ↥((hmzSub Ω m).topologicalClosure)`：**带 `CompleteSpace` 实例**
  （`hmzClosedSub_completeSpace`，由 `Submodule.topologicalClosure.completeSpace` 直接
  得到，不需要任何解析输入）。这是 `H1ZeroSpace.lean` 中 `H1ZeroHilb` 的同一手法；
  `hmzMkC` 是 `HmSubmodule Ω m → HmZeroHilb Ω m` 的典范映射，且是等距
  （`hmzMkC_norm`）。

## 与 `h1HilbertENorm` / `hmENorm` 的关系

`m = 1` 时 `hmzMkC` 的范数与 `h1HilbertENorm` 的 `ℝ` 值版本一致（两者都是
`(Σ_{|α|≤1} ‖D^α u‖²_{L²})^{\frac{1}{2}}`，即 ℓ² 形式）；而 `hmENorm Ω m u`（定义见
`OtherSpaces.lean`）是**求和**形式 `Σ_{|α|≤m} ‖D^α u‖_{L²}`。两者只差常数
（`card (listsUpTo m)`），本文件给出双向估计（见第六节）。

## 精确状态

**已证**（本文件，零 `sorry`）：

* 任意阶的 `MemWkp0On` 线性结构：`hmz_MemWkp0On_zero`、`hmz_MemWkp0On_const_mul`
  （把 `OtherSpaces.lean` 中仅 `k = 1` 的两条 `MemWkp0On.zero` / `MemWkp0On.const_mul`
  一般化；`MemWkp0On.add` 用 `SobolevBasic.lean` 的任意阶版本）；
* `HmSubmodule`、`hmzDerivLp`、`hmzDerivENorm`、`hmzImgFun`、`HmHilb`、`hmzImgLinear`、
  `hmzSub`、`HmZeroSpace`、`hmzMk` 的定义与基本性质（`hmzImgFun_irrel`、
  `hmzImgFun_add`、`hmzImgFun_smul`、`hmzMk_add`）；
* 范数公式：`hmz_norm_derivLp`（坐标范数）、`hmz_norm_imgFun` / `hmzMk_norm` /
  `hmzMkC_norm`（ℓ² 形式 `(Σ_{|α|≤m} ‖D^α u‖²)^{\frac{1}{2}}`）；
* 拓扑闭包 `hmzClosedSub`、`hmzSub_le_closedSub`、`hmzClosedSub_isClosed`、
  **`CompleteSpace (HmZeroHilb Ω m)`**（实例，`Submodule.topologicalClosure.completeSpace`）、
  等距嵌入 `hmzMkC_norm`、`hmzMkC_dist`、`hmzMkC_add`、`hmzMkC_zero`、
  内积公式 `hmzMkC_inner`；实例核验的内积空间 / 完备 / 范数空间 `example`；
* **与 `hmENorm` 的双向估计**（第六节）：
  `hmz_hmENorm_toReal_le_card_mul_norm : (hmENorm Ω m w).toReal ≤ N · ‖像‖`，
  `hmz_norm_le_hmENorm_toReal : ‖像‖ ≤ (hmENorm Ω m w).toReal`，
  `N = card (listsUpTo m)`；以及 `hmz_hmENorm_eq`、`hmz_hmENorm_toReal`；
* **截断链与压缩性**（第七节）：`hmzRestrictLin`（丢掉 `|α| = m+1` 的坐标）、
  `hmz_norm_restrictLin_le : ‖截断 x‖ ≤ ‖x‖`、`hmzRestrictCLM`（算子范数 `≤ 1`）、
  `hmzRestrictCLM_mem_closedSub`、`hmzToPrev : HmZeroHilb Ω (m+1) →L HmZeroHilb Ω m`
  （`hmz_norm_toPrev_le_one : ‖hmzToPrev‖ ≤ 1`、`hmzToPrev_mkC`），以及三层链
  `hmzChain21 : H^2_0 → H^1_0`、`hmzChain10 : H^1_0 → H^0_0`、
  `hmzChain20 : H^2_0 → H^0_0` 与 `hmz_norm_chain20_le`（`≤ 1`）；
* **`H^m_0(Ω) ↪ L²(Ω)`**（第八节）：`hmzClosedToL2`，算子范数 `≤ 1`。

**已完成**（`HmSpaceClosed.lean`，零 `sorry`）：

1. ✅ **`hmzSub Ω m` 是闭的**（即 `H^m_0(Ω)` 在 `H^m` 范数下完备）：
   `hmz_isClosed_sub`、`hmzSub_eq_closedSub`、`hmzSub_completeSpace`。
   路线是「`hmzSub Ω m ⊆ closure (试验函数的像)`」（`hmz_mem_closure_testImage`，
   用 `MemWkp0On` 自带的试验逼近列）＋「试验函数像的极限仍在像中」
   （`hmz_exists_memWkp0On_img_eq`）。这**绕开了** `h1z_isClosed_range` 式的对角线选列：
   那条路线是为了处理「任意 `H^1_0` 元素的逼近列」，而 `MemWkp0On` 的定义已经给出了
   试验函数列。主引理的技术核心是 `hmz_exists_global_limit`
   （支撑含于 `Ω` 使 `restrict Ω` 与 `volume` 下的 `eLpNorm` 相同）＋
   `h1z_hasWeakDeriv_of_tendsto` 逐多指标归纳；
2. ✅ **`hmzClosedToL2` 的单射性**：`hmzClosedToL2_injective`、
   `hmzClosedToL2_eq_zero_iff`、`hmz_img_eq_zero_of_ae_zero`
   （`m = 1` 时即 `h1zToL2_injective` 的升阶版）。证明用第 1 条把闭包元素写成
   `hmzImgFun U`，再用主引理给出的「`U` 在 `Ωᶜ` 上 `a.e.` 为零」。

**未证**（剩余缺口，按对 `betterSpaceMap` 的依赖顺序）：

3. `betterSpaceMap` 的解析主体：把 `D^αu`（`|α| = m+1`）视为取值于 `L²(Ω)` 的时间函数，
   在 Gelfand 三元组 `H^1_0 ⊂ L² ⊂ H^{-1}`（`H1ZeroTriple.lean` 已给 `m = 1` 的三元组）
   上套用抽象微积分（`osp_hilbertMoreCalculus`），再把各 `α` 的 `C([0,T];L²)` 连续代表
   拼成一个逐点函数并使弱导数相容（一致代表元选取）；
4. `HasWeakDerivTimeAgainst` 只对 `w ∈ C_c^∞(Ω)` 检验，需借助 `u' ∈ L²` 与
   `C_c^∞ ⊂ L²` 的稠密性延拓到 `w ∈ H^1(Ω)`（本工程尚无「`C_c^∞(Ω)` 在 `L²(Ω)` 中稠密」
   的现成引理，需先补）；
5. **陈述层缺口（审计）**：`MemL2HmTime` 只断言
   `t ↦ (hmENorm Ω m (u t)).toReal ∈ L²(0,T)` 与 `a.e. t` 的成员性，**不含**
   `t ↦ [u t] ∈ L²(Ω)`（或 `H^m_0` 值函数）的强可测性；在时间方向零测集上重排 `u` 的取值
   会保持该谓词而破坏强可测性。因此 Lions--Magenes 路线必须先**加强陈述**
   （例如加 `AEStronglyMeasurable (fun t => (u t : L² Ω))`），
   `betterSpaceMap` 目前的假设不足以直接套用抽象微积分。
-/

set_option maxHeartbeats 1000000

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-! ## 一、`W^{m,2}_0(Ω)` 的线性结构（任意阶 `m`）

`SobolevBasic.lean` 只给出任意阶的 `MemWkp0On.add`；`OtherSpaces.lean` 中的
`MemWkp0On.zero` / `MemWkp0On.const_mul` 只对 `k = 1` 陈述。本节把后两条一般化，
使 `{u | MemWkp0On 2 m Ω u}` 对任意 `m` 成为子模。两条证明与 `k = 1` 的原证明逐字相同
（原证明从未用到 `k = 1`）。 -/

/-- 零函数属于任意阶 `W^{m,2}_0(Ω)`（取常试验函数序列 `φ ≡ 0`）。 -/
theorem hmz_MemWkp0On_zero (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    MemWkp0On 2 m Ω (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
  memWkp0On_of_testFunction (p := 2) (k := m)
    ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport_zero]⟩

/-- `W^{m,2}_0(Ω)` 对常数倍封闭（任意阶 `m`）。

与 `MemWkp0On.const_mul`（仅 `k = 1`）的证明相同：把逼近序列 `uₘ` 换成 `c • uₘ`，
弱导数代表换成 `c • g`，再用 `eLpNorm_const_smul` 提出常数因子。 -/
theorem hmz_MemWkp0On_const_mul {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) (h : MemWkp0On 2 m Ω u) :
    MemWkp0On 2 m Ω (c • u) := by
  obtain ⟨h1, uₘ, huₘ, huₘ'⟩ := h
  refine ⟨h1.const_mul c, fun j => c • uₘ j, fun j => ?_, ?_⟩
  · refine ⟨(huₘ j).contDiff.const_smul c, ?_, ?_⟩
    · exact (huₘ j).hasCompactSupport.smul_left (f := fun _ : EuclideanSpace ℝ (Fin n) => c)
    · exact (tsupport_smul_subset_right (fun _ : EuclideanSpace ℝ (Fin n) => c)
        (uₘ j)).trans (huₘ j).tsupport_subset
  · intro α hα
    obtain ⟨g, hg, ht⟩ := huₘ' α hα
    refine ⟨c • g, hg.const_mul c, ?_⟩
    have hd : ∀ j, iterDeriv (c • uₘ j) α = fun x => c * iterDeriv (uₘ j) α x :=
      fun j => iterDeriv_const_mul c (uₘ j) α (huₘ j).contDiff
    have hp : ∀ j, (fun x => iterDeriv (c • uₘ j) α x - (c • g) x) =
        fun x => c * (iterDeriv (uₘ j) α x - g x) := by
      intro j
      funext x
      rw [hd j]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hmul : Tendsto (fun j => ‖c‖ₑ * eLpNorm
        (fun x => iterDeriv (uₘ j) α x - g x) 2 (volume.restrict Ω)) atTop (nhds 0) := by
      have h := (ENNReal.continuous_const_mul (a := ‖c‖ₑ) (by simp)).tendsto (0 : ℝ≥0∞)
      have h2 := h.comp ht
      rw [mul_zero] at h2
      exact h2
    refine tendsto_order.2 ⟨fun a ha => absurd ha (not_lt_of_ge bot_le), fun a ha => ?_⟩
    filter_upwards [((tendsto_order.1 hmul).2 a ha)] with j hj
    rw [hp j]
    have hcs : eLpNorm (fun x => c * (iterDeriv (uₘ j) α x - g x)) 2 (volume.restrict Ω)
        = ‖c‖ₑ * eLpNorm (fun x => iterDeriv (uₘ j) α x - g x) 2 (volume.restrict Ω) :=
      eLpNorm_const_smul c (fun x => iterDeriv (uₘ j) α x - g x) 2 (volume.restrict Ω)
    rw [hcs]
    exact hj

/-! ## 二、载体与像映射 -/

/-- **`H^m_0(Ω)` 作为函数空间的子模**（任意阶 `m`；`m = 0` 时即 `C_c^∞(Ω)` 在 `L²` 中的闭包）。

范数由第五节给出（是 ℓ² 内积范数），模去 `a.e.` 等价的商由 `hmzSub` 完成。 -/
abbrev HmSubmodule (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {
    carrier := {u | MemWkp0On 2 m Ω u}
    add_mem' := fun {u v} hu hv => MemWkp0On.add (p := 2) (k := m) (by norm_num) hu hv
    zero_mem' := hmz_MemWkp0On_zero Ω m
    smul_mem' := fun c {u} hu => hmz_MemWkp0On_const_mul c hu }

/-- 成员关系：`u ∈ HmSubmodule Ω m ↔ MemWkp0On 2 m Ω u`。 -/
theorem hmz_mem_HmSubmodule_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    u ∈ HmSubmodule Ω m ↔ MemWkp0On 2 m Ω u := Iff.rfl

/-- ℓ² 乘积空间 `∏_{|α|≤m} L²(Ω)`，索引集与 `wkpENorm 2 m` 的求和索引集相同。

它带有 `InnerProductSpace ℝ` 与 `CompleteSpace` 实例（`L²(Ω)` 的内积与完备性逐坐标继承）。 -/
abbrev HmHilb (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :=
  PiLp 2 (fun _ : ↥(listsUpTo (n := n) m) => L2 Ω)

/-- 多指标 `α`（`|α| ≤ m`）对应的弱导数代表的 `L²` 类。

代表由 `Classical.choose` 从 `MemWkpOn` 的存在性中取出，与 `wkpENorm` 用的是同一组
（`wkpENorm` 在同一处调用 `Classical.choose`）。 -/
noncomputable def hmzDerivLp (Ω : Set (EuclideanSpace ℝ (Fin n))) {m : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 m Ω u)
    (α : ↥(listsUpTo (n := n) m)) : L2 Ω :=
  (Classical.choose_spec (hu.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).2.toLp
    (Classical.choose (hu.toMemWkpOn α.1 (mem_listsUpTo.mp α.2)))

/-- 多指标 `α` 处弱导数代表的 `L²` 半范数（`ℝ≥0∞` 值），与 `hmzDerivLp` 取同一个代表。 -/
noncomputable def hmzDerivENorm (Ω : Set (EuclideanSpace ℝ (Fin n))) {m : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 m Ω u)
    (α : ↥(listsUpTo (n := n) m)) : ℝ≥0∞ :=
  eLpNorm (Classical.choose (hu.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))) 2 (volume.restrict Ω)

/-- `hmzDerivENorm` 有限（`W^{m,2}_0` 成员的弱导数属于 `L²`）。 -/
theorem hmzDerivENorm_ne_top {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 m Ω u)
    (α : ↥(listsUpTo (n := n) m)) : hmzDerivENorm Ω hu α ≠ ⊤ :=
  ((Classical.choose_spec (hu.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).2.eLpNorm_lt_top).ne

/-- **像映射**：`u ↦ (⟦D^α u⟧)_{|α| ≤ m} : H^m_0(Ω) → ∏_{|α|≤m} L²(Ω)`。 -/
noncomputable def hmzImgFun (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemWkp0On 2 m Ω u) : HmHilb Ω m :=
  WithLp.toLp 2 (fun α : ↥(listsUpTo (n := n) m) => hmzDerivLp Ω hu α)

/-- `hmzImgFun` 在坐标 `α` 处的值就是 `⟦D^α u⟧`。 -/
@[simp]
theorem hmzImgFun_apply {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 m Ω u)
    (α : ↥(listsUpTo (n := n) m)) :
    hmzImgFun Ω m u hu α = hmzDerivLp Ω hu α := by
  simp [hmzImgFun]

/-- `hmzImgFun` 与成员性证明无关（`MemWkp0On` 是 `Prop`）。 -/
theorem hmzImgFun_irrel {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h1 h2 : MemWkp0On 2 m Ω u) :
    hmzImgFun Ω m u h1 = hmzImgFun Ω m u h2 := by
  simp only [hmzImgFun]

/-- **`hmzImgFun` 保持加法**（逐坐标用多指标弱导数的 a.e. 唯一性）。

与 `imgFun_add` 同构：`u + v` 在 `α` 处的任取弱导数代表与两个代表的 a.e. 和相等
（`HasWeakDerivMulti.add` + `HasWeakDerivMulti.ae_eq`），再用 `MemLp.toLp_congr`
与 `MemLp.toLp_add` 过渡。 -/
theorem hmzImgFun_add {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 m Ω u)
    (hv : MemWkp0On 2 m Ω v) (huv : MemWkp0On 2 m Ω (u + v)) :
    hmzImgFun Ω m (u + v) huv = hmzImgFun Ω m u hu + hmzImgFun Ω m v hv := by
  refine PiLp.ext (fun α => ?_)
  rw [hmzImgFun_apply, PiLp.add_apply, hmzImgFun_apply, hmzImgFun_apply]
  simp only [hmzDerivLp]
  have hα : α.1.length ≤ m := mem_listsUpTo.mp α.2
  have h1 : HasWeakDerivMulti (u + v) α.1
      (Classical.choose (huv.toMemWkpOn α.1 hα)) :=
    (Classical.choose_spec (huv.toMemWkpOn α.1 hα)).1
  have h2 : HasWeakDerivMulti u α.1 (Classical.choose (hu.toMemWkpOn α.1 hα)) :=
    (Classical.choose_spec (hu.toMemWkpOn α.1 hα)).1
  have h3 : HasWeakDerivMulti v α.1 (Classical.choose (hv.toMemWkpOn α.1 hα)) :=
    (Classical.choose_spec (hv.toMemWkpOn α.1 hα)).1
  have hsum : HasWeakDerivMulti (u + v) α.1
      (Classical.choose (hu.toMemWkpOn α.1 hα) + Classical.choose (hv.toMemWkpOn α.1 hα)) :=
    h2.add h3
  have hae := h1.ae_eq hsum
  rw [show (Classical.choose_spec (huv.toMemWkpOn α.1 hα)).2.toLp
        (Classical.choose (huv.toMemWkpOn α.1 hα))
      = ((Classical.choose_spec (hu.toMemWkpOn α.1 hα)).2.add
          (Classical.choose_spec (hv.toMemWkpOn α.1 hα)).2).toLp
          (Classical.choose (hu.toMemWkpOn α.1 hα) + Classical.choose (hv.toMemWkpOn α.1 hα))
      from MemLp.toLp_congr _ _ (ae_restrict_of_ae hae)]
  exact MemLp.toLp_add _ _

/-- **`hmzImgFun` 保持数乘**。 -/
theorem hmzImgFun_smul {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) (hu : MemWkp0On 2 m Ω u)
    (hcu : MemWkp0On 2 m Ω (c • u)) :
    hmzImgFun Ω m (c • u) hcu = c • hmzImgFun Ω m u hu := by
  refine PiLp.ext (fun α => ?_)
  rw [hmzImgFun_apply, PiLp.smul_apply, hmzImgFun_apply]
  simp only [hmzDerivLp]
  have hα : α.1.length ≤ m := mem_listsUpTo.mp α.2
  have h1 : HasWeakDerivMulti (c • u) α.1
      (Classical.choose (hcu.toMemWkpOn α.1 hα)) :=
    (Classical.choose_spec (hcu.toMemWkpOn α.1 hα)).1
  have h2 : HasWeakDerivMulti u α.1 (Classical.choose (hu.toMemWkpOn α.1 hα)) :=
    (Classical.choose_spec (hu.toMemWkpOn α.1 hα)).1
  have hae : Classical.choose (hcu.toMemWkpOn α.1 hα)
      =ᵐ[volume] c • Classical.choose (hu.toMemWkpOn α.1 hα) :=
    h1.ae_eq (HasWeakDerivMulti.const_mul c h2)
  rw [show (Classical.choose_spec (hcu.toMemWkpOn α.1 hα)).2.toLp
        (Classical.choose (hcu.toMemWkpOn α.1 hα))
      = ((Classical.choose_spec (hu.toMemWkpOn α.1 hα)).2.const_smul c).toLp
          (c • Classical.choose (hu.toMemWkpOn α.1 hα))
      from MemLp.toLp_congr _ _ (ae_restrict_of_ae hae)]
  exact MemLp.toLp_const_smul c _

/-- **`H^m_0(Ω)` 的像映射作为线性映射**。 -/
noncomputable def hmzImgLinear (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    HmSubmodule Ω m →ₗ[ℝ] HmHilb Ω m where
  toFun p := hmzImgFun Ω m p.1 p.2
  map_add' p q := hmzImgFun_add (u := p.1) (v := q.1) p.2 q.2 (p + q).2
  map_smul' c p := hmzImgFun_smul (u := p.1) c p.2 (c • p).2

/-- `H^m_0(Ω)`（模去 `a.e.` 等价）在 ℓ² 乘积空间中的像，作为子模。 -/
noncomputable def hmzSub (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    Submodule ℝ (HmHilb Ω m) :=
  LinearMap.range (hmzImgLinear Ω m)

/-- 成员关系：`x` 属于 `hmzSub Ω m` 当且仅当它是某个 `p : HmSubmodule Ω m` 的像。 -/
theorem hmzSub_mem_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ} {x : HmHilb Ω m} :
    x ∈ hmzSub Ω m ↔ ∃ p : HmSubmodule Ω m, hmzImgFun Ω m p.1 p.2 = x :=
  Iff.rfl

/-- **bundled 空间 `H^m_0(Ω)`**（ℓ² 乘积空间中像本身，即模去 `a.e.` 等价后的 `H^m_0(Ω)`）。 -/
abbrev HmZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) : Type := ↥(hmzSub Ω m)

/-- **典范映射** `H^m_0(Ω) → HmZeroSpace Ω m`，`u ↦ (⟦D^α u⟧)_{|α| ≤ m}`。 -/
noncomputable def hmzMk (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ)
    (p : HmSubmodule Ω m) : HmZeroSpace Ω m :=
  ⟨hmzImgFun Ω m p.1 p.2, hmzSub_mem_iff.mpr ⟨p, rfl⟩⟩

/-- `hmzMk` 的底层元素就是 `hmzImgFun p`。 -/
@[simp]
theorem hmzMk_coe {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ} (p : HmSubmodule Ω m) :
    (hmzMk Ω m p : HmHilb Ω m) = hmzImgFun Ω m p.1 p.2 := rfl

/-- **范数公式（像的 ℓ² 形式）**：`‖hmzImgFun u‖ = (Σ_{|α|≤m} ‖D^α u‖²_{L²})^{\frac{1}{2}}`。 -/
theorem hmz_norm_imgFun {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 m Ω u) :
    ‖hmzImgFun Ω m u hu‖ =
      Real.sqrt (∑ α : ↥(listsUpTo (n := n) m), ‖hmzDerivLp Ω hu α‖ ^ 2) := by
  rw [hmzImgFun, PiLp.norm_eq_of_L2]

/-- 单个坐标的范数就是对应弱导数代表的 `L²` 半范数（`ℝ` 值）。 -/
theorem hmz_norm_derivLp {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 m Ω u)
    (α : ↥(listsUpTo (n := n) m)) :
    ‖hmzDerivLp Ω hu α‖ = (hmzDerivENorm Ω hu α).toReal :=
  Lp.norm_toLp _ _

/-- **范数公式**：`hmzMk p` 的范数是各阶弱导数 `L²` 半范数平方和的平方根。 -/
theorem hmzMk_norm {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    (p : HmSubmodule Ω m) :
    ‖hmzMk Ω m p‖ =
      Real.sqrt (∑ α : ↥(listsUpTo (n := n) m), (hmzDerivENorm Ω p.2 α).toReal ^ 2) := by
  have hp : MemWkp0On 2 m Ω p.1 := p.2
  have h : ‖hmzMk Ω m p‖ = ‖hmzImgFun Ω m p.1 hp‖ := rfl
  rw [h, hmz_norm_imgFun hp]
  exact congrArg Real.sqrt (Finset.sum_congr rfl (fun α _ => by rw [hmz_norm_derivLp hp]))

/-- `hmzMk` 保持加法。 -/
theorem hmzMk_add {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    (p q : HmSubmodule Ω m) : hmzMk Ω m (p + q) = hmzMk Ω m p + hmzMk Ω m q := by
  apply Subtype.ext
  show hmzImgFun Ω m (p + q).1 (p + q).2
    = hmzImgFun Ω m p.1 p.2 + hmzImgFun Ω m q.1 q.2
  exact hmzImgFun_add (u := p.1) (v := q.1) p.2 q.2 (p + q).2

/-! ## 三、完备化：`hmzSub Ω m` 的拓扑闭包

与 `H1ZeroSpace.lean` 中 `H1ZeroHilb` 的构造完全相同：闭包自动是闭子模，因此自动完备。
这是 Lions–Magenes 可直接使用的 bundled Hilbert 空间 `V = H^m_0(Ω)`。 -/

/-- `H^m_0(Ω)` 的像在 `HmHilb Ω m` 中的拓扑闭包（自动是闭子模）。 -/
noncomputable def hmzClosedSub (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    Submodule ℝ (HmHilb Ω m) :=
  (hmzSub Ω m).topologicalClosure

/-- **完备的 bundled `H^m_0(Ω)`**（像的闭包），带 `CompleteSpace` 实例。 -/
abbrev HmZeroHilb (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) : Type := ↥(hmzClosedSub Ω m)

/-- `hmzClosedSub Ω m` 是闭子模。 -/
theorem hmzClosedSub_isClosed (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    IsClosed ((hmzClosedSub Ω m : Submodule ℝ (HmHilb Ω m)) : Set (HmHilb Ω m)) :=
  isClosed_closure

/-- **完备性**：`HmZeroHilb Ω m` 完备（`HmHilb Ω m` 完备，闭子集完备）。 -/
instance hmzClosedSub_completeSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    CompleteSpace (HmZeroHilb Ω m) :=
  Submodule.topologicalClosure.completeSpace (hmzSub Ω m)

/-- `H^m_0(Ω)` 的像含于其闭包。 -/
theorem hmzSub_le_closedSub (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    hmzSub Ω m ≤ hmzClosedSub Ω m :=
  Submodule.le_topologicalClosure _

/-- `HmSubmodule Ω m` 映入完备化空间。 -/
noncomputable def hmzMkC (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ)
    (p : HmSubmodule Ω m) : HmZeroHilb Ω m :=
  ⟨hmzImgFun Ω m p.1 p.2, hmzSub_le_closedSub Ω m (hmzSub_mem_iff.mpr ⟨p, rfl⟩)⟩

/-- `hmzMkC` 的底层元素是 `hmzImgFun p`。 -/
@[simp]
theorem hmzMkC_coe {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ} (p : HmSubmodule Ω m) :
    (hmzMkC Ω m p : HmHilb Ω m) = hmzImgFun Ω m p.1 p.2 := rfl

/-- **等距**：`H^m_0(Ω)` 映入完备化空间时范数不变。 -/
theorem hmzMkC_norm {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ} (p : HmSubmodule Ω m) :
    ‖hmzMkC Ω m p‖ =
      Real.sqrt (∑ α : ↥(listsUpTo (n := n) m), (hmzDerivENorm Ω p.2 α).toReal ^ 2) :=
  hmzMk_norm p

/-- **等距（差的版本）**：`hmzMkC` 保持距离。 -/
theorem hmzMkC_dist {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    (p q : HmSubmodule Ω m) :
    dist (hmzMkC Ω m p) (hmzMkC Ω m q)
      = ‖hmzImgFun Ω m p.1 p.2 - hmzImgFun Ω m q.1 q.2‖ := by
  rw [dist_eq_norm]
  rfl

/-- `hmzMkC` 保持加法。 -/
theorem hmzMkC_add {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    (p q : HmSubmodule Ω m) :
    hmzMkC Ω m (p + q) = hmzMkC Ω m p + hmzMkC Ω m q := by
  apply Subtype.ext
  show hmzImgFun Ω m (p + q).1 (p + q).2
    = hmzImgFun Ω m p.1 p.2 + hmzImgFun Ω m q.1 q.2
  exact hmzImgFun_add (u := p.1) (v := q.1) p.2 q.2 (p + q).2

/-- `hmzMkC` 把零映到零。 -/
theorem hmzMkC_zero (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    hmzMkC Ω m (0 : HmSubmodule Ω m) = 0 := by
  apply Subtype.ext
  show hmzImgFun Ω m (0 : EuclideanSpace ℝ (Fin n) → ℝ) (hmz_MemWkp0On_zero Ω m) = 0
  refine PiLp.ext (fun α => ?_)
  rw [hmzImgFun_apply, PiLp.zero_apply]
  simp only [hmzDerivLp]
  have hα : α.1.length ≤ m := mem_listsUpTo.mp α.2
  have h0 : MemLp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict Ω) := by simp
  have h1 : HasWeakDerivMulti (0 : EuclideanSpace ℝ (Fin n) → ℝ) α.1
      (Classical.choose ((hmz_MemWkp0On_zero Ω m).toMemWkpOn α.1 hα)) :=
    (Classical.choose_spec ((hmz_MemWkp0On_zero Ω m).toMemWkpOn α.1 hα)).1
  have hae : Classical.choose ((hmz_MemWkp0On_zero Ω m).toMemWkpOn α.1 hα)
      =ᵐ[volume] 0 :=
    h1.ae_eq (hasWeakDerivMulti_zero α.1)
  rw [show (Classical.choose_spec ((hmz_MemWkp0On_zero Ω m).toMemWkpOn α.1 hα)).2.toLp
        (Classical.choose ((hmz_MemWkp0On_zero Ω m).toMemWkpOn α.1 hα))
      = h0.toLp 0 from MemLp.toLp_congr _ _ (ae_restrict_of_ae hae)]
  exact MemLp.toLp_zero h0

/-- **内积公式**：`HmZeroHilb Ω m` 的内积是各阶弱导数 `L²` 内积之和。 -/
theorem hmzMkC_inner {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    (p q : HmSubmodule Ω m) :
    ⟪hmzMkC Ω m p, hmzMkC Ω m q⟫ =
      ∑ α : ↥(listsUpTo (n := n) m),
        ∫ x in Ω,
          Classical.choose (p.2.toMemWkpOn α.1 (mem_listsUpTo.mp α.2)) x *
            Classical.choose (q.2.toMemWkpOn α.1 (mem_listsUpTo.mp α.2)) x := by
  have hp : MemWkp0On 2 m Ω p.1 := p.2
  have hq : MemWkp0On 2 m Ω q.1 := q.2
  rw [Submodule.coe_inner, hmzMkC_coe, hmzMkC_coe]
  rw [show (hmzImgFun Ω m p.1 p.2 : HmHilb Ω m) = hmzImgFun Ω m p.1 hp from rfl,
    show (hmzImgFun Ω m q.1 q.2 : HmHilb Ω m) = hmzImgFun Ω m q.1 hq from rfl]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  exact inner_toLp_toLp_eq_integral (Ω := Ω)
    (y := Classical.choose (hp.toMemWkpOn α.1 (mem_listsUpTo.mp α.2)))
    (f := Classical.choose (hq.toMemWkpOn α.1 (mem_listsUpTo.mp α.2)))
    (Classical.choose_spec (hp.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).2
    (Classical.choose_spec (hq.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).2

/-! ## 六、与 `hmENorm` 的关系

`OtherSpaces.lean` 的 `hmENorm Ω m w` 是**求和**形式 `Σ_{|α|≤m} ‖D^α w‖_{L²}`
（`wkpENorm 2 m`）的上确界，而 `hmzImgFun` 的范数是**ℓ²** 形式
`(Σ_{|α|≤m} ‖D^α w‖²)^{\frac{1}{2}}`。本节证明两者互相控制（常数 `card (listsUpTo m)`），
这就是把 bundled 空间接回 Evans 原文 `‖·‖_{H^{m+1}}` 估计的桥梁。 -/

/-- `hmENorm Ω m w` 在成员处退化为 `wkpENorm 2 m Ω w`（`sSup` 只含一个值）。 -/
theorem hmz_hmENorm_eq {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemHkOn m Ω w) :
    hmENorm Ω m w = wkpENorm 2 m Ω w h.toMemWkpOn := by
  apply le_antisymm
  · apply sSup_le
    rintro r ⟨-, rfl⟩
    exact le_rfl
  · exact le_sSup ⟨h, rfl⟩

/-- **`hmENorm` 的 `ℝ` 值显式形式**：各阶弱导数 `L²` 半范数之和。 -/
theorem hmz_hmENorm_toReal {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemWkp0On 2 m Ω w) :
    (hmENorm Ω m w).toReal =
      ∑ α : ↥(listsUpTo (n := n) m), (hmzDerivENorm Ω hw α).toReal := by
  have hfun : (∑ is ∈ (listsUpTo (n := n) m).attach,
        eLpNorm (Classical.choose (hw.toMemWkpOn is.1 (mem_listsUpTo.mp is.2))) 2
          (volume.restrict Ω))
      = ∑ is ∈ (listsUpTo (n := n) m).attach, hmzDerivENorm Ω hw is := rfl
  rw [hmz_hmENorm_eq hw.toMemWkpOn, wkpENorm, hfun]
  rw [ENNReal.toReal_sum (fun α _ => hmzDerivENorm_ne_top hw α)]
  rw [Finset.univ_eq_attach]

/-- **求和形式被 ℓ² 形式控制**：`(hmENorm Ω m w).toReal ≤ N · ‖像‖`，
`N = card (listsUpTo m)` 即 `|α| ≤ m` 的多指标个数。 -/
theorem hmz_hmENorm_toReal_le_card_mul_norm {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemWkp0On 2 m Ω w) :
    (hmENorm Ω m w).toReal ≤
      ((listsUpTo (n := n) m).card : ℝ) * ‖hmzImgFun Ω m w hw‖ := by
  rw [hmz_hmENorm_toReal hw]
  have hterm : ∀ α : ↥(listsUpTo (n := n) m),
      (hmzDerivENorm Ω hw α).toReal ≤ ‖hmzImgFun Ω m w hw‖ := by
    intro α
    rw [← hmz_norm_derivLp hw]
    exact PiLp.norm_apply_le _ α
  calc ∑ α : ↥(listsUpTo (n := n) m), (hmzDerivENorm Ω hw α).toReal
      ≤ ∑ _α : ↥(listsUpTo (n := n) m), ‖hmzImgFun Ω m w hw‖ :=
        Finset.sum_le_sum (fun α _ => hterm α)
    _ = ((listsUpTo (n := n) m).card : ℝ) * ‖hmzImgFun Ω m w hw‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

/-- **ℓ² 形式被求和形式控制**：`‖像‖ ≤ (hmENorm Ω m w).toReal`
（有限项下 `(Σ a²)^{\frac{1}{2}} ≤ Σ a`，`a ≥ 0`）。 -/
theorem hmz_norm_le_hmENorm_toReal {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemWkp0On 2 m Ω w) :
    ‖hmzImgFun Ω m w hw‖ ≤ (hmENorm Ω m w).toReal := by
  set a : ↥(listsUpTo (n := n) m) → ℝ := fun α => (hmzDerivENorm Ω hw α).toReal with ha
  have ha0 : ∀ α, 0 ≤ a α := fun _ => ENNReal.toReal_nonneg
  have hnorm : ‖hmzImgFun Ω m w hw‖ = Real.sqrt (∑ α, a α ^ 2) := by
    rw [hmz_norm_imgFun hw]
    refine congrArg Real.sqrt (Finset.sum_congr rfl (fun α _ => ?_))
    rw [hmz_norm_derivLp hw]
  rw [hnorm, hmz_hmENorm_toReal hw]
  have hsq : (∑ α : ↥(listsUpTo (n := n) m), a α) ^ 2
      = ∑ α : ↥(listsUpTo (n := n) m),
          ∑ β : ↥(listsUpTo (n := n) m), a α * a β := by
    rw [sq, Finset.sum_mul_sum]
  calc Real.sqrt (∑ α, a α ^ 2) ≤ Real.sqrt ((∑ α, a α) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [hsq]
        refine Finset.sum_le_sum (fun α _ => ?_)
        calc a α ^ 2 = a α * a α := by ring
          _ ≤ ∑ β, a α * a β :=
              Finset.single_le_sum (f := fun β => a α * a β)
                (fun β _ => mul_nonneg (ha0 α) (ha0 β)) (Finset.mem_univ α)
    _ = ∑ α, a α := Real.sqrt_sq (Finset.sum_nonneg (fun α _ => ha0 α))

/-! ## 七、截断链 `H^{m+1}_0(Ω) → H^m_0(Ω)`

Lions–Magenes 的三元组 `H^{m+1}_0 ⊂ H^m_0 ⊂ H^{m-1}_0` 需要两层**压缩嵌入**：
`|α| ≤ m` 的坐标是 `|α| ≤ m+1` 的坐标的子集，故截断（丢掉 `|α| = m+1` 的坐标）
是范数 `≤ 1` 的线性映射，并诱导完备化空间之间的连续线性映射 `hmzToPrev`。 -/

/-- 索引嵌入 `↥(listsUpTo m) → ↥(listsUpTo (m+1))`（`|α| ≤ m ⇒ |α| ≤ m+1`）。 -/
def hmzIdxSucc (m : ℕ) : ↥(listsUpTo (n := n) m) → ↥(listsUpTo (n := n) (m + 1)) :=
  fun α => ⟨α.1, listsUpTo_mono (Nat.le_succ m) α.2⟩

/-- `hmzIdxSucc` 是单射。 -/
theorem hmzIdxSucc_injective (m : ℕ) : Function.Injective (hmzIdxSucc (n := n) m) := by
  intro α β h
  have h' : (hmzIdxSucc (n := n) m α).1 = (hmzIdxSucc (n := n) m β).1 := by rw [h]
  exact Subtype.ext h'

/-- 截断线性映射：丢掉 `|α| = m+1` 的坐标。 -/
noncomputable def hmzRestrictLin (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    HmHilb Ω (m + 1) →ₗ[ℝ] HmHilb Ω m where
  toFun x := WithLp.toLp 2 (fun α : ↥(listsUpTo (n := n) m) => x (hmzIdxSucc m α))
  map_add' x y := by
    refine PiLp.ext (fun α => ?_)
    rfl
  map_smul' c x := by
    refine PiLp.ext (fun α => ?_)
    rfl

/-- 截断算子在坐标 `α` 处的值就是 `x` 在嵌入索引处的值。 -/
theorem hmzRestrictLin_apply {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    (x : HmHilb Ω (m + 1)) (α : ↥(listsUpTo (n := n) m)) :
    hmzRestrictLin Ω m x α = x (hmzIdxSucc m α) := rfl

/-- **压缩性**：截断算子的范数 `≤ 1`（ℓ² 范数对坐标子集单调）。 -/
theorem hmz_norm_restrictLin_le (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ)
    (x : HmHilb Ω (m + 1)) : ‖hmzRestrictLin Ω m x‖ ≤ ‖x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  calc ∑ α : ↥(listsUpTo (n := n) m), ‖hmzRestrictLin Ω m x α‖ ^ 2
      = ∑ α : ↥(listsUpTo (n := n) m), ‖x (hmzIdxSucc m α)‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun α _ => ?_)
        rw [hmzRestrictLin_apply]
    _ = ∑ γ ∈ (Finset.univ.image (hmzIdxSucc (n := n) m)), ‖x γ‖ ^ 2 := by
        rw [Finset.sum_image]
        exact fun α _ β _ h => hmzIdxSucc_injective m h
    _ ≤ ∑ γ : ↥(listsUpTo (n := n) (m + 1)), ‖x γ‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => by positivity)

/-- 截断算子作为连续线性映射，算子范数 `≤ 1`。 -/
noncomputable def hmzRestrictCLM (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    HmHilb Ω (m + 1) →L[ℝ] HmHilb Ω m :=
  LinearMap.mkContinuous (hmzRestrictLin Ω m) 1
    (fun x => by simpa using hmz_norm_restrictLin_le Ω m x)

/-- 截断连续线性映射就是 `hmzRestrictLin`。 -/
theorem hmzRestrictCLM_apply {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    (x : HmHilb Ω (m + 1)) : hmzRestrictCLM Ω m x = hmzRestrictLin Ω m x := rfl

/-- **截断把 `H^{m+1}_0` 的像送入 `H^m_0` 的像**。

`(⟦D^α u⟧)_{|α|≤m+1} ↦ (⟦D^α u⟧)_{|α|≤m}`：截断后的每个坐标都是同一个
`Classical.choose` 代表的 `L²` 类（`MemWkp0On.mono` 只改长度证明，不改代表）。 -/
theorem hmzRestrictLin_mem_sub {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {x : HmHilb Ω (m + 1)} (hx : x ∈ hmzSub Ω (m + 1)) :
    hmzRestrictLin Ω m x ∈ hmzSub Ω m := by
  obtain ⟨p, rfl⟩ := hx
  refine ⟨⟨p.1, MemWkp0On.mono (Nat.le_succ m) p.2⟩, ?_⟩
  refine PiLp.ext (fun α => ?_)
  show hmzImgFun Ω m p.1 (MemWkp0On.mono (Nat.le_succ m) p.2) α
    = hmzRestrictLin Ω m (hmzImgFun Ω (m + 1) p.1 p.2) α
  rw [hmzRestrictLin_apply, hmzImgFun_apply, hmzImgFun_apply]
  rfl

/-- **截断把完备化空间送进完备化空间**（闭集的原像论证）。 -/
theorem hmzRestrictCLM_mem_closedSub {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    {x : HmHilb Ω (m + 1)} (hx : x ∈ hmzClosedSub Ω (m + 1)) :
    hmzRestrictCLM Ω m x ∈ hmzClosedSub Ω m := by
  have hpre : IsClosed ((hmzRestrictCLM Ω m) ⁻¹'
      ((hmzClosedSub Ω m : Submodule ℝ (HmHilb Ω m)) : Set (HmHilb Ω m))) :=
    (hmzClosedSub_isClosed Ω m).preimage (hmzRestrictCLM Ω m).continuous
  have hsub : ((hmzSub Ω (m + 1) : Submodule ℝ (HmHilb Ω (m + 1))) : Set (HmHilb Ω (m + 1)))
      ⊆ (hmzRestrictCLM Ω m) ⁻¹'
          ((hmzClosedSub Ω m : Submodule ℝ (HmHilb Ω m)) : Set (HmHilb Ω m)) := by
    intro y hy
    change hmzRestrictCLM Ω m y ∈ hmzClosedSub Ω m
    rw [hmzRestrictCLM_apply]
    exact hmzSub_le_closedSub Ω m (hmzRestrictLin_mem_sub hy)
  exact closure_minimal hsub hpre hx

/-- **截断嵌入** `H^{m+1}_0(Ω) → H^m_0(Ω)`：完备化空间之间的连续线性映射，
算子范数 `≤ 1`。这是 Gelfand 三元组的包含映射。 -/
noncomputable def hmzToPrev (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    HmZeroHilb Ω (m + 1) →L[ℝ] HmZeroHilb Ω m :=
  ((hmzRestrictCLM Ω m).comp (Submodule.subtypeL (hmzClosedSub Ω (m + 1)))).codRestrict
    (hmzClosedSub Ω m) (fun x => hmzRestrictCLM_mem_closedSub x.2)

/-- `hmzToPrev` 的底层映射是截断算子。 -/
theorem hmzToPrev_coe {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    (x : HmZeroHilb Ω (m + 1)) :
    (hmzToPrev Ω m x : HmHilb Ω m) = hmzRestrictLin Ω m (x : HmHilb Ω (m + 1)) := rfl

/-- **`hmzToPrev` 是压缩的**（逐点）。 -/
theorem hmz_norm_toPrev_le {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    (x : HmZeroHilb Ω (m + 1)) : ‖hmzToPrev Ω m x‖ ≤ ‖x‖ := by
  calc ‖hmzToPrev Ω m x‖ = ‖hmzRestrictLin Ω m (x : HmHilb Ω (m + 1))‖ := rfl
    _ ≤ ‖(x : HmHilb Ω (m + 1))‖ := hmz_norm_restrictLin_le Ω m _
    _ = ‖x‖ := rfl

/-- **`hmzToPrev` 的算子范数 `≤ 1`**。 -/
theorem hmz_norm_toPrev_le_one (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    ‖hmzToPrev Ω m‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 1)
  intro x
  simpa using hmz_norm_toPrev_le (Ω := Ω) (m := m) x

/-- `hmzToPrev` 在稠密子空间 `H^{m+1}_0` 上就是「降阶」。 -/
theorem hmzToPrev_mkC {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    (p : HmSubmodule Ω (m + 1)) :
    hmzToPrev Ω m (hmzMkC Ω (m + 1) p)
      = hmzMkC Ω m ⟨p.1, MemWkp0On.mono (Nat.le_succ m) p.2⟩ := by
  apply Subtype.ext
  refine PiLp.ext (fun α => ?_)
  show hmzRestrictLin Ω m (hmzImgFun Ω (m + 1) p.1 p.2) α
    = hmzImgFun Ω m p.1 (MemWkp0On.mono (Nat.le_succ m) p.2) α
  rw [hmzRestrictLin_apply, hmzImgFun_apply, hmzImgFun_apply]
  rfl

/-! ### 三层链 `H^2_0 → H^1_0 → H^0_0` -/

/-- 第一层：`H^2_0(Ω) → H^1_0(Ω)`。 -/
noncomputable def hmzChain21 (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    HmZeroHilb Ω 2 →L[ℝ] HmZeroHilb Ω 1 :=
  hmzToPrev Ω 1

/-- 第二层：`H^1_0(Ω) → H^0_0(Ω)`。 -/
noncomputable def hmzChain10 (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    HmZeroHilb Ω 1 →L[ℝ] HmZeroHilb Ω 0 :=
  hmzToPrev Ω 0

/-- 复合：`H^2_0(Ω) → H^0_0(Ω)`。 -/
noncomputable def hmzChain20 (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    HmZeroHilb Ω 2 →L[ℝ] HmZeroHilb Ω 0 :=
  (hmzChain10 Ω).comp (hmzChain21 Ω)

/-- 三层链的压缩性：`‖H^2_0 → H^0_0‖ ≤ 1`。 -/
theorem hmz_norm_chain20_le (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    ‖hmzChain20 Ω‖ ≤ 1 := by
  have h1 : ‖hmzChain10 Ω‖ ≤ 1 := hmz_norm_toPrev_le_one Ω 0
  have h2 : ‖hmzChain21 Ω‖ ≤ 1 := hmz_norm_toPrev_le_one Ω 1
  calc ‖hmzChain20 Ω‖ ≤ ‖hmzChain10 Ω‖ * ‖hmzChain21 Ω‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg (hmzChain21 Ω)) (by norm_num)
    _ = 1 := by norm_num

/-- 三层链逐点压缩。 -/
theorem hmz_norm_chain20_apply_le (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : HmZeroHilb Ω 2) : ‖hmzChain20 Ω x‖ ≤ ‖x‖ := by
  calc ‖hmzChain20 Ω x‖ ≤ ‖hmzChain20 Ω‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hmz_norm_chain20_le Ω) (norm_nonneg x)
    _ = ‖x‖ := one_mul _

/-! ### 实例核验

下列 `example` 证明 `HmZeroHilb Ω m` 确实带齐 Lions–Magenes 所需的实例
（内积空间 + 完备 + 范数空间）。 -/

noncomputable example (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) : NormedAddCommGroup (HmZeroHilb Ω m) :=
  inferInstance

noncomputable example (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) : InnerProductSpace ℝ (HmZeroHilb Ω m) :=
  inferInstance

noncomputable example (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) : CompleteSpace (HmZeroHilb Ω m) :=
  inferInstance

noncomputable example (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) : NormedSpace ℝ (HmZeroHilb Ω m) :=
  inferInstance

/-! ## 八、`H^m_0(Ω) ↪ L²(Ω)`：Gelfand 三元组的第二条腿

`H^m_0 ⊂ L² ⊂ (H^m_0)*` 中的第一个嵌入就是取 `α = []` 的坐标（零阶弱导数即函数本身，
`D^{[]}u = u`）。它连续（算子范数 `≤ 1`），因为 ℓ² 范数控制每个坐标。

**单射性**（已在 `HmSpaceClosed.lean` 证明）：`hmzClosedToL2_injective`、
`hmzClosedToL2_eq_zero_iff`，即「`⟦u⟧ = 0` 迫使全部 `⟦D^α u⟧ = 0`」。
证明依赖 `hmzSub` 的闭性（`hmzSub_eq_closedSub`）与主引理
`hmz_exists_memWkp0On_img_eq` 给出的「`Ωᶜ` 上 `a.e.` 零」信息。 -/

/-- 零阶多指标 `[]`（零阶弱导数就是函数本身）。 -/
def hmzNilIdx (m : ℕ) : ↥(listsUpTo (n := n) m) :=
  ⟨[], mem_listsUpTo.mpr (Nat.zero_le m)⟩

/-- **`H^m_0(Ω) → L²(Ω)` 的连续线性嵌入**：`x ↦ x` 在 `α = []` 处的坐标（即 `⟦u⟧`）。
算子范数 `≤ 1`。 -/
noncomputable def hmzClosedToL2 (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    HmZeroHilb Ω m →L[ℝ] L2 Ω :=
  LinearMap.mkContinuous
    { toFun := fun x => (x.1 : ↥(listsUpTo (n := n) m) → L2 Ω) (hmzNilIdx m)
      map_add' := by
        intro x y
        show ((x + y : HmZeroHilb Ω m).1 : ↥(listsUpTo (n := n) m) → L2 Ω) (hmzNilIdx m)
          = ((x.1 : ↥(listsUpTo (n := n) m) → L2 Ω) (hmzNilIdx m)
            + (y.1 : ↥(listsUpTo (n := n) m) → L2 Ω) (hmzNilIdx m))
        rw [Submodule.coe_add, PiLp.add_apply]
      map_smul' := by
        intro c x
        show ((c • x : HmZeroHilb Ω m).1 : ↥(listsUpTo (n := n) m) → L2 Ω) (hmzNilIdx m)
          = c • ((x.1 : ↥(listsUpTo (n := n) m) → L2 Ω) (hmzNilIdx m))
        rw [Submodule.coe_smul, PiLp.smul_apply] }
    1
    (fun x => by
      have h : ‖((x.1 : ↥(listsUpTo (n := n) m) → L2 Ω) (hmzNilIdx m))‖ ≤ ‖x.1‖ :=
        PiLp.norm_apply_le x.1 (hmzNilIdx m)
      simpa using h)

/-- `hmzClosedToL2` 在 `hmzMkC p` 上取值为 `⟦p.1⟧`（零阶弱导数的 `L²` 类）。 -/
theorem hmzClosedToL2_mkC {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    (p : HmSubmodule Ω m) :
    hmzClosedToL2 Ω m (hmzMkC Ω m p) = hmzDerivLp Ω p.2 (hmzNilIdx m) := by
  show (hmzImgFun Ω m p.1 p.2) (hmzNilIdx m) = _
  rw [hmzImgFun_apply]

end otherSpaces

end LeanProject.PDE
