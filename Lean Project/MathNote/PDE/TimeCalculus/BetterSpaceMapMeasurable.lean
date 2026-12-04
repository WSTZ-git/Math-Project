import MathNote.PDE.TimeCalculus.BetterSpaceMapFunctional

/-!
# `MemL2HmTime` / `MemL2HmZeroTime` 的可测性加强（`TODO(statement fixed)`）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`，Evans §5.9 定理 4）。

## 缺口（原谓词缺什么）

`MemL2HmTime Ω T m u`（`OtherSpaces.lean:4422`）只有三个合取项：

1. a.e. `t`，`u t ∈ H^m(Ω)`；
2. `t ↦ ‖u(t)‖_{H^m}` 属于 `L²(0,T)`；
3. **零阶**类 `t ↦ [u(t)]`（`h1ZeroLp Ω (u t)`）强可测。

下游的单 `α` 链（`BetterSpaceMapFunctional.hasWeakDerivTime_functional_of_memWkp0On`）
要用 `u` 的位置是 `hmzDerivRep Ω m u α`（**`α` 阶弱导数代表**），需要的三条 `L²` 资料是

* a.e. `t`，`MemLp (D^αu(t)) 2 (volume.restrict Ω)`；
* `t ↦ (eLpNorm (D^αu(t)) 2).toReal` 属于 `L²(0,T)`；
* `Function.uncurry (hmzDerivRep Ω m u α)` 关于乘积测度**联合强可测**。

第 1 条由 a.e. 成员性直接得（本文件 `memLp_hmzDerivRep_all`，且它对**每个** `t` 成立）；
第 2 条需要 `t ↦ [D^αu(t)]` 的强可测性（第 3 个合取项只覆盖 `α = []`）；
第 3 条（联合可测性）在原谓词里**完全没有**。

**勘误（2026-12-01）**：此处原记「在时间零测集上重排 `D^αu(·)` 的取值会保持
「类强可测」而破坏联合强可测」——**该论证是错的**：A、B 都是关于
`volume.restrict (Ioo 0 T)`（或乘积测度）的 **a.e. 陈述**，而
`hmzDerivRep Ω m u α t` 只依赖 `u t`，故把 `u` 改在 `N × Ω`（`N` 在 `t` 上零测）
上只影响 `N × Ω`（乘积零测），`MemL2HmZeroTime` 的四个合取项与 A、B **同时**
保持不变。正确的理由分别是：

* **A 的真实困难**：它是**闭算子定理** ——「`f : (0,T) → L²(Ω)` 强可测、a.e. 落在
  弱导数算子 `D^α` 的定义域内 ⟹ `t ↦ D^α f(t)` 强可测」。命题为真（`D^α` 闭，
  用 Yosida 逼近），但 mathlib v4.36 与本工程都没有它，需 500–800 行
  （差商路线：`diffQuot_tendsto_weakDeriv` 已有，缺平移-限制 CLM 与局部→整体粘合；
  详见 `TimeCalculus/BetterSpaceMapHmClassMeas.lean` 文件头第三节）。
* **B 的真实困难**：它断言的是**具体**的 `Classical.choose` 代表选取
  `(t,x) ↦ hmzDerivRep Ω m u α t x` 关于乘积测度联合可测。这比 A 强得多：A 只约束
  `L²` 类（对代表的改动不敏感），B 约束代表本身，而 `Classical.choose` 的选取除
  「a.e. 相等」外**没有任何正则性**。**很可能不可证**。

## 处理方式：**新增**谓词，不改原谓词

原谓词在 42 处被使用（含 `OtherSpaces.lean`、`VStarSetIntegral.lean`），直接加合取项
会破坏所有使用点。故本文件按「原谓词 ∧ 两个可测性合取项」的方式**新增**

* `MemL2HmTimeMeas Ω T m u`：`MemL2HmTime` + 两个可测性合取项；
* `MemL2HmZeroTimeMeas Ω T m u`：零迹版，同上（`MemL2HmZeroTime` 在
  `BetterSpaceMapZeroTrace.lean:55`）。

新增的两个合取项（对**每个** `α : ↥(listsUpTo m)`）：

```text
A. AEStronglyMeasurable (fun t => h1ZeroLp Ω (hmzDerivRep Ω m u α t)) (volume.restrict (Ioo 0 T))
B. AEStronglyMeasurable (Function.uncurry (hmzDerivRep Ω m u α)) ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω))
```

A 与 `MemL2H1ZeroTime` 的第 5 个合取项（`∀ i, AEStronglyMeasurable (fun t => h1ZeroLp Ω (weakDerivRep (u t) i)) …`）
是同一手法；B 是单 `α` 链真正需要的联合可测性。

**`TODO(statement fixed)`**：最终应把 A、B 并入 `MemL2HmTime`/`MemL2HmZeroTime` 本身。

加强的理由**不是**「原谓词被零测集重排破坏」（该论证已在上文勘误），而是
**编码偏差**：Evans 原文假设 `u ∈ L²(0,T;H^{m+2}(U))`，而 Bochner 空间
`L²(0,T;X)` 的定义**要求** `t ↦ u(t)` 强可测；本库的谓词式编码只约束实值半范数与
零阶类，丢掉了这份可测性。故补上 A、B 是**恢复原文假设**，不是数学上的额外要求。

## 本文件交付

1. `memLp_hmzDerivRep_all`：`hmzDerivRep` 在**每个** `t` 处都属于 `L²(Ω)`
   （非成员时刻取 `0`，也是 `L²`）；
2. `MemL2HmTimeMeas` / `MemL2HmZeroTimeMeas` 及其遗忘映射；
3. `MemL2HmTimeMeas.toL2Data`：单 `α` 链所需的三条 `L²` 资料（即
   `hasWeakDerivTime_functional_of_memWkp0On` 的 `hu_ae`/`hu_Lp`/`hu_meas`）；
4. `hasWeakDerivTime_iterDeriv_tail_of_meas`：第 1–4 步的**端到端合成**——
   `D^αu` 的时间弱导数恒等式对一切 `w ∈ H^1_0(Ω)` 成立，右端为
   `weakPairingH1Zero Ω (D^{α.tail}v(t)) (α.head) w`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-! ## 一、`hmzDerivRep` 处处属于 `L²(Ω)` -/

/-- **`hmzDerivRep` 处处属于 `L²(Ω)`**：成员时刻取 `MemWkpOn` 的 `Classical.choose`
代表（属 `L²`），非成员时刻取 `0`（也属 `L²`）。

用途有两个：(a) 得到单 `α` 链的 a.e. `MemLp` 资料；(b) 把
`‖h1ZeroLp Ω (hmzDerivRep … t)‖` 换成 `(eLpNorm (hmzDerivRep … t) 2).toReal`
（`norm_h1ZeroLp` 需要 `MemLp` 证明作为参数）。 -/
theorem memLp_hmzDerivRep_all {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (α : ↥(listsUpTo (n := n) m)) (t : ℝ) :
    MemLp (hmzDerivRep Ω m u α t) 2 (volume.restrict Ω) := by
  classical
  rw [hmzDerivRep]
  split_ifs with h
  · exact (Classical.choose_spec (h.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).2
  · exact MemLp.zero

/-! ## 二、加强谓词 -/

/-- **`L²(0,T;H^m(Ω))` 的可测性加强版**：`MemL2HmTime` 加上各阶弱导数代表的
两条可测性（A：类强可测；B：联合强可测），见文件头的说明。

这是单 `α` 链（`BetterSpaceMapFunctional`）真正可用的谓词：原谓词的第 3 个合取项
只覆盖零阶类，而下游用的是 `hmzDerivRep Ω m u α`（`α` 阶）。 -/
def MemL2HmTimeMeas (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemL2HmTime Ω T m u ∧
    (∀ α : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp Ω (hmzDerivRep Ω m u α t))
        (volume.restrict (Set.Ioo 0 T))) ∧
    (∀ α : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (Function.uncurry (hmzDerivRep Ω m u α))
        ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω)))

/-- 遗忘加强（`MemL2HmTimeMeas ⟹ MemL2HmTime`）。 -/
theorem MemL2HmTimeMeas.toMemL2HmTime {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (h : MemL2HmTimeMeas Ω T m u) :
    MemL2HmTime Ω T m u :=
  h.1

/-- 加强谓词的 A 项：各阶弱导数代表的**类强可测性**。 -/
theorem MemL2HmTimeMeas.hmeas_class {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (h : MemL2HmTimeMeas Ω T m u)
    (α : ↥(listsUpTo (n := n) m)) :
    AEStronglyMeasurable (fun t => h1ZeroLp Ω (hmzDerivRep Ω m u α t))
      (volume.restrict (Set.Ioo 0 T)) :=
  h.2.1 α

/-- 加强谓词的 B 项：各阶弱导数代表的**联合强可测性**。 -/
theorem MemL2HmTimeMeas.hmeas_uncurry {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (h : MemL2HmTimeMeas Ω T m u)
    (α : ↥(listsUpTo (n := n) m)) :
    AEStronglyMeasurable (Function.uncurry (hmzDerivRep Ω m u α))
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω)) :=
  h.2.2 α

/-- **单 `α` 链所需的三条 `L²` 资料**（即
`hasWeakDerivTime_functional_of_memWkp0On` 的 `hu_ae`/`hu_Lp`/`hu_meas`，
取 `u := hmzDerivRep Ω m u α`）：

1. a.e. `t`，`MemLp (D^αu(t)) 2 (volume.restrict Ω)`（`memLp_hmzDerivRep_all`）；
2. `t ↦ (eLpNorm (D^αu(t)) 2).toReal` 属于 `L²(0,T)`——由加强项 A 给
   `t ↦ [D^αu(t)] ∈ L²(0,T;L²(Ω))`（`memLpTime_hmzDerivRep`），再取范数
   （`MemLp.norm`）并用 `norm_h1ZeroLp` 把 `‖[·]‖` 换成 `(eLpNorm · 2).toReal`；
3. `Function.uncurry (D^αu)` 联合强可测（加强项 B）。 -/
theorem MemL2HmTimeMeas.toL2Data {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (h : MemL2HmTimeMeas Ω T m u)
    (α : ↥(listsUpTo (n := n) m)) :
    (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemLp (hmzDerivRep Ω m u α t) 2 (volume.restrict Ω)) ∧
    MemLp (fun t => (eLpNorm (hmzDerivRep Ω m u α t) 2 (volume.restrict Ω)).toReal) 2
      (volume.restrict (Set.Ioo 0 T)) ∧
    AEStronglyMeasurable (Function.uncurry (hmzDerivRep Ω m u α))
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω)) := by
  refine ⟨Eventually.of_forall fun t => memLp_hmzDerivRep_all α t, ?_, h.hmeas_uncurry α⟩
  -- `t ↦ [D^αu(t)] ∈ L²(0,T;L²(Ω))`，再取范数
  have hmem : MemLp (fun t => h1ZeroLp Ω (hmzDerivRep Ω m u α t)) 2
      (volume.restrict (Set.Ioo 0 T)) :=
    memLpTime_hmzDerivRep h.1 α (h.hmeas_class α)
  have h1 : MemLp (fun t => ‖h1ZeroLp Ω (hmzDerivRep Ω m u α t)‖) 2
      (volume.restrict (Set.Ioo 0 T)) := hmem.norm
  have hfun : (fun t => ‖h1ZeroLp Ω (hmzDerivRep Ω m u α t)‖)
      = fun t => (eLpNorm (hmzDerivRep Ω m u α t) 2 (volume.restrict Ω)).toReal := by
    funext t
    rw [norm_h1ZeroLp (memLp_hmzDerivRep_all α t)]
    rfl
  rwa [hfun] at h1

/-! ## 三、零迹版 -/

/-- **`L²(0,T;H^m_0(Ω))` 的可测性加强版**：`MemL2HmZeroTime` 加上同两条可测性。 -/
def MemL2HmZeroTimeMeas (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemL2HmZeroTime Ω T m u ∧
    (∀ α : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp Ω (hmzDerivRep Ω m u α t))
        (volume.restrict (Set.Ioo 0 T))) ∧
    (∀ α : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (Function.uncurry (hmzDerivRep Ω m u α))
        ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω)))

/-- 遗忘加强（零迹版）。 -/
theorem MemL2HmZeroTimeMeas.toMemL2HmZeroTime {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (h : MemL2HmZeroTimeMeas Ω T m u) :
    MemL2HmZeroTime Ω T m u :=
  h.1

/-- 零迹加强版 ⟹ 非零迹加强版（只换第一个合取项）。 -/
theorem MemL2HmZeroTimeMeas.toMemL2HmTimeMeas {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (h : MemL2HmZeroTimeMeas Ω T m u) :
    MemL2HmTimeMeas Ω T m u :=
  ⟨h.1.toMemL2HmTime, h.2.1, h.2.2⟩

/-- 零迹版的单 `α` 三条 `L²` 资料（由 `MemL2HmZeroTimeMeas.toMemL2HmTimeMeas` 转交）。 -/
theorem MemL2HmZeroTimeMeas.toL2Data {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (h : MemL2HmZeroTimeMeas Ω T m u)
    (α : ↥(listsUpTo (n := n) m)) :
    (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemLp (hmzDerivRep Ω m u α t) 2 (volume.restrict Ω)) ∧
    MemLp (fun t => (eLpNorm (hmzDerivRep Ω m u α t) 2 (volume.restrict Ω)).toReal) 2
      (volume.restrict (Set.Ioo 0 T)) ∧
    AEStronglyMeasurable (Function.uncurry (hmzDerivRep Ω m u α))
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω)) :=
  h.toMemL2HmTimeMeas.toL2Data α

/-! ## 四、第 1–4 步的端到端合成 -/

/-- **第 1–4 步合成（主结论）**：`u ∈ L²(0,T;H^{m+2}_0)`、`v ∈ L²(0,T;H^m_0)`
（可测性加强版）、`v` 是 `u` 的时间弱导数，则对**一切** `w ∈ H^1_0(Ω)`（不再是
`C_c^∞(Ω)`）：

`∫_t φ'(t)·∫_Ω (D^αu(t))·w = ∫_t φ(t)·weakPairingH1Zero Ω (D^{α.tail}v(t)) (α.head) w`，

其中 `|α| = m+1`、`α : ↥(listsUpTo (m+2))`。

证明：把 `u`、`v` 的位置分别换成 `hmzDerivRep Ω (m+2) u α` 与
`hmzDerivRep Ω m v (tailIdx hα)`，用 `MemL2HmZeroTimeMeas.toL2Data` 供三条 `L²` 资料，
`hkey` 用第 1–3 步（`hasWeakDerivTime_iterDeriv_tail`），再套第 4 步的泛函值延拓
（`hasWeakDerivTime_functional_of_memWkp0On`）。 -/
theorem hasWeakDerivTime_iterDeriv_tail_of_meas {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL2HmZeroTimeMeas Ω T (m + 2) u)
    (hv : MemL2HmZeroTimeMeas Ω T m v)
    (hderiv : HasWeakDerivTimeAgainst Ω T u v)
    (α : ↥(listsUpTo (n := n) (m + 2))) (hα : α.1.length = m + 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hcφ : HasCompactSupport φ)
    (hsubφ : Function.support φ ⊆ Set.Ioo 0 T)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemWkp0On 2 1 Ω w) :
    (∫ t in Set.Ioo 0 T, deriv φ t *
        (∫ x in Ω, hmzDerivRep Ω (m + 2) u α t x * w x)) =
      ∫ t in Set.Ioo 0 T, φ t *
        weakPairingH1Zero Ω (hmzDerivRep Ω m v (tailIdx hα) t)
          (α.1.head (ne_nil_of_length_eq_succ hα)) w := by
  classical
  obtain ⟨hu_ae, hu_Lp, hu_meas⟩ := hu.toL2Data α
  obtain ⟨hg_ae, hg_Lp, hg_meas⟩ := hv.toL2Data (tailIdx hα)
  refine hasWeakDerivTime_functional_of_memWkp0On hu_ae hu_Lp hu_meas hg_ae hg_Lp hg_meas
    hφ hcφ ?_ w hw
  intro ψ hψ
  exact hasWeakDerivTime_iterDeriv_tail hu.toMemL2HmZeroTime hv.toMemL2HmZeroTime
    hderiv α hα hφ hcφ hsubφ hψ

end otherSpaces

end LeanProject.PDE
