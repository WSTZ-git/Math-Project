import MathNote.PDE.TimeCalculus.BetterSpaceMapPairing
import MathNote.PDE.TimeCalculus.HmDerivLpTime

/-!
# `betterSpaceMap` 的零迹加强：`MemL2HmZeroTime` 与 `D^αu ∈ H^1_0`

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`，Evans §5.9 定理 4）。

`betterSpaceMap` 的现行陈述用 `MemL2HmTime`（只给 `u(t) ∈ H^{m+2}(Ω)`，**非零迹**）。
本文件给出**零迹版** `MemL2HmZeroTime`（`u(t) ∈ H^{m+2}_0(Ω)`）及把 `L²(0,T;H^{m+2}_0)`
降到单多指标的桥。理由见 `OtherSpaces.lean` 中 `betterSpaceMap` docstring 的
`TODO(statement weakened)` 块：

* 本库唯一的三元组定理 `moreCalculus` 是零迹版（`MemL2H1ZeroTime` 与
  `HasWeakDerivTimeHneg1` 都只检验 `MemWkp0On`）；非零迹需另造一个 `moreCalculus`；
* `C_c^∞(Ω)` 只稠密于 `H^1_0(Ω)`（非零迹时为假），检验类延拓本身也要零迹。

## 本文件内容

1. `MemL2HmZeroTime`：`L²(0,T;H^m_0(Ω))`（零迹版 `MemL2HmTime`）；
2. `MemL2HmZeroTime.toMemL2HmTime`：零迹版 ⟹ 非零迹版（遗忘零迹性）；
3. `iterDeriv_append`：`D^{is ++ α}u = D^{is}(D^αu)`（次序约定：首元最外层）；
4. `exists_hasWeakDerivMulti_append`：`D^{is ++ α}u` 存在 ⟹ `D^αu` 的 `is` 阶弱导数存在
   （代表至多差一个零测集）；
5. `memWkp0On_iterDeriv`：**零迹性在弱导数下保持**——`u ∈ H^k_0`、`D^αu = g`、
   `|α| ≤ k` ⟹ `g ∈ H^{k-|α|}_0`。证明用 `MemWkp0On` 自带的试验函数逼近列 `uₘ`：
   `D^αuₘ` 仍是试验函数，其 `D^{is}` 恰是 `D^{is ++ α}uₘ`；
6. `memWkp0On_one_hmzDerivRep` / `ae_memWkp0On_one_hmzDerivRep`：单多指标推论——
   `MemL2HmZeroTime (m+2) u` 时，对 a.e. `t` 与每个 `|α| ≤ m+1`，
   `D^αu(t) ∈ H^1_0(Ω)`；
7. `memLpTime_hmzDerivRep_of_memL2HmZeroTime`：单 α 的 `L²(0,T;L²(Ω))` 坐标
   （`t ↦ [D^αu(t)]`），由 `HmDerivLpTime.memLpTime_hmzDerivRep` 的 `m+2` 实例化得到。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-! ## 一、零迹版 `L²(0,T;H^m_0)` -/

/-- **`L²(0,T;H^m_0(Ω))`**：对 a.e. `t` 有 `u(t) ∈ H^m_0(Ω)`（`MemWkp0On`），
`t ↦ ‖u(t)‖_{H^m}` 属于 `L²(0,T)`，且 `t ↦ [u(t)]`（`L²(Ω)` 的类）强可测。

这是 `MemL2HmTime` 的**零迹加强**：把第一个合取项从 `MemHkOn m Ω (u t)` 换成
`MemWkp0On 2 m Ω (u t)`。第三项与 `MemL2HmTime` 逐字相同（`hmENorm` 对
`MemWkp0On` 的元素同样有定义，见 `hmENorm` 的 `sSup` 定义与 `hmz_hmENorm_eq`）；
另加第四项 `AEStronglyMeasurable (Function.uncurry u)`（联合强可测性），与
`MemL2H1ZeroTime` 的第 4 个合取项对齐——检验类延拓（`C_c^∞ ⟹ MemWkp0On`）的
控制收敛需要它。

**TODO(statement fixed)（2026-12-01）**：零迹版的加强谓词见
`TimeCalculus/BetterSpaceMapMeasurable.lean` 的 `MemL2HmZeroTimeMeas`
（= 本谓词 + 各阶弱导数代表的类强可测性与联合强可测性）；
第 1–4 步的端到端合成 `hasWeakDerivTime_iterDeriv_tail_of_meas` 以它为前提，
装配层见 `TimeCalculus/BetterSpaceMapHneg1.lean`。 -/
def MemL2HmZeroTime (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemWkp0On 2 m Ω (u t)) ∧
    MemLp (fun t => (hmENorm Ω m (u t)).toReal) 2 (volume.restrict (Set.Ioo 0 T)) ∧
    AEStronglyMeasurable (fun t => h1ZeroLp Ω (u t))
      (volume.restrict (Set.Ioo 0 T)) ∧
    AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω))

/-- **零迹版 ⟹ 非零迹版**（遗忘零迹性）。 -/
theorem MemL2HmZeroTime.toMemL2HmTime {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (h : MemL2HmZeroTime Ω T m u) :
    MemL2HmTime Ω T m u :=
  ⟨h.1.mono fun _ ht => ht.toMemWkpOn, h.2.1, h.2.2.1⟩

/-! ## 二、`D^{is ++ α}` 与 `D^α` 的拆分 -/

/-- **迭代导数的拼接**：`D^{is ++ α}u = D^{is}(D^αu)`。

次序约定见文件头：`iterDeriv u (i :: is) = ∂ᵢ(D^{is}u)`（首元最外层），
故 `iterDeriv u (is ++ α)` 是把 `α` 的各阶导数作用在 `u` 上、再对结果按 `is` 迭代求导。 -/
theorem iterDeriv_append (u : EuclideanSpace ℝ (Fin n) → ℝ) (is α : MultiIndex n) :
    iterDeriv u (is ++ α) = iterDeriv (iterDeriv u α) is := by
  induction is with
  | nil => simp
  | cons i is ih =>
      rw [List.cons_append, iterDeriv_cons, iterDeriv_cons, ih]

/-- **`D^{is ++ α}` 的拆分（弱导数版，允许换代表）**：

若 `D^αu = g`、`D^{is ++ α}u = h`，则 `D^αu` 的 `is` 阶弱导数存在，且与 `h` 只差一个
零测集（`exists` 形式是因为 `HasWeakDerivMulti` 在 `[]` 阶要求**逐字相等**的表示，
而 `MemWkpOn` 中取的代表不保证与 `g` 逐字相同）。 -/
theorem exists_hasWeakDerivMulti_append {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    {α : MultiIndex n} (hg : HasWeakDerivMulti u α g) :
    ∀ {is : MultiIndex n} {h : EuclideanSpace ℝ (Fin n) → ℝ},
      HasWeakDerivMulti u (is ++ α) h →
      ∃ h', HasWeakDerivMulti g is h' ∧ h' =ᵐ[volume] h
  | [], h, hh => ⟨g, rfl, hg.ae_eq hh⟩
  | i :: is, h, hh => by
      obtain ⟨h₁, hh₁, hh₂⟩ := hh
      obtain ⟨h', hh', heq⟩ := exists_hasWeakDerivMulti_append hg hh₁
      exact ⟨h, ⟨h', hh', hh₂.congr heq.symm (EventuallyEq.refl (ae volume) h)⟩,
        EventuallyEq.refl (ae volume) h⟩

/-! ## 三、零迹性在弱导数下保持 -/

/-- **`D^α u ∈ H^{k-|α|}_0`**：零迹性在弱导数下保持。

设 `u ∈ H^k_0(Ω)`、`D^αu = g`（`|α| ≤ k`），则 `g ∈ H^{k-|α|}_0(Ω)`。

证明：`MemWkp0On` 的定义自带试验函数逼近列 `uₘ`，且按 `MemWkp0On` 的第三分量，
对每个 `|γ| ≤ k`，`D^γuₘ → D^γu`（`eLpNorm → 0`）。取序列 `D^αuₘ`（仍是试验函数）：
其 `is` 阶导数 `D^{is}(D^αuₘ) = D^{is ++ α}uₘ`（`iterDeriv_append`）收敛到
`D^{is ++ α}u`；代表用 `exists_hasWeakDerivMulti_append` 换到 `D^αu` 的 `is` 阶弱导数上
（差一个零测集，`eLpNorm_congr_ae`）。 -/
theorem memWkp0On_iterDeriv {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {α : MultiIndex n}
    (hα : α.length ≤ k) (hu : MemWkp0On p k Ω u) (hg : HasWeakDerivMulti u α g) :
    MemWkp0On p (k - α.length) Ω g := by
  obtain ⟨hwkp, uₘ, huₘ_test, huₘ_conv⟩ := hu
  have hk : ∀ is : MultiIndex n, is.length ≤ k - α.length → (is ++ α).length ≤ k := by
    intro is his
    rw [List.length_append]
    omega
  refine ⟨?_, fun m => iterDeriv (uₘ m) α, ?_, ?_⟩
  · -- `MemWkpOn p (k - |α|) Ω g`
    intro is his
    obtain ⟨h, hh, hl⟩ := hwkp (is ++ α) (hk is his)
    obtain ⟨h', hh', heq⟩ := exists_hasWeakDerivMulti_append hg hh
    refine ⟨h', hh', ?_⟩
    show eLpNorm h' p (volume.restrict Ω) < ⊤
    rw [eLpNorm_congr_ae (ae_restrict_of_ae heq)]
    exact hl
  · -- 试验函数列
    intro m
    exact ⟨contDiff_iterDeriv (huₘ_test m).contDiff α,
      hasCompactSupport_iterDeriv (huₘ_test m).hasCompactSupport α,
      (tsupport_iterDeriv_subset' α).trans (huₘ_test m).tsupport_subset⟩
  · -- 收敛
    intro is his
    obtain ⟨h, hh, ht⟩ := huₘ_conv (is ++ α) (hk is his)
    obtain ⟨h', hh', heq⟩ := exists_hasWeakDerivMulti_append hg hh
    refine ⟨h', hh', ?_⟩
    have hcongr : (fun m => eLpNorm
          (fun x => iterDeriv (uₘ m) (is ++ α) x - h x) p (volume.restrict Ω))
        =ᶠ[atTop] fun m => eLpNorm
          (fun x => iterDeriv (iterDeriv (uₘ m) α) is x - h' x) p (volume.restrict Ω) := by
      refine Eventually.of_forall fun m => ?_
      dsimp only
      rw [iterDeriv_append (uₘ m) is α]
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_of_ae heq] with x hx
      rw [hx]
    exact Tendsto.congr' hcongr ht

/-- **单多指标推论（`H^1_0`）**：`u(t) ∈ H^{m+2}_0`、`|α| ≤ m+1` 时，
`D^αu(t) ∈ H^1_0(Ω)`。

这里 `D^αu(t)` 取 `hmzDerivRep Ω (m+2) u α t`（`HmDerivLpTime.lean` 的全函数代表，
与 `MemWkpOn` 的 `Classical.choose` 代表一致）。 -/
theorem memWkp0On_one_hmzDerivRep {mm : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (α : ↥(listsUpTo (n := n) (mm + 2))) (hα : α.1.length ≤ mm + 1) {t : ℝ}
    (ht : MemWkp0On 2 (mm + 2) Ω (u t)) :
    MemWkp0On 2 1 Ω (hmzDerivRep Ω (mm + 2) u α t) := by
  have hmem : MemHkOn (mm + 2) Ω (u t) := ht.toMemWkpOn
  have hderiv : HasWeakDerivMulti (u t) α.1 (hmzDerivRep Ω (mm + 2) u α t) := by
    rw [hmzDerivRep_of_mem α hmem]
    exact (Classical.choose_spec (hmem.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).1
  have hlen : α.1.length ≤ mm + 2 := mem_listsUpTo.mp α.2
  have hstep := memWkp0On_iterDeriv hlen ht hderiv
  exact MemWkp0On.mono (by omega) hstep

/-- **单多指标推论（a.e. 形式）**：`MemL2HmZeroTime (m+2) u` 时，对 a.e. `t` 与每个
`|α| ≤ m+1`，`D^αu(t) ∈ H^1_0(Ω)`。 -/
theorem ae_memWkp0On_one_hmzDerivRep {mm : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL2HmZeroTime Ω T (mm + 2) u) (α : ↥(listsUpTo (n := n) (mm + 2)))
    (hα : α.1.length ≤ mm + 1) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemWkp0On 2 1 Ω (hmzDerivRep Ω (mm + 2) u α t) :=
  hu.1.mono fun _ ht => memWkp0On_one_hmzDerivRep α hα ht

/-! ## 四、单 α 的 `L²(0,T;L²)` 坐标 -/

/-- **单 α 的零阶坐标属于 `L²(0,T;L²(Ω))`**：
`MemL2HmZeroTime (m+2) u` 下，`t ↦ [D^αu(t)]` 是 `L²(0,T;L²)` 的元素
（`α` 为 `|α| ≤ m+2` 的任一多指标）。

这是 `HmDerivLpTime` 的 `memLpTime_hmzDerivRep` 在 `m := m+2` 处的直接实例化；
`hmeas` 是 `MemL2HmTime` 的既有陈述缺口（各阶弱导数类的强可测性，见
`OtherSpaces.lean` 中 `MemL2HmTime` 的 docstring），零迹加强暂不修补它。 -/
theorem memLpTime_hmzDerivRep_of_memL2HmZeroTime {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2HmZeroTime Ω T (m + 2) u)
    (α : ↥(listsUpTo (n := n) (m + 2)))
    (hmeas : AEStronglyMeasurable (fun t => h1ZeroLp Ω (hmzDerivRep Ω (m + 2) u α t))
      (volume.restrict (Set.Ioo 0 T))) :
    MemLpTime 2 T (fun t => h1ZeroLp Ω (hmzDerivRep Ω (m + 2) u α t)) :=
  memLpTime_hmzDerivRep hu.toMemL2HmTime α hmeas

end otherSpaces

end LeanProject.PDE
