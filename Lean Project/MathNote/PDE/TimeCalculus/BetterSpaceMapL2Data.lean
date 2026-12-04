import MathNote.PDE.TimeCalculus.BetterSpaceMapZeroTrace

/-!
# `MemL2HmZeroTime` 的 `L²` 资料适配器（单 α 链的入口）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`）。

`hasWeakDerivTimeAgainst_of_memWkp0On`（`BetterSpaceMapTestClass.lean`）需要三条 `L²` 资料：
a.e. `MemLp (u t) 2 (volume.restrict Ω)`、`t ↦ ‖u t‖_{L²}` 的 `L²` 可积性、
`Function.uncurry u` 的联合强可测性。本文件从零迹版 `MemL2HmZeroTime` 一次取出这三条，
使 3c 主定理可以直接吃 `MemL2HmZeroTime Ω T (m+2) u` / `(m) v`。

关键点是「单项 ≤ 和」：`eLpNorm (u t) 2 ≤ hmENorm Ω m (u t)`
（`eLpNorm_le_wkpENorm` + `hmz_hmENorm_eq`），不需要 `hmENorm` 的阶数单调性
（`wkpENorm_mono` 不存在，见 README 陷阱 63）。`toReal` 的转换用 a.e. 形式：
`MemL2HmZeroTime` 的第一项 a.e. 给 `MemWkp0On 2 m`，故 a.e. `u t ∈ H^m ⊆ L²`、
`eLpNorm (u t) 2 < ⊤`，`toReal_mono` 不丢信息。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-- **适配器**：`MemL2HmZeroTime Ω T m u` 给出 3c 所需的三条 `L²` 资料。 -/
theorem MemL2HmZeroTime.toL2Data {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (h : MemL2HmZeroTime Ω T m u) :
    (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemLp (u t) 2 (volume.restrict Ω)) ∧
    MemLp (fun t => (eLpNorm (u t) 2 (volume.restrict Ω)).toReal) 2
      (volume.restrict (Set.Ioo 0 T)) ∧
    AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω)) := by
  refine ⟨?_, ?_, h.2.2.2⟩
  · -- 第一条：a.e. `u t ∈ L²`（由 `MemWkp0On 2 m` 降阶到 `0`）
    filter_upwards [h.1] with t ht
    obtain ⟨g, hg, hl⟩ := (MemWkpOn.mono (Nat.zero_le m) ht.toMemWkpOn) [] (by simp)
    have hg' : g = u t := hg
    rwa [hg'] at hl
  · -- 第二条：`t ↦ (eLpNorm (u t) 2).toReal` 属于 `L²`
    -- 先把它与 `‖h1ZeroLp Ω (u t)‖` 认同（a.e.）
    have heq : (fun t => ‖h1ZeroLp Ω (u t)‖)
        =ᵐ[volume.restrict (Set.Ioo 0 T)]
          fun t => (eLpNorm (u t) 2 (volume.restrict Ω)).toReal := by
      filter_upwards [h.1] with t ht
      obtain ⟨g, hg, hl⟩ := (MemWkpOn.mono (Nat.zero_le m) ht.toMemWkpOn) [] (by simp)
      have hg' : g = u t := hg
      rw [hg'] at hl
      rw [norm_h1ZeroLp hl, l2ENorm]
    show eLpNorm (fun t => (eLpNorm (u t) 2 (volume.restrict Ω)).toReal) 2
      (volume.restrict (Set.Ioo 0 T)) < ⊤
    rw [← eLpNorm_congr_ae heq]
    refine lt_of_le_of_lt (eLpNorm_mono_ae_real h.2.2.1.norm ?_) h.2.1
    -- a.e. `‖(eLpNorm (u t) 2).toReal‖ ≤ (hmENorm Ω m (u t)).toReal`
    filter_upwards [h.1] with t ht
    have hmem : MemHkOn m Ω (u t) := ht.toMemWkpOn
    have hmemLp : MemLp (u t) 2 (volume.restrict Ω) := by
      obtain ⟨g, hg, hl⟩ := (MemWkpOn.mono (Nat.zero_le m) ht.toMemWkpOn) [] (by simp)
      have hg' : g = u t := hg
      rwa [hg'] at hl
    have hle : eLpNorm (u t) 2 (volume.restrict Ω) ≤ hmENorm Ω m (u t) := by
      rw [hmz_hmENorm_eq hmem]
      exact eLpNorm_le_wkpENorm hmem
    have h1 : (eLpNorm (u t) 2 (volume.restrict Ω)).toReal ≤ (hmENorm Ω m (u t)).toReal :=
      ENNReal.toReal_mono (ne_of_lt (hmENorm_lt_top hmem)) hle
    calc ‖‖h1ZeroLp Ω (u t)‖‖
        = (eLpNorm (u t) 2 (volume.restrict Ω)).toReal := by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_h1ZeroLp hmemLp]
          rfl
      _ ≤ (hmENorm Ω m (u t)).toReal := h1
/-- **单 α 的 `L²(0,T;H¹_0)` 数据**（3 个分量）：

* a.e. `t`，`D^αu(t) ∈ H^1_0(Ω)`（零迹，逐点 `MemWkp0On 2 1`）；
* 零阶坐标 `t ↦ [D^αu(t)] ∈ L²(0,T;L²)`；
* 一阶坐标 `t ↦ [∂_j D^αu(t)] ∈ L²(0,T;L²)`，对每个 `j : Fin n`。

**次序约定**（README 陷阱 8 的反转）：`iterDeriv u (i :: is) = ∂_i(D^{is}u)`（首元最外层），
故 `D^{j :: α}u = ∂_j(D^α u)`；`∂_j D^αu` 的代表就是
`hmzDerivRep Ω (m+2) u ⟨j :: α.1, hl⟩`（**不是** `⟨α.1 ++ [j], _⟩`）。

三个分量合起来即 `D^αu ∈ L²(0,T;H¹_0)` 的坐标形式；`H¹` 半范数是 `wkpENorm 2 1`
（两项 `[]` 与 `[j]`），其与这些坐标的重排留给下游（`wkpENorm` 的 `Finset.sum` 展开，
不能靠 defeq）。

`hmeas`/`hmeas₁` 是 `MemL2HmZeroTime` 未包含的强可测性缺口（见 `MemL2HmTime` 的 docstring）。 -/
theorem memL2H1ZeroTime_data {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2HmZeroTime Ω T (m + 2) u)
    (α : ↥(listsUpTo (n := n) (m + 2))) (hα : α.1.length ≤ m + 1)
    (hmeas : AEStronglyMeasurable (fun t => h1ZeroLp Ω (hmzDerivRep Ω (m + 2) u α t))
      (volume.restrict (Set.Ioo 0 T)))
    (hmeas₁ : ∀ (j : Fin n) (hl : j :: α.1 ∈ listsUpTo (n := n) (m + 2)),
      AEStronglyMeasurable
        (fun t => h1ZeroLp Ω (hmzDerivRep Ω (m + 2) u ⟨j :: α.1, hl⟩ t))
        (volume.restrict (Set.Ioo 0 T))) :
    (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemWkp0On 2 1 Ω (hmzDerivRep Ω (m + 2) u α t)) ∧
    MemLpTime 2 T (fun t => h1ZeroLp Ω (hmzDerivRep Ω (m + 2) u α t)) ∧
    ∀ (j : Fin n) (hl : j :: α.1 ∈ listsUpTo (n := n) (m + 2)),
      MemLpTime 2 T (fun t => h1ZeroLp Ω (hmzDerivRep Ω (m + 2) u ⟨j :: α.1, hl⟩ t)) := by
  refine ⟨ae_memWkp0On_one_hmzDerivRep hu α hα,
    memLpTime_hmzDerivRep_of_memL2HmZeroTime hu α hmeas, ?_⟩
  intro j hl
  exact memLpTime_hmzDerivRep_of_memL2HmZeroTime hu ⟨j :: α.1, hl⟩ (hmeas₁ j hl)
