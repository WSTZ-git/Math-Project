import MathNote.PDE.Ch05.S03d_BoundaryDensity

/-!
# 第 5 章 §4 一般 `k` 扩张定理：密度定理的序列形式（`S04o`）

## 0. 循环依赖的核实（逐字）

`S03d_BoundaryDensity.memWkpOn_exists_contDiffOn_approx` 的实际假设是

```
[NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
(hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : traceIsC1Boundary U)
{p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
{u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p k U u)
{ε : ℝ} (hε : 0 < ε)
```

其中**没有**「`u` 有全局 `W^{k,p}(ℝⁿ)` 延拓」这一条。故「扩张 ← 密度 ← 延拓」的环
对这个定理不存在。

（库中真正带全局延拓假设的稠密性定理是 `Approximation.CbarDensity.cbApprox_of_isC1Boundary`
的 `hext : ∃ ũ, MemWkpOn p k Set.univ ũ ∧ Set.EqOn ũ u U`；它是另一个定理，且
`k = 1` 时已由 `cbApprox_of_isC1Boundary_one` 用 `ExtensionExists.extension_exists`
无条件化。本文件不用它。）

## 1. 本文件交付

把上述定理的 `ε` 形式转成**序列形式**。定理的证明实际构造的 `v` 是全空间 `C^∞`
且紧支撑的（`ContDiff ℝ ⊤ v`、`HasCompactSupport v`），故序列可取成这种形状：

* `memWkpOn_exists_contDiff_approx_seq_jet`：存在 `v_m`，每个 `v_m` 全空间 `C^∞`、
  紧支撑、属于 `W^{k,p}(U)`，且射流半范数
  `Σ_{|α|≤k} ‖D^α v_m − D^α u‖_{L^p(U)} → 0`；
* `memWkpOn_exists_contDiff_approx_seq`：逐分量 `D^α v_m → D^α u` 于 `L^p(U)`。

这是笔记 `Step 4`（L2734–2762）取极限所需的输入：`v_m ∈ C^∞(U̅)`，故 `E₀v_m` 可用
光滑情形的反射–复合公式逐片定义；`E₀v_m` 的 Cauchy 性由 `E₀` 的线性性与定量估计给出，
极限存在性由 `W^{k,p}` 的完备性给出。本文件只做「密度定理 ⇒ 序列」这一步，
不涉及 `E₀` 的构造。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- **直到边界光滑逼近（序列形式，射流半范数收敛）**。

设 `U` 有界开、`∂U` 为 `C¹`、`u ∈ W^{k,p}(U)`（笔记载体 `extMemWkpOnLoc`）、
`1 ≤ p < ∞`。则存在 `v : ℕ → (ℝⁿ → ℝ)`，使

* 每个 `v_m` 在全空间 `C^∞` 且紧支撑（从而 `v_m ∈ C^∞(U̅)`）；
* 每个 `v_m ∈ W^{k,p}(U)`；
* `Σ_{|α|≤k} ‖D^α v_m − D^α u‖_{L^p(U)} → 0`。

与 `memWkpOn_exists_contDiffOn_approx` 的差别只在形式：那里对每个 `ε > 0` 给一个 `v`，
这里把 `ε = 1/(m+1)` 取遍得到整个逼近序列。 -/
theorem memWkpOn_exists_contDiff_approx_seq_jet [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p k U u) :
    ∃ v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (v m)) ∧
      (∀ m, HasCompactSupport (v m)) ∧
      (∀ m, extMemWkpOnLoc p k U (v m)) ∧
      Tendsto (fun m => ∑ α ∈ listsUpTo (n := n) k,
        eLpNorm (fun x => iterDeriv (v m) α x -
          (extWkpJetOf hu).jet α x) p (volume.restrict U)) atTop (𝓝 0) := by
  classical
  have hpos : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m => by positivity
  have hex : ∀ m : ℕ, ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) v ∧ HasCompactSupport v ∧
      ContDiffOn ℝ (k : ℕ∞) v U ∧ extMemWkpOnLoc p k U v ∧
      (∑ α ∈ listsUpTo (n := n) k,
        eLpNorm (fun x => iterDeriv v α x - (extWkpJetOf hu).jet α x) p
          (volume.restrict U)) < ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
    fun m => memWkpOn_exists_contDiffOn_approx (n := n) hUo hUb hC1 hp1 hp hu (hpos m)
  choose v hv using hex
  have hcd : ∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (v m) := fun m => (hv m).1
  have hc : ∀ m, HasCompactSupport (v m) := fun m => (hv m).2.1
  have hvm : ∀ m, extMemWkpOnLoc p k U (v m) := fun m => (hv m).2.2.2.1
  refine ⟨v, hcd, hc, hvm, ?_⟩
  -- 总和 `< 1/(m+1)`，而 `1/(m+1) → 0`。
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    have hreal : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    change Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) at hcomp
    exact hcomp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) (fun m => le_of_lt ((hv m).2.2.2.2))

/-- **直到边界光滑逼近（序列形式，逐分量收敛）**。

由 `memWkpOn_exists_contDiff_approx_seq_jet` 与「单项 ≤ 总和」得到：
对每个 `|α| ≤ k`，`D^α v_m → D^α u` 于 `L^p(U)`。 -/
theorem memWkpOn_exists_contDiff_approx_seq [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p k U u) :
    ∃ v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (v m)) ∧
      (∀ m, HasCompactSupport (v m)) ∧
      (∀ m, extMemWkpOnLoc p k U (v m)) ∧
      ∀ α : MultiIndex n, α.length ≤ k →
        Tendsto (fun m => eLpNorm (fun x => iterDeriv (v m) α x -
          (extWkpJetOf hu).jet α x) p (volume.restrict U)) atTop (𝓝 0) := by
  classical
  obtain ⟨v, hcd, hc, hvm, hsum⟩ :=
    memWkpOn_exists_contDiff_approx_seq_jet (n := n) hUo hUb hC1 hp1 hp hu
  refine ⟨v, hcd, hc, hvm, ?_⟩
  intro α hα
  have hle : (fun m => eLpNorm (fun x => iterDeriv (v m) α x -
        (extWkpJetOf hu).jet α x) p (volume.restrict U))
      ≤ (fun m => ∑ β ∈ listsUpTo (n := n) k,
        eLpNorm (fun x => iterDeriv (v m) β x -
          (extWkpJetOf hu).jet β x) p (volume.restrict U)) := by
    intro m
    exact Finset.single_le_sum
      (s := listsUpTo (n := n) k)
      (f := fun β => eLpNorm (fun x => iterDeriv (v m) β x -
        (extWkpJetOf hu).jet β x) p (volume.restrict U))
      (fun _ _ => zero_le) (mem_listsUpTo.mpr hα)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) hle

end LeanProject.PDE
