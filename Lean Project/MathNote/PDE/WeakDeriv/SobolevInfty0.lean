import Mathlib
import MathNote.PDE.WeakDeriv.SobolevBasic

/-!
# `W^{∞,p}_0(U)` 与 `C_c^∞(U)` 的稠密性（§2）

对应 Evans《偏微分方程》第 5 章 §2，
`\label{proposition:ch05-Winfty0稠密}`：

设 `U ⊆ ℝⁿ` 非空开、`1 ≤ p ≤ ∞`，令

`W^{∞,p}_0(U) := ⋂_{k=0}^∞ W^{k,p}_0(U)`。

则 `C_c^∞(U)` 在 `W^{∞,p}_0(U)` 中稠密（按 `W^{∞,p}` 的 Fréchet 拓扑）；
等价地 `W^{∞,p}_0(U) = overline{C_c^∞(U)}`（闭包在 `W^{∞,p}(U)` 中取）。

## 形式化方案

`W^{∞,p}` 的 Fréchet 拓扑在本库中按「在每个 `W^{k,p}` 半范数下收敛」表述
（与笔记的证明完全一致：笔记的证明正是逐 `k` 讨论收敛性）。因此：

* `MemSobolevInfty0On p Ω u := ∀ k, MemWkp0On p k Ω u`；
* 「`u` 属于 `C_c^∞(U)` 在 `W^{∞,p}` 中的闭包」表述为：存在**同一个**试验函数列
  `uₘ`，使对每个 `k` 与每个 `|α| ≤ k`，`D^α uₘ → D^α u` 于 `L^p(Ω)`。

主要定理 `memSobolevInfty0On_iff_exists_testFunction_tendsto` 断言两者等价。
其中「⟸」由 `MemWkp0On` 的定义直接得到；「⟹」是笔记中的**对角线选列**：
对每个 `m` 取一个试验函数，使其在 `W^{m,p}` 意义下与 `u` 的差 `< 1/(m+1)`，
则对固定的 `k`，当 `m ≥ k` 时同一估计在 `W^{k,p}` 中成立，故收敛。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- **`W^{∞,p}_0(Ω) = ⋂_k W^{k,p}_0(Ω)`**
（`\label{proposition:ch05-Winfty0稠密}` 中的定义）。 -/
def MemSobolevInfty0On (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ k : ℕ, MemWkp0On p k Ω u

/-- 定义展开。 -/
theorem memSobolevInfty0On_iff {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemSobolevInfty0On p Ω u ↔ ∀ k : ℕ, MemWkp0On p k Ω u := Iff.rfl

/-- `W^{∞,p}_0 ⊆ W^{k,p}_0`。 -/
theorem MemSobolevInfty0On.toMemWkp0On {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemSobolevInfty0On p Ω u) (k : ℕ) :
    MemWkp0On p k Ω u := h k

/-- `W^{∞,p}_0 ⊆ W^{∞,p}`。 -/
theorem MemSobolevInfty0On.toMemSobolevInftyOn {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemSobolevInfty0On p Ω u) : MemSobolevInftyOn p Ω u :=
  fun k => (h k).toMemWkpOn

/-- 试验函数属于 `W^{∞,p}_0(Ω)`（取常序列）。 -/
theorem memSobolevInfty0On_of_testFunction {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : TestFunction Ω φ) : MemSobolevInfty0On p Ω φ :=
  fun _ => memWkp0On_of_testFunction h

/-- **对角线选列**（`W^{∞,p}_0` 的稠密性，构造性形式）：

若 `u ∈ W^{∞,p}_0(Ω)`，则存在**同一个**试验函数列 `uₘ`，使对每个 `k` 与每个
`|α| ≤ k`，`D^α uₘ` 在 `L^p(Ω)` 中收敛到 `u` 的弱导数 `D^α u`。

证明：对每个 `m`，由 `u ∈ W^{m,p}_0(Ω)` 的定义取试验函数列；再用有限多个
「最终」命题的交（`eventually_all_finset`，指标集 `listsUpTo m` 有限）取出
**单个**试验函数 `w m`，使对一切 `|α| ≤ m` 同时有
`‖D^α w m - D^α u‖_{L^p} < 1/(m+1)`。对固定的 `k`、`|α| ≤ k`，当 `m ≥ k` 时
`α ∈ listsUpTo m`，故误差 `< 1/(m+1) → 0`。

对应 `\label{proposition:ch05-Winfty0稠密}` 的「`W^{∞,p}_0 ⊆ overline{C_c^∞}`」方向。 -/
theorem MemSobolevInfty0On.exists_testFunction_tendsto {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemSobolevInfty0On p Ω u) :
    ∃ uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, TestFunction Ω (uₘ m)) ∧
      ∀ (k : ℕ) (α : MultiIndex n), α.length ≤ k →
        ∃ g, HasWeakDerivMulti u α g ∧ MemLp g p (volume.restrict Ω) ∧
          Filter.Tendsto
            (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p
              (volume.restrict Ω)) Filter.atTop (nhds 0) := by
  classical
  -- 固定 `u` 的每个多重指标弱导数的一个代表
  choose D hD hDLp using fun (α : MultiIndex n) =>
    (h α.length).toMemWkpOn α le_rfl
  -- 对每个 `m` 取出一个试验函数，使其在所有 `|α| ≤ m` 上误差 `< 1/(m+1)`
  have hex : ∀ m : ℕ, ∃ w : EuclideanSpace ℝ (Fin n) → ℝ,
      TestFunction Ω w ∧ ∀ α ∈ listsUpTo (n := n) m,
        eLpNorm (fun x => iterDeriv w α x - D α x) p (volume.restrict Ω)
          ≤ (1 : ℝ≥0∞) / ((m : ℝ≥0∞) + 1) := by
    intro m
    obtain ⟨-, v, hv, hvconv⟩ := h m
    -- 每个 `|α| ≤ m` 的误差都趋于零（把弱导数代表换成 `D α`）
    have hconvD : ∀ α : MultiIndex n, α.length ≤ m →
        Filter.Tendsto
          (fun i => eLpNorm (fun x => iterDeriv (v i) α x - D α x) p
            (volume.restrict Ω)) Filter.atTop (nhds 0) := by
      intro α hα
      obtain ⟨g, hg, ht⟩ := hvconv α hα
      have hae : g =ᵐ[volume] D α := HasWeakDerivMulti.ae_eq hg (hD α)
      refine ht.congr' (Filter.Eventually.of_forall fun i => ?_)
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hae] with x hx
      rw [hx]
    have hpos : (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / ((m : ℝ≥0∞) + 1) := by
      apply ENNReal.div_pos
      · simp
      · simp
    -- 有限多个 `∀ᶠ` 取交
    have hev : ∀ᶠ i in Filter.atTop, ∀ α ∈ listsUpTo (n := n) m,
        eLpNorm (fun x => iterDeriv (v i) α x - D α x) p (volume.restrict Ω)
          ≤ (1 : ℝ≥0∞) / ((m : ℝ≥0∞) + 1) :=
      (eventually_all_finset (listsUpTo (n := n) m)).mpr (fun α hα =>
        (ENNReal.tendsto_nhds_zero.mp (hconvD α (mem_listsUpTo.mp hα))) _ hpos)
    obtain ⟨i, hi⟩ := hev.exists
    exact ⟨v i, hv i, hi⟩
  choose w hw hwbound using hex
  refine ⟨w, hw, ?_⟩
  -- 固定的 `k`、`α`：当 `m ≥ k` 时误差受 `1/(m+1)` 控制，故收敛到零
  intro k α hα
  refine ⟨D α, hD α, hDLp α, ?_⟩
  have hbound : ∀ m : ℕ, k ≤ m →
      eLpNorm (fun x => iterDeriv (w m) α x - D α x) p (volume.restrict Ω)
        ≤ (1 : ℝ≥0∞) / ((m : ℝ≥0∞) + 1) := by
    intro m hm
    exact hwbound m α (mem_listsUpTo.mpr (le_trans hα hm))
  -- `1/(m+1) → 0`
  have hratio : Filter.Tendsto
      (fun m : ℕ => (1 : ℝ≥0∞) / ((m : ℝ≥0∞) + 1)) Filter.atTop (nhds 0) := by
    have hnat : Filter.Tendsto (fun m : ℕ => ((m : ℝ≥0∞))⁻¹) Filter.atTop (nhds 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero
    have hshift : Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ≥0∞))⁻¹)
        Filter.atTop (nhds 0) :=
      hnat.comp (tendsto_add_atTop_nat 1)
    simpa [one_div, Nat.cast_add, Nat.cast_one] using hshift
  rw [tendsto_order]
  refine ⟨fun b hb => absurd hb (not_lt_of_ge bot_le), ?_⟩
  intro a ha
  have hev1 : ∀ᶠ m : ℕ in Filter.atTop,
      (1 : ℝ≥0∞) / ((m : ℝ≥0∞) + 1) < a :=
    (tendsto_order.mp hratio).2 a ha
  filter_upwards [hev1, eventually_atTop.2 ⟨k, fun m hm => hm⟩] with m hm1 hm2
  exact lt_of_le_of_lt (hbound m hm2) hm1

/-- **`W^{∞,p}_0(U) = overline{C_c^∞(U)}`**（`W^{∞,p}` 拓扑下）。

对应 Evans 第 5 章 §2 `\label{proposition:ch05-Winfty0稠密}`：

`u ∈ W^{∞,p}_0(U)` 当且仅当 `u ∈ W^{∞,p}(U)` 且存在**同一个**试验函数列
`uₘ ∈ C_c^∞(U)` 使对每个 `k`、每个 `|α| ≤ k` 有 `D^α uₘ → D^α u` 于 `L^p(Ω)`
（即按 `W^{∞,p}` 的 Fréchet 拓扑 `uₘ → u`）。

「⟹」是对角线选列（`MemSobolevInfty0On.exists_testFunction_tendsto`），
「⟸」由 `MemWkp0On` 的定义直接得到。 -/
theorem memSobolevInfty0On_iff_exists_testFunction_tendsto {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemSobolevInfty0On p Ω u ↔
      MemSobolevInftyOn p Ω u ∧
        ∃ uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
          (∀ m, TestFunction Ω (uₘ m)) ∧
          ∀ (k : ℕ) (α : MultiIndex n), α.length ≤ k →
            ∃ g, HasWeakDerivMulti u α g ∧ MemLp g p (volume.restrict Ω) ∧
              Filter.Tendsto
                (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p
                  (volume.restrict Ω)) Filter.atTop (nhds 0) := by
  constructor
  · intro h
    exact ⟨h.toMemSobolevInftyOn, h.exists_testFunction_tendsto⟩
  · rintro ⟨hmem, uₘ, htest, hconv⟩ k
    exact ⟨hmem k, uₘ, htest, fun α hα => by
      obtain ⟨g, hg, -, ht⟩ := hconv k α hα
      exact ⟨g, hg, ht⟩⟩

end LeanProject.PDE
