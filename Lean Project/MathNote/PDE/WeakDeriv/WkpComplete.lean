import Mathlib
import MathNote.PDE.WeakDeriv.SobolevInftyLocComplete

/-!
# `W^{k,p}(Ω)` 的完备性（Banach 空间结构）

对应 LaTeX：`Chapter-05/section-02.tex`，`theorem:ch05-WkpBanach`
（「Sobolev 空间都是 Banach 空间」）。

## 陈述选择

`SobolevBasic.lean` 的 `MemWkpOn.completeSpace` 只断言「半范数**像集**的闭性」，
**不是**完备性（见 `Status.lean` 第五节第 1 条审计备注）。本文件补上真正的完备性。

载体用**局部**弱导数 `extMemWkpOnLoc` 而不是全局 `MemWkpOn`，理由是**陈述层面**的：
`MemWkpOn` 用全空间弱导数（检验函数可取支撑在 `Ω` 之外的 `C_c^∞(ℝⁿ)`），
而 `‖·‖_{W^{k,p}(Ω)}` 只控制 `Ω` 上的行为；因此 Cauchy 列在 `Ω` 外可以任意发散，
其逐点极限不满足全空间弱导数恒等式（junk 值问题，与 `Holder.lean` 的
`MemCkGamma.banach` 是同一类现象）。LaTeX 的 `W^{k,p}(U)` 只在 `U` 上定义，
对应的正确编码就是 `extMemWkpOnLoc`（检验函数要求 `tsupport ⊆ Ω`）；
且 `MemWkpOn → extMemWkpOnLoc`（`extMemWkpOnLoc.of_memWkpOn`）。

## 结论

设 `1 ≤ p`、`u m ∈ W^{k,p}(Ω)` 且**每一阶**射流分量 `D^α u m`（`|α| ≤ k`）在
`L^p(Ω)` 中 Cauchy。则存在 `U ∈ W^{k,p}(Ω)` 与它的射流 `J`，使
`D^α u m → J.jet α` 于 `L^p(Ω)`（对每个 `|α| ≤ k`）。

这正是「Cauchy 列在 `W^{k,p}` 范数下收敛」，即 Banach 完备性
（`W^{k,p}` 的半范数 `wkpENormLocJet` 是各阶 `eLpNorm` 的有限和，故分量收敛
等价于半范数收敛）。`p = ⊤` 也包含在内（`exists_memLp_tendsto_eLpNorm_of_cauchy`
对 `1 ≤ p` 成立，含 `p = ⊤`）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal BigOperators

namespace LeanProject.PDE

variable {n : ℕ}

/-- **`W^{k,p}(Ω)` 完备**（`theorem:ch05-WkpBanach`）。

设 `Ω` 开、`1 ≤ p`（含 `p = ∞`），`u m ∈ W^{k,p}(Ω)`，且每一阶射流分量在
`L^p(Ω)` 中 Cauchy：
`∀ |α| ≤ k, ∀ ε > 0, ∃ N, ∀ m, l ≥ N, ‖D^α u m - D^α u l‖_{L^p(Ω)} < ε`。

则存在极限函数 `U`、它的 `W^{k,p}` 射流 `J : ExtWkpJet p k Ω U`，使
`D^α u m → J.jet α` 于 `L^p(Ω)`（`|α| ≤ k`），从而 `u m → U` 于 `W^{k,p}(Ω)`。

注意 `J` 的存在性同时给出了 `U` 的各阶局部弱导数与 `L^p` 可积性：
`extMemWkpOnLoc p k Ω U`。 -/
theorem extMemWkpOnLoc.exists_tendsto_of_cauchy {p : ℝ≥0∞} (hp : 1 ≤ p)
    {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ m, extMemWkpOnLoc p k Ω (u m))
    (hc : ∀ (is : MultiIndex n), is.length ≤ k → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ m : ℕ, N ≤ m → ∀ l : ℕ, N ≤ l →
        eLpNorm (fun x => (extWkpJetOf (hu m)).jet is x -
          (extWkpJetOf (hu l)).jet is x) p (volume.restrict Ω) < ENNReal.ofReal ε) :
    ∃ (U : EuclideanSpace ℝ (Fin n) → ℝ) (J : ExtWkpJet p k Ω U),
      MemLp U p (volume.restrict Ω) ∧
      extMemWkpOnLoc p k Ω U ∧
      ∀ (is : MultiIndex n) (his : is.length ≤ k),
        Tendsto (fun m => eLpNorm (fun x => (extWkpJetOf (hu m)).jet is x - J.jet is x)
          p (volume.restrict Ω)) atTop (𝓝 0) := by
  classical
  -- 零阶分量的 `L^p` 极限即为极限函数 `U`
  obtain ⟨U, hU_mem, hU_conv⟩ := exists_memLp_tendsto_eLpNorm_of_cauchy (μ := volume.restrict Ω)
    hp (fun m => (extWkpJetOf (hu m)).memLp [] (Nat.zero_le k))
    (fun ε hε => hc [] (Nat.zero_le k) ε hε)
  -- `jet [] = u m`，把收敛改写成 `u m → U`
  have hU_conv' : Tendsto (fun m => eLpNorm (u m - U) p (volume.restrict Ω)) atTop (𝓝 0) := by
    refine hU_conv.congr' (Eventually.of_forall fun m => ?_)
    simp only [(extWkpJetOf (hu m)).nil]
  -- 逐阶取极限并拼成射流
  obtain ⟨J, hJ⟩ := exists_extWkpJet_limit hΩ hp hu hU_mem hU_conv' hc
  exact ⟨U, J, hU_mem, J.extMemWkpOnLoc, hJ⟩

/-- **`MemWkpOn` 版本的完备性**：若 `u m ∈ W^{k,p}(Ω)`（全空间弱导数）且射流分量
在 `L^p(Ω)` 中 Cauchy，则极限在**局部** `W^{k,p}(Ω)` 中且各阶导数在 `L^p(Ω)` 中收敛。

（极限一般不在 `MemWkpOn` 中：Cauchy 条件不控制 `Ω` 外的行为，见文件头说明。） -/
theorem MemWkpOn.exists_tendsto_of_cauchy {p : ℝ≥0∞} (hp : 1 ≤ p)
    {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ m, MemWkpOn p k Ω (u m))
    (hc : ∀ (is : MultiIndex n), is.length ≤ k → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ m : ℕ, N ≤ m → ∀ l : ℕ, N ≤ l →
        eLpNorm (fun x => (extWkpJetOf (extMemWkpOnLoc.of_memWkpOn (hu m))).jet is x -
          (extWkpJetOf (extMemWkpOnLoc.of_memWkpOn (hu l))).jet is x) p (volume.restrict Ω)
          < ENNReal.ofReal ε) :
    ∃ (U : EuclideanSpace ℝ (Fin n) → ℝ) (J : ExtWkpJet p k Ω U),
      MemLp U p (volume.restrict Ω) ∧
      extMemWkpOnLoc p k Ω U ∧
      ∀ (is : MultiIndex n) (his : is.length ≤ k),
        Tendsto (fun m => eLpNorm (fun x =>
          (extWkpJetOf (extMemWkpOnLoc.of_memWkpOn (hu m))).jet is x - J.jet is x)
          p (volume.restrict Ω)) atTop (𝓝 0) :=
  extMemWkpOnLoc.exists_tendsto_of_cauchy hp hΩ
    (fun m => extMemWkpOnLoc.of_memWkpOn (hu m)) hc

end LeanProject.PDE
