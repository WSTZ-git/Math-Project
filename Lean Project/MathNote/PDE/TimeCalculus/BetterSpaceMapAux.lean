import MathNote.PDE.TimeCalculus.HmSpaceClosed

/-!
# `betterSpaceMap` 的辅助引理：`hmENorm` 的逐项微积分

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`，Evans §5.9 定理 4）。

`betterSpaceMap`（`OtherSpaces.lean`）的结论是：存在 `ut : ℝ → (E → ℝ)`，

* `MemCTimeHm Ω T (m+1) ut`（每个 `t ∈ [0,T]` 处 `ut t ∈ H^{m+1}`，且在 `H^{m+1}`
  半范数下连续）；
* `u =ᵐ[volume.restrict (Ioo 0 T)] ut`；
* `max_{0≤t≤T} ‖ut t‖_{H^{m+1}} ≤ C(‖u‖_{L²(0,T;H^{m+2})} + ‖u'‖_{L²(0,T;H^m)})`。

它的证明要把**逐多指标**的信息（`D^α u`，`|α| ≤ m+1`，各自在 `C([0,T];L²(Ω))`
中的连续代表元）拼成一个逐点函数，并把各阶范数相加。为此需要一项当前还缺的基础设施：

**`hmENorm` 的逐项展开**。`hmENorm Ω m w` 的定义是
`sSup {wkpENorm 2 m Ω w h | h : MemHkOn m Ω w}`，而 `wkpENorm` 内部用
`Classical.choose` 从存在性里取弱导数代表；因此外部若另给一组代表 `g α`
（例如连续代表元在时刻 `t` 的取值），就必须证明两者给出同一个和。
本文用弱导数的 a.e. 唯一性（`HasWeakDerivMulti.ae_eq`）把内外代表对齐，
得到 `hmENorm_toReal_eq_sum_eLpNorm`。这是把「逐 `α` 的 `L²` 范数控制」
升级为「`H^m` 半范数控制」的唯一入口。

另交付：`H^m` 的降阶（`MemHkOn_mono`）、`hmENorm` 的有限性
（`hmENorm_lt_top`）与零值（`hmENorm_zero`），供 `ℝ≥0∞ → ℝ` 的运算使用。

**不在本文范围**：`betterSpaceMap` 的解析主体（逐 `α` 的 Lions–Magenes 三元组
`H^1 ⊂ L² ⊂ H^{-1}`、试验函数延拓、一致代表元选取）与其组装；见
`OtherSpaces.lean:4449` 的 docstring 与 `TimeCalculus/BetterSpaceMapAssembly.lean`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-! ## 一、降阶、有限性与零值 -/

/-- **`H^m(Ω) ⊆ H^k(Ω)`**（`k ≤ m`）。`MemHkOn` 是 `MemWkpOn 2` 的缩写。 -/
theorem MemHkOn_mono {k m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hkm : k ≤ m) (hw : MemHkOn m Ω w) :
    MemHkOn k Ω w :=
  MemWkpOn.mono hkm hw

/-- **成员处的 `hmENorm` 有限**：`w ∈ H^m(Ω)` 时 `hmENorm Ω m w < ⊤`。

由 `hmz_hmENorm_eq` 化成 `wkpENorm`，再逐项用 `eLpNorm_lt_top`。这是把
`hmENorm` 搬到 `ℝ` 上做加法的前提（`ENNReal.toReal_add` 需要两个加项非 `⊤`）。 -/
theorem hmENorm_lt_top {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemHkOn m Ω w) :
    hmENorm Ω m w < ⊤ := by
  rw [hmz_hmENorm_eq hw]
  exact wkpENorm_lt_top hw.toMemWkpOn

/-- **零函数的 `hmENorm` 为零**（任意阶 `m`）。 -/
theorem hmENorm_zero (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    hmENorm Ω m (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by
  rw [hmz_hmENorm_eq (show MemHkOn m Ω (0 : EuclideanSpace ℝ (Fin n) → ℝ) from
    memWkpOn_zero 2 m Ω)]
  exact wkpENorm_zero 2 m Ω

/-! ## 二、`hmENorm` 的逐项展开

`hmENorm Ω m w` 是 `wkpENorm 2 m Ω w` 的上确界，而 `wkpENorm` 是
`∑_{|α|≤m} ‖D^α w‖_{L²}`，其中 `D^α w` 由 `Classical.choose` 从
`MemWkpOn` 的存在性里取出。外部给定的另一组代表 `g α` 与它只在
`volume.restrict Ω` 上相差零测集（弱导数的 a.e. 唯一性），故 `eLpNorm` 相同。 -/

/-- **`hmENorm` 的逐项展开**（外部给定弱导数代表）。

设 `w ∈ H^m(Ω)`，`g α` 是 `w` 的 `α` 阶弱导数的一个代表且 `g α ∈ L²(Ω)`
（`|α| ≤ m`）。则

`(hmENorm Ω m w).toReal = Σ_{|α|≤m} ‖g α‖_{L²(Ω)}`。

这条引理把「`hmENorm` 内部用 `Classical.choose` 取的代表」换成调用者手里的代表，
是组装 `betterSpaceMap` 时把「逐 `α` 的 `C([0,T];L²)` 连续代表元」的范数
相加到 `H^{m+1}` 半范数的关键一步。 -/
theorem hmENorm_toReal_eq_sum_eLpNorm {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemHkOn m Ω w)
    (g : ↥(listsUpTo (n := n) m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hg : ∀ α : ↥(listsUpTo (n := n) m), HasWeakDerivMulti w α.1 (g α))
    (hgLp : ∀ α : ↥(listsUpTo (n := n) m), MemLp (g α) 2 (volume.restrict Ω)) :
    (hmENorm Ω m w).toReal =
      ∑ α : ↥(listsUpTo (n := n) m), (eLpNorm (g α) 2 (volume.restrict Ω)).toReal := by
  classical
  -- 内部代表与外部代表在 `volume.restrict Ω` 上 a.e. 相等，故 `eLpNorm` 相同
  have hterm : ∀ α : ↥(listsUpTo (n := n) m),
      eLpNorm (Classical.choose (hw.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))) 2
          (volume.restrict Ω) = eLpNorm (g α) 2 (volume.restrict Ω) := by
    intro α
    have h1 : HasWeakDerivMulti w α.1
        (Classical.choose (hw.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))) :=
      (Classical.choose_spec (hw.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).1
    exact eLpNorm_congr_ae (ae_restrict_of_ae (HasWeakDerivMulti.ae_eq h1 (hg α)))
  have hne : ∀ α : ↥(listsUpTo (n := n) m),
      eLpNorm (g α) 2 (volume.restrict Ω) ≠ ⊤ :=
    fun α => ne_of_lt (hgLp α)
  rw [hmz_hmENorm_eq hw, wkpENorm]
  have hsum : (∑ is ∈ (listsUpTo (n := n) m).attach,
        eLpNorm (Classical.choose (hw.toMemWkpOn is.1 (mem_listsUpTo.mp is.2))) 2
          (volume.restrict Ω))
      = ∑ is ∈ (listsUpTo (n := n) m).attach,
          eLpNorm (g is) 2 (volume.restrict Ω) :=
    Finset.sum_congr rfl (fun is _ => hterm is)
  rw [hsum, ENNReal.toReal_sum (fun is _ => hne is)]
  rw [Finset.univ_eq_attach]

end otherSpaces

end LeanProject.PDE
