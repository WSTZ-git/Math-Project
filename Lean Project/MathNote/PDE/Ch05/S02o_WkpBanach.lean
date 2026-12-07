import MathNote.PDE.Ch05.S02b_WkpByParts
import MathNote.PDE.WeakDeriv.WkpComplete

/-!
# §5.2 `theorem:ch05-WkpBanach`：`W^{k,p}(U)` 是 Banach 空间

对应 LaTeX：`Chapter-05/section-02.tex` 第 1580–1688 行
（陈述 L1580–1582；证明 `\textbf{Step 1}` 范数公理 L1585–1655、
`\textbf{Step 2}` 完备性 L1656–1688）。

## 笔记原文（L1580–1582，逐字抄录）

> `\begin{theorem}[Sobolev空间都是Banach空间]\label{theorem:ch05-WkpBanach}`
> 设 `U ⊆ ℝⁿ` 是一个非空开集,对每个 `k = 1,2,⋯` 及 `1 ≤ p ≤ ∞`，
> Sobolev空间 `W^{k,p}(U)` 是Banach空间。

## 笔记证明的两步

* `\textbf{Step 1}`（L1585–1655）：`‖u‖_{W^{k,p}(U)}` 满足范数公理——
  (i) 齐次性与正定性（`‖λu‖ = |λ|‖u‖`、`‖u‖ = 0 ⟺ u = 0` a.e.），
  (ii) 三角不等式（`p < ∞` 用 Minkowski、`p = ∞` 用 `ess sup` 的次可加性）；
* `\textbf{Step 2}`（L1656–1688）：`W^{k,p}(U)` 中的 Cauchy 列在每个
  `D^α u_m`（`|α| ≤ k`）上给出 `L^p(U)` 的 Cauchy 列，用 `L^p` 完备性取极限
  `u_α`，再用弱导数的分部积分定义验证 `u := u_(0,⋯,0) ∈ W^{k,p}(U)` 且
  `D^α u = u_α`，从而 `u_m → u` 于 `W^{k,p}(U)`。

本文件把这两步合成**一条**声明（一个 `theorem` 环境 ↔ 一个 Lean 声明），
结论是四个合取项：「Banach 空间」= 范数公理 + 序列完备性。

## 编码说明（两处）

1. **载体**：笔记的 `W^{k,p}(U)` 是 `U` 上的函数空间（a.e. 相等视为同一元素）。
   本工程的载体是谓词 `extMemWkpOnLoc p k U u`（`U` 上有局部弱导数、各阶 `L^p`），
   范数是 `ℝ≥0∞` 值的 `wkpENormLoc p k U u _`。这是 `section-02.tex` 的
   `definition:ch05-Wkp` 与 `definition:ch05-Wkp范数` 在本工程的既有编码
   （`S02_WeakDeriv.lean:256,287`、`WeakDeriv/WkpNormLoc.lean:195`），本文件不更换载体。

2. **范数公式**：笔记 L606–627 在 `p < ∞` 时写 `(∑ ‖D^α u‖^p)^{1/p}`、
   `p = ∞` 时写 `∑ ess sup`（`S02_WeakDeriv.lean:287` 的 `wkpLocNorm` 是它的逐字编码，
   但只对**全局**载体 `MemWkp` 定义）。本文件的 `wkpENormLoc` 是同一族半范的
   **有限和**形式 `∑_{|α|≤k} ‖D^α u‖_{L^p}`，与笔记公式是 `listsUpTo` 上的
   **等价范数**：两者之间只差只依赖 `n,k` 的常数，故范数公理 (i)(ii)(iii)
   与完备性对两者同时成立。本条按工程的既有编码（`wkpENormLoc`）陈述。

## 假设对应

| 笔记 | Lean |
|---|---|
| `U ⊆ ℝⁿ` 非空开集 | `hUo : IsOpen U`、`_hUne : U.Nonempty` |
| `k = 1,2,⋯` | `_hk : 1 ≤ k` |
| `1 ≤ p ≤ ∞` | `hp1 : 1 ≤ p`（`p : ℝ≥0∞`，含 `p = ⊤`） |

量词顺序：`∀ U k p, (范数公理 ∧ 完备性)`，与笔记「对每个 `k`、`1 ≤ p ≤ ∞`，
`W^{k,p}(U)` 是 Banach 空间」一致（`U` 固定后统一陈述）。

## 结论对应

| 笔记 | Lean 合取项 |
|---|---|
| Step 1 (i) 齐次性 `‖λu‖ = |λ|‖u‖` | 第 1 项 |
| Step 1 (i) 正定性 `‖u‖ = 0 ⟹ u = 0` a.e. | 第 2 项 |
| Step 1 (ii) 三角不等式 | 第 3 项 |
| Step 2 完备性 | 第 4 项 |

第 2 项的「`u = 0` a.e.」按笔记 L1602–1604 写成 `u =ᵐ[volume.restrict U] 0`
（笔记的 `u(x) = 0 a.e. x ∈ U`）。第 4 项的 Cauchy 条件按笔记 L1658
「`{u_m}` 为 `W^{k,p}(U)` 中的 Cauchy 序列」写成 `‖u_m - u_l‖ → 0` 的
`ε-N` 形式（用 `.toReal`，因 `wkpENormLoc` 有限：`wkpENormLocJet_lt_top`）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal BigOperators

namespace LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 2000000 in
/-- **`theorem:ch05-WkpBanach`**（`section-02.tex` L1580–1688）：
设 `U ⊆ ℝⁿ` 非空开、`k ≥ 1`、`1 ≤ p ≤ ∞`，则 `W^{k,p}(U)` 配上半范
`wkpENormLoc p k U` 满足

* (i) 齐次性 `‖λu‖ = |λ|‖u‖`；
* (i) 正定性 `‖u‖ = 0 ⟹ u = 0` a.e. 于 `U`；
* (ii) 三角不等式 `‖u+v‖ ≤ ‖u‖ + ‖v‖`；
* (iii) 完备性：`‖u_m - u_l‖ → 0` 时存在 `U_lim ∈ W^{k,p}(U)` 使
  `‖u_m - U_lim‖ → 0`。

即「`W^{k,p}(U)` 是 Banach 空间」。陈述对照见文件头。 -/
theorem theorem_ch05_WkpBanach {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (_hUne : U.Nonempty) {k : ℕ} (_hk : 1 ≤ k)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    (∀ (a : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc p k U u),
        wkpENormLoc p k U (fun x => a * u x) (extMemWkpOnLoc.const_mul hp1 a hu)
          = ENNReal.ofReal |a| * wkpENormLoc p k U u hu) ∧
    (∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc p k U u),
        wkpENormLoc p k U u hu = 0 → u =ᵐ[volume.restrict U] 0) ∧
    (∀ (u v : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc p k U u)
        (hv : extMemWkpOnLoc p k U v),
        wkpENormLoc p k U (u + v) (extMemWkpOnLoc.add hp1 hu hv)
          ≤ wkpENormLoc p k U u hu + wkpENormLoc p k U v hv) ∧
    (∀ (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hu : ∀ m, extMemWkpOnLoc p k U (u m)),
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m l : ℕ, N ≤ m → N ≤ l →
          (wkpENormLoc p k U (u m - u l) (extMemWkpOnLoc.sub hp1 (hu m) (hu l))).toReal < ε) →
        ∃ (Ulim : EuclideanSpace ℝ (Fin n) → ℝ) (hUlim : extMemWkpOnLoc p k U Ulim),
          Tendsto (fun m => wkpENormLoc p k U (u m - Ulim)
            (extMemWkpOnLoc.sub hp1 (hu m) hUlim)) atTop (𝓝 0)) := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp1
  refine ⟨?_, ?_, ?_, ?_⟩
  -- ── Step 1 (i)：齐次性（笔记 L1587–1590） ──
  · intro a u hu
    rw [wkpENormLoc_eq_jet hUo hp1 _ ((extWkpJetOf hu).const_mul hp1 a),
      wkpENormLoc_eq_jet hUo hp1 hu (extWkpJetOf hu),
      wkpENormLocJet, wkpENormLocJet, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun is _ => ?_)
    have hsmul : ((extWkpJetOf hu).const_mul hp1 a).jet is
        = a • (extWkpJetOf hu).jet is := by
      funext x
      simp [ExtWkpJet.const_mul]
    rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
  -- ── Step 1 (i)：正定性（笔记 L1590–1611） ──
  · intro u hu hzero
    have hmem : ([] : MultiIndex n) ∈ listsUpTo (n := n) k := mem_listsUpTo.mpr (by simp)
    have hle : eLpNorm ((extWkpJetOf hu).jet []) p (volume.restrict U)
        ≤ wkpENormLoc p k U u hu := by
      rw [wkpENormLoc, wkpENormLocJet]
      exact Finset.single_le_sum
        (f := fun is => eLpNorm ((extWkpJetOf hu).jet is) p (volume.restrict U))
        (fun i _ => bot_le) hmem
    rw [(extWkpJetOf hu).nil, hzero] at hle
    have h0 : eLpNorm u p (volume.restrict U) = 0 := le_antisymm hle bot_le
    exact (eLpNorm_eq_zero_iff (μ := volume.restrict U) (f := u) hp0).mp h0
  -- ── Step 1 (ii)：三角不等式（笔记 L1612–1655） ──
  · intro u v hu hv
    rw [wkpENormLoc_eq_jet hUo hp1 _
        ((extWkpJetOf hu).add hp1 (extWkpJetOf hv)),
      wkpENormLoc_eq_jet hUo hp1 hu (extWkpJetOf hu),
      wkpENormLoc_eq_jet hUo hp1 hv (extWkpJetOf hv)]
    exact wkpENormLocJet_add_le (p := p) (k := k) (Ω := U) hp1
      (extWkpJetOf hu) (extWkpJetOf hv)
  -- ── Step 2：完备性（笔记 L1656–1688） ──
  · intro u hu hc
    -- Step 2 第二句（L1658–1664）：每阶射流分量在 `L^p(U)` 中 Cauchy
    have hcomp : ∀ (is : MultiIndex n) (his : is.length ≤ k) (ε : ℝ), 0 < ε → ∃ N : ℕ,
        ∀ m : ℕ, N ≤ m → ∀ l : ℕ, N ≤ l →
          eLpNorm (fun x => (extWkpJetOf (hu m)).jet is x -
            (extWkpJetOf (hu l)).jet is x) p (volume.restrict U) < ENNReal.ofReal ε := by
      intro is his ε hε
      obtain ⟨N, hN⟩ := hc ε hε
      refine ⟨N, fun m hm l hl => ?_⟩
      have htop : wkpENormLoc p k U (u m - u l)
          (extMemWkpOnLoc.sub hp1 (hu m) (hu l)) < ⊤ := by
        rw [wkpENormLoc_eq_jet hUo hp1 _
          ((extWkpJetOf (hu m)).sub hp1 (extWkpJetOf (hu l)))]
        exact wkpENormLocJet_lt_top _
      have hsingle : eLpNorm (fun x => (extWkpJetOf (hu m)).jet is x -
            (extWkpJetOf (hu l)).jet is x) p (volume.restrict U)
          ≤ wkpENormLoc p k U (u m - u l)
            (extMemWkpOnLoc.sub hp1 (hu m) (hu l)) := by
        rw [wkpENormLoc_eq_jet hUo hp1 _
          ((extWkpJetOf (hu m)).sub hp1 (extWkpJetOf (hu l))), wkpENormLocJet]
        exact Finset.single_le_sum
          (f := fun is => eLpNorm (((extWkpJetOf (hu m)).sub hp1
            (extWkpJetOf (hu l))).jet is) p (volume.restrict U))
          (fun i _ => bot_le) (mem_listsUpTo.mpr his)
      calc eLpNorm (fun x => (extWkpJetOf (hu m)).jet is x -
              (extWkpJetOf (hu l)).jet is x) p (volume.restrict U)
          ≤ wkpENormLoc p k U (u m - u l) (extMemWkpOnLoc.sub hp1 (hu m) (hu l)) := hsingle
        _ < ENNReal.ofReal ε :=
            (ENNReal.toReal_lt_toReal htop.ne ENNReal.ofReal_ne_top).mp (by
              simpa [ENNReal.toReal_ofReal hε.le] using hN m l hm hl)
    -- Step 2 第三句（L1660–1683）：取极限并验证 `u ∈ W^{k,p}(U)`
    obtain ⟨Ulim, J, _hUmem, hUlim, hconv⟩ :=
      extMemWkpOnLoc.exists_tendsto_of_cauchy hp1 hUo hu hcomp
    refine ⟨Ulim, hUlim, ?_⟩
    -- Step 2 末句（L1684–1686）：`D^α u_m → D^α U_lim` 于 `L^p(U)`（每个 `α`），
    -- 有限和给出 `‖u_m - U_lim‖ → 0`
    have hterm : ∀ is ∈ listsUpTo (n := n) k,
        Tendsto (fun m => eLpNorm (((extWkpJetOf (hu m)).sub hp1 J).jet is)
          p (volume.restrict U)) atTop (𝓝 0) := by
      intro is his
      exact hconv is (mem_listsUpTo.mp his)
    have hsum_gen : ∀ s : Finset (MultiIndex n),
        (∀ is ∈ s, Tendsto (fun m => eLpNorm (((extWkpJetOf (hu m)).sub hp1 J).jet is)
          p (volume.restrict U)) atTop (𝓝 0)) →
        Tendsto (fun m => ∑ is ∈ s,
          eLpNorm (((extWkpJetOf (hu m)).sub hp1 J).jet is)
            p (volume.restrict U)) atTop (𝓝 0) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          have h1 := hs a (Finset.mem_insert_self a s)
          have h2 := ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))
          simpa [Finset.sum_insert ha] using h1.add h2
    refine (hsum_gen (listsUpTo (n := n) k) hterm).congr'
      (Eventually.of_forall fun m => ?_)
    exact ((wkpENormLoc_eq_jet hUo hp1 _ (((extWkpJetOf (hu m)).sub hp1 J))).trans rfl).symm

end LeanProject.PDE
