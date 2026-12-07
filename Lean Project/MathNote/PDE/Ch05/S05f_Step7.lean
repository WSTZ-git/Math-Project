import MathNote.PDE.Ch05.S05e_GaussGreen
import MathNote.PDE.Tools.LpComplete

/-!
# §5.5 Step 7 的归纳与 (iii)⊇

对应 LaTeX：`contents/Chapter-05/section-05.tex`

本文件补上 `NOTES_ISSUES.md` 第 23 条指出的两条缺失引理，并完成：
* 第 641–666 行：Step 7 的 `m` 归纳（基例 `m = 1` 在 `S05e_GaussGreen.lean`）；
* 第 668–721 行：Step 8 的坐标卡拼接（`ker T_k ⊆ W^{k,p}_0(U)`）。

## 内容清单

1. **弱导数可交换**（第 650 行）：`D^α(D_j v) = D^{α++[j]} v`（弱意义，半空间上）。
2. **`T_m^+` 的算子化**（第 337–349 行 `eq:ch05-证明-半空间迹估计`）：
   `TmPlus`，其分量是任一 admissible 序列边界迹的 `L^p` 极限，
   且有算子界 `‖T_m^+ v‖ ≤ C_m^+ ‖v‖_{W^{m,p}}`。
3. **分量相容**（第 650 行）：`T_{m-1}^+(D_j v)` 的第 `α` 分量
   等于 `T_m^+ v` 的第 `α ++ [j]` 分量。
4. **Step 7**：`T_m^+ v = 0`、`spt v` 紧 ⟹ `v ∈ W^{m,p}_0(ℝⁿ₊)`（与第 5 条一起在 `S05g_ZeroTrace.lean` 完成：零延拓的高阶成员性、代表元修正与 `m` 的归纳）。
5. **(iii)⊇**：一般 `k` 的 `ker T_k ⊆ W^{k,p}_0(U)`（坐标卡拼接尚缺第 363–485 行的局部化）。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal Pointwise

set_option maxHeartbeats 3200000
set_option linter.unusedVariables false

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. `T_m^+` 的算子化（第 337–349 行） -/

/-- `W^{k,p}` 半范数用 `cbJet` 写出的形式（`wkpENorm` 的 `Classical.choose` 与 `cbJet`
是同一个项）。 -/
theorem wkpENorm_eq_sum_cbJet {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    {u : traceRn n → ℝ} (h : MemWkpOn p k U u) :
    wkpENorm p k U u h
      = ∑ is ∈ listsUpTo (n := n) k, eLpNorm (cbJet h is) p (volume.restrict U) := by
  rw [wkpENorm]
  have hcongr : ∀ is ∈ (listsUpTo (n := n) k).attach,
      eLpNorm (Classical.choose (h is.1 (mem_listsUpTo.mp is.2))) p (volume.restrict U)
        = eLpNorm (cbJet h is.1) p (volume.restrict U) := by
    rintro ⟨l, hl⟩ -
    rw [cbJet, dite_eq_left (mem_listsUpTo.mp hl)]
  rw [Finset.sum_congr rfl hcongr]
  exact Finset.sum_attach (s := listsUpTo (n := n) k)
    (f := fun is => eLpNorm (cbJet h is) p (volume.restrict U))

/-- **迹算子分量的存在性**：任一 admissible 序列的 `is` 阶边界迹在 `L^p({xᵢ = 0})` 中
收敛，且极限与序列的选取无关。 -/
theorem exists_tmPlus {p : ℝ≥0∞} (hp1 : 1 ≤ p) {m : ℕ} (hm : 1 ≤ m) {i : Fin n}
    {v : traceRn n → ℝ} (hv : MemXm p m i v) {is : MultiIndex n} (his : is.length ≤ m - 1) :
    ∃ g : traceRn n → ℝ, MemLp g p (traceHyperplaneMeasure i) ∧
      ∀ (φ : ℕ → traceRn n → ℝ), XmAdmissible p m i v φ →
        Tendsto (fun j => eLpNorm (fun x => iterDeriv (φ j) is x - g x) p
          (traceHyperplaneMeasure i)) atTop (nhds 0) := by
  classical
  obtain ⟨ψ, hψ⟩ := hv.2
  have hmem : ∀ j, MemLp (iterDeriv (ψ j) is) p (traceHyperplaneMeasure i) := fun j =>
    memLp_iterDeriv_traceHyperplane hp1 i hm his (hψ.1 j).1 (hψ.1 j).2
  -- 误差项：`s j = Σ_{|γ|≤m} ‖D^γψ_j - D^γ v‖_{L^p(ℝⁿ₊)}`
  set s : ℕ → ℝ≥0∞ := fun j => ∑ γ ∈ listsUpTo (n := n) m,
    eLpNorm (fun x => iterDeriv (ψ j) γ x - cbJet hv.1 γ x) p
      (volume.restrict (traceHalfSpaceAt i)) with hs
  have hs0 : Tendsto s atTop (nhds 0) :=
    tendsto_finset_sum_zero _ (fun γ hγ => hψ.tendsto_cbJet hv.1 (mem_listsUpTo.mp hγ))
  have hT0 : Tendsto (fun j => traceConst p hp1 i * s j) atTop (nhds 0) :=
    tendsto_const_mul_zero (traceConst_lt_top hp1 i) hs0
  -- Cauchy 估计
  have hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ mm : ℕ, N ≤ mm → ∀ nn : ℕ, N ≤ nn →
      eLpNorm (fun x => iterDeriv (ψ mm) is x - iterDeriv (ψ nn) is x) p
        (traceHyperplaneMeasure i) < ENNReal.ofReal ε := by
    intro ε hε
    set δ : ℝ≥0∞ := ENNReal.ofReal (ε / 4) with hδ
    have hδpos : 0 < δ := by
      rw [hδ]; exact ENNReal.ofReal_pos.mpr (by linarith)
    have hδadd : δ + δ = ENNReal.ofReal (ε / 2) := by
      rw [hδ, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      ring_nf
    have hlt : ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε := by
      rw [ENNReal.ofReal_lt_ofReal_iff hε]; linarith
    rw [ENNReal.tendsto_nhds_zero] at hT0
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hT0 δ hδpos)
    refine ⟨N, fun mm hmm nn hnn => ?_⟩
    have hsumle : (∑ γ ∈ listsUpTo (n := n) m,
          eLpNorm (fun x => iterDeriv (ψ mm) γ x - iterDeriv (ψ nn) γ x) p
            (volume.restrict (traceHalfSpaceAt i))) ≤ s mm + s nn := by
      rw [hs, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun γ _ => ?_)
      exact eLpNorm_sub_le_add_sub hp1
    have hmain := eLpNorm_iterDeriv_sub_le_traceConst hp1 i hm his
      (hψ.1 mm).1 (hψ.1 mm).2 (hψ.1 nn).1 (hψ.1 nn).2
    have hb1 : eLpNorm (fun x => iterDeriv (ψ mm) is x - iterDeriv (ψ nn) is x) p
        (traceHyperplaneMeasure i) ≤ traceConst p hp1 i * s mm + traceConst p hp1 i * s nn := by
      have h2 : traceConst p hp1 i * (∑ γ ∈ listsUpTo (n := n) m,
            eLpNorm (fun x => iterDeriv (ψ mm) γ x - iterDeriv (ψ nn) γ x) p
              (volume.restrict (traceHalfSpaceAt i))) ≤ traceConst p hp1 i * (s mm + s nn) := by
        gcongr
      calc eLpNorm (fun x => iterDeriv (ψ mm) is x - iterDeriv (ψ nn) is x) p
            (traceHyperplaneMeasure i)
          ≤ traceConst p hp1 i * (∑ γ ∈ listsUpTo (n := n) m,
              eLpNorm (fun x => iterDeriv (ψ mm) γ x - iterDeriv (ψ nn) γ x) p
                (volume.restrict (traceHalfSpaceAt i))) := hmain
        _ ≤ traceConst p hp1 i * (s mm + s nn) := h2
        _ = traceConst p hp1 i * s mm + traceConst p hp1 i * s nn := by rw [mul_add]
    refine lt_of_le_of_lt hb1 ?_
    calc traceConst p hp1 i * s mm + traceConst p hp1 i * s nn
          ≤ δ + δ := add_le_add (hN mm hmm) (hN nn hnn)
        _ = ENNReal.ofReal (ε / 2) := hδadd
        _ < ENNReal.ofReal ε := hlt
  obtain ⟨g, hgmem, hglim⟩ := exists_memLp_tendsto_eLpNorm_of_cauchy hp1 hmem hcauchy
  refine ⟨g, hgmem, fun φ hφ => ?_⟩
  have hdiff : Tendsto (fun j => eLpNorm
      (fun x => iterDeriv (φ j) is x - iterDeriv (ψ j) is x) p
      (traceHyperplaneMeasure i)) atTop (nhds 0) :=
    tendsto_eLpNorm_iterDeriv_sub hp1 hm hv.1 hφ hψ his
  have hsum0 : Tendsto (fun j =>
      eLpNorm (fun x => iterDeriv (φ j) is x - iterDeriv (ψ j) is x) p
        (traceHyperplaneMeasure i)
      + eLpNorm (fun x => iterDeriv (ψ j) is x - g x) p
        (traceHyperplaneMeasure i)) atTop (nhds 0) := by
    have h := hdiff.add hglim
    rw [show (0 : ℝ≥0∞) + 0 = 0 from add_zero 0] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum0
    (fun j => bot_le) (fun j => ?_)
  calc eLpNorm (fun x => iterDeriv (φ j) is x - g x) p (traceHyperplaneMeasure i)
      = eLpNorm (fun x => (iterDeriv (φ j) is x - iterDeriv (ψ j) is x)
          + (iterDeriv (ψ j) is x - g x)) p (traceHyperplaneMeasure i) :=
        eLpNorm_congr_ae (Eventually.of_forall (fun x => by ring))
    _ ≤ eLpNorm (fun x => iterDeriv (φ j) is x - iterDeriv (ψ j) is x) p
            (traceHyperplaneMeasure i)
          + eLpNorm (fun x => iterDeriv (ψ j) is x - g x) p
            (traceHyperplaneMeasure i) := eLpNorm_add_le hp1

/-- **迹算子 `T_m^+`**（第 337 行）：`X_m` 上第 `is` 个分量。
`|is| > m-1` 时取零（不参与使用）。 -/
noncomputable def TmPlus {p : ℝ≥0∞} {m : ℕ} {i : Fin n} {v : traceRn n → ℝ}
    (hp1 : 1 ≤ p) (hm : 1 ≤ m) (hv : MemXm p m i v) (is : MultiIndex n) :
    traceRn n → ℝ :=
  if his : is.length ≤ m - 1 then Classical.choose (exists_tmPlus hp1 hm hv his) else 0

theorem tmPlus_memLp {p : ℝ≥0∞} {m : ℕ} {i : Fin n} {v : traceRn n → ℝ}
    (hp1 : 1 ≤ p) (hm : 1 ≤ m) (hv : MemXm p m i v) {is : MultiIndex n}
    (his : is.length ≤ m - 1) :
    MemLp (TmPlus hp1 hm hv is) p (traceHyperplaneMeasure i) := by
  rw [TmPlus, dite_eq_left his]
  exact (Classical.choose_spec (exists_tmPlus hp1 hm hv his)).1

/-- `T_m^+` 的定义性质：沿任一 admissible 序列，`D^{is}ψ_j` 在 `L^p(∂)` 中收敛到
`T_m^+v` 的第 `is` 分量。 -/
theorem tendsto_iterDeriv_tmPlus {p : ℝ≥0∞} {m : ℕ} {i : Fin n} {v : traceRn n → ℝ}
    (hp1 : 1 ≤ p) (hm : 1 ≤ m) (hv : MemXm p m i v) {is : MultiIndex n}
    (his : is.length ≤ m - 1) {φ : ℕ → traceRn n → ℝ} (hφ : XmAdmissible p m i v φ) :
    Tendsto (fun j => eLpNorm (fun x => iterDeriv (φ j) is x - TmPlus hp1 hm hv is x) p
      (traceHyperplaneMeasure i)) atTop (nhds 0) := by
  rw [TmPlus, dite_eq_left his]
  exact (Classical.choose_spec (exists_tmPlus hp1 hm hv his)).2 φ hφ

/-- **`T_m^+` 的算子界**（`eq:ch05-证明-半空间迹估计`）：逐分量
`‖(T_m^+v)_{is}‖_{L^p(∂)} ≤ C_m^+ ‖v‖_{W^{m,p}(ℝⁿ₊)}`。 -/
theorem eLpNorm_tmPlus_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) {m : ℕ} (hm : 1 ≤ m) {i : Fin n}
    {v : traceRn n → ℝ} (hv : MemXm p m i v) {is : MultiIndex n} (his : is.length ≤ m - 1) :
    eLpNorm (TmPlus hp1 hm hv is) p (traceHyperplaneMeasure i)
      ≤ traceConst p hp1 i * wkpENorm p m (traceHalfSpaceAt i) v hv.1 := by
  classical
  rw [wkpENorm_eq_sum_cbJet hv.1]
  obtain ⟨ψ, hψ⟩ := hv.2
  set S : ℝ≥0∞ := ∑ γ ∈ listsUpTo (n := n) m,
    eLpNorm (cbJet hv.1 γ) p (volume.restrict (traceHalfSpaceAt i)) with hS
  set B : ℕ → ℝ≥0∞ := fun j => ∑ γ ∈ listsUpTo (n := n) m,
    eLpNorm (fun x => iterDeriv (ψ j) γ x - cbJet hv.1 γ x) p
      (volume.restrict (traceHalfSpaceAt i)) with hB
  have hB0 : Tendsto B atTop (nhds 0) :=
    tendsto_finset_sum_zero _ (fun γ hγ => hψ.tendsto_cbJet hv.1 (mem_listsUpTo.mp hγ))
  have hTB : Tendsto (fun j => traceConst p hp1 i * B j) atTop (nhds 0) :=
    tendsto_const_mul_zero (traceConst_lt_top hp1 i) hB0
  have hfirst : Tendsto (fun j => eLpNorm
      (fun x => TmPlus hp1 hm hv is x - iterDeriv (ψ j) is x) p
      (traceHyperplaneMeasure i)) atTop (nhds 0) := by
    have h := tendsto_iterDeriv_tmPlus hp1 hm hv his hψ
    have heq : (fun j => eLpNorm (fun x => TmPlus hp1 hm hv is x - iterDeriv (ψ j) is x) p
          (traceHyperplaneMeasure i))
        = (fun j => eLpNorm (fun x => iterDeriv (ψ j) is x - TmPlus hp1 hm hv is x) p
          (traceHyperplaneMeasure i)) := by
      funext j
      have hneg : (fun x => TmPlus hp1 hm hv is x - iterDeriv (ψ j) is x)
          = -(fun x => iterDeriv (ψ j) is x - TmPlus hp1 hm hv is x) := by
        funext x
        simp only [Pi.neg_apply]
        ring
      rw [hneg, eLpNorm_neg]
    rw [heq]
    exact h
  have hC : Tendsto (fun j => eLpNorm
      (fun x => TmPlus hp1 hm hv is x - iterDeriv (ψ j) is x) p
        (traceHyperplaneMeasure i)
      + (traceConst p hp1 i * S + traceConst p hp1 i * B j)) atTop
      (nhds (traceConst p hp1 i * S)) := by
    have h0 : Tendsto (fun j => eLpNorm
        (fun x => TmPlus hp1 hm hv is x - iterDeriv (ψ j) is x) p
          (traceHyperplaneMeasure i)
        + (traceConst p hp1 i * S + traceConst p hp1 i * B j)) atTop
        (nhds (0 + (traceConst p hp1 i * S + 0))) :=
      hfirst.add (tendsto_const_nhds.add hTB)
    simpa using h0
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hC (Eventually.of_forall (fun j => ?_))
  have hstep : eLpNorm (iterDeriv (ψ j) is) p (traceHyperplaneMeasure i)
      ≤ traceConst p hp1 i * ∑ γ ∈ listsUpTo (n := n) m,
          eLpNorm (iterDeriv (ψ j) γ) p (volume.restrict (traceHalfSpaceAt i)) :=
    eLpNorm_iterDeriv_le_traceConst hp1 i hm his (hψ.1 j).1 (hψ.1 j).2
  have hsplit : (∑ γ ∈ listsUpTo (n := n) m,
        eLpNorm (iterDeriv (ψ j) γ) p (volume.restrict (traceHalfSpaceAt i)))
      ≤ S + B j := by
    rw [hS, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun γ _ => ?_)
    calc eLpNorm (iterDeriv (ψ j) γ) p (volume.restrict (traceHalfSpaceAt i))
        = eLpNorm (fun x => cbJet hv.1 γ x + (iterDeriv (ψ j) γ x - cbJet hv.1 γ x)) p
            (volume.restrict (traceHalfSpaceAt i)) :=
          eLpNorm_congr_ae (Eventually.of_forall (fun x => by ring))
      _ ≤ eLpNorm (cbJet hv.1 γ) p (volume.restrict (traceHalfSpaceAt i))
            + eLpNorm (fun x => iterDeriv (ψ j) γ x - cbJet hv.1 γ x) p
              (volume.restrict (traceHalfSpaceAt i)) := eLpNorm_add_le hp1
  have htri : eLpNorm (TmPlus hp1 hm hv is) p (traceHyperplaneMeasure i)
      ≤ eLpNorm (fun x => TmPlus hp1 hm hv is x - iterDeriv (ψ j) is x) p
            (traceHyperplaneMeasure i)
          + eLpNorm (iterDeriv (ψ j) is) p (traceHyperplaneMeasure i) := by
    calc eLpNorm (TmPlus hp1 hm hv is) p (traceHyperplaneMeasure i)
        = eLpNorm (fun x => (TmPlus hp1 hm hv is x - iterDeriv (ψ j) is x)
            + iterDeriv (ψ j) is x) p (traceHyperplaneMeasure i) :=
          eLpNorm_congr_ae (Eventually.of_forall (fun x => by ring))
      _ ≤ eLpNorm (fun x => TmPlus hp1 hm hv is x - iterDeriv (ψ j) is x) p
            (traceHyperplaneMeasure i)
          + eLpNorm (iterDeriv (ψ j) is) p (traceHyperplaneMeasure i) := eLpNorm_add_le hp1
  calc eLpNorm (TmPlus hp1 hm hv is) p (traceHyperplaneMeasure i)
      ≤ eLpNorm (fun x => TmPlus hp1 hm hv is x - iterDeriv (ψ j) is x) p
            (traceHyperplaneMeasure i)
          + eLpNorm (iterDeriv (ψ j) is) p (traceHyperplaneMeasure i) := htri
    _ ≤ eLpNorm (fun x => TmPlus hp1 hm hv is x - iterDeriv (ψ j) is x) p
            (traceHyperplaneMeasure i)
          + traceConst p hp1 i * ∑ γ ∈ listsUpTo (n := n) m,
              eLpNorm (iterDeriv (ψ j) γ) p (volume.restrict (traceHalfSpaceAt i)) := by
        gcongr
    _ ≤ eLpNorm (fun x => TmPlus hp1 hm hv is x - iterDeriv (ψ j) is x) p
            (traceHyperplaneMeasure i)
          + traceConst p hp1 i * (S + B j) := by
        gcongr
    _ = eLpNorm (fun x => TmPlus hp1 hm hv is x - iterDeriv (ψ j) is x) p
            (traceHyperplaneMeasure i)
          + (traceConst p hp1 i * S + traceConst p hp1 i * B j) := by
        rw [mul_add]

/-- **算子界的求和形式**：`‖T_m^+ v‖ ≤ C_m^+ ‖v‖`。 -/
theorem sum_eLpNorm_tmPlus_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) {m : ℕ} (hm : 1 ≤ m) {i : Fin n}
    {v : traceRn n → ℝ} (hv : MemXm p m i v) :
    (∑ is ∈ listsUpTo (n := n) (m - 1),
        eLpNorm (TmPlus hp1 hm hv is) p (traceHyperplaneMeasure i))
      ≤ ((listsUpTo (n := n) (m - 1)).card : ℝ≥0∞) * traceConst p hp1 i
          * wkpENorm p m (traceHalfSpaceAt i) v hv.1 := by
  calc (∑ is ∈ listsUpTo (n := n) (m - 1),
        eLpNorm (TmPlus hp1 hm hv is) p (traceHyperplaneMeasure i))
      ≤ ∑ _is ∈ listsUpTo (n := n) (m - 1),
          traceConst p hp1 i * wkpENorm p m (traceHalfSpaceAt i) v hv.1 :=
        Finset.sum_le_sum (fun is his => eLpNorm_tmPlus_le hp1 hm hv (mem_listsUpTo.mp his))
    _ = ((listsUpTo (n := n) (m - 1)).card : ℝ≥0∞)
          * (traceConst p hp1 i * wkpENorm p m (traceHalfSpaceAt i) v hv.1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((listsUpTo (n := n) (m - 1)).card : ℝ≥0∞) * traceConst p hp1 i
          * wkpENorm p m (traceHalfSpaceAt i) v hv.1 := by
        rw [mul_assoc]

/-- `X_m` 对阶数反单调：`m' ≤ m` 时 `X_m ⊆ X_{m'}`（阶数越低，逼近条件越弱）。 -/
theorem XmAdmissible.mono {p : ℝ≥0∞} {m m' : ℕ} {i : Fin n} {v : traceRn n → ℝ}
    {φ : ℕ → traceRn n → ℝ} (hmm : m' ≤ m) (h : XmAdmissible p m i v φ) :
    XmAdmissible p m' i v φ :=
  ⟨h.1, fun is his => h.2 is (le_trans his hmm)⟩

/-- `X_m` 对阶数反单调。 -/
theorem MemXm.mono {p : ℝ≥0∞} {m m' : ℕ} {i : Fin n} {v : traceRn n → ℝ}
    (hmm : m' ≤ m) (h : MemXm p m i v) : MemXm p m' i v :=
  ⟨h.1.mono hmm, h.2.imp (fun _ hφ => hφ.mono hmm)⟩

/-- **`T_m^+ v = 0` 对阶数反单调**：`m' ≤ m` 时零迹性下降。
（`TmPlusZero` 量化在阶数 `m` 的 admissible 序列上，而下阶序列条件更弱，
故要借 `tmPlusZero_of_exists` 把一个 `m` 阶序列下放到 `m'` 阶。） -/
theorem TmPlusZero.mono {p : ℝ≥0∞} (hp1 : 1 ≤ p) {m m' : ℕ} (hm' : 1 ≤ m')
    (hmm : m' ≤ m) {i : Fin n} {v : traceRn n → ℝ} (hv : MemXm p m i v)
    (h : TmPlusZero p m i v) : TmPlusZero p m' i v := by
  obtain ⟨φ, hφ⟩ := hv.2
  refine tmPlusZero_of_exists (hv := hv.1.mono hmm) hp1 hm' (hφ.mono hmm)
    (fun is his => h φ hφ is ?_)
  omega

/-! ## 3. 弱导数可交换（`NOTES_ISSUES` 第 23 条） -/

/-- **弱导数可交换**（第 650 行）：`D^α(D_j v) = D^{α ++ [j]} v`（弱意义，半空间上）。

笔记写的是 `D^α(D_iv)=D^{α+e_i}v`；按 `iterDeriv` 的约定
（列表首元是最外层导数），`α + e_j` 对应列表 `α ++ [j]`。
数学证明正是对支集在半空间内的试验函数分部积分两次（弱导数唯一性），
本库把这一步封装在 `cbJet_step` 里（`HasWeakDerivMulti.ae_eq` 的唯一性）。 -/
theorem hasWeakDerivMulti_cbJet_concat {p : ℝ≥0∞} {m : ℕ} (hm : 1 ≤ m) {i j : Fin n}
    {v : traceRn n → ℝ} (hv : MemWkpOn p m (traceHalfSpaceAt i) v) :
    ∀ (α : MultiIndex n), α.length ≤ m - 1 →
      HasWeakDerivMulti (cbJet hv [j]) α (cbJet hv (α ++ [j])) := by
  intro α
  induction α with
  | nil => intro _; exact rfl
  | cons a α ih =>
      intro hα
      have hα' : α.length ≤ m - 1 := by
        simp only [List.length_cons] at hα
        omega
      have hle : (a :: (α ++ [j])).length ≤ m := by
        have h : (a :: (α ++ [j])).length = (a :: α).length + 1 := by
          simp [List.length_append]
        omega
      exact ⟨cbJet hv (α ++ [j]), ih hα',
        by simpa only [List.cons_append] using cbJet_step hv (α ++ [j]) a hle⟩

/-- **`D_j v` 仍属于 `W^{m-1,p}`**（第 650 行「`D_j v ∈ X_{m-1}`」的 `W` 部分）。 -/
theorem memWkpOn_cbJet_singleton {p : ℝ≥0∞} {m : ℕ} (hm : 1 ≤ m) {i j : Fin n}
    {v : traceRn n → ℝ} (hv : MemWkpOn p m (traceHalfSpaceAt i) v) :
    MemWkpOn p (m - 1) (traceHalfSpaceAt i) (cbJet hv [j]) := by
  intro α hα
  refine ⟨cbJet hv (α ++ [j]), hasWeakDerivMulti_cbJet_concat hm hv α hα, ?_⟩
  have hlen : (α ++ [j]).length ≤ m := by
    have h : (α ++ [j]).length = α.length + 1 := by simp
    omega
  exact cbJet_memLp hv hlen

/-! ## 4. `T_m^±` 的分量相容（第 650 行） -/

/-- **`D_j v` 的 admissible 序列**：`v` 的序列逐项求 `D_j`。
（第 650 行「因为 `v` 是 `C^m_c` 中函数的极限，故 `D_jv` 是这些函数的 `D_j` 导数的极限」。） -/
theorem xmAdmissible_iterDeriv_singleton {p : ℝ≥0∞} {m : ℕ} (hm : 2 ≤ m) {i j : Fin n}
    {v : traceRn n → ℝ} (hv : MemXm p m i v) {φ : ℕ → traceRn n → ℝ}
    (hφ : XmAdmissible p m i v φ) :
    XmAdmissible p (m - 1) i (cbJet hv.1 [j]) (fun t => iterDeriv (φ t) [j]) := by
  have hm1 : 1 ≤ m := by omega
  refine ⟨fun t => ⟨contDiff_iterDeriv (hφ.1 t).1 [j],
    hasCompactSupport_iterDeriv (hφ.1 t).2 [j]⟩, ?_⟩
  intro α hα
  have hα' : α.length ≤ m - 1 := by omega
  refine ⟨cbJet hv.1 (α ++ [j]), hasWeakDerivMulti_cbJet_concat hm1 hv.1 α hα', ?_⟩
  have hlen : (α ++ [j]).length ≤ m := by
    have h : (α ++ [j]).length = α.length + 1 := by simp
    omega
  have hconv := hφ.tendsto_cbJet hv.1 hlen
  have heq : (fun t => eLpNorm
      (fun x => iterDeriv (iterDeriv (φ t) [j]) α x - cbJet hv.1 (α ++ [j]) x) p
        (volume.restrict (traceHalfSpaceAt i)))
      = (fun t => eLpNorm
      (fun x => iterDeriv (φ t) (α ++ [j]) x - cbJet hv.1 (α ++ [j]) x) p
        (volume.restrict (traceHalfSpaceAt i))) := by
    funext t
    rw [← otherSpaces.iterDeriv_append]
  rw [heq]
  exact hconv

/-- **`D_j v ∈ X_{m-1}`**（第 650 行）。 -/
theorem memXm_cbJet_singleton {p : ℝ≥0∞} {m : ℕ} (hm : 2 ≤ m) {i j : Fin n}
    {v : traceRn n → ℝ} (hv : MemXm p m i v) :
    MemXm p (m - 1) i (cbJet hv.1 [j]) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨φ, hφ⟩ := hv.2
  exact ⟨memWkpOn_cbJet_singleton hm1 hv.1,
    ⟨_, xmAdmissible_iterDeriv_singleton hm hv hφ⟩⟩

/-- `T_{m-1}^+(D_j v)` 的简写，便于书写分量相容的陈述。 -/
noncomputable abbrev TmPlusDeriv {p : ℝ≥0∞} {m : ℕ} {i j : Fin n} {v : traceRn n → ℝ}
    (hp1 : 1 ≤ p) (hm : 2 ≤ m) (hv : MemXm p m i v) (α : MultiIndex n) : traceRn n → ℝ :=
  TmPlus (p := p) (m := m - 1) (i := i) (v := cbJet hv.1 [j]) hp1 (by omega)
    (memXm_cbJet_singleton (j := j) hm hv) α

/-- `eLpNorm (f - g) = 0` ⟹ `f =ᵐ g`（`p ≠ 0`）。 -/
theorem ae_eq_of_eLpNorm_sub_eq_zero {p : ℝ≥0∞} (hp0 : p ≠ 0)
    {μ : Measure (traceRn n)} {f g : traceRn n → ℝ}
    (h : eLpNorm (fun x => f x - g x) p μ = 0) : f =ᵐ[μ] g := by
  have hh : (fun x => f x - g x) =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp0).mp h
  filter_upwards [hh] with x hx
  exact sub_eq_zero.mp hx

/-- **`T_m^±` 的分量相容**（第 650 行）：`T_{m-1}^+(D_j v)` 的第 `α` 分量
与 `T_m^+v` 的第 `α ++ [j]` 分量几乎处处相等。 -/
theorem tmPlus_deriv {p : ℝ≥0∞} (hp1 : 1 ≤ p) {m : ℕ} (hm : 2 ≤ m) {i j : Fin n}
    {v : traceRn n → ℝ} (hv : MemXm p m i v) {α : MultiIndex n} (hα : α.length ≤ m - 2) :
    TmPlusDeriv (j := j) hp1 hm hv α
      =ᵐ[traceHyperplaneMeasure i] TmPlus hp1 (by omega : 1 ≤ m) hv (α ++ [j]) := by
  classical
  obtain ⟨φ, hφ⟩ := hv.2
  have hm1 : 1 ≤ m := by omega
  have hm' : 1 ≤ m - 1 := by omega
  have hα' : α.length ≤ (m - 1) - 1 := by omega
  have hα'' : (α ++ [j]).length ≤ m - 1 := by
    have h : (α ++ [j]).length = α.length + 1 := by simp
    omega
  set w : traceRn n → ℝ := cbJet hv.1 [j] with hw
  have hvw : MemXm p (m - 1) i w := hw ▸ memXm_cbJet_singleton (j := j) hm hv
  have hA : TmPlusDeriv (j := j) hp1 hm hv α = TmPlus hp1 hm' hvw α := rfl
  rw [hA]
  -- 同一序列 `D_j φ_t` 的两个 `L^p` 极限
  have h1 : Tendsto (fun t => eLpNorm (fun x => iterDeriv (iterDeriv (φ t) [j]) α x
      - TmPlus hp1 hm' hvw α x) p (traceHyperplaneMeasure i)) atTop (nhds 0) :=
    tendsto_iterDeriv_tmPlus hp1 hm' hvw hα' (xmAdmissible_iterDeriv_singleton hm hv hφ)
  have h2 : Tendsto (fun t => eLpNorm (fun x => iterDeriv (iterDeriv (φ t) [j]) α x
      - TmPlus hp1 hm1 hv (α ++ [j]) x) p (traceHyperplaneMeasure i)) atTop (nhds 0) := by
    have h := tendsto_iterDeriv_tmPlus hp1 hm1 hv hα'' hφ
    have heq : (fun t => eLpNorm (fun x => iterDeriv (φ t) (α ++ [j]) x
        - TmPlus hp1 hm1 hv (α ++ [j]) x) p (traceHyperplaneMeasure i))
        = (fun t => eLpNorm (fun x => iterDeriv (iterDeriv (φ t) [j]) α x
        - TmPlus hp1 hm1 hv (α ++ [j]) x) p (traceHyperplaneMeasure i)) := by
      funext t
      rw [← otherSpaces.iterDeriv_append]
    rw [heq] at h
    exact h
  have h1' : Tendsto (fun t => eLpNorm (fun x => TmPlus hp1 hm' hvw α x
      - iterDeriv (iterDeriv (φ t) [j]) α x) p (traceHyperplaneMeasure i)) atTop (nhds 0) := by
    have hswap : (fun t => eLpNorm (fun x => TmPlus hp1 hm' hvw α x
          - iterDeriv (iterDeriv (φ t) [j]) α x) p (traceHyperplaneMeasure i))
        = (fun t => eLpNorm (fun x => iterDeriv (iterDeriv (φ t) [j]) α x
          - TmPlus hp1 hm' hvw α x) p (traceHyperplaneMeasure i)) := by
      funext t
      rw [show (fun x => TmPlus hp1 hm' hvw α x
            - iterDeriv (iterDeriv (φ t) [j]) α x)
          = -(fun x => iterDeriv (iterDeriv (φ t) [j]) α x
            - TmPlus hp1 hm' hvw α x) from ?_]
      · rw [eLpNorm_neg]
      · funext x
        simp only [Pi.neg_apply]
        ring
    rw [hswap]
    exact h1
  have hsum0 : Tendsto (fun t =>
      eLpNorm (fun x => TmPlus hp1 hm' hvw α x
        - iterDeriv (iterDeriv (φ t) [j]) α x) p (traceHyperplaneMeasure i)
      + eLpNorm (fun x => iterDeriv (iterDeriv (φ t) [j]) α x
        - TmPlus hp1 hm1 hv (α ++ [j]) x) p (traceHyperplaneMeasure i)) atTop (nhds 0) := by
    have h := h1'.add h2
    rw [show (0 : ℝ≥0∞) + 0 = 0 from add_zero 0] at h
    exact h
  have hz : eLpNorm (fun x => TmPlus hp1 hm' hvw α x
      - TmPlus hp1 hm1 hv (α ++ [j]) x) p (traceHyperplaneMeasure i) = 0 := by
    refine le_antisymm ?_ bot_le
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hsum0 (Eventually.of_forall (fun t => ?_))
    calc eLpNorm (fun x => TmPlus hp1 hm' hvw α x
            - TmPlus hp1 hm1 hv (α ++ [j]) x) p (traceHyperplaneMeasure i)
        = eLpNorm (fun x => (TmPlus hp1 hm' hvw α x
            - iterDeriv (iterDeriv (φ t) [j]) α x)
            + (iterDeriv (iterDeriv (φ t) [j]) α x
              - TmPlus hp1 hm1 hv (α ++ [j]) x)) p (traceHyperplaneMeasure i) :=
          eLpNorm_congr_ae (Eventually.of_forall (fun x => by ring))
      _ ≤ eLpNorm (fun x => TmPlus hp1 hm' hvw α x
              - iterDeriv (iterDeriv (φ t) [j]) α x) p (traceHyperplaneMeasure i)
            + eLpNorm (fun x => iterDeriv (iterDeriv (φ t) [j]) α x
              - TmPlus hp1 hm1 hv (α ++ [j]) x) p (traceHyperplaneMeasure i) :=
          eLpNorm_add_le hp1
  exact ae_eq_of_eLpNorm_sub_eq_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)) hz

/-- **`T_m^+v = 0` ⟹ `T_{m-1}^+(D_j v) = 0`**（第 650 行的第二个断言）。 -/
theorem tmPlusZero_cbJet_singleton {p : ℝ≥0∞} (hp1 : 1 ≤ p) {m : ℕ} (hm : 2 ≤ m)
    {i j : Fin n} {v : traceRn n → ℝ} (hv : MemXm p m i v) (hzero : TmPlusZero p m i v) :
    TmPlusZero p (m - 1) i (cbJet hv.1 [j]) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨φ, hφ⟩ := hv.2
  refine tmPlusZero_of_exists (hv := memWkpOn_cbJet_singleton hm1 hv.1) hp1 (by omega : 1 ≤ m - 1)
    (xmAdmissible_iterDeriv_singleton hm hv hφ) ?_
  intro α hα
  have hlen : (α ++ [j]).length ≤ m - 1 := by
    have h : (α ++ [j]).length = α.length + 1 := by simp
    omega
  have h := hzero φ hφ (α ++ [j]) hlen
  have heq : (fun t => eLpNorm (iterDeriv (iterDeriv (φ t) [j]) α) p
        (traceHyperplaneMeasure i))
      = (fun t => eLpNorm (iterDeriv (φ t) (α ++ [j])) p (traceHyperplaneMeasure i)) := by
    funext t
    rw [← otherSpaces.iterDeriv_append]
  rw [heq]
  exact h

end LeanProject.PDE