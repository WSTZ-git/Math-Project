import MathNote.PDE.Ch05.S05p_Done
import MathNote.PDE.Approximation.CbarDensity
import MathNote.PDE.Ch05.S04v_Asm

/-!
# 第 5 章 §5.5 Step 5 与 Step 8 的最后一环

对应 LaTeX：`contents/Chapter-05/section-05.tex`，Step 5（第 360–483 行）与
Step 8（第 752–837 行）。

`S05p_Done.lean` 已交付 Step 8 的三步拼接，只差把假设 `T_k u = 0` 局部化为
「边界片 `v_i ∈ W^{k,p}_0(B_i⁺)`」这一步（笔记 Step 5 与 Step 7 的接口）。

本文件补齐：

1. **Step 5 第一段**（`eq:ch05-证明-um迹` → `eq:ch05-证明-um分量`，第 408–419 行）：
   由 `T_k u = 0` 与 `T_k` 的连续性得光滑逼近列 `u_m ∈ C^∞(Ū)` 的各阶边界迹
   `D^β u_m|_{∂U} → 0` 于 `L^p(∂U;σ)`；
2. **Step 5 第二段**（`eq:ch05-证明-vim链式`、`eq:ch05-证明-vim迹零`，第 443–485 行）：
   推前 `v_{i,m} = (ζ_i u_m)∘Ψ_i` 的各阶迹在 `B_i⁰` 上趋于零，配 `C^k` 迹估计
   得 `T_k⁺ v_i = 0`；
3. **Step 7 + Step 8** 的接口与最终拼接：`W^{k,p}_0(U) = ker T_k`。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal Pointwise

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、`Ω = univ` 时两种载体一致 -/

/-- **局部载体在全空间上就是全空间载体**：`extMemWkpOnLoc p k univ ↔ MemWkpOn p k univ`。

（`extMemWkpOnLoc_iff_memWkpOn_of_tsupport_subset` 需要紧支撑；全空间情形不需要。） -/
theorem memWkpOn_univ_of_extMemWkpOnLoc_univ {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : extMemWkpOnLoc p k Set.univ u) :
    MemWkpOn p k Set.univ u := by
  classical
  have hLI : ∀ (is : MultiIndex n), is.length ≤ k →
      LocallyIntegrableOn ((extWkpJetOf h).jet is) Set.univ :=
    fun is his => (extWkpJetOf h).locallyIntegrableOn hp1 his
  have hmulti : ∀ (is : MultiIndex n), is.length ≤ k →
      HasWeakDerivMulti u is ((extWkpJetOf h).jet is) := by
    intro is
    induction is with
    | nil => intro _; exact (extWkpJetOf h).nil
    | cons i is ih =>
        intro his
        have hle : is.length ≤ k := Nat.le_of_succ_le his
        have hstep : extHasWeakDerivOn ((extWkpJetOf h).jet is)
            ((extWkpJetOf h).jet (i :: is)) Set.univ i := (extWkpJetOf h).step is i his
        refine ⟨(extWkpJetOf h).jet is, ih hle, ?_⟩
        refine (extHasWeakDerivOn_iff_hasWeakDeriv ?_ ?_).mp hstep
        · exact locallyIntegrableOn_univ.mp (hLI is hle)
        · exact locallyIntegrableOn_univ.mp (hLI (i :: is) his)
  intro is his
  exact ⟨(extWkpJetOf h).jet is, hmulti is his, extWkpJetOf_memLp h is⟩

/-! ## 二、Step 5 第一段：`T_k u = 0 ⟹ 光滑逼近列的边界迹趋于零`

笔记第 408–419 行：取 `u_m ∈ C^∞(Ū)` 使 `u_m → u` 于 `W^{k,p}(U)`。由 `T_k` 的连续性
（Step 3 的 (2)）与 `T_k u = 0` 得 `T_k u_m → 0`，再由 (1)（`u_m ∈ C^k(Ū)` 时
`T_k u_m = (D^α u_m|_{∂U})`）得 `D^β u_m|_{∂U} → 0` 于 `L^p(∂U;σ)`。 -/

/-- **`eq:ch05-证明-um迹` → `eq:ch05-证明-um分量`**（第 408–419 行）：

设 `u ∈ W^{k,p}(U)`、`T_k u = 0`。则存在 `C^∞` 逼近列 `u_m`（`D^α u_m → D^α u` 于
`L^p(U)`，`|α| ≤ k`），且对每个 `|β| ≤ k-1`，`D^β u_m|_{∂U} → 0` 于 `L^p(∂U;σ)`。

证明按笔记：`T_k u_m = T_k u + T_k(u_m - u)`（线性性），
`‖T_k(u_m - u)‖ ≤ C‖u_m - u‖_{W^{k,p}(U)} → 0`（(2) 的估计与
`trace_wkpENorm_tendsto_zero`），而 `T_k u = 0`；再用 (1) 把 `T_k u_m` 换成
经典边界迹。 -/
theorem exists_ckApprox_traceVanishing [NeZero n] {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (h : traceHyp p k U) (hCk : IsCkBoundary U k)
    (hp : p ≠ ⊤) (T : traceOperatorCore p k U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p k U u)
    (h0 : ∀ is : MultiIndex n, is.length ≤ k - 1 → T.toFun u is =ᵐ[traceSurfaceMeasure U] 0) :
    ∃ uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (uₘ m)) ∧
      (∀ m, MemWkpOn p k U (uₘ m)) ∧
      (∀ α : MultiIndex n, α.length ≤ k → ∃ g, HasWeakDerivMulti u α g ∧
        Tendsto (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p
          (volume.restrict U)) atTop (nhds 0)) ∧
      (∀ β : MultiIndex n, β.length ≤ k - 1 →
        Tendsto (fun m => eLpNorm (iterDeriv (uₘ m) β) p
          (traceSurfaceMeasure U)) atTop (nhds 0)) := by
  classical
  have hk : 1 ≤ k := h.one_le_k
  have hp1 : 1 ≤ p := h.one_le_p
  -- ── 全空间延拓（Evans §5.4 扩张定理，S04v 的定量版本）──
  obtain ⟨_, _, hext⟩ :=
    extension_exists_norm_gen (n := n) h.isOpen h.isBounded hk hCk hp1 hp
  obtain ⟨ũ, hũ, hũeq, -⟩ := hext u (extMemWkpOnLoc.of_memWkpOn hu)
  have hext' : ∃ ũ : EuclideanSpace ℝ (Fin n) → ℝ,
      MemWkpOn p k Set.univ ũ ∧ Set.EqOn ũ u U :=
    ⟨ũ, memWkpOn_univ_of_extMemWkpOnLoc_univ hp1 hũ, hũeq⟩
  -- ── 直到边界光滑的逼近列（CbarDensity）──
  obtain ⟨uₘ, hcd, hmem, happrox⟩ :=
    cbApprox_of_isC1Boundary h.isOpen h.isBounded (hCk.mono hk) hp1 hp hu hext'
  refine ⟨uₘ, hcd, hmem, happrox, ?_⟩
  -- ── 半范数 `‖u - u_m‖ → 0` ──
  have hsub : ∀ m, MemWkpOn p k U (u - uₘ m) := fun m => hu.sub (hmem m)
  have hwk : Tendsto (fun m => wkpENorm p k U (u - uₘ m) (hsub m)) atTop (nhds 0) :=
    trace_wkpENorm_tendsto_zero hcd hsub happrox
  obtain ⟨C, hCtop, hCbound⟩ := T.bound
  -- ── 逐 `β`：`T_k u = 0` 控制 `‖D^β u_m‖_{L^p(σ)}` ──
  intro β hβ
  have hsplit : ∀ m, T.toFun u = T.toFun (u - uₘ m) + T.toFun (uₘ m) := by
    intro m
    have hlin := T.map_add (hsub m) (hmem m)
    have hfun : (u - uₘ m) + uₘ m = u := by
      funext x
      simp
    rw [hfun] at hlin
    exact hlin
  have hzero : eLpNorm (T.toFun u β) p (traceSurfaceMeasure U) = 0 := by
    rw [eLpNorm_congr_ae (h0 β hβ)]
    simp
  have hbound : ∀ m, eLpNorm (iterDeriv (uₘ m) β) p (traceSurfaceMeasure U)
      ≤ C * wkpENorm p k U (u - uₘ m) (hsub m) := by
    intro m
    have hck : traceMemCkUpTo k U (uₘ m) :=
      traceMemCkUpTo_of_contDiff ((hcd m).of_le (by simp))
    have heq : T.toFun (uₘ m) β =ᵐ[traceSurfaceMeasure U] iterDeriv (uₘ m) β :=
      T.eq_of_memCkUpTo (uₘ m) hck β hβ
    have hdiff : T.toFun (uₘ m) β
        = fun x => T.toFun u β x - T.toFun (u - uₘ m) β x := by
      funext x
      have h₀ := congrFun (congrFun (hsplit m) β) x
      simp only [Pi.add_apply] at h₀
      rw [h₀]
      ring
    calc eLpNorm (iterDeriv (uₘ m) β) p (traceSurfaceMeasure U)
        = eLpNorm (T.toFun (uₘ m) β) p (traceSurfaceMeasure U) :=
          eLpNorm_congr_ae heq.symm
      _ = eLpNorm (T.toFun u β + -(T.toFun (u - uₘ m) β)) p
            (traceSurfaceMeasure U) := by
          rw [hdiff]
          exact eLpNorm_congr_ae (Filter.Eventually.of_forall (fun x => by
            simp only [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]))
      _ ≤ eLpNorm (T.toFun u β) p (traceSurfaceMeasure U)
            + eLpNorm (T.toFun (u - uₘ m) β) p (traceSurfaceMeasure U) := by
          have h := eLpNorm_add_le (μ := traceSurfaceMeasure U) hp1
            (f := T.toFun u β) (g := -(T.toFun (u - uₘ m) β))
          simpa using h
      _ = eLpNorm (T.toFun (u - uₘ m) β) p (traceSurfaceMeasure U) := by
          rw [hzero]; simp
      _ ≤ traceTupleENorm p k U (T.toFun (u - uₘ m)) := trace_eLpNorm_le_tupleENorm hβ
      _ ≤ C * wkpENorm p k U (u - uₘ m) (hsub m) := hCbound _ (hsub m)
  have hS : Tendsto (fun m => C * wkpENorm p k U (u - uₘ m) (hsub m)) atTop (nhds 0) :=
    tendsto_const_mul_zero hCtop hwk
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS
    (fun m => bot_le) hbound

/-! ## 三、`L^p` 半范数在「去掉零集」下的不变性 -/

/-- **去掉 `f` 逐点为零的部分不改变 `L^p` 半范数**：`s ⊆ t`、`f` 在 `t \ s` 上逐点为零时
`‖f‖_{L^p(t)} = ‖f‖_{L^p(s)}`。 -/
theorem eLpNorm_restrict_eq_of_eq_zero {p : ℝ≥0∞} {μ : Measure (traceRn n)}
    {s t : Set (traceRn n)} (hst : s ⊆ t) (hsm : MeasurableSet s) (htm : MeasurableSet t)
    {f : traceRn n → ℝ} (hzero : ∀ x ∈ t, x ∉ s → f x = 0) :
    eLpNorm f p (μ.restrict t) = eLpNorm f p (μ.restrict s) := by
  have hae : f =ᵐ[μ.restrict t] s.indicator f := by
    filter_upwards [ae_restrict_mem htm] with x hx
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs]
    · rw [Set.indicator_of_notMem hxs, hzero x hx hxs]
  calc eLpNorm f p (μ.restrict t) = eLpNorm (s.indicator f) p (μ.restrict t) :=
        eLpNorm_congr_ae hae
    _ = eLpNorm f p ((μ.restrict t).restrict s) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hsm.nullMeasurableSet
    _ = eLpNorm f p (μ.restrict s) := by
        rw [Measure.restrict_restrict hsm, Set.inter_eq_left.mpr hst]

/-! ## 四、`C^k` 迹估计下的「迹与逼近序列无关」 -/

/-- **两条 `C^k` 序列的迹之差趋于零**：若两条 `C^k` 紧支撑序列的各阶导数都在
`L^p(ℝⁿ₊)` 中收敛到同一个 `cbJet V γ`（`|γ| ≤ k`），则它们的边界迹之差在
`L^p({x_t = 0})` 中趋于零（`|is| ≤ k-1`）。

这是笔记 `eq:ch05-证明-vim迹零` → `eq:ch05-证明-Tkvi零` 用到的「`T_k⁺` 与逼近序列
无关」，用 `S05n` 的 `C^k` 迹估计 `exists_traceEstimate_fin`（对 `φ_m - ψ_m` 用）。 -/
theorem trace_diff_tendsto_zero_of_jet [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hptop : p ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) {V : traceRn n → ℝ}
    {φ ψ : ℕ → traceRn n → ℝ}
    (hφcd : ∀ m, ContDiff ℝ (k : ℕ∞) (φ m)) (hφc : ∀ m, HasCompactSupport (φ m))
    (hψcd : ∀ m, ContDiff ℝ (k : ℕ∞) (ψ m)) (hψc : ∀ m, HasCompactSupport (ψ m))
    (hφjet : ∀ γ : MultiIndex n, γ.length ≤ k →
      Tendsto (fun m => eLpNorm (fun y => iterDeriv (φ m) γ y - cbJet hV γ y) p
        (volume.restrict (traceHalfSpaceAt (lastCoord (n := n))))) atTop (nhds 0))
    (hψjet : ∀ γ : MultiIndex n, γ.length ≤ k →
      Tendsto (fun m => eLpNorm (fun y => iterDeriv (ψ m) γ y - cbJet hV γ y) p
        (volume.restrict (traceHalfSpaceAt (lastCoord (n := n))))) atTop (nhds 0))
    {is : MultiIndex n} (his : is.length ≤ k - 1) :
    Tendsto (fun m => eLpNorm (fun y => iterDeriv (φ m) is y - iterDeriv (ψ m) is y) p
      (traceHyperplaneMeasure (lastCoord (n := n)))) atTop (nhds 0) := by
  classical
  obtain ⟨C, hCtop, hC⟩ := exists_traceEstimate_fin (n := n) hp1 hptop (lastCoord (n := n))
  have hterm : ∀ γ ∈ listsUpTo (n := n) k,
      Tendsto (fun m => eLpNorm (fun y => iterDeriv (φ m) γ y - iterDeriv (ψ m) γ y) p
        (volume.restrict (traceHalfSpaceAt (lastCoord (n := n))))) atTop (nhds 0) := by
    intro γ hγ
    have hlen : γ.length ≤ k := mem_listsUpTo.mp hγ
    have h1 := hφjet γ hlen
    have h2 := hψjet γ hlen
    have hsum := h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hsum) (fun m => bot_le) (fun m => ?_)
    exact eLpNorm_sub_le_add_sub hp1
  have hsum0 : Tendsto (fun m => ∑ γ ∈ listsUpTo (n := n) k,
      eLpNorm (fun y => iterDeriv (φ m) γ y - iterDeriv (ψ m) γ y) p
        (volume.restrict (traceHalfSpaceAt (lastCoord (n := n))))) atTop (nhds 0) :=
    tendsto_finset_sum_zero _ hterm
  have hupper : Tendsto (fun m => C * ∑ γ ∈ listsUpTo (n := n) k,
      eLpNorm (fun y => iterDeriv (φ m) γ y - iterDeriv (ψ m) γ y) p
        (volume.restrict (traceHalfSpaceAt (lastCoord (n := n))))) atTop (nhds 0) :=
    tendsto_const_mul_zero hCtop hsum0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun m => bot_le) (fun m => ?_)
  have hsubcd : ContDiff ℝ (k : ℕ∞) (φ m - ψ m) := (hφcd m).sub (hψcd m)
  have hsubc : HasCompactSupport (φ m - ψ m) := (hφc m).sub (hψc m)
  have h := hC k hk (φ m - ψ m) hsubcd hsubc is his
  have hfun : ∀ γ : MultiIndex n, γ.length ≤ k →
      iterDeriv (φ m - ψ m) γ = fun y => iterDeriv (φ m) γ y - iterDeriv (ψ m) γ y :=
    fun γ hγ => iterDeriv_sub_fin (hφcd m) (hψcd m) γ hγ
  calc eLpNorm (fun y => iterDeriv (φ m) is y - iterDeriv (ψ m) is y) p
        (traceHyperplaneMeasure (lastCoord (n := n)))
      = eLpNorm (iterDeriv (φ m - ψ m) is) p (traceHyperplaneMeasure (lastCoord (n := n))) := by
        rw [hfun is (by omega)]
    _ ≤ C * ∑ γ ∈ listsUpTo (n := n) k,
          eLpNorm (iterDeriv (φ m - ψ m) γ) p
            (volume.restrict (traceHalfSpaceAt (lastCoord (n := n)))) := h
    _ = C * ∑ γ ∈ listsUpTo (n := n) k,
          eLpNorm (fun y => iterDeriv (φ m) γ y - iterDeriv (ψ m) γ y) p
            (volume.restrict (traceHalfSpaceAt (lastCoord (n := n)))) := by
        congr 1
        exact Finset.sum_congr rfl (fun γ hγ => by rw [hfun γ (mem_listsUpTo.mp hγ)])

/-! ## 五、由 `C^k` 序列给出 `T_k⁺ V = 0` -/

/-- **`TmPlusZero` 的 `C^k` 判据**：若能找到一条 `C^k` 紧支撑序列 `ψ_m`，其各阶导数在
`L^p(ℝⁿ₊)` 中收敛到 `cbJet V γ`、且其边界迹在 `L^p({x_t = 0})` 中趋于零，则
`T_k⁺ V = 0`（即 `TmPlusZero`）。

证明按笔记 `eq:ch05-证明-vim迹零` → `eq:ch05-证明-Tkvi零`：对任一 admissible 序列 `φ`，
`‖D^isφ_m‖_tr ≤ ‖D^isφ_m - D^isψ_m‖_tr + ‖D^isψ_m‖_tr`，两项都趋于零
（第一项由 `trace_diff_tendsto_zero_of_jet`）。 -/
theorem tmPlusZero_of_ckSeq [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {k : ℕ} (hk : 1 ≤ k) {V : traceRn n → ℝ}
    (hV : MemWkpOn p k (traceHalfSpaceAt (lastCoord (n := n))) V)
    {ψ : ℕ → traceRn n → ℝ}
    (hψcd : ∀ m, ContDiff ℝ (k : ℕ∞) (ψ m)) (hψc : ∀ m, HasCompactSupport (ψ m))
    (hψjet : ∀ γ : MultiIndex n, γ.length ≤ k →
      Tendsto (fun m => eLpNorm (fun y => iterDeriv (ψ m) γ y - cbJet hV γ y) p
        (volume.restrict (traceHalfSpaceAt (lastCoord (n := n))))) atTop (nhds 0))
    (hψtr : ∀ is : MultiIndex n, is.length ≤ k - 1 →
      Tendsto (fun m => eLpNorm (iterDeriv (ψ m) is) p
        (traceHyperplaneMeasure (lastCoord (n := n)))) atTop (nhds 0)) :
    TmPlusZero p k (lastCoord (n := n)) V := by
  classical
  intro φ hφadm is his
  have hφcd : ∀ m, ContDiff ℝ (k : ℕ∞) (φ m) :=
    fun m => ((hφadm.1 m).1).of_le (by simp)
  have hφc : ∀ m, HasCompactSupport (φ m) := fun m => (hφadm.1 m).2
  have hφjet : ∀ γ : MultiIndex n, γ.length ≤ k →
      Tendsto (fun m => eLpNorm (fun y => iterDeriv (φ m) γ y - cbJet hV γ y) p
        (volume.restrict (traceHalfSpaceAt (lastCoord (n := n))))) atTop (nhds 0) := by
    intro γ hγ
    obtain ⟨g, hg, htend⟩ := hφadm.2 γ hγ
    have hae : g =ᵐ[volume] cbJet hV γ := hg.ae_eq (cbJet_spec hV hγ)
    refine htend.congr (fun m => eLpNorm_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae hae] with y hy
    rw [hy]
  have hdiff := trace_diff_tendsto_zero_of_jet (V := V) hp1 hptop hk hφcd hφc hψcd hψc
    hφjet hψjet his
  have hsum : Tendsto (fun m => eLpNorm (fun y => iterDeriv (φ m) is y - iterDeriv (ψ m) is y) p
        (traceHyperplaneMeasure (lastCoord (n := n)))
      + eLpNorm (iterDeriv (ψ m) is) p (traceHyperplaneMeasure (lastCoord (n := n))))
      atTop (nhds 0) := by simpa using hdiff.add (hψtr is his)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun m => bot_le) (fun m => ?_)
  calc eLpNorm (iterDeriv (φ m) is) p (traceHyperplaneMeasure (lastCoord (n := n)))
      = eLpNorm (fun y => (iterDeriv (φ m) is y - iterDeriv (ψ m) is y)
          + iterDeriv (ψ m) is y) p (traceHyperplaneMeasure (lastCoord (n := n))) :=
        eLpNorm_congr_ae (Filter.Eventually.of_forall (fun y => by ring))
    _ ≤ eLpNorm (fun y => iterDeriv (φ m) is y - iterDeriv (ψ m) is y) p
          (traceHyperplaneMeasure (lastCoord (n := n)))
        + eLpNorm (iterDeriv (ψ m) is) p (traceHyperplaneMeasure (lastCoord (n := n))) :=
        eLpNorm_add_le hp1

/-! ## 六、`C^k` 版本的「迹换算 + 边界链式法则」局部结论

`S05h_KderTrace.lean` 的 `tendsto_eLpNorm_iterDeriv_comp` 把「`w_m` 的支撑所在的开集」
与「`Ψ` 的 `C^k` 定义域」取成同一个开集 `W`，而这两者分别位于 `x` 空间与 `y` 空间，
不能相同。本节按 `S05h` 的证明重写为两个开集 `W₁`（`x` 空间，用于支撑）与
`W₂`（`y` 空间，用于 `Ψ` 的 `C^k` 性与导数界）。 -/

/-- `CompTermK.phiProd` 的连续性（`Ψ` 整体 `C^k`、各 `γ` 阶数不超过 `k`）。 -/
theorem continuous_phiProd {k : ℕ} {Ψ : traceRn n → traceRn n} (hΨ : ContDiff ℝ (k : ℕ∞) Ψ)
    {gs : List (MultiIndex n × Fin n)} (hgs : ∀ p ∈ gs, p.1.length ≤ k) :
    Continuous (fun y => CompTermK.phiProd Ψ gs y) := by
  induction gs with
  | nil => simpa [CompTermK.phiProd] using continuous_const
  | cons p ps ih =>
      have hrec : (fun y => CompTermK.phiProd Ψ (p :: ps) y)
          = fun y => iterDeriv (fun z => Ψ z p.2) p.1 y * CompTermK.phiProd Ψ ps y := by
        funext y
        rw [CompTermK.phiProd_cons]
      rw [hrec]
      refine Continuous.mul ?_ (ih (fun q hq => hgs q (by simp [hq])))
      have hc : ContDiff ℝ (k : ℕ∞) (fun z : traceRn n => Ψ z p.2) :=
        (contDiff_piLp (p := 2) (E := fun _ : Fin n => ℝ)).mp hΨ p.2
      exact (contDiff_iterDeriv_fin hc p.1 0 (by simpa using hgs p (by simp))).continuous


/-- **项表中每一项的 `eLpNorm` 估计**（`S05h` 的 `eLpNorm_term_le` 的变体：
`hφm` 只在 `|γ| ≤ k` 的项上要求可测，这样 `Ψ` 整体 `C^k` 时就足以供给）。 -/
theorem eLpNorm_term_le_meas (D : SurfaceAreaFormula U i Ψ B0)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {c : ℝ} (hc : 0 < c) (hcl : ∀ y ∈ B0, c ≤ D.jac y)
    {k : ℕ} {W : Set (traceRn n)} (hB0W : B0 ⊆ W)
    (hφm : ∀ gs : List (MultiIndex n × Fin n), (∀ p ∈ gs, p.1.length ≤ k) →
      AEStronglyMeasurable (fun y => CompTermK.phiProd Ψ gs y)
        ((traceHyperplaneMeasure i).restrict B0))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : traceRn n), x ∈ W → |iterDeriv (fun y => Ψ y l) γ x| ≤ M)
    {w : traceRn n → ℝ} (hβ : ∀ β : MultiIndex n, β.length ≤ k → Measurable (iterDeriv w β))
    (hβs : ∀ β : MultiIndex n, β.length ≤ k →
      ∀ x ∈ frontier U, x ∉ Ψ '' B0 → iterDeriv w β x = 0)
    {t : CompTermK n} (ht : TermOK k t) :
    eLpNorm (fun y => iterDeriv w t.beta (Ψ y) * CompTermK.phiProd Ψ t.gammas y) p
        ((traceHyperplaneMeasure i).restrict B0)
      ≤ ENNReal.ofReal (M ^ t.gammas.length)
        * (ENNReal.ofReal c⁻¹ ^ (1 / p.toReal)
            * eLpNorm (iterDeriv w t.beta) p (traceSurfaceMeasure U)) := by
  have hsw : eLpNorm (fun y => iterDeriv w t.beta (Ψ y) * CompTermK.phiProd Ψ t.gammas y) p
      ((traceHyperplaneMeasure i).restrict B0)
      = eLpNorm (fun y => CompTermK.phiProd Ψ t.gammas y * iterDeriv w t.beta (Ψ y)) p
        ((traceHyperplaneMeasure i).restrict B0) := by
    refine eLpNorm_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    exact mul_comm _ _
  rw [hsw]
  have hcomp : AEStronglyMeasurable (fun y => iterDeriv w t.beta (Ψ y))
      ((traceHyperplaneMeasure i).restrict B0) :=
    (((hβ t.beta ht.1).comp D.psi_meas).aestronglyMeasurable)
  have hbnd : ∀ y ∈ B0, |CompTermK.phiProd Ψ t.gammas y| ≤ M ^ t.gammas.length := by
    intro y hy
    refine abs_phiProd_le hM0 (fun q hq => ?_)
    exact hM q.1 (ht.2 q hq).1 (ht.2 q hq).2 q.2 y (hB0W hy)
  have hae : ∀ᵐ y ∂((traceHyperplaneMeasure i).restrict B0),
      |CompTermK.phiProd Ψ t.gammas y| ≤ M ^ t.gammas.length := by
    filter_upwards [ae_restrict_mem D.B0_compact.measurableSet] with y hy
    exact hbnd y hy
  have hstep := ext_eLpNorm_mul_le_of_bound (p := p) (μ := (traceHyperplaneMeasure i).restrict B0)
    (pow_nonneg hM0 _) hcomp (hφm t.gammas (fun q hq => (ht.2 q hq).2)) hae
  refine hstep.trans ?_
  gcongr
  exact D.eLpNorm_comp_le (U := U) (i := i) (Ψ := Ψ) (B0 := B0)
    hp0 hptop hc hcl (hβ t.beta ht.1) (hβs t.beta ht.1)

/-- **`T_k u = 0 ⟹ T_k⁺ v_i = 0` 的分析内核**（笔记第 443–475 行）：
若各 `D^β w_m`（`|β| ≤ k-1`）在 `∂U` 上的迹趋于零，则 `D^α(w_m∘Ψ)`（`|α| ≤ k-1`）
在边界片 `B0` 上的迹也趋于零。

与 `S05h` 的同名结论相比，`Ψ` 的定义域 `W₂` 与 `w_m` 的支撑所在开集 `W₁` 分开：
`W₂` 在 `y` 空间（`B0 ⊆ W₂`、`Ψ` 在 `W₂` 上 `C^k`、导数界在 `W₂` 上），
`W₁` 在 `x` 空间（`D^β w_m` 的支撑含于 `W₁`、`W₁` 在 `Ψ '' B0` 之外与 `∂U` 不交）。 -/
theorem tendsto_eLpNorm_iterDeriv_comp_chart (D : SurfaceAreaFormula U i Ψ B0)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {c : ℝ} (hc : 0 < c) (hcl : ∀ y ∈ B0, c ≤ D.jac y)
    {k : ℕ} {W₁ W₂ : Set (traceRn n)} (hW₂ : IsOpen W₂) (hB0W₂ : B0 ⊆ W₂)
    (hΨ : ContDiffOn ℝ (k : ℕ∞) Ψ W₂)
    (hφm : ∀ gs : List (MultiIndex n × Fin n), (∀ p ∈ gs, p.1.length ≤ k) →
      AEStronglyMeasurable (fun y => CompTermK.phiProd Ψ gs y)
        ((traceHyperplaneMeasure i).restrict B0))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : traceRn n), x ∈ W₂ → |iterDeriv (fun y => Ψ y l) γ x| ≤ M)
    {w : ℕ → traceRn n → ℝ} (hw : ∀ m, ContDiff ℝ (k : ℕ∞) (w m))
    (hsuppW : ∀ (m : ℕ) (β : MultiIndex n), β.length ≤ k →
      tsupport (iterDeriv (w m) β) ⊆ W₁)
    (hWb : ∀ x ∈ frontier U, x ∉ Ψ '' B0 → x ∉ W₁)
    (hvan : ∀ β : MultiIndex n, β.length ≤ k - 1 →
      Tendsto (fun m => eLpNorm (iterDeriv (w m) β) p (traceSurfaceMeasure U)) atTop (nhds 0))
    {α : MultiIndex n} (hα : α.length ≤ k - 1) :
    Tendsto (fun m => eLpNorm (fun y => iterDeriv (fun z => w m (Ψ z)) α y) p
      ((traceHyperplaneMeasure i).restrict B0)) atTop (nhds 0) := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hαk : α.length ≤ k := by omega
  -- ── 链式法则（a.e. 于 B0）──
  have hch : ∀ m, iterDeriv (fun y => w m (Ψ y)) α
      =ᵐ[((traceHyperplaneMeasure i).restrict B0)]
      fun y => ((CompTermK.iterTerm α).map (fun t =>
        iterDeriv (w m) t.beta (Ψ y) * CompTermK.phiProd Ψ t.gammas y)).sum := by
    intro m
    filter_upwards [ae_restrict_mem D.B0_compact.measurableSet] with y hy
    exact ext_iterDeriv_comp_eq_sum_chart hW₂ hΨ (hw m) hαk (hB0W₂ hy)
  -- ── 各阶导数的可测性与支集 ──
  have hβmeas : ∀ m (β : MultiIndex n), β.length ≤ k → Measurable (iterDeriv (w m) β) := by
    intro m β hβ
    exact (contDiff_iterDeriv_fin (hw m) β 0 (by omega)).continuous.measurable
  have hβsupp : ∀ m (β : MultiIndex n), β.length ≤ k →
      ∀ x ∈ frontier U, x ∉ Ψ '' B0 → iterDeriv (w m) β x = 0 := by
    intro m β hβ x hx hxn
    exact image_eq_zero_of_notMem_tsupport (fun hc => hWb x hx hxn (hsuppW m β hβ hc))
  have hKtop : ENNReal.ofReal c⁻¹ ^ (1 / p.toReal) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  -- ── 上界函数 ──
  set S : ℕ → ℝ≥0∞ := fun m => ((CompTermK.iterTerm α).map (fun t =>
    ENNReal.ofReal (M ^ t.gammas.length)
      * (ENNReal.ofReal c⁻¹ ^ (1 / p.toReal)
          * eLpNorm (iterDeriv (w m) t.beta) p (traceSurfaceMeasure U)))).sum with hS
  have hS0 : Tendsto S atTop (nhds 0) := by
    have hgen : ∀ (L : List (CompTermK n)),
        (∀ t ∈ L, t ∈ CompTermK.iterTerm α) →
        Tendsto (fun m => (L.map (fun t => ENNReal.ofReal (M ^ t.gammas.length)
          * (ENNReal.ofReal c⁻¹ ^ (1 / p.toReal)
              * eLpNorm (iterDeriv (w m) t.beta) p (traceSurfaceMeasure U)))).sum)
          atTop (nhds 0) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons t L ih =>
          intro hmem
          have hβle : t.beta.length ≤ k - 1 := by
            have hOK := (iterTerm_termOK (α := α) (t := t) (hmem t (by simp))).1
            omega
          have htail : Tendsto (fun m => (L.map (fun t => ENNReal.ofReal (M ^ t.gammas.length)
              * (ENNReal.ofReal c⁻¹ ^ (1 / p.toReal)
                  * eLpNorm (iterDeriv (w m) t.beta) p (traceSurfaceMeasure U)))).sum)
              atTop (nhds 0) := ih (fun t ht => hmem t (by simp [ht]))
          have hhead : Tendsto (fun m => ENNReal.ofReal (M ^ t.gammas.length)
              * (ENNReal.ofReal c⁻¹ ^ (1 / p.toReal)
                  * eLpNorm (iterDeriv (w m) t.beta) p (traceSurfaceMeasure U)))
              atTop (nhds 0) := by
            have hc0 := hvan t.beta hβle
            have hcon : ENNReal.ofReal (M ^ t.gammas.length)
                * ENNReal.ofReal c⁻¹ ^ (1 / p.toReal) < ⊤ :=
              ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKtop
            have h := tendsto_const_mul_zero hcon hc0
            refine h.congr' (Filter.Eventually.of_forall (fun m => ?_))
            rw [mul_assoc]
          simpa only [List.map_cons, List.sum_cons, add_zero] using hhead.add htail
    exact hgen _ (fun t ht => ht)
  have hbnd : ∀ m, eLpNorm (fun y => iterDeriv (fun z => w m (Ψ z)) α y) p
      ((traceHyperplaneMeasure i).restrict B0) ≤ S m := by
    intro m
    rw [eLpNorm_congr_ae (hch m)]
    have hgen : ∀ (L : List (CompTermK n)),
        (∀ t ∈ L, t ∈ CompTermK.iterTerm α) →
        eLpNorm (fun y => (L.map (fun t =>
          iterDeriv (w m) t.beta (Ψ y) * CompTermK.phiProd Ψ t.gammas y)).sum) p
          ((traceHyperplaneMeasure i).restrict B0)
        ≤ (L.map (fun t => ENNReal.ofReal (M ^ t.gammas.length)
            * (ENNReal.ofReal c⁻¹ ^ (1 / p.toReal)
                * eLpNorm (iterDeriv (w m) t.beta) p (traceSurfaceMeasure U)))).sum := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons t L ih =>
          intro hmem
          have hterm : eLpNorm (fun y => iterDeriv (w m) t.beta (Ψ y)
              * CompTermK.phiProd Ψ t.gammas y) p ((traceHyperplaneMeasure i).restrict B0)
              ≤ ENNReal.ofReal (M ^ t.gammas.length)
                * (ENNReal.ofReal c⁻¹ ^ (1 / p.toReal)
                    * eLpNorm (iterDeriv (w m) t.beta) p (traceSurfaceMeasure U)) :=
            eLpNorm_term_le_meas D hp0 hptop hc hcl hB0W₂ hφm hM0 hM
              (hβmeas m) (hβsupp m)
              ((iterTerm_termOK (α := α) (t := t) (hmem t (by simp))).mono hαk)
          have htail := ih (fun s hs => hmem s (by simp [hs]))
          have hsum := eLpNorm_add_le (μ := (traceHyperplaneMeasure i).restrict B0) hp1
            (f := fun y => iterDeriv (w m) t.beta (Ψ y) * CompTermK.phiProd Ψ t.gammas y)
            (g := fun y => (L.map (fun t => iterDeriv (w m) t.beta (Ψ y)
              * CompTermK.phiProd Ψ t.gammas y)).sum)
          rw [List.map_cons, List.sum_cons]
          exact hsum.trans (add_le_add hterm htail)
    exact hgen _ (fun t ht => ht)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS0
    (fun _ => bot_le) hbnd

/-- **去掉 `f` 几乎处处为零的部分不改变 `L^p` 半范数**（a.e. 版本）。 -/
theorem eLpNorm_restrict_eq_of_ae_eq_zero {p : ℝ≥0∞} {μ : Measure (traceRn n)}
    {s t : Set (traceRn n)} (hst : s ⊆ t) (hsm : MeasurableSet s) (htm : MeasurableSet t)
    {f : traceRn n → ℝ} (hzero : f =ᵐ[μ.restrict (t \ s)] 0) :
    eLpNorm f p (μ.restrict t) = eLpNorm f p (μ.restrict s) := by
  have hz : ∀ᵐ x ∂μ, x ∈ t \ s → f x = 0 := (ae_restrict_iff' (htm.diff hsm)).1 hzero
  have hae : f =ᵐ[μ.restrict t] s.indicator f := by
    rw [Filter.EventuallyEq, ae_restrict_iff' htm]
    filter_upwards [hz] with x hx hxt
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs]
    · rw [Set.indicator_of_notMem hxs, hx ⟨hxt, hxs⟩]
  calc eLpNorm f p (μ.restrict t) = eLpNorm (s.indicator f) p (μ.restrict t) :=
        eLpNorm_congr_ae hae
    _ = eLpNorm f p ((μ.restrict t).restrict s) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hsm.nullMeasurableSet
    _ = eLpNorm f p (μ.restrict s) := by
        rw [Measure.restrict_restrict hsm, Set.inter_eq_left.mpr hst]

/-! ## 七、边界片推前序列的射流收敛（`eq:ch05-证明-vim收敛`） -/

/-- **推前序列的射流在 `L^p(ℝⁿ₊)` 中收敛**（`eq:ch05-证明-vim收敛`，第 436–441 行）。

设 `ψ_m := (ζ u_m)∘Ψ_i`（`u_m` 是 `u` 的 `C^∞` 逼近列），`V` 是 `v_i` 的全空间代表元
（`V = (ζu)∘Ψ_i` 于 `B_i⁺`、`tsupport V ⊆ B(0,r_i)`）。则对 `|γ| ≤ k`，
`D^γψ_m → cbJet V γ` 于 `L^p(ℝⁿ₊)`。

证明：`S05o` 的 `tendsto_iterDeriv_comp_pushforward` 给出 `B_i⁺` 上的收敛
（极限是推前载体的射流），把极限换成 `cbJet V γ`（同一弱导数在开集上 a.e. 唯一），
再利用「`D^γψ_m - cbJet V γ` 在 `B_i⁺` 之外 a.e. 为零」把 `L^p(B_i⁺)` 换回 `L^p(ℝⁿ₊)`。 -/
theorem pushforward_jet_tendsto [NeZero n] {k : ℕ} (hk : 1 ≤ k)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) {x : EuclideanSpace ℝ (Fin n)}
    (C : ExtCkChart (n := n) k U x) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k U u)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hζc : HasCompactSupport ζ) (hζs : tsupport ζ ⊆ C.W)
    {uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (huₘ : ∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (uₘ m))
    (hconv : ∀ α : MultiIndex n, α.length ≤ k → ∃ g, HasWeakDerivMulti u α g ∧
      Tendsto (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p
        (volume.restrict U)) atTop (nhds 0))
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hVH : MemWkpOn p k (traceHalfSpaceAt (lastCoord (n := n))) V)
    (hVball : tsupport V ⊆ Metric.ball 0 C.r)
    (hVeq : ∀ y ∈ C.ballPlus, V y = ζ (C.invFun y) * u (C.invFun y)) :
    ∀ γ : MultiIndex n, γ.length ≤ k →
      Tendsto (fun m => eLpNorm (fun y =>
        iterDeriv (fun y => ζ (C.invFun y) * uₘ m (C.invFun y)) γ y - cbJet hVH γ y) p
        (volume.restrict (traceHalfSpaceAt (lastCoord (n := n))))) atTop (nhds 0) := by
  classical
  intro γ hγ
  have huloc : extMemWkpOnLoc p k U u := extMemWkpOnLoc.of_memWkpOn hu
  -- ── 推前载体 ──
  obtain ⟨Mcomp, -, hMle⟩ := C.exists_comp_pushforward (x := x) hk hUo hUb hC1 hp1 hp
  obtain ⟨-, hθ, -⟩ := hMle (u := u) huloc hζ hζc
  -- ── `u_m` 的射流收敛（把 `g` 换成 `(extWkpJetOf huloc).jet`）──
  have hconvJ : ∀ α : MultiIndex n, α.length ≤ k →
      Tendsto (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x
        - (extWkpJetOf huloc).jet α x) p (volume.restrict U)) atTop (nhds 0) := by
    intro α hα
    obtain ⟨g, hg, htend⟩ := hconv α hα
    have hga : g =ᵐ[volume.restrict U] cbJet hu α :=
      ae_restrict_of_ae (hg.ae_eq (cbJet_spec hu hα))
    have hjetU : (extWkpJetOf huloc).jet α =ᵐ[volume.restrict U] cbJet hu α := by
      have h1 : (extWkpJetOf huloc).jet α
          =ᵐ[volume.restrict U] (extWkpJetOfMemWkp hu).jet α :=
        ExtWkpJet.eq_jet hUo hp1 (extWkpJetOf huloc) (extWkpJetOfMemWkp hu) α hα
      have h2 : (extWkpJetOfMemWkp hu).jet α = Classical.choose (hu α hα) := by
        rw [extWkpJetOfMemWkp]
        exact dite_eq_left hα
      refine h1.trans ?_
      rw [h2]
      exact ae_restrict_of_ae
        ((cbJet_spec hu hα).ae_eq (Classical.choose_spec (hu α hα)).1).symm
    have hEq : ∀ m, eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p
        (volume.restrict U)
        = eLpNorm (fun x => iterDeriv (uₘ m) α x - (extWkpJetOf huloc).jet α x) p
          (volume.restrict U) := by
      intro m
      refine eLpNorm_congr_ae ?_
      filter_upwards [hga, hjetU] with y h1 h2
      rw [h1, h2]
    exact htend.congr hEq
  -- ── `S05o`：`B_i⁺` 上的射流收敛 ──
  have hS : Tendsto (fun m => eLpNorm (fun y =>
      iterDeriv (fun y => ζ (C.invFun y) * uₘ m (C.invFun y)) γ y
        - (extWkpJetOf hθ).jet γ y) p (volume.restrict C.ballPlus)) atTop (nhds 0) :=
    tendsto_iterDeriv_comp_pushforward hk hUo hUb hC1 C hp1 hp hζ hζc
      (extWkpJetOf huloc) hθ (fun m => (huₘ m).of_le (by simp)) hconvJ γ hγ
  -- ── 把极限换成 `cbJet V γ` ──
  have hjet : (extWkpJetOf hθ).jet γ =ᵐ[volume.restrict C.ballPlus] cbJet hVH γ := by
    have hfun : (fun y => ζ (C.invFun y) * u (C.invFun y))
        =ᵐ[volume.restrict C.ballPlus] V := by
      filter_upwards [ae_restrict_mem C.open_ballPlus.measurableSet] with y hy
      exact (hVeq y hy).symm
    obtain ⟨g₂, hg₂ae, hg₂⟩ := extHasWeakDerivMultiOn.congrOn C.open_ballPlus hfun
      (EventuallyEq.refl _ _) ((extWkpJetOf hθ).toMultiOn γ hγ)
    have hVU : extHasWeakDerivMultiOn V γ (cbJet hVH γ) C.ballPlus :=
      (extHasWeakDerivMultiOn.of_hasWeakDerivMulti (cbJet_spec hVH hγ)).mono
        (Set.subset_univ _)
    have hmemB : MemLp (cbJet hVH γ) p (volume.restrict C.ballPlus) :=
      (cbJet_memLp hVH hγ).mono_measure
        (Measure.restrict_mono (Set.inter_subset_right) le_rfl)
    have hLI2 : LocallyIntegrableOn (cbJet hVH γ) C.ballPlus :=
      ext_locallyIntegrableOn_of_memLp hmemB hp1
    have hLI3 : LocallyIntegrableOn g₂ C.ballPlus :=
      ext_locallyIntegrableOn_of_memLp
        (MemLp.ae_eq hg₂ae.symm (extWkpJetOf_memLp hθ γ)) hp1
    have huniq := extHasWeakDerivMultiOn.ae_eq_restrict C.open_ballPlus hg₂ hVU hLI3 hLI2
    exact hg₂ae.symm.trans huniq
  have hS' : Tendsto (fun m => eLpNorm (fun y =>
      iterDeriv (fun y => ζ (C.invFun y) * uₘ m (C.invFun y)) γ y
        - cbJet hVH γ y) p (volume.restrict C.ballPlus)) atTop (nhds 0) := by
    refine hS.congr (fun m => eLpNorm_congr_ae ?_)
    filter_upwards [hjet] with y hy
    rw [hy]
  -- ── 度量升级：差在 `B_i⁺` 外 a.e. 为零 ──
  have hHm : MeasurableSet (traceHalfSpaceAt (lastCoord (n := n))) :=
    (isOpen_traceHalfSpaceAt (lastCoord (n := n))).measurableSet
  have hzero : ∀ m, (fun y => iterDeriv (fun y => ζ (C.invFun y) * uₘ m (C.invFun y)) γ y
        - cbJet hVH γ y)
      =ᵐ[volume.restrict (traceHalfSpaceAt (lastCoord (n := n)) \ C.ballPlus)] 0 := by
    intro m
    have hsub : traceHalfSpaceAt (lastCoord (n := n)) \ C.ballPlus
        ⊆ (Metric.ball 0 C.r)ᶜ := by
      intro y hy
      exact fun hb => hy.2 ⟨hb, hy.1⟩
    have hψ0 : ∀ y ∈ (Metric.ball 0 C.r)ᶜ,
        iterDeriv (fun y => ζ (C.invFun y) * uₘ m (C.invFun y)) γ y = 0 := by
      intro y hy
      exact iterDeriv_eq_zero_of_eq_zero_on_open
        (u := fun y => ζ (C.invFun y) * uₘ m (C.invFun y))
        (isClosed_tsupport _).isOpen_compl
        (fun x hx => image_eq_zero_of_notMem_tsupport
          (f := fun y => ζ (C.invFun y) * uₘ m (C.invFun y)) hx) γ y
        (fun hc => hy (C.tsupport_pushforward_subset_ball (u := uₘ m) hζc hζs hc))
    have hV0 : cbJet hVH γ =ᵐ[volume.restrict (tsupport V)ᶜ] 0 :=
      cbJet_ae_eq_zero_sdiff_tsupport hVH hγ
    have hV0' : cbJet hVH γ =ᵐ[volume.restrict ((Metric.ball 0 C.r)ᶜ)] 0 :=
      ae_mono (Measure.restrict_mono (Set.compl_subset_compl.mpr hVball) le_rfl) hV0
    have hV' : ∀ᵐ y ∂volume, y ∈ (Metric.ball 0 C.r)ᶜ → cbJet hVH γ y = 0 :=
      (ae_restrict_iff' Metric.isOpen_ball.measurableSet.compl).1 hV0'
    refine (ae_restrict_iff' (hHm.diff C.open_ballPlus.measurableSet)).2 ?_
    filter_upwards [hV'] with y hy hyT
    have hyb : y ∈ (Metric.ball 0 C.r)ᶜ := hsub hyT
    rw [hψ0 y hyb, hy hyb]
    simp
  have hfun : (fun m => eLpNorm (fun y => iterDeriv (fun y => ζ (C.invFun y)
        * uₘ m (C.invFun y)) γ y - cbJet hVH γ y) p
        (volume.restrict (traceHalfSpaceAt (lastCoord (n := n)))))
      = fun m => eLpNorm (fun y => iterDeriv (fun y => ζ (C.invFun y)
        * uₘ m (C.invFun y)) γ y - cbJet hVH γ y) p (volume.restrict C.ballPlus) := by
    funext m
    exact eLpNorm_restrict_eq_of_ae_eq_zero (Set.inter_subset_right) C.open_ballPlus.measurableSet
      hHm (hzero m)
  rw [hfun]
  exact hS'

/-- **边界片推前序列的边界迹趋于零**（`eq:ch05-证明-vim零阶`、`eq:ch05-证明-vim高阶`、
`eq:ch05-证明-vim迹零`，第 443–475 行）。

设 `ψ_m := (ζ u_m)∘Ψ_i`，`B_i⁰ := B(0,r_i) ∩ {y_t = 0}`。若 `u_m` 的各阶边界迹
`D^βu_m|_{∂U} → 0`（`|β| ≤ k-1`），则 `ψ_m` 的各阶边界迹 `D^isψ_m|_{y_t=0} → 0`
于 `L^p`（`|is| ≤ k-1`）。

证明：`S05j` 给出 `D^β(ζ u_m)|_{∂U} → 0`（`eq:ch05-证明-vim迹`）；
`S05h` 的面积公式换算与边界链式法则给出 `D^isψ_m → 0` 于 `L^p(B_i⁰)`
（`tendsto_eLpNorm_iterDeriv_comp_chart`）；最后 `ψ_m` 的支集含于 `B(0,r_i)`，
故在 `B_i⁰` 之外其迹逐点为零。 -/
theorem pushforward_trace_vanishing [NeZero n] {k : ℕ} (hk : 1 ≤ k)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) {x : EuclideanSpace ℝ (Fin n)}
    (C : ExtCkChart (n := n) k U x) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hζc : HasCompactSupport ζ) (hζs : tsupport ζ ⊆ C.W)
    {uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (huₘ : ∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (uₘ m))
    (hvan : ∀ β : MultiIndex n, β.length ≤ k - 1 →
      Tendsto (fun m => eLpNorm (iterDeriv (uₘ m) β) p
        (traceSurfaceMeasure U)) atTop (nhds 0))
    (D : SurfaceAreaFormula U (lastCoord (n := n)) C.invFun
      (Metric.ball 0 C.r ∩ {y : traceRn n | y (lastCoord (n := n)) = 0})) :
    ∀ is : MultiIndex n, is.length ≤ k - 1 →
      Tendsto (fun m => eLpNorm (iterDeriv (fun y => ζ (C.invFun y) * uₘ m (C.invFun y)) is) p
        (traceHyperplaneMeasure (lastCoord (n := n)))) atTop (nhds 0) := by
  classical
  set B0 : Set (traceRn n) :=
    Metric.ball 0 C.r ∩ {y : traceRn n | y (lastCoord (n := n)) = 0} with hB0def
  have hHm : MeasurableSet (traceHyperplaneAt (lastCoord (n := n))) :=
    measurableSet_traceHyperplaneAt _
  have hB0m : MeasurableSet B0 := by
    rw [hB0def]
    exact (Metric.isOpen_ball.measurableSet).inter
      (measurableSet_traceHyperplaneAt (lastCoord (n := n)))
  have hB0H : B0 ⊆ traceHyperplaneAt (lastCoord (n := n)) := by
    rw [hB0def]
    exact Set.inter_subset_right
  have hB0ball : B0 ⊆ Metric.ball 0 C.r := by
    rw [hB0def]
    exact Set.inter_subset_left
  -- 导数界 `M`
  obtain ⟨M, hM0, hM⟩ := ExtCkChart.exists_deriv_bound_on_compact (n := n) C.contDiff_invFun
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) C.r)
    ⟨0, Metric.mem_closedBall_self (le_of_lt C.r_pos)⟩
  -- `J_i` 的正下界
  obtain ⟨c, hc0, hcl⟩ := D.exists_lower
  -- 链式法则的可测性输入
  have hφm : ∀ gs : List (MultiIndex n × Fin n), (∀ q ∈ gs, q.1.length ≤ k) →
      AEStronglyMeasurable (fun y => CompTermK.phiProd C.invFun gs y)
        ((traceHyperplaneMeasure (lastCoord (n := n))).restrict
          (Metric.ball 0 C.r ∩ {y : traceRn n | y (lastCoord (n := n)) = 0})) :=
    fun gs hgs => (continuous_phiProd C.contDiff_invFun hgs).aestronglyMeasurable
  -- `w_m = ζ·u_m` 的各阶边界迹趋于零（`S05j` 的 `eq:ch05-证明-vim迹`）
  have hvanζ : ∀ β : MultiIndex n, β.length ≤ k - 1 →
      Tendsto (fun m => eLpNorm (iterDeriv (fun x => ζ x * uₘ m x) β) p
        (traceSurfaceMeasure U)) atTop (nhds 0) :=
    fun β hβ => tendsto_eLpNorm_iterDeriv_mul_cutoff hp1 hζ hζc huₘ hvan hβ
  intro is his
  -- ── 在 `B_i⁰` 上趋于零 ──
  have hb0 := tendsto_eLpNorm_iterDeriv_comp_chart (D := D) hp1 hp hc0 hcl
    Metric.isOpen_ball (Set.inter_subset_left) (C.contDiff_invFun.contDiffOn) hφm hM0
    (fun γ h1 h2 l y hy => hM γ h1 h2 l y (Metric.ball_subset_closedBall hy))
    (fun m => (hζ.of_le (by simp)).mul ((huₘ m).of_le (by simp)))
    (fun m β hβ => (tsupport_iterDeriv_subset β).trans (tsupport_mul_subset_left.trans hζs))
    (fun y hy hyW => by
      intro hyCW
      have hyB : C.toFun y ∈ Metric.ball 0 C.r ∩
          {y : traceRn n | y (lastCoord (n := n)) = 0} := by
        have h : C.toFun y ∈ C.toFun '' (frontier U ∩ C.W) := ⟨y, ⟨hy, hyCW⟩, rfl⟩
        rwa [C.image_front] at h
      exact hyW ⟨C.toFun y, hyB, C.left_inv y⟩)
    hvanζ his
  -- ── 换回整个超平面 ──
  have hEq : ∀ m, eLpNorm (iterDeriv (fun y => ζ (C.invFun y) * uₘ m (C.invFun y)) is) p
      (traceHyperplaneMeasure (lastCoord (n := n)))
      = eLpNorm (iterDeriv (fun y => ζ (C.invFun y) * uₘ m (C.invFun y)) is) p
        ((traceHyperplaneMeasure (lastCoord (n := n))).restrict
          (Metric.ball 0 C.r ∩ {y : traceRn n | y (lastCoord (n := n)) = 0})) := by
    intro m
    have hzero : ∀ y ∈ traceHyperplaneAt (lastCoord (n := n)), y ∉ B0 →
        iterDeriv (fun y => ζ (C.invFun y) * uₘ m (C.invFun y)) is y = 0 := by
      intro y hy hyB
      have hyball : y ∉ Metric.ball 0 C.r := fun hb => hyB ⟨hb, hy⟩
      refine iterDeriv_eq_zero_of_eq_zero_on_open
        (u := fun y => ζ (C.invFun y) * uₘ m (C.invFun y))
        (isClosed_tsupport (f := fun y => ζ (C.invFun y) * uₘ m (C.invFun y))).isOpen_compl
        (fun z hz => ?_) is y ?_
      · exact image_eq_zero_of_notMem_tsupport
          (f := fun y => ζ (C.invFun y) * uₘ m (C.invFun y)) hz
      · exact fun hc => hyball (C.tsupport_pushforward_subset_ball (u := uₘ m) hζc hζs hc)
    have h1 := eLpNorm_restrict_eq_of_eq_zero (p := p)
      (μ := traceHyperplaneMeasure (lastCoord (n := n)))
      (s := B0) (t := traceHyperplaneAt (lastCoord (n := n))) hB0H hB0m hHm hzero
    have hHH : (traceHyperplaneMeasure (lastCoord (n := n))).restrict
        (traceHyperplaneAt (lastCoord (n := n))) = traceHyperplaneMeasure (lastCoord (n := n)) := by
      rw [traceHyperplaneMeasure, Measure.restrict_restrict hHm, Set.inter_self]
    rw [hHH] at h1
    exact h1
  rw [show (fun m => eLpNorm (iterDeriv (fun y => ζ (C.invFun y) * uₘ m (C.invFun y)) is) p
      (traceHyperplaneMeasure (lastCoord (n := n))))
      = fun m => eLpNorm (iterDeriv (fun y => ζ (C.invFun y) * uₘ m (C.invFun y)) is) p
        ((traceHyperplaneMeasure (lastCoord (n := n))).restrict
          (Metric.ball 0 C.r ∩ {y : traceRn n | y (lastCoord (n := n)) = 0})) from
    funext hEq]
  exact hb0

end LeanProject.PDE
