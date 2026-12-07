import MathNote.PDE.Ch05.S05q_Closed
import MathNote.PDE.Trace.TraceKernel

/-!
# 第 5 章 §5.5：Step 5 的局部化与 `W^{k,p}_0(U) = ker T_k`

对应 LaTeX：`contents/Chapter-05/section-05.tex`

本文件完成 §5.5 的最后拼接。`S05q_Closed.lean` 已打通 Step 5 的全部分析链
（`T_k u = 0` ⟹ 光滑逼近列的边界迹趋于零 ⟹ 推前序列的射流收敛与边界迹趋于零
⟹ `T_k⁺ v_i = 0`），`S05p_Done.lean` 已证 Step 8 的三步拼接
（`memWkp0On_of_boundary_pieces`），本文件把两者接起来：

1. **边界片的全空间代表元**（Step 5 第 406、481–485 行）：
   `ExtCkChart.exists_piece_representative` —— 把 `(ζ_i u)∘Ψ_i` 换成它在全空间的一个
   `W^{k,p}` 代表元 `V_i`：紧支撑、支集含于 `B(0,r_i)`、在 `B_i⁺` 上等于 `(ζ_i u)∘Ψ_i`、
   且属于 `X_k`（`MemXm`）。支集控制是 Step 8 的截断所需（`NOTES_ISSUES` 第 8 条）；
2. **推前保持全空间 `W^{k,p}`**：`ExtCkChart.memWkpOn_ballPlus_pushforward`；
3. **Step 5 + Step 7 + Step 8(a)**：`ExtCkChart.memWkp0On_ballPlus_of_traceZero` ——
   由 `D^βu_m|_{∂U} → 0`（`|β| ≤ k-1`）与 `S05q` 的判据得 `T_k⁺ V_i = 0`，
   由 Step 7（`memWkp0On_indicator_of_traceZero_gen`）得零延拓属于 `W^{k,p}_0(ℝⁿ₊)`，
   回到 `V_i` 自身，再用 Step 8(a)（`memWkp0On_ballPlus_of_memWkp0On_halfSpace`）
   收紧到 `W^{k,p}_0(B_i⁺)`；
4. **最终拼接**：`memWkp0On_of_traceOperator_eq_zero` —— (iii)⊇，即
   `eq:ch05-一般零迹-核` 的 `⇐` 方向；与已证的 (iii)⊆ 合起来得到
   `memWkp0On_iff_traceOperator_eq_zero`，即 `W^{k,p}_0(U) = ker T_k`。

## 关于 `SurfaceAreaFormula`

Step 5 把「`D^β u_m|_{∂U} → 0`（曲面测度 `σ = ℋ^{n-1}⌊∂U`）」搬到平坦超平面
`{y_t = 0}` 上时，用到笔记 Step 2 的**曲面 Jacobi 因子与面积公式**
（`eq:ch05-证明-曲面Jacobi`，第 136–142 行）。笔记此处**只引用、不证明**；Mathlib v4.36
只有线性情形的 Hausdorff 面积公式，故按 `FIDELITY.md` 第三节的白名单，它作为**显式命名
假设** `SurfaceAreaFormula`（`S05h_KderTrace.lean`）引入，并在定理里显式列出（`hArea`）。
这是本文件相对笔记唯一多出的输入。

## 载体说明

Lean 的 `MemWkpOn` / `MemWkp0On` 用**全空间**弱导数定义，而笔记的
`W^{k,p}(U)` 只约束 `U` 上的行为。边界片 `(ζ_i u)∘Ψ_i` 在 `{y_t < 0}` 一侧的取值是
`u` 在 `U` 之外的取值（无意义），故它不可直接作为全空间 `W^{k,p}` 函数。本文件因此先取
`u` 的全空间 `W^{k,p}` 延拓 `ũ`（Evans §5.4 扩张定理），对 `ũ` 完成全部推理，最后用
「`MemWkp0On` 对开集上逐点相等不变」（`MemWkp0On.of_eqOn`）回到 `u`。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal Pointwise

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、边界片的全空间代表元（带支集控制） -/

namespace ExtCkChart

/-- **边界片函数的全空间代表元**（Step 5 第 406、481–485 行）。

设 `w ∈ W^{k,p}(U)`、`ζ ∈ C_c^∞` 且 `tsupport ζ ⊆ W_i`。则存在 `V`：

* `V ∈ W^{k,p}(ℝⁿ)`（全空间载体）；
* `V` 紧支撑，且 `tsupport V ⊆ B(0,r_i)`（笔记 Step 8 的「`spt v_i` 与球面片有正距离」）；
* `V = (ζw)∘Ψ_i` 于 `B_i⁺`（那里 `ũ = w`）；
* `V ∈ X_k`（`MemXm`，即 `X_k := \overline{C^k_c(\overline{ℝⁿ₊})}^{W^{k,p}(ℝⁿ₊)}` 的载体）。

证明（与 `S05m_Push.exists_global_pushforward` 同一构造，外加支集结论）：
Evans §5.4 的扩张定理给出 `ũ`（`ũ = w` 于 `U`、`ũ ∈ W^{k,p}(ℝⁿ)`）；
`ζũ` 紧支撑，过载体桥与拉平卡的推前得到 `V = (ζũ)∘Ψ_i` 在球上的局部载体，
再用载体桥升回全空间；`V` 的全空间 `C_c^∞(ℝⁿ)` 逼近列即 `X_k` 的 admissible 序列。 -/
theorem exists_piece_representative [NeZero n] {k : ℕ} (hk : 1 ≤ k)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hCk : IsCkBoundary U k) {x : EuclideanSpace ℝ (Fin n)}
    (C : ExtCkChart (n := n) k U x) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemWkpOn p k U w)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hζc : HasCompactSupport ζ) (hζs : tsupport ζ ⊆ C.W) :
    ∃ (V : EuclideanSpace ℝ (Fin n) → ℝ) (hV : MemWkpOn p k Set.univ V),
      HasCompactSupport V ∧ tsupport V ⊆ Metric.ball 0 C.r ∧
        (∀ y ∈ C.ballPlus, V y = ζ (C.invFun y) * w (C.invFun y)) ∧
        MemXm p k (lastCoord (n := n)) V := by
  classical
  -- ── 定量延拓 `ũ`（`ũ = w` 于 `U`，全空间载体）──
  have hwloc : extMemWkpOnLoc p k U w := extMemWkpOnLoc.of_memWkpOn hw
  obtain ⟨_, _, hext⟩ := extension_exists_norm_gen (n := n) hUo hUb hk hCk hp1 hp
  obtain ⟨ũ, hũ, hũeq, -⟩ := hext w hwloc
  -- ── `ζũ` 紧支撑，升为全空间 `MemWkpOn` ──
  have hζũ : extMemWkpOnLoc p k Set.univ (fun x => ζ x * ũ x) :=
    extMemWkpOnLoc_mul_cutoff' hp1 hũ hζ hζc
  have hcζũ : HasCompactSupport (fun x => ζ x * ũ x) := hζc.mul_right
  obtain ⟨_, _, hglob, -⟩ :=
    hζũ.exists_memWkpOn_norm_of_hasCompactSupport isOpen_univ hp1 hcζũ (Set.subset_univ _)
  have hglobW : MemWkpOn p k C.W (fun x => ζ x * ũ x) :=
    hglob.mono_set (Set.subset_univ C.W)
  -- ── 沿卡推前到球上 ──
  obtain ⟨_, _, hcomp⟩ := C.exists_comp_memWkp_symm (n := n) hk hp1 hp
  obtain ⟨hball, -⟩ := hcomp (fun x => ζ x * ũ x) hglobW
  -- ── 支集：只在 `Φ '' tsupport ζ ⊆ B(0,r_i)` 内非零 ──
  set V : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y => ζ (C.invFun y) * ũ (C.invFun y) with hVdef
  have hVc : HasCompactSupport V := C.hasCompactSupport_pushforward (u := ũ) hζc
  have hVs : tsupport V ⊆ Metric.ball 0 C.r :=
    C.tsupport_pushforward_subset_ball (u := ũ) hζc hζs
  -- ── 升回全空间 ──
  obtain ⟨_, _, hVglob, -⟩ :=
    hball.exists_memWkpOn_norm_of_hasCompactSupport Metric.isOpen_ball hp1 hVc hVs
  -- ── `V = (ζw)∘Ψ_i` 于 `B_i⁺` ──
  have hVeq : ∀ y ∈ C.ballPlus, V y = ζ (C.invFun y) * w (C.invFun y) := by
    intro y hy
    have hy' : y ∈ C.toFun '' (U ∩ C.W) := by rw [C.image_inter]; exact hy
    obtain ⟨z, hz, hzy⟩ := hy'
    have hzy' : C.invFun y = z := by rw [← hzy, C.left_inv z]
    simp only [hVdef, hzy']
    rw [hũeq hz.1]
  -- ── `V ∈ X_k`：全空间 `C_c^∞(ℝⁿ)` 逼近 ──
  have hVH : MemWkpOn p k (traceHalfSpaceAt (lastCoord (n := n))) V :=
    hVglob.mono_set (Set.subset_univ _)
  have hVli : LocallyIntegrable V volume := by
    obtain ⟨g0, hg0, h0⟩ := hVglob [] (Nat.zero_le k)
    rw [show g0 = V from hg0, Measure.restrict_univ] at h0
    exact h0.locallyIntegrable hp1
  have hVmem : ∀ (α : MultiIndex n), α.length ≤ k → ∀ g,
      HasWeakDerivMulti V α g → MemLp g p volume := by
    intro α hα g hg
    obtain ⟨g', hg', hmem⟩ := hVglob α hα
    rw [Measure.restrict_univ] at hmem
    exact MemLp.ae_eq (HasWeakDerivMulti.ae_eq hg' hg) hmem
  obtain ⟨φ, hφtest, -, hφconv⟩ :=
    exists_testFunction_approx_of_hasCompactSupport_subset (p := p) hp1 hp (k := k)
      (Ω := Set.univ) (W := Set.univ) isOpen_univ isOpen_univ hVc (Set.subset_univ _)
      (Set.subset_univ _) hVli hVglob hVmem
  have hadm : XmAdmissible p k (lastCoord (n := n)) V φ := by
    refine ⟨fun j => ⟨(hφtest j).1, (hφtest j).2.1⟩, ?_⟩
    intro is his
    obtain ⟨g, hg, htend⟩ := hφconv is his
    refine ⟨g, hg, ?_⟩
    have htend' : Tendsto (fun m => eLpNorm (fun x => iterDeriv (φ m) is x - g x) p
        (volume.restrict Set.univ)) atTop (nhds 0) := htend
    rw [Measure.restrict_univ] at htend'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend'
      (fun m => bot_le)
      (fun m => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hXm : MemXm p k (lastCoord (n := n)) V := ⟨hVH, ⟨φ, hadm⟩⟩
  exact ⟨V, hVglob, hVc, hVs, hVeq, hXm⟩

/-- **全空间 `W^{k,p}` 函数的推前仍属全空间 `W^{k,p}`**。

设 `w ∈ W^{k,p}(ℝⁿ)`（全空间载体）、`ζ ∈ C_c^∞`、`tsupport ζ ⊆ W_i`。则
`(ζw)∘Ψ_i ∈ W^{k,p}(B_i⁺)`（全空间载体）。

证明：`ζw ∈ W^{k,p}(ℝⁿ)`（`MemWkpOn.mul_cutoff`）；限制到 `W_i` 后用拉平卡的推前
（`exists_comp_memWkp_symm`）得到球上的局部载体；`(ζw)∘Ψ_i` 紧支撑且支集含于
`B(0,r_i)`（`tsupport_pushforward_subset_ball`，`NOTES_ISSUES` 第 8 条所述），
故过载体桥升回全空间，再限制到 `B_i⁺`。 -/
theorem memWkpOn_ballPlus_pushforward [NeZero n] {k : ℕ} (hk : 1 ≤ k)
    {U : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (C : ExtCkChart (n := n) k U x) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemWkpOn p k Set.univ w)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hζc : HasCompactSupport ζ) (hζs : tsupport ζ ⊆ C.W) :
    MemWkpOn p k C.ballPlus (fun y => ζ (C.invFun y) * w (C.invFun y)) := by
  classical
  have hglob : MemWkpOn p k Set.univ (fun x => ζ x * w x) :=
    MemWkpOn.mul_cutoff (p := p) hp1 hk hw hζ hζc
  have hW : MemWkpOn p k C.W (fun x => ζ x * w x) := hglob.mono_set (Set.subset_univ C.W)
  obtain ⟨_, _, hcomp⟩ := C.exists_comp_memWkp_symm (n := n) hk hp1 hp
  obtain ⟨hball, -⟩ := hcomp (fun x => ζ x * w x) hW
  have hc : HasCompactSupport (fun y => ζ (C.invFun y) * w (C.invFun y)) :=
    C.hasCompactSupport_pushforward (u := w) hζc
  have hs : tsupport (fun y => ζ (C.invFun y) * w (C.invFun y)) ⊆ Metric.ball 0 C.r :=
    C.tsupport_pushforward_subset_ball (u := w) hζc hζs
  exact (hball.memWkpOn_of_hasCompactSupport Metric.isOpen_ball hp1 hc hs).mono_set
    (Set.subset_univ C.ballPlus)

/-! ## 二、Step 5 + Step 7 + Step 8(a)：`T_k u = 0` ⟹ 边界片属于 `W^{k,p}_0(B_i⁺)` -/

/-- **Step 5 的局部化 + Step 7 + Step 8(a)**（笔记第 363–485、641–666、675–685 行）。

设 `h : traceHyp p k U`、`∂U` 为 `C^k`、`w ∈ W^{k,p}(U)`（另有它的全空间 `W^{k,p}`
延拓），`u_m ∈ C^∞(ℝⁿ)` 是 `w` 的逼近列（各阶射流在 `L^p(U)` 中收敛、各阶边界迹在
`L^p(∂U;σ)` 中趋于零，这正是 `S05q.exists_ckApprox_traceVanishing` 的输出）。
`ζ ∈ C_c^∞(W_i)`。则

`v_i := (ζw)∘Ψ_i ∈ W^{k,p}_0(B_i⁺)`。

证明按笔记的顺序：

* **Step 5**（第 443–475 行）：`v_{i,m} := (ζu_m)∘Ψ_i` 的各阶射流在 `L^p(ℝⁿ₊)` 中收敛到
  `V_i` 的射流（`S05q.pushforward_jet_tendsto`）、各阶边界迹在 `L^p({y_t = 0})` 中趋于零
  （`S05q.pushforward_trace_vanishing`），故 `T_k⁺ V_i = 0`（`S05q.tmPlusZero_of_ckSeq`）；
* **Step 7**（第 641–666 行）：`T_k⁺ V_i = 0`、`V_i ∈ X_k`、`V_i` 紧支撑 ⟹ `V_i` 的零延拓
  属于 `W^{k,p}_0(ℝⁿ₊)`（`memWkp0On_indicator_of_traceZero_gen`）；在开半空间上
  `V_i` 与它的零延拓逐点相等，故 `V_i ∈ W^{k,p}_0(ℝⁿ₊)`；
* **Step 8(a)**（第 675–685 行，`eq:ch05-证明-cutoff`、`eq:ch05-证明-vi`）：
  `tsupport V_i ⊆ B(0,r_i)`，乘 `C_c^∞(B(0,r_i))` 的截断把 `W^{k,p}_0(ℝⁿ₊)` 收紧到
  `W^{k,p}_0(B_i⁺)`（`memWkp0On_ballPlus_of_memWkp0On_halfSpace`）。

最后把 `V_i` 换回 `v_i`：两者于 `B_i⁺` 上逐点相等（`MemWkp0On.of_eqOn`）。 -/
theorem memWkp0On_ballPlus_of_traceZero [NeZero n] {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (h : traceHyp p k U) (hCk : IsCkBoundary U k) (hp : p ≠ ⊤)
    (C : ExtCkChart (n := n) k U x)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemWkpOn p k U w)
    (hwG : MemWkpOn p k Set.univ w)
    {uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (huₘ : ∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (uₘ m))
    (hconv : ∀ α : MultiIndex n, α.length ≤ k → ∃ g, HasWeakDerivMulti w α g ∧
      Tendsto (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p
        (volume.restrict U)) atTop (nhds 0))
    (hvan : ∀ β : MultiIndex n, β.length ≤ k - 1 →
      Tendsto (fun m => eLpNorm (iterDeriv (uₘ m) β) p
        (traceSurfaceMeasure U)) atTop (nhds 0))
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hζc : HasCompactSupport ζ) (hζs : tsupport ζ ⊆ C.W)
    (D : SurfaceAreaFormula U (lastCoord (n := n)) C.invFun
      (Metric.ball 0 C.r ∩ {y : EuclideanSpace ℝ (Fin n) | y (lastCoord (n := n)) = 0})) :
    MemWkp0On p k C.ballPlus (fun y => ζ (C.invFun y) * w (C.invFun y)) := by
  classical
  have hk : 1 ≤ k := h.one_le_k
  have hp1 : 1 ≤ p := h.one_le_p
  -- ── 边界片的全空间代表元 `V_i`（Step 5 第 406、481–485 行）──
  obtain ⟨V, hVglob, hVc, hVs, hVeq, hVmXm⟩ :=
    C.exists_piece_representative hk h.isOpen h.isBounded hCk hp1 hp hw hζ hζc hζs
  have hVH : MemWkpOn p k (traceHalfSpaceAt (lastCoord (n := n))) V :=
    hVglob.mono_set (Set.subset_univ _)
  -- ── 推前序列 `v_{i,m} = (ζ u_m)∘Ψ_i` ──
  set ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun m y => ζ (C.invFun y) * uₘ m (C.invFun y) with hψdef
  have hψcd : ∀ m, ContDiff ℝ (k : ℕ∞) (ψ m) := by
    intro m
    exact ((hζ.of_le (by simp)).comp C.contDiff_invFun).mul
      (((huₘ m).of_le (by simp)).comp C.contDiff_invFun)
  have hψc : ∀ m, HasCompactSupport (ψ m) :=
    fun m => C.hasCompactSupport_pushforward (u := uₘ m) hζc
  -- ── Step 5 第一段（eq:ch05-证明-vim收敛）：射流收敛 ──
  have hψjet : ∀ γ : MultiIndex n, γ.length ≤ k →
      Tendsto (fun m => eLpNorm (fun y => iterDeriv (ψ m) γ y - cbJet hVH γ y) p
        (volume.restrict (traceHalfSpaceAt (lastCoord (n := n))))) atTop (nhds 0) :=
    pushforward_jet_tendsto hk h.isOpen h.isBounded h.isC1Boundary C hp1 hp hw hζ hζc hζs
      huₘ hconv hVH hVs hVeq
  -- ── Step 5 第二段（eq:ch05-证明-vim迹零）：边界迹趋于零 ──
  have hψtr : ∀ is : MultiIndex n, is.length ≤ k - 1 →
      Tendsto (fun m => eLpNorm (iterDeriv (ψ m) is) p
        (traceHyperplaneMeasure (lastCoord (n := n)))) atTop (nhds 0) :=
    pushforward_trace_vanishing (u := w) hk h.isOpen h.isBounded h.isC1Boundary C hp1 hp
      hζ hζc hζs huₘ hvan D
  -- ── `T_k⁺ v_i = 0`（eq:ch05-证明-Tkvi零）──
  have hTm : TmPlusZero p k (lastCoord (n := n)) V :=
    tmPlusZero_of_ckSeq hp1 hp hk hVH hψcd hψc hψjet hψtr
  -- ── Step 7（eq:ch05-证明-高阶零迹 → 零延拓属于 `W^{k,p}_0(ℝⁿ₊)`）──
  have hStep7 : MemWkp0On p k (traceHalfSpaceAt (lastCoord (n := n)))
      (Set.indicator (traceHalfSpaceAt (lastCoord (n := n))) V) :=
    memWkp0On_indicator_of_traceZero_gen (m := k) hp1 hp hk
      (i := lastCoord (n := n)) (v := V) hVmXm hTm hVc
  -- ── 零延拓与 `V_i` 在开半空间上逐点相等 ──
  have hVzero : MemWkp0On p k (traceHalfSpaceAt (lastCoord (n := n))) V := by
    refine MemWkp0On.of_eqOn hp1 (isOpen_traceHalfSpaceAt (lastCoord (n := n)))
      (fun y hy => ?_) hStep7 hVH
    show (traceHalfSpaceAt (lastCoord (n := n))).indicator V y = V y
    rw [Set.indicator_of_mem hy]
  -- ── Step 8(a)：收紧到 `W^{k,p}_0(B_i⁺)`（eq:ch05-证明-cutoff、eq:ch05-证明-vi）──
  have hVbp : MemWkp0On p k C.ballPlus V :=
    C.memWkp0On_ballPlus_of_memWkp0On_halfSpace hp1 hp hVzero hVc hVs
  -- ── 把 `V_i` 换回 `v_i = (ζw)∘Ψ_i` ──
  have hmem : MemWkpOn p k C.ballPlus (fun y => ζ (C.invFun y) * w (C.invFun y)) :=
    C.memWkpOn_ballPlus_pushforward hk hp1 hp hwG hζ hζc hζs
  exact MemWkp0On.of_eqOn hp1 C.open_ballPlus (fun y hy => hVeq y hy) hVbp hmem

end ExtCkChart

/-! ## 三、最终拼接：(iii)⊇，即 `ker T_k ⊆ W^{k,p}_0(U)` -/

/-- **(iii)⊇ / `eq:ch05-一般零迹-核` 的 `⇐`**（笔记 Step 5、Step 7、Step 8，第 363–721 行）：
设 `U` 有界开、`∂U` 为 `C^k`，`1 ≤ p < ∞`，`T_k` 是迹算子 (1)(2) 的任一实现
（`traceOperatorCore p k U`）。若 `u ∈ W^{k,p}(U)` 且各阶迹 `T_k u = 0`，则
`u ∈ W^{k,p}_0(U)`。

证明按笔记的分工：

* 取 `u` 到全空间的 `W^{k,p}` 延拓 `ũ`（Evans §5.4 扩张定理，`extension_exists_norm_gen`）。
  `T_k ũ = T_k u = 0`（`T_k` 只依赖 `U` 上的 `a.e.` 类）。以下对 `ũ` 工作：
  这样每个边界片都有**整体** `W^{k,p}` 代表元，正是 `S05p_Done.memWkp0On_of_boundary_pieces`
  的边界片假设所需；
* **Step 5**（`eq:ch05-证明-um迹` → `eq:ch05-证明-um分量`）：取 `u_m ∈ C^∞(ℝⁿ)` 使
  `D^αu_m → D^αũ` 于 `L^p(U)` 且 `D^βu_m|_{∂U} → 0` 于 `L^p(∂U;σ)`（`|β| ≤ k-1`）
  —— `exists_ckApprox_traceVanishing`；
* **Step 5 的局部化**（`ExtCkChart.memWkp0On_ballPlus_of_traceZero`，逐卡）：
  每个边界片 `(ζ_iũ)∘Ψ_i ∈ W^{k,p}_0(B_i⁺)`；
* **Step 8**（`eq:ch05-证明-i0`、`eq:ch05-证明-zi`、`eq:ch05-证明-包含2`）：
  取从属于 `{U, W_1, …, W_N}` 的单位分解 `{ζ_i}_{i=0}^N`（`closure U ⊆ U ∪ ⋃ W_i`），
  `ũ = Σ_i ζ_iũ`，内部片由 `S05j` 给出、边界片由上一步给出，
  由 `memWkp0On_of_boundary_pieces` 得 `ũ ∈ W^{k,p}_0(U)`；
* 最后 `ũ = u` 于 `U` 上，用 `MemWkp0On.of_eqOn` 回到 `u`。

`hArea` 是笔记 Step 2 的曲面面积公式（`eq:ch05-证明-曲面Jacobi`，笔记引用未证明，
见文件头）。 -/
theorem memWkp0On_of_traceOperator_eq_zero [NeZero n] {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (h : traceHyp p k U) (hCk : IsCkBoundary U k)
    (hp : p ≠ ⊤) (T : traceOperatorCore p k U)
    {N : ℕ} {x₀ : Fin N → EuclideanSpace ℝ (Fin n)}
    (C : (i : Fin N) → ExtCkChart (n := n) k U (x₀ i))
    (hcover : closure U ⊆ U ∪ ⋃ i, (C i).W)
    (hArea : ∀ i : Fin N, SurfaceAreaFormula U (lastCoord (n := n)) (C i).invFun
      (Metric.ball 0 (C i).r ∩ {y : EuclideanSpace ℝ (Fin n) | y (lastCoord (n := n)) = 0}))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k U u)
    (h0 : ∀ is : MultiIndex n, is.length ≤ k - 1 → T.toFun u is =ᵐ[traceSurfaceMeasure U] 0) :
    MemWkp0On p k U u := by
  classical
  have hk : 1 ≤ k := h.one_le_k
  have hp1 : 1 ≤ p := h.one_le_p
  -- ── 全空间延拓 `ũ`（`ũ = u` 于 `U`，全空间载体）──
  obtain ⟨_, _, hext⟩ := extension_exists_norm_gen (n := n) h.isOpen h.isBounded hk hCk hp1 hp
  obtain ⟨ũ, hũloc, hũeq, -⟩ := hext u (extMemWkpOnLoc.of_memWkpOn hu)
  have hũM : MemWkpOn p k Set.univ ũ := memWkpOn_univ_of_extMemWkpOnLoc_univ hp1 hũloc
  have hũU : MemWkpOn p k U ũ := hũM.mono_set (Set.subset_univ U)
  -- ── `T_k ũ = T_k u = 0`（`T_k` 只依赖 `U` 上的 `a.e.` 类）──
  have hae : ũ =ᵐ[volume.restrict U] u := by
    filter_upwards [ae_restrict_mem h.isOpen.measurableSet] with x hx
    exact hũeq hx
  have hTũ : ∀ is : MultiIndex n, is.length ≤ k - 1 →
      T.toFun ũ is =ᵐ[traceSurfaceMeasure U] 0 := by
    intro is his
    rw [show T.toFun ũ is = T.toFun u is from congrFun (T.congr_ae hae) is]
    exact h0 is his
  -- ── Step 5 第一段（eq:ch05-证明-um迹）：光滑逼近列与迹消失 ──
  obtain ⟨uₘ, huₘ, -, hconv, hvan⟩ := exists_ckApprox_traceVanishing h hCk hp T hũU hTũ
  -- ── Step 8 的单位分解（第 668–691 行）──
  have hK : IsCompact (closure U) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, h.isBounded.closure⟩
  set Vc : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin n)) :=
    Fin.cases U (fun i => (C i).W) with hVcdef
  have hVo : ∀ j, IsOpen (Vc j) := by
    intro j
    exact Fin.cases h.isOpen (fun i => (C i).W_open) j
  have hcov : closure U ⊆ ⋃ j, Vc j := by
    intro x hx
    rcases hcover hx with hxU | hxW
    · exact Set.mem_iUnion.mpr ⟨0, hxU⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxW
      exact Set.mem_iUnion.mpr ⟨i.succ, hi⟩
  obtain ⟨ζ, hPOUcd, hPOUc, hPOUs, -, -, hPOUsum⟩ :=
    exists_smoothPartitionOfUnity_finite hK Vc hVo hcov
  have hPOUs₀ : tsupport (ζ 0) ⊆ U := hPOUs 0
  have hPOUsucc : ∀ i : Fin N, tsupport (ζ i.succ) ⊆ (C i).W := fun i => hPOUs i.succ
  -- ── 边界片：Step 5 的局部化 + Step 7 + Step 8(a) ──
  have hpieces : ∀ i : Fin N, MemWkp0On p k (C i).ballPlus
      (fun y => ζ i.succ ((C i).invFun y) * ũ ((C i).invFun y)) := by
    intro i
    exact ExtCkChart.memWkp0On_ballPlus_of_traceZero (h := h) (hCk := hCk) (hp := hp)
      (C := C i) (hw := hũU) (hwG := hũM) (huₘ := huₘ) (hconv := hconv) (hvan := hvan)
      (hζ := hPOUcd i.succ) (hζc := hPOUc i.succ) (hζs := hPOUsucc i) (D := hArea i)
  -- ── Step 8 的求和（eq:ch05-证明-i0、eq:ch05-证明-zi、eq:ch05-证明-包含2）──
  have hmemU : MemWkp0On p k U ũ :=
    ExtCkChart.memWkp0On_of_boundary_pieces hk h.isOpen hp1 hp hũU C (W₀ := U)
      (subset_refl U) hPOUcd hPOUc hPOUs₀ hPOUsucc hPOUsum hpieces
  -- ── 回到 `u` 本身（`ũ = u` 于 `U` 上）──
  exact MemWkp0On.of_eqOn hp1 h.isOpen (fun x hx => hũeq hx) hmemU hu

/-! ## 四、`W^{k,p}_0(U) = ker T_k`（`eq:ch05-一般零迹-核`） -/

/-- **`W^{k,p}_0(U) = ker T_k`**（`theorem:ch05-零迹函数-一般` 的 (3)，
`eq:ch05-一般零迹-核`）：`1 ≤ p < ∞` 时 `u ∈ W^{k,p}_0(U)` 当且仅当它的各阶迹
`T_k u`（`|α| ≤ k-1`）在 `∂U` 上 `σ`-a.e. 为零。

* `⟹`（Step 4、Step 6，`eq:ch05-证明-包含1`）：`traceOperatorCore_kernel_forward`
  —— `W^{k,p}_0(U)` 的定义里试验函数的迹为零，再用 `T_k` 的连续性控制差
  `u - u_m` 的迹；
* `⟸`（Step 5、Step 7、Step 8，`eq:ch05-证明-包含2`）：本文件的
  `memWkp0On_of_traceOperator_eq_zero`。

按笔记，`∂U` 取 `C^k` 边界、`U` 有界开；`T_k` 是满足迹定理 (1)(2) 的任一实现。
`C`、`hcover` 是笔记 Step 2 预先固定的有限拉平卡覆盖（`closure U ⊆ U ∪ ⋃ W_i`），
`hArea` 是笔记 Step 2 的曲面面积公式（`eq:ch05-证明-曲面Jacobi`，笔记引用未证明）。 -/
theorem memWkp0On_iff_traceOperator_eq_zero [NeZero n] {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (h : traceHyp p k U) (hCk : IsCkBoundary U k)
    (hp : p ≠ ⊤) (T : traceOperatorCore p k U)
    {N : ℕ} {x₀ : Fin N → EuclideanSpace ℝ (Fin n)}
    (C : (i : Fin N) → ExtCkChart (n := n) k U (x₀ i))
    (hcover : closure U ⊆ U ∪ ⋃ i, (C i).W)
    (hArea : ∀ i : Fin N, SurfaceAreaFormula U (lastCoord (n := n)) (C i).invFun
      (Metric.ball 0 (C i).r ∩ {y : EuclideanSpace ℝ (Fin n) | y (lastCoord (n := n)) = 0}))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k U u) :
    MemWkp0On p k U u ↔
      ∀ is : MultiIndex n, is.length ≤ k - 1 → T.toFun u is =ᵐ[traceSurfaceMeasure U] 0 :=
  ⟨fun hu0 is his => traceOperatorCore_kernel_forward h T u hu hu0 is his,
   fun h0 => memWkp0On_of_traceOperator_eq_zero h hCk hp T C hcover hArea hu h0⟩

end LeanProject.PDE
