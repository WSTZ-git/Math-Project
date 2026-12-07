import MathNote.PDE.Ch05.S04k_CkComp
import MathNote.PDE.Ch05.S06i_PInfFull

/-!
# 第 5 章 §5.3：`proposition:ch05-复合Wkp` 的 `1 ≤ p < ∞` 情形（**笔记载体**，`S03h`）

对应 LaTeX：`contents/Chapter-05/section-03.tex` 的
`proposition:ch05-复合Wkp`（陈述 L1792–1824，证明 L1825–2003）。

## 本文件补的缺口

`S04k_CkComp` 的 `ext_exists_wkpENormLoc_comp_le_kck_of_M` 已给出 `1 ≤ p < ∞` 的
定量复合估计，但它的输入是**全空间**弱导数载体 `MemWkpOn p k Θ.target u`
（检验函数可以伸出 `Θ.target`）；而笔记的 `u ∈ W^{k,p}(B)` 是**局部**弱导数载体
`extMemWkpOnLoc p k Θ.target u`（检验函数紧支撑于 `B`）。全空间载体严格强于局部载体
（`extMemWkpOnLoc.of_memWkpOn` 只给一个方向，反之不真），故 `S04k` 的机器不能直接
用在笔记的假设上。

本文件按 `S06i_PInfFull` 的 `p = ∞` 路线（`s06i_compWkpJet_step_loc_top`）把
「试验函数局部化到相对紧开片、片上借射流」对一般 `1 ≤ p < ∞` 重做：
对每个试验函数 `φ`（`tsupport φ ⊆ Θ.source`）局部化到相对紧开片 `V ⊂⊂ Θ.source`，
在受限卡 `Ψ = Θ|_{V}` 上把局部载体截断成紧支撑函数、过桥成全空间载体，借 `S04k` 的
`p` 阶射流 `extCompJetKck`，再用 `ExtWkpJet.eq_jet_of_ae_eq` 与拟测度保持
（`NOTES_ISSUES.md` 第 44 条）把射流换回显式公式 `compWkpJet`。

## 与 `S06i`（`p = ∞`）的差别

| 环节 | `S06i`（`p = ∞`） | 本文件（`1 ≤ p < ∞`） |
|---|---|---|
| 片上射流 | `W^{k,∞} ⊆ W^{k,2}`，用 `p = 2` 的射流 | 直接用 `p` 阶射流 `extCompJetKck` |
| 行列式界 | 紧集 `Θ '' closure V` 上的 `Cdet` | 同左（`Cdet` 只用于构造片上射流） |
| `L^p` 估计 | 逐点 `L^∞` 界（`s06i_compWkpJet_memLp_top`） | 逐项换元估计（`ext_eLpNorm_compWkpJet_le_ck`，常数 `(n!·M^n)^{1/p}`） |

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| 常数 `extCompConstK`、`n!·M^n` 的非负性 | `s03h_extCompConstK_nonneg`、`s03h_factorial_mul_pow_nonneg` |
| **单步弱导数（局部载体，`1 ≤ p < ∞`）** | `s03h_compWkpJet_step_loc` |
| **复合射流（局部载体，`1 ≤ p < ∞`）** | `s03hCompJetLoc` |
| **复合半范数估计（局部载体，`1 ≤ p < ∞`）** | `s03h_compJet_loc_norm` |
| **定量形式（局部载体，`1 ≤ p < ∞`）** | `s03h_exists_comp_loc` |
-/

open MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 0. 常数 -/

/-- **`extCompConstK n k M` 非负**（`0 ≤ M`）：组合常数 `(#项数)·(1+M+⋯+M^k)`。 -/
theorem s03h_extCompConstK_nonneg {M : ℝ} (hM0 : 0 ≤ M) (k : ℕ) :
    0 ≤ extCompConstK n k M := by
  rw [extCompConstK]
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun j _ => pow_nonneg hM0 j))

/-- **`n!·M^n ≥ 0`**（`0 ≤ M`）：笔记 Step 4 的 `C_M` 的底数。 -/
theorem s03h_factorial_mul_pow_nonneg {M : ℝ} (hM0 : 0 ≤ M) :
    0 ≤ (n.factorial : ℝ) * M ^ n :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM0 n)

/-! ## 1. 单步弱导数（局部载体，`1 ≤ p < ∞`） -/

set_option maxHeartbeats 4000000 in
/-- **显式复合射流的单步弱导数（整卡源，笔记载体，`1 ≤ p < ∞`）**。

LaTeX：`proposition:ch05-复合Wkp`（`section-03.tex` L1792–1830）的
`1 ≤ p < ∞` 情形、`\textbf{Step 5}`–`\textbf{Step 6}`（L1951–1985）。

笔记原文（L1793–1801，逐字抄录）：

> 设 `W,B ⊆ ℝⁿ` 为有界开集，`k ≥ 1`，`Φ : W → B` 为 `C^k` 微分同胚，
> `Ψ = Φ⁻¹ : B → W` 也为 `C^k` 微分同胚，且
> `M := max{‖D^αΦ‖_{L^∞(W)}, ‖D^αΨ‖_{L^∞(B)} : 1 ≤ |α| ≤ k} < ∞`。
> 设 `1 ≤ p ≤ ∞`，`u ∈ W^{k,p}(B)`。则 `u∘Φ ∈ W^{k,p}(W)`，且存在只依赖于
> `n, k, p, M` 的常数 `C`，使得
> `‖u∘Φ‖_{W^{k,p}(W)} ≤ C‖u‖_{W^{k,p}(B)}`。  (eq:ch05-复合估计)

本条是 `(eq:ch05-复合显式)` 右端 `compWkpJet g Θ α` 的**单步弱导数恒等式**：
`D_i(compWkpJet g Θ is) = compWkpJet g Θ (i :: is)`（在 `Θ.source` 上），
即 `S03h` 复合射流的 `step` 字段。

假设对应：

  - 笔记「`W = Θ.source`、`B = Θ.target` 开」 ↔ `Θ.open_source`、`Θ.open_target`
    （`OpenPartialHomeomorph` 自带，无需另设）；
  - 笔记「`k ≥ 1`」            ↔ `hk : 1 ≤ k`；
  - 笔记「`Φ` 为 `C^k`」       ↔ `hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source`；
  - 笔记「`Ψ = Φ⁻¹` 为 `C^k`」 ↔ `hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target`
    （只用到 `C¹`：换元公式与拟测度保持；与 `S06i` 相同）；
  - 笔记「`M` 控制 `D^αΦ`（`1 ≤ |α| ≤ k`）」 ↔ `hM`；
  - 笔记「`1 ≤ p < ∞`」        ↔ `hp1 : 1 ≤ p`、`hp : p ≠ ⊤`；
  - 笔记「`u ∈ W^{k,p}(B)`」   ↔ `hu : extMemWkpOnLoc p k Θ.target u`
    （**笔记载体**：弱导数只是紧支撑于 `B` 的试验函数上的恒等式）。

结论对应：`extHasWeakDerivOn (compWkpJet g Θ is) (compWkpJet g Θ (i :: is)) Θ.source i`，
其中 `g := (extWkpJetOf hu).jet` 是 `u` 的各阶弱导数代表。

证明分步（与 `S06i` 的 `p = ∞` 版本逐行平行）：

| Lean 步骤 | 笔记对应 |
|---|---|
| `A` 把 `φ` 局部化到相对紧开片 `V = thickening ε (tsupport φ)`、`Ψ = Θ.restrOpen V` | Lean 编码：笔记直接对 `W` 上的 `u` 用 Step 5–6；`u` 只有局部载体，故先局部化（不改结论：`φ` 的支撑含于片内） |
| `B` `Ψ.target ⊆ Θ '' closure V` 紧 ⟹ `volume Ψ.target < ⊤`、`|det DΨ| ≤ Cdet` | 笔记的「`B` 有界」与「`M` 控制 `D^αΨ`」 |
| `C` 截断 `ρ ∈ C_c^∞(B)`、`ρ ≡ 1` 于 `Ψ.target` 的邻域 | Lean 编码：把局部载体变成全空间载体 |
| `D` `ρ·u` 的全空间载体（`ext_exists_interior_piece_k`，`p` 阶） | 笔记 Step 5「`C^∞(B) ∩ W^{k,p}(B)` 在 `W^{k,p}(B)` 中稠密」的输入 |
| `E` `p` 阶复合射流 `extCompJetKck`（`S04k`） | 笔记 Step 5–6：先对光滑函数用 `(eq:ch05-复合显式)`，再取极限 |
| `F` `ExtWkpJet.eq_jet_of_ae_eq`：`ρ·u = u` 于 `Ψ.target` ⟹ 两射流逐阶 a.e. 相等 | 笔记 Step 6「弱导数关系与 `p` 无关」 |
| `G` 沿拟测度保持拉回（`hqmpΨ.ae`） | 笔记 L1990–1994（`NOTES_ISSUES.md` 第 44 条）：`Φ⁻¹` 把零测集映为零测集 |
| `H` `congr_restrict` 换成显式公式 | 笔记 Step 6 的结论 |

笔记没有单独写出「两个射流的代表 a.e. 相等」这一步（它直接对 `u` 用 Step 5–6）；
Lean 里 `u` 只有局部载体，故用截断 `ρ·u` 造 `p` 阶射流，再在 `ρ ≡ 1` 的开片上用
a.e. 唯一性（`ExtWkpJet.eq_jet_of_ae_eq`）对齐——这是编码层面的差异，不是笔记的问题。

反向检查（读回成中文）：设 `1 ≤ k`，`Θ : W → B` 是双向 `C^k`（逆映射 `C¹`）的卡，
`M ≥ 0` 控制 `Θ` 的 `1..k` 阶导数分量，`u ∈ W^{k,p}(B)`（局部弱导数，`1 ≤ p < ∞`）；
则显式公式 `compWkpJet g Θ ·` 的各阶代表沿 `W` 构成弱导数链。与笔记 Step 5–6 一致。 -/
theorem s03h_compWkpJet_step_loc {k : ℕ} (hk : 1 ≤ k)
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => (⇑Θ y).ofLp l) γ x| ≤ M)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p k Θ.target u)
    {is : MultiIndex n} (his1 : is.length + 1 ≤ k) (i : Fin n) :
    extHasWeakDerivOn (compWkpJet ((extWkpJetOf hu).jet) (⇑Θ) is)
      (compWkpJet ((extWkpJetOf hu).jet) (⇑Θ) (i :: is)) Θ.source i := by
  classical
  set g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := (extWkpJetOf hu).jet with hgdef
  intro φ hφcd hφc hφsub
  -- ═══ A. 局部化：`V = thickening ε (tsupport φ)` 相对紧于 `Θ.source` ═══
  obtain ⟨ε, hε0, hε⟩ := hφc.isCompact.exists_cthickening_subset_open Θ.open_source hφsub
  set V : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening ε (tsupport φ) with hVdef
  have hVopen : IsOpen V := Metric.isOpen_thickening
  have hKsubV : tsupport φ ⊆ V := Metric.self_subset_thickening hε0 _
  have hclV : closure V ⊆ Θ.source :=
    (Metric.closure_thickening_subset_cthickening ε _).trans hε
  have hclVcpt : IsCompact (closure V) :=
    (hφc.isCompact.cthickening (r := ε)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening ε _)
  set Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    Θ.restrOpen V hVopen with hΨdef
  have hΨcoe : ⇑Ψ = ⇑Θ := rfl
  have hΨsrc : Ψ.source = Θ.source ∩ V := by
    rw [hΨdef, OpenPartialHomeomorph.restrOpen_source]
  have hφΨ : tsupport φ ⊆ Ψ.source := by
    rw [hΨsrc]
    exact fun x hx => ⟨hφsub hx, hKsubV hx⟩
  have hΨtgt : Ψ.target = Θ.target ∩ ⇑Θ.symm ⁻¹' V := by
    rw [hΨdef, OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target]
    rfl
  have hΨtgtK : Ψ.target ⊆ ⇑Θ '' closure V := by
    intro y hy
    rw [hΨtgt] at hy
    exact ⟨Θ.symm y, subset_closure hy.2, Θ.right_inv hy.1⟩
  have hΨtgtT : Ψ.target ⊆ Θ.target := by
    rw [hΨtgt]
    exact Set.inter_subset_left
  -- ═══ B. 目标侧：紧集、行列式界、体积有限、`C^k` / `C¹` ═══
  set Kd : Set (EuclideanSpace ℝ (Fin n)) := ⇑Θ '' closure V with hKddef
  have hKdcpt : IsCompact Kd := hclVcpt.image_of_continuousOn (hΘ.continuousOn.mono hclV)
  have hKdT : Kd ⊆ Θ.target := by
    rw [hKddef, ← OpenPartialHomeomorph.image_source_eq_target]
    exact Set.image_mono hclV
  obtain ⟨Cdet, hCdet0, hCdet⟩ :=
    ext_exists_det_fderiv_bound Θ.open_target hΘsymm hKdcpt hKdT
  have hCfun : ∀ y ∈ Ψ.symm.source,
      ENNReal.ofReal |(fderiv ℝ (⇑Ψ.symm) y).det| ≤ ENNReal.ofReal Cdet := by
    intro y hy
    have hy' : y ∈ Ψ.target := by rwa [OpenPartialHomeomorph.symm_source] at hy
    have hs : ⇑Ψ.symm = ⇑Θ.symm := rfl
    rw [hs]
    exact ENNReal.ofReal_le_ofReal (hCdet y (hΨtgtK hy'))
  have hfinΨ : volume Ψ.target ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hΨtgtK) hKdcpt.measure_lt_top)
  have hΨcd : ContDiffOn ℝ (k : ℕ∞) (⇑Ψ) Ψ.source := by
    rw [hΨcoe]
    exact hΘ.mono (by rw [hΨsrc]; exact Set.inter_subset_left)
  have hΨsymmcd : ContDiffOn ℝ 1 (⇑Ψ.symm) Ψ.target := by
    have hs : ⇑Ψ.symm = ⇑Θ.symm := rfl
    rw [hs]
    exact hΘsymm.mono (by rw [hΨtgt]; exact Set.inter_subset_left)
  have hMΨ : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source →
        |iterDeriv (fun y => (⇑Ψ y).ofLp l) γ x| ≤ M := by
    intro γ hγ1 hγk l x hx
    rw [hΨsrc] at hx
    exact hM γ hγ1 hγk l x hx.1
  -- ═══ C. 截断 `ρ ∈ C_c^∞(B)`，`ρ ≡ 1` 于 `Kd` 的邻域 ═══
  obtain ⟨Wρ, -, hKWρ, -, ρ, hρcd, hρc, hρsU, -, -, hρone⟩ :=
    exists_smoothPartitionOfUnity_compact Θ.open_target hKdcpt hKdT
  have hρΨtgt : ∀ y ∈ Ψ.target, ρ y = 1 := fun y hy => hρone y (hKWρ (hΨtgtK hy))
  -- ═══ D. `ρ·u` 的全空间载体 → `Ψ.target` 上的 `W^{k,p}` 载体 ═══
  obtain ⟨Cρ, hCρ0, hρu⟩ :=
    ext_exists_interior_piece_k (p := p) (k := k) hp1 Θ.open_target hρcd hρc hρsU
  obtain ⟨hρu_univ, -⟩ := hρu u hu
  have hρu2 : MemWkpOn p k Ψ.target (fun x => ρ x * u x) :=
    hρu_univ.mono_set (Set.subset_univ Ψ.target)
  -- ═══ E. `p` 阶复合射流（`S04k` 的 `extCompJetKck`）═══
  let Jp : ExtWkpJet p k Ψ.source (fun x => (fun y => ρ y * u y) (⇑Ψ x)) :=
    extCompJetKck hk Ψ hΨcd hΨsymmcd hCfun ENNReal.ofReal_ne_top hfinΨ hp1 hp hρu2 hM0 hMΨ
  -- ═══ F. 代表对齐：在 `Ψ.target` 上 `ρ·u = u`，故两个射流逐阶 a.e. 相等 ═══
  have hρuae : (fun x => ρ x * u x) =ᵐ[volume.restrict Ψ.target] u := by
    filter_upwards [ae_restrict_mem Ψ.open_target.measurableSet] with y hy
    show ρ y * u y = u y
    rw [hρΨtgt y hy, one_mul]
  have hrep : ∀ β : MultiIndex n, β.length ≤ k →
      wkpRep hρu2 β =ᵐ[volume.restrict Ψ.target] g β := by
    intro β hβ
    have h := ExtWkpJet.eq_jet_of_ae_eq Ψ.open_target hp1 hp1 hρuae
      (extWkpJetOfMemWkp hρu2) (s06i_restrict_jet (extWkpJetOf hu) hΨtgtT) β hβ
    simpa only [s06i_restrict_jet, extWkpJetOfMemWkp, wkpRep, hgdef] using h
  -- ═══ G. 沿拟测度保持拉回 `Ψ.source`（第 44 条）═══
  have hdetΨ := ext_hasFDerivAt_symm_of_contDiffOn Ψ hΨsymmcd
  have hqmpΨ := ext_quasiMeasurePreserving_chart Ψ hdetΨ
  have hjetae : ∀ (α : MultiIndex n), α.length ≤ k →
      compWkpJet (wkpRep hρu2) (⇑Ψ) α =ᵐ[volume.restrict Ψ.source] compWkpJet g (⇑Ψ) α := by
    intro α hα
    have hpull : ∀ᵐ x ∂(volume.restrict Ψ.source),
        ∀ β ∈ listsUpTo (n := n) k, wkpRep hρu2 β (⇑Ψ x) = g β (⇑Ψ x) :=
      (Finset.eventually_all (listsUpTo (n := n) k)).mpr
        (fun β hβ => hqmpΨ.ae (hrep β (mem_listsUpTo.mp hβ)))
    filter_upwards [hpull] with x hx
    exact s06i_compWkpJet_congr_point Ψ hα (fun β hβ => hx β (mem_listsUpTo.mpr hβ))
  -- ═══ H. 把 `p` 阶射流的单步弱导数换成显式公式 ═══
  have hα : (i :: is).length ≤ k := by
    simp only [List.length_cons]
    omega
  have his : is.length ≤ k := by omega
  have hstepΨ : extHasWeakDerivOn (compWkpJet g (⇑Ψ) is)
      (compWkpJet g (⇑Ψ) (i :: is)) Ψ.source i :=
    (Jp.step is i (by simpa only [List.length_cons] using his1)).congr_restrict
      (hjetae is his) (hjetae (i :: is) hα)
  exact hstepΨ φ hφcd hφc hφΨ

/-! ## 2. 复合射流（局部载体，`1 ≤ p < ∞`） -/

/-- **复合射流（整卡源，笔记载体，`1 ≤ p < ∞`）**：`u ∈ W^{k,p}(B)`（局部弱导数）、
`Θ : W → B` 是双向 `C^k`（逆映射 `C¹`）的卡时，
`α ↦ compWkpJet (D^·u 的局部代表) Θ α` 是 `u∘Θ` 在 `W = Θ.source` 上的 `W^{k,p}` 射流。

各阶正是 `(eq:ch05-复合显式)` 的右端；`[]` 阶是 `u∘Θ`；
`L^p` 归属见 §3 的 `s03h_compJet_loc_norm`（由 `ext_memLp_compWkpJet_ck`），
单步弱导数见 `s03h_compWkpJet_step_loc`。

与 `S06i` 的 `s06iCompJetLocTop` 是同一构造，只把 `p = ∞` 换成 `1 ≤ p < ∞`。 -/
noncomputable def s03hCompJetLoc {k : ℕ} (hk : 1 ≤ k)
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => (⇑Θ y).ofLp l) γ x| ≤ M)
    (hMΨ : ∀ y ∈ Θ.symm.source, ∀ (j l : Fin n),
      |(fderiv ℝ (⇑Θ.symm) y) (EuclideanSpace.single j 1) l| ≤ M)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p k Θ.target u) :
    ExtWkpJet p k Θ.source (fun x => u (⇑Θ x)) where
  jet α := compWkpJet ((extWkpJetOf hu).jet) (⇑Θ) α
  nil := by
    funext x
    have hnil : (extWkpJetOf hu).jet ([] : MultiIndex n) = u := (extWkpJetOf hu).nil
    simp [compWkpJet, CompTermK.iterTerm, weakEval, hnil]
  memLp α hα := by
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
    have hdet := ext_hasFDerivAt_symm_of_contDiffOn Θ hΘsymm
    have hqmp := ext_quasiMeasurePreserving_chart Θ hdet
    exact ext_memLp_compWkpJet_ck Θ hΘ hqmp hdet
      (ext_abs_det_fderiv_symm_le_of_coord_bound Θ hM0 hMΨ) ENNReal.ofReal_ne_top
      hp0 hp (fun β hβ => (extWkpJetOf hu).memLp β hβ) hM0 hM hα
  step is i his :=
    s03h_compWkpJet_step_loc hk Θ hΘ hΘsymm hM0 hM hp1 hp hu
      (by simpa only [List.length_cons] using his) i

/-! ## 3. 半范数估计（局部载体，`1 ≤ p < ∞`）

常数与 `S04k` 的 `extCompJetKck_le` 相同：`(#项数)·(1+⋯+M^k)·(n!·M^n)^{1/p}`，
合并成单个实数 `extCompConstK n k M · ((n!·M^n)^{1/p})`。 -/

set_option maxHeartbeats 4000000 in
/-- **复合半范数估计（整卡源，笔记载体，`1 ≤ p < ∞`）** —— `(eq:ch05-复合估计)`：

```
‖u∘Θ‖_{W^{k,p}(Θ.source)}
  ≤ extCompConstK n k M · ((n!·M^n)^{1/p}) · ‖u‖_{W^{k,p}(Θ.target)}.
```

笔记原文（L1793–1801）与假设对应见 `s03h_compWkpJet_step_loc` 的 docstring。

结论对应：

  - 笔记「`u∘Φ ∈ W^{k,p}(W)`」 ↔ 左端是 `s03hCompJetLoc` 给出的射流的
    `W^{k,p}` 半范数（`wkpENormLocJet`，与笔记载体的 `wkpENormLoc` 一致，
    见 `wkpENormLoc_eq_jet`）；
  - 笔记「`‖u∘Φ‖ ≤ C‖u‖`」 ↔ 右端常数 `C = extCompConstK n k M · ((n!·M^n)^{1/p})`，
    只依赖 `n, k, p, M`（`M` 控制 `D^αΘ`（`1 ≤ |α| ≤ k`）与 `DΘ⁻¹`）。

`n!·M^n` 是笔记 Step 4（L1902–1950）的 `C_M`（修订后笔记由 Hadamard 不等式得 `(nM²)^{n/2}`，
Lean 用行列式展开得 `n!·M^n`；两者都只依赖 `n, M`，Step 4 的换元估计只用这一点）。

证明：把 `ext_eLpNorm_compWkpJet_le_ck`（`S04k` §5，逐项换元估计）给出的逐阶界
`‖D^α(u∘Θ)‖_{L^p} ≤ (#t_α)·(∑_{j≤k}M^j)·((n!·M^n)^{1/p}·∑_β‖D^βu‖_{L^p})`
对 `|α| ≤ k` 求和，再用 `∑_α #t_α = extCompConstK` 的因子分解（与 `extCompJetKck_le` 逐行相同）。

反向检查（读回成中文）：设 `1 ≤ k`，`Θ` 是双向 `C^k`（逆映射 `C¹`）的卡，
`M ≥ 0` 控制 `Θ` 的 `1..k` 阶导数与 `Θ⁻¹` 的一阶导数分量；则对每个
`u ∈ W^{k,p}(Θ.target)`（局部弱导数，`1 ≤ p < ∞`），`u∘Θ ∈ W^{k,p}(Θ.source)` 且
`‖u∘Θ‖ ≤ extCompConstK n k M · ((n!·M^n)^{1/p}) · ‖u‖`。与笔记逐项一致。 -/
theorem s03h_compJet_loc_norm {k : ℕ} (hk : 1 ≤ k)
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => (⇑Θ y).ofLp l) γ x| ≤ M)
    (hMΨ : ∀ y ∈ Θ.symm.source, ∀ (j l : Fin n),
      |(fderiv ℝ (⇑Θ.symm) y) (EuclideanSpace.single j 1) l| ≤ M)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p k Θ.target u) :
    wkpENormLocJet p k Θ.source (s03hCompJetLoc (n := n) hk Θ hΘ hΘsymm hM0 hM hMΨ hp1 hp hu)
      ≤ ENNReal.ofReal (extCompConstK n k M)
          * ((ENNReal.ofReal ((n.factorial : ℝ) * M ^ n)) ^ (1 / p.toReal)
            * wkpENormLoc p k Θ.target u hu) := by
  classical
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  have hdet := ext_hasFDerivAt_symm_of_contDiffOn Θ hΘsymm
  have hqmp := ext_quasiMeasurePreserving_chart Θ hdet
  have hCM : ∀ y ∈ Θ.symm.source,
      ENNReal.ofReal |(fderiv ℝ (⇑Θ.symm) y).det|
        ≤ ENNReal.ofReal ((n.factorial : ℝ) * M ^ n) :=
    ext_abs_det_fderiv_symm_le_of_coord_bound Θ hM0 hMΨ
  set S : ℝ≥0∞ := ∑ β ∈ listsUpTo (n := n) k,
    eLpNorm ((extWkpJetOf hu).jet β) p (volume.restrict Θ.target) with hSdef
  set Mk : ℝ := ∑ j ∈ Finset.range (k + 1), M ^ j with hMkdef
  have hS : wkpENormLoc p k Θ.target u hu = S := by
    rw [hSdef]
    rfl
  have hJ : wkpENormLocJet p k Θ.source
      (s03hCompJetLoc (n := n) hk Θ hΘ hΘsymm hM0 hM hMΨ hp1 hp hu)
      = ∑ α ∈ listsUpTo (n := n) k,
          eLpNorm (compWkpJet ((extWkpJetOf hu).jet) (⇑Θ) α) p
            (volume.restrict Θ.source) := rfl
  rw [hJ, hS]
  calc ∑ α ∈ listsUpTo (n := n) k,
          eLpNorm (compWkpJet ((extWkpJetOf hu).jet) (⇑Θ) α) p
            (volume.restrict Θ.source)
      ≤ ∑ α ∈ listsUpTo (n := n) k,
          ((CompTermK.iterTerm α).length : ℝ≥0∞)
            * (ENNReal.ofReal Mk
              * ((ENNReal.ofReal ((n.factorial : ℝ) * M ^ n)) ^ (1 / p.toReal) * S)) := by
        refine Finset.sum_le_sum (fun α hmem => ?_)
        exact ext_eLpNorm_compWkpJet_le_ck Θ hΘ hqmp hdet hCM ENNReal.ofReal_ne_top
          hp1 hp0 hp (fun β hβ => (extWkpJetOf hu).memLp β hβ) hM0 hM
          (mem_listsUpTo.mp hmem)
    _ = (∑ α ∈ listsUpTo (n := n) k, ((CompTermK.iterTerm α).length : ℝ≥0∞))
          * (ENNReal.ofReal Mk
            * ((ENNReal.ofReal ((n.factorial : ℝ) * M ^ n)) ^ (1 / p.toReal) * S)) := by
        rw [Finset.sum_mul]
    _ = ENNReal.ofReal (extCompConstK n k M)
          * ((ENNReal.ofReal ((n.factorial : ℝ) * M ^ n)) ^ (1 / p.toReal) * S) := by
        have hN : (∑ α ∈ listsUpTo (n := n) k, ((CompTermK.iterTerm α).length : ℝ≥0∞))
            = ENNReal.ofReal ((∑ α ∈ listsUpTo (n := n) k,
                (CompTermK.iterTerm α).length : ℕ) : ℝ) := by
          rw [ENNReal.ofReal_natCast, Nat.cast_sum]
        have hMkC : ENNReal.ofReal (extCompConstK n k M)
            = ENNReal.ofReal ((∑ α ∈ listsUpTo (n := n) k,
                (CompTermK.iterTerm α).length : ℕ) : ℝ) * ENNReal.ofReal Mk := by
          simp only [extCompConstK, hMkdef]
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        rw [hN, hMkC, ← mul_assoc]

/-! ## 4. 定量形式（局部载体，`1 ≤ p < ∞`） -/

set_option maxHeartbeats 2000000 in
/-- **`proposition:ch05-复合Wkp` 的 `1 ≤ p < ∞` 情形（整卡源、笔记载体、定量）**。

这是 `S03g_CompAll` 的统一形式 `ext_exists_wkpENormLoc_comp_le_k_all` 在 `p ≠ ⊤`
时所用的机器；与 `S04k` 的 `ext_exists_wkpENormLoc_comp_le_kck_of_M` 相比，
`u` 的载体从全空间 `MemWkpOn` 换成笔记载体 `extMemWkpOnLoc`（**更弱**，因而是加强），
结论的半范数也相应换成局部载体的 `wkpENormLoc`，常数不变：

```
C = extCompConstK n k M · ((n!·M^n)^{1/p})，只依赖 n, k, p, M。
```

量化顺序：`∃ C, 0 ≤ C ∧ ∀ u hu, ∃ hcomp, ‖u∘Θ‖ ≤ C·‖u‖`（`C` 与 `u` 无关，不交换）。

证明：取 §2 的射流 `s03hCompJetLoc`，用 `wkpENormLoc_eq_jet` 把笔记载体的半范数换成
该射流的半范数，再用 §3 的 `s03h_compJet_loc_norm`，最后把常数
`extCompConstK · (n!·M^n)^{1/p}` 拆成 `ofReal` 的乘积（`ENNReal.ofReal_mul`、
`ENNReal.ofReal_rpow_of_nonneg`）。 -/
theorem s03h_exists_comp_loc {k : ℕ} (hk : 1 ≤ k)
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => (⇑Θ y).ofLp l) γ x| ≤ M)
    (hMΨ : ∀ y ∈ Θ.symm.source, ∀ (j l : Fin n),
      |(fderiv ℝ (⇑Θ.symm) y) (EuclideanSpace.single j 1) l| ≤ M)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc p k Θ.target u),
      ∃ hcomp : extMemWkpOnLoc p k Θ.source (fun x => u (⇑Θ x)),
        wkpENormLoc p k Θ.source (fun x => u (⇑Θ x)) hcomp
          ≤ ENNReal.ofReal C * wkpENormLoc p k Θ.target u hu := by
  refine ⟨extCompConstK n k M * (((n.factorial : ℝ) * M ^ n) ^ (1 / p.toReal)), ?_,
    fun u hu => ?_⟩
  · exact mul_nonneg (s03h_extCompConstK_nonneg (n := n) hM0 k)
      (Real.rpow_nonneg (s03h_factorial_mul_pow_nonneg (n := n) hM0) _)
  · refine ⟨(s03hCompJetLoc (n := n) hk Θ hΘ hΘsymm hM0 hM hMΨ hp1 hp hu).extMemWkpOnLoc, ?_⟩
    rw [wkpENormLoc_eq_jet Θ.open_source hp1 _
      (s03hCompJetLoc (n := n) hk Θ hΘ hΘsymm hM0 hM hMΨ hp1 hp hu)]
    rw [show ENNReal.ofReal
          (extCompConstK n k M * (((n.factorial : ℝ) * M ^ n) ^ (1 / p.toReal)))
        = ENNReal.ofReal (extCompConstK n k M)
            * ((ENNReal.ofReal ((n.factorial : ℝ) * M ^ n)) ^ (1 / p.toReal)) from by
      rw [ENNReal.ofReal_mul (s03h_extCompConstK_nonneg (n := n) hM0 k),
        ENNReal.ofReal_rpow_of_nonneg (s03h_factorial_mul_pow_nonneg (n := n) hM0)
          (by positivity)]]
    rw [mul_assoc]
    exact s03h_compJet_loc_norm (n := n) hk Θ hΘ hΘsymm hM0 hM hMΨ hp1 hp hu

end LeanProject.PDE
