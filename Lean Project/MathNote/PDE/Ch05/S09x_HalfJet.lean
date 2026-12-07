import MathNote.PDE.Ch05.S09w_BndJet
import MathNote.PDE.Ch05.S04q_E0Quant

/-!
# 第 5 章 §9 定理 4：开半空间上的固定公式射流（边界片最后一块）

对应 LaTeX：`contents/Chapter-05/section-09.tex`，`theorem:ch05-更好空间映射`
（L349–431），`\textbf{Step 1}`（L366–379）。

## 一、补的是什么

`S09w_BndJet.lean` 文件头 §三 记下了边界片唯一缺的一块：

```text
记 H⁰ = {0 < y_t}、Hh := (Ψ_l).target ∩ H⁰、Θ := (Ψ_l).symm.restrOpen Hh
（于是 Θ.source = Hh、Θ.target = U ∩ V_l ⊆ U，且 ⇑Θ = ⇑(Ψ_l).symm）。
需要的是一族
    K α := compWkpJet J.jet ⇑(Ψ_l).symm α        (|α| ≤ k)
并证明 K 是 u ∘ Ψ_l^{-1} 在 Θ.source 上的射流（ExtWkpJet 2 k Θ.source (u ∘ Ψ_l^{-1})）。
```

本文件按 **路线 3**（`S09w` §三 第 3 条）把这一块补上：不引入任何新的构造函数，
直接对**显式公式** `K α := compWkpJet J.jet ⇑Θ α` 取 `L^p` 极限。

## 二、证明的路线（笔记 L370 的逐阶算子层的最后一步）

| 步骤 | 内容 | 用到的砖 |
|---|---|---|
| A | 取 `u` 在 `U` 上的定向密度序列 `v m`（`C^∞` 紧支撑，射流 `L^p` 收敛，`1/(m+1)` 速率） | `ext_exists_density_seq_norm`（`S04q`） |
| B | 复合函数 `W m := v m ∘ Θ` 的 `C^k` 性与逐点 Faà di Bruno 公式 | `ext_iterDeriv_comp_eq_sum`（`S04k`） |
| C | 每一阶 `D^α(W m)` 的 `L^p` 界（常数只依赖 `k`、`M`、`C`） | `ext_eLpNorm_compWkpJet_le_ck`（`S04k`） |
| D | `D^α(W m) − K α = compWkpJet (D^β v m − J^β) Θ α`，故差的 `L^p` 范数 `≤ A α / (m+1)` | 同 C + `ext_compWkpJet_sub` |
| E | `L^p` 收敛下弱导数封闭：`K (i::α)` 是 `K α` 沿 `e_i` 在 `Θ.source` 上的弱导数 | `extHasWeakDerivOn.of_tendsto_eLpNorm`（`SobolevInftyLocComplete`） |

这与 `S04s_Fin.lean` 的 `ext_exists_comp_loc_le_k` 走的是同一族砖，区别在于：
那里取极限后只得到**存在**一族代表元（`Classical.choose`），
这里要的是**显式公式** `compWkpJet J.jet ⇑Θ α` 本身就是代表元——因为下游
`S09v.extOpJet_of_pieces_jet_eq_clm` 需要「射流分量 = 固定连续线性算子的像」，
而 `compWkpJet · ⇑Θ α = extCompCLM ⇑Θ α ·` 是**定义上**的公式。

## 三、交付清单

| 内容 | Lean 声明 | 状态 |
|---|---|---|
| `compWkpJet` 的 `[]` 阶分量 | `ext_compWkpJet_nil` | 无条件 |
| `K α` 的 `L^p` 归属（`memLp` 字段） | `ext_compJetLoc_memLp` | 无条件 |
| `K` 的弱导数相容性（`step` 字段） | `ext_compJetLoc_step` | 无条件 |
| **开半空间上的固定公式射流** | `extCompJetLocK` | 无条件 |
| 其逐阶公式 | `extCompJetLocK_jet` | 无条件 |
| **射流分量 = 固定算子的像** | `extCompJetLocK_jet_eq_clm` | 无条件 |
| 上一行的 `∃ T` 形式 | `extCompJetLocK_exists_clm` | 无条件 |
| 开半空间是开集 | `ext_isOpen_extHpos` | 无条件 |
| `D.flat` 的集合形式 | `ext_flat_image` | 无条件 |
| **边界卡复合卡** `Θ`（直接构造） | `extHalfChart` | 无条件 |
| `⇑Θ = ⇑(Ψ_l).symm` / `Θ.source = Hh` / `Θ.target = U ∩ V_l` | `extHalfChart_apply`／`_source`／`_target` | 均为 `rfl` |
| **边界片的固定公式射流（半空间形式）** | `extCompJetLocK_halfChart` | 无条件（除定量常数 `C`、`M`，见 §6.2） |
| 其算子层 / `∃ T` 形式 | `extCompJetLocK_halfChart_eq_clm`／`_exists_clm` | 无条件 |

## 四、陈述对照（§2.5.2）

本文件的对象是 `S09v` §六 那条「`E` 在 `H²` 尺度上连续」的**最后一层**：
`H²` 尺度的连续性按阶拆开之后，边界片所依赖的正是「`u ∘ Ψ_l^{-1}` 在开半空间上
各阶弱导数代表元是输入射流 `(D^β u)_β` 的固定连续线性像」。

* 笔记「`E` 在 `H²` 尺度上连续」 ↔ `T : JetFam n →L[ℝ] (ℝⁿ → ℝ)` 固定（`extCompJetLocK_exists_clm`）；
* 笔记「常数与 `t` 无关」 ↔ `T` 的量词在 `∀ u J` 之外，且不出现 `m`、`v m`；
* 笔记 `γ` 的阶数范围 ↔ `hα : α.length ≤ k`（`k = m+1`）。

**量词顺序**：`∃ T, ∀ u J, jet α = T J.jet`（`T` 在前；**不得交换**）。

**反向检查**：把 `extCompJetLocK_exists_clm` 读回中文 —— 「存在一个只依赖卡 `Θ` 与重指标 `α`
的连续线性算子 `T`，使得对任何 `u`、`u` 在 `U` 上的任何射流 `J`
（`Θ.target ⊆ U`），`u ∘ Θ` 的 `α` 阶弱导数代表元都等于 `T J`」——与笔记 L370
的「`E` 在 `H²` 尺度上连续」逐句一致，且**没有**把「强可测」这一结论搬进来
（那是缺口 A 的分工，见 `S09v` §五）。

## 五、不变式

`Θ : OpenPartialHomeomorph ℝⁿ ℝⁿ` 是**任意**开部分同胚，只要求
`Θ.target ⊆ U`、`⇑Θ` 是 `C^k`、`⇑Θ.symm` 是 `C¹`（于是有换元公式与拟测度保持性）。
取 `Θ := (Ψ_l).symm.restrOpen ((Ψ_l).target ∩ H⁰)` 即得 `S09w` §三 所述的缺口
（`⇑Θ = ⇑(Ψ_l).symm` 是 `rfl`；§5 的 `extHalfChart` 就是这张卡，只是直接构造，
使 `source`／`target`／映射都是定义上想要的形状）。

**额外假设的定量常数**：`C`（`|det DΨ_l|` 的界）、`M`（`Ψ_l^{-1}` 各阶导数的界）、
`hM0 : 0 ≤ M` 是 `ext_eLpNorm_compWkpJet_le_ck` 与 `ext_eLpNorm_comp_le` 所需的定量输入。
它们不属于 `ExtOpData`（`S04w_LinOp` 文件头：「定量常数不出现在结构里，
它们在估计的证明中由这些数据算出」），故以假设形式给出，**没有**把任何结论搬进假设：
本文件证的是「给定这些界，`K` 是射流，且是固定算子的像」。
-/

set_option maxHeartbeats 8000000

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace ch05s09

/-! ## 1. `compWkpJet` 的 `[]` 阶分量

项表 `iterTerm []` 只有一项 `⟨[], []⟩`，其 `Φ`-因子为空乘积 `1`，
故 `compWkpJet g Φ [] = fun x => g [] (Φ x)`。这是 `ExtWkpJet.nil` 字段需要的形状。 -/

/-- **`compWkpJet` 的 `[]` 阶分量**：`compWkpJet g Φ [] = fun x => g [] (Φ x)`。 -/
theorem ext_compWkpJet_nil (g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    compWkpJet g Φ ([] : MultiIndex n) = fun x => g [] (Φ x) := by
  funext x
  simp only [compWkpJet, weakEval]
  rw [show CompTermK.iterTerm ([] : MultiIndex n) = [⟨[], []⟩] from rfl]
  simp [CompTermK.phiProd]

/-! ## 2. `K α` 的 `L^p` 归属（`memLp` 字段）

`K α = compWkpJet J.jet ⇑Θ α`，直接用 `ext_eLpNorm_compWkpJet_le_ck`：
右端是「项数 × (1+⋯+M^k) × C^{1/p} × Σ_β ‖J.jet β‖_{L^p(Θ.target)}」，
其中 `Θ.target ⊆ U` 把 `L^p(Θ.target)` 归到 `L^p(U)`，故有限。 -/

/-- **`K α` 属于 `L^p(Θ.source)`**：`compWkpJet J.jet ⇑Θ α` 在 `Θ.source` 上 `L^p` 可积。

输入射流 `J` 只活在**局部**载体 `U` 上，`Θ.target ⊆ U` 把它搬到 `Θ.target`；
`compWkpJet` 的显式公式的 `L^p` 界由 `ext_eLpNorm_compWkpJet_le_ck` 给出。 -/
theorem ext_compJetLoc_memLp [NeZero n] {k : ℕ}
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Θ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Θ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (J : ExtWkpJet p k U u) (hTU : Θ.target ⊆ U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => Θ y l) γ x| ≤ M)
    {α : MultiIndex n} (hα : α.length ≤ k) :
    MemLp (compWkpJet J.jet (⇑Θ) α) p (volume.restrict Θ.source) := by
  classical
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  have hdet := ext_hasFDerivAt_symm_of_contDiffOn Θ hΘsymm
  have hqmp := ext_quasiMeasurePreserving_chart Θ hdet
  -- 输入射流在 `Θ.target` 上的 `L^p` 归属（`Θ.target ⊆ U`）
  have hJmemLp : ∀ β : MultiIndex n, β.length ≤ k →
      MemLp (J.jet β) p (volume.restrict Θ.target) := fun β hβ =>
    (J.memLp β hβ).mono_measure (Measure.restrict_mono hTU le_rfl)
  have hSJ_lt : (∑ β ∈ listsUpTo (n := n) k,
      eLpNorm (J.jet β) p (volume.restrict Θ.target)) < ⊤ :=
    ENNReal.sum_lt_top.2 (fun β hβ => hJmemLp β (mem_listsUpTo.mp hβ))
  refine lt_of_le_of_lt
    (ext_eLpNorm_compWkpJet_le_ck Θ hΘ hqmp hdet hC hCtop hp1 hp0 hp hJmemLp hM0 hM hα) ?_
  refine ENNReal.mul_lt_top ?_ ?_
  · rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_lt_top
  · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCtop) hSJ_lt

/-! ## 3. `K` 的弱导数相容性（`step` 字段）

这是本文件的主体。给定 `is`、`i`、`(i :: is).length ≤ k`，要证

```text
extHasWeakDerivOn (K is) (K (i :: is)) Θ.source i 。
```

按路线 3：取密度序列 `v m`，令 `W m := v m ∘ Θ`；则

* `D^α(W m) = compWkpJet (D^β v m) Θ α`（逐点 Faà di Bruno，Step B）；
* `D^α(W m) − K α = compWkpJet (D^β v m − J^β) Θ α`（Step D，线性性）；
* 右端的 `L^p(Θ.source)` 范数 `≤ A α · N/(m+1) → 0`（Steps C、E 与密度序列的速率）；
* `D^α(W m)` 以 `D^{i::α}(W m)` 为 `e_i` 方向的弱导数（经典导数）；
* 由 `extHasWeakDerivOn.of_tendsto_eLpNorm` 把弱导数传过 `L^p` 极限（Step F）。 -/

set_option maxHeartbeats 8000000 in
/-- **`K` 的弱导数相容性**：`compWkpJet J.jet ⇑Θ (i :: is)` 是
`compWkpJet J.jet ⇑Θ is` 沿 `e_i` 在开集 `Θ.source` 上的局部弱导数。

证明按路线 3：密度序列 + 显式公式的 `L^p` 界 + `L^p` 极限传递弱导数。 -/
theorem ext_compJetLoc_step [NeZero n] {k : ℕ}
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Θ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Θ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k U u)
    (hTU : Θ.target ⊆ U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => Θ y l) γ x| ≤ M)
    {is : MultiIndex n} (i : Fin n) (his : (i :: is).length ≤ k) :
    extHasWeakDerivOn (compWkpJet J.jet (⇑Θ) is)
      (compWkpJet J.jet (⇑Θ) (i :: is)) Θ.source i := by
  classical
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  have hdet := ext_hasFDerivAt_symm_of_contDiffOn Θ hΘsymm
  have hqmp := ext_quasiMeasurePreserving_chart Θ hdet
  have hlen : is.length ≤ k := by
    simp only [List.length_cons] at his
    omega
  have hlen1 : is.length + 1 ≤ k := by
    simp only [List.length_cons] at his
    omega
  -- 输入射流在 `Θ.target` 上的 `L^p` 归属
  have hJmemLp : ∀ β : MultiIndex n, β.length ≤ k →
      MemLp (J.jet β) p (volume.restrict Θ.target) := fun β hβ =>
    (J.memLp β hβ).mono_measure (Measure.restrict_mono hTU le_rfl)
  have hSJ_lt : (∑ β ∈ listsUpTo (n := n) k,
      eLpNorm (J.jet β) p (volume.restrict Θ.target)) < ⊤ :=
    ENNReal.sum_lt_top.2 (fun β hβ => hJmemLp β (mem_listsUpTo.mp hβ))
  -- 两个常数（与 `m`、`α` 都无关）
  set Mk : ℝ := ∑ j ∈ Finset.range (k + 1), M ^ j with hMkdef
  set Nv : ℝ := ((listsUpTo (n := n) k).card : ℝ) with hNvdef

  -- ═══ Step A：`U` 上的定向密度序列（`ext_exists_density_seq_norm`）═══
  obtain ⟨v, hvcd, hvc, hconv, -⟩ :=
    ext_exists_density_seq_norm (n := n) hUo hUb hC1 hp1 hp J.extMemWkpOnLoc

  -- ═══ Step B：`W m := v m ∘ Θ` 的 `C^k` 性与逐点 Faà di Bruno ═══
  set Wf : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m x => v m (Θ x) with hWfdef
  have hvt : ∀ m, ContDiffOn ℝ (k : ℕ∞) (v m) Θ.target := fun m =>
    ((contDiffOn_univ (𝕜 := ℝ) (f := v m)).2 (hvcd m)).mono (Set.subset_univ _) |>.of_le
      (by simp)
  have hWcd : ∀ m, ContDiffOn ℝ (k : ℕ∞) (Wf m) Θ.source := fun m =>
    (hvt m).comp hΘ (fun x hx => Θ.map_source hx)
  have hWform : ∀ (m : ℕ) (α : MultiIndex n), α.length ≤ k → ∀ x ∈ Θ.source,
      iterDeriv (Wf m) α x = compWkpJet (fun β => iterDeriv (v m) β) (⇑Θ) α x := by
    intro m α hα x hx
    have h := ext_iterDeriv_comp_eq_sum (W := Θ.source) (B := Θ.target)
      Θ.open_source Θ.open_target hΘ (hvt m) (fun y hy => Θ.map_source hy) α hα x hx
    rw [h]
    simp only [compWkpJet, CompTermK.eval, weakEval]

  -- ═══ Step C：光滑层各阶在 `L^p(Θ.target)` 中 ═══
  have hmemT : ∀ (m : ℕ) (β : MultiIndex n), β.length ≤ k →
      MemLp (iterDeriv (v m) β) p (volume.restrict Θ.target) := by
    intro m β _
    have hcont : Continuous (fun x => iterDeriv (v m) β x) :=
      (contDiff_iterDeriv (hvcd m) β).continuous
    have hsupp : HasCompactSupport (fun x => iterDeriv (v m) β x) :=
      hasCompactSupport_iterDeriv (hvc m) β
    obtain ⟨B, hB⟩ := hsupp.exists_bound_of_continuous hcont
    exact (memLp_of_bounded_of_hasCompactSupport (le_trans (norm_nonneg _) (hB 0))
      hcont.aestronglyMeasurable hB hsupp).mono_measure Measure.restrict_le_self
  have hS_lt : ∀ m, (∑ β ∈ listsUpTo (n := n) k,
      eLpNorm (iterDeriv (v m) β) p (volume.restrict Θ.target)) < ⊤ := fun m =>
    ENNReal.sum_lt_top.2 (fun β hβ => hmemT m β (mem_listsUpTo.mp hβ))

  -- ═══ Step D：密度序列的射流在 `L^p(U)` 上收敛到 `J.jet` ═══
  have hconvU : ∀ (m : ℕ) (β : MultiIndex n), β.length ≤ k →
      eLpNorm (fun x => iterDeriv (v m) β x - J.jet β x) p (volume.restrict U)
        ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    intro m β hβ
    -- 密度序列逼近的是 `extWkpJetOf J.extMemWkpOnLoc`，用射流唯一性换成 `J`
    have hJae : (extWkpJetOf J.extMemWkpOnLoc).jet β =ᵐ[volume.restrict U] J.jet β :=
      ExtWkpJet.eq_jet hUo hp1 (extWkpJetOf J.extMemWkpOnLoc) J β hβ
    have hae : (fun x => iterDeriv (v m) β x - J.jet β x)
        =ᵐ[volume.restrict U]
        (fun x => iterDeriv (v m) β x - (extWkpJetOf J.extMemWkpOnLoc).jet β x) := by
      filter_upwards [hJae] with x hx
      rw [hx]
    rw [eLpNorm_congr_ae hae]
    exact (hconv m β hβ).le
  -- 差的和的界：`N/(m+1)`
  have hSdiff_le : ∀ m, (∑ β ∈ listsUpTo (n := n) k,
      eLpNorm (fun x => iterDeriv (v m) β x - J.jet β x) p
        (volume.restrict Θ.target))
        ≤ ENNReal.ofReal (Nv * (1 / ((m : ℝ) + 1))) := by
    intro m
    have hterm : ∀ β ∈ listsUpTo (n := n) k,
        eLpNorm (fun x => iterDeriv (v m) β x - J.jet β x) p
          (volume.restrict Θ.target) ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
      intro β hβ
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono hTU le_rfl)).trans
        (hconvU m β (mem_listsUpTo.mp hβ))
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hNvdef, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

  -- ═══ Step E：差的显式公式表示（a.e.）═══
  have hdiff_ae : ∀ (m : ℕ) (α : MultiIndex n), α.length ≤ k →
      (iterDeriv (Wf m) α - compWkpJet J.jet (⇑Θ) α)
        =ᵐ[volume.restrict Θ.source]
        (fun x => compWkpJet (fun β z => iterDeriv (v m) β z - J.jet β z) (⇑Θ) α x) := by
    intro m α hα
    refine (ae_restrict_iff' Θ.open_source.measurableSet).2
      (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Pi.sub_apply, hWform m α hα x hx]
    exact congrFun (ext_compWkpJet_sub (fun β z => iterDeriv (v m) β z) J.jet (⇑Θ) α) x

  -- ═══ Step E：差的 `L^p` 界 `≤ A α · N/(m+1)` ═══
  have hdiff_est : ∀ (m : ℕ) (α : MultiIndex n), α.length ≤ k →
      eLpNorm (iterDeriv (Wf m) α - compWkpJet J.jet (⇑Θ) α) p
        (volume.restrict Θ.source)
        ≤ (((CompTermK.iterTerm α).length : ℝ≥0∞) *
            (ENNReal.ofReal Mk * C ^ (1 / p.toReal))) *
          ENNReal.ofReal (Nv * (1 / ((m : ℝ) + 1))) := by
    intro m α hα
    rw [eLpNorm_congr_ae (hdiff_ae m α hα)]
    have h1 := ext_eLpNorm_compWkpJet_le_ck Θ hΘ hqmp hdet hC hCtop hp1 hp0 hp
      (g := fun β z => iterDeriv (v m) β z - J.jet β z)
      (fun β hβ => (hmemT m β hβ).sub (hJmemLp β hβ)) hM0 hM hα
    refine h1.trans ?_
    calc ((CompTermK.iterTerm α).length : ℝ≥0∞) *
          (ENNReal.ofReal Mk * (C ^ (1 / p.toReal) *
            ∑ β ∈ listsUpTo (n := n) k,
              eLpNorm (fun x => iterDeriv (v m) β x - J.jet β x) p
                (volume.restrict Θ.target)))
        ≤ ((CompTermK.iterTerm α).length : ℝ≥0∞) *
            (ENNReal.ofReal Mk * (C ^ (1 / p.toReal) *
              ENNReal.ofReal (Nv * (1 / ((m : ℝ) + 1))))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hSdiff_le m)))
      _ = (((CompTermK.iterTerm α).length : ℝ≥0∞) *
            (ENNReal.ofReal Mk * C ^ (1 / p.toReal))) *
          ENNReal.ofReal (Nv * (1 / ((m : ℝ) + 1))) := by
          rw [mul_assoc, mul_assoc]

  -- ═══ Step C：`D^α(W m)` 本身的 `L^p` 界 ═══
  have hcomp_est : ∀ (m : ℕ) (α : MultiIndex n), α.length ≤ k →
      eLpNorm (fun x => iterDeriv (Wf m) α x) p (volume.restrict Θ.source)
        ≤ ((CompTermK.iterTerm α).length : ℝ≥0∞) *
            (ENNReal.ofReal Mk * (C ^ (1 / p.toReal) *
              ∑ β ∈ listsUpTo (n := n) k,
                eLpNorm (iterDeriv (v m) β) p (volume.restrict Θ.target))) := by
    intro m α hα
    have hae : (fun x => iterDeriv (Wf m) α x)
        =ᵐ[volume.restrict Θ.source]
        (fun x => compWkpJet (fun β => iterDeriv (v m) β) (⇑Θ) α x) :=
      (ae_restrict_iff' Θ.open_source.measurableSet).2
        (Filter.Eventually.of_forall fun x hx => hWform m α hα x hx)
    rw [eLpNorm_congr_ae hae]
    exact ext_eLpNorm_compWkpJet_le_ck Θ hΘ hqmp hdet hC hCtop hp1 hp0 hp (hmemT m) hM0 hM hα
  have hWmem : ∀ (m : ℕ) (α : MultiIndex n), α.length ≤ k →
      MemLp (iterDeriv (Wf m) α) p (volume.restrict Θ.source) := by
    intro m α hα
    refine lt_of_le_of_lt (hcomp_est m α hα) ?_
    refine ENNReal.mul_lt_top ?_ ?_
    · rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_lt_top
    · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCtop) (hS_lt m)

  -- ═══ Step F 的前置：`K α` 的 `L^p` 归属 ═══
  have hmem_formula : ∀ (α : MultiIndex n), α.length ≤ k →
      MemLp (compWkpJet J.jet (⇑Θ) α) p (volume.restrict Θ.source) :=
    fun α hα => ext_compJetLoc_memLp Θ hΘ hΘsymm hC hCtop hp1 hp J hTU hM0 hM hα

  -- ═══ Step F：`D^α(W m) → K α` 于 `L^p(Θ.source)` ═══
  have hconv_formula : ∀ (α : MultiIndex n), α.length ≤ k →
      Tendsto (fun m => eLpNorm (iterDeriv (Wf m) α - compWkpJet J.jet (⇑Θ) α) p
        (volume.restrict Θ.source)) atTop (𝓝 0) := by
    intro α hα
    have hA_top : (((CompTermK.iterTerm α).length : ℝ≥0∞) *
        (ENNReal.ofReal Mk * C ^ (1 / p.toReal))) ≠ ⊤ := by
      refine ENNReal.mul_ne_top ?_ ?_
      · rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_ne_top
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCtop).ne
    -- `ofReal (N/(m+1)) → 0`
    have h1 : Tendsto (fun m : ℕ => ENNReal.ofReal (Nv * (1 / ((m : ℝ) + 1)))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun m : ℕ => Nv * (1 / ((m : ℝ) + 1))) atTop (𝓝 (Nv * 0)) :=
        tendsto_const_nhds.mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h3 := (ENNReal.continuous_ofReal.tendsto (Nv * 0)).comp h2
      simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using h3
    have h4 : Tendsto (fun m : ℕ => (((CompTermK.iterTerm α).length : ℝ≥0∞) *
        (ENNReal.ofReal Mk * C ^ (1 / p.toReal))) *
          ENNReal.ofReal (Nv * (1 / ((m : ℝ) + 1)))) atTop (𝓝 0) := by
      have h5 := ((ENNReal.continuous_const_mul hA_top).tendsto (0 : ℝ≥0∞)).comp h1
      simpa only [Function.comp_def, mul_zero] using h5
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4
      (fun m => bot_le) (fun m => hdiff_est m α hα)

  -- ═══ Step F：把弱导数传过 `L^p` 极限 ═══
  exact extHasWeakDerivOn.of_tendsto_eLpNorm hp1
    (fun m => ext_hasWeakDerivOn_iterDeriv_of_contDiffOn Θ.open_source (hWcd m) hlen1 i)
    (fun m => hWmem m is hlen)
    (fun m => hWmem m (i :: is) his)
    (hmem_formula is hlen)
    (hmem_formula (i :: is) his)
    (hconv_formula is hlen)
    (hconv_formula (i :: is) his)

/-! ## 4. 开半空间上的固定公式射流

把 §1–§3 打包成 `ExtWkpJet p k Θ.source (fun y => u (Θ y))`，
其 `jet` 就是题目要求的显式公式 `K α := compWkpJet J.jet ⇑Θ α`。 -/

/-- **开半空间（更一般地，任意 `C^k` 卡）上的固定公式射流**。

输入：`J : ExtWkpJet p k U u`（局部载体 `U` 上的射流）、开部分同胚 `Θ` 且
`Θ.target ⊆ U`。输出：`u ∘ Θ` 在 `Θ.source` 上的射流，各阶代表元是**显式公式**

```text
K α := compWkpJet J.jet ⇑Θ α        （Faà di Bruno 项表上的有限和）
```

因此 `K` 只依赖**输入射流** `J.jet` 与**固定卡** `Θ`，不含任何 `Classical.choose`。
取 `Θ := (Ψ_l).symm.restrOpen ((Ψ_l).target ∩ H⁰)` 即得 `S09w` §三 的缺口
（此时 `⇑Θ = ⇑(Ψ_l).symm`、`Θ.source = (Ψ_l).target ∩ H⁰`、`Θ.target = U ∩ V_l`）。 -/
noncomputable def extCompJetLocK [NeZero n] {k : ℕ}
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Θ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Θ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k U u)
    (hTU : Θ.target ⊆ U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => Θ y l) γ x| ≤ M) :
    ExtWkpJet p k Θ.source (fun y => u (Θ y)) where
  jet := compWkpJet J.jet (⇑Θ)
  nil := by
    rw [ext_compWkpJet_nil]
    funext x
    show J.jet [] (Θ x) = u (Θ x)
    rw [J.nil]
  memLp := fun is his => ext_compJetLoc_memLp Θ hΘ hΘsymm hC hCtop hp1 hp J hTU hM0 hM his
  step := fun is i his =>
    ext_compJetLoc_step Θ hΘ hΘsymm hC hCtop hp1 hp hUo hUb hC1 J hTU hM0 hM i his

/-- **`extCompJetLocK` 的逐阶公式**：`α` 阶分量就是 `compWkpJet J.jet ⇑Θ α`。 -/
theorem extCompJetLocK_jet [NeZero n] {k : ℕ}
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Θ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Θ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k U u)
    (hTU : Θ.target ⊆ U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => Θ y l) γ x| ≤ M)
    (α : MultiIndex n) :
    (extCompJetLocK Θ hΘ hΘsymm hC hCtop hp1 hp hUo hUb hC1 J hTU hM0 hM).jet α
      = compWkpJet J.jet (⇑Θ) α := rfl

/-- **射流分量 = 固定连续线性算子的像**：
`(extCompJetLocK …).jet α = extCompCLM ⇑Θ α J.jet`。

右端的 `extCompCLM ⇑Θ α`（`S09v:470`）只依赖卡 `Θ` 与重指标 `α`，
**与输入函数 `u`、输入射流 `J`、参数 `M`、`C`、密度序列 `v m` 都无关**。
这是接 `extOpJet_of_pieces_jet_eq_clm` 所需的「固定公式」性质。 -/
theorem extCompJetLocK_jet_eq_clm [NeZero n] {k : ℕ}
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Θ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Θ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k U u)
    (hTU : Θ.target ⊆ U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => Θ y l) γ x| ≤ M)
    (α : MultiIndex n) :
    (extCompJetLocK Θ hΘ hΘsymm hC hCtop hp1 hp hUo hUb hC1 J hTU hM0 hM).jet α
      = extCompCLM (⇑Θ) α J.jet := by
  rw [extCompJetLocK_jet, extCompCLM_apply]

/-- **固定公式射流的算子形式（`∃ T` 版）**：存在只依赖卡 `Θ` 与重指标 `α` 的
连续线性算子 `T`，使得对**一切**输入函数 `u`、射流 `J`（`Θ.target ⊆ U`），
`u ∘ Θ` 的 `α` 阶弱导数代表元都等于 `T J.jet`。

`T = extCompCLM ⇑Θ α` 不依赖 `u`、`J`，也不依赖 `M`、`C` 与密度序列——
这正是笔记 L370「`E` 在 `H²` 尺度上连续」在边界片上的逐阶形式。 -/
theorem extCompJetLocK_exists_clm [NeZero n] {k : ℕ}
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Θ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Θ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U)
    (hTU : Θ.target ⊆ U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => Θ y l) γ x| ≤ M)
    (α : MultiIndex n) :
    ∃ T : JetFam n →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ),
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (J : ExtWkpJet p k U u),
        (extCompJetLocK Θ hΘ hΘsymm hC hCtop hp1 hp hUo hUb hC1 J hTU hM0 hM).jet α
          = T J.jet :=
  ⟨extCompCLM (⇑Θ) α, fun _ J => extCompJetLocK_jet_eq_clm Θ hΘ hΘsymm hC hCtop hp1 hp
    hUo hUb hC1 J hTU hM0 hM α⟩

/-! ## 5. 边界卡 `(Ψ_l).symm.restrOpen ((Ψ_l).target ∩ H⁰)` 的专门化

`S09w_BndJet.lean` §三 把缺口的位置写成

```text
记 H⁰ = {0 < y_t}（extHpos n）、Hh := (Ψ_l).target ∩ H⁰、
Θ := (Ψ_l).symm.restrOpen Hh（于是 Θ.source = Hh、Θ.target = U ∩ V_l ⊆ U，
且 ⇑Θ = ⇑(Ψ_l).symm）。
```

本节把这三条断言在 Lean 里核实（`extHalfChart_apply`／`_source`／`_target`），
再把 §4 的 `extCompJetLocK` 实例化到这张卡上。

卡 `Θ` 用**直接构造**（而不是 `OpenPartialHomeomorph.restrOpen`）：
`restrOpen` 给出的 `source` 是 `e.source ∩ s`、`target` 是 `e.target ∩ e.symm ⁻¹' s`，
需要额外的集合等式才能化成想要的样子；直接构造让 `source`、`target`、`⇑Θ`
**定义上**就是 `Hh`、`U ∩ V_l`、`⇑(Ψ_l).symm`，于是上面三条断言都是 `rfl`，
下游的 `hTU`、`hM`、`hC` 也都直接对得上。 -/

/-- 开半空间 `H⁰ = {0 < y_t}` 是开集。 -/
theorem ext_isOpen_extHpos [NeZero n] : IsOpen (extHpos n) :=
  isOpen_lt continuous_const (by fun_prop)

/-- `D.flat l` 的集合形式：`(Ψ_l) '' (U ∩ V_l) = (Ψ_l).target ∩ H⁰`。

（`D.flat l` 的右端写成 `{y | y ∈ (Ψ_l).target ∧ 0 < y_t}`，与
`(Ψ_l).target ∩ extHpos n` 是同一个集合。） -/
theorem ext_flat_image [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k) (l : Fin D.L) :
    (D.Ψ l) '' (D.U ∩ D.V l) = (D.Ψ l).target ∩ extHpos n := by
  have h := D.flat l
  rw [h]
  ext y
  simp [extHpos]

/-- **边界卡诱导的复合卡** `Θ`：映射 `⇑(Ψ_l).symm`、源 `(Ψ_l).target ∩ H⁰`、靶 `U ∩ V_l`。

（`S09w` §三 写的是 `Θ := (Ψ_l).symm.restrOpen Hh`；本定义与它给出同一张卡，
但 `source`／`target`／映射都是定义上的目标形状。） -/
noncomputable def extHalfChart [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k) (l : Fin D.L) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) where
  toFun := ⇑((D.Ψ l).symm)
  invFun := ⇑(D.Ψ l)
  source := (D.Ψ l).target ∩ extHpos n
  target := D.U ∩ D.V l
  map_source' := by
    rintro y hy
    rw [← ext_flat_image D l] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have h1 : ⇑(D.Ψ l).symm (⇑(D.Ψ l) x) = x :=
      (D.Ψ l).left_inv ((Set.inter_subset_right.trans (D.Vsub l)) hx)
    rw [h1]
    exact hx
  map_target' := by
    rintro x hx
    rw [← ext_flat_image D l]
    exact ⟨x, hx, rfl⟩
  left_inv' := by
    rintro y hy
    exact (D.Ψ l).right_inv (Set.inter_subset_left hy)
  right_inv' := by
    rintro x hx
    exact (D.Ψ l).left_inv ((Set.inter_subset_right.trans (D.Vsub l)) hx)
  continuousOn_toFun := (D.Ψ l).continuousOn_invFun.mono Set.inter_subset_left
  continuousOn_invFun :=
    (D.Ψ l).continuousOn_toFun.mono (Set.inter_subset_right.trans (D.Vsub l))
  open_source := (D.Ψ l).open_target.inter (ext_isOpen_extHpos (n := n))
  open_target := D.Uopen.inter (D.hVo l)

/-- `extHalfChart` 的映射**就是** `(Ψ_l).symm`（`S09w` §三 的「`⇑Θ = ⇑(Ψ_l).symm`」）。 -/
theorem extHalfChart_apply [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k) (l : Fin D.L)
    (y : EuclideanSpace ℝ (Fin n)) :
    extHalfChart D l y = (D.Ψ l).symm y := rfl

/-- `extHalfChart` 的源是开半空间 `Hh = (Ψ_l).target ∩ H⁰`。 -/
theorem extHalfChart_source [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k) (l : Fin D.L) :
    (extHalfChart D l).source = (D.Ψ l).target ∩ extHpos n := rfl

/-- `extHalfChart` 的靶是 `U ∩ V_l`（`S09w` §三 的「`Θ.target = U ∩ V_l`」）。 -/
theorem extHalfChart_target [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k) (l : Fin D.L) :
    (extHalfChart D l).target = D.U ∩ D.V l := rfl

/-- `extHalfChart` 的靶含于 `U`（`hTU` 所需的形状）。 -/
theorem extHalfChart_target_subset [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (l : Fin D.L) : (extHalfChart D l).target ⊆ D.U := by
  rw [extHalfChart_target]
  exact Set.inter_subset_left

/-- **边界片的固定公式射流（半空间形式）**：
`u ∘ Ψ_l^{-1}` 在 `Θ.source = (Ψ_l).target ∩ H⁰` 上的射流，各阶分量就是显式
Faà di Bruno 公式

```text
K α := compWkpJet J.jet ⇑(Ψ_l).symm α        （|α| ≤ k）
```

这是 `S09w_BndJet.lean` §三 所述缺口的**直接补齐**：`K` 只依赖输入射流 `J.jet`
与固定卡 `Ψ_l`，不含 `Classical.choose`，故 `K α = extCompCLM ⇑(Ψ_l).symm α J.jet`
是「固定连续线性像」，可直接接 `S09v.extOpJet_of_pieces_jet_eq_clm`。

`C`（逆映射 Jacobi 行列式的 `L^∞` 界）、`hCtop`、`M`（卡的各阶导数界）与 `hM0`
是定量常数；它们**不在** `ExtOpData` 里（`S04w_LinOp` 文件头：定量常数由数据算出，
不由结构携带），故在这里作为假设给出。 -/
noncomputable def extCompJetLocK_halfChart [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (l : Fin D.L)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u)
    {C : ℝ≥0∞}
    (hC : ∀ y ∈ D.U ∩ D.V l, ENNReal.ofReal |(fderiv ℝ (⇑(D.Ψ l)) y).det| ≤ C)
    (hCtop : C ≠ ⊤) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (c : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ (D.Ψ l).target ∩ extHpos n →
        |iterDeriv (fun y => (D.Ψ l).symm y c) γ x| ≤ M) :
    ExtWkpJet (2 : ℝ≥0∞) k ((D.Ψ l).target ∩ extHpos n) (fun y => u ((D.Ψ l).symm y)) :=
  extCompJetLocK (extHalfChart D l)
    (((D.Ψscd l).mono Set.inter_subset_left).of_le (by simp))
    (((D.Ψcd l).mono (Set.inter_subset_right.trans (D.Vsub l))).of_le (by simp))
    hC hCtop (by norm_num) (by norm_num) D.Uopen hUb hC1 J
    (extHalfChart_target_subset D l) hM0 hM

/-- **边界片的算子层（半空间形式）**：`u ∘ Ψ_l^{-1}` 在 `(Ψ_l).target ∩ H⁰` 上的
`α` 阶弱导数代表元是输入射流 `J.jet` 的固定连续线性像 `extCompCLM ⇑(Ψ_l).symm α`。

算子只依赖卡 `Ψ_l` 与 `α`，**与 `u`、`J`、`C`、`M` 无关**。 -/
theorem extCompJetLocK_halfChart_eq_clm [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (l : Fin D.L)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u)
    {C : ℝ≥0∞}
    (hC : ∀ y ∈ D.U ∩ D.V l, ENNReal.ofReal |(fderiv ℝ (⇑(D.Ψ l)) y).det| ≤ C)
    (hCtop : C ≠ ⊤) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (c : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ (D.Ψ l).target ∩ extHpos n →
        |iterDeriv (fun y => (D.Ψ l).symm y c) γ x| ≤ M)
    (α : MultiIndex n) :
    (extCompJetLocK_halfChart D l hUb hC1 J hC hCtop hM0 hM).jet α
      = extCompCLM (⇑((D.Ψ l).symm)) α J.jet := rfl

/-- **边界片算子层的形式（`∃ T` 版）**：存在只依赖卡 `Ψ_l` 与重指标 `α` 的连续线性算子
`T`，使得对**一切** `u`、`J`（以及一切定量常数 `C`、`M`），
`u ∘ Ψ_l^{-1}` 的 `α` 阶弱导数代表元都等于 `T J.jet`。 -/
theorem extCompJetLocK_halfChart_exists_clm [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (l : Fin D.L)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {C : ℝ≥0∞}
    (hC : ∀ y ∈ D.U ∩ D.V l, ENNReal.ofReal |(fderiv ℝ (⇑(D.Ψ l)) y).det| ≤ C)
    (hCtop : C ≠ ⊤) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (c : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ (D.Ψ l).target ∩ extHpos n →
        |iterDeriv (fun y => (D.Ψ l).symm y c) γ x| ≤ M)
    (α : MultiIndex n) :
    ∃ T : JetFam n →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ),
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u),
        (extCompJetLocK_halfChart D l hUb hC1 J hC hCtop hM0 hM).jet α = T J.jet :=
  ⟨extCompCLM (⇑((D.Ψ l).symm)) α,
    fun _ J => extCompJetLocK_halfChart_eq_clm D l hUb hC1 J hC hCtop hM0 hM α⟩

/-! ## 6. 状态：本文件交付了什么、边界片整条链还差什么

### 6.1 已交付（本文件）

* **§1–§4**：`ExtWkpJet 2 k Θ.source (fun y => u (Θ y))` 的构造（路线 3），
  `jet α = compWkpJet J.jet ⇑Θ α`，且该分量等于 `extCompCLM ⇑Θ α J.jet`
  （`extCompJetLocK_jet_eq_clm`）——即「固定公式」性质。
* **§5**：`Θ := (Ψ_l).symm.restrOpen ((Ψ_l).target ∩ H⁰)` 的专门化：
  `Θ.source = Hh`、`Θ.target = U ∩ V_l`、`⇑Θ = ⇑(Ψ_l).symm`，
  以及 `K α = extCompCLM ⇑(Ψ_l).symm α J.jet` 的算子形式与 `∃ T` 形式。

### 6.2 边界片整条链还差什么（不在本文件范围）

要把 `D.piece i u = θ_i · (reflect (halfFun i l u) ∘ Ψ_l)` 接到
`extOpJet_of_pieces_jet_eq_clm`，除本文件的 `K` 之外还需要：

1. **`halfFun i l u` 在 `H⁰` 上的射流**：把 §5 的 `K`（载体 `Hh = (Ψ_l).target ∩ H⁰`）
   乘上 `χ i`（Leibniz 层，`chi` 是 `C^∞` 紧支撑且 `tsupport (χ i) ⊆ (Ψ_l).target`），
   再用零延拓（`extHasWeakDerivOn.of_tsupport_subset`）从 `Hh` 搬到 `H⁰`；
   注意 `halfFun` 在 `{y_t ≤ 0}` 上为 `0`，故零延拓合法。
2. **反射层**：`extReflJetK`（`S09w`，阶数 `k` 版）作用在第 1 步的射流上，
   得到 `reflectHalfSpace k D.c (halfFun i l u)` 在全空间上的射流（需各阶支撑含于 `H⁰`）。
3. **外层复合**：`extCompJetKck`（`S04k`）作用在第 2 步的全空间射流上，
   给出 `reflect … ∘ Ψ_l` 在 `(Ψ_l).source` 上的射流；最后乘 `θ_i`（Leibniz 层）。
   这一步需要 `C`（逆 Jacobi 行列式界）、`hCtop`、`hfinT`（`volume Θ.target ≠ ⊤`，
   由 `U` 有界给出）与 `M`（卡的各阶导数界，由 `D.Ψcd` 在紧集上的有界性给出），
   它们**都不在** `ExtOpData` 中（`S04w_LinOp` 文件头：「定量常数不出现在结构里，
   它们在估计的证明中由这些数据算出」），因此第 3 步先要把这些常数从
   `D.Uopen`、`hUb`、`D.Ψcd`、`D.Ψscd` 算出来（约 100–150 行）。
-/

end ch05s09

end LeanProject.PDE
