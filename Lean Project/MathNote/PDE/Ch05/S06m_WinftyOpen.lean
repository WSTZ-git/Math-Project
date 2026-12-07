import MathNote.PDE.Ch05.S01_Holder
import MathNote.PDE.Ch05.S06e_Final

/-!
# §5.6 `theorem:ch05-Winfty光滑性` (1)：**任意开集**上的 `C^∞(U)` 代表元

对应 LaTeX：`contents/Chapter-05/section-06.tex`

* `theorem:ch05-Winfty光滑性` (1)（陈述 L1423–1434，证明 L1437–1449）：
  `W^{∞,p}(U)` 的每个等价类都有 `C^∞(U)` 的代表；**任意开集** `U`，
  既不要求 `U` 有界，也不要求 `∂U` 为 `C^∞`。
* `theorem:ch05-Winfty光滑性` (1)+(2)（同一环境的完整重述）：`s06m_winfty`。

## 为什么另立文件

`Ch05/S06e_Final.lean` 的 `s06e_winfty` 用 `MemCinftyClosure U`（即 $C^\infty(\overline U)$）
作载体，因此它的 (1) 额外带 `IsBounded U` 与 `∀ k, IsCkBoundary U k`。这比笔记 (1) 的
$C^\infty(U)$ 代表元**强**：`s06e_winfty` 实际证明的是笔记 (2) 需要的有界光滑区域情形
（(2) 的两个方向在 `s06e_exists_memCinftyClosure`、`s06e_memSobolevInftyOnLoc_of_memCinftyClosure`）。
本文件把 (1) 做成笔记原样（任意开集、$C^\infty(U)$ 载体），(2) 仍由 S06e 的两条声明承担。

## 笔记 (1) 证明里的缺口与补法

笔记 (1)（L1437–1449）的论证是：对每个 $x_0\in U$ 取球 $B\Subset U$、每个 $m$ 取
$k>n/p$ 且 $k-[\frac np]-1\ge m$，由一般 Sobolev 不等式得 $u|_B\in C^m(\overline B)$，
于是 "u\in C^m(B)"；再由 $m$、$x_0$ 的任意性得 $u\in C^\infty(U)$。

**缺口**：每个球 $B$ 上得到的 $C^m$ 代表元可以**互不相同**，笔记没有说明它们来自**同一个**
函数。$u$ 作为 $L^p(U)$ 的元素只有一个 a.e. 等价类，但 "u\in C^m(B)" 是逐点的断言，
不能由 "每个球上存在一个代表元" 直接得到（这正是 "逐块各取一个代表元" 的陷阱）。
本文件补上 "同一性"：

1. `s06m_exists_memCinftyU_ball`：每个**好球**（`Metric.closedBall c r ⊆ U`）上存在
   `C^∞` 代表元。球有界、边界 $C^\infty$，故可直接用 `s06e_exists_memCinftyClosure`；
   这一步正是笔记 L1445–1448 引用的那个结论（其内部按 `p`、`n/p` 是否为整数分情形）。
2. `s06m_exists_memCinftyU_rep_of_cover`：**可数开覆盖上的拼接**。关键事实：
   两个代表元都在**开集** $B_i\cap B_j$ 上连续且都 a.e. 等于 $u$，故由
   `MeasureTheory.Measure.eqOn_open_of_ae_eq` 在该开集上**处处**相等
   （开集上的连续函数 a.e. 相等 ⟹ 逐点相等）。
   于是 "每点取一个覆盖球、取该球代表元在该点的值" 给出**同一个**函数 $u'$，
   且 $u'$ 在每个 $B_i$ 上恰等于 $v_i$，故 $u'\in C^\infty(U)$；
   $u'$ 与 $u$ 的差集含于可数多个零测集之并，故 $u'=u$ a.e.。
3. 覆盖存在性：可数稠密集的球心 + 半径 $(m+1)^{-1}$ 的 "好球" 覆盖 $U$
   （与 `WeakDeriv/LipschitzOnRep.lean`、`Ch05/S06k_AeDiff.lean` 的覆盖构造同构）。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| 球的边界对一切 `k` 为 `C^k`（含 `k = 0`） | `s06m_isCkBoundary_ball` |
| 单个好球上的 `C^∞` 代表元 | `s06m_exists_memCinftyU_ball` |
| 可数开覆盖上的 `C^∞` 代表元拼接（新引理） | `s06m_exists_memCinftyU_rep_of_cover` |
| **笔记 (1)：任意开集** | `s06m_exists_memCinftyU` |
| **笔记 (1)+(2)：按笔记分条** | `s06m_winfty` |

## 与笔记的差别（登记）

1. **（加强）** `s06m_exists_memCinftyU` 不假设 `U` 非空：`U = ∅` 时任何 `u` 都满足
   `extMemSobolevInftyOnLoc p ∅ u`（弱导数条件真空），取 `u' = u` 即可
   （`MemCinftyU ∅ u` 真空成立）。`s06m_winfty` 按笔记保留 `U.Nonempty`，以便逐字对应。
2. **（约定）** 全库统一 `[NeZero n]`（`n ≥ 1`）；退化 `n = 0` 的情形另立独立声明
   （`Ch05/S06p_DimZero.lean` 的 `s06m_exists_memCinftyU_dim_zero`，陈述逐字一致、
   只把 `n` 取 `0`），与 `ENV_AUDIT.md` §6 #16 的登记一致。
3. **（证明结构）** 笔记 (1) 的证明末尾 "由 $m$、$x_0$ 的任意性" 一句在 Lean 里展开为
   "覆盖 + 拼接" 两条新声明；这是笔记跳过的步骤（见上），不是对笔记路线的替换。
-/

open MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

set_option linter.style.haveILetI false

namespace LeanProject.PDE

variable {n : ℕ}

/-- `=ᵐ` 形式与 `∀ᵐ` 形式是同一个命题（定义展开），用于把 `=ᵐ` 转成可用 `rw` 处理的形式。 -/
theorem s06m_ae_eq_iff {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} :
    f =ᵐ[μ] g ↔ ∀ᵐ x ∂μ, f x = g x := Iff.rfl

/-! ## 1. 好球上的局部代表元 -/

/-- 球的边界对一切 `k` 都是 `C^k`（含 `k = 0`）。

`S07c_BallBoundary.isCkBoundary_ball` 只给 `k ≥ 1`；`k = 0` 时由
`IsCkBoundary.mono` 从 `k = 1` 降低得到（`ContDiffOn ℝ 0` 就是连续性）。 -/
theorem s06m_isCkBoundary_ball [NeZero n] (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) : ∀ k : ℕ, IsCkBoundary (Metric.ball c r) k := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (Ch05.isCkBoundary_ball c hr (k := 1) (by norm_num)).mono (Nat.zero_le 1)
  · exact Ch05.isCkBoundary_ball c hr hk

/-- **好球上的 `C^∞` 代表元**：设 `u ∈ W^{∞,p}(U)`（笔记载体 `extMemSobolevInftyOnLoc`）、
`1 ≤ p`，球 `B(c,r)` 的闭包落在 `U` 内。则存在 `v : ℝⁿ → ℝ`，使
`v =ᵐ u` 于 `B(c,r)`，且 `v ∈ C^∞(B(c,r))`。

对应笔记 (1) 证明的局部部分（L1437–1448）：取 `B := B(x₀,r) ⊂⊂ U` 与充分大的 `k`，
用一般 Sobolev 不等式得 `u|_B ∈ C^m(\overline B)`；这里对**每个**阶直接取
`s06e_exists_memCinftyClosure`（球有界、边界 $C^\infty$）得到 $C^\infty(\overline B)$ 代表元，
再取其 `C^∞(B)` 部分。

证明：`u` 沿 `B(c,r) ⊆ U` 限制仍是 `W^{∞,p}(B(c,r))`（`extMemWkpOnLoc.mono`）；
球有界（`Metric.isBounded_ball`）、边界对一切阶 $C^\infty$（`s06m_isCkBoundary_ball`）；
用 `s06e_exists_memCinftyClosure` 得 `MemCinftyClosure (B(c,r)) v`，其第 `k` 项的第一分量
就是 `ContDiffOn ℝ k v B(c,r)`。 -/
theorem s06m_exists_memCinftyU_ball [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : extMemSobolevInftyOnLoc p U u) {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.closedBall c r ⊆ U) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      v =ᵐ[volume.restrict (Metric.ball c r)] u ∧ MemCinftyU (Metric.ball c r) v := by
  classical
  -- ── 笔记 L1437–1440：`B := B(x₀,r) ⊂⊂ U`
  have hballsub : Metric.ball c r ⊆ U := Metric.ball_subset_closedBall.trans hsub
  -- ── `u|_B ∈ W^{∞,p}(B)`（载体沿开子集单调）
  have huB : extMemSobolevInftyOnLoc p (Metric.ball c r) u :=
    fun k => (hu k).mono le_rfl hballsub
  -- ── 笔记 L1441–1448：对一切阶用一般 Sobolev 不等式（打包在 S06e 的声明里）
  obtain ⟨v, hvae, hvcls⟩ :=
    s06e_exists_memCinftyClosure (n := n) hp1 Metric.isOpen_ball Metric.isBounded_ball
      (s06m_isCkBoundary_ball c hr) huB
  exact ⟨v, hvae, fun k => (hvcls k).1⟩

/-! ## 2. 可数开覆盖上的拼接 -/

/-- **可数开覆盖上的 `C^∞` 代表元拼接**（新引理；补笔记 (1) 末尾跳过的 "同一性"）。

设 `U` 开，`{B i}` 是可数族开集、每项落在 `U` 内且覆盖 `U`；每个 `B i` 上给出
`v i ∈ C^∞(B i)` 且 `v i =ᵐ u` 于 `B i`。则存在**同一个**函数 `u'`，使
`u' =ᵐ u` 于 `U`，且 `u' ∈ C^∞(U)`（`MemCinftyU`，即各阶 `ContDiffOn`）。

证明（与 `WeakDeriv/LipschitzOnRep.ext_exists_locallyLipschitzOn_rep_of_cover`、
`Ch05/S06k_AeDiff.exists_continuousOn_rep_of_cover` 同构，只把 "Lipschitz/连续" 换成 `C^∞`）：

1. 每点 `x ∈ U` 取一个覆盖指标 `idx x`（`x ∈ B (idx x)`），令 `u' x := v (idx x) x`；
2. **相容性**：`v (idx y)` 与 `v i` 在开集 `B (idx y) ∩ B i` 上都 a.e. 等于 `u`，
   且都连续，故由 `MeasureTheory.Measure.eqOn_open_of_ae_eq` 在该开集上**处处**相等；
   于是 `u'` 在 `B i` 上恰等于 `v i`（`hpatch`）；
3. **光滑性**：每个 `x ∈ U` 有开邻域 `B (idx x)` 使 `u' = v (idx x)`，故由
   `contDiffOn_of_locally_contDiffOn` 逐阶得 `ContDiffOn ℝ k u' U`；
4. **a.e. 相等**：`{u' ≠ u} ∩ U ⊆ ⋃ i, {v i ≠ u} ∩ B i` 是可数多个零测集之并。 -/
theorem s06m_exists_memCinftyU_rep_of_cover
    {ι : Type*} [Countable ι] [Nonempty ι]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (B : ι → Set (EuclideanSpace ℝ (Fin n)))
    (hBo : ∀ i, IsOpen (B i)) (hBU : ∀ i, B i ⊆ U)
    (hcover : ∀ x ∈ U, ∃ i, x ∈ B i)
    (v : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hsm : ∀ i, MemCinftyU (B i) (v i))
    (hae : ∀ i, v i =ᵐ[volume.restrict (B i)] u) :
    ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
      u' =ᵐ[volume.restrict U] u ∧ MemCinftyU U u' := by
  classical
  -- (1) 每点挑一个覆盖指标
  let idx : EuclideanSpace ℝ (Fin n) → ι :=
    fun x => if h : ∃ i, x ∈ B i then Classical.choose h else Classical.ofNonempty
  have hidx : ∀ x (hx : x ∈ U), x ∈ B (idx x) := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    have h : ∃ i, x ∈ B i := ⟨i, hi⟩
    have hval : idx x = Classical.choose h := dite_eq_left h
    rw [hval]
    exact Classical.choose_spec h
  -- (2) 定义整体代表元
  let u' : EuclideanSpace ℝ (Fin n) → ℝ := fun x => v (idx x) x
  -- (3) 重叠处的相容性：两个连续代表元在开集上同 a.e. 等于 `u`，故处处相等
  have hcompat : ∀ (i : ι) (y : EuclideanSpace ℝ (Fin n)), y ∈ B i → v (idx y) y = v i y := by
    intro i y hy
    have hyU : y ∈ U := hBU i hy
    have hyB : y ∈ B (idx y) := hidx y hyU
    have h1 : v (idx y) =ᵐ[volume.restrict (B (idx y) ∩ B i)] u :=
      ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl) (hae (idx y))
    have h2 : v i =ᵐ[volume.restrict (B (idx y) ∩ B i)] u :=
      ae_mono (Measure.restrict_mono Set.inter_subset_right le_rfl) (hae i)
    have h3 : v (idx y) =ᵐ[volume.restrict (B (idx y) ∩ B i)] v i := h1.trans h2.symm
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq h3 ((hBo (idx y)).inter (hBo i))
      (ContinuousOn.mono ((hsm (idx y) 0).continuousOn) Set.inter_subset_left)
      (ContinuousOn.mono ((hsm i 0).continuousOn) Set.inter_subset_right) ⟨hyB, hy⟩
  have hpatch : ∀ (i : ι) (y : EuclideanSpace ℝ (Fin n)), y ∈ B i → u' y = v i y :=
    fun i y hy => hcompat i y hy
  -- (4) a.e. 相等
  have haeU : u' =ᵐ[volume.restrict U] u := by
    rw [s06m_ae_eq_iff, MeasureTheory.ae_iff, Measure.restrict_apply' hUo.measurableSet]
    refine measure_mono_null (t := ⋃ i, ({a | v i a ≠ u a} ∩ B i)) ?_ ?_
    · intro z hz
      obtain ⟨hzne, hzU⟩ := hz
      have hzB : z ∈ B (idx z) := hidx z hzU
      have hvne : v (idx z) z ≠ u z := fun hcon => hzne hcon
      exact Set.mem_iUnion.mpr ⟨idx z, hvne, hzB⟩
    · rw [measure_iUnion_null_iff]
      intro i
      rw [← Measure.restrict_apply' (hBo i).measurableSet]
      exact MeasureTheory.ae_iff.mp (hae i)
  refine ⟨u', haeU, ?_⟩
  -- (5) 局部 `C^∞`：每个覆盖集上 `u'` 恰等于 `v i`
  intro k
  refine contDiffOn_of_locally_contDiffOn (fun x hx => ?_)
  have hxB : x ∈ B (idx x) := hidx x hx
  refine ⟨B (idx x), hBo (idx x), hxB, ?_⟩
  have h1 : ContDiffOn ℝ (k : ℕ∞) (v (idx x)) (U ∩ B (idx x)) :=
    ContDiffOn.mono (hsm (idx x) k) Set.inter_subset_right
  exact h1.congr (fun y hy => hpatch (idx x) y hy.2)

/-! ## 3. 主定理：任意开集上的 `C^∞(U)` 代表元 -/

/-- **`theorem:ch05-Winfty光滑性` (1)，任意开集**（`section-06.tex` L1423–1434 陈述、
L1437–1449 证明）。

笔记原文（L1424–1426）：
> 设 $U\subseteq\mathbb{R}^n$ 为非空开集，$1\leqslant p\leqslant\infty$。
> (1) $W^{\infty,p}(U)$ 的每个等价类都有 $C^\infty(U)$ 的代表
> （即 $W^{\infty,p}(U)\subseteq C^\infty(U)$，模代表元选取）。

假设对应：
  - 笔记「$U$ 开」 ↔ `hUo : IsOpen U`；**不要求** `U` 有界、**不要求** `∂U` 为 `C^∞`
    （这两条只属于笔记 (2)，见 `s06m_winfty`）
  - 笔记「$1\leqslant p\leqslant\infty$」 ↔ `hp1 : 1 ≤ p`（`ℝ≥0∞` 值，`p ≤ ∞` 自动成立）
  - 笔记「$u\in W^{\infty,p}(U)$」 ↔ `hu : extMemSobolevInftyOnLoc p U u`（笔记载体，§4 载体桥文件）
  - 笔记「非空」**未列入假设**：空集时 `u' = u` 即可（`MemCinftyU ∅ u` 真空成立），
    故本陈述是笔记 (1) 的**加强**；`s06m_winfty` 保留该假设以逐字对应。
结论对应：
  - 笔记「存在 $C^\infty(U)$ 的代表」 ↔ `∃ u', u' =ᵐ[volume.restrict U] u ∧ MemCinftyU U u'`
    （`MemCinftyU U u'` 即 `∀ k, ContDiffOn ℝ k u' U`，§1 的 `C^∞(U)` 载体；
    `=ᵐ` 于 `U` 即 "同一等价类"）
量词顺序：笔记 `∀u ∃u'` ↔ Lean 的 `{u} → hu → ∃ u'`（未交换）
常数：无

反向检查（把 Lean 读回中文）：设 `U` 开、`1 ≤ p ≤ ∞`。对每个
`u ∈ W^{∞,p}(U)`（以 `extMemWkpOnLoc` 的局部弱导数定义），存在函数 `u'`，使 `u'` 在 `U` 上
几乎处处等于 `u`，且 `u'` 在 `U` 上无穷次连续可微。逐句与笔记 (1) 相同
（唯一差别：笔记的 "非空" 被省略，这是加强）。

证明路线（对应笔记 L1437–1449）：
  * L1437–1440「取球 $B := B(x_0,r)\subset\subset U$」↔ 下面的可数覆盖 `hcover`
    （球心取可数稠密集、半径取 `(m+1)⁻¹`，并验证闭球落在 `U` 内）；
  * L1441–1444「取整数 $k>n/p$，$k-[\frac np]-1\ge m$」↔ `s06m_exists_memCinftyU_ball` 内部
    对每个阶调用 `s06e_exists_memCinftyClosure`（其分支正是一般 Sobolev 不等式的各情形
    `s06c_general_sobolev_gt_ni` / `_gt_int` / `_gt_top` 与一维端点 `s06l_*`）；
  * L1445–1448「$u|_B\in C^{k-[\frac np]-1,\gamma}(\overline B)\subseteq C^m(\overline B)$」
    ↔ `s06e_exists_memCinftyClosure` 给出的 `MemCinftyClosure`；
  * L1449「由 $m$、$x_0$ 的任意性，$u\in C^\infty(U)$」↔ 覆盖 + `s06m_exists_memCinftyU_rep_of_cover`
    的拼接（笔记此处**跳过**了 "不同球代表元是同一个函数" 的论证，本文件补上）。 -/
theorem s06m_exists_memCinftyU [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemSobolevInftyOnLoc p U u) :
    ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
      u' =ᵐ[volume.restrict U] u ∧ MemCinftyU U u' := by
  classical
  -- ── (0) 可数稠密集 `D`（覆盖球心）与 `D` 非空
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n))
  haveI : Countable ↥D := hDc.to_subtype
  have hDne : D.Nonempty := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (EuclideanSpace ℝ (Fin n)))
    have hx₀ : x₀ ∈ closure D := by rw [hDd.closure_eq]; trivial
    obtain ⟨q, hqD, -⟩ := Metric.mem_closure_iff.mp hx₀ 1 one_pos
    exact ⟨q, hqD⟩
  obtain ⟨q₀, hq₀⟩ := hDne
  haveI : Nonempty ↥D := ⟨⟨q₀, hq₀⟩⟩
  -- ── (1) 球心与半径
  let c : ↥D × ℕ → EuclideanSpace ℝ (Fin n) := fun i => (i.1 : EuclideanSpace ℝ (Fin n))
  let r : ↥D × ℕ → ℝ := fun i => ((i.2 : ℝ) + 1)⁻¹
  have hrpos : ∀ i, 0 < r i := fun i => by positivity
  -- ── (2) 好球谓词
  let good : (↥D × ℕ) → Prop := fun i => Metric.closedBall (c i) (r i) ⊆ U
  -- ── (3) 笔记 L1437–1440：好球覆盖 `U`
  have hcover : ∀ x ∈ U, ∃ i : ↥D × ℕ, good i ∧ x ∈ Metric.ball (c i) (r i) := by
    intro x hx
    obtain ⟨ρ, hρ0, hρU⟩ := Metric.isOpen_iff.mp hUo x hx
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 4 / ρ < (m : ℝ) := exists_nat_gt (4 / ρ)
    have hmpos : (0 : ℝ) < (m : ℝ) := by
      have h4pos : (0 : ℝ) < 4 / ρ := by positivity
      linarith
    -- `(m+1)⁻¹ < ρ/4`
    have hrm : ((m : ℝ) + 1)⁻¹ < ρ / 4 := by
      have hmul : 4 < (m : ℝ) * ρ := by
        have h4 : 4 / ρ < (m : ℝ) := hm
        rw [div_lt_iff₀ hρ0] at h4
        linarith
      have key : ((m : ℝ))⁻¹ * 4 < ρ := by
        have hstep := mul_lt_mul_of_pos_left hmul (inv_pos.mpr hmpos)
        rwa [← mul_assoc, inv_mul_cancel₀ hmpos.ne', one_mul] at hstep
      have hinv : ((m : ℝ) + 1)⁻¹ ≤ ((m : ℝ))⁻¹ := inv_anti₀ hmpos (by linarith)
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      linarith
    -- 稠密性给出球心
    have hxcl : x ∈ closure (D : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [hDd.closure_eq]; trivial
    obtain ⟨q, hqD, hqx⟩ :=
      Metric.mem_closure_iff.mp hxcl (((m : ℝ) + 1)⁻¹ / 4) (by positivity)
    refine ⟨(⟨q, hqD⟩, m), ?_, ?_⟩
    · -- `closedBall q r ⊆ U`
      change Metric.closedBall q ((m : ℝ) + 1)⁻¹ ⊆ U
      intro z hz
      rw [Metric.mem_closedBall] at hz
      refine hρU ?_
      rw [Metric.mem_ball]
      have h2 : dist q x < ((m : ℝ) + 1)⁻¹ / 4 := by
        rw [dist_comm]; exact hqx
      have h3 : dist z x ≤ dist z q + dist q x := dist_triangle _ _ _
      linarith
    · -- `x ∈ ball q r`
      change x ∈ Metric.ball q ((m : ℝ) + 1)⁻¹
      rw [Metric.mem_ball]
      have hrp : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      linarith
  -- ── (4) 逐球取代表元（坏球取任意值）
  have hex : ∀ i : ↥D × ℕ, ∃ w : EuclideanSpace ℝ (Fin n) → ℝ,
      good i → w =ᵐ[volume.restrict (Metric.ball (c i) (r i))] u ∧
        MemCinftyU (Metric.ball (c i) (r i)) w := by
    intro i
    by_cases h : good i
    · obtain ⟨w, hwae, hwsm⟩ := s06m_exists_memCinftyU_ball (n := n) hp1 hu (hrpos i) h
      exact ⟨w, fun _ => ⟨hwae, hwsm⟩⟩
    · exact ⟨u, fun hh => absurd hh h⟩
  let v : (↥D × ℕ) → EuclideanSpace ℝ (Fin n) → ℝ := fun i => Classical.choose (hex i)
  have hv : ∀ i, good i → v i =ᵐ[volume.restrict (Metric.ball (c i) (r i))] u ∧
      MemCinftyU (Metric.ball (c i) (r i)) (v i) := fun i h => Classical.choose_spec (hex i) h
  -- ── (5) 覆盖族：好球取球本身，坏球取空集
  let B : (↥D × ℕ) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun i => if good i then Metric.ball (c i) (r i) else ∅
  have hBg : ∀ i, good i → B i = Metric.ball (c i) (r i) := by
    intro i h
    change (if good i then Metric.ball (c i) (r i) else ∅) = Metric.ball (c i) (r i)
    exact ite_eq_left h
  have hBb : ∀ i, ¬ good i → B i = ∅ := by
    intro i h
    change (if good i then Metric.ball (c i) (r i) else ∅) = ∅
    exact ite_eq_right h
  have hBo : ∀ i, IsOpen (B i) := by
    intro i
    by_cases h : good i
    · rw [hBg i h]; exact Metric.isOpen_ball
    · rw [hBb i h]; exact isOpen_empty
  have hBU : ∀ i, B i ⊆ U := by
    intro i
    by_cases h : good i
    · rw [hBg i h]; exact Metric.ball_subset_closedBall.trans h
    · rw [hBb i h]; exact Set.empty_subset _
  have hcoverB : ∀ x ∈ U, ∃ i : ↥D × ℕ, x ∈ B i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := hcover x hx
    exact ⟨i, by rw [hBg i hi]; exact hxi⟩
  have hsmB : ∀ i, MemCinftyU (B i) (v i) := by
    intro i
    by_cases h : good i
    · rw [hBg i h]; exact (hv i h).2
    · rw [hBb i h]
      intro k
      exact contDiffOn_empty
  have haeB : ∀ i, v i =ᵐ[volume.restrict (B i)] u := by
    intro i
    by_cases h : good i
    · rw [hBg i h]; exact (hv i h).1
    · rw [hBb i h, Measure.restrict_empty, s06m_ae_eq_iff]
      simp
  -- ── (6) 拼接
  exact s06m_exists_memCinftyU_rep_of_cover (n := n) hUo B hBo hBU hcoverB v hsmB haeB

/-! ## 4. 笔记 (1)(2) 的完整重述 -/

/-- **`theorem:ch05-Winfty光滑性` (1)(2)（按笔记分条，逐字对应）**
（`section-06.tex` L1423–1434；证明 L1435–1458）。

笔记原文（L1424–1433）：
> 设 $U\subseteq\mathbb{R}^n$ 为非空开集，$1\leqslant p\leqslant\infty$。
> (1) $W^{\infty,p}(U)$ 的每个等价类都有 $C^\infty(U)$ 的代表；
> (2) 若 $U$ 有界且 $\partial U$ 为 $C^\infty$，则 $W^{\infty,p}(U)=C^\infty(\overline U)$ 作为集合；
> 即 $W^{\infty,p}(U)$ 的每个等价类都有 $C^\infty(\overline U)$ 的代表，且
> $C^\infty(\overline U)\subseteq W^{\infty,p}(U)$。

假设对应：
  - 笔记「$U$ 为非空开集」 ↔ `hUo : IsOpen U`、`_hUne : U.Nonempty`（逐字保留；
    注意 `s06m_exists_memCinftyU` 不需要 `_hUne`，空集时结论平凡）
  - 笔记「$1\leqslant p\leqslant\infty$」 ↔ `hp1 : 1 ≤ p`（`ℝ≥0∞`）
  - 笔记 (2) 的「$U$ 有界」 ↔ `hUb : Bornology.IsBounded U`
  - 笔记 (2) 的「$\partial U$ 为 $C^\infty$」 ↔ `hCk : ∀ k : ℕ, IsCkBoundary U k`
  - `[NeZero n]`：全库维度约定（`n ≥ 1`）；退化 `n = 0` 另立声明
    `s06m_exists_memCinftyU_dim_zero`（`Ch05/S06p_DimZero.lean`，陈述逐字一致，只把 `n` 取 `0`）
结论对应：
  - (1) ↔ `∀ u, extMemSobolevInftyOnLoc p U u → ∃ u', u' =ᵐ u ∧ MemCinftyU U u'`
    （`s06m_exists_memCinftyU`）
  - (2) 的正向（每个等价类有 $C^\infty(\overline U)$ 代表）↔
    `∀ u, extMemSobolevInftyOnLoc p U u → ∃ u', u' =ᵐ u ∧ MemCinftyClosure U u'`
    （`s06e_exists_memCinftyClosure`）
  - (2) 的反向（$C^\infty(\overline U)\subseteq W^{\infty,p}(U)$）↔
    `∀ v, MemCinftyClosure U v → extMemSobolevInftyOnLoc p U v`
    （`s06e_memSobolevInftyOnLoc_of_memCinftyClosure`）
量词顺序：(1) 的 `∀u ∃u'`、`(2)` 的 `∀u ∃u'` 与 `∀v` 均与笔记一致
常数：无

反向检查（把 Lean 读回中文）：设 `U` 为非空开集、`1 ≤ p ≤ ∞`。则
(1) 对每个 `u ∈ W^{∞,p}(U)`，存在 `u'` 在 `U` 上 a.e. 等于 `u` 且 `u' ∈ C^∞(U)`；
(2) 若 `U` 有界且 `∂U` 为 `C^∞`，则对每个 `u ∈ W^{∞,p}(U)` 存在 `u'` 在 `U` 上 a.e. 等于 `u`
且 `u' ∈ C^∞(\overline U)`，并且每个 `v ∈ C^∞(\overline U)` 都属于 `W^{∞,p}(U)`。
逐句与笔记 (1)(2) 一致。

**与 `s06e_winfty` 的关系**：`s06e_winfty` 把 (1) 也写成 `MemCinftyClosure`（$C^\infty(\overline U)$）
载体，因而多出 `IsBounded`、`IsCkBoundary` 两条假设；那实际上是笔记 (2) 的载体。
本声明把 (1) 恢复成笔记原样（$C^\infty(U)$、任意开集），(2) 沿用 S06e 的两条已证声明。 -/
theorem s06m_winfty [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (_hUne : U.Nonempty) :
    (∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemSobolevInftyOnLoc p U u →
      ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
        u' =ᵐ[volume.restrict U] u ∧ MemCinftyU U u') ∧
    (Bornology.IsBounded U → (∀ k : ℕ, IsCkBoundary U k) →
      (∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemSobolevInftyOnLoc p U u →
        ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
          u' =ᵐ[volume.restrict U] u ∧ MemCinftyClosure U u') ∧
      (∀ v : EuclideanSpace ℝ (Fin n) → ℝ, MemCinftyClosure U v →
        extMemSobolevInftyOnLoc p U v)) :=
  ⟨fun _u hu => s06m_exists_memCinftyU hp1 hUo hu,
    fun hUb hCk =>
      ⟨fun _u hu => s06e_exists_memCinftyClosure (n := n) hp1 hUo hUb hCk hu,
        fun _v hv => s06e_memSobolevInftyOnLoc_of_memCinftyClosure hp1 hUo hUb hv⟩⟩

end LeanProject.PDE
