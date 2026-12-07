import MathNote.PDE.Ch05.S09v_JetCLM
import MathNote.PDE.Ch05.S04k_CkComp
import MathNote.PDE.Ch05.S04d_ExtTheorem

/-!
# 第 5 章 §9 定理 4：边界片的射流（扩张算子层最后一块）

对应 LaTeX：`contents/Chapter-05/section-09.tex`，`theorem:ch05-更好空间映射`（L349–431），
`\textbf{Step 1}`（L366–379）。

## 一、这一节要补的是什么

`S09v_JetCLM.lean` 已把扩张算子 `E = ∑_i θ_i · P_i` 的四层算子层做完（反射 / 截断 /
复合 / 内部片），一般组装 `extOpJet_of_pieces_jet_eq_clm` 也已就位。剩下的一块是
**边界片**（`D.j i = some l`）：

```text
D.piece i u = θ_i · ( reflectHalfSpace k D.c (halfFun i l u) ∘ Ψ_l ),
halfFun i l u y = if 0 < y_t then χ_i y · (𝟙_U u)(Ψ_l^{-1} y) else 0 .
```

要把它接到 `extOpJet_of_pieces_jet_eq_clm`，需要 `u ∘ Ψ_l^{-1}` 在**开半空间**上
一族**固定公式**的射流（即 `D^α` 的代表元必须是输入射流 `J.jet` 的固定连续线性像），
且这族公式要与 `D.piece i u` 的弱导数一致。

## 二、本文件交付

| 内容 | Lean 声明 | 状态 |
|---|---|---|
| 射流沿更小的载体重解释 | `ExtWkpJet.restrictCarrier` | 无条件 |
| **反射层在阶数 `m`（而非 `m+1`）上的射流** | `extReflJetK` | 无条件 |
| 上一行的逐点公式 | `extReflJetK_apply` | 无条件 |
| **反射射流 = 固定算子的像（阶数 `m` 版）** | `extReflJetK_jet_eq_clm` | 无条件 |
| 上一行的 `∃ T` 版 | `extReflJetK_exists_clm` | 无条件 |

为什么需要阶数 `m` 版：`S09i` 的 `extReflJet` 以反射阶数 `m+1` 为射流阶数，
即输入射流给到 `m+1` 阶、输出也只到 `m+1` 阶。而 `ExtOpData (n := n) k` 的
`D.piece i u` 用的是 `reflectHalfSpace k D.c`（反射阶数 `= k`），`S09v` 的
`extPieceJetFix` 又在阶数 `k` 上工作（`J : ExtWkpJet 2 k D.U u`）。故边界片需要的是
「阶数 `k` 的输入射流 ⟹ 阶数 `k` 的反射射流」，本文件的 `extReflJetK`（取 `m := k`）
正是这一层，它的算子形式直接给到 `extOpJet_of_pieces_jet_eq_clm` 所需的
「固定连续线性像」形状。

## 三、仍然缺的一块：`u ∘ Ψ_l^{-1}` 在开半空间上的**固定公式**射流

这一块本文件**没有**交付，缺口位置精确如下。

记 `H⁰ = {0 < y_t}`（`extHpos n`）、`Hh := (Ψ_l).target ∩ H⁰`、
`Θ := (Ψ_l).symm.restrOpen Hh`（于是 `Θ.source = Hh`、`Θ.target = U ∩ V_l ⊆ U`，
且 `⇑Θ = ⇑(Ψ_l).symm`）。需要的是一族

```text
K α := compWkpJet J.jet ⇑(Ψ_l).symm α        (|α| ≤ k)
```

并证明 `K` 是 `u ∘ Ψ_l^{-1}` 在 `Θ.source` 上的射流（`ExtWkpJet 2 k Θ.source (fun y => u (Θ y))`）。
`compWkpJet` 是显式 Faà di Bruno 公式（`S03e`），因此 `K α` 天然是 `J.jet` 的固定
连续线性像（`extCompCLM`）；**难的是**证明它是**弱导数**，原因如下。

库内现成的两条路线都不适用于「卡只到 `C^k` + 输入只有局部载体 `U`」这一组合：

1. **全局路线** `extHasWeakDerivOn_compWkpJet_step_ck`（`S04k:891`）要求
   `hu : MemWkpOn p k Φ.target u`，即 `u` 在**全空间**有弱导数（`HasWeakDerivMulti`）。
   边界片上 `u` 只有 `U` 上的局部载体，`𝟙_U u` 在 `∂U` 处跳跃，不是 `W^{k,2}_loc(ℝⁿ)`；
   而为了让 `ζ·u` 成为全局弱可微函数，需要 `ζ ∈ C_c^∞(U)` 且 `ζ ≡ 1` 于 `Θ.target`——
   这要求 `closure Θ.target ⊆ U`，但 `tsupport (halfFun) ⊆ H⁰` 会触到 `{y_t = 0}`
   （从而 `closure Θ.target` 触到 `∂U`），故**不存在**这样的 `ζ`。
2. **直接链式法则路线**（把 `S03e:702–818` 的 `extHasWeakDerivOn_weakEval` /
   `extHasWeakDerivOn_compWkpJet_step` 改成局部载体版）需要两件库内没有的东西：
   (i) `ext_hasWeakDerivOn_comp_of_memWkpLoc`（`S04d:99`，一阶局部链式法则，**已有**）
       的高阶版本——即对每个 `β` 造「移位射流」`ExtWkpJet p 1 Φ.target (g β)`（容易）；
   (ii) **`C¹` 乘子的局部乘积法则** `extHasWeakDerivOn.mul_of_contDiffOn`：
       `chi` 只 `ContDiffOn ℝ 1` 于开集 `U` 时
       `D_i(χ·w) = χ·D_i w + (∂_iχ)·w`。库内 `extHasWeakDerivOn.mul_of_contDiff`
       （`S02i:65`）要求 `χ` **整体** `C^∞`，而这里 `χ = CompTermK.phiProd Φ gammas`
       只是 `C^k`（`Φ = Ψ_l^{-1}` 只到 `C^{k+1}`）。困难在于
       `extHasWeakDerivOn` 的定义只接受 `C^∞_c` 检验函数，所以把 `χ` 只知 `C¹`
       的乘积法则化归到已有引理需要「弱导数可用 `C¹_c` 检验函数」这一步
       （等价性靠磨光逼近），库内没有。
3. 剩下的第三条路是 `S04s_Fin` 的稠密序列路线：用 `ext_exists_density_seq_norm`、
   `ext_eLpNorm_compWkpJet_le_ck`、`extHasWeakDerivOn.of_tendsto_eLpNorm` 直接对
   显式公式取 `L^p` 极限。这条路可行但簿记量最大。

**估计行数**：(2)(ii) 的 `C¹` 检验函数化归 100–150 行，加上 (2)(i) 与两个局部版
链式法则（`extHasWeakDerivOn_weakEval_loc`、`extHasWeakDerivOn_compWkpJet_step_loc`）
250–320 行，约 **350–470 行**；若走 (3)，约 **250–350 行**。本文件不含它们，
因此**整条 `E` 的算子层仍不是无条件成立**。

## 四、陈述对照（§2.5.2）

反射层算子形式的笔记出处见 `S09v` 文件头 §六（笔记 L370「`E` 在 `H²` 尺度上连续」）。
本文件只把该层的**阶数**从 `m+1` 改成 `m`，陈述内容不变：

* 笔记「`E` 在 `H²` 尺度上连续」 ↔ `T : JetFam n →L[ℝ] (ℝⁿ → ℝ)` 固定；
* 笔记「常数与 `t` 无关」 ↔ `T` 的量词在 `∀ w G hsupp` 之外；
* 阶数范围 ↔ `his : is.length ≤ m`（= `k`）。

**量词顺序**：`∃ T, ∀ w G hsupp, jet is = T G.jet`（`T` 在前；**不得交换**）。

## 五、记号

沿用 `S09v`：`JetFam n := MultiIndex n → ℝⁿ → ℝ`，值域取逐点收敛拓扑。
`extHpos n = {x | 0 < x (lastCoord n)}`（`S09i`）。
-/

set_option maxHeartbeats 2000000

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 射流沿更小的载体重解释 -/

/-- **射流沿更小的载体重解释**：`W ⊆ U` 时，`U` 上的射流（同一族代表元 `jet`）
也是 `W` 上的射流。

边界片的两层（复合卡 `Θ`、反射）都以比 `D.U` 更小的开集为载体，
而输入射流 `J` 只是 `D.U` 上的；这条把 `J` 搬到那些载体上，且**不改变**代表元，
故「固定公式」性质原样保留。 -/
def ExtWkpJet.restrictCarrier {p : ℝ≥0∞} {k : ℕ}
    {U W : Set (EuclideanSpace ℝ (Fin n))} (hWU : W ⊆ U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k U u) :
    ExtWkpJet p k W u where
  jet := J.jet
  nil := J.nil
  memLp is his := (J.memLp is his).mono_measure (Measure.restrict_mono hWU le_rfl)
  step is i his := extHasWeakDerivOn.mono hWU (J.step is i his)

/-- `ExtWkpJet.restrictCarrier` 的逐点公式：代表元逐阶不变。 -/
theorem ExtWkpJet.restrictCarrier_jet {p : ℝ≥0∞} {k : ℕ}
    {U W : Set (EuclideanSpace ℝ (Fin n))} (hWU : W ⊆ U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k U u) (is : MultiIndex n) :
    (J.restrictCarrier hWU).jet is = J.jet is := rfl

namespace ch05s09

/-! ## 2. 反射层：阶数 `m` 的射流（对齐 `ExtOpData` 的反射阶数）

`S09i.extReflJet` 的形式是「`m+1` 阶输入 ⟹ `m+1` 阶输出」。边界片用的是
`reflectHalfSpace k D.c`（反射阶数 `= k`）而输入射流只到 `k` 阶，故需要
「`m` 阶输入 ⟹ `m` 阶输出」的版本。证明与 `S09i` 的完全同构，只把 `m+1` 换成 `m`：
`step` 用到的矩条件仍是 `hmatch : ∀ l ≤ m`，`step` 的阶数前提
`(i :: is).length ≤ m` 给 `is.length ≤ m`，正好够用。 -/

/-- **反射层的射流（阶数 `m` 版）**：输入是 `w` 在开半空间 `H⁰` 上的 `m` 阶射流 `G`，
各阶支撑含于 `H⁰`；输出是 `reflectHalfSpace m c w` 在整个 `ℝⁿ` 上的射流，
`is` 阶分量是固定公式 `extReflFamily m c G.jet is`。 -/
noncomputable def extReflJetK [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {m : ℕ}
    {c : Fin (m + 1) → ℝ}
    (hmatch : ∀ l : ℕ, l ≤ m → ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (G : ExtWkpJet p m (extHpos n) w)
    (hsupp : ∀ is : MultiIndex n, is.length ≤ m →
      Function.support (G.jet is) ⊆ extHpos n) :
    ExtWkpJet p m Set.univ (reflectHalfSpace m c w) where
  jet is := extReflFamily m c G.jet is
  nil := ext_extReflFamily_nil m c G.nil
  memLp is his := by
    rw [Measure.restrict_univ]
    exact ext_memLp_reflFamily (m := m) (c := c) (is := is) (by
      rw [ext_restrict_le_lt]
      exact G.memLp is his)
  step is i his := by
    classical
    have hlen : is.length ≤ m := by
      simp only [List.length_cons] at his
      omega
    -- 各阶支撑含于 `H⁰` ⟹ 每阶整体 `Lᵖ` ⟹ 整体局部可积
    have hmemLpGlobal : ∀ {is' : MultiIndex n}, is'.length ≤ m →
        MemLp (G.jet is') p volume := by
      intro is' his'
      have hHmeas : MeasurableSet (extHpos n) :=
        measurableSet_lt measurable_const (by fun_prop)
      have hind : (extHpos n).indicator (G.jet is') = G.jet is' := by
        funext x
        by_cases hx : x ∈ extHpos n
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          have hx' : ¬ x ∈ Function.support (G.jet is') := fun h => hx (hsupp is' his' h)
          exact (Function.notMem_support.mp hx').symm
      rw [← hind]
      exact (memLp_indicator_iff_restrict hHmeas.nullMeasurableSet).mpr (G.memLp is' his')
    have hLI : LocallyIntegrable (G.jet is) volume :=
      (hmemLpGlobal (Nat.le_of_succ_le his)).locallyIntegrable hp1
    have hLI' : LocallyIntegrable (G.jet (i :: is)) volume :=
      (hmemLpGlobal his).locallyIntegrable hp1
    exact extHasWeakDerivOn.of_hasWeakDeriv
      (ext_hasWeakDeriv_reflFamily_loc (p := p) (m := m) (c := c) (is := is) (i := i)
        hp1 hmatch hlen hLI hLI'
        (G.memLp is (Nat.le_of_succ_le his)) (G.memLp (i :: is) his)
        (G.step is i his))

/-- **`extReflJetK` 的逐点公式**：`is` 阶分量就是 Evans 反射公式 `extReflFamily`。 -/
theorem extReflJetK_apply [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {m : ℕ}
    {c : Fin (m + 1) → ℝ}
    (hmatch : ∀ l : ℕ, l ≤ m → ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (G : ExtWkpJet p m (extHpos n) w)
    (hsupp : ∀ is : MultiIndex n, is.length ≤ m →
      Function.support (G.jet is) ⊆ extHpos n)
    (is : MultiIndex n) :
    (extReflJetK hp1 hmatch G hsupp).jet is = extReflFamily m c G.jet is := rfl

/-- **反射射流（阶数 `m` 版）的每阶分量是输入射流的固定连续线性像**：
`(extReflJetK …).jet is = extReflCLM m c is G.jet`。

右端的 `extReflCLM m c is`（`S09v:209`）只依赖反射阶数 `m`、系数 `c` 与重指标 `is`，
**与输入函数 `w`、输入射流 `G`、支撑条件 `hsupp` 都无关**。 -/
theorem extReflJetK_jet_eq_clm [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {m : ℕ}
    {c : Fin (m + 1) → ℝ}
    (hmatch : ∀ l : ℕ, l ≤ m → ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (G : ExtWkpJet p m (extHpos n) w)
    (hsupp : ∀ is : MultiIndex n, is.length ≤ m →
      Function.support (G.jet is) ⊆ extHpos n)
    (is : MultiIndex n) :
    (extReflJetK hp1 hmatch G hsupp).jet is = extReflCLM m c is G.jet := by
  rw [extReflJetK_apply, extReflCLM_apply]

/-- **反射射流的算子形式（`∃ T` 版，阶数 `m`）**：存在只依赖 `m`、`c`、`is` 的连续
线性算子 `T`，使得对**一切**输入函数 `w`、射流 `G` 与支撑条件，`is` 阶分量都等于 `T G.jet`。 -/
theorem extReflJetK_exists_clm [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {m : ℕ}
    {c : Fin (m + 1) → ℝ}
    (hmatch : ∀ l : ℕ, l ≤ m → ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1)
    (is : MultiIndex n) :
    ∃ T : JetFam n →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ),
      ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ)
        (G : ExtWkpJet p m (extHpos n) w)
        (hsupp : ∀ is : MultiIndex n, is.length ≤ m →
          Function.support (G.jet is) ⊆ extHpos n),
        (extReflJetK hp1 hmatch G hsupp).jet is = T G.jet :=
  ⟨extReflCLM m c is, fun _ G hsupp => extReflJetK_jet_eq_clm hp1 hmatch G hsupp is⟩


/-! ## 3. 复合层：把 `wkpRep` 换成给定的全空间射流（a.e. 意义）

`extCompJetKck`（`S04k:1061`）的射流分量是 `compWkpJet (wkpRep hu) (⇑Φ) α`，
其中唯一非公式的部分是 `wkpRep hu`（`Classical.choose` 取出的弱导数代表）。
边界片的**外层**复合是 `θ_i · (R ∘ Ψ_l)`，其中 `R = reflectHalfSpace k D.c (halfFun i l u)`
定义在**整个** `ℝⁿ` 上，且在 `S09i.extReflJet`（本文件 §2 的 `extReflJetK`）下已有
**固定公式**射流 `extReflFamily k D.c G is`。故外层复合可以用 `extCompJetKck`，
只要把其中的 `wkpRep` 换成那个固定射流——两者作为同一个函数的两族弱导数只 a.e. 相等。

本节的 `ext_compWkpJet_ae_eq_of_le`（公式对 a.e. 相等的输入射流 a.e. 相等）与
`extCompJetKck_jet_ae_eq_compWkpJet`（把 `wkpRep` 换成任意给定的全空间射流）正是这一步。
它们对**内层**复合（`u ∘ Ψ_l^{-1}`，输入只有局部载体）**不适用**，因为那里的输入
没有全空间射流；内层缺口见文件头 §三。 -/

/-- 列表和的逐项相等（用于 `compWkpJet` 的 a.e. 相等搬运）。 -/
theorem ext_list_map_sum_congr {ι : Type*} (l : List ι) (F G : ι → ℝ)
    (h : ∀ t ∈ l, F t = G t) : (l.map F).sum = (l.map G).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h a List.mem_cons_self, ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

/-- **`compWkpJet` 对 a.e. 相等的输入射流族 a.e. 相等**：
两族弱导数代表在 `Φ.target` 上逐阶（`|β| ≤ k`）a.e. 相等时，
显式 Faà di Bruno 公式给出的复合射流在 `Φ.source` 上逐阶 a.e. 相等。

证明：`compWkpJet` 是 `iterTerm α` 上的有限和，每一项只读一个 `g t.beta (Φ ·)`；
`t.beta` 的阶数不超过 `|α| ≤ k`（`CompTermK.iterTerm_beta_length`），
故由 `hg` 与 `Φ` 的拟测度保持性（`QuasiMeasurePreserving.ae`）得每一项 a.e. 相等。 -/
theorem ext_compWkpJet_ae_eq_of_le
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source) (volume.restrict Φ.target))
    {k : ℕ} {g₁ g₂ : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ β : MultiIndex n, β.length ≤ k → g₁ β =ᵐ[volume.restrict Φ.target] g₂ β)
    {α : MultiIndex n} (hα : α.length ≤ k) :
    compWkpJet g₁ ⇑Φ α =ᵐ[volume.restrict Φ.source] compWkpJet g₂ ⇑Φ α := by
  have hsingle : ∀ β : MultiIndex n, β.length ≤ k →
      ∀ᵐ x ∂(volume.restrict Φ.source), g₁ β (Φ x) = g₂ β (Φ x) :=
    fun β hβ => hqmp.ae (hg β hβ)
  have hall : ∀ l : List (CompTermK n), (∀ t ∈ l, t.beta.length ≤ k) →
      ∀ᵐ x ∂(volume.restrict Φ.source), ∀ t ∈ l, g₁ t.beta (Φ x) = g₂ t.beta (Φ x) := by
    intro l
    induction l with
    | nil => intro _; exact Filter.Eventually.of_forall (by simp)
    | cons a l ih =>
        intro hb
        have h1 := hsingle a.beta (hb a List.mem_cons_self)
        have h2 := ih (fun t ht => hb t (List.mem_cons_of_mem _ ht))
        filter_upwards [h1, h2] with x hx1 hx2
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hx1
        · exact hx2 t ht'
  filter_upwards [hall (CompTermK.iterTerm α)
    (fun t ht => (CompTermK.iterTerm_beta_length ht).trans hα)] with x hx
  simp only [compWkpJet]
  exact ext_list_map_sum_congr (CompTermK.iterTerm α)
    (fun t => weakEval g₁ ⇑Φ t x) (fun t => weakEval g₂ ⇑Φ t x)
    (fun t ht => by simp only [weakEval]; rw [hx t ht])

/-- **全空间射流 ⟹ 卡上复合射流的固定公式（a.e. 版）**：
`w` 在**整个** `ℝⁿ` 上有射流 `Jw` 时，`extCompJetKck` 给出的 `w ∘ Φ` 的 `α` 阶分量
与显式公式 `compWkpJet Jw.jet (⇑Φ) α` 在 `Φ.source` 上 a.e. 相等。

这一步把 `extCompJetKck` 里唯一非公式的 `wkpRep` 换成了输入射流 `Jw.jet`，
于是复合层的分量成为 `Jw.jet` 的**固定**连续线性像（算子 `extCompCLM (⇑Φ) α`）。
边界片外层复合 `R ∘ Ψ_l` 正是这一形状：`R` 定义在全空间、射流由反射层给出公式。 -/
theorem extCompJetKck_jet_ae_eq_compWkpJet {k : ℕ} (hk : 1 ≤ k)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ (k : ℕ∞) (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (Jw : ExtWkpJet p k Set.univ w)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    {α : MultiIndex n} (hα : α.length ≤ k) :
    (extCompJetKck hk Φ hΦ hΦsymm hC hCtop hfinT hp1 hp
        (memWkpOn_of_extWkpJet_univ hp1 Jw Φ.target) hM0 hM).jet α
      =ᵐ[volume.restrict Φ.source] compWkpJet Jw.jet ⇑Φ α := by
  have hdet := ext_hasFDerivAt_symm_of_contDiffOn Φ hΦsymm
  have hqmp := ext_quasiMeasurePreserving_chart Φ hdet
  have hwk : ∀ β : MultiIndex n, β.length ≤ k →
      wkpRep (memWkpOn_of_extWkpJet_univ hp1 Jw Φ.target) β
        =ᵐ[volume.restrict Φ.target] Jw.jet β := by
    intro β hβ
    have h1 : HasWeakDerivMulti w β
        (wkpRep (memWkpOn_of_extWkpJet_univ hp1 Jw Φ.target) β) :=
      (wkpRep_spec (memWkpOn_of_extWkpJet_univ hp1 Jw Φ.target) hβ).1
    have h2 : HasWeakDerivMulti w β (Jw.jet β) :=
      extWkpJet_hasWeakDerivMulti_univ hp1 Jw β hβ
    exact ae_restrict_of_ae (HasWeakDerivMulti.ae_eq h1 h2)
  exact ext_compWkpJet_ae_eq_of_le Φ hqmp (fun β hβ => hwk β hβ) hα

end ch05s09

end LeanProject.PDE
