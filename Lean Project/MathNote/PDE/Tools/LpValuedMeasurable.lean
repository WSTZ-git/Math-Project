import MathNote.PDE.TimeCalculus.H1ZeroSpace

/-!
# `L²(0,T;V)` 的强可测性：`SimpleFunc` 逼近层

对应 Evans《偏微分方程》第 5 章 §5.9（Lions–Magenes 的 Gelfand 三元组论证）。
本文件把 `MemL2H1ZeroTime Ω T u`（即 `u ∈ L²(0,T;H^1_0(Ω))` 的编码形式，见
`OtherSpaces.lean`）接到 `V = H1ZeroSpace Ω` 值函数的**强可测性**上，为后续
「`V` 值磨光 `Ut_ε → Ut`」提供取值层的可测性前提。

## 一、精确阻塞：`Lp` 没有 `MeasurableSpace` 实例

mathlib v4.36 的 `MeasureTheory.Lp` **没有** `MeasurableSpace` 实例（探针实测
`failed to synthesize MeasurableSpace ↥(L2 Ω)`）。因此不能走 `Measurable` /
`BorelSpace` 路线：像「`n+1` 个坐标各自 `AEStronglyMeasurable` ⟹
`t ↦ imgH (u t)` 强可测」这样的结论，无法用 `measurable_pi_iff` 之类的
Borel 空间工具得到。

可行的路线是 `AEStronglyMeasurable` 本身：它的定义
（`∃ g, StronglyMeasurable g ∧ f =ᵐ[μ] g`）只需要值空间带**拓扑**，
不需要 `MeasurableSpace`；而 `StronglyMeasurable` 由 `SimpleFunc` 序列逐点逼近定义，
`SimpleFunc α β` 也不要求 `β` 带 `MeasurableSpace`。本文件正是沿这条路线，
用 `SimpleFunc` 逐分量逼近 + 乘积简单函数 + 一致细化来构造逼近序列。

## 二、本文件的三个层次

1. **有限乘积**（`lpv_piSimple`、`lpv_pi_aestronglyMeasurable`、
   `lpv_piLp_aestronglyMeasurable`）：若每个分量 `f i : α → X i` 强可测，
   则乘积映射 `a ↦ (f i a)_i` 强可测（`∀ i, X i` 形式），
   进而 `PiLp 2` 值形式也强可测（用 `PiLp.continuous_toLp` 复合连续映射）。
   关键构造是 `lpv_piSimple`：分量简单函数的乘积仍是简单函数
   （纤维是可数交`⋂ i, (s i) ⁻¹' {x i}`；值域含于有限个有限值域的乘积）。
   极限用 `tendsto_pi_nhds` 逐分量取。

2. **闭子空间**（`lpv_mkSubtype_aestronglyMeasurable` 等）：设 `K` 是实 Hilbert
   空间 `H` 的完备子模（`K.HasOrthogonalProjection`），正交投影
   `K.orthogonalProjectionOnto : H →L[ℝ] K` 是 1-Lipschitz 的连续线性映射
   （`Submodule.lipschitzWith_orthogonalProjectionOnto`）。故 `g` 强可测时
   `a ↦ K.orthogonalProjectionOnto (g a)` 强可测（连续映射复合）；
   若再有 `g a ∈ K` a.e.，则由 `lpv_orthogonalProjection_eq_of_mem`
   （`x ∈ K ⟹ P x = ⟨x, _⟩`）得总函数 `lpv_mkSubtype K g`
   （成员时取 `⟨g a, _⟩`，否则取 `0`）强可测。

3. **交货引理**（`h1z_memL2H1ZeroTime_aestronglyMeasurable`）：
   `MemL2H1ZeroTime Ω T u` 蕴含 `t ↦ h1zMk Ω ⟨u t, _⟩` 在
   `volume.restrict (Ioo 0 T)` 下强可测。证明把 `u` 的 `n+1` 个坐标
   `t ↦ [u t]`、`t ↦ [∂_i u t]`（`MemL2H1ZeroTime` 的三条可测性条件）
   用第 1 层拼成 `H1Hilb Ω = PiLp 2 (Fin (n+1) → L²(Ω))` 值函数
   `F t = WithLp.toLp 2 (Fin.cons [u t] ([∂_i u t])_i)`，在
   `MemWkp0On 2 1 Ω (u t)` 的 a.e. 集上 `F t = imgH Ω ⟨u t, _⟩ ∈ h1zSub Ω`
   （`h1zSub Ω` 闭且完备，`h1zSub_completeSpace`），再用第 2 层得到
   `V` 值强可测性。`h1zMkTime Ω w` 是 `w ∈ H^1_0` 时取
   `h1zMk Ω ⟨w, _⟩`、否则取 `0` 的**总函数化**，`h1zMkTime_eq` 说明
   在成员处它与 `h1zMk` 一致。

由 `h1z_norm_h1zMk_le`（逐点估计
`‖h1zMk Ω ⟨u, _⟩‖ ≤ (n+1)·(h1ZeroENorm Ω u).toReal`，
用 `h1HilbertENorm_toReal`、`eLpNorm_le_wkpENorm`、
`eLpNorm_weakDerivRep_le_wkpENorm` 与初等不等式 `√(Σ a_j²) ≤ Σ a_j`）还可得到
`h1z_memLpTime_h1zMkTime`：`t ↦ h1zMkTime Ω (u t)` 属于 `MemLpTime 2 T`，
即 Bochner 空间 `Lp (H1ZeroSpace Ω) 2 (volume.restrict (Ioo 0 T))` 的元素。
于是 `u ∈ L²(0,T;V)` 的**取值可测性**与**范数可积性**两个层面都已就位
（范数界带常数 `(n+1)`，来自 ℓ² 范数与 ℓ¹ 范数的比较）。

## 三、与既有结果的关系

* `MemL2H1ZeroTime`（`OtherSpaces.lean`）已含 `t ↦ [u t]`、各
  `t ↦ [∂_i u t]` 的强可测性（`osp_memLpTime_h1ZeroLp`、
  `osp_memLpTime_h1ZeroLp_deriv` 进一步给出 `L²(0,T;L²(U))` 成员性），
  本文件补的正是「`n+1` 个坐标 ⟹ `V` 值强可测」这一步；
* `h1zSub Ω` 的闭性（`h1z_isClosed_range`）与完备性
  （`h1zSub_completeSpace`）是第 2 层所需的唯一分析输入，已在
  `H1ZeroSpace.lean` 中证毕。

## 四、实现注记

* 全部抽象陈述（`lpv_*`）都在一般拓扑空间 / 实 Hilbert 空间 `H` 上给出，
  只在最后的实例化引理才取 `H = H1Hilb Ω`、`K = h1zSub Ω`：直接在
  `V = H1ZeroSpace Ω` 上陈述会触发 `Continuous`/`Norm` 的实例搜索爆炸
  （`whnf` 超时），抽象化后实例化即可。实例化引理配
  `set_option maxHeartbeats 1000000`。
* 未使用任何公理；`h1zMkTime` 的总函数化用 `if h : ... then ... else 0`
  （与 `h1ZeroLp` 的总函数化方式一致），不是把命题当作假设。
-/

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-! ## 一、有限乘积的强可测性 -/

/-- **有限乘积的简单函数**：若每个分量 `s i : α →ₛ X i` 是简单函数，
则乘积映射 `a ↦ (s i a)_i` 是取值于 `∀ i, X i` 的简单函数。

纤维公式：`(fun a i => s i a) ⁻¹' {x} = ⋂ i, (s i) ⁻¹' {x i}`
（有限交仍可测）。值域含于有限个有限值域的乘积：
`Set.range (fun a i => s i a) ⊆ Set.range (fun y : ∀ i, ↥((s i).range) => fun i => y i)`，
而 `∀ i, ↥((s i).range)` 是有限类型（`Fintype`），其像有限。 -/
noncomputable def lpv_piSimple {ι : Type*} [Fintype ι] {X : ι → Type*}
    (s : ∀ i, SimpleFunc α (X i)) : SimpleFunc α (∀ i, X i) where
  toFun a i := s i a
  measurableSet_fiber' x := by
    have h : (fun a => fun i => s i a) ⁻¹' {x} = ⋂ i, (s i) ⁻¹' {x i} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
      constructor
      · intro h i; exact congrFun h i
      · intro h; exact funext h
    rw [h]
    exact MeasurableSet.iInter fun i => (s i).measurableSet_fiber (x i)
  finite_range' := by
    have hsub : Set.range (fun a => fun i => s i a) ⊆
        Set.range (fun y : (∀ i, ↥((s i).range : Set (X i))) => fun i => (y i : X i)) := by
      rintro _ ⟨a, rfl⟩
      exact ⟨fun i => ⟨s i a, SimpleFunc.mem_range_self (s i) a⟩, rfl⟩
    exact Set.finite_range _ |>.subset hsub

/-- **有限乘积的强可测性**：若每个分量 `f i : α → X i` 强可测
（`AEStronglyMeasurable`，只需要 `X i` 带拓扑），则乘积映射
`a ↦ (f i a)_i` 强可测。

证明：对每个 `i` 取强可测代表 `g i` 与简单函数逼近序列 `fs i m`；
有限个 a.e. 等式的交仍为 a.e. 等式（`Filter.eventually_all`，`ι` 有限），
乘积简单函数序列 `m ↦ lpv_piSimple (fun i => fs i m)` 由
`tendsto_pi_nhds` 逐分量收敛到 `a ↦ (g i a)_i`。 -/
theorem lpv_pi_aestronglyMeasurable {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {f : ∀ i, α → X i}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun a => fun i => f i a) μ := by
  classical
  choose g hg hfg using hf
  have hgm : ∀ᵐ a ∂μ, ∀ i, f i a = g i a :=
    Filter.eventually_all.mpr hfg
  refine ⟨fun a i => g i a, ?_, ?_⟩
  · choose fs hfs using hg
    refine ⟨fun m => lpv_piSimple (fun i => fs i m), ?_⟩
    intro a
    exact tendsto_pi_nhds.mpr fun i => hfs i a
  · filter_upwards [hgm] with a ha
    exact funext ha

/-- **`PiLp` 值的有限乘积强可测性**：`PiLp 2 X` 是 `∀ i, X i` 的
`WithLp` 类型同义词，`WithLp.toLp 2` 连续（`PiLp.continuous_toLp`），
故由 `lpv_pi_aestronglyMeasurable` 复合连续映射即得。
这正是 `imgH` 取值所需的 `ℓ²` 乘积形式。 -/
theorem lpv_piLp_aestronglyMeasurable {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {f : ∀ i, α → X i}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun a => WithLp.toLp 2 (fun i => f i a)) μ :=
  (PiLp.continuous_toLp 2 X).comp_aestronglyMeasurable
    (lpv_pi_aestronglyMeasurable hf)

/-! ## 二、闭子空间（完备子模）的强可测性 -/

section Subtype

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **正交投影保持强可测性**：`K.HasOrthogonalProjection` 时
`K.orthogonalProjectionOnto : H →L[ℝ] K` 连续（实为 1-Lipschitz，
`Submodule.lipschitzWith_orthogonalProjectionOnto`），
故 `g` 强可测 ⟹ `a ↦ K.orthogonalProjectionOnto (g a)` 强可测。 -/
theorem lpv_orthogonalProjection_aestronglyMeasurable {K : Submodule ℝ H}
    [K.HasOrthogonalProjection] {g : α → H} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun a => K.orthogonalProjectionOnto (g a)) μ :=
  (K.orthogonalProjectionOnto.continuous).comp_aestronglyMeasurable hg

/-- 属于子空间的点，其正交投影就是它本身
（`Submodule.orthogonalProjectionOnto_mem_subspace_eq_self` 的展开形式）：
`x ∈ K ⟹ P x = ⟨x, hx⟩`。这是把投影值换回子类型值的桥梁。 -/
theorem lpv_orthogonalProjection_eq_of_mem {K : Submodule ℝ H} [K.HasOrthogonalProjection]
    {x : H} (hx : x ∈ K) : K.orthogonalProjectionOnto x = ⟨x, hx⟩ :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩

omit [MeasurableSpace α] in
/-- **子空间取值的总函数**：`g a ∈ K` 时取 `⟨g a, _⟩`，否则取 `0`。
因为成员性只 a.e. 成立，必须把 `t ↦ ⟨g t, _⟩` 总函数化才能写成
`AEStronglyMeasurable`；这与 `h1ZeroLp` 的总函数化方式一致。 -/
noncomputable def lpv_mkSubtype (K : Submodule ℝ H) (g : α → H) : α → K := by
  classical
  exact fun a => if h : g a ∈ K then ⟨g a, h⟩ else 0

omit [MeasurableSpace α] in
/-- 成员时 `lpv_mkSubtype` 的取值：`g a ∈ K ⟹ lpv_mkSubtype K g a = ⟨g a, ha⟩`。 -/
theorem lpv_mkSubtype_eq_of_mem {K : Submodule ℝ H} {g : α → H} {a : α}
    (ha : g a ∈ K) : lpv_mkSubtype K g a = ⟨g a, ha⟩ := by
  classical
  simp only [lpv_mkSubtype, dite_eq_left ha]

/-- **闭子空间取值的强可测性**：若 `g : α → H` 强可测且 a.e. 落在完备子模
`K` 中，则总函数 `lpv_mkSubtype K g` 强可测。

证明：`a ↦ K.orthogonalProjectionOnto (g a)` 强可测
（`lpv_orthogonalProjection_aestronglyMeasurable`），
而在 `g a ∈ K` 的 a.e. 集上它等于 `⟨g a, _⟩ = lpv_mkSubtype K g a`
（`lpv_orthogonalProjection_eq_of_mem`），故由 `AEStronglyMeasurable.congr` 得证。 -/
theorem lpv_mkSubtype_aestronglyMeasurable {K : Submodule ℝ H} [K.HasOrthogonalProjection]
    {g : α → H} (hg : AEStronglyMeasurable g μ) (hmem : ∀ᵐ a ∂μ, g a ∈ K) :
    AEStronglyMeasurable (lpv_mkSubtype K g) μ := by
  classical
  refine AEStronglyMeasurable.congr (lpv_orthogonalProjection_aestronglyMeasurable hg) ?_
  filter_upwards [hmem] with a ha
  rw [lpv_mkSubtype_eq_of_mem ha, lpv_orthogonalProjection_eq_of_mem ha]

/-- **完备空间中闭子模有正交投影**：`K` 闭于完备空间 `H` 时 `K` 完备，
故 `Submodule.HasOrthogonalProjection.ofCompleteSpace` 适用。
（实例化到 `K = h1zSub Ω` 时也可直接用已证的 `h1zSub_completeSpace`。） -/
theorem lpv_hasOrthogonalProjection_of_isClosed [CompleteSpace H] {K : Submodule ℝ H}
    (hK : IsClosed (K : Set H)) : K.HasOrthogonalProjection := by
  have : CompleteSpace K := hK.isComplete.completeSpace_coe
  infer_instance

end Subtype

/-! ## 三、应用：`MemL2H1ZeroTime` 的 `V` 值强可测性 -/

open otherSpaces in
/-- **`V = H1ZeroSpace Ω` 值的总函数化**：`w ∈ H^1_0(Ω)`（即
`MemWkp0On 2 1 Ω w`）时取 `h1zMk Ω ⟨w, _⟩`，否则取 `0`。

这是 `t ↦ h1zMk Ω ⟨u t, _⟩`（成员性只 a.e. 成立，`_` 不能写成全局证明项）
的规范总函数版本；`h1zMkTime_eq` 说明在成员处它与 `h1zMk` 一致。 -/
noncomputable def h1zMkTime {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) : H1ZeroSpace Ω := by
  classical
  exact if h : MemWkp0On 2 1 Ω w then h1zMk Ω ⟨w, h⟩ else 0

open otherSpaces in
/-- 成员时 `h1zMkTime` 就是 `h1zMk`：`h : MemWkp0On 2 1 Ω w` 时
`h1zMkTime Ω w = h1zMk Ω ⟨w, h⟩`。 -/
theorem h1zMkTime_eq {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkp0On 2 1 Ω w) :
    h1zMkTime Ω w = h1zMk Ω ⟨w, h⟩ := by
  classical
  simp only [h1zMkTime, dite_eq_left h]

open otherSpaces in
set_option maxHeartbeats 1000000 in
/-- **交货引理：`L²(0,T;V)` 的 `V` 值强可测性**（`V = H^1_0(Ω)`）。

若 `u ∈ L²(0,T;H^1_0(Ω))`（编码形式 `MemL2H1ZeroTime Ω T u`），则
`t ↦ h1zMk Ω ⟨u t, _⟩` 关于 `volume.restrict (Ioo 0 T)` 强可测；
用总函数化写为 `AEStronglyMeasurable (fun t => h1zMkTime Ω (u t))`，
由 `h1zMkTime_eq` 在 a.e. 处它就是 `h1zMk Ω ⟨u t, _⟩`。

证明分三步（对应本文件前两层）：

* `MemL2H1ZeroTime` 给出 `t ↦ [u t]` 与每个 `t ↦ [∂_i u t]` 的
  `AEStronglyMeasurable`（取值于 `L²(Ω)`）；由 `lpv_piLp_aestronglyMeasurable`
  得 `F t = WithLp.toLp 2 (Fin.cons [u t] ([∂_i u t])_i)` 强可测；
* 在 `u t ∈ H^1_0(Ω)` 的 a.e. 集上 `F t = imgH Ω ⟨u t, _⟩ ∈ h1zSub Ω`
  （分量由 `h1ZeroLp_eq_toLp` 与 `imgFun` 的定义逐项对应）；
* `h1zSub Ω` 是完备子模（`h1zSub_completeSpace`），由
  `lpv_mkSubtype_aestronglyMeasurable` 得 `lpv_mkSubtype (h1zSub Ω) F` 强可测，
  再与 `fun t => h1zMkTime Ω (u t)` 作 a.e. 改写（`h1zMkTime_eq`、
  `lpv_mkSubtype_eq_of_mem`）。 -/
theorem h1z_memL2H1ZeroTime_aestronglyMeasurable {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u) :
    AEStronglyMeasurable (fun t => h1zMkTime Ω (u t)) (volume.restrict (Set.Ioo 0 T)) := by
  classical
  obtain ⟨hwkp, -, hLp, -, hDer⟩ := hu
  let F : ℝ → H1Hilb Ω := fun t =>
    WithLp.toLp 2 (Fin.cons (h1ZeroLp Ω (u t))
      (fun i => h1ZeroLp Ω (weakDerivRep (u t) i)))
  have hF : AEStronglyMeasurable F (volume.restrict (Set.Ioo 0 T)) := by
    dsimp only [F]
    apply lpv_piLp_aestronglyMeasurable (μ := volume.restrict (Set.Ioo 0 T))
      (X := fun _ : Fin (n + 1) => L2 Ω)
    intro j
    refine Fin.cases ?_ ?_ j
    · simpa using hLp
    · intro i
      simpa using hDer i
  have hF_eq : ∀ (t : ℝ) (ht : MemWkp0On 2 1 Ω (u t)), F t = imgH Ω ⟨u t, ht⟩ := by
    intro t ht
    apply PiLp.ext
    intro j
    refine Fin.cases ?_ ?_ j
    · simp [F, imgH, imgFun, h1ZeroLp_eq_toLp (memLp_of_memWkp0On ht)]
    · intro i
      simp [F, imgH, imgFun, h1ZeroLp_eq_toLp (memLp_weakDerivRep_of_memWkp0On ht i)]
  have hmemF : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), F t ∈ h1zSub Ω := by
    filter_upwards [hwkp] with t ht
    rw [hF_eq t ht]
    exact h1zSub_mem_iff.mpr ⟨⟨u t, ht⟩, rfl⟩
  have hproj : AEStronglyMeasurable (lpv_mkSubtype (h1zSub Ω) F)
      (volume.restrict (Set.Ioo 0 T)) :=
    lpv_mkSubtype_aestronglyMeasurable hF hmemF
  refine AEStronglyMeasurable.congr hproj ?_
  filter_upwards [hwkp] with t ht
  have hFt : F t ∈ h1zSub Ω := by
    rw [hF_eq t ht]
    exact h1zSub_mem_iff.mpr ⟨⟨u t, ht⟩, rfl⟩
  rw [lpv_mkSubtype_eq_of_mem hFt, h1zMkTime_eq ht]
  apply Subtype.ext
  exact hF_eq t ht

open otherSpaces in
/-- 交货引理的底层形式：`t ↦ (h1zMkTime Ω (u t) : H1Hilb Ω)` 也强可测
（子类型到环境的连续嵌入保持强可测性）。 -/
theorem h1z_memL2H1ZeroTime_val_aestronglyMeasurable {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u) :
    AEStronglyMeasurable (fun t => (h1zMkTime Ω (u t) : H1Hilb Ω))
      (volume.restrict (Set.Ioo 0 T)) :=
  continuous_subtype_val.comp_aestronglyMeasurable
    (h1z_memL2H1ZeroTime_aestronglyMeasurable hu)

open otherSpaces in
/-- 交货引理的连续像形式：对任意连续映射 `f : V → Y`（`Y` 只要求拓扑），
`t ↦ f (h1zMkTime Ω (u t))` 强可测。

典型用例：`f` 取 `V` 上的连续线性泛函（如 `h1zToL2 Ω` 或与检验函数的配对），
把 `V` 值可测性传递给实值/`L²` 值函数。 -/
theorem h1z_memL2H1ZeroTime_comp_aestronglyMeasurable {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u)
    {Y : Type*} [TopologicalSpace Y] {f : H1ZeroSpace Ω → Y} (hf : Continuous f) :
    AEStronglyMeasurable (fun t => f (h1zMkTime Ω (u t)))
      (volume.restrict (Set.Ioo 0 T)) :=
  hf.comp_aestronglyMeasurable (h1z_memL2H1ZeroTime_aestronglyMeasurable hu)

/-! ## 四、`L²(0,T;V)` 的范数部分：`MemLpTime` -/

/-- 实数的初等估计：非负有限族的 ℓ² 范数不超过「元素个数 × 公共上界」。 -/
theorem lpv_sqrt_sum_sq_le_card_mul {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (B : ℝ) (hB : ∀ i, a i ≤ B) :
    Real.sqrt (∑ i, a i ^ 2) ≤ (Fintype.card ι : ℝ) * B := by
  have h1 : Real.sqrt (∑ i, a i ^ 2) ≤ ∑ i, a i := by
    calc Real.sqrt (∑ i, a i ^ 2) ≤ Real.sqrt ((∑ i, a i) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => ha i))
      _ = ∑ i, a i := Real.sqrt_sq (Finset.sum_nonneg fun i _ => ha i)
  have h2 : ∑ i, a i ≤ (Fintype.card ι : ℝ) * B := by
    calc ∑ i, a i ≤ ∑ _i, B := Finset.sum_le_sum fun i _ => hB i
      _ = (Fintype.card ι : ℝ) * B := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

open otherSpaces in
/-- **逐点范数界**：`H1ZeroSpace` 的范数不超过 `(n+1)` 倍的 `h1ZeroENorm`。

`‖h1zMk Ω ⟨u, _⟩‖ = (h1HilbertENorm Ω u).toReal = √(a₀² + Σ_i a_i²)`，
而每个 `a_j ≤ (h1ZeroENorm Ω u).toReal`（`eLpNorm_le_wkpENorm`、
`eLpNorm_weakDerivRep_le_wkpENorm`、`h1ZeroENorm_eq`），
再用 `√(Σ a_j²) ≤ Σ a_j ≤ (n+1)·B`（`lpv_sqrt_sum_sq_le_card_mul`）。 -/
theorem h1z_norm_h1zMk_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On 2 1 Ω u) :
    ‖h1zMk Ω ⟨u, hu⟩‖ ≤ ((n : ℝ) + 1) * (h1ZeroENorm Ω u).toReal := by
  rw [h1zMk_norm, h1HilbertENorm_toReal hu]
  have htop : wkpENorm 2 1 Ω u hu.toMemWkpOn ≠ ⊤ :=
    (wkpENorm_lt_top hu.toMemWkpOn).ne
  have h0 : (eLpNorm u 2 (volume.restrict Ω)).toReal
      ≤ (h1ZeroENorm Ω u).toReal := by
    rw [h1ZeroENorm_eq hu]
    exact ENNReal.toReal_mono htop (eLpNorm_le_wkpENorm hu.toMemWkpOn)
  have hi : ∀ i : Fin n, (eLpNorm (weakDerivRep u i) 2 (volume.restrict Ω)).toReal
      ≤ (h1ZeroENorm Ω u).toReal := by
    intro i
    rw [h1ZeroENorm_eq hu]
    exact ENNReal.toReal_mono htop (eLpNorm_weakDerivRep_le_wkpENorm hu.toMemWkpOn i)
  have key := lpv_sqrt_sum_sq_le_card_mul
    (ι := Fin (n + 1))
    (a := Fin.cases (eLpNorm u 2 (volume.restrict Ω)).toReal
      (fun i => (eLpNorm (weakDerivRep u i) 2 (volume.restrict Ω)).toReal))
    (fun j => by
      refine Fin.cases ?_ ?_ j
      · exact ENNReal.toReal_nonneg
      · intro i; exact ENNReal.toReal_nonneg)
    ((h1ZeroENorm Ω u).toReal)
    (fun j => by
      refine Fin.cases ?_ ?_ j
      · exact h0
      · intro i; exact hi i)
  simp only [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ] at key
  simpa using key

open otherSpaces in
set_option maxHeartbeats 1000000 in
/-- **交货引理（`L²` 范数部分）**：`MemL2H1ZeroTime Ω T u` 时
`t ↦ h1zMkTime Ω (u t)` 属于 `L²(0,T;V)`（`V = H1ZeroSpace Ω`），
即它是 Bochner 空间 `Lp (H1ZeroSpace Ω) 2 (volume.restrict (Ioo 0 T))` 的元素。

证明：由 `h1z_norm_h1zMk_le` 得逐点界
`‖h1zMkTime Ω (u t)‖ ≤ (n+1) · (h1ZeroENorm Ω (u t)).toReal`（a.e.），
再用 `eLpNorm_mono_ae_real` 与 `MemL2H1ZeroTime` 的第二个条件
`MemLp (fun t => (h1ZeroENorm Ω (u t)).toReal) 2 μ` 的常数倍
（`MemLp.const_mul`）。 -/
theorem h1z_memLpTime_h1zMkTime {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u) :
    MemLpTime 2 T (fun t => h1zMkTime Ω (u t)) := by
  classical
  have hAE := h1z_memL2H1ZeroTime_aestronglyMeasurable hu
  obtain ⟨hwkp, hLp, -, -, -⟩ := hu
  have hLp' : MemLp (fun t => ((n : ℝ) + 1) * (h1ZeroENorm Ω (u t)).toReal)
      2 (volume.restrict (Set.Ioo 0 T)) := hLp.const_mul ((n : ℝ) + 1)
  refine lt_of_le_of_lt (eLpNorm_mono_ae_real hAE ?_) hLp'
  filter_upwards [hwkp] with t ht
  rw [h1zMkTime_eq ht]
  exact h1z_norm_h1zMk_le ht

end LeanProject.PDE
