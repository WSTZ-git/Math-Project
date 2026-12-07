import MathNote.PDE.Ch05.S09ad_VSide

/-!
# 第 5 章 §9 定理 4：hcont 的**不可推导性**（诊断文件，不含 sorry）

本文件不属于笔记的形式化（笔记里没有对应的环境）；它记录形式化过程中发现的
一条**陈述层**事实，并提供机器检验的证据。

## 一、问题

S09ad_VSide.theorem4_ii'_full 只剩三条假设（hcont、hderiv、hder0），其中

    hcont : ∀ γ, γ.length ≤ m + 1 →
      ContinuousOn (fun s => h1ZeroLpVol (extWcurve D u γ s)) (Set.Icc 0 T)

要求**给定曲线** s ↦ [D^γ(Eu(s))] 在 [0,T] 上逐点连续。

## 二、结论

**hcont 不能由其余假设推出。** 理由是 hcont 与其余假设的**逻辑类型不同**：

* hmeasJu、hLpJu、hderiv 都是关于曲线在 t 上**几乎处处的等价类**的陈述：
  AEStronglyMeasurable 只看 a.e. 类；MemLp（本库版本里就是 eLpNorm f p μ < ∞）
  由积分定义；HasWeakDerivTime（OtherSpaces.lean:2364）是**积分恒等式**
  ∫ φ' • u = -∫ φ • v。三者对曲线在单点（更一般地，零测集上）的改写**完全不变**。
* hcont 逐点给定曲线在 [0,T] 上的值，对单点改写**必然失效**：若 u 在 t₀ ∈ (0,T)
  连续且 u t₀ ≠ 0，把 u(t₀) 改成 0，则 t ↦ [u t] 在 t₀ 处跳到 0，连续性被破坏，
  而一切 a.e. 假设原封不动。

本文件把这两半都证成（update_ae_eq、update_ae_eq_restrict、memLpTime_update、
hasWeakDerivTime_update、not_continuousAt_update、not_continuousOn_update、
exists_not_continuousOn_of_continuousOn、exists_weakDeriv_preserved_not_continuousOn）：
对任意带弱导数的 L²(0,T;X) 连续曲线，都能造出一条**保持全部 a.e. 假设**、
但**不连续**的曲线。故 hcont 独立于其余输入。

## 三、与笔记的关系（笔记是对的）

笔记 theorem:ch05-更好空间映射 (i) 的原文是

    u ∈ C([0,T];H^{m+1}(U))（在一个零测集上重新定义之后）。

括号里的「**在一个零测集上重新定义之后**」承载了实质内容：正确结论是
**存在**连续代表元 F（且 F = u 于 a.e. t），而**不是**给定代表元逐点连续。
section-09.tex 的 Step 3 末句「在 [0,T] ∖ N 上重新定义 u 的各阶空间弱导数为相应的
连续代表元」正是这个意思。所以笔记无需修改，需要修改的是 Lean 侧的陈述。

## 四、正确的 Lean 陈述（建议）

把 hcont 换成**结论**（形式与笔记逐字对应）：

    ∃ F : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ),
      MemCTimeHm Set.univ T (m + 1) F ∧
      u =ᵐ[volume.restrict (Ioo 0 T)] F ∧
      (对一切 t ∈ Icc 0 T，‖F(t)‖_{H^{m+1}} ≤ C(‖u‖_{L²(0,T;H^{m+2})} + ‖u'‖_{L²(0,T;H^m)}))

即 S09o_Rep.exists_representative_memCTimeHm 的结论（该文件已把它写成结论，
但它的证明仍以 hcont 为前提）。得到 F 的分析内核按
V = H² ⊂ H = H¹ ⊂ V* = L² 的 Lions–Magenes 定理走，需要的三条事实在库中已有雏形：

* 配对层绝对连续性 t ↦ ⟪y, u t⟫：S09l_Energy.exists_AC_pairing；
* 范数平方的绝对连续性 + 牛顿–莱布尼茨：S09s_II.exists_continuous_of_hasWeakDerivTime_L1、
  S09m_Final.exists_AC_of_hasWeakDerivTime；
* 一阶能量恒等式（Step 5）：S09s_II.energyIdentity_H1；
* 空间与时间弱导数交换：S09k_Commute.hasWeakDerivTime_derivRep。

缺的是**拼装**：由「弱连续 + 范数连续」经 Radon–Riesz 得「强连续」，再把 H¹ 层的
连续性升到 H^{m+1} 层（每个 |α| ≤ m 取一次，取有限个零测集之并）。

## 五、hderiv／hder0 的同类问题

* hder0（逐时刻空间弱导数关系）与 hcont 同型：逐点给定曲线值，同样不可能由
  a.e. 输入推出。S09o_Rep.exists_representative_memCTimeHm 已把它变成**结论**
  （其第三分项），但前提仍是 hcont。
* hderiv 含一条**不可省**的基例：α = [] 的实例说的正是
  「t ↦ [Eu(t)] 的时间弱导数是 t ↦ [Ev(t)]」，即「v 是 u 的时间弱导数」（经 E 搬运）。
  其余 |α| ≥ 1 的实例可由 S09k_Commute.hasWeakDerivTime_derivRep 推出，
  故 hderiv 可**归约**为这一条基例，但不能**消除**（theorem4_ii'_full 的其余假设
  都不含 u 与 v 之间的任何时间关系）。

## 六、更强的事实：删去 hcont 后定理为假

不只是「推不出」：theorem4_ii'_full 若删去 hcont，则它对**一切** t ∈ [0,T] 的
逐点极大值估计是**假**命题。取一条满足其余假设的曲线 u（例如在 t 上取常值，
或用本文件的构造），在单个内点 t₀ 把 u(t₀) 换成 c • φ（φ ∈ W^{m+2,2}(U) 固定、
c → ∞）：

* hmeasJu、hLpJu、hderiv 是 a.e.（积分）陈述，不受影响；
* hdW、hder0 在 t₀ 处只是「同一个 H^{m+2} 函数的各阶弱导数之间的关系」，
  对 c • φ 照样成立；
* 结论左端 ‖u(t₀)‖_{H^{m+1}} 随 c → ∞ 无界，而右端 totalBound 只依赖
  L²(0,T) 范数、与 c 无关 —— 不等式在 t₀ 处失效。

故 hcont 不能「消掉」，只能把结论改成关于**连续代表元** F 的陈述（第四节）；
这与笔记原文的「在一个零测集上重新定义之后」逐字一致。
-/

set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace ch05s09

open otherSpaces

/-! ## 1. 单点改写：volume-几乎处处相等

Function.update u t₀ z 与 u 只在 {t₀} 上不同，而 volume {t₀} = 0。 -/

section PointUpdate

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **单点改写是 volume-几乎处处的改写**。 -/
theorem update_ae_eq (u : ℝ → X) (t₀ : ℝ) (z : X) :
    (Function.update u t₀ z) =ᵐ[(volume : Measure ℝ)] u := by
  filter_upwards [show ∀ᵐ t ∂(volume : Measure ℝ), t ≠ t₀ by
    rw [MeasureTheory.ae_iff]
    simp] with t ht
  exact Function.update_of_ne ht z u

/-- 单点改写也是 volume.restrict (Ioo 0 T)-几乎处处的改写。 -/
theorem update_ae_eq_restrict {T : ℝ} (u : ℝ → X) (t₀ : ℝ) (z : X) :
    (Function.update u t₀ z) =ᵐ[(volume.restrict (Set.Ioo 0 T))] u :=
  ae_restrict_of_ae (update_ae_eq u t₀ z)

/-! ## 2. L²(0,T;X) 成员性对单点改写不变 -/

/-- **MemLpTime 对单点改写不变**：MemLp 由 eLpNorm（积分）定义。 -/
theorem memLpTime_update {T t₀ : ℝ} {u : ℝ → X} (h : MemLpTime 2 T u) (z : X) :
    MemLpTime 2 T (Function.update u t₀ z) :=
  MemLp.ae_eq (update_ae_eq_restrict u t₀ z).symm h

/-! ## 3. 时间弱导数关系对单点改写不变

HasWeakDerivTime 是积分恒等式，积分不看见单点。 -/

/-- **时间弱导数关系对单点改写不变**（u 一侧；v 一侧同理）。 -/
theorem hasWeakDerivTime_update {T t₀ : ℝ} {u v : ℝ → X}
    (h : HasWeakDerivTime T u v) (z : X) :
    HasWeakDerivTime T (Function.update u t₀ z) v := by
  intro φ hφcd hφc hφsupp
  have hcongr : (∫ t in Set.Ioo 0 T, (deriv φ t) • Function.update u t₀ z t)
      = ∫ t in Set.Ioo 0 T, (deriv φ t) • u t := by
    refine integral_congr_ae ?_
    filter_upwards [update_ae_eq_restrict u t₀ z] with t ht
    rw [ht]
  rw [hcongr, h φ hφcd hφc hφsupp]

end PointUpdate

/-! ## 4. 单点改写破坏逐点连续性 -/

section Continuity

variable {X : Type*} [NormedAddCommGroup X] [TopologicalSpace X] [T2Space X]

/-- **单点改写破坏该点的连续性**：在 {t₀}ᶜ 上改写后的函数与原函数相同，
故沿 𝓝[≠] t₀ 的极限仍为 f t₀；而改写后的值 f t₀ + y 与之相差 y ≠ 0。 -/
theorem not_continuousAt_update {f : ℝ → X} {t₀ : ℝ} (hf : ContinuousAt f t₀) {y : X}
    (hy : y ≠ 0) :
    ¬ ContinuousAt (Function.update f t₀ (f t₀ + y)) t₀ := by
  intro hg
  have hgf : (Function.update f t₀ (f t₀ + y)) =ᶠ[𝓝[≠] t₀] f := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Function.update_of_ne (by simpa using ht) _ _
  have h1 : Tendsto f (𝓝[≠] t₀) (𝓝 (f t₀ + y)) := by
    have hmap : map f (𝓝[≠] t₀)
        = map (Function.update f t₀ (f t₀ + y)) (𝓝[≠] t₀) :=
      Filter.map_congr hgf.symm
    have h3 : Tendsto (Function.update f t₀ (f t₀ + y)) (𝓝[≠] t₀) (𝓝 (f t₀ + y)) := by
      have h4 : Tendsto (Function.update f t₀ (f t₀ + y)) (𝓝[≠] t₀)
          (𝓝 (Function.update f t₀ (f t₀ + y) t₀)) :=
        hg.tendsto.mono_left nhdsWithin_le_nhds
      rwa [Function.update_self] at h4
    show map f (𝓝[≠] t₀) ≤ 𝓝 (f t₀ + y)
    rw [hmap]
    exact h3
  have h2 : Tendsto f (𝓝[≠] t₀) (𝓝 (f t₀)) :=
    hf.tendsto.mono_left nhdsWithin_le_nhds
  have heq : f t₀ + y = f t₀ := tendsto_nhds_unique h1 h2
  have hy0 : y = 0 := by
    have h' : f t₀ + y = f t₀ + 0 := by simpa using heq
    exact add_left_cancel h'
  exact hy hy0

/-- **单点改写破坏 [0,T] 上的连续性**（改写点取在内部）。 -/
theorem not_continuousOn_update {f : ℝ → X} {T t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 T)
    (hf : ContinuousOn f (Set.Icc 0 T)) {y : X} (hy : y ≠ 0) :
    ¬ ContinuousOn (Function.update f t₀ (f t₀ + y)) (Set.Icc 0 T) := by
  intro hg
  have hmem : Set.Icc (0 : ℝ) T ∈ 𝓝 t₀ := Icc_mem_nhds ht₀.1 ht₀.2
  exact not_continuousAt_update (hf.continuousAt hmem) hy (hg.continuousAt hmem)

end Continuity

/-! ## 5. 主结论：a.e. 假设 + 连续 ⟹ 存在一条同 a.e. 类但不连续的曲线 -/

section Main

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [T2Space X]

/-- **hcont 型陈述不可由 a.e. 假设推出**（单条曲线版本）。

若 f 在 [0,T] 上连续、t₀ 是内点且 f t₀ ≠ 0，则存在 g：

* g =ᵐ[volume.restrict (Ioo 0 T)] f（故一切关于 a.e. 类的假设对 g 原样成立）；
* g 在 [0,T] 上**不**连续。

取 g := Function.update f t₀ 0 即可（把 f(t₀) 改成 0）。 -/
theorem exists_not_continuousOn_of_continuousOn {T : ℝ} {f : ℝ → X}
    (hf : ContinuousOn f (Set.Icc 0 T)) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 T)
    (hne : f t₀ ≠ 0) :
    ∃ g : ℝ → X, g =ᵐ[volume.restrict (Set.Ioo 0 T)] f ∧
      ¬ ContinuousOn g (Set.Icc 0 T) := by
  have hy : (-f t₀) ≠ 0 := neg_ne_zero.mpr hne
  exact ⟨Function.update f t₀ (f t₀ + (-f t₀)), update_ae_eq_restrict f t₀ _,
    not_continuousOn_update ht₀ hf hy⟩

/-- **主结论（hcont 独立于 MemLpTime／HasWeakDerivTime）**：

给定 u（L²(0,T;X)、时间弱导数 v ∈ L²(0,T;X)、在 [0,T] 连续、u t₀ ≠ 0），
存在 g 使

* MemLpTime 2 T g（同一 L² 类）；
* HasWeakDerivTime T g v（同一个时间弱导数）；
* g 在 [0,T] 上不连续。

故「s ↦ [g s] 在 [0,T] 上逐点连续」这一型陈述不可能由上述 a.e. 型假设推出。 -/
theorem exists_weakDeriv_preserved_not_continuousOn {T : ℝ}
    {u v : ℝ → X} (hu : MemLpTime 2 T u) (hderiv : HasWeakDerivTime T u v)
    (hcont : ContinuousOn u (Set.Icc 0 T)) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 T)
    (hne : u t₀ ≠ 0) :
    ∃ g : ℝ → X, MemLpTime 2 T g ∧ HasWeakDerivTime T g v ∧
      ¬ ContinuousOn g (Set.Icc 0 T) := by
  have hy : (-u t₀) ≠ 0 := neg_ne_zero.mpr hne
  refine ⟨Function.update u t₀ (u t₀ + (-u t₀)), ?_, ?_, ?_⟩
  · exact memLpTime_update hu _
  · exact hasWeakDerivTime_update hderiv _
  · exact not_continuousOn_update ht₀ hcont hy

end Main

end ch05s09

end LeanProject.PDE
