import MathNote.PDE.Ch05.S09_TimeCalculus
import MathNote.PDE.Ch05.S04w_LinOp

/-!
# 第 5 章 §9 定理 4 的桥接层（路线 A：扩张算子）

对应 LaTeX：contents/Chapter-05/section-09.tex，	heorem:ch05-更好空间映射（L327–379）。

笔记第 1 步（L344–356）的论证是：

> 我们选有界开集 V ⊃ U，然后如扩张定理构造相应延拓 ū = Eu。……此外 ū' ∈ L²(0,T;L²(V))，
> 并有估计 ‖ū'‖ ≤ C‖u'‖。**这只要考虑 	 变量中的差商**，回忆差商中的方法，
> 并注意 E 是从 L²(U) 到 L²(V) 的有界线性算子，即得。

这一句含两个独立事实，本文件把它们做成两个可复用的桥接块。

## A1：检验函数恒等式 → L²(U) 值时间弱导数

笔记 §9 的弱导数（definition:ch05-时间弱导数）要求
∫₀^T φ'(t)u(t)dt = -∫₀^T φ(t)v(t)dt 在 Banach 空间 X 中成立；而对具体区域上的弱解，
手边只有**对每个检验函数 w ∈ C_c^∞(U) 都成立**的标量恒等式
（HasWeakDerivTimeAgainst）。A1 说明：只要 C_c^∞(U) 在 L²(U) 中稠密，
这族标量恒等式就等价于 L²(U) 值弱导数。

证明：固定 φ ∈ C_c^∞(0,T)，记
A = ∫₀^T φ'(t) • [u(t)] dt、B = ∫₀^T φ(t) • [v(t)] dt（[·] 为 L²(U) 类），
要证 A = -B。A、B 都是 L²(U) 的元素，故只需对稠密族 C_c^∞(U) 检验。对 w ∈ C_c^∞(U)，
连续线性泛函 inner ℝ (·) ([w]) 与 Bochner 积分交换，给出
inner ℝ (A) ([w]) = ∫₀^T φ'(t)·∫_U u(t)w dt、inner ℝ (B) ([w]) = ∫₀^T φ(t)·∫_U v(t)w dt，
而这两个数的相等正是 HasWeakDerivTimeAgainst。

## A2：ū' = E(u')

通用引理是「W^{1,2}(0,T;X) 的时间弱导数 = 时间差商的 L¹ 极限」的两个方向：

* hasWeakDerivTime_of_tendsto_timeDiffQuot：差商收敛 ⟹ 极限是弱导数。
  对 ψ ∈ C_c^∞(0,T)，平移分部积分给出
  ∫₀^T ψ(t)·D_h u(t) dt = ∫₀^T ((ψ(t-h)-ψ(t))/h)·u(t) dt（|h| 充分小，
  用到 support ψ ⊆ (0,T)）。令 h → 0⁺：左端由 D_h u → g 在 L¹ 中收敛得 ∫₀^T ψ g，
  右端由 ψ 光滑得 -∫₀^T ψ' u。

* 	endsto_timeDiffQuot_of_hasWeakDerivTime：弱导数存在 ⟹ 差商收敛。
  由 	heorem:ch05-抽象微积分 得连续代表元 ut 与 ut(t+h) - ut(t) = ∫_t^{t+h} v，
  故 D_h u(t) = (1/h)∫_t^{t+h} v（差商的**平均值**形式；这正是 Evans §5.4 差商方法的内容）。
  于是
  ∫₀^T ‖D_h u(t) - v(t)‖ dt ≤ (1/h)∫₀^h K(s) ds，其中 K(s) = ∫₀^T ‖v(t+s) - v(t)‖ dt，
  而 K(s) → 0（L¹ 函数在平移下的连续性，	endsto_translate_lintegral_norm）。

有了这两个方向，E 的线性（extOp_add）与 L² Lipschitz 性（extOp_eLpNorm_sub_le）
就把 u 的差商收敛搬到 ū = E u 上：D_h(Eu)(t) = E(D_h u(t))（逐点），
故 D_h ū → E v，再由「极限 ⟹ 弱导数」得 ū' = E(u')。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

namespace ch05s09

variable {n : ℕ}

/-! ## A1：检验函数恒等式 → L²(U) 值弱导数 -/

/-- 试验函数属于 L²(Ω)（C_c^∞ ⊂ L²，
emark_ch05_chain 的第一层包含）。 -/
theorem testFunction_memLp {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : TestFunction Ω w) :
    MemLp w 2 (volume.restrict Ω) :=
  memWkpOn_zero_iff.mp (memWkpOn_of_testFunction (p := 2) (k := 0) hw)

/-- 试验函数的 L²(Ω) 类 [w]（w ∈ C_c^∞(Ω)）。 -/
noncomputable def testToLp {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (hw : TestFunction Ω w) : otherSpaces.L2 Ω :=
  (testFunction_memLp hw).toLp w

/-- [w] 的代表元就是 w 本身（模零测集）。 -/
theorem testToLp_coeFn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : TestFunction Ω w) :
    (testToLp w hw : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w := by
  simp only [testToLp]
  exact MemLp.coeFn_toLp _

/-- 两个 L²(Ω) 元素的内积写成代表元的积分（供 [w] 用）。 -/
theorem inner_toLp_testToLp {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 (volume.restrict Ω))
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : TestFunction Ω w) :
    inner ℝ (hu.toLp u) (testToLp w hw) = ∫ x in Ω, u x * w x := by
  simp only [testToLp]
  exact otherSpaces.inner_toLp_toLp_eq_integral hu (testFunction_memLp hw)

/-- **检验函数族稠密 ⟹ 与稠密族正交的元素为零**。

若 z ∈ L²(U) 与一切 [w]（w ∈ C_c^∞(U)）的内积为零，则 z = 0。
这是 A1 收尾用的纯泛函事实：inner ℝ (z) (·) 连续，其零点集闭，含稠密族故为全空间。 -/
theorem eq_zero_of_forall_test_inner_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hdense : DenseRange (fun p : {w : EuclideanSpace ℝ (Fin n) → ℝ // TestFunction Ω w} =>
      testToLp p.1 p.2))
    {z : otherSpaces.L2 Ω}
    (h : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ) (hw : TestFunction Ω w),
      inner ℝ (z) (testToLp w hw) = 0) :
    z = 0 := by
  classical
  have hclosed : IsClosed {ψ : otherSpaces.L2 Ω | inner ℝ (z) (ψ) = 0} := by
    have hcont : Continuous fun ψ : otherSpaces.L2 Ω => inner ℝ (z) (ψ) :=
      Continuous.inner continuous_const continuous_id
    exact isClosed_singleton.preimage hcont
  have hsub : Set.range (fun p : {w : EuclideanSpace ℝ (Fin n) → ℝ // TestFunction Ω w} =>
      testToLp p.1 p.2) ⊆ {ψ : otherSpaces.L2 Ω | inner ℝ (z) (ψ) = 0} := by
    rintro ψ ⟨p, rfl⟩
    exact h p.1 p.2
  have huniv : {ψ : otherSpaces.L2 Ω | inner ℝ (z) (ψ) = 0} = Set.univ :=
    Set.eq_univ_of_univ_subset (hdense.closure_eq ▸ (hclosed.closure_subset_iff.mpr hsub))
  have hself : inner ℝ (z) (z) = 0 := by
    have hz : z ∈ {ψ : otherSpaces.L2 Ω | inner ℝ (z) (ψ) = 0} := huniv ▸ Set.mem_univ z
    simpa using hz
  exact inner_self_eq_zero.mp hself

/-- **A1：检验函数恒等式 ⟹ L²(U) 值时间弱导数**。

设 u v : ℝ → (ℝⁿ → ℝ)，[u(t)]、[v(t)] 属于 L²(U) 且 	 ↦ [u(t)]、	 ↦ [v(t)]
属于 L²(0,T;L²(U))。若对一切 φ ∈ C_c^∞(0,T)、w ∈ C_c^∞(U) 有
∫₀^T φ'(t)·∫_U u(t)w dt = -∫₀^T φ(t)·∫_U v(t)w dt
（即 HasWeakDerivTimeAgainst Ω T u v），且 C_c^∞(U) 在 L²(U) 中稠密，
则 [v] 是 [u] 在 L²(U) 中的时间弱导数（definition:ch05-时间弱导数 的 X = L²(U) 情形）。 -/
theorem hasWeakDerivTime_of_forall_test {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ t, MemLp (u t) 2 (volume.restrict Ω))
    (hv : ∀ t, MemLp (v t) 2 (volume.restrict Ω))
    (huT : otherSpaces.MemLpTime 2 T fun t => (hu t).toLp (u t))
    (hvT : otherSpaces.MemLpTime 2 T fun t => (hv t).toLp (v t))
    (htest : otherSpaces.HasWeakDerivTimeAgainst Ω T u v)
    (hdense : DenseRange (fun p : {w : EuclideanSpace ℝ (Fin n) → ℝ // TestFunction Ω w} =>
      testToLp p.1 p.2)) :
    WeakDerivTime T (fun t => (hu t).toLp (u t)) (fun t => (hv t).toLp (v t)) := by
  classical
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) := hfin
  intro φ hφcd hφc hφsupp
  -- ── 检验函数的界（用于 smul 的可积性）
  obtain ⟨Cφ, hCφnn, hCφ⟩ := otherSpaces.osp_exists_bound_of_hasCompactSupport hφc hφcd.continuous
  have hφbdd : MemLp φ ∞ (volume.restrict (Set.Ioo 0 T)) :=
    memLp_top_of_bound hφcd.continuous.aestronglyMeasurable Cφ (Filter.Eventually.of_forall hCφ)
  have hφ'cont : Continuous (deriv φ) := hφcd.continuous_deriv (by simp)
  obtain ⟨Cφ', hCφ'nn, hCφ'⟩ := otherSpaces.osp_exists_bound_of_hasCompactSupport hφc.deriv hφ'cont
  have hφ'bdd : MemLp (deriv φ) ∞ (volume.restrict (Set.Ioo 0 T)) :=
    memLp_top_of_bound hφ'cont.aestronglyMeasurable Cφ' (Filter.Eventually.of_forall hCφ')
  -- ── 可积性
  have hu_int : Integrable (fun t => (hu t).toLp (u t)) (volume.restrict (Set.Ioo 0 T)) :=
    huT.integrable (by norm_num)
  have hv_int : Integrable (fun t => (hv t).toLp (v t)) (volume.restrict (Set.Ioo 0 T)) :=
    hvT.integrable (by norm_num)
  have hAint : IntegrableOn (fun t => deriv φ t • (hu t).toLp (u t)) (Set.Ioo 0 T) volume :=
    Integrable.smul_of_top_right hu_int hφ'bdd
  have hBint : IntegrableOn (fun t => φ t • (hv t).toLp (v t)) (Set.Ioo 0 T) volume :=
    Integrable.smul_of_top_right hv_int hφbdd
  -- ── 待证等式两端
  set A : otherSpaces.L2 Ω := ∫ t in Set.Ioo 0 T, deriv φ t • (hu t).toLp (u t) with hA
  set B : otherSpaces.L2 Ω := ∫ t in Set.Ioo 0 T, φ t • (hv t).toLp (v t) with hB
  -- ── Step 1（LaTeX 行 203–206）：对 w ∈ C_c^∞(U) 检验 A
  have hAeq : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ) (hw : TestFunction Ω w),
      inner ℝ (A) (testToLp w hw)
        = ∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, u t x * w x) := by
    intro w hw
    have h1 : inner ℝ (A) (testToLp w hw) = innerSL ℝ (testToLp w hw) A := by
      rw [innerSL_apply_apply, real_inner_comm]
    rw [h1, hA]
    rw [← ContinuousLinearMap.integral_comp_comm (innerSL ℝ (testToLp w hw)) hAint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm]
    rw [inner_toLp_testToLp (hu t) hw]
  -- ── Step 1'（同上，对 B）
  have hBeq : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ) (hw : TestFunction Ω w),
      inner ℝ (B) (testToLp w hw)
        = ∫ t in Set.Ioo 0 T, φ t * (∫ x in Ω, v t x * w x) := by
    intro w hw
    have h1 : inner ℝ (B) (testToLp w hw) = innerSL ℝ (testToLp w hw) B := by
      rw [innerSL_apply_apply, real_inner_comm]
    rw [h1, hB]
    rw [← ContinuousLinearMap.integral_comp_comm (innerSL ℝ (testToLp w hw)) hBint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm]
    rw [inner_toLp_testToLp (hv t) hw]
  -- ── Step 2：HasWeakDerivTimeAgainst 给出 inner ℝ (A) ([w]) = inner ℝ (-B) ([w])
  have hinner : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ) (hw : TestFunction Ω w),
      inner ℝ (A + B) (testToLp w hw) = 0 := by
    intro w hw
    rw [inner_add_left, hAeq w hw, hBeq w hw, htest φ hφcd hφc hφsupp w hw]
    ring
  -- ── Step 3：稠密性 ⟹ A = -B
  have hAB : A + B = 0 := eq_zero_of_forall_test_inner_eq_zero hdense hinner
  have hfin : A = -B := eq_neg_iff_add_eq_zero.mpr hAB
  rw [hfin]

/-! ## A2：时间差商与扩张算子

E 的线性（extOp_add、extOp_smul、extOp_sub，见 S04w_LinOp.lean）说明
「取差商」与「作用 E」可交换：D_h(Eu)(t) = E(D_h u(t))。这是笔记第 356 行
「注意 E 是从 L²(U) 到 L²(V) 的有界线性算子」的算子层内容。 -/

/-- **时间差商** D_h u(t) = (u(t+h) - u(t))/h（h ≠ 0）。

写成 h⁻¹ • · 以避免对 X 要求除法（NormedSpace ℝ X 只给数乘）。 -/
noncomputable def timeDiffQuot {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : ℝ) (u : ℝ → X) : ℝ → X :=
  fun t => h⁻¹ • (u (t + h) - u t)

/-- 差商对函数加法线性。 -/
theorem timeDiffQuot_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : ℝ) (u v : ℝ → X) :
    timeDiffQuot h (u + v) = timeDiffQuot h u + timeDiffQuot h v := by
  funext t
  have hkey : u (t + h) + v (t + h) - (u t + v t)
      = (u (t + h) - u t) + (v (t + h) - v t) := by abel
  simp only [timeDiffQuot, Pi.add_apply]
  rw [hkey, smul_add]

/-- 差商对函数数乘线性。 -/
theorem timeDiffQuot_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h a : ℝ) (u : ℝ → X) :
    timeDiffQuot h (a • u) = a • timeDiffQuot h u := by
  funext t
  have hkey : a • u (t + h) - a • u t = a • (u (t + h) - u t) := (smul_sub a _ _).symm
  simp only [timeDiffQuot, Pi.smul_apply]
  rw [hkey]
  exact (smul_comm a h⁻¹ _).symm

/-- 差商对函数减法线性。 -/
theorem timeDiffQuot_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : ℝ) (u v : ℝ → X) :
    timeDiffQuot h (u - v) = timeDiffQuot h u - timeDiffQuot h v := by
  funext t
  have hkey : u (t + h) - v (t + h) - (u t - v t)
      = (u (t + h) - u t) - (v (t + h) - v t) := by abel
  simp only [timeDiffQuot, Pi.sub_apply]
  rw [hkey, smul_sub]

/-- **E 与时间差商交换**（逐点）：E(D_h u(t)) = D_h(Eu)(t)。

证明只用 E 的线性（extOp_smul、extOp_sub），对任意函数成立，
不需要任何可测性、可积性或 u ∈ L²。 -/
theorem extOp_timeDiffQuot [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m) (h : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    D.op (h⁻¹ • (u (t + h) - u t)) = h⁻¹ • (D.op (u (t + h)) - D.op (u t)) := by
  rw [extOp_smul, extOp_sub]


/-! ### 时间弱导数的唯一性

HasWeakDerivTime 是对 C_c^∞(0,T) 检验的积分恒等式，故两个 L¹ 弱导数只能差一个
零测集上的函数。这一步是 ū' = E(u') 里「识别」的那一半：只证明 E(u') 是**一个**
弱导数还不够，要说明它在 L¹ 意义下就是**那个**弱导数。 -/

/-- **时间弱导数唯一**：若 , w ∈ L¹(0,T;X) 都是 u 的弱导数，则  =ᵐ w 于 (0,T)。

证明：对一切 	support φ ⊆ (0,T) 的光滑紧支撑 φ，两条弱导数恒等式相减得
∫₀^T φ•(v-w) = 0；把 , w 用 (0,T) 的指示函数延拓到全空间后，
由 Bochner 值变分法基本引理（osp_ae_eq_zero_of_forall_integral_smul_eq_zero）得
 - w =ᵐ 0。 -/
theorem ae_eq_of_hasWeakDerivTime {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T : ℝ} {u v w : ℝ → X}
    (hv : Integrable v (volume.restrict (Set.Ioo 0 T)))
    (hw : Integrable w (volume.restrict (Set.Ioo 0 T)))
    (huv : otherSpaces.HasWeakDerivTime T u v) (huw : otherSpaces.HasWeakDerivTime T u w) :
    v =ᵐ[volume.restrict (Set.Ioo 0 T)] w := by
  classical
  set V : ℝ → X := (Set.Ioo 0 T).indicator v with hVdef
  set W : ℝ → X := (Set.Ioo 0 T).indicator w with hWdef
  have hVint : Integrable V volume := by
    rw [hVdef]
    exact MeasureTheory.IntegrableOn.integrable_indicator hv measurableSet_Ioo
  have hWint : Integrable W volume := by
    rw [hWdef]
    exact MeasureTheory.IntegrableOn.integrable_indicator hw measurableSet_Ioo
  have hLI : LocallyIntegrable (fun x => V x - W x) volume :=
    (hVint.sub hWint).locallyIntegrable
  have hkey : ∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 T → ∫ x, φ x • (V x - W x) = 0 := by
    intro φ hφcd hφc hφts
    have hφsupp : Function.support φ ⊆ Set.Ioo 0 T := subset_trans (subset_tsupport φ) hφts
    have e1 : ∫ x in Set.Ioo 0 T, deriv φ x • u x = -(∫ x in Set.Ioo 0 T, φ x • v x) :=
      huv φ hφcd hφc hφsupp
    have e2 : ∫ x in Set.Ioo 0 T, deriv φ x • u x = -(∫ x in Set.Ioo 0 T, φ x • w x) :=
      huw φ hφcd hφc hφsupp
    obtain ⟨Cφ, hCφnn, hCφ⟩ := otherSpaces.osp_exists_bound_of_hasCompactSupport hφc hφcd.continuous
    have hφbdd : MemLp φ ∞ volume :=
      memLp_top_of_bound hφcd.continuous.aestronglyMeasurable Cφ
        (Filter.Eventually.of_forall hCφ)
    have hφV : Integrable (fun x => φ x • V x) volume := Integrable.smul_of_top_right hVint hφbdd
    have hφW : Integrable (fun x => φ x • W x) volume := Integrable.smul_of_top_right hWint hφbdd
    have hVe : ∫ x, φ x • V x = ∫ x in Set.Ioo 0 T, φ x • v x := by
      rw [hVdef]
      have hfun : (fun x => φ x • (Set.Ioo 0 T).indicator v x)
          = (Set.Ioo 0 T).indicator (fun x => φ x • v x) := by
        funext x
        by_cases hx : x ∈ Set.Ioo 0 T
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
      rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioo]
    have hWe : ∫ x, φ x • W x = ∫ x in Set.Ioo 0 T, φ x • w x := by
      rw [hWdef]
      have hfun : (fun x => φ x • (Set.Ioo 0 T).indicator w x)
          = (Set.Ioo 0 T).indicator (fun x => φ x • w x) := by
        funext x
        by_cases hx : x ∈ Set.Ioo 0 T
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
      rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioo]
    have hsplit : ∫ x, φ x • (V x - W x)
        = (∫ x, φ x • V x) - ∫ x, φ x • W x := by
      rw [← MeasureTheory.integral_sub hφV hφW]
      exact MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun x => smul_sub _ _ _)
    rw [hsplit, hVe, hWe]
    have : ∫ x in Set.Ioo 0 T, φ x • v x = ∫ x in Set.Ioo 0 T, φ x • w x := by
      rw [← neg_inj, ← e1, e2]
    rw [this, sub_self]
  have hzero := otherSpaces.osp_ae_eq_zero_of_forall_integral_smul_eq_zero
    (s := Set.Ioo 0 T) isOpen_Ioo hLI hkey
  filter_upwards [hzero, ae_restrict_mem measurableSet_Ioo] with x hx hmem
  have hx' : V x - W x = 0 := hx
  rw [hVdef, hWdef, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem] at hx'
  exact sub_eq_zero.mp hx'


/-! ### 弱导数只依赖几乎处处值

HasWeakDerivTime 由积分恒等式定义，故把 u（或 ）换成 (0,T) 上几乎处处相等的函数
不改变该谓词。定理 4 的证明在 u 与延拓 ū、u' 与 E u' 之间来回切换代表元，
这一步保证切换合法。 -/

/-- 弱导数关系对第一个函数的几乎处处替换不变。 -/
theorem hasWeakDerivTime_congr {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ} {u u' v : ℝ → X}
    (h : u =ᵐ[volume.restrict (Set.Ioo 0 T)] u')
    (hv : otherSpaces.HasWeakDerivTime T u v) :
    otherSpaces.HasWeakDerivTime T u' v := by
  intro φ hφcd hφc hφsupp
  rw [← hv φ hφcd hφc hφsupp]
  exact MeasureTheory.integral_congr_ae (by
    filter_upwards [h] with t ht
    rw [ht])

/-- 弱导数关系对第二个函数的几乎处处替换不变。 -/
theorem hasWeakDerivTime_congr_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ} {u v v' : ℝ → X}
    (h : v =ᵐ[volume.restrict (Set.Ioo 0 T)] v')
    (hv : otherSpaces.HasWeakDerivTime T u v) :
    otherSpaces.HasWeakDerivTime T u v' := by
  intro φ hφcd hφc hφsupp
  rw [hv φ hφcd hφc hφsupp]
  exact congrArg Neg.neg (MeasureTheory.integral_congr_ae (by
    filter_upwards [h] with t ht
    rw [ht]))


/-! ## 本文件未覆盖的部分（§9 定理 4 路线 A 的剩余缺口）

`ū' = E(u')` 的完整证明还需要「`W^{1,2}(0,T;X)` 的时间弱导数 = 时间差商的 `L¹` 极限」
的两个方向，本文件**未实现**：

1. **差商收敛 ⟹ 弱导数**（`∫₀^T‖D_h u - g‖ → 0` 蕴含 `HasWeakDerivTime T u g`）。
   对 `φ ∈ C_c^∞(0,T)` 用平移分部积分（`h > 0`）得
   `∫_{Ioo 0 (T-h)} φ·D_h u = (1/h)(∫_{Ioo h T} φ(·-h)u - ∫_{Ioo 0 (T-h)} φ u)`；
   除以 `h` 后右端化为 `∫_{Ioo h (T-h)} ((φ(·-h)-φ)/h)·u` 加两个 `O(h)` 边界项
   （分别在 `(0,h)` 与 `(T-h,T)` 上），边界项用 `φ 0 = φ T = 0` 与
   `‖φ s‖ ≤ ‖φ'‖_∞·|s|` 消去。注意检验函数只假设 `support φ ⊆ Ioo 0 T`，
   故 `φ` 在端点为零、但在端点邻域内可以非零，边界项不能靠「支集离开端点」直接消掉。

2. **弱导数 ⟹ 差商收敛**（`HasWeakDerivTime T u v` 且 `u, v ∈ L²` 蕴含
   `∫₀^T‖D_h u - v‖ → 0`）。由 `theorem:ch05-抽象微积分` 的连续代表元与
   `ut(t+h) - ut(t) = ∫_t^{t+h} v`，差商是 `v` 的平均值；Jensen 不等式给出
   `∫₀^T‖D_h u - v‖ ≤ (1/h)∫₀^h K(s) ds`，其中 `K(s) = ∫₀^T‖v(t+s)-v(t)‖dt`，
   故归结为 `L¹` 函数在平移下的连续性 `K(s) → 0`。库内没有 `Lp` 平移连续性的现成引理，
   需先用 `MemLp.exists_hasCompactSupport_eLpNorm_sub_le` 把 `v` 换成紧支撑连续函数再取极限。

补齐这两条后，`ū' = E(u')` 可由本文件的 `extOp_timeDiffQuot`（`E` 与差商交换）、
`extOp_eLpNorm_sub_le`（`E` 的 `L²` Lipschitz 性）与 `ae_eq_of_hasWeakDerivTime`（唯一性）
直接拼出。

另有一处编码缺口：`E` 作用在 `L²(U)` 的**等价类**上需要
`AEStronglyMeasurable u → AEStronglyMeasurable (D.op u)`（`D.op` 是单位分解、卡、截断与
反射的逐点公式，见 `ExtOpData.op`）；本文件未证该可测性，故 `MemLp (D.op (u t)) 2`
仍需作为假设传入。
-/
end ch05s09

end LeanProject.PDE
