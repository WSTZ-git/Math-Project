import Mathlib
import MathNote.PDE.WeakDeriv.WeakDeriv

/-!
# 多指标弱导数与 Sobolev 空间 `W^{k,p}`（M3）

对应 LaTeX：`Chapter-05/section-03.tex`，`proposition:ch05-复合Wkp`。

本文件在 `WeakDeriv.lean` 的单方向弱导数之上，建立：

* 多指标 `D^α` 的迭代弱导数 `HasWeakDerivMulti`
* Sobolev 空间 `W^{k,p}(Ω)` 的谓词 `MemWkpOn`

## 表示选择

多指标用**方向列表** `List (Fin n)` 表示，而不是 `Fin n → ℕ`。
理由：迭代求导天然是列表结构，递归定义与归纳证明都直接；两者的等价
（多重指标 ↔ 带重复的坐标列表）留作后续的 `Multiset` 桥接。

`D^{[i₁,…,i_k]} u = ∂_{i₁} ⋯ ∂_{i_k} u`。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- 多指标（用方向列表表示）。 -/
abbrev MultiIndex (n : ℕ) := List (Fin n)

/-- 迭代弱导数：`HasWeakDerivMulti u is g` 表示 `g = D^{is} u` 是弱导数意义下的。

**对应笔记 `\label{definition:ch05-弱偏导数}`**（`Chapter-05/section-02.tex:191`）
的多重指标情形：笔记用「一次分部积分」定义 `D^α u = v`，这里用「逐方向迭代」定义；
两者的联系（迭代形式 ⟹ 笔记的积分恒等式）见 `WeakDeriv/Ch05Def.lean` 的
`extHasWeakDerivMultiOn.integral_byParts`，笔记形式的定义本身是
`HasWeakDerivByParts`。 -/
def HasWeakDerivMulti (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    MultiIndex n → (EuclideanSpace ℝ (Fin n) → ℝ) → Prop
  | [], g => g = u
  | i :: is, g => ∃ h, HasWeakDerivMulti u is h ∧ HasWeakDeriv h g i

/-- 零阶：`D^∅ u = u`。 -/
theorem hasWeakDerivMulti_nil (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasWeakDerivMulti u [] u := rfl

/-- 一阶：单方向就是单方向弱导数。 -/
theorem hasWeakDerivMulti_singleton {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) : HasWeakDerivMulti u [i] g :=
  ⟨u, rfl, h⟩

/-- 迭代弱导数在第一个变量与结果上同时可加。 -/
theorem HasWeakDerivMulti.add :
    ∀ {is : MultiIndex n} {u₁ g₁ u₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ},
      HasWeakDerivMulti u₁ is g₁ → HasWeakDerivMulti u₂ is g₂ →
      HasWeakDerivMulti (u₁ + u₂) is (g₁ + g₂)
  | [], u₁, g₁, u₂, g₂, h₁, h₂ => by
      change g₁ = u₁ at h₁
      change g₂ = u₂ at h₂
      change g₁ + g₂ = u₁ + u₂
      rw [h₁, h₂]
  | _ :: _, u₁, g₁, u₂, g₂, h₁, h₂ => by
      obtain ⟨h₁', hh₁, hg₁⟩ := h₁
      obtain ⟨h₂', hh₂, hg₂⟩ := h₂
      exact ⟨_, HasWeakDerivMulti.add hh₁ hh₂, hg₁.add hg₂⟩

/-- 迭代弱导数对数乘封闭。 -/
theorem HasWeakDerivMulti.const_mul :
    ∀ {is : MultiIndex n} {u g : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ),
      HasWeakDerivMulti u is g → HasWeakDerivMulti (c • u) is (c • g)
  | [], u, g, c, h => by
      change g = u at h
      change c • g = c • u
      rw [h]
  | _ :: _, u, g, c, h => by
      obtain ⟨h', hh, hg⟩ := h
      exact ⟨_, HasWeakDerivMulti.const_mul c hh, hg.const_mul c⟩

/-- 零函数的任意阶弱导数都是零。 -/
theorem hasWeakDerivMulti_zero (is : MultiIndex n) :
    HasWeakDerivMulti (0 : EuclideanSpace ℝ (Fin n) → ℝ) is 0 := by
  induction is with
  | nil => rfl
  | cons i is ih => exact ⟨0, ih, hasWeakDeriv_zero i⟩

/-- Sobolev 空间 `W^{k,p}(Ω)`。 -/
def MemWkpOn (p : ℝ≥0∞) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ is : MultiIndex n, is.length ≤ k →
    ∃ g, HasWeakDerivMulti u is g ∧ MemLp g p (volume.restrict Ω)


/-- 阶数降低：`W^{k,p} ⊆ W^{k',p}`（`k' ≤ k`）。 -/
theorem MemWkpOn.mono {p : ℝ≥0∞} {k k' : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hk : k' ≤ k) (h : MemWkpOn p k Ω u) :
    MemWkpOn p k' Ω u :=
  fun is his => h is (le_trans his hk)

/-- `W^{k,p}` 对加法封闭。

对应笔记 `\label{theorem:ch05-弱导数性质}` 之 (2)、子标签
`\label{theorem:ch05-弱导数性质-2}`。 -/
theorem MemWkpOn.add {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : MemWkpOn p k Ω u₁) (h₂ : MemWkpOn p k Ω u₂) :
    MemWkpOn p k Ω (u₁ + u₂) := by
  intro is his
  obtain ⟨g₁, hg₁, hl₁⟩ := h₁ is his
  obtain ⟨g₂, hg₂, hl₂⟩ := h₂ is his
  exact ⟨g₁ + g₂, hg₁.add hg₂, hl₁.add hl₂⟩

/-- `W^{k,p}` 对数乘封闭。

对应笔记 `\label{theorem:ch05-弱导数性质}` 之 (2)、子标签
`\label{theorem:ch05-弱导数性质-2}`。 -/
theorem MemWkpOn.const_mul {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k Ω u) (c : ℝ) :
    MemWkpOn p k Ω (c • u) := by
  intro is his
  obtain ⟨g, hg, hl⟩ := h is his
  refine ⟨c • g, hg.const_mul c, ?_⟩
  exact hl.const_mul c

/-- 零函数的 `W^{k,p}` 范数有限。 -/
theorem memWkpOn_zero (p : ℝ≥0∞) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    MemWkpOn p k Ω (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
  intro is _
  exact ⟨0, hasWeakDerivMulti_zero is, by simp⟩



/-! ### 迭代经典导数 -/

/-- 迭代经典方向导数 `D^{is} u`（光滑情形）。 -/
noncomputable def iterDeriv (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    MultiIndex n → (EuclideanSpace ℝ (Fin n) → ℝ)
  | [] => u
  | i :: is => fun x => (fderiv ℝ (iterDeriv u is) x) (EuclideanSpace.single i 1)

@[simp] theorem iterDeriv_nil (u : EuclideanSpace ℝ (Fin n) → ℝ) : iterDeriv u [] = u := rfl

theorem iterDeriv_cons (u : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n) (is : MultiIndex n) :
    iterDeriv u (i :: is)
      = fun x => (fderiv ℝ (iterDeriv u is) x) (EuclideanSpace.single i 1) := rfl

/-- 光滑函数的迭代经典导数仍光滑。 -/
theorem contDiff_iterDeriv {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (is : MultiIndex n) : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv u is) := by
  induction is with
  | nil => simpa using hu
  | cons i is ih =>
      rw [iterDeriv_cons]
      exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

/-- **光滑函数存在任意阶弱导数**：`D^{is} u` 就是 `iterDeriv u is`。 -/
theorem hasWeakDerivMulti_iterDeriv {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (is : MultiIndex n) :
    HasWeakDerivMulti u is (iterDeriv u is) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
      rw [iterDeriv_cons]
      exact ⟨iterDeriv u is, ih, hasWeakDeriv_of_contDiff (contDiff_iterDeriv hu is) i⟩



/-- 紧支撑函数的迭代导数仍具紧支撑。 -/
theorem hasCompactSupport_iterDeriv {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : HasCompactSupport u) (is : MultiIndex n) : HasCompactSupport (iterDeriv u is) := by
  induction is with
  | nil => simpa using hc
  | cons i is ih =>
      rw [iterDeriv_cons]
      exact (ih.fderiv ℝ).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
          L (EuclideanSpace.single i 1)) (by simp)

/-- **光滑紧支撑函数属于任意 `W^{k,p}`。**

这是本文件第一个真正的 Sobolev 空间成员性结果：紧支撑保证所有迭代导数连续且有界，
从而落在任意 `Lᵖ` 中。 -/
theorem memWkpOn_of_contDiff_of_hasCompactSupport
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (hc : HasCompactSupport u) (p : ℝ≥0∞) (k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : MemWkpOn p k Ω u := by
  intro is _
  exact ⟨iterDeriv u is, hasWeakDerivMulti_iterDeriv hu is,
    (contDiff_iterDeriv hu is).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_iterDeriv hc is)⟩




/-- `W^{k,p}` 对取负封闭。 -/
theorem MemWkpOn.neg {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k Ω u) :
    MemWkpOn p k Ω (-u) := by
  have := h.const_mul (-1 : ℝ)
  simpa using this

/-- `W^{k,p}` 对减法封闭。 -/
theorem MemWkpOn.sub {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : MemWkpOn p k Ω u₁) (h₂ : MemWkpOn p k Ω u₂) :
    MemWkpOn p k Ω (u₁ - u₂) := by
  have := h₁.add h₂.neg
  simpa only [Pi.sub_apply, sub_eq_add_neg] using this



/-- `W^{k,p}` 对区域包含是反单调的：`Ω₁ ⊆ Ω₂` 时 `W^{k,p}(Ω₂) ⊆ W^{k,p}(Ω₁)`。

对应笔记 `\label{theorem:ch05-弱导数性质}` 之 (3)、子标签
`\label{theorem:ch05-弱导数性质-3}`。 -/
theorem MemWkpOn.mono_set {p : ℝ≥0∞} {k : ℕ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : Ω₁ ⊆ Ω₂) (h : MemWkpOn p k Ω₂ u) :
    MemWkpOn p k Ω₁ u := by
  intro is his
  obtain ⟨g, hg, hl⟩ := h is his
  exact ⟨g, hg, hl.mono_measure (Measure.restrict_mono hΩ (le_refl _))⟩



/-- `W^{0,p}(Ω) = Lᵖ(Ω)`：零阶 Sobolev 空间就是 Lebesgue 空间。

这条验证了 `MemWkpOn` 定义的正确性（零阶时没有求导要求）。 -/
theorem memWkpOn_zero_iff {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemWkpOn p 0 Ω u ↔ MemLp u p (volume.restrict Ω) := by
  constructor
  · intro h
    obtain ⟨g, hg, hl⟩ := h [] (Nat.zero_le _)
    rw [show g = u from hg] at hl
    exact hl
  · intro h is his
    have hlen : is = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp his)
    subst hlen
    exact ⟨u, rfl, h⟩



/-- 常函数的任意非零阶弱导数都是零。 -/
theorem hasWeakDerivMulti_const (c : ℝ) :
    ∀ is : MultiIndex n, is ≠ [] →
      HasWeakDerivMulti (fun _ : EuclideanSpace ℝ (Fin n) => c) is 0
  | [], h => absurd rfl h
  | [_], _ => ⟨fun _ => c, rfl, hasWeakDeriv_const c _⟩
  | _ :: j :: is', _ =>
      ⟨0, hasWeakDerivMulti_const c (j :: is') (by simp), hasWeakDeriv_zero _⟩



/-- 有限测度下 `W^{k,p}` 对指数单调：`q ≤ p` 时 `W^{k,p}(Ω) ⊆ W^{k,q}(Ω)`。

这是 Sobolev 空间的基本包含关系（有界区域上 `Lᵖ` 随 `p` 下降而变大）。 -/
theorem MemWkpOn.mono_exponent {p q : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} [IsFiniteMeasure (volume.restrict Ω)]
    (hpq : q ≤ p) (h : MemWkpOn p k Ω u) : MemWkpOn q k Ω u := by
  intro is his
  obtain ⟨g, hg, hl⟩ := h is his
  exact ⟨g, hg, hl.mono_exponent hpq⟩

/-- 有界区域（更准确：有限测度区域）上的常函数属于任意 `W^{k,p}`。 -/
theorem memWkpOn_const (c : ℝ) (p : ℝ≥0∞) (k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure (volume.restrict Ω)] :
    MemWkpOn p k Ω (fun _ => c) := by
  intro is _
  by_cases h : is = []
  · subst h
    exact ⟨fun _ => c, rfl, memLp_const c⟩
  · exact ⟨0, hasWeakDerivMulti_const c is h, memLp_const 0⟩



/-- 一阶 Sobolev 空间的两种定义一致：`MemWkpOn p 1` 等价于
「`u ∈ Lᵖ` 且每个方向的弱导数都在 `Lᵖ` 中」。 -/
theorem memWkpOn_one_iff {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemWkpOn p 1 Ω u ↔
      MemLp u p (volume.restrict Ω) ∧
        ∀ i : Fin n, ∃ g, HasWeakDeriv u g i ∧ MemLp g p (volume.restrict Ω) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨g, hg, hl⟩ := h [] (by simp)
      rwa [show g = u from hg] at hl
    · intro i
      obtain ⟨g, hg, hl⟩ := h [i] (by simp)
      obtain ⟨h', hh', hhg⟩ := hg
      rw [show h' = u from hh'] at hhg
      exact ⟨g, hhg, hl⟩
  · rintro ⟨hu, hd⟩ is his
    match is, his with
    | [], _ => exact ⟨u, rfl, hu⟩
    | [i], _ => exact ⟨_, ⟨u, rfl, (hd i).choose_spec.1⟩, (hd i).choose_spec.2⟩
    | _ :: _ :: _, hh => exact absurd hh (by simp)



/-- **导数有界的光滑函数属于 `W^{k,p}`**（有限测度区域）。

比 `memWkpOn_of_contDiff_of_hasCompactSupport` 更宽：只要求各阶经典导数
在 `Ω` 上有界，不要求紧支撑。这是 Evans Step 5 中"对光滑 `u` 建立估计"
那一步可用的成员性版本。 -/
theorem memWkpOn_of_bounded_iterDeriv {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) [IsFiniteMeasure (volume.restrict Ω)] {p : ℝ≥0∞}
    (hb : ∀ is : MultiIndex n, is.length ≤ k →
      ∃ C : ℝ, ∀ x ∈ Ω, |iterDeriv u is x| ≤ C) :
    MemWkpOn p k Ω u := by
  intro is his
  obtain ⟨C, hC⟩ := hb is his
  refine ⟨iterDeriv u is, hasWeakDerivMulti_iterDeriv hu is, ?_⟩
  refine MemLp.of_bound (contDiff_iterDeriv hu is).continuous.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
  rw [Real.norm_eq_abs]
  exact hC x hx


/-- `iterDeriv` 对加法线性。 -/
theorem iterDeriv_add (u v : EuclideanSpace ℝ (Fin n) → ℝ) (is : MultiIndex n)
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v) :
    iterDeriv (fun x => u x + v x) is = fun x => iterDeriv u is x + iterDeriv v is x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
      funext x
      simp only [iterDeriv_cons]
      have h1 : iterDeriv (fun x => u x + v x) is = fun x => iterDeriv u is x + iterDeriv v is x := ih
      rw [h1]
      have hd : DifferentiableAt ℝ (fun y => iterDeriv u is y + iterDeriv v is y) x := by
        apply DifferentiableAt.add
        · exact ((contDiff_iterDeriv hu is).differentiable (by simp)).differentiableAt
        · exact ((contDiff_iterDeriv hv is).differentiable (by simp)).differentiableAt
      rw [fderiv_fun_add
        (((contDiff_iterDeriv hu is).differentiable (by simp)).differentiableAt)
        (((contDiff_iterDeriv hv is).differentiable (by simp)).differentiableAt)]
      rfl

/-- `iterDeriv` 与数乘交换。 -/
theorem iterDeriv_const_mul (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (is : MultiIndex n)
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) :
    iterDeriv (fun x => c * u x) is = fun x => c * iterDeriv u is x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
      funext x
      simp only [iterDeriv_cons]
      rw [ih]
      rw [fderiv_const_mul (((contDiff_iterDeriv hu is).differentiable (by simp)).differentiableAt)]
      rfl


/-- `iterDeriv` 与取负交换。 -/
theorem iterDeriv_neg (u : EuclideanSpace ℝ (Fin n) → ℝ) (is : MultiIndex n)
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) :
    iterDeriv (fun x => -u x) is = fun x => -iterDeriv u is x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
      funext x
      simp only [iterDeriv_cons]
      rw [ih]
      show (fderiv ℝ (-(iterDeriv u is)) x) (EuclideanSpace.single i 1) = _
      rw [fderiv_neg]
      rfl

/-- 一阶乘积法则（`iterDeriv` 形式）。 -/
theorem iterDeriv_mul_single {u v : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    {x : EuclideanSpace ℝ (Fin n)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    iterDeriv (fun y => u y * v y) [i] x = iterDeriv u [i] x * v x + u x * iterDeriv v [i] x := by
  show (fderiv ℝ (fun y => u y * v y) x) (EuclideanSpace.single i 1)
      = (fderiv ℝ u x) (EuclideanSpace.single i 1) * v x + u x * (fderiv ℝ v x) (EuclideanSpace.single i 1)
  rw [show (fun y => u y * v y) = u * v from rfl, fderiv_mul hu hv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring


/-- **有限乘积的求导法则**（mathlib 缺）：

`D(∏_{j∈s} g_j)(x) = Σ_{j∈s} (∏_{k∈s\{j}} g_k(x)) • Dg_j(x)` -/
theorem fderiv_finset_prod {ι : Type*} [DecidableEq ι]
    (g : ι → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ (s : Finset ι), (∀ j ∈ s, DifferentiableAt ℝ (g j) x) →
      fderiv ℝ (fun y => ∏ j ∈ s, g j y) x
        = ∑ j ∈ s, (∏ k ∈ s.erase j, g k x) • fderiv ℝ (g j) x := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert a t ha ih =>
      intro h
      have hdt : DifferentiableAt ℝ (fun y => ∏ j ∈ t, g j y) x := by
        have hdiff : ∀ (u : Finset ι), (∀ j ∈ u, DifferentiableAt ℝ (g j) x) →
            DifferentiableAt ℝ (fun y => ∏ j ∈ u, g j y) x := by
          intro u
          induction u using Finset.induction_on with
          | empty => intro _; simpa using differentiableAt_const (1 : ℝ)
          | insert b u' hb ih' =>
              intro hu
              have h1 : (fun y => ∏ j ∈ insert b u', g j y) = fun y => g b y * ∏ j ∈ u', g j y := by
                funext y; rw [Finset.prod_insert hb]
              rw [h1]
              exact (hu b (Finset.mem_insert_self b u')).mul
                (ih' (fun j hj => hu j (Finset.mem_insert_of_mem hj)))
        exact hdiff t (fun j hj => h j (Finset.mem_insert_of_mem hj))
      have hda : DifferentiableAt ℝ (g a) x := h a (Finset.mem_insert_self a t)
      have hpt : (fun y => ∏ j ∈ insert a t, g j y) = fun y => g a y * ∏ j ∈ t, g j y := by
        funext y; rw [Finset.prod_insert ha]
      rw [hpt]
      show fderiv ℝ ((g a) * (fun y => ∏ j ∈ t, g j y)) x
        = ∑ j ∈ insert a t, (∏ k ∈ (insert a t).erase j, g k x) • fderiv ℝ (g j) x
      rw [fderiv_mul hda hdt,
        ih (fun j hj => h j (Finset.mem_insert_of_mem hj)),
        Finset.smul_sum, Finset.sum_insert ha, Finset.erase_insert ha, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hja : j ≠ a := by rintro rfl; exact ha hj
      have hna : a ∉ t.erase j := fun hh => ha (Finset.mem_of_mem_erase hh)
      rw [Finset.erase_insert_of_ne (Ne.symm hja), Finset.prod_insert hna, smul_smul]


end LeanProject.PDE
