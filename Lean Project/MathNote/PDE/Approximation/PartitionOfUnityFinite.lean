import MathNote.PDE.Approximation.Approximation

/-!
# 紧集上的光滑单位分解（有限开覆盖）

对应 LaTeX：`Chapter-05/section-03.tex` 的
`corollary:紧集上的光滑单位分解定理`（行 564）。

设 `K ⊆ ℝⁿ` 紧、`V : Fin (N+1) → Set ℝⁿ` 为一族开集（**不要求**相对紧），
`K ⊆ ⋃ i, V i`。则存在 `ζ : Fin (N+1) → ℝⁿ → ℝ` 使

* `ζ i ∈ C^∞` 且具紧支撑；
* `tsupport (ζ i) ⊆ V i`（即 `ζ i ∈ C_c^∞(V i)`）；
* `0 ≤ ζ i ≤ 1`；
* `∑ i, ζ i x = 1` 对一切 `x ∈ K`。

## 证明路线（与 LaTeX 证明的 Step 1--3 对应但更短）

1. 每点 `x ∈ K` 取 `i x` 与半径 `ε x > 0`，使 `ball x (ε x) ⊆ V (i x)`；
   用 `ball x (ε x / 2)` 覆盖 `K`，由紧性得有限子覆盖 `t : Finset ↥K`。
2. 令 `U₀ = ⋃_{x ∈ t} ball x (ε x / 2)`、`W x = ball x (ε x)`。则
   `closure U₀ ⊆ ⋃ x, W x`（`U₀ ⊆ ⋃ W` 且 `⋃ W` 开），`W x ⊆ V (i x)`，
   且 `closure (W x)` 紧。对覆盖 `{W x}` 用 `exists_smoothPartitionOfUnity`
   得 `ψ x`：`0 ≤ ψ x ≤ 1`、`tsupport (ψ x) ⊆ W x`、`∑_x ψ x = 1` 于 `U₀`。
3. 用 `exists_smoothPartitionOfUnity_compact` 取光滑截断 `θ`：`K ⊆ V₀`、
   `closure V₀ ⊆ U₀`、`tsupport θ ⊆ U₀`、`0 ≤ θ ≤ 1`、`θ = 1` 于 `V₀`。
4. 令 `ζ i = θ · ∑_{x : i x = i} ψ x`。则
   * `tsupport (ζ i) ⊆ ⋃_{x : i x = i} tsupport (ψ x) ⊆ V i`；
   * `0 ≤ ζ i`；
   * `ζ i ≤ 1`：在 `θ = 0` 处显然；在 `θ > 0` 处 `y ∈ U₀`，于是子和
     `∑_{x : i x = i} ψ x ≤ ∑_x ψ x = 1`，再乘 `θ ≤ 1`；
   * 在 `K` 上 `θ = 1` 且 `∑_x ψ x = 1`，故 `∑_i ζ i = 1`。

与 LaTeX 证明的差别：LaTeX 把有限覆盖扩充为全空间的局部有限覆盖后取 `ζ i = ψ i`；
这里改为「有限覆盖 + 再乘截断 `θ`」，避免构造无穷覆盖，结论相同（且在 `K` 上恒等于 1）。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- `tsupport (f + g) ⊆ tsupport f ∪ tsupport g`。 -/
theorem tsupport_add_subset {f g : EuclideanSpace ℝ (Fin n) → ℝ} :
    tsupport (fun y => f y + g y) ⊆ tsupport f ∪ tsupport g := by
  refine closure_minimal ?_ ((isClosed_tsupport f).union (isClosed_tsupport g))
  intro y hy
  have hy' : f y + g y ≠ 0 := hy
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  have hf : f y = 0 := by
    by_contra h; exact hcon.1 (subset_closure h)
  have hg : g y = 0 := by
    by_contra h; exact hcon.2 (subset_closure h)
  exact hy' (by rw [hf, hg, add_zero])

/-- 有限和的支撑含于各项支撑之并。 -/
theorem tsupport_finset_sum_subset {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n) → ℝ) :
    tsupport (fun y => ∑ i ∈ s, f i y) ⊆ ⋃ i ∈ s, tsupport (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro y hy
      have hfun : (fun y => ∑ i ∈ (∅ : Finset ι), f i y) = (fun _ => (0 : ℝ)) := by
        funext y; simp
      have hz : (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) = 0 := by funext y; rfl
      rw [hfun, hz, tsupport_zero] at hy
      exact absurd hy (by simp)
  | insert a s ha ih =>
      intro y hy
      have hfun : (fun y => ∑ i ∈ insert a s, f i y)
          = (fun y => f a y + ∑ i ∈ s, f i y) := by
        funext y; rw [Finset.sum_insert ha]
      rw [hfun] at hy
      rcases (Set.mem_union _ _ _).mp (tsupport_add_subset hy) with h | h
      · exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_insert_self a s, h⟩
      · obtain ⟨i, his, hx⟩ := Set.mem_iUnion₂.mp (ih h)
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem his, hx⟩

/-- 零函数具紧支撑（`fun` 形式）。 -/
theorem hasCompactSupport_zero_fun :
    HasCompactSupport (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) := by
  have h0 : (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) = 0 := by funext y; rfl
  rw [h0]
  exact HasCompactSupport.zero

/-- 有限个紧支撑函数之和仍具紧支撑。 -/
theorem hasCompactSupport_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (h : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : (fun y => ∑ i ∈ (∅ : Finset ι), f i y) = (fun _ => (0 : ℝ)) := by
        funext y; simp
      rw [h0]
      exact hasCompactSupport_zero_fun
  | insert a s ha ih =>
      have h1 : HasCompactSupport (f a) := h a (Finset.mem_insert_self a s)
      have h2 : HasCompactSupport (fun y => ∑ i ∈ s, f i y) :=
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have h3 : HasCompactSupport (fun y => f a y + ∑ i ∈ s, f i y) := by
        have hsum := h1.add h2
        have hEq : (f a + fun y => ∑ i ∈ s, f i y)
            = (fun y => f a y + ∑ i ∈ s, f i y) := by
          funext y; rfl
        rwa [hEq] at hsum
      have h4 : (fun y => ∑ i ∈ insert a s, f i y)
          = (fun y => f a y + ∑ i ∈ s, f i y) := by
        funext y; rw [Finset.sum_insert ha]
      rw [h4]
      exact h3

/-- 紧支撑函数乘任意函数（左侧）仍具紧支撑（`fun` 形式，避开 `Pi.mul` 与 `fun` 的
定义相等问题，见本库 README 陷阱 77）。 -/
theorem hasCompactSupport_mul_left' {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasCompactSupport g) : HasCompactSupport (fun y => f y * g y) := by
  have hEq : (f * g) = (fun y => f y * g y) := by funext y; rfl
  rw [← hEq]
  exact HasCompactSupport.mul_left (f := f) hg

/-- 球的闭包紧（`closure (ball x ε) ⊆ closedBall x ε`，后者在欧氏空间中紧）。 -/
theorem isCompact_closure_ball' (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    IsCompact (closure (Metric.ball x ε)) :=
  (isCompact_closedBall x ε).of_isClosed_subset isClosed_closure
    (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)

/-- **紧集上的光滑单位分解定理**（`corollary:紧集上的光滑单位分解定理`）。

`K` 紧、`V i` 开（不要求相对紧）、`K ⊆ ⋃ i, V i` ⟹ 存在 `ζ i ∈ C_c^∞(V i)`，
`0 ≤ ζ i ≤ 1`，且 `∑ i, ζ i = 1` 于 `K` 上。

这是 LaTeX `corollary:紧集上的光滑单位分解定理` 的完整形式；
`Approximation.lean` 的 `exists_smoothPartitionOfUnity_compact` 只是**单个**截断函数
（`K ⋐ {ζ = 1}`、`tsupport ζ ⊆ U`），是本证明第 3 步用到的构件，不是该推论本身。 -/
theorem exists_smoothPartitionOfUnity_finite
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {N : ℕ} (V : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (hVo : ∀ i, IsOpen (V i)) (hcov : K ⊆ ⋃ i, V i) :
    ∃ ζ : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (ζ i)) ∧
      (∀ i, HasCompactSupport (ζ i)) ∧
      (∀ i, tsupport (ζ i) ⊆ V i) ∧
      (∀ i x, 0 ≤ ζ i x) ∧ (∀ i x, ζ i x ≤ 1) ∧
      (∀ x ∈ K, ∑ i, ζ i x = 1) := by
  classical
  -- ### Step 1：每点取球，紧性得有限子覆盖
  have hpt : ∀ x : ↥K, ∃ (i : Fin (N + 1)) (ε : ℝ),
      0 < ε ∧ Metric.ball (x : EuclideanSpace ℝ (Fin n)) ε ⊆ V i := by
    intro x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov x.2)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hVo i) (x : EuclideanSpace ℝ (Fin n)) hi
    exact ⟨i, ε, hε, hball⟩
  choose idx eps heps hball using hpt
  have hcover : K ⊆ ⋃ x : ↥K, Metric.ball (x : EuclideanSpace ℝ (Fin n)) (eps x / 2) := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    exact Metric.mem_ball_self (by linarith [heps ⟨y, hy⟩])
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x : ↥K => Metric.ball (x : EuclideanSpace ℝ (Fin n)) (eps x / 2))
    (fun x => Metric.isOpen_ball) hcover
  -- ### Step 2：放大球与单位分解 `ψ`
  let U₀ : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ x : ↥t, Metric.ball (x : EuclideanSpace ℝ (Fin n)) (eps x / 2)
  let W : ↥t → Set (EuclideanSpace ℝ (Fin n)) :=
    fun x => Metric.ball (x : EuclideanSpace ℝ (Fin n)) (eps x)
  have hU₀open : IsOpen U₀ := isOpen_iUnion fun x => Metric.isOpen_ball
  have hKU₀ : K ⊆ U₀ := by
    intro y hy
    obtain ⟨x, hxt, hxy⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact Set.mem_iUnion.mpr ⟨⟨x, hxt⟩, hxy⟩
  have hWsub : ∀ x : ↥t, W x ⊆ V (idx (x : ↥K)) := fun x => hball (x : ↥K)
  have hU₀sub : U₀ ⊆ ⋃ x : ↥t, W x := by
    intro y hy
    obtain ⟨x, hxy⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨x, Metric.ball_subset_ball
      (by linarith [heps (x : ↥K)]) hxy⟩
  have hcov' : closure U₀ ⊆ ⋃ x : ↥t, W x := by
    have h1 : closure U₀ = ⋃ x : ↥t, closure (Metric.ball (x : EuclideanSpace ℝ (Fin n))
        (eps x / 2)) := by
      simp only [U₀, closure_iUnion_of_finite]
    rw [h1]
    intro y hy
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hy
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    refine (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by linarith [heps (x : ↥K)])) hx
  have hcpt : ∀ x : ↥t, IsCompact (closure (W x)) := fun x => isCompact_closure_ball' _ _
  obtain ⟨ψ, hψd, hψc, hψs, hψ0, hψ1, hψsum⟩ :=
    exists_smoothPartitionOfUnity hU₀open W (fun x => Metric.isOpen_ball) hcov' hcpt
  -- ### Step 3：截断 `θ`
  obtain ⟨V₀, hV₀o, hKV₀, hV₀U, θ, hθd, hθc, hθs, hθ0, hθ1, hθeq⟩ :=
    exists_smoothPartitionOfUnity_compact hU₀open hK hKU₀
  -- ### Step 4：分组求和
  let ζ : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i y => θ y * ∑ x : ↥t, if idx (x : ↥K) = i then ψ x y else 0
  have hψgroup : ∀ (i : Fin (N + 1)) (x : ↥t),
      tsupport (fun y => if idx (x : ↥K) = i then ψ x y else 0) ⊆ W x := by
    intro i x
    by_cases h : idx (x : ↥K) = i
    · have heq : (fun y => if idx (x : ↥K) = i then ψ x y else 0) = (fun y => ψ x y) := by
        funext y; rw [ite_eq_left h]
      rw [heq]
      exact hψs x
    · have heq : (fun y => if idx (x : ↥K) = i then ψ x y else 0) = (fun _ => (0 : ℝ)) := by
        funext y; rw [ite_eq_right h]
      have hz : (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) = 0 := by funext y; rfl
      rw [heq, hz, tsupport_zero]
      exact Set.empty_subset _
  refine ⟨ζ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 光滑性
    intro i
    have hsum : ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun y => ∑ x : ↥t, if idx (x : ↥K) = i then ψ x y else 0) := by
      refine ContDiff.sum (s := Finset.univ) (fun x _ => ?_)
      by_cases h : idx (x : ↥K) = i
      · have heq : (fun y => if idx (x : ↥K) = i then ψ x y else 0) = (fun y => ψ x y) := by
          funext y; rw [ite_eq_left h]
        rw [heq]
        exact hψd x
      · have heq : (fun y => if idx (x : ↥K) = i then ψ x y else 0) = (fun _ => (0 : ℝ)) := by
          funext y; rw [ite_eq_right h]
        rw [heq]
        exact contDiff_const
    have := hθd.mul hsum
    simpa only [ζ] using this
  · -- 紧支撑
    intro i
    have hsum : HasCompactSupport
        (fun y => ∑ x : ↥t, if idx (x : ↥K) = i then ψ x y else 0) := by
      refine hasCompactSupport_finset_sum Finset.univ (fun x _ => ?_)
      by_cases h : idx (x : ↥K) = i
      · have heq : (fun y => if idx (x : ↥K) = i then ψ x y else 0) = (fun y => ψ x y) := by
          funext y; rw [ite_eq_left h]
        rw [heq]
        exact hψc x
      · have heq : (fun y => if idx (x : ↥K) = i then ψ x y else 0) = (fun _ => (0 : ℝ)) := by
          funext y; rw [ite_eq_right h]
        rw [heq]
        exact hasCompactSupport_zero_fun
    have := hasCompactSupport_mul_left' (f := θ) hsum
    simpa only [ζ] using this
  · -- 支撑含于 `V i`
    intro i
    have hsupp : tsupport (ζ i) ⊆ ⋃ x : ↥t, ⋃ (_ : idx (x : ↥K) = i), W x := by
      refine (tsupport_mul_subset_right (f := θ)
        (g := fun y => ∑ x : ↥t, if idx (x : ↥K) = i then ψ x y else 0)).trans ?_
      refine (tsupport_finset_sum_subset Finset.univ
        (fun x : ↥t => fun y => if idx (x : ↥K) = i then ψ x y else 0)).trans ?_
      intro y hy
      obtain ⟨x, -, hx⟩ := Set.mem_iUnion₂.mp hy
      by_cases h : idx (x : ↥K) = i
      · refine Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨h, ?_⟩⟩
        exact hψgroup i x hx
      · have heq : (fun y => if idx (x : ↥K) = i then ψ x y else 0) = (fun _ => (0 : ℝ)) := by
          funext y; rw [ite_eq_right h]
        have hz : (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) = 0 := by funext y; rfl
        rw [heq, hz, tsupport_zero] at hx
        exact absurd hx (by simp)
    refine hsupp.trans ?_
    intro y hy
    obtain ⟨x, hy'⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hxi, hxW⟩ := Set.mem_iUnion.mp hy'
    rw [← hxi]
    exact hWsub x hxW
  · -- 非负
    intro i y
    refine mul_nonneg (hθ0 y) (Finset.sum_nonneg (fun x _ => ?_))
    by_cases h : idx (x : ↥K) = i
    · simpa only [ite_eq_left h] using hψ0 x y
    · simp [ite_eq_right h]
  · -- `≤ 1`
    intro i y
    show θ y * (∑ x : ↥t, if idx (x : ↥K) = i then ψ x y else 0) ≤ 1
    have hθle : θ y ≤ 1 := hθ1 y
    have hθnonneg : 0 ≤ θ y := hθ0 y
    have hSle : (∑ x : ↥t, if idx (x : ↥K) = i then ψ x y else 0)
        ≤ ∑ x : ↥t, ψ x y := by
      refine Finset.sum_le_sum (fun x _ => ?_)
      by_cases h : idx (x : ↥K) = i
      · simp [ite_eq_left h]
      · simpa only [ite_eq_right h] using hψ0 x y
    have hSnonneg : 0 ≤ ∑ x : ↥t, if idx (x : ↥K) = i then ψ x y else 0 :=
      Finset.sum_nonneg (fun x _ => by
        by_cases h : idx (x : ↥K) = i
        · simpa only [ite_eq_left h] using hψ0 x y
        · simp [ite_eq_right h])
    rcases eq_or_lt_of_le hθnonneg with h0 | hpos
    · rw [← h0]
      simp
    · have hy : y ∈ U₀ := by
        by_contra hy
        have hzero : θ y = 0 := Function.notMem_support.mp (fun h => hy (hθs (subset_closure h)))
        exact hpos.ne' hzero
      have h1 : ∑ x : ↥t, ψ x y = 1 := by
        have h := hψsum y hy
        rwa [tsum_fintype] at h
      calc θ y * (∑ x : ↥t, if idx (x : ↥K) = i then ψ x y else 0)
          ≤ 1 * (∑ x : ↥t, if idx (x : ↥K) = i then ψ x y else 0) :=
            mul_le_mul_of_nonneg_right hθle hSnonneg
        _ = ∑ x : ↥t, if idx (x : ↥K) = i then ψ x y else 0 := one_mul _
        _ ≤ ∑ x : ↥t, ψ x y := hSle
        _ = 1 := h1
  · -- 在 `K` 上求和为 1
    intro y hy
    have hyU₀ : y ∈ U₀ := hKU₀ hy
    have hθy : θ y = 1 := hθeq y (hKV₀ hy)
    have h1 : ∑ x : ↥t, ψ x y = 1 := by
      have h := hψsum y hyU₀
      rwa [tsum_fintype] at h
    have hre : ∑ i : Fin (N + 1), (∑ x : ↥t,
        if idx (x : ↥K) = i then ψ x y else 0) = ∑ x : ↥t, ψ x y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_ite_eq]
      simp
    calc ∑ i : Fin (N + 1), ζ i y
        = ∑ i : Fin (N + 1), θ y * (∑ x : ↥t,
            if idx (x : ↥K) = i then ψ x y else 0) := by simp only [ζ]
      _ = θ y * ∑ i : Fin (N + 1), (∑ x : ↥t,
            if idx (x : ↥K) = i then ψ x y else 0) := by
          rw [Finset.mul_sum]
      _ = θ y * ∑ x : ↥t, ψ x y := by rw [hre]
      _ = 1 := by rw [hθy, h1, mul_one]

end LeanProject.PDE
