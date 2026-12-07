import MathNote.PDE.Ch05.S09r_End

/-!
# 第 5 章 §9 定理 4：(ii) 的最后两步

对应 LaTeX：`contents/Chapter-05/section-09.tex`
（`theorem:ch05-更好空间映射`，`Step 2` L358–370、`Step 3` L372–376）。

本文件的内容如下：

1. **`ε → 0` 的极限拼装**（第 42 条）：把逐 `ε` 的能量恒等式
   （`S09q.mollify_energyIdentity`）取极限，得到极限曲线 `ū` 的能量恒等式
   `HasWeakDerivTime T Φ₀ G₀`。按第 42 条，先在支集离 `{0,T}` 有正距离的检验函数上
   取极限（`energyIdentity_of_support_away`），再对一般检验函数用截断 `ψ_δ → 1`
   （`hasWeakDerivTime_of_local`）。截断函数用 `S09r` 的平台截断 `cutoff`。
2. **第 6 步的前置工具**：exists_continuous_of_hasWeakDerivTime_L1。
   S09m.exists_AC_of_hasWeakDerivTime 要求能量 Φ, G ∈ L²(0,T)，而一阶能量
   Φ = ∑ᵢ‖DᵢD^αū‖² 一般只属 L¹(0,T)（D^αū ∈ L²(0,T;H²) 只给
   t ↦ ‖DᵢD^αū(t)‖ ∈ L²，其平方只属 L¹）。本文件证明：只要 Φ、G 可积，
   时间弱导数关系就足以给出连续代表元与牛顿–莱布尼茨公式。

## 交接

**第 6 步的拼装（逐层 t₀ 引理 + (H1)、消去 hB 的 theorem4_ii）由 `S09t_IIfin.lean` 完成。**
在 exists_continuous_of_hasWeakDerivTime_L1 之下，剩余的是纯拼装：
对每层 α（|α| ≤ m）取一阶能量 ∑ᵢ‖DᵢD^αū‖² 与零阶能量 ‖D^αū‖²
（零阶用 S09k.exists_energyIdentity_L2），以
F = ∑ᵢ‖DᵢD^αū‖² + ‖D^αū‖² + ∑ᵢ‖Dᵢ²D^αū‖² + ‖D^αū'‖² 为控制函数
（Cauchy–Schwarz 给出 |G₀| ≤ nF、|H| ≤ F、两层能量 ≤ F），
代入 S09m.h1_estimate_of_energyIdentities 得 B α，再代入
S09o.theorem4_ii_reduction 即得 (ii)。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| `ε` 延拓族与 `L²` 归属 | `umollE`、`umollDE`、`memLp_umollE`、`memLp_umollDE` |
| `ε → 0` 的 `L²` 收敛（延拓族） | `tendsto_eLpNorm_umollE`、`tendsto_eLpNorm_umollDE` |
| 一阶能量与其导数的极限对象 | `PhiE`、`Phi0`、`GE`、`G0` |
| `∫ φ'Φ_ε → ∫ φ'Φ₀` | `tendsto_integral_PhiE` |
| `∫ φ G_ε → ∫ φ G₀`（内部区间） | `tendsto_integral_GE` |
| 逐 `ε` 能量恒等式（检验函数形式） | `energyIdentity_moll` |
| 支集离端点有距离的极限 | `energyIdentity_of_support_away` |
| 截断到一般检验函数 | `hasWeakDerivTime_of_local` |
| **第 5 步** | `energyIdentity_H1` |
| 第 6 步的前置工具 | `exists_continuous_of_hasWeakDerivTime_L1` |
-/

set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace ch05s09

open otherSpaces

local notation "Vol" => (volume : Measure (EuclideanSpace ℝ (Fin n)))
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "L2v" => Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-! ## 0. 一般工具 -/

section Utilities

/-- 有限和的 `Tendsto`（逐点相加）。 -/
theorem tendsto_finset_sum' {ι β : Type*} (s : Finset ι) {f : ι → β → ℝ} {a : ι → ℝ}
    {l : Filter β} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun b => ∑ i ∈ s, f i b) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      exact (h x (Finset.mem_insert_self x s)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- 区间 `(0,T)` 上的限制测度是有限测度。 -/
instance instIsFiniteMeasureRestrictIoo (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ]; simp [Real.volume_Ioo]⟩

/-- **`∫ w·(∑ᵢ‖Xᵢ‖²) = ∑ᵢ ∫ ⟪w•Xᵢ, Xᵢ⟫`**（`w` 有界）。 -/
theorem integral_mul_sum_norm_sq_eq_sum_inner {μ : Measure ℝ} {ι : Type*} (s : Finset ι)
    {X : ι → ℝ → L2v} {w : ℝ → ℝ} {C : ℝ} (hw : ∀ t, ‖w t‖ ≤ C)
    (hwmeas : AEStronglyMeasurable w μ) (hX : ∀ i, MemLp (X i) 2 μ) :
    ∫ t, w t * (∑ i ∈ s, ‖X i t‖ ^ 2) ∂μ
      = ∑ i ∈ s, ∫ t, ⟪w t • X i t, X i t⟫ ∂μ := by
  classical
  rw [show (fun t => w t * (∑ i ∈ s, ‖X i t‖ ^ 2)) = fun t => ∑ i ∈ s, w t * ‖X i t‖ ^ 2 by
    funext t
    rw [Finset.mul_sum]]
  rw [integral_finsetSum s (fun i _ => ?_)]
  · exact Finset.sum_congr rfl fun i _ =>
      integral_congr_ae (Eventually.of_forall fun t => by
        simp only [real_inner_smul_left, real_inner_self_eq_norm_sq])
  · exact (integrable_inner_of_memLp (memLp_smul_of_bound hw hwmeas (hX i)) (hX i)).congr
      (Eventually.of_forall fun t => by
        simp only [real_inner_smul_left, real_inner_self_eq_norm_sq])

/-- **`∫ w·(-2∑ᵢ⟪Xᵢ,Y⟫) = -2∑ᵢ ∫ ⟪w•Xᵢ,Y⟫`**（`w` 有界）。 -/
theorem integral_mul_neg_two_sum_inner {μ : Measure ℝ} {ι : Type*} (s : Finset ι)
    {X : ι → ℝ → L2v} {Y : ℝ → L2v} {w : ℝ → ℝ} {C : ℝ} (hw : ∀ t, ‖w t‖ ≤ C)
    (hwmeas : AEStronglyMeasurable w μ) (hX : ∀ i, MemLp (X i) 2 μ) (hY : MemLp Y 2 μ) :
    ∫ t, w t * (-2 * ∑ i ∈ s, ⟪X i t, Y t⟫) ∂μ
      = -2 * ∑ i ∈ s, ∫ t, ⟪w t • X i t, Y t⟫ ∂μ := by
  classical
  have h1 : (fun t => w t * (-2 * ∑ i ∈ s, ⟪X i t, Y t⟫))
      = fun t => (-2) * (w t * ∑ i ∈ s, ⟪X i t, Y t⟫) := by
    funext t
    ring
  rw [h1, integral_const_mul]
  congr 1
  rw [show (fun t => w t * ∑ i ∈ s, ⟪X i t, Y t⟫)
      = fun t => ∑ i ∈ s, w t * ⟪X i t, Y t⟫ by
    funext t
    rw [Finset.mul_sum]]
  rw [integral_finsetSum s (fun i _ => ?_)]
  · exact Finset.sum_congr rfl fun i _ =>
      integral_congr_ae (Eventually.of_forall fun t => by
        simp only [real_inner_smul_left])
  · exact (integrable_inner_of_memLp (memLp_smul_of_bound hw hwmeas (hX i)) hY).congr
      (Eventually.of_forall fun t => by simp only [real_inner_smul_left])

end Utilities

/-! ## 1. `ε` 延拓族与 `L²` 归属 -/

section Extend

variable {T : ℝ}

/-- `ε` 延拓的磨光曲线：`ε > 0` 时为 `ū_ε`，否则为 `0`。 -/
noncomputable def umollE (T : ℝ) (u : ℝ → En → ℝ) (ε : ℝ) : ℝ → L2v :=
  if 0 < ε then umoll T ε u else 0

/-- `ε` 延拓的「导数核」磨光曲线。 -/
noncomputable def umollDE (T : ℝ) (u : ℝ → En → ℝ) (ε : ℝ) : ℝ → L2v :=
  if 0 < ε then umollD T ε u else 0

theorem umollE_eq_of_pos {ε : ℝ} (h : 0 < ε) (u : ℝ → En → ℝ) : umollE T u ε = umoll T ε u := by
  rw [umollE]; simp [h]

theorem umollDE_eq_of_pos {ε : ℝ} (h : 0 < ε) (u : ℝ → En → ℝ) : umollDE T u ε = umollD T ε u := by
  rw [umollDE]; simp [h]

theorem umollE_eq_of_nonpos {ε : ℝ} (h : ¬ 0 < ε) (u : ℝ → En → ℝ) : umollE T u ε = 0 := by
  rw [umollE]; simp [h]

theorem umollDE_eq_of_nonpos {ε : ℝ} (h : ¬ 0 < ε) (u : ℝ → En → ℝ) : umollDE T u ε = 0 := by
  rw [umollDE]; simp [h]

theorem memLp_umollE {ε : ℝ} {u : ℝ → En → ℝ}
    (hu : MemLpTime 2 T (fun s => h1ZeroLpVol (u s)))
    {μ : Measure ℝ} [IsFiniteMeasure μ] : MemLp (umollE T u ε) 2 μ := by
  rcases lt_or_ge 0 ε with h | h
  · rw [umollE_eq_of_pos h]
    exact memLp_umoll h hu
  · rw [umollE_eq_of_nonpos (not_lt.mpr h)]
    exact MemLp.zero

theorem memLp_umollDE {ε : ℝ} {u : ℝ → En → ℝ}
    (hu : MemLpTime 2 T (fun s => h1ZeroLpVol (u s)))
    {μ : Measure ℝ} [IsFiniteMeasure μ] : MemLp (umollDE T u ε) 2 μ := by
  rcases lt_or_ge 0 ε with h | h
  · rw [umollDE_eq_of_pos h]
    exact memLp_umollD h hu
  · rw [umollDE_eq_of_nonpos (not_lt.mpr h)]
    exact MemLp.zero

/-- `ū_ε → ū` 于 `L²(μ)`（延拓族，任何 `μ ≤ volume|_{(0,T)}`）。 -/
theorem tendsto_eLpNorm_umollE {u : ℝ → En → ℝ}
    (hu : MemLpTime 2 T (fun s => h1ZeroLpVol (u s)))
    {μ : Measure ℝ} (hμ : μ ≤ volume.restrict (Set.Ioo 0 T)) :
    Tendsto (fun ε : ℝ => eLpNorm (fun t => umollE T u ε t - timeCurve T u t) 2 μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbase := umoll_tendsto_eLpNorm (T := T) (u := u) hu
  rw [ENNReal.tendsto_nhds_zero] at hbase ⊢
  intro a ha
  filter_upwards [hbase a ha, self_mem_nhdsWithin] with ε hε hpos
  rw [umollE_eq_of_pos (Set.mem_Ioi.mp hpos)]
  exact (eLpNorm_mono_measure _ hμ).trans hε

/-- `ū_ε' → ū'` 于 `L²(μ)`（延拓族，`μ ≤ volume|_{(δ,T-δ)}`，第 41/42 条的内部限制）。 -/
theorem tendsto_eLpNorm_umollDE {δ : ℝ} (hδ : 0 < δ) {u v : ℝ → En → ℝ}
    (hderiv : HasWeakDerivTime T (fun s => h1ZeroLpVol (u s)) (fun s => h1ZeroLpVol (v s)))
    (hv : MemLpTime 2 T (fun s => h1ZeroLpVol (v s)))
    {μ : Measure ℝ} (hμ : μ ≤ volume.restrict (Set.Ioo δ (T - δ))) :
    Tendsto (fun ε : ℝ => eLpNorm (fun t => umollDE T u ε t - timeCurve T v t) 2 μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbase := umollD_tendsto_eLpNorm (T := T) (δ := δ) hδ hderiv hv
  rw [ENNReal.tendsto_nhds_zero] at hbase ⊢
  intro a ha
  filter_upwards [hbase a ha, self_mem_nhdsWithin] with ε hε hpos
  rw [umollDE_eq_of_pos (Set.mem_Ioi.mp hpos)]
  exact (eLpNorm_mono_measure _ hμ).trans hε

end Extend

/-! ## 2. 一阶能量与其导数的极限对象 -/

section PhiG

variable {T : ℝ}

/-- 极限一阶能量 `Φ₀(t) = ∑ᵢ‖DᵢD^αū(t)‖²`。 -/
noncomputable def Phi0 (T : ℝ) (W : MultiIndex n → ℝ → En → ℝ) (α : MultiIndex n) (t : ℝ) : ℝ :=
  ∑ i : Fin n, ‖timeCurve T (fun s => W (i :: α) s) t‖ ^ 2

/-- 磨光一阶能量 `Φ_ε(t) = ∑ᵢ‖DᵢD^αū_ε(t)‖²`（`ε ≤ 0` 时取 `0` 分量）。 -/
noncomputable def PhiE (T : ℝ) (W : MultiIndex n → ℝ → En → ℝ) (α : MultiIndex n) (ε : ℝ)
    (t : ℝ) : ℝ :=
  ∑ i : Fin n, ‖umollE T (fun s => W (i :: α) s) ε t‖ ^ 2

/-- 极限导数配对 `G₀(t) = -2∑ᵢ⟪Dᵢ²D^αū(t), X(t)⟫`。 -/
noncomputable def G0 (T : ℝ) (W : MultiIndex n → ℝ → En → ℝ) (X : ℝ → En → ℝ)
    (α : MultiIndex n) (t : ℝ) : ℝ :=
  -2 * ∑ i : Fin n, ⟪timeCurve T (fun s => W (i :: i :: α) s) t, timeCurve T X t⟫

/-- 磨光导数配对 `G_ε(t) = -2∑ᵢ⟪Dᵢ²D^αū_ε(t), X_ε(t)⟫`。 -/
noncomputable def GE (T : ℝ) (W : MultiIndex n → ℝ → En → ℝ) (X : ℝ → En → ℝ)
    (α : MultiIndex n) (ε : ℝ) (t : ℝ) : ℝ :=
  -2 * ∑ i : Fin n, ⟪umollE T (fun s => W (i :: i :: α) s) ε t, umollE T X ε t⟫

theorem PhiE_eq_mollEnergy {ε : ℝ} (hε : 0 < ε) {α : MultiIndex n}
    {W : MultiIndex n → ℝ → En → ℝ} :
    PhiE T W α ε = mollEnergy T ε W α := by
  funext t
  rw [PhiE, mollEnergy]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [umollE_eq_of_pos hε]

/-- **内部时刻**：`G_ε` 与 `mollEnergyDeriv` 一致（第 41 条：只在 `(ε, T-ε)` 上）。 -/
theorem GE_eq_mollEnergyDeriv {ε t : ℝ} (hε : 0 < ε) {α : MultiIndex n}
    {W : MultiIndex n → ℝ → En → ℝ} {V : MultiIndex n → ℝ → En → ℝ}
    (hderiv : HasWeakDerivTime T (fun s => h1ZeroLpVol (W α s))
      (fun s => h1ZeroLpVol (V α s)))
    (ht : t ∈ Set.Ioo ε (T - ε)) :
    GE T W (fun s => V α s) α ε t = mollEnergyDeriv T ε W α t := by
  rw [GE, mollEnergyDeriv]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [umollD_eq_umoll_of_mem hε ht hderiv]
  simp only [umollE_eq_of_pos hε]

end PhiG

/-! ## 3. `ε → 0`：两个积分的极限 -/

section LimitIntegrals

variable {T : ℝ}

/-- **`∫ w·Φ_ε → ∫ w·Φ₀`**（`w` 有界；`Φ_ε` 在**整个** `(0,T)` 上收敛，端点无困难）。 -/
theorem tendsto_integral_PhiE {α : MultiIndex n} {W : MultiIndex n → ℝ → En → ℝ}
    (hWtime : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s)))
    {w : ℝ → ℝ} {C : ℝ} (hw : ∀ t, ‖w t‖ ≤ C)
    (hwmeas : AEStronglyMeasurable w (volume.restrict (Set.Ioo 0 T))) :
    Tendsto (fun ε : ℝ => ∫ t in Set.Ioo 0 T, w t * PhiE T W α ε t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Set.Ioo 0 T, w t * Phi0 T W α t)) := by
  classical
  have hmem : ∀ (i : Fin n) (ε : ℝ),
      MemLp (fun t => umollE T (fun s => W (i :: α) s) ε t) 2
        (volume.restrict (Set.Ioo 0 T)) :=
    fun i ε => memLp_umollE (hWtime (i :: α))
  have hmem0 : ∀ i : Fin n,
      MemLp (fun t => timeCurve T (fun s => W (i :: α) s) t) 2
        (volume.restrict (Set.Ioo 0 T)) :=
    fun i => (timeCurve_memLp (hWtime (i :: α))).mono_measure Measure.restrict_le_self
  have hconv : ∀ i : Fin n,
      Tendsto (fun ε : ℝ => eLpNorm (fun t =>
        umollE T (fun s => W (i :: α) s) ε t - timeCurve T (fun s => W (i :: α) s) t) 2
        (volume.restrict (Set.Ioo 0 T))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    fun i => tendsto_eLpNorm_umollE (hWtime (i :: α)) le_rfl
  have hinner : ∀ i : Fin n,
      Tendsto (fun ε : ℝ => ∫ t, ⟪w t • umollE T (fun s => W (i :: α) s) ε t,
          umollE T (fun s => W (i :: α) s) ε t⟫ ∂(volume.restrict (Set.Ioo 0 T)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ t, ⟪w t • timeCurve T (fun s => W (i :: α) s) t,
          timeCurve T (fun s => W (i :: α) s) t⟫ ∂(volume.restrict (Set.Ioo 0 T)))) := by
    intro i
    exact tendsto_integral_inner_of_eLpNorm
      (X := fun ε t => w t • umollE T (fun s => W (i :: α) s) ε t)
      (Y := fun ε t => umollE T (fun s => W (i :: α) s) ε t)
      (X₀ := fun t => w t • timeCurve T (fun s => W (i :: α) s) t)
      (Y₀ := fun t => timeCurve T (fun s => W (i :: α) s) t)
      (fun ε => memLp_smul_of_bound hw hwmeas (hmem i ε)) (fun ε => hmem i ε)
      (memLp_smul_of_bound hw hwmeas (hmem0 i)) (hmem0 i)
      (tendsto_eLpNorm_smul_of_bound hw hwmeas (fun ε => hmem i ε) (hmem0 i) (hconv i))
      (hconv i)
  have hsum := tendsto_finset_sum' (Finset.univ : Finset (Fin n)) (fun i _ => hinner i)
  have hEq : ∀ ε : ℝ,
      (∫ t in Set.Ioo 0 T, w t * PhiE T W α ε t)
        = ∑ i : Fin n, ∫ t, ⟪w t • umollE T (fun s => W (i :: α) s) ε t,
            umollE T (fun s => W (i :: α) s) ε t⟫ ∂(volume.restrict (Set.Ioo 0 T)) := by
    intro ε
    exact integral_mul_sum_norm_sq_eq_sum_inner (Finset.univ : Finset (Fin n))
      (X := fun i t => umollE T (fun s => W (i :: α) s) ε t) hw hwmeas (fun i => hmem i ε)
  have hEq0 : (∫ t in Set.Ioo 0 T, w t * Phi0 T W α t)
      = ∑ i : Fin n, ∫ t, ⟪w t • timeCurve T (fun s => W (i :: α) s) t,
          timeCurve T (fun s => W (i :: α) s) t⟫ ∂(volume.restrict (Set.Ioo 0 T)) :=
    integral_mul_sum_norm_sq_eq_sum_inner (Finset.univ : Finset (Fin n))
      (X := fun i t => timeCurve T (fun s => W (i :: α) s) t) hw hwmeas hmem0
  rw [hEq0]
  exact hsum.congr' (Eventually.of_forall fun ε => (hEq ε).symm)

/-- **`∫ φ·G_ε → ∫ φ·G₀`**（只在内部区间 `(δ, T-δ)` 上；第 41/42 条）。 -/
theorem tendsto_integral_GE {δ : ℝ} (hδ : 0 < δ) {α : MultiIndex n}
    {W : MultiIndex n → ℝ → En → ℝ} {V : MultiIndex n → ℝ → En → ℝ}
    (hWtime : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s)))
    (hVtime : MemLpTime 2 T (fun s => h1ZeroLpVol (V α s)))
    (hderiv : HasWeakDerivTime T (fun s => h1ZeroLpVol (W α s))
      (fun s => h1ZeroLpVol (V α s)))
    {φ : ℝ → ℝ} {C : ℝ} (hφ : ∀ t, ‖φ t‖ ≤ C)
    (hφmeas : AEStronglyMeasurable φ (volume.restrict (Set.Ioo δ (T - δ)))) :
    Tendsto (fun ε : ℝ => ∫ t in Set.Ioo δ (T - δ), φ t * GE T W (fun s => V α s) α ε t)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in Set.Ioo δ (T - δ), φ t * G0 T W (fun s => V α s) α t)) := by
  classical
  have hμ : volume.restrict (Set.Ioo δ (T - δ)) ≤ volume.restrict (Set.Ioo 0 T) :=
    MeasureTheory.Measure.restrict_mono
      (Set.Ioo_subset_Ioo hδ.le (by linarith : T - δ ≤ T)) le_rfl
  have hmem : ∀ (i : Fin n) (ε : ℝ),
      MemLp (fun t => umollE T (fun s => W (i :: i :: α) s) ε t) 2
        (volume.restrict (Set.Ioo δ (T - δ))) :=
    fun i ε => memLp_umollE (hWtime (i :: i :: α))
  have hmem0 : ∀ i : Fin n,
      MemLp (fun t => timeCurve T (fun s => W (i :: i :: α) s) t) 2
        (volume.restrict (Set.Ioo δ (T - δ))) :=
    fun i => (timeCurve_memLp (hWtime (i :: i :: α))).mono_measure Measure.restrict_le_self
  have hconv : ∀ i : Fin n,
      Tendsto (fun ε : ℝ => eLpNorm (fun t =>
        umollE T (fun s => W (i :: i :: α) s) ε t
          - timeCurve T (fun s => W (i :: i :: α) s) t) 2
        (volume.restrict (Set.Ioo δ (T - δ)))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    fun i => tendsto_eLpNorm_umollE (hWtime (i :: i :: α)) hμ
  have hmemY : ∀ ε : ℝ, MemLp (fun t => umollE T (fun s => V α s) ε t) 2
      (volume.restrict (Set.Ioo δ (T - δ))) :=
    fun ε => memLp_umollE hVtime
  have hmemY0 : MemLp (fun t => timeCurve T (fun s => V α s) t) 2
      (volume.restrict (Set.Ioo δ (T - δ))) :=
    (timeCurve_memLp hVtime).mono_measure Measure.restrict_le_self
  have hconvY : Tendsto (fun ε : ℝ => eLpNorm (fun t =>
      umollE T (fun s => V α s) ε t - timeCurve T (fun s => V α s) t) 2
      (volume.restrict (Set.Ioo δ (T - δ)))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_eLpNorm_umollE hVtime hμ
  have hinner : ∀ i : Fin n,
      Tendsto (fun ε : ℝ => ∫ t, ⟪φ t • umollE T (fun s => W (i :: i :: α) s) ε t,
          umollE T (fun s => V α s) ε t⟫ ∂(volume.restrict (Set.Ioo δ (T - δ))))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ t, ⟪φ t • timeCurve T (fun s => W (i :: i :: α) s) t,
          timeCurve T (fun s => V α s) t⟫ ∂(volume.restrict (Set.Ioo δ (T - δ))))) := by
    intro i
    exact tendsto_integral_inner_of_eLpNorm
      (X := fun ε t => φ t • umollE T (fun s => W (i :: i :: α) s) ε t)
      (Y := fun ε t => umollE T (fun s => V α s) ε t)
      (X₀ := fun t => φ t • timeCurve T (fun s => W (i :: i :: α) s) t)
      (Y₀ := fun t => timeCurve T (fun s => V α s) t)
      (fun ε => memLp_smul_of_bound hφ hφmeas (hmem i ε)) hmemY
      (memLp_smul_of_bound hφ hφmeas (hmem0 i)) hmemY0
      (tendsto_eLpNorm_smul_of_bound hφ hφmeas (fun ε => hmem i ε) (hmem0 i) (hconv i))
      hconvY
  have hsum := tendsto_finset_sum' (Finset.univ : Finset (Fin n)) (fun i _ => hinner i)
  have hEq : ∀ ε : ℝ,
      (∫ t in Set.Ioo δ (T - δ), φ t * GE T W (fun s => V α s) α ε t)
        = -2 * ∑ i : Fin n, ∫ t, ⟪φ t • umollE T (fun s => W (i :: i :: α) s) ε t,
            umollE T (fun s => V α s) ε t⟫ ∂(volume.restrict (Set.Ioo δ (T - δ))) := by
    intro ε
    exact integral_mul_neg_two_sum_inner (Finset.univ : Finset (Fin n))
      (X := fun i t => umollE T (fun s => W (i :: i :: α) s) ε t)
      (Y := fun t => umollE T (fun s => V α s) ε t)
      hφ hφmeas (fun i => hmem i ε) (hmemY ε)
  have hEq0 : (∫ t in Set.Ioo δ (T - δ), φ t * G0 T W (fun s => V α s) α t)
      = -2 * ∑ i : Fin n, ∫ t, ⟪φ t • timeCurve T (fun s => W (i :: i :: α) s) t,
          timeCurve T (fun s => V α s) t⟫ ∂(volume.restrict (Set.Ioo δ (T - δ))) :=
    integral_mul_neg_two_sum_inner (Finset.univ : Finset (Fin n))
      (X := fun i t => timeCurve T (fun s => W (i :: i :: α) s) t)
      (Y := fun t => timeCurve T (fun s => V α s) t)
      hφ hφmeas hmem0 hmemY0
  rw [hEq0]
  exact (hsum.const_mul (-2)).congr' (Eventually.of_forall fun ε => (hEq ε).symm)

end LimitIntegrals

/-! ## 4. 逐 `ε` 的能量恒等式、内部极限 -/

section Interior

variable {T : ℝ}

/-- 支在 `s` 内的函数的积分：`s ⊆ t`、`f` 在 `s` 外为 `0`。 -/
theorem setIntegral_congr_of_support_subset {s t : Set ℝ} (hst : s ⊆ t) (hs : MeasurableSet s)
    (ht : MeasurableSet t) {f : ℝ → ℝ} (hf : ∀ x, x ∉ s → f x = 0) :
    ∫ x in t, f x = ∫ x in s, f x := by
  rw [← integral_indicator ht, ← integral_indicator hs]
  congr 1
  funext x
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hst hx)]
  · rw [Set.indicator_of_notMem hx]
    by_cases hx2 : x ∈ t
    · rw [Set.indicator_of_mem hx2, hf x hx]
    · rw [Set.indicator_of_notMem hx2]

/-- 支在 `s` 内（几乎处处）的函数的积分。 -/
theorem setIntegral_congr_of_ae_eq_zero {s t : Set ℝ} (hst : s ⊆ t) (hs : MeasurableSet s)
    (ht : MeasurableSet t) {f : ℝ → ℝ}
    (hf : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ s → f x = 0) :
    ∫ x in t, f x = ∫ x in s, f x := by
  rw [← integral_indicator ht, ← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem (hst hxs)]
  · rw [Set.indicator_of_notMem hxs]
    by_cases hxt : x ∈ t
    · rw [Set.indicator_of_mem hxt, hx hxs]
    · rw [Set.indicator_of_notMem hxt]

/-- **逐 `ε` 的能量恒等式**（检验函数形式；`φ` 的支集离端点有正距离 `δ`）。 -/
theorem energyIdentity_moll {δ ε : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {α : MultiIndex n}
    {W : MultiIndex n → ℝ → En → ℝ}
    (hWmem : ∀ γ s, MemLp (W γ s) 2 Vol)
    (hWtime : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s)))
    (hdW : ∀ s γ, γ.length ≤ 2 → HasWeakDerivMulti (W α s) γ (W (γ ++ α) s))
    {φ : ℝ → ℝ} (hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ)
    (hφsupp : Function.support φ ⊆ Set.Ioo δ (T - δ)) :
    (∫ t in Set.Ioo 0 T, deriv φ t * mollEnergy T ε W α t)
      = -∫ t in Set.Ioo 0 T, φ t * mollEnergyDeriv T ε W α t := by
  have hper : HasWeakDerivTime T (mollEnergy T ε W α) (mollEnergyDeriv T ε W α) :=
    hasWeakDerivTime_of_hasDerivAt (mollEnergy_hasDerivAt (T := T) (W := W) hε hWmem hWtime hdW)
      (continuous_mollEnergyDeriv (T := T) (W := W) hε hWtime)
  exact hper.integral_eq_neg hφcd hφc
    (hφsupp.trans (Set.Ioo_subset_Ioo hδ.le (by linarith : T - δ ≤ T)))

/-- **支集离端点有正距离的检验函数上的极限**（第 42 条的前半）：把逐 `ε` 恒等式
`∫ φ'Φ_ε = -∫ φG_ε` 取 `ε → 0`，其中 `G_ε` 只在内部区间 `(δ,T-δ)` 上收敛。 -/
theorem energyIdentity_of_support_away {δ : ℝ} (hδ : 0 < δ) {α : MultiIndex n}
    {W : MultiIndex n → ℝ → En → ℝ} {V : MultiIndex n → ℝ → En → ℝ}
    (hWmem : ∀ γ s, MemLp (W γ s) 2 Vol)
    (hWtime : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s)))
    (hVtime : MemLpTime 2 T (fun s => h1ZeroLpVol (V α s)))
    (hdW : ∀ s γ, γ.length ≤ 2 → HasWeakDerivMulti (W α s) γ (W (γ ++ α) s))
    (hderiv : HasWeakDerivTime T (fun s => h1ZeroLpVol (W α s))
      (fun s => h1ZeroLpVol (V α s)))
    {φ : ℝ → ℝ} (hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ)
    (hφsupp : Function.support φ ⊆ Set.Ioo δ (T - δ)) :
    (∫ t in Set.Ioo 0 T, deriv φ t * Phi0 T W α t)
      = -∫ t in Set.Ioo 0 T, φ t * G0 T W (fun s => V α s) α t := by
  classical
  obtain ⟨C, hCb⟩ := hφc.exists_bound_of_continuous hφcd.continuous
  obtain ⟨Cd, hCdb⟩ := hφc.deriv.exists_bound_of_continuous
    (hφcd.continuous_deriv (by simp))
  have hzero : ∀ x : ℝ, x ∉ Set.Ioo δ (T - δ) → φ x * G0 T W (fun s => V α s) α x = 0 := by
    intro x hx
    have hx' : φ x = 0 := by
      by_contra h
      exact hx (hφsupp (Function.mem_support.mpr h))
    rw [hx', zero_mul]
  -- ── 逐 `ε` 的恒等式（`ε < δ`）──
  have hstep : (fun ε : ℝ => ∫ t in Set.Ioo 0 T, deriv φ t * PhiE T W α ε t)
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ => -∫ t in Set.Ioo δ (T - δ), φ t * GE T W (fun s => V α s) α ε t) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hεpos : 0 < ε := hε.1
    have hεlt : ε < δ := hε.2
    have hmoll := energyIdentity_moll (T := T) hεpos hδ hWmem hWtime hdW hφcd hφc hφsupp
    have hzero1 : ∀ x : ℝ, x ∉ Set.Ioo δ (T - δ) → φ x * mollEnergyDeriv T ε W α x = 0 := by
      intro x hx
      have hx' : φ x = 0 := by
        by_contra h
        exact hx (hφsupp (Function.mem_support.mpr h))
      rw [hx', zero_mul]
    have hconv1 : (∫ t in Set.Ioo 0 T, φ t * mollEnergyDeriv T ε W α t)
        = ∫ t in Set.Ioo δ (T - δ), φ t * mollEnergyDeriv T ε W α t :=
      setIntegral_congr_of_support_subset (Set.Ioo_subset_Ioo hδ.le (by linarith : T - δ ≤ T))
        measurableSet_Ioo measurableSet_Ioo hzero1
    have hconv2 : (∫ t in Set.Ioo δ (T - δ), φ t * GE T W (fun s => V α s) α ε t)
        = ∫ t in Set.Ioo δ (T - δ), φ t * mollEnergyDeriv T ε W α t := by
      refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      rw [GE_eq_mollEnergyDeriv hεpos hderiv
        (⟨by linarith [ht.1, hεlt], by linarith [ht.2, hεlt]⟩ : t ∈ Set.Ioo ε (T - ε))]
    rw [PhiE_eq_mollEnergy hεpos, hmoll, hconv1, ← hconv2]
  -- ── 两个积分的极限 ──
  have hL := tendsto_integral_PhiE (T := T) (α := α) (W := W) hWtime
    (w := deriv φ) hCdb (hφcd.continuous_deriv (by simp)).aestronglyMeasurable
  have hR := tendsto_integral_GE (T := T) (δ := δ) hδ (α := α) hWtime hVtime hderiv
    (φ := φ) hCb hφcd.continuous.aestronglyMeasurable
  have hmain : (∫ t in Set.Ioo 0 T, deriv φ t * Phi0 T W α t)
      = -(∫ t in Set.Ioo δ (T - δ), φ t * G0 T W (fun s => V α s) α t) :=
    tendsto_nhds_unique hL (hR.neg.congr' hstep.symm)
  have hconvG : (∫ t in Set.Ioo δ (T - δ), φ t * G0 T W (fun s => V α s) α t)
      = ∫ t in Set.Ioo 0 T, φ t * G0 T W (fun s => V α s) α t :=
    (setIntegral_congr_of_support_subset (Set.Ioo_subset_Ioo hδ.le (by linarith : T - δ ≤ T))
      measurableSet_Ioo measurableSet_Ioo hzero).symm
  rw [hconvG] at hmain
  exact hmain

end Interior

/-! ## 5. 截断到一般检验函数（第 42 条的后半） -/

section Truncation

variable {T : ℝ}

theorem continuous_cutoff (T δ : ℝ) : Continuous (cutoff T δ) :=
  (cutoff_contDiff T δ).continuous

/-- `cutoff T δ t → 1`（`δ → 0⁺`，`t ∈ (0,T)`）。 -/
theorem tendsto_cutoff {t : ℝ} (h1 : 0 < t) (h2 : t < T) :
    Tendsto (fun δ : ℝ => cutoff T δ t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 2 * δ ≤ t ∧ t ≤ T - 2 * δ := by
    have hI : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < min (t / 2) ((T - t) / 2) :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (isOpen_Iio.mem_nhds (lt_min (by linarith) (by linarith) :
          (0:ℝ) < min (t / 2) ((T - t) / 2)))
    filter_upwards [hI] with δ hδ
    have h1' : δ < t / 2 := lt_of_lt_of_le hδ (min_le_left _ _)
    have h2' : δ < (T - t) / 2 := lt_of_lt_of_le hδ (min_le_right _ _)
    constructor <;> linarith
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev, self_mem_nhdsWithin] with δ hδ hδ0
  exact (cutoff_eq_one (Set.mem_Ioi.mp hδ0) hδ.1 hδ.2).symm

/-- 平台截断在 `(2δ, T-2δ)` 上导数为 `0`。 -/
theorem deriv_cutoff_eq_zero_of_mem_middle {δ t : ℝ} (hδ : 0 < δ)
    (h1 : 2 * δ < t) (h2 : t < T - 2 * δ) : deriv (cutoff T δ) t = 0 := by
  have heq : cutoff T δ =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds
      (show t ∈ Set.Ioo (2 * δ) (T - 2 * δ) from ⟨h1, h2⟩)] with y hy
    exact cutoff_eq_one hδ hy.1.le hy.2.le
  rw [heq.deriv_eq]
  simp

/-- **`χ_δ'` 的支集**（几乎处处）：在两条收缩带之外导数为 `0`。 -/
theorem ae_deriv_cutoff_ne_zero_subset {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      t ∉ (Set.Ioo δ (2 * δ) ∪ Set.Ioo (T - 2 * δ) (T - δ)) →
        deriv (cutoff T δ) t = 0 := by
  rw [ae_iff]
  have hset : {t : ℝ | ¬ (t ∉ (Set.Ioo δ (2 * δ) ∪ Set.Ioo (T - 2 * δ) (T - δ))
      → deriv (cutoff T δ) t = 0)}
      = {t : ℝ | t ∉ (Set.Ioo δ (2 * δ) ∪ Set.Ioo (T - 2 * δ) (T - δ))
        ∧ deriv (cutoff T δ) t ≠ 0} := by
    ext t
    simp only [Set.mem_setOf_eq]
    tauto
  rw [hset]
  have hsub : {t : ℝ | t ∉ (Set.Ioo δ (2 * δ) ∪ Set.Ioo (T - 2 * δ) (T - δ))
      ∧ deriv (cutoff T δ) t ≠ 0} ⊆ ({2 * δ, T - 2 * δ} : Set ℝ) := by
    intro t ht
    by_contra hcon
    have ht2 : t ≠ 2 * δ := fun h => hcon (by simp [h])
    have ht3 : t ≠ T - 2 * δ := fun h => hcon (by simp [h])
    obtain ⟨h1, hne⟩ := ht
    rw [Set.mem_union, not_or] at h1
    obtain ⟨hnot1, hnot2⟩ := h1
    by_cases htIoo : t ∈ Set.Ioo δ (T - δ)
    · by_cases hle : t ≤ 2 * δ
      · exact hnot1 ⟨htIoo.1, lt_of_le_of_ne hle ht2⟩
      · push_neg at hle
        rcases lt_or_ge t (T - 2 * δ) with hm | hm
        · exact hne (deriv_cutoff_eq_zero_of_mem_middle hδ hle hm)
        · exact hnot2 ⟨lt_of_le_of_ne hm (Ne.symm ht3), htIoo.2⟩
    · exact hne (deriv_cutoff_eq_zero hδ htIoo)
  refine measure_mono_null hsub ?_
  exact Set.Finite.measure_zero (Set.toFinite _) volume

/-- **有界权乘平台截断的积分收敛**：`∫ w·χ_δ·Ψ → ∫ w·Ψ`。 -/
theorem tendsto_integral_mul_cutoff {Ψ w : ℝ → ℝ} {C : ℝ}
    (hΨ : Integrable Ψ (volume.restrict (Set.Ioo 0 T)))
    (hw : ∀ t, ‖w t‖ ≤ C) (hwmeas : AEStronglyMeasurable w (volume.restrict (Set.Ioo 0 T))) :
    Tendsto (fun δ : ℝ => ∫ t in Set.Ioo 0 T, w t * cutoff T δ t * Ψ t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Set.Ioo 0 T, w t * Ψ t)) := by
  classical
  have hbound : Integrable (fun t => ‖w t‖ * ‖Ψ t‖) (volume.restrict (Set.Ioo 0 T)) :=
    Integrable.bdd_mul hΨ.norm hwmeas.norm (Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (norm_nonneg (w t))]
      exact hw t)
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun δ t => w t * cutoff T δ t * Ψ t) (f := fun t => w t * Ψ t)
    (fun t => ‖w t‖ * ‖Ψ t‖) ?_ ?_ hbound ?_
  · exact Eventually.of_forall fun δ => ((hwmeas.mul
      (continuous_cutoff T δ).aestronglyMeasurable).mul hΨ.aestronglyMeasurable)
  · refine Eventually.of_forall fun δ => Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |cutoff T δ t| ≤ 1 := by
      rw [abs_of_nonneg (cutoff_nonneg T δ t)]
      exact cutoff_le_one T δ t
    have h2 : 0 ≤ |w t| := abs_nonneg _
    have h3 : 0 ≤ |Ψ t| := abs_nonneg _
    calc |w t| * |cutoff T δ t| * |Ψ t| ≤ |w t| * 1 * |Ψ t| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) h3
      _ = |w t| * |Ψ t| := by ring
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_)
    have h1 := tendsto_cutoff (T := T) ht.1 ht.2
    have h2 : Tendsto (fun δ : ℝ => w t * cutoff T δ t * Ψ t) (𝓝[>] (0 : ℝ))
        (𝓝 (w t * 1 * Ψ t)) := (tendsto_const_nhds.mul h1).mul tendsto_const_nhds
    simpa using h2

/-- **收缩带上的边界项趋于零**：`∫ φ·χ_δ'·Φ → 0`（第 42 条的边界项）。 -/
theorem tendsto_integral_varphi_deriv_cutoff {Φ φ : ℝ → ℝ} {M : ℝ}
    (hT : 0 < T)
    (hΦ : Integrable Φ (volume.restrict (Set.Ioo 0 T)))
    (hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ)
    (hφsupp : Function.support φ ⊆ Set.Ioo 0 T)
    (hM : ∀ t, ‖deriv φ t‖ ≤ M) :
    Tendsto (fun δ : ℝ => ∫ t in Set.Ioo 0 T, φ t * deriv (cutoff T δ) t * Φ t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  have hΦn : Integrable (fun t => ‖Φ t‖) (volume.restrict (Set.Ioo 0 T)) := hΦ.norm
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  obtain ⟨Mφ, hMφ⟩ := hφc.exists_bound_of_continuous hφcd.continuous
  have hφ0 : φ 0 = 0 := by
    by_contra h
    exact (show (0 : ℝ) ∉ Set.Ioo 0 T from by simp) (hφsupp (Function.mem_support.mpr h))
  have hφT : φ T = 0 := by
    by_contra h
    exact (show T ∉ Set.Ioo 0 T from by simp) (hφsupp (Function.mem_support.mpr h))
  have hleft : ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖φ t‖ ≤ M * t := by
    intro t ht
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ) (s := Set.Icc (0:ℝ) t)
      (C := M) (x := 0) (y := t)
      (fun x _ => (hφcd.differentiable (by simp)) x)
      (fun x _ => hM x) (convex_Icc _ _)
      (Set.left_mem_Icc.mpr ht.1.le) (Set.right_mem_Icc.mpr ht.1.le)
    rw [hφ0, sub_zero, sub_zero, Real.norm_of_nonneg ht.1.le] at h
    exact h
  have hright : ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖φ t‖ ≤ M * (T - t) := by
    intro t ht
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ) (s := Set.Icc t T)
      (C := M) (x := t) (y := T)
      (fun x _ => (hφcd.differentiable (by simp)) x)
      (fun x _ => hM x) (convex_Icc _ _)
      (Set.left_mem_Icc.mpr ht.2.le) (Set.right_mem_Icc.mpr ht.2.le)
    rw [hφT, zero_sub, norm_neg, Real.norm_of_nonneg (by linarith [ht.2] : (0:ℝ) ≤ T - t)] at h
    exact h
  -- ── 主估计：`δ ∈ (0, T/4)` ──
  have hbound : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      ‖∫ t in Set.Ioo 0 T, φ t * deriv (cutoff T δ) t * Φ t‖
        ≤ 8 * stK * M * ((∫ t in Set.Ioo δ (2 * δ), ‖Φ t‖) + (∫ t in Set.Ioo (T - 2 * δ) (T - δ), ‖Φ t‖)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < T / 4 by linarith)] with δ hδ
    have hδpos : 0 < δ := hδ.1
    have hδT : δ < T / 4 := hδ.2
    have hsubA : Set.Ioo δ (2 * δ) ⊆ Set.Ioo (0:ℝ) T :=
      Set.Ioo_subset_Ioo hδpos.le (by linarith)
    have hsubB : Set.Ioo (T - 2 * δ) (T - δ) ⊆ Set.Ioo (0:ℝ) T :=
      Set.Ioo_subset_Ioo (by linarith) (by linarith)
    have hsubU : Set.Ioo δ (2 * δ) ∪ Set.Ioo (T - 2 * δ) (T - δ) ⊆ Set.Ioo (0:ℝ) T :=
      Set.union_subset hsubA hsubB
    have hdisj : Disjoint (Set.Ioo δ (2 * δ)) (Set.Ioo (T - 2 * δ) (T - δ)) := by
      rw [Set.Ioo_disjoint_Ioo]
      have h1 : min (2 * δ) (T - δ) ≤ 2 * δ := min_le_left _ _
      have h2 : T - 2 * δ ≤ max δ (T - 2 * δ) := le_max_right _ _
      linarith
    have hintA : Integrable Φ (volume.restrict (Set.Ioo δ (2 * δ))) :=
      hΦ.mono_measure (MeasureTheory.Measure.restrict_mono hsubA le_rfl)
    have hintAn : Integrable (fun t => ‖Φ t‖) (volume.restrict (Set.Ioo δ (2 * δ))) :=
      hintA.norm
    have hintB : Integrable Φ (volume.restrict (Set.Ioo (T - 2 * δ) (T - δ))) :=
      hΦ.mono_measure (MeasureTheory.Measure.restrict_mono hsubB le_rfl)
    have hintBn : Integrable (fun t => ‖Φ t‖) (volume.restrict (Set.Ioo (T - 2 * δ) (T - δ))) :=
      hintB.norm
    have hcont : Continuous (fun t => φ t * deriv (cutoff T δ) t) :=
      hφcd.continuous.mul ((cutoff_contDiff T δ).continuous_deriv (by simp))
    have hbdd : ∀ (s : Set ℝ), ∀ᵐ t ∂(volume.restrict s),
        ‖φ t * deriv (cutoff T δ) t‖ ≤ Mφ * (4 * (stK / δ)) := by
      intro s
      refine Eventually.of_forall fun t => ?_
      have h2 : ‖deriv (cutoff T δ) t‖ ≤ 4 * (stK / δ) := by
        rw [Real.norm_eq_abs]
        exact abs_deriv_cutoff_le' hδpos t
      calc ‖φ t * deriv (cutoff T δ) t‖ = ‖φ t‖ * ‖deriv (cutoff T δ) t‖ := norm_mul _ _
        _ ≤ Mφ * (4 * (stK / δ)) :=
            mul_le_mul (hMφ t) h2 (norm_nonneg _) (le_trans (norm_nonneg _) (hMφ 0))
    have hAb : ∀ᵐ t ∂(volume.restrict (Set.Ioo δ (2 * δ))),
        ‖φ t * deriv (cutoff T δ) t * Φ t‖ ≤ 4 * (stK / δ) * (M * (2 * δ)) * ‖Φ t‖ := by
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_)
      have htT : t ∈ Set.Ioo (0:ℝ) T := hsubA ht
      have h1 : ‖φ t‖ ≤ M * (2 * δ) :=
        (hleft t htT).trans (mul_le_mul_of_nonneg_left ht.2.le hM0)
      have h2 : ‖deriv (cutoff T δ) t‖ ≤ 4 * (stK / δ) := by
        rw [Real.norm_eq_abs]
        exact abs_deriv_cutoff_le' hδpos t
      have h4 : (0:ℝ) ≤ M * (2 * δ) := by nlinarith
      calc ‖φ t * deriv (cutoff T δ) t * Φ t‖
          = ‖φ t‖ * ‖deriv (cutoff T δ) t‖ * ‖Φ t‖ := by rw [norm_mul, norm_mul]
        _ ≤ M * (2 * δ) * (4 * (stK / δ)) * ‖Φ t‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul h1 h2 (norm_nonneg _) h4
        _ = 4 * (stK / δ) * (M * (2 * δ)) * ‖Φ t‖ := by ring
    have hA : (∫ t in Set.Ioo δ (2 * δ), ‖φ t * deriv (cutoff T δ) t * Φ t‖)
        ≤ 4 * (stK / δ) * (M * (2 * δ)) * ∫ t in Set.Ioo δ (2 * δ), ‖Φ t‖ := by
      have hg : Integrable (fun t => 4 * (stK / δ) * (M * (2 * δ)) * ‖Φ t‖)
          (volume.restrict (Set.Ioo δ (2 * δ))) :=
        hintAn.const_mul _
      have hf : Integrable (fun t => ‖φ t * deriv (cutoff T δ) t * Φ t‖)
          (volume.restrict (Set.Ioo δ (2 * δ))) :=
        (Integrable.bdd_mul hintA hcont.aestronglyMeasurable (hbdd _)).norm
      calc (∫ t in Set.Ioo δ (2 * δ), ‖φ t * deriv (cutoff T δ) t * Φ t‖)
          ≤ ∫ t in Set.Ioo δ (2 * δ), 4 * (stK / δ) * (M * (2 * δ)) * ‖Φ t‖ :=
            integral_mono_ae hf hg hAb
        _ = 4 * (stK / δ) * (M * (2 * δ)) * ∫ t in Set.Ioo δ (2 * δ), ‖Φ t‖ := by
            rw [integral_const_mul]
    have hBb : ∀ᵐ t ∂(volume.restrict (Set.Ioo (T - 2 * δ) (T - δ))),
        ‖φ t * deriv (cutoff T δ) t * Φ t‖ ≤ 4 * (stK / δ) * (M * (2 * δ)) * ‖Φ t‖ := by
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_)
      have htT : t ∈ Set.Ioo (0:ℝ) T := hsubB ht
      have h1 : ‖φ t‖ ≤ M * (2 * δ) :=
        (hright t htT).trans (mul_le_mul_of_nonneg_left (by linarith [ht.1] : T - t ≤ 2 * δ) hM0)
      have h2 : ‖deriv (cutoff T δ) t‖ ≤ 4 * (stK / δ) := by
        rw [Real.norm_eq_abs]
        exact abs_deriv_cutoff_le' hδpos t
      have h4 : (0:ℝ) ≤ M * (2 * δ) := by nlinarith
      calc ‖φ t * deriv (cutoff T δ) t * Φ t‖
          = ‖φ t‖ * ‖deriv (cutoff T δ) t‖ * ‖Φ t‖ := by rw [norm_mul, norm_mul]
        _ ≤ M * (2 * δ) * (4 * (stK / δ)) * ‖Φ t‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul h1 h2 (norm_nonneg _) h4
        _ = 4 * (stK / δ) * (M * (2 * δ)) * ‖Φ t‖ := by ring
    have hB : (∫ t in Set.Ioo (T - 2 * δ) (T - δ), ‖φ t * deriv (cutoff T δ) t * Φ t‖)
        ≤ 4 * (stK / δ) * (M * (2 * δ)) * ∫ t in Set.Ioo (T - 2 * δ) (T - δ), ‖Φ t‖ := by
      have hg : Integrable (fun t => 4 * (stK / δ) * (M * (2 * δ)) * ‖Φ t‖)
          (volume.restrict (Set.Ioo (T - 2 * δ) (T - δ))) :=
        hintBn.const_mul _
      have hf : Integrable (fun t => ‖φ t * deriv (cutoff T δ) t * Φ t‖)
          (volume.restrict (Set.Ioo (T - 2 * δ) (T - δ))) :=
        (Integrable.bdd_mul hintB hcont.aestronglyMeasurable (hbdd _)).norm
      calc (∫ t in Set.Ioo (T - 2 * δ) (T - δ), ‖φ t * deriv (cutoff T δ) t * Φ t‖)
          ≤ ∫ t in Set.Ioo (T - 2 * δ) (T - δ), 4 * (stK / δ) * (M * (2 * δ)) * ‖Φ t‖ :=
            integral_mono_ae hf hg hBb
        _ = 4 * (stK / δ) * (M * (2 * δ)) * ∫ t in Set.Ioo (T - 2 * δ) (T - δ), ‖Φ t‖ := by
            rw [integral_const_mul]
    have hae : ∀ᵐ t ∂(volume : Measure ℝ),
        t ∉ (Set.Ioo δ (2 * δ) ∪ Set.Ioo (T - 2 * δ) (T - δ)) →
          φ t * deriv (cutoff T δ) t * Φ t = 0 := by
      filter_upwards [ae_deriv_cutoff_ne_zero_subset (T := T) hδpos] with t ht hnot
      rw [ht hnot]
      ring
    have hstep1 : (∫ t in Set.Ioo 0 T, ‖φ t * deriv (cutoff T δ) t * Φ t‖)
        = ∫ t in (Set.Ioo δ (2 * δ) ∪ Set.Ioo (T - 2 * δ) (T - δ)),
            ‖φ t * deriv (cutoff T δ) t * Φ t‖ := by
      refine setIntegral_congr_of_ae_eq_zero hsubU (measurableSet_Ioo.union measurableSet_Ioo)
        measurableSet_Ioo ?_
      filter_upwards [hae] with t ht hnot
      rw [ht hnot, norm_zero]
    have hstep2 : (∫ t in (Set.Ioo δ (2 * δ) ∪ Set.Ioo (T - 2 * δ) (T - δ)),
          ‖φ t * deriv (cutoff T δ) t * Φ t‖)
        = (∫ t in Set.Ioo δ (2 * δ), ‖φ t * deriv (cutoff T δ) t * Φ t‖)
          + ∫ t in Set.Ioo (T - 2 * δ) (T - δ), ‖φ t * deriv (cutoff T δ) t * Φ t‖ := by
      have hfA : Integrable (fun t => ‖φ t * deriv (cutoff T δ) t * Φ t‖)
          (volume.restrict (Set.Ioo δ (2 * δ))) :=
        (Integrable.bdd_mul hintA hcont.aestronglyMeasurable (hbdd _)).norm
      have hfB : Integrable (fun t => ‖φ t * deriv (cutoff T δ) t * Φ t‖)
          (volume.restrict (Set.Ioo (T - 2 * δ) (T - δ))) :=
        (Integrable.bdd_mul hintB hcont.aestronglyMeasurable (hbdd _)).norm
      exact setIntegral_union hdisj measurableSet_Ioo hfA hfB
    have hconst : 4 * (stK / δ) * (M * (2 * δ)) = 8 * stK * M := by
      field_simp
      ring
    calc ‖∫ t in Set.Ioo 0 T, φ t * deriv (cutoff T δ) t * Φ t‖
        ≤ ∫ t in Set.Ioo 0 T, ‖φ t * deriv (cutoff T δ) t * Φ t‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ t in (Set.Ioo δ (2 * δ) ∪ Set.Ioo (T - 2 * δ) (T - δ)),
            ‖φ t * deriv (cutoff T δ) t * Φ t‖ := hstep1
      _ = (∫ t in Set.Ioo δ (2 * δ), ‖φ t * deriv (cutoff T δ) t * Φ t‖)
          + ∫ t in Set.Ioo (T - 2 * δ) (T - δ), ‖φ t * deriv (cutoff T δ) t * Φ t‖ := hstep2
      _ ≤ (4 * (stK / δ) * (M * (2 * δ)) * (∫ t in Set.Ioo δ (2 * δ), ‖Φ t‖))
            + (4 * (stK / δ) * (M * (2 * δ)) * (∫ t in Set.Ioo (T - 2 * δ) (T - δ), ‖Φ t‖)) :=
          add_le_add hA hB
      _ = 8 * stK * M * ((∫ t in Set.Ioo δ (2 * δ), ‖Φ t‖) + (∫ t in Set.Ioo (T - 2 * δ) (T - δ), ‖Φ t‖)) := by
          rw [hconst]; ring
  -- ── 取极限 ──
  have hstrip1 := tendsto_integral_strip_left (T := T) hT (f := fun t => ‖Φ t‖) hΦn
  have hstrip2 := tendsto_integral_strip_right (T := T) hT (f := fun t => ‖Φ t‖) hΦn
  have hlim : Tendsto (fun δ : ℝ => 8 * stK * M * ((∫ t in Set.Ioo δ (2 * δ), ‖Φ t‖) + (∫ t in Set.Ioo (T - 2 * δ) (T - δ), ‖Φ t‖))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 8 * stK * M)).mul (hstrip1.add hstrip2)
    simpa using h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero'
    (f := fun δ => ‖∫ t in Set.Ioo 0 T, φ t * deriv (cutoff T δ) t * Φ t‖)
    (g := fun δ => 8 * stK * M * ((∫ t in Set.Ioo δ (2 * δ), ‖Φ t‖)
      + (∫ t in Set.Ioo (T - 2 * δ) (T - δ), ‖Φ t‖)))
    (Eventually.of_forall fun δ => norm_nonneg _) hbound hlim

/-- **第 42 条的后半：从「支集离端点有距离」的检验函数到一般检验函数**。 -/
theorem hasWeakDerivTime_of_local {Φ G : ℝ → ℝ}
    (hT : 0 < T)
    (hΦ : Integrable Φ (volume.restrict (Set.Ioo 0 T)))
    (hG : Integrable G (volume.restrict (Set.Ioo 0 T)))
    (hlocal : ∀ δ : ℝ, 0 < δ → ∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
      HasCompactSupport φ → Function.support φ ⊆ Set.Ioo δ (T - δ) →
      (∫ t in Set.Ioo 0 T, deriv φ t * Φ t) = -∫ t in Set.Ioo 0 T, φ t * G t) :
    HasWeakDerivTime T Φ G := by
  classical
  intro φ hφcd hφc hφsupp
  simp only [smul_eq_mul]
  obtain ⟨M, hM⟩ := hφc.deriv.exists_bound_of_continuous
    (hφcd.continuous_deriv (by simp))
  obtain ⟨Mφ, hMφ⟩ := hφc.exists_bound_of_continuous hφcd.continuous
  have hφ'c : Continuous (deriv φ) := hφcd.continuous_deriv (by simp)
  have hA : Tendsto (fun δ : ℝ => ∫ t in Set.Ioo 0 T, deriv φ t * cutoff T δ t * Φ t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Set.Ioo 0 T, deriv φ t * Φ t)) :=
    tendsto_integral_mul_cutoff (T := T) (Ψ := Φ) (w := deriv φ) hΦ hM
      hφ'c.aestronglyMeasurable
  have hB : Tendsto (fun δ : ℝ => ∫ t in Set.Ioo 0 T, φ t * deriv (cutoff T δ) t * Φ t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_integral_varphi_deriv_cutoff (T := T) hT hΦ hφcd hφc hφsupp hM
  have hC : Tendsto (fun δ : ℝ => ∫ t in Set.Ioo 0 T, φ t * cutoff T δ t * G t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Set.Ioo 0 T, φ t * G t)) :=
    tendsto_integral_mul_cutoff (T := T) (Ψ := G) (w := φ) hG hMφ
      hφcd.continuous.aestronglyMeasurable
  have htrunc : (fun δ : ℝ => (∫ t in Set.Ioo 0 T, deriv φ t * cutoff T δ t * Φ t)
        + (∫ t in Set.Ioo 0 T, φ t * deriv (cutoff T δ) t * Φ t))
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun δ : ℝ => -∫ t in Set.Ioo 0 T, φ t * cutoff T δ t * G t) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδpos : 0 < δ := Set.mem_Ioi.mp hδ
    have hsuppδ : Function.support (fun t => φ t * cutoff T δ t) ⊆ Set.Ioo δ (T - δ) := by
      intro t ht
      have hne : cutoff T δ t ≠ 0 := by
        intro h
        exact (Function.mem_support.mp ht) (by rw [h, mul_zero])
      exact support_cutoff_subset hδpos t hne
    have hloc := hlocal δ hδpos (fun t => φ t * cutoff T δ t)
      (hφcd.mul (cutoff_contDiff T δ))
      (hφc.mul_right) hsuppδ
    have hder : ∀ t : ℝ, deriv (fun s => φ s * cutoff T δ s) t
        = deriv φ t * cutoff T δ t + φ t * deriv (cutoff T δ) t := by
      intro t
      exact deriv_mul ((hφcd.differentiable (by simp)) t)
        ((cutoff_contDiff T δ).differentiable (by simp) t)
    have hI1 : Integrable (fun t => deriv φ t * cutoff T δ t * Φ t)
        (volume.restrict (Set.Ioo 0 T)) := by
      refine Integrable.bdd_mul (c := M) hΦ
        ((hφ'c.mul (continuous_cutoff T δ)).aestronglyMeasurable) ?_
      refine Eventually.of_forall fun t => ?_
      rw [norm_mul]
      calc ‖deriv φ t‖ * ‖cutoff T δ t‖ ≤ M * 1 := by
            refine mul_le_mul (hM t) ?_ (norm_nonneg _) (le_trans (norm_nonneg _) (hM 0))
            rw [Real.norm_eq_abs, abs_of_nonneg (cutoff_nonneg T δ t)]
            exact cutoff_le_one T δ t
        _ = M := mul_one M
    have hI2 : Integrable (fun t => φ t * deriv (cutoff T δ) t * Φ t)
        (volume.restrict (Set.Ioo 0 T)) := by
      refine Integrable.bdd_mul (c := Mφ * (4 * (stK / δ))) hΦ
        ((hφcd.continuous.mul ((cutoff_contDiff T δ).continuous_deriv (by simp))).aestronglyMeasurable) ?_
      refine Eventually.of_forall fun t => ?_
      have h2 : ‖deriv (cutoff T δ) t‖ ≤ 4 * (stK / δ) := by
        rw [Real.norm_eq_abs]
        exact abs_deriv_cutoff_le' hδpos t
      calc ‖φ t * deriv (cutoff T δ) t‖ = ‖φ t‖ * ‖deriv (cutoff T δ) t‖ := norm_mul _ _
        _ ≤ Mφ * (4 * (stK / δ)) :=
            mul_le_mul (hMφ t) h2 (norm_nonneg _) (le_trans (norm_nonneg _) (hMφ 0))
    have hsplit : (∫ t in Set.Ioo 0 T, deriv (fun s => φ s * cutoff T δ s) t * Φ t)
        = (∫ t in Set.Ioo 0 T, deriv φ t * cutoff T δ t * Φ t)
          + ∫ t in Set.Ioo 0 T, φ t * deriv (cutoff T δ) t * Φ t := by
      rw [← integral_add hI1 hI2]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      show deriv (fun s => φ s * cutoff T δ s) t * Φ t
        = deriv φ t * cutoff T δ t * Φ t + φ t * deriv (cutoff T δ) t * Φ t
      rw [hder t]
      ring
    rw [hsplit] at hloc
    exact hloc
  have hlhs : Tendsto (fun δ : ℝ => (∫ t in Set.Ioo 0 T, deriv φ t * cutoff T δ t * Φ t)
      + (∫ t in Set.Ioo 0 T, φ t * deriv (cutoff T δ) t * Φ t))
      (𝓝[>] (0 : ℝ)) (𝓝 ((∫ t in Set.Ioo 0 T, deriv φ t * Φ t) + 0)) := hA.add hB
  have hlim := tendsto_nhds_unique hlhs (hC.neg.congr' htrunc.symm)
  simpa using hlim

end Truncation

/-! ## 6. 第 5 步：极限曲线的能量恒等式 -/

section EnergyLimit

variable {T : ℝ}

/-- **第 5 步：`ε → 0` 的能量恒等式**（第 34、41、42 条的合成）。

`Φ₀(t) = ∑ᵢ‖DᵢD^αū(t)‖²`、`G₀(t) = -2∑ᵢ⟪Dᵢ²D^αū(t), D^αū'(t)⟫` 满足
`HasWeakDerivTime T Φ₀ G₀`；由 `S09m.exists_AC_of_hasWeakDerivTime` 即得绝对连续代表元
与牛顿–莱布尼茨公式。 -/
theorem energyIdentity_H1 (hT : 0 < T) {α : MultiIndex n}
    {W : MultiIndex n → ℝ → En → ℝ} {V : MultiIndex n → ℝ → En → ℝ}
    (hWmem : ∀ γ s, MemLp (W γ s) 2 Vol)
    (hWtime : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s)))
    (hVtime : MemLpTime 2 T (fun s => h1ZeroLpVol (V α s)))
    (hdW : ∀ s γ, γ.length ≤ 2 → HasWeakDerivMulti (W α s) γ (W (γ ++ α) s))
    (hderiv : HasWeakDerivTime T (fun s => h1ZeroLpVol (W α s))
      (fun s => h1ZeroLpVol (V α s))) :
    HasWeakDerivTime T (Phi0 T W α) (G0 T W (fun s => V α s) α) :=
  hasWeakDerivTime_of_local hT
    (integrable_limEnergy (T := T) (α := α) hWtime)
    ((integrable_limEnergyDeriv (T := T) (α := α) hWtime hVtime).const_mul (-2))
    (fun δ hδ φ hφcd hφc hφsupp =>
      energyIdentity_of_support_away hδ hWmem hWtime hVtime hdW hderiv hφcd hφc hφsupp)

end EnergyLimit

/-! ## 7. 第 6 步的工具：`L¹` 数据下的连续代表元 -/

section Step6

variable {T : ℝ}

/-- **`L¹` 数据下的连续代表元**：若 `Φ` 的时间弱导数是 `G`，且 `Φ`、`G` 都在
`(0,T)` 上可积，则存在 `Ψ ∈ C([0,T])`，使 `Φ =ᵐ Ψ` 且牛顿–莱布尼茨公式成立。

（`S09m.exists_AC_of_hasWeakDerivTime` 要求 `Φ, G ∈ L²(0,T)`，而能量
`Φ = ∑ᵢ‖DᵢD^αū‖²` 一般只属 `L¹(0,T)`，故第 6 步需要本条 `L¹` 版本。）
-/
theorem exists_continuous_of_hasWeakDerivTime_L1 (hT : 0 < T) {Φ G : ℝ → ℝ}
    (hΦ : Integrable Φ (volume.restrict (Set.Ioo 0 T)))
    (hG : Integrable G (volume.restrict (Set.Ioo 0 T)))
    (hweak : HasWeakDerivTime T Φ G) :
    ∃ Ψ : ℝ → ℝ, MemCTime T Ψ ∧
      Φ =ᵐ[volume.restrict (Set.Ioo 0 T)] Ψ ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → Ψ t = Ψ s + ∫ τ in s..t, G τ := by
  classical
  have hvi : IntervalIntegrable G volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    exact hG
  set W : ℝ → ℝ := fun t => ∫ τ in (0:ℝ)..t, G τ with hWdef
  have hWac : AbsolutelyContinuousOnInterval W 0 T :=
    osp_absolutelyContinuousOnInterval_intervalIntegral hvi Set.left_mem_uIcc
  have hWcont : ContinuousOn W (Set.Icc 0 T) := by
    have h := hWac.uniformContinuousOn.continuousOn
    rwa [Set.uIcc_of_le hT.le] at h
  have hWint : Integrable W (volume.restrict (Set.Ioo 0 T)) :=
    (ContinuousOn.integrableOn_compact isCompact_Icc hWcont).mono_set Set.Ioo_subset_Icc_self
  have hWweak : HasWeakDerivTime T W G := osp_hasWeakDerivTime_intervalIntegral hT hG
  have hzero : HasWeakDerivTime T (fun t => Φ t - W t) 0 := by
    intro φ hφcd hφc hφsupp
    have h1 := hweak φ hφcd hφc hφsupp
    have h2 := hWweak φ hφcd hφc hφsupp
    have hMemLpφ' : MemLp (deriv φ) ∞ (volume.restrict (Set.Ioo 0 T)) := by
      have hcont : Continuous (deriv φ) := hφcd.continuous_deriv (by simp)
      obtain ⟨C, _hCnn, hC⟩ := osp_exists_bound_of_hasCompactSupport hφc.deriv hcont
      exact memLp_top_of_bound hcont.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
    have hφu : IntegrableOn (fun t => deriv φ t * Φ t) (Set.Ioo 0 T) volume :=
      Integrable.smul_of_top_right hΦ hMemLpφ'
    have hφW : IntegrableOn (fun t => deriv φ t * W t) (Set.Ioo 0 T) volume :=
      Integrable.smul_of_top_right hWint hMemLpφ'
    have hsplit : ∫ t in Set.Ioo 0 T, deriv φ t * (Φ t - W t)
        = (∫ t in Set.Ioo 0 T, deriv φ t * Φ t)
          - ∫ t in Set.Ioo 0 T, deriv φ t * W t := by
      rw [← integral_sub hφu hφW]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
    have h1' : (∫ t in Set.Ioo 0 T, deriv φ t * Φ t)
        = -(∫ t in Set.Ioo 0 T, φ t * G t) := by
      simpa only [smul_eq_mul] using h1
    have h2' : (∫ t in Set.Ioo 0 T, deriv φ t * W t)
        = -(∫ t in Set.Ioo 0 T, φ t * G t) := by
      simpa only [smul_eq_mul] using h2
    have hgoal : ∫ t in Set.Ioo 0 T, deriv φ t * (Φ t - W t) = 0 := by
      rw [hsplit, h1', h2']
      ring
    simpa only [smul_eq_mul, Pi.zero_apply, mul_zero, integral_zero, neg_zero] using hgoal
  have huw_int : Integrable (fun t => Φ t - W t) (volume.restrict (Set.Ioo 0 T)) :=
    hΦ.sub hWint
  obtain ⟨c, hc⟩ := osp_ae_eq_const_of_hasWeakDerivTime_zero hT huw_int hzero
  refine ⟨fun t => W t + c, hWcont.add continuous_const.continuousOn, ?_, ?_⟩
  · filter_upwards [hc] with t ht
    show Φ t = W t + c
    have h1 : W t + c = Φ t := by
      rw [← ht]
      ring
    exact h1.symm
  · intro s t hs hst htT
    have i1 : IntervalIntegrable G volume 0 s := by
      refine hvi.mono_set' ?_
      grind [Set.uIoc, Set.uIcc]
    have i2 : IntervalIntegrable G volume s t := by
      refine hvi.mono_set' ?_
      grind [Set.uIoc, Set.uIcc]
    have hadd := intervalIntegral.integral_add_adjacent_intervals i1 i2
    have hWs : W s + ∫ τ in s..t, G τ = W t := hadd
    change W t + c = (W s + c) + ∫ τ in s..t, G τ
    rw [← hWs]
    ring

end Step6

end ch05s09

end LeanProject.PDE
