import MathNote.PDE.Extension.Extension

/-!
# 开集上的局部弱导数层（局部化、线性性、紧支撑升级）

`Extension.lean` 中 `MemWkpOn` 用的是**全空间**弱导数（`HasWeakDeriv` 要求对一切光滑
紧支撑试验函数分部积分），无法表达「拉平后的半空间片」。`Extension.lean` 末尾已引入
开集 `Ω` 上的**局部弱导数**

`extHasWeakDerivOn u g Ω i := ∀ φ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
  ∫ u ∂ᵢφ = -∫ g φ`。

本文件把这一层建成完整可用的一层。内容分六节：

1. **可积性工具**：局部可积函数乘光滑紧支撑函数可积；`L^p(Ω)` 元在 `Ω` 上局部可积。
2. **基本结构**：对 `Ω` 的单调性、a.e. 相等、线性性（加、负、减、数乘）、
   支撑含于更小开集时的延拓（`of_tsupport_subset`）。
3. **局部化**：开覆盖 `Ω = ⋃ Uᵢ` 上逐片成立 ⟹ 在 `Ω` 上成立。
4. **与全局互推**：`extHasWeakDerivOn u g univ i ↔ HasWeakDeriv u g i`（需全局局部可积）。
5. **局部 `W^{k,p}`**：`extMemWkpOnLoc p k Ω`（逐多指标的局部弱导数 + `Lᵖ` 归属），
   及 `MemWkpOn p k Ω u ⟹ extMemWkpOnLoc p k Ω u`。
6. **紧支撑升级**：`tsupport θ ⊆ Ω` 时 `θ·u` 的**全空间**弱导数
   `θ·g + (∂ᵢθ)·u`（把局部谓词变成全局 `HasWeakDeriv` 的关键一步）。
7. **步 B 的取极限工具**：移位截断 `η_k(x) = smoothTransition(k x_t − 1)` 下的截面极限
   `∫ Φ·η_k → ∫_{0 ≤ x_t} Φ`；`η_k` 的支撑含于**开**半空间 `{0 < x_t}`，这是全空间
   弱导数版本所用的 `smoothTransition(k x_t)` 做不到的。

步 B / C / D 的精确路线见文末 §8。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 可积性工具 -/

/-- `C^∞` 函数沿固定方向的方向导数仍 `C^∞`。 -/
theorem ext_contDiff_fderiv_apply {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (v : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (fderiv ℝ ψ x) v) :=
  (hψ.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const

/-- 局部可积函数乘光滑紧支撑函数可积（支撑条件保证积分只看到 `Ω` 内部）。 -/
theorem ext_integrable_mul_of_locallyIntegrableOn
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hLI : LocallyIntegrableOn u Ω) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hc : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Ω) :
    Integrable (fun x => u x * ψ x) := by
  have hK : IsCompact (tsupport ψ) := hc.isCompact
  have h1 : IntegrableOn u (tsupport ψ) volume := hLI.integrableOn_compact_subset hsub hK
  have h2 : IntegrableOn (fun x => u x * ψ x) (tsupport ψ) volume :=
    h1.mul_continuousOn hψ.continuous.continuousOn hK
  exact h2.integrable_of_forall_notMem_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- 方向导数版本：局部可积乘 `∂ᵢψ` 可积。 -/
theorem ext_integrable_mul_fderiv_of_locallyIntegrableOn
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hLI : LocallyIntegrableOn u Ω) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hc : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Ω)
    (v : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x => u x * (fderiv ℝ ψ x) v) :=
  ext_integrable_mul_of_locallyIntegrableOn hLI (ext_contDiff_fderiv_apply hψ v)
    (hasCompactSupport_fderiv_apply hc v) ((tsupport_fderiv_apply_subset ℝ v).trans hsub)

/-- `L^p(Ω)` 中的函数在 `Ω` 上局部可积（`1 ≤ p`）。 -/
theorem ext_locallyIntegrableOn_of_memLp {p : ℝ≥0∞} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : MemLp u p (volume.restrict Ω)) (hp : 1 ≤ p) :
    LocallyIntegrableOn u Ω :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (h.locallyIntegrable hp)

/-! ## 2. 基本结构 -/

/-- 局部弱导数对开集单调：在小开集上成立则在大开集上也成立。 -/
theorem extHasWeakDerivOn.mono {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} {i : Fin n} (h : Ω₁ ⊆ Ω₂)
    (h2 : extHasWeakDerivOn u g Ω₂ i) : extHasWeakDerivOn u g Ω₁ i :=
  fun φ hφ hc hsub => h2 φ hφ hc (hsub.trans h)

/-- 局部弱导数只依赖 `u`、`g` 的 a.e. 类。 -/
theorem extHasWeakDerivOn.congr {u₁ g₁ u₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {i : Fin n}
    (hu : u₁ =ᵐ[volume] u₂) (hg : g₁ =ᵐ[volume] g₂)
    (h : extHasWeakDerivOn u₁ g₁ Ω i) : extHasWeakDerivOn u₂ g₂ Ω i := by
  intro φ hφ hc hsub
  have h1 : ∫ x, u₂ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x, u₁ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    refine integral_congr_ae ?_
    filter_upwards [hu] with x hx
    rw [hx]
  have h2 : ∫ x, g₂ x * φ x = ∫ x, g₁ x * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx]
  rw [h1, h2, h φ hφ hc hsub]

/-- 局部弱导数对加法封闭。局部可积性假设用于拆分积分。 -/
theorem extHasWeakDerivOn.add {u₁ g₁ u₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {i : Fin n}
    (hLIu₁ : LocallyIntegrableOn u₁ Ω) (hLIu₂ : LocallyIntegrableOn u₂ Ω)
    (hLIg₁ : LocallyIntegrableOn g₁ Ω) (hLIg₂ : LocallyIntegrableOn g₂ Ω)
    (h₁ : extHasWeakDerivOn u₁ g₁ Ω i) (h₂ : extHasWeakDerivOn u₂ g₂ Ω i) :
    extHasWeakDerivOn (u₁ + u₂) (g₁ + g₂) Ω i := by
  intro φ hφ hc hsub
  have hIu₁ : Integrable
      (fun x => u₁ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
    ext_integrable_mul_fderiv_of_locallyIntegrableOn hLIu₁ hφ hc hsub _
  have hIu₂ : Integrable
      (fun x => u₂ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
    ext_integrable_mul_fderiv_of_locallyIntegrableOn hLIu₂ hφ hc hsub _
  have hIg₁ : Integrable (fun x => g₁ x * φ x) :=
    ext_integrable_mul_of_locallyIntegrableOn hLIg₁ hφ hc hsub
  have hIg₂ : Integrable (fun x => g₂ x * φ x) :=
    ext_integrable_mul_of_locallyIntegrableOn hLIg₂ hφ hc hsub
  have hsum : ∫ x, (g₁ + g₂) x * φ x
      = (∫ x, g₁ x * φ x) + (∫ x, g₂ x * φ x) := by
    rw [show ∫ x, (g₁ + g₂) x * φ x = ∫ x, (g₁ x * φ x + g₂ x * φ x) from
      integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simp only [Pi.add_apply]; ring)]
    exact integral_add hIg₁ hIg₂
  calc ∫ x, (u₁ + u₂) x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x, (u₁ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
          + u₂ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [Pi.add_apply]; ring
    _ = (∫ x, u₁ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
          + (∫ x, u₂ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
        integral_add hIu₁ hIu₂
    _ = (-∫ x, g₁ x * φ x) + (-∫ x, g₂ x * φ x) := by
        rw [h₁ φ hφ hc hsub, h₂ φ hφ hc hsub]
    _ = -(∫ x, (g₁ + g₂) x * φ x) := by
        rw [hsum]; ring

/-- 局部弱导数对取负封闭。 -/
theorem extHasWeakDerivOn.neg {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {i : Fin n}
    (hLIu : LocallyIntegrableOn u Ω) (_hLIg : LocallyIntegrableOn g Ω)
    (h : extHasWeakDerivOn u g Ω i) : extHasWeakDerivOn (-u) (-g) Ω i := by
  intro φ hφ hc hsub
  have hIu : Integrable
      (fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
    ext_integrable_mul_fderiv_of_locallyIntegrableOn hLIu hφ hc hsub _
  have h1 : ∫ x, (-u) x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = -∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp only [Pi.neg_apply]; ring)
  have h2 : ∫ x, (-g) x * φ x = -∫ x, g x * φ x := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp only [Pi.neg_apply]; ring)
  rw [h1, h2, h φ hφ hc hsub]

/-- 局部弱导数对减法封闭。 -/
theorem extHasWeakDerivOn.sub {u₁ g₁ u₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {i : Fin n}
    (hLIu₁ : LocallyIntegrableOn u₁ Ω) (hLIu₂ : LocallyIntegrableOn u₂ Ω)
    (hLIg₁ : LocallyIntegrableOn g₁ Ω) (hLIg₂ : LocallyIntegrableOn g₂ Ω)
    (h₁ : extHasWeakDerivOn u₁ g₁ Ω i) (h₂ : extHasWeakDerivOn u₂ g₂ Ω i) :
    extHasWeakDerivOn (u₁ - u₂) (g₁ - g₂) Ω i := by
  have h := extHasWeakDerivOn.add hLIu₁ hLIu₂.neg hLIg₁ hLIg₂.neg h₁
    (extHasWeakDerivOn.neg hLIu₂ hLIg₂ h₂)
  simpa only [sub_eq_add_neg] using h

/-- 局部弱导数对数乘封闭。 -/
theorem extHasWeakDerivOn.const_mul {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {i : Fin n} (c : ℝ)
    (_hLIu : LocallyIntegrableOn u Ω) (_hLIg : LocallyIntegrableOn g Ω)
    (h : extHasWeakDerivOn u g Ω i) : extHasWeakDerivOn (c • u) (c • g) Ω i := by
  intro φ hφ hc hsub
  have h1 : ∫ x, (c • u) x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = c * ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have h2 : ∫ x, (c • g) x * φ x = c * ∫ x, g x * φ x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have hh := h φ hφ hc hsub
  rw [h1, h2, hh]
  ring

/-- **支撑含于更小开集时的延拓**：若 `u`、`g` 都紧支撑且支撑含于开集 `U`，
且在 `U ∩ Ω` 上满足局部弱导数恒等式，则在 `Ω` 上满足。

证明：取 `ρ` 光滑紧支撑、`ρ ≡ 1` 于 `tsupport u ∪ tsupport g` 的邻域、`tsupport ρ ⊆ U`，
对试验函数 `φ` 把 `φρ` 代入 `U ∩ Ω` 上的恒等式；再逐点验证
`u·∂(φρ) = u·∂φ`（在 `tsupport u` 上 `ρ ≡ 1`、`∂ρ ≡ 0`，在 `tsupport u` 外 `u = 0`）
与 `g·φρ = g·φ`（在 `tsupport g` 上 `ρ ≡ 1`，在之外 `g = 0`）。 -/
theorem extHasWeakDerivOn.of_tsupport_subset {U Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hcu : HasCompactSupport u) (hcg : HasCompactSupport g)
    (hu : tsupport u ⊆ U) (hg : tsupport g ⊆ U)
    (h : extHasWeakDerivOn u g (U ∩ Ω) i) : extHasWeakDerivOn u g Ω i := by
  intro φ hφ hpc hsub
  obtain ⟨V, hVo, hKV, -, ρ, hρ, hρc, hρs, -, -, hρV⟩ :=
    exists_smoothPartitionOfUnity_compact hUo (hcu.isCompact.union hcg.isCompact)
      (Set.union_subset hu hg)
  have hsupp : tsupport (fun x => φ x * ρ x) ⊆ U ∩ Ω := by
    refine Set.subset_inter ?_ ?_
    · exact (ext_tsupport_mul_subset_right (A := φ) (ψ := ρ)).trans hρs
    · exact (ext_tsupport_mul_subset_left (A := ρ) (ψ := φ)).trans hsub
  have hkey := h (fun x => φ x * ρ x) (hφ.mul hρ) (hpc.mul_right (f' := ρ)) hsupp
  have hL : ∫ x, u x * (fderiv ℝ (fun y => φ y * ρ y) x) (EuclideanSpace.single i 1)
      = ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show u x * (fderiv ℝ (fun y => φ y * ρ y) x) (EuclideanSpace.single i 1)
      = u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
    by_cases hx : x ∈ tsupport u
    · have hρx : ρ x = 1 := hρV x (hKV (Set.mem_union_left _ hx))
      have hdρ : (fderiv ℝ ρ x) (EuclideanSpace.single i 1) = 0 := by
        have hev : ρ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
          filter_upwards [hVo.mem_nhds (hKV (Set.mem_union_left _ hx))] with y hy
          exact hρV y hy
        rw [Filter.EventuallyEq.fderiv_eq hev]
        simp
      rw [fderiv_mul_apply_single i ((hφ.differentiable (by simp)).differentiableAt)
        ((hρ.differentiable (by simp)).differentiableAt), hρx, hdρ]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have hR : ∫ x, g x * (φ x * ρ x) = ∫ x, g x * φ x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show g x * (φ x * ρ x) = g x * φ x
    by_cases hx : x ∈ tsupport g
    · rw [hρV x (hKV (Set.mem_union_right _ hx))]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  rw [hL, hR] at hkey
  exact hkey

/-! ## 3. 局部化（开覆盖上的拼接） -/

/-- 局部可积性沿开覆盖拼接。 -/
theorem ext_locallyIntegrableOn_iUnion {ι : Type*}
    {U : ι → Set (EuclideanSpace ℝ (Fin n))} (hUo : ∀ a, IsOpen (U a))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : ∀ a, LocallyIntegrableOn u (U a)) :
    LocallyIntegrableOn u (⋃ a, U a) := by
  intro x hx
  obtain ⟨a, hxa⟩ := Set.mem_iUnion.1 hx
  have h1 : IntegrableAtFilter u (𝓝 x) volume := by
    have h2 := h a x hxa
    rwa [(hUo a).nhdsWithin_eq hxa] at h2
  exact h1.filter_mono nhdsWithin_le_nhds

/-- **局部化**：若局部弱导数恒等式在开覆盖 `{U a}` 的每一片上成立，则在并集上成立。

证明：对试验函数 `φ`，用 `ext_exists_partitionOfUnity_compact` 取从属于 `{U a}` 的
有限单位分解 `∑ θ_k = 1`（于 `tsupport φ` 上），令 `φ_k := θ_k φ`。每个 `φ_k` 都紧支撑于
`U (j k)`，故可用逐片恒等式；又因 `∑_k φ_k = φ` **处处**成立（`tsupport φ` 外两边都是 `0`），
`∑_k ∂ᵢφ_k = ∂ᵢφ` 处处成立，逐片求和即得。 -/
theorem extHasWeakDerivOn_iUnion {ι : Type*}
    {U : ι → Set (EuclideanSpace ℝ (Fin n))} (hUo : ∀ a, IsOpen (U a))
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {j : Fin n}
    (hLIu : LocallyIntegrableOn u (⋃ a, U a))
    (hLIg : LocallyIntegrableOn g (⋃ a, U a))
    (h : ∀ a, extHasWeakDerivOn u g (U a) j) :
    extHasWeakDerivOn u g (⋃ a, U a) j := by
  classical
  intro φ hφ hc hsub
  obtain ⟨N, J, θ, hθcd, hθc, hθs, hθsum⟩ :=
    ext_exists_partitionOfUnity_compact hUo hc.isCompact hsub
  let φk : Fin N → EuclideanSpace ℝ (Fin n) → ℝ := fun k x => θ k x * φ x
  have hφk_cd : ∀ k, ContDiff ℝ (↑(⊤ : ℕ∞)) (φk k) := fun k => (hθcd k).mul hφ
  have hφk_c : ∀ k, HasCompactSupport (φk k) :=
    fun k => hc.mul_left (f := θ k) (f' := φ)
  have hφk_sub : ∀ k, tsupport (φk k) ⊆ U (J k) := fun k =>
    (ext_tsupport_mul_subset_left (A := φ) (ψ := θ k)).trans (hθs k)
  have hφk_subU : ∀ k, tsupport (φk k) ⊆ ⋃ a, U a := fun k =>
    (hφk_sub k).trans (Set.subset_iUnion (fun a => U a) (J k))
  have hIu : ∀ k : Fin N, Integrable
      (fun x => u x * (fderiv ℝ (φk k) x) (EuclideanSpace.single j 1)) :=
    fun k => ext_integrable_mul_fderiv_of_locallyIntegrableOn hLIu
      (hφk_cd k) (hφk_c k) (hφk_subU k) _
  have hIg : ∀ k : Fin N, Integrable (fun x => g x * φk k x) :=
    fun k => ext_integrable_mul_of_locallyIntegrableOn hLIg (hφk_cd k) (hφk_c k) (hφk_subU k)
  -- `∑_k φ_k = φ` 处处成立
  have hsum_φk : ∀ y, ∑ k, φk k y = φ y := by
    intro y
    change ∑ k, θ k y * φ y = φ y
    by_cases hy : y ∈ tsupport φ
    · rw [← Finset.sum_mul, hθsum y hy, one_mul]
    · have hy0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp only [hy0, mul_zero, Finset.sum_const_zero]
  -- `∑_k ∂ᵢφ_k = ∂ᵢφ` 处处成立
  have hsum_deriv : ∀ x, ∑ k, (fderiv ℝ (φk k) x) (EuclideanSpace.single j 1)
      = (fderiv ℝ φ x) (EuclideanSpace.single j 1) := by
    intro x
    have hsum_eq : (fun y => ∑ k, φk k y) = φ := funext hsum_φk
    have hd : fderiv ℝ (fun y => ∑ k, φk k y) x = ∑ k, fderiv ℝ (φk k) x :=
      fderiv_fun_sum (u := Finset.univ) (A := φk) (x := x)
        (fun k _ => (hφk_cd k).differentiable (by simp) |>.differentiableAt)
    have h2 : (fderiv ℝ (fun y => ∑ k, φk k y) x) (EuclideanSpace.single j 1)
        = ∑ k, (fderiv ℝ (φk k) x) (EuclideanSpace.single j 1) := by
      simpa using congrArg
        (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) hd
    rw [← h2, hsum_eq]
  have key : ∀ k : Fin N, ∫ x, u x * (fderiv ℝ (φk k) x) (EuclideanSpace.single j 1)
      = -∫ x, g x * φk k x :=
    fun k => h (J k) (φk k) (hφk_cd k) (hφk_c k) (hφk_sub k)
  have hsplitL : ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single j 1)
      = ∑ k, ∫ x, u x * (fderiv ℝ (φk k) x) (EuclideanSpace.single j 1) := by
    rw [← integral_finsetSum Finset.univ (fun k _ => hIu k)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show u x * (fderiv ℝ φ x) (EuclideanSpace.single j 1)
      = ∑ k, u x * (fderiv ℝ (φk k) x) (EuclideanSpace.single j 1)
    simp only [← hsum_deriv x, Finset.mul_sum]
  have hsplitR : ∫ x, g x * φ x = ∑ k, ∫ x, g x * φk k x := by
    rw [← integral_finsetSum Finset.univ (fun k _ => hIg k)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show g x * φ x = ∑ k, g x * φk k x
    simp only [← hsum_φk x, Finset.mul_sum]
  rw [hsplitL, hsplitR]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => key k

/-! ## 4. 与全局弱导数的互推 -/

/-- `Ω = univ` 时局部弱导数就是全局弱导数（需 `u`、`g` 全局局部可积）。 -/
theorem extHasWeakDerivOn_iff_hasWeakDeriv {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hu : LocallyIntegrable u volume) (hg : LocallyIntegrable g volume) :
    extHasWeakDerivOn u g Set.univ i ↔ HasWeakDeriv u g i := by
  constructor
  · intro h
    exact ⟨hu, hg, fun φ hφ hc => h φ hφ hc (Set.subset_univ _)⟩
  · exact fun h => extHasWeakDerivOn.of_hasWeakDeriv h

/-! ## 5. 局部 `W^{k,p}` -/

/-- 开集上的迭代局部弱导数。与 `HasWeakDerivMulti` 平行，但每一步只用开集上的局部恒等式。 -/
def extHasWeakDerivMultiOn (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    MultiIndex n → (EuclideanSpace ℝ (Fin n) → ℝ) → Set (EuclideanSpace ℝ (Fin n)) → Prop
  | [], g, _ => g = u
  | i :: is, g, Ω => ∃ h, extHasWeakDerivMultiOn u is h Ω ∧ extHasWeakDerivOn h g Ω i

/-- 局部迭代弱导数对 `Ω` 单调。 -/
theorem extHasWeakDerivMultiOn.mono {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))} (hsub : Ω' ⊆ Ω) :
    ∀ {is : MultiIndex n} {g : EuclideanSpace ℝ (Fin n) → ℝ},
      extHasWeakDerivMultiOn u is g Ω → extHasWeakDerivMultiOn u is g Ω'
  | [], g, h => h
  | _ :: _, g, h => by
      obtain ⟨h', hh', hg'⟩ := h
      exact ⟨h', extHasWeakDerivMultiOn.mono hsub hh', hg'.mono hsub⟩

/-- 全空间迭代弱导数蕴含局部迭代弱导数。 -/
theorem extHasWeakDerivMultiOn.of_hasWeakDerivMulti {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    ∀ {is : MultiIndex n} {g : EuclideanSpace ℝ (Fin n) → ℝ},
      HasWeakDerivMulti u is g → extHasWeakDerivMultiOn u is g Ω
  | [], g, h => h
  | _ :: _, g, h => by
      obtain ⟨h', hh', hg'⟩ := h
      exact ⟨h', extHasWeakDerivMultiOn.of_hasWeakDerivMulti hh',
        extHasWeakDerivOn.of_hasWeakDeriv hg'⟩

/-- 开集上的**局部** `W^{k,p}`：逐多指标存在局部弱导数且其 `Lᵖ(Ω)` 范数有限。

与 `MemWkpOn` 的区别只在「弱导数是开集上的局部恒等式」而非全空间恒等式；
`MemWkpOn p k Ω u → extMemWkpOnLoc p k Ω u`（`of_memWkpOn`），反之一般不真。 -/
def extMemWkpOnLoc (p : ℝ≥0∞) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ is : MultiIndex n, is.length ≤ k →
    ∃ g, extHasWeakDerivMultiOn u is g Ω ∧ MemLp g p (volume.restrict Ω)

/-- 全局 `MemWkpOn` 蕴含局部版本。 -/
theorem extMemWkpOnLoc.of_memWkpOn {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemWkpOn p k Ω u) : extMemWkpOnLoc p k Ω u := fun is his => by
  obtain ⟨g, hg, hl⟩ := h is his
  exact ⟨g, extHasWeakDerivMultiOn.of_hasWeakDerivMulti hg, hl⟩

/-- 局部 `W^{k,p}` 对阶数与集合单调。 -/
theorem extMemWkpOnLoc.mono {p : ℝ≥0∞} {k k' : ℕ}
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : k' ≤ k) (hΩ : Ω' ⊆ Ω) (h : extMemWkpOnLoc p k Ω u) :
    extMemWkpOnLoc p k' Ω' u := fun is his => by
  obtain ⟨g, hg, hl⟩ := h is (le_trans his hk)
  exact ⟨g, extHasWeakDerivMultiOn.mono hΩ hg,
    MemLp.mono_measure (Measure.restrict_mono hΩ le_rfl) hl⟩

/-- `k = 1` 时局部 `W^{1,p}` 的显式刻画。 -/
theorem extMemWkpOnLoc_one {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h0 : MemLp u p (volume.restrict Ω))
    (h1 : ∀ i : Fin n, ∃ g, extHasWeakDerivOn u g Ω i ∧ MemLp g p (volume.restrict Ω)) :
    extMemWkpOnLoc p 1 Ω u := by
  intro is his
  match is with
  | [] => exact ⟨u, rfl, h0⟩
  | [i] => obtain ⟨g, hg, hl⟩ := h1 i; exact ⟨g, ⟨u, rfl, hg⟩, hl⟩
  | _ :: _ :: _ => exact absurd his (by simp)

/-! ## 6. 紧支撑升级：局部 ⟹ 全局 -/

/-- 局部可积函数乘光滑函数（支撑含于 `Ω`）后全局局部可积。

证明：`locallyIntegrable_iff` 把问题化为紧集 `K` 上的可积性；乘积只在
`K ∩ tsupport θ`（紧、含于 `Ω`）上可能非零，而在那里用 `θ` 的连续性把它从
`w` 的可积性搬运过来。 -/
theorem ext_locallyIntegrable_mul_of_locallyIntegrableOn
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hLI : LocallyIntegrableOn w Ω) {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ) (hθs : tsupport θ ⊆ Ω) :
    LocallyIntegrable (fun x => θ x * w x) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hK' : IsCompact (K ∩ tsupport θ) := hK.inter_right (isClosed_tsupport θ)
  have h1 : IntegrableOn w (K ∩ tsupport θ) volume :=
    hLI.integrableOn_compact_subset (fun x hx => hθs hx.2) hK'
  have h2' : IntegrableOn (fun x => w x * θ x) (K ∩ tsupport θ) volume :=
    h1.mul_continuousOn hθ.continuous.continuousOn hK'
  have h2 : IntegrableOn (fun x => θ x * w x) (K ∩ tsupport θ) volume := by
    simpa only [mul_comm] using h2'
  refine h2.of_forall_sdiff_eq_zero hK.measurableSet ?_
  intro x hx
  rw [Set.mem_sdiff] at hx
  have hx' : x ∉ tsupport θ := fun h => hx.2 ⟨hx.1, h⟩
  rw [image_eq_zero_of_notMem_tsupport hx', zero_mul]

/-- **紧支撑升级**（步 A 的最后一环）：若 `w` 在开集 `Ω` 上有局部弱导数 `g`，
`θ` 光滑且 `tsupport θ ⊆ Ω`，则 `θ·w` 在全空间有弱导数 `θ·g + (∂ᵢθ)·w`。

这是把局部谓词变成全局 `HasWeakDeriv` 的关键一步：直接调用
`ext_hasWeakDeriv_mul_of_local`，其中所需的可积性全部由
`ext_locallyIntegrable_mul_of_locallyIntegrableOn` 与
`ext_integrable_mul_of_locallyIntegrableOn` 提供。 -/
theorem extHasWeakDerivOn.hasWeakDeriv_mul {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {w g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hLIw : LocallyIntegrableOn w Ω) (hLIg : LocallyIntegrableOn g Ω)
    (h : extHasWeakDerivOn w g Ω i) {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ) (hθs : tsupport θ ⊆ Ω) :
    HasWeakDeriv (fun x => θ x * w x)
      (fun x => θ x * g x + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * w x) i := by
  have hdθ : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1)) :=
    ext_contDiff_fderiv_apply hθ _
  have hdθs : tsupport (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1)) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hθs
  have hLI1 : LocallyIntegrable (fun x => θ x * g x) volume :=
    ext_locallyIntegrable_mul_of_locallyIntegrableOn hLIg hθ hθs
  have hLI2 : LocallyIntegrable
      (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1) * w x) volume :=
    ext_locallyIntegrable_mul_of_locallyIntegrableOn hLIw hdθ hdθs
  exact ext_hasWeakDeriv_mul_of_local hΩ (fun φ hφ hc hsub => h φ hφ hc hsub) hθ hθs
    (ext_locallyIntegrable_mul_of_locallyIntegrableOn hLIw hθ hθs)
    (hLI1.add hLI2)
    (fun ψ hψ hc hsub => ext_integrable_mul_of_locallyIntegrableOn hLIw hψ hc hsub)
    (fun ψ hψ hc hsub => ext_integrable_mul_of_locallyIntegrableOn hLIg hψ hc hsub)


/-! ## 7. 半空间局部化的取极限工具（步 B 的预备）

`Extension.ext_integral_halfspace_eq_neg` 的证明用截断 `η_k(x) = smoothTransition (k x_t)`，
它只保证 `tsupport η_k ⊆ {0 ≤ x_t}`（闭半空间），不足以让 `η_k ψ` 的支撑落进**开**半空间
`{0 < x_t}`，因此无法配合开集上的局部弱导数 `extHasWeakDerivOn`。改用移位截断
`η_k(x) = smoothTransition (k x_t - 1)`（`x_t ≤ 1/k` 时为零，故 `tsupport η_k ⊆ {0 < x_t}`）
即可。本节给出移位版所需的两个工具：

* `ext_tendsto_integral_smoothTransition_shift_mul`：`∫ Φ·η_k → ∫_{0 ≤ x_t} Φ`
  （`Φ` 需全局可积）。 -/

/-- **移位截断截面的极限**：对可积的 `Φ`，
`∫ Φ · smoothTransition(k x_t − 1) → ∫_{x_t ≥ 0} Φ`。

与 `ext_tendsto_integral_smoothTransition_mul` 的证明逐字相同，只把「最终 `1 ≤ k x_t`」
换成「最终 `1 ≤ k x_t − 1`」。 -/
theorem ext_tendsto_integral_smoothTransition_shift_mul [NeZero n]
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : Integrable Φ) :
    Filter.Tendsto
      (fun k : ℕ => ∫ x, Φ x * Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n)) - 1))
      Filter.atTop
      (𝓝 (∫ x in {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))}, Φ x)) := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ x (lastCoord (n := n))} with hH
  have hHmeas : MeasurableSet H := by
    rw [hH]
    exact measurableSet_le measurable_const (by fun_prop)
  have hnull : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x (lastCoord (n := n)) ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simpa using volume_coordHyperplane_eq_zero (lastCoord (n := n))
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) =>
        Φ x * Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n)) - 1)) volume := by
    intro k
    exact hΦ.aestronglyMeasurable.mul
      ((Real.smoothTransition.continuous.comp (by fun_prop)).aestronglyMeasurable)
  have hbdd : ∀ k : ℕ, ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      ‖Φ x * Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n)) - 1)‖ ≤ ‖Φ x‖ := by
    intro k
    filter_upwards with x
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc ‖Φ x‖ * Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n)) - 1)
        ≤ ‖Φ x‖ * 1 := by
          gcongr
          exact Real.smoothTransition.le_one _
      _ = ‖Φ x‖ := by ring
  have hlim : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      Filter.Tendsto
        (fun k : ℕ => Φ x * Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n)) - 1))
        Filter.atTop (𝓝 (H.indicator Φ x)) := by
    filter_upwards [hnull] with x hx
    have hη : Filter.Tendsto
        (fun k : ℕ => Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n)) - 1))
        Filter.atTop (𝓝 (if 0 < x (lastCoord (n := n)) then 1 else 0)) := by
      rcases lt_or_gt_of_ne hx with hneg | hpos
      · have hzero : ∀ k : ℕ,
            Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n)) - 1) = 0 := by
          intro k
          exact Real.smoothTransition.zero_of_nonpos (by
            have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            nlinarith)
        rw [if_neg (not_lt.mpr hneg.le)]
        exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k => (hzero k).symm)
      · have hev : ∀ᶠ k : ℕ in Filter.atTop,
            1 ≤ (k : ℝ) * x (lastCoord (n := n)) - 1 := by
          have hmul : Filter.Tendsto (fun k : ℕ => (k : ℝ) * x (lastCoord (n := n)))
              Filter.atTop Filter.atTop := by
            simpa [mul_comm] using
              (Filter.Tendsto.const_mul_atTop (f := fun k : ℕ => (k : ℝ)) hpos
                tendsto_natCast_atTop_atTop)
          have h2 : ∀ᶠ k : ℕ in Filter.atTop,
              2 ≤ (k : ℝ) * x (lastCoord (n := n)) :=
            hmul.eventually (Filter.eventually_atTop.2 ⟨2, fun b hb => hb⟩)
          exact h2.mono (fun k hk => by linarith)
        rw [if_pos hpos]
        exact tendsto_const_nhds.congr'
          (hev.mono fun k hk => (Real.smoothTransition.one_of_one_le hk).symm)
    by_cases hpos : 0 < x (lastCoord (n := n))
    · rw [Set.indicator_of_mem (show x ∈ H from by rw [hH]; exact hpos.le)]
      rw [if_pos hpos] at hη
      have h1 : Filter.Tendsto
          (fun k : ℕ =>
            Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n)) - 1) * Φ x)
          Filter.atTop (𝓝 (1 * Φ x)) := hη.mul_const (Φ x)
      rw [one_mul] at h1
      refine h1.congr' (Filter.Eventually.of_forall fun k => ?_)
      ring
    · have hneg : x (lastCoord (n := n)) < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hx
      rw [Set.indicator_of_notMem (show x ∉ H from by rw [hH]; exact not_le.mpr hneg)]
      rw [if_neg hpos] at hη
      have h1 : Filter.Tendsto
          (fun k : ℕ =>
            Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n)) - 1) * Φ x)
          Filter.atTop (𝓝 (0 * Φ x)) := hη.mul_const (Φ x)
      rw [zero_mul] at h1
      refine h1.congr' (Filter.Eventually.of_forall fun k => ?_)
      ring
  have := tendsto_integral_of_dominated_convergence (fun x : EuclideanSpace ℝ (Fin n) => ‖Φ x‖)
    hmeas hΦ.norm hbdd hlim
  rwa [integral_indicator hHmeas] at this


/-! ## 8. 步 B / C / D 的精确路线（本文件未实现的部分）

### 关于可积性的一条重要观察

`HasWeakDeriv u g i` 的定义内建 `LocallyIntegrable u volume` 与 `LocallyIntegrable g volume`，
因此 `Extension.ext_integral_halfspace_eq_neg` 的证明里所有 `Integrable` 假设都是免费的
（`Φ = u·∂ψ` 紧支撑 × 全局局部可积）。`extHasWeakDerivOn` **不含**可积性，所以把它
局部化后必须**显式**补上 `IntegrableOn` 假设，不能指望从局部恒等式推出。

### 步 B（局部半空间分部积分）

设 `H = {x | 0 < x_t}`（**开**半空间），`h : extHasWeakDerivOn u g H i`，
`ψ` 光滑紧支撑，`i = t ⟹ ψ|_{x_t = 0} = 0`，并设
`IntegrableOn (fun x => u x * ∂ᵢψ x) H`、`IntegrableOn (fun x => g x * ψ x) H`、
以及边界项所需的 `IntegrableOn (fun x => u x * χ x) H`（`χ` 光滑紧支撑、`χ ≡ 1` 于
`tsupport ψ`）。则 `∫_H u ∂ᵢψ = -∫_H g ψ`。

证明照抄 `ext_integral_halfspace_eq_neg`，三处改动：

1. 截断改为 `η_k x = smoothTransition ((k:ℝ) * x_t - 1)`。`k ≥ 1` 时
   `tsupport (η_k·ψ) ⊆ {1/k < x_t} ⊆ H`，故可把 `η_k ψ` 代入 `extHasWeakDerivOn`；
   `k = 0` 时 `η_0 = smoothTransition (-1) = 0`，恒等式平凡。
2. 主项 `∫_H u ∂ᵢψ` 的极限用 §7 的 `ext_tendsto_integral_smoothTransition_shift_mul`，
   取 `Φ := H.indicator (fun x => u x * ∂ᵢψ x)`；`Integrable Φ` 由
   `IntegrableOn … H` 经 `integral_indicator` 得到。
3. 边界项 `∫_H u ψ ∂ₜη_k → 0`：`i ≠ t` 时 `∂ᵢη_k ≡ 0`（`η_k` 只依赖 `x_t`），直接消失；
   `i = t` 时由 `ext_abs_le_coord_of_eq_zero_on_hyperplane` 得 `|ψ| ≤ M|x_t|`，而
   `|x_t ∂ₜη_k| = |x_t|·k·|σ'(k x_t - 1)| ≤ 2·sup|σ'|`（`σ'` 的支撑含于 `[1,2]`），
   再用控制收敛，控制函数 `2 M sup|σ'| · |u| · χ`。

### 步 C（`k = 1` 局部偶反射）

设 `u, g` 在开半空间 `H = {0 < x_t}` 上满足 `extHasWeakDerivOn u g H i`（所有 `i`）。
定义偶反射 `v y = if 0 ≤ y_t then u y else u (R y)`（`R y = y - 2 y_t e_t` 为法向反射），
候选导数 `G_i y = if 0 ≤ y_t then g y else s_i·g(R y)`，其中 `i ≠ t` 时 `s_i = 1`，
`i = t` 时 `s_i = -1`。则 `HasWeakDeriv v G_i i`（从而 `MemWkpOn p 1 univ v`，只要
`v, G_i ∈ Lᵖ`），且 `v = u` 于 `H`。

验证只用步 B：对试验函数 `φ`，
`∫ v ∂ᵢφ = ∫_H u ∂ᵢφ + ∫_H u (∂ᵢφ ∘ R)`（第二项用变量替换 `y ↦ R y`，`|det| = 1`）。
`i ≠ t` 时 `∂ᵢ(φ ∘ R) = ∂ᵢφ ∘ R`，两项合并为 `∫_H u ∂ᵢ(φ + φ∘R)`；`i = t` 时
`∂ₜ(φ∘R) = -(∂ₜφ)∘R`，合并为 `∫_H u ∂ₜ(φ - φ∘R)`。对称化试验函数
`φ ± φ∘R` 光滑紧支撑，`i = t` 时在 `{x_t = 0}` 上为零（`φ - φ∘R` 为奇函数），
正合步 B 的假设。右端同理给出 `-∫ G_i φ`。

变量替换 `∫_{y_t<0} F = ∫_{y_t>0} F∘R` 的 Lean 实现可用
`MeasureTheory.MeasurePreserving`（法向反射是保距线性同构，`|det| = 1`），
或经 `lintegral_eq_lintegral_abs_det_fderiv_mul`。

### 步 D（组装 `extension_exists'`）

所需零件均已就位：

1. `ext_exists_boundaryFlatteningCover_data`：带拉平数据的有限覆盖；
2. `ext_exists_partitionOfUnity_compact`：从属单位分解；
3. 目标侧局部弱导数：对每个坐标卡 `Ψ`、每个 `Ω ⋐ Ψ.target`，用
   `Extension.ext_integral_comp_of_memWkp`（`Φ := Ψ.symm`、`v := u`、`W := U`）
   得 `extHasWeakDerivOn (u∘Ψ.symm) (… ) Ω j`；再用 `extHasWeakDerivOn_iUnion`
   拼到整个 `Ψ.target`（局部可积性用 `ext_locallyIntegrableOn_iUnion` +
   `ext_locallyIntegrableOn_of_memLp`）；
4. 步 C 给出 `MemWkpOn p 1 univ v` 且 `v = u∘Ψ.symm` 于半空间侧；
5. 拉回：`Extension.ext_hasWeakDeriv_mul_comp_of_memWkp`（`Φ := Ψ`，`v := v` 为**全局**
   `W^{1,p}` 函数）得 `θ·(v∘Ψ) ∈ W^{1,p}(univ)`，它在 `U ∩ V` 上等于 `θ·u`；
6. 内部片用 `ext_memWkpOn_truncation`；拼接用 `MemWkpOn.add` 与逐点 `EqOn`。

`extHasWeakDerivOn.hasWeakDeriv_mul`（§6）正是第 5、6 步把局部片变成全局 `MemWkpOn`
所需的升级引理；`extHasWeakDerivOn_iff_hasWeakDeriv`（§4）负责在 `univ` 上与
`HasWeakDeriv` 互转。
-/


/-! ## 9. 步 B：局部半空间分部积分

`ext_integral_halfspace_eq_neg` 的局部版本：把全空间弱导数 `HasWeakDeriv` 换成开半空间
`H = {0 < x_t}` 上的局部弱导数 `extHasWeakDerivOn`。三处技术改动：

1. 截断换成移位版 `η_k x = smoothTransition (k x_t − 1)`：`tsupport η_k ⊆ {x_t ≥ 1/(k+1)} ⊆ H`，
   故 `η_k ψ` 的支撑落进**开**半空间，可以代入 `extHasWeakDerivOn`；
2. 主项极限用 `ext_tendsto_integral_smoothTransition_shift_mul`（作用于 `H.indicator (u·∂ᵢψ)`），
   因为 `u·∂ᵢψ` 只在 `H` 上可积；
3. 边界项 `∫_H u ψ ∂ᵢη_k → 0` 的控制函数取
   `M₂ · (H ∩ tsupport ψ).indicator ‖u‖`，其可积性正是额外假设 `hIuB`。

**可积性假设是必需的**：`extHasWeakDerivOn` 不含任何可积性，而 `u·∂ᵢψ`、`g·ψ` 在 `H` 上
**未必**可积：取 `u = 1/x_t`（在 `H` 上连续、局部可积），若光滑紧支撑的 `ψ` 在界面附近
满足 `ψ ≢ 0`，则 `∫_H |u ∂ᵢψ| = ∞`（因为 `H ∩ tsupport ψ` 不是紧集，它与界面无限接近）。
因此 `hIu`、`hIg`、`hIuB` 必须显式给出。 -/

/-- 有界连续因子乘 `IntegrableOn` 仍 `IntegrableOn`（边界项的控制函数工具）。 -/
theorem ext_integrableOn_mul_bounded {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hf : IntegrableOn f s volume)
    (hg : Continuous g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    IntegrableOn (fun x => g x * f x) s volume := by
  rw [IntegrableOn] at hf ⊢
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  refine (hf.const_mul C).mono ?_ ?_
  · exact hg.aestronglyMeasurable.restrict.mul hf.aestronglyMeasurable
  · filter_upwards with x
    have h2 : ‖g x * f x‖ ≤ C * ‖f x‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
    have h3 : ‖C * f x‖ = C * ‖f x‖ := by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hC0]
    rw [h3]
    exact h2

set_option maxHeartbeats 2000000 in
/-- **步 B：局部半空间分部积分（边界项消失版）**。

设 `H = {x | 0 < x_t}`（**开**半空间，`t = lastCoord`）、`u`、`g` 在 `H` 上满足局部弱导数
恒等式 `extHasWeakDerivOn u g H i`。对光滑紧支撑的 `ψ`，若

* `i ≠ t`，或
* `i = t` 且 `ψ` 在界面 `{x_t = 0}` 上逐点为零，

且 `u·∂ᵢψ`、`g·ψ` 在 `H` 上可积、`u` 在 `H ∩ tsupport ψ` 上可积，则
`∫_H u ∂ᵢψ = -∫_H g ψ`。

证明与 `ext_integral_halfspace_eq_neg` 逐字对应：对每个 `k` 把 `η_k ψ` 代入局部弱导数
（其支撑含于开半空间 `H`），再令 `k → ∞`。主项用
`ext_tendsto_integral_smoothTransition_shift_mul`，边界项由
`ext_abs_le_coord_of_eq_zero_on_hyperplane`（`|ψ| ≤ M|x_t|`）与
`|x_t ∂ₜη_k| ≤ 2 sup|σ'|` 控制收敛。 -/
theorem ext_integral_halfspaceOn_eq_neg [NeZero n]
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : extHasWeakDerivOn u g {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} i)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (hcψ : HasCompactSupport ψ)
    (hψb : i = lastCoord (n := n) → ∀ x, x (lastCoord (n := n)) = 0 → ψ x = 0)
    (hIu : IntegrableOn (fun x => u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1))
      {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))})
    (hIg : IntegrableOn (fun x => g x * ψ x)
      {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))})
    (hIuB : IntegrableOn u
      ({x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} ∩ tsupport ψ)) :
    ∫ x in {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))},
        u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)
      = -∫ x in {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}, g x * ψ x := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < x (lastCoord (n := n))} with hH
  have hHmem : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ H ↔ 0 < x (lastCoord (n := n)) := by
    intro x; rw [hH]; exact Iff.rfl
  have hHmeas : MeasurableSet H := by
    rw [hH]
    exact measurableSet_lt measurable_const (by fun_prop)
  have hHle : volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))}
      = volume.restrict H := by
    rw [hH]
    exact ext_restrict_le_lt
  -- ## 截断函数族与支撑
  set F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k x => Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n)) - 1) with hF
  have hFcont : ∀ k : ℕ, ContDiff ℝ (↑(⊤ : ℕ∞)) (F k) := by
    intro k
    exact (Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.mul (by fun_prop : ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun x : EuclideanSpace ℝ (Fin n) => x (lastCoord (n := n))))).sub contDiff_const)
  have hFzero : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)), ¬ (0 < x (lastCoord (n := n))) →
      F k x = 0 := by
    intro k x hx
    have hxt : x (lastCoord (n := n)) ≤ 0 := le_of_not_gt hx
    show Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n)) - 1) = 0
    refine Real.smoothTransition.zero_of_nonpos ?_
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hk0 hxt]
  have hFzero' : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      (k : ℝ) * x (lastCoord (n := n)) - 1 < 0 → F k x = 0 := by
    intro k x hx
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
  have hFsupp : ∀ k : ℕ, tsupport (F k) ⊆ H := by
    intro k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlt : (k : ℝ) * ((k : ℝ) + 1)⁻¹ < 1 := by
      have h1 : (k : ℝ) * ((k : ℝ) + 1)⁻¹
          = ((k : ℝ) + 1) * ((k : ℝ) + 1)⁻¹ - 1 * ((k : ℝ) + 1)⁻¹ := by ring
      rw [h1, mul_inv_cancel₀ (ne_of_gt hk1), one_mul]
      have h2 : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
    have hsupp : Function.support (F k) ⊆
        {y : EuclideanSpace ℝ (Fin n) | ((k : ℝ) + 1)⁻¹ ≤ y (lastCoord (n := n))} := by
      intro y hy
      by_contra hcon
      have hylt : y (lastCoord (n := n)) < ((k : ℝ) + 1)⁻¹ := lt_of_not_ge hcon
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hmul : (k : ℝ) * y (lastCoord (n := n)) ≤ (k : ℝ) * ((k : ℝ) + 1)⁻¹ :=
        mul_le_mul_of_nonneg_left hylt.le hk0
      have hlt' : (k : ℝ) * y (lastCoord (n := n)) < 1 := lt_of_le_of_lt hmul hlt
      exact hy (hFzero' k y (by linarith))
    have hclosed : IsClosed
        {y : EuclideanSpace ℝ (Fin n) | ((k : ℝ) + 1)⁻¹ ≤ y (lastCoord (n := n))} :=
      isClosed_le continuous_const (by fun_prop)
    refine (closure_mono hsupp).trans ?_
    rw [hclosed.closure_eq]
    intro y hy
    have hy' : ((k : ℝ) + 1)⁻¹ ≤ y (lastCoord (n := n)) := hy
    rw [hHmem]
    have hc0 : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    linarith
  have hFsuppψ : ∀ k : ℕ, tsupport (fun x => F k x * ψ x) ⊆ H :=
    fun k => (ext_tsupport_mul_subset_left (A := ψ) (ψ := F k)).trans (hFsupp k)
  -- ## `F k` 及其乘积的方向导数
  have hFderiv : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      (fderiv ℝ (F k) x) (EuclideanSpace.single i 1) =
        if i = lastCoord (n := n) then
          (k : ℝ) * deriv Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n)) - 1)
        else 0 := by
    intro k x
    have hP : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y (lastCoord (n := n)))
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n))) x := by
      have h1 := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n))) (x := x)
      simpa [PiLp.proj_apply] using h1
    have hL : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) => (k : ℝ) * y (lastCoord (n := n)) - 1)
        ((k : ℝ) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n)))) x := by
      have h2 : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin n) => (k : ℝ) * y (lastCoord (n := n)))
          ((k : ℝ) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n)))) x := by
        have h3 := hP.const_mul (k : ℝ)
        simpa using h3
      have h4 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)) 0 x :=
        hasFDerivAt_one (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) x
      have h5 : HasFDerivAt
          ((fun y : EuclideanSpace ℝ (Fin n) => (k : ℝ) * y (lastCoord (n := n))) - fun _ => (1 : ℝ))
          ((k : ℝ) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n)))) x := by
        simpa only [sub_zero] using h2.sub h4
      have h6 : ((fun y : EuclideanSpace ℝ (Fin n) => (k : ℝ) * y (lastCoord (n := n)))
          - fun _ => (1 : ℝ))
          = fun y : EuclideanSpace ℝ (Fin n) => (k : ℝ) * y (lastCoord (n := n)) - 1 := rfl
      rw [h6] at h5
      exact h5
    have hηd : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n)) - 1))
        ((k : ℝ) * x (lastCoord (n := n)) - 1) :=
      ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt
    have hcomp : HasFDerivAt (F k)
        ((deriv Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n)) - 1)) •
          ((k : ℝ) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n))))) x := by
      have h3 := hηd.comp_hasFDerivAt x hL
      simpa [hF, Function.comp_def] using h3
    rw [hcomp.fderiv]
    have hsingle : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)).ofLp
        (lastCoord (n := n)) = if i = lastCoord (n := n) then 1 else 0 := by
      rw [show (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)).ofLp
          (lastCoord (n := n)) = (if lastCoord (n := n) = i then (1 : ℝ) else 0) by simp]
      by_cases hi : i = lastCoord (n := n)
      · rw [if_pos hi.symm, if_pos hi]
      · rw [if_neg (Ne.symm hi), if_neg hi]
    simp only [ContinuousLinearMap.smul_apply, PiLp.proj_apply, hsingle, smul_eq_mul]
    by_cases hi : i = lastCoord (n := n)
    · rw [if_pos hi, if_pos hi]; ring
    · rw [if_neg hi, if_neg hi]; ring
  have hFderivZero : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)), x ∉ H →
      (fderiv ℝ (F k) x) (EuclideanSpace.single i 1) = 0 := by
    intro k x hx
    have hxt : x (lastCoord (n := n)) ≤ 0 := le_of_not_gt (fun hc => hx ((hHmem x).2 hc))
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [hFderiv k x]
    by_cases hi : i = lastCoord (n := n)
    · rw [if_pos hi,
        ext_deriv_smoothTransition_eq_zero_of_neg
          (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hk0 hxt])]
      ring
    · rw [if_neg hi]
  have hFprod : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      (fderiv ℝ (fun y => F k y * ψ y) x) (EuclideanSpace.single i 1) =
        F k x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1) +
          ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1) := by
    intro k x
    have h1 : DifferentiableAt ℝ (F k) x := (hFcont k).differentiable (by simp) x
    have h2 : DifferentiableAt ℝ ψ x := hψ.differentiable (by simp) x
    have hmul : HasFDerivAt (fun y => F k y * ψ y)
        (F k x • fderiv ℝ ψ x + ψ x • fderiv ℝ (F k) x) x :=
      h1.hasFDerivAt.mul h2.hasFDerivAt
    rw [hmul.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  -- ## `F k` 有界，主项与右端的可积性
  have hFbdd : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)), ‖F k x‖ ≤ 1 := by
    intro k x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hInt1 : ∀ k : ℕ, Integrable
      (fun x => u x * (F k x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1))) := by
    intro k
    have h1 : IntegrableOn
        (fun x => F k x * (u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1))) H :=
      ext_integrableOn_mul_bounded hIu (hFcont k).continuous (hFbdd k)
    have h2 : IntegrableOn
        (fun x => u x * (F k x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1))) H :=
      h1.congr_fun (fun x _ => by ring) hHmeas
    exact h2.integrable_of_forall_notMem_eq_zero (fun x hx => by
      have h0 : F k x = 0 := hFzero k x (fun hc => hx ((hHmem x).2 hc))
      rw [h0]; ring)
  have hInt3 : ∀ k : ℕ, Integrable (fun x => g x * (F k x * ψ x)) := by
    intro k
    have h1 : IntegrableOn (fun x => F k x * (g x * ψ x)) H :=
      ext_integrableOn_mul_bounded hIg (hFcont k).continuous (hFbdd k)
    have h2 : IntegrableOn (fun x => g x * (F k x * ψ x)) H :=
      h1.congr_fun (fun x _ => by ring) hHmeas
    exact h2.integrable_of_forall_notMem_eq_zero (fun x hx => by
      have h0 : F k x = 0 := hFzero k x (fun hc => hx ((hHmem x).2 hc))
      rw [h0]; ring)
  -- ## 边界项的界
  have hbddEx : ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ tsupport ψ → ‖ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1)‖ ≤ M2 := by
    by_cases hi : i = lastCoord (n := n)
    · obtain ⟨M, hM0, hM⟩ :=
        ext_abs_le_coord_of_eq_zero_on_hyperplane hψ hcψ (fun x hx => hψb hi x hx)
      obtain ⟨S, hS⟩ := ext_exists_bound_deriv_smoothTransition
      have hS0 : 0 ≤ S := le_trans (abs_nonneg _) (hS 0)
      refine ⟨M * S * 2, mul_nonneg (mul_nonneg hM0 hS0) (by norm_num), fun k x hx => ?_⟩
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hkey : |ψ x| * ((k : ℝ) * |deriv Real.smoothTransition
            ((k : ℝ) * x (lastCoord (n := n)) - 1)|) ≤ M * S * 2 := by
        set s : ℝ := (k : ℝ) * x (lastCoord (n := n)) - 1 with hs
        rcases lt_or_ge s 0 with hneg | hnonneg
        · rw [ext_deriv_smoothTransition_eq_zero_of_neg hneg, abs_zero, mul_zero, mul_zero]
          positivity
        rcases le_or_gt s 1 with hle | hgt
        · have hsabs : |s + 1| ≤ 2 := by
            rw [abs_le]; constructor <;> linarith
          have hkabs : (k : ℝ) * |x (lastCoord (n := n))| = |s + 1| := by
            have h1 : s + 1 = (k : ℝ) * x (lastCoord (n := n)) := by rw [hs]; ring
            rw [h1, abs_mul, abs_of_nonneg hk0]
          calc |ψ x| * ((k : ℝ) * |deriv Real.smoothTransition s|)
              ≤ (M * |x (lastCoord (n := n))|) * ((k : ℝ) * S) := by
                refine mul_le_mul (hM x) (mul_le_mul_of_nonneg_left (hS s) hk0)
                  (mul_nonneg hk0 (abs_nonneg _)) (mul_nonneg hM0 (abs_nonneg _))
            _ = M * S * ((k : ℝ) * |x (lastCoord (n := n))|) := by ring
            _ = M * S * |s + 1| := by rw [hkabs]
            _ ≤ M * S * 2 :=
                mul_le_mul_of_nonneg_left hsabs (mul_nonneg hM0 hS0)
        · rw [ext_deriv_smoothTransition_eq_zero_of_gt_one hgt, abs_zero, mul_zero, mul_zero]
          positivity
      have h1 : ‖ψ x * ((k : ℝ) * deriv Real.smoothTransition
            ((k : ℝ) * x (lastCoord (n := n)) - 1))‖
          = |ψ x| * ((k : ℝ) * |deriv Real.smoothTransition
              ((k : ℝ) * x (lastCoord (n := n)) - 1)|) := by
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hk0]
      rw [hFderiv k x, if_pos hi, h1]
      exact hkey
    · refine ⟨0, le_rfl, fun k x hx => ?_⟩
      simp [hFderiv k x, if_neg hi]
  obtain ⟨M2, hM20, hM2⟩ := hbddEx
  -- ## 边界项的可积性
  have hInt2 : ∀ k : ℕ, Integrable
      (fun x => u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1))) := by
    intro k
    have hcont : Continuous
        (fun x => ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1)) :=
      hψ.continuous.mul (continuous_fderiv_apply (hFcont k) _)
    have hb : ∀ x, ‖ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1)‖ ≤ M2 := by
      intro x
      by_cases hx : x ∈ tsupport ψ
      · exact hM2 k x hx
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, norm_zero]
        exact hM20
    have h1 : IntegrableOn
        (fun x => (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1)) * u x)
        (H ∩ tsupport ψ) :=
      ext_integrableOn_mul_bounded hIuB hcont hb
    have h2 : IntegrableOn
        (fun x => u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1)))
        (H ∩ tsupport ψ) :=
      h1.congr_fun (fun x _ => by ring) (hHmeas.inter hcψ.isClosed.measurableSet)
    have h3 : IntegrableOn
        (fun x => u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1))) H :=
      h2.of_forall_sdiff_eq_zero hHmeas (fun x hx => by
        have hx' : x ∉ tsupport ψ := fun hc => hx.2 ⟨hx.1, hc⟩
        simp [image_eq_zero_of_notMem_tsupport hx'])
    exact h3.integrable_of_forall_notMem_eq_zero (fun x hx => by
      rw [hFderivZero k x hx]; ring)
  -- ## 逐 `k` 的恒等式
  have hmain : ∀ k : ℕ,
      (∫ x, u x * (F k x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)))
        + (∫ x, u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1)))
      = -(∫ x, g x * (F k x * ψ x)) := by
    intro k
    have h1 := h (fun x => F k x * ψ x) ((hFcont k).mul hψ)
      (hcψ.mul_left (f := F k)) (hFsuppψ k)
    have h2 : (fun x => u x * (fderiv ℝ (fun y => F k y * ψ y) x)
          (EuclideanSpace.single i 1))
        = fun x => u x * (F k x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1))
          + u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1)) := by
      funext x
      rw [hFprod k x]
      ring
    have h3 : (fun x => g x * ((fun y => F k y * ψ y) x))
        = fun x => g x * (F k x * ψ x) := rfl
    rw [h2, h3] at h1
    rw [integral_add (hInt1 k) (hInt2 k)] at h1
    linarith
  -- ## 主项极限
  have hA : Filter.Tendsto
      (fun k : ℕ => ∫ x, u x * (F k x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)))
      Filter.atTop (𝓝 (∫ x in H, u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1))) := by
    set Φ : EuclideanSpace ℝ (Fin n) → ℝ :=
      H.indicator (fun x => u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) with hΦdef
    have hΦ : Integrable Φ := by
      rw [hΦdef, integrable_indicator_iff hHmeas]
      exact hIu
    have h0 := ext_tendsto_integral_smoothTransition_shift_mul (n := n) hΦ
    have hlim : (∫ x in {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))}, Φ x)
        = ∫ x in H, u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1) := by
      rw [hHle, ← integral_indicator hHmeas, ← integral_indicator hHmeas]
      congr 1
      funext x
      by_cases hx : x ∈ H
      · simp only [hΦdef, Set.indicator_of_mem hx]
      · simp only [hΦdef, Set.indicator_of_notMem hx]
    rw [← hlim]
    refine h0.congr' (Filter.Eventually.of_forall fun k => ?_)
    congr 1
    funext x
    by_cases hx : x ∈ H
    · simp only [hΦdef, Set.indicator_of_mem hx, hF]; ring
    · have h0 : F k x = 0 := hFzero k x (fun hc => hx ((hHmem x).2 hc))
      simp only [hΦdef, Set.indicator_of_notMem hx, h0]; ring
  -- ## 右端极限
  have hC' : Filter.Tendsto (fun k : ℕ => -(∫ x, g x * (F k x * ψ x)))
      Filter.atTop (𝓝 (-(∫ x in H, g x * ψ x))) := by
    set Φ : EuclideanSpace ℝ (Fin n) → ℝ := H.indicator (fun x => g x * ψ x) with hΦdef
    have hΦ : Integrable Φ := by
      rw [hΦdef, integrable_indicator_iff hHmeas]
      exact hIg
    have h0 := ext_tendsto_integral_smoothTransition_shift_mul (n := n) hΦ
    have hlim : (∫ x in {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))}, Φ x)
        = ∫ x in H, g x * ψ x := by
      rw [hHle, ← integral_indicator hHmeas, ← integral_indicator hHmeas]
      congr 1
      funext x
      by_cases hx : x ∈ H
      · simp only [hΦdef, Set.indicator_of_mem hx]
      · simp only [hΦdef, Set.indicator_of_notMem hx]
    have h1 : Filter.Tendsto (fun k : ℕ => ∫ x, g x * (F k x * ψ x))
        Filter.atTop (𝓝 (∫ x in H, g x * ψ x)) := by
      rw [← hlim]
      refine h0.congr' (Filter.Eventually.of_forall fun k => ?_)
      congr 1
      funext x
      by_cases hx : x ∈ H
      · simp only [hΦdef, Set.indicator_of_mem hx, hF]; ring
      · have h0 : F k x = 0 := hFzero k x (fun hc => hx ((hHmem x).2 hc))
        simp only [hΦdef, Set.indicator_of_notMem hx, h0]; ring
    exact h1.neg
  -- ## 边界项极限
  have hB : Filter.Tendsto
      (fun k : ℕ => ∫ x, u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1)))
      Filter.atTop (𝓝 0) := by
    set D : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x => M2 * ((H ∩ tsupport ψ).indicator (fun y => ‖u y‖) x) with hD
    have hDint : Integrable D := by
      have h0 : Integrable ((H ∩ tsupport ψ).indicator u) := by
        rw [integrable_indicator_iff (hHmeas.inter hcψ.isClosed.measurableSet)]
        exact hIuB
      have h1 : Integrable (fun x => ‖(H ∩ tsupport ψ).indicator u x‖) := h0.norm
      have h2 : Integrable ((H ∩ tsupport ψ).indicator (fun y => ‖u y‖)) :=
        h1.congr (Filter.Eventually.of_forall fun x => by
          by_cases hx : x ∈ H ∩ tsupport ψ <;> simp [Set.indicator, hx])
      have h3 := h2.const_mul M2
      rw [hD]
      simpa only [smul_eq_mul] using h3
    have hbddD : ∀ k : ℕ, ∀ᵐ x ∂volume,
        ‖u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1))‖ ≤ D x := by
      intro k
      filter_upwards with x
      by_cases hx : x ∈ H ∩ tsupport ψ
      · have hDx : D x = M2 * ‖u x‖ := by
          rw [hD]; simp only [Set.indicator_of_mem hx]
        have hb : ‖ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1)‖ ≤ M2 := hM2 k x hx.2
        rw [hDx, norm_mul]
        calc ‖u x‖ * ‖ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1)‖
            ≤ ‖u x‖ * M2 := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
          _ = M2 * ‖u x‖ := by ring
      · have hDx : D x = 0 := by
          rw [hD]; simp only [Set.indicator_of_notMem hx, mul_zero]
        rw [hDx, norm_le_zero_iff]
        rcases not_and_or.1 hx with hxH | hxψ
        · rw [hFderivZero k x hxH]; ring
        · simp [image_eq_zero_of_notMem_tsupport hxψ]
    have hlimD : ∀ᵐ x ∂volume, Filter.Tendsto
        (fun k : ℕ => u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1)))
        Filter.atTop (𝓝 0) := by
      filter_upwards with x
      by_cases hi : i = lastCoord (n := n)
      · by_cases hx0 : x (lastCoord (n := n)) = 0
        · have hψ0 : ψ x = 0 := hψb hi x hx0
          simp [hψ0]
        · have hev : ∀ᶠ k : ℕ in Filter.atTop,
              (fderiv ℝ (F k) x) (EuclideanSpace.single i 1) = 0 := by
            rcases lt_or_gt_of_ne hx0 with hneg | hpos
            · filter_upwards with k
              have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              have hz : deriv Real.smoothTransition
                  ((k : ℝ) * x (lastCoord (n := n)) - 1) = 0 :=
                ext_deriv_smoothTransition_eq_zero_of_neg
                  (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hk0 hneg.le])
              rw [hFderiv k x, if_pos hi, hz, mul_zero]
            · have hmul : Filter.Tendsto
                  (fun k : ℕ => (k : ℝ) * x (lastCoord (n := n))) Filter.atTop Filter.atTop := by
                simpa [mul_comm] using
                  (Filter.Tendsto.const_mul_atTop (f := fun k : ℕ => (k : ℝ)) hpos
                    tendsto_natCast_atTop_atTop)
              filter_upwards [hmul.eventually_gt_atTop 2] with k hk
              have hz : deriv Real.smoothTransition
                  ((k : ℝ) * x (lastCoord (n := n)) - 1) = 0 :=
                ext_deriv_smoothTransition_eq_zero_of_gt_one (by linarith)
              rw [hFderiv k x, if_pos hi, hz, mul_zero]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with k hk
          rw [hk]; ring
      · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k => ?_)
        show (0 : ℝ) = u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1))
        rw [hFderiv k x, if_neg hi]; ring
    have := tendsto_integral_of_dominated_convergence D
      (fun k => (hInt2 k).aestronglyMeasurable) hDint hbddD hlimD
    simpa using this
  -- ## 合并
  have hAB : Filter.Tendsto
      (fun k : ℕ => (∫ x, u x * (F k x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)))
        + (∫ x, u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1))))
      Filter.atTop
      (𝓝 ((∫ x in H, u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) + 0)) :=
    hA.add hB
  have hAB2 : Filter.Tendsto
      (fun k : ℕ => (∫ x, u x * (F k x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)))
        + (∫ x, u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1))))
      Filter.atTop (𝓝 (-(∫ x in H, g x * ψ x))) := by
    refine hC'.congr' (Filter.Eventually.of_forall fun k => ?_)
    exact (hmain k).symm
  have := tendsto_nhds_unique hAB hAB2
  linarith


/-! ## 10. 步 C：局部偶反射（`k = 1`）

拉平后的情形：`u` 在**开**半空间 `H = {0 < x_t}` 上有局部弱导数 `g i`（且 `u`、`g i` 属于
`L^p(H)`）。用关于界面 `{x_t = 0}` 的**法向反射** `R x = x − 2 x_t e_t`（= `extShear 1`）
作偶/奇延拓：

* `v y = if 0 ≤ y_t then u y else u (R y)`（偶延拓），
* `G i y = if 0 ≤ y_t then g i y else s_i · g i (R y)`，其中 `i = t` 时 `s_i = −1`、
  `i ≠ t` 时 `s_i = 1`（`i = t` 取奇、其余取偶）。

断言 `HasWeakDeriv v (G i) i`（从而 `MemWkpOn p 1 ℝⁿ v`，只要 `v`、`G i ∈ L^p`），且
`v = u` 于 `H`。

验证只用步 B：对试验函数 `φ`，令 `s = if i = t then −1 else 1`、
`Ψ = φ + s·(φ∘R)`。则

* `∂ᵢΨ x = ∂ᵢφ x + (∂ᵢφ)(R x)`（`i = t` 时 `∂ₜ(φ∘R) = −(∂ₜφ)∘R`，`i ≠ t` 时
  `∂ᵢ(φ∘R) = (∂ᵢφ)∘R`，两种情形都乘上 `s` 后统一），
* `∫ v ∂ᵢφ = ∫_H u ∂ᵢΨ`、`∫ G i φ = ∫_H g i Ψ`（把 `H0ᶜ` 上的积分用反射换元
  `∫_{x_t<0} F(R x) = ∫_{x_t>0} F` 搬回 `H`），
* `i = t` 时 `Ψ` 在界面 `{x_t = 0}` 上为零（`R = id` 于该超平面，`s = −1`）。

于是步 B 给出 `∫_H u ∂ᵢΨ = −∫_H g i Ψ`，即 `HasWeakDeriv v (G i) i`。 -/

/-- **`L^p(H)` 与紧支撑连续函数之积在开半空间 `H` 上可积**（`1 ≤ p`）。

支撑条件把问题化到 `H ∩ tsupport ψ`，它含于紧集
`tsupport ψ \ {x_t ≤ 0}`（故测度有限），于是在有限测度集上 `L^p ⊆ L^1`。 -/
theorem ext_integrableOn_mul_of_memLp_halfspace [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f p (volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    IntegrableOn (fun y => f y * ψ y)
      {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < x (lastCoord (n := n))} with hHdef
  have hHmeas : MeasurableSet H := by
    rw [hHdef]
    exact measurableSet_lt measurable_const (by fun_prop)
  haveI : IsFiniteMeasure (volume.restrict (H ∩ tsupport ψ)) :=
    ⟨by
      have h1 : volume (H ∩ tsupport ψ) ≤ volume (tsupport ψ) := measure_mono Set.inter_subset_right
      simpa using lt_of_le_of_lt h1 hc.isCompact.measure_lt_top⟩
  have h1 : MemLp f p (volume.restrict (H ∩ tsupport ψ)) :=
    MemLp.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl) hf
  have h2 : MemLp f 1 (volume.restrict (H ∩ tsupport ψ)) := h1.mono_exponent hp1
  have h3 : IntegrableOn f (H ∩ tsupport ψ) := memLp_one_iff_integrable.mp h2
  obtain ⟨M, hM0, hM⟩ := ext_exists_abs_bound_of_continuous hψ hc
  have h4 : IntegrableOn (fun y => ψ y * f y) (H ∩ tsupport ψ) :=
    ext_integrableOn_mul_bounded h3 hψ (C := M) (fun x => by
      rw [Real.norm_eq_abs]; exact hM x)
  have h5 : IntegrableOn (fun y => f y * ψ y) (H ∩ tsupport ψ) :=
    h4.congr_fun (fun y _ => mul_comm _ _) (hHmeas.inter hc.isClosed.measurableSet)
  refine h5.of_forall_sdiff_eq_zero hHmeas ?_
  intro x hx
  have hx' : x ∉ tsupport ψ := fun hc' => hx.2 ⟨hx.1, hc'⟩
  simp [image_eq_zero_of_notMem_tsupport hx']

/-- **L^p(ℝⁿ) 与紧支撑连续函数之积可积**（1 ≤ p）。 -/
theorem ext_integrable_mul_of_memLp_compact {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f p volume)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun y => f y * ψ y) := by
  classical
  haveI : IsFiniteMeasure (volume.restrict (tsupport ψ)) :=
    ⟨by simpa using hc.isCompact.measure_lt_top⟩
  have h1 : MemLp f p (volume.restrict (tsupport ψ)) :=
    MemLp.mono_measure Measure.restrict_le_self hf
  have h3 : IntegrableOn f (tsupport ψ) :=
    memLp_one_iff_integrable.mp (h1.mono_exponent hp1)
  obtain ⟨M, hM0, hM⟩ := ext_exists_abs_bound_of_continuous hψ hc
  have h4 : IntegrableOn (fun y => ψ y * f y) (tsupport ψ) :=
    ext_integrableOn_mul_bounded h3 hψ (C := M) (fun x => by
      rw [Real.norm_eq_abs]; exact hM x)
  have h5 : IntegrableOn (fun y => f y * ψ y) (tsupport ψ) :=
    h4.congr_fun (fun y _ => mul_comm _ _) hc.isClosed.measurableSet
  exact h5.integrable_of_forall_notMem_eq_zero (fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx])

/-- **反射下的半空间积分换元**（`∫_{x_t<0} F(R x) = ∫_{x_t>0} F`，`R = extShear 1`）。 -/
theorem ext_integral_comp_extShear_one [NeZero n] {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IntegrableOn F {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}) :
    ∫ x in {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0}, F (extShear (1 : ℝ) x)
      = ∫ x in {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}, F x := by
  have h := ext_integral_comp_extShear (n := n) (a := 1) one_pos (F := F) hF
  rwa [inv_one, one_mul] at h

/-- **偶/奇延拓的积分恒等式**：把 `H0 = {0 ≤ x_t}` 上的积分与 `H0ᶜ` 上的积分
（后者经反射 `R = extShear 1` 换元）合并成一个 `H = {0 < x_t}` 上的积分。

`f` 是被延拓的函数，`ψ` 是试验函数，`c` 是下支的系数；结论是
`∫ (if 0 ≤ y_t then f y else c · f (R y)) · ψ = ∫_H f · (ψ + c · ψ∘R)`。 -/
theorem ext_integral_piecewise_extShear [NeZero n]
    {f ψ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hI : Integrable (fun y => (if 0 ≤ y (lastCoord (n := n)) then f y
      else c * f (extShear (1 : ℝ) y)) * ψ y))
    (hI2 : IntegrableOn (fun y => f y * ψ y)
      {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))})
    (hI3 : IntegrableOn (fun y => f y * ψ (extShear (1 : ℝ) y))
      {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}) :
    ∫ y, (if 0 ≤ y (lastCoord (n := n)) then f y else c * f (extShear (1 : ℝ) y)) * ψ y
      = ∫ y in {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))},
          f y * (ψ y + c * ψ (extShear (1 : ℝ) y)) := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < x (lastCoord (n := n))} with hHdef
  set H0 : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ x (lastCoord (n := n))} with hH0def
  have hH0mem : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ H0 ↔ 0 ≤ x (lastCoord (n := n)) := by
    intro x; rw [hH0def]; exact Iff.rfl
  have hH0meas : MeasurableSet H0 := by
    rw [hH0def]
    exact measurableSet_le measurable_const (by fun_prop)
  have hH0c : H0ᶜ = {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0} := by
    rw [hH0def]
    ext x
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]
  have hHle : volume.restrict H0 = volume.restrict H := by
    rw [hHdef, hH0def]
    exact ext_restrict_le_lt
  -- 拆分
  have hsplit : ∫ y, (if 0 ≤ y (lastCoord (n := n)) then f y
        else c * f (extShear (1 : ℝ) y)) * ψ y
      = (∫ y in H0, f y * ψ y)
        + (∫ y in H0ᶜ, c * (f (extShear (1 : ℝ) y) * ψ y)) := by
    have h := integral_add_measure (μ := volume.restrict H0) (ν := volume.restrict H0ᶜ)
      (f := fun y => (if 0 ≤ y (lastCoord (n := n)) then f y
        else c * f (extShear (1 : ℝ) y)) * ψ y) hI.integrableOn hI.integrableOn
    rw [Measure.restrict_add_restrict_compl (μ := volume) hH0meas] at h
    rw [h]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hH0meas] with y hy
      have hy' : 0 ≤ y (lastCoord (n := n)) := (hH0mem y).1 hy
      show (if 0 ≤ y (lastCoord (n := n)) then f y else c * f (extShear (1 : ℝ) y)) * ψ y
        = f y * ψ y
      rw [if_pos hy']
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hH0meas.compl] with y hy
      have hy' : ¬ (0 ≤ y (lastCoord (n := n))) := fun hc => hy ((hH0mem y).2 hc)
      show (if 0 ≤ y (lastCoord (n := n)) then f y else c * f (extShear (1 : ℝ) y)) * ψ y
        = c * (f (extShear (1 : ℝ) y) * ψ y)
      rw [if_neg hy']
      ring
  -- 第二项换元
  have hsub : ∫ y in H0ᶜ, c * (f (extShear (1 : ℝ) y) * ψ y)
      = c * ∫ y in H, f y * ψ (extShear (1 : ℝ) y) := by
    rw [hH0c, integral_const_mul]
    congr 1
    have h := ext_integral_comp_extShear_one (n := n)
      (F := fun z => f z * ψ (extShear (1 : ℝ) z)) hI3
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards with y
    rw [show extShear (1 : ℝ) (extShear (1 : ℝ) y) = y from by
      simpa using extShear_extShear_inv (n := n) (a := 1) one_ne_zero y]
  -- 合并
  have hI3c : IntegrableOn (fun y => c * (f y * ψ (extShear (1 : ℝ) y))) H := by
    have h := hI3.const_mul c
    exact h
  have hcomb : ∫ y in H, f y * (ψ y + c * ψ (extShear (1 : ℝ) y))
      = (∫ y in H, f y * ψ y) + c * ∫ y in H, f y * ψ (extShear (1 : ℝ) y) := by
    have h1 : ∫ y in H, f y * (ψ y + c * ψ (extShear (1 : ℝ) y))
        = ∫ y in H, (f y * ψ y + c * (f y * ψ (extShear (1 : ℝ) y))) := by
      refine integral_congr_ae ?_
      filter_upwards with y
      ring
    rw [h1, integral_add hI2 hI3c, integral_const_mul]
  rw [hsplit, hsub, hHle, hcomb]

set_option maxHeartbeats 4000000 in
/-- **步 C：局部偶反射（`k = 1`）**。

设 `u` 在开半空间 `H = {0 < x_t}` 上有局部弱导数 `g i`（所有方向 `i`），且
`u, g i ∈ L^p(H)`（`1 ≤ p`）。则存在 `v`，使

* `v ∈ W^{1,p}(ℝⁿ)`（`MemWkpOn p 1 univ v`），
* `v = u` 于 `H`。

构造：`v y = if 0 ≤ y_t then u y else u (R y)`（偶延拓），候选导数
`G i y = if 0 ≤ y_t then g i y else s_i · g i (R y)`，`s_i = −1`（`i = t`）或 `1`。
验证用步 B：对称化试验函数 `Ψ = φ + s_i·(φ∘R)`。 -/
theorem ext_exists_halfspaceOn_reflection_memWkp [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u p (volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}))
    (hg : ∀ i, MemLp (g i) p
      (volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}))
    (hweak : ∀ i, extHasWeakDerivOn u (g i)
      {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} i) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, MemWkpOn p 1 Set.univ v ∧
      Set.EqOn v u {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < x (lastCoord (n := n))} with hHdef
  set H0 : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ x (lastCoord (n := n))} with hH0def
  have hH0mem : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ H0 ↔ 0 ≤ x (lastCoord (n := n)) := by
    intro x; rw [hH0def]; exact Iff.rfl
  have hHmeas : MeasurableSet H := by
    rw [hHdef]
    exact measurableSet_lt measurable_const (by fun_prop)
  have hH0meas : MeasurableSet H0 := by
    rw [hH0def]
    exact measurableSet_le measurable_const (by fun_prop)
  have hH0c : H0ᶜ = {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0} := by
    rw [hH0def]
    ext x
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]
  have hHle : volume.restrict H0 = volume.restrict H := by
    rw [hHdef, hH0def]
    exact ext_restrict_le_lt
  -- 反射 `R = extShear 1`
  have hRinv : ∀ x : EuclideanSpace ℝ (Fin n),
      extShear (1 : ℝ) (extShear (1 : ℝ) x) = x := fun x => by
    simpa using extShear_extShear_inv (n := n) (a := 1) one_ne_zero x
  have hRhyper : ∀ x : EuclideanSpace ℝ (Fin n),
      x (lastCoord (n := n)) = 0 → extShear (1 : ℝ) x = x := fun x hx =>
    extShear_eq_of_coord_zero (1 : ℝ) hx
  -- 反射对单向量 `eᵢ` 的作用（给出 `s_i`）
  have hS : ∀ i : Fin n, extShear (1 : ℝ) (EuclideanSpace.single i 1)
      = (if i = lastCoord (n := n) then (-1 : ℝ) else 1) • EuclideanSpace.single i 1 := by
    intro i
    by_cases hi : i = lastCoord (n := n)
    · subst hi
      rw [extShear_single_self, if_pos rfl]
    · rw [extShear_single_of_ne (1 : ℝ) hi, if_neg hi, one_smul]
  -- 延拓函数
  set v : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y => if 0 ≤ y (lastCoord (n := n)) then u y else u (extShear (1 : ℝ) y) with hvdef
  set G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i y =>
    if 0 ≤ y (lastCoord (n := n)) then g i y
    else (if i = lastCoord (n := n) then (-1 : ℝ) else 1) * g i (extShear (1 : ℝ) y)
    with hGdef
  -- `v ∈ L^p`
  have hvLp : MemLp v p volume := by
    have h1 : MemLp (H0.indicator u) p volume :=
      (memLp_indicator_iff_restrict hH0meas.nullMeasurableSet).2 (by rw [hHle]; exact hu)
    have h2 : MemLp (H0ᶜ.indicator (fun y => u (extShear (1 : ℝ) y))) p volume := by
      refine (memLp_indicator_iff_restrict hH0meas.nullMeasurableSet.compl).2 ?_
      rw [hH0c]
      exact ext_memLp_comp_extShear (n := n) (a := 1) one_pos hu
    have h3 : MemLp (fun y => H0.indicator u y
        + H0ᶜ.indicator (fun z => u (extShear (1 : ℝ) z)) y) p volume := h1.add h2
    refine MemLp.ae_eq (Filter.Eventually.of_forall fun y => ?_) h3
    by_cases hy : y ∈ H0
    · have hy' : 0 ≤ y (lastCoord (n := n)) := (hH0mem y).1 hy
      have hyn : y ∉ H0ᶜ := fun hc => hc hy
      show H0.indicator u y + H0ᶜ.indicator (fun z => u (extShear (1 : ℝ) z)) y = v y
      rw [Set.indicator_of_mem hy, Set.indicator_of_notMem hyn, add_zero]
      show u y = (if 0 ≤ y (lastCoord (n := n)) then u y else u (extShear (1 : ℝ) y))
      rw [if_pos hy']
    · have hy' : ¬ (0 ≤ y (lastCoord (n := n))) := fun hc => hy ((hH0mem y).2 hc)
      have hyn : y ∈ H0ᶜ := hy
      show H0.indicator u y + H0ᶜ.indicator (fun z => u (extShear (1 : ℝ) z)) y = v y
      rw [Set.indicator_of_notMem hy, Set.indicator_of_mem hyn, zero_add]
      show u (extShear (1 : ℝ) y)
        = (if 0 ≤ y (lastCoord (n := n)) then u y else u (extShear (1 : ℝ) y))
      rw [if_neg hy']
  -- `G i ∈ L^p`
  have hGLp : ∀ i, MemLp (G i) p volume := by
    intro i
    have h1 : MemLp (H0.indicator (g i)) p volume :=
      (memLp_indicator_iff_restrict hH0meas.nullMeasurableSet).2 (by rw [hHle]; exact hg i)
    have h2 : MemLp (H0ᶜ.indicator
        (fun y => (if i = lastCoord (n := n) then (-1 : ℝ) else 1)
          * g i (extShear (1 : ℝ) y))) p volume := by
      refine (memLp_indicator_iff_restrict hH0meas.nullMeasurableSet.compl).2 ?_
      rw [hH0c]
      exact (ext_memLp_comp_extShear (n := n) (a := 1) one_pos (hg i)).const_mul _
    have h3 : MemLp (fun y => H0.indicator (g i) y
        + H0ᶜ.indicator (fun z => (if i = lastCoord (n := n) then (-1 : ℝ) else 1)
          * g i (extShear (1 : ℝ) z)) y) p volume := h1.add h2
    refine MemLp.ae_eq (Filter.Eventually.of_forall fun y => ?_) h3
    by_cases hy : y ∈ H0
    · have hy' : 0 ≤ y (lastCoord (n := n)) := (hH0mem y).1 hy
      have hyn : y ∉ H0ᶜ := fun hc => hc hy
      show H0.indicator (g i) y + H0ᶜ.indicator (fun z =>
          (if i = lastCoord (n := n) then (-1 : ℝ) else 1) * g i (extShear (1 : ℝ) z)) y = G i y
      rw [Set.indicator_of_mem hy, Set.indicator_of_notMem hyn, add_zero]
      show g i y = (if 0 ≤ y (lastCoord (n := n)) then g i y
        else (if i = lastCoord (n := n) then (-1 : ℝ) else 1) * g i (extShear (1 : ℝ) y))
      rw [if_pos hy']
    · have hy' : ¬ (0 ≤ y (lastCoord (n := n))) := fun hc => hy ((hH0mem y).2 hc)
      have hyn : y ∈ H0ᶜ := hy
      show H0.indicator (g i) y + H0ᶜ.indicator (fun z =>
          (if i = lastCoord (n := n) then (-1 : ℝ) else 1) * g i (extShear (1 : ℝ) z)) y = G i y
      rw [Set.indicator_of_notMem hy, Set.indicator_of_mem hyn, zero_add]
      show (if i = lastCoord (n := n) then (-1 : ℝ) else 1) * g i (extShear (1 : ℝ) y)
        = (if 0 ≤ y (lastCoord (n := n)) then g i y
          else (if i = lastCoord (n := n) then (-1 : ℝ) else 1) * g i (extShear (1 : ℝ) y))
      rw [if_neg hy']
  -- `v` 与 `u` 在 `H` 上相等
  have hEqOn : Set.EqOn v u H := by
    intro y hy
    have hy' : (0 : ℝ) < y (lastCoord (n := n)) := hy
    show (if 0 ≤ y (lastCoord (n := n)) then u y else u (extShear (1 : ℝ) y)) = u y
    rw [if_pos hy'.le]
  -- 每个方向 `i` 的弱导数
  have hweak' : ∀ i, HasWeakDeriv v (G i) i := by
    intro i
    -- 系数 `c = s_i`
    set c : ℝ := if i = lastCoord (n := n) then (-1 : ℝ) else 1 with hcdef
    have hcc : c * c = 1 := by
      rw [hcdef]
      split <;> norm_num
    -- 对称化试验函数
    have hmain : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
        HasCompactSupport φ →
        ∫ y, v y * (fderiv ℝ φ y) (EuclideanSpace.single i 1) = -∫ y, G i y * φ y := by
      intro φ hφ hcφ
      -- 导数与支撑
      have hRderiv : ∀ x : EuclideanSpace ℝ (Fin n), HasFDerivAt
          (fun y => φ (extShear (1 : ℝ) y))
          ((fderiv ℝ φ (extShear (1 : ℝ) x)).comp (extShear (1 : ℝ))) x := by
        intro x
        have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => extShear (1 : ℝ) y)
            (extShear (1 : ℝ)) x := (extShear (1 : ℝ)).hasFDerivAt
        exact ((hφ.differentiable (by simp) (extShear (1 : ℝ) x)).hasFDerivAt).comp x h1
      have hD : ∀ x, (fderiv ℝ (fun y => φ (extShear (1 : ℝ) y)) x)
            (EuclideanSpace.single i 1)
          = c * (fderiv ℝ φ (extShear (1 : ℝ) x)) (EuclideanSpace.single i 1) := by
        intro x
        rw [(hRderiv x).fderiv]
        have hs : (extShear (1 : ℝ)) (EuclideanSpace.single i 1)
            = c • EuclideanSpace.single i 1 := by
          rw [hS i, hcdef]
        rw [ContinuousLinearMap.comp_apply, hs, ContinuousLinearMap.map_smul, smul_eq_mul]
      set Ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => φ y + c * φ (extShear (1 : ℝ) y)
        with hΨdef
      have hΨcd : ContDiff ℝ (↑(⊤ : ℕ∞)) Ψ := by
        rw [hΨdef]
        exact hφ.add (contDiff_const.mul (hφ.comp (extShear (1 : ℝ)).contDiff))
      have hΨc : HasCompactSupport Ψ := by
        rw [hΨdef]
        have h1 : HasCompactSupport (fun y => c * φ (extShear (1 : ℝ) y)) :=
          (ext_hasCompactSupport_comp_shear hcφ (a := 1) one_ne_zero).mul_left (f := fun _ => c)
        exact hcφ.add h1
      have hΨderiv : ∀ x, (fderiv ℝ Ψ x) (EuclideanSpace.single i 1)
          = (fderiv ℝ φ x) (EuclideanSpace.single i 1)
            + (fderiv ℝ φ (extShear (1 : ℝ) x)) (EuclideanSpace.single i 1) := by
        intro x
        have h1 : HasFDerivAt Ψ (fderiv ℝ φ x
            + c • ((fderiv ℝ φ (extShear (1 : ℝ) x)).comp (extShear (1 : ℝ)))) x := by
          have h2 : HasFDerivAt (fun y => φ y) (fderiv ℝ φ x) x :=
            (hφ.differentiable (by simp) x).hasFDerivAt
          have h3 : HasFDerivAt (fun y => c * φ (extShear (1 : ℝ) y))
              (c • ((fderiv ℝ φ (extShear (1 : ℝ) x)).comp (extShear (1 : ℝ)))) x :=
            (hRderiv x).const_mul c
          exact h2.add h3
        rw [h1.fderiv]
        have hs : (extShear (1 : ℝ)) (EuclideanSpace.single i 1)
            = c • EuclideanSpace.single i 1 := by
          rw [hS i, hcdef]
        have hcc' : c * (c * (fderiv ℝ φ (extShear (1 : ℝ) x)) (EuclideanSpace.single i 1))
            = (fderiv ℝ φ (extShear (1 : ℝ) x)) (EuclideanSpace.single i 1) := by
          rw [← mul_assoc, hcc, one_mul]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.comp_apply, hs, ContinuousLinearMap.map_smul, smul_eq_mul, hcc']
      have hΨb : i = lastCoord (n := n) → ∀ x, x (lastCoord (n := n)) = 0 → Ψ x = 0 := by
        intro hi x hx
        have hc1 : c = -1 := by rw [hcdef, if_pos hi]
        have hRx : extShear (1 : ℝ) x = x := hRhyper x hx
        rw [hΨdef]
        simp only [hRx, hc1]
        ring
      -- 可积性条件
      have hDφc : Continuous (fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) :=
        continuous_fderiv_apply hφ _
      have hDφs : HasCompactSupport (fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) :=
        hasCompactSupport_fderiv_apply hcφ _
      have hDRc : Continuous
          (fun y => (fderiv ℝ φ (extShear (1 : ℝ) y)) (EuclideanSpace.single i 1)) :=
        (continuous_fderiv_apply hφ _).comp (extShear (1 : ℝ)).continuous
      have hDRs : HasCompactSupport
          (fun y => (fderiv ℝ φ (extShear (1 : ℝ) y)) (EuclideanSpace.single i 1)) :=
        ext_hasCompactSupport_comp_shear hDφs (a := 1) one_ne_zero
      -- LHS 恒等式
      have hI2 := ext_integrableOn_mul_of_memLp_halfspace (n := n) hp1 hu hDφc hDφs
      have hI3 := ext_integrableOn_mul_of_memLp_halfspace (n := n) hp1 hu hDRc hDRs
      have hLHS : ∫ y, v y * (fderiv ℝ φ y) (EuclideanSpace.single i 1)
          = ∫ y in H, u y * ((fderiv ℝ φ y) (EuclideanSpace.single i 1)
            + (fderiv ℝ φ (extShear (1 : ℝ) y)) (EuclideanSpace.single i 1)) := by
        have hI : Integrable (fun y => (if 0 ≤ y (lastCoord (n := n)) then u y
            else (1 : ℝ) * u (extShear (1 : ℝ) y))
              * (fderiv ℝ φ y) (EuclideanSpace.single i 1)) := by
          have h0 : MemLp (fun y => if 0 ≤ y (lastCoord (n := n)) then u y
              else (1 : ℝ) * u (extShear (1 : ℝ) y)) p volume := by
            have hv1 : (fun y => if 0 ≤ y (lastCoord (n := n)) then u y
                else (1 : ℝ) * u (extShear (1 : ℝ) y)) = v := by
              rw [hvdef]
              funext y
              by_cases hy : 0 ≤ y (lastCoord (n := n)) <;> simp [hy]
            rw [hv1]
            exact hvLp
          exact ext_integrable_mul_of_memLp_compact (n := n) hp1 h0 hDφc hDφs
        have h := ext_integral_piecewise_extShear (n := n) (f := u)
          (ψ := fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) (c := 1) hI hI2 hI3
        simpa only [one_mul] using h
      -- RHS 恒等式
      have hIg2 := ext_integrableOn_mul_of_memLp_halfspace (n := n) hp1 (hg i) hφ.continuous hcφ
      have hIg3 : IntegrableOn (fun y => g i y * φ (extShear (1 : ℝ) y))
          {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} :=
        ext_integrableOn_mul_of_memLp_halfspace (n := n) hp1 (hg i)
          (hφ.continuous.comp (extShear (1 : ℝ)).continuous)
          (ext_hasCompactSupport_comp_shear hcφ (a := 1) one_ne_zero)
      have hRHS : ∫ y, G i y * φ y
          = ∫ y in H, g i y * Ψ y := by
        have hI : Integrable (fun y => (if 0 ≤ y (lastCoord (n := n)) then g i y
            else c * g i (extShear (1 : ℝ) y)) * φ y) := by
          have h0 : MemLp (fun y => if 0 ≤ y (lastCoord (n := n)) then g i y
              else c * g i (extShear (1 : ℝ) y)) p volume := by
            have hG1 : (fun y => if 0 ≤ y (lastCoord (n := n)) then g i y
                else c * g i (extShear (1 : ℝ) y)) = G i := by
              rw [hGdef, hcdef]
            rw [hG1]
            exact hGLp i
          exact ext_integrable_mul_of_memLp_compact (n := n) hp1 h0 hφ.continuous hcφ
        have h := ext_integral_piecewise_extShear (n := n) (f := g i) (ψ := φ) (c := c)
          hI hIg2 hIg3
        have hΨeq : ∀ y, Ψ y = φ y + c * φ (extShear (1 : ℝ) y) := fun y => by rw [hΨdef]
        refine h.trans ?_
        refine integral_congr_ae ?_
        filter_upwards with y
        rw [hΨeq y]
      -- 步 B
      have hIuB : IntegrableOn u (H ∩ tsupport Ψ) := by
        haveI : IsFiniteMeasure (volume.restrict (H ∩ tsupport Ψ)) :=
          ⟨by
            have h1 : volume (H ∩ tsupport Ψ) ≤ volume (tsupport Ψ) :=
              measure_mono Set.inter_subset_right
            simpa using lt_of_le_of_lt h1 hΨc.isCompact.measure_lt_top⟩
        have h1 : MemLp u p (volume.restrict (H ∩ tsupport Ψ)) :=
          MemLp.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl) hu
        exact memLp_one_iff_integrable.mp (h1.mono_exponent hp1)
      have hSB := ext_integral_halfspaceOn_eq_neg (n := n) (u := u) (g := g i) (i := i)
        (hweak i) hΨcd hΨc hΨb
        (ext_integrableOn_mul_of_memLp_halfspace (n := n) hp1 hu
          (continuous_fderiv_apply hΨcd _) (hasCompactSupport_fderiv_apply hΨc _))
        (ext_integrableOn_mul_of_memLp_halfspace (n := n) hp1 (hg i) hΨcd.continuous hΨc)
        hIuB
      have hstep : ∫ y in H, u y * ((fderiv ℝ φ y) (EuclideanSpace.single i 1)
            + (fderiv ℝ φ (extShear (1 : ℝ) y)) (EuclideanSpace.single i 1))
          = ∫ y in H, u y * (fderiv ℝ Ψ y) (EuclideanSpace.single i 1) := by
        refine integral_congr_ae ?_
        filter_upwards with x
        rw [hΨderiv x]
      rw [hLHS, hRHS, hstep, hSB]
    exact ⟨hvLp.locallyIntegrable hp1, (hGLp i).locallyIntegrable hp1, hmain⟩
  refine ⟨v, ?_, hEqOn⟩
  intro is his
  rcases is with _ | ⟨i, is'⟩
  · exact ⟨v, rfl, by simpa only [Measure.restrict_univ] using hvLp⟩
  · cases is' with
    | nil => exact ⟨G i, ⟨v, rfl, hweak' i⟩,
        by simpa only [Measure.restrict_univ] using hGLp i⟩
    | cons j js => exact absurd his (by simp)


/-! ## 11. 本文件的完成状态（步 B、C 已实现；步 D 的精确剩余）

**已完成（0 `sorry`）**：

* **步 B**：`ext_integral_halfspaceOn_eq_neg` —— 开半空间 `H = {0 < x_t}` 上的分部积分
  `∫_H u ∂ᵢψ = -∫_H g ψ`。截断取移位版 `η_k x = smoothTransition (k x_t − 1)`
  （`tsupport η_k ⊆ {x_t ≥ 1/(k+1)} ⊆ H`），主项极限用 §7 的
  `ext_tendsto_integral_smoothTransition_shift_mul`（作用于 `H.indicator (u·∂ᵢψ)`），
  边界项由 `ext_abs_le_coord_of_eq_zero_on_hyperplane` 与 `|x_t ∂ₜη_k| ≤ 2 sup|σ'|`
  控制收敛。可积性假设 `hIu`、`hIg`、`hIuB` 是显式的（`extHasWeakDerivOn` 不含可积性）。
  配套工具：`ext_integrableOn_mul_bounded`、`ext_integral_comp_extShear_one`、
  `ext_integral_piecewise_extShear`、`ext_integrableOn_mul_of_memLp_halfspace`、
  `ext_integrable_mul_of_memLp_compact`。
* **步 C**：`ext_exists_halfspaceOn_reflection_memWkp` —— `k = 1` 的局部偶反射。
  设 `u, g i ∈ L^p(H)`（`1 ≤ p`）且 `extHasWeakDerivOn u (g i) H i`（所有 `i`），则存在
  `v = if 0 ≤ y_t then u y else u (R y)`（`R = extShear 1`，`v = u` 于 `H`），
  使 `MemWkpOn p 1 Set.univ v`。候选导数 `G i y = if 0 ≤ y_t then g i y else s_i·g i (R y)`
  （`s_i = −1` 当 `i = t`、否则 `1`）。验证用步 B 与对称化试验函数
  `Ψ = φ + s_i·(φ∘R)`：`∂ᵢΨ = ∂ᵢφ + (∂ᵢφ)∘R`（`i = t` 时 `∂ₜ(φ∘R) = −(∂ₜφ)∘R`，
  乘上 `s_i` 后两种情形统一），且 `i = t` 时 `Ψ` 在界面 `{x_t = 0}` 上为零。
  `H0ᶜ` 上的积分经反射换元 `∫_{x_t<0} F(R x) = ∫_{x_t>0} F` 搬回 `H`。

**步 D（`ext_extension_exists_univ`，`k = 1` 存在性形式）的精确剩余**：全部是组装，
但**不是**直接调用，需要三块新工具：

1. **拉平片的目标侧 `W^{1,p}` 归属**：把 `u ∈ W^{1,p}(U)` 搬到目标侧，即对每个拉平卡
   `Ψ` 与紧支撑于 `V ⊆ Ψ.source` 的截断 `θ`，证明
   `(θ·u)∘Ψ.symm ∈ W^{1,p}(Ψ.target ∩ {0 < y_t})`（**局部**谓词
   `extHasWeakDerivOn` + `MemLp`）。弱导数恒等式用
   `Extension.ext_integral_comp_of_memWkp`（`Φ := Ψ.symm`、`W := U`）；
   `L^p` 用 `ext_eLpNorm_comp_le` 与 `Ψ '' (U ∩ V) = target ∩ {0 < y_t}`。
2. **拉回工具**（本文件尚缺）：`Φ` 双向 `C¹`、`v ∈ W^{1,p}(ℝⁿ)`、`θ ∈ C_c^∞`、
   `tsupport θ ⊆ Φ.source` 时 `θ·(v∘Φ) ∈ W^{1,p}(ℝⁿ)`。障碍是
   `ext_hasWeakDeriv_mul_comp_of_memWkp` 要求 `|det DΦ.symm| ≤ C` 于**整个** `Φ.target`
   且 `volume Φ.target < ⊤`，而一般拉平卡的目标无界。解决办法：把卡限制到
   `s := ⋃_{x ∈ tsupport θ} ball x (ε_x/2)`（`closedBall x ε_x ⊆ Φ.source`，由紧性取有限子覆盖），
   则 `closure s` 紧、`(Φ.restr s).target ⊆ Φ '' closure s` 有界，`det` 在其上连续故有界；
   再用 `ext_hasWeakDeriv_mul_comp_of_memWkp`（`W := univ`）。
3. **拼接**：`ext_exists_boundaryFlatteningCover_data` + `ext_exists_partitionOfUnity_compact`
   （覆盖 `closure U`，指标 `Option (Fin m)`，`none ↦ U`）+ 步 C + 第 1、2 条 +
   `ext_memWkpOn_truncation`（内部片）+ `ext_memWkpOn_sum` + 逐点 `EqOn`。
   注意 `extension_exists` 的**本体陈述**还要求 `wkpNormReal` 范数估计与任意 `k`，
   本文件只覆盖 `k = 1` 的存在性形式；若必须改本体，记
   `TODO(statement fixed): 限 k=1 与存在性形式`。 -/

open MeasureTheory
open scoped Topology ENNReal Pointwise


variable {n : ℕ}

/-! ## 12. 步 D：`k = 1` 扩张定理（存在性形式） -/

/-- 紧集上 `|det (fderiv Ψ ·)|` 有界（`Ψ` 在开集 `O ⊇ K` 上 `C¹`）。 -/
theorem ext_exists_det_fderiv_bound
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O) (hΨ : ContDiffOn ℝ 1 Ψ O)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K, |(fderiv ℝ Ψ y).det| ≤ M := by
  have hcont : ContinuousOn (fun y => fderiv ℝ Ψ y) O :=
    hΨ.continuousOn_fderiv_of_isOpen hO (by simp)
  have hcont2 : ContinuousOn (fun y => (fderiv ℝ Ψ y).det) O :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hcont
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hcont2.mono hKO)
  refine ⟨max M₀ 0, le_max_right _ _, fun y hy => ?_⟩
  have h1 : ‖(fderiv ℝ Ψ y).det‖ ≤ M₀ := hM₀ y hy
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (le_max_left _ _)

/-- 紧集上 `ENNReal.ofReal |det (fderiv Ψ.symm ·)|` 有界（有限值）。 -/
theorem ext_exists_det_fderiv_symm_bound
    (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΨsymm : ContDiffOn ℝ 1 (⇑Ψ.symm) Ψ.target)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKO : K ⊆ Ψ.target) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ y ∈ K,
      ENNReal.ofReal |(fderiv ℝ (⇑Ψ.symm) y).det| ≤ C := by
  have hcont : ContinuousOn (fun y => fderiv ℝ (⇑Ψ.symm) y) Ψ.target :=
    hΨsymm.continuousOn_fderiv_of_isOpen Ψ.open_target (by simp)
  have hcont2 : ContinuousOn (fun y => (fderiv ℝ (⇑Ψ.symm) y).det) Ψ.target :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hcont
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hcont2.mono hKO)
  refine ⟨ENNReal.ofReal (max M₀ 0), ENNReal.ofReal_ne_top, fun y hy => ?_⟩
  have h1 : ‖(fderiv ℝ (⇑Ψ.symm) y).det‖ ≤ M₀ := hM₀ y hy
  rw [Real.norm_eq_abs] at h1
  exact ENNReal.ofReal_le_ofReal (h1.trans (le_max_left _ _))

/-- `θ` 的支撑含于 `Ω` 时，`θ·w` 在 `Lᵖ(Ω)` 中的归属升级为全空间 `Lᵖ`。 -/
theorem ext_memLp_mul_of_memLp_restrict
    {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemLp w p (volume.restrict Ω))
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ Ω) :
    MemLp (fun x => θ x * w x) p volume := by
  have hwind : MemLp (Ω.indicator w) p volume := by
    rwa [memLp_indicator_iff_restrict hΩ.nullMeasurableSet]
  obtain ⟨M, hM0, hM⟩ := ext_exists_abs_bound_of_continuous hθ.continuous hθc
  have h1 : MemLp (fun x => θ x * (Ω.indicator w) x) p volume :=
    ext_memLp_mul_of_abs_le hM0 hwind hθ.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hM)
  refine MemLp.ae_eq (Filter.Eventually.of_forall (fun x => ?_)) h1
  by_cases hx : x ∈ Ω
  · rw [Set.indicator_of_mem hx]
  · have h0 : θ x = 0 := image_eq_zero_of_notMem_tsupport (fun hc => hx (hθs hc))
    simp only [h0, Set.indicator_of_notMem hx, zero_mul]

/-- **带内点的局部拉平覆盖**。

`∂U`（`U` 有界、`C¹` 边界）可被有限个开球 `V i` 覆盖，每个球配一张坐标卡 `Ψ i`：

* `V i ⊆ (Ψ i).source`，且存在紧集 `K i` 使 `V i ⊆ K i ⊆ (Ψ i).source`
  （给出行列式有界性与「留出余量」的自由度）；
* `Ψ i '' (U ∩ V i)` 落在上半空间 `{0 < y_t}` 中。

构造：对 `∂U` 的每点 `x` 取 `IsC1Boundary` 给的 `(V_x, Ψ_x)` 与 `r_x > 0`
使 `closedBall x (4 r_x) ⊆ V_x`。取球 `ball x r_x` 的有限子覆盖，令
`V i = ball x (r_x)`、卡为 `Ψ_x.restr (ball x (2 r_x))`、`K i = closedBall x (r_x)`。 -/
theorem ext_exists_boundaryFlatteningCover_local [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUb : Bornology.IsBounded U) (hC1 : IsC1Boundary U) :
    ∃ (m : ℕ) (Ψ : Fin m → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))) (V : Fin m → Set (EuclideanSpace ℝ (Fin n))),
      (∀ i, IsOpen (V i)) ∧ frontier U ⊆ ⋃ i, V i ∧
      (∀ i, V i ⊆ (Ψ i).source) ∧
      (∀ i, ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ V i ⊆ K ∧ K ⊆ (Ψ i).source) ∧
      (∀ i, ContDiffOn ℝ 1 (Ψ i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (Ψ i).source) ∧
      (∀ i, ContDiffOn ℝ 1 (Ψ i).symm (Ψ i).target) ∧
      (∀ i, Ψ i '' (U ∩ V i) ⊆ {y | y ∈ (Ψ i).target ∧ 0 < y (lastCoord (n := n))}) := by
  classical
  have hbdd : Bornology.IsBounded (frontier U) := hUb.closure.subset frontier_subset_closure
  have hcomp : IsCompact (frontier U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier hbdd
  have hsel : ∀ x : frontier U,
      ∃ (r : ℝ) (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))),
        0 < r ∧ Metric.closedBall (x : EuclideanSpace ℝ (Fin n)) (4 * r) ⊆ Ψ.source ∧
        ContDiffOn ℝ 1 (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) Ψ.source ∧
        ContDiffOn ℝ 1 (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) Ψ.target ∧
        Ψ '' (U ∩ Metric.ball (x : EuclideanSpace ℝ (Fin n)) r) ⊆
          {y | y ∈ Ψ.target ∧ 0 < y (lastCoord (n := n))} := by
    intro x
    obtain ⟨V, hVo, hxV, Ψ, hsub, hΨ, hΨs, hflat⟩ := hC1 x x.2
    obtain ⟨ε, hε0, hε⟩ := Metric.isOpen_iff.1 hVo (x : EuclideanSpace ℝ (Fin n)) hxV
    refine ⟨ε / 8, Ψ, by positivity, ?_, hΨ, hΨs, ?_⟩
    · have h4 : (4 : ℝ) * (ε / 8) = ε / 2 := by ring
      rw [h4]
      exact (Metric.closedBall_subset_ball (x := (x : EuclideanSpace ℝ (Fin n)))
        (by linarith)).trans (hε.trans hsub)
    · rintro y ⟨z, hz, rfl⟩
      have hzU : z ∈ U := hz.1
      have hzW : z ∈ Metric.ball (x : EuclideanSpace ℝ (Fin n)) (ε / 8) := hz.2
      have hzV : z ∈ V := hε (Metric.ball_subset_ball (by linarith) hzW)
      have h1 : Ψ z ∈ Ψ '' (U ∩ V) := ⟨z, ⟨hzU, hzV⟩, rfl⟩
      rw [hflat] at h1
      exact h1
  choose r Ψc hr0 hball hΨcd hΨscd hflat using hsel
  -- 有限子覆盖
  have hcov : frontier U ⊆ ⋃ x : frontier U,
      Metric.ball (x : EuclideanSpace ℝ (Fin n)) (r x) := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr0 ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover
    (fun x : frontier U => Metric.ball (x : EuclideanSpace ℝ (Fin n)) (r x))
    (fun x => Metric.isOpen_ball) hcov
  -- 重排到 `Fin t.card`
  set c : Fin t.card → EuclideanSpace ℝ (Fin n) :=
    fun i => ((Finset.equivFin t).symm i : frontier U) with hc
  set rg : Fin t.card → ℝ := fun i => r ((Finset.equivFin t).symm i) with hrg
  have hrg0 : ∀ i, 0 < rg i := fun i => hr0 _
  set chart : Fin t.card → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) :=
    fun i => (Ψc ((Finset.equivFin t).symm i)).restr (Metric.ball (c i) (2 * rg i)) with hchart
  set piece : Fin t.card → Set (EuclideanSpace ℝ (Fin n)) :=
    fun i => Metric.ball (c i) (rg i) with hpiece
  -- 各条性质
  have hsrc : ∀ i, (chart i).source = (Ψc ((Finset.equivFin t).symm i)).source ∩
      Metric.ball (c i) (2 * rg i) := by
    intro i
    rw [hchart, OpenPartialHomeomorph.restr_source' _ _ (Metric.isOpen_ball)]
  have htgt : ∀ i, (chart i).target = (Ψc ((Finset.equivFin t).symm i)).target ∩
      (Ψc ((Finset.equivFin t).symm i)).symm ⁻¹' Metric.ball (c i) (2 * rg i) := by
    intro i
    rw [hchart, OpenPartialHomeomorph.restr_toPartialEquiv' _ _ (Metric.isOpen_ball),
      PartialEquiv.restr_target]
    rfl
  have hcoe : ∀ i, ⇑(chart i) = ⇑(Ψc ((Finset.equivFin t).symm i)) := by
    intro i
    rw [hchart]
    exact OpenPartialHomeomorph.coe_restrOpen _ _
  have hcoes : ∀ i, ⇑(chart i).symm = ⇑(Ψc ((Finset.equivFin t).symm i)).symm := by
    intro i
    rw [hchart]
    exact OpenPartialHomeomorph.coe_restrOpen_symm _ _
  have hKsub : ∀ i, Metric.closedBall (c i) (rg i) ⊆ (chart i).source := by
    intro i a ha
    rw [hsrc i]
    have h4 : a ∈ Metric.closedBall (c i) (4 * rg i) :=
      Metric.closedBall_subset_closedBall (by linarith [hrg0 i]) ha
    exact ⟨(hball ((Finset.equivFin t).symm i)) h4,
      Metric.closedBall_subset_ball (x := c i) (ε₁ := rg i) (ε₂ := 2 * rg i)
        (by linarith [hrg0 i]) ha⟩
  refine ⟨t.card, chart, piece, fun i => Metric.isOpen_ball, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 覆盖
    intro x hx
    obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
    refine Set.mem_iUnion.2 ⟨Finset.equivFin t ⟨y, hyt⟩, ?_⟩
    have h1 : c (Finset.equivFin t ⟨y, hyt⟩) = (y : EuclideanSpace ℝ (Fin n)) := by
      simp only [hc, Equiv.symm_apply_apply]
    have h2 : rg (Finset.equivFin t ⟨y, hyt⟩) = r y := by
      simp only [hrg, Equiv.symm_apply_apply]
    simp only [hpiece]
    rw [h1, h2]
    exact hxy
  · -- `piece ⊆ chart.source`
    intro i a ha
    simp only [hpiece] at ha
    rw [hsrc i]
    have h2 : a ∈ Metric.ball (c i) (2 * rg i) :=
      Metric.ball_subset_ball (by linarith [hrg0 i]) ha
    exact ⟨(hball ((Finset.equivFin t).symm i))
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball
        (by linarith [hrg0 i]) ha)), h2⟩
  · -- 紧集夹心
    intro i
    exact ⟨Metric.closedBall (c i) (rg i), isCompact_closedBall _ _,
      Metric.ball_subset_closedBall, hKsub i⟩
  · -- 卡的 `C¹`
    intro i
    rw [hcoe i]
    exact (hΨcd ((Finset.equivFin t).symm i)).mono Set.inter_subset_left
  · -- 逆卡的 `C¹`
    intro i
    rw [hcoes i]
    refine (hΨscd ((Finset.equivFin t).symm i)).mono ?_
    rw [htgt i]
    exact Set.inter_subset_left
  · -- 像落在上半空间
    intro i
    rw [hchart, hcoe i]
    simp only [hpiece]
    rintro y ⟨z, hz, rfl⟩
    have hzU : z ∈ U := hz.1
    have hzW : z ∈ Metric.ball (c i) (rg i) := hz.2
    have hzV : z ∈ Metric.ball (c i) (2 * rg i) :=
      Metric.ball_subset_ball (by linarith [hrg0 i]) hzW
    have hzsrc : z ∈ (Ψc ((Finset.equivFin t).symm i)).source :=
      (hball ((Finset.equivFin t).symm i))
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball
          (by linarith [hrg0 i]) hzW))
    have h1 : Ψc ((Finset.equivFin t).symm i) z ∈
        Ψc ((Finset.equivFin t).symm i) ''
          (U ∩ Metric.ball (c i) (rg i)) := ⟨z, ⟨hzU, hzW⟩, rfl⟩
    have h2 := hflat ((Finset.equivFin t).symm i) h1
    refine ⟨?_, h2.2⟩
    rw [htgt i]
    refine ⟨h2.1, ?_⟩
    show (Ψc ((Finset.equivFin t).symm i)).symm
      (Ψc ((Finset.equivFin t).symm i) z) ∈ Metric.ball (c i) (2 * rg i)
    rw [OpenPartialHomeomorph.left_inv _ hzsrc]
    exact hzV

open MeasureTheory
open scoped Topology ENNReal Pointwise


variable {n : ℕ}

/-- **步 D-1：拉平片在目标侧的 `W^{1,p}` 归属**。

设 `u ∈ W^{1,p}(U)`、`V ⊆ Ψ.source` 是边界片（`V` 开，且存在紧集 `K` 使
`V ⊆ K ⊆ Ψ.source`）。令 `s := U ∩ V`、`Φ := (Ψ.restr s).symm`，则存在 `w, g` 使

* `w = u ∘ Ψ.symm`；
* `w ∈ L^p(Φ.source)`；
* `w` 在 `Φ.source` 上有局部弱导数 `g i`，且 `g i ∈ L^p(Φ.source)`。

弱导数恒等式由 `Extension.ext_integral_comp_of_memWkp` 给出（取 `W := U`，
`Φ.target = s ⊆ U` 使 `hWt` 成立）；`L^p` 归属由换元估计
`Extension.ext_eLpNorm_comp_le` 与行列式在紧集 `K` 上的有界性给出。 -/
theorem ext_halfspace_target_wkp [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 U u)
    (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V) (hVsub : V ⊆ Ψ.source)
    (hΨ : ContDiffOn ℝ 1 (⇑Ψ) Ψ.source)
    (hΨs : ContDiffOn ℝ 1 (⇑Ψ.symm) Ψ.target)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hVK : V ⊆ K) (hKO : K ⊆ Ψ.source) :
    ∃ (w : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      w = (fun y => u (Ψ.symm y)) ∧
      MemLp w p (volume.restrict ((Ψ.restr (U ∩ V)).target)) ∧
      (∀ i, extHasWeakDerivOn w (g i) ((Ψ.restr (U ∩ V)).target) i) ∧
      (∀ i, MemLp (g i) p (volume.restrict ((Ψ.restr (U ∩ V)).target))) := by
  classical
  set s : Set (EuclideanSpace ℝ (Fin n)) := U ∩ V with hsdef
  have hs_open : IsOpen s := hUo.inter hVo
  have mem_s : ∀ y, y ∈ s ↔ y ∈ U ∧ y ∈ V := by
    intro y
    rw [hsdef]
    exact Iff.rfl
  have hssub : s ⊆ Ψ.source := fun x hx => hVsub ((mem_s x).1 hx).2
  set Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    (Ψ.restr s).symm with hΦdef
  have hΦcoe : ⇑Φ = ⇑Ψ.symm := by
    rw [hΦdef]
    simp [OpenPartialHomeomorph.restr]
  have hΦcoes : ⇑Φ.symm = ⇑Ψ := by
    rw [hΦdef]
    simp [OpenPartialHomeomorph.restr]
  have hΦtgt : Φ.target = s := by
    rw [hΦdef, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.restr_source' Ψ s hs_open]
    exact Set.inter_eq_right.mpr hssub
  have hΦsrcEq : Φ.source = Ψ.target ∩ Ψ.symm ⁻¹' s := by
    rw [hΦdef, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.restr_toPartialEquiv' Ψ s hs_open, PartialEquiv.restr_target]
    rfl
  have hΦsrcT : Φ.source ⊆ Ψ.target := by
    rw [hΦsrcEq]
    exact Set.inter_subset_left
  -- `u` 的弱导数族
  have huLp : MemLp u p (volume.restrict U) := by
    obtain ⟨g0, hg0, h0⟩ := hu [] (by simp)
    rwa [show g0 = u from hg0] at h0
  have hderiv : ∀ i : Fin n, ∃ g, HasWeakDeriv u g i ∧ MemLp g p (volume.restrict U) := by
    intro i
    obtain ⟨g, hg, hgp⟩ := hu [i] (by simp)
    obtain ⟨h, hh, hk⟩ := hg
    rw [show h = u from hh] at hk
    exact ⟨g, hk, hgp⟩
  choose gv hgv hgvp using hderiv
  -- 行列式界
  obtain ⟨M, hM0, hM⟩ := ext_exists_det_fderiv_bound Ψ.open_source hΨ hK hKO
  have hCfun : ∀ y ∈ Φ.symm.source,
      ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ ENNReal.ofReal M := by
    intro y hy
    have hys : y ∈ s := by
      rw [← hΦtgt]
      rwa [OpenPartialHomeomorph.symm_source] at hy
    rw [hΦcoes]
    exact ENNReal.ofReal_le_ofReal (hM y (hVK ((mem_s y).1 hys).2))
  have hfinT : volume Φ.target ≠ ⊤ := by
    rw [hΦtgt]
    exact ne_of_lt (lt_of_le_of_lt (measure_mono (fun x hx => hVK ((mem_s x).1 hx).2))
      hK.measure_lt_top)
  have hdet : ∀ y ∈ Φ.symm.source, HasFDerivAt (⇑Φ.symm) (fderiv ℝ (⇑Φ.symm) y) y := by
    intro y hy
    have hys : y ∈ s := by
      rw [← hΦtgt]
      rwa [OpenPartialHomeomorph.symm_source] at hy
    rw [hΦcoes]
    exact ((hΨ.contDiffAt (Ψ.open_source.mem_nhds (hssub hys))).differentiableAt
      (by simp)).hasFDerivAt
  have hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source)
      (volume.restrict Φ.target) := ext_quasiMeasurePreserving_chart Φ hdet
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  have hCtop : ENNReal.ofReal M ≠ ⊤ := ENNReal.ofReal_ne_top
  have hCpow : ENNReal.ofReal M ^ (1 / p.toReal) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) hCtop
  -- ## 复合后的 `Lᵖ` 归属
  have hcompLp : ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
      MemLp v p (volume.restrict U) → MemLp (fun y => v (Φ y)) p (volume.restrict Φ.source) := by
    intro v hv
    have hv' : MemLp v p (volume.restrict Φ.target) := by
      rw [hΦtgt]
      exact MemLp.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl) hv
    have h1 : eLpNorm (fun y => v (Φ y)) p (volume.restrict Φ.source)
        ≤ ENNReal.ofReal M ^ (1 / p.toReal) * eLpNorm v p (volume.restrict Φ.target) :=
      ext_eLpNorm_comp_le Φ hqmp hdet hCfun hCtop hp0 hp hv'.aestronglyMeasurable
    exact memLp_iff.mpr (lt_of_le_of_lt h1 (ENNReal.mul_lt_top hCpow hv'))
  -- ## 乘子的有界性
  have hbdd : ∀ (i k : Fin n), ∃ Mk : ℝ, 0 ≤ Mk ∧
      ∀ y ∈ Φ.source, |(fderiv ℝ (⇑Φ) y) (EuclideanSpace.single i 1) k| ≤ Mk := by
    intro i k
    have hKimg : IsCompact (Ψ '' K) := hK.image_of_continuousOn (hΨ.continuousOn.mono hKO)
    have hKimgT : Ψ '' K ⊆ Ψ.target := by
      rw [← OpenPartialHomeomorph.image_source_eq_target]
      exact Set.image_mono hKO
    have hcont : ContinuousOn
        (fun y => (fderiv ℝ (⇑Ψ.symm) y) (EuclideanSpace.single i 1) k) Ψ.target :=
      ext_continuousOn_fderiv_coord Ψ.open_target hΨs i k
    obtain ⟨Mk, hMk⟩ := hKimg.exists_bound_of_continuousOn (hcont.mono hKimgT)
    refine ⟨max Mk 0, le_max_right _ _, fun y hy => ?_⟩
    have hys : y ∈ Ψ '' s := by
      rw [hΦsrcEq] at hy
      exact ⟨Ψ.symm y, hy.2, Ψ.right_inv hy.1⟩
    have hyK : y ∈ Ψ '' K :=
      Set.image_mono (fun x hx => hVK ((mem_s x).1 hx).2) hys
    rw [hΦcoe]
    calc ‖(fderiv ℝ (⇑Ψ.symm) y) (EuclideanSpace.single i 1) k‖ ≤ Mk := hMk y hyK
      _ ≤ max Mk 0 := le_max_left _ _
  -- ## 逐项 `Lᵖ`
  have htermLp : ∀ (i k : Fin n), MemLp
      (fun y => (fderiv ℝ (⇑Φ) y) (EuclideanSpace.single i 1) k * gv k (Φ y))
      p (volume.restrict Φ.source) := by
    intro i k
    obtain ⟨Mk, hMk0, hMk⟩ := hbdd i k
    have hψmeas : AEStronglyMeasurable
        (fun y => (fderiv ℝ (⇑Φ) y) (EuclideanSpace.single i 1) k)
        (volume.restrict Φ.source) := by
      have hcont : ContinuousOn
          (fun y => (fderiv ℝ (⇑Φ) y) (EuclideanSpace.single i 1) k) Φ.source := by
        rw [hΦcoe]
        exact (ext_continuousOn_fderiv_coord Ψ.open_target hΨs i k).mono hΦsrcT
      exact hcont.aestronglyMeasurable Φ.open_source.measurableSet
    have hgk : MemLp (fun y => gv k (Φ y)) p (volume.restrict Φ.source) :=
      hcompLp (gv k) (hgvp k)
    refine ext_memLp_mul_of_abs_le hMk0 hgk hψmeas ?_
    filter_upwards [ae_restrict_mem Φ.open_source.measurableSet] with y hy
    exact hMk y hy
  -- ## 组装
  refine ⟨fun y => u (Ψ.symm y), fun i y =>
    ∑ k, gv k (Ψ.symm y) * (fderiv ℝ (⇑Ψ.symm) y) (EuclideanSpace.single i 1) k,
    rfl, ?_, ?_, ?_⟩
  · -- `w ∈ L^p`
    have h1 : MemLp (fun y => u (Φ y)) p (volume.restrict Φ.source) := hcompLp u huLp
    refine MemLp.ae_eq (Filter.Eventually.of_forall (fun y => ?_)) h1
    rw [hΦcoe]
  · -- 局部弱导数
    intro i φ hφ hφc hφs
    have h : ∫ x, u (Φ x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
        = -∫ x, (∑ k, gv k (Φ x) * (fderiv ℝ (⇑Φ) x)
            (EuclideanSpace.single i 1) k) * φ x :=
      ext_integral_comp_of_memWkp (Ω := Φ.source) (W := U) Φ.open_source hUo Φ
      (le_refl _) (by rw [hΦcoe]; exact hΨs.mono hΦsrcT)
      (by rw [hΦcoes, hΦtgt]; exact hΨ.mono hssub)
      (by rw [OpenPartialHomeomorph.image_source_eq_target, hΦtgt]
          exact Set.inter_subset_left)
      (by rw [hΦtgt]; exact Set.inter_subset_left)
      hCfun hCtop hfinT hp1 hp huLp (fun k => ⟨u, rfl, hgv k⟩) hgvp hφ hφc hφs
    simpa only [hΦcoe] using h
  · -- 候选导数的 `L^p`
    intro i
    have hsum : MemLp
        (fun y => ∑ k : Fin n,
          (fderiv ℝ (⇑Φ) y) (EuclideanSpace.single i 1) k * gv k (Φ y))
        p (volume.restrict Φ.source) :=
      memLp_finsetSum Finset.univ (fun k _ => htermLp i k)
    refine MemLp.ae_eq (Filter.Eventually.of_forall (fun y => ?_)) hsum
    rw [hΦcoe]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

open MeasureTheory
open scoped Topology ENNReal Pointwise


variable {n : ℕ}

/-! ## 13. 步 D-2：沿拉平卡把 `W^{1,p}(ℝⁿ)` 拉回

这一节实现 §11 所列的**第 2 块**：`v ∈ W^{1,p}(ℝⁿ)`、`θ` 光滑紧支撑、
`tsupport θ ⊆ Φ.source` 时 `θ·(v∘Φ) ∈ W^{1,p}(ℝⁿ)`。

障碍是 `Extension.ext_memWkpOn_comp_of_memWkp` 要求 `|det DΦ.symm|` 在**整个**
`Φ.target` 上有界且 `volume Φ.target < ⊤`，而一般拉平卡的目标无界。解决办法是把卡
限制到 `W := thickening ε (tsupport θ)`（`ε` 由 `IsCompact.exists_cthickening_subset_open`
给出，使 `closure W ⊆ Φ.source`）：此时 `(Φ.restr W).target ⊆ Φ '' cthickening ε (tsupport θ)`
是紧集的像，行列式在其上连续故有界，体积有限。 -/

/-- **步 D-2：拉回工具**。

`v ∈ W^{1,p}(ℝⁿ)`、`Ψ` 是双向 `C¹` 的坐标卡、`θ` 光滑紧支撑且 `tsupport θ ⊆ V ⊆ Ψ.source`
（并设 `V` 被紧集 `K ⊆ Ψ.source` 夹住，用于行列式界），则 `θ·(v∘Ψ) ∈ W^{1,p}(ℝⁿ)`。 -/
theorem ext_memWkpOn_comp_restr [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : MemWkpOn p 1 Set.univ v)
    (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V) (hVsub : V ⊆ Ψ.source)
    (hΨ : ContDiffOn ℝ 1 (⇑Ψ) Ψ.source)
    (hΨs : ContDiffOn ℝ 1 (⇑Ψ.symm) Ψ.target)
    {K : Set (EuclideanSpace ℝ (Fin n))} (_hK : IsCompact K) (hVK : V ⊆ K)
    (hKO : K ⊆ Ψ.source)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ V) :
    MemWkpOn p 1 Set.univ (fun x => θ x * v (Ψ x)) := by
  classical
  have hsub : tsupport θ ⊆ Ψ.source := hθs.trans hVsub
  -- 留出余量的开邻域 `W`
  obtain ⟨ε, hε0, hε⟩ := hθc.isCompact.exists_cthickening_subset_open Ψ.open_source hsub
  set W : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening ε (tsupport θ) with hWdef
  have hWopen : IsOpen W := Metric.isOpen_thickening
  have hθW : tsupport θ ⊆ W := Metric.self_subset_thickening hε0 _
  have hWclos : closure W ⊆ Ψ.source :=
    (Metric.closure_thickening_subset_cthickening _ _).trans hε
  -- 紧核
  set Kd : Set (EuclideanSpace ℝ (Fin n)) :=
    Ψ '' Metric.cthickening ε (tsupport θ) with hKddef
  have hKdcpt : IsCompact (Metric.cthickening ε (tsupport θ)) := hθc.isCompact.cthickening
  have hKd : IsCompact Kd := hKdcpt.image_of_continuousOn (hΨ.continuousOn.mono hε)
  have hKdT : Kd ⊆ Ψ.target := by
    rw [← OpenPartialHomeomorph.image_source_eq_target]
    exact Set.image_mono hε
  -- 限制卡
  set Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    Ψ.restr W with hΦdef
  have hΦcoe : ⇑Φ = ⇑Ψ := by
    rw [hΦdef]
    simp [OpenPartialHomeomorph.restr]
  have hΦcoes : ⇑Φ.symm = ⇑Ψ.symm := by
    rw [hΦdef]
    simp [OpenPartialHomeomorph.restr]
  have hΦsrc : Φ.source = Ψ.source ∩ W := by
    rw [hΦdef, OpenPartialHomeomorph.restr_source' Ψ W hWopen]
  have hΦtgt : Φ.target = Ψ.target ∩ Ψ.symm ⁻¹' W := by
    rw [hΦdef, OpenPartialHomeomorph.restr_toPartialEquiv' Ψ W hWopen, PartialEquiv.restr_target]
    rfl
  have hΦtgtT : Φ.target ⊆ Ψ.target := by
    rw [hΦtgt]
    exact Set.inter_subset_left
  have hΦtgtK : Φ.target ⊆ Kd := by
    intro y hy
    rw [hΦtgt] at hy
    refine ⟨Ψ.symm y, ?_, Ψ.right_inv hy.1⟩
    exact (subset_closure.trans (Metric.closure_thickening_subset_cthickening _ _)) hy.2
  -- 行列式界
  obtain ⟨C, hCtop, hC⟩ := ext_exists_det_fderiv_symm_bound Ψ hΨs hKd hKdT
  have hCfun : ∀ y ∈ Φ.target ∩ Set.univ,
      ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C := by
    intro y hy
    rw [hΦcoes]
    exact hC y (hΦtgtK hy.1)
  have hfinT : volume (Φ.target ∩ Set.univ) ≠ ⊤ := by
    simpa using ne_of_lt (lt_of_le_of_lt (measure_mono hΦtgtK) hKd.measure_lt_top)
  -- 卡与逆卡的 `C¹`
  have hΦcd : ContDiffOn ℝ 1 (⇑Φ) Φ.source := by
    rw [hΦcoe, hΦsrc]
    exact hΨ.mono Set.inter_subset_left
  have hΦsymmcd : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target := by
    rw [hΦcoes, hΦtgt]
    exact hΨs.mono Set.inter_subset_left
  have hθsrc : tsupport θ ⊆ Φ.source ∩ Φ ⁻¹' Set.univ := by
    intro x hx
    refine ⟨?_, Set.mem_univ _⟩
    rw [hΦsrc]
    exact ⟨hsub hx, hθW hx⟩
  have hmain := ext_memWkpOn_comp_of_memWkp (n := n) (Ω := Set.univ) (Φ := Φ)
    isOpen_univ hΦcd hΦsymmcd hCfun hCtop hfinT hp1 hp hv hθ hθc hθsrc
  simpa only [hΦcoe] using hmain

end LeanProject.PDE
