import MathNote.PDE.Ch05.S02_WeakDeriv
import MathNote.PDE.Ch05.S02g_Properties
import MathNote.PDE.Approximation.Approximation
import MathNote.PDE.WeakDeriv.WeakDerivOn

/-!
# §2 环境 13 (4)：Leibniz 公式

对应 LaTeX：`contents/Chapter-05/section-02.tex:716-721`（陈述）与 `:771-805`（证明），
`\label{theorem:ch05-弱导数性质-4}`、`\label{align:ch05-leibniz}`：

> 若 `ζ ∈ C_c^∞(U)`，则 `ζu ∈ W^{k,p}(U)`，且
> `D^α(ζu) = ∑_{β ≤ α} C(α,β) D^βζ · D^{α-β}u`，
> 其中 `C(α,β) = α!/(β!(α-β)!)`。

## 载体

`W^{k,p}(U)` 用 `MemWkp p k U`（笔记载体：局部弱导数 + `L^p` 归属）。
右端的 `D^α u` 取 `wkpLocRep p k U u hu α`（环境 13 之前的代表元取法）。

右端的和用 `Approximation.lean` 的 `leib ζ V α`
（`leib ζ V α = ∑_{σ : Mask α} D^{subIdx α σ}ζ · V (subIdx α (cmask σ))`）。
`Mask α` 是 `α` 每一位上「把该次导数分配给 `ζ` 还是分配给 `u`」的布尔掩码；
同一个子多指标 `β = subIdx α σ` 恰被 `∏_j C(α_j, β_j) = C(α,β)` 个掩码给出，
故 `leib` 与笔记按 `β ≤ α` 求和（带二项式系数）的公式逐项相同。
（这正是 `Approximation.hasWeakDerivMulti_leib` 已用的写法。）

## 证明顺序（与笔记一致）

笔记的证明（第 771–805 行）分两段：

1. **`|α| = 1`**（第 771–780 行）：对 `φ ∈ C_c^∞(U)`，由经典 Leibniz 公式
   `D^α(ζφ) = ζ D^αφ + D^αζ · φ`，代入 `u` 的弱导数恒等式：
   `∫ ζu D^αφ = ∫ u D^α(ζφ) - ∫ u D^αζ φ = -∫ (ζD^αu + uD^αζ)φ`。
   这就是一般开集上的**局部乘积法则**（库中原来只有半空间版
   `ExtensionExists.extHasWeakDerivOn.mul_local_halfspace`），本文件先补成
   `extHasWeakDerivOn.mul`。
2. **归纳**（第 782–805 行）：设 `|α| = l+1`，写 `α = i :: β`（`|β| = l`），
   对 `leib ζ V β` 再用一次乘积法则（`extHasWeakDerivOn.mul`），
   并用组合恒等式 `C(β, σ-γ) + C(β, σ) = C(α, σ)`
   （在掩码语言中就是「按首位分配」的二分，`leib_cons` 已封装）得到 `|α|` 的情形。

第三步：`ζu ∈ W^{k,p}(U)` 还要求 `D^α(ζu) ∈ L^p(U)`；由 `D^αζ` 有界
（`C_c^∞` 的迭代导数连续且紧支撑）与 `D^{α-β}u ∈ L^p(U)` 得每一项 `∈ L^p`，
再对有限和封闭（`memLp_leib`）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 一般开集上的局部乘积法则 -/

/-- **局部弱导数乘光滑因子**（一般开集 `U`，对乘子只要求光滑）。

设 `w` 在 `U` 上有局部弱导数 `g`，`χ ∈ C^∞`（**不要求** `tsupport χ ⊆ U`）。则 `χ·w` 在
`U` 上有局部弱导数 `χ·g + (∂ᵢχ)·w`。

证明与笔记第 771–780 行完全一致：对支撑含于 `U` 的试验函数 `φ`，乘积 `χφ` 的支撑含于
`tsupport φ ⊆ U`（只需 `φ` 的支撑条件，不需要 `χ` 的），故它仍是落在 `U` 内的试验函数；
代入 `w` 的弱导数恒等式，再用经典 Leibniz 公式 `∂ᵢ(χφ) = χ ∂ᵢφ + ∂ᵢχ · φ` 与积分线性性。 -/
theorem extHasWeakDerivOn.mul_of_contDiff {U : Set (EuclideanSpace ℝ (Fin n))}
    {w g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : extHasWeakDerivOn w g U i) (hLIw : LocallyIntegrableOn w U)
    (hLIg : LocallyIntegrableOn g U)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) :
    extHasWeakDerivOn (fun x => χ x * w x)
      (fun x => χ x * g x + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x) U i := by
  classical
  intro φ hφ hφc hφs
  -- ## 乘积 `χφ` 是落进 `U` 的试验函数
  have hχφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => χ x * φ x) := hχ.mul hφ
  have hχφsub : tsupport (fun x => χ x * φ x) ⊆ tsupport φ :=
    ext_tsupport_mul_subset_right (A := χ) (ψ := φ)
  have hχφc : HasCompactSupport (fun x => χ x * φ x) :=
    hφc.isCompact.of_isClosed_subset (isClosed_tsupport _) hχφsub
  have hχφs : tsupport (fun x => χ x * φ x) ⊆ U := hχφsub.trans hφs
  have hmain := h (fun x => χ x * φ x) hχφcd hχφc hχφs
  -- ## 逐点乘积法则
  have hpt : ∀ z : EuclideanSpace ℝ (Fin n),
      (fderiv ℝ (fun x => χ x * φ x) z) (EuclideanSpace.single i 1)
        = χ z * (fderiv ℝ φ z) (EuclideanSpace.single i 1)
          + (fderiv ℝ χ z) (EuclideanSpace.single i 1) * φ z := by
    intro z
    rw [show (fun x => χ x * φ x)
      = ((χ : EuclideanSpace ℝ (Fin n) → ℝ)
        * (φ : EuclideanSpace ℝ (Fin n) → ℝ)) from rfl]
    rw [fderiv_mul (hχ.differentiable (by simp)).differentiableAt
      (hφ.differentiable (by simp)).differentiableAt]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  -- ## 可积性
  have hI_A : Integrable (fun x => w x * (fderiv ℝ (fun y => χ y * φ y) x)
      (EuclideanSpace.single i 1)) :=
    ext_integrable_mul_fderiv_of_locallyIntegrableOn hLIw hχφcd hχφc hχφs _
  have hdχ : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1)) :=
    ext_contDiff_fderiv_apply hχ _
  have hdχsub : tsupport (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1) * φ x) ⊆ U :=
    (ext_tsupport_mul_subset_right
      (A := fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1)) (ψ := φ)).trans hφs
  have hdχc : HasCompactSupport
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1) * φ x) :=
    hφc.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (ext_tsupport_mul_subset_right
        (A := fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1)) (ψ := φ))
  have hdχcd : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1) * φ x) := hdχ.mul hφ
  have hI_C : Integrable
      (fun x => w x * ((fderiv ℝ χ x) (EuclideanSpace.single i 1) * φ x)) :=
    ext_integrable_mul_of_locallyIntegrableOn hLIw hdχcd hdχc hdχsub
  have hI_B : Integrable
      (fun x => w x * (χ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))) := by
    have h1 : Integrable (fun x => w x * (fderiv ℝ (fun y => χ y * φ y) x)
        (EuclideanSpace.single i 1)
        - w x * ((fderiv ℝ χ x) (EuclideanSpace.single i 1) * φ x)) := hI_A.sub hI_C
    refine h1.congr (Filter.Eventually.of_forall (fun x => ?_))
    simp only [hpt x]
    ring
  have hI_E1 : Integrable
      (fun x => χ x * g x * φ x) := by
    have h1 : Integrable (fun x => g x * (χ x * φ x)) :=
      ext_integrable_mul_of_locallyIntegrableOn hLIg hχφcd hχφc hχφs
    exact h1.congr (Filter.Eventually.of_forall (fun x => by ring))
  have hI_E2 : Integrable
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x * φ x) := by
    refine hI_C.congr (Filter.Eventually.of_forall (fun x => ?_))
    ring
  -- ## 积分恒等式
  have hA : ∫ x, w x * (fderiv ℝ (fun x => χ x * φ x) x) (EuclideanSpace.single i 1)
      = -∫ x, g x * (χ x * φ x) := hmain
  have hAeq : ∫ x, w x * (fderiv ℝ (fun x => χ x * φ x) x) (EuclideanSpace.single i 1)
      = (∫ x, w x * (χ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)))
        + ∫ x, w x * ((fderiv ℝ χ x) (EuclideanSpace.single i 1) * φ x) := by
    rw [← integral_add hI_B hI_C]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by
      simp only [hpt x]; ring))
  have hE1eq : ∫ x, g x * (χ x * φ x) = ∫ x, χ x * g x * φ x :=
    integral_congr_ae (Filter.Eventually.of_forall (fun x => by ring))
  have hE2eq : ∫ x, w x * ((fderiv ℝ χ x) (EuclideanSpace.single i 1) * φ x)
      = ∫ x, (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x * φ x :=
    integral_congr_ae (Filter.Eventually.of_forall (fun x => by ring))
  have hsum : (∫ x, (χ x * g x + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x) * φ x)
      = (∫ x, χ x * g x * φ x)
        + (∫ x, (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x * φ x) := by
    rw [show (fun x => (χ x * g x + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x) * φ x)
        = (fun x => χ x * g x * φ x
          + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x * φ x) from by
      funext x; ring]
    exact integral_add hI_E1 hI_E2
  have hB : (∫ x, w x * (χ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)))
      = -((∫ x, χ x * g x * φ x)
        + (∫ x, (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x * φ x)) := by
    have h1 := hAeq
    rw [hA, hE1eq, hE2eq] at h1
    linarith
  calc ∫ x, (χ x * w x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x, w x * (χ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
        integral_congr_ae (Filter.Eventually.of_forall (fun x => by ring))
    _ = -((∫ x, χ x * g x * φ x)
          + (∫ x, (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x * φ x)) := hB
    _ = -∫ x, (χ x * g x + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x) * φ x := by
        rw [hsum]

/-- **局部弱导数乘光滑紧支撑因子**（一般开集 `U`）。

设 `w` 在 `U` 上有局部弱导数 `g`，`χ ∈ C^∞` 且 `tsupport χ ⊆ U`。则 `χ·w` 在 `U` 上
有局部弱导数 `χ·g + (∂ᵢχ)·w`。这是 `extHasWeakDerivOn.mul_of_contDiff` 的特例：
`tsupport χ ⊆ U` 那条假设实为多余（见上一条）。 -/
theorem extHasWeakDerivOn.mul {U : Set (EuclideanSpace ℝ (Fin n))}
    {w g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : extHasWeakDerivOn w g U i) (hLIw : LocallyIntegrableOn w U)
    (hLIg : LocallyIntegrableOn g U)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (_hχs : tsupport χ ⊆ U) :
    extHasWeakDerivOn (fun x => χ x * w x)
      (fun x => χ x * g x + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * w x) U i :=
  extHasWeakDerivOn.mul_of_contDiff h hLIw hLIg hχ

/-- 光滑紧支撑因子乘局部可积函数仍局部可积（在 `U` 上）。 -/
theorem ext_locallyIntegrableOn_mul_smooth {U : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hLI : LocallyIntegrableOn w U)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθs : tsupport θ ⊆ U) :
    LocallyIntegrableOn (fun x => θ x * w x) U :=
  (ext_locallyIntegrable_mul_of_locallyIntegrableOn hLI hθ hθs).locallyIntegrableOn U

/-! ## 2. 局部弱导数对有限和封闭 -/

/-- 局部可积函数对有限和封闭。 -/
theorem locallyIntegrableOn_finset_sum {ι : Type*} (s : Finset ι)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ k ∈ s, LocallyIntegrableOn (f k) U) :
    LocallyIntegrableOn (fun x => ∑ k ∈ s, f k x) U := by
  classical
  revert h
  refine Finset.induction ?_ ?_ s
  · intro _
    simpa using (locallyIntegrableOn_zero :
      LocallyIntegrableOn (0 : EuclideanSpace ℝ (Fin n) → ℝ) U)
  · intro a s ha ih h
    have heq : (fun x => ∑ k ∈ insert a s, f k x) = (f a + fun x => ∑ k ∈ s, f k x) := by
      funext x
      rw [Finset.sum_insert ha]
      rfl
    rw [heq]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- **局部弱导数对有限和封闭**（一般有限索引集）。

对 s = ∅ 直接验证零函数；对 insert 用 extHasWeakDerivOn.add。
两部分所需的局部可积性由 locallyIntegrableOn_finset_sum 提供。 -/
theorem extHasWeakDerivOn_finset_sum' {ι : Type*} (s : Finset ι)
    {U : Set (EuclideanSpace ℝ (Fin n))} {i : Fin n}
    {f g : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hLIu : ∀ k ∈ s, LocallyIntegrableOn (f k) U)
    (hLIg : ∀ k ∈ s, LocallyIntegrableOn (g k) U)
    (h : ∀ k ∈ s, extHasWeakDerivOn (f k) (g k) U i) :
    extHasWeakDerivOn (fun x => ∑ k ∈ s, f k x) (fun x => ∑ k ∈ s, g k x) U i := by
  classical
  revert hLIu hLIg h
  refine Finset.induction ?_ ?_ s
  · intro _ _ _
    intro φ hφ hc hs
    simp
  · intro a s ha ih hLIu hLIg h
    have hma : ∀ k, k ∈ s → k ∈ insert a s := fun k hk => Finset.mem_insert.mpr (Or.inr hk)
    have heq1 : (fun x => ∑ k ∈ insert a s, f k x)
        = (f a + fun x => ∑ k ∈ s, f k x) := by
      funext x; rw [Finset.sum_insert ha]; rfl
    have heq2 : (fun x => ∑ k ∈ insert a s, g k x)
        = (g a + fun x => ∑ k ∈ s, g k x) := by
      funext x; rw [Finset.sum_insert ha]; rfl
    rw [heq1, heq2]
    exact extHasWeakDerivOn.add (hLIu a (Finset.mem_insert_self a s))
      (locallyIntegrableOn_finset_sum s fun k hk => hLIu k (hma k hk))
      (hLIg a (Finset.mem_insert_self a s))
      (locallyIntegrableOn_finset_sum s fun k hk => hLIg k (hma k hk))
      (h a (Finset.mem_insert_self a s))
      (ih (fun k hk => hLIu k (hma k hk)) (fun k hk => hLIg k (hma k hk))
        fun k hk => h k (hma k hk))

/-- **单步 Leibniz（乘子有界版）**：乘子 `w` 只需光滑紧支撑，**不需要** `tsupport w ⊆ U`。

推理与 `extHasWeakDerivOn_leib_step` 逐句相同（逐项用乘积法则 `extHasWeakDerivOn.mul_of_contDiff`，
再对掩码求和）；区别只在局部可积性的来源：`V` 的各阶只需在 `Lᵖ(U)` 中（`1 ≤ p`），
乘子 `D^σw` 的全局界由 `ContDiff` + `HasCompactSupport` 给出。 -/
theorem extHasWeakDerivOn_leib_step_of_hasCompactSupport
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w)
    (hwc : HasCompactSupport w) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ∀ t, MemLp (V t) p (volume.restrict U)) {k : ℕ}
    (hk : ∀ (t : MultiIndex n) (i : Fin n), (i :: t).length ≤ k →
      extHasWeakDerivOn (V t) (V (i :: t)) U i)
    (i : Fin n) {is : MultiIndex n} (his : is.length + 1 ≤ k) :
    extHasWeakDerivOn (leib w V is) (leib w V (i :: is)) U i := by
  classical
  have hVLI : ∀ t : MultiIndex n, LocallyIntegrableOn (V t) U :=
    fun t => ext_locallyIntegrableOn_of_memLp (hV t) hp1
  have hLI : ∀ (β : MultiIndex n) (t : MultiIndex n),
      LocallyIntegrableOn (fun x => iterDeriv w β x * V t x) U := by
    intro β t
    obtain ⟨M, hM0, hM⟩ := ext_exists_abs_bound_of_continuous
      (contDiff_iterDeriv hw β).continuous (hasCompactSupport_iterDeriv hwc β)
    exact ext_locallyIntegrableOn_of_memLp
      (ext_memLp_mul_of_abs_le hM0 (hV t)
        (contDiff_iterDeriv hw β).continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall hM)) hp1
  rw [leib_cons]
  have hterm : ∀ σ : Mask is,
      extHasWeakDerivOn
        (fun x => iterDeriv w (subIdx is σ) x * V (subIdx is (cmask σ)) x)
        (fun x => iterDeriv w (i :: subIdx is σ) x * V (subIdx is (cmask σ)) x
          + iterDeriv w (subIdx is σ) x * V (i :: subIdx is (cmask σ)) x) U i := by
    intro σ
    have hstep : extHasWeakDerivOn (V (subIdx is (cmask σ)))
        (V (i :: subIdx is (cmask σ))) U i := by
      apply hk
      have hlen : (subIdx is (cmask σ)).length ≤ is.length := subIdx_length_le is _
      simp only [List.length_cons]
      omega
    have hmul := extHasWeakDerivOn.mul_of_contDiff (χ := iterDeriv w (subIdx is σ)) hstep
      (hVLI _) (hVLI _) (contDiff_iterDeriv hw _)
    have heq : (fun x => iterDeriv w (subIdx is σ) x * V (i :: subIdx is (cmask σ)) x
          + (fderiv ℝ (iterDeriv w (subIdx is σ)) x) (EuclideanSpace.single i 1)
            * V (subIdx is (cmask σ)) x)
        = (fun x => iterDeriv w (i :: subIdx is σ) x * V (subIdx is (cmask σ)) x
          + iterDeriv w (subIdx is σ) x * V (i :: subIdx is (cmask σ)) x) := by
      funext x
      rw [iterDeriv_cons]
      ring
    rwa [heq] at hmul
  have hLIu : ∀ σ ∈ (Finset.univ : Finset (Mask is)),
      LocallyIntegrableOn
        (fun x => iterDeriv w (subIdx is σ) x * V (subIdx is (cmask σ)) x) U :=
    fun σ _ => hLI _ _
  have hLIg : ∀ σ ∈ (Finset.univ : Finset (Mask is)),
      LocallyIntegrableOn
        (fun x => iterDeriv w (i :: subIdx is σ) x * V (subIdx is (cmask σ)) x
          + iterDeriv w (subIdx is σ) x * V (i :: subIdx is (cmask σ)) x) U :=
    fun σ _ => (hLI _ _).add (hLI _ _)
  exact extHasWeakDerivOn_finset_sum' Finset.univ hLIu hLIg (fun σ _ => hterm σ)

/-! ## 3. 单步 Leibniz：`D_i(leib ζ V β) = leib ζ V (i :: β)` -/

/-- **单步 Leibniz**（笔记第 782–796 行的递推步）：若 `V` 是 `u` 的一族局部弱导数
（`V (i :: t)` 是 `V t` 沿 `i` 的弱导数），则
`leib ζ V (i :: β)` 是 `leib ζ V β` 沿 `i` 的局部弱导数。

逐项用乘积法则 `extHasWeakDerivOn.mul`（`χ = D^σζ`），再对掩码求和
（`extHasWeakDerivOn_finset_sum'`）。`leib_cons` 已把「按 `β` 的掩码求和」写成
「按 `i :: β` 的掩码求和」，这正是笔记中组合恒等式
`C(β, σ-γ) + C(β, σ) = C(α, σ)` 的作用。 -/
theorem extHasWeakDerivOn_leib_step {U : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w)
    (hws : tsupport w ⊆ U)
    {V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ∀ t, LocallyIntegrableOn (V t) U) {k : ℕ}
    (hk : ∀ (t : MultiIndex n) (i : Fin n), (i :: t).length ≤ k →
      extHasWeakDerivOn (V t) (V (i :: t)) U i)
    (i : Fin n) {is : MultiIndex n} (his : is.length + 1 ≤ k) :
    extHasWeakDerivOn (leib w V is) (leib w V (i :: is)) U i := by
  classical
  rw [leib_cons]
  have hterm : ∀ σ : Mask is,
      extHasWeakDerivOn
        (fun x => iterDeriv w (subIdx is σ) x * V (subIdx is (cmask σ)) x)
        (fun x => iterDeriv w (i :: subIdx is σ) x * V (subIdx is (cmask σ)) x
          + iterDeriv w (subIdx is σ) x * V (i :: subIdx is (cmask σ)) x) U i := by
    intro σ
    have hstep : extHasWeakDerivOn (V (subIdx is (cmask σ)))
        (V (i :: subIdx is (cmask σ))) U i := by
      apply hk
      have hlen : (subIdx is (cmask σ)).length ≤ is.length := subIdx_length_le is _
      simp only [List.length_cons]
      omega
    have hmul := extHasWeakDerivOn.mul (χ := iterDeriv w (subIdx is σ)) hstep
      (hV _) (hV _) (contDiff_iterDeriv hw _) ((tsupport_iterDeriv_subset _).trans hws)
    have heq : (fun x => iterDeriv w (subIdx is σ) x * V (i :: subIdx is (cmask σ)) x
          + (fderiv ℝ (iterDeriv w (subIdx is σ)) x) (EuclideanSpace.single i 1)
            * V (subIdx is (cmask σ)) x)
        = (fun x => iterDeriv w (i :: subIdx is σ) x * V (subIdx is (cmask σ)) x
          + iterDeriv w (subIdx is σ) x * V (i :: subIdx is (cmask σ)) x) := by
      funext x
      rw [iterDeriv_cons]
      ring
    rwa [heq] at hmul
  have hLIu : ∀ σ ∈ (Finset.univ : Finset (Mask is)),
      LocallyIntegrableOn
        (fun x => iterDeriv w (subIdx is σ) x * V (subIdx is (cmask σ)) x) U :=
    fun σ _ => ext_locallyIntegrableOn_mul_smooth (hV _) (contDiff_iterDeriv hw _)
      ((tsupport_iterDeriv_subset _).trans hws)
  have hLIg : ∀ σ ∈ (Finset.univ : Finset (Mask is)),
      LocallyIntegrableOn
        (fun x => iterDeriv w (i :: subIdx is σ) x * V (subIdx is (cmask σ)) x
          + iterDeriv w (subIdx is σ) x * V (i :: subIdx is (cmask σ)) x) U := by
    intro σ _
    exact (ext_locallyIntegrableOn_mul_smooth (hV _) (contDiff_iterDeriv hw _)
      ((tsupport_iterDeriv_subset _).trans hws)).add
      (ext_locallyIntegrableOn_mul_smooth (hV _) (contDiff_iterDeriv hw _)
        ((tsupport_iterDeriv_subset _).trans hws))
  exact extHasWeakDerivOn_finset_sum' Finset.univ hLIu hLIg (fun σ _ => hterm σ)

/-! ## 4. 多指标 Leibniz（`extHasWeakDerivMultiOn` 形式） -/

/-- **多指标 Leibniz 法则**（笔记第 782–805 行的归纳）：若 `V [] = u` 且
`V (i :: t)` 是 `V t` 沿 `i` 的局部弱导数，则对一切 `|α| ≤ k`，
`leib ζ V α` 是 `ζu` 的 `α` 阶局部弱导数。

归纳与笔记一致：`[]` 时 `leib ζ V [] = ζ · V [] = ζu`；`i :: α` 时对 `α` 用归纳假设，
再用单步 Leibniz。 -/
theorem extHasWeakDerivMultiOn_leib {U : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w)
    (hws : tsupport w ⊆ U)
    {V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ∀ t, LocallyIntegrableOn (V t) U) {k : ℕ}
    (hk : ∀ (t : MultiIndex n) (i : Fin n), (i :: t).length ≤ k →
      extHasWeakDerivOn (V t) (V (i :: t)) U i)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hV0 : V [] = u) :
    ∀ is : MultiIndex n, is.length ≤ k →
      extHasWeakDerivMultiOn (fun x => w x * u x) is (leib w V is) U := by
  intro is
  induction is with
  | nil =>
      intro _
      have h : leib w V [] = fun x => w x * u x := by
        rw [leib_nil, hV0]
      rw [h]
      rfl
  | cons i is ih =>
      intro his
      have his' : is.length ≤ k := by
        simp only [List.length_cons] at his
        omega
      refine ⟨leib w V is, ih his', ?_⟩
      exact extHasWeakDerivOn_leib_step hw hws hV hk i (by
        simp only [List.length_cons] at his ⊢
        omega)

/-- **多指标 Leibniz（乘子有界版）**：乘子只需光滑紧支撑，不需要 `tsupport w ⊆ U`。 -/
theorem extHasWeakDerivMultiOn_leib_of_hasCompactSupport
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w)
    (hwc : HasCompactSupport w) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ∀ t, MemLp (V t) p (volume.restrict U)) {k : ℕ}
    (hk : ∀ (t : MultiIndex n) (i : Fin n), (i :: t).length ≤ k →
      extHasWeakDerivOn (V t) (V (i :: t)) U i)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hV0 : V [] = u) :
    ∀ is : MultiIndex n, is.length ≤ k →
      extHasWeakDerivMultiOn (fun x => w x * u x) is (leib w V is) U := by
  intro is
  induction is with
  | nil =>
      intro _
      have h : leib w V [] = fun x => w x * u x := by
        rw [leib_nil, hV0]
      rw [h]
      rfl
  | cons i is ih =>
      intro his
      have his' : is.length ≤ k := by
        simp only [List.length_cons] at his
        omega
      refine ⟨leib w V is, ih his', ?_⟩
      exact extHasWeakDerivOn_leib_step_of_hasCompactSupport hw hwc hp1 hV hk i (by
        simp only [List.length_cons] at his ⊢
        omega)

/-! ## 5. Leibniz 和的 `L^p` 归属 -/

/-- 有限和保持 `MemLp`。 -/
theorem memLp_finset_sum {ι : Type*} (s : Finset ι) {p : ℝ≥0∞}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ k ∈ s, MemLp (f k) p (volume.restrict U)) :
    MemLp (fun x => ∑ k ∈ s, f k x) p (volume.restrict U) := by
  classical
  revert hf
  refine Finset.induction ?_ ?_ s
  · intro _
    simpa using (MemLp.zero (p := p) (μ := volume.restrict U) :
      MemLp (0 : EuclideanSpace ℝ (Fin n) → ℝ) p (volume.restrict U))
  · intro a s ha ih hf
    have heq : (fun x => ∑ k ∈ insert a s, f k x) = (f a + fun x => ∑ k ∈ s, f k x) := by
      funext x
      rw [Finset.sum_insert ha]
      rfl
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

/-- **Leibniz 和属于 `L^p(U)`**：每一项 `D^βζ · D^{α-β}u` 中 `D^βζ` 光滑紧支撑
（从而有界），`D^{α-β}u ∈ L^p(U)`，故乘积 `∈ L^p(U)`；再对掩码求和。 -/
theorem memLp_leib {p : ℝ≥0∞} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζcd : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hζc : HasCompactSupport ζ) (hζs : tsupport ζ ⊆ U)
    {V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ∀ t, MemLp (V t) p (volume.restrict U)) (is : MultiIndex n) :
    MemLp (leib ζ V is) p (volume.restrict U) := by
  classical
  have hterm : ∀ σ : Mask is,
      MemLp (fun x => iterDeriv ζ (subIdx is σ) x * V (subIdx is (cmask σ)) x) p
        (volume.restrict U) := by
    intro σ
    have hA : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv ζ (subIdx is σ)) :=
      contDiff_iterDeriv hζcd _
    have hAc : HasCompactSupport (iterDeriv ζ (subIdx is σ)) :=
      hasCompactSupport_iterDeriv hζc _
    have hAs : tsupport (iterDeriv ζ (subIdx is σ)) ⊆ U :=
      (tsupport_iterDeriv_subset _).trans hζs
    exact (ext_memLp_mul_of_memLp_restrict hU (hV _) hA hAc hAs).restrict U
  have hsum : MemLp (fun x => ∑ σ : Mask is,
      iterDeriv ζ (subIdx is σ) x * V (subIdx is (cmask σ)) x) p (volume.restrict U) :=
    memLp_finset_sum Finset.univ (fun σ _ => hterm σ)
  unfold leib
  exact hsum

/-- **Leibniz 和属于 `L^p(U)`（乘子有界版）**：乘子只需光滑紧支撑。

每一项 `D^βζ · V γ` 中 `D^βζ` 连续紧支撑（从而全局有界），`V γ ∈ Lᵖ(U)`，
故乘积 `∈ L^p(U)`；再对掩码求和（`memLp_finset_sum`）。 -/
theorem memLp_leib_of_hasCompactSupport {p : ℝ≥0∞}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζcd : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hζc : HasCompactSupport ζ)
    {V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ∀ t, MemLp (V t) p (volume.restrict U)) (is : MultiIndex n) :
    MemLp (leib ζ V is) p (volume.restrict U) := by
  classical
  have hterm : ∀ σ : Mask is,
      MemLp (fun x => iterDeriv ζ (subIdx is σ) x * V (subIdx is (cmask σ)) x) p
        (volume.restrict U) := by
    intro σ
    obtain ⟨M, hM0, hM⟩ := ext_exists_abs_bound_of_continuous
      (contDiff_iterDeriv hζcd (subIdx is σ)).continuous
      (hasCompactSupport_iterDeriv hζc (subIdx is σ))
    exact ext_memLp_mul_of_abs_le hM0 (hV _)
      (contDiff_iterDeriv hζcd _).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hM)
  have hsum : MemLp (fun x => ∑ σ : Mask is,
      iterDeriv ζ (subIdx is σ) x * V (subIdx is (cmask σ)) x) p (volume.restrict U) :=
    memLp_finset_sum Finset.univ (fun σ _ => hterm σ)
  unfold leib
  exact hsum

/-! ## 6. 环境 13 (4)：Leibniz 公式与 `ζu ∈ W^{k,p}(U)` -/

/-- **`theorem:ch05-弱导数性质` (4)**（`section-02.tex:716-721`，
`\label{theorem:ch05-弱导数性质-4}`、`\label{align:ch05-leibniz}`）：

设 `U` 开、`1 ≤ p ≤ ∞`、`u ∈ W^{k,p}(U)`、`ζ ∈ C_c^∞(U)`。则
`ζu ∈ W^{k,p}(U)`，且对每个 `|α| ≤ k`，
`D^α(ζu) = ∑_{β≤α} C(α,β) D^βζ D^{α-β}u`
（右端在 Lean 中写成 `leib ζ V α`，`V t = D^t u` 的代表元；见文件头）。

结论中的两个分量分别对应笔记的「`ζu ∈ W^{k,p}(U)`」与「`D^α(ζu) = …`」：
`MemWkp` 给出归属，第二个分量给出弱导数恒等式（取定的代表元就是 `leib`），
第三个分量给出 `leib ∈ L^p(U)`（笔记「作为 `L^p` 中元素」的部分）。 -/
theorem weakDeriv_property_four {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hp : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp p k U u)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : MemTestFun U ζ) :
    MemWkp p k U (fun x => ζ x * u x) ∧
      (∀ α : MultiIndex n, α.length ≤ k →
        extHasWeakDerivMultiOn (fun x => ζ x * u x) α
          (leib ζ (fun t => wkpLocRep p k U u hu t) α) U) ∧
      (∀ α : MultiIndex n, α.length ≤ k →
        MemLp (leib ζ (fun t => wkpLocRep p k U u hu t) α) p (volume.restrict U)) := by
  classical
  obtain ⟨hζcd, hζc, hζs⟩ := hζ
  -- `D^t u` 的代表元族：局部可积与 `L^p` 归属
  have hVli : ∀ t : MultiIndex n,
      LocallyIntegrableOn (wkpLocRep p k U u hu t) U := by
    intro t
    by_cases ht : t.length ≤ k
    · exact wkpLocRep_locallyIntegrableOn hu hp ht
    · rw [wkpLocRep, dite_eq_right (by simpa using ht)]
      exact locallyIntegrableOn_zero
  have hVp : ∀ t : MultiIndex n,
      MemLp (wkpLocRep p k U u hu t) p (volume.restrict U) := by
    intro t
    by_cases ht : t.length ≤ k
    · exact wkpLocRep_memLp hu ht
    · rw [wkpLocRep, dite_eq_right (by simpa using ht)]
      exact MemLp.zero
  -- 单步弱导数
  have hstep : ∀ (t : MultiIndex n) (i : Fin n), (i :: t).length ≤ k →
      extHasWeakDerivOn (wkpLocRep p k U u hu t) (wkpLocRep p k U u hu (i :: t)) U i :=
    fun t i ht => wkpLocRep_step hu i ht
  -- 多指标弱导数恒等式
  have hderiv : ∀ α : MultiIndex n, α.length ≤ k →
      extHasWeakDerivMultiOn (fun x => ζ x * u x) α
        (leib ζ (fun t => wkpLocRep p k U u hu t) α) U :=
    extHasWeakDerivMultiOn_leib hζcd hζs hVli hstep (wkpLocRep_nil hu)
  -- `leib ∈ L^p(U)`
  have hLp : ∀ α : MultiIndex n, α.length ≤ k →
      MemLp (leib ζ (fun t => wkpLocRep p k U u hu t) α) p (volume.restrict U) :=
    fun α _ => memLp_leib hU.measurableSet hζcd hζc hζs hVp α
  -- `ζu` 局部可积
  have hLI : MemLloc U (fun x => ζ x * u x) :=
    (ext_locallyIntegrable_mul_of_locallyIntegrableOn hu.1 hζcd hζs).locallyIntegrableOn U
  refine ⟨⟨hLI, ?_⟩, hderiv, hLp⟩
  intro α hα
  exact ⟨leib ζ (fun t => wkpLocRep p k U u hu t) α, hderiv α hα, hLp α hα⟩

end LeanProject.PDE
