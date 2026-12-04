import MathNote.PDE.WeakDeriv.SobolevInftyLoc
import MathNote.PDE.Tools.LpComplete
import MathNote.PDE.WeakDeriv.Completeness

/-!
# 命题 5.6 (1)：局部 `W^{∞,p}(Ω)` 的完备性

对应 LaTeX：`Chapter-05/section-02.tex` 中 `proposition:ch05-Winftyp` 的 (1)，
`\label{proposition:ch05-Winftyp-1}`：`W^{∞,p}(U)` 是 Fréchet 空间。

`WeakDeriv/SobolevInftyLoc.lean` 已建立局部度量 `sobolevInftyDistLoc` 及其度量性质
（非负、`≤ 2`、对称、三角不等式、`d = 0 ⟹ a.e.` 相等）。本文件补齐**完备性**：

1. `sobolevInftyDistLoc_eq_zero_of_ae_eq`：`d = 0` 的**反方向**（a.e. 相等 ⟹ `d = 0`）；
2. `cauchy_of_cauchy_sobolevInftyDistLoc`：`d`-Cauchy ⟹ 各阶射流分量在 `L^p(Ω)` 中 Cauchy；
3. `exists_memLp_tendsto_eLpNorm_of_cauchy`（`Tools/LpComplete.lean`）：`L^p` 完备性，取极限；
4. `extHasWeakDerivOn.of_tendsto_eLpNorm`：局部弱导数在 `L^p(Ω)` 收敛下**封闭**；
5. `exists_extWkpJet_limit`：把极限函数打包成 `ExtWkpJet`；
6. `exists_tendsto_sobolevInftyDistLoc`：完备性主定理；
7. `tendsto_sobolevInftyDistLoc_iff`：`d` 收敛 ⟺ 各阶半范数收敛。

## 与全局版的对应

`WeakDeriv/SobolevInfty.lean` 对**全局**弱导数证明了同样的度量性质与
`tendsto_sobolevInftyDist_iff`。本文件把其中的 `MemWkpOn` 换成 `extMemWkpOnLoc`、
`wkpENorm` 换成射流半范数 `wkpENormLocJet`，并把「弱导数在 `L^p` 极限下封闭」
从全空间搬到 `volume.restrict Ω` 上（用 `eLpNorm` 形式的 Hölder 不等式）。
-/

set_option linter.style.haveILetI false

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 局部弱导数在 `L^p(Ω)` 收敛下封闭 -/

/-- **`L^p(Ω)` 收敛蕴含积分收敛（与有界试验函数的配对）**：若 `f m → F` 于
`L^p(volume.restrict Ω)`，`ψ` 光滑紧支撑，则 `∫_Ω f m · ψ → ∫_Ω F · ψ`。

证明用 `eLpNorm` 形式的 Hölder 不等式
`eLpNorm (φ · ψ) 1 μ ≤ eLpNorm φ p μ · eLpNorm ψ q μ`（`q = conjExponent p`），
其中 `ψ` 紧支撑有界故属于一切 `L^q`（`memLp_of_bounded_of_hasCompactSupport`）。
对 `p = 1`、`p = ∞` 同样适用（`conjExponent 1 = ∞`、`conjExponent ∞ = 1`）。 -/
theorem tendsto_integral_mul_of_tendsto_eLpNorm {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {F ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ m, MemLp (f m) p (volume.restrict Ω)) (hF : MemLp F p (volume.restrict Ω))
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hcψ : HasCompactSupport ψ)
    (hconv : Tendsto (fun m => eLpNorm (f m - F) p (volume.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, f m x * ψ x ∂(volume.restrict Ω))
      atTop (𝓝 (∫ x, F x * ψ x ∂(volume.restrict Ω))) := by
  classical
  haveI : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨C, hC⟩ := HasCompactSupport.exists_bound_of_continuous hcψ hψ.continuous
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  -- `ψ` 属于共轭指数对应的 `L^q`
  have hψ_mem : MemLp ψ (ENNReal.conjExponent p) (volume.restrict Ω) :=
    (memLp_of_bounded_of_hasCompactSupport hC0 hψ.continuous.aestronglyMeasurable hC hcψ).mono_measure
      Measure.restrict_le_self
  have hψ_top : eLpNorm ψ (ENNReal.conjExponent p) (volume.restrict Ω) ≠ ⊤ :=
    hψ_mem.eLpNorm_lt_top.ne
  -- 逐项 Hölder 界
  have hbound : ∀ m, ‖∫ x, (f m - F) x * ψ x ∂(volume.restrict Ω)‖ ≤
      (eLpNorm (f m - F) p (volume.restrict Ω)).toReal *
        (eLpNorm ψ (ENNReal.conjExponent p) (volume.restrict Ω)).toReal := by
    intro m
    have hφ_mem : MemLp (f m - F) p (volume.restrict Ω) := (hf m).sub hF
    have hφ_top : eLpNorm (f m - F) p (volume.restrict Ω) ≠ ⊤ := hφ_mem.eLpNorm_lt_top.ne
    have hmeas : AEStronglyMeasurable (fun x => (f m - F) x * ψ x) (volume.restrict Ω) :=
      hφ_mem.aestronglyMeasurable.mul hψ.continuous.aestronglyMeasurable
    have h2 : ∫ x, ‖(f m - F) x * ψ x‖ ∂(volume.restrict Ω)
        = (eLpNorm (fun x => (f m - F) x * ψ x) 1 (volume.restrict Ω)).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => ‖(f m - F) x * ψ x‖)
        (by filter_upwards with x; exact norm_nonneg _) hmeas.norm,
        eLpNorm_one_eq_lintegral_eNorm hmeas]
      simp only [ofReal_norm]
    have h3 : eLpNorm (fun x => (f m - F) x * ψ x) 1 (volume.restrict Ω) ≤
        eLpNorm (f m - F) p (volume.restrict Ω) *
          eLpNorm ψ (ENNReal.conjExponent p) (volume.restrict Ω) := by
      have h := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := ENNReal.conjExponent p) (r := 1)
        (f := ψ) (φ := f m - F) hφ_mem.aestronglyMeasurable
        hψ.continuous.aestronglyMeasurable
      have hEq : eLpNorm ((f m - F) • ψ) 1 (volume.restrict Ω) =
          eLpNorm (fun x => (f m - F) x * ψ x) 1 (volume.restrict Ω) := by
        congr 1
      rwa [hEq] at h
    calc ‖∫ x, (f m - F) x * ψ x ∂(volume.restrict Ω)‖
        ≤ ∫ x, ‖(f m - F) x * ψ x‖ ∂(volume.restrict Ω) := norm_integral_le_integral_norm _
      _ = (eLpNorm (fun x => (f m - F) x * ψ x) 1 (volume.restrict Ω)).toReal := h2
      _ ≤ (eLpNorm (f m - F) p (volume.restrict Ω)).toReal *
            (eLpNorm ψ (ENNReal.conjExponent p) (volume.restrict Ω)).toReal := by
          rw [← ENNReal.toReal_mul]
          exact ENNReal.toReal_mono (ENNReal.mul_ne_top hφ_top hψ_top) h3
  -- 右端趋于 `0`
  have hψt : Tendsto (fun m => (eLpNorm (f m - F) p (volume.restrict Ω)).toReal *
      (eLpNorm ψ (ENNReal.conjExponent p) (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
    have hfin : ∀ m, eLpNorm (f m - F) p (volume.restrict Ω) ≠ ⊤ :=
      fun m => ((hf m).sub hF).eLpNorm_lt_top.ne
    have h0 : Tendsto (fun m => (eLpNorm (f m - F) p (volume.restrict Ω)).toReal) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal_zero_iff hfin).mpr hconv
    have h2 := h0.mul_const (eLpNorm ψ (ENNReal.conjExponent p) (volume.restrict Ω)).toReal
    simpa using h2
  have hzero : Tendsto (fun m => ∫ x, (f m - F) x * ψ x ∂(volume.restrict Ω)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa using squeeze_zero (fun m => norm_nonneg _) hbound hψt
  -- 拆出 `∫ f m ψ = ∫ F ψ + ∫ (f m - F) ψ`
  have hF_int : Integrable (fun x => F x * ψ x) (volume.restrict Ω) :=
    memLp_one_iff_integrable.mp (MemLp.fun_mul hF hψ_mem)
  have hInt : ∀ m, Integrable (fun x => (f m - F) x * ψ x) (volume.restrict Ω) :=
    fun m => memLp_one_iff_integrable.mp (MemLp.fun_mul ((hf m).sub hF) hψ_mem)
  have hsplit : ∀ m, ∫ x, f m x * ψ x ∂(volume.restrict Ω) =
      ∫ x, F x * ψ x ∂(volume.restrict Ω) +
        ∫ x, (f m - F) x * ψ x ∂(volume.restrict Ω) := by
    intro m
    rw [← integral_add hF_int (hInt m)]
    refine integral_congr_ae ?_
    filter_upwards with x
    simp only [Pi.sub_apply]
    ring
  have hfun : (fun m => ∫ x, f m x * ψ x ∂(volume.restrict Ω))
      = fun m => ∫ x, F x * ψ x ∂(volume.restrict Ω) +
          ∫ x, (f m - F) x * ψ x ∂(volume.restrict Ω) := funext hsplit
  rw [hfun]
  have hconst : Tendsto (fun _ : ℕ => ∫ x, F x * ψ x ∂(volume.restrict Ω)) atTop
      (𝓝 (∫ x, F x * ψ x ∂(volume.restrict Ω))) := tendsto_const_nhds
  simpa only [add_zero] using hconst.add hzero

/-- **局部弱导数在 `L^p(Ω)` 收敛下封闭**：若 `f m → F`、`g m → G` 于
`L^p(volume.restrict Ω)`，且 `g m` 是 `f m` 沿 `i` 方向在开集 `Ω` 上的局部弱导数，
则 `G` 是 `F` 的局部弱导数。

证明：对试验函数 `ψ`（`tsupport ψ ⊆ Ω`），把 `h m` 的恒等式
`∫_Ω f m ∂ᵢψ = -∫_Ω g m ψ` 取极限。两端的积分收敛由
`tendsto_integral_mul_of_tendsto_eLpNorm` 给出；由于 `ψ`、`∂ᵢψ` 在 `Ω` 外为零，
`volume.restrict Ω` 上的积分与全空间积分一致。 -/
theorem extHasWeakDerivOn.of_tendsto_eLpNorm {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {i : Fin n}
    {f g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ m, extHasWeakDerivOn (f m) (g m) Ω i)
    (hf : ∀ m, MemLp (f m) p (volume.restrict Ω))
    (hg : ∀ m, MemLp (g m) p (volume.restrict Ω))
    (hF : MemLp F p (volume.restrict Ω)) (hG : MemLp G p (volume.restrict Ω))
    (hf_tendsto : Tendsto (fun m => eLpNorm (f m - F) p (volume.restrict Ω)) atTop (𝓝 0))
    (hg_tendsto : Tendsto (fun m => eLpNorm (g m - G) p (volume.restrict Ω)) atTop (𝓝 0)) :
    extHasWeakDerivOn F G Ω i := by
  intro ψ hψ hcψ hsub
  have hψd : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
    ext_contDiff_fderiv_apply hψ _
  have hcψd : HasCompactSupport
      (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
    hasCompactSupport_fderiv_apply hcψ _
  have hsubd : tsupport (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hsub
  have hzero_d : ∀ x ∉ Ω, (fderiv ℝ ψ x) (EuclideanSpace.single i 1) = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport
      (f := fun y => (fderiv ℝ ψ y) (EuclideanSpace.single i 1)) (fun hc => hx (hsubd hc))
  have hzero_ψ : ∀ x ∉ Ω, ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hc => hx (hsub hc))
  -- `volume.restrict Ω` 上的恒等式
  have hEq : ∀ m, ∫ x, f m x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1) ∂(volume.restrict Ω)
      = -∫ x, g m x * ψ x ∂(volume.restrict Ω) := by
    intro m
    have hgl := h m ψ hψ hcψ hsub
    have e1 : ∫ x, f m x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1) ∂(volume.restrict Ω)
        = ∫ x, f m x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := fun x => f m x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1))
        (fun x hx => by rw [hzero_d x hx, mul_zero])
    have e2 : ∫ x, g m x * ψ x ∂(volume.restrict Ω) = ∫ x, g m x * ψ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := fun x => g m x * ψ x)
        (fun x hx => by rw [hzero_ψ x hx, mul_zero])
    rw [e1, e2, hgl]
  -- 两端取极限
  have hf_conv := tendsto_integral_mul_of_tendsto_eLpNorm hp hf hF hψd hcψd hf_tendsto
  have hg_conv := tendsto_integral_mul_of_tendsto_eLpNorm hp hg hG hψ hcψ hg_tendsto
  have h2 : Tendsto (fun m => -∫ x, g m x * ψ x ∂(volume.restrict Ω))
      atTop (𝓝 (-∫ x, G x * ψ x ∂(volume.restrict Ω))) := hg_conv.neg
  have h3 : (fun m => ∫ x, f m x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1) ∂(volume.restrict Ω))
      = fun m => -∫ x, g m x * ψ x ∂(volume.restrict Ω) := funext hEq
  rw [h3] at hf_conv
  have huniq : ∫ x, F x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1) ∂(volume.restrict Ω)
      = -∫ x, G x * ψ x ∂(volume.restrict Ω) := tendsto_nhds_unique hf_conv h2
  -- 回到全空间积分
  have hF_eq : ∫ x, F x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)
      = ∫ x, F x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1) ∂(volume.restrict Ω) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (f := fun x => F x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1))
      (fun x hx => by rw [hzero_d x hx, mul_zero])).symm
  have hG_eq : ∫ x, G x * ψ x = ∫ x, G x * ψ x ∂(volume.restrict Ω) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (f := fun x => G x * ψ x)
      (fun x hx => by rw [hzero_ψ x hx, mul_zero])).symm
  rw [hF_eq, hG_eq]
  exact huniq

/-! ## `d`-Cauchy ⟹ 各阶射流分量 Cauchy -/

/-- **局部度量下的 Cauchy 条件**（度量空间中的标准 `∃ N` 形式）。

`sobolevInftyDistLoc` 在函数空间上只是一个伪度量（本库没有把它装成 `MetricSpace`），
因此「Cauchy 列」直接以 `ε`-`N` 形式陈述：任意 `ε > 0` 存在 `N`，使一切
`m, l ≥ N` 满足 `d(u m, u l) < ε`。 -/
def CauchySeqSobolevInftyDistLoc (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ l : ℕ, N ≤ l →
    sobolevInftyDistLoc p Ω (u m) (u l) < ε

/-- **`d`-Cauchy ⟹ 每个阶的射流半范数 Cauchy**（实值形式）。

固定阶数 `k`。由 `d` 的定义，第 `k` 项满足
`2^{-k} · x/(1+x) ≤ d(u m, u l) < δ`，其中 `x = ‖u m - u l‖_{W^{k,p}(Ω)}` 的
`toReal`。于是 `x/(1+x) < 2^k δ`；当 `2^k δ < 1` 时可解出
`x < 2^k δ/(1 - 2^k δ)`。取 `δ = ε/(2·2^k)` 并设 `ε ≤ 1` 即得 `x < ε`；
`ε > 1` 的情形由 `ε = 1` 的情形放大得到。 -/
theorem cauchy_wkpENormLocJet_of_cauchy_sobolevInftyDistLoc {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hp : 1 ≤ p)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ m, extMemSobolevInftyOnLoc p Ω (u m))
    (hc : CauchySeqSobolevInftyDistLoc p Ω u) (k : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ l : ℕ, N ≤ l →
      (wkpENormLocJet p k Ω
        ((extWkpJetOf (hu m k)).sub hp (extWkpJetOf (hu l k)))).toReal < ε := by
  intro ε hε
  have key : ∀ ε' : ℝ, 0 < ε' → ε' ≤ 1 → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ l : ℕ, N ≤ l →
      (wkpENormLocJet p k Ω
        ((extWkpJetOf (hu m k)).sub hp (extWkpJetOf (hu l k)))).toReal < ε' := by
    intro ε' hε' hε'1
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hδ : (0 : ℝ) < ε' / (2 * 2 ^ k) := by positivity
    obtain ⟨N, hN⟩ := hc (ε' / (2 * 2 ^ k)) hδ
    refine ⟨N, fun m hm l hl => ?_⟩
    have hXtop : wkpENormLocJet p k Ω
        ((extWkpJetOf (hu m k)).sub hp (extWkpJetOf (hu l k))) < ⊤ :=
      wkpENormLocJet_lt_top _
    have hml : extMemWkpOnLoc p k Ω (u m - u l) := (hu m k).sub hp (hu l k)
    -- 第 `k` 项与射流半范数的关系
    have hterm_eq : sobolevInftyTermLoc p k Ω (u m - u l) =
        (wkpENormLocJet p k Ω
          ((extWkpJetOf (hu m k)).sub hp (extWkpJetOf (hu l k)))).toReal /
        (1 + (wkpENormLocJet p k Ω
          ((extWkpJetOf (hu m k)).sub hp (extWkpJetOf (hu l k)))).toReal) := by
      rw [sobolevInftyTermLoc_eq_div hml,
        wkpENormLoc_eq_jet hΩ hp hml ((extWkpJetOf (hu m k)).sub hp (extWkpJetOf (hu l k)))]
    -- `2^{-k} · 第 k 项 ≤ d`
    have hterm_le : (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (u m - u l) ≤
        sobolevInftyDistLoc p Ω (u m) (u l) := by
      have hsum := (summable_sobolevInftyTermLoc p Ω (u m - u l)).sum_le_tsum ({k} : Finset ℕ)
        (fun i _ => mul_nonneg (pow_nonneg (by norm_num) _)
          (sobolevInftyTermLoc_nonneg _ _ _ _))
      simpa only [sobolevInftyDistLoc, Finset.sum_singleton] using hsum
    have hlt : (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (u m - u l) <
        ε' / (2 * 2 ^ k) := lt_of_le_of_lt hterm_le (hN m hm l hl)
    -- 解出 `X.toReal < ε'`
    have hpk : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hterm_lt : sobolevInftyTermLoc p k Ω (u m - u l) < ε' / 2 := by
      have h1 : sobolevInftyTermLoc p k Ω (u m - u l) <
          (ε' / (2 * 2 ^ k)) / (1 / 2 : ℝ) ^ k := by
        rw [lt_div_iff₀ hpk]
        simpa only [mul_comm] using hlt
      have h2 : (ε' / (2 * 2 ^ k)) / (1 / 2 : ℝ) ^ k = ε' / 2 := by
        have hpk' : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by
          rw [← inv_pow]
          norm_num
        rw [hpk', div_inv_eq_mul]
        field_simp
      rwa [h2] at h1
    have hnum_lt : (wkpENormLocJet p k Ω
        ((extWkpJetOf (hu m k)).sub hp (extWkpJetOf (hu l k)))).toReal <
        (ε' / 2) / (1 - ε' / 2) := by
      rw [hterm_eq] at hterm_lt
      have hden : (0 : ℝ) < 1 + (wkpENormLocJet p k Ω
          ((extWkpJetOf (hu m k)).sub hp (extWkpJetOf (hu l k)))).toReal := by
        have hnn := ENNReal.toReal_nonneg (a := wkpENormLocJet p k Ω
          ((extWkpJetOf (hu m k)).sub hp (extWkpJetOf (hu l k))))
        linarith
      have h1 : (wkpENormLocJet p k Ω
          ((extWkpJetOf (hu m k)).sub hp (extWkpJetOf (hu l k)))).toReal <
          (ε' / 2) * (1 + (wkpENormLocJet p k Ω
            ((extWkpJetOf (hu m k)).sub hp (extWkpJetOf (hu l k)))).toReal) :=
        (div_lt_iff₀ hden).mp hterm_lt
      have hc1 : (0 : ℝ) < 1 - ε' / 2 := by linarith
      rw [lt_div_iff₀ hc1]
      nlinarith
    have hle : (ε' / 2) / (1 - ε' / 2) ≤ ε' := by
      have hc1 : (0 : ℝ) < 1 - ε' / 2 := by linarith
      rw [div_le_iff₀ hc1]
      nlinarith
    linarith
  by_cases h1 : ε ≤ 1
  · exact key ε hε h1
  · have h1' : (1 : ℝ) < ε := lt_of_not_ge h1
    obtain ⟨N, hN⟩ := key 1 one_pos le_rfl
    exact ⟨N, fun m hm l hl => lt_trans (hN m hm l hl) h1'⟩

/-- **`d`-Cauchy ⟹ 每个多指标分量在 `L^p(Ω)` 中 Cauchy**。

把 `cauchy_wkpENormLocJet_of_cauchy_sobolevInftyDistLoc` 的实值界转成
`eLpNorm` 的界：单个分量被整个射流半范数（非负项之和）控制。 -/
theorem cauchy_eLpNorm_jet_of_cauchy_sobolevInftyDistLoc {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hp : 1 ≤ p)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ m, extMemSobolevInftyOnLoc p Ω (u m))
    (hc : CauchySeqSobolevInftyDistLoc p Ω u) (k : ℕ) (is : MultiIndex n)
    (his : is.length ≤ k) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ l : ℕ, N ≤ l →
      eLpNorm (fun x => (extWkpJetOf (hu m k)).jet is x -
        (extWkpJetOf (hu l k)).jet is x) p (volume.restrict Ω) < ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨N, hN⟩ :=
    cauchy_wkpENormLocJet_of_cauchy_sobolevInftyDistLoc hΩ hp hu hc k ε hε
  refine ⟨N, fun m hm l hl => ?_⟩
  have hX := hN m hm l hl
  have hXtop : wkpENormLocJet p k Ω
      ((extWkpJetOf (hu m k)).sub hp (extWkpJetOf (hu l k))) < ⊤ :=
    wkpENormLocJet_lt_top _
  have hsingle : eLpNorm (fun x => (extWkpJetOf (hu m k)).jet is x -
      (extWkpJetOf (hu l k)).jet is x) p (volume.restrict Ω) ≤
      wkpENormLocJet p k Ω
        ((extWkpJetOf (hu m k)).sub hp (extWkpJetOf (hu l k))) := by
    rw [wkpENormLocJet]
    exact Finset.single_le_sum
      (f := fun is => eLpNorm (((extWkpJetOf (hu m k)).sub hp
        (extWkpJetOf (hu l k))).jet is) p (volume.restrict Ω))
      (fun i _ => bot_le) (mem_listsUpTo.mpr his)
  calc eLpNorm (fun x => (extWkpJetOf (hu m k)).jet is x -
        (extWkpJetOf (hu l k)).jet is x) p (volume.restrict Ω)
      ≤ wkpENormLocJet p k Ω
        ((extWkpJetOf (hu m k)).sub hp (extWkpJetOf (hu l k))) := hsingle
    _ < ENNReal.ofReal ε := (ENNReal.lt_ofReal_iff_toReal_lt hXtop.ne).mpr hX

/-! ## `d = 0` 的反方向：a.e. 相等 ⟹ `d = 0` -/

/-- **零函数的局部弱导数是零**：若 `w =ᵐ_Ω 0`，`g` 是 `w` 沿 `i` 方向的局部弱导数
且在 `Ω` 上局部可积，则 `g =ᵐ_Ω 0`。

证明：对一切支集含于 `Ω` 的试验函数 `φ`，`∫_Ω w ∂ᵢφ = 0`，故 `∫_Ω g φ = 0`；
由局部变分法基本引理 `ext_ae_eq_zero_of_forall_integral_mul_eq_zero` 得 `g =ᵐ 0`。 -/
theorem extHasWeakDerivOn.ae_eq_zero_of_ae_eq_zero {w g : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {i : Fin n}
    (hw : w =ᵐ[volume.restrict Ω] 0) (hg : LocallyIntegrableOn g Ω)
    (h : extHasWeakDerivOn w g Ω i) :
    g =ᵐ[volume.restrict Ω] 0 := by
  refine ext_ae_eq_zero_of_forall_integral_mul_eq_zero hΩ hg ?_
  intro φ hφ hc hsub
  have h1 := h φ hφ hc hsub
  have hψ : ∀ x ∉ Ω, (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
    intro x hx
    refine image_eq_zero_of_notMem_tsupport
      (f := fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) ?_
    intro hmem
    exact hx ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hsub hmem)
  have hzero : ∫ x, w x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
    rw [ext_integral_congr_ae_restrict hw hψ]
    simp
  linarith

/-- **a.e. 为零的函数的射流各阶分量 a.e. 为零**（对多指标归纳，用上一条处理每一步）。 -/
theorem ExtWkpJet.ae_eq_zero_of_ae_eq_zero {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hp : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k Ω u)
    (hu : u =ᵐ[volume.restrict Ω] 0) :
    ∀ is : MultiIndex n, is.length ≤ k → J.jet is =ᵐ[volume.restrict Ω] 0 := by
  intro is
  induction is with
  | nil =>
      intro _
      rw [J.nil]
      exact hu
  | cons i is ih =>
      intro hle
      have hle' : is.length ≤ k := Nat.le_of_succ_le hle
      have hIH : J.jet is =ᵐ[volume.restrict Ω] 0 := ih hle'
      have hstep : extHasWeakDerivOn (J.jet is) (J.jet (i :: is)) Ω i := J.step is i hle
      have hstep0 : extHasWeakDerivOn (0 : EuclideanSpace ℝ (Fin n) → ℝ) (J.jet (i :: is)) Ω i :=
        extHasWeakDerivOn.congr_restrict hIH (Filter.EventuallyEq.refl _ _) hstep
      exact extHasWeakDerivOn.ae_eq_zero_of_ae_eq_zero hΩ (Filter.EventuallyEq.refl _ _)
        (J.locallyIntegrableOn hp hle) hstep0

/-- **`d = 0` 的反方向**：在 `Ω` 上 a.e. 相等推出 `d(u,v) = 0`。

对每个阶 `k` 取射流 `J := extWkpJetOf hu - extWkpJetOf hv`（它是 `u - v` 的射流），
其各阶分量由 `ExtWkpJet.ae_eq_zero_of_ae_eq_zero` 在 `Ω` 上 a.e. 为零，
故射流半范数为零，从而每个 `sobolevInftyTermLoc` 为零，级数之和为零。 -/
theorem sobolevInftyDistLoc_eq_zero_of_ae_eq {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hp : 1 ≤ p)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : extMemSobolevInftyOnLoc p Ω u) (hv : extMemSobolevInftyOnLoc p Ω v)
    (h : u =ᵐ[volume.restrict Ω] v) :
    sobolevInftyDistLoc p Ω u v = 0 := by
  have hsub : u - v =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [h] with x hx
    simp only [Pi.sub_apply, Pi.zero_apply]
    rw [hx, sub_self]
  have hterm : ∀ k : ℕ, sobolevInftyTermLoc p k Ω (u - v) = 0 := by
    intro k
    have hml : extMemWkpOnLoc p k Ω (u - v) := (hu k).sub hp (hv k)
    have hjet := ExtWkpJet.ae_eq_zero_of_ae_eq_zero hΩ hp
      ((extWkpJetOf (hu k)).sub hp (extWkpJetOf (hv k))) hsub
    have hz : wkpENormLoc p k Ω (u - v) hml = 0 := by
      rw [wkpENormLoc_eq_jet hΩ hp hml ((extWkpJetOf (hu k)).sub hp (extWkpJetOf (hv k))),
        wkpENormLocJet]
      refine Finset.sum_eq_zero ?_
      intro is his
      rw [eLpNorm_congr_ae (hjet is (mem_listsUpTo.mp his))]
      exact eLpNorm_zero
    rw [sobolevInftyTermLoc_eq_div hml, hz]
    simp
  unfold sobolevInftyDistLoc
  simp only [hterm, mul_zero]
  exact tsum_zero


/-! ## 把极限函数打包成射流 -/

/-- **极限射流的构造**：设 `u m` 在 `Ω` 上都是局部 `W^{k,p}` 的，且各阶射流分量在
`L^p(Ω)` 中 Cauchy，`u m → U` 于 `L^p(Ω)`。则存在 `U` 的局部 `W^{k,p}` 射流 `J`，
使每个分量 `J.jet is` 都是对应分量序列的 `L^p` 极限。

证明：逐多指标用 `exists_memLp_tendsto_eLpNorm_of_cauchy` 取极限 `V is`；
`[]` 阶强制取 `U`（以保证射流结构的 `nil` 字段是函数相等）。相邻两阶的弱导数关系
由 `extHasWeakDerivOn.of_tendsto_eLpNorm` 取极限得到。 -/
theorem exists_extWkpJet_limit {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (_hΩ : IsOpen Ω) (hp : 1 ≤ p)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ m, extMemWkpOnLoc p k Ω (u m))
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU_mem : MemLp U p (volume.restrict Ω))
    (hU_conv : Tendsto (fun m => eLpNorm (u m - U) p (volume.restrict Ω)) atTop (𝓝 0))
    (hc : ∀ (is : MultiIndex n), is.length ≤ k → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ m : ℕ, N ≤ m → ∀ l : ℕ, N ≤ l →
        eLpNorm (fun x => (extWkpJetOf (hu m)).jet is x -
          (extWkpJetOf (hu l)).jet is x) p (volume.restrict Ω) < ENNReal.ofReal ε) :
    ∃ J : ExtWkpJet p k Ω U, ∀ (is : MultiIndex n) (_his : is.length ≤ k),
      Tendsto (fun m => eLpNorm (fun x => (extWkpJetOf (hu m)).jet is x - J.jet is x)
        p (volume.restrict Ω)) atTop (𝓝 0) := by
  classical
  -- 每个分量取 `L^p` 极限
  have hex : ∀ (is : MultiIndex n), is.length ≤ k → ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      MemLp g p (volume.restrict Ω) ∧
      Tendsto (fun m => eLpNorm (fun x => (extWkpJetOf (hu m)).jet is x - g x)
        p (volume.restrict Ω)) atTop (𝓝 0) := by
    intro is his
    exact exists_memLp_tendsto_eLpNorm_of_cauchy hp
      (fun m => (extWkpJetOf (hu m)).memLp is his) (hc is his)
  -- 选取极限函数
  let V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := fun is =>
    if his : is.length ≤ k then Classical.choose (hex is his) else 0
  have hV_mem : ∀ (is : MultiIndex n) (his : is.length ≤ k),
      MemLp (V is) p (volume.restrict Ω) := by
    intro is his
    dsimp only [V]
    rw [dite_eq_left his]
    exact (Classical.choose_spec (hex is his)).1
  have hV_conv : ∀ (is : MultiIndex n) (his : is.length ≤ k),
      Tendsto (fun m => eLpNorm (fun x => (extWkpJetOf (hu m)).jet is x - V is x)
        p (volume.restrict Ω)) atTop (𝓝 0) := by
    intro is his
    dsimp only [V]
    rw [dite_eq_left his]
    exact (Classical.choose_spec (hex is his)).2
  -- 射流的 `jet`：`[]` 阶取 `U`
  let W : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := fun is =>
    match is with
    | [] => U
    | _ :: _ => V is
  have hW_mem : ∀ (is : MultiIndex n) (his : is.length ≤ k),
      MemLp (W is) p (volume.restrict Ω) := by
    intro is his
    rcases is with _ | ⟨i, is⟩
    · exact hU_mem
    · exact hV_mem (i :: is) his
  have hW_conv : ∀ (is : MultiIndex n) (his : is.length ≤ k),
      Tendsto (fun m => eLpNorm (fun x => (extWkpJetOf (hu m)).jet is x - W is x)
        p (volume.restrict Ω)) atTop (𝓝 0) := by
    intro is his
    rcases is with _ | ⟨i, is⟩
    · have hnil : ∀ m, (extWkpJetOf (hu m)).jet [] = u m := fun m => (extWkpJetOf (hu m)).nil
      have hfun : (fun m => eLpNorm (fun x => (extWkpJetOf (hu m)).jet [] x - W [] x)
          p (volume.restrict Ω)) =
          (fun m => eLpNorm (u m - U) p (volume.restrict Ω)) := by
        funext m
        have hW0 : W [] = U := rfl
        rw [hW0]
        have hfun2 : (fun x => (extWkpJetOf (hu m)).jet [] x - U x) = u m - U := by
          rw [hnil m]
          rfl
        rw [hfun2]
      rw [hfun]
      exact hU_conv
    · exact hV_conv (i :: is) his
  -- 相邻两阶的弱导数关系
  have hstep : ∀ (is : MultiIndex n) (i : Fin n), (i :: is).length ≤ k →
      extHasWeakDerivOn (W is) (W (i :: is)) Ω i := by
    intro is i hle
    have hle' : is.length ≤ k := Nat.le_of_succ_le hle
    exact extHasWeakDerivOn.of_tendsto_eLpNorm hp
      (fun m => (extWkpJetOf (hu m)).step is i hle)
      (fun m => (extWkpJetOf (hu m)).memLp is hle')
      (fun m => (extWkpJetOf (hu m)).memLp (i :: is) hle)
      (hW_mem is hle') (hW_mem (i :: is) hle)
      (hW_conv is hle') (hW_conv (i :: is) hle)
  exact ⟨⟨W, rfl, hW_mem, hstep⟩, fun is his => hW_conv is his⟩


/-! ## `d` 收敛与各阶半范数收敛的等价 -/

/-- **前向**：`d(u_m,U) → 0` 推出各阶局部 `W^{k,p}` 半范数收敛。

与全局版 `tendsto_wkpENorm_of_tendsto_sobolevInftyDist` 逐字对应：
由 `2^{-k}·x/(1+x) ≤ d` 用夹逼得第 `k` 项趋于零，再用 `x/(1+x)` 的单调性
（`lt_of_div_one_add_lt`）反解出 `x → 0`。 -/
theorem tendsto_wkpENormLoc_of_tendsto_sobolevInftyDistLoc {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hp : 1 ≤ p)
    (hu : ∀ m, extMemSobolevInftyOnLoc p Ω (u m))
    (hU : extMemSobolevInftyOnLoc p Ω U)
    (h : Tendsto (fun m => sobolevInftyDistLoc p Ω (u m) U) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun m => (wkpENormLoc p k Ω (u m - U) ((hu m k).sub hp (hU k))).toReal)
      atTop (𝓝 0) := by
  have hf : Tendsto (fun m => (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (u m - U))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun m => ?_) (fun m => ?_) h
    · exact mul_nonneg (pow_nonneg (by norm_num) _) (sobolevInftyTermLoc_nonneg _ _ _ _)
    · have hle := (summable_sobolevInftyTermLoc p Ω (u m - U)).sum_le_tsum {k}
        (fun i _ => mul_nonneg (pow_nonneg (by norm_num) _) (sobolevInftyTermLoc_nonneg _ _ _ _))
      simpa only [sobolevInftyDistLoc, Finset.sum_singleton] using hle
  have hterm : Tendsto (fun m => sobolevInftyTermLoc p k Ω (u m - U)) atTop (𝓝 0) := by
    have h1 := hf.const_mul ((1 / 2 : ℝ) ^ k)⁻¹
    have h2 : (fun m => ((1 / 2 : ℝ) ^ k)⁻¹ *
        ((1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (u m - U)))
        = fun m => sobolevInftyTermLoc p k Ω (u m - U) := by
      funext m
      have hc : ((1 / 2 : ℝ) ^ k) ≠ 0 := by positivity
      field_simp
    rw [h2] at h1
    simpa using h1
  have htermdiv : Tendsto (fun m =>
      (wkpENormLoc p k Ω (u m - U) ((hu m k).sub hp (hU k))).toReal /
        (1 + (wkpENormLoc p k Ω (u m - U) ((hu m k).sub hp (hU k))).toReal)) atTop (𝓝 0) :=
    hterm.congr fun m => sobolevInftyTermLoc_eq_div ((hu m k).sub hp (hU k))
  rw [Metric.tendsto_atTop] at htermdiv ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := htermdiv (ε / (1 + ε)) (by positivity)
  refine ⟨N, fun m hm => ?_⟩
  have hm' := hN m hm
  rw [Real.dist_eq, sub_zero] at hm'
  have hx0 : 0 ≤ (wkpENormLoc p k Ω (u m - U) ((hu m k).sub hp (hU k))).toReal :=
    ENNReal.toReal_nonneg
  have hnn : 0 ≤ (wkpENormLoc p k Ω (u m - U) ((hu m k).sub hp (hU k))).toReal /
      (1 + (wkpENormLoc p k Ω (u m - U) ((hu m k).sub hp (hU k))).toReal) := by positivity
  rw [abs_of_nonneg hnn] at hm'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
  exact lt_of_div_one_add_lt hx0 hε hm'

/-- **反向**：各阶局部半范数收敛推出 `d(u_m,U) → 0`。

与全局版 `tendsto_sobolevInftyDist_of_tendsto_wkpENorm` 逐字对应：把级数拆成
前 `K` 项（有限和，逐项趋于零）与尾部（被几何级数 `2·2^{-K}` 控制），
再用 `ε/2 + ε/2` 的估计。 -/
theorem tendsto_sobolevInftyDistLoc_of_tendsto_wkpENormLoc {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hp : 1 ≤ p)
    (hu : ∀ m, extMemSobolevInftyOnLoc p Ω (u m))
    (hU : extMemSobolevInftyOnLoc p Ω U)
    (h : ∀ k, Tendsto (fun m =>
      (wkpENormLoc p k Ω (u m - U) ((hu m k).sub hp (hU k))).toReal) atTop (𝓝 0)) :
    Tendsto (fun m => sobolevInftyDistLoc p Ω (u m) U) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail : Tendsto (fun K : ℕ => 2 * (1 / 2 : ℝ) ^ K) atTop (𝓝 0) := by
    have h0 : Tendsto (fun K : ℕ => (1 / 2 : ℝ) ^ K) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h0.const_mul 2
  obtain ⟨K, hK'⟩ : ∃ K : ℕ, 2 * (1 / 2 : ℝ) ^ K < ε / 2 := by
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2) (by positivity)
    refine ⟨K, ?_⟩
    have h' := hK K le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ K)] at h'
    exact h'
  have hsingle : ∀ k, Tendsto (fun m => (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (u m - U))
      atTop (𝓝 0) := by
    intro k
    have hk := h k
    have hnonneg : ∀ m, 0 ≤ (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (u m - U) := fun m =>
      mul_nonneg (by positivity) (sobolevInftyTermLoc_nonneg _ _ _ _)
    have hle : ∀ m, (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (u m - U) ≤
        (1 / 2 : ℝ) ^ k *
          (wkpENormLoc p k Ω (u m - U) ((hu m k).sub hp (hU k))).toReal := by
      intro m
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sobolevInftyTermLoc_eq_div ((hu m k).sub hp (hU k))]
      have hx0 : 0 ≤ (wkpENormLoc p k Ω (u m - U) ((hu m k).sub hp (hU k))).toReal :=
        ENNReal.toReal_nonneg
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + (wkpENormLoc p k Ω (u m - U)
        ((hu m k).sub hp (hU k))).toReal)]
      nlinarith
    have hc := hk.const_mul ((1 / 2 : ℝ) ^ k)
    simp only [mul_zero] at hc
    exact squeeze_zero hnonneg hle hc
  have hfin : Tendsto (fun m =>
      ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (u m - U)) atTop (𝓝 0) := by
    have hsum : ∀ s : Finset ℕ, Tendsto (fun m =>
        ∑ k ∈ s, (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (u m - U)) atTop (𝓝 0) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a s ha ih
        simp only [Finset.sum_insert ha]
        simpa using (hsingle a).add ih
    exact hsum (Finset.range K)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hfin) (ε / 2) (by positivity)
  refine ⟨M, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sobolevInftyDistLoc_nonneg p Ω (u m) U)]
  have hdecomp := (summable_sobolevInftyTermLoc p Ω (u m - U)).sum_add_tsum_nat_add K
  have hfinM : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (u m - U) <
      ε / 2 := by
    have h' := hM m hm
    rw [Real.dist_eq, sub_zero] at h'
    have hnn : 0 ≤ ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (u m - U) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (sobolevInftyTermLoc_nonneg _ _ _ _)
    rwa [abs_of_nonneg hnn] at h'
  have htailM : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + K) * sobolevInftyTermLoc p (k + K) Ω (u m - U) ≤
      2 * (1 / 2 : ℝ) ^ K := by
    have hcmp : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + K) * sobolevInftyTermLoc p (k + K) Ω (u m - U) ≤
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + K) := by
      refine Summable.tsum_le_tsum (fun k => ?_) ?_ ?_
      · exact mul_le_of_le_one_right (by positivity) (sobolevInftyTermLoc_le_one _ _ _ _)
      · exact (summable_nat_add_iff K).mpr (summable_sobolevInftyTermLoc p Ω (u m - U))
      · exact (summable_nat_add_iff K).mpr
          (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1))
    refine hcmp.trans (le_of_eq ?_)
    have hsplit : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + K) = (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ k := by
      intro k
      rw [pow_add]
      ring
    calc ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + K)
        = ∑' k : ℕ, (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ k := tsum_congr hsplit
      _ = (1 / 2 : ℝ) ^ K * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
      _ = (1 / 2 : ℝ) ^ K * 2 := by
            rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
            norm_num
      _ = 2 * (1 / 2 : ℝ) ^ K := by ring
  calc sobolevInftyDistLoc p Ω (u m) U
      = ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (u m - U) +
          ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + K) * sobolevInftyTermLoc p (k + K) Ω (u m - U) :=
        hdecomp.symm
    _ < ε / 2 + ε / 2 := add_lt_add hfinM (lt_of_le_of_lt htailM hK')
    _ = ε := by ring

/-- **收敛性的双向刻画**：`d(u_m,U) → 0` 当且仅当各阶局部 `W^{k,p}` 半范数收敛。

对应 `\label{proposition:ch05-Winftyp-1}` 中「`u_m → u` 于 `W^{∞,p}(U)` 当且仅当
对各阶 `k` 有 `‖u_m - u‖_{W^{k,p}(U)} → 0`」。 -/
theorem tendsto_sobolevInftyDistLoc_iff {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hp : 1 ≤ p)
    (hu : ∀ m, extMemSobolevInftyOnLoc p Ω (u m))
    (hU : extMemSobolevInftyOnLoc p Ω U) :
    Tendsto (fun m => sobolevInftyDistLoc p Ω (u m) U) atTop (𝓝 0) ↔
      ∀ k, Tendsto (fun m =>
        (wkpENormLoc p k Ω (u m - U) ((hu m k).sub hp (hU k))).toReal) atTop (𝓝 0) :=
  ⟨tendsto_wkpENormLoc_of_tendsto_sobolevInftyDistLoc hp hu hU,
    tendsto_sobolevInftyDistLoc_of_tendsto_wkpENormLoc hp hu hU⟩

/-- **`d` 的极限在 a.e. 意义下唯一**（`1 ≤ p`）。 -/
theorem ae_eq_of_tendsto_sobolevInftyDistLoc {p : ℝ≥0∞} (hp : 1 ≤ p) (hp0 : p ≠ 0)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {U V : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ m, extMemSobolevInftyOnLoc p Ω (u m))
    (hU : extMemSobolevInftyOnLoc p Ω U) (hV : extMemSobolevInftyOnLoc p Ω V)
    (h1 : Tendsto (fun m => sobolevInftyDistLoc p Ω (u m) U) atTop (𝓝 0))
    (h2 : Tendsto (fun m => sobolevInftyDistLoc p Ω (u m) V) atTop (𝓝 0)) :
    U =ᵐ[volume.restrict Ω] V := by
  have h1' : Tendsto (fun m => sobolevInftyDistLoc p Ω U (u m)) atTop (𝓝 0) :=
    h1.congr fun m => (sobolevInftyDistLoc_comm hΩ hp hU (hu m)).symm
  have hsum : Tendsto (fun m => sobolevInftyDistLoc p Ω U (u m) +
      sobolevInftyDistLoc p Ω (u m) V) atTop (𝓝 0) := by
    have := h1'.add h2
    simpa using this
  have hbound : ∀ m, sobolevInftyDistLoc p Ω U V ≤
      sobolevInftyDistLoc p Ω U (u m) + sobolevInftyDistLoc p Ω (u m) V :=
    fun m => sobolevInftyDistLoc_triangle hΩ hp hU (hu m) hV
  have hzero : sobolevInftyDistLoc p Ω U V = 0 := by
    refine le_antisymm ?_ (sobolevInftyDistLoc_nonneg _ _ _ _)
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hsum) ε hε
    have h' := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (sobolevInftyDistLoc_nonneg _ _ _ _)
      (sobolevInftyDistLoc_nonneg _ _ _ _))] at h'
    calc sobolevInftyDistLoc p Ω U V
        ≤ sobolevInftyDistLoc p Ω U (u M) + sobolevInftyDistLoc p Ω (u M) V := hbound M
      _ ≤ 0 + ε := by linarith
  exact ae_eq_of_sobolevInftyDistLoc_eq_zero hp hp0 hU hV hzero

/-! ## 完备性主定理 -/

/-- **命题 5.6 (1) 的完备性**：`W^{∞,p}_loc(Ω)` 在 `d` 下完备。

精确陈述：若 `u : ℕ → (E → ℝ)` 每项都属于局部 `W^{∞,p}(Ω)`，且
`sobolevInftyDistLoc` 意义下是 Cauchy 列，则存在 `U`（仍属于局部 `W^{∞,p}(Ω)`）
使 `d(u_m, U) → 0`。

对应 LaTeX：`Chapter-05/section-02.tex` 中 `proposition:ch05-Winftyp` 的 (1)，
`\label{proposition:ch05-Winftyp-1}`。

## 证明结构（四步）

1. **各阶半范数 Cauchy**（`cauchy_wkpENormLocJet_of_cauchy_sobolevInftyDistLoc`）：
   由 `d`-Cauchy 与 `2^{-k}·x/(1+x) ≤ d` 解出每阶 `W^{k,p}` 半范数 Cauchy；
2. **`L^p` 极限**（`Tools/LpComplete.lean`）：各阶弱导数在 `L^p(Ω)` 中 Cauchy，
   由 `MeasureTheory.Lp` 的完备性取出极限函数；
3. **极限封闭性**（`extHasWeakDerivOn.of_tendsto_eLpNorm`）：极限函数仍是前一阶的
   局部弱导数；
4. **打包与 `d` 收敛**（`exists_extWkpJet_limit` + `tendsto_sobolevInftyDistLoc_iff`）：
   把各阶极限打包成 `ExtWkpJet`，再用等价性回到 `d` 收敛。 -/
theorem exists_tendsto_sobolevInftyDistLoc {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hp : 1 ≤ p)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ m, extMemSobolevInftyOnLoc p Ω (u m))
    (hc : CauchySeqSobolevInftyDistLoc p Ω u) :
    ∃ U : EuclideanSpace ℝ (Fin n) → ℝ,
      extMemSobolevInftyOnLoc p Ω U ∧
        Tendsto (fun m => sobolevInftyDistLoc p Ω (u m) U) atTop (𝓝 0) := by
  classical
  -- 第一步：零阶分量在 `L^p(Ω)` 中 Cauchy
  have hc0 : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ l : ℕ, N ≤ l →
      eLpNorm (u m - u l) p (volume.restrict Ω) < ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ :=
      cauchy_eLpNorm_jet_of_cauchy_sobolevInftyDistLoc hΩ hp hu hc 0 [] (Nat.zero_le 0) ε hε
    refine ⟨N, fun m hm l hl => ?_⟩
    have h0 := hN m hm l hl
    have hEq : (fun x => (extWkpJetOf (hu m 0)).jet [] x -
        (extWkpJetOf (hu l 0)).jet [] x) = u m - u l := by
      rw [(extWkpJetOf (hu m 0)).nil, (extWkpJetOf (hu l 0)).nil]
      rfl
    rwa [hEq] at h0
  have hu_mem : ∀ m, MemLp (u m) p (volume.restrict Ω) := by
    intro m
    obtain ⟨g, hg, hl⟩ := hu m 0 [] (Nat.zero_le 0)
    rw [show g = u m from hg] at hl
    exact hl
  -- 第二步：`L^p` 极限
  obtain ⟨U, hU_mem, hU_conv⟩ :=
    exists_memLp_tendsto_eLpNorm_of_cauchy hp hu_mem hc0
  -- 第三步：每个阶的射流极限
  have hJets : ∀ k : ℕ, ∃ J : ExtWkpJet p k Ω U, ∀ (is : MultiIndex n) (his : is.length ≤ k),
      Tendsto (fun m => eLpNorm (fun x => (extWkpJetOf (hu m k)).jet is x - J.jet is x)
        p (volume.restrict Ω)) atTop (𝓝 0) := by
    intro k
    refine exists_extWkpJet_limit hΩ hp (fun m => hu m k) hU_mem hU_conv ?_
    intro is his
    exact cauchy_eLpNorm_jet_of_cauchy_sobolevInftyDistLoc hΩ hp hu hc k is his
  choose J hJ using hJets
  have hU : extMemSobolevInftyOnLoc p Ω U := fun k => (J k).extMemWkpOnLoc
  refine ⟨U, hU, ?_⟩
  -- 第四步：回到 `d` 收敛
  refine tendsto_sobolevInftyDistLoc_of_tendsto_wkpENormLoc hp hu hU ?_
  intro k
  -- 分量收敛 ⟹ 射流半范数收敛
  have hsingle : ∀ (s : Finset (MultiIndex n)), (∀ is ∈ s, is.length ≤ k) →
      Tendsto (fun m => ∑ is ∈ s,
        eLpNorm (fun x => (extWkpJetOf (hu m k)).jet is x - (J k).jet is x)
          p (volume.restrict Ω)) atTop (𝓝 0) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _
      simp
    · intro a s ha ih hs
      have ha' : a.length ≤ k := hs a (Finset.mem_insert_self a s)
      have hs' : ∀ is ∈ s, is.length ≤ k := fun is his => hs is (Finset.mem_insert_of_mem his)
      have h1 : Tendsto (fun m => eLpNorm (fun x => (extWkpJetOf (hu m k)).jet a x -
          (J k).jet a x) p (volume.restrict Ω)) atTop (𝓝 0) := hJ k a ha'
      have h2 : Tendsto (fun m => ∑ is ∈ s,
          eLpNorm (fun x => (extWkpJetOf (hu m k)).jet is x - (J k).jet is x)
            p (volume.restrict Ω)) atTop (𝓝 0) := ih hs'
      simp only [Finset.sum_insert ha]
      simpa using h1.add h2
  have hsum : Tendsto (fun m => ∑ is ∈ listsUpTo (n := n) k,
      eLpNorm (fun x => (extWkpJetOf (hu m k)).jet is x - (J k).jet is x)
        p (volume.restrict Ω)) atTop (𝓝 0) :=
    hsingle (listsUpTo (n := n) k) (fun is his => mem_listsUpTo.mp his)
  -- 与 `wkpENormLoc` 的关系
  have hEq : ∀ m, wkpENormLoc p k Ω (u m - U) ((hu m k).sub hp (hU k)) =
      ∑ is ∈ listsUpTo (n := n) k,
        eLpNorm (fun x => (extWkpJetOf (hu m k)).jet is x - (J k).jet is x)
          p (volume.restrict Ω) := by
    intro m
    rw [wkpENormLoc_eq_jet hΩ hp ((hu m k).sub hp (hU k))
      ((extWkpJetOf (hu m k)).sub hp (extWkpJetOf (hU k))), wkpENormLocJet]
    refine Finset.sum_congr rfl ?_
    intro is his
    have hjeq : (extWkpJetOf (hU k)).jet is =ᵐ[volume.restrict Ω] (J k).jet is :=
      ExtWkpJet.eq_jet hΩ hp (extWkpJetOf (hU k)) (J k) is (mem_listsUpTo.mp his)
    exact eLpNorm_congr_ae ((Filter.EventuallyEq.refl _ _).sub hjeq)
  have hsum' : Tendsto (fun m => wkpENormLoc p k Ω (u m - U) ((hu m k).sub hp (hU k)))
      atTop (𝓝 0) := hsum.congr fun m => (hEq m).symm
  have hfin : ∀ m, wkpENormLoc p k Ω (u m - U) ((hu m k).sub hp (hU k)) ≠ ⊤ := by
    intro m
    rw [wkpENormLoc_eq_jet hΩ hp ((hu m k).sub hp (hU k))
      ((extWkpJetOf (hu m k)).sub hp (extWkpJetOf (hU k)))]
    exact (wkpENormLocJet_lt_top _).ne
  exact (ENNReal.tendsto_toReal_zero_iff hfin).mpr hsum'


end LeanProject.PDE
