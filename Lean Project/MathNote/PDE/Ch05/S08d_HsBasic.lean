import MathNote.PDE.Ch05.S08c_Hs

/-!
# 第 5 章 §8 附加课题（续）：`H^s` 的基本性质 (i)(ii)

对应 LaTeX：`Chapter-05/section-08.tex` 第 738–766 行（`theorem:ch05-Hs基本性质`）：

| LaTeX（行号） | 内容 | Lean | 状态 |
|---|---|---|---|
| 650–653、670 | (i) 单调性：`s' ≤ s ⇒ H^s ⊆ H^{s'}`，`‖u‖_{H^{s'}} ≤ ‖u‖_{H^s}` | `memHsDist_mono`、`hs_norm_mono` | ✅ |
| 654–662、672 | (ii) `eq:ch05-Hs-范数` 是范数（非负、正定、齐次、三角） | `hs_norm_axioms` 及其分量 | ✅ |
| 663–666、674 | (iii) 等距同构 / 完备性 / 内积 | 见 `S08c_Hs.lean` | ✅ |

## 编码约定

* `H^s(ℝⁿ)` 的分布层面载体是 `MemHsDist s f`（`= MemSobolev s 2 f`，Bessel 位势定义）；
* `eq:ch05-Hs-范数` 的范数是 `hsNorm s f hf = ‖hsLp s f hf‖_{L²}`，其中 `hsLp s f hf` 是
  `w_s û` 的 `L²` 类（`S08c_Hs.lean`）；
* 复值化的 Bessel 权记作 `wC s = (w_s : ℂ)`，它与 `MemHsDist.iff_weight` 中的乘子逐字一致。

## (i) 的证明结构（按笔记第 670 行）

笔记：「由 `lemma:ch05-Bessel权性质`(ii)，`0 < w_{s'}(y) ≤ w_s(y)`，故
`|w_{s'}û| ≤ |w_sû|` 逐点成立，于是 `w_sû ∈ L²` 蕴含 `w_{s'}û ∈ L²` 且
`‖u‖_{H^{s'}} ≤ ‖u‖_{H^s}`。」

Lean 把它拆成：

1. `hsLp_mono_eq`：`hsLp s' f hf' = w_{s'-s} • hsLp s f hf`（两个 `L²` 类的分布都等于
   `w_{s'}û = w_{s'-s}·(w_sû)`，由 `Lp → 𝓢'` 的单射性得到）；
2. `norm_toLp_wC_le_one`：`s' - s ≤ 0` 时 `|w_{s'-s}| ≤ 1`，故 `‖w_{s'-s}‖_{L²} ≤ 1`；
3. `hs_norm_mono`：由 `‖h • g‖ ≤ ‖h‖‖g‖` 得范数不增。
-/

set_option maxHeartbeats 2000000

open MeasureTheory Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## 复值化的 Bessel 权 -/

/-- 复值化的 Bessel 权 `w_s`（`definition:ch05-Bessel权`，`\eqref{eq:ch05-Bessel权}` 的复值形式）：
`wC s y = ((1+|y|²)^{s/2} : ℂ)`。 -/
def wC (s : ℝ) (y : fourierEuc n) : ℂ := ((besselWeight s y : ℝ) : ℂ)

@[simp]
theorem wC_apply (s : ℝ) (y : fourierEuc n) : wC (n := n) s y = ((besselWeight s y : ℝ) : ℂ) :=
  rfl

theorem wC_eq_fun (s : ℝ) :
    wC (n := n) s = fun y : fourierEuc n => ((besselWeight s y : ℝ) : ℂ) := rfl

theorem wC_mul (s t : ℝ) (y : fourierEuc n) :
    wC (n := n) s y * wC (n := n) t y = wC (n := n) (s + t) y := by
  simp only [wC_apply, ← Complex.ofReal_mul, (besselWeight_properties s t y).2.1]

theorem continuous_wC (s : ℝ) : Continuous (wC (n := n) s) := by
  have h : wC (n := n) s
      = fun y : fourierEuc n => (((1 + ‖y‖ ^ 2 : ℝ) ^ (s / 2) : ℝ) : ℂ) := by
    funext y
    simp only [wC_apply, besselWeight]
  rw [h]
  refine Complex.continuous_ofReal.comp ?_
  exact (continuous_const.add (continuous_norm.pow 2)).rpow_const
    (fun y => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2)))

theorem hasTemperateGrowth_wC (s : ℝ) : Function.HasTemperateGrowth (wC (n := n) s) := by
  have h : wC (n := n) s
      = fun y : fourierEuc n => (((1 + ‖y‖ ^ 2 : ℝ) ^ (s / 2) : ℝ) : ℂ) := by
    funext y
    simp only [wC_apply, besselWeight]
  rw [h]
  fun_prop

/-- `s ≤ 0` 时 `|w_s(y)| ≤ 1`（`lemma:ch05-Bessel权性质`(ii)：`w_s ≤ w_0 = 1`）。 -/
theorem norm_wC_le_one {s : ℝ} (hs : s ≤ 0) (y : fourierEuc n) : ‖wC (n := n) s y‖ ≤ 1 := by
  have hmono := besselWeight_mono (s := 0) (s' := s) le_rfl hs y
  have hpos : 0 < besselWeight s y := (besselWeight_properties s 0 y).1
  have h0 : besselWeight 0 y = 1 := (besselWeight_properties 0 0 y).2.2.1
  rw [wC_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  linarith [hmono.2]

/-- `s ≤ 0` 时 `w_s` 有界，故属于 `L^∞`。 -/
theorem memLp_wC_top {s : ℝ} (hs : s ≤ 0) : MemLp (wC (n := n) s) ⊤ volume :=
  memLp_top_of_bound (continuous_wC s).aestronglyMeasurable 1
    (ae_of_all _ fun y => norm_wC_le_one hs y)

/-- `s ≤ 0` 时 `‖w_s‖_{L²} ≤ 1`，用于 (i) 的范数估计。 -/
theorem norm_toLp_wC_le_one {s : ℝ} (hs : s ≤ 0) :
    ‖(memLp_wC_top (n := n) hs).toLp (wC (n := n) s)‖ ≤ 1 := by
  rw [Lp.norm_toLp]
  have hb : eLpNorm (wC (n := n) s) ⊤ (volume : Measure (fourierEuc n)) ≤ 1 := by
    have h1 := eLpNorm_le_of_ae_bound (μ := volume) (f := wC (n := n) s) (p := ⊤) (C := 1)
      (continuous_wC s).aestronglyMeasurable (ae_of_all _ fun y => norm_wC_le_one hs y)
    simpa using h1
  calc (eLpNorm (wC (n := n) s) ⊤ (volume : Measure (fourierEuc n))).toReal
      ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hb
    _ = 1 := by norm_num

/-- `s ≤ 0` 时，`w_s` 乘在 `L²` 元素上不增范数。 -/
theorem norm_lpSMul_wC_le {t : ℝ} (ht : t ≤ 0)
    (g : Lp ℂ 2 (volume : Measure (fourierEuc n))) :
    ‖((memLp_wC_top (n := n) ht).toLp (wC (n := n) t) • g :
      Lp ℂ 2 (volume : Measure (fourierEuc n)))‖ ≤ ‖g‖ := by
  calc ‖((memLp_wC_top (n := n) ht).toLp (wC (n := n) t) • g :
        Lp ℂ 2 (volume : Measure (fourierEuc n)))‖
      ≤ ‖(memLp_wC_top (n := n) ht).toLp (wC (n := n) t)‖ * ‖g‖ :=
        Lp.norm_smul_le (p := ⊤) (q := 2) (r := 2) _ _
    _ ≤ 1 * ‖g‖ := by
        gcongr
        exact norm_toLp_wC_le_one ht
    _ = ‖g‖ := one_mul _

/-! ## (i) 单调性（LaTeX 650–653、670） -/

/-- `hsLp` 的特征性质（复值 Bessel 权 `wC` 形式，与 `hsLp_spec` 只是记号的差别）。 -/
theorem hsLp_spec_wC (s : ℝ) (f : 𝓢'(fourierEuc n, ℂ)) (hf : MemHsDist s f) :
    TemperedDistribution.smulLeftCLM ℂ (wC (n := n) s) (𝓕 f) =
      (hsLp s f hf : 𝓢'(fourierEuc n, ℂ)) := by
  rw [wC_eq_fun]
  exact hsLp_spec s f hf

/-- **`hsLp` 由它的特征性质唯一确定**：若 `G : L²` 的分布等于 `w_s 𝓕f`，则 `G = hsLp s f hf`。 -/
theorem hsLp_eq_of_spec {s : ℝ} {f : 𝓢'(fourierEuc n, ℂ)} (hf : MemHsDist s f)
    {G : Lp ℂ 2 (volume : Measure (fourierEuc n))}
    (hG : TemperedDistribution.smulLeftCLM ℂ (wC (n := n) s) (𝓕 f) =
      (G : 𝓢'(fourierEuc n, ℂ))) :
    hsLp s f hf = G := by
  refine LinearMap.ker_eq_bot.mp
    (MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot (E := fourierEuc n) (F := ℂ)
      (μ := volume) (p := 2)) ?_
  show Lp.toTemperedDistribution (hsLp s f hf) = Lp.toTemperedDistribution G
  rw [← hsLp_spec_wC s f hf]
  exact hG

/-- `w_{s'} = w_{s'-s}·w_s` 在 `smulLeftCLM` 层面的形式。 -/
theorem smulLeftCLM_wC_comp (s s' : ℝ) (f : 𝓢'(fourierEuc n, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (wC (n := n) (s' - s))
        (TemperedDistribution.smulLeftCLM ℂ (wC (n := n) s) (𝓕 f)) =
      TemperedDistribution.smulLeftCLM ℂ (wC (n := n) s') (𝓕 f) := by
  rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
    (hasTemperateGrowth_wC (n := n) s) (hasTemperateGrowth_wC (n := n) (s' - s))]
  congr 2
  funext y
  rw [Pi.mul_apply, wC_mul, show s + (s' - s) = s' from by ring]

/-- **`theorem:ch05-Hs基本性质`(i) 的集合部分**：`s' ≤ s ⇒ H^s(ℝⁿ) ⊆ H^{s'}(ℝⁿ)`。

对应 LaTeX 第 670 行：「`w_s û ∈ L²` 蕴含 `w_{s'} û ∈ L²`」。 -/
theorem memHsDist_mono {s s' : ℝ} (h : s' ≤ s) {f : 𝓢'(fourierEuc n, ℂ)}
    (hf : MemHsDist s f) : MemHsDist s' f :=
  memHs_mono h hf

/-- **(i) 的关键等式**：`w_{s'} û` 的 `L²` 类恰是 `w_{s'-s} · (w_s û)`。

两个 `L²` 类的分布都等于 `w_{s'}𝓕u = w_{s'-s}·(w_s𝓕u)`，由 `Lp → 𝓢'` 的单射性它们相等。 -/
theorem hsLp_mono_eq {s s' : ℝ} (h : s' ≤ s) {f : 𝓢'(fourierEuc n, ℂ)}
    (hf : MemHsDist s f) (hf' : MemHsDist s' f) :
    hsLp s' f hf' =
      (memLp_wC_top (n := n) (show s' - s ≤ 0 by linarith)).toLp (wC (n := n) (s' - s)) •
        hsLp s f hf := by
  have hss : s' - s ≤ 0 := by linarith
  refine hsLp_eq_of_spec hf' ?_
  rw [← smulLeftCLM_wC_comp s s' f, hsLp_spec_wC s f hf,
    ← MeasureTheory.Lp.toTemperedDistribution_smul_eq (p := ⊤) (q := 2) (r := 2)
      (hasTemperateGrowth_wC (n := n) (s' - s)) (memLp_wC_top hss) (hsLp s f hf)]

/-- **`theorem:ch05-Hs基本性质`(i) 的范数部分**（`\eqref{eq:ch05-Hs-单调}`）：
`s' ≤ s ⇒ ‖u‖_{H^{s'}(ℝⁿ)} ≤ ‖u‖_{H^s(ℝⁿ)}`。

对应 LaTeX 第 670 行：「`|w_{s'}û| ≤ |w_sû|` 逐点成立，于是 …… `\eqref{eq:ch05-Hs-单调}` 成立」。 -/
theorem hs_norm_mono {s s' : ℝ} (h : s' ≤ s) {f : 𝓢'(fourierEuc n, ℂ)}
    (hf : MemHsDist s f) (hf' : MemHsDist s' f) :
    hsNorm s' f hf' ≤ hsNorm s f hf := by
  have hss : s' - s ≤ 0 := by linarith
  rw [hsNorm, hsNorm, hsLp_mono_eq h hf hf']
  exact norm_lpSMul_wC_le hss (hsLp s f hf)

/-! ## (ii) 范数公理（LaTeX 654–662、672） -/

/-- **`theorem:ch05-Hs基本性质`(ii) 的第一步**：`‖u‖_{H^s} = ‖Φ_s u‖_{L²}`。
这里 `Φ_s u = u.toLp`，而 `u.toLp = 𝓕⁻(w_s û)`（结构域 `bessel_toDistr_eq_toLp`）；因 `𝓕⁻` 在 `L²` 上是等距，`‖u.toLp‖ = ‖w_s û‖_{L²}`，这正是 `eq:ch05-Hs-范数`。 -/
theorem hs_norm_eq_toLp (s : ℝ) (u : HSpace n s) : ‖u‖ = ‖u.toLp‖ :=
  (BesselPotentialSpace.norm_toLp_eq u).symm

/-- **`theorem:ch05-Hs基本性质`(ii)**（`\eqref{eq:ch05-Hs-范数公理}`）：
`eq:ch05-Hs-范数` 是 `H^s(ℝⁿ)` 上的范数，即

`‖u‖ ≥ 0`；`‖u‖ = 0 ⟺ u = 0`；`‖cu‖ = |c|‖u‖`；`‖u+v‖ ≤ ‖u‖ + ‖v‖`。

笔记第 672 行的证明：`Φ_s` 线性且 `‖u‖_{H^s} = ‖Φ_s u‖_{L²}`，故除正定性外的公理立即成立；
`‖u‖ = 0 ⇒ Φ_s u = 0 ⇒ w_s û = 0 ⇒ û = 0 ⇒ u = 0`。
在 Lean 中 `Φ_s` 是线性等距同构 `toLpₗᵢ`，正定性由它的单射性给出。 -/
theorem hs_norm_axioms (s : ℝ) :
    (∀ u : HSpace n s, 0 ≤ ‖u‖) ∧
      (∀ u : HSpace n s, ‖u‖ = 0 ↔ u = 0) ∧
        (∀ (c : ℂ) (u : HSpace n s), ‖c • u‖ = ‖c‖ * ‖u‖) ∧
          (∀ u v : HSpace n s, ‖u + v‖ ≤ ‖u‖ + ‖v‖) := by
  refine ⟨fun u => norm_nonneg u, fun u => ?_, fun c u => norm_smul c u, fun u v => norm_add_le u v⟩
  -- 正定性：`‖u‖ = 0 ⇒ u.toLp = 0 ⇒ u = 0`（`toLp` 单射）
  constructor
  · intro h
    have h0 : u.toLp = 0 := by
      have h1 := hs_norm_eq_toLp s u
      rw [h] at h1
      exact norm_eq_zero.mp h1.symm
    exact BesselPotentialSpace.injective_toLp (EuclideanSpace ℝ (Fin n)) ℂ s 2 (by
      rw [h0, BesselPotentialSpace.toLp_zero])
  · intro h
    rw [h]
    exact norm_zero

/-- **`theorem:ch05-Hs基本性质`(ii) 的正定性**（`\eqref{eq:ch05-Hs-范数公理}` 的第二式）。 -/
theorem hs_norm_eq_zero_iff (s : ℝ) (u : HSpace n s) : ‖u‖ = 0 ↔ u = 0 :=
  (hs_norm_axioms s).2.1 u

/-! ## 两种范数写法的一致性 -/

/-- '+chr(96)+'hsLp s u.toDistr'+chr(96)+' 就是 '+chr(96)+'𝓕(u.toLp)'+chr(96)+'，即 '+chr(96)+'w_s û'+chr(96)+' 与 '+chr(96)+'𝓕(Φ_s u)'+chr(96)+' 是同一个 '+chr(96)+'L²'+chr(96)+' 类。 -/
theorem hsLp_eq_fourier_toLp (s : ℝ) (u : HSpace n s) :
    hsLp s u.toDistr u.memSobolev_toDistr = 𝓕 u.toLp := by
  have h := TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply
    (E := fourierEuc n) (F := ℂ) s (u.toDistr : 𝓢'(fourierEuc n, ℂ))
  rw [u.bessel_toDistr_eq_toLp] at h
  have h2 : TemperedDistribution.smulLeftCLM ℂ (wC (n := n) s)
        (𝓕 (u.toDistr : 𝓢'(fourierEuc n, ℂ))) =
      𝓕 (u.toLp : 𝓢'(fourierEuc n, ℂ)) := by
    rw [wC_eq_fun]
    simpa only [besselWeight] using h.symm
  refine LinearMap.ker_eq_bot.mp
    (MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot (E := fourierEuc n) (F := ℂ)
      (μ := volume) (p := 2)) ?_
  show Lp.toTemperedDistribution (hsLp s u.toDistr u.memSobolev_toDistr) =
    Lp.toTemperedDistribution (𝓕 u.toLp)
  rw [← hsLp_spec_wC s u.toDistr u.memSobolev_toDistr, h2,
    Lp.fourier_toTemperedDistribution_eq]

/-- **'+chr(96)+'eq:ch05-Hs-范数'+chr(96)+' 的两种写法一致**：'+chr(96)+'‖u‖_{H^s} = ‖w_s û‖_{L²}'+chr(96)+'
与打包空间 '+chr(96)+'H^s'+chr(96)+' 的范数相同（二者相差 '+chr(96)+'L²'+chr(96)+' 上的 '+chr(96)+'𝓕⁻'+chr(96)+'，它是等距）。 -/
theorem hsNorm_eq_norm_hspace (s : ℝ) (u : HSpace n s) :
    hsNorm s u.toDistr u.memSobolev_toDistr = ‖u‖ := by
  rw [hsNorm, hsLp_eq_fourier_toLp s u, ← BesselPotentialSpace.norm_toLp_eq u]
  exact Lp.norm_fourier_eq _


end

end LeanProject.PDE
