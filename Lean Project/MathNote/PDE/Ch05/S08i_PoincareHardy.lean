import MathNote.PDE.Ch05.S07c_BallBoundary
import MathNote.PDE.Ch05.S07c_RellichCase3
import MathNote.PDE.Ch05.S07b_RellichKondrachov
import MathNote.PDE.Ch05.S07d_RellichAll
import MathNote.PDE.Ch05.S08e_BMO
import MathNote.PDE.WeakDeriv.ZeroGradient
import MathNote.PDE.WeakDeriv.SobolevInftyLocComplete
import MathNote.PDE.Approximation.CompositionWkp
import MathNote.PDE.AdditionalTopics.AdditionalTopics

/-!
# 第 5 章 §8 附加课题（续）：Poincaré、球上 Poincaré、`W^{1,n} ↪ BMO`、Hardy

对应 LaTeX：`LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/Chapter-05/section-08.tex`。

本文件承载 §8 的 `theorem:ch05-Poincare`（`ch05_poincareInequality`）与
`theorem:W1n嵌入BMO`（`w1n_embedding_bmo`）；球上 Poincaré 的主声明在
`S08j_BallHardy.lean`，Hardy 的完整证明在 `S08k`–`S08p`。逐环境的笔记 label ↔ Lean
声明对照（含行号与六条标准判定）以 `Ch05/ENV_AUDIT.md` §8（v4）为权威来源。

## 约定

* 右端的 `‖Du‖_{L^p}` 用逐坐标弱导数 `L^p` 半范数之和
  `weakGradENormLoc` 表示；它与 Euclid 范数 `|Du|` 的 `L^p` 范数
  在 `ℝⁿ` 上只差一个只依赖 `n` 的因子（`‖·‖_1 ≤ √n ‖·‖_2 ≤ √n ‖·‖_1`），
  而本节的常数本来就只要求「存在只依赖 `n,p,U` 的常数」。
* `C¹` 边界用 `IsCkBoundary U 1`（`S07` 的口径）。
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## 弱梯度的 `L^p` 半范数（局部载体） -/

/-- 弱梯度的 `L^p(Ω)` 半范数之和：`∑_i ‖D_i u‖_{L^p(Ω)}`。

与 `SobolevExp.lean` 的全局版 `sobolevIneq.weakGradENorm` 平行，载体换成
`extMemWkpOnLoc`。取 `extWkpJetOf h` 的代表；换代表只差一个 a.e. 相等。 -/
noncomputable def weakGradENormLoc (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (h : extMemWkpOnLoc p 1 Ω u) : ℝ≥0∞ :=
  ∑ i : Fin n, eLpNorm ((extWkpJetOf h).jet [i]) p (volume.restrict Ω)

/-- 用任意射流计算 `weakGradENormLoc`。 -/
theorem weakGradENormLoc_eq_jet {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) (hp : 1 ≤ p)
    (h : extMemWkpOnLoc p 1 Ω u) (J : ExtWkpJet p 1 Ω u) :
    weakGradENormLoc p Ω u h
      = ∑ i : Fin n, eLpNorm (J.jet [i]) p (volume.restrict Ω) := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact eLpNorm_congr_ae (ExtWkpJet.eq_jet hΩ hp (extWkpJetOf h) J [i] (by simp))

/-- `weakGradENormLoc` 有限。 -/
theorem weakGradENormLoc_lt_top {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : extMemWkpOnLoc p 1 Ω u) :
    weakGradENormLoc p Ω u h < ⊤ := by
  rw [weakGradENormLoc, ENNReal.sum_lt_top]
  intro i _
  exact ((extWkpJetOf h).memLp [i] (by simp)).eLpNorm_lt_top

/-! ## 常函数的射流 -/

/-- 常函数 `fun _ => c` 在开集 `Ω` 上的射流：零阶为 `c`，正阶全为 `0`。 -/
def constJet {p : ℝ≥0∞} (c : ℝ) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure (volume.restrict Ω)] (hp : 1 ≤ p) :
    ExtWkpJet p k Ω (fun _ => c) where
  jet is := if is = [] then fun _ => c else 0
  nil := by simp
  memLp is his := by
    by_cases h : is = []
    · subst h
      simpa using (memLp_const (μ := volume.restrict Ω) c : MemLp (fun _ => c) p _)
    · have h0 : (if is = [] then (fun _ => c) else (0 : EuclideanSpace ℝ (Fin n) → ℝ)) = 0 := by
        simp [h]
      rw [h0]
      exact memLp_const (μ := volume.restrict Ω) 0
  step is i hle := by
    by_cases h : is = []
    · subst h
      have hjet : (if ([i] : MultiIndex n) = [] then (fun _ => c) else
          (0 : EuclideanSpace ℝ (Fin n) → ℝ)) = 0 := by simp
      rw [hjet]
      exact extHasWeakDerivOn.of_hasWeakDeriv (hasWeakDeriv_const c i)
    · have h1 : (if is = [] then (fun _ => c) else
          (0 : EuclideanSpace ℝ (Fin n) → ℝ)) = 0 := by simp [h]
      have h2 : (if (i :: is) = [] then (fun _ => c) else
          (0 : EuclideanSpace ℝ (Fin n) → ℝ)) = 0 := by simp
      rw [h1, h2]
      exact extHasWeakDerivOn.of_hasWeakDeriv (hasWeakDeriv_zero i)

/-- 常函数射流的正阶导数为 `0`。 -/
theorem constJet_jet_cons {p : ℝ≥0∞} (c : ℝ) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure (volume.restrict Ω)] (hp : 1 ≤ p) (i : Fin n) (is : MultiIndex n) :
    (constJet (n := n) c k Ω hp).jet (i :: is) = 0 := by
  simp [constJet]

/-- 常函数射流的零阶为 `c`。 -/
theorem constJet_jet_nil {p : ℝ≥0∞} (c : ℝ) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure (volume.restrict Ω)] (hp : 1 ≤ p) :
    (constJet (n := n) c k Ω hp).jet [] = fun _ => c := by
  simp [constJet]

/-- 有限测度区域上的常函数属于局部 `W^{k,p}`。 -/
theorem extMemWkpOnLoc_const {p : ℝ≥0∞} (hp : 1 ≤ p) (c : ℝ) (k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure (volume.restrict Ω)] :
    extMemWkpOnLoc p k Ω (fun _ => c) :=
  extMemWkpOnLoc.of_memWkpOn (memWkpOn_const c p k Ω)

/-! ## 平移与伸缩的弱梯度半范数 -/

/-- **`weakGradENormLoc` 在「减去常数再乘常数」下的齐次性**：
`weakGradENormLoc (c • (u - m)) = |c| · weakGradENormLoc u`。

证明用射流：常函数的射流正阶为零（`constJet_jet_cons`），故减法不改变正阶，
数乘把每一阶乘 `c`，再用 `eLpNorm` 的齐次性。 -/
theorem weakGradENormLoc_const_mul_sub {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    [IsFiniteMeasure (volume.restrict U)]
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p 1 U u)
    (m c : ℝ) (h : extMemWkpOnLoc p 1 U (fun x => c * (u x - m))) :
    weakGradENormLoc p U (fun x => c * (u x - m)) h
      = ENNReal.ofReal |c| * weakGradENormLoc p U u hu := by
  classical
  let J : ExtWkpJet p 1 U u := extWkpJetOf hu
  let K : ExtWkpJet p 1 U (fun _ => m) := constJet m 1 U hp1
  let V : ExtWkpJet p 1 U (fun x => c * (u x - m)) :=
    (J.sub hp1 K).const_mul hp1 c
  have hVjet : ∀ i : Fin n, V.jet [i] = fun x => c * J.jet [i] x := by
    intro i
    funext x
    show c * (J.jet [i] x - K.jet [i] x) = c * J.jet [i] x
    have hKjet : K.jet [i] = 0 := by
      show (constJet m 1 U hp1).jet [i] = 0
      exact constJet_jet_cons m 1 U hp1 i []
    rw [hKjet]
    simp
  calc weakGradENormLoc p U (fun x => c * (u x - m)) h
      = ∑ i : Fin n, eLpNorm (V.jet [i]) p (volume.restrict U) :=
        weakGradENormLoc_eq_jet hUo hp1 h V
    _ = ∑ i : Fin n, eLpNorm (fun x => c * J.jet [i] x) p (volume.restrict U) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hVjet i]
    _ = ∑ i : Fin n, ENNReal.ofReal |c| * eLpNorm (J.jet [i]) p (volume.restrict U) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hsm : (fun x : EuclideanSpace ℝ (Fin n) => c * J.jet [i] x)
            = c • (J.jet [i]) := rfl
        rw [hsm, eLpNorm_const_smul]
        congr 1
        rw [← ofReal_norm c, Real.norm_eq_abs]
    _ = ENNReal.ofReal |c|
          * ∑ i : Fin n, eLpNorm (J.jet [i]) p (volume.restrict U) := by
        rw [Finset.mul_sum]
    _ = ENNReal.ofReal |c| * weakGradENormLoc p U u hu := by
        rw [weakGradENormLoc_eq_jet hUo hp1 hu J]

/-! ## 平均数的数乘与归一化 -/

/-- 集合平均对常数因子线性。 -/
theorem setAverage_const_mul {U : Set (EuclideanSpace ℝ (Fin n))} (c : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} :
    ⨍ x in U, c * g x = c * ⨍ x in U, g x := by
  rw [setAverage_eq, setAverage_eq, integral_const_mul]
  simp only [smul_eq_mul]
  ring

/-- `ofReal (N.toReal)⁻¹ * N = 1`（`N ≠ 0, ⊤`）。 -/
theorem ofReal_inv_mul_self {N : ℝ≥0∞} (h0 : N ≠ 0) (ht : N ≠ ⊤) :
    ENNReal.ofReal ((N.toReal)⁻¹) * N = 1 := by
  calc ENNReal.ofReal ((N.toReal)⁻¹) * N
      = ENNReal.ofReal ((N.toReal)⁻¹) * ENNReal.ofReal N.toReal := by
        rw [ENNReal.ofReal_toReal ht]
    _ = ENNReal.ofReal ((N.toReal)⁻¹ * N.toReal) := by
        rw [ENNReal.ofReal_mul (by positivity)]
    _ = 1 := by
        rw [inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨h0, ht⟩), ENNReal.ofReal_one]

/-- 归一化后梯度的严格不等式：
若 `ofReal (k+1) * D < N`，则 `ofReal (N.toReal)⁻¹ * D < ofReal ((k+1)⁻¹)`。 -/
theorem ofReal_inv_mul_lt_inv {N D : ℝ≥0∞} {k : ℕ}
    (hNt : N ≠ ⊤) (hD : D ≠ ⊤)
    (h : ENNReal.ofReal ((k : ℝ) + 1) * D < N) :
    ENNReal.ofReal ((N.toReal)⁻¹) * D < ENNReal.ofReal (((k : ℝ) + 1)⁻¹) := by
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hprod : ENNReal.ofReal ((k : ℝ) + 1) * D ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD
  have h1 : ((k : ℝ) + 1) * D.toReal < N.toReal := by
    have h' := (ENNReal.toReal_lt_toReal hprod hNt).mpr h
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      using h'
  have hN0 : N ≠ 0 := by
    intro hN0
    rw [hN0] at h
    exact absurd h (not_lt_of_ge zero_le)
  have hNpos : 0 < N.toReal := ENNReal.toReal_pos hN0 hNt
  have hDlt : D.toReal < N.toReal / ((k : ℝ) + 1) := by
    rw [lt_div_iff₀ hkpos]
    nlinarith [h1]
  have hfin : ENNReal.ofReal ((N.toReal)⁻¹) * D ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD
  refine (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  calc (N.toReal)⁻¹ * D.toReal
      < (N.toReal)⁻¹ * (N.toReal / ((k : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left hDlt (by positivity)
    _ = ((k : ℝ) + 1)⁻¹ := by
        field_simp [hNpos.ne']

/-! ## 有界开集的测度与平均数 -/

/-- 有界集的限制测度有限。 -/
theorem isFiniteMeasure_restrict_of_isBounded {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUb : Bornology.IsBounded U) : IsFiniteMeasure (volume.restrict U) := by
  constructor
  rw [Measure.restrict_apply_univ]
  obtain ⟨R, hR⟩ := hUb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  exact lt_of_le_of_lt (measure_mono hR)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).measure_lt_top

/-- 非空开集的体积为正。 -/
theorem volume_pos_of_isOpen_nonempty {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUne : U.Nonempty) : 0 < volume U :=
  hUo.measure_pos volume hUne

/-- 平均为零 ⟺ 积分为零（非零有限测度）。 -/
theorem setAverage_eq_zero_iff_integral_eq_zero {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤) {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    ⨍ x in U, f x = 0 ↔ ∫ x in U, f x = 0 := by
  have hpos : (volume.real U) ≠ 0 := by
    simp only [measureReal_def]
    exact (ENNReal.toReal_ne_zero.mpr ⟨hU0, hUt⟩)
  rw [setAverage_eq, smul_eq_mul]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 (inv_ne_zero hpos)
    · exact h1
  · intro h
    rw [h, mul_zero]

/-- **`L^p` 收敛推出积分收敛**（有限测度）。

若 `f k → F` 于 `L^p(U)`，则 `∫_U f k → ∫_U F`。 -/
theorem tendsto_setIntegral_of_tendsto_eLpNorm {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ k, MemLp (f k) p (volume.restrict U))
    (hF : MemLp F p (volume.restrict U))
    (h : Tendsto (fun k => eLpNorm (fun x => f k x - F x) p (volume.restrict U))
      atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in U, f k x) atTop (𝓝 (∫ x in U, F x)) := by
  classical
  haveI : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hUt⟩
  have hmem : ∀ k, MemLp (fun x => f k x - F x) p (volume.restrict U) :=
    fun k => (hf k).sub hF
  have hint : ∀ k, IntegrableOn (fun x => f k x - F x) U volume :=
    fun k => (hmem k).integrable hp1
  -- `L^p` 范数（`.toReal`）趋于 0
  have htoReal : Tendsto
      (fun k => (eLpNorm (fun x => f k x - F x) p (volume.restrict U)).toReal)
      atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp h
  -- 有限测度上的 `L¹ ≤ L^p · |U|^{1-1/p}`
  have hK : ∀ k, ∫ x in U, |f k x - F x|
      ≤ (eLpNorm (fun x => f k x - F x) p (volume.restrict U)).toReal
          * (volume U).toReal ^ (1 - 1 / p.toReal) := by
    intro k
    have hmeas : AEStronglyMeasurable (fun x => f k x - F x) (volume.restrict U) :=
      (hmem k).aestronglyMeasurable
    have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict U) (f := fun x => f k x - F x) hp1 hmeas
    -- 左边 `eLpNorm … 1 = ofReal ∫ |…|`
    have hL1 : eLpNorm (fun x => f k x - F x) 1 (volume.restrict U)
        = ENNReal.ofReal (∫ x in U, |f k x - F x|) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hmeas]
      have := ofReal_integral_norm_eq_lintegral_eNorm (μ := volume.restrict U)
        (f := fun x => f k x - F x) (hint k)
      simpa [Real.norm_eq_abs] using this.symm
    rw [hL1] at hcmp
    have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) = 1 - 1 / p.toReal := by
      simp
    rw [hexp, Measure.restrict_apply_univ] at hcmp
    have hfin : eLpNorm (fun x => f k x - F x) p (volume.restrict U) ≠ ⊤ :=
      (hmem k).eLpNorm_lt_top.ne
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin
      (ENNReal.rpow_ne_top_of_ne_zero hU0 hUt)) hcmp
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ ∫ x in U, |f k x - F x|),
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at h1
    exact h1
  have hlim : Tendsto (fun k => ∫ x in U, |f k x - F x|) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => integral_nonneg (fun x => abs_nonneg _)) hK ?_
    simpa using htoReal.mul (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (volume U).toReal ^ (1 - 1 / p.toReal)) atTop
        (𝓝 ((volume U).toReal ^ (1 - 1 / p.toReal))))
  have hzero : Tendsto (fun k => ∫ x in U, (f k x - F x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) hlim
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := volume.restrict U) (fun x => f k x - F x)
  -- `∫ f k - ∫ F = ∫ (f k - F)`
  have hsplit : ∀ k, (∫ x in U, f k x) - ∫ x in U, F x
      = ∫ x in U, (f k x - F x) := by
    intro k
    exact (integral_sub ((hf k).integrable hp1) (hF.integrable hp1)).symm
  have hsum : Tendsto
      (fun k => (∫ x in U, F x) + ∫ x in U, (f k x - F x)) atTop (𝓝 ((∫ x in U, F x) + 0)) :=
    tendsto_const_nhds.add hzero
  have hfun : (fun k => (∫ x in U, F x) + ∫ x in U, (f k x - F x))
      = fun k => ∫ x in U, f k x := by
    funext k
    linarith [hsplit k]
  rw [hfun] at hsum
  simpa using hsum

end


/-- 弱梯度半范数与成员性证明的选取无关。 -/
theorem weakGradENormLoc_proof_irrel {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hp : 1 ≤ p) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h h' : extMemWkpOnLoc p 1 Ω u) :
    weakGradENormLoc p Ω u h = weakGradENormLoc p Ω u h' := by
  rw [weakGradENormLoc_eq_jet hΩ hp h (extWkpJetOf h')]

set_option maxHeartbeats 4000000 in
/-- **Poincaré 不等式（Rellich 反证部分）**。

笔记 `theorem:ch05-Poincare` 的证明（`section-08.tex` 第 20–55 行）：
假设结论不成立，取 `u_k` 使 `‖u_k-(u_k)_U‖_{L^p} > k‖Du_k‖_{L^p}`，
归一化 `v_k := (u_k-(u_k)_U)/‖u_k-(u_k)_U‖_{L^p}`，则 `(v_k)_U = 0`、`‖v_k‖_{L^p}=1`、
`‖Dv_k‖_{L^p}<1/k`。由 Rellich–Kondrachov 取子列 `v_{k_j}→v` 于 `L^p`，
则 `(v)_U=0`、`‖v‖_{L^p}=1`，且弱导数取极限得 `Dv=0`；由连通性 `v` 为常数，
与 `(v)_U=0`、`‖v‖_{L^p}=1` 矛盾。

本定理把 Rellich 紧性作为假设 `hRk : RkEmbedding p p U` 传入。 -/
theorem poincare_of_rellich [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : IsConnected U)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hRk : Ch05.RkEmbedding p p U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc p 1 U u),
      eLpNorm (fun x => u x - ⨍ y in U, u y) p (volume.restrict U)
        ≤ ENNReal.ofReal C * weakGradENormLoc p U u hu := by
  classical
  haveI hfin : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict_of_isBounded hUb
  have hU0 : volume U ≠ 0 := (volume_pos_of_isOpen_nonempty hUo hUc.1).ne'
  have hUt : volume U ≠ ⊤ := by
    simpa [Measure.restrict_apply_univ] using hfin.measure_univ_lt_top.ne
  by_contra hno
  -- 结论不成立 ⟹ 对每个 `C > 0` 存在反例
  have hfail : ∀ C : ℝ, 0 < C → ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc p 1 U u),
      ENNReal.ofReal C * weakGradENormLoc p U u hu
        < eLpNorm (fun x => u x - ⨍ y in U, u y) p (volume.restrict U) := by
    intro C hC
    by_contra hcon
    exact hno ⟨C, hC, fun u hu => by
      by_contra hlt
      exact hcon ⟨u, hu, not_le.mp hlt⟩⟩
  -- 取反例序列 `u_k`（常数 `k+1`）
  choose u hu hlt using fun k : ℕ => hfail ((k : ℝ) + 1) (by positivity)
  -- 记 `N_k`、`c_k`、`v_k`
  let mean : ℕ → ℝ := fun k => ⨍ y in U, u k y
  let N : ℕ → ℝ≥0∞ := fun k =>
    eLpNorm (fun x => u k x - mean k) p (volume.restrict U)
  let c : ℕ → ℝ := fun k => (N k).toReal⁻¹
  let v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k x => c k * (u k x - mean k)
  -- 成员性：`u_k ∈ L^p`、`u_k - mean_k ∈ W^{1,p}`、`v_k ∈ W^{1,p}`
  have huLp : ∀ k, MemLp (u k) p (volume.restrict U) := by
    intro k
    obtain ⟨g, hg, hgm⟩ := (hu k) [] (by simp)
    have hgu : g = u k := hg
    rwa [hgu] at hgm
  have hmem : ∀ k, MemLp (fun x => u k x - mean k) p (volume.restrict U) :=
    fun k => (huLp k).sub (memLp_const (μ := volume.restrict U) (mean k))
  have hNtop : ∀ k, N k ≠ ⊤ := fun k => (hmem k).eLpNorm_lt_top.ne
  have hNpos : ∀ k, N k ≠ 0 := by
    intro k
    have h := hlt k
    exact ne_of_gt (lt_of_le_of_lt (zero_le) h)
  have hconst : ∀ k, extMemWkpOnLoc p 1 U (fun _ : EuclideanSpace ℝ (Fin n) => mean k) :=
    fun k => extMemWkpOnLoc_const hp1 (mean k) 1 U
  have hsub : ∀ k, extMemWkpOnLoc p 1 U (fun x => u k x - mean k) :=
    fun k => (hu k).sub hp1 (hconst k)
  have hv : ∀ k, extMemWkpOnLoc p 1 U (v k) :=
    fun k => (hsub k).const_mul hp1 (c k)
  have hvLp : ∀ k, MemLp (v k) p (volume.restrict U) := by
    intro k
    obtain ⟨g, hg, hgm⟩ := (hv k) [] (by simp)
    have hgv : g = v k := hg
    rwa [hgv] at hgm
  -- 归一化：平均为 0
  have hmean : ∀ k, ⨍ x in U, v k x = 0 := by
    intro k
    show ⨍ x in U, c k * (u k x - mean k) = 0
    rw [setAverage_const_mul]
    have h1 : IntegrableOn (u k) U volume := (huLp k).integrable hp1
    have h2 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => mean k) U volume :=
      integrableOn_const (C := mean k) hUt
    have hsubavg : ⨍ x in U, (u k x - mean k)
        = (⨍ x in U, u k x) - ⨍ x in U, (fun _ : EuclideanSpace ℝ (Fin n) => mean k) x :=
      setAverage_sub h1 h2
    have hcst : ⨍ x in U, (fun _ : EuclideanSpace ℝ (Fin n) => mean k) x = mean k :=
      setAverage_const hU0 hUt (mean k)
    rw [hsubavg, hcst]
    ring
  -- 归一化：`L^p` 范数为 1
  have hnorm : ∀ k, eLpNorm (v k) p (volume.restrict U) = 1 := by
    intro k
    show eLpNorm (fun x => c k * (u k x - mean k)) p (volume.restrict U) = 1
    have hsm : (fun x => c k * (u k x - mean k))
        = c k • (fun x => u k x - mean k) := rfl
    rw [hsm, eLpNorm_const_smul]
    have hc : ‖c k‖ₑ = ENNReal.ofReal (c k) := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ c k)]
    rw [hc]
    exact ofReal_inv_mul_self (hNpos k) (hNtop k)
  -- 归一化：梯度趋于 0
  have hgrad : ∀ k, weakGradENormLoc p U (v k) (hv k)
      < ENNReal.ofReal (((k : ℝ) + 1)⁻¹) := by
    intro k
    have hDtop : weakGradENormLoc p U (u k) (hu k) ≠ ⊤ :=
      (weakGradENormLoc_lt_top (hu k)).ne
    have hscale : weakGradENormLoc p U (fun x => c k * (u k x - mean k)) (hv k)
        = ENNReal.ofReal |c k| * weakGradENormLoc p U (u k) (hu k) :=
      weakGradENormLoc_const_mul_sub hp1 hUo (hu k) (mean k) (c k) (hv k)
    rw [hscale]
    have hcabs : ENNReal.ofReal |c k| = ENNReal.ofReal (c k) := by
      rw [abs_of_nonneg (by positivity : 0 ≤ c k)]
    rw [hcabs]
    exact ofReal_inv_mul_lt_inv (hNtop k) hDtop (hlt k)
  -- 有界性（Rellich 的紧性前提）
  have hbdd : ∃ C : ℝ, ∀ k (h : extMemWkpOnLoc p 1 U (v k)),
      wkpENormLoc p 1 U (v k) h ≤ ENNReal.ofReal C := by
    refine ⟨2, fun k h => ?_⟩
    have hjet := wkpENormLoc_eq_jet hUo hp1 h (extWkpJetOf h)
    rw [hjet, wkpENormLocJet, sum_listsUpTo_one]
    have hnil : (extWkpJetOf h).jet [] = v k := ExtWkpJet.nil (extWkpJetOf h)
    have hsum : (∑ i : Fin n, eLpNorm ((extWkpJetOf h).jet [i]) p (volume.restrict U))
        = weakGradENormLoc p U (v k) h := rfl
    rw [hnil, hsum, hnorm k]
    have hgradh : weakGradENormLoc p U (v k) h
        < ENNReal.ofReal (((k : ℝ) + 1)⁻¹) := by
      rw [weakGradENormLoc_proof_irrel hUo hp1 h (hv k)]
      exact hgrad k
    calc (1 : ℝ≥0∞) + weakGradENormLoc p U (v k) h
        ≤ 1 + 1 := by
          gcongr
          refine le_of_lt (lt_of_lt_of_le hgradh ?_)
          have hle : ((k : ℝ) + 1)⁻¹ ≤ 1 := by
            rw [inv_le_one_iff₀]
            right
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero k)
          simpa using (ENNReal.ofReal_le_ofReal hle :
            ENNReal.ofReal (((k : ℝ) + 1)⁻¹) ≤ ENNReal.ofReal (1 : ℝ))
      _ = ENNReal.ofReal 2 := by norm_num
  -- Rellich：取子列在 L^p 中收敛
  obtain ⟨vlim, sub, hsubmono, hvlim, htend⟩ := hRk.2 v hv hbdd
  -- `v_{k_j}` 的积分恒为 0 ⟹ 极限积分为 0
  have hintzero : ∀ k, ∫ x in U, v k x = 0 :=
    fun k => (setAverage_eq_zero_iff_integral_eq_zero hU0 hUt).mp (hmean k)
  have hinttend : Tendsto (fun j => ∫ x in U, v (sub j) x) atTop (𝓝 (∫ x in U, vlim x)) :=
    tendsto_setIntegral_of_tendsto_eLpNorm hp1 hU0 hUt
      (fun j => hvLp (sub j)) hvlim htend
  have hconstzero : (fun j => ∫ x in U, v (sub j) x) = fun _ => 0 := by
    funext j
    exact hintzero (sub j)
  have hlimzero : ∫ x in U, vlim x = 0 := by
    rw [hconstzero] at hinttend
    exact tendsto_nhds_unique hinttend tendsto_const_nhds
  -- `‖v_{k_j}‖ = 1` ⟹ `‖v‖ = 1`
  have hnormtend : Tendsto (fun j => eLpNorm (v (sub j)) p (volume.restrict U)) atTop (𝓝 1) := by
    have hc : (fun j => eLpNorm (v (sub j)) p (volume.restrict U)) = fun _ => 1 := by
      funext j
      exact hnorm (sub j)
    rw [hc]
    exact tendsto_const_nhds
  have hnegtend : Tendsto (fun j => eLpNorm (fun x => v (sub j) x - vlim x) p
      (volume.restrict U)) atTop (𝓝 0) := htend
  have hnormlim : eLpNorm vlim p (volume.restrict U) = 1 := by
    apply le_antisymm
    · -- `‖vlim‖ ≤ lim ‖v_j - vlim‖ + lim ‖v_j‖ = 1`
      have hb : ∀ j, eLpNorm vlim p (volume.restrict U)
          ≤ eLpNorm (fun x => vlim x - v (sub j) x) p (volume.restrict U)
              + eLpNorm (v (sub j)) p (volume.restrict U) := by
        intro j
        have h := eLpNorm_add_le (μ := volume.restrict U)
          (f := fun x => vlim x - v (sub j) x) (g := v (sub j)) hp1
        have hfun : (fun x => vlim x - v (sub j) x) + v (sub j) = vlim := by
          funext x; simp
        simpa [hfun] using h
      have hRHS : Tendsto (fun j => eLpNorm (fun x => vlim x - v (sub j) x) p
          (volume.restrict U) + eLpNorm (v (sub j)) p (volume.restrict U))
          atTop (𝓝 (0 + 1)) := by
        have h1 : Tendsto (fun j => eLpNorm (fun x => vlim x - v (sub j) x) p
            (volume.restrict U)) atTop (𝓝 0) := by
          have hneg : (fun j => eLpNorm (fun x => vlim x - v (sub j) x) p
              (volume.restrict U))
              = fun j => eLpNorm (fun x => v (sub j) x - vlim x) p (volume.restrict U) := by
            funext j
            rw [show (fun x => vlim x - v (sub j) x) = -(fun x => v (sub j) x - vlim x) by
              funext x; simp, eLpNorm_neg]
          rw [hneg]
          exact hnegtend
        exact h1.add hnormtend
      simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds hRHS hb
    · -- `1 = lim ‖v_j‖ ≤ lim ‖v_j - vlim‖ + ‖vlim‖`
      have hb : ∀ j, (1 : ℝ≥0∞)
          ≤ eLpNorm (fun x => v (sub j) x - vlim x) p (volume.restrict U)
              + eLpNorm vlim p (volume.restrict U) := by
        intro j
        have h := eLpNorm_add_le (μ := volume.restrict U)
          (f := fun x => v (sub j) x - vlim x) (g := vlim) hp1
        have hfun : (fun x => v (sub j) x - vlim x) + vlim = v (sub j) := by
          funext x; simp
        rw [hfun] at h
        rw [← hnorm (sub j)]
        exact h
      have hRHS : Tendsto (fun j => eLpNorm (fun x => v (sub j) x - vlim x) p
          (volume.restrict U) + eLpNorm vlim p (volume.restrict U))
          atTop (𝓝 (0 + eLpNorm vlim p (volume.restrict U))) := hnegtend.add tendsto_const_nhds
      have := le_of_tendsto_of_tendsto' tendsto_const_nhds hRHS hb
      simpa using this
  -- 弱导数取极限：`Dvlim = 0`
  have hgradlim : ∀ i : Fin n, extHasWeakDerivOn vlim 0 U i := by
    intro i
    let g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun j => Classical.choose ((hv (sub j)) [i] (by simp))
    have hgweak : ∀ j, extHasWeakDerivOn (v (sub j)) (g j) U i := by
      intro j
      obtain ⟨h, hh, hg⟩ := (Classical.choose_spec ((hv (sub j)) [i] (by simp))).1
      have hhu : h = v (sub j) := hh
      rwa [hhu] at hg
    have hgmem : ∀ j, MemLp (g j) p (volume.restrict U) :=
      fun j => (Classical.choose_spec ((hv (sub j)) [i] (by simp))).2
    have hgjet : ∀ j, g j = (extWkpJetOf (hv (sub j))).jet [i] := by
      intro j
      simp [g, extWkpJetOf]
    have hbound : ∀ j, eLpNorm (g j) p (volume.restrict U)
        ≤ weakGradENormLoc p U (v (sub j)) (hv (sub j)) := by
      intro j
      rw [hgjet j]
      exact Finset.single_le_sum
        (s := (Finset.univ : Finset (Fin n)))
        (f := fun i' => eLpNorm ((extWkpJetOf (hv (sub j))).jet [i']) p (volume.restrict U))
        (fun i' _ => (zero_le : (0 : ℝ≥0∞) ≤
          eLpNorm ((extWkpJetOf (hv (sub j))).jet [i']) p (volume.restrict U)))
        (Finset.mem_univ i)
    have hsubge : ∀ j, j ≤ sub j := by
      intro j
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
          exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hsubmono (Nat.lt_succ_self j)))
    have hupper : Tendsto (fun j : ℕ => ENNReal.ofReal (((j : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      have hreal : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using ENNReal.tendsto_ofReal hreal
    have hgtend : Tendsto (fun j => eLpNorm (g j - 0) p (volume.restrict U)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (f := fun j => eLpNorm (g j - 0) p (volume.restrict U))
        (g := fun _ => (0 : ℝ≥0∞))
        (h := fun j => ENNReal.ofReal (((j : ℝ) + 1)⁻¹))
        tendsto_const_nhds hupper (fun j => bot_le) (fun j => ?_)
      exact le_of_lt (by
        calc eLpNorm (g j - 0) p (volume.restrict U)
            = eLpNorm (g j) p (volume.restrict U) := by simp
          _ ≤ weakGradENormLoc p U (v (sub j)) (hv (sub j)) := hbound j
          _ < ENNReal.ofReal (((sub j : ℝ) + 1)⁻¹) := hgrad (sub j)
          _ ≤ ENNReal.ofReal (((j : ℝ) + 1)⁻¹) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [inv_le_inv₀ (by positivity) (by positivity)]
              exact_mod_cast Nat.succ_le_succ (hsubge j))
    exact extHasWeakDerivOn.of_tendsto_eLpNorm hp1 hgweak (fun j => hvLp (sub j)) hgmem
      hvlim MemLp.zero htend hgtend
  -- 连通性：`vlim` 为常数
  obtain ⟨cc, hcc⟩ := ae_eq_const_of_memW1p_gradient_eq_zero hp1 hUo hUc.2 hUc.1 hvlim
    (fun i => ⟨0, hgradlim i, MemLp.zero, Filter.EventuallyEq.rfl⟩)
  -- 平均为 0 ⟹ 常数为 0
  have hccint : ∫ x in U, vlim x = (volume U).toReal * cc := by
    rw [integral_congr_ae hcc]
    simp [integral_const, measureReal_def, smul_eq_mul]
  have hvolne : (volume U).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hU0, hUt⟩
  have hcc0 : cc = 0 := by
    have h := hlimzero
    rw [hccint] at h
    exact (mul_eq_zero.mp h).resolve_left hvolne
  -- 常数为 0 与 `‖vlim‖ = 1` 矛盾
  have hnormzero : eLpNorm vlim p (volume.restrict U) = 0 := by
    rw [eLpNorm_eq_zero_iff (by rintro rfl; simp at hp1)]
    filter_upwards [hcc] with x hx
    rw [hx, hcc0]
    rfl
  rw [hnormzero] at hnormlim
  exact zero_ne_one hnormlim

/-! ## `W^{1,n}(ℝⁿ) ↪ BMO` 的定量形式 -/

/-- 全局弱梯度的 `L^p` 半范数之和：`∑_i ‖D_i u‖_{L^p(Ω)}`（全局载体 `MemWkpOn`）。 -/
noncomputable def weakGradENormFull (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (h : MemWkpOn p 1 Ω u) : ℝ≥0∞ :=
  ∑ i : Fin n, eLpNorm (Classical.choose (h [i] (by simp))) p (volume.restrict Ω)

/-- `weakGradENormFull` 与 `bmoAe_wnGrad` 的逐项和一致。 -/
theorem weakGradENormFull_eq_sum_wnGrad {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn (ENNReal.ofReal n) 1 Set.univ u) :
    weakGradENormFull (ENNReal.ofReal n) Set.univ u hu
      = ∑ i : Fin n, eLpNorm (bmoAe_wnGrad hu i) (ENNReal.ofReal n) volume := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  show eLpNorm (Classical.choose (hu [i] (by simp))) (ENNReal.ofReal n)
      (volume.restrict Set.univ)
    = eLpNorm (bmoAe_wnGrad hu i) (ENNReal.ofReal n) volume
  rw [show Classical.choose (hu [i] (by simp)) = bmoAe_wnGrad hu i from rfl]
  rw [Measure.restrict_univ]

/-- `weakGradENormFull` 有限。 -/
theorem weakGradENormFull_lt_top {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p 1 Ω u) :
    weakGradENormFull p Ω u h < ⊤ := by
  rw [weakGradENormFull, ENNReal.sum_lt_top]
  intro i _
  exact (Classical.choose_spec (h [i] (by simp))).2.eLpNorm_lt_top

/-- 集合平均的绝对值不超过绝对值的平均：`|⨍ f| ≤ ⨍ |f|`。 -/
theorem abs_setAverage_le {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IntegrableOn f U volume) :
    |⨍ x in U, f x| ≤ ⨍ x in U, |f x| := by
  have hpos : 0 < volume.real U := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hU0 hUt
  have h1 : |∫ x in U, f x| ≤ ∫ x in U, |f x| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  calc |⨍ x in U, f x|
      = |(volume.real U)⁻¹ * ∫ x in U, f x| := by rw [setAverage_eq, smul_eq_mul]
    _ = (volume.real U)⁻¹ * |∫ x in U, f x| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    _ ≤ (volume.real U)⁻¹ * ∫ x in U, |f x| :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ⨍ x in U, |f x| := by rw [setAverage_eq, smul_eq_mul]

/-- `∫⁻ |f| = ofReal (∫ |f|)`（可积 `f`）。 -/
theorem lintegral_ofReal_abs_eq {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IntegrableOn f U volume) :
    ∫⁻ x in U, ENNReal.ofReal |f x| = ENNReal.ofReal (∫ x in U, |f x|) := by
  have h := ofReal_integral_norm_eq_lintegral_eNorm (μ := volume.restrict U) hf
  calc ∫⁻ x in U, ENNReal.ofReal |f x|
      = ∫⁻ x in U, ‖f x‖ₑ := by
        refine lintegral_congr (fun x => ?_)
        rw [← ofReal_norm, Real.norm_eq_abs]
    _ = ENNReal.ofReal (∫ x in U, ‖f x‖) := h.symm
    _ = ENNReal.ofReal (∫ x in U, |f x|) := by congr 1

/-- `ofReal (⨍ |g|) * |U| = ∫⁻ |g|`（`|U|` 非零有限）。 -/
theorem ofReal_setAverage_abs_mul_volume {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IntegrableOn g U volume) :
    ENNReal.ofReal (⨍ x in U, |g x|) * volume U
      = ∫⁻ x in U, ENNReal.ofReal |g x| := by
  have hpos : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  have hinv : ENNReal.ofReal ((volume U).toReal⁻¹) * volume U = 1 :=
    ofReal_inv_mul_self hU0 hUt
  have havg : ⨍ x in U, |g x| = (volume U).toReal⁻¹ * ∫ x in U, |g x| := by
    rw [setAverage_eq, smul_eq_mul, measureReal_def]
  rw [havg, ENNReal.ofReal_mul (by positivity), mul_assoc,
    mul_comm (ENNReal.ofReal (∫ x in U, |g x|)) (volume U), ← mul_assoc,
    show ENNReal.ofReal ((volume U).toReal⁻¹) * volume U = 1 from hinv, one_mul]
  rw [lintegral_ofReal_abs_eq hg]

set_option maxHeartbeats 4000000 in
theorem w1n_embedding_bmo [NeZero n] {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn (ENNReal.ofReal n) 1 Set.univ u) (hu1 : MemLp u 1 volume) :
    MemBMOMean u ∧ bmoSeminorm u ≤
      ENNReal.ofReal (2 ^ (n + 1) /
        (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1))) *
      weakGradENormFull (ENNReal.ofReal n) Set.univ u hu := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (NeZero.ne n))).symm⟩
  set S : ℝ := ∑ i : Fin (m + 1),
    (eLpNorm (bmoAe_wnGrad hu i) (ENNReal.ofReal ((m + 1 : ℕ) : ℝ)) volume).toReal with hS
  set ω : ℝ := Real.sqrt Real.pi ^ (m + 1) /
    Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1) with hω
  have hωpos : 0 < ω := by
    rw [hω]
    exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _)
      (Real.Gamma_pos_of_pos (by positivity))
  have hSnonneg : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg (fun i _ => ENNReal.toReal_nonneg)
  -- 每个球上的 lintegral 振荡估计
  have hball : ∀ (x : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ), 0 < r →
      ∫⁻ y in Metric.ball x r,
          ENNReal.ofReal |u y - ⨍ z in Metric.ball x r, u z|
        ≤ ENNReal.ofReal (2 ^ (m + 2) * S / ω) * volume (Metric.ball x r) := by
    intro x r hr
    set mB : ℝ := ⨍ z in Metric.ball x r, u z with hmB
    set c : EuclideanSpace ℝ (Fin (m + 1)) := x - bmoAe_vecConst (m + 1) r with hc
    set K : Set (EuclideanSpace ℝ (Fin (m + 1))) := bmoAe_tcube (m + 1) c (2 * r) with hK
    set mK : ℝ := ⨍ z in K, u z with hmK
    have hr2 : (0 : ℝ) < 2 * r := by linarith
    have hsub : Metric.ball x r ⊆ K := by
      rw [hK, hc]
      exact bmoAe_ball_subset_tcube (n := m + 1) hr
    have hvolK : volume K = ENNReal.ofReal ((2 * r) ^ (m + 1)) := by
      rw [hK, bmoAe_volume_tcube, bmoAe_volume_ecube (n := m + 1) (by linarith)]
    have hKt : volume K ≠ ⊤ := by rw [hvolK]; exact ENNReal.ofReal_ne_top
    have hK0 : volume K ≠ 0 := by
      rw [hvolK]
      exact ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr2 _)
    have huLp : MemLp u (ENNReal.ofReal ((m + 1 : ℕ) : ℝ)) volume := by
      obtain ⟨g, hg, hgm⟩ := hu [] (by simp)
      have hgu : g = u := hg
      rw [hgu] at hgm
      simpa using hgm
    have hfinK : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hKt⟩
    haveI := hfinK
    have huIntK : IntegrableOn u K volume :=
      memLp_one_iff_integrable.mp
        ((MemLp.restrict K huLp).mono_exponent (bmoAe_one_le_ofReal_nat (n := m + 1)))
    have hP : ∫ y in K, |u y - mK|
        ≤ (2 * r) * ∑ i : Fin (m + 1), ∫ y in K, |bmoAe_wnGrad hu i y| := by
      rw [hmK]
      exact bmoAe_set_poincare_wn hKt hK0 u hu (C := 2 * r)
        (fun w hw => bmoAe_cube_poincare_tcube c w (2 * r) hw (by linarith))
    have hpow : ((2 * r) ^ (m + 1) : ℝ) ^ (1 - 1 / ((m + 1 : ℕ) : ℝ)) = (2 * r) ^ m := by
      rw [← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ 2 * r) (m + 1)
        (1 - 1 / ((m + 1 : ℕ) : ℝ)), ← Real.rpow_natCast (2 * r) m]
      congr 1
      have hc1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hc1]
      field_simp
      ring
    have hHolder : ∀ i : Fin (m + 1), ∫ y in K, |bmoAe_wnGrad hu i y| ≤
        (eLpNorm (bmoAe_wnGrad hu i) (ENNReal.ofReal ((m + 1 : ℕ) : ℝ)) volume).toReal
          * (2 * r) ^ m := by
      intro i
      have h := bmoAe_setIntegral_abs_le_eLpNorm (n := m + 1) hKt (bmoAe_wnGrad_memLp hu i)
      rw [hvolK, ENNReal.toReal_ofReal (pow_nonneg hr2.le _), hpow] at h
      exact h
    have hsumH : ∑ i : Fin (m + 1), ∫ y in K, |bmoAe_wnGrad hu i y| ≤ S * (2 * r) ^ m := by
      rw [hS, Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => hHolder i)
    have hboundK : ∫ y in K, |u y - mK| ≤ (2 ^ (m + 1) * S / ω) * (r ^ (m + 1) * ω) := by
      refine hP.trans ?_
      have h1 : (2 * r) * ∑ i : Fin (m + 1), ∫ y in K, |bmoAe_wnGrad hu i y|
          ≤ (2 * r) * (S * (2 * r) ^ m) :=
        mul_le_mul_of_nonneg_left hsumH (by linarith)
      refine h1.trans_eq ?_
      calc (2 * r) * (S * (2 * r) ^ m) = S * ((2 * r) * (2 * r) ^ m) := by ring
        _ = S * (2 * r) ^ (m + 1) := by rw [← pow_succ']
        _ = S * (2 ^ (m + 1) * r ^ (m + 1)) := by rw [mul_pow]
        _ = (2 ^ (m + 1) * S / ω) * (r ^ (m + 1) * ω) := by
            have hωne : ω ≠ 0 := hωpos.ne'
            field_simp
    have hvolB : volume (Metric.ball x r) = ENNReal.ofReal (r ^ (m + 1) * ω) :=
      bmoAe_ball_volume (n := m + 1) x hr.le
    have hvolBt : volume (Metric.ball x r) ≠ ⊤ := by rw [hvolB]; exact ENNReal.ofReal_ne_top
    have hvolB0 : volume (Metric.ball x r) ≠ 0 := by
      rw [hvolB]
      exact ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (pow_pos hr _) hωpos)
    have hBfin : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hvolBt⟩
    have hLpB : MemLp u (ENNReal.ofReal ((m + 1 : ℕ) : ℝ)) (volume.restrict (Metric.ball x r)) :=
      huLp.restrict _
    have huIntB : IntegrableOn u (Metric.ball x r) volume :=
      memLp_one_iff_integrable.mp
        (hLpB.mono_exponent (bmoAe_one_le_ofReal_nat (n := m + 1)))
    have hconstK : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (m + 1)) => mK)
        (Metric.ball x r) volume :=
      integrableOn_const (C := mK) hvolBt
    have hdiff2 : |mB - mK| ≤ ⨍ y in Metric.ball x r, |u y - mK| := by
      have hsubu : ⨍ y in Metric.ball x r, (u y - mK)
          = (⨍ y in Metric.ball x r, u y) - mK := by
        change ⨍ y in Metric.ball x r,
            (u - fun _ : EuclideanSpace ℝ (Fin (m + 1)) => mK) y
          = (⨍ y in Metric.ball x r, u y) - mK
        rw [setAverage_sub huIntB hconstK, setAverage_const hvolB0 hvolBt]
      have h1 : mB - mK = ⨍ y in Metric.ball x r, (u y - mK) := by
        rw [hmB, ← hsubu]
      rw [h1]
      exact abs_setAverage_le hvolB0 hvolBt (huIntB.sub hconstK)
    have hconst_bound : ENNReal.ofReal |mK - mB| * volume (Metric.ball x r)
        ≤ ∫⁻ y in Metric.ball x r, ENNReal.ofReal |u y - mK| := by
      have hInt : IntegrableOn (fun y => u y - mK) (Metric.ball x r) volume :=
        huIntB.sub hconstK
      calc ENNReal.ofReal |mK - mB| * volume (Metric.ball x r)
          ≤ ENNReal.ofReal (⨍ y in Metric.ball x r, |u y - mK|)
              * volume (Metric.ball x r) := by
            rw [abs_sub_comm]
            exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hdiff2) bot_le
        _ = ∫⁻ y in Metric.ball x r, ENNReal.ofReal |u y - mK| :=
            ofReal_setAverage_abs_mul_volume hvolB0 hvolBt hInt
    have htri : ∫⁻ y in Metric.ball x r, ENNReal.ofReal |u y - mB|
        ≤ 2 * ∫⁻ y in Metric.ball x r, ENNReal.ofReal |u y - mK| := by
      have hpt : ∀ y, ENNReal.ofReal |u y - mB|
          ≤ ENNReal.ofReal |u y - mK| + ENNReal.ofReal |mK - mB| := by
        intro y
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le (u y) mK mB)
      calc ∫⁻ y in Metric.ball x r, ENNReal.ofReal |u y - mB|
          ≤ ∫⁻ y in Metric.ball x r,
              (ENNReal.ofReal |u y - mK| + ENNReal.ofReal |mK - mB|) :=
            lintegral_mono hpt
        _ = (∫⁻ y in Metric.ball x r, ENNReal.ofReal |u y - mK|)
              + ENNReal.ofReal |mK - mB| * volume (Metric.ball x r) := by
            have hmeas : AEMeasurable (fun y => ENNReal.ofReal |u y - mK|)
                (volume.restrict (Metric.ball x r)) :=
              ((hLpB.sub (memLp_const mK)).aestronglyMeasurable.aemeasurable.abs).ennreal_ofReal
            rw [lintegral_add_left' hmeas, lintegral_const, Measure.restrict_apply_univ]
        _ ≤ (∫⁻ y in Metric.ball x r, ENNReal.ofReal |u y - mK|)
              + ∫⁻ y in Metric.ball x r, ENNReal.ofReal |u y - mK| := by
            exact add_le_add le_rfl hconst_bound
        _ = 2 * ∫⁻ y in Metric.ball x r, ENNReal.ofReal |u y - mK| := by ring
    have hmono : ∫⁻ y in Metric.ball x r, ENNReal.ofReal |u y - mK|
        ≤ ∫⁻ y in K, ENNReal.ofReal |u y - mK| :=
      lintegral_mono_set hsub
    have hlinK : ∫⁻ y in K, ENNReal.ofReal |u y - mK|
        ≤ ENNReal.ofReal (2 ^ (m + 1) * S / ω) * volume (Metric.ball x r) := by
      have hInt : IntegrableOn (fun y => u y - mK) K volume :=
        huIntK.sub (integrableOn_const (C := mK) hKt)
      calc ∫⁻ y in K, ENNReal.ofReal |u y - mK|
          = ENNReal.ofReal (∫ y in K, |u y - mK|) := lintegral_ofReal_abs_eq hInt
        _ ≤ ENNReal.ofReal ((2 ^ (m + 1) * S / ω) * (r ^ (m + 1) * ω)) :=
            ENNReal.ofReal_le_ofReal hboundK
        _ = ENNReal.ofReal (2 ^ (m + 1) * S / ω) * volume (Metric.ball x r) := by
            rw [hvolB, ← ENNReal.ofReal_mul (by positivity)]
    calc ∫⁻ y in Metric.ball x r, ENNReal.ofReal |u y - mB|
        ≤ 2 * ∫⁻ y in Metric.ball x r, ENNReal.ofReal |u y - mK| := htri
      _ ≤ 2 * ∫⁻ y in K, ENNReal.ofReal |u y - mK| := by
          exact mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ ≤ 2 * (ENNReal.ofReal (2 ^ (m + 1) * S / ω) * volume (Metric.ball x r)) := by
          exact mul_le_mul_of_nonneg_left hlinK (by norm_num)
      _ = ENNReal.ofReal (2 ^ (m + 2) * S / ω) * volume (Metric.ball x r) := by
          have hfac : (2 : ℝ≥0∞) * ENNReal.ofReal (2 ^ (m + 1) * S / ω)
              = ENNReal.ofReal (2 ^ (m + 2) * S / ω) := by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [pow_succ]
            ring
          rw [← mul_assoc, hfac]
  -- 把右端常数整理成 `2^{n+1}/ω_n * weakGradENormFull`
  have hsumE : (∑ i : Fin (m + 1), eLpNorm (bmoAe_wnGrad hu i)
      (ENNReal.ofReal ((m + 1 : ℕ) : ℝ)) volume) = ENNReal.ofReal S := by
    calc ∑ i : Fin (m + 1), eLpNorm (bmoAe_wnGrad hu i)
          (ENNReal.ofReal ((m + 1 : ℕ) : ℝ)) volume
        = ∑ i : Fin (m + 1), ENNReal.ofReal
            ((eLpNorm (bmoAe_wnGrad hu i)
              (ENNReal.ofReal ((m + 1 : ℕ) : ℝ)) volume).toReal) :=
          Finset.sum_congr rfl (fun i _ =>
            (ENNReal.ofReal_toReal (bmoAe_wnGrad_memLp hu i).eLpNorm_lt_top.ne).symm)
      _ = ENNReal.ofReal (∑ i : Fin (m + 1),
            (eLpNorm (bmoAe_wnGrad hu i)
              (ENNReal.ofReal ((m + 1 : ℕ) : ℝ)) volume).toReal) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
      _ = ENNReal.ofReal S := by rw [hS]
  have hRHS : ENNReal.ofReal (2 ^ (m + 1 + 1) /
        (Real.sqrt Real.pi ^ (m + 1) / Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1)))
        * weakGradENormFull (ENNReal.ofReal ((m + 1 : ℕ) : ℝ)) Set.univ u hu
      = ENNReal.ofReal (2 ^ (m + 2) * S / ω) := by
    rw [weakGradENormFull_eq_sum_wnGrad, hsumE, ← hω, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hωne : ω ≠ 0 := hωpos.ne'
    field_simp
  -- 每个球上的归一化振荡界
  have hboundBall : ∀ (x : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ), 0 < r →
      (volume (Metric.ball x r))⁻¹ *
        ∫⁻ y in Metric.ball x r,
          ENNReal.ofReal |u y - ballAverage u x r|
      ≤ ENNReal.ofReal (2 ^ (m + 2) * S / ω) := by
    intro x r hr
    have hAvg : ballAverage u x r = ⨍ z in Metric.ball x r, u z := by
      rw [ballAverage, setAverage_eq, smul_eq_mul, measureReal_def]
    rw [hAvg]
    have hvolBt : volume (Metric.ball x r) ≠ ⊤ := by
      rw [bmoAe_ball_volume (n := m + 1) x hr.le]
      exact ENNReal.ofReal_ne_top
    have hvolB0 : volume (Metric.ball x r) ≠ 0 := by
      rw [bmoAe_ball_volume (n := m + 1) x hr.le]
      exact ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (pow_pos hr _) hωpos)
    calc (volume (Metric.ball x r))⁻¹ *
          ∫⁻ y in Metric.ball x r,
            ENNReal.ofReal |u y - ⨍ z in Metric.ball x r, u z|
        ≤ (volume (Metric.ball x r))⁻¹ *
            (ENNReal.ofReal (2 ^ (m + 2) * S / ω) * volume (Metric.ball x r)) :=
          mul_le_mul' le_rfl (hball x r hr)
      _ = ENNReal.ofReal (2 ^ (m + 2) * S / ω) := by
          calc (volume (Metric.ball x r))⁻¹ *
                (ENNReal.ofReal (2 ^ (m + 2) * S / ω) * volume (Metric.ball x r))
              = ENNReal.ofReal (2 ^ (m + 2) * S / ω)
                  * ((volume (Metric.ball x r))⁻¹ * volume (Metric.ball x r)) := by ring
            _ = ENNReal.ofReal (2 ^ (m + 2) * S / ω) * 1 := by
                rw [ENNReal.inv_mul_cancel hvolB0 hvolBt]
            _ = ENNReal.ofReal (2 ^ (m + 2) * S / ω) := mul_one _
  constructor
  · -- `MemBMOMean`
    refine ⟨hu1.locallyIntegrable (le_refl 1), ?_⟩
    refine lt_of_le_of_lt (b := ENNReal.ofReal (2 ^ (m + 2) * S / ω)) ?_ ?_
    · rw [bmoSeminorm_le_iff]
      exact hboundBall
    · exact ENNReal.ofReal_lt_top
  · -- 半范数界
    rw [hRHS, bmoSeminorm_le_iff]
    exact hboundBall

set_option maxHeartbeats 4000000 in
/-- **Poincaré 不等式**（`theorem:ch05-Poincare`，LaTeX 10–55 行）。

设 `U` 是具有 `C¹` 边界的有界连通开集，`1 ≤ p ≤ ∞`。则存在只依赖
`n,p,U` 的常数 `C`，使对每个 `u ∈ W^{1,p}(U)` 有
`‖u-(u)_U‖_{L^p(U)} ≤ C‖Du‖_{L^p(U)}`。

证明按笔记：反证 + Rellich–Kondrachov 紧性（`poincare_of_rellich`），
再用 §7 的四个情形补出 `RkEmbedding p p U`。

`n = 1`、`p = 1` 的情形用 `S07d_RellichAll.rk_rellich_case2_dim_one`
（一维 ACL 代表元 + Arzelà–Ascoli，`NOTES_ISSUES.md` 第 18 条的补法）：
`p = n = 1` 时取 `q = 1` 即得 `W^{1,1}(U) ⊂⊂ L^1(U)`，故定理的假设与笔记
逐字一致（`1 ≤ p ≤ ∞`，无额外条件）。 -/
theorem ch05_poincareInequality [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : IsConnected U)
    (hC1 : IsCkBoundary U 1) {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc p 1 U u),
      eLpNorm (fun x => u x - ⨍ y in U, u y) p (volume.restrict U)
        ≤ ENNReal.ofReal C * weakGradENormLoc p U u hu := by
  classical
  have hRk : Ch05.RkEmbedding p p U := by
    by_cases hp_top : p = ⊤
    · subst hp_top
      exact Ch05.rk_rellich_case3_top hUo hUb hC1 ⊤ le_top
    · have hp_eq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
      have hp1' : 1 ≤ p.toReal := by
        have h : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p.toReal := by
          rw [ENNReal.ofReal_one, hp_eq]
          exact hp1
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
      rcases lt_trichotomy p.toReal (n : ℝ) with hlt | heq | hgt
      · have hq : p.toReal < sobolevIneq.conjugateExponent n p.toReal :=
          sobolevIneq.conjugateExponent_gt_self (lt_of_lt_of_le zero_lt_one hp1') hlt
        have h := Ch05.rk_rellich_case1 (p := p.toReal) (q := p.toReal)
          hUo hUb hC1 hp1' hlt hp1' hq
        rwa [hp_eq] at h
      · -- `p = n`：分 `n ≥ 2`（情形 (2)）与 `n = 1`（一维情形，`NOTES_ISSUES` 第 18 条）
        by_cases hn2 : 2 ≤ n
        · have hq1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by norm_num) hn2)
          have h := Ch05.rk_rellich_case2 hUo hUb hC1 hn2 (q := (n : ℝ)) hq1
          have hp_eq_n : p = ENNReal.ofReal (n : ℝ) := by rw [← hp_eq, heq]
          rw [hp_eq_n]
          exact h
        · -- `n = 1`：`p = n = 1`，用一维 Rellich（`rk_rellich_case2_dim_one`，取 `q = 1`）
          have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
          have hn1 : n = 1 := by
            have hlt2 : n < 2 := Nat.lt_of_not_le hn2
            omega
          subst hn1
          have hp_one : p = ENNReal.ofReal (1 : ℝ) := by
            rw [← hp_eq, heq]
            norm_num
          rw [hp_one]
          exact Ch05.rk_rellich_case2_dim_one hUo hUb hC1 (q := (1 : ℝ)) le_rfl
      · have hnp : ENNReal.ofReal (n : ℝ) < p := by
          rw [← hp_eq]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hgt
        exact Ch05.rk_rellich_case3 hUo hUb hC1 hnp p hp1
  exact poincare_of_rellich hUo hUb hUc hp1 hRk

/-! ## 球上的 Poincaré 与 Hardy 的实现位置

球上 Poincaré 的伸缩复合引理与主声明在 `S08j_BallHardy.lean`
（`ch05_ballPoincareInequality`）：复合引理按局部载体 `extMemWkpOnLoc` 直接构造，
不经全局载体 `MemWkpOn`。状态见 `Ch05/ENV_AUDIT.md` §8 #3。

Hardy 的缺口（球上散度定理、挖去球心、常数优化、`H¹` 逼近）已由 `S08k_Hardy`–`S08p_HardyGen`
逐个关闭，主声明 `theorem_ch05_Hardy` 的常数 `C = n/(2(n-2+√((n-3)(n-1))))` 与笔记逐字一致；
与笔记不同的只有内边界项的编码（笔记用环域上的 Green 恒等式，Lean 用光滑径向截断 `ψ_δ`，
见 `S08l_HardyDone.lean` 文件头）。状态见 `Ch05/ENV_AUDIT.md` §8 #7。 -/

end LeanProject.PDE
