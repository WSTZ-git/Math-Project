import MathNote.PDE.Ch05.S09p_EnergyId

/-!
# 第 5 章 §9 定理 4：最后拼装（`S09p` 文件末尾第 4–6 步）

对应 LaTeX：`contents/Chapter-05/section-09.tex`
（`theorem:ch05-更好空间映射`，`Step 2` L358–370、`Step 3` L372–376）。

本文件交付 `S09p_EnergyId.lean` 末尾「未交付」一节列出的**第 1 项**
（磨光曲线的能量恒等式，逐 `ε`：`mollify_energyIdentity`），并为第 2、3 项准备
所需的收敛/可积性工具。第 2 项（`ε → 0` 的极限 `energyIdentity_H1`）与第 3 项
（`h1_estimate_H1`、消掉 `hB` 的 `theorem4_ii`）由 `S09r_End.lean`–`S09t_IIfin.lean`
完成；文件末尾第 6 节保留当时的缺口清单。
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

/-! ## 1. 磨光对象与「原积分」的识别

`umoll`、`umollD`（`S09p`）用 `timeCurve`（区间外取 `0`）定义。空间弱导数
（`hasWeakDerivMulti_timeMollify`）则在 `h1ZeroLpVol (u s)` 的整空间积分上给出。
本节证明：在**内部**时刻 `t ∈ (ε, T-ε)`，两者的核支在 `(0,T)` 内，故两个 Bochner
积分相等（核在 `|t-s| > ε` 处为 `0`，而 `s ∉ (0,T)` 时 `|t-s| > ε`）。 -/

section MollIdentify

/-- **内部时刻的核支集落在 `(0,T)` 内**：`t ∈ (r, T-r)`、`s ∉ (0,T)` ⟹ `r < |t-s|`。 -/
theorem abs_sub_gt_of_mem_Ioo_of_notMem {r T t s : ℝ} (hr : 0 ≤ r) (ht : t ∈ Set.Ioo r (T - r))
    (hs : s ∉ Set.Ioo (0 : ℝ) T) : r < |t - s| := by
  have ht1 : r < t := ht.1
  have ht2 : t < T - r := ht.2
  rcases not_and_or.mp hs with hs | hs
  · have hsle : s ≤ 0 := not_lt.mp hs
    have hpos : 0 < t - s := by linarith
    rw [abs_of_pos hpos]
    linarith
  · have hsge : T ≤ s := not_lt.mp hs
    have hneg : t - s < 0 := by linarith
    rw [abs_of_neg hneg]
    linarith

/-- **磨光曲线等于「原积分」**（内部时刻）：`ρ` 的支在 `[-r, r]` 内时，
零延拓与整空间积分的差别只在核为 `0` 处。 -/
theorem ospTimeMollify_timeCurve_eq_integral {ρ : ℝ → ℝ} {r T t : ℝ} {u : ℝ → En → ℝ}
    (hr : 0 ≤ r) (hρ : ∀ h : ℝ, r < |h| → ρ h = 0) (ht : t ∈ Set.Ioo r (T - r)) :
    ospTimeMollify ρ (timeCurve T u) t = ∫ s, ρ (t - s) • h1ZeroLpVol (u s) := by
  refine integral_congr_ae ?_
  filter_upwards with s
  by_cases hs : s ∈ Set.Ioo (0 : ℝ) T
  · rw [timeCurve_apply_of_mem hs]
  · rw [timeCurve_apply_of_notMem hs,
      hρ _ (abs_sub_gt_of_mem_Ioo_of_notMem hr ht hs)]
    simp

/-- `umoll` 的内部「原积分」形式。 -/
theorem umoll_eq_integral {T ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Set.Ioo ε (T - ε))
    {u : ℝ → En → ℝ} :
    umoll T ε u t = ∫ s, ospKernel ε (t - s) • h1ZeroLpVol (u s) := by
  show ospTimeMollify (ospKernel ε) (timeCurve T u) t = _
  exact ospTimeMollify_timeCurve_eq_integral hε.le
    (fun h hh => ospKernel_eq_zero_of_rOut_lt hε hh) ht

/-- `umollD` 的内部「原积分」形式。 -/
theorem umollD_eq_integral {T ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Set.Ioo ε (T - ε))
    {u : ℝ → En → ℝ} :
    umollD T ε u t = ∫ s, deriv (ospKernel ε) (t - s) • h1ZeroLpVol (u s) := by
  show ospTimeMollify (deriv (ospKernel ε)) (timeCurve T u) t = _
  exact ospTimeMollify_timeCurve_eq_integral hε.le
    (fun h hh => ospKernel_deriv_eq_zero hε hh) ht

/-- `Wmoll` 的内部「原积分」形式。 -/
theorem Wmoll_eq_integral {T ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Set.Ioo ε (T - ε))
    {W : MultiIndex n → ℝ → En → ℝ} (γ : MultiIndex n) :
    Wmoll T ε W γ t = ∫ s, ospKernel ε (t - s) • h1ZeroLpVol (W γ s) := by
  show ospTimeMollify (ospKernel ε) (timeCurve T (fun s => W γ s)) t = _
  exact ospTimeMollify_timeCurve_eq_integral hε.le
    (fun h hh => ospKernel_eq_zero_of_rOut_lt hε hh) ht

/-- `WmollD` 的内部「原积分」形式。 -/
theorem WmollD_eq_integral {T ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Set.Ioo ε (T - ε))
    {W : MultiIndex n → ℝ → En → ℝ} (γ : MultiIndex n) :
    WmollD T ε W γ t = ∫ s, deriv (ospKernel ε) (t - s) • h1ZeroLpVol (W γ s) := by
  show ospTimeMollify (deriv (ospKernel ε)) (timeCurve T (fun s => W γ s)) t = _
  exact ospTimeMollify_timeCurve_eq_integral hε.le
    (fun h hh => ospKernel_deriv_eq_zero hε hh) ht

end MollIdentify

/-! ## 2. 磨光曲线的空间弱导数（核 `η_ε` 与导出核 `η_ε'`）

本节把 `S09n.hasWeakDeriv_bochner` 具体化到两个核上，并把这些「原积分」的弱导数
搬回 `umoll` / `umollD`（内部时刻）。 -/

section MollWeakDeriv

/-- **按核 `η_ε` 磨光的曲线的空间弱导数**（整空间积分形式）。 -/
theorem hasWeakDeriv_moll_integral {ε : ℝ} (hε : 0 < ε) {t : ℝ} {i : Fin n}
    {u g : ℝ → En → ℝ}
    (hu : ∀ s, MemLp (u s) 2 Vol) (hg : ∀ s, MemLp (g s) 2 Vol)
    (hU : MemLp (fun s => h1ZeroLpVol (u s)) 2 (volume : Measure ℝ))
    (hG : MemLp (fun s => h1ZeroLpVol (g s)) 2 (volume : Measure ℝ))
    (hwk : ∀ s, HasWeakDeriv (u s) (g s) i) :
    HasWeakDeriv (fun x => (∫ s, ospKernel ε (t - s) • h1ZeroLpVol (u s) : L2v) x)
      (fun x => (∫ s, ospKernel ε (t - s) • h1ZeroLpVol (g s) : L2v) x) i := by
  refine hasWeakDeriv_bochner (c := fun s => ospKernel ε (t - s))
    (M := (∫ x, ospBump ε x)⁻¹) (a := t - ε) (b := t + ε) ?_ ?_ ?_
    hu hg hU hG hwk
  · exact ((ospKernel_continuous ε).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · intro s
    rw [Real.norm_eq_abs, abs_of_nonneg (ospKernel_nonneg ε (t - s))]
    exact ospKernel_le (t - s)
  · intro s hs
    have hne : ε < |t - s| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with hs | hs
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    exact ospKernel_eq_zero_of_rOut_lt hε hne

/-- **按导出核 `η_ε'` 磨光的曲线的空间弱导数**（整空间积分形式）。 -/
theorem hasWeakDeriv_mollD_integral {ε : ℝ} (hε : 0 < ε) {t : ℝ} {i : Fin n}
    {u g : ℝ → En → ℝ}
    (hu : ∀ s, MemLp (u s) 2 Vol) (hg : ∀ s, MemLp (g s) 2 Vol)
    (hU : MemLp (fun s => h1ZeroLpVol (u s)) 2 (volume : Measure ℝ))
    (hG : MemLp (fun s => h1ZeroLpVol (g s)) 2 (volume : Measure ℝ))
    (hwk : ∀ s, HasWeakDeriv (u s) (g s) i) :
    HasWeakDeriv (fun x => (∫ s, deriv (ospKernel ε) (t - s) • h1ZeroLpVol (u s) : L2v) x)
      (fun x => (∫ s, deriv (ospKernel ε) (t - s) • h1ZeroLpVol (g s) : L2v) x) i := by
  obtain ⟨M', hM'⟩ := ospKernel_deriv_bound hε
  refine hasWeakDeriv_bochner (c := fun s => deriv (ospKernel ε) (t - s))
    (M := max M' 0) (a := t - ε) (b := t + ε) ?_ ?_ ?_
    hu hg hU hG hwk
  · exact (((ospKernel_contDiff ε).continuous_deriv (by simp)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · intro s
    rw [Real.norm_eq_abs]
    exact (hM' (t - s)).trans (le_max_left _ _)
  · intro s hs
    have hne : ε < |t - s| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with hs | hs
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    exact ospKernel_deriv_eq_zero hε hne

/-- **磨光曲线 `ū_ε` 的空间弱导数**（内部时刻，`umoll` 形式）。 -/
theorem umoll_hasWeakDeriv {T ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Set.Ioo ε (T - ε)) {i : Fin n}
    {u g : ℝ → En → ℝ}
    (hu : ∀ s, MemLp (u s) 2 Vol) (hg : ∀ s, MemLp (g s) 2 Vol)
    (hU : MemLp (fun s => h1ZeroLpVol (u s)) 2 (volume : Measure ℝ))
    (hG : MemLp (fun s => h1ZeroLpVol (g s)) 2 (volume : Measure ℝ))
    (hwk : ∀ s, HasWeakDeriv (u s) (g s) i) :
    HasWeakDeriv (fun x => umoll T ε u t x) (fun x => umoll T ε g t x) i := by
  have h := hasWeakDeriv_moll_integral (t := t) hε hu hg hU hG hwk
  have h1 : (fun x => umoll T ε u t x)
      = fun x => (∫ s, ospKernel ε (t - s) • h1ZeroLpVol (u s) : L2v) x := by
    rw [umoll_eq_integral hε ht]
  have h2 : (fun x => umoll T ε g t x)
      = fun x => (∫ s, ospKernel ε (t - s) • h1ZeroLpVol (g s) : L2v) x := by
    rw [umoll_eq_integral hε ht]
  rw [h1, h2]
  exact h

/-- **磨光曲线 `ū_ε'` 的空间弱导数**（内部时刻，`umollD` 形式）。 -/
theorem umollD_hasWeakDeriv {T ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Set.Ioo ε (T - ε))
    {i : Fin n} {u g : ℝ → En → ℝ}
    (hu : ∀ s, MemLp (u s) 2 Vol) (hg : ∀ s, MemLp (g s) 2 Vol)
    (hU : MemLp (fun s => h1ZeroLpVol (u s)) 2 (volume : Measure ℝ))
    (hG : MemLp (fun s => h1ZeroLpVol (g s)) 2 (volume : Measure ℝ))
    (hwk : ∀ s, HasWeakDeriv (u s) (g s) i) :
    HasWeakDeriv (fun x => umollD T ε u t x) (fun x => umollD T ε g t x) i := by
  have h := hasWeakDeriv_mollD_integral (t := t) hε hu hg hU hG hwk
  have h1 : (fun x => umollD T ε u t x)
      = fun x => (∫ s, deriv (ospKernel ε) (t - s) • h1ZeroLpVol (u s) : L2v) x := by
    rw [umollD_eq_integral hε ht]
  have h2 : (fun x => umollD T ε g t x)
      = fun x => (∫ s, deriv (ospKernel ε) (t - s) • h1ZeroLpVol (g s) : L2v) x := by
    rw [umollD_eq_integral hε ht]
  rw [h1, h2]
  exact h

end MollWeakDeriv

/-! ## 3. `L²` 类代表元上的弱导数与磨光的空间弱导数 -/

section ClassRep

/-- `h1ZeroLpVol` 作用在 `L²` 类的代表元上不变。 -/
theorem h1ZeroLpVol_coeFn (X : L2v) : h1ZeroLpVol (⇑X) = X := by
  rw [h1ZeroLpVol_eq_toLp (Lp.memLp X), Lp.toLp_coeFn]

/-- `L²` 内积的积分表示（两个类之间）。 -/
theorem inner_coeFn_eq_integral (X Y : L2v) : ⟪X, Y⟫ = ∫ x, X x * Y x := by
  have h := inner_toLp_eq_integral_vol (y := X) (Lp.memLp Y)
  simpa only [Lp.toLp_coeFn] using h

/-- 弱导数沿 `h1ZeroLpVol` 的类代表元传递（单个方向）。 -/
theorem hasWeakDeriv_h1ZeroLp {u g : En → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) (hu : MemLp u 2 Vol) (hg : MemLp g 2 Vol) :
    HasWeakDeriv (⇑(h1ZeroLpVol u)) (⇑(h1ZeroLpVol g)) i := by
  refine h.congr ?_ ?_
  · rw [h1ZeroLpVol_eq_toLp hu]; exact (MemLp.coeFn_toLp hu).symm
  · rw [h1ZeroLpVol_eq_toLp hg]; exact (MemLp.coeFn_toLp hg).symm

/-- **多重指标弱导数沿 `h1ZeroLpVol` 的类代表元传递**（同一族代表）。
用同一族的唯一性（`HasWeakDerivMulti.ae_eq`）处理中间层。 -/
theorem hasWeakDerivMulti_h1ZeroLp_family {F : En → ℝ} {W : MultiIndex n → En → ℝ} {k : ℕ}
    (hF : MemLp F 2 Vol) (hW : ∀ γ, MemLp (W γ) 2 Vol)
    (hder : ∀ γ, γ.length ≤ k → HasWeakDerivMulti F γ (W γ)) :
    ∀ γ, γ.length ≤ k → HasWeakDerivMulti (⇑(h1ZeroLpVol F)) γ (⇑(h1ZeroLpVol (W γ))) := by
  intro γ
  induction γ with
  | nil =>
      intro _
      have h0 : W [] = F := hder [] (by simp)
      rw [h0]
      rfl
  | cons i is ih =>
      intro hγ
      have his : is.length ≤ k := by
        have h := hγ
        simp only [List.length_cons] at h
        omega
      obtain ⟨h', hh', hg'⟩ := hder (i :: is) hγ
      have hae : h' =ᵐ[Vol] W is := HasWeakDerivMulti.ae_eq hh' (hder is his)
      have hstep : HasWeakDeriv (W is) (W (i :: is)) i :=
        hg'.congr hae (EventuallyEq.refl _ _)
      exact ⟨⇑(h1ZeroLpVol (W is)), ih his,
        hasWeakDeriv_h1ZeroLp hstep (hW is) (hW (i :: is))⟩

/-- **`L²` 零类代表元的任意阶弱导数为零**。 -/
theorem hasWeakDerivMulti_coeFn_zero (γ : MultiIndex n) :
    HasWeakDerivMulti (⇑(0 : L2v) : En → ℝ) γ (⇑(0 : L2v) : En → ℝ) := by
  induction γ with
  | nil => rfl
  | cons i is ih =>
      exact ⟨⇑(0 : L2v), ih,
        (hasWeakDeriv_zero i).congr (Lp.coeFn_zero ℝ 2 volume).symm
          (Lp.coeFn_zero ℝ 2 volume).symm⟩

/-- **零延拓曲线上的弱导数族**：把逐时刻弱导数搬到 `timeCurve` 的类代表元上。 -/
theorem timeCurve_hasWeakDerivMulti_family {T : ℝ} {F : ℝ → En → ℝ}
    {W : MultiIndex n → ℝ → En → ℝ} {k : ℕ}
    (hFmem : ∀ s, MemLp (F s) 2 Vol) (hWmem : ∀ γ s, MemLp (W γ s) 2 Vol)
    (hder : ∀ s γ, γ.length ≤ k → HasWeakDerivMulti (F s) γ (W γ s)) :
    ∀ s γ, γ.length ≤ k →
      HasWeakDerivMulti (⇑(timeCurve T F s)) γ (⇑(timeCurve T (fun s => W γ s) s)) := by
  intro s γ hγ
  by_cases hs : s ∈ Set.Ioo (0 : ℝ) T
  · rw [timeCurve_apply_of_mem hs, timeCurve_apply_of_mem hs]
    exact hasWeakDerivMulti_h1ZeroLp_family (hFmem s) (fun γ => hWmem γ s)
      (fun γ hγ => hder s γ hγ) γ hγ
  · rw [timeCurve_apply_of_notMem hs, timeCurve_apply_of_notMem hs]
    exact hasWeakDerivMulti_coeFn_zero γ

/-- **磨光曲线（核 `η_ε`）的空间弱导数**（`MemLpTime` 形式，内部无端点条件）。 -/
theorem umoll_hasWeakDeriv_memLpTime {T ε : ℝ} (hε : 0 < ε) {F G : ℝ → En → ℝ} {i : Fin n}
    (hF : MemLpTime 2 T (fun s => h1ZeroLpVol (F s)))
    (hG : MemLpTime 2 T (fun s => h1ZeroLpVol (G s)))
    (hwk : ∀ s, HasWeakDeriv (⇑(timeCurve T F s)) (⇑(timeCurve T G s)) i) :
    ∀ t : ℝ, HasWeakDeriv (fun x => umoll T ε F t x) (fun x => umoll T ε G t x) i := by
  intro t
  have hU : MemLp (fun s => h1ZeroLpVol (⇑(timeCurve T F s))) 2 (volume : Measure ℝ) := by
    simpa only [h1ZeroLpVol_coeFn] using timeCurve_memLp (T := T) hF
  have hG' : MemLp (fun s => h1ZeroLpVol (⇑(timeCurve T G s))) 2 (volume : Measure ℝ) := by
    simpa only [h1ZeroLpVol_coeFn] using timeCurve_memLp (T := T) hG
  have h := hasWeakDeriv_moll_integral (t := t) hε
    (fun s => Lp.memLp (timeCurve T F s)) (fun s => Lp.memLp (timeCurve T G s)) hU hG' hwk
  simpa only [h1ZeroLpVol_coeFn, umoll, ospTimeMollify] using h

/-- **磨光曲线（导出核 `η_ε'`）的空间弱导数**。 -/
theorem umollD_hasWeakDeriv_memLpTime {T ε : ℝ} (hε : 0 < ε) {F G : ℝ → En → ℝ} {i : Fin n}
    (hF : MemLpTime 2 T (fun s => h1ZeroLpVol (F s)))
    (hG : MemLpTime 2 T (fun s => h1ZeroLpVol (G s)))
    (hwk : ∀ s, HasWeakDeriv (⇑(timeCurve T F s)) (⇑(timeCurve T G s)) i) :
    ∀ t : ℝ, HasWeakDeriv (fun x => umollD T ε F t x) (fun x => umollD T ε G t x) i := by
  intro t
  have hU : MemLp (fun s => h1ZeroLpVol (⇑(timeCurve T F s))) 2 (volume : Measure ℝ) := by
    simpa only [h1ZeroLpVol_coeFn] using timeCurve_memLp (T := T) hF
  have hG' : MemLp (fun s => h1ZeroLpVol (⇑(timeCurve T G s))) 2 (volume : Measure ℝ) := by
    simpa only [h1ZeroLpVol_coeFn] using timeCurve_memLp (T := T) hG
  have h := hasWeakDeriv_mollD_integral (t := t) hε
    (fun s => Lp.memLp (timeCurve T F s)) (fun s => Lp.memLp (timeCurve T G s)) hU hG' hwk
  simpa only [h1ZeroLpVol_coeFn, umollD, ospTimeMollify] using h

/-- `umoll` 关于 `t` 连续。 -/
theorem continuous_umoll {T ε : ℝ} (hε : 0 < ε) {u : ℝ → En → ℝ}
    (hu : MemLpTime 2 T (fun s => h1ZeroLpVol (u s))) : Continuous (umoll T ε u) :=
  continuous_iff_continuousAt.mpr fun t => (umoll_hasDerivAt hε hu t).continuousAt

/-- `umollD` 关于 `t` 连续。 -/
theorem continuous_umollD {T ε : ℝ} (hε : 0 < ε) {u : ℝ → En → ℝ}
    (hu : MemLpTime 2 T (fun s => h1ZeroLpVol (u s))) : Continuous (umollD T ε u) := by
  obtain ⟨M', hM'⟩ := ospKernel_deriv_bound hε
  show Continuous (ospTimeMollify (deriv (ospKernel ε)) (timeCurve T u))
  exact osp_continuous_ospTimeMollify_abs (X := L2v) (r := ε) (M := max M' 0) hε.le
    (fun h => (hM' h).trans (le_max_left _ _))
    (fun h hh => ospKernel_deriv_eq_zero hε hh)
    ((ospKernel_contDiff ε).continuous_deriv (by simp))
    (timeCurve_memLp hu)

/-- 有限和的连续性（逐点相加）。 -/
theorem continuous_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **`L²` 零类代表元的单方向弱导数为零**。 -/
theorem hasWeakDeriv_coeFn_zero (i : Fin n) :
    HasWeakDeriv (⇑(0 : L2v) : En → ℝ) (⇑(0 : L2v) : En → ℝ) i :=
  (hasWeakDeriv_zero i).congr (Lp.coeFn_zero ℝ 2 volume).symm
    (Lp.coeFn_zero ℝ 2 volume).symm

end ClassRep

/-! ## 4. 磨光曲线的能量恒等式（逐 `ε`，`S09p` 第 4 步）

对固定层 `α`：`Φ_ε(t) = ∑ᵢ ‖Dᵢū_ε(t)‖²`（`ū_ε = η_ε *_t D^αu`）。
逐时刻弱分部积分（`integral_weakDeriv_mul_weakDeriv_univ`）给出
`⟪Dᵢū_ε, (Dᵢū_ε)'⟫ = -⟪Dᵢ²ū_ε, ū_ε'⟫`，于是 `Φ_ε' = -2∑ᵢ⟪Dᵢ²ū_ε, ū_ε'⟫`，
再由牛顿–莱布尼茨公式积分。 -/

section MollEnergy

/-- 磨光曲线的一阶能量 `Φ_ε(t) = ∑ᵢ ‖Dᵢū_ε(t)‖²`（层 `α`）。 -/
noncomputable def mollEnergy (T ε : ℝ) (W : MultiIndex n → ℝ → En → ℝ) (α : MultiIndex n)
    (t : ℝ) : ℝ :=
  ∑ i : Fin n, ‖umoll T ε (fun s => W (i :: α) s) t‖ ^ 2

/-- 磨光曲线一阶能量的导数（层 `α`）：`-2∑ᵢ⟪Dᵢ²ū_ε, ū_ε'⟫`。 -/
noncomputable def mollEnergyDeriv (T ε : ℝ) (W : MultiIndex n → ℝ → En → ℝ) (α : MultiIndex n)
    (t : ℝ) : ℝ :=
  -2 * ∑ i : Fin n,
    ⟪umoll T ε (fun s => W (i :: i :: α) s) t, umollD T ε (fun s => W α s) t⟫

theorem continuous_mollEnergyDeriv {T ε : ℝ} (hε : 0 < ε) {α : MultiIndex n}
    {W : MultiIndex n → ℝ → En → ℝ}
    (hWtime : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s))) :
    Continuous (mollEnergyDeriv T ε W α) := by
  have h : Continuous (fun t => -2 * ∑ i : Fin n,
      ⟪umoll T ε (fun s => W (i :: i :: α) s) t, umollD T ε (fun s => W α s) t⟫) :=
    continuous_const.mul
      (continuous_finset_sum' (Finset.univ : Finset (Fin n)) (fun i _ =>
        (continuous_umoll (hε := hε) (hWtime (i :: i :: α))).inner
          (continuous_umollD (hε := hε) (hWtime α))))
  rw [show mollEnergyDeriv T ε W α
      = fun t => -2 * ∑ i : Fin n,
          ⟪umoll T ε (fun s => W (i :: i :: α) s) t, umollD T ε (fun s => W α s) t⟫ from rfl]
  exact h

theorem continuous_mollEnergy {T ε : ℝ} (hε : 0 < ε) {α : MultiIndex n}
    {W : MultiIndex n → ℝ → En → ℝ}
    (hWmem : ∀ γ s, MemLp (W γ s) 2 Vol)
    (hWtime : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s)))
    (hdW : ∀ s γ, γ.length ≤ 2 → HasWeakDerivMulti (W α s) γ (W (γ ++ α) s)) :
    Continuous (mollEnergy T ε W α) := by
  classical
  -- 空间弱导数（先把逐时刻弱导数搬到 `timeCurve` 代表元）
  have hcurve : ∀ s γ, γ.length ≤ 2 →
      HasWeakDerivMulti (⇑(timeCurve T (fun s => W α s) s)) γ
        (⇑(timeCurve T (fun s => W (γ ++ α) s) s)) :=
    timeCurve_hasWeakDerivMulti_family (k := 2) (F := fun s => W α s)
      (W := fun γ s => W (γ ++ α) s) (fun s => hWmem α s)
      (fun γ s => hWmem (γ ++ α) s) (fun s γ hγ => hdW s γ hγ)
  have hfirst : ∀ (i : Fin n) (s : ℝ),
      HasWeakDeriv (⇑(timeCurve T (fun s => W α s) s))
        (⇑(timeCurve T (fun s => W (i :: α) s) s)) i := by
    intro i s
    have h := hcurve s [i] (by simp)
    exact hasWeakDeriv_of_multi_singleton (n := n) (by
      simpa only [List.cons_append, List.nil_append] using h)
  have hD1 : ∀ (i : Fin n) (t : ℝ),
      HasWeakDeriv (fun x => umoll T ε (fun s => W α s) t x)
        (fun x => umoll T ε (fun s => W (i :: α) s) t x) i := by
    intro i t
    exact umoll_hasWeakDeriv_memLpTime (T := T) hε (hWtime α) (hWtime (i :: α)) (hfirst i) t
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun τ => ∑ i : Fin n, ‖umoll T ε (fun s => W (i :: α) s) τ‖ ^ 2)
        (∑ i : Fin n,
          2 * ⟪umoll T ε (fun s => W (i :: α) s) t, umollD T ε (fun s => W (i :: α) s) t⟫) t := by
    intro t
    have h := HasDerivAt.sum (u := Finset.univ)
      (A := fun (i : Fin n) (τ : ℝ) => ‖umoll T ε (fun s => W (i :: α) s) τ‖ ^ 2)
      (A' := fun (i : Fin n) => 2 * ⟪umoll T ε (fun s => W (i :: α) s) t,
        umollD T ε (fun s => W (i :: α) s) t⟫) (x := t)
      (fun i _ => (umoll_hasDerivAt hε (hWtime (i :: α)) t).norm_sq)
    have hfun : (∑ i : Fin n, fun τ => ‖umoll T ε (fun s => W (i :: α) s) τ‖ ^ 2)
        = fun τ => ∑ i : Fin n, ‖umoll T ε (fun s => W (i :: α) s) τ‖ ^ 2 := by
      funext τ
      rw [Finset.sum_apply]
    rw [hfun] at h
    exact h
  rw [show mollEnergy T ε W α
      = fun τ => ∑ i : Fin n, ‖umoll T ε (fun s => W (i :: α) s) τ‖ ^ 2 from rfl]
  exact continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt

/-- **磨光曲线的能量恒等式**（逐 `ε`，层 `α`）：

```text
Φ_ε(t) - Φ_ε(s) = ∫_s^t -2∑ᵢ⟪Dᵢ²ū_ε(τ), ū_ε'(τ)⟫ dτ .
```

由三部分合成：`t ↦ ‖Dᵢū_ε(t)‖²` 的导数（`HasDerivAt.norm_sq`）、逐时刻弱分部积分、
牛顿–莱布尼茨公式。 -/
theorem mollEnergy_hasDerivAt {T ε : ℝ} (hε : 0 < ε) {α : MultiIndex n}
    {W : MultiIndex n → ℝ → En → ℝ}
    (hWmem : ∀ γ s, MemLp (W γ s) 2 Vol)
    (hWtime : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s)))
    (hdW : ∀ s γ, γ.length ≤ 2 → HasWeakDerivMulti (W α s) γ (W (γ ++ α) s)) :
    ∀ t : ℝ, HasDerivAt (mollEnergy T ε W α) (mollEnergyDeriv T ε W α t) t := by
  classical
  have hcurve : ∀ s γ, γ.length ≤ 2 →
      HasWeakDerivMulti (⇑(timeCurve T (fun s => W α s) s)) γ
        (⇑(timeCurve T (fun s => W (γ ++ α) s) s)) :=
    timeCurve_hasWeakDerivMulti_family (k := 2) (F := fun s => W α s)
      (W := fun γ s => W (γ ++ α) s) (fun s => hWmem α s)
      (fun γ s => hWmem (γ ++ α) s) (fun s γ hγ => hdW s γ hγ)
  have hfirst : ∀ (i : Fin n) (s : ℝ),
      HasWeakDeriv (⇑(timeCurve T (fun s => W α s) s))
        (⇑(timeCurve T (fun s => W (i :: α) s) s)) i := by
    intro i s
    have h := hcurve s [i] (by simp)
    exact hasWeakDeriv_of_multi_singleton (n := n) (by
      simpa only [List.cons_append, List.nil_append] using h)
  have hsecond : ∀ (i : Fin n) (s : ℝ),
      HasWeakDeriv (W (i :: α) s) (W (i :: i :: α) s) i := by
    intro i s
    obtain ⟨h', hh', hg'⟩ := hdW s [i, i] (by simp)
    have h1' : HasWeakDerivMulti (W α s) [i] (W (i :: α) s) := hdW s [i] (by simp)
    have hae : h' =ᵐ[Vol] W (i :: α) s := HasWeakDerivMulti.ae_eq hh' h1'
    exact hg'.congr hae (EventuallyEq.refl _ _)
  have hsecond' : ∀ (i : Fin n) (s : ℝ),
      HasWeakDeriv (⇑(timeCurve T (fun s => W (i :: α) s) s))
        (⇑(timeCurve T (fun s => W (i :: i :: α) s) s)) i := by
    intro i s
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) T
    · rw [timeCurve_apply_of_mem hs, timeCurve_apply_of_mem hs]
      exact hasWeakDeriv_h1ZeroLp (hsecond i s) (hWmem (i :: α) s) (hWmem (i :: i :: α) s)
    · rw [timeCurve_apply_of_notMem hs, timeCurve_apply_of_notMem hs]
      exact hasWeakDeriv_coeFn_zero i
  have hD1 : ∀ (i : Fin n) (t : ℝ),
      HasWeakDeriv (fun x => umoll T ε (fun s => W α s) t x)
        (fun x => umoll T ε (fun s => W (i :: α) s) t x) i := by
    intro i t
    exact umoll_hasWeakDeriv_memLpTime (T := T) hε (hWtime α) (hWtime (i :: α)) (hfirst i) t
  have hD2 : ∀ (i : Fin n) (t : ℝ),
      HasWeakDeriv (fun x => umoll T ε (fun s => W (i :: α) s) t x)
        (fun x => umoll T ε (fun s => W (i :: i :: α) s) t x) i := by
    intro i t
    exact umoll_hasWeakDeriv_memLpTime (T := T) hε (hWtime (i :: α)) (hWtime (i :: i :: α))
      (hsecond' i) t
  have hDv : ∀ (i : Fin n) (t : ℝ),
      HasWeakDeriv (fun x => umollD T ε (fun s => W α s) t x)
        (fun x => umollD T ε (fun s => W (i :: α) s) t x) i := by
    intro i t
    exact umollD_hasWeakDeriv_memLpTime (T := T) hε (hWtime α) (hWtime (i :: α)) (hfirst i) t
  -- 逐时刻弱分部积分
  have hbp : ∀ (i : Fin n) (t : ℝ),
      ⟪umoll T ε (fun s => W (i :: α) s) t, umollD T ε (fun s => W (i :: α) s) t⟫
        = -⟪umoll T ε (fun s => W (i :: i :: α) s) t, umollD T ε (fun s => W α s) t⟫ := by
    intro i t
    have h := integral_weakDeriv_mul_weakDeriv_univ
      (f := fun x => umoll T ε (fun s => W α s) t x)
      (f1 := fun x => umoll T ε (fun s => W (i :: α) s) t x)
      (f2 := fun x => umoll T ε (fun s => W (i :: i :: α) s) t x)
      (g := fun x => umollD T ε (fun s => W α s) t x)
      (g1 := fun j => fun x => umollD T ε (fun s => W (j :: α) s) t x)
      (i := i) (hD1 i t) (hD2 i t) (fun j => hDv j t)
      (Lp.memLp _) (Lp.memLp _) (Lp.memLp _) (fun j => Lp.memLp _)
    rw [inner_coeFn_eq_integral, inner_coeFn_eq_integral]
    simpa only [] using h
  -- 导数写成 `mollEnergyDeriv`
  have hsum : ∀ t : ℝ,
      (∑ i : Fin n,
        2 * ⟪umoll T ε (fun s => W (i :: α) s) t, umollD T ε (fun s => W (i :: α) s) t⟫)
        = mollEnergyDeriv T ε W α t := by
    intro t
    rw [mollEnergyDeriv]
    have h1 : (∑ i : Fin n,
        2 * ⟪umoll T ε (fun s => W (i :: α) s) t, umollD T ε (fun s => W (i :: α) s) t⟫)
        = 2 * ∑ i : Fin n,
          ⟪umoll T ε (fun s => W (i :: α) s) t, umollD T ε (fun s => W (i :: α) s) t⟫ := by
      rw [Finset.mul_sum]
    have h2 : (∑ i : Fin n,
          ⟪umoll T ε (fun s => W (i :: α) s) t, umollD T ε (fun s => W (i :: α) s) t⟫)
        = ∑ i : Fin n,
          -⟪umoll T ε (fun s => W (i :: i :: α) s) t, umollD T ε (fun s => W α s) t⟫ :=
      Finset.sum_congr rfl fun i _ => hbp i t
    rw [h1, h2, Finset.sum_neg_distrib]
    ring
  -- 牛顿–莱布尼茨
  have hderiv : ∀ t : ℝ,
      HasDerivAt (mollEnergy T ε W α) (mollEnergyDeriv T ε W α t) t := by
    intro t
    have h := HasDerivAt.sum (u := Finset.univ)
      (A := fun (i : Fin n) (τ : ℝ) => ‖umoll T ε (fun s => W (i :: α) s) τ‖ ^ 2)
      (A' := fun (i : Fin n) => 2 * ⟪umoll T ε (fun s => W (i :: α) s) t,
        umollD T ε (fun s => W (i :: α) s) t⟫) (x := t)
      (fun i _ => (umoll_hasDerivAt hε (hWtime (i :: α)) t).norm_sq)
    have hfun : (∑ i : Fin n, fun τ => ‖umoll T ε (fun s => W (i :: α) s) τ‖ ^ 2)
        = fun τ => ∑ i : Fin n, ‖umoll T ε (fun s => W (i :: α) s) τ‖ ^ 2 := by
      funext τ
      rw [Finset.sum_apply]
    rw [hfun] at h
    rw [hsum t] at h
    rwa [show mollEnergy T ε W α
      = fun τ => ∑ i : Fin n, ‖umoll T ε (fun s => W (i :: α) s) τ‖ ^ 2 from rfl]
  exact hderiv

theorem mollify_energyIdentity {T ε : ℝ} (hε : 0 < ε) {α : MultiIndex n}
    {W : MultiIndex n → ℝ → En → ℝ}
    (hWmem : ∀ γ s, MemLp (W γ s) 2 Vol)
    (hWtime : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s)))
    (hdW : ∀ s γ, γ.length ≤ 2 → HasWeakDerivMulti (W α s) γ (W (γ ++ α) s))
    (s₀ t₀ : ℝ) (hst : s₀ ≤ t₀) :
    mollEnergy T ε W α t₀ - mollEnergy T ε W α s₀
      = ∫ τ in s₀..t₀, mollEnergyDeriv T ε W α τ := by
  have hderiv := mollEnergy_hasDerivAt (T := T) (W := W) hε hWmem hWtime hdW
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := mollEnergy T ε W α) (f' := mollEnergyDeriv T ε W α) (a := s₀) (b := t₀)
    (fun x _ => hderiv x)
    ((continuous_mollEnergyDeriv (T := T) (W := W) hε hWtime).intervalIntegrable s₀ t₀)
  exact hFTC.symm

end MollEnergy

/-! ## 5. `ε → 0` 的极限（`S09p` 第 5 步）

本节把逐 `ε` 的能量恒等式取极限。关键工具是把 `L²` 类的收敛包装成 `Lp` 空间的收敛，
再用 Hilbert 空间内积的连续性（避免逐点 Hölder 估计）。
-/

section Limit

/-- **内积的 `L²` 类收敛**：若两族 `L²` 曲线在 `eLpNorm` 意义下各自收敛，则
`∫⟪X_ε, Y_ε⟫ → ∫⟪X, Y⟫`。 -/
theorem tendsto_integral_inner_of_eLpNorm {β : Type*} {l : Filter β} {μ : Measure ℝ}
    {X Y : β → ℝ → L2v} {X₀ Y₀ : ℝ → L2v}
    (hX : ∀ b, MemLp (fun t => X b t) 2 μ) (hY : ∀ b, MemLp (fun t => Y b t) 2 μ)
    (hX₀ : MemLp X₀ 2 μ) (hY₀ : MemLp Y₀ 2 μ)
    (hXc : Tendsto (fun b => eLpNorm (fun t => X b t - X₀ t) 2 μ) l (𝓝 0))
    (hYc : Tendsto (fun b => eLpNorm (fun t => Y b t - Y₀ t) 2 μ) l (𝓝 0)) :
    Tendsto (fun b => ∫ t, ⟪X b t, Y b t⟫ ∂μ) l (𝓝 (∫ t, ⟪X₀ t, Y₀ t⟫ ∂μ)) := by
  classical
  -- `Lp` 空间中的元素
  set P : β → Lp L2v 2 μ := fun b => (hX b).toLp (fun t => X b t) with hP
  set Q : β → Lp L2v 2 μ := fun b => (hY b).toLp (fun t => Y b t) with hQ
  set P₀ : Lp L2v 2 μ := hX₀.toLp X₀ with hP₀
  set Q₀ : Lp L2v 2 μ := hY₀.toLp Y₀ with hQ₀
  have hPc : Tendsto P l (𝓝 P₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hfun : ∀ b, P b - P₀ = ((hX b).sub hX₀).toLp (fun t => X b t - X₀ t) := by
      intro b
      simp only [hP, hP₀]
      exact (MemLp.toLp_sub (hX b) hX₀).symm
    have hnorm : ∀ b, ‖P b - P₀‖ = (eLpNorm (fun t => X b t - X₀ t) 2 μ).toReal := by
      intro b
      rw [hfun b, Lp.norm_toLp]
    have hlim := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hXc
    simpa only [Function.comp_def, hnorm, ENNReal.toReal_zero] using hlim
  have hQc : Tendsto Q l (𝓝 Q₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hfun : ∀ b, Q b - Q₀ = ((hY b).sub hY₀).toLp (fun t => Y b t - Y₀ t) := by
      intro b
      simp only [hQ, hQ₀]
      exact (MemLp.toLp_sub (hY b) hY₀).symm
    have hnorm : ∀ b, ‖Q b - Q₀‖ = (eLpNorm (fun t => Y b t - Y₀ t) 2 μ).toReal := by
      intro b
      rw [hfun b, Lp.norm_toLp]
    have hlim := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hYc
    simpa only [Function.comp_def, hnorm, ENNReal.toReal_zero] using hlim
  -- 内积连续
  have hinner : Tendsto (fun b => ⟪P b, Q b⟫) l (𝓝 ⟪P₀, Q₀⟫) := by
    have h1 : Tendsto (fun b => ⟪P b, Q b⟫ - ⟪P₀, Q₀⟫) l (𝓝 0) := by
      have hsplit : ∀ b, ⟪P b, Q b⟫ - ⟪P₀, Q₀⟫
          = ⟪P b - P₀, Q b⟫ + ⟪P₀, Q b - Q₀⟫ := by
        intro b
        rw [inner_sub_left, inner_sub_right]
        ring
      have hPnorm : Tendsto (fun b => ‖P b - P₀‖) l (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hPc
      have hQnorm : Tendsto (fun b => ‖Q b - Q₀‖) l (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hQc
      have hb1 : Tendsto (fun b => ⟪P b - P₀, Q b⟫) l (𝓝 0) := by
        have hb : Tendsto (fun b => ‖P b - P₀‖ * ‖Q b‖) l (𝓝 (0 * ‖Q₀‖)) :=
          hPnorm.mul hQc.norm
        have hle : ∀ b, ‖⟪P b - P₀, Q b⟫‖ ≤ ‖P b - P₀‖ * ‖Q b‖ :=
          fun b => norm_inner_le_norm _ _
        have := squeeze_zero_norm hle (by simpa using hb)
        simpa using this
      have hb2 : Tendsto (fun b => ⟪P₀, Q b - Q₀⟫) l (𝓝 0) := by
        have hb : Tendsto (fun b => ‖P₀‖ * ‖Q b - Q₀‖) l (𝓝 (‖P₀‖ * 0)) :=
          tendsto_const_nhds.mul hQnorm
        have hle : ∀ b, ‖⟪P₀, Q b - Q₀⟫‖ ≤ ‖P₀‖ * ‖Q b - Q₀‖ :=
          fun b => norm_inner_le_norm _ _
        have := squeeze_zero_norm hle (by simpa using hb)
        simpa using this
      have hsum := hb1.add hb2
      simpa only [hsplit, add_zero] using hsum
    have hconst : Tendsto (fun _ : β => ⟪P₀, Q₀⟫) l (𝓝 ⟪P₀, Q₀⟫) := tendsto_const_nhds
    have h2 := h1.add hconst
    simpa only [sub_add_cancel, zero_add] using h2
  -- 把 `Lp` 内积换回积分
  have hlimEq : ⟪P₀, Q₀⟫ = ∫ t, ⟪X₀ t, Y₀ t⟫ ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hX₀, MemLp.coeFn_toLp hY₀] with t h1 h2
    rw [h1, h2]
  rw [hlimEq] at hinner
  refine hinner.congr' ?_
  filter_upwards with b
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (hX b), MemLp.coeFn_toLp (hY b)] with t h1 h2
  rw [h1, h2]

end Limit

/-! ## 5b. 极限对象的可积性 -/

section LimitIntegrable

/-- 有限和的积分（逐点相加）。 -/
theorem integrable_finset_sum' {ι : Type*} {μ : Measure ℝ} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun t => ∑ i ∈ s, f i t) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- 有界函数与 `L²` 曲线的乘积仍属 `L²`。 -/
theorem memLp_smul_of_bound {μ : Measure ℝ} {w : ℝ → ℝ} {C : ℝ}
    (hw : ∀ t, ‖w t‖ ≤ C) (hwmeas : AEStronglyMeasurable w μ)
    {X : ℝ → L2v} (hX : MemLp X 2 μ) :
    MemLp (fun t => w t • X t) 2 μ := by
  refine MemLp.of_le_mul (c := C) hX (hwmeas.smul hX.aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hw t) (norm_nonneg _)

/-- 有界函数的乘法保持 `eLpNorm` 收敛。 -/
theorem tendsto_eLpNorm_smul_of_bound {β : Type*} {l : Filter β} {μ : Measure ℝ}
    {w : ℝ → ℝ} {C : ℝ} (hw : ∀ t, ‖w t‖ ≤ C) (hwmeas : AEStronglyMeasurable w μ)
    {X : β → ℝ → L2v} {X₀ : ℝ → L2v}
    (hX : ∀ b, MemLp (X b) 2 μ) (hX₀ : MemLp X₀ 2 μ)
    (h : Tendsto (fun b => eLpNorm (fun t => X b t - X₀ t) 2 μ) l (𝓝 0)) :
    Tendsto (fun b => eLpNorm (fun t => w t • X b t - w t • X₀ t) 2 μ) l (𝓝 0) := by
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hw 0)
  have hEq : (fun b => eLpNorm (fun t => w t • X b t - w t • X₀ t) 2 μ)
      = fun b => eLpNorm (fun t => w t • (X b t - X₀ t)) 2 μ := by
    funext b
    congr 1
    funext t
    rw [smul_sub]
  rw [hEq]
  have hbound : ∀ b, eLpNorm (fun t => w t • (X b t - X₀ t)) 2 μ
      ≤ ENNReal.ofReal C * eLpNorm (fun t => X b t - X₀ t) 2 μ := by
    intro b
    have hmeas : AEStronglyMeasurable (fun t => X b t - X₀ t) μ :=
      (hX b).aestronglyMeasurable.sub hX₀.aestronglyMeasurable
    calc eLpNorm (fun t => w t • (X b t - X₀ t)) 2 μ
        ≤ eLpNorm (fun t => C • (X b t - X₀ t)) 2 μ := by
          refine eLpNorm_mono (hwmeas.smul hmeas) fun t => ?_
          have hC' : ‖C‖ = C := by rw [Real.norm_eq_abs, abs_of_nonneg hC]
          rw [norm_smul, norm_smul, hC']
          exact mul_le_mul_of_nonneg_right (hw t) (norm_nonneg _)
      _ = ENNReal.ofReal C * eLpNorm (fun t => X b t - X₀ t) 2 μ := by
          rw [show (fun t => C • (X b t - X₀ t)) = C • (fun t => X b t - X₀ t) from rfl,
            eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hC]
  have hcont : Continuous fun x : ℝ≥0∞ => ENNReal.ofReal C * x :=
    ENNReal.continuous_const_mul (by simp)
  have hlim0 : Tendsto (fun b => ENNReal.ofReal C *
      eLpNorm (fun t => X b t - X₀ t) 2 μ) l (𝓝 0) := by
    have h2 := hcont.tendsto (0 : ℝ≥0∞) |>.comp h
    simpa [Function.comp_def] using h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ≥0∞))) hlim0
    (Eventually.of_forall fun b => zero_le) (Eventually.of_forall hbound)

/-- `timeCurve` 的范数平方可积。 -/
theorem integrable_timeCurve_norm_sq {T : ℝ} {f : ℝ → En → ℝ}
    (hf : MemLpTime 2 T (fun t => h1ZeroLpVol (f t))) :
    Integrable (fun t => ‖timeCurve T f t‖ ^ 2) (volume.restrict (Set.Ioo 0 T)) := by
  have hmem : MemLp (timeCurve T f) 2 (volume.restrict (Set.Ioo 0 T)) :=
    (timeCurve_memLp (T := T) hf).mono_measure Measure.restrict_le_self
  have h := hmem.integrable_norm_rpow (p := 2) (by norm_num) (by simp)
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- `L²` 曲线的内积可积。 -/
theorem integrable_inner_of_memLp {μ : Measure ℝ} {X Y : ℝ → L2v}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun t => ⟪X t, Y t⟫) μ := by
  have h1 : MemLp (fun t => ‖X t‖) 2 μ := hX.norm
  have h2 : MemLp (fun t => ‖Y t‖) 2 μ := hY.norm
  have hmul : Integrable (fun t => ‖X t‖ * ‖Y t‖) μ :=
    MemLp.integrable_mul (p := 2) (q := 2) h1 h2
  refine hmul.mono' (hX.aestronglyMeasurable.inner hY.aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  exact norm_inner_le_norm _ _

/-- 极限一阶能量可积。 -/
theorem integrable_limEnergy {T : ℝ} {α : MultiIndex n} {W : MultiIndex n → ℝ → En → ℝ}
    (hW : ∀ γ, MemLpTime 2 T (fun t => h1ZeroLpVol (W γ t))) :
    Integrable (fun t => ∑ i : Fin n, ‖timeCurve T (fun s => W (i :: α) s) t‖ ^ 2)
      (volume.restrict (Set.Ioo 0 T)) :=
  integrable_finset_sum' _ (fun i _ => integrable_timeCurve_norm_sq (hW (i :: α)))

/-- 极限一阶能量的导数可积。 -/
theorem integrable_limEnergyDeriv {T : ℝ} {α : MultiIndex n}
    {W V : MultiIndex n → ℝ → En → ℝ}
    (hW : ∀ γ, MemLpTime 2 T (fun t => h1ZeroLpVol (W γ t)))
    (hV : MemLpTime 2 T (fun t => h1ZeroLpVol (V α t))) :
    Integrable (fun t => ∑ i : Fin n,
      ⟪timeCurve T (fun s => W (i :: i :: α) s) t, timeCurve T (fun s => V α s) t⟫)
      (volume.restrict (Set.Ioo 0 T)) :=
  integrable_finset_sum' _ (fun i _ =>
    integrable_inner_of_memLp
      ((timeCurve_memLp (hW (i :: i :: α))).mono_measure Measure.restrict_le_self)
      ((timeCurve_memLp hV).mono_measure Measure.restrict_le_self))

end LimitIntegrable

/-! ## 5c. 逐 `ε` 的弱导数形式与「支集离端点」的极限 -/

section InteriorLimit

/-- **`C¹` 曲线的弱导数**：若 `Φ` 处处以 `G` 为导数，则 `G` 是 `Φ` 的时间弱导数。 -/
theorem hasWeakDerivTime_of_hasDerivAt {T : ℝ} {Φ G : ℝ → ℝ}
    (hderiv : ∀ t, HasDerivAt Φ (G t) t) (hG : Continuous G) :
    HasWeakDerivTime T Φ G := by
  intro φ hφcd hφc hφsupp
  simp only [smul_eq_mul]
  by_cases hT : 0 < T
  · -- 端点处 φ 为零
    have hφ0 : φ 0 = 0 := by
      by_contra h
      exact (show (0 : ℝ) ∉ Set.Ioo 0 T from by simp) (hφsupp (Function.mem_support.mpr h))
    have hφT : φ T = 0 := by
      by_contra h
      exact (show T ∉ Set.Ioo 0 T from by simp) (hφsupp (Function.mem_support.mpr h))
    -- 分部积分
    have hφderiv : ∀ x ∈ Set.uIcc (0:ℝ) T, HasDerivAt φ (deriv φ x) x :=
      fun x _ => ((hφcd.differentiable (by simp)) x).hasDerivAt
    have hΦderiv : ∀ x ∈ Set.uIcc (0:ℝ) T, HasDerivAt Φ (G x) x := fun x _ => hderiv x
    have hφint : IntervalIntegrable (deriv φ) volume 0 T :=
      (hφcd.continuous_deriv (by simp)).intervalIntegrable 0 T
    have hGint : IntervalIntegrable G volume 0 T := hG.intervalIntegrable 0 T
    have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul hφderiv hΦderiv hφint hGint
    -- 端点项消失
    have hIBP' : (∫ x in (0:ℝ)..T, φ x * G x) = -∫ x in (0:ℝ)..T, deriv φ x * Φ x := by
      rw [hIBP, hφ0, hφT, zero_mul, zero_mul, sub_zero, zero_sub]
    -- 区间积分换成 `Ioo`
    have h1 : (∫ t in Set.Ioo 0 T, deriv φ t * Φ t) = ∫ t in (0:ℝ)..T, deriv φ t * Φ t := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    have h2 : (∫ t in Set.Ioo 0 T, φ t * G t) = ∫ t in (0:ℝ)..T, φ t * G t := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    rw [h1, h2, hIBP']
    ring
  · -- `T ≤ 0`：`Ioo 0 T` 为空，`φ = 0`
    have hφzero : φ = 0 := by
      funext t
      by_contra h
      have ht : t ∈ Set.Ioo 0 T := hφsupp (Function.mem_support.mpr h)
      simp only [Set.mem_Ioo] at ht
      linarith [ht.1, ht.2]
    rw [hφzero]
    simp

end InteriorLimit

/-!
## 6. 未交付的部分（诚实声明）

本文件交付了 `S09p_EnergyId.lean` 末尾「未交付」列表的**第 4 项**
（磨光曲线的能量恒等式，逐 `ε`：`mollify_energyIdentity`），以及第 5、6 项所需的
下列工具：

* `tendsto_integral_inner_of_eLpNorm`：两族 `L²` 曲线的内积配对收敛
  （经 `Lp` 空间与内积连续性，避免逐点 Hölder 估计）；
* `tendsto_eLpNorm_smul_of_bound`：有界函数的乘法保持 `L²` 收敛；
* `integrable_timeCurve_norm_sq`、`integrable_inner_of_memLp`、`integrable_limEnergy`、
  `integrable_limEnergyDeriv`：极限一阶能量与其导数的 `L¹(0,T)` 归属；
* `hasWeakDerivTime_of_hasDerivAt`：`C¹` 曲线（逐点导数）满足时间弱导数的积分恒等式。

以下各项后由 `S09r_End.lean`–`S09t_IIfin.lean` 完成（`hB` 已消去、定理 4 的 (ii) 已证成）：

1. **`ε → 0` 的极限**（`energyIdentity_H1`）。已有的部件：
   * 逐 `ε` 恒等式 `mollify_energyIdentity` 与 `hasWeakDerivTime_of_hasDerivAt`
     （给出逐 `ε` 的 `HasWeakDerivTime T Φ_ε G_ε`）；
   * 极限对象 `Φ₀ t = ∑ᵢ‖[DᵢD^αū(t)]‖²`、`G₀ t = -2∑ᵢ⟪[Dᵢ²D^αū(t)],[D^αū'(t)]⟫`
     的 `L¹(0,T)` 归属；
   * `L²` 收敛（`umoll_tendsto_eLpNorm`、`umollD_tendsto_eLpNorm`）与
     `tendsto_integral_inner_of_eLpNorm`（在紧子区间上）。
   缺的是把这三者拼成 `HasWeakDerivTime T Φ₀ G₀`：对检验函数
   `φ ∈ C_c^∞(0,T)`，先对支集离端点有正距离的 `φ` 取 `ε → 0`（此时 `G_ε → G₀`
   在 `φ` 的支集上一致可积），再用截断函数 `ψ_δ → 1` 令 `δ → 0`；边界项的估计要用
   `φ(0) = φ(T) = 0` 与 `∫|Φ₀| → 0`。得到 `HasWeakDerivTime` 后，
   `S09m` 的 `osp_w1pTime_calculus`（`p = 1`）直接给出连续代表元、绝对连续性与
   牛顿–莱布尼茨公式，即 `energyIdentity_H1`。
2. **与 `S09m` 的拼装**（`h1_estimate_H1`、`theorem4_ii`）。在 `energyIdentity_H1`
   的接口下，逐层 `α` 用 `S09m.h1_estimate_of_energyIdentities` 得
   `‖D^γū(t)‖²` 的极大值估计，再对 `γ` 求和代入 `S09o.theorem4_ii_reduction` 即可
   消掉 `hB`；其中零阶能量由 `S09k.exists_energyIdentity_L2` 提供，
   `|g| ≤ C F`、`|h| ≤ C F`、`Φ ≤ F`、`Ψ ≤ F` 是逐点 Cauchy–Schwarz/Young 不等式。
-/

end ch05s09

end LeanProject.PDE
 
