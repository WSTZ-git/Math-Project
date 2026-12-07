import MathNote.PDE.Ch05.S05d_TraceGeneralK

/-!
# §5.5 (iii) 的 `⊇` 方向：一般 `k` 的 `ker T_k ⊆ W^{k,p}_0(U)`

对应 LaTeX：`contents/Chapter-05/section-05.tex`，
`theorem:ch05-零迹函数-一般` 的 (3)（`eq:ch05-一般零迹-核`）的 `⊇` 方向，
证明见 Step 5–8（第 363–721 行）。

## 1. 平移下的弱导数不变性（`eq:ch05-证明-平移导数`，第 566–572 行）

笔记第 566 行写「$W_\delta=\tau_{\delta e_n}V|_{\mathbb{R}^n_+}$，其中
$\tau_{\delta e_n}V(x):=V(x-\delta e_n)$；故 $W_\delta\in W^{m,p}(\mathbb{R}^n_+)$，
且 $D^\alpha W_\delta=(\tau_{\delta e_n}D^\alpha V)|_{\mathbb{R}^n_+}$」。
Mathlib v4.36 没有 `LocallyIntegrable.comp_sub_right`，这里自行拼出。

## 2. Step 7 的平移–磨光逼近断言（第 551–639 行）

## 本文件不负责的部分（下一轮的前置）

* Step 7 的**归纳主体**（第 641–666 行）的假设是 `T_m^+ v = 0`，其中
  `T_m^+` 是笔记 Step 3 第 327–349 行用
  `X_m := \overline{C^m_c(\overline{ℝⁿ₊})}^{W^{m,p}(ℝⁿ₊)}` 与半空间迹估计
  `eq:ch05-证明-半空间迹估计` 造出的**半空间迹算子**。库里只有**有界 `C¹` 区域**上的
  `traceOperatorCore`（`Trace/Trace.lean:195`）与半空间迹**不等式**
  （`traceHalfSpaceEstimate`），没有 `X_m` 上延拓出的 `T_m^+`；
  因此第 641–666 行的归纳还不能陈述。补齐 `T_m^+`（`X_m` 的定义、`C^m_c` 在
  `W^{m,p}(ℝⁿ₊)` 中的逼近、延拓与约化 `T_{m-1}^+(D_i v) = 0` 的相容性）
  是 Step 7 剩余部分的唯一前置。
* Step 8（第 668–721 行）与一般 `k` 的 `ker T_k ⊆ W^{k,p}_0(U)` 依赖上述归纳，
  以及「`W^{1,p}_0`-性沿各阶导数提升到 `W^{k,p}_0`」；后者在一般开集上的证明本身
  也要走 Step 5 的坐标卡，故未在本文件内完成。

-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal Pointwise

set_option linter.style.haveILetI false

namespace LeanProject.PDE

variable {n : ℕ}

/-- 沿第 `i` 个坐标方向平移 `c` 的向量 `c eᵢ`。 -/
noncomputable def coordShift (i : Fin n) (c : ℝ) : traceRn n :=
  c • EuclideanSpace.single i (1 : ℝ)

/-- `(c eᵢ)ᵢ = c`。 -/
@[simp] theorem coordShift_apply (i : Fin n) (c : ℝ) : coordShift (n := n) i c i = c := by
  simp [coordShift]

/-! ## 1. 平移下的弱导数不变性（`eq:ch05-证明-平移导数`） -/

/-- **平移 `x ↦ x - a` 是保测的**。 -/
theorem measurePreserving_sub_right (a : traceRn n) :
    MeasurePreserving (fun x : traceRn n => x - a) volume volume := by
  have h := measurePreserving_add_right (volume : Measure (traceRn n)) (-a)
  simpa [sub_eq_add_neg] using h

/-- `x ↦ x - a` 是可测嵌入（其实是同胚）。 -/
theorem measurableEmbedding_sub_right (a : traceRn n) :
    MeasurableEmbedding (fun x : traceRn n => x - a) :=
  (Homeomorph.subRight a).measurableEmbedding

/-- **平移保持局部可积性**：`u` 局部可积 ⟹ `x ↦ u (x - a)` 局部可积。

证明用局部可积的紧集刻画 `locallyIntegrable_iff` 与保测映射下的积分换元
（`MeasurePreserving.integrableOn_image`）。 -/
theorem locallyIntegrable_comp_sub_right {u : traceRn n → ℝ} (hu : LocallyIntegrable u volume)
    (a : traceRn n) : LocallyIntegrable (fun x => u (x - a)) volume := by
  rw [locallyIntegrable_iff] at hu ⊢
  intro k hk
  have hk' : IsCompact ((fun x : traceRn n => x - a) '' k) :=
    hk.image (by fun_prop)
  exact (MeasurePreserving.integrableOn_image (f := u) (s := k)
    (measurePreserving_sub_right a) (measurableEmbedding_sub_right a)).mp (hu _ hk')

/-- **平移下的弱导数不变性**（`eq:ch05-证明-平移导数` 的 `|α| = 1` 情形）：

若 `g` 是 `u` 沿 `eᵢ` 的弱导数，则 `x ↦ g (x - a)` 是 `x ↦ u (x - a)` 沿 `eᵢ` 的弱导数。

证明：分部积分号下作平移代换 `x = y + a`（`integral_sub_right_eq_self`），
再把 `HasWeakDeriv u g i` 用到检验函数 `ψ(y) = φ(y + a)` 上
（`fderiv` 的链式法则：`∂ᵢψ(y) = ∂ᵢφ(y+a)`）。 -/
theorem hasWeakDeriv_comp_sub_right {u g : traceRn n → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) (a : traceRn n) :
    HasWeakDeriv (fun x => u (x - a)) (fun x => g (x - a)) i := by
  refine ⟨locallyIntegrable_comp_sub_right h.1 a,
    locallyIntegrable_comp_sub_right h.2.1 a, ?_⟩
  intro φ hφ hc
  -- 检验函数 `ψ(y) := φ(y + a)`
  set ψ : traceRn n → ℝ := fun y => φ (y + a) with hψ
  have hψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ :=
    hφ.comp (contDiff_id.add contDiff_const)
  have hψc : HasCompactSupport ψ := by
    simpa [hψ, Function.comp_def] using hc.comp_homeomorph (Homeomorph.addRight a)
  have key := h.integral_eq_neg hψcd hψc
  -- `∂ᵢψ(y) = ∂ᵢφ(y+a)`
  have hderiv : ∀ y : traceRn n,
      (fderiv ℝ ψ y) (EuclideanSpace.single i 1)
        = (fderiv ℝ φ (y + a)) (EuclideanSpace.single i 1) := by
    intro y
    have h1 : HasFDerivAt (fun z : traceRn n => z + a)
        (ContinuousLinearMap.id ℝ (traceRn n)) y := by
      simpa using (hasFDerivAt_id (x := y)).add_const a
    have h2 : HasFDerivAt φ (fderiv ℝ φ (y + a)) (y + a) :=
      ((hφ.differentiable (by simp)).differentiableAt).hasFDerivAt
    have h3 := h2.comp y h1
    have h4 : fderiv ℝ ψ y = fderiv ℝ φ (y + a) := by
      simpa [hψ, Function.comp_def] using h3.fderiv
    rw [h4]
  -- 分部积分号下的平移代换
  have hL : ∫ x, u (x - a) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ y, u y * (fderiv ℝ ψ y) (EuclideanSpace.single i 1) := by
    have hbase := integral_sub_right_eq_self
      (f := fun y => u y * (fderiv ℝ ψ y) (EuclideanSpace.single i 1)) a (μ := volume)
    have h1 : ∫ x, u (x - a) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
        = ∫ x, u (x - a) * (fderiv ℝ ψ (x - a)) (EuclideanSpace.single i 1) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hderiv (x - a), sub_add_cancel]
    exact h1.trans hbase
  have hR : ∫ x, g (x - a) * φ x = ∫ y, g y * ψ y := by
    have hbase := integral_sub_right_eq_self (f := fun y => g y * ψ y) a (μ := volume)
    have h1 : ∫ x, g (x - a) * φ x = ∫ x, g (x - a) * ψ (x - a) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hψ, sub_add_cancel]
    exact h1.trans hbase
  rw [hL, hR]
  exact key

/-- **多指标平移不变性**（`eq:ch05-证明-平移导数`）。 -/
theorem hasWeakDerivMulti_comp_sub_right {u g : traceRn n → ℝ} {is : MultiIndex n}
    (h : HasWeakDerivMulti u is g) (a : traceRn n) :
    HasWeakDerivMulti (fun x => u (x - a)) is (fun x => g (x - a)) := by
  induction is generalizing g with
  | nil =>
      show (fun x => g (x - a)) = (fun x => u (x - a))
      rw [show g = u from h]
  | cons i is ih =>
      obtain ⟨h', hh', hg'⟩ := h
      exact ⟨fun x => h' (x - a), ih hh', hasWeakDeriv_comp_sub_right hg' a⟩

/-- 平移后的函数仍在 `L^p` 中。 -/
theorem memLp_comp_sub_right {p : ℝ≥0∞} {f : traceRn n → ℝ} (hf : MemLp f p volume)
    (a : traceRn n) : MemLp (fun x => f (x - a)) p volume :=
  hf.comp_measurePreserving (measurePreserving_sub_right a)

/-- `MemWkpOn` 在全空间上的平移不变性。 -/
theorem memWkpOn_univ_comp_sub_right {p : ℝ≥0∞} {k : ℕ} {u : traceRn n → ℝ}
    (hu : MemWkpOn p k Set.univ u) (a : traceRn n) :
    MemWkpOn p k Set.univ (fun x => u (x - a)) := by
  intro is his
  obtain ⟨g, hg, hmem⟩ := hu is his
  refine ⟨fun x => g (x - a), hasWeakDerivMulti_comp_sub_right hg a, ?_⟩
  simpa using memLp_comp_sub_right (by simpa using hmem) a

/-- 平移后的函数仍具紧支撑。 -/
theorem hasCompactSupport_comp_sub_right {f : traceRn n → ℝ} (hc : HasCompactSupport f)
    (a : traceRn n) : HasCompactSupport (fun x => f (x - a)) :=
  hc.comp_homeomorph (Homeomorph.subRight a)

/-! ## 2. Step 7 的平移–磨光逼近断言（`theorem:ch05-零迹函数-一般`，`section-05.tex` 第 581–669 行） -/

/-- 沿 `eᵢ` 平移的坐标公式：`(z - c eᵢ)ᵢ = zᵢ - c`。 -/
theorem sub_coordShift_apply (z : traceRn n) (i : Fin n) (c : ℝ) :
    (fun w : traceRn n => w i) (z - coordShift i c) = z i - c := by
  simp [coordShift]

/-- **平移–磨光后的函数的支集**（`eq:ch05-证明-平移支集` 与 `eq:ch05-证明-磨光支集`）：

设 `V` 在 `{xᵢ ≤ 0}` 上为零。则 `mollify ε (τ_{δeᵢ}V)` 在 `{xᵢ ≤ δ - 2ε}` 上为零，
从而（取闭包）其支集含于 `{xᵢ ≥ δ - 2ε}`。

证明：若 `xᵢ ≤ δ - 2ε`，则对一切 `‖x - y‖ < 2ε` 有 `yᵢ < δ`，
故 `(y - δeᵢ)ᵢ < 0`，`V (y - δeᵢ) = 0`；由 `mollify_eq_zero_of_eq_zero_on_ball` 得
`mollify ε (τ_{δeᵢ}V) x = 0`。 -/
theorem tsupport_mollify_shift_subset {V : traceRn n → ℝ} {i : Fin n} {ε δ : ℝ}
    (hε : 0 < ε) (hVzero : ∀ x : traceRn n, x i ≤ 0 → V x = 0) :
    tsupport (mollify ε hε (fun x => V (x - coordShift i δ)))
      ⊆ {x : traceRn n | δ - 2 * ε ≤ x i} := by
  have hsupp : Function.support (mollify ε hε (fun x => V (x - coordShift i δ)))
      ⊆ {x : traceRn n | δ - 2 * ε < x i} := by
    intro x hx
    by_contra hcon
    rw [Set.mem_ofPred_eq, not_lt] at hcon
    refine hx ?_
    refine mollify_eq_zero_of_eq_zero_on_ball hε (fun y hy => ?_)
    have hcoord : y i - x i ≤ ‖y - x‖ := by
      have h1 := PiLp.norm_apply_le (y - x) i
      have h2 : ‖(y - x) i‖ = |y i - x i| := by simp
      rw [h2] at h1
      exact le_trans (le_abs_self _) h1
    have hyi : y i < δ := by
      have h3 : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
      rw [h3] at hy
      linarith
    have hzero : (fun w : traceRn n => w i) (y - coordShift i δ) ≤ 0 := by
      rw [sub_coordShift_apply]
      linarith
    exact hVzero _ hzero
  have hclosed : IsClosed {x : traceRn n | δ - 2 * ε ≤ x i} :=
    isClosed_le (f := fun _ : traceRn n => δ - 2 * ε) (g := fun x : traceRn n => x i)
      continuous_const (by fun_prop)
  have hstep : ∀ y : traceRn n, y ∈ {x : traceRn n | δ - 2 * ε < x i} →
      y ∈ {x : traceRn n | δ - 2 * ε ≤ x i} := by
    intro y hy
    show δ - 2 * ε ≤ y i
    exact le_of_lt (show δ - 2 * ε < y i from hy)
  exact closure_minimal (fun x hx => hstep x (hsupp hx)) hclosed

/-- 从 `𝓝[>] 0` 上的最终性质中取出一个正数。 -/
theorem exists_pos_lt_of_eventually_nhdsWithin {P : ℝ → Prop}
    (h : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), P ε) {b : ℝ} (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ε < b ∧ P ε := by
  have hmem : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
    rw [show closure (Set.Ioi (0 : ℝ)) = Set.Ici (0 : ℝ) from closure_Ioi (0 : ℝ)]
    exact Set.self_mem_Ici
  have hNB : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
    mem_closure_iff_nhdsWithin_neBot.mp hmem
  haveI := hNB
  have h2 : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε ∧ ε < b := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hb)] with t ht1 ht2
    exact ⟨ht1, ht2⟩
  obtain ⟨ε, hP, hε1, hε2⟩ := (h.and h2).exists
  exact ⟨ε, hε1, hε2, hP⟩

/-- 磨光在 `L^p` 中逼近原函数（`nhdsWithin` 形式）。 -/
theorem tendsto_mollify_eLpNorm_nhdsWithin {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {f : traceRn n → ℝ} (hf : MemLp f p volume) :
    Tendsto (fun ε : ℝ => eLpNorm
      (fun x => lpToolsMollify (n := n) ε f x - f x) p volume)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  mollify_tendsto_Lp' (n := n) hp1 hp hf

set_option maxHeartbeats 1600000 in
/-- **Step 7 的平移–磨光逼近断言**（`theorem:ch05-零迹函数-一般`，`section-05.tex` 第 581–669 行）：

设 `1 ≤ p < ∞`、`m ≥ 1`、`V ∈ W^{m,p}(ℝⁿ)`、`V` 在开半空间 `{xᵢ > 0}` 之外为零、
且 `V` 具紧支撑。则 `V|_{ℝⁿ₊} ∈ W^{m,p}_0(ℝⁿ₊)`。

证明按笔记第 555–639 行：
`W_δ := τ_{δeᵢ}V|_{ℝⁿ₊}`（`eq:ch05-证明-平移函数`），由 `V` 在 `{xᵢ ≤ 0}` 上为零得
`spt W_δ ⊆ {xᵢ ≥ δ}`（`eq:ch05-证明-平移支集`）；`D^αW_δ = (τ_{δeᵢ}D^αV)|_{ℝⁿ₊}`
（`eq:ch05-证明-平移导数`，即 `hasWeakDerivMulti_comp_sub_right`）；
`‖τ_{δeᵢ}D^αV - D^αV‖_{L^p} → 0`（`eq:ch05-证明-平移收敛分量`，
`lpTools_tendsto_eLpNorm_sub_translation`）。
再取 `0 < ε < δ/2`、`W_{δ,ε} := η_ε * W_δ`（`eq:ch05-证明-磨光函数`），
`D^αW_{δ,ε} = η_ε * D^αW_δ`（`eq:ch05-证明-磨光收敛`，`approx_iterDeriv_mollify`），
其支集含于 `{xᵢ ≥ δ - 2ε} ⊆ ℝⁿ₊`（`eq:ch05-证明-磨光支集`，`tsupport_mollify_shift_subset`），
故 `W_{δ,ε} ∈ C_c^∞(ℝⁿ₊)`。对每个 `j` 取 `δ_j`、`ε_j` 使两段误差各足够小，
三角不等式即得 `eq:ch05-证明-序列选取`。 -/
theorem memWkp0On_halfSpace_of_zeroExtension {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {m : ℕ} (hm : 1 ≤ m) {i : Fin n} {V : traceRn n → ℝ}
    (hV : MemWkpOn p m Set.univ V)
    (hVzero : ∀ x : traceRn n, x ∉ traceHalfSpaceAt i → V x = 0)
    (hc : HasCompactSupport V) :
    MemWkp0On p m (traceHalfSpaceAt i) V := by
  classical
  haveI hne : NeZero n := ⟨fun h => by subst h; exact i.elim0⟩
  set g : MultiIndex n → traceRn n → ℝ := cbJet hV with hgdef
  have hgspec : ∀ is, is.length ≤ m → HasWeakDerivMulti V is (g is) := fun is his =>
    cbJet_spec hV his
  have hgmem : ∀ is, is.length ≤ m → MemLp (g is) p volume := by
    intro is his; simpa using cbJet_memLp hV his
  have hVzero' : ∀ x : traceRn n, x i ≤ 0 → V x = 0 := by
    intro x hx
    refine hVzero x (fun h => ?_)
    have h' : (0 : ℝ) < x i := h
    linarith
  have hVloc : LocallyIntegrable V volume := by
    have h := cbJet_locallyIntegrable hV hm ([] : MultiIndex n)
    rwa [cbJet_nil] at h
  have hVH : MemWkpOn p m (traceHalfSpaceAt i) V := by
    intro is his
    exact ⟨g is, hgspec is his, (hgmem is his).mono_measure Measure.restrict_le_self⟩
  refine ⟨hVH, ?_⟩
  -- 每个 `j` 造一个试验函数
  have hex : ∀ j : ℕ, ∃ w : traceRn n → ℝ, TestFunction (traceHalfSpaceAt i) w ∧
      ∀ is ∈ listsUpTo (n := n) m,
        eLpNorm (fun x => iterDeriv w is x - g is x) p
          (volume.restrict (traceHalfSpaceAt i)) < ENNReal.ofReal ((j : ℝ) + 1)⁻¹ := by
    intro j
    set q4 : ℝ≥0∞ := ENNReal.ofReal (((j : ℝ) + 1)⁻¹ / 4) with hq4
    have hq4pos : 0 < q4 := ENNReal.ofReal_pos.mpr (by positivity)
    have hq4sum : q4 + q4 < ENNReal.ofReal ((j : ℝ) + 1)⁻¹ := by
      rw [hq4, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      have hpos : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := by positivity
      have hhalf : ((j : ℝ) + 1)⁻¹ / 4 + ((j : ℝ) + 1)⁻¹ / 4 = ((j : ℝ) + 1)⁻¹ / 2 := by
        ring
      rw [hhalf]
      linarith
    -- 第一步：取 `δ`（`eq:ch05-证明-平移收敛`）
    have hδev : ∀ is ∈ listsUpTo (n := n) m, ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        eLpNorm (fun x => g is (x - coordShift i δ) - g is x) p volume ≤ q4 := by
      intro is his
      have hism : is.length ≤ m := mem_listsUpTo.mp his
      have htend := lpTools_tendsto_eLpNorm_sub_translation (n := n) hp1 hp (hgmem is hism)
      have hcontc : Continuous fun δ : ℝ => coordShift (n := n) i δ := by
        simp only [coordShift]
        fun_prop
      have hzero : coordShift (n := n) i (0 : ℝ) = 0 := by simp [coordShift]
      have hcont : Tendsto (fun δ : ℝ => coordShift (n := n) i δ)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : traceRn n)) := by
        have h0 := hcontc.tendsto (0 : ℝ)
        rw [hzero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      have hcomp := htend.comp hcont
      rw [ENNReal.tendsto_nhds_zero] at hcomp
      exact hcomp q4 hq4pos
    have hδall : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ is ∈ listsUpTo (n := n) m,
          eLpNorm (fun x => g is (x - coordShift i δ) - g is x) p volume ≤ q4 :=
      (Finset.eventually_all (listsUpTo (n := n) m)).2 hδev
    obtain ⟨δ, hδpos, hδsmall, hδok⟩ :=
      exists_pos_lt_of_eventually_nhdsWithin (P := fun δ : ℝ =>
        ∀ is ∈ listsUpTo (n := n) m,
          eLpNorm (fun x => g is (x - coordShift i δ) - g is x) p volume ≤ q4) hδall one_pos
    -- 第二步：取 `ε`（`eq:ch05-证明-磨光收敛` 与 `eq:ch05-证明-磨光支集`）
    have hεev : ∀ is ∈ listsUpTo (n := n) m, ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        eLpNorm (fun x => lpToolsMollify (n := n) ε (fun y => g is (y - coordShift i δ)) x
          - g is (x - coordShift i δ)) p volume ≤ q4 := by
      intro is his
      have hism : is.length ≤ m := mem_listsUpTo.mp his
      have hmem : MemLp (fun y => g is (y - coordShift i δ)) p volume :=
        memLp_comp_sub_right (hgmem is hism) (coordShift i δ)
      have htend := tendsto_mollify_eLpNorm_nhdsWithin (n := n) hp1 hp hmem
      rw [ENNReal.tendsto_nhds_zero] at htend
      exact htend q4 hq4pos
    have hεall : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ is ∈ listsUpTo (n := n) m,
          eLpNorm (fun x => lpToolsMollify (n := n) ε (fun y => g is (y - coordShift i δ)) x
            - g is (x - coordShift i δ)) p volume ≤ q4 :=
      (Finset.eventually_all (listsUpTo (n := n) m)).2 hεev
    obtain ⟨ε, hεpos, hεsmall, hεok⟩ :=
      exists_pos_lt_of_eventually_nhdsWithin (P := fun ε : ℝ =>
        ∀ is ∈ listsUpTo (n := n) m,
          eLpNorm (fun x => lpToolsMollify (n := n) ε (fun y => g is (y - coordShift i δ)) x
            - g is (x - coordShift i δ)) p volume ≤ q4) hεall (by linarith : 0 < δ / 2)
    refine ⟨mollify ε hεpos (fun x => V (x - coordShift i δ)), ?_, ?_⟩
    · -- 试验函数：光滑 + 紧支撑 + 支集含于半空间
      refine ⟨?_, ?_, ?_⟩
      · exact mollify_contDiff (locallyIntegrable_comp_sub_right hVloc (coordShift i δ)) ε hεpos
      · exact mollify_hasCompactSupport (hasCompactSupport_comp_sub_right hc (coordShift i δ))
          ε hεpos
      · intro x hx
        have h1 : δ - 2 * ε ≤ x i := tsupport_mollify_shift_subset hεpos hVzero' hx
        have h2 : 0 < δ - 2 * ε := by linarith
        show 0 < x i
        linarith
    · -- 各阶导数的 `L^p` 误差（`eq:ch05-证明-两段估计`）
      intro is his
      have hism : is.length ≤ m := mem_listsUpTo.mp his
      have hderiv : iterDeriv (mollify ε hεpos (fun x => V (x - coordShift i δ))) is
          = mollify ε hεpos (fun y => g is (y - coordShift i δ)) :=
        approx_iterDeriv_mollify (n := n) is
          (hasWeakDerivMulti_comp_sub_right (hgspec is hism) (coordShift i δ)) ε hεpos
      rw [hderiv]
      have hmoll : eLpNorm (fun x => mollify ε hεpos (fun y => g is (y - coordShift i δ)) x
            - g is (x - coordShift i δ)) p volume ≤ q4 := by
        have hh := hεok is his
        rwa [lpToolsMollify_of_pos hεpos] at hh
      have hsplit : (fun x => mollify ε hεpos (fun y => g is (y - coordShift i δ)) x - g is x)
          = fun x => (mollify ε hεpos (fun y => g is (y - coordShift i δ)) x
              - g is (x - coordShift i δ)) + (g is (x - coordShift i δ) - g is x) := by
        funext x
        ring
      rw [hsplit]
      calc eLpNorm (fun x => (mollify ε hεpos (fun y => g is (y - coordShift i δ)) x
              - g is (x - coordShift i δ)) + (g is (x - coordShift i δ) - g is x)) p
            (volume.restrict (traceHalfSpaceAt i))
          ≤ eLpNorm (fun x => mollify ε hεpos (fun y => g is (y - coordShift i δ)) x
              - g is (x - coordShift i δ)) p (volume.restrict (traceHalfSpaceAt i))
            + eLpNorm (fun x => g is (x - coordShift i δ) - g is x) p
              (volume.restrict (traceHalfSpaceAt i)) := eLpNorm_add_le hp1
        _ ≤ eLpNorm (fun x => mollify ε hεpos (fun y => g is (y - coordShift i δ)) x
              - g is (x - coordShift i δ)) p volume
            + eLpNorm (fun x => g is (x - coordShift i δ) - g is x) p volume :=
            add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self)
              (eLpNorm_mono_measure _ Measure.restrict_le_self)
        _ ≤ q4 + q4 := add_le_add hmoll (hδok is his)
        _ < ENNReal.ofReal ((j : ℝ) + 1)⁻¹ := hq4sum
  choose w hwtest hwconv using hex
  refine ⟨w, hwtest, fun is his => ⟨g is, hgspec is his, ?_⟩⟩
  have hcast : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((j : ℝ) + 1)⁻¹ := by
    intro j
    rw [← ENNReal.ofReal_natCast,
      show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; ring,
      ENNReal.ofReal_inv_of_pos (by positivity)]
  have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal ((j : ℝ) + 1)⁻¹) atTop (nhds 0) := by
    have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have h' : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (nhds 0) := by
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
    rw [show (fun j : ℕ => ((j + 1 : ℕ) : ℝ≥0∞)⁻¹)
      = fun j : ℕ => ENNReal.ofReal ((j : ℝ) + 1)⁻¹ from funext hcast] at h'
    exact h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun j => bot_le) (fun j => (hwconv j is (mem_listsUpTo.mpr his)).le)

end LeanProject.PDE
