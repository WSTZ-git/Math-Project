import MathNote.PDE.Ch05.S05n_Step8

/-!
# 第 5 章 §5.5 (iii)⊇：推前序列的 W^{k,p} 收敛

对应 LaTeX：contents/Chapter-05/section-05.tex，Step 5（第 401–441 行）。

## 一、eq:ch05-证明-vim收敛：推前序列的 W^{k,p} 收敛

笔记第 436–441 行：

> 由 proposition:ch05-复合Wkp 应用于 (ζ_i u_m)-(ζ_i u) 与 Ψ_i，
> 并注意 u_m → u 于 W^{k,p}(U)，得 _{i,m} → v_i 于 W^{k,p}(B_i⁺)。

S05m_Push.exists_comp_pushforward 已给出**与 u 无关**的半范数界
‖(ζw)∘Ψ‖_{W^{k,p}(B_i⁺)} ≤ C ‖ζw‖_{W^{k,p}(U)}（C 只依赖拉平卡）。
把它用在 w := u_m - u 上即得上述收敛。本文件补齐这条推理，并补两条辅助估计：

* extJetClassical、extWkpJetDiff、extWkpJetMulCutoff：射流层面对减法与乘紧支撑
  光滑乘子封闭；
* eLpNorm_leib_le：乘子不增 L^p 半范数（Leibniz 展开的逐项界）。

结论 	endsto_iterDeriv_comp_pushforward 正是笔记的 eq:ch05-证明-vim收敛：
|α| ≤ k 时 D^α v_{i,m} → D^α v_i 于 L^p(B_i⁺)。

## 二、Step 8 的拼接（已由 `S05p_Done.lean`、`S05q_Closed.lean`、`S05r_End.lean` 完成）

按笔记第 668–721 行，ker T_k ⊆ W^{k,p}_0(U) 的拼接分成三步，所需的砖块现在都已就位：

1. **乘截断**（第 675–685 行，eq:ch05-证明-cutoff、eq:ch05-证明-vi）：
   由 Step 7 得 _i ∈ W^{k,p}_0(ℝⁿ₊)；取 χ ∈ C_c^∞(B(0,r_i))（**不是** C_c^∞(B_i⁺)，
   见 NOTES_ISSUES 第 8 条）使 χ ≡ 1 于 	support v_i 的一个开邻域，则
   χ w_j 是 C_c^∞(B_i⁺) 中的试验函数且 χ ≡ 1 于 	support v_i，故
   χ w_j → v_i 于 W^{k,p}(B_i⁺)，即 _i ∈ W^{k,p}_0(B_i⁺)。
   判据：leib_eq_jet_of_eqOn_one（Approximation.lean）、	support_mul_subset_left/right；
2. **拉回 U**（第 692–701 行，eq:ch05-证明-uij）：u_{i,j} := v_{i,j}∘Φ_i 只有 C^k
   正则性（NOTES_ISSUES 第 43 条：Φ_i 只 C^k），故须用磨光 u_{i,j,ε} ∈ C_c^∞(U∩W_i)
   替代；u_{i,j,ε} → ζ_i u 于 W^{k,p}(U) 由 S05k_CkChart.exists_comp_memWkp（拉回）与
   extWkpJetOf/HasWeakDerivMulti.ae_eq 的射流比较给出；
3. **单位分解求和**（第 708–716 行）：u = Σ_i ζ_i u，用 MemWkp0On.add 与
   exists_smoothPartitionOfUnity_compact。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal Pointwise

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、有界区域上连续函数的 L^p 归属 -/

/-- 有界开区域上的连续函数属于 L^p（p 任意）。 -/
theorem memLp_restrict_of_continuous_of_bounded {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    MemLp f p (volume.restrict Ω) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  have hK : IsCompact (closure Ω) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hΩb.closure⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
  exact hC x (subset_closure hx)

/-! ## 二、射流层面对减法与乘紧支撑光滑乘子封闭 -/

/-- **经典射流**：各阶取经典迭代导数 iterDeriv w is（w 在 Ω 上 C^k）。 -/
noncomputable def extJetClassical {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ (k : ℕ∞) w) :
    ExtWkpJet p k Ω w where
  jet is := iterDeriv w is
  nil := iterDeriv_nil w
  memLp is his := memLp_restrict_of_continuous_of_bounded hΩo hΩb
    (contDiff_iterDeriv_fin hw is 0 (by simpa using his)).continuous
  step is i hle := by
    have hle' : is.length + 1 ≤ k := by simp only [List.length_cons] at hle; omega
    exact ext_hasWeakDerivOn_iterDeriv_of_contDiffOn hΩo hw.contDiffOn hle' i

/-- 经典射流的各阶就是经典迭代导数。 -/
theorem extJetClassical_jet {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ (k : ℕ∞) w) (is : MultiIndex n) :
    (extJetClassical (p := p) hΩo hΩb hw).jet is = iterDeriv w is := rfl

/-- **差射流**： - w 的射流取 D^is v - D^is w（ 经典、w 的射流已给）。 -/
noncomputable def extWkpJetDiff {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k Ω w)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ (k : ℕ∞) v) (hp1 : 1 ≤ p) :
    ExtWkpJet p k Ω (v - w) where
  jet is := fun x => iterDeriv v is x - J.jet is x
  nil := by
    simp only [iterDeriv_nil, J.nil]
    funext x
    rfl
  memLp is his := ((extJetClassical hΩo hΩb hv).memLp is his).sub (J.memLp is his)
  step is i hle := by
    have hle' : is.length ≤ k := by simp only [List.length_cons] at hle; omega
    refine extHasWeakDerivOn.sub
      ((extJetClassical (p := p) hΩo hΩb hv).locallyIntegrableOn hp1 hle')
      (J.locallyIntegrableOn hp1 hle')
      ((extJetClassical (p := p) hΩo hΩb hv).locallyIntegrableOn hp1 hle)
      (J.locallyIntegrableOn hp1 hle) ?_ ?_
    · exact (extJetClassical (p := p) hΩo hΩb hv).step is i hle
    · exact J.step is i hle

/-- 差射流的各阶就是经典差。 -/
theorem extWkpJetDiff_jet {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k Ω w)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ (k : ℕ∞) v) (hp1 : 1 ≤ p)
    (is : MultiIndex n) :
    (extWkpJetDiff hΩo hΩb J hv hp1).jet is = fun x => iterDeriv v is x - J.jet is x := rfl

/-- 射流的「截断延拓」：|t| > k 时取零。

ExtWkpJet.memLp 只约束 |t| ≤ k，而 Leibniz 公式需要全族的可积性。 -/
noncomputable def extJetTrunc {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (J : ExtWkpJet p k U u) : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ :=
  fun t => if t.length ≤ k then J.jet t else 0

theorem extJetTrunc_of_le {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (J : ExtWkpJet p k U u) {t : MultiIndex n} (ht : t.length ≤ k) :
    extJetTrunc J t = J.jet t := by
  rw [extJetTrunc]
  exact ite_eq_left ht

theorem memLp_extJetTrunc {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (J : ExtWkpJet p k U u) (t : MultiIndex n) :
    MemLp (extJetTrunc J t) p (volume.restrict U) := by
  rw [extJetTrunc]
  by_cases ht : t.length ≤ k
  · rw [ite_eq_left ht]; exact J.memLp t ht
  · rw [ite_eq_right ht]; exact MemLp.zero

/-- **射流乘紧支撑光滑乘子**。 -/
noncomputable def extWkpJetMulCutoff {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (J : ExtWkpJet p k U v) {ζ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ) (hζc : HasCompactSupport ζ) (hp1 : 1 ≤ p) :
    ExtWkpJet p k U (fun x => ζ x * v x) where
  jet is := leib ζ (extJetTrunc J) is
  nil := by
    rw [leib_nil]
    funext x
    rw [extJetTrunc_of_le J (t := []) (by simp), J.nil]
  memLp is his :=
    memLp_leib_of_hasCompactSupport hζ hζc (fun t => memLp_extJetTrunc J t) is
  step is i hle := by
    have hVstep : ∀ (t : MultiIndex n) (j : Fin n), (j :: t).length ≤ k →
        extHasWeakDerivOn (extJetTrunc J t) (extJetTrunc J (j :: t)) U j := by
      intro t j ht
      rw [extJetTrunc_of_le J (Nat.le_of_succ_le ht), extJetTrunc_of_le J ht]
      exact J.step t j ht
    exact extHasWeakDerivOn_leib_step_of_hasCompactSupport (U := U) hζ hζc hp1
      (fun t => memLp_extJetTrunc J t) hVstep i (is := is) (by simpa using hle)

/-- 乘子射流的各阶就是 Leibniz 和。 -/
theorem extWkpJetMulCutoff_jet {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (J : ExtWkpJet p k U v) {ζ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ) (hζc : HasCompactSupport ζ) (hp1 : 1 ≤ p)
    (is : MultiIndex n) :
    (extWkpJetMulCutoff J hζ hζc hp1).jet is = leib ζ (extJetTrunc J) is := rfl

/-- leib 只看 |t| ≤ |α| 的项：故截断延拓不影响 |α| ≤ k 阶的 Leibniz 和。 -/
theorem leib_extJetTrunc_eq {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (J : ExtWkpJet p k U u) (ζ : EuclideanSpace ℝ (Fin n) → ℝ)
    {α : MultiIndex n} (hα : α.length ≤ k) :
    leib ζ (extJetTrunc J) α = leib ζ J.jet α := by
  rw [leib_fun_eq, leib_fun_eq]
  funext x
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [extJetTrunc_of_le J (le_trans (subIdx_length_le α (cmask σ)) hα)]

/-! ## 三、乘子不增 L^p 半范数（Leibniz 展开的逐项界） -/

/-- **Leibniz 展开的 L^p 界**：‖D^α(ζ·v)‖_{L^p(U)} ≤ Σ_σ M_σ ‖D^{α-σ}v‖_{L^p(U)}，
其中 M_σ 是 D^{subIdx α σ}ζ 的一致界。 -/
theorem eLpNorm_leib_le {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    {α : MultiIndex n} (hα : α.length ≤ k)
    {M : Mask α → ℝ} (hM0 : ∀ σ, 0 ≤ M σ)
    (hM : ∀ (σ : Mask α) (x : EuclideanSpace ℝ (Fin n)),
      |iterDeriv ζ (subIdx α σ) x| ≤ M σ)
    {V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ∀ t, MemLp (V t) p (volume.restrict U)) (hp1 : 1 ≤ p) :
    eLpNorm (leib ζ V α) p (volume.restrict U)
      ≤ ∑ σ : Mask α,
          ENNReal.ofReal (M σ) *
            eLpNorm (V (subIdx α (cmask σ))) p (volume.restrict U) := by
  classical
  rw [leib_fun_eq]
  have hfun : (fun x => ∑ σ : Mask α, iterDeriv ζ (subIdx α σ) x * V (subIdx α (cmask σ)) x)
      = (∑ σ : Mask α,
          fun x => iterDeriv ζ (subIdx α σ) x * V (subIdx α (cmask σ)) x :
            EuclideanSpace ℝ (Fin n) → ℝ) := by
    funext x
    rw [Finset.sum_apply]
  rw [hfun]
  refine (eLpNorm_sum_le (p := p) (μ := volume.restrict U)
    (f := fun σ x => iterDeriv ζ (subIdx α σ) x * V (subIdx α (cmask σ)) x) hp1).trans ?_
  refine Finset.sum_le_sum (fun σ _ => ?_)
  exact ext_eLpNorm_mul_le_of_bound (hM0 σ) ((hV _).aestronglyMeasurable)
    ((contDiff_iterDeriv hζ (subIdx α σ)).continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun x => hM σ x))

/-! ## 四、eq:ch05-证明-vim收敛：推前序列的 W^{k,p} 收敛 -/

set_option maxHeartbeats 4000000 in
/-- **eq:ch05-证明-vim收敛**（笔记第 436–441 行）：推前序列的 W^{k,p} 收敛。

设 u_m → u 于 W^{k,p}(U)（以射流 Ju 与 u_m 的经典导数写出，见 hconv），
_i = (ζu)∘Ψ_i 的局部 W^{k,p} 载体为 hθ。则 D^α v_{i,m} → D^α v_i
于 L^p(B_i⁺)，其中 _{i,m} = (ζu_m)∘Ψ_i，|α| ≤ k。

证明按笔记：对 w_m := ζ(u_m - u) 用 S05m_Push.exists_comp_pushforward
（半范数界 ‖w_m∘Ψ‖ ≤ C‖w_m‖，C 与 m 无关），而
‖w_m‖_{W^{k,p}(U)} → 0 由 hconv 与 Leibniz 估计 eLpNorm_leib_le 给出。 -/
theorem tendsto_iterDeriv_comp_pushforward [NeZero n] {k : ℕ} (hk : 1 ≤ k)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) {x : EuclideanSpace ℝ (Fin n)}
    (C : ExtCkChart (n := n) k U x)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hζc : HasCompactSupport ζ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (Ju : ExtWkpJet p k U u)
    (hθ : extMemWkpOnLoc p k C.ballPlus (fun y => ζ (C.invFun y) * u (C.invFun y)))
    {uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (huₘ : ∀ m, ContDiff ℝ (k : ℕ∞) (uₘ m))
    (hconv : ∀ α : MultiIndex n, α.length ≤ k →
      Tendsto (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - Ju.jet α x) p
        (volume.restrict U)) atTop (nhds 0)) :
    ∀ α : MultiIndex n, α.length ≤ k →
      Tendsto (fun m => eLpNorm (fun y =>
          iterDeriv (fun y => ζ (C.invFun y) * uₘ m (C.invFun y)) α y
            - (extWkpJetOf hθ).jet α y) p (volume.restrict C.ballPlus)) atTop (nhds 0) := by
  classical
  -- ── (0) B_i⁺ 有界开；θ_m 的 C^k 性 ──
  have hBdd : Bornology.IsBounded C.ballPlus :=
    Metric.isBounded_ball.subset Set.inter_subset_left
  have hζk : ContDiff ℝ (k : ℕ∞) ζ := hζ.of_le (by simp)
  have hCcd : ∀ m, ContDiff ℝ (k : ℕ∞) (fun y => ζ (C.invFun y) * uₘ m (C.invFun y)) := by
    intro m
    exact (hζk.comp C.contDiff_invFun).mul ((huₘ m).comp C.contDiff_invFun)
  -- ── (1) ‖ζ(u_m - u)‖_{W^{k,p}(U)} → 0（Leibniz 逐项）──
  have hjet : ∀ α : MultiIndex n, α.length ≤ k →
      Tendsto (fun m => eLpNorm
        ((extWkpJetMulCutoff (extWkpJetDiff hUo hUb Ju (huₘ m) hp1) hζ hζc hp1).jet α)
        p (volume.restrict U)) atTop (nhds 0) := by
    intro α hα
    choose M hM0 hM using fun σ : Mask α =>
      ext_exists_abs_bound_of_continuous
        (contDiff_iterDeriv hζ (subIdx α σ)).continuous
        (hasCompactSupport_iterDeriv hζc (subIdx α σ))
    have hterm : ∀ σ ∈ (Finset.univ : Finset (Mask α)),
        Tendsto (fun m => ENNReal.ofReal (M σ) *
          eLpNorm (extJetTrunc (extWkpJetDiff hUo hUb Ju (huₘ m) hp1)
            (subIdx α (cmask σ))) p (volume.restrict U))
          atTop (nhds 0) := by
      intro σ _
      have hlen : (subIdx α (cmask σ)).length ≤ k :=
        le_trans (subIdx_length_le α (cmask σ)) hα
      refine tendsto_const_mul_zero ENNReal.ofReal_lt_top ?_
      refine (hconv (subIdx α (cmask σ)) hlen).congr' (Eventually.of_forall (fun m => ?_))
      show eLpNorm (fun x => iterDeriv (uₘ m) (subIdx α (cmask σ)) x
            - Ju.jet (subIdx α (cmask σ)) x) p (volume.restrict U)
        = eLpNorm (extJetTrunc (extWkpJetDiff hUo hUb Ju (huₘ m) hp1)
            (subIdx α (cmask σ))) p (volume.restrict U)
      rw [extJetTrunc_of_le (extWkpJetDiff hUo hUb Ju (huₘ m) hp1) hlen, extWkpJetDiff_jet]
    have hsum : Tendsto (fun m => ∑ σ : Mask α, ENNReal.ofReal (M σ) *
        eLpNorm (extJetTrunc (extWkpJetDiff hUo hUb Ju (huₘ m) hp1)
          (subIdx α (cmask σ))) p (volume.restrict U))
        atTop (nhds 0) := tendsto_finset_sum_zero _ hterm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun m => bot_le) (fun m => ?_)
    rw [extWkpJetMulCutoff_jet]
    exact eLpNorm_leib_le (U := U) hζ hα hM0 hM
      (V := extJetTrunc (extWkpJetDiff hUo hUb Ju (huₘ m) hp1))
      (fun t => memLp_extJetTrunc _ t) hp1
  have hJw_tend : Tendsto (fun m => wkpENormLocJet p k U
      (extWkpJetMulCutoff (extWkpJetDiff hUo hUb Ju (huₘ m) hp1) hζ hζc hp1))
      atTop (nhds 0) := by
    have h := tendsto_finset_sum_zero (listsUpTo (n := n) k)
      (fun α hα => hjet α (mem_listsUpTo.mp hα))
    simpa only [wkpENormLocJet] using h
  -- ── (2) 推前的半范数被 C·‖w_m‖ 控制（S05m），故趋于零 ──
  obtain ⟨Mcomp, _hMcomp0, hcomp_le⟩ :=
    ExtCkChart.exists_comp_pushforward (n := n) (x := x) hk hUo hUb hC1 C hp1 hp
  have hcomp_m : ∀ m, ∃ (hcomp : extMemWkpOnLoc p k C.ballPlus
      (fun y => ζ (C.invFun y) * (uₘ m - u) (C.invFun y))),
      wkpENormLoc p k C.ballPlus
          (fun y => ζ (C.invFun y) * (uₘ m - u) (C.invFun y)) hcomp
        ≤ ENNReal.ofReal (extCompConstK n k Mcomp) * wkpENormLocJet p k U
            (extWkpJetMulCutoff (extWkpJetDiff hUo hUb Ju (huₘ m) hp1) hζ hζc hp1) := by
    intro m
    obtain ⟨h1, h2, h3⟩ := hcomp_le (u := uₘ m - u)
      (extWkpJetDiff hUo hUb Ju (huₘ m) hp1).extMemWkpOnLoc hζ hζc
    refine ⟨h2, h3.trans (le_of_eq ?_)⟩
    rw [wkpENormLoc_eq_jet hUo hp1 h1]
  choose hcm hcm_le using hcomp_m
  have hcomp_tend : ∀ α : MultiIndex n, α.length ≤ k →
      Tendsto (fun m => eLpNorm ((extWkpJetOf (hcm m)).jet α) p
        (volume.restrict C.ballPlus)) atTop (nhds 0) := by
    intro α hα
    have hupper : Tendsto (fun m => wkpENormLoc p k C.ballPlus
        (fun y => ζ (C.invFun y) * (uₘ m - u) (C.invFun y)) (hcm m)) atTop (nhds 0) := by
      have h1 : Tendsto (fun m => ENNReal.ofReal (extCompConstK n k Mcomp) *
          wkpENormLocJet p k U
            (extWkpJetMulCutoff (extWkpJetDiff hUo hUb Ju (huₘ m) hp1) hζ hζc hp1))
          atTop (nhds 0) :=
        tendsto_const_mul_zero ENNReal.ofReal_lt_top hJw_tend
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun m => bot_le) (fun m => hcm_le m)
    have hsum : Tendsto (fun m => wkpENormLocJet p k C.ballPlus (extWkpJetOf (hcm m)))
        atTop (nhds 0) := by
      refine hupper.congr' (Eventually.of_forall (fun m => ?_))
      rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun m => bot_le) (fun m => ?_)
    exact Finset.single_le_sum
      (f := fun γ => eLpNorm ((extWkpJetOf (hcm m)).jet γ) p
        (volume.restrict C.ballPlus)) (fun _ _ => bot_le) (mem_listsUpTo.mpr hα)
  -- ── (3) 射流比较：D^α θ_m = D^α((ζ(u_m-u))∘Ψ) + D^α v_i ──
  intro α hα
  have hpt : ∀ (m : ℕ) (y : EuclideanSpace ℝ (Fin n)),
      (fun y => ζ (C.invFun y) * uₘ m (C.invFun y)) y
        = (fun y => ζ (C.invFun y) * (uₘ m - u) (C.invFun y)) y
          + (fun y => ζ (C.invFun y) * u (C.invFun y)) y := by
    intro m y
    simp only [Pi.sub_apply]
    ring
  have hkey : ∀ m, (fun y => iterDeriv (fun y => ζ (C.invFun y) * uₘ m (C.invFun y)) α y
        - (extWkpJetOf hθ).jet α y)
      =ᵐ[volume.restrict C.ballPlus] (extWkpJetOf (hcm m)).jet α := by
    intro m
    have hjeq : (extJetClassical (p := p) C.open_ballPlus hBdd (hCcd m)).jet α
        =ᵐ[volume.restrict C.ballPlus]
          ((extWkpJetOf (hcm m)).add hp1 (extWkpJetOf hθ)).jet α := by
      refine ExtWkpJet.eq_jet_aux C.open_ballPlus ?_
        (extJetClassical (p := p) C.open_ballPlus hBdd (hCcd m))
        ((extWkpJetOf (hcm m)).add hp1 (extWkpJetOf hθ))
        (fun t ht => (extJetClassical (p := p) C.open_ballPlus hBdd (hCcd m)).locallyIntegrableOn hp1 ht)
        (fun t ht => ((extWkpJetOf (hcm m)).add hp1 (extWkpJetOf hθ)).locallyIntegrableOn hp1 ht)
        α hα
      filter_upwards [ae_restrict_mem C.open_ballPlus.measurableSet] with y _
      simpa only [Pi.add_apply] using hpt m y
    have hsumjet : ((extWkpJetOf (hcm m)).add hp1 (extWkpJetOf hθ)).jet α
        = fun y => (extWkpJetOf (hcm m)).jet α y + (extWkpJetOf hθ).jet α y := rfl
    have hclassjet : (extJetClassical (p := p) C.open_ballPlus hBdd (hCcd m)).jet α
        = iterDeriv (fun y => ζ (C.invFun y) * uₘ m (C.invFun y)) α := rfl
    filter_upwards [hjeq] with y hy
    rw [hsumjet] at hy
    rw [hclassjet] at hy
    show iterDeriv (fun y => ζ (C.invFun y) * uₘ m (C.invFun y)) α y
      - (extWkpJetOf hθ).jet α y = (extWkpJetOf (hcm m)).jet α y
    rw [hy]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcomp_tend α hα)
    (fun m => bot_le) (fun m => ?_)
  exact le_of_eq (eLpNorm_congr_ae (hkey m))

end LeanProject.PDE
