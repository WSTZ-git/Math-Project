import MathNote.PDE.Ch05.S05m_Push

/-!
# 第 5 章 §5.5 (iii)⊇：T_k⁺ v_i = 0 与 Step 8 的拼接

对应 LaTeX：contents/Chapter-05/section-05.tex，Step 5（第 461–483 行）与
Step 8（第 752–837 行）。

## 一、本文件已交付：C^k 函数的边界迹估计

S05d_HalfSpaceTrace.lean 的迹估计 eLpNorm_iterDeriv_le_traceConst
只对 **C^∞** 紧支撑函数成立。而 Step 5 中出现的
_{i,m} = (ζ_i u_m)∘Ψ_i 只有 **C^k** 正则性（Ψ_i 只 C^k），
T_k⁺ 却量化在 C^∞_c 逼近序列上。要把两者接起来，
必须有一条 C^k 版本的迹估计。本文件第一节把它补上：

* exists_traceEstimate_one：
 维超平面版本，由
  BoundaryTools.bnd_trace_inequality_halfSpace（只要求 ContDiff ℝ 1）
  与归一化常数桥 exists_bndSurfMeasure_eq_smul_traceHyperplaneMeasure 拼成；
* exists_traceEstimate_fin：C^k 版本，对 D^{is}φ（它是 C^1）再用一次即得；
* iterDeriv_sub_fin：iterDeriv 对减法的线性（有限阶版本；
  S05d 的 iterDeriv_sub' 只对 C^∞ 成立）。

这三条是 T_k⁺ v_i = 0 与 Step 8 两块共用的卡点。

## 二、后续文件接手的部分（本文件的入口）

### 2.1 T_k⁺ v_i = 0（TmPlusZero p k (lastCoord n) V）

剩下的实质卡点是『**推前序列的 W^{k,p} 收敛**』
（笔记 eq:ch05-证明-vim收敛，第 461 行）：θ_m := (ζ u_m)∘Ψ_i、
θ := (ζ u)∘Ψ_i（二者都是全局函数，且支集含于 B(0,r_i)），需要
‖D^γθ_m - D^γθ‖_{L^p(B_i⁺)} → 0。

‖D^{is}θ_m‖_{L^p(B_i⁰;σ)} → 0（|is| ≤ k-1）已由
S05h_KderTrace.tendsto_eLpNorm_iterDeriv_comp（配合 S05j 的
	endsto_eLpNorm_iterDeriv_mul_cutoff）给出，只差一步测度换算
（θ_m 在 {y_t = 0} 上的 B_i⁰ 之外恒为零）。

推前序列收敛的建议路线：

1. extMemWkpOnLoc 对减法封闭（用 extHasWeakDerivOn.sub 逐阶推）；
2. 对 w_m := ζ·u_m - ζ·u 用 S04s_Fin.ext_exists_comp_loc_le_k（Θ = Ψ_i|_{B_i⁺}），得
   wkpENormLoc p k B_i⁺ (θ_m - θ) ≤ C · wkpENormLoc p k U w_m；
3. 证 wkpENormLoc p k U (ζ u_m - ζ u) → 0（Leibniz + u_m → u 于 W^{k,p}(U)）；
4. 用 ExtWkpJet.eq_jet、extHasWeakDerivMultiOn.ae_eq_restrict 把射流换成 cbJet；
5. 对任意 admissible φ_j 与 θ_m 的差用本文件的 exists_traceEstimate_fin，
   对角线取 m = m(j)，得 Tendsto (‖D^{is}φ_j‖_tr) 0，再用
   	mPlusZero_of_exists。

### 2.2 Step 8 的拼接

按 NOTES_ISSUES.md 第 8 条的修正：截断 χ 取 C_c^∞(B(0,r_i))，不取
C_c^∞(B_i⁺)（后者不存在，因为 spt v_i 可以贴住 {y_t = 0}）。然后：

1. i = 0 内部片：S05j_Sup.memWkp0On_mul_of_tsupport_subset（已有）；
2. 边界片：Step 7 的 memWkp0On_indicator_of_traceZero_gen 需 MemXm、
   TmPlusZero、HasCompactSupport；得 MemWkp0On p k ℝⁿ₊ V 后乘 χ，
   由 TestFunction 的 	support ⊆ B(0,r_i) ∩ ℝⁿ₊ 得 MemWkp0On p k B_i⁺ V；
3. 乘截断回 C_c^∞、经拉平卡推回 U、单位分解求和（笔记
   eq:ch05-证明-cutoff 至 eq:ch05-证明-包含2）。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal Pointwise

set_option maxHeartbeats 3200000
set_option linter.unusedVariables false

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、`C^k` 紧支撑函数的边界迹估计 -/

/-- **`C^1` 紧支撑函数的超平面迹估计**（`n` 维版本，常数允许依赖 `i`）。

这是 `BoundaryTools.bnd_trace_inequality_halfSpace` 经归一化常数桥
`exists_bndSurfMeasure_eq_smul_traceHyperplaneMeasure`
（`bndSurfMeasure i 0 = a • traceHyperplaneMeasure i`）搬到 `traceHyperplaneMeasure i`
上的形式。与 `traceHalfSpaceEstimate` 的区别只在正则性要求：那里要 `C^∞`，这里只要 `C^1`。 -/
theorem exists_traceEstimate_one [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (i : Fin n) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (g : traceRn n → ℝ), ContDiff ℝ 1 g → HasCompactSupport g →
      eLpNorm g p (traceHyperplaneMeasure i)
        ≤ C * (eLpNorm g p (volume.restrict (traceHalfSpaceAt i))
            + ∑ j : Fin n,
                eLpNorm (iterDeriv g [j]) p (volume.restrict (traceHalfSpaceAt i))) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨Cb, hCbtop, hCb⟩ := bnd_trace_inequality_halfSpace (n := N) i hp1 hptop
  obtain ⟨a, ha0, hatop, hsurf⟩ := exists_bndSurfMeasure_eq_smul_traceHyperplaneMeasure
    (N := N) i
  have hsurf' : traceHyperplaneMeasure (n := N + 1) i
      = a⁻¹ • bndSurfMeasure (n := N) i 0 := by
    rw [hsurf, smul_smul, ENNReal.inv_mul_cancel ha0 hatop, one_smul]
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hrp : (0 : ℝ) < 1 / p.toReal := by
    have := ENNReal.toReal_pos hp0 hptop; positivity
  refine ⟨a⁻¹ ^ (1 / p.toReal) * Cb, ?_, ?_⟩
  · exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hrp.le (ENNReal.inv_ne_top.mpr ha0)) hCbtop
  · intro g hg hc
    have hdiv : (1 / p).toReal = 1 / p.toReal := by
      rw [one_div, ENNReal.toReal_inv, one_div]
    have hsm : eLpNorm g p (traceHyperplaneMeasure i)
        = a⁻¹ ^ (1 / p.toReal) * eLpNorm g p (bndSurfMeasure (n := N) i 0) := by
      rw [hsurf', eLpNorm_smul_measure_of_ne_zero (c := a⁻¹) (ENNReal.inv_ne_zero.mpr hatop),
        smul_eq_mul, hdiv]
    rw [hsm]
    have key : eLpNorm g p (bndSurfMeasure (n := N) i 0)
        ≤ Cb * (eLpNorm g p (volume.restrict (traceHalfSpaceAt i))
            + ∑ j : Fin (N + 1),
                eLpNorm (iterDeriv g [j]) p (volume.restrict (traceHalfSpaceAt i))) :=
      hCb g hg hc
    calc a⁻¹ ^ (1 / p.toReal) * eLpNorm g p (bndSurfMeasure (n := N) i 0)
        ≤ a⁻¹ ^ (1 / p.toReal) * (Cb * (eLpNorm g p (volume.restrict (traceHalfSpaceAt i))
            + ∑ j : Fin (N + 1),
                eLpNorm (iterDeriv g [j]) p (volume.restrict (traceHalfSpaceAt i)))) :=
          mul_le_mul_right key _
      _ = (a⁻¹ ^ (1 / p.toReal) * Cb)
            * (eLpNorm g p (volume.restrict (traceHalfSpaceAt i))
              + ∑ j : Fin (N + 1),
                  eLpNorm (iterDeriv g [j]) p (volume.restrict (traceHalfSpaceAt i))) := by
          ring

/-- **`C^k` 紧支撑函数的边界迹估计**：`φ ∈ C^k_c`、`|is| ≤ k-1` 时

`‖D^{is}φ|_{y_n=0}‖_{L^p} ≤ C · Σ_{|γ|≤k} ‖D^γφ‖_{L^p(ℝⁿ₊)}`

（`S05d` 的 `eLpNorm_iterDeriv_le_traceConst` 的 `C^k` 版本）。

证明：`D^{is}φ` 是 `C^1` 紧支撑的，对它用 `exists_traceEstimate_one`；
右端出现的 `∂_j(D^{is}φ) = D^{(j::is)}φ`，而 `|j::is| ≤ k`。 -/
theorem exists_traceEstimate_fin [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (i : Fin n) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (k : ℕ), 1 ≤ k → ∀ (φ : traceRn n → ℝ),
      ContDiff ℝ (k : ℕ∞) φ → HasCompactSupport φ →
      ∀ (is : MultiIndex n), is.length ≤ k - 1 →
        eLpNorm (iterDeriv φ is) p (traceHyperplaneMeasure i)
          ≤ C * ∑ γ ∈ listsUpTo (n := n) k,
              eLpNorm (iterDeriv φ γ) p (volume.restrict (traceHalfSpaceAt i)) := by
  obtain ⟨C, hCtop, hC⟩ := exists_traceEstimate_one (n := n) hp1 hptop i
  refine ⟨C * (1 + (n : ℝ≥0∞)), ?_, ?_⟩
  · exact ENNReal.mul_lt_top hCtop
      (ENNReal.add_lt_top.mpr ⟨by norm_num, ENNReal.natCast_lt_top n⟩)
  intro k hk φ hφ hc is his
  have hlen : is.length + 1 ≤ k := by omega
  have hf1 : ContDiff ℝ 1 (iterDeriv φ is) := contDiff_iterDeriv_fin hφ is 1 hlen
  have hfc : HasCompactSupport (iterDeriv φ is) := hasCompactSupport_iterDeriv hc is
  set S : ℝ≥0∞ := ∑ γ ∈ listsUpTo (n := n) k,
    eLpNorm (iterDeriv φ γ) p (volume.restrict (traceHalfSpaceAt i)) with hS
  have hmem : ∀ (γ : MultiIndex n), γ.length ≤ k →
      eLpNorm (iterDeriv φ γ) p (volume.restrict (traceHalfSpaceAt i)) ≤ S := by
    intro γ hγ
    exact Finset.single_le_sum (f := fun γ => eLpNorm (iterDeriv φ γ) p
      (volume.restrict (traceHalfSpaceAt i))) (fun _ _ => bot_le) (mem_listsUpTo.mpr hγ)
  have hbound := hC (iterDeriv φ is) hf1 hfc
  calc eLpNorm (iterDeriv φ is) p (traceHyperplaneMeasure i)
      ≤ C * (eLpNorm (iterDeriv φ is) p (volume.restrict (traceHalfSpaceAt i))
          + ∑ j : Fin n,
              eLpNorm (iterDeriv (iterDeriv φ is) [j]) p
                (volume.restrict (traceHalfSpaceAt i))) := hbound
    _ ≤ C * (S + ∑ _j : Fin n, S) := by
        refine mul_le_mul_right ?_ _
        refine add_le_add (hmem is (by omega)) (Finset.sum_le_sum (fun j _ => ?_))
        have hjeq : iterDeriv (iterDeriv φ is) [j] = iterDeriv φ (j :: is) := by
          rw [← otherSpaces.iterDeriv_append]
          rfl
        rw [hjeq]
        exact hmem (j :: is) (by simp only [List.length_cons]; omega)
    _ = (C * (1 + (n : ℝ≥0∞))) * S := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **迭代导数对减法线性（有限阶版本）**（`S05d` 的 `iterDeriv_sub'` 只对 `C^∞` 成立）。 -/
theorem iterDeriv_sub_fin {k : ℕ} {u v : traceRn n → ℝ}
    (hu : ContDiff ℝ (k : ℕ∞) u) (hv : ContDiff ℝ (k : ℕ∞) v) :
    ∀ (is : MultiIndex n), is.length ≤ k →
      iterDeriv (u - v) is = fun x => iterDeriv u is x - iterDeriv v is x := by
  intro is
  induction is with
  | nil => intro _; rfl
  | cons i is ih =>
      intro his
      have his' : is.length ≤ k := by simp only [List.length_cons] at his; omega
      have hlen : is.length + 1 ≤ k := by simp only [List.length_cons] at his; omega
      have hu' : ContDiff ℝ ((is.length + 1 : ℕ) : ℕ∞) u := by
        exact hu.of_le (by exact_mod_cast hlen)
      have hv' : ContDiff ℝ ((is.length + 1 : ℕ) : ℕ∞) v := by
        exact hv.of_le (by exact_mod_cast hlen)
      have hu1 : ContDiff ℝ 1 (iterDeriv u is) := contDiff_iterDeriv_fin hu is 1 hlen
      have hv1 : ContDiff ℝ 1 (iterDeriv v is) := contDiff_iterDeriv_fin hv is 1 hlen
      rw [iterDeriv_cons, ih his', iterDeriv_cons, iterDeriv_cons]
      funext x
      change (fderiv ℝ (iterDeriv u is - iterDeriv v is) x)
          (EuclideanSpace.single i 1)
        = (fderiv ℝ (iterDeriv u is) x) (EuclideanSpace.single i 1)
          - (fderiv ℝ (iterDeriv v is) x) (EuclideanSpace.single i 1)
      rw [fderiv_sub (hu1.differentiable (by simp)).differentiableAt
        (hv1.differentiable (by simp)).differentiableAt]
      rfl

end LeanProject.PDE
