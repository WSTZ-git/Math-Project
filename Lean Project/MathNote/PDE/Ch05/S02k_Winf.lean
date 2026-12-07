import MathNote.PDE.Approximation.CompositionWkp
import MathNote.PDE.Ch05.S09j_Dual
import MathNote.PDE.WeakDeriv.SobolevInfty

/-!
# 第 5 章 §5.2 proposition:ch05-Winftyp (2)：半范数的齐次性（零件）

对应 LaTeX：contents/Chapter-05/section-02.tex 的 proposition:ch05-Winftyp 的
\label{proposition:ch05-Winftyp-2}：W^{∞,p}(U) 上不存在与 Fréchet 拓扑相容的
完备范数。

## 本文件的作用

`proposition:ch05-Winftyp` (2) 的完整陈述与证明在 `S02n_WinfLower.lean`
（`not_exists_complete_compatible_norm`）。本文件承载反证法（笔记 Step 1–Step 3）里
与范数计算直接相关的两个零件：

* `wkpENorm_const_smul`：半范数的齐次性 `‖a·u‖_{W^{k,p}} = |a|·‖u‖_{W^{k,p}}`
  （笔记 Step 2 里 `u_n = v_n/(c_n‖v_n‖)` 的范数计算要用）；
* `wkpENorm_eq_zero_of_ae_eq_zero_on`：`u =ᵐ 0` 时 `W^{k,p}` 半范数为零。

## 假设约定

`n = 0` 时命题按字面为假（`EuclideanSpace ℝ (Fin 0)` 是单点空间，`W^{∞,p}` 上 `|u(0)|`
就是相容的完备范数），故完整陈述假设 `n ≥ 1`；笔记的 `ℝⁿ` 默认 `n ≥ 1`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- **半范数的齐次性**：‖a·u‖_{W^{k,p}(Ω)} = |a|·‖u‖_{W^{k,p}(Ω)}。

逐多指标用弱导数的唯一性（HasWeakDerivMulti.ae_eq）把 ·u 的弱导数代表
与 ·(u 的弱导数代表) 对齐，再用 eLpNorm_const_smul。 -/
theorem wkpENorm_const_smul {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (a : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u) :
    wkpENorm p k Ω (a • u) (hu.const_mul a) = ENNReal.ofReal |a| * wkpENorm p k Ω u hu := by
  rw [wkpENorm_eq_sum_rep (hu.const_mul a), wkpENorm_eq_sum_rep hu, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  have hlen : l.length ≤ k := mem_listsUpTo.mp hl
  have h1 : HasWeakDerivMulti (a • u) l (wkpRep (hu.const_mul a) l) :=
    (wkpRep_spec (hu.const_mul a) hlen).1
  have h2 : HasWeakDerivMulti (a • u) l (a • wkpRep hu l) :=
    (wkpRep_spec hu hlen).1.const_mul a
  have hae : wkpRep (hu.const_mul a) l =ᵐ[volume] (a • wkpRep hu l) :=
    HasWeakDerivMulti.ae_eq h1 h2
  rw [eLpNorm_congr_ae (ae_restrict_of_ae hae), eLpNorm_const_smul]
  congr 1
  exact Real.eNorm_eq_ofReal_abs a

/-- **Ω 上 a.e. 为零的函数半范数为零**（1 ≤ p）。

对每个多指标取 wkpRep（wkpENorm 定义所用的弱导数代表），用
hasWeakDerivMulti_integral_byParts 把 ∫ D^αu·φ 换成 ∫ u·D^αφ，
后者由 u =ᵐ_Ω 0 为零（D^αφ 的支撑含于 	support φ ⊆ Ω），
再对代表用局部变分法基本引理 ext_ae_eq_zero_of_forall_integral_mul_eq_zero。 -/
theorem wkpENorm_eq_zero_of_ae_eq_zero_on {p : ℝ≥0∞} (hp : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u)
    (hzero : u =ᵐ[volume.restrict Ω] 0) :
    wkpENorm p k Ω u hu = 0 := by
  rw [wkpENorm_eq_sum_rep]
  refine Finset.sum_eq_zero (fun l hl => ?_)
  have hlen : l.length ≤ k := mem_listsUpTo.mp hl
  have hspec := wkpRep_spec hu hlen
  have hLI : LocallyIntegrableOn (wkpRep hu l) Ω := locallyIntegrableOn_of_locallyIntegrable_restrict (hspec.2.locallyIntegrable hp)
  have hg0 : wkpRep hu l =ᵐ[volume.restrict Ω] 0 := by
    refine ext_ae_eq_zero_of_forall_integral_mul_eq_zero hΩ hLI (fun φ hφ hc hsub => ?_)
    have hDsub : ∀ x ∉ Ω, iterDeriv φ l.reverse x = 0 := by
      intro x hx
      exact image_eq_zero_of_notMem_tsupport
        (fun hmem => hx (hsub (tsupport_iterDeriv_subset l.reverse hmem)))
    have h1 := LeanProject.PDE.ch05s09.hasWeakDerivMulti_integral_byParts l (wkpRep hu l) hspec.1 φ hφ hc
    have h2 : ∫ x, u x * iterDeriv φ l.reverse x = 0 := by
      rw [ext_integral_congr_ae_restrict hzero hDsub]
      simp
    rw [h2] at h1
    have hsign : (-1 : ℝ) ^ l.length ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp h1.symm).resolve_left hsign
  rw [eLpNorm_congr_ae hg0]
  simp

end LeanProject.PDE
