import MathNote.PDE.Ch05.S04q_E0Quant
import MathNote.PDE.Ch05.S04k_CkComp
import MathNote.PDE.Ch05.S04e_ExtTheorem
import MathNote.PDE.Ch05.S04m_Gluing
import MathNote.PDE.WeakDeriv.WkpComplete

/-!
# 第 5 章 §4 半空间上的复合估计（`S04r`）

对应 LaTeX：`contents/Chapter-05/section-03.tex`，`proposition:ch05-复合Wkp`
（`section-03.tex` 第 1793–2003 行）；本文件把该命题从「开集卡 + 全空间载体」搬到
**「卡的目标只是开集 `B ⊆ U`、函数只给定在 `U` 上的局部载体」** 的情形，
即 `S04q` 文末 §6.4 所说「半空间版本的复合估计」：

> 边界片 `w = 1_H · χ · (u∘Ψ^{-1})` 只需 `w ∈ W^{k,p}(H)`，
> 而 `H` 上的积分经换元只落在 `U ∩ V_i`。

`S04k` 的 `ext_exists_wkpENormLoc_comp_le_kck` 要求复合的输入是
`MemWkpOn p k Φ.target u`（**全空间**弱导数），而边界片的输入只是
`extMemWkpOnLoc p k U u`（`U` 上的局部弱导数，`U ⊋ Φ.target`）。
本文件补的正是这一步：

* **§1** `C^k` 乘子的 Leibniz 公式（一个因子只到 `C^k`）；
* **§2** 复合射流的逐项 `L^p` 估计（乘子截断版）；
* **§3** 显式公式 `D^α(χ·(h∘Θ)) = leib χ (compWkpJet (D^·h) Θ) α`（`h` 光滑）；
* **§4** 取极限所需的载体搬运（a.e. 相等下转换局部载体与局部半范数）。
  完整的局部载体复合估计（含密度序列取极限，笔记 Step 5–6）
  **尚未交付**；缺口的精确位置与卡点见文末 §5。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| `C^k` 乘子的 Leibniz 公式 | `ext_iterDeriv_mul_eq_leib_of_contDiffOn` |
| 复合射流的逐项 `L^p` 估计（乘子版） | `ext_eLpNorm_leib_compWkpJet_le` |
| 光滑情形的显式公式 | `ext_iterDeriv_mul_comp_eq_leib_compWkpJet` |
| 局部载体沿 a.e. 相等搬运 | `extMemWkpOnLoc_congr`、`ext_wkpENormLoc_congr_ae` |
| `L^p` 零范数蕴含 a.e. 相等 | `ext_ae_eq_of_eLpNorm_sub_eq_zero` |
| 局部载体上的复合估计（取极限待补，见 §5） | — |

## 状态

* **已交付**：`proposition:ch05-复合Wkp` 的逐点公式（`C^k` 卡 + `C^∞` 乘子）、
  逐项 `L^p` 估计（乘子截断版）、以及取极限所需的载体搬运工具。
* **未交付**：密度序列取极限（Step 5–6）与主定理 `ext_exists_comp_loc_le_k`；
  缺口与卡点见文末 §5。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. `C^k` 乘子的 Leibniz 公式 -/

/-- **`C^k` 乘子的 Leibniz 公式**：`f` 在开集 `O` 上 `C^k`、`g` 整体 `C^∞` 时，
对 `|α| ≤ k` 与 `x ∈ O`，
`D^α(f·g)(x) = Σ_σ (D^σ f)(x)·(D^{α∖σ} g)(x)`。

（`S03d` 的 `ext_iterDeriv_mul_eq_leib` 要求 `f`、`g` 都整体 `C^∞`；边界片的
目标侧乘子 `χ` 是 `C^∞`，但复合 `h∘Θ` 只到 `C^k`，故需要本形式。） -/
theorem ext_iterDeriv_mul_eq_leib_of_contDiffOn {k : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ (k : ℕ∞) f O) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    ∀ (is : MultiIndex n), is.length ≤ k → ∀ x ∈ O,
      iterDeriv (fun x => f x * g x) is x = leib f (fun t => iterDeriv g t) is x := by
  intro is
  induction is with
  | nil =>
      intro _ x _
      rw [iterDeriv_nil, leib_nil]
      rfl
  | cons i is ih =>
      intro hk x hx
      have his : is.length ≤ k := by
        simp only [List.length_cons] at hk
        omega
      have hk1 : is.length + 1 ≤ k := by
        simp only [List.length_cons] at hk
        omega
      have hlen : ∀ σ : Mask is, (subIdx is σ).length + 1 ≤ k := by
        intro σ
        have h1 : (subIdx is σ).length ≤ is.length := subIdx_length_le is σ
        omega
      have hev : iterDeriv (fun x => f x * g x) is =ᶠ[𝓝 x]
          fun y => leib f (fun t => iterDeriv g t) is y := by
        filter_upwards [hO.mem_nhds hx] with y hy
        exact ih his y hy
      have hfun : (fun y => leib f (fun t => iterDeriv g t) is y)
          = ∑ σ : Mask is, fun y =>
              iterDeriv f (subIdx is σ) y * iterDeriv g (subIdx is (cmask σ)) y := by
        funext y
        rw [leib_fun_eq]
        rw [Finset.sum_apply]
      have hdiff : ∀ σ ∈ (Finset.univ : Finset (Mask is)),
          DifferentiableAt ℝ (fun y => iterDeriv f (subIdx is σ) y
            * iterDeriv g (subIdx is (cmask σ)) y) x := by
        intro σ _
        exact (ext_differentiableAt_iterDeriv hO hf (hlen σ) hx).mul
          (((contDiff_iterDeriv hg (subIdx is (cmask σ))).differentiable (by simp)).differentiableAt)
      -- 左边：先化成“和”的 `fderiv`，再应用 `sum_apply`
      have hL : (fderiv ℝ (iterDeriv (fun x => f x * g x) is) x)
            (EuclideanSpace.single i 1)
          = ∑ σ : Mask is, (iterDeriv f (i :: subIdx is σ) x
              * iterDeriv g (subIdx is (cmask σ)) x
              + iterDeriv f (subIdx is σ) x
                * iterDeriv g (i :: subIdx is (cmask σ)) x) := by
        rw [hev.fderiv_eq]
        rw [hfun]
        rw [fderiv_sum (u := (Finset.univ : Finset (Mask is)))
          (A := fun σ y => iterDeriv f (subIdx is σ) y
            * iterDeriv g (subIdx is (cmask σ)) y) hdiff]
        rw [sum_apply]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        exact iterDeriv_mul_single (ext_differentiableAt_iterDeriv hO hf (hlen σ) hx)
          (((contDiff_iterDeriv hg (subIdx is (cmask σ))).differentiable (by simp)).differentiableAt)
      -- 右边：`leib_cons` 的显式形式
      have hR : leib f (fun t => iterDeriv g t) (i :: is) x
          = ∑ σ : Mask is, (iterDeriv f (i :: subIdx is σ) x
              * iterDeriv g (subIdx is (cmask σ)) x
              + iterDeriv f (subIdx is σ) x
                * iterDeriv g (i :: subIdx is (cmask σ)) x) := by
        rw [leib_cons]
      show (fderiv ℝ (iterDeriv (fun x => f x * g x) is) x) (EuclideanSpace.single i 1)
          = leib f (fun t => iterDeriv g t) (i :: is) x
      rw [hL, hR]

/-! ## 2. 复合射流的逐项 `L^p` 估计（乘子截断版） -/

/-- **`leib (compWkpJet g Θ) (D^·χ) α` 的 `L^p` 估计**：`χ ∈ C^∞` 的各阶导数有界
`Mχ`、`Θ` 的 `1..k` 阶导数有界 `M` 时，
`‖D^α(χ·(h∘Θ))‖_{L^p(Θ.source)} ≤ C_α·C^{1/p}·Σ_{|β|≤k}‖g β‖_{L^p(Θ.target)}`
（`g` 是光滑函数的导数族；见 `ext_iterDeriv_mul_comp_eq_leib_compWkpJet`）。

逐项估计直接引用 `S04k` 的 `ext_eLpNorm_compWkpJet_le_ck`
（`proposition:ch05-复合Wkp` 的 Step 3–4）与 `ext_memLp_compWkpJet_ck`。 -/
theorem ext_eLpNorm_leib_compWkpJet_le {k : ℕ}
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hqmp : QuasiMeasurePreserving (⇑Θ) (volume.restrict Θ.source) (volume.restrict Θ.target))
    (hdet : ∀ y ∈ Θ.symm.source, HasFDerivAt (⇑Θ.symm) (fderiv ℝ (⇑Θ.symm) y) y)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Θ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Θ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgLp : ∀ β : MultiIndex n, β.length ≤ k → MemLp (g β) p (volume.restrict Θ.target))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => Θ y l) γ x| ≤ M)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    {Mχ : MultiIndex n → ℝ} (hMχ0 : ∀ γ, 0 ≤ Mχ γ)
    (hMχ : ∀ (γ : MultiIndex n) (x : EuclideanSpace ℝ (Fin n)), |iterDeriv χ γ x| ≤ Mχ γ)
    {α : MultiIndex n} (hα : α.length ≤ k) :
    eLpNorm (fun y => ∑ σ : Mask α, compWkpJet g (⇑Θ) (subIdx α σ) y
        * iterDeriv χ (subIdx α (cmask σ)) y) p
        (volume.restrict Θ.source)
      ≤ ENNReal.ofReal ((∑ σ : Mask α,
            ((CompTermK.iterTerm (subIdx α σ)).length : ℝ) * Mχ (subIdx α (cmask σ)))
          * (∑ j ∈ Finset.range (k + 1), M ^ j))
        * (C ^ (1 / p.toReal)
          * (∑ β ∈ listsUpTo (n := n) k, eLpNorm (g β) p (volume.restrict Θ.target))) := by
  classical
  set S : ℝ≥0∞ := ∑ β ∈ listsUpTo (n := n) k,
    eLpNorm (g β) p (volume.restrict Θ.target) with hSdef
  set Mk : ℝ := ∑ j ∈ Finset.range (k + 1), M ^ j with hMkdef
  -- 逐 `σ` 的估计
  have hterm : ∀ σ : Mask α,
      eLpNorm (fun x => compWkpJet g (⇑Θ) (subIdx α σ) x
          * iterDeriv χ (subIdx α (cmask σ)) x) p (volume.restrict Θ.source)
        ≤ ENNReal.ofReal (((CompTermK.iterTerm (subIdx α σ)).length : ℝ)
            * Mχ (subIdx α (cmask σ)))
          * (ENNReal.ofReal Mk * (C ^ (1 / p.toReal) * S)) := by
    intro σ
    have hσ : (subIdx α σ).length ≤ k := (subIdx_length_le α σ).trans hα
    have hmem : MemLp (compWkpJet g (⇑Θ) (subIdx α σ)) p (volume.restrict Θ.source) :=
      ext_memLp_compWkpJet_ck Θ hΘ hqmp hdet hC hCtop hp0 hp hgLp hM0 hM hσ
    have hmeas : AEStronglyMeasurable
        (fun x => iterDeriv χ (subIdx α (cmask σ)) x) (volume.restrict Θ.source) :=
      ((contDiff_iterDeriv hχ _).continuous.aestronglyMeasurable).restrict
    have hbound : ∀ᵐ x ∂(volume.restrict Θ.source),
        |iterDeriv χ (subIdx α (cmask σ)) x| ≤ Mχ (subIdx α (cmask σ)) :=
      Filter.Eventually.of_forall (hMχ _)
    have hcomm : (fun x => compWkpJet g (⇑Θ) (subIdx α σ) x
          * iterDeriv χ (subIdx α (cmask σ)) x)
        = fun x => iterDeriv χ (subIdx α (cmask σ)) x
          * compWkpJet g (⇑Θ) (subIdx α σ) x := by
      funext x; ring
    have hcomp := ext_eLpNorm_compWkpJet_le_ck Θ hΘ hqmp hdet hC hCtop hp1 hp0 hp
      hgLp hM0 hM hσ
    have hcomp' : eLpNorm (compWkpJet g (⇑Θ) (subIdx α σ)) p (volume.restrict Θ.source)
        ≤ ((CompTermK.iterTerm (subIdx α σ)).length : ℝ≥0∞)
          * (ENNReal.ofReal Mk * (C ^ (1 / p.toReal) * S)) := by
      simpa only [hSdef, hMkdef] using hcomp
    rw [hcomm]
    calc eLpNorm (fun x => iterDeriv χ (subIdx α (cmask σ)) x
            * compWkpJet g (⇑Θ) (subIdx α σ) x) p (volume.restrict Θ.source)
        ≤ ENNReal.ofReal (Mχ (subIdx α (cmask σ)))
            * eLpNorm (compWkpJet g (⇑Θ) (subIdx α σ)) p (volume.restrict Θ.source) :=
          ext_eLpNorm_mul_le_of_bound (hMχ0 _) hmem.aestronglyMeasurable hmeas hbound
      _ ≤ ENNReal.ofReal (Mχ (subIdx α (cmask σ)))
            * (((CompTermK.iterTerm (subIdx α σ)).length : ℝ≥0∞)
              * (ENNReal.ofReal Mk * (C ^ (1 / p.toReal) * S))) :=
          mul_le_mul' le_rfl hcomp'
      _ = ENNReal.ofReal (Mχ (subIdx α (cmask σ))) *
            ((ENNReal.ofReal ((CompTermK.iterTerm (subIdx α σ)).length : ℝ))
              * (ENNReal.ofReal Mk * (C ^ (1 / p.toReal) * S))) := by
          rw [ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (((CompTermK.iterTerm (subIdx α σ)).length : ℝ)
            * Mχ (subIdx α (cmask σ)))
            * (ENNReal.ofReal Mk * (C ^ (1 / p.toReal) * S)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (hMχ0 _)]
          congr 1
          ring
  have hfun : (fun y => ∑ σ : Mask α, compWkpJet g (⇑Θ) (subIdx α σ) y
        * iterDeriv χ (subIdx α (cmask σ)) y)
      = ∑ σ : Mask α, fun y => compWkpJet g (⇑Θ) (subIdx α σ) y
        * iterDeriv χ (subIdx α (cmask σ)) y := by
    funext y
    rw [Finset.sum_apply]
  rw [hfun]
  refine (eLpNorm_sum_le (p := p) (μ := volume.restrict Θ.source)
    (f := fun σ x => compWkpJet g (⇑Θ) (subIdx α σ) x
      * iterDeriv χ (subIdx α (cmask σ)) x) (s := Finset.univ) hp1).trans ?_
  refine (Finset.sum_le_sum (fun σ _ => hterm σ)).trans ?_
  -- 常数打包
  have hnn : ∀ σ : Mask α, (0 : ℝ) ≤ ((CompTermK.iterTerm (subIdx α σ)).length : ℝ)
      * Mχ (subIdx α (cmask σ)) := fun σ =>
    mul_nonneg (Nat.cast_nonneg _) (hMχ0 _)
  have hsum1 : (∑ σ : Mask α,
        ENNReal.ofReal (((CompTermK.iterTerm (subIdx α σ)).length : ℝ)
          * Mχ (subIdx α (cmask σ))))
      = ENNReal.ofReal (∑ σ : Mask α,
          ((CompTermK.iterTerm (subIdx α σ)).length : ℝ) * Mχ (subIdx α (cmask σ))) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun σ _ => hnn σ)]
  refine le_of_eq ?_
  rw [← Finset.sum_mul, hsum1, hSdef, hMkdef]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Finset.sum_nonneg (fun σ _ => hnn σ))]

/-! ## 3. 光滑情形的显式公式 -/

/-- **光滑情形的显式公式**：`h` 在 `Θ.target` 上 `C^∞`、`χ` 整体 `C^∞` 时，
`D^α(χ·(h∘Θ)) = leib (compWkpJet (D^·h) Θ) (D^·χ) α` 于 `Θ.source`。

由 §1 的 `C^k` Leibniz 公式与 S04k 的逐点 Faà di Bruno
（`ext_iterDeriv_comp_eq_sum`）复合而成。 -/
theorem ext_iterDeriv_mul_comp_eq_leib_compWkpJet {k : ℕ}
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiffOn ℝ (↑(⊤ : ℕ∞)) h Θ.target)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    {α : MultiIndex n} (hα : α.length ≤ k) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ Θ.source) :
    iterDeriv (fun y => h (Θ y) * χ y) α y
      = ∑ σ : Mask α, compWkpJet (fun β => iterDeriv h β) (⇑Θ) (subIdx α σ) y
          * iterDeriv χ (subIdx α (cmask σ)) y := by
  classical
  have hcomp : ContDiffOn ℝ (k : ℕ∞) (fun y => h (Θ y)) Θ.source :=
    (hh.of_le (by simp)).comp hΘ (fun x hx => Θ.map_source hx)
  have hexp1 : iterDeriv (fun y => h (Θ y) * χ y) α y
      = ∑ σ : Mask α, iterDeriv (fun y => h (Θ y)) (subIdx α σ) y
          * iterDeriv χ (subIdx α (cmask σ)) y := by
    rw [ext_iterDeriv_mul_eq_leib_of_contDiffOn Θ.open_source hcomp hχ α hα y hy]
    rw [leib_fun_eq]
  rw [hexp1]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have hσ : (subIdx α σ).length ≤ k := (subIdx_length_le α σ).trans hα
  have hF := ext_iterDeriv_comp_eq_sum Θ.open_source Θ.open_target hΘ (hh.of_le (by simp))
    (fun x hx => Θ.map_source hx) (subIdx α σ) hσ y hy
  rw [hF]
  simp only [compWkpJet, CompTermK.eval, weakEval]

/-! ## 4. 取极限的工具：a.e. 相等下的载体搬运 -/

/-- `eLpNorm (f - g) = 0` ⟹ `f =ᵐ g`（`p ≠ 0`）。 -/
theorem ext_ae_eq_of_eLpNorm_sub_eq_zero {p : ℝ≥0∞} (hp0 : p ≠ 0)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : eLpNorm (fun x => f x - g x) p μ = 0) : f =ᵐ[μ] g := by
  have hh : (fun x => f x - g x) =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp0).mp h
  filter_upwards [hh] with x hx
  exact sub_eq_zero.mp hx

/-- **局部载体在 `Ω` 上 a.e. 相等时互相转换**。 -/
theorem extMemWkpOnLoc_congr {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hp : 1 ≤ p)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (huv : u =ᵐ[volume.restrict Ω] v)
    (h : extMemWkpOnLoc p k Ω u) : extMemWkpOnLoc p k Ω v := by
  classical
  have hJ : ExtWkpJet p k Ω u := extWkpJetOf h
  set J' : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun is => if is = [] then v else hJ.jet is with hJ'def
  have hJ'nil : J' [] = v := by
    simp only [hJ'def, if_pos rfl]
  have hJ'cons : ∀ (i : Fin n) (is : MultiIndex n), J' (i :: is) = hJ.jet (i :: is) := by
    intro i is
    simp only [hJ'def, if_neg (List.cons_ne_nil i is)]
  have hJnil : MemLp u p (volume.restrict Ω) := by
    rw [← hJ.nil]
    exact hJ.memLp [] (Nat.zero_le k)
  have hcons : ∀ {is : MultiIndex n}, is ≠ [] → ∃ (i : Fin n) (is' : MultiIndex n), is = i :: is' := by
    intro is h0
    match is with
    | [] => exact absurd rfl h0
    | i :: is' => exact ⟨i, is', rfl⟩
  have hJ' : ExtWkpJet p k Ω v :=
    { jet := J'
      nil := hJ'nil
      memLp := by
        intro is his
        by_cases h0 : is = []
        · rw [h0, hJ'nil]
          exact MemLp.ae_eq huv hJnil
        · obtain ⟨i, is', rfl⟩ := hcons h0
          rw [hJ'cons i is']
          exact hJ.memLp (i :: is') his
      step := by
        intro is i his
        by_cases h0 : is = []
        · subst h0
          rw [hJ'nil, hJ'cons]
          have hstep := hJ.step [] i his
          rw [hJ.nil] at hstep
          exact extHasWeakDerivOn.congr_restrict huv (Filter.EventuallyEq.refl _ _) hstep
        · obtain ⟨j, is', rfl⟩ := hcons h0
          rw [hJ'cons j is', hJ'cons i (j :: is')]
          exact hJ.step (j :: is') i his }
  exact hJ'.extMemWkpOnLoc

/-- **a.e. 相等时局部半范数相同**（局部载体版）。 -/
theorem ext_wkpENormLoc_congr_ae {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hp : 1 ≤ p)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (huv : u =ᵐ[volume.restrict Ω] v)
    (hu : extMemWkpOnLoc p k Ω u) (hv : extMemWkpOnLoc p k Ω v) :
    wkpENormLoc p k Ω v hv = wkpENormLoc p k Ω u hu := by
  classical
  rw [wkpENormLoc, wkpENormLoc, wkpENormLocJet, wkpENormLocJet]
  refine Finset.sum_congr rfl (fun is his => ?_)
  refine eLpNorm_congr_ae ?_
  exact (ExtWkpJet.eq_jet_of_ae_eq hΩ hp hp huv (extWkpJetOf hu) (extWkpJetOf hv) is
    (mem_listsUpTo.mp his)).symm

/-! ## 5. 状态与剩余缺口

### 5.1 已交付

* §1 `ext_iterDeriv_mul_eq_leib_of_contDiffOn`：`C^k` 乘子的 Leibniz 公式。
  这是笔记 `proposition:ch05-复合Wkp` Step 1–2 的逐点公式在「卡只到 `C^k`、
  另一因子 `C^∞`」情形下的形式：`S03d` 的 `ext_iterDeriv_mul_eq_leib` 要求两个
  因子都整体 `C^∞`，而边界片的复合 `h∘Θ` 只到 `C^k`。
* §2 `ext_eLpNorm_leib_compWkpJet_le`：复合射流的逐项 `L^p` 估计（乘子截断版），
  即笔记 Step 3–4 的 `(eq:ch05-复合估计)` 在「卡的目标只是开集 `B`」时的形式；
  逐项估计直接引用 `S04k` 的 `ext_eLpNorm_compWkpJet_le_ck`（换元给出 `C^{1/p}`）。
* §3 `ext_iterDeriv_mul_comp_eq_leib_compWkpJet`：显式公式
  `D^α(χ·(h∘Θ)) = Σ_σ (D^σ(h∘Θ))·(D^{α∖σ}χ)` 于 `Θ.source`，
  由 §1 与 `S04k` 的逐点 Faà di Bruno（`ext_iterDeriv_comp_eq_sum`）复合而成。
* §4 `extMemWkpOnLoc_congr`、`ext_wkpENormLoc_congr_ae`：
  局部载体与局部半范数沿 `Ω` 上的 a.e. 相等搬运。

### 5.2 剩余缺口：密度序列取极限（Step 5–6）

要得到完整定理

    u ∈ W^{k,p}(U)、Θ.target ⊆ U、χ ∈ C_c^∞(Θ.source)
      ⟹ χ·(u∘Θ) ∈ W^{k,p}(Θ.source),  ‖χ·(u∘Θ)‖ ≤ C·C_det^{1/p}·‖u‖

还缺 Step 5–6 的取极限部分：

1. **逼近的射流 Cauchy**：对 `S04q` 的 `ext_exists_density_seq_norm` 给出的
   `v m → u`（`‖D^β v m − D^β u‖_{L^p(U)} < 1/(m+1)`），令 `W m := χ·(v m∘Θ)`；
   由 §3 的显式公式与 §2 的逐项估计，
   `‖D^α W m‖_{L^p(Θ.source)} ≤ C_α·C_det^{1/p}·Σ_{|β|≤k}‖D^β v m‖_{L^p(Θ.target)}`，
   故 `(W m)` 的射流在 `L^p(Θ.source)` 中 Cauchy。
2. **完备性**：由 `WeakDeriv/WkpComplete.lean` 的
   `extMemWkpOnLoc.exists_tendsto_of_cauchy` 得极限 `W∞ ∈ W^{k,p}(Θ.source)`
   与射流 `J`，且各阶 `D^α W m → J α` 于 `L^p(Θ.source)`。
3. **换回 `u`**：`‖W m − χ·(u∘Θ)‖_{L^p(Θ.source)} ≤ C(χ)·C_det^{1/p}·‖v m − u‖_{L^p(Θ.target)} → 0`
   （`Extension.ext_eLpNorm_comp_le`），故 `W∞ = χ·(u∘Θ)` a.e.，
   再用 `extMemWkpOnLoc_congr`、`ext_wkpENormLoc_congr_ae` 搬回。

### 5.3 卡在哪（形式化簿记，不是数学缺口）

* 由第 2 步只有 `D^α W m → J α` 于 `L^p`，故定量界需要
  `‖J α‖ ≤ liminf_m ‖D^α W m‖`（`ℝ≥0∞` 值范数的反向三角不等式），
  再与 `S04q` 的范数跟踪 `‖v m‖ ≤ ‖u‖ + N/(m+1)` 取 `liminf`；
  需处理 `‖u‖ = ⊤` 的退化情形及 `liminf` 与加法、乘常数的交换（库中无现成引理）。
* `extMemWkpOnLoc.exists_tendsto_of_cauchy` 的 Cauchy 条件用 `extWkpJetOf`
  （由 `Classical.choose` 取代表）书写；要把 `W m` 的显式射流 `iterDeriv (W m)`
  搬到该条件上，须逐处经 `ExtWkpJet.eq_jet` 处理（射流分量只 a.e. 相等），
  簿记量估计 250–400 行。

这两点不影响 §1–§3 的结论；完整定理的陈述与路线见 §5.2。
-/

end LeanProject.PDE
