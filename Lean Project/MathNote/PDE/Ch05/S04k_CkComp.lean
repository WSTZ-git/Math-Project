import MathNote.PDE.Ch05.S04j_ExtBnd
import MathNote.PDE.Ch05.S03e_CompWkp
import MathNote.PDE.Ch05.S03d_BoundaryDensity
import MathNote.PDE.Approximation.Approximation
import MathNote.PDE.WeakDeriv.WkpComplete

/-!
# 第 5 章 §4 一般 `k` 的复合估计：卡只要求 `C^k`

对应 LaTeX：`contents/Chapter-05/section-03.tex`，`proposition:ch05-复合Wkp`
（`section-03.tex` 第 1793–2003 行）。

`S04f_ExtGeneralK.lean` 的复合估计 `ext_exists_wkpENormLoc_comp_le_k` 要求拉平卡
`Φ` 在**整个 `ℝⁿ`** 上 `C^∞`；而 `proposition:ch05-复合Wkp` 只假设 `Φ`、`Φ^{-1}`
是 `C^k` 微分同胚，扩张定理的拉平卡（`S04i` 的 `ext_exists_boundaryFlatteningCover_data_k`）
也只到 `C^k`。本文件把卡的光滑性要求降到 `ContDiffOn ℝ k ⇑Φ Φ.source`。

## 证明路线（按笔记 Step 1–7）

* **Step 1–2**：逐点 Faà di Bruno 公式 `(eq:ch05-复合显式)`。`S03e` 已有 `C^∞` 卡版本
  `iterDeriv_comp_eq_sum_iterTerm`；本文件用「`C^k` 函数的迭代导数仍 `C^{k-|γ|}`」
  （`ext_contDiffOn_iterDeriv_fin`）把它降到 `C^k` 卡（`ext_iterDeriv_comp_eq_sum`）。
* **Step 3–4**：逐点估计与逐项 `L^p` 估计（`ext_eLpNorm_weakEval_le_ck`），
  换元公式给出 `C^{1/p}`（`p = ∞` 时为 `1`）。修订后笔记的 Step 4 用命题假设的 `M`
  加 Hadamard 不等式给出 `C_M = (nM²)^{n/2}`；本文件的主定理把该 Jacobi 界作为参数 `C`
  传递，并在 §9 用 `ext_abs_det_fderiv_symm_le_of_coord_bound` 说明它由 `M` 控制
  （Lean 用行列式展开得 `n!·M^n`，与 Hadamard 的 `(nM²)^{n/2}` 同为只依赖 `n,M` 的界；
  Step 4 的换元估计只用「`C` 只依赖 `n,M`」这一点）。
* **Step 5**：`u ∈ W^{k,p}(B)` 用 `exists_contDiffOn_approx_memWkp` 逼近
  （对**任意开集**成立，不需要 `∂B` 为 `C¹`，见 `NOTES_ISSUES.md` 第 17 条）——
  这正是修订后笔记的 `C^∞(B) ∩ W^{k,p}(B)` 稠密性，与笔记现在的 Step 5 一致。
* **Step 6**：沿逼近取极限，用 `extHasWeakDerivOn.of_tendsto_eLpNorm` 把显式公式
  过渡到 `W^{k,p}` 函数（`extHasWeakDerivMultiOn_compWkp_ck`）。
* **Step 7**：`p = ∞` 用 `W^{k,∞} ⊂ W^{k,2}` 过渡。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| `C^k` 函数的迭代导数是 `C^{k-|γ|}` | `ext_contDiffOn_iterDeriv_fin` |
| 迭代导数的逐点可微性 | `ext_differentiableAt_iterDeriv` |
| `Φ`-因子的乘积的 `ContDiffOn` 与方向导数 | `ext_contDiffOn_phiProd`、`ext_fderiv_phiProd_apply` |
| 项的导数（`C^k` 卡） | `ext_fderiv_eval_apply` |
| 逐点 Faà di Bruno（`C^k` 卡） | `ext_iterDeriv_comp_eq_sum` |
| 逐项 `L^p` 估计（`C^k` 卡） | `ext_eLpNorm_weakEval_le_ck` |
| 复合射流的 `L^p` 归属 | `ext_memLp_compWkpJet_ck` |
| `C^k` 函数的经典导数是弱导数 | `ext_hasWeakDerivOn_iterDeriv_of_contDiffOn` |
| 显式公式过渡到 `W^{k,p}` | `extHasWeakDerivMultiOn_compWkp_ck` |
| 复合范数估计（`C^k` 卡） | `extCompJetKck`、`extCompJetKck_le`、`ext_exists_wkpENormLoc_comp_le_kck` |

## 状态

* **已交付**：proposition:ch05-复合Wkp 的 C^k 卡版本（1 ≤ p < ∞），
  即 ext_exists_wkpENormLoc_comp_le_kck；被复合的 u 取全空间载体
  MemWkpOn p k Φ.target u（与 S04f 的原版一致，只放宽了卡的光滑性）。
  逐点 Faà di Bruno（ext_iterDeriv_comp_eq_sum）、逐项 L^p（ext_eLpNorm_weakEval_le_ck）、
  Step 5–6 的稠密性 + 完备性过渡（extHasWeakDerivOn_compWkpJet_step_ck）都在本文件内。
* **未交付**：任务 2–4 见文末 §8（局部载体上的推前/拉回、一般 k 扩张定理的组装与
  p = ∞ 分支、固定有界线性算子层）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. `C^k` 函数的迭代导数 -/

/-- `EuclideanSpace.proj l` 与坐标函数的关系（局部记号）。 -/
theorem ext_phi_component_eq {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (l : Fin n) :
    (fun y => Φ y l) = (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin n) → ℝ) ∘ Φ := by
  funext y
  rfl

/-- **`C^k` 函数的迭代导数仍是 `C^{k-|γ|}`**：若 `f` 在开集 `U` 上 `C^k`、
`|γ| + m ≤ k`，则 `D^γ f` 在 `U` 上 `C^m`。

（`k = ∞` 的版本是 `S03c_GlobalApprox.lean` 的 `ext_contDiffOn_iterDeriv_fin`；
这里的证明按 `γ` 归纳，每一步用 `ContDiffOn.fderiv_of_isOpen`。） -/
theorem ext_contDiffOn_iterDeriv_fin {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ (k : ℕ∞) f U) :
    ∀ (γ : MultiIndex n) (m : ℕ), γ.length + m ≤ k →
      ContDiffOn ℝ (m : ℕ∞) (iterDeriv f γ) U := by
  intro γ
  induction γ with
  | nil =>
      intro m hm
      have hm' : m ≤ k := by simpa using hm
      have hle : ((m : ℕ∞) : WithTop ℕ∞) ≤ ((k : ℕ∞) : WithTop ℕ∞) := by
        exact_mod_cast hm'
      simpa using hf.of_le hle
  | cons i γ ih =>
      intro m hm
      have hm' : γ.length + (m + 1) ≤ k := by
        simp only [List.length_cons] at hm
        omega
      have h1 : ContDiffOn ℝ (((m + 1 : ℕ)) : ℕ∞) (iterDeriv f γ) U := ih (m + 1) hm'
      have h2 : ContDiffOn ℝ (m : ℕ∞) (fderiv ℝ (iterDeriv f γ)) U := by
        refine h1.fderiv_of_isOpen hU ?_
        refine le_of_eq ?_
        push_cast
        ring
      have h3 : ContDiffOn ℝ (m : ℕ∞)
          (fun x => (fderiv ℝ (iterDeriv f γ) x) (EuclideanSpace.single i 1)) U :=
        h2.clm_apply contDiffOn_const
      simpa only [iterDeriv_cons] using h3

/-- **`C^k` 函数在 `|γ| < k` 处的迭代导数逐点可微**。 -/
theorem ext_differentiableAt_iterDeriv {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ (k : ℕ∞) f U)
    {γ : MultiIndex n} (hγ : γ.length + 1 ≤ k) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    DifferentiableAt ℝ (iterDeriv f γ) x := by
  have h1 : ContDiffOn ℝ (((1 : ℕ)) : ℕ∞) (iterDeriv f γ) U :=
    ext_contDiffOn_iterDeriv_fin hU hf γ 1 hγ
  exact (h1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)

/-- **迭代导数的方向导数**：`D_i(D^γ f) = D^{i::γ} f`（按定义）。 -/
theorem ext_fderiv_iterDeriv_apply {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : MultiIndex n}
    {x : EuclideanSpace ℝ (Fin n)} (i : Fin n) :
    (fderiv ℝ (iterDeriv f γ) x) (EuclideanSpace.single i 1) = iterDeriv f (i :: γ) x :=
  rfl

/-- **`Φ` 的迭代分量导数在开集上 `C^{k-|γ|}`**。 -/
theorem ext_contDiffOn_iterDeriv_fin_phi {k : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : IsOpen W) {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ (k : ℕ∞) Φ W) :
    ∀ (l : Fin n) (γ : MultiIndex n) (m : ℕ), γ.length + m ≤ k →
      ContDiffOn ℝ (m : ℕ∞) (fun x => iterDeriv (fun y => Φ y l) γ x) W := by
  intro l γ m hm
  have hcomp : ContDiffOn ℝ (k : ℕ∞) (fun y => Φ y l) W := by
    rw [ext_phi_component_eq l]
    exact (ContinuousLinearMap.contDiff _).comp_contDiffOn hΦ
  exact ext_contDiffOn_iterDeriv_fin hW hcomp γ m hm

/-- **`Φ` 的迭代分量导数在 `|γ| < k` 处逐点可微**。 -/
theorem ext_differentiableAt_iterDeriv_phi {k : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : IsOpen W) {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ (k : ℕ∞) Φ W) {l : Fin n} {γ : MultiIndex n}
    (hγ : γ.length + 1 ≤ k) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ W) :
    DifferentiableAt ℝ (fun y => iterDeriv (fun z => Φ z l) γ y) x := by
  have h1 : ContDiffOn ℝ (((1 : ℕ)) : ℕ∞) (fun y => iterDeriv (fun z => Φ z l) γ y) W :=
    ext_contDiffOn_iterDeriv_fin_phi hW hΦ l γ 1 hγ
  exact (h1.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hx)

/-- **`C^k` 卡在 `W` 上本身逐点可微**（`k ≥ 1`）。 -/
theorem ext_differentiableAt_chart {k : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : IsOpen W) {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ (k : ℕ∞) Φ W) (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ W) : DifferentiableAt ℝ Φ x := by
  have h1 : ContDiffOn ℝ (((1 : ℕ)) : ℕ∞) Φ W := by
    refine hΦ.of_le ?_
    exact_mod_cast hk
  exact (h1.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hx)

/-! ## 2. Φ-因子乘积与项的导数（C^k 卡） -/

/-- **Φ-因子乘积的 ContDiffOn**：每一项 D^{γ}Φ_{l} 有 |γ| + m ≤ k 时，
乘积在 W 上 C^m。 -/
theorem ext_contDiffOn_phiProd {k : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : IsOpen W) {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ (k : ℕ∞) Φ W) :
    ∀ (gs : List (MultiIndex n × Fin n)) (m : ℕ), (∀ p ∈ gs, p.1.length + m ≤ k) →
      ContDiffOn ℝ (m : ℕ∞) (fun x => CompTermK.phiProd Φ gs x) W := by
  intro gs
  induction gs with
  | nil =>
      intro m _
      simpa using contDiffOn_const (c := (1 : ℝ)) (s := W)
  | cons p ps ih =>
      intro m h
      have hp : p.1.length + m ≤ k := h p List.mem_cons_self
      have hps : ∀ q ∈ ps, q.1.length + m ≤ k := fun q hq => h q (List.mem_cons_of_mem _ hq)
      have h1 : ContDiffOn ℝ (m : ℕ∞) (fun x => iterDeriv (fun y => Φ y p.2) p.1 x) W :=
        ext_contDiffOn_iterDeriv_fin_phi hW hΦ p.2 p.1 m hp
      have h2 := h1.mul (ih m hps)
      simpa only [CompTermK.phiProd_cons] using h2

/-- **Φ-因子乘积的逐点可微性**。 -/
theorem ext_differentiableAt_phiProd {k : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : IsOpen W) {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ (k : ℕ∞) Φ W) {gs : List (MultiIndex n × Fin n)}
    (hgs : ∀ p ∈ gs, p.1.length + 1 ≤ k) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ W) :
    DifferentiableAt ℝ (fun x => CompTermK.phiProd Φ gs x) x := by
  have h1 : ContDiffOn ℝ (((1 : ℕ)) : ℕ∞) (fun x => CompTermK.phiProd Φ gs x) W :=
    ext_contDiffOn_phiProd hW hΦ gs 1 hgs
  exact (h1.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hx)

/-- **Φ-因子乘积的方向导数**（S03e 的 deriv_phiProd_apply 的 C^k 卡版本）。 -/
theorem ext_fderiv_phiProd_apply {k : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : IsOpen W) {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ (k : ℕ∞) Φ W) :
    ∀ (gs : List (MultiIndex n × Fin n)), (∀ p ∈ gs, p.1.length + 1 ≤ k) →
      ∀ (i : Fin n) {x : EuclideanSpace ℝ (Fin n)}, x ∈ W →
      (fderiv ℝ (fun x => CompTermK.phiProd Φ gs x) x) (EuclideanSpace.single i 1)
        = ((CompTermK.phiSet i gs).map (fun gs' => CompTermK.phiProd Φ gs' x)).sum := by
  intro gs
  induction gs with
  | nil =>
      intro _ i x _
      simp [CompTermK.phiProd, CompTermK.phiSet]
  | cons p ps ih =>
      intro h i x hx
      have hp : p.1.length + 1 ≤ k := h p List.mem_cons_self
      have hps : ∀ q ∈ ps, q.1.length + 1 ≤ k := fun q hq => h q (List.mem_cons_of_mem _ hq)
      set F : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun y => iterDeriv (fun z => Φ z p.2) p.1 y with hFdef
      set G : EuclideanSpace ℝ (Fin n) → ℝ := fun y => CompTermK.phiProd Φ ps y with hGdef
      have hF : DifferentiableAt ℝ F x := ext_differentiableAt_iterDeriv_phi hW hΦ hp hx
      have hG : DifferentiableAt ℝ G x := ext_differentiableAt_phiProd hW hΦ hps hx
      have hfun : (fun x => CompTermK.phiProd Φ (p :: ps) x) = F * G :=
        funext fun y => CompTermK.phiProd_cons Φ p ps y
      rw [hfun, fderiv_mul hF hG]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have hFd : (fderiv ℝ F x) (EuclideanSpace.single i 1)
          = iterDeriv (fun y => Φ y p.2) (i :: p.1) x := rfl
      rw [hFd, ih hps i hx]
      have hkey : G x * iterDeriv (fun y => Φ y p.2) (i :: p.1) x
          = CompTermK.phiProd Φ ((i :: p.1, p.2) :: ps) x := by
        rw [CompTermK.phiProd_cons]
        ring
      have hkey2 : F x
            * ((CompTermK.phiSet i ps).map (fun gs' => CompTermK.phiProd Φ gs' x)).sum
          = (List.map (fun gs' => CompTermK.phiProd Φ gs' x)
              (List.map (fun gs' => p :: gs') (CompTermK.phiSet i ps))).sum := by
        simp only [hFdef]
        induction (CompTermK.phiSet i ps) with
        | nil => simp
        | cons a as ihs =>
            simp only [List.map_cons, List.sum_cons, CompTermK.phiProd_cons, ihs, mul_add]
      simp only [CompTermK.phiSet, List.map_cons, List.sum_cons]
      rw [hkey, hkey2]
      ring

/-- **分量导数与 DΦ 的衔接**（S03e 的 iterDeriv_phi_single 的逐点可微版本）。 -/
theorem ext_iterDeriv_phi_single {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hΦ : DifferentiableAt ℝ Φ x) (i l : Fin n) :
    iterDeriv (fun y => Φ y l) [i] x
      = ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)).ofLp l := by
  simp only [iterDeriv]
  have h1 : (fun y => Φ y l)
      = (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin n) → ℝ) ∘ Φ := by
    funext y
    rfl
  rw [h1, fderiv_comp_of_differentiableAt _ Φ x
    (ContinuousLinearMap.differentiableAt _) hΦ]
  rw [ContinuousLinearMap.fderiv]
  rfl

/-- **链式法则（迭代导数形式，逐点可微版本）**：
D_i(D^β u ∘ Φ)(x) = Σ_l D^{β+e_l}u(Φx)·∂_iΦ_l(x)。 -/
theorem ext_fderiv_comp_iterDeriv {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {β : MultiIndex n} {i : Fin n} {x : EuclideanSpace ℝ (Fin n)}
    (hu : DifferentiableAt ℝ (iterDeriv u β) (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) :
    (fderiv ℝ (fun y => iterDeriv u β (Φ y)) x) (EuclideanSpace.single i 1)
      = ∑ l, iterDeriv u (l :: β) (Φ x)
          * ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)).ofLp l := by
  show (fderiv ℝ ((iterDeriv u β) ∘ Φ) x) (EuclideanSpace.single i 1) = _
  rw [fderiv_comp_of_differentiableAt (iterDeriv u β) Φ x hu hΦ,
    ContinuousLinearMap.comp_apply]
  rw [fderiv_eq_sum_single (iterDeriv u β) (Φ x)]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_comm]
  simp only [iterDeriv_cons]

/-- **项的逐点可微性**。 -/
theorem ext_differentiableAt_eval {k : ℕ} {W B : Set (EuclideanSpace ℝ (Fin n))}
    (hW : IsOpen W) (hB : IsOpen B) {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ (k : ℕ∞) Φ W) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ (k : ℕ∞) u B) (hmap : Set.MapsTo Φ W B) {t : CompTermK n}
    (ht : t.beta.length + 1 ≤ k ∧ ∀ p ∈ t.gammas, p.1.length + 1 ≤ k)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ W) :
    DifferentiableAt ℝ (fun y => CompTermK.eval t u Φ y) x := by
  have hk1 : 1 ≤ k := by omega
  have h1 : DifferentiableAt ℝ (fun y => iterDeriv u t.beta (Φ y)) x :=
    (ext_differentiableAt_iterDeriv hB hu ht.1 (hmap hx)).comp x
      (ext_differentiableAt_chart hW hΦ hk1 hx)
  have h2 : DifferentiableAt ℝ (fun y => CompTermK.phiProd Φ t.gammas y) x :=
    ext_differentiableAt_phiProd hW hΦ ht.2 hx
  exact h1.mul h2

/-- **项的导数**（S03e 的 deriv_eval_apply 的 C^k 卡版本）：
D_i(eval t) = Σ_{s ∈ deriv t i} eval s。 -/
theorem ext_fderiv_eval_apply {k : ℕ} {W B : Set (EuclideanSpace ℝ (Fin n))}
    (hW : IsOpen W) (hB : IsOpen B) {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ (k : ℕ∞) Φ W) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ (k : ℕ∞) u B) (hmap : Set.MapsTo Φ W B) {t : CompTermK n}
    (ht : t.beta.length + 1 ≤ k ∧ ∀ p ∈ t.gammas, p.1.length + 1 ≤ k)
    (i : Fin n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ W) :
    (fderiv ℝ (fun y => CompTermK.eval t u Φ y) x) (EuclideanSpace.single i 1)
      = ((CompTermK.deriv t i).map (fun s => CompTermK.eval s u Φ x)).sum := by
  have hk1 : 1 ≤ k := by omega
  have hF : DifferentiableAt ℝ (fun y => iterDeriv u t.beta (Φ y)) x :=
    (ext_differentiableAt_iterDeriv hB hu ht.1 (hmap hx)).comp x
      (ext_differentiableAt_chart hW hΦ hk1 hx)
  have hG : DifferentiableAt ℝ (fun y => CompTermK.phiProd Φ t.gammas y) x :=
    ext_differentiableAt_phiProd hW hΦ ht.2 hx
  have hfun : (fun y => CompTermK.eval t u Φ y)
      = (fun y => iterDeriv u t.beta (Φ y))
        * (fun y => CompTermK.phiProd Φ t.gammas y) := rfl
  rw [hfun, fderiv_mul hF hG]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hchain : (fderiv ℝ (fun y => iterDeriv u t.beta (Φ y)) x)
        (EuclideanSpace.single i 1)
      = ∑ l : Fin n, iterDeriv u (l :: t.beta) (Φ x)
          * ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)).ofLp l :=
    ext_fderiv_comp_iterDeriv
      (ext_differentiableAt_iterDeriv hB hu ht.1 (hmap hx))
      (ext_differentiableAt_chart hW hΦ hk1 hx)
  have hprod := ext_fderiv_phiProd_apply hW hΦ t.gammas ht.2 i hx
  have hPhiDiff : DifferentiableAt ℝ Φ x := ext_differentiableAt_chart hW hΦ hk1 hx
  have h1' : CompTermK.phiProd Φ t.gammas x
        * (fderiv ℝ (fun y => iterDeriv u t.beta (Φ y)) x) (EuclideanSpace.single i 1)
      = ((List.ofFn (fun l : Fin n => (⟨l :: t.beta, t.gammas ++ [([i], l)]⟩ :
            CompTermK n))).map (fun s => CompTermK.eval s u Φ x)).sum := by
    rw [mul_comm, hchain, Finset.sum_mul,
      ← List.sum_ofFn (f := fun l : Fin n => iterDeriv u (l :: t.beta) (Φ x)
        * ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)).ofLp l
        * CompTermK.phiProd Φ t.gammas x)]
    have hlist : (List.ofFn (fun l : Fin n => iterDeriv u (l :: t.beta) (Φ x)
          * ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)).ofLp l
          * CompTermK.phiProd Φ t.gammas x))
        = (List.ofFn (fun l : Fin n => (⟨l :: t.beta, t.gammas ++ [([i], l)]⟩ :
              CompTermK n))).map (fun s => CompTermK.eval s u Φ x) := by
      rw [List.map_ofFn]
      congr 1
      funext l
      simp only [Function.comp, CompTermK.eval, CompTermK.phiProd_append,
        CompTermK.phiProd_cons, CompTermK.phiProd_nil, mul_one,
        ext_iterDeriv_phi_single hPhiDiff i l]
      ring
    rw [hlist]
  have h2 : iterDeriv u t.beta (Φ x)
        * (fderiv ℝ (fun y => CompTermK.phiProd Φ t.gammas y) x)
            (EuclideanSpace.single i 1)
      = (((CompTermK.phiSet i t.gammas).map (fun gs' => (⟨t.beta, gs'⟩ : CompTermK n))).map
            (fun s => CompTermK.eval s u Φ x)).sum := by
    rw [hprod]
    have hbase : ∀ (l : List (List (MultiIndex n × Fin n))),
        iterDeriv u t.beta (Φ x)
            * (l.map (fun gs' => CompTermK.phiProd Φ gs' x)).sum
          = ((l.map (fun gs' => (⟨t.beta, gs'⟩ : CompTermK n))).map
              (fun s => CompTermK.eval s u Φ x)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a as ihs =>
          simp only [List.map_cons, List.sum_cons, CompTermK.eval, ihs, mul_add]
    exact hbase (CompTermK.phiSet i t.gammas)
  rw [h2, h1', CompTermK.deriv, List.map_append, List.sum_append]
  rw [add_comm]

/-- **项表上的和逐点可微**。 -/
theorem ext_differentiableAt_list_sum {k : ℕ} {W B : Set (EuclideanSpace ℝ (Fin n))}
    (hW : IsOpen W) (hB : IsOpen B) {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ (k : ℕ∞) Φ W) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ (k : ℕ∞) u B) (hmap : Set.MapsTo Φ W B) :
    ∀ (L : List (CompTermK n)),
      (∀ t ∈ L, t.beta.length + 1 ≤ k ∧ ∀ p ∈ t.gammas, p.1.length + 1 ≤ k) →
      ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ W →
      DifferentiableAt ℝ (fun y => (L.map (fun t => CompTermK.eval t u Φ y)).sum) x := by
  intro L
  induction L with
  | nil =>
      intro _ x _
      simp
  | cons t rest ih =>
      intro hL x hx
      have ht := hL t List.mem_cons_self
      have hrest : ∀ s ∈ rest, s.beta.length + 1 ≤ k ∧ ∀ p ∈ s.gammas, p.1.length + 1 ≤ k :=
        fun s hs => hL s (List.mem_cons_of_mem _ hs)
      have hfun : (fun y => ((t :: rest).map (fun s => CompTermK.eval s u Φ y)).sum)
          = (fun y => CompTermK.eval t u Φ y)
            + fun y => (rest.map (fun s => CompTermK.eval s u Φ y)).sum := by
        funext y
        simp only [List.map_cons, List.sum_cons, Pi.add_apply]
      rw [hfun]
      exact (ext_differentiableAt_eval hW hB hΦ hu hmap ht hx).add (ih hrest hx)

/-- **项表上的和的方向导数**（S03e 的 deriv_list_sum_apply 的 C^k 卡版本）。 -/
theorem ext_fderiv_list_sum_apply {k : ℕ} {W B : Set (EuclideanSpace ℝ (Fin n))}
    (hW : IsOpen W) (hB : IsOpen B) {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ (k : ℕ∞) Φ W) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ (k : ℕ∞) u B) (hmap : Set.MapsTo Φ W B) :
    ∀ (L : List (CompTermK n)),
      (∀ t ∈ L, t.beta.length + 1 ≤ k ∧ ∀ p ∈ t.gammas, p.1.length + 1 ≤ k) →
      ∀ (i : Fin n) {x : EuclideanSpace ℝ (Fin n)}, x ∈ W →
      (fderiv ℝ (fun y => (L.map (fun t => CompTermK.eval t u Φ y)).sum) x)
          (EuclideanSpace.single i 1)
        = ((L.flatMap (fun t => CompTermK.deriv t i)).map
            (fun s => CompTermK.eval s u Φ x)).sum := by
  intro L
  induction L with
  | nil =>
      intro _ i x _
      simp
  | cons t rest ih =>
      intro hL i x hx
      have ht := hL t List.mem_cons_self
      have hrest : ∀ s ∈ rest, s.beta.length + 1 ≤ k ∧ ∀ p ∈ s.gammas, p.1.length + 1 ≤ k :=
        fun s hs => hL s (List.mem_cons_of_mem _ hs)
      have hfun : (fun y => ((t :: rest).map (fun s => CompTermK.eval s u Φ y)).sum)
          = (fun y => CompTermK.eval t u Φ y)
            + fun y => (rest.map (fun s => CompTermK.eval s u Φ y)).sum := by
        funext y
        simp only [List.map_cons, List.sum_cons, Pi.add_apply]
      rw [hfun]
      rw [fderiv_add (ext_differentiableAt_eval hW hB hΦ hu hmap ht hx)
        (ext_differentiableAt_list_sum hW hB hΦ hu hmap rest hrest hx)]
      simp only [add_apply]
      rw [ext_fderiv_eval_apply hW hB hΦ hu hmap ht i hx, ih hrest i hx,
        List.flatMap_cons, List.map_append, List.sum_append]

/-- **逐点 Faà di Bruno 公式（C^k 卡）**：u 在 B 上 C^k、Φ 在 W 上 C^k、
Φ '' W ⊆ B、|α| ≤ k 时
D^α(u∘Φ)(x) = Σ_{t ∈ iterTerm α} eval t u Φ x（x ∈ W）。

（S03e_CompWkp.lean 的 iterDeriv_comp_eq_sum_iterTerm 要求 u、Φ 整体 C^∞；
这里按 α 归纳，每步只用「C^k 的迭代导数是 C^{k-|γ|}」。） -/
theorem ext_iterDeriv_comp_eq_sum {k : ℕ} {W B : Set (EuclideanSpace ℝ (Fin n))}
    (hW : IsOpen W) (hB : IsOpen B) {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ (k : ℕ∞) Φ W) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ (k : ℕ∞) u B) (hmap : Set.MapsTo Φ W B) :
    ∀ (α : MultiIndex n), α.length ≤ k → ∀ x ∈ W,
      iterDeriv (fun y => u (Φ y)) α x
        = ((CompTermK.iterTerm α).map (fun t => CompTermK.eval t u Φ x)).sum := by
  intro α
  induction α with
  | nil =>
      intro _ x _
      simp [CompTermK.iterTerm, CompTermK.eval, CompTermK.phiProd]
  | cons i is ih =>
      intro hk x hx
      have his : is.length ≤ k := by
        simp only [List.length_cons] at hk
        omega
      have his1 : is.length + 1 ≤ k := by
        simp only [List.length_cons] at hk
        omega
      -- 归纳假设：在 x 的邻域内 iterDeriv (u∘Φ) is 等于项表之和
      have hev : iterDeriv (fun y => u (Φ y)) is
          =ᶠ[𝓝 x] fun y => ((CompTermK.iterTerm is).map
            (fun t => CompTermK.eval t u Φ y)).sum := by
        filter_upwards [hW.mem_nhds hx] with y hy
        exact ih his y hy
      rw [iterDeriv_cons]
      beta_reduce
      have hfe : fderiv ℝ (iterDeriv (fun y => u (Φ y)) is) x
          = fderiv ℝ (fun y => ((CompTermK.iterTerm is).map
              (fun t => CompTermK.eval t u Φ y)).sum) x := hev.fderiv_eq
      rw [hfe]
      have hL : ∀ t ∈ CompTermK.iterTerm is,
          t.beta.length + 1 ≤ k ∧ ∀ p ∈ t.gammas, p.1.length + 1 ≤ k := by
        intro t ht
        have hOK := iterTerm_termOK ht
        refine ⟨?_, ?_⟩
        · exact Nat.succ_le_of_lt (lt_of_le_of_lt hOK.1 (Nat.lt_of_succ_le his1))
        · intro p hp
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (hOK.2 p hp).2 (Nat.lt_of_succ_le his1))
      exact ext_fderiv_list_sum_apply hW hB hΦ hu hmap (CompTermK.iterTerm is) hL i hx

/-! ## 3. 逐项 L^p 估计（C^k 卡，笔记 Step 3–4）

p < ∞ 时，每一项 weakEval g Φ t 的 Lᵖ(W) 范数被 M^{|γ|}·C^{1/p}·‖g β‖_{Lᵖ(B)} 控制；
常数 C 是逆映射 Jacobi 行列式的 L^∞ 界。 -/

/-- **单项的 Lᵖ 估计（C^k 卡）**：S04f 的 ext_eLpNorm_weakEval_le 只把
「Φ 整体 C^∞」用于 phiProd 的强可测性；这里改用「C^k 卡上 phiProd 连续」。 -/
theorem ext_eLpNorm_weakEval_le_ck {k : ℕ}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ (k : ℕ∞) (⇑Φ) Φ.source)
    (hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source) (volume.restrict Φ.target))
    (hdet : ∀ y ∈ Φ.symm.source, HasFDerivAt (⇑Φ.symm) (fderiv ℝ (⇑Φ.symm) y) y)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgLp : ∀ β : MultiIndex n, β.length ≤ k → MemLp (g β) p (volume.restrict Φ.target))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    {t : CompTermK n} (ht : TermOK k t) :
    eLpNorm (weakEval g (⇑Φ) t) p (volume.restrict Φ.source)
      ≤ ENNReal.ofReal (M ^ t.gammas.length)
          * (C ^ (1 / p.toReal) * eLpNorm (g t.beta) p (volume.restrict Φ.target)) := by
  classical
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict Φ.source with hμdef
  have hcomp : MemLp (fun x => g t.beta (Φ x)) p μ := by
    refine lt_of_le_of_lt
      (ext_eLpNorm_comp_le Φ hqmp hdet hC hCtop hp0 hp
        (hgLp t.beta ht.1).aestronglyMeasurable) ?_
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCtop)
      (hgLp t.beta ht.1).eLpNorm_lt_top
  have hφcont : ContinuousOn (fun x => CompTermK.phiProd Φ t.gammas x) Φ.source := by
    have h1 : ContDiffOn ℝ (((0 : ℕ)) : ℕ∞)
        (fun x => CompTermK.phiProd Φ t.gammas x) Φ.source :=
      ext_contDiffOn_phiProd Φ.open_source hΦ t.gammas 0
        (fun p hp => by simpa using (ht.2 p hp).2)
    exact h1.continuousOn
  have hbound : ∀ᵐ x ∂μ, |CompTermK.phiProd Φ t.gammas x| ≤ M ^ t.gammas.length := by
    filter_upwards [ae_restrict_mem Φ.open_source.measurableSet] with x hx
    exact abs_phiProd_le hM0 (fun q hq => hM q.1 (ht.2 q hq).1 (ht.2 q hq).2 q.2 x hx)
  have h1 : eLpNorm (weakEval g (⇑Φ) t) p μ
      = eLpNorm (fun x => CompTermK.phiProd Φ t.gammas x * g t.beta (Φ x)) p μ := by
    refine eLpNorm_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simp only [weakEval, mul_comm]
  rw [h1]
  refine (ext_eLpNorm_mul_le_of_bound (pow_nonneg hM0 _) hcomp.aestronglyMeasurable
    (hφcont.aestronglyMeasurable Φ.open_source.measurableSet) hbound).trans ?_
  refine mul_le_mul' le_rfl ?_
  exact ext_eLpNorm_comp_le Φ hqmp hdet hC hCtop hp0 hp
    (hgLp t.beta ht.1).aestronglyMeasurable

/-- **每一项都属于 L^p(W)（C^k 卡）**。 -/
theorem ext_memLp_weakEval_ck {k : ℕ}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ (k : ℕ∞) (⇑Φ) Φ.source)
    (hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source) (volume.restrict Φ.target))
    (hdet : ∀ y ∈ Φ.symm.source, HasFDerivAt (⇑Φ.symm) (fderiv ℝ (⇑Φ.symm) y) y)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgLp : ∀ β : MultiIndex n, β.length ≤ k → MemLp (g β) p (volume.restrict Φ.target))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    {t : CompTermK n} (ht : TermOK k t) :
    MemLp (weakEval g (⇑Φ) t) p (volume.restrict Φ.source) := by
  classical
  have hcomp : MemLp (fun x => g t.beta (Φ x)) p (volume.restrict Φ.source) := by
    refine lt_of_le_of_lt
      (ext_eLpNorm_comp_le Φ hqmp hdet hC hCtop hp0 hp
        (hgLp t.beta ht.1).aestronglyMeasurable) ?_
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCtop)
      (hgLp t.beta ht.1).eLpNorm_lt_top
  have hφcont : ContinuousOn (fun x => CompTermK.phiProd Φ t.gammas x) Φ.source := by
    have h1 : ContDiffOn ℝ (((0 : ℕ)) : ℕ∞)
        (fun x => CompTermK.phiProd Φ t.gammas x) Φ.source :=
      ext_contDiffOn_phiProd Φ.open_source hΦ t.gammas 0
        (fun p hp => by simpa using (ht.2 p hp).2)
    exact h1.continuousOn
  have hbound : ∀ᵐ x ∂(volume.restrict Φ.source),
      |CompTermK.phiProd Φ t.gammas x| ≤ M ^ t.gammas.length := by
    filter_upwards [ae_restrict_mem Φ.open_source.measurableSet] with x hx
    exact abs_phiProd_le hM0 (fun q hq => hM q.1 (ht.2 q hq).1 (ht.2 q hq).2 q.2 x hx)
  have hmain := ext_memLp_mul_of_abs_le (pow_nonneg hM0 _) hcomp
    (hφcont.aestronglyMeasurable Φ.open_source.measurableSet) hbound
  refine MemLp.ae_eq (Filter.Eventually.of_forall (fun x => ?_)) hmain
  simp only [weakEval, mul_comm]

/-- **项表上的和属于 L^p(W)（C^k 卡）**。 -/
theorem ext_memLp_weakEval_sum_ck {k : ℕ}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ (k : ℕ∞) (⇑Φ) Φ.source)
    (hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source) (volume.restrict Φ.target))
    (hdet : ∀ y ∈ Φ.symm.source, HasFDerivAt (⇑Φ.symm) (fderiv ℝ (⇑Φ.symm) y) y)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgLp : ∀ β : MultiIndex n, β.length ≤ k → MemLp (g β) p (volume.restrict Φ.target))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    (L : List (CompTermK n)) (hL : ∀ t ∈ L, TermOK k t) :
    MemLp (fun x => (L.map (fun t => weakEval g (⇑Φ) t x)).sum) p
      (volume.restrict Φ.source) := by
  induction L with
  | nil =>
      exact (MemLp.zero : MemLp (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) p
        (volume.restrict Φ.source))
  | cons t L ih =>
      have h1 := ext_memLp_weakEval_ck Φ hΦ hqmp hdet hC hCtop hp0 hp hgLp hM0 hM
        (hL t List.mem_cons_self)
      have h2 := ih (fun s hs => hL s (List.mem_cons_of_mem _ hs))
      have h := h1.add h2
      refine MemLp.ae_eq (Filter.Eventually.of_forall (fun x => ?_)) h
      simp only [List.map_cons, List.sum_cons, Pi.add_apply]

/-- **候选弱导数属于 L^p(W)（C^k 卡）**。 -/
theorem ext_memLp_compWkpJet_ck {k : ℕ}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ (k : ℕ∞) (⇑Φ) Φ.source)
    (hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source) (volume.restrict Φ.target))
    (hdet : ∀ y ∈ Φ.symm.source, HasFDerivAt (⇑Φ.symm) (fderiv ℝ (⇑Φ.symm) y) y)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgLp : ∀ β : MultiIndex n, β.length ≤ k → MemLp (g β) p (volume.restrict Φ.target))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    {α : MultiIndex n} (hα : α.length ≤ k) :
    MemLp (compWkpJet g (⇑Φ) α) p (volume.restrict Φ.source) := by
  have hL : ∀ t ∈ CompTermK.iterTerm α, TermOK k t := fun t ht =>
    (iterTerm_termOK ht).mono hα
  exact ext_memLp_weakEval_sum_ck Φ hΦ hqmp hdet hC hCtop hp0 hp hgLp hM0 hM
    (CompTermK.iterTerm α) hL

/-! ## 4. C^k 函数的经典导数是弱导数（笔记 Step 6 的前置）

proposition:ch05-复合Wkp 的 Step 6 要把光滑情形的显式公式取极限过渡到 W^{k,p} 函数；
取极限的比较对象是「光滑函数的经典导数」这一弱导数。本节给出这一步：
 在开集 U 上 C^k、|γ| + 1 ≤ k 时，D^γ f 沿方向 e_i 的经典导数
D^{i::γ} f 是它的局部弱导数。 -/

/-- **D^γ f 乘光滑截断仍 C¹**： ∈ C^k(U)、|γ| + 1 ≤ k、θ ∈ C_c^∞、
	support θ ⊆ U 时 θ · D^γ f 整体 C¹。 -/
theorem ext_contDiff_mul_iterDeriv {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ (k : ℕ∞) f U) {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ) {γ : MultiIndex n} (hγ : γ.length + 1 ≤ k)
    (hθs : tsupport θ ⊆ U) :
    ContDiff ℝ (((1 : ℕ)) : ℕ∞) (fun x => θ x * iterDeriv f γ x) := by
  have hd : ContDiffOn ℝ (((1 : ℕ)) : ℕ∞) (iterDeriv f γ) U :=
    ext_contDiffOn_iterDeriv_fin hU hf γ 1 hγ
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport θ
  · have hxU : x ∈ U := hθs hx
    exact (hθ.contDiffAt (x := x)).of_le (by simp) |>.mul (hd.contDiffAt (hU.mem_nhds hxU))
  · have hzero : (fun y => θ y * iterDeriv f γ y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hx] with y hy
      have hy0 : θ y = 0 := by
        by_contra h
        exact hy (subset_closure (Function.mem_support.mpr h))
      simp [hy0]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

/-- **C^k 函数的经典导数是局部弱导数**： ∈ C^k(U)（U 开）、|γ| + 1 ≤ k 时
D^{i::γ} f 是 D^γ f 沿 e_i 的局部弱导数。 -/
theorem ext_hasWeakDerivOn_iterDeriv_of_contDiffOn {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ (k : ℕ∞) f U)
    {γ : MultiIndex n} (hγ : γ.length + 1 ≤ k) (i : Fin n) :
    extHasWeakDerivOn (iterDeriv f γ) (iterDeriv f (i :: γ)) U i := by
  intro φ hφ hc hsub
  classical
  -- ═══ 1. 光滑截断 θ（θ = 1 于 	support φ、	support θ ⊆ U）═══
  obtain ⟨θ, hθcd, hθc, hθs, hθone⟩ :=
    ext_exists_contDiff_tsupport_subset_compact hc.isCompact hU hsub
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun x => θ x * iterDeriv f γ x with hgdef
  -- ═══ 2. g 是 C¹ 且紧支撑 ═══
  have hg1 : ContDiff ℝ (((1 : ℕ)) : ℕ∞) g :=
    ext_contDiff_mul_iterDeriv hU hf hθcd hγ hθs
  have hgts : tsupport g ⊆ tsupport θ :=
    ext_tsupport_mul_subset_left (A := iterDeriv f γ) (ψ := θ)
  have hgc : HasCompactSupport g :=
    hθc.isCompact.of_isClosed_subset (isClosed_tsupport g) hgts
  -- ═══ 3. 分部积分的可积性 ═══
  have hcont_g : Continuous g := hg1.continuous
  have hcont_dg : Continuous (fun x => fderiv ℝ g x (EuclideanSpace.single i 1)) :=
    (hg1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcont_dφ : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hI1 : Integrable (fun x => fderiv ℝ g x (EuclideanSpace.single i 1) * φ x) :=
    (hcont_dg.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hI2 : Integrable (fun x => g x * fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
    (hcont_g.mul hcont_dφ).integrable_of_hasCompactSupport hgc.mul_right
  have hI3 : Integrable (fun x => g x * φ x) :=
    (hcont_g.mul hφ.continuous).integrable_of_hasCompactSupport hgc.mul_right
  -- ═══ 4. 分部积分 ═══
  have hIBP : ∫ x, g x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = - ∫ x, (fderiv ℝ g x) (EuclideanSpace.single i 1) * φ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hI1 hI2 hI3
      (fun x _ => hg1.differentiable (by simp) |>.differentiableAt)
      (fun x _ => hφ.differentiable (by simp) |>.differentiableAt)
  -- ═══ 5. 两处逐点恒等式 ═══
  -- (A) 	support φ 上 θ = 1
  have hptA : ∀ x : EuclideanSpace ℝ (Fin n),
      iterDeriv f γ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
        = g x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    intro x
    by_cases hx : (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0
    · rw [hx, mul_zero, mul_zero]
    · have hxsupp : x ∈ tsupport (fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) :=
        subset_tsupport _ (by simpa [Function.mem_support] using hx)
      have hx' : x ∈ tsupport φ :=
        (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)) hxsupp
      have hxU : x ∈ U := hsub hx'
      show iterDeriv f γ x * _ = (θ x * iterDeriv f γ x) * _
      rw [hθone x hx']
      ring
  -- (B) φ ≠ 0 处 θ ≡ 1，故 deriv θ = 0
  have hptB : ∀ x : EuclideanSpace ℝ (Fin n),
      (fderiv ℝ g x) (EuclideanSpace.single i 1) * φ x
        = iterDeriv f (i :: γ) x * φ x := by
    intro x
    by_cases hx : φ x = 0
    · rw [hx, mul_zero, mul_zero]
    · have hxsupp : x ∈ Function.support φ := by simpa [Function.mem_support] using hx
      have hxint : x ∈ interior (tsupport φ) :=
        interior_maximal (subset_tsupport φ) hφ.continuous.isOpen_support hxsupp
      have hxU : x ∈ U := hsub (interior_subset hxint)
      have hθ1 : θ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_interior.mem_nhds hxint] with y hy
        exact hθone y (interior_subset hy)
      have hdθ : fderiv ℝ θ x = 0 := ext_fderiv_eq_zero_of_eventuallyEq_const hθ1
      have hditer : DifferentiableAt ℝ (iterDeriv f γ) x :=
        (ext_differentiableAt_iterDeriv hU hf hγ hxU)
      have hgd : fderiv ℝ g x = fderiv ℝ (iterDeriv f γ) x := by
        have hfun : g = (fun y => θ y * iterDeriv f γ y) := rfl
        rw [hfun]
        rw [show (fun y => θ y * iterDeriv f γ y)
            = ((θ : EuclideanSpace ℝ (Fin n) → ℝ) * (iterDeriv f γ)) from rfl]
        rw [fderiv_mul (hθcd.differentiable (by simp)).differentiableAt hditer]
        rw [hdθ]
        simp only [smul_zero, add_zero]
        rw [show θ x = 1 from hθone x (interior_subset hxint), one_smul]
      rw [hgd]
      rfl
  -- ═══ 6. 组装 ═══
  rw [show (∫ x, iterDeriv f γ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      = ∫ x, g x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) from
    integral_congr_ae (Filter.Eventually.of_forall hptA)]
  rw [hIBP]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall hptB)

/-! ## 5. 复合射流对 g 的线性性与 Lᵖ 估计 -/

/-- 项的差是差的项。 -/
theorem ext_weakEval_sub (g₁ g₂ : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t : CompTermK n)
    (x : EuclideanSpace ℝ (Fin n)) :
    weakEval g₁ Φ t x - weakEval g₂ Φ t x
      = weakEval (fun β y => g₁ β y - g₂ β y) Φ t x := by
  simp only [weakEval]
  ring

/-- 列表和的差。 -/
theorem ext_list_sum_sub {ι : Type*} (L : List ι) (a b : ι → ℝ) :
    (L.map a).sum - (L.map b).sum = (L.map (fun i => a i - b i)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h : a x + (List.map a xs).sum - (b x + (List.map b xs).sum)
          = (a x - b x) + ((List.map a xs).sum - (List.map b xs).sum) := by ring
      rw [h, ih]

/-- **复合射流对 g 线性**：compWkpJet g₁ - compWkpJet g₂ = compWkpJet (g₁ - g₂)。 -/
theorem ext_compWkpJet_sub (g₁ g₂ : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : MultiIndex n) :
    (fun x => compWkpJet g₁ Φ α x - compWkpJet g₂ Φ α x)
      = compWkpJet (fun β y => g₁ β y - g₂ β y) Φ α := by
  funext x
  simp only [compWkpJet]
  rw [ext_list_sum_sub]
  congr 1
  apply List.map_congr_left
  intro t _
  exact ext_weakEval_sub g₁ g₂ Φ t x

/-- 列表和的 Lᵖ 估计（按长度乘统一界）。 -/
theorem ext_eLpNorm_list_sum_le {ι : Type*} {p : ℝ≥0∞}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hp1 : 1 ≤ p)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} :
    ∀ {L : List ι} {B : ℝ≥0∞}, (∀ t ∈ L, eLpNorm (f t) p μ ≤ B) →
      eLpNorm (fun x => (L.map (fun t => f t x)).sum) p μ ≤ (L.length : ℝ≥0∞) * B := by
  intro L
  induction L with
  | nil =>
      intro B _
      simp
  | cons t ts ih =>
      intro B h
      have h1 : ∀ s ∈ ts, eLpNorm (f s) p μ ≤ B := fun s hs => h s (List.mem_cons_of_mem _ hs)
      have hfun : (fun x => ((t :: ts).map (fun t => f t x)).sum)
          = (f t + fun x => (ts.map (fun t => f t x)).sum) := by
        funext x
        simp only [List.map_cons, List.sum_cons, Pi.add_apply]
      rw [hfun]
      calc eLpNorm (f t + fun x => (ts.map (fun t => f t x)).sum) p μ
          ≤ eLpNorm (f t) p μ + eLpNorm (fun x => (ts.map (fun t => f t x)).sum) p μ :=
            eLpNorm_add_le hp1
        _ ≤ B + (ts.length : ℝ≥0∞) * B := add_le_add (h t List.mem_cons_self) (ih h1)
        _ = ((t :: ts).length : ℝ≥0∞) * B := by
            rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            exact add_comm _ _

/-- **复合射流的 Lᵖ 估计（C^k 卡）**：常数只依赖 
, k, M, C（与 g 无关）。 -/
theorem ext_eLpNorm_compWkpJet_le_ck {k : ℕ}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ (k : ℕ∞) (⇑Φ) Φ.source)
    (hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source) (volume.restrict Φ.target))
    (hdet : ∀ y ∈ Φ.symm.source, HasFDerivAt (⇑Φ.symm) (fderiv ℝ (⇑Φ.symm) y) y)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgLp : ∀ β : MultiIndex n, β.length ≤ k → MemLp (g β) p (volume.restrict Φ.target))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    {α : MultiIndex n} (hα : α.length ≤ k) :
    eLpNorm (compWkpJet g (⇑Φ) α) p (volume.restrict Φ.source)
      ≤ ((CompTermK.iterTerm α).length : ℝ≥0∞)
          * (ENNReal.ofReal (∑ j ∈ Finset.range (k + 1), M ^ j)
              * (C ^ (1 / p.toReal)
                * (∑ β ∈ listsUpTo (n := n) k,
                    eLpNorm (g β) p (volume.restrict Φ.target)))) := by
  classical
  set S : ℝ≥0∞ := ∑ β ∈ listsUpTo (n := n) k,
    eLpNorm (g β) p (volume.restrict Φ.target) with hSdef
  set Mk : ℝ := ∑ j ∈ Finset.range (k + 1), M ^ j with hMkdef
  have hMkle : ∀ j : ℕ, j ≤ k → M ^ j ≤ Mk := by
    intro j hj
    exact Finset.single_le_sum (f := fun i => M ^ i) (fun i _ => pow_nonneg hM0 i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hSle : ∀ β : MultiIndex n, β.length ≤ k →
      eLpNorm (g β) p (volume.restrict Φ.target) ≤ S := by
    intro β hβ
    exact Finset.single_le_sum
      (f := fun l => eLpNorm (g l) p (volume.restrict Φ.target))
      (fun l _ => bot_le) (mem_listsUpTo.mpr hβ)
  have hterm : ∀ t ∈ CompTermK.iterTerm α,
      eLpNorm (weakEval g (⇑Φ) t) p (volume.restrict Φ.source)
        ≤ ENNReal.ofReal Mk * (C ^ (1 / p.toReal) * S) := by
    intro t ht
    have hOK : TermOK k t := (iterTerm_termOK ht).mono hα
    have hlen : t.gammas.length ≤ k := by
      rw [CompTermK.iterTerm_gammas_length ht]
      exact hOK.1
    refine (ext_eLpNorm_weakEval_le_ck Φ hΦ hqmp hdet hC hCtop hp0 hp hgLp hM0 hM
      hOK).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hMkle _ hlen)) ?_
    exact mul_le_mul' le_rfl (hSle _ hOK.1)
  have hsum := ext_eLpNorm_list_sum_le (μ := volume.restrict Φ.source) hp1
    (f := fun t => weakEval g (⇑Φ) t) (L := CompTermK.iterTerm α) hterm
  exact hsum

/-- **C^k 函数的多指标弱导数**： ∈ C^k(U)（U 开）、|γ| ≤ k 时
D^γ f 是  的局部弱导数。 -/
theorem ext_hasWeakDerivMultiOn_iterDeriv_of_contDiffOn {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ (k : ℕ∞) f U) :
    ∀ (γ : MultiIndex n), γ.length ≤ k → extHasWeakDerivMultiOn f γ (iterDeriv f γ) U := by
  intro γ
  induction γ with
  | nil =>
      intro _
      rfl
  | cons i is ih =>
      intro h
      have his : is.length ≤ k := by
        simp only [List.length_cons] at h
        omega
      have his1 : is.length + 1 ≤ k := by
        simp only [List.length_cons] at h
        omega
      exact ⟨iterDeriv f is, ih his,
        ext_hasWeakDerivOn_iterDeriv_of_contDiffOn hU hf his1 i⟩

/-- 有限和的 Tendsto（𝓝 0）。 -/
theorem ext_tendsto_finset_sum {ι : Type*} (s : Finset ι) {a : ι → ℕ → ℝ≥0∞}
    (h : ∀ i ∈ s, Tendsto (a i) atTop (𝓝 0)) :
    Tendsto (fun m => ∑ i ∈ s, a i m) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      have h1 : Tendsto (a x) atTop (𝓝 0) := h x (Finset.mem_insert_self x s)
      have h2 : Tendsto (fun m => ∑ i ∈ s, a i m) atTop (𝓝 0) :=
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      simpa only [Finset.sum_insert hx, zero_add] using h1.add h2

set_option maxHeartbeats 4000000 in
/-- **笔记 Step 5–6：显式公式过渡到 W^{k,p} 函数**。

设 Φ : W → B 是 C^k 卡（W = Φ.source、B = Φ.target）、Φ^{-1} 为 C¹、
1 ≤ p < ∞、u ∈ W^{k,p}(B)。则对每个 |α| ≤ k，
D^α(u∘Φ) 是弱导数，且等于显式公式的右端 compWkpJet (wkpRep hu) Φ α。

证明按笔记：Step 5 用 exists_contDiffOn_approx_memWkp 取 uₘ ∈ C^∞(B)，
Step 6 先对光滑 uₘ 用逐点公式 ext_iterDeriv_comp_eq_sum + 经典导数是弱导数
（ext_hasWeakDerivOn_iterDeriv_of_contDiffOn），再用 extHasWeakDerivOn.of_tendsto_eLpNorm
沿 uₘ → u 取极限。取极限所需的 Lᵖ 收敛由 §5 的射流估计给出。 -/
theorem extHasWeakDerivOn_compWkpJet_step_ck {k : ℕ} (_hk : 1 ≤ k)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ (k : ℕ∞) (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (_hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Φ.target u)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    {is : MultiIndex n} (his1 : is.length + 1 ≤ k) (i : Fin n) :
    extHasWeakDerivOn (compWkpJet (wkpRep hu) (⇑Φ) is)
      (compWkpJet (wkpRep hu) (⇑Φ) (i :: is)) Φ.source i := by
  classical
  have his : is.length ≤ k := by omega
  have hα : (i :: is).length ≤ k := by
    simp only [List.length_cons]
    omega
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  have hdet := ext_hasFDerivAt_symm_of_contDiffOn Φ hΦsymm
  have hqmp := ext_quasiMeasurePreserving_chart Φ hdet
  -- ═══ Step 5：C^∞(B) 逼近 ═══
  obtain ⟨uₘ, huₘcd, huₘlp, huₘconv⟩ :=
    exists_contDiffOn_approx_memWkp (p := p) hp1 hp Φ.open_target hu
  -- ═══ 逐阶 Lᵖ 收敛 ═══
  have hconv : ∀ (β : MultiIndex n), β.length ≤ k →
      Tendsto (fun m => eLpNorm (fun x => iterDeriv (uₘ m) β x - wkpRep hu β x) p
        (volume.restrict Φ.target)) atTop (𝓝 0) := by
    intro β hβ
    obtain ⟨g', hg', hgt⟩ := huₘconv β hβ
    have hae : g' =ᵐ[volume] wkpRep hu β :=
      HasWeakDerivMulti.ae_eq hg' (wkpRep_spec hu hβ).1
    have hae' : g' =ᵐ[volume.restrict Φ.target] wkpRep hu β := ae_restrict_of_ae hae
    refine hgt.congr' (Eventually.of_forall (fun m => ?_))
    refine eLpNorm_congr_ae ?_
    exact (EventuallyEq.rfl : (fun x => iterDeriv (uₘ m) β x) =ᵐ[
      volume.restrict Φ.target] (fun x => iterDeriv (uₘ m) β x)).sub hae'
  set Sseq : ℕ → ℝ≥0∞ := fun m => ∑ β ∈ listsUpTo (n := n) k,
    eLpNorm (fun x => iterDeriv (uₘ m) β x - wkpRep hu β x) p
      (volume.restrict Φ.target) with hSseqdef
  have hSseq : Tendsto Sseq atTop (𝓝 0) := by
    have h := ext_tendsto_finset_sum (s := listsUpTo (n := n) k)
      (a := fun β m => eLpNorm (fun x => iterDeriv (uₘ m) β x - wkpRep hu β x) p
        (volume.restrict Φ.target))
      (fun β hβ => hconv β (mem_listsUpTo.mp hβ))
    simpa [hSseqdef] using h
  -- ═══ 光滑情形的一步链式法则（每个 m）═══
  have hstepm : ∀ m, extHasWeakDerivOn
      (compWkpJet (fun β => iterDeriv (uₘ m) β) (⇑Φ) is)
      (compWkpJet (fun β => iterDeriv (uₘ m) β) (⇑Φ) (i :: is)) Φ.source i := by
    intro m
    have humk : ContDiffOn ℝ (k : ℕ∞) (uₘ m) Φ.target := (huₘcd m).of_le (by simp)
    have hcompk : ContDiffOn ℝ (k : ℕ∞) (fun y => uₘ m (Φ y)) Φ.source :=
      humk.comp hΦ (fun x hx => Φ.map_source hx)
    have hstep : extHasWeakDerivOn (iterDeriv (fun y => uₘ m (Φ y)) is)
        (iterDeriv (fun y => uₘ m (Φ y)) (i :: is)) Φ.source i :=
      ext_hasWeakDerivOn_iterDeriv_of_contDiffOn Φ.open_source hcompk his1 i
    have hae1 : iterDeriv (fun y => uₘ m (Φ y)) is
        =ᵐ[volume.restrict Φ.source]
          compWkpJet (fun β => iterDeriv (uₘ m) β) (⇑Φ) is := by
      filter_upwards [ae_restrict_mem Φ.open_source.measurableSet] with x hx
      exact ext_iterDeriv_comp_eq_sum Φ.open_source Φ.open_target hΦ humk
        (fun y hy => Φ.map_source hy) is his x hx
    have hae2 : iterDeriv (fun y => uₘ m (Φ y)) (i :: is)
        =ᵐ[volume.restrict Φ.source]
          compWkpJet (fun β => iterDeriv (uₘ m) β) (⇑Φ) (i :: is) := by
      filter_upwards [ae_restrict_mem Φ.open_source.measurableSet] with x hx
      exact ext_iterDeriv_comp_eq_sum Φ.open_source Φ.open_target hΦ humk
        (fun y hy => Φ.map_source hy) (i :: is) hα x hx
    exact extHasWeakDerivOn.congrOn Φ.open_source hae1 hae2 hstep
  -- ═══ MemLp 与 Lᵖ 收敛 ═══
  have hgm : ∀ (m : ℕ) (β : MultiIndex n), β.length ≤ k →
      MemLp (fun x => iterDeriv (uₘ m) β x) p (volume.restrict Φ.target) :=
    fun m β hβ => huₘlp m β hβ
  have hfmLp : ∀ m, MemLp (compWkpJet (fun β => iterDeriv (uₘ m) β) (⇑Φ) is) p
      (volume.restrict Φ.source) := fun m =>
    ext_memLp_compWkpJet_ck Φ hΦ hqmp hdet hC hCtop hp0 hp (hgm m) hM0 hM his
  have hgmLp : ∀ m, MemLp (compWkpJet (fun β => iterDeriv (uₘ m) β) (⇑Φ) (i :: is)) p
      (volume.restrict Φ.source) := fun m =>
    ext_memLp_compWkpJet_ck Φ hΦ hqmp hdet hC hCtop hp0 hp (hgm m) hM0 hM hα
  have hFLp : MemLp (compWkpJet (wkpRep hu) (⇑Φ) is) p (volume.restrict Φ.source) :=
    ext_memLp_compWkpJet_ck Φ hΦ hqmp hdet hC hCtop hp0 hp
      (fun β hβ => (wkpRep_spec hu hβ).2) hM0 hM his
  have hGLp : MemLp (compWkpJet (wkpRep hu) (⇑Φ) (i :: is)) p
      (volume.restrict Φ.source) :=
    ext_memLp_compWkpJet_ck Φ hΦ hqmp hdet hC hCtop hp0 hp
      (fun β hβ => (wkpRep_spec hu hβ).2) hM0 hM hα
  have hconvJet : ∀ (α' : MultiIndex n), α'.length ≤ k →
      Tendsto (fun m => eLpNorm
        (fun x => compWkpJet (fun β => iterDeriv (uₘ m) β) (⇑Φ) α' x
          - compWkpJet (wkpRep hu) (⇑Φ) α' x) p (volume.restrict Φ.source))
        atTop (𝓝 0) := by
    intro α' hα'
    set Mk : ℝ := ∑ j ∈ Finset.range (k + 1), M ^ j with hMkdef
    have hMk0 : 0 ≤ Mk := Finset.sum_nonneg (fun j _ => pow_nonneg hM0 j)
    set Kc : ℝ≥0∞ := ((CompTermK.iterTerm α').length : ℝ≥0∞)
      * (ENNReal.ofReal Mk * C ^ (1 / p.toReal)) with hKcdef
    have hCpow : C ^ (1 / p.toReal) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCtop).ne
    have hKctop : Kc ≠ ⊤ := by
      rw [hKcdef]
      exact ENNReal.mul_ne_top (by simp)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCpow)
    have hbound : ∀ m, eLpNorm
        (fun x => compWkpJet (fun β => iterDeriv (uₘ m) β) (⇑Φ) α' x
          - compWkpJet (wkpRep hu) (⇑Φ) α' x) p (volume.restrict Φ.source)
        ≤ ((CompTermK.iterTerm α').length : ℝ≥0∞)
          * (ENNReal.ofReal (∑ j ∈ Finset.range (k + 1), M ^ j)
            * (C ^ (1 / p.toReal) * Sseq m)) := by
      intro m
      rw [ext_compWkpJet_sub]
      exact ext_eLpNorm_compWkpJet_le_ck Φ hΦ hqmp hdet hC hCtop hp1 hp0 hp
        (g := fun β y => iterDeriv (uₘ m) β y - wkpRep hu β y)
        (fun β hβ => (huₘlp m β hβ).sub (wkpRep_spec hu hβ).2) hM0 hM hα'
    have hlim : Tendsto (fun m => ((CompTermK.iterTerm α').length : ℝ≥0∞)
          * (ENNReal.ofReal Mk * (C ^ (1 / p.toReal) * Sseq m))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m => C ^ (1 / p.toReal) * Sseq m) atTop (𝓝 0) :=
        ext_tendsto_const_mul_zero hCpow hSseq
      have h2 : Tendsto (fun m => ENNReal.ofReal Mk * (C ^ (1 / p.toReal) * Sseq m))
          atTop (𝓝 0) :=
        ext_tendsto_const_mul_zero ENNReal.ofReal_ne_top h1
      exact ext_tendsto_const_mul_zero (by simp) h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun m => bot_le) hbound
  -- ═══ Step 6：取极限 ═══
  exact extHasWeakDerivOn.of_tendsto_eLpNorm hp1 hstepm hfmLp hgmLp hFLp hGLp
    (hconvJet is his) (hconvJet (i :: is) hα)

set_option maxHeartbeats 2000000 in
/-- **笔记 Step 5–6 的多指标形式**：对每个 |α| ≤ k，D^α(u∘Φ) 的弱导数是显式公式。 -/
theorem extHasWeakDerivMultiOn_compWkp_ck {k : ℕ} (hk : 1 ≤ k)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ (k : ℕ∞) (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Φ.target u)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M) :
    ∀ α : MultiIndex n, α.length ≤ k →
      extHasWeakDerivMultiOn (fun x => u (Φ x)) α
        (compWkpJet (wkpRep hu) (⇑Φ) α) Φ.source := by
  intro α
  induction α with
  | nil =>
      intro _
      funext x
      have hnil : wkpRep hu ([] : MultiIndex n) = u :=
        (wkpRep_spec hu (l := []) (by simp)).1
      simp [compWkpJet, CompTermK.iterTerm, weakEval, hnil]
  | cons i is ih =>
      intro hα
      have his : is.length ≤ k := by
        simp only [List.length_cons] at hα
        omega
      have his1 : is.length + 1 ≤ k := by
        simp only [List.length_cons] at hα
        omega
      exact ⟨compWkpJet (wkpRep hu) (⇑Φ) is, ih his,
        extHasWeakDerivOn_compWkpJet_step_ck hk Φ hΦ hΦsymm hC hCtop hfinT hp1 hp hu hM0 hM
          his1 i⟩

/-! ## 7. 一般 k 的复合估计：C^k 卡（proposition:ch05-复合Wkp） -/

/-- **C^k 卡上的复合射流**：α 阶取显式公式右端 compWkpJet (wkpRep hu) Φ α。 -/
noncomputable def extCompJetKck {k : ℕ} (hk : 1 ≤ k)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ (k : ℕ∞) (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Φ.target u)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M) :
    ExtWkpJet p k Φ.source (fun x => u (Φ x)) where
  jet α := compWkpJet (wkpRep hu) (⇑Φ) α
  nil := by
    funext x
    have hnil : wkpRep hu ([] : MultiIndex n) = u :=
      (wkpRep_spec hu (l := []) (by simp)).1
    simp [compWkpJet, CompTermK.iterTerm, weakEval, hnil]
  memLp α hα := by
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
    have hdet := ext_hasFDerivAt_symm_of_contDiffOn Φ hΦsymm
    have hqmp := ext_quasiMeasurePreserving_chart Φ hdet
    exact ext_memLp_compWkpJet_ck Φ hΦ hqmp hdet hC hCtop hp0 hp
      (fun β hβ => (wkpRep_spec hu hβ).2) hM0 hM hα
  step is i his :=
    extHasWeakDerivOn_compWkpJet_step_ck hk Φ hΦ hΦsymm hC hCtop hfinT hp1 hp hu hM0 hM his i

set_option maxHeartbeats 2000000 in
/-- **C^k 卡上的复合范数估计**（eq:ch05-复合估计 的 k 阶形式）：
‖u∘Φ‖_{W^{k,p}(W)} ≤ (#项数)·(1+M+⋯+M^k)·C^{1/p}·‖u‖_{W^{k,p}(B)}，
常数只依赖 
, k, p, M, C（与 u 无关）。 -/
theorem extCompJetKck_le {k : ℕ} (hk : 1 ≤ k)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ (k : ℕ∞) (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Φ.target u)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M) :
    wkpENormLocJet p k Φ.source
        (extCompJetKck hk Φ hΦ hΦsymm hC hCtop hfinT hp1 hp hu hM0 hM)
      ≤ ENNReal.ofReal (extCompConstK n k M)
          * (C ^ (1 / p.toReal) * wkpENorm p k Φ.target u hu) := by
  classical
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  have hdet := ext_hasFDerivAt_symm_of_contDiffOn Φ hΦsymm
  have hqmp := ext_quasiMeasurePreserving_chart Φ hdet
  set S : ℝ≥0∞ := ∑ β ∈ listsUpTo (n := n) k,
    eLpNorm (wkpRep hu β) p (volume.restrict Φ.target) with hSdef
  set Mk : ℝ := ∑ j ∈ Finset.range (k + 1), M ^ j with hMkdef
  have hJ : wkpENormLocJet p k Φ.source
      (extCompJetKck hk Φ hΦ hΦsymm hC hCtop hfinT hp1 hp hu hM0 hM)
      = ∑ α ∈ listsUpTo (n := n) k, eLpNorm (compWkpJet (wkpRep hu) (⇑Φ) α) p
          (volume.restrict Φ.source) := rfl
  rw [hJ]
  calc ∑ α ∈ listsUpTo (n := n) k, eLpNorm (compWkpJet (wkpRep hu) (⇑Φ) α) p
          (volume.restrict Φ.source)
      ≤ ∑ α ∈ listsUpTo (n := n) k,
          ((CompTermK.iterTerm α).length : ℝ≥0∞)
            * (ENNReal.ofReal Mk * (C ^ (1 / p.toReal) * S)) := by
        refine Finset.sum_le_sum (fun α hmem => ?_)
        exact ext_eLpNorm_compWkpJet_le_ck Φ hΦ hqmp hdet hC hCtop hp1 hp0 hp
          (fun β hβ => (wkpRep_spec hu hβ).2) hM0 hM (mem_listsUpTo.mp hmem)
    _ = (∑ α ∈ listsUpTo (n := n) k, ((CompTermK.iterTerm α).length : ℝ≥0∞))
          * (ENNReal.ofReal Mk * (C ^ (1 / p.toReal) * S)) := by
        rw [Finset.sum_mul]
    _ = ENNReal.ofReal (extCompConstK n k M) * (C ^ (1 / p.toReal) * S) := by
        have hN : (∑ α ∈ listsUpTo (n := n) k, ((CompTermK.iterTerm α).length : ℝ≥0∞))
            = ENNReal.ofReal ((∑ α ∈ listsUpTo (n := n) k,
                (CompTermK.iterTerm α).length : ℕ) : ℝ) := by
          rw [ENNReal.ofReal_natCast, Nat.cast_sum]
        have hMkC : ENNReal.ofReal (extCompConstK n k M)
            = ENNReal.ofReal ((∑ α ∈ listsUpTo (n := n) k,
                (CompTermK.iterTerm α).length : ℕ) : ℝ) * ENNReal.ofReal Mk := by
          simp only [extCompConstK, hMkdef]
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        rw [hN, hMkC, ← mul_assoc]
    _ = ENNReal.ofReal (extCompConstK n k M) * (C ^ (1 / p.toReal) * wkpENorm p k Φ.target u hu) := by
        have hSeq : wkpENorm p k Φ.target u hu = S := by
          rw [hSdef, wkpENorm_eq_sum_rep hu]
        rw [hSeq]

set_option maxHeartbeats 2000000 in
/-- **proposition:ch05-复合Wkp 的定量形式（C^k 卡）**：u ∈ W^{k,p}(B)、
Φ 在 W = Φ.source 上 C^k、Φ^{-1} 在 B = Φ.target 上 C¹、
|det DΦ^{-1}| ≤ C、olume B < ⊤、1 ≤ p < ∞ 时，
u∘Φ ∈ W^{k,p}(W)，且
‖u∘Φ‖_{W^{k,p}(W)} ≤ (#项数)·(1+M+⋯+M^k)·C^{1/p}·‖u‖_{W^{k,p}(B)}，
常数与 u 无关。

与 S04f 的 ext_exists_wkpENormLoc_comp_le_k 相比，卡只要求 C^k（不再要求整体 C^∞）。 -/
theorem ext_exists_wkpENormLoc_comp_le_kck {k : ℕ} (hk : 1 ≤ k)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ (k : ℕ∞) (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Φ.target u)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M) :
    ∃ hcomp : extMemWkpOnLoc p k Φ.source (fun x => u (Φ x)),
      wkpENormLoc p k Φ.source (fun x => u (Φ x)) hcomp
        ≤ ENNReal.ofReal (extCompConstK n k M)
            * (C ^ (1 / p.toReal) * wkpENorm p k Φ.target u hu) := by
  classical
  refine ⟨(extCompJetKck hk Φ hΦ hΦsymm hC hCtop hfinT hp1 hp hu hM0 hM).extMemWkpOnLoc, ?_⟩
  rw [wkpENormLoc_eq_jet Φ.open_source hp1 _
    (extCompJetKck hk Φ hΦ hΦsymm hC hCtop hfinT hp1 hp hu hM0 hM)]
  exact extCompJetKck_le hk Φ hΦ hΦsymm hC hCtop hfinT hp1 hp hu hM0 hM

/-! ## 8. 剩余缺口（任务 2–4）

本节只作说明，不含代码。

### 8.1 任务 1 已交付的范围

ext_exists_wkpENormLoc_comp_le_kck 是 proposition:ch05-复合Wkp 的定量形式，
卡只要求 ContDiffOn ℝ k ⇑Φ Φ.source（S04f 的原版要求 ContDiff ℝ ⊤ ⇑Φ），
**但被复合的 u 仍是全空间载体 MemWkpOn p k Φ.target u，且 p ≠ ⊤**。
p = ∞ 见 8.3。

### 8.2 任务 2：局部载体上的 k 阶推前与拉回

本文件的复合估计要求 MemWkpOn p k Φ.target u（**全空间**弱导数：检验函数可取支撑
伸出 Φ.target），而逐片组装的输入是笔记载体 extMemWkpOnLoc p k U u（只对
	support φ ⊆ U 的试验函数给恒等式）。两者在**紧支撑**时可互转
（S00_Carrier.memWkpOn_of_hasCompactSupport、S04i 的
ext_exists_memWkpOn_univ_norm_of_jet_k），但一般 u 不行（u 在 U 外无定义，
且 MemWkpOn 对跨出 U 的试验函数会给出错误的恒等式）。

因此任务 2 的两条都要先做「局部载体 → 全空间载体」的**局部化**：

* **拉回（目标侧）**  ↦ θ·(v∘Φ)： ∈ extMemWkpOnLoc p k Φ.target v、
  θ ∈ C_c^∞(Φ.source)、	support θ ⊆ Φ.source ⟹ θ·(v∘Φ) ∈ W^{k,p}(ℝⁿ)，
  ‖θ·(v∘Φ)‖ ≤ C‖v‖。路线（全部用已有砖）：
  1. K := ⇑Φ '' tsupport θ 紧、K ⊆ Φ.target（Φ 是到 	arget 的同胚）；
     取 ρ ∈ C_c^∞(Φ.target)，ρ = 1 于 K 的一个邻域；
  2. ext_exists_truncation_jet_le_kcf（S04i §1）给 ρ·v 的射流与
     ‖ρ·v‖_{W^{k,p}(Φ.target)} ≤ C_ρ‖v‖；
  3. ext_exists_memWkpOn_univ_norm_of_jet_k（S04i §2）把 ρ·v 升到
     MemWkpOn p k Set.univ，半范数用同一个射流算；
  4. 本文件的 ext_exists_wkpENormLoc_comp_le_kck（取卡 Φ、u := ρ·v）给
     (ρ·v)∘Φ ∈ W^{k,p}(Φ.source)，范数 ≤ C‖ρ·v‖；
  5. 在 	support θ 上 ρ(Φ x) = 1、在 	support θ 外 θ = 0，故
     θ·((ρ·v)∘Φ) = θ·(v∘Φ)；再用 ext_exists_truncation_jet_le_kcf + 载体桥得
     MemWkpOn p k Set.univ，常数打包。

  这一步**不能省**第 2–3 步：ext_exists_wkpENormLoc_comp_le_kck 的 hM、hC
  是对 Φ.target 的假设，而  只在 Φ.target 上有意义，直接套用会要求
  MemWkpOn p k Φ.target v（全空间弱导数），正是所缺的。

* **推前（源侧）** u ↦ u∘Φ^{-1}：u ∈ extMemWkpOnLoc p k U u、
  θ ∈ C_c^∞(U)、	support θ ⊆ U ∩ Φ.source ⟹
  (θ·u)∘Φ^{-1} ∈ extMemWkpOnLoc p k Φ.target，‖·‖ ≤ C‖u‖。路线：
  θ·u 紧支撑于 U ∩ Φ.source，用载体桥升到 MemWkpOn p k Φ.source，
  对卡 Φ^{-1}（(Φ^{-1}).source = Φ.target、(Φ^{-1}).target = Φ.source，
  同为 C^k/C¹）用本文件主定理，得 (θ·u)∘Φ^{-1} ∈ W^{k,p}(Φ.target)；
  再乘目标侧截断并回到局部载体。

两条都只是「截断 + 载体桥 + 主定理 + 常数打包」的有限次复合，估计与 S04e 的
ext_exists_comp_truncation_le（k = 1 版）同型。

### 8.3 任务 3：一般 k 的扩张定理与 p = ∞

* **组装**：S04i §4 已有 C^k 边界拉直覆盖
  （ext_exists_boundaryFlatteningCover_data_k），§5 有求和
  （ext_wkpENorm_finset_sum_le_k），§6 有常数打包与组装骨架
  （ext_assembly_from_pieces），§3 有内部片（ext_exists_interior_piece_k）；
  缺的只有 8.2 的边界片（推前 + S04j 的
  ext_exists_reflect_local_piece_k + 拉回）。接上之后
  extension_exists_norm_gen 就是 ext_assembly_from_pieces 的直接实例。

* **p = ∞**：本文件主定理要求 hp : p ≠ ⊤，因为 Step 5 的
  exists_contDiffOn_approx_memWkp 只对 p ≠ ⊤ 成立（L^p 完备性用于取极限）。
  笔记 Step 7 的路线是 W^{k,∞}(B) ⊂ W^{k,2}(B)（需 olume B < ⊤，即 hfinT），
  用 p = 2 的结论得 u∘Φ ∈ W^{k,2}(W) 与显式公式 a.e. 成立，再用逐点估计
  (eq:ch05-复合逐点) 得各阶导数的 L^∞ 界，从而 u∘Φ ∈ W^{k,∞}(W)。
  在 Lean 中需要：(i) MemWkpOn ⊤ k B u → MemWkpOn 2 k B u（逐阶 L^∞ ⟹ L²，
  用 olume B < ⊤）；(ii) 显式公式在 p = 2 下的 a.e. 版本沿 W^{k,∞} → W^{k,2}
  搬运；(iii) 常数中 C^{1/p} 在 p = ∞ 时为 1（C ^ (1 / (⊤).toReal) = C ^ 0 = 1，
  需单独处理 p.toReal = 0）。

### 8.4 任务 4：固定有界线性算子层

笔记 	heorem:ch05-扩张定理 末尾说「由反射公式与单位分解的线性性，u ↦ E_k u 线性；
由 (HJKNAJAAAA) 知 E_k 有界」。Lean 中要做到这一点，须把逐片延拓写成对 u 的**显式公式**
（每片 P_i(u) = θ_i·(reflect(χ_i·(u∘Ψ_i^{-1}))∘Ψ_i)），再证：
* P_i(u₁ + u₂) = P_i(u₁) + P_i(u₂)（各步——截断、复合、反射——都是线性运算；
  S04_Extension 的反射公式 
eflectHalfSpace m c 是显式线性的）；
* 于是 E_k 线性、且由 8.3 的范数估计有界。

当前库中（含 k = 1）**没有**这一层：S04e/S04f 的 extension_exists_norm 只是
逐 u 的存在性陈述（S04f 的 docstring 提到 ext_exists_linear_ext_op，但该声明并不存在）。
要补这一层，须把 8.2–8.3 的逐片构造从「∃ P」改成「显式定义 + 线性性证明」，
S04i 的 ext_assembly_from_pieces 的 hpiece 只给存在性，需要相应加强。
-/

/-! ## 9. Step 4 的常数来源：由 `M` 控制 Jacobi 行列式（修订后笔记）

修订后的笔记在 Step 4 用命题假设的 `M`（`1 ≤ |α| ≤ k` 时 `‖D^αΦ‖,‖D^αΨ‖ ≤ M`）
加 Hadamard 不等式得到 `C_M = (nM²)^{n/2}`，不再要求 `DΨ` 在闭包上连续。

Lean 侧对应的桥是下面的 `ext_abs_det_fderiv_symm_le_of_coord_bound`：由 `Ψ = Φ⁻¹`
的一阶偏导数界 `M` 给出 `|det DΨ|` 的界。笔记用 Hadamard（`|det| ≤ ∏_j ‖列_j‖`），
这里用行列式的多重线性展开（`Matrix.det_le`）得到 `n!·M^n`；两条路都只用到
`|D_jΨ_l| ≤ M`，得到的常数都只依赖 `n,M`。Step 4 的换元估计只用「`C_M` 只依赖 `n,M`」
这一事实，故后续估计与笔记一致。
-/

/-- **Jacobi 行列式由 `M` 控制**（修订后笔记 Step 4 的 `C_M`）：
若 `Ψ = Φ⁻¹` 的一阶偏导数在 `B = Φ.target` 上被 `M` 控制，则
`|det DΨ(y)| ≤ n!·M^n`。 -/
theorem ext_abs_det_fderiv_symm_le_of_coord_bound
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {M : ℝ} (_hM0 : 0 ≤ M)
    (hM : ∀ y ∈ Φ.symm.source, ∀ (j l : Fin n),
      |(fderiv ℝ (⇑Φ.symm) y) (EuclideanSpace.single j 1) l| ≤ M) :
    ∀ y ∈ Φ.symm.source,
      ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det|
        ≤ ENNReal.ofReal ((n.factorial : ℝ) * M ^ n) := by
  classical
  intro y hy
  set b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := PiLp.basisFun 2 ℝ (Fin n)
    with hb
  have hbrepr : ∀ (z : EuclideanSpace ℝ (Fin n)) (k : Fin n), (b.repr z) k = z k := by
    intro z k
    rw [hb]
    exact PiLp.basisFun_repr 2 ℝ (Fin n) z k
  have hsingle : ∀ j : Fin n, b j = EuclideanSpace.single j 1 := by
    intro j
    rw [hb, PiLp.basisFun_apply]
  have hentry : ∀ j l : Fin n,
      LinearMap.toMatrix b b
          ((fderiv ℝ (⇑Φ.symm) y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) j l
        = (fderiv ℝ (⇑Φ.symm) y) (EuclideanSpace.single l 1) j := by
    intro j l
    rw [LinearMap.toMatrix_apply, hsingle l]
    exact hbrepr _ j
  have hdet : (fderiv ℝ (⇑Φ.symm) y).det
      = (LinearMap.toMatrix b b
          ((fderiv ℝ (⇑Φ.symm) y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))).det := by
    change LinearMap.det
      ((fderiv ℝ (⇑Φ.symm) y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      = (LinearMap.toMatrix b b
          ((fderiv ℝ (⇑Φ.symm) y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))).det
    exact (LinearMap.det_toMatrix b _).symm
  have hbound : |(LinearMap.toMatrix b b
      ((fderiv ℝ (⇑Φ.symm) y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))).det|
      ≤ (n.factorial : ℝ) * M ^ n := by
    have h := Matrix.det_le
      (A := LinearMap.toMatrix b b
        ((fderiv ℝ (⇑Φ.symm) y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
      (abv := AbsoluteValue.abs) (x := M) (fun j l => by
        rw [AbsoluteValue.abs_apply, hentry j l]
        exact hM y hy l j)
    simpa [Fintype.card_fin, nsmul_eq_mul] using h
  rw [hdet]
  exact ENNReal.ofReal_le_ofReal hbound

/-- **`proposition:ch05-复合Wkp` 的定量形式（只假设 `M` 的版本）**：
与 `ext_exists_wkpENormLoc_comp_le_kck` 相同，但把 Jacobi 界 `C` 换成由 `M` 导出的
`n!·M^n`（`ext_abs_det_fderiv_symm_le_of_coord_bound`），对应修订后笔记 Step 4。 -/
theorem ext_exists_wkpENormLoc_comp_le_kck_of_M {k : ℕ} (hk : 1 ≤ k)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ (k : ℕ∞) (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Φ.target u)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    (hMΨ : ∀ y ∈ Φ.symm.source, ∀ (j l : Fin n),
      |(fderiv ℝ (⇑Φ.symm) y) (EuclideanSpace.single j 1) l| ≤ M) :
    ∃ hcomp : extMemWkpOnLoc p k Φ.source (fun x => u (Φ x)),
      wkpENormLoc p k Φ.source (fun x => u (Φ x)) hcomp
        ≤ ENNReal.ofReal (extCompConstK n k M)
            * ((ENNReal.ofReal ((n.factorial : ℝ) * M ^ n)) ^ (1 / p.toReal)
              * wkpENorm p k Φ.target u hu) := by
  refine ext_exists_wkpENormLoc_comp_le_kck hk Φ hΦ hΦsymm
    (C := ENNReal.ofReal ((n.factorial : ℝ) * M ^ n))
    (fun y hy => ext_abs_det_fderiv_symm_le_of_coord_bound Φ hM0 hMΨ y hy)
    (ENNReal.ofReal_ne_top) hfinT hp1 hp hu hM0 hM


end LeanProject.PDE
