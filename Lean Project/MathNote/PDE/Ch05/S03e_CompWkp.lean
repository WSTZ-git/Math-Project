import MathNote.PDE.Approximation.FaDiBruno
import MathNote.PDE.Ch05.S02i_ProductLeibniz
import MathNote.PDE.Approximation.CompositionWkp
import MathNote.PDE.WeakDeriv.MultiUniqueness

/-!
# §3 `proposition:ch05-复合Wkp` 的一般 `k`：Faà di Bruno 与高阶链式法则

对应 LaTeX：`contents/Chapter-05/section-03.tex`，
`\label{proposition:ch05-复合Wkp}`（`section-03.tex` 第 1793–2003 行）。

## 内容与笔记的对应

* **Step 1–2**（第 1819–1869 行）：显式公式
  `(eq:ch05-复合显式)` 对一切 `|α| ≥ 1` 成立。
  Lean 中把「项的指标」编码成 `CompTermK`（`β` 与 `γ`-元组 `[(γ^1,l_1),…]`），
  「形式求导」编码成 `CompTermK.deriv`，逐次求导得到的项表是 `CompTermK.iterTerm α`；
  主定理 `iterTerm_eval_iterDeriv` 断言
  `D^α(u∘Φ)(x) = ∑_{t ∈ iterTerm α} eval t (x)`，
  即笔记的「对 `β` 与 `γ`-分解求和（同类项按重数合并，即系数 `c`）」。
  系数 `c_{α,β,γ}` 正是同一个项在 `iterTerm α` 中出现的次数。
* **Step 3–4**：逐点估计与光滑 `L^p` 估计。
* **Step 5–7**：`W^{k,p}` 的一般 `u`（`extHasWeakDerivMultiOn_comp`）。

注：修订后笔记的 Step 4–7（由 `M` 经 Hadamard 得 `C_M`、`C^∞(B)∩W^{k,p}(B)` 稠密、
沿逼近取极限）在 `S04k_CkComp.lean` 中实现（`ext_exists_wkpENormLoc_comp_le_kck`）。
本文件的 §6 是另一条**弱导数沿多指标归纳**的路线（先证候选弱导数
`compWkpJet` 满足弱导数恒等式），供其它引理复用；逐步对应见 `S04k` 的文件头。

## 载体

与 `CompositionWkp.lean` 一致：`Φ : OpenPartialHomeomorph`，`W = Φ.source`、`B = Φ.target`，
结论用 `extMemWkpOnLoc p k Φ.source (u∘Φ)`；笔记的 `W^{k,p}(B)` 用 `MemWkpOn p k Φ.target u`。

## 关于 `Φ` 的光滑性

笔记只假设 `Φ` 是 `C^k` 微分同胚。本文件与库中既有的 `MemWkpOn.comp_two_of_contDiff`
（`Approximation/SecondOrder.lean`）一致，取 `Φ` 在 `ℝ^n` 上整体 `C^∞`：
这样每个 `D^γΦ_{l}` 都是整体光滑函数，乘积法则与链式法则可以逐点使用。
`u` 的光滑情形（Step 1–2）同样按 `FaDiBruno.lean` 的约定取整体 `C^∞`。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 项、形式求导与项表 -/

/-- 复合函数高阶导数展开中的一项：`D^β u(Φ x) · ∏_r D^{γ_r}Φ_{l_r}(x)`。

笔记 `(eq:ch05-复合显式)` 的和式里，`β` 遍历 `1 ≤ |β| ≤ |α|` 的多重指标，
`(γ^1,…,γ^{|β|})` 遍历 `α` 的分解（每个 `γ^r ≠ 0`）；
此外每个 `γ^r` 还需指定作用在 `Φ` 的哪个分量上（记作 `l_r`），
因为 `D^{γ^r}Φ` 是向量值，笔记中省略了这组下标。这里把它显式放进项里。 -/
structure CompTermK (n : ℕ) where
  /-- 作用在 `u` 上的多指标 `β` -/
  beta : MultiIndex n
  /-- 各因子 `(γ^r, l_r)`，长度为 `|β|` -/
  gammas : List (MultiIndex n × Fin n)

namespace CompTermK

/-- `Φ` 的若干分量导数的乘积 `∏_r D^{γ_r}Φ_{l_r}(x)`。 -/
noncomputable def phiProd (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gs : List (MultiIndex n × Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (gs.map (fun p => iterDeriv (fun y => Φ y p.2) p.1 x)).prod

/-- 项在 `x` 处的取值。 -/
noncomputable def eval (t : CompTermK n)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  iterDeriv u t.beta (Φ x) * phiProd Φ t.gammas x

/-- 对乘积中的一个因子求一次导后，`γ`-元组变成的所有可能形状
（笔记 Step 2 中 `(eq:ch05-系数递推)` 的「第二类」项）。 -/
def phiSet (i : Fin n) :
    List (MultiIndex n × Fin n) → List (List (MultiIndex n × Fin n))
  | [] => []
  | p :: ps => ((i :: p.1, p.2) :: ps) :: (phiSet i ps).map (fun gs => p :: gs)

/-- 项的一次形式求导：对 `u`-因子用链式法则（第一类项），
对每个 `Φ`-因子用乘积法则（第二类项）。 -/
def deriv (t : CompTermK n) (i : Fin n) : List (CompTermK n) :=
  (List.ofFn (fun l : Fin n => (⟨l :: t.beta, t.gammas ++ [([i], l)]⟩ : CompTermK n)))
    ++ (phiSet i t.gammas).map (fun gs => (⟨t.beta, gs⟩ : CompTermK n))

/-- 复合函数 `D^α(u∘Φ)` 展开后的项表：按 `α` 的方向逐次形式求导。 -/
def iterTerm : MultiIndex n → List (CompTermK n)
  | [] => [⟨[], []⟩]
  | i :: is => (iterTerm is).flatMap (fun t => deriv t i)

/-! ## 2. `Φ`-因子的乘积：光滑性与导数 -/

@[simp] theorem phiProd_nil (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : phiProd Φ [] x = 1 := by
  simp [phiProd]

@[simp] theorem phiProd_cons (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : MultiIndex n × Fin n) (ps : List (MultiIndex n × Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    phiProd Φ (p :: ps) x
      = iterDeriv (fun y => Φ y p.2) p.1 x * phiProd Φ ps x := by
  simp [phiProd]

/-- 乘积对拼接可加。 -/
theorem phiProd_append (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gs hs : List (MultiIndex n × Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    phiProd Φ (gs ++ hs) x = phiProd Φ gs x * phiProd Φ hs x := by
  induction gs with
  | nil => simp
  | cons p ps ih =>
      simp only [List.cons_append, phiProd_cons, ih, mul_assoc]

/-- `Φ`-因子的乘积光滑。 -/
theorem contDiff_phiProd {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ) (gs : List (MultiIndex n × Fin n)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => phiProd Φ gs x) := by
  induction gs with
  | nil => simpa using contDiff_const
  | cons p ps ih =>
      simpa only [phiProd_cons] using
        (contDiff_iterDeriv (contDiff_phi_component hΦ p.2) p.1).mul ih

/-- 乘积求导：对每个因子求一次导再求和。 -/
theorem fderiv_phiProd_apply {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ) (gs : List (MultiIndex n × Fin n)) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (fun x => phiProd Φ gs x) x) (EuclideanSpace.single i 1)
      = ((phiSet i gs).map (fun gs' => phiProd Φ gs' x)).sum := by
  induction gs with
  | nil => simp [phiProd, phiSet]
  | cons p ps ih =>
      set F : EuclideanSpace ℝ (Fin n) → ℝ := fun y => iterDeriv (fun y => Φ y p.2) p.1 y
        with hFdef
      set G : EuclideanSpace ℝ (Fin n) → ℝ := fun y => phiProd Φ ps y with hGdef
      have hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F :=
        contDiff_iterDeriv (contDiff_phi_component hΦ p.2) p.1
      have hG : ContDiff ℝ (↑(⊤ : ℕ∞)) G := contDiff_phiProd hΦ ps
      have hfun : (fun x => phiProd Φ (p :: ps) x) = F * G :=
        funext (fun y => phiProd_cons Φ p ps y)
      rw [hfun, fderiv_mul (hF.differentiable (by simp) |>.differentiableAt)
        (hG.differentiable (by simp) |>.differentiableAt)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have hFd : (fderiv ℝ F x) (EuclideanSpace.single i 1)
          = iterDeriv (fun y => Φ y p.2) (i :: p.1) x := rfl
      rw [hFd, ih]
      have hkey : G x * iterDeriv (fun y => Φ y p.2) (i :: p.1) x
          = phiProd Φ ((i :: p.1, p.2) :: ps) x := by
        rw [phiProd_cons]
        ring
      have hkey2 : F x * ((phiSet i ps).map (fun gs' => phiProd Φ gs' x)).sum
          = (List.map (fun gs' => phiProd Φ gs' x)
              (List.map (fun gs' => p :: gs') (phiSet i ps))).sum := by
        simp only [hFdef]
        induction (phiSet i ps) with
        | nil => simp
        | cons a as ihs =>
            simp only [List.map_cons, List.sum_cons, phiProd_cons, ihs, mul_add]
      simp only [phiSet, List.map_cons, List.sum_cons]
      rw [hkey, hkey2]
      ring

/-! ## 3. 项的求导 -/

/-- 项求导：`D_i(eval t) = ∑_{s ∈ deriv t i} eval s`（`u`、`Φ` 光滑）。 -/
theorem fderiv_eval_apply {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ)
    (t : CompTermK n) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (fun y => eval t u Φ y) x) (EuclideanSpace.single i 1)
      = ((deriv t i).map (fun s => eval s u Φ x)).sum := by
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => iterDeriv u t.beta (Φ y)) :=
    (contDiff_iterDeriv hu t.beta).comp hΦ
  have hG : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => phiProd Φ t.gammas y) :=
    contDiff_phiProd hΦ t.gammas
  have hfun : (fun y => eval t u Φ y)
      = (fun y => iterDeriv u t.beta (Φ y)) * (fun y => phiProd Φ t.gammas y) := rfl
  rw [hfun, fderiv_mul (hF.differentiable (by simp) |>.differentiableAt)
    (hG.differentiable (by simp) |>.differentiableAt)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  -- 链式法则（把 `iterDeriv (iterDeriv u β) [l]` 写成 `iterDeriv u (l :: β)`）
  have hchain : (fderiv ℝ (fun y => iterDeriv u t.beta (Φ y)) x)
        (EuclideanSpace.single i 1)
      = ∑ l : Fin n, iterDeriv u (l :: t.beta) (Φ x)
          * ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)).ofLp l :=
    iterDeriv_comp_chain hu hΦ t.beta i x
  -- 乘积法则
  have hprod := fderiv_phiProd_apply hΦ t.gammas i x
  -- 第一类项：`(D^{l::β}u)(Φx)·D_iΦ_l(x)·∏(γ)`
  have h1' : phiProd Φ t.gammas x
        * (fderiv ℝ (fun y => iterDeriv u t.beta (Φ y)) x) (EuclideanSpace.single i 1)
      = ((List.ofFn (fun l : Fin n => (⟨l :: t.beta, t.gammas ++ [([i], l)]⟩ :
            CompTermK n))).map (fun s => eval s u Φ x)).sum := by
    rw [mul_comm, hchain, Finset.sum_mul,
      ← List.sum_ofFn (f := fun l : Fin n => iterDeriv u (l :: t.beta) (Φ x)
        * ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)).ofLp l * phiProd Φ t.gammas x)]
    have hlist : (List.ofFn (fun l : Fin n => iterDeriv u (l :: t.beta) (Φ x)
          * ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)).ofLp l * phiProd Φ t.gammas x))
        = (List.ofFn (fun l : Fin n => (⟨l :: t.beta, t.gammas ++ [([i], l)]⟩ :
              CompTermK n))).map (fun s => eval s u Φ x) := by
      rw [List.map_ofFn]
      congr 1
      funext l
      simp only [Function.comp, eval, phiProd_append, phiProd_cons, phiProd_nil, mul_one,
        iterDeriv_phi_single hΦ x i l]
      ring
    rw [hlist]
  -- 第二类项
  have h2 : iterDeriv u t.beta (Φ x)
        * (fderiv ℝ (fun y => phiProd Φ t.gammas y) x) (EuclideanSpace.single i 1)
      = (((phiSet i t.gammas).map (fun gs' => (⟨t.beta, gs'⟩ : CompTermK n))).map
            (fun s => eval s u Φ x)).sum := by
    rw [hprod]
    have hbase : ∀ (l : List (List (MultiIndex n × Fin n))),
        iterDeriv u t.beta (Φ x) * (l.map (fun gs' => phiProd Φ gs' x)).sum
          = ((l.map (fun gs' => (⟨t.beta, gs'⟩ : CompTermK n))).map
              (fun s => eval s u Φ x)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a as ihs =>
          simp only [List.map_cons, List.sum_cons, eval, ihs, mul_add]
    exact hbase (phiSet i t.gammas)
  rw [h2, h1', deriv, List.map_append, List.sum_append]
  rw [add_comm]

/-- 项光滑。 -/
theorem contDiff_eval {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ)
    (t : CompTermK n) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => eval t u Φ x) := by
  have h1 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => iterDeriv u t.beta (Φ y)) :=
    (contDiff_iterDeriv hu t.beta).comp hΦ
  have h2 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => phiProd Φ t.gammas y) :=
    contDiff_phiProd hΦ t.gammas
  show ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => iterDeriv u t.beta (Φ y) * phiProd Φ t.gammas y)
  fun_prop

/-- 项表上的和光滑。 -/
theorem contDiff_list_sum {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ)
    (l : List (CompTermK n)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (l.map (fun t => eval t u Φ x)).sum) := by
  induction l with
  | nil => simpa using contDiff_const
  | cons t rest ih =>
      have h1 := contDiff_eval hu hΦ t
      have h2 := ih
      show ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun x => eval t u Φ x + (rest.map (fun s => eval s u Φ x)).sum)
      fun_prop

/-- 项表上的和逐点可微。 -/
theorem differentiableAt_list_sum {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ)
    (l : List (CompTermK n)) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun x => (l.map (fun t => eval t u Φ x)).sum) x :=
  ((contDiff_list_sum hu hΦ l).differentiable (by simp)).differentiableAt

/-- 项表上的和求导：逐项求导后再拼起来。 -/
theorem fderiv_list_sum_apply {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ)
    (l : List (CompTermK n)) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (fun x => (l.map (fun t => eval t u Φ x)).sum) x)
        (EuclideanSpace.single i 1)
      = ((l.flatMap (fun t => deriv t i)).map (fun s => eval s u Φ x)).sum := by
  induction l with
  | nil => simp
  | cons t rest ih =>
      have hfun : (fun x => ((t :: rest).map (fun s => eval s u Φ x)).sum)
          = (fun x => eval t u Φ x) + fun x => (rest.map (fun s => eval s u Φ x)).sum := by
        funext y
        simp only [List.map_cons, List.sum_cons, Pi.add_apply]
      rw [hfun]
      have h1 : DifferentiableAt ℝ (fun y => eval t u Φ y) x :=
        ((contDiff_eval hu hΦ t).differentiable (by simp)).differentiableAt
      have h2 := differentiableAt_list_sum hu hΦ rest x
      rw [fderiv_add h1 h2]
      simp only [add_apply]
      rw [fderiv_eval_apply hu hΦ t i x, ih, List.flatMap_cons, List.map_append,
        List.sum_append]

/-! ## 4. 项表的结构：`β`、`γ`-元组满足笔记的指标范围 -/

/-- `phiSet` 保持长度。 -/
theorem phiSet_length {i : Fin n} :
    ∀ {gs : List (MultiIndex n × Fin n)} {gs' : List (MultiIndex n × Fin n)},
      gs' ∈ phiSet i gs → gs'.length = gs.length := by
  intro gs
  induction gs with
  | nil => intro gs' h; simp [phiSet] at h
  | cons p ps ih =>
      intro gs' h
      simp only [phiSet, List.mem_cons, List.mem_map] at h
      rcases h with rfl | ⟨a, ha, rfl⟩
      · simp
      · simp [ih ha]

/-- `phiSet` 中每个 `γ` 仍然非零。 -/
theorem phiSet_gamma_pos {i : Fin n} :
    ∀ {gs gs' : List (MultiIndex n × Fin n)}, gs' ∈ phiSet i gs →
      (∀ p ∈ gs, 1 ≤ p.1.length) → ∀ p ∈ gs', 1 ≤ p.1.length := by
  intro gs
  induction gs with
  | nil => intro gs' h; simp [phiSet] at h
  | cons q qs ih =>
      intro gs' h hpos
      simp only [phiSet, List.mem_cons, List.mem_map] at h
      have hq : 1 ≤ q.1.length := hpos q (List.mem_cons_self)
      have hqs : ∀ p ∈ qs, 1 ≤ p.1.length := fun p hp => hpos p (List.mem_cons_of_mem _ hp)
      rcases h with rfl | ⟨a, ha, rfl⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · simp
        · exact hqs p hp
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hq
        · exact ih ha hqs p hp

/-- `phiSet` 中每个 `γ` 的长度仍以 `m+1` 为界。 -/
theorem phiSet_gamma_len_le {i : Fin n} :
    ∀ {gs gs' : List (MultiIndex n × Fin n)}, gs' ∈ phiSet i gs → ∀ (m : ℕ),
      (∀ p ∈ gs, p.1.length ≤ m) → ∀ p ∈ gs', p.1.length ≤ m + 1 := by
  intro gs
  induction gs with
  | nil => intro gs' h; simp [phiSet] at h
  | cons q qs ih =>
      intro gs' h m hm
      simp only [phiSet, List.mem_cons, List.mem_map] at h
      have hmq : q.1.length ≤ m := hm q (List.mem_cons_self)
      have hmqs : ∀ p ∈ qs, p.1.length ≤ m :=
        fun p hp => hm p (List.mem_cons_of_mem _ hp)
      rcases h with rfl | ⟨a, ha, rfl⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · simp only [List.length_cons]; omega
        · have := hmqs p hp; omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · omega
        · exact ih ha m hmqs p hp

/-- 项表中每一项的 `β` 长度不超过 `|α|`。 -/
theorem iterTerm_beta_length {α : MultiIndex n} {t : CompTermK n} (ht : t ∈ iterTerm α) :
    t.beta.length ≤ α.length := by
  induction α generalizing t with
  | nil =>
      have hmem : t ∈ [⟨[], []⟩] := ht
      rw [List.mem_singleton] at hmem
      rw [hmem]
  | cons i is ih =>
      have hmem : t ∈ (iterTerm is).flatMap (fun s => deriv s i) := ht
      rw [List.mem_flatMap] at hmem
      obtain ⟨t', ht', hmem'⟩ := hmem
      have hlen := ih ht'
      rcases List.mem_append.mp hmem' with h1 | h2
      · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp h1
        show (l :: t'.beta).length ≤ (i :: is).length
        simp only [List.length_cons]
        omega
      · obtain ⟨gs', -, rfl⟩ := List.mem_map.mp h2
        show t'.beta.length ≤ (i :: is).length
        simp only [List.length_cons]
        omega

/-- 项表中每一项的 `γ`-元组长度等于 `|β|`。 -/
theorem iterTerm_gammas_length {α : MultiIndex n} {t : CompTermK n}
    (ht : t ∈ iterTerm α) : t.gammas.length = t.beta.length := by
  induction α generalizing t with
  | nil =>
      have hmem : t ∈ [⟨[], []⟩] := ht
      rw [List.mem_singleton] at hmem
      rw [hmem]
      rfl
  | cons i is ih =>
      have hmem : t ∈ (iterTerm is).flatMap (fun s => deriv s i) := ht
      rw [List.mem_flatMap] at hmem
      obtain ⟨t', ht', hmem'⟩ := hmem
      have hlen := ih ht'
      rcases List.mem_append.mp hmem' with h1 | h2
      · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp h1
        show (t'.gammas ++ [([i], l)]).length = (l :: t'.beta).length
        simp [List.length_append, hlen]
      · obtain ⟨gs', hgs', rfl⟩ := List.mem_map.mp h2
        show gs'.length = t'.beta.length
        exact (phiSet_length hgs').trans hlen

/-- 项表中每一项的每个 `γ` 都非零。 -/
theorem iterTerm_gammas_pos {α : MultiIndex n} {t : CompTermK n}
    (ht : t ∈ iterTerm α) : ∀ p ∈ t.gammas, 1 ≤ p.1.length := by
  induction α generalizing t with
  | nil =>
      have hmem : t ∈ [⟨[], []⟩] := ht
      rw [List.mem_singleton] at hmem
      rw [hmem]
      intro p hp
      simp at hp
  | cons i is ih =>
      have hmem : t ∈ (iterTerm is).flatMap (fun s => deriv s i) := ht
      rw [List.mem_flatMap] at hmem
      obtain ⟨t', ht', hmem'⟩ := hmem
      have hpos := ih ht'
      rcases List.mem_append.mp hmem' with h1 | h2
      · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp h1
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hpos p hp
        · rw [List.mem_singleton] at hp
          subst hp
          simp
      · obtain ⟨gs', hgs', rfl⟩ := List.mem_map.mp h2
        exact phiSet_gamma_pos hgs' hpos

/-- 项表中每一项的每个 `γ` 的长度不超过 `|α|`。 -/
theorem iterTerm_gamma_len_le {α : MultiIndex n} {t : CompTermK n}
    (ht : t ∈ iterTerm α) : ∀ p ∈ t.gammas, p.1.length ≤ α.length := by
  induction α generalizing t with
  | nil =>
      have hmem : t ∈ [⟨[], []⟩] := ht
      rw [List.mem_singleton] at hmem
      rw [hmem]
      intro p hp
      simp at hp
  | cons i is ih =>
      have hmem : t ∈ (iterTerm is).flatMap (fun s => deriv s i) := ht
      rw [List.mem_flatMap] at hmem
      obtain ⟨t', ht', hmem'⟩ := hmem
      have hlen := ih ht'
      rcases List.mem_append.mp hmem' with h1 | h2
      · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp h1
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · have h := hlen p hp
          simp only [List.length_cons]
          omega
        · rw [List.mem_singleton] at hp
          subst hp
          simp
      · obtain ⟨gs', hgs', rfl⟩ := List.mem_map.mp h2
        have hstep := phiSet_gamma_len_le hgs' is.length hlen
        intro p hp
        have h := hstep p hp
        simp only [List.length_cons]
        omega

end CompTermK

/-! ## 5. Faà di Bruno（光滑情形）：笔记 Step 2 -/

/-- **`(eq:ch05-复合显式)`（光滑 `u`、`Φ`）**：
`D^α(u∘Φ)(x) = ∑_{t ∈ iterTerm α} eval t (x)`。

右端是笔记的和式：`t` 遍历 `(β, γ^1,…,γ^{|β|}, l_1,…,l_{|β|})`，
`eval t = D^β u(Φx)·∏_r D^{γ^r}Φ_{l_r}(x)`；
同一个指标元组出现的次数就是笔记的系数 `c_{α,β,γ}`（Step 2 的 `(eq:ch05-系数递推)`
把重数按两类前驱相加，正对应 `deriv` 的两部分）。 -/
theorem iterDeriv_comp_eq_sum_iterTerm {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ) :
    ∀ α : MultiIndex n, iterDeriv (fun y => u (Φ y)) α
      = fun x => ((CompTermK.iterTerm α).map
          (fun t => CompTermK.eval t u Φ x)).sum
  | [] => by
      funext x
      simp [CompTermK.iterTerm, CompTermK.eval, CompTermK.phiProd]
  | i :: is => by
      rw [iterDeriv_cons, iterDeriv_comp_eq_sum_iterTerm hu hΦ is]
      funext x
      exact CompTermK.fderiv_list_sum_apply hu hΦ (CompTermK.iterTerm is) i x

/-! ## 6. 一般 `u ∈ W^{k,p}(B)`：笔记 Step 5–7 -/

/-! ### 6.1 与 `L^p` 成员性相容的乘积法则 -/

/-! `extHasWeakDerivOn.mul_of_contDiff`（本节 6.1 的乘积法则）已上移到
`S02i_ProductLeibniz.lean`，本节直接引用。 -/

/-! ### 6.2 弱导数版项表 -/

/-- 项 `t` 在阶数 `m` 下「合法」：`|β| ≤ m`，每个 `γ` 非零且 `|γ| ≤ m`。 -/
def TermOK (m : ℕ) (t : CompTermK n) : Prop :=
  t.beta.length ≤ m ∧ ∀ p ∈ t.gammas, 1 ≤ p.1.length ∧ p.1.length ≤ m

/-- 弱导数版的项取值：`g β` 代替 `D^β u`。 -/
noncomputable def weakEval (g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : CompTermK n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  g t.beta (Φ x) * CompTermK.phiProd Φ t.gammas x

/-- 笔记 `(eq:ch05-复合显式)` 的右端，`D^β u` 取弱导数代表 `g β`。 -/
noncomputable def compWkpJet (g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : MultiIndex n) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => ((CompTermK.iterTerm α).map (fun t => weakEval g Φ t x)).sum

/-- 项表中的项满足 `TermOK α.length`。 -/
theorem iterTerm_termOK {α : MultiIndex n} {t : CompTermK n}
    (ht : t ∈ CompTermK.iterTerm α) : TermOK α.length t :=
  ⟨CompTermK.iterTerm_beta_length ht, fun p hp =>
    ⟨CompTermK.iterTerm_gammas_pos ht p hp, CompTermK.iterTerm_gamma_len_le ht p hp⟩⟩

/-- `TermOK` 对阶数单调。 -/
theorem TermOK.mono {m k : ℕ} {t : CompTermK n} (h : TermOK m t) (hmk : m ≤ k) :
    TermOK k t :=
  ⟨h.1.trans hmk, fun p hp => ⟨(h.2 p hp).1, (h.2 p hp).2.trans hmk⟩⟩

/-- 项形式求导后仍 `TermOK`（阶数加一）。 -/
theorem deriv_termOK {m : ℕ} {t : CompTermK n} (ht : TermOK m t) (i : Fin n) :
    ∀ s ∈ CompTermK.deriv t i, TermOK (m + 1) s := by
  intro s hs
  rcases List.mem_append.mp hs with h1 | h2
  · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp h1
    have hb : t.beta.length ≤ m := ht.1
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons]
      exact Nat.succ_le_succ hb
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact ⟨(ht.2 q hq).1, Nat.le_trans (ht.2 q hq).2 (Nat.le_succ m)⟩
      · rw [List.mem_singleton] at hq
        subst hq
        simp
  · obtain ⟨gs', hgs', rfl⟩ := List.mem_map.mp h2
    refine ⟨Nat.le_trans ht.1 (Nat.le_succ m), ?_⟩
    intro q hq
    have hlen := CompTermK.phiSet_gamma_len_le hgs' m (fun p hp => (ht.2 p hp).2) q hq
    exact ⟨CompTermK.phiSet_gamma_pos hgs' (fun p hp => (ht.2 p hp).1) q hq, hlen⟩

/-- `Φ` 的若干分量导数的乘积的界。 -/
theorem abs_phiProd_le {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gs : List (MultiIndex n × Fin n)} {x : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ p ∈ gs, |iterDeriv (fun y => Φ y p.2) p.1 x| ≤ M) :
    |CompTermK.phiProd Φ gs x| ≤ M ^ gs.length := by
  induction gs with
  | nil => simp [CompTermK.phiProd]
  | cons p ps ih =>
      rw [CompTermK.phiProd_cons, abs_mul]
      simp only [List.length_cons]
      rw [pow_succ]
      have hp : |iterDeriv (fun y => Φ y p.2) p.1 x| ≤ M := hM p List.mem_cons_self
      have hps : ∀ q ∈ ps, |iterDeriv (fun y => Φ y q.2) q.1 x| ≤ M :=
        fun q hq => hM q (List.mem_cons_of_mem _ hq)
      calc |iterDeriv (fun y => Φ y p.2) p.1 x| * |CompTermK.phiProd Φ ps x|
          ≤ M * M ^ ps.length := by gcongr; exact ih hps
        _ = M ^ ps.length * M := by ring

/-! ### 6.3 `L^p` 成员性 -/

/-- **每一项都属于 `L^p(W)`**。 -/
theorem memLp_weakEval
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) (⇑Φ))
    (hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source) (volume.restrict Φ.target))
    (hdet : ∀ y ∈ Φ.symm.source, HasFDerivAt (⇑Φ.symm) (fderiv ℝ (⇑Φ.symm) y) y)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {k : ℕ}
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgLp : ∀ β : MultiIndex n, β.length ≤ k → MemLp (g β) p (volume.restrict Φ.target))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    {t : CompTermK n} (ht : TermOK k t) :
    MemLp (weakEval g Φ t) p (volume.restrict Φ.source) := by
  have hcomp : MemLp (fun x => g t.beta (Φ x)) p (volume.restrict Φ.source) := by
    refine lt_of_le_of_lt
      (ext_eLpNorm_comp_le Φ hqmp hdet hC hCtop hp0 hp (hgLp t.beta ht.1).aestronglyMeasurable) ?_
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCtop)
      (hgLp t.beta ht.1).eLpNorm_lt_top
  have hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => CompTermK.phiProd Φ t.gammas x) :=
    CompTermK.contDiff_phiProd hΦ t.gammas
  have hbound : ∀ᵐ x ∂(volume.restrict Φ.source),
      |CompTermK.phiProd Φ t.gammas x| ≤ M ^ t.gammas.length := by
    filter_upwards [ae_restrict_mem Φ.open_source.measurableSet] with x hx
    exact abs_phiProd_le hM0 (fun q hq => hM q.1 (ht.2 q hq).1 (ht.2 q hq).2 q.2 x hx)
  have hmain := ext_memLp_mul_of_abs_le (pow_nonneg hM0 _) hcomp
    hφcd.continuous.aestronglyMeasurable hbound
  refine MemLp.ae_eq (Filter.Eventually.of_forall (fun x => ?_)) hmain
  simp only [weakEval, mul_comm]

/-- 项表上的和属于 `L^p(W)`。 -/
theorem memLp_weakEval_sum
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) (⇑Φ))
    (hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source) (volume.restrict Φ.target))
    (hdet : ∀ y ∈ Φ.symm.source, HasFDerivAt (⇑Φ.symm) (fderiv ℝ (⇑Φ.symm) y) y)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {k : ℕ}
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgLp : ∀ β : MultiIndex n, β.length ≤ k → MemLp (g β) p (volume.restrict Φ.target))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    (L : List (CompTermK n)) (hL : ∀ t ∈ L, TermOK k t) :
    MemLp (fun x => (L.map (fun t => weakEval g Φ t x)).sum) p
      (volume.restrict Φ.source) := by
  induction L with
  | nil => exact (MemLp.zero : MemLp (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) p
      (volume.restrict Φ.source))
  | cons t L ih =>
      have h1 := memLp_weakEval Φ hΦ hqmp hdet hC hCtop hp0 hp hgLp hM0 hM
        (hL t List.mem_cons_self)
      have h2 := ih (fun s hs => hL s (List.mem_cons_of_mem _ hs))
      have h := h1.add h2
      refine MemLp.ae_eq (Filter.Eventually.of_forall (fun x => ?_)) h
      simp only [List.map_cons, List.sum_cons, Pi.add_apply]

/-- **候选弱导数属于 `L^p(W)`**。 -/
theorem memLp_compWkpJet
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) (⇑Φ))
    (hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source) (volume.restrict Φ.target))
    (hdet : ∀ y ∈ Φ.symm.source, HasFDerivAt (⇑Φ.symm) (fderiv ℝ (⇑Φ.symm) y) y)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {k : ℕ}
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgLp : ∀ β : MultiIndex n, β.length ≤ k → MemLp (g β) p (volume.restrict Φ.target))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    {α : MultiIndex n} (hα : α.length ≤ k) :
    MemLp (compWkpJet g Φ α) p (volume.restrict Φ.source) := by
  have hL : ∀ t ∈ CompTermK.iterTerm α, TermOK k t := fun t ht =>
    (iterTerm_termOK ht).mono hα
  have h := memLp_weakEval_sum Φ hΦ hqmp hdet hC hCtop hp0 hp hgLp hM0 hM
    (CompTermK.iterTerm α) hL
  exact h

/-! ### 6.4 每一项的弱导数 -/

/-- 常数因子移入列表和。 -/
theorem list_sum_mul_const (l : List ℝ) (c : ℝ) : l.sum * c = (l.map (fun a => a * c)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.sum_cons, List.map_cons, ih, add_mul]

/-- 常数因子移入列表和（左乘）。 -/
theorem const_mul_list_sum (l : List ℝ) (c : ℝ) : c * l.sum = (l.map (fun a => c * a)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.sum_cons, List.map_cons, ih, mul_add]

/-- **逐点恒等式**：把乘积法则给出的导数写成 `deriv` 的列表和。 -/
theorem weakEval_deriv_sum {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) Φ)
    (g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ) (t : CompTermK n) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    CompTermK.phiProd Φ t.gammas x *
        (∑ l : Fin n, g (l :: t.beta) (Φ x) *
          ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)).ofLp l)
      + (fderiv ℝ (fun y => CompTermK.phiProd Φ t.gammas y) x)
          (EuclideanSpace.single i 1) * g t.beta (Φ x)
      = ((CompTermK.deriv t i).map (fun s => weakEval g Φ s x)).sum := by
  have e1 : CompTermK.phiProd Φ t.gammas x *
        (∑ l : Fin n, g (l :: t.beta) (Φ x) *
          ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)).ofLp l)
      = (List.ofFn (fun l : Fin n =>
          weakEval g Φ (⟨l :: t.beta, t.gammas ++ [([i], l)]⟩ : CompTermK n) x)).sum := by
    rw [Finset.mul_sum, ← List.sum_ofFn]
    have hf : (fun l : Fin n => CompTermK.phiProd Φ t.gammas x *
          (g (l :: t.beta) (Φ x) *
            ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)).ofLp l))
        = (fun l : Fin n =>
            weakEval g Φ (⟨l :: t.beta, t.gammas ++ [([i], l)]⟩ : CompTermK n) x) := by
      funext l
      simp only [weakEval, CompTermK.phiProd_append, CompTermK.phiProd_cons,
        CompTermK.phiProd_nil, mul_one, iterDeriv_phi_single hΦ x i l]
      ring
    rw [hf]
  have e2 : (fderiv ℝ (fun y => CompTermK.phiProd Φ t.gammas y) x)
        (EuclideanSpace.single i 1) * g t.beta (Φ x)
      = (List.map (fun gs' => weakEval g Φ (⟨t.beta, gs'⟩ : CompTermK n) x)
          (CompTermK.phiSet i t.gammas)).sum := by
    rw [CompTermK.fderiv_phiProd_apply hΦ t.gammas i x,
      list_sum_mul_const (List.map (fun gs' => CompTermK.phiProd Φ gs' x)
        (CompTermK.phiSet i t.gammas)) (g t.beta (Φ x)), List.map_map]
    have hf : ((fun a => a * g t.beta (Φ x)) ∘ fun gs' => CompTermK.phiProd Φ gs' x)
        = (fun gs' => weakEval g Φ (⟨t.beta, gs'⟩ : CompTermK n) x) := by
      funext gs'
      simp only [Function.comp, weakEval]
      ring
    rw [hf]
  rw [e1, e2, CompTermK.deriv, List.map_append, List.sum_append, List.map_map,
    List.map_ofFn]
  congr 1

/-- **逐项的弱导数**：`D_i(eval t) = ∑_{s ∈ deriv t i} eval s`，弱意义下。 -/
theorem extHasWeakDerivOn_weakEval
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) (⇑Φ))
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgLp : ∀ β : MultiIndex n, β.length ≤ k → MemLp (g β) p (volume.restrict Φ.target))
    (hcoh : ∀ (β : MultiIndex n), β.length + 1 ≤ k →
      ∀ l : Fin n, HasWeakDerivMulti (g β) [l] (g (l :: β)))
    {M Mop : ℝ} (hM0 : 0 ≤ M) (hMop0 : 0 ≤ Mop)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    (hMop : ∀ x ∈ Φ.source, ∀ j : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single j 1)‖ ≤ Mop)
    {t : CompTermK n} (ht : TermOK k t) (hbeta : t.beta.length + 1 ≤ k) (i : Fin n) :
    extHasWeakDerivOn (weakEval g Φ t)
      (fun x => ((CompTermK.deriv t i).map (fun s => weakEval g Φ s x)).sum) Φ.source i := by
  classical
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  have hΦ1 : ContDiffOn ℝ 1 (⇑Φ) Φ.source := hΦ.contDiffOn.of_le (by simp)
  have hdet := ext_hasFDerivAt_symm_of_contDiffOn Φ hΦsymm
  have hqmp := ext_quasiMeasurePreserving_chart Φ hdet
  have hchain := ext_hasWeakDerivOn_comp_of_memWkp Φ hΦ1 hΦsymm hC hCtop hfinT hp1 hp
    (hgLp t.beta ht.1) (fun l => hcoh t.beta hbeta l)
    (fun l => hgLp (l :: t.beta) (by simpa only [List.length_cons] using hbeta)) i
  have hmem_chain : MemLp (fun x => ∑ l : Fin n,
      g (l :: t.beta) (Φ x) * ((fderiv ℝ (⇑Φ) x) (EuclideanSpace.single i 1)).ofLp l)
      p (volume.restrict Φ.source) :=
    ext_memLp_comp_fderiv_sum Φ hqmp hdet hC hCtop hp0 hp1 hp hΦ1
      (fun l => hgLp (l :: t.beta) (by simpa only [List.length_cons] using hbeta)) hMop0 hMop i
  have hmem_w : MemLp (fun x => g t.beta (Φ x)) p (volume.restrict Φ.source) := by
    refine lt_of_le_of_lt
      (ext_eLpNorm_comp_le Φ hqmp hdet hC hCtop hp0 hp
        (hgLp t.beta ht.1).aestronglyMeasurable) ?_
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCtop)
      (hgLp t.beta ht.1).eLpNorm_lt_top
  have hprod := extHasWeakDerivOn.mul_of_contDiff hchain
    (ext_locallyIntegrableOn_of_memLp hmem_w hp1)
    (ext_locallyIntegrableOn_of_memLp hmem_chain hp1)
    (CompTermK.contDiff_phiProd hΦ t.gammas)
  refine extHasWeakDerivOn.congr
    (Filter.Eventually.of_forall (fun x => ?_))
    (Filter.Eventually.of_forall (fun x => ?_)) hprod
  · simp only [weakEval]; ring
  · exact weakEval_deriv_sum hΦ g t i x

/-! ### 6.5 项表上的和：弱导数 -/

/-- **项表上的和沿 i 的弱导数**。 -/
theorem extHasWeakDerivOn_compWkpJet_step
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) (⇑Φ))
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k m : ℕ}
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgLp : ∀ β : MultiIndex n, β.length ≤ k → MemLp (g β) p (volume.restrict Φ.target))
    (hcoh : ∀ (β : MultiIndex n), β.length + 1 ≤ k →
      ∀ l : Fin n, HasWeakDerivMulti (g β) [l] (g (l :: β)))
    {M Mop : ℝ} (hM0 : 0 ≤ M) (hMop0 : 0 ≤ Mop)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    (hMop : ∀ x ∈ Φ.source, ∀ j : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single j 1)‖ ≤ Mop)
    (L : List (CompTermK n)) (hL : ∀ t ∈ L, TermOK m t) (hmk : m + 1 ≤ k) (i : Fin n) :
    extHasWeakDerivOn (fun x => (L.map (fun t => weakEval g Φ t x)).sum)
      (fun x => ((L.flatMap (fun t => CompTermK.deriv t i)).map
        (fun s => weakEval g Φ s x)).sum) Φ.source i := by
  classical
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  induction L with
  | nil =>
      exact extHasWeakDerivOn.of_hasWeakDeriv (Ω := Φ.source) (hasWeakDeriv_zero i)
  | cons t L ih =>
      have hT0 : TermOK m t := hL t List.mem_cons_self
      have hT : TermOK k t := hT0.mono (by omega)
      have hTk : t.beta.length + 1 ≤ k := by have := hT0.1; omega
      have hL' : ∀ s ∈ L, TermOK m s := fun s hs => hL s (List.mem_cons_of_mem _ hs)
      have hLk' : ∀ s ∈ L, TermOK k s := fun s hs => (hL' s hs).mono (by omega)
      have hd_t := extHasWeakDerivOn_weakEval Φ hΦ hΦsymm hC hCtop hfinT hp1 hp hgLp hcoh
        hM0 hMop0 hM hMop hT hTk i
      have hd_L := ih hL'
      have hdet := ext_hasFDerivAt_symm_of_contDiffOn Φ hΦsymm
      have hqmp := ext_quasiMeasurePreserving_chart Φ hdet
      have hLI1 : LocallyIntegrableOn (fun x => weakEval g Φ t x) Φ.source :=
        ext_locallyIntegrableOn_of_memLp
          (memLp_weakEval Φ hΦ hqmp hdet hC hCtop hp0 hp hgLp hM0 hM hT) hp1
      have hLI2 : LocallyIntegrableOn (fun x => (L.map (fun t => weakEval g Φ t x)).sum)
          Φ.source :=
        ext_locallyIntegrableOn_of_memLp
          (memLp_weakEval_sum Φ hΦ hqmp hdet hC hCtop hp0 hp hgLp hM0 hM L hLk') hp1
      have hmem_deriv_t : MemLp (fun x =>
          ((CompTermK.deriv t i).map (fun s => weakEval g Φ s x)).sum) p
          (volume.restrict Φ.source) :=
        memLp_weakEval_sum Φ hΦ hqmp hdet hC hCtop hp0 hp hgLp hM0 hM
          (CompTermK.deriv t i) (fun s hs => (deriv_termOK hT0 i s hs).mono hmk)
      have hmem_deriv_L : MemLp (fun x =>
          ((L.flatMap (fun t => CompTermK.deriv t i)).map
            (fun s => weakEval g Φ s x)).sum) p (volume.restrict Φ.source) :=
        memLp_weakEval_sum Φ hΦ hqmp hdet hC hCtop hp0 hp hgLp hM0 hM
          (L.flatMap (fun t => CompTermK.deriv t i)) (by
            intro s hs
            rw [List.mem_flatMap] at hs
            obtain ⟨t', ht', hst⟩ := hs
            exact (deriv_termOK (hL' t' ht') i s hst).mono hmk)
      have hsum := extHasWeakDerivOn.add hLI1 hLI2
        (ext_locallyIntegrableOn_of_memLp hmem_deriv_t hp1)
        (ext_locallyIntegrableOn_of_memLp hmem_deriv_L hp1) hd_t hd_L
      refine extHasWeakDerivOn.congr (Filter.Eventually.of_forall (fun x => ?_))
        (Filter.Eventually.of_forall (fun x => ?_)) hsum
      · simp only [Pi.add_apply, List.map_cons, List.sum_cons]
      · simp only [Pi.add_apply, List.flatMap_cons, List.map_append, List.sum_append]

/-! ### 6.6 多指标：W^{k,p} 函数的复合 -/

/-- **弱导数代表的一致性**：D^γ(D^β u) = D^{γ++β} u（在 γ ++ β 不超过 k 阶时）。 -/
theorem wkpRep_chain {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u) (β : MultiIndex n) :
    ∀ γ : MultiIndex n, (γ ++ β).length ≤ k →
      HasWeakDerivMulti (wkpRep hu β) γ (wkpRep hu (γ ++ β)) := by
  intro γ
  induction γ with
  | nil =>
      intro _
      simpa using hasWeakDerivMulti_nil (wkpRep hu β)
  | cons a γ ih =>
      intro h
      have h1 : (γ ++ β).length ≤ k := by
        simp only [List.cons_append, List.length_cons] at h; omega
      obtain ⟨h', hh', hder⟩ := (wkpRep_spec hu h).1
      have hae : h' =ᵐ[volume] wkpRep hu (γ ++ β) :=
        HasWeakDerivMulti.ae_eq hh' (wkpRep_spec hu h1).1
      exact ⟨wkpRep hu (γ ++ β), ih h1,
        hder.congr hae (Filter.EventuallyEq.rfl)⟩

/-- **候选弱导数的多指标链**：`D^α(u∘Φ)` 的弱导数由 `compWkpJet` 给出。 -/
theorem extHasWeakDerivMultiOn_compWkp
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) (⇑Φ))
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Φ.target u)
    {M Mop : ℝ} (hM0 : 0 ≤ M) (hMop0 : 0 ≤ Mop)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    (hMop : ∀ x ∈ Φ.source, ∀ j : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single j 1)‖ ≤ Mop) :
    ∀ α : MultiIndex n, α.length ≤ k →
      extHasWeakDerivMultiOn (fun x => u (Φ x)) α (compWkpJet (wkpRep hu) Φ α) Φ.source := by
  intro α
  induction α with
  | nil =>
      intro _
      funext x
      have hnil : wkpRep hu ([] : MultiIndex n) = u :=
        (wkpRep_spec hu (l := []) (by simp)).1
      simp [compWkpJet, CompTermK.iterTerm, weakEval, hnil]
  | cons i is ih =>
      intro hk
      have his : is.length ≤ k := by
        simp only [List.length_cons] at hk; omega
      have hstep := extHasWeakDerivOn_compWkpJet_step Φ hΦ hΦsymm hC hCtop hfinT hp1 hp
        (k := k) (m := is.length) (g := wkpRep hu)
        (fun β hβ => (wkpRep_spec hu hβ).2)
        (fun β hβ l => wkpRep_chain hu β [l] (by simpa using hβ))
        hM0 hMop0 hM hMop (CompTermK.iterTerm is)
        (fun t ht => iterTerm_termOK ht) (by simp only [List.length_cons] at hk; omega) i
      exact ⟨compWkpJet (wkpRep hu) Φ is, ih his, hstep⟩

/-- **`proposition:ch05-复合Wkp`（一般 `k`）**：
设 `Φ : W → B` 是 `C^∞` 微分同胚（`W = Φ.source`、`B = Φ.target`），`1 ≤ p < ∞`，
`u ∈ W^{k,p}(B)`。则 `u∘Φ ∈ W^{k,p}(W)`，且对每个 `|α| ≤ k`，
`D^α(u∘Φ)` 是弱导数，公式由笔记 `(eq:ch05-复合显式)` 的右端给出
（`D^β u` 取 `u` 的弱导数代表，`Φ` 的导数取经典导数），即 `compWkpJet`。

结论用局部载体 `extMemWkpOnLoc`（与 `CompositionWkp.lean` 的 `k = 1` 版本一致）。

⚠ 与笔记不一致（陈述层）：笔记只假设 `Φ`、`Φ^{-1}` 是 `C^k` 微分同胚；
这里按库中 `MemWkpOn.comp_two_of_contDiff` 的既有约定取 `Φ` 整体 `C^∞`，
并额外假设了 `DΦ` 的算子范数界 `Mop`（笔记的 `M` 只给分量界，
算子范数界由它加常数可得；为了少一处换元估计此处显式列出）。 -/
theorem extMemWkpOnLoc.comp_of_memWkp
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) (⇑Φ))
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Φ.target u)
    {M Mop : ℝ} (hM0 : 0 ≤ M) (hMop0 : 0 ≤ Mop)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    (hMop : ∀ x ∈ Φ.source, ∀ j : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single j 1)‖ ≤ Mop) :
    extMemWkpOnLoc p k Φ.source (fun x => u (Φ x)) := by
  classical
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  have hdet := ext_hasFDerivAt_symm_of_contDiffOn Φ hΦsymm
  have hqmp := ext_quasiMeasurePreserving_chart Φ hdet
  intro α hα
  exact ⟨compWkpJet (wkpRep hu) Φ α,
    extHasWeakDerivMultiOn_compWkp Φ hΦ hΦsymm hC hCtop hfinT hp1 hp hu hM0 hMop0 hM hMop
      α hα,
    memLp_compWkpJet Φ hΦ hqmp hdet hC hCtop hp0 hp (fun β hβ => (wkpRep_spec hu hβ).2)
      hM0 hM hα⟩

end LeanProject.PDE
