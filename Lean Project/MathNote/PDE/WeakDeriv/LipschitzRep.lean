import MathNote.PDE.WeakDeriv.WeakDerivOn
import MathNote.PDE.Approximation.Approximation
import MathNote.PDE.Tools.Mollifier

/-!
# 本质有界的弱导数 ⟹ Lipschitz 代表元

## 本文件要证的东西

笔记 `Chapter-05/section-04.tex` 的三条定理

* `\label{corollary:ch05-Lipschitz-W1infty}`（`Lipschitz ⟹ W^{1,\infty}` 与范数估计），
* `\label{corollary:ch05-Wkinfty代表元}`（`W^{k,\infty} ↔ C^{k-1,1}` 代表元），
* `\label{theorem:ch05-W1infty刻画}`（`W^{1,\infty}(U) = C^{0,1}(\overline U)` 与范数等价）

缺的都是同一个方向：**弱导数本质有界 ⟹ 存在 Lipschitz 代表元**。本文件证明这一条。

## 用的是哪一层弱导数

笔记的 `W^{1,\infty}_{\mathrm{loc}}(U)` 指**开集 `U` 上**的弱导数（分部积分只对支集落在
`U` 内的试验函数要求）。本库对应的是 `WeakDeriv/WeakDerivOn.lean` 中的
`extMemWkpOnLoc` / `extHasWeakDerivOn`，**不是** `MemWkpOn`：后者的弱导数是对全空间
`C_c^\infty(\mathbb{R}^n)` 的恒等式，比笔记强得多（`Extension.lean` 已记录由此产生的
反例：零延拓型间断函数不满足全局恒等式）。因此**本文件的陈述一律用局部层
`extMemWkpOnLoc`**，与笔记的 `W^{k,\infty}_{\mathrm{loc}}(U)` 一致。

## 证明路线（Evans 5.8 定理 4 的 `⟹` 方向）

1. **截断到全局**。取光滑 `θ`，`θ = 1` 于 `closure W` 的邻域、`tsupport θ ⊆ U`
   （`exists_smoothPartitionOfUnity_compact`）。则 `w = θ·u` 有**全空间**弱导数
   `Gᵢ = θ·gᵢ + (∂ᵢθ)·u`（`extHasWeakDerivOn.hasWeakDeriv_mul`），且在 `W` 上 `Gᵢ = gᵢ`。
2. **磨光**。`w^ε = η_ε * w` 光滑，且 `∂ᵢ w^ε = η_ε * Gᵢ`
   （`approx_iterDeriv_mollify_single`）。由 `∫⁻ η_ε(x-y) = 1` 与 `‖Gᵢ‖ ≤ Lᵢ` a.e.
   得：只要 `2ε` 球落在 `W` 内，就有 `‖∂ᵢ w^ε‖ ≤ Lᵢ`（逐点）。
3. **加权中值不等式**。`w^ε` 在凸集上满足
   `|w^ε(y) - w^ε(x)| ≤ ∑ᵢ Lᵢ |yᵢ - xᵢ|`（`lipRep_abs_sub_le_sum`）。
4. **侵蚀集与取极限**。令 `W_m = {x | closedBall x (1/m) ⊆ W}`（凸开、递增、
   `⋃_m W_m = W`），`ε_j` 为 `1/(4(j+1))`。在 `W_m` 上对 `j ≥ m` 有上一条估计；
   令 `j → ∞`（磨光 a.e. 收敛，`diffQuot_mollify_ae_tendsto`）得 `w` 在 `W_m` 上
   a.e. 满足同一估计，从而在 `W` 上 a.e. 成立。
5. **补值**。令 `Good = {x | ∀ᵐ y, |w x - w y| ≤ ∑ᵢ Lᵢ|yᵢ-xᵢ|}`（`W` 中的全测集），
   `w|_Good` 是 `∑ᵢ Lᵢ`-Lipschitz 的，用 `LipschitzOnWith.extend_real` 延拓到全空间，
   即得 Lipschitz 代表元 `ṽ`，且 `ṽ =ᵐ u` 于 `W`。

## 与 LaTeX 的差别（如实记录）

* 常数用**坐标加权**形式 `∑ᵢ ‖Dᵢu‖_{L^∞(W)}·|yᵢ-xᵢ|`，它强于
  `(∑ᵢ ‖Dᵢu‖_{L^∞(W)})·|y-x|`，与笔记 `\eqref{eq:磨光导数一致界}` 的
  `‖Df‖_{L^∞}` 估计一致。
* 笔记 (2) 取 `B ⊂⊂ W ⊂⊂ U` 并把 Lipschitz 常数控制为 `‖Df‖_{L^∞(W)}`；本文件给出
  常数取在 `W` 自身的版本，因为侵蚀集 `W_m ↑ W` 使本质上确界可归到 `W` 上。

## 本文件完成的内容

* `lipRep_sum_single`：标准基展开、方向导数的坐标展开
* `lipRep_abs_sub_le_sum`：凸集上的**加权中值不等式**
* `lipRep_convex_erosion`：凸集的「内缩」仍凸
* `lipRep_lintegral_molKernel_sub`：磨光核的总质量为 1
* `lipRep_mollify_coord_le`：磨光的坐标方向导数被 L 控制
* `ext_exists_lipschitz_rep_of_convex`：**核心引理**，凸 W ⊂⊂ U 上存在 Lipschitz 代表元
* `lipRep_ae_le_toReal_eLpNorm_top`：L^∞ 成员给出点态 a.e. 界
* `extMemWkpOnLoc_exists_lipschitz_rep`：核心引理的局部层形式，常数为各阶导数在 W 上的 L^∞ 范数之和

## 尚未完成（精确剩余）

1. **整体拼接**：对一般开集 `U`（不必凸、`closure U`不必紧），本文件只给出
   「每个凸 `W ⊂⊂ U` 各有一个 Lipschitz 代表元」；要得到**同一个**在 `U` 上局部
   Lipschitz 的 `ṽ`，需把可数个这样的 `v_m` 在重叠处拼接（两个连续函数在开集上
   a.e. 相等则处处相等）。所需的额外砖块只是这一条与可数凸开穷竭
   （`{x | closedBall x (1/m) ⊆ U} ∩ ball 0 m` 已是 `ℕ` 索引的凸开穷竭）。
2. **多指标版本**（`\label{corollary:ch05-Wkinfty代表元}`）：`k ≥ 2` 时需对每个
   `|β| ≤ k-1` 用一阶结果并证明这些代表元来自同一个 `C^{k-1,1}` 函数。
3. **局部层的 `⟸`**：由「u 局部 Lipschitz」推 `extMemWkpOnLoc ⊤ 1 U u` 并给出
   `‖Dᵢu‖_{L^∞(W)} ≤ Lip(u|_W)`；`U` 有界时这由 `Extension.lean` 的
   `W1infty_iff_lipschitz_norm`（全局层）加 `extMemWkpOnLoc.of_memWkpOn` 覆盖，
   局部层则需要 `extHasWeakDerivOn` 的「只在 U 上 a.e. 相等」的同余。

-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 标准基展开与加权中值不等式 -/

/-- **沿标准正交基展开**：`x = ∑ i, x i • eᵢ`，其中 `eᵢ = EuclideanSpace.single i 1`。 -/
theorem lipRep_sum_single (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i, x i • EuclideanSpace.single i 1 = x := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x]
  exact Finset.sum_congr rfl fun i _ => by
    rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]

/-- **方向导数按坐标展开**：`(fderiv f z) v = ∑ i, v i * (∂ᵢ f z)`。 -/
theorem lipRep_fderiv_apply_eq_sum {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (z v : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ f z) v = ∑ i, v i * (fderiv ℝ f z) (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← lipRep_sum_single v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

/-- **加权中值不等式**：设 `s` 凸、`f` 在 `s` 上可微，且每个坐标方向导数在 `s` 上
被 `L i` 控制，则对 `x, y ∈ s` 有

`|f y - f x| ≤ ∑ i, L i * |y i - x i|`。

证明：沿线段 `γ t = x + t(y-x)`（`t ∈ [0,1]`，`γ t ∈ s` 由凸性）用一元中值不等式
`norm_image_sub_le_of_norm_deriv_le_segment_01'`；线段上的导数由链式法则给出
`(fderiv f (γ t)) (y - x)`，再用 `lipRep_fderiv_apply_eq_sum` 展开成坐标和。 -/
theorem lipRep_abs_sub_le_sum {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, DifferentiableAt ℝ f z) {L : Fin n → ℝ}
    (hL : ∀ z ∈ s, ∀ i, ‖(fderiv ℝ f z) (EuclideanSpace.single i 1)‖ ≤ L i)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x‖ ≤ ∑ i, L i * |y i - x i| := by
  classical
  set h : EuclideanSpace ℝ (Fin n) := y - x with hh
  set g : ℝ → ℝ := fun t => f (x + t • h) with hgdef
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ s := by
    intro t ht
    have h1 : 0 ≤ 1 - t := by linarith [ht.2]
    have h2 : 0 ≤ t := ht.1
    have h3 : (1 - t) + t = 1 := by ring
    have hcon : (1 - t) • x + t • y ∈ s := hs hx hy (a := 1 - t) (b := t) h1 h2 h3
    have heq : (1 - t) • x + t • y = x + t • h := by rw [hh]; module
    rwa [heq] at hcon
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g ((fderiv ℝ f (x + t • h)) h) (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => x + s • h) h t := by
      have hbase : HasDerivAt (fun s : ℝ => s • h) ((1 : ℝ) • h) t :=
        (hasDerivAt_id (x := t) (𝕜 := ℝ)).smul_const h
      simpa using hbase.const_add x
    have h2 : HasFDerivAt f (fderiv ℝ f (x + t • h)) (x + t • h) :=
      (hf _ (hseg t ht)).hasFDerivAt
    exact (h2.comp_hasDerivAt t h1).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖(fderiv ℝ f (x + t • h)) h‖ ≤ ∑ i, L i * |y i - x i| := by
    intro t ht
    have hts : x + t • h ∈ s := hseg t (Set.Ico_subset_Icc_self ht)
    rw [lipRep_fderiv_apply_eq_sum]
    calc ‖∑ i, h i * (fderiv ℝ f (x + t • h)) (EuclideanSpace.single i 1)‖
        ≤ ∑ i, ‖h i * (fderiv ℝ f (x + t • h)) (EuclideanSpace.single i 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i, L i * |y i - x i| := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi : h i = y i - x i := by
            simp only [hh, WithLp.ofLp_sub, Pi.sub_apply]
          rw [norm_mul, Real.norm_eq_abs, hi]
          calc |y i - x i| * ‖(fderiv ℝ f (x + t • h)) (EuclideanSpace.single i 1)‖
              ≤ |y i - x i| * L i :=
                mul_le_mul_of_nonneg_left (hL _ hts i) (abs_nonneg _)
            _ = L i * |y i - x i| := mul_comm _ _
  have hmain := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  simpa [hgdef, hh, add_sub_cancel] using hmain

/-! ## 2. 磨光的坐标方向导数界 -/

/-- **磨光核的 `∫⁻` 质量为 1**：`∫⁻ y, ofReal(η_ε(x - y)) = 1`。 -/
theorem lipRep_lintegral_molKernel_sub (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ}
    (hε : 0 < ε) :
    ∫⁻ y, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) = 1 := by
  rw [lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (molKernel (n := n) ε hε z)) x,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_molKernel (n := n) ε hε)
      (Eventually.of_forall (molKernel_nonneg ε hε)),
    integral_molKernel]
  simp

/-- **磨光的坐标方向导数被 `L` 控制**：设 `g` 是 `w` 沿 `i` 的（全局）弱导数，
`‖g‖ ≤ L` 于 `W` 上 a.e.，且 `2ε` 球落在 `W` 内，则 `‖∂ᵢ (η_ε * w)(x)‖ ≤ L`。

证明：`∂ᵢ w^ε = η_ε * g`（`approx_iterDeriv_mollify_single`）；
`‖∫ η_ε(x-y) g y‖ ≤ ∫⁻ η_ε(x-y)‖g y‖ₑ ≤ ∫⁻ η_ε(x-y)·ofReal L = ofReal L`。
第一个不等号是 `eNorm_integral_le_lintegral_eNorm`，第二个用 `lintegral_mono_ae`，
都不需要任何可积性假设。 -/
theorem lipRep_mollify_coord_le {w g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv w g i) {ε L : ℝ} (hε : 0 < ε) (hL0 : 0 ≤ L)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWm : MeasurableSet W)
    (hW : ∀ᵐ y ∂(volume.restrict W), ‖g y‖ ≤ L)
    {x : EuclideanSpace ℝ (Fin n)} (hball : Metric.closedBall x (2 * ε) ⊆ W) :
    ‖(fderiv ℝ (mollify (n := n) ε hε w) x) (EuclideanSpace.single i 1)‖ ≤ L := by
  have hiter : iterDeriv (mollify (n := n) ε hε w) [i] = mollify (n := n) ε hε g :=
    approx_iterDeriv_mollify_single (n := n) h ε hε
  have hval : (fderiv ℝ (mollify (n := n) ε hε w) x) (EuclideanSpace.single i 1)
      = mollify (n := n) ε hε g x := by
    have hx := congrFun hiter x
    rw [iterDeriv_cons, iterDeriv_nil] at hx
    exact hx
  rw [hval]
  -- a.e. 逐点界 `η_ε(x-y)·‖g y‖ₑ ≤ η_ε(x-y)·ofReal L`
  have hae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) * ‖g y‖ₑ
        ≤ ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) * ENNReal.ofReal L := by
    have h1 : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), y ∈ W → ‖g y‖ ≤ L :=
      (ae_restrict_iff' hWm).mp hW
    filter_upwards [h1] with y hy
    by_cases hk : molKernel (n := n) ε hε (x - y) = 0
    · rw [hk, ENNReal.ofReal_zero, zero_mul, zero_mul]
    · have hyW : y ∈ W := by
        by_contra hcon
        refine hk (molKernel_eq_zero_of_le_dist (n := n) ε hε ?_)
        by_contra hlt
        push Not at hlt
        refine hcon (hball ?_)
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
        exact le_of_lt hlt
      have hgle : ‖g y‖ ≤ L := hy hyW
      rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs,
        ← ENNReal.ofReal_mul (molKernel_nonneg ε hε (x - y)),
        ← ENNReal.ofReal_mul (molKernel_nonneg ε hε (x - y))]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hgle (molKernel_nonneg ε hε (x - y)))
  -- 主链
  have hstep1 : ‖mollify (n := n) ε hε g x‖ₑ
      ≤ ∫⁻ y, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) * ‖g y‖ₑ := by
    have hmain := eNorm_integral_le_lintegral_eNorm
      (fun y : EuclideanSpace ℝ (Fin n) => molKernel (n := n) ε hε (x - y) * g y)
      (μ := volume)
    simp only [mollify]
    refine hmain.trans_eq ?_
    refine lintegral_congr fun y => ?_
    rw [eNorm_mul, Real.eNorm_eq_ofReal (molKernel_nonneg ε hε (x - y)),
      Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
  have hstep2 : (∫⁻ y, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) * ‖g y‖ₑ)
      ≤ ∫⁻ y, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) * ENNReal.ofReal L :=
    lintegral_mono_ae hae
  have hstep3 : (∫⁻ y, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) * ENNReal.ofReal L)
      = ENNReal.ofReal L := by
    rw [lintegral_mul_const' (ENNReal.ofReal L)
      (fun y => ENNReal.ofReal (molKernel (n := n) ε hε (x - y))) ENNReal.ofReal_ne_top,
      lipRep_lintegral_molKernel_sub (n := n) x hε, one_mul]
  have hfin : ‖mollify (n := n) ε hε g x‖ₑ ≤ ENNReal.ofReal L :=
    hstep1.trans (hstep2.trans hstep3.le)
  rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs] at hfin
  have hfin' : ‖mollify (n := n) ε hε g x‖ ≤ (ENNReal.ofReal L).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp hfin
  rwa [ENNReal.toReal_ofReal hL0] at hfin'

/-! ## 3. 凸集的内缩仍凸 -/

/-- **凸集的内缩仍凸**：若 W 凸，则 {x `| closedBall x r ⊆ W`} 凸。

证明：设 x, y 在内缩集中、, b ≥ 0、 + b = 1，z ∈ closedBall (a•x + b•y) r。
令 d := z - (a•x + b•y)，则 ‖d‖ ≤ r，故 x + d, y + d ∈ W（内缩性），
而 z = a•(x+d) + b•(y+d)，由 W 的凸性得 z ∈ W。 -/
theorem lipRep_convex_erosion {W : Set (EuclideanSpace ℝ (Fin n))} (hWc : Convex ℝ W)
    (r : ℝ) : Convex ℝ {x | Metric.closedBall x r ⊆ W} := by
  intro x hx y hy a b ha hb hab z hz
  set d : EuclideanSpace ℝ (Fin n) := z - (a • x + b • y) with hd
  have hdr : ‖d‖ ≤ r := by
    rw [hd, ← dist_eq_norm]
    exact hz
  have hxd : x + d ∈ W := by
    refine hx ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hdr
  have hyd : y + d ∈ W := by
    refine hy ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hdr
  have hcomb : a • (x + d) + b • (y + d) ∈ W := hWc hxd hyd ha hb hab
  have hzeq : a • (x + d) + b • (y + d) = z := by
    have h1 : a • (x + d) + b • (y + d) = (a • x + b • y) + (a + b) • d := by
      rw [smul_add, smul_add, add_smul]
      abel
    rw [h1, hab, one_smul, hd, add_sub_cancel]
  rw [← hzeq]
  exact hcomb

/-! ## 4. 核心引理：凸紧包含集上的 Lipschitz 代表元 -/

set_option maxHeartbeats 4000000 in
/-- **核心引理（局部弱导数版）**：设 U 开，W 是 U 内的凸开集且 closure W 紧、
closure W ⊆ U。设 u 在 U 上有局部弱导数 gᵢ，且 ‖gᵢ‖ ≤ Lᵢ 于 W 上 a.e.。
则存在 ṽ : ℝⁿ → ℝ 使

* ṽ 是 ∑ᵢ Lᵢ-Lipschitz 的（因此 ṽ|_W 是 Lipschitz 的），
* ṽ =ᵐ u 于 W。

特别地 Lip(ṽ|_W) ≤ ∑ᵢ ‖Dᵢu‖_{L^∞(W)}（取 Lᵢ = ‖Dᵢu‖_{L^∞(W)}）。

对应笔记 \label{corollary:ch05-Lipschitz-W1infty} 与
\label{theorem:ch05-W1infty刻画} 的 (⟹) 方向（弱导数本质有界 ⟹ Lipschitz 代表元），
以及 \label{corollary:ch05-Wkinfty代表元} 中 k = 1 的情形。 -/
theorem ext_exists_lipschitz_rep_of_convex {U W : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hWo : IsOpen W) (hWc : Convex ℝ W) (hWk : IsCompact (closure W))
    (hWU : closure W ⊆ U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {L : Fin n → ℝ≥0}
    (huLI : LocallyIntegrableOn u U) (hgLI : ∀ i, LocallyIntegrableOn (g i) U)
    (hw : ∀ i, extHasWeakDerivOn u (g i) U i)
    (hL : ∀ i, ∀ᵐ x ∂(volume.restrict W), ‖g i x‖ ≤ (L i : ℝ)) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      LipschitzWith (∑ i, L i) v ∧ v =ᵐ[volume.restrict W] u := by
  classical
  -- (1) 截断函数
  obtain ⟨V, hVo, hWV, -, θ, hθcd, -, hθts, -, -, hθV⟩ :=
    exists_smoothPartitionOfUnity_compact hUo hWk hWU
  -- (2) w = θ·u 及其全局弱导数
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun x => θ x * u x with hwdef
  set G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i x => θ x * g i x + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u x with hGdef
  have hHG : ∀ i, HasWeakDeriv w (G i) i := fun i =>
    extHasWeakDerivOn.hasWeakDeriv_mul hUo huLI (hgLI i) (hw i) hθcd hθts
  have hwLI : LocallyIntegrable w volume :=
    ext_locallyIntegrable_mul_of_locallyIntegrableOn huLI hθcd hθts
  -- 在 W 上 Gᵢ = gᵢ
  have hGeq : ∀ i, ∀ x ∈ W, G i x = g i x := by
    intro i x hxW
    have hxV : x ∈ V := hWV (subset_closure hxW)
    have hθx : θ x = 1 := hθV x hxV
    have hdθ : (fderiv ℝ θ x) (EuclideanSpace.single i 1) = 0 := by
      have hev : θ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
        filter_upwards [hVo.mem_nhds hxV] with y hy using hθV y hy
      rw [Filter.EventuallyEq.fderiv_eq hev]
      simp
    simp only [hGdef, hθx, hdθ, one_mul, zero_mul, add_zero]
  have hGL : ∀ i, ∀ᵐ x ∂(volume.restrict W), ‖G i x‖ ≤ (L i : ℝ) := by
    intro i
    filter_upwards [hL i, ae_restrict_mem hWo.measurableSet] with x hx hxW
    rwa [hGeq i x hxW]
  -- (3) closure W 的 δ-邻域落在 V 内
  obtain ⟨δ, hδ0, hδV⟩ := hWk.exists_cthickening_subset_open hVo hWV
  -- (4) 侵蚀集与磨光尺度
  set Wm : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun m => {x | Metric.closedBall x (((m : ℝ) + 1)⁻¹) ⊆ W} with hWmdef
  have hWmc : ∀ m, Convex ℝ (Wm m) := fun m => lipRep_convex_erosion hWc _
  have hWmmono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → Wm m₁ ⊆ Wm m₂ := by
    intro m₁ m₂ hle x hx
    refine subset_trans (Metric.closedBall_subset_closedBall ?_) hx
    have h1 : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
    have h2 : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) + 1 := by
      have : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hle
      linarith
    exact inv_anti₀ h1 h2
  have hWcover : ∀ x ∈ W, ∃ m : ℕ, x ∈ Wm m := by
    intro x hx
    obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp hWo x hx
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 / r < (m : ℝ) + 1 := by
      obtain ⟨k, hk⟩ := exists_nat_gt r⁻¹
      exact ⟨k, by rw [one_div]; linarith⟩
    have hlt : ((m : ℝ) + 1)⁻¹ < r := by
      have h1 : (0 : ℝ) < r := hr0
      have h2 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [inv_eq_one_div]
      exact (one_div_lt (by positivity) hr0).mpr hm
    exact ⟨m, subset_trans (Metric.closedBall_subset_ball hlt) hr⟩
  set ε : ℕ → ℝ := fun j => 1 / (4 * ((j : ℝ) + 1)) with hεdef
  have hεval : ∀ j, ε j = 1 / (4 * ((j : ℝ) + 1)) := fun j => by rw [hεdef]
  have hεpos : ∀ j, 0 < ε j := by
    intro j
    rw [hεval j]
    positivity
  have hε0 : Tendsto ε atTop (nhds 0) := by
    have hbase : Tendsto (fun j : ℕ => (1 : ℝ) / (4 * ((j : ℝ) + 1))) atTop (nhds 0) := by
      have h1 : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := h1.const_mul (1 / 4)
      have h3 : (1 / 4 : ℝ) * 0 = 0 := by norm_num
      rw [h3] at h2
      refine h2.congr fun j => ?_
      have hb : ((j : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    exact hbase.congr fun j => by rw [hεval j]
  -- (5) 每个 Wm m 上的逐点加权界（磨光后）
  have hkey : ∀ (m j : ℕ), m ≤ j → ∀ x ∈ Wm m, ∀ y ∈ Wm m,
      ‖mollify (n := n) (ε j) (hεpos j) w x - mollify (n := n) (ε j) (hεpos j) w y‖
        ≤ ∑ i, (L i : ℝ) * |y i - x i| := by
    intro m j hmj x hx y hy
    have hcont : ContDiff ℝ (↑(⊤ : ℕ∞)) (mollify (n := n) (ε j) (hεpos j) w) :=
      mollify_contDiff hwLI (ε j) (hεpos j)
    have hdiff : ∀ z ∈ Wm m,
        DifferentiableAt ℝ (mollify (n := n) (ε j) (hεpos j) w) z :=
      fun z _ => (hcont.differentiable (by simp)).differentiableAt
    have hcoord : ∀ z ∈ Wm m, ∀ i : Fin n,
        ‖(fderiv ℝ (mollify (n := n) (ε j) (hεpos j) w) z) (EuclideanSpace.single i 1)‖
          ≤ (L i : ℝ) := by
      intro z hz i
      refine lipRep_mollify_coord_le (n := n) (hHG i) (hεpos j) (L i).2
        hWo.measurableSet (hGL i) ?_
      refine subset_trans (Metric.closedBall_subset_closedBall ?_) hz
      have h2 : (m : ℝ) + 1 ≤ 2 * ((j : ℝ) + 1) := by
        have hle : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hmj
        linarith
      rw [hεval j, show 2 * (1 / (4 * ((j : ℝ) + 1))) = 1 / (2 * ((j : ℝ) + 1)) by
        field_simp
        norm_num]
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h2
    have hmain := lipRep_abs_sub_le_sum (f := mollify (n := n) (ε j) (hεpos j) w)
      (L := fun i => (L i : ℝ)) (s := Wm m) (hWmc m) hdiff hcoord hx hy
    simpa only [norm_sub_rev] using hmain
  -- (6) a.e. 逐对加权界
  have hconv : ∀ᵐ x ∂(volume.restrict W),
      Tendsto (fun j => mollify (n := n) (ε j) (hεpos j) w x) atTop (nhds (w x)) :=
    ae_mono Measure.restrict_le_self (diffQuot_mollify_ae_tendsto hwLI hεpos hε0)
  have hpair : ∀ᵐ x ∂(volume.restrict W), ∀ᵐ y ∂(volume.restrict W),
      ‖w x - w y‖ ≤ ∑ i, (L i : ℝ) * |y i - x i| := by
    filter_upwards [hconv, ae_restrict_mem hWo.measurableSet] with x hx hxW
    filter_upwards [hconv, ae_restrict_mem hWo.measurableSet] with y hy hyW
    obtain ⟨mx, hmx⟩ := hWcover x hxW
    obtain ⟨my, hmy⟩ := hWcover y hyW
    refine le_of_tendsto (((hx.sub hy)).norm) ?_
    refine eventually_atTop.mpr ⟨max mx my, fun j hj => ?_⟩
    exact hkey (max mx my) j hj x (hWmmono (le_max_left _ _) hmx)
      y (hWmmono (le_max_right _ _) hmy)
  -- (7) 良集与逐点加权界
  set Good : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | x ∈ W ∧ ∀ᵐ y ∂(volume.restrict W), ‖w x - w y‖ ≤ ∑ i, (L i : ℝ) * |y i - x i|}
    with hGooddef
  have hGoodae : ∀ᵐ x ∂(volume.restrict W), x ∈ Good := by
    filter_upwards [hpair, ae_restrict_mem hWo.measurableSet] with x hx hxW
    exact ⟨hxW, hx⟩
  have hLipG : ∀ x ∈ Good, ∀ y ∈ Good, ‖w x - w y‖ ≤ ∑ i, (L i : ℝ) * |y i - x i| := by
    intro x hxG y hyG
    obtain ⟨hxW, hxn⟩ := hxG
    obtain ⟨hyW, hyn⟩ := hyG
    by_contra hcon
    push Not at hcon
    set d1 : EuclideanSpace ℝ (Fin n) → ℝ := fun z => ∑ i, (L i : ℝ) * |z i - x i| with hd1
    set d2 : EuclideanSpace ℝ (Fin n) → ℝ := fun z => ∑ i, (L i : ℝ) * |z i - y i| with hd2
    have hd1c : Continuous d1 := by
      rw [hd1]
      fun_prop
    have hd2c : Continuous d2 := by
      rw [hd2]
      fun_prop
    have hval : d1 y + d2 y = ∑ i, (L i : ℝ) * |y i - x i| := by
      have h0 : d2 y = 0 := by
        rw [hd2]
        simp
      rw [h0, add_zero, hd1]
    have hT : d1 y + d2 y < ‖w x - w y‖ := by rw [hval]; exact hcon
    obtain ⟨r, hr0, hr⟩ : ∃ r > 0, ∀ z, ‖z - y‖ < r → d1 z + d2 z < ‖w x - w y‖ := by
      have hpos : 0 < ‖w x - w y‖ - (d1 y + d2 y) := by linarith
      have hc : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) => d1 z + d2 z) y :=
        (hd1c.add hd2c).continuousAt
      obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.mp hc (‖w x - w y‖ - (d1 y + d2 y)) hpos
      refine ⟨r, hr0, fun z hz => ?_⟩
      have h2 := hr (by simpa [dist_eq_norm] using hz)
      rw [Real.dist_eq] at h2
      have := abs_lt.mp h2
      linarith [this.2]
    obtain ⟨rW, hrW0, hrW⟩ := Metric.isOpen_iff.mp hWo y hyW
    set ρ : ℝ := min r rW with hρdef
    have hρ0 : 0 < ρ := lt_min hr0 hrW0
    have hsub : Metric.ball y ρ ⊆ {z | d1 z < ‖w x - w z‖} ∪ {z | d2 z < ‖w y - w z‖} := by
      intro z hz
      have hz' : ‖z - y‖ < ρ := hz
      have h1 : ‖z - y‖ < r := lt_of_lt_of_le hz' (min_le_left _ _)
      have h2 : d1 z + d2 z < ‖w x - w y‖ := hr z h1
      by_cases hle : ‖w x - w z‖ ≤ d1 z
      · right
        by_contra hcon2
        have hcon2' : ‖w y - w z‖ ≤ d2 z := not_lt.mp hcon2
        have h3 : ‖w x - w y‖ ≤ d1 z + d2 z := by
          calc ‖w x - w y‖ = ‖(w x - w z) + (w z - w y)‖ := by ring_nf
            _ ≤ ‖w x - w z‖ + ‖w z - w y‖ := norm_add_le _ _
            _ = ‖w x - w z‖ + ‖w y - w z‖ := by rw [norm_sub_rev (w z) (w y)]
            _ ≤ d1 z + d2 z := by linarith
        linarith
      · left; exact not_le.mp hle
    have hNx : (volume.restrict W) {z | d1 z < ‖w x - w z‖} = 0 := by
      have := ae_iff.mp hxn
      simpa only [hd1, not_le] using this
    have hNy : (volume.restrict W) {z | d2 z < ‖w y - w z‖} = 0 := by
      have := ae_iff.mp hyn
      simpa only [hd2, not_le] using this
    have hnull : (volume.restrict W) (Metric.ball y ρ) = 0 := by
      refine le_antisymm ?_ bot_le
      calc (volume.restrict W) (Metric.ball y ρ)
          ≤ (volume.restrict W) ({z | d1 z < ‖w x - w z‖} ∪ {z | d2 z < ‖w y - w z‖}) :=
            measure_mono hsub
        _ ≤ (volume.restrict W) {z | d1 z < ‖w x - w z‖}
              + (volume.restrict W) {z | d2 z < ‖w y - w z‖} := measure_union_le _ _
        _ = 0 := by rw [hNx, hNy, add_zero]
    have hballW : Metric.ball y ρ ⊆ W :=
      subset_trans (Metric.ball_subset_ball (min_le_right _ _)) hrW
    rw [Measure.restrict_apply' hWo.measurableSet, Set.inter_eq_self_of_subset_left hballW] at hnull
    have hpos : 0 < volume (Metric.ball y ρ) := Metric.measure_ball_pos (μ := volume) y hρ0
    exact absurd hnull (ne_of_gt hpos)
  -- (8) w 在良集上是 Lipschitz 的
  have hLipOn : LipschitzOnWith (∑ i, L i) w Good :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    have h1 := hLipG x hx y hy
    have h2 : ∑ i, (L i : ℝ) * |y i - x i| ≤ ((∑ i, L i : ℝ≥0) : ℝ) * ‖y - x‖ := by
      have hcoe : ((∑ i, L i : ℝ≥0) : ℝ) = ∑ i, (L i : ℝ) := by push_cast; ring
      rw [hcoe, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (L i).2
      have hc := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin n => ℝ) (y - x) i
      have hcoord : ((y - x) i : ℝ) = y i - x i := by
        show (y - x).ofLp i = y.ofLp i - x.ofLp i
        rw [WithLp.ofLp_sub, Pi.sub_apply]
      rw [← hcoord, ← Real.norm_eq_abs]
      exact hc
    calc dist (w x) (w y) = ‖w x - w y‖ := by
          rw [Real.dist_eq, Real.norm_eq_abs, abs_sub_comm]
      _ ≤ ∑ i, (L i : ℝ) * |y i - x i| := h1
      _ ≤ ((∑ i, L i : ℝ≥0) : ℝ) * ‖y - x‖ := h2
      _ = ((∑ i, L i : ℝ≥0) : ℝ) * dist x y := by rw [dist_eq_norm, norm_sub_rev]
  -- (9) 延拓并收尾
  obtain ⟨v, hvLip, hvEq⟩ := LipschitzOnWith.extend_real (f := w) hLipOn
  refine ⟨v, hvLip, ?_⟩
  rw [show v =ᵐ[volume.restrict W] u ↔
      (volume.restrict W) {x : EuclideanSpace ℝ (Fin n) | ¬ (v x = u x)} = 0 from
    MeasureTheory.ae_iff]
  have hsub : {x : EuclideanSpace ℝ (Fin n) | v x ≠ u x} ⊆ (W \ Good) ∪ Wᶜ := by
    intro x hx
    by_cases hxW : x ∈ W
    · left
      refine ⟨hxW, ?_⟩
      intro hxG
      refine hx ?_
      rw [← hvEq hxG]
      simp only [hwdef]
      rw [hθV x (hWV (subset_closure hxW)), one_mul]
    · exact Or.inr hxW
  refine le_antisymm ?_ bot_le
  calc (volume.restrict W) {x | v x ≠ u x}
      ≤ (volume.restrict W) ((W \ Good) ∪ Wᶜ) := measure_mono hsub
    _ ≤ (volume.restrict W) (W \ Good) + (volume.restrict W) Wᶜ := measure_union_le _ _
    _ = 0 := by
        have h0 : (volume.restrict W) Wᶜ = 0 := by
          rw [Measure.restrict_apply' hWo.measurableSet]
          simp
        have h1 : (volume.restrict W) (W \ Good) = 0 := by
          refine le_antisymm ?_ bot_le
          refine le_trans (measure_mono ?_) (le_of_eq (ae_iff.mp hGoodae))
          intro z hz
          exact hz.2
        rw [h0, h1, add_zero]


/-! ## 5. 与 extMemWkpOnLoc 的对接（本质有界常数取 L^∞(W) 范数） -/

/-- **L^∞ 成员给出点态 a.e. 界**：若  ∈ L^∞(μ)，则
‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal 对 μ-a.e. x 成立。 -/
theorem lipRep_ae_le_toReal_eLpNorm_top {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hf : MemLp f ⊤ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  have h1 : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ eLpNorm f ⊤ μ := by
    have h := eNorm_ae_le_eLpNormEssSup f μ
    rwa [eLpNorm_exponent_top hf.aestronglyMeasurable]
  filter_upwards [h1] with x hx
  rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs] at hx
  exact (ENNReal.ofReal_le_iff_le_toReal hf.eLpNorm_lt_top.ne).mp hx

/-- **核心引理（extMemWkpOnLoc 形式）**：设 U 开，W ⊆ U 凸开、closure W 紧。
若 u ∈ W^{1,∞}_{loc}(U)（局部层，extMemWkpOnLoc ⊤ 1 U u），则对每个 i 可取
u 沿 i 的局部弱导数 gᵢ ∈ L^∞(U)，并且存在 -Lipschitz 的
ṽ 使 ṽ =ᵐ u 于 W。

即 Lip(ṽ|_W) ≤ ∑ᵢ ‖Dᵢu‖_{L^∞(W)}，其中 L^∞ 范数取 eLpNorm · ⊤ (volume.restrict W)。

对应笔记 \label{corollary:ch05-Lipschitz-W1infty}、
\label{corollary:ch05-Wkinfty代表元}（k = 1）、
\label{theorem:ch05-W1infty刻画} 的 (⟹) 方向在凸紧包含集上的局部形式。 -/
theorem extMemWkpOnLoc_exists_lipschitz_rep {U W : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hWo : IsOpen W) (hWc : Convex ℝ W) (hWk : IsCompact (closure W))
    (hWU : closure W ⊆ U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : extMemWkpOnLoc ⊤ 1 U u) :
    ∃ (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i, extHasWeakDerivOn u (g i) U i) ∧
      (∀ i, MemLp (g i) ⊤ (volume.restrict U)) ∧
      LipschitzWith
        (∑ i, ⟨(eLpNorm (g i) ⊤ (volume.restrict W)).toReal, ENNReal.toReal_nonneg⟩) v ∧
      v =ᵐ[volume.restrict W] u := by
  classical
  have hu0 : MemLp u ⊤ (volume.restrict U) := by
    have h := hu [] (by simp)
    obtain ⟨g, hg, hl⟩ := h
    rwa [show g = u from hg] at hl
  have hug : ∀ i : Fin n, ∃ g, extHasWeakDerivOn u g U i ∧ MemLp g ⊤ (volume.restrict U) := by
    intro i
    obtain ⟨g, hg, hl⟩ := hu [i] (by simp)
    obtain ⟨h, hh, hwg⟩ := hg
    exact ⟨g, hh ▸ hwg, hl⟩
  choose g hgweak hgmem using hug
  have huLI : LocallyIntegrableOn u U := ext_locallyIntegrableOn_of_memLp hu0 le_top
  have hgLI : ∀ i, LocallyIntegrableOn (g i) U := fun i =>
    ext_locallyIntegrableOn_of_memLp (hgmem i) le_top
  have hWU' : W ⊆ U := subset_trans (subset_closure) hWU
  have hLW : ∀ i, ∀ᵐ x ∂(volume.restrict W), ‖g i x‖ ≤
      ((⟨(eLpNorm (g i) ⊤ (volume.restrict W)).toReal, ENNReal.toReal_nonneg⟩ : ℝ≥0) : ℝ) := by
    intro i
    have hmono : MemLp (g i) ⊤ (volume.restrict W) :=
      MemLp.mono_measure (Measure.restrict_mono hWU' le_rfl) (hgmem i)
    simpa using lipRep_ae_le_toReal_eLpNorm_top hmono
  obtain ⟨v, hvLip, hvae⟩ := ext_exists_lipschitz_rep_of_convex hUo hWo hWc hWk hWU
    huLI hgLI hgweak hLW
  exact ⟨g, v, hgweak, hgmem, hvLip, hvae⟩


end LeanProject.PDE
