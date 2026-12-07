import MathNote.PDE.Ch05.S04e_ExtTheorem
import MathNote.PDE.WeakDeriv.W1inftyFull
import MathNote.PDE.WeakDeriv.WkinftyNormCompare
import MathNote.PDE.WeakDeriv.LipschitzRepK

/-!
# 第 5 章 §4 `W^{1,∞}` / `W^{k,∞}` 的刻画（笔记 L918–1405, L2919–3381）

对应 LaTeX：`contents/Chapter-05/section-04.tex`

* `theorem:ch05-W1infty局部刻画`（L918–1010）
* `corollary:ch05-Lipschitz-W1infty`（L1011–1106）
* `corollary:ch05-Wkinfty代表元`（L1107–1405）
* `theorem:ch05-W1infty刻画`（L2919–3078）
* `corollary:ch05-Wkinfty刻画`（L3079–3381）

本文件只做**组装**：分析内核（ACL、线段公式、局部 Lipschitz 代表元、
`C^{k-1,1}` 代表元、$W^{k,\infty}$ 与 $C^{k-1,1}$ 的双侧范数估计）已在
`WeakDeriv/LipschitzOnRep.lean`、`WeakDeriv/CkLipschitzRep.lean`、
`WeakDeriv/WkinftyNormCompare.lean`、`WeakDeriv/W1inftyFull.lean` 中证毕；
这里按笔记的陈述与量词顺序把它们拼成五条定理。

## 载体与常数约定

* 笔记的 $W^{1,\infty}_{\mathrm{loc}}(U)$、$W^{k,\infty}(U)$ 用局部弱导数载体
  `extMemWkpOnLoc`；`MemWkpOn`（全空间弱导数）严格更强，只在笔记的
  `theorem:ch05-W1infty刻画` / `corollary:ch05-Wkinfty刻画` 一类
  「先经扩张定理延拓」的场合出现。
* 笔记的 $\|Df\|_{L^\infty(W)}$ 在库中没有「梯度算子范数」这一函数；按本库惯例
  用坐标形式 $\sum_i\|D_if\|_{L^\infty(W)}$（在 $\mathbb R^n$ 上两种范数等价，
  且坐标形式更强，见 `W1inftyFull.lean` 文件头）。
-/

open MeasureTheory
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. `theorem:ch05-W1infty局部刻画`（L918–1010）

(1) 局部 Lipschitz ⟹ 局部 $W^{1,\infty}$；(2) $W^{1,\infty}_{\mathrm{loc}}$ 的代表元
与闭球上的 Lipschitz 常数。 -/

/-- **`theorem:ch05-W1infty局部刻画` (1)**（L922）：

设 `U` 开、`f` 在 `U` 上局部 Lipschitz。则 `f` 在 `U` 中**局部**属于
$W^{1,\infty}$：对每个 `x ∈ U` 存在球 `B(x,ε) ⊆ U`，使
`f ∈ W^{1,∞}(B(x,ε))`。

这是笔记「$f$ 在 $U$ 中局部 Lipschitz ⟹ $f \in W^{1,\infty}_{\mathrm{loc}}(U)$」
的逐点形式（`W^{1,∞}_{loc}` 的载体 `extMemWkpOnLoc ⊤ 1` 要求 $L^\infty$ 范数在
整个定义域上有限，故不能对无界的 `U` 整体陈述）。 -/
theorem W1infty_local_part_one {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlip : LocallyLipschitzOn U f) :
    ∀ x ∈ U, ∃ ε > 0, Metric.ball x ε ⊆ U ∧
      extMemWkpOnLoc ⊤ 1 (Metric.ball x ε) f := by
  intro x hx
  obtain ⟨K, t, ht, hK⟩ := hlip hx
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at ht
  obtain ⟨o, ho, hot⟩ := ht
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.mem_nhds_iff.mp ho
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hUo x hx
  set ε : ℝ := min ε₀ ε₁ / 2 with hεdef
  have hε : 0 < ε := by
    have : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
    rw [hεdef]; linarith
  have hεε₀ : ε < ε₀ := by
    rw [hεdef]
    have : min ε₀ ε₁ ≤ ε₀ := min_le_left _ _
    linarith
  have hεε₁ : ε < ε₁ := by
    rw [hεdef]
    have : min ε₀ ε₁ ≤ ε₁ := min_le_right _ _
    linarith
  have hBallU : Metric.ball x ε ⊆ U :=
    (Metric.ball_subset_ball hεε₁.le).trans hball₁
  have hcloB : closure (Metric.ball x ε) ⊆ Metric.closedBall x ε :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hclo : closure (Metric.ball x ε) ⊆ o :=
    (hcloB.trans (Metric.closedBall_subset_ball hεε₀)).trans hball₀
  have hcloU : closure (Metric.ball x ε) ⊆ U :=
    (hcloB.trans (Metric.closedBall_subset_ball hεε₁)).trans hball₁
  have hL : LipschitzOnWith K f (closure (Metric.ball x ε)) :=
    hK.mono (fun y hy => hot ⟨hclo hy, hcloU hy⟩)
  refine ⟨ε, hε, hBallU, ?_⟩
  exact extMemWkpOnLoc_one_of_lipschitzOn Metric.isOpen_ball Metric.isBounded_ball hL
    (Filter.EventuallyEq.rfl : f =ᵐ[volume.restrict (Metric.ball x ε)] f)

/-- **`theorem:ch05-W1infty局部刻画` (2)**（L924–931）：

设 `U` 开、`f ∈ W^{1,∞}_{loc}(U)`（局部层）。则存在 `f` 的一阶弱导数族
`g = (D_i f)`（各在 $L^\infty(U)$ 中）与**同一**代表元 `ṽ`：

* `ṽ =ᵐ f` 于 `U`，`ṽ` 在 `U` 上局部 Lipschitz；
* 对任意开集 `W` 与闭球 `B = closedBall c r`，只要 `B ⊆ W`、`W` 凸开、
  `closure W` 紧且 `closure W ⊆ U`，就有
  `Lip(ṽ|_B) ≤ ∑_i ‖D_i f‖_{L^∞(W)}`（坐标形式，见文件头）。 -/
theorem W1infty_local_part_two {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : extMemWkpOnLoc ⊤ 1 U f) :
    ∃ (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i, extHasWeakDerivOn f (g i) U i) ∧
      (∀ i, MemLp (g i) ⊤ (volume.restrict U)) ∧
      LocallyLipschitzOn U v ∧
      v =ᵐ[volume.restrict U] f ∧
      (∀ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) (W : Set (EuclideanSpace ℝ (Fin n))),
        0 < r → IsOpen W → Convex ℝ W → IsCompact (closure W) → closure W ⊆ U →
        Metric.closedBall c r ⊆ W →
        LipschitzOnWith
          (∑ i, ⟨(eLpNorm (g i) ⊤ (volume.restrict W)).toReal, ENNReal.toReal_nonneg⟩)
          v (Metric.closedBall c r)) :=
  extMemWkpOnLoc_exists_lipschitzOn_rep_ball hUo hf

/-! ## 2. `corollary:ch05-Lipschitz-W1infty`（L1011–1106） -/

/-- **`corollary:ch05-Lipschitz-W1infty`**（L1011）：

设 `U` 有界开、`f` 在 `U` 上 `L`-Lipschitz。则 `f ∈ W^{1,∞}(U)`，并且存在一阶弱导数族
`g = (D_i f)` 使**每个方向**都满足
`‖D_i f‖_{L^∞(U)} ≤ L`（于是 `‖Df‖_{L^∞(U)} ≤ nL`；每个方向的估计正是 Evans 的
`‖Df‖_{L^∞(U)} ≤ L` 的坐标形式）。 -/
theorem Lipschitz_W1infty [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0} (hlip : LipschitzOnWith L f U) :
    ∃ (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      extMemWkpOnLoc ⊤ 1 U f ∧
      MemLp f ⊤ (volume.restrict U) ∧
      (∀ i, extHasWeakDerivOn f (g i) U i) ∧
      (∀ i, MemLp (g i) ⊤ (volume.restrict U)) ∧
      (∀ i, eLpNorm (g i) ⊤ (volume.restrict U) ≤ ENNReal.ofReal (L : ℝ)) := by
  obtain ⟨g, hmem, hLp, hw, hgm, hnorm⟩ :=
    extMemWkpOnLoc_one_of_lipschitzOn_le hUo hUb hlip
  exact ⟨g, hmem, hLp, hw, hgm, hnorm⟩

/-! ## 3. `theorem:ch05-W1infty刻画` 的 `⟹` 方向（L2919–3078） -/

/-- **`theorem:ch05-W1infty刻画` 的 `⟹` 方向**（L2921）：

设 `U` 有界开、`∂U` 为 `C¹`、`u ∈ W^{1,∞}(U)`（局部层）。则存在 `u` 的代表元 `ṽ`：

* `ṽ =ᵐ u` 于 `U`，`ṽ` 在 `U` 上局部 Lipschitz（即 `ṽ ∈ C^{0,1}(U)`）；
* `ṽ` 在 `U` 的连续代表元中**唯一**；
* 存在一阶弱导数族 `g`，使对任意凸开 `W`（`closure W` 紧、`⊆ U`）有
  `Lip(ṽ|_W) ≤ ∑_i ‖D_i u‖_{L^∞(W)}`。

（`∂U ∈ C¹`、`U` 有界在本方向不需要，保留参数以对齐笔记陈述。） -/
theorem W1infty_characterization_forward [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (_hUb : Bornology.IsBounded U) (_hC1 : IsCkBoundary U 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc ⊤ 1 U u) :
    ∃ (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ),
      v =ᵐ[volume.restrict U] u ∧
      LocallyLipschitzOn U v ∧
      (∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
        w =ᵐ[volume.restrict U] u → LocallyLipschitzOn U w → Set.EqOn w v U) ∧
      (∀ i, extHasWeakDerivOn u (g i) U i) ∧
      (∀ i, MemLp (g i) ⊤ (volume.restrict U)) ∧
      (∀ (W : Set (EuclideanSpace ℝ (Fin n))),
        IsOpen W → Convex ℝ W → IsCompact (closure W) → closure W ⊆ U →
        LipschitzOnWith
          (∑ i, ⟨(eLpNorm (g i) ⊤ (volume.restrict W)).toReal, ENNReal.toReal_nonneg⟩)
          v W) := by
  obtain ⟨g, v, hw, hmem, hloc, hae, hLip⟩ :=
    extMemWkpOnLoc_exists_lipschitzOn_rep hUo hu
  refine ⟨g, v, hae, hloc, ?_, hw, hmem, hLip⟩
  intro w hwae hwloc
  exact eqOn_of_locallyLipschitzOn_ae_eq hUo hwloc hloc (hwae.trans hae.symm)

/-! ## 4. `corollary:ch05-Wkinfty刻画` 的 `⟹` 方向（L3079–3381） -/

/-- **`corollary:ch05-Wkinfty刻画` 的 `⟹` 方向**（L3085）：

设 `U` 有界开、`∂U` 为 `C¹`、`k ≥ 1`、`u ∈ W^{k,∞}(U)`（局部层）。
则存在 `u` 的代表元 `ṽ`，使对每个 `|α| ≤ k-1`，`iterDeriv ṽ α` 在 `U` 上局部 Lipschitz
（即 `ṽ ∈ C^{k-1,1}(U)` 的逐阶形式）。 -/
theorem Wkinfty_characterization_forward [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {k : ℕ} (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc ⊤ k U u) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      v =ᵐ[volume.restrict U] u ∧
      (∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn U (iterDeriv v α)) := by
  obtain ⟨v, hvae, hloc, -⟩ :=
    extMemWkpOnLoc_exists_iterDeriv_locallyLipschitzOn hUo hk hu
  exact ⟨v, hvae, hloc⟩

/-! ## 5. `corollary:ch05-Wkinfty代表元` 的 `⟹` 方向与双侧范数不等式
（L1107–1405） -/

/-- **`corollary:ch05-Wkinfty代表元` 的 `⟹` 方向（带射流信息）**（L1109–1137）：

设 `U` 开（凸性此处不需要）、`k ≥ 1`、`u ∈ W^{k,∞}(U)`（局部层）。则存在代表元 `ṽ`
使 `iterDeriv ṽ α` 对 `|α| ≤ k-1` 在 `U` 上局部 Lipschitz，且**代表元的经典导数与
弱导数在 `U` 上几乎处处相等**（这正是双侧范数不等式所需的桥）。 -/
theorem Wkinfty_rep_exists [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {k : ℕ} (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc ⊤ k U u) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      v =ᵐ[volume.restrict U] u ∧
      (∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn U (iterDeriv v α)) ∧
      (∀ α : MultiIndex n, α.length ≤ k - 1 →
        iterDeriv v α =ᵐ[volume.restrict U] (extWkpJetOf hu).jet α) :=
  extMemWkpOnLoc_exists_iterDeriv_locallyLipschitzOn hUo hk hu

/-- **`corollary:ch05-Wkinfty代表元` 的双侧范数不等式**（L1115–1119）：

设 `U` 凸开、`k ≥ 1`、`u ∈ W^{k,∞}(U)`（局部层），`ṽ` 是满足上一条的代表元。
则存在只依赖 `k, n` 的常数 `C = cLipConst k`（`= n·#(listsUpTo (k-1)) + 1`），使

```
cLipNorm k U ṽ ≤ C * ‖u‖_{W^{k,∞}(U)},      ‖u‖_{W^{k,∞}(U)} ≤ C * cLipNorm k U ṽ,
```

即笔记的 `C_{k,n}^{-1}‖ṽ‖_{C^{k-1,1}(U̅)} ≤ ‖u‖_{W^{k,∞}(U)} ≤ C_{k,n}‖ṽ‖_{C^{k-1,1}(U̅)}`
（两式同乘 `C`；`cLipNorm` 就是笔记的 `‖·‖_{C^{k-1,1}(U̅)}`，见 `WkinftyNorm.lean`）。 -/
theorem Wkinfty_rep_norm [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUc : Convex ℝ U)
    {k : ℕ} (hk : 1 ≤ k)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc ⊤ k U u)
    (hlip : ∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn U (iterDeriv v α))
    (hjet : ∀ α : MultiIndex n, α.length ≤ k - 1 →
      iterDeriv v α =ᵐ[volume.restrict U] (extWkpJetOf hu).jet α) :
    cLipNorm k U v ≤ cLipConst (n := n) k * wkpENormLoc ⊤ k U u hu ∧
      wkpENormLoc ⊤ k U u hu ≤ cLipConst (n := n) k * cLipNorm k U v := by
  refine ⟨?_, ?_⟩
  · exact cLipNorm_le_wkpENormLoc hUo hUc hk hu hlip hjet
  · exact wkpENormLoc_le_cLipNorm hUo hk hu hlip hjet

/-- **`corollary:ch05-Wkinfty代表元`（凸开集）的 `⟹` 方向 + 双向估计**（L1109–1137）：

把 `Wkinfty_rep_exists` 与 `Wkinfty_rep_norm` 按笔记的顺序组装：先取代表元，
再对同一个代表元给出两侧范数估计。 -/
theorem Wkinfty_rep_convex [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUc : Convex ℝ U)
    {k : ℕ} (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc ⊤ k U u) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      v =ᵐ[volume.restrict U] u ∧
      (∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn U (iterDeriv v α)) ∧
      (∀ α : MultiIndex n, α.length ≤ k - 1 →
        iterDeriv v α =ᵐ[volume.restrict U] (extWkpJetOf hu).jet α) ∧
      cLipNorm k U v ≤ cLipConst (n := n) k * wkpENormLoc ⊤ k U u hu ∧
      wkpENormLoc ⊤ k U u hu ≤ cLipConst (n := n) k * cLipNorm k U v := by
  obtain ⟨v, hvae, hlip, hjet⟩ := Wkinfty_rep_exists hUo hk hu
  exact ⟨v, hvae, hlip, hjet, Wkinfty_rep_norm hUo hUc hk hu hlip hjet⟩

end LeanProject.PDE
