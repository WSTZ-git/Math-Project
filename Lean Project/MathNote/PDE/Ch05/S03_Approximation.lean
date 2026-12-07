import MathNote.PDE.Ch05.S00_Carrier
import MathNote.PDE.Approximation.PartitionOfUnityFinite
import MathNote.PDE.WeakDeriv.WeakDerivPerm
import MathNote.PDE.Ch05.S03b_LocallyFinitePoU

/-!
# 第 5 章 §3 逼近

对应 LaTeX：`contents/Chapter-05/section-03.tex`（1991 行）

## 环境清单

| LaTeX | Lean | 状态 |
|---|---|---|
| `theorem:ch05-光滑函数的局部逼近定理`（10–344） | `theorem_ch05_approx_local` | ✅ |
| `lemma:ch05-光滑单位分解-p7R3`（345–563） | `exists_smoothPartitionOfUnity_locallyFinite`（`S03b`） | ✅ |
| `corollary:紧集上的光滑单位分解定理`（564–638） | `corollary_ch05_partitionOfUnity_finite`（按笔记 Step 1--3 重做） | ✅ |
| `theorem:ch05-光滑函数的整体逼近定理`（639–918） | `theorem_ch05_approx_global`（`S03c`，按笔记 Myers–Serrin 构造） | ✅ |
| `proposition:一阶弱导数链式法则`（919–1054） | `proposition_ch05_weak_chain_rule`（`S03f`，按笔记逐步） | ✅ |
| `lemma:正交平移变换为等距双射`（1055–1104） | `lemma_ch05_orthogonal_affine` | ✅ |
| `theorem:ch05-直到边界光滑的函数整体逼近定理`（1105–1790） | — | 未做 |
| `proposition:ch05-复合Wkp`（1791–1991） | — | 未做 |

## 载体与约定

* 笔记的 `W^{k,p}(U)` 用 `extMemWkpOnLoc p k U u`（见 `FIDELITY.md` §二·五）。
  局部逼近定理需要一族**相容**的弱导数代表，使用 `ExtWkpJet p k U u`
  （`WkpNormLoc.lean:43`）；`extWkpJetOf` 把 `extMemWkpOnLoc` 转成射流，
  故陈述与「`u ∈ W^{k,p}(U)`」等价。
* 笔记的磨光核 `η_ε` 支撑在 `B(0,ε)`；本工程的 `molKernel ε` 支撑在
  `B(0, 2ε)`（`Mollifier.lean:79`）。因此本节把笔记的 `U_ε` 写成
  「闭球 `closedBall x (2ε)` 含于 `U`」的点的集合；这是同一个条件在两种
  核尺度约定下的写法（`molKernel ε` 对应笔记的 `η_{ε/2}`）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 1600000

/-! ## 一、光滑函数的局部逼近定理

对应 LaTeX：`theorem:ch05-光滑函数的局部逼近定理`（行 10–344）。
-/

/-- 笔记的 `U_ε = {x ∈ U | dist(x, ∂U) > ε}`（行 11）。

这里用「`2ε`-闭球含于 `U`」表述：与工程磨光核的支撑半径 `2ε` 匹配（见文件头），
且自然处理 `∂U = ∅` 的约定（`U = ℝⁿ` 时条件为空，`U_ε = U`）。 -/
def extApproxSet (U : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ U ∧ ∀ y, y ∉ U → 2 * ε < dist x y}

theorem extApproxSet_subset {U : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ} :
    extApproxSet (n := n) U ε ⊆ U := fun _ hx => hx.1

/-- `x ∈ U_ε` 等价于「`x` 的 `2ε`-闭球含于 `U`」。 -/
theorem extApproxSet_closedBall_subset {U : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ extApproxSet (n := n) U ε) :
    Metric.closedBall x (2 * ε) ⊆ U := by
  intro y hy
  by_contra hyU
  have h := hx.2 y hyU
  rw [Metric.mem_closedBall, dist_comm] at hy
  linarith

/-- **球的加厚包含**：`closedBall x (r+s) ⊆ cthickening s (closedBall x r)`（`r ≥ 0`）。 -/
theorem ext_closedBall_subset_cthickening_closedBall
    (x : EuclideanSpace ℝ (Fin n)) {r s : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall x (r + s) ⊆ Metric.cthickening s (Metric.closedBall x r) := by
  intro z hz
  rw [Metric.mem_closedBall] at hz
  by_cases hzr : dist z x ≤ r
  · exact Metric.self_subset_cthickening _ (Metric.mem_closedBall.mpr hzr)
  have hzr'' : r < dist z x := not_le.mp hzr
  have hd : 0 < dist z x := lt_of_le_of_lt hr hzr''
  refine Metric.mem_cthickening_of_dist_le z (x + (r / dist z x) • (z - x)) s
    (Metric.closedBall x r) ?_ ?_
  · rw [Metric.mem_closedBall]
    have hsub : x + (r / dist z x) • (z - x) - x = (r / dist z x) • (z - x) := by abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ r / dist z x), ← dist_eq_norm z x]
    exact le_of_eq (div_mul_cancel₀ r hd.ne')
  · have hsub : z - (x + (r / dist z x) • (z - x)) = (1 - r / dist z x) • (z - x) := by
      rw [sub_add_eq_sub_sub, sub_smul, one_smul]
    have hcoef : 1 - r / dist z x = (dist z x - r) / dist z x := by field_simp
    have hnn : (0:ℝ) ≤ 1 - r / dist z x := by
      rw [sub_nonneg]
      exact le_of_lt ((div_lt_one hd).mpr hzr'')
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn,
      ← dist_eq_norm z x, hcoef]
    rw [div_mul_cancel₀ _ hd.ne']
    linarith

noncomputable def extLocalMollify (U : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) (hε : 0 < ε)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ := by
  classical
  exact fun x => if x ∈ extApproxSet U ε then mollify (n := n) ε hε u x else 0

/-- **截断函数的构造**：`x ∈ U_ε` 时存在 `χ ∈ C_c^∞(U)`、`ρ > 0`，
使 `χ ≡ 1` 于 `x` 的 `(2ε+ρ)`-球。 -/
theorem exists_ext_cutoff {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {x : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.closedBall x (2 * ε) ⊆ U) :
    ∃ (χ : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ), 0 < ρ ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ z, ‖x - z‖ < 2 * ε + ρ → χ z = 1) := by
  obtain ⟨V, hVo, hKV, -, ζ, hζcd, hζc, hζt, -, -, hζone⟩ :=
    exists_smoothPartitionOfUnity_compact hUo (isCompact_closedBall x (2 * ε)) hball
  obtain ⟨ρ, hρ, hρV⟩ :=
    (isCompact_closedBall x (2 * ε)).exists_cthickening_subset_open hVo hKV
  refine ⟨ζ, ρ, hρ, hζcd, hζc, hζt, fun z hz => ?_⟩
  exact hζone z (hρV (ext_closedBall_subset_cthickening_closedBall x (le_of_lt (by linarith)) (by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact le_of_lt hz)))

/-- **`u_ε` 的局部表示**：在 `U_ε` 内每点附近，`u_ε` 等于某个截断后的磨光。 -/
theorem extLocalMollify_eventuallyEq_cutoff {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) {u : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ extApproxSet (n := n) U ε)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hχcd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχs : tsupport χ ⊆ U)
    (hχ1 : ∀ z, ‖x - z‖ < 2 * ε + ρ → χ z = 1) :
    extLocalMollify U ε hε u =ᶠ[𝓝 x]
      mollify (n := n) ε hε (fun z => χ z * u z) := by
  obtain ⟨δ₀, hδ₀, hδ₀U⟩ :=
    (isCompact_closedBall x (2 * ε)).exists_cthickening_subset_open hUo
      (extApproxSet_closedBall_subset hx)
  have hmin : 0 < min ρ δ₀ / 2 := by positivity
  have hsub : Metric.closedBall x (2 * ε + δ₀) ⊆ U := by
    refine (ext_closedBall_subset_cthickening_closedBall x (le_of_lt (by linarith))).trans hδ₀U
  filter_upwards [Metric.ball_mem_nhds x hmin] with y hy
  have hyd : dist y x < min ρ δ₀ / 2 := by rwa [Metric.mem_ball] at hy
  -- `y ∈ U_ε`
  have hyUε : y ∈ extApproxSet (n := n) U ε := by
    constructor
    · refine hsub (Metric.mem_closedBall.mpr ?_)
      exact le_of_lt (calc dist y x < min ρ δ₀ / 2 := hyd
        _ ≤ δ₀ / 2 := by linarith [min_le_right ρ δ₀]
        _ ≤ 2 * ε + δ₀ := by linarith)
    · intro z hzU
      by_contra hcon
      have hcon' : dist y z ≤ 2 * ε := not_lt.mp hcon
      exact hzU (hsub (Metric.mem_closedBall.mpr (by
        calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
          _ = dist y z + dist y x := by rw [dist_comm z y]
          _ ≤ 2 * ε + min ρ δ₀ / 2 := by linarith
          _ ≤ 2 * ε + δ₀ := by linarith [min_le_right ρ δ₀])))
  rw [extLocalMollify, ite_eq_left hyUε]
  -- 两个磨光在 `y` 处相等（`χ ≡ 1` 于积分球上）
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  change molKernel (n := n) ε hε (y - w) * u w
    = molKernel (n := n) ε hε (y - w) * (χ w * u w)
  by_cases hw : ‖y - w‖ < 2 * ε
  · have hχz : χ w = 1 := hχ1 w (by
      rw [← dist_eq_norm]
      calc dist x w ≤ dist x y + dist y w := dist_triangle x y w
        _ = dist y x + ‖y - w‖ := by rw [dist_comm x y, dist_eq_norm y w]
        _ < min ρ δ₀ / 2 + 2 * ε := by linarith
        _ < 2 * ε + ρ := by linarith [min_le_left ρ δ₀])
    rw [hχz, one_mul]
  · have hzero : molKernel (n := n) ε hε (y - w) = 0 :=
      molKernel_eq_zero_of_le_dist ε hε (le_of_not_gt hw)
    rw [hzero, zero_mul, zero_mul]

/-- **磨光与弱导数交换（单步，带截断）**。

设 `w` 在开集 `Ω` 上沿 `i` 的局部弱导数为 `g`，`χ` 光滑紧支撑于 `Ω`，
且在 `x` 的 `2ε`-球上 `χ ≡ 1`。则
`∂_i (χw)^ε (x) = ∫ η_ε(x-y) g(y) dy`。

对应笔记行 60–115 的计算：积分号下求导 → 用 `∂_x F = -∂_y F` 把导数搬到 `y` 上
→ 用弱导数的分部积分恒等式（检验函数 `φ(y) = η_ε(x-y)`，其支撑含于 `Ω` 内）。 -/
theorem ext_mollify_iterDeriv_single
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {w g χ : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hχcd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχs : tsupport χ ⊆ Ω)
    (hLIw : LocallyIntegrableOn w Ω) (hLIg : LocallyIntegrableOn g Ω)
    (h : extHasWeakDerivOn w g Ω i)
    {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin n)}
    (hχ1 : ∀ z, ‖x - z‖ < 2 * ε → χ z = 1) :
    (fderiv ℝ (mollify (n := n) ε hε (fun z => χ z * w z)) x) (EuclideanSpace.single i 1)
      = ∫ y, molKernel (n := n) ε hε (x - y) * g y := by
  have hGweak : HasWeakDeriv (fun z => χ z * w z)
      (fun y => χ y * g y + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * w y) i :=
    extHasWeakDerivOn.hasWeakDeriv_mul hΩ hLIw hLIg h hχcd hχs
  have hone := approx_iterDeriv_mollify_single hGweak ε hε
  have hpt : (fderiv ℝ (mollify (n := n) ε hε (fun z => χ z * w z)) x)
        (EuclideanSpace.single i 1)
      = (mollify (n := n) ε hε
          (fun y => χ y * g y + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * w y)) x := by
    have := congrFun hone x
    simpa only [iterDeriv_cons, iterDeriv_nil] using this
  rw [hpt]
  simp only [mollify]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change molKernel (n := n) ε hε (x - y) * (χ y * g y
      + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * w y)
    = molKernel (n := n) ε hε (x - y) * g y
  by_cases hy : ‖x - y‖ < 2 * ε
  · have hχy : χ y = 1 := hχ1 y hy
    have hdχ : (fderiv ℝ χ y) (EuclideanSpace.single i 1) = 0 := by
      have hpos : 0 < 2 * ε - dist x y := by
        rw [dist_eq_norm]; linarith
      have hev : χ =ᶠ[𝓝 y] (fun _ => (1 : ℝ)) := by
        filter_upwards [Metric.ball_mem_nhds y hpos] with z hz
        refine hχ1 z ?_
        have hz' : dist z y < 2 * ε - dist x y := by rwa [Metric.mem_ball] at hz
        calc ‖x - z‖ = dist x z := rfl
          _ ≤ dist x y + dist y z := dist_triangle x y z
          _ = dist x y + dist z y := by rw [dist_comm y z]
          _ < dist x y + (2 * ε - dist x y) := by linarith
          _ = 2 * ε := by ring
      rw [hev.fderiv_eq]
      simp
    simp only [hχy, hdχ, one_mul, zero_mul, add_zero]
  · have hzero : molKernel (n := n) ε hε (x - y) = 0 :=
      molKernel_eq_zero_of_le_dist ε hε (le_of_not_gt hy)
    rw [hzero, zero_mul, zero_mul]

/-- **磨光与弱导数交换（多指标，局部）**：
在 `x` 附近，`D^α((χu)^ε) = (χ·D^α u)^ε`。 -/
theorem ext_mollify_iterDeriv_eventuallyEq
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) {k : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k U u)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχcd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχs : tsupport χ ⊆ U)
    {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 < δ)
    (hneigh : ∀ y z, dist y x < δ → ‖y - z‖ < 2 * ε → χ z = 1) :
    ∀ (α : MultiIndex n), α.length ≤ k →
      iterDeriv (mollify (n := n) ε hε (fun z => χ z * u z)) α
        =ᶠ[𝓝 x] mollify (n := n) ε hε (fun z => χ z * J.jet α z) := by
  intro α
  induction α with
  | nil =>
      intro _
      rw [iterDeriv_nil, J.nil]
  | cons i is ih =>
      intro hle
      have hle' : is.length ≤ k := Nat.le_of_succ_le hle
      have hIH : iterDeriv (mollify (n := n) ε hε (fun z => χ z * u z)) is
          =ᶠ[𝓝 x] mollify (n := n) ε hε (fun z => χ z * J.jet is z) := ih hle'
      have hsplit : iterDeriv (mollify (n := n) ε hε (fun z => χ z * u z)) (i :: is)
          = iterDeriv (iterDeriv (mollify (n := n) ε hε (fun z => χ z * u z)) is) [i] := by
        simp only [iterDeriv_cons, iterDeriv_nil]
      rw [hsplit]
      refine (ms_iterDeriv_eventuallyEq hIH [i]).trans ?_
      filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
      have hyd : dist y x < δ := by rwa [Metric.mem_ball] at hy
      have hsingle := ext_mollify_iterDeriv_single hUo hχcd hχs
        (J.locallyIntegrableOn hp1 hle') (J.locallyIntegrableOn hp1 hle)
        (J.step is i hle) hε (x := y) (fun z hz => hneigh y z hyd hz)
      have hfun : iterDeriv (mollify (n := n) ε hε (fun z => χ z * J.jet is z)) [i] y
          = (fderiv ℝ (mollify (n := n) ε hε (fun z => χ z * J.jet is z)) y)
              (EuclideanSpace.single i 1) := by
        simp only [iterDeriv_cons, iterDeriv_nil]
      rw [hfun, hsingle]
      simp only [mollify]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      change molKernel (n := n) ε hε (y - z) * J.jet (i :: is) z
        = molKernel (n := n) ε hε (y - z) * (χ z * J.jet (i :: is) z)
      by_cases hz : ‖y - z‖ < 2 * ε
      · rw [hneigh y z hyd hz, one_mul]
      · have hzero : molKernel (n := n) ε hε (y - z) = 0 :=
          molKernel_eq_zero_of_le_dist ε hε (le_of_not_gt hz)
        rw [hzero, zero_mul, zero_mul]

/-- **光滑函数的局部逼近定理**（`theorem:ch05-光滑函数的局部逼近定理`，行 10–344）。

笔记的结论：
(1) 对每个 `ε > 0`、`|α| ≤ k`：`D^α u_ε = η_ε * D^α u` 于 `U_ε`，且 `u_ε ∈ C^∞(U_ε)`；
(2) `ε → 0` 时 `u_ε → u` 于 `W^{k,p}_loc(U)`。

`u_ε` 由 `extLocalMollify` 给出（`U_ε` 上取磨光、外面取 `0`），
弱导数取射流 `extWkpJetOf hu`（与笔记的 `D^α u` 对应，见文件头）。 -/
theorem theorem_ch05_approx_local
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {k : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p k U u) :
    (∀ (ε : ℝ) (hε : 0 < ε),
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) (extLocalMollify U ε hε u) (extApproxSet U ε) ∧
      ∀ (α : MultiIndex n), α.length ≤ k → ∀ x ∈ extApproxSet U ε,
        iterDeriv (extLocalMollify U ε hε u) α x
          = ∫ y, molKernel (n := n) ε hε (x - y) * (extWkpJetOf hu).jet α y) ∧
    (∀ (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K → K ⊆ U →
      ∀ (α : MultiIndex n), α.length ≤ k →
        Filter.Tendsto
          (fun ε : {ε : ℝ // 0 < ε} =>
            eLpNorm (fun x => iterDeriv (extLocalMollify U (ε : ℝ) ε.2 u) α x
              - (extWkpJetOf hu).jet α x) p (volume.restrict K))
          (Filter.atBot ⊓ Filter.principal {ε : {ε : ℝ // 0 < ε} | ε.1 < 1}) (nhds 0)) := by
  classical
  set J : ExtWkpJet p k U u := extWkpJetOf hu with hJ
  -- `u` 在 `U` 上局部可积（`u ∈ L^p_loc`，`1 ≤ p`）
  have hLIu : LocallyIntegrableOn u U volume := by
    have h := J.locallyIntegrableOn hp1 (is := []) (by simp)
    rwa [J.nil] at h
  constructor
  · -- ── Step 1（LaTeX: 行 54–115）`u_ε ∈ C^∞(U_ε)` 与 `D^α u_ε = η_ε * D^α u`
    intro ε hε
    constructor
    · -- 光滑性：每点附近 `u_ε` 等于某个截断磨光
      intro x hx
      obtain ⟨χ, ρ, hρ, hχcd, hχc, hχs, hχ1⟩ :=
        exists_ext_cutoff hUo hε (extApproxSet_closedBall_subset hx)
      have hLIm : LocallyIntegrable (fun z => χ z * u z) volume :=
        ext_locallyIntegrable_mul_of_locallyIntegrableOn hLIu hχcd hχs
      have heq := extLocalMollify_eventuallyEq_cutoff (u := u) hUo hε hx hρ hχcd hχs hχ1
      exact ((mollify_contDiff hLIm ε hε).contDiffAt).congr_of_eventuallyEq heq |>.contDiffWithinAt
    · -- 导数交换公式（逐点）
      intro α hα x hx
      obtain ⟨χ, ρ, hρ, hχcd, hχc, hχs, hχ1⟩ :=
        exists_ext_cutoff hUo hε (extApproxSet_closedBall_subset hx)
      have heq := extLocalMollify_eventuallyEq_cutoff (u := u) hUo hε hx hρ hχcd hχs hχ1
      have hstep1 : iterDeriv (extLocalMollify U ε hε u) α x
          = iterDeriv (mollify (n := n) ε hε (fun z => χ z * u z)) α x :=
        (ms_iterDeriv_eventuallyEq heq α).eq_of_nhds
      rw [hstep1]
      -- 对截断磨光用归纳公式（`x` 的一个邻域内 `χ ≡ 1`）
      have hδ : 0 < min ρ ε / 2 := by positivity
      have hneigh : ∀ y z, dist y x < min ρ ε / 2 → ‖y - z‖ < 2 * ε → χ z = 1 := by
        intro y z hy hz
        refine hχ1 z ?_
        have hy' : ‖x - y‖ = dist y x := by rw [dist_eq_norm, norm_sub_rev]
        calc ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
              rw [← dist_eq_norm, ← dist_eq_norm]
              exact dist_triangle x y z
          _ < min ρ ε / 2 + 2 * ε := by linarith
          _ < 2 * ε + ρ := by linarith [min_le_left ρ ε]
      have hstep2 := (ext_mollify_iterDeriv_eventuallyEq hUo hp1 J hχcd hχs hε hδ hneigh
        α hα).eq_of_nhds
      rw [hstep2]
      simp only [mollify]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      change molKernel (n := n) ε hε (x - z) * (χ z * J.jet α z)
        = molKernel (n := n) ε hε (x - z) * J.jet α z
      by_cases hz : ‖x - z‖ < 2 * ε
      · rw [hχ1 z (by linarith), one_mul]
      · have hzero : molKernel (n := n) ε hε (x - z) = 0 :=
          molKernel_eq_zero_of_le_dist ε hε (le_of_not_gt hz)
        rw [hzero, zero_mul, zero_mul]
  · -- ── Step 2（LaTeX: 行 116–121）`u_ε → u` 于 `W^{k,p}_loc(U)`
    intro K hK hKU α hα
    -- 取从属于 `K` 的整体截断 `ζ ∈ C_c^∞(U)`，`ζ ≡ 1` 于 `K` 的一个邻域
    obtain ⟨V, hVo, hKV, hclV, ζ, hζcd, hζc, hζt, hζ0, hζ1, hζone⟩ :=
      exists_smoothPartitionOfUnity_compact hUo hK hKU
    have hVU : V ⊆ U := subset_closure.trans hclV
    obtain ⟨r, hr, hrV⟩ := hK.exists_cthickening_subset_open hVo hKV
    have hg : MemLp (fun x => ζ x * J.jet α x) p volume :=
      ext_memLp_mul_of_memLp_restrict_of_tsupport_subset (J.memLp α hα) hζcd hζt hζ0 hζ1
    refine (approx_mollify_eLpNorm_tendsto_restrict hp1 hp hg K).congr' ?_
    have hev : ∀ᶠ ε : {ε : ℝ // 0 < ε} in Filter.atBot, (ε : ℝ) < r / 2 := by
      rw [Filter.eventually_atBot]
      exact ⟨⟨r / 4, by positivity⟩, fun b hb => by
        have hb' : (b : ℝ) ≤ r / 4 := hb
        linarith⟩
    have hev' : ∀ᶠ ε : {ε : ℝ // 0 < ε} in
        (Filter.atBot ⊓ Filter.principal {ε : {ε : ℝ // 0 < ε} | ε.1 < 1}), (ε : ℝ) < r / 2 :=
      hev.filter_mono inf_le_left
    filter_upwards [hev'] with ε hεlt
    have hε0 : 0 < (ε : ℝ) := ε.2
    have hεr : 2 * (ε : ℝ) < r := by linarith
    -- 在 `K` 上逐点：左端 = `mollify ε (ζ·D^α u) - ζ·D^α u`
    have hpt : ∀ x ∈ K,
        iterDeriv (extLocalMollify U (ε : ℝ) hε0 u) α x - J.jet α x
          = mollify (n := n) (ε : ℝ) hε0 (fun z => ζ z * J.jet α z) x
            - ζ x * J.jet α x := by
      intro x hx
      have hxUε : x ∈ extApproxSet (n := n) U (ε : ℝ) := by
        refine ⟨hKU hx, ?_⟩
        intro z hzU
        by_contra hcon
        have hle : dist z x ≤ r := by
          have h2 : dist x z ≤ 2 * (ε : ℝ) := not_lt.mp hcon
          rw [dist_comm] at h2
          linarith
        exact hzU (hVU (hrV (Metric.mem_cthickening_of_dist_le z x r K hx hle)))
      -- `u_ε` 在 `x` 附近等于截断磨光（`ρ := r - 2ε`）
      have hρ : 0 < r - 2 * (ε : ℝ) := by linarith
      have hχ1 : ∀ z, ‖x - z‖ < 2 * (ε : ℝ) + (r - 2 * (ε : ℝ)) → ζ z = 1 := by
        intro z hz
        refine hζone z (hrV (Metric.mem_cthickening_of_dist_le z x r K hx ?_))
        rw [dist_eq_norm, norm_sub_rev]
        linarith
      have heq := extLocalMollify_eventuallyEq_cutoff (u := u) hUo hε0 hxUε hρ hζcd hζt hχ1
      have hiter1 : iterDeriv (extLocalMollify U (ε : ℝ) hε0 u) α x
          = iterDeriv (mollify (n := n) (ε : ℝ) hε0 (fun z => ζ z * u z)) α x :=
        (ms_iterDeriv_eventuallyEq heq α).eq_of_nhds
      -- 迭代公式（`x` 的一个邻域内 `ζ ≡ 1`）
      have hδ : 0 < r - 2 * (ε : ℝ) := hρ
      have hneigh : ∀ y z, dist y x < r - 2 * (ε : ℝ) → ‖y - z‖ < 2 * (ε : ℝ) → ζ z = 1 := by
        intro y z hy hz
        refine hχ1 z ?_
        have hy' : ‖x - y‖ = dist y x := by rw [dist_eq_norm, norm_sub_rev]
        calc ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
              rw [← dist_eq_norm, ← dist_eq_norm]
              exact dist_triangle x y z
          _ < (r - 2 * (ε : ℝ)) + 2 * (ε : ℝ) := by linarith
          _ = 2 * (ε : ℝ) + (r - 2 * (ε : ℝ)) := by ring
      have hiter2 : iterDeriv (mollify (n := n) (ε : ℝ) hε0 (fun z => ζ z * u z)) α x
          = mollify (n := n) (ε : ℝ) hε0 (fun z => ζ z * J.jet α z) x :=
        (ext_mollify_iterDeriv_eventuallyEq hUo hp1 J hζcd hζt hε0 hδ hneigh α hα).eq_of_nhds
      rw [hiter1, hiter2]
      rw [hζone x (hKV hx), one_mul]
    have hae : (fun x => iterDeriv (extLocalMollify U (ε : ℝ) hε0 u) α x - J.jet α x)
        =ᵐ[volume.restrict K]
          (fun x => mollify (n := n) (ε : ℝ) hε0 (fun z => ζ z * J.jet α z) x
            - ζ x * J.jet α x) := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact hpt x hx
    exact (eLpNorm_congr_ae (p := p) (μ := volume.restrict K) hae).symm

/-- **正交平移变换为等距双射**（`lemma:正交平移变换为等距双射`，行 1055–1104）。

设 `Q` 为 `n` 阶正交矩阵、`x₀ ∈ ℝⁿ`，`T(y) = x₀ + Qᵀy`。则 `T` 是 `ℝⁿ` 到自身的
等距双射，逆为 `T⁻¹(x) = Q(x - x₀)`，两者都是 Lipschitz 常数 `1` 的映射，
且 `T` 是 `ℝⁿ` 上的 `C^∞` 微分同胚。

（Lean 中把正交矩阵实现为线性等距等价 `Q : E ≃ₗᵢ[ℝ] E`，`Qᵀ` 即 `Q.symm`。） -/
theorem lemma_ch05_orthogonal_affine
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => x₀ + Q.symm y
    let Tinv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => Q (x - x₀)
    Isometry T ∧ Function.Bijective T ∧ (∀ x, T (Tinv x) = x) ∧ (∀ y, Tinv (T y) = y) ∧
      LipschitzWith 1 T ∧ LipschitzWith 1 Tinv ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) T ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) Tinv := by
  intro T Tinv
  -- 等距：`|T y₁ - T y₂| = |Qᵀ(y₁-y₂)| = |y₁-y₂|`
  have hiso : Isometry T := by
    rw [isometry_iff_dist_eq]
    intro y₁ y₂
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : T y₁ - T y₂ = Q.symm (y₁ - y₂) := by
      show (x₀ + Q.symm y₁) - (x₀ + Q.symm y₂) = Q.symm (y₁ - y₂)
      rw [add_sub_add_left_eq_sub, ← map_sub]
    rw [h1, Q.symm.norm_map]
  refine ⟨hiso, ?_, ?_, ?_, hiso.lipschitzWith, ?_, ?_, ?_⟩
  · -- 单射 + 满射
    refine ⟨fun y₁ y₂ h => ?_, fun x => ⟨Q (x - x₀), ?_⟩⟩
    · exact Q.symm.injective (by simpa [T] using h)
    · show x₀ + Q.symm (Q (x - x₀)) = x
      rw [LinearIsometryEquiv.symm_apply_apply, add_sub_cancel]
  · -- `T ∘ T⁻¹ = id`
    intro x
    show x₀ + Q.symm (Q (x - x₀)) = x
    rw [LinearIsometryEquiv.symm_apply_apply, add_sub_cancel]
  · -- `T⁻¹ ∘ T = id`
    intro y
    show Q ((x₀ + Q.symm y) - x₀) = y
    rw [add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply]
  · -- `T⁻¹` 是等距
    have hiso' : Isometry Tinv := by
      rw [isometry_iff_dist_eq]
      intro x₁ x₂
      rw [dist_eq_norm, dist_eq_norm]
      have h1 : Tinv x₁ - Tinv x₂ = Q (x₁ - x₂) := by
        show Q (x₁ - x₀) - Q (x₂ - x₀) = Q (x₁ - x₂)
        rw [← map_sub]
        congr 1
        abel
      rw [h1, Q.norm_map]
    exact hiso'.lipschitzWith
  · -- `T` 光滑
    have hlin : ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun y : EuclideanSpace ℝ (Fin n) => Q.symm y) :=
      Q.symm.toContinuousLinearMap.contDiff
    exact contDiff_const.add hlin
  · -- `T⁻¹` 光滑
    have hlin : ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun x : EuclideanSpace ℝ (Fin n) => Q x) :=
      Q.toContinuousLinearMap.contDiff
    exact hlin.comp (contDiff_id.sub contDiff_const)

/-- 笔记 Step 1（行 581--587）的覆盖：
`W_i = V_i ∩ B(0,2R)`（`i ≤ N`）、`W_{N+1} = B(0,2R) ∖ K`、
`W_{N+1+m} = {mR < |x| < (m+2)R}`（`m ≥ 1`）。 -/
noncomputable def corW {N : ℕ} (V : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (K : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ) (j : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  if hj : j < N + 1 then V ⟨j, hj⟩ ∩ Metric.ball 0 (2 * R)
  else if _hj : j = N + 1 then Metric.ball 0 (2 * R) \ K
  else {x | (((j - (N + 1) : ℕ) : ℝ) * R < ‖x‖ ∧
            ‖x‖ < (((j - (N + 1) : ℕ) : ℝ) + 2) * R)}

/-- 行 588：每个 `W_j` 有界。 -/
theorem corW_subset_ball {N : ℕ} {V : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin n))}
    {K : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} (hR : 0 < R) (j : ℕ) :
    corW V K R j ⊆ Metric.ball 0 (((j + 2 : ℕ) : ℝ) * R) := by
  have hmono : (2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by
    have : ((2 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 j
    simpa using this
  have hcast : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
  by_cases h1 : j < N + 1
  · rw [corW, dif_pos h1]
    exact Set.inter_subset_right.trans (Metric.ball_subset_ball (by nlinarith))
  · by_cases h2 : j = N + 1
    · rw [corW, dif_neg h1, dif_pos h2]
      exact Set.sdiff_subset.trans (Metric.ball_subset_ball (by nlinarith))
    · rw [corW, dif_neg h1, dif_neg h2]
      intro x hx
      rw [Metric.mem_ball, dist_zero_right]
      have hle : ((j - (N + 1) : ℕ) : ℝ) + 2 ≤ ((j + 2 : ℕ) : ℝ) := by
        have hsub : j - (N + 1) ≤ j := Nat.sub_le _ _
        have h1' : ((j - (N + 1) : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hsub
        rw [hcast]; linarith
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hR)
      linarith [hx.2]

/-- 行 588：每个 `W_j` 开。 -/
theorem isOpen_corW {N : ℕ} {V : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin n))}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hVo : ∀ i, IsOpen (V i))
    (hK : IsCompact K) (R : ℝ) (j : ℕ) : IsOpen (corW V K R j) := by
  by_cases h1 : j < N + 1
  · rw [corW, dif_pos h1]
    exact (hVo _).inter Metric.isOpen_ball
  · by_cases h2 : j = N + 1
    · rw [corW, dif_neg h1, dif_pos h2]
      exact Metric.isOpen_ball.sdiff hK.isClosed
    · rw [corW, dif_neg h1, dif_neg h2]
      exact (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)

/-- 行 588：`W_j ⊂⊂ ℝⁿ`，即闭包紧。 -/
theorem isCompact_closure_corW {N : ℕ} {V : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin n))}
    {K : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} (hR : 0 < R) (j : ℕ) :
    IsCompact (closure (corW V K R j)) :=
  (Metric.isBounded_ball.subset (corW_subset_ball (K := K) hR j)).isCompact_closure

/-- 行 590--599：`{W_j}` 覆盖 `ℝⁿ`。 -/
theorem subset_iUnion_corW {N : ℕ} {V : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin n))}
    {K : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} (hR : 0 < R)
    (hKR : K ⊆ Metric.ball 0 R) (hcov : K ⊆ ⋃ i, V i) :
    Set.univ ⊆ ⋃ j, corW V K R j := by
  intro x _
  by_cases hxK : x ∈ K
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hxK)
    have hxR : ‖x‖ < R := by
      have := hKR hxK
      rwa [Metric.mem_ball, dist_zero_right] at this
    refine Set.mem_iUnion.mpr ⟨(i : ℕ), ?_⟩
    rw [corW, dif_pos i.isLt]
    exact ⟨hi, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
  · by_cases hx2 : ‖x‖ < 2 * R
    · refine Set.mem_iUnion.mpr ⟨N + 1, ?_⟩
      rw [corW, dif_neg (by omega : ¬ N + 1 < N + 1), dif_pos rfl]
      exact ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith, hxK⟩
    · -- `‖x‖ ≥ 2R`：落在某个环形 `W_{N+1+m}` 内
      set t : ℝ := ‖x‖ / R with ht
      have ht2 : 2 ≤ t := by
        rw [ht, le_div_iff₀ hR]; linarith
      have ht0 : 0 ≤ t := le_trans (by norm_num) ht2
      have hfloor : 2 ≤ ⌊t⌋₊ := Nat.le_floor ht2
      refine Set.mem_iUnion.mpr ⟨N + 1 + (⌊t⌋₊ - 1), ?_⟩
      have hsub : N + 1 + (⌊t⌋₊ - 1) - (N + 1) = ⌊t⌋₊ - 1 := by omega
      have hge : ¬ (N + 1 + (⌊t⌋₊ - 1) < N + 1) := by omega
      have hne : N + 1 + (⌊t⌋₊ - 1) ≠ N + 1 := by omega
      rw [corW, dif_neg hge, dif_neg hne, hsub]
      have h1le : 1 ≤ ⌊t⌋₊ := by omega
      have hfloor' : ((⌊t⌋₊ - 1 : ℕ) : ℝ) + 1 = (⌊t⌋₊ : ℝ) := by
        rw [Nat.cast_sub h1le]; push_cast; ring
      have hfloor'' : ((⌊t⌋₊ - 1 : ℕ) : ℝ) + 2 = (⌊t⌋₊ : ℝ) + 1 := by
        rw [Nat.cast_sub h1le]; push_cast; ring
      constructor
      · have hle : ((⌊t⌋₊ : ℕ) : ℝ) ≤ t := Nat.floor_le ht0
        have hlt : ((⌊t⌋₊ - 1 : ℕ) : ℝ) < t := by nlinarith
        have := mul_lt_mul_of_pos_right hlt hR
        rwa [ht, div_mul_cancel₀ _ hR.ne'] at this
      · have hlt : t < ((⌊t⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one t
        rw [hfloor'']
        calc ‖x‖ = t * R := by rw [ht]; field_simp
          _ < (((⌊t⌋₊ : ℕ) : ℝ) + 1) * R := mul_lt_mul_of_pos_right hlt hR

/-- 行 601：任意有界球只与有限多个 `W_j` 相交，故覆盖局部有限。 -/
theorem disjoint_corW_of_large {N : ℕ} {V : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin n))}
    {K : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ I : Finset ℕ, ∀ i ∉ I, Disjoint (Metric.ball x 1) (corW V K R i) := by
  refine ⟨Finset.range (N + 2 + (Nat.ceil ((‖x‖ + 1) / R) + 1)), ?_⟩
  intro i hi
  rw [Set.disjoint_left]
  intro y hyB hyW
  have hi' : N + 2 + (Nat.ceil ((‖x‖ + 1) / R) + 1) ≤ i := by
    by_contra h
    exact hi (Finset.mem_range.mpr (by omega))
  have h1 : ¬ i < N + 1 := by omega
  have h2 : i ≠ N + 1 := by omega
  rw [corW, dif_neg h1, dif_neg h2] at hyW
  have hyx : ‖y - x‖ < 1 := by
    have h := hyB
    rwa [Metric.mem_ball, dist_eq_norm] at h
  have hy_norm : ‖y‖ ≤ ‖x‖ + 1 := by
    have h : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
      have h2 := norm_add_le x (y - x)
      rwa [add_sub_cancel] at h2
    linarith
  have hm : ‖x‖ + 1 ≤ ((i - (N + 1) : ℕ) : ℝ) * R := by
    have hceil : ((‖x‖ + 1) / R) ≤ ((Nat.ceil ((‖x‖ + 1) / R) : ℕ) : ℝ) := Nat.le_ceil _
    have hceil' : ‖x‖ + 1 ≤ ((Nat.ceil ((‖x‖ + 1) / R) : ℕ) : ℝ) * R := by
      have := mul_le_mul_of_nonneg_right hceil (le_of_lt hR)
      rwa [div_mul_cancel₀ _ hR.ne'] at this
    have hmi : Nat.ceil ((‖x‖ + 1) / R) + 1 ≤ i - (N + 1) := by omega
    have hmi' : ((Nat.ceil ((‖x‖ + 1) / R) + 1 : ℕ) : ℝ) ≤ ((i - (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast hmi
    have hcast : ((Nat.ceil ((‖x‖ + 1) / R) + 1 : ℕ) : ℝ)
        = ((Nat.ceil ((‖x‖ + 1) / R) : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hmi'
    have : ((Nat.ceil ((‖x‖ + 1) / R) : ℕ) : ℝ) * R ≤ ((i - (N + 1) : ℕ) : ℝ) * R :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hR)
    linarith
  linarith [hyW.1, hy_norm]

/-- 行 582：`ℝⁿ ∖ W_j ≠ ∅`（`n ≥ 1`，`W_j` 有界）。 -/
theorem corW_compl_nonempty {N : ℕ} {V : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin n))}
    {K : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} (hR : 0 < R) (hn : 0 < n) (j : ℕ) :
    (corW V K R j)ᶜ.Nonempty := by
  let i : Fin n := ⟨0, hn⟩
  refine ⟨EuclideanSpace.single i ((((j + 2 : ℕ) : ℝ) * R) + 1), ?_⟩
  intro hmem
  have h := corW_subset_ball (K := K) hR j hmem
  rw [Metric.mem_ball, dist_zero_right] at h
  have hnorm : ‖EuclideanSpace.single i ((((j + 2 : ℕ) : ℝ) * R) + 1)‖
      = (((j + 2 : ℕ) : ℝ) * R) + 1 := by
    rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos]
    positivity
  rw [hnorm] at h
  have hpos : 0 ≤ ((j + 2 : ℕ) : ℝ) * R :=
    mul_nonneg (by positivity) (le_of_lt hR)
  linarith

/-- **紧集上的光滑单位分解定理**（`corollary:紧集上的光滑单位分解定理`，行 564--638），
按笔记的证明路线：把 `K` 的有限覆盖扩充为全空间 `{W_j}` 的局部有限开覆盖（Step 1），
应用 `lemma:ch05-光滑单位分解-p7R3`（Step 2），再限制回 `K`（Step 3）。 -/
theorem corollary_ch05_partitionOfUnity_finite
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {N : ℕ} (V : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (hVo : ∀ i, IsOpen (V i)) (hcov : K ⊆ ⋃ i, V i) :
    ∃ ζ : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (ζ i)) ∧
      (∀ i, HasCompactSupport (ζ i)) ∧
      (∀ i, tsupport (ζ i) ⊆ V i) ∧
      (∀ i x, 0 ≤ ζ i x) ∧ (∀ i x, ζ i x ≤ 1) ∧
      (∀ x ∈ K, ∑ i, ζ i x = 1) := by
  classical
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · -- ── 退化情形 `n = 0`（笔记行 434/486 的隐含前提，见 `NOTES_ISSUES` 第 13 条）
    subst hn0
    by_cases hK0 : K.Nonempty
    · obtain ⟨x0, hx0⟩ := hK0
      obtain ⟨i0, hi0⟩ := Set.mem_iUnion.mp (hcov hx0)
      have hVuniv : ∀ i, x0 ∈ V i → V i = Set.univ := by
        intro i _
        refine Set.eq_univ_iff_forall.mpr fun y => ?_
        have : y = x0 := Subsingleton.elim y x0
        rwa [this]
      have hts1 : tsupport (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : ℝ)) = Set.univ := by
        have hsupp : Function.support (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : ℝ))
            = Set.univ := by
          ext y; simp [Function.support]
        simp [tsupport, hsupp]
      have h1c : HasCompactSupport (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : ℝ)) := by
        rw [HasCompactSupport, hts1]; exact isCompact_univ
      have h0c : HasCompactSupport (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℝ)) := by
        rw [HasCompactSupport]
        have hsupp : Function.support (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℝ))
            = (∅ : Set (EuclideanSpace ℝ (Fin 0))) := by
          ext y; simp [Function.support]
        rw [tsupport, hsupp, closure_empty]
        exact isCompact_empty
      refine ⟨fun i => if i = i0 then (fun _ => (1 : ℝ)) else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = i0
        · simp only [if_pos hi]; exact contDiff_const
        · simp only [if_neg hi]; exact contDiff_const
      · intro i
        by_cases hi : i = i0
        · simp only [if_pos hi]; exact h1c
        · simp only [if_neg hi]; exact h0c
      · intro i
        by_cases hi : i = i0
        · simp only [if_pos hi]
          rw [hts1, hVuniv i (by rw [hi]; exact hi0)]
        · simp only [if_neg hi]
          rw [tsupport_zero]; exact Set.empty_subset _
      · intro i x
        by_cases hi : i = i0
        · simp only [if_pos hi]; norm_num
        · simp only [if_neg hi]; norm_num
      · intro i x
        by_cases hi : i = i0
        · simp only [if_pos hi]; norm_num
        · simp only [if_neg hi]; norm_num
      · intro x hx
        rw [Finset.sum_eq_single i0]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ i0) h
    · rw [Set.not_nonempty_iff_eq_empty] at hK0
      refine ⟨fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; exact contDiff_const
      · intro i; exact hasCompactSupport_zero_fun
      · intro i; rw [tsupport_zero]; exact Set.empty_subset _
      · intro i x; norm_num
      · intro i x; norm_num
      · intro x hx; rw [hK0] at hx; exact absurd hx (Set.notMem_empty x)
  · -- ── 主情形 `n ≥ 1`
    have hnpos : 0 < n := hn
    by_cases hK0 : K.Nonempty
    · -- Step 1：取 `R` 与覆盖 `{W_j}`
      obtain ⟨x0, hx0⟩ := hK0
      obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
      have hC0 : 0 ≤ C := (norm_nonneg x0).trans (hC x0 hx0)
      set R : ℝ := C + 1 with hRdef
      have hR : 0 < R := by rw [hRdef]; linarith
      have hKR : K ⊆ Metric.ball 0 R := by
        intro x hx
        rw [Metric.mem_ball, dist_zero_right]
        have := hC x hx
        rw [hRdef]; linarith
      -- Step 2：应用局部有限单位分解引理
      obtain ⟨ψ, hψcd, hψc, hψts, hψ0, hψ1, hψsum, -⟩ :=
        exists_smoothPartitionOfUnity_locallyFinite (n := n) (U := Set.univ)
          (V := corW V K R) isOpen_univ
          (fun j => isOpen_corW hVo hK R j)
          (fun j => isCompact_closure_corW (K := K) hR j)
          (fun j => Set.subset_univ _)
          (subset_iUnion_corW hR hKR hcov)
          (fun j => corW_compl_nonempty (K := K) hR hnpos j)
          (fun x _ => by
            obtain ⟨I, hI⟩ := disjoint_corW_of_large (K := K) (V := V) hR x
            exact ⟨I, Metric.ball x 1, Metric.isOpen_ball,
              Metric.mem_ball_self one_pos, Set.subset_univ _, hI⟩)
      -- Step 3：限制回 `K`
      refine ⟨fun i => ψ (i : ℕ), fun i => hψcd _, fun i => hψc _,
        fun i => (hψts _).trans ?_, fun i x => hψ0 _ _, fun i x => hψ1 _ _, ?_⟩
      · -- `W_i ⊆ V_i`（`i ≤ N`）
        rw [corW, dif_pos i.isLt]
        exact Set.inter_subset_left
      · -- `∑_{i ≤ N} ζ_i = 1` 于 `K` 上
        intro x hx
        have hxR : ‖x‖ < R := by
          have := hKR hx
          rwa [Metric.mem_ball, dist_zero_right] at this
        have hzero : ∀ j : ℕ, N + 1 ≤ j → ψ j x = 0 := by
          intro j hj
          have hxW : x ∉ corW V K R j := by
            by_cases hjeq : j = N + 1
            · rw [corW, dif_neg (by omega), dif_pos hjeq]
              exact fun h => h.2 hx
            · have hjlt : ¬ j < N + 1 := by omega
              rw [corW, dif_neg hjlt, dif_neg hjeq]
              rintro ⟨h1, -⟩
              have hm : 1 ≤ j - (N + 1) := by omega
              have hmR : R ≤ ((j - (N + 1) : ℕ) : ℝ) * R := by
                have : (1 : ℝ) ≤ ((j - (N + 1) : ℕ) : ℝ) := by exact_mod_cast hm
                nlinarith
              linarith
          have hnotsupp : x ∉ Function.support (ψ j) := fun h =>
            hxW ((hψts j) (subset_closure h))
          exact Function.notMem_support.mp hnotsupp
        have htsum : ∑' j, ψ j x = 1 := hψsum x (Set.mem_univ x)
        have hrange : ∑ j ∈ Finset.range (N + 1), ψ j x = 1 := by
          rw [← htsum]
          exact (tsum_eq_sum fun j hj => hzero j (by
            have : j ∉ Finset.range (N + 1) := hj
            simp only [Finset.mem_range, not_lt] at this
            omega)).symm
        rw [Fin.sum_univ_eq_sum_range (fun j => ψ j x) (N + 1)]
        exact hrange
    · rw [Set.not_nonempty_iff_eq_empty] at hK0
      refine ⟨fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; exact contDiff_const
      · intro i; exact hasCompactSupport_zero_fun
      · intro i; rw [tsupport_zero]; exact Set.empty_subset _
      · intro i x; norm_num
      · intro i x; norm_num
      · intro x hx; rw [hK0] at hx; exact absurd hx (Set.notMem_empty x)

end LeanProject.PDE
