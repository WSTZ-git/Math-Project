import MathNote.PDE.WeakDeriv.WkpNormLoc
import MathNote.PDE.WeakDeriv.SobolevInfty

/-!
# 局部 Sobolev 理论的地基（四）：局部 `W^{∞,p}(Ω)` 的度量

对应 LaTeX：`Chapter-05/section-02.tex` 中 `proposition:ch05-Winftyp` 的 (1)：
`\label{proposition:ch05-Winftyp-1}`，局部化的 `d(u,v) = ∑_k 2^{-k}
‖u-v‖_{W^{k,p}(Ω)}/(1+‖u-v‖_{W^{k,p}(Ω)})`。

## 与全局版 `sobolevInftyDist` 的关系

全局版对 `MemSobolevInftyOn p Ω u`（`∀ k, MemWkpOn p k Ω u`）定义 `d`；
这里对**局部**成员性 `extMemSobolevInftyOnLoc p Ω u`（`∀ k, extMemWkpOnLoc p k Ω u`）
定义同形的 `d`。区别只在弱导数的意义（局部 vs 全空间），
度量层面的所有性质（非负、`≤ 2`、对称、三角不等式、`d = 0` 刻画 a.e. 相等）
逐字平移过来，底层的半范数引理换成 `WkpNormLoc.lean` 中的射流版本。

## 与全局版 `MemWkpOn` 的桥（任务 ③）

* **全局 ⟹ 局部**：`extMemWkpOnLoc.of_memWkpOn`（`WeakDerivOn.lean`）已给出
  `MemWkpOn p k Ω u → extMemWkpOnLoc p k Ω u`，无需额外条件。
* **局部 ⟹ 全局**：**一般不成立**。局部弱导数只要求对「支集落在 `Ω` 内」的试验函数
  分部积分，`u` 在 `Ω` 外可以任意（既不要求在 `Ω` 外弱可微，也不要求可积），
  故不能推出全空间弱导数存在。要反向需要额外条件，例如
  `tsupport u ⊆ Ω`（或 `u` 及各阶弱导数在 `Ωᶜ` 上 a.e. 为零）；
  此时可用 `extHasWeakDerivOn.hasWeakDeriv_mul`（`WeakDerivOn.lean:430`）
  沿光滑截断把局部弱导数升级为 `HasWeakDeriv`，再逐阶拼成 `MemWkpOn`。
  本库**尚未打包**这一步，故此处不给反向定理。

## 完备性（已补，见 `WeakDeriv/SobolevInftyLocComplete.lean`）

`d`-Cauchy 列的收敛性（即命题 5.6 (1) 的完备性）已在
`WeakDeriv/SobolevInftyLocComplete.lean` 中证明（零 `sorry`）：

* `exists_tendsto_sobolevInftyDistLoc`：`d`-Cauchy 列在局部 `W^{∞,p}(Ω)` 中收敛；
* `tendsto_sobolevInftyDistLoc_iff`：`d` 收敛 ⟺ 各阶 `wkpENormLoc` 收敛；
* `sobolevInftyDistLoc_eq_zero_of_ae_eq`：`d = 0` 的反方向（a.e. 相等 ⟹ `d = 0`）；
* `ae_eq_of_tendsto_sobolevInftyDistLoc`：`d` 极限在 a.e. 意义下的唯一性。

因此 `sobolevInftyDistLoc` 是完备的伪度量：命题 5.6 (1) 的度量部分与**完备性部分**
均已形式化（`1 ≤ p`，含 `p = ∞`）。
-/

open MeasureTheory
open scoped Topology ENNReal

set_option maxHeartbeats 4000000

namespace LeanProject.PDE

variable {n : ℕ}

/-- 射流沿指标的函数相等搬运不改变半范数。 -/
theorem wkpENormLocJet_cast {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u u' : EuclideanSpace ℝ (Fin n) → ℝ} (h : u = u') (J : ExtWkpJet p k Ω u) :
    wkpENormLocJet p k Ω (h ▸ J) = wkpENormLocJet p k Ω J := by
  cases h
  rfl

namespace ExtWkpJet

/-- 射流的减法。 -/
noncomputable def sub {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hp : 1 ≤ p)
    (J : ExtWkpJet p k Ω u) (J' : ExtWkpJet p k Ω v) : ExtWkpJet p k Ω (u - v) where
  jet is := fun x => J.jet is x - J'.jet is x
  nil := by
    rw [J.nil, J'.nil]
    rfl
  memLp is his := (J.memLp is his).sub (J'.memLp is his)
  step is i hle :=
    extHasWeakDerivOn.sub (J.locallyIntegrableOn hp (Nat.le_of_succ_le hle))
      (J'.locallyIntegrableOn hp (Nat.le_of_succ_le hle)) (J.locallyIntegrableOn hp hle)
      (J'.locallyIntegrableOn hp hle) (J.step is i hle) (J'.step is i hle)

end ExtWkpJet

/-- 局部 `W^{∞,p}(Ω)`：所有阶都属于局部 `W^{k,p}(Ω)`。 -/
def extMemSobolevInftyOnLoc (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ k : ℕ, extMemWkpOnLoc p k Ω u

/-- 局部 `W^{k,p}(Ω)` 对减法封闭（`1 ≤ p`）。 -/
theorem extMemWkpOnLoc.sub {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hp : 1 ≤ p)
    (hu : extMemWkpOnLoc p k Ω u) (hv : extMemWkpOnLoc p k Ω v) :
    extMemWkpOnLoc p k Ω (u - v) :=
  ((extWkpJetOf hu).sub hp (extWkpJetOf hv)).extMemWkpOnLoc

/-- 局部 `W^{k,p}(Ω)` 对取负封闭（`1 ≤ p`）。 -/
theorem extMemWkpOnLoc.neg {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hp : 1 ≤ p) (hu : extMemWkpOnLoc p k Ω u) :
    extMemWkpOnLoc p k Ω (-u) :=
  ((extWkpJetOf hu).neg hp).extMemWkpOnLoc

/-- 局部 `W^{k,p}(Ω)` 对取负封闭（反向，`1 ≤ p`）。 -/
theorem extMemWkpOnLoc.neg_iff {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hp : 1 ≤ p) :
    extMemWkpOnLoc p k Ω (-u) ↔ extMemWkpOnLoc p k Ω u := by
  constructor
  · intro h
    have h2 : extMemWkpOnLoc p k Ω (- -u) := h.neg hp
    simpa using h2
  · exact fun h => h.neg hp

/-! ## 截断半范数 -/

/-- 截断的局部半范数：不在局部 `W^{k,p}(Ω)` 中时取 `0`。 -/
noncomputable def wkpENormLocNat (p : ℝ≥0∞) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ := by
  classical
  exact if h : extMemWkpOnLoc p k Ω u then wkpENormLoc p k Ω u h else 0

theorem wkpENormLocNat_of_mem {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : extMemWkpOnLoc p k Ω u) :
    wkpENormLocNat p k Ω u = wkpENormLoc p k Ω u h := by
  classical
  unfold wkpENormLocNat
  exact dite_eq_left h


theorem wkpENormLocNat_lt_top {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : extMemWkpOnLoc p k Ω u) :
    wkpENormLocNat p k Ω u < ⊤ := by
  rw [wkpENormLocNat_of_mem h]
  exact wkpENormLocJet_lt_top _

/-- 局部半范数只依赖成员性证明的选取。 -/
theorem wkpENormLoc_congr {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) (hp : 1 ≤ p)
    (h h' : extMemWkpOnLoc p k Ω u) :
    wkpENormLoc p k Ω u h = wkpENormLoc p k Ω u h' :=
  wkpENormLocJet_eq hΩ hp _ _

/-! ## 局部度量 -/

/-- 局部度量的第 `k` 项 `x/(1+x)`。 -/
noncomputable def sobolevInftyTermLoc (p : ℝ≥0∞) (k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  let x := (wkpENormLocNat p k Ω w).toReal
  x / (1 + x)

/-- 成员处第 `k` 项的显式形式。 -/
theorem sobolevInftyTermLoc_eq_div {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : extMemWkpOnLoc p k Ω w) :
    sobolevInftyTermLoc p k Ω w =
      (wkpENormLoc p k Ω w h).toReal / (1 + (wkpENormLoc p k Ω w h).toReal) := by
  rw [sobolevInftyTermLoc, wkpENormLocNat_of_mem h]

/-- **局部 `W^{∞,p}(Ω)` 的度量**：`d(u,v) = ∑_k 2^{-k} ‖u-v‖_{W^{k,p}(Ω)}/(1+‖u-v‖)`。

对应 `\label{proposition:ch05-Winftyp-1}` 中给出的度量在局部弱导数层上的版本。
完备性（`d`-Cauchy 列收敛）见
`SobolevInftyLocComplete.exists_tendsto_sobolevInftyDistLoc`。 -/
noncomputable def sobolevInftyDistLoc (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (u - v)

theorem sobolevInftyTermLoc_nonneg (p : ℝ≥0∞) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) : 0 ≤ sobolevInftyTermLoc p k Ω w := by
  rw [sobolevInftyTermLoc]
  have hx : 0 ≤ (wkpENormLocNat p k Ω w).toReal := ENNReal.toReal_nonneg
  positivity

theorem sobolevInftyTermLoc_le_one (p : ℝ≥0∞) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) : sobolevInftyTermLoc p k Ω w ≤ 1 := by
  rw [sobolevInftyTermLoc]
  set x := (wkpENormLocNat p k Ω w).toReal with hx
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  rw [div_le_one (by linarith)]
  linarith

/-- `2^{-k}·term` 构成的级数可和。 -/
theorem summable_sobolevInftyTermLoc (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω w) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1))
  · exact mul_nonneg (pow_nonneg (by norm_num) _) (sobolevInftyTermLoc_nonneg _ _ _ _)
  · exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (sobolevInftyTermLoc_le_one _ _ _ _)

theorem sobolevInftyDistLoc_nonneg (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : 0 ≤ sobolevInftyDistLoc p Ω u v :=
  tsum_nonneg fun k =>
    mul_nonneg (pow_nonneg (by norm_num) _) (sobolevInftyTermLoc_nonneg _ _ _ _)

/-- 局部 `d` 被 `2` 控制。 -/
theorem sobolevInftyDistLoc_le_two (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : sobolevInftyDistLoc p Ω u v ≤ 2 := by
  have hgeo : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  calc sobolevInftyDistLoc p Ω u v
      ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
        refine Summable.tsum_le_tsum (fun k => ?_) (summable_sobolevInftyTermLoc p Ω (u - v)) hgeo
        exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (sobolevInftyTermLoc_le_one _ _ _ _)
    _ = 2 := by
        rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
        norm_num

/-! ## 对称性 -/

/-- 局部半范数在 `w ↦ -w` 下不变。 -/
theorem wkpENormLoc_neg_eq {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) (hp : 1 ≤ p)
    (h : extMemWkpOnLoc p k Ω w) (h' : extMemWkpOnLoc p k Ω (-w)) :
    wkpENormLoc p k Ω (-w) h' = wkpENormLoc p k Ω w h := by
  calc wkpENormLoc p k Ω (-w) h'
      = wkpENormLocJet p k Ω (extWkpJetOf h') := rfl
    _ = wkpENormLocJet p k Ω ((extWkpJetOf h).neg hp) := wkpENormLocJet_eq hΩ hp _ _
    _ = wkpENormLocJet p k Ω (extWkpJetOf h) := wkpENormLocJet_neg hp _
    _ = wkpENormLoc p k Ω w h := rfl

/-- 局部半范数在交换差的两个自变量下不变。 -/
theorem wkpENormLoc_sub_comm {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) (hp : 1 ≤ p)
    (huv : extMemWkpOnLoc p k Ω (u - v)) (hvu : extMemWkpOnLoc p k Ω (v - u)) :
    wkpENormLoc p k Ω (u - v) huv = wkpENormLoc p k Ω (v - u) hvu := by
  have hfun : -(u - v) = (v - u) := by funext x; simp
  calc wkpENormLoc p k Ω (u - v) huv
      = wkpENormLocJet p k Ω (extWkpJetOf huv) := rfl
    _ = wkpENormLocJet p k Ω ((extWkpJetOf huv).neg hp) := (wkpENormLocJet_neg hp _).symm
    _ = wkpENormLocJet p k Ω (hfun ▸ (extWkpJetOf huv).neg hp) := (wkpENormLocJet_cast hfun _).symm
    _ = wkpENormLocJet p k Ω (extWkpJetOf hvu) := (wkpENormLocJet_eq hΩ hp _ _).symm
    _ = wkpENormLoc p k Ω (v - u) hvu := rfl

/-- 局部度量的第 `k` 项对称。 -/
theorem sobolevInftyTermLoc_sub_comm {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hp : 1 ≤ p) (hu : extMemWkpOnLoc p k Ω u)
    (hv : extMemWkpOnLoc p k Ω v) :
    sobolevInftyTermLoc p k Ω (u - v) = sobolevInftyTermLoc p k Ω (v - u) := by
  have huv : extMemWkpOnLoc p k Ω (u - v) := hu.sub hp hv
  have hvu : extMemWkpOnLoc p k Ω (v - u) := hv.sub hp hu
  rw [sobolevInftyTermLoc, sobolevInftyTermLoc, wkpENormLocNat_of_mem huv,
    wkpENormLocNat_of_mem hvu, wkpENormLoc_sub_comm hΩ hp huv hvu]

/-- **对称性**：`d(u,v) = d(v,u)`。 -/
theorem sobolevInftyDistLoc_comm {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hp : 1 ≤ p) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : extMemSobolevInftyOnLoc p Ω u) (hv : extMemSobolevInftyOnLoc p Ω v) :
    sobolevInftyDistLoc p Ω u v = sobolevInftyDistLoc p Ω v u := by
  unfold sobolevInftyDistLoc
  exact tsum_congr fun k => by
    rw [sobolevInftyTermLoc_sub_comm hΩ hp (hu k) (hv k)]

/-! ## 三角不等式 -/

/-- **三角不等式的半范数层**：`‖u-w‖ ≤ ‖u-v‖ + ‖v-w‖`。 -/
theorem wkpENormLocJet_sub_le {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v w : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) (hp : 1 ≤ p)
    (Juv : ExtWkpJet p k Ω (u - v)) (Jvw : ExtWkpJet p k Ω (v - w))
    (Juw : ExtWkpJet p k Ω (u - w)) :
    wkpENormLocJet p k Ω Juw ≤ wkpENormLocJet p k Ω Juv + wkpENormLocJet p k Ω Jvw := by
  have hfun : (u - v) + (v - w) = (u - w) := by funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hsame : wkpENormLocJet p k Ω Juw
      = wkpENormLocJet p k Ω (hfun ▸ (Juv.add hp Jvw)) :=
    wkpENormLocJet_eq hΩ hp Juw _
  rw [hsame, wkpENormLocJet_cast hfun]
  exact wkpENormLocJet_add_le hp Juv Jvw

/-- **三角不等式的项层**。 -/
theorem sobolevInftyTermLoc_triangle {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hp : 1 ≤ p) (hu : extMemWkpOnLoc p k Ω u)
    (hv : extMemWkpOnLoc p k Ω v) (hw : extMemWkpOnLoc p k Ω w) :
    sobolevInftyTermLoc p k Ω (u - w) ≤
      sobolevInftyTermLoc p k Ω (u - v) + sobolevInftyTermLoc p k Ω (v - w) := by
  have huw : extMemWkpOnLoc p k Ω (u - w) := hu.sub hp hw
  have huv : extMemWkpOnLoc p k Ω (u - v) := hu.sub hp hv
  have hvw : extMemWkpOnLoc p k Ω (v - w) := hv.sub hp hw
  have hle : wkpENormLoc p k Ω (u - w) huw ≤
      wkpENormLoc p k Ω (u - v) huv + wkpENormLoc p k Ω (v - w) hvw :=
    wkpENormLocJet_sub_le hΩ hp _ _ _
  have hfin1 : wkpENormLoc p k Ω (u - v) huv ≠ ⊤ := (wkpENormLocJet_lt_top _).ne
  have hfin2 : wkpENormLoc p k Ω (v - w) hvw ≠ ⊤ := (wkpENormLocJet_lt_top _).ne
  have htoReal : (wkpENormLoc p k Ω (u - w) huw).toReal ≤
      (wkpENormLoc p k Ω (u - v) huv).toReal + (wkpENormLoc p k Ω (v - w) hvw).toReal := by
    calc (wkpENormLoc p k Ω (u - w) huw).toReal
        ≤ (wkpENormLoc p k Ω (u - v) huv + wkpENormLoc p k Ω (v - w) hvw).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hle
      _ = (wkpENormLoc p k Ω (u - v) huv).toReal +
            (wkpENormLoc p k Ω (v - w) hvw).toReal := ENNReal.toReal_add hfin1 hfin2
  rw [sobolevInftyTermLoc_eq_div huw, sobolevInftyTermLoc_eq_div huv,
    sobolevInftyTermLoc_eq_div hvw]
  exact div_one_add_le_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    htoReal

/-- **三角不等式**：`d(u,w) ≤ d(u,v) + d(v,w)`。 -/
theorem sobolevInftyDistLoc_triangle {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hp : 1 ≤ p) {u v w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : extMemSobolevInftyOnLoc p Ω u) (hv : extMemSobolevInftyOnLoc p Ω v)
    (hw : extMemSobolevInftyOnLoc p Ω w) :
    sobolevInftyDistLoc p Ω u w ≤ sobolevInftyDistLoc p Ω u v +
      sobolevInftyDistLoc p Ω v w := by
  have hsum1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (u - v)) :=
    summable_sobolevInftyTermLoc p Ω (u - v)
  have hsum2 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (v - w)) :=
    summable_sobolevInftyTermLoc p Ω (v - w)
  have hsum3 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (u - w)) :=
    summable_sobolevInftyTermLoc p Ω (u - w)
  rw [sobolevInftyDistLoc, sobolevInftyDistLoc, sobolevInftyDistLoc,
    ← Summable.tsum_add hsum1 hsum2]
  refine Summable.tsum_le_tsum (fun k => ?_) hsum3 (hsum1.add hsum2)
  have hpow : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  calc (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (u - w)
      ≤ (1 / 2 : ℝ) ^ k * (sobolevInftyTermLoc p k Ω (u - v) +
          sobolevInftyTermLoc p k Ω (v - w)) :=
        mul_le_mul_of_nonneg_left
          (sobolevInftyTermLoc_triangle hΩ hp (hu k) (hv k) (hw k)) hpow
    _ = (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (u - v) +
          (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (v - w) := mul_add _ _ _

/-! ## `d(u,v) = 0` 与 a.e. 相等 -/

/-- **`d(u,v) = 0` 推出 `u = v` a.e.（在 `Ω` 上）**。 -/
theorem ae_eq_of_sobolevInftyDistLoc_eq_zero {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hp : 1 ≤ p) (hp0 : p ≠ 0) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : extMemSobolevInftyOnLoc p Ω u) (hv : extMemSobolevInftyOnLoc p Ω v)
    (h : sobolevInftyDistLoc p Ω u v = 0) :
    u =ᵐ[volume.restrict Ω] v := by
  rw [sobolevInftyDistLoc] at h
  have hsum : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * sobolevInftyTermLoc p k Ω (u - v)) :=
    summable_sobolevInftyTermLoc p Ω (u - v)
  have hterm0 : sobolevInftyTermLoc p 0 Ω (u - v) = 0 := by
    have hle := hsum.sum_le_tsum ({0} : Finset ℕ)
      (fun i _ => mul_nonneg (pow_nonneg (by norm_num) _) (sobolevInftyTermLoc_nonneg _ _ _ _))
    simp only [Finset.sum_singleton, pow_zero, one_mul] at hle
    rw [h] at hle
    linarith [sobolevInftyTermLoc_nonneg p 0 Ω (u - v)]
  have hmem : extMemWkpOnLoc p 0 Ω (u - v) := (hu 0).sub hp (hv 0)
  have hz : wkpENormLoc p 0 Ω (u - v) hmem = 0 := by
    rw [sobolevInftyTermLoc_eq_div hmem] at hterm0
    have hx0 : 0 ≤ (wkpENormLoc p 0 Ω (u - v) hmem).toReal := ENNReal.toReal_nonneg
    have hx : (wkpENormLoc p 0 Ω (u - v) hmem).toReal = 0 :=
      (div_one_add_eq_zero_iff hx0).mp hterm0
    rcases (ENNReal.toReal_eq_zero_iff _).mp hx with h' | h'
    · exact h'
    · exact absurd h' (wkpENormLocJet_lt_top _).ne
  rw [wkpENormLoc] at hz
  rw [wkpENormLocJet_zero_eq] at hz
  have hsub : (u - v) =ᵐ[volume.restrict Ω] 0 := (eLpNorm_eq_zero_iff hp0).mp hz
  filter_upwards [hsub] with x hx
  rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hx
  exact hx

/-! ## 完备性的四步路线（已在 `SobolevInftyLocComplete.lean` 实现） -/

/-!
## 完备性的四步路线（已在 `SobolevInftyLocComplete.lean` 实现）

命题 5.6 (1) 的**完备性**（`d`-Cauchy 列收敛）已证明，主定理是
`SobolevInftyLocComplete.exists_tendsto_sobolevInftyDistLoc`。四步路线与对应的定理：

1. **`d`-Cauchy ⟹ 每阶半范数 Cauchy**：已完成，
   `cauchy_wkpENormLocJet_of_cauchy_sobolevInftyDistLoc`（实值半范数形式）与
   `cauchy_eLpNorm_jet_of_cauchy_sobolevInftyDistLoc`（`eLpNorm` 分量形式）。
2. **各阶弱导数在 `Lᵖ(Ω)` 中 Cauchy，用 `Lᵖ` 完备性取极限**：已补，
   `Tools/LpComplete.lean` 的 `exists_memLp_tendsto_eLpNorm_of_cauchy` 与
   `exists_memLp_tendsto_eLpNorm_of_cauchy_ae`（经 `MemLp.toLp` 接入
   `MeasureTheory.Lp` 的 `CompleteSpace`，再用
   `Lp.tendsto_Lp_iff_tendsto_eLpNorm''` 取回函数代表；对 `1 ≤ p` 含 `p = ∞` 统一成立）。
3. **相容性（关键）**：极限 `g_α` 必须是极限函数 `U` 的局部弱导数。
   已补**极限封闭性** `extHasWeakDerivOn.of_tendsto_eLpNorm`：对 `volume.restrict Ω`
   用 `eLpNorm` 形式的 Hölder 不等式（`eLpNorm_smul_le_mul_eLpNorm` 配
   `ENNReal.conjExponent`）把 `Lᵖ(Ω)` 收敛转成与试验函数的积分收敛。
   `LocalUniqueness.lean` 的
   `extHasWeakDerivOn.congr_of_integral_eq`、`extHasWeakDerivOn.ae_eq_restrict`
   仍用于射流之间的比较。
4. **打包与 `d` 收敛**：已完成，`exists_extWkpJet_limit` 把极限函数打包成
   `ExtWkpJet`（`[]` 阶强制取 `U`，`step` 由第 3 步得到），再用
   `tendsto_sobolevInftyDistLoc_iff` 的反向给出 `d(u_m,U) → 0`。
-/

end LeanProject.PDE
