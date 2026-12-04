import Mathlib
import MathNote.PDE.WeakDeriv.SobolevBasic
import MathNote.PDE.WeakDeriv.WkpNormCompare

/-!
# 无穷阶 Sobolev 空间 `W^{∞,p}(Ω)` 上的度量（命题 5.6 (1)(2)）

对应 LaTeX：`Chapter-05/section-02.tex` 中 `proposition:ch05-Winftyp`。

本文件在 `MemSobolevInftyOn p Ω u = ∀ k, MemWkpOn p k Ω u`（`SobolevBasic.lean`）
之上定义命题 5.6 中的度量

`d(u,v) = ∑_k 2^{-k} · ‖u-v‖_{W^{k,p}} / (1 + ‖u-v‖_{W^{k,p}})`，

并证明它满足（伪）度量的公理：非负、对称、三角不等式、`d(u,v)=0`
刻画 a.e. 相等，以及「`d` 收敛 ⟺ 各阶 `W^{k,p}` 半范数收敛」。

## 与 LaTeX 的差别（如实记录）

* LaTeX 中 `‖·‖_{W^{k,p}}` 是范数；本库的 `wkpENorm` 是等价的和式半范数，
  且只在 `MemWkpOn` 的成员上有定义，因此这里引入截断版本 `wkpENormNat`
  （非成员取 `0`）。在成员处两者一致（`wkpENormNat_of_mem`）。
* 命题 5.6 (1) 的**完备性**部分已在本库完成，但建立在**局部**弱导数层
  `extMemSobolevInftyOnLoc`（`WeakDeriv/SobolevInftyLocComplete.lean` 的
  `exists_tendsto_sobolevInftyDistLoc`）上：`MemWkpOn` 用的是全局弱导数，
  而 `d` 只控制 `Ω` 内的 `L^p` 行为，完备性只需要后者。
-/

open MeasureTheory Filter Classical
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 弱导数在 a.e. 相等下的不变性 -/

/-- 多指标弱导数的负：`D^α(-u) = -D^αu`。 -/
theorem HasWeakDerivMulti.neg {u g : EuclideanSpace ℝ (Fin n) → ℝ} {is : MultiIndex n}
    (h : HasWeakDerivMulti u is g) : HasWeakDerivMulti (-u) is (-g) := by
  induction is generalizing g with
  | nil =>
      have hg : g = u := h
      rw [hg]
      rfl
  | cons i is ih =>
      obtain ⟨h', hh', hg'⟩ := h
      exact ⟨-h', ih hh', hg'.neg⟩

/-- **多指标弱导数在函数 a.e. 相等下的唯一性**：若 `u₁ =ᵐ u₂`，
则同一多指标的任意两个弱导数代表 a.e. 相等。 -/
theorem HasWeakDerivMulti.ae_eq_of_ae_eq {u₁ u₂ g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {is : MultiIndex n} (hu : u₁ =ᵐ[volume] u₂)
    (h₁ : HasWeakDerivMulti u₁ is g₁) (h₂ : HasWeakDerivMulti u₂ is g₂) :
    g₁ =ᵐ[volume] g₂ := by
  induction is generalizing g₁ g₂ with
  | nil =>
      have e1 : g₁ = u₁ := h₁
      have e2 : g₂ = u₂ := h₂
      rw [e1, e2]
      exact hu
  | cons i is ih =>
      obtain ⟨h₁', hh₁, hg₁⟩ := h₁
      obtain ⟨h₂', hh₂, hg₂⟩ := h₂
      have hh : h₁' =ᵐ[volume] h₂' := ih hh₁ hh₂
      exact (hg₁.congr hh (Filter.EventuallyEq.refl _ g₁)).ae_eq hg₂

/-- 半范数在负数下不变：`‖-u‖_{W^{k,p}} = ‖u‖_{W^{k,p}}`。 -/
theorem wkpENorm_neg {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k Ω u) :
    wkpENorm p k Ω (-u) h.neg = wkpENorm p k Ω u h := by
  rw [wkpENorm_eq_sum h.neg, wkpENorm_eq_sum h]
  refine Finset.sum_congr rfl ?_
  intro is his
  have hlen : is.length ≤ k := mem_listsUpTo.mp his
  rw [wkpTerm, wkpTerm, dif_pos hlen, dif_pos hlen]
  have h₁ : HasWeakDerivMulti (-u) is (Classical.choose (h.neg is hlen)) :=
    (Classical.choose_spec (h.neg is hlen)).1
  have h₂ : HasWeakDerivMulti (-u) is (-(Classical.choose (h is hlen))) :=
    (Classical.choose_spec (h is hlen)).1.neg
  rw [eLpNorm_congr_ae (ae_restrict_of_ae (HasWeakDerivMulti.ae_eq h₁ h₂)), eLpNorm_neg]

/-- **半范数只依赖函数在 a.e. 意义下的类**。 -/
theorem wkpENorm_congr_ae {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h₁ : MemWkpOn p k Ω u₁) (h₂ : MemWkpOn p k Ω u₂)
    (hu : u₁ =ᵐ[volume] u₂) : wkpENorm p k Ω u₁ h₁ = wkpENorm p k Ω u₂ h₂ := by
  rw [wkpENorm_eq_sum h₁, wkpENorm_eq_sum h₂]
  refine Finset.sum_congr rfl ?_
  intro is his
  have hlen : is.length ≤ k := mem_listsUpTo.mp his
  rw [wkpTerm, wkpTerm, dif_pos hlen, dif_pos hlen]
  exact eLpNorm_congr_ae (ae_restrict_of_ae (HasWeakDerivMulti.ae_eq_of_ae_eq hu
    (Classical.choose_spec (h₁ is hlen)).1 (Classical.choose_spec (h₂ is hlen)).1))

/-- **半范数的三角不等式（差的形式）**：`‖u-w‖ ≤ ‖u-v‖ + ‖v-w‖`。 -/
theorem wkpENorm_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v w : EuclideanSpace ℝ (Fin n) → ℝ}
    (huv : MemWkpOn p k Ω (u - v)) (hvw : MemWkpOn p k Ω (v - w))
    (huw : MemWkpOn p k Ω (u - w)) :
    wkpENorm p k Ω (u - w) huw ≤ wkpENorm p k Ω (u - v) huv + wkpENorm p k Ω (v - w) hvw := by
  have hfun : (u - w) =ᵐ[volume] ((u - v) + (v - w)) := by
    filter_upwards with x
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [wkpENorm_congr_ae huw (huv.add hvw) hfun]
  exact wkpENorm_add_le hp huv hvw

/-! ## 截断半范数 -/

/-- 截断的 `W^{k,p}` 半范数：不在 `W^{k,p}(Ω)` 中时取 `0`。

这样 `u - v` 可以无条件代入，代价是要在成员处用 `wkpENormNat_of_mem` 换算。 -/
noncomputable def wkpENormNat (p : ℝ≥0∞) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  if h : MemWkpOn p k Ω u then wkpENorm p k Ω u h else 0

theorem wkpENormNat_of_mem {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k Ω u) :
    wkpENormNat p k Ω u = wkpENorm p k Ω u h := by
  rw [wkpENormNat, dif_pos h]

theorem wkpENormNat_lt_top {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k Ω u) :
    wkpENormNat p k Ω u < ⊤ := by
  rw [wkpENormNat_of_mem h]
  exact wkpENorm_lt_top h

/-- 成员之间的差：截断半范数就是真半范数。 -/
theorem wkpENormNat_sub {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u) (hv : MemWkpOn p k Ω v) :
    wkpENormNat p k Ω (u - v) = wkpENorm p k Ω (u - v) (hu.sub hv) :=
  wkpENormNat_of_mem _

/-! ## 距离函数 -/

/-- 距离的第 `k` 项 `x/(1+x)`，其中 `x = ‖w‖_{W^{k,p}}`。 -/
noncomputable def sobolevInftyTerm (p : ℝ≥0∞) (k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  let x := (wkpENormNat p k Ω w).toReal
  x / (1 + x)

/-- **命题 5.6 的度量**：`d(u,v) = ∑_k 2^{-k} ‖u-v‖_{W^{k,p}}/(1+‖u-v‖_{W^{k,p}})`。

对应 LaTeX：`Chapter-05/section-02.tex` 中 `proposition:ch05-Winftyp` 的 (1)，
即 `\label{proposition:ch05-Winftyp-1}`：`W^{∞,p}(U)` 是 Fréchet 空间，
其度量可取上面的 `d`。本文件证明这一条的**度量部分**（非负、对称、三角不等式、
`d ≤ 2`、`d` 收敛 ⟺ 各阶半范数收敛、极限 a.e. 唯一）；
**完备性部分**（`d`-Cauchy 列收敛）在**局部**弱导数层
（`WeakDeriv/SobolevInftyLocComplete.lean` 的
`exists_tendsto_sobolevInftyDistLoc`）中证明；全局 `MemWkpOn` 层的完备性
与局部层的关系见 `Status`。 -/
noncomputable def sobolevInftyDist (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ k * sobolevInftyTerm p k Ω (u - v)

theorem sobolevInftyTerm_nonneg (p : ℝ≥0∞) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) : 0 ≤ sobolevInftyTerm p k Ω w := by
  rw [sobolevInftyTerm]
  have hx : 0 ≤ (wkpENormNat p k Ω w).toReal := ENNReal.toReal_nonneg
  positivity

theorem sobolevInftyTerm_le_one (p : ℝ≥0∞) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) : sobolevInftyTerm p k Ω w ≤ 1 := by
  rw [sobolevInftyTerm]
  set x := (wkpENormNat p k Ω w).toReal with hx
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  rw [div_le_one (by linarith)]
  linarith

/-- `x ↦ x/(1+x)` 在 `[0,∞)` 上严格单调。 -/
theorem div_one_add_lt {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : x / (1 + x) < y / (1 + y) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- `x ↦ x/(1+x)` 在 `[0,∞)` 上单调。 -/
theorem div_one_add_le {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : x / (1 + x) ≤ y / (1 + y) := by
  rcases eq_or_lt_of_le h with heq | hlt
  · rw [heq]
  · exact le_of_lt (div_one_add_lt hx hlt)

/-- `x ↦ x/(1+x)` 只在 `x = 0` 处为零（`x ≥ 0`）。 -/
theorem div_one_add_eq_zero_iff {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases (div_eq_zero_iff.mp h) with h' | h'
    · exact h'
    · linarith
  · intro h
    rw [h]
    simp

/-- `φ(x) = x/(1+x)` 的次可加性。 -/
theorem div_one_add_le_add {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ≤ y + z) : x / (1 + x) ≤ y / (1 + y) + z / (1 + z) := by
  have h1 : x / (1 + x) ≤ (y + z) / (1 + (y + z)) := div_one_add_le hx h
  have h2 : (y + z) / (1 + (y + z)) = y / (1 + y + z) + z / (1 + y + z) := by
    have hden : (1 : ℝ) + (y + z) = 1 + y + z := by ring
    rw [hden, add_div]
  have h3 : y / (1 + y + z) ≤ y / (1 + y) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h4 : z / (1 + y + z) ≤ z / (1 + z) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  calc x / (1 + x) ≤ (y + z) / (1 + (y + z)) := h1
    _ = y / (1 + y + z) + z / (1 + y + z) := h2
    _ ≤ y / (1 + y) + z / (1 + z) := add_le_add h3 h4

/-- 由 `x/(1+x) < ε/(1+ε)` 反解 `x < ε`。 -/
theorem lt_of_div_one_add_lt {x ε : ℝ} (_hx : 0 ≤ x) (hε : 0 < ε)
    (h : x / (1 + x) < ε / (1 + ε)) : x < ε := by
  by_contra hcon
  push Not at hcon
  exact absurd h (not_lt.mpr (div_one_add_le hε.le hcon))

/-- 第 `k` 项为零等价于半范数为零。 -/
theorem sobolevInftyTerm_eq_zero_iff {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemWkpOn p k Ω w) :
    sobolevInftyTerm p k Ω w = 0 ↔ wkpENorm p k Ω w h = 0 := by
  rw [sobolevInftyTerm, wkpENormNat_of_mem h, div_one_add_eq_zero_iff ENNReal.toReal_nonneg,
    ENNReal.toReal_eq_zero_iff, or_iff_left (wkpENorm_lt_top h).ne]

/-- `2^{-k}·term` 构成的级数可和（被几何级数控制）。 -/
theorem summable_sobolevInftyTerm (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * sobolevInftyTerm p k Ω w) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1))
  · exact mul_nonneg (pow_nonneg (by norm_num) _) (sobolevInftyTerm_nonneg _ _ _ _)
  · exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (sobolevInftyTerm_le_one _ _ _ _)

theorem sobolevInftyDist_nonneg (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : 0 ≤ sobolevInftyDist p Ω u v :=
  tsum_nonneg fun k => mul_nonneg (pow_nonneg (by norm_num) _) (sobolevInftyTerm_nonneg _ _ _ _)

/-- `d` 被 `2` 控制。 -/
theorem sobolevInftyDist_le_two (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : sobolevInftyDist p Ω u v ≤ 2 := by
  have hgeo : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  calc sobolevInftyDist p Ω u v
      ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
        refine Summable.tsum_le_tsum (fun k => ?_) (summable_sobolevInftyTerm p Ω (u - v)) hgeo
        exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (sobolevInftyTerm_le_one _ _ _ _)
    _ = 2 := by
        rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
        norm_num

/-- **对称性的一步**：`term(u-v) = term(v-u)`。 -/
theorem sobolevInftyTerm_sub_comm {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u) (hv : MemWkpOn p k Ω v) :
    sobolevInftyTerm p k Ω (u - v) = sobolevInftyTerm p k Ω (v - u) := by
  rw [sobolevInftyTerm, sobolevInftyTerm, wkpENormNat_sub hu hv, wkpENormNat_sub hv hu]
  have hvu : MemWkpOn p k Ω (v - u) := hv.sub hu
  have hneg : MemWkpOn p k Ω (-(u - v)) := (hu.sub hv).neg
  have hfun : (v - u) =ᵐ[volume] (-(u - v)) := by
    filter_upwards with x
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  rw [wkpENorm_congr_ae hvu hneg hfun, wkpENorm_neg]

theorem sobolevInftyDist_comm {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemSobolevInftyOn p Ω u)
    (hv : MemSobolevInftyOn p Ω v) : sobolevInftyDist p Ω u v = sobolevInftyDist p Ω v u := by
  unfold sobolevInftyDist
  exact tsum_congr fun k => by rw [sobolevInftyTerm_sub_comm (hu k) (hv k)]

/-- **三角不等式**：`d(u,w) ≤ d(u,v) + d(v,w)`。 -/
theorem sobolevInftyDist_triangle {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemSobolevInftyOn p Ω u) (hv : MemSobolevInftyOn p Ω v)
    (hw : MemSobolevInftyOn p Ω w) :
    sobolevInftyDist p Ω u w ≤ sobolevInftyDist p Ω u v + sobolevInftyDist p Ω v w := by
  have hsum1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * sobolevInftyTerm p k Ω (u - v)) :=
    summable_sobolevInftyTerm p Ω (u - v)
  have hsum2 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * sobolevInftyTerm p k Ω (v - w)) :=
    summable_sobolevInftyTerm p Ω (v - w)
  have hsum3 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * sobolevInftyTerm p k Ω (u - w)) :=
    summable_sobolevInftyTerm p Ω (u - w)
  rw [sobolevInftyDist, sobolevInftyDist, sobolevInftyDist, ← Summable.tsum_add hsum1 hsum2]
  refine Summable.tsum_le_tsum (fun k => ?_) hsum3 (hsum1.add hsum2)
  have hpow : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  have hterm : sobolevInftyTerm p k Ω (u - w) ≤
      sobolevInftyTerm p k Ω (u - v) + sobolevInftyTerm p k Ω (v - w) := by
    have hfin1 : wkpENorm p k Ω (u - v) ((hu k).sub (hv k)) ≠ ⊤ :=
      (wkpENorm_lt_top _).ne
    have hfin2 : wkpENorm p k Ω (v - w) ((hv k).sub (hw k)) ≠ ⊤ :=
      (wkpENorm_lt_top _).ne
    have hle : wkpENorm p k Ω (u - w) ((hu k).sub (hw k)) ≤
        wkpENorm p k Ω (u - v) ((hu k).sub (hv k)) + wkpENorm p k Ω (v - w) ((hv k).sub (hw k)) :=
      wkpENorm_sub_le hp _ _ _
    have htoReal : (wkpENorm p k Ω (u - w) ((hu k).sub (hw k))).toReal ≤
        (wkpENorm p k Ω (u - v) ((hu k).sub (hv k))).toReal +
          (wkpENorm p k Ω (v - w) ((hv k).sub (hw k))).toReal := by
      calc (wkpENorm p k Ω (u - w) ((hu k).sub (hw k))).toReal
          ≤ (wkpENorm p k Ω (u - v) ((hu k).sub (hv k)) +
              wkpENorm p k Ω (v - w) ((hv k).sub (hw k))).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hle
        _ = (wkpENorm p k Ω (u - v) ((hu k).sub (hv k))).toReal +
              (wkpENorm p k Ω (v - w) ((hv k).sub (hw k))).toReal :=
            ENNReal.toReal_add hfin1 hfin2
    rw [sobolevInftyTerm, sobolevInftyTerm, sobolevInftyTerm,
      wkpENormNat_sub (hu k) (hw k), wkpENormNat_sub (hu k) (hv k),
      wkpENormNat_sub (hv k) (hw k)]
    have hx0 : 0 ≤ (wkpENorm p k Ω (u - w) ((hu k).sub (hw k))).toReal := ENNReal.toReal_nonneg
    have hy0 : 0 ≤ (wkpENorm p k Ω (u - v) ((hu k).sub (hv k))).toReal := ENNReal.toReal_nonneg
    have hz0 : 0 ≤ (wkpENorm p k Ω (v - w) ((hv k).sub (hw k))).toReal := ENNReal.toReal_nonneg
    exact div_one_add_le_add hx0 hy0 hz0 htoReal
  calc (1 / 2 : ℝ) ^ k * sobolevInftyTerm p k Ω (u - w)
      ≤ (1 / 2 : ℝ) ^ k * (sobolevInftyTerm p k Ω (u - v) + sobolevInftyTerm p k Ω (v - w)) :=
        mul_le_mul_of_nonneg_left hterm hpow
    _ = (1 / 2 : ℝ) ^ k * sobolevInftyTerm p k Ω (u - v) +
          (1 / 2 : ℝ) ^ k * sobolevInftyTerm p k Ω (v - w) := mul_add _ _ _

/-! ## `d(u,v) = 0` 与 a.e. 相等 -/

/-- `d(u,v) = 0` 推出 `u = v` a.e.（在 `Ω` 上）。 -/
theorem ae_eq_of_sobolevInftyDist_eq_zero {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hp : p ≠ 0)
    (hu : MemSobolevInftyOn p Ω u) (hv : MemSobolevInftyOn p Ω v)
    (h : sobolevInftyDist p Ω u v = 0) :
    u =ᵐ[volume.restrict Ω] v := by
  have hsum : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * sobolevInftyTerm p k Ω (u - v)) :=
    summable_sobolevInftyTerm p Ω (u - v)
  have hterm0 : sobolevInftyTerm p 0 Ω (u - v) = 0 := by
    have hle := hsum.sum_le_tsum ({0} : Finset ℕ)
      (fun i _ => mul_nonneg (pow_nonneg (by norm_num) _) (sobolevInftyTerm_nonneg _ _ _ _))
    simp only [Finset.sum_singleton, pow_zero, one_mul] at hle
    have hle' : sobolevInftyTerm p 0 Ω (u - v) ≤ sobolevInftyDist p Ω u v := hle
    rw [h] at hle'
    linarith [sobolevInftyTerm_nonneg p 0 Ω (u - v)]
  have hmem : MemWkpOn p 0 Ω (u - v) := (hu 0).sub (hv 0)
  have hz : wkpENorm p 0 Ω (u - v) hmem = 0 :=
    (sobolevInftyTerm_eq_zero_iff hmem).mp hterm0
  rw [wkpENorm_zero_eq] at hz
  have hsub : (u - v) =ᵐ[volume.restrict Ω] 0 := (eLpNorm_eq_zero_iff hp).mp hz
  filter_upwards [hsub] with x hx
  rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hx
  exact hx

/-- 全局 a.e. 相等推出 `d(u,v) = 0`。 -/
theorem sobolevInftyDist_eq_zero_of_ae_eq {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemSobolevInftyOn p Ω u)
    (hv : MemSobolevInftyOn p Ω v) (h : u =ᵐ[volume] v) :
    sobolevInftyDist p Ω u v = 0 := by
  have hsub : (u - v) =ᵐ[volume] 0 := by
    filter_upwards [h] with x hx
    rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    exact hx
  have hterm : ∀ k, sobolevInftyTerm p k Ω (u - v) = 0 := by
    intro k
    rw [sobolevInftyTerm_eq_zero_iff ((hu k).sub (hv k))]
    rw [wkpENorm_congr_ae ((hu k).sub (hv k)) (memWkpOn_zero p k Ω) hsub, wkpENorm_zero]
  unfold sobolevInftyDist
  simp only [hterm, mul_zero, tsum_zero]

/-- 第 `k` 项的显式形式（成员情形）。 -/
theorem sobolevInftyTerm_eq_div {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k Ω w) :
    sobolevInftyTerm p k Ω w =
      (wkpENorm p k Ω w h).toReal / (1 + (wkpENorm p k Ω w h).toReal) := by
  rw [sobolevInftyTerm, wkpENormNat_of_mem h]

/-! ## `d` 的收敛与各阶半范数收敛等价 -/

/-- **前向**：`d(u_m,u) → 0` 推出各阶 `W^{k,p}` 半范数收敛。 -/
theorem tendsto_wkpENorm_of_tendsto_sobolevInftyDist {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ m, MemSobolevInftyOn p Ω (u m))
    (hU : MemSobolevInftyOn p Ω U)
    (h : Tendsto (fun m => sobolevInftyDist p Ω (u m) U) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun m => (wkpENorm p k Ω (u m - U) ((hu m k).sub (hU k))).toReal) atTop (𝓝 0) := by
  have hf : Tendsto (fun m => (1 / 2 : ℝ) ^ k * sobolevInftyTerm p k Ω (u m - U)) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => ?_) (fun m => ?_) h
    · exact mul_nonneg (pow_nonneg (by norm_num) _) (sobolevInftyTerm_nonneg _ _ _ _)
    · have hle := (summable_sobolevInftyTerm p Ω (u m - U)).sum_le_tsum {k}
        (fun i _ => mul_nonneg (pow_nonneg (by norm_num) _) (sobolevInftyTerm_nonneg _ _ _ _))
      simpa only [sobolevInftyDist, Finset.sum_singleton] using hle
  have hterm : Tendsto (fun m => sobolevInftyTerm p k Ω (u m - U)) atTop (𝓝 0) := by
    have h1 := hf.const_mul ((1 / 2 : ℝ) ^ k)⁻¹
    have h2 : (fun m => ((1 / 2 : ℝ) ^ k)⁻¹ *
        ((1 / 2 : ℝ) ^ k * sobolevInftyTerm p k Ω (u m - U)))
        = fun m => sobolevInftyTerm p k Ω (u m - U) := by
      funext m
      have hc : ((1 / 2 : ℝ) ^ k) ≠ 0 := by positivity
      field_simp
    rw [h2] at h1
    simpa using h1
  have htermdiv : Tendsto (fun m =>
      (wkpENorm p k Ω (u m - U) ((hu m k).sub (hU k))).toReal /
        (1 + (wkpENorm p k Ω (u m - U) ((hu m k).sub (hU k))).toReal)) atTop (𝓝 0) :=
    hterm.congr fun m => sobolevInftyTerm_eq_div ((hu m k).sub (hU k))
  rw [Metric.tendsto_atTop] at htermdiv ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := htermdiv (ε / (1 + ε)) (by positivity)
  refine ⟨N, fun m hm => ?_⟩
  have hm' := hN m hm
  rw [Real.dist_eq, sub_zero] at hm'
  have hx0 : 0 ≤ (wkpENorm p k Ω (u m - U) ((hu m k).sub (hU k))).toReal :=
    ENNReal.toReal_nonneg
  have hnn : 0 ≤ (wkpENorm p k Ω (u m - U) ((hu m k).sub (hU k))).toReal /
      (1 + (wkpENorm p k Ω (u m - U) ((hu m k).sub (hU k))).toReal) := by positivity
  rw [abs_of_nonneg hnn] at hm'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
  exact lt_of_div_one_add_lt hx0 hε hm'

/-- **反向**：各阶 `W^{k,p}` 半范数收敛推出 `d(u_m,u) → 0`。 -/
theorem tendsto_sobolevInftyDist_of_tendsto_wkpENorm {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ m, MemSobolevInftyOn p Ω (u m))
    (hU : MemSobolevInftyOn p Ω U)
    (h : ∀ k, Tendsto (fun m =>
      (wkpENorm p k Ω (u m - U) ((hu m k).sub (hU k))).toReal) atTop (𝓝 0)) :
    Tendsto (fun m => sobolevInftyDist p Ω (u m) U) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail : Tendsto (fun K : ℕ => 2 * (1 / 2 : ℝ) ^ K) atTop (𝓝 0) := by
    have h0 : Tendsto (fun K : ℕ => (1 / 2 : ℝ) ^ K) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h0.const_mul 2
  obtain ⟨K, hK'⟩ : ∃ K : ℕ, 2 * (1 / 2 : ℝ) ^ K < ε / 2 := by
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2) (by positivity)
    refine ⟨K, ?_⟩
    have h := hK K le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ K)] at h
    exact h
  have hsingle : ∀ k, Tendsto (fun m => (1 / 2 : ℝ) ^ k * sobolevInftyTerm p k Ω (u m - U))
      atTop (𝓝 0) := by
    intro k
    have hk := h k
    have hnonneg : ∀ m, 0 ≤ (1 / 2 : ℝ) ^ k * sobolevInftyTerm p k Ω (u m - U) := fun m =>
      mul_nonneg (by positivity) (sobolevInftyTerm_nonneg _ _ _ _)
    have hle : ∀ m, (1 / 2 : ℝ) ^ k * sobolevInftyTerm p k Ω (u m - U) ≤
        (1 / 2 : ℝ) ^ k * (wkpENorm p k Ω (u m - U) ((hu m k).sub (hU k))).toReal := by
      intro m
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sobolevInftyTerm_eq_div ((hu m k).sub (hU k))]
      have hx0 : 0 ≤ (wkpENorm p k Ω (u m - U) ((hu m k).sub (hU k))).toReal :=
        ENNReal.toReal_nonneg
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + (wkpENorm p k Ω (u m - U)
        ((hu m k).sub (hU k))).toReal)]
      nlinarith
    have hc := hk.const_mul ((1 / 2 : ℝ) ^ k)
    simp only [mul_zero] at hc
    exact squeeze_zero hnonneg hle hc
  have hfin : Tendsto (fun m =>
      ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k * sobolevInftyTerm p k Ω (u m - U)) atTop (𝓝 0) := by
    have hsum : ∀ s : Finset ℕ, Tendsto (fun m =>
        ∑ k ∈ s, (1 / 2 : ℝ) ^ k * sobolevInftyTerm p k Ω (u m - U)) atTop (𝓝 0) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a s ha ih
        simp only [Finset.sum_insert ha]
        simpa using (hsingle a).add ih
    exact hsum (Finset.range K)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hfin) (ε / 2) (by positivity)
  refine ⟨M, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sobolevInftyDist_nonneg p Ω (u m) U)]
  have hdecomp := (summable_sobolevInftyTerm p Ω (u m - U)).sum_add_tsum_nat_add K
  have hfinM : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k * sobolevInftyTerm p k Ω (u m - U) < ε / 2 := by
    have h' := hM m hm
    rw [Real.dist_eq, sub_zero] at h'
    have hnn : 0 ≤ ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k * sobolevInftyTerm p k Ω (u m - U) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (sobolevInftyTerm_nonneg _ _ _ _)
    rwa [abs_of_nonneg hnn] at h'
  have htailM : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + K) * sobolevInftyTerm p (k + K) Ω (u m - U) ≤
      2 * (1 / 2 : ℝ) ^ K := by
    have hcmp : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + K) * sobolevInftyTerm p (k + K) Ω (u m - U) ≤
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + K) := by
      refine Summable.tsum_le_tsum (fun k => ?_) ?_ ?_
      · exact mul_le_of_le_one_right (by positivity) (sobolevInftyTerm_le_one _ _ _ _)
      · exact (summable_nat_add_iff K).mpr (summable_sobolevInftyTerm p Ω (u m - U))
      · exact (summable_nat_add_iff K).mpr
          (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1))
    refine hcmp.trans (le_of_eq ?_)
    have hsplit : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + K) = (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ k := by
      intro k
      rw [pow_add]
      ring
    calc ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + K)
        = ∑' k : ℕ, (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ k := tsum_congr hsplit
      _ = (1 / 2 : ℝ) ^ K * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
      _ = (1 / 2 : ℝ) ^ K * 2 := by
            rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
            norm_num
      _ = 2 * (1 / 2 : ℝ) ^ K := by ring
  calc sobolevInftyDist p Ω (u m) U
      = ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k * sobolevInftyTerm p k Ω (u m - U) +
          ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + K) * sobolevInftyTerm p (k + K) Ω (u m - U) :=
        hdecomp.symm
    _ < ε / 2 + ε / 2 := add_lt_add hfinM (lt_of_le_of_lt htailM hK')
    _ = ε := by ring

/-! ## 命题 5.6 (2)：不存在等价的范数 -/

/-- 收敛性的双向刻画（`d` 拓扑 = 各阶半范数拓扑）。 -/
theorem tendsto_sobolevInftyDist_iff {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ m, MemSobolevInftyOn p Ω (u m))
    (hU : MemSobolevInftyOn p Ω U) :
    Tendsto (fun m => sobolevInftyDist p Ω (u m) U) atTop (𝓝 0) ↔
      ∀ k, Tendsto (fun m =>
        (wkpENorm p k Ω (u m - U) ((hu m k).sub (hU k))).toReal) atTop (𝓝 0) :=
  ⟨tendsto_wkpENorm_of_tendsto_sobolevInftyDist hu hU,
    tendsto_sobolevInftyDist_of_tendsto_wkpENorm hu hU⟩

/-- 开集中一点处为正的连续函数不会在 `Ω` 上 a.e. 等于零。 -/
theorem not_ae_eq_zero_of_continuous_of_pos {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Continuous φ) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (hpos : 0 < φ x₀) :
    ¬ (φ =ᵐ[volume.restrict Ω] 0) := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  obtain ⟨δ, hδ, hδφ⟩ := Metric.eventually_nhds_iff.mp
    (hφ.continuousAt.eventually (isOpen_Ioi.mem_nhds (by linarith : φ x₀ / 2 < φ x₀)))
  set r : ℝ := min δ ε with hr
  have hrpos : 0 < r := lt_min hδ hε
  have hBsub : Metric.ball x₀ r ⊆ Ω :=
    fun x hx => hball (Metric.ball_subset_ball (min_le_right δ ε) hx)
  have hBpos : 0 < volume (Metric.ball x₀ r) :=
    Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hrpos⟩
  have hzero : φ =ᵐ[volume.restrict (Metric.ball x₀ r)] 0 :=
    h.filter_mono (ae_mono (Measure.restrict_mono hBsub (le_refl volume)))
  have hsupp : Metric.ball x₀ r ⊆ {x | φ x ≠ 0} := by
    intro x hx
    have hx' : dist x x₀ < r := Metric.mem_ball.mp hx
    have hlt : dist x x₀ < δ := lt_of_lt_of_le hx' (min_le_left δ ε)
    have hc : φ x₀ / 2 < φ x := hδφ hlt
    have : 0 < φ x := by linarith
    simpa using ne_of_gt this
  have h1 : (volume.restrict (Metric.ball x₀ r)) {x | φ x ≠ 0} = 0 := by
    rw [← MeasureTheory.ae_iff]
    filter_upwards [hzero] with x hx
    simpa using hx
  have hle : volume (Metric.ball x₀ r) ≤ (volume.restrict (Metric.ball x₀ r)) {x | φ x ≠ 0} := by
    rw [← Measure.restrict_apply_self]
    exact measure_mono hsupp
  rw [h1] at hle
  exact absurd hle (not_le.mpr hBpos)

/-- 存在属于 `W^{∞,p}(Ω)` 且在 `Ω` 上不 a.e. 为零的函数（非空开集）。 -/
theorem exists_memSobolevInftyOn_not_ae_eq_zero {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      MemSobolevInftyOn p Ω φ ∧ ¬ (φ =ᵐ[volume.restrict Ω] 0) := by
  obtain ⟨x₀, hx₀⟩ := hΩne
  obtain ⟨φ, hφs, hφc, hφnn, hφ1, _⟩ := exists_testFunction_pos_ball x₀ one_pos
  refine ⟨φ, fun k => memWkpOn_of_contDiff_of_hasCompactSupport hφs hφc p k Ω, ?_⟩
  refine not_ae_eq_zero_of_continuous_of_pos hφs.continuous hΩo hx₀ ?_
  rw [hφ1]
  norm_num

/-- 若「范数」`N` 与 `d(·,0)` 双向 Lipschitz 等价，则 `N` 在 `W^{∞,p}(Ω)` 上为零。

这是命题 5.6 (2) 的核心：`d(tu,0)` 关于 `t` 有界，而范数齐次，故对任意固定
非零元的范数只能为零。 -/
theorem eq_zero_of_lipschitz_equivalent {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {N : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hhom : ∀ (c : ℝ) (u), N (c • u) = |c| * N u) (hnn : ∀ u, 0 ≤ N u)
    {c : ℝ} (hc : 0 < c) {C : ℝ}
    (hbd : ∀ u, MemSobolevInftyOn p Ω u →
      c * N u ≤ sobolevInftyDist p Ω u 0 ∧ sobolevInftyDist p Ω u 0 ≤ C * N u)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : MemSobolevInftyOn p Ω φ) :
    N φ = 0 := by
  by_contra hne
  have hNpos : 0 < N φ := lt_of_le_of_ne (hnn φ) (Ne.symm hne)
  have hpos : 0 < 2 / (c * N φ) + 1 := by positivity
  have htφ : MemSobolevInftyOn p Ω ((2 / (c * N φ) + 1) • φ) :=
    fun k => (hφ k).const_mul _
  have h1 := (hbd ((2 / (c * N φ) + 1) • φ) htφ).1
  have h2 : N ((2 / (c * N φ) + 1) • φ) = |2 / (c * N φ) + 1| * N φ := hhom _ _
  rw [h2, abs_of_pos hpos] at h1
  have h3 : sobolevInftyDist p Ω ((2 / (c * N φ) + 1) • φ) 0 ≤ 2 :=
    sobolevInftyDist_le_two _ _ _ _
  have hval : c * ((2 / (c * N φ) + 1) * N φ) = 2 + c * N φ := by
    field_simp
  rw [hval] at h1
  nlinarith [mul_pos hc hNpos]

/-- **命题 5.6 (2)**（可证形式）：`W^{∞,p}(Ω)` 上不存在与其距离 `d` 双向 Lipschitz
等价的范数。

对应 LaTeX：`Chapter-05/section-02.tex` 中 `proposition:ch05-Winftyp` 的 (2)，
即 `\label{proposition:ch05-Winftyp-2}`：`W^{∞,p}(U)` 上不存在完备的范数。

精确陈述：不存在满足三角不等式、齐次性与非负性，并且满足
`c‖u‖ ≤ d(u,0) ≤ C‖u‖`（`c,C > 0`）的函数 `N`。

`TODO(statement weakened)`：LaTeX 的原陈述是「`W^{∞,p}(U)` 上不存在与 Fréchet 拓扑
**相容**的**完备**范数」。原文（`section-02.tex:1962`–`:2075`）的证明分三步，
本库缺第 3 步所需的分析工具，故只证「双向 Lipschitz 等价」形式。精确缺口如下。

* **Step 1**（单位球含某个 `W^{k,p}`-球）：
  `∃ k ε > 0, {u ∈ W^∞ : ‖u‖_{W^k} < ε} ⊆ {‖u‖ < 1}`。
  反证：否则取 `u_n` 使 `‖u_n‖_{W^n} < 1/(n+1)`、`‖u_n‖ ≥ 1`；由单调性
  `wkpENorm_le_of_le`（`‖·‖_{W^j} ≤ ‖·‖_{W^n}`，`j ≤ n`）每个半范数 → 0，
  再由「各阶半范数收敛 ⟺ `d` 收敛」（`tendsto_sobolevInftyDist_iff`）与拓扑相容性
  得 `‖u_n‖ → 0`，矛盾。**本库具备全部零件**，但「与 Fréchet 拓扑相容」这一前提
  没有类型层面的载体：本库只有度量 `sobolevInftyDist`，没有把半范数族包装成
  `TopologicalSpace` + `IsTopologicalAddGroup` 接口，故只能作为显式假设陈述。
* **Step 2**（`‖u‖_{W^{k+1}} ≤ M‖u‖`）：由齐次性与 Step 1 的球包含经缩放得到，
  纯代数，本库可做（依赖 Step 1 的拓扑包装）。
* **Step 3**（高频振荡序列导出矛盾）：取 `0 ≠ φ ∈ C_c^∞(B(x₀,r))`、
  `u_N(x) = N^{-k-1/2} φ(x) sin(N x₁)`，需要
  (a) Leibniz 型的**一致**上界 `|D^γ u_N| ≤ C_γ N^{|γ|-k-1/2}`（`|γ| ≤ k`），
      得 `‖u_N‖_{W^k} → 0`；
  (b) 最高阶导数的**下界** `‖D^α u_N‖_{L^p} ≥ c N^{1/2}`（`|α| = k+1`），
      这等价于振荡平均 `∫_B |φ|^p |sin(N x₁)|^p → c_p ∫_B |φ|^p`（`c_p > 0`），
      即对 `|φ|^p ∈ L¹_c` 的 **Riemann–Lebesgue 引理**（`∫ f(x) cos(2N x₁) dx → 0`）。

  **具体缺什么**：
  (a) 需为乘积 `φ · sin(N x₁)` 的迭代导数建立含 `N` 的显式归纳界（本库无此引理，
      约 100–150 行，属机械工作）；
  (b) Mathlib v4.36 没有一般 `L¹` 函数的 Riemann–Lebesgue 引理（`Real.fourierIntegral`
      的消失性只对 Schwartz 函数给出），而 (b) 是「`‖·‖_{W^{k+1,p}}` 不能被
      `‖·‖_{W^{k,p}}` 控制」的唯一可用证据。

因此本定理止步于「双向 Lipschitz 等价」；升级到 LaTeX 原陈述的**唯一实质性障碍**
是 (b)（Riemann–Lebesgue），其余部分是把已有零件按上面的步骤装配。 -/
theorem not_exists_lipschitz_equivalent_norm {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty)
    (hp : 0 < p) :
    ¬ ∃ N : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ,
        (∀ u v, N (u + v) ≤ N u + N v) ∧
        (∀ (c : ℝ) (u), N (c • u) = |c| * N u) ∧
        (∀ u, 0 ≤ N u) ∧
        (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
          ∀ u, MemSobolevInftyOn p Ω u →
            c * N u ≤ sobolevInftyDist p Ω u 0 ∧ sobolevInftyDist p Ω u 0 ≤ C * N u) := by
  rintro ⟨N, -, hhom, hnn, c, hc, C, hC, hbd⟩
  obtain ⟨φ, hφmem, hφne⟩ := exists_memSobolevInftyOn_not_ae_eq_zero hΩo hΩne
  -- `d(φ,0) > 0`：零阶项为正
  have hdpos : 0 < sobolevInftyDist p Ω φ 0 := by
    have hterm : 0 < sobolevInftyTerm p 0 Ω (φ - 0) := by
      refine lt_of_le_of_ne (sobolevInftyTerm_nonneg _ _ _ _) (Ne.symm ?_)
      intro hz
      have hz0 : wkpENorm p 0 Ω (φ - 0) ((hφmem 0).sub (memWkpOn_zero p 0 Ω)) = 0 :=
        (sobolevInftyTerm_eq_zero_iff _).mp hz
      rw [wkpENorm_zero_eq] at hz0
      exact hφne ((eLpNorm_eq_zero_iff hp.ne').mp (by simpa using hz0))
    have hle := (summable_sobolevInftyTerm p Ω (φ - 0)).sum_le_tsum {0}
      (fun i _ => mul_nonneg (pow_nonneg (by norm_num) _) (sobolevInftyTerm_nonneg _ _ _ _))
    simp only [Finset.sum_singleton, pow_zero, one_mul] at hle
    have hle' : sobolevInftyTerm p 0 Ω (φ - 0) ≤ sobolevInftyDist p Ω φ 0 := hle
    linarith
  have hN0 : N φ = 0 := eq_zero_of_lipschitz_equivalent hhom hnn hc hbd hφmem
  have hupper : sobolevInftyDist p Ω φ 0 ≤ C * N φ := (hbd φ hφmem).2
  rw [hN0, mul_zero] at hupper
  linarith

/-- **`d` 的极限在 a.e. 意义下唯一**（`1 ≤ p`）。

这是完备性陈述中"极限唯一"那一半；完备性本身见文件开头与 `Status` 中的说明。 -/
theorem ae_eq_of_tendsto_sobolevInftyDist {p : ℝ≥0∞} (hp : 1 ≤ p) (hp0 : p ≠ 0)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {U V : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ m, MemSobolevInftyOn p Ω (u m))
    (hU : MemSobolevInftyOn p Ω U) (hV : MemSobolevInftyOn p Ω V)
    (h1 : Tendsto (fun m => sobolevInftyDist p Ω (u m) U) atTop (𝓝 0))
    (h2 : Tendsto (fun m => sobolevInftyDist p Ω (u m) V) atTop (𝓝 0)) :
    U =ᵐ[volume.restrict Ω] V := by
  have h1' : Tendsto (fun m => sobolevInftyDist p Ω U (u m)) atTop (𝓝 0) :=
    h1.congr fun m => (sobolevInftyDist_comm hU (hu m)).symm
  have hsum : Tendsto (fun m => sobolevInftyDist p Ω U (u m) +
      sobolevInftyDist p Ω (u m) V) atTop (𝓝 0) := by
    have := h1'.add h2
    simpa using this
  have hbound : ∀ m, sobolevInftyDist p Ω U V ≤
      sobolevInftyDist p Ω U (u m) + sobolevInftyDist p Ω (u m) V :=
    fun m => sobolevInftyDist_triangle hp hU (hu m) hV
  have hzero : sobolevInftyDist p Ω U V = 0 := by
    refine le_antisymm ?_ (sobolevInftyDist_nonneg _ _ _ _)
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hsum) ε hε
    have h := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (sobolevInftyDist_nonneg _ _ _ _)
      (sobolevInftyDist_nonneg _ _ _ _))] at h
    calc sobolevInftyDist p Ω U V
        ≤ sobolevInftyDist p Ω U (u M) + sobolevInftyDist p Ω (u M) V := hbound M
      _ ≤ 0 + ε := by linarith
  exact ae_eq_of_sobolevInftyDist_eq_zero hp0 hU hV hzero

end LeanProject.PDE
