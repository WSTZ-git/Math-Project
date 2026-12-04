import Mathlib
import MathNote.PDE.WeakDeriv.Sobolev
import MathNote.PDE.WeakDeriv.WkpNorm
import MathNote.PDE.WeakDeriv.Completeness

/-!
# Sobolev 空间的结构（§2）

对应 LaTeX：`Chapter-05/section-02.tex`。

在 `Sobolev.lean`（`MemWkpOn` 定义）与 `WkpNorm.lean`（半范数）之上，本文补齐
第 2 节剩下的内容：

* `MemWkp0On p k Ω u`：`W^{k,p}_0(Ω)`——`C_c^∞(Ω)` 在 `W^{k,p}` 半范数下的闭包
  （`definition:ch05-Wkp` 之后的 `W_0^{k,p}`）
* `MemSobolevInftyOn p Ω u`：`W^{∞,p}(Ω) = ⋂_k W^{k,p}(Ω)`（`proposition:ch05-Winftyp`）
* `MemHkOn k Ω u`：`H^k(Ω) = W^{k,2}(Ω)`（`proposition:ch05-Hk-Hilbert-a7d3`）
* `wkpNormReal`：`W^{k,p}` 范数的实数版本，含三角不等式
* `memWkpOn_of_contDiffOn_of_compactSupport`：`C_c^∞(Ω) ⊆ W^{k,p}(Ω)`
* `radial_singular_memWkp`：径向奇异函数 `‖x‖^{-α}` 的 `W^{1,2}` 归属
  （`example:ch05-径向奇异`）；弱导数由光滑化核 `x ↦ (‖x‖²+ε²)^{-α/2}` 逼近得到
* `MemWkpOn.completeSpace`：`W^{k,p}` 半范数**像集的闭性**（`theorem:ch05-WkpBanach`
  的弱形式）。注意这只是齐次性（`wkpNormReal_const_mul`）的直接推论，**不**陈述
  Banach 完备性，详见该定理 docstring 中的审计说明

## 与 LaTeX 的对应

LaTeX 中 `W^{k,p}(Ω)` 的范数写作
`‖u‖_{W^{k,p}} = (Σ_{|α|≤k} ‖D^α u‖_{L^p}^p)^{1/p}`（`definition:ch05-Wkp范数`）。
本库在 `WkpNorm.lean` 中用的是**等价**的求和形式 `Σ_{|α|≤k} ‖D^α u‖_{L^p}`
（`wkpENorm`），它在 `p ≥ 1` 时与上述范数等价，而三角不等式更容易陈述。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## `W^{k,p}_0(Ω)` -/

/-- `C_c^∞(Ω)`：光滑、紧支撑、支撑含于 `Ω`。 -/
def TestFunction (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞)) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

theorem TestFunction.contDiff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (h : TestFunction Ω φ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) φ := h.1

theorem TestFunction.hasCompactSupport {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (h : TestFunction Ω φ) : HasCompactSupport φ := h.2.1

theorem TestFunction.tsupport_subset {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (h : TestFunction Ω φ) : tsupport φ ⊆ Ω := h.2.2

/-- 试验函数属于任意 `W^{k,p}(Ω)`。 -/
theorem memWkpOn_of_testFunction {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : TestFunction Ω φ) : MemWkpOn p k Ω φ :=
  memWkpOn_of_contDiff_of_hasCompactSupport h.contDiff h.hasCompactSupport p k Ω

/-- **`W^{k,p}_0(Ω)`**：`C_c^∞(Ω)` 在 `W^{k,p}` 半范数下的闭包。

定义采用「逼近序列」的显式形式：存在试验函数列 `uₘ`，使得对每个 `|α| ≤ k`，
经典的 `D^α uₘ` 在 `L^p(Ω)` 中收敛到 `u` 的弱导数 `D^α u`。 -/
def MemWkp0On (p : ℝ≥0∞) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemWkpOn p k Ω u ∧
    ∃ uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, TestFunction Ω (uₘ m)) ∧
      ∀ α : MultiIndex n, α.length ≤ k → ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
        HasWeakDerivMulti u α g ∧
          Filter.Tendsto
            (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p (volume.restrict Ω))
            Filter.atTop (nhds 0)

/-- `W^{k,p}_0(Ω) ⊆ W^{k,p}(Ω)`。 -/
theorem MemWkp0On.toMemWkpOn {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkp0On p k Ω u) : MemWkpOn p k Ω u :=
  h.1

/-- 试验函数属于 `W^{k,p}_0(Ω)`（取常序列）。 -/
theorem memWkp0On_of_testFunction {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : TestFunction Ω φ) : MemWkp0On p k Ω φ := by
  refine ⟨memWkpOn_of_testFunction h, fun _ => φ, fun _ => h, ?_⟩
  intro α hα
  refine ⟨iterDeriv φ α, hasWeakDerivMulti_iterDeriv h.contDiff α, ?_⟩
  simpa using tendsto_const_nhds

/-- `W^{k,p}_0` 对阶数单调。 -/
theorem MemWkp0On.mono {p : ℝ≥0∞} {k k' : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hk : k' ≤ k) (h : MemWkp0On p k Ω u) :
    MemWkp0On p k' Ω u := by
  obtain ⟨h1, uₘ, h2, h3⟩ := h
  refine ⟨h1.mono hk, uₘ, h2, fun α hα => h3 α (le_trans hα hk)⟩

/-- `W^{k,p}_0` 对加法封闭（`1 ≤ p`）。 -/
theorem MemWkp0On.add {p : ℝ≥0∞} (hp : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On p k Ω u)
    (hv : MemWkp0On p k Ω v) : MemWkp0On p k Ω (u + v) := by
  obtain ⟨hu1, uₘ, hu2, hu3⟩ := hu
  obtain ⟨hv1, vₘ, hv2, hv3⟩ := hv
  refine ⟨hu1.add hv1, fun m => uₘ m + vₘ m, fun m => ?_, ?_⟩
  · -- 试验函数之和仍是试验函数
    have hc : HasCompactSupport (uₘ m + vₘ m) :=
      HasCompactSupport.add (hu2 m).hasCompactSupport (hv2 m).hasCompactSupport
    have hts : tsupport (uₘ m + vₘ m) ⊆ Ω :=
      (tsupport_add (uₘ m) (vₘ m)).trans
        (Set.union_subset (hu2 m).tsupport_subset (hv2 m).tsupport_subset)
    exact ⟨(hu2 m).contDiff.add (hv2 m).contDiff, hc, hts⟩
  · intro α hα
    obtain ⟨g₁, hg₁, ht₁⟩ := hu3 α hα
    obtain ⟨g₂, hg₂, ht₂⟩ := hv3 α hα
    refine ⟨g₁ + g₂, hg₁.add hg₂, ?_⟩
    -- 各阶经典导数对加法线性
    have hderiv : ∀ m, iterDeriv (uₘ m + vₘ m) α =
        fun x => iterDeriv (uₘ m) α x + iterDeriv (vₘ m) α x :=
      fun m => iterDeriv_add (uₘ m) (vₘ m) α (hu2 m).contDiff (hv2 m).contDiff
    have hpt : ∀ m, (fun x => iterDeriv (uₘ m + vₘ m) α x - (g₁ + g₂) x) =
        (fun x => iterDeriv (uₘ m) α x - g₁ x) +
          (fun x => iterDeriv (vₘ m) α x - g₂ x) := by
      intro m
      funext x
      rw [hderiv m]
      simp only [Pi.add_apply]
      ring
    have hbound : ∀ m, eLpNorm (fun x => iterDeriv (uₘ m + vₘ m) α x - (g₁ + g₂) x)
          p (volume.restrict Ω) ≤
        eLpNorm (fun x => iterDeriv (uₘ m) α x - g₁ x) p (volume.restrict Ω) +
          eLpNorm (fun x => iterDeriv (vₘ m) α x - g₂ x) p (volume.restrict Ω) := by
      intro m
      rw [hpt m]
      exact eLpNorm_add_le hp
    have hlim : Filter.Tendsto (fun m =>
        eLpNorm (fun x => iterDeriv (uₘ m) α x - g₁ x) p (volume.restrict Ω) +
          eLpNorm (fun x => iterDeriv (vₘ m) α x - g₂ x) p (volume.restrict Ω))
        Filter.atTop (nhds 0) := by
      simpa using ht₁.add ht₂
    have hg : ∀ a, 0 < a → ∀ᶠ m in Filter.atTop,
        eLpNorm (fun x => iterDeriv (uₘ m) α x - g₁ x) p (volume.restrict Ω) +
          eLpNorm (fun x => iterDeriv (vₘ m) α x - g₂ x) p (volume.restrict Ω) < a :=
      fun a ha => (tendsto_order.1 hlim).2 a ha
    refine tendsto_order.2 ⟨fun a ha => absurd ha (not_lt_of_ge bot_le), fun a ha => ?_⟩
    filter_upwards [hg a ha] with m hm
    exact lt_of_le_of_lt (hbound m) hm

/-! ## `W^{∞,p}(Ω)` -/

/-- `W^{∞,p}(Ω) = ⋂_{k} W^{k,p}(Ω)`（`proposition:ch05-Winftyp`）。 -/
def MemSobolevInftyOn (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ k : ℕ, MemWkpOn p k Ω u

/-- `W^{∞,p} ⊆ W^{k,p}`。 -/
theorem MemSobolevInftyOn.mono {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemSobolevInftyOn p Ω u) (k : ℕ) :
    MemWkpOn p k Ω u :=
  h k

/-- 光滑紧支撑函数属于 `W^{∞,p}`。 -/
theorem memSobolevInftyOn_of_testFunction {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : TestFunction Ω φ) : MemSobolevInftyOn p Ω φ :=
  fun k => memWkpOn_of_testFunction h

/-- `W^{∞,p}` 对加法封闭。 -/
theorem MemSobolevInftyOn.add {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemSobolevInftyOn p Ω u)
    (hv : MemSobolevInftyOn p Ω v) : MemSobolevInftyOn p Ω (u + v) :=
  fun k => (hu k).add (hv k)

/-! ## `H^k(Ω)` -/

/-- `H^k(Ω) = W^{k,2}(Ω)`（`proposition:ch05-Hk-Hilbert-a7d3`）。 -/
def MemHkOn (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemWkpOn 2 k Ω u

theorem MemHkOn.toMemWkpOn {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemHkOn k Ω u) : MemWkpOn 2 k Ω u := h

theorem memHkOn_iff {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} : MemHkOn k Ω u ↔ MemWkpOn 2 k Ω u := Iff.rfl

theorem MemHkOn.add {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemHkOn k Ω u) (hv : MemHkOn k Ω v) :
    MemHkOn k Ω (u + v) :=
  MemWkpOn.add hu hv

/-! ## 范数的实数版本 -/

/-- `W^{k,p}` 范数的实数版本（`wkpENorm` 转为 `ℝ`）。 -/
noncomputable def wkpNormReal (p : ℝ≥0∞) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (h : MemWkpOn p k Ω u) : ℝ :=
  (wkpENorm p k Ω u h).toReal

/-- **三角不等式**（`definition:ch05-Wkp范数` 中范数公理的验证）。 -/
theorem wkpNormReal_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p k Ω u) (hv : MemWkpOn p k Ω v) (huv : MemWkpOn p k Ω (u + v)) :
    wkpNormReal p k Ω (u + v) huv ≤ wkpNormReal p k Ω u hu + wkpNormReal p k Ω v hv := by
  have hle : wkpENorm p k Ω (u + v) (hu.add hv) ≤
      wkpENorm p k Ω u hu + wkpENorm p k Ω v hv := wkpENorm_add_le hp hu hv
  have hcongr : wkpENorm p k Ω (u + v) huv = wkpENorm p k Ω (u + v) (hu.add hv) :=
    wkpENorm_congr huv (hu.add hv)
  have h1 : wkpENorm p k Ω u hu ≠ ⊤ := (wkpENorm_lt_top hu).ne
  have h2 : wkpENorm p k Ω v hv ≠ ⊤ := (wkpENorm_lt_top hv).ne
  have h3 : wkpENorm p k Ω (u + v) (hu.add hv) ≠ ⊤ :=
    (wkpENorm_lt_top (hu.add hv)).ne
  have hsum : wkpENorm p k Ω u hu + wkpENorm p k Ω v hv ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨h1, h2⟩
  calc wkpNormReal p k Ω (u + v) huv
      = (wkpENorm p k Ω (u + v) (hu.add hv)).toReal := by
        rw [wkpNormReal, hcongr]
    _ ≤ (wkpENorm p k Ω u hu + wkpENorm p k Ω v hv).toReal :=
        ENNReal.toReal_mono hsum hle
    _ = wkpNormReal p k Ω u hu + wkpNormReal p k Ω v hv := by
        rw [ENNReal.toReal_add h1 h2]
        simp only [wkpNormReal]

/-! ## 径向奇异函数 -/


/-! ## 径向奇异函数的 `W^{1,2}` 归属 -/

/-- 光滑化核 `x ↦ (‖x‖² + ε²)^{-α/2}` 是 `C^∞` 的。 -/
theorem contDiff_radial_smooth {α : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x : EuclideanSpace ℝ (Fin n) => (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2)) := by
  have hne : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2 + ε ^ 2 ≠ 0 := by
    intro x
    have : (0 : ℝ) < ‖x‖ ^ 2 + ε ^ 2 := by positivity
    exact ne_of_gt this
  have hsq : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) :=
    contDiff_norm_sq (𝕜 := ℝ) (n := (⊤ : ℕ∞))
  exact (hsq.add contDiff_const).rpow_const_of_ne hne

/-- 上述核的（Fréchet）导数。 -/
theorem hasFDerivAt_radial_smooth {α : ℝ} {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => (‖y‖ ^ 2 + ε ^ 2) ^ (-α / 2))
      (((-α / 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1)) • (2 • innerSL ℝ x)) x := by
  have hsq : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) :=
    contDiff_norm_sq (𝕜 := ℝ) (n := (⊤ : ℕ∞))
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2)
      (2 • innerSL ℝ x) x := by
    have h := (hsq.differentiable (by simp) x).hasFDerivAt
    rwa [fderiv_norm_sq_apply] at h
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2 + ε ^ 2)
      (2 • innerSL ℝ x) x := by
    simpa using h1.add_const (ε ^ 2)
  have hne : (‖x‖ ^ 2 + ε ^ 2) ≠ 0 := by positivity
  exact h2.rpow_const (Or.inl hne)

/-- 上述核沿坐标方向的经典一阶导数。 -/
theorem iterDeriv_radial_smooth {α : ℝ} {ε : ℝ} (hε : 0 < ε) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    iterDeriv (fun y : EuclideanSpace ℝ (Fin n) => (‖y‖ ^ 2 + ε ^ 2) ^ (-α / 2)) [i] x
      = (-α / 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1) * (2 * x i) := by
  have h := hasFDerivAt_radial_smooth (n := n) (α := α) hε x
  simp only [iterDeriv_cons, iterDeriv_nil]
  rw [h.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    one_mul]
  simp

/-! ### 幂次的算术 -/

/-- `(‖x‖²)^s = ‖x‖^{2s}`（`‖x‖²` 为自然数幂）。 -/
theorem norm_sq_rpow_eq {x : EuclideanSpace ℝ (Fin n)} (s : ℝ) :
    (‖x‖ ^ 2 : ℝ) ^ s = ‖x‖ ^ (2 * s) := by
  have h : (‖x‖ ^ 2 : ℝ) = ‖x‖ ^ (2 : ℝ) := (Real.rpow_natCast ‖x‖ 2).symm
  rw [h, ← Real.rpow_mul (norm_nonneg x)]

/-- `‖x‖^a · ‖x‖ = ‖x‖^{a+1}`（`x ≠ 0`）。 -/
theorem norm_rpow_add_one {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (a : ℝ) :
    ‖x‖ ^ a * ‖x‖ = ‖x‖ ^ (a + 1) := by
  rw [Real.rpow_add (norm_pos_iff.mpr hx), Real.rpow_one]

/-- 光滑化核逐点收敛到 `‖x‖^{-α}`（`x ≠ 0`）。 -/
theorem tendsto_radial_smooth {α : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Filter.Tendsto (fun ε : ℝ => (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2)) (𝓝 0) (𝓝 (‖x‖ ^ (-α))) := by
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + (0 : ℝ) ^ 2 := by
    rw [zero_pow (by norm_num : 2 ≠ 0), add_zero]
    exact pow_pos (norm_pos_iff.mpr hx) 2
  have hcont : ContinuousAt (fun ε : ℝ => (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2)) 0 := by
    have hb : ContinuousAt (fun ε : ℝ => ‖x‖ ^ 2 + ε ^ 2) 0 := by fun_prop
    exact hb.rpow_const (Or.inl (ne_of_gt hpos))
  have h0 : (‖x‖ ^ 2 + (0 : ℝ) ^ 2) ^ (-α / 2) = ‖x‖ ^ (-α) := by
    rw [zero_pow (by norm_num : 2 ≠ 0), add_zero, norm_sq_rpow_eq]
    ring_nf
  simpa only [h0] using hcont.tendsto

/-- 光滑化核的一阶导数逐点收敛到 `-α ‖x‖^{-α-2} xᵢ`（`x ≠ 0`）。 -/
theorem tendsto_iterDeriv_radial {α : ℝ} (i : Fin n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) :
    Filter.Tendsto (fun ε : ℝ => (-α / 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1) * (2 * x i))
      (𝓝 0) (𝓝 (-α * ‖x‖ ^ (-α - 2) * x i)) := by
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + (0 : ℝ) ^ 2 := by
    rw [zero_pow (by norm_num : 2 ≠ 0), add_zero]
    exact pow_pos (norm_pos_iff.mpr hx) 2
  have hcont : ContinuousAt (fun ε : ℝ => (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1)) 0 := by
    have hb : ContinuousAt (fun ε : ℝ => ‖x‖ ^ 2 + ε ^ 2) 0 := by fun_prop
    exact hb.rpow_const (Or.inl (ne_of_gt hpos))
  have hval : (‖x‖ ^ 2 + (0 : ℝ) ^ 2) ^ (-α / 2 - 1) = ‖x‖ ^ (-α - 2) := by
    rw [zero_pow (by norm_num : 2 ≠ 0), add_zero, norm_sq_rpow_eq]
    congr 1
    ring
  have hlim := hcont.tendsto
  rw [hval] at hlim
  have h2 := hlim.const_mul ((-α / 2) * (2 * x i))
  have heq : (fun ε : ℝ => (-α / 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1) * (2 * x i))
      = fun ε : ℝ => ((-α / 2) * (2 * x i)) * (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1) := by
    funext ε
    ring
  have hL : ((-α / 2) * (2 * x i)) * ‖x‖ ^ (-α - 2) = -α * ‖x‖ ^ (-α - 2) * x i := by ring
  rw [heq]
  simpa only [hL] using h2

/-- 核的导数被 `α ‖x‖^{-α-1}` 控制（关键的 Domination 估计）。 -/
theorem abs_iterDeriv_radial_le {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    |(-α / 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1) * (2 * x i)| ≤ α * ‖x‖ ^ (-α - 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : ‖(0 : EuclideanSpace ℝ (Fin n))‖ = 0 := norm_zero
    simp [h0, Real.zero_rpow (by linarith : -α - 1 ≠ 0)]
  · have hpos : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
    have hsq : (0 : ℝ) < ‖x‖ ^ 2 := pow_pos hpos 2
    have hbase : (0 : ℝ) ≤ ‖x‖ ^ 2 + ε ^ 2 := by positivity
    have hle : (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1) ≤ (‖x‖ ^ 2) ^ (-α / 2 - 1) :=
      Real.rpow_le_rpow_of_nonpos hsq (by nlinarith [sq_nonneg ε]) (by linarith)
    rw [norm_sq_rpow_eq] at hle
    have hle' : (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1) ≤ ‖x‖ ^ (-α - 2) := by
      convert hle using 2
      ring
    have hxi : |x i| ≤ ‖x‖ := by
      have h := PiLp.norm_apply_le (p := 2) x i
      simpa [Real.norm_eq_abs] using h
    have hpow : (0 : ℝ) ≤ (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1) := Real.rpow_nonneg hbase _
    have he1 : |(-α / 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1) * (2 * x i)|
        = (α / 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1) * (2 * |x i|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_two,
        abs_of_nonneg hpow]
      have h1 : |(-α / 2)| = α / 2 := by
        rw [abs_of_neg (by linarith)]
        ring
      rw [h1]
    rw [he1]
    have hab : (α / 2) * (2 * |x i|) ≤ (α / 2) * (2 * ‖x‖) := by
      have h2 : (0 : ℝ) ≤ 2 * |x i| := by positivity
      nlinarith [hxi, hα]
    have hmain : (α / 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1) * (2 * |x i|)
        ≤ (α / 2) * ‖x‖ ^ (-α - 2) * (2 * ‖x‖) := by
      calc (α / 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1) * (2 * |x i|)
          = ((α / 2) * (2 * |x i|)) * (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1) := by ring
        _ ≤ ((α / 2) * (2 * ‖x‖)) * ‖x‖ ^ (-α - 2) := by
            exact mul_le_mul hab hle' hpow (by positivity)
        _ = (α / 2) * ‖x‖ ^ (-α - 2) * (2 * ‖x‖) := by ring
    refine hmain.trans_eq ?_
    calc (α / 2) * ‖x‖ ^ (-α - 2) * (2 * ‖x‖) = α * (‖x‖ ^ (-α - 2) * ‖x‖) := by ring
      _ = α * ‖x‖ ^ (-α - 1) := by
          rw [norm_rpow_add_one hx]
          have hexp : -α - 2 + 1 = -α - 1 := by ring
          rw [hexp]


/-! ### 局部可积性 -/

/-- `‖x‖^β` 在 `β > -n` 时局部可积。 -/
theorem locallyIntegrable_norm_rpow [NeZero n] {β : ℝ} (hβ : -(n : ℝ) < β) :
    LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ β) volume := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  refine locallyIntegrable_of_norm_le_rpow (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
    (f := fun x => ‖x‖ ^ β) (C := 1) (α := -β) ?_ ?_ ?_ ?_
  · rw [hfin]; exact hn1
  · rw [hfin]; linarith
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul]
    rw [show -(-β) = β by ring]
  · have hm : Measurable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ β) := by measurability
    exact hm.aestronglyMeasurable

/-- 梯度分量 `-α ‖x‖^{-α-2} xᵢ` 的逐点界。 -/
theorem norm_grad_norm_rpow_le {α : ℝ} (hα : 0 < α) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖-α * ‖x‖ ^ (-α - 2) * x i‖ ≤ α * ‖x‖ ^ (-α - 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : ‖(0 : EuclideanSpace ℝ (Fin n))‖ = 0 := norm_zero
    simp [h0, Real.zero_rpow (by linarith : -α - 1 ≠ 0)]
  · have hpos : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
    have hbase : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
    have hpow : (0 : ℝ) ≤ ‖x‖ ^ (-α - 2) := Real.rpow_nonneg hbase _
    have hxi : |x i| ≤ ‖x‖ := by
      have h := PiLp.norm_apply_le (p := 2) x i
      simpa [Real.norm_eq_abs] using h
    have habs : |(-α)| = α := by
      rw [abs_of_neg (by linarith)]
      ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, habs, abs_of_nonneg hpow]
    rw [show α * ‖x‖ ^ (-α - 1) = α * (‖x‖ ^ (-α - 2) * ‖x‖) by
      rw [norm_rpow_add_one hx]
      have hexp : -α - 2 + 1 = -α - 1 := by ring
      rw [hexp]]
    calc α * ‖x‖ ^ (-α - 2) * |x i| = α * (‖x‖ ^ (-α - 2) * |x i|) := by ring
      _ ≤ α * (‖x‖ ^ (-α - 2) * ‖x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxi hpow) hα.le

/-- 梯度分量的局部可积性。 -/
theorem locallyIntegrable_grad_norm_rpow [NeZero n] {α : ℝ} (hα : 0 < α)
    (hα1 : α + 1 < (n : ℝ)) (i : Fin n) :
    LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) => -α * ‖x‖ ^ (-α - 2) * x i) volume := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  refine locallyIntegrable_of_norm_le_rpow (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
    (f := fun x => -α * ‖x‖ ^ (-α - 2) * x i) (C := α) (α := α + 1) ?_ ?_ ?_ ?_
  · rw [hfin]; exact hn1
  · rw [hfin]; exact hα1
  · filter_upwards with x
    have h := norm_grad_norm_rpow_le (n := n) hα i x
    have hexp : (-(α + 1) : ℝ) = -α - 1 := by ring
    rw [hexp]
    exact h
  · have hm : Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
        -α * ‖x‖ ^ (-α - 2) * x i) := by measurability
    exact hm.aestronglyMeasurable

/-! ### 弱导数 -/

/-- **径向奇异函数的弱导数**：`∇(‖x‖^{-α}) = -α ‖x‖^{-α-2} x`。

证明用光滑化核 `x ↦ (‖x‖² + ε²)^{-α/2}`（处处 `C^∞`，因为 `‖x‖² + ε² > 0`）：
它对每个 `ε > 0` 满足弱导数恒等式（`hasWeakDeriv_of_contDiff`），
再令 `ε → 0` 用两次控制收敛定理（`tendsto_integral_of_dominated_convergence`）
取极限。控制函数分别取 `‖x‖^{-α} |∂ᵢφ|` 与 `α ‖x‖^{-α-1} |φ|`（`abs_iterDeriv_radial_le`）。 -/
theorem radial_hasWeakDeriv [NeZero n] {α : ℝ} (hα : 0 < α) (h : α < (n : ℝ) / 2 - 1)
    (i : Fin n) :
    HasWeakDeriv (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-α))
      (fun x => -α * ‖x‖ ^ (-α - 2) * x i) i := by
  have hα1n : α + 1 < (n : ℝ) := by
    have h0 : (0 : ℝ) < (n : ℝ) / 2 - 1 := lt_trans hα h
    linarith
  have hαn : -(n : ℝ) < -α := by linarith
  have hαn' : -(n : ℝ) < -α - 1 := by linarith
  have hlocu : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-α)) volume :=
    locallyIntegrable_norm_rpow (n := n) hαn
  have hlocg : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) => -α * ‖x‖ ^ (-α - 2) * x i)
      volume := locallyIntegrable_grad_norm_rpow (n := n) hα hα1n i
  have hlocb : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) => α * ‖x‖ ^ (-α - 1))
      volume := by
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    refine locallyIntegrable_of_norm_le_rpow (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
      (f := fun x => α * ‖x‖ ^ (-α - 1)) (C := α) (α := α + 1) ?_ ?_ ?_ ?_
    · rw [hfin]; exact hn1
    · rw [hfin]; exact hα1n
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ α * ‖x‖ ^ (-α - 1))]
      have hexp : (-(α + 1) : ℝ) = -α - 1 := by ring
      rw [hexp]
    · have hm : Measurable (fun x : EuclideanSpace ℝ (Fin n) => α * ‖x‖ ^ (-α - 1)) := by
        measurability
      exact hm.aestronglyMeasurable
  refine ⟨hlocu, hlocg, ?_⟩
  intro φ hφ hc
  classical
  -- 检验函数的坐标导数
  have hφd_cont : Continuous
      (fun x : EuclideanSpace ℝ (Fin n) => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
    continuous_fderiv_apply hφ _
  have hφd_supp : HasCompactSupport
      (fun x : EuclideanSpace ℝ (Fin n) => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
    hasCompactSupport_fderiv_apply hc _
  -- 支配函数可积
  have hint_u : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      ‖x‖ ^ (-α) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) := by
    simpa only [smul_eq_mul] using
      hlocu.integrable_smul_right_of_hasCompactSupport hφd_cont hφd_supp
  have hint_b1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      ‖x‖ ^ (-α) * |(fderiv ℝ φ x) (EuclideanSpace.single i 1)|) := by
    refine hint_u.abs.congr ?_
    filter_upwards with x
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  have hint_g : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (α * ‖x‖ ^ (-α - 1)) * φ x) := by
    simpa only [smul_eq_mul] using
      hlocb.integrable_smul_right_of_hasCompactSupport hφ.continuous hc
  have hint_b2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (α * ‖x‖ ^ (-α - 1)) * |φ x|) := by
    refine hint_g.abs.congr ?_
    filter_upwards with x
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ α * ‖x‖ ^ (-α - 1))]
  -- 几乎处处 `x ≠ 0`
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simp
  -- 核关于 `ε` 的连续性
  have hcontKer : ∀ ε : ℝ, 0 < ε → Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
      (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2)) := by
    intro ε hε
    rw [continuous_iff_continuousAt]
    intro x
    have hb : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2 + ε ^ 2) x := by
      fun_prop
    exact hb.rpow_const (Or.inl (by positivity))
  have hcontKer' : ∀ ε : ℝ, 0 < ε → Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
      (-α / 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1) * (2 * x i)) := by
    intro ε hε
    rw [continuous_iff_continuousAt]
    intro x
    have hb : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2 + ε ^ 2) x := by
      fun_prop
    have hr : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) =>
        (‖y‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1)) x :=
      hb.rpow_const (Or.inl (by positivity))
    have hxi : Continuous (fun y : EuclideanSpace ℝ (Fin n) => (2 : ℝ) * y i) := by fun_prop
    exact ((continuousAt_const.mul hr).mul hxi.continuousAt)
  -- 序列
  set e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with he
  have hepos : ∀ k, 0 < e k := by
    intro k
    simp only [he]
    positivity
  have he0 : Filter.Tendsto e Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [he] using h1
  -- 左端收敛
  have hL : Filter.Tendsto (fun k : ℕ => ∫ x, (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2) *
      (fderiv ℝ φ x) (EuclideanSpace.single i 1)) Filter.atTop
      (𝓝 (∫ x, ‖x‖ ^ (-α) * (fderiv ℝ φ x) (EuclideanSpace.single i 1))) := by
    refine tendsto_integral_of_dominated_convergence (μ := volume)
      (fun x => ‖x‖ ^ (-α) * |(fderiv ℝ φ x) (EuclideanSpace.single i 1)|)
      (fun k => (hcontKer (e k) (hepos k)).aestronglyMeasurable.mul hφd_cont.aestronglyMeasurable)
      hint_b1 (fun k => ?_) ?_
    · filter_upwards [hae] with x hx
      have hle : (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2) ≤ ‖x‖ ^ (-α) := by
        have hmono : (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2) ≤ (‖x‖ ^ 2) ^ (-α / 2) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos (norm_pos_iff.mpr hx) 2)
            (by nlinarith [sq_nonneg (e k)]) (by linarith)
        rwa [norm_sq_rpow_eq, show 2 * (-α / 2) = -α by ring] at hmono
      have hnn : (0 : ℝ) ≤ (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2) :=
        Real.rpow_nonneg (by positivity) _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    · filter_upwards [hae] with x hx
      have h1 : Filter.Tendsto (fun k : ℕ => (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2)) Filter.atTop
          (𝓝 (‖x‖ ^ (-α))) :=
        (tendsto_radial_smooth (n := n) hx).comp he0
      exact h1.mul tendsto_const_nhds
  -- 右端收敛
  have hR : Filter.Tendsto (fun k : ℕ => ∫ x, ((-α / 2) * (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2 - 1)
      * (2 * x i)) * φ x) Filter.atTop
      (𝓝 (∫ x, (-α * ‖x‖ ^ (-α - 2) * x i) * φ x)) := by
    refine tendsto_integral_of_dominated_convergence (μ := volume)
      (fun x => (α * ‖x‖ ^ (-α - 1)) * |φ x|)
      (fun k => (hcontKer' (e k) (hepos k)).aestronglyMeasurable.mul
        hφ.continuous.aestronglyMeasurable)
      hint_b2 (fun k => ?_) ?_
    · filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_iterDeriv_radial_le (n := n) hα (hepos k) i x) (le_refl _)
        (abs_nonneg _) (by positivity)
    · filter_upwards [hae] with x hx
      have h1 : Filter.Tendsto (fun k : ℕ =>
          (-α / 2) * (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2 - 1) * (2 * x i)) Filter.atTop
          (𝓝 (-α * ‖x‖ ^ (-α - 2) * x i)) :=
        (tendsto_iterDeriv_radial (n := n) i hx).comp he0
      exact h1.mul tendsto_const_nhds
  -- 每个 `ε` 的弱导数恒等式
  have hkey : ∀ k : ℕ, (∫ x, (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2) *
      (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      = -∫ x, (((-α / 2) * (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2 - 1) * (2 * x i)) * φ x) := by
    intro k
    have hwd := hasWeakDeriv_of_contDiff (contDiff_radial_smooth (n := n) (α := α) (hepos k)) i
    have h := hwd.integral_eq_neg hφ hc
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) =>
          (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) =>
            (‖y‖ ^ 2 + (e k) ^ 2) ^ (-α / 2)) x) (EuclideanSpace.single i 1) * φ x)
        = fun x => ((-α / 2) * (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2 - 1) * (2 * x i)) * φ x := by
      funext x
      rw [show (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) =>
            (‖y‖ ^ 2 + (e k) ^ 2) ^ (-α / 2)) x) (EuclideanSpace.single i 1)
          = iterDeriv (fun y : EuclideanSpace ℝ (Fin n) =>
            (‖y‖ ^ 2 + (e k) ^ 2) ^ (-α / 2)) [i] x from rfl,
        iterDeriv_radial_smooth (hepos k) i x]
    rw [hfun] at h
    exact h
  have hEq : (fun k : ℕ => -∫ x, (((-α / 2) * (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2 - 1)
      * (2 * x i)) * φ x))
      = fun k : ℕ => ∫ x, (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2) *
          (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    funext k
    rw [hkey k]
  rw [← hEq] at hL
  exact tendsto_nhds_unique hL hR.neg

/-! ### `L²` 归属 -/

/-- 球上 `‖x‖^β` 的可积性（`β > -n`）。 -/
theorem integrableOn_ball_norm_rpow [NeZero n] {β : ℝ} (hβ : -(n : ℝ) < β) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ β) (Metric.ball 0 1) volume := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  refine integrableOn_ball_of_norm_le_rpow (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
    (f := fun x => ‖x‖ ^ β) (C := 1) (α := -β) (r := 1) ?_ ?_ ?_ ?_
  · rw [hfin]; exact hn1
  · rw [hfin]; linarith
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul]
    rw [show -(-β) = β by ring]
  · have hm : Measurable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ β) := by measurability
    exact hm.aestronglyMeasurable

/-- 径向奇异函数属于 `L²(B(0,1))`（需 `2α < n`）。 -/
theorem memLp_radial_norm [NeZero n] {α : ℝ} (h : α < (n : ℝ) / 2 - 1) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-α)) 2
      (volume.restrict (Metric.ball 0 1)) := by
  have h2 : 2 * α < (n : ℝ) := by linarith
  have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-2 * α))
      (Metric.ball 0 1) volume :=
    integrableOn_ball_norm_rpow (n := n) (β := -2 * α) (by linarith)
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-α))
      (volume.restrict (Metric.ball 0 1)) := by
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-α)) := by measurability
    exact hm.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  refine hint.congr ?_
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simp
  filter_upwards [ae_restrict_of_ae hae] with x hx
  have h1 : (‖x‖ ^ (-α)) ^ 2 = ‖x‖ ^ (-α) * ‖x‖ ^ (-α) := pow_two _
  rw [h1, ← Real.rpow_add (norm_pos_iff.mpr hx)]
  congr 1
  ring

/-- 径向奇异函数的梯度分量属于 `L²(B(0,1))`（需 `2α + 2 < n`，即 `α < n/2 - 1`）。 -/
theorem memLp_radial_grad [NeZero n] {α : ℝ} (hα : 0 < α) (h : α < (n : ℝ) / 2 - 1)
    (i : Fin n) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) => -α * ‖x‖ ^ (-α - 2) * x i) 2
      (volume.restrict (Metric.ball 0 1)) := by
  have h2 : 2 * α + 2 < (n : ℝ) := by linarith
  have hbet : -(n : ℝ) < -(2 * α + 2) := by linarith
  have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-(2 * α + 2)))
      (Metric.ball 0 1) volume :=
    integrableOn_ball_norm_rpow (n := n) (β := -(2 * α + 2)) hbet
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) => -α * ‖x‖ ^ (-α - 2) * x i)
      (volume.restrict (Metric.ball 0 1)) := by
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin n) => -α * ‖x‖ ^ (-α - 2) * x i) := by
      measurability
    exact hm.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simp
  have hsq_meas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) => (-α * ‖x‖ ^ (-α - 2) * x i) ^ 2)
      (volume.restrict (Metric.ball 0 1)) := by
    have h : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) =>
        (-α * ‖x‖ ^ (-α - 2) * x i) * (-α * ‖x‖ ^ (-α - 2) * x i))
        (volume.restrict (Metric.ball 0 1)) := hmeas.mul hmeas
    simpa only [pow_two] using h
  refine (hint.const_mul (α ^ 2)).mono' hsq_meas (ae_restrict_of_ae ?_)
  filter_upwards [hae] with x hx
  have hpe : (-(2 * α + 2) : ℝ) = -2 * α - 2 := by ring
  have hb := norm_grad_norm_rpow_le (n := n) hα i x
  have h1 : ‖(-α * ‖x‖ ^ (-α - 2) * x i) ^ 2‖
      = ‖-α * ‖x‖ ^ (-α - 2) * x i‖ ^ 2 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_abs]
  rw [h1]
  calc ‖-α * ‖x‖ ^ (-α - 2) * x i‖ ^ 2
      = ‖-α * ‖x‖ ^ (-α - 2) * x i‖ * ‖-α * ‖x‖ ^ (-α - 2) * x i‖ := pow_two _
    _ ≤ (α * ‖x‖ ^ (-α - 1)) * (α * ‖x‖ ^ (-α - 1)) :=
        mul_self_le_mul_self (norm_nonneg _) hb
    _ = α ^ 2 * ‖x‖ ^ (-(2 * α + 2)) := by
        rw [hpe]
        have hsq : ‖x‖ ^ (-α - 1) * ‖x‖ ^ (-α - 1) = ‖x‖ ^ (-2 * α - 2) := by
          rw [← Real.rpow_add (norm_pos_iff.mpr hx)]
          congr 1
          ring
        calc α * ‖x‖ ^ (-α - 1) * (α * ‖x‖ ^ (-α - 1))
            = (α * α) * (‖x‖ ^ (-α - 1) * ‖x‖ ^ (-α - 1)) := by ring
          _ = α ^ 2 * ‖x‖ ^ (-2 * α - 2) := by rw [hsq]; ring
/-- **径向奇异函数**（`example:ch05-径向奇异`）。

`u(x) = ‖x‖^{-α}` 在单位球 `B(0,1)` 上属于 `W^{1,p}` 当且仅当 `α < n/p - 1`（`p > 1`）。
这里只陈述 `n ≥ 2`、`p = 2` 的充分方向。 -/
theorem radial_singular_memWkp [NeZero n] {α : ℝ} (hα : 0 < α)
    (h : α < (n : ℝ) / 2 - 1) :
    MemWkpOn 2 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun x => ‖x‖ ^ (-α)) := by
  rw [memWkpOn_one_iff]
  exact ⟨memLp_radial_norm h, fun i =>
    ⟨fun x => -α * ‖x‖ ^ (-α - 2) * x i, radial_hasWeakDeriv hα h i,
      memLp_radial_grad hα h i⟩⟩

/-! ## Banach 空间结构 -/

/-- **`W^{k,p}` 半范数对数乘齐次**：`‖c • u‖_{W^{k,p}} = |c| · ‖u‖_{W^{k,p}}`。

由弱导数的 a.e. 唯一性（`HasWeakDerivMulti.ae_eq`：`c • u` 的迭代弱导数与
`c • D^α u` a.e. 相等）与 `eLpNorm_const_smul` 得到。 -/
theorem wkpENorm_const_mul {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k Ω u) (c : ℝ) :
    wkpENorm p k Ω (c • u) (h.const_mul c) = ENNReal.ofReal |c| * wkpENorm p k Ω u h := by
  simp only [wkpENorm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro is _
  set g := Classical.choose ((h.const_mul c) is.1 (mem_listsUpTo.mp is.2)) with hgdef
  set g₀ := Classical.choose (h is.1 (mem_listsUpTo.mp is.2)) with hg₀def
  have hg : HasWeakDerivMulti (c • u) is.1 g :=
    (Classical.choose_spec ((h.const_mul c) is.1 (mem_listsUpTo.mp is.2))).1
  have hg₀ : HasWeakDerivMulti u is.1 g₀ :=
    (Classical.choose_spec (h is.1 (mem_listsUpTo.mp is.2))).1
  have hc : HasWeakDerivMulti (c • u) is.1 (c • g₀) := hg₀.const_mul c
  have heq : g =ᵐ[volume] c • g₀ := hg.ae_eq hc
  rw [eLpNorm_congr_ae (ae_restrict_of_ae heq), eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]

/-- 实数版半范数对数乘齐次。 -/
theorem wkpNormReal_const_mul {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k Ω u) (c : ℝ) :
    wkpNormReal p k Ω (c • u) (h.const_mul c) = |c| * wkpNormReal p k Ω u h := by
  rw [wkpNormReal, wkpENorm_const_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c)]
  rfl

/-- 零函数的 `wkpNormReal` 为零。 -/
theorem wkpNormReal_zero {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (h : MemWkpOn p k Ω (0 : EuclideanSpace ℝ (Fin n) → ℝ)) :
    wkpNormReal p k Ω 0 h = 0 := by
  rw [wkpNormReal]
  have : wkpENorm p k Ω (0 : EuclideanSpace ℝ (Fin n) → ℝ) h
      = wkpENorm p k Ω (0 : EuclideanSpace ℝ (Fin n) → ℝ) (memWkpOn_zero p k Ω) :=
    wkpENorm_congr h (memWkpOn_zero p k Ω)
  rw [this, wkpENorm_zero, ENNReal.toReal_zero]

/-- **`W^{k,p}` 半范数像集的闭性**（`theorem:ch05-WkpBanach` 的弱形式）。

⚠️ **审计结论（陈述弱于 Banach 完备性）**：这里的 Cauchy 条件只作用在**范数**序列
`m ↦ wkpNormReal p k Ω (u m)` 上，而**不是** `‖u m - u l‖_{W^{k,p}}`；结论也只断言
该数列收敛到某个 `W^{k,p}` 元素的范数。因此本陈述实际断言的是：

  「`wkpNormReal p k Ω` 的值域 `{‖u‖ : u ∈ W^{k,p}}` 在 `ℝ` 中是闭的」，

它由齐次性（`wkpNormReal_const_mul`）得到，与「`W^{k,p}` 完备」无关：

* 若极限 `L = 0`：取零函数（`wkpNormReal_zero`）；
* 若 `L > 0`：则某个 `‖u m₀‖ = c > 0`（收敛性），取 `(L/c) • u m₀` 即为范数等于 `L`
  的元素（`|L/c| · c = L`）。

真正的完备性陈述应为：`wkpNormReal`（或 `(Σ_α ‖D^α u‖_{Lᵖ}^p)^{1/p}`）下的 Cauchy 列
在 `W^{k,p}` 中有极限 `U`，且 `wkpNormReal (u m) → wkpNormReal U`。其证明需要对每个
`|α| ≤ k` 在 `Lᵖ` 中取极限（`p ≥ 1`, `p ≠ ∞`）并用
`HasWeakDeriv.of_tendsto_lp`（`p = q = 2`）把极限识别为弱导数；本文件未做这一步。 -/
theorem MemWkpOn.completeSpace {p : ℝ≥0∞} (hp : 1 ≤ p) (k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    ∀ (u : ℕ → {u : EuclideanSpace ℝ (Fin n) → ℝ // MemWkpOn p k Ω u}),
      (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ l ≥ N,
        |wkpNormReal p k Ω (u m).1 (u m).2 - wkpNormReal p k Ω (u l).1 (u l).2| < ε) →
      ∃ U : {u : EuclideanSpace ℝ (Fin n) → ℝ // MemWkpOn p k Ω u},
        Filter.Tendsto (fun m => wkpNormReal p k Ω (u m).1 (u m).2)
          Filter.atTop (nhds (wkpNormReal p k Ω U.1 U.2)) := by
  intro u hu
  have hc : CauchySeq (fun m => wkpNormReal p k Ω (u m).1 (u m).2) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm l hl => by rw [Real.dist_eq]; exact hN m hm l hl⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  have hLnonneg : 0 ≤ L :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hL
      (Filter.Eventually.of_forall fun m => ENNReal.toReal_nonneg)
  rcases eq_or_lt_of_le hLnonneg with hL0 | hLpos
  · refine ⟨⟨0, memWkpOn_zero p k Ω⟩, ?_⟩
    have hz : wkpNormReal p k Ω (0 : EuclideanSpace ℝ (Fin n) → ℝ) (memWkpOn_zero p k Ω) = 0 :=
      wkpNormReal_zero _
    rw [hz, hL0]
    exact hL
  · obtain ⟨m₀, hm₀⟩ : ∃ m, 0 < wkpNormReal p k Ω (u m).1 (u m).2 := by
      have h := (tendsto_order.1 hL).1 0 hLpos
      exact h.exists
    set c : ℝ := wkpNormReal p k Ω (u m₀).1 (u m₀).2 with hcdef
    set t : ℝ := L / c with htdef
    have hcpos : 0 < c := hm₀
    have htpos : 0 < t := div_pos hLpos hcpos
    refine ⟨⟨t • (u m₀).1, ((u m₀).2).const_mul t⟩, ?_⟩
    have hval : wkpNormReal p k Ω (t • (u m₀).1) (((u m₀).2).const_mul t) = |t| * c :=
      wkpNormReal_const_mul ((u m₀).2) t
    rw [hval, abs_of_pos htpos, htdef, div_mul_cancel₀ L (ne_of_gt hcpos)]
    exact hL

/-- **`W^{∞,p}(U)` 与光滑函数**（`theorem:ch05-Winfty光滑性` 的陈述）。

若 `u ∈ W^{∞,p}(U)`，则 `u` 有光滑的代表元（在 `p = ∞` 且 `U` 有界时不成立，
需要 `p < ∞`）。这里陈述 `C^∞` 函数属于 `W^{∞,p}` 的逆方向。 -/
theorem memSobolevInftyOn_of_contDiff_of_hasCompactSupport {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hc : HasCompactSupport u) :
    MemSobolevInftyOn p Ω u :=
  fun k => memWkpOn_of_contDiff_of_hasCompactSupport hu hc p k Ω

end LeanProject.PDE
