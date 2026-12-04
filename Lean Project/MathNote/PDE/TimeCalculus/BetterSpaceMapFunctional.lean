import MathNote.PDE.TimeCalculus.BetterSpaceMapTail
import MathNote.PDE.TimeCalculus.BetterSpaceMapTestClass

/-!
# `betterSpaceMap` 第 4 步：**泛函值**检验类的延拓（`C_c^∞(Ω) ⟹ H^1_0(Ω)`）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`，Evans §5.9 定理 4）。

第 3 步（`BetterSpaceMapTail.hasWeakDerivTime_iterDeriv_tail`）给出的恒等式是

`∫_t φ'(t)·∫_Ω (D^αu(t))·w = ∫_t φ(t)·weakPairingH1Zero Ω (D^{α.tail}v(t)) (α.head) w`，

右端内层**不是函数配对** `∫_Ω v_t·w`，而是泛函 `w ↦ ∫_Ω g_t·∂_i w`
（`g_t = D^{α.tail}v(t)`，即砖③ 的 `weakPairingH1Zero Ω g_t i w`，`H^{-1}` 方向的载体）。
因此 `BetterSpaceMapTestClass.hasWeakDerivTimeAgainst_of_memWkp0On`（3c）**不能直接套用**：
3c 处理的是两端的函数配对 `∫_Ω u_t·w` 与 `∫_Ω v_t·w`。

本文件补上这一块：把 `w` 从 `C_c^∞(Ω)` 扩到 `H^1_0(Ω)`（`MemWkp0On 2 1`），
右端保持泛函形式。两侧对 `w` 的连续性分别是

* 左侧 `|∫_Ω u_t·w| ≤ ‖u_t‖_{L²}‖w‖_{L²}`（`abs_integral_mul_le_lpNorm_two`）；
* 右侧 `|weakPairingH1Zero Ω g_t i w| ≤ ‖g_t‖_{L²}‖w‖_{H^1}`
  （砖③ `abs_weakPairingH1Zero_le`）。

## 证明策略（关键：两侧都归约到**函数配对**）

`MemWkp0On` 自带试验逼近列 `wₘ → w`（对每个 `|α| ≤ 1` 的 `D^α` 在 `L²` 中收敛）。
取 `G w := Classical.choose (hw [i] …)`（`∂_i w` 的代表），则按砖③ 的定义
`weakPairingH1Zero Ω g_t i w = ∫_Ω g_t·G w` **逐字成立**（`weakPairingH1Zero_apply`）。
于是右端的两条曲线

`t ↦ ∫_Ω g_t·G(wₘ m)`、`t ↦ ∫_Ω g_t·G(w)`

本身又是**函数配对**，故 `tendsto_integral_mul_integral_mul`
（`BetterSpaceMapTestClass`，3c 用过的同一条）可以**直接**给出右侧沿 `m` 的收敛，
只需 `∂_i wₘ → ∂_i w` 在 `L²` 中（由 `MemWkp0On` 的第三分量与弱导数的 a.e. 唯一性）。
左侧同理（用 `wₘ → w` 的 `L²` 收敛）。最后由试验函数上的恒等式 `hkey` 与
`tendsto_nhds_unique` 收尾。

## 剩余缺口（精确）

`hu_meas`/`hg_meas`（`Function.uncurry` 的联合强可测性）与 3c 的假设同类：本库
`MemL2HmTime` 只把**零阶**类的强可测性写进定义，各阶弱导数代表 `hmzDerivRep` 的
联合强可测性尚未证明（见 `OtherSpaces.lean` 中 `MemL2HmTime` docstring 的「仍待补」）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

set_option maxHeartbeats 1000000

/-- **第 4 步（泛函值检验类延拓）**：若时间积分恒等式对一切试验函数 `ψ ∈ C_c^∞(Ω)` 成立，
则它对一切 `w ∈ H^1_0(Ω)` 也成立——**右端保持泛函形式** `weakPairingH1Zero Ω (g t) i w`。

假设：

* `hu_ae`、`hu_Lp`、`hu_meas`：`u` 的 `L²(0,T;L²(Ω))` 资料（左侧配对的可积性/可测性）；
* `hg_ae`、`hg_Lp`、`hg_meas`：`g` 的同类资料（右侧泛函的核）；
* `hkey`：试验函数上的恒等式（第 1–3 步的输出）。

证明见文件头：把 `weakPairingH1Zero` 按定义展开成 `∫_Ω g_t·∂_i w` 之后，
两侧都是函数配对，各用一次 `tendsto_integral_mul_integral_mul`；由 `hkey` 与
`tendsto_nhds_unique` 得结论。 -/
theorem hasWeakDerivTime_functional_of_memWkp0On
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hu_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemLp (u t) 2 (volume.restrict Ω))
    (hu_Lp : MemLp (fun t => (eLpNorm (u t) 2 (volume.restrict Ω)).toReal) 2
      (volume.restrict (Set.Ioo 0 T)))
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω)))
    (hg_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemLp (g t) 2 (volume.restrict Ω))
    (hg_Lp : MemLp (fun t => (eLpNorm (g t) 2 (volume.restrict Ω)).toReal) 2
      (volume.restrict (Set.Ioo 0 T)))
    (hg_meas : AEStronglyMeasurable (Function.uncurry g)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω)))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hcφ : HasCompactSupport φ)
    (hkey : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, TestFunction Ω ψ →
      (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, u t x * ψ x)) =
        ∫ t in Set.Ioo 0 T, φ t * weakPairingH1Zero Ω (g t) i ψ)
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (hw : MemWkp0On 2 1 Ω w) :
    (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, u t x * w x)) =
      ∫ t in Set.Ioo 0 T, φ t * weakPairingH1Zero Ω (g t) i w := by
  classical
  obtain ⟨hwkp, wₘ, hwₘ_test, hwₘ_conv⟩ := hw
  -- `∂_i w` 的代表 `Gw`、`∂_i (wₘ m)` 的代表 `Gₘ m`（与 `weakPairingH1Zero` 的定义一致）
  set Gw : EuclideanSpace ℝ (Fin n) → ℝ :=
    Classical.choose (hwkp [i] (length_singleton_le_one i)) with hGwdef
  set Gₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m =>
    Classical.choose (memWkpOn_of_contDiff_of_hasCompactSupport (hwₘ_test m).contDiff
      (hwₘ_test m).hasCompactSupport 2 1 Ω [i] (length_singleton_le_one i)) with hGₘdef
  -- `w` 的 `L²` 成员性
  have hw_mem : MemLp w 2 (volume.restrict Ω) := by
    obtain ⟨g1, hg1, hl1⟩ := hwkp [] (by simp)
    have hg1' : g1 = w := hg1
    rwa [hg1'] at hl1
  -- `wₘ m` 的 `L²` 成员性
  have hwₘ_mem : ∀ m, MemLp (wₘ m) 2 (volume.restrict Ω) := fun m =>
    ((hwₘ_test m).contDiff.continuous.memLp_of_hasCompactSupport
      (hwₘ_test m).hasCompactSupport).mono_measure Measure.restrict_le_self
  -- `wₘ → w` 在 `L²(Ω)` 中
  have hε : Tendsto (fun m => (eLpNorm (fun x => wₘ m x - w x) 2
      (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
    obtain ⟨g0, hg0, ht0⟩ := hwₘ_conv [] (by simp)
    have hg0' : g0 = w := hg0
    rw [hg0'] at ht0
    exact (ENNReal.tendsto_toReal (by simp)).comp ht0
  -- 右侧代表的数据
  have hGw_mem : MemLp Gw 2 (volume.restrict Ω) :=
    (Classical.choose_spec (hwkp [i] (length_singleton_le_one i))).2
  have hGₘ_mem : ∀ m, MemLp (Gₘ m) 2 (volume.restrict Ω) := fun m =>
    (Classical.choose_spec (memWkpOn_of_contDiff_of_hasCompactSupport (hwₘ_test m).contDiff
      (hwₘ_test m).hasCompactSupport 2 1 Ω [i] (length_singleton_le_one i))).2
  -- `∂_i wₘ → ∂_i w` 在 `L²(Ω)` 中
  have hε' : Tendsto (fun m => (eLpNorm (fun x => Gₘ m x - Gw x) 2
      (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
    obtain ⟨g₁, hg₁, ht₁⟩ := hwₘ_conv [i] (length_singleton_le_one i)
    -- 代表比对：`Gₘ m =ᵐ iterDeriv (wₘ m) [i]`、`Gw =ᵐ g₁`
    have hGₘ_eq : ∀ m, Gₘ m =ᵐ[volume.restrict Ω] iterDeriv (wₘ m) [i] := by
      intro m
      have h1 : HasWeakDerivMulti (wₘ m) [i] (Gₘ m) :=
        (Classical.choose_spec (memWkpOn_of_contDiff_of_hasCompactSupport (hwₘ_test m).contDiff
          (hwₘ_test m).hasCompactSupport 2 1 Ω [i] (length_singleton_le_one i))).1
      have h2 : HasWeakDerivMulti (wₘ m) [i] (iterDeriv (wₘ m) [i]) :=
        hasWeakDerivMulti_iterDeriv (hwₘ_test m).contDiff [i]
      exact ae_restrict_of_ae (h1.ae_eq h2)
    have hGw_eq : Gw =ᵐ[volume.restrict Ω] g₁ := by
      have h1 : HasWeakDerivMulti w [i] Gw :=
        (Classical.choose_spec (hwkp [i] (length_singleton_le_one i))).1
      exact ae_restrict_of_ae (h1.ae_eq hg₁)
    have hfun : (fun m => (eLpNorm (fun x => Gₘ m x - Gw x) 2 (volume.restrict Ω)).toReal)
        = fun m => (eLpNorm (fun x => iterDeriv (wₘ m) [i] x - g₁ x) 2
            (volume.restrict Ω)).toReal := by
      funext m
      have h' : ∀ᵐ x ∂(volume.restrict Ω),
          Gₘ m x - Gw x = iterDeriv (wₘ m) [i] x - g₁ x := by
        filter_upwards [hGₘ_eq m, hGw_eq] with x h1 h2
        rw [h1, h2]
      rw [eLpNorm_congr_ae h']
    rw [hfun]
    exact (ENNReal.tendsto_toReal (by simp)).comp ht₁
  -- 左侧沿 `m` 收敛
  have hA := tendsto_integral_mul_integral_mul hu_ae hu_Lp hu_meas hcφ.deriv
    (hφ.continuous_deriv (by simp)) hwₘ_mem hw_mem hε
  -- 右侧沿 `m` 收敛（把 `weakPairingH1Zero` 展开成函数配对）
  have hB := tendsto_integral_mul_integral_mul hg_ae hg_Lp hg_meas hcφ hφ.continuous
    hGₘ_mem hGw_mem hε'
  -- `hB` 的极限值换成泛函形式
  have hlim : (∫ t in Set.Ioo 0 T, φ t * ∫ x in Ω, g t x * Gw x)
      = ∫ t in Set.Ioo 0 T, φ t * weakPairingH1Zero Ω (g t) i w := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show φ t * (∫ x in Ω, g t x * Gw x) = φ t * weakPairingH1Zero Ω (g t) i w
    rw [weakPairingH1Zero_apply hwkp]
  -- `hB` 的序列值换成泛函形式
  have hseq : (fun m => ∫ t in Set.Ioo 0 T, φ t * ∫ x in Ω, g t x * Gₘ m x)
      = fun m => ∫ t in Set.Ioo 0 T,
          φ t * weakPairingH1Zero Ω (g t) i (wₘ m) := by
    funext m
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show φ t * (∫ x in Ω, g t x * Gₘ m x)
      = φ t * weakPairingH1Zero Ω (g t) i (wₘ m)
    rw [weakPairingH1Zero_apply (memWkpOn_of_contDiff_of_hasCompactSupport
      (hwₘ_test m).contDiff (hwₘ_test m).hasCompactSupport 2 1 Ω)]
  rw [hseq, hlim] at hB
  -- 试验函数上的恒等式
  have hkey' : ∀ m, (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, u t x * wₘ m x))
      = ∫ t in Set.Ioo 0 T, φ t * weakPairingH1Zero Ω (g t) i (wₘ m) :=
    fun m => hkey (wₘ m) (hwₘ_test m)
  exact tendsto_nhds_unique hA (hB.congr' (Eventually.of_forall fun m => (hkey' m).symm))

end otherSpaces

end LeanProject.PDE
