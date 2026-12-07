import MathNote.PDE.Ch05.S02k_Winf
import MathNote.PDE.WeakDeriv.SobolevInfty
import MathNote.PDE.WeakDeriv.WkpNormCompare

/-!
# 第 5 章 §5.2 `proposition:ch05-Winftyp` (2)：Step 1–2

对应 LaTeX：`contents/Chapter-05/section-02.tex` 的
`\label{proposition:ch05-Winftyp-2}`（第 1710 行陈述，第 1898–2305 行证明）：

> (2) `W^{\infty,p}(U)` 上不存在与上述 Fréchet 拓扑相容的完备范数，
> 因此 `W^{\infty,p}(U)` 一般不是 Banach 空间。

## 「与 Fréchet 拓扑相容」的载体

笔记第 1898–1905 行把相容性写成收敛性的等价（笔记 `\eqref{eqNJNZNJASKDJIW}`）：
`\|u_m-u\|\to0 \iff \|u_m-u\|_{W^{k,p}(U)}\to0,\ \forall k\geqslant0`。
本文件以这个收敛等价作为相容性的定义（`CompatibleWithFrechet`）。

## `n = 0` 的情形（笔记未提）

当 `n = 0` 时 `EuclideanSpace ℝ (Fin 0)` 是单点空间，`\|u\| := |u(0)|` 就是
`W^{\infty,p}(U)` 上与 Fréchet 拓扑相容的完备范数，命题按字面为假。
故主定理带假设 `1 ≤ n`。

## 本文件的内容

* `CompatibleWithFrechet`：相容性的定义（笔记 `\eqref{eqNJNZNJASKDJIW}`）；
* `exists_wkpENorm_ball_subset`：笔记 Step 1（第 1907–1961 行）；
* `exists_wkpENorm_succ_le_mul`：笔记 Step 2（第 1963–2025 行）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- **与 `W^{\infty,p}(Ω)` 的 Fréchet 拓扑相容**
（笔记 `\eqref{eqNJNZNJASKDJIW}`，第 1899–1903 行）。

`N`（待证不存在的「范数」）与 Fréchet 拓扑相容，定义为：对 `W^{\infty,p}(Ω)` 中任意
序列 `u_m` 与极限 `U`，`N(u_m - U) → 0` 与「各阶 `W^{k,p}` 半范数同时 `→ 0`」等价。
这正是笔记给出的相容性条件；范数公理另行作为假设列出。 -/
def CompatibleWithFrechet (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (N : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : Prop :=
  ∀ (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : ∀ m, MemSobolevInftyOn p Ω (u m)) (hU : MemSobolevInftyOn p Ω U),
    (Tendsto (fun m => N (u m - U)) atTop (𝓝 0) ↔
      ∀ k, Tendsto (fun m => (wkpENorm p k Ω (u m - U) ((hu m k).sub (hU k))).toReal)
        atTop (𝓝 0))

/-- `W^{∞,p}(Ω)` 含零函数。 -/
theorem memSobolevInftyOn_zero' (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    MemSobolevInftyOn p Ω (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
  fun k => memWkpOn_zero p k Ω

/-! ## 笔记 Step 1：单位球包含某个 `W^{k,p}`-球 -/

/-- **笔记 Step 1**（`section-02.tex` 第 1907–1961 行）。

笔记原文（第 1909–1914 行）：

> 我们断言：存在 `k\geqslant0` 和 `\varepsilon>0`，使得
> `\{u\in W^{\infty,p}(U):\|u\|_{W^{k,p}}<\varepsilon\}\subseteq
> \{u\in W^{\infty,p}(U):\|u\|<1\}`。

假设对应：
* 笔记「`\|\cdot\|` 与 Fréchet 拓扑相容」↔ `hc : CompatibleWithFrechet p Ω N`；
* 笔记「`\|\cdot\|` 是范数（非负）」↔ `hN : ∀ u, 0 ≤ N u`（本步只用到非负性）。

结论对应：`∃ k ε, 0 < ε ∧ ∀ u, u ∈ W^{∞,p} → ‖u‖_{W^{k,p}} < ε → N u < 1`。

证明（笔记第 1916–1961 行，反证法）：若断言不成立，则对每个 `n` 可取 `u_n` 使
`\|u_n\|_{W^{n,p}}<\delta_n`、`\|u_n\|\geqslant1`。笔记用单调性
`\|u\|_{W^{k,p}} \leqslant C_{k,n}\|u\|_{W^{n,p}}`（第 1924–1931 行）；
本库有常数 `1` 的精确版本 `wkpENorm_le_of_memSobolevInftyOn`，故取
`δ_n = 1/(n+1)`（对应笔记第 1932–1935 行的「`C_{k,n}δ_n<1/n`」）。
固定 `k`，当 `n ≥ k` 时 `\|u_n\|_{W^{k,p}} < 1/(n+1) \to 0`（第 1949–1952 行），
故 `u_n \to 0` 于每个 `W^{k,p}`；由相容性 `\|u_n\|\to0`（第 1957–1959 行），
与 `\|u_n\|\geqslant1` 矛盾（第 1960–1961 行）。 -/
theorem exists_wkpENorm_ball_subset {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {N : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hN : ∀ u, 0 ≤ N u)
    (hc : CompatibleWithFrechet p Ω N) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemSobolevInftyOn p Ω u),
        (wkpENorm p k Ω u (hu k)).toReal < ε → N u < 1 := by
  classical
  by_contra hcon
  -- 反设：对任意 `k`、`ε>0` 都有反例
  have hstep : ∀ k : ℕ, ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ∃ hu : MemSobolevInftyOn p Ω u,
        (wkpENorm p k Ω u (hu k)).toReal < 1 / ((k : ℝ) + 1) ∧ 1 ≤ N u := by
    intro k
    by_contra h
    exact hcon ⟨k, 1 / ((k : ℝ) + 1), by positivity,
      fun u hu hlt => not_le.mp fun hge => h ⟨u, hu, hlt, hge⟩⟩
  choose u hu hsmall hbig using hstep
  -- 各阶半范数都 → 0
  have hsem : ∀ k, Tendsto (fun m => (wkpENorm p k Ω (u m) (hu m k)).toReal) atTop (𝓝 0) := by
    intro k
    have hgeo : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero' (Eventually.of_forall fun m => ENNReal.toReal_nonneg) ?_ hgeo
    refine Eventually.mono (eventually_ge_atTop k) ?_
    intro m hm
    have h1 : wkpENorm p k Ω (u m) (hu m k) ≤ wkpENorm p m Ω (u m) (hu m m) :=
      wkpENorm_le_of_memSobolevInftyOn hm (hu m)
    have h2 : wkpENorm p m Ω (u m) (hu m m) < ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
      rw [← ENNReal.toReal_lt_toReal (wkpENorm_lt_top _).ne ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)]
      exact hsmall m
    calc (wkpENorm p k Ω (u m) (hu m k)).toReal
        ≤ (wkpENorm p m Ω (u m) (hu m m)).toReal :=
          ENNReal.toReal_mono (wkpENorm_lt_top _).ne h1
      _ ≤ 1 / ((m : ℝ) + 1) := by
          rw [← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1))]
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_of_lt h2)
  have hzero : MemSobolevInftyOn p Ω (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
    memSobolevInftyOn_zero' p Ω
  -- 把 `u m - 0` 的半范数换成 `u m` 的半范数
  have hsem' : ∀ k, Tendsto
      (fun m => (wkpENorm p k Ω (u m - 0) ((hu m k).sub (hzero k))).toReal) atTop (𝓝 0) := by
    intro k
    have heq : (fun m => (wkpENorm p k Ω (u m) (hu m k)).toReal)
        = fun m => (wkpENorm p k Ω (u m - 0) ((hu m k).sub (hzero k))).toReal := by
      funext m
      rw [wkpENorm_congr_ae ((hu m k).sub (hzero k)) (hu m k)
        (by filter_upwards with x; simp)]
    rw [← heq]
    exact hsem k
  -- 相容性 ⟹ `N (u m) → 0`
  have hL : Tendsto (fun m => N (u m - 0)) atTop (𝓝 0) := (hc u 0 hu hzero).mpr hsem'
  obtain ⟨m, hm⟩ := ((tendsto_order.1 hL).2 1 zero_lt_one).exists
  have h1 : (1 : ℝ) ≤ N (u m - 0) := by simpa using hbig m
  exact absurd hm (not_lt.mpr h1)

/-! ## 笔记 Step 2：`‖·‖_{W^{k+1,p}} ≤ M‖·‖` -/

/-- **笔记 Step 2**（`section-02.tex` 第 1963–2025 行）。

笔记原文（第 1973–1977 行）：

> 下面证明存在 `M>0`，使得 `\|u\|_{W^{k+1,p}}\leqslant M\|u\|`，
> `\forall u\in W^{\infty,p}(U)`。

假设对应：
* 笔记「`\|\cdot\|` 是范数」↔ `hN`（非负）、`hhom`（齐次性）、`hpd`（`\|u\|=0 ⇒ u=0`）；
* 笔记「相容」↔ `hc : CompatibleWithFrechet p Ω N`；
* `hΩ : IsOpen Ω`、`hp : 1 ≤ p`：用于「`\|v_n\|=0` ⇒ `v_n=0` ⇒ `\|v_n\|_{W^{k+1,p}}=0`」。

证明（笔记第 1978–2018 行，反证法）：若不存在这样的 `M`，则对每个 `n` 有 `v_n` 使
`\|v_n\|_{W^{k+1,p}} > n\|v_n\|`。若 `\|v_n\|=0`，由 `hpd` 得 `v_n=0`（a.e.），
故 `\|v_n\|_{W^{k+1,p}}=0`，与上式矛盾（第 1986–1990 行）；故 `\|v_n\|>0`。
取 `c_n` 使 `n<c_n<\|v_n\|_{W^{k+1,p}}/\|v_n\|`（第 1991–1994 行），令
`u_n:=v_n/(c_n\|v_n\|)`（第 1995–1998 行），则 `\|u_n\|=1/c_n<1/n`（第 2000–2002 行）
且 `\|u_n\|_{W^{k+1,p}}>1`（第 2004–2007 行）。由相容性
`\|u_n\|_{W^{k+1,p}}\to0`（第 2014–2017 行），与 `>1` 矛盾（第 2018 行）。

结论对应：`∃ M > 0, ∀ u ∈ W^{∞,p}, ‖u‖_{W^{k+1,p}} ≤ M·N u`（`toReal` 形式）。 -/
theorem exists_wkpENorm_succ_le_mul {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {N : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hN : ∀ u, 0 ≤ N u) (hhom : ∀ (c : ℝ) (u), N (c • u) = |c| * N u)
    (hpd : ∀ u, N u = 0 → u =ᵐ[volume.restrict Ω] 0)
    (hc : CompatibleWithFrechet p Ω N) (hp : 1 ≤ p) (hΩ : IsOpen Ω) (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemSobolevInftyOn p Ω u),
        (wkpENorm p (k + 1) Ω u (hu (k + 1))).toReal ≤ M * N u := by
  classical
  by_contra hcon
  -- 反设：对每个 `m`，`v_m` 使 `(m+1)‖v_m‖ < ‖v_m‖_{W^{k+1,p}}`
  have hstep : ∀ m : ℕ, ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ∃ hv : MemSobolevInftyOn p Ω v,
        ((m : ℝ) + 1) * N v < (wkpENorm p (k + 1) Ω v (hv (k + 1))).toReal := by
    intro m
    by_contra h
    exact hcon ⟨(m : ℝ) + 1, by positivity,
      fun v hv => not_lt.mp fun hlt => h ⟨v, hv, hlt⟩⟩
  choose v hv hgt using hstep
  -- `‖v_m‖ > 0`（否则 `v_m = 0` a.e.，与不等式矛盾）
  have hNpos : ∀ m : ℕ, 0 < N (v m) := by
    intro m
    rcases eq_or_lt_of_le (hN (v m)) with h | h
    · exfalso
      have h1 : wkpENorm p (k + 1) Ω (v m) (hv m (k + 1)) = 0 :=
        wkpENorm_eq_zero_of_ae_eq_zero_on hp hΩ (hv m (k + 1)) (hpd (v m) h.symm)
      have h2 : ((m : ℝ) + 1) * N (v m)
          < (wkpENorm p (k + 1) Ω (v m) (hv m (k + 1))).toReal := hgt m
      rw [← h, mul_zero, h1, ENNReal.toReal_zero] at h2
      exact lt_irrefl 0 h2
    · exact h
  -- 取 `c_m`
  have hc_exists : ∀ m : ℕ, ∃ c : ℝ, (m : ℝ) + 1 < c ∧
      c * N (v m) < (wkpENorm p (k + 1) Ω (v m) (hv m (k + 1))).toReal := by
    intro m
    obtain ⟨c, hc1, hc2⟩ := exists_between (hgt m)
    refine ⟨c / N (v m), ?_, ?_⟩
    · rw [lt_div_iff₀ (hNpos m)]; linarith
    · rw [div_mul_cancel₀ _ (ne_of_gt (hNpos m))]; exact hc2
  choose c hc1 hc2 using hc_exists
  have hcpos : ∀ m : ℕ, 0 < c m := fun m => by linarith [hc1 m]
  -- `u_m := v_m / (c_m ‖v_m‖)`
  set u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m => (c m * N (v m))⁻¹ • v m with hu_def
  have hu : ∀ m, MemSobolevInftyOn p Ω (u m) := fun m k => (hv m k).const_mul _
  have hNu : ∀ m : ℕ, N (u m) = 1 / c m := by
    intro m
    have hcne : c m ≠ 0 := ne_of_gt (hcpos m)
    have hNne : N (v m) ≠ 0 := ne_of_gt (hNpos m)
    have h2 : |(c m * N (v m))⁻¹| = (c m * N (v m))⁻¹ :=
      abs_of_pos (inv_pos.mpr (mul_pos (hcpos m) (hNpos m)))
    show N ((c m * N (v m))⁻¹ • v m) = 1 / c m
    rw [hhom, h2, mul_inv_rev,
      show (N (v m))⁻¹ * (c m)⁻¹ * N (v m) = (c m)⁻¹ * ((N (v m))⁻¹ * N (v m)) by ring,
      inv_mul_cancel₀ hNne, mul_one, one_div]
  have hNu_tendsto : Tendsto (fun m => N (u m)) atTop (𝓝 0) := by
    have hle : ∀ m : ℕ, N (u m) ≤ 1 / ((m : ℝ) + 1) := by
      intro m
      rw [hNu m]
      exact le_of_lt (one_div_lt_one_div_of_lt (by positivity) (hc1 m))
    refine squeeze_zero' (Eventually.of_forall fun m => hN (u m))
      (Eventually.of_forall hle) tendsto_one_div_add_atTop_nhds_zero_nat
  have hzero : MemSobolevInftyOn p Ω (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
    memSobolevInftyOn_zero' p Ω
  have hL : Tendsto (fun m => N (u m - 0)) atTop (𝓝 0) := by
    have heq : (fun m => N (u m - 0)) = fun m => N (u m) := by
      funext m; rw [sub_zero]
    rw [heq]; exact hNu_tendsto
  have hR := (hc u 0 hu hzero).mp hL (k + 1)
  -- `‖u_m‖_{W^{k+1,p}} > 1`
  have hbig : ∀ m : ℕ, 1 < (wkpENorm p (k + 1) Ω (u m) (hu m (k + 1))).toReal := by
    intro m
    have h1 : wkpENorm p (k + 1) Ω (u m) (hu m (k + 1))
        = wkpENorm p (k + 1) Ω ((c m * N (v m))⁻¹ • v m)
            ((hv m (k + 1)).const_mul _) :=
      wkpENorm_congr (hu m (k + 1)) _
    have h2 : (wkpENorm p (k + 1) Ω (u m) (hu m (k + 1))).toReal
        = (c m * N (v m))⁻¹ * (wkpENorm p (k + 1) Ω (v m) (hv m (k + 1))).toReal := by
      have hpos : (0 : ℝ) < (c m * N (v m))⁻¹ :=
        inv_pos.mpr (mul_pos (hcpos m) (hNpos m))
      rw [h1, wkpENorm_const_smul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (le_of_lt (abs_pos.mpr (ne_of_gt hpos))), abs_of_pos hpos]
    rw [h2]
    have h3 : (0 : ℝ) < (c m * N (v m))⁻¹ :=
      inv_pos.mpr (mul_pos (hcpos m) (hNpos m))
    have h4 : (c m * N (v m))⁻¹ * (c m * N (v m)) <
        (c m * N (v m))⁻¹ * (wkpENorm p (k + 1) Ω (v m) (hv m (k + 1))).toReal :=
      mul_lt_mul_of_pos_left (hc2 m) h3
    rwa [inv_mul_cancel₀ (ne_of_gt (mul_pos (hcpos m) (hNpos m)))] at h4
  have hR' : Tendsto (fun m => (wkpENorm p (k + 1) Ω (u m) (hu m (k + 1))).toReal)
      atTop (𝓝 0) := by
    have heq : (fun m => (wkpENorm p (k + 1) Ω (u m) (hu m (k + 1))).toReal)
        = fun m => (wkpENorm p (k + 1) Ω (u m - 0)
            ((hu m (k + 1)).sub (hzero (k + 1)))).toReal := by
      funext m
      rw [wkpENorm_congr_ae ((hu m (k + 1)).sub (hzero (k + 1))) (hu m (k + 1))
        (by filter_upwards with x; simp)]
    rw [heq]
    exact hR
  obtain ⟨m, hm⟩ := ((tendsto_order.1 hR').2 1 zero_lt_one).exists
  exact absurd (hbig m) (not_lt.mpr (le_of_lt hm))

/-! ## 笔记 Step 3（振荡序列）的实现位置

Step 1–2（单位球含某个 `W^{k,p}`-球、`‖·‖_{W^{k+1,p}} ≤ M‖·‖`）在本文件。
Step 3 的 (i) 上界在 `S02m_WinfMain.lean`（`tendsto_wkpENorm_winfOsc`），
(ii) 下界与主定理组装在 `S02n_WinfLower.lean`（`not_exists_complete_compatible_norm`）。
与笔记的路线差异（把 `L^1` 下界提升到 `L^p` 改用有限测度集上的指数单调）记在 `S02n`
文件头；逐环境对照见 `Ch05/ENV_AUDIT.md` §2 #32。 -/

end LeanProject.PDE
