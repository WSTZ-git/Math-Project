import MathNote.PDE.Ch05.S09am_V

/-!
# §5.9 定理 4：`V` 的构造完成（`S09an`）

对应 LaTeX：`contents/Chapter-05/section-09.tex`，`theorem:ch05-更好空间映射`。

## 本文件干什么

`Ch05/S09al_Uncond.lean` 把定理 4 的四条代表层可测性假设（`hujoint`/`hvjoint`/`hurep`/`hvrep`）
全部消掉，但留下一个**类层输入** `V` 与它的三条性质（`hVcont`、`hVderiv`、`hVbound`）。
`Ch05/S09am_V.lean` 完成了前两步（逐阶规范化代表 + `v` 侧显式泛函），本文件完成其文件头
「剩余缺口（精确）」列出的第 3–5 步与收尾：

| 步骤 | 内容 | 本文件的 Lean 声明 |
|---|---|---|
| 第 3 步 | 临界阶：`HasWeakDerivTimeHneg1` 的类层组装 | `hasWeakDerivTimeHneg1_WRep_hneg1Fun_eq`（内含 `hasWeakDerivTime_repOf_tail` 的实例化） |
| 第 3 步 | 低阶：同上（函数配对 + 检验类延拓） | `hasWeakDerivTimeHneg1_WRep_hneg1Fun_lt` |
| 第 3 步 | 合并两支 | `hasWeakDerivTimeHneg1_WRep_hneg1Fun` |
| 第 4 步 | 逐 `α` 套 `moreCalculus` 造 `V` | `exists_VClassRep_data` |
| 第 5 步 | `hVbound`（极大值估计） | 同上（第三个合取项） |
| 收尾 | 定理 4（无 `hujoint`/`hvjoint`/`hurep`/`hvrep`、无 `V` 输入） | `betterSpaceMap_jet_unconditional` |

## 关键技巧：先在 `extWcurve`/`extVcurve` 上做，再沿 a.e. 相等搬回规范代表

`S09am` 的两条类层变体 `hasWeakDerivTime_repOf_tail` 与 `hasWeakDerivTimeAgainst_repOf_deriv`
要求 `HasWeakDerivMulti (u t) α.1 (g t)` **逐字**成立。对规范化代表 `R.g α` 只有 a.e. 相等，
且 `α = []` 时 a.e. 相等**不能**升级成逐字相等（零阶弱导数代表必须逐字等于函数本身）。

解决办法是分两层：

1. 在 `extWcurve`/`extVcurve` 上证明结论——它们的弱导数性是**逐字**的
   （`hasWeakDerivMulti_extWcurve`/`_extVcurve`，对一切 `t`、含 `α = []`）；
2. 再用 `HasWeakDerivTimeHneg1`/`HasWeakDerivTimeAgainst` 的 a.e.-不变性
   （`hasWeakDerivTimeHneg1_congr_ae`、`hasWeakDerivTimeAgainst_congr_ae`）把代表换成
   `R.g α`；这一步只比较**积分**，故只要 a.e. 相等。

## 与 `betterSpaceMap_LMInput` 的对应

`TimeCalculus/BetterSpaceMapFinal.betterSpaceMap_LMInput` 是同一装配，但它吃
`MemL2HmZeroTimeMeas`（含不可证的 B 项：`Classical.choose` 代表的联合可测性）。
本文件把三处输入换成 `S09am` 的类层版本：

| `betterSpaceMap_LMInput` 的输入 | 本文件的替代 |
|---|---|
| `memL2H1ZeroTime_hmzDerivRep hu` | `memL2H1ZeroTime_WRep`（`α` 阶取 `R.g (lmSucc α)`） |
| `memL2Hneg1Time_hmzHneg1Rep hv` | `memL2Hneg1Time_hneg1Fun` |
| `hasWeakDerivTimeHneg1_hmzHneg1Rep_all` | `hasWeakDerivTimeHneg1_WRep_hneg1Fun` |

极大值估计里两处 `eLpNorm` 的比较（`h1ZeroENorm`、`hneg1ENorm` 换成 `hmENorm`）照
`betterSpaceMap_LMInput` 的对应段落搬运。
-/

set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace ch05s09

open otherSpaces

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Vol" => (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-! ## 1. 两条 a.e.-不变性工具：`HasWeakDerivTimeAgainst` / `HasWeakDerivTimeHneg1`

两个谓词的差别只在右端：`HasWeakDerivTimeAgainst` 的 `v` 槽是**函数**（配对 `∫_Ω v·w`），
`HasWeakDerivTimeHneg1` 的 `v` 槽是**泛函**（取值 `v t w`）。两者对 a.e. 替换都封闭，
因为恒等式只涉及积分。 -/

/-- **`HasWeakDerivTimeAgainst` 对两个槽的 a.e. 替换封闭**。 -/
theorem hasWeakDerivTimeAgainst_congr_ae {Ω : Set E} {T : ℝ}
    {u u' : ℝ → E → ℝ} {v v' : ℝ → E → ℝ}
    (hu : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), u t =ᵐ[volume.restrict Ω] u' t)
    (hv : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), v t =ᵐ[volume.restrict Ω] v' t)
    (h : HasWeakDerivTimeAgainst Ω T u v) : HasWeakDerivTimeAgainst Ω T u' v' := by
  intro φ hφ hcφ hsubφ w hw
  have h1 : (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, u t x * w x))
      = ∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, u' t x * w x) := by
    refine integral_congr_ae ?_
    filter_upwards [hu] with t ht
    have hinner : (∫ x in Ω, u t x * w x) = ∫ x in Ω, u' t x * w x :=
      integral_congr_ae (ht.mono fun x hx => by simp only [hx])
    rw [hinner]
  have h2 : (∫ t in Set.Ioo 0 T, φ t * (∫ x in Ω, v t x * w x))
      = ∫ t in Set.Ioo 0 T, φ t * (∫ x in Ω, v' t x * w x) := by
    refine integral_congr_ae ?_
    filter_upwards [hv] with t ht
    have hinner : (∫ x in Ω, v t x * w x) = ∫ x in Ω, v' t x * w x :=
      integral_congr_ae (ht.mono fun x hx => by simp only [hx])
    rw [hinner]
  have hmain := h φ hφ hcφ hsubφ w hw
  rw [h1, h2] at hmain
  exact hmain

/-- **`HasWeakDerivTimeHneg1` 对两个槽的 a.e. 替换封闭**（泛函槽要求逐 `w` 相等）。 -/
theorem hasWeakDerivTimeHneg1_congr_ae {Ω : Set E} {T : ℝ}
    {u u' : ℝ → E → ℝ} {v v' : ℝ → (E → ℝ) → ℝ}
    (hu : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), u t =ᵐ[volume.restrict Ω] u' t)
    (hv : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), ∀ w, v t w = v' t w)
    (h : HasWeakDerivTimeHneg1 Ω T u v) : HasWeakDerivTimeHneg1 Ω T u' v' := by
  intro φ hφ hcφ hsubφ w hw
  have h1 : (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, u t x * w x))
      = ∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, u' t x * w x) := by
    refine integral_congr_ae ?_
    filter_upwards [hu] with t ht
    have hinner : (∫ x in Ω, u t x * w x) = ∫ x in Ω, u' t x * w x :=
      integral_congr_ae (ht.mono fun x hx => by simp only [hx])
    rw [hinner]
  have h2 : (∫ t in Set.Ioo 0 T, φ t * v t w) = ∫ t in Set.Ioo 0 T, φ t * v' t w := by
    refine integral_congr_ae ?_
    filter_upwards [hv] with t ht
    rw [ht w]
  have hmain := h φ hφ hcφ hsubφ w hw
  rw [h1, h2] at hmain
  exact hmain

/-! ## 2. 第 3 步的砖：`R.g` 的 `L²` 资料与 a.e.-搬运

`hasWeakDerivTime_functional_of_memWkp0On`（临界阶用）与
`hasWeakDerivTimeAgainst_of_memWkp0On`（低阶用）都需要同一组 6 条 `L²` 资料：
每个曲线的 (a) a.e. `MemLp`、(b) `t ↦ ‖·‖_{L²}` 的 `L²` 可积性、(c) 联合强可测性。
本节把它们对类层代表 `R.g` 一次性备好。 -/

/-- `volume` 上的 a.e. 等式搬到 `volume.restrict Set.univ`（本节内部用，避免隐式参数歧义）。 -/
theorem eventuallyEq_univ_of_ae {f g : E → ℝ} (h : f =ᵐ[Vol] g) :
    f =ᵐ[volume.restrict (Set.univ : Set E)] g := by
  rwa [Measure.restrict_univ]

/-- **`R.g α` 的逐时刻 `L²` 成员性**（a.e. `t`）。 -/
theorem ae_memLp_WRep [NeZero n] {m : ℕ} {D : ExtOpData (n := n) (m + 1)} {T : ℝ}
    {u : ℝ → E → ℝ} (R : WClassRep (n := n) D T u)
    (α : ↥(listsUpTo (n := n) (m + 1 + 1))) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemLp (R.g α t) 2 (volume.restrict (Set.univ : Set E)) := by
  filter_upwards [R.hg_ae α] with t ht
  exact MemLp.ae_eq (eventuallyEq_univ_of_ae ht.symm)
    (memLp_hmzDerivRep_all (Ω := Set.univ) (u := fun s => D.op (u s)) α t)

/-- **`R.g α` 的联合强可测性**（测度写成 `volume.restrict univ` 的形式）。 -/
theorem aestronglyMeasurable_uncurry_WRep [NeZero n] {m : ℕ} {D : ExtOpData (n := n) (m + 1)}
    {T : ℝ} {u : ℝ → E → ℝ} (R : WClassRep (n := n) D T u)
    (α : ↥(listsUpTo (n := n) (m + 1 + 1))) :
    AEStronglyMeasurable (Function.uncurry (R.g α))
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.univ : Set E))) := by
  have h := R.hg_joint α
  rwa [Measure.restrict_univ]

/-- **`R.g α` 的 `t ↦ ‖·‖_{L²}` 属于 `L²(0,T)`**（`eLpNorm` 形式，供检验类延拓用）。 -/
theorem memLp_eLpNorm_WRep [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {u : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (hmeasJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Ju t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Ju t).jet β.1)))
    (R : WClassRep (n := n) D T u) (α : ↥(listsUpTo (n := n) (m + 1 + 1))) :
    MemLp (fun t => (eLpNorm (R.g α t) 2 (volume.restrict (Set.univ : Set E))).toReal) 2
      (volume.restrict (Set.Ioo 0 T)) := by
  classical
  have hmemW : ∀ t, MemWkp0On 2 (m + 1 + 1) Set.univ (D.op (u t)) := fun t =>
    memWkp0On_extOp_W D hUb hC1 (Ju t).extMemWkpOnLoc
  have hpt : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), ‖(fun t =>
      (eLpNorm (R.g α t) 2 (volume.restrict (Set.univ : Set E))).toReal) t‖
      ≤ (hmENorm Set.univ (m + 1 + 1) (D.op (u t))).toReal := by
    filter_upwards [R.hg_ae α] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have hle : eLpNorm (R.g α t) 2 (volume.restrict (Set.univ : Set E))
        ≤ hmENorm Set.univ (m + 1 + 1) (D.op (u t)) := by
      rw [eLpNorm_congr_ae (eventuallyEq_univ_of_ae ht)]
      exact eLpNorm_hmzDerivRep_le_hmENorm (Ω := Set.univ) α (hmemW t).toMemWkpOn
    exact ENNReal.toReal_mono (ne_of_lt (hmENorm_lt_top (hmemW t).toMemWkpOn)) hle
  have hmeas : AEStronglyMeasurable
      (fun t => (eLpNorm (R.g α t) 2 (volume.restrict (Set.univ : Set E))).toReal)
      (volume.restrict (Set.Ioo 0 T)) := by
    have h0 : AEStronglyMeasurable (fun t => ‖h1ZeroLp Set.univ (R.g α t)‖)
        (volume.restrict (Set.Ioo 0 T)) :=
      (aestronglyMeasurable_h1ZeroLp_WRep D hUb hC1 Ju hmeasJu R α).norm
    refine h0.congr ?_
    filter_upwards [ae_memLp_WRep (T := T) (u := u) R α] with t ht
    simp only [norm_h1ZeroLp ht, l2ENorm]
  exact lt_of_le_of_lt (eLpNorm_mono_ae_real hmeas hpt)
    (memLp_hmENorm_extOp_of_jets D hUb hC1 Ju hLpJu
      (aestronglyMeasurable_hmzDerivRep_extOp_W D hUb hC1 Ju hmeasJu))

/-- **`Rv.g α` 的 `t ↦ ‖·‖_{L²}` 属于 `L²(0,T)`**（`eLpNorm` 形式）。 -/
theorem memLp_eLpNorm_VRep [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {v : ℝ → E → ℝ}
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (hmeasJv : ∀ β : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Jv t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJv : ∀ β : ↥(listsUpTo (n := n) m),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Jv t).jet β.1)))
    (R : VClassRep (n := n) D T v) (α : ↥(listsUpTo (n := n) m)) :
    MemLp (fun t => (eLpNorm (R.g α t) 2 (volume.restrict (Set.univ : Set E))).toReal) 2
      (volume.restrict (Set.Ioo 0 T)) := by
  classical
  have hmemV : ∀ t, MemWkpOn 2 m Set.univ (D.op (v t)) := fun t =>
    extOp_memWkpOn_V_mem D hUb hC1 (Jv t).extMemWkpOnLoc
  have hpt : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), ‖(fun t =>
      (eLpNorm (R.g α t) 2 (volume.restrict (Set.univ : Set E))).toReal) t‖
      ≤ (hmENorm Set.univ m (D.op (v t))).toReal := by
    filter_upwards [R.hg_ae α] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have hle : eLpNorm (R.g α t) 2 (volume.restrict (Set.univ : Set E))
        ≤ hmENorm Set.univ m (D.op (v t)) := by
      rw [eLpNorm_congr_ae (eventuallyEq_univ_of_ae ht)]
      exact eLpNorm_hmzDerivRep_le_hmENorm (Ω := Set.univ) α (hmemV t)
    exact ENNReal.toReal_mono (ne_of_lt (hmENorm_lt_top (hmemV t))) hle
  have hmeas : AEStronglyMeasurable
      (fun t => (eLpNorm (R.g α t) 2 (volume.restrict (Set.univ : Set E))).toReal)
      (volume.restrict (Set.Ioo 0 T)) := by
    have h0 : AEStronglyMeasurable (fun t => ‖h1ZeroLp Set.univ (R.g α t)‖)
        (volume.restrict (Set.Ioo 0 T)) :=
      (aestronglyMeasurable_h1ZeroLp_VRep D hUb hC1 Jv hmeasJv R α).norm
    refine h0.congr ?_
    filter_upwards [ae_memLp_VRep (T := T) (v := v) R α] with t ht
    simp only [norm_h1ZeroLp ht, l2ENorm]
  exact lt_of_le_of_lt (eLpNorm_mono_ae_real hmeas hpt)
    (memLp_hmENorm_extOp_of_jets_V D hUb hC1 Jv hLpJv
      (aestronglyMeasurable_hmzDerivRep_extOp_V D hUb hC1 Jv hmeasJv))


/-- **`Rv.g α` 的联合强可测性**（测度写成 `volume.restrict univ` 的形式）。 -/
theorem aestronglyMeasurable_uncurry_VRep [NeZero n] {m : ℕ} {D : ExtOpData (n := n) (m + 1)}
    {T : ℝ} {v : ℝ → E → ℝ} (R : VClassRep (n := n) D T v)
    (α : ↥(listsUpTo (n := n) m)) :
    AEStronglyMeasurable (Function.uncurry (R.g α))
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.univ : Set E))) := by
  have h := R.hg_joint α
  rwa [Measure.restrict_univ]

/-! ## 3. 第 3 步：两支的组装

目标（`α : ↥(listsUpTo (m+1))`）：

`HasWeakDerivTimeHneg1 Set.univ T (Ru.g (lmSucc α)) (hneg1Fun Rv α)`。

* **临界阶** `|α| = m+1`：`hneg1Fun Rv α` 的载体是 `-weakPairingH1Zero (Rv.g (α.tail)) (α.head)`。
  先用 `hasWeakDerivTime_repOf_tail` 在 `extWcurve`/`extVcurve` 上得 `C_c^∞` 检验的恒等式，
  沿 a.e. 相等搬到 `R.g`，再用 `hasWeakDerivTime_functional_of_memWkp0On` 延拓到
  `H^1_0` 检验类（第 4 步「泛函值检验类延拓」）。
* **低阶** `|α| ≤ m`：`hneg1Fun Rv α` 是 `L²` 函数配对。用
  `hasWeakDerivTimeAgainst_repOf_deriv` 得 `C_c^∞` 检验的交换性，搬到 `R.g`，
  再用 `hasWeakDerivTimeAgainst_of_memWkp0On`（3c）延拓到 `H^1_0`，最后把内层配对的
  `w` 换成它的 `L²` 类 `h1ZeroLp w`（两者 a.e. 相等）。 -/

/-- **临界阶组装**：`|α| = m+1` 时 `-weakPairingH1Zero (Rv.g (α.tail)) (α.head)`
是 `Ru.g (lmSucc α)` 的时间弱导数。 -/
theorem hasWeakDerivTimeHneg1_WRep_hneg1Fun_eq [NeZero n] {m : ℕ}
    (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {u v : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (hmeasJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Ju t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Ju t).jet β.1)))
    (hmeasJv : ∀ β : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Jv t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJv : ∀ β : ↥(listsUpTo (n := n) m),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Jv t).jet β.1)))
    (hderiv : HasWeakDerivTimeAgainst Set.univ T (fun t => D.op (u t)) (fun t => D.op (v t)))
    (Ru : WClassRep (n := n) D T u) (Rv : VClassRep (n := n) D T v)
    (α : ↥(listsUpTo (n := n) (m + 1))) (hα : α.1.length = m + 1) :
    HasWeakDerivTimeHneg1 Set.univ T (Ru.g (lmSucc α)) (hneg1Fun Rv α) := by
  classical
  have hαne : α.1 ≠ [] := ne_nil_of_length_eq_succ hα
  intro φ hφ hcφ hsubφ w hw
  -- ── 第 1–3 步：C_c^∞ 检验的恒等式（hasWeakDerivTime_repOf_tail），代表搬到 R.g
  have hkey : ∀ ψ : E → ℝ, TestFunction Set.univ ψ →
      (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Set.univ, Ru.g (lmSucc α) t x * ψ x))
        = ∫ t in Set.Ioo 0 T, φ t *
            weakPairingH1Zero Set.univ (Rv.g (tailIdx hα) t)
              (α.1.head hαne) ψ := by
    intro ψ hψ
    have hraw := hasWeakDerivTime_repOf_tail (m := m) (Ω := Set.univ) (T := T)
      (u := fun s => D.op (u s)) (v := fun s => D.op (v s))
      (g := fun t => extWcurve D u α.1 t)
      (g' := fun t => extVcurve D v (tailIdx hα).1 t) α hα
      (Eventually.of_forall fun t => hasWeakDerivMulti_extWcurve D hUb hC1 Ju (lmSucc α) t)
      (Eventually.of_forall fun t => hasWeakDerivMulti_extVcurve D hUb hC1 Jv (tailIdx hα) t)
      hderiv hφ hcφ hsubφ hψ
    have hL : (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Set.univ, Ru.g (lmSucc α) t x * ψ x))
        = ∫ t in Set.Ioo 0 T, deriv φ t *
            (∫ x in Set.univ, extWcurve D u α.1 t x * ψ x) := by
      refine integral_congr_ae ?_
      filter_upwards [Ru.hg_ae (lmSucc α)] with t ht
      have hinner : (∫ x in Set.univ, Ru.g (lmSucc α) t x * ψ x)
          = ∫ x in Set.univ, extWcurve D u α.1 t x * ψ x := by
        refine integral_congr_ae ?_
        filter_upwards [eventuallyEq_univ_of_ae ht] with x hx
        have hx' : Ru.g (lmSucc α) t x = extWcurve D u α.1 t x := by
          rw [hx]
          exact congrFun (extWcurve_eq_hmzDerivRep D (u := u) (lmSucc α) t).symm x
        rw [hx']
      rw [hinner]
    have hR : (∫ t in Set.Ioo 0 T, φ t *
          weakPairingH1Zero Set.univ (extVcurve D v (tailIdx hα).1 t) (α.1.head hαne) ψ)
        = ∫ t in Set.Ioo 0 T, φ t *
            weakPairingH1Zero Set.univ (Rv.g (tailIdx hα) t) (α.1.head hαne) ψ := by
      refine integral_congr_ae ?_
      filter_upwards [Rv.hg_ae (tailIdx hα)] with t ht
      have hwp : weakPairingH1Zero Set.univ (extVcurve D v (tailIdx hα).1 t) (α.1.head hαne) ψ
          = weakPairingH1Zero Set.univ (Rv.g (tailIdx hα) t) (α.1.head hαne) ψ :=
        weakPairingH1Zero_congr_ae
          ((EventuallyEq.of_eq (extVcurve_eq_hmzDerivRep D (v := v) (tailIdx hα) t)).trans
            (eventuallyEq_univ_of_ae ht).symm) (α.1.head hαne) ψ
      rw [hwp]
    rw [hL, hraw, hR]
  -- ── 第 4 步：泛函值检验类延拓（C_c^∞ ⟹ H^1_0）
  have hfinal := hasWeakDerivTime_functional_of_memWkp0On (Ω := Set.univ) (T := T)
    (u := fun t => Ru.g (lmSucc α) t) (g := fun t => Rv.g (tailIdx hα) t)
    (i := α.1.head hαne)
    (ae_memLp_WRep (T := T) (u := u) Ru (lmSucc α))
    (memLp_eLpNorm_WRep D hUb hC1 Ju hmeasJu hLpJu Ru (lmSucc α))
    (aestronglyMeasurable_uncurry_WRep (T := T) (u := u) Ru (lmSucc α))
    (ae_memLp_VRep (T := T) (v := v) Rv (tailIdx hα))
    (memLp_eLpNorm_VRep D hUb hC1 Jv hmeasJv hLpJv Rv (tailIdx hα))
    (aestronglyMeasurable_uncurry_VRep (T := T) (v := v) Rv (tailIdx hα))
    hφ hcφ hkey w hw
  -- ── 收尾：hneg1Fun 的显式形式
  rw [hneg1Fun_of_length_eq Rv hα, hfinal, ← integral_neg]
  congr 1
  funext t
  ring

/-- **低阶组装**：`|α| ≠ m+1`（即 `|α| ≤ m`）时 `fun t w => ∫_Ω (Rv.g (α 作 m 阶))·(h1ZeroLp w)`
是 `Ru.g (lmSucc α)` 的时间弱导数。 -/
theorem hasWeakDerivTimeHneg1_WRep_hneg1Fun_lt [NeZero n] {m : ℕ}
    (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {u v : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (hmeasJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Ju t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Ju t).jet β.1)))
    (hmeasJv : ∀ β : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Jv t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJv : ∀ β : ↥(listsUpTo (n := n) m),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Jv t).jet β.1)))
    (hderiv : HasWeakDerivTimeAgainst Set.univ T (fun t => D.op (u t)) (fun t => D.op (v t)))
    (Ru : WClassRep (n := n) D T u) (Rv : VClassRep (n := n) D T v)
    (α : ↥(listsUpTo (n := n) (m + 1))) (hα : α.1.length ≠ m + 1) :
    HasWeakDerivTimeHneg1 Set.univ T (Ru.g (lmSucc α)) (hneg1Fun Rv α) := by
  classical
  -- ── 第 1 步：extcurve 上的交换性（空间/时间弱导数可交换）
  have hcomm_ext : HasWeakDerivTimeAgainst Set.univ T
      (fun t => extWcurve D u α.1 t) (fun t => extVcurve D v α.1 t) :=
    hasWeakDerivTimeAgainst_repOf_deriv (m := m) (Ω := Set.univ) (T := T)
      (u := fun s => D.op (u s)) (v := fun s => D.op (v s))
      (gu := fun t => extWcurve D u α.1 t) (gv := fun t => extVcurve D v α.1 t)
      (lmPred α hα)
      (Eventually.of_forall fun t => hasWeakDerivMulti_extWcurve D hUb hC1 Ju (lmSucc α) t)
      (Eventually.of_forall fun t => hasWeakDerivMulti_extVcurve D hUb hC1 Jv (lmPred α hα) t)
      hderiv
  -- ── 第 2 步：搬到类层代表 R.g（a.e. 相等）
  have hcomm_R : HasWeakDerivTimeAgainst Set.univ T
      (fun t => Ru.g (lmSucc α) t) (fun t => Rv.g (lmPred α hα) t) := by
    refine hasWeakDerivTimeAgainst_congr_ae ?_ ?_ hcomm_ext
    · filter_upwards [Ru.hg_ae (lmSucc α)] with t ht
      exact (EventuallyEq.of_eq (extWcurve_eq_hmzDerivRep D (u := u) (lmSucc α) t)).trans
        (eventuallyEq_univ_of_ae ht).symm
    · filter_upwards [Rv.hg_ae (lmPred α hα)] with t ht
      exact (EventuallyEq.of_eq (extVcurve_eq_hmzDerivRep D (v := v) (lmPred α hα) t)).trans
        (eventuallyEq_univ_of_ae ht).symm
  -- ── 第 3 步：检验类延拓（3c），C_c^∞ ⟹ H^1_0
  have h3c := hasWeakDerivTimeAgainst_of_memWkp0On (Ω := Set.univ) (T := T)
    (u := fun t => Ru.g (lmSucc α) t) (v := fun t => Rv.g (lmPred α hα) t)
    (ae_memLp_WRep (T := T) (u := u) Ru (lmSucc α))
    (memLp_eLpNorm_WRep D hUb hC1 Ju hmeasJu hLpJu Ru (lmSucc α))
    (aestronglyMeasurable_uncurry_WRep (T := T) (u := u) Ru (lmSucc α))
    (ae_memLp_VRep (T := T) (v := v) Rv (lmPred α hα))
    (memLp_eLpNorm_VRep D hUb hC1 Jv hmeasJv hLpJv Rv (lmPred α hα))
    (aestronglyMeasurable_uncurry_VRep (T := T) (v := v) Rv (lmPred α hα))
    hcomm_R
  -- ── 第 4 步：把内层配对的 w 换成它的 L² 类 h1ZeroLp w
  intro φ hφ hcφ hsubφ w hw
  have hkey := h3c φ hφ hcφ hsubφ w hw
  rw [hneg1Fun_of_length_lt Rv hα, hkey]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show φ t * (∫ x in Set.univ, Rv.g (lmPred α hα) t x * w x)
      = φ t * (∫ x in Set.univ, Rv.g (lmPred α hα) t x * (h1ZeroLp Set.univ w : E → ℝ) x)
  rw [(integral_mul_congr_ae_restrict
    (h1ZeroLp_coeFn_ae_eq (MemWkpOn.memLp hw.toMemWkpOn))).symm]

/-- **第 3 步（合并两支）**：对一切 `α : ↥(listsUpTo (m+1))`，
`hneg1Fun Rv α` 是 `Ru.g (lmSucc α)` 的时间弱导数（`H^{-1}` 值）。 -/
theorem hasWeakDerivTimeHneg1_WRep_hneg1Fun [NeZero n] {m : ℕ}
    (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {u v : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (hmeasJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Ju t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Ju t).jet β.1)))
    (hmeasJv : ∀ β : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Jv t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJv : ∀ β : ↥(listsUpTo (n := n) m),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Jv t).jet β.1)))
    (hderiv : HasWeakDerivTimeAgainst Set.univ T (fun t => D.op (u t)) (fun t => D.op (v t)))
    (Ru : WClassRep (n := n) D T u) (Rv : VClassRep (n := n) D T v)
    (α : ↥(listsUpTo (n := n) (m + 1))) :
    HasWeakDerivTimeHneg1 Set.univ T (Ru.g (lmSucc α)) (hneg1Fun Rv α) := by
  by_cases hα : α.1.length = m + 1
  · exact hasWeakDerivTimeHneg1_WRep_hneg1Fun_eq D hUb hC1 Ju Jv hmeasJu hLpJu hmeasJv
      hLpJv hderiv Ru Rv α hα
  · exact hasWeakDerivTimeHneg1_WRep_hneg1Fun_lt D hUb hC1 Ju Jv hmeasJu hLpJu hmeasJv
      hLpJv hderiv Ru Rv α hα


/-! ## 4. 第 4–5 步：`V` 的构造与它的三条性质

逐 `α` 套 `moreCalculus`（Evans §5.9 定理 3，`TimeCalculus/MoreCalculusDone.lean` 已闭合）
造连续代表元 `U α`，再截断成 `V α t := [U α (max 0 (min t T))]`：

* **连续性**：`continuous_h1ZeroLp_clamp`（`MemCTimeL2` ⟹ `t ↦ [U α (clamp t)]` 连续）；
* **a.e. 弱导数性**：`moreCalculus` 给 `Ru.g (lmSucc α) =ᵐ U α`，
  加 `Ru.hg_ae (lmSucc α)` 与 `extWcurve` 的逐字弱导数性；
* **极大值估计**：`moreCalculus` 的 (iii) 给 `l2ENorm (U α t) ≤ C_α (‖·‖_{H^1_0} + ‖·‖_{H^{-1}})`，
  两块 `eLpNorm` 比较（`h1ZeroENorm ≤ hmENorm (m+2)`、`hneg1ENorm ≤ hmENorm m`）
  照 `betterSpaceMap_LMInput` 的对应段落，最后对有限指标集取 `Finset.sup'` 得一致常数。 -/

/-- **第 4–5 步**：从射流数据显式构造 `V` 与它的三条性质。

这正是 `betterSpaceMap_unconditional_of_V` 的三个 `V` 输入；`V` 的存在性不再假设。 -/
theorem exists_VClassRep_data [NeZero n] {m : ℕ}
    (D : ExtOpData (n := n) (m + 1)) {T : ℝ} (hT : 0 < T)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u v : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (hmeasJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Ju t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Ju t).jet β.1)))
    (hmeasJv : ∀ β : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Jv t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJv : ∀ β : ↥(listsUpTo (n := n) m),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Jv t).jet β.1)))
    (hderiv : HasWeakDerivTimeAgainst Set.univ T (fun t => D.op (u t)) (fun t => D.op (v t))) :
    ∃ V : ↥(listsUpTo (n := n) (m + 1)) → ℝ → L2 (Set.univ : Set E),
      (∀ α : ↥(listsUpTo (n := n) (m + 1)), Continuous (V α)) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
          ∀ α : ↥(listsUpTo (n := n) (m + 1)),
            ∃ g : E → ℝ, HasWeakDerivMulti (D.op (u t)) α.1 g ∧
              g =ᵐ[volume.restrict (Set.univ : Set E)]
                ((V α t : L2 (Set.univ : Set E)) : E → ℝ)) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ α : ↥(listsUpTo (n := n) (m + 1)),
          ∀ t ∈ Set.Icc 0 T,
            ‖V α t‖ ≤
              C * ((eLpNorm (fun τ => (hmENorm Set.univ (m + 1 + 1) (D.op (u τ))).toReal) 2
                    (volume.restrict (Set.Ioo 0 T))).toReal +
                  (eLpNorm (fun τ => (hmENorm Set.univ m (D.op (v τ))).toReal) 2
                    (volume.restrict (Set.Ioo 0 T))).toReal)) := by
  classical
  -- 两条类层代表族（第 1、2 步的交付）
  obtain ⟨Ru⟩ := exists_WClassRep D hUb hC1 Ju hmeasJu hLpJu
  obtain ⟨Rv⟩ := exists_VClassRep D hUb hC1 Jv hmeasJv hLpJv
  have hmemW : ∀ t, MemWkp0On 2 (m + 1 + 1) Set.univ (D.op (u t)) := fun t =>
    memWkp0On_extOp_W D hUb hC1 (Ju t).extMemWkpOnLoc
  -- moreCalculus 的三条输入
  have h1 : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      MemL2H1ZeroTime Set.univ T (Ru.g (lmSucc α)) := fun α =>
    memL2H1ZeroTime_WRep D hUb hC1 Ju hmeasJu hLpJu Ru α
  have h2 : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      MemL2Hneg1Time Set.univ T (hneg1Fun Rv α) := fun α =>
    memL2Hneg1Time_hneg1Fun Rv hUb hC1 Jv hmeasJv hLpJv α
  have h3 : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      HasWeakDerivTimeHneg1 Set.univ T (Ru.g (lmSucc α)) (hneg1Fun Rv α) := fun α =>
    hasWeakDerivTimeHneg1_WRep_hneg1Fun D hUb hC1 Ju Jv hmeasJu hLpJu hmeasJv hLpJv
      hderiv Ru Rv α
  -- 第 4 步：逐 α 取 moreCalculus 的连续代表元
  set U : (α : ↥(listsUpTo (n := n) (m + 1))) → ℝ → E → ℝ :=
    fun α => Classical.choose (moreCalculus (T := T) hT (h1 α) (h2 α) (h3 α)) with hUdef
  have hU : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      MemCTimeL2 Set.univ T (U α) ∧
        (Ru.g (lmSucc α)) =ᵐ[volume.restrict (Set.Ioo 0 T)] (U α) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T,
          (l2ENorm Set.univ (U α t)).toReal ≤
            C * ((eLpNorm (fun τ =>
                    (h1ZeroENorm Set.univ (Ru.g (lmSucc α) τ)).toReal) 2
                  (volume.restrict (Set.Ioo 0 T))).toReal +
                 (eLpNorm (fun τ => (hneg1ENorm Set.univ (hneg1Fun Rv α τ)).toReal) 2
                  (volume.restrict (Set.Ioo 0 T))).toReal) := by
    intro α
    obtain ⟨hCT, hae, -, -, C, hC, hbC⟩ :=
      Classical.choose_spec (moreCalculus (T := T) hT (h1 α) (h2 α) (h3 α))
    exact ⟨hCT, hae, C, hC, hbC⟩
  -- 第 4 步：截断成 V
  set V : (α : ↥(listsUpTo (n := n) (m + 1))) → ℝ → L2 (Set.univ : Set E) :=
    fun α t => h1ZeroLp Set.univ (U α (max 0 (min t T))) with hVdef
  refine ⟨V, ?_, ?_, ?_⟩
  · -- 连续性
    intro α
    exact continuous_h1ZeroLp_clamp hT (hU α).1
  · -- a.e. 弱导数性
    have hall : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
        ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
          ∃ g : E → ℝ, HasWeakDerivMulti (D.op (u t)) α.1 g ∧
            g =ᵐ[volume.restrict (Set.univ : Set E)]
              ((V α t : L2 (Set.univ : Set E)) : E → ℝ) := by
      intro α
      filter_upwards [(hU α).2.1, Ru.hg_ae (lmSucc α), ae_restrict_mem measurableSet_Ioo]
        with t hUt hgt htm
      have hclamp : max 0 (min t T) = t := by
        rw [min_eq_left (le_of_lt htm.2), max_eq_right (le_of_lt htm.1)]
      have hVt : V α t = h1ZeroLp Set.univ (Ru.g (lmSucc α) t) := by
        rw [hVdef]
        show h1ZeroLp Set.univ (U α (max 0 (min t T)))
          = h1ZeroLp Set.univ (Ru.g (lmSucc α) t)
        rw [hclamp, ← hUt]
      have hmemLp : MemLp (Ru.g (lmSucc α) t) 2 (volume.restrict (Set.univ : Set E)) :=
        MemLp.ae_eq (eventuallyEq_univ_of_ae hgt).symm
          (memLp_hmzDerivRep_all (Ω := Set.univ) (u := fun s => D.op (u s)) (lmSucc α) t)
      refine ⟨extWcurve D u α.1 t, hasWeakDerivMulti_extWcurve D hUb hC1 Ju (lmSucc α) t, ?_⟩
      rw [hVt]
      exact (EventuallyEq.of_eq
          (extWcurve_eq_hmzDerivRep D (u := u) (lmSucc α) t)).trans
        ((eventuallyEq_univ_of_ae hgt).symm.trans (h1ZeroLp_coeFn_ae_eq hmemLp).symm)
    have hfin := (Finset.eventually_all
      (Finset.univ : Finset ↥(listsUpTo (n := n) (m + 1)))).mpr (fun α _ => hall α)
    simpa using hfin
  · -- 第 5 步：极大值估计（一致常数）
    choose Cα hCαpos hCα using fun α => (hU α).2.2
    let α0 : ↥(listsUpTo (n := n) (m + 1)) := ⟨[], by rw [mem_listsUpTo]; simp⟩
    have hne : (Finset.univ : Finset ↥(listsUpTo (n := n) (m + 1))).Nonempty :=
      ⟨α0, Finset.mem_univ _⟩
    set Cmax : ℝ := (Finset.univ : Finset ↥(listsUpTo (n := n) (m + 1))).sup' hne Cα
      with hCmax
    have hCmaxpos : 0 < Cmax :=
      lt_of_lt_of_le (hCαpos α0)
        (Finset.le_sup' (s := Finset.univ) Cα (Finset.mem_univ α0))
    refine ⟨Cmax, hCmaxpos, ?_⟩
    intro α t ht
    have hα1 : (lmSucc α).1.length ≤ m + 1 := mem_listsUpTo.mp α.2
    have hclamp : max 0 (min t T) = t := by
      rw [min_eq_left ht.2, max_eq_right ht.1]
    have hVt : V α t = h1ZeroLp Set.univ (U α t) := by
      rw [hVdef]
      show h1ZeroLp Set.univ (U α (max 0 (min t T))) = h1ZeroLp Set.univ (U α t)
      rw [hclamp]
    rw [hVt, norm_h1ZeroLp ((hU α).1.1 t ht)]
    -- (a) h1ZeroENorm 侧的比较
    have hptA : ∀ᵐ τ ∂(volume.restrict (Set.Ioo 0 T)),
        ‖(fun τ => (h1ZeroENorm Set.univ (Ru.g (lmSucc α) τ)).toReal) τ‖
          ≤ (hmENorm Set.univ (m + 1 + 1) (D.op (u τ))).toReal := by
      filter_upwards [Ru.hg_ae (lmSucc α)] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      have hle : h1ZeroENorm Set.univ (Ru.g (lmSucc α) τ)
          ≤ hmENorm Set.univ (m + 1 + 1) (D.op (u τ)) := by
        rw [h1ZeroENorm_congr_ae hτ]
        exact h1ZeroENorm_hmzDerivRep_le_hmENorm (lmSucc α) hα1 (hmemW τ)
      exact ENNReal.toReal_mono (ne_of_lt (hmENorm_lt_top (hmemW τ).toMemWkpOn)) hle
    have hLpA : MemLp (fun τ => (hmENorm Set.univ (m + 1 + 1) (D.op (u τ))).toReal) 2
        (volume.restrict (Set.Ioo 0 T)) :=
      memLp_hmENorm_extOp_of_jets D hUb hC1 Ju hLpJu
        (aestronglyMeasurable_hmzDerivRep_extOp_W D hUb hC1 Ju hmeasJu)
    have hA : (eLpNorm (fun τ =>
          (h1ZeroENorm Set.univ (Ru.g (lmSucc α) τ)).toReal) 2
          (volume.restrict (Set.Ioo 0 T))).toReal
        ≤ (eLpNorm (fun τ => (hmENorm Set.univ (m + 1 + 1) (D.op (u τ))).toReal) 2
            (volume.restrict (Set.Ioo 0 T))).toReal :=
      ENNReal.toReal_mono hLpA.ne
        (eLpNorm_mono_ae_real (h1 α).2.1.aestronglyMeasurable hptA)
    -- (b) hneg1ENorm 侧的比较
    have hptB : ∀ᵐ τ ∂(volume.restrict (Set.Ioo 0 T)),
        ‖(fun τ => (hneg1ENorm Set.univ (hneg1Fun Rv α τ)).toReal) τ‖
          ≤ (hmENorm Set.univ m (D.op (v τ))).toReal := by
      filter_upwards [hneg1ENorm_hneg1Fun_le Rv hUb hC1 Jv α] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hτ)
        (by rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg])
    have hLpB : MemLp (fun τ => (hmENorm Set.univ m (D.op (v τ))).toReal) 2
        (volume.restrict (Set.Ioo 0 T)) :=
      memLp_hmENorm_extOp_of_jets_V D hUb hC1 Jv hLpJv
        (aestronglyMeasurable_hmzDerivRep_extOp_V D hUb hC1 Jv hmeasJv)
    have hB : (eLpNorm (fun τ => (hneg1ENorm Set.univ (hneg1Fun Rv α τ)).toReal) 2
          (volume.restrict (Set.Ioo 0 T))).toReal
        ≤ (eLpNorm (fun τ => (hmENorm Set.univ m (D.op (v τ))).toReal) 2
            (volume.restrict (Set.Ioo 0 T))).toReal :=
      ENNReal.toReal_mono hLpB.ne
        (eLpNorm_mono_ae_real (h2 α).2.1.aestronglyMeasurable hptB)
    -- (c) 合并：C_α ≤ Cmax 且两个 eLpNorm 都被 hmENorm 控制
    have hCαle : Cα α ≤ Cmax := Finset.le_sup' (s := Finset.univ) Cα (Finset.mem_univ α)
    have hAB : (eLpNorm (fun τ =>
            (h1ZeroENorm Set.univ (Ru.g (lmSucc α) τ)).toReal) 2
            (volume.restrict (Set.Ioo 0 T))).toReal +
          (eLpNorm (fun τ => (hneg1ENorm Set.univ (hneg1Fun Rv α τ)).toReal) 2
            (volume.restrict (Set.Ioo 0 T))).toReal
        ≤ (eLpNorm (fun τ => (hmENorm Set.univ (m + 1 + 1) (D.op (u τ))).toReal) 2
              (volume.restrict (Set.Ioo 0 T))).toReal +
            (eLpNorm (fun τ => (hmENorm Set.univ m (D.op (v τ))).toReal) 2
              (volume.restrict (Set.Ioo 0 T))).toReal :=
      add_le_add hA hB
    calc (l2ENorm Set.univ (U α t)).toReal
        ≤ Cα α * ((eLpNorm (fun τ =>
                (h1ZeroENorm Set.univ (Ru.g (lmSucc α) τ)).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal +
               (eLpNorm (fun τ => (hneg1ENorm Set.univ (hneg1Fun Rv α τ)).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal) := hCα α t ht
      _ ≤ Cmax * ((eLpNorm (fun τ => (hmENorm Set.univ (m + 1 + 1) (D.op (u τ))).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal +
               (eLpNorm (fun τ => (hmENorm Set.univ m (D.op (v τ))).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal) :=
        mul_le_mul hCαle hAB (by positivity) (le_of_lt hCmaxpos)

/-! ## 5. 收尾：定理 4（完全无条件）

把 `exists_VClassRep_data` 造出的 `V` 与它的三条性质喂给
`betterSpaceMap_unconditional_of_V`：后者的签名里再无 `V`、也无
`hujoint`/`hvjoint`/`hurep`/`hvrep`。剩下的 `hderiv`（`u'` 是 `u` 的时间弱导数）
是 Evans 定理 4 的**数学假设**，不是编码缺口。 -/

/-- **定理 4（射流编码，完全无条件）**。

LaTeX: `theorem:ch05-更好空间映射`（`section-09.tex`）

笔记原文（陈述）：

```text
设 U 开、有界，∂U 光滑。取 m 为非负整数。设 u ∈ L²(0,T;H^{m+2}(U))，且 u' ∈ L²(0,T;H^m(U))。
(i) 则 u ∈ C([0,T];H^{m+1}(U))（在一个零测集上重新定义之后）；
(ii) max_{0≤t≤T}‖u(t)‖_{H^{m+1}(U)} ≤ C(‖u‖_{L²(0,T;H^{m+2}(U))} + ‖u'‖_{L²(0,T;H^m(U))})，
其中 C 只依赖于 T、U 与 m。
```

假设对应：
  - 笔记「U 开、有界」 ↔ `D.Uopen`（`ExtOpData` 字段）与 `hUb : Bornology.IsBounded D.U`；
  - 笔记「∂U 光滑」 ↔ `hC1 : traceIsC1Boundary D.U`（扩张算子显式公式的正则性）；
  - 笔记「u ∈ L²(0,T;H^{m+2}(U))」 ↔ 射流 `Ju` + `hmeasJu` + `hLpJu`
    （Bochner 强可测性与 L² 可积性；代表层的联合可测性由 `exists_WClassRep` 的桥给出，
    **不再作为假设**）；
  - 笔记「u' ∈ L²(0,T;H^m(U))」 ↔ `Jv` + `hmeasJv` + `hLpJv`（同上，桥为 `exists_VClassRep`）；
  - 笔记「u' 是 u 的时间弱导数」 ↔ `hderiv`（射流编码下的时间弱导数，
    经 `hasWeakDerivTimeAgainst_extOp` 转成 `HasWeakDerivTimeAgainst Set.univ`）；
  - **`V` 不再是假设**：类层输入 `V` 与它的三条性质由 `exists_VClassRep_data` 显式构造；
  - **四条代表层可测性假设（`hujoint`/`hvjoint`/`hurep`/`hvrep`）已全部消除**
    （相对 `betterSpaceMap_jet`）。
结论对应：
  - (i) ↔ `∃ F, MemCTimeHm Set.univ T (m+1) F ∧ (fun t => D.op (u t)) =ᵐ F`；
  - (ii) ↔ 尾部的 `∃ C, 0 < C ∧ ∀ t ∈ Icc 0 T, (hmENorm Set.univ (m+1) (F t)).toReal ≤ C * …`，
    右端是 `L²(0,T;H^{m+2}(ℝⁿ))` 与 `L²(0,T;H^m(ℝⁿ))` 半范数（对延拓函数）。
量词顺序：笔记的 `∀ u ∃ C` ↔ Lean 的 `∀ u v, … → ∃ F, … ∧ ∃ C, …`（未交换）
常数：`C` 只依赖 `T`、`m` 与 `D` 的固定数据，不出现 `u`、`v`
证明：`exists_VClassRep_data` 造出 `V` 与三条性质，再调用
`betterSpaceMap_unconditional_of_V`（`S09al_Uncond.lean`）。 -/
theorem betterSpaceMap_jet_unconditional [NeZero n] {m : ℕ}
    (D : ExtOpData (n := n) (m + 1))
    {T : ℝ} (hT : 0 < T) (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u v : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (hmeasJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Ju t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Ju t).jet β.1)))
    (hmeasJv : ∀ β : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Jv t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJv : ∀ β : ↥(listsUpTo (n := n) m),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Jv t).jet β.1)))
    (hderiv : ∀ α, α.length ≤ m → HasWeakDerivTime T
      (fun s => h1ZeroLpVol (extWcurve D u α s))
      (fun s => h1ZeroLpVol (extVcurve D v α s))) :
    ∃ F : ℝ → E → ℝ, MemCTimeHm Set.univ T (m + 1) F ∧
      (fun t => D.op (u t)) =ᵐ[volume.restrict (Set.Ioo 0 T)] F ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T,
        (hmENorm Set.univ (m + 1) (F t)).toReal ≤
          C * ((eLpNorm (fun τ => (hmENorm Set.univ (m + 1 + 1) (D.op (u τ))).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal +
              (eLpNorm (fun τ => (hmENorm Set.univ m (D.op (v τ))).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal) := by
  obtain ⟨V, hVcont, hVderiv, hVbound⟩ :=
    exists_VClassRep_data D hT hUb hC1 Ju Jv hmeasJu hLpJu hmeasJv hLpJv
      (hasWeakDerivTimeAgainst_extOp D hUb hC1 Ju Jv hmeasJu hLpJu hmeasJv hLpJv hderiv)
  exact betterSpaceMap_unconditional_of_V (u := u) (v := v) D hT hUb hC1 Ju V
    hVcont hVderiv hVbound

end ch05s09

end LeanProject.PDE
