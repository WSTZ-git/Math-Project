import MathNote.PDE.Ch05.S09al_Uncond

/-!
# §5.9 定理 4 无条件版：类层输入 `V` 的构造（`S09am`）

对应 LaTeX：`contents/Chapter-05/section-09.tex`，`theorem:ch05-更好空间映射`。

## 本文件干什么

`Ch05/S09al_Uncond.lean` 已把定理 4 的证明改成 `betterSpaceMap_unconditional_of_V`：四条
代表层可测性假设（`hujoint`/`hvjoint`/`hurep`/`hvrep`）全部消除，但仍有一个**类层输入**

```text
V : ↥(listsUpTo (m+1)) → ℝ → L²(ℝⁿ)
hVcont : ∀ α, Continuous (V α)
hVderiv : ∀ᵐ t, ∀ α, ∃ g, HasWeakDerivMulti (ū t) α g ∧ g =ᵐ[ν] V α t
hVbound : 一致极大值估计
```

本文件按 `S09al` 文件头第四节给出的五步清单，从射流类层资料（`Ju`、`hmeasJu`、`hLpJu`、
`Jv`、`hmeasJv`、`hLpJv` 与时间弱导数 `hderiv`）出发显式构造 `V`。

## ✅ 完成状态（2026-12-07 更新）

| 五步清单 | 状态 | 交付的 Lean 声明 |
|---|---|---|
| 第 1 步：逐阶规范化代表 + `MemL2H1ZeroTime` | ✅ 完成（本文件） | `exists_WClassRep`、`exists_VClassRep`、`aestronglyMeasurable_h1ZeroLp_WRep`/`_VRep`、`memL2H1ZeroTime_WRep` |
| 第 2 步：`v` 侧显式泛函 + `MemL2Hneg1Time` | ✅ 完成（本文件） | `hneg1Fun`、`ae_memHneg1_hneg1Fun`、`hneg1ENorm_hneg1Fun_le`、`aemeasurable_hneg1Fun`、`aestronglyMeasurable_ospVStarRep_hneg1Fun`、`memL2Hneg1Time_hneg1Fun` |
| 第 3 步：`HasWeakDerivTimeHneg1` 的组装 | ✅ 完成（`S09an_VFinal.lean`） | 类层变体在本文件（`hasWeakDerivTime_repOf_raw`、`hasWeakDerivTime_repOf_tail`、`hasWeakDerivTimeAgainst_repOf_deriv`）；组装在 `S09an`（`hasWeakDerivTimeHneg1_WRep_hneg1Fun`） |
| 第 4 步：逐 `α` 套 `moreCalculus` 造 `V` | ✅ 完成（`S09an_VFinal.lean`） | `exists_VClassRep_data` |
| 第 5 步：`hVbound`（极大值估计） | ✅ 完成（`S09an_VFinal.lean`） | `exists_VClassRep_data` 的第三个合取项 |

**`V` 已造出，定理 4 已完全无条件**：`Ch05/S09an_VFinal.lean` 的
`betterSpaceMap_jet_unconditional` 从射流数据出发，签名中不再有类层输入 `V`，
也不再有 `hujoint`/`hvjoint`/`hurep`/`hvrep`。

第 3–5 步的实际配方（对应下面第 1–4 条清单）：

1. 第 3 步组装：临界阶把 `hasWeakDerivTime_repOf_tail` 用在 `extWcurve`/`extVcurve` 上
   （它们的弱导数性是逐字的，含 `α = []`），再沿 a.e. 相等搬到 `R.g`，最后用
   `hasWeakDerivTime_functional_of_memWkp0On` 延拓到 `H^1_0` 检验类；
   低阶同理用 `hasWeakDerivTimeAgainst_repOf_deriv` + `hasWeakDerivTimeAgainst_of_memWkp0On`。
   所需 `L²` 资料由 `memL2H1ZeroTime_WRep` 的第 2/3 项、`memL2Hneg1Time_hneg1Fun` 的第 2 项
   与 `memLp_hmENorm_extOp_of_jets`／`_V` 给。
2. 第 4 步：`U α := Classical.choose (moreCalculus …)`，
   `V α t := h1ZeroLp Set.univ (U α (max 0 (min t T)))`，连续性用 `continuous_h1ZeroLp_clamp`。
3. 第 5 步：`hVderiv` 用 `hU α` 的 a.e. 等式加 `Ru.hg_ae`；`hVbound` 用
   `h1ZeroENorm_hmzDerivRep_le_hmENorm` 与 `hneg1ENorm_hneg1Fun_le` 的 a.e. 界再加
   `eLpNorm` 的单调性比较（照 `betterSpaceMap_LMInput` 的对应段落）。
4. 收尾：`betterSpaceMap_jet_unconditional` 把 `betterSpaceMap_unconditional_of_V`
   的 `V` 输入用上述数据实例化。

## 路线（与五步清单的对应）

1. **规范化代表**（第 2 节）：把 `ProdMeas.exists_jointlyMeasurable_rep`（Bochner 乘积可测桥）
   作用在类曲线 `t ↦ [D^α ū(t)]`、`t ↦ [D^α v̄(t)]` 上，得到逐 `α` 联合可测的代表族
   `WClassRep.g` / `VClassRep.g`；
2. **`MemL2H1ZeroTime`**（第 3 节）：对 `WClassRep.g α`（`|α| ≤ m+1`）证五条——零迹成员性、
   `H^1_0` 半范数的 `L²` 可积性、零阶类强可测、联合可测、一阶分量类强可测；
3. **`v` 侧显式泛函**（第 4 节）：`hneg1Fun`，临界阶用 `-weakPairingH1Zero`、低阶用 `ofL2`
   型积分，并重建 `MemL2Hneg1Time` 的四条；
4. **临界阶时间弱导数**（第 5 节）：`hasWeakDerivTime_iterDeriv_tail` 与
   `hasWeakDerivTime_functional_of_memWkp0On` 的类层变体，给出
   `HasWeakDerivTimeHneg1 (WRep.g α) (hneg1Fun α)`；
5. **逐 `α` 套 `moreCalculus` 造 `V` + 极大值估计**（第 6 节，**未做**）。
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

/-! ## 1. 基础对齐：`extWcurve`/`extVcurve` 与 `hmzDerivRep`、a.e.-不变性工具 -/

/-- 弱导数关系式对**代表**的 a.e. 替换封闭（阶数至少 1）。 -/
theorem hasWeakDerivMulti_congr_deriv {u g₁ g₂ : E → ℝ} {i : Fin n} {is : MultiIndex n}
    (h : HasWeakDerivMulti u (i :: is) g₁) (heq : g₁ =ᵐ[Vol] g₂) :
    HasWeakDerivMulti u (i :: is) g₂ := by
  obtain ⟨h', hh', hg'⟩ := h
  exact ⟨h', hh', HasWeakDeriv.congr hg' (EventuallyEq.refl _ _) heq⟩

/-- `volume.restrict univ` 上的 a.e. 等式与 `volume` 上的等价。 -/
theorem eventuallyEq_restrict_univ {f g : E → ℝ} (h : f =ᵐ[Vol] g) :
    f =ᵐ[volume.restrict (Set.univ : Set E)] g := by
  rwa [Measure.restrict_univ]

/-- `MemLp` 在 `volume` 与 `volume.restrict univ` 之间搬运。 -/
theorem memLp_restrict_univ {f : E → ℝ} {p : ℝ≥0∞}
    (h : MemLp f p (volume.restrict (Set.univ : Set E))) : MemLp f p Vol := by
  rwa [Measure.restrict_univ] at h

theorem memLp_of_restrict_univ {f : E → ℝ} {p : ℝ≥0∞} (h : MemLp f p Vol) :
    MemLp f p (volume.restrict (Set.univ : Set E)) := by
  rwa [Measure.restrict_univ]

/-- `extWcurve` 在 `α` 处就是该曲线的 `hmzDerivRep`（同一函数、同一指标）。 -/
theorem extWcurve_eq_hmzDerivRep [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    {u : ℝ → E → ℝ} (α : ↥(listsUpTo (n := n) (m + 1 + 1))) (t : ℝ) :
    extWcurve D u α.1 t
      = hmzDerivRep Set.univ (m + 1 + 1) (fun s => D.op (u s)) α t := by
  rw [extWcurve_eq_class D (mem_listsUpTo.mp α.2) t]
  have hsub : (⟨α.1, mem_listsUpTo.mpr (mem_listsUpTo.mp α.2)⟩ :
      ↥(listsUpTo (n := n) (m + 1 + 1))) = α := Subtype.ext rfl
  rw [hsub]
  simp only [hmzDerivRep]

/-- `extVcurve` 在 `α` 处就是该曲线的 `hmzDerivRep`。 -/
theorem extVcurve_eq_hmzDerivRep [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    {v : ℝ → E → ℝ} (α : ↥(listsUpTo (n := n) m)) (t : ℝ) :
    extVcurve D v α.1 t
      = hmzDerivRep Set.univ m (fun s => D.op (v s)) α t := by
  rw [extVcurve_eq_class D (mem_listsUpTo.mp α.2) t]
  have hsub : (⟨α.1, mem_listsUpTo.mpr (mem_listsUpTo.mp α.2)⟩ :
      ↥(listsUpTo (n := n) m)) = α := Subtype.ext rfl
  rw [hsub]
  simp only [hmzDerivRep]

/-- `W` 曲线是 `ū` 的逐时刻弱导数（**逐字**成立，与代表选取无关）。 -/
theorem hasWeakDerivMulti_extWcurve [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u : ℝ → E → ℝ} (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (α : ↥(listsUpTo (n := n) (m + 1 + 1))) (t : ℝ) :
    HasWeakDerivMulti (D.op (u t)) α.1 (extWcurve D u α.1 t) := by
  rw [extWcurve_eq_hmzDerivRep D α t]
  have hW : MemWkp0On 2 (m + 1 + 1) Set.univ (D.op (u t)) :=
    memWkp0On_extOp_W D hUb hC1 (Ju t).extMemWkpOnLoc
  rw [hmzDerivRep_of_mem (Ω := Set.univ) (u := fun s => D.op (u s)) α hW.toMemWkpOn]
  exact (Classical.choose_spec (hW.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).1

/-- `V` 曲线是 `v̄` 的逐时刻弱导数。 -/
theorem hasWeakDerivMulti_extVcurve [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {v : ℝ → E → ℝ} (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (α : ↥(listsUpTo (n := n) m)) (t : ℝ) :
    HasWeakDerivMulti (D.op (v t)) α.1 (extVcurve D v α.1 t) := by
  rw [extVcurve_eq_hmzDerivRep D α t]
  have hW : MemWkpOn 2 m Set.univ (D.op (v t)) :=
    extOp_memWkpOn_V_mem D hUb hC1 (Jv t).extMemWkpOnLoc
  rw [hmzDerivRep_of_mem (Ω := Set.univ) (u := fun s => D.op (v s)) α hW]
  exact (Classical.choose_spec ((show MemHkOn m Set.univ (D.op (v t)) from hW).toMemWkpOn
    α.1 (mem_listsUpTo.mp α.2))).1

/-- `|α| ≤ m+1` 时 `W` 曲线的 `α` 阶导数是 `H^1_0` 函数。 -/
theorem memWkp0On_one_extWcurve [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u : ℝ → E → ℝ} (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (α : ↥(listsUpTo (n := n) (m + 1 + 1))) (hα : α.1.length ≤ m + 1) (t : ℝ) :
    MemWkp0On 2 1 Set.univ (extWcurve D u α.1 t) := by
  rw [extWcurve_eq_hmzDerivRep D α t]
  exact memWkp0On_one_hmzDerivRep α hα (memWkp0On_extOp_W D hUb hC1 (Ju t).extMemWkpOnLoc)

/-- **`weakDerivRep` 只依赖 a.e. 类**。 -/
theorem weakDerivRep_congr_ae {v₁ v₂ : E → ℝ} {i : Fin n} (h : v₁ =ᵐ[Vol] v₂) :
    weakDerivRep v₁ i =ᵐ[Vol] weakDerivRep v₂ i := by
  classical
  by_cases hex : ∃ g, HasWeakDeriv v₁ g i
  · have hex₂ : ∃ g, HasWeakDeriv v₂ g i :=
      ⟨Classical.choose hex, HasWeakDeriv.congr (Classical.choose_spec hex) h
        (EventuallyEq.refl _ _)⟩
    rw [weakDerivRep, dite_eq_left hex, weakDerivRep, dite_eq_left hex₂]
    exact HasWeakDeriv.ae_eq (HasWeakDeriv.congr (Classical.choose_spec hex) h
      (EventuallyEq.refl _ _)) (Classical.choose_spec hex₂)
  · have hex₂ : ¬ ∃ g, HasWeakDeriv v₂ g i := fun h₂ =>
      hex ⟨Classical.choose h₂, HasWeakDeriv.congr (Classical.choose_spec h₂) h.symm
        (EventuallyEq.refl _ _)⟩
    rw [weakDerivRep, dite_eq_right hex, weakDerivRep, dite_eq_right hex₂]

/-- **一阶弱导数类的比较**：若 `g` 与 `u` 的 `α` 阶弱导数 `g`、`G` 分别给出，
则 `∂ᵢg` 的任一代表与 `G` 只差零测集。 -/
theorem h1ZeroLp_weakDerivRep_eq_of_deriv {Ω : Set E} {u g G : E → ℝ} {α : MultiIndex n}
    {i : Fin n} (hW : MemWkp0On 2 1 Ω g) (hGLp : MemLp G 2 (volume.restrict Ω))
    (hg : HasWeakDerivMulti u α g) (hG : HasWeakDerivMulti u (i :: α) G) :
    h1ZeroLp Ω (weakDerivRep g i) = h1ZeroLp Ω G := by
  classical
  obtain ⟨g', hg'deriv⟩ := exists_hasWeakDeriv_of_memWkp0On hW i
  have hg'Lp : MemLp (weakDerivRep g i) 2 (volume.restrict Ω) :=
    memLp_weakDerivRep_of_memWkp0On hW i
  obtain ⟨h', hh', heq⟩ := exists_hasWeakDerivMulti_append (β := [i]) hg hG
  have hweak : HasWeakDerivMulti g [i] (weakDerivRep g i) :=
    hasWeakDerivMulti_singleton (hasWeakDeriv_weakDerivRep ⟨g', hg'deriv⟩)
  have hae : weakDerivRep g i =ᵐ[volume] h' := HasWeakDerivMulti.ae_eq hweak hh'
  exact h1ZeroLp_congr_ae hg'Lp hGLp (ae_restrict_of_ae (hae.trans heq))

/-! ## 2. 规范化代表：类曲线的联合可测代表族 -/

/-- **`ū` 侧的类层代表族**：逐 `α`（`|α| ≤ m+2`）联合可测、且逐片 a.e. 等于
`D^α ū` 的 `hmzDerivRep` 代表。 -/
structure WClassRep [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1)) (T : ℝ)
    (u : ℝ → E → ℝ) where
  /-- 各阶代表 -/
  g : ↥(listsUpTo (n := n) (m + 1 + 1)) → ℝ → E → ℝ
  /-- 联合强可测性（乘积测度） -/
  hg_joint : ∀ α : ↥(listsUpTo (n := n) (m + 1 + 1)),
    AEStronglyMeasurable (Function.uncurry (g α))
      ((volume.restrict (Set.Ioo 0 T)).prod (volume : Measure E))
  /-- 逐片 a.e. 等于 `hmzDerivRep` 代表 -/
  hg_ae : ∀ α : ↥(listsUpTo (n := n) (m + 1 + 1)),
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (fun x => g α t x) =ᵐ[Vol]
        (fun x => hmzDerivRep Set.univ (m + 1 + 1) (fun s => D.op (u s)) α t x)

/-- **`v̄` 侧的类层代表族**（`q = m`）。 -/
structure VClassRep [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1)) (T : ℝ)
    (v : ℝ → E → ℝ) where
  /-- 各阶代表 -/
  g : ↥(listsUpTo (n := n) m) → ℝ → E → ℝ
  /-- 联合强可测性 -/
  hg_joint : ∀ α : ↥(listsUpTo (n := n) m),
    AEStronglyMeasurable (Function.uncurry (g α))
      ((volume.restrict (Set.Ioo 0 T)).prod (volume : Measure E))
  /-- 逐片 a.e. 等于 `hmzDerivRep` 代表 -/
  hg_ae : ∀ α : ↥(listsUpTo (n := n) m),
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (fun x => g α t x) =ᵐ[Vol]
        (fun x => hmzDerivRep Set.univ m (fun s => D.op (v s)) α t x)

/-- **`W` 侧代表族存在**（乘积可测桥 + `extWcurve_memLpTime`）。 -/
theorem exists_WClassRep [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {u : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (hmeasJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Ju t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Ju t).jet β.1))) :
    Nonempty (WClassRep (n := n) D T u) := by
  classical
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hLpW : ∀ α : ↥(listsUpTo (n := n) (m + 1 + 1)),
      MemLpTime 2 T (fun t => h1ZeroLpVol (extWcurve D u α.1 t)) := fun α =>
    extWcurve_memLpTime D Ju hmeasJu hLpJu (fun γ => extJetL2Layer_W D hUb hC1 γ) α.1
  have hex : ∀ α : ↥(listsUpTo (n := n) (m + 1 + 1)),
      ∃ g : ℝ → E → ℝ,
        AEStronglyMeasurable (Function.uncurry g)
          ((volume.restrict (Set.Ioo 0 T)).prod (volume : Measure E)) ∧
        ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
          (fun x => g t x) =ᵐ[Vol]
            (fun x => hmzDerivRep Set.univ (m + 1 + 1) (fun s => D.op (u s)) α t x) := by
    intro α
    obtain ⟨g, hg, hgae⟩ := ProdMeas.exists_jointlyMeasurable_rep
      (μ := volume.restrict (Set.Ioo 0 T)) (ν := (volume : Measure E)) (hLpW α)
    refine ⟨g, hg, ?_⟩
    filter_upwards [hgae] with t ht
    rw [← extWcurve_eq_hmzDerivRep D α t]
    exact ht.trans (h1ZeroLpVol_coeFn_ae_eq (extWcurve_memLp D hUb hC1 Ju α.1 t))
  exact ⟨{ g := fun α => Classical.choose (hex α)
           hg_joint := fun α => (Classical.choose_spec (hex α)).1
           hg_ae := fun α => (Classical.choose_spec (hex α)).2 }⟩

/-- **`V` 侧代表族存在**。 -/
theorem exists_VClassRep [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {v : ℝ → E → ℝ}
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (hmeasJv : ∀ β : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Jv t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJv : ∀ β : ↥(listsUpTo (n := n) m),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Jv t).jet β.1))) :
    Nonempty (VClassRep (n := n) D T v) := by
  classical
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hLpV : ∀ α : ↥(listsUpTo (n := n) m),
      MemLpTime 2 T (fun t => h1ZeroLpVol (extVcurve D v α.1 t)) := fun α =>
    extVcurve_memLpTime D Jv hmeasJv hLpJv (fun γ => extJetL2Layer_V D hUb hC1 γ)
      α.1 (mem_listsUpTo.mp α.2)
  have hex : ∀ α : ↥(listsUpTo (n := n) m),
      ∃ g : ℝ → E → ℝ,
        AEStronglyMeasurable (Function.uncurry g)
          ((volume.restrict (Set.Ioo 0 T)).prod (volume : Measure E)) ∧
        ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
          (fun x => g t x) =ᵐ[Vol]
            (fun x => hmzDerivRep Set.univ m (fun s => D.op (v s)) α t x) := by
    intro α
    obtain ⟨g, hg, hgae⟩ := ProdMeas.exists_jointlyMeasurable_rep
      (μ := volume.restrict (Set.Ioo 0 T)) (ν := (volume : Measure E)) (hLpV α)
    refine ⟨g, hg, ?_⟩
    filter_upwards [hgae] with t ht
    rw [← extVcurve_eq_hmzDerivRep D α t]
    exact ht.trans (h1ZeroLpVol_coeFn_ae_eq
      (extVcurve_memLp D (fun t => extOp_memWkpOn_V_mem D hUb hC1
        (Jv t).extMemWkpOnLoc) α.1 t))
  exact ⟨{ g := fun α => Classical.choose (hex α)
           hg_joint := fun α => (Classical.choose_spec (hex α)).1
           hg_ae := fun α => (Classical.choose_spec (hex α)).2 }⟩

/-! ## 3. 第 1 步：逐阶规范化代表的 `MemL2H1ZeroTime` -/

/-- **类层 A 项**：`t ↦ [R.g α t]` 强可测。 -/
theorem aestronglyMeasurable_h1ZeroLp_WRep [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {u : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (hmeasJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Ju t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (R : WClassRep (n := n) D T u) (α : ↥(listsUpTo (n := n) (m + 1 + 1))) :
    AEStronglyMeasurable (fun t => h1ZeroLp Set.univ (R.g α t))
      (volume.restrict (Set.Ioo 0 T)) := by
  have hbase := aestronglyMeasurable_hmzDerivRep_extOp_W D hUb hC1 Ju hmeasJu α
  refine hbase.congr ?_
  filter_upwards [R.hg_ae α] with t ht
  exact h1ZeroLp_congr_ae
    (memLp_hmzDerivRep_all (Ω := Set.univ) (u := fun s => D.op (u s)) α t)
    (MemLp.ae_eq (eventuallyEq_restrict_univ ht.symm)
      (memLp_hmzDerivRep_all (Ω := Set.univ) (u := fun s => D.op (u s)) α t))
    (eventuallyEq_restrict_univ ht.symm)

/-- 类层 A 项（`V` 侧）。 -/
theorem aestronglyMeasurable_h1ZeroLp_VRep [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {v : ℝ → E → ℝ}
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (hmeasJv : ∀ β : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Jv t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (R : VClassRep (n := n) D T v) (α : ↥(listsUpTo (n := n) m)) :
    AEStronglyMeasurable (fun t => h1ZeroLp Set.univ (R.g α t))
      (volume.restrict (Set.Ioo 0 T)) := by
  have hbase := aestronglyMeasurable_hmzDerivRep_extOp_V D hUb hC1 Jv hmeasJv α
  refine hbase.congr ?_
  filter_upwards [R.hg_ae α] with t ht
  exact h1ZeroLp_congr_ae
    (memLp_hmzDerivRep_all (Ω := Set.univ) (u := fun s => D.op (v s)) α t)
    (MemLp.ae_eq (eventuallyEq_restrict_univ ht.symm)
      (memLp_hmzDerivRep_all (Ω := Set.univ) (u := fun s => D.op (v s)) α t))
    (eventuallyEq_restrict_univ ht.symm)

/-- **第 1 步**：`|α| ≤ m+1` 时 `R.g α` 属于 `L²(0,T;H^1_0(ℝⁿ))`。

五个合取项：

1. a.e. `MemWkp0On 2 1`：由 `memWkp0On_one_extWcurve` 经 `memWkp0On_congr_ae` 搬过来；
2. `t ↦ ‖R.g α t‖_{H^1_0}` 的 `L²` 可积性：逐点界 `h1ZeroENorm_hmzDerivRep_le_hmENorm`
   加 `memLp_hmENorm_extOp_of_jets`；
3. 零阶类强可测：类层 A 项；
4. `uncurry (R.g α)` 联合可测：代表族的定义；
5. 一阶分量：`[∂ᵢ(R.g α t)] = [R.g (i::α) t]`，再用 A 项。 -/
theorem memL2H1ZeroTime_WRep [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {u : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (hmeasJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Ju t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Ju t).jet β.1)))
    (R : WClassRep (n := n) D T u) (α : ↥(listsUpTo (n := n) (m + 1))) :
    MemL2H1ZeroTime Set.univ T (R.g (lmSucc α)) := by
  classical
  set μ : Measure ℝ := volume.restrict (Set.Ioo 0 T) with hμ
  have hα1 : (lmSucc α).1.length ≤ m + 1 := by
    simpa [lmSucc] using mem_listsUpTo.mp α.2
  -- 容器侧的逐时刻成员性
  have hmemW : ∀ t, MemWkp0On 2 (m + 1 + 1) Set.univ (D.op (u t)) := fun t =>
    memWkp0On_extOp_W D hUb hC1 (Ju t).extMemWkpOnLoc
  -- 合取项 1
  have hwkp : ∀ᵐ t ∂μ, MemWkp0On 2 1 Set.univ (R.g (lmSucc α) t) := by
    filter_upwards [R.hg_ae (lmSucc α)] with t ht
    refine (memWkp0On_congr_ae ht).mpr ?_
    simpa using memWkp0On_one_hmzDerivRep (lmSucc α) hα1 (hmemW t)
  -- 所有阶的类层 A 项
  have hAall : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp Set.univ (R.g β t)) μ :=
    fun β => aestronglyMeasurable_h1ZeroLp_WRep D hUb hC1 Ju hmeasJu R β
  -- 把代表族换到 `extWcurve`（同一时刻、同一指标）
  have hae_g_ext : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      ∀ᵐ t ∂μ, (fun x => R.g β t x) =ᵐ[Vol] (fun x => extWcurve D u β.1 t x) := by
    intro β
    filter_upwards [R.hg_ae β] with t ht
    exact ht.trans (EventuallyEq.of_eq (extWcurve_eq_hmzDerivRep D (u := u) β t).symm)
  -- 合取项 5
  have hB : ∀ i : Fin n,
      AEStronglyMeasurable (fun t => h1ZeroLp Set.univ (weakDerivRep (R.g (lmSucc α) t) i)) μ := by
    intro i
    refine (hAall (hmzAppendIdx (lmSucc α) hα1 i)).congr ?_
    filter_upwards [hae_g_ext (lmSucc α), hae_g_ext (hmzAppendIdx (lmSucc α) hα1 i),
      hwkp] with t ht1 ht2 htW
    have hidx : (hmzAppendIdx (lmSucc α) hα1 i).1 = i :: α.1 := rfl
    have hGLp : MemLp (R.g (hmzAppendIdx (lmSucc α) hα1 i) t) 2 (volume.restrict Set.univ) := by
      have hbase : MemLp (extWcurve D u (hmzAppendIdx (lmSucc α) hα1 i).1 t) 2
          (volume.restrict (Set.univ : Set E)) := by
        rw [extWcurve_eq_hmzDerivRep D (u := u) (hmzAppendIdx (lmSucc α) hα1 i) t]
        exact memLp_hmzDerivRep_all (Ω := Set.univ) (u := fun s => D.op (u s))
          (hmzAppendIdx (lmSucc α) hα1 i) t
      exact MemLp.ae_eq (eventuallyEq_restrict_univ ht2.symm) hbase
    have hGLp' : MemLp (extWcurve D u (i :: α.1) t) 2 (volume.restrict (Set.univ : Set E)) := by
      rw [← hidx]
      exact memLp_of_restrict_univ (extWcurve_memLp D hUb hC1 Ju
        (hmzAppendIdx (lmSucc α) hα1 i).1 t)
    have hGLp'' : MemLp (extWcurve D u α.1 t) 2 (volume.restrict (Set.univ : Set E)) :=
      memLp_of_restrict_univ (extWcurve_memLp D hUb hC1 Ju α.1 t)
    have hstep1 : h1ZeroLp Set.univ (weakDerivRep (R.g (lmSucc α) t) i)
        = h1ZeroLp Set.univ (weakDerivRep (extWcurve D u α.1 t) i) :=
      h1ZeroLp_congr_ae (memLp_weakDerivRep_of_memWkp0On htW i)
        (memLp_weakDerivRep_of_memWkp0On
          (memWkp0On_one_extWcurve D hUb hC1 Ju (lmSucc α) hα1 t) i)
        (ae_restrict_of_ae (weakDerivRep_congr_ae ht1))
    have hkey : h1ZeroLp Set.univ (weakDerivRep (extWcurve D u α.1 t) i)
        = h1ZeroLp Set.univ (extWcurve D u (i :: α.1) t) := by
      refine h1ZeroLp_weakDerivRep_eq_of_deriv (Ω := Set.univ)
        (u := D.op (u t)) (α := α.1) (i := i)
        (memWkp0On_one_extWcurve D hUb hC1 Ju (lmSucc α) hα1 t) hGLp' ?_ ?_
      · exact hasWeakDerivMulti_extWcurve D hUb hC1 Ju (lmSucc α) t
      · rw [← hidx]
        exact hasWeakDerivMulti_extWcurve D hUb hC1 Ju (hmzAppendIdx (lmSucc α) hα1 i) t
    have hstep2 : h1ZeroLp Set.univ (extWcurve D u (i :: α.1) t)
        = h1ZeroLp Set.univ (R.g (hmzAppendIdx (lmSucc α) hα1 i) t) :=
      h1ZeroLp_congr_ae hGLp' hGLp (ae_restrict_of_ae ht2.symm)
    exact (hstep1.trans (hkey.trans hstep2)).symm
  -- 合取项 2：`H^1_0` 半范数的逐点界
  have hLpU : MemLp (fun t => (hmENorm Set.univ (m + 1 + 1) (D.op (u t))).toReal) 2 μ :=
    memLp_hmENorm_extOp_of_jets D hUb hC1 Ju hLpJu
      (aestronglyMeasurable_hmzDerivRep_extOp_W D hUb hC1 Ju hmeasJu)
  have hpt : ∀ᵐ t ∂μ, ‖(h1ZeroENorm Set.univ (R.g (lmSucc α) t)).toReal‖
      ≤ (hmENorm Set.univ (m + 1 + 1) (D.op (u t))).toReal := by
    filter_upwards [R.hg_ae (lmSucc α)] with t ht
    have hW := hmemW t
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have hle : h1ZeroENorm Set.univ (R.g (lmSucc α) t)
        ≤ hmENorm Set.univ (m + 1 + 1) (D.op (u t)) := by
      rw [h1ZeroENorm_congr_ae ht]
      exact h1ZeroENorm_hmzDerivRep_le_hmENorm (lmSucc α) hα1 hW
    exact ENNReal.toReal_mono (ne_of_lt (hmENorm_lt_top hW.toMemWkpOn)) hle
  -- 合取项 2 的可测性
  have hmeasENorm : AEStronglyMeasurable
      (fun t => (h1ZeroENorm Set.univ (R.g (lmSucc α) t)).toReal) μ := by
    have hsum : AEStronglyMeasurable
        (fun t => ∑ i : Fin n, ‖h1ZeroLp Set.univ (weakDerivRep (R.g (lmSucc α) t) i)‖) μ := by
      have h0 : AEStronglyMeasurable (∑ i : Fin n, fun t =>
          ‖h1ZeroLp Set.univ (weakDerivRep (R.g (lmSucc α) t) i)‖) μ :=
        Finset.aestronglyMeasurable_sum Finset.univ (fun i _ => (hB i).norm)
      have hsumEq : (∑ i : Fin n, fun t =>
            ‖h1ZeroLp Set.univ (weakDerivRep (R.g (lmSucc α) t) i)‖)
          = fun t => ∑ i : Fin n,
            ‖h1ZeroLp Set.univ (weakDerivRep (R.g (lmSucc α) t) i)‖ := by
        funext t
        rw [Finset.sum_apply]
      rw [hsumEq] at h0
      exact h0
    have htot : AEStronglyMeasurable
        (fun t => ‖h1ZeroLp Set.univ (R.g (lmSucc α) t)‖
          + ∑ i : Fin n, ‖h1ZeroLp Set.univ (weakDerivRep (R.g (lmSucc α) t) i)‖) μ :=
      (hAall (lmSucc α)).norm.add hsum
    refine htot.congr ?_
    filter_upwards [hwkp] with t ht
    exact (h1ZeroENorm_toReal_eq_norm ht).symm
  refine ⟨hwkp, ?_, hAall (lmSucc α), ?_, hB⟩
  · exact lt_of_le_of_lt (eLpNorm_mono_ae_real hmeasENorm hpt) hLpU
  · have h := R.hg_joint (lmSucc α)
    rwa [Measure.restrict_univ]

/-! ## 4. 第 2 步：`v` 侧的显式泛函族与 `MemL2Hneg1Time` -/

/-- 低阶分支的指标（`|α| ≤ m+1` 且 `|α| ≠ m+1` 时，`α` 作为 `↥(listsUpTo m)` 的元素）。 -/
def lmPred {m : ℕ} (α : ↥(listsUpTo (n := n) (m + 1))) (hα : α.1.length ≠ m + 1) :
    ↥(listsUpTo (n := n) m) :=
  ⟨α.1, mem_listsUpTo.mpr (by have := mem_listsUpTo.mp α.2; omega)⟩

/-- **`v` 侧的显式泛函族**：临界阶 `-weakPairingH1Zero`，低阶 `ofL2` 型积分。

与 `hmzHneg1Rep` 的差别只在代表：这里用规范化代表 `R.g`（联合可测）代替
`Classical.choose` 的 `hmzDerivRep`。 -/
noncomputable def hneg1Fun [NeZero n] {m : ℕ} {D : ExtOpData (n := n) (m + 1)} {T : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (R : VClassRep (n := n) D T v)
    (α : ↥(listsUpTo (n := n) (m + 1))) :
    ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ :=
  if h : α.1.length = m + 1 then
    fun t w => -weakPairingH1Zero Set.univ (R.g (tailIdx h) t)
      (α.1.head (ne_nil_of_length_eq_succ h)) w
  else
    fun t w => ∫ x in (Set.univ : Set E),
      R.g (lmPred α h) t x * (h1ZeroLp Set.univ w : EuclideanSpace ℝ (Fin n) → ℝ) x

/-- 临界阶的展开。 -/
theorem hneg1Fun_of_length_eq [NeZero n] {m : ℕ} {D : ExtOpData (n := n) (m + 1)}
    {T : ℝ} {v : ℝ → E → ℝ} (R : VClassRep (n := n) D T v)
    {α : ↥(listsUpTo (n := n) (m + 1))} (h : α.1.length = m + 1) :
    hneg1Fun R α = fun t w => -weakPairingH1Zero Set.univ (R.g (tailIdx h) t)
      (α.1.head (ne_nil_of_length_eq_succ h)) w := by
  rw [hneg1Fun, dite_eq_left h]

/-- 低阶的展开。 -/
theorem hneg1Fun_of_length_lt [NeZero n] {m : ℕ} {D : ExtOpData (n := n) (m + 1)}
    {T : ℝ} {v : ℝ → E → ℝ} (R : VClassRep (n := n) D T v)
    {α : ↥(listsUpTo (n := n) (m + 1))} (h : α.1.length ≠ m + 1) :
    hneg1Fun R α = fun t w => ∫ x in (Set.univ : Set E),
      R.g (lmPred α h) t x * (h1ZeroLp Set.univ w : EuclideanSpace ℝ (Fin n) → ℝ) x := by
  rw [hneg1Fun, dite_eq_right h]

/-- **代表族逐时刻属于 `L²`**（a.e. `t`）。 -/
theorem ae_memLp_VRep [NeZero n] {m : ℕ} {D : ExtOpData (n := n) (m + 1)} {T : ℝ}
    {v : ℝ → E → ℝ} (R : VClassRep (n := n) D T v)
    (α : ↥(listsUpTo (n := n) m)) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemLp (R.g α t) 2 (volume.restrict (Set.univ : Set E)) := by
  filter_upwards [R.hg_ae α] with t ht
  exact MemLp.ae_eq (eventuallyEq_restrict_univ ht.symm)
    (memLp_hmzDerivRep_all (Ω := Set.univ) (u := fun s => D.op (v s)) α t)

/-- **`MemHneg1` 逐时刻（a.e.）成立**。 -/
theorem ae_memHneg1_hneg1Fun [NeZero n] {m : ℕ} {D : ExtOpData (n := n) (m + 1)}
    {T : ℝ} {v : ℝ → E → ℝ} (R : VClassRep (n := n) D T v)
    (α : ↥(listsUpTo (n := n) (m + 1))) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemHneg1 Set.univ (hneg1Fun R α t) := by
  classical
  by_cases h : α.1.length = m + 1
  · filter_upwards [ae_memLp_VRep R (tailIdx h)] with t ht
    rw [hneg1Fun_of_length_eq R h]
    exact (weakPairingH1Zero_memHneg1 ht).neg
  · filter_upwards [ae_memLp_VRep R (lmPred α h)] with t ht
    rw [hneg1Fun_of_length_lt R h]
    refine MemHneg1.congr_on_memWkp0On (f := ofL2 Set.univ (R.g (lmPred α h) t)) ?_
      (memHneg1_of_memLp ht)
    intro w hw
    exact (integral_mul_congr_ae_restrict
      (h1ZeroLp_coeFn_ae_eq (MemWkpOn.memLp hw.toMemWkpOn))).symm

/-- **`hneg1ENorm` 的逐点界**（a.e. `t`）：被 `‖v t‖_{H^m(ℝⁿ)}` 控制。 -/
theorem hneg1ENorm_hneg1Fun_le [NeZero n] {m : ℕ} {D : ExtOpData (n := n) (m + 1)}
    {T : ℝ} {v : ℝ → E → ℝ} (R : VClassRep (n := n) D T v)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (α : ↥(listsUpTo (n := n) (m + 1))) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      hneg1ENorm Set.univ (hneg1Fun R α t)
        ≤ ENNReal.ofReal ((hmENorm Set.univ m (D.op (v t))).toReal) := by
  classical
  have hvW : ∀ t, MemWkpOn 2 m Set.univ (D.op (v t)) := fun t =>
    extOp_memWkpOn_V_mem D hUb hC1 (Jv t).extMemWkpOnLoc
  have htop : ∀ t, hmENorm Set.univ m (D.op (v t)) ≠ ⊤ := fun t =>
    ne_of_lt (hmENorm_lt_top (show MemHkOn m Set.univ (D.op (v t)) from hvW t))
  by_cases h : α.1.length = m + 1
  · filter_upwards [ae_memLp_VRep R (tailIdx h), R.hg_ae (tailIdx h)] with t hLp ht
    rw [hneg1Fun_of_length_eq R h]
    refine (hneg1ENorm_neg_weakPairingH1Zero_le hLp).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    rw [eLpNorm_congr_ae (eventuallyEq_restrict_univ ht)]
    exact ENNReal.toReal_mono (htop t)
      (eLpNorm_hmzDerivRep_le_hmENorm (Ω := Set.univ) (tailIdx h) (hvW t))
  · filter_upwards [ae_memLp_VRep R (lmPred α h), R.hg_ae (lmPred α h)] with t hLp ht
    rw [hneg1Fun_of_length_lt R h]
    have hcongr : hneg1ENorm Set.univ
        (fun w => ∫ x in (Set.univ : Set E), R.g (lmPred α h) t x *
          (h1ZeroLp Set.univ w : EuclideanSpace ℝ (Fin n) → ℝ) x)
        = hneg1ENorm Set.univ (ofL2 Set.univ (R.g (lmPred α h) t)) :=
      hneg1ENorm_congr_on_memWkp0On fun w hw =>
        integral_mul_congr_ae_restrict (h1ZeroLp_coeFn_ae_eq (MemWkpOn.memLp hw.toMemWkpOn))
    rw [hcongr]
    refine (hneg1ENorm_ofL2_le hLp).trans ?_
    rw [ENNReal.ofReal_toReal (htop t)]
    rw [eLpNorm_congr_ae (eventuallyEq_restrict_univ ht)]
    exact eLpNorm_hmzDerivRep_le_hmENorm (Ω := Set.univ) (lmPred α h) (hvW t)

/-- **`MemL2Hneg1Time` 第 3 项**：对**任意** `w`，`t ↦ hneg1Fun R α t w` 可测。 -/
theorem aemeasurable_hneg1Fun [NeZero n] {m : ℕ} {D : ExtOpData (n := n) (m + 1)}
    {T : ℝ} {v : ℝ → E → ℝ} (R : VClassRep (n := n) D T v)
    (α : ↥(listsUpTo (n := n) (m + 1))) (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    AEMeasurable (fun t => hneg1Fun R α t w) (volume.restrict (Set.Ioo 0 T)) := by
  classical
  have hjoint : ∀ β : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (Function.uncurry (R.g β))
        ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.univ : Set E))) := by
    intro β
    have h := R.hg_joint β
    rwa [Measure.restrict_univ]
  by_cases h : α.1.length = m + 1
  · rw [hneg1Fun_of_length_eq R h]
    by_cases hw : MemWkpOn 2 1 Set.univ w
    · set ψ : E → ℝ := Classical.choose (hw [α.1.head (ne_nil_of_length_eq_succ h)]
        (length_singleton_le_one _)) with hψdef
      have hψ : AEStronglyMeasurable ψ (volume.restrict (Set.univ : Set E)) :=
        ((Classical.choose_spec (hw [α.1.head (ne_nil_of_length_eq_succ h)]
          (length_singleton_le_one _))).2).aestronglyMeasurable
      have hfun : (fun t => -weakPairingH1Zero Set.univ (R.g (tailIdx h) t)
            (α.1.head (ne_nil_of_length_eq_succ h)) w)
          = fun t => -(∫ x in (Set.univ : Set E), R.g (tailIdx h) t x * ψ x) := by
        funext t
        rw [weakPairingH1Zero_apply hw]
      rw [hfun]
      exact ((aestronglyMeasurable_integral_mul_uncurry (hjoint (tailIdx h)) hψ).neg).aemeasurable
    · have hzero : (fun t => -weakPairingH1Zero Set.univ (R.g (tailIdx h) t)
            (α.1.head (ne_nil_of_length_eq_succ h)) w) = fun _ => 0 := by
        funext t
        rw [weakPairingH1Zero, dite_eq_right hw, neg_zero]
      rw [hzero]
      exact aemeasurable_const
  · rw [hneg1Fun_of_length_lt R h]
    exact (aestronglyMeasurable_integral_mul_uncurry (hjoint (lmPred α h))
      (Lp.memLp (h1ZeroLp Set.univ w)).aestronglyMeasurable).aemeasurable

/-- **`MemL2Hneg1Time` 第 4 项**：`t ↦ ospVStarRep (hneg1Fun R α t)` 强可测。 -/
theorem aestronglyMeasurable_ospVStarRep_hneg1Fun [NeZero n] {m : ℕ}
    {D : ExtOpData (n := n) (m + 1)} {T : ℝ} {v : ℝ → E → ℝ}
    (R : VClassRep (n := n) D T v)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (hmeasJv : ∀ β : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Jv t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (α : ↥(listsUpTo (n := n) (m + 1))) :
    AEStronglyMeasurable (fun t => ospVStarRep Set.univ (hneg1Fun R α t))
      (volume.restrict (Set.Ioo 0 T)) := by
  classical
  by_cases h : α.1.length = m + 1
  · set i : Fin n := α.1.head (ne_nil_of_length_eq_succ h) with hidef
    have hmeas : AEStronglyMeasurable (fun t =>
        ospVStarRepWeakPairing (Ω := Set.univ) i (h1ZeroLp Set.univ (R.g (tailIdx h) t)))
        (volume.restrict (Set.Ioo 0 T)) :=
      (ospVStarRepWeakPairing (Ω := Set.univ) i).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_h1ZeroLp_VRep D hUb hC1 Jv hmeasJv R (tailIdx h))
    refine hmeas.congr ?_
    filter_upwards [ae_memLp_VRep R (tailIdx h)] with t hLp
    rw [hneg1Fun_of_length_eq R h]
    simp only []
    refine ospVStarRep_congr (Ω := Set.univ) fun w _ => ?_
    show -weakPairingH1Zero Set.univ ((h1ZeroLp Set.univ (R.g (tailIdx h) t) :
          L2 Set.univ) : E → ℝ) i w
      = -weakPairingH1Zero Set.univ (R.g (tailIdx h) t) i w
    rw [weakPairingH1Zero_congr_ae (h1ZeroLp_coeFn_ae_eq hLp) i w]
  · set idx : ↥(listsUpTo (n := n) m) := lmPred α h with hidx
    have hmeas : AEStronglyMeasurable (fun t =>
        ospVStarRepOfL2 (Ω := Set.univ) (h1ZeroLp Set.univ (R.g idx t)))
        (volume.restrict (Set.Ioo 0 T)) :=
      (ospVStarRepOfL2 (Ω := Set.univ)).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_h1ZeroLp_VRep D hUb hC1 Jv hmeasJv R idx)
    refine hmeas.congr ?_
    filter_upwards [ae_memLp_VRep R idx] with t hLp
    rw [hneg1Fun_of_length_lt R h]
    simp only []
    refine ospVStarRep_congr (Ω := Set.univ) fun w hw => ?_
    change (∫ x in (Set.univ : Set E),
        ((h1ZeroLp Set.univ (R.g idx t) : L2 Set.univ) : E → ℝ) x * w x)
      = ∫ x in (Set.univ : Set E), R.g idx t x * (h1ZeroLp Set.univ w : EuclideanSpace ℝ (Fin n) → ℝ) x
    calc (∫ x in (Set.univ : Set E),
          ((h1ZeroLp Set.univ (R.g idx t) : L2 Set.univ) : E → ℝ) x * w x)
        = ∫ x in (Set.univ : Set E),
            ((h1ZeroLp Set.univ (R.g idx t) : L2 Set.univ) : E → ℝ) x
              * (h1ZeroLp Set.univ w : EuclideanSpace ℝ (Fin n) → ℝ) x := by
            refine integral_congr_ae ?_
            filter_upwards [h1ZeroLp_coeFn_ae_eq (MemWkpOn.memLp hw.toMemWkpOn)] with x hx
            rw [hx]
      _ = ∫ x in (Set.univ : Set E), R.g idx t x
              * (h1ZeroLp Set.univ w : EuclideanSpace ℝ (Fin n) → ℝ) x := by
            refine integral_congr_ae ?_
            filter_upwards [h1ZeroLp_coeFn_ae_eq hLp] with x hx
            rw [hx]

/-- **第 2 步**：`hneg1Fun R α` 属于 `L²(0,T;H^{-1}(ℝⁿ))`。 -/
theorem memL2Hneg1Time_hneg1Fun [NeZero n] {m : ℕ} {D : ExtOpData (n := n) (m + 1)}
    {T : ℝ} {v : ℝ → E → ℝ} (R : VClassRep (n := n) D T v)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (hmeasJv : ∀ β : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Jv t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJv : ∀ β : ↥(listsUpTo (n := n) m),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Jv t).jet β.1)))
    (α : ↥(listsUpTo (n := n) (m + 1))) :
    MemL2Hneg1Time Set.univ T (hneg1Fun R α) := by
  classical
  set μ : Measure ℝ := volume.restrict (Set.Ioo 0 T) with hμ
  have hvW : ∀ t, MemWkpOn 2 m Set.univ (D.op (v t)) := fun t =>
    extOp_memWkpOn_V_mem D hUb hC1 (Jv t).extMemWkpOnLoc
  have htop : ∀ t, hmENorm Set.univ m (D.op (v t)) ≠ ⊤ := fun t =>
    ne_of_lt (hmENorm_lt_top (show MemHkOn m Set.univ (D.op (v t)) from hvW t))
  have hbound' : ∀ᵐ t ∂μ, (hneg1ENorm Set.univ (hneg1Fun R α t)).toReal
      ≤ (hmENorm Set.univ m (D.op (v t))).toReal := by
    filter_upwards [hneg1ENorm_hneg1Fun_le R hUb hC1 Jv α] with t ht
    calc (hneg1ENorm Set.univ (hneg1Fun R α t)).toReal
        ≤ (ENNReal.ofReal ((hmENorm Set.univ m (D.op (v t))).toReal)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
      _ = (hmENorm Set.univ m (D.op (v t))).toReal := ENNReal.toReal_ofReal ENNReal.toReal_nonneg
  have hmeas : AEStronglyMeasurable
      (fun t => (hneg1ENorm Set.univ (hneg1Fun R α t)).toReal) μ := by
    by_cases h : α.1.length = m + 1
    · set i : Fin n := α.1.head (ne_nil_of_length_eq_succ h) with hidef
      have hcont := continuous_hneg1ENorm_weakPairing (n := n) (Ω := Set.univ) i
      have hmeasG : AEStronglyMeasurable (fun t => hneg1ENorm Set.univ
          (fun w => -weakPairingH1Zero Set.univ
            ((h1ZeroLp Set.univ (R.g (tailIdx h) t) : L2 Set.univ) : E → ℝ) i w)) μ :=
        hcont.comp_aestronglyMeasurable
          (aestronglyMeasurable_h1ZeroLp_VRep D hUb hC1 Jv hmeasJv R (tailIdx h))
      have hEq : (fun t => hneg1ENorm Set.univ
          (fun w => -weakPairingH1Zero Set.univ
            ((h1ZeroLp Set.univ (R.g (tailIdx h) t) : L2 Set.univ) : E → ℝ) i w))
          =ᵐ[μ] (fun t => hneg1ENorm Set.univ (hneg1Fun R α t)) := by
        filter_upwards [ae_memLp_VRep R (tailIdx h)] with t hLp
        rw [hneg1Fun_of_length_eq R h]
        simp only []
        refine hneg1ENorm_congr_on_memWkp0On fun w _ => ?_
        show -weakPairingH1Zero Set.univ
            ((h1ZeroLp Set.univ (R.g (tailIdx h) t) : L2 Set.univ) : E → ℝ) i w
          = -weakPairingH1Zero Set.univ (R.g (tailIdx h) t) i w
        rw [weakPairingH1Zero_congr_ae (h1ZeroLp_coeFn_ae_eq hLp) i w]
      exact (hmeasG.congr hEq).aemeasurable.ennreal_toReal.aestronglyMeasurable
    · set idx : ↥(listsUpTo (n := n) m) := lmPred α h with hidx
      have hcont := continuous_hneg1ENorm_ofL2 (n := n) (Ω := Set.univ)
      have hmeasG : AEStronglyMeasurable (fun t => hneg1ENorm Set.univ
          (ofL2 Set.univ ((h1ZeroLp Set.univ (R.g idx t) : L2 Set.univ) : E → ℝ))) μ :=
        hcont.comp_aestronglyMeasurable
          (aestronglyMeasurable_h1ZeroLp_VRep D hUb hC1 Jv hmeasJv R idx)
      have hEq : (fun t => hneg1ENorm Set.univ
          (ofL2 Set.univ ((h1ZeroLp Set.univ (R.g idx t) : L2 Set.univ) : E → ℝ)))
          =ᵐ[μ] (fun t => hneg1ENorm Set.univ (hneg1Fun R α t)) := by
        filter_upwards [ae_memLp_VRep R idx] with t hLp
        rw [hneg1Fun_of_length_lt R h]
        simp only []
        refine hneg1ENorm_congr_on_memWkp0On fun w hw => ?_
        show (∫ x in (Set.univ : Set E),
            ((h1ZeroLp Set.univ (R.g idx t) : L2 Set.univ) : E → ℝ) x * w x)
          = ∫ x in (Set.univ : Set E), R.g idx t x * (h1ZeroLp Set.univ w : EuclideanSpace ℝ (Fin n) → ℝ) x
        calc (∫ x in (Set.univ : Set E),
              ((h1ZeroLp Set.univ (R.g idx t) : L2 Set.univ) : E → ℝ) x * w x)
            = ∫ x in (Set.univ : Set E),
                ((h1ZeroLp Set.univ (R.g idx t) : L2 Set.univ) : E → ℝ) x
                  * (h1ZeroLp Set.univ w : EuclideanSpace ℝ (Fin n) → ℝ) x := by
                refine integral_congr_ae ?_
                filter_upwards [h1ZeroLp_coeFn_ae_eq (MemWkpOn.memLp hw.toMemWkpOn)] with x hx
                rw [hx]
          _ = ∫ x in (Set.univ : Set E),
                R.g idx t x * (h1ZeroLp Set.univ w : EuclideanSpace ℝ (Fin n) → ℝ) x := by
                refine integral_congr_ae ?_
                filter_upwards [h1ZeroLp_coeFn_ae_eq hLp] with x hx
                rw [hx]
      exact (hmeasG.congr hEq).aemeasurable.ennreal_toReal.aestronglyMeasurable
  refine ⟨ae_memHneg1_hneg1Fun R α, ?_, fun w => aemeasurable_hneg1Fun R α w,
    aestronglyMeasurable_ospVStarRep_hneg1Fun R hUb hC1 Jv hmeasJv α⟩
  refine lt_of_le_of_lt
    (eLpNorm_mono_ae_real (g := fun t => (hmENorm Set.univ m (D.op (v t))).toReal) hmeas ?_)
    (memLp_hmENorm_extOp_of_jets_V D hUb hC1 Jv hLpJv
      (aestronglyMeasurable_hmzDerivRep_extOp_V D hUb hC1 Jv hmeasJv))
  filter_upwards [hbound'] with t ht
  rwa [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]

/-! ## 5. 第 3 步：临界阶与低阶时间弱导数的**类层**变体 -/

/-- **(2) 第 1–2 步（类层版）**：`g` 是 `u` 的 `α` 阶弱导数代表时，
`D^α ū` 的时间弱导数（对 `C_c^∞` 试验）等于 `(-1)^{|α|}` 乘 `v` 与 `D^{α.reverse}w` 的配对。

与 `hasWeakDerivTime_iterDeriv_raw` 的证明逐步相同：唯一改动是把
`hmzDerivRep Ω (m+2) u α t` 换成一般代表 `g t`，并用 `hg` 提供弱导数性
（原件用 `hu.1` 加 `hmzDerivRep_of_mem` 提供）。 -/
theorem hasWeakDerivTime_repOf_raw {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {α : MultiIndex n}
    (hg : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), HasWeakDerivMulti (u t) α (g t))
    (hderiv : HasWeakDerivTimeAgainst Ω T u v)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hcφ : HasCompactSupport φ)
    (hsubφ : Function.support φ ⊆ Set.Ioo 0 T)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : TestFunction Ω w) :
    (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, g t x * w x)) =
      -((-1 : ℝ) ^ α.length *
        ∫ t in Set.Ioo 0 T, φ t * (∫ x in Ω, v t x * iterDeriv w α.reverse x)) := by
  classical
  have hΦcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv w α.reverse) :=
    contDiff_iterDeriv hw.contDiff α.reverse
  have hΦc : HasCompactSupport (iterDeriv w α.reverse) :=
    hasCompactSupport_iterDeriv hw.hasCompactSupport α.reverse
  have hΦs : tsupport (iterDeriv w α.reverse) ⊆ Ω :=
    (tsupport_iterDeriv_subset' α.reverse).trans hw.tsupport_subset
  have htime := hderiv φ hφ hcφ hsubφ (iterDeriv w α.reverse) ⟨hΦcd, hΦc, hΦs⟩
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (∫ x in Ω, g t x * w x)
        = (-1 : ℝ) ^ α.length * (∫ x in Ω, u t x * iterDeriv w α.reverse x) := by
    filter_upwards [hg] with t hgt
    have hbp := extHasWeakDerivMultiOn.integral_byParts α (g t)
      (extHasWeakDerivMultiOn.of_hasWeakDerivMulti hgt)
      w hw.contDiff hw.hasCompactSupport hw.tsupport_subset
    have h1 : ∫ x, u t x * iterDeriv w α.reverse x
        = ∫ x in Ω, u t x * iterDeriv w α.reverse x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hΦs h)), mul_zero]).symm
    have h2 : ∫ x, g t x * w x
        = ∫ x in Ω, g t x * w x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport
          (fun h => hx (hw.tsupport_subset h)), mul_zero]).symm
    rw [h1, h2] at hbp
    have hc2 : ((-1 : ℝ) ^ α.length) * ((-1 : ℝ) ^ α.length) = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow (show Even (α.length + α.length) from ⟨α.length, rfl⟩)
    calc (∫ x in Ω, g t x * w x)
        = (-1 : ℝ) ^ α.length *
            ((-1 : ℝ) ^ α.length * (∫ x in Ω, g t x * w x)) := by
          rw [← mul_assoc, hc2, one_mul]
      _ = (-1 : ℝ) ^ α.length *
            (∫ x in Ω, u t x * iterDeriv w α.reverse x) := by rw [← hbp]
  calc (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, g t x * w x))
      = ∫ t in Set.Ioo 0 T, deriv φ t *
          ((-1 : ℝ) ^ α.length * (∫ x in Ω, u t x * iterDeriv w α.reverse x)) := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with t ht
        rw [ht]
    _ = (-1 : ℝ) ^ α.length * (∫ t in Set.Ioo 0 T, deriv φ t *
          (∫ x in Ω, u t x * iterDeriv w α.reverse x)) := by
        rw [← integral_const_mul]
        congr 1
        funext t
        ring
    _ = (-1 : ℝ) ^ α.length * (-(∫ t in Set.Ioo 0 T, φ t *
          (∫ x in Ω, v t x * iterDeriv w α.reverse x))) := by rw [htime]
    _ = -((-1 : ℝ) ^ α.length * ∫ t in Set.Ioo 0 T, φ t *
          (∫ x in Ω, v t x * iterDeriv w α.reverse x)) := by ring

/-- **第 1–3 步（类层版）**：`|α| = m+1` 时

`∫_t φ'(t)·∫_Ω g(t)·w = ∫_t φ(t)·weakPairingH1Zero Ω (g'(t)) (α.head) w`，

其中 `g` 是 `u` 的 `α` 阶弱导数代表、`g'` 是 `v` 的 `α.tail` 阶弱导数代表。

与 `hasWeakDerivTime_iterDeriv_tail` 逐步相同：改动是把
`hmzDerivRep Ω (m+2) u α t` 换成 `g t`、`hmzDerivRep Ω m v (tailIdx hα) t` 换成 `g' t`，
两处弱导数性分别由 `hg`、`hg'` 提供（原件用 `hu.1`/`hv.1` 加 `hmzDerivRep_of_mem`）。 -/
theorem hasWeakDerivTime_repOf_tail {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (α : ↥(listsUpTo (n := n) (m + 1))) (hα : α.1.length = m + 1)
    (hg : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      HasWeakDerivMulti (u t) (lmSucc α).1 (g t))
    (hg' : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      HasWeakDerivMulti (v t) (tailIdx hα).1 (g' t))
    (hderiv : HasWeakDerivTimeAgainst Ω T u v)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hcφ : HasCompactSupport φ)
    (hsubφ : Function.support φ ⊆ Set.Ioo 0 T)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : TestFunction Ω w) :
    (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, g t x * w x)) =
      ∫ t in Set.Ioo 0 T, φ t *
        weakPairingH1Zero Ω (g' t)
          (α.1.head (ne_nil_of_length_eq_succ hα)) w := by
  classical
  have hαne : α.1 ≠ [] := ne_nil_of_length_eq_succ hα
  -- 第 1–2 步（把 `|α|` 换成 `m+1`）
  have hraw := hasWeakDerivTime_repOf_raw (m := m) (α := (lmSucc α).1) (g := g) hg hderiv
    hφ hcφ hsubφ hw
  rw [show (lmSucc α).1.length = m + 1 from hα] at hraw
  -- 积分形式的内层配对
  set P : ℝ → ℝ := fun t =>
    ∫ x in Ω, g' t x * iterDeriv w [α.1.head hαne] x with hP
  have hsign : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m = -1 := by
    rw [← pow_add]
    exact (show Odd (m + 1 + m) from ⟨m, by ring⟩).neg_one_pow
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (∫ x in Ω, v t x * iterDeriv w α.1.reverse x) = (-1 : ℝ) ^ m * P t := by
    filter_upwards [hg'] with t hgt
    have hbr := integral_mul_iterDeriv_reverse_eq hα hαne hgt hw.contDiff
      hw.hasCompactSupport hw.tsupport_subset
    show (∫ x in Ω, v t x * iterDeriv w α.1.reverse x)
      = (-1 : ℝ) ^ m * ∫ x in Ω, g' t x * iterDeriv w [α.1.head hαne] x
    exact hbr
  have hstep : (∫ t in Set.Ioo 0 T, φ t *
        (∫ x in Ω, v t x * iterDeriv w α.1.reverse x))
      = ∫ t in Set.Ioo 0 T, φ t * ((-1 : ℝ) ^ m * P t) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with t ht
    rw [ht]
  have hfac : (∫ t in Set.Ioo 0 T, φ t * ((-1 : ℝ) ^ m * P t))
      = (-1 : ℝ) ^ m * ∫ t in Set.Ioo 0 T, φ t * P t := by
    rw [← integral_const_mul]
    congr 1
    funext t
    ring
  have hbridge : (∫ t in Set.Ioo 0 T, φ t * P t)
      = ∫ t in Set.Ioo 0 T, φ t *
          weakPairingH1Zero Ω (g' t) (α.1.head hαne) w := by
    refine integral_congr_ae ?_
    refine Eventually.of_forall fun t => ?_
    show φ t * (∫ x in Ω, g' t x * iterDeriv w [α.1.head hαne] x)
      = φ t * weakPairingH1Zero Ω (g' t) (α.1.head hαne) w
    rw [weakPairingH1Zero_eq_integral_iterDeriv (i := α.1.head hαne)
      hw.contDiff hw.hasCompactSupport]
  calc (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, g t x * w x))
      = -((-1 : ℝ) ^ (m + 1) *
          ∫ t in Set.Ioo 0 T, φ t *
            (∫ x in Ω, v t x * iterDeriv w α.1.reverse x)) := hraw
    _ = -((-1 : ℝ) ^ (m + 1) *
          ∫ t in Set.Ioo 0 T, φ t * ((-1 : ℝ) ^ m * P t)) := by rw [hstep]
    _ = -((-1 : ℝ) ^ (m + 1) *
          ((-1 : ℝ) ^ m * ∫ t in Set.Ioo 0 T, φ t * P t)) := by rw [hfac]
    _ = -(((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m) *
          ∫ t in Set.Ioo 0 T, φ t * P t) := by ring
    _ = -((-1 : ℝ) * ∫ t in Set.Ioo 0 T, φ t * P t) := by rw [hsign]
    _ = -((-1 : ℝ) * ∫ t in Set.Ioo 0 T, φ t *
          weakPairingH1Zero Ω (g' t) (α.1.head hαne) w) := by rw [hbridge]
    _ = ∫ t in Set.Ioo 0 T, φ t *
          weakPairingH1Zero Ω (g' t) (α.1.head hαne) w := by ring

/-- **低阶交换性（类层版）**：`|α| ≤ m` 时，若 `gu`、`gv` 分别是 `u`、`v` 的 `α` 阶
弱导数代表，则 `gv` 是 `gu` 的时间弱导数（对 `C_c^∞` 试验）。

与 `hasWeakDerivTimeAgainst_deriv` 逐步相同，改动只在两处 `byParts` 的弱导数性来源。 -/
theorem hasWeakDerivTimeAgainst_repOf_deriv {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {gu gv : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (α : ↥(listsUpTo (n := n) m))
    (hgu : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      HasWeakDerivMulti (u t) α.1 (gu t))
    (hgv : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      HasWeakDerivMulti (v t) α.1 (gv t))
    (hderiv : HasWeakDerivTimeAgainst Ω T u v) :
    HasWeakDerivTimeAgainst Ω T gu gv := by
  classical
  intro φ hφ hcφ hsubφ w hw
  have hW₀cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv w α.1.reverse) :=
    contDiff_iterDeriv hw.contDiff α.1.reverse
  have hW₀c : HasCompactSupport (iterDeriv w α.1.reverse) :=
    hasCompactSupport_iterDeriv hw.hasCompactSupport α.1.reverse
  have hW₀s : tsupport (iterDeriv w α.1.reverse) ⊆ Ω :=
    (tsupport_iterDeriv_subset' α.1.reverse).trans hw.tsupport_subset
  have hc2 : ((-1 : ℝ) ^ α.1.length) * ((-1 : ℝ) ^ α.1.length) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨α.1.length, rfl⟩
  have hae1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (∫ x in Ω, gu t x * w x)
        = (-1 : ℝ) ^ α.1.length * (∫ x in Ω, u t x * iterDeriv w α.1.reverse x) := by
    filter_upwards [hgu] with t hgt
    have hbp := extHasWeakDerivMultiOn.integral_byParts α.1 (gu t)
      (extHasWeakDerivMultiOn.of_hasWeakDerivMulti hgt) w hw.contDiff hw.hasCompactSupport
      hw.tsupport_subset
    have h1 : ∫ x, u t x * iterDeriv w α.1.reverse x
        = ∫ x in Ω, u t x * iterDeriv w α.1.reverse x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hW₀s h)), mul_zero]).symm
    have h2 : ∫ x, gu t x * w x = ∫ x in Ω, gu t x * w x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport
          (fun h => hx (hw.tsupport_subset h)), mul_zero]).symm
    rw [h1, h2] at hbp
    calc (∫ x in Ω, gu t x * w x)
        = (-1 : ℝ) ^ α.1.length *
            ((-1 : ℝ) ^ α.1.length * (∫ x in Ω, gu t x * w x)) := by
          rw [← mul_assoc, hc2, one_mul]
      _ = (-1 : ℝ) ^ α.1.length *
            (∫ x in Ω, u t x * iterDeriv w α.1.reverse x) := by rw [← hbp]
  have hae2 : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (∫ x in Ω, v t x * iterDeriv w α.1.reverse x)
        = (-1 : ℝ) ^ α.1.length * (∫ x in Ω, gv t x * w x) := by
    filter_upwards [hgv] with t hgt
    have hbp := extHasWeakDerivMultiOn.integral_byParts α.1 (gv t)
      (extHasWeakDerivMultiOn.of_hasWeakDerivMulti hgt) w hw.contDiff hw.hasCompactSupport
      hw.tsupport_subset
    have h1 : ∫ x, v t x * iterDeriv w α.1.reverse x
        = ∫ x in Ω, v t x * iterDeriv w α.1.reverse x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hW₀s h)), mul_zero]).symm
    have h2 : ∫ x, gv t x * w x = ∫ x in Ω, gv t x * w x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport
          (fun h => hx (hw.tsupport_subset h)), mul_zero]).symm
    rwa [h1, h2] at hbp
  have hstep1 : (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, gu t x * w x))
      = (-1 : ℝ) ^ α.1.length * (∫ t in Set.Ioo 0 T, deriv φ t *
          (∫ x in Ω, u t x * iterDeriv w α.1.reverse x)) := by
    calc (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, gu t x * w x))
        = ∫ t in Set.Ioo 0 T, deriv φ t *
            ((-1 : ℝ) ^ α.1.length * (∫ x in Ω, u t x * iterDeriv w α.1.reverse x)) := by
          refine integral_congr_ae ?_
          filter_upwards [hae1] with t ht
          rw [ht]
      _ = (-1 : ℝ) ^ α.1.length * (∫ t in Set.Ioo 0 T, deriv φ t *
            (∫ x in Ω, u t x * iterDeriv w α.1.reverse x)) := by
          rw [← integral_const_mul]
          congr 1
          funext t
          ring
  have hstep2 : (∫ t in Set.Ioo 0 T, φ t * (∫ x in Ω, v t x * iterDeriv w α.1.reverse x))
      = (-1 : ℝ) ^ α.1.length * (∫ t in Set.Ioo 0 T, φ t *
          (∫ x in Ω, gv t x * w x)) := by
    calc (∫ t in Set.Ioo 0 T, φ t * (∫ x in Ω, v t x * iterDeriv w α.1.reverse x))
        = ∫ t in Set.Ioo 0 T, φ t *
            ((-1 : ℝ) ^ α.1.length * (∫ x in Ω, gv t x * w x)) := by
          refine integral_congr_ae ?_
          filter_upwards [hae2] with t ht
          rw [ht]
      _ = (-1 : ℝ) ^ α.1.length * (∫ t in Set.Ioo 0 T, φ t *
            (∫ x in Ω, gv t x * w x)) := by
          rw [← integral_const_mul]
          congr 1
          funext t
          ring
  have htime := hderiv φ hφ hcφ hsubφ (iterDeriv w α.1.reverse) ⟨hW₀cd, hW₀c, hW₀s⟩
  calc (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, gu t x * w x))
      = (-1 : ℝ) ^ α.1.length * (∫ t in Set.Ioo 0 T, deriv φ t *
          (∫ x in Ω, u t x * iterDeriv w α.1.reverse x)) := hstep1
    _ = (-1 : ℝ) ^ α.1.length * (-(∫ t in Set.Ioo 0 T, φ t *
          (∫ x in Ω, v t x * iterDeriv w α.1.reverse x))) := by rw [htime]
    _ = (-1 : ℝ) ^ α.1.length * (-((-1 : ℝ) ^ α.1.length * (∫ t in Set.Ioo 0 T, φ t *
          (∫ x in Ω, gv t x * w x)))) := by rw [hstep2]
    _ = -(∫ t in Set.Ioo 0 T, φ t * (∫ x in Ω, gv t x * w x)) := by
        rw [mul_neg, ← mul_assoc, hc2, one_mul]

end ch05s09

end LeanProject.PDE
