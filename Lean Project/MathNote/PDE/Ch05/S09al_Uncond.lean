import MathNote.PDE.Ch05.S09ak_JM

/-!
# §5.9 定理 4 的**无条件版**：换装配（`S09al`）

对应 LaTeX：`contents/Chapter-05/section-09.tex`，`theorem:ch05-更好空间映射`。

## 一、本文件要解决什么

`Ch05/S09ag_Transport.lean` 的 `betterSpaceMap_jet` 在射流编码下证明了定理 4 的
(i)+(ii)，但带四条**陈述层**假设：

* `hujoint`／`hvjoint`：`AEStronglyMeasurable (uncurry (fun t x => D.op (u t) x)) (μ ⊗ ν)`；
* `hurep`／`hvrep`：`AEStronglyMeasurable (uncurry (hmzDerivRep … α)) (μ ⊗ ν)`。

`S09ak_JM.lean` 已说明这四条**不能**由类层资料推出（逐切片 a.e. 相等升不成乘积 a.e.
相等；`hmzDerivRep` 是 `Classical.choose`）。本文件按 `S09ak` 第三节给出的路线
**换装配**：不是推出这四条，而是把它们从签名里去掉，改用类层数据 + 规范化代表。

## 二、路线（三步）

**Step 1（规范化代表）**：用 `exists_jointlyMeasurable_rep_extOp` 取联合可测的 `g`
（切片 a.e. 等于 `D.op (u t)`），对 `g` 证 `MemL2HmZeroTime Set.univ T (m+2) g`。
其第 4 个合取项**正是桥的结论**，不需要 `hujoint`；其余三项由 `MemWkp0On`／`hmENorm`
的 a.e.-不变性从容器的原代表搬过来。

**Step 2（`hurep`／`hvrep` 换成类层 A 项）**：`betterSpaceMap_zeroTrace_of_V` 只需要
`MemL2HmZeroTime` 与类值族 `V`；`hurep`／`hvrep` 只出现在 `betterSpaceMap_LMInput`
这条**代表路线**上，本文件不走它，因此 `V` 与它的三条性质作为类层输入进入
`betterSpaceMap_unconditional_of_V`。把 `V` 的存在性也证成（Lions–Magenes 解析内核）
已由 `S09am_V.lean`、`S09an_VFinal.lean` 完成；当时的五步搬运见下文第四节（路线登记）。

**Step 3（搬回原代表）**：关键观察是 **`betterSpaceMap_assembly` 只用
`MemL2HmZeroTime` 的第一个合取项**（a.e. `MemWkp0On`）；第 2、3、4 个合取项在它的
证明里一次都没用到，只是被签名逼着补的。本文件把组装步重写为
`betterSpaceMap_assembly_ae`：假设只要 `∀ᵐ t, MemWkp0On 2 (m+2) Ω (u t)`，
结论不变。于是可以直接对**原代表** `u := fun t => D.op (u t)` 做组装，
返回的 `F` 在 a.e. `t` 处**逐字等于** `D.op (u t)`，即 `u =ᵐ F` 是组装自带的
（`BetterSpaceMapAssembly.betterSpaceMap_assembly` 里 `ut t = u t` 的好时刻构造），
不需要任何「乘积 a.e. 相等」的升级。

## 三、交付

| 内容 | Lean 声明 |
|---|---|
| `W^{k,p}` 在 a.e. 相等下的不变性 | `memWkpOn_congr_ae` |
| `W^{k,p}_0` 在 a.e. 相等下的不变性 | `memWkp0On_congr_ae` |
| `H^k` 在 a.e. 相等下的不变性 | `memHkOn_congr_ae` |
| `hmENorm` 的 a.e.-不变性 | `hmENorm_congr_ae` |
| `h1ZeroENorm` 的 a.e.-不变性 | `h1ZeroENorm_congr_ae` |
| `h1ZeroLp` 的 a.e.-相容 | `h1ZeroLp_congr_ae` |
| 规范化代表的 `MemL2HmZeroTime` | `memL2HmZeroTime_repOf` |
| 组装步（去掉第 2–4 合取项） | `betterSpaceMap_assembly_ae` |
| 零迹实例化（同上） | `betterSpaceMap_zeroTrace_of_V_ae` |
| 定理 4（无 `hujoint`/`hvjoint`/`hurep`/`hvrep`；`V` 为类层输入） | `betterSpaceMap_unconditional_of_V` |

**注意**：`betterSpaceMap_unconditional_of_V` 的签名里仍然有类层输入 `V` 与它的三条性质
（连续性、a.e. 弱导数性、极大值估计）。这不是可测性假设，而是 Evans 定理 4 的**解析内核**
（Lions–Magenes：逐 `α` 的 `L²` 值连续代表元）；四条代表层可测性假设已全部消除。

## 四、当时的剩余缺口（已由 `S09an_VFinal.lean` 关闭；路线登记）

`betterSpaceMap_unconditional_of_V` 的签名里仍有一个**类层**输入 `V` 与它的三条性质。
这不是可测性假设，而是 Evans 定理 4 的解析内核（Lions–Magenes：逐 `α` 的 `L²` 值连续
代表元）。把 `V` 的存在性也证成，需要把 `TimeCalculus/BetterSpaceMapFinal.betterSpaceMap_LMInput`
的论证从 `MemL2HmZeroTimeMeas`（含不可证的 B 项）改到
「`MemL2HmZeroTime` 的前三项 + A 项」上；具体分五步：

1. **逐阶规范化代表**（约 120 行）：对每个 `α : ↥(listsUpTo (m+2))`，把
   `ProdMeas.exists_jointlyMeasurable_rep` 作用在
   `MemLpTime 2 T (fun t => h1ZeroLpVol (extWcurve D u α t))`（`extWcurve_memLpTime`）
   上得联合可测的 `g_α`，再证 `MemL2H1ZeroTime Set.univ T g_α`。它的五个合取项分别是：
   a.e. `MemWkp0On 2 1`（`memWkp0On_iterDeriv` + 第 1 节的 a.e.-不变性）、
   `t ↦ ‖g_α(t)‖_{H^1_0}` 的 `L²` 可积（`h1ZeroENorm_hmzDerivRep_le_hmENorm` + `hLpJu`）、
   零阶类强可测（A 项 `hmeasJu`）、`uncurry g_α` 联合可测（桥）、
   一阶偏导类强可测（A 项 + 弱导数唯一性）；
2. **`v` 侧规范化**（约 150 行）：把 `hmzHneg1Rep`（`Classical.choose` 代表）换成显式泛函
   `fun w => -weakPairingH1Zero (h1ZeroLp (g'_{α.tail} t)) α.head w`，重建
   `MemL2Hneg1Time` 的四个合取项（前两项是范数界，第三项由内积对 `w` 的连续性给出，
   第四项由 `ospVStarRepWeakPairing` 的连续性与 `L²` 值强可测性复合得到）；
3. **临界阶时间弱导数**（约 250 行）：`hasWeakDerivTime_iterDeriv_raw` 与
   `hasWeakDerivTime_iterDeriv_tail` 的类层变体（两者的证明只用 `hu.1`，改动机械），
   再把 `hasWeakDerivTime_functional_of_memWkp0On` 实例化到 `u := g_α`：它的 `hu_meas`
   由桥给、`hg_meas` 由第 2 项给、`hkey` 由前一条变体给；
4. **逐 `α` 套 `moreCalculus`**（约 80 行）：`V α t := h1ZeroLp (ut_α (clamp t))`，
   连续性由 `MemCTimeL2` 加截断给出，a.e. 弱导数性由 `moreCalculus` 的 `u =ᵐ ut` 给；
5. **极大值估计**（约 100 行）：`h1ZeroENorm (g_α)` 与 `hneg1ENorm (v_α)` 分别用
   `hmENorm (m+2)(ū)`、`hmENorm m (v̄)` 控制；两块砖（`h1ZeroENorm_hmzDerivRep_le_hmENorm`、
   `hneg1ENorm_hmzHneg1Rep_le`）已存在，只需 a.e. 版本。

**为什么不能直接复用 `betterSpaceMap_LMInput`**：它吃 `MemL2HmZeroTimeMeas`，其中最关键的
B 项（`Function.uncurry (hmzDerivRep … α)` 的联合可测性）约束的是 `Classical.choose`
选出的代表。`S09ak` 第一节已论证该项不可由类层资料推出，`S09al` 第二节则说明：
**只要把代表换成桥给的联合可测代表，同一个论证就全部通过**——差的就是上面五步的搬运。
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

/-! ## 1. 弱导数与 Sobolev 谓词在 a.e. 相等下的不变性

这一节补的是库内缺的基础设施：`MemWkpOn`／`MemWkp0On`／`MemHkOn`／`hmENorm`／
`h1ZeroENorm` 都只依赖函数在 `volume` 下的 a.e. 类。唯一的起点是已有的
`wkpENorm_congr_ae`（`WeakDeriv/SobolevInfty.lean`）与
`HasWeakDerivMulti.ae_eq_of_ae_eq`（同文件）。 -/

/-- **一阶弱导数对函数 a.e. 相等不变**（代表元保持不变）。

`HasWeakDeriv` 的定义是「`u`、`g` 局部可积 + 对一切试验函数的分部积分恒等式」，
两条都只依赖 `u` 的 a.e. 类，故 `u =ᵐ v` 时同一 `g` 仍是 `v` 的弱导数。 -/
theorem hasWeakDeriv_congr_ae {u v g : E → ℝ} {i : Fin n}
    (huv : u =ᵐ[Vol] v) (h : HasWeakDeriv u g i) : HasWeakDeriv v g i := by
  refine ⟨h.1.congr huv, h.2.1, ?_⟩
  intro φ hφ hc
  rw [← h.integral_eq_neg hφ hc]
  refine integral_congr_ae ?_
  filter_upwards [huv] with x hx
  rw [hx]

/-- **`W^{k,p}` 在函数 a.e. 相等下不变**。

零阶的弱导数代表要求**逐字**等于函数本身（`HasWeakDerivMulti u [] g` 即 `g = u`），
故 `[]` 阶必须把代表换成 `v` 本身；高阶用 `hasWeakDeriv_congr_ae` 逐层搬运
（`HasWeakDerivMulti` 的归纳定义）。 -/
theorem memWkpOn_congr_ae {p : ℝ≥0∞} {k : ℕ} {Ω : Set E} {u v : E → ℝ}
    (huv : u =ᵐ[Vol] v) : MemWkpOn p k Ω u ↔ MemWkpOn p k Ω v := by
  have key : ∀ (a b : E → ℝ), a =ᵐ[Vol] b → ∀ (is : MultiIndex n) (g : E → ℝ),
      HasWeakDerivMulti a is g → ∃ g', HasWeakDerivMulti b is g' ∧
        g' =ᵐ[Vol] g := by
    intro a b hab is
    induction is with
    | nil =>
        intro g hg
        exact ⟨b, rfl, by rw [show g = a from hg]; exact hab.symm⟩
    | cons i is ih =>
        intro g hg
        obtain ⟨h₀, hh₀, hg₀⟩ := hg
        obtain ⟨h₀', hh₀', heq⟩ := ih h₀ hh₀
        exact ⟨g, ⟨h₀', hh₀', hasWeakDeriv_congr_ae heq.symm hg₀⟩, EventuallyEq.refl _ g⟩
  constructor
  · intro hu is his
    obtain ⟨g, hg, hl⟩ := hu is his
    obtain ⟨g', hg', heq⟩ := key u v huv is g hg
    exact ⟨g', hg', MemLp.ae_eq (ae_restrict_of_ae heq.symm) hl⟩
  · intro hv is his
    obtain ⟨g, hg, hl⟩ := hv is his
    obtain ⟨g', hg', heq⟩ := key v u huv.symm is g hg
    exact ⟨g', hg', MemLp.ae_eq (ae_restrict_of_ae heq.symm) hl⟩

/-- **`H^k(Ω)` 在函数 a.e. 相等下不变**（`MemHkOn` 就是 `MemWkpOn 2 k`）。 -/
theorem memHkOn_congr_ae {k : ℕ} {Ω : Set E} {u v : E → ℝ} (huv : u =ᵐ[Vol] v) :
    MemHkOn k Ω u ↔ MemHkOn k Ω v :=
  memWkpOn_congr_ae huv

/-- **`W^{k,p}_0(Ω)` 在函数 a.e. 相等下不变**。

`MemWkp0On` 的定义自带试验函数逼近列 `uₘ`；把同一个列用于 `v` 即可：
对每个 `|α| ≤ k`，`v` 的弱导数代表 `g₁` 与 `u` 的弱导数代表 `g₀` 只差一个零测集
（`HasWeakDerivMulti.ae_eq_of_ae_eq`），而 `eLpNorm` 对 a.e. 相等不变。 -/
theorem memWkp0On_congr_ae {p : ℝ≥0∞} {k : ℕ} {Ω : Set E} {u v : E → ℝ}
    (huv : u =ᵐ[Vol] v) : MemWkp0On p k Ω u ↔ MemWkp0On p k Ω v := by
  have hW := memWkpOn_congr_ae (p := p) (k := k) (Ω := Ω) huv
  constructor
  · rintro ⟨hWu, uₘ, htest, hconv⟩
    refine ⟨hW.mp hWu, uₘ, htest, fun α hα => ?_⟩
    obtain ⟨g₀, hg₀, htend⟩ := hconv α hα
    obtain ⟨g₁, hg₁, -⟩ := hW.mp hWu α hα
    have hgg : g₀ =ᵐ[Vol] g₁ := HasWeakDerivMulti.ae_eq_of_ae_eq huv hg₀ hg₁
    have hgg' : g₀ =ᵐ[volume.restrict Ω] g₁ := ae_restrict_of_ae hgg
    refine ⟨g₁, hg₁, ?_⟩
    have hfun : (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g₁ x) p
          (volume.restrict Ω))
        = fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g₀ x) p (volume.restrict Ω) :=
      funext fun m => eLpNorm_congr_ae
        ((EventuallyEq.refl _ (fun x => iterDeriv (uₘ m) α x)).sub hgg'.symm)
    rw [hfun]
    exact htend
  · rintro ⟨hWv, uₘ, htest, hconv⟩
    refine ⟨hW.mpr hWv, uₘ, htest, fun α hα => ?_⟩
    obtain ⟨g₀, hg₀, htend⟩ := hconv α hα
    obtain ⟨g₁, hg₁, -⟩ := hW.mpr hWv α hα
    have hgg : g₀ =ᵐ[Vol] g₁ := HasWeakDerivMulti.ae_eq_of_ae_eq huv.symm hg₀ hg₁
    have hgg' : g₀ =ᵐ[volume.restrict Ω] g₁ := ae_restrict_of_ae hgg
    refine ⟨g₁, hg₁, ?_⟩
    have hfun : (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g₁ x) p
          (volume.restrict Ω))
        = fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g₀ x) p (volume.restrict Ω) :=
      funext fun m => eLpNorm_congr_ae
        ((EventuallyEq.refl _ (fun x => iterDeriv (uₘ m) α x)).sub hgg'.symm)
    rw [hfun]
    exact htend

/-- **`hmENorm` 只依赖 a.e. 类**（`sSup` 的两个定义集合同为 `wkpENorm` 的像）。 -/
theorem hmENorm_congr_ae {m : ℕ} {Ω : Set E} {u v : E → ℝ} (huv : u =ᵐ[Vol] v) :
    hmENorm Ω m u = hmENorm Ω m v := by
  have hiff := memHkOn_congr_ae (k := m) (Ω := Ω) huv
  unfold hmENorm
  congr 1
  ext r
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨hiff.mp h, wkpENorm_congr_ae _ _ huv⟩
  · rintro ⟨h, rfl⟩
    exact ⟨hiff.mpr h, wkpENorm_congr_ae _ _ huv.symm⟩

/-- **`h1ZeroENorm` 只依赖 a.e. 类**（同 `hmENorm_congr_ae`，载体换成 `MemWkp0On 2 1`）。 -/
theorem h1ZeroENorm_congr_ae {Ω : Set E} {u v : E → ℝ} (huv : u =ᵐ[Vol] v) :
    h1ZeroENorm Ω u = h1ZeroENorm Ω v := by
  have hiff := memWkp0On_congr_ae (p := 2) (k := 1) (Ω := Ω) huv
  unfold h1ZeroENorm
  congr 1
  ext r
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨hiff.mp h, wkpENorm_congr_ae _ _ huv⟩
  · rintro ⟨h, rfl⟩
    exact ⟨hiff.mpr h, wkpENorm_congr_ae _ _ huv.symm⟩

/-- **`h1ZeroLp` 对测度上的 a.e. 相等相容**（两个函数都须属 `L²(Ω)`）。 -/
theorem h1ZeroLp_congr_ae {Ω : Set E} {f g : E → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) (h : f =ᵐ[volume.restrict Ω] g) :
    h1ZeroLp Ω f = h1ZeroLp Ω g := by
  rw [h1ZeroLp_eq_toLp hf, h1ZeroLp_eq_toLp hg]
  exact MemLp.toLp_congr hf hg h

/-- **`t ↦ ‖u(t)‖_{H^m}` 的 `L²` 可积性只依赖逐时刻的 a.e. 类**。 -/
theorem memLp_hmENorm_congr_ae {m : ℕ} {Ω : Set E} {T : ℝ} {u v : ℝ → E → ℝ}
    (h : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), u t =ᵐ[Vol] v t)
    (hv : MemLp (fun t => (hmENorm Ω m (v t)).toReal) 2
      (volume.restrict (Set.Ioo 0 T))) :
    MemLp (fun t => (hmENorm Ω m (u t)).toReal) 2 (volume.restrict (Set.Ioo 0 T)) :=
  MemLp.ae_eq (h.mono fun t ht => by
    show (hmENorm Ω m (v t)).toReal = (hmENorm Ω m (u t)).toReal
    rw [hmENorm_congr_ae ht]) hv

/-- **`t ↦ [u(t)]` 的强可测性只依赖逐时刻的 a.e. 类**。 -/
theorem aestronglyMeasurable_h1ZeroLp_congr_ae {Ω : Set E} {T : ℝ} {u v : ℝ → E → ℝ}
    (h : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), u t =ᵐ[volume.restrict Ω] v t)
    (hu : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemLp (u t) 2 (volume.restrict Ω))
    (hv : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemLp (v t) 2 (volume.restrict Ω))
    (hmeas : AEStronglyMeasurable (fun t => h1ZeroLp Ω (v t))
      (volume.restrict (Set.Ioo 0 T))) :
    AEStronglyMeasurable (fun t => h1ZeroLp Ω (u t)) (volume.restrict (Set.Ioo 0 T)) :=
  hmeas.congr (by
    filter_upwards [h, hu, hv] with t ht htu htv
    exact (h1ZeroLp_congr_ae htu htv ht).symm)

/-! ## 2. Step 1：规范化代表

用 `S09ak.exists_jointlyMeasurable_rep_extOp` 取联合可测的 `g`（切片 a.e. 等于
`D.op (u t)`），对 `g` 证 `MemL2HmZeroTime`。第 4 个合取项就是桥的结论，不需要
`hujoint`；其余三项由第 1 节的 a.e.-不变性从容器的原代表搬过来。

`S09ak` 文件头第三节 Step 1 说的就是这一条；它把「`hujoint` 不可证」这个阻塞
换成「换一个代表」，因为 `MemL2HmZeroTime` 的其余合取项也全是 a.e.-不变的。 -/

/-- **Step 1（`ū` 侧）**：`g t` 在每片 `t` 上 a.e. 等于 `D.op (u t)` 时，
`g` 属于 `L²(0,T;H^{m+2}_0(ℝⁿ))`（含联合可测性）。

四项逐一：

1. a.e. `t`：`MemWkp0On 2 (m+2) Set.univ (g t)`——由 `memWkp0On_extOp_W`（对**每个** `t`
   成立）经 `memWkp0On_congr_ae` 搬过来；
2. `t ↦ ‖g(t)‖_{H^{m+2}} ∈ L²`——由 `memLp_hmENorm_extOp_of_jets` 经
   `memLp_hmENorm_congr_ae` 搬过来；
3. `t ↦ [g(t)]` 强可测——由 `aestronglyMeasurable_h1ZeroLp_extOp_W` 经
   `aestronglyMeasurable_h1ZeroLp_congr_ae` 搬过来；
4. `uncurry g` 联合可测——这是**假设**（桥给的结论），不是要证的 `hujoint`。 -/
theorem memL2HmZeroTime_repOf [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {u : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (hmeasJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Ju t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Ju t).jet β.1)))
    (g : ℝ → E → ℝ)
    (hg : AEStronglyMeasurable (Function.uncurry g)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.univ : Set E))))
    (hgae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (fun x => g t x) =ᵐ[(volume : Measure E)] (fun x => D.op (u t) x)) :
    MemL2HmZeroTime (Set.univ : Set E) T (m + 1 + 1) g := by
  classical
  set μ : Measure ℝ := volume.restrict (Set.Ioo 0 T) with hμ
  -- 容器侧（对每个 `t` 成立）的三项
  have hW : ∀ t, MemWkp0On 2 (m + 1 + 1) Set.univ (D.op (u t)) := fun t =>
    memWkp0On_extOp_W D hUb hC1 (Ju t).extMemWkpOnLoc
  have hA : ∀ α : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable
        (fun t => h1ZeroLp Set.univ
          (hmzDerivRep Set.univ (m + 1 + 1) (fun t => D.op (u t)) α t)) μ :=
    aestronglyMeasurable_hmzDerivRep_extOp_W D hUb hC1 Ju hmeasJu
  have hLp : MemLp (fun t => (hmENorm Set.univ (m + 1 + 1) (D.op (u t))).toReal) 2 μ :=
    memLp_hmENorm_extOp_of_jets D hUb hC1 Ju hLpJu hA
  have hmeas1 : AEStronglyMeasurable (fun t => h1ZeroLp Set.univ (D.op (u t))) μ :=
    aestronglyMeasurable_h1ZeroLp_extOp_W D hUb hC1 Ju hmeasJu
  -- 逐片 a.e. 相等推出需要的三条（第 4 条直接是 `hg`）
  have hslice : ∀ᵐ t ∂μ, (fun x => g t x) =ᵐ[volume.restrict (Set.univ : Set E)]
      (fun x => D.op (u t) x) := by
    filter_upwards [hgae] with t ht
    rwa [Measure.restrict_univ]
  have hmem_g : ∀ᵐ t ∂μ, MemWkp0On 2 (m + 1 + 1) Set.univ (g t) := by
    filter_upwards [hgae] with t ht
    exact (memWkp0On_congr_ae ht).mpr (hW t)
  have hmemLp_g : ∀ᵐ t ∂μ, MemLp (g t) 2 (volume.restrict (Set.univ : Set E)) :=
    hmem_g.mono fun t ht => MemWkpOn.memLp ht.toMemWkpOn
  have hmemLp_u : ∀ᵐ t ∂μ, MemLp (D.op (u t)) 2 (volume.restrict (Set.univ : Set E)) :=
    Filter.Eventually.of_forall fun t => MemWkpOn.memLp (hW t).toMemWkpOn
  refine ⟨hmem_g, ?_, ?_, ?_⟩
  · -- 第 2 项：`t ↦ ‖g(t)‖_{H^{m+2}}` 的 `L²` 可积性
    refine memLp_hmENorm_congr_ae (Ω := Set.univ) ?_ hLp
    filter_upwards [hgae] with t ht
    exact ht
  · -- 第 3 项：`t ↦ [g(t)]` 强可测
    exact aestronglyMeasurable_h1ZeroLp_congr_ae (Ω := Set.univ) hslice hmemLp_g hmemLp_u hmeas1
  · -- 第 4 项：联合可测性（桥的结论）
    show AEStronglyMeasurable (Function.uncurry g)
      (μ.prod (volume.restrict (Set.univ : Set E)))
    exact hg

/-- **Step 1（`v̄` 侧）**：与 `memL2HmZeroTime_repOf` 相同的搬运，阶数换成 `m`。 -/
theorem memL2HmZeroTime_repOf_V [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {v : ℝ → E → ℝ}
    (Jv : (t : ℝ) → ExtWkpJet 2 m D.U (v t))
    (hmeasJv : ∀ β : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Jv t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJv : ∀ β : ↥(listsUpTo (n := n) m),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Jv t).jet β.1)))
    (g : ℝ → E → ℝ)
    (hg : AEStronglyMeasurable (Function.uncurry g)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.univ : Set E))))
    (hgae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (fun x => g t x) =ᵐ[(volume : Measure E)] (fun x => D.op (v t) x)) :
    MemL2HmZeroTime (Set.univ : Set E) T m g := by
  classical
  set μ : Measure ℝ := volume.restrict (Set.Ioo 0 T) with hμ
  have hW : ∀ t, MemWkp0On 2 m Set.univ (D.op (v t)) := fun t =>
    memWkp0On_extOp D (v t) (extOp_memWkpOn_V_mem D hUb hC1 (Jv t).extMemWkpOnLoc)
  have hA : ∀ α : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable
        (fun t => h1ZeroLp Set.univ
          (hmzDerivRep Set.univ m (fun t => D.op (v t)) α t)) μ :=
    aestronglyMeasurable_hmzDerivRep_extOp_V D hUb hC1 Jv hmeasJv
  have hLp : MemLp (fun t => (hmENorm Set.univ m (D.op (v t))).toReal) 2 μ :=
    memLp_hmENorm_extOp_of_jets_V D hUb hC1 Jv hLpJv hA
  have hmeas1 : AEStronglyMeasurable (fun t => h1ZeroLp Set.univ (D.op (v t))) μ :=
    aestronglyMeasurable_h1ZeroLp_extOp_V D hUb hC1 Jv hmeasJv
  have hslice : ∀ᵐ t ∂μ, (fun x => g t x) =ᵐ[volume.restrict (Set.univ : Set E)]
      (fun x => D.op (v t) x) := by
    filter_upwards [hgae] with t ht
    rwa [Measure.restrict_univ]
  have hmem_g : ∀ᵐ t ∂μ, MemWkp0On 2 m Set.univ (g t) := by
    filter_upwards [hgae] with t ht
    exact (memWkp0On_congr_ae ht).mpr (hW t)
  have hmemLp_g : ∀ᵐ t ∂μ, MemLp (g t) 2 (volume.restrict (Set.univ : Set E)) :=
    hmem_g.mono fun t ht => MemWkpOn.memLp ht.toMemWkpOn
  have hmemLp_u : ∀ᵐ t ∂μ, MemLp (D.op (v t)) 2 (volume.restrict (Set.univ : Set E)) :=
    Filter.Eventually.of_forall fun t => MemWkpOn.memLp (hW t).toMemWkpOn
  refine ⟨hmem_g, ?_, ?_, ?_⟩
  · refine memLp_hmENorm_congr_ae (Ω := Set.univ) ?_ hLp
    filter_upwards [hgae] with t ht
    exact ht
  · exact aestronglyMeasurable_h1ZeroLp_congr_ae (Ω := Set.univ) hslice hmemLp_g hmemLp_u hmeas1
  · show AEStronglyMeasurable (Function.uncurry g)
      (μ.prod (volume.restrict (Set.univ : Set E)))
    exact hg

/-! ## 3. Step 3：组装步不再需要 `MemL2HmZeroTime` 的第 2–4 个合取项

`BetterSpaceMapAssembly.betterSpaceMap_assembly` 的证明只用到
`hu.1 : ∀ᵐ t, MemWkp0On 2 (m+2) Ω (u t)`；第 2（`L²` 可积）、第 3（零阶类强可测）、
第 4（联合可测）三个合取项在证明主体里**一次也没出现**。本节的
`betterSpaceMap_assembly_ae` 把签名换成只有第一个合取项，证明与原件逐步相同
（唯一的改动是 `hu.1` → `hu_ae`）。

这样做的意义：可以直接对**原代表** `u := fun t => D.op (u t)` 做组装，
返回的 `F` 在 a.e. `t` 处**逐字等于** `D.op (u t)`（原件里 `ut t = u t` 是好点处的
定义式），于是结论里的 `(fun t => D.op (u t)) =ᵐ F` 由组装本身给出，
**不需要**「逐切片 a.e. 相等 ⟹ 乘积 a.e. 相等」这一步——那正是 `hujoint` 卡住的地方。 -/


/-- **组装步（去掉第 2–4 个合取项）**：只要 `u` 在 a.e. `t` 处属于 `W^{m+2}_0(Ω)`，
且逐 `α` 的连续代表元 `V α` 满足 a.e. 弱导数性、逐点相容性与极大值估计，
就存在 `ut` 使 `MemCTimeHm Ω T (m+1) ut`、`u =ᵐ ut`，且 `ut` 满足定理 4 的界。

与 `BetterSpaceMapAssembly.betterSpaceMap_assembly` 的陈述只差一个假设：
`hu : MemL2HmZeroTime Ω T (m+2) u` 换成
`hu_ae : ∀ᵐ t, MemWkp0On 2 (m+2) Ω (u t)`；证明逐步相同（原件只用 `hu.1`）。 -/
theorem betterSpaceMap_assembly_ae {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {m : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemWkp0On 2 (m + 2) Ω (u t))
    (V : ↥(listsUpTo (n := n) (m + 1)) → ℝ → L2 Ω)
    (hVcont : ∀ α : ↥(listsUpTo (n := n) (m + 1)), Continuous (V α))
    (hVderiv : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ∀ α : ↥(listsUpTo (n := n) (m + 1)),
        ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, HasWeakDerivMulti (u t) α.1 g ∧
          g =ᵐ[volume.restrict Ω] ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ))
    (hVcompat' : ∀ t ∈ Set.Icc 0 T,
      WithLp.toLp 2 (fun α : ↥(listsUpTo (n := n) (m + 1)) => V α t) ∈ hmzSub Ω (m + 1))
    (hVbound : ∃ C : ℝ, 0 < C ∧ ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      ∀ t ∈ Set.Icc 0 T,
        ‖V α t‖ ≤
          C * ((eLpNorm (fun τ => (hmENorm Ω (m + 2) (u τ)).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal +
              (eLpNorm (fun τ => (hmENorm Ω m (v τ)).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal)) :
    ∃ ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      MemCTimeHm Ω T (m + 1) ut ∧
        u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut ∧
        ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T,
          (hmENorm Ω (m + 1) (ut t)).toReal ≤
            C * ((eLpNorm (fun τ => (hmENorm Ω (m + 2) (u τ)).toReal) 2
                  (volume.restrict (Set.Ioo 0 T))).toReal +
                (eLpNorm (fun τ => (hmENorm Ω m (v τ)).toReal) 2
                  (volume.restrict (Set.Ioo 0 T))).toReal) := by
  classical
  -- 记号：目标估计的右端括号与「好时刻」谓词
  set S : ℝ := (eLpNorm (fun τ => (hmENorm Ω (m + 2) (u τ)).toReal) 2
        (volume.restrict (Set.Ioo 0 T))).toReal +
      (eLpNorm (fun τ => (hmENorm Ω m (v τ)).toReal) 2
        (volume.restrict (Set.Ioo 0 T))).toReal with hS
  -- 「好时刻」用**零迹**成员性 `MemWkp0On 2 (m+1)`（`hut_mem` 只能给 `MemHkOn`，
  -- 而 `hmzImgFun` 必须吃 `MemWkp0On`，见 README 第 74 条）
  set Good : ℝ → Prop := fun t =>
    t ∈ Set.Icc 0 T ∧ MemWkp0On 2 (m + 1) Ω (u t) ∧
      ∀ α : ↥(listsUpTo (n := n) (m + 1)),
        ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, HasWeakDerivMulti (u t) α.1 g ∧
          g =ᵐ[volume.restrict Ω] ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
    with hGood
  -- 类层 witness：每个 `t` 处诸 `V α t` 来自同一个 `H^{m+1}_0` 函数
  let compat : ∀ t ∈ Set.Icc 0 T, HmSubmodule Ω (m + 1) :=
    fun t ht => Classical.choose (hmzSub_mem_iff.mp (hVcompat' t ht))
  have compat_spec : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
      hmzImgFun Ω (m + 1) (compat t ht).1 (compat t ht).2
        = WithLp.toLp 2 (fun α : ↥(listsUpTo (n := n) (m + 1)) => V α t) :=
    fun t ht => Classical.choose_spec (hmzSub_mem_iff.mp (hVcompat' t ht))
  -- 组装的 `ut`
  let ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t =>
    if hg : Good t then u t
    else if ht : t ∈ Set.Icc 0 T then (compat t ht).1 else 0
  -- 好时刻：`ut t = u t`
  have hut_good : ∀ t, Good t → ut t = u t := by
    intro t h
    show (if hg : Good t then u t
      else if ht : t ∈ Set.Icc 0 T then (compat t ht).1 else 0) = u t
    rw [dite_eq_left h]
  -- 坏时刻（但 `t ∈ [0,T]`）：取 `hVcompat'` 给出的相容函数
  have hut_bad : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T), ¬ Good t →
      ut t = (compat t ht).1 := by
    intro t ht h
    show (if hg : Good t then u t
      else if ht' : t ∈ Set.Icc 0 T then (compat t ht').1 else 0) = (compat t ht).1
    rw [dite_eq_right h, dite_eq_left ht]
  -- `[0,T]` 外：`ut t = 0`
  have hut_out : ∀ (t : ℝ), ¬ Good t → t ∉ Set.Icc 0 T → ut t = 0 := by
    intro t h hout
    show (if hg : Good t then u t
      else if ht' : t ∈ Set.Icc 0 T then (compat t ht').1 else 0) = 0
    rw [dite_eq_right h, dite_eq_right hout]
  -- `ut` 的逐点成员性，与 `ut` **联合**定义（见模块 docstring）
  let ut0 : ∀ t, MemWkp0On 2 (m + 1) Ω (ut t) := fun t => by
    by_cases hg : Good t
    · -- 好点：`ut t = u t`，把 `MemWkp0On 2 (m+2)` 降阶
      rw [hut_good t hg]
      exact hg.2.1
    · by_cases ht : t ∈ Set.Icc 0 T
      · -- 坏点：直接取 `compat t ht` 的成员性证明
        rw [hut_bad t ht hg]
        exact (compat t ht).2
      · -- `[0,T]` 外：零函数属于 `W^{m+1,2}_0`
        rw [hut_out t hg ht]
        exact memWkp0On_of_testFunction
          ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport_zero]⟩
  -- 好时刻是 a.e. 的
  have hae_good : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), Good t := by
    filter_upwards [hu_ae, hVderiv, ae_restrict_mem (measurableSet_Ioo)] with t hmem hder ht
    exact ⟨Set.Ioo_subset_Icc_self ht,
      MemWkp0On.mono (show m + 1 ≤ m + 2 by omega) hmem, hder⟩
  -- a.e. 等式
  have hae_eq : u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut := by
    filter_upwards [hae_good] with t ht
    exact (hut_good t ht).symm
  -- 每个 `t` 处 `ut t ∈ H^{m+1}`（`MemWkp0On ⟹ MemWkpOn = MemHkOn`，正方向）
  have hut_mem : ∀ t, MemHkOn (m + 1) Ω (ut t) := fun t => (ut0 t).toMemWkpOn
  -- 关键：`ut t` 在 `HmHilb` 中的像就是 `toLp (fun α => V α t)`
  have hut_img : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
      hmzImgFun Ω (m + 1) (ut t) (ut0 t) = WithLp.toLp 2 (fun α => V α t) := by
    intro t ht
    by_cases hg : Good t
    · -- 好点：`hmzImgFun_ut_eq`（参数化砖）
      exact hmzImgFun_ut_eq_of_ae (ut := ut) (t := t) (ut0 t)
        (fun α => by rw [hut_good t hg]; exact hg.2.2 α)
        (fun α => Lp.memLp (V α t))
    · -- 坏点：`ut t` 与 `(compat t ht).1` 命题相等，用 `hmzImgFun_congrFun` 搬运
      exact (hmzImgFun_congrFun (hut_bad t ht hg) (ut0 t) (compat t ht).2).trans
        (compat_spec t ht)
  -- 像的坐标形式
  have hut_img_apply : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T)
      (α : ↥(listsUpTo (n := n) (m + 1))),
      hmzImgFun Ω (m + 1) (ut t) (ut0 t) α = V α t := by
    intro t ht α
    exact congrArg (fun x : HmHilb Ω (m + 1) => x α) (hut_img t ht)
  -- 有限和 `Σ_α ‖V α t - V α t₀‖` 对 `t` 连续
  have hsum_cont : ∀ t₀ : ℝ, ∀ s : Finset ↥(listsUpTo (n := n) (m + 1)),
      Continuous (fun t : ℝ => ∑ α ∈ s, ‖V α t - V α t₀‖) := by
    intro t₀ s
    induction s using Finset.induction with
    | empty => exact continuous_const
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((hVcont a).sub continuous_const).norm.add ih
  -- 关键等式：`ut t - ut t₀` 的 `H^{m+1}` 半范数展开成逐项 `L²` 范数之和
  have hstep : ∀ t ∈ Set.Icc 0 T, ∀ t₀ ∈ Set.Icc 0 T,
      (hmENorm Ω (m + 1) (fun x => ut t x - ut t₀ x)).toReal
        = ∑ α : ↥(listsUpTo (n := n) (m + 1)), ‖V α t - V α t₀‖ := by
    intro t ht t₀ ht₀
    -- 差函数的成员性（零迹、一般阶）
    have hsub : MemWkp0On 2 (m + 1) Ω (ut t - ut t₀) :=
      MemWkp0On.sub' (by norm_num) (ut0 t) (ut0 t₀)
    have hw : MemHkOn (m + 1) Ω (fun x => ut t x - ut t₀ x) := hsub.toMemWkpOn
    -- 差函数的像 = 两个像之差
    have hsub_img : hmzImgFun Ω (m + 1) (ut t - ut t₀) hsub
        = WithLp.toLp 2 (fun α : ↥(listsUpTo (n := n) (m + 1)) => V α t - V α t₀) := by
      refine (hmzImgFun_sub_irrel (ut0 t) (ut0 t₀) hsub).trans ?_
      rw [hut_img t ht, hut_img t₀ ht₀]
      exact (WithLp.toLp_sub 2
        (fun α : ↥(listsUpTo (n := n) (m + 1)) => V α t)
        (fun α : ↥(listsUpTo (n := n) (m + 1)) => V α t₀)).symm
    -- 类层展开所需的 a.e. 相等（从像坐标落到函数层，`Lp.toLp_coeFn` 这一步最容易漏）
    have hae : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
        ((V α t - V α t₀ : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
          Classical.choose (hw.toMemWkpOn α.1 (mem_listsUpTo.mp α.2)) := by
      intro α
      have hx : hmzImgFun Ω (m + 1) (ut t - ut t₀) hsub α
          = MemLp.toLp ((V α t - V α t₀ : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
              (Lp.memLp (V α t - V α t₀)) := by
        have hcoord := congrArg (fun y : HmHilb Ω (m + 1) => y α) hsub_img
        rw [hcoord]
        exact (Lp.toLp_coeFn (V α t - V α t₀) (Lp.memLp (V α t - V α t₀))).symm
      exact ae_eq_choose_of_hmzImgFun_eq hsub hsub (Lp.memLp (V α t - V α t₀)) hx
    rw [hmENorm_toReal_eq_sum_eLpNorm_of_ae (w := fun x => ut t x - ut t₀ x) hw
      (fun α : ↥(listsUpTo (n := n) (m + 1)) =>
        ((V α t - V α t₀ : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ))
      (fun α => Lp.memLp (V α t - V α t₀)) hae]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    exact (Lp.norm_def (V α t - V α t₀)).symm
  refine ⟨ut, ?_, hae_eq, ?_⟩
  · -- `MemCTimeHm Ω T (m+1) ut`：成员性 + 半范数连续性
    refine ⟨fun t _ => hut_mem t, ?_⟩
    intro t₀ ht₀ ε hε
    -- `W`：有限和，连续且在 `t₀` 处为零
    let W : ℝ → ℝ := fun t =>
      ∑ α : ↥(listsUpTo (n := n) (m + 1)), ‖V α t - V α t₀‖
    have hWcont : ContinuousAt W t₀ := (hsum_cont t₀ Finset.univ).continuousAt
    have hW0 : W t₀ = 0 := by
      show (∑ α : ↥(listsUpTo (n := n) (m + 1)), ‖V α t₀ - V α t₀‖) = 0
      apply Finset.sum_eq_zero
      intro α _
      simp
    have hWnonneg : ∀ t, 0 ≤ W t := fun t =>
      Finset.sum_nonneg (fun α _ => norm_nonneg _)
    -- 由 `W` 在 `t₀` 处连续取 `δ`
    have hb : Metric.ball (W t₀) ε ∈ 𝓝 (W t₀) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)
    have hpre : W ⁻¹' Metric.ball (W t₀) ε ∈ 𝓝 t₀ := hWcont hb
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp hpre
    refine ⟨δ, hδpos, fun t ht htd => ?_⟩
    have htball : t ∈ Metric.ball t₀ δ := by simpa [Real.dist_eq] using htd
    have hWball : W t ∈ Metric.ball (W t₀) ε := hδsub htball
    have h1 : dist (W t) (W t₀) < ε := hWball
    rw [hW0, Real.dist_eq, sub_zero] at h1
    have h2 : |W t| < ε := h1
    have h3 : W t < ε := by
      simpa [abs_of_nonneg (hWnonneg t)] using h2
    rw [hstep t ht t₀ ht₀]
    exact h3
  · -- 极大值估计
    obtain ⟨C, hCpos, hC⟩ := hVbound
    refine ⟨((listsUpTo (n := n) (m + 1)).card : ℝ) * C, ?_, ?_⟩
    · have h0 : 0 < (listsUpTo (n := n) (m + 1)).card :=
        Finset.card_pos.mpr ⟨[], mem_listsUpTo.mpr (Nat.zero_le (m + 1))⟩
      have hN : (0 : ℝ) < ((listsUpTo (n := n) (m + 1)).card : ℝ) := by exact_mod_cast h0
      exact mul_pos hN hCpos
    · intro t ht
      have hC' : ∀ α : ↥(listsUpTo (n := n) (m + 1)), ‖V α t‖ ≤ C * S :=
        fun α => hC α t ht
      have hw : MemHkOn (m + 1) Ω (ut t) := hut_mem t
      have hae : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
          ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
            Classical.choose (hw.toMemWkpOn α.1 (mem_listsUpTo.mp α.2)) := by
        intro α
        have hx : hmzImgFun Ω (m + 1) (ut t) (ut0 t) α
            = MemLp.toLp ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
                (Lp.memLp (V α t)) := by
          rw [hut_img_apply t ht α]
          exact (Lp.toLp_coeFn (V α t) (Lp.memLp (V α t))).symm
        exact ae_eq_choose_of_hmzImgFun_eq (ut0 t) (ut0 t) (Lp.memLp (V α t)) hx
      rw [hmENorm_toReal_eq_sum_eLpNorm_of_ae (w := ut t) hw
        (fun α : ↥(listsUpTo (n := n) (m + 1)) =>
          ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ))
        (fun α => Lp.memLp (V α t)) hae]
      calc (∑ α : ↥(listsUpTo (n := n) (m + 1)),
            (eLpNorm ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) 2
              (volume.restrict Ω)).toReal)
          = ∑ α : ↥(listsUpTo (n := n) (m + 1)), ‖V α t‖ := by
            refine Finset.sum_congr rfl (fun α _ => ?_)
            exact (Lp.norm_def (V α t)).symm
        _ ≤ ∑ _α : ↥(listsUpTo (n := n) (m + 1)), C * S :=
            Finset.sum_le_sum (fun α _ => hC' α)
        _ = ((listsUpTo (n := n) (m + 1)).card : ℝ) * C * S := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
            ring

/-- **零迹实例化（去掉第 2–4 个合取项）**：把上一节的组装步的相容性假设 `hVcompat'`
用 `BetterSpaceMapCompat.mem_hmzSub_of_continuous_of_ae` 消掉。

相对 `BetterSpaceMapFinial.betterSpaceMap_zeroTrace_of_V`，假设从
`hu : MemL2HmZeroTime Ω T (m+2) u` 降为 `hu_ae : ∀ᵐ t, MemWkp0On 2 (m+2) Ω (u t)`。
`v` 侧完全不需要（原件里 `MemL2HmZeroTime m v` 只出现在 `hVbound` 的右端记号中）。 -/
theorem betterSpaceMap_zeroTrace_of_V_ae {Ω : Set E} {T : ℝ} (hT : 0 < T) {m : ℕ}
    {u : ℝ → E → ℝ} {v : ℝ → E → ℝ}
    (hu_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemWkp0On 2 (m + 2) Ω (u t))
    (V : ↥(listsUpTo (n := n) (m + 1)) → ℝ → L2 Ω)
    (hVcont : ∀ α : ↥(listsUpTo (n := n) (m + 1)), Continuous (V α))
    (hVderiv : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ∀ α : ↥(listsUpTo (n := n) (m + 1)),
        ∃ g : E → ℝ, HasWeakDerivMulti (u t) α.1 g ∧
          g =ᵐ[volume.restrict Ω] ((V α t : L2 Ω) : E → ℝ))
    (hVbound : ∃ C : ℝ, 0 < C ∧ ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      ∀ t ∈ Set.Icc 0 T,
        ‖V α t‖ ≤
          C * ((eLpNorm (fun τ => (hmENorm Ω (m + 2) (u τ)).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal +
              (eLpNorm (fun τ => (hmENorm Ω m (v τ)).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal)) :
    ∃ ut : ℝ → E → ℝ,
      MemCTimeHm Ω T (m + 1) ut ∧
        u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut ∧
        ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T,
          (hmENorm Ω (m + 1) (ut t)).toReal ≤
            C * ((eLpNorm (fun τ => (hmENorm Ω (m + 2) (u τ)).toReal) 2
                  (volume.restrict (Set.Ioo 0 T))).toReal +
                (eLpNorm (fun τ => (hmENorm Ω m (v τ)).toReal) 2
                  (volume.restrict (Set.Ioo 0 T))).toReal) := by
  classical
  -- `MemWkp0On` 按阶数单调降到 `m+1`
  have hu1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemWkp0On 2 (m + 1) Ω (u t) :=
    hu_ae.mono fun t ht => MemWkp0On.mono (show m + 1 ≤ m + 2 by omega) ht
  exact betterSpaceMap_assembly_ae hu_ae V hVcont hVderiv
    (fun t ht => mem_hmzSub_of_continuous_of_ae (m := m) hT hu1 hVcont hVderiv ht) hVbound

/-! ## 4. 定理 4 的无条件版（换装配）：四条代表层可测性假设全部消除

把上一节用到**原代表** `u := fun t => D.op (u t)` 上。容器侧只有一项需要验证：
a.e. `t`，`D.op (u t) ∈ W^{m+2}_0(ℝⁿ)`——这一条由射流 `Ju` 对**每个** `t` 给出
（`memWkp0On_extOp_W`），与可测性无关。

结论里的 `V` 与它的三条性质是 Evans 定理 4 的**解析内核**（Lions–Magenes：
逐 `α` 的 `L²` 值连续代表元 + a.e. 弱导数性 + 极大值估计）。本节的定理把这部分
作为显式输入，从而把「四条代表层可测性假设」这个**伪假设**彻底移出签名。 -/
theorem betterSpaceMap_unconditional_of_V [NeZero n] {m : ℕ}
    (D : ExtOpData (n := n) (m + 1)) {T : ℝ} (hT : 0 < T)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u : ℝ → E → ℝ} {v : ℝ → E → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet 2 (m + 1 + 1) D.U (u t))
    (V : ↥(listsUpTo (n := n) (m + 1)) → ℝ → L2 (Set.univ : Set E))
    (hVcont : ∀ α : ↥(listsUpTo (n := n) (m + 1)), Continuous (V α))
    (hVderiv : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ∀ α : ↥(listsUpTo (n := n) (m + 1)),
        ∃ g : E → ℝ, HasWeakDerivMulti (D.op (u t)) α.1 g ∧
          g =ᵐ[volume.restrict (Set.univ : Set E)]
            ((V α t : L2 (Set.univ : Set E)) : E → ℝ))
    (hVbound : ∃ C : ℝ, 0 < C ∧ ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      ∀ t ∈ Set.Icc 0 T,
        ‖V α t‖ ≤
          C * ((eLpNorm (fun τ => (hmENorm Set.univ (m + 1 + 1) (D.op (u τ))).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal +
              (eLpNorm (fun τ => (hmENorm Set.univ m (D.op (v τ))).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal)) :
    ∃ F : ℝ → E → ℝ, MemCTimeHm Set.univ T (m + 1) F ∧
      (fun t => D.op (u t)) =ᵐ[volume.restrict (Set.Ioo 0 T)] F ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T,
        (hmENorm Set.univ (m + 1) (F t)).toReal ≤
          C * ((eLpNorm (fun τ => (hmENorm Set.univ (m + 1 + 1) (D.op (u τ))).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal +
              (eLpNorm (fun τ => (hmENorm Set.univ m (D.op (v τ))).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal) := by
  classical
  have hu_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemWkp0On 2 (m + 1 + 1) (Set.univ : Set E) (D.op (u t)) :=
    Filter.Eventually.of_forall fun t => memWkp0On_extOp_W D hUb hC1 (Ju t).extMemWkpOnLoc
  exact betterSpaceMap_zeroTrace_of_V_ae (v := fun t => D.op (v t)) hT hu_ae V hVcont hVderiv
    hVbound

end ch05s09

end LeanProject.PDE
