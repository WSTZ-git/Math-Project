import MathNote.PDE.Ch05.S09ah_JetCLML2
import MathNote.PDE.Ch05.S02_WeakDeriv
import MathNote.PDE.WeakDeriv.WkpComplete

/-!
# 第 5 章 §2 `proposition:ch05-Hk-Hilbert-a7d3`：`H^k(U)` 的 Hilbert 结构

对应 LaTeX：`section-02.tex` 第 2481–2499 行。

笔记原文：

> 设 `U \subseteq \mathbb{R}^n` 为非空开集, `k` 为非负整数. 则 `H^k(U) := W^{k,2}(U)` 关于内积
> `\langle u,v\rangle_{H^k(U)} := \sum_{|\alpha|\le k} \int_U D^\alpha u\, D^\alpha v\,\mathrm{d}x`
> 构成实 Hilbert 空间, 其中约定 `D^0u = u`. 此内积诱导的范数恰为
> `\|u\|_{H^k(U)} = (\sum_{|\alpha|\le k}\|D^\alpha u\|_{L^2(U)}^2)^{1/2}`.

笔记的证明（第 2505–2600 行）分两步：Step 1 验证内积（Cauchy–Schwarz 保证良定、
双线性、对称、`\langle u,u\rangle = \sum\|D^\alpha u\|^2 \ge \|u\|_2^2 \ge 0`，
且 `\langle u,u\rangle = 0` 当且仅当 `u = 0` a.e.）；Step 2 完备性（各阶弱导数在 `L^2` 中
Cauchy，取极限 `v_\alpha`，验证 `v_\alpha = D^\alpha u`，最后 `\|u_m - u\|_{H^k}\to 0`）。

本文件的实现：

* 载体用**射流空间** `JetL2 n U k = \prod_{|\beta|\le k} L^2(U)`（`S09ah_JetCLML2.lean`），
  `jetLM : W^{k,2}(U) \to \mathcal{H}_k`、`u \mapsto ([D^\beta u])_{|\beta|\le k}` 是线性嵌入。
  笔记把 `H^k(U)` 的元素视为 a.e. 等价类（`\langle u,u\rangle = 0 \iff u = 0` a.e.），
  射流空间正是这一编码：`\langle u,u\rangle = 0` 的类恰是零类。
* 内积 `hkInner` 写成笔记的 `\sum_{|\alpha|\le k}\int_U D^\alpha u D^\alpha v`（射流坐标下）；
  `hkInner_eq_inner` 说明它就是 `L^2` 积空间的内积，`hkInner_self_eq` 是范数公式，
  `norm_sq_eq_hkInner` 是「内积诱导的范数恰好是 Sobolev 范数」。
* 完备性（笔记 Step 2）：射流嵌入的像 `hkSub` 在 `JetL2` 中闭 —— 用 `W^{k,p}` 的完备性
  `extMemWkpOnLoc.exists_tendsto_of_cauchy`（各阶射流分量在 `L^2` 中 Cauchy ⟹ 存在
  `W^{k,2}(U)` 的极限且各阶导数在 `L^2` 中收敛）。闭子空间继承 `InnerProductSpace` 与
  `CompleteSpace`，于是 `H^k(U)` 是实 Hilbert 空间（`hk_hilbert`）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal BigOperators

namespace LeanProject.PDE
namespace ch05s09

variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}

/-! ## 1. 射流嵌入 `jetLM` 的分量公式 -/

/-- `jetLM` 的 `\beta` 分量是 `D^\beta u` 的 `L^2(U)` 类。 -/
theorem jetLM_apply (hUo : IsOpen U) (u : wkpSub n U k) (β : JetIdx n k) :
    (jetLM n hUo k u) β = MemLp.toLp ((extWkpJetOf (wkpSub_coe_mem u)).jet β.1)
      ((extWkpJetOf (wkpSub_coe_mem u)).memLp β.1 β.2) := rfl

/-- 两个射流之差的 `\beta` 分量是 `D^\beta u - D^\beta v` 的类。 -/
theorem jetLM_apply_sub (hUo : IsOpen U) (u v : wkpSub n U k) (β : JetIdx n k) :
    (jetLM n hUo k u) β - (jetLM n hUo k v) β
      = MemLp.toLp (fun x => (extWkpJetOf (wkpSub_coe_mem u)).jet β.1 x
          - (extWkpJetOf (wkpSub_coe_mem v)).jet β.1 x)
        (((extWkpJetOf (wkpSub_coe_mem u)).memLp β.1 β.2).sub
          ((extWkpJetOf (wkpSub_coe_mem v)).memLp β.1 β.2)) := by
  rw [jetLM_apply hUo u β, jetLM_apply hUo v β]
  exact (MemLp.toLp_sub
    (f := (extWkpJetOf (wkpSub_coe_mem u)).jet β.1)
    (g := (extWkpJetOf (wkpSub_coe_mem v)).jet β.1)
    ((extWkpJetOf (wkpSub_coe_mem u)).memLp β.1 β.2)
    ((extWkpJetOf (wkpSub_coe_mem v)).memLp β.1 β.2)).symm

/-- 差分的 `L^2` 范数就是 `D^\beta u - D^\beta v` 的 `eLpNorm`。 -/
theorem jetLM_apply_sub_norm (hUo : IsOpen U) (u v : wkpSub n U k) (β : JetIdx n k) :
    ‖(jetLM n hUo k u) β - (jetLM n hUo k v) β‖
      = (eLpNorm (fun x => (extWkpJetOf (wkpSub_coe_mem u)).jet β.1 x
          - (extWkpJetOf (wkpSub_coe_mem v)).jet β.1 x) 2 (volume.restrict U)).toReal := by
  rw [jetLM_apply_sub hUo u v β, Lp.norm_def]
  exact congrArg ENNReal.toReal
    (eLpNorm_congr_ae (MemLp.coeFn_toLp _))

/-! ## 2. `H^k(U)` 的射流子空间与内积（笔记 Step 1） -/

/-- `H^k(U)` 的射流实现：射流嵌入 `jetLM` 的像（`\prod_{|\beta|\le k} L^2(U)` 的线性子空间）。 -/
noncomputable def hkSub (hUo : IsOpen U) (k : ℕ) : Submodule ℝ (JetL2 n U k) :=
  (jetLM n hUo k).range
/-- **本库谓词 MemHkOn 与射流空间的桥**：H^k(U) = W^{k,2}(U)（MemHkOn k U u）中
每个函数都有射流 ([D^\beta u])_{|\beta|\le k}，它落在 hkSub 中。

（MemHkOn 用全空间 MemWkpOn 载体；extMemWkpOnLoc.of_memWkpOn 把它降到本文件的局部载体。） -/
theorem hkSub_of_memHkOn (hUo : IsOpen U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemHkOn k U u) :
    jetLM n hUo k ⟨u, extMemWkpOnLoc.of_memWkpOn hu⟩ ∈ hkSub hUo k :=
  ⟨_, rfl⟩


/-- **`H^k(U)` 的内积**（笔记 `\langle u,v\rangle_{H^k(U)}`）：
在射流坐标下就是 `\sum_{|\beta|\le k}\int_U D^\beta u\,D^\beta v\,\mathrm{d}x`。 -/
noncomputable def hkInner (J J' : JetL2 n U k) : ℝ :=
  ∑ β : JetIdx n k, ∫ x, (J β) x * (J' β) x ∂(volume.restrict U)

/-- `hkInner` 就是 `L^2` 积空间的内积（内积良定：只依赖射流，即 a.e. 类）。 -/
theorem hkInner_eq_inner (J J' : JetL2 n U k) : hkInner J J' = inner ℝ J J' := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- **范数公式**：`\langle J,J\rangle_{H^k} = \sum_{|\beta|\le k}\|D^\beta u\|_{L^2(U)}^2`。 -/
theorem hkInner_self_eq (J : JetL2 n U k) :
    hkInner J J = ∑ β : JetIdx n k, ‖J β‖ ^ 2 := by
  rw [hkInner_eq_inner]
  rw [show inner ℝ J J = ∑ β : JetIdx n k, inner ℝ (J β) (J β) from PiLp.inner_apply J J]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [real_inner_self_eq_norm_sq]

/-- **内积诱导的范数恰为 `(\sum\|D^\beta u\|^2)^{1/2}`**（笔记的范数公式）。 -/
theorem norm_sq_eq_hkInner (J : JetL2 n U k) : ‖J‖ ^ 2 = hkInner J J := by
  rw [hkInner_self_eq, PiLp.norm_eq_of_L2,
    Real.sq_sqrt (Finset.sum_nonneg (fun β _ => by positivity))]

/-- 内积对称。 -/
theorem hkInner_comm (J J' : JetL2 n U k) : hkInner J J' = hkInner J' J := by
  rw [hkInner_eq_inner, hkInner_eq_inner, real_inner_comm]

/-- 内积对第一变元可加。 -/
theorem hkInner_add_left (J₁ J₂ J' : JetL2 n U k) :
    hkInner (J₁ + J₂) J' = hkInner J₁ J' + hkInner J₂ J' := by
  rw [hkInner_eq_inner, hkInner_eq_inner, hkInner_eq_inner, inner_add_left]

/-- 内积对第一变元齐次。 -/
theorem hkInner_smul_left (c : ℝ) (J J' : JetL2 n U k) :
    hkInner (c • J) J' = c * hkInner J J' := by
  rw [hkInner_eq_inner, hkInner_eq_inner, real_inner_smul_left]

/-- 内积半正定：`\langle u,u\rangle \ge 0`。 -/
theorem hkInner_self_nonneg (J : JetL2 n U k) : 0 ≤ hkInner J J := by
  rw [hkInner_self_eq]
  exact Finset.sum_nonneg (fun β _ => by positivity)

/-- 内积正定：`\langle u,u\rangle = 0 \iff u = 0`（在 a.e. 类意义下；笔记 Step 1 末段）。 -/
theorem hkInner_self_eq_zero_iff (J : JetL2 n U k) : hkInner J J = 0 ↔ J = 0 := by
  rw [hkInner_eq_inner, inner_self_eq_zero]

/-- **函数尺度的内积公式**：`u, v \in W^{k,2}(U)` 时，
`\langle u,v\rangle_{H^k} = \sum_{|\beta|\le k}\int_U D^\beta u\,D^\beta v`。 -/
theorem hkInner_jetLM (hUo : IsOpen U) (u v : wkpSub n U k) :
    hkInner (jetLM n hUo k u) (jetLM n hUo k v)
      = ∑ β : JetIdx n k, ∫ x, (extWkpJetOf (wkpSub_coe_mem u)).jet β.1 x
          * (extWkpJetOf (wkpSub_coe_mem v)).jet β.1 x ∂(volume.restrict U) := by
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [jetLM_apply hUo u β, jetLM_apply hUo v β]
  exact integral_congr_ae ((MemLp.coeFn_toLp _).mul (MemLp.coeFn_toLp _))

/-- **函数尺度的范数公式**：
`\|u\|_{H^k} = (\sum_{|\beta|\le k}\|D^\beta u\|_{L^2(U)}^2)^{1/2}`。 -/
theorem norm_jetLM (hUo : IsOpen U) (u : wkpSub n U k) :
    ‖jetLM n hUo k u‖
      = Real.sqrt (∑ β : JetIdx n k,
          ‖MemLp.toLp ((extWkpJetOf (wkpSub_coe_mem u)).jet β.1)
            ((extWkpJetOf (wkpSub_coe_mem u)).memLp β.1 β.2)‖ ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  rfl

/-! ## 3. 完备性（笔记 Step 2）与 Hilbert 结构 -/

/-- **`H^k(U)` 是 `\prod_{|\beta|\le k}L^2(U)` 的闭子空间**（笔记 Step 2 的完备性：
Cauchy 列的极限仍在 `W^{k,2}(U)` 中）。 -/
theorem hkSub_mem_of_tendsto (hUo : IsOpen U)
    {y : ℕ → JetL2 n U k} (hy : ∀ m, y m ∈ hkSub hUo k) {J : JetL2 n U k}
    (hlim : Tendsto y atTop (𝓝 J)) : J ∈ hkSub hUo k := by
  classical
  choose u hu using fun m => hy m
  -- 1. 各阶射流分量收敛到 `J` 的对应分量
  have hcomp : ∀ β : JetIdx n k, Tendsto (fun m => (jetLM n hUo k (u m)) β) atTop (𝓝 (J β)) := by
    intro β
    have h1 : Tendsto (fun m => (y m) β) atTop (𝓝 (J β)) := by
      have hcont : Tendsto (fun f : JetL2 n U k => f.ofLp β) (𝓝 J) (𝓝 (J.ofLp β)) :=
        (PiLp.continuous_apply 2
          (fun _ : JetIdx n k => Lp ℝ 2 (volume.restrict U)) β).tendsto J
      have hc : Tendsto (fun m => (y m).ofLp β) atTop (𝓝 (J.ofLp β)) := hcont.comp hlim
      simpa using hc
    refine h1.congr' (Filter.Eventually.of_forall fun m => ?_)
    simp only [hu m]
  -- 2. 各阶弱导数在 `L^2(U)` 中 Cauchy
  have hcauchy : ∀ (is : MultiIndex n), is.length ≤ k → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ m : ℕ, N ≤ m → ∀ l : ℕ, N ≤ l →
        eLpNorm (fun x => (extWkpJetOf (wkpSub_coe_mem (u m))).jet is x
          - (extWkpJetOf (wkpSub_coe_mem (u l))).jet is x) 2 (volume.restrict U)
          < ENNReal.ofReal ε := by
    intro is his ε hε
    have hcau : CauchySeq (fun m : ℕ => (jetLM n hUo k (u m)) ⟨is, his⟩) :=
      (hcomp ⟨is, his⟩).cauchySeq
    rw [Metric.cauchySeq_iff] at hcau
    obtain ⟨N, hN⟩ := hcau ε hε
    refine ⟨N, fun m hm l hl => ?_⟩
    have h1 : ‖(jetLM n hUo k (u m)) ⟨is, his⟩
        - (jetLM n hUo k (u l)) ⟨is, his⟩‖ < ε := by
      have := hN m hm l hl
      rwa [dist_eq_norm] at this
    rw [jetLM_apply_sub_norm hUo (u m) (u l) ⟨is, his⟩] at h1
    have hne : eLpNorm (fun x => (extWkpJetOf (wkpSub_coe_mem (u m))).jet is x
          - (extWkpJetOf (wkpSub_coe_mem (u l))).jet is x) 2 (volume.restrict U) ≠ ⊤ :=
      (MemLp.sub ((extWkpJetOf (wkpSub_coe_mem (u m))).memLp is his)
        ((extWkpJetOf (wkpSub_coe_mem (u l))).memLp is his)).eLpNorm_lt_top.ne
    exact (ENNReal.lt_ofReal_iff_toReal_lt hne).mpr h1
  -- 3. 取 `W^{k,2}(U)` 中的极限
  obtain ⟨Ulim, J', hmemLp, hloc, hconv⟩ :=
    extMemWkpOnLoc.exists_tendsto_of_cauchy (p := 2) (by norm_num) hUo
      (u := fun m => ((u m : wkpSub n U k) : EuclideanSpace ℝ (Fin n) → ℝ))
      (fun m => wkpSub_coe_mem (u m)) hcauchy
  -- 4. `J` 的每阶分量就是 `J'.jet`
  have hJe : ∀ (is : MultiIndex n) (his : is.length ≤ k),
      (J ⟨is, his⟩) = MemLp.toLp (J'.jet is) (J'.memLp is his) := by
    intro is his
    have hlim2 : Tendsto (fun m => (jetLM n hUo k (u m)) ⟨is, his⟩) atTop
        (𝓝 (MemLp.toLp (J'.jet is) (J'.memLp is his))) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm
        (f := fun m => (jetLM n hUo k (u m)) ⟨is, his⟩)]
      refine (hconv is his).congr' (Filter.Eventually.of_forall fun m => ?_)
      refine eLpNorm_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp ((extWkpJetOf (wkpSub_coe_mem (u m))).memLp is his)]
        with x hx
      rw [Pi.sub_apply, jetLM_apply hUo (u m) ⟨is, his⟩, hx]
    exact tendsto_nhds_unique (hcomp ⟨is, his⟩) hlim2
  -- 5. `J` 就是 `Ulim` 的射流
  refine ⟨⟨Ulim, hloc⟩, ?_⟩
  refine PiLp.ext (fun β => ?_)
  show (jetLM n hUo k ⟨Ulim, hloc⟩) β = J β
  rw [jetLM_apply hUo ⟨Ulim, hloc⟩ β, hJe β.1 β.2]
  exact Lp.ext (Filter.EventuallyEq.trans (MemLp.coeFn_toLp _)
    (Filter.EventuallyEq.trans
      (ExtWkpJet.eq_jet hUo (by norm_num : (1 : ℝ≥0∞) ≤ 2) (extWkpJetOf hloc) J' β.1 β.2)
      (MemLp.coeFn_toLp _).symm))

/-- 射流像 `hkSub` 是闭子空间。 -/
theorem hkSub_isClosed (hUo : IsOpen U) :
    IsClosed ((hkSub hUo k : Submodule ℝ (JetL2 n U k)) : Set (JetL2 n U k)) := by
  refine isClosed_of_closure_subset (fun x hx => ?_)
  rw [Metric.mem_closure_iff] at hx
  choose y hy hxy using fun m : ℕ => hx (1 / ((m : ℝ) + 1)) (by positivity)
  have hlim : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun m hm => ?_⟩
    have hcomm : dist (y m) x = dist x (y m) := dist_comm _ _
    rw [hcomm]
    refine lt_of_lt_of_le (hxy m) ?_
    have hm' : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      have : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hN' : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hm'
    exact le_trans hN' (le_of_lt hN)
  exact hkSub_mem_of_tendsto hUo hy hlim

/-- `H^k(U)` 的子空间是闭的（`ClosedSubmodule` 形式）。 -/
noncomputable def hkClosedSub (hUo : IsOpen U) (k : ℕ) : ClosedSubmodule ℝ (JetL2 n U k) where
  toSubmodule := hkSub hUo k
  isClosed' := hkSub_isClosed hUo

/-- **`H^k(U)` 完备**（`CompleteSpace` 实例）：闭子空间继承 `\prod L^2(U)` 的完备性。 -/
noncomputable instance hkCompleteSpace (hUo : IsOpen U) : CompleteSpace ↥(hkSub hUo k) :=
  IsComplete.completeSpace_coe (hkSub_isClosed hUo).isComplete

/-- **`H^k(U)` 的内积空间结构**（由 `\prod L^2(U)` 的内积继承，即笔记的 `hkInner`）。 -/
noncomputable instance hkInnerProductSpace (hUo : IsOpen U) : InnerProductSpace ℝ ↥(hkSub hUo k) :=
  Submodule.innerProductSpace _

/-- **`H^k(U)` 是实 Hilbert 空间**（笔记 `proposition:ch05-Hk-Hilbert-a7d3` 的结论）。 -/
theorem hk_coe_inner (hUo : IsOpen U) (x y : ↥(hkSub hUo k)) :
    inner ℝ x y = hkInner (x : JetL2 n U k) (y : JetL2 n U k) :=
  (hkInner_eq_inner _ _).symm

/-- **H^k(U) 是实 Hilbert 空间**（笔记 proposition:ch05-Hk-Hilbert-a7d3 的结论）：
内积是 hkInner = \sum_{|\alpha|\le k}\int_U D^\alpha uD^\alpha v，且空间完备。 -/
theorem hk_hilbert (hUo : IsOpen U) :
    (∀ x y : ↥(hkSub hUo k), inner ℝ x y = hkInner (x : JetL2 n U k) (y : JetL2 n U k)) ∧
      CompleteSpace ↥(hkSub hUo k) :=
  ⟨fun x y => hk_coe_inner hUo x y, inferInstance⟩

/-! ## 4. H_0^k(U)：C_c^\infty(U) 的闭包 -/

/-- 试验函数的射流（C_c^\infty(U) \subseteq W^{k,2}(U)，memWkpOn_of_testFunction）。 -/
noncomputable def hkTestJet (hUo : IsOpen U) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : TestFunction U φ) : JetL2 n U k :=
  jetLM n hUo k ⟨φ, extMemWkpOnLoc.of_memWkpOn (memWkpOn_of_testFunction hφ)⟩

/-- **H_0^k(U)**：C_c^\infty(U) 的射流在 H^k(U) 中的闭包（\overline{C_c^\infty(U)}）。 -/
noncomputable def hkZeroSub (hUo : IsOpen U) : Submodule ℝ (JetL2 n U k) :=
  (Submodule.span ℝ (Set.range (fun ψ : {φ : EuclideanSpace ℝ (Fin n) → ℝ // TestFunction U φ} =>
    hkTestJet (k := k) hUo ψ.2))).topologicalClosure

/-- H_0^k(U) \subseteq H^k(U)（闭包仍在 H^k 中，因为 H^k 是闭的）。 -/
theorem hkZeroSub_le (hUo : IsOpen U) : hkZeroSub (k := k) hUo ≤ hkSub hUo k :=
  Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr (by
      rintro _ ⟨ψ, rfl⟩
      exact ⟨⟨ψ.1, extMemWkpOnLoc.of_memWkpOn (memWkpOn_of_testFunction ψ.2)⟩, rfl⟩))
    (hkSub_isClosed (k := k) hUo)

/-- **H_0^k(U) 也是实 Hilbert 空间**（笔记 proposition:ch05-Hk-Hilbert-a7d3 末句）：
它是闭子空间，故完备，且继承 hkInner 这个内积。 -/
noncomputable instance hkZeroCompleteSpace (hUo : IsOpen U) :
    CompleteSpace ↥(hkZeroSub (k := k) hUo) :=
  IsComplete.completeSpace_coe (Submodule.isClosed_topologicalClosure _).isComplete

/-- **H_0^k(U) 是 Hilbert 空间**：内积为 hkInner（\sum\int D^\alpha uD^\alpha v），且完备。 -/
theorem hk_zero_hilbert (hUo : IsOpen U) :
    (∀ x y : ↥(hkZeroSub (k := k) hUo),
        inner ℝ x y = hkInner (x : JetL2 n U k) (y : JetL2 n U k)) ∧
      CompleteSpace ↥(hkZeroSub (k := k) hUo) :=
  ⟨fun _ _ => (hkInner_eq_inner _ _).symm, IsComplete.completeSpace_coe
    (Submodule.isClosed_topologicalClosure _).isComplete⟩

end ch05s09
end LeanProject.PDE
