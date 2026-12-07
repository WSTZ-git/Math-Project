import MathNote.PDE.Ch05.S09ah_JetCLML2

/-!
# §5.9 `lemma:ch05-扩张算子-H2连续`：Step 4–5（连续线性算子 `Φ_γ` 的构造）

对应 LaTeX：`contents/Chapter-05/section-09.tex` 第 349–358 行（陈述）、
第 374 行（`\textbf{Step 4}`）、第 376 行（`\textbf{Step 5}`）。
本文件接续 `S09ah_JetCLML2.lean`（Step 1–3 已完成），补完 Step 4–5。

## 笔记原文（L374，Step 4，逐字抄录）

> $\mathbf{Step}\mathbf{4}.$ 连续线性扩张：记 $\overline{V_{q}}$ 为 $V_{q}$ 在
> $\mathcal{H}_{q}$ 中的闭包，它是 $\mathcal{H}_{q}$ 的闭子空间，故为 Hilbert 空间，
> 且 $V_{q}$ 在 $\overline{V_{q}}$ 中稠密。对 $\bar{F}\in\overline{V_{q}}$ 取
> $F_{k}\in V_{q}$ 使 $\|F_{k}-\bar{F}\|_{\mathcal{H}_{q}}\to0$；由 Step 3，
> $\|\Psi_{\gamma}(F_{k})-\Psi_{\gamma}(F_{l})\|_{L^{2}}\leqslant C_{0}\|F_{k}-F_{l}\|_{\mathcal{H}_{q}}$，
> 故 $(\Psi_{\gamma}(F_{k}))_{k}$ 是 Cauchy 列，由 $L^{2}(\mathbb{R}^{n})$ 完备而收敛；
> 若 $(F_{k}')_{k}$ 是另一个这样的序列，把两个序列交错仍得 Cauchy 列，故极限相同。
> 记此极限为 $\Psi_{\gamma}^{0}(\bar{F})$，则 $\Psi_{\gamma}^{0}$ 线性、连续、
> $\|\Psi_{\gamma}^{0}\|\leqslant C_{0}$，且在 $V_{q}$ 上与 $\Psi_{\gamma}$ 一致。
> 再令 $P\colon\mathcal{H}_{q}\to\overline{V_{q}}$ 为到闭子空间的正交投影，置
> $\Phi_{\gamma}:=\Psi_{\gamma}^{0}\circ P$，则 $\Phi_{\gamma}$ 连续线性且
> $\|\Phi_{\gamma}\|\leqslant C_{0}$。

## 笔记原文（L376，Step 5，逐字抄录）

> $\mathbf{Step}\mathbf{5}.$ 在每个射流元组上还原：设 $u\in W^{q,2}(U)$，
> $g_{\beta}$ 是 $D^{\beta}u$ 在 $U$ 上的弱导数代表元（$|\beta|\leqslant q$），
> $F:=([g_{\beta}])_{|\beta|\leqslant q}\in V_{q}$。由 $F\in V_{q}\subseteq\overline{V_{q}}$
> 知正交投影固定它，$PF=F$；又 $\Psi_{\gamma}^{0}$ 在 $V_{q}$ 上与 $\Psi_{\gamma}$ 一致，
> 而 $F$ 的见证 $u$ 与 $(g_{\beta})$ 给出同一个 $V_{q}$ 元素，故
> $\Phi_{\gamma}(F)=\Psi_{\gamma}^{0}(PF)=\Psi_{\gamma}^{0}(F)=\Psi_{\gamma}(F)=\left[D^{\gamma}Eu\right]$。

## 载体（$L^{2}(\mathbb{R}^{n})$）

`S09ah` 中 `extWkpJetOf` 的载体测度是 `volume.restrict Set.univ`（因为 `hmem` 把
`Eu` 的 $W^{q,2}$ 成员性记在 `Ω = Set.univ` 上）。由 `Measure.restrict_univ`，
`volume.restrict Set.univ = volume`，故 `L2Rn n := Lp ℝ 2 (volume.restrict Set.univ)`
就是笔记的 $L^{2}(\mathbb{R}^{n})$；`S09ah` 的 Step 2–3
（`jetPsi_wd`、`jetPsi_val_add`、`jetPsi_val_smul`、`jetPsi_norm_le`）都陈述在这个载体上，
Step 4–5 因此直接沿用，无需换载体。

## 假设／结论对应（§2.5.2）

笔记「$q\geqslant0$」↔ `q : ℕ`；
笔记「$E$ 为扩张定理证明中给出的显式延拓算子」↔ `D : ExtOpData (n := n) q`
（`D.op` 即 $E$）；
笔记「每个 $u\in W^{q,2}(U)$ 都满足 $Eu\in W^{q,2}(\mathbb{R}^{n})$」↔ `hmem`；
笔记「$\|Eu\|_{H^{q}(\mathbb{R}^{n})}\leqslant C_{0}\|u\|_{H^{q}(U)}$」↔ `hbound`
（两侧都用射流元组的 $\ell^{2}$ 范数写，见 `S09ah` 的 `jetPsi_norm_le` 的 docstring）；
笔记「$|\gamma|\leqslant q$」↔ `hγ : γ.length ≤ q`；
笔记「$C_{0}>0$」↔ `hC₀ : 0 < C₀`。

结论对应：
* 笔记「存在连续线性算子 $\Phi_{\gamma}\colon\prod_{|\beta|\leqslant q}L^{2}(U)\to L^{2}(\mathbb{R}^{n})$」
  ↔ `∃ Φ : JetL2 n D.U q →L[ℝ] L2Rn n`；
* 笔记「$\|\Phi_{\gamma}\|\leqslant C_{0}$」↔ `‖Φ‖ ≤ C₀`（算子范数，常数逐字一致）；
* 笔记「对每个 $u$ 与任意弱导数代表元 $g_{\beta}$ 都有
  $\Phi_{\gamma}(([g_{\beta}]))=[D^{\gamma}Eu]$」↔ `∀ u, Φ (jetLM n hUo q u) = jetPsiHom … u`
  以及「任意代表元」版本 `jetPhi_apply_of_jetLM_eq`（`jetLM n hUo q u = F` 时 `Φ F` 取同一值）；
* 「$C_{0}$ 只依赖于 $n$、$q$、$U$，与 $u$ 无关」↔ `Φ` 不在 `u` 的依赖范围内
  （`∀ u` 在 `∃ Φ` 之内）。

量词顺序：笔记的「对每个 $\gamma$ 存在 $\Phi_{\gamma}$」在前、$\forall u\,\forall (g_{\beta})$ 在后
↔ Lean 的 `∃ Φ, … ∧ ∀ u, …`（**未交换**）。

## 实现与笔记的步骤对应（§2.5.3）

| 笔记 Step | 内容 | Lean 声明 |
|---|---|---|
| Step 4 第 1 句 | $\Psi_{\gamma}$ 在 $V_{q}$ 上定义、线性（线性性在 Step 2） | `jetPsiHom`、`jetPsiHom_eq_of_jetLM_eq` |
| Step 4 第 1 句 | 打包成 $V_{q}\to_{\mathbb{R}}L^{2}$ 的线性映射 | `jetToRange`、`jetPsiHom_ker_le`、`jetPsiLM`、`jetPsiLM_apply` |
| Step 4 第 2 句 | $V_{q}$ 在 $\overline{V_{q}}$ 中稠密 | `denseRange_inclusion_topologicalClosure` |
| Step 4 第 3–4 句 | $\Psi_{\gamma}^{0}$：沿稠密子空间延拓、$\|\cdot\|\leqslant C_{0}$、在 $V_{q}$ 上一致 | `jetPsiExt`、`jetPsiExt_norm_le`、`jetPsiExt_apply_jet` |
| Step 4 第 5 句 | $P$ 正交投影、$\Phi_{\gamma}:=\Psi_{\gamma}^{0}\circ P$、$\|\Phi_{\gamma}\|\leqslant C_{0}$ | `jetPhi`、`jetPhi_norm_le` |
| Step 5 | $PF=F$、$\Psi_{\gamma}^{0}$ 在 $V_{q}$ 上与 $\Psi_{\gamma}$ 一致、还原 $[D^{\gamma}Eu]$ | `jetPhi_apply_jet`、`jetPhi_apply_of_jetLM_eq` |

**与笔记写法的唯一差异（Lean 编码层，§6.1）**：笔记 Step 4 用「取 Cauchy 列再证极限唯一」
构造 $\Psi_{\gamma}^{0}$；Lean 用 mathlib 现成的 `LinearMap.extendOfNorm`
（`Mathlib/Analysis/Normed/Operator/Extend.lean`），其定义是 `(f.compLeftInverse e).extend …`，
`extend` 就是「沿稠密子空间取极限」，其唯一性就是笔记的「交错两个序列」论证。
按 §2.5.3 的豁免条款在此登记；Step 5 的还原链条在 `jetPhi_apply_jet` 里逐句对应。
-/

set_option maxHeartbeats 1600000

open MeasureTheory Filter
open scoped Topology ENNReal BigOperators

namespace LeanProject.PDE

namespace ch05s09

variable {n : ℕ}

/-- `L²(ℝⁿ)`（笔记 `lemma:ch05-扩张算子-H2连续` 的值域）。

写成 `Lp ℝ 2 (volume.restrict Set.univ)` 是因为 `S09ah` 的 `extWkpJetOf` 在
`Ω = Set.univ` 上给出 `MemLp`。由 `Measure.restrict_univ`，`volume.restrict Set.univ`
与 `volume` 是同一个测度，故 `L2Rn n` 就是笔记的 `L²(ℝⁿ)`。 -/
noncomputable abbrev L2Rn (n : ℕ) :=
  Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin n))))

/-! ## 0. 一般事实：子空间到其闭包的嵌入有稠密值域 -/

/-- **一般事实**：设 `V` 是实赋范空间的线性子空间，`V` 到其（拓扑）闭包 `V̄` 的嵌入
`ι : V → V̄` 有稠密值域。

度量刻画：`y ∈ V̄ = closure V`，故对每个 `ε > 0` 存在 `x ∈ V` 使 `dist y x < ε`；
取 `⟨x, hx⟩ : ↥V`，因 `ι` 是嵌入（子类型距离不变）得 `dist y (ι ⟨x, hx⟩) = dist y x < ε`。 -/
theorem denseRange_inclusion_topologicalClosure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (V : Submodule ℝ E) :
    DenseRange (Submodule.inclusion V.le_topologicalClosure) := by
  intro y
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  have hy : (y : E) ∈ closure (V : Set E) := by
    rw [← Submodule.topologicalClosure_coe]
    exact y.2
  rw [Metric.mem_closure_iff] at hy
  obtain ⟨x, hxV, hdist⟩ := hy ε hε
  refine ⟨⟨x, hxV⟩, ?_⟩
  rw [Subtype.dist_eq, Submodule.inclusion_apply]
  exact hdist

/-! ## 1. 「把 `V_q` 上的线性映射打包」（笔记 Step 4 第 1 句 + Step 2 的线性性） -/

section Pack

variable [NeZero n] (q : ℕ) (D : ExtOpData (n := n) q)

/-- **射流子空间上的输出类映射 `Ψ̃_γ`**：`u ↦ [D^γEu]`（尚未过商到 `V_q`）。

这是笔记 Step 2 里「在 `V_q` 上定义 `Ψ_γ(F):=[D^γEu]`」的**底层函数**：定义域是
`W^{q,2}(U)`（`wkpSub`），还不是 `V_q`；与见证无关的性质见 `jetPsiHom_eq_of_jetLM_eq`。

线性性逐条对应笔记 Step 2 末句「`E(u+v)=Eu+Ev`、`E(cu)=cEu`，再用 `D^γ` 的线性性」：
* `map_add'` = `jetPsi_val_add`（`S09ah`）；
* `map_smul'` = `jetPsi_val_smul`（`S09ah`）。 -/
noncomputable def jetPsiHom (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {γ : MultiIndex n} (hγ : γ.length ≤ q) : wkpSub n D.U q →ₗ[ℝ] L2Rn n where
  toFun u := MemLp.toLp ((extWkpJetOf (hmem (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (wkpSub_coe_mem u))).jet γ)
    ((extWkpJetOf (hmem (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (wkpSub_coe_mem u))).memLp γ hγ)
  map_add' u v := jetPsi_val_add q D hUo hmem hγ u v
  map_smul' c u := jetPsi_val_smul q D hUo hmem hγ c u

/-- **与见证无关（笔记 Step 2 第 1 段）**：`jetLM u = jetLM v`（即 `u`、`v` 给出同一个
`V_q` 元素）时 `[D^γEu] = [D^γEv]`。逐字即 `S09ah` 的 `jetPsi_wd`。 -/
theorem jetPsiHom_eq_of_jetLM_eq (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {γ : MultiIndex n} (hγ : γ.length ≤ q) {u v : wkpSub n D.U q}
    (huv : jetLM n hUo q u = jetLM n hUo q v) :
    jetPsiHom q D hUo hmem hγ u = jetPsiHom q D hUo hmem hγ v :=
  jetPsi_wd q D hUo hmem hγ huv

/-- `W^{q,2}(U) → V_q`：`u ↦ ([D^βu])_{|β|≤q}`（`jetLM` 的值域限制）。 -/
noncomputable def jetToRange (hUo : IsOpen D.U) :
    wkpSub n D.U q →ₗ[ℝ] ↥(LinearMap.range (jetLM n hUo q)) where
  toFun u := ⟨jetLM n hUo q u, LinearMap.mem_range_self _ u⟩
  map_add' u v := Subtype.ext (map_add (jetLM n hUo q) u v)
  map_smul' c u := Subtype.ext (map_smul (jetLM n hUo q) c u)

/-- `jetToRange` 满射到 `V_q`（按 `LinearMap.range` 的定义直接展开）。 -/
theorem jetToRange_surjective (hUo : IsOpen D.U) :
    Function.Surjective (jetToRange q D hUo) := by
  rintro ⟨F, hF⟩
  obtain ⟨u, rfl⟩ := hF
  exact ⟨u, Subtype.ext rfl⟩

/-- **`jetPsiHom` 在 `jetToRange` 的核上为零**：`jetToRange u = 0` 即 `jetLM u = 0`，
而 `jetLM 0 = 0`，故由与见证无关性（`jetPsiHom_eq_of_jetLM_eq`）得
`[D^γEu] = [D^γE0] = 0`。这正是把 `Ψ̃_γ` 下降到 `V_q` 所需的唯一条件。 -/
theorem jetPsiHom_ker_le (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {γ : MultiIndex n} (hγ : γ.length ≤ q) :
    LinearMap.ker (jetToRange q D hUo) ≤ LinearMap.ker (jetPsiHom q D hUo hmem hγ) := by
  intro u hu
  rw [LinearMap.mem_ker] at hu ⊢
  have h0 : jetLM n hUo q u = 0 := by
    have h := congrArg
      (fun y : ↥(LinearMap.range (jetLM n hUo q)) => (y : JetL2 n D.U q)) hu
    simpa [jetToRange] using h
  have hv : jetLM n hUo q u = jetLM n hUo q (0 : wkpSub n D.U q) := by
    rw [map_zero]
    exact h0
  rw [jetPsiHom_eq_of_jetLM_eq q D hUo hmem hγ hv]
  exact map_zero _

/-- **`Ψ_γ`：打包后的 `V_q →_ℝ L²(ℝⁿ)`**（笔记 Step 4 第 1 句「在 `V_q` 上打包线性映射」）。

构造：`jetToRange : W^{q,2}(U) → V_q` 满射，`jetPsiHom` 在其 `ker` 上为零
（`jetPsiHom_ker_le`），故由 `LinearMap.liftOfSurjective` 下降为 `V_q →ₗ L²(ℝⁿ)`；
其取值与见证无关（`jetPsiLM_apply`）。 -/
noncomputable def jetPsiLM (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {γ : MultiIndex n} (hγ : γ.length ≤ q) :
    ↥(LinearMap.range (jetLM n hUo q)) →ₗ[ℝ] L2Rn n :=
  (jetToRange q D hUo).liftOfSurjective (jetToRange_surjective q D hUo)
    ⟨jetPsiHom q D hUo hmem hγ, jetPsiHom_ker_le q D hUo hmem hγ⟩

/-- **`Ψ_γ` 在射流元组上还原为 `[D^γEu]`**（Step 5 里「`Ψ_γ^0` 在 `V_q` 上与 `Ψ_γ` 一致」的端点）。 -/
theorem jetPsiLM_apply (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {γ : MultiIndex n} (hγ : γ.length ≤ q) (u : wkpSub n D.U q) :
    jetPsiLM q D hUo hmem hγ (jetToRange q D hUo u) = jetPsiHom q D hUo hmem hγ u := by
  have h := LinearMap.equivOfSurjective_apply (f := jetToRange q D hUo)
    (jetToRange_surjective q D hUo) (jetPsiHom_ker_le q D hUo hmem hγ) (m := u)
  simpa only [jetPsiLM] using h

/-- **`Ψ_γ` 的范数界（笔记 Step 3 搬到 `V_q` 上）**：`‖Ψ_γ(F)‖ ≤ C₀‖F‖_{ℋ_q}`。 -/
theorem jetPsiLM_norm_le (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {γ : MultiIndex n} (hγ : γ.length ≤ q) {C₀ : ℝ}
    (hbound : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc 2 q D.U u),
      ‖jetTuple (D.op u) (hmem u hu)‖ ≤ C₀ * ‖jetTuple u hu‖)
    (F : ↥(LinearMap.range (jetLM n hUo q))) :
    ‖jetPsiLM q D hUo hmem hγ F‖ ≤ C₀ * ‖F‖ := by
  obtain ⟨u, hu⟩ := F.2
  have hF : F = jetToRange q D hUo u := Subtype.ext hu.symm
  rw [hF, jetPsiLM_apply]
  exact jetPsi_norm_le q D hUo hmem hbound hγ u

end Pack

/-! ## 2. 连续线性扩张与正交投影（笔记 Step 4） -/

section Extend

variable [NeZero n] (q : ℕ) (D : ExtOpData (n := n) q)

/-- **`Ψ_γ^0`：`Ψ_γ` 在闭包 `V̄_q` 上的连续线性扩张**（笔记 Step 4 第 2–4 句）。

取 `V_q` 到其闭包 `V̄_q` 的嵌入 `ι`（`denseRange_inclusion_topologicalClosure` 给出稠密值域），
用 `LinearMap.extendOfNorm` 延拓 `Ψ_γ`。 -/
noncomputable def jetPsiExt (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {γ : MultiIndex n} (hγ : γ.length ≤ q) :
    ↥((LinearMap.range (jetLM n hUo q)).topologicalClosure) →L[ℝ] L2Rn n :=
  (jetPsiLM q D hUo hmem hγ).extendOfNorm
    (Submodule.inclusion (LinearMap.range (jetLM n hUo q)).le_topologicalClosure)

/-- **`extendOfNorm` 所需的 `∃ C` 形式**（笔记 Step 3 的界，常数 `C₀`）。 -/
theorem jetPsiLM_exists_bound (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {γ : MultiIndex n} (hγ : γ.length ≤ q) {C₀ : ℝ}
    (hbound : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc 2 q D.U u),
      ‖jetTuple (D.op u) (hmem u hu)‖ ≤ C₀ * ‖jetTuple u hu‖) :
    ∃ C, ∀ F : ↥(LinearMap.range (jetLM n hUo q)),
      ‖jetPsiLM q D hUo hmem hγ F‖
        ≤ C * ‖Submodule.inclusion (LinearMap.range (jetLM n hUo q)).le_topologicalClosure F‖ :=
  ⟨C₀, fun F => jetPsiLM_norm_le q D hUo hmem hγ hbound F⟩

/-- **`Ψ_γ^0` 在 `V_q` 上与 `Ψ_γ` 一致**（笔记 Step 4 第 4 句「且在 `V_{q}` 上与
`\Psi_{\gamma}` 一致」）。 -/
theorem jetPsiExt_apply_jet (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {γ : MultiIndex n} (hγ : γ.length ≤ q) {C₀ : ℝ}
    (hbound : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc 2 q D.U u),
      ‖jetTuple (D.op u) (hmem u hu)‖ ≤ C₀ * ‖jetTuple u hu‖)
    (u : wkpSub n D.U q) :
    jetPsiExt q D hUo hmem hγ
        (Submodule.inclusion (LinearMap.range (jetLM n hUo q)).le_topologicalClosure
          (jetToRange q D hUo u))
      = jetPsiHom q D hUo hmem hγ u := by
  rw [jetPsiExt, LinearMap.extendOfNorm_eq (denseRange_inclusion_topologicalClosure _)
    (jetPsiLM_exists_bound q D hUo hmem hγ hbound)]
  exact jetPsiLM_apply q D hUo hmem hγ u

/-- **`‖Ψ_γ^0‖ ≤ C₀`**（笔记 Step 4 第 4 句「`\Psi_{\gamma}^{0}` 线性、连续、
`\|\Psi_{\gamma}^{0}\|\leqslant C_{0}`」）。 -/
theorem jetPsiExt_norm_le (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {γ : MultiIndex n} (hγ : γ.length ≤ q) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hbound : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc 2 q D.U u),
      ‖jetTuple (D.op u) (hmem u hu)‖ ≤ C₀ * ‖jetTuple u hu‖) :
    ‖jetPsiExt q D hUo hmem hγ‖ ≤ C₀ :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_inclusion_topologicalClosure _) hC₀
    (fun F => jetPsiLM_norm_le q D hUo hmem hγ hbound F)

/-- **`Φ_γ := Ψ_γ^0 ∘ P`**（笔记 Step 4 第 5 句）：`P` 是 `ℋ_q` 到闭子空间 `V̄_q` 的正交投影。

`V̄_q = V_q.topologicalClosure` 是闭子模、`ℋ_q` 完备，故 `↥V̄_q` 完备
（`Submodule.isClosed_topologicalClosure` 给出闭性、`IsClosed.completeSpace_coe` 给出完备性，
两者都由实例搜索自动找到），于是 `Submodule.orthogonalProjectionOnto` 可用。 -/
noncomputable def jetPhi (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {γ : MultiIndex n} (hγ : γ.length ≤ q) : JetL2 n D.U q →L[ℝ] L2Rn n :=
  (jetPsiExt q D hUo hmem hγ).comp
    (Submodule.orthogonalProjectionOnto
      (K := (LinearMap.range (jetLM n hUo q)).topologicalClosure))

/-- `jetPhi` 的展开式（`def` 的 `rfl` 引理，供后续改写）。 -/
theorem jetPhi_apply (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {γ : MultiIndex n} (hγ : γ.length ≤ q) (y : JetL2 n D.U q) :
    jetPhi q D hUo hmem hγ y
      = jetPsiExt q D hUo hmem hγ
          ((LinearMap.range (jetLM n hUo q)).topologicalClosure.orthogonalProjectionOnto y) :=
  rfl

/-- **`‖Φ_γ‖ ≤ C₀`**（笔记 Step 4 末句）：`‖Φ_γ y‖ ≤ C₀‖P y‖ ≤ C₀‖y‖`。 -/
theorem jetPhi_norm_le (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {γ : MultiIndex n} (hγ : γ.length ≤ q) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hbound : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc 2 q D.U u),
      ‖jetTuple (D.op u) (hmem u hu)‖ ≤ C₀ * ‖jetTuple u hu‖) :
    ‖jetPhi q D hUo hmem hγ‖ ≤ C₀ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC₀ (fun y => ?_)
  rw [jetPhi_apply]
  have h1 : ‖jetPsiExt q D hUo hmem hγ
        ((LinearMap.range (jetLM n hUo q)).topologicalClosure.orthogonalProjectionOnto y)‖
      ≤ C₀ * ‖(LinearMap.range (jetLM n hUo q)).topologicalClosure.orthogonalProjectionOnto y‖ :=
    LinearMap.norm_extendOfNorm_apply_le (denseRange_inclusion_topologicalClosure _) C₀
      (fun F => jetPsiLM_norm_le q D hUo hmem hγ hbound F) _
  have h2 : ‖(LinearMap.range (jetLM n hUo q)).topologicalClosure.orthogonalProjectionOnto y‖
      ≤ ‖y‖ :=
    Submodule.norm_orthogonalProjectionOnto_apply_le _ y
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hC₀)

/-- **Step 5 的主链**：`Φ_γ(jetLM u) = Ψ_γ^0(P F) = Ψ_γ^0(F) = Ψ_γ(F) = [D^γEu]`。

笔记 L376 的四步等式在此逐段落地：
* `jetPhi_apply`：`Φ_γ(F) = Ψ_γ^0(PF)`；
* `hproj`：`F ∈ V_q ⊆ V̄_q` ⟹ `PF = F`（`orthogonalProjectionOnto_mem_subspace_eq_self`）；
* `jetPsiExt_apply_jet`：`Ψ_γ^0` 在 `V_q` 上与 `Ψ_γ` 一致；
* `jetPsiLM_apply`（= `jetPsiHom` 的定义）：`Ψ_γ(F) = [D^γEu]`。 -/
theorem jetPhi_apply_jet (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {γ : MultiIndex n} (hγ : γ.length ≤ q) {C₀ : ℝ}
    (hbound : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc 2 q D.U u),
      ‖jetTuple (D.op u) (hmem u hu)‖ ≤ C₀ * ‖jetTuple u hu‖)
    (u : wkpSub n D.U q) :
    jetPhi q D hUo hmem hγ (jetLM n hUo q u) = jetPsiHom q D hUo hmem hγ u := by
  rw [jetPhi_apply]
  have hproj : (LinearMap.range (jetLM n hUo q)).topologicalClosure.orthogonalProjectionOnto
        (jetLM n hUo q u)
      = Submodule.inclusion (LinearMap.range (jetLM n hUo q)).le_topologicalClosure
          (jetToRange q D hUo u) := by
    have hv : (Submodule.inclusion (LinearMap.range (jetLM n hUo q)).le_topologicalClosure
          (jetToRange q D hUo u)
        : ↥((LinearMap.range (jetLM n hUo q)).topologicalClosure))
        = ⟨jetLM n hUo q u, subset_closure (LinearMap.mem_range_self _ u)⟩ := rfl
    rw [hv]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      ⟨jetLM n hUo q u, subset_closure (LinearMap.mem_range_self _ u)⟩
  rw [hproj, jetPsiExt, LinearMap.extendOfNorm_eq (denseRange_inclusion_topologicalClosure _)
    (jetPsiLM_exists_bound q D hUo hmem hγ hbound)]
  exact jetPsiLM_apply q D hUo hmem hγ u

/-- **「任意弱导数代表元」版本（笔记 L358/L376 的 `g_\beta`）**：若 `F` 与某个
`u : W^{q,2}(U)` 给出同一个 `V_q` 元素（`jetLM u = F`，即 `F = ([g_β])` 而 `g_β` 是
`D^βu` 的任一弱导数代表元），则 `Φ_γ F = [D^γEu]`。由 `jetPhi_apply_jet` 替换即得。 -/
theorem jetPhi_apply_of_jetLM_eq (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {γ : MultiIndex n} (hγ : γ.length ≤ q) {C₀ : ℝ}
    (hbound : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc 2 q D.U u),
      ‖jetTuple (D.op u) (hmem u hu)‖ ≤ C₀ * ‖jetTuple u hu‖)
    {F : JetL2 n D.U q} {u : wkpSub n D.U q} (hF : jetLM n hUo q u = F) :
    jetPhi q D hUo hmem hγ F = jetPsiHom q D hUo hmem hγ u := by
  rw [← hF]
  exact jetPhi_apply_jet q D hUo hmem hγ hbound u

end Extend

/-! ## 3. 主结论：`lemma:ch05-扩张算子-H2连续` 的 Step 4–5 合取 -/

section Main

variable [NeZero n] (q : ℕ) (D : ExtOpData (n := n) q)

/-- **`lemma:ch05-扩张算子-H2连续`（Step 4–5 的合取形式）**。

笔记 L354–358 的结论：对每个 `|γ| ≤ q`，存在连续线性算子
`Φ_γ : ∏_{|β|≤q} L²(U) → L²(ℝⁿ)`、`‖Φ_γ‖ ≤ C₀`，使对每个 `u ∈ W^{q,2}(U)` 与
`D^βu` 的任意弱导数代表元 `g_β` 都有 `Φ_γ(([g_β])) = [D^γEu]`。

Lean 形式：`∃ Φ, ‖Φ‖ ≤ C₀ ∧ ∀ u, Φ (jetLM u) = jetPsiHom u`，其中
`jetLM u = ([D^βu])_{|β|≤q} ∈ ℋ_q`、`jetPsiHom u = [D^γEu]`。
「任意弱导数代表元」的量化由 `jetPhi_apply_of_jetLM_eq` 给出，此处不重复陈述。

假设：`hUo`（`U` 开）、`hmem`（`Eu ∈ W^{q,2}(ℝⁿ)`）、`hbound`（`‖Eu‖_{H^q} ≤ C₀‖u‖_{H^q}`）、
`hC₀ : 0 < C₀`（笔记的 `C₀ > 0`）。结论未加强：`‖Φ‖ ≤ C₀` 是算子范数界；
`Φ` 不依赖 `u`（`∀ u` 在 `∃ Φ` 之内）。 -/
theorem exists_jetPhi (hUo : IsOpen D.U)
    (hmem : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemWkpOnLoc 2 q D.U u →
      extMemWkpOnLoc 2 q Set.univ (D.op u))
    {γ : MultiIndex n} (hγ : γ.length ≤ q) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hbound : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc 2 q D.U u),
      ‖jetTuple (D.op u) (hmem u hu)‖ ≤ C₀ * ‖jetTuple u hu‖) :
    ∃ Φ : JetL2 n D.U q →L[ℝ] L2Rn n, ‖Φ‖ ≤ C₀ ∧
      ∀ (u : wkpSub n D.U q), Φ (jetLM n hUo q u) = jetPsiHom q D hUo hmem hγ u :=
  ⟨jetPhi q D hUo hmem hγ,
    jetPhi_norm_le q D hUo hmem hγ (le_of_lt hC₀) hbound,
    fun u => jetPhi_apply_jet q D hUo hmem hγ hbound u⟩

end Main

end ch05s09

end LeanProject.PDE
