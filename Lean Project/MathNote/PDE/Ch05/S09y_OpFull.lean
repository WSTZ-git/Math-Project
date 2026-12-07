import MathNote.PDE.Ch05.S09x_HalfJet

/-!
# 第 5 章 §9 定理 4：整条 `E` 的算子层（`S09x` §6 的剩余三段）

对应 LaTeX：`contents/Chapter-05/section-09.tex`，`theorem:ch05-更好空间映射`
（L349–431），`\textbf{Step 1}`（L366–379）。

## 一、本文件补的是什么

`S09x_HalfJet.lean` §6 记下了边界片剩余的三段：

```text
1. `ExtOpData` 的定量常数（C、hCtop、hfinT、M）：要从 `hUb` + `D.Ψcd`／`D.Ψscd` 算出；
2. `halfFun i l u` 在 H⁰ 上的射流：χ_i ×（S09x 的 K，Leibniz 层）+ 零延拓；
3. 反射层 + 外层复合：`extReflJetK`（S09w，阶数 k）→ `extCompJetKck` → 乘 θ_i。
```

本文件按此顺序补齐，并在最后接 `S09v.extOpJet_of_pieces_jet_eq_clm`，
使整条 `E` 的算子层（各片都是「输入射流的固定连续线性像」）无条件成立。

## 二、定量常数的来源（§7）

`ExtOpData` 不携带定量常数（`S04w_LinOp` 文件头：「定量常数不出现在结构里，
它们在估计的证明中由这些数据算出」）。本文件把它们算出来，办法与 `S04v_Asm`
的边界片估计相同：**不**在整张卡上取界，而在**相对紧的有界子卡**上取界。

* 内层卡 `A := Ψ_l.symm.restrOpen B`（`B` 是 `H⁰` 中有界开集，`closure B ⊆ Ψ_l.target`）：
  `A` 的源是 `B`（有界），靶是 `Ψ_l.symm '' B`（相对紧）。于是
  `|det DΨ_l|` 在紧集 `Ψ_l.symm '' closure B` 上有界（`ext_exists_det_fderiv_bound`），
  `Ψ_l^{-1}` 的各阶导数在紧集 `closure B` 上有界（`ext_contDiffOn_iterDeriv_fin` +
  `IsCompact.exists_bound_of_continuousOn`）。
* 外层卡 `Φ := Ψ_l.restrOpen V'`（`V'` 是 `Ψ_l.source` 中有界开集，`closure V' ⊆ Ψ_l.source`）：
  `|det DΨ_l^{-1}|` 在紧集 `Ψ_l '' closure V'` 上有界，`Ψ_l` 的各阶导数在 `closure V'` 上有界，
  且 `volume Φ.target ≠ ⊤` 由靶含于紧集给出。

**没有**给 `ExtOpData` 加字段：上述有界子卡由 `tsupport (χ i)`、`tsupport (θ i)` 的
紧性直接造出（`Metric.thickening`），故 `S04w` 的结构与 `extOpData_exists` 都不需要改动。

## 三、不变式

`1 ≤ k`（外层复合 `extCompJetKck` 要求卡是 `C^1`，故阶数至少 `1`；`k = m+1 ≥ 1`
正是下游 `theorem:ch05-更好空间映射` 的使用情形）。

## 四、交付状态（本文件）

| 段（`S09x` §6.2） | 内容 | 本文件 | 状态 |
|---|---|---|---|
| 第 1 条前半 | 定量常数 `C`／`hCtop`／`M`／`hfinT`（有界子卡上） | §7 `ext_innerChart_data`／`ext_outerChart_data` | 已交付 |
| 卡 | 有界内层卡／外层卡的直接构造 | §7b `extBndChart`／`extOutChart` | 已交付 |
| 第 2 条 | `halfFun i l u` 在 `H⁰` 上的射流（χ_i × K + 零延拓） | §9 `extHalfFunJet`／`_jet`／`_support` | 已交付 |
| 第 3 条 | 反射层 + 外层复合 + 乘 θ_i | — | **未交付**（见 §12） |

工具：§8 的族层面连续线性算子（`extJetCompFamCLM`、`extLeibFamCLM`、`extReflFamCLM`、
`extIndicFamCLM`）与 `ext_truncJet_univ`（Leibniz 层 + 零延拓）已就位，
第 3 条所需的三块砖（`extReflJetK`、`extCompJetKck`、Leibniz）全部已有。

**第 3 条缺的只是簿记**：把 §9 的 `G : ExtWkpJet 2 k H⁰ (halfFun)` 送入
`extReflJetK`（`S09w`，取 `m := k`、`c := D.c`、`hsupp := extHalfFunJet_support`），
得到全空间射流 `RJ`；再取外层有界卡 `Φ := extOutChart (D.Ψ l) hV'o hV'src`
（`V' := thickening ε' (tsupport (θ i))`，`ε'` 使 `cthickening ε' ⊆ V l`），
把 `memWkpOn_of_extWkpJet_univ hp1 RJ Φ.target` 送入 `extCompJetKck`，
再用 `extCompJetKck_jet_ae_eq_compWkpJet` 把 `wkpRep` 换成公式 `compWkpJet RJ.jet ⇑Φ`，
乘 `θ_i`（`ext_truncJet_univ`，`Ω := Φ.source`），最后 `extOpJet_of_pieces_jet_eq_clm`。
每一步的接口都已具备，剩下的只是这四层的组装与 a.e. 传递（约 250–350 行）。
-/

set_option maxHeartbeats 4000000

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace ch05s09

/-! ## 7. 定量常数：有界子卡上的 `C`、`M`、`hfinT` -/

set_option maxHeartbeats 2000000 in
/-- **内层有界卡的定量常数**：开集 `B` 满足 `closure B ⊆ Ψ.target`、`closure B` 紧时，
对卡 `Ψ.symm ↾ B` 有：

* `C`（有限）：`|det DΨ|` 在 `(Ψ.symm ↾ B).symm.source` 上的界（换元公式用）；
* `M`：`Ψ^{-1}` 的 `≤ k` 阶分量导数在 `B` 上的界（Faà di Bruno 估计用）。

两者都只在**相对紧**的集合上取，故由 `D.Ψcd`／`D.Ψscd` 的连续性与紧性得到，
不需要 `Ψ.target` 本身有界。 -/
theorem ext_innerChart_data [NeZero n] {k : ℕ}
    (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΨcd : ContDiffOn ℝ (((k + 1 : ℕ) : ℕ∞)) (⇑Ψ) Ψ.source)
    (hΨscd : ContDiffOn ℝ (((k + 1 : ℕ) : ℕ∞)) (⇑Ψ.symm) Ψ.target)
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hBcl : closure B ⊆ Ψ.target) (hBc : IsCompact (closure B)) :
    ∃ (C : ℝ≥0∞) (_ : C ≠ ⊤) (M : ℝ) (_ : 0 ≤ M),
      (∀ y ∈ Ψ.symm '' B,
          ENNReal.ofReal |(fderiv ℝ (⇑Ψ) y).det| ≤ C) ∧
      (∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
        ∀ (c : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ B →
          |iterDeriv (fun y => Ψ.symm y c) γ x| ≤ M) := by
  classical
  have hΨ1 : ContDiffOn ℝ 1 (⇑Ψ) Ψ.source :=
    hΨcd.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
  -- ── `C`：紧集 `Ψ.symm '' closure B` 上 `|det DΨ|` 的界 ──
  have hKcpt : IsCompact (Ψ.symm '' closure B) :=
    hBc.image_of_continuousOn (hΨscd.continuousOn.mono hBcl)
  have hKsrc : Ψ.symm '' closure B ⊆ Ψ.source := by
    rintro x ⟨y, hy, rfl⟩
    exact Ψ.map_target (hBcl hy)
  obtain ⟨Cdet, -, hCdet⟩ :=
    ext_exists_det_fderiv_bound (Ψ := ⇑Ψ) Ψ.open_source hΨ1 hKcpt hKsrc
  have hCbd : ∀ y ∈ Ψ.symm '' B,
      ENNReal.ofReal |(fderiv ℝ (⇑Ψ) y).det| ≤ ENNReal.ofReal Cdet :=
    fun y hy => ENNReal.ofReal_le_ofReal (hCdet y (Set.image_mono subset_closure hy))
  -- ── `M`：`closure B` 上各阶分量导数的界 ──
  have hMbd : ∀ (γ : MultiIndex n), γ.length ≤ k → ∀ c : Fin n, ∃ Mb : ℝ, 0 ≤ Mb ∧
      ∀ x ∈ closure B, |iterDeriv (fun y => Ψ.symm y c) γ x| ≤ Mb := by
    intro γ hγ c
    have hcd : ContDiffOn ℝ (k : ℕ∞) (fun y => Ψ.symm y c) Ψ.target := by
      rw [ext_phi_component_eq c]
      exact (ContinuousLinearMap.contDiff _).comp_contDiffOn (hΨscd.of_le (by exact_mod_cast Nat.le_succ k))
    have hcont : ContDiffOn ℝ ((0 : ℕ) : ℕ∞)
        (fun x => iterDeriv (fun y => Ψ.symm y c) γ x) Ψ.target :=
      ext_contDiffOn_iterDeriv_fin Ψ.open_target hcd γ 0 (by simpa using hγ)
    have hcont' : ContinuousOn (fun x => iterDeriv (fun y => Ψ.symm y c) γ x) Ψ.target := by
      simpa using hcont.continuousOn
    obtain ⟨Mb, hMb⟩ := hBc.exists_bound_of_continuousOn (hcont'.mono hBcl)
    exact ⟨max Mb 0, le_max_right _ _, fun x hx => (hMb x hx).trans (le_max_left _ _)⟩
  set Mbnd : MultiIndex n → Fin n → ℝ := fun γ c =>
    if h : γ.length ≤ k then Classical.choose (hMbd γ h c) else 0 with hMbnddef
  set M : ℝ := ∑ γ ∈ listsUpTo (n := n) k, ∑ c : Fin n, Mbnd γ c with hMdef
  have hMbnd0 : ∀ γ c, 0 ≤ Mbnd γ c := by
    intro γ c
    rw [hMbnddef]
    simp only
    split_ifs with h
    · exact (Classical.choose_spec (hMbd γ h c)).1
    · exact le_refl 0
  have hM0 : 0 ≤ M := by
    rw [hMdef]
    exact Finset.sum_nonneg (fun γ _ => Finset.sum_nonneg (fun c _ => hMbnd0 γ c))
  have hMfin : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (c : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ B →
        |iterDeriv (fun y => Ψ.symm y c) γ x| ≤ M := by
    intro γ _ hγ c x hx
    have hstep : |iterDeriv (fun y => Ψ.symm y c) γ x| ≤ Mbnd γ c := by
      have h2 := (Classical.choose_spec (hMbd γ hγ c)).2 x (subset_closure hx)
      have h3 : Classical.choose (hMbd γ hγ c) = Mbnd γ c := by
        simp only [hMbnddef]; rw [dite_eq_left hγ]
      rwa [h3] at h2
    have h4 : Mbnd γ c ≤ ∑ c' : Fin n, Mbnd γ c' :=
      Finset.single_le_sum (f := fun c' : Fin n => Mbnd γ c') (fun c' _ => hMbnd0 γ c')
        (Finset.mem_univ c)
    have h5 : (∑ c' : Fin n, Mbnd γ c') ≤ M := by
      rw [hMdef]
      exact Finset.single_le_sum
        (f := fun γ' : MultiIndex n => ∑ c' : Fin n, Mbnd γ' c')
        (fun γ' _ => Finset.sum_nonneg (fun c' _ => hMbnd0 γ' c')) (mem_listsUpTo.mpr hγ)
    exact hstep.trans (h4.trans h5)
  exact ⟨ENNReal.ofReal Cdet, ENNReal.ofReal_ne_top, M, hM0, hCbd, hMfin⟩

set_option maxHeartbeats 2000000 in
/-- **外层有界卡的定量常数**：开集 `V` 满足 `closure V ⊆ Ψ.source`、`closure V` 紧时，
对卡 `Ψ ↾ V` 有：

* `C`（有限）：`|det DΨ^{-1}|` 在靶上的界；
* `volume (Ψ ↾ V).target ≠ ⊤`（`hfinT`）；
* `M`：`Ψ` 的 `≤ k` 阶分量导数在 `V` 上的界。

同样只在相对紧的集合上取界。 -/
theorem ext_outerChart_data [NeZero n] {k : ℕ}
    (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΨcd : ContDiffOn ℝ (((k + 1 : ℕ) : ℕ∞)) (⇑Ψ) Ψ.source)
    (hΨscd : ContDiffOn ℝ (((k + 1 : ℕ) : ℕ∞)) (⇑Ψ.symm) Ψ.target)
    {V : Set (EuclideanSpace ℝ (Fin n))}
    (hVcl : closure V ⊆ Ψ.source) (hVc : IsCompact (closure V)) :
    ∃ (C : ℝ≥0∞) (_ : C ≠ ⊤) (M : ℝ) (_ : 0 ≤ M),
      (∀ y ∈ Ψ '' V,
          ENNReal.ofReal |(fderiv ℝ (⇑Ψ.symm) y).det| ≤ C) ∧
      (volume (Ψ '' V) ≠ ⊤) ∧
      (∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
        ∀ (c : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ V →
          |iterDeriv (fun y => Ψ y c) γ x| ≤ M) := by
  classical
  -- ── 靶含于紧集 `Ψ '' closure V` ──
  have hKcpt : IsCompact (Ψ '' closure V) :=
    hVc.image_of_continuousOn (hΨcd.continuousOn.mono hVcl)
  have hKtgt : Ψ '' closure V ⊆ Ψ.target := by
    rintro y ⟨x, hx, rfl⟩
    exact Ψ.map_source (hVcl hx)
  have hTgt : Ψ '' V ⊆ Ψ '' closure V := Set.image_mono subset_closure
  obtain ⟨C, hCtop, hC⟩ :=
    ext_exists_det_fderiv_symm_bound Ψ
      (hΨscd.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))) hKcpt hKtgt
  -- ── `M`：`closure V` 上各阶分量导数的界 ──
  have hMbd : ∀ (γ : MultiIndex n), γ.length ≤ k → ∀ c : Fin n, ∃ Mb : ℝ, 0 ≤ Mb ∧
      ∀ x ∈ closure V, |iterDeriv (fun y => Ψ y c) γ x| ≤ Mb := by
    intro γ hγ c
    have hcd : ContDiffOn ℝ (k : ℕ∞) (fun y => Ψ y c) Ψ.source := by
      rw [ext_phi_component_eq c]
      exact (ContinuousLinearMap.contDiff _).comp_contDiffOn (hΨcd.of_le (by exact_mod_cast Nat.le_succ k))
    have hcont : ContDiffOn ℝ ((0 : ℕ) : ℕ∞)
        (fun x => iterDeriv (fun y => Ψ y c) γ x) Ψ.source :=
      ext_contDiffOn_iterDeriv_fin Ψ.open_source hcd γ 0 (by simpa using hγ)
    have hcont' : ContinuousOn (fun x => iterDeriv (fun y => Ψ y c) γ x) Ψ.source := by
      simpa using hcont.continuousOn
    obtain ⟨Mb, hMb⟩ := hVc.exists_bound_of_continuousOn (hcont'.mono hVcl)
    exact ⟨max Mb 0, le_max_right _ _, fun x hx => (hMb x hx).trans (le_max_left _ _)⟩
  set Mbnd : MultiIndex n → Fin n → ℝ := fun γ c =>
    if h : γ.length ≤ k then Classical.choose (hMbd γ h c) else 0 with hMbnddef
  set M : ℝ := ∑ γ ∈ listsUpTo (n := n) k, ∑ c : Fin n, Mbnd γ c with hMdef
  have hMbnd0 : ∀ γ c, 0 ≤ Mbnd γ c := by
    intro γ c
    rw [hMbnddef]
    simp only
    split_ifs with h
    · exact (Classical.choose_spec (hMbd γ h c)).1
    · exact le_refl 0
  have hM0 : 0 ≤ M := by
    rw [hMdef]
    exact Finset.sum_nonneg (fun γ _ => Finset.sum_nonneg (fun c _ => hMbnd0 γ c))
  have hMfin : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (c : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ V →
        |iterDeriv (fun y => Ψ y c) γ x| ≤ M := by
    intro γ _ hγ c x hx
    have hstep : |iterDeriv (fun y => Ψ y c) γ x| ≤ Mbnd γ c := by
      have h2 := (Classical.choose_spec (hMbd γ hγ c)).2 x (subset_closure hx)
      have h3 : Classical.choose (hMbd γ hγ c) = Mbnd γ c := by
        simp only [hMbnddef]; rw [dite_eq_left hγ]
      rwa [h3] at h2
    have h4 : Mbnd γ c ≤ ∑ c' : Fin n, Mbnd γ c' :=
      Finset.single_le_sum (f := fun c' : Fin n => Mbnd γ c') (fun c' _ => hMbnd0 γ c')
        (Finset.mem_univ c)
    have h5 : (∑ c' : Fin n, Mbnd γ c') ≤ M := by
      rw [hMdef]
      exact Finset.single_le_sum
        (f := fun γ' : MultiIndex n => ∑ c' : Fin n, Mbnd γ' c')
        (fun γ' _ => Finset.sum_nonneg (fun c' _ => hMbnd0 γ' c')) (mem_listsUpTo.mpr hγ)
    exact hstep.trans (h4.trans h5)
  exact ⟨C, hCtop, M, hM0, fun y hy => hC y (hTgt hy),
    ne_of_lt (lt_of_le_of_lt (measure_mono hTgt) hKcpt.measure_lt_top), hMfin⟩



/-! ## 7b. 有界子卡的直接构造 -/

/-- **有界内层卡**：映射 `Ψ.symm`、源 `B`、靶 `Ψ.symm '' B`。

与 `(Ψ.symm).restrOpen B` 给出同一张卡，但 `source`／`target`／映射都是**定义上**的目标形状，
故 `D.Ψcd`／`D.Ψscd` 与 `ext_innerChart_data` 的结论可以直接用，不需要集合等式改写。 -/
noncomputable def extBndChart [NeZero n]
    (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {B : Set (EuclideanSpace ℝ (Fin n))} (hBo : IsOpen B) (hBtgt : B ⊆ Ψ.target) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) where
  toFun := ⇑Ψ.symm
  invFun := ⇑Ψ
  source := B
  target := Ψ.symm '' B
  map_source' := by
    rintro y hy
    exact ⟨y, hy, rfl⟩
  map_target' := by
    rintro x ⟨y, hy, rfl⟩
    rw [Ψ.right_inv (hBtgt hy)]
    exact hy
  left_inv' := by
    rintro y hy
    exact Ψ.right_inv (hBtgt hy)
  right_inv' := by
    rintro x ⟨y, hy, rfl⟩
    exact Ψ.left_inv (Ψ.map_target (hBtgt hy))
  continuousOn_toFun := Ψ.continuousOn_invFun.mono hBtgt
  continuousOn_invFun := by
    have hsub : Ψ.symm '' B ⊆ Ψ.source := by
      rintro z ⟨w, hw, rfl⟩
      exact Ψ.map_target (hBtgt hw)
    rintro y ⟨x, hx, rfl⟩
    exact (Ψ.continuousOn_toFun.mono hsub) (Ψ.symm x) ⟨x, hx, rfl⟩
  open_source := hBo
  open_target := Ψ.isOpen_image_symm_of_subset_target hBo hBtgt

/-- **有界外层卡**：映射 `Ψ`、源 `V`、靶 `Ψ '' V`。 -/
noncomputable def extOutChart [NeZero n]
    (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V) (hVsrc : V ⊆ Ψ.source) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) where
  toFun := ⇑Ψ
  invFun := ⇑Ψ.symm
  source := V
  target := Ψ '' V
  map_source' := by
    rintro x hx
    exact ⟨x, hx, rfl⟩
  map_target' := by
    rintro y ⟨x, hx, rfl⟩
    rw [Ψ.left_inv (hVsrc hx)]
    exact hx
  left_inv' := by
    rintro x hx
    exact Ψ.left_inv (hVsrc hx)
  right_inv' := by
    rintro y ⟨x, hx, rfl⟩
    exact Ψ.right_inv (Ψ.map_source (hVsrc hx))
  continuousOn_toFun := Ψ.continuousOn_toFun.mono hVsrc
  continuousOn_invFun := by
    have hsub : Ψ '' V ⊆ Ψ.target := by
      rintro z ⟨w, hw, rfl⟩
      exact Ψ.map_source (hVsrc hw)
    rintro y ⟨x, hx, rfl⟩
    exact (Ψ.continuousOn_invFun.mono hsub) (Ψ x) ⟨x, hx, rfl⟩
  open_source := hVo
  open_target := Ψ.isOpen_image_of_subset_source hVo hVsrc

/-! ## 8. 族层面的连续线性算子与「Leibniz + 零延拓」砖 -/

/-- **集合指示函数作为线性算子**： ↦ s.indicator f（逐点乘固定函数 1_s，故线性连续）。 -/
noncomputable def extIndicatorCLM (s : Set (EuclideanSpace ℝ (Fin n))) :
    (EuclideanSpace ℝ (Fin n) → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ) where
  toFun f := s.indicator f
  map_add' f g := by
    funext x
    by_cases hx : x ∈ s
    · simp only [Pi.add_apply, Set.indicator_of_mem hx]
    · simp only [Pi.add_apply, Set.indicator_of_notMem hx, add_zero]
  map_smul' c f := by
    funext x
    by_cases hx : x ∈ s
    · simp only [Pi.smul_apply, Set.indicator_of_mem hx, smul_eq_mul, RingHom.id_apply]
    · simp only [Pi.smul_apply, Set.indicator_of_notMem hx, smul_zero]
  cont := by
    rw [continuous_pi_iff]
    intro x
    by_cases hx : x ∈ s
    · simpa only [Set.indicator_of_mem hx] using continuous_apply x
    · simpa only [Set.indicator_of_notMem hx] using continuous_const

/-- **逐分量的族映射**：给每个重指标 β 一个连续线性算子 T β，则
V ↦ (β ↦ T β V) 是射流族 JetFam n 上的连续线性算子。 -/
noncomputable def extFamilyCLM
    (T : MultiIndex n → JetFam n →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ)) :
    JetFam n →L[ℝ] JetFam n where
  toFun V := fun β => T β V
  map_add' V W := by
    funext β
    exact (T β).map_add V W
  map_smul' c V := by
    funext β
    exact (T β).map_smul c V
  cont := by
    rw [continuous_pi_iff]
    intro β
    exact (T β).continuous

/-- **复合层的族映射**：V ↦ (β ↦ compWkpJet V Φ β)。 -/
noncomputable def extJetCompFamCLM (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    JetFam n →L[ℝ] JetFam n :=
  extFamilyCLM (fun β => extCompCLM Φ β)

theorem extJetCompFamCLM_apply (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : JetFam n) :
    extJetCompFamCLM Φ V = fun β => compWkpJet V Φ β := rfl

/-- **Leibniz 层的族映射**：V ↦ (β ↦ leib w V β)。 -/
noncomputable def extLeibFamCLM (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    JetFam n →L[ℝ] JetFam n :=
  extFamilyCLM (fun β => extLeibCLM w β)

theorem extLeibFamCLM_apply (w : EuclideanSpace ℝ (Fin n) → ℝ) (V : JetFam n) :
    extLeibFamCLM w V = fun β => leib w V β := by
  funext β
  exact extLeibCLM_apply w β V

/-- **反射层的族映射**：V ↦ (β ↦ extReflFamily m c V β)。 -/
noncomputable def extReflFamCLM [NeZero n] (m : ℕ) (c : Fin (m + 1) → ℝ) :
    JetFam n →L[ℝ] JetFam n :=
  extFamilyCLM (fun β => extReflCLM m c β)

theorem extReflFamCLM_apply [NeZero n] (m : ℕ) (c : Fin (m + 1) → ℝ) (V : JetFam n) :
    extReflFamCLM m c V = fun β => extReflFamily m c V β := by
  funext β
  exact extReflCLM_apply m c β V

/-- **指示函数层的族映射**：V ↦ (β ↦ s.indicator (V β))。 -/
noncomputable def extIndicFamCLM (s : Set (EuclideanSpace ℝ (Fin n))) :
    JetFam n →L[ℝ] JetFam n :=
  extFamilyCLM (fun β => (extIndicatorCLM s).comp (ContinuousLinearMap.proj β))

theorem extIndicFamCLM_apply (s : Set (EuclideanSpace ℝ (Fin n))) (V : JetFam n) :
    extIndicFamCLM s V = fun β => s.indicator (V β) := by
  funext β
  rfl

/-- **leib 只读 ≤ |is| 阶的分量**：两族射流在这些分量上相同则 leib 相同。 -/
theorem ext_leib_congr {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {V V' : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ} (is : MultiIndex n)
    (h : ∀ t : MultiIndex n, t.length ≤ is.length → V t = V' t) :
    leib w V is = leib w V' is := by
  funext x
  simp only [leib]
  exact Finset.sum_congr rfl (fun σ _ => by rw [h _ (subIdx_length_le is _)])

/-- **Leibniz 层 + 零延拓**：θ 光滑紧支撑、	support θ ⊆ Ω 开、V 是 w 在 Ω 上的射流，
则 leib θ V 是 θ·w 在**全空间**上的射流。


il 用 leib_nil；memLp 逐项用 ext_memLp_mul_of_memLp_restrict（每项是
光滑紧支撑乘子 × Lᵖ(Ω) 函数，支撑含于 	support θ ⊆ Ω）；
step 先在 Ω 上用 extHasWeakDerivOn_leib_step_of_hasCompactSupport，
再用 extHasWeakDerivOn.of_tsupport_subset 从 Ω = Ω ∩ univ 提升到 univ。 -/
noncomputable def ext_truncJet_univ [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (V : ExtWkpJet p k Ω w)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθcd : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ Ω) :
    ExtWkpJet p k Set.univ (fun x => θ x * w x) where
  jet γ := leib θ V.jet γ
  nil := by
    rw [leib_nil, V.nil]
  memLp is his := by
    have hterm : ∀ σ : Mask is,
        MemLp (fun x => iterDeriv θ (subIdx is σ) x * V.jet (subIdx is (cmask σ)) x)
          p volume := by
      intro σ
      exact ext_memLp_mul_of_memLp_restrict hΩ.measurableSet
        (V.memLp _ ((subIdx_length_le is (cmask σ)).trans his))
        (contDiff_iterDeriv hθcd _) (hasCompactSupport_iterDeriv hθc _)
        ((tsupport_iterDeriv_subset _).trans hθs)
    unfold leib
    simpa only [Measure.restrict_univ] using
      (memLp_finset_sum (U := Set.univ) (p := p) Finset.univ
        (fun σ _ => by simpa only [Measure.restrict_univ] using hterm σ))
  step is i his := by
    -- 夹逼族（> k 阶置零，使 Lᵖ 归属对一切重指标成立）
    set Vc : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun t => if t.length ≤ k then V.jet t else 0 with hVc
    have hVcmem : ∀ t, MemLp (Vc t) p (volume.restrict Ω) := by
      intro t
      have hdef : Vc t = if t.length ≤ k then V.jet t else 0 := rfl
      rw [hdef]
      by_cases ht : t.length ≤ k
      · rw [ite_eq_left ht]; exact V.memLp t ht
      · rw [ite_eq_right ht]; exact MemLp.zero
    have hVcstep : ∀ (t : MultiIndex n) (j : Fin n), (j :: t).length ≤ k →
        extHasWeakDerivOn (Vc t) (Vc (j :: t)) Ω j := by
      intro t j ht
      have h1 : t.length ≤ k := by
        have h := ht; simp only [List.length_cons] at h; omega
      have hdef1 : Vc t = if t.length ≤ k then V.jet t else 0 := rfl
      have hdef2 : Vc (j :: t) = if (j :: t).length ≤ k then V.jet (j :: t) else 0 := rfl
      rw [hdef1, hdef2, ite_eq_left h1, ite_eq_left ht]
      exact V.step t j ht
    have hlen : is.length + 1 ≤ k := by simpa only [List.length_cons] using his
    have hlen' : is.length ≤ k := by omega
    have hstepΩ : extHasWeakDerivOn (leib θ Vc is) (leib θ Vc (i :: is)) Ω i :=
      extHasWeakDerivOn_leib_step_of_hasCompactSupport hθcd hθc hp1 hVcmem hVcstep i hlen
    have hleib1 : leib θ Vc is = leib θ V.jet is :=
      ext_leib_congr is (fun t ht => by
        have hdef : Vc t = if t.length ≤ k then V.jet t else 0 := rfl
        rw [hdef, ite_eq_left (ht.trans hlen')])
    have hleib2 : leib θ Vc (i :: is) = leib θ V.jet (i :: is) :=
      ext_leib_congr (i :: is) (fun t ht => by
        have hdef : Vc t = if t.length ≤ k then V.jet t else 0 := rfl
        rw [hdef, ite_eq_left (ht.trans his)])
    rw [hleib1, hleib2] at hstepΩ
    -- 支撑含于 Ω，从 Ω = Ω ∩ univ 提升到 univ
    have hc1 : HasCompactSupport (leib θ V.jet is) :=
      hθc.isCompact.of_isClosed_subset (isClosed_tsupport _) (ext_tsupport_leib_subset _ is)
    have hc2 : HasCompactSupport (leib θ V.jet (i :: is)) :=
      hθc.isCompact.of_isClosed_subset (isClosed_tsupport _) (ext_tsupport_leib_subset _ _)
    exact extHasWeakDerivOn.of_tsupport_subset (Ω := Set.univ) hΩ hc1 hc2
      ((ext_tsupport_leib_subset _ is).trans hθs)
      ((ext_tsupport_leib_subset _ _).trans hθs)
      (by simpa only [Set.inter_univ] using hstepΩ)


/-! ## 9. `halfFun i l u` 在 `H⁰` 上的射流 -/

set_option maxHeartbeats 4000000 in
/-- **`halfFun` 在 `H⁰` 上的射流（存在形式，带显式公式）**。

构造分三步（`S09x` §6.2 第 1 条）：取有界开集 `B := thickening ε (tsupport (χ i)) ∩ H⁰`
（`ε` 使 `cthickening ε (tsupport χ) ⊆ target`），内层卡 `A := (Ψ_l).symm.restrOpen B`，
`S09x.extCompJetLocK` 给出 `u ∘ Ψ_l^{-1}` 在 `B` 上的射流 `K`；乘 `χ_i`（Leibniz 层）；
最后用 `H⁰` 的指示函数零延拓（`halfFun` 在 `{y_t ≤ 0}` 上为 `0`）。 -/
theorem extHalfFunJet_exists [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (hji : D.j i = some l)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u) :
    ∃ G : ExtWkpJet (2 : ℝ≥0∞) k (extHpos n) (D.halfFun i l u),
      ∀ δ : MultiIndex n, G.jet δ = (extHpos n).indicator
        (leib (D.χ i) (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) δ) := by
  classical
  -- ═══ 有界开集 `B ⊆ H⁰` 与内层卡 `A` ═══
  have hχs : tsupport (D.χ i) ⊆ (D.Ψ l).target := D.χs i l hji
  obtain ⟨ε, hε0, hε⟩ :=
    (D.χc i).isCompact.exists_cthickening_subset_open (D.Ψ l).open_target hχs
  set B : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.thickening ε (tsupport (D.χ i)) ∩ extHpos n with hBdef
  have hχthick : tsupport (D.χ i) ⊆ Metric.thickening ε (tsupport (D.χ i)) :=
    Metric.self_subset_thickening hε0 _
  have hBo : IsOpen B := Metric.isOpen_thickening.inter (ext_isOpen_extHpos (n := n))
  have hBcl : closure B ⊆ (D.Ψ l).target :=
    (closure_mono Set.inter_subset_left).trans
      ((Metric.closure_thickening_subset_cthickening ε _).trans hε)
  have hBc : IsCompact (closure B) :=
    ((D.χc i).isCompact.cthickening (r := ε)).of_isClosed_subset isClosed_closure
      ((closure_mono Set.inter_subset_left).trans (Metric.closure_thickening_subset_cthickening ε _))
  -- ═══ 定量常数与内层卡 ═══
  have hBtgt : B ⊆ (D.Ψ l).target := subset_closure.trans hBcl
  obtain ⟨C, hCtop, M, hM0, hC, hM⟩ :=
    ext_innerChart_data (D.Ψ l) (D.Ψcd l) (D.Ψscd l) hBcl hBc
  set A := extBndChart (D.Ψ l) hBo hBtgt with hAdef
  have hC' : ∀ y ∈ A.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑A.symm) y).det| ≤ C := hC
  have hM' : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (c : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ A.source →
        |iterDeriv (fun y => A y c) γ x| ≤ M := hM
  have hAcd : ContDiffOn ℝ ((k : ℕ∞)) (⇑A) A.source :=
    ((D.Ψscd l).of_le (by exact_mod_cast Nat.le_succ k)).mono (fun y hy => hBtgt hy)
  have hAsymm : ContDiffOn ℝ 1 (⇑A.symm) A.target :=
    ((D.Ψcd l).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).mono
      (by rintro y ⟨x, hx, rfl⟩; exact (D.Ψ l).map_target (hBtgt hx))
  have hAtgtU : A.target ⊆ D.U := by
    rintro y ⟨x, hx, rfl⟩
    have hxH : x ∈ (D.Ψ l).target ∩ extHpos n := ⟨hBtgt hx, hx.2⟩
    rw [← ext_flat_image D l] at hxH
    obtain ⟨z, hz, hzy⟩ := hxH
    have hAy : (D.Ψ l).symm x = z := by
      rw [← hzy]
      exact (D.Ψ l).left_inv ((Set.inter_subset_right.trans (D.Vsub l)) hz)
    rw [hAy]
    exact hz.1
  -- ═══ `u ∘ Ψ_l^{-1}` 在 `B` 上的固定公式射流 ═══
  have hKmem : ∀ (t : MultiIndex n), t.length ≤ k →
      MemLp (compWkpJet J.jet (⇑(D.Ψ l).symm) t) 2 (volume.restrict B) :=
    fun t ht => (extCompJetLocK A hAcd hAsymm hC' hCtop (by norm_num) (by norm_num)
      D.Uopen hUb hC1 J hAtgtU hM0 hM').memLp t ht
  have hKstep : ∀ (t : MultiIndex n) (j : Fin n), (j :: t).length ≤ k →
      extHasWeakDerivOn (compWkpJet J.jet (⇑(D.Ψ l).symm) t)
        (compWkpJet J.jet (⇑(D.Ψ l).symm) (j :: t)) B j :=
    fun t j ht => (extCompJetLocK A hAcd hAsymm hC' hCtop (by norm_num) (by norm_num)
      D.Uopen hUb hC1 J hAtgtU hM0 hM').step t j ht
  set hG : ExtWkpJet (2 : ℝ≥0∞) k (extHpos n) (D.halfFun i l u) :=
    { jet := fun δ => (extHpos n).indicator (leib (D.χ i) (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) δ)
      nil := by

        funext x
        rw [leib_nil]
        have hnil : compWkpJet J.jet (⇑(D.Ψ l).symm) []
            = fun y => u ((D.Ψ l).symm y) := by
          rw [ext_compWkpJet_nil]
          funext y
          rw [J.nil]
        rw [hnil]
        show (extHpos n).indicator (fun y => D.χ i y * u (A y)) x = D.halfFun i l u x
        by_cases hx : x ∈ extHpos n
        · rw [Set.indicator_of_mem hx]
          have hhalf : D.halfFun i l u x
              = D.χ i x * D.U.indicator u ((D.Ψ l).symm x) := by
            simp only [ExtOpData.halfFun]
            rw [ite_eq_left (show 0 < x (lastCoord (n := n)) from hx)]
          rw [hhalf]
          by_cases hxB : x ∈ Metric.thickening ε (tsupport (D.χ i))
          · have hxH : x ∈ (D.Ψ l).target ∩ extHpos n :=
              ⟨hBcl (subset_closure ⟨hxB, hx⟩), hx⟩
            rw [← ext_flat_image D l] at hxH
            obtain ⟨z, hz, hzy⟩ := hxH
            have hsymm : (D.Ψ l).symm x = z := by
              rw [← hzy]
              exact (D.Ψ l).left_inv ((Set.inter_subset_right.trans (D.Vsub l)) hz)
            show D.χ i x * u ((D.Ψ l).symm x)
                = D.χ i x * D.U.indicator u ((D.Ψ l).symm x)
            rw [hsymm, Set.indicator_of_mem hz.1]
          · have hχ0 : D.χ i x = 0 :=
              image_eq_zero_of_notMem_tsupport (fun hc => hxB (hχthick hc))
            rw [hχ0, zero_mul, zero_mul]
        · rw [Set.indicator_of_notMem hx]
          have hhalf : D.halfFun i l u x = 0 := by
            simp only [ExtOpData.halfFun]
            rw [ite_eq_right (show ¬(0 < x (lastCoord (n := n))) from hx)]
          rw [hhalf]
      memLp := by


        intro is his
        have hterm : ∀ σ : Mask is,
            MemLp (fun x => iterDeriv (D.χ i) (subIdx is σ) x * (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) (subIdx is (cmask σ)) x)
              2 (volume.restrict B) := by
          intro σ
          obtain ⟨Mb, hMb0, hMb⟩ := ext_exists_abs_bound_of_continuous
            (contDiff_iterDeriv (D.χcd i) (subIdx is σ)).continuous
            (hasCompactSupport_iterDeriv (D.χc i) (subIdx is σ))
          exact ext_memLp_mul_of_abs_le hMb0 (hKmem _ ((subIdx_length_le is (cmask σ)).trans his))
            (contDiff_iterDeriv (D.χcd i) _).continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall hMb)
        have hmemB : MemLp (leib (D.χ i) (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) is) 2 (volume.restrict B) := by
          unfold leib
          exact memLp_finset_sum Finset.univ (fun σ _ => hterm σ)
        have hsupp : tsupport (leib (D.χ i) (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) is)
            ⊆ Metric.thickening ε (tsupport (D.χ i)) :=
          (ext_tsupport_leib_subset _ is).trans hχthick
        have hind : (extHpos n).indicator (leib (D.χ i) (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) is)
            = B.indicator (leib (D.χ i) (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) is) := by
          funext x
          by_cases hx : x ∈ extHpos n
          · by_cases hxB : x ∈ Metric.thickening ε (tsupport (D.χ i))
            · have hxB' : x ∈ B := by rw [hBdef]; exact ⟨hxB, hx⟩
              rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxB']
            · have h0 : leib (D.χ i) (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) is x = 0 :=
                image_eq_zero_of_notMem_tsupport (fun hc => hxB (hsupp hc))
              have hxB' : x ∉ B := by
                rw [hBdef]
                exact fun hc => hxB hc.1
              rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hxB', h0]
          · have hxB' : x ∉ B := by
              rw [hBdef]
              exact fun hc => hx hc.2
            rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxB']
        rw [hind]
        exact ((memLp_indicator_iff_restrict hBo.measurableSet.nullMeasurableSet).mpr hmemB).mono_measure
          Measure.restrict_le_self
      step := by


        intro is i' his
        have hp1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
        have hlen : is.length + 1 ≤ k := by simpa only [List.length_cons] using his
        have hlen' : is.length ≤ k := by omega
        set Vc : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ :=
          fun t => if t.length ≤ k then (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) t else 0 with hVc
        have hVcmem : ∀ t, MemLp (Vc t) 2 (volume.restrict B) := by
          intro t
          have hdef : Vc t = if t.length ≤ k then (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) t else 0 := rfl
          rw [hdef]
          by_cases ht : t.length ≤ k
          · rw [ite_eq_left ht]; exact hKmem t ht
          · rw [ite_eq_right ht]; exact MemLp.zero
        have hVcstep : ∀ (t : MultiIndex n) (j : Fin n), (j :: t).length ≤ k →
            extHasWeakDerivOn (Vc t) (Vc (j :: t)) B j := by
          intro t j ht
          have h1 : t.length ≤ k := by
            have h := ht; simp only [List.length_cons] at h; omega
          have hdef1 : Vc t = if t.length ≤ k then (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) t else 0 := rfl
          have hdef2 : Vc (j :: t) = if (j :: t).length ≤ k then (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) (j :: t) else 0 := rfl
          rw [hdef1, hdef2, ite_eq_left h1, ite_eq_left ht]
          exact hKstep t j ht
        have hstepB : extHasWeakDerivOn (leib (D.χ i) Vc is) (leib (D.χ i) Vc (i' :: is))
            (Metric.thickening ε (tsupport (D.χ i)) ∩ extHpos n) i' :=
          extHasWeakDerivOn_leib_step_of_hasCompactSupport (D.χcd i) (D.χc i) hp1 hVcmem hVcstep i' hlen
        have hleib1 : leib (D.χ i) Vc is = leib (D.χ i) (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) is :=
          ext_leib_congr is (fun t ht => by
            have hdef : Vc t = if t.length ≤ k then (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) t else 0 := rfl
            rw [hdef, ite_eq_left (ht.trans hlen')])
        have hleib2 : leib (D.χ i) Vc (i' :: is) = leib (D.χ i) (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) (i' :: is) :=
          ext_leib_congr (i' :: is) (fun t ht => by
            have hdef : Vc t = if t.length ≤ k then (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) t else 0 := rfl
            rw [hdef, ite_eq_left (ht.trans his)])
        rw [hleib1, hleib2] at hstepB
        have hc1 : HasCompactSupport (leib (D.χ i) (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) is) :=
          (D.χc i).isCompact.of_isClosed_subset (isClosed_tsupport _)
            (ext_tsupport_leib_subset _ is)
        have hc2 : HasCompactSupport (leib (D.χ i) (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) (i' :: is)) :=
          (D.χc i).isCompact.of_isClosed_subset (isClosed_tsupport _)
            (ext_tsupport_leib_subset _ _)
        have hUp : extHasWeakDerivOn (leib (D.χ i) (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) is)
            (leib (D.χ i) (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) (i' :: is)) (extHpos n) i' :=
          extHasWeakDerivOn.of_tsupport_subset (Ω := extHpos n) Metric.isOpen_thickening hc1 hc2
            ((ext_tsupport_leib_subset _ is).trans hχthick)
            ((ext_tsupport_leib_subset _ _).trans hχthick) hstepB
        exact extHasWeakDerivOn.congrOn (ext_isOpen_extHpos (n := n))
          (by
            refine (ae_restrict_iff' (ext_isOpen_extHpos (n := n)).measurableSet).2
              (Filter.Eventually.of_forall (fun x hx => ?_))
            exact (Set.indicator_of_mem hx
              (leib (D.χ i) (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) is)).symm)
          (by
            refine (ae_restrict_iff' (ext_isOpen_extHpos (n := n)).measurableSet).2
              (Filter.Eventually.of_forall (fun x hx => ?_))
            exact (Set.indicator_of_mem hx
              (leib (D.χ i) (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) (i' :: is))).symm) hUp
    } with hGdef
  refine ⟨hG, ?_⟩
  intro δ
  rw [hGdef]

/-- **`halfFun` 在 `H⁰` 上的射流**（`extHalfFunJet_exists` 的选取形式）。 -/
noncomputable def extHalfFunJet [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (hji : D.j i = some l)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u) :
    ExtWkpJet (2 : ℝ≥0∞) k (extHpos n) (D.halfFun i l u) :=
  Classical.choose (extHalfFunJet_exists D i l hji hUb hC1 J)

/-- `extHalfFunJet` 的逐阶公式：`δ` 阶分量是指示函数乘 Leibniz 和。 -/
theorem extHalfFunJet_jet [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (hji : D.j i = some l)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u)
    (δ : MultiIndex n) :
    (extHalfFunJet D i l hji hUb hC1 J).jet δ = (extHpos n).indicator
      (leib (D.χ i) (fun ζ => compWkpJet J.jet (⇑(D.Ψ l).symm) ζ) δ) :=
  Classical.choose_spec (extHalfFunJet_exists D i l hji hUb hC1 J) δ

/-! ## 12. 状态：本文件交付了什么、整条 `E` 的算子层还差什么

### 12.1 已交付

* **§7**：`ExtOpData` 的定量常数。关键点是**不需要**给 `ExtOpData` 加「源相对紧」字段：
  所有估计只在 `tsupport (χ i)`／`tsupport (θ i)` 的 `Metric.thickening` 上取，
  而 `IsCompact.exists_cthickening_subset_open` 保证这些加厚集的闭包含于卡的源／靶。
  这与 `S04v_Asm` 的边界片估计同一路线，故 `S04w` 的结构与 `extOpData_exists` 都不动。
* **§7b**：两张有界子卡的直接构造（`source`／`target`／映射都是定义上的目标形状）。
* **§8**：族层面的连续线性算子（复合／Leibniz／反射／指示函数），
  以及 `ext_truncJet_univ`（Leibniz 层 + 从 `Ω` 到全空间的零延拓）。
* **§9**：`halfFun i l u` 在 `H⁰` 上的射流，且逐阶分量有**显式公式**
  （指示函数 × `leib χ K`，`K = compWkpJet J.jet ⇑(Ψ_l).symm`），
  故它也是输入射流的固定连续线性像。

### 12.2 还差什么（第 3 条，约 250–350 行）

见文件头 §四 的路线。要点：

1. `extReflJetK`（`S09w`）作用在 §9 的 `G` 上，得到 `RJ : ExtWkpJet 2 k univ (reflectHalfSpace k D.c (halfFun))`；
2. 外层有界卡 `Φ := extOutChart (D.Ψ l)`（`source = V'`、`target = Ψ_l '' V'`），
   `extCompJetKck` 给出 `RJ.jet ∘ Φ` 的复合射流；再用 `extCompJetKck_jet_ae_eq_compWkpJet`
   把 `wkpRep` 换成公式（a.e. 相等，用 `ExtWkpJet.eq_jet` 与 `congrOn` 传递）；
3. 乘 `θ_i` 并用 `ext_truncJet_univ` 零延拓到全空间；
4. `extOpJet_of_pieces_jet_eq_clm` 收尾，得到整条 `E` 的算子层
   `∃ T, ∀ u J, (E u 的 γ 阶射流) = T J.jet`，其中 `T` 是四个族层面算子的复合。

**`k = 0` 的情形**：`extCompJetKck` 要求 `1 ≤ k`；`k = 0` 时外层复合只剩 `nil`
（`compWkpJet g Φ [] = g [] ∘ Φ`），需另作 `L²` 换元估计（约 40–60 行），
本文件未包含。 -/

/-- `extHalfFunJet` 各阶分量的支撑含于 `H⁰`（`extReflJetK` 的 `hsupp` 所需）。 -/
theorem extHalfFunJet_support [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (hji : D.j i = some l)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u) :
    ∀ δ : MultiIndex n, δ.length ≤ k →
      Function.support ((extHalfFunJet D i l hji hUb hC1 J).jet δ) ⊆ extHpos n := by
  intro δ _
  rw [extHalfFunJet_jet]
  intro x hx
  by_contra h
  rw [Function.mem_support] at hx
  rw [Set.indicator_of_notMem h] at hx
  exact hx rfl

end ch05s09

end LeanProject.PDE
