/-
# 第 5 章 §7 紧性（Rellich--Kondrachov）

对应 LaTeX：LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/Chapter-05/section-07.tex
（共 411 行；section 在第 6 行，end document 在第 411 行）。

## 环境清单

| LaTeX（行号） | Lean | 状态 |
|---|---|---|
| lemma:有限维lp与ln范数（10–69） | finDim_lp_sum_le | 陈述逐字对应，证明 7 步逐步对应 |
| definition:ch05-紧嵌入（71–85） | IsCompactEmbedding + isCompactEmbedding_seq | 两条均形式化 |
| theorem:Rellich--Kondrachov紧性定理（87–109） | rk_rellich_kondrachov | 四情形完成（合并陈述在 S07d_RellichAll.lean） |
| `section-07.tex` 第 461–505 行的 `remark`（无 `\label`） | rk_qrange_counterexample | 反例已打包（构造在 S07b_Rellich0.lean） |

四个情形的位置：

| 情形 | LaTeX 行号 | Lean | 文件 |
|---|---|---|---|
| (1) 1 ≤ p < n、1 ≤ q < p* | 112–276 | rk_rellich_case1 | S07b_RellichKondrachov.lean |
| (2) p = n、1 ≤ q < ∞ | 278–427 | rk_rellich_case2'（n = 1 见 rk_rellich_case2_dim_one） | S07d_RellichAll.lean |
| (3) n < p ≤ ∞、1 ≤ q ≤ ∞ | 348–368 | rk_rellich_case3 | S07c_RellichCase3.lean |
| (4) W_0^{1,p}(U)、1 ≤ q < p* | 370–377 | rk_rellich_case4'（n = 1 见 rk_rellich_case4_dim_one） | S07d_RellichAll.lean |
| 反例 | 381–403 | rk_qrange_counterexample | S07d_RellichAll.lean |

## 载体与扩张定理

陈述用笔记的载体 extMemWkpOnLoc p 1 U u（见 S00_Carrier.lean）。
S04e_ExtTheorem.lean 的定量扩张定理 extension_exists_norm 已把 HasExtension
由假设变成定理（S07b 的 hasExtension_of_extension_exists_norm 把它接到
sobolevIneq.HasExtension），故本节已完成的三个情形**不带** HasExtension 假设。

## 偏离清单

1. **情形 (2) 多假设 2 ≤ n**（历史记录）：笔记第 358–362 行取 p' 满足
   max{1, nq/(n+q)} < p' < n，这要求 1 < n；n = 1 时该区间为空
   （p = n = 1 时 W^{1,1}(U) ⊂⊂ L^q(U) 仍真，但这条路线失效）——这是
   NOTES_ISSUES 第 18 条记录的笔记缺口，笔记已按最小修正在第 278–357 行补上
   n = 1 的一维 AC 代表元 + Arzelà--Ascoli 分支。
   本文件（S07b）的 rk_rellich_case2 仍只做 n ≥ 2；n = 1 由 S07d_RellichAll.lean 的
   rk_rellich_case2_dim_one 补上，合并定理 rk_rellich_kondrachov 不再带 2 ≤ n。
2. **情形 (3) 的 p = ∞ 子情形**：笔记用 Morrey 的 γ = 1（即 W^{1,∞} ⊆ C^{0,1}）
   + Arzelà--Ascoli；本文件改用 W^{1,∞}(U) ⊆ W^{1,n+1}(U)（U 有界）+ p = n+1
   的有限情形（rk_rellich_case3_top）。结论相同，路线不同。
3. 记号：笔记的 p^* 在 Lean 中写作 (n : ℝ) * p / ((n : ℝ) - p)（见
   LeanProject.PDE.sobolevIneq.conjugateExponent）。definition:ch05-紧嵌入 的载体：
   笔记的 X ⊂ Y 用连续线性单射 ι : X →L[ℝ] Y 编码；四个情形用
   RkEmbedding p q U（序列形式，笔记载体）。
-/

import Mathlib

open scoped BigOperators Topology ENNReal

namespace LeanProject.PDE.Ch05

/-! ## 有限维 l^{p'} 与 l^{n} 范数的比较 -/

/-- **有限维 l^{p'} 与 l^{n} 范数的比较**（lemma:有限维lp与ln范数，LaTeX 第 10–69 行）。

设 n ≥ 1、0 < p' < n，则对任意非负实数 a_0, …, a_n 有

∑_{i=0}^{n} a_i^{p'} ≤ (n+1)^{1-p'/n} (∑_{i=0}^{n} a_i^{n})^{p'/n}。

证明按笔记 7 步：q := n/p'、q' := q/(q-1) = n/(n-p')、离散 Hölder、
((a_i)^{p'})^{q} = (a_i)^{n}、∑ 1^{q'} = n+1、1/q' = 1-p'/n，最后 a_i ≥ 0。 -/
theorem finDim_lp_sum_le {n : ℕ} (hn : 1 ≤ n) {p' : ℝ} (hp' : 0 < p')
    (hp'n : p' < (n : ℝ)) (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i, (a i) ^ p' ≤
      ((n : ℝ) + 1) ^ (1 - p' / (n : ℝ)) * (∑ i, (a i) ^ (n : ℝ)) ^ (p' / (n : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
    exact_mod_cast this
  have hp'ne : p' ≠ 0 := hp'.ne'
  have hnp : (0 : ℝ) < (n : ℝ) - p' := by linarith
  -- ── Step 1（LaTeX 第 19 行）「若 a_0 = … = a_n = 0，则不等式两边均为 0」
  rcases eq_or_ne (∑ i, (a i) ^ (n : ℝ)) 0 with hzero | hnonzero
  · -- 各项非负且和为 0 ⟹ 每项为 0 ⟹ 每个 a_i 为 0
    have hterm : ∀ i, (a i) ^ (n : ℝ) = 0 := by
      intro i
      have hnn : ∀ j, 0 ≤ (a j) ^ (n : ℝ) := fun j => Real.rpow_nonneg (ha j) _
      have hle := Finset.single_le_sum (f := fun j => (a j) ^ (n : ℝ)) (fun j _ => hnn j)
        (Finset.mem_univ i)
      rw [hzero] at hle
      exact le_antisymm hle (hnn i)
    have ha0 : ∀ i, a i = 0 := by
      intro i
      rcases eq_or_lt_of_le (ha i) with h | h
      · exact h.symm
      · exact absurd (Real.rpow_pos_of_pos h _) (by rw [hterm i]; exact lt_irrefl 0)
    have hL : ∑ i, (a i) ^ p' = 0 := by
      have h0 : ∀ i, (a i) ^ p' = 0 := fun i => by rw [ha0 i, Real.zero_rpow hp'ne]
      simp [h0]
    have hR : ((n : ℝ) + 1) ^ (1 - p' / (n : ℝ)) *
        (∑ i, (a i) ^ (n : ℝ)) ^ (p' / (n : ℝ)) = 0 := by
      rw [hzero, Real.zero_rpow (by positivity : p' / (n : ℝ) ≠ 0), mul_zero]
    rw [hL, hR]
  · -- ── Step 2（LaTeX 第 20–27 行）令 q := n/p' > 1，其共轭指数 q' := q/(q-1) = n/(n-p')
    set q : ℝ := (n : ℝ) / p' with hqdef
    have hq1 : 1 < q := by
      rw [hqdef]
      exact (one_lt_div hp').mpr hp'n
    have hqpos : 0 < q := lt_trans zero_lt_one hq1
    set q' : ℝ := (n : ℝ) / ((n : ℝ) - p') with hq'def
    have hq'pos : 0 < q' := by
      rw [hq'def]
      exact div_pos hnpos hnp
    have hconj : q.HolderConjugate q' := by
      refine ⟨?_, hqpos, hq'pos⟩
      show q⁻¹ + q'⁻¹ = (1 : ℝ)⁻¹
      rw [inv_one, hqdef, hq'def]
      have hnne : (n : ℝ) ≠ 0 := hnpos.ne'
      have hnpne : (n : ℝ) - p' ≠ 0 := hnp.ne'
      field_simp
      ring
    -- ── Step 3（LaTeX 第 28–34 行）对序列 {|a_i|^{p'}} 与常数列 {1} 用离散 Hölder 不等式
    have hholder := Real.inner_le_Lp_mul_Lq (s := (Finset.univ : Finset (Fin (n + 1))))
      (f := fun i : Fin (n + 1) => (a i) ^ p')
      (g := fun _ : Fin (n + 1) => (1 : ℝ)) hconj
    -- ── Step 4（LaTeX 第 35–44 行）((a_i)^{p'})^{q} = (a_i)^{n}，且 ∑_{i=0}^{n} 1^{q'} = n+1
    have hfirst : ∀ i : Fin (n + 1), |(a i) ^ p'| ^ q = (a i) ^ (n : ℝ) := by
      intro i
      rw [abs_of_nonneg (Real.rpow_nonneg (ha i) _), ← Real.rpow_mul (ha i)]
      congr 1
      rw [hqdef]
      field_simp
    have hsecond : ∑ _i ∈ (Finset.univ : Finset (Fin (n + 1))), |(1 : ℝ)| ^ q' =
        ((n : ℝ) + 1) := by
      have h1 : ∀ _i : Fin (n + 1), |(1 : ℝ)| ^ q' = (1 : ℝ) := fun _ => by
        rw [abs_one, Real.one_rpow]
      rw [Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n + 1)))) => h1 i)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      ring
    -- ── Step 5（LaTeX 第 45–52 行）代入 Hölder：∑ a_i^{p'} ≤ (∑ a_i^{n})^{1/q} (n+1)^{1/q'}
    have hstep5 : ∑ i, (a i) ^ p' ≤
        (∑ i, (a i) ^ (n : ℝ)) ^ (1 / q) * ((n : ℝ) + 1) ^ (1 / q') := by
      have hAsum : ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))), |(a i) ^ p'| ^ q =
          ∑ i, (a i) ^ (n : ℝ) := by
        rw [Finset.sum_congr rfl
          (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n + 1)))) => hfirst i)]
      have hLsum : ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))), (a i) ^ p' * 1 =
          ∑ i, (a i) ^ p' := by
        simp
      rw [hLsum, hAsum, hsecond] at hholder
      exact hholder
    -- ── Step 6（LaTeX 第 53–56 行）计算指数：1/q' = 1 - 1/q = 1 - p'/n（又 1/q = p'/n）
    have hexp_q : 1 / q = p' / (n : ℝ) := by
      rw [hqdef]
      field_simp
    have hexp_q' : 1 / q' = 1 - p' / (n : ℝ) := by
      rw [hq'def]
      field_simp
    -- ── Step 7（LaTeX 第 57–68 行）a_i ≥ 0 故 |a_i| = a_i，整理得结论
    calc ∑ i, (a i) ^ p'
        ≤ (∑ i, (a i) ^ (n : ℝ)) ^ (1 / q) * ((n : ℝ) + 1) ^ (1 / q') := hstep5
      _ = (∑ i, (a i) ^ (n : ℝ)) ^ (p' / (n : ℝ)) *
            ((n : ℝ) + 1) ^ (1 - p' / (n : ℝ)) := by rw [hexp_q, hexp_q']
      _ = ((n : ℝ) + 1) ^ (1 - p' / (n : ℝ)) *
            (∑ i, (a i) ^ (n : ℝ)) ^ (p' / (n : ℝ)) := mul_comm _ _

/-! ## 紧嵌入的定义 -/

/-- **紧嵌入**（definition:ch05-紧嵌入，LaTeX 第 71–85 行）。

设 X、Y 为 Banach 空间，X ⊂ Y（Lean 中编码为连续线性单射 ι : X →L[ℝ] Y）。
称 X 紧嵌入 Y（记 X ⊂⊂ Y），只要

* (i) 存在常数 C，使对一切 u ∈ X 有 ‖u‖_Y ≤ C‖u‖_X；
* (ii) X 中每个有界序列在 Y 中预紧。

笔记第 81–84 行把 (ii) 写成「存在子序列在 Y 中收敛」，该形式由 isCompactEmbedding_seq 给出。 -/
def IsCompactEmbedding (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (ι : X →L[ℝ] Y) : Prop :=
  Function.Injective ι ∧
    (∃ C : ℝ, ∀ x : X, ‖ι x‖ ≤ C * ‖x‖) ∧
      ∀ u : ℕ → X, (∃ C : ℝ, ∀ k, ‖u k‖ ≤ C) →
        IsCompact (closure (Set.range fun k => ι (u k)))

/-- **定义 (ii) 的序列形式**（definition:ch05-紧嵌入 第 81–84 行的「更确切地说」）。 -/
theorem isCompactEmbedding_seq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {ι : X →L[ℝ] Y} (h : IsCompactEmbedding X Y ι) :
    ∀ (u : ℕ → X), (∃ C : ℝ, ∀ k, ‖u k‖ ≤ C) →
      ∃ (v : Y) (sub : ℕ → ℕ), StrictMono sub ∧
        Filter.Tendsto (fun j => ‖ι (u (sub j)) - v‖) Filter.atTop (nhds 0) := by
  intro u hu
  -- (ii)：{ι u_k} 的闭包紧
  have hK : IsCompact (closure (Set.range fun k => ι (u k))) := h.2.2 u hu
  have hmem : ∀ k, (fun k => ι (u k)) k ∈ closure (Set.range fun k => ι (u k)) :=
    fun k => subset_closure (Set.mem_range_self k)
  obtain ⟨v, -, sub, hsub, hconv⟩ := hK.tendsto_subseq hmem
  have hconv' : Filter.Tendsto (fun j => ι (u (sub j))) Filter.atTop (nhds v) := hconv
  refine ⟨v, sub, hsub, ?_⟩
  have hc : Filter.Tendsto (fun _ : ℕ => v) Filter.atTop (nhds v) := tendsto_const_nhds
  have hsub0 : Filter.Tendsto (fun j => ι (u (sub j)) - v) Filter.atTop (nhds (0 : Y)) := by
    have h1 := hconv'.sub hc
    simpa using h1
  simpa using hsub0.norm

end LeanProject.PDE.Ch05
