import MathNote.PDE.WeakDeriv.SobolevInftyLoc
import MathNote.PDE.WeakDeriv.SobolevInftyLocComplete

/-!
# 第 5 章 §2 `proposition:ch05-Winftyp` (1)：`W^{∞,p}(U)` 是 Fréchet 空间

对应 LaTeX：`section-02.tex` 第 1690–1705 行（`proposition:ch05-Winftyp` 的 (1)，
子标签 `proposition:ch05-Winftyp-1`）。

笔记原文：

> `W^{\infty,p}(U)` 是 Fréchet 空间，即完备的度量空间，其度量可取
> `d(u,v) := \sum_{k=0}^{\infty} 2^{-k} \frac{\|u-v\|_{W^{k,p}(U)}}{1+\|u-v\|_{W^{k,p}(U)}}`.

其中 `W^{\infty,p}(U) := \bigcap_{k\ge 0} W^{k,p}(U)`，拓扑由范数族
`\|\cdot\|_{W^{k,p}(U)}`（`k \ge 0`）给出，即

> `u_m \to u \iff \|u_m - u\|_{W^{k,p}(U)} \to 0`，`\forall k \ge 0`.

（`eqHJNZMZNZMZZZ`，第 1694–1697 行。）

## 实现

本库已把这条的各个部件分别证在 `WeakDeriv/` 下（载体是**局部**弱导数
`extMemSobolevInftyOnLoc`，与笔记的 `W^{k,p}(U)` 只在 `U` 内取检验函数一致）：

| 部件 | 声明 | 文件 |
|---|---|---|
| 度量 `d` | `sobolevInftyDistLoc` | `WeakDeriv/SobolevInftyLoc.lean:157` |
| 非负、`d ≤ 2` | `sobolevInftyDistLoc_nonneg`、`_le_two` | 同上 |
| 对称 | `sobolevInftyDistLoc_comm` | 同上 |
| 三角不等式 | `sobolevInftyDistLoc_triangle` | 同上 |
| `d(u,v) = 0 \iff u = v` a.e. | `sobolevInftyDistLoc_eq_zero_of_ae_eq`、`ae_eq_of_sobolevInftyDistLoc_eq_zero` | `SobolevInftyLocComplete.lean:390`、`SobolevInftyLoc.lean:318` |
| `d` 给出笔记的拓扑 | `tendsto_sobolevInftyDistLoc_iff` | `SobolevInftyLocComplete.lean:659` |
| 完备性（Cauchy 列收敛） | `exists_tendsto_sobolevInftyDistLoc` | `SobolevInftyLocComplete.lean:721` |
| 极限 a.e. 唯一 | `ae_eq_of_tendsto_sobolevInftyDistLoc` | `SobolevInftyLocComplete.lean:671` |

本文件只做笔记 (1) 的**打包**：把上述七件合成一个与笔记陈述一一对应的主声明
`winf_frechet`，不再引入新的数学内容。

## 与笔记陈述的对应

* 笔记「度量可取 `d`」↔ (a) 的伪度量公理（非负、对称、三角）；
  注意 `d(u,v) = 0 \iff u = v` 在函数层只能到 a.e. 相等（笔记把 `W^{∞,p}` 的元素
  视为 a.e. 等价类，见 Step 1 的 `\langle u,u\rangle = 0 \iff u = 0` a.e.），
  故 (a) 的第 5 条写成 `d(u,v) = 0 \iff u =ᵐ v`，与笔记一致。
* 笔记「即完备的度量空间」↔ (c)（`d`-Cauchy 列在 `d` 下收敛，极限仍在 `W^{∞,p}` 中）。
* 笔记「取由这族范数给出的拓扑」↔ (b)（`d(u_m,u) \to 0 \iff` 各阶
  `\|u_m - u\|_{W^{k,p}(U)} \to 0`）。
* 量词顺序：笔记的「任意 `u_m \to u`」↔ Lean 的 `∀ u U₀, ...`（未交换）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}

/-- **`proposition:ch05-Winftyp` (1)**（LaTeX: `section-02.tex:1690–1705`）：
`W^{\infty,p}(U)` 配度量
`d(u,v) = \sum_k 2^{-k}\|u-v\|_{W^{k,p}}/(1+\|u-v\|_{W^{k,p}})` 是完备的度量空间
（Fréchet 空间），且 `d` 给出的拓扑就是范数族 `\|\cdot\|_{W^{k,p}}`（`k \ge 0`）给出的拓扑。

假设对应：
  - 笔记「`U \subseteq \mathbb{R}^n` 为非空开集」 ↔ `hUo : IsOpen U`（非空性本陈述未用到）；
  - 笔记「`1 \le p \le \infty`」               ↔ `hp : 1 ≤ p`（`p = \infty` 含在内）；
  - 笔记「`W^{\infty,p}(U) = \bigcap_k W^{k,p}(U)`」 ↔ 每处 `extMemSobolevInftyOnLoc p U u`
    （`u` 属于每个 `W^{k,p}(U)`）。

结论对应（(a)–(c) 依次是笔记的度量公理、拓扑、完备性）：

* (a1) `0 \le d(u,v)`；(a2) `d(u,v) \le 2`（用于收敛性估计）；
  (a3) `d(u,v) = d(v,u)`；(a4) `d(u,w) \le d(u,v) + d(v,w)`（三角不等式）；
  (a5) `d(u,v) = 0 \iff u = v` a.e.（笔记把元素视为 a.e. 类）；
* (b) `d(u_m,U) \to 0 \iff \forall k,\ \|u_m - U\|_{W^{k,p}(U)} \to 0`；
* (c) `d`-Cauchy 列有极限：`\exists U,\ U \in W^{\infty,p}(U) \wedge d(u_m,U) \to 0`。

量词顺序：笔记「`u_m \to u`」↔ Lean 的 `∀ u U, ...`；`\exists U` 在 `∀ m` 之后（未交换）。 -/
theorem winf_frechet (hUo : IsOpen U) (hp : 1 ≤ p) :
    -- (a) `d` 是伪度量，且在 a.e. 类上是度量
    (∀ u v : EuclideanSpace ℝ (Fin n) → ℝ, 0 ≤ sobolevInftyDistLoc p U u v) ∧
    (∀ u v : EuclideanSpace ℝ (Fin n) → ℝ, sobolevInftyDistLoc p U u v ≤ 2) ∧
    (∀ u v : EuclideanSpace ℝ (Fin n) → ℝ,
      extMemSobolevInftyOnLoc p U u → extMemSobolevInftyOnLoc p U v →
        sobolevInftyDistLoc p U u v = sobolevInftyDistLoc p U v u) ∧
    (∀ u v w : EuclideanSpace ℝ (Fin n) → ℝ,
      extMemSobolevInftyOnLoc p U u → extMemSobolevInftyOnLoc p U v →
        extMemSobolevInftyOnLoc p U w →
          sobolevInftyDistLoc p U u w ≤
            sobolevInftyDistLoc p U u v + sobolevInftyDistLoc p U v w) ∧
    (∀ u v : EuclideanSpace ℝ (Fin n) → ℝ,
      extMemSobolevInftyOnLoc p U u → extMemSobolevInftyOnLoc p U v →
        (sobolevInftyDistLoc p U u v = 0 ↔ u =ᵐ[volume.restrict U] v)) ∧
    -- (b) `d` 给出笔记的拓扑（`eqHJNZMZNZMZZZ`）
    (∀ (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (U₀ : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : ∀ m, extMemSobolevInftyOnLoc p U (u m)) (hU : extMemSobolevInftyOnLoc p U U₀),
        (Tendsto (fun m => sobolevInftyDistLoc p U (u m) U₀) atTop (𝓝 0) ↔
          ∀ k, Tendsto (fun m =>
            (wkpENormLoc p k U (u m - U₀) ((hu m k).sub hp (hU k))).toReal)
            atTop (𝓝 0))) ∧
    -- (c) 完备性
    (∀ u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, extMemSobolevInftyOnLoc p U (u m)) → CauchySeqSobolevInftyDistLoc p U u →
        ∃ U₀ : EuclideanSpace ℝ (Fin n) → ℝ,
          extMemSobolevInftyOnLoc p U U₀ ∧
            Tendsto (fun m => sobolevInftyDistLoc p U (u m) U₀) atTop (𝓝 0)) := by
  refine ⟨sobolevInftyDistLoc_nonneg p U, sobolevInftyDistLoc_le_two p U,
    fun u v hu hv => sobolevInftyDistLoc_comm hUo hp hu hv,
    fun u v w hu hv hw => sobolevInftyDistLoc_triangle hUo hp hu hv hw,
    fun u v hu hv => ⟨ae_eq_of_sobolevInftyDistLoc_eq_zero hp (ne_of_gt (lt_of_lt_of_le zero_lt_one hp)) hu hv,
      sobolevInftyDistLoc_eq_zero_of_ae_eq hUo hp hu hv⟩,
    fun u U₀ hu hU => tendsto_sobolevInftyDistLoc_iff hp hu hU,
    fun u hu hc => exists_tendsto_sobolevInftyDistLoc hUo hp hu hc⟩

end LeanProject.PDE
