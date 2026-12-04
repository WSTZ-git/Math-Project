import MathNote.PDE.TimeCalculus.BetterSpaceMapCompat

/-!
# `betterSpaceMap` 装配层（续 5）：类层的 `hmENorm` 展开（②）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`，Evans §5.9 定理 4）。

## 为什么要类层版本

`BetterSpaceMapAssembly.betterSpaceMap_assembly` 的 `hstep` 用
`BetterSpaceMapAux.hmENorm_toReal_eq_sum_eLpNorm`：

```text
(hw : MemHkOn m Ω w) (g : ↥(listsUpTo m) → E → ℝ)
(hg : ∀ α, HasWeakDerivMulti w α.1 (g α)) (hgLp : ∀ α, MemLp (g α) 2 (volume.restrict Ω))
⊢ (hmENorm Ω m w).toReal = ∑ α, (eLpNorm (g α) 2 (volume.restrict Ω)).toReal
```

`hg` 是**全空间**弱导数（见 `hVcompat` 的陈述问题）。类层 `hVcompat` 只给

`(V α t : L2 Ω)` 与内部 `Classical.choose` 代表在 `volume.restrict Ω` 上 a.e. 相等，
而 `hmENorm_toReal_eq_sum_eLpNorm` 的证明**只在这一处用到 `hg`**（用
`HasWeakDerivMulti.ae_eq` 换代表），所以把假设换成 a.e. 相等即可 —— 其余证明逐字照抄。

## 交付

`hmENorm_toReal_eq_sum_eLpNorm_of_ae`：假设由
`hg : ∀ α, HasWeakDerivMulti w α.1 (g α)` 换成
`hae : ∀ α, g α =ᵐ[volume.restrict Ω] Classical.choose (hw.toMemWkpOn α.1 …)`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-- **类层的 `hmENorm` 展开**：与 `BetterSpaceMapAux.hmENorm_toReal_eq_sum_eLpNorm`
相同，但把「`g α` 是 `D^α w` 的弱导数」换成「`g α` 与内部代表在 `volume.restrict Ω` 上
a.e. 相等」。

证明与原引理逐字相同：原引理只在 `hterm` 一处用到 `HasWeakDerivMulti`（用
`HasWeakDerivMulti.ae_eq` 换代表），此处换成 `eLpNorm_congr_ae (hae α).symm`；
其后 `Finset.sum_congr` + `ENNReal.toReal_sum` + `Finset.univ_eq_attach` 完全照搬。 -/
theorem hmENorm_toReal_eq_sum_eLpNorm_of_ae {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : MemHkOn m Ω w) (g : ↥(listsUpTo (n := n) m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hgLp : ∀ α : ↥(listsUpTo (n := n) m), MemLp (g α) 2 (volume.restrict Ω))
    (hae : ∀ α : ↥(listsUpTo (n := n) m), g α =ᵐ[volume.restrict Ω]
      Classical.choose (hw.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))) :
    (hmENorm Ω m w).toReal =
      ∑ α : ↥(listsUpTo (n := n) m), (eLpNorm (g α) 2 (volume.restrict Ω)).toReal := by
  classical
  -- 内部代表与 `g α` 在 `volume.restrict Ω` 上 a.e. 相等，故 `eLpNorm` 相同
  have hterm : ∀ α : ↥(listsUpTo (n := n) m),
      eLpNorm (Classical.choose (hw.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))) 2
          (volume.restrict Ω) = eLpNorm (g α) 2 (volume.restrict Ω) :=
    fun α => eLpNorm_congr_ae (hae α).symm
  have hne : ∀ α : ↥(listsUpTo (n := n) m),
      eLpNorm (g α) 2 (volume.restrict Ω) ≠ ⊤ :=
    fun α => ne_of_lt (hgLp α)
  rw [hmz_hmENorm_eq hw, wkpENorm]
  have hsum : (∑ is ∈ (listsUpTo (n := n) m).attach,
        eLpNorm (Classical.choose (hw.toMemWkpOn is.1 (mem_listsUpTo.mp is.2))) 2
          (volume.restrict Ω))
      = ∑ is ∈ (listsUpTo (n := n) m).attach,
          eLpNorm (g is) 2 (volume.restrict Ω) :=
    Finset.sum_congr rfl (fun is _ => hterm is)
  rw [hsum, ENNReal.toReal_sum (fun is _ => hne is)]
  rw [Finset.univ_eq_attach]

end otherSpaces

end LeanProject.PDE
