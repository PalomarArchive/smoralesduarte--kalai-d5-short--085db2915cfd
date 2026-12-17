module

public import KalaiD5.Short.Basic
public import KalaiD5.Short.AssemblyTwentyF4
public import KalaiD5.Short.AssemblyTwentyPrisms
public import KalaiD5.Short.PrismTwoFaces

@[expose] public section

/-!
# Twenty vertices are impossible

Blueprint node `lem:assembly-twenty`; manuscript `kalai_d5_reduced.tex` L352–L374.

Hypotheses (H): `E` is a real vector space with `finrank ℝ E = 5`, `P ⊆ E` is a full-dimensional
polytope centred at `0`, not Hanner, with `s(P) ≤ 243`. Write `f[P, k]` for the number of faces of
rank `k` (so `f₀ = f[P, 1]`, `f₂ = f[P, 3]`, `f₄ = f[P, 5]`).

* `CentralAt.ncard_extremePoints_ne_twenty` (`lem:assembly-twenty`): under (H) and `f₀ ≤ f₄`,
  `f₀ ≠ 20`.

The hypothesis `f₀ ≤ f₄` is stated as `(extremePoints ℝ P).ncard ≤ f[P, 5]`, consistent with
`CentralAt.ncard_extremePoints_ne_eighteen`. If `f₀ = 20`, then every facet is a tetrahedral prism
(`CentralAt.combEquiv_typeA_of_ncard_eq_twenty`), and counting two-faces against facets
(`PolytopeSet.natCard_rank_three_le_four_mul_of_typeA`) gives `f₂ ≤ 4 f₄ = 80`, while
`CentralAt.twenty_f4` gives `f₂ = 82`. No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- `f[X, k]` is the number of faces of rank `k` of `X`. -/
local notation "f[" X "," k "]" => Nat.card {K : Face X // Face.rank K = k}

namespace CentralAt

/-- **Twenty vertices are impossible** (`lem:assembly-twenty`). Under (H) and `f₀ ≤ f₄`, a
polytope `P` has `f₀ ≠ 20`.

If `f₀ = 20`, then `20 ≤ f₄`, so every facet is combinatorially a tetrahedral prism
`Δ₃ × Δ₁` (`combEquiv_typeA_of_ncard_eq_twenty`) and `f₄ = 20`. Counting two-faces against facets
(`PolytopeSet.natCard_rank_three_le_four_mul_of_typeA`) gives `f₂ ≤ 4 f₄ = 80`, contradicting
`f₂ = 82` (`twenty_f4`). -/
theorem ncard_extremePoints_ne_twenty (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (hle : (extremePoints ℝ P).ncard ≤ f[P, 5]) :
    (extremePoints ℝ P).ncard ≠ 20 := fun h20 ↦ by
  have h20' : 20 ≤ f[P, 5] := h20 ▸ hle
  obtain ⟨h4, -, hA⟩ := hc.combEquiv_typeA_of_ncard_eq_twenty hP hfull h5 hnH h243 h20 h20'
  have hle3 := hP.natCard_rank_three_le_four_mul_of_typeA (hfull.finrank_vectorSpan_eq_five h5)
    (fun F hF ↦ (hA F hF).2.2)
  obtain ⟨-, -, -, -, -, h3⟩ := hc.twenty_f4 hP hfull h5 hnH h243 h20 h20'
  rw [h4, h3] at hle3
  omega

end CentralAt

end KalaiD5
