module

public import KalaiD5.Short.SquareCutCovers
public import KalaiD5.Short.CoveringPairsPolar
public import KalaiD5.Short.CoveringPairs

@[expose] public section

/-!
# `c(F) ≥ 12` and `f₀(F − F) ≥ 24` in the square-cut setting

Blueprint node `lem:square-cut-covers` (last sentence); manuscript `kalai_d5_reduced.tex`
L290–L293.

Under the hypotheses of
`CentralAt.twenty_four_le_natCard_isStrictlyAntipodal_of_natCard_facets_le_seven` (a full facet `F`
of a non-Hanner five-polytope `P` centred at `0` with `s(P) ≤ 243`, `z(F) = 1` and `f₃(F) ≤ 7`):

* `CentralAt.twenty_four_le_natCard_coveringPairs_of_natCard_facets_le_seven`: there are at least
  `24` ordered covering pairs of `F`, i.e. `2 c(F) ≥ 24`. The proof takes an intrinsic polar `Y` of
  `F`, the (SC) facts (`squareCut_setting_of_natCard_facets_le_seven`), gets
  `24 ≤ coverFacetPairs Y` (`PolytopeSet.twenty_four_le_coverFacetPairs_of_squareCut`) and rewrites
  with `IsIntrinsicPolar.coverFacetPairs_eq_natCard_coveringPairs`.
* `CentralAt.twenty_four_le_ncard_extremePoints_sub_self_of_natCard_facets_le_seven`:
  `24 ≤ f₀(F − F)`, from the previous count of strictly antipodal pairs of `F` and
  `PolytopeSet.ncard_extremePoints_sub_self`.

No new definitions.
-/

open Set Module
open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

variable {P : Set E} [FiniteDimensional ℝ E]

/-- **`c(F) ≥ 12`** (`lem:square-cut-covers`, last sentence), as `2 c(F) ≥ 24`: under (H) and (Q)
with `f₃(F) ≤ 7`, the number of ordered pairs of distinct vertices of `F` such that every facet of
`F` contains one of them is at least `24`. -/
theorem twenty_four_le_natCard_coveringPairs_of_natCard_facets_le_seven
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) {F : Face P} (hF : IsFullFacet F)
    (hz : flagDefect (F : Set E) = 1) (h7 : Nat.card {K : Face (F : Set E) // K.rank = 4} ≤ 7) :
    24 ≤ Nat.card {p : E × E // p.1 ≠ p.2 ∧ p.1 ∈ extremePoints ℝ (F : Set E) ∧
      p.2 ∈ extremePoints ℝ (F : Set E) ∧
        ∀ Φ : Face (F : Set E), Φ.rank = finrank ℝ (vectorSpan ℝ (F : Set E)) →
          p.1 ∈ (Φ : Set E) ∨ p.2 ∈ (Φ : Set E)} := by
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have hdim : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) (by rw [hF.1, h5])
  obtain ⟨Y, hY⟩ := hFP.exists_isIntrinsicPolar hdim
  obtain ⟨-, h7', hYdim, hYD, hSC1, hSC2⟩ :=
    squareCut_setting_of_natCard_facets_le_seven hP hfull hc h5 hnH h243 hF hz h7 hY
  have h24 := PolytopeSet.twenty_four_le_coverFacetPairs_of_squareCut hY.polytopeSet hYdim h7' hYD
    hSC1 hSC2
  rwa [IsIntrinsicPolar.coverFacetPairs_eq_natCard_coveringPairs hFP hdim hY] at h24

/-- **`f₀(F − F) ≥ 24`** (`lem:square-cut-covers`, last sentence): under (H) and (Q) with
`f₃(F) ≤ 7`, the difference body `F − F` has at least `24` vertices, since they correspond to the
ordered strictly antipodal pairs of `F`
(`PolytopeSet.ncard_extremePoints_sub_self`). -/
theorem twenty_four_le_ncard_extremePoints_sub_self_of_natCard_facets_le_seven
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) {F : Face P} (hF : IsFullFacet F)
    (hz : flagDefect (F : Set E) = 1) (h7 : Nat.card {K : Face (F : Set E) // K.rank = 4} ≤ 7) :
    24 ≤ (extremePoints ℝ ((F : Set E) - (F : Set E))).ncard := by
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have hdim : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) (by rw [hF.1, h5])
  have hFnt : (F : Set E).Nontrivial := by
    rw [← not_subsingleton_iff, ← vectorSpan_eq_bot_iff_subsingleton ℝ]
    intro h
    rw [h, finrank_bot] at hdim
    omega
  rw [hFP.ncard_extremePoints_sub_self hFnt]
  exact twenty_four_le_natCard_isStrictlyAntipodal_of_natCard_facets_le_seven hP hfull hc h5 hnH
    h243 hF hz h7

end CentralAt

end KalaiD5
