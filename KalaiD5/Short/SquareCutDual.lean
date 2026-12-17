module

public import KalaiD5.Short.CoverSeven
public import KalaiD5.Short.SquareCutCases

@[expose] public section

/-!
# The dual reading of the cut: `f₀(F) ∈ {9, 10, 11}` for a full facet with `z(F) = 1`

Blueprint node `lem:square-cut` (the dual reading); manuscript `kalai_d5_reduced.tex` L283–L288;
blueprint `smallcounts.tex`, proof of `lem:square-cut`.

Under (H), a full facet `F` of `P` with `z(F) = 1` and at most seven facets has an intrinsic polar
`Y` satisfying the setting (SC) (`CentralAt.squareCut_setting_of_natCard_facets_le_seven`). The
labels of `Y` (`PolytopeSet.exists_squareCut_labels`) with (SC2) at `w` and `a₁` give
`f₃(Y) ∈ {9, 10, 11}` (`PolytopeSet.squareCut_natCard_facets_mem`), and `f₀(F) = f₃(Y)` by the
face-lattice duality `IsIntrinsicPolar.natCard_rank_eq`. The ambient space is any real vector
space of dimension five. No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

namespace CentralAt

variable [FiniteDimensional ℝ E]

/-- **Lemma `lem:square-cut`, dual reading.** Under (H), a full facet `F` of `P` with `z(F) = 1` and
at most seven facets has `f₀(F) ∈ {9, 10, 11}`. -/
theorem ncard_extremePoints_facet_mem_of_natCard_facets_le_seven (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) {F : Face P} (hF : IsFullFacet F)
    (hz : flagDefect (F : Set E) = 1) (h7 : Nat.card {K : Face (F : Set E) // K.rank = 4} ≤ 7) :
    (extremePoints ℝ (F : Set E)).ncard ∈ ({9, 10, 11} : Set ℕ) := by
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have hdim : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) (by rw [hF.1, h5])
  obtain ⟨Y, hY⟩ := hFP.exists_isIntrinsicPolar hdim
  obtain ⟨-, h7Y, h4Y, hD, hSC1, hSC2⟩ :=
    squareCut_setting_of_natCard_facets_le_seven hP hfull hc h5 hnH h243 hF hz h7 hY
  have hYP := hY.polytopeSet
  obtain ⟨C, R₁, R₂, a₁, a₂, w, ⟨hC3, hC4, hquad⟩, ⟨hR₁, hR₂, -, hCR₁, -, -, hcov⟩,
    ⟨ha₁, -, hw, ha₁C, ha₂C⟩, ⟨hV₁, hV₂⟩, ⟨h12, ha₁R₂, ha₂R₁, hwR₁, hwR₂⟩, hVH⟩ :=
    hYP.exists_squareCut_labels h4Y h7Y hD hSC1
  have hmem := (hYP.squareCut_natCard_facets_mem h4Y hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂
    hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH (hSC2 w hw) (hSC2 a₁ ha₁) hC4 hquad).1
  have hcount : Nat.card {G : Face Y // G.rank = 4} = (extremePoints ℝ (F : Set E)).ncard := by
    rw [hY.natCard_rank_eq hFP (j := 1) (k := 4) (by omega), hFP.natCard_rank_eq_one]
  rwa [hcount] at hmem

end CentralAt

end KalaiD5
