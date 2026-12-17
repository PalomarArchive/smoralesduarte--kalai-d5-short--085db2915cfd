module

public import KalaiD5.Short.CoverFullMisses
public import KalaiD5.Short.CoverSquarePyramid
public import KalaiD5.Short.IntrinsicPolarSignature
public import KalaiD5.Short.SquareCut

@[expose] public section

/-!
# Under (Q) with `f₃(F) ≤ 7`: `f₃(F) = 7` and the polar satisfies the square-cut setting (SC)

Blueprint node `lem:cover-seven`; manuscript `kalai_d5_reduced.tex` L282–L284.

Setting (Q): (H) holds (`P` a full-dimensional polytope centred at `0` in a real vector space `E`
with `finrank ℝ E = 5`, not Hanner, with `s(P) ≤ 243`), `F` is a full facet of `P` with
`z(F) = flagDefect F = 1`, and `Y` is an intrinsic polar of `F`.

* `CentralAt.squareCut_setting_of_natCard_facets_le_seven`: if `f₃(F) ≤ 7` then `f₃(F) = 7` (clause
  (a)), `f₀(Y) = 7`, `dim Y = 4`, `D(Y) = 1`, every facet of `Y` has at most five vertices
  (clause (b), (SC1)) and every vertex of `Y` lies outside at least three facets (`(SC2)`).

Clauses (c), (d) of the node are `PolytopeSet.exists_squareCut_labels` applied to `Y` with the
conjuncts (ii)–(v) of this theorem. No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V] {P : Set E}

namespace CentralAt

variable [FiniteDimensional ℝ E]

/-- **Lemma `lem:cover-seven` (a), (b) and the hypotheses of (SC).** Under (H), for a full facet `F`
with `z(F) = 1` and at most seven facets, an intrinsic polar `Y` of `F` satisfies: `F` has exactly
seven facets, `Y` has seven vertices, `dim Y = 4`, `D(Y) = 1`, every facet of `Y` has at most five
vertices (`(SC1)`), and every vertex of `Y` lies outside at least three facets of `Y` (`(SC2)`). -/
theorem squareCut_setting_of_natCard_facets_le_seven (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    {F : Face P} (hF : IsFullFacet F) (hz : flagDefect (F : Set E) = 1)
    (h7 : Nat.card {K : Face (F : Set E) // K.rank = 4} ≤ 7) {Y : Set V}
    (hY : IsIntrinsicPolar (F : Set E) Y) :
    Nat.card {K : Face (F : Set E) // K.rank = 4} = 7 ∧ (extremePoints ℝ Y).ncard = 7 ∧
      finrank ℝ (vectorSpan ℝ Y) = 4 ∧ twoFaceExcess Y = 1 ∧
      (∀ G : Face Y, G.rank = 4 → (extremePoints ℝ (G : Set V)).ncard ≤ 5) ∧
      ∀ y ∈ extremePoints ℝ Y, 3 ≤ Nat.card {G : Face Y // G.rank = 4 ∧ y ∉ (G : Set V)} := by
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have hdim : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) (by rw [hF.1, h5])
  have hYP : PolytopeSet Y := hY.polytopeSet
  have hYdim : finrank ℝ (vectorSpan ℝ Y) = 4 := (hY.finrank_eq hFP).2.trans hdim
  have hD : twoFaceExcess Y = 1 := by
    rw [hY.twoFaceExcess_eq_flagDefect hFP hdim, hz]
  have hvert : (extremePoints ℝ Y).ncard = Nat.card {G : Face (F : Set E) // G.rank = 4} := by
    rw [← hYP.natCard_rank_eq_one, hY.natCard_rank_eq hFP (j := 4) (k := 1) (by omega)]
  obtain ⟨hmiss, hbound⟩ := isIntrinsicPolar_misses_of_isFullFacet hP hfull hc h5 hnH h243 hF hY
  obtain ⟨C, hC3, hC4, -⟩ := hYP.exists_square_of_twoFaceExcess_eq_one hD
  obtain ⟨R₁, R₂, hR₁, -, -, hCR₁, -, -, -⟩ :=
    hYP.exists_two_facets_inter_eq_of_rank_eq_three hYdim C hC3
  have hlt : C < R₁ := lt_of_le_of_ne hCR₁ fun h ↦ by rw [h] at hC3; omega
  have h5R : 4 < (extremePoints ℝ (R₁ : Set V)).ncard := by
    have := Set.ncard_lt_ncard (Face.extremePoints_ssubset_of_lt hYP hlt)
      ((R₁.isFaceOf.polytopeSet hYP).extremePoints_finite)
    omega
  have hb₁ := hbound R₁ hR₁
  generalize (extremePoints ℝ Y).ncard = n at *
  generalize (extremePoints ℝ (R₁ : Set V)).ncard = m at *
  generalize Nat.card {G : Face (F : Set E) // G.rank = 4} = f at *
  have h7' : f = 7 := by omega
  refine ⟨h7', by omega, hYdim, hD, ?_, hmiss⟩
  intro G hG
  have := hbound G hG
  omega

end CentralAt

end KalaiD5
