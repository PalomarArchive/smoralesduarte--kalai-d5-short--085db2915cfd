module

public import KalaiD5.Short.Basic
public import KalaiD5.Recognition.SectionFacet
public import KalaiD5.Rigidity.FacetStress

@[expose] public section

/-!
# Facets of a centred five-polytope with at most twenty vertices

Blueprint node `lem:twenty-facets`; manuscript `kalai_d5_reduced.tex` L298–L299, L304.

Let `P` be a full-dimensional five-polytope centred at `0` with `f₀ ≤ 20` and `F` a facet (a face
of rank `5`). Then `F` is a four-polytope, `2 f₀(F) ≤ f₀`, hence `f₀(F) ≤ 10`
(`CentralAt.facet_standing_of_ncard_le_twenty`); and if `f₀(F) = 10` then `f₀ = 20` and `F` is full
(`CentralAt.isFullFacet_of_ncard_facet_eq_ten`).
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- **Facets with at most twenty vertices**: a facet `F` of a centred full-dimensional
five-polytope with `f₀ ≤ 20` is a four-polytope with `2 f₀(F) ≤ f₀`, hence `f₀(F) ≤ 10`. -/
theorem CentralAt.facet_standing_of_ncard_le_twenty (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h20 : (extremePoints ℝ P).ncard ≤ 20)
    {F : Face P} (hF : F.rank = 5) :
    PolytopeSet (F : Set E) ∧ finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 ∧
      2 * (extremePoints ℝ (F : Set E)).ncard ≤ (extremePoints ℝ P).ncard ∧
      (extremePoints ℝ (F : Set E)).ncard ≤ 10 := by
  have hspan := hfull.finrank_vectorSpan_eq_five h5
  have hFP : (F : Set E) ≠ P := F.coe_ne_of_rank_eq_finrank (by omega) (by omega)
  have h2 := two_mul_ncard_extremePoints_le_of_isFaceOf hP hc F.isFaceOf hFP
  refine ⟨F.isFaceOf.polytopeSet hP, F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF, h2, ?_⟩
  generalize (extremePoints ℝ (F : Set E)).ncard = a at *
  generalize (extremePoints ℝ P).ncard = b at *
  omega

/-- **A facet with ten vertices**: in the situation of `facet_standing_of_ncard_le_twenty`, if the
facet `F` has `10` vertices, then `P` has `20` vertices and `F` is a full facet. -/
theorem CentralAt.isFullFacet_of_ncard_facet_eq_ten (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h20 : (extremePoints ℝ P).ncard ≤ 20)
    {F : Face P} (hF : F.rank = 5) (h10 : (extremePoints ℝ (F : Set E)).ncard = 10) :
    (extremePoints ℝ P).ncard = 20 ∧ IsFullFacet F := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨-, -, h2, -⟩ := hc.facet_standing_of_ncard_le_twenty hP hfull h5 h20 hF
  have h20' : (extremePoints ℝ P).ncard = 20 := by
    generalize (extremePoints ℝ (F : Set E)).ncard = a at *
    generalize (extremePoints ℝ P).ncard = b at *
    omega
  refine ⟨h20', isFullFacet_of_two_mul_ncard_extremePoints_eq hP hfull hc (by omega) ?_⟩
  rw [h20', h10]

end KalaiD5
