module

public import KalaiD5.Short.TwentyFacets
public import KalaiD5.Short.Cover
public import KalaiD5.LocalGeometry.StressPrices

@[expose] public section

/-!
# Facets of a centred five-polytope with eighteen vertices

Blueprint nodes `lem:eighteen-facets` (parts (a), (b)) and `lem:eighteen-facet-claim` (nonsimple
case); manuscript `kalai_d5_reduced.tex` L341–L345.

Standing hypotheses (P): `E` is a real vector space with `finrank ℝ E = 5`, `P ⊆ E` is a
full-dimensional polytope centred at `0`; (H) is (P) together with `¬ Hanner P` and
`s(P) ≤ 243`; moreover `f₀(P) = 18`, and `F` is a facet of `P` (a face of rank `5`).

* Clause (a), `2 f₀(F) ≤ 18`, is `CentralAt.facet_standing_of_ncard_le_twenty` with
  `f₀ = 18 ≤ 20`.
* `CentralAt.isFullFacet_of_ncard_facet_eq_nine` (clause (b)): if `f₀(F) = 9` then `F` is full.
* `CentralAt.vertexSurplus_add_toricG2_le_two_mul_charge_of_charge_pos` (the nonsimple case of
  `lem:eighteen-facet-claim`): if `u(F) > 0` then `f₀(F) - 5 + g(F) ≤ 2 u(F)`.

No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- **Nine-vertex facets are full at eighteen vertices** (`lem:eighteen-facets` (b)). If `P` is a
centred full-dimensional five-polytope with `18` vertices, every facet with `9` vertices is full:
its vertices and their negatives exhaust the vertices of `P`. -/
theorem CentralAt.isFullFacet_of_ncard_facet_eq_nine (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hv : (extremePoints ℝ P).ncard = 18)
    {F : Face P} (hF : F.rank = 5) (h9 : (extremePoints ℝ (F : Set E)).ncard = 9) :
    IsFullFacet F := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  exact isFullFacet_of_two_mul_ncard_extremePoints_eq hP hfull hc (by omega) (by omega)

/-- **The facet inequality at eighteen vertices, nonsimple case**
(`lem:eighteen-facet-claim`). Under (H) with `f₀(P) = 18`, a facet `F` with `u(F) > 0` satisfies
`f₀(F) - 5 + g(F) ≤ 2 u(F)`, i.e. `vertexSurplus F + toricG2 F ≤ 2 * charge F`. -/
theorem CentralAt.vertexSurplus_add_toricG2_le_two_mul_charge_of_charge_pos (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18) {F : Face P}
    (hF : F.rank = 5) (hu : 0 < charge (F : Set E)) :
    vertexSurplus (F : Set E) + toricG2 (F : Set E) ≤ 2 * charge (F : Set E) := by
  obtain ⟨hFP, h4, h2, -⟩ := hc.facet_standing_of_ncard_le_twenty hP hfull h5 (by omega) hF
  have hle9 : (extremePoints ℝ (F : Set E)).ncard ≤ 9 := by
    generalize (extremePoints ℝ (F : Set E)).ncard = a at *
    generalize (extremePoints ℝ P).ncard = b at *
    omega
  have hs : vertexSurplus (F : Set E) ≤ 4 := by
    unfold vertexSurplus
    generalize (extremePoints ℝ (F : Set E)).ncard = a at *
    omega
  have hg1 := PolytopeSet.toricG2_le_charge_sub_one_of_nine hFP h4 hs hu
  have hg0 := PolytopeSet.toricG2_nonneg hFP (by omega)
  have hid := PolytopeSet.toricG2_eq_of_finrank_eq_four hFP h4
  have hz0 := PolytopeSet.flagDefect_nonneg hFP h4
  have hz1 : charge (F : Set E) = 1 → flagDefect (F : Set E) ≤ 1 :=
    PolytopeSet.flagDefect_le_one_of_charge_eq_one hFP h4
  have h9 : (extremePoints ℝ (F : Set E)).ncard = 9 →
      ((extremePoints ℝ (F : Set E)).ncard : ℤ) + charge (F : Set E) - toricG2 (F : Set E) ≠ 10 ∨
        2 < charge (F : Set E) := by
    intro h9
    by_cases hu2 : charge (F : Set E) ≤ 2
    · exact Or.inl (hc.ncard_add_charge_sub_toricG2_ne_ten hP hfull h5 hnH h243
        (hc.isFullFacet_of_ncard_facet_eq_nine hP hfull h5 hv hF h9) (by omega) hu2)
    · exact Or.inr (by omega)
  unfold vertexSurplus facetSurplus at hid
  unfold vertexSurplus at hs ⊢
  generalize flagDefect (F : Set E) = z at *
  generalize toricG2 (F : Set E) = g at *
  generalize charge (F : Set E) = u at *
  generalize (Nat.card {G : Face (F : Set E) // G.rank = 4} : ℤ) = f3 at *
  generalize (extremePoints ℝ (F : Set E)).ncard = a at *
  omega

end KalaiD5
