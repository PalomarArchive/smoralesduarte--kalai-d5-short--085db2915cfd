module

public import KalaiD5.Short.TwentyFacets
public import KalaiD5.Short.Cover
public import KalaiD5.Short.UnitChargeApices
public import KalaiD5.LocalGeometry.TenVertexStressPrice
public import KalaiD5.LocalGeometry.StressPrices

@[expose] public section

/-!
# Facets of a centred five-polytope with at most twenty vertices: stress and unit charge

Blueprint nodes `lem:twenty-g-u` and `lem:twenty-unit-ridges` (parts (a), (b) of
`lem:twenty-nonsimple`); manuscript `kalai_d5_reduced.tex` L298–L305.

Standing hypotheses (H): `E` is a real vector space with `finrank ℝ E = 5`, `P ⊆ E` is a
full-dimensional polytope centred at `0`, not Hanner, with `s(P) ≤ 243`; moreover `f₀(P) ≤ 20`,
and `F` is a facet of `P` (a face of rank `5`).

* `CentralAt.toricG2_lt_charge_or_of_ncard_le_twenty` (`lem:twenty-g-u`): if `u(F) > 0` then
  `g(F) < u(F)`, or `g(F) = u(F) ≥ 3`;
* `CentralAt.exists_nonsimple_ridges_inter_nonempty_of_charge_eq_one` (`lem:twenty-unit-ridges`): if
  `u(F) = 1`, then `F` has two distinct nonsimple facets with nonempty intersection.

No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- **Stress below charge at twenty** (`lem:twenty-g-u`). Under (H) with `f₀ ≤ 20`, a facet `F` of
`P` with `u(F) > 0` has `g(F) < u(F)`, or `g(F) = u(F) ≥ 3`. -/
theorem CentralAt.toricG2_lt_charge_or_of_ncard_le_twenty (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (h20 : (extremePoints ℝ P).ncard ≤ 20) {F : Face P} (hF : F.rank = 5)
    (hu : 0 < charge (F : Set E)) :
    toricG2 (F : Set E) < charge (F : Set E) ∨
      (toricG2 (F : Set E) = charge (F : Set E) ∧ 3 ≤ charge (F : Set E)) := by
  obtain ⟨hFP, h4, -, h10⟩ := hc.facet_standing_of_ncard_le_twenty hP hfull h5 h20 hF
  by_cases h9 : (extremePoints ℝ (F : Set E)).ncard ≤ 9
  · have hs : vertexSurplus (F : Set E) ≤ 4 := by
      unfold vertexSurplus
      generalize (extremePoints ℝ (F : Set E)).ncard = a at *
      omega
    have := PolytopeSet.toricG2_le_charge_sub_one_of_nine hFP h4 hs hu
    omega
  · have h10' : (extremePoints ℝ (F : Set E)).ncard = 10 := by omega
    have hs : vertexSurplus (F : Set E) ≤ 5 := by
      unfold vertexSurplus
      generalize (extremePoints ℝ (F : Set E)).ncard = a at *
      omega
    have hg := PolytopeSet.toricG2_le_charge_of_ten hFP h4 hs hu
    by_contra hcon
    have hge : toricG2 (F : Set E) = charge (F : Set E) ∧ charge (F : Set E) ≤ 2 := by
      generalize toricG2 (F : Set E) = g at *
      generalize charge (F : Set E) = u at *
      omega
    obtain ⟨-, hfullF⟩ := hc.isFullFacet_of_ncard_facet_eq_ten hP hfull h5 h20 hF h10'
    have hne := hc.ncard_add_charge_sub_toricG2_ne_ten hP hfull h5 hnH h243 hfullF (by omega)
      hge.2
    apply hne
    rw [h10', hge.1]
    simp

/-- **Intersecting nonsimple ridges at unit charge** (`lem:twenty-unit-ridges`). Under (H) with
`f₀ ≤ 20`, a facet `F` of `P` with `u(F) = 1` has two distinct facets `R ≠ R'`, both nonsimple
(`ε > 0`, written as in `PolytopeSet.flagDefect_eq_one_and_ten_le_of_charge_eq_one`), with
`R ∩ R' ≠ ∅`. -/
theorem CentralAt.exists_nonsimple_ridges_inter_nonempty_of_charge_eq_one (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) (h20 : (extremePoints ℝ P).ncard ≤ 20) {F : Face P}
    (hF : F.rank = 5) (hu : charge (F : Set E) = 1) :
    ∃ R R' : Face (F : Set E), R.rank = 4 ∧ R'.rank = 4 ∧ R ≠ R' ∧
      0 < 2 * ((Nat.card {L : Face (R : Set E) // L.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ (R : Set E)).ncard : ℤ) - 4) ∧
      0 < 2 * ((Nat.card {L : Face (R' : Set E) // L.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ (R' : Set E)).ncard : ℤ) - 4) ∧
      ((R : Set E) ∩ (R' : Set E)).Nonempty := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hFP, h4, -, h10⟩ := hc.facet_standing_of_ncard_le_twenty hP hfull h5 h20 hF
  have hdisj : ∀ R R' : Face (F : Set E), R.rank = 4 → R'.rank = 4 → R ≠ R' →
      0 < 2 * ((Nat.card {L : Face (R : Set E) // L.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ (R : Set E)).ncard : ℤ) - 4) →
      0 < 2 * ((Nat.card {L : Face (R' : Set E) // L.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ (R' : Set E)).ncard : ℤ) - 4) →
      Disjoint (R : Set E) (R' : Set E) := by
    intro R R' hR hR' hne hεR hεR'
    rw [Set.disjoint_iff_inter_eq_empty]
    exact hcon R R' hR hR' hne hεR hεR'
  obtain ⟨hz, h10le⟩ :=
    PolytopeSet.flagDefect_eq_one_and_ten_le_of_charge_eq_one hFP h4 hu hdisj
  have h10' : (extremePoints ℝ (F : Set E)).ncard = 10 := by omega
  obtain ⟨-, hfullF⟩ := hc.isFullFacet_of_ncard_facet_eq_ten hP hfull h5 h20 hF h10'
  have hg := PolytopeSet.toricG2_eq_of_finrank_eq_four hFP h4
  have hg0 := PolytopeSet.toricG2_nonneg hFP (by omega)
  have h8 := hc.eight_le_natCard_facets_of_flagDefect_eq_one hP hfull h5 hnH h243 hfullF hz
  have h8' : (8 : ℤ) ≤ (Nat.card {G : Face (F : Set E) // G.rank = 4} : ℤ) := by
    exact_mod_cast h8
  unfold vertexSurplus facetSurplus at hg
  rw [hz, hu, h10'] at hg
  generalize toricG2 (F : Set E) = g at *
  generalize (Nat.card {G : Face (F : Set E) // G.rank = 4} : ℤ) = f3 at *
  push_cast at hg
  omega

end KalaiD5
