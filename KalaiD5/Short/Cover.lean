module

public import KalaiD5.Short.SquareCutCovers
public import KalaiD5.Short.SquareCutTwoFaces
public import KalaiD5.Short.SmallEighteen
public import KalaiD5.LocalGeometry.FullFacetBounds
public import KalaiD5.LocalGeometry.SmallChargeStress
public import KalaiD5.LocalGeometry.EdgeDefect

@[expose] public section

/-!
# The covering contradiction and `lem:cover` (b), (c)

Blueprint nodes `lem:cover-contradiction` and `lem:cover` (clauses (b), (c); clause (a) is the
library's `CentralAt.not_combEquiv_two_two_of_faceCount_le`); manuscript `kalai_d5_reduced.tex`
L265–L296.

Standing hypotheses (H): `E` is a real vector space with `finrank ℝ E = 5`, `P ⊆ E` is a
full-dimensional polytope centred at `0`, not Hanner, with `s(P) ≤ 243`. `F` is a full facet.

* `CentralAt.eight_mul_add_seven_mul_le_of_isFullFacet`: `8 (f₁(F) + f₃(F)) + 7 m ≤ 378`, with
  `m = 2 c(F)` the number of ordered strictly antipodal pairs (the manuscript's
  `4 (f₁(F) + f₃(F)) + 7 c(F) ≤ 189`);
* `CentralAt.eight_le_natCard_facets_of_flagDefect_eq_one`: if `z(F) = 1` then `f₃(F) ≥ 8`
  (`lem:cover` (b));
* `CentralAt.ncard_add_charge_sub_toricG2_ne_ten`: if `1 ≤ u(F) ≤ 2` then `f₀(F) + u(F) - g(F) ≠ 10`
  (`lem:cover` (c)).

No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

local notation "f[" X "," k "]" => Nat.card {K : Face X // Face.rank K = k}

namespace CentralAt

/-- **Lemma `lem:cover-contradiction`.** Under (H), a full facet `F` of `P` satisfies
`8 (f₁(F) + f₃(F)) + 7 m ≤ 378`, where `m` is the number of ordered strictly antipodal pairs of `F`
(`m = 2 c(F)`); this is `4 (f₁(F) + f₃(F)) + 7 c(F) ≤ 189`. It combines the stress bound through a
full facet (`CentralAt.full_face_stress_bound`), `s(F) = 1 + 2 f₁(F) + 2 f₃(F)`
(`PolytopeSet.faceCount_eq_of_finrank_eq_four`), `s(P) ≤ 243` and `f₄ ≥ 18`
(`CentralAt.eighteen_le_natCard_facets`). -/
theorem eight_mul_add_seven_mul_le_of_isFullFacet (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    {F : Face P} (hF : IsFullFacet F) :
    8 * ((Nat.card {K : Face (F : Set E) // K.rank = 2} : ℤ) +
        Nat.card {K : Face (F : Set E) // K.rank = 4}) +
      7 * (Nat.card {p : E × E // IsStrictlyAntipodal (F : Set E) p.1 p.2} : ℤ) ≤ 378 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have hdim : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) (by rw [hF.1, h5])
  have hstress := hc.full_face_stress_bound hP hfull hF h5
  have hs := PolytopeSet.faceCount_eq_of_finrank_eq_four hFP hdim
  have h18 := hc.eighteen_le_natCard_facets hP hfull h5 hnH h243
  have h243' : (faceCount P : ℤ) ≤ 243 := by exact_mod_cast h243
  have h18' : (18 : ℤ) ≤ (f[P, 5] : ℤ) := by exact_mod_cast h18
  generalize (faceCount (F : Set E) : ℤ) = sF at *
  generalize (faceCount P : ℤ) = sP at *
  generalize (f[P, 5] : ℤ) = f4 at *
  generalize (Nat.card {K : Face (F : Set E) // K.rank = 2} : ℤ) = f1 at *
  generalize (Nat.card {K : Face (F : Set E) // K.rank = 4} : ℤ) = f3 at *
  generalize (Nat.card {p : E × E // IsStrictlyAntipodal (F : Set E) p.1 p.2} : ℤ) = m at *
  linarith

/-- **Lemma `lem:cover` (b).** Under (H), a full facet `F` of `P` with `z(F) = 1` has at least
eight facets. Otherwise `f₃(F) = 7` (`squareCut_setting_of_natCard_facets_le_seven`), `m ≥ 24`
(`twenty_four_le_natCard_isStrictlyAntipodal_of_natCard_facets_le_seven`) and `f₁(F) ≥ 20`
(`twenty_le_natCard_edges_of_natCard_facets_le_seven`), so that
`8 (20 + 7) + 7 · 24 = 384 > 378` contradicts
`eight_mul_add_seven_mul_le_of_isFullFacet`. -/
theorem eight_le_natCard_facets_of_flagDefect_eq_one (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    {F : Face P} (hF : IsFullFacet F) (hz : flagDefect (F : Set E) = 1) :
    8 ≤ Nat.card {K : Face (F : Set E) // K.rank = 4} := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  by_contra hlt
  have h7 : Nat.card {K : Face (F : Set E) // K.rank = 4} ≤ 7 := by omega
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have hdim : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) (by rw [hF.1, h5])
  obtain ⟨Y, hY⟩ := hFP.exists_isIntrinsicPolar hdim
  have hf3 := (squareCut_setting_of_natCard_facets_le_seven hP hfull hc h5 hnH h243 hF hz h7
    hY).1
  have hm := twenty_four_le_natCard_isStrictlyAntipodal_of_natCard_facets_le_seven hP hfull hc h5
    hnH h243 hF hz h7
  have hf1 := twenty_le_natCard_edges_of_natCard_facets_le_seven hP hfull hc h5 hnH h243 hF hz h7
  have hmain := eight_mul_add_seven_mul_le_of_isFullFacet hP hfull hc h5 hnH h243 hF
  generalize Nat.card {K : Face (F : Set E) // K.rank = 2} = f1 at *
  generalize Nat.card {K : Face (F : Set E) // K.rank = 4} = f3 at *
  generalize Nat.card {p : E × E // IsStrictlyAntipodal (F : Set E) p.1 p.2} = m at *
  omega

/-- **Lemma `lem:cover` (c).** Under (H), for a full facet `F` of `P` with `1 ≤ u(F) ≤ 2`
(`u = charge`), `f₀(F) + u(F) - g(F) ≠ 10` (`g = toricG2`). Otherwise
`z = 3 f₃(F) - 10 - (f₀(F) + u - g) = 3 f₃(F) - 20` (`toricG2_eq_of_finrank_eq_four`), and
`0 ≤ z` (`flagDefect_nonneg`) with `z ≤ 1` (`u = 1`) or `z ≤ 3 ∨ z = 6` (`u = 2`) forces
`f₃(F) = 7` and `z = 1`, which contradicts (b). -/
theorem ncard_add_charge_sub_toricG2_ne_ten (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    {F : Face P} (hF : IsFullFacet F) (h1 : 1 ≤ charge (F : Set E))
    (h2 : charge (F : Set E) ≤ 2) :
    ((extremePoints ℝ (F : Set E)).ncard : ℤ) + charge (F : Set E) - toricG2 (F : Set E) ≠ 10 := by
  intro h10
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have hdim : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) (by rw [hF.1, h5])
  have hg := PolytopeSet.toricG2_eq_of_finrank_eq_four hFP hdim
  have hz0 := PolytopeSet.flagDefect_nonneg hFP hdim
  have hu1 : charge (F : Set E) = 1 → flagDefect (F : Set E) ≤ 1 :=
    PolytopeSet.flagDefect_le_one_of_charge_eq_one hFP hdim
  have hu2 : charge (F : Set E) = 2 → flagDefect (F : Set E) ≤ 3 ∨ flagDefect (F : Set E) = 6 :=
    fun hu ↦ by
      rcases PolytopeSet.flagDefect_le_three_or_of_charge_eq_two hFP hdim hu with h | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr h
  unfold vertexSurplus facetSurplus at hg
  have hz : flagDefect (F : Set E) = 1 := by
    generalize flagDefect (F : Set E) = z at *
    generalize toricG2 (F : Set E) = g at *
    generalize charge (F : Set E) = u at *
    generalize ((extremePoints ℝ (F : Set E)).ncard : ℤ) = f0 at *
    generalize (Nat.card {G : Face (F : Set E) // G.rank = 4} : ℤ) = f3 at *
    omega
  have h8 := eight_le_natCard_facets_of_flagDefect_eq_one hP hfull hc h5 hnH h243 hF hz
  have h8' : (8 : ℤ) ≤ (Nat.card {G : Face (F : Set E) // G.rank = 4} : ℤ) := by
    exact_mod_cast h8
  rw [hz] at hg
  generalize toricG2 (F : Set E) = g at *
  generalize charge (F : Set E) = u at *
  generalize ((extremePoints ℝ (F : Set E)).ncard : ℤ) = f0 at *
  generalize (Nat.card {G : Face (F : Set E) // G.rank = 4} : ℤ) = f3 at *
  omega

end CentralAt

end KalaiD5
