module

public import KalaiD5.Short.EulerFive
public import KalaiD5.Short.SmallEighteen
public import KalaiD5.Short.CoveringSection
public import KalaiD5.LocalGeometry.FullFacetBounds
public import KalaiD5.LocalGeometry.FullFacetVertices

@[expose] public section

/-!
# The covering inequality in node form

Blueprint node `eq:covering`; manuscript `kalai_d5_reduced.tex` L256–L260.

Standing hypotheses (P): `E` is a real vector space with `finrank ℝ E = 5`, `P ⊆ E` is a
full-dimensional polytope centred at `0`, and `F` is a full facet of `P`. Write
`f[X, k]` for the number of faces of rank `k` of `X`, so `f_i = f[·, i + 1]`, and
`B = F - F` (twice the midsection of `P`). All statements are in `ℤ`.

* `CentralAt.edges_add_ridges_eq_of_isFullFacet`: clause (b),
  `E = 2 (f₁(F) + f₃(F)) + f₀(B) + f₂(B) = 2 (f₁(F) + f₃(F)) + f₁(B) + f₃(B)`;
* `CentralAt.covering_inequality_of_isFullFacet`: clause (c), doubled, with the manuscript's
  constant `24 = 2 · 12`: `8 X + 7 f₀(B) ≤ 4 E + 24 - 7 f₄`;
* `CentralAt.covering_inequality_le_of_isFullFacet`: clause (d), doubled: under (H) the right side
  of (c) is at most `378`.

No new definitions.
-/

open Set Module
open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

local notation "f[" X "," k "]" => Nat.card {K : Face X // Face.rank K = k}

namespace CentralAt

/-- A full facet of a five-polytope has dimension four. -/
private theorem finrank_vectorSpan_isFullFacet (h5 : finrank ℝ E = 5) {F : Face P}
    (hF : IsFullFacet F) : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
  F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) (by rw [hF.1, h5])

/-- The faces of `B = F - F` of rank `r + 1` are nonempty. -/
private theorem natCard_rank_succ_nonempty (B : Set E) (r : ℕ) :
    Nat.card {X : Face B // X.rank = r + 1 ∧ (X : Set E).Nonempty} = f[B, r + 1] :=
  Nat.card_congr (Equiv.subtypeEquivRight fun X ↦ by
    simp only [and_iff_left_iff_imp]
    intro h
    refine Set.nonempty_iff_ne_empty.2 fun h0 ↦ ?_
    have := (Face.rank_eq_zero_iff X).2 h0
    omega)

/-- **`eq:covering` (b), edges and ridges.** For a full facet `F` of a five-polytope `P` centred at
`0`, with `E = f[P,2] + f[P,4]` and `B = F - F`,
`E = 2 (f₁(F) + f₃(F)) + f₀(B) + f₂(B) = 2 (f₁(F) + f₃(F)) + f₁(B) + f₃(B)`, where `f_i(X)` is
`f[X, i + 1]`. The first equality is `natCard_rank_of_isFullFacet` at `r = 1` and `r = 3`; the second
adds Euler's relation for the four-polytope `B` (`PolytopeSet.euler_four`). -/
theorem edges_add_ridges_eq_of_isFullFacet (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) {F : Face P} (hF : IsFullFacet F) :
    ((f[P, 2] : ℤ) + f[P, 4] =
        2 * ((f[(F : Set E), 2] : ℤ) + f[(F : Set E), 4]) +
          f[((F : Set E) - (F : Set E)), 1] + f[((F : Set E) - (F : Set E)), 3]) ∧
      ((f[P, 2] : ℤ) + f[P, 4] =
        2 * ((f[(F : Set E), 2] : ℤ) + f[(F : Set E), 4]) +
          f[((F : Set E) - (F : Set E)), 2] + f[((F : Set E) - (F : Set E)), 4]) := by
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have hB : PolytopeSet ((F : Set E) - (F : Set E)) := hFP.sub hFP
  have hBd : finrank ℝ (vectorSpan ℝ ((F : Set E) - (F : Set E))) = 4 := by
    rw [vectorSpan_sub_self]
    exact finrank_vectorSpan_isFullFacet h5 hF
  have h1 := hc.natCard_rank_of_isFullFacet hP hfull hF 1
  have h3 := hc.natCard_rank_of_isFullFacet hP hfull hF 3
  rw [natCard_rank_succ_nonempty] at h1 h3
  have he := hB.euler_four hBd
  norm_num at h1 h3
  have h1' : (f[P, 2] : ℤ) = 2 * f[(F : Set E), 2] + f[((F : Set E) - (F : Set E)), 1] := by
    exact_mod_cast h1
  have h3' : (f[P, 4] : ℤ) = 2 * f[(F : Set E), 4] + f[((F : Set E) - (F : Set E)), 3] := by
    exact_mod_cast h3
  generalize (f[P, 2] : ℤ) = p2 at *
  generalize (f[P, 4] : ℤ) = p4 at *
  generalize (f[(F : Set E), 2] : ℤ) = a2 at *
  generalize (f[(F : Set E), 4] : ℤ) = a4 at *
  generalize (f[((F : Set E) - (F : Set E)), 1] : ℤ) = b1 at *
  generalize (f[((F : Set E) - (F : Set E)), 2] : ℤ) = b2 at *
  generalize (f[((F : Set E) - (F : Set E)), 3] : ℤ) = b3 at *
  generalize (f[((F : Set E) - (F : Set E)), 4] : ℤ) = b4 at *
  constructor <;> linarith

/-- **`eq:covering` (c), doubled.** For a full facet `F` of a five-polytope `P` centred at `0`, with
`X = f₁(F) + f₃(F)`, `E = f₁(P) + f₃(P)`, `B = F - F`, `f₀(B)` the number of vertices of `B` and
`f₄ = f[P,5]`: `8 X + 7 f₀(B) ≤ 4 E + 24 - 7 f₄`. This is the manuscript's
`4 X + (7/2) f₀(B) ≤ 2 E + 12 - (7/2) f₄` doubled; the library route is
`CentralAt.full_face_stress_bound` with `s(P) = 2 E + 3`, `s(F) = 1 + 2 X` and
`f₀(B) = #{strictly antipodal pairs of F}` (`PolytopeSet.ncard_extremePoints_sub_self`), which
gives the constant `22`, so `24` has `2` to spare. -/
theorem covering_inequality_of_isFullFacet (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) {F : Face P} (hF : IsFullFacet F) :
    8 * ((f[(F : Set E), 2] : ℤ) + f[(F : Set E), 4]) +
        7 * ((extremePoints ℝ ((F : Set E) - (F : Set E))).ncard : ℤ) ≤
      4 * ((f[P, 2] : ℤ) + f[P, 4]) + 24 - 7 * f[P, 5] := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have hFd := finrank_vectorSpan_isFullFacet h5 hF
  have hFnt : (F : Set E).Nontrivial := by
    rw [← not_subsingleton_iff, ← vectorSpan_eq_bot_iff_subsingleton ℝ]
    intro h
    rw [h, finrank_bot] at hFd
    omega
  have hstress := hc.full_face_stress_bound hP hfull hF h5
  have hsP := hP.faceCount_eq_two_mul_add_three (hfull.finrank_vectorSpan_eq_five h5)
  have hsF := PolytopeSet.faceCount_eq_of_finrank_eq_four hFP hFd
  have hA := hFP.ncard_extremePoints_sub_self hFnt
  rw [hA]
  generalize (Nat.card {p : E × E // IsStrictlyAntipodal (F : Set E) p.1 p.2} : ℕ) = A at *
  generalize (faceCount (F : Set E) : ℤ) = sF at *
  generalize (faceCount P : ℤ) = sP at *
  generalize (f[P, 5] : ℤ) = f4 at *
  generalize (f[P, 2] : ℤ) = p2 at *
  generalize (f[P, 4] : ℤ) = p4 at *
  generalize (f[(F : Set E), 2] : ℤ) = a2 at *
  generalize (f[(F : Set E), 4] : ℤ) = a4 at *
  linarith

/-- **`eq:covering` (d), doubled.** Under (H) (`P` not Hanner, `s(P) ≤ 243`), the right side of the
doubled covering inequality is at most `378`: `E ≤ 120` (`PolytopeSet.faceCount_le_243_iff`) and
`f₄ ≥ 18` (`CentralAt.eighteen_le_natCard_facets`) give `480 + 24 - 126 = 378`. -/
theorem covering_inequality_le_of_isFullFacet (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    {F : Face P} (_hF : IsFullFacet F) :
    4 * ((f[P, 2] : ℤ) + f[P, 4]) + 24 - 7 * f[P, 5] ≤ 378 := by
  have hE := (hP.faceCount_le_243_iff (hfull.finrank_vectorSpan_eq_five h5)).1 h243
  have h18 := hc.eighteen_le_natCard_facets hP hfull h5 hnH h243
  have h18' : (18 : ℤ) ≤ (f[P, 5] : ℤ) := by exact_mod_cast h18
  generalize (f[P, 5] : ℤ) = f4 at *
  generalize (f[P, 2] : ℤ) = p2 at *
  generalize (f[P, 4] : ℤ) = p4 at *
  linarith

end CentralAt

end KalaiD5
