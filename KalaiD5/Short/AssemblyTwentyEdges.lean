module

public import KalaiD5.Short.Basic
public import KalaiD5.Short.Budgets
public import KalaiD5.Short.PolarFacetBound
public import KalaiD5.Counting.FacetSumsPolar
public import KalaiD5.Counting.Slack
public import KalaiD5.Counting.Antipodes

@[expose] public section

/-!
# Edges at twenty vertices

Blueprint nodes `lem:twenty-edges` and `lem:min-eighteen-twenty` (the clause `N ≤ 42`);
manuscript `kalai_d5_reduced.tex` L248 and L355–L356.

Throughout, `P` satisfies the standing hypotheses (P): `PolytopeSet P`, `FullDim P`,
`CentralAt 0 P`, `finrank ℝ E = 5`. Write `f[P, k]` for the number of faces of rank `k` and
`fl[P, 1, 5]` for the number of flags `G₁ ≤ G₂` of ranks `1` and `5` (this is `f₀₄`).

* `CentralAt.natCard_vertices_add_facets_le_forty_two`: if `f₂ + f₄ ≤ 120`, then `N = f₀ + f₄ ≤ 42`
  (the clause `N ≤ 42` of `lem:min-eighteen-twenty`; `U ≥ 0`, `U ≤ T ≤ 126 - 3N`);
* `CentralAt.finsum_facets_polar_ncard_eq` (clause (a) of `lem:twenty-edges`): summed over the facets
  `F` of `polar P`, `∑ f₀(F) = f₀₄`, `∑ f₃(F) = 2 f₁`, and `polar P` has `f₀` facets;
* clause (b) is `CentralAt.even_natCard_rank` with `k = 2`, used inside `twenty_edges`;
* `CentralAt.twenty_edges` (clause (c)): if `f₀ = 20 ≤ f₄` (and `f₂ + f₄ ≤ 120`), then
  `40 ≤ N ≤ 42`, `f₄ ≤ 22`, `f₀₄ ≥ 152`, `8 f₁ ≥ f₀₄ + 300`, `f₁ ≥ 58`, `f₃ ≤ 62`.

The per-vertex dictionary of (a) is `CentralAt.facet_polar_vertex_spec`, with the uniqueness of the
vertex in `CentralAt.existsUnique_vertex_of_facet_polar` (both in
`KalaiD5/Short/PolarVertexFacets.lean`). This file states only the identities of the sums
in `CentralAt.finsum_facets_polar_ncard_eq`. All counts are combined in `ℤ`.

No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- `f[X, k]` is the number of faces of rank `k` of `X`. -/
local notation "f[" X "," k "]" => Nat.card {K : Face X // Face.rank K = k}

/-- `fl[X, a, b]` is the number of flags `G₁ ≤ G₂` of `X` with ranks `a` and `b`. -/
local notation "fl[" X "," a "," b "]" =>
  Nat.card {p : Face X × Face X //
    Face.rank (Prod.fst p) = a ∧ Face.rank (Prod.snd p) = b ∧ Prod.fst p ≤ Prod.snd p}

namespace CentralAt

/-- **`N ≤ 42`** (clause of `lem:min-eighteen-twenty`): if `f₂ + f₄ ≤ 120`, then `f₀ + f₄ ≤ 42`.
From the budgets `U ≤ T ≤ 126 - 3N` and `U ≥ 0`. -/
theorem natCard_vertices_add_facets_le_forty_two (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hE : f[P, 2] + f[P, 4] ≤ 120) :
    f[P, 1] + f[P, 5] ≤ 42 := by
  obtain ⟨-, hUT, hT, -⟩ := hc.budgets hP hfull h5 hE
  have hU := (hc.finsum_pairCharge_nonneg hP hfull h5).1
  generalize ∑ᶠ π : AntipodalPairs P 5, pairCharge π = U at *
  have : ((f[P, 1] + f[P, 5] : ℕ) : ℤ) ≤ 42 := by push_cast; omega
  exact_mod_cast this

/-- **Clause (a) of `lem:twenty-edges`**: summed over the facets `F` of `polar P`,
`∑ f₀(F) = f₀₄` and `∑ f₃(F) = 2 f₁` (`f₃(F)` the number of facets of the four-polytope `F`, i.e. its
faces of rank `4`), and `polar P` has `f₀` facets. -/
theorem finsum_facets_polar_ncard_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    ∑ᶠ F : {F : Face (polar P) // F.rank = 5},
        ((extremePoints ℝ (F : Set (Module.Dual ℝ E))).ncard : ℤ) = fl[P, 1, 5] ∧
      ∑ᶠ F : {F : Face (polar P) // F.rank = 5},
        (Nat.card {G : Face ((F : Face (polar P)) : Set (Module.Dual ℝ E)) // G.rank = 4} : ℤ) =
        2 * f[P, 2] ∧
      Nat.card {F : Face (polar P) // F.rank = 5} = f[P, 1] := by
  obtain ⟨hQ, -, -, -⟩ := CentralAt.polar_standing hP hfull hc h5
  have := hQ.finite_face
  have h0 := hc.core_zero hP hfull
  have hn : Nat.card {F : Face (polar P) // F.rank = 5} = f[P, 1] :=
    hc.natCard_rank_polar_eq hP hfull h5 (j := 1) (k := 5) (by omega)
  have hconst : ∀ c : ℤ, ∑ᶠ _ : {F : Face (polar P) // F.rank = 5}, c = (f[P, 1] : ℤ) * c := by
    intro c
    rw [hQ.finsum_rank_const 5 c, hn]
  have h1 := hP.finsum_vertexSurplus_facets_polar h5 h0
  have h2 := hP.finsum_facetSurplus_facets_polar h5 h0
  simp only [vertexSurplus, facetSurplus] at h1 h2
  rw [finsum_sub_distrib (Set.toFinite _) (Set.toFinite _), hconst] at h1 h2
  refine ⟨?_, ?_, hn⟩
  · linarith
  · linarith

/-- **Edges at twenty vertices** (`lem:twenty-edges`(c)): if `f₂ + f₄ ≤ 120`, `f₀ = 20 ≤ f₄`, then
`40 ≤ N ≤ 42`, `f₄ ≤ 22`, `f₀₄ ≥ 152`, `8 f₁ ≥ f₀₄ + 300`, `f₁ ≥ 58` and `f₃ ≤ 62`, where
`f₁ = f[P, 2]` and `f₃ = f[P, 4]` count the faces of ranks `2` and `4`. -/
theorem twenty_edges (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hE : f[P, 2] + f[P, 4] ≤ 120)
    (h20 : (extremePoints ℝ P).ncard = 20) (h20' : 20 ≤ f[P, 5]) :
    40 ≤ (f[P, 1] : ℤ) + f[P, 5] ∧ (f[P, 1] : ℤ) + f[P, 5] ≤ 42 ∧ (f[P, 5] : ℤ) ≤ 22 ∧
      152 ≤ (fl[P, 1, 5] : ℤ) ∧ (fl[P, 1, 5] : ℤ) + 300 ≤ 8 * f[P, 2] ∧
      58 ≤ (f[P, 2] : ℤ) ∧ (f[P, 4] : ℤ) ≤ 62 := by
  obtain ⟨hQ, -, -, -⟩ := CentralAt.polar_standing hP hfull hc h5
  have := hQ.finite_face
  have hv : f[P, 1] = 20 := by rw [hP.natCard_rank_eq_one, h20]
  have hN := hc.natCard_vertices_add_facets_le_forty_two hP hfull h5 hE
  have h04 := hc.four_mul_sub_eight_le_flag_vertex_facet_of_stress hP hfull h5
  obtain ⟨ha1, ha2, ha3⟩ := hc.finsum_facets_polar_ncard_eq hP hfull h5
  have hd2 : finrank ℝ (vectorSpan ℝ P) = 5 := hfull.finrank_vectorSpan_eq_five h5
  obtain ⟨k, hk⟩ := hc.even_natCard_rank (k := 2) (by norm_num) (by omega)
  have h22 : f[P, 5] ≤ 22 := by omega
  -- the sum of the bounds `f₀(F) ≤ 4 f₃(F) - 15` over the facets of `polar P`
  have hsum : ∑ᶠ F : {F : Face (polar P) // F.rank = 5},
        ((extremePoints ℝ (F : Set (Module.Dual ℝ E))).ncard : ℤ) ≤
      ∑ᶠ F : {F : Face (polar P) // F.rank = 5},
        (4 * (Nat.card {G : Face ((F : Face (polar P)) : Set (Module.Dual ℝ E)) // G.rank = 4} :
          ℤ) - 15) :=
    finsum_le_finsum (Set.toFinite _) (Set.toFinite _) fun F ↦
      (hc.facet_polar_bound_of_le_twenty_two hP hfull h5 F.1 F.2 h22).2
  have hdist : ∑ᶠ F : {F : Face (polar P) // F.rank = 5},
        (4 * (Nat.card {G : Face ((F : Face (polar P)) : Set (Module.Dual ℝ E)) // G.rank = 4} :
          ℤ) - 15) =
      4 * ∑ᶠ F : {F : Face (polar P) // F.rank = 5},
        (Nat.card {G : Face ((F : Face (polar P)) : Set (Module.Dual ℝ E)) // G.rank = 4} : ℤ) -
      ∑ᶠ _ : {F : Face (polar P) // F.rank = 5}, (15 : ℤ) := by
    rw [finsum_sub_distrib (Set.toFinite _) (Set.toFinite _), mul_finsum]
  rw [hdist, ha1, ha2, hQ.finsum_rank_const 5 15, ha3] at hsum
  generalize f[P, 1] = a at *
  generalize f[P, 2] = b at *
  generalize f[P, 4] = c at *
  generalize f[P, 5] = d at *
  generalize fl[P, 1, 5] = e at *
  subst hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end CentralAt

end KalaiD5
