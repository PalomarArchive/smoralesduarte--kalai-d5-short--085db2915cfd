module

public import KalaiD5.Short.Basic
public import KalaiD5.Short.Budgets
public import KalaiD5.Short.EighteenPairSum
public import KalaiD5.Short.SmallEighteen
public import KalaiD5.Short.ProductLinksBudget
public import KalaiD5.Short.GlobalCount

@[expose] public section

/-!
# Eighteen vertices are impossible

Blueprint nodes `lem:eighteen-eighteen`, `lem:eighteen-twenty` and `lem:assembly-eighteen`;
manuscript `kalai_d5_reduced.tex` L341–L350.

Hypotheses (H): `E` is a real vector space with `finrank ℝ E = 5`, `P ⊆ E` is a full-dimensional
polytope centred at `0`, `¬ Hanner P` and `s(P) ≤ 243`. Write `f[P, k]` for the number of faces of
rank `k`, `U`, `G` for the sums of `pairCharge`, `pairLift toricG2` over the antipodal facet pairs of
`P`, and `U°`, `G°` for the same sums over those of `polar P` (these are literally `U`, `G` of
`polar P`).

* `CentralAt.false_of_ncard_eq_eighteen_of_natCard_facets_eq_eighteen` (`lem:eighteen-eighteen`):
  (H), `f₀ = 18` and `f₄ = 18` are contradictory;
* `CentralAt.false_of_ncard_eq_eighteen_of_natCard_facets_eq_twenty` (`lem:eighteen-twenty`):
  (H), `f₀ = 18` and `f₄ = 20` are contradictory;
* `CentralAt.ncard_extremePoints_ne_eighteen` (`lem:assembly-eighteen`): under (H), `f₀ ≠ 18`.

The blueprint's hypothesis `f₀ ≤ f₄` in `lem:assembly-eighteen` is omitted: the blueprint proof
(`assembly.tex`) states that it is unused, because `f₄ ∈ {18, 20}` follows from (H) and
`f₀ = 18` alone (`CentralAt.natCard_facets_eq_of_ncard_eq_eighteen`). This is the strengthening the
blueprint remark describes, not a change of meaning. All inequalities are in `ℤ`; no new
definitions.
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

/-- **No `(18, 18)`** (`lem:eighteen-eighteen`). Under (H), `f₀ = 18` and `f₄ = 18` are
contradictory.

At `P`, `pair_sum_of_ncard_eq_eighteen` gives `2U - G ≥ 23`. The polar `polar P` satisfies (H)
(`polar_standing`, `not_hanner_polar`, `faceCount_polar_eq`), has `f₀(polar P) = f₄ = 18` and
`f₄(polar P) = f₀ = 18` (`natCard_rank_polar_eq`), so the same lemma gives `2U° - G° ≥ 23`. But
`budgets` gives `T ≤ 126 - 3·36 = 18` and `(2U - G) + (2U° - G°) ≤ 3T - 10 ≤ 44`. -/
theorem false_of_ncard_eq_eighteen_of_natCard_facets_eq_eighteen (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18) (h18 : f[P, 5] = 18) :
    False := by
  obtain ⟨hQ, hfullQ, hcQ, h5Q⟩ := hc.polar_standing hP hfull h5
  have hnHQ := hc.not_hanner_polar hP hfull h5 hnH
  have h243Q : faceCount (polar P) ≤ 243 := by rw [hc.faceCount_polar_eq hP hfull h5]; exact h243
  have hd := hfull.finrank_vectorSpan_eq_five h5
  have hE : f[P, 2] + f[P, 4] ≤ 120 := by
    exact_mod_cast (hP.faceCount_le_243_iff hd).1 h243
  have hv1 : f[P, 1] = 18 := by rw [hP.natCard_rank_eq_one, hv]
  have hvQ : (extremePoints ℝ (polar P)).ncard = 18 := by
    rw [← hQ.natCard_rank_eq_one, hc.natCard_rank_polar_eq hP hfull h5 (j := 5) (k := 1) rfl, h18]
  have hfQ : f[polar P, 5] = 18 := by
    rw [hc.natCard_rank_polar_eq hP hfull h5 (j := 1) (k := 5) rfl, hv1]
  obtain ⟨-, h2⟩ := hc.pair_sum_of_ncard_eq_eighteen hP hfull h5 hnH h243 hv
  obtain ⟨-, h2Q⟩ := hcQ.pair_sum_of_ncard_eq_eighteen hQ hfullQ h5Q hnHQ h243Q hvQ
  obtain ⟨-, -, hT, hsum⟩ := hc.budgets hP hfull h5 hE
  rw [hfQ] at h2Q
  rw [hv1, h18] at hT
  rw [h18] at h2
  generalize ∑ᶠ π : AntipodalPairs P 5, pairCharge π = U at *
  generalize ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π = U' at *
  generalize ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π = G at *
  generalize ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π = G' at *
  generalize f[P, 1] = a at *
  generalize f[P, 2] = b at *
  generalize f[P, 4] = c at *
  generalize f[P, 5] = d at *
  generalize f[polar P, 5] = e at *
  subst hv1 h18
  push_cast at *
  omega

/-- **No `(18, 20)`** (`lem:eighteen-twenty`). Under (H), `f₀ = 18` and `f₄ = 20` are
contradictory.

With `N = 38`, `budgets` gives `T ≤ 126 - 114 = 12`. (1) `2U - G ≥ 22` and `G ≥ 0`
(`pair_sum_of_ncard_eq_eighteen`, `natCard_facets_eq_of_ncard_eq_eighteen`), so `U ≥ 11`.
(2) `U ≤ 2U°` (`finsum_pairCharge_le_two_mul_polar`). (3) `0 ≤ 3T - 2(U + U°)`
(`polygonDefect_eq`, `finsum_polygonDefect_nonneg`), so `U + U° ≤ 18` and `U° ≤ 7`. (4) `polar P`
satisfies (H) and has `20` vertices, so `G° ≤ U°`
(`finsum_pairLift_toricG2_le_finsum_pairCharge_of_ncard_eq_twenty`), hence `2U° - G° ≥ U° ≥ 6`.
(5) The last clause of `budgets` gives `22 + 6 ≤ (2U - G) + (2U° - G°) ≤ 3·12 - 10 = 26`. -/
theorem false_of_ncard_eq_eighteen_of_natCard_facets_eq_twenty (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18) (h20 : f[P, 5] = 20) :
    False := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨hQ, hfullQ, hcQ, h5Q⟩ := hc.polar_standing hP hfull h5
  have hnHQ := hc.not_hanner_polar hP hfull h5 hnH
  have h243Q : faceCount (polar P) ≤ 243 := by rw [hc.faceCount_polar_eq hP hfull h5]; exact h243
  have hd := hfull.finrank_vectorSpan_eq_five h5
  have hE : f[P, 2] + f[P, 4] ≤ 120 := by
    exact_mod_cast (hP.faceCount_le_243_iff hd).1 h243
  have hv1 : f[P, 1] = 18 := by rw [hP.natCard_rank_eq_one, hv]
  have hvQ : (extremePoints ℝ (polar P)).ncard = 20 := by
    rw [← hQ.natCard_rank_eq_one, hc.natCard_rank_polar_eq hP hfull h5 (j := 5) (k := 1) rfl, h20]
  obtain ⟨-, h2⟩ := hc.pair_sum_of_ncard_eq_eighteen hP hfull h5 hnH h243 hv
  obtain ⟨hG0, -⟩ := hc.natCard_facets_eq_of_ncard_eq_eighteen hP hfull h5 hnH h243 hv
  obtain ⟨-, -, hT, hsum⟩ := hc.budgets hP hfull h5 hE
  have hU2 := hc.finsum_pairCharge_le_two_mul_polar hP hfull h5
  have hV := hc.polygonDefect_eq hP hfull h5
  have hV0 := hP.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hP hfull)
  rw [hv1, h20] at hT
  rw [h20] at h2
  -- `U ≥ 11`, `U ≤ 7`-bound for the polar
  have hU11 : 11 ≤ ∑ᶠ π : AntipodalPairs P 5, pairCharge π := by
    generalize ∑ᶠ π : AntipodalPairs P 5, pairCharge π = U at *
    generalize ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π = G at *
    generalize (fl[P, 1, 5] : ℤ) = a at *
    omega
  have hU7 : ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π ≤ 7 := by
    rw [hv1, h20] at hV
    generalize (∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
      ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3)) = V at *
    generalize ∑ᶠ π : AntipodalPairs P 5, pairCharge π = U at *
    generalize ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π = U' at *
    generalize f[P, 2] = b at *
    generalize f[P, 4] = c at *
    push_cast at *
    omega
  have hGU := hcQ.finsum_pairLift_toricG2_le_finsum_pairCharge_of_ncard_eq_twenty hQ hfullQ h5Q
    hnHQ h243Q hvQ hU7
  rw [hv1, h20] at hsum
  generalize ∑ᶠ π : AntipodalPairs P 5, pairCharge π = U at *
  generalize ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π = U' at *
  generalize ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π = G at *
  generalize ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π = G' at *
  generalize f[P, 2] = b at *
  generalize f[P, 4] = c at *
  push_cast at *
  omega

/-- **Eighteen vertices are impossible** (`lem:assembly-eighteen`). Under (H), a polytope `P` has
`f₀ ≠ 18`. By `natCard_facets_eq_of_ncard_eq_eighteen`, `f₄ ∈ {18, 20}`, and each case is
contradictory (`false_of_ncard_eq_eighteen_of_natCard_facets_eq_eighteen`,
`false_of_ncard_eq_eighteen_of_natCard_facets_eq_twenty`). The blueprint's hypothesis `f₀ ≤ f₄` is
not needed (see the module docstring). -/
theorem ncard_extremePoints_ne_eighteen (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) :
    (extremePoints ℝ P).ncard ≠ 18 := fun hv ↦ by
  obtain ⟨-, -, -, h | h⟩ := hc.natCard_facets_eq_of_ncard_eq_eighteen hP hfull h5 hnH h243 hv
  · exact hc.false_of_ncard_eq_eighteen_of_natCard_facets_eq_eighteen hP hfull h5 hnH h243 hv h
  · exact hc.false_of_ncard_eq_eighteen_of_natCard_facets_eq_twenty hP hfull h5 hnH h243 hv h

end CentralAt

end KalaiD5
