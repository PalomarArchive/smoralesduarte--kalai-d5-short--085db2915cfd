module

public import KalaiD5.Short.SmallSixteen
public import KalaiD5.Short.Budgets
public import KalaiD5.Short.AssemblyTwentyEdges
public import KalaiD5.Short.RidgeMisses
public import KalaiD5.Geometry.CentredFaceSpan

@[expose] public section

/-!
# At least eighteen vertices and facets; `D(P) ≥ 16` at eighteen vertices

Blueprint nodes `lem:small-eighteen-dp`, `lem:small-vertices` (clauses (a), (b)) and
`lem:min-eighteen-twenty`; manuscript `kalai_d5_reduced.tex` L207–L209, L223–L224 and L248.

Standing hypotheses (H): `E` is a real vector space with `finrank ℝ E = 5`, `P ⊆ E` is a
full-dimensional polytope centred at `0`, not Hanner, with `s(P) ≤ 243`. Write `f₀ = f[P, 1]`,
`f₁ = f[P, 2]`, `f₃ = f[P, 4]`, `f₄ = f[P, 5]`, `f₀₄ = fl[P, 1, 5]`, `D = twoFaceExcess`, `U`, `U°`
the sums of `pairCharge` and `G`, `G°` the sums of `pairLift toricG2` over the antipodal facet pairs
of `P` and of `polar P`.

* `CentralAt.three_mul_twoFaceExcess_eq`: `3 D(P) = f₀₄ + 4 (f₀ + f₄) - 18 - 10 f₄ + 3 G + G° - 2 U`,
  a general identity for centred full-dimensional five-polytopes;
* `CentralAt.eighteen_le_ncard_extremePoints`: `f₀ ≥ 18` (`lem:small-vertices` (a));
* `CentralAt.eighteen_le_natCard_facets`: `f₄ ≥ 18`, by polarity;
* `CentralAt.min_ncard_extremePoints_natCard_facets_eq`: `min (f₀, f₄) ∈ {18, 20}`;
* `CentralAt.sixteen_le_twoFaceExcess_of_ncard_eq_eighteen`: if `f₀ = 18` then `3 D(P) ≥ 46`, hence
  `D(P) ≥ 16` (`lem:small-eighteen-dp`, `lem:small-vertices` (b)).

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

/-- `G ≥ 0`: the toric `g₂` of a facet of a five-polytope is nonnegative
(`PolytopeSet.toricG2_nonneg`), hence so is its sum over the antipodal facet pairs, by the factor of
two `CentralAt.finsum_eq_two_mul_finsum_pairLift` and `finsum_nonneg`. -/
private theorem CentralAt.finsum_pairLift_toricG2_nonneg (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    0 ≤ ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π := by
  have hd := hfull.finrank_vectorSpan_eq_five h5
  have hF := hc.finsum_eq_two_mul_finsum_pairLift hP (k := 5) (by norm_num) (by rw [hd])
    toricG2 toricG2_neg
  have h0 : 0 ≤ ∑ᶠ F : {F : Face P // F.rank = 5}, toricG2 ((F : Face P) : Set E) :=
    finsum_nonneg fun F ↦
      (F.1.isFaceOf.polytopeSet hP).toricG2_nonneg
        (le_trans (by norm_num) (F.1.finrank_vectorSpan_of_rank_eq_add_one (k := 4) F.2).ge)
  linarith

namespace CentralAt

/-- **Lemma `lem:small-eighteen-dp`, the identity.** For a centred full-dimensional five-polytope,
`3 D(P) = f₀₄ + 4 (f₀ + f₄) - 18 - 10 f₄ + 3 G + G° - 2 U`.

Eliminating the pair sum `∑_{P/±} D` between the factor of two (`2 ∑_{P/±} D = 3 D(P) + V`) and
global count (i) (`∑_{P/±} D = f₀₄ - 5 f₄ + G - U`) leaves `V`, which global count (iii)
(`2 V = 2 f₀₄ - 8 N + 36 - 2 G - 2 G°`) expresses by `f₀₄`, `N`, `G`, `G°`. -/
theorem three_mul_twoFaceExcess_eq (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) :
    3 * twoFaceExcess P =
      (fl[P, 1, 5] : ℤ) + 4 * ((f[P, 1] : ℤ) + f[P, 5]) - 18 - 10 * (f[P, 5] : ℤ) +
        3 * ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π +
        ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π -
        2 * ∑ᶠ π : AntipodalPairs P 5, pairCharge π := by
  have h1 := hc.two_mul_finsum_pairLift_twoFaceExcess hP hfull h5
  have h2 := hc.finsum_pairLift_twoFaceExcess_eq hP hfull h5
  have h3 := hc.two_mul_polygonDefect_eq hP hfull h5
  linarith

/-- **Lemma `lem:small-vertices` (a), the vertex count.** Under (H), `P` has at least `18`
vertices: it has at least `14` (`fourteen_le_ncard_extremePoints_of_not_hanner`), not `14`
(`ncard_extremePoints_ne_fourteen`), not `16` (`ncard_extremePoints_ne_sixteen`), and an even number
(`even_ncard_extremePoints`, as `P ≠ {0}`). -/
theorem eighteen_le_ncard_extremePoints (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) :
    18 ≤ (extremePoints ℝ P).ncard := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have h14 := (hc.fourteen_le_ncard_extremePoints_of_not_hanner hP hfull h5 hnH h243).2
  have hne14 := hc.ncard_extremePoints_ne_fourteen hP hfull h5 hnH h243
  have hne16 := hc.ncard_extremePoints_ne_sixteen hP hfull h5 hnH h243
  have hP0 : P ≠ {0} := fun h ↦ by
    have := hfull.finrank_vectorSpan_eq_five h5
    rw [h, vectorSpan_singleton, finrank_bot] at this
    omega
  obtain ⟨m, hm⟩ := hc.even_ncard_extremePoints hP hP0
  generalize (extremePoints ℝ P).ncard = a at *
  omega

/-- **Lemma `min-eighteen-twenty`, `f₄ ≥ 18`.** Under (H), `P` has at least `18` facets, by
applying `eighteen_le_ncard_extremePoints` to `polar P ⊆ Module.Dual ℝ E`, which satisfies (H)
(`polar_standing`, `not_hanner_polar`, `faceCount_polar_eq`) and has `f₄` vertices
(`natCard_rank_polar_eq`, `PolytopeSet.natCard_rank_eq_one`). -/
theorem eighteen_le_natCard_facets (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) :
    18 ≤ f[P, 5] := by
  obtain ⟨hQ, hfullQ, hcQ, h5Q⟩ := hc.polar_standing hP hfull h5
  have hnHQ := hc.not_hanner_polar hP hfull h5 hnH
  have h243Q : faceCount (polar P) ≤ 243 := by rw [hc.faceCount_polar_eq hP hfull h5]; exact h243
  have hvQ : (extremePoints ℝ (polar P)).ncard = f[P, 5] := by
    rw [← hQ.natCard_rank_eq_one]
    exact hc.natCard_rank_polar_eq hP hfull h5 (j := 5) (k := 1) rfl
  have := hcQ.eighteen_le_ncard_extremePoints hQ hfullQ h5Q hnHQ h243Q
  rwa [hvQ] at this

/-- **Lemma `lem:min-eighteen-twenty`.** Under (H), `min (f₀, f₄) = 18` or `20`.

Both are at least `18` and even, and `f₀ + f₄ ≤ 42` (`natCard_vertices_add_facets_le_forty_two`,
since `f₁ + f₃ ≤ 120` from `s(P) ≤ 243`), so the smaller is at most `21`, hence `18` or `20`. -/
theorem min_ncard_extremePoints_natCard_facets_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) :
    min (extremePoints ℝ P).ncard f[P, 5] = 18 ∨ min (extremePoints ℝ P).ncard f[P, 5] = 20 := by
  have hdimP := hfull.finrank_vectorSpan_eq_five h5
  have h0 := hc.eighteen_le_ncard_extremePoints hP hfull h5 hnH h243
  have h4 := hc.eighteen_le_natCard_facets hP hfull h5 hnH h243
  have hE : f[P, 2] + f[P, 4] ≤ 120 := by
    exact_mod_cast (hP.faceCount_le_243_iff hdimP).1 h243
  have hN := hc.natCard_vertices_add_facets_le_forty_two hP hfull h5 hE
  have hev0 := hc.even_natCard_rank (k := 1) le_rfl (by rw [hdimP]; norm_num)
  have hev4 := hc.even_natCard_rank (k := 5) (by norm_num) (by rw [hdimP])
  rw [hP.natCard_rank_eq_one] at hN hev0
  obtain ⟨m, hm⟩ := hev0
  obtain ⟨n, hn⟩ := hev4
  generalize (extremePoints ℝ P).ncard = a at *
  generalize f[P, 5] = b at *
  omega

/-- **Lemma `lem:small-eighteen-dp` and `lem:small-vertices` (b).** Under (H), if `P` has `18`
vertices, then `3 D(P) ≥ 46` and `D(P) ≥ 16`.

By `three_mul_twoFaceExcess_eq` and `3 G + G° ≥ 0` (`finsum_pairLift_toricG2_nonneg` at `P` and at
`polar P`), `3 D ≥ f₀₄ + 4 N - 18 - 10 f₄ - 2 U`; the budgets give `f₀₄ ≥ 4 N - 8` and
`U ≤ 126 - 3 N` (as `E ≤ 120`); with `f₀ = 18` and `f₄ ≥ 18`, `3 D ≥ 14 · 18 + 4 f₄ - 278 ≥ 46`. -/
theorem sixteen_le_twoFaceExcess_of_ncard_eq_eighteen (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (hv : (extremePoints ℝ P).ncard = 18) :
    46 ≤ 3 * twoFaceExcess P ∧ 16 ≤ twoFaceExcess P := by
  have hdimP := hfull.finrank_vectorSpan_eq_five h5
  have hid := hc.three_mul_twoFaceExcess_eq hP hfull h5
  have hG := hc.finsum_pairLift_toricG2_nonneg hP hfull h5
  have hG' : 0 ≤ ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π := by
    obtain ⟨hQ, hfullQ, hcQ, h5Q⟩ := hc.polar_standing hP hfull h5
    exact hcQ.finsum_pairLift_toricG2_nonneg hQ hfullQ h5Q
  have hE : f[P, 2] + f[P, 4] ≤ 120 := by
    exact_mod_cast (hP.faceCount_le_243_iff hdimP).1 h243
  obtain ⟨hI, hU, -, -⟩ := hc.budgets hP hfull h5 hE
  have hE' : ((f[P, 2] : ℤ) + f[P, 4]) ≤ 120 := by exact_mod_cast hE
  have h4 := hc.eighteen_le_natCard_facets hP hfull h5 hnH h243
  have hf1 : (f[P, 1] : ℤ) = 18 := by rw [hP.natCard_rank_eq_one, hv]; rfl
  rw [hf1] at hid hI hU
  have h4' : (18 : ℤ) ≤ f[P, 5] := by exact_mod_cast h4
  generalize twoFaceExcess P = d at *
  generalize (f[P, 5] : ℤ) = x at *
  generalize (f[P, 2] : ℤ) = y at *
  generalize (f[P, 4] : ℤ) = z at *
  generalize (fl[P, 1, 5] : ℤ) = w at *
  generalize ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π = g at *
  generalize ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π = g' at *
  generalize ∑ᶠ π : AntipodalPairs P 5, pairCharge π = u at *
  refine ⟨by omega, by omega⟩

end CentralAt

end KalaiD5
