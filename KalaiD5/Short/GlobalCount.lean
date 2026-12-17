module

public import KalaiD5.Counting.PairSums
public import KalaiD5.Counting.StressGap
public import KalaiD5.Counting.SlackBudget

@[expose] public section

/-!
# The global count

Blueprint node `eq:global`; manuscript `kalai_d5_reduced.tex` L130–L134.

For a centred centrally symmetric full-dimensional five-polytope `P` (hypotheses (P): `PolytopeSet P`,
`FullDim P`, `CentralAt 0 P`, `finrank ℝ E = 5`), write `D = twoFaceExcess`, `U`, `U°` for the sums of
`pairCharge` over the antipodal facet pairs of `P` and of `polar P`, `G`, `G°` for the sums of
`pairLift toricG2` over those pairs, `N = f₀ + f₄`, `T = f₁ + f₃ - 3N + 6` and `V` for the polygon
defect (written as the `finsum` over the faces of rank `3`). All in `ℤ`, halves cleared:

* `CentralAt.finsum_pairLift_twoFaceExcess_eq`: `Σ_{P/±} D = f₀₄ - 5 f₄ + G - U` (i);
* (ii) is the library's `CentralAt.two_mul_finsum_pairLift_twoFaceExcess` with
  `PolytopeSet.finsum_polygonDefect_nonneg`;
* `CentralAt.two_mul_polygonDefect_eq`: `2 V = 2 f₀₄ - 8 N + 36 - 2 G - 2 G°` (iii);
* `CentralAt.polygonDefect_eq`: `V = 3 T - 2 (U + U°)` (iv).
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

/-- On the antipodal facet pairs of any polytope, `D = g - u + 2 v` (on a representative facet, of
dimension `4`), summed over the pairs. -/
private theorem finsum_pairLift_twoFaceExcess_eq_aux {F : Type*} [AddCommGroup F] [Module ℝ F]
    {X : Set F} (hX : PolytopeSet X) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift twoFaceExcess twoFaceExcess_neg π =
      ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π -
        ∑ᶠ π : AntipodalPairs X 5, pairCharge π +
        2 * ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hπ : ∀ π : AntipodalPairs X 5, pairLift twoFaceExcess twoFaceExcess_neg π =
      pairLift toricG2 toricG2_neg π - pairCharge π +
        2 * pairLift vertexSurplus vertexSurplus_neg π := by
    intro π
    induction π using Quotient.inductionOn with
    | h G =>
      have hne : ((G : Face X) : Set F).Nonempty :=
        nonempty_iff_ne_empty.2 fun h0 ↦ by
          have := G.2
          simp [(Face.rank_eq_zero_iff G.1).2 h0] at this
      have h4 : finrank ℝ (vectorSpan ℝ ((G : Face X) : Set F)) = 4 := by
        have := Face.rank_eq_finrank_vectorSpan_add_one G.1 hne
        have := G.2
        omega
      have hG : PolytopeSet ((G.1 : Face X) : Set F) := G.1.isFaceOf.polytopeSet hX
      rw [pairCharge_eq_pairLift]
      simp only [pairLift_mk]
      rw [hG.twoFaceExcess_eq_of_finrank_eq_four h4, hG.toricG2_eq_of_finrank_eq_four h4]
      ring
  simp only [finsum_eq_sum_of_fintype, hπ, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum]

namespace CentralAt

/-- **Global count (i)**: `Σ_{P/±} D(F) = f₀₄ - 5 f₄ + G - U`, the sum of `pairLift twoFaceExcess`
over the antipodal facet pairs. From `D = g - u + 2 v` on a facet and `2 Σ v = f₀₄ - 5 f₄`
(`two_mul_finsum_pairLift_vertexSurplus`). -/
theorem finsum_pairLift_twoFaceExcess_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    ∑ᶠ π : AntipodalPairs P 5, pairLift twoFaceExcess twoFaceExcess_neg π =
      (fl[P, 1, 5] : ℤ) - 5 * f[P, 5] +
        ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π -
        ∑ᶠ π : AntipodalPairs P 5, pairCharge π := by
  have h := hc.two_mul_finsum_pairLift_vertexSurplus hP hfull h5
  rw [finsum_pairLift_twoFaceExcess_eq_aux hP]
  linarith

/-- **Global count (iii)**: `2 V = 2 f₀₄ - 8 N + 36 - 2 G - 2 G°`, with `V` the polygon defect and
`N = f₀ + f₄`. By the library route: the two stress sums over facets
(`two_mul_finsum_toricG2_facets` and `_polar`), the coupling identity
(`two_mul_natCard_flag_vertex_facet_eq`) and the factor of two at `P` and at `polar P`. -/
theorem two_mul_polygonDefect_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 * ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
          ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) =
      2 * (fl[P, 1, 5] : ℤ) - 8 * ((f[P, 1] : ℤ) + f[P, 5]) + 36 -
        2 * ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π -
        2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hd : finrank ℝ (vectorSpan ℝ P) = 5 := by
    have h := congrArg AffineSubspace.direction hfull
    rw [direction_affineSpan, AffineSubspace.direction_top] at h
    rw [h, finrank_top, h5]
  have h0 := hc.core_zero hP hfull
  have hQ := hP.polytopeSet_polar h0
  have hdQ : finrank ℝ (vectorSpan ℝ (polar P)) = 5 := by
    rw [vectorSpan_eq_top_of_core hP.core_polar, finrank_top, Subspace.dual_finrank_eq, h5]
  have h1 := hc.two_mul_finsum_toricG2_facets hP hfull h5
  have h2 := hc.two_mul_finsum_toricG2_facets_polar hP hfull h5
  have hI := hc.two_mul_natCard_flag_vertex_facet_eq hP hfull h5
  have hF := hc.finsum_eq_two_mul_finsum_pairLift hP (k := 5) (by norm_num) hd.ge toricG2
    toricG2_neg
  have hF' := (centralAt_polar hc).finsum_eq_two_mul_finsum_pairLift hQ (k := 5) (by norm_num)
    hdQ.ge toricG2 toricG2_neg
  linarith

/-- **Global count (iv)**: `V = 3 T - 2 (U + U°)`, with `T = f₁ + f₃ - 3N + 6` and `U`, `U°` the
`pairCharge` sums over the antipodal facet pairs of `P` and of `polar P`. From the exact slack
(`PolytopeSet.three_mul_excess_slack`, `PolytopeSet.excess_sub_add_twelve_eq`, both at the core
point `0`) and `flag_charge_eq_two_mul`. -/
theorem polygonDefect_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
          ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) =
      3 * ((f[P, 2] : ℤ) + f[P, 4] - 3 * ((f[P, 1] : ℤ) + f[P, 5]) + 6) -
        2 * (∑ᶠ π : AntipodalPairs P 5, pairCharge π +
          ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ (0 : E) + t • x ∈ P := by
    simpa using hc.core_zero hP hfull
  have hS := hP.three_mul_excess_slack h5 h0
  have hE := hP.excess_sub_add_twelve_eq h5 h0
  obtain ⟨h1, h2⟩ := hc.flag_charge_eq_two_mul hP hfull h5
  linarith

end CentralAt

end KalaiD5
