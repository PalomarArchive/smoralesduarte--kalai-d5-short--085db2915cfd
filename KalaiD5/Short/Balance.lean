module

public import KalaiD5.Counting.PairSums
public import KalaiD5.Counting.StressGap
public import KalaiD5.Rigidity.NegativeSector

@[expose] public section

/-!
# The balance identities

Blueprint node `eq:balance`; manuscript `kalai_d5_reduced.tex` L116–L129.

For a centred centrally symmetric full-dimensional five-polytope `P`, an antipodal apex choice `α`
and `a = dim S⁻(B_P)` (`finrank ℝ (negStressSpace (twoSkeleton P α))`), all in `ℤ` and with halves
cleared (`f_k` the number of faces of rank `k + 1`, `f₀₄`, `f₀₃` flag counts, `N = f₀ + f₄`,
`D(P) = twoFaceExcess P`, `G` the sum of `pairLift toricG2` over the antipodal facet pairs of `P`,
`G°` the same over those of `polar P`):

* `CentralAt.two_mul_finrank_negStressSpace_eq`: `2a = f₁ + D(P) - 5 f₀ + 10` (i);
* `CentralAt.two_mul_finsum_pairLift_toricG2_eq_flags`: `2G = 2 f₀₃ - 3 f₀₄ - 6 f₃ + 10 f₄` (iii);
* `CentralAt.four_mul_finrank_negStressSpace_sub_eq`: `4a - 2G = f₀₄ - 4N + 8` (iv);
* `CentralAt.four_mul_finrank_negStressSpace_polar_sub_eq`: `4a° - 2G° = f₀₄ - 4N + 8`, with `P`'s own
  `f₀₄` and `N`, where `a°` is the same dimension for `polar P`.

Part (ii), `f₀₂ = f₀₃ - f₀₄ + 2 f₁`, is the library's `PolytopeSet.natCard_flag_zero_three_eq`.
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

/-- **Balance (i)**: `2a = f₁ + D(P) - 5 f₀ + 10`, where `a = dim S⁻(B_P)` for an antipodal apex
choice, `f₀`, `f₁` the numbers of faces of rank `1`, `2` and `D(P)` the two-face excess. -/
theorem two_mul_finrank_negStressSpace_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) {α : ApexChoice P} (hα : α.IsAntipodal) :
    2 * (finrank ℝ (negStressSpace (twoSkeleton P α)) : ℤ) =
      (f[P, 2] : ℤ) + twoFaceExcess P - 5 * f[P, 1] + 10 := by
  have hd : finrank ℝ (vectorSpan ℝ P) = 5 := by
    have h := congrArg AffineSubspace.direction hfull
    rw [direction_affineSpan, AffineSubspace.direction_top] at h
    rw [h, finrank_top, h5]
  have hτ := hP.toricTau_eq_two_mul_finrank_negStressSpace hc hd hα
  have hch : (((5 : ℕ) + 1).choose 2 : ℤ) = 15 := by decide
  rw [← hτ, toricTau, toricG2_eq_twoFaceExcess, hd, hch, ← hP.natCard_rank_eq_one]
  push_cast
  ring

/-- **Balance (iii)**: `2G = 2 f₀₃ - 3 f₀₄ - 6 f₃ + 10 f₄`, where `G` is the sum of
`pairLift toricG2` over the antipodal facet pairs of `P`. -/
theorem two_mul_finsum_pairLift_toricG2_eq_flags (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 * ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π =
      2 * (fl[P, 1, 4] : ℤ) - 3 * fl[P, 1, 5] - 6 * f[P, 4] + 10 * f[P, 5] := by
  have hd : finrank ℝ (vectorSpan ℝ P) = 5 := by
    have h := congrArg AffineSubspace.direction hfull
    rw [direction_affineSpan, AffineSubspace.direction_top] at h
    rw [h, finrank_top, h5]
  rw [← hc.finsum_eq_two_mul_finsum_pairLift hP (by norm_num) hd.ge,
    hP.finsum_toricG2_facets hd]

/-- **Balance (iv)**: `4a - 2G = f₀₄ - 4 (f₀ + f₄) + 8`. -/
theorem four_mul_finrank_negStressSpace_sub_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) {α : ApexChoice P} (hα : α.IsAntipodal) :
    4 * (finrank ℝ (negStressSpace (twoSkeleton P α)) : ℤ) -
        2 * ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π =
      (fl[P, 1, 5] : ℤ) - 4 * ((f[P, 1] : ℤ) + f[P, 5]) + 8 := by
  have hd : finrank ℝ (vectorSpan ℝ P) = 5 := by
    have h := congrArg AffineSubspace.direction hfull
    rw [direction_affineSpan, AffineSubspace.direction_top] at h
    rw [h, finrank_top, h5]
  have hτ := hP.toricTau_eq_two_mul_finrank_negStressSpace hc hd hα
  have hS := hc.two_mul_finsum_toricG2_facets hP hfull h5
  have hI := hc.two_mul_natCard_flag_vertex_facet_eq hP hfull h5
  have hF := hc.finsum_eq_two_mul_finsum_pairLift hP (k := 5) (by norm_num) hd.ge toricG2
    toricG2_neg
  linarith

/-- **Balance (iv), polar form**: `4a° - 2G° = f₀₄ - 4 (f₀ + f₄) + 8`, where `a°` and `G°` are the
quantities `a`, `G` of `polar P`, and `f₀₄`, `f₀`, `f₄` are those of `P`. -/
theorem four_mul_finrank_negStressSpace_polar_sub_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) {β : ApexChoice (polar P)}
    (hβ : β.IsAntipodal) :
    4 * (finrank ℝ (negStressSpace (twoSkeleton (polar P) β)) : ℤ) -
        2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π =
      (fl[P, 1, 5] : ℤ) - 4 * ((f[P, 1] : ℤ) + f[P, 5]) + 8 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have h0 := hc.core_zero hP hfull
  have hQ := hP.polytopeSet_polar h0
  have hdQ : finrank ℝ (vectorSpan ℝ (polar P)) = 5 := by
    rw [vectorSpan_eq_top_of_core hP.core_polar, finrank_top, Subspace.dual_finrank_eq, h5]
  have hτ := hQ.toricTau_eq_two_mul_finrank_negStressSpace (centralAt_polar hc) hdQ hβ
  have hS := hc.two_mul_finsum_toricG2_facets_polar hP hfull h5
  have hI := hc.two_mul_natCard_flag_vertex_facet_eq hP hfull h5
  have hF := (centralAt_polar hc).finsum_eq_two_mul_finsum_pairLift hQ (k := 5) (by norm_num)
    hdQ.ge toricG2 toricG2_neg
  linarith

end CentralAt

end KalaiD5
