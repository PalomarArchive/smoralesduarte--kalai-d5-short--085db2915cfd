module

public import KalaiD5.Counting.PairSums

@[expose] public section

/-!
# The ridge count (iii)

Blueprint node `eq:ridge-count`; manuscript `kalai_d5_reduced.tex` L105–L111.

For a centred centrally symmetric full-dimensional five-polytope `P` with polar `Q = polar P`, let
`U` and `U°` be the sums of `pairCharge` over the antipodal facet pairs of `P` and of `Q`, and `G`,
`G°` the sums of `pairLift toricG2 toricG2_neg` over the same pairs. With `f_k` the number of faces
of rank `k + 1` and `f04` the number of flags (vertex, facet), all in `ℤ`:

* `CentralAt.four_mul_finsum_pairCharge_polar_eq`: `4 U° = 6 f_3 - f04 - 10 f_4 + 2 G`;
* `CentralAt.four_mul_finsum_pairCharge_eq`: `4 U = 6 f_1 - f04 - 10 f_0 + 2 G°`.

Parts (i) and (ii) of the node are the library's `CentralAt.flag_charge_eq_two_mul` and
`CentralAt.finsum_pairLift_flagDefect(_polar)`. Both identities follow by `linarith` from
`CentralAt.finsum_pairLift_toricG2(_polar)`, `two_mul_finsum_pairLift_vertexSurplus(_polar)` and
`two_mul_finsum_pairLift_facetSurplus(_polar)`, without identifying `polar (polar P)` with `P`.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

namespace CentralAt

/-- **The ridge count (iii)**: `4 U° = 6 f_3 - f_{04} - 10 f_4 + 2 G`, where `U°` is the
`pairCharge` sum over the antipodal facet pairs of `polar P`, `G` the `toricG2` sum over those of
`P`, `f_3`, `f_4` the numbers of faces of rank `4`, `5` and `f_{04}` the number of flags
(vertex, facet) of `P`. -/
theorem four_mul_finsum_pairCharge_polar_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    4 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π =
      6 * (Nat.card {K : Face P // K.rank = 4} : ℤ) -
        (Nat.card {p : Face P × Face P // p.1.rank = 1 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2} : ℤ) -
        10 * (Nat.card {K : Face P // K.rank = 5} : ℤ) +
        2 * ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π := by
  have hG := hc.finsum_pairLift_toricG2 hP hfull h5
  have hB := hc.two_mul_finsum_pairLift_vertexSurplus hP hfull h5
  have hE := hc.two_mul_finsum_pairLift_facetSurplus hP hfull h5
  linarith

/-- **The dual ridge count (iii)**: `4 U = 6 f_1 - f_{04} - 10 f_0 + 2 G°`, where `U` is the
`pairCharge` sum over the antipodal facet pairs of `P`, `G°` the `toricG2` sum over those of
`polar P`, `f_0`, `f_1` the numbers of faces of rank `1`, `2` and `f_{04}` the number of flags
(vertex, facet) of `P`. -/
theorem four_mul_finsum_pairCharge_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    4 * ∑ᶠ π : AntipodalPairs P 5, pairCharge π =
      6 * (Nat.card {K : Face P // K.rank = 2} : ℤ) -
        (Nat.card {p : Face P × Face P // p.1.rank = 1 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2} : ℤ) -
        10 * (Nat.card {K : Face P // K.rank = 1} : ℤ) +
        2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π := by
  have hG := hc.finsum_pairLift_toricG2_polar hP hfull h5
  have hB := hc.two_mul_finsum_pairLift_vertexSurplus_polar hP hfull h5
  have hE := hc.two_mul_finsum_pairLift_facetSurplus_polar hP hfull h5
  linarith

end CentralAt

end KalaiD5
