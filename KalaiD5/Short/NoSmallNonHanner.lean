module

public import KalaiD5.Short.Basic
public import KalaiD5.Short.EulerFive
public import KalaiD5.Short.SmallEighteen
public import KalaiD5.Short.AssemblyEighteen
public import KalaiD5.Short.AssemblyTwenty

@[expose] public section

/-!
# No small non-Hanner polytope

Blueprint node `lem:no-small-non-hanner`; manuscript `kalai_d5_reduced.tex` L340–L375.

Let `E` be a real vector space with `finrank ℝ E = 5` and `P ⊆ E` a full-dimensional polytope
centred at `0` that is not Hanner. Write `f[P, k]` for the number of faces of rank `k`.

* `CentralAt.two_hundred_forty_three_lt_faceCount`: `243 < s(P)`;
* `CentralAt.two_hundred_forty_seven_le_faceCount`: equivalently, `247 ≤ s(P)`, since `s(P) - 3`
  is twice the even number `f₁ + f₃` (`PolytopeSet.faceCount_eq_two_mul_add_three`,
  `CentralAt.even_natCard_rank_two_add_rank_four`).

For the first, assume `s(P) ≤ 243`. Then `polar P` satisfies the same hypotheses and exchanges
`f₀` and `f₄`. By `CentralAt.min_ncard_extremePoints_natCard_facets_eq`, `min (f₀, f₄) ∈ {18, 20}`.
An `18` is excluded by `CentralAt.ncard_extremePoints_ne_eighteen` at `P` or at `polar P`; a `20`
by `CentralAt.ncard_extremePoints_ne_twenty` at whichever of `P`, `polar P` has `f₀ ≤ f₄`. No new
definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- `f[X, k]` is the number of faces of rank `k` of `X`. -/
local notation "f[" X "," k "]" => Nat.card {K : Face X // Face.rank K = k}

namespace CentralAt

/-- **No small non-Hanner polytope** (`lem:no-small-non-hanner`). A full-dimensional polytope `P`
centred at `0` in a real vector space of dimension five that is not Hanner has `243 < s(P)`.

Otherwise `P` and `polar P` both satisfy (H) (`polar_standing`, `not_hanner_polar`,
`faceCount_polar_eq`), with `f₀(polar P) = f₄(P)` and `f₄(polar P) = f₀(P)`
(`natCard_rank_polar_eq`). `min (f₀, f₄) ∈ {18, 20}` (`min_ncard_extremePoints_natCard_facets_eq`);
`18` contradicts `ncard_extremePoints_ne_eighteen` at `P` or `polar P`, and `20` contradicts
`ncard_extremePoints_ne_twenty` at `P` if `f₀ ≤ f₄` and at `polar P` otherwise. -/
theorem two_hundred_forty_three_lt_faceCount (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) : 243 < faceCount P := by
  by_contra h
  have h243 : faceCount P ≤ 243 := by omega
  obtain ⟨hQ, hfullQ, hcQ, h5Q⟩ := hc.polar_standing hP hfull h5
  have hnHQ := hc.not_hanner_polar hP hfull h5 hnH
  have h243Q : faceCount (polar P) ≤ 243 := by rw [hc.faceCount_polar_eq hP hfull h5]; exact h243
  have hvQ : (extremePoints ℝ (polar P)).ncard = f[P, 5] := by
    rw [← hQ.natCard_rank_eq_one, hc.natCard_rank_polar_eq hP hfull h5 (j := 5) (k := 1) rfl]
  have hfQ : f[polar P, 5] = (extremePoints ℝ P).ncard := by
    rw [hc.natCard_rank_polar_eq hP hfull h5 (j := 1) (k := 5) rfl, hP.natCard_rank_eq_one]
  have h18 := hc.ncard_extremePoints_ne_eighteen hP hfull h5 hnH h243
  have h18Q := hcQ.ncard_extremePoints_ne_eighteen hQ hfullQ h5Q hnHQ h243Q
  have hmin := hc.min_ncard_extremePoints_natCard_facets_eq hP hfull h5 hnH h243
  by_cases hle : (extremePoints ℝ P).ncard ≤ f[P, 5]
  · have h20 := hc.ncard_extremePoints_ne_twenty hP hfull h5 hnH h243 hle
    rw [Nat.min_eq_left hle] at hmin
    omega
  · have hleQ : (extremePoints ℝ (polar P)).ncard ≤ f[polar P, 5] := by
      rw [hvQ, hfQ]; omega
    have h20Q := hcQ.ncard_extremePoints_ne_twenty hQ hfullQ h5Q hnHQ h243Q hleQ
    rw [Nat.min_eq_right (by omega)] at hmin
    rw [hvQ] at h18Q h20Q
    omega

/-- **No small non-Hanner polytope, parity form** (the "equivalently" clause of
`lem:no-small-non-hanner`). Under the hypotheses of `two_hundred_forty_three_lt_faceCount`,
`247 ≤ s(P)`: indeed `s(P) = 2 (f₁ + f₃) + 3` (`PolytopeSet.faceCount_eq_two_mul_add_three`) with
`f₁ + f₃` even (`even_natCard_rank_two_add_rank_four`), so `s(P) ≡ 3 mod 4`. -/
theorem two_hundred_forty_seven_le_faceCount (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) : 247 ≤ faceCount P := by
  have hlt := hc.two_hundred_forty_three_lt_faceCount hP hfull h5 hnH
  have hs := hP.faceCount_eq_two_mul_add_three (hfull.finrank_vectorSpan_eq_five h5)
  obtain ⟨m, hm⟩ := hc.even_natCard_rank_two_add_rank_four hP hfull h5
  generalize f[P, 2] = a at *
  generalize f[P, 4] = b at *
  generalize faceCount P = s at *
  omega

end CentralAt

end KalaiD5
