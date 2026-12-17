module

public import KalaiD5.Short.Basic
public import KalaiD5.Counting.Antipodes

@[expose] public section

/-!
# Euler's relation for five-polytopes, in the form used downstream

Blueprint node `lem:euler-five`; manuscript `kalai_d5_reduced.tex` L40–L43.

With `f_i = f[P, i + 1]` the number of faces of rank `i + 1`, `E = f_1 + f_3` (edges plus
3-faces, not the number of edges) and `N = f_0 + f_4`, all identities in `ℤ`:

* `PolytopeSet.natCard_rank_three_eq`: `f_2 = E - N + 2` (from `PolytopeSet.euler_five`);
* `PolytopeSet.faceCount_eq_two_mul_add_three`: `s(P) = 2 E + 3`, where `E = f[P,2] + f[P,4]`
  (the faces of ranks `2` and `4`, i.e. `f_1 + f_3`);
* `PolytopeSet.faceCount_le_243_iff`: `s(P) ≤ 243 ↔ E ≤ 120`;
* `CentralAt.even_natCard_rank_two_add_rank_four`: `E = f_1 + f_3` is even.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

namespace PolytopeSet

/-- `f_2 = E - N + 2`, i.e. `f[P,3] = (f[P,2] + f[P,4]) - (f[P,1] + f[P,5]) + 2`. -/
theorem natCard_rank_three_eq (hP : PolytopeSet P) (h : finrank ℝ (vectorSpan ℝ P) = 5) :
    (Nat.card {K : Face P // K.rank = 3} : ℤ) =
      ((Nat.card {K : Face P // K.rank = 2} : ℤ) + Nat.card {K : Face P // K.rank = 4}) -
        ((Nat.card {K : Face P // K.rank = 1} : ℤ) + Nat.card {K : Face P // K.rank = 5}) + 2 := by
  have := hP.euler_five h
  generalize (Nat.card {K : Face P // K.rank = 1} : ℤ) = a at *
  generalize (Nat.card {K : Face P // K.rank = 2} : ℤ) = b at *
  generalize (Nat.card {K : Face P // K.rank = 3} : ℤ) = c at *
  generalize (Nat.card {K : Face P // K.rank = 4} : ℤ) = d at *
  generalize (Nat.card {K : Face P // K.rank = 5} : ℤ) = e at *
  linarith

/-- `s(P) = 2 E + 3`, where `E = f[P,2] + f[P,4] = f₁ + f₃`
(edges plus 3-faces). -/
theorem faceCount_eq_two_mul_add_three (hP : PolytopeSet P)
    (h : finrank ℝ (vectorSpan ℝ P) = 5) :
    (faceCount P : ℤ) =
      2 * ((Nat.card {K : Face P // K.rank = 2} : ℤ) + Nat.card {K : Face P // K.rank = 4}) + 3 := by
  have h1 := hP.faceCount_eq_of_finrank_eq_five h
  have h2 := hP.natCard_rank_three_eq h
  generalize (faceCount P : ℤ) = s at *
  generalize (Nat.card {K : Face P // K.rank = 1} : ℤ) = a at *
  generalize (Nat.card {K : Face P // K.rank = 2} : ℤ) = b at *
  generalize (Nat.card {K : Face P // K.rank = 3} : ℤ) = c at *
  generalize (Nat.card {K : Face P // K.rank = 4} : ℤ) = d at *
  generalize (Nat.card {K : Face P // K.rank = 5} : ℤ) = e at *
  linarith

/-- `s(P) ≤ 243 ↔ E ≤ 120`. -/
theorem faceCount_le_243_iff (hP : PolytopeSet P) (h : finrank ℝ (vectorSpan ℝ P) = 5) :
    faceCount P ≤ 243 ↔
      (Nat.card {K : Face P // K.rank = 2} : ℤ) + Nat.card {K : Face P // K.rank = 4} ≤ 120 := by
  have h1 := hP.faceCount_eq_two_mul_add_three h
  generalize (Nat.card {K : Face P // K.rank = 2} : ℤ) = b at *
  generalize (Nat.card {K : Face P // K.rank = 4} : ℤ) = d at *
  omega

end PolytopeSet

/-- `E = f[P,2] + f[P,4] = f₁ + f₃` (edges plus 3-faces) of a polytope satisfying (P) is even. -/
theorem CentralAt.even_natCard_rank_two_add_rank_four (_hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    Even (Nat.card {K : Face P // K.rank = 2} + Nat.card {K : Face P // K.rank = 4}) := by
  have h := hfull.finrank_vectorSpan_eq_five h5
  exact (hc.even_natCard_rank (k := 2) (by omega) (by omega)).add
    (hc.even_natCard_rank (k := 4) (by omega) (by omega))

end KalaiD5
