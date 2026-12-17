module

public import KalaiD5.Counting.RidgeMoments
public import KalaiD5.Counting.Antipodes

@[expose] public section

/-!
# A positive ridge moment forces a positive charge; negation invariance of the ridge moment

Blueprint node `lem:ridge-excess` (Lean plan, general part); manuscript `kalai_d5_reduced.tex`
L112–L113.

For a set `Y` write `ε(Y) = 2 (f[Y, 3] - 4) - (#V(Y) - 4)`, the summand of
`PolytopeSet.finsum_ridgeMoment_ridges` (for a three-polytope `Y` it is `2 f_1(Y) - 3 f_0(Y)`).

* `PolytopeSet.charge_pos_of_ridgeMoment_pos`: if a four-polytope `X` has a ridge `R` with
  `0 < ε(R)`, then `0 < charge X`. The single term `ε(R)` is at most `∑_R ε_R = 3 u - z`, and
  `z ≥ 0`.
* `ridgeMoment_neg_eq`: `ε(-Y) = ε(Y)`, as `charge_neg`.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- **A nonsimple ridge makes the four-polytope nonsimple.** If a four-polytope `X` has a ridge `R`
(a face of rank `4`) with `0 < ε(R)`, where `ε` is the ridge moment of
`PolytopeSet.finsum_ridgeMoment_ridges`, then `0 < charge X`. Indeed `ε(R) ≤ ∑_R' ε(R') = 3 u - z`
(all terms are nonnegative) and `z ≥ 0`, so `3 u ≥ 1`. -/
theorem charge_pos_of_ridgeMoment_pos (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (R : Face X) (hR : R.rank = 4)
    (hε : 0 < 2 * ((Nat.card {L : Face (R : Set E) // L.rank = 3} : ℤ) - 4) -
      (((extremePoints ℝ (R : Set E)).ncard : ℤ) - 4)) :
    0 < charge X := by
  have hfin := hX.finite_face
  have hsum := hX.finsum_ridgeMoment_ridges h4
  have hnn : ∀ R' : {R : Face X // R.rank = 4},
      0 ≤ 2 * ((Nat.card {L : Face ((R' : Face X) : Set E) // L.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ ((R' : Face X) : Set E)).ncard : ℤ) - 4) := fun R' ↦
    (R'.1.isFaceOf.polytopeSet hX).ridgeMoment_nonneg_of_finrank_eq_three
      (R'.1.finrank_vectorSpan_of_rank_eq_add_one (k := 3) R'.2)
  have hle := single_le_finsum (⟨R, hR⟩ : {R : Face X // R.rank = 4}) (Set.toFinite _) hnn
  have hz := hX.flagDefect_nonneg h4
  dsimp only at hle
  omega

end PolytopeSet

/-- The ridge moment is invariant under negation: `ε(-Y) = ε(Y)`. -/
theorem ridgeMoment_neg_eq (Y : Set E) :
    2 * ((Nat.card {L : Face (-Y) // L.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ (-Y)).ncard : ℤ) - 4) =
      2 * ((Nat.card {L : Face Y // L.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ Y).ncard : ℤ) - 4) := by
  rw [natCard_rank_neg, extremePoints_neg, Set.ncard_neg]

end KalaiD5
