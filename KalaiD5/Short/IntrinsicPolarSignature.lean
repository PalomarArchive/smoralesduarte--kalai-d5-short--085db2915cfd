module

public import KalaiD5.Short.IntrinsicPolar
public import KalaiD5.Geometry.CombFlagPairs
public import KalaiD5.Geometry.PolarFlags
public import KalaiD5.Counting.LocalSignature
public import KalaiD5.Counting.LowDimEuler

@[expose] public section

/-!
# The signature of an intrinsic polar in dimension four

Blueprint node `lib:intrinsic-polar-signature`.
Manuscript `kalai_d5_reduced.tex` L58–L60 and L66–L68.

For `X` a polytope and `Y` an intrinsic polar of `X` (`IsIntrinsicPolar X Y`), the flag pairs of
`Y` of ranks `(a, b)` are as many as the flag pairs of `X` of ranks `(b', a')`, where
`a + a' = b + b' = dim X + 1` (`IsIntrinsicPolar.natCard_flag_pair_eq`; this is
`natCard_flag_pair_polar` for the polar of `Y` together with
`CombEquiv.natCard_flag_pair_eq`). When `dim X = 4`, then also `dim Y = 4`, the face numbers of `Y`
are those of `X` reversed, and Euler's relation `PolytopeSet.euler_four` gives, in `ℤ`:

* `vertexSurplus Y = facetSurplus X`, `facetSurplus Y = vertexSurplus X`;
* `charge Y = charge X + vertexSurplus X - facetSurplus X` (`u° - u = f₀ - f₃`, L68);
* `flagDefect Y = flagDefect X + 3 (vertexSurplus X - facetSurplus X)`;
* `toricG2 Y = toricG2 X` (`g° = g`, L58, L66);
* `twoFaceExcess Y = flagDefect X` (`D(F°) = f₀₃ - 4 f₀ - u = z(F)`, L60).

Everything here is general: no reference to dimension five.
-/

open Set Module

namespace KalaiD5

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
  {X : Set E} {Y : Set V}

namespace IsIntrinsicPolar

/-- **Flag pairs of an intrinsic polar reverse.** For `a + a' = b + b' = dim X + 1`, the flag pairs
`G₁ ≤ G₂` of `Y` of ranks `(a, b)` are as many as the flag pairs of `X` of ranks `(b', a')`. -/
theorem natCard_flag_pair_eq (hX : PolytopeSet X) (h : IsIntrinsicPolar X Y) {a b a' b' : ℕ}
    (ha : a + a' = finrank ℝ (vectorSpan ℝ X) + 1) (hb : b + b' = finrank ℝ (vectorSpan ℝ X) + 1) :
    Nat.card {p : Face Y × Face Y // p.1.rank = a ∧ p.2.rank = b ∧ p.1 ≤ p.2} =
      Nat.card {p : Face X × Face X // p.1.rank = b' ∧ p.2.rank = a' ∧ p.1 ≤ p.2} := by
  have := h.finiteDimensional
  have hn := (h.finrank_eq hX).1
  have h1 := natCard_flag_pair_polar h.polytopeSet h.core (a := b') (b := a') (a' := b) (b' := a)
    (by omega) (by omega)
  rw [h.combEquiv_polar.natCard_flag_pair_eq hX (h.polytopeSet.polytopeSet_polar h.core) b' a']
  exact h1.symm

/-- The number of faces of rank `1` of a polytope is its number of extreme points. -/
private theorem natCard_rank_one_cast (hX : PolytopeSet X) :
    (Nat.card {K : Face X // K.rank = 1} : ℤ) = (extremePoints ℝ X).ncard := by
  exact_mod_cast hX.natCard_rank_eq_one

/-- The face numbers of `Y` in terms of those of `X`, for `dim X = 4`, in `ℤ`. -/
private theorem natCard_rank_cast (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h : IsIntrinsicPolar X Y) {j k : ℕ} (hjk : j + k = 5) :
    (Nat.card {H : Face Y // H.rank = k} : ℤ) = Nat.card {G : Face X // G.rank = j} := by
  exact_mod_cast h.natCard_rank_eq hX (by omega)

/-- **`v(X°) = e(X)`** for a four-dimensional `X` (L68): the vertices of `Y` correspond to the
facets of `X`. -/
theorem vertexSurplus_eq (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h : IsIntrinsicPolar X Y) : vertexSurplus Y = facetSurplus X := by
  have := natCard_rank_cast hX h4 h (j := 4) (k := 1) rfl
  rw [vertexSurplus, facetSurplus, ← natCard_rank_one_cast h.polytopeSet, this]

/-- **`e(X°) = v(X)`** for a four-dimensional `X`: the facets of `Y` correspond to the vertices of
`X`. -/
theorem facetSurplus_eq (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h : IsIntrinsicPolar X Y) : facetSurplus Y = vertexSurplus X := by
  have := natCard_rank_cast hX h4 h (j := 1) (k := 4) rfl
  rw [vertexSurplus, facetSurplus, ← natCard_rank_one_cast hX, this]

/-- **`u° = u + f₀ - f₃`** for a four-dimensional `X` (L68), i.e.
`charge Y = charge X + v(X) - e(X)`. Euler's relation `f₀ - f₁ + f₂ - f₃ = 0` is used. -/
theorem charge_eq (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h : IsIntrinsicPolar X Y) : charge Y = charge X + vertexSurplus X - facetSurplus X := by
  have h3 := natCard_rank_cast hX h4 h (j := 2) (k := 3) rfl
  have h2 := natCard_rank_cast hX h4 h (j := 3) (k := 2) rfl
  have h1 := natCard_rank_cast hX h4 h (j := 4) (k := 1) rfl
  have he := hX.euler_four h4
  have hv := natCard_rank_one_cast hX
  have hvY := natCard_rank_one_cast h.polytopeSet
  rw [charge, charge, vertexSurplus, facetSurplus, ← hvY, ← hv, h2, h1]
  linarith

/-- **`z(X°) = z(X) + 3 (v(X) - e(X))`** for a four-dimensional `X`. -/
theorem flagDefect_eq (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h : IsIntrinsicPolar X Y) :
    flagDefect Y = flagDefect X + 3 * (vertexSurplus X - facetSurplus X) := by
  have h2 := natCard_rank_cast hX h4 h (j := 3) (k := 2) rfl
  have h1 := natCard_rank_cast hX h4 h (j := 4) (k := 1) rfl
  have hf := h.natCard_flag_pair_eq hX (a := 1) (b := 4) (a' := 4) (b' := 1) (by omega)
    (by omega)
  have he := hX.euler_four h4
  have hv := natCard_rank_one_cast hX
  have hvY := natCard_rank_one_cast h.polytopeSet
  rw [flagDefect, flagDefect, vertexSurplus, facetSurplus, ← hvY, ← hv, hf, h2, h1]
  linarith

/-- **`g° = g`** for a four-dimensional `X` (L58, L66): the toric `g₂` of an intrinsic polar
equals that of `X`. -/
theorem toricG2_eq (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h : IsIntrinsicPolar X Y) : toricG2 Y = toricG2 X := by
  have h4Y := (h.finrank_eq hX).2.trans h4
  rw [h.polytopeSet.toricG2_eq_of_finrank_eq_four h4Y, hX.toricG2_eq_of_finrank_eq_four h4,
    h.vertexSurplus_eq hX h4, h.facetSurplus_eq hX h4, h.charge_eq hX h4, h.flagDefect_eq hX h4]
  ring

/-- **`D(X°) = z(X) = f₀₃ - 4 f₀ - u`** for a four-dimensional `X` (L60): the two-face excess of
an intrinsic polar is the flag defect of `X`. -/
theorem twoFaceExcess_eq_flagDefect (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h : IsIntrinsicPolar X Y) : twoFaceExcess Y = flagDefect X := by
  have h4Y := (h.finrank_eq hX).2.trans h4
  rw [h.polytopeSet.twoFaceExcess_eq_of_finrank_eq_four h4Y, h.vertexSurplus_eq hX h4,
    h.facetSurplus_eq hX h4, h.flagDefect_eq hX h4]
  ring

end IsIntrinsicPolar

end KalaiD5
