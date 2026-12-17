module

public import KalaiD5.Geometry.CombType
public import KalaiD5.Counting.LocalSignature

@[expose] public section

/-!
# Combinatorial equivalence preserves flag-pair counts and the local quantities

Blueprint node `lib:local-polar`: the counts `z`, `κ`, `v`, `e` of a polytope depend only on its
combinatorial type.

An order isomorphism `e : Face X ≃o Face Y` between the face posets of polytopes preserves rank
(`Face.rank_orderIso_apply`) and the order, hence maps pairs `G₁ ≤ G₂` of ranks `(a, b)` bijectively
to such pairs of `Y` (`CombEquiv.natCard_flag_pair_eq`). The flag defect `z`, the vertex surplus
`v`, the facet surplus `e` and the charge `κ` are integer combinations of rank counts and flag-pair
counts (the number of extreme points being the number of faces of rank `1`,
`PolytopeSet.natCard_rank_eq_one`), so they agree on combinatorially equivalent polytopes.

No finite-dimensionality is assumed: only `PolytopeSet X` and `PolytopeSet Y` are used (through
`Face.rank_orderIso_apply`). Everything here is general; no reference to dimension five.
-/

open Set Module

namespace KalaiD5

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {X : Set E} {Y : Set F}

/-- Combinatorially equivalent polytopes have the same number of flags `G₁ ≤ G₂` of ranks
`(a, b)`: pairs are transported along the order isomorphism of the face posets, which preserves
ranks. -/
theorem CombEquiv.natCard_flag_pair_eq (hX : PolytopeSet X) (hY : PolytopeSet Y)
    (h : CombEquiv X Y) (a b : ℕ) :
    Nat.card {p : Face X × Face X // p.1.rank = a ∧ p.2.rank = b ∧ p.1 ≤ p.2} =
      Nat.card {p : Face Y × Face Y // p.1.rank = a ∧ p.2.rank = b ∧ p.1 ≤ p.2} := by
  obtain ⟨e⟩ := h
  refine Nat.card_congr ((e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun p ↦ ?_)
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, OrderIso.coe_toEquiv,
    Face.rank_orderIso_apply hX hY e, e.le_iff_le]

/-- Combinatorially equivalent polytopes have the same number of extreme points. -/
private theorem CombEquiv.ncard_extremePoints_eq (hX : PolytopeSet X) (hY : PolytopeSet Y)
    (h : CombEquiv X Y) : (extremePoints ℝ X).ncard = (extremePoints ℝ Y).ncard := by
  rw [← hX.natCard_rank_eq_one, ← hY.natCard_rank_eq_one]
  exact h.natCard_rank_eq hX hY 1

/-- Combinatorially equivalent polytopes have the same flag defect `z`. -/
theorem CombEquiv.flagDefect_eq (hX : PolytopeSet X) (hY : PolytopeSet Y) (h : CombEquiv X Y) :
    flagDefect X = flagDefect Y := by
  rw [flagDefect, flagDefect, h.natCard_flag_pair_eq hX hY 1 4, h.ncard_extremePoints_eq hX hY,
    h.natCard_rank_eq hX hY 2]

/-- Combinatorially equivalent polytopes have the same vertex surplus `v`. -/
theorem CombEquiv.vertexSurplus_eq (hX : PolytopeSet X) (hY : PolytopeSet Y)
    (h : CombEquiv X Y) : vertexSurplus X = vertexSurplus Y := by
  rw [vertexSurplus, vertexSurplus, h.ncard_extremePoints_eq hX hY]

/-- Combinatorially equivalent polytopes have the same facet surplus `e`. -/
theorem CombEquiv.facetSurplus_eq (hX : PolytopeSet X) (hY : PolytopeSet Y)
    (h : CombEquiv X Y) : facetSurplus X = facetSurplus Y := by
  rw [facetSurplus, facetSurplus, h.natCard_rank_eq hX hY 4]

/-- Combinatorially equivalent polytopes have the same charge `κ`. -/
theorem CombEquiv.charge_eq (hX : PolytopeSet X) (hY : PolytopeSet Y) (h : CombEquiv X Y) :
    charge X = charge Y := by
  rw [charge, charge, h.natCard_rank_eq hX hY 2, h.ncard_extremePoints_eq hX hY]

end KalaiD5
