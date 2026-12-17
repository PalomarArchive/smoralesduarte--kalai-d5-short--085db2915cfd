module

public import KalaiD5.Geometry.PolarFaceEquiv
public import KalaiD5.Hanner.Polar
public import KalaiD5.Counting.LowDimEuler

@[expose] public section

/-!
# Public helpers for the standing hypotheses (P)

Blueprint nodes `def:notation` and `lem:euler-five` (Lean plan); manuscript `kalai_d5_reduced.tex`
L40–L43.

Throughout, `E` is a real vector space and `P : Set E` satisfies the standing hypotheses (P):
`PolytopeSet P`, `FullDim P`, `CentralAt 0 P`, `finrank ℝ E = 5`. This file collects, as public
lemmas, the small facts that were private or inlined in several files of `KalaiD5/Short/`:

* `FullDim.finrank_vectorSpan`, `FullDim.finrank_vectorSpan_eq_five`: `dim P = 5`;
* `Face.rank_mk_self`: the rank of the top face;
* `finsum_const_eq_natCard_mul`, `PolytopeSet.finsum_rank_const`: the `finsum` of a constant over a
  rank class;
* `CentralAt.polar_standing`: `polar P ⊆ Module.Dual ℝ E` again satisfies (P);
* `CentralAt.not_hanner_polar`, `CentralAt.natCard_rank_polar_eq`, `CentralAt.faceCount_polar_eq`:
  non-Hanner, face numbers and `s(·)` pass to the polar.

No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- A full-dimensional `P` has `finrank (vectorSpan P) = finrank E`. -/
theorem FullDim.finrank_vectorSpan (hfull : FullDim P) :
    finrank ℝ (vectorSpan ℝ P) = finrank ℝ E := by
  rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top]

/-- A full-dimensional `P` in a space of dimension `5` has `finrank (vectorSpan P) = 5`. -/
theorem FullDim.finrank_vectorSpan_eq_five (hfull : FullDim P) (h5 : finrank ℝ E = 5) :
    finrank ℝ (vectorSpan ℝ P) = 5 :=
  hfull.finrank_vectorSpan.trans h5

/-- The top face `P` of a nonempty polytope `P` has rank `dim P + 1`. -/
theorem Face.rank_mk_self (hP : PolytopeSet P) (hne : P.Nonempty) :
    (⟨P, IsFaceOf.self hP.convex⟩ : Face P).rank = finrank ℝ (vectorSpan ℝ P) + 1 :=
  Face.rank_eq_finrank_vectorSpan_add_one _ hne

/-- A constant summed over a finite type is the cardinality times the constant, in `ℤ`. -/
theorem finsum_const_eq_natCard_mul {α : Type*} [Finite α] (c : ℤ) :
    ∑ᶠ _ : α, c = (Nat.card α : ℤ) * c := by
  have := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    nsmul_eq_mul]

/-- A constant summed over the faces of rank `k` of a polytope is `f[P, k]` times the constant. -/
theorem PolytopeSet.finsum_rank_const (hP : PolytopeSet P) (k : ℕ) (c : ℤ) :
    ∑ᶠ _ : {K : Face P // K.rank = k}, c = (Nat.card {K : Face P // K.rank = k} : ℤ) * c := by
  have := hP.finite_face
  exact finsum_const_eq_natCard_mul c

/-- **Polar package**: if `P` satisfies the standing hypotheses (P), then `polar P` in
`Module.Dual ℝ E` is a full-dimensional polytope centred at `0` in a five-dimensional space. -/
theorem CentralAt.polar_standing (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) :
    PolytopeSet (polar P) ∧ FullDim (polar P) ∧ CentralAt 0 (polar P) ∧
      finrank ℝ (Module.Dual ℝ E) = 5 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  exact ⟨hP.polytopeSet_polar (hc.core_zero hP hfull), hP.fullDim_polar, centralAt_polar hc,
    (Subspace.dual_finrank_eq (K := ℝ) (V := E)).trans h5⟩

/-- The polar of a non-Hanner polytope satisfying (P) is not Hanner. -/
theorem CentralAt.not_hanner_polar (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hH : ¬ Hanner P) : ¬ Hanner (polar P) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have h0 : (0 : E) ∈ P := hc.center_mem hP.convex hfull.nonempty
  exact fun h ↦ hH ((hanner_polar_iff hP h0).1 h)

/-- Face numbers of the polar: `f[P°, k] = f[P, j]` when `j + k = 6`. -/
theorem CentralAt.natCard_rank_polar_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) {j k : ℕ} (hjk : j + k = 6) :
    Nat.card {K : Face (polar P) // K.rank = k} = Nat.card {K : Face P // K.rank = j} := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  exact natCard_rank_polar hP (hc.core_zero hP hfull) (by omega)

/-- `s(P°) = s(P)` for `P` satisfying the centring and full-dimensionality hypotheses. -/
theorem CentralAt.faceCount_polar_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) : faceCount (polar P) = faceCount P := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  exact _root_.KalaiD5.faceCount_polar_eq hP (hc.core_zero hP hfull)

end KalaiD5
