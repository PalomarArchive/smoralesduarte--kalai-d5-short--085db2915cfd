module

public import KalaiD5.Counting.FinsumTwoPositive
public import KalaiD5.Counting.PairSums
public import KalaiD5.Rigidity.FacetStress

@[expose] public section

/-!
# Antipodal stresses: `a ≥ g(F)` and `a ≥ min(2, G)`

Blueprint node `lem:antipodal-stress` (a), (c); manuscript `kalai_d5_reduced.tex` L115–L122.

For a centred centrally symmetric full-dimensional five-polytope `P`, an antipodal apex choice `α`
of `P`, put `a = dim S⁻(Γ_α(P))` (`finrank ℝ (negStressSpace (twoSkeleton P α))`, as an integer) and
`G = ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π`, the sum of the toric `g₂` over the
antipodal facet pairs. All comparisons are in `ℤ`.

* `CentralAt.toricG2_le_finrank_negStressSpace` (a): `g(F) ≤ a` for every facet `F`;
* `CentralAt.min_two_le_finrank_negStressSpace` (c): `min 2 G ≤ a`;
* `CentralAt.min_two_le_finrank_negStressSpace_polar`: (c) for `polar P`.

Part (b), `g(F) + g(F') ≤ a` for facets `F' ∉ {F, -F}`, is the library theorem
`PolytopeSet.toricG2_add_toricG2_le` (and `PolytopeSet.finrank_stressSpace_add_finrank_stressSpace_le`
for the stress spaces themselves). Proof of (c): the terms of `G` are `≥ 0`; if `G ≥ 1` some pair has
a positive term and (a) gives `a ≥ 1`; for `G ≥ 2`, either a term is `≥ 2` and (a) applies, or all
terms are `≤ 1` and two distinct pairs have term `1` (`exists_ne_eq_one_of_two_le_finsum`), whose
representatives are as in (b).
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

namespace CentralAt

/-- A full-dimensional polytope in a five-dimensional space has dimension `5`, and `0` is a core
point of it when it is centred at `0`. -/
private theorem finrank_vectorSpan_eq_five (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) : finrank ℝ (vectorSpan ℝ P) = 5 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  rw [vectorSpan_eq_top_of_core (hc.core_zero hP hfull), finrank_top, h5]

/-- A face of rank `5` of a five-dimensional polytope has a four-dimensional vector span. -/
private theorem finrank_vectorSpan_facet (F : Face P) (hF : F.rank = 5) :
    finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := by
  have hne : (F : Set E).Nonempty :=
    nonempty_iff_ne_empty.2 fun h0 ↦ by
      have := (Face.rank_eq_zero_iff F).2 h0
      omega
  have := Face.rank_eq_finrank_vectorSpan_add_one F hne
  omega

/-- **Lemma (antipodal stresses), (a)**: for a polytope `P` of dimension five, centred at `0`, an
antipodal apex choice `α` and a facet `F` (a face of rank `5`), `g(F) ≤ a`, where
`a = dim S⁻(Γ_α(P))`. -/
theorem toricG2_le_finrank_negStressSpace (hc : CentralAt 0 P) (hP : PolytopeSet P)
    (hfull : FullDim P) (h5 : finrank ℝ E = 5) {α : ApexChoice P} (hα : α.IsAntipodal)
    (F : Face P) (hF : F.rank = 5) :
    toricG2 (F : Set E) ≤ (finrank ℝ (negStressSpace (twoSkeleton P α)) : ℤ) := by
  have hd := hc.finrank_vectorSpan_eq_five hP hfull h5
  have hFP : (F : Set E) ≠ P := F.coe_ne_of_rank_eq_finrank (by omega) (by omega)
  have h1 := (F.isFaceOf.polytopeSet hP).toricG2_le_finrank_stressSpace (α.restrict F)
  have h2 := hP.finrank_stressSpace_le_finrank_negStressSpace hc (by omega) hα F hFP
  have h2' : (finrank ℝ (stressSpace (twoSkeleton (F : Set E) (α.restrict F))) : ℤ) ≤
      (finrank ℝ (negStressSpace (twoSkeleton P α)) : ℤ) := by exact_mod_cast h2
  exact h1.trans h2'

/-- **Lemma (antipodal stresses), (c)**: for a polytope `P` of dimension five, centred at `0`, and an
antipodal apex choice `α`, `min 2 G ≤ a`, where `G` is the sum of `g` over the antipodal facet pairs
and `a = dim S⁻(Γ_α(P))`. -/
theorem min_two_le_finrank_negStressSpace (hc : CentralAt 0 P) (hP : PolytopeSet P)
    (hfull : FullDim P) (h5 : finrank ℝ E = 5) {α : ApexChoice P} (hα : α.IsAntipodal) :
    min 2 (∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π) ≤
      (finrank ℝ (negStressSpace (twoSkeleton P α)) : ℤ) := by
  classical
  have hd := hc.finrank_vectorSpan_eq_five hP hfull h5
  have := hP.finite_face
  have : Finite (AntipodalPairs P 5) := Quotient.finite _
  set a : ℤ := (finrank ℝ (negStressSpace (twoSkeleton P α)) : ℤ) with ha
  set f : AntipodalPairs P 5 → ℤ := pairLift toricG2 toricG2_neg with hf
  -- the value at a pair is the value at its representative
  have hrep : ∀ π : AntipodalPairs P 5,
      f π = toricG2 ((Quotient.out π : {F : Face P // F.rank = 5}).1 : Set E) := fun π ↦ by
    conv_lhs => rw [← Quotient.out_eq π]
    rfl
  have hle : ∀ π, f π ≤ a := fun π ↦ by
    rw [hrep]
    exact hc.toricG2_le_finrank_negStressSpace hP hfull h5 hα _ (Quotient.out π).2
  have hnn : ∀ π, 0 ≤ f π := fun π ↦ by
    rw [hrep]
    have hF := (Quotient.out π : {F : Face P // F.rank = 5}).2
    exact ((Quotient.out π : {F : Face P // F.rank = 5}).1.isFaceOf.polytopeSet hP).toricG2_nonneg
      (by
        have := finrank_vectorSpan_facet (Quotient.out π : {F : Face P // F.rank = 5}).1 hF
        exact this.symm ▸ (by norm_num : 3 ≤ 4))
  have hG0 : 0 ≤ ∑ᶠ π, f π := finsum_nonneg hnn
  by_cases h1 : ∑ᶠ π, f π ≤ 1
  · -- `min 2 G = G ≤ 1`
    rw [min_eq_right (by omega)]
    by_cases hpos : ∃ π, 1 ≤ f π
    · obtain ⟨π, hπ⟩ := hpos
      have := hle π
      omega
    · push Not at hpos
      have : ∑ᶠ π, f π = 0 := by
        have h0 : f = fun _ ↦ 0 := funext fun π ↦ by have := hnn π; have := hpos π; omega
        rw [h0, finsum_zero]
      omega
  · have h2 : 2 ≤ ∑ᶠ π, f π := by omega
    rw [min_eq_left h2]
    by_cases hbig : ∃ π, 2 ≤ f π
    · obtain ⟨π, hπ⟩ := hbig
      have := hle π
      omega
    · push Not at hbig
      obtain ⟨π, π', hne, hπ, hπ'⟩ := exists_ne_eq_one_of_two_le_finsum f hnn
        (fun π ↦ by have := hbig π; omega) h2
      have hpair : ∀ r : (antipodalSetoid P 5).r (Quotient.out π) (Quotient.out π'), π = π' :=
        fun r ↦ (Quotient.out_eq π).symm.trans ((Quotient.sound r).trans (Quotient.out_eq π'))
      have hF'F : (((Quotient.out π' : {F : Face P // F.rank = 5}).1 : Face P) : Set E) ≠
          (((Quotient.out π : {F : Face P // F.rank = 5}).1 : Face P) : Set E) :=
        fun h ↦ hne (hpair (Or.inl h))
      have hF'nF : (((Quotient.out π' : {F : Face P // F.rank = 5}).1 : Face P) : Set E) ≠
          -(((Quotient.out π : {F : Face P // F.rank = 5}).1 : Face P) : Set E) :=
        fun h ↦ hne (hpair (Or.inr h))
      have hsum := hP.toricG2_add_toricG2_le hc (by omega) (by omega) hα
        (F := (Quotient.out π : {F : Face P // F.rank = 5}).1)
        (G := (Quotient.out π' : {F : Face P // F.rank = 5}).1)
        (by have := (Quotient.out π : {F : Face P // F.rank = 5}).2; omega)
        (by have := (Quotient.out π' : {F : Face P // F.rank = 5}).2; omega) hF'F hF'nF
      rw [hrep π] at hπ
      rw [hrep π'] at hπ'
      omega

/-- **Lemma (antipodal stresses), (c), polar form**: `min 2 G° ≤ a°`, where `G°` is the sum of `g`
over the antipodal facet pairs of `polar P` and `a° = dim S⁻(Γ_β(polar P))` for an antipodal apex
choice `β` of `polar P`. Obtained from (c) at the centred five-polytope `polar P` of the dual
space. -/
theorem min_two_le_finrank_negStressSpace_polar (hc : CentralAt 0 P) (hP : PolytopeSet P)
    (hfull : FullDim P) (h5 : finrank ℝ E = 5) {β : ApexChoice (polar P)} (hβ : β.IsAntipodal) :
    min 2 (∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π) ≤
      (finrank ℝ (negStressSpace (twoSkeleton (polar P) β)) : ℤ) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have h0 := hc.core_zero hP hfull
  exact (centralAt_polar hc).min_two_le_finrank_negStressSpace (hP.polytopeSet_polar h0)
    hP.fullDim_polar (by rw [Subspace.dual_finrank_eq, h5]) hβ

end CentralAt

end KalaiD5
