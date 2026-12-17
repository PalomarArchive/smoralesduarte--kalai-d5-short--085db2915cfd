module

public import KalaiD5.Counting.DegreeBounds
public import KalaiD5.Counting.BoundaryBalancePolar
public import KalaiD5.Counting.RidgeMoments
public import KalaiD5.Geometry.VertexStar
public import KalaiD5.LocalGeometry.IncidenceLabels

@[expose] public section

/-!
# Pairwise disjoint nonsimple facets give `z ≥ u`

Blueprint node `lem:local-disjoint` (b), (c); manuscript L62 and L74–L77. Let `X` be a polytope of
dimension `4` (no dimension five, no central symmetry). For a facet `R` (a face of rank `4`) write
`ε_R = 2 (f₂(R) - 4) - (f₀(R) - 4)`, which equals `2 f₁(R) - 3 f₀(R)` (`ridgeMoment_eq_of_finrank_eq_three`).
* `PolytopeSet.natCard_edges_mem_add_one_le_of_rank_eq_four`: for a facet `R` and a vertex `x ∈ R`,
  `deg_R(x) + 1 ≤ deg_X(x)`. The edges of `R` at `x` are the edges of `X` at `x` inside `R`
  (`isEdge_face_iff`); the neighbours of `x` do not all lie in `R`, since `x` and its neighbours
  affinely span `aff X` (`affineSpan_insert_setOf_isEdge`) while `dim R = 3 < 4`.
* `PolytopeSet.charge_le_flagDefect_of_disjoint`: if any two distinct facets with `ε > 0` are
  disjoint, then `u ≤ z`. Indeed `3 u - z = ∑_R ε_R` (`finsum_ridgeMoment_ridges`), each `ε_R` is the
  sum over the vertices `x` of `R` of `deg_R(x) - 3` (`finsum_natCard_edges_mem_sub_three_eq`), and
  exchanging the sums each vertex lies in at most one facet with `ε > 0` and contributes at most
  `α_x = deg_X(x) - 4` there, by the first result. Then `∑ α_x = 2 u` (`sum_degreeExcess`).
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- **Degree drop in a facet** (`lem:local-disjoint` (b)): a vertex `x` of a four-polytope `X`
lying in a facet `R` is in strictly fewer edges of `R` than of `X`: `deg_R(x) ≤ deg_X(x) - 1`. -/
theorem natCard_edges_mem_add_one_le_of_rank_eq_four (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {R : Face X} (hR : R.rank = 4) {x : E}
    (hx : x ∈ extremePoints ℝ X) (hxR : x ∈ (R : Set E)) :
    Nat.card {K : Face (R : Set E) // K.rank = 2 ∧ x ∈ (K : Set E)} + 1 ≤
      Nat.card {K : Face X // K.rank = 2 ∧ x ∈ (K : Set E)} := by
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hxR' : x ∈ extremePoints ℝ (R : Set E) := R.isFaceOf.extremePoints_eq ▸ ⟨hxR, hx⟩
  rw [hRp.natCard_edges_mem_eq_ncard_isEdge hxR', hX.natCard_edges_mem_eq_ncard_isEdge hx]
  have hN : {u | IsEdge (R : Set E) x u} = {u | IsEdge X x u ∧ u ∈ (R : Set E)} := by
    ext u
    refine ⟨fun h ↦ ⟨(isEdge_face_iff R hxR h.mem_and_mem.2).1 h, h.mem_and_mem.2⟩,
      fun ⟨h, hu⟩ ↦ (isEdge_face_iff R hxR hu).2 h⟩
  rw [hN]
  have hfin : {u | IsEdge X x u}.Finite :=
    hX.extremePoints_finite.subset fun u hu ↦ hu.mem_extremePoints_right
  have hsub : {u | IsEdge X x u ∧ u ∈ (R : Set E)} ⊆ {u | IsEdge X x u} := fun u hu ↦ hu.1
  have hne : {u | IsEdge X x u ∧ u ∈ (R : Set E)} ≠ {u | IsEdge X x u} := by
    intro heq
    have h1 : affineSpan ℝ (insert x {u | IsEdge X x u ∧ u ∈ (R : Set E)}) =
        affineSpan ℝ (R : Set E) := R.isFaceOf.affineSpan_insert_setOf_isEdge hX hx hxR
    rw [heq, hX.affineSpan_insert_setOf_isEdge hx] at h1
    have h2 := R.rank_eq_finrank_vectorSpan_add_one ⟨x, hxR⟩
    have h5 : vectorSpan ℝ X = vectorSpan ℝ (R : Set E) := by
      rw [← direction_affineSpan, h1, direction_affineSpan]
    rw [← h5] at h2
    omega
  exact Set.ncard_lt_ncard (lt_of_le_of_ne hsub hne) hfin

/-- The facet excess `ε_R` of a face `R` of `X`, as in `finsum_ridgeMoment_ridges`. -/
private noncomputable abbrev eps (R : Face X) : ℤ :=
  2 * ((Nat.card {L : Face (R : Set E) // L.rank = 3} : ℤ) - 4) -
    (((extremePoints ℝ (R : Set E)).ncard : ℤ) - 4)

/-- The contribution `deg_R(x) - 3` of a vertex `x` to `ε_R`, zero if `x ∉ R`. -/
private noncomputable def contrib (R : Face X) (x : E) : ℤ :=
  open Classical in
  if x ∈ (R : Set E) then
    (Nat.card {K : Face (R : Set E) // K.rank = 2 ∧ x ∈ (K : Set E)} : ℤ) - 3 else 0

/-- For a facet `R` of a four-polytope, `ε_R` is the sum of the contributions of the vertices of
`X` (`lem:local-disjoint` (a)). -/
private theorem eps_eq_sum_contrib (hX : PolytopeSet X) {R : Face X} (hR : R.rank = 4) :
    eps R = ∑ x ∈ hX.extremePoints_finite.toFinset, contrib R x := by
  classical
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have h3 : finrank ℝ (vectorSpan ℝ (R : Set E)) = 3 := by
    have := R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR
    exact this
  rw [eps, ← hRp.finsum_natCard_edges_mem_sub_three_eq h3,
    finsum_mem_eq_finite_toFinset_sum _ hRp.extremePoints_finite]
  simp only [contrib]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  rw [Set.Finite.mem_toFinset, Finset.mem_filter, Set.Finite.mem_toFinset,
    show extremePoints ℝ (R : Set E) = (R : Set E) ∩ extremePoints ℝ X from
      R.isFaceOf.extremePoints_eq, Set.mem_inter_iff, and_comm]

/-- **`z ≥ u` for pairwise disjoint nonsimple facets** (`lem:local-disjoint` (c)): if any two
distinct facets `R, R'` of a four-polytope `X` with `ε_R > 0` and `ε_{R'} > 0` are disjoint, then
`u ≤ z`, i.e. `charge X ≤ flagDefect X`. -/
theorem charge_le_flagDefect_of_disjoint (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hdisj : ∀ R R' : Face X, R.rank = 4 → R'.rank = 4 → R ≠ R' →
      0 < 2 * ((Nat.card {L : Face (R : Set E) // L.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ (R : Set E)).ncard : ℤ) - 4) →
      0 < 2 * ((Nat.card {L : Face (R' : Set E) // L.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ (R' : Set E)).ncard : ℤ) - 4) →
      Disjoint (R : Set E) (R' : Set E)) :
    charge X ≤ flagDefect X := by
  classical
  have hfinF := hX.finite_face
  have : Finite {R : Face X // R.rank = 4} := Set.toFinite _
  have := Fintype.ofFinite {R : Face X // R.rank = 4}
  set V := hX.extremePoints_finite.toFinset with hV
  -- the contribution of `x` to the facet `R`, kept only when `ε_R > 0`
  let h : {R : Face X // R.rank = 4} → E → ℤ := fun R x ↦ if 0 < eps R.1 then contrib R.1 x else 0
  have hnn : ∀ R : {R : Face X // R.rank = 4}, 0 ≤ eps R.1 := fun R ↦
    (R.1.isFaceOf.polytopeSet hX).ridgeMoment_nonneg_of_finrank_eq_three
      (R.1.finrank_vectorSpan_of_rank_eq_add_one (k := 3) R.2)
  have hrow : ∀ R : {R : Face X // R.rank = 4}, eps R.1 = ∑ x ∈ V, h R x := fun R ↦ by
    by_cases hp : 0 < eps R.1
    · simp only [h, hp, ↓reduceIte]
      exact eps_eq_sum_contrib hX R.2
    · simp only [h, hp, ↓reduceIte, Finset.sum_const_zero]
      exact le_antisymm (not_lt.1 hp) (hnn R)
  have hsum : 3 * charge X - flagDefect X = ∑ x ∈ V, ∑ R : {R : Face X // R.rank = 4}, h R x := by
    rw [← hX.finsum_ridgeMoment_ridges h4, finsum_eq_sum_of_fintype]
    exact (Finset.sum_congr rfl fun R _ ↦ hrow R).trans Finset.sum_comm
  have hbound : ∀ x ∈ V, ∑ R : {R : Face X // R.rank = 4}, h R x ≤ degreeExcess X x := by
    intro x hxV
    have hx : x ∈ extremePoints ℝ X := by rwa [hV, Set.Finite.mem_toFinset] at hxV
    have hα := hX.degreeExcess_nonneg h4 hx
    -- a facet with `ε > 0` not containing `x` contributes nothing
    have hout : ∀ R : {R : Face X // R.rank = 4}, x ∉ (R.1 : Set E) → h R x = 0 := fun R hxR ↦ by
      simp only [h, contrib, hxR, ↓reduceIte, ite_self]
    by_cases hex : ∃ R : {R : Face X // R.rank = 4}, 0 < eps R.1 ∧ x ∈ (R.1 : Set E)
    · obtain ⟨R0, hR0, hxR0⟩ := hex
      rw [Finset.sum_eq_single R0]
      · have hb := hX.natCard_edges_mem_add_one_le_of_rank_eq_four h4 R0.2 hx hxR0
        simp only [h, contrib, hR0, hxR0, ↓reduceIte, degreeExcess]
        omega
      · intro R _ hne
        by_cases hxR : x ∈ (R.1 : Set E)
        · by_cases hp : 0 < eps R.1
          · exact absurd (hdisj R.1 R0.1 R.2 R0.2 (fun e ↦ hne (Subtype.ext e)) hp hR0
              |>.le_bot ⟨hxR, hxR0⟩) (by simp)
          · simp only [h, hp, ↓reduceIte]
        · exact hout R hxR
      · simp
    · refine le_of_eq_of_le (Finset.sum_eq_zero fun R _ ↦ ?_) hα
      by_cases hxR : x ∈ (R.1 : Set E)
      · by_cases hp : 0 < eps R.1
        · exact absurd ⟨R, hp, hxR⟩ hex
        · simp only [h, hp, ↓reduceIte]
      · exact hout R hxR
  have := Finset.sum_le_sum hbound
  rw [hX.sum_degreeExcess h4, ← hsum] at this
  linarith

end PolytopeSet

end KalaiD5
