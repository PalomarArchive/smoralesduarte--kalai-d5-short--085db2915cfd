module

public import KalaiD5.Short.SquareCutEdges
public import KalaiD5.Counting.SimplexFaces

@[expose] public section

/-!
# The square-cut setting, Step 4: the facets through a vertex of the quadrilateral

Blueprint node `lem:square-cut` (Step 4); manuscript `kalai_d5_reduced.tex` L283–L288.

Setting helpers for the corner criteria of `KalaiD5/Short/SquareCutCorners.lean`: the hypotheses of
`PolytopeSet.squareCut_edge_cases_left` (the conjuncts of the conclusion of
`PolytopeSet.exists_squareCut_labels`), and two distinct edges `D ≠ D'` of the quadrilateral `C` at
a vertex `c` of `H`.

* `PolytopeSet.exists_twoFace_of_ncard_eq_four`: three vertices of a tetrahedral facet lie in a
  two-face.
* `PolytopeSet.ncard_facets_through_triple_eq_two`: exactly two facets contain them.
* `PolytopeSet.eq_or_eq_of_rank_eq_two_of_mem`: a three-face has exactly two edges at a vertex.
* `PolytopeSet.exists_mem_extremePoints_notMem`: distinct edges have a vertex not in the other.
* `PolytopeSet.squareCut_facet_cases_of_mem`: the list of facets through `c` (Steps 1, 2 and 4).
* `PolytopeSet.ncard_union_pair_eq_four`, `PolytopeSet.eq_of_extremePoints_eq_of_rank_eq`,
  `PolytopeSet.ne_of_extremePoints_ne`: small counting and extensionality helpers.

General four-polytope file: no dimension five, no central symmetry, no new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {H : Set E}

/-! ### Tetrahedral facets and facets through three vertices -/

/-- Three distinct vertices of a facet `G` with four vertices lie in a two-face `L ≤ G` of `H`:
`G` is a simplex (`exists_affineSimplex_of_ncard_extremePoints_eq`) and the face of the simplex on
the three indices is a face of rank three. -/
theorem exists_twoFace_of_ncard_eq_four (hH : PolytopeSet H) {G : Face H} (hG4 : G.rank = 4)
    (hcard : (extremePoints ℝ (G : Set E)).ncard = 4) {x y z : E}
    (hx : x ∈ extremePoints ℝ (G : Set E)) (hy : y ∈ extremePoints ℝ (G : Set E))
    (hz : z ∈ extremePoints ℝ (G : Set E)) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ L : Face H, L.rank = 3 ∧ L ≤ G ∧ x ∈ (L : Set E) ∧ y ∈ (L : Set E) ∧ z ∈ (L : Set E) := by
  classical
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hH
  have hdim : finrank ℝ (vectorSpan ℝ (G : Set E)) = 3 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one G (k := 3) hG4
  obtain ⟨s, hrange, hs⟩ :=
    hGp.exists_affineSimplex_of_ncard_extremePoints_eq (by rw [hcard, hdim])
  obtain ⟨e, he, -⟩ := exists_orderIso_finset_closedInterior s
  rw [← hrange] at hx hy hz
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨k, rfl⟩ := hz
  have hij : i ≠ j := fun h ↦ hxy (by rw [h])
  have hik : i ≠ k := fun h ↦ hxz (by rw [h])
  have hjk : j ≠ k := fun h ↦ hyz (by rw [h])
  set K := e.symm ({i, j, k} : Finset _) with hK
  have hKe : e K = {i, j, k} := by simp [hK]
  have hmem : ∀ m, s.points m ∈ (K : Set E) ↔ m ∈ ({i, j, k} : Finset _) := fun m ↦ by
    rw [← (he K).2 m, hKe]
  have hrk : K.rank = 3 := by
    rw [(he K).1, hKe]
    simp [Finset.card_insert_of_notMem, hij, hik, hjk]
  have hKG : IsFaceOf (K : Set E) (G : Set E) :=
    (fun (c : Set E) (h : IsFaceOf c s.closedInterior) ↦ Eq.mp (congrArg (IsFaceOf c) hs) h) _
      K.isFaceOf
  refine ⟨Face.ofFace G ⟨K, hKG⟩, hrk, ?_, ?_, ?_, ?_⟩
  · exact hKG.isExtreme.subset
  · exact (hmem i).2 (by simp)
  · exact (hmem j).2 (by simp)
  · exact (hmem k).2 (by simp)

/-- A vertex of a face `G` of `H` is a vertex of `H` lying in `G`. -/
private theorem mem_extremePoints_iff_face {G : Face H} {x : E} :
    x ∈ extremePoints ℝ (G : Set E) ↔ x ∈ (G : Set E) ∧ x ∈ extremePoints ℝ H := by
  have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ H :=
    G.isFaceOf.extremePoints_eq
  rw [h]
  rfl

/-- **Exactly two facets through three vertices of a tetrahedral facet** (`lem:square-cut`,
Step 4): if a facet `G` of the four-polytope `H` has four vertices and `x, y, z` are three of them,
exactly two facets of `H` contain `x, y, z`. They contain the two-face `L ≤ G` through `x, y, z`
(`Face.coe_subset_of_three_vertices_mem`), and exactly two faces of rank `4` lie above `L`
(`Face.ncard_covers_eq_two_of_rank_add_two`). -/
theorem ncard_facets_through_triple_eq_two (hH : PolytopeSet H)
    (h4 : finrank ℝ (vectorSpan ℝ H) = 4) {G : Face H} (hG4 : G.rank = 4)
    (hcard : (extremePoints ℝ (G : Set E)).ncard = 4) {x y z : E}
    (hx : x ∈ extremePoints ℝ (G : Set E)) (hy : y ∈ extremePoints ℝ (G : Set E))
    (hz : z ∈ extremePoints ℝ (G : Set E)) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    {G' : Face H | G'.rank = 4 ∧ x ∈ (G' : Set E) ∧ y ∈ (G' : Set E) ∧ z ∈ (G' : Set E)}.ncard
      = 2 := by
  obtain ⟨L, hL3, -, hxL, hyL, hzL⟩ := exists_twoFace_of_ncard_eq_four hH hG4 hcard hx hy hz hxy
    hxz hyz
  have hxH : x ∈ extremePoints ℝ H := (mem_extremePoints_iff_face.1 hx).2
  have hyH : y ∈ extremePoints ℝ H := (mem_extremePoints_iff_face.1 hy).2
  have hzH : z ∈ extremePoints ℝ H := (mem_extremePoints_iff_face.1 hz).2
  have htoprk : (⟨H, IsFaceOf.self hH.convex⟩ : Face H).rank = 5 := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one _ ⟨x, hxH.1⟩]
    change finrank ℝ (vectorSpan ℝ H) + 1 = 5
    omega
  have h𝔽 : {G : Face H | L < G ∧ G.rank = L.rank + 1}.ncard = 2 :=
    Face.ncard_covers_eq_two_of_rank_add_two hH L (by rw [hL3, htoprk])
  convert h𝔽 using 2
  ext G'
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hG'4, hxG', hyG', hzG'⟩
    have hLG : (L : Set E) ⊆ G' :=
      Face.coe_subset_of_three_vertices_mem hH L hL3 hxH hyH hzH hxy hxz hyz hxL hyL hzL
        G'.isFaceOf hxG' hyG' hzG'
    exact ⟨lt_of_le_of_ne hLG fun h ↦ by have := congrArg Face.rank h; omega, by omega⟩
  · rintro ⟨hLG, hrk⟩
    exact ⟨by omega, hLG.le hxL, hLG.le hyL, hLG.le hzL⟩

/-! ### The edges of a three-face at a vertex -/

/-- A three-face `C` has exactly two edges at a vertex `c`: if `D ≠ D'` are edges of `C` through
`c`, every edge `E'` of `C` through `c` is `D` or `D'`
(`Face.ncard_Ioo_eq_two` for `{c} < C`, ranks `1` and `3`). -/
theorem eq_or_eq_of_rank_eq_two_of_mem (hH : PolytopeSet H) {C D D' E' : Face H}
    (hC3 : C.rank = 3) (hD2 : D.rank = 2) (hD'2 : D'.rank = 2) (hE2 : E'.rank = 2)
    (hDC : D ≤ C) (hD'C : D' ≤ C) (hE'C : E' ≤ C) (hDD' : D ≠ D') {c : E}
    (hc : c ∈ extremePoints ℝ H) (hcD : c ∈ (D : Set E)) (hcD' : c ∈ (D' : Set E))
    (hcE : c ∈ (E' : Set E)) : E' = D ∨ E' = D' := by
  set V : Face H := Face.ofExtremePoint hc with hVdef
  have hV1 : V.rank = 1 := Face.rank_ofExtremePoint hc
  have hVle : ∀ {K : Face H}, c ∈ (K : Set E) → V ≤ K := fun {K} hK ↦
    (Face.ofExtremePoint_le_iff hc K).2 hK
  have hVC : V ≤ C := hVle (hDC hcD)
  obtain ⟨hIoo, -⟩ := Face.ncard_Ioo_eq_two hH hVC (by omega)
  have hmem : ∀ {K : Face H}, K.rank = 2 → K ≤ C → c ∈ (K : Set E) → K ∈ Set.Ioo V C := by
    intro K hK2 hKC hcK
    refine ⟨lt_of_le_of_ne (hVle hcK) fun h ↦ ?_, lt_of_le_of_ne hKC fun h ↦ ?_⟩
    · have := congrArg Face.rank h; omega
    · have := congrArg Face.rank h; omega
  have hsub : ({D, D'} : Set (Face H)) ⊆ Set.Ioo V C := by
    intro K hK
    rcases hK with rfl | rfl
    · exact hmem hD2 hDC hcD
    · exact hmem hD'2 hD'C hcD'
  have hfin : (Set.Ioo V C).Finite := Set.finite_of_ncard_pos (by omega)
  have heq : ({D, D'} : Set (Face H)) = Set.Ioo V C :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hIoo, Set.ncard_pair hDD']) hfin
  have := hmem hE2 hE'C hcE
  rw [← heq] at this
  exact this

/-- Two distinct edges `D ≠ D'` have vertices `d ∈ V(D)` outside `V(D')`: otherwise `V(D) ⊆ V(D')`
and equal ranks give `D = D'` (`PolytopeSet.eq_of_extremePoints_subset_of_rank_eq`). -/
theorem exists_mem_extremePoints_notMem (hH : PolytopeSet H) {D D' : Face H}
    (hrk : D.rank = D'.rank) (hDD' : D ≠ D') :
    ∃ d ∈ extremePoints ℝ (D : Set E), d ∉ extremePoints ℝ (D' : Set E) := by
  by_contra h
  push Not at h
  exact hDD' (eq_of_extremePoints_subset_of_rank_eq hH hrk h)

/-! ### The facets through a vertex of the quadrilateral -/

section Setting

variable {C R₁ R₂ D D' : Face H} {a₁ a₂ w c : E}

/-- **The facets through a vertex `c` of `C`** (`lem:square-cut`, Steps 1, 2 and 4): in the setting
(SC), with `D ≠ D'` the two edges of `C` at `c`, a facet `G ∋ c` is `R₁`, `R₂`, or has one of the
vertex sets `T(D), T(D')`, `T^w(D), T^w(D')`, `W₁(D), W₁(D')`, `W₂(D), W₂(D')`, `B(c)`. A facet
meets `C` in a face through `c` (Steps 1–2), which is an edge (`D` or `D'`, by
`eq_or_eq_of_rank_eq_two_of_mem`) or the vertex `c`. -/
theorem squareCut_facet_cases_of_mem (hH : PolytopeSet H)
    (hC3 : C.rank = 3) (hR₁ : R₁.rank = 4) (hR₂ : R₂.rank = 4) (hCR₁ : C ≤ R₁)
    (hcov : ∀ R : Face H, R.rank = 4 → C ≤ R → R = R₁ ∨ R = R₂)
    (h12 : a₁ ≠ a₂) (ha₁C : a₁ ∉ (C : Set E)) (ha₂C : a₂ ∉ (C : Set E))
    (hV₁ : extremePoints ℝ (R₁ : Set E) = insert a₁ (extremePoints ℝ (C : Set E)))
    (hV₂ : extremePoints ℝ (R₂ : Set E) = insert a₂ (extremePoints ℝ (C : Set E)))
    (hwR₁ : w ∉ (R₁ : Set E)) (hwR₂ : w ∉ (R₂ : Set E))
    (hVH : extremePoints ℝ H = extremePoints ℝ (C : Set E) ∪ {a₁, a₂, w})
    (hD2 : D.rank = 2) (hD'2 : D'.rank = 2) (hDC : D ≤ C) (hD'C : D' ≤ C) (hDD' : D ≠ D')
    (hc : c ∈ extremePoints ℝ H) (hcD : c ∈ (D : Set E)) (hcD' : c ∈ (D' : Set E))
    {G : Face H} (hG4 : G.rank = 4) (hcG : c ∈ (G : Set E)) :
    G = R₁ ∨ G = R₂ ∨
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₁, a₂} ∨
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D' : Set E) ∪ {a₁, a₂} ∨
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w} ∨
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D' : Set E) ∪ {a₁, a₂, w} ∨
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₁, w} ∨
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D' : Set E) ∪ {a₁, w} ∨
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₂, w} ∨
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D' : Set E) ∪ {a₂, w} ∨
      extremePoints ℝ (G : Set E) = {c, a₁, a₂, w} := by
  by_cases hG₁ : G = R₁
  · exact Or.inl hG₁
  by_cases hG₂ : G = R₂
  · exact Or.inr (Or.inl hG₂)
  right; right
  have hcC : c ∈ (C : Set E) := hDC hcD
  -- a face `E'` of `C` through `c` given by `G ∩ C`
  have hedge : ∀ E' : Face H, (E' : Set E) = (G : Set E) ∩ C → E'.rank = 2 →
      E' = D ∨ E' = D' := fun E' hset hE2 ↦
    eq_or_eq_of_rank_eq_two_of_mem hH hC3 hD2 hD'2 hE2 hDC hD'C
      (fun x hx ↦ by have : x ∈ (E' : Set E) := hx; rw [hset] at this; exact this.2) hDD' hc
      hcD hcD' (by rw [hset]; exact ⟨hcG, hcC⟩)
  by_cases hwG : w ∈ (G : Set E)
  · obtain ⟨E', hset, hcases⟩ :=
      extremePoints_facet_eq_of_mem_of_squareCut hH hC3 hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂
        hVH hG4 hwG
    rcases hcases with ⟨hE2, h | h | h⟩ | ⟨hE1, h⟩
    · rcases hedge E' hset hE2 with rfl | rfl
      · iterate 4 right
        left; exact h
      · iterate 5 right
        left; exact h
    · rcases hedge E' hset hE2 with rfl | rfl
      · iterate 6 right
        left; exact h
      · iterate 7 right
        left; exact h
    · rcases hedge E' hset hE2 with rfl | rfl
      · iterate 2 right
        left; exact h
      · iterate 3 right
        left; exact h
    · -- a vertex: `V(E') = {c}`
      have hcE : c ∈ extremePoints ℝ (E' : Set E) := by
        refine mem_extremePoints_iff_face.2 ⟨?_, hc⟩
        rw [hset]; exact ⟨hcG, hcC⟩
      have hcard := ncard_extremePoints_eq_rank_of_rank_le_two hH E' (by omega)
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 (hcard.trans hE1)
      rw [ha] at hcE
      have hca : c = a := hcE
      subst hca
      rw [ha, Set.singleton_union] at h
      iterate 8 right
      exact h
  · obtain ⟨E', hE2, hset, h⟩ :=
      extremePoints_facet_eq_of_notMem_of_squareCut hH hC3 hR₁ hR₂ hcov h12 ha₁C ha₂C hV₁ hV₂ hVH
        hG4 hG₁ hG₂ hwG
    rcases hedge E' hset hE2 with rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

omit [AddCommGroup E] [Module ℝ E] in
/-- A two-element set together with two further distinct points has four elements. -/
theorem ncard_union_pair_eq_four {X : Set E} {p q : E} (hX : X.ncard = 2) (hfin : X.Finite)
    (hpq : p ≠ q) (hp : p ∉ X) (hq : q ∉ X) : (X ∪ {p, q}).ncard = 4 := by
  have hdisj : Disjoint X {p, q} := by
    refine Set.disjoint_left.2 fun y hy hyS ↦ ?_
    rcases hyS with rfl | hyS
    · exact hp hy
    · rw [Set.mem_singleton_iff] at hyS
      exact hq (hyS ▸ hy)
  rw [Set.ncard_union_eq hdisj hfin (Set.toFinite _), Set.ncard_pair hpq, hX]

/-- Two faces of the same rank of `H` with the same vertex set are equal. -/
theorem eq_of_extremePoints_eq_of_rank_eq (hH : PolytopeSet H) {G G' : Face H}
    (hrk : G.rank = G'.rank)
    (hV : extremePoints ℝ (G : Set E) = extremePoints ℝ (G' : Set E)) : G = G' :=
  eq_of_extremePoints_subset_of_rank_eq hH hrk hV.subset

/-- Faces with different vertex sets are different. -/
theorem ne_of_extremePoints_ne {G G' : Face H} {X Y : Set E}
    (hG : extremePoints ℝ (G : Set E) = X) (hG' : extremePoints ℝ (G' : Set E) = Y) (hXY : X ≠ Y) :
    G ≠ G' := fun h ↦
  hXY (hG.symm.trans ((congrArg (fun K : Face H ↦ extremePoints ℝ (K : Set E)) h).trans hG'))

end Setting

end PolytopeSet

end KalaiD5
