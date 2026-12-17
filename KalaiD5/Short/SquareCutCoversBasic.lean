module

public import KalaiD5.Short.SquareCutOpposite
public import KalaiD5.LocalGeometry.CoverMoment

@[expose] public section

/-!
# Counting pairs and the opposite edge of a quadrilateral

Blueprint node `lem:square-cut-covers`; manuscript `kalai_d5_reduced.tex` L290–L293.

Helpers for `KalaiD5/Short/SquareCutCovers.lean`, which imports this file.

* `PolytopeSet.two_mul_natCard_le_coverFacetPairs`: a family of unordered pairs of distinct facets of
  a polytope `H`, each covering `V(H)` and pairwise distinct as unordered pairs, gives twice as many
  ordered pairs in `coverFacetPairs H`.
* `PolytopeSet.exists_disjoint_edge_of_ncard_eq_four`: in a quadrilateral `C` every edge has an
  opposite edge, disjoint from it, with the two vertex sets covering `V(C)`.

General polytope file: no dimension five, no central symmetry, no new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {H : Set E}

/-- A vertex of a face `G` of `H` is a vertex of `H` lying in `G`. -/
private theorem mem_extremePoints_face_iff'' {G : Face H} {x : E} :
    x ∈ extremePoints ℝ (G : Set E) ↔ x ∈ (G : Set E) ∧ x ∈ extremePoints ℝ H := by
  have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ H :=
    G.isFaceOf.extremePoints_eq
  rw [h]
  rfl

/-! ### Counting pairs -/

/-- **From unordered pairs to ordered pairs**: a family `q : ι → Face H × Face H` of pairs of distinct
facets, each covering `V(H)`, such that equal or swapped pairs have equal indices, gives
`2 * |ι| ≤ coverFacetPairs H`: each index gives the two ordered pairs `q i` and its swap. -/
theorem two_mul_natCard_le_coverFacetPairs (hH : PolytopeSet H) {ι : Type*} [Finite ι]
    (q : ι → Face H × Face H) (hrk : ∀ i, (q i).1.rank = 4 ∧ (q i).2.rank = 4)
    (hcov : ∀ i, ∀ v ∈ extremePoints ℝ H, v ∈ ((q i).1 : Set E) ∨ v ∈ ((q i).2 : Set E))
    (hne : ∀ i, (q i).1 ≠ (q i).2)
    (hinj : ∀ i i', (q i = q i' ∨ ((q i).1 = (q i').2 ∧ (q i).2 = (q i').1)) → i = i') :
    2 * Nat.card ι ≤ coverFacetPairs H := by
  have := hH.finite_face
  let T : Type _ := {p : Face H × Face H // p.1.rank = 4 ∧ p.2.rank = 4 ∧
    ∀ w ∈ extremePoints ℝ H, w ∈ (p.1 : Set E) ∨ w ∈ (p.2 : Set E)}
  let f : ι × Bool → T := fun ib ↦
    ⟨cond ib.2 (q ib.1) ((q ib.1).2, (q ib.1).1), by
      obtain ⟨i, b⟩ := ib
      cases b
      · exact ⟨(hrk i).2, (hrk i).1, fun v hv ↦ (hcov i v hv).symm⟩
      · exact ⟨(hrk i).1, (hrk i).2, hcov i⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ h
    have h' : cond b (q i) ((q i).2, (q i).1) = cond b' (q i') ((q i').2, (q i').1) :=
      congrArg Subtype.val h
    cases b <;> cases b' <;> simp only [Bool.cond_true, Bool.cond_false, Prod.ext_iff] at h'
    · obtain ⟨h1, h2⟩ := h'
      have := hinj i i' (Or.inl (Prod.ext h2 h1))
      subst this
      rfl
    · obtain ⟨h1, h2⟩ := h'
      have := hinj i i' (Or.inr ⟨h2, h1⟩)
      subst this
      exact absurd h1.symm (hne i)
    · obtain ⟨h1, h2⟩ := h'
      have := hinj i i' (Or.inr ⟨h1, h2⟩)
      subst this
      exact absurd h1 (hne i)
    · obtain ⟨h1, h2⟩ := h'
      have := hinj i i' (Or.inl (Prod.ext h1 h2))
      subst this
      rfl
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
  rw [mul_comm]
  exact this

/-! ### The opposite edge of a quadrilateral -/

/-- The vertices of a face below `C` are vertices of `C`. -/
private theorem extremePoints_subset_of_le {K C : Face H} (h : K ≤ C) :
    extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ (C : Set E) := fun _ hx ↦
  mem_extremePoints_face_iff''.2 ⟨h (extremePoints_subset hx),
    (mem_extremePoints_face_iff''.1 hx).2⟩

/-- At most two edges of a three-face `C` pass through a vertex `c`: they lie strictly between
`{c}` and `C`, and there are exactly two such faces (`Face.ncard_Ioo_eq_two`). -/
private theorem ncard_edges_mem_le_two (hH : PolytopeSet H) {C : Face H} (hC3 : C.rank = 3)
    {c : E} (hc : c ∈ extremePoints ℝ H) (hcC : c ∈ (C : Set E)) :
    {K : Face H | K.rank = 2 ∧ K ≤ C ∧ c ∈ (K : Set E)}.ncard ≤ 2 := by
  have := hH.finite_face
  set V : Face H := Face.ofExtremePoint hc with hVdef
  have hV1 : V.rank = 1 := Face.rank_ofExtremePoint hc
  have hVC : V ≤ C := (Face.ofExtremePoint_le_iff hc C).2 hcC
  obtain ⟨hIoo, -⟩ := Face.ncard_Ioo_eq_two hH hVC (by omega)
  rw [← hIoo]
  refine Set.ncard_le_ncard (fun K hK ↦ ⟨lt_of_le_of_ne ((Face.ofExtremePoint_le_iff hc K).2 hK.2.2)
    fun h ↦ ?_, lt_of_le_of_ne hK.2.1 fun h ↦ ?_⟩) (Set.toFinite _)
  · have := congrArg Face.rank h
    have := hK.1
    omega
  · have := congrArg Face.rank h
    have := hK.1
    omega

/-- **The opposite edge**: in a quadrilateral `C` (a three-face with four vertices), every edge `e`
has an edge `e'` disjoint from it, and `V(e) ∪ V(e') = V(C)`. Of the four edges of `C`
(`ncard_edges_eq_four`), at most three pass through an endpoint of `e` (two through each endpoint,
one of them `e`, `ncard_edges_mem_le_two`), and a fourth edge `e'` misses both endpoints. -/
theorem exists_disjoint_edge_of_ncard_eq_four (hH : PolytopeSet H) {C e : Face H}
    (hC3 : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (he2 : e.rank = 2)
    (heC : e ≤ C) :
    ∃ e' : Face H, e'.rank = 2 ∧ e' ≤ C ∧ Disjoint (e : Set E) (e' : Set E) ∧
      extremePoints ℝ (e : Set E) ∪ extremePoints ℝ (e' : Set E) = extremePoints ℝ (C : Set E) := by
  classical
  have := hH.finite_face
  have hecard := (ncard_extremePoints_eq_rank_of_rank_le_two hH e (by omega)).trans he2
  obtain ⟨x, y, hxy, hxyV⟩ := Set.ncard_eq_two.1 hecard
  have hxV : x ∈ extremePoints ℝ (e : Set E) := hxyV ▸ by simp
  have hyV : y ∈ extremePoints ℝ (e : Set E) := hxyV ▸ by simp
  have hxe : x ∈ (e : Set E) := extremePoints_subset hxV
  have hye : y ∈ (e : Set E) := extremePoints_subset hyV
  have hSx := ncard_edges_mem_le_two hH hC3 (mem_extremePoints_face_iff''.1 hxV).2 (heC hxe)
  have hSy := ncard_edges_mem_le_two hH hC3 (mem_extremePoints_face_iff''.1 hyV).2 (heC hye)
  have hmem : e ∈ {K : Face H | K.rank = 2 ∧ K ≤ C ∧ x ∈ (K : Set E)} ∩
      {K : Face H | K.rank = 2 ∧ K ≤ C ∧ y ∈ (K : Set E)} := ⟨⟨he2, heC, hxe⟩, ⟨he2, heC, hye⟩⟩
  have hpos := (Set.ncard_pos (Set.toFinite _)).2 ⟨e, hmem⟩
  have hunion := Set.ncard_union_add_ncard_inter
    {K : Face H | K.rank = 2 ∧ K ≤ C ∧ x ∈ (K : Set E)}
    {K : Face H | K.rank = 2 ∧ K ≤ C ∧ y ∈ (K : Set E)} (Set.toFinite _) (Set.toFinite _)
  have hedges := ncard_edges_eq_four hH hC3 hC4
  obtain ⟨K, ⟨hK2, hKC⟩, hKS⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := {K : Face H | K.rank = 2 ∧ K ≤ C ∧ x ∈ (K : Set E)} ∪
      {K : Face H | K.rank = 2 ∧ K ≤ C ∧ y ∈ (K : Set E)})
    (t := {K : Face H | K.rank = 2 ∧ K ≤ C}) (by omega) (Set.toFinite _)
  have hxK : x ∉ (K : Set E) := fun h ↦ hKS (Or.inl ⟨hK2, hKC, h⟩)
  have hyK : y ∉ (K : Set E) := fun h ↦ hKS (Or.inr ⟨hK2, hKC, h⟩)
  have hdisjV : extremePoints ℝ (e : Set E) ∩ extremePoints ℝ (K : Set E) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun z hz ↦ ?_
    have hz1 := hz.1
    rw [hxyV] at hz1
    rcases hz1 with rfl | hz1
    · exact hxK (extremePoints_subset hz.2)
    · rw [Set.mem_singleton_iff] at hz1
      exact hyK (hz1 ▸ extremePoints_subset hz.2)
  refine ⟨K, hK2, hKC, ?_, ?_⟩
  · have h1 : convexHull ℝ (extremePoints ℝ ((e : Set E) ∩ K)) = (e : Set E) ∩ K :=
      ((e.isFaceOf.inter K.isFaceOf).polytopeSet hH).convexHull_extremePoints
    have h2 : extremePoints ℝ ((e : Set E) ∩ K) =
        extremePoints ℝ (e : Set E) ∩ extremePoints ℝ (K : Set E) :=
      e.isFaceOf.extremePoints_inter K.isFaceOf
    rw [h2, hdisjV, convexHull_empty] at h1
    exact Set.disjoint_iff_inter_eq_empty.2 h1.symm
  · have hKcard := (ncard_extremePoints_eq_rank_of_rank_le_two hH K (by omega)).trans hK2
    have hfin := (e.isFaceOf.polytopeSet hH).extremePoints_finite
    have hKfin := (K.isFaceOf.polytopeSet hH).extremePoints_finite
    refine Set.eq_of_subset_of_ncard_le (Set.union_subset (extremePoints_subset_of_le heC)
      (extremePoints_subset_of_le hKC)) ?_ ((C.isFaceOf.polytopeSet hH).extremePoints_finite)
    rw [Set.ncard_union_eq (Set.disjoint_iff_inter_eq_empty.2 hdisjV) hfin hKfin]
    omega

end PolytopeSet

end KalaiD5
