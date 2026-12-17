module

public import KalaiD5.Short.SquareCutCorners
public import KalaiD5.Short.SquareCutTwoFaces

@[expose] public section

/-!
# The square-cut setting, clause (d): a surviving edge gives a tetrahedron and the edge `[a₁, a₂]`

Blueprint node `lem:square-cut` (clause (d)); manuscript `kalai_d5_reduced.tex` L283–L288.

Setting: the labelled square-cut hypotheses of `PolytopeSet.squareCut_corner_of_surviving`, and a
surviving edge `D ≤ C` of rank two with vertices `c ≠ c'` such that `V(D) ∪ {a₁, a₂}` is a facet
vertex set.

* `PolytopeSet.squareCut_tetrahedron_of_surviving` (1): the facet `T_e` is a tetrahedron: rank four
  with exactly the four vertices `a₁, a₂, c, c'`, and `w ∉ T_e`.
* `PolytopeSet.squareCut_twoFaces_of_surviving` (2): there are two distinct triangles `L ≠ L'`
  of `H` with vertices `{a₁, a₂, c}` and `{a₁, a₂, c'}`, both missing `w`.
* `PolytopeSet.squareCut_edge_apices_of_surviving` (3): `[a₁, a₂]` is an edge of `H`, namely
  `L ∩ L'`.

General four-polytope file: no dimension five, no central symmetry, no new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {H : Set E}

/-- A vertex of a face `G` of `H` is a vertex of `H` lying in `G`. -/
private theorem mem_extremePoints_face_iff {G : Face H} {x : E} :
    x ∈ extremePoints ℝ (G : Set E) ↔ x ∈ (G : Set E) ∧ x ∈ extremePoints ℝ H := by
  have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ H :=
    G.isFaceOf.extremePoints_eq
  rw [h]
  rfl

/-- A triangle `L` below a tetrahedron `G = conv {a₁, a₂, p, q}` containing `a₁, a₂, p` has vertex
set `{a₁, a₂, p}` and misses `q`: otherwise `L` would contain all vertices of `G`, hence equal `G`,
against the ranks. -/
private theorem triangle_below_tetrahedron (hH : PolytopeSet H) {G L : Face H} {a₁ a₂ p q : E}
    (hG4 : G.rank = 4) (hL3 : L.rank = 3) (hLG : L ≤ G)
    (hall : extremePoints ℝ (G : Set E) = {a₁, a₂, p, q})
    (ha₁L : a₁ ∈ (L : Set E)) (ha₂L : a₂ ∈ (L : Set E)) (hpL : p ∈ (L : Set E)) :
    q ∉ (L : Set E) ∧ extremePoints ℝ (L : Set E) = {a₁, a₂, p} := by
  have hqL : q ∉ (L : Set E) := by
    intro hqL
    have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hH
    have hGL : (G : Set E) ⊆ L := by
      rw [← hGp.convexHull_extremePoints, hall]
      refine convexHull_min ?_ L.isFaceOf.convex
      intro x hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [ha₁L, ha₂L, hpL, hqL]
    have hLeq : L = G := le_antisymm hLG hGL
    rw [hLeq] at hL3
    omega
  refine ⟨hqL, ?_⟩
  ext x
  rw [mem_extremePoints_face_iff]
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hxL, hxH⟩
    have hxG : x ∈ extremePoints ℝ (G : Set E) := mem_extremePoints_face_iff.2 ⟨hLG hxL, hxH⟩
    rw [hall] at hxG
    simp only [mem_insert_iff, mem_singleton_iff] at hxG
    rcases hxG with h | h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h), (hqL (h ▸ hxL)).elim]
  · intro hx
    have hV : ∀ y ∈ ({a₁, a₂, p, q} : Set E), y ∈ extremePoints ℝ H := fun y hy ↦ by
      rw [← hall] at hy
      exact (mem_extremePoints_face_iff.1 hy).2
    rcases hx with rfl | rfl | rfl
    · exact ⟨ha₁L, hV _ (by simp)⟩
    · exact ⟨ha₂L, hV _ (by simp)⟩
    · exact ⟨hpL, hV _ (by simp)⟩

/-- **Clause (d), (1)** (`lem:square-cut`): if the edge `D = [c, c']` of the quadrilateral `C` has
`V(D) ∪ {a₁, a₂}` as a facet vertex set, the facet `T_e` is a tetrahedron: rank four with the four
vertices `a₁, a₂, c, c'`, and it misses `w`. -/
theorem squareCut_tetrahedron_of_surviving
    {C R₁ R₂ D : Face H} {a₁ a₂ w c c' : E} (hCR₁ : C ≤ R₁)
    (h12 : a₁ ≠ a₂) (ha₁C : a₁ ∉ (C : Set E)) (ha₂C : a₂ ∉ (C : Set E))
    (hV₁ : extremePoints ℝ (R₁ : Set E) = insert a₁ (extremePoints ℝ (C : Set E)))
    (hV₂ : extremePoints ℝ (R₂ : Set E) = insert a₂ (extremePoints ℝ (C : Set E)))
    (hwR₁ : w ∉ (R₁ : Set E)) (hwR₂ : w ∉ (R₂ : Set E))
    (hVH : extremePoints ℝ H = extremePoints ℝ (C : Set E) ∪ {a₁, a₂, w})
    (hDC : D ≤ C)
    (hS : IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}))
    (hcc' : c ≠ c') (hDV : extremePoints ℝ (D : Set E) = {c, c'}) :
    ∃ G : Face H, G.rank = 4 ∧ extremePoints ℝ (G : Set E) = {a₁, a₂, c, c'} ∧
      (extremePoints ℝ (G : Set E)).ncard = 4 ∧ w ∉ (G : Set E) := by
  obtain ⟨G, hG4, hGV⟩ := hS
  have hDnot : ∀ x ∈ extremePoints ℝ (D : Set E), x ∈ (C : Set E) := fun x hx ↦
    hDC (extremePoints_subset hx)
  have hcC : c ∈ (C : Set E) := hDnot c (by rw [hDV]; simp)
  have hc'C : c' ∈ (C : Set E) := hDnot c' (by rw [hDV]; simp)
  have hDcard : (extremePoints ℝ (D : Set E)).ncard = 2 := by
    rw [hDV, ncard_pair hcc']
  have hXfin : (extremePoints ℝ (D : Set E)).Finite := by
    rw [hDV]
    exact Set.toFinite _
  have hGcard : (extremePoints ℝ (G : Set E)).ncard = 4 := by
    rw [hGV]
    exact ncard_union_pair_eq_four hDcard hXfin h12
      (fun h ↦ ha₁C (hDnot _ h)) (fun h ↦ ha₂C (hDnot _ h))
  have hmem : ∀ x, x ∈ extremePoints ℝ (G : Set E) ↔ x = c ∨ x = c' ∨ x = a₁ ∨ x = a₂ := by
    intro x
    rw [hGV, hDV]
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  have hall : extremePoints ℝ (G : Set E) = {a₁, a₂, c, c'} := by
    ext x
    rw [hmem x]
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  have ha₁R₁ : a₁ ∈ (R₁ : Set E) := extremePoints_subset (hV₁ ▸ mem_insert _ _)
  have ha₂R₂ : a₂ ∈ (R₂ : Set E) := extremePoints_subset (hV₂ ▸ mem_insert _ _)
  have hwG : w ∉ (G : Set E) := by
    intro hwG
    have hwH : w ∈ extremePoints ℝ H := by
      rw [hVH]
      simp
    have hwV : w ∈ extremePoints ℝ (G : Set E) := mem_extremePoints_face_iff.2 ⟨hwG, hwH⟩
    rcases (hmem w).1 hwV with rfl | rfl | rfl | rfl
    · exact hwR₁ (hCR₁ hcC)
    · exact hwR₁ (hCR₁ hc'C)
    · exact hwR₁ ha₁R₁
    · exact hwR₂ ha₂R₂
  exact ⟨G, hG4, hall, hGcard, hwG⟩

/-- **Clause (d), (2)** (`lem:square-cut`): in the situation of `squareCut_tetrahedron_of_surviving`
there are two distinct triangles `L ≠ L'` of `H`, with vertices `{a₁, a₂, c}` and `{a₁, a₂, c'}`,
both missing `w`. They are the faces of the tetrahedron `T_e` on three of its vertices
(`exists_twoFace_of_ncard_eq_four`). -/
theorem squareCut_twoFaces_of_surviving (hH : PolytopeSet H)
    {C R₁ R₂ D : Face H} {a₁ a₂ w c c' : E} (hCR₁ : C ≤ R₁)
    (h12 : a₁ ≠ a₂) (ha₁C : a₁ ∉ (C : Set E)) (ha₂C : a₂ ∉ (C : Set E))
    (hV₁ : extremePoints ℝ (R₁ : Set E) = insert a₁ (extremePoints ℝ (C : Set E)))
    (hV₂ : extremePoints ℝ (R₂ : Set E) = insert a₂ (extremePoints ℝ (C : Set E)))
    (hwR₁ : w ∉ (R₁ : Set E)) (hwR₂ : w ∉ (R₂ : Set E))
    (hVH : extremePoints ℝ H = extremePoints ℝ (C : Set E) ∪ {a₁, a₂, w})
    (hDC : D ≤ C)
    (hS : IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}))
    (hcc' : c ≠ c') (hDV : extremePoints ℝ (D : Set E) = {c, c'}) :
    ∃ L L' : Face H, L ≠ L' ∧ L.rank = 3 ∧ L'.rank = 3 ∧
      extremePoints ℝ (L : Set E) = {a₁, a₂, c} ∧
      extremePoints ℝ (L' : Set E) = {a₁, a₂, c'} ∧ w ∉ (L : Set E) ∧ w ∉ (L' : Set E) := by
  obtain ⟨G, hG4, hall, hcard, hwG⟩ :=
    squareCut_tetrahedron_of_surviving hCR₁ h12 ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂ hVH hDC hS hcc' hDV
  have hDnot : ∀ x ∈ extremePoints ℝ (D : Set E), x ∈ (C : Set E) := fun x hx ↦
    hDC (extremePoints_subset hx)
  have hcC : c ∈ (C : Set E) := hDnot c (by rw [hDV]; simp)
  have hc'C : c' ∈ (C : Set E) := hDnot c' (by rw [hDV]; simp)
  have hmemG : ∀ x ∈ ({a₁, a₂, c, c'} : Set E), x ∈ extremePoints ℝ (G : Set E) :=
    fun x hx ↦ hall ▸ hx
  have ha₁G := hmemG a₁ (by simp)
  have ha₂G := hmemG a₂ (by simp)
  have hcG := hmemG c (by simp)
  have hc'G := hmemG c' (by simp)
  obtain ⟨L, hL3, hLG, ha₁L, ha₂L, hcL⟩ :=
    exists_twoFace_of_ncard_eq_four hH hG4 hcard ha₁G ha₂G hcG h12
      (fun h ↦ ha₁C (h ▸ hcC)) (fun h ↦ ha₂C (h ▸ hcC))
  obtain ⟨L', hL'3, hL'G, ha₁L', ha₂L', hc'L'⟩ :=
    exists_twoFace_of_ncard_eq_four hH hG4 hcard ha₁G ha₂G hc'G h12
      (fun h ↦ ha₁C (h ▸ hc'C)) (fun h ↦ ha₂C (h ▸ hc'C))
  obtain ⟨hc'L, hVL⟩ := triangle_below_tetrahedron hH hG4 hL3 hLG hall ha₁L ha₂L hcL
  have hall' : extremePoints ℝ (G : Set E) = {a₁, a₂, c', c} := by
    rw [hall]
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  obtain ⟨-, hVL'⟩ := triangle_below_tetrahedron hH hG4 hL'3 hL'G hall' ha₁L' ha₂L' hc'L'
  refine ⟨L, L', fun h ↦ hc'L (h ▸ hc'L'), hL3, hL'3, hVL, hVL', fun h ↦ hwG (hLG h),
    fun h ↦ hwG (hL'G h)⟩

/-- **Clause (d), (3)** (`lem:square-cut`): in the situation of `squareCut_tetrahedron_of_surviving`,
`[a₁, a₂]` is an edge of `H`: the face `L ∩ L'` of the two triangles of
`squareCut_twoFaces_of_surviving`, whose vertices are `{a₁, a₂, c} ∩ {a₁, a₂, c'} = {a₁, a₂}`. -/
theorem squareCut_edge_apices_of_surviving (hH : PolytopeSet H)
    {C R₁ R₂ D : Face H} {a₁ a₂ w c c' : E} (hCR₁ : C ≤ R₁)
    (h12 : a₁ ≠ a₂) (ha₁C : a₁ ∉ (C : Set E)) (ha₂C : a₂ ∉ (C : Set E))
    (hV₁ : extremePoints ℝ (R₁ : Set E) = insert a₁ (extremePoints ℝ (C : Set E)))
    (hV₂ : extremePoints ℝ (R₂ : Set E) = insert a₂ (extremePoints ℝ (C : Set E)))
    (hwR₁ : w ∉ (R₁ : Set E)) (hwR₂ : w ∉ (R₂ : Set E))
    (hVH : extremePoints ℝ H = extremePoints ℝ (C : Set E) ∪ {a₁, a₂, w})
    (hDC : D ≤ C)
    (hS : IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}))
    (hcc' : c ≠ c') (hDV : extremePoints ℝ (D : Set E) = {c, c'}) :
    ∃ K : Face H, K.rank = 2 ∧ extremePoints ℝ (K : Set E) = {a₁, a₂} := by
  obtain ⟨L, L', -, -, -, hVL, hVL', -, -⟩ :=
    squareCut_twoFaces_of_surviving hH hCR₁ h12 ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂ hVH hDC hS hcc' hDV
  have hDnot : ∀ x ∈ extremePoints ℝ (D : Set E), x ∈ (C : Set E) := fun x hx ↦
    hDC (extremePoints_subset hx)
  have hcC : c ∈ (C : Set E) := hDnot c (by rw [hDV]; simp)
  have hc1 : c ≠ a₁ := fun h ↦ ha₁C (h ▸ hcC)
  have hc2 : c ≠ a₂ := fun h ↦ ha₂C (h ▸ hcC)
  let K : Face H := ⟨(L : Set E) ∩ L', L.isFaceOf.inter L'.isFaceOf⟩
  have hKV : extremePoints ℝ (K : Set E) = {a₁, a₂} := by
    ext x
    have h1 : x ∈ extremePoints ℝ (K : Set E) ↔
        x ∈ extremePoints ℝ (L : Set E) ∧ x ∈ extremePoints ℝ (L' : Set E) := by
      rw [mem_extremePoints_face_iff, mem_extremePoints_face_iff, mem_extremePoints_face_iff]
      change (x ∈ (L : Set E) ∩ L' ∧ _) ↔ _
      simp only [mem_inter_iff]
      tauto
    rw [h1, hVL, hVL']
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h | h | h, h' | h' | h'⟩
      all_goals first
        | exact Or.inl h | exact Or.inr h | exact Or.inl h' | exact Or.inr h'
        | exact absurd (h.symm.trans h') hcc'
    · rintro (h | h) <;> subst h <;> simp
  have hKp : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hH
  have hKseg : (K : Set E) = segment ℝ a₁ a₂ := by
    rw [← hKp.convexHull_extremePoints, hKV, convexHull_pair]
  refine ⟨K, (K.rank_eq_two_iff_of_coe_eq_segment hKseg).2 h12, hKV⟩

end PolytopeSet

end KalaiD5
