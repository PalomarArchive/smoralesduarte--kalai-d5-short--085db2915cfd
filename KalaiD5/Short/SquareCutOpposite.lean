module

public import KalaiD5.Short.SquareCutDiscarded
public import KalaiD5.Short.ThreeVerticesFacets
public import KalaiD5.Geometry.PolygonEdges
public import KalaiD5.Counting.FaceDoubleCount

@[expose] public section

/-!
# The square-cut setting, Step 6 (second half): the edge opposite a surviving or on-cut edge

Blueprint node `lem:square-cut` (Step 6, clause (b)); manuscript `kalai_d5_reduced.tex` L285–L288.

Setting: the hypotheses of `PolytopeSet.squareCut_exists_two_discarded` (with the condition (SC2) at
`a₁`, `ha₁3`) and of `PolytopeSet.squareCut_exists_surviving` (with (SC2) at `w`, `hw3`), and the
uniqueness `hC4 : f₀(C) = 4` of the quadrilateral (a conjunct of `PolytopeSet.exists_squareCut_labels`).
An *edge* of `C` is a face `D` of `H` of rank `2` with `D ≤ C`. Write `T(D) = V(D) ∪ {a₁, a₂}` and
`T^w(D) = V(D) ∪ {a₁, a₂, w}`; an edge is *surviving* if `T(D)` is a facet vertex set, *on the cut*
if `T^w(D)` is, and *discarded* if neither is (these words are for the docstrings only; the statements
spell the formulas out).

* `PolytopeSet.ncard_edges_eq_four`, `PolytopeSet.eq_of_edges_four`: a quadrilateral `C` has exactly
  four edges, so an edge other than four distinct given edges does not exist
  (`PolytopeSet.natCard_polygon_edges`, transported by `Face.faceEquivLE`).
* `PolytopeSet.exists_edge_ne_of_mem`: at a vertex `c` of an edge `g` of a three-face `C` there is a
  second edge of `C` (`Face.ncard_Ioo_eq_two`).
* `PolytopeSet.squareCut_opposite_discarded` (Step 6): if `D` is surviving or on the cut, an edge `D'`
  of `C` disjoint from `D` is discarded. Otherwise the edges of `C` are `D, D', N, N'` with `N, N'`
  discarded (`squareCut_exists_two_discarded`); some `g ∈ {D, D'}` survives
  (`squareCut_exists_surviving`), and `B(c) = {c, a₁, a₂, w}` is a facet vertex set for both endpoints
  `c` of `g` (`squareCut_corner_of_surviving`, the second edge at `c` being `N` or `N'`). With a facet
  vertex set containing a vertex of the other edge, this gives three distinct facets through
  `a₁, a₂, w`, against `encard_facets_three_vertices_le_two`.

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

/-! ### The edges of a quadrilateral -/

/-- A three-face `C` with four vertices has exactly four edges (faces of `H` of rank `2` below `C`):
the edges of the polygon `C` are as many as its vertices (`natCard_polygon_edges`), and the faces of
`C` are the faces of `H` below `C` (`Face.faceEquivLE`). -/
theorem ncard_edges_eq_four (hH : PolytopeSet H) {C : Face H} (hC3 : C.rank = 3)
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) :
    {K : Face H | K.rank = 2 ∧ K ≤ C}.ncard = 4 := by
  have hCp : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hH
  have h2 := hCp.natCard_polygon_edges (Face.finrank_vectorSpan_of_rank_eq_add_one C (k := 2) hC3)
  rw [← hC4, ← h2, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr
    { toFun := fun K ↦ ⟨C.faceEquivLE.symm ⟨K.1, K.2.2⟩, K.2.1⟩
      invFun := fun K ↦ ⟨(C.faceEquivLE K.1).1, K.2, (C.faceEquivLE K.1).2⟩
      left_inv := fun K ↦ by simp
      right_inv := fun K ↦ by simp })

/-- **The four edges of a quadrilateral**: if `D, D', N, N'` are four distinct edges of a three-face
`C` with four vertices, every edge of `C` is one of them. -/
theorem eq_of_edges_four (hH : PolytopeSet H) {C D D' N N' K : Face H} (hC3 : C.rank = 3)
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4)
    (hD2 : D.rank = 2) (hD'2 : D'.rank = 2) (hN2 : N.rank = 2) (hN'2 : N'.rank = 2)
    (hK2 : K.rank = 2) (hDC : D ≤ C) (hD'C : D' ≤ C) (hNC : N ≤ C) (hN'C : N' ≤ C) (hKC : K ≤ C)
    (hDD' : D ≠ D') (hDN : D ≠ N) (hDN' : D ≠ N') (hD'N : D' ≠ N) (hD'N' : D' ≠ N')
    (hNN' : N ≠ N') : K = D ∨ K = D' ∨ K = N ∨ K = N' := by
  have := hH.finite_face
  have hfin : {K : Face H | K.rank = 2 ∧ K ≤ C}.Finite := Set.toFinite _
  have hsub : ({D, D', N, N'} : Set (Face H)) ⊆ {K : Face H | K.rank = 2 ∧ K ≤ C} := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨hD2, hDC⟩
    · exact ⟨hD'2, hD'C⟩
    · exact ⟨hN2, hNC⟩
    · exact ⟨hN'2, hN'C⟩
  have hcard : ({D, D', N, N'} : Set (Face H)).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [hDD', hDN, hDN']) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp [hD'N, hD'N']) (Set.toFinite _),
      Set.ncard_pair hNN']
  have heq : ({D, D', N, N'} : Set (Face H)) = {K : Face H | K.rank = 2 ∧ K ≤ C} :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, ncard_edges_eq_four hH hC3 hC4]) hfin
  have : K ∈ ({D, D', N, N'} : Set (Face H)) := by rw [heq]; exact ⟨hK2, hKC⟩
  simpa using this

/-- **A second edge at a vertex**: an edge `g` of a three-face `C` through a vertex `c` of `H` is not
the only edge of `C` through `c`. The faces strictly between `{c}` and `C` are two
(`Face.ncard_Ioo_eq_two`), and have rank `2`. -/
theorem exists_edge_ne_of_mem (hH : PolytopeSet H) {C g : Face H} (hC3 : C.rank = 3)
    (hg2 : g.rank = 2) (hgC : g ≤ C) {c : E} (hc : c ∈ extremePoints ℝ H) (hcg : c ∈ (g : Set E)) :
    ∃ K : Face H, K.rank = 2 ∧ K ≤ C ∧ c ∈ (K : Set E) ∧ K ≠ g := by
  set V : Face H := Face.ofExtremePoint hc with hVdef
  have hV1 : V.rank = 1 := Face.rank_ofExtremePoint hc
  have hVle : ∀ {K : Face H}, c ∈ (K : Set E) → V ≤ K := fun {K} hK ↦
    (Face.ofExtremePoint_le_iff hc K).2 hK
  have hVC : V ≤ C := hVle (hgC hcg)
  obtain ⟨hIoo, hrk⟩ := Face.ncard_Ioo_eq_two hH hVC (by omega)
  have hgmem : g ∈ Set.Ioo V C := by
    refine ⟨lt_of_le_of_ne (hVle hcg) fun h ↦ ?_, lt_of_le_of_ne hgC fun h ↦ ?_⟩
    · have := congrArg Face.rank h; omega
    · have := congrArg Face.rank h; omega
  obtain ⟨x, y, hxy, hxy'⟩ := Set.ncard_eq_two.1 hIoo
  have hmem : ∀ K ∈ Set.Ioo V C, K.rank = 2 ∧ K ≤ C ∧ c ∈ (K : Set E) := fun K hK ↦
    ⟨by have := hrk K hK; omega, hK.2.le, (Face.ofExtremePoint_le_iff hc K).1 hK.1.le⟩
  rw [hxy'] at hgmem
  rcases hgmem with rfl | hgy
  · refine ⟨y, ?_⟩
    obtain ⟨h1, h2, h3⟩ := hmem y (by rw [hxy']; simp)
    exact ⟨h1, h2, h3, fun h ↦ hxy h.symm⟩
  · rw [Set.mem_singleton_iff] at hgy
    subst hgy
    obtain ⟨h1, h2, h3⟩ := hmem x (by rw [hxy']; simp)
    exact ⟨x, h1, h2, h3, hxy⟩

/-- Disjoint edges are distinct: an edge `D` (a face of rank `2`) has a vertex, so is not disjoint
from itself. -/
theorem ne_of_disjoint_of_rank_eq_two (hH : PolytopeSet H) {D D' : Face H} (hD2 : D.rank = 2)
    (hopp : Disjoint (D : Set E) (D' : Set E)) : D ≠ D' := by
  intro h
  subst h
  have hcard := (ncard_extremePoints_eq_rank_of_rank_le_two hH D (by omega)).trans hD2
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := extremePoints ℝ (D : Set E)) (by omega)
  exact Set.disjoint_left.1 hopp (extremePoints_subset hx) (extremePoints_subset hx)

/-! ### Step 6 -/

section Setting

variable {C R₁ R₂ D D' : Face H} {a₁ a₂ w : E}

/-- **Step 6, the core**: in the setting (SC) (without the counting hypotheses), suppose that every
edge of `C` other than `D, D'` is discarded, that `T(D)` is a facet vertex set (`D` surviving),
and that `D'`, disjoint from `D`, is surviving or on the cut. Then there are three facet vertex sets
containing `a₁, a₂, w`, which is absurd. -/
theorem squareCut_false_of_surviving_of_opposite (hH : PolytopeSet H)
    (h4 : finrank ℝ (vectorSpan ℝ H) = 4)
    (hC3 : C.rank = 3) (hR₁ : R₁.rank = 4) (hR₂ : R₂.rank = 4) (hCR₁ : C ≤ R₁)
    (hcov : ∀ R : Face H, R.rank = 4 → C ≤ R → R = R₁ ∨ R = R₂)
    (h12 : a₁ ≠ a₂) (ha₁C : a₁ ∉ (C : Set E)) (ha₂C : a₂ ∉ (C : Set E))
    (hV₁ : extremePoints ℝ (R₁ : Set E) = insert a₁ (extremePoints ℝ (C : Set E)))
    (hV₂ : extremePoints ℝ (R₂ : Set E) = insert a₂ (extremePoints ℝ (C : Set E)))
    (hwR₁ : w ∉ (R₁ : Set E)) (hwR₂ : w ∉ (R₂ : Set E))
    (ha₁R₂ : a₁ ∉ (R₂ : Set E)) (ha₂R₁ : a₂ ∉ (R₁ : Set E))
    (hVH : extremePoints ℝ H = extremePoints ℝ (C : Set E) ∪ {a₁, a₂, w})
    (hD2 : D.rank = 2) (hD'2 : D'.rank = 2) (hDC : D ≤ C) (hD'C : D' ≤ C)
    (hopp : Disjoint (D : Set E) (D' : Set E))
    (hdisc : ∀ K : Face H, K.rank = 2 → K ≤ C → K ≠ D → K ≠ D' →
      ¬IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂}) ∧
        ¬IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂, w}))
    (hDs : IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}))
    (hD'nd : IsFacetVertexSet H (extremePoints ℝ (D' : Set E) ∪ {a₁, a₂}) ∨
      IsFacetVertexSet H (extremePoints ℝ (D' : Set E) ∪ {a₁, a₂, w})) : False := by
  classical
  have ha₁ : a₁ ∈ extremePoints ℝ H := by rw [hVH]; simp
  have ha₂ : a₂ ∈ extremePoints ℝ H := by rw [hVH]; simp
  have hw : w ∈ extremePoints ℝ H := by rw [hVH]; simp
  have ha₁R₁ : a₁ ∈ (R₁ : Set E) := extremePoints_subset (hV₁ ▸ mem_insert _ _)
  have ha₂R₂ : a₂ ∈ (R₂ : Set E) := extremePoints_subset (hV₂ ▸ mem_insert _ _)
  have hw1 : w ≠ a₁ := fun h ↦ hwR₁ (h ▸ ha₁R₁)
  have hw2 : w ≠ a₂ := fun h ↦ hwR₂ (h ▸ ha₂R₂)
  have hwC : w ∉ (C : Set E) := fun h ↦ hwR₁ (hCR₁ h)
  -- vertices of an edge of `C` are vertices of `C`, hence differ from `a₁, a₂, w`
  have hVC : ∀ {K : Face H}, K ≤ C → ∀ x ∈ extremePoints ℝ (K : Set E), x ∈ (C : Set E) :=
    fun hK x hx ↦ hK (extremePoints_subset hx)
  have hxne : ∀ {K : Face H}, K ≤ C → ∀ x ∈ extremePoints ℝ (K : Set E),
      x ≠ a₁ ∧ x ≠ a₂ ∧ x ≠ w := fun hK x hx ↦
    ⟨fun h ↦ ha₁C (h ▸ hVC hK x hx), fun h ↦ ha₂C (h ▸ hVC hK x hx),
      fun h ↦ hwC (h ▸ hVC hK x hx)⟩
  have hcardD : (extremePoints ℝ (D : Set E)).ncard = 2 :=
    (ncard_extremePoints_eq_rank_of_rank_le_two hH D (by omega)).trans hD2
  have hcardD' : (extremePoints ℝ (D' : Set E)).ncard = 2 :=
    (ncard_extremePoints_eq_rank_of_rank_le_two hH D' (by omega)).trans hD'2
  -- corners of the surviving edge `D`
  have hcorner : ∀ c ∈ extremePoints ℝ (D : Set E), IsFacetVertexSet H {c, a₁, a₂, w} := by
    intro c hcV
    have hcD : c ∈ (D : Set E) := extremePoints_subset hcV
    have hcH : c ∈ extremePoints ℝ H := (mem_extremePoints_face_iff.1 hcV).2
    obtain ⟨K, hK2, hKC, hcK, hKD⟩ := exists_edge_ne_of_mem hH hC3 hD2 hDC hcH hcD
    have hKD' : K ≠ D' := fun h ↦ Set.disjoint_left.1 hopp hcD (h ▸ hcK)
    have hdK := hdisc K hK2 hKC hKD hKD'
    exact (squareCut_corner_of_surviving hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁ ha₂ ha₁C ha₂C hV₁ hV₂
      hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hD2 hK2 hDC hKC hKD.symm hcH hcD hcK hDs).2 hdK
  -- two endpoints of `D`
  obtain ⟨c₁, c₂, hc12, hDV⟩ := Set.ncard_eq_two.1 hcardD
  have hc₁ : c₁ ∈ extremePoints ℝ (D : Set E) := by rw [hDV]; simp
  have hc₂ : c₂ ∈ extremePoints ℝ (D : Set E) := by rw [hDV]; simp
  -- a vertex of `D'` and a facet vertex set containing it, `a₁, a₂, w`
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := extremePoints ℝ (D' : Set E)) (by omega)
  have hxD' : x ∈ (D' : Set E) := extremePoints_subset hx
  obtain ⟨S₃, hS₃, hxS₃, ha₁S₃, ha₂S₃, hwS₃⟩ : ∃ S₃, IsFacetVertexSet H S₃ ∧ x ∈ S₃ ∧
      a₁ ∈ S₃ ∧ a₂ ∈ S₃ ∧ w ∈ S₃ := by
    rcases hD'nd with hT | hTw
    · -- `D'` surviving: `D'` is itself a surviving edge, use its corner at `x`
      have hcH : x ∈ extremePoints ℝ H := (mem_extremePoints_face_iff.1 hx).2
      obtain ⟨K, hK2, hKC, hxK, hKD'⟩ := exists_edge_ne_of_mem hH hC3 hD'2 hD'C hcH hxD'
      have hKD : K ≠ D := fun h ↦ Set.disjoint_left.1 hopp (h ▸ hxK) hxD'
      have hdK := hdisc K hK2 hKC hKD hKD'
      have := (squareCut_corner_of_surviving hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁ ha₂ ha₁C ha₂C hV₁
        hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hD'2 hK2 hD'C hKC hKD'.symm hcH hxD' hxK hT).2 hdK
      exact ⟨_, this, by simp⟩
    · refine ⟨_, hTw, ?_⟩
      simp [hx]
  -- three facets through `a₁, a₂, w`
  obtain ⟨G₁, hG₁4, hG₁V⟩ := hcorner c₁ hc₁
  obtain ⟨G₂, hG₂4, hG₂V⟩ := hcorner c₂ hc₂
  obtain ⟨G₃, hG₃4, hG₃V⟩ := hS₃
  have hxD : ∀ c ∈ extremePoints ℝ (D : Set E), x ≠ c := fun c hc h ↦
    Set.disjoint_left.1 hopp (extremePoints_subset hc) (h ▸ hxD')
  obtain ⟨hxa₁, hxa₂, hxw⟩ := hxne hD'C x hx
  obtain ⟨hc₁a₁, hc₁a₂, hc₁w⟩ := hxne hDC c₁ hc₁
  have h12' : ({c₁, a₁, a₂, w} : Set E) ≠ {c₂, a₁, a₂, w} := by
    intro h
    have : c₁ ∈ ({c₂, a₁, a₂, w} : Set E) := h ▸ (by simp)
    simp only [mem_insert_iff, mem_singleton_iff] at this
    rcases this with h | h | h | h
    · exact hc12 h
    · exact hc₁a₁ h
    · exact hc₁a₂ h
    · exact hc₁w h
  have h13 : ({c₁, a₁, a₂, w} : Set E) ≠ S₃ := by
    intro h
    have : x ∈ ({c₁, a₁, a₂, w} : Set E) := h ▸ hxS₃
    simp only [mem_insert_iff, mem_singleton_iff] at this
    rcases this with h | h | h | h
    · exact hxD c₁ hc₁ h
    · exact hxa₁ h
    · exact hxa₂ h
    · exact hxw h
  have h23 : ({c₂, a₁, a₂, w} : Set E) ≠ S₃ := by
    intro h
    have : x ∈ ({c₂, a₁, a₂, w} : Set E) := h ▸ hxS₃
    simp only [mem_insert_iff, mem_singleton_iff] at this
    rcases this with h | h | h | h
    · exact hxD c₂ hc₂ h
    · exact hxa₁ h
    · exact hxa₂ h
    · exact hxw h
  have hG12 : G₁ ≠ G₂ := ne_of_extremePoints_ne hG₁V hG₂V h12'
  have hG13 : G₁ ≠ G₃ := ne_of_extremePoints_ne hG₁V hG₃V h13
  have hG23 : G₂ ≠ G₃ := ne_of_extremePoints_ne hG₂V hG₃V h23
  have hmem : ∀ (G : Face H) (S : Set E), extremePoints ℝ (G : Set E) = S → a₁ ∈ S → a₂ ∈ S →
      w ∈ S → a₁ ∈ (G : Set E) ∧ a₂ ∈ (G : Set E) ∧ w ∈ (G : Set E) := fun G S hS h1 h2 h3 ↦
    ⟨extremePoints_subset (hS ▸ h1), extremePoints_subset (hS ▸ h2),
      extremePoints_subset (hS ▸ h3)⟩
  have hsub : ({G₁, G₂, G₃} : Set (Face H)) ⊆
      {G : Face H | G.rank = 4 ∧ a₁ ∈ (G : Set E) ∧ a₂ ∈ (G : Set E) ∧ w ∈ (G : Set E)} := by
    intro G hG
    rcases hG with rfl | rfl | rfl
    · exact ⟨hG₁4, hmem _ _ hG₁V (by simp) (by simp) (by simp)⟩
    · exact ⟨hG₂4, hmem _ _ hG₂V (by simp) (by simp) (by simp)⟩
    · exact ⟨hG₃4, hmem _ _ hG₃V ha₁S₃ ha₂S₃ hwS₃⟩
  have hle := (Set.encard_le_encard hsub).trans
    (encard_facets_three_vertices_le_two hH h4 ha₁ ha₂ hw h12 (Ne.symm hw1) (Ne.symm hw2))
  rw [Set.encard_eq_three.2 ⟨G₁, G₂, G₃, hG12, hG13, hG23, rfl⟩] at hle
  norm_num at hle

/-- **Step 6** (`lem:square-cut`, clause (b), second half): in the setting (SC) with (SC2) at `w` and
at `a₁` and `f₀(C) = 4`, if the edge `D` of `C` is surviving or on the cut, then every edge `D'` of
`C` disjoint from `D` is discarded: neither `V(D') ∪ {a₁, a₂}` nor `V(D') ∪ {a₁, a₂, w}` is a facet
vertex set. By `squareCut_exists_two_discarded` there are discarded `N ≠ N'`, so if `D'` were not
discarded the edges of `C` would be `D, D', N, N'` (`eq_of_edges_four`); an edge `g ∈ {D, D'}` survives
(`squareCut_exists_surviving`), and `squareCut_false_of_surviving_of_opposite` gives the contradiction
from three facets through `a₁, a₂, w`. -/
theorem squareCut_opposite_discarded (hH : PolytopeSet H)
    (h4 : finrank ℝ (vectorSpan ℝ H) = 4)
    (hC3 : C.rank = 3) (hR₁ : R₁.rank = 4) (hR₂ : R₂.rank = 4) (hCR₁ : C ≤ R₁)
    (hcov : ∀ R : Face H, R.rank = 4 → C ≤ R → R = R₁ ∨ R = R₂)
    (h12 : a₁ ≠ a₂)
    (ha₁C : a₁ ∉ (C : Set E)) (ha₂C : a₂ ∉ (C : Set E))
    (hV₁ : extremePoints ℝ (R₁ : Set E) = insert a₁ (extremePoints ℝ (C : Set E)))
    (hV₂ : extremePoints ℝ (R₂ : Set E) = insert a₂ (extremePoints ℝ (C : Set E)))
    (hwR₁ : w ∉ (R₁ : Set E)) (hwR₂ : w ∉ (R₂ : Set E))
    (ha₁R₂ : a₁ ∉ (R₂ : Set E)) (ha₂R₁ : a₂ ∉ (R₁ : Set E))
    (hVH : extremePoints ℝ H = extremePoints ℝ (C : Set E) ∪ {a₁, a₂, w})
    (hw3 : 3 ≤ Nat.card {G : Face H // G.rank = 4 ∧ w ∉ (G : Set E)})
    (ha₁3 : 3 ≤ Nat.card {G : Face H // G.rank = 4 ∧ a₁ ∉ (G : Set E)})
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4)
    (hD2 : D.rank = 2) (hD'2 : D'.rank = 2) (hDC : D ≤ C) (hD'C : D' ≤ C)
    (hopp : Disjoint (D : Set E) (D' : Set E)) :
    (IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}) ∨
        IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w})) →
      ¬IsFacetVertexSet H (extremePoints ℝ (D' : Set E) ∪ {a₁, a₂}) ∧
        ¬IsFacetVertexSet H (extremePoints ℝ (D' : Set E) ∪ {a₁, a₂, w}) := by
  classical
  intro hD
  by_contra hnot
  have hD'nd : IsFacetVertexSet H (extremePoints ℝ (D' : Set E) ∪ {a₁, a₂}) ∨
      IsFacetVertexSet H (extremePoints ℝ (D' : Set E) ∪ {a₁, a₂, w}) :=
    (not_and_or.1 hnot).imp not_not.1 not_not.1
  obtain ⟨N, N', hNN', hN2, hN'2, hNC, hN'C, hN, hN'⟩ :=
    squareCut_exists_two_discarded hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂
      ha₁R₂ ha₂R₁ hVH ha₁3
  have hDD' : D ≠ D' := ne_of_disjoint_of_rank_eq_two hH hD2 hopp
  have hDN : D ≠ N := fun h ↦ by subst h; tauto
  have hDN' : D ≠ N' := fun h ↦ by subst h; tauto
  have hD'N : D' ≠ N := fun h ↦ by subst h; tauto
  have hD'N' : D' ≠ N' := fun h ↦ by subst h; tauto
  have hdisc : ∀ K : Face H, K.rank = 2 → K ≤ C → K ≠ D → K ≠ D' →
      ¬IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂}) ∧
        ¬IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂, w}) := by
    intro K hK2 hKC hKD hKD'
    rcases eq_of_edges_four hH hC3 hC4 hD2 hD'2 hN2 hN'2 hK2 hDC hD'C hNC hN'C hKC hDD' hDN hDN'
      hD'N hD'N' hNN' with h | h | h | h
    · exact absurd h hKD
    · exact absurd h hKD'
    · exact h ▸ hN
    · exact h ▸ hN'
  obtain ⟨S, hS2, hSC, hS⟩ := squareCut_exists_surviving hH hC3 hR₁ hR₂ hcov h12 ha₁C ha₂C hV₁ hV₂
    hVH hw3
  rcases eq_of_edges_four hH hC3 hC4 hD2 hD'2 hN2 hN'2 hS2 hDC hD'C hNC hN'C hSC hDD' hDN hDN'
      hD'N hD'N' hNN' with rfl | rfl | rfl | rfl
  · exact squareCut_false_of_surviving_of_opposite hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁
      hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hD2 hD'2 hDC hD'C hopp hdisc hS hD'nd
  · refine squareCut_false_of_surviving_of_opposite hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁
      hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hD'2 hD2 hD'C hDC hopp.symm
      (fun K hK2 hKC hKD' hKD ↦ hdisc K hK2 hKC hKD hKD') hS ?_
    rcases hD with h | h
    · exact Or.inl h
    · exact Or.inr h
  · exact hN.1 hS
  · exact hN'.1 hS

end Setting

end PolytopeSet

end KalaiD5
