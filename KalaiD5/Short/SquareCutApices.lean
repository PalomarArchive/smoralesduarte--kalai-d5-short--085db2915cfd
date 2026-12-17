module

public import KalaiD5.Short.SquareCutOpposite

@[expose] public section

/-!
# The square-cut setting, clause (c): the facets through `a₁, a₂, w` and through `w`

Blueprint node `lem:square-cut` (clause (c)); manuscript `kalai_d5_reduced.tex` L283–L288.

Setting: the hypotheses of `PolytopeSet.squareCut_opposite_discarded` without the edge data (the
"setting of Step 6"): `H` is a four-polytope with the quadrilateral `C`, the pyramids `R₁ ≠ R₂` on `C`
with apices `a₁ ≠ a₂`, the further vertex `w`, `f₀(C) = 4`, and the condition (SC2) at `w` and at `a₁`.
An *edge* of `C` is a face `D` of `H` of rank `2` with `D ≤ C`; write `V(D)` for its vertex set.

* `PolytopeSet.squareCut_exists_corner_facet`: for some vertex `c` of `C`, `{c, a₁, a₂, w}` is a facet
  vertex set. An edge `g` survives (`squareCut_exists_surviving`), there are two discarded edges
  (`squareCut_exists_two_discarded`), and since `C` has four edges (`eq_of_edges_four`) one of them is a
  neighbour of `g` at an endpoint `c` of `g`; `squareCut_corner_of_surviving` gives the facet.
* `PolytopeSet.squareCut_exists_two_facets_apices`: exactly two facets contain `a₁, a₂, w`
  (`ncard_facets_through_triple_eq_two`, the corner facet having four vertices).
* `PolytopeSet.squareCut_isFacetVertexSet_of_discarded`: for a discarded edge `D`, both
  `V(D) ∪ {a₁, w}` and `V(D) ∪ {a₂, w}` are facet vertex sets (`squareCut_edge_cases_left` and
  `squareCut_edge_cases_right`).
* `PolytopeSet.squareCut_six_le_natCard_facets_mem`: at least six facets contain `w`: the two facets
  of the previous items and, for each of the two discarded edges, the facets with vertex sets
  `V(D) ∪ {a₁, w}` and `V(D) ∪ {a₂, w}`.

General four-polytope file: no dimension five, no central symmetry, no new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {H : Set E}

/-- A vertex of a face `G` of `H` is a vertex of `H` lying in `G`. -/
private theorem mem_extremePoints_face_iff' {G : Face H} {x : E} :
    x ∈ extremePoints ℝ (G : Set E) ↔ x ∈ (G : Set E) ∧ x ∈ extremePoints ℝ H := by
  have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ H :=
    G.isFaceOf.extremePoints_eq
  rw [h]
  rfl

/-- The vertices of a face below `C` are not `a₁, a₂, w`, which lie outside `C`. -/
private theorem ne_apices_of_mem_extremePoints_of_le {C K : Face H} {a₁ a₂ w x : E}
    (ha₁C : a₁ ∉ (C : Set E)) (ha₂C : a₂ ∉ (C : Set E)) (hwC : w ∉ (C : Set E)) (hKC : K ≤ C)
    (hx : x ∈ extremePoints ℝ (K : Set E)) : x ≠ a₁ ∧ x ≠ a₂ ∧ x ≠ w :=
  have hxC : x ∈ (C : Set E) := hKC (extremePoints_subset hx)
  ⟨fun h ↦ ha₁C (h ▸ hxC), fun h ↦ ha₂C (h ▸ hxC), fun h ↦ hwC (h ▸ hxC)⟩

/-- `C ≤ R₂` when the vertices of `R₂` are those of `C` and `a₂`. -/
private theorem le_of_hV₂ (hH : PolytopeSet H) {C R₂ : Face H} {a₂ : E}
    (hV₂ : extremePoints ℝ (R₂ : Set E) = insert a₂ (extremePoints ℝ (C : Set E))) : C ≤ R₂ := by
  have h : (C : Set E) ⊆ R₂ :=
    calc (C : Set E) = convexHull ℝ (extremePoints ℝ (C : Set E)) :=
          (C.isFaceOf.polytopeSet hH).convexHull_extremePoints.symm
      _ ⊆ convexHull ℝ (extremePoints ℝ (R₂ : Set E)) :=
          convexHull_mono (by rw [hV₂]; exact subset_insert _ _)
      _ = R₂ := (R₂.isFaceOf.polytopeSet hH).convexHull_extremePoints
  exact h

section Setting

variable {C R₁ R₂ : Face H} {a₁ a₂ w : E}

/-- **Clause (c), the corner facet** (`lem:square-cut`, Step 6): in the setting of Step 6 there is a
vertex `c` of `C` such that `{c, a₁, a₂, w}` is a facet vertex set. Some edge `g` of `C` survives
(`squareCut_exists_surviving`), and two edges `N ≠ N'` are discarded
(`squareCut_exists_two_discarded`). The four edges of `C` are `g, N, N'` and one more, so `N` or `N'`
is the second edge at an endpoint `c` of `g` (`exists_edge_ne_of_mem`, `eq_of_edges_four`), and
`squareCut_corner_of_surviving` applies. -/
theorem squareCut_exists_corner_facet (hH : PolytopeSet H)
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
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) :
    ∃ c ∈ extremePoints ℝ (C : Set E), IsFacetVertexSet H {c, a₁, a₂, w} := by
  classical
  have ha₁ : a₁ ∈ extremePoints ℝ H := by rw [hVH]; simp
  have ha₂ : a₂ ∈ extremePoints ℝ H := by rw [hVH]; simp
  obtain ⟨g, hg2, hgC, hgs⟩ := squareCut_exists_surviving hH hC3 hR₁ hR₂ hcov h12 ha₁C ha₂C hV₁ hV₂
    hVH hw3
  obtain ⟨N, N', hNN', hN2, hN'2, hNC, hN'C, hN, hN'⟩ :=
    squareCut_exists_two_discarded hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂
      ha₁R₂ ha₂R₁ hVH ha₁3
  have hgN : g ≠ N := fun h ↦ by subst h; exact hN.1 hgs
  have hgN' : g ≠ N' := fun h ↦ by subst h; exact hN'.1 hgs
  -- the corner facet at a vertex `c` of `g` having a discarded neighbour `K`
  have key : ∀ c ∈ extremePoints ℝ (g : Set E), ∀ K : Face H, K.rank = 2 → K ≤ C →
      c ∈ (K : Set E) → K ≠ g →
      (¬IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂}) ∧
        ¬IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂, w})) →
      ∃ c ∈ extremePoints ℝ (C : Set E), IsFacetVertexSet H {c, a₁, a₂, w} := by
    intro c hc K hK2 hKC hcK hKg hdisc
    have hcg : c ∈ (g : Set E) := extremePoints_subset hc
    have hcH : c ∈ extremePoints ℝ H := (mem_extremePoints_face_iff'.1 hc).2
    exact ⟨c, mem_extremePoints_face_iff'.2 ⟨hgC hcg, hcH⟩,
      (squareCut_corner_of_surviving hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁ ha₂ ha₁C ha₂C hV₁ hV₂
        hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hg2 hK2 hgC hKC hKg.symm hcH hcg hcK hgs).2 hdisc⟩
  -- the two endpoints of `g` and the second edge at each
  have hcardg : (extremePoints ℝ (g : Set E)).ncard = 2 :=
    (ncard_extremePoints_eq_rank_of_rank_le_two hH g (by omega)).trans hg2
  obtain ⟨c₁, c₂, hc12, hgV⟩ := Set.ncard_eq_two.1 hcardg
  have hc₁ : c₁ ∈ extremePoints ℝ (g : Set E) := by rw [hgV]; simp
  have hc₂ : c₂ ∈ extremePoints ℝ (g : Set E) := by rw [hgV]; simp
  obtain ⟨K₁, hK₁2, hK₁C, hc₁K₁, hK₁g⟩ := exists_edge_ne_of_mem hH hC3 hg2 hgC
    (mem_extremePoints_face_iff'.1 hc₁).2 (extremePoints_subset hc₁)
  obtain ⟨K₂, hK₂2, hK₂C, hc₂K₂, hK₂g⟩ := exists_edge_ne_of_mem hH hC3 hg2 hgC
    (mem_extremePoints_face_iff'.1 hc₂).2 (extremePoints_subset hc₂)
  by_cases hA : N = K₁ ∨ N' = K₁ ∨ N = K₂ ∨ N' = K₂
  · rcases hA with h | h | h | h
    · exact key c₁ hc₁ N hN2 hNC (by rw [h]; exact hc₁K₁) hgN.symm hN
    · exact key c₁ hc₁ N' hN'2 hN'C (by rw [h]; exact hc₁K₁) hgN'.symm hN'
    · exact key c₂ hc₂ N hN2 hNC (by rw [h]; exact hc₂K₂) hgN.symm hN
    · exact key c₂ hc₂ N' hN'2 hN'C (by rw [h]; exact hc₂K₂) hgN'.symm hN'
  · exfalso
    simp only [not_or] at hA
    obtain ⟨hNK₁, hN'K₁, hNK₂, hN'K₂⟩ := hA
    -- `K₁ ≠ K₂`: otherwise `K₁` contains both endpoints of `g`, so `K₁ = g`
    have hK12 : K₁ ≠ K₂ := by
      intro h
      apply hK₁g
      have hsub : ({c₁, c₂} : Set E) ⊆ extremePoints ℝ (K₁ : Set E) := by
        intro x hx
        rcases hx with hx | hx
        · rw [hx]
          exact mem_extremePoints_face_iff'.2 ⟨hc₁K₁, (mem_extremePoints_face_iff'.1 hc₁).2⟩
        · rw [mem_singleton_iff.1 hx]
          exact mem_extremePoints_face_iff'.2
            ⟨by rw [h]; exact hc₂K₂, (mem_extremePoints_face_iff'.1 hc₂).2⟩
      have hcardK₁ : (extremePoints ℝ (K₁ : Set E)).ncard = 2 :=
        (ncard_extremePoints_eq_rank_of_rank_le_two hH K₁ (by omega)).trans hK₁2
      have heq : ({c₁, c₂} : Set E) = extremePoints ℝ (K₁ : Set E) :=
        Set.eq_of_subset_of_ncard_le hsub (by rw [hcardK₁, Set.ncard_pair hc12])
          (Set.finite_of_ncard_ne_zero (by omega))
      exact eq_of_extremePoints_eq_of_rank_eq hH (by rw [hg2, hK₁2])
        (hgV.trans heq).symm
    have hfour := eq_of_edges_four hH hC3 hC4 hg2 hN2 hN'2 hK₁2 hK₂2 hgC hNC hN'C hK₁C hK₂C hgN
      hgN' (Ne.symm hK₁g) hNN' hNK₁ hN'K₁
    rcases hfour with h | h | h | h
    · exact hK₂g h
    · exact hNK₂ h.symm
    · exact hN'K₂ h.symm
    · exact hK12 h.symm

/-- **Clause (c), two facets through `a₁, a₂, w`** (`lem:square-cut`, Step 6): in the setting of
Step 6 there are two distinct facets `Z, Z'` containing `a₁, a₂, w`, and every facet containing
`a₁, a₂, w` is `Z` or `Z'`. The facet `G` with vertex set `{c, a₁, a₂, w}` of
`squareCut_exists_corner_facet` has four vertices (`c ∈ C` while `a₁, a₂, w ∉ C`), and exactly two
facets contain three of its vertices (`ncard_facets_through_triple_eq_two`). -/
theorem squareCut_exists_two_facets_apices (hH : PolytopeSet H)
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
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) :
    ∃ Z Z' : Face H, Z.rank = 4 ∧ Z'.rank = 4 ∧ Z ≠ Z' ∧
      a₁ ∈ (Z : Set E) ∧ a₂ ∈ (Z : Set E) ∧ w ∈ (Z : Set E) ∧
      a₁ ∈ (Z' : Set E) ∧ a₂ ∈ (Z' : Set E) ∧ w ∈ (Z' : Set E) ∧
      ∀ G : Face H, G.rank = 4 → a₁ ∈ (G : Set E) → a₂ ∈ (G : Set E) → w ∈ (G : Set E) →
        G = Z ∨ G = Z' := by
  classical
  obtain ⟨c, hcC, G, hG4, hGV⟩ := squareCut_exists_corner_facet hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12
    ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hw3 ha₁3 hC4
  have ha₁R₁ : a₁ ∈ (R₁ : Set E) := extremePoints_subset (hV₁ ▸ mem_insert _ _)
  have ha₂R₂ : a₂ ∈ (R₂ : Set E) := extremePoints_subset (hV₂ ▸ mem_insert _ _)
  have hw1 : w ≠ a₁ := fun h ↦ hwR₁ (h ▸ ha₁R₁)
  have hw2 : w ≠ a₂ := fun h ↦ hwR₂ (h ▸ ha₂R₂)
  have hca₁ : c ≠ a₁ := fun h ↦ ha₁C (h ▸ extremePoints_subset hcC)
  have hca₂ : c ≠ a₂ := fun h ↦ ha₂C (h ▸ extremePoints_subset hcC)
  have hcw : c ≠ w := fun h ↦ hwR₁ (hCR₁ (h ▸ extremePoints_subset hcC))
  have hcard : (extremePoints ℝ (G : Set E)).ncard = 4 := by
    rw [hGV, Set.ncard_insert_of_notMem (by simp [hca₁, hca₂, hcw]) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp [h12, hw1.symm]) (Set.toFinite _),
      Set.ncard_pair hw2.symm]
  have hmemG : ∀ x ∈ ({c, a₁, a₂, w} : Set E), x ∈ extremePoints ℝ (G : Set E) := fun x hx ↦
    hGV ▸ hx
  have h2 := ncard_facets_through_triple_eq_two hH h4 hG4 hcard (hmemG a₁ (by simp))
    (hmemG a₂ (by simp)) (hmemG w (by simp)) h12 hw1.symm hw2.symm
  obtain ⟨Z, Z', hZZ', hset⟩ := Set.ncard_eq_two.1 h2
  have hmem : ∀ G : Face H, (G.rank = 4 ∧ a₁ ∈ (G : Set E) ∧ a₂ ∈ (G : Set E) ∧ w ∈ (G : Set E)) ↔
      G ∈ ({Z, Z'} : Set (Face H)) := fun G ↦ by rw [← hset]; rfl
  have hZ := (hmem Z).2 (by simp)
  have hZ' := (hmem Z').2 (by simp)
  exact ⟨Z, Z', hZ.1, hZ'.1, hZZ', hZ.2.1, hZ.2.2.1, hZ.2.2.2, hZ'.2.1, hZ'.2.2.1, hZ'.2.2.2,
    fun G h4' h1 h2' h3 ↦ by simpa using (hmem G).1 ⟨h4', h1, h2', h3⟩⟩

end Setting

section Discarded

variable {C R₁ R₂ D : Face H} {a₁ a₂ w : E}

/-- **Clause (c), the facets of a discarded edge** (`lem:square-cut`, Step 3): in the setting (SC),
for an edge `D` of `C` such that neither `V(D) ∪ {a₁, a₂}` nor `V(D) ∪ {a₁, a₂, w}` is a facet vertex
set, both `V(D) ∪ {a₁, w}` and `V(D) ∪ {a₂, w}` are. This is the three-way clause of
`squareCut_edge_cases_left`, respectively `squareCut_edge_cases_right` (with `C ≤ R₂` from `hV₂`). -/
theorem squareCut_isFacetVertexSet_of_discarded (hH : PolytopeSet H)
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
    (hD2 : D.rank = 2) (hDC : D ≤ C)
    (hT : ¬IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}))
    (hTw : ¬IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w})) :
    IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, w}) ∧
      IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₂, w}) := by
  have ha₁ : a₁ ∈ extremePoints ℝ H := by rw [hVH]; simp
  have ha₂ : a₂ ∈ extremePoints ℝ H := by rw [hVH]; simp
  have hleft := (squareCut_edge_cases_left hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁ ha₁C ha₂C hV₁ hV₂
    hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hD2 hDC).1
  have hright := (squareCut_edge_cases_right hH h4 hC3 hR₁ hR₂ (le_of_hV₂ hH hV₂) hcov h12 ha₂
    ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hD2 hDC).1
  exact ⟨hleft.resolve_left hT |>.resolve_left hTw, hright.resolve_left hT |>.resolve_left hTw⟩

end Discarded

section Six

variable {C R₁ R₂ : Face H} {a₁ a₂ w : E}

/-- The vertex sets `V(N) ∪ S` and `V(N') ∪ S` of two distinct edges `N ≠ N'` of `C` and a set
`S ⊆ {a₁, a₂, w}` differ: the vertices of `C` are not in `S`, and distinct faces of equal rank have
distinct vertex sets. -/
private theorem union_ne_of_edges_ne (hH : PolytopeSet H) {N N' : Face H}
    {S : Set E} (hN2 : N.rank = 2) (hN'2 : N'.rank = 2) (hNN' : N ≠ N')
    (hS : ∀ x ∈ S, x ∉ (C : Set E)) (hNC : N ≤ C) (hN'C : N' ≤ C) :
    extremePoints ℝ (N : Set E) ∪ S ≠ extremePoints ℝ (N' : Set E) ∪ S := by
  intro h
  apply hNN'
  refine eq_of_extremePoints_eq_of_rank_eq hH (by rw [hN2, hN'2]) ?_
  ext x
  constructor
  · intro hx
    have : x ∈ extremePoints ℝ (N' : Set E) ∪ S := h ▸ Or.inl hx
    exact this.resolve_right fun hxS ↦ hS x hxS (hNC (extremePoints_subset hx))
  · intro hx
    have : x ∈ extremePoints ℝ (N : Set E) ∪ S := h ▸ Or.inl hx
    exact this.resolve_right fun hxS ↦ hS x hxS (hN'C (extremePoints_subset hx))

/-- **Clause (c), at least six facets through `w`** (`lem:square-cut`, Step 6): in the setting of
Step 6, at least six facets of `H` contain `w`. The six are `Z, Z'` of
`squareCut_exists_two_facets_apices` and, for the two discarded edges `N ≠ N'` of
`squareCut_exists_two_discarded`, the facets with vertex sets `V(N) ∪ {a₁, w}`, `V(N) ∪ {a₂, w}`,
`V(N') ∪ {a₁, w}`, `V(N') ∪ {a₂, w}` (`squareCut_isFacetVertexSet_of_discarded`). The first of each
pair misses `a₂` and the second misses `a₁`, while `Z, Z'` contain both; within a pair type the
vertex sets differ because `V(N) ≠ V(N')`. -/
theorem squareCut_six_le_natCard_facets_mem (hH : PolytopeSet H)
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
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) :
    6 ≤ Nat.card {G : Face H // G.rank = 4 ∧ w ∈ (G : Set E)} := by
  classical
  have hfin := hH.finite_face
  have ha₁ : a₁ ∈ extremePoints ℝ H := by rw [hVH]; simp
  have ha₂ : a₂ ∈ extremePoints ℝ H := by rw [hVH]; simp
  have hw : w ∈ extremePoints ℝ H := by rw [hVH]; simp
  have ha₁R₁ : a₁ ∈ (R₁ : Set E) := extremePoints_subset (hV₁ ▸ mem_insert _ _)
  have ha₂R₂ : a₂ ∈ (R₂ : Set E) := extremePoints_subset (hV₂ ▸ mem_insert _ _)
  have hw1 : w ≠ a₁ := fun h ↦ hwR₁ (h ▸ ha₁R₁)
  have hw2 : w ≠ a₂ := fun h ↦ hwR₂ (h ▸ ha₂R₂)
  have hwC : w ∉ (C : Set E) := fun h ↦ hwR₁ (hCR₁ h)
  obtain ⟨Z, Z', hZ4, hZ'4, hZZ', ha₁Z, ha₂Z, hwZ, ha₁Z', ha₂Z', hwZ', -⟩ :=
    squareCut_exists_two_facets_apices hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂
      ha₁R₂ ha₂R₁ hVH hw3 ha₁3 hC4
  obtain ⟨N, N', hNN', hN2, hN'2, hNC, hN'C, hN, hN'⟩ :=
    squareCut_exists_two_discarded hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂
      ha₁R₂ ha₂R₁ hVH ha₁3
  obtain ⟨⟨P, hP4, hPV⟩, ⟨Q, hQ4, hQV⟩⟩ :=
    squareCut_isFacetVertexSet_of_discarded hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂
      hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hN2 hNC hN.1 hN.2
  obtain ⟨⟨P', hP'4, hP'V⟩, ⟨Q', hQ'4, hQ'V⟩⟩ :=
    squareCut_isFacetVertexSet_of_discarded hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂
      hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hN'2 hN'C hN'.1 hN'.2
  -- `w` lies in each of the six
  have hwP : w ∈ (P : Set E) := extremePoints_subset (by rw [hPV]; simp)
  have hwQ : w ∈ (Q : Set E) := extremePoints_subset (by rw [hQV]; simp)
  have hwP' : w ∈ (P' : Set E) := extremePoints_subset (by rw [hP'V]; simp)
  have hwQ' : w ∈ (Q' : Set E) := extremePoints_subset (by rw [hQ'V]; simp)
  -- `a₁, a₂` are not vertices of an edge of `C`
  have hne : ∀ {K : Face H}, K ≤ C → ∀ x ∈ extremePoints ℝ (K : Set E),
      x ≠ a₁ ∧ x ≠ a₂ ∧ x ≠ w := fun hK x hx ↦
    ne_apices_of_mem_extremePoints_of_le ha₁C ha₂C hwC hK hx
  -- `P, P'` miss `a₂`; `Q, Q'` miss `a₁`
  have ha₂P : a₂ ∉ (P : Set E) := fun h ↦ by
    have : a₂ ∈ extremePoints ℝ (P : Set E) := mem_extremePoints_face_iff'.2 ⟨h, ha₂⟩
    rw [hPV] at this
    rcases this with h' | h' | h'
    · exact (hne hNC a₂ h').2.1 rfl
    · exact h12 h'.symm
    · exact hw2 h'.symm
  have ha₂P' : a₂ ∉ (P' : Set E) := fun h ↦ by
    have : a₂ ∈ extremePoints ℝ (P' : Set E) := mem_extremePoints_face_iff'.2 ⟨h, ha₂⟩
    rw [hP'V] at this
    rcases this with h' | h' | h'
    · exact (hne hN'C a₂ h').2.1 rfl
    · exact h12 h'.symm
    · exact hw2 h'.symm
  have ha₁Q : a₁ ∉ (Q : Set E) := fun h ↦ by
    have : a₁ ∈ extremePoints ℝ (Q : Set E) := mem_extremePoints_face_iff'.2 ⟨h, ha₁⟩
    rw [hQV] at this
    rcases this with h' | h' | h'
    · exact (hne hNC a₁ h').1 rfl
    · exact h12 h'
    · exact hw1 h'.symm
  have ha₁Q' : a₁ ∉ (Q' : Set E) := fun h ↦ by
    have : a₁ ∈ extremePoints ℝ (Q' : Set E) := mem_extremePoints_face_iff'.2 ⟨h, ha₁⟩
    rw [hQ'V] at this
    rcases this with h' | h' | h'
    · exact (hne hN'C a₁ h').1 rfl
    · exact h12 h'
    · exact hw1 h'.symm
  have ha₂Q : a₂ ∈ (Q : Set E) := extremePoints_subset (by rw [hQV]; simp)
  have ha₂Q' : a₂ ∈ (Q' : Set E) := extremePoints_subset (by rw [hQ'V]; simp)
  -- the six are distinct
  have hS₁ : ∀ x ∈ ({a₁, w} : Set E), x ∉ (C : Set E) := by
    intro x hx
    rcases hx with rfl | hx
    · exact ha₁C
    · rw [mem_singleton_iff] at hx; exact hx ▸ hwC
  have hS₂ : ∀ x ∈ ({a₂, w} : Set E), x ∉ (C : Set E) := by
    intro x hx
    rcases hx with rfl | hx
    · exact ha₂C
    · rw [mem_singleton_iff] at hx; exact hx ▸ hwC
  have hPP' : P ≠ P' :=
    ne_of_extremePoints_ne hPV hP'V (union_ne_of_edges_ne hH hN2 hN'2 hNN' hS₁ hNC hN'C)
  have hQQ' : Q ≠ Q' :=
    ne_of_extremePoints_ne hQV hQ'V (union_ne_of_edges_ne hH hN2 hN'2 hNN' hS₂ hNC hN'C)
  have hZP : Z ≠ P := fun h ↦ ha₂P (h ▸ ha₂Z)
  have hZP' : Z ≠ P' := fun h ↦ ha₂P' (h ▸ ha₂Z)
  have hZQ : Z ≠ Q := fun h ↦ ha₁Q (h ▸ ha₁Z)
  have hZQ' : Z ≠ Q' := fun h ↦ ha₁Q' (h ▸ ha₁Z)
  have hZ'P : Z' ≠ P := fun h ↦ ha₂P (h ▸ ha₂Z')
  have hZ'P' : Z' ≠ P' := fun h ↦ ha₂P' (h ▸ ha₂Z')
  have hZ'Q : Z' ≠ Q := fun h ↦ ha₁Q (h ▸ ha₁Z')
  have hZ'Q' : Z' ≠ Q' := fun h ↦ ha₁Q' (h ▸ ha₁Z')
  have hPQ : P ≠ Q := fun h ↦ ha₂P (h ▸ ha₂Q)
  have hPQ' : P ≠ Q' := fun h ↦ ha₂P (h ▸ ha₂Q')
  have hP'Q : P' ≠ Q := fun h ↦ ha₂P' (h ▸ ha₂Q)
  have hP'Q' : P' ≠ Q' := fun h ↦ ha₂P' (h ▸ ha₂Q')
  have hsub : ({Z, Z', P, Q, P', Q'} : Set (Face H)) ⊆
      {G : Face H | G.rank = 4 ∧ w ∈ (G : Set E)} := by
    intro G hG
    rcases hG with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hZ4, hwZ⟩
    · exact ⟨hZ'4, hwZ'⟩
    · exact ⟨hP4, hwP⟩
    · exact ⟨hQ4, hwQ⟩
    · exact ⟨hP'4, hwP'⟩
    · exact ⟨hQ'4, hwQ'⟩
  have hcard : ({Z, Z', P, Q, P', Q'} : Set (Face H)).ncard = 6 := by
    rw [Set.ncard_insert_of_notMem
        (by simp [hZZ', hZP, hZQ, hZP', hZQ']) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp [hZ'P, hZ'Q, hZ'P', hZ'Q']) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp [hPQ, hPP', hPQ']) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp [hP'Q.symm, hQQ']) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp [hP'Q']) (Set.toFinite _), Set.ncard_singleton]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hcard] at hle
  rw [← Nat.card_coe_set_eq] at hle
  exact hle

end Six

end PolytopeSet

end KalaiD5
