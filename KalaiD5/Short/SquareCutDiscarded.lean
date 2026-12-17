module

public import KalaiD5.Short.SquareCutCorners

@[expose] public section

/-!
# The square-cut setting, Step 5 (first half): a surviving corner and two discarded corners

Blueprint node `lem:square-cut` (Step 5, clause (b)); manuscript `kalai_d5_reduced.tex` L285–L287.

Setting: the hypotheses of `PolytopeSet.squareCut_corner_of_surviving` without the edge data
`D, D', c`. An edge of `C` is a face `D` of `H` of rank `2` with `D ≤ C`. Write
`T(D) = V(D) ∪ {a₁, a₂}` and `T^w(D) = V(D) ∪ {a₁, a₂, w}`. An edge is *surviving* if `T(D)` is a
facet vertex set, *on the cut* if `T^w(D)` is, and *discarded* if neither is (these words are for the
docstrings only; the statements spell the formulas out).

* `PolytopeSet.squareCut_exists_surviving`: if `w` misses at least three facets (the condition
  (SC2) at `w`), some edge of `C` is surviving. The facets missing `w` other than `R₁, R₂` have
  vertex set `T(D)` for an edge `D` (Step 1).
* `PolytopeSet.squareCut_exists_two_discarded`: if `a₁` misses at least three facets ((SC2) at
  `a₁`), there are two distinct discarded edges of `C`. A facet missing `a₁` is `R₂` or contains `w`,
  and then (Step 2) has vertex set `V(D) ∪ {a₂, w}` for an edge `D`; by the exclusivity clauses of
  `PolytopeSet.squareCut_edge_cases_right` this `D` is discarded, and `G ↦ D` is injective.

General four-polytope file: no dimension five, no central symmetry, no new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {H : Set E}

/-- **Step 5, surviving edge** (`lem:square-cut`, clause (b), `|S| ≥ 1`): in the setting (SC), if
`w` misses at least three facets of `H` (condition (SC2) at `w`), then some edge `D` of the
quadrilateral `C` has `V(D) ∪ {a₁, a₂}` a facet vertex set. A facet `G` missing `w`, other than
`R₁, R₂`, has `V(G) = V(D) ∪ {a₁, a₂}` for the edge `D` with `D = G ∩ C` (Step 1,
`extremePoints_facet_eq_of_notMem_of_squareCut`), so if no edge survives the facets missing `w` lie
in `{R₁, R₂}`. -/
theorem squareCut_exists_surviving (hH : PolytopeSet H)
    {C R₁ R₂ : Face H} {a₁ a₂ w : E}
    (hC3 : C.rank = 3) (hR₁ : R₁.rank = 4) (hR₂ : R₂.rank = 4)
    (hcov : ∀ R : Face H, R.rank = 4 → C ≤ R → R = R₁ ∨ R = R₂)
    (h12 : a₁ ≠ a₂) (ha₁C : a₁ ∉ (C : Set E)) (ha₂C : a₂ ∉ (C : Set E))
    (hV₁ : extremePoints ℝ (R₁ : Set E) = insert a₁ (extremePoints ℝ (C : Set E)))
    (hV₂ : extremePoints ℝ (R₂ : Set E) = insert a₂ (extremePoints ℝ (C : Set E)))
    (hVH : extremePoints ℝ H = extremePoints ℝ (C : Set E) ∪ {a₁, a₂, w})
    (hw3 : 3 ≤ Nat.card {G : Face H // G.rank = 4 ∧ w ∉ (G : Set E)}) :
    ∃ D : Face H, D.rank = 2 ∧ D ≤ C ∧
      IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}) := by
  by_contra hno
  push Not at hno
  have hsub : {G : Face H | G.rank = 4 ∧ w ∉ (G : Set E)} ⊆ {R₁, R₂} := by
    rintro G ⟨hG4, hwG⟩
    by_cases hG₁ : G = R₁
    · simp [hG₁]
    by_cases hG₂ : G = R₂
    · simp [hG₂]
    obtain ⟨D, hrk, hset, hV⟩ :=
      extremePoints_facet_eq_of_notMem_of_squareCut hH hC3 hR₁ hR₂ hcov h12 ha₁C ha₂C hV₁ hV₂
        hVH hG4 hG₁ hG₂ hwG
    refine absurd ⟨G, hG4, hV⟩ (hno D hrk fun x hx ↦ ?_)
    have hx' : x ∈ (D : Set E) := hx
    rw [hset] at hx'
    exact hx'.2
  have hcard : Nat.card {G : Face H // G.rank = 4 ∧ w ∉ (G : Set E)} =
      {G : Face H | G.rank = 4 ∧ w ∉ (G : Set E)}.ncard := Nat.card_coe_set_eq _
  have hle : {G : Face H | G.rank = 4 ∧ w ∉ (G : Set E)}.ncard ≤ ({R₁, R₂} : Set (Face H)).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : ({R₁, R₂} : Set (Face H)).ncard ≤ 2 := by
    refine (Set.ncard_insert_le _ _).trans ?_
    rw [Set.ncard_singleton]
  generalize Nat.card {G : Face H // G.rank = 4 ∧ w ∉ (G : Set E)} = n at hw3 hcard
  generalize {G : Face H | G.rank = 4 ∧ w ∉ (G : Set E)}.ncard = m at hcard hle
  generalize ({R₁, R₂} : Set (Face H)).ncard = k at hle h2
  omega

/-- **Step 5, two discarded edges** (`lem:square-cut`, clause (b), `|D| ≥ 2`): in the setting (SC),
if `a₁` misses at least three facets of `H` (condition (SC2) at `a₁`), then `C` has two distinct
edges `D, D'`, each with neither `V(D) ∪ {a₁, a₂}` nor `V(D) ∪ {a₁, a₂, w}` a facet vertex set.
A facet `G` missing `a₁` is `R₂` or contains `w` (Step 1), and then `V(G) = V(D) ∪ {a₂, w}` for an
edge `D` (Step 2); this `D` is discarded by the exclusivity clauses of
`squareCut_edge_cases_right`, and `G ↦ D` is injective since facets are determined by their vertex
sets (`eq_of_extremePoints_eq_of_rank_eq`). -/
theorem squareCut_exists_two_discarded (hH : PolytopeSet H)
    (h4 : finrank ℝ (vectorSpan ℝ H) = 4)
    {C R₁ R₂ : Face H} {a₁ a₂ w : E}
    (hC3 : C.rank = 3) (hR₁ : R₁.rank = 4) (hR₂ : R₂.rank = 4) (hCR₁ : C ≤ R₁)
    (hcov : ∀ R : Face H, R.rank = 4 → C ≤ R → R = R₁ ∨ R = R₂)
    (h12 : a₁ ≠ a₂)
    (ha₁C : a₁ ∉ (C : Set E)) (ha₂C : a₂ ∉ (C : Set E))
    (hV₁ : extremePoints ℝ (R₁ : Set E) = insert a₁ (extremePoints ℝ (C : Set E)))
    (hV₂ : extremePoints ℝ (R₂ : Set E) = insert a₂ (extremePoints ℝ (C : Set E)))
    (hwR₁ : w ∉ (R₁ : Set E)) (hwR₂ : w ∉ (R₂ : Set E))
    (ha₁R₂ : a₁ ∉ (R₂ : Set E)) (ha₂R₁ : a₂ ∉ (R₁ : Set E))
    (hVH : extremePoints ℝ H = extremePoints ℝ (C : Set E) ∪ {a₁, a₂, w})
    (ha₁3 : 3 ≤ Nat.card {G : Face H // G.rank = 4 ∧ a₁ ∉ (G : Set E)}) :
    ∃ D D' : Face H, D ≠ D' ∧ D.rank = 2 ∧ D'.rank = 2 ∧ D ≤ C ∧ D' ≤ C ∧
      (¬IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}) ∧
        ¬IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w})) ∧
      (¬IsFacetVertexSet H (extremePoints ℝ (D' : Set E) ∪ {a₁, a₂}) ∧
        ¬IsFacetVertexSet H (extremePoints ℝ (D' : Set E) ∪ {a₁, a₂, w})) := by
  classical
  have ha₂ : a₂ ∈ extremePoints ℝ H := by rw [hVH]; simp
  have hCR₂ : C ≤ R₂ := by
    have h : (C : Set E) ⊆ R₂ :=
      calc (C : Set E) = convexHull ℝ (extremePoints ℝ (C : Set E)) :=
            (C.isFaceOf.polytopeSet hH).convexHull_extremePoints.symm
        _ ⊆ convexHull ℝ (extremePoints ℝ (R₂ : Set E)) :=
            convexHull_mono (by rw [hV₂]; exact subset_insert _ _)
        _ = R₂ := (R₂.isFaceOf.polytopeSet hH).convexHull_extremePoints
    exact h
  have ha₁R₁ : a₁ ∈ (R₁ : Set E) := extremePoints_subset (hV₁ ▸ mem_insert _ _)
  -- the facets missing `a₁` other than `R₂` give discarded edges
  have key : ∀ G : Face H, G.rank = 4 → a₁ ∉ (G : Set E) → G ≠ R₂ →
      ∃ D : Face H, D.rank = 2 ∧ D ≤ C ∧
        extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₂, w} ∧
        ¬IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}) ∧
        ¬IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w}) := by
    intro G hG4 ha₁G hG₂
    have hG₁ : G ≠ R₁ := fun h ↦ ha₁G (h ▸ ha₁R₁)
    have ha₁V : a₁ ∉ extremePoints ℝ (G : Set E) := fun h ↦ ha₁G (extremePoints_subset h)
    by_cases hwG : w ∈ (G : Set E)
    · obtain ⟨D, hset, hcases⟩ :=
        extremePoints_facet_eq_of_mem_of_squareCut hH hC3 hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁
          hwR₂ hVH hG4 hwG
      rcases hcases with ⟨hrk, h | h | h⟩ | ⟨-, h⟩
      · exact absurd (h ▸ (by simp : a₁ ∈ extremePoints ℝ (D : Set E) ∪ {a₁, w})) ha₁V
      · have hDC : D ≤ C := fun x hx ↦ by
          have hx' : x ∈ (D : Set E) := hx
          rw [hset] at hx'
          exact hx'.2
        have hcases := squareCut_edge_cases_right hH h4 hC3 hR₁ hR₂ hCR₂ hcov h12 ha₂ ha₁C ha₂C
          hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hrk hDC
        have hW : IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₂, w}) := ⟨G, hG4, h⟩
        exact ⟨D, hrk, hDC, h, fun hT ↦ hcases.2.2.1 ⟨hT, hW⟩, fun hT ↦ hcases.2.2.2 ⟨hT, hW⟩⟩
      · exact absurd (h ▸ (by simp : a₁ ∈ extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w})) ha₁V
      · exact absurd (h ▸ (by simp : a₁ ∈ extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w})) ha₁V
    · obtain ⟨D, hrk, hset, hV⟩ :=
        extremePoints_facet_eq_of_notMem_of_squareCut hH hC3 hR₁ hR₂ hcov h12 ha₁C ha₂C hV₁ hV₂
          hVH hG4 hG₁ hG₂ hwG
      exact absurd (hV ▸ (by simp : a₁ ∈ extremePoints ℝ (D : Set E) ∪ {a₁, a₂})) ha₁V
  -- injectivity and counting
  set S' : Set (Face H) := {G | G.rank = 4 ∧ a₁ ∉ (G : Set E) ∧ G ≠ R₂} with hS'
  set Disc : Set (Face H) := {D | D.rank = 2 ∧ D ≤ C ∧
    ¬IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}) ∧
    ¬IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w})} with hDisc
  have := hH.finite_face
  have hfin : Disc.Finite := Set.toFinite _
  have hex : ∀ G ∈ S', ∃ D : Face H, D ∈ Disc ∧
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₂, w} := by
    rintro G ⟨hG4, ha₁G, hG₂⟩
    obtain ⟨D, hrk, hDC, hV, hT, hTw⟩ := key G hG4 ha₁G hG₂
    exact ⟨D, ⟨hrk, hDC, hT, hTw⟩, hV⟩
  choose! f hfD hfV using hex
  have hinj : Set.InjOn f S' := by
    intro G hG G' hG' hff
    refine eq_of_extremePoints_eq_of_rank_eq hH (by rw [hG.1, hG'.1]) ?_
    rw [hfV G hG, hfV G' hG', hff]
  have hcardS' : S'.ncard ≤ Disc.ncard :=
    Set.ncard_le_ncard_of_injOn f (fun G hG ↦ hfD G hG) hinj hfin
  have hsub : {G : Face H | G.rank = 4 ∧ a₁ ∉ (G : Set E)} ⊆ insert R₂ S' := by
    rintro G ⟨hG4, ha₁G⟩
    by_cases hG₂ : G = R₂
    · exact Or.inl hG₂
    · exact Or.inr ⟨hG4, ha₁G, hG₂⟩
  have hcard : Nat.card {G : Face H // G.rank = 4 ∧ a₁ ∉ (G : Set E)} =
      {G : Face H | G.rank = 4 ∧ a₁ ∉ (G : Set E)}.ncard := Nat.card_coe_set_eq _
  have hle : {G : Face H | G.rank = 4 ∧ a₁ ∉ (G : Set E)}.ncard ≤ (insert R₂ S').ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hins : (insert R₂ S').ncard ≤ S'.ncard + 1 := Set.ncard_insert_le _ _
  have h2 : 1 < Disc.ncard := by
    generalize Nat.card {G : Face H // G.rank = 4 ∧ a₁ ∉ (G : Set E)} = n at ha₁3 hcard
    generalize {G : Face H | G.rank = 4 ∧ a₁ ∉ (G : Set E)}.ncard = m at hcard hle
    generalize (insert R₂ S').ncard = k at hle hins
    generalize S'.ncard = l at hins hcardS'
    generalize Disc.ncard = d at hcardS' ⊢
    omega
  obtain ⟨D, D', hD, hD', hne⟩ :=(Set.one_lt_ncard_iff hfin).1 h2
  exact ⟨D, D', hne, hD.1, hD'.1, hD.2.1, hD'.2.1, hD.2.2, hD'.2.2⟩

end PolytopeSet

end KalaiD5
