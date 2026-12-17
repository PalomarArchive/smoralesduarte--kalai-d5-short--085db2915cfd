module

public import KalaiD5.Short.SquareCutApices

@[expose] public section

/-!
# The square-cut setting, clause (a): the facet vertex sets of `H`

Blueprint node `lem:square-cut` (clause (a), Steps 1–4); manuscript `kalai_d5_reduced.tex`
L283–L288; blueprint `smallcounts.tex`, proof of `lem:square-cut`, Steps 1–4.

Setting: the hypotheses (SC) of `PolytopeSet.squareCut_six_le_natCard_facets_mem` without the two
conditions (SC2), together with the uniqueness of the quadrilateral `hquad` (a conjunct of
`PolytopeSet.exists_squareCut_labels`). Write `V(X)` for `extremePoints ℝ X`. An *edge* of `C` is a
face `D` of `H` of rank `2` with `D ≤ C`. The edges are split, as in Step 3, into
* `S`: the edges with `V(D) ∪ {a₁, a₂}` a facet vertex set (surviving strictly),
* `O`: the edges with `V(D) ∪ {a₁, a₂, w}` a facet vertex set (on the cut),
* `Dd`: the remaining edges (discarded),

and `𝓑` is the set of vertices `c` of `C` lying on an edge in `S` and on an edge in `Dd`. These sets
are written inline (no new definitions).

* `PolytopeSet.squareCut_isFacetVertexSet_corner_iff` (Step 4): for a vertex `c` of `C`,
  `{c, a₁, a₂, w}` is a facet vertex set iff `c ∈ 𝓑`.
* `PolytopeSet.squareCut_isFacetVertexSet_iff` (clause (a)): the facet vertex sets are exactly
  `V(R₁)`, `V(R₂)`, `V(D) ∪ {a₁, a₂}` (`D ∈ S`), `V(D) ∪ {a₁, a₂, w}` (`D ∈ O`),
  `V(D) ∪ {a₁, w}` and `V(D) ∪ {a₂, w}` (`D ∈ Dd`), and `{c, a₁, a₂, w}` (`c ∈ 𝓑`).

The count `f₃(H) = 2 + |S| + |O| + 2|Dd| + |𝓑|` is not proved here; it is
`PolytopeSet.squareCut_natCard_facets_eq` in `KalaiD5/Short/SquareCutFacetCount.lean`.
General four-polytope file: no dimension five, no central symmetry, no new definitions.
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

/-- `C ≤ R₂` when the vertices of `R₂` are those of `C` and `a₂`. -/
private theorem le_of_extremePoints_eq_insert (hH : PolytopeSet H) {C R₂ : Face H} {a₂ : E}
    (hV₂ : extremePoints ℝ (R₂ : Set E) = insert a₂ (extremePoints ℝ (C : Set E))) : C ≤ R₂ := by
  have h : (C : Set E) ⊆ R₂ :=
    calc (C : Set E) = convexHull ℝ (extremePoints ℝ (C : Set E)) :=
          (C.isFaceOf.polytopeSet hH).convexHull_extremePoints.symm
      _ ⊆ convexHull ℝ (extremePoints ℝ (R₂ : Set E)) :=
          convexHull_mono (by rw [hV₂]; exact subset_insert _ _)
      _ = R₂ := (R₂.isFaceOf.polytopeSet hH).convexHull_extremePoints
  exact h

/-- A three-face `C` has two distinct edges through each of its vertices `c`
(`Face.ncard_Ioo_eq_two` for `{c} < C`, ranks `1` and `3`). -/
private theorem exists_two_edges_of_mem (hH : PolytopeSet H) {C : Face H} (hC3 : C.rank = 3)
    {c : E} (hc : c ∈ extremePoints ℝ H) (hcC : c ∈ (C : Set E)) :
    ∃ D D' : Face H, D.rank = 2 ∧ D'.rank = 2 ∧ D ≤ C ∧ D' ≤ C ∧ D ≠ D' ∧
      c ∈ (D : Set E) ∧ c ∈ (D' : Set E) := by
  set V : Face H := Face.ofExtremePoint hc with hVdef
  have hV1 : V.rank = 1 := Face.rank_ofExtremePoint hc
  have hVC : V ≤ C := (Face.ofExtremePoint_le_iff hc C).2 hcC
  obtain ⟨hIoo, hrk⟩ := Face.ncard_Ioo_eq_two hH hVC (by omega)
  obtain ⟨x, y, hxy, hxy'⟩ := Set.ncard_eq_two.1 hIoo
  have hmem : ∀ K ∈ Set.Ioo V C, K.rank = 2 ∧ K ≤ C ∧ c ∈ (K : Set E) := fun K hK ↦
    ⟨by have := hrk K hK; omega, hK.2.le, (Face.ofExtremePoint_le_iff hc K).1 hK.1.le⟩
  obtain ⟨hx2, hxC, hcx⟩ := hmem x (by rw [hxy']; simp)
  obtain ⟨hy2, hyC, hcy⟩ := hmem y (by rw [hxy']; simp)
  exact ⟨x, y, hx2, hy2, hxC, hyC, hxy, hcx, hcy⟩

section Setting

variable {C R₁ R₂ : Face H} {a₁ a₂ w : E}

/-- **Step 4, the facets `B(c)`** (`lem:square-cut` (a), Step 4 (i)–(iii)): in the setting (SC), for a
vertex `c` of the quadrilateral `C`, `B(c) = {c, a₁, a₂, w}` is a facet vertex set iff `c ∈ 𝓑`, i.e.
`c` lies on an edge `D` of `C` with `V(D) ∪ {a₁, a₂}` a facet vertex set (`D ∈ S`) and on an edge
`D'` of `C` with neither `V(D') ∪ {a₁, a₂}` nor `V(D') ∪ {a₁, a₂, w}` a facet vertex set
(`D' ∈ Dd`). With `D ≠ D'` the two edges of `C` at `c` (`exists_two_edges_of_mem`; every edge of
`C` at `c` is one of them by `eq_or_eq_of_rank_eq_two_of_mem`): if `D ∈ S` use
`squareCut_corner_of_surviving`; if `D ∈ Dd` use `squareCut_corner_of_discarded`; if `D ∈ O`, then
`D' ∈ O` is impossible (`squareCut_not_on_cut_and_on_cut`) and the other cases are the previous ones
with `D, D'` swapped, both giving that `B(c)` is not a facet vertex set. -/
theorem squareCut_isFacetVertexSet_corner_iff (hH : PolytopeSet H)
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
    (hquad : ∀ C' : Face H, C'.rank = 3 → C' ≠ C → (extremePoints ℝ (C' : Set E)).ncard = 3)
    {c : E} (hc : c ∈ extremePoints ℝ (C : Set E)) :
    IsFacetVertexSet H {c, a₁, a₂, w} ↔
      c ∈ {x : E | x ∈ extremePoints ℝ (C : Set E) ∧ ∃ D D' : Face H,
        D ∈ {K : Face H | K.rank = 2 ∧ K ≤ C ∧
          IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂})} ∧
        D' ∈ {K : Face H | K.rank = 2 ∧ K ≤ C ∧
          ¬IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂}) ∧
          ¬IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂, w})} ∧
        x ∈ (D : Set E) ∧ x ∈ (D' : Set E)} := by
  have ha₁ : a₁ ∈ extremePoints ℝ H := by rw [hVH]; simp
  have ha₂ : a₂ ∈ extremePoints ℝ H := by rw [hVH]; simp
  have hcH : c ∈ extremePoints ℝ H := by rw [hVH]; exact Or.inl hc
  have hcC : c ∈ (C : Set E) := extremePoints_subset hc
  obtain ⟨D, D', hD2, hD'2, hDC, hD'C, hDD', hcD, hcD'⟩ := exists_two_edges_of_mem hH hC3 hcH hcC
  have hedge : ∀ K : Face H, K.rank = 2 → K ≤ C → c ∈ (K : Set E) → K = D ∨ K = D' :=
    fun K hK2 hKC hcK ↦
      eq_or_eq_of_rank_eq_two_of_mem hH hC3 hD2 hD'2 hK2 hDC hD'C hKC hDD' hcH hcD hcD' hcK
  simp only [Set.mem_ofPred_eq]
  by_cases hT : IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂})
  · -- `D ∈ S`: Step 4 (i)
    rw [squareCut_corner_of_surviving hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁ ha₂ ha₁C ha₂C hV₁ hV₂
      hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hD2 hD'2 hDC hD'C hDD' hcH hcD hcD' hT]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hc, D, D', ⟨hD2, hDC, hT⟩, ⟨hD'2, hD'C, h1, h2⟩, hcD, hcD'⟩
    · rintro ⟨-, E₁, E₂, -, ⟨hE₂2, hE₂C, h1, h2⟩, -, hcE₂⟩
      rcases hedge E₂ hE₂2 hE₂C hcE₂ with rfl | rfl
      · exact absurd hT h1
      · exact ⟨h1, h2⟩
  by_cases hTw : IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w})
  · -- `D ∈ O`: `B(c)` is not a facet vertex set, and `c ∉ 𝓑`
    have hnot : ¬IsFacetVertexSet H {c, a₁, a₂, w} := by
      intro hB
      by_cases hT' : IsFacetVertexSet H (extremePoints ℝ (D' : Set E) ∪ {a₁, a₂})
      · exact ((squareCut_corner_of_surviving hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁ ha₂ ha₁C ha₂C
          hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hD'2 hD2 hD'C hDC hDD'.symm hcH hcD' hcD hT').1
          hB).2 hTw
      by_cases hTw' : IsFacetVertexSet H (extremePoints ℝ (D' : Set E) ∪ {a₁, a₂, w})
      · exact squareCut_not_on_cut_and_on_cut hH hquad hCR₁ h12 ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂
          hD2 hD'2 hDC hD'C hDD' hcH hcD hcD' ⟨hTw, hTw'⟩
      · exact hT ((squareCut_corner_of_discarded hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁ ha₁C ha₂C
          hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hD'2 hD2 hD'C hDC hDD'.symm hcH hcD' hcD hT'
          hTw').1 hB)
    refine iff_of_false hnot ?_
    rintro ⟨-, E₁, E₂, ⟨hE₁2, hE₁C, h1⟩, ⟨hE₂2, hE₂C, h2, h3⟩, hcE₁, hcE₂⟩
    rcases hedge E₁ hE₁2 hE₁C hcE₁ with rfl | rfl
    · exact hT h1
    rcases hedge E₂ hE₂2 hE₂C hcE₂ with rfl | rfl
    · exact h3 hTw
    · exact h2 h1
  · -- `D ∈ Dd`: Step 4 (ii)
    rw [squareCut_corner_of_discarded hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁ ha₁C ha₂C hV₁ hV₂
      hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hD2 hD'2 hDC hD'C hDD' hcH hcD hcD' hT hTw]
    constructor
    · intro h
      exact ⟨hc, D', D, ⟨hD'2, hD'C, h⟩, ⟨hD2, hDC, hT, hTw⟩, hcD', hcD⟩
    · rintro ⟨-, E₁, -, ⟨hE₁2, hE₁C, h1⟩, -, hcE₁, -⟩
      rcases hedge E₁ hE₁2 hE₁C hcE₁ with rfl | rfl
      · exact absurd h1 hT
      · exact h1

/-- **Clause (a), the facet vertex sets** (`lem:square-cut` (a), Steps 1–4): in the setting (SC), a
set `X` is a facet vertex set of `H` iff it is one of `V(R₁)`, `V(R₂)`, `V(D) ∪ {a₁, a₂}` for
`D ∈ S`, `V(D) ∪ {a₁, a₂, w}` for `D ∈ O`, `V(D) ∪ {a₁, w}` or `V(D) ∪ {a₂, w}` for `D ∈ Dd`, and
`{c, a₁, a₂, w}` for `c ∈ 𝓑` (the sets `S, O, Dd, 𝓑` written inline as in
`squareCut_isFacetVertexSet_corner_iff`). A facet other than `R₁, R₂` meets `C` in an edge or a
vertex (Steps 1–2, `extremePoints_facet_eq_of_notMem_of_squareCut` and
`extremePoints_facet_eq_of_mem_of_squareCut`); a facet with vertex set `V(D) ∪ {aᵢ, w}` puts `D` in
`Dd` by the exclusivity clauses of `squareCut_edge_cases_left` and `squareCut_edge_cases_right`, and
the vertex case is `squareCut_isFacetVertexSet_corner_iff`. Conversely the sets for `Dd` are facet
vertex sets by `squareCut_isFacetVertexSet_of_discarded`. -/
theorem squareCut_isFacetVertexSet_iff (hH : PolytopeSet H)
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
    (hquad : ∀ C' : Face H, C'.rank = 3 → C' ≠ C → (extremePoints ℝ (C' : Set E)).ncard = 3)
    (X : Set E) :
    IsFacetVertexSet H X ↔
      X = extremePoints ℝ (R₁ : Set E) ∨ X = extremePoints ℝ (R₂ : Set E) ∨
      (∃ D ∈ {K : Face H | K.rank = 2 ∧ K ≤ C ∧
          IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂})},
        X = extremePoints ℝ (D : Set E) ∪ {a₁, a₂}) ∨
      (∃ D ∈ {K : Face H | K.rank = 2 ∧ K ≤ C ∧
          IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂, w})},
        X = extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w}) ∨
      (∃ D ∈ {K : Face H | K.rank = 2 ∧ K ≤ C ∧
          ¬IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂}) ∧
          ¬IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂, w})},
        X = extremePoints ℝ (D : Set E) ∪ {a₁, w} ∨ X = extremePoints ℝ (D : Set E) ∪ {a₂, w}) ∨
      (∃ c ∈ {x : E | x ∈ extremePoints ℝ (C : Set E) ∧ ∃ D D' : Face H,
          D ∈ {K : Face H | K.rank = 2 ∧ K ≤ C ∧
            IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂})} ∧
          D' ∈ {K : Face H | K.rank = 2 ∧ K ≤ C ∧
            ¬IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂}) ∧
            ¬IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂, w})} ∧
          x ∈ (D : Set E) ∧ x ∈ (D' : Set E)},
        X = {c, a₁, a₂, w}) := by
  have ha₁ : a₁ ∈ extremePoints ℝ H := by rw [hVH]; simp
  have ha₂ : a₂ ∈ extremePoints ℝ H := by rw [hVH]; simp
  have hCR₂ : C ≤ R₂ := le_of_extremePoints_eq_insert hH hV₂
  have hcorner := fun {c : E} (hc : c ∈ extremePoints ℝ (C : Set E)) ↦
    squareCut_isFacetVertexSet_corner_iff hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂
      hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hquad hc
  constructor
  · rintro ⟨G, hG4, rfl⟩
    by_cases hG₁ : G = R₁
    · exact Or.inl (hG₁ ▸ rfl)
    by_cases hG₂ : G = R₂
    · exact Or.inr (Or.inl (hG₂ ▸ rfl))
    right; right
    by_cases hwG : w ∈ (G : Set E)
    · -- Step 2
      obtain ⟨K, hset, hcases⟩ :=
        extremePoints_facet_eq_of_mem_of_squareCut hH hC3 hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁
          hwR₂ hVH hG4 hwG
      have hKC : K ≤ C := fun x hx ↦ by
        have : x ∈ (K : Set E) := hx
        rw [hset] at this
        exact this.2
      rcases hcases with ⟨hK2, h | h | h⟩ | ⟨hK1, h⟩
      · -- `V(G) = W₁(K)`: `K ∈ Dd`
        have hW : IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, w}) := ⟨G, hG4, h⟩
        obtain ⟨-, -, hTW, hTwW⟩ := squareCut_edge_cases_left hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁
          ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hK2 hKC
        exact Or.inr (Or.inr (Or.inl ⟨K, ⟨hK2, hKC, fun hT ↦ hTW ⟨hT, hW⟩,
          fun hTw ↦ hTwW ⟨hTw, hW⟩⟩, Or.inl h⟩))
      · -- `V(G) = W₂(K)`: `K ∈ Dd`
        have hW : IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₂, w}) := ⟨G, hG4, h⟩
        obtain ⟨-, -, hTW, hTwW⟩ := squareCut_edge_cases_right hH h4 hC3 hR₁ hR₂ hCR₂ hcov h12
          ha₂ ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hK2 hKC
        exact Or.inr (Or.inr (Or.inl ⟨K, ⟨hK2, hKC, fun hT ↦ hTW ⟨hT, hW⟩,
          fun hTw ↦ hTwW ⟨hTw, hW⟩⟩, Or.inr h⟩))
      · -- `V(G) = T^w(K)`: `K ∈ O`
        exact Or.inr (Or.inl ⟨K, ⟨hK2, hKC, ⟨G, hG4, h⟩⟩, h⟩)
      · -- `G ∩ C` is a vertex `c` of `C`: `V(G) = B(c)`
        obtain ⟨c, hc⟩ := Set.ncard_eq_one.1
          ((ncard_extremePoints_eq_rank_of_rank_le_two hH K (by omega)).trans hK1)
        have hcK : c ∈ extremePoints ℝ (K : Set E) := by rw [hc]; rfl
        obtain ⟨hcK', hcH⟩ := mem_extremePoints_face_iff''.1 hcK
        have hcC : c ∈ extremePoints ℝ (C : Set E) :=
          mem_extremePoints_face_iff''.2 ⟨hKC hcK', hcH⟩
        have hGB : extremePoints ℝ (G : Set E) = {c, a₁, a₂, w} := by
          rw [h, hc, Set.singleton_union]
        refine Or.inr (Or.inr (Or.inr ⟨c, (hcorner hcC).1 ⟨G, hG4, hGB⟩, hGB⟩))
    · -- Step 1: `V(G) = T(K)`, `K ∈ S`
      obtain ⟨K, hK2, hset, h⟩ :=
        extremePoints_facet_eq_of_notMem_of_squareCut hH hC3 hR₁ hR₂ hcov h12 ha₁C ha₂C hV₁ hV₂
          hVH hG4 hG₁ hG₂ hwG
      have hKC : K ≤ C := fun x hx ↦ by
        have : x ∈ (K : Set E) := hx
        rw [hset] at this
        exact this.2
      exact Or.inl ⟨K, ⟨hK2, hKC, ⟨G, hG4, h⟩⟩, h⟩
  · rintro (rfl | rfl | ⟨D, ⟨-, -, hT⟩, rfl⟩ | ⟨D, ⟨-, -, hTw⟩, rfl⟩ |
      ⟨D, ⟨hD2, hDC, hT, hTw⟩, rfl | rfl⟩ | ⟨c, hcB, rfl⟩)
    · exact ⟨R₁, hR₁, rfl⟩
    · exact ⟨R₂, hR₂, rfl⟩
    · exact hT
    · exact hTw
    · exact (squareCut_isFacetVertexSet_of_discarded hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C
        hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hD2 hDC hT hTw).1
    · exact (squareCut_isFacetVertexSet_of_discarded hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C
        hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hD2 hDC hT hTw).2
    · exact (hcorner hcB.1).2 hcB

end Setting

end PolytopeSet

end KalaiD5
