module

public import KalaiD5.Short.SquareCutFacetCases

@[expose] public section

/-!
# The square-cut setting, Step 4: the facets `B(c)` at a vertex of the quadrilateral

Blueprint node `lem:square-cut` (Step 4); manuscript `kalai_d5_reduced.tex` L283–L288.

Setting: the hypotheses of `PolytopeSet.squareCut_edge_cases_left` (the conjuncts of the conclusion
of `PolytopeSet.exists_squareCut_labels`) together with the uniqueness of the quadrilateral
(`hquad`), and two distinct edges `D ≠ D'` of `C` at a vertex `c` of `H`. Write
`T(D) = V(D) ∪ {a₁, a₂}`, `T^w(D) = V(D) ∪ {a₁, a₂, w}` and `B(c) = {c, a₁, a₂, w}`.

* `PolytopeSet.squareCut_corner_of_surviving` (i): if `T(D)` is a facet vertex set, then `B(c)` is
  one iff neither `T(D')` nor `T^w(D')` is.
* `PolytopeSet.squareCut_corner_of_discarded` (ii): if neither `T(D)` nor `T^w(D)` is a facet vertex
  set, then `B(c)` is one iff `T(D')` is.
* `PolytopeSet.squareCut_not_on_cut_and_on_cut` (iii): `T^w(D)` and `T^w(D')` are not both facet
  vertex sets.

The setting helpers (`exists_twoFace_of_ncard_eq_four`, `ncard_facets_through_triple_eq_two`,
`eq_or_eq_of_rank_eq_two_of_mem`, `exists_mem_extremePoints_notMem`,
`squareCut_facet_cases_of_mem`, `ncard_union_pair_eq_four`, `eq_of_extremePoints_eq_of_rank_eq`,
`ne_of_extremePoints_ne`) are in `KalaiD5/Short/SquareCutFacetCases.lean`, which this file imports.

The route is the one of the blueprint: a facet with four vertices is a tetrahedron, so three of its
vertices lie in a two-face (`exists_twoFace_of_ncard_eq_four`); exactly two facets contain it
(`Face.ncard_covers_eq_two_of_rank_add_two`, `ncard_facets_through_triple_eq_two`); the facets
through a vertex `c` of `C` are listed by Steps 1–2 and `eq_or_eq_of_mem_of_rank_eq_two`
(the edges of `C` at `c` are exactly `D` and `D'`).

General four-polytope file: no dimension five, no central symmetry, no new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {H : Set E}

/-- A vertex of a face `G` of `H` is a vertex of `H` lying in `G`. -/
private theorem mem_extremePoints_iff_face {G : Face H} {x : E} :
    x ∈ extremePoints ℝ (G : Set E) ↔ x ∈ (G : Set E) ∧ x ∈ extremePoints ℝ H := by
  have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ H :=
    G.isFaceOf.extremePoints_eq
  rw [h]
  rfl

/-! ### The three cases -/

/-- **Step 4 (i)** (`lem:square-cut`): in the setting (SC), let `D ≠ D'` be the two edges of the
quadrilateral `C` at a vertex `c`. If `T(D) = V(D) ∪ {a₁, a₂}` is a facet vertex set, then
`B(c) = {c, a₁, a₂, w}` is one iff neither `T(D')` nor `T^w(D')` is.
The facets through `a₁, a₂, c` are exactly two (`ncard_facets_through_triple_eq_two`, `T(D)` has
four vertices), and are among `T(D), T(D'), T^w(D), T^w(D'), B(c)` (`squareCut_facet_cases_of_mem`);
`T^w(D)` is excluded by `squareCut_edge_cases_left`. -/
theorem squareCut_corner_of_surviving (hH : PolytopeSet H)
    (h4 : finrank ℝ (vectorSpan ℝ H) = 4)
    {C R₁ R₂ D D' : Face H} {a₁ a₂ w c : E}
    (hC3 : C.rank = 3) (hR₁ : R₁.rank = 4) (hR₂ : R₂.rank = 4) (hCR₁ : C ≤ R₁)
    (hcov : ∀ R : Face H, R.rank = 4 → C ≤ R → R = R₁ ∨ R = R₂)
    (h12 : a₁ ≠ a₂) (ha₁ : a₁ ∈ extremePoints ℝ H) (ha₂ : a₂ ∈ extremePoints ℝ H)
    (ha₁C : a₁ ∉ (C : Set E)) (ha₂C : a₂ ∉ (C : Set E))
    (hV₁ : extremePoints ℝ (R₁ : Set E) = insert a₁ (extremePoints ℝ (C : Set E)))
    (hV₂ : extremePoints ℝ (R₂ : Set E) = insert a₂ (extremePoints ℝ (C : Set E)))
    (hwR₁ : w ∉ (R₁ : Set E)) (hwR₂ : w ∉ (R₂ : Set E))
    (ha₁R₂ : a₁ ∉ (R₂ : Set E)) (ha₂R₁ : a₂ ∉ (R₁ : Set E))
    (hVH : extremePoints ℝ H = extremePoints ℝ (C : Set E) ∪ {a₁, a₂, w})
    (hD2 : D.rank = 2) (hD'2 : D'.rank = 2) (hDC : D ≤ C) (hD'C : D' ≤ C) (hDD' : D ≠ D')
    (hc : c ∈ extremePoints ℝ H) (hcD : c ∈ (D : Set E)) (hcD' : c ∈ (D' : Set E)) :
    IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}) →
      (IsFacetVertexSet H {c, a₁, a₂, w} ↔
        ¬ IsFacetVertexSet H (extremePoints ℝ (D' : Set E) ∪ {a₁, a₂}) ∧
          ¬ IsFacetVertexSet H (extremePoints ℝ (D' : Set E) ∪ {a₁, a₂, w})) := by
  rintro ⟨G₀, hG₀4, hG₀V⟩
  -- basic facts
  have hVDC : ∀ y ∈ extremePoints ℝ (D : Set E), y ∈ (C : Set E) :=
    fun y hy ↦ hDC (extremePoints_subset hy)
  have hVD'C : ∀ y ∈ extremePoints ℝ (D' : Set E), y ∈ (C : Set E) :=
    fun y hy ↦ hD'C (extremePoints_subset hy)
  have hcVD : c ∈ extremePoints ℝ (D : Set E) := mem_extremePoints_iff_face.2 ⟨hcD, hc⟩
  have hcVD' : c ∈ extremePoints ℝ (D' : Set E) := mem_extremePoints_iff_face.2 ⟨hcD', hc⟩
  have hcC : c ∈ (C : Set E) := hDC hcD
  have hwC : w ∉ (C : Set E) := fun h ↦ hwR₁ (hCR₁ h)
  have ha₁R₁ : a₁ ∈ (R₁ : Set E) := extremePoints_subset (hV₁ ▸ mem_insert _ _)
  have ha₂R₂ : a₂ ∈ (R₂ : Set E) := extremePoints_subset (hV₂ ▸ mem_insert _ _)
  have hw1 : w ≠ a₁ := fun h ↦ hwR₁ (h ▸ ha₁R₁)
  have hw2 : w ≠ a₂ := fun h ↦ hwR₂ (h ▸ ha₂R₂)
  have hc1 : c ≠ a₁ := fun h ↦ ha₁C (h ▸ hcC)
  have hc2 : c ≠ a₂ := fun h ↦ ha₂C (h ▸ hcC)
  have hcw : c ≠ w := fun h ↦ hwC (h ▸ hcC)
  have hna₁D : a₁ ∉ extremePoints ℝ (D : Set E) := fun h ↦ ha₁C (hVDC _ h)
  have hna₂D : a₂ ∉ extremePoints ℝ (D : Set E) := fun h ↦ ha₂C (hVDC _ h)
  have hna₁D' : a₁ ∉ extremePoints ℝ (D' : Set E) := fun h ↦ ha₁C (hVD'C _ h)
  have hna₂D' : a₂ ∉ extremePoints ℝ (D' : Set E) := fun h ↦ ha₂C (hVD'C _ h)
  obtain ⟨d, hdD, hdD'⟩ := exists_mem_extremePoints_notMem hH (hD2.trans hD'2.symm) hDD'
  obtain ⟨d', hd'D', hd'D⟩ := exists_mem_extremePoints_notMem hH (hD'2.trans hD2.symm) hDD'.symm
  have hd1 : d ≠ a₁ := fun h ↦ hna₁D (h ▸ hdD)
  have hd2 : d ≠ a₂ := fun h ↦ hna₂D (h ▸ hdD)
  have hdw : d ≠ w := fun h ↦ hwC (h ▸ hVDC _ hdD)
  have hdc : d ≠ c := fun h ↦ hdD' (h ▸ hcVD')
  have hd'1 : d' ≠ a₁ := fun h ↦ hna₁D' (h ▸ hd'D')
  have hd'2 : d' ≠ a₂ := fun h ↦ hna₂D' (h ▸ hd'D')
  have hd'w : d' ≠ w := fun h ↦ hwC (h ▸ hVD'C _ hd'D')
  have hd'c : d' ≠ c := fun h ↦ hd'D (h ▸ hcVD)
  have hexD := (squareCut_edge_cases_left hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁ ha₁C ha₂C hV₁ hV₂
    hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hD2 hDC).2.1
  have hcardD : (extremePoints ℝ (D : Set E)).ncard = 2 :=
    (ncard_extremePoints_eq_rank_of_rank_le_two hH D (by omega)).trans hD2
  have hfinD : (extremePoints ℝ (D : Set E)).Finite :=
    (D.isFaceOf.polytopeSet hH).extremePoints_finite
  have hcard4 : (extremePoints ℝ (G₀ : Set E)).ncard = 4 := by
    rw [hG₀V]
    exact ncard_union_pair_eq_four hcardD hfinD h12 hna₁D hna₂D
  have hS3 := ncard_facets_through_triple_eq_two hH h4 hG₀4 hcard4 (x := a₁) (y := a₂) (z := c)
    (by rw [hG₀V]; simp) (by rw [hG₀V]; simp) (by rw [hG₀V]; simp [hcVD]) h12 hc1.symm hc2.symm
  set S3 := {G' : Face H | G'.rank = 4 ∧ a₁ ∈ (G' : Set E) ∧ a₂ ∈ (G' : Set E) ∧
    c ∈ (G' : Set E)} with hS3def
  have hfin : S3.Finite := Set.finite_of_ncard_pos (by omega)
  have hmemS3 : ∀ G : Face H, G.rank = 4 → a₁ ∈ extremePoints ℝ (G : Set E) →
      a₂ ∈ extremePoints ℝ (G : Set E) → c ∈ extremePoints ℝ (G : Set E) → G ∈ S3 :=
    fun G hG h₁ h₂ h₃ ↦ ⟨hG, extremePoints_subset h₁, extremePoints_subset h₂,
      extremePoints_subset h₃⟩
  have h₀mem : G₀ ∈ S3 := hmemS3 G₀ hG₀4 (by rw [hG₀V]; simp) (by rw [hG₀V]; simp)
    (by rw [hG₀V]; simp [hcVD])
  -- the facets through `a₁, a₂, c`
  have hcls : ∀ G ∈ S3,
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₁, a₂} ∨
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D' : Set E) ∪ {a₁, a₂} ∨
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w} ∨
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D' : Set E) ∪ {a₁, a₂, w} ∨
      extremePoints ℝ (G : Set E) = {c, a₁, a₂, w} := by
    rintro G ⟨hG4, ha₁G, ha₂G, hcG⟩
    have ha₁V : a₁ ∈ extremePoints ℝ (G : Set E) := mem_extremePoints_iff_face.2 ⟨ha₁G, ha₁⟩
    have ha₂V : a₂ ∈ extremePoints ℝ (G : Set E) := mem_extremePoints_iff_face.2 ⟨ha₂G, ha₂⟩
    rcases squareCut_facet_cases_of_mem hH hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂
      hVH hD2 hD'2 hDC hD'C hDD' hc hcD hcD' hG4 hcG with
      h | h | h | h | h | h | h | h | h | h | h
    · exact absurd (h ▸ ha₂G) ha₂R₁
    · exact absurd (h ▸ ha₁G) ha₁R₂
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rw [h] at ha₂V; simp [hna₂D, h12.symm, hw2.symm] at ha₂V
    · rw [h] at ha₂V; simp [hna₂D', h12.symm, hw2.symm] at ha₂V
    · rw [h] at ha₁V; simp [hna₁D, h12, hw1.symm] at ha₁V
    · rw [h] at ha₁V; simp [hna₁D', h12, hw1.symm] at ha₁V
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  -- distinct vertex sets
  have hnB : ∀ x : E, x ≠ c → x ≠ a₁ → x ≠ a₂ → x ≠ w → x ∉ ({c, a₁, a₂, w} : Set E) :=
    fun x h₁ h₂ h₃ h₄ ↦ by simp [h₁, h₂, h₃, h₄]
  have hne : ∀ {X Y : Set E} (x : E), x ∈ X → x ∉ Y → X ≠ Y :=
    fun x hx hy h ↦ hy (h ▸ hx)
  have e1 : extremePoints ℝ (D : Set E) ∪ {a₁, a₂} ≠ {c, a₁, a₂, w} :=
    hne d (Or.inl hdD) (hnB d hdc hd1 hd2 hdw)
  have e2 : extremePoints ℝ (D : Set E) ∪ {a₁, a₂} ≠ extremePoints ℝ (D' : Set E) ∪ {a₁, a₂} :=
    hne d (Or.inl hdD) (by simp [hdD', hd1, hd2])
  have e3 : extremePoints ℝ (D : Set E) ∪ {a₁, a₂} ≠
      extremePoints ℝ (D' : Set E) ∪ {a₁, a₂, w} :=
    hne d (Or.inl hdD) (by simp [hdD', hd1, hd2, hdw])
  have e4 : {c, a₁, a₂, w} ≠ extremePoints ℝ (D' : Set E) ∪ {a₁, a₂} :=
    (hne d' (Or.inl hd'D') (hnB d' hd'c hd'1 hd'2 hd'w)).symm
  have e5 : {c, a₁, a₂, w} ≠ extremePoints ℝ (D' : Set E) ∪ {a₁, a₂, w} :=
    (hne d' (Or.inl hd'D') (hnB d' hd'c hd'1 hd'2 hd'w)).symm
  constructor
  · rintro ⟨G_B, hGB4, hGBV⟩
    have hGBmem : G_B ∈ S3 := hmemS3 G_B hGB4 (by rw [hGBV]; simp) (by rw [hGBV]; simp)
      (by rw [hGBV]; simp)
    have hne0B : G₀ ≠ G_B := ne_of_extremePoints_ne hG₀V hGBV e1
    constructor
    · rintro ⟨G', hG'4, hG'V⟩
      have hG'mem : G' ∈ S3 := hmemS3 G' hG'4 (by rw [hG'V]; simp) (by rw [hG'V]; simp)
        (by rw [hG'V]; simp [hcVD'])
      have := (Set.two_lt_ncard hfin).2 ⟨G₀, h₀mem, G_B, hGBmem, G', hG'mem, hne0B,
        ne_of_extremePoints_ne hG₀V hG'V e2, ne_of_extremePoints_ne hGBV hG'V e4⟩
      omega
    · rintro ⟨G', hG'4, hG'V⟩
      have hG'mem : G' ∈ S3 := hmemS3 G' hG'4 (by rw [hG'V]; simp) (by rw [hG'V]; simp)
        (by rw [hG'V]; simp [hcVD'])
      have := (Set.two_lt_ncard hfin).2 ⟨G₀, h₀mem, G_B, hGBmem, G', hG'mem, hne0B,
        ne_of_extremePoints_ne hG₀V hG'V e3, ne_of_extremePoints_ne hGBV hG'V e5⟩
      omega
  · rintro ⟨hn1, hn2⟩
    obtain ⟨G', hG'mem, hG'ne⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < S3.ncard) G₀
    rcases hcls G' hG'mem with h | h | h | h | h
    · exact absurd (eq_of_extremePoints_eq_of_rank_eq hH (hG'mem.1.trans hG₀4.symm)
        (h.trans hG₀V.symm)) hG'ne
    · exact absurd ⟨G', hG'mem.1, h⟩ hn1
    · exact absurd ⟨⟨G₀, hG₀4, hG₀V⟩, ⟨G', hG'mem.1, h⟩⟩ hexD
    · exact absurd ⟨G', hG'mem.1, h⟩ hn2
    · exact ⟨G', hG'mem.1, h⟩

/-- **Step 4 (ii)** (`lem:square-cut`): in the setting (SC), let `D ≠ D'` be the two edges of the
quadrilateral `C` at a vertex `c`. If neither `T(D)` nor `T^w(D)` is a facet vertex set, then
`B(c) = {c, a₁, a₂, w}` is one iff `T(D')` is.
By `squareCut_edge_cases_left`, `W₁(D) = V(D) ∪ {a₁, w}` is a facet vertex set with four vertices.
The facets through `w, a₁, c` are exactly two and are among `W₁(D), W₁(D'), T^w(D), T^w(D'),
B(c)`; `T^w(D)` is excluded by hypothesis, and exactly one of `T(D'), T^w(D'), W₁(D')` is a facet
vertex set (`squareCut_edge_cases_left` for `D'`). -/
theorem squareCut_corner_of_discarded (hH : PolytopeSet H)
    (h4 : finrank ℝ (vectorSpan ℝ H) = 4)
    {C R₁ R₂ D D' : Face H} {a₁ a₂ w c : E}
    (hC3 : C.rank = 3) (hR₁ : R₁.rank = 4) (hR₂ : R₂.rank = 4) (hCR₁ : C ≤ R₁)
    (hcov : ∀ R : Face H, R.rank = 4 → C ≤ R → R = R₁ ∨ R = R₂)
    (h12 : a₁ ≠ a₂) (ha₁ : a₁ ∈ extremePoints ℝ H)
    (ha₁C : a₁ ∉ (C : Set E)) (ha₂C : a₂ ∉ (C : Set E))
    (hV₁ : extremePoints ℝ (R₁ : Set E) = insert a₁ (extremePoints ℝ (C : Set E)))
    (hV₂ : extremePoints ℝ (R₂ : Set E) = insert a₂ (extremePoints ℝ (C : Set E)))
    (hwR₁ : w ∉ (R₁ : Set E)) (hwR₂ : w ∉ (R₂ : Set E))
    (ha₁R₂ : a₁ ∉ (R₂ : Set E)) (ha₂R₁ : a₂ ∉ (R₁ : Set E))
    (hVH : extremePoints ℝ H = extremePoints ℝ (C : Set E) ∪ {a₁, a₂, w})
    (hD2 : D.rank = 2) (hD'2 : D'.rank = 2) (hDC : D ≤ C) (hD'C : D' ≤ C) (hDD' : D ≠ D')
    (hc : c ∈ extremePoints ℝ H) (hcD : c ∈ (D : Set E)) (hcD' : c ∈ (D' : Set E)) :
    ¬ IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}) →
      ¬ IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w}) →
      (IsFacetVertexSet H {c, a₁, a₂, w} ↔
        IsFacetVertexSet H (extremePoints ℝ (D' : Set E) ∪ {a₁, a₂})) := by
  intro hnT hnTw
  -- basic facts
  have hVDC : ∀ y ∈ extremePoints ℝ (D : Set E), y ∈ (C : Set E) :=
    fun y hy ↦ hDC (extremePoints_subset hy)
  have hVD'C : ∀ y ∈ extremePoints ℝ (D' : Set E), y ∈ (C : Set E) :=
    fun y hy ↦ hD'C (extremePoints_subset hy)
  have hcVD : c ∈ extremePoints ℝ (D : Set E) := mem_extremePoints_iff_face.2 ⟨hcD, hc⟩
  have hcVD' : c ∈ extremePoints ℝ (D' : Set E) := mem_extremePoints_iff_face.2 ⟨hcD', hc⟩
  have hcC : c ∈ (C : Set E) := hDC hcD
  have hwC : w ∉ (C : Set E) := fun h ↦ hwR₁ (hCR₁ h)
  have ha₁R₁ : a₁ ∈ (R₁ : Set E) := extremePoints_subset (hV₁ ▸ mem_insert _ _)
  have ha₂R₂ : a₂ ∈ (R₂ : Set E) := extremePoints_subset (hV₂ ▸ mem_insert _ _)
  have hw1 : w ≠ a₁ := fun h ↦ hwR₁ (h ▸ ha₁R₁)
  have hw2 : w ≠ a₂ := fun h ↦ hwR₂ (h ▸ ha₂R₂)
  have hc1 : c ≠ a₁ := fun h ↦ ha₁C (h ▸ hcC)
  have hc2 : c ≠ a₂ := fun h ↦ ha₂C (h ▸ hcC)
  have hcw : c ≠ w := fun h ↦ hwC (h ▸ hcC)
  have hna₁D : a₁ ∉ extremePoints ℝ (D : Set E) := fun h ↦ ha₁C (hVDC _ h)
  have hna₂D : a₂ ∉ extremePoints ℝ (D : Set E) := fun h ↦ ha₂C (hVDC _ h)
  have hna₁D' : a₁ ∉ extremePoints ℝ (D' : Set E) := fun h ↦ ha₁C (hVD'C _ h)
  have hna₂D' : a₂ ∉ extremePoints ℝ (D' : Set E) := fun h ↦ ha₂C (hVD'C _ h)
  have hnwD : w ∉ extremePoints ℝ (D : Set E) := fun h ↦ hwC (hVDC _ h)
  have hnwD' : w ∉ extremePoints ℝ (D' : Set E) := fun h ↦ hwC (hVD'C _ h)
  obtain ⟨d, hdD, hdD'⟩ := exists_mem_extremePoints_notMem hH (hD2.trans hD'2.symm) hDD'
  obtain ⟨d', hd'D', hd'D⟩ := exists_mem_extremePoints_notMem hH (hD'2.trans hD2.symm) hDD'.symm
  have hd1 : d ≠ a₁ := fun h ↦ hna₁D (h ▸ hdD)
  have hd2 : d ≠ a₂ := fun h ↦ hna₂D (h ▸ hdD)
  have hdw : d ≠ w := fun h ↦ hnwD (h ▸ hdD)
  have hdc : d ≠ c := fun h ↦ hdD' (h ▸ hcVD')
  have hd'1 : d' ≠ a₁ := fun h ↦ hna₁D' (h ▸ hd'D')
  have hd'2 : d' ≠ a₂ := fun h ↦ hna₂D' (h ▸ hd'D')
  have hd'w : d' ≠ w := fun h ↦ hnwD' (h ▸ hd'D')
  have hd'c : d' ≠ c := fun h ↦ hd'D (h ▸ hcVD)
  have hexD := squareCut_edge_cases_left hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁ ha₁C ha₂C hV₁ hV₂
    hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hD2 hDC
  have hexD' := squareCut_edge_cases_left hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁ ha₁C ha₂C hV₁ hV₂
    hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hD'2 hD'C
  -- `W₁(D)` is a facet vertex set
  obtain ⟨G₀, hG₀4, hG₀V⟩ : IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, w}) := by
    rcases hexD.1 with h | h | h
    · exact absurd h hnT
    · exact absurd h hnTw
    · exact h
  have hcardD : (extremePoints ℝ (D : Set E)).ncard = 2 :=
    (ncard_extremePoints_eq_rank_of_rank_le_two hH D (by omega)).trans hD2
  have hfinD : (extremePoints ℝ (D : Set E)).Finite :=
    (D.isFaceOf.polytopeSet hH).extremePoints_finite
  have hcard4 : (extremePoints ℝ (G₀ : Set E)).ncard = 4 := by
    rw [hG₀V]
    exact ncard_union_pair_eq_four hcardD hfinD hw1.symm hna₁D hnwD
  have hS3 := ncard_facets_through_triple_eq_two hH h4 hG₀4 hcard4 (x := w) (y := a₁) (z := c)
    (by rw [hG₀V]; simp) (by rw [hG₀V]; simp) (by rw [hG₀V]; simp [hcVD]) hw1 hcw.symm hc1.symm
  set S3 := {G' : Face H | G'.rank = 4 ∧ w ∈ (G' : Set E) ∧ a₁ ∈ (G' : Set E) ∧
    c ∈ (G' : Set E)} with hS3def
  have hfin : S3.Finite := Set.finite_of_ncard_pos (by omega)
  have hmemS3 : ∀ G : Face H, G.rank = 4 → w ∈ extremePoints ℝ (G : Set E) →
      a₁ ∈ extremePoints ℝ (G : Set E) → c ∈ extremePoints ℝ (G : Set E) → G ∈ S3 :=
    fun G hG h₁ h₂ h₃ ↦ ⟨hG, extremePoints_subset h₁, extremePoints_subset h₂,
      extremePoints_subset h₃⟩
  have h₀mem : G₀ ∈ S3 := hmemS3 G₀ hG₀4 (by rw [hG₀V]; simp) (by rw [hG₀V]; simp)
    (by rw [hG₀V]; simp [hcVD])
  -- the facets through `w, a₁, c`
  have hcls : ∀ G ∈ S3,
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₁, w} ∨
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D' : Set E) ∪ {a₁, w} ∨
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w} ∨
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D' : Set E) ∪ {a₁, a₂, w} ∨
      extremePoints ℝ (G : Set E) = {c, a₁, a₂, w} := by
    rintro G ⟨hG4, hwG, ha₁G, hcG⟩
    have hwV : w ∈ extremePoints ℝ (G : Set E) :=
      mem_extremePoints_iff_face.2 ⟨hwG, by rw [hVH]; simp⟩
    have ha₁V : a₁ ∈ extremePoints ℝ (G : Set E) := mem_extremePoints_iff_face.2 ⟨ha₁G, ha₁⟩
    rcases squareCut_facet_cases_of_mem hH hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂
      hVH hD2 hD'2 hDC hD'C hDD' hc hcD hcD' hG4 hcG with
      h | h | h | h | h | h | h | h | h | h | h
    · exact absurd (h ▸ hwG) hwR₁
    · exact absurd (h ▸ ha₁G) ha₁R₂
    · rw [h] at hwV; simp [hnwD, hw1, hw2] at hwV
    · rw [h] at hwV; simp [hnwD', hw1, hw2] at hwV
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [h] at ha₁V; simp [hna₁D, h12, hw1.symm] at ha₁V
    · rw [h] at ha₁V; simp [hna₁D', h12, hw1.symm] at ha₁V
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  -- distinct vertex sets
  have hnB : ∀ x : E, x ≠ c → x ≠ a₁ → x ≠ a₂ → x ≠ w → x ∉ ({c, a₁, a₂, w} : Set E) :=
    fun x h₁ h₂ h₃ h₄ ↦ by simp [h₁, h₂, h₃, h₄]
  have hne : ∀ {X Y : Set E} (x : E), x ∈ X → x ∉ Y → X ≠ Y :=
    fun x hx hy h ↦ hy (h ▸ hx)
  have f1 : extremePoints ℝ (D : Set E) ∪ {a₁, w} ≠ {c, a₁, a₂, w} :=
    hne d (Or.inl hdD) (hnB d hdc hd1 hd2 hdw)
  have f2 : extremePoints ℝ (D : Set E) ∪ {a₁, w} ≠ extremePoints ℝ (D' : Set E) ∪ {a₁, w} :=
    hne d (Or.inl hdD) (by simp [hdD', hd1, hdw])
  have f3 : extremePoints ℝ (D : Set E) ∪ {a₁, w} ≠
      extremePoints ℝ (D' : Set E) ∪ {a₁, a₂, w} :=
    hne d (Or.inl hdD) (by simp [hdD', hd1, hd2, hdw])
  have f4 : {c, a₁, a₂, w} ≠ extremePoints ℝ (D' : Set E) ∪ {a₁, w} :=
    (hne d' (Or.inl hd'D') (hnB d' hd'c hd'1 hd'2 hd'w)).symm
  have f5 : {c, a₁, a₂, w} ≠ extremePoints ℝ (D' : Set E) ∪ {a₁, a₂, w} :=
    (hne d' (Or.inl hd'D') (hnB d' hd'c hd'1 hd'2 hd'w)).symm
  constructor
  · rintro ⟨G_B, hGB4, hGBV⟩
    have hGBmem : G_B ∈ S3 := hmemS3 G_B hGB4 (by rw [hGBV]; simp) (by rw [hGBV]; simp)
      (by rw [hGBV]; simp)
    have hne0B : G₀ ≠ G_B := ne_of_extremePoints_ne hG₀V hGBV f1
    by_contra hT'
    rcases hexD'.1 with h | h | ⟨G', hG'4, hG'V⟩
    · exact hT' h
    · obtain ⟨G', hG'4, hG'V⟩ := h
      have hG'mem : G' ∈ S3 := hmemS3 G' hG'4 (by rw [hG'V]; simp) (by rw [hG'V]; simp)
        (by rw [hG'V]; simp [hcVD'])
      have := (Set.two_lt_ncard hfin).2 ⟨G₀, h₀mem, G_B, hGBmem, G', hG'mem, hne0B,
        ne_of_extremePoints_ne hG₀V hG'V f3, ne_of_extremePoints_ne hGBV hG'V f5⟩
      omega
    · have hG'mem : G' ∈ S3 := hmemS3 G' hG'4 (by rw [hG'V]; simp) (by rw [hG'V]; simp)
        (by rw [hG'V]; simp [hcVD'])
      have := (Set.two_lt_ncard hfin).2 ⟨G₀, h₀mem, G_B, hGBmem, G', hG'mem, hne0B,
        ne_of_extremePoints_ne hG₀V hG'V f2, ne_of_extremePoints_ne hGBV hG'V f4⟩
      omega
  · intro hT'
    obtain ⟨G', hG'mem, hG'ne⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < S3.ncard) G₀
    rcases hcls G' hG'mem with h | h | h | h | h
    · exact absurd (eq_of_extremePoints_eq_of_rank_eq hH (hG'mem.1.trans hG₀4.symm)
        (h.trans hG₀V.symm)) hG'ne
    · exact absurd ⟨hT', ⟨G', hG'mem.1, h⟩⟩ hexD'.2.2.1
    · exact absurd ⟨G', hG'mem.1, h⟩ hnTw
    · exact absurd ⟨hT', ⟨G', hG'mem.1, h⟩⟩ hexD'.2.1
    · exact ⟨G', hG'mem.1, h⟩

/-- **Step 4 (iii)** (`lem:square-cut`): in the setting (SC), let `D ≠ D'` be edges of the
quadrilateral `C` at a vertex `c`. Then `T^w(D) = V(D) ∪ {a₁, a₂, w}` and
`T^w(D') = V(D') ∪ {a₁, a₂, w}` are not both facet vertex sets.
Otherwise the two distinct facets share `c, a₁, a₂, w`; their intersection is a proper face of a
facet, of rank at most `3`, with at least four vertices, so a two-face with four vertices
(`ncard_extremePoints_eq_rank_of_rank_le_two` excludes rank `≤ 2`), which is `C` by `hquad`; but
`w ∉ C`. -/
theorem squareCut_not_on_cut_and_on_cut (hH : PolytopeSet H)
    {C R₁ R₂ D D' : Face H} {a₁ a₂ w c : E}
    (hquad : ∀ C' : Face H, C'.rank = 3 → C' ≠ C → (extremePoints ℝ (C' : Set E)).ncard = 3)
    (hCR₁ : C ≤ R₁) (h12 : a₁ ≠ a₂)
    (ha₁C : a₁ ∉ (C : Set E)) (ha₂C : a₂ ∉ (C : Set E))
    (hV₁ : extremePoints ℝ (R₁ : Set E) = insert a₁ (extremePoints ℝ (C : Set E)))
    (hV₂ : extremePoints ℝ (R₂ : Set E) = insert a₂ (extremePoints ℝ (C : Set E)))
    (hwR₁ : w ∉ (R₁ : Set E)) (hwR₂ : w ∉ (R₂ : Set E))
    (hD2 : D.rank = 2) (hD'2 : D'.rank = 2) (hDC : D ≤ C) (hD'C : D' ≤ C) (hDD' : D ≠ D')
    (hc : c ∈ extremePoints ℝ H) (hcD : c ∈ (D : Set E)) (hcD' : c ∈ (D' : Set E)) :
    ¬ (IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w}) ∧
      IsFacetVertexSet H (extremePoints ℝ (D' : Set E) ∪ {a₁, a₂, w})) := by
  rintro ⟨⟨G, hG4, hGV⟩, ⟨G', hG'4, hG'V⟩⟩
  have hVDC : ∀ y ∈ extremePoints ℝ (D : Set E), y ∈ (C : Set E) :=
    fun y hy ↦ hDC (extremePoints_subset hy)
  have hVD'C : ∀ y ∈ extremePoints ℝ (D' : Set E), y ∈ (C : Set E) :=
    fun y hy ↦ hD'C (extremePoints_subset hy)
  have hcVD : c ∈ extremePoints ℝ (D : Set E) := mem_extremePoints_iff_face.2 ⟨hcD, hc⟩
  have hcVD' : c ∈ extremePoints ℝ (D' : Set E) := mem_extremePoints_iff_face.2 ⟨hcD', hc⟩
  have hcC : c ∈ (C : Set E) := hDC hcD
  have hwC : w ∉ (C : Set E) := fun h ↦ hwR₁ (hCR₁ h)
  have ha₁R₁ : a₁ ∈ (R₁ : Set E) := extremePoints_subset (hV₁ ▸ mem_insert _ _)
  have ha₂R₂ : a₂ ∈ (R₂ : Set E) := extremePoints_subset (hV₂ ▸ mem_insert _ _)
  have hw1 : w ≠ a₁ := fun h ↦ hwR₁ (h ▸ ha₁R₁)
  have hw2 : w ≠ a₂ := fun h ↦ hwR₂ (h ▸ ha₂R₂)
  have hc1 : c ≠ a₁ := fun h ↦ ha₁C (h ▸ hcC)
  have hc2 : c ≠ a₂ := fun h ↦ ha₂C (h ▸ hcC)
  have hcw : c ≠ w := fun h ↦ hwC (h ▸ hcC)
  obtain ⟨d, hdD, hdD'⟩ := exists_mem_extremePoints_notMem hH (hD2.trans hD'2.symm) hDD'
  have hd1 : d ≠ a₁ := fun h ↦ ha₁C (h ▸ hVDC _ hdD)
  have hd2 : d ≠ a₂ := fun h ↦ ha₂C (h ▸ hVDC _ hdD)
  have hdw : d ≠ w := fun h ↦ hwC (h ▸ hVDC _ hdD)
  -- the two facets are distinct
  have hGG' : G ≠ G' := ne_of_extremePoints_ne hGV hG'V
    (fun h ↦ (by simp [hdD', hd1, hd2, hdw] : d ∉ extremePoints ℝ (D' : Set E) ∪ {a₁, a₂, w})
      ((Set.ext_iff.1 h d).1 (Or.inl hdD)))
  -- the common face `K = G ∩ G'`
  set K : Face H := ⟨(G : Set E) ∩ G', G.isFaceOf.inter G'.isFaceOf⟩ with hK
  have hKG : K < G := by
    refine lt_of_le_of_ne inter_subset_left fun h ↦ hGG' ?_
    have hsub : (G : Set E) ⊆ G' := fun x hx ↦ by
      have : x ∈ (K : Set E) := by rw [h]; exact hx
      exact this.2
    refine eq_of_extremePoints_subset_of_rank_eq hH (hG4.trans hG'4.symm) ?_
    intro x hx
    exact mem_extremePoints_iff_face.2 ⟨hsub (extremePoints_subset hx),
      (mem_extremePoints_iff_face.1 hx).2⟩
  have hKrk : K.rank < 4 := hG4 ▸ Face.rank_strictMono hH hKG
  -- `K` contains the four vertices `c, a₁, a₂, w`
  have hBsub : ({c, a₁, a₂, w} : Set E) ⊆ extremePoints ℝ (K : Set E) := by
    intro x hx
    have hxG : x ∈ extremePoints ℝ (G : Set E) := by
      rw [hGV]
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl hcVD
      · simp
      · simp
      · simp
    have hxG' : x ∈ extremePoints ℝ (G' : Set E) := by
      rw [hG'V]
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl hcVD'
      · simp
      · simp
      · simp
    exact mem_extremePoints_iff_face.2 ⟨⟨extremePoints_subset hxG, extremePoints_subset hxG'⟩,
      (mem_extremePoints_iff_face.1 hxG).2⟩
  have hB4 : ({c, a₁, a₂, w} : Set E).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [hc1, hc2, hcw]),
      Set.ncard_insert_of_notMem (by simp [h12, hw1.symm]), Set.ncard_pair hw2.symm]
  have hK4 : 4 ≤ (extremePoints ℝ (K : Set E)).ncard := by
    rw [← hB4]
    exact Set.ncard_le_ncard hBsub (K.isFaceOf.polytopeSet hH).extremePoints_finite
  have hK3 : K.rank = 3 := by
    by_contra h
    have := ncard_extremePoints_eq_rank_of_rank_le_two hH K (by omega)
    omega
  have hKC : K ≠ C := by
    intro h
    have hwK : w ∈ (K : Set E) := (mem_extremePoints_iff_face.1 (hBsub (by simp))).1
    rw [h] at hwK
    exact hwC hwK
  have := hquad K hK3 hKC
  omega

end PolytopeSet

end KalaiD5
