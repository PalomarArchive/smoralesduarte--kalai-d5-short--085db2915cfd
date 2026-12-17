module

public import KalaiD5.Short.CoverSeven
public import KalaiD5.Short.SquareCutApices
public import KalaiD5.Short.SquareCutCorners
public import KalaiD5.Counting.LocalCharge

@[expose] public section

/-!
# The square-cut setting: twenty two-faces, and `f₁(F) ≥ 20` for the full facet

Blueprint node `lem:square-cut-edges`; manuscript `kalai_d5_reduced.tex` L293–L295.

In the setting (SC) of `PolytopeSet.exists_squareCut_labels` (a four-polytope `H` with seven vertices,
two-face excess `1`, facets with at most five vertices, and every vertex outside at least three
facets), three families of faces of rank `3` (the two-faces of `H`) are pairwise disjoint:

* (κ) `PolytopeSet.nine_le_natCard_twoFaces_mem`: the two-faces through `w` number at least nine.
  The vertex figure `Y` of `w` (`PolytopeSet.exists_vertexFigure_card`) is a three-polytope whose
  faces of rank `3` are the facets of `H` through `w` (at least six,
  `PolytopeSet.squareCut_six_le_natCard_facets_mem`) and whose faces of rank `2` are the two-faces
  through `w`; `3 f₂(Y) ≤ 2 f₁(Y)` follows from `PolytopeSet.edges_add_finsum_excess_twoFaces` and
  `PolytopeSet.euler_three`.
* (π) `PolytopeSet.nine_le_ncard_twoFaces_le_pyramids`: the two-faces contained in `R₁` or `R₂`
  number at least nine (five each, `PolytopeSet.squarePyramid_of_twoFaceExcess_eq_one`, sharing only
  `C`, `Face.natCard_rank_eq`).
* (β) `PolytopeSet.two_le_ncard_twoFaces_apices_notMem`: at least two two-faces contain `a₁, a₂` but not
  `w`: the facet `T(e)` over a surviving edge `e` has four vertices
  (`PolytopeSet.squareCut_exists_surviving`) and two distinct two-faces through `a₁, a₂` and one end
  of `e` each (`PolytopeSet.exists_twoFace_of_ncard_eq_four`).

`PolytopeSet.twenty_le_natCard_twoFaces_of_squareCut` is the general count `f₂(H) ≥ 20` and
`CentralAt.twenty_le_natCard_edges_of_natCard_facets_le_seven` the dimension-five transfer
`f₁(F) ≥ 20` to a full facet `F` with at most seven facets, through an intrinsic polar
(`IsIntrinsicPolar.natCard_rank_eq`, `j = 2`, `k = 3`), for every value of `f₀(F)`.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {H : Set E}

/-! ### (κ) The two-faces through a vertex -/

/-- **(κ)**: if a four-polytope `H` has at least six facets through a vertex `w`, it has at least
nine two-faces through `w`. The vertex figure at `w` is a three-polytope `Y` with `f₂(Y) ≥ 6` and
`3 f₂(Y) ≤ 2 f₁(Y)`, and the two-faces of `H` through `w` are the edges of `Y`. -/
theorem nine_le_natCard_twoFaces_mem (hH : PolytopeSet H)
    (h4 : finrank ℝ (vectorSpan ℝ H) = 4) {w : E} (hw : w ∈ extremePoints ℝ H)
    (h6 : 6 ≤ Nat.card {G : Face H // G.rank = 4 ∧ w ∈ (G : Set E)}) :
    9 ≤ Nat.card {K : Face H // K.rank = 3 ∧ w ∈ (K : Set E)} := by
  obtain ⟨Y, hY, hdY, hcard⟩ := hH.exists_vertexFigure_card hw (d := 3) h4
  have h3 : Nat.card {G : Face H // G.rank = 4 ∧ w ∈ (G : Set E)} =
      Nat.card {G : Face Y // G.rank = 3} := hcard 3
  have h2 : Nat.card {K : Face H // K.rank = 3 ∧ w ∈ (K : Set E)} =
      Nat.card {K : Face Y // K.rank = 2} := hcard 2
  rw [h3] at h6
  rw [h2]
  have hexc := hY.edges_add_finsum_excess_twoFaces hdY
  have hE := hY.euler_three hdY
  have hnn : 0 ≤ ∑ᶠ C : {C : Face Y // C.rank = 3},
      (((Set.extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) := by
    refine finsum_nonneg fun C ↦ ?_
    have := three_le_ncard_extremePoints_twoFace hY C.1 C.2
    omega
  rw [hY.natCard_rank_eq_one] at hE
  generalize ∑ᶠ C : {C : Face Y // C.rank = 3},
    (((Set.extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) = s at hexc hnn
  generalize (Set.extremePoints ℝ Y).ncard = v at hexc hE
  generalize Nat.card {K : Face Y // K.rank = 2} = e at *
  generalize Nat.card {K : Face Y // K.rank = 3} = f at *
  omega

/-! ### (π) The two-faces of the two pyramids -/

/-- **(π)**: if two facets `R₁, R₂` of a polytope `H` meet in a two-face `C` and each has exactly
five two-faces, then at least nine two-faces of `H` lie in `R₁` or in `R₂`: five each, and a
two-face in both lies in `R₁ ∩ R₂ = C`, so it is `C`. -/
theorem nine_le_ncard_twoFaces_le_pyramids (hH : PolytopeSet H) {C R₁ R₂ : Face H}
    (hC3 : C.rank = 3) (hinter : (R₁ : Set E) ∩ R₂ = C)
    (h₁ : Nat.card {L : Face (R₁ : Set E) // L.rank = 3} = 5)
    (h₂ : Nat.card {L : Face (R₂ : Set E) // L.rank = 3} = 5) :
    9 ≤ {K : Face H | K.rank = 3 ∧ ((K : Set E) ⊆ R₁ ∨ (K : Set E) ⊆ R₂)}.ncard := by
  have hA₁ : {K : Face H | (K : Set E) ⊆ R₁ ∧ K.rank = 3}.ncard = 5 := by
    rw [← Nat.card_coe_set_eq]
    exact (Face.natCard_rank_eq R₁ 3).symm.trans h₁
  have hA₂ : {K : Face H | (K : Set E) ⊆ R₂ ∧ K.rank = 3}.ncard = 5 := by
    rw [← Nat.card_coe_set_eq]
    exact (Face.natCard_rank_eq R₂ 3).symm.trans h₂
  have := hH.finite_face
  have hinterSub : {K : Face H | (K : Set E) ⊆ R₁ ∧ K.rank = 3} ∩
      {K : Face H | (K : Set E) ⊆ R₂ ∧ K.rank = 3} ⊆ {C} := by
    rintro K ⟨⟨hK₁, hK3⟩, hK₂, -⟩
    have hKC : K ≤ C := fun x hx ↦ by
      have : x ∈ (R₁ : Set E) ∩ R₂ := ⟨hK₁ hx, hK₂ hx⟩
      rwa [hinter] at this
    by_contra hne
    have := Face.rank_strictMono hH (lt_of_le_of_ne hKC hne)
    omega
  have hle : ({K : Face H | (K : Set E) ⊆ R₁ ∧ K.rank = 3} ∩
      {K : Face H | (K : Set E) ⊆ R₂ ∧ K.rank = 3}).ncard ≤ 1 :=
    (Set.ncard_le_ncard hinterSub (Set.toFinite _)).trans (by rw [Set.ncard_singleton])
  have hU := Set.ncard_union_add_ncard_inter {K : Face H | (K : Set E) ⊆ R₁ ∧ K.rank = 3}
    {K : Face H | (K : Set E) ⊆ R₂ ∧ K.rank = 3} (Set.toFinite _) (Set.toFinite _)
  have hsub : {K : Face H | (K : Set E) ⊆ R₁ ∧ K.rank = 3} ∪
      {K : Face H | (K : Set E) ⊆ R₂ ∧ K.rank = 3} ⊆
        {K : Face H | K.rank = 3 ∧ ((K : Set E) ⊆ R₁ ∨ (K : Set E) ⊆ R₂)} := by
    rintro K (⟨h, h3⟩ | ⟨h, h3⟩)
    exacts [⟨h3, Or.inl h⟩, ⟨h3, Or.inr h⟩]
  have hmono := Set.ncard_le_ncard hsub (Set.toFinite _)
  generalize ({K : Face H | (K : Set E) ⊆ R₁ ∧ K.rank = 3} ∪
      {K : Face H | (K : Set E) ⊆ R₂ ∧ K.rank = 3}).ncard = u at hU hmono
  generalize ({K : Face H | (K : Set E) ⊆ R₁ ∧ K.rank = 3} ∩
      {K : Face H | (K : Set E) ⊆ R₂ ∧ K.rank = 3}).ncard = i at hU hle
  generalize {K : Face H | K.rank = 3 ∧ ((K : Set E) ⊆ R₁ ∨ (K : Set E) ⊆ R₂)}.ncard = m at hmono ⊢
  omega

/-! ### (β) Two two-faces through the apices -/

/-- **(β)**: if `G` is a facet with exactly four vertices, containing `a₁, a₂` and the ends `c ≠ c'`
of an edge, with `a₁, a₂, c, c'` its vertices and `w ∉ G`, there are two distinct two-faces through
`a₁, a₂` missing `w`: `L ∋ c` and `L' ∋ c'` below `G`. -/
theorem exists_two_twoFaces_apices_notMem (hH : PolytopeSet H) {G : Face H} (hG4 : G.rank = 4)
    (hcard : (extremePoints ℝ (G : Set E)).ncard = 4) {a₁ a₂ c c' w : E}
    (ha₁ : a₁ ∈ extremePoints ℝ (G : Set E)) (ha₂ : a₂ ∈ extremePoints ℝ (G : Set E))
    (hc : c ∈ extremePoints ℝ (G : Set E)) (hc' : c' ∈ extremePoints ℝ (G : Set E))
    (h12 : a₁ ≠ a₂) (ha₁c : a₁ ≠ c) (ha₁c' : a₁ ≠ c') (ha₂c : a₂ ≠ c) (ha₂c' : a₂ ≠ c')
    (hcc' : c ≠ c') (hall : extremePoints ℝ (G : Set E) = {a₁, a₂, c, c'})
    (hwG : w ∉ (G : Set E)) :
    ∃ L L' : Face H, L ≠ L' ∧ L.rank = 3 ∧ L'.rank = 3 ∧ a₁ ∈ (L : Set E) ∧ a₂ ∈ (L : Set E) ∧
      w ∉ (L : Set E) ∧ a₁ ∈ (L' : Set E) ∧ a₂ ∈ (L' : Set E) ∧ w ∉ (L' : Set E) := by
  obtain ⟨L, hL3, hLG, ha₁L, ha₂L, hcL⟩ :=
    exists_twoFace_of_ncard_eq_four hH hG4 hcard ha₁ ha₂ hc h12 ha₁c ha₂c
  obtain ⟨L', hL'3, hL'G, ha₁L', ha₂L', hcL'⟩ :=
    exists_twoFace_of_ncard_eq_four hH hG4 hcard ha₁ ha₂ hc' h12 ha₁c' ha₂c'
  refine ⟨L, L', ?_, hL3, hL'3, ha₁L, ha₂L, fun h ↦ hwG (hLG h), ha₁L', ha₂L',
    fun h ↦ hwG (hL'G h)⟩
  intro hLL'
  subst hLL'
  have hGL : (G : Set E) ⊆ L := by
    have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hH
    rw [← hGp.convexHull_extremePoints, hall]
    refine convexHull_min ?_ L.isFaceOf.convex
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [ha₁L, ha₂L, hcL, hcL']
  have hLeq : L = G := le_antisymm hLG hGL
  rw [hLeq] at hL3
  omega

/-! ### The count -/

variable {C R₁ R₂ : Face H} {a₁ a₂ w : E}

/-- **(β), in the setting (SC)**: if some edge `D` of the quadrilateral `C` has `V(D) ∪ {a₁, a₂}` as a
facet vertex set, at least two two-faces contain `a₁, a₂` and miss `w`. -/
theorem two_le_ncard_twoFaces_apices_notMem (hH : PolytopeSet H)
    (hCR₁ : C ≤ R₁)
    (h12 : a₁ ≠ a₂) (ha₁C : a₁ ∉ (C : Set E)) (ha₂C : a₂ ∉ (C : Set E))
    (hwH : w ∈ extremePoints ℝ H) (hwR₁ : w ∉ (R₁ : Set E)) (hw1 : w ≠ a₁) (hw2 : w ≠ a₂)
    (hS : ∃ D : Face H, D.rank = 2 ∧ D ≤ C ∧
      IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂})) :
    2 ≤ {L : Face H | L.rank = 3 ∧ a₁ ∈ (L : Set E) ∧ a₂ ∈ (L : Set E) ∧
      w ∉ (L : Set E)}.ncard := by
  obtain ⟨D, hD2, hDC, G, hG4, hGV⟩ := hS
  have := hH.finite_face
  have hDpoly : PolytopeSet (D : Set E) := D.isFaceOf.polytopeSet hH
  obtain ⟨c, hc, c', hc', hcc', hDe⟩ := (Face.rank_eq_two_iff hH D).1 hD2
  have hDV : extremePoints ℝ (D : Set E) = {c, c'} := by
    rw [hDe, extremePoints_segment]
  have hDnot : ∀ x ∈ extremePoints ℝ (D : Set E), x ∈ (C : Set E) := fun x hx ↦
    hDC (extremePoints_subset hx)
  have hcD : c ∈ extremePoints ℝ (D : Set E) := by rw [hDV]; simp
  have hc'D : c' ∈ extremePoints ℝ (D : Set E) := by rw [hDV]; simp
  have hcC := hDnot c hcD
  have hc'C := hDnot c' hc'D
  have hDcard : (extremePoints ℝ (D : Set E)).ncard = 2 := by
    rw [hDV, ncard_pair hcc']
  have hXfin : (extremePoints ℝ (D : Set E)).Finite := hDpoly.extremePoints_finite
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
  have hwG : w ∉ (G : Set E) := by
    intro hwG
    have hVG : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ H :=
      G.isFaceOf.extremePoints_eq
    have hwV : w ∈ extremePoints ℝ (G : Set E) := by rw [hVG]; exact ⟨hwG, hwH⟩
    rcases (hmem w).1 hwV with rfl | rfl | rfl | rfl
    · exact hwR₁ (hCR₁ hcC)
    · exact hwR₁ (hCR₁ hc'C)
    · exact hw1 rfl
    · exact hw2 rfl
  have ha₁G : a₁ ∈ extremePoints ℝ (G : Set E) := (hmem a₁).2 (by simp)
  have ha₂G : a₂ ∈ extremePoints ℝ (G : Set E) := (hmem a₂).2 (by simp)
  have hcG : c ∈ extremePoints ℝ (G : Set E) := (hmem c).2 (by simp)
  have hc'G : c' ∈ extremePoints ℝ (G : Set E) := (hmem c').2 (by simp)
  obtain ⟨L, L', hLL', hL3, hL'3, ha₁L, ha₂L, hwL, ha₁L', ha₂L', hwL'⟩ :=
    exists_two_twoFaces_apices_notMem hH hG4 hGcard ha₁G ha₂G hcG hc'G h12
      (fun h ↦ ha₁C (h ▸ hcC)) (fun h ↦ ha₁C (h ▸ hc'C))
      (fun h ↦ ha₂C (h ▸ hcC)) (fun h ↦ ha₂C (h ▸ hc'C)) hcc' hall hwG
  rw [← ncard_pair hLL']
  refine ncard_le_ncard ?_ (Set.toFinite _)
  rintro K (rfl | rfl)
  exacts [⟨hL3, ha₁L, ha₂L, hwL⟩, ⟨hL'3, ha₁L', ha₂L', hwL'⟩]

/-- **Twenty two-faces in the setting (SC)** (`lem:square-cut-edges`): a four-polytope `H` with seven
vertices, two-face excess `1`, all facets with at most five vertices and every vertex outside at
least three facets has at least twenty two-faces (faces of rank `3`). The three disjoint families are
the two-faces through `w` (at least nine), those in the pyramid `R₁` or `R₂` (at least nine) and those
through `a₁, a₂` missing `w` (at least two). -/
theorem twenty_le_natCard_twoFaces_of_squareCut (hH : PolytopeSet H)
    (h4 : finrank ℝ (vectorSpan ℝ H) = 4) (h7 : (extremePoints ℝ H).ncard = 7)
    (hD : twoFaceExcess H = 1)
    (hSC1 : ∀ G : Face H, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5)
    (hSC2 : ∀ y ∈ extremePoints ℝ H, 3 ≤ Nat.card {G : Face H // G.rank = 4 ∧ y ∉ (G : Set E)}) :
    20 ≤ Nat.card {K : Face H // K.rank = 3} := by
  classical
  have := hH.finite_face
  obtain ⟨C, R₁, R₂, a₁, a₂, w, ⟨hC3, hC4, -⟩, ⟨hR₁, hR₂, hne, hCR₁, hCR₂, hinter, hcov⟩,
    ⟨ha₁, ha₂, hwH, ha₁C, ha₂C⟩, ⟨hV₁, hV₂⟩, ⟨h12, ha₁R₂, ha₂R₁, hwR₁, hwR₂⟩, hVH⟩ :=
    exists_squareCut_labels hH h4 h7 hD hSC1
  have ha₁R₁ : a₁ ∈ (R₁ : Set E) := extremePoints_subset (hV₁ ▸ mem_insert _ _)
  have ha₂R₂ : a₂ ∈ (R₂ : Set E) := extremePoints_subset (hV₂ ▸ mem_insert _ _)
  have hw1 : w ≠ a₁ := fun h ↦ hwR₁ (h ▸ ha₁R₁)
  have hw2 : w ≠ a₂ := fun h ↦ hwR₂ (h ▸ ha₂R₂)
  have hw3 := hSC2 w hwH
  have ha₁3 := hSC2 a₁ ha₁
  -- (κ)
  have hκ : 9 ≤ {K : Face H | K.rank = 3 ∧ w ∈ (K : Set E)}.ncard := by
    rw [← Nat.card_coe_set_eq]
    exact nine_le_natCard_twoFaces_mem hH h4 hwH
      (squareCut_six_le_natCard_facets_mem hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁
        hwR₂ ha₁R₂ ha₂R₁ hVH hw3 ha₁3 hC4)
  -- (π)
  have hπ : 9 ≤ {K : Face H | K.rank = 3 ∧ ((K : Set E) ⊆ R₁ ∨ (K : Set E) ⊆ R₂)}.ncard :=
    nine_le_ncard_twoFaces_le_pyramids hH hC3 hinter
      (squarePyramid_of_twoFaceExcess_eq_one hH hD hC3 hC4 hR₁ hCR₁ (Or.inl (hSC1 R₁ hR₁))).2.1
      (squarePyramid_of_twoFaceExcess_eq_one hH hD hC3 hC4 hR₂ hCR₂ (Or.inl (hSC1 R₂ hR₂))).2.1
  -- (β)
  have hβ : 2 ≤ {L : Face H | L.rank = 3 ∧ a₁ ∈ (L : Set E) ∧ a₂ ∈ (L : Set E) ∧
      w ∉ (L : Set E)}.ncard :=
    two_le_ncard_twoFaces_apices_notMem hH hCR₁ h12 ha₁C ha₂C hwH hwR₁ hw1 hw2
      (squareCut_exists_surviving hH hC3 hR₁ hR₂ hcov h12 ha₁C ha₂C hV₁ hV₂ hVH hw3)
  -- disjointness
  have hκπ : Disjoint {K : Face H | K.rank = 3 ∧ w ∈ (K : Set E)}
      {K : Face H | K.rank = 3 ∧ ((K : Set E) ⊆ R₁ ∨ (K : Set E) ⊆ R₂)} := by
    refine Set.disjoint_left.2 fun K hκ hπ ↦ ?_
    rcases hπ.2 with h | h
    · exact hwR₁ (h hκ.2)
    · exact hwR₂ (h hκ.2)
  have hκβ : Disjoint {K : Face H | K.rank = 3 ∧ w ∈ (K : Set E)}
      {L : Face H | L.rank = 3 ∧ a₁ ∈ (L : Set E) ∧ a₂ ∈ (L : Set E) ∧ w ∉ (L : Set E)} :=
    Set.disjoint_left.2 fun K hκ hβ ↦ hβ.2.2.2 hκ.2
  have hπβ : Disjoint {K : Face H | K.rank = 3 ∧ ((K : Set E) ⊆ R₁ ∨ (K : Set E) ⊆ R₂)}
      {L : Face H | L.rank = 3 ∧ a₁ ∈ (L : Set E) ∧ a₂ ∈ (L : Set E) ∧ w ∉ (L : Set E)} := by
    refine Set.disjoint_left.2 fun K hπ hβ ↦ ?_
    rcases hπ.2 with h | h
    · exact ha₂R₁ (h hβ.2.2.1)
    · exact ha₁R₂ (h hβ.2.1)
  -- the union
  have hsub : ({K : Face H | K.rank = 3 ∧ w ∈ (K : Set E)} ∪
      {K : Face H | K.rank = 3 ∧ ((K : Set E) ⊆ R₁ ∨ (K : Set E) ⊆ R₂)}) ∪
      {L : Face H | L.rank = 3 ∧ a₁ ∈ (L : Set E) ∧ a₂ ∈ (L : Set E) ∧ w ∉ (L : Set E)} ⊆
      {K : Face H | K.rank = 3} := by
    rintro K ((h | h) | h)
    exacts [h.1, h.1, h.1]
  have hU := Set.ncard_union_eq (Set.disjoint_union_left.2 ⟨hκβ, hπβ⟩) (Set.toFinite _)
    (Set.toFinite _) |>.symm
  have hU' := Set.ncard_union_eq hκπ (Set.toFinite _) (Set.toFinite _)
  have hmono := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hcard : Nat.card {K : Face H // K.rank = 3} = {K : Face H | K.rank = 3}.ncard :=
    Nat.card_coe_set_eq _
  rw [hcard]
  omega

end PolytopeSet

namespace CentralAt

variable {P : Set E} [FiniteDimensional ℝ E]

/-- **`f₁(F) ≥ 20` for the full facet** (`lem:square-cut-edges`, under (Q) with `f₃(F) ≤ 7`): under (H),
a full facet `F` of `P` with `z(F) = 1` and at most seven facets has at least twenty edges, for every
value of `f₀(F)`. An intrinsic polar `Y` of `F` satisfies (SC)
(`CentralAt.squareCut_setting_of_natCard_facets_le_seven`), so `f₂(Y) ≥ 20`
(`PolytopeSet.twenty_le_natCard_twoFaces_of_squareCut`), and the faces of rank `3` of `Y` correspond
to the faces of rank `2` of `F` (`IsIntrinsicPolar.natCard_rank_eq`, `j = 2`, `k = 3`). -/
theorem twenty_le_natCard_edges_of_natCard_facets_le_seven (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    {F : Face P} (hF : IsFullFacet F) (hz : flagDefect (F : Set E) = 1)
    (h7 : Nat.card {K : Face (F : Set E) // K.rank = 4} ≤ 7) :
    20 ≤ Nat.card {K : Face (F : Set E) // K.rank = 2} := by
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have hdim : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) (by rw [hF.1, h5])
  obtain ⟨Y, hY⟩ := hFP.exists_isIntrinsicPolar hdim
  obtain ⟨-, h7Y, h4Y, hD, hSC1, hSC2⟩ :=
    squareCut_setting_of_natCard_facets_le_seven hP hfull hc h5 hnH h243 hF hz h7 hY
  have h20 := hY.polytopeSet.twenty_le_natCard_twoFaces_of_squareCut h4Y h7Y hD hSC1 hSC2
  rwa [hY.natCard_rank_eq hFP (j := 2) (k := 3) (by omega)] at h20

end CentralAt

end KalaiD5
