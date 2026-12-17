module

public import KalaiD5.Short.CoverSquarePyramid
public import KalaiD5.Short.SquareCut

@[expose] public section

/-!
# The edge clause of a square-pyramid facet

Blueprint node `lem:cover-square-pyramid`, clause (d), edge clause; manuscript
`kalai_d5_reduced.tex` L275–L277; blueprint `smallcounts.tex`, proof of (d).

Let `H` be a polytope of dimension four with `twoFaceExcess H = 1`, `C` its quadrilateral (a two-face
with four vertices) and `R ⊇ C` a facet with `f₀(R) ≤ 5` or `f₂(R) ≤ 5`. By
`PolytopeSet.squarePyramid_of_twoFaceExcess_eq_one`, `V(R) = V(C) ∪ {a}` with an apex `a` lying in
every two-face of `R` other than `C`. `PolytopeSet.squarePyramid_twoFaces_of_twoFaceExcess_eq_one`
adds the edge clause: every edge `e` of `C` lies in exactly two two-faces of `R`, namely `C` and the
triangle `conv ({a} ∪ e)` with vertex set `{a} ∪ V(e)`, and these triangles are the two-faces of `R`
other than `C`.

The argument is the one of the blueprint: the diamond property in `R` (`Face.ncard_Ioo_eq_two`)
gives two two-faces over `e`; a two-face `L ≠ C` contains `a`, its other vertices lie in `V(C)`, hence
in the face `L ∩ C` of rank at most two, which contains `e`, so `V(L) = {a} ∪ V(e)`. No dimension
five and no central symmetry is used.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {X : Set E}

/-- The intersection of two faces of `X`, as a face. -/
private def interFace (G₁ G₂ : Face X) : Face X :=
  ⟨(G₁ : Set E) ∩ G₂, G₁.isFaceOf.inter G₂.isFaceOf⟩

/-- Two faces of a polytope with `A ≤ B` and the same rank are equal. -/
private theorem eq_of_le_of_rank_eq' (hX : PolytopeSet X) {A B : Face X} (hAB : A ≤ B)
    (h : A.rank = B.rank) : A = B :=
  hAB.lt_or_eq.resolve_left fun hlt ↦ by have := Face.rank_strictMono hX hlt; omega

/-- The intersection of two distinct faces of rank `3` has rank at most `2`. -/
private theorem rank_interFace_le_two (hX : PolytopeSet X) {L C : Face X} (hL : L.rank = 3)
    (hC : C.rank = 3) (hne : (L : Set E) ≠ C) : (interFace L C).rank ≤ 2 := by
  by_contra hlt
  have hle : interFace L C ≤ L := fun x hx ↦ hx.1
  have h1 : interFace L C = L := eq_of_le_of_rank_eq' hX hle (by
    have := (Face.rank_strictMono hX).monotone hle
    omega)
  have hle2 : L ≤ C := fun x hx ↦ by
    have : x ∈ (interFace L C : Set E) := by rw [h1]; exact hx
    exact this.2
  exact hne (congrArg (fun K : Face X ↦ (K : Set E)) (eq_of_le_of_rank_eq' hX hle2 (by omega)))

/-- **Vertices of a face through the apex.** If `V(X) = {a} ∪ V(C)` with `a ∉ C`, and a face `L` of
`X` contains `a`, then `V(L) = {a} ∪ V(L ∩ C)` and `L = conv ({a} ∪ (L ∩ C))`. -/
private theorem extremePoints_eq_insert_inter (hX : PolytopeSet X) {C L : Face X} {a : E}
    (ha : a ∈ extremePoints ℝ X)
    (hV : extremePoints ℝ X = insert a (extremePoints ℝ (C : Set E))) (haL : a ∈ (L : Set E)) :
    extremePoints ℝ (L : Set E) = insert a (extremePoints ℝ ((interFace L C : Face X) : Set E)) ∧
      (L : Set E) = convexHull ℝ (insert a ((L : Set E) ∩ C)) := by
  have hVL : extremePoints ℝ (L : Set E) = (L : Set E) ∩ extremePoints ℝ X :=
    L.isFaceOf.extremePoints_eq
  have hVM : extremePoints ℝ ((interFace L C : Face X) : Set E) =
      ((L : Set E) ∩ C) ∩ extremePoints ℝ X := (interFace L C).isFaceOf.extremePoints_eq
  have hVC : extremePoints ℝ (C : Set E) = (C : Set E) ∩ extremePoints ℝ X :=
    C.isFaceOf.extremePoints_eq
  have hLpoly : PolytopeSet (L : Set E) := L.isFaceOf.polytopeSet hX
  have hV' : extremePoints ℝ (L : Set E) =
      insert a (extremePoints ℝ ((interFace L C : Face X) : Set E)) := by
    rw [hVM]
    ext x
    constructor
    · intro hx
      rw [hVL] at hx
      have hxV : x ∈ insert a (extremePoints ℝ (C : Set E)) := hV ▸ hx.2
      rcases hxV with rfl | hxC
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hx.1, (hVC ▸ hxC).1⟩, hx.2⟩
    · rintro (rfl | ⟨⟨hxL, -⟩, hxV⟩)
      · rw [hVL]
        exact ⟨haL, ha⟩
      · rw [hVL]
        exact ⟨hxL, hxV⟩
  refine ⟨hV', subset_antisymm ?_ (convexHull_min ?_ L.isFaceOf.convex)⟩
  · calc (L : Set E) = convexHull ℝ (extremePoints ℝ (L : Set E)) :=
          hLpoly.convexHull_extremePoints.symm
      _ ⊆ convexHull ℝ (insert a ((L : Set E) ∩ C)) := by
        apply convexHull_mono
        rw [hV']
        refine insert_subset_insert ?_
        rw [hVM]
        exact inter_subset_left
  · exact insert_subset haL inter_subset_left

/-- **The edge clause of (d)** (`lem:cover-square-pyramid`): under the hypotheses of
`squarePyramid_of_twoFaceExcess_eq_one`, with the apex `a` and `V(R) = V(C) ∪ {a}`, the quadrilateral
`C` is a two-face of `R`; every edge `e` of `C` (a rank-two face of `R` inside `C`) lies in exactly two
two-faces of `R`, `C` and a triangle `L`, and any two-face `L ≠ C` over `e` is
`conv ({a} ∪ e)` with `V(L) = {a} ∪ V(e)`; conversely every two-face of `R` other than `C` is
`conv ({a} ∪ e)` for such an edge `e`. -/
theorem squarePyramid_twoFaces_of_twoFaceExcess_eq_one {H : Set E} (hH : PolytopeSet H)
    (h : twoFaceExcess H = 1)
    {C : Face H} (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4)
    {R : Face H} (hR : R.rank = 4) (hCR : C ≤ R)
    (hle : (extremePoints ℝ (R : Set E)).ncard ≤ 5 ∨
      Nat.card {L : Face (R : Set E) // L.rank = 3} ≤ 5) :
    ∃ a ∈ extremePoints ℝ H, a ∉ (C : Set E) ∧
      extremePoints ℝ (R : Set E) = insert a (extremePoints ℝ (C : Set E)) ∧
      (∃ C' : Face (R : Set E), (C' : Set E) = (C : Set E) ∧ C'.rank = 3) ∧
      (∀ e : Face (R : Set E), e.rank = 2 → (e : Set E) ⊆ (C : Set E) →
        Nat.card {L : Face (R : Set E) // L.rank = 3 ∧ e ≤ L} = 2 ∧
        ∀ L : Face (R : Set E), L.rank = 3 → e ≤ L → (L : Set E) ≠ (C : Set E) →
          (L : Set E) = convexHull ℝ (insert a (e : Set E)) ∧
          extremePoints ℝ (L : Set E) = insert a (extremePoints ℝ (e : Set E))) ∧
      (∀ L : Face (R : Set E), L.rank = 3 → (L : Set E) ≠ (C : Set E) →
        ∃ e : Face (R : Set E), e.rank = 2 ∧ (e : Set E) ⊆ (C : Set E) ∧
          (L : Set E) = convexHull ℝ (insert a (e : Set E))) := by
  classical
  obtain ⟨-, -, a, ha, haC, hV, hall, -⟩ :=
    squarePyramid_of_twoFaceExcess_eq_one hH h hC hC4 hR hCR hle
  obtain ⟨-, -, htri⟩ := facet_counts_of_twoFaceExcess_eq_one hH h hC hC4 hR hCR
  have hRpoly : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hH
  have hR3 : finrank ℝ (vectorSpan ℝ (R : Set E)) = 3 :=
    R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR
  have hCface : IsFaceOf (C : Set E) (R : Set E) := C.isFaceOf.of_subset R.isFaceOf hCR
  let C' : Face (R : Set E) := ⟨C, hCface⟩
  have hC'rk : C'.rank = 3 := hC
  have haR : a ∈ extremePoints ℝ (R : Set E) := hV ▸ mem_insert _ _
  have haRset : a ∈ (R : Set E) := extremePoints_subset haR
  have hTrk : (⟨R, IsFaceOf.self hRpoly.convex⟩ : Face (R : Set E)).rank = 4 := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one
      (⟨R, IsFaceOf.self hRpoly.convex⟩ : Face (R : Set E)) ⟨a, haRset⟩]
    change finrank ℝ (vectorSpan ℝ (R : Set E)) + 1 = 4
    omega
  -- the key facts for a two-face `L ≠ C` of `R`
  have hkey : ∀ L : Face (R : Set E), L.rank = 3 → (L : Set E) ≠ (C : Set E) →
      extremePoints ℝ (L : Set E) =
        insert a (extremePoints ℝ ((interFace L C' : Face (R : Set E)) : Set E)) ∧
      (L : Set E) = convexHull ℝ (insert a ((L : Set E) ∩ (C : Set E))) :=
    fun L hL hne ↦ extremePoints_eq_insert_inter (C := C') hRpoly haR hV (hall L hL hne)
  refine ⟨a, ha, haC, hV, ⟨C', rfl, hC'rk⟩, ?_, ?_⟩
  · intro e he2 heC
    have heC' : e ≤ C' := fun x hx ↦ heC hx
    refine ⟨?_, ?_⟩
    · have heT : e ≤ (⟨R, IsFaceOf.self hRpoly.convex⟩ : Face (R : Set E)) :=
        fun x hx ↦ e.isFaceOf.isExtreme.subset hx
      obtain ⟨hcard, hmid⟩ := Face.ncard_Ioo_eq_two hRpoly heT (by omega)
      have hset : {L : Face (R : Set E) | L.rank = 3 ∧ e ≤ L} =
          Set.Ioo e (⟨R, IsFaceOf.self hRpoly.convex⟩ : Face (R : Set E)) := by
        ext L
        simp only [mem_ofPred_eq, Set.mem_Ioo]
        constructor
        · rintro ⟨hL, heL⟩
          have hLT : L ≤ (⟨R, IsFaceOf.self hRpoly.convex⟩ : Face (R : Set E)) :=
            fun x hx ↦ L.isFaceOf.isExtreme.subset hx
          refine ⟨lt_of_le_of_ne heL fun hh ↦ ?_, lt_of_le_of_ne hLT fun hh ↦ ?_⟩
          · rw [← hh] at hL; omega
          · rw [hh] at hL; omega
        · rintro ⟨h1, h2⟩
          have := hmid L ⟨h1, h2⟩
          exact ⟨by omega, h1.le⟩
      rw [show Nat.card {L : Face (R : Set E) // L.rank = 3 ∧ e ≤ L} =
        ({L : Face (R : Set E) | L.rank = 3 ∧ e ≤ L}).ncard from Nat.card_coe_set_eq _, hset]
      exact hcard
    · intro L hL heL hne
      obtain ⟨hV1, hL1⟩ := hkey L hL hne
      have hMrk := rank_interFace_le_two hRpoly hL hC'rk hne
      have heM : e ≤ interFace L C' := fun x hx ↦ ⟨heL hx, heC hx⟩
      have hMe : interFace L C' = e :=
        (eq_of_le_of_rank_eq' hRpoly heM (by
          have := (Face.rank_strictMono hRpoly).monotone heM
          omega)).symm
      have hMset : (L : Set E) ∩ (C : Set E) = (e : Set E) :=
        congrArg (fun K : Face (R : Set E) ↦ (K : Set E)) hMe
      refine ⟨?_, ?_⟩
      · rw [← hMset]
        exact hL1
      · rw [hV1, hMe]
  · intro L hL hne
    obtain ⟨hV1, hL1⟩ := hkey L hL hne
    have hMrk := rank_interFace_le_two hRpoly hL hC'rk hne
    have h3 := htri L hL hne
    have haM : a ∉ extremePoints ℝ ((interFace L C' : Face (R : Set E)) : Set E) :=
      fun hh ↦ haC (extremePoints_subset hh).2
    have hfin : (extremePoints ℝ ((interFace L C' : Face (R : Set E)) : Set E)).Finite :=
      ((interFace L C').isFaceOf.polytopeSet hRpoly).extremePoints_finite
    have h2 : (extremePoints ℝ ((interFace L C' : Face (R : Set E)) : Set E)).ncard = 2 := by
      rw [hV1, Set.ncard_insert_of_notMem haM hfin] at h3
      omega
    have hrk2 : (interFace L C').rank = 2 := by
      have := ncard_extremePoints_eq_rank_of_rank_le_two hRpoly (interFace L C') hMrk
      omega
    exact ⟨interFace L C', hrk2, fun x hx ↦ hx.2, hL1⟩

end PolytopeSet

end KalaiD5
