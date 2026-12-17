module

public import KalaiD5.Counting.RidgeMoments
public import KalaiD5.Counting.Slack
public import KalaiD5.Geometry.FaceInputs
public import KalaiD5.Geometry.FaceInterval
public import KalaiD5.LocalGeometry.FiveVertexSquare
public import KalaiD5.LocalGeometry.SquarePyramid

@[expose] public section

/-!
# A four-polytope with `D = 1`: one quadrilateral, two facets through it, square-pyramid facets

Blueprint node `lem:cover-square-pyramid`; manuscript `kalai_d5_reduced.tex` L275–L277.

Let `H` be a polytope of dimension four with `twoFaceExcess H = 1` (the excess `D(H)`). The two-faces
are the faces of rank `3` and the facets the faces of rank `4`.

* (a) `PolytopeSet.exists_square_of_twoFaceExcess_eq_one`: exactly one two-face has four vertices,
  all the others have three.
* (b) `PolytopeSet.exists_two_facets_inter_eq_of_rank_eq_three`: every two-face `C` (no hypothesis
  on the excess) lies in exactly two facets `R₁ ≠ R₂`, and `R₁ ∩ R₂ = C`.
* (c) `PolytopeSet.facet_counts_of_twoFaceExcess_eq_one`: for a facet `R ⊇ C` over the quadrilateral
  `C`: `f₀(R) ≥ 5`, `f₂(R) = 2 f₀(R) - 5`, and all two-faces of `R` other than `C` are triangles.
* (d) `PolytopeSet.squarePyramid_of_twoFaceExcess_eq_one`: if `f₀(R) ≤ 5` or `f₂(R) ≤ 5`, then
  `R` is a square pyramid with base `C` and an apex `a`, lying in exactly four two-faces of `R`.

No dimension-five argument and no central symmetry is used. Faces of faces are transported to faces
of `H` by `Face.ofFace`, which keeps the underlying set and the rank.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {H : Set E}

/-- The face `H` of a polytope `H` of dimension four has rank five. -/
private theorem rank_top_eq_five (hH : PolytopeSet H) (h4 : finrank ℝ (vectorSpan ℝ H) = 4) :
    (⟨H, IsFaceOf.self hH.convex⟩ : Face H).rank = 5 := by
  have hne : H.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at h4
    omega
  rw [Face.rank_eq_finrank_vectorSpan_add_one _ hne]
  exact congrArg (· + 1) h4

/-! ### (a) -/

/-- **(a) The quadrilateral** (`lem:cover-square-pyramid`): if the two-face excess of a polytope `H`
is `1`, then `H` has a two-face `C` with four vertices, and every other two-face has three. -/
theorem exists_square_of_twoFaceExcess_eq_one (hH : PolytopeSet H)
    (h : twoFaceExcess H = 1) :
    ∃ C : Face H, C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      ∀ C' : Face H, C'.rank = 3 → C' ≠ C → (extremePoints ℝ (C' : Set E)).ncard = 3 := by
  classical
  have := hH.finite_face
  have := Fintype.ofFinite {C : Face H // C.rank = 3}
  set g : {C : Face H // C.rank = 3} → ℤ :=
    fun C ↦ ((extremePoints ℝ (C.1 : Set E)).ncard : ℤ) - 3 with hg
  have hnn : ∀ C, 0 ≤ g C := fun C ↦ by
    have := three_le_ncard_extremePoints_twoFace hH C.1 C.2
    simp only [hg]
    omega
  have hsum : ∑ C, g C = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact h
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, g C₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp [hcon] at hsum
  have h1 : g C₀ ≤ 1 :=
    hsum ▸ Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ C₀)
  have h1' : g C₀ = 1 := by
    have := hnn C₀
    omega
  refine ⟨C₀.1, C₀.2, by simp only [hg] at h1'; omega, fun C' hC' hne ↦ ?_⟩
  have hne' : (⟨C', hC'⟩ : {C : Face H // C.rank = 3}) ≠ C₀ := fun h ↦ hne (congrArg Subtype.val h)
  have h2 : g C₀ + g ⟨C', hC'⟩ ≤ 1 := by
    rw [← hsum]
    have := Finset.sum_le_sum_of_subset_of_nonneg (s := {C₀, ⟨C', hC'⟩}) (t := Finset.univ)
      (f := g) (Finset.subset_univ _) (fun i _ _ ↦ hnn i)
    rwa [Finset.sum_pair hne'.symm] at this
  have := hnn ⟨C', hC'⟩
  have h3 : g ⟨C', hC'⟩ = 0 := by omega
  simp only [hg] at h3
  omega

/-- The quadrilateral is the only two-face with four vertices. -/
private theorem eq_of_ncard_eq_four (hH : PolytopeSet H) (h : twoFaceExcess H = 1)
    {C C' : Face H} (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4)
    (hC' : C'.rank = 3) (hC'4 : (extremePoints ℝ (C' : Set E)).ncard = 4) : C' = C := by
  obtain ⟨C₀, h0, h04, hall⟩ := exists_square_of_twoFaceExcess_eq_one hH h
  by_contra hne
  have h1 : C = C₀ := by
    by_contra h1
    have := hall C hC h1
    omega
  have := hall C' hC' (fun h2 ↦ hne (h2.trans h1.symm))
  omega

/-! ### (b) -/

/-- **(b) Two facets through a two-face** (`lem:cover-square-pyramid`): in a polytope of dimension
four, every face `C` of rank `3` lies in exactly two faces `R₁ ≠ R₂` of rank `4`, and
`R₁ ∩ R₂ = C`. -/
theorem exists_two_facets_inter_eq_of_rank_eq_three (hH : PolytopeSet H)
    (h4 : finrank ℝ (vectorSpan ℝ H) = 4) (C : Face H) (hC : C.rank = 3) :
    ∃ R₁ R₂ : Face H, R₁.rank = 4 ∧ R₂.rank = 4 ∧ R₁ ≠ R₂ ∧ C ≤ R₁ ∧ C ≤ R₂ ∧
      (R₁ : Set E) ∩ R₂ = C ∧ ∀ R : Face H, R.rank = 4 → C ≤ R → R = R₁ ∨ R = R₂ := by
  have hcov := Face.ncard_covers_eq_two_of_rank_add_two hH C (by
    rw [rank_top_eq_five hH h4, hC])
  rw [hC] at hcov
  obtain ⟨R₁, R₂, hne, hset⟩ := Set.ncard_eq_two.1 hcov
  have h1 : R₁ ∈ {K : Face H | C < K ∧ K.rank = 3 + 1} := by rw [hset]; simp
  have h2 : R₂ ∈ {K : Face H | C < K ∧ K.rank = 3 + 1} := by rw [hset]; simp
  have hmono := Face.rank_strictMono hH (P := H)
  set I : Face H := ⟨(R₁ : Set E) ∩ R₂, R₁.isFaceOf.inter R₂.isFaceOf⟩ with hI
  have hIR₁ : I ≤ R₁ := inter_subset_left
  have hIR₂ : I ≤ R₂ := inter_subset_right
  have hCI : C ≤ I := subset_inter h1.1.le h2.1.le
  have hr1 : R₁.rank = 4 := h1.2
  have hr2 : R₂.rank = 4 := h2.2
  have hI1 : I ≠ R₁ := by
    intro h
    rw [h] at hIR₂
    rcases hIR₂.lt_or_eq with hlt | heq
    · have := hmono hlt; omega
    · exact hne heq
  have hIlt : I < R₁ := lt_of_le_of_ne hIR₁ hI1
  have hrI : I.rank < 4 := hr1 ▸ hmono hIlt
  have hCIeq : C = I := by
    refine (hCI.lt_or_eq).resolve_left fun hlt ↦ ?_
    have := hmono hlt
    omega
  refine ⟨R₁, R₂, hr1, hr2, hne, h1.1.le, h2.1.le, ?_, fun R hR hCR ↦ ?_⟩
  · rw [hCIeq]; rfl
  · have hR' : R ∈ {K : Face H | C < K ∧ K.rank = 3 + 1} := by
      refine ⟨lt_of_le_of_ne hCR ?_, hR⟩
      rintro rfl
      omega
    rw [hset] at hR'
    simpa using hR'

/-! ### (c) -/

/-- Every two-face other than the quadrilateral `C` is a triangle (as sets). -/
private theorem ncard_eq_three_of_ne (hH : PolytopeSet H) (h : twoFaceExcess H = 1)
    {C : Face H} (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4)
    {C' : Face H} (hC' : C'.rank = 3) (hne : (C' : Set E) ≠ C) :
    (extremePoints ℝ (C' : Set E)).ncard = 3 := by
  obtain ⟨C₀, h0, h04, hall⟩ := exists_square_of_twoFaceExcess_eq_one hH h
  have h1 : C = C₀ := by
    by_contra h1
    have := hall C hC h1
    omega
  exact hall C' hC' fun h2 ↦ hne (by rw [h2, h1])

/-- **(c) The facets over the quadrilateral** (`lem:cover-square-pyramid`): if `H` has two-face
excess `1`, `C` is a two-face with four vertices and `R` a facet containing `C`, then `f₀(R) ≥ 5`,
`f₂(R) = 2 f₀(R) - 5`, and every two-face of `R` other than `C` is a triangle. -/
theorem facet_counts_of_twoFaceExcess_eq_one (hH : PolytopeSet H) (h : twoFaceExcess H = 1)
    {C : Face H} (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4)
    {R : Face H} (hR : R.rank = 4) (hCR : C ≤ R) :
    5 ≤ (extremePoints ℝ (R : Set E)).ncard ∧
      (Nat.card {L : Face (R : Set E) // L.rank = 3} : ℤ) =
        2 * (extremePoints ℝ (R : Set E)).ncard - 5 ∧
      ∀ L : Face (R : Set E), L.rank = 3 → (L : Set E) ≠ C →
        (extremePoints ℝ (L : Set E)).ncard = 3 := by
  classical
  have hRpoly : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hH
  have hR3 : finrank ℝ (vectorSpan ℝ (R : Set E)) = 3 :=
    R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR
  have hCface : IsFaceOf (C : Set E) (R : Set E) := C.isFaceOf.of_subset R.isFaceOf hCR
  have htri : ∀ L : Face (R : Set E), L.rank = 3 → (L : Set E) ≠ C →
      (extremePoints ℝ (L : Set E)).ncard = 3 := fun L hL hne ↦
    ncard_eq_three_of_ne hH h hC hC4 (C' := R.ofFace L) hL hne
  refine ⟨?_, ?_, htri⟩
  · -- `V(C) ⊆ V(R)`, strictly, since `C ≠ R`
    have hsub : extremePoints ℝ (C : Set E) ⊆ extremePoints ℝ (R : Set E) := by
      rw [hCface.extremePoints_eq]
      exact inter_subset_right
    have hle := Set.ncard_le_ncard hsub hRpoly.extremePoints_finite
    by_contra hlt
    have heq : extremePoints ℝ (C : Set E) = extremePoints ℝ (R : Set E) :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) hRpoly.extremePoints_finite
    have hCR' : (C : Set E) = R := by
      calc (C : Set E) = convexHull ℝ (extremePoints ℝ (C : Set E)) :=
            (C.isFaceOf.polytopeSet hH).convexHull_extremePoints.symm
        _ = convexHull ℝ (extremePoints ℝ (R : Set E)) := by rw [heq]
        _ = R := hRpoly.convexHull_extremePoints
    have : C = R := SetLike.coe_injective hCR'
    rw [this] at hC
    omega
  · -- the excess of `R` is `1`
    have hex : twoFaceExcess (R : Set E) = 1 := by
      let C₁ : {L : Face (R : Set E) // L.rank = 3} := ⟨⟨C, hCface⟩, hC⟩
      rw [twoFaceExcess, finsum_eq_single _ C₁]
      · show ((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3 = 1
        omega
      · intro L hL
        have := htri L.1 L.2 fun he ↦ hL (Subtype.ext (SetLike.coe_injective he))
        show ((extremePoints ℝ (L.1 : Set E)).ncard : ℤ) - 3 = 0
        omega
    have := hRpoly.twoFaceExcess_eq_of_finrank_eq_three hR3
    omega

/-! ### (d) -/

/-- **(d) Square pyramids** (`lem:cover-square-pyramid`): under the hypotheses of (c), if
`f₀(R) ≤ 5` or `f₂(R) ≤ 5`, then `f₀(R) = f₂(R) = 5`, and `R` is a square pyramid with base `C`:
`V(R) = V(C) ∪ {a}` for a vertex `a` of `H` outside `C`, the apex `a` lies in every two-face of `R`
other than `C`, so in exactly four two-faces of `R`. -/
theorem squarePyramid_of_twoFaceExcess_eq_one (hH : PolytopeSet H) (h : twoFaceExcess H = 1)
    {C : Face H} (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4)
    {R : Face H} (hR : R.rank = 4) (hCR : C ≤ R)
    (hle : (extremePoints ℝ (R : Set E)).ncard ≤ 5 ∨
      Nat.card {L : Face (R : Set E) // L.rank = 3} ≤ 5) :
    (extremePoints ℝ (R : Set E)).ncard = 5 ∧
      Nat.card {L : Face (R : Set E) // L.rank = 3} = 5 ∧
      ∃ a ∈ extremePoints ℝ H, a ∉ (C : Set E) ∧
        extremePoints ℝ (R : Set E) = insert a (extremePoints ℝ (C : Set E)) ∧
        (∀ L : Face (R : Set E), L.rank = 3 → (L : Set E) ≠ C → a ∈ (L : Set E)) ∧
        Nat.card {L : Face (R : Set E) // L.rank = 3 ∧ a ∈ (L : Set E)} = 4 := by
  classical
  obtain ⟨h5, hcnt, -⟩ := facet_counts_of_twoFaceExcess_eq_one hH h hC hC4 hR hCR
  have hn : (extremePoints ℝ (R : Set E)).ncard = 5 := by omega
  have hf : Nat.card {L : Face (R : Set E) // L.rank = 3} = 5 := by omega
  refine ⟨hn, hf, ?_⟩
  have hRpoly : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hH
  have hR3 : finrank ℝ (vectorSpan ℝ (R : Set E)) = 3 :=
    R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR
  obtain ⟨B, a, hB3, hB4, hdiff, hall, -⟩ := exists_squarePyramid_base hRpoly hR3 hn hf
  have hBC : R.ofFace B = C := eq_of_ncard_eq_four hH h hC hC4 (C' := R.ofFace B) hB3 hB4
  have hBset : (B : Set E) = C := congrArg (fun K : Face H ↦ (K : Set E)) hBC
  have haR : a ∈ extremePoints ℝ (R : Set E) ∧ a ∉ (B : Set E) := by
    have : a ∈ extremePoints ℝ (R : Set E) \ (B : Set E) := hdiff ▸ Set.mem_singleton a
    exact this
  have hVB : extremePoints ℝ (B : Set E) = (B : Set E) ∩ extremePoints ℝ (R : Set E) :=
    B.isFaceOf.extremePoints_eq
  have hVR : extremePoints ℝ (R : Set E) = (R : Set E) ∩ extremePoints ℝ H :=
    R.isFaceOf.extremePoints_eq
  refine ⟨a, (hVR ▸ haR.1).2, hBset ▸ haR.2, ?_, fun L hL hne ↦ hall L hL fun hLB ↦ hne ?_, ?_⟩
  · -- `V(R) = V(C) ∪ {a}`
    rw [← hBset, hVB]
    ext x
    constructor
    · intro hx
      by_cases hxB : x ∈ (B : Set E)
      · exact Or.inr ⟨hxB, hx⟩
      · left
        have : x ∈ extremePoints ℝ (R : Set E) \ (B : Set E) := ⟨hx, hxB⟩
        rw [hdiff] at this
        exact this
    · rintro (rfl | ⟨-, hx⟩)
      · exact haR.1
      · exact hx
  · rw [hLB, hBset]
  · -- exactly four two-faces contain `a`
    have hset : {L : Face (R : Set E) | L.rank = 3 ∧ a ∈ (L : Set E)} =
        {L : Face (R : Set E) | L.rank = 3} \ {B} := by
      ext L
      simp only [mem_ofPred_eq, mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨hL, haL⟩
        exact ⟨hL, fun hLB ↦ haR.2 (hLB ▸ haL)⟩
      · rintro ⟨hL, hLB⟩
        exact ⟨hL, hall L hL hLB⟩
    have h1 : Nat.card {L : Face (R : Set E) // L.rank = 3 ∧ a ∈ (L : Set E)} =
        ({L : Face (R : Set E) | L.rank = 3} \ {B}).ncard := by
      rw [← hset]
      exact Nat.card_coe_set_eq _
    have h2 : Nat.card {L : Face (R : Set E) // L.rank = 3} =
        {L : Face (R : Set E) | L.rank = 3}.ncard := Nat.card_coe_set_eq _
    rw [h1, Set.ncard_sdiff_singleton_of_mem (show B ∈ {L : Face (R : Set E) | L.rank = 3} from hB3)]
    omega

end PolytopeSet

end KalaiD5
