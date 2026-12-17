module

public import KalaiD5.Short.Basic
public import KalaiD5.Short.ExtraPair
public import KalaiD5.Short.TypeDGrid
public import KalaiD5.LocalGeometry.SmallPieces
public import KalaiD5.LocalGeometry.ProductTypeFaces
public import KalaiD5.Geometry.FaceInterval
public import KalaiD5.Geometry.FaceCovers

@[expose] public section

/-!
# Facets meeting a triangle-product facet in a square

Blueprint node `lem:square-only`; manuscript `kalai_d5_reduced.tex` L315–L319.

Let `P` be a five-polytope with `20` vertices, centred at `0`, `K` a facet of `P` of type
`Δ₂ × Δ₂` and `G` a facet of `P` with `G ∩ K = C` a square (a face of rank `3` with four
vertices). Then

* (a) `CentralAt.ncard_extremePoints_facet_le_eight_of_inter_typeD_eq_square`:
  `f₀(G ∩ -K) ≤ 3` and `f₀(G) ≤ 8`;
* (b) `Face.ncard_extremePoints_add_two_le_of_rank_eq_add_two` (any dimension): a face two ranks above
  `C` has at least two more vertices, hence `f₀(G) ≥ 6`;
* (c) `CentralAt.one_le_charge_facet_of_inter_typeD_eq_square`: `G` is nonsimple, `1 ≤ charge G`, and
  `6 ≤ f₀(G)`.

Finiteness of the vertex sets (`PolytopeSet.extremePoints_finite`) precedes every `Set.ncard`
comparison.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace Face

/-- **Lemma `lem:square-only` (b), general form.** If `C ≤ G` are faces of a polytope `X` with
`rk G = rk C + 2`, then `G` has at least two more vertices than `C`: a face lies strictly between
them (`Face.ncard_Ioo_eq_two`), and a strictly larger face has strictly more vertices. -/
theorem ncard_extremePoints_add_two_le_of_rank_eq_add_two {X : Set E} (hX : PolytopeSet X)
    {C G : Face X} (hCG : C ≤ G) (hr : G.rank = C.rank + 2) :
    (extremePoints ℝ (C : Set E)).ncard + 2 ≤ (extremePoints ℝ (G : Set E)).ncard := by
  have hcard := (ncard_Ioo_eq_two hX hCG hr).1
  obtain ⟨R, hR⟩ : (Set.Ioo C G).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  have h1 := extremePoints_ssubset_of_lt hX hR.1
  have h2 := extremePoints_ssubset_of_lt hX hR.2
  have hGfin : (extremePoints ℝ (G : Set E)).Finite :=
    (G.isFaceOf.polytopeSet hX).extremePoints_finite
  have hRfin : (extremePoints ℝ (R : Set E)).Finite :=
    (R.isFaceOf.polytopeSet hX).extremePoints_finite
  have a1 := Set.ncard_lt_ncard h1 hRfin
  have a2 := Set.ncard_lt_ncard h2 hGfin
  omega

end Face

namespace CentralAt

variable {P : Set E}

/-- The vertex bounds of `lem:square-only` (a), in the form used for (c):
`f₀(G ∩ -K) ≤ 3` and `f₀(G) ≤ f₀(G ∩ -K) + 5`. -/
private theorem ncard_extremePoints_facet_le_of_inter_typeD_eq_square (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ P).ncard = 20) (K G C : Face P) (hK : K.rank = 5) (hG : G.rank = 5)
    (hD : CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 2)) (hC : C.rank = 3)
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hGK : (G : Set E) ∩ K = C) :
    (extremePoints ℝ ((G : Set E) ∩ -(K : Set E))).ncard ≤ 3 ∧
      (extremePoints ℝ (G : Set E)).ncard ≤
        (extremePoints ℝ ((G : Set E) ∩ -(K : Set E))).ncard + 5 := by
  have hKpoly : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hP
  have hKdim : finrank ℝ (vectorSpan ℝ (K : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one K (k := 4) hK
  have hP5 : finrank ℝ (vectorSpan ℝ P) = 5 := hfull.finrank_vectorSpan_eq_five h5
  have hne : ∀ F : Face P, F.rank = 5 → (F : Set E) ≠ P := fun F hF hFP ↦ by
    have := Face.finrank_vectorSpan_of_rank_eq_add_one F (k := 4) hF
    rw [hFP] at this
    omega
  have hKP : (K : Set E) ≠ P := hne K hK
  have hGP : (G : Set E) ≠ P := hne G hG
  have hf9 := (hD.signature_typeD hKpoly hKdim).1
  have hcard20 : (extremePoints ℝ P).ncard = 2 * (extremePoints ℝ (K : Set E)).ncard + 2 := by
    omega
  obtain ⟨-, w, -, -, hwK, hwK', hw⟩ :=
    hc.exists_extremePoints_eq_union_pair hP (K := (K : Set E)) K.isFaceOf hKP hcard20
  obtain ⟨-, -, hsplit, hw1⟩ := hc.ncard_extremePoints_eq_add_add_of_extraPair hP
    (K := (K : Set E)) K.isFaceOf hKP hwK hwK' hw (G := (G : Set E)) G.isFaceOf hGP
  obtain ⟨hface, -, hdisj, hcard⟩ := hc.neg_inter_face_spec (K := (K : Set E)) K.isFaceOf
    (G := (G : Set E)) G.isFaceOf hGP
  have hCK : (C : Set E) ⊆ (K : Set E) := by rw [← hGK]; exact inter_subset_right
  let C' : Face (K : Set E) := ⟨C, C.isFaceOf.of_subset K.isFaceOf hCK⟩
  have hC' : C'.rank = 3 := by rw [← hC]; exact Face.rank_eq_of_coe_eq rfl
  let D : Face (K : Set E) := ⟨-(G : Set E) ∩ K, hface⟩
  have hCD : Disjoint (C' : Set E) (D : Set E) := by
    show Disjoint (C : Set E) (-(G : Set E) ∩ K)
    rw [← hGK]; exact hdisj.symm
  have hle : (extremePoints ℝ (D : Set E)).ncard ≤ 3 :=
    CombEquiv.typeD_ncard_extremePoints_le_three_of_disjoint hKpoly hD C' D hC' hC4 hCD
  have hGKe : (extremePoints ℝ ((G : Set E) ∩ K)).ncard = 4 := by rw [hGK]; exact hC4
  have hle' : (extremePoints ℝ ((G : Set E) ∩ -(K : Set E))).ncard ≤ 3 := by
    rw [hcard]; exact hle
  exact ⟨hle', by omega⟩

/-- **Lemma `lem:square-only` (a).** For a five-polytope `P` with `20` vertices centred at `0`, a
facet `K` of type `Δ₂ × Δ₂` and a facet `G` meeting `K` in a square `C`:
`f₀(G ∩ -K) ≤ 3` and `f₀(G) ≤ 8`. -/
theorem ncard_extremePoints_facet_le_eight_of_inter_typeD_eq_square (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ P).ncard = 20) (K G C : Face P) (hK : K.rank = 5) (hG : G.rank = 5)
    (hD : CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 2)) (hC : C.rank = 3)
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hGK : (G : Set E) ∩ K = C) :
    (extremePoints ℝ ((G : Set E) ∩ -(K : Set E))).ncard ≤ 3 ∧
      (extremePoints ℝ (G : Set E)).ncard ≤ 8 := by
  obtain ⟨h1, h2⟩ := ncard_extremePoints_facet_le_of_inter_typeD_eq_square hP hfull hc h5 h20 K G C
    hK hG hD hC hC4 hGK
  exact ⟨h1, by omega⟩

/-- **Lemma `lem:square-only` (b), (c).** Under the hypotheses of (a), `6 ≤ f₀(G)` and `G` is
nonsimple: `1 ≤ charge G`. -/
theorem one_le_charge_facet_of_inter_typeD_eq_square (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ P).ncard = 20) (K G C : Face P) (hK : K.rank = 5) (hG : G.rank = 5)
    (hD : CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 2)) (hC : C.rank = 3)
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hGK : (G : Set E) ∩ K = C) :
    6 ≤ (extremePoints ℝ (G : Set E)).ncard ∧ 1 ≤ charge (G : Set E) := by
  obtain ⟨hT3, hG8⟩ := ncard_extremePoints_facet_le_of_inter_typeD_eq_square hP hfull hc h5 h20 K G
    C hK hG hD hC hC4 hGK
  have hCG' : (C : Set E) ⊆ (G : Set E) := by rw [← hGK]; exact inter_subset_left
  have hCK : (C : Set E) ⊆ (K : Set E) := by rw [← hGK]; exact inter_subset_right
  have hCG : C ≤ G := hCG'
  have h6 : 6 ≤ (extremePoints ℝ (G : Set E)).ncard := by
    have := Face.ncard_extremePoints_add_two_le_of_rank_eq_add_two hP hCG (by omega)
    omega
  refine ⟨h6, ?_⟩
  have hGpoly : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hP
  have hGdim : finrank ℝ (vectorSpan ℝ (G : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one G (k := 4) hG
  have hnn := hGpoly.charge_nonneg_of_finrank_eq_four hGdim
  by_contra hlt
  have hu : charge (G : Set E) = 0 := by omega
  have h8 : (extremePoints ℝ (G : Set E)).ncard ≤ 8 := by
    have := (ncard_extremePoints_facet_le_eight_of_inter_typeD_eq_square hP hfull hc h5 h20 K G C
      hK hG hD hC hC4 hGK).2
    exact this
  rcases hGpoly.combEquiv_of_charge_eq_zero hGdim hu (by omega) with hS | hA | hD'
  · have := (hS.signature_simplex hGpoly hGdim).1
    omega
  · -- tetrahedral prism: `f₀ G = 8`, so `f₀ (G ∩ -K) = 3`; the last clause of `typeA_faces`
    have h8' := (hA.signature_typeA hGpoly hGdim).1
    have hT3' : (extremePoints ℝ ((G : Set E) ∩ -(K : Set E))).ncard = 3 := by omega
    let C' : Face (G : Set E) := ⟨C, C.isFaceOf.of_subset G.isFaceOf hCG'⟩
    let T : Face (G : Set E) := ⟨(G : Set E) ∩ -(K : Set E),
      (G.isFaceOf.inter (hc.isFaceOf_neg K.isFaceOf)).of_subset G.isFaceOf inter_subset_left⟩
    have hC' : C'.rank = 3 := by rw [← hC]; exact Face.rank_eq_of_coe_eq rfl
    have hKP : (K : Set E) ≠ P := fun hKP ↦ by
      have := Face.finrank_vectorSpan_of_rank_eq_add_one K (k := 4) hK
      rw [hKP, hfull.finrank_vectorSpan_eq_five h5] at this
      omega
    have hdisj : Disjoint (C' : Set E) (T : Set E) := by
      rw [Set.disjoint_left]
      intro x hxC hxT
      have hxK : x ∈ (K : Set E) := by
        have : x ∈ (G : Set E) ∩ K := hGK ▸ hxC
        exact this.2
      have hxK' : x ∈ -(K : Set E) := hxT.2
      have hempty : (K : Set E) ∩ -(K : Set E) = ∅ := hc.inter_neg_eq_empty K.isFaceOf hKP
      have : x ∈ (K : Set E) ∩ -(K : Set E) := ⟨hxK, hxK'⟩
      rw [hempty] at this
      exact this
    have := (hA.typeA_faces hGpoly).2.2.2.2 C' T hC' hC4 hdisj (by
      show 3 ≤ (extremePoints ℝ ((G : Set E) ∩ -(K : Set E))).ncard
      omega)
    have h4 : (extremePoints ℝ ((G : Set E) ∩ -(K : Set E))).ncard = 4 := this.2
    omega
  · have := (hD'.signature_typeD hGpoly hGdim).1
    omega

end CentralAt

end KalaiD5
