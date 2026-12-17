module

public import KalaiD5.Short.Basic
public import KalaiD5.Short.TwentyFacets
public import KalaiD5.LocalGeometry.SmallPieces
public import KalaiD5.LocalGeometry.ProductTypeFaces
public import KalaiD5.LocalGeometry.TypeARidges
public import KalaiD5.Geometry.FaceInterval
public import KalaiD5.Geometry.FaceCovers
public import KalaiD5.Geometry.CentredFaceSpan

@[expose] public section

/-!
# Ridge neighbours of a triangle-product facet

Blueprint node `lem:ridge-neighbours`, setting (Δ); manuscript `kalai_d5_reduced.tex` L320–L327.

Let `P` be a five-polytope with `20` vertices, centred at `0`, and `F` a facet of `P` (a face of
rank `5`) of type `Δ₂ × Δ₂`. A *grid ridge* is a face `R` of `P` of rank `4` with `R ≤ F`; its
*ridge neighbour* is a facet `N ≠ F` of `P` with `R ≤ N`. There is no new definition; a neighbour is
a face `N : Face P` with `N.rank = 5`, `R ≤ N`, `N ≠ F`.

* `CentralAt.existsUnique_ridgeNeighbour`: a ridge of a facet has exactly one neighbour;
* (a) `Face.coe_inter_eq_of_ridgeNeighbour`: `N ∩ F = R`, and
  `Face.ridgeNeighbour_ne_of_ne`: distinct ridges of `F` have distinct neighbours;
* (b) `CentralAt.neg_notMem_ridgeNeighbour`: `N` contains no `-x` with `x ∈ R`;
* (c) `CentralAt.ridgeNeighbour_spec_of_charge_eq_zero`: if `N` is simple, it is a tetrahedral
  prism with eight vertices or a triangle product with nine, six of its vertices lie in `F`, and
  every face of rank `4` of `N` that contains a square of `N` has six vertices.

Finiteness of the vertex sets (`PolytopeSet.extremePoints_finite`) precedes every `Set.ncard`
comparison.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace Face

variable {P : Set E}

/-- **Lemma `lem:ridge-neighbours` (a), first clause.** A ridge neighbour `N ≠ F` of a ridge
`R ≤ F` meets `F` exactly in `R`. -/
theorem coe_inter_eq_of_ridgeNeighbour (hP : PolytopeSet P) {F R N : Face P} (hRF : R ≤ F)
    (hRN : R ≤ N) (hR : R.rank = 4) (hF : F.rank = 5) (hN : N.rank = 5) (hNF : N ≠ F) :
    (N : Set E) ∩ F = R :=
  coe_inter_eq_of_rank_eq_add_one hP hRN hRF (by omega) (by omega) hNF

/-- **Lemma `lem:ridge-neighbours` (a), second clause.** Neighbours of distinct ridges of `F` are
distinct: `N ∩ F = R` determines the ridge. -/
theorem ridgeNeighbour_ne_of_ne (hP : PolytopeSet P) {F R R' N N' : Face P} (hRF : R ≤ F)
    (hR'F : R' ≤ F) (hRN : R ≤ N) (hR'N' : R' ≤ N') (hR : R.rank = 4) (hR' : R'.rank = 4)
    (hF : F.rank = 5) (hN : N.rank = 5) (hN' : N'.rank = 5) (hNF : N ≠ F) (hN'F : N' ≠ F)
    (hRR' : R ≠ R') : N ≠ N' := by
  rintro rfl
  have h1 := coe_inter_eq_of_ridgeNeighbour hP hRF hRN hR hF hN hNF
  have h2 := coe_inter_eq_of_ridgeNeighbour hP hR'F hR'N' hR' hF hN hN'F
  exact hRR' (SetLike.ext' (h1.symm.trans h2))

end Face

namespace CentralAt

variable {P : Set E}

/-- **Lemma `lem:ridge-neighbours`, existence.** A ridge `R ≤ F` of a facet `F` of a full-dimensional
five-polytope lies in exactly one facet `N ≠ F` (a ridge lies in exactly two facets,
`Face.ncard_covers_eq_two_of_rank_add_two`). -/
theorem existsUnique_ridgeNeighbour (hP : PolytopeSet P) (hfull : FullDim P)
    (h5 : finrank ℝ E = 5) {F R : Face P} (hF : F.rank = 5) (hR : R.rank = 4) (hRF : R ≤ F) :
    ∃! N : Face P, N.rank = 5 ∧ R ≤ N ∧ N ≠ F := by
  have hspan := hfull.finrank_vectorSpan_eq_five h5
  have hne : P.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at hspan
    omega
  have htop := Face.rank_mk_self hP hne
  have hcard := Face.ncard_covers_eq_two_of_rank_add_two hP R (by omega)
  have hRFlt : R < F := lt_of_le_of_ne hRF fun h ↦ by rw [h] at hR; omega
  have hFmem : F ∈ {H : Face P | R < H ∧ H.rank = R.rank + 1} := ⟨hRFlt, by omega⟩
  obtain ⟨x, y, hxy, hxy'⟩ := Set.ncard_eq_two.1 hcard
  rw [hxy'] at hFmem
  have key : ∀ a b : Face P, a ≠ b → {H : Face P | R < H ∧ H.rank = R.rank + 1} = {a, b} →
      F = a → ∃! N : Face P, N.rank = 5 ∧ R ≤ N ∧ N ≠ F := by
    intro a b hab hs hFa
    have hbmem : b ∈ {H : Face P | R < H ∧ H.rank = R.rank + 1} := by
      rw [hs]; exact Set.mem_insert_of_mem _ rfl
    refine ⟨b, ⟨by have := hbmem.2; omega, hbmem.1.le, by rw [hFa]; exact hab.symm⟩, ?_⟩
    rintro N ⟨hN, hRN, hNF⟩
    have hNmem : N ∈ {H : Face P | R < H ∧ H.rank = R.rank + 1} :=
      ⟨lt_of_le_of_ne hRN fun h ↦ by rw [← h] at hN; omega, by omega⟩
    rw [hs] at hNmem
    rcases hNmem with rfl | rfl
    · exact absurd hFa.symm hNF
    · rfl
  rcases hFmem with h | h
  · exact key x y hxy hxy' h
  · rw [Set.pair_comm] at hxy'
    exact key y x hxy.symm hxy' h

/-- **Lemma `lem:ridge-neighbours` (b).** A ridge neighbour `N` of the ridge `R` contains no
point `-x` with `x ∈ R`: a facet of a centred polytope contains no antipodal pair. -/
theorem neg_notMem_ridgeNeighbour (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    {R N : Face P} (hN : N.rank = 5) (hRN : R ≤ N) {x : E} (hx : x ∈ (R : Set E)) :
    -x ∉ (N : Set E) := by
  have hspan := hfull.finrank_vectorSpan_eq_five h5
  have hNP : (N : Set E) ≠ P := N.coe_ne_of_rank_eq_finrank (by omega) (by omega)
  exact hc.neg_notMem_of_mem N.isFaceOf hNP (hRN hx)

/-- **Lemma `lem:ridge-neighbours` (c).** Under (Δ), let `N` be a ridge neighbour of the grid ridge
`R ≤ F` with `charge N = 0` (`N` simple). Then `N` is a tetrahedral prism with `8` vertices or a
triangle product with `9`; exactly six vertices of `N` lie in `F` (so `f₀(N) - 6 ∈ {2, 3}` lie
outside); and every face of rank `4` of `N` containing a square of `N` has six vertices. -/
theorem ridgeNeighbour_spec_of_charge_eq_zero (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h20 : (extremePoints ℝ P).ncard = 20)
    {F R N : Face P} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) (hR : R.rank = 4)
    (hRF : R ≤ F) (hN : N.rank = 5) (hRN : R ≤ N) (hNF : N ≠ F)
    (hch : charge (N : Set E) = 0) :
    ((CombEquiv (N : Set E) (simplexModel 3 ×ˢ simplexModel 1) ∧
          (extremePoints ℝ (N : Set E)).ncard = 8) ∨
        (CombEquiv (N : Set E) (simplexModel 2 ×ˢ simplexModel 2) ∧
          (extremePoints ℝ (N : Set E)).ncard = 9)) ∧
      (extremePoints ℝ (N : Set E) ∩ F).ncard = 6 ∧
      (extremePoints ℝ (N : Set E) \ F).ncard + 6 = (extremePoints ℝ (N : Set E)).ncard ∧
      ∀ C Q : Face (N : Set E), C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 4 → C ≤ Q →
        Q.rank = 4 → (extremePoints ℝ (Q : Set E)).ncard = 6 := by
  obtain ⟨hNpoly, hN4, -, hN10⟩ :=
    facet_standing_of_ncard_le_twenty hP hfull hc h5 h20.le hN
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have hNfin : (extremePoints ℝ (N : Set E)).Finite := hNpoly.extremePoints_finite
  have hRfin : (extremePoints ℝ (R : Set E)).Finite :=
    (R.isFaceOf.polytopeSet hP).extremePoints_finite
  -- `R` is a face of `F` of rank `4`, so it has six vertices
  have hR6 : (extremePoints ℝ (R : Set E)).ncard = 6 := by
    let R' : Face (F : Set E) := ⟨R, R.isFaceOf.of_subset F.isFaceOf hRF⟩
    have hR' : R'.rank = 4 := by rw [← hR]; exact Face.rank_eq_of_coe_eq rfl
    exact (hD.typeD_faces hFpoly).2.1 R' hR'
  -- `R < N`, so `f₀(N) > 6`
  have hRN' : R < N := lt_of_le_of_ne hRN fun h ↦ by rw [h] at hR; omega
  have hlt : 6 < (extremePoints ℝ (N : Set E)).ncard := by
    have := Set.ncard_lt_ncard (Face.extremePoints_ssubset_of_lt hP hRN') hNfin
    omega
  have hAD : (CombEquiv (N : Set E) (simplexModel 3 ×ˢ simplexModel 1) ∧
        (extremePoints ℝ (N : Set E)).ncard = 8) ∨
      (CombEquiv (N : Set E) (simplexModel 2 ×ˢ simplexModel 2) ∧
        (extremePoints ℝ (N : Set E)).ncard = 9) := by
    rcases hNpoly.combEquiv_of_charge_eq_zero hN4 hch hN10 with hS | hA | hD'
    · have := (hS.signature_simplex hNpoly hN4).1
      omega
    · exact Or.inl ⟨hA, (hA.signature_typeA hNpoly hN4).1⟩
    · exact Or.inr ⟨hD', (hD'.signature_typeD hNpoly hN4).1⟩
  -- the vertices of `N` in `F` are those of `N ∩ F = R`
  have hinter : extremePoints ℝ (N : Set E) ∩ (F : Set E) = extremePoints ℝ (R : Set E) := by
    have h1 := Face.coe_inter_eq_of_ridgeNeighbour hP hRF hRN hR hF hN hNF
    have h2 : extremePoints ℝ ((N : Set E) ∩ F) =
        extremePoints ℝ (N : Set E) ∩ extremePoints ℝ (F : Set E) :=
      N.isFaceOf.extremePoints_inter F.isFaceOf
    have h3 : extremePoints ℝ (N : Set E) = (N : Set E) ∩ extremePoints ℝ P :=
      N.isFaceOf.extremePoints_eq
    have h4 : extremePoints ℝ (F : Set E) = (F : Set E) ∩ extremePoints ℝ P :=
      F.isFaceOf.extremePoints_eq
    rw [← h1, h2, h3, h4]
    ext x
    simp only [mem_inter_iff]
    tauto
  have hNF6 : (extremePoints ℝ (N : Set E) ∩ (F : Set E)).ncard = 6 := by
    rw [hinter]; exact hR6
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (extremePoints ℝ (N : Set E))
    (F : Set E) hNfin
  refine ⟨hAD, hNF6, by omega, fun C Q hC hC4 hCQ hQ ↦ ?_⟩
  rcases hAD with ⟨hA, -⟩ | ⟨hD', -⟩
  · exact (hA.typeA_ridges hNpoly).2.2.1 C Q hC hC4 hCQ hQ
  · exact (hD'.typeD_faces hNpoly).2.1 Q hQ

end CentralAt

end KalaiD5
