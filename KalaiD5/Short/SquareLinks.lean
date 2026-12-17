module

public import KalaiD5.Short.PolygonLinkTrace
public import KalaiD5.Short.ProductLinksNeighbours

@[expose] public section

/-!
# Links of the grid squares

Blueprint node `lem:square-links`; manuscript `kalai_d5_reduced.tex` L321–L322, L329, L332.

Let `P` be a full-dimensional polytope in a real vector space `E` of dimension five. In Setting (Δ)
the grid square `S = S_ij` is a face of rank `3`, `A = A_i` and `B = B_j` are ridges (rank `4`) of the
facet `F` with `S ≤ A`, `S ≤ B`, `A ≠ B` (`lem:product-grid` (a)), and `N = N_i`, `N' = N'_j` are the
ridge neighbours of `A`, `B` (facets `≠ F` with `A ≤ N`, `B ≤ N'`). The statements below take these
faces as abstract faces of `P`, with `A ≠ B` as a hypothesis, and write
`q(S) = Nat.card {H : Face P // S ≤ H ∧ H.rank = 5}`.

* `PolytopeSet.ne_and_three_le_natCard_facets_of_ridgeNeighbours` (a): `N ≠ N'` and `3 ≤ q(S)`;
* `PolytopeSet.exists_ridge_inter_eq_of_natCard_facets_eq_three` (b): if `q(S) = 3`, then
  `N ∩ N'` is a ridge `Y` with `Y ∩ F = S`;
* `PolytopeSet.inter_eq_and_exists_facet_of_natCard_facets_ne_three` (c): if `q(S) ≠ 3`, then
  `N ∩ N' = S`, some facet `H ⊇ S` is outside `{F, N, N'}`, and every such `H` meets `F` exactly in
  `S`.

The general face-lattice facts are in `KalaiD5/Short/PolygonLinkTrace.lean`. There is no new
definition; the statements use only the hypotheses of their proofs.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- **Lemma `lem:square-links` (a).** The ridge neighbours `N, N'` of two distinct ridges `A, B` of
a facet `F` through `S` are distinct, so `F, N, N'` are three distinct facets through `S`, and
`3 ≤ q(S)`. -/
theorem PolytopeSet.ne_and_three_le_natCard_facets_of_ridgeNeighbours (hP : PolytopeSet P)
    {S A B F N N' : Face P} (hA : A.rank = 4) (hB : B.rank = 4) (hAB : A ≠ B) (hSA : S ≤ A)
    (hSB : S ≤ B) (hAF : A ≤ F) (hBF : B ≤ F) (hF : F.rank = 5) (hN : N.rank = 5)
    (hN' : N'.rank = 5) (hAN : A ≤ N) (hBN' : B ≤ N') (hNF : N ≠ F) (hN'F : N' ≠ F) :
    N ≠ N' ∧ 3 ≤ Nat.card {H : Face P // S ≤ H ∧ H.rank = 5} := by
  have hNN' := Face.ridgeNeighbour_ne_of_ne hP hAF hBF hAN hBN' hA hB hF hN hN' hNF hN'F hAB
  refine ⟨hNN', ?_⟩
  have := hP.finite_face
  set T : Set {H : Face P // S ≤ H ∧ H.rank = 5} :=
    {⟨F, hSA.trans hAF, hF⟩, ⟨N, hSA.trans hAN, hN⟩, ⟨N', hSB.trans hBN', hN'⟩} with hT
  have hcard : T.ncard = 3 := by
    refine Set.ncard_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · exact fun h ↦ hNF (congrArg Subtype.val h).symm
    · exact fun h ↦ hN'F (congrArg Subtype.val h).symm
    · exact fun h ↦ hNN' (congrArg Subtype.val h)
  rw [← hcard, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- Two distinct ridges `A ≠ B` through a face `S` of corank two below them meet exactly in `S`. -/
private lemma coe_inter_eq_of_ridges (hP : PolytopeSet P) {S A B : Face P} (hA : A.rank = 4)
    (hB : B.rank = 4) (hS : S.rank = 3) (hAB : A ≠ B) (hSA : S ≤ A) (hSB : S ≤ B) :
    (A : Set E) ∩ B = S :=
  Face.coe_inter_eq_of_rank_eq_add_one hP hSA hSB (by omega) (by omega) hAB

/-- **Lemma `lem:square-links` (b).** If exactly three facets contain `S`, then `N ∩ N'` is a ridge
`Y` of `P` with `Y ∩ F = S`. (The triangle-test instance is
`PolytopeSet.exists_qpRidge_of_natCard_facets_eq_three` with `d = 5` and
`(C, F, P, P', G, G') = (S, F, A, B, N, N')`.) -/
theorem PolytopeSet.exists_ridge_inter_eq_of_natCard_facets_eq_three (hP : PolytopeSet P)
    (hfull : FullDim P) (h5 : finrank ℝ E = 5) {S A B F N N' : Face P} (hS : S.rank = 3)
    (hA : A.rank = 4) (hB : B.rank = 4) (hAB : A ≠ B) (hSA : S ≤ A) (hSB : S ≤ B) (hAF : A ≤ F)
    (hBF : B ≤ F) (hF : F.rank = 5) (hN : N.rank = 5) (hN' : N'.rank = 5) (hAN : A ≤ N)
    (hBN' : B ≤ N') (hNF : N ≠ F) (hN'F : N' ≠ F)
    (hq : Nat.card {H : Face P // S ≤ H ∧ H.rank = 5} = 3) :
    ∃ Y : Face P, Y.rank = 4 ∧ (Y : Set E) = (N : Set E) ∩ N' ∧ (Y : Set E) ∩ F = S := by
  have hd := hfull.finrank_vectorSpan_eq_five h5
  obtain ⟨Y, hYr, hYe, -⟩ := hP.exists_qpRidge_of_natCard_facets_eq_three hd (C := S) (by omega)
    hF (hSA.trans hAF) (show A.rank + 1 = 5 by omega) (show B.rank + 1 = 5 by omega) hAB hSA hSB
    hAF hBF hN hN' hAN hBN' hNF hN'F hq
  refine ⟨Y, by omega, hYe, ?_⟩
  have hNF' := Face.coe_inter_eq_of_ridgeNeighbour hP hAF hAN hA hF hN hNF
  have hN'F' := Face.coe_inter_eq_of_ridgeNeighbour hP hBF hBN' hB hF hN' hN'F
  have hAB' := coe_inter_eq_of_ridges hP hA hB hS hAB hSA hSB
  refine Set.Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ⟨?_, (hSA.trans hAF) hz⟩)
  · have h1 : z ∈ (N : Set E) ∩ F := ⟨(hYe ▸ hz.1 : z ∈ (N : Set E) ∩ N').1, hz.2⟩
    have h2 : z ∈ (N' : Set E) ∩ F := ⟨(hYe ▸ hz.1 : z ∈ (N : Set E) ∩ N').2, hz.2⟩
    rw [hNF'] at h1
    rw [hN'F'] at h2
    rw [← hAB']
    exact ⟨h1, h2⟩
  · rw [hYe]
    exact ⟨(hSA.trans hAN) hz, (hSB.trans hBN') hz⟩

/-- **Lemma `lem:square-links` (c).** If `q(S) ≠ 3`, then `N ∩ N' = S`; there is a facet
`H ⊇ S` outside `{F, N, N'}`; and every such `H` meets `F` exactly in `S`. -/
theorem PolytopeSet.inter_eq_and_exists_facet_of_natCard_facets_ne_three (hP : PolytopeSet P)
    (hfull : FullDim P) (h5 : finrank ℝ E = 5) {S A B F N N' : Face P} (hS : S.rank = 3)
    (hA : A.rank = 4) (hB : B.rank = 4) (hAB : A ≠ B) (hSA : S ≤ A) (hSB : S ≤ B) (hAF : A ≤ F)
    (hBF : B ≤ F) (hF : F.rank = 5) (hN : N.rank = 5) (hN' : N'.rank = 5) (hAN : A ≤ N)
    (hBN' : B ≤ N') (hNF : N ≠ F) (hN'F : N' ≠ F)
    (hq : Nat.card {H : Face P // S ≤ H ∧ H.rank = 5} ≠ 3) :
    (N : Set E) ∩ N' = S ∧
      (∃ H : Face P, H.rank = 5 ∧ S ≤ H ∧ H ≠ F ∧ H ≠ N ∧ H ≠ N') ∧
      ∀ H : Face P, H.rank = 5 → S ≤ H → H ≠ F → H ≠ N → H ≠ N' → (H : Set E) ∩ F = S := by
  have hd := hfull.finrank_vectorSpan_eq_five h5
  have hSd : S.rank + 2 = 5 := by omega
  refine ⟨?_, hP.exists_facet_ne_of_natCard_facets_ne_three hd hSd hq F N N', ?_⟩
  · by_contra hne
    exact hq (hP.triangle_test hd hSd hF (hSA.trans hAF) (show A.rank + 1 = 5 by omega)
      (show B.rank + 1 = 5 by omega) hAB hSA hSB hAF hBF hN hN' hAN hBN' hNF hN'F |>.2 hne)
  · intro H hH hSH hHF hHN hHN'
    exact hP.coe_inter_eq_of_facet_ne_of_triangle hd hSd hF (hSA.trans hAF)
      (show A.rank + 1 = 5 by omega) (show B.rank + 1 = 5 by omega) hAB hSA hSB hAF hBF hN hN' hAN
      hBN' hNF hN'F hH hSH hHF hHN hHN'

end KalaiD5
