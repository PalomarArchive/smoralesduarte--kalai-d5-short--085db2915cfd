module

public import KalaiD5.Short.SquareLinks
public import KalaiD5.Short.ExtraPair

@[expose] public section

/-!
# Short squares at a simple neighbour

Blueprint node `lem:short-square`; manuscript `kalai_d5_reduced.tex` L321–L324.

Let `P` be a full-dimensional polytope with `20` vertices centred at `0` in a real vector space `E`
of dimension five, `F` a facet of type `Δ₂ × Δ₂` with extra pair `{w, -w}`
(`CentralAt.exists_extremePoints_eq_union_pair`), `S` a square of `F` (rank `3`, four vertices)
that is the intersection of the two ridges `A ≠ B` of `F`, with `N`, `N'` the ridge neighbours of
`A`, `B`. If `S` is short (`q(S) = 3`) and `N` or `N'` is simple, then `R = N ∩ N'` is a ridge with
`R ∩ F = S` and `vert R = vert S ∪ {-x, w'}` for `w' ∈ {w, -w}`, where `x` is the vertex of `F`
outside `A ∪ B` (the grid vertex `x_ij` of (Δ)).

* `CentralAt.eq_of_mem_extremePoints_of_notMem_of_typeD`: a counting lemma, `x` is the only vertex
  of `F` in neither `A` nor `B` (`9 = f₀(F)`, `6 = f₀(A) = f₀(B)`, `4 = f₀(S)`);
* `CentralAt.extremePoints_ridge_eq_of_short_square`: the lemma itself.

There are no new definitions. Finiteness of vertex sets precedes every `Set.ncard` comparison.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

namespace CentralAt

/-- **Grid vertex is unique.** In a facet `F` of type `Δ₂ × Δ₂`, two distinct ridges `A ≠ B`
through a square `S` of corank two (four vertices) cover eight of the nine vertices of `F`, so at
most one vertex of `F` lies in neither `A` nor `B`. -/
theorem eq_of_mem_extremePoints_of_notMem_of_typeD (hP : PolytopeSet P) {S A B F : Face P}
    (hS : S.rank = 3) (hS4 : (extremePoints ℝ (S : Set E)).ncard = 4) (hA : A.rank = 4)
    (hB : B.rank = 4) (hAB : A ≠ B) (hSA : S ≤ A) (hSB : S ≤ B) (hAF : A ≤ F) (hBF : B ≤ F)
    (hF : F.rank = 5) (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2))
    {x y : E} (hx : x ∈ extremePoints ℝ (F : Set E)) (hxA : x ∉ (A : Set E))
    (hxB : x ∉ (B : Set E)) (hy : y ∈ extremePoints ℝ (F : Set E)) (hyA : y ∉ (A : Set E))
    (hyB : y ∉ (B : Set E)) : y = x := by
  by_contra hne
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have hFfin : (extremePoints ℝ (F : Set E)).Finite := hFpoly.extremePoints_finite
  have hF4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one F (k := 4) hF
  have hf9 := (hD.signature_typeD hFpoly hF4).1
  have hAfin : (extremePoints ℝ (A : Set E)).Finite :=
    (A.isFaceOf.polytopeSet hP).extremePoints_finite
  have hBfin : (extremePoints ℝ (B : Set E)).Finite :=
    (B.isFaceOf.polytopeSet hP).extremePoints_finite
  have hA6 : (extremePoints ℝ (A : Set E)).ncard = 6 := by
    let A' : Face (F : Set E) := ⟨A, A.isFaceOf.of_subset F.isFaceOf hAF⟩
    have hA' : A'.rank = 4 := by rw [← hA]; exact Face.rank_eq_of_coe_eq rfl
    exact (hD.typeD_faces hFpoly).2.1 A' hA'
  have hB6 : (extremePoints ℝ (B : Set E)).ncard = 6 := by
    let B' : Face (F : Set E) := ⟨B, B.isFaceOf.of_subset F.isFaceOf hBF⟩
    have hB' : B'.rank = 4 := by rw [← hB]; exact Face.rank_eq_of_coe_eq rfl
    exact (hD.typeD_faces hFpoly).2.1 B' hB'
  have hABS : (A : Set E) ∩ B = S :=
    Face.coe_inter_eq_of_rank_eq_add_one hP hSA hSB (by omega) (by omega) hAB
  have hinter : extremePoints ℝ (A : Set E) ∩ extremePoints ℝ (B : Set E) =
      extremePoints ℝ (S : Set E) := by
    have h : extremePoints ℝ ((A : Set E) ∩ B) =
        extremePoints ℝ (A : Set E) ∩ extremePoints ℝ (B : Set E) :=
      A.isFaceOf.extremePoints_inter B.isFaceOf
    rw [hABS] at h
    exact h.symm
  have hunion := Set.ncard_union_add_ncard_inter (extremePoints ℝ (A : Set E))
    (extremePoints ℝ (B : Set E)) hAfin hBfin
  rw [hinter] at hunion
  have hsub : extremePoints ℝ (A : Set E) ∪ extremePoints ℝ (B : Set E) ⊆
      extremePoints ℝ (F : Set E) := by
    have h1 : extremePoints ℝ (A : Set E) = (A : Set E) ∩ extremePoints ℝ P :=
      A.isFaceOf.extremePoints_eq
    have h2 : extremePoints ℝ (B : Set E) = (B : Set E) ∩ extremePoints ℝ P :=
      B.isFaceOf.extremePoints_eq
    have h3 : extremePoints ℝ (F : Set E) = (F : Set E) ∩ extremePoints ℝ P :=
      F.isFaceOf.extremePoints_eq
    rw [h1, h2, h3]
    exact union_subset (inter_subset_inter_left _ hAF) (inter_subset_inter_left _ hBF)
  set U := extremePoints ℝ (A : Set E) ∪ extremePoints ℝ (B : Set E) with hU
  have hxU : x ∉ U := fun h ↦ h.elim (fun h ↦ hxA h.1) (fun h ↦ hxB h.1)
  have hyU : y ∉ U := fun h ↦ h.elim (fun h ↦ hyA h.1) (fun h ↦ hyB h.1)
  have hUfin : U.Finite := hAfin.union hBfin
  have hbig : insert x (insert y U) ⊆ extremePoints ℝ (F : Set E) :=
    insert_subset hx (insert_subset hy hsub)
  have hcard := Set.ncard_le_ncard hbig hFfin
  rw [Set.ncard_insert_of_notMem (by simp [Ne.symm hne, hxU]) (hUfin.insert y),
    Set.ncard_insert_of_notMem hyU hUfin] at hcard
  generalize (extremePoints ℝ (F : Set E)).ncard = nF at hcard hf9
  generalize U.ncard = nU at hcard hunion
  generalize (extremePoints ℝ (A : Set E)).ncard = nA at hunion hA6
  generalize (extremePoints ℝ (B : Set E)).ncard = nB at hunion hB6
  omega

/-- **Lemma `lem:short-square`.** Let `P` be a five-polytope with `20` vertices centred at `0`, `F`
a facet of type `Δ₂ × Δ₂` with extra pair `{w, -w}`, and `S`, `A ≠ B`, `N`, `N'` as in
`PolytopeSet.exists_ridge_inter_eq_of_natCard_facets_eq_three`. If the square `S` is short
(`q(S) = 3`), `N` or `N'` is simple, and `x` is a vertex of `F` outside `A` and `B`, then
`R = N ∩ N'` is a ridge with `R ∩ F = S`, and `vert R = vert S ∪ {-x, w'}` for some
`w' ∈ {w, -w}`, with six vertices; `-x` and `w'` lie in `N ∩ N'`. -/
theorem extremePoints_ridge_eq_of_short_square (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h20 : (extremePoints ℝ P).ncard = 20)
    {F : Face P} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) {w : E}
    (hwF : w ∉ (F : Set E)) (hwF' : -w ∉ (F : Set E))
    (hw : extremePoints ℝ P = (extremePoints ℝ (F : Set E) ∪ -extremePoints ℝ (F : Set E)) ∪
      {w, -w})
    {S A B N N' : Face P} (hS : S.rank = 3) (hS4 : (extremePoints ℝ (S : Set E)).ncard = 4)
    (hA : A.rank = 4) (hB : B.rank = 4) (hAB : A ≠ B) (hSA : S ≤ A) (hSB : S ≤ B)
    (hAF : A ≤ F) (hBF : B ≤ F) (hN : N.rank = 5) (hN' : N'.rank = 5) (hAN : A ≤ N)
    (hBN' : B ≤ N') (hNF : N ≠ F) (hN'F : N' ≠ F)
    (hq : Nat.card {H : Face P // S ≤ H ∧ H.rank = 5} = 3)
    (hsimple : charge (N : Set E) = 0 ∨ charge (N' : Set E) = 0)
    {x : E} (hx : x ∈ extremePoints ℝ (F : Set E)) (hxA : x ∉ (A : Set E))
    (hxB : x ∉ (B : Set E)) :
    ∃ R : Face P, R.rank = 4 ∧ (R : Set E) = (N : Set E) ∩ N' ∧ (R : Set E) ∩ F = S ∧
      ∃ w' ∈ ({w, -w} : Set E), extremePoints ℝ (R : Set E) =
          extremePoints ℝ (S : Set E) ∪ {-x, w'} ∧
        (extremePoints ℝ (R : Set E)).ncard = 6 ∧ -x ∈ (N : Set E) ∩ N' ∧
        w' ∈ (N : Set E) ∩ N' := by
  obtain ⟨R, hR, hRe, hRF⟩ := hP.exists_ridge_inter_eq_of_natCard_facets_eq_three hfull h5 hS hA hB
    hAB hSA hSB hAF hBF hF hN hN' hAN hBN' hNF hN'F hq
  have hspan := hfull.finrank_vectorSpan_eq_five h5
  have hFP : (F : Set E) ≠ P := F.coe_ne_of_rank_eq_finrank (by omega) (by omega)
  have hRP : (R : Set E) ≠ P := fun h ↦ by
    have := Face.finrank_vectorSpan_of_rank_eq_add_one R (k := 3) (by omega)
    rw [h] at this
    omega
  have hSR : S ≤ R := fun z (hz : z ∈ (S : Set E)) ↦ by
    show z ∈ (R : Set E)
    rw [hRe]; exact ⟨(hSA.trans hAN) hz, (hSB.trans hBN') hz⟩
  have hRN : R ≤ N := fun z (hz : z ∈ (R : Set E)) ↦ by rw [hRe] at hz; exact hz.1
  have hRN' : R ≤ N' := fun z (hz : z ∈ (R : Set E)) ↦ by rw [hRe] at hz; exact hz.2
  -- `f₀(R) = 6`, from the simple neighbour
  have hR6 : (extremePoints ℝ (R : Set E)).ncard = 6 := by
    have key : ∀ M : Face P, M.rank = 5 → M ≠ F → R ≤ M → (∃ A' : Face P, A'.rank = 4 ∧ A' ≤ F ∧
        A' ≤ M) → charge (M : Set E) = 0 → (extremePoints ℝ (R : Set E)).ncard = 6 := by
      intro M hM hMF hRM ⟨A', hA', hA'F, hA'M⟩ hch
      obtain ⟨-, -, -, hall⟩ := ridgeNeighbour_spec_of_charge_eq_zero hP hfull hc h5 h20 hF hD hA'
        hA'F hM hA'M hMF hch
      have hSM : (S : Set E) ⊆ M := (hSR.trans hRM)
      let C : Face (M : Set E) := ⟨S, S.isFaceOf.of_subset M.isFaceOf hSM⟩
      let Q : Face (M : Set E) := ⟨R, R.isFaceOf.of_subset M.isFaceOf hRM⟩
      have hC : C.rank = 3 := by rw [← hS]; exact Face.rank_eq_of_coe_eq rfl
      have hQ : Q.rank = 4 := by rw [← hR]; exact Face.rank_eq_of_coe_eq rfl
      exact hall C Q hC hS4 hSR hQ
    rcases hsimple with h | h
    · exact key N hN hNF hRN ⟨A, hA, hAF, hAN⟩ h
    · exact key N' hN' hN'F hRN' ⟨B, hB, hBF, hBN'⟩ h
  -- split `vert R` along the extra pair
  obtain ⟨hv1, hv2, hsplit, hw1⟩ := hc.ncard_extremePoints_eq_add_add_of_extraPair hP
    (K := (F : Set E)) F.isFaceOf hFP hwF hwF' hw (G := (R : Set E)) R.isFaceOf hRP
  rw [hRF] at hv1 hsplit
  have hRfin : (extremePoints ℝ (R : Set E)).Finite :=
    (R.isFaceOf.polytopeSet hP).extremePoints_finite
  -- `vert R ∩ -vert F ⊆ {-x}`
  have hneg : extremePoints ℝ (R : Set E) ∩ -extremePoints ℝ (F : Set E) ⊆ {-x} := by
    rintro z ⟨hzR, hzF⟩
    have hy : -z ∈ extremePoints ℝ (F : Set E) := by simpa using hzF
    have hzRset : z ∈ (R : Set E) := hzR.1
    have hyA : -z ∉ (A : Set E) := fun h ↦
      hc.neg_notMem_ridgeNeighbour hfull h5 hN hAN h (by simpa using hRN hzRset)
    have hyB : -z ∉ (B : Set E) := fun h ↦
      hc.neg_notMem_ridgeNeighbour hfull h5 hN' hBN' h (by simpa using hRN' hzRset)
    have := eq_of_mem_extremePoints_of_notMem_of_typeD hP hS hS4 hA hB hAB hSA hSB hAF hBF hF hD
      hx hxA hxB hy hyA hyB
    rw [Set.mem_singleton_iff, ← this]
    simp
  have hnegfin : (extremePoints ℝ (R : Set E) ∩ -extremePoints ℝ (F : Set E)).Finite :=
    hRfin.subset inter_subset_left
  have hneg1 : (extremePoints ℝ (R : Set E) ∩ -extremePoints ℝ (F : Set E)).ncard ≤ 1 := by
    simpa using Set.ncard_le_ncard hneg (Set.finite_singleton _)
  rw [hv2] at hsplit
  have hnegeq : (extremePoints ℝ (R : Set E) ∩ -extremePoints ℝ (F : Set E)).ncard = 1 ∧
      (extremePoints ℝ (R : Set E) ∩ {w, -w}).ncard = 1 := by
    generalize (extremePoints ℝ (R : Set E) ∩ -extremePoints ℝ (F : Set E)).ncard = a at hsplit hneg1
    generalize (extremePoints ℝ (R : Set E) ∩ {w, -w}).ncard = b at hsplit hw1
    generalize (extremePoints ℝ (S : Set E)).ncard = s at hsplit hS4
    generalize (extremePoints ℝ (R : Set E)).ncard = r at hsplit hR6
    omega
  obtain ⟨hn1, hw1'⟩ := hnegeq
  have hnegset : extremePoints ℝ (R : Set E) ∩ -extremePoints ℝ (F : Set E) = {-x} :=
    Set.eq_of_subset_of_ncard_le hneg (by simpa using hn1.ge) (Set.finite_singleton _)
  obtain ⟨w', hw'⟩ := Set.ncard_eq_one.1 hw1'
  have hw'mem : w' ∈ extremePoints ℝ (R : Set E) ∩ {w, -w} := by rw [hw']; rfl
  have hmx : -x ∈ extremePoints ℝ (R : Set E) := by
    have : -x ∈ extremePoints ℝ (R : Set E) ∩ -extremePoints ℝ (F : Set E) := by
      rw [hnegset]; rfl
    exact this.1
  have hRV : extremePoints ℝ (R : Set E) ⊆ extremePoints ℝ P := by
    have h : extremePoints ℝ (R : Set E) = (R : Set E) ∩ extremePoints ℝ P :=
      R.isFaceOf.extremePoints_eq
    rw [h]; exact inter_subset_right
  have hset : extremePoints ℝ (R : Set E) =
      extremePoints ℝ (S : Set E) ∪ {-x, w'} := by
    ext z
    constructor
    · intro hz
      have hzP := hRV hz
      rw [hw] at hzP
      rcases hzP with (h | h) | h
      · left
        rw [hv1]; exact ⟨hz, h⟩
      · right
        left
        have : z ∈ extremePoints ℝ (R : Set E) ∩ -extremePoints ℝ (F : Set E) := ⟨hz, h⟩
        rw [hnegset] at this
        exact this
      · right
        right
        have : z ∈ extremePoints ℝ (R : Set E) ∩ {w, -w} := ⟨hz, h⟩
        rw [hw'] at this
        exact this
    · rintro (h | h | h)
      · rw [hv1] at h; exact h.1
      · rw [h]; exact hmx
      · rw [Set.mem_singleton_iff] at h; rw [h]; exact hw'mem.1
  have hRset : ∀ z ∈ extremePoints ℝ (R : Set E), z ∈ (N : Set E) ∩ N' := fun z hz ↦ by
    rw [← hRe]; exact hz.1
  exact ⟨R, hR, hRe, hRF, w', hw'mem.2, hset, hR6, hRset _ hmx, hRset _ hw'mem.1⟩

end CentralAt

end KalaiD5
