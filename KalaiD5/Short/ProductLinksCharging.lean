module

public import KalaiD5.Short.ShortSquare
public import KalaiD5.Short.ProductLinksNeighbours
public import KalaiD5.Short.TypeDGrid

@[expose] public section

/-!
# Long squares at a simple ridge neighbour of a triangle-product facet

Blueprint node `lem:long-squares`; manuscript `kalai_d5_reduced.tex` L324–L327.

Setting (Δ): `P` is a full-dimensional polytope with `20` vertices centred at `0` in a real vector
space `E` of dimension five, `F` a facet (rank `5`) of type `Δ₂ × Δ₂`, with extra pair `{w, -w}`
(`CentralAt.exists_extremePoints_eq_union_pair`), and `ρ`, `ω` the grid of `F` as produced by
`PolytopeSet.exists_facetEquiv_of_combEquiv_simplexModel_prod` (`p = q = 2`). Write
`A_k = ρ k` and `S_ij = A_(inl i) ∩ A_(inr j)` (a square of `F`), and `q(S) = Nat.card {H : Face P //
S ⊆ H ∧ H.rank = 5}`; the square `S_ij` is *short* if `q(S_ij) = 3` and *long* otherwise.

Let `N ≠ F` be the ridge neighbour of `A_(inl i)` (a facet of `P` containing `A_(inl i)`) which is
simple (`charge N = 0`). By `CentralAt.ridgeNeighbour_spec_of_charge_eq_zero`, `f₀(N) = 8` is the
tetrahedral-prism case and `f₀(N) = 9` the triangle-product case.

* `CentralAt.card_short_squares_add_seven_le_of_charge_eq_zero`: either no square of the row
  `S_i0, S_i1, S_i2` is short, or `#short + 7 ≤ f₀(N)`;
* `CentralAt.long_squares_of_charge_eq_zero`: at least two squares of the row are long if
  `f₀(N) = 8` (tetrahedral prism), and at least one if `f₀(N) = 9` (triangle product);
* `CentralAt.long_squares_inr_of_charge_eq_zero`: the same for a column `S_0j, S_1j, S_2j` and the
  ridge neighbour `N'` of `A_(inr j)`, from the transposed grid.

There are no new definitions. Counts are in `ℕ` without subtraction; finiteness of the vertex sets
precedes every `Set.ncard` comparison.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

namespace CentralAt

/-- For a short square `S_ij` of the row of `A_(inl i)`, the simple ridge neighbour `N` of
`A_(inl i)` contains `-ω (i, j)` and a point of `{w, -w}` (`lem:short-square`, instantiated at
(Δ)). -/
private theorem neg_mem_and_exists_pair_mem_of_short_square (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ P).ncard = 20) {F : Face P} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) {w : E}
    (hwF : w ∉ (F : Set E)) (hwF' : -w ∉ (F : Set E))
    (hw : extremePoints ℝ P = (extremePoints ℝ (F : Set E) ∪ -extremePoints ℝ (F : Set E)) ∪
      {w, -w})
    {ρ : Fin 3 ⊕ Fin 3 ≃ {G : Face (F : Set E) // G.rank = 4}}
    {ω : Fin 3 × Fin 3 ≃ extremePoints ℝ (F : Set E)}
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j)
    (i j : Fin 3) {N : Face P} (hN : N.rank = 5)
    (hAN : ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ⊆ (N : Set E)) (hNF : N ≠ F)
    (hch : charge (N : Set E) = 0)
    (hq : Nat.card {H : Face P // ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ∩
      ((ρ (Sum.inr j) : Face (F : Set E)) : Set E) ⊆ (H : Set E) ∧ H.rank = 5} = 3) :
    -(ω (i, j) : E) ∈ (N : Set E) ∧ ∃ w' ∈ ({w, -w} : Set E), w' ∈ (N : Set E) := by
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  let A : Face P := ⟨(ρ (Sum.inl i) : Face (F : Set E)),
    (ρ (Sum.inl i) : Face (F : Set E)).isFaceOf.trans F.isFaceOf⟩
  let B : Face P := ⟨(ρ (Sum.inr j) : Face (F : Set E)),
    (ρ (Sum.inr j) : Face (F : Set E)).isFaceOf.trans F.isFaceOf⟩
  have hA : A.rank = 4 :=
    (Face.rank_eq_of_coe_eq (K := A) (L := (ρ (Sum.inl i) : Face (F : Set E))) rfl).trans
      (ρ (Sum.inl i)).2
  have hB : B.rank = 4 :=
    (Face.rank_eq_of_coe_eq (K := B) (L := (ρ (Sum.inr j) : Face (F : Set E))) rfl).trans
      (ρ (Sum.inr j)).2
  obtain ⟨C, hCe, hC3, -, hC4⟩ := CombEquiv.typeD_grid_square hFpoly hρω i j
  let S : Face P := ⟨(A : Set E) ∩ B, A.isFaceOf.inter B.isFaceOf⟩
  have hS : S.rank = 3 := (Face.rank_eq_of_coe_eq (K := S) (L := C) hCe.symm).trans hC3
  have hS4 : (extremePoints ℝ (S : Set E)).ncard = 4 := hC4
  have hAB : A ≠ B := by
    intro h
    have h' : (ρ (Sum.inl i) : Face (F : Set E)) = ρ (Sum.inr j) := SetLike.ext' (congrArg (fun K : Face P ↦ (K : Set E)) h)
    exact Sum.inl_ne_inr (ρ.injective (Subtype.ext h'))
  have hAF : A ≤ F := (ρ (Sum.inl i) : Face (F : Set E)).isFaceOf.isExtreme.subset
  have hBF : B ≤ F := (ρ (Sum.inr j) : Face (F : Set E)).isFaceOf.isExtreme.subset
  obtain ⟨N', ⟨hN', hBN', hN'F⟩, -⟩ := existsUnique_ridgeNeighbour hP hfull h5 hF hB hBF
  have hx : (ω (i, j) : E) ∈ extremePoints ℝ (F : Set E) := (ω (i, j)).2
  have hxA : (ω (i, j) : E) ∉ (A : Set E) := (hρω i j (Sum.inl i)).2 (Or.inl rfl)
  have hxB : (ω (i, j) : E) ∉ (B : Set E) := (hρω i j (Sum.inr j)).2 (Or.inr rfl)
  obtain ⟨R, -, -, -, w', hw', -, -, hxN, hw'N⟩ :=
    extremePoints_ridge_eq_of_short_square hP hfull hc h5 h20 hF hD hwF hwF' hw hS hS4 hA hB hAB
      (fun y hy ↦ hy.1) (fun y hy ↦ hy.2) hAF hBF hN hN' hAN hBN' hNF hN'F hq (Or.inl hch) hx hxA
      hxB
  exact ⟨hxN.1, w', hw', hw'N.1⟩

/-- **Lemma `lem:long-squares`, counting form.** Under (Δ), let `N ≠ F` be a simple facet of `P`
containing the grid ridge `A_(inl i)`. Let `J` be the set of `j` with `S_ij` short (`q(S_ij) = 3`).
Then either `J = ∅`, or `|J| + 7 ≤ f₀(N)`: the points `-ω (i, j)`, `j ∈ J`, together with one point
of `{w, -w}`, are `|J| + 1` vertices of `N` outside `F`, and `N` has `f₀(N) - 6` of them
(`CentralAt.ridgeNeighbour_spec_of_charge_eq_zero`). -/
theorem card_short_squares_add_seven_le_of_charge_eq_zero (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ P).ncard = 20) {F : Face P} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) {w : E}
    (hwF : w ∉ (F : Set E)) (hwF' : -w ∉ (F : Set E))
    (hw : extremePoints ℝ P = (extremePoints ℝ (F : Set E) ∪ -extremePoints ℝ (F : Set E)) ∪
      {w, -w})
    {ρ : Fin 3 ⊕ Fin 3 ≃ {G : Face (F : Set E) // G.rank = 4}}
    {ω : Fin 3 × Fin 3 ≃ extremePoints ℝ (F : Set E)}
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j)
    (i : Fin 3) {N : Face P} (hN : N.rank = 5)
    (hAN : ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ⊆ (N : Set E)) (hNF : N ≠ F)
    (hch : charge (N : Set E) = 0) :
    (Finset.univ.filter fun j : Fin 3 ↦ Nat.card {H : Face P //
        ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ∩
          ((ρ (Sum.inr j) : Face (F : Set E)) : Set E) ⊆ (H : Set E) ∧ H.rank = 5} = 3) = ∅ ∨
      (Finset.univ.filter fun j : Fin 3 ↦ Nat.card {H : Face P //
        ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ∩
          ((ρ (Sum.inr j) : Face (F : Set E)) : Set E) ⊆ (H : Set E) ∧ H.rank = 5} = 3).card
        + 7 ≤ (extremePoints ℝ (N : Set E)).ncard := by
  set J := (Finset.univ.filter fun j : Fin 3 ↦ Nat.card {H : Face P //
        ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ∩
          ((ρ (Sum.inr j) : Face (F : Set E)) : Set E) ⊆ (H : Set E) ∧ H.rank = 5} = 3) with hJ
  rcases J.eq_empty_or_nonempty with h | ⟨j₀, hj₀⟩
  · exact Or.inl h
  right
  have key : ∀ j ∈ J, -(ω (i, j) : E) ∈ (N : Set E) ∧ ∃ w' ∈ ({w, -w} : Set E),
      w' ∈ (N : Set E) := fun j hj ↦
    neg_mem_and_exists_pair_mem_of_short_square hP hfull hc h5 h20 hF hD hwF hwF' hw hρω i j hN
      hAN hNF hch (Finset.mem_filter.1 hj).2
  obtain ⟨-, w', hw', hw'N⟩ := key j₀ hj₀
  have hspan := hfull.finrank_vectorSpan_eq_five h5
  have hFP : (F : Set E) ≠ P := F.coe_ne_of_rank_eq_finrank (by omega) (by omega)
  have hNpoly : PolytopeSet (N : Set E) := N.isFaceOf.polytopeSet hP
  have hNfin : (extremePoints ℝ (N : Set E)).Finite := hNpoly.extremePoints_finite
  have hNe : extremePoints ℝ (N : Set E) = (N : Set E) ∩ extremePoints ℝ P :=
    N.isFaceOf.extremePoints_eq
  have hFe : extremePoints ℝ (F : Set E) = (F : Set E) ∩ extremePoints ℝ P :=
    F.isFaceOf.extremePoints_eq
  have hωF : ∀ a b, (ω (a, b) : E) ∈ (F : Set E) := fun a b ↦ extremePoints_subset (ω (a, b)).2
  have hωP : ∀ a b, (ω (a, b) : E) ∈ extremePoints ℝ P := fun a b ↦ by
    have h : (ω (a, b) : E) ∈ extremePoints ℝ (F : Set E) := (ω (a, b)).2
    exact ((Set.ext_iff.1 hFe _).1 h).2
  have hωinj : Function.Injective fun j : Fin 3 ↦ -(ω (i, j) : E) := by
    intro a b hab
    have h1 : (ω (i, a) : E) = ω (i, b) := neg_injective hab
    have h2 := ω.injective (Subtype.ext h1)
    simpa using h2
  -- the vertices `-ω (i, j)` and `w'`
  set T : Set E := (fun j : Fin 3 ↦ -(ω (i, j) : E)) '' (J : Set (Fin 3)) with hT
  have hTcard : T.ncard = J.card := by
    rw [hT, Set.ncard_image_of_injective _ hωinj, Set.ncard_coe_finset]
  have hTfin : T.Finite := (J.finite_toSet).image _
  have hw'P : w' ∈ extremePoints ℝ P := by
    rw [hw]; exact Or.inr hw'
  have hnegw' : -w' ∉ (F : Set E) := by
    rcases hw' with rfl | rfl
    · exact hwF'
    · simpa using hwF
  have hw'F : w' ∉ (F : Set E) := by
    rcases hw' with rfl | rfl
    · exact hwF
    · exact hwF'
  have hw'T : w' ∉ T := by
    rintro ⟨j, -, hj⟩
    apply hnegw'
    have : -w' = (ω (i, j) : E) := by rw [← hj]; simp
    rw [this]
    exact hωF i j
  have hsub : insert w' T ⊆ extremePoints ℝ (N : Set E) \ (F : Set E) := by
    intro y hy
    rcases hy with rfl | ⟨j, hj, rfl⟩
    · exact ⟨by rw [hNe]; exact ⟨hw'N, hw'P⟩, hw'F⟩
    · obtain ⟨hjN, -⟩ := key j hj
      refine ⟨?_, hc.neg_notMem_of_mem F.isFaceOf hFP (hωF i j)⟩
      rw [hNe]
      refine ⟨hjN, ?_⟩
      rw [← hc.neg_extremePoints]
      simpa using hωP i j
  have hcard1 := Set.ncard_le_ncard hsub (hNfin.subset Set.sdiff_subset)
  rw [Set.ncard_insert_of_notMem hw'T hTfin, hTcard] at hcard1
  obtain ⟨-, -, hsplit, -⟩ := ridgeNeighbour_spec_of_charge_eq_zero hP hfull hc h5 h20 hF hD
    (R := (⟨_, (ρ (Sum.inl i) : Face (F : Set E)).isFaceOf.trans F.isFaceOf⟩ : Face P))
    (Face.rank_eq_of_coe_eq (K := (⟨_, (ρ (Sum.inl i) : Face (F : Set E)).isFaceOf.trans
      F.isFaceOf⟩ : Face P)) (L := (ρ (Sum.inl i) : Face (F : Set E))) rfl |>.trans
      (ρ (Sum.inl i)).2)
    (ρ (Sum.inl i) : Face (F : Set E)).isFaceOf.isExtreme.subset hN hAN hNF hch
  omega

/-- **Lemma `lem:long-squares`, row version.** Under (Δ), let `N ≠ F` be a simple facet of `P`
containing the grid ridge `A_(inl i)`, and `L` the set of `j` with `S_ij` long (`q(S_ij) ≠ 3`).
By `CentralAt.ridgeNeighbour_spec_of_charge_eq_zero`, `f₀(N) = 8` is the tetrahedral-prism case and
`f₀(N) = 9` the triangle-product case. Then `L` has at least two elements if `f₀(N) = 8`, and at
least one if `f₀(N) = 9`. -/
theorem long_squares_of_charge_eq_zero (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ P).ncard = 20) {F : Face P} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) {w : E}
    (hwF : w ∉ (F : Set E)) (hwF' : -w ∉ (F : Set E))
    (hw : extremePoints ℝ P = (extremePoints ℝ (F : Set E) ∪ -extremePoints ℝ (F : Set E)) ∪
      {w, -w})
    {ρ : Fin 3 ⊕ Fin 3 ≃ {G : Face (F : Set E) // G.rank = 4}}
    {ω : Fin 3 × Fin 3 ≃ extremePoints ℝ (F : Set E)}
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j)
    (i : Fin 3) {N : Face P} (hN : N.rank = 5)
    (hAN : ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ⊆ (N : Set E)) (hNF : N ≠ F)
    (hch : charge (N : Set E) = 0) :
    ((extremePoints ℝ (N : Set E)).ncard = 8 →
        2 ≤ (Finset.univ.filter fun j : Fin 3 ↦ Nat.card {H : Face P //
          ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ∩
            ((ρ (Sum.inr j) : Face (F : Set E)) : Set E) ⊆ (H : Set E) ∧ H.rank = 5} ≠ 3).card) ∧
      ((extremePoints ℝ (N : Set E)).ncard = 9 →
        1 ≤ (Finset.univ.filter fun j : Fin 3 ↦ Nat.card {H : Face P //
          ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ∩
            ((ρ (Sum.inr j) : Face (F : Set E)) : Set E) ⊆ (H : Set E) ∧ H.rank = 5} ≠ 3).card) := by
  have h1 := card_short_squares_add_seven_le_of_charge_eq_zero hP hfull hc h5 h20 hF hD hwF hwF' hw
    hρω i hN hAN hNF hch
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3)))
    (fun j : Fin 3 ↦ Nat.card {H : Face P //
      ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ∩
        ((ρ (Sum.inr j) : Face (F : Set E)) : Set E) ⊆ (H : Set E) ∧ H.rank = 5} = 3)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  generalize (Finset.univ.filter fun j : Fin 3 ↦ Nat.card {H : Face P //
      ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ∩
        ((ρ (Sum.inr j) : Face (F : Set E)) : Set E) ⊆ (H : Set E) ∧ H.rank = 5} = 3) = J at h1 h2 ⊢
  generalize (extremePoints ℝ (N : Set E)).ncard = n at h1 ⊢
  rcases h1 with rfl | h1
  · simp only [Finset.card_empty] at h2 ⊢
    constructor <;> intro _ <;> simp_all
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> simp only [ne_eq] at h2 ⊢ <;> omega

/-- **Lemma `lem:long-squares`, column version.** The same statement for a column
`S_0j, S_1j, S_2j` of the grid and a simple facet `N' ≠ F` containing `A_(inr j)`. It follows from
`CentralAt.long_squares_of_charge_eq_zero` for the transposed grid `ρ' = ρ ∘ Sum.swap`,
`ω' = ω ∘ Prod.swap`. -/
theorem long_squares_inr_of_charge_eq_zero (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ P).ncard = 20) {F : Face P} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) {w : E}
    (hwF : w ∉ (F : Set E)) (hwF' : -w ∉ (F : Set E))
    (hw : extremePoints ℝ P = (extremePoints ℝ (F : Set E) ∪ -extremePoints ℝ (F : Set E)) ∪
      {w, -w})
    {ρ : Fin 3 ⊕ Fin 3 ≃ {G : Face (F : Set E) // G.rank = 4}}
    {ω : Fin 3 × Fin 3 ≃ extremePoints ℝ (F : Set E)}
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j)
    (j : Fin 3) {N : Face P} (hN : N.rank = 5)
    (hAN : ((ρ (Sum.inr j) : Face (F : Set E)) : Set E) ⊆ (N : Set E)) (hNF : N ≠ F)
    (hch : charge (N : Set E) = 0) :
    ((extremePoints ℝ (N : Set E)).ncard = 8 →
        2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ Nat.card {H : Face P //
          ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ∩
            ((ρ (Sum.inr j) : Face (F : Set E)) : Set E) ⊆ (H : Set E) ∧ H.rank = 5} ≠ 3).card) ∧
      ((extremePoints ℝ (N : Set E)).ncard = 9 →
        1 ≤ (Finset.univ.filter fun i : Fin 3 ↦ Nat.card {H : Face P //
          ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ∩
            ((ρ (Sum.inr j) : Face (F : Set E)) : Set E) ⊆ (H : Set E) ∧ H.rank = 5} ≠ 3).card) := by
  have hρω' : ∀ (j i : Fin 3) k,
      (((Equiv.prodComm _ _).trans ω) (j, i) : E) ∉
          ((((Equiv.sumComm _ _).trans ρ) k : Face (F : Set E)) : Set E) ↔
        k = Sum.inl j ∨ k = Sum.inr i := by
    intro j i k
    have h := hρω i j (Equiv.sumComm _ _ k)
    rcases k with k | k <;> simp_all
  have h := long_squares_of_charge_eq_zero hP hfull hc h5 h20 hF hD hwF hwF' hw hρω' j hN hAN hNF
    hch
  simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
    Set.inter_comm] at h ⊢
  exact h

end CentralAt

end KalaiD5
