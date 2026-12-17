module

public import KalaiD5.Short.GridCharging
public import KalaiD5.Counting.PairSums

@[expose] public section

/-!
# Six nonsimple antipodal facet pairs at a triangle-product facet

Blueprint nodes `lem:six-pairs` and `lem:product-links` (a); manuscript `kalai_d5_reduced.tex`
L309–L312, L331–L333.

Setting (Δ): `P` is a full-dimensional polytope with `20` vertices centred at `0` in a real vector
space `E` of dimension five, and `F` a facet (rank `5`) of type `Δ₂ × Δ₂`. Inside the proofs, `ρ`,
`ω` is the grid of `F` (`PolytopeSet.exists_facetEquiv_of_combEquiv_simplexModel_prod`), `A_k = ρ k`
its six ridges, `N_k` the ridge neighbour of `A_k` (`CentralAt.existsUnique_ridgeNeighbour`),
`S_ij = A_(inl i) ∩ A_(inr j)` the nine squares, and `S_ij` is *long* if
`q(i, j) = Nat.card {H : Face P // S_ij ⊆ H ∧ H.rank = 5} ≠ 3`. For a long square, `H_ij` is a facet
through `S_ij` outside `{F, N_(inl i), N_(inr j)}` (`lem:square-links` (c)).

* `CentralAt.exists_six_nonsimple_facets_of_typeD` (`lem:six-pairs` (a)–(c)): the family `𝓕` of
  the nonsimple `N_k` and the `H_ij` (`S_ij` long) has at least six members; we give six distinct
  ones, all nonsimple facets (`1 ≤ charge`), any two of which meet.
* `CentralAt.exists_six_nonsimple_pairs_of_typeD` (`lem:six-pairs` (d), `lem:product-links` (a)):
  six distinct antipodal facet pairs `{X, -X}` with `1 ≤ pairCharge`.

Faces and antipodal pairs are distinct counting units: the first statement is an injective map
into `Face P`, the second an injective map into `AntipodalPairs P 5`. There are no new definitions;
counts are in `ℕ` without subtraction.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

namespace CentralAt

/-- The step (b), (c) of `lem:six-pairs` in abstract form. Let `Y : ι → Face P` be facets with
`1 ≤ charge`, whose traces `Y x ∩ F` are pairwise distinct faces `T x` of `F`, each a facet of `F`
or a square of `F` (rank `3`, four vertices). If `ι` has at least six elements, there are six
distinct such facets, any two of which meet. -/
private theorem exists_six_of_traces (hP : PolytopeSet P) {F : Face P}
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) {ι : Type*} [Fintype ι]
    (h6 : 6 ≤ Fintype.card ι) (Y : ι → Face P) (T : ι → Face (F : Set E))
    (hY : ∀ x, (Y x).rank = 5 ∧ 1 ≤ charge (Y x : Set E))
    (hYF : ∀ x, (Y x : Set E) ∩ F = T x) (hT : Function.Injective T)
    (hTs : ∀ x, (T x).rank = 4 ∨ ((T x).rank = 3 ∧ (extremePoints ℝ (T x : Set E)).ncard = 4)) :
    ∃ X : Fin 6 → Face P, Function.Injective X ∧
      (∀ t, (X t).rank = 5 ∧ 1 ≤ charge (X t : Set E)) ∧
      ∀ t t', ((X t : Set E) ∩ (X t' : Set E)).Nonempty := by
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (by simpa using h6 : Fintype.card (Fin 6) ≤
    Fintype.card ι)
  have hYinj : Function.Injective Y := by
    intro x y hxy
    apply hT
    apply SetLike.coe_injective
    rw [← hYF x, ← hYF y, hxy]
  refine ⟨Y ∘ e, hYinj.comp e.injective, fun t ↦ hY (e t), fun t t' ↦ ?_⟩
  obtain ⟨z, hz, hz'⟩ := CombEquiv.typeD_inter_nonempty hFpoly hD (T (e t)) (T (e t')) (hTs _)
    (hTs _)
  rw [← hYF] at hz
  rw [← hYF] at hz'
  exact ⟨z, hz.1, hz'.1⟩

/-- The lift of a face `R` of the facet `F` to a face of `P` (same points) has the rank of `R`. -/
private theorem lift_rank {F : Face P} (R : Face (F : Set E)) :
    (⟨(R : Set E), R.isFaceOf.trans F.isFaceOf⟩ : Face P).rank = R.rank :=
  Face.rank_eq_of_coe_eq rfl

/-- `lem:six-pairs` (a) for `H_S`, with the trace of (b). Under (Δ), with ridge neighbours `N k` of
the grid ridges `A_k`, every long square `S_ij` lies in a facet `H` of `P` with `H ∩ F = S_ij` and
`1 ≤ charge H` (`PolytopeSet.inter_eq_and_exists_facet_of_natCard_facets_ne_three`,
`CentralAt.one_le_charge_facet_of_inter_typeD_eq_square`). -/
private theorem exists_facet_of_long_square (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ P).ncard = 20) {F : Face P} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2))
    {ρ : Fin 3 ⊕ Fin 3 ≃ {G : Face (F : Set E) // G.rank = 4}}
    {ω : Fin 3 × Fin 3 ≃ extremePoints ℝ (F : Set E)}
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j)
    (N : Fin 3 ⊕ Fin 3 → Face P)
    (hN : ∀ k, (N k).rank = 5 ∧ ((ρ k : Face (F : Set E)) : Set E) ⊆ (N k : Set E) ∧ N k ≠ F)
    (i j : Fin 3)
    (hq : Nat.card {H : Face P // ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ∩
      ((ρ (Sum.inr j) : Face (F : Set E)) : Set E) ⊆ (H : Set E) ∧ H.rank = 5} ≠ 3) :
    ∃ H : Face P, H.rank = 5 ∧
      (H : Set E) ∩ F = ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ∩
        ((ρ (Sum.inr j) : Face (F : Set E)) : Set E) ∧ 1 ≤ charge (H : Set E) := by
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  let A : Face P := ⟨(ρ (Sum.inl i) : Face (F : Set E)),
    (ρ (Sum.inl i) : Face (F : Set E)).isFaceOf.trans F.isFaceOf⟩
  let B : Face P := ⟨(ρ (Sum.inr j) : Face (F : Set E)),
    (ρ (Sum.inr j) : Face (F : Set E)).isFaceOf.trans F.isFaceOf⟩
  have hA : A.rank = 4 := (lift_rank _).trans (ρ (Sum.inl i)).2
  have hB : B.rank = 4 := (lift_rank _).trans (ρ (Sum.inr j)).2
  obtain ⟨C, hCe, hC3, -, hC4⟩ := CombEquiv.typeD_grid_square hFpoly hρω i j
  let S : Face P := ⟨(A : Set E) ∩ B, A.isFaceOf.inter B.isFaceOf⟩
  have hS : S.rank = 3 := (Face.rank_eq_of_coe_eq (K := S) (L := C) hCe.symm).trans hC3
  have hS4 : (extremePoints ℝ (S : Set E)).ncard = 4 := hC4
  have hAB : A ≠ B := by
    intro h
    have h' : (ρ (Sum.inl i) : Face (F : Set E)) = ρ (Sum.inr j) :=
      SetLike.ext' (congrArg (fun K : Face P ↦ (K : Set E)) h)
    exact Sum.inl_ne_inr (ρ.injective (Subtype.ext h'))
  have hAF : A ≤ F := (ρ (Sum.inl i) : Face (F : Set E)).isFaceOf.isExtreme.subset
  have hBF : B ≤ F := (ρ (Sum.inr j) : Face (F : Set E)).isFaceOf.isExtreme.subset
  have hSA : S ≤ A := inter_subset_left
  have hSB : S ≤ B := inter_subset_right
  have hq' : Nat.card {H : Face P // S ≤ H ∧ H.rank = 5} ≠ 3 := hq
  obtain ⟨-, ⟨H, hH, hSH, hHF, hHN, hHN'⟩, hall⟩ :=
    PolytopeSet.inter_eq_and_exists_facet_of_natCard_facets_ne_three hP hfull h5 hS hA hB hAB hSA
      hSB hAF hBF hF (hN (Sum.inl i)).1 (hN (Sum.inr j)).1 (hN (Sum.inl i)).2.1
      (hN (Sum.inr j)).2.1 (hN (Sum.inl i)).2.2 (hN (Sum.inr j)).2.2 hq'
  have hHS : (H : Set E) ∩ F = S := hall H hH hSH hHF hHN hHN'
  exact ⟨H, hH, hHS, (one_le_charge_facet_of_inter_typeD_eq_square hP hfull hc h5 h20 F H S hF hH
    hD hS hS4 hHS).2⟩

/-- **Lemma `lem:six-pairs` (a)–(c).** Let `P` be a full-dimensional polytope with `20` vertices
centred at `0` in a real vector space of dimension five, and `F` a facet of `P` of type
`Δ₂ × Δ₂`. Then there are six distinct facets `X t` of `P`, each nonsimple (`1 ≤ charge`), any two
of which meet. They are taken from the family `𝓕` of the nonsimple ridge neighbours of `F` and the
facets `H_S` through the long squares `S` of `F`; its members have pairwise distinct traces on `F`,
and `|𝓕| = (6 - σ) + λ ≥ 6` by `CentralAt.card_simple_neighbours_le_card_long_squares`. -/
theorem exists_six_nonsimple_facets_of_typeD (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h20 : (extremePoints ℝ P).ncard = 20)
    {F : Face P} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) :
    ∃ X : Fin 6 → Face P, Function.Injective X ∧
      (∀ t, (X t).rank = 5 ∧ 1 ≤ charge (X t : Set E)) ∧
      ∀ t t', ((X t : Set E) ∩ (X t' : Set E)).Nonempty := by
  classical
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  obtain ⟨-, ρ, ω, hρω⟩ := hFpoly.exists_facetEquiv_of_combEquiv_simplexModel_prod
    (p := 2) (q := 2) (by norm_num) (by norm_num) hD
  -- the ridge neighbours `N k` of the grid ridges `A_k`
  have hex : ∀ k : Fin 3 ⊕ Fin 3, ∃ N : Face P, N.rank = 5 ∧
      ((ρ k : Face (F : Set E)) : Set E) ⊆ (N : Set E) ∧ N ≠ F := fun k ↦
    (existsUnique_ridgeNeighbour hP hfull h5 hF
      (R := ⟨(ρ k : Face (F : Set E)), (ρ k : Face (F : Set E)).isFaceOf.trans F.isFaceOf⟩)
      ((lift_rank _).trans (ρ k).2)
      (ρ k : Face (F : Set E)).isFaceOf.isExtreme.subset).exists
  choose N hN using hex
  -- the facets `H_ij` through the long squares
  let q : Fin 3 × Fin 3 → ℕ := fun p ↦ Nat.card {H : Face P //
    ((ρ (Sum.inl p.1) : Face (F : Set E)) : Set E) ∩
      ((ρ (Sum.inr p.2) : Face (F : Set E)) : Set E) ⊆ (H : Set E) ∧ H.rank = 5}
  have hexH : ∀ p : {p : Fin 3 × Fin 3 // q p ≠ 3}, ∃ H : Face P, H.rank = 5 ∧
      (H : Set E) ∩ F = ((ρ (Sum.inl p.1.1) : Face (F : Set E)) : Set E) ∩
        ((ρ (Sum.inr p.1.2) : Face (F : Set E)) : Set E) ∧ 1 ≤ charge (H : Set E) := fun p ↦
    exists_facet_of_long_square hP hfull hc h5 h20 hF hD hρω N hN p.1.1 p.1.2 p.2
  choose H hH using hexH
  -- the squares of `F`, as faces of `F`
  let Sq : Fin 3 × Fin 3 → Face (F : Set E) := fun p ↦
    ⟨_, (ρ (Sum.inl p.1) : Face (F : Set E)).isFaceOf.inter
      (ρ (Sum.inr p.2) : Face (F : Set E)).isFaceOf⟩
  have hSq : ∀ p, (Sq p).rank = 3 ∧ (extremePoints ℝ (Sq p : Set E)).ncard = 4 := fun p ↦ by
    obtain ⟨C, hCe, hC3, -, hC4⟩ := CombEquiv.typeD_grid_square hFpoly hρω p.1 p.2
    exact ⟨(Face.rank_eq_of_coe_eq (K := Sq p) (L := C) hCe.symm).trans hC3, hC4⟩
  -- the family `𝓕` and its traces on `F`
  let ι := {k : Fin 3 ⊕ Fin 3 // charge (N k : Set E) ≠ 0} ⊕ {p : Fin 3 × Fin 3 // q p ≠ 3}
  let Y : ι → Face P := Sum.elim (fun k ↦ N k.1) H
  let T : ι → Face (F : Set E) := Sum.elim (fun k ↦ (ρ k.1 : Face (F : Set E))) (fun p ↦ Sq p.1)
  have hY : ∀ x, (Y x).rank = 5 ∧ 1 ≤ charge (Y x : Set E) := by
    rintro (k | p)
    · obtain ⟨hNk, -, -⟩ := hN k.1
      obtain ⟨hNpoly, hNdim, -, -⟩ :=
        facet_standing_of_ncard_le_twenty hP hfull hc h5 h20.le hNk
      have h0 := hNpoly.charge_nonneg_of_finrank_eq_four hNdim
      have h1 := k.2
      exact ⟨hNk, by simp only [Y, Sum.elim_inl]; omega⟩
    · exact ⟨(hH p).1, (hH p).2.2⟩
  have hYF : ∀ x, (Y x : Set E) ∩ F = T x := by
    rintro (k | p)
    · obtain ⟨hNk, hAN, hNF⟩ := hN k.1
      exact Face.coe_inter_eq_of_ridgeNeighbour hP
        (R := ⟨(ρ k.1 : Face (F : Set E)), (ρ k.1 : Face (F : Set E)).isFaceOf.trans F.isFaceOf⟩)
        (ρ k.1 : Face (F : Set E)).isFaceOf.isExtreme.subset hAN ((lift_rank _).trans (ρ k.1).2)
        hF hNk hNF
    · exact (hH p).2.1
  have hTs : ∀ x, (T x).rank = 4 ∨
      ((T x).rank = 3 ∧ (extremePoints ℝ (T x : Set E)).ncard = 4) := by
    rintro (k | p)
    · exact Or.inl (ρ k.1).2
    · exact Or.inr (hSq p.1)
  have hT : Function.Injective T := by
    rintro (k | p) (k' | p') h
    · have h' : ρ k.1 = ρ k'.1 := Subtype.ext h
      rw [Subtype.ext (ρ.injective h')]
    · have := (ρ k.1).2
      have := (hSq p'.1).1
      have h' : (ρ k.1 : Face (F : Set E)).rank = (Sq p'.1).rank := congrArg Face.rank h
      omega
    · have := (ρ k'.1).2
      have := (hSq p.1).1
      have h' : (Sq p.1).rank = (ρ k'.1 : Face (F : Set E)).rank := congrArg Face.rank h
      omega
    · have h' := CombEquiv.typeD_grid_square_injective hρω
        (congrArg (fun K : Face (F : Set E) ↦ (K : Set E)) h)
      rw [Subtype.ext (Prod.ext h'.1 h'.2)]
  -- the size of `𝓕`: `6 ≤ (6 - σ) + λ`
  have hσ := card_simple_neighbours_le_card_long_squares hP hfull hc h5 h20 hF hD hρω N hN
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 3 ⊕ Fin 3))) (fun k ↦ charge (N k : Set E) = 0)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hsplit
  have h6 : 6 ≤ Fintype.card ι := by
    rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]
    simp only [q, ne_eq] at hσ ⊢
    omega
  exact exists_six_of_traces hP hD h6 Y T hY hYF hT hTs

/-- **Lemma `lem:six-pairs` (d), `lem:product-links` (a).** Let `P` be a full-dimensional polytope
with `20` vertices centred at `0` in a real vector space of dimension five, with a facet `F` of type
`Δ₂ × Δ₂`. Then at least six antipodal facet pairs of `P` are nonsimple: there are six distinct
antipodal pairs `{X, -X}` of facets with `1 ≤ pairCharge`. The pairs are those of the six facets of
`CentralAt.exists_six_nonsimple_facets_of_typeD`; they are distinct because two of these facets meet,
while a proper face `X` of `P` is disjoint from `-X`. -/
theorem exists_six_nonsimple_pairs_of_typeD (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h20 : (extremePoints ℝ P).ncard = 20)
    {F : Face P} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) :
    ∃ π : Fin 6 → AntipodalPairs P 5, Function.Injective π ∧ ∀ t, 1 ≤ pairCharge (π t) := by
  obtain ⟨X, hXinj, hX, hmeet⟩ := exists_six_nonsimple_facets_of_typeD hP hfull hc h5 h20 hF hD
  have hspan := hfull.finrank_vectorSpan_eq_five h5
  refine ⟨fun t ↦ Quotient.mk (antipodalSetoid P 5) ⟨X t, (hX t).1⟩, fun t t' h ↦ ?_, fun t ↦ ?_⟩
  · have h' := Quotient.exact h
    rcases h' with h' | h'
    · exact hXinj (SetLike.coe_injective h').symm
    · exfalso
      have hXP : (X t : Set E) ≠ P :=
        (X t).coe_ne_of_rank_eq_finrank (by have := (hX t).1; omega) (by omega)
      obtain ⟨z, hz, hz'⟩ := hmeet t t'
      have hz'' : -z ∈ (X t : Set E) := by
        have h'' : z ∈ -(X t : Set E) := by
          have h3 : (X t' : Set E) = -(X t : Set E) := h'
          rw [← h3]
          exact hz'
        simpa using h''
      exact hc.neg_notMem_of_mem (X t).isFaceOf hXP hz hz''
  · rw [pairCharge_eq_pairLift, pairLift_mk]
    exact (hX t).2

end CentralAt

end KalaiD5
