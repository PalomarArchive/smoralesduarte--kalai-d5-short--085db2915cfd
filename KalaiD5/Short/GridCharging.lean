module

public import KalaiD5.Short.ProductLinksCharging
public import KalaiD5.Short.ProductLinksSquare
public import KalaiD5.Short.SquareLinks

@[expose] public section

/-!
# Charging the simple ridge neighbours of a triangle-product facet to long squares

Blueprint node `lem:grid-charging`; manuscript `kalai_d5_reduced.tex` L329–L331.

Setting (Δ) as in `KalaiD5/Short/ProductLinksCharging.lean`: `P` is a full-dimensional polytope with
`20` vertices centred at `0` in a real vector space `E` of dimension five, `F` a facet of type
`Δ₂ × Δ₂` with grid `ρ`, `ω`. Write `A_k = ρ k` and `q(i, j) = Nat.card {H : Face P // A_(inl i) ∩
A_(inr j) ⊆ H ∧ H.rank = 5}`; the square `S_ij` is *long* if `q(i, j) ≠ 3`.

* `CentralAt.one_le_charge_of_long_square_of_typeD` (a): if `S_ij` is long, `N ⊇ A_(inl i)` and
  `N' ⊇ A_(inr j)` are facets different from `F`, and one of them is of type `Δ₂ × Δ₂`, then the
  other one is nonsimple;
* `CentralAt.card_simple_neighbours_le_card_long_squares` (b): `σ ≤ λ`, the number of simple
  ridge neighbours of `F` is at most the number of long squares.

There are no new definitions. Counts are in `ℕ` without subtraction.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

namespace CentralAt

/-- **Lemma `lem:grid-charging` (a).** Under (Δ), if the square `S_ij` is long (`q(i, j) ≠ 3`),
`N ⊇ A_(inl i)` and `N' ⊇ A_(inr j)` are facets of `P` different from `F`, and one of them is of
type `Δ₂ × Δ₂`, then the other one is nonsimple (`1 ≤ charge`). -/
theorem one_le_charge_of_long_square_of_typeD (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ P).ncard = 20) {F : Face P} (hF : F.rank = 5)
    (_hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2))
    {ρ : Fin 3 ⊕ Fin 3 ≃ {G : Face (F : Set E) // G.rank = 4}}
    {ω : Fin 3 × Fin 3 ≃ extremePoints ℝ (F : Set E)}
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j)
    (i j : Fin 3) {N N' : Face P} (hN : N.rank = 5)
    (hAN : ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ⊆ (N : Set E)) (hNF : N ≠ F)
    (hN' : N'.rank = 5)
    (hBN' : ((ρ (Sum.inr j) : Face (F : Set E)) : Set E) ⊆ (N' : Set E)) (hN'F : N' ≠ F)
    (hq : Nat.card {H : Face P // ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ∩
      ((ρ (Sum.inr j) : Face (F : Set E)) : Set E) ⊆ (H : Set E) ∧ H.rank = 5} ≠ 3) :
    (CombEquiv (N : Set E) (simplexModel 2 ×ˢ simplexModel 2) → 1 ≤ charge (N' : Set E)) ∧
      (CombEquiv (N' : Set E) (simplexModel 2 ×ˢ simplexModel 2) → 1 ≤ charge (N : Set E)) := by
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
    have h' : (ρ (Sum.inl i) : Face (F : Set E)) = ρ (Sum.inr j) :=
      SetLike.ext' (congrArg (fun K : Face P ↦ (K : Set E)) h)
    exact Sum.inl_ne_inr (ρ.injective (Subtype.ext h'))
  have hAF : A ≤ F := (ρ (Sum.inl i) : Face (F : Set E)).isFaceOf.isExtreme.subset
  have hBF : B ≤ F := (ρ (Sum.inr j) : Face (F : Set E)).isFaceOf.isExtreme.subset
  have hSA : S ≤ A := inter_subset_left
  have hSB : S ≤ B := inter_subset_right
  have hq' : Nat.card {H : Face P // S ≤ H ∧ H.rank = 5} ≠ 3 := hq
  obtain ⟨hNN', -, -⟩ := PolytopeSet.inter_eq_and_exists_facet_of_natCard_facets_ne_three hP hfull
    h5 hS hA hB hAB hSA hSB hAF hBF hF hN hN' hAN hBN' hNF hN'F hq'
  refine ⟨fun hDN ↦ ?_, fun hDN' ↦ ?_⟩
  · exact (one_le_charge_facet_of_inter_typeD_eq_square hP hfull hc h5 h20 N N' S hN hN' hDN hS
      hS4 (by rw [Set.inter_comm]; exact hNN')).2
  · exact (one_le_charge_facet_of_inter_typeD_eq_square hP hfull hc h5 h20 N' N S hN' hN hDN' hS
      hS4 hNN').2

/-- The double count of `lem:grid-charging` (b). If `r_i ≥ 1` forces `r_i · #{k : (i, k) ∈ L} ≥ 2`,
`c_k ≥ 1` forces `c_k · #{i : (i, k) ∈ L} ≥ 2`, and `r_i + c_k ≤ 2` on `L`, then
`#{i : r_i ≥ 1} + #{k : c_k ≥ 1} ≤ |L|`. -/
private theorem card_add_card_le_of_double_count {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (r : ι → ℕ) (c : κ → ℕ) (L : Finset (ι × κ))
    (hr : ∀ i, 1 ≤ r i → 2 ≤ r i * (Finset.univ.filter fun k ↦ (i, k) ∈ L).card)
    (hc : ∀ k, 1 ≤ c k → 2 ≤ c k * (Finset.univ.filter fun i ↦ (i, k) ∈ L).card)
    (hrc : ∀ p ∈ L, r p.1 + c p.2 ≤ 2) :
    (Finset.univ.filter fun i ↦ 1 ≤ r i).card + (Finset.univ.filter fun k ↦ 1 ≤ c k).card ≤
      L.card := by
  classical
  have key : ∀ g : ι × κ → ℕ, ∑ p ∈ L, g p = ∑ i, ∑ k, if (i, k) ∈ L then g (i, k) else 0 := by
    intro g
    rw [← Fintype.sum_prod_type' (f := fun i k ↦ if (i, k) ∈ L then g (i, k) else 0),
      Finset.sum_ite_mem, Finset.univ_inter]
  have hrow : 2 * (Finset.univ.filter fun i ↦ 1 ≤ r i).card ≤ ∑ p ∈ L, r p.1 := by
    rw [key, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have : (∑ k, if (i, k) ∈ L then r i else 0) =
        r i * (Finset.univ.filter fun k ↦ (i, k) ∈ L).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [this]
    split_ifs with h
    · simpa using hr i h
    · simp
  have hcol : 2 * (Finset.univ.filter fun k ↦ 1 ≤ c k).card ≤ ∑ p ∈ L, c p.2 := by
    rw [key, Finset.sum_comm, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have : (∑ i, if (i, k) ∈ L then c k else 0) =
        c k * (Finset.univ.filter fun i ↦ (i, k) ∈ L).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [this]
    split_ifs with h
    · simpa using hc k h
    · simp
  have hsum : ∑ p ∈ L, (r p.1 + c p.2) ≤ ∑ p ∈ L, 2 := Finset.sum_le_sum hrc
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
  omega

/-- A ridge of the facet `F` lifts to a rank-four face of `P` contained in `F` with the same
points. -/
private theorem exists_face_of_ridge {F : Face P} (R : Face (F : Set E)) :
    ∃ R' : Face P, (R' : Set E) = R ∧ R' ≤ F := by
  exact ⟨⟨R, R.isFaceOf.trans F.isFaceOf⟩, rfl, R.isFaceOf.isExtreme.subset⟩

/-- A simple facet `N ≠ F` containing a grid ridge has `8` vertices, or has `9` vertices and is of
type `Δ₂ × Δ₂` (`CentralAt.ridgeNeighbour_spec_of_charge_eq_zero`). -/
private theorem ncard_eq_eight_or_typeD_of_charge_eq_zero (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ P).ncard = 20) {F : Face P} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2))
    {R : Face (F : Set E)} (hR : R.rank = 4) {N : Face P} (hN : N.rank = 5)
    (hRN : (R : Set E) ⊆ (N : Set E)) (hNF : N ≠ F) (hch : charge (N : Set E) = 0) :
    (extremePoints ℝ (N : Set E)).ncard = 8 ∨
      ((extremePoints ℝ (N : Set E)).ncard = 9 ∧
        CombEquiv (N : Set E) (simplexModel 2 ×ˢ simplexModel 2)) := by
  obtain ⟨R', hR'e, hR'F⟩ := exists_face_of_ridge R
  have hR'4 : R'.rank = 4 := (Face.rank_eq_of_coe_eq (K := R') (L := R) hR'e).trans hR
  obtain ⟨h | h, -⟩ := ridgeNeighbour_spec_of_charge_eq_zero hP hfull hc h5 h20 hF hD hR'4 hR'F hN
    (show (R' : Set E) ⊆ N by rw [hR'e]; exact hRN) hNF hch
  · exact Or.inl h.2
  · exact Or.inr ⟨h.2, h.1⟩

/-- **Lemma `lem:grid-charging` (b), `σ ≤ λ`.** Under (Δ), let `N k ≠ F` be a facet of `P`
containing the grid ridge `A_k` (`k : Fin 3 ⊕ Fin 3`). Then the number of simple `N k`
(`charge = 0`) is at most the number of long squares `S_ij` (`q(i, j) ≠ 3`). -/
theorem card_simple_neighbours_le_card_long_squares (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ P).ncard = 20) {F : Face P} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2))
    {ρ : Fin 3 ⊕ Fin 3 ≃ {G : Face (F : Set E) // G.rank = 4}}
    {ω : Fin 3 × Fin 3 ≃ extremePoints ℝ (F : Set E)}
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j)
    (N : Fin 3 ⊕ Fin 3 → Face P)
    (hN : ∀ k, (N k).rank = 5 ∧ ((ρ k : Face (F : Set E)) : Set E) ⊆ (N k : Set E) ∧ N k ≠ F) :
    (Finset.univ.filter fun k : Fin 3 ⊕ Fin 3 ↦ charge (N k : Set E) = 0).card ≤
      (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ Nat.card {H : Face P //
        ((ρ (Sum.inl p.1) : Face (F : Set E)) : Set E) ∩
          ((ρ (Sum.inr p.2) : Face (F : Set E)) : Set E) ⊆ (H : Set E) ∧ H.rank = 5} ≠ 3).card := by
  classical
  have hspan := hfull.finrank_vectorSpan_eq_five h5
  have hFP : (F : Set E) ≠ P := F.coe_ne_of_rank_eq_finrank (by omega) (by omega)
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have hFdim : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one F (k := 4) hF
  have hf9 := (hD.signature_typeD hFpoly hFdim).1
  have hcard : (extremePoints ℝ P).ncard = 2 * (extremePoints ℝ (F : Set E)).ncard + 2 := by
    omega
  obtain ⟨-, w, -, -, hwF, hwF', hw⟩ :=
    hc.exists_extremePoints_eq_union_pair hP F.isFaceOf hFP hcard
  have hspec : ∀ k, charge (N k : Set E) = 0 → (extremePoints ℝ (N k : Set E)).ncard = 8 ∨
      ((extremePoints ℝ (N k : Set E)).ncard = 9 ∧
        CombEquiv (N k : Set E) (simplexModel 2 ×ˢ simplexModel 2)) := fun k hch ↦
    ncard_eq_eight_or_typeD_of_charge_eq_zero hP hfull hc h5 h20 hF hD (ρ k).2 (hN k).1
      (hN k).2.1 (hN k).2.2 hch
  -- the weights: `1` for a tetrahedral prism, `2` for a triangle product, `0` if nonsimple
  let t : Fin 3 ⊕ Fin 3 → ℕ := fun k ↦
    if charge (N k : Set E) = 0 then (if (extremePoints ℝ (N k : Set E)).ncard = 8 then 1 else 2)
      else 0
  have ht2 : ∀ k, t k ≤ 2 := fun k ↦ by
    simp only [t]; split_ifs <;> omega
  have ht1 : ∀ k, 1 ≤ t k ↔ charge (N k : Set E) = 0 := fun k ↦ by
    simp only [t]; split_ifs <;> simp_all
  have ht2' : ∀ k, t k = 2 → CombEquiv (N k : Set E) (simplexModel 2 ×ˢ simplexModel 2) := by
    intro k h
    have hch : charge (N k : Set E) = 0 := (ht1 k).1 (by omega)
    have h8 : ¬ (extremePoints ℝ (N k : Set E)).ncard = 8 := by
      intro h8; simp only [t, hch, h8, ite_true] at h; omega
    rcases hspec k hch with h | ⟨-, h⟩
    · exact absurd h h8
    · exact h
  have ht1' : ∀ k, t k = 1 → (extremePoints ℝ (N k : Set E)).ncard = 8 := by
    intro k h
    have hch : charge (N k : Set E) = 0 := (ht1 k).1 (by omega)
    by_contra h8
    simp only [t, hch, h8, ite_true, ite_false] at h; omega
  let L : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ Nat.card
    {H : Face P // ((ρ (Sum.inl p.1) : Face (F : Set E)) : Set E) ∩
      ((ρ (Sum.inr p.2) : Face (F : Set E)) : Set E) ⊆ (H : Set E) ∧ H.rank = 5} ≠ 3
  have hr : ∀ i, 1 ≤ t (Sum.inl i) →
      2 ≤ t (Sum.inl i) * (Finset.univ.filter fun j ↦ (i, j) ∈ L).card := by
    intro i hi
    have hch := (ht1 _).1 hi
    obtain ⟨h8, h9⟩ := long_squares_of_charge_eq_zero hP hfull hc h5 h20 hF hD hwF hwF' hw hρω i
      (hN (Sum.inl i)).1 (hN (Sum.inl i)).2.1 (hN (Sum.inl i)).2.2 hch
    have hLeq : (Finset.univ.filter fun j ↦ (i, j) ∈ L) = Finset.univ.filter fun j : Fin 3 ↦
        Nat.card {H : Face P // ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ∩
          ((ρ (Sum.inr j) : Face (F : Set E)) : Set E) ⊆ (H : Set E) ∧ H.rank = 5} ≠ 3 := by
      ext j; simp [L]
    rw [hLeq]
    by_cases h : t (Sum.inl i) = 1
    · rw [h, one_mul]; exact h8 (ht1' _ h)
    · have h2 : t (Sum.inl i) = 2 := by have := ht2 (Sum.inl i); omega
      have h9' : (extremePoints ℝ (N (Sum.inl i) : Set E)).ncard = 9 := by
        rcases hspec _ hch with h' | ⟨h', -⟩
        · simp only [t, hch, h', ite_true] at h2; omega
        · exact h'
      have h9'' := h9 h9'
      rw [h2]
      omega
  have hc' : ∀ j, 1 ≤ t (Sum.inr j) →
      2 ≤ t (Sum.inr j) * (Finset.univ.filter fun i ↦ (i, j) ∈ L).card := by
    intro j hj
    have hch := (ht1 _).1 hj
    obtain ⟨h8, h9⟩ := long_squares_inr_of_charge_eq_zero hP hfull hc h5 h20 hF hD hwF hwF' hw hρω
      j (hN (Sum.inr j)).1 (hN (Sum.inr j)).2.1 (hN (Sum.inr j)).2.2 hch
    have hLeq : (Finset.univ.filter fun i ↦ (i, j) ∈ L) = Finset.univ.filter fun i : Fin 3 ↦
        Nat.card {H : Face P // ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ∩
          ((ρ (Sum.inr j) : Face (F : Set E)) : Set E) ⊆ (H : Set E) ∧ H.rank = 5} ≠ 3 := by
      ext i; simp [L]
    rw [hLeq]
    by_cases h : t (Sum.inr j) = 1
    · rw [h, one_mul]; exact h8 (ht1' _ h)
    · have h2 : t (Sum.inr j) = 2 := by have := ht2 (Sum.inr j); omega
      have h9' : (extremePoints ℝ (N (Sum.inr j) : Set E)).ncard = 9 := by
        rcases hspec _ hch with h' | ⟨h', -⟩
        · simp only [t, hch, h', ite_true] at h2; omega
        · exact h'
      have h9'' := h9 h9'
      rw [h2]
      omega
  have hrc : ∀ p ∈ L, t (Sum.inl p.1) + t (Sum.inr p.2) ≤ 2 := by
    rintro ⟨i, j⟩ hp
    have hq : Nat.card {H : Face P // ((ρ (Sum.inl i) : Face (F : Set E)) : Set E) ∩
        ((ρ (Sum.inr j) : Face (F : Set E)) : Set E) ⊆ (H : Set E) ∧ H.rank = 5} ≠ 3 := by
      simpa [L] using hp
    obtain ⟨ha, hb⟩ := one_le_charge_of_long_square_of_typeD hP hfull hc h5 h20 hF hD hρω i j
      (hN (Sum.inl i)).1 (hN (Sum.inl i)).2.1 (hN (Sum.inl i)).2.2 (hN (Sum.inr j)).1
      (hN (Sum.inr j)).2.1 (hN (Sum.inr j)).2.2 hq
    have h1 : t (Sum.inl i) = 2 → t (Sum.inr j) = 0 := fun h ↦ by
      have := ha (ht2' _ h)
      by_contra h0
      have := (ht1 (Sum.inr j)).1 (by omega)
      omega
    have h2 : t (Sum.inr j) = 2 → t (Sum.inl i) = 0 := fun h ↦ by
      have := hb (ht2' _ h)
      by_contra h0
      have := (ht1 (Sum.inl i)).1 (by omega)
      omega
    have := ht2 (Sum.inl i)
    have := ht2 (Sum.inr j)
    simp only
    omega
  have hmain := card_add_card_le_of_double_count (fun i ↦ t (Sum.inl i)) (fun j ↦ t (Sum.inr j))
    L hr hc' hrc
  have hsum : (Finset.univ.filter fun k : Fin 3 ⊕ Fin 3 ↦ charge (N k : Set E) = 0).card =
      (Finset.univ.filter fun i : Fin 3 ↦ 1 ≤ t (Sum.inl i)).card +
        (Finset.univ.filter fun j : Fin 3 ↦ 1 ≤ t (Sum.inr j)).card := by
    simp only [Finset.card_filter, Fintype.sum_sum_type, ht1]
  rw [hsum]
  exact hmain

end CentralAt

end KalaiD5
