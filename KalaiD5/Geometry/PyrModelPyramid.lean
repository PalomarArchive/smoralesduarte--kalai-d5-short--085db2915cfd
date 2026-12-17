module

public import KalaiD5.Geometry.DPlusTwo
public import KalaiD5.Geometry.FewFacets
public import KalaiD5.Geometry.Stacking.CombEquiv

@[expose] public section

/-!
# A combinatorial iterated pyramid is a pyramid; six facets without a pyramid

Blueprint nodes `lem:pyr-model-pyramid` and `lem:four-six-facets`
(manuscript `kalai_d5_reduced.tex`, L98–L99). The ambient spaces are arbitrary real vector
spaces; no dimension five appears.

* `CombEquiv.exists_isPyramid_of_pyrModel`: a polytope `X` combinatorially equivalent to
  `pyrModel h B` (`B` a nonempty polytope, `1 ≤ h`) is a geometric pyramid.
  Step 1 (`exists_unique_facet_notLE_apex`): in the model, with `e` the order isomorphism
  `pyrModel_orderIso` onto `Face B × (Fin h → Bool)`, the face `A = e⁻¹(∅, δ)` (`δ` the indicator of
  `0`) has rank `1`, and exactly one facet of the model does not contain it, namely `e⁻¹(B, 1 - δ)`.
  Step 2 transports along the order isomorphism (ranks and dimension are preserved), so that the
  vertex `a` of `X` corresponding to `A` lies in all facets but one;
  `PolytopeSet.natCard_facets_mem_add_one_eq_iff` then gives the pyramid.
* `PolytopeSet.eq_zero_of_combEquiv_pyrModel_prod`: a non-pyramid combinatorially equivalent to
  `pyrModel h (Δ_p × Δ_q)` has `h = 0`.
* `PolytopeSet.combEquiv_of_natCard_facets_eq_six_of_not_isPyramid`: a four-polytope with six
  facets that is not a pyramid is combinatorially `Δ_3 × Δ_1` or `Δ_2 × Δ_2`
  (`PolytopeSet.exists_combEquiv_pyrModel_of_natCard_facets` with `d = 4`).
-/

open Set Module

namespace KalaiD5

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]

/-! ### Step 1: the model -/

section Model

variable {B : Set V}

/-- The bottom face `∅` of a polytope. -/
private def botFace (B : Set V) : Face B := ⟨∅, IsFaceOf.empty⟩

/-- The top face `B` of a convex set. -/
private def topFace (hB : Convex ℝ B) : Face B := ⟨B, IsFaceOf.self hB⟩

/-- The indicator of the index `0`. -/
private def delta (h : ℕ) (i₀ : Fin h) : Fin h → Bool := fun j ↦ decide (j = i₀)

/-- The complement of `delta`: the indicator of all indices other than `i₀`. -/
private def epsOne (h : ℕ) (i₀ : Fin h) : Fin h → Bool := fun j ↦ decide (j ≠ i₀)

private theorem card_filter_delta {h : ℕ} (i₀ : Fin h) :
    (Finset.univ.filter fun j ↦ delta h i₀ j = true).card = 1 := by
  have : (Finset.univ.filter fun j ↦ delta h i₀ j = true) = {i₀} := by
    ext j; simp [delta]
  rw [this]; rfl

private theorem card_filter_epsOne {h : ℕ} (i₀ : Fin h) :
    (Finset.univ.filter fun j ↦ epsOne h i₀ j = true).card + 1 = h := by
  have : (Finset.univ.filter fun j ↦ epsOne h i₀ j = true) = Finset.univ.erase i₀ := by
    ext j; simp [epsOne]
  rw [this, Finset.card_erase_add_one (Finset.mem_univ _)]
  simp

/-- **Step 1** (`lem:pyr-model-pyramid`). In `pyrModel h B`, with `B` a nonempty polytope and
`1 ≤ h`, there is a face `A` of rank `1` (the first apex) such that exactly one facet (face of rank
`dim B + h`) does not contain `A`. -/
theorem exists_unique_facet_notLE_apex (hB : PolytopeSet B) (hne : B.Nonempty) {h : ℕ}
    (hh : 1 ≤ h) :
    ∃ A G₀ : Face (pyrModel h B), A.rank = 1 ∧
      G₀.rank = finrank ℝ (vectorSpan ℝ (pyrModel h B)) ∧ ¬ A ≤ G₀ ∧
      ∀ G : Face (pyrModel h B), G.rank = finrank ℝ (vectorSpan ℝ (pyrModel h B)) → ¬ A ≤ G →
        G = G₀ := by
  obtain ⟨e, he⟩ := pyrModel_orderIso hB h
  set i₀ : Fin h := ⟨0, hh⟩
  have hdim := finrank_vectorSpan_pyrModel hB hne h
  have hbot : (botFace B).rank = 0 := (Face.rank_eq_zero_iff _).2 rfl
  have hbotle : ∀ K : Face B, botFace B ≤ K := fun K ↦ show (∅ : Set V) ⊆ K from empty_subset _
  have htop : (topFace hB.convex).rank = finrank ℝ (vectorSpan ℝ B) + 1 :=
    Face.rank_eq_finrank_vectorSpan_add_one _ hne
  set A : Face (pyrModel h B) := e.symm (botFace B, delta h i₀)
  set G₀ : Face (pyrModel h B) := e.symm (topFace hB.convex, epsOne h i₀)
  have hAG₀ : ¬ A ≤ G₀ := by
    intro hle
    have := (e.le_iff_le).2 hle
    simp only [A, G₀, OrderIso.apply_symm_apply, Prod.mk_le_mk] at this
    have h2 := this.2 i₀
    simp only [delta, epsOne, decide_true, ne_eq, not_true_eq_false, decide_false] at h2
    have h3 := le_antisymm h2 (Bool.false_le _)
    simp at h3
  refine ⟨A, G₀, ?_, ?_, hAG₀, ?_⟩
  · rw [he A]
    simp only [A, OrderIso.apply_symm_apply, hbot, card_filter_delta]
  · rw [he G₀]
    simp only [G₀, OrderIso.apply_symm_apply, htop]
    have := card_filter_epsOne i₀
    omega
  · intro G hG hAG
    have hrk := he G
    generalize hKε : e G = Kε at hrk
    obtain ⟨K, ε⟩ := Kε
    simp only at hrk
    have hε : ε i₀ = false := by
      by_contra hc
      apply hAG
      have : (e A) ≤ e G := by
        simp only [A, OrderIso.apply_symm_apply, hKε, Prod.mk_le_mk]
        refine ⟨hbotle K, fun j ↦ ?_⟩
        by_cases hj : j = i₀
        · subst hj; simp [delta, Bool.eq_true_of_not_eq_false hc]
        · simp [delta, hj]
      exact e.le_iff_le.1 this
    have hsub : (Finset.univ.filter fun j ↦ ε j = true) ⊆ Finset.univ.erase i₀ := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl
      simp [hε] at hj
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at hcard
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    have hKle := Face.rank_le hB K
    have hKrk : K.rank = finrank ℝ (vectorSpan ℝ B) + 1 := by
      have : finrank ℝ (vectorSpan ℝ B) + h = K.rank + (Finset.univ.filter fun j ↦ ε j = true).card := by
        rw [← hdim, ← hG, hrk]
      omega
    have hKB : (K : Set V) = B := (Face.coe_eq_iff_rank_eq hB hne K).2 hKrk
    have hcardε : (Finset.univ.filter fun j ↦ ε j = true).card = h - 1 := by
      have : finrank ℝ (vectorSpan ℝ B) + h = K.rank + (Finset.univ.filter fun j ↦ ε j = true).card := by
        rw [← hdim, ← hG, hrk]
      omega
    have hEq : (Finset.univ.filter fun j ↦ ε j = true) = Finset.univ.erase i₀ :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcardε]; simp)
    have hεeq : ε = epsOne h i₀ := by
      funext j
      have := congrArg (j ∈ ·) hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
        eq_iff_iff] at this
      by_cases hj : j = i₀
      · subst hj; simp [epsOne, hε]
      · simp [epsOne, ← this]
    have hKtop : K = topFace hB.convex := SetLike.coe_injective hKB
    apply e.injective
    rw [hKε, hKtop, hεeq]
    simp only [G₀, OrderIso.apply_symm_apply]

end Model

/-! ### Step 2: transport -/

/-- **A combinatorial iterated pyramid is a pyramid** (`lem:pyr-model-pyramid`). If `X` is a
polytope combinatorially equivalent to `pyrModel h B`, where `B` is a nonempty polytope and
`1 ≤ h`, then `X` is a geometric pyramid over some `R` with a vertex `a` as apex. -/
theorem CombEquiv.exists_isPyramid_of_pyrModel {X : Set E} {B : Set V} (hX : PolytopeSet X)
    (hB : PolytopeSet B) (hne : B.Nonempty) {h : ℕ} (hh : 1 ≤ h)
    (hc : CombEquiv X (_root_.KalaiD5.pyrModel h B)) :
    ∃ R : Set E, ∃ a ∈ Set.extremePoints ℝ X, IsPyramid X R a := by
  obtain ⟨φ⟩ := hc
  have hM := polytopeSet_pyrModel hB h
  have hMne : (_root_.KalaiD5.pyrModel h B).Nonempty := by
    obtain ⟨b, hb⟩ := hne
    exact ⟨(b, 0), subset_convexHull ℝ _ (Or.inl ⟨b, hb, rfl⟩)⟩
  have hdim := (finrank_vectorSpan_eq_of_orderIso hX hM hMne φ).2
  obtain ⟨A, G₀, hA, hG₀, hAG₀, huniq⟩ := exists_unique_facet_notLE_apex hB hne hh
  have hrk : ∀ G : Face X, (φ G).rank = G.rank := Face.rank_orderIso_apply hX hM φ
  have hrk' : ∀ G : Face (_root_.KalaiD5.pyrModel h B), (φ.symm G).rank = G.rank :=
    Face.rank_orderIso_apply hM hX φ.symm
  obtain ⟨a, ha, hAa⟩ := (Face.rank_eq_one_iff hX (φ.symm A)).1 (by rw [hrk', hA])
  have hmem : ∀ G : Face X, a ∈ (G : Set E) ↔ A ≤ φ G := by
    intro G
    have h1 : A ≤ φ G ↔ φ.symm A ≤ G := φ.symm_apply_le.symm
    rw [h1]
    show _ ↔ (φ.symm A : Set E) ⊆ G
    rw [hAa]; simp
  obtain ⟨R, hR⟩ : ∃ R : Set E, IsPyramid X R a := by
    rw [← PolytopeSet.natCard_facets_mem_add_one_eq_iff hX ha]
    set d := finrank ℝ (vectorSpan ℝ X)
    set G₀' : Face X := φ.symm G₀
    have hG₀'mem : G₀' ∈ {G : Face X | G.rank = d} := by
      show G₀'.rank = d
      rw [hrk', hG₀, hdim]
    have := hX.finite_face
    have hfin : ({G : Face X | G.rank = d}).Finite := Set.toFinite _
    have hset : {G : Face X | G.rank = d ∧ a ∈ (G : Set E)} = {G : Face X | G.rank = d} \ {G₀'} := by
      ext G
      simp only [mem_ofPred_eq, mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨hG, haG⟩
        refine ⟨hG, fun hGe ↦ ?_⟩
        rw [hGe] at haG
        exact hAG₀ (by simpa [G₀'] using (hmem G₀').1 haG)
      · rintro ⟨hG, hne'⟩
        refine ⟨hG, (hmem G).2 ?_⟩
        by_contra hAG
        apply hne'
        have : φ G = G₀ := huniq _ (by rw [hrk, hG, hdim]) hAG
        exact φ.injective (by rw [this]; simp [G₀'])
    have := Set.ncard_sdiff_singleton_add_one hG₀'mem hfin
    rw [← hset] at this
    have e1 : Nat.card {G : Face X // G.rank = d ∧ a ∈ (G : Set E)} =
        ({G : Face X | G.rank = d ∧ a ∈ (G : Set E)}).ncard := Nat.card_coe_set_eq _
    have e2 : Nat.card {G : Face X // G.rank = d} = ({G : Face X | G.rank = d}).ncard :=
      Nat.card_coe_set_eq _
    rw [e1, e2]
    exact this
  exact ⟨R, a, ha, hR⟩

/-! ### The consequences -/

/-- A non-pyramid combinatorially equivalent to `pyrModel h (Δ_p × Δ_q)` has `h = 0`
(`lem:pyr-model-pyramid`, consequence). -/
theorem PolytopeSet.eq_zero_of_combEquiv_pyrModel_prod {X : Set E} {p q h : ℕ}
    (hX : PolytopeSet X) (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a)
    (hc : CombEquiv X (pyrModel h (simplexModel p ×ˢ simplexModel q))) : h = 0 := by
  by_contra hh
  have hB : PolytopeSet (simplexModel p ×ˢ simplexModel q) :=
    (polytopeSet_simplexModel p).prod (polytopeSet_simplexModel q)
  have hne : (simplexModel p ×ˢ simplexModel q).Nonempty := by
    have hmem : ((Pi.single 0 1 : Fin (p + 1) → ℝ), (Pi.single 0 1 : Fin (q + 1) → ℝ)) ∈
        extremePoints ℝ (simplexModel p ×ˢ simplexModel q) := by
      rw [extremePoints_simplexModel_prod]
      exact ⟨(0, 0), rfl⟩
    exact ⟨_, extremePoints_subset hmem⟩
  obtain ⟨R, a, -, hR⟩ := CombEquiv.exists_isPyramid_of_pyrModel hX hB hne (Nat.pos_of_ne_zero hh) hc
  exact hnp R a hR

/-- **Six facets and not a pyramid** (`lem:four-six-facets`): a four-polytope with six facets that
is not a pyramid is combinatorially `Δ_3 × Δ_1` or `Δ_2 × Δ_2`. -/
theorem PolytopeSet.combEquiv_of_natCard_facets_eq_six_of_not_isPyramid {F : Set E}
    (hF : PolytopeSet F) (hd : finrank ℝ (vectorSpan ℝ F) = 4)
    (h6 : Nat.card {G : Face F // G.rank = 4} = 6)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid F R a) :
    CombEquiv F (simplexModel 3 ×ˢ simplexModel 1) ∨
      CombEquiv F (simplexModel 2 ×ˢ simplexModel 2) := by
  obtain ⟨p, q, h, hp, hq, hsum, hc⟩ :=
    exists_combEquiv_pyrModel_of_natCard_facets hF hd (by rw [h6])
  have h0 := eq_zero_of_combEquiv_pyrModel_prod hF hnp hc
  subst h0
  have hB : PolytopeSet (simplexModel p ×ˢ simplexModel q) :=
    (polytopeSet_simplexModel p).prod (polytopeSet_simplexModel q)
  have hc' : CombEquiv F (simplexModel p ×ˢ simplexModel q) :=
    hc.trans (combEquiv_pyrModel_zero hB)
  have hpq : (p = 3 ∧ q = 1) ∨ (p = 2 ∧ q = 2) ∨ (p = 1 ∧ q = 3) := by omega
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hc'
  · exact Or.inr hc'
  · exact Or.inl (hc'.trans (combEquiv_prod_comm _ _))

end KalaiD5
