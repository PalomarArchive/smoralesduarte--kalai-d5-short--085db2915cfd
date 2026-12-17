module

public import KalaiD5.Short.ProductLinks
public import KalaiD5.Short.TwentyNonsimple
public import KalaiD5.Short.AssemblyTwentyEdges
public import KalaiD5.Short.EulerFive

@[expose] public section

/-!
# Stress against charge at twenty vertices: `G ≤ U`, and `G - U ≤ -6 + (f₄/2 - 6)`

Blueprint node `lem:product-links` (b), (c); manuscript `kalai_d5_reduced.tex` L309–L312,
L336–L337.

Standing hypotheses (H): `E` is a real vector space with `finrank ℝ E = 5`, `P ⊆ E` is a
full-dimensional polytope centred at `0`, not Hanner, with `s(P) ≤ 243`. `U` is the sum of
`pairCharge` over `AntipodalPairs P 5` and `G` the sum of `pairLift toricG2 toricG2_neg`; both are
in `ℤ`.

* `CentralAt.toricG2_sub_charge_spec_of_ncard_le_twenty`: facet-level bounds for `d = g - u`:
  `d ≤ 1`; `u = 0 < g` forces a triangle product; `1 ≤ u ≤ 2` gives `d ≤ -1`; `u > 0` gives
  `d ≤ 0`.
* `CentralAt.finsum_pairLift_toricG2_le_finsum_pairCharge_of_ncard_eq_twenty` (clause (b)): with
  `f₀ = 20` and `U ≤ 7`, `G ≤ U`.
* `CentralAt.finsum_pairLift_toricG2_sub_finsum_pairCharge_le_of_typeD` (clause (c)): if moreover
  some facet is a triangle product, `2 (G - U) ≤ f₄ - 24` and `G < U`.

Faces and antipodal pairs are distinct counting units: the sums run over `AntipodalPairs P 5`, and
`f₄` counts faces. No new definitions; all budgets are in `ℤ`.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

namespace CentralAt

/-- **Facet-level stress against charge at twenty vertices** (`lem:product-links` (b), (c)). Under
(H) with `f₀ ≤ 20`, a facet `F` has `g - u ≤ 1`; if `u = 0 < g` then `F` is a triangle product; if
`1 ≤ u ≤ 2` then `g - u ≤ -1`; and if `u > 0` then `g ≤ u`. -/
theorem toricG2_sub_charge_spec_of_ncard_le_twenty (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (h20 : (extremePoints ℝ P).ncard ≤ 20) {F : Face P} (hF : F.rank = 5) :
    toricG2 (F : Set E) - charge (F : Set E) ≤ 1 ∧
      (charge (F : Set E) = 0 → 0 < toricG2 (F : Set E) →
        CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) ∧
      (1 ≤ charge (F : Set E) → charge (F : Set E) ≤ 2 →
        toricG2 (F : Set E) - charge (F : Set E) ≤ -1) ∧
      (0 < charge (F : Set E) → toricG2 (F : Set E) ≤ charge (F : Set E)) := by
  obtain ⟨hFP, h4, -, h10⟩ := hc.facet_standing_of_ncard_le_twenty hP hfull h5 h20 hF
  have hu0 := hFP.charge_nonneg_of_finrank_eq_four h4
  have h11 : (extremePoints ℝ (F : Set E)).ncard ≤ 11 := by omega
  have hmain : 0 < charge (F : Set E) →
      toricG2 (F : Set E) < charge (F : Set E) ∨
        (toricG2 (F : Set E) = charge (F : Set E) ∧ 3 ≤ charge (F : Set E)) :=
    fun hu ↦ hc.toricG2_lt_charge_or_of_ncard_le_twenty hP hfull h5 hnH h243 h20 hF hu
  generalize hg : toricG2 (F : Set E) = g at *
  generalize hu : charge (F : Set E) = u at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hu0.eq_or_lt with h0 | hpos
    · have := hFP.toricG2_le_one_of_charge_eq_zero h4 (hu.trans h0.symm) h11
      omega
    · have := hmain hpos
      omega
  · intro h0 hgpos
    rw [← hg] at hgpos
    exact (hFP.combEquiv_typeD_of_toricG2_pos h4 (hu.trans h0) h11 hgpos).1
  · intro h1 h2
    have := hmain (by omega)
    omega
  · intro hpos
    have := hmain hpos
    omega

/-- The `pairCharge` of every antipodal pair of facets is nonnegative (four-dimensional facets, as
in `PolytopeSet.charge_nonneg_of_finrank_eq_four`). -/
theorem pairCharge_nonneg_of_five (hP : PolytopeSet P) (hfull : FullDim P)
    (h5 : finrank ℝ E = 5) (π : AntipodalPairs P 5) : 0 ≤ pairCharge π := by
  induction π using Quotient.inductionOn with
  | h G =>
    have hspan := hfull.finrank_vectorSpan_eq_five h5
    have h4 := G.1.finrank_vectorSpan_of_rank_eq_add_one (k := 4) G.2
    exact (G.1.isFaceOf.polytopeSet hP).charge_nonneg_of_finrank_eq_four h4

/-- The pair-level form of `toricG2_sub_charge_spec_of_ncard_le_twenty`: for each antipodal pair `π`
of facets, `d(π) = g(π) - u(π) ≤ 1`, and `d(π) ≤ 0` unless some facet of `P` is a triangle product;
a pair with `1 ≤ u ≤ 2` has `d ≤ -1`. -/
theorem pairLift_toricG2_sub_pairCharge_spec (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (h20 : (extremePoints ℝ P).ncard ≤ 20) (π : AntipodalPairs P 5) :
    pairLift toricG2 toricG2_neg π - pairCharge π ≤ 1 ∧
      (pairLift toricG2 toricG2_neg π - pairCharge π ≤ 0 ∨
        ∃ F : Face P, F.rank = 5 ∧
          CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) ∧
      (1 ≤ pairCharge π → pairCharge π ≤ 2 →
        pairLift toricG2 toricG2_neg π - pairCharge π ≤ -1) := by
  induction π using Quotient.inductionOn with
  | h G =>
    obtain ⟨ha, hb, hcc, hd⟩ := hc.toricG2_sub_charge_spec_of_ncard_le_twenty hP hfull h5 hnH h243
      h20 G.2
    rw [pairCharge_eq_pairLift]
    simp only [pairLift_mk]
    refine ⟨ha, ?_, hcc⟩
    by_cases hD : CombEquiv ((G.1 : Face P) : Set E) (simplexModel 2 ×ˢ simplexModel 2)
    · exact Or.inr ⟨G.1, G.2, hD⟩
    · left
      have hspan := hfull.finrank_vectorSpan_eq_five h5
      have h4 := G.1.finrank_vectorSpan_of_rank_eq_add_one (k := 4) G.2
      have hu0 : 0 ≤ charge ((G.1 : Face P) : Set E) :=
        (G.1.isFaceOf.polytopeSet hP).charge_nonneg_of_finrank_eq_four h4
      rcases hu0.eq_or_lt with h0 | hpos
      · by_contra hcon
        exact hD (hb h0.symm (by omega))
      · have := hd hpos
        omega

/-- **`G - U ≤ -6 + (f₄/2 - 6)` at a triangle-product facet** (`lem:product-links` (c)). Under (H)
with `f₀ = 20` and `U ≤ 7`, if some facet `F` is a triangle product, then
`2 (G - U) ≤ f₄ - 24` (`f₄` the number of facets), and in particular `G < U`. The six nonsimple
antipodal pairs come from `exists_six_nonsimple_pairs_of_typeD`; `f₄ ≤ 22` from
`natCard_vertices_add_facets_le_forty_two`. -/
theorem finsum_pairLift_toricG2_sub_finsum_pairCharge_le_of_typeD (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) (h20 : (extremePoints ℝ P).ncard = 20)
    (hU : ∑ᶠ π : AntipodalPairs P 5, pairCharge π ≤ 7) {F : Face P} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) :
    2 * (∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π -
        ∑ᶠ π : AntipodalPairs P 5, pairCharge π) ≤
        (Nat.card {K : Face P // K.rank = 5} : ℤ) - 24 ∧
      ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π <
        ∑ᶠ π : AntipodalPairs P 5, pairCharge π := by
  classical
  have hfin := hP.finite_face
  have : Finite (AntipodalPairs P 5) := Quotient.finite _
  have : Fintype (AntipodalPairs P 5) := Fintype.ofFinite _
  have hspan := hfull.finrank_vectorSpan_eq_five h5
  obtain ⟨π, hπinj, hπ1⟩ := hc.exists_six_nonsimple_pairs_of_typeD hP hfull h5 h20 hF hD
  -- the number of facets
  have hf5 : Nat.card {K : Face P // K.rank = 5} = 2 * Fintype.card (AntipodalPairs P 5) := by
    rw [hc.natCard_eq_two_mul_natCard_antipodalPairs hP (k := 5) (by norm_num) hspan.ge,
      Nat.card_eq_fintype_card]
  have hf1 : Nat.card {K : Face P // K.rank = 1} = 20 := by
    rw [hP.natCard_rank_eq_one, h20]
  have hE : Nat.card {K : Face P // K.rank = 2} + Nat.card {K : Face P // K.rank = 4} ≤ 120 := by
    have := (hP.faceCount_le_243_iff hspan).1 h243
    exact_mod_cast this
  have hN := hc.natCard_vertices_add_facets_le_forty_two hP hfull h5 hE
  have hpos : ∀ π : AntipodalPairs P 5, 0 ≤ pairCharge π :=
    pairCharge_nonneg_of_five hP hfull h5
  have hspec := fun π : AntipodalPairs P 5 ↦
    pairLift_toricG2_sub_pairCharge_spec hP hfull hc h5 hnH h243 h20.le π
  simp only [finsum_eq_sum_of_fintype] at hU ⊢
  set A : Finset (AntipodalPairs P 5) := Finset.univ.image π with hA
  have hAcard : A.card = 6 := by
    rw [hA, Finset.card_image_of_injective _ hπinj]
    simp
  -- each of the six charges is at most `2`
  have hsumA : ∑ x ∈ A, pairCharge x ≤ ∑ x, pairCharge x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ hpos x
  have hsumA' : ∑ x ∈ A, pairCharge x = ∑ t : Fin 6, pairCharge (π t) :=
    Finset.sum_image fun a _ b _ h ↦ hπinj h
  have hle2 : ∀ t : Fin 6, pairCharge (π t) ≤ 2 := by
    intro t
    have h1 : ∑ s : Fin 6, (pairCharge (π s) - 1) = ∑ s : Fin 6, pairCharge (π s) - 6 := by
      simp [Finset.sum_sub_distrib]
    have h2 : pairCharge (π t) - 1 ≤ ∑ s : Fin 6, (pairCharge (π s) - 1) :=
      Finset.single_le_sum (f := fun s ↦ pairCharge (π s) - 1)
        (fun s _ ↦ by have := hπ1 s; omega) (Finset.mem_univ t)
    omega
  -- the sum over `A` of `d`
  have hdA : ∑ x ∈ A, (pairLift toricG2 toricG2_neg x - pairCharge x) ≤ -6 := by
    rw [hA, Finset.sum_image fun a _ b _ h ↦ hπinj h]
    calc ∑ t : Fin 6, (pairLift toricG2 toricG2_neg (π t) - pairCharge (π t))
        ≤ ∑ _t : Fin 6, (-1 : ℤ) :=
          Finset.sum_le_sum fun t _ ↦ (hspec (π t)).2.2 (hπ1 t) (hle2 t)
      _ = -6 := by simp
  have hdB : ∑ x ∈ Aᶜ, (pairLift toricG2 toricG2_neg x - pairCharge x) ≤ ∑ _x ∈ Aᶜ, (1 : ℤ) :=
    Finset.sum_le_sum fun x _ ↦ (hspec x).1
  have hBcard : (∑ _x ∈ Aᶜ, (1 : ℤ)) = (Fintype.card (AntipodalPairs P 5) : ℤ) - 6 := by
    rw [Finset.sum_const, Finset.card_compl, hAcard]
    have : 6 ≤ Fintype.card (AntipodalPairs P 5) := by
      rw [← hAcard]
      exact Finset.card_le_univ _
    simp only [nsmul_eq_mul, mul_one]
    push_cast [Nat.cast_sub this]
    ring
  have hsplit := Finset.sum_add_sum_compl A
    (fun x ↦ pairLift toricG2 toricG2_neg x - pairCharge x)
  have hf5' : (Nat.card {K : Face P // K.rank = 5} : ℤ) = 2 * Fintype.card (AntipodalPairs P 5) := by
    exact_mod_cast hf5
  have hN' : (Fintype.card (AntipodalPairs P 5) : ℤ) ≤ 11 := by
    have : Nat.card {K : Face P // K.rank = 1} + Nat.card {K : Face P // K.rank = 5} ≤ 42 := hN
    omega
  have hdiff := Finset.sum_sub_distrib (s := (Finset.univ : Finset (AntipodalPairs P 5)))
    (f := fun x ↦ pairLift toricG2 toricG2_neg x) (g := fun x ↦ pairCharge x)
  generalize ∑ x : AntipodalPairs P 5, (pairLift toricG2 toricG2_neg x - pairCharge x) = D at *
  generalize ∑ x ∈ A, (pairLift toricG2 toricG2_neg x - pairCharge x) = DA at *
  generalize ∑ x ∈ Aᶜ, (pairLift toricG2 toricG2_neg x - pairCharge x) = DB at *
  generalize (Fintype.card (AntipodalPairs P 5) : ℤ) = n at *
  generalize (∑ _x ∈ Aᶜ, (1 : ℤ)) = c at *
  omega

/-- **`G ≤ U` at twenty vertices** (`lem:product-links` (b)). Under (H) with `f₀ = 20` and
`U ≤ 7`, `G ≤ U`, where `U = ∑ pairCharge` and `G = ∑ pairLift toricG2 toricG2_neg` over
`AntipodalPairs P 5`. -/
theorem finsum_pairLift_toricG2_le_finsum_pairCharge_of_ncard_eq_twenty (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) (h20 : (extremePoints ℝ P).ncard = 20)
    (hU : ∑ᶠ π : AntipodalPairs P 5, pairCharge π ≤ 7) :
    ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π ≤
      ∑ᶠ π : AntipodalPairs P 5, pairCharge π := by
  by_cases hex : ∃ F : Face P, F.rank = 5 ∧
      CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)
  · obtain ⟨F, hF, hD⟩ := hex
    have := hc.finsum_pairLift_toricG2_sub_finsum_pairCharge_le_of_typeD hP hfull h5 hnH h243 h20
      hU hF hD
    omega
  · have := hP.finite_face
    have : Finite (AntipodalPairs P 5) := Quotient.finite _
    have : Fintype (AntipodalPairs P 5) := Fintype.ofFinite _
    simp only [finsum_eq_sum_of_fintype]
    rw [← sub_nonpos, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonpos fun π _ ↦ ?_
    obtain ⟨-, h2, -⟩ := pairLift_toricG2_sub_pairCharge_spec hP hfull hc h5 hnH h243 h20.le π
    exact h2.resolve_right hex

end CentralAt

end KalaiD5
