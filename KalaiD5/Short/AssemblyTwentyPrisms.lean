module

public import KalaiD5.Short.AssemblyTwentyCharge
public import KalaiD5.Short.RidgeExcess
public import KalaiD5.Short.TwentyThreePairs
public import KalaiD5.Counting.FlagFibres

@[expose] public section

/-!
# The charge vanishes at twenty vertices; all facets are tetrahedral prisms

Blueprint nodes `lem:twenty-U-zero` (clause (e)) and `lem:twenty-all-prisms`; manuscript
`kalai_d5_reduced.tex` L366–L372.

Hypotheses (H): `E` is a real vector space with `finrank ℝ E = 5`, `P ⊆ E` is a full-dimensional
polytope centred at `0`, not Hanner, with `s(P) ≤ 243`; (T20): `P` has `20` vertices and at least
`20` facets. `U`, `G` (`U°`, `G°`) are the sums of `pairCharge`, `pairLift toricG2` over the
antipodal facet pairs of `P` (of `polar P`).

* `CentralAt.finsum_pairCharge_eq_zero_of_ncard_eq_twenty`: `U = U° = G = G° = 0`;
* `CentralAt.combEquiv_typeA_of_ncard_eq_twenty`: `f₄ = 20`, `f₀₄ = 160`, and every facet is simple
  with eight vertices and combinatorially a tetrahedral prism.

No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- `f[X, k]` is the number of faces of rank `k` of `X`. -/
local notation "f[" X "," k "]" => Nat.card {K : Face X // Face.rank K = k}

/-- `fl[X, a, b]` is the number of flags `G₁ ≤ G₂` of `X` with ranks `a` and `b`. -/
local notation "fl[" X "," a "," b "]" =>
  Nat.card {p : Face X × Face X //
    Face.rank (Prod.fst p) = a ∧ Face.rank (Prod.snd p) = b ∧ Prod.fst p ≤ Prod.snd p}

namespace CentralAt

/-- The per-facet estimate in `lem:twenty-U-zero` (e): if `a ≤ 2` (the dimension of the negative
stress space), a facet `F` satisfies `g(F) - u(F) ≤ 0`, and `≤ -1` if `u(F) > 0`.

For `u > 0`, `toricG2_lt_charge_or_of_ncard_le_twenty` leaves `g < u` or `g = u ≥ 3`; the latter
contradicts `g ≤ a ≤ 2` (`toricG2_le_finrank_negStressSpace`). For `u = 0`, `g = 0`
(`simple_facet_spec_of_ncard_eq_twenty`). -/
theorem toricG2_sub_charge_le_of_finrank_negStressSpace_le_two (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) (h20 : (extremePoints ℝ P).ncard = 20) (h20' : 20 ≤ f[P, 5])
    {α : ApexChoice P} (hα : α.IsAntipodal)
    (ha : (finrank ℝ (negStressSpace (twoSkeleton P α)) : ℤ) ≤ 2) {F : Face P}
    (hF : F.rank = 5) :
    toricG2 (F : Set E) - charge (F : Set E) ≤ 0 ∧
      (0 < charge (F : Set E) → toricG2 (F : Set E) - charge (F : Set E) ≤ -1) := by
  have hu0 : 0 ≤ charge (F : Set E) := by
    obtain ⟨hFP, h4, -, -⟩ := hc.facet_standing_of_ncard_le_twenty hP hfull h5 h20.le hF
    exact hFP.charge_nonneg_of_finrank_eq_four h4
  have hga := hc.toricG2_le_finrank_negStressSpace hP hfull h5 hα F hF
  rcases hu0.eq_or_lt with hu | hu
  · have hg := (hc.simple_facet_spec_of_ncard_eq_twenty hP hfull h5 hnH h243 h20 h20' hF
      hu.symm).1
    refine ⟨by omega, fun h ↦ by omega⟩
  · have hs := hc.toricG2_lt_charge_or_of_ncard_le_twenty hP hfull h5 hnH h243 h20.le hF hu
    refine ⟨?_, fun _ ↦ ?_⟩ <;> omega

/-- **`lem:twenty-U-zero` (e).** Under (H) and (T20), `U = 0`, `U° = 0`, `G = 0` and `G° = 0`.

Suppose `U > 0`. As `U° = U`, `U° < 2U`, so some ridge has positive excess
(`finsum_pairCharge_polar_lt_two_mul_iff`), and two facets `F, F'` of positive charge with
`F' ≠ ±F` exist (`exists_facets_charge_pos_of_ridgeMoment_pos`); they lie in distinct antipodal
pairs. For an antipodal apex choice, `a = G + 2 - U ≤ 2`, so every pair has `g - u ≤ 0` and the two
pairs have `g - u ≤ -1`; summing, `G - U ≤ -2`, hence `a ≤ 0`, `a = 0`, `G = 0` and `U = 2`
(`min_two_le_finrank_negStressSpace`). But `0 < U ≤ 2` gives `U° = 4 ≠ 2`
(`ridges_simple_of_finsum_pairCharge_le_two`). So `U = 0`, and the rest follows from
`0 ≤ G ≤ U` and `0 ≤ G° ≤ U°`. -/
theorem finsum_pairCharge_eq_zero_of_ncard_eq_twenty (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (h20 : (extremePoints ℝ P).ncard = 20) (h20' : 20 ≤ f[P, 5]) :
    ∑ᶠ π : AntipodalPairs P 5, pairCharge π = 0 ∧
      ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π = 0 ∧
      ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π = 0 ∧
      ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π = 0 := by
  classical
  have hfin := hP.finite_face
  have : Finite (AntipodalPairs P 5) := Quotient.finite _
  have : Fintype (AntipodalPairs P 5) := Fintype.ofFinite _
  have hdim := hfull.finrank_vectorSpan_eq_five h5
  obtain ⟨α, hα⟩ := ApexChoice.exists_isAntipodal hP hc (by rw [hdim]; norm_num)
  obtain ⟨hU0, -⟩ := hc.finsum_pairCharge_nonneg hP hfull h5
  obtain ⟨hG0, hG0'⟩ := hc.finsum_pairLift_toricG2_nonneg_of_five hP hfull h5
  obtain ⟨-, -, hGU, -, -, -, -⟩ := hc.twenty_f4_bounds hP hfull h5 hnH h243 h20 h20'
  obtain ⟨-, -, -, hGU', -, -⟩ := hc.twenty_f4_polar_bounds hP hfull h5 hnH h243 h20 h20'
  have hUU := hc.finsum_pairCharge_polar_eq_of_ncard_eq_twenty hP hfull h5 hnH h243 h20 h20'
  have ha := hc.finrank_negStressSpace_eq_of_ncard_eq_twenty hP hfull h5 hnH h243 h20 h20' hα
  have hm := hc.min_two_le_finrank_negStressSpace hP hfull h5 hα
  have hdiff : ∀ F : Face P, F.rank = 5 → (finrank ℝ (negStressSpace (twoSkeleton P α)) : ℤ) ≤ 2 →
      toricG2 (F : Set E) - charge (F : Set E) ≤ 0 ∧
        (0 < charge (F : Set E) → toricG2 (F : Set E) - charge (F : Set E) ≤ -1) :=
    fun F hF ha2 ↦ hc.toricG2_sub_charge_le_of_finrank_negStressSpace_le_two hP hfull h5 hnH h243
      h20 h20' hα ha2 hF
  have hU : ∑ᶠ π : AntipodalPairs P 5, pairCharge π = 0 := by
    by_contra hne
    have hUpos : 0 < ∑ᶠ π : AntipodalPairs P 5, pairCharge π := lt_of_le_of_ne hU0 (Ne.symm hne)
    have ha2 : (finrank ℝ (negStressSpace (twoSkeleton P α)) : ℤ) ≤ 2 := by omega
    have hlt : ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π <
        2 * ∑ᶠ π : AntipodalPairs P 5, pairCharge π := by omega
    obtain ⟨R, hR, hε⟩ := (hc.finsum_pairCharge_polar_lt_two_mul_iff hP hfull h5).1 hlt
    obtain ⟨F, F', hF, hF', -, -, hFF', hneg, hFpos, hF'pos⟩ :=
      exists_facets_charge_pos_of_ridgeMoment_pos hP hfull hc h5 R hR hε
    set π₁ : AntipodalPairs P 5 := Quotient.mk (antipodalSetoid P 5) ⟨F, hF⟩ with hπ₁
    set π₂ : AntipodalPairs P 5 := Quotient.mk (antipodalSetoid P 5) ⟨F', hF'⟩ with hπ₂
    have hπ : π₁ ≠ π₂ := by
      intro h
      have h' := Quotient.exact h
      change ((F' : Face P) : Set E) = (F : Face P) ∨ ((F' : Face P) : Set E) = -(F : Set E) at h'
      rcases h' with h' | h'
      · exact hFF' (SetLike.coe_injective h').symm
      · exact hneg h'
    -- the per-pair bound
    have hpair : ∀ π : AntipodalPairs P 5,
        pairLift toricG2 toricG2_neg π - pairCharge π ≤ 0 ∧
          (0 < pairCharge π → pairLift toricG2 toricG2_neg π - pairCharge π ≤ -1) := by
      intro π
      induction π using Quotient.inductionOn with
      | h G =>
        rw [pairCharge_eq_pairLift, pairLift_mk, pairLift_mk]
        exact hdiff G.1 G.2 ha2
    have h1 : pairLift toricG2 toricG2_neg π₁ - pairCharge π₁ ≤ -1 :=
      (hpair π₁).2 hFpos
    have h2 : pairLift toricG2 toricG2_neg π₂ - pairCharge π₂ ≤ -1 :=
      (hpair π₂).2 hF'pos
    have hsum : ∑ π : AntipodalPairs P 5, (pairLift toricG2 toricG2_neg π - pairCharge π) ≤ -2 := by
      rw [← Finset.sum_add_sum_compl {π₁, π₂}]
      have hA : ∑ π ∈ ({π₁, π₂} : Finset (AntipodalPairs P 5)),
          (pairLift toricG2 toricG2_neg π - pairCharge π) ≤ -2 := by
        rw [Finset.sum_pair hπ]
        omega
      have hB : ∑ π ∈ ({π₁, π₂} : Finset (AntipodalPairs P 5))ᶜ,
          (pairLift toricG2 toricG2_neg π - pairCharge π) ≤ 0 :=
        Finset.sum_nonpos fun π _ ↦ (hpair π).1
      omega
    rw [Finset.sum_sub_distrib, ← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype] at hsum
    have hG : ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π = 0 := by
      rw [min_def] at hm
      split_ifs at hm <;> omega
    obtain ⟨-, hU4⟩ := hc.ridges_simple_of_finsum_pairCharge_le_two hP hfull h5 hnH h243 h20.le
      hUpos (by omega)
    omega
  have hU' : ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π = 0 := by omega
  refine ⟨hU, hU', ?_, ?_⟩ <;> omega

/-- **`lem:twenty-all-prisms`.** Under (H) and (T20), `f₄ = 20`, `f₀₄ = 160`, and every facet `F`
of `P` is simple, has `8` vertices, and is combinatorially a tetrahedral prism `Δ₃ × Δ₁`.

`f₀₄ = 160` is the ridge count `4U° = 6f₃ - f₀₄ - 10f₄ + 2G` with `U° = G = 0`, `f₃ = 60`,
`f₄ = 20`. Every facet has charge `0` since `∑ charge = 2U = 0` with nonnegative terms. By
`simple_facet_spec_of_ncard_eq_twenty` a facet is a simplex (`5` vertices) or a prism (`8`). Finally
`f₀₄ = ∑_F f₀(F)` (`natCard_flag_pair_eq_finsum`) over `20` facets with `f₀(F) ≤ 8` forces
`f₀(F) = 8`, ruling out the simplex. -/
theorem combEquiv_typeA_of_ncard_eq_twenty (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (h20 : (extremePoints ℝ P).ncard = 20) (h20' : 20 ≤ f[P, 5]) :
    f[P, 5] = 20 ∧ fl[P, 1, 5] = 160 ∧
      ∀ F : Face P, F.rank = 5 → charge (F : Set E) = 0 ∧
        (extremePoints ℝ (F : Set E)).ncard = 8 ∧
        CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1) := by
  classical
  have hfin := hP.finite_face
  have hdim := hfull.finrank_vectorSpan_eq_five h5
  obtain ⟨hU, hU', hG, hG'⟩ :=
    hc.finsum_pairCharge_eq_zero_of_ncard_eq_twenty hP hfull h5 hnH h243 h20 h20'
  obtain ⟨h4, h2, h4', hN, -, -⟩ := hc.twenty_f4 hP hfull h5 hnH h243 h20 h20'
  have hR := hc.four_mul_finsum_pairCharge_polar_eq hP hfull h5
  rw [hU', hG, h4', h4] at hR
  have hflag : fl[P, 1, 5] = 160 := by
    have : ((fl[P, 1, 5] : ℕ) : ℤ) = 160 := by
      push_cast at hR
      omega
    exact_mod_cast this
  -- every facet is simple
  have hsum := hc.finsum_charge_eq_two_mul hP (k := 5) (by norm_num) (by rw [hdim])
  rw [hU] at hsum
  have hnn : ∀ G : {G : Face P // G.rank = 5}, 0 ≤ charge ((G.1 : Face P) : Set E) := fun G ↦ by
    obtain ⟨hFP, h4, -, -⟩ := hc.facet_standing_of_ncard_le_twenty hP hfull h5 h20.le G.2
    exact hFP.charge_nonneg_of_finrank_eq_four h4
  have : Finite {G : Face P // G.rank = 5} := Finite.of_injective (Subtype.val) Subtype.val_injective
  have : Fintype {G : Face P // G.rank = 5} := Fintype.ofFinite _
  have hsimple : ∀ F : Face P, F.rank = 5 → charge (F : Set E) = 0 := by
    intro F hF
    rw [finsum_eq_sum_of_fintype] at hsum
    have := (Finset.sum_eq_zero_iff_of_nonneg fun G _ ↦ hnn G).1 (by simpa using hsum)
      ⟨F, hF⟩ (Finset.mem_univ _)
    exact this
  -- the vertex number of each facet is `5` or `8`
  have hspec : ∀ F : Face P, F.rank = 5 →
      (extremePoints ℝ (F : Set E)).ncard = 5 ∧
          CombEquiv (F : Set E) (simplexModel 4) ∨
        (extremePoints ℝ (F : Set E)).ncard = 8 ∧
          CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1) := by
    intro F hF
    obtain ⟨hFP, h4, -, -⟩ := hc.facet_standing_of_ncard_le_twenty hP hfull h5 h20.le hF
    rcases (hc.simple_facet_spec_of_ncard_eq_twenty hP hfull h5 hnH h243 h20 h20' hF
      (hsimple F hF)).2 with h | h
    · exact Or.inl ⟨(CombEquiv.signature_simplex hFP h4 h).1, h⟩
    · exact Or.inr ⟨(CombEquiv.signature_typeA hFP h4 h).1, h⟩
  have hle8 : ∀ F : Face P, F.rank = 5 → (extremePoints ℝ (F : Set E)).ncard ≤ 8 := by
    intro F hF
    rcases hspec F hF with h | h <;> omega
  -- averaging
  have hflagsum := hP.natCard_flag_pair_eq_finsum 0 4
  have hv : ∀ G : {G : Face P // G.rank = 4 + 1},
      Nat.card {H : Face ((G : Face P) : Set E) // H.rank = 0 + 1} =
        (extremePoints ℝ ((G : Face P) : Set E)).ncard := fun G ↦ by
    obtain ⟨hFP, -, -, -⟩ := hc.facet_standing_of_ncard_le_twenty hP hfull h5 h20.le G.2
    exact hFP.natCard_rank_eq_one
  have hall : ∀ F : Face P, F.rank = 5 → (extremePoints ℝ (F : Set E)).ncard = 8 := by
    have hcount : Nat.card {G : Face P // G.rank = 5} = 20 := h4
    have hfl : ∑ G : {G : Face P // G.rank = 5}, (extremePoints ℝ ((G : Face P) : Set E)).ncard
        = 160 := by
      have h := hflagsum
      rw [finsum_congr hv, finsum_eq_sum_of_fintype] at h
      rw [← h]
      exact hflag
    have h8 : ∑ G : {G : Face P // G.rank = 5}, (extremePoints ℝ ((G : Face P) : Set E)).ncard
        = ∑ G : {G : Face P // G.rank = 5}, 8 := by
      rw [hfl, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hcount]
      rfl
    intro F hF
    exact (Finset.sum_eq_sum_iff_of_le (fun (G : {G : Face P // G.rank = 5}) _ ↦ hle8 G.1 G.2)).1
      h8 ⟨F, hF⟩ (Finset.mem_univ _)
  refine ⟨h4, hflag, fun F hF ↦ ⟨hsimple F hF, hall F hF, ?_⟩⟩
  rcases hspec F hF with ⟨h, -⟩ | ⟨-, h⟩
  · have := hall F hF
    omega
  · exact h

end CentralAt

end KalaiD5
