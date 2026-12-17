module

public import KalaiD5.Short.EighteenFacets
public import KalaiD5.Short.PrismDpBound
public import KalaiD5.Short.Budgets
public import KalaiD5.Short.SmallEighteen
public import KalaiD5.Short.EulerFive
public import KalaiD5.Recognition.FullProductsResidual

@[expose] public section

/-!
# Simple facets, the facet inequality and the pair sum at eighteen vertices

Blueprint nodes `lem:eighteen-facets` (c), `lem:eighteen-facet-claim` and `lem:eighteen-pair-sum`
(b), (c); manuscript `kalai_d5_reduced.tex` L341–L346.

Standing hypotheses (H): `E` is a real vector space with `finrank ℝ E = 5`, `P ⊆ E` is a
full-dimensional polytope centred at `0`, `¬ Hanner P` and `s(P) ≤ 243`; moreover `f₀(P) = 18`.
Write `U = ∑ᶠ π, pairCharge π` and `G = ∑ᶠ π, pairLift toricG2 toricG2_neg π` over the antipodal
pairs of facets.

* `CentralAt.combEquiv_simplexModel_of_charge_eq_zero_of_ncard_eq_eighteen`
  (`lem:eighteen-facets` (c)): a facet with charge `0` is a simplex, with `v = g = 0`.
* `CentralAt.vertexSurplus_add_toricG2_le_two_mul_charge_of_ncard_eq_eighteen`
  (`lem:eighteen-facet-claim`): every facet satisfies `f₀(F) - 5 + g(F) ≤ 2 u(F)`.
* `CentralAt.pair_sum_of_ncard_eq_eighteen` (`lem:eighteen-pair-sum` (b)): summing over the
  antipodal pairs, `f₀₄ - 5 f₄ ≤ 2 (2U - G)` and `64 - f₄ ≤ 2 (2U - G)`.
* `CentralAt.natCard_facets_eq_of_ncard_eq_eighteen` (`lem:eighteen-pair-sum` (c)): `G ≥ 0`,
  `64 - f₄ ≤ 4U`, `U ≤ 72 - 3 f₄` and `f₄ ∈ {18, 20}`.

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

/-- **Simple facets are simplices at eighteen vertices** (`lem:eighteen-facets` (c)). Under (H)
with `f₀(P) = 18`, a facet `F` with `u(F) = 0` is combinatorially a simplex `Δ₄`, with
`f₀(F) - 5 = 0` and `g(F) = 0`.

By `CentralAt.facet_standing_of_ncard_le_twenty`, `f₀(F) ≤ 9`, so `F` is `Δ₄`, `Δ₃ × Δ₁` or
`Δ₂ × Δ₂` (`PolytopeSet.combEquiv_of_charge_eq_zero`). The prism is excluded by
`CentralAt.not_combEquiv_typeA_of_ncard_eq_eighteen`. For `Δ₂ × Δ₂`, `signature_typeD` gives
`f₀(F) = 9`, so `F` is full (`CentralAt.isFullFacet_of_ncard_facet_eq_nine`), which
`CentralAt.not_combEquiv_two_two_of_faceCount_le` excludes. The values come from
`CombEquiv.signature_simplex`. -/
theorem CentralAt.combEquiv_simplexModel_of_charge_eq_zero_of_ncard_eq_eighteen
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18)
    {F : Face P} (hF : F.rank = 5) (hu : charge (F : Set E) = 0) :
    CombEquiv (F : Set E) (simplexModel 4) ∧ vertexSurplus (F : Set E) = 0 ∧
      toricG2 (F : Set E) = 0 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨hFP, h4, h2, h10⟩ := hc.facet_standing_of_ncard_le_twenty hP hfull h5 (by omega) hF
  have h9 : (extremePoints ℝ (F : Set E)).ncard ≤ 9 := by
    generalize (extremePoints ℝ (F : Set E)).ncard = a at *
    generalize (extremePoints ℝ P).ncard = b at *
    omega
  have hS : CombEquiv (F : Set E) (simplexModel 4) := by
    rcases PolytopeSet.combEquiv_of_charge_eq_zero hFP h4 hu (by omega) with hS | hA | hD
    · exact hS
    · exact absurd hA (hc.not_combEquiv_typeA_of_ncard_eq_eighteen hP hfull h5 hnH h243 hv F hF)
    · exfalso
      have h9' := (CombEquiv.signature_typeD hFP h4 hD).1
      exact hc.not_combEquiv_two_two_of_faceCount_le hP hfull h243 F
        (hc.isFullFacet_of_ncard_facet_eq_nine hP hfull h5 hv hF h9') hD
  obtain ⟨-, hv0, -, -, -, hg⟩ := CombEquiv.signature_simplex hFP h4 hS
  exact ⟨hS, hv0, hg⟩

/-- **The facet inequality at eighteen vertices** (`lem:eighteen-facet-claim`). Under (H) with
`f₀(P) = 18`, every facet `F` satisfies `f₀(F) - 5 + g(F) ≤ 2 u(F)`. If `u(F) = 0` this is
`CentralAt.combEquiv_simplexModel_of_charge_eq_zero_of_ncard_eq_eighteen`; if `u(F) > 0` it is
`CentralAt.vertexSurplus_add_toricG2_le_two_mul_charge_of_charge_pos`; and `u(F) ≥ 0` by
`PolytopeSet.charge_nonneg_of_finrank_eq_four`. -/
theorem CentralAt.vertexSurplus_add_toricG2_le_two_mul_charge_of_ncard_eq_eighteen
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18)
    {F : Face P} (hF : F.rank = 5) :
    vertexSurplus (F : Set E) + toricG2 (F : Set E) ≤ 2 * charge (F : Set E) := by
  obtain ⟨hFP, h4, -, -⟩ := hc.facet_standing_of_ncard_le_twenty hP hfull h5 (by omega) hF
  have hu0 := hFP.charge_nonneg_of_finrank_eq_four h4
  rcases hu0.eq_or_lt with hu | hu
  · obtain ⟨-, h1, h2⟩ :=
      hc.combEquiv_simplexModel_of_charge_eq_zero_of_ncard_eq_eighteen hP hfull h5 hnH h243 hv hF
        hu.symm
    omega
  · exact hc.vertexSurplus_add_toricG2_le_two_mul_charge_of_charge_pos hP hfull h5 hnH h243 hv hF hu

/-- The sum over the facets of `P` of `φ`, for a negation-invariant `φ`, is twice the sum of the
descent `pairLift φ hφ` over the antipodal pairs of facets. -/
private theorem finsum_facets_eq_two_mul (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (φ : Set E → ℤ) (hφ : ∀ Y, φ (-Y) = φ Y) :
    ∑ᶠ G : {G : Face P // G.rank = 5}, φ ((G : Face P) : Set E) =
      2 * ∑ᶠ π : AntipodalPairs P 5, pairLift φ hφ π :=
  hc.finsum_eq_two_mul_finsum_pairLift hP (by norm_num)
    (hfull.finrank_vectorSpan_eq_five h5).ge φ hφ

/-- **The pair sum at eighteen vertices** (`lem:eighteen-pair-sum` (b)). Under (H) with
`f₀(P) = 18`, with `U = ∑ᶠ pairCharge` and `G = ∑ᶠ pairLift toricG2` over the antipodal pairs of
facets, `f₀₄ - 5 f₄ ≤ 2 (2U - G)` and `64 - f₄ ≤ 2 (2U - G)`.

Summing `CentralAt.vertexSurplus_add_toricG2_le_two_mul_charge_of_ncard_eq_eighteen` over the
facets (each sum is twice the sum over pairs, `finsum_eq_two_mul_finsum_pairLift`) gives
`B + G ≤ 2U`, where `2B = f₀₄ - 5 f₄` (`two_mul_finsum_pairLift_vertexSurplus`); the second
inequality adds `f₀₄ ≥ 4 N - 8` (first clause of `CentralAt.budgets`) with `f₀ = 18`. -/
theorem CentralAt.pair_sum_of_ncard_eq_eighteen
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18) :
    (fl[P, 1, 5] : ℤ) - 5 * f[P, 5] ≤
        2 * (2 * ∑ᶠ π : AntipodalPairs P 5, pairCharge π -
          ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π) ∧
      64 - (f[P, 5] : ℤ) ≤
        2 * (2 * ∑ᶠ π : AntipodalPairs P 5, pairCharge π -
          ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π) := by
  have : Finite (Face P) := hP.finite_face
  have hd := hfull.finrank_vectorSpan_eq_five h5
  have hB := hc.two_mul_finsum_pairLift_vertexSurplus hP hfull h5
  have hfac : ∑ᶠ G : {G : Face P // G.rank = 5},
      (vertexSurplus ((G : Face P) : Set E) + toricG2 ((G : Face P) : Set E)) ≤
        ∑ᶠ G : {G : Face P // G.rank = 5}, 2 * charge ((G : Face P) : Set E) :=
    finsum_le_finsum (Set.toFinite _) (Set.toFinite _) fun G ↦
      hc.vertexSurplus_add_toricG2_le_two_mul_charge_of_ncard_eq_eighteen hP hfull h5 hnH h243 hv
        G.2
  rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _), ← mul_finsum _ (2 : ℤ),
    finsum_facets_eq_two_mul hP hfull hc h5 vertexSurplus vertexSurplus_neg,
    finsum_facets_eq_two_mul hP hfull hc h5 toricG2 toricG2_neg,
    finsum_facets_eq_two_mul hP hfull hc h5 charge charge_neg] at hfac
  have hbud := (hc.budgets hP hfull h5
    ((PolytopeSet.faceCount_le_243_iff hP hd).1 h243 |> fun h ↦ by exact_mod_cast h)).1
  have h1 : (f[P, 1] : ℤ) = 18 := by rw [hP.natCard_rank_eq_one, hv]; rfl
  rw [h1] at hbud
  change (2 * ∑ᶠ π : AntipodalPairs P 5, pairLift vertexSurplus vertexSurplus_neg π) = _ at hB
  have hU : (∑ᶠ π : AntipodalPairs P 5, pairCharge π) =
      ∑ᶠ π : AntipodalPairs P 5, pairLift charge charge_neg π := rfl
  rw [hU]
  generalize (∑ᶠ π : AntipodalPairs P 5, pairLift vertexSurplus vertexSurplus_neg π) = B at *
  generalize (∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π) = G at *
  generalize (∑ᶠ π : AntipodalPairs P 5, pairLift charge charge_neg π) = U at *
  generalize (fl[P, 1, 5] : ℤ) = a at *
  generalize (f[P, 5] : ℤ) = b at *
  constructor <;> linarith

/-- **The pair sum and `f₄ ∈ {18, 20}`** (`lem:eighteen-pair-sum` (c)). Under (H) with
`f₀(P) = 18`, `G ≥ 0`, `64 - f₄ ≤ 4U`, `U ≤ 72 - 3 f₄` and `f₄ = 18` or `f₄ = 20`.

`G ≥ 0` is `PolytopeSet.toricG2_nonneg` on facets; the first bound is
`CentralAt.pair_sum_of_ncard_eq_eighteen`; `U ≤ T = E - 3N + 6 ≤ 126 - 3N` is `CentralAt.budgets`
with `N = 18 + f₄`; and `f₄ ≥ 18` (`CentralAt.eighteen_le_natCard_facets`) is even
(`CentralAt.even_natCard_rank`). -/
theorem CentralAt.natCard_facets_eq_of_ncard_eq_eighteen
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18) :
    0 ≤ ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π ∧
      64 - (f[P, 5] : ℤ) ≤ 4 * ∑ᶠ π : AntipodalPairs P 5, pairCharge π ∧
      ∑ᶠ π : AntipodalPairs P 5, pairCharge π ≤ 72 - 3 * (f[P, 5] : ℤ) ∧
      (f[P, 5] = 18 ∨ f[P, 5] = 20) := by
  have : Finite (Face P) := hP.finite_face
  have hd := hfull.finrank_vectorSpan_eq_five h5
  have hG : 0 ≤ ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π := by
    have h := finsum_facets_eq_two_mul hP hfull hc h5 toricG2 toricG2_neg
    have h0 : 0 ≤ ∑ᶠ G : {G : Face P // G.rank = 5}, toricG2 ((G : Face P) : Set E) :=
      finsum_nonneg fun G ↦ PolytopeSet.toricG2_nonneg
        ((G.1).isFaceOf.polytopeSet hP)
        (by rw [Face.finrank_vectorSpan_of_rank_eq_add_one G.1 (k := 4) G.2]; norm_num)
    omega
  obtain ⟨-, h2⟩ := hc.pair_sum_of_ncard_eq_eighteen hP hfull h5 hnH h243 hv
  have hE : f[P, 2] + f[P, 4] ≤ 120 := by
    have := (PolytopeSet.faceCount_le_243_iff hP hd).1 h243
    exact_mod_cast this
  obtain ⟨-, hU, hT, -⟩ := hc.budgets hP hfull h5 hE
  have h18 := hc.eighteen_le_natCard_facets hP hfull h5 hnH h243
  obtain ⟨m, hm⟩ := hc.even_natCard_rank (k := 5) (by norm_num) hd.ge
  have h1 : (f[P, 1] : ℤ) = 18 := by rw [hP.natCard_rank_eq_one, hv]; rfl
  rw [h1] at hT
  have hU' : ∑ᶠ π : AntipodalPairs P 5, pairCharge π ≤ 72 - 3 * (f[P, 5] : ℤ) := by
    generalize (∑ᶠ π : AntipodalPairs P 5, pairCharge π) = U at *
    generalize (f[P, 5] : ℤ) = b at *
    linarith
  generalize (∑ᶠ π : AntipodalPairs P 5, pairCharge π) = U at *
  generalize (∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π) = G at *
  generalize f[P, 5] = n at *
  omega

end KalaiD5
