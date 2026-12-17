module

public import KalaiD5.Short.Basic
public import KalaiD5.Short.Budgets
public import KalaiD5.Short.AssemblyTwentyEdges
public import KalaiD5.Short.EulerFive
public import KalaiD5.Short.RidgeCount
public import KalaiD5.Short.RidgeExcess
public import KalaiD5.Short.ProductLinksBudget
public import KalaiD5.Counting.Antipodes

@[expose] public section

/-!
# Twenty facets at twenty vertices

Blueprint node `lem:twenty-f4`; manuscript `kalai_d5_reduced.tex` L356–L358.

Hypotheses (H): `E` is a real vector space with `finrank ℝ E = 5`, `P ⊆ E` is a full-dimensional
polytope centred at `0`, not Hanner, with `s(P) ≤ 243`; (T20): `P` has `20` vertices and at least
`20` facets. Write `f[P, k]` for the number of faces of rank `k` (so `f₀ = f[P, 1]`, `f₁ = f[P, 2]`,
`f₃ = f[P, 4]`, `f₄ = f[P, 5]`), `fl[P, 1, 5] = f₀₄` for the flag count, `U`, `G` for the sums of
`pairCharge`, `pairLift toricG2` over the antipodal facet pairs of `P`, `U°`, `G°` for the same sums
over those of `polar P`, and `T = f₁ + f₃ - 3 (f₀ + f₄) + 6`.

* `CentralAt.twenty_f4_bounds` (clauses (a)–(c)): `T ≤ 6`, `U ≤ 6`, `G ≤ U ≤ 2 U°`,
  `10 f₄ + f₀₄ ≤ 6 f₃`, `14 f₄ + 72 ≤ 10 f₄ + f₀₄`, and `f₄ = 20`;
* `CentralAt.twenty_f4_polar_bounds` (clause (d)): `polar P` has `20` vertices and `20` facets,
  `U° ≤ 6`, `G° ≤ U° ≤ 2 U`, and `352 ≤ 6 f₁`;
* `CentralAt.twenty_f4` (clause (e)): `f₄ = 20`, `f₁ = f₃ = 60`, `N = 40`, `T = 6`, `f₂ = 82`.

Here `f₂` is `f[P, 3]`. All inequalities are in `ℤ`; no new definitions.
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

/-- **Twenty facets, clauses (a)–(c) of `lem:twenty-f4`.** Under (H) and (T20):
`T ≤ 6`, `U ≤ 6`, `G ≤ U ≤ 2U°`, `10 f₄ + f₀₄ ≤ 6 f₃`, `14 f₄ + 72 ≤ 10 f₄ + f₀₄`, and `f₄ = 20`.

`N = 20 + f₄ ≥ 40` gives `U ≤ T ≤ 126 - 3N ≤ 6` (`budgets`, `twenty_edges`); `G ≤ U` is
`finsum_pairLift_toricG2_le_finsum_pairCharge_of_ncard_eq_twenty` (`U ≤ 7`); `U ≤ 2U°` is
`finsum_pairCharge_le_two_mul_polar`; the doubled ridge count `4U° = 6f₃ - f₀₄ - 10f₄ + 2G` gives
`6f₃ - 10f₄ - f₀₄ = 2(2U° - G) ≥ 0`; `f₀₄ ≥ 4N - 8 = 4f₄ + 72`; finally `f₃ ≤ 62`
(`twenty_edges`) gives `f₄ ≤ 21`, and `f₄` is even and `≥ 20`. -/
theorem twenty_f4_bounds (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (h20 : (extremePoints ℝ P).ncard = 20) (h20' : 20 ≤ f[P, 5]) :
    (f[P, 2] : ℤ) + f[P, 4] - 3 * ((f[P, 1] : ℤ) + f[P, 5]) + 6 ≤ 6 ∧
      ∑ᶠ π : AntipodalPairs P 5, pairCharge π ≤ 6 ∧
      ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π ≤
        ∑ᶠ π : AntipodalPairs P 5, pairCharge π ∧
      ∑ᶠ π : AntipodalPairs P 5, pairCharge π ≤
        2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π ∧
      10 * (f[P, 5] : ℤ) + (fl[P, 1, 5] : ℤ) ≤ 6 * f[P, 4] ∧
      14 * (f[P, 5] : ℤ) + 72 ≤ 10 * (f[P, 5] : ℤ) + (fl[P, 1, 5] : ℤ) ∧
      f[P, 5] = 20 := by
  have hdim := hfull.finrank_vectorSpan_eq_five h5
  have hE : f[P, 2] + f[P, 4] ≤ 120 := by
    exact_mod_cast (hP.faceCount_le_243_iff hdim).1 h243
  obtain ⟨hN, -, -, -, -, -, h62⟩ := hc.twenty_edges hP hfull h5 hE h20 h20'
  obtain ⟨hf04, hUT, hT, -⟩ := hc.budgets hP hfull h5 hE
  have hv : f[P, 1] = 20 := by rw [hP.natCard_rank_eq_one, h20]
  have hU2 := hc.finsum_pairCharge_le_two_mul_polar hP hfull h5
  have hR := hc.four_mul_finsum_pairCharge_polar_eq hP hfull h5
  obtain ⟨k, hk⟩ := hc.even_natCard_rank (k := 5) (by norm_num) (by rw [hdim])
  have hGU := hc.finsum_pairLift_toricG2_le_finsum_pairCharge_of_ncard_eq_twenty hP hfull h5 hnH
    h243 h20 (by
      have : ((f[P, 1] : ℤ) + f[P, 5]) ≥ 40 := hN
      linarith)
  generalize ∑ᶠ π : AntipodalPairs P 5, pairCharge π = U at *
  generalize ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π = U' at *
  generalize ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π = G at *
  generalize f[P, 1] = a at *
  generalize f[P, 2] = b at *
  generalize f[P, 4] = c at *
  generalize f[P, 5] = d at *
  generalize fl[P, 1, 5] = e at *
  subst hv
  refine ⟨?_, ?_, hGU, hU2, ?_, ?_, ?_⟩ <;> omega

/-- **Twenty facets, clause (d) of `lem:twenty-f4`.** Under (H) and (T20), `polar P` has `20`
vertices and `20` facets, `U° ≤ 6`, `G° ≤ U° ≤ 2U`, and `352 ≤ 6 f₁`.

The vertices of `polar P` number `f₄ = 20` (`natCard_rank_polar_eq`, `natCard_rank_eq_one`,
`twenty_f4_bounds`), its facets number `f₀ = 20`. `U° ≤ T ≤ 6` is
`finsum_pairCharge_polar_le_budget`; `G° ≤ U°` is the same lemma as for `P`, applied to `polar P`,
which satisfies (H) (`polar_standing`, `not_hanner_polar`, `faceCount_polar_eq`); `U° ≤ 2U` is
`finsum_pairCharge_polar_le_two_mul`; the dual ridge count `4U = 6f₁ - f₀₄ - 10f₀ + 2G°`
together with `f₀₄ ≥ 152` gives `6f₁ ≥ 200 + 152`. -/
theorem twenty_f4_polar_bounds (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (h20 : (extremePoints ℝ P).ncard = 20) (h20' : 20 ≤ f[P, 5]) :
    (extremePoints ℝ (polar P)).ncard = 20 ∧ f[polar P, 5] = 20 ∧
      ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π ≤ 6 ∧
      ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π ≤
        ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π ∧
      ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π ≤
        2 * ∑ᶠ π : AntipodalPairs P 5, pairCharge π ∧
      352 ≤ 6 * (f[P, 2] : ℤ) := by
  obtain ⟨hT, -, -, -, -, -, h4⟩ := hc.twenty_f4_bounds hP hfull h5 hnH h243 h20 h20'
  obtain ⟨hQ, hfullQ, hcQ, h5Q⟩ := hc.polar_standing hP hfull h5
  have hnHQ := hc.not_hanner_polar hP hfull h5 hnH
  have h243Q : faceCount (polar P) ≤ 243 := by rw [hc.faceCount_polar_eq hP hfull h5]; exact h243
  have hdim := hfull.finrank_vectorSpan_eq_five h5
  have hE : f[P, 2] + f[P, 4] ≤ 120 := by
    exact_mod_cast (hP.faceCount_le_243_iff hdim).1 h243
  have hvQ : (extremePoints ℝ (polar P)).ncard = f[P, 5] := by
    rw [← hQ.natCard_rank_eq_one]
    exact hc.natCard_rank_polar_eq hP hfull h5 (j := 5) (k := 1) rfl
  have h20Q : (extremePoints ℝ (polar P)).ncard = 20 := by rw [hvQ, h4]
  have hfQ : f[polar P, 5] = 20 := by
    rw [hc.natCard_rank_polar_eq hP hfull h5 (j := 1) (k := 5) rfl, hP.natCard_rank_eq_one, h20]
  have hUT := hc.finsum_pairCharge_polar_le_budget hP hfull h5
  have hGU := hcQ.finsum_pairLift_toricG2_le_finsum_pairCharge_of_ncard_eq_twenty hQ hfullQ h5Q
    hnHQ h243Q h20Q (by
      have : ((f[P, 1] : ℤ) + f[P, 5]) = 40 := by
        rw [hP.natCard_rank_eq_one, h20, h4]; norm_num
      linarith)
  have hU2 := hc.finsum_pairCharge_polar_le_two_mul hP hfull h5
  have hR := hc.four_mul_finsum_pairCharge_eq hP hfull h5
  obtain ⟨-, -, -, h04, -, -, -⟩ := hc.twenty_edges hP hfull h5 hE h20 h20'
  have hv : f[P, 1] = 20 := by rw [hP.natCard_rank_eq_one, h20]
  refine ⟨h20Q, hfQ, ?_, hGU, hU2, ?_⟩
  all_goals
    generalize ∑ᶠ π : AntipodalPairs P 5, pairCharge π = U at *
    generalize ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π = U' at *
    generalize ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π = G' at *
    generalize f[P, 1] = a at *
    generalize f[P, 2] = b at *
    generalize f[P, 4] = c at *
    generalize f[P, 5] = d at *
    generalize fl[P, 1, 5] = e at *
    subst hv h4
    omega

/-- **Twenty facets, clause (e) of `lem:twenty-f4`.** Under (H) and (T20):
`f₄ = 20`, `f₁ = f₃ = 60`, `N = f₀ + f₄ = 40`, `T = 6` and `f₂ = 82`.

By `twenty_f4_bounds`, `6f₃ ≥ 14·20 + 72 = 352`, so `f₃ ≥ 59`; by `twenty_f4_polar_bounds`,
`6f₁ ≥ 352`; both are even (`even_natCard_rank`), so `≥ 60`, and `f₁ + f₃ ≤ 120`
forces equality. Then `T = 120 - 120 + 6 = 6` and `f₂ = E - N + 2 = 82` (`natCard_rank_three_eq`). -/
theorem twenty_f4 (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (h20 : (extremePoints ℝ P).ncard = 20) (h20' : 20 ≤ f[P, 5]) :
    f[P, 5] = 20 ∧ f[P, 2] = 60 ∧ f[P, 4] = 60 ∧ f[P, 1] + f[P, 5] = 40 ∧
      (f[P, 2] : ℤ) + f[P, 4] - 3 * ((f[P, 1] : ℤ) + f[P, 5]) + 6 = 6 ∧
      f[P, 3] = 82 := by
  obtain ⟨-, -, -, -, hb, hb', h4⟩ := hc.twenty_f4_bounds hP hfull h5 hnH h243 h20 h20'
  obtain ⟨-, -, -, -, -, h352⟩ := hc.twenty_f4_polar_bounds hP hfull h5 hnH h243 h20 h20'
  have hdim := hfull.finrank_vectorSpan_eq_five h5
  have hE : f[P, 2] + f[P, 4] ≤ 120 := by
    exact_mod_cast (hP.faceCount_le_243_iff hdim).1 h243
  obtain ⟨m, hm⟩ := hc.even_natCard_rank (k := 2) (by norm_num) (by rw [hdim]; norm_num)
  obtain ⟨n, hn⟩ := hc.even_natCard_rank (k := 4) (by norm_num) (by rw [hdim]; norm_num)
  have h3 := hP.natCard_rank_three_eq hdim
  have hv : f[P, 1] = 20 := by rw [hP.natCard_rank_eq_one, h20]
  have h2 : f[P, 2] = 60 ∧ f[P, 4] = 60 := by
    generalize f[P, 1] = a at *
    generalize f[P, 2] = b at *
    generalize f[P, 4] = c at *
    generalize f[P, 5] = d at *
    generalize fl[P, 1, 5] = e at *
    subst hv h4
    omega
  obtain ⟨h2, h4'⟩ := h2
  refine ⟨h4, h2, h4', by omega, ?_, ?_⟩
  · rw [hv, h4, h2, h4']; norm_num
  · have h3' : (f[P, 3] : ℤ) = 82 := by
      rw [h3, hv, h4, h2, h4']; norm_num
    exact_mod_cast h3'

end CentralAt

end KalaiD5
