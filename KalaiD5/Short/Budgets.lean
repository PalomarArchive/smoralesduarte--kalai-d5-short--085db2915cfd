module

public import KalaiD5.Short.Basic
public import KalaiD5.Short.AntipodalStress
public import KalaiD5.Short.Balance
public import KalaiD5.Short.GlobalCount
public import KalaiD5.Short.RidgeExcess

@[expose] public section

/-!
# The budgets

Blueprint node `eq:budgets`; manuscript `kalai_d5_reduced.tex` L134–L140.

For a centred centrally symmetric full-dimensional five-polytope `P` (hypotheses (P): `PolytopeSet P`,
`FullDim P`, `CentralAt 0 P`, `finrank ℝ E = 5`), write, all in `ℤ`, `f₀₄ = fl[P, 1, 5]`,
`N = f₀ + f₄ = f[P, 1] + f[P, 5]`, `E = f₁ + f₃ = f[P, 2] + f[P, 4]`, `T = E - 3N + 6`, `U`, `U°` for
the sums of `pairCharge` over the antipodal facet pairs of `P` and of `polar P`, and `G`, `G°` for
the sums of `pairLift toricG2` over those pairs.

* `CentralAt.five_le_finsum_pairLift_toricG2_of_lt` and `_polar_of_lt`: if `f₀₄ < 4N - 8`, then
  `G ≥ 5` and `G° ≥ 5` (the manuscript's "`G > 2a ≥ 2 min(2, G)`, hence `G ≥ 5`");
* `CentralAt.four_mul_sub_eight_le_flag_vertex_facet_of_stress`: `f₀₄ ≥ 4N - 8` (1);
* `CentralAt.finsum_pairCharge_le_budget`, `CentralAt.finsum_pairCharge_polar_le_budget`:
  `U ≤ T`, `U° ≤ T` (2);
* `CentralAt.charge_sub_toricG2_add_polar_le`: `(2U - G) + (2U° - G°) ≤ 3T - 10` (4);
* `CentralAt.budgets`: the lemma's display, under `E ≤ 120` (which gives (3), `T ≤ 126 - 3N`).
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

/-- `G ≥ 0`: the toric `g₂` of a facet of a five-polytope is nonnegative
(`PolytopeSet.toricG2_nonneg`, the facet having dimension `4 ≥ 3`), hence so is its sum over the
antipodal facet pairs. -/
private theorem finsum_pairLift_toricG2_nonneg {F : Type*} [AddCommGroup F] [Module ℝ F]
    {X : Set F} (hX : PolytopeSet X) :
    0 ≤ ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π :=
  finsum_nonneg fun π ↦ by
    induction π using Quotient.inductionOn with
    | h G =>
      rw [pairLift_mk]
      exact (G.1.isFaceOf.polytopeSet hX).toricG2_nonneg
        (le_trans (by norm_num) (G.1.finrank_vectorSpan_of_rank_eq_add_one (k := 4) G.2).ge)

namespace CentralAt

/-- **Budgets, step (1) at `P`**: if `f₀₄ < 4N - 8`, then `G ≥ 5`. For an antipodal apex choice
`α` with `a = dim S⁻(Γ_α(P))`, balance (iv) gives `4a - 2G = f₀₄ - 4N + 8 ≤ -1`, and
`min 2 G ≤ a` (antipodal stresses (c)); with `G ≥ 0`, the case `G ≤ 1` is impossible and `G ≥ 2`
gives `a ≥ 2`, so `2G ≥ 9`. -/
theorem five_le_finsum_pairLift_toricG2_of_lt (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hlt : (fl[P, 1, 5] : ℤ) < 4 * ((f[P, 1] : ℤ) + f[P, 5]) - 8) :
    5 ≤ ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π := by
  obtain ⟨α, hα⟩ := ApexChoice.exists_isAntipodal hP hc
    (by rw [hfull.finrank_vectorSpan_eq_five h5]; norm_num)
  have hb := hc.four_mul_finrank_negStressSpace_sub_eq hP hfull h5 hα
  have hm := hc.min_two_le_finrank_negStressSpace hP hfull h5 hα
  have hG := finsum_pairLift_toricG2_nonneg hP
  rcases le_or_gt (∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π) 1 with h | h
  · rw [min_eq_right (by omega)] at hm
    omega
  · rw [min_eq_left (by omega)] at hm
    omega

/-- **Budgets, step (1) at `polar P`**: if `f₀₄ < 4N - 8` (for `P`), then `G° ≥ 5`. The same
argument with an antipodal apex choice of `polar P`, the polar form of balance (iv) (stated with
`P`'s `f₀₄` and `N`) and antipodal stresses (c) for `polar P`. -/
theorem five_le_finsum_pairLift_toricG2_polar_of_lt (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hlt : (fl[P, 1, 5] : ℤ) < 4 * ((f[P, 1] : ℤ) + f[P, 5]) - 8) :
    5 ≤ ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π := by
  obtain ⟨hQ, hfullQ, hcQ, h5Q⟩ := hc.polar_standing hP hfull h5
  obtain ⟨β, hβ⟩ := ApexChoice.exists_isAntipodal hQ hcQ
    (by rw [hfullQ.finrank_vectorSpan_eq_five h5Q]; norm_num)
  have hb := hc.four_mul_finrank_negStressSpace_polar_sub_eq hP hfull h5 hβ
  have hm := hc.min_two_le_finrank_negStressSpace_polar hP hfull h5 hβ
  have hG := finsum_pairLift_toricG2_nonneg hQ
  rcases le_or_gt (∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π) 1
    with h | h
  · rw [min_eq_right (by omega)] at hm
    omega
  · rw [min_eq_left (by omega)] at hm
    omega

/-- **Budgets (1)**: `f₀₄ ≥ 4N - 8`, by the manuscript's route (L134–L135): otherwise `G ≥ 5` and
`G° ≥ 5`, and global count (iii) with `V ≥ 0` gives `0 ≤ 2V = 2f₀₄ - 8N + 36 - 2G - 2G° ≤ -2`.

The library's `CentralAt.four_mul_sub_eight_le_natCard_flag_vertex_facet` states the same inequality,
proved by a different route (the coupling identity and `T ≥ 10`); it is not used here. -/
theorem four_mul_sub_eight_le_flag_vertex_facet_of_stress (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    4 * ((f[P, 1] : ℤ) + f[P, 5]) - 8 ≤ (fl[P, 1, 5] : ℤ) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  by_contra hlt
  push Not at hlt
  have hG := hc.five_le_finsum_pairLift_toricG2_of_lt hP hfull h5 hlt
  have hG' := hc.five_le_finsum_pairLift_toricG2_polar_of_lt hP hfull h5 hlt
  have hV := hc.two_mul_polygonDefect_eq hP hfull h5
  have hV0 := hP.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hP hfull)
  linarith

/-- **Budgets (2)**: `U ≤ T`, with `T = f₁ + f₃ - 3N + 6`. From global count (iv),
`0 ≤ V = 3T - 2(U + U°)`, and `U ≤ 2U°` (ridge excess (c)): `3U ≤ 2U + 2U° ≤ 3T`. -/
theorem finsum_pairCharge_le_budget (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    ∑ᶠ π : AntipodalPairs P 5, pairCharge π ≤
      (f[P, 2] : ℤ) + f[P, 4] - 3 * ((f[P, 1] : ℤ) + f[P, 5]) + 6 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hV := hc.polygonDefect_eq hP hfull h5
  have hV0 := hP.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hP hfull)
  have hU := hc.finsum_pairCharge_le_two_mul_polar hP hfull h5
  linarith

/-- **Budgets (2), polar form**: `U° ≤ T`. From global count (iv) and `U° ≤ 2U`
(ridge excess (b)). -/
theorem finsum_pairCharge_polar_le_budget (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π ≤
      (f[P, 2] : ℤ) + f[P, 4] - 3 * ((f[P, 1] : ℤ) + f[P, 5]) + 6 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hV := hc.polygonDefect_eq hP hfull h5
  have hV0 := hP.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hP hfull)
  have hU := hc.finsum_pairCharge_polar_le_two_mul hP hfull h5
  linarith

/-- **Budgets (4)**: `(2U - G) + (2U° - G°) ≤ 3T - 10`. Global count (iii) and (iv) give
`(2U - G) + (2U° - G°) = 3T - f₀₄ + 4N - 18`, and (1) bounds this by `3T - 10`. No hypothesis on
`E` is needed. -/
theorem charge_sub_toricG2_add_polar_le (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    (2 * ∑ᶠ π : AntipodalPairs P 5, pairCharge π -
        ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π) +
      (2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π -
        ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π) ≤
      3 * ((f[P, 2] : ℤ) + f[P, 4] - 3 * ((f[P, 1] : ℤ) + f[P, 5]) + 6) - 10 := by
  have h1 := hc.four_mul_sub_eight_le_flag_vertex_facet_of_stress hP hfull h5
  have hV2 := hc.two_mul_polygonDefect_eq hP hfull h5
  have hV := hc.polygonDefect_eq hP hfull h5
  linarith

/-- **Budgets** (the lemma's display): if `E = f₁ + f₃ ≤ 120`, then `f₀₄ ≥ 4N - 8`,
`U ≤ T ≤ 126 - 3N` and `(2U - G) + (2U° - G°) ≤ 3T - 10`, with `T = f₁ + f₃ - 3N + 6`. Only
`T ≤ 126 - 3N` uses `E ≤ 120`. -/
theorem budgets (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hE : f[P, 2] + f[P, 4] ≤ 120) :
    4 * ((f[P, 1] : ℤ) + f[P, 5]) - 8 ≤ (fl[P, 1, 5] : ℤ) ∧
      ∑ᶠ π : AntipodalPairs P 5, pairCharge π ≤
        (f[P, 2] : ℤ) + f[P, 4] - 3 * ((f[P, 1] : ℤ) + f[P, 5]) + 6 ∧
      (f[P, 2] : ℤ) + f[P, 4] - 3 * ((f[P, 1] : ℤ) + f[P, 5]) + 6 ≤
        126 - 3 * ((f[P, 1] : ℤ) + f[P, 5]) ∧
      (2 * ∑ᶠ π : AntipodalPairs P 5, pairCharge π -
          ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π) +
        (2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π -
          ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π) ≤
        3 * ((f[P, 2] : ℤ) + f[P, 4] - 3 * ((f[P, 1] : ℤ) + f[P, 5]) + 6) - 10 := by
  refine ⟨hc.four_mul_sub_eight_le_flag_vertex_facet_of_stress hP hfull h5,
    hc.finsum_pairCharge_le_budget hP hfull h5, ?_,
    hc.charge_sub_toricG2_add_polar_le hP hfull h5⟩
  have hE' : ((f[P, 2] + f[P, 4] : ℕ) : ℤ) ≤ 120 := by exact_mod_cast hE
  push_cast at hE'
  linarith

end CentralAt

end KalaiD5
