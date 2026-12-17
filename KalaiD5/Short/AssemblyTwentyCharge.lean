module

public import KalaiD5.Short.Basic
public import KalaiD5.Short.AntipodalStress
public import KalaiD5.Short.Balance
public import KalaiD5.Short.GlobalCount
public import KalaiD5.Short.RidgeCount
public import KalaiD5.Short.ProductLinks
public import KalaiD5.Short.ProductLinksBudget
public import KalaiD5.Short.TwentyFacets
public import KalaiD5.Short.AssemblyTwentyF4

@[expose] public section

/-!
# The charge at twenty vertices, clauses (a)–(d)

Blueprint node `lem:twenty-U-zero`; manuscript `kalai_d5_reduced.tex` L358–L366.

Hypotheses (H): `E` is a real vector space with `finrank ℝ E = 5`, `P ⊆ E` is a full-dimensional
polytope centred at `0`, not Hanner, with `s(P) ≤ 243`; (T20): `P` has `20` vertices and at least
`20` facets. `U`, `G` (`U°`, `G°`) are the sums of `pairCharge`, `pairLift toricG2` over the
antipodal facet pairs of `P` (of `polar P`); `a` (`a°`) is the dimension of the negative stress space
of the two-skeleton of an antipodal apex choice of `P` (of `polar P`). All arithmetic is in `ℤ`.

* `CentralAt.finsum_pairLift_toricG2_nonneg_of_five`: `0 ≤ G` and `0 ≤ G°`;
* `CentralAt.finrank_negStressSpace_eq_of_ncard_eq_twenty` and `_polar_`: clause (a),
  `a = G + 2 - U°` and `a° = G° + 2 - U`;
* `CentralAt.finsum_pairLift_toricG2_sub_polar_eq_of_ncard_eq_twenty`: `G - G° = 2 (U° - U)`;
* `CentralAt.finsum_pairCharge_polar_eq_of_ncard_eq_twenty`: clause (b), `U° = U`;
* `CentralAt.finsum_pairCharge_le_four_of_ncard_eq_twenty`: clause (c), `U ≤ 4` and `U° ≤ 4`;
* `CentralAt.not_combEquiv_typeD_of_ncard_eq_twenty` and
  `CentralAt.simple_facet_spec_of_ncard_eq_twenty`: clause (d).

Clause (e) is in `KalaiD5/Short/AssemblyTwentyPrisms.lean`. No new definitions.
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

/-- `G ≥ 0` and `G° ≥ 0`: the toric `g₂` of a facet of a five-polytope is nonnegative
(`PolytopeSet.toricG2_nonneg`, the facet having dimension `4`), hence so are the sums over the
antipodal facet pairs of `P` and of `polar P` (`polar_standing`). -/
theorem finsum_pairLift_toricG2_nonneg_of_five (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    0 ≤ ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π ∧
      0 ≤ ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π := by
  have key : ∀ {F : Type _} [AddCommGroup F] [Module ℝ F] {X : Set F}, PolytopeSet X →
      0 ≤ ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π := fun {F _ _ X} hX ↦
    finsum_nonneg fun π ↦ by
      induction π using Quotient.inductionOn with
      | h G =>
        rw [pairLift_mk]
        exact (G.1.isFaceOf.polytopeSet hX).toricG2_nonneg
          (le_trans (by norm_num) (G.1.finrank_vectorSpan_of_rank_eq_add_one (k := 4) G.2).ge)
  exact ⟨key hP, key (hc.polar_standing hP hfull h5).1⟩

/-- **`lem:twenty-U-zero` (a), at `P`.** Under (H) and (T20), for an antipodal apex choice `α`,
`a = G + 2 - U°`.

Balance (iv) gives `4a - 2G = f₀₄ - 4N + 8`, the ridge count `4U° = 6f₃ - f₀₄ - 10f₄ + 2G`, and
`twenty_f4` gives `f₄ = 20`, `f₃ = 60`, `N = 40`. -/
theorem finrank_negStressSpace_eq_of_ncard_eq_twenty (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (h20 : (extremePoints ℝ P).ncard = 20) (h20' : 20 ≤ f[P, 5]) {α : ApexChoice P}
    (hα : α.IsAntipodal) :
    (finrank ℝ (negStressSpace (twoSkeleton P α)) : ℤ) =
      ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π + 2 -
        ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π := by
  obtain ⟨h4, h2, h4', hN, -, -⟩ := hc.twenty_f4 hP hfull h5 hnH h243 h20 h20'
  have hb := hc.four_mul_finrank_negStressSpace_sub_eq hP hfull h5 hα
  have hR := hc.four_mul_finsum_pairCharge_polar_eq hP hfull h5
  have hN' : ((f[P, 1] : ℤ) + f[P, 5]) = 40 := by exact_mod_cast hN
  rw [h4'] at hR
  rw [hN'] at hb
  rw [h4] at hR
  generalize (finrank ℝ (negStressSpace (twoSkeleton P α)) : ℤ) = a at *
  generalize ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π = G at *
  generalize ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π = U' at *
  generalize (fl[P, 1, 5] : ℤ) = e at *
  push_cast at hR
  omega

/-- **`lem:twenty-U-zero` (a), at `polar P`.** Under (H) and (T20), for an antipodal apex choice `β`
of `polar P`, `a° = G° + 2 - U`.

Balance (iv), polar form, gives `4a° - 2G° = f₀₄ - 4N + 8`; the dual ridge count is
`4U = 6f₁ - f₀₄ - 10f₀ + 2G°`, with `f₁ = 60`, `f₀ = 20`. -/
theorem finrank_negStressSpace_polar_eq_of_ncard_eq_twenty (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) (h20 : (extremePoints ℝ P).ncard = 20) (h20' : 20 ≤ f[P, 5])
    {β : ApexChoice (polar P)} (hβ : β.IsAntipodal) :
    (finrank ℝ (negStressSpace (twoSkeleton (polar P) β)) : ℤ) =
      ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π + 2 -
        ∑ᶠ π : AntipodalPairs P 5, pairCharge π := by
  obtain ⟨h4, h2, h4', hN, -, -⟩ := hc.twenty_f4 hP hfull h5 hnH h243 h20 h20'
  have hb := hc.four_mul_finrank_negStressSpace_polar_sub_eq hP hfull h5 hβ
  have hR := hc.four_mul_finsum_pairCharge_eq hP hfull h5
  have hv : f[P, 1] = 20 := by rw [hP.natCard_rank_eq_one, h20]
  have hN' : ((f[P, 1] : ℤ) + f[P, 5]) = 40 := by exact_mod_cast hN
  rw [hN'] at hb
  rw [h2, hv] at hR
  generalize (finrank ℝ (negStressSpace (twoSkeleton (polar P) β)) : ℤ) = a at *
  generalize ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π = G' at *
  generalize ∑ᶠ π : AntipodalPairs P 5, pairCharge π = U at *
  generalize (fl[P, 1, 5] : ℤ) = e at *
  push_cast at hR
  omega

/-- **`lem:twenty-U-zero` (a), the difference.** Under (H) and (T20), `G - G° = 2 (U° - U)`:
subtract the two ridge counts `4U° = 6f₃ - f₀₄ - 10f₄ + 2G` and `4U = 6f₁ - f₀₄ - 10f₀ + 2G°`,
with `f₁ = f₃ = 60` and `f₀ = f₄ = 20`. -/
theorem finsum_pairLift_toricG2_sub_polar_eq_of_ncard_eq_twenty (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) (h20 : (extremePoints ℝ P).ncard = 20) (h20' : 20 ≤ f[P, 5]) :
    ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π -
        ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π =
      2 * (∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π -
        ∑ᶠ π : AntipodalPairs P 5, pairCharge π) := by
  obtain ⟨h4, h2, h4', hN, -, -⟩ := hc.twenty_f4 hP hfull h5 hnH h243 h20 h20'
  have hR' := hc.four_mul_finsum_pairCharge_polar_eq hP hfull h5
  have hR := hc.four_mul_finsum_pairCharge_eq hP hfull h5
  have hv : f[P, 1] = 20 := by rw [hP.natCard_rank_eq_one, h20]
  rw [h4', h4] at hR'
  rw [h2, hv] at hR
  generalize ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π = G at *
  generalize ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π = G' at *
  generalize ∑ᶠ π : AntipodalPairs P 5, pairCharge π = U at *
  generalize ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π = U' at *
  generalize (Nat.card {p : Face P × Face P // p.1.rank = 1 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2} : ℤ) = e
    at *
  push_cast at hR hR'
  omega

/-- **`lem:twenty-U-zero` (b).** Under (H) and (T20), `U° = U`.

If `U° > U`, then `G = G° + 2 (U° - U) ≥ 2`, so `a ≥ 2` (`min_two_le_finrank_negStressSpace`),
while `a = G + 2 - U° ≤ 2 + U - U° ≤ 1` (`G ≤ U`): a contradiction. If `U > U°`, the same argument
at `polar P` with `a°`, `G° ≤ U°`. -/
theorem finsum_pairCharge_polar_eq_of_ncard_eq_twenty (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (h20 : (extremePoints ℝ P).ncard = 20) (h20' : 20 ≤ f[P, 5]) :
    ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π = ∑ᶠ π : AntipodalPairs P 5, pairCharge π := by
  have hdim := hfull.finrank_vectorSpan_eq_five h5
  obtain ⟨hQ, hfullQ, hcQ, h5Q⟩ := hc.polar_standing hP hfull h5
  have hdimQ := hfullQ.finrank_vectorSpan_eq_five h5Q
  obtain ⟨α, hα⟩ := ApexChoice.exists_isAntipodal hP hc (by rw [hdim]; norm_num)
  obtain ⟨β, hβ⟩ := ApexChoice.exists_isAntipodal hQ hcQ (by rw [hdimQ]; norm_num)
  obtain ⟨hG0, hG0'⟩ := hc.finsum_pairLift_toricG2_nonneg_of_five hP hfull h5
  obtain ⟨-, -, hGU, -, -, -, -⟩ := hc.twenty_f4_bounds hP hfull h5 hnH h243 h20 h20'
  obtain ⟨-, -, -, hGU', -, -⟩ := hc.twenty_f4_polar_bounds hP hfull h5 hnH h243 h20 h20'
  have ha := hc.finrank_negStressSpace_eq_of_ncard_eq_twenty hP hfull h5 hnH h243 h20 h20' hα
  have hb := hc.finrank_negStressSpace_polar_eq_of_ncard_eq_twenty hP hfull h5 hnH h243 h20 h20' hβ
  have hd := hc.finsum_pairLift_toricG2_sub_polar_eq_of_ncard_eq_twenty hP hfull h5 hnH h243 h20
    h20'
  have hm := hc.min_two_le_finrank_negStressSpace hP hfull h5 hα
  have hm' := hc.min_two_le_finrank_negStressSpace_polar hP hfull h5 hβ
  generalize (finrank ℝ (negStressSpace (twoSkeleton P α)) : ℤ) = a at *
  generalize (finrank ℝ (negStressSpace (twoSkeleton (polar P) β)) : ℤ) = a' at *
  generalize ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π = G at *
  generalize ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π = G' at *
  generalize ∑ᶠ π : AntipodalPairs P 5, pairCharge π = U at *
  generalize ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π = U' at *
  rcases lt_trichotomy U' U with h | h | h
  · exfalso
    rw [min_def] at hm'
    split_ifs at hm' <;> omega
  · exact h
  · exfalso
    rw [min_def] at hm
    split_ifs at hm <;> omega

/-- **`lem:twenty-U-zero` (c).** Under (H) and (T20), `U ≤ 4` and `U° ≤ 4`: global count (iv)
`V = 3T - 2 (U + U°)` with `V ≥ 0` (`finsum_polygonDefect_nonneg` at the core point `0`), `T = 6`
(`twenty_f4`) and `U° = U` (clause (b)). -/
theorem finsum_pairCharge_le_four_of_ncard_eq_twenty (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (h20 : (extremePoints ℝ P).ncard = 20) (h20' : 20 ≤ f[P, 5]) :
    ∑ᶠ π : AntipodalPairs P 5, pairCharge π ≤ 4 ∧
      ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π ≤ 4 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hV := hc.polygonDefect_eq hP hfull h5
  have hV0 := hP.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hP hfull)
  obtain ⟨-, -, -, -, hT, -⟩ := hc.twenty_f4 hP hfull h5 hnH h243 h20 h20'
  have hUU := hc.finsum_pairCharge_polar_eq_of_ncard_eq_twenty hP hfull h5 hnH h243 h20 h20'
  rw [hT] at hV
  generalize ∑ᶠ π : AntipodalPairs P 5, pairCharge π = U at *
  generalize ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π = U' at *
  constructor <;> linarith

/-- **`lem:twenty-U-zero` (d), first part.** Under (H) and (T20), no facet of `P` is
combinatorially a triangle product `Δ₂ × Δ₂`.

Otherwise `exists_six_nonsimple_pairs_of_typeD` gives six distinct antipodal facet pairs with
`pairCharge ≥ 1`; all other pairs have `pairCharge ≥ 0` (`pairCharge_nonneg_of_five`), so `U ≥ 6`,
against `U ≤ 4` (clause (c)). -/
theorem not_combEquiv_typeD_of_ncard_eq_twenty (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (h20 : (extremePoints ℝ P).ncard = 20) (h20' : 20 ≤ f[P, 5]) :
    ∀ F : Face P, F.rank = 5 → ¬ CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2) := by
  intro F hF hD
  classical
  have := hP.finite_face
  have : Finite (AntipodalPairs P 5) := Quotient.finite _
  have : Fintype (AntipodalPairs P 5) := Fintype.ofFinite _
  obtain ⟨π, hπinj, hπ1⟩ := hc.exists_six_nonsimple_pairs_of_typeD hP hfull h5 h20 hF hD
  have hU4 := (hc.finsum_pairCharge_le_four_of_ncard_eq_twenty hP hfull h5 hnH h243 h20 h20').1
  have hpos := pairCharge_nonneg_of_five hP hfull h5
  rw [finsum_eq_sum_of_fintype] at hU4
  set A : Finset (AntipodalPairs P 5) := Finset.univ.image π with hA
  have hAcard : A.card = 6 := by
    rw [hA, Finset.card_image_of_injective _ hπinj]
    simp
  have h1 : ∑ x ∈ A, pairCharge x ≤ ∑ x : AntipodalPairs P 5, pairCharge x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ hpos x
  have h2 : ∑ x ∈ A, (1 : ℤ) ≤ ∑ x ∈ A, pairCharge x :=
    Finset.sum_le_sum fun x hx ↦ by
      obtain ⟨t, rfl⟩ := Finset.mem_image.1 hx |>.imp fun t ht ↦ ht.2
      exact hπ1 t
  rw [Finset.sum_const, hAcard] at h2
  simp at h2
  omega

/-- **`lem:twenty-U-zero` (d), second part.** Under (H) and (T20), a simple facet `F` of `P`
(`charge F = 0`) has `toricG2 F = 0` and is combinatorially a simplex `Δ₄` or a tetrahedral prism
`Δ₃ × Δ₁`.

`PolytopeSet.combEquiv_of_charge_eq_zero` applies since `F` has dimension `4` and at most `10`
vertices (`facet_standing_of_ncard_le_twenty`); the triangle product is excluded by
`not_combEquiv_typeD_of_ncard_eq_twenty`. For `g = 0`: `g ≥ 0` by `PolytopeSet.toricG2_nonneg`, and
`g > 0` would make `F` a triangle product (clause 2 of
`toricG2_sub_charge_spec_of_ncard_le_twenty`). -/
theorem simple_facet_spec_of_ncard_eq_twenty (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (h20 : (extremePoints ℝ P).ncard = 20) (h20' : 20 ≤ f[P, 5]) {F : Face P} (hF : F.rank = 5)
    (hu : charge (F : Set E) = 0) :
    toricG2 (F : Set E) = 0 ∧
      (CombEquiv (F : Set E) (simplexModel 4) ∨
        CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) := by
  have hnD := hc.not_combEquiv_typeD_of_ncard_eq_twenty hP hfull h5 hnH h243 h20 h20' F hF
  obtain ⟨hFP, h4, -, h10⟩ := hc.facet_standing_of_ncard_le_twenty hP hfull h5 h20.le hF
  refine ⟨?_, ?_⟩
  · have hg0 := hFP.toricG2_nonneg (by omega)
    obtain ⟨-, hD, -, -⟩ := hc.toricG2_sub_charge_spec_of_ncard_le_twenty hP hfull h5 hnH h243
      h20.le hF
    by_contra hne
    exact hnD (hD hu (lt_of_le_of_ne hg0 (Ne.symm hne)))
  · rcases hFP.combEquiv_of_charge_eq_zero h4 hu h10 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hnD

end CentralAt

end KalaiD5
