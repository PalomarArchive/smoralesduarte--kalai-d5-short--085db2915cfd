module

public import KalaiD5.Short.SmallSixteenFaces
public import KalaiD5.Short.SmallFourteen

@[expose] public section

/-!
# Sixteen vertices are impossible

Blueprint node `lem:small-sixteen`, clauses (d)–(g) and the consequence; manuscript
`kalai_d5_reduced.tex` L217–L221.

Standing hypotheses (H): `E` is a real vector space with `finrank ℝ E = 5`, `P ⊆ E` is a
full-dimensional polytope centred at `0`, not Hanner, with `s(P) ≤ 243`; moreover `P` has `16`
vertices (`hv`). Write `f₀ = f[P, 1]`, `f₁ = f[P, 2]`, `f₃ = f[P, 4]`, `f₄ = f[P, 5]`,
`f₀₄ = fl[P, 1, 5]`, `D = twoFaceExcess`, `U` and `G` the sums of `pairCharge` and
`pairLift toricG2` over the antipodal facet pairs of `P`.

* `CentralAt.ncard_extremePoints_le_natCard_facets_of_ncard_eq_sixteen` (d): every facet `F` has
  `f₀(F) ≤ f₃(F)`, and `f₀₄ ≤ 2 f₃`;
* `CentralAt.three_mul_twoFaceExcess_le_of_ncard_eq_sixteen` (e): `3 D(P) ≤ 2 f₄`;
* `CentralAt.natCard_facets_le_sixteen_of_ncard_eq_sixteen` (f): `294 + 4 f₄ ≤ 3 (f₁ + f₃)` and
  `f₄ ≤ 16`;
* `CentralAt.natCard_facets_eq_sixteen_of_ncard_eq_sixteen` (g): `f₄ = 16` and `U ≥ 24`;
* `CentralAt.ncard_extremePoints_ne_sixteen`: `f₀ ≠ 16`, by applying (g) to `P` and to `polar P`
  and the budgets.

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

/-- `fl[P, i + 1, j + 1] = ∑_G f[G, i + 1]` over the faces `G` of rank `j + 1`, in `ℤ`. -/
private theorem cast_natCard_flag_eq_finsum (hP : PolytopeSet P) (i j : ℕ) :
    (fl[P, i + 1, j + 1] : ℤ) =
      ∑ᶠ G : {G : Face P // G.rank = j + 1}, (f[((G : Face P) : Set E), i + 1] : ℤ) := by
  have := hP.finite_face
  have := Fintype.ofFinite {G : Face P // G.rank = j + 1}
  rw [PolytopeSet.natCard_flag_pair_eq_finsum hP i j, Nat.cast_finsum]

namespace CentralAt

/-- **Lemma `lem:small-sixteen` (d).** Under (H) with `16` vertices, every facet `F` has at most as
many vertices as ridges, `f₀(F) ≤ f₃(F)`, and hence `f₀₄ ≤ 2 f₃`.

For a facet `F`, `D(F) = 3 (f₀(F) - 5) - 3 (f₃(F) - 5) + z(F)` with `z(F) ≥ 0` the flag defect
of a four-polytope, and `D(F) ≤ 2` by (c); so `3 (f₀(F) - f₃(F)) ≤ 2`. Summing over the facets,
`f₀₄ = ∑_F f₀(F) ≤ ∑_F f₃(F) = f₃₄ = 2 f₃`. -/
theorem ncard_extremePoints_le_natCard_facets_of_ncard_eq_sixteen (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 16) :
    (∀ F : Face P, F.rank = 5 →
      (extremePoints ℝ (F : Set E)).ncard ≤ Nat.card {K : Face (F : Set E) // K.rank = 4}) ∧
      (fl[P, 1, 5] : ℤ) ≤ 2 * f[P, 4] := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hD := hc.twoFaceExcess_facet_le_two_of_ncard_eq_sixteen hP hfull h5 hnH h243 hv
  have hF : ∀ F : Face P, F.rank = 5 →
      (extremePoints ℝ (F : Set E)).ncard ≤ Nat.card {K : Face (F : Set E) // K.rank = 4} := by
    intro F hF5
    have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
    have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
      F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF5
    have h1 := hFpoly.twoFaceExcess_eq_of_finrank_eq_four h4
    have h2 := hFpoly.flagDefect_nonneg h4
    have h3 := hD F hF5
    rw [vertexSurplus, facetSurplus] at h1
    generalize twoFaceExcess (F : Set E) = d at h1 h3
    generalize flagDefect (F : Set E) = z at h1 h2
    generalize (extremePoints ℝ (F : Set E)).ncard = a at h1 ⊢
    generalize Nat.card {K : Face (F : Set E) // K.rank = 4} = b at h1 ⊢
    omega
  refine ⟨hF, ?_⟩
  have := hP.finite_face
  have := Fintype.ofFinite {G : Face P // G.rank = 5}
  have h0 : (fl[P, 1, 5] : ℤ) =
      ∑ᶠ G : {G : Face P // G.rank = 5}, (f[((G : Face P) : Set E), 1] : ℤ) :=
    cast_natCard_flag_eq_finsum hP 0 4
  have h3 : (fl[P, 4, 5] : ℤ) =
      ∑ᶠ G : {G : Face P // G.rank = 5}, (f[((G : Face P) : Set E), 4] : ℤ) :=
    cast_natCard_flag_eq_finsum hP 3 4
  have hridge : (fl[P, 4, 5] : ℤ) = 2 * f[P, 4] := by
    exact_mod_cast hP.natCard_flag_ridge_facet (k := 3) (by rw [hfull.finrank_vectorSpan_eq_five h5])
  rw [h0, ← hridge, h3]
  simp only [finsum_eq_sum_of_fintype]
  refine Finset.sum_le_sum fun G _ ↦ ?_
  have hG : PolytopeSet ((G : Face P) : Set E) := G.1.isFaceOf.polytopeSet hP
  rw [hG.natCard_rank_eq_one]
  exact_mod_cast hF G.1 G.2

/-- **Lemma `lem:small-sixteen` (e).** Under (H) with `16` vertices, `3 D(P) ≤ 2 f₄`.

The sum of `D(F)` over the facets is `3 D(P) + V` (`PolytopeSet.finsum_twoFaceExcess_facets`) with
`V ≥ 0` the polygon defect (`finsum_polygonDefect_nonneg`, `0` being a core point), and each
`D(F) ≤ 2` by (c). -/
theorem three_mul_twoFaceExcess_le_of_ncard_eq_sixteen (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (hv : (extremePoints ℝ P).ncard = 16) :
    3 * twoFaceExcess P ≤ 2 * (f[P, 5] : ℤ) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hD := hc.twoFaceExcess_facet_le_two_of_ncard_eq_sixteen hP hfull h5 hnH h243 hv
  have := hP.finite_face
  have hsum := PolytopeSet.finsum_twoFaceExcess_facets hP
  have hV := hP.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hP hfull)
  have hle : ∑ᶠ F : {F : Face P // F.rank = 5}, twoFaceExcess ((F : Face P) : Set E) ≤
      ∑ᶠ _F : {F : Face P // F.rank = 5}, (2 : ℤ) :=
    finsum_le_finsum (Set.toFinite _) (Set.toFinite _) fun F ↦ hD F.1 F.2
  rw [hP.finsum_rank_const 5 2] at hle
  generalize ∑ᶠ F : {F : Face P // F.rank = 5}, twoFaceExcess ((F : Face P) : Set E) = s
    at hsum hle
  generalize (∑ᶠ C : {C : Face P // C.rank = 3},
    (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
      ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3)) = v at hsum hV
  linarith

/-- **Lemma `lem:small-sixteen` (f).** Under (H) with `16` vertices, `294 + 4 f₄ ≤ 3 (f₁ + f₃)` and
`f₄ ≤ 16`.

Balance gives `2a = f₁ + D(P) - 5 f₀ + 10` with `a ≥ 0` and `f₀ = 16`, so `3 f₁ ≥ 210 - 3 D(P) ≥
210 - 2 f₄` by (e). By (d) and the incidence bound `f₀₄ ≥ 4 (f₀ + f₄) - 8`, `2 f₃ ≥ 56 + 4 f₄`.
Adding, `3 (f₁ + f₃) ≥ 294 + 4 f₄`; and `f₁ + f₃ ≤ 120` (`s(P) ≤ 243`) gives `f₄ ≤ 16`. -/
theorem natCard_facets_le_sixteen_of_ncard_eq_sixteen (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (hv : (extremePoints ℝ P).ncard = 16) :
    294 + 4 * (f[P, 5] : ℤ) ≤ 3 * ((f[P, 2] : ℤ) + f[P, 4]) ∧ f[P, 5] ≤ 16 := by
  have hdimP := hfull.finrank_vectorSpan_eq_five h5
  obtain ⟨α, hα⟩ := ApexChoice.exists_isAntipodal hP hc (by rw [hdimP]; norm_num)
  have hB := hc.two_mul_finrank_negStressSpace_eq hP hfull h5 hα
  have ha := Int.natCast_nonneg (finrank ℝ (negStressSpace (twoSkeleton P α)))
  have he := hc.three_mul_twoFaceExcess_le_of_ncard_eq_sixteen hP hfull h5 hnH h243 hv
  have hd := (hc.ncard_extremePoints_le_natCard_facets_of_ncard_eq_sixteen hP hfull h5 hnH h243
    hv).2
  have hI := hc.four_mul_sub_eight_le_natCard_flag_vertex_facet hP hfull h5
  have hE := (hP.faceCount_le_243_iff hdimP).1 h243
  have hf1 : (f[P, 1] : ℤ) = 16 := by rw [hP.natCard_rank_eq_one, hv]; rfl
  rw [hf1] at hB hI
  generalize (finrank ℝ (negStressSpace (twoSkeleton P α)) : ℤ) = a at *
  generalize twoFaceExcess P = d at *
  generalize (fl[P, 1, 5] : ℤ) = x at *
  generalize (f[P, 2] : ℤ) = b at *
  generalize (f[P, 4] : ℤ) = c at *
  refine ⟨by omega, ?_⟩
  omega

/-- **Lemma `lem:small-sixteen` (g).** Under (H) with `16` vertices, `f₄ = 16` and `U ≥ 24`.

Here `polar P` satisfies (H) and has `f₄` vertices, so `14 ≤ f₄`, `f₄ ≠ 14` (`lem:small-fourteen`),
`f₄ ≤ 16` by (f) and `f₄` is even; hence `f₄ = 16`, `f₀₄ ≥ 4 · 32 - 8 = 120`, and global count (i)
`∑_{P/±} D = f₀₄ - 5 f₄ + G - U` with `∑_{P/±} D ≤ 16` (half of `∑_F D(F) ≤ 2 f₄`) and `G ≥ 0`
gives `U ≥ 120 - 80 + 0 - 16 = 24`. -/
theorem natCard_facets_eq_sixteen_of_ncard_eq_sixteen (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (hv : (extremePoints ℝ P).ncard = 16) :
    f[P, 5] = 16 ∧ 24 ≤ ∑ᶠ π : AntipodalPairs P 5, pairCharge π := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hdimP := hfull.finrank_vectorSpan_eq_five h5
  obtain ⟨hQ, hfullQ, hcQ, h5Q⟩ := hc.polar_standing hP hfull h5
  have hnHQ := hc.not_hanner_polar hP hfull h5 hnH
  have h243Q : faceCount (polar P) ≤ 243 := by rw [hc.faceCount_polar_eq hP hfull h5]; exact h243
  have hvQ : (extremePoints ℝ (polar P)).ncard = f[P, 5] := by
    rw [← hQ.natCard_rank_eq_one]
    exact hc.natCard_rank_polar_eq hP hfull h5 (j := 5) (k := 1) rfl
  have h14 := (hcQ.fourteen_le_ncard_extremePoints_of_not_hanner hQ hfullQ h5Q hnHQ h243Q).2
  have hne := hcQ.ncard_extremePoints_ne_fourteen hQ hfullQ h5Q hnHQ h243Q
  have hev := hc.even_natCard_rank (k := 5) (by norm_num) (by rw [hdimP])
  have hf := (hc.natCard_facets_le_sixteen_of_ncard_eq_sixteen hP hfull h5 hnH h243 hv).2
  rw [hvQ] at h14 hne
  have hf5 : f[P, 5] = 16 := by
    obtain ⟨m, hm⟩ := hev
    omega
  refine ⟨hf5, ?_⟩
  -- the incidence bound
  have hI := hc.four_mul_sub_eight_le_natCard_flag_vertex_facet hP hfull h5
  have hf1 : (f[P, 1] : ℤ) = 16 := by rw [hP.natCard_rank_eq_one, hv]; rfl
  rw [hf1, hf5] at hI
  -- the pair sum of `D`
  have := hP.finite_face
  have hD := hc.twoFaceExcess_facet_le_two_of_ncard_eq_sixteen hP hfull h5 hnH h243 hv
  have hle : ∑ᶠ F : {F : Face P // F.rank = 5}, twoFaceExcess ((F : Face P) : Set E) ≤
      ∑ᶠ _F : {F : Face P // F.rank = 5}, (2 : ℤ) :=
    finsum_le_finsum (Set.toFinite _) (Set.toFinite _) fun F ↦ hD F.1 F.2
  rw [hP.finsum_rank_const 5 2, hf5] at hle
  have hpair := hc.finsum_eq_two_mul_finsum_pairLift hP (k := 5) (by norm_num) (by rw [hdimP])
    twoFaceExcess twoFaceExcess_neg
  have hglob := hc.finsum_pairLift_twoFaceExcess_eq hP hfull h5
  rw [hf5] at hglob
  -- `G ≥ 0`
  have hG0 : 0 ≤ ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π := by
    have h2 := hc.finsum_eq_two_mul_finsum_pairLift hP (k := 5) (by norm_num)
      (by rw [hdimP]) toricG2 toricG2_neg
    have h0 : 0 ≤ ∑ᶠ F : {F : Face P // F.rank = 5}, toricG2 ((F : Face P) : Set E) :=
      finsum_nonneg fun F ↦ (F.1.isFaceOf.polytopeSet hP).toricG2_nonneg
        ((F.1.finrank_vectorSpan_of_rank_eq_add_one (k := 4) F.2).ge.trans' (by norm_num))
    linarith
  generalize ∑ᶠ F : {F : Face P // F.rank = 5}, twoFaceExcess ((F : Face P) : Set E) = s
    at hpair hle
  generalize ∑ᶠ π : AntipodalPairs P 5, pairLift twoFaceExcess twoFaceExcess_neg π = t
    at hpair hglob
  generalize ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π = g at hglob hG0
  generalize ∑ᶠ π : AntipodalPairs P 5, pairCharge π = u at hglob ⊢
  generalize (fl[P, 1, 5] : ℤ) = x at hglob hI
  omega

/-- **The consequence of (g)** (manuscript L217–L221): under (H), `f₀ ≠ 16`.

If `f₀ = 16`, (g) gives `f₄ = 16` and `U ≥ 24`; then `polar P` satisfies (H) with `f₄ = 16`
vertices, so (g) at `polar P` gives `U° ≥ 24`. Global count (iv) with `V ≥ 0` gives
`2 (U + U°) ≤ 3 T`, and the budgets `T ≤ 126 - 3 N = 30` (`N = 32`), so `96 ≤ 90`. -/
theorem ncard_extremePoints_ne_sixteen (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) :
    (extremePoints ℝ P).ncard ≠ 16 := fun hv ↦ by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hdimP := hfull.finrank_vectorSpan_eq_five h5
  obtain ⟨hf5, hU⟩ := hc.natCard_facets_eq_sixteen_of_ncard_eq_sixteen hP hfull h5 hnH h243 hv
  obtain ⟨hQ, hfullQ, hcQ, h5Q⟩ := hc.polar_standing hP hfull h5
  have hnHQ := hc.not_hanner_polar hP hfull h5 hnH
  have h243Q : faceCount (polar P) ≤ 243 := by rw [hc.faceCount_polar_eq hP hfull h5]; exact h243
  have hvQ : (extremePoints ℝ (polar P)).ncard = 16 := by
    rw [← hf5, ← hQ.natCard_rank_eq_one]
    exact hc.natCard_rank_polar_eq hP hfull h5 (j := 5) (k := 1) rfl
  obtain ⟨-, hU'⟩ := hcQ.natCard_facets_eq_sixteen_of_ncard_eq_sixteen hQ hfullQ h5Q hnHQ h243Q hvQ
  have hE := (hP.faceCount_le_243_iff hdimP).1 h243
  have hbud := (hc.budgets hP hfull h5 (by exact_mod_cast hE)).2.2.1
  have hV := hc.polygonDefect_eq hP hfull h5
  have hV0 := hP.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hP hfull)
  have hf1 : (f[P, 1] : ℤ) = 16 := by rw [hP.natCard_rank_eq_one, hv]; rfl
  have hf5' : (f[P, 5] : ℤ) = 16 := by exact_mod_cast hf5
  rw [hf1, hf5'] at hbud hV
  linarith

end CentralAt

end KalaiD5
