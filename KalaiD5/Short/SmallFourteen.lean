module

public import KalaiD5.Short.RidgeMisses
public import KalaiD5.Short.Budgets
public import KalaiD5.Short.EulerFive
public import KalaiD5.Counting.StressGap
public import KalaiD5.Counting.FacetSums
public import KalaiD5.Counting.FaceDoubleCount

@[expose] public section

/-!
# Fourteen vertices are impossible

Blueprint node `lem:small-fourteen`; manuscript `kalai_d5_reduced.tex` L211–L213.

Standing hypotheses (H): `E` is a real vector space with `finrank ℝ E = 5`, `P ⊆ E` is a
full-dimensional polytope centred at `0`, not Hanner, with `s(P) ≤ 243`.

* `PolytopeSet.exists_ridge_gt_of_rank_eq_three`: in a five-dimensional polytope (no centrality),
  every face `C` of rank `3` lies in a ridge `R` of rank `4` with strictly more vertices;
* `CentralAt.faces_of_ncard_eq_fourteen` (a): if `f₀ = 14`, every ridge has four vertices, every
  two-face has three, `D(P) = 0` and `f₀₃ = 4 f₃`;
* `CentralAt.counts_of_ncard_eq_fourteen` (b), (c): `2 f₃ = 3 f₀₄ - 10 f₄ + 2G`,
  `f₃ ≥ 72 + f₄` and `f₁ ≥ 60`;
* `CentralAt.ncard_extremePoints_ne_fourteen` (d): `f₀ ≠ 14`, since `E ≥ 132 + f₄ > 120`.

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

/-- **Two-face in a ridge** (no centrality): in a polytope of dimension `5`, every face `C` of rank
`3` is contained in a ridge `R` of rank `4` with strictly more vertices. -/
theorem PolytopeSet.exists_ridge_gt_of_rank_eq_three (hP : PolytopeSet P)
    (h5 : finrank ℝ (vectorSpan ℝ P) = 5) {C : Face P} (hC : C.rank = 3) :
    ∃ R : Face P, R.rank = 4 ∧ C < R ∧
      (extremePoints ℝ (C : Set E)).ncard < (extremePoints ℝ (R : Set E)).ncard := by
  have hCne : (C : Set E).Nonempty := C.nonempty_of_rank_eq_add_one (k := 2) hC
  have htop := Face.rank_mk_self hP (hCne.mono C.isFaceOf.isExtreme.subset)
  rw [h5] at htop
  have hCP : (C : Set E) ≠ P := fun h ↦ by
    have : C = ⟨P, IsFaceOf.self hP.convex⟩ := SetLike.coe_injective h
    rw [this, htop] at hC
    omega
  -- a facet `F ≥ C`
  obtain ⟨F, hCF, hF⟩ := Face.exists_le_rank_eq_finrank hP C hCP
  rw [h5] at hF
  have hFne : (F : Set E).Nonempty := F.nonempty_of_rank_eq_add_one (k := 4) (by omega)
  have hFdim := F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) (by omega)
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  -- `C` as a face `C'` of `F`
  obtain ⟨C', hC'⟩ : ∃ C' : Face (F : Set E), F.faceEquivLE C' = ⟨C, hCF⟩ :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  have hC'rank : C'.rank = 3 := by
    have := F.rank_faceEquivLE C'
    rw [hC'] at this
    have h : C.rank = C'.rank := this
    omega
  have hC'set : ((C' : Face (F : Set E)) : Set E) = (C : Set E) := by
    have := F.coe_faceEquivLE C'
    rw [hC'] at this
    exact this.symm
  have hC'ne : (C' : Set E) ≠ (F : Set E) := fun h ↦ by
    have : C' = ⟨(F : Set E), IsFaceOf.self hFP.convex⟩ := SetLike.coe_injective h
    have h2 := Face.rank_mk_self hFP hFne
    rw [this] at hC'rank
    rw [hFdim] at h2
    omega
  obtain ⟨R', hC'R', hR'⟩ := Face.exists_le_rank_eq_finrank hFP C' hC'ne
  rw [hFdim] at hR'
  have hR : (F.ofFace R').rank = 4 := by rw [Face.rank_ofFace]; exact hR'
  have hCR : C < F.ofFace R' := by
    refine lt_of_le_of_ne ?_ fun h ↦ ?_
    · show (C : Set E) ⊆ (R' : Set E)
      rw [← hC'set]
      exact hC'R'
    · have := congrArg Face.rank h
      omega
  refine ⟨F.ofFace R', hR, hCR, ?_⟩
  exact Set.ncard_lt_ncard (Face.extremePoints_ssubset_of_lt hP hCR)
    ((F.ofFace R').isFaceOf.polytopeSet hP).extremePoints_finite

namespace CentralAt

variable [FiniteDimensional ℝ E]

/-- **Lemma `lem:small-fourteen` (a)**: under (H), if `f₀ = 14`, every ridge has four vertices,
every two-face has three vertices, the two-face excess `D(P)` vanishes and `f₀₃ = 4 f₃`. -/
theorem faces_of_ncard_eq_fourteen (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (hv : (extremePoints ℝ P).ncard = 14) :
    (∀ R : Face P, R.rank = 4 → (extremePoints ℝ (R : Set E)).ncard = 4) ∧
      (∀ C : Face P, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 3) ∧
      twoFaceExcess P = 0 ∧ fl[P, 1, 4] = 4 * f[P, 4] := by
  have hdimP := hfull.finrank_vectorSpan_eq_five h5
  have hR4 : ∀ R : Face P, R.rank = 4 → (extremePoints ℝ (R : Set E)).ncard = 4 := by
    intro R hR
    have hle := (CentralAt.two_mul_ncard_extremePoints_add_six_le_of_rank_eq_four hP hfull hc h5
      hnH h243 hR).2.2
    have hRne : (R : Set E).Nonempty := R.nonempty_of_rank_eq_add_one (k := 3) hR
    have hdim3 := R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR
    have h4 : finrank ℝ (vectorSpan ℝ (R : Set E)) + 1 ≤ (extremePoints ℝ (R : Set E)).ncard :=
      (R.isFaceOf.polytopeSet hP).finrank_vectorSpan_add_one_le_ncard hRne
    rw [hdim3] at h4
    rw [hv] at hle
    generalize (extremePoints ℝ (R : Set E)).ncard = n at h4 hle ⊢
    omega
  have hC3 : ∀ C : Face P, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 3 := by
    intro C hC
    obtain ⟨R, hR, -, hlt⟩ := hP.exists_ridge_gt_of_rank_eq_three hdimP hC
    have h1 := hR4 R hR
    have h2 := PolytopeSet.three_le_ncard_extremePoints_twoFace hP C hC
    generalize (extremePoints ℝ (R : Set E)).ncard = n at h1 hlt
    generalize (extremePoints ℝ (C : Set E)).ncard = m at h2 hlt ⊢
    omega
  have hD : twoFaceExcess P = 0 := by
    unfold twoFaceExcess
    exact finsum_eq_zero_of_forall_eq_zero fun C ↦ by
      rw [hC3 C.1 C.2]; norm_num
  refine ⟨hR4, hC3, hD, ?_⟩
  have hfl := hP.natCard_flag_pair_eq_finsum (i := 0) (j := 3)
  simp only [zero_add] at hfl
  rw [hfl]
  have hfin := hP.finite_face
  have : ∀ G : {G : Face P // G.rank = 3 + 1},
      Nat.card {H : Face (G : Set E) // H.rank = 1} = 4 := fun G ↦ by
    exact (PolytopeSet.natCard_rank_eq_one (X := ((G : Face P) : Set E))
      (G.1.isFaceOf.polytopeSet hP)).trans (hR4 G.1 G.2)
  rw [finsum_congr this]
  have := Fintype.ofFinite {G : Face P // G.rank = 3 + 1}
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    smul_eq_mul, mul_comm]

/-- **Lemma `lem:small-fourteen` (b), (c)**: under (H), if `f₀ = 14`, then
`2 f₃ = 3 f₀₄ - 10 f₄ + 2G` (with `2G` the sum of `toricG2` over all facets), `f₃ ≥ 72 + f₄` and
`f₁ ≥ 60`. Here `f₃ = f[P, 4]`, `f₄ = f[P, 5]`, `f₁ = f[P, 2]`, `f₀₄ = fl[P, 1, 5]`. -/
theorem counts_of_ncard_eq_fourteen (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (hv : (extremePoints ℝ P).ncard = 14) :
    2 * (f[P, 4] : ℤ) = 3 * fl[P, 1, 5] - 10 * f[P, 5] +
        ∑ᶠ F : {F : Face P // F.rank = 5}, toricG2 ((F : Face P) : Set E) ∧
      72 + (f[P, 5] : ℤ) ≤ f[P, 4] ∧ 60 ≤ (f[P, 2] : ℤ) := by
  have hdimP := hfull.finrank_vectorSpan_eq_five h5
  obtain ⟨-, -, hD, hfl⟩ := faces_of_ncard_eq_fourteen hP hfull hc h5 hnH h243 hv
  have hG := hP.finsum_toricG2_facets hdimP
  have hG0 : 0 ≤ ∑ᶠ F : {F : Face P // F.rank = 5}, toricG2 ((F : Face P) : Set E) :=
    finsum_nonneg fun F ↦ (F.1.isFaceOf.polytopeSet hP).toricG2_nonneg
      (by
        have h4 : finrank ℝ (vectorSpan ℝ ((F : Face P) : Set E)) = 4 :=
          F.1.finrank_vectorSpan_of_rank_eq_add_one (k := 4) F.2
        exact h4.ge.trans' (by norm_num))
  have hf1 : (f[P, 1] : ℤ) = 14 := by rw [hP.natCard_rank_eq_one, hv]; rfl
  have hI := hc.four_mul_sub_eight_le_natCard_flag_vertex_facet hP hfull h5
  obtain ⟨α, hα⟩ := ApexChoice.exists_isAntipodal hP hc (by rw [hdimP]; norm_num)
  have hB := hc.two_mul_finrank_negStressSpace_eq hP hfull h5 hα
  rw [hD, hf1] at hB
  have ha := Int.natCast_nonneg (finrank ℝ (negStressSpace (twoSkeleton P α)))
  rw [hfl] at hG
  generalize ∑ᶠ F : {F : Face P // F.rank = 5}, toricG2 ((F : Face P) : Set E) = g at *
  generalize (finrank ℝ (negStressSpace (twoSkeleton P α)) : ℤ) = a at *
  generalize (fl[P, 1, 5] : ℤ) = x at *
  generalize (f[P, 4] : ℕ) = y at *
  push_cast at hG
  refine ⟨by omega, by omega, by omega⟩

/-- **Lemma `lem:small-fourteen` (d)**: under (H), `f₀ ≠ 14`, since `E = f₁ + f₃ ≥ 132 + f₄ > 120`
contradicts `s(P) ≤ 243`. -/
theorem ncard_extremePoints_ne_fourteen (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) :
    (extremePoints ℝ P).ncard ≠ 14 := fun hv ↦ by
  obtain ⟨-, h72, h60⟩ := counts_of_ncard_eq_fourteen hP hfull hc h5 hnH h243 hv
  have hE := (hP.faceCount_le_243_iff (hfull.finrank_vectorSpan_eq_five h5)).1 h243
  have h0 := Int.natCast_nonneg (f[P, 5])
  generalize (f[P, 5] : ℤ) = a at *
  generalize (f[P, 4] : ℤ) = b at *
  generalize (f[P, 2] : ℤ) = c at *
  omega

end CentralAt

end KalaiD5
