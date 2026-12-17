module

public import KalaiD5.Counting.FaceDoubleCount
public import KalaiD5.Counting.NonsimpleFacet
public import KalaiD5.Counting.FacetSums
public import KalaiD5.Counting.FlagFibres
public import KalaiD5.Short.RidgeCount

@[expose] public section

/-!
# The ridge excess `2U - U° = ∑ ε_R ≥ 0` and nonsimple ridges

Blueprint node `lem:ridge-excess` (parts (a), (c), (d)); manuscript `kalai_d5_reduced.tex`
L112–L113.

Let `P` be a centred centrally symmetric full-dimensional five-polytope (`hP`, `hfull`, `hc`, `h5`),
`U` and `U°` the `pairCharge` sums over the antipodal facet pairs of `P` and of `polar P`, and
`ε(Y) = 2 (f[Y, 3] - 4) - (#V(Y) - 4)` the ridge moment (`2 f_1 - 3 f_0` for a three-polytope).
All quantities are in `ℤ`.

* `CentralAt.finsum_ridgeMoment_ridges_eq`: `∑_R ε(R) = 4 U - 2 U°` over the ridges `R` of `P`. Per
  facet `F`, `∑_{R ≤ F} ε(R) = 3 u(F) - z(F)` (`PolytopeSet.finsum_ridgeMoment_ridges`, transported
  by `Face.faceEquivLE`); the exchange of the sums over pairs `R ≤ F`
  (`PolytopeSet.finsum_finsum_faces_le_eq`) and `natCard_facets_ge_ridge` (every ridge lies in two
  facets) give `2 ∑_R ε = ∑_F (3 u - z) = 8 U - 4 U°`.
* `CentralAt.finsum_pairLift_ridgeMoment_eq`: the same over antipodal ridge pairs, `2 U - U°`.
* `CentralAt.finsum_pairCharge_polar_le_two_mul` and `finsum_pairCharge_polar_lt_two_mul_iff`:
  `U° ≤ 2 U`, strict iff some ridge has `0 < ε(R)`.
* `CentralAt.finsum_pairCharge_le_two_mul_polar`: `U ≤ 2 U°`, without bipolar identification.
* `CentralAt.exists_facets_charge_pos_of_ridgeMoment_pos`: a ridge with `0 < ε(R)` lies in two
  facets `F ≠ F'`, `F' ≠ -F`, both of positive charge
  (`PolytopeSet.charge_pos_of_ridgeMoment_pos`).
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- `ε[Y]`: the ridge moment `2 (f[Y, 3] - 4) - (#V(Y) - 4)` of a set `Y`. -/
local notation "ε[" Y "]" =>
  2 * ((Nat.card {L : Face Y // Face.rank L = 3} : ℤ) - 4) -
    ((Set.ncard (extremePoints ℝ Y) : ℤ) - 4)

/-- A full-dimensional `P` in a space of dimension `5` has `finrank (vectorSpan P) = 5`. -/
private theorem finrank_vectorSpan_eq_five' (hfull : FullDim P) (h5 : finrank ℝ E = 5) :
    finrank ℝ (vectorSpan ℝ P) = 5 := by
  rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]

/-- The ridges of a facet `F` (faces of `F` of rank `4`) are the ridges of `P` below `F`. -/
private def ridgesBelow (F : Face P) :
    {K : Face (F : Set E) // K.rank = 4} ≃ {C : Face P // C.rank = 4 ∧ C ≤ F} where
  toFun K := ⟨(F.faceEquivLE K.1).1, (Face.rank_faceEquivLE F K.1).trans K.2,
    (F.faceEquivLE K.1).2⟩
  invFun C := ⟨F.faceEquivLE.symm ⟨C.1, C.2.2⟩, by
    rw [← Face.rank_faceEquivLE F, Equiv.apply_symm_apply]; exact C.2.1⟩
  left_inv K := Subtype.ext (by simp)
  right_inv C := Subtype.ext (by simp)

/-- The ridge moments of the ridges of a facet `F` sum to `3 u(F) - z(F)`. -/
private theorem finsum_ridgeMoment_below (hP : PolytopeSet P) (F : Face P) (hF : F.rank = 5) :
    ∑ᶠ C : {C : Face P // C.rank = 4 ∧ C ≤ F}, ε[(C.1 : Set E)] =
      3 * charge (F : Set E) - flagDefect (F : Set E) := by
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  refine Eq.trans ?_ ((F.isFaceOf.polytopeSet hP).finsum_ridgeMoment_ridges h4)
  rw [← finsum_comp_equiv (ridgesBelow F)]
  rfl

namespace CentralAt

/-- **The ridge excess, summed over all ridges**: `∑_R ε(R) = 4 U - 2 U°`, the sum over the faces
`R` of rank `4` of `P`, with `ε(R) = 2 (f[R, 3] - 4) - (#V(R) - 4)`. -/
theorem finsum_ridgeMoment_ridges_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    ∑ᶠ R : {R : Face P // R.rank = 4},
        (2 * ((Nat.card {L : Face ((R : Face P) : Set E) // L.rank = 3} : ℤ) - 4) -
          (((extremePoints ℝ ((R : Face P) : Set E)).ncard : ℤ) - 4)) =
      4 * ∑ᶠ π : AntipodalPairs P 5, pairCharge π -
        2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π := by
  have hd := finrank_vectorSpan_eq_five' hfull h5
  have hfin := hP.finite_face
  -- the exchange of sums over the pairs `R ≤ F`
  have hex := hP.finsum_finsum_faces_le_eq (fun R ↦ R.rank = 4) (fun F ↦ F.rank = 5)
    (fun R _ ↦ ε[(R : Set E)])
  -- left side: the ridges of each facet
  have hL : ∑ᶠ F : {F : Face P // F.rank = 5},
        ∑ᶠ C : {C : Face P // C.rank = 4 ∧ C ≤ F.1}, ε[(C.1 : Set E)] =
      ∑ᶠ F : {F : Face P // F.rank = 5}, (3 * charge (F.1 : Set E) - flagDefect (F.1 : Set E)) :=
    finsum_congr fun F ↦ finsum_ridgeMoment_below hP F.1 F.2
  -- right side: every ridge lies in two facets
  have hR : ∀ C : {C : Face P // C.rank = 4},
      ∑ᶠ F : {F : Face P // C.1 ≤ F ∧ F.rank = 5}, ε[(C.1 : Set E)] = 2 * ε[(C.1 : Set E)] := by
    intro C
    have hc2 : Nat.card {F : Face P // C.1 ≤ F ∧ F.rank = 5} = 2 :=
      hP.natCard_facets_ge_ridge (k := 3) hd C.1 C.2
    have := Fintype.ofFinite {F : Face P // C.1 ≤ F ∧ F.rank = 5}
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      hc2]
    simp
  rw [hL, finsum_congr hR, ← mul_finsum _ _] at hex
  -- the facet sums
  have h1 := hc.finsum_charge_eq_two_mul hP (k := 5) (by norm_num) hd.ge
  have h2 := hc.finsum_eq_two_mul_finsum_pairLift hP (k := 5) (by norm_num) hd.ge flagDefect
    flagDefect_neg
  have h3 := hc.finsum_pairLift_flagDefect hP hfull h5
  rw [finsum_sub_distrib (Set.toFinite _) (Set.toFinite _), ← mul_finsum, h1, h2, h3] at hex
  linarith

/-- **Lemma (ridge excess) (a)**: `∑_{{R, -R}} ε(R) = 2 U - U°` over the antipodal pairs of ridges
of `P`. -/
theorem finsum_pairLift_ridgeMoment_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    ∑ᶠ π : AntipodalPairs P 4,
        pairLift (fun Y ↦ 2 * ((Nat.card {L : Face Y // L.rank = 3} : ℤ) - 4) -
          (((extremePoints ℝ Y).ncard : ℤ) - 4)) ridgeMoment_neg_eq π =
      2 * ∑ᶠ π : AntipodalPairs P 5, pairCharge π -
        ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π := by
  have hd := finrank_vectorSpan_eq_five' hfull h5
  have h := hc.finsum_eq_two_mul_finsum_pairLift hP (k := 4) (by norm_num) (by omega)
    (fun Y ↦ ε[Y]) ridgeMoment_neg_eq
  have h' := hc.finsum_ridgeMoment_ridges_eq hP hfull h5
  linarith

/-- **Lemma (ridge excess) (c)**: `U° ≤ 2 U`. -/
theorem finsum_pairCharge_polar_le_two_mul (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π ≤
      2 * ∑ᶠ π : AntipodalPairs P 5, pairCharge π := by
  have h := hc.finsum_ridgeMoment_ridges_eq hP hfull h5
  have hnn : 0 ≤ ∑ᶠ R : {R : Face P // R.rank = 4}, ε[((R : Face P) : Set E)] :=
    finsum_nonneg fun R ↦ (R.1.isFaceOf.polytopeSet hP).ridgeMoment_nonneg_of_finrank_eq_three
      (R.1.finrank_vectorSpan_of_rank_eq_add_one (k := 3) R.2)
  linarith

/-- **Lemma (ridge excess) (c)**: `U° < 2 U` iff some ridge `R` of `P` has `0 < ε(R)`, that is, iff
some ridge is not simple. -/
theorem finsum_pairCharge_polar_lt_two_mul_iff (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π <
        2 * ∑ᶠ π : AntipodalPairs P 5, pairCharge π ↔
      ∃ R : Face P, R.rank = 4 ∧
        0 < 2 * ((Nat.card {L : Face (R : Set E) // L.rank = 3} : ℤ) - 4) -
          (((extremePoints ℝ (R : Set E)).ncard : ℤ) - 4) := by
  have hfin := hP.finite_face
  have h := hc.finsum_ridgeMoment_ridges_eq hP hfull h5
  have hnn : ∀ R : {R : Face P // R.rank = 4}, 0 ≤ ε[((R : Face P) : Set E)] := fun R ↦
    (R.1.isFaceOf.polytopeSet hP).ridgeMoment_nonneg_of_finrank_eq_three
      (R.1.finrank_vectorSpan_of_rank_eq_add_one (k := 3) R.2)
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have hz : ∑ᶠ R : {R : Face P // R.rank = 4}, ε[((R : Face P) : Set E)] = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun R ↦ le_antisymm (hno R.1 R.2) (hnn R)
    linarith
  · rintro ⟨R, hR, hpos⟩
    have hle := single_le_finsum (⟨R, hR⟩ : {R : Face P // R.rank = 4}) (Set.toFinite _) hnn
    dsimp only at hle
    linarith

/-- **Lemma (ridge excess) (c), dual**: `U ≤ 2 U°`, from `∑_{P/±} z = 2 U° - U` and `z ≥ 0` on the
facets, without identifying `polar (polar P)` with `P`. -/
theorem finsum_pairCharge_le_two_mul_polar (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    ∑ᶠ π : AntipodalPairs P 5, pairCharge π ≤
      2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π := by
  have h := hc.finsum_pairLift_flagDefect hP hfull h5
  have hnn : 0 ≤ ∑ᶠ π : AntipodalPairs P 5, pairLift flagDefect flagDefect_neg π := by
    refine finsum_nonneg fun π ↦ ?_
    induction π using Quotient.inductionOn with
    | h G =>
      rw [pairLift_mk]
      exact (G.1.isFaceOf.polytopeSet hP).flagDefect_nonneg
        (G.1.finrank_vectorSpan_of_rank_eq_add_one (k := 4) G.2)
  linarith

/-- **Lemma (ridge excess) (d)**: a ridge `R` of `P` with `0 < ε(R)` lies in two facets `F ≠ F'` of
`P` with `F' ≠ -F`, both of positive charge. -/
theorem exists_facets_charge_pos_of_ridgeMoment_pos (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (R : Face P) (hR : R.rank = 4)
    (hε : 0 < 2 * ((Nat.card {L : Face (R : Set E) // L.rank = 3} : ℤ) - 4) -
      (((extremePoints ℝ (R : Set E)).ncard : ℤ) - 4)) :
    ∃ F F' : Face P, F.rank = 5 ∧ F'.rank = 5 ∧ R ≤ F ∧ R ≤ F' ∧ F ≠ F' ∧
      (F' : Set E) ≠ -(F : Set E) ∧ 0 < charge (F : Set E) ∧ 0 < charge (F' : Set E) := by
  have hd := finrank_vectorSpan_eq_five' hfull h5
  have hRne : (R : Set E).Nonempty := R.nonempty_of_rank_eq_add_one (k := 3) hR
  -- a facet containing `R` has positive charge
  have hpos : ∀ F : Face P, R ≤ F → F.rank = 5 → 0 < charge (F : Set E) := by
    intro F hRF hF
    have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
      F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
    exact (F.isFaceOf.polytopeSet hP).charge_pos_of_ridgeMoment_pos h4
      (F.faceEquivLE.symm ⟨R, hRF⟩)
      (by rw [← Face.rank_faceEquivLE F, Equiv.apply_symm_apply]; exact hR) hε
  have h2 := hP.natCard_facets_ge_ridge (k := 3) hd R hR
  obtain ⟨⟨F, hRF, hF⟩, ⟨F', hRF', hF'⟩, hne, -⟩ := Nat.card_eq_two_iff.1 h2
  refine ⟨F, F', hF, hF', hRF, hRF', fun h ↦ hne (Subtype.ext h), ?_, hpos F hRF hF,
    hpos F' hRF' hF'⟩
  intro hneg
  -- `F` is a proper face of `P`
  have hFP : (F : Set E) ≠ P := by
    intro hFP
    have hFne : (F : Set E).Nonempty := hRne.mono (fun _ hy ↦ hRF hy)
    have := Face.rank_eq_finrank_vectorSpan_add_one F hFne
    rw [hFP, hd] at this
    omega
  have hcap := hc.inter_neg_eq_empty F.isFaceOf hFP
  obtain ⟨x, hx⟩ := hRne
  have hxF : x ∈ (F : Set E) := hRF hx
  have hxF' : x ∈ (F' : Set E) := hRF' hx
  rw [hneg] at hxF'
  exact (eq_empty_iff_forall_notMem.1 hcap) x ⟨hxF, hxF'⟩

end CentralAt

end KalaiD5
