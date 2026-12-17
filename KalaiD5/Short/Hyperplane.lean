module

public import KalaiD5.Short.Basic
public import KalaiD5.Short.HypBipyramid
public import KalaiD5.Short.HypBound
public import KalaiD5.Short.HypEquality
public import KalaiD5.Short.HypRoofCount

@[expose] public section

/-!
# The hyperplane reduction

Blueprint node `lem:hyperplane` (chapter `hyperplane.tex`); manuscript `kalai_d5_reduced.tex`
L144–L148 (statement), L149–L193 (proof of (a)) and L195–L199 (proof of (b)).

Setting: `E` a real vector space with `finrank ℝ E = 5`, and `P ⊆ E` satisfying the standing
hypotheses (P): `PolytopeSet P`, `FullDim P`, `CentralAt 0 P`; moreover `P` is not a Hanner
polytope and `s(P) ≤ 243`.

Main results:
* (a) `CentralAt.six_le_ncard_extremePoints_diff_of_not_hanner`: every linear hyperplane `H`
  (`IsCoatom H`) misses at least three antipodal vertex pairs of `P`, in the form
  `6 ≤ (extremePoints ℝ P \ H).ncard`. The reading is the one fixed in `KalaiD5.Short.HypBipyramid`:
  `vert P \ H` is closed under negation and avoids `0`, so it is the disjoint union of the antipodal
  pairs missed by `H`, each contributing two points.
* (b) `CentralAt.four_le_ncard_singletonVertices_of_not_hanner`: for every `e ≠ 0`, with
  `π = (ℝ ∙ e).mkQ`, at least four vertices `w` of `π(P)` have a singleton fibre `P ∩ π⁻¹{w} = {x}`.

The parity step of (a) is the general lemma `even_ncard_of_forall_neg_mem`.

No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- A finite subset of a real vector space that is closed under negation and does not contain `0`
has an even number of elements: `x ↦ -x` is a fixed-point-free involution of it. -/
theorem even_ncard_of_forall_neg_mem {S : Set E} (hfin : S.Finite) (hneg : ∀ x ∈ S, -x ∈ S)
    (h0 : (0 : E) ∉ S) : Even S.ncard := by
  classical
  have hsum : ∑ x ∈ hfin.toFinset, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun x _ ↦ -x) (fun x _ ↦ by decide) ?_ ?_ ?_
    · intro x hx _ hxx
      have hxS := hfin.mem_toFinset.1 hx
      have hx0 : x = 0 := by
        have h2 : (2 : ℝ) • x = 0 := by
          rw [two_smul]
          nth_rewrite 1 [← hxx]
          exact neg_add_cancel x
        exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
      exact h0 (hx0 ▸ hxS)
    · intro x hx
      exact hfin.mem_toFinset.2 (hneg x (hfin.mem_toFinset.1 hx))
    · intro x _
      exact neg_neg x
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact (ZMod.natCast_eq_zero_iff_even).1 hsum

/-- **Lemma `lem:hyperplane` (a).** Let `P` be a full-dimensional polytope centred at `0` in a
five-dimensional real vector space, not a Hanner polytope, with `s(P) ≤ 243`. Then every linear
hyperplane `H` misses at least three antipodal vertex pairs of `P`: `6 ≤ (vert P \ H).ncard`.

Proof: `vert P \ H` has an even number of elements (`even_ncard_of_forall_neg_mem`). If it had at
most `5`, it would have at most `4`; then `CentralAt.ncard_eq_four_and_span_eq_of_not_hanner`
(cases (i), (ii) of `lem:hyp-bipyramid` are excluded) puts us in case (iii), where
`CentralAt.two_hundred_forty_three_le_faceCount_of_span_eq` gives `s(P) = 243` and
`CentralAt.hanner_of_span_eq_of_faceCount_eq` makes `P` Hanner. -/
theorem CentralAt.six_le_ncard_extremePoints_diff_of_not_hanner (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) {H : Submodule ℝ E} (hH : IsCoatom H) :
    6 ≤ (extremePoints ℝ P \ (H : Set E)).ncard := by
  have hfin : (extremePoints ℝ P \ (H : Set E)).Finite :=
    hP.extremePoints_finite.subset sdiff_subset
  have hneg : ∀ x ∈ extremePoints ℝ P \ (H : Set E), -x ∈ extremePoints ℝ P \ (H : Set E) := by
    rintro x ⟨hxP, hxH⟩
    refine ⟨?_, fun h ↦ hxH ?_⟩
    · rw [← hc.neg_extremePoints]
      simpa using hxP
    · simpa using H.neg_mem h
  have h0 : (0 : E) ∉ extremePoints ℝ P \ (H : Set E) := fun h ↦ h.2 H.zero_mem
  have heven := even_ncard_of_forall_neg_mem hfin hneg h0
  by_contra hlt
  push Not at hlt
  have hle : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4 := by
    obtain ⟨k, hk⟩ := heven
    omega
  obtain ⟨h4, hspan⟩ := hc.ncard_eq_four_and_span_eq_of_not_hanner hP hfull h5 hH hnH h243 hle
  have hge := CentralAt.two_hundred_forty_three_le_faceCount_of_span_eq hP hfull hc h5 hH h4 hspan
  exact hnH (CentralAt.hanner_of_span_eq_of_faceCount_eq hP hfull hc h5 hH h4 hspan
    (le_antisymm h243 hge))

/-- **Lemma `lem:hyperplane` (b).** Let `P` be a full-dimensional polytope centred at `0` in a
five-dimensional real vector space, not a Hanner polytope, with `s(P) ≤ 243`. For every `e ≠ 0`,
with `π = (ℝ ∙ e).mkQ` the quotient map by the line `ℓ = ℝ e`, at least four vertices `w` of the
polytope `π(P)` have a singleton fibre `P ∩ π⁻¹{w} = {x}`.

Proof: `polar P ⊆ Module.Dual ℝ E` satisfies the same hypotheses (`CentralAt.polar_standing`,
`CentralAt.not_hanner_polar`, `CentralAt.faceCount_polar_eq`), so (a) applies to it. If fewer than
four vertices had singleton fibres, `CentralAt.two_hundred_forty_five_le_faceCount_of_projection`
would give `s(P) ≥ 245`. That theorem counts vertices whose fibre is a subsingleton; the fibre over
a point of `π(P)` is nonempty, so this is the same set. -/
theorem CentralAt.four_le_ncard_singletonVertices_of_not_hanner (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) {e : E} (he : e ≠ 0) :
    4 ≤ {w | w ∈ extremePoints ℝ ((ℝ ∙ e).mkQ '' P) ∧
      ∃ x, P ∩ (ℝ ∙ e).mkQ ⁻¹' {w} = {x}}.ncard := by
  obtain ⟨hQ, hQfull, hQc, hQ5⟩ := hc.polar_standing hP hfull h5
  have hQnH := hc.not_hanner_polar hP hfull h5 hnH
  have hQ243 : faceCount (polar P) ≤ 243 := by
    rw [hc.faceCount_polar_eq hP hfull h5]
    exact h243
  have hpolar : ∀ H : Submodule ℝ (Module.Dual ℝ E), IsCoatom H →
      6 ≤ (extremePoints ℝ (polar P) \ (H : Set (Module.Dual ℝ E))).ncard :=
    fun H hH ↦ hQc.six_le_ncard_extremePoints_diff_of_not_hanner hQ hQfull hQ5 hQnH hQ243 hH
  have hset : {w | w ∈ extremePoints ℝ ((ℝ ∙ e).mkQ '' P) ∧
      ∃ x, P ∩ (ℝ ∙ e).mkQ ⁻¹' {w} = {x}} =
      {w | w ∈ extremePoints ℝ ((ℝ ∙ e).mkQ '' P) ∧
        (P ∩ (ℝ ∙ e).mkQ ⁻¹' {w}).Subsingleton} := by
    ext w
    simp only [mem_ofPred_eq]
    refine and_congr_right fun hw ↦ ?_
    have hne : (P ∩ (ℝ ∙ e).mkQ ⁻¹' {w}).Nonempty := by
      obtain ⟨x, hxP, hxw⟩ := hw.1
      exact ⟨x, hxP, hxw⟩
    rw [exists_eq_singleton_iff_nonempty_subsingleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hne, h⟩⟩
  rw [hset]
  by_contra hlt
  push Not at hlt
  have h245 := hc.two_hundred_forty_five_le_faceCount_of_projection hP hfull h5 hpolar he hlt
  omega

end KalaiD5
