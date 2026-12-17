module

public import KalaiD5.Counting.LocalBounds
public import KalaiD5.Counting.RidgeMoments
public import KalaiD5.LocalGeometry.IncidenceLabels

@[expose] public section

/-!
# Nonsimple three-polytopes and the contributing edge at unit charge

Blueprint nodes `lem:nonsimple-three-five` and `lem:unit-charge-edge`; manuscript
`kalai_d5_reduced.tex` L301–L304. Both results are general: no dimension five, an arbitrary real
vector space.

* `PolytopeSet.five_le_ncard_extremePoints_of_nonsimple`: a three-polytope `R` with
  `2 f_1(R) - 3 f_0(R) > 0` has at least five vertices. By Euler's relation
  (`ridgeMoment_eq_of_finrank_eq_three`) `2 f_1 - 3 f_0 = 2 (f_2 - 4) - (f_0 - 4)`, and
  `0 ≤ Δ₂ = 2 (f_0 - 4) - (f_2 - 4)` (`twoFaceExcess_eq_of_finrank_eq_three`,
  `twoFaceExcess_nonneg`), so `0 < 2 f_1 - 3 f_0 ≤ 3 (f_0 - 4)`.
* `PolytopeSet.exists_edge_edgeDefect_eq_one_of_charge_eq_one`: a four-polytope `X` with `u(X) = 1`
  and `z(X) = 1` has an edge `[p, q]` with `δ = 1`, all other edges having `δ = 0`, and
  `α_p = α_q = 1`, `α_w = 0` for the other vertices. This uses `finsum_edgeDefect` (`∑ δ = z`),
  `edgeDefect_nonneg`, `edgeDefect_le_degreeExcess`, `degreeExcess_nonneg` and `sum_degreeExcess`
  (`∑ α = 2 u`).
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

/-- **Nonsimple three-polytopes have five vertices** (`lem:nonsimple-three-five`). A
three-polytope `R` with `2 f_1(R) - 3 f_0(R) > 0` has at least five extreme points. -/
theorem five_le_ncard_extremePoints_of_nonsimple {R : Set E} (hR : PolytopeSet R)
    (h3 : finrank ℝ (vectorSpan ℝ R) = 3)
    (hns : 0 < 2 * (Nat.card {K : Face R // K.rank = 2} : ℤ) -
      3 * ((extremePoints ℝ R).ncard : ℤ)) :
    5 ≤ (extremePoints ℝ R).ncard := by
  have h1 := hR.ridgeMoment_eq_of_finrank_eq_three h3
  have h2 := hR.twoFaceExcess_eq_of_finrank_eq_three h3
  have h0 := hR.twoFaceExcess_nonneg
  generalize Nat.card {K : Face R // K.rank = 2} = a at *
  generalize Nat.card {K : Face R // K.rank = 3} = b at *
  generalize (extremePoints ℝ R).ncard = n at *
  generalize twoFaceExcess R = d at *
  omega

/-- **The contributing edge at unit charge** (`lem:unit-charge-edge`). A four-polytope `X` with
`u(X) = 1` and `z(X) = 1` has an edge `[p, q]` with `δ = 1`, every other edge having `δ = 0`,
and `α_p = α_q = 1`, `α_w = 0` for every other vertex `w`. -/
theorem exists_edge_edgeDefect_eq_one_of_charge_eq_one {X : Set E} (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 1) (hz : flagDefect X = 1) :
    ∃ p ∈ extremePoints ℝ X, ∃ q ∈ extremePoints ℝ X, p ≠ q ∧ IsEdge X p q ∧
      edgeDefect X (segment ℝ p q) = 1 ∧
      (∀ K : Face X, K.rank = 2 → (K : Set E) ≠ segment ℝ p q → edgeDefect X (K : Set E) = 0) ∧
      degreeExcess X p = 1 ∧ degreeExcess X q = 1 ∧
      ∀ w ∈ extremePoints ℝ X, w ≠ p → w ≠ q → degreeExcess X w = 0 := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {K : Face X // K.rank = 2}
  -- every edge has nonnegative defect
  have hnn : ∀ K : {K : Face X // K.rank = 2}, 0 ≤ edgeDefect X (K.1 : Set E) := by
    intro K
    obtain ⟨v, hv, w, -, -, hK⟩ := (Face.rank_eq_two_iff hX K.1).1 K.2
    rw [hK]
    exact hX.edgeDefect_nonneg h4 hv ⟨K.1, K.2, hK⟩
  have hsum := hX.finsum_edgeDefect h4
  rw [finsum_eq_sum_of_fintype, hz] at hsum
  -- some edge has positive defect
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : {K : Face X // K.rank = 2}, 0 < edgeDefect X (K₀.1 : Set E) := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have : ∑ K : {K : Face X // K.rank = 2}, edgeDefect X (K.1 : Set E) ≤ 0 :=
      Finset.sum_nonpos fun K _ ↦ h K
    omega
  -- all the other edges have defect zero
  have hother : ∀ K : {K : Face X // K.rank = 2}, K ≠ K₀ → edgeDefect X (K.1 : Set E) = 0 := by
    intro K hK
    have h1 := Finset.add_le_sum
      (f := fun K : {K : Face X // K.rank = 2} ↦ edgeDefect X (K.1 : Set E))
      (fun i _ ↦ hnn i) (Finset.mem_univ K) (Finset.mem_univ K₀) hK
    have h2 := hnn K
    omega
  have hδ : edgeDefect X (K₀.1 : Set E) = 1 := by
    rw [← hsum, Finset.sum_eq_single K₀ (fun K _ hK ↦ hother K hK) (by simp)]
  obtain ⟨p, hp, q, hq, hpq, hK⟩ := (Face.rank_eq_two_iff hX K₀.1).1 K₀.2
  have hedge : IsEdge X p q := ⟨K₀.1, K₀.2, hK⟩
  rw [hK] at hδ
  -- degree excesses
  have hαp : 1 ≤ degreeExcess X p := hδ ▸ hX.edgeDefect_le_degreeExcess h4 hp hedge
  have hαq : 1 ≤ degreeExcess X q := by
    have := hX.edgeDefect_le_degreeExcess h4 hq hedge.symm
    rw [segment_symm] at this
    omega
  have hα0 : ∀ w ∈ hX.extremePoints_finite.toFinset, 0 ≤ degreeExcess X w := fun w hw ↦
    hX.degreeExcess_nonneg h4 ((Set.Finite.mem_toFinset _).1 hw)
  have hαsum := hX.sum_degreeExcess h4
  rw [hu] at hαsum
  have hpm : p ∈ hX.extremePoints_finite.toFinset := (Set.Finite.mem_toFinset _).2 hp
  have hqm : q ∈ hX.extremePoints_finite.toFinset := (Set.Finite.mem_toFinset _).2 hq
  have hpq' : p ≠ q := hpq
  have h2 := Finset.add_le_sum hα0 hpm hqm hpq'
  have hαp1 : degreeExcess X p = 1 := by omega
  have hαq1 : degreeExcess X q = 1 := by omega
  refine ⟨p, hp, q, hq, hpq, hedge, hδ, ?_, hαp1, hαq1, ?_⟩
  · intro K hK2 hKne
    exact hother ⟨K, hK2⟩ fun h ↦ hKne (by rw [← hK, ← h])
  · intro w hw hwp hwq
    have hwm : w ∈ hX.extremePoints_finite.toFinset := (Set.Finite.mem_toFinset _).2 hw
    have h5 := hα0 w hwm
    -- p, q, w distinct: sum ≥ α_p + α_q + α_w
    have h6 : degreeExcess X p + degreeExcess X q + degreeExcess X w ≤
        ∑ w ∈ hX.extremePoints_finite.toFinset, degreeExcess X w := by
      have hsub : ({p, q, w} : Finset E) ⊆ hX.extremePoints_finite.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun x hx _ ↦ hα0 x hx)
      rw [Finset.sum_insert (by simp [hpq, hwp.symm]), Finset.sum_pair hwq.symm] at this
      linarith
    omega

end PolytopeSet

end KalaiD5
