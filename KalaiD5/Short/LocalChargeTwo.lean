module

public import KalaiD5.LocalGeometry.SmallChargeStress

@[expose] public section

/-!
# Charge two: the five excess partitions and the range of the flag defect

Blueprint node `lem:local-charge-two`; manuscript `kalai_d5_reduced.tex` L79–L84.

For a four-polytope `X` of charge `u = 2` write `α_w = degreeExcess X w` (in `ℤ`),
`β_w = facetExcess X w` and `z = flagDefect X`.

* `multiset_eq_of_forall_pos_of_sum_eq_four`: a multiset of positive integers with sum `4` is one
  of `{4}`, `{3, 1}`, `{2, 2}`, `{2, 1, 1}`, `{1, 1, 1, 1}`.
* `PolytopeSet.multiset_degreeExcess_of_charge_eq_two`: the multiset of the nonzero `α_w` is one
  of these five (`degreeExcess_nonneg`, `sum_degreeExcess`: `∑ α_w = 2u = 4`).
* `PolytopeSet.flagDefect_le_three_of_charge_eq_two_of_two_le_degreeExcess`: if some `α_w ≥ 2`
  (the first four cases) then `z ≤ 3`.
* `PolytopeSet.flagDefect_eq_of_charge_eq_two_of_degreeExcess_le_one`: if all `α_w ≤ 1` (the case
  `{1, 1, 1, 1}`) then `z ∈ {2, 3, 6}`. The upper part is
  `flagDefect_le_three_or_of_charge_eq_two`. For `z ≥ 2`: `2 z = ∑_w (2 β_w - α_w)`
  (`sum_facetExcess`, `sum_degreeExcess`), and `2 β_w - α_w ≥ α_w` for every vertex: for `α_w = 0`
  this is `β_w ≥ 0`; for `α_w = 1` the vertex figure has five vertices
  (`exists_vertexFigure_labels`) so `β_w + 4 ∈ {5, 6}` (`five_vertex_counts`). Hence
  `2 z ≥ ∑ α_w = 4`.
-/

open Set Module

namespace KalaiD5

/-- **The partitions of four**: a multiset of positive integers with sum `4` is one of `{4}`,
`{3, 1}`, `{2, 2}`, `{2, 1, 1}`, `{1, 1, 1, 1}`. -/
theorem multiset_eq_of_forall_pos_of_sum_eq_four (M : Multiset ℤ) (hpos : ∀ a ∈ M, 0 < a)
    (hsum : M.sum = 4) :
    M = {4} ∨ M = {3, 1} ∨ M = {2, 2} ∨ M = {2, 1, 1} ∨ M = {1, 1, 1, 1} := by
  induction M using Quotient.inductionOn with
  | _ l =>
    simp only [Multiset.quot_mk_to_coe, Multiset.mem_coe, Multiset.sum_coe] at hpos hsum ⊢
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
    · simp at hsum
    · simp at hsum
      subst hsum
      decide
    · simp only [List.sum_cons, List.sum_nil] at hsum
      have ha := hpos a (by simp)
      have hb := hpos b (by simp)
      have : a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases this with rfl | rfl | rfl
      · obtain rfl : b = 3 := by omega
        decide
      · obtain rfl : b = 2 := by omega
        decide
      · obtain rfl : b = 1 := by omega
        decide
    · simp only [List.sum_cons, List.sum_nil] at hsum
      have ha := hpos a (by simp)
      have hb := hpos b (by simp)
      have hc := hpos c (by simp)
      have : (a = 1 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 1) := by
        omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    · simp only [List.sum_cons, List.sum_nil] at hsum
      have ha := hpos a (by simp)
      have hb := hpos b (by simp)
      have hc := hpos c (by simp)
      have hd := hpos d (by simp)
      obtain rfl : a = 1 := by omega
      obtain rfl : b = 1 := by omega
      obtain rfl : c = 1 := by omega
      obtain rfl : d = 1 := by omega
      decide
    · simp only [List.sum_cons] at hsum
      have ha := hpos a (by simp)
      have hb := hpos b (by simp)
      have hc := hpos c (by simp)
      have hd := hpos d (by simp)
      have he := hpos e (by simp)
      have hl : 0 ≤ l.sum := by
        refine List.sum_nonneg fun x hx ↦ (hpos x ?_).le
        simp [hx]
      omega

namespace PolytopeSet

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {w : E}

/-- **The five excess partitions** (`lem:local-charge-two`, Step 0): for a four-polytope of charge
`2` the multiset of the nonzero degree excesses `α_w` is one of `{4}`, `{3, 1}`, `{2, 2}`,
`{2, 1, 1}`, `{1, 1, 1, 1}`. -/
theorem multiset_degreeExcess_of_charge_eq_two (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) :
    let M := ((hX.extremePoints_finite.toFinset.filter (fun w ↦ degreeExcess X w ≠ 0)).val.map
      (degreeExcess X))
    M = {4} ∨ M = {3, 1} ∨ M = {2, 2} ∨ M = {2, 1, 1} ∨ M = {1, 1, 1, 1} := by
  intro M
  refine multiset_eq_of_forall_pos_of_sum_eq_four M ?_ ?_
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨hxV, hx0⟩ := Finset.mem_filter.1 hx
    have := hX.degreeExcess_nonneg h4 ((hX.extremePoints_finite.mem_toFinset).1 hxV)
    omega
  · have h1 : M.sum = ∑ x ∈ hX.extremePoints_finite.toFinset.filter
        (fun w ↦ degreeExcess X w ≠ 0), degreeExcess X x := rfl
    rw [h1, Finset.sum_filter_ne_zero, hX.sum_degreeExcess h4, hu]
    norm_num

/-- If some vertex has degree excess `≥ 2` in a four-polytope of charge `2`, then `z ≤ 3`
(the first four partitions, `lem:local-charge-two`). -/
theorem flagDefect_le_three_of_charge_eq_two_of_two_le_degreeExcess (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hw : w ∈ extremePoints ℝ X)
    (h2 : 2 ≤ degreeExcess X w) : flagDefect X ≤ 3 := by
  rcases hX.flagDefect_le_three_or_of_charge_eq_two h4 hu with h | ⟨-, S, -, -, hSV, hS1, -⟩
  · exact h
  · have hwS : w ∈ S := (hSV w hw).2 (by omega)
    have := (hS1 w hwS).1
    omega

/-- The corner bound `α_w ≤ 2 β_w - α_w` at a vertex of excess `α_w ≤ 1`. -/
private theorem degreeExcess_le_two_mul_facetExcess_sub (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hw : w ∈ extremePoints ℝ X)
    (h1 : degreeExcess X w ≤ 1) : degreeExcess X w ≤ 2 * facetExcess X w - degreeExcess X w := by
  have hα := hX.degreeExcess_nonneg h4 hw
  have hβ := hX.facetExcess_nonneg h4 hw
  by_cases h0 : degreeExcess X w = 0
  · omega
  · obtain ⟨Y, hY, hdY, hcard, -, hf2⟩ := hX.exists_vertexFigure_labels h4 hw
    have h5 : (extremePoints ℝ Y).ncard = 5 := by omega
    obtain ⟨hf, -⟩ := hY.five_vertex_counts hdY h5
    generalize Nat.card {H : Face Y // H.rank = 2} = a at hf
    generalize Nat.card {H : Face Y // H.rank = 3} = b at hf hf2
    omega

/-- **Charge two, all excesses at most one** (`lem:local-charge-two`, last case): if every
`α_w ≤ 1` in a four-polytope of charge `2`, then `z ∈ {2, 3, 6}`. -/
theorem flagDefect_eq_of_charge_eq_two_of_degreeExcess_le_one (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2)
    (h1 : ∀ w ∈ extremePoints ℝ X, degreeExcess X w ≤ 1) :
    flagDefect X = 2 ∨ flagDefect X = 3 ∨ flagDefect X = 6 := by
  have hup : flagDefect X ≤ 3 ∨ flagDefect X = 6 := by
    rcases hX.flagDefect_le_three_or_of_charge_eq_two h4 hu with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hlow : 4 ≤ 2 * flagDefect X := by
    have hsum : ∑ w ∈ hX.extremePoints_finite.toFinset, degreeExcess X w ≤
        ∑ w ∈ hX.extremePoints_finite.toFinset, (2 * facetExcess X w - degreeExcess X w) :=
      Finset.sum_le_sum fun w hw ↦ by
        have hw' := (hX.extremePoints_finite.mem_toFinset).1 hw
        exact degreeExcess_le_two_mul_facetExcess_sub hX h4 hw' (h1 w hw')
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hX.sum_degreeExcess h4,
      hX.sum_facetExcess h4] at hsum
    omega
  omega

end PolytopeSet

end KalaiD5
