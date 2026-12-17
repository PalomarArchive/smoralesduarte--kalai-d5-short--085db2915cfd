module

public import KalaiD5.Short.IntrinsicPolarSignature
public import KalaiD5.Counting.LocalBounds
public import KalaiD5.Counting.RidgeMoments
public import KalaiD5.Counting.SlackBudget
public import KalaiD5.LocalGeometry.EdgeDefect
public import KalaiD5.LocalGeometry.SimpleTetrahedron
public import KalaiD5.Rigidity.StressDimension

@[expose] public section

/-!
# Four-polytopes with at most ten vertices have at most six facets (simple, `g > u`, `g = u > 0`)

Blueprint nodes `lem:polar-quadratic`, `lem:four-small-simple`, `lem:four-small-few-facets`;
manuscript `kalai_d5_reduced.tex` L60, L68, L87–L96.

For a four-dimensional polytope `X` write `v = vertexSurplus X = f₀ - 5`,
`e = facetSurplus X = f₃ - 5`, `u = charge X`, `g = toricG2 X`, `z = flagDefect X`, all in `ℤ`.

* `PolytopeSet.four_mul_toricG2_sub_charge_le` (`lem:polar-quadratic`):
  `4 (g - u) ≤ 2 (f₀ - 8 - u) + (f₃ - 7)(f₃ - 8)`. It is the quadratic bound
  `four_mul_toricG2_le_of_finrank_eq_four` applied to an intrinsic polar `Y` of `X`, with the
  signature of `Y` read off from that of `X` (`IsIntrinsicPolar.vertexSurplus_eq`,
  `charge_eq`, `toricG2_eq`).
* `PolytopeSet.three_mul_facetSurplus_eq_of_charge_eq_zero` and
  `PolytopeSet.facetSurplus_le_one_of_charge_eq_zero` (`lem:four-small-simple`): for simple `X`,
  `3 f₃ = f₀ + 10 - g`, and `f₃ ≤ 6` if `f₀ ≤ 10`.
* `PolytopeSet.facetSurplus_le_one_of_charge_lt_toricG2` (case (A), `g > u`) and
  `PolytopeSet.facetSurplus_le_one_of_toricG2_eq_charge` (case (B), `g = u > 0` and `f₀ ≤ 9`)
  (`lem:four-small-few-facets`): if `f₀ ≤ 10` then `f₃ ≤ 6`. Both go through a private integer
  lemma `facetSurplus_le_one_aux` that contains clauses (a)–(d) of the blueprint proof.

No dimension-five argument is used here.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- **The polar quadratic bound** (`lem:polar-quadratic`): for a four-polytope `X`,
`4 (g - u) ≤ 2 (f₀ - 8 - u) + (f₃ - 7)(f₃ - 8)`, in `ℤ`, with `f₀ - 8 = v - 3` and
`f₃ - 7 = e - 2`. It is the quadratic bound for an intrinsic polar of `X`. -/
theorem four_mul_toricG2_sub_charge_le (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    4 * (toricG2 X - charge X) ≤
      2 * (vertexSurplus X - 3 - charge X) + (facetSurplus X - 2) * (facetSurplus X - 3) := by
  obtain ⟨Y, hY⟩ := hX.exists_isIntrinsicPolar h4
  have h4Y := (hY.finrank_eq hX).2.trans h4
  have h := hY.polytopeSet.four_mul_toricG2_le_of_finrank_eq_four h4Y
  rw [hY.toricG2_eq hX h4, hY.charge_eq hX h4, hY.vertexSurplus_eq hX h4] at h
  linarith

/-- **Simple four-polytopes** (`lem:four-small-simple`): if `u = 0` then `3 f₃ = f₀ + 10 - g`,
i.e. `3 e = v - g`. -/
theorem three_mul_facetSurplus_eq_of_charge_eq_zero (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 0) :
    3 * facetSurplus X = vertexSurplus X - toricG2 X := by
  have hz := hX.flagDefect_eq_zero_of_charge_eq_zero h4 hu
  have hg := hX.toricG2_eq_of_finrank_eq_four h4
  rw [hz, hu] at hg
  linarith

/-- **Simple four-polytopes with at most ten vertices have at most six facets**
(`lem:four-small-simple`): if `u = 0` and `f₀ ≤ 10` then `f₃ ≤ 6`. -/
theorem facetSurplus_le_one_of_charge_eq_zero (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 0) (hv : vertexSurplus X ≤ 5) :
    facetSurplus X ≤ 1 := by
  have h3 := hX.three_mul_facetSurplus_eq_of_charge_eq_zero h4 hu
  have hg := hX.toricG2_nonneg (by omega)
  omega

/-- The integer arithmetic of `lem:four-small-few-facets` (clauses (a)–(d)): with `v = f₀ - 5`,
`e = f₃ - 5`, from the local inequalities and the polar quadratic bound, either `g > u` or
(`g = u > 0` and `f₀ ≤ 9`) together with `f₀ ≤ 10` gives `f₃ ≤ 6`. -/
private theorem facetSurplus_le_one_aux (v e u g z : ℤ) (hv0 : 0 ≤ v) (hv5 : v ≤ 5) (hu : 0 ≤ u)
    (hg : 0 ≤ g) (hz0 : 0 ≤ z) (hz3 : z ≤ 3 * u) (hz1 : u = 1 → z ≤ 1)
    (hge : g = v - 3 * e + z + u) (hq : 4 * g ≤ 2 * u + v ^ 2 - 3 * v)
    (hp : 4 * (g - u) ≤ 2 * (v - 3 - u) + (e - 2) * (e - 3))
    (hcase : u < g ∨ (g = u ∧ 0 < u ∧ v ≤ 4)) : e ≤ 1 := by
  by_contra hne
  have hne : 2 ≤ e := by omega
  -- (a): `g - u ≥ f₀ - 9`
  have ha : g - u ≥ v - 4 := by omega
  -- (b): `f₀ ∈ {9, 10}`, `u ≤ 3`
  have hv : v = 4 ∨ v = 5 := by
    by_contra hv
    have hv' : v ≤ 3 := by omega
    interval_cases v <;> omega
  have hu3 : u ≤ 3 := by rcases hv with rfl | rfl <;> norm_num at hq <;> omega
  -- (c): `3 f₃ ≤ 19 + 3 u`
  have he4 : e ≤ 4 := by omega
  -- (d): finite case check
  interval_cases u <;> interval_cases e <;> rcases hv with rfl | rfl <;> omega

/-- The common hypotheses of cases (A) and (B) of `lem:four-small-few-facets`, as a private
statement: `f₀ ≤ 10` and either `g > u`, or `g = u > 0` and `f₀ ≤ 9`; then `f₃ ≤ 6`. -/
private theorem facetSurplus_le_one_of_charge_lt_toricG2_or_toricG2_eq_charge (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv5 : vertexSurplus X ≤ 5)
    (hcase : charge X < toricG2 X ∨
      (toricG2 X = charge X ∧ 0 < charge X ∧ vertexSurplus X ≤ 4)) :
    facetSurplus X ≤ 1 :=
  facetSurplus_le_one_aux _ _ _ _ _ (hX.vertexSurplus_nonneg h4) hv5
    (hX.charge_nonneg_of_finrank_eq_four h4) (hX.toricG2_nonneg (by omega))
    (hX.flagDefect_nonneg h4) (hX.flagDefect_le_three_mul_charge h4)
    (hX.flagDefect_le_one_of_charge_eq_one h4) (hX.toricG2_eq_of_finrank_eq_four h4)
    (hX.four_mul_toricG2_le_of_finrank_eq_four h4) (hX.four_mul_toricG2_sub_charge_le h4) hcase

/-- **At most six facets when `g > u`** (`lem:four-small-few-facets`, case (A)): if `f₀ ≤ 10` and
`u < g` then `f₃ ≤ 6`. -/
theorem facetSurplus_le_one_of_charge_lt_toricG2 (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X ≤ 5)
    (hug : charge X < toricG2 X) : facetSurplus X ≤ 1 :=
  hX.facetSurplus_le_one_of_charge_lt_toricG2_or_toricG2_eq_charge h4 hv (Or.inl hug)

/-- **At most six facets when `g = u > 0` on at most nine vertices**
(`lem:four-small-few-facets`, case (B)): if `f₀ ≤ 9`, `g = u` and `0 < u` then `f₃ ≤ 6`. -/
theorem facetSurplus_le_one_of_toricG2_eq_charge (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X ≤ 4)
    (hg : toricG2 X = charge X) (hu : 0 < charge X) : facetSurplus X ≤ 1 :=
  hX.facetSurplus_le_one_of_charge_lt_toricG2_or_toricG2_eq_charge h4 (by omega)
    (Or.inr ⟨hg, hu, hv⟩)

end PolytopeSet

end KalaiD5
