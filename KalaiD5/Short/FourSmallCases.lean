module

public import KalaiD5.Short.FourSmall
public import KalaiD5.Geometry.PyrModelPyramid
public import KalaiD5.LocalGeometry.ProductTypeFaces
public import KalaiD5.LocalGeometry.StressPrices
public import KalaiD5.LocalGeometry.TenVertexStressPrice
public import KalaiD5.LocalGeometry.VertexCharge

@[expose] public section

/-!
# The case analysis for four-polytopes on at most ten vertices

Blueprint nodes `lem:pyramid-simple`, `lem:four-small-conclusions` (clauses (a), (b)),
`lem:prism-product-ug` and `lem:four-small`; manuscript `kalai_d5_reduced.tex` L87–L103.

For a four-polytope `X` (`PolytopeSet X`, `finrank ℝ (vectorSpan ℝ X) = 4`, in an arbitrary real
vector space) "simple" is `charge X = 0` and "pyramid" is `∃ R a, IsPyramid X R a`.

* `IsPyramid.combEquiv_simplexModel_of_charge_eq_zero` (`lem:pyramid-simple`, last sentence): a
  simple four-dimensional pyramid has `e = 0` and the type of a simplex.
* `PolytopeSet.combEquiv_cases_of_facetSurplus_le_one` (the trichotomy `(∗)` of
  `lem:four-small-conclusions`): `e ≤ 1` leaves a simplex, a pyramid with `(u, g) = (1, 0)`,
  `Δ₃ × Δ₁` with `(u, g) = (0, 0)` or `Δ₂ × Δ₂` with `(u, g) = (0, 1)`.
* `PolytopeSet.charge_eq_zero_iff_combEquiv` (`lem:four-small-conclusions` (a)): for `f₀ ≤ 10`, `X`
  is simple iff it has the type of a simplex, `Δ₃ × Δ₁` or `Δ₂ × Δ₂`.
* `PolytopeSet.combEquiv_triangleProduct_of_charge_lt_toricG2` (`lem:four-small-conclusions` (b)):
  for `f₀ ≤ 10`, `u < g` forces the type of `Δ₂ × Δ₂`.

Clauses (c), (d) of `lem:four-small-conclusions` are the existing
`PolytopeSet.toricG2_le_charge_sub_one_of_nine` and `PolytopeSet.toricG2_le_charge_of_ten`;
`lem:prism-product-ug` is the existing `CombEquiv.signature_simplex`, `signature_typeA`,
`signature_typeD`, `typeA_faces`, `typeD_faces`.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- **A simple four-dimensional pyramid is a simplex** (`lem:pyramid-simple`, last sentence): if
`X` is a pyramid of dimension four with `charge X = 0`, then `facetSurplus X = 0` and `X` has the
type of `simplexModel 4`. -/
theorem IsPyramid.combEquiv_simplexModel_of_charge_eq_zero {R : Set E} {a : E}
    (h : IsPyramid X R a) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 0) :
    facetSurplus X = 0 ∧ CombEquiv X (simplexModel 4) := by
  have he : facetSurplus X = 0 := by
    rw [← h.charge_eq_facetSurplus h4, hu]
  have hne : X.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at h4
    omega
  refine ⟨he, (h.polytopeSet_self.combEquiv_simplexModel_of_natCard_facets hne h4 ?_).1⟩
  simp only [facetSurplus] at he
  omega

namespace PolytopeSet

/-- **The trichotomy `(∗)`** (`lem:four-small-conclusions`): a four-polytope with at most six
facets is combinatorially a simplex (`u = g = 0`), or a pyramid with six facets (`u = 1`, `g = 0`),
or combinatorially `Δ₃ × Δ₁` (`u = g = 0`) or `Δ₂ × Δ₂` (`u = 0`, `g = 1`). -/
theorem combEquiv_cases_of_facetSurplus_le_one (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (he : facetSurplus X ≤ 1) :
    (CombEquiv X (simplexModel 4) ∧ charge X = 0 ∧ toricG2 X = 0) ∨
    (facetSurplus X = 1 ∧ (∃ (R : Set E) (a : E), IsPyramid X R a) ∧ charge X = 1 ∧
      toricG2 X = 0) ∨
    (CombEquiv X (simplexModel 3 ×ˢ simplexModel 1) ∧ charge X = 0 ∧ toricG2 X = 0) ∨
    (CombEquiv X (simplexModel 2 ×ˢ simplexModel 2) ∧ charge X = 0 ∧ toricG2 X = 1) := by
  have he0 := hX.facetSurplus_nonneg h4
  have hne : X.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at h4
    omega
  rcases (by omega : facetSurplus X = 0 ∨ facetSurplus X = 1) with h0 | h1
  · -- five facets: a simplex
    have hS := (hX.combEquiv_simplexModel_of_natCard_facets hne h4 (by
      simp only [facetSurplus] at h0
      omega)).1
    obtain ⟨-, -, hu, -, -, hg⟩ := CombEquiv.signature_simplex hX h4 hS
    exact Or.inl ⟨hS, hu, hg⟩
  · by_cases hp : ∃ (R : Set E) (a : E), IsPyramid X R a
    · obtain ⟨R, a, hRa⟩ := hp
      exact Or.inr (Or.inl ⟨h1, ⟨R, a, hRa⟩, by rw [hRa.charge_eq_facetSurplus h4, h1],
        hRa.toricG2_eq_zero h4⟩)
    · push Not at hp
      rcases hX.combEquiv_of_natCard_facets_eq_six_of_not_isPyramid h4 (by
        simp only [facetSurplus] at h1
        omega) hp with hA | hD
      · obtain ⟨-, -, hu, -, -, hg⟩ := CombEquiv.signature_typeA hX h4 hA
        exact Or.inr (Or.inr (Or.inl ⟨hA, hu, hg⟩))
      · obtain ⟨-, -, hu, -, -, hg⟩ := CombEquiv.signature_typeD hX h4 hD
        exact Or.inr (Or.inr (Or.inr ⟨hD, hu, hg⟩))

/-- **Simple four-polytopes on at most ten vertices** (`lem:four-small-conclusions` (a)): if
`f₀ ≤ 10`, then `X` is simple iff it is combinatorially a simplex, `Δ₃ × Δ₁` or `Δ₂ × Δ₂`. -/
theorem charge_eq_zero_iff_combEquiv (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X ≤ 5) :
    charge X = 0 ↔ CombEquiv X (simplexModel 4) ∨ CombEquiv X (simplexModel 3 ×ˢ simplexModel 1) ∨
      CombEquiv X (simplexModel 2 ×ˢ simplexModel 2) := by
  constructor
  · intro hu
    have he := hX.facetSurplus_le_one_of_charge_eq_zero h4 hu hv
    rcases hX.combEquiv_cases_of_facetSurplus_le_one h4 he with
      ⟨hS, -⟩ | ⟨-, -, hu1, -⟩ | ⟨hA, -⟩ | ⟨hD, -⟩
    · exact Or.inl hS
    · omega
    · exact Or.inr (Or.inl hA)
    · exact Or.inr (Or.inr hD)
  · rintro (hS | hA | hD)
    · exact (CombEquiv.signature_simplex hX h4 hS).2.2.1
    · exact (CombEquiv.signature_typeA hX h4 hA).2.2.1
    · exact (CombEquiv.signature_typeD hX h4 hD).2.2.1

/-- **Excess stress forces the triangle product** (`lem:four-small-conclusions` (b)): if `f₀ ≤ 10`
and `u < g`, then `X` is combinatorially `Δ₂ × Δ₂`. -/
theorem combEquiv_triangleProduct_of_charge_lt_toricG2 (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X ≤ 5)
    (hug : charge X < toricG2 X) : CombEquiv X (simplexModel 2 ×ˢ simplexModel 2) := by
  have he := hX.facetSurplus_le_one_of_charge_lt_toricG2 h4 hv hug
  rcases hX.combEquiv_cases_of_facetSurplus_le_one h4 he with
    ⟨-, hu, hg⟩ | ⟨-, -, hu, hg⟩ | ⟨-, hu, hg⟩ | ⟨hD, -⟩
  · omega
  · omega
  · omega
  · exact hD

end PolytopeSet

end KalaiD5
