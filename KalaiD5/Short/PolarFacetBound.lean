module

public import KalaiD5.Short.Basic
public import KalaiD5.Counting.SlackBudget
public import KalaiD5.Counting.DegreeBounds
public import KalaiD5.Geometry.FaceInputs
public import KalaiD5.Geometry.HyperplaneSection.FacetBound

@[expose] public section

/-!
# The polar facet bound

Blueprint node `lem:polar-facet-bound`; manuscript `kalai_d5_reduced.tex` L352–L355.

With `f_i(Z) = Nat.card {G : Face Z // G.rank = i + 1}` and `f_0(Z) = (extremePoints ℝ Z).ncard`:

* `PolytopeSet.ncard_extremePoints_add_charge_le_of_natCard_facets_le_six` (clause (b)): a
  four-polytope `X` with `f_3 ≤ 6` has `f_3 ∈ {5, 6}`, `f_0 + u = f_2 - f_3 ≤ 4 f_3 - 15`
  (`u = charge X = f_1 - 2 f_0`), and for `f_3 = 5` it is a simplex-like count `f_0 = 5`, `u = 0`,
  `f_2 = 10`;
* `CentralAt.facet_polar_spec` (clause (a)): a facet `F` of `polar P` is a four-polytope with
  `2 f_0(F) ≤ f_4(P)`;
* `CentralAt.facet_polar_bound_of_le_twenty_two` (clause (c)): if `f_4(P) ≤ 22`, then
  `f_0(F) ≤ 11` and `f_0(F) ≤ 4 f_3(F) - 15`.

The reading of (a) in terms of `P` is in `KalaiD5/Short/PolarVertexFacets.lean`:
`CentralAt.existsUnique_vertex_of_facet_polar` (every facet `F` of `polar P` is
`{ℓ ∈ polar P | ℓ v = 1}` for a unique vertex `v` of `P`) and `CentralAt.facet_polar_vertex_spec`
(for a vertex `v`, that set is a facet of rank `5` whose number of vertices `f_0(F)` is the number of
facets of `P` through `v`, and whose number of facets (rank `4`) is the number of edges (rank `2`)
of `P` through `v`). All subtractions are in `ℤ`.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Clause (b)**: a four-polytope with at most six facets has five or six facets, and
`f_0 + u = f_2 - f_3 ≤ 4 f_3 - 15`; with five facets it has five vertices, charge `0`, ten
two-faces. -/
theorem PolytopeSet.ncard_extremePoints_add_charge_le_of_natCard_facets_le_six {X : Set E}
    (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h6 : Nat.card {G : Face X // G.rank = 4} ≤ 6) :
    (Nat.card {G : Face X // G.rank = 4} = 5 ∨ Nat.card {G : Face X // G.rank = 4} = 6) ∧
      ((extremePoints ℝ X).ncard : ℤ) + charge X =
        (Nat.card {G : Face X // G.rank = 3} : ℤ) - Nat.card {G : Face X // G.rank = 4} ∧
      ((extremePoints ℝ X).ncard : ℤ) + charge X ≤
        4 * (Nat.card {G : Face X // G.rank = 4} : ℤ) - 15 ∧
      (Nat.card {G : Face X // G.rank = 4} = 5 →
        (extremePoints ℝ X).ncard = 5 ∧ charge X = 0 ∧
          Nat.card {G : Face X // G.rank = 3} = 10) := by
  have hne : X.Nonempty := nonempty_iff_ne_empty.2 fun h0 ↦ by
    rw [h0, vectorSpan_empty, finrank_bot] at h4
    omega
  have hE := hX.euler_four h4
  have hv := hX.natCard_rank_eq_one
  have hR := hX.natCard_ridges_le_choose (k := 2) h4
  have h0 := hX.finrank_vectorSpan_add_one_le_ncard hne
  have hu := hX.charge_nonneg_of_finrank_eq_four h4
  have hcharge : charge X = (Nat.card {G : Face X // G.rank = 2} : ℤ) -
      2 * ((extremePoints ℝ X).ncard : ℤ) := rfl
  rw [h4] at h0
  simp only [Nat.reduceAdd] at hR
  rw [hv] at hE
  rw [hcharge] at hu ⊢
  generalize Nat.card {G : Face X // G.rank = 4} = f3 at *
  generalize Nat.card {G : Face X // G.rank = 3} = f2 at *
  generalize Nat.card {G : Face X // G.rank = 2} = f1 at *
  generalize (extremePoints ℝ X).ncard = f0 at *
  have hf3 : f3 ≤ 6 := h6
  interval_cases f3 <;> simp only [Nat.choose] at hR <;> omega

namespace CentralAt

variable {P : Set E}

/-- **Clause (a)**: for `P` satisfying the standing hypotheses (P) and a facet `F` of `polar P`,
`F` is a four-polytope and `2 f_0(F) ≤ f_4(P)`. -/
theorem facet_polar_spec (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (F : Face (polar P)) (hF : F.rank = 5) :
    finrank ℝ (vectorSpan ℝ (F : Set (Module.Dual ℝ E))) = 4 ∧
      2 * (extremePoints ℝ (F : Set (Module.Dual ℝ E))).ncard ≤
        Nat.card {G : Face P // G.rank = 5} := by
  obtain ⟨hQ, hQfull, hQc, hQ5⟩ := CentralAt.polar_standing hP hfull hc h5
  refine ⟨Face.finrank_vectorSpan_of_rank_eq_add_one F (k := 4) hF, ?_⟩
  have hne : (polar P).Nonempty := hQfull.nonempty
  have hFne : (F : Set (Module.Dual ℝ E)) ≠ polar P := fun h ↦ by
    have htop := Face.rank_mk_self hQ hne
    rw [hQfull.finrank_vectorSpan_eq_five hQ5] at htop
    have : F = (⟨polar P, IsFaceOf.self hQ.convex⟩ : Face (polar P)) := SetLike.coe_injective h
    rw [this, htop] at hF
    omega
  have h1 := two_mul_ncard_extremePoints_le_of_isFaceOf hQ hQc F.isFaceOf hFne
  have h2 : (extremePoints ℝ (polar P)).ncard = Nat.card {G : Face P // G.rank = 5} := by
    rw [← hQ.natCard_rank_eq_one]
    exact natCard_rank_polar_eq hP hfull hc h5 (j := 5) (k := 1) (by omega)
  rw [← h2]
  exact h1

/-- **Clause (c)**: if moreover `f_4(P) ≤ 22`, every facet `F` of `polar P` has `f_0(F) ≤ 11` and
`f_0(F) ≤ 4 f_3(F) - 15`. -/
theorem facet_polar_bound_of_le_twenty_two (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (F : Face (polar P)) (hF : F.rank = 5)
    (h22 : Nat.card {G : Face P // G.rank = 5} ≤ 22) :
    (extremePoints ℝ (F : Set (Module.Dual ℝ E))).ncard ≤ 11 ∧
      ((extremePoints ℝ (F : Set (Module.Dual ℝ E))).ncard : ℤ) ≤
        4 * (Nat.card {G : Face (F : Set (Module.Dual ℝ E)) // G.rank = 4} : ℤ) - 15 := by
  obtain ⟨hQ, -, -, -⟩ := CentralAt.polar_standing hP hfull hc h5
  obtain ⟨h4, hhalf⟩ := facet_polar_spec hP hfull hc h5 F hF
  have h11 : (extremePoints ℝ (F : Set (Module.Dual ℝ E))).ncard ≤ 11 := by
    have hhalf' : 2 * (extremePoints ℝ (F : Set (Module.Dual ℝ E))).ncard ≤
        Nat.card {G : Face P // G.rank = 5} := hhalf
    omega
  refine ⟨h11, ?_⟩
  have hFP : PolytopeSet (F : Set (Module.Dual ℝ E)) := F.isFaceOf.polytopeSet hQ
  by_cases h6 : Nat.card {G : Face (F : Set (Module.Dual ℝ E)) // G.rank = 4} ≤ 6
  · obtain ⟨-, -, hb, -⟩ :=
      hFP.ncard_extremePoints_add_charge_le_of_natCard_facets_le_six h4 h6
    have hu := hFP.charge_nonneg_of_finrank_eq_four h4
    omega
  · have : (11 : ℤ) ≤ 4 * (Nat.card {G : Face (F : Set (Module.Dual ℝ E)) // G.rank = 4} : ℤ) - 15 := by
      omega
    have h11' : ((extremePoints ℝ (F : Set (Module.Dual ℝ E))).ncard : ℤ) ≤ 11 := by exact_mod_cast h11
    omega

end CentralAt

end KalaiD5
