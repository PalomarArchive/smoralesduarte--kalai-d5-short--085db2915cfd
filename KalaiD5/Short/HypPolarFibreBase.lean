module

public import KalaiD5.Short.HypPolarFibre
public import KalaiD5.Short.PolarSlab
public import KalaiD5.Rigidity.Whiteley

@[expose] public section

/-!
# `K` and `S` in case (iii) of the hyperplane reduction

Blueprint node `lem:hyp-polar-fibre`, clause (d) (chapter `hyperplane.tex`, proof of (d)); manuscript
`kalai_d5_reduced.tex` L153–L157 and L175. The general statements are in `KalaiD5/Short/PolarSlab.lean`;
here they are applied in the four-dimensional space `H`.

Setting: `E` a real vector space with `finrank ℝ E = 5`, `P ⊆ E` a full-dimensional polytope centred
at `0`, `H` a linear hyperplane (`IsCoatom H`) with at most four vertices of `P` outside `H`
(`hM`) whose remaining vertices span `H` (`hspan`); case (iii) of `CentralAt.hyperplane_miss_cases`
supplies `hM` and `hspan`. Written inline, as in `HypPolarFibre.lean`:
`QH = (↑) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ H) ⊆ H`.

Main results:
* `CentralAt.polarFibre_base_spec`: `QH` is a polytope in `H`, centred at `0`, with `0` a core point,
  and `finrank ℝ H = 4`;
* `CentralAt.polarFibre_inter_abs_le_spec`: for `a ∈ H` and `c > 0`, `K_c = QH° ∩ {|h a| ≤ c}` is a
  polytope centred at `0`, full-dimensional, of vector-span dimension `4` (`c = 1 + t` gives `K`; for
  `t < 1`, `c = 1 - t` gives `S`);
* `CentralAt.polarFibre_inter_ker_spec`: for `a ≠ 0`, `K_c ∩ {h a = 0}` is a polytope centred at `0`
  with vector span `ker (eval a)` of dimension `3` (for `t = 1`, `c = 2`, this is `K ∩ ker L = S`).
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {H : Submodule ℝ E}

/-- A coatom of a space of dimension `n + 1` has dimension `n`. -/
private theorem finrank_of_isCoatom [FiniteDimensional ℝ E] (hH : IsCoatom H) :
    finrank ℝ H + 1 = finrank ℝ E := by
  obtain ⟨ζ, hζ⟩ := exists_dual_ker_eq_of_isCoatom hH
  have hne : ζ ≠ 0 := fun h0 ↦ hH.1 (by rw [← hζ, h0, LinearMap.ker_zero])
  have := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rwa [hζ] at this

/-- **Clause (d), base.** The equatorial hull `QH`, seen inside `H`, is a polytope centred at `0`
with `0` as a core point, and `H` has dimension `4`. -/
theorem CentralAt.polarFibre_base_spec (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) :
    PolytopeSet (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
      CentralAt 0 (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
      (∀ y : H, ∃ τ : ℝ, 0 < τ ∧
        τ • y ∈ ((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
      finrank ℝ H = 4 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨hQ, -, hcQ, -, -, hcore, -⟩ :=
    CentralAt.convexHull_extremePoints_inter_spec hP hfull hc h5 hH hM
  rw [hspan] at hcore
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hQ.preimage_of_injective H.subtype.toAffineMap Subtype.val_injective ?_
    intro x hx
    have hsub : convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) ⊆ (H : Set E) :=
      convexHull_min inter_subset_right H.convex
    exact ⟨⟨x, hsub hx⟩, rfl⟩
  · intro x hx
    have h := hcQ _ hx
    have hx' : AffineEquiv.pointReflection ℝ (0 : E) (x : E) = -(x : E) := by
      simp [Equiv.pointReflection_apply]
    have hx'' : AffineEquiv.pointReflection ℝ (0 : H) x = -x := by
      simp [Equiv.pointReflection_apply]
    rw [hx'] at h
    rw [hx'']
    exact h
  · intro y
    obtain ⟨τ, hτ, hτy⟩ := hcore y y.2
    exact ⟨τ, hτ, hτy⟩
  · have := finrank_of_isCoatom hH
    omega

namespace CentralAt

/-- **Clause (d), `K`.** For `a ∈ H` and `c > 0`, `K_c = QH° ∩ {|h a| ≤ c}` is a polytope in `H*`
centred at `0`, full-dimensional, with vector span of dimension `4`. -/
theorem polarFibre_inter_abs_le_spec (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) (a : H) {c : ℝ}
    (hc0 : 0 < c) :
    PolytopeSet (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ c}) ∧
      CentralAt 0 (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ c}) ∧
      FullDim (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ c}) ∧
      finrank ℝ (vectorSpan ℝ (polar (((↑) : H → E) ⁻¹'
        convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ c})) = 4 := by
  obtain ⟨hQ, hcQ, hcore, h4⟩ := CentralAt.polarFibre_base_spec hP hfull hc h5 hH hM hspan
  have : FiniteDimensional ℝ H := Module.finite_of_finrank_pos (by omega)
  obtain ⟨h1, h2, h3, hcoreK⟩ := PolytopeSet.polar_inter_abs_le_spec hQ hcQ hcore a hc0
  refine ⟨h1, h2, h3, ?_⟩
  rw [vectorSpan_eq_top_of_core hcoreK, finrank_top, Subspace.dual_finrank_eq, h4]

/-- **Clause (d), `S`.** For `a ∈ H` nonzero and `c > 0`, the section
`S = QH° ∩ {|h a| ≤ c} ∩ {h a = 0}` is a polytope centred at `0` whose vector span is
`ker (eval a)`, of dimension `3`. -/
theorem polarFibre_inter_ker_spec (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) (a : H) (ha : a ≠ 0)
    {c : ℝ} (hc0 : 0 < c) :
    PolytopeSet (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ c} ∩ {h | h a = 0}) ∧
      CentralAt 0 (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ c} ∩ {h | h a = 0}) ∧
      vectorSpan ℝ (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ c} ∩ {h | h a = 0}) =
        LinearMap.ker (Module.Dual.eval ℝ H a) ∧
      finrank ℝ (vectorSpan ℝ (polar (((↑) : H → E) ⁻¹'
        convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ c} ∩ {h | h a = 0})) = 3 := by
  obtain ⟨hQ, hcQ, hcore, h4⟩ := CentralAt.polarFibre_base_spec hP hfull hc h5 hH hM hspan
  have : FiniteDimensional ℝ H := Module.finite_of_finrank_pos (by omega)
  obtain ⟨h1, h2, h3, h6⟩ := PolytopeSet.polar_inter_abs_le_inter_ker_spec hQ hcQ hcore a ha hc0
  exact ⟨h1, h2, h3, by omega⟩

end CentralAt

end KalaiD5
