module

public import KalaiD5.Geometry.PolarPolytope
public import KalaiD5.Geometry.SlabSection
public import KalaiD5.Geometry.HyperplaneSection.Count
public import KalaiD5.Recognition.Factor

@[expose] public section

/-!
# A polar cut by a slab, and its central hyperplane section

Blueprint node `lem:hyp-polar-fibre`, clause (d) (chapter `hyperplane.tex`, proof of (d)); manuscript
`kalai_d5_reduced.tex` L153–L157 and L175 (the polytopes `K` and `S` over which the roofs are
built). This file is the general part of clause (d); no dimension is fixed.

Setting: `W` a finite-dimensional real vector space, `R ⊆ W` a polytope centred at `0` having `0` as a
core point, `a ∈ W`, `c > 0`. Written inline: `K = polar R ∩ {h | |h a| ≤ c}`; it is the polar of
`conv (R ∪ {±a / c})`, which is not needed.

Main results:
* `PolytopeSet.polar_inter_abs_le_spec`: `K` is a polytope centred at `0`, full-dimensional, with
  `0` as a core point;
* `PolytopeSet.polar_inter_abs_le_inter_ker_spec`: for `a ≠ 0`, `S = K ∩ {h | h a = 0}` is a polytope
  centred at `0` whose vector span is `ker (eval a)`, of dimension `finrank W - 1`.
-/

open Set Module

namespace KalaiD5

namespace PolytopeSet

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- **Clause (d), general part: the polar cut by a slab.** `K = R° ∩ {|h a| ≤ c}` is a polytope
centred at `0`, full-dimensional, and `0` is a core point of `K`. -/
theorem polar_inter_abs_le_spec {R : Set W} (hR : PolytopeSet R) (hc : CentralAt 0 R)
    (hcore : ∀ x : W, ∃ τ : ℝ, 0 < τ ∧ τ • x ∈ R) (a : W) {c : ℝ} (hc0 : 0 < c) :
    PolytopeSet (polar R ∩ {h : Module.Dual ℝ W | |h a| ≤ c}) ∧
      CentralAt 0 (polar R ∩ {h : Module.Dual ℝ W | |h a| ≤ c}) ∧
      FullDim (polar R ∩ {h : Module.Dual ℝ W | |h a| ≤ c}) ∧
      ∀ h : Module.Dual ℝ W, ∃ τ : ℝ, 0 < τ ∧
        τ • h ∈ polar R ∩ {h : Module.Dual ℝ W | |h a| ≤ c} := by
  have hpol : PolytopeSet (polar R) := hR.polytopeSet_polar hcore
  have hK : PolytopeSet (polar R ∩ {h : Module.Dual ℝ W | |h a| ≤ c}) := by
    have := polytopeSet_inter_slab (g := Module.Dual.eval ℝ W a) (δ₁ := -c) (δ₂ := c) hpol
    convert this using 2
    ext h
    simp [abs_le]
  have hcentre : CentralAt 0 (polar R ∩ {h : Module.Dual ℝ W | |h a| ≤ c}) := by
    intro h hh
    refine ⟨centralAt_polar hc h hh.1, ?_⟩
    have : AffineEquiv.pointReflection ℝ (0 : Module.Dual ℝ W) h = -h := by
      simp [Equiv.pointReflection_apply]
    rw [this]
    simpa using hh.2
  have hcoreK : ∀ h : Module.Dual ℝ W, ∃ τ : ℝ, 0 < τ ∧
      τ • h ∈ polar R ∩ {h : Module.Dual ℝ W | |h a| ≤ c} := by
    intro h
    obtain ⟨τ, hτ, hτh⟩ := PolytopeSet.core_polar hR h
    set u : Module.Dual ℝ W := τ • h with hu
    set m : ℝ := min 1 (c / (1 + |u a|)) with hm
    have hm0 : 0 < m := lt_min one_pos (by positivity)
    have hm1 : m ≤ 1 := min_le_left _ _
    have hm2 : m ≤ c / (1 + |u a|) := min_le_right _ _
    have hmu : (m * τ) • h = m • u := by rw [hu, smul_smul]
    refine ⟨m * τ, by positivity, ?_, ?_⟩
    · rw [hmu]
      exact (convex_polar R).smul_mem_of_zero_mem (zero_mem_polar R) hτh ⟨hm0.le, hm1⟩
    · rw [hmu]
      show |(m • u) a| ≤ c
      rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hm0]
      have h3 : m * (1 + |u a|) ≤ c := by
        calc m * (1 + |u a|) ≤ c / (1 + |u a|) * (1 + |u a|) :=
              mul_le_mul_of_nonneg_right hm2 (by positivity)
          _ = c := div_mul_cancel₀ _ (by positivity)
      nlinarith [abs_nonneg (u a)]
  refine ⟨hK, hcentre, ?_, hcoreK⟩
  have h0 : (0 : Module.Dual ℝ W) ∈ polar R ∩ {h : Module.Dual ℝ W | |h a| ≤ c} :=
    ⟨zero_mem_polar R, by simpa using hc0.le⟩
  exact (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
    ⟨0, h0⟩).2 (vectorSpan_eq_top_of_core hcoreK)

/-- **Clause (d), general part: the central section.** For `a ≠ 0`, `S = K ∩ {h a = 0}` is a
polytope centred at `0` whose vector span is `ker (eval a)`, a hyperplane of `W*`: the dimension of
the span is one less than `finrank W`. -/
theorem polar_inter_abs_le_inter_ker_spec {R : Set W} (hR : PolytopeSet R) (hc : CentralAt 0 R)
    (hcore : ∀ x : W, ∃ τ : ℝ, 0 < τ ∧ τ • x ∈ R) (a : W) (ha : a ≠ 0) {c : ℝ} (hc0 : 0 < c) :
    PolytopeSet (polar R ∩ {h : Module.Dual ℝ W | |h a| ≤ c} ∩ {h | h a = 0}) ∧
      CentralAt 0 (polar R ∩ {h : Module.Dual ℝ W | |h a| ≤ c} ∩ {h | h a = 0}) ∧
      vectorSpan ℝ (polar R ∩ {h : Module.Dual ℝ W | |h a| ≤ c} ∩ {h | h a = 0}) =
        LinearMap.ker (Module.Dual.eval ℝ W a) ∧
      finrank ℝ (vectorSpan ℝ (polar R ∩ {h : Module.Dual ℝ W | |h a| ≤ c} ∩ {h | h a = 0})) + 1 =
        finrank ℝ W := by
  obtain ⟨hK, hcK, -, hcoreK⟩ := polar_inter_abs_le_spec hR hc hcore a hc0
  have hspan : vectorSpan ℝ (polar R ∩ {h : Module.Dual ℝ W | |h a| ≤ c} ∩ {h | h a = 0}) =
      LinearMap.ker (Module.Dual.eval ℝ W a) := by
    apply vectorSpan_eq_of_core
    · intro h hh
      exact hh.2
    · intro h hh
      obtain ⟨τ, hτ, hτh⟩ := hcoreK h
      refine ⟨τ, hτ, hτh, ?_⟩
      have : h a = 0 := hh
      show (τ • h) a = 0
      rw [LinearMap.smul_apply, this, smul_zero]
  have hne : Module.Dual.eval ℝ W a ≠ 0 := fun h0 ↦ ha
    ((Module.forall_dual_apply_eq_zero_iff ℝ a).1 fun φ ↦ by
      simpa using LinearMap.congr_fun h0 φ)
  refine ⟨polytopeSet_inter_setOf_eq (g := Module.Dual.eval ℝ W a) (δ := 0) hK,
    hcK.inter_ker (Module.Dual.eval ℝ W a), hspan, ?_⟩
  rw [hspan, Module.Dual.finrank_ker_add_one_of_ne_zero hne, Subspace.dual_finrank_eq]

end PolytopeSet

end KalaiD5
