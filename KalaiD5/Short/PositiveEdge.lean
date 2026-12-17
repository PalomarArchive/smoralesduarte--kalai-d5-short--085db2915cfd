module

public import KalaiD5.Geometry.VertexStar
public import KalaiD5.Geometry.PolarPolytope

@[expose] public section

/-!
# Two vertices on the positive side of a functional give an edge on that side

Blueprint node `lem:hyp-internal-ridge`, clause (a) (chapter `hyperplane.tex`); manuscript
`kalai_d5_reduced.tex` L196–L197.

* `PolytopeSet.exists_isEdge_of_pos`: if a polytope `Q` has two distinct vertices on which a linear
  functional `μ` is positive, then `Q` has an edge both of whose endpoints have `μ > 0`.
  The proof perturbs `μ` to `μ + ε ν` with `ν` separating the vertex `φ₁` of least positive
  `μ`-value from another one, and uses `PolytopeSet.exists_isEdge_lt` at `φ₁`.
* `PolytopeSet.exists_isEdge_polar_of_apply_pos`: the instance `Q = P°`, `μ = eval e` used in the
  blueprint.
-/

namespace KalaiD5

namespace PolytopeSet

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- (a) If `u ≠ u'` are vertices of a polytope `Q` with `0 < μ u` and `0 < μ u'`, then `Q` has an
edge `[φ, φ']` with `0 < μ φ` and `0 < μ φ'`. -/
theorem exists_isEdge_of_pos {Q : Set E} (hQ : PolytopeSet Q) (μ : Module.Dual ℝ E) {u u' : E}
    (hu : u ∈ Set.extremePoints ℝ Q) (hu' : u' ∈ Set.extremePoints ℝ Q) (huu' : u ≠ u')
    (hμu : 0 < μ u) (hμu' : 0 < μ u') :
    ∃ φ φ', IsEdge Q φ φ' ∧ 0 < μ φ ∧ 0 < μ φ' := by
  have hfin := hQ.extremePoints_finite
  have hSfin : {x | x ∈ Set.extremePoints ℝ Q ∧ 0 < μ x}.Finite := hfin.subset fun x hx ↦ hx.1
  -- a vertex `φ₁` of least positive `μ`-value
  obtain ⟨φ₁, ⟨hφ₁, hμφ₁⟩, hmin⟩ := Set.exists_min_image _ μ hSfin ⟨u, hu, hμu⟩
  -- a second positive vertex `φ₂ ≠ φ₁`
  obtain ⟨φ₂, hφ₂, hμφ₂, hne⟩ : ∃ φ₂, φ₂ ∈ Set.extremePoints ℝ Q ∧ 0 < μ φ₂ ∧ φ₂ ≠ φ₁ := by
    by_cases h : u = φ₁
    · exact ⟨u', hu', hμu', fun h' ↦ huu' (h.trans h'.symm)⟩
    · exact ⟨u, hu, hμu, h⟩
  have hle : μ φ₁ ≤ μ φ₂ := hmin φ₂ ⟨hφ₂, hμφ₂⟩
  -- a functional `ν` with `ν φ₁ < ν φ₂`
  obtain ⟨ν, hν⟩ : ∃ ν : Module.Dual ℝ E, ν φ₁ < ν φ₂ := by
    have : φ₂ - φ₁ ≠ 0 := sub_ne_zero.2 hne
    obtain ⟨ν, hν⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℝ (φ₂ - φ₁)).1 this)
    rw [map_sub] at hν
    rcases lt_or_gt_of_ne (sub_ne_zero.1 hν) with h | h
    · exact ⟨-ν, by simpa using h⟩
    · exact ⟨ν, h⟩
  -- `ε > 0` with `ε |ν v - ν φ₁| < μ φ₁` for every vertex `v`
  obtain ⟨ε, hε, hεv⟩ : ∃ ε : ℝ, 0 < ε ∧
      ∀ v ∈ Set.extremePoints ℝ Q, ε * |ν v - ν φ₁| < μ φ₁ := by
    set M : ℝ := ∑ v ∈ hfin.toFinset, |ν v - ν φ₁| + 1 with hM
    have hM0 : 0 < M := by
      have : 0 ≤ ∑ v ∈ hfin.toFinset, |ν v - ν φ₁| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    refine ⟨μ φ₁ / M, div_pos hμφ₁ hM0, fun v hv ↦ ?_⟩
    have h1 : |ν v - ν φ₁| ≤ ∑ v ∈ hfin.toFinset, |ν v - ν φ₁| :=
      Finset.single_le_sum (f := fun v ↦ |ν v - ν φ₁|) (fun _ _ ↦ abs_nonneg _)
        ((Set.Finite.mem_toFinset hfin).2 hv)
    have h2 : |ν v - ν φ₁| < M := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hM0]
    exact mul_lt_mul_of_pos_left h2 hμφ₁
  -- the perturbed functional
  have hlt : (μ + ε • ν) φ₁ < (μ + ε • ν) φ₂ := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    nlinarith
  obtain ⟨w, hedge, hw⟩ := hQ.exists_isEdge_lt hφ₁ (μ + ε • ν) hφ₂ hlt
  have hwQ := hedge.mem_extremePoints_right
  have := hεv w hwQ
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hw
  refine ⟨φ₁, w, hedge, hμφ₁, ?_⟩
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self (ν w - ν φ₁)) hε.le
  nlinarith

end PolytopeSet

/-- (a) for the polar: if `P` is a polytope with core point `0` and `φ ≠ φ'` are vertices of `P°`
with `φ e > 0` and `φ' e > 0`, then `P°` has an edge `[ψ, ψ']` with `ψ e > 0` and `ψ' e > 0`. -/
theorem PolytopeSet.exists_isEdge_polar_of_apply_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {P : Set V} (hP : PolytopeSet P) (h0 : ∀ x : V, ∃ t : ℝ, 0 < t ∧ t • x ∈ P)
    (e : V) {φ φ' : Module.Dual ℝ V} (hφ : φ ∈ Set.extremePoints ℝ (polar P))
    (hφ' : φ' ∈ Set.extremePoints ℝ (polar P)) (hne : φ ≠ φ') (hφe : 0 < φ e) (hφ'e : 0 < φ' e) :
    ∃ ψ ψ' : Module.Dual ℝ V, IsEdge (polar P) ψ ψ' ∧ 0 < ψ e ∧ 0 < ψ' e :=
  (hP.polytopeSet_polar h0).exists_isEdge_of_pos (Module.Dual.eval ℝ V e) hφ hφ' hne hφe hφ'e

end KalaiD5
