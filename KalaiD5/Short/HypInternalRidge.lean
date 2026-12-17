module

public import KalaiD5.Short.HypRoofPairs
public import KalaiD5.Short.PositiveEdge

@[expose] public section

/-!
# Internal ridges in both roofs

Blueprint node `lem:hyp-internal-ridge`, clauses (b) and (c) (chapter `hyperplane.tex`); manuscript
`kalai_d5_reduced.tex` L196–L197.

Notation as in `KalaiD5.Short.HypRoofPairs`: `π = (ℝ ∙ e).mkQ`, `K = π '' P`, "carried by `K`" is
`∀ A' : Face K, π '' G ⊆ A' → K ⊆ A'`, "upper" is `∀ x ∈ G, ∀ μ > 0, x + μ • e ∉ P`, "lower" the
same with `x - μ • e`; no new definition.

Main results, for `PolytopeSet P`, `FullDim P`, `CentralAt 0 P`, `finrank ℝ V = 5`:
* `CentralAt.ridge_spec_of_isEdge_polar_of_pos`: if `[φ, φ']` is an edge of `P°` with `φ e > 0` and
  `φ' e > 0`, then `R = {x ∈ P | φ x = 1 ∧ φ' x = 1}` is a ridge of `P` with `R^◇ = [φ, φ']`,
  carried by `K` and upper (b), and `-R` is a ridge carried by `K` and lower (c).
* `CentralAt.exists_internal_ridges`: if `ann(ℓ)` misses at least two antipodal vertex pairs of `P°`
  (that is, `ext P° \ ann(ℓ)` has at least `4` elements), then there are an upper and a lower
  internal ridge.
-/

open Set Module

namespace KalaiD5

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V} {e : V}

/-- **Lemma `lem:hyp-internal-ridge` (b), (c).** An edge `[φ, φ']` of `P°` with `φ e > 0` and
`φ' e > 0` gives a ridge `R = F_φ ∩ F_φ'` of `P` with `R^◇ = [φ, φ']`, carried by `K` and upper, and
the opposite ridge `-R`, carried by `K` and lower. -/
theorem CentralAt.ridge_spec_of_isEdge_polar_of_pos (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ V = 5) {φ φ' : Module.Dual ℝ V}
    (hedge : IsEdge (polar P) φ φ') (hφ : 0 < φ e) (hφ' : 0 < φ' e) :
    (∃ R : Face P, (R : Set V) = {x ∈ P | φ x = 1 ∧ φ' x = 1} ∧ R.rank + 1 = finrank ℝ V ∧
      polarFace P (R : Set V) = segment ℝ φ φ' ∧
      (∀ A' : Face ((ℝ ∙ e).mkQ '' P), (ℝ ∙ e).mkQ '' (R : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
        (ℝ ∙ e).mkQ '' P ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
      (∀ x ∈ (R : Set V), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P)) ∧
    (∃ R' : Face P, (R' : Set V) = -{x ∈ P | φ x = 1 ∧ φ' x = 1} ∧ R'.rank + 1 = finrank ℝ V ∧
      (∀ A' : Face ((ℝ ∙ e).mkQ '' P), (ℝ ∙ e).mkQ '' (R' : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
        (ℝ ∙ e).mkQ '' P ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
      (∀ x ∈ (R' : Set V), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P)) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have h0 := hc.core_zero hP hfull
  obtain ⟨H, hHrank, hH⟩ := hedge
  set R : Face P := (polarFaceEquiv hP h0).symm (OrderDual.toDual H) with hRdef
  have hRset : (R : Set V) = copolarFace P (H : Set (Module.Dual ℝ V)) :=
    coe_polarFaceEquiv_symm hP h0 H
  have hRlevel : (R : Set V) = {x ∈ P | φ x = 1 ∧ φ' x = 1} := by
    rw [hRset, hH]
    ext x
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, h φ (left_mem_segment ℝ φ φ'), h φ' (right_mem_segment ℝ φ φ')⟩
    · rintro ⟨hx, h1, h2⟩
      refine ⟨hx, fun ℓ hℓ ↦ ?_⟩
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hℓ
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1, h2]
      linarith
  have hRrank : R.rank + 1 = finrank ℝ V := by
    have h := rank_add_rank_polarFaceEquiv hP h0 R
    have hR : polarFaceEquiv hP h0 R = OrderDual.toDual H :=
      OrderIso.apply_symm_apply _ _
    rw [hR, OrderDual.ofDual_toDual, hHrank] at h
    omega
  have hRpf : polarFace P (R : Set V) = segment ℝ φ φ' := by
    rw [hRset, ← hH]
    exact polarFace_copolarFace hP h0 H.isFaceOf
  have hRne : (R : Set V).Nonempty := by
    refine Set.nonempty_iff_ne_empty.2 fun hemp ↦ ?_
    have := (Face.rank_eq_zero_iff R).2 hemp
    omega
  -- positivity of `e` on `R^◇`
  have hpos : ∀ g ∈ polarFace P (R : Set V), 0 < g e := fun g hg ↦ by
    rw [hRpf] at hg
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hg
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this
      simpa using hφ'
    · nlinarith [mul_pos ha' hφ, mul_nonneg hb hφ'.le]
  have hφR : φ ∈ polarFace P (R : Set V) := by
    rw [hRpf]
    exact left_mem_segment ℝ φ φ'
  refine ⟨⟨R, hRlevel, hRrank, hRpf, ?_,
    PolytopeSet.upper_of_mem_polarFace_of_pos hφR hφ⟩, ?_⟩
  · exact (PolytopeSet.carried_top_mkQ_iff hP h0 R hRne).2 fun g hg ↦ (hpos g hg).ne'
  -- the opposite ridge
  let R' : Face P := ⟨-(R : Set V), hc.isFaceOf_neg R.isFaceOf⟩
  have hR'set : (R' : Set V) = -(R : Set V) := rfl
  have hR'rank : R'.rank = R.rank := Face.rank_eq_of_coe_eq_neg hR'set
  have hR'pf : polarFace P (R' : Set V) = -segment ℝ φ φ' := by
    rw [hR'set, polarFace_neg hc, hRpf]
  have hR'ne : (R' : Set V).Nonempty := by
    obtain ⟨x, hx⟩ := hRne
    exact ⟨-x, by simpa [hR'set] using hx⟩
  have hneg : ∀ g ∈ polarFace P (R' : Set V), g e < 0 := fun g hg ↦ by
    rw [hR'pf, Set.mem_neg, ← hRpf] at hg
    have := hpos _ hg
    simpa using this
  have hφR' : -φ ∈ polarFace P (R' : Set V) := by
    rw [hR'pf, Set.mem_neg, neg_neg]
    exact left_mem_segment ℝ φ φ'
  refine ⟨R', by rw [hR'set, hRlevel], hR'rank ▸ hRrank, ?_,
    PolytopeSet.lower_of_mem_polarFace_of_neg hφR' (by simpa using hφ)⟩
  exact (PolytopeSet.carried_top_mkQ_iff hP h0 R' hR'ne).2 fun g hg ↦ (hneg g hg).ne

/-- **Lemma `lem:hyp-internal-ridge`, existence.** If `ann(ℓ)` misses at least two antipodal vertex
pairs of `P°` (the vertices of `P°` outside `ann(ℓ)` number at least `4`), then there are a ridge
carried by `K` and upper, and a ridge carried by `K` and lower. -/
theorem CentralAt.exists_internal_ridges (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ V = 5)
    (h4 : 4 ≤ (extremePoints ℝ (polar P) \
        ((LinearMap.ker (Module.Dual.eval ℝ V e) : Submodule ℝ (Module.Dual ℝ V)) :
          Set (Module.Dual ℝ V))).ncard) :
    ∃ R R' : Face P, R.rank + 1 = finrank ℝ V ∧ R'.rank + 1 = finrank ℝ V ∧
      (∀ A' : Face ((ℝ ∙ e).mkQ '' P), (ℝ ∙ e).mkQ '' (R : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
        (ℝ ∙ e).mkQ '' P ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
      (∀ A' : Face ((ℝ ∙ e).mkQ '' P), (ℝ ∙ e).mkQ '' (R' : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
        (ℝ ∙ e).mkQ '' P ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
      (∀ x ∈ (R : Set V), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P) ∧
      (∀ x ∈ (R' : Set V), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have h0 := hc.core_zero hP hfull
  have hcount := (hc.ncard_extremePoints_polar_diff_ker_eq (e := e) hP hfull h5).1
  have h2 : 1 < {φ ∈ extremePoints ℝ (polar P) | 0 < φ e}.ncard := by
    generalize {φ ∈ extremePoints ℝ (polar P) | 0 < φ e}.ncard = n at hcount
    generalize (extremePoints ℝ (polar P) \
        ((LinearMap.ker (Module.Dual.eval ℝ V e) : Submodule ℝ (Module.Dual ℝ V)) :
          Set (Module.Dual ℝ V))).ncard = m at hcount h4
    omega
  have hfin : {φ ∈ extremePoints ℝ (polar P) | 0 < φ e}.Finite :=
    (hP.polytopeSet_polar h0).extremePoints_finite.subset fun φ hφ ↦ hφ.1
  obtain ⟨φ, φ', hφm, hφ'm, hne⟩ := (Set.one_lt_ncard_iff hfin).1 h2
  obtain ⟨ψ, ψ', hedge, hψ, hψ'⟩ :=
    PolytopeSet.exists_isEdge_polar_of_apply_pos hP h0 e hφm.1 hφ'm.1 hne hφm.2 hφ'm.2
  obtain ⟨⟨R, -, hR, -, hRcar, hRup⟩, ⟨R', -, hR', hR'car, hR'low⟩⟩ :=
    hc.ridge_spec_of_isEdge_polar_of_pos hP hfull h5 hedge hψ hψ'
  exact ⟨R, R', hR, hR', hRcar, hR'car, hRup, hR'low⟩

end KalaiD5
