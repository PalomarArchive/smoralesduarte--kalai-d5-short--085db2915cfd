module

public import KalaiD5.Short.HypProjectionSetting
public import KalaiD5.Geometry.ProjectionQuotient
public import KalaiD5.Geometry.RelInterior
public import KalaiD5.Geometry.SupportFunctionals

@[expose] public section

/-!
# The carrier criterion and the signs of facets under projection along a line

Blueprint node `lem:hyp-roof-facets` (clauses (b) and (c); chapter `hyperplane.tex`); manuscript
`kalai_d5_reduced.tex` L195–L197.

Notation, written inline with no new definition: for `e : V`, `π = (ℝ ∙ e).mkQ` and `K = π '' P`.
"`G` is carried by `K`" is the carrier condition of `PolytopeSet.existsUnique_carrier_mkQ` with
`A = K`:
`∀ A' : Face K, π '' G ⊆ A' → K ⊆ A'`. "`G` is upper" is `∀ x ∈ G, ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P`,
and "lower" is the same with `x - μ • e`, as in `PolytopeSet.xor_upper_lower_of_carried_mkQ`.

Main results:
* (b) `PolytopeSet.carried_top_mkQ_iff`: a nonempty face `G` of a polytope `P` with core point `0` is
  carried by `K` iff `g e ≠ 0` for every `g ∈ polarFace P G`;
  `PolytopeSet.upper_of_mem_polarFace_of_pos` and `PolytopeSet.lower_of_mem_polarFace_of_neg`.
* (c) for the standing hypotheses and a vertex `φ` of the polar `P°`:
  `CentralAt.facet_level_spec_of_pos` (`φ e > 0`: the facet `F_φ` is carried, upper, not lower),
  `CentralAt.facet_level_spec_of_neg` (`φ e < 0`: carried, lower, not upper) and
  `CentralAt.facet_level_spec_of_eq_zero` (`φ e = 0`: `F_φ` is vertical, neither upper nor lower, and
  the full lift of the proper face `{ψ = 1}` of `K`, hence not carried by `K`).
-/

open Set Module

namespace KalaiD5

section General

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V} {e : V}

/-- A functional `g` on `V` vanishing at `e` factors through `π = (ℝ ∙ e).mkQ`. -/
private theorem exists_dual_comp_mkQ_eq (g : Module.Dual ℝ V) (hg : g e = 0) :
    ∃ ψ : Module.Dual ℝ (V ⧸ ℝ ∙ e), ψ ∘ₗ (ℝ ∙ e).mkQ = g :=
  ⟨(ℝ ∙ e).liftQ g ((Submodule.span_singleton_le_iff_mem e _).2 (LinearMap.mem_ker.2 hg)),
    Submodule.liftQ_mkQ _ _ _⟩

/-- `0` is a core point of `K = π '' P` when it is one of `P`. -/
private theorem core_image_mkQ (h0 : ∀ x : V, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) :
    ∀ y : V ⧸ ℝ ∙ e, ∃ t : ℝ, 0 < t ∧ t • y ∈ (ℝ ∙ e).mkQ '' P := by
  intro y
  obtain ⟨x, rfl⟩ := (ℝ ∙ e).mkQ_surjective y
  obtain ⟨t, ht, hx⟩ := h0 x
  exact ⟨t, ht, t • x, hx, map_smul _ _ _⟩

/-- **Lemma `lem:hyp-roof-facets` (b), carrier criterion.** A nonempty face `G` of a polytope `P`
with core point `0` is carried by `K = π '' P` (the smallest face of `K` containing `π '' G` is `K`)
iff `g e ≠ 0` for every `g ∈ G^◇`. (The proof does not need `e ≠ 0`, so that hypothesis of the
blueprint is dropped.) -/
theorem PolytopeSet.carried_top_mkQ_iff (hP : PolytopeSet P)
    (h0 : ∀ x : V, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) (G : Face P)
    (hG : (G : Set V).Nonempty) :
    (∀ A' : Face ((ℝ ∙ e).mkQ '' P), (ℝ ∙ e).mkQ '' (G : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
        (ℝ ∙ e).mkQ '' P ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ↔
      ∀ g ∈ polarFace P (G : Set V), g e ≠ 0 := by
  have hK : PolytopeSet ((ℝ ∙ e).mkQ '' P) := hP.image (ℝ ∙ e).mkQ.toAffineMap
  have h0P : (0 : V) ∈ P := zero_mem_of_core h0
  have h0K : (0 : V ⧸ ℝ ∙ e) ∈ (ℝ ∙ e).mkQ '' P := ⟨0, h0P, map_zero _⟩
  constructor
  · intro hcar g hg hge
    obtain ⟨ψ, hψ⟩ := exists_dual_comp_mkQ_eq g hge
    have hψx : ∀ x, ψ ((ℝ ∙ e).mkQ x) = g x := fun x ↦ LinearMap.congr_fun hψ x
    let A' : Face ((ℝ ∙ e).mkQ '' P) :=
      ⟨_, isFaceOf_argmax hK.convex ψ⟩
    have hsub : (ℝ ∙ e).mkQ '' (G : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨⟨x, G.isFaceOf.isExtreme.subset hx, rfl⟩, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rw [hψx, hψx, hg.2 x hx]
      exact hg.1 z hz
    obtain ⟨x, hx⟩ := hG
    have h1 : (0 : V ⧸ ℝ ∙ e) ∈ (A' : Set (V ⧸ ℝ ∙ e)) := hcar A' hsub h0K
    have h3 := h1.2 _ ⟨x, G.isFaceOf.isExtreme.subset hx, rfl⟩
    rw [map_zero, hψx, hg.2 x hx] at h3
    linarith
  · intro hg A' hA'
    by_contra hKA
    have hne : ((A' : Set (V ⧸ ℝ ∙ e))).Nonempty := by
      obtain ⟨x, hx⟩ := hG
      exact ⟨_, hA' ⟨x, hx, rfl⟩⟩
    have h00 : (0 : V ⧸ ℝ ∙ e) ∉ (A' : Set (V ⧸ ℝ ∙ e)) := fun h0A ↦
      hKA (eq_of_isFaceOf_of_zero_mem (F := (A' : Set (V ⧸ ℝ ∙ e))) A'.isFaceOf
        (core_image_mkQ h0) h0A).ge
    obtain ⟨ψ, hψ⟩ := A'.isFaceOf.exists_eq_argmax hK hne
    obtain ⟨y₀, hy₀⟩ := hne
    have hy₀' : y₀ ∈ {x ∈ (ℝ ∙ e).mkQ '' P | ∀ y ∈ (ℝ ∙ e).mkQ '' P, ψ y ≤ ψ x} :=
      Eq.mp (congrArg (y₀ ∈ ·) hψ) hy₀
    set M := ψ y₀ with hM
    have hMpos : 0 < M := by
      refine lt_of_le_of_ne (by simpa using hy₀'.2 0 h0K) fun h ↦ h00 ?_
      show (0 : V ⧸ ℝ ∙ e) ∈ A'.carrier
      rw [hψ]
      exact ⟨h0K, fun y hy ↦ by rw [map_zero, h]; exact hy₀'.2 y hy⟩
    have hAeq : ∀ y ∈ (A' : Set (V ⧸ ℝ ∙ e)), ψ y = M := fun y hy ↦ by
      have hy' : y ∈ {x ∈ (ℝ ∙ e).mkQ '' P | ∀ y ∈ (ℝ ∙ e).mkQ '' P, ψ y ≤ ψ x} :=
        Eq.mp (congrArg (y ∈ ·) hψ) hy
      exact le_antisymm (hy₀'.2 y hy'.1) (hy'.2 y₀ hy₀'.1)
    refine hg (M⁻¹ • (ψ ∘ₗ (ℝ ∙ e).mkQ)) ⟨?_, ?_⟩ ?_
    · intro x hx
      rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, inv_mul_le_one₀ hMpos]
      exact hy₀'.2 _ ⟨x, hx, rfl⟩
    · intro x hx
      rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply,
        hAeq _ (hA' ⟨x, hx, rfl⟩), inv_mul_cancel₀ hMpos.ne']
    · have : (ℝ ∙ e).mkQ e = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self e)
      simp [this]

/-- **Lemma `lem:hyp-roof-facets` (b).** If `φ ∈ G^◇` and `φ e > 0`, then `G` is upper. -/
theorem PolytopeSet.upper_of_mem_polarFace_of_pos {P G : Set V} {φ : Module.Dual ℝ V}
    (hφ : φ ∈ polarFace P G) (hpos : 0 < φ e) :
    ∀ x ∈ G, ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P := fun x hx μ hμ hmem ↦ by
  have h1 := hφ.1 _ hmem
  rw [map_add, map_smul, hφ.2 x hx, smul_eq_mul] at h1
  nlinarith

/-- **Lemma `lem:hyp-roof-facets` (b).** If `φ ∈ G^◇` and `φ e < 0`, then `G` is lower. -/
theorem PolytopeSet.lower_of_mem_polarFace_of_neg {P G : Set V} {φ : Module.Dual ℝ V}
    (hφ : φ ∈ polarFace P G) (hneg : φ e < 0) :
    ∀ x ∈ G, ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P := fun x hx μ hμ hmem ↦ by
  have h1 := hφ.1 _ hmem
  rw [map_sub, map_smul, hφ.2 x hx, smul_eq_mul] at h1
  nlinarith

end General

section Standing

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V} {e : V}

/-- The facet `F_φ = {x ∈ P | φ x = 1}` of a vertex `φ` of the polar `P°`: a face `G` of rank
`finrank ℝ V`, nonempty, with `G^◇ = {φ}`, and with vector span inside `ker φ`. -/
private theorem CentralAt.exists_facet_level_aux (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ V = 5) {φ : Module.Dual ℝ V}
    (hφ : φ ∈ extremePoints ℝ (polar P)) :
    ∃ G : Face P, (G : Set V) = {x ∈ P | φ x = 1} ∧ G.rank = finrank ℝ V ∧
      (G : Set V).Nonempty ∧ polarFace P (G : Set V) = {φ} ∧
      vectorSpan ℝ (G : Set V) ≤ LinearMap.ker φ := by
  have _ : Module.Finite ℝ V := Module.finite_of_finrank_eq_succ h5
  have h0 := hc.core_zero hP hfull
  obtain ⟨G, hrank, hle, hGeq⟩ :=
    PolytopeSet.exists_facet_level_of_mem_extremePoints_polar hP h0 hφ
  refine ⟨G, hGeq, hrank, ?_, ?_, ?_⟩
  · rw [nonempty_iff_ne_empty]
    intro h
    have := (Face.rank_eq_zero_iff G).2 h
    omega
  · have hG : (G : Set V) = copolarFace P {φ} := by
      rw [hGeq]
      ext x
      simp [copolarFace]
    rw [hG]
    exact polarFace_copolarFace hP h0 ⟨convex_singleton φ, isExtreme_singleton.2 hφ⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hx' := hGeq ▸ hx
    have hy' := hGeq ▸ hy
    simp only [vsub_eq_sub, SetLike.mem_coe, LinearMap.mem_ker, map_sub, hx'.2, hy'.2, sub_self]

/-- For `φ e ≠ 0` the facet `F_φ` is carried by `K` and is upper xor lower. -/
private theorem CentralAt.facet_carried_xor_aux (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (he : e ≠ 0) {φ : Module.Dual ℝ V} (hφe : φ e ≠ 0) (G : Face P)
    (hGeq : (G : Set V) = {x ∈ P | φ x = 1}) (hne : (G : Set V).Nonempty)
    (hpf : polarFace P (G : Set V) = {φ}) :
    (∀ A' : Face ((ℝ ∙ e).mkQ '' P), (ℝ ∙ e).mkQ '' (G : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
        (ℝ ∙ e).mkQ '' P ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
      Xor (∀ x ∈ (G : Set V), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P)
        (∀ x ∈ (G : Set V), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P) := by
  have h0 := hc.core_zero hP hfull
  have hcar := (PolytopeSet.carried_top_mkQ_iff hP h0 G hne).2 fun g hg ↦ by
    rw [hpf, mem_singleton_iff] at hg
    rw [hg]
    exact hφe
  refine ⟨hcar, ?_⟩
  have hK : PolytopeSet ((ℝ ∙ e).mkQ '' P) := hP.image (ℝ ∙ e).mkQ.toAffineMap
  obtain ⟨hPK, ⟨x₁, hx₁, x₂, hx₂, hx12, h1, h2⟩, h0K⟩ := hc.thick_image_mkQ hP hfull he
  let A : Face ((ℝ ∙ e).mkQ '' P) := ⟨_, IsFaceOf.self hK.convex⟩
  refine PolytopeSet.xor_upper_lower_of_carried_mkQ hP he A ⟨0, h0K⟩
    ⟨0, h0K, x₁, hx₁, x₂, hx₂, hx12, h1, h2⟩ G hne ⟨?_, hcar⟩ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, G.isFaceOf.isExtreme.subset hx, rfl⟩
  · intro h
    have hPeq : (G : Set V) = P := h.trans hPK
    have h0P : (0 : V) ∈ P := zero_mem_of_core h0
    have h1 : (0 : V) ∈ (G : Set V) := by rw [hPeq]; exact h0P
    rw [hGeq] at h1
    simpa using h1.2

/-- The vector span of a set on which `φ` is constantly `1` lies in `ker φ`, hence misses `e` if
`φ e ≠ 0`. -/
private theorem notMem_vectorSpan_of_ne_zero {φ : Module.Dual ℝ V} (hφe : φ e ≠ 0)
    (G : Face P) (hle : vectorSpan ℝ (G : Set V) ≤ LinearMap.ker φ) :
    e ∉ vectorSpan ℝ (G : Set V) := fun h ↦ hφe (LinearMap.mem_ker.1 (hle h))

/-- **Lemma `lem:hyp-roof-facets` (c), case `φ(e) > 0`.** For a vertex `φ` of the polar `P°`, the
facet `F_φ = {x ∈ P | φ x = 1}` is carried by `K`, upper and not lower, and `e` is not in its vector
span. -/
theorem CentralAt.facet_level_spec_of_pos (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ V = 5) (he : e ≠ 0) {φ : Module.Dual ℝ V}
    (hφ : φ ∈ extremePoints ℝ (polar P)) (hpos : 0 < φ e) :
    ∃ G : Face P, (G : Set V) = {x ∈ P | φ x = 1} ∧ G.rank = finrank ℝ V ∧
      (∀ A' : Face ((ℝ ∙ e).mkQ '' P), (ℝ ∙ e).mkQ '' (G : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
        (ℝ ∙ e).mkQ '' P ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
      (∀ x ∈ (G : Set V), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P) ∧
      ¬ (∀ x ∈ (G : Set V), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P) ∧
      e ∉ vectorSpan ℝ (G : Set V) := by
  obtain ⟨G, hGeq, hrank, hne, hpf, hspan⟩ := hc.exists_facet_level_aux hP hfull h5 hφ
  obtain ⟨hcar, hxor⟩ := hc.facet_carried_xor_aux hP hfull he hpos.ne' G hGeq hne hpf
  have hmem : φ ∈ polarFace P (G : Set V) := by rw [hpf]; rfl
  have hup := PolytopeSet.upper_of_mem_polarFace_of_pos hmem hpos
  refine ⟨G, hGeq, hrank, hcar, hup, fun hlow ↦ ?_, notMem_vectorSpan_of_ne_zero hpos.ne' G hspan⟩
  rcases hxor with ⟨-, h⟩ | ⟨-, h⟩
  · exact h hlow
  · exact h hup

/-- **Lemma `lem:hyp-roof-facets` (c), case `φ(e) < 0`.** For a vertex `φ` of the polar `P°`, the
facet `F_φ = {x ∈ P | φ x = 1}` is carried by `K`, lower and not upper, and `e` is not in its vector
span. -/
theorem CentralAt.facet_level_spec_of_neg (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ V = 5) (he : e ≠ 0) {φ : Module.Dual ℝ V}
    (hφ : φ ∈ extremePoints ℝ (polar P)) (hneg : φ e < 0) :
    ∃ G : Face P, (G : Set V) = {x ∈ P | φ x = 1} ∧ G.rank = finrank ℝ V ∧
      (∀ A' : Face ((ℝ ∙ e).mkQ '' P), (ℝ ∙ e).mkQ '' (G : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
        (ℝ ∙ e).mkQ '' P ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
      (∀ x ∈ (G : Set V), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P) ∧
      ¬ (∀ x ∈ (G : Set V), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P) ∧
      e ∉ vectorSpan ℝ (G : Set V) := by
  obtain ⟨G, hGeq, hrank, hne, hpf, hspan⟩ := hc.exists_facet_level_aux hP hfull h5 hφ
  obtain ⟨hcar, hxor⟩ := hc.facet_carried_xor_aux hP hfull he hneg.ne G hGeq hne hpf
  have hmem : φ ∈ polarFace P (G : Set V) := by rw [hpf]; rfl
  have hlow := PolytopeSet.lower_of_mem_polarFace_of_neg hmem hneg
  refine ⟨G, hGeq, hrank, hcar, hlow, fun hup ↦ ?_, notMem_vectorSpan_of_ne_zero hneg.ne G hspan⟩
  rcases hxor with ⟨-, h⟩ | ⟨-, h⟩
  · exact h hlow
  · exact h hup

/-- **Lemma `lem:hyp-roof-facets` (c), case `φ(e) = 0`.** For a vertex `φ` of the polar `P°`, the
facet `F = {x ∈ P | φ x = 1}` is vertical (`e ∈ vectorSpan F`), neither upper nor lower, and, with
`ψ ∘ π = φ`, the full lift `P ∩ π ⁻¹' A` of the proper face `A = {y ∈ K | ψ y = 1}` of `K`; in
particular it is not carried by `K`. -/
theorem CentralAt.facet_level_spec_of_eq_zero (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ V = 5) {φ : Module.Dual ℝ V}
    (hφ : φ ∈ extremePoints ℝ (polar P)) (hzero : φ e = 0) :
    ∃ G : Face P, (G : Set V) = {x ∈ P | φ x = 1} ∧ e ∈ vectorSpan ℝ (G : Set V) ∧
      ¬ (∀ x ∈ (G : Set V), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P) ∧
      ¬ (∀ x ∈ (G : Set V), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P) ∧
      ∃ ψ : Module.Dual ℝ (V ⧸ ℝ ∙ e), ψ ∘ₗ (ℝ ∙ e).mkQ = φ ∧
        IsFaceOf {y ∈ (ℝ ∙ e).mkQ '' P | ψ y = 1} ((ℝ ∙ e).mkQ '' P) ∧
        {y ∈ (ℝ ∙ e).mkQ '' P | ψ y = 1} ≠ (ℝ ∙ e).mkQ '' P ∧
        (G : Set V) = P ∩ (ℝ ∙ e).mkQ ⁻¹' {y ∈ (ℝ ∙ e).mkQ '' P | ψ y = 1} ∧
        ¬ (∀ A' : Face ((ℝ ∙ e).mkQ '' P), (ℝ ∙ e).mkQ '' (G : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
          (ℝ ∙ e).mkQ '' P ⊆ (A' : Set (V ⧸ ℝ ∙ e))) := by
  have _ : Module.Finite ℝ V := Module.finite_of_finrank_eq_succ h5
  have h0 := hc.core_zero hP hfull
  obtain ⟨G, hGeq, hrank, hne, hpf, hspan⟩ := hc.exists_facet_level_aux hP hfull h5 hφ
  have hmem : φ ∈ polarFace P (G : Set V) := by rw [hpf]; rfl
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀1 : φ x₀ = 1 := (hGeq ▸ hx₀ : x₀ ∈ {x ∈ P | φ x = 1}).2
  -- vectorSpan G = ker φ, so `e` is vertical
  have hsurj : Function.Surjective φ := fun r ↦ ⟨r • x₀, by simp [hx₀1]⟩
  have hker : finrank ℝ (LinearMap.ker φ) = 4 := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_self, h5] at h
    omega
  have hvs : finrank ℝ (vectorSpan ℝ (G : Set V)) = 4 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one G ⟨x₀, hx₀⟩
    omega
  have hvsker : vectorSpan ℝ (G : Set V) = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hspan (hvs.trans hker.symm)
  have heG : e ∈ vectorSpan ℝ (G : Set V) := by
    rw [hvsker]; exact LinearMap.mem_ker.2 hzero
  -- neither upper nor lower
  have hFpoly : PolytopeSet (G : Set V) := G.isFaceOf.polytopeSet hP
  obtain ⟨b, hbG, hri⟩ := hFpoly.exists_setOf_add_smul_sub_mem_eq ⟨x₀, hx₀⟩
  have hcore := (hFpoly.setOf_add_smul_sub_mem_eq_iff_core hbG).1 hri
  have hnotup : ¬ (∀ x ∈ (G : Set V), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P) := fun hup ↦ by
    obtain ⟨t, ht, hmem'⟩ := hcore e heG
    exact hup b hbG t ht (G.isFaceOf.isExtreme.subset hmem')
  have hnotlow : ¬ (∀ x ∈ (G : Set V), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P) := fun hlow ↦ by
    obtain ⟨t, ht, hmem'⟩ := hcore (-e) (Submodule.neg_mem _ heG)
    exact hlow b hbG t ht (by
      rw [smul_neg, ← sub_eq_add_neg] at hmem'
      exact G.isFaceOf.isExtreme.subset hmem')
  -- the factorisation through π
  obtain ⟨ψ, hψ⟩ := exists_dual_comp_mkQ_eq φ hzero
  have hψx : ∀ x, ψ ((ℝ ∙ e).mkQ x) = φ x := fun x ↦ LinearMap.congr_fun hψ x
  have hK : PolytopeSet ((ℝ ∙ e).mkQ '' P) := hP.image (ℝ ∙ e).mkQ.toAffineMap
  have h0P : (0 : V) ∈ P := zero_mem_of_core h0
  have h0K : (0 : V ⧸ ℝ ∙ e) ∈ (ℝ ∙ e).mkQ '' P := ⟨0, h0P, map_zero _⟩
  have hle : ∀ y ∈ (ℝ ∙ e).mkQ '' P, ψ y ≤ 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hψx]
    exact hmem.1 x hx
  have hAeq : {y ∈ (ℝ ∙ e).mkQ '' P | ψ y = 1} =
      {y ∈ (ℝ ∙ e).mkQ '' P | ∀ z ∈ (ℝ ∙ e).mkQ '' P, ψ z ≤ ψ y} := by
    ext y
    constructor
    · rintro ⟨hy, h1⟩
      exact ⟨hy, fun z hz ↦ h1 ▸ hle z hz⟩
    · rintro ⟨hy, hmax⟩
      refine ⟨hy, le_antisymm (hle y hy) ?_⟩
      have := hmax ((ℝ ∙ e).mkQ x₀) ⟨x₀, G.isFaceOf.isExtreme.subset hx₀, rfl⟩
      rwa [hψx, hx₀1] at this
  refine ⟨G, hGeq, heG, hnotup, hnotlow, ψ, hψ, ?_, ?_, ?_, ?_⟩
  · rw [hAeq]
    exact isFaceOf_argmax hK.convex ψ
  · intro h
    have h1 : (0 : V ⧸ ℝ ∙ e) ∈ {y ∈ (ℝ ∙ e).mkQ '' P | ψ y = 1} := by rw [h]; exact h0K
    have := h1.2
    rw [map_zero] at this
    exact zero_ne_one this
  · rw [hGeq]
    ext x
    constructor
    · rintro ⟨hxP, hx1⟩
      exact ⟨hxP, ⟨x, hxP, rfl⟩, by rw [hψx]; exact hx1⟩
    · rintro ⟨hxP, -, hx1⟩
      exact ⟨hxP, by rwa [hψx] at hx1⟩
  · intro hcar
    exact (PolytopeSet.carried_top_mkQ_iff hP h0 G ⟨x₀, hx₀⟩).1 hcar φ hmem hzero

end Standing

end KalaiD5
