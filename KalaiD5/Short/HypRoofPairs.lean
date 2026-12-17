module

public import KalaiD5.Short.HypRoofFacets
public import KalaiD5.Geometry.CentralFaces
public import KalaiD5.LocalGeometry.CubeInterval

@[expose] public section

/-!
# Roof facets are the missed polar pairs

Blueprint node `lem:hyp-roof-facets`, clause (d) (chapter `hyperplane.tex`); manuscript
`kalai_d5_reduced.tex` L195–L197.

Notation, written inline with no new definition: for `e : V`, `π = (ℝ ∙ e).mkQ` and `K = π '' P`;
"`G` is carried by `K`" is `∀ A' : Face K, π '' G ⊆ A' → K ⊆ A'` (the form of
`PolytopeSet.carried_top_mkQ_iff`), "upper" is `∀ x ∈ G, ∀ μ, 0 < μ → x + μ • e ∉ P` and "lower"
is the same with `x - μ • e`; `ann(ℓ)` is `LinearMap.ker (Module.Dual.eval ℝ V e)` inside
`Module.Dual ℝ V`.

Main results, for `PolytopeSet P`, `FullDim P`, `CentralAt 0 P` and `finrank ℝ V = 5`:
* `CentralAt.natCard_upperRoof_facets_eq` (resp. `natCard_lowerRoof_facets_eq`): for `e ≠ 0`, the
  facets of `P` carried by `K` and upper (resp. lower) are in bijection with the vertices `φ` of
  `P°` with `φ e > 0` (resp. `φ e < 0`), via `φ ↦ F_φ`.
* `CentralAt.ncard_extremePoints_polar_diff_ker_eq`: the vertices of `P°` outside `ann(ℓ)` are twice
  as many as those with `φ e > 0`, and there are as many with `φ e < 0` as with `φ e > 0`
  (negation is a bijection of `ext P°`).

The general bijection `natCard_facets_eq_ncard` is private; the library facts used are
`PolytopeSet.exists_facet_level_of_mem_extremePoints_polar`, `CentralAt.exists_polarFace_eq_singleton`,
`polarFace_copolarFace`, `CentralAt.facet_level_spec_of_pos/neg/eq_zero` and `centralAt_polar`.
-/

open Set Module

namespace KalaiD5

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V} {e : V}

/-- If `φ` is a vertex of `P°` and the face `G` of `P` has underlying set `{x ∈ P | φ x = 1}`, then
`G^◇ = {φ}`. -/
theorem polarFace_eq_singleton_of_level [FiniteDimensional ℝ V] (hP : PolytopeSet P)
    (h0 : ∀ x : V, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) {φ : Module.Dual ℝ V}
    (hφ : φ ∈ extremePoints ℝ (polar P)) (G : Face P)
    (hG : (G : Set V) = {x ∈ P | φ x = 1}) : polarFace P (G : Set V) = {φ} := by
  have hH : IsFaceOf ({φ} : Set (Module.Dual ℝ V)) (polar P) :=
    ⟨convex_singleton φ, isExtreme_singleton.2 hφ⟩
  have h := polarFace_copolarFace hP h0 hH
  have hc : copolarFace P {φ} = (G : Set V) := by
    rw [hG]
    ext x
    simp [copolarFace]
  rwa [hc] at h

/-- Facets of `P` satisfying a property `Q` that depends only on the vertex `φ` with `F_φ = G`
are in bijection with a set `T` of vertices of `P°`. -/
private theorem natCard_facets_eq_ncard [FiniteDimensional ℝ V] (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (T : Set (Module.Dual ℝ V)) (Q : Face P → Prop)
    (hT : T ⊆ extremePoints ℝ (polar P))
    (hQ : ∀ φ ∈ extremePoints ℝ (polar P), ∀ G : Face P,
      (G : Set V) = {x ∈ P | φ x = 1} → (Q G ↔ φ ∈ T)) :
    Nat.card {G : Face P // G.rank = finrank ℝ V ∧ Q G} = T.ncard := by
  have h0 := hc.core_zero hP hfull
  have key : ∀ G : {G : Face P // G.rank = finrank ℝ V ∧ Q G},
      ∃ φ, φ ∈ T ∧ (G.1 : Set V) = {x ∈ P | φ x = 1} := fun G ↦ by
    obtain ⟨φ, -, hφ, hGeq⟩ := hc.exists_polarFace_eq_singleton hP hfull G.2.1
    exact ⟨φ, (hQ φ hφ G.1 hGeq).1 G.2.2, hGeq⟩
  choose f hfT hfG using key
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_eq_of_bijective (fun G ↦ ⟨f G, hfT G⟩) ⟨fun G₁ G₂ h ↦ ?_, fun φ ↦ ?_⟩
  · have h' : f G₁ = f G₂ := congrArg Subtype.val h
    exact Subtype.ext (SetLike.coe_injective (by rw [hfG G₁, hfG G₂, h']))
  · obtain ⟨G, hrank, -, hGeq⟩ :=
      hP.exists_facet_level_of_mem_extremePoints_polar h0 (hT φ.2)
    refine ⟨⟨G, hrank, (hQ φ (hT φ.2) G hGeq).2 φ.2⟩, Subtype.ext ?_⟩
    have h1 := polarFace_eq_singleton_of_level hP h0 (hT (hfT ⟨G, hrank, (hQ φ (hT φ.2) G hGeq).2
      φ.2⟩)) G (hfG ⟨G, hrank, (hQ φ (hT φ.2) G hGeq).2 φ.2⟩)
    have h2 := polarFace_eq_singleton_of_level hP h0 (hT φ.2) G hGeq
    exact (singleton_eq_singleton_iff.1 (h1.symm.trans h2))

/-- **Lemma `lem:hyp-roof-facets` (d), upper roof.** The facets of `P` that are carried by `K` and
upper are in bijection with the vertices `φ` of `P°` with `φ e > 0`. -/
theorem CentralAt.natCard_upperRoof_facets_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ V = 5) (he : e ≠ 0) :
    Nat.card {G : Face P // G.rank = finrank ℝ V ∧
      (∀ A' : Face ((ℝ ∙ e).mkQ '' P), (ℝ ∙ e).mkQ '' (G : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
        (ℝ ∙ e).mkQ '' P ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
      (∀ x ∈ (G : Set V), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P)} =
    {φ ∈ extremePoints ℝ (polar P) | 0 < φ e}.ncard := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  refine natCard_facets_eq_ncard hP hfull hc {φ ∈ extremePoints ℝ (polar P) | 0 < φ e}
    (fun G ↦ (∀ A' : Face ((ℝ ∙ e).mkQ '' P),
        (ℝ ∙ e).mkQ '' (G : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
          (ℝ ∙ e).mkQ '' P ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
      (∀ x ∈ (G : Set V), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P)) (fun φ hφ ↦ hφ.1) ?_
  intro φ hφ G hG
  constructor
  · rintro ⟨hcar, hup⟩
    refine ⟨hφ, ?_⟩
    rcases lt_trichotomy (φ e) 0 with h | h | h
    · obtain ⟨G', hG', -, -, -, hnup, -⟩ := hc.facet_level_spec_of_neg hP hfull h5 he hφ h
      have : G' = G := SetLike.coe_injective (hG'.trans hG.symm)
      subst this
      exact absurd hup hnup
    · obtain ⟨G', hG', -, -, -, ψ, -, -, -, -, hncar⟩ :=
        hc.facet_level_spec_of_eq_zero hP hfull h5 hφ h
      have : G' = G := SetLike.coe_injective (hG'.trans hG.symm)
      subst this
      exact absurd hcar hncar
    · exact h
  · intro hmem
    obtain ⟨G', hG', -, hcar, hup, -, -⟩ := hc.facet_level_spec_of_pos hP hfull h5 he hφ hmem.2
    have : G' = G := SetLike.coe_injective (hG'.trans hG.symm)
    subst this
    exact ⟨hcar, hup⟩

/-- **Lemma `lem:hyp-roof-facets` (d), lower roof.** The facets of `P` that are carried by `K` and
lower are in bijection with the vertices `φ` of `P°` with `φ e < 0`. -/
theorem CentralAt.natCard_lowerRoof_facets_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ V = 5) (he : e ≠ 0) :
    Nat.card {G : Face P // G.rank = finrank ℝ V ∧
      (∀ A' : Face ((ℝ ∙ e).mkQ '' P), (ℝ ∙ e).mkQ '' (G : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
        (ℝ ∙ e).mkQ '' P ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
      (∀ x ∈ (G : Set V), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P)} =
    {φ ∈ extremePoints ℝ (polar P) | φ e < 0}.ncard := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  refine natCard_facets_eq_ncard hP hfull hc {φ ∈ extremePoints ℝ (polar P) | φ e < 0}
    (fun G ↦ (∀ A' : Face ((ℝ ∙ e).mkQ '' P),
        (ℝ ∙ e).mkQ '' (G : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
          (ℝ ∙ e).mkQ '' P ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
      (∀ x ∈ (G : Set V), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P)) (fun φ hφ ↦ hφ.1) ?_
  intro φ hφ G hG
  constructor
  · rintro ⟨hcar, hlow⟩
    refine ⟨hφ, ?_⟩
    rcases lt_trichotomy (φ e) 0 with h | h | h
    · exact h
    · obtain ⟨G', hG', -, -, -, ψ, -, -, -, -, hncar⟩ :=
        hc.facet_level_spec_of_eq_zero hP hfull h5 hφ h
      have : G' = G := SetLike.coe_injective (hG'.trans hG.symm)
      subst this
      exact absurd hcar hncar
    · obtain ⟨G', hG', -, -, -, hnlow, -⟩ := hc.facet_level_spec_of_pos hP hfull h5 he hφ h
      have : G' = G := SetLike.coe_injective (hG'.trans hG.symm)
      subst this
      exact absurd hlow hnlow
  · intro hmem
    obtain ⟨G', hG', -, hcar, hlow, -, -⟩ := hc.facet_level_spec_of_neg hP hfull h5 he hφ hmem.2
    have : G' = G := SetLike.coe_injective (hG'.trans hG.symm)
    subst this
    exact ⟨hcar, hlow⟩

/-- **Lemma `lem:hyp-roof-facets` (d), counting.** The vertices of `P°` missed by `ann(ℓ)`
(`φ e ≠ 0`) are twice as many as those with `φ e > 0`, since negation is a bijection of the
vertices of `P°` exchanging `φ e > 0` and `φ e < 0`; and there are as many vertices with `φ e < 0`
as with `φ e > 0`. -/
theorem CentralAt.ncard_extremePoints_polar_diff_ker_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ V = 5) :
    (extremePoints ℝ (polar P) \
        ((LinearMap.ker (Module.Dual.eval ℝ V e) : Submodule ℝ (Module.Dual ℝ V)) :
          Set (Module.Dual ℝ V))).ncard =
      2 * {φ ∈ extremePoints ℝ (polar P) | 0 < φ e}.ncard ∧
    {φ ∈ extremePoints ℝ (polar P) | φ e < 0}.ncard =
      {φ ∈ extremePoints ℝ (polar P) | 0 < φ e}.ncard := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have h0 := hc.core_zero hP hfull
  have hQ := hP.polytopeSet_polar h0
  have hc' := centralAt_polar hc
  have hfin := hQ.extremePoints_finite
  have hneg : ∀ φ ∈ extremePoints ℝ (polar P), -φ ∈ extremePoints ℝ (polar P) := fun φ hφ ↦ by
    have : φ ∈ -extremePoints ℝ (polar P) := by
      rw [hc'.neg_extremePoints]
      exact hφ
    simpa using this
  have h2 : {φ ∈ extremePoints ℝ (polar P) | φ e < 0}.ncard =
      {φ ∈ extremePoints ℝ (polar P) | 0 < φ e}.ncard := by
    symm
    refine Set.ncard_congr (fun φ _ ↦ -φ)
      (fun φ hφ ↦ ⟨hneg φ hφ.1, by simpa using hφ.2⟩) (fun a b _ _ h ↦ neg_injective h)
      (fun ψ hψ ↦ ⟨-ψ, ⟨hneg ψ hψ.1, by simpa using hψ.2⟩, neg_neg ψ⟩)
  refine ⟨?_, h2⟩
  have hdisj : Disjoint {φ ∈ extremePoints ℝ (polar P) | 0 < φ e}
      {φ ∈ extremePoints ℝ (polar P) | φ e < 0} := by
    rw [Set.disjoint_left]
    rintro φ ⟨-, h1⟩ ⟨-, h2⟩
    linarith
  have hunion : extremePoints ℝ (polar P) \
        ((LinearMap.ker (Module.Dual.eval ℝ V e) : Submodule ℝ (Module.Dual ℝ V)) :
          Set (Module.Dual ℝ V)) =
      {φ ∈ extremePoints ℝ (polar P) | 0 < φ e} ∪ {φ ∈ extremePoints ℝ (polar P) | φ e < 0} := by
    ext φ
    simp only [mem_sdiff, SetLike.mem_coe, LinearMap.mem_ker, Module.Dual.eval_apply, mem_union,
      mem_ofPred_eq]
    constructor
    · rintro ⟨hφ, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨hφ, h⟩
      · exact Or.inl ⟨hφ, h⟩
    · rintro (⟨hφ, h⟩ | ⟨hφ, h⟩)
      · exact ⟨hφ, h.ne'⟩
      · exact ⟨hφ, h.ne⟩
  rw [hunion, Set.ncard_union_eq hdisj (hfin.subset fun φ hφ ↦ hφ.1)
    (hfin.subset fun φ hφ ↦ hφ.1), h2]
  ring

end KalaiD5
