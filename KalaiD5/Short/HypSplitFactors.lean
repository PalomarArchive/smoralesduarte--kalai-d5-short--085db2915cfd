module

public import KalaiD5.Short.HypSplitProjection

@[expose] public section

/-!
# The factors of the product splitting: clause (d) of `lem:hyp-split`

Blueprint node `lem:hyp-split`, clause (d), the factors (chapter `hyperplane.tex`); manuscript
`kalai_d5_reduced.tex` L186–L188 ("Upper-neighbour differences are therefore equatorial differences
projected onto the varying coordinates. These differences span the equatorial subspace before
projection and lie in it afterwards. Intersecting with the cube splits `S = A × B` along the image
and kernel.").

Setting (*Fib*): exactly the hypotheses of `CentralAt.polarFibreSection_eq_of_faceCount_eq`
(`E` an arbitrary real vector space with `finrank ℝ E = 5`, `s(P) = 243`). The following local
notations are purely syntactic abbreviations of the inline expressions of `HypSplit.lean`
(no new definition):
* `𝐊[P, H, a, c] = QH° ∩ {h | |h a| ≤ c}` with `QH = (↑)⁻¹' conv (vert P ∩ H)`; so
  `S = 𝐊[P, H, a, 1 - t]` and `K = 𝐊[P, H, a, 1 + t]`;
* `𝐓[P, H, a, t] = K ∩ {h | h a = 1 + t}`;
* `𝐖[H, a] = ker (eval a)`, the submodule `ker L` of `Module.Dual ℝ H`;
* `𝐕[P, H, a, t] q`: the coordinate `h ↦ h q` takes two different values on `vert T` (the
  hypothesis `hvar` of `CentralAt.upperNeighbour_apply_of_varying_of_faceCount_eq`; this is
  `q ∈ J`, and `¬ 𝐕[P, H, a, t] q` is the constant case).

* `CentralAt.polarFibreSection_split_spec_of_faceCount_eq` (d): `A`, `B` are polytopes centred at
  `0`, `0` is a core point of `A` relative to `U₁` and of `B` relative to `U₂`, their vector spans
  are `U₁`, `U₂`, and `dim A + dim B = 3`.
-/

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {H : Submodule ℝ E}

/-- `𝐊[P, H, a, c] = QH° ∩ {h | |h a| ≤ c}` (`S` for `c = 1 - t`, `K` for `c = 1 + t`). -/
local notation "𝐊[" P ", " H ", " a ", " c "]" =>
  polar (((↑) : H → _) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set _))) ∩
    Set.ofPred fun h : Module.Dual ℝ H => |h a| ≤ c

/-- `𝐓[P, H, a, t] = K ∩ {h | h a = 1 + t}`, the top face `T` of `K`. -/
local notation "𝐓[" P ", " H ", " a ", " t "]" =>
  𝐊[P, H, a, 1 + t] ∩ Set.ofPred fun h : Module.Dual ℝ H => h a = 1 + t

/-- `𝐖[H, a] = ker L`, `L = eval a`. -/
local notation "𝐖[" H ", " a "]" => LinearMap.ker (Module.Dual.eval ℝ H a)

/-- `𝐕[P, H, a, t] q`: the coordinate at `q` is not constant on the vertices of `T`. -/
local notation "𝐕[" P ", " H ", " a ", " t "] " q:max =>
  ∃ t₁ ∈ extremePoints ℝ (𝐓[P, H, a, t]), ∃ t₂ ∈ extremePoints ℝ (𝐓[P, H, a, t]), t₁ q ≠ t₂ q

namespace CentralAt

/-- Under (Fib): `S` is the cube section `{h | h a = 0 ∧ ∀ q, |h q| ≤ 1}`, a polytope whose vector
span is `ker L`, of dimension `3`. (`t = 1` by `polarFibre_eq_one_of_faceCount_eq`, so
`S = 𝐊[P, H, a, 1] ∩ {h a = 0}`, which is described by `polarFibre_inter_ker_spec`.) -/
private theorem polarFibreSection_setup (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) :
    𝐊[P, H, a, 1 - t] =
        {h : Module.Dual ℝ H | h a = 0 ∧ ∀ q : H, (q : E) ∈ extremePoints ℝ P → |h q| ≤ 1} ∧
      PolytopeSet 𝐊[P, H, a, 1 - t] ∧ vectorSpan ℝ 𝐊[P, H, a, 1 - t] = 𝐖[H, a] ∧
      finrank ℝ 𝐖[H, a] = 3 := by
  have hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4 := by
    rw [hMeq]
    exact ncard_insert_four_le _ _ _ _
  have ht := polarFibre_eq_one_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha
    ha0 h243
  have hSeq := polarFibreSection_eq_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp' ht0
    ht1 ha ha0 h243
  obtain ⟨hpoly, -, hvs, hdim⟩ :=
    polarFibre_inter_ker_spec hP hfull hc h5 hH hM hspan a ha0 (c := 1) one_pos
  have hS1 : 𝐊[P, H, a, 1] ∩ {h | h a = 0} = 𝐊[P, H, a, 1 - t] := by
    subst ht
    ext h
    simp only [mem_inter_iff, mem_ofPred_eq, sub_self, abs_nonpos_iff]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by rw [h2, abs_zero]; exact zero_le_one⟩, h2⟩
  rw [hS1] at hpoly hvs hdim
  rw [hvs] at hdim
  exact ⟨hSeq, hpoly, hvs, hdim⟩

/-- For finitely many vertices, a small positive multiple of any linear form has all its
coordinates `h ↦ h q` at vertices `q` of `P` in `H` in `[-1, 1]`. -/
private theorem exists_pos_forall_abs_smul_apply_le (hfin : (extremePoints ℝ P).Finite)
    (x : Module.Dual ℝ H) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ q : H, (q : E) ∈ extremePoints ℝ P → |(τ • x) q| ≤ 1 := by
  have hs : (((↑) : H → E) ⁻¹' extremePoints ℝ P).Finite :=
    hfin.preimage Subtype.coe_injective.injOn
  obtain ⟨M, hM⟩ := (hs.image fun q => |x q|).bddAbove
  refine ⟨(|M| + 1)⁻¹, by positivity, fun q hq => ?_⟩
  have h1 : |x q| ≤ |M| := (hM ⟨q, hq, rfl⟩).trans (le_abs_self M)
  have h2 : (0 : ℝ) < |M| + 1 := by positivity
  rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos h2, inv_mul_le_iff₀ h2]
  linarith

/-- **Lemma `lem:hyp-split` (d), the factors.** Under (Fib), for `ρ` as in
`existsUnique_varyingProjection_of_faceCount_eq` and `A`, `B` as in
`polarFibreSection_eq_add_of_faceCount_eq`: `A` and `B` are polytopes (`PolytopeSet.image` of the
polytope `S`, pulled back to `ker L` by `PolytopeSet.preimage_of_injective`) centred at `0`; `0` is
a core point of `A` relative to `U₁ = range ρ` and of `B` relative to `U₂ = ker ρ` (the vertex
coordinates of a small multiple lie in `[-1, 1]`); so their vector spans are `U₁` and `U₂`
(`vectorSpan_eq_of_core`) and `dim A + dim B = dim ker L = 3`. -/
theorem polarFibreSection_split_spec_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) {ρ : 𝐖[H, a] →ₗ[ℝ] 𝐖[H, a]}
    (hρ : ∀ h : 𝐖[H, a], ∀ q : H, (q : E) ∈ extremePoints ℝ P →
      ((𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = (h : Module.Dual ℝ H) q) ∧
      (¬ (𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = 0)) :
    (PolytopeSet (𝐊[P, H, a, 1 - t] ∩
        {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, t] q) → h q = 0}) ∧
      PolytopeSet (𝐊[P, H, a, 1 - t] ∩
        {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → (𝐕[P, H, a, t] q) → h q = 0}) ∧
      CentralAt 0 (𝐊[P, H, a, 1 - t] ∩
        {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, t] q) → h q = 0}) ∧
      CentralAt 0 (𝐊[P, H, a, 1 - t] ∩
        {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → (𝐕[P, H, a, t] q) → h q = 0})) ∧
    (∀ x ∈ (LinearMap.range ρ).map (𝐖[H, a]).subtype, ∃ τ : ℝ, 0 < τ ∧ τ • x ∈
        𝐊[P, H, a, 1 - t] ∩
          {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, t] q) → h q = 0}) ∧
    (∀ x ∈ (LinearMap.ker ρ).map (𝐖[H, a]).subtype, ∃ τ : ℝ, 0 < τ ∧ τ • x ∈
        𝐊[P, H, a, 1 - t] ∩
          {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → (𝐕[P, H, a, t] q) → h q = 0}) ∧
    (vectorSpan ℝ (𝐊[P, H, a, 1 - t] ∩
        {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, t] q) → h q = 0}) =
        (LinearMap.range ρ).map (𝐖[H, a]).subtype ∧
      vectorSpan ℝ (𝐊[P, H, a, 1 - t] ∩
        {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → (𝐕[P, H, a, t] q) → h q = 0}) =
        (LinearMap.ker ρ).map (𝐖[H, a]).subtype) ∧
    finrank ℝ (vectorSpan ℝ (𝐊[P, H, a, 1 - t] ∩
        {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, t] q) → h q = 0})) +
      finrank ℝ (vectorSpan ℝ (𝐊[P, H, a, 1 - t] ∩
        {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → (𝐕[P, H, a, t] q) → h q = 0})) = 3 := by
  obtain ⟨hSeq, hSpoly, -, hW3⟩ := polarFibreSection_setup hP hfull hc h5 hH hspan hker hMeq hp
    hp' ht0 ht1 ha ha0 h243
  obtain ⟨hAeq, hBeq, -⟩ := polarFibreSection_eq_add_of_faceCount_eq hP hfull hc h5 hH hspan hker
    hMeq hp hp' ht0 ht1 ha ha0 h243 hρ
  obtain ⟨-, -, hrange, hkerρ⟩ := varyingProjection_spec_of_faceCount_eq hspan hρ
  rw [hSeq] at hSpoly hAeq hBeq ⊢
  have hpre : PolytopeSet (((↑) : 𝐖[H, a] → Module.Dual ℝ H) ⁻¹'
      {h : Module.Dual ℝ H | h a = 0 ∧ ∀ q : H, (q : E) ∈ extremePoints ℝ P → |h q| ≤ 1}) :=
    PolytopeSet.preimage_of_injective hSpoly (𝐖[H, a]).subtype.toAffineMap Subtype.coe_injective
      fun h hh => ⟨⟨h, LinearMap.mem_ker.2 hh.1⟩, rfl⟩
  have hcoreA : ∀ x ∈ (LinearMap.range ρ).map (𝐖[H, a]).subtype, ∃ τ : ℝ, 0 < τ ∧ τ • x ∈
      {h : Module.Dual ℝ H | h a = 0 ∧ ∀ q : H, (q : E) ∈ extremePoints ℝ P → |h q| ≤ 1} ∩
        {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, t] q) → h q = 0} := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    obtain ⟨τ, hτ, hτy⟩ := exists_pos_forall_abs_smul_apply_le hP.extremePoints_finite
      (y : Module.Dual ℝ H)
    have hya : (y : Module.Dual ℝ H) a = 0 := y.2
    refine ⟨τ, hτ, ⟨by rw [Submodule.subtype_apply, LinearMap.smul_apply, hya, smul_zero], hτy⟩,
      fun q hq hV => ?_⟩
    rw [Submodule.subtype_apply, LinearMap.smul_apply, (hrange y).1 hy q hq hV, smul_zero]
  have hcoreB : ∀ x ∈ (LinearMap.ker ρ).map (𝐖[H, a]).subtype, ∃ τ : ℝ, 0 < τ ∧ τ • x ∈
      {h : Module.Dual ℝ H | h a = 0 ∧ ∀ q : H, (q : E) ∈ extremePoints ℝ P → |h q| ≤ 1} ∩
        {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → (𝐕[P, H, a, t] q) → h q = 0} := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    obtain ⟨τ, hτ, hτy⟩ := exists_pos_forall_abs_smul_apply_le hP.extremePoints_finite
      (y : Module.Dual ℝ H)
    have hya : (y : Module.Dual ℝ H) a = 0 := y.2
    refine ⟨τ, hτ, ⟨by rw [Submodule.subtype_apply, LinearMap.smul_apply, hya, smul_zero], hτy⟩,
      fun q hq hV => ?_⟩
    rw [Submodule.subtype_apply, LinearMap.smul_apply, (hkerρ y).1 hy q hq hV, smul_zero]
  have hvsA := vectorSpan_eq_of_core (V := (LinearMap.range ρ).map (𝐖[H, a]).subtype)
    (fun h hh => ⟨⟨h, LinearMap.mem_ker.2 hh.1.1⟩, (hrange _).2 hh.2, rfl⟩) hcoreA
  have hvsB := vectorSpan_eq_of_core (V := (LinearMap.ker ρ).map (𝐖[H, a]).subtype)
    (fun h hh => ⟨⟨h, LinearMap.mem_ker.2 hh.1.1⟩, (hkerρ _).2 hh.2, rfl⟩) hcoreB
  have hfd : FiniteDimensional ℝ 𝐖[H, a] := Module.finite_of_finrank_pos (by omega)
  have hrk := LinearMap.finrank_range_add_finrank_ker ρ
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hcoreA, hcoreB, ⟨hvsA, hvsB⟩, ?_⟩
  · rw [hAeq, Set.image_image]
    exact hpre.image ((𝐖[H, a]).subtype ∘ₗ ρ).toAffineMap
  · rw [hBeq, Set.image_image]
    exact hpre.image ((𝐖[H, a]).subtype ∘ₗ (LinearMap.id - ρ)).toAffineMap
  · refine centralAt_zero_of_forall_neg_mem fun h ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨?_, fun q hq => ?_⟩,
      fun q hq hV => ?_⟩
    · rw [LinearMap.neg_apply, h1, neg_zero]
    · rw [LinearMap.neg_apply, abs_neg]
      exact h2 q hq
    · rw [LinearMap.neg_apply, h3 q hq hV, neg_zero]
  · refine centralAt_zero_of_forall_neg_mem fun h ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨?_, fun q hq => ?_⟩,
      fun q hq hV => ?_⟩
    · rw [LinearMap.neg_apply, h1, neg_zero]
    · rw [LinearMap.neg_apply, abs_neg]
      exact h2 q hq
    · rw [LinearMap.neg_apply, h3 q hq hV, neg_zero]
  · rw [hvsA, hvsB, Submodule.finrank_map_subtype_eq, Submodule.finrank_map_subtype_eq, hrk, hW3]

end CentralAt

end KalaiD5
