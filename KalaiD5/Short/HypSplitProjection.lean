module

public import KalaiD5.Short.HypSplit
public import KalaiD5.Short.HypBipyramid
public import KalaiD5.Recognition.Factor
public import KalaiD5.Rigidity.Whiteley

@[expose] public section

/-!
# The projection onto the varying coordinates: clauses (c), (d) of the product splitting

Blueprint node `lem:hyp-split`, clauses (c) and (d) (chapter `hyperplane.tex`); manuscript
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

For `ρ : 𝐖[H, a] →ₗ[ℝ] 𝐖[H, a]`, the condition *Coord ρ* (written inline) says that for every
`h` and every vertex `q` of `P` in `H`, `(ρ h) q = h q` if `q` is varying and `(ρ h) q = 0`
otherwise; that is, `Ev ∘ ρ = p_J ∘ Ev` on `ker L`, with `Ev` indexed by all vertices of `P` in `H`
as in `HypSplit.lean`.

* `CentralAt.existsUnique_varyingProjection_of_faceCount_eq` (c): there is a unique `ρ` with
  Coord `ρ`. For `v, w ∈ vert S` with upper neighbours `v↑, w↑`, `v↑ - w↑ ∈ ker L` has the
  coordinates of `v - w` projected onto the varying ones (clause (b)); the differences `v - w`
  span `vectorSpan S = ker L` (`PolytopeSet.vectorSpan_extremePoints`), so by span induction every
  `h ∈ ker L` has such a "projected" partner, which is unique as `Ev` is injective
  (`eq_of_forall_extremePoints_inter_apply_eq`); `ρ` is the partner map.
* `CentralAt.varyingProjection_spec_of_faceCount_eq` (c): `ρ² = ρ`, `ker L = range ρ ⊕ ker ρ`
  (`LinearMap.IsIdempotentElem.isCompl`), and the descriptions of `U₁ = range ρ` and
  `U₂ = ker ρ` by vanishing coordinates.
* `CentralAt.polarFibreSection_eq_add_of_faceCount_eq` (d): `A = ρ(S)`, `B = (id - ρ)(S)` and
  `S = A + B`, where `A`, `B` are the sections of the cube `S` by the vanishing of the constant,
  resp. varying, coordinates.

The factors of clause (d) (`CentralAt.polarFibreSection_split_spec_of_faceCount_eq`) are in
`KalaiD5/Short/HypSplitFactors.lean`.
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

/-! ### Linear algebra of a coordinate projection, for an arbitrary set `V` of coordinates -/

section Coord

variable {W : Submodule ℝ (Module.Dual ℝ H)} {V : H → Prop}

/-- Two linear forms with the same "projected" coordinates (equal to those of `h` at `V`, zero
elsewhere) at all vertices of `P` in `H` are equal. -/
private theorem coord_eq (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H)
    {h x y : Module.Dual ℝ H}
    (hx : ∀ q : H, (q : E) ∈ extremePoints ℝ P → (V q → x q = h q) ∧ (¬ V q → x q = 0))
    (hy : ∀ q : H, (q : E) ∈ extremePoints ℝ P → (V q → y q = h q) ∧ (¬ V q → y q = 0)) :
    x = y :=
  eq_of_forall_extremePoints_inter_apply_eq hspan fun q hq => by
    by_cases hV : V q
    · rw [(hx q hq).1 hV, (hy q hq).1 hV]
    · rw [(hx q hq).2 hV, (hy q hq).2 hV]

/-- A map with the coordinate property sends `h` to any `x` with the projected coordinates of `h`. -/
private theorem apply_eq_of_coord
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ρ : W →ₗ[ℝ] W}
    (hρ : ∀ h : W, ∀ q : H, (q : E) ∈ extremePoints ℝ P →
      (V q → (ρ h : Module.Dual ℝ H) q = (h : Module.Dual ℝ H) q) ∧
      (¬ V q → (ρ h : Module.Dual ℝ H) q = 0))
    {h x : W} (hx : ∀ q : H, (q : E) ∈ extremePoints ℝ P →
      (V q → (x : Module.Dual ℝ H) q = (h : Module.Dual ℝ H) q) ∧
      (¬ V q → (x : Module.Dual ℝ H) q = 0)) :
    ρ h = x :=
  Subtype.ext (coord_eq hspan (hρ h) hx)

/-- If every `h ∈ W` has a partner in `W` with the projected coordinates, there is a unique linear
map `W → W` with the coordinate property. -/
private theorem existsUnique_coord
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H)
    (hex : ∀ h ∈ W, ∃ x ∈ W, ∀ q : H, (q : E) ∈ extremePoints ℝ P →
      (V q → x q = h q) ∧ (¬ V q → x q = 0)) :
    ∃! ρ : W →ₗ[ℝ] W, ∀ h : W, ∀ q : H, (q : E) ∈ extremePoints ℝ P →
      (V q → (ρ h : Module.Dual ℝ H) q = (h : Module.Dual ℝ H) q) ∧
      (¬ V q → (ρ h : Module.Dual ℝ H) q = 0) := by
  choose f hfW hf using hex
  let ρ : W →ₗ[ℝ] W :=
    { toFun := fun h => ⟨f h h.2, hfW h h.2⟩
      map_add' := fun h k => by
        apply Subtype.ext
        change f _ (h + k).2 = f _ h.2 + f _ k.2
        refine coord_eq hspan (hf _ (h + k).2) fun q hq => ?_
        obtain ⟨h1, h2⟩ := hf _ h.2 q hq
        obtain ⟨k1, k2⟩ := hf _ k.2 q hq
        refine ⟨fun hV => ?_, fun hV => ?_⟩
        · rw [LinearMap.add_apply, h1 hV, k1 hV, Submodule.coe_add, LinearMap.add_apply]
        · rw [LinearMap.add_apply, h2 hV, k2 hV, add_zero]
      map_smul' := fun c h => by
        apply Subtype.ext
        change f _ (c • h).2 = c • f _ h.2
        refine coord_eq hspan (hf _ (c • h).2) fun q hq => ?_
        obtain ⟨h1, h2⟩ := hf _ h.2 q hq
        refine ⟨fun hV => ?_, fun hV => ?_⟩
        · rw [LinearMap.smul_apply, h1 hV, Submodule.coe_smul, LinearMap.smul_apply]
        · rw [LinearMap.smul_apply, h2 hV, smul_zero] }
  refine ⟨ρ, fun h q hq => hf _ h.2 q hq, fun ρ' hρ' => ?_⟩
  exact LinearMap.ext fun h => Subtype.ext (coord_eq hspan (hρ' h) (hf _ h.2))

/-- The coordinate projection is idempotent, `W = range ρ ⊕ ker ρ`, and range and kernel are cut
out by the vanishing of the constant, resp. varying, coordinates. -/
private theorem coord_spec (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H)
    {ρ : W →ₗ[ℝ] W}
    (hρ : ∀ h : W, ∀ q : H, (q : E) ∈ extremePoints ℝ P →
      (V q → (ρ h : Module.Dual ℝ H) q = (h : Module.Dual ℝ H) q) ∧
      (¬ V q → (ρ h : Module.Dual ℝ H) q = 0)) :
    IsIdempotentElem ρ ∧ IsCompl (LinearMap.range ρ) (LinearMap.ker ρ) ∧
      (∀ h : W, h ∈ LinearMap.range ρ ↔
        ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ V q → (h : Module.Dual ℝ H) q = 0) ∧
      (∀ h : W, h ∈ LinearMap.ker ρ ↔
        ∀ q : H, (q : E) ∈ extremePoints ℝ P → V q → (h : Module.Dual ℝ H) q = 0) := by
  have hidem : IsIdempotentElem ρ := by
    refine LinearMap.ext fun h => ?_
    change ρ (ρ h) = ρ h
    exact apply_eq_of_coord hspan hρ fun q hq => ⟨fun _ => rfl, (hρ h q hq).2⟩
  refine ⟨hidem, LinearMap.IsIdempotentElem.isCompl hidem, fun h => ⟨?_, fun h0 => ?_⟩,
    fun h => ⟨fun h0 q hq hV => ?_, fun h0 => ?_⟩⟩
  · rintro ⟨k, rfl⟩ q hq hV
    exact (hρ k q hq).2 hV
  · exact ⟨h, apply_eq_of_coord hspan hρ fun q hq => ⟨fun _ => rfl, h0 q hq⟩⟩
  · rw [← (hρ h q hq).1 hV, LinearMap.mem_ker.1 h0]
    rfl
  · refine LinearMap.mem_ker.2 (apply_eq_of_coord hspan hρ fun q hq => ⟨fun hV => ?_, fun _ => ?_⟩)
    · rw [h0 q hq hV]
      rfl
    · rfl

end Coord

/-! ### The cube splitting -/

section Cube

variable {a : H} {V : H → Prop}

/-- **The cube splits along `range ρ` and `ker ρ`.** For the cube section
`C = {h | h a = 0 ∧ ∀ q, |h q| ≤ 1}` and a coordinate projection `ρ` on `ker (eval a)`:
`C ∩ {constant coordinates vanish} = ρ(C)`, `C ∩ {varying coordinates vanish} = (id - ρ)(C)`, and
`C` is their Minkowski sum. -/
private theorem cube_split (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H)
    {ρ : 𝐖[H, a] →ₗ[ℝ] 𝐖[H, a]}
    (hρ : ∀ h : 𝐖[H, a], ∀ q : H, (q : E) ∈ extremePoints ℝ P →
      (V q → (ρ h : Module.Dual ℝ H) q = (h : Module.Dual ℝ H) q) ∧
      (¬ V q → (ρ h : Module.Dual ℝ H) q = 0)) :
    {h : Module.Dual ℝ H | h a = 0 ∧ ∀ q : H, (q : E) ∈ extremePoints ℝ P → |h q| ≤ 1} ∩
        {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ V q → h q = 0} =
      ((↑) : 𝐖[H, a] → Module.Dual ℝ H) '' (ρ '' (((↑) : 𝐖[H, a] → Module.Dual ℝ H) ⁻¹'
        {h : Module.Dual ℝ H | h a = 0 ∧ ∀ q : H, (q : E) ∈ extremePoints ℝ P → |h q| ≤ 1})) ∧
    {h : Module.Dual ℝ H | h a = 0 ∧ ∀ q : H, (q : E) ∈ extremePoints ℝ P → |h q| ≤ 1} ∩
        {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → V q → h q = 0} =
      ((↑) : 𝐖[H, a] → Module.Dual ℝ H) '' ((LinearMap.id - ρ : 𝐖[H, a] →ₗ[ℝ] 𝐖[H, a]) ''
        (((↑) : 𝐖[H, a] → Module.Dual ℝ H) ⁻¹'
        {h : Module.Dual ℝ H | h a = 0 ∧ ∀ q : H, (q : E) ∈ extremePoints ℝ P → |h q| ≤ 1})) ∧
    {h : Module.Dual ℝ H | h a = 0 ∧ ∀ q : H, (q : E) ∈ extremePoints ℝ P → |h q| ≤ 1} =
      {h : Module.Dual ℝ H | h a = 0 ∧ ∀ q : H, (q : E) ∈ extremePoints ℝ P → |h q| ≤ 1} ∩
          {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ V q → h q = 0} +
        {h : Module.Dual ℝ H | h a = 0 ∧ ∀ q : H, (q : E) ∈ extremePoints ℝ P → |h q| ≤ 1} ∩
          {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → V q → h q = 0} := by
  obtain ⟨-, -, hrange, hker⟩ := coord_spec hspan hρ
  have hsub : ∀ k : 𝐖[H, a],
      (((LinearMap.id - ρ : 𝐖[H, a] →ₗ[ℝ] 𝐖[H, a]) k : 𝐖[H, a]) : Module.Dual ℝ H) =
      (k : Module.Dual ℝ H) - (ρ k : Module.Dual ℝ H) := fun k => by
    rw [LinearMap.sub_apply, LinearMap.id_apply, Submodule.coe_sub]
  have hA : {h : Module.Dual ℝ H | h a = 0 ∧ ∀ q : H, (q : E) ∈ extremePoints ℝ P → |h q| ≤ 1} ∩
        {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ V q → h q = 0} =
      ((↑) : 𝐖[H, a] → Module.Dual ℝ H) '' (ρ '' (((↑) : 𝐖[H, a] → Module.Dual ℝ H) ⁻¹'
        {h : Module.Dual ℝ H | h a = 0 ∧ ∀ q : H, (q : E) ∈ extremePoints ℝ P → |h q| ≤ 1})) := by
    ext h
    constructor
    · rintro ⟨hC, h0⟩
      have hW : h ∈ 𝐖[H, a] := LinearMap.mem_ker.2 hC.1
      refine ⟨⟨h, hW⟩, ⟨⟨h, hW⟩, hC, ?_⟩, rfl⟩
      exact apply_eq_of_coord hspan hρ fun q hq => ⟨fun _ => rfl, h0 q hq⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨⟨LinearMap.mem_ker.1 (ρ k).2, fun q hq => ?_⟩, fun q hq hV => (hρ k q hq).2 hV⟩
      by_cases hV : V q
      · rw [(hρ k q hq).1 hV]
        exact hk.2 q hq
      · rw [(hρ k q hq).2 hV, abs_zero]
        exact zero_le_one
  have hB : {h : Module.Dual ℝ H | h a = 0 ∧ ∀ q : H, (q : E) ∈ extremePoints ℝ P → |h q| ≤ 1} ∩
        {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → V q → h q = 0} =
      ((↑) : 𝐖[H, a] → Module.Dual ℝ H) '' ((LinearMap.id - ρ : 𝐖[H, a] →ₗ[ℝ] 𝐖[H, a]) ''
        (((↑) : 𝐖[H, a] → Module.Dual ℝ H) ⁻¹'
        {h : Module.Dual ℝ H | h a = 0 ∧ ∀ q : H, (q : E) ∈ extremePoints ℝ P → |h q| ≤ 1})) := by
    ext h
    constructor
    · rintro ⟨hC, h0⟩
      have hW : h ∈ 𝐖[H, a] := LinearMap.mem_ker.2 hC.1
      refine ⟨⟨h, hW⟩, ⟨⟨h, hW⟩, hC, ?_⟩, rfl⟩
      rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.mem_ker.1 ((hker ⟨h, hW⟩).2 h0),
        sub_zero]
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      have h2 : (ρ k : Module.Dual ℝ H) a = 0 := (ρ k).2
      refine ⟨⟨by rw [hsub, LinearMap.sub_apply, hk.1, h2, sub_zero], fun q hq => ?_⟩,
        fun q hq hV => ?_⟩
      · rw [hsub, LinearMap.sub_apply]
        by_cases hV : V q
        · rw [(hρ k q hq).1 hV, sub_self, abs_zero]
          exact zero_le_one
        · rw [(hρ k q hq).2 hV, sub_zero]
          exact hk.2 q hq
      · rw [hsub, LinearMap.sub_apply, (hρ k q hq).1 hV, sub_self]
  refine ⟨hA, hB, ?_⟩
  ext h
  constructor
  · intro hC
    have hW : h ∈ 𝐖[H, a] := LinearMap.mem_ker.2 hC.1
    refine ⟨ρ ⟨h, hW⟩, ?_, ((LinearMap.id - ρ : 𝐖[H, a] →ₗ[ℝ] 𝐖[H, a]) ⟨h, hW⟩ : 𝐖[H, a]), ?_,
      ?_⟩
    · rw [hA]
      exact ⟨_, ⟨⟨h, hW⟩, hC, rfl⟩, rfl⟩
    · rw [hB]
      exact ⟨_, ⟨⟨h, hW⟩, hC, rfl⟩, rfl⟩
    · rw [hsub]
      exact add_sub_cancel _ _
  · rintro ⟨x, ⟨⟨hxa, hxq⟩, hx0⟩, y, ⟨⟨hya, hyq⟩, hy0⟩, rfl⟩
    refine ⟨by rw [LinearMap.add_apply, hxa, hya, add_zero], fun q hq => ?_⟩
    by_cases hV : V q
    · rw [LinearMap.add_apply, hy0 q hq hV, add_zero]
      exact hxq q hq
    · rw [LinearMap.add_apply, hx0 q hq hV, zero_add]
      exact hyq q hq

end Cube

/-! ### The setting (Fib) -/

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

/-- **The image condition (c).** Under (Fib), every `h ∈ ker L` has a partner `x ∈ ker L` whose
coordinates are those of `h` at the varying vertices and `0` at the others. For a difference
`h = v - w` of vertices of `S`, `x = v↑ - w↑` (clause (b): `upperNeighbour_apply_of_varying` and
`upperNeighbour_apply_of_constant`; both upper neighbours have value `1 + t` at `a`); these
differences span `vectorSpan S = ker L` (`PolytopeSet.vectorSpan_extremePoints`), and the property
is linear. -/
private theorem exists_coord_of_mem_ker (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) :
    ∀ h ∈ 𝐖[H, a], ∃ x ∈ 𝐖[H, a], ∀ q : H, (q : E) ∈ extremePoints ℝ P →
      ((𝐕[P, H, a, t] q) → x q = h q) ∧ (¬ (𝐕[P, H, a, t] q) → x q = 0) := by
  obtain ⟨-, hpoly, hvs, -⟩ := polarFibreSection_setup hP hfull hc h5 hH hspan hker hMeq hp hp'
    ht0 ht1 ha ha0 h243
  intro h hh
  rw [← hvs, ← hpoly.vectorSpan_extremePoints, vectorSpan_def] at hh
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, w, hw, rfl⟩ := hx
    have hvU := existsUnique_upperNeighbour_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp
      hp' ht0 ht1 ha ha0 h243 hv
    have hwU := existsUnique_upperNeighbour_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp
      hp' ht0 ht1 ha ha0 h243 hw
    obtain ⟨v', ⟨hev, hv'a⟩, -⟩ := hvU.1
    obtain ⟨w', ⟨hew, hw'a⟩, -⟩ := hwU.1
    obtain ⟨hv'1, hv'T⟩ := hvU.2 v' hev hv'a
    obtain ⟨hw'1, -⟩ := hwU.2 w' hew hw'a
    refine ⟨v' - w', ?_, fun q hq => ⟨fun hV => ?_, fun hV => ?_⟩⟩
    · rw [LinearMap.mem_ker, map_sub, Module.Dual.eval_apply, Module.Dual.eval_apply, hv'1, hw'1,
        sub_self]
    · change (v' - w') q = (v - w) q
      rw [LinearMap.sub_apply, LinearMap.sub_apply,
        upperNeighbour_apply_of_varying_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp'
          ht0 ht1 ha ha0 h243 hv hev hv'a q hq hV,
        upperNeighbour_apply_of_varying_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp'
          ht0 ht1 ha ha0 h243 hw hew hw'a q hq hV]
    · push Not at hV
      rw [LinearMap.sub_apply,
        upperNeighbour_apply_of_constant_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp'
          ht0 ht1 ha ha0 h243 hw hew hw'a q hV v' hv'T, sub_self]
  | zero =>
    exact ⟨0, zero_mem _, fun q _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx'W, hx'⟩ := hx
    obtain ⟨y', hy'W, hy'⟩ := hy
    refine ⟨x' + y', add_mem hx'W hy'W, fun q hq => ⟨fun hV => ?_, fun hV => ?_⟩⟩
    · rw [LinearMap.add_apply, LinearMap.add_apply, (hx' q hq).1 hV, (hy' q hq).1 hV]
    · rw [LinearMap.add_apply, (hx' q hq).2 hV, (hy' q hq).2 hV, add_zero]
  | smul c x _ hx =>
    obtain ⟨x', hx'W, hx'⟩ := hx
    refine ⟨c • x', Submodule.smul_mem _ c hx'W, fun q hq => ⟨fun hV => ?_, fun hV => ?_⟩⟩
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, (hx' q hq).1 hV]
    · rw [LinearMap.smul_apply, (hx' q hq).2 hV, smul_zero]

/-- **Lemma `lem:hyp-split` (c), the projection onto the varying coordinates.** Under (Fib), there
is a unique linear map `ρ : ker L → ker L` with `(ρ h) q = h q` at the vertices `q` of `P` in `H`
whose coordinate varies on `vert T`, and `(ρ h) q = 0` at the others (`Ev ∘ ρ = p_J ∘ Ev`). -/
theorem existsUnique_varyingProjection_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) :
    ∃! ρ : 𝐖[H, a] →ₗ[ℝ] 𝐖[H, a], ∀ h : 𝐖[H, a], ∀ q : H, (q : E) ∈ extremePoints ℝ P →
      ((𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = (h : Module.Dual ℝ H) q) ∧
      (¬ (𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = 0) :=
  existsUnique_coord hspan (exists_coord_of_mem_ker hP hfull hc h5 hH hspan hker hMeq hp hp' ht0
    ht1 ha ha0 h243)

/-- **Lemma `lem:hyp-split` (c), `ker L = U₁ ⊕ U₂`.** For `ρ` as in
`existsUnique_varyingProjection_of_faceCount_eq`: `ρ² = ρ`, so `ker L = range ρ ⊕ ker ρ`
(`LinearMap.IsIdempotentElem.isCompl`); `U₁ = range ρ` consists of the `h ∈ ker L` vanishing at
the constant coordinates and `U₂ = ker ρ` of those vanishing at the varying ones. Only the
injectivity of `Ev` (`hspan`) is used. -/
theorem varyingProjection_spec_of_faceCount_eq
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {t : ℝ} {a : H}
    {ρ : 𝐖[H, a] →ₗ[ℝ] 𝐖[H, a]}
    (hρ : ∀ h : 𝐖[H, a], ∀ q : H, (q : E) ∈ extremePoints ℝ P →
      ((𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = (h : Module.Dual ℝ H) q) ∧
      (¬ (𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = 0)) :
    IsIdempotentElem ρ ∧ IsCompl (LinearMap.range ρ) (LinearMap.ker ρ) ∧
      (∀ h : 𝐖[H, a], h ∈ LinearMap.range ρ ↔ ∀ q : H, (q : E) ∈ extremePoints ℝ P →
        ¬ (𝐕[P, H, a, t] q) → (h : Module.Dual ℝ H) q = 0) ∧
      (∀ h : 𝐖[H, a], h ∈ LinearMap.ker ρ ↔ ∀ q : H, (q : E) ∈ extremePoints ℝ P →
        (𝐕[P, H, a, t] q) → (h : Module.Dual ℝ H) q = 0) :=
  coord_spec hspan hρ

/-- **Lemma `lem:hyp-split` (d), `S = A + B`.** Under (Fib), for `ρ` as in
`existsUnique_varyingProjection_of_faceCount_eq`, put `A = S ∩ {constant coordinates vanish}` and
`B = S ∩ {varying coordinates vanish}`. Then `A = ρ(S)`, `B = (id - ρ)(S)` and `S = A + B`
(Minkowski sum; the product `S = A × B` of L188). Proof: `S` is the section of the cube
(`polarFibreSection_eq_of_faceCount_eq`), and the cube splits along the coordinates. -/
theorem polarFibreSection_eq_add_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) {ρ : 𝐖[H, a] →ₗ[ℝ] 𝐖[H, a]}
    (hρ : ∀ h : 𝐖[H, a], ∀ q : H, (q : E) ∈ extremePoints ℝ P →
      ((𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = (h : Module.Dual ℝ H) q) ∧
      (¬ (𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = 0)) :
    𝐊[P, H, a, 1 - t] ∩
        {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, t] q) → h q = 0} =
      ((↑) : 𝐖[H, a] → Module.Dual ℝ H) ''
        (ρ '' (((↑) : 𝐖[H, a] → Module.Dual ℝ H) ⁻¹' 𝐊[P, H, a, 1 - t])) ∧
    𝐊[P, H, a, 1 - t] ∩
        {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → (𝐕[P, H, a, t] q) → h q = 0} =
      ((↑) : 𝐖[H, a] → Module.Dual ℝ H) '' ((LinearMap.id - ρ : 𝐖[H, a] →ₗ[ℝ] 𝐖[H, a]) ''
        (((↑) : 𝐖[H, a] → Module.Dual ℝ H) ⁻¹' 𝐊[P, H, a, 1 - t])) ∧
    𝐊[P, H, a, 1 - t] =
      𝐊[P, H, a, 1 - t] ∩
          {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, t] q) → h q = 0} +
        𝐊[P, H, a, 1 - t] ∩
          {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → (𝐕[P, H, a, t] q) → h q = 0} := by
  obtain ⟨hSeq, -⟩ := polarFibreSection_setup hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha
    ha0 h243
  rw [hSeq]
  exact cube_split hspan hρ

end CentralAt

end KalaiD5
