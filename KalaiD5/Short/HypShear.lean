module

public import KalaiD5.Short.HypSplitFactors
public import KalaiD5.Short.HypTop

@[expose] public section

/-!
# The shear: `v↑ = ρ(v) + o`, `T = A + o` and `K = A + conv(B ∪ {±o})`

Blueprint node `lem:hyp-top`, clauses (b) and (c) (chapter `hyperplane.tex`);
manuscript `kalai_d5_reduced.tex` L188–L190 ("so `T = A + o` for a fixed vector `o`, and
`K = conv(S ∪ ±T) = A × bipyr(B)`").

Setting (*Fib*): exactly the hypotheses of `CentralAt.polarFibreSection_eq_add_of_faceCount_eq`
(`E` an arbitrary real vector space with `finrank ℝ E = 5`, `s(P) = 243`), including the linear map
`ρ : ker L → ker L` with the coordinate condition `hρ`. The local notations `𝐊`, `𝐓`, `𝐖`, `𝐕` are
copied verbatim from `HypSplitProjection.lean` and are purely syntactic (no new definition):
`S = 𝐊[P, H, a, 1 - t]`, `K = 𝐊[P, H, a, 1 + t]`, `T = 𝐓[P, H, a, t] = K ∩ {h a = 1 + t}`,
`ker L = 𝐖[H, a]`, and `𝐕[P, H, a, t] q` says that the coordinate at `q` varies on `vert T`.
`A = S ∩ {constant coordinates vanish}` and `B = S ∩ {varying coordinates vanish}` are written
inline, exactly as in `CentralAt.polarFibreSection_eq_add_of_faceCount_eq`. The heights are
`±(1 + t)` (`t = 1` is proved inside), so `o a = 1 + t` is the blueprint's `L(o) = 2`.

* `CentralAt.exists_upperNeighbour_eq_add_of_faceCount_eq` (b): there is `o` with `o a = 1 + t`
  and `v↑ = ρ v + o` for every vertex `v` of `S`. Fix a vertex `v₀` of `S`, put
  `o = v₀↑ - ρ v₀` and compare the coordinates at the vertices `q` of `P` in `H`
  (`CentralAt.upperNeighbour_apply_of_varying_of_faceCount_eq`,
  `CentralAt.upperNeighbour_apply_of_constant_of_faceCount_eq`, `hρ`); conclude by the
  injectivity of `Ev` (`eq_of_forall_extremePoints_inter_apply_eq`).
* `CentralAt.polarFibreTop_eq_add_of_faceCount_eq` (b): `T = A + {o}` and
  `K ∩ {h a = -(1 + t)} = A + {-o}`. `vert T = ρ(vert S) + o`
  (`CentralAt.extremePoints_polarFibreTop_eq_of_faceCount_eq`), `T = conv vert T` (a face of the
  polytope `K`), `A = ρ(S)` (`CentralAt.polarFibreSection_eq_add_of_faceCount_eq`) and `ρ` commutes
  with convex hulls (`LinearMap.image_convexHull`); the bottom follows from `K = -K`, `A = -A`.
* `CentralAt.polarFibreBase_eq_add_convexHull_of_faceCount_eq` (c): `H* = ker L ⊕ ℝ o` and
  `K = A + conv(B ∪ {o, -o})`. Every vertex of `K` lies in `S`, `T` or `-T`
  (`CentralAt.polarFibreVertex_apply_of_faceCount_eq`), so `K = conv(S ∪ T ∪ -T)`, and
  `S ∪ T ∪ -T = A + (B ∪ {o, -o})`; finish with `convexHull_add` and the convexity of `A`.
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

/-- Under (Fib), `S` is a polytope: as `t = 1`, it is the section `K ∩ {h a = 0}` of the
polytope `K` (`PolytopeSet.polytopeSet_inter_setOf_eq`). -/
private theorem polarFibreSection_polytopeSet (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) :
    PolytopeSet (𝐊[P, H, a, 1 - t]) := by
  have ht := polarFibre_eq_one_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha
    ha0 h243
  have hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4 := by
    rw [hMeq]
    exact ncard_insert_four_le _ _ _ _
  obtain ⟨hKP, -⟩ := polarFibre_inter_abs_le_spec hP hfull hc h5 hH hM hspan a (c := 1 + t)
    (by linarith)
  have := PolytopeSet.polytopeSet_inter_setOf_eq (g := Module.Dual.eval ℝ H a) (δ := 0) hKP
  convert this using 1
  ext h
  simp only [mem_inter_iff, mem_ofPred_eq, Module.Dual.eval_apply, ht, sub_self,
    abs_nonpos_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by rw [h2, abs_zero]; norm_num⟩, h2⟩
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩

/-- Under (Fib) (`t = 1`), every point of `S` lies in `ker L`. -/
private theorem apply_eq_zero_of_mem_polarFibreSection {t : ℝ} (ht : t = 1) {a : H}
    {v : Module.Dual ℝ H} (hv : v ∈ 𝐊[P, H, a, 1 - t]) : v a = 0 := by
  have h1 : |v a| ≤ 1 - t := hv.2
  rw [ht, sub_self] at h1
  exact abs_nonpos_iff.1 h1

/-- **Lemma `lem:hyp-top` (b), the shear `v↑ = ρ(v) + o`.** Under (Fib), for `ρ` as in
`existsUnique_varyingProjection_of_faceCount_eq`, there is `o ∈ H*` with `o a = 1 + t` (the
blueprint's `L(o) = 2`) such that for every vertex `w` of `S` (an element of `ker L`) the upper
neighbour `v'` of `w` (`[w, v']` an edge of `K`, `v' a > 0`) is `ρ w + o`. Proof: `o = v₀↑ - ρ v₀`
for a fixed vertex `v₀` of `S`; the coordinates agree at the varying vertices by
`upperNeighbour_apply_of_varying_of_faceCount_eq` and at the constant ones by
`upperNeighbour_apply_of_constant_of_faceCount_eq`, so `Ev` injective concludes. -/
theorem exists_upperNeighbour_eq_add_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) {ρ : 𝐖[H, a] →ₗ[ℝ] 𝐖[H, a]}
    (hρ : ∀ h : 𝐖[H, a], ∀ q : H, (q : E) ∈ extremePoints ℝ P →
      ((𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = (h : Module.Dual ℝ H) q) ∧
      (¬ (𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = 0)) :
    ∃ o : Module.Dual ℝ H, o a = 1 + t ∧ ∀ w : 𝐖[H, a],
      (w : Module.Dual ℝ H) ∈ extremePoints ℝ (𝐊[P, H, a, 1 - t]) →
      ∀ v', IsEdge (𝐊[P, H, a, 1 + t]) (w : Module.Dual ℝ H) v' → 0 < v' a →
        v' = (ρ w : Module.Dual ℝ H) + o := by
  have ht := polarFibre_eq_one_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha
    ha0 h243
  have hSpoly := polarFibreSection_polytopeSet hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha
    ha0 h243
  have h0S : (0 : Module.Dual ℝ H) ∈ 𝐊[P, H, a, 1 - t] :=
    ⟨zero_mem_polar _, by
      show |(0 : Module.Dual ℝ H) a| ≤ 1 - t
      rw [LinearMap.zero_apply, abs_zero]
      linarith⟩
  obtain ⟨v₀, hv₀⟩ := hSpoly.extremePoints_nonempty ⟨0, h0S⟩
  have hU := existsUnique_upperNeighbour_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp'
    ht0 ht1 ha ha0 h243 hv₀
  obtain ⟨v₀', ⟨he₀, hpos₀⟩, -⟩ := hU.1
  obtain ⟨hv₀'a, hv₀'T⟩ := hU.2 v₀' he₀ hpos₀
  let w₀ : 𝐖[H, a] := ⟨v₀, LinearMap.mem_ker.2 (apply_eq_zero_of_mem_polarFibreSection ht hv₀.1)⟩
  refine ⟨v₀' - (ρ w₀ : Module.Dual ℝ H), ?_, fun w hw v' he hpos => ?_⟩
  · have h0 : (ρ w₀ : Module.Dual ℝ H) a = 0 := (ρ w₀).2
    rw [LinearMap.sub_apply, h0, hv₀'a, sub_zero]
  · apply eq_of_forall_extremePoints_inter_apply_eq hspan
    intro q hq
    rw [LinearMap.add_apply, LinearMap.sub_apply]
    by_cases hV : 𝐕[P, H, a, t] q
    · rw [upperNeighbour_apply_of_varying_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp'
          ht0 ht1 ha ha0 h243 hw he hpos q hq hV,
        upperNeighbour_apply_of_varying_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp'
          ht0 ht1 ha ha0 h243 hv₀ he₀ hpos₀ q hq hV,
        (hρ w q hq).1 hV, (hρ w₀ q hq).1 hV]
      simp [w₀]
    · have hconst := hV
      push Not at hconst
      rw [upperNeighbour_apply_of_constant_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp'
          ht0 ht1 ha ha0 h243 hw he hpos q hconst v₀' hv₀'T,
        (hρ w q hq).2 hV, (hρ w₀ q hq).2 hV]
      ring

/-- **Lemma `lem:hyp-top` (b), the top is a translate of `A`.** Under (Fib), for `ρ` as in
`existsUnique_varyingProjection_of_faceCount_eq`, `A` as in
`polarFibreSection_eq_add_of_faceCount_eq`, and `o` with `v↑ = ρ v + o` for every vertex `v` of `S`
(`exists_upperNeighbour_eq_add_of_faceCount_eq`; the height `o a = 1 + t` is not needed here):
`T = A + {o}` and
`K ∩ {h a = -(1 + t)} = A + {-o}`. Proof: `vert T = ρ(vert S) + o`
(`extremePoints_polarFibreTop_eq_of_faceCount_eq`), `T = conv vert T` (`T` is a face of the
polytope `K`), and `conv ρ(vert S) = ρ(conv vert S) = ρ(S) = A` (`LinearMap.image_convexHull`);
the bottom is `-T = -A - o = A - o` (`polarFibreTop_spec_of_faceCount_eq`, `A = -A`). -/
theorem polarFibreTop_eq_add_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) {ρ : 𝐖[H, a] →ₗ[ℝ] 𝐖[H, a]}
    (hρ : ∀ h : 𝐖[H, a], ∀ q : H, (q : E) ∈ extremePoints ℝ P →
      ((𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = (h : Module.Dual ℝ H) q) ∧
      (¬ (𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = 0))
    {o : Module.Dual ℝ H}
    (hov : ∀ w : 𝐖[H, a], (w : Module.Dual ℝ H) ∈ extremePoints ℝ (𝐊[P, H, a, 1 - t]) →
      ∀ v', IsEdge (𝐊[P, H, a, 1 + t]) (w : Module.Dual ℝ H) v' → 0 < v' a →
        v' = (ρ w : Module.Dual ℝ H) + o) :
    𝐓[P, H, a, t] =
        (𝐊[P, H, a, 1 - t] ∩
          {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, t] q) → h q = 0}) + {o} ∧
      𝐊[P, H, a, 1 + t] ∩ {h | h a = -(1 + t)} =
        (𝐊[P, H, a, 1 - t] ∩
          {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, t] q) → h q = 0}) + {-o} := by
  have ht := polarFibre_eq_one_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha
    ha0 h243
  have hSpoly := polarFibreSection_polytopeSet hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha
    ha0 h243
  have hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4 := by
    rw [hMeq]
    exact ncard_insert_four_le _ _ _ _
  obtain ⟨hKP, -⟩ := polarFibre_inter_abs_le_spec hP hfull hc h5 hH hM hspan a (c := 1 + t)
    (by linarith)
  obtain ⟨hTface, -, -, hTneg⟩ := polarFibreTop_spec_of_faceCount_eq hP hfull hc h5 hH hspan hker
    hMeq hp hp' ht0 ht1 ha ha0 h243
  have hvT := extremePoints_polarFibreTop_eq_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp
    hp' ht0 ht1 ha ha0 h243
  obtain ⟨hAeq, -, -⟩ := polarFibreSection_eq_add_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq
    hp hp' ht0 ht1 ha ha0 h243 hρ
  obtain ⟨⟨-, -, hAc, -⟩, -⟩ := polarFibreSection_split_spec_of_faceCount_eq hP hfull hc h5 hH
    hspan hker hMeq hp hp' ht0 ht1 ha ha0 h243 hρ
  set A := 𝐊[P, H, a, 1 - t] ∩
    {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, t] q) → h q = 0} with hAdef
  -- the vertices of `S`, pulled back to `ker L`
  set Y : Set 𝐖[H, a] :=
    ((↑) : 𝐖[H, a] → Module.Dual ℝ H) ⁻¹' extremePoints ℝ (𝐊[P, H, a, 1 - t]) with hY
  have hYimg : (𝐖[H, a]).subtype '' Y = extremePoints ℝ (𝐊[P, H, a, 1 - t]) := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hv
      exact ⟨⟨v, LinearMap.mem_ker.2 (apply_eq_zero_of_mem_polarFibreSection ht hv.1)⟩, hv, rfl⟩
  have hconvY : convexHull ℝ Y = ((↑) : 𝐖[H, a] → Module.Dual ℝ H) ⁻¹' 𝐊[P, H, a, 1 - t] := by
    rw [← hSpoly.convexHull_extremePoints, ← hYimg, ← LinearMap.image_convexHull]
    exact (Set.preimage_image_eq _ Subtype.coe_injective).symm
  have hA : A = convexHull ℝ (((𝐖[H, a]).subtype ∘ₗ ρ) '' Y) := by
    rw [hAeq, ← hconvY, ← LinearMap.image_convexHull, LinearMap.coe_comp, Set.image_comp]
    rfl
  have hvT' : extremePoints ℝ (𝐓[P, H, a, t]) = (((𝐖[H, a]).subtype ∘ₗ ρ) '' Y) + {o} := by
    rw [hvT, Set.add_singleton]
    ext v'
    constructor
    · rintro ⟨v, hv, he, hpos⟩
      have hvw := LinearMap.mem_ker.2 (apply_eq_zero_of_mem_polarFibreSection ht hv.1)
      exact ⟨(ρ ⟨v, hvw⟩ : Module.Dual ℝ H), ⟨⟨v, hvw⟩, hv, rfl⟩,
        (hov ⟨v, hvw⟩ hv v' he hpos).symm⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      obtain ⟨v', ⟨he, hpos⟩, -⟩ := (existsUnique_upperNeighbour_of_faceCount_eq hP hfull hc h5 hH
        hspan hker hMeq hp hp' ht0 ht1 ha ha0 h243 hw).1
      have hv' : (fun x ↦ x + o) (((𝐖[H, a]).subtype ∘ₗ ρ) w) = v' :=
        (hov w hw v' he hpos).symm
      rw [hv']
      exact ⟨w, hw, he, hpos⟩
  have hT : 𝐓[P, H, a, t] = A + {o} := by
    rw [← (IsFaceOf.polytopeSet hKP hTface).convexHull_extremePoints, hvT', convexHull_add,
      convexHull_singleton, hA]
  refine ⟨hT, ?_⟩
  rw [hTneg, hT, neg_add, Set.neg_singleton, hAc.neg_eq]

/-- `ker L` and `ℝ o` are complements in `H*` as soon as `o a ≠ 0`. -/
private theorem isCompl_ker_eval_span_singleton {a : H} {o : Module.Dual ℝ H} (ho : o a ≠ 0) :
    IsCompl (LinearMap.ker (Module.Dual.eval ℝ H a)) (ℝ ∙ o) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hxo
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxo
    have h0 : c * o a = 0 := by
      have := LinearMap.mem_ker.1 hx
      rwa [Module.Dual.eval_apply, LinearMap.smul_apply, smul_eq_mul] at this
    rw [(mul_eq_zero.1 h0).resolve_right ho, zero_smul]
  · rw [codisjoint_iff, sup_comm]
    exact LinearMap.span_singleton_sup_ker_eq_top _ (by rwa [Module.Dual.eval_apply])

/-- **Lemma `lem:hyp-top` (c), `K = A + conv(B ∪ {±o})`.** Under (Fib), for `ρ`, `A`, `B` as in
`polarFibreSection_eq_add_of_faceCount_eq` and `o` with `o a = 1 + t` and `v↑ = ρ v + o` for every
vertex `v` of `S` (`exists_upperNeighbour_eq_add_of_faceCount_eq`): `H* = ker L ⊕ ℝ o` (so
`H* = U₁ ⊕ U₂ ⊕ ℝ o` with `varyingProjection_spec_of_faceCount_eq`), and
`K = A + conv(B ∪ {o, -o})`, the product of `A` and the bipyramid over `B` with apices `±o`.
Proof: every vertex of `K` has height `0` or `±(1 + t)` (`polarFibreVertex_apply_of_faceCount_eq`),
so `K = conv(S ∪ T ∪ -T)`; `S = A + B`, `T = A + o`, `-T = A - o`
(`polarFibreTop_eq_add_of_faceCount_eq`), so `S ∪ T ∪ -T = A + (B ∪ {o, -o})`, and
`conv(A + M) = A + conv M` for convex `A` (`convexHull_add`). -/
theorem polarFibreBase_eq_add_convexHull_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) {ρ : 𝐖[H, a] →ₗ[ℝ] 𝐖[H, a]}
    (hρ : ∀ h : 𝐖[H, a], ∀ q : H, (q : E) ∈ extremePoints ℝ P →
      ((𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = (h : Module.Dual ℝ H) q) ∧
      (¬ (𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = 0))
    {o : Module.Dual ℝ H} (ho : o a = 1 + t)
    (hov : ∀ w : 𝐖[H, a], (w : Module.Dual ℝ H) ∈ extremePoints ℝ (𝐊[P, H, a, 1 - t]) →
      ∀ v', IsEdge (𝐊[P, H, a, 1 + t]) (w : Module.Dual ℝ H) v' → 0 < v' a →
        v' = (ρ w : Module.Dual ℝ H) + o) :
    IsCompl (LinearMap.ker (Module.Dual.eval ℝ H a)) (ℝ ∙ o) ∧
      𝐊[P, H, a, 1 + t] =
        (𝐊[P, H, a, 1 - t] ∩
          {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, t] q) → h q = 0}) +
        convexHull ℝ ((𝐊[P, H, a, 1 - t] ∩
          {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → (𝐕[P, H, a, t] q) → h q = 0}) ∪
            {o, -o}) := by
  refine ⟨isCompl_ker_eval_span_singleton (by rw [ho]; linarith), ?_⟩
  have hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4 := by
    rw [hMeq]
    exact ncard_insert_four_le _ _ _ _
  obtain ⟨hKP, -⟩ := polarFibre_inter_abs_le_spec hP hfull hc h5 hH hM hspan a (c := 1 + t)
    (by linarith)
  -- `K = conv(S ∪ T ∪ -T)`: every vertex of `K` lies in one of the three pieces
  have hKeq : 𝐊[P, H, a, 1 + t] = convexHull ℝ (𝐊[P, H, a, 1 - t] ∪ 𝐓[P, H, a, t] ∪
      (𝐊[P, H, a, 1 + t] ∩ {h | h a = -(1 + t)})) := by
    apply subset_antisymm
    · intro x hx
      rw [← hKP.convexHull_extremePoints] at hx
      refine convexHull_mono ?_ hx
      intro v hv
      rcases polarFibreVertex_apply_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp' ht0
        ht1 ha ha0 h243 hv with h | h | h
      · exact Or.inr ⟨hv.1, h⟩
      · refine Or.inl (Or.inl ⟨hv.1.1, ?_⟩)
        show |v a| ≤ 1 - t
        rw [h, abs_zero]
        linarith
      · exact Or.inl (Or.inr ⟨hv.1, h⟩)
    · refine convexHull_min (union_subset (union_subset ?_ inter_subset_left) inter_subset_left)
        hKP.convex
      intro v hv
      refine ⟨hv.1, ?_⟩
      have h1 : |v a| ≤ 1 - t := hv.2
      show |v a| ≤ 1 + t
      linarith
  obtain ⟨hT, hTneg⟩ := polarFibreTop_eq_add_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp
    hp' ht0 ht1 ha ha0 h243 hρ hov
  obtain ⟨-, -, hSAB⟩ := polarFibreSection_eq_add_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq
    hp hp' ht0 ht1 ha ha0 h243 hρ
  obtain ⟨⟨hApoly, -⟩, -⟩ := polarFibreSection_split_spec_of_faceCount_eq hP hfull hc h5 hH
    hspan hker hMeq hp hp' ht0 ht1 ha ha0 h243 hρ
  set A := 𝐊[P, H, a, 1 - t] ∩
    {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, t] q) → h q = 0} with hAdef
  set B := 𝐊[P, H, a, 1 - t] ∩
    {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → (𝐕[P, H, a, t] q) → h q = 0} with hBdef
  refine hKeq.trans ?_
  rw [hSAB, hT, hTneg, ← Set.add_union, ← Set.add_union, convexHull_add,
    hApoly.convex.convexHull_eq, Set.union_assoc, ← Set.insert_eq]

end CentralAt

end KalaiD5
