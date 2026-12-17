module

public import KalaiD5.Short.HypSplitFactors
public import KalaiD5.Short.HypBound
public import KalaiD5.Hanner.SymmetricFaces
public import KalaiD5.Geometry.Exposed

@[expose] public section

/-!
# The factors `A` and `B` of `S = A + B` are Hanner in `U₁` and `U₂`

Blueprint node `lem:hyp-conclusion`, clause (c) (chapter `hyperplane.tex`); manuscript `kalai_d5_reduced.tex` L191–L192 ("The nontrivial factors `A, B` are
Hanner as centrally symmetric faces of `S`").

Setting (*Fib*): exactly the hypotheses of `CentralAt.polarFibreSection_eq_add_of_faceCount_eq`
(`E` an arbitrary real vector space with `finrank ℝ E = 5`, `s(P) = 243`), including the linear map
`ρ : ker L → ker L` with the coordinate condition `hρ`. The local notations `𝐊`, `𝐓`, `𝐖`, `𝐕` are
copied verbatim from `HypShear.lean` (`𝐓` is needed by `𝐕`) and are purely syntactic (no new
definition): `S = 𝐊[P, H, a, 1 - t]`, `ker L = 𝐖[H, a]`, and `𝐕[P, H, a, t] q` says that the
coordinate at `q` varies on the vertices of the top `T`. As in
`CentralAt.polarFibreSection_eq_add_of_faceCount_eq`, `A = S ∩ {constant coordinates vanish}` and
`B = S ∩ {varying coordinates vanish}` are written inline; `U₁ = range ρ` and `U₂ = ker ρ` are
pushed into `H*` along the inclusion of `ker L`.

* `isFaceOf_add_singleton_of_subset` (general): if `S = A + B` is convex, `A` lies in `ker π` and
  `B` in the fixed points of a linear map `π : W → W` on a subspace `W`, and `B` is a polytope, then
  `A + {b₀}` is a face of `S` for every vertex `b₀` of `B`. Some `ψ` exposes `{b₀}` in `B`
  (`IsFaceOf.exists_eq_argmax`); an extension `φ` of `ψ ∘ π` from `W` to the whole space
  (`LinearMap.exists_extend`) has `φ (a + b) = ψ b`, so its maximizers on `S` are `A + {b₀}`
  (`isFaceOf_argmax`). This is the blueprint argument with `π = id - ρ`.
* `HannerIn.hannerIn_span_of_isFaceOf_add_singleton` (general): if `S` is Hanner, `A = -A` is
  nonempty and `A + {b₀}` is a face of `S`, then `A` is Hanner in its span. This is
  `HannerIn.hannerIn_span_sub_of_centralAt` (`lem:hanner-facts` (d)) for the face `A + {b₀}`,
  centred at `b₀`, since `(A + {b₀}) - b₀ = A`.
* `CentralAt.isFaceOf_add_singleton_polarFibreSection_of_faceCount_eq`: under (*Fib*), `A + {b₀}`
  and `{a₀} + B` are faces of `S` for vertices `b₀` of `B` and `a₀` of `A`, from
  `A = ρ(S)`, `B = (id - ρ)(S)`, `S = A + B` (`CentralAt.polarFibreSection_eq_add_of_faceCount_eq`).
* `CentralAt.polarFibreSection_factors_hannerIn_of_faceCount_eq`: under (*Fib*),
  `HannerIn U₁ A` and `HannerIn U₂ B`. `S` is Hanner in its span
  (`CentralAt.polarFibre_hannerIn_of_faceCount_eq`), the faces above are centrally symmetric about
  `b₀` and `a₀`, and `span A = vectorSpan A = U₁`, `span B = vectorSpan B = U₂`
  (`CentralAt.polarFibreSection_split_spec_of_faceCount_eq`, `0 ∈ A`, `0 ∈ B`). The trivial cases
  `U₁ = 0` or `U₂ = 0` need no separate treatment: then `A = {0}` (resp. `B = {0}`) and the face
  argument still applies.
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

section General

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- **The translate `A + {b₀}` is a face of `S = A + B`.** Let `π : W → W` be linear on a subspace
`W` of `F`, `A ⊆ ker π` and `B ⊆ {w | π w = w}` (both inside `W`), `S = A + B` convex, and `B` a
polytope. Then `A + {b₀}` is a face of `S` for every vertex `b₀` of `B`: if `ψ` exposes `{b₀}` in
`B` and `φ` extends `ψ ∘ π` to `F`, then `φ (a + b) = ψ b`, so the maximizers of `φ` on `S` are the
`a + b₀`. (Blueprint `lem:hyp-conclusion` (c), with `π = id - ρ`.) -/
theorem isFaceOf_add_singleton_of_subset {W : Submodule ℝ F} (π : W →ₗ[ℝ] W) {S A B : Set F}
    (hS : Convex ℝ S) (hSeq : S = A + B)
    (hA : A ⊆ ((↑) : W → F) '' (LinearMap.ker π : Set W))
    (hB : B ⊆ ((↑) : W → F) '' {w | π w = w}) (hBP : PolytopeSet B) {b₀ : F}
    (hb₀ : b₀ ∈ extremePoints ℝ B) :
    IsFaceOf (A + {b₀}) S := by
  obtain ⟨ψ, hψ⟩ := IsFaceOf.exists_eq_argmax hBP
    ⟨convex_singleton b₀, isExtreme_singleton.2 hb₀⟩ (singleton_nonempty b₀)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (ψ ∘ₗ W.subtype ∘ₗ π)
  -- the extension only sees the `B`-component
  have key : ∀ x ∈ A, ∀ y ∈ B, φ (x + y) = ψ y := by
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := hA hx
    obtain ⟨v, hv, rfl⟩ := hB hy
    have hu' : π u = 0 := hu
    have hv' : π v = v := hv
    have h := LinearMap.congr_fun hφ (u + v)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, map_add, hu',
      hv', ZeroMemClass.coe_zero, map_zero, zero_add] at h
    rw [← h, map_add]
  have hb₀B : b₀ ∈ B := hb₀.1
  have hmax : ∀ y ∈ B, ψ y ≤ ψ b₀ := by
    have h : b₀ ∈ ({b₀} : Set F) := rfl
    rw [hψ] at h
    exact h.2
  have huniq : ∀ y ∈ B, (∀ z ∈ B, ψ z ≤ ψ y) → y = b₀ := fun y hy h => by
    have h' : y ∈ {x ∈ B | ∀ z ∈ B, ψ z ≤ ψ x} := ⟨hy, h⟩
    rw [← hψ] at h'
    exact h'
  have heq : A + {b₀} = {x ∈ S | ∀ y ∈ S, φ y ≤ φ x} := by
    ext x
    constructor
    · rintro ⟨x', hx', b, hb, rfl⟩
      rw [mem_singleton_iff.1 hb]
      refine ⟨hSeq ▸ add_mem_add hx' hb₀B, fun y hy => ?_⟩
      rw [hSeq] at hy
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
      rw [key y₁ hy₁ y₂ hy₂, key x' hx' b₀ hb₀B]
      exact hmax y₂ hy₂
    · rintro ⟨hx, hxmax⟩
      rw [hSeq] at hx
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
      have hx₂b : x₂ = b₀ := huniq x₂ hx₂ fun z hz => by
        have h := hxmax (x₁ + z) (hSeq ▸ add_mem_add hx₁ hz)
        rwa [key x₁ hx₁ z hz, key x₁ hx₁ x₂ hx₂] at h
      exact ⟨x₁, hx₁, b₀, rfl, by rw [hx₂b]⟩
  rw [heq]
  exact isFaceOf_argmax hS φ

/-- **A centrally symmetric translate face makes the factor Hanner.** If `S` is a Hanner polytope,
`A` is nonempty and centred at `0`, and `A + {b₀}` is a face of `S`, then `A` is a Hanner polytope in
its linear span. The face `A + {b₀}` is centred at `b₀`, and `(A + {b₀}) - b₀ = A`, so this is
`HannerIn.hannerIn_span_sub_of_centralAt` (`lem:hanner-facts` (d)). -/
theorem HannerIn.hannerIn_span_of_isFaceOf_add_singleton {U : Submodule ℝ F} {S A : Set F}
    (hS : HannerIn U S) {b₀ : F} (hface : IsFaceOf (A + {b₀}) S) (hA : CentralAt 0 A)
    (hne : A.Nonempty) :
    HannerIn (Submodule.span ℝ A) A := by
  have himg : (fun x => x - b₀) '' (A + {b₀}) = A := by
    rw [Set.add_singleton, Set.image_image]
    simp only [add_sub_cancel_right, image_id']
  have hc : CentralAt b₀ (A + {b₀}) := by
    rw [← centralAt_zero_image_sub_iff, himg]
    exact hA
  let K : Face S := ⟨A + {b₀}, hface⟩
  have hK : (K : Set F) = A + {b₀} := rfl
  have h := hS.hannerIn_span_sub_of_centralAt K (by rw [hK]; exact hne.add (singleton_nonempty b₀))
    (by rw [hK]; exact hc)
  rwa [hK, himg] at h

/-- For a set containing `0`, the linear span is the vector span. -/
theorem span_eq_vectorSpan_of_zero_mem {A : Set F} (h0 : (0 : F) ∈ A) :
    Submodule.span ℝ A = vectorSpan ℝ A := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ h0]
  simp

end General

namespace CentralAt

/-- **Lemma `lem:hyp-conclusion` (c), the faces.** Under (*Fib*), with `A`, `B` as in
`CentralAt.polarFibreSection_eq_add_of_faceCount_eq`: for every vertex `b₀` of `B`, `A + {b₀}` is a
face of `S`, and for every vertex `a₀` of `A`, `{a₀} + B` is a face of `S`. From `A = ρ(S)`, `B = (id - ρ)(S)`, `S = A + B` and `ρ² = ρ`, the form
`h ↦ ψ (h - ρ h)` (extended from `ker L`) has maximizers `A + {b₀}` on `S`
(`isFaceOf_add_singleton_of_subset` with `π = id - ρ`); symmetrically with `π = ρ`. -/
theorem isFaceOf_add_singleton_polarFibreSection_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) {ρ : 𝐖[H, a] →ₗ[ℝ] 𝐖[H, a]}
    (hρ : ∀ h : 𝐖[H, a], ∀ q : H, (q : E) ∈ extremePoints ℝ P →
      ((𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = (h : Module.Dual ℝ H) q) ∧
      (¬ (𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = 0)) :
    (∀ b₀ ∈ extremePoints ℝ (𝐊[P, H, a, 1 - t] ∩
        {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → (𝐕[P, H, a, t] q) → h q = 0}),
      IsFaceOf ((𝐊[P, H, a, 1 - t] ∩
          {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, t] q) → h q = 0}) + {b₀})
        (𝐊[P, H, a, 1 - t])) ∧
    (∀ a₀ ∈ extremePoints ℝ (𝐊[P, H, a, 1 - t] ∩
        {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, t] q) → h q = 0}),
      IsFaceOf ({a₀} + (𝐊[P, H, a, 1 - t] ∩
          {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → (𝐕[P, H, a, t] q) → h q = 0}))
        (𝐊[P, H, a, 1 - t])) := by
  obtain ⟨hAeq, hBeq, hSeq⟩ := polarFibreSection_eq_add_of_faceCount_eq hP hfull hc h5 hH hspan
    hker hMeq hp hp' ht0 ht1 ha ha0 h243 hρ
  obtain ⟨⟨hApoly, hBpoly, -, -⟩, -⟩ := polarFibreSection_split_spec_of_faceCount_eq hP hfull hc h5
    hH hspan hker hMeq hp hp' ht0 ht1 ha ha0 h243 hρ
  have hidem : ∀ w, ρ (ρ w) = ρ w := fun w => by
    rw [← Module.End.mul_apply, (varyingProjection_spec_of_faceCount_eq hspan hρ).1.eq]
  have hconv : Convex ℝ (𝐊[P, H, a, 1 - t]) := by
    rw [hSeq]
    exact hApoly.convex.add hBpoly.convex
  -- `A = ρ(S)` lies in the fixed points of `ρ` and in `ker (id - ρ)`
  have hAfix : ∀ x ∈ 𝐊[P, H, a, 1 - t] ∩
      {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, t] q) → h q = 0},
      ∃ w : 𝐖[H, a], ρ w = w ∧ (w : Module.Dual ℝ H) = x := by
    intro x hx
    rw [hAeq] at hx
    obtain ⟨_, ⟨w, -, rfl⟩, rfl⟩ := hx
    exact ⟨ρ w, hidem w, rfl⟩
  -- `B = (id - ρ)(S)` lies in `ker ρ`
  have hBker : ∀ x ∈ 𝐊[P, H, a, 1 - t] ∩
      {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → (𝐕[P, H, a, t] q) → h q = 0},
      ∃ w : 𝐖[H, a], ρ w = 0 ∧ (w : Module.Dual ℝ H) = x := by
    intro x hx
    rw [hBeq] at hx
    obtain ⟨_, ⟨w, -, rfl⟩, rfl⟩ := hx
    refine ⟨(LinearMap.id - ρ : 𝐖[H, a] →ₗ[ℝ] 𝐖[H, a]) w, ?_, rfl⟩
    rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, hidem, sub_self]
  refine ⟨fun b₀ hb₀ => ?_, fun a₀ ha₀ => ?_⟩
  · refine isFaceOf_add_singleton_of_subset (LinearMap.id - ρ) hconv hSeq (fun x hx => ?_)
      (fun x hx => ?_) hBpoly hb₀
    · obtain ⟨w, hw, rfl⟩ := hAfix x hx
      refine ⟨w, ?_, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hw,
        sub_self]
    · obtain ⟨w, hw, rfl⟩ := hBker x hx
      refine ⟨w, ?_, rfl⟩
      rw [mem_ofPred_eq, LinearMap.sub_apply, LinearMap.id_apply, hw, sub_zero]
  · rw [add_comm]
    refine isFaceOf_add_singleton_of_subset ρ hconv (hSeq.trans (add_comm _ _))
      (fun x hx => ?_) (fun x hx => ?_) hApoly ha₀
    · obtain ⟨w, hw, rfl⟩ := hBker x hx
      exact ⟨w, LinearMap.mem_ker.2 hw, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := hAfix x hx
      exact ⟨w, hw, rfl⟩

/-- **Lemma `lem:hyp-conclusion` (c).** Under (*Fib*), with `A`, `B` as in
`CentralAt.polarFibreSection_eq_add_of_faceCount_eq`, `U₁ = range ρ` and `U₂ = ker ρ` (pushed into
`H*`): `HannerIn U₁ A` and `HannerIn U₂ B`. The manuscript's route (L191–L192): `S` is Hanner in its span (`CentralAt.polarFibre_hannerIn_of_faceCount_eq`), and for
vertices `b₀` of `B` and `a₀` of `A` the faces `A + {b₀}` and `{a₀} + B` of `S`
(`CentralAt.isFaceOf_add_singleton_polarFibreSection_of_faceCount_eq`) are centrally symmetric about
`b₀` and `a₀`, so `A` and `B` are Hanner in their spans
(`HannerIn.hannerIn_span_of_isFaceOf_add_singleton`, i.e. `lem:hanner-facts` (d)); these spans are
`vectorSpan A = U₁` and `vectorSpan B = U₂` (`CentralAt.polarFibreSection_split_spec_of_faceCount_eq`). -/
theorem polarFibreSection_factors_hannerIn_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) {ρ : 𝐖[H, a] →ₗ[ℝ] 𝐖[H, a]}
    (hρ : ∀ h : 𝐖[H, a], ∀ q : H, (q : E) ∈ extremePoints ℝ P →
      ((𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = (h : Module.Dual ℝ H) q) ∧
      (¬ (𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = 0)) :
    HannerIn ((LinearMap.range ρ).map (𝐖[H, a]).subtype)
        (𝐊[P, H, a, 1 - t] ∩
          {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, t] q) → h q = 0}) ∧
      HannerIn ((LinearMap.ker ρ).map (𝐖[H, a]).subtype)
        (𝐊[P, H, a, 1 - t] ∩
          {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → (𝐕[P, H, a, t] q) → h q = 0}) := by
  have hS : HannerIn (Submodule.span ℝ (𝐊[P, H, a, 1 - t])) (𝐊[P, H, a, 1 - t]) :=
    (polarFibre_hannerIn_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha ha0
      h243).2.2.2
  obtain ⟨⟨hApoly, hBpoly, hA0, hB0⟩, -, -, ⟨hvsA, hvsB⟩, -⟩ :=
    polarFibreSection_split_spec_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1
      ha ha0 h243 hρ
  obtain ⟨hfaceA, hfaceB⟩ := isFaceOf_add_singleton_polarFibreSection_of_faceCount_eq hP hfull hc
    h5 hH hspan hker hMeq hp hp' ht0 ht1 ha ha0 h243 hρ
  have h0A : (0 : Module.Dual ℝ H) ∈ 𝐊[P, H, a, 1 - t] ∩
      {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, t] q) → h q = 0} :=
    ⟨hS.zero_mem, fun q _ _ => LinearMap.zero_apply q⟩
  have h0B : (0 : Module.Dual ℝ H) ∈ 𝐊[P, H, a, 1 - t] ∩
      {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → (𝐕[P, H, a, t] q) → h q = 0} :=
    ⟨hS.zero_mem, fun q _ _ => LinearMap.zero_apply q⟩
  obtain ⟨b₀, hb₀⟩ := hBpoly.extremePoints_nonempty ⟨0, h0B⟩
  obtain ⟨a₀, ha₀⟩ := hApoly.extremePoints_nonempty ⟨0, h0A⟩
  have hA := hS.hannerIn_span_of_isFaceOf_add_singleton (hfaceA b₀ hb₀) hA0 ⟨0, h0A⟩
  have hB := hS.hannerIn_span_of_isFaceOf_add_singleton
    (by rw [add_comm]; exact hfaceB a₀ ha₀) hB0 ⟨0, h0B⟩
  rw [span_eq_vectorSpan_of_zero_mem h0A, hvsA] at hA
  rw [span_eq_vectorSpan_of_zero_mem h0B, hvsB] at hB
  exact ⟨hA, hB⟩

end CentralAt

end KalaiD5
