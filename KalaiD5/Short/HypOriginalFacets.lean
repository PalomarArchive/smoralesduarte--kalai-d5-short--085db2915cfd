module

public import KalaiD5.Short.HypBound
public import KalaiD5.Short.HypRoofs
public import KalaiD5.Short.Basic
public import KalaiD5.Geometry.ProjectionCount
public import KalaiD5.Geometry.PolarFaceEquiv

@[expose] public section

/-!
# The original facets `F_q` of `K` and their full lifts

Blueprint node `lem:hyp-original-facets`, clause (a) (chapter `hyperplane.tex`, statement and proof
of (a)); manuscript `kalai_d5_reduced.tex` L176–L179 ("for each vertex `q` of `Q` the facet `F_q` of
`K` ... is a facet of `K`, off the outer levels, whose full lift is a facet of `P°`").

Setting (the *polar-fibre data* of `KalaiD5/Short/HypBound.lean`): `E` a real vector space with
`finrank ℝ E = 5`, `P ⊆ E` a full-dimensional polytope centred at `0`, `H` a linear hyperplane
spanned by the vertices of `P` it contains, `ζ` with `ker ζ = H`, vertices `p`, `p'` with
`vert P \ H = {±p, ±p'}`, `ζ p = 1`, `ζ p' = t ∈ (0, 1]`, and `a = p' - t • p ≠ 0` in `H`.
Written inline, with no new definition:
* `QH = (↑)⁻¹' convexHull ℝ (extremePoints ℝ P ∩ H) ⊆ H`;
* `K = QH° ∩ {h | |h a| ≤ 1 + t}` in `H*`;
* `X = {(h, z) | h ∈ QH°, |z| ≤ 1, |h a + t z| ≤ 1}`, the polar fibre model of `P°`;
* for a vertex `q` of `P` in `H`, the original facet `F_q = K ∩ {h | h q = 1}` and its full lift
  `X ∩ π⁻¹ F_q = {(h, z) ∈ X | h q = 1}`.

Main results:
* `CentralAt.polar_polarFibreBase_eq`: `QH° = {h | |h q| ≤ 1 for every vertex q of P in H}`;
* `CentralAt.originalFacet_spec`: `F_q` is a face of `K` of dimension `3`, off the outer levels
  `{h a = ±(1 + t)}`, and its full lift is `{(h, z) ∈ X | h q = 1}`, of dimension `4` (the image of
  the facet `{ℓ ∈ P° | ℓ q = 1}` of `P°` under the isomorphism `Ψ` of
  `CentralAt.image_polar_eq_polarFibre`).

Clauses (b) and (c) of the node (the equality case) are not proved in this file. Clause (b) is
`CentralAt.originalFacet_inter_slab_spec_of_faceCount_eq` (`t < 1`,
`KalaiD5/Short/HypOriginalFacetsSlab.lean`) and
`CentralAt.originalFacet_inter_ker_spec_of_faceCount_eq` (`t = 1`,
`KalaiD5/Short/HypOriginalFacetsKernel.lean`). In `KalaiD5/Short/HypOriginalVertices.lean` are `CentralAt.originalFacet_inter_spec_of_faceCount_eq` (clause (b) for all
`0 < t ≤ 1`, combining the two cases above), and, for clause (c),
`CentralAt.mem_extremePoints_polar_of_saturates` and `CentralAt.sectionVertex_spec_of_faceCount_eq`.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {H : Submodule ℝ E}

/-- The vector span of a set `S ⊆ Y × ℝ` whose first coordinates lie in `F` lies in
`(vectorSpan F) × ℝ`, so its dimension is at most `dim F + 1`. -/
theorem finrank_vectorSpan_le_of_fst_mem {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [FiniteDimensional ℝ Y] {S : Set (Y × ℝ)} {F : Set Y} (hS : ∀ w ∈ S, w.1 ∈ F) :
    finrank ℝ (vectorSpan ℝ S) ≤ finrank ℝ (vectorSpan ℝ F) + 1 := by
  have hle : vectorSpan ℝ S ≤ (vectorSpan ℝ F).prod (⊤ : Submodule ℝ ℝ) := by
    rw [vectorSpan_def]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    refine Submodule.mem_prod.2 ⟨?_, Submodule.mem_top⟩
    simpa using vsub_mem_vectorSpan ℝ (hS w₁ hw₁) (hS w₂ hw₂)
  refine (Submodule.finrank_mono hle).trans_eq ?_
  rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_top, Module.finrank_self]

/-- The graph of an affine function over `F` has the dimension of `F` at most. -/
theorem finrank_vectorSpan_graph_le {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [FiniteDimensional ℝ Y] (f : Y →ᵃ[ℝ] ℝ) (F : Set Y) :
    finrank ℝ (vectorSpan ℝ ((fun y ↦ (y, f y)) '' F)) ≤ finrank ℝ (vectorSpan ℝ F) := by
  have hg : (fun y ↦ (y, f y)) = ⇑((AffineMap.id ℝ Y).prod f) := rfl
  rw [hg, ← AffineMap.map_vectorSpan]
  exact Submodule.finrank_map_le _ _

namespace CentralAt

/-- **Lemma `lem:hyp-original-facets` (a), the polar of `Q`.** The polar of the equatorial hull
`QH = conv (vert P ∩ H)`, seen in `H`, is cut out by the vertices of `P` in `H`:
`QH° = {h | |h q| ≤ 1 for every vertex q of P in H}`. By `polar_convexHull` the polar of a convex
hull is that of its generators, and `vert P ∩ H = -(vert P ∩ H)`
(`CentralAt.neg_mem_extremePoints_inter`). Only the centring of `P` is used; the description
`QH = conv (vert P ∩ H)` holds by the definition of `QH`, so `PolytopeSet.convexHull_extremePoints`
is not needed. -/
theorem polar_polarFibreBase_eq (hc : CentralAt 0 P) :
    polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) =
      {h : Module.Dual ℝ H | ∀ q : H, (q : E) ∈ extremePoints ℝ P → |h q| ≤ 1} := by
  have himg : H.subtype '' (((↑) : H → E) ⁻¹' extremePoints ℝ P) =
      extremePoints ℝ P ∩ (H : Set E) := by
    rw [Submodule.coe_subtype, image_preimage_eq_inter_range, Subtype.range_coe]
  have hQ : ((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) =
      convexHull ℝ (((↑) : H → E) ⁻¹' extremePoints ℝ P) := by
    rw [← himg, ← LinearMap.image_convexHull, Submodule.coe_subtype,
      preimage_image_eq _ Subtype.val_injective]
  rw [hQ, polar_convexHull]
  ext h
  simp only [polar, mem_ofPred_eq, mem_preimage]
  constructor
  · intro hh q hq
    have hnq := (hc.neg_mem_extremePoints_inter (H := H) ⟨hq, q.2⟩).1
    have h₁ := hh q hq
    have h₂ := hh (-q) (by simpa using hnq)
    rw [map_neg] at h₂
    exact abs_le.2 ⟨by linarith, h₁⟩
  · intro hh q hq
    exact (abs_le.1 (hh q hq)).2

/-- **Lemma `lem:hyp-original-facets` (a), the original facets.** Under the polar-fibre data, let
`q` be a vertex of `P` in `H` and `F_q = K ∩ {h | h q = 1}`. Then `F_q` is a face of
`K = QH° ∩ {|h a| ≤ 1 + t}` of dimension `3`, it is off the outer levels (not contained in
`{h a = 1 + t}` nor in `{h a = -(1 + t)}`), its full lift `X ∩ π⁻¹ F_q` in the polar fibre model `X`
is `{(h, z) ∈ X | h q = 1}`, and that lift has dimension `4`.

Proof (`hyperplane.tex`, proof of (a)): by rank duality (`rank_add_rank_polarFaceEquiv`) the dual
face `{ℓ ∈ P° | ℓ q = 1}` of the vertex `q` has rank `5`, so dimension `4`; the isomorphism `Ψ` of
`CentralAt.image_polar_eq_polarFibre` maps it onto `{(h, z) ∈ X | h q = 1}`, which is the full lift
of `F_q` because `π X = K` (`image_fst_polarFibre`). So `F_q ≠ ∅`, and since `h q ≤ 1` on `K`
(`CentralAt.polar_polarFibreBase_eq`), `F_q` is the face where `ev_q` is maximal
(`isFaceOf_argmax`); it is proper since `0 ∈ K`, so `dim F_q ≤ 3` (`Face.rank_strictMono`), and
`dim F_q ≥ 3` since the lift lies in `(vectorSpan F_q) × ℝ`. A flat `F_q` would make the lift an
affine graph over `F_q` (`PolytopeSet.exists_affineMap_graph_of_flat`), of dimension `≤ 3`; so
`F_q` is thick, which means off the outer levels (`thick_polarFibre_iff`).

The hypotheses `t ≤ 1` and `a ≠ 0` of the setting are not used. -/
theorem originalFacet_spec (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (_ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (_ha0 : a ≠ 0) (q : H) (hq : (q : E) ∈ extremePoints ℝ P) :
    IsFaceOf (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩ {h | h q = 1})
      (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) ∧
    finrank ℝ (vectorSpan ℝ (polar (((↑) : H → E) ⁻¹'
        convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩ {h | h q = 1})) = 3 ∧
    ((¬ ∀ h ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩ {h | h q = 1}, h a = 1 + t) ∧
      ¬ ∀ h ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩ {h | h q = 1}, h a = -(1 + t)) ∧
    {w : Module.Dual ℝ H × ℝ |
        w.1 ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
          |w.2| ≤ 1 ∧ |w.1 a + t * w.2| ≤ 1} ∩
        Prod.fst ⁻¹' (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
          {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩ {h | h q = 1}) =
      {w ∈ {w : Module.Dual ℝ H × ℝ |
        w.1 ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
          |w.2| ≤ 1 ∧ |w.1 a + t * w.2| ≤ 1} | w.1 q = 1} ∧
    finrank ℝ (vectorSpan ℝ {w ∈ {w : Module.Dual ℝ H × ℝ |
        w.1 ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
          |w.2| ≤ 1 ∧ |w.1 a + t * w.2| ≤ 1} | w.1 q = 1}) = 4 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  set QH := ((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) with hQH
  set K := polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} with hK
  set X := {w : Module.Dual ℝ H × ℝ | w.1 ∈ polar QH ∧ |w.2| ≤ 1 ∧ |w.1 a + t * w.2| ≤ 1}
    with hX
  set F := K ∩ {h : Module.Dual ℝ H | h q = 1} with hF
  have hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4 := by
    rw [hMeq]
    exact ncard_insert_four_le _ _ _ _
  -- the polar fibre model `X = Ψ P°` and the polytope `K = π X`
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_prod_of_ker_eq hker hp
  have hPhi := hc.image_eq_polarFibreModel hP hfull h5 hH hker hp hp' hMeq ha hΦ
  obtain ⟨Ψ, hΨ, himage, -⟩ := hc.image_polar_eq_polarFibre hP hfull h5 hker hp hΦ hPhi
  obtain ⟨hXP, -⟩ := polytopeSet_polarFibre hP hfull hc h5 hker hp hΦ hPhi
  obtain ⟨hKP, -, -, hK4⟩ :=
    polarFibre_inter_abs_le_spec hP hfull hc h5 hH hM hspan a (c := 1 + t) (by linarith)
  have h4H : finrank ℝ H = 4 := (hc.polarFibre_base_spec hP hfull h5 hH hM hspan).2.2.2
  have : FiniteDimensional ℝ H := Module.finite_of_finrank_pos (by omega)
  have hπ : Prod.fst '' X = K := image_fst_polarFibre (Qo := polar QH)
    (L := Module.Dual.eval ℝ H a) ht0
  have hXK : ∀ w ∈ X, w.1 ∈ K := fun w hw ↦ hπ ▸ mem_image_of_mem Prod.fst hw
  -- the dual facet `G = {ℓ ∈ P° | ℓ q = 1}` of the vertex `q`: rank `5`, dimension `4`
  have hcore := CentralAt.core_zero hP hfull hc
  set G := OrderDual.ofDual (polarFaceEquiv hP hcore (Face.ofExtremePoint hq)) with hG
  have hGr : G.rank = 4 + 1 := by
    have := rank_add_rank_polarFaceEquiv hP hcore (Face.ofExtremePoint hq)
    rw [Face.rank_ofExtremePoint, h5, ← hG] at this
    omega
  have hGcoe : (G : Set (Module.Dual ℝ E)) = polar P ∩ Ψ ⁻¹' {w | w.1 q = 1} := by
    rw [hG, coe_polarFaceEquiv, Face.coe_ofExtremePoint]
    ext ℓ
    simp [polarFace, hΨ]
  have hGne : (G : Set (Module.Dual ℝ E)).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, ← Face.rank_eq_zero_iff] at hemp
    omega
  -- its image under `Ψ` is the full lift `{w ∈ X | w.1 q = 1}`, of dimension `4`
  have hlift : Ψ '' (G : Set (Module.Dual ℝ E)) = {w ∈ X | w.1 q = 1} := by
    rw [hGcoe, image_inter_preimage, himage]
    rfl
  have hlift4 : finrank ℝ (vectorSpan ℝ {w ∈ X | w.1 q = 1}) = 4 := by
    rw [← hlift, show (⇑Ψ) = ⇑(Ψ.toLinearMap.toAffineMap) from rfl, ← AffineMap.map_vectorSpan,
      LinearMap.toAffineMap_linear, LinearEquiv.finrank_map_eq]
    exact G.finrank_vectorSpan_of_rank_eq_add_one hGr
  have hfull_lift : X ∩ Prod.fst ⁻¹' F = {w ∈ X | w.1 q = 1} := by
    ext w
    constructor
    · rintro ⟨hw, -, hwq⟩
      exact ⟨hw, hwq⟩
    · rintro ⟨hw, hwq⟩
      exact ⟨hw, hXK w hw, hwq⟩
  -- `F_q` is a nonempty proper face of `K`
  have hFne : F.Nonempty := by
    obtain ⟨ℓ, hℓ⟩ := hGne
    have hw : Ψ ℓ ∈ {w ∈ X | w.1 q = 1} := hlift ▸ mem_image_of_mem Ψ hℓ
    exact ⟨(Ψ ℓ).1, hXK _ hw.1, hw.2⟩
  have hKq : ∀ h ∈ K, h q ≤ 1 := fun h hh ↦ by
    have hh' : h ∈ {h : Module.Dual ℝ H | ∀ q : H, (q : E) ∈ extremePoints ℝ P → |h q| ≤ 1} :=
      hc.polar_polarFibreBase_eq (H := H) ▸ hh.1
    exact (abs_le.1 (hh' q hq)).2
  have hFface : IsFaceOf F K := by
    have hFeq : F = {x ∈ K | ∀ y ∈ K, Module.Dual.eval ℝ H q y ≤ Module.Dual.eval ℝ H q x} := by
      obtain ⟨h₀, hh₀, hh₀q⟩ := hFne
      ext h
      simp only [Module.Dual.eval_apply]
      constructor
      · rintro ⟨hh, hhq⟩
        exact ⟨hh, fun y hy ↦ (hhq : h q = 1) ▸ hKq y hy⟩
      · rintro ⟨hh, hmax⟩
        exact ⟨hh, le_antisymm (hKq h hh) ((hh₀q : h₀ q = 1) ▸ hmax h₀ hh₀)⟩
    rw [hFeq]
    exact isFaceOf_argmax hKP.convex _
  have h0K : (0 : Module.Dual ℝ H) ∈ K :=
    ⟨zero_mem_polar QH, by simp only [mem_ofPred_eq, LinearMap.zero_apply, abs_zero]; linarith⟩
  have h0F : (0 : Module.Dual ℝ H) ∉ F := fun h ↦ by
    have : (0 : Module.Dual ℝ H) q = 1 := h.2
    simp at this
  -- `dim F_q ≤ 3`: a proper face of the four-dimensional `K`
  have hle3 : finrank ℝ (vectorSpan ℝ F) ≤ 3 := by
    let A : Face K := ⟨F, hFface⟩
    let T : Face K := ⟨K, IsFaceOf.self hKP.convex⟩
    have hAT : A < T := by
      refine lt_of_le_of_ne (show (A : Set (Module.Dual ℝ H)) ⊆ T from inter_subset_left) ?_
      intro hAT
      have hFK : F = K := congrArg SetLike.coe hAT
      exact h0F (hFK ▸ h0K)
    have hrk := Face.rank_strictMono hKP hAT
    rw [Face.rank_eq_finrank_vectorSpan_add_one A hFne, Face.rank_mk_self hKP ⟨0, h0K⟩,
      hK4] at hrk
    change finrank ℝ (vectorSpan ℝ F) + 1 < 4 + 1 at hrk
    omega
  -- `dim F_q ≥ 3`: the four-dimensional lift lies in `(vectorSpan F_q) × ℝ`
  have hge3 : 4 ≤ finrank ℝ (vectorSpan ℝ F) + 1 := by
    have := finrank_vectorSpan_le_of_fst_mem (S := X ∩ Prod.fst ⁻¹' F) (F := F)
      (fun w hw ↦ hw.2)
    rwa [hfull_lift, hlift4] at this
  have h3 : finrank ℝ (vectorSpan ℝ F) = 3 := by omega
  -- `F_q` is thick, hence off the outer levels
  let B : Face (Prod.fst '' X) := ⟨F, hπ.symm ▸ hFface⟩
  have hthick : ∃ y ∈ (B : Set (Module.Dual ℝ H)), ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧
      (y, z₁) ∈ X ∧ (y, z₂) ∈ X := by
    by_contra hthin
    have hflat : ∀ y ∈ (B : Set (Module.Dual ℝ H)), ∀ z₁ z₂ : ℝ, (y, z₁) ∈ X → (y, z₂) ∈ X →
        z₁ = z₂ :=
      fun y hy z₁ z₂ h₁ h₂ ↦ by_contra fun hne ↦ hthin ⟨y, hy, z₁, z₂, hne, h₁, h₂⟩
    obtain ⟨f, hf⟩ := hXP.exists_affineMap_graph_of_flat B hFne hflat
    have hgr := finrank_vectorSpan_graph_le f F
    change finrank ℝ (vectorSpan ℝ ((fun y ↦ (y, f y)) '' F)) ≤ _ at hgr
    rw [← show X ∩ Prod.fst ⁻¹' F = (fun y ↦ (y, f y)) '' F from hf, hfull_lift, hlift4,
      h3] at hgr
    omega
  have hoff := (thick_polarFibre_iff (Qo := polar QH) (L := Module.Dual.eval ℝ H a) ht0 B).1
    hthick
  exact ⟨hFface, h3, hoff, hfull_lift, hlift4⟩

end CentralAt

end KalaiD5
