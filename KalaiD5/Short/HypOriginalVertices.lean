module

public import KalaiD5.Short.HypOriginalFacetsSlab
public import KalaiD5.Short.HypOriginalFacetsKernel
public import KalaiD5.Short.HypBipyramid
public import KalaiD5.Hanner.FullFacets

@[expose] public section

/-!
# Vertices of `S` saturate every original facet form

Blueprint node `lem:hyp-original-facets`, clauses (b) and (c) (chapter `hyperplane.tex`, statement
and proof of (c)); manuscript `kalai_d5_reduced.tex` L176–L179 ("`F_q ∩ S` is a facet of `S` ...
every vertex of `S` ... is a vertex of `Q°`").

Setting (the *polar-fibre data* of `KalaiD5/Short/HypBound.lean`), no new definition, written inline:
`QH = (↑)⁻¹' conv (vert P ∩ H)`, `K = QH° ∩ {|h a| ≤ 1 + t}` and `S = QH° ∩ {|h a| ≤ 1 - t}` in `H*`.

Main results:
* `CentralAt.originalFacet_inter_spec_of_faceCount_eq`: clause (b) for all `0 < t ≤ 1` at once: for a
  vertex `q` of `P` in `H`, `S ∩ {h | h q = 1}` is a nonempty face of `S` with `dim + 1 = dim S`
  (case split `t < 1` / `t = 1` into the slab and kernel versions).
* `CentralAt.mem_extremePoints_polar_of_saturates`: (no count hypothesis) if `w ∈ QH°` takes the
  values `±1` on all vertices of `P` in `H`, and these vertices span `H`, then `w` is a vertex of
  `QH°`. Proof of the blueprint: write `w = (1-θ) x + θ y`, test on `εq`.
* `CentralAt.sectionVertex_spec_of_faceCount_eq`: if `s(P) = 243` and `w` is a vertex of `S`, then
  `w q = ±1` for every vertex `q` of `P` in `H` (the facet `F_q ∩ S` of the Hanner polytope `S`
  contains `w` or `-w`, `HannerIn.mem_or_neg_mem_of_rank_eq`), `w` is a vertex of `QH°` and of `K`.
-/

open Set Module

namespace KalaiD5

namespace CentralAt

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {H : Submodule ℝ E}

/-- **Lemma `lem:hyp-original-facets` (b).** Under the polar-fibre data with `s(P) = 243` (any
`0 < t ≤ 1`), for a vertex `q` of `P` in `H`, the trace `S ∩ {h | h q = 1}` of the original facet
`F_q` is a nonempty face of `S = QH° ∩ {|h a| ≤ 1 - t}` with `dim + 1 = dim S`. -/
theorem originalFacet_inter_spec_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) (q : H)
    (hq : (q : E) ∈ extremePoints ℝ P) :
    IsFaceOf (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 - t} ∩ {h | h q = 1})
      (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 - t}) ∧
    (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 - t} ∩ {h | h q = 1}).Nonempty ∧
    finrank ℝ (vectorSpan ℝ (polar (((↑) : H → E) ⁻¹' convexHull ℝ
        (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 - t} ∩ {h | h q = 1})) + 1 =
      finrank ℝ (vectorSpan ℝ (polar (((↑) : H → E) ⁻¹' convexHull ℝ
        (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t})) := by
  rcases ht1.lt_or_eq with hlt | heq
  · exact originalFacet_inter_slab_spec_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp'
      ht0 ht1 ha ha0 h243 hlt q hq
  · exact originalFacet_inter_ker_spec_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp'
      ht0 ht1 ha ha0 h243 heq q hq

/-- The vertices of `P` in `H`, as elements of `H`, span `H` (transport of `hspan`). -/
theorem span_extremePoints_preimage_eq_top
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) :
    Submodule.span ℝ (((↑) : H → E) ⁻¹' extremePoints ℝ P) = ⊤ := by
  have himg : H.subtype '' (((↑) : H → E) ⁻¹' extremePoints ℝ P) =
      extremePoints ℝ P ∩ (H : Set E) := by
    rw [Submodule.coe_subtype, image_preimage_eq_inter_range, Subtype.range_coe]
  apply Submodule.map_injective_of_injective (f := H.subtype) H.injective_subtype
  rw [Submodule.map_span, himg, hspan, Submodule.map_top, Submodule.range_subtype]

/-- **Lemma `lem:hyp-original-facets` (c), vertex of `Q°`.** Let `P` be centred at `0`, with the
vertices of `P` in `H` spanning `H`. If `w ∈ QH°` takes only the values `±1` on the vertices of `P`
in `H`, then `w` is a vertex of `QH°`. Proof: if `w = (1-θ) x + θ y` with `x, y ∈ QH°`, then for a
vertex `q` with `ε = w q`, the point `ε q` is a vertex, `x (ε q) ≤ 1`, `y (ε q) ≤ 1` and their
convex combination is `1`, so `x q = y q = w q`; the vertices span `H`. -/
theorem mem_extremePoints_polar_of_saturates (hc : CentralAt 0 P)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {w : Module.Dual ℝ H}
    (hw : w ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))))
    (hsat : ∀ q : H, (q : E) ∈ extremePoints ℝ P → w q = 1 ∨ w q = -1) :
    w ∈ extremePoints ℝ
      (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)))) := by
  rw [mem_extremePoints]
  refine ⟨hw, fun x hx y hy hseg => ?_⟩
  obtain ⟨α, β, hα, hβ, hαβ, hxy⟩ := hseg
  have hsp := span_extremePoints_preimage_eq_top hspan
  rw [polar_polarFibreBase_eq hc] at hx hy
  -- on every vertex `q`, `x q = w q` and `y q = w q`
  have key : ∀ q : H, (q : E) ∈ extremePoints ℝ P → x q = w q ∧ y q = w q := by
    intro q hq
    have hnq : ((-q : H) : E) ∈ extremePoints ℝ P := by
      simpa using (hc.neg_mem_extremePoints_inter (H := H) ⟨hq, q.2⟩).1
    have hwq : w q = α * x q + β * y q := by
      rw [← hxy]; simp
    have hx1 := abs_le.1 (hx q hq)
    have hy1 := abs_le.1 (hy q hq)
    have hx2 := abs_le.1 (hx (-q) hnq)
    have hy2 := abs_le.1 (hy (-q) hnq)
    rw [map_neg] at hx2 hy2
    rcases hsat q hq with h1 | h1
    · rw [h1] at hwq
      have hxq : x q = 1 := by nlinarith
      have hyq : y q = 1 := by nlinarith
      rw [h1, hxq, hyq]; exact ⟨rfl, rfl⟩
    · rw [h1] at hwq
      have hxq : x q = -1 := by nlinarith
      have hyq : y q = -1 := by nlinarith
      rw [h1, hxq, hyq]; exact ⟨rfl, rfl⟩
  have hext : ∀ z : Module.Dual ℝ H, (∀ q : H, (q : E) ∈ extremePoints ℝ P → z q = w q) → z = w := by
    intro z hz
    refine LinearMap.ext_on (s := ((↑) : H → E) ⁻¹' extremePoints ℝ P) hsp ?_
    intro q hq
    exact hz q hq
  exact ⟨hext x fun q hq => (key q hq).1, hext y fun q hq => (key q hq).2⟩

/-- **Lemma `lem:hyp-original-facets` (c).** Under the polar-fibre data with `s(P) = 243`, every
vertex `w` of `S = QH° ∩ {|h a| ≤ 1 - t}` saturates every original facet form up to sign
(`w q = 1` or `w q = -1` for every vertex `q` of `P` in `H`), and is a vertex of `QH°` and of
`K = QH° ∩ {|h a| ≤ 1 + t}`.

Proof: the facet `S ∩ {h q = 1}` of the Hanner polytope `S` (clause (b)) contains `w` or `-w`
(`HannerIn.mem_or_neg_mem_of_rank_eq`); `mem_extremePoints_polar_of_saturates` gives a vertex of
`QH°`; `S ⊆ K ⊆ QH°` transfers extremality to `K`. -/
theorem sectionVertex_spec_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) {w : Module.Dual ℝ H}
    (hw : w ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t})) :
    (∀ q : H, (q : E) ∈ extremePoints ℝ P → w q = 1 ∨ w q = -1) ∧
      w ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
        convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)))) ∧
      w ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
        convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) := by
  set QH := ((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) with hQH
  set S := polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t} with hS
  set K := polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} with hK
  have hHan := (polarFibre_hannerIn_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp'
    ht0 ht1 ha ha0 h243).2.2.2
  have hsat : ∀ q : H, (q : E) ∈ extremePoints ℝ P → w q = 1 ∨ w q = -1 := by
    intro q hq
    obtain ⟨hF, hFne, hFdim⟩ := originalFacet_inter_spec_of_faceCount_eq hP hfull hc h5 hH hspan
      hker hMeq hp hp' ht0 ht1 ha ha0 h243 q hq
    set F : Face S := ⟨_, hF⟩ with hFdef
    have hrank : F.rank = finrank ℝ (Submodule.span ℝ S) := by
      rw [Face.rank_eq_finrank_vectorSpan_add_one F hFne, ← hHan.vectorSpan_eq]
      exact hFdim
    have hpos : 1 ≤ finrank ℝ (Submodule.span ℝ S) := by
      rw [← hHan.vectorSpan_eq]
      omega
    rcases hHan.mem_or_neg_mem_of_rank_eq hpos F hrank hw with h | h
    · exact Or.inl h.2
    · right
      have h2 : (-w) q = 1 := h.2
      rw [LinearMap.neg_apply] at h2
      linarith
  have hwpolar := mem_extremePoints_polar_of_saturates hc hspan hw.1.1 hsat
  refine ⟨hsat, hwpolar, ?_⟩
  have hSK : S ⊆ K := fun h hh => ⟨hh.1, by
    have := hh.2
    simp only [mem_ofPred_eq] at this ⊢
    linarith⟩
  have hKpolar : K ⊆ polar QH := inter_subset_left
  have hwK : w ∈ K := hSK hw.1
  exact inter_extremePoints_subset_extremePoints_of_subset hKpolar ⟨hwK, hwpolar⟩

end CentralAt

end KalaiD5
