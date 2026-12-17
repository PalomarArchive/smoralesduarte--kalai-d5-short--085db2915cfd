module

public import KalaiD5.Short.HypOriginalFacets
public import KalaiD5.Short.HypTightSlab

@[expose] public section

/-!
# The original facets cut facets of `S` when `t < 1`

Blueprint node `lem:hyp-original-facets`, clause (b), case `t < 1` (chapter `hyperplane.tex`, proof of
(b)); manuscript `kalai_d5_reduced.tex` L176–L179 ("`F_q ∩ S` is a facet of `S`").

Setting (hypotheses of `CentralAt.polarFibre_hannerIn_of_faceCount_eq`, so `s(P) = 243`, plus
`t < 1`), with no new definition: `QH = (↑)⁻¹' conv (vert P ∩ H) ⊆ H`,
`K = QH° ∩ {h | |h a| ≤ 1 + t}` and `S = QH° ∩ {h | |h a| ≤ 1 - t}` in `H*`, and for a vertex `q`
of `P` in `H` the original facet `F_q = K ∩ {h | h q = 1}`.

Main result `CentralAt.originalFacet_inter_slab_spec_of_faceCount_eq`: since `S ⊆ K`,
`F_q ∩ S = S ∩ {h q = 1}`; this is a nonempty face of `S` of dimension `3 = dim S - 1`, i.e. a facet
of `S`. Proof: `CentralAt.originalFacet_spec` gives that `F_q` is a face of `K` of dimension `3` off
the outer levels; `CentralAt.polarFibre_faceCount_eq_slab_of_faceCount_eq` gives the count equality
`s(X) = s(K) + 2 s(K ∩ slab)`, so `PolytopeSet.inter_slab_spec_of_off_of_faceCount_eq` shows that
`F_q ∩ slab` is a nonempty face of `K ∩ slab = S` with the same vector span as `F_q`; and
`dim S = 4` by `CentralAt.polarFibre_inter_abs_le_spec`.
-/

open Set Module

namespace KalaiD5

namespace CentralAt

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {H : Submodule ℝ E}

/-- **Lemma `lem:hyp-original-facets` (b), case `t < 1`.** Under the polar-fibre data with
`s(P) = 243` and `t < 1`, for every vertex `q` of `P` in `H`, with `K = QH° ∩ {|h a| ≤ 1 + t}`,
`S = QH° ∩ {|h a| ≤ 1 - t}` and `F_q = K ∩ {h q = 1}`: `F_q ∩ S = S ∩ {h q = 1}` is a nonempty face
of `S` of dimension `dim S - 1` (that is, a facet of `S`; here `dim S = 4`, so it has dimension `3`). -/
theorem originalFacet_inter_slab_spec_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) (hlt : t < 1) (q : H)
    (hq : (q : E) ∈ extremePoints ℝ P) :
    IsFaceOf (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 - t} ∩ {h | h q = 1})
      (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 - t}) ∧
    (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 - t} ∩ {h | h q = 1}).Nonempty ∧
    finrank ℝ (vectorSpan ℝ (polar (((↑) : H → E) ⁻¹'
        convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 - t} ∩ {h | h q = 1})) + 1 =
      finrank ℝ (vectorSpan ℝ (polar (((↑) : H → E) ⁻¹'
        convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 - t})) := by
  set QH := ((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) with hQH
  set X := {w : Module.Dual ℝ H × ℝ | w.1 ∈ polar QH ∧ |w.2| ≤ 1 ∧
    |Module.Dual.eval ℝ H a w.1 + t * w.2| ≤ 1} with hX
  have hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4 := by
    rw [hMeq]
    exact ncard_insert_four_le _ _ _ _
  -- (1) the original facet `F_q`
  obtain ⟨hFface, h3, hoff, -, -⟩ :=
    originalFacet_spec hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha ha0 q hq
  set F := polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩ {h | h q = 1} with hF
  -- (2)–(3) the polar fibre `X` is a polytope, with `π X = K`
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_prod_of_ker_eq hker hp
  have hPhi := hc.image_eq_polarFibreModel hP hfull h5 hH hker hp hp' hMeq ha hΦ
  obtain ⟨hXP, -⟩ := polytopeSet_polarFibre hP hfull hc h5 hker hp hΦ hPhi
  have hπ : Prod.fst '' X = polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} :=
    image_fst_polarFibre (Qo := polar QH) (L := Module.Dual.eval ℝ H a) ht0
  -- (4) the count equality and the slab section of `F_q`
  have hcount := polarFibre_faceCount_eq_slab_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq
    hp hp' ht0 ht1 ha ha0 h243 hlt
  let B : Face (Prod.fst '' X) := ⟨F, hπ.symm ▸ hFface⟩
  obtain ⟨hBface, hBne, hBspan⟩ :=
    hXP.inter_slab_spec_of_off_of_faceCount_eq (L := Module.Dual.eval ℝ H a) ht0 hlt hcount B hoff
  -- (5) rewrite `K ∩ slab = S` and `F_q ∩ slab = S ∩ {h q = 1}`
  have hSeq : polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩
      {y | -(1 - t) ≤ Module.Dual.eval ℝ H a y ∧ Module.Dual.eval ℝ H a y ≤ 1 - t} =
      polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t} := by
    ext h
    simp only [mem_inter_iff, mem_ofPred_eq, Module.Dual.eval_apply, abs_le]
    constructor
    · rintro ⟨⟨hh, -⟩, h1, h2⟩
      exact ⟨hh, h1, h2⟩
    · rintro ⟨hh, h1, h2⟩
      exact ⟨⟨hh, by linarith, by linarith⟩, h1, h2⟩
  have hFeq : (B : Set (Module.Dual ℝ H)) ∩
      {y | -(1 - t) ≤ Module.Dual.eval ℝ H a y ∧ Module.Dual.eval ℝ H a y ≤ 1 - t} =
      polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t} ∩ {h | h q = 1} := by
    ext h
    change h ∈ F ∩ _ ↔ _
    simp only [hF, mem_inter_iff, mem_ofPred_eq, Module.Dual.eval_apply, abs_le]
    constructor
    · rintro ⟨⟨⟨hh, -⟩, hq1⟩, h1, h2⟩
      exact ⟨⟨hh, h1, h2⟩, hq1⟩
    · rintro ⟨⟨hh, h1, h2⟩, hq1⟩
      exact ⟨⟨⟨hh, by linarith, by linarith⟩, hq1⟩, h1, h2⟩
  have hSeq' : Prod.fst '' X ∩
      {y | -(1 - t) ≤ Module.Dual.eval ℝ H a y ∧ Module.Dual.eval ℝ H a y ≤ 1 - t} =
      polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t} := by
    rw [hπ]
    exact hSeq
  have hBface' : IsFaceOf ((B : Set (Module.Dual ℝ H)) ∩
      {y | -(1 - t) ≤ Module.Dual.eval ℝ H a y ∧ Module.Dual.eval ℝ H a y ≤ 1 - t})
      (Prod.fst '' X ∩
        {y | -(1 - t) ≤ Module.Dual.eval ℝ H a y ∧ Module.Dual.eval ℝ H a y ≤ 1 - t}) := hBface
  rw [hSeq', hFeq] at hBface'
  rw [hFeq] at hBne hBspan
  obtain ⟨-, -, -, hS4⟩ :=
    polarFibre_inter_abs_le_spec hP hfull hc h5 hH hM hspan a (c := 1 - t) (by linarith)
  have hBF : vectorSpan ℝ (B : Set (Module.Dual ℝ H)) = vectorSpan ℝ F := rfl
  refine ⟨hBface', hBne, ?_⟩
  rw [hBspan, hBF, h3, hS4]
