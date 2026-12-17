module

public import KalaiD5.Short.HypOriginalFacets
public import KalaiD5.Short.HypTightKernel
public import KalaiD5.Short.HypTightSlab
public import KalaiD5.Short.HypCountKernel
public import KalaiD5.Short.HypPolarFibreIrredundant

@[expose] public section

/-!
# The original facets cut facets of `S` when `t = 1`

Blueprint node `lem:hyp-original-facets` (b), case `t = 1` (chapter `hyperplane.tex`, proof of (b));
manuscript `kalai_d5_reduced.tex` L176–L179 ("for each vertex `q` of `Q` the facet `F_q` of `K` ...
`F_q ∩ S` is a facet of `S`").

Setting (the *polar-fibre data* of `KalaiD5/Short/HypBound.lean`, with `s(P) = 243` and `t = 1`),
no new definition, written inline: `QH = (↑)⁻¹' conv (vert P ∩ H)`, `K = QH° ∩ {|h a| ≤ 1 + t}` and
`S = QH° ∩ {|h a| ≤ 1 - t}` in `H*`, `L = Module.Dual.eval ℝ H a`, and for a vertex `q` of `P` in
`H` the original facet `F_q = K ∩ {h | h q = 1}`.

Main result `CentralAt.originalFacet_inter_ker_spec_of_faceCount_eq`: `F_q ∩ S = S ∩ {h | h q = 1}`
is a nonempty face of `S` of dimension `dim S - 1 = 2`, i.e. a facet of `S`.

Proof. (1) `F_q` is a face of `K` of dimension `3`, off the outer levels
(`CentralAt.originalFacet_spec`). (2) `F_q ⊄ ker L`: otherwise `vectorSpan F_q ≤ ker L`, both of
dimension `3` (`CentralAt.polarFibre_inter_ker_spec`), so they are equal; a point `h₀ ∈ F_q` lies
in `ker L = vectorSpan F_q ≤ ker (eval q)`, whence `h₀ q = 0 ≠ 1`. (3) The polar fibre `X` is a
polytope (`CentralAt.polytopeSet_polarFibre`), `K = π X` (`image_fst_polarFibre`), the kernel
cofaces exist (`PolytopeSet.exists_kernel_cofaces`, using `F_q ⊄ ker L` and the symmetry of `K`),
and `s(X) = s(K) + 6 s(K ∩ ker L)` (`CentralAt.polarFibre_faceCount_eq_ker_of_faceCount_eq`);
`PolytopeSet.kernel_trace_of_faceCount_eq` then gives that `F_q ∩ ker L` is a nonempty face of
`K ∩ ker L` of dimension `3 - 1`. (4) For `t = 1`, `K ∩ ker L = S` and `F_q ∩ ker L = S ∩ {h q = 1}`.
-/

open Set Module

namespace KalaiD5

namespace CentralAt

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {H : Submodule ℝ E}

/-- **Lemma `lem:hyp-original-facets` (b), case `t = 1`.** Under the polar-fibre data with
`s(P) = 243` and `t = 1`, for a vertex `q` of `P` in `H`, the trace `S ∩ {h | h q = 1}` of the
original facet `F_q` on `S = QH° ∩ {|h a| ≤ 1 - t}` is a nonempty face of `S` with
`dim + 1 = dim S` (a facet of `S`). -/
theorem originalFacet_inter_ker_spec_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) (heq : t = 1) (q : H)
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
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4 := by
    rw [hMeq]
    exact ncard_insert_four_le _ _ _ _
  -- the counting input `s(X) = s(K) + 6 s(K ∩ ker L)`
  have hcount := polarFibre_faceCount_eq_ker_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp
    hp' ht0 ht1 ha ha0 h243 heq
  -- the polar fibre model `X`
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_prod_of_ker_eq hker hp
  have hPhi := hc.image_eq_polarFibreModel hP hfull h5 hH hker hp hp' hMeq ha hΦ
  obtain ⟨hXP, -⟩ := polytopeSet_polarFibre hP hfull hc h5 hker hp hΦ hPhi
  obtain ⟨hKP, hKc, -, -⟩ :=
    polarFibre_inter_abs_le_spec hP hfull hc h5 hH hM hspan a (c := 1 + t) (by linarith)
  obtain ⟨-, -, hSspan, hS3⟩ :=
    polarFibre_inter_ker_spec hP hfull hc h5 hH hM hspan a ha0 (c := 1 + t) (by linarith)
  obtain ⟨hFface, hF3, hoff, -⟩ :=
    originalFacet_spec hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha ha0 q hq
  set QH := ((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) with hQH
  set K := polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} with hK
  set F := K ∩ {h : Module.Dual ℝ H | h q = 1} with hF
  set L : Module.Dual ℝ (Module.Dual ℝ H) := Module.Dual.eval ℝ H a with hL
  have hπ : Prod.fst '' {w : Module.Dual ℝ H × ℝ | w.1 ∈ polar QH ∧ |w.2| ≤ 1 ∧
      |L w.1 + t * w.2| ≤ 1} = K := image_fst_polarFibre ht0
  -- `S ∩ ker L = S`-description
  have hSeq : K ∩ {y | L y = 0} = polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t} := by
    ext h
    simp only [hK, hL, mem_inter_iff, mem_ofPred_eq, Module.Dual.eval_apply, heq, sub_self,
      abs_nonpos_iff]
    constructor
    · rintro ⟨⟨hh, -⟩, h0⟩
      exact ⟨hh, h0⟩
    · rintro ⟨hh, h0⟩
      exact ⟨⟨hh, by rw [h0, abs_zero]; norm_num⟩, h0⟩
  have hFeq : F ∩ {y | L y = 0} =
      polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t} ∩ {h | h q = 1} := by
    rw [hF, inter_assoc, inter_comm {h : Module.Dual ℝ H | h q = 1}, ← inter_assoc, hSeq.symm]
  have hS3' : finrank ℝ (vectorSpan ℝ (polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t})) = 3 := by
    rw [← hSeq]
    exact hS3
  -- `F_q ⊄ ker L`
  have hF0 : ¬ ∀ y ∈ F, L y = 0 := by
    intro hF0
    have hle : vectorSpan ℝ F ≤ LinearMap.ker L := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp [LinearMap.mem_ker, hF0 x hx, hF0 y hy]
    have hker3 : finrank ℝ (LinearMap.ker L) = 3 := by
      rw [← hSspan, hS3]
    have hveq : vectorSpan ℝ F = LinearMap.ker L :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [hF3, hker3])
    have hFne : F.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, vectorSpan_empty, finrank_bot] at hF3
      omega
    obtain ⟨h₀, hh₀⟩ := hFne
    have hmem : h₀ ∈ vectorSpan ℝ F := hveq ▸ (LinearMap.mem_ker.2 (hF0 h₀ hh₀))
    have hq0 : vectorSpan ℝ F ≤ LinearMap.ker (Module.Dual.eval ℝ H q) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have h1 : x q = 1 := hx.2
      have h2 : y q = 1 := hy.2
      simp [LinearMap.mem_ker, h1, h2]
    have := LinearMap.mem_ker.1 (hq0 hmem)
    have h1 : h₀ q = 1 := hh₀.2
    simp [h1] at this
  -- symmetric `K`: both signs of `L` occur on `K`
  obtain ⟨y₀, hy₀F, hy₀⟩ : ∃ y ∈ F, L y ≠ 0 := by
    push Not at hF0
    exact hF0
  have hy₀K : y₀ ∈ K := hy₀F.1
  have hneg : -y₀ ∈ K := by
    have h := hKc y₀ hy₀K
    simpa [AffineEquiv.pointReflection_apply, Equiv.pointReflection_apply] using h
  have hLneg : L (-y₀) = -L y₀ := map_neg L y₀
  have hKX : PolytopeSet (Prod.fst '' {w : Module.Dual ℝ H × ℝ | w.1 ∈ polar QH ∧ |w.2| ≤ 1 ∧
      |L w.1 + t * w.2| ≤ 1}) := by rw [hπ]; exact hKP
  have hKposneg : (∃ y ∈ K, 0 < L y) ∧ ∃ y ∈ K, L y < 0 := by
    rcases lt_or_gt_of_ne hy₀ with h | h
    · exact ⟨⟨-y₀, hneg, by rw [hLneg]; linarith⟩, ⟨y₀, hy₀K, h⟩⟩
    · exact ⟨⟨y₀, hy₀K, h⟩, ⟨-y₀, hneg, by rw [hLneg]; linarith⟩⟩
  rw [← hπ] at hKP hKposneg
  obtain ⟨cp, cm, hcp, hcm, -⟩ := hKX.exists_kernel_cofaces L hKposneg.1 hKposneg.2
  -- `F_q` as a face of `π X`
  have hFface' : IsFaceOf F (Prod.fst '' {w : Module.Dual ℝ H × ℝ | w.1 ∈ polar QH ∧ |w.2| ≤ 1 ∧
      |L w.1 + t * w.2| ≤ 1}) := by rw [hπ]; exact hFface
  obtain ⟨hface, hne, hdim⟩ := PolytopeSet.kernel_trace_of_faceCount_eq hXP heq cp cm hcp hcm
    hcount (⟨F, hFface'⟩ : Face _) (by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · exact hoff.1 fun y hy ↦ h y hy
      · exact hoff.2 fun y hy ↦ h y hy) hF0
  have hface' : IsFaceOf (F ∩ {y | L y = 0}) (Prod.fst '' {w : Module.Dual ℝ H × ℝ |
      w.1 ∈ polar QH ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} ∩ {y | L y = 0}) := hface
  have hne' : (F ∩ {y | L y = 0}).Nonempty := hne
  have hdim' : finrank ℝ (vectorSpan ℝ (F ∩ {y | L y = 0})) + 1 =
      finrank ℝ (vectorSpan ℝ F) := hdim
  rw [hπ, hSeq, hFeq] at hface'
  rw [hFeq] at hne' hdim'
  refine ⟨hface', hne', ?_⟩
  rw [hS3']
  omega

end CentralAt

end KalaiD5
