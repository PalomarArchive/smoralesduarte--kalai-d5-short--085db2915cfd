module

public import KalaiD5.Short.HypCountSlab
public import KalaiD5.Short.HypCountKernel
public import KalaiD5.Short.HypPolarFibreIrredundant
public import KalaiD5.Short.PolarFibreProjection
public import KalaiD5.Recognition.LowDimFour

@[expose] public section

/-!
# The bound `s(P) ≥ 243` in case (iii) of the hyperplane reduction

Blueprint node `lem:hyp-bound` (chapter `hyperplane.tex`); manuscript `kalai_d5_reduced.tex`
L175–L176 ("Since `S` has dimension four or three respectively, both bounds give `s(P) ≥ 243`, with
`K, S` Hanner at equality.").

Setting (the *polar-fibre data*, the output of `CentralAt.exists_polarFibre_coords`): `E` a real
vector space with `finrank ℝ E = 5`, `P ⊆ E` a full-dimensional polytope centred at `0`, `H` a linear
hyperplane (`IsCoatom H`) spanned by the vertices of `P` it contains, `ζ` with `ker ζ = H`, vertices
`p`, `p'` with `vert P \ H = {±p, ±p'}`, `ζ p = 1`, `ζ p' = t ∈ (0, 1]`, and `a = p' - t • p ≠ 0` in `H`.
Written inline, with no new definition:
* `QH = (↑)⁻¹' convexHull ℝ (extremePoints ℝ P ∩ H) ⊆ H`;
* `K = QH° ∩ {h | |h a| ≤ 1 + t}` and `S = QH° ∩ {h | |h a| ≤ 1 - t}` in `H*` (for `t = 1`, `S` is the
  section `K ∩ {h a = 0}`).

Main results:
* `CentralAt.polarFibre_count_chain`: `K` and `S` are nonempty polytopes centred at `0` of
  dimensions `4` and `dim S ≤ 4`, and `s(K) + c s(S) ≤ s(P)` with `c * 3 ^ dim S = 162` (`c = 2`,
  `dim S = 4` for `t < 1` by `PolytopeSet.faceCount_add_two_mul_faceCount_slab_le`; `c = 6`, `dim S = 3`
  for `t = 1` by `PolytopeSet.faceCount_add_six_mul_faceCount_inter_ker_le`);
* `CentralAt.two_hundred_forty_three_le_faceCount_of_polarFibre`: `243 ≤ s(P)`;
* `CentralAt.polarFibre_hannerIn_of_faceCount_eq`: if `s(P) = 243`, then `s(K) = 81`,
  `s(S) = 3 ^ dim S`, and `K`, `S` are Hanner in their linear spans;
* `CentralAt.two_hundred_forty_three_le_faceCount_of_span_eq`: `243 ≤ s(P)` in case (iii) of the
  hyperplane reduction, from `(vert P \ H).ncard = 4` and `span (vert P ∩ H) = H` alone.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {H : Submodule ℝ E}

/-- A set literal with four elements has at most four elements. -/
theorem ncard_insert_four_le {α : Type*} (p q r s : α) : ({p, q, r, s} : Set α).ncard ≤ 4 := by
  refine (Set.ncard_insert_le _ _).trans ?_
  refine (Nat.add_le_add_right (Set.ncard_insert_le _ _) 1).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Set.ncard_insert_le _ _) 1) 1).trans ?_
  rw [Set.ncard_singleton]

namespace CentralAt

/-- **The count chain of `lem:hyp-bound`.** Under the polar-fibre data, `K = QH° ∩ {|h a| ≤ 1 + t}`
and `S = QH° ∩ {|h a| ≤ 1 - t}` are nonempty polytopes centred at `0`, `K` of dimension `4` and `S`
of dimension at most `4`, and there is `c` with `c * 3 ^ dim S = 162` and `s(K) + c s(S) ≤ s(P)`.

For `t < 1`: `c = 2`, `dim S = 4` (`lem:hyp-count-t-lt-one`). For `t = 1`: `S = K ∩ {h a = 0}`,
`c = 6`, `dim S = 3` (`lem:hyp-count-t-one`, with `L` positive somewhere on `K` by
`lem:hyp-polar-fibre` (e) and negative somewhere by symmetry). -/
theorem polarFibre_count_chain (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) :
    PolytopeSet (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) ∧
      CentralAt 0 (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) ∧
      (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t}).Nonempty ∧
      finrank ℝ (vectorSpan ℝ (polar (((↑) : H → E) ⁻¹'
        convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t})) = 4 ∧
      PolytopeSet (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 - t}) ∧
      CentralAt 0 (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 - t}) ∧
      (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 - t}).Nonempty ∧
      finrank ℝ (vectorSpan ℝ (polar (((↑) : H → E) ⁻¹'
        convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 - t})) ≤ 4 ∧
      ∃ c : ℕ, c * 3 ^ finrank ℝ (vectorSpan ℝ (polar (((↑) : H → E) ⁻¹'
          convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
          {h : Module.Dual ℝ H | |h a| ≤ 1 - t})) = 162 ∧
        faceCount (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
            {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) +
          c * faceCount (polar (((↑) : H → E) ⁻¹'
            convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
            {h : Module.Dual ℝ H | |h a| ≤ 1 - t}) ≤ faceCount P := by
  set QH := ((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) with hQH
  have hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4 := by
    rw [hMeq]
    exact ncard_insert_four_le _ _ _ _
  have hpP : p ∈ extremePoints ℝ P := by
    have : p ∈ extremePoints ℝ P \ (H : Set E) := by rw [hMeq]; simp
    exact this.1
  have hp'P : p' ∈ extremePoints ℝ P := by
    have : p' ∈ extremePoints ℝ P \ (H : Set E) := by rw [hMeq]; simp
    exact this.1
  -- the polar fibre model `X` of `P°`
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_prod_of_ker_eq hker hp
  have hPhi := hc.image_eq_polarFibreModel hP hfull h5 hH hker hp hp' hMeq ha hΦ
  obtain ⟨-, -, -, hcount⟩ := hc.image_polar_eq_polarFibre hP hfull h5 hker hp hΦ hPhi
  obtain ⟨hX, -⟩ := polytopeSet_polarFibre hP hfull hc h5 hker hp hΦ hPhi
  -- the linear form `L = eval a` on `H*`
  set L : Module.Dual ℝ (Module.Dual ℝ H) := Module.Dual.eval ℝ H a with hL
  have hLa : ∀ h : Module.Dual ℝ H, L h = h a := fun _ ↦ rfl
  have hXL : {w : Module.Dual ℝ H × ℝ | w.1 ∈ polar QH ∧ |w.2| ≤ 1 ∧ |w.1 a + t * w.2| ≤ 1} =
      {w : Module.Dual ℝ H × ℝ | w.1 ∈ polar QH ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} := rfl
  rw [hXL] at hX hcount
  -- `π '' X = K`
  have hK : Prod.fst '' {w : Module.Dual ℝ H × ℝ | w.1 ∈ polar QH ∧ |w.2| ≤ 1 ∧
      |L w.1 + t * w.2| ≤ 1} = polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} :=
    image_fst_polarFibre ht0
  obtain ⟨hKP, hKc, -, hK4⟩ :=
    polarFibre_inter_abs_le_spec hP hfull hc h5 hH hM hspan a (c := 1 + t) (by linarith)
  have hKne : (polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t}).Nonempty :=
    ⟨0, zero_mem_polar QH, by simp only [mem_ofPred_eq, LinearMap.zero_apply, abs_zero]; linarith⟩
  have hSne : (polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t}).Nonempty :=
    ⟨0, zero_mem_polar QH, by simp only [mem_ofPred_eq, LinearMap.zero_apply, abs_zero]; linarith⟩
  refine ⟨hKP, hKc, hKne, hK4, ?_⟩
  rcases ht1.lt_or_eq with hlt | heq
  · -- `t < 1`: `S` is a four-dimensional slab section, `c = 2`
    obtain ⟨hSP, hSc, -, hS4⟩ :=
      polarFibre_inter_abs_le_spec hP hfull hc h5 hH hM hspan a (c := 1 - t) (by linarith)
    have hSeq : polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩
        {y | -(1 - t) ≤ L y ∧ L y ≤ 1 - t} = polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t} := by
      ext h
      simp only [mem_inter_iff, mem_ofPred_eq, hLa, abs_le]
      constructor
      · rintro ⟨⟨hh, -⟩, h1, h2⟩
        exact ⟨hh, h1, h2⟩
      · rintro ⟨hh, h1, h2⟩
        exact ⟨⟨hh, by linarith, by linarith⟩, h1, h2⟩
    have hcnt := PolytopeSet.faceCount_add_two_mul_faceCount_slab_le hX ht0 hlt
    rw [hK, hSeq, hcount] at hcnt
    refine ⟨hSP, hSc, hSne, hS4.le, 2, by rw [hS4]; norm_num, ?_⟩
    omega
  · -- `t = 1`: `S = K ∩ ker L` is three-dimensional, `c = 6`
    obtain ⟨hSP, hSc, -, hS3⟩ :=
      polarFibre_inter_ker_spec hP hfull hc h5 hH hM hspan a ha0 (c := 1 + t) (by linarith)
    have hSeq : polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩
        {h : Module.Dual ℝ H | h a = 0} = polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t} := by
      ext h
      simp only [mem_inter_iff, mem_ofPred_eq, heq, sub_self, abs_nonpos_iff]
      constructor
      · rintro ⟨⟨hh, -⟩, h0⟩
        exact ⟨hh, h0⟩
      · rintro ⟨hh, h0⟩
        exact ⟨⟨hh, by rw [h0, abs_zero]; norm_num⟩, h0⟩
    rw [hSeq] at hSP hSc hS3
    -- `L` takes both signs on `K`
    obtain ⟨h, hh, hha, hlt⟩ :=
      exists_mem_polar_one_sub_lt_apply hP hfull hc h5 hH hM hspan hker hpP hp'P hp hp' ht0 ht1
        ha ha0
    have hhK : h ∈ polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} := ⟨hh, hha⟩
    have hnK : -h ∈ polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} := by
      have := hKc h hhK
      simpa [Equiv.pointReflection_apply] using this
    have hpos : ∃ y ∈ Prod.fst '' {w : Module.Dual ℝ H × ℝ | w.1 ∈ polar QH ∧ |w.2| ≤ 1 ∧
        |L w.1 + t * w.2| ≤ 1}, 0 < L y :=
      ⟨h, hK ▸ hhK, by rw [hLa]; linarith⟩
    have hneg : ∃ y ∈ Prod.fst '' {w : Module.Dual ℝ H × ℝ | w.1 ∈ polar QH ∧ |w.2| ≤ 1 ∧
        |L w.1 + t * w.2| ≤ 1}, L y < 0 :=
      ⟨-h, hK ▸ hnK, by rw [hLa, LinearMap.neg_apply]; linarith⟩
    have hcnt := PolytopeSet.faceCount_add_six_mul_faceCount_inter_ker_le hX heq hpos hneg
    have hSeq' : polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩ {y | L y = 0} =
        polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t} := hSeq
    rw [hK, hSeq', hcount] at hcnt
    exact ⟨hSP, hSc, hSne, by omega, 6, by rw [hS3]; norm_num, hcnt⟩

/-- **Lemma `lem:hyp-bound`, the bound.** Under the polar-fibre data (case (iii) of the hyperplane
reduction, in the coordinates of `CentralAt.exists_polarFibre_coords`), `P` has at least `243`
nonempty faces: `s(P) ≥ s(K) + c s(S) ≥ 81 + c * 3 ^ dim S = 243` by the lower-dimensional theorem
`CentralAt.three_pow_finrank_le_faceCount_of_finrank_le_four`. -/
theorem two_hundred_forty_three_le_faceCount_of_polarFibre (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) :
    243 ≤ faceCount P := by
  obtain ⟨hKP, hKc, hKne, hK4, hSP, hSc, hSne, hS4, c, hc162, hcnt⟩ :=
    polarFibre_count_chain hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha ha0
  have hK := hKc.three_pow_finrank_le_faceCount_of_finrank_le_four hKP hKne hK4.le
  have hS := hSc.three_pow_finrank_le_faceCount_of_finrank_le_four hSP hSne hS4
  rw [hK4] at hK
  have hS' := Nat.mul_le_mul_left c hS
  rw [hc162] at hS'
  generalize faceCount (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
    {h : Module.Dual ℝ H | |h a| ≤ 1 - t}) = s at hS' hcnt
  norm_num at hK
  omega

/-- **Lemma `lem:hyp-bound`, equality.** Under the polar-fibre data, if `s(P) = 243`, then
`s(K) = 81`, `s(S) = 3 ^ dim S`, and `K` and `S` are geometric Hanner polytopes in their linear spans
(by `CentralAt.hannerIn_of_faceCount_eq_three_pow_of_finrank_le_four`). -/
theorem polarFibre_hannerIn_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) :
    faceCount (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) = 81 ∧
      faceCount (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 - t}) =
        3 ^ finrank ℝ (vectorSpan ℝ (polar (((↑) : H → E) ⁻¹'
          convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
          {h : Module.Dual ℝ H | |h a| ≤ 1 - t})) ∧
      HannerIn (Submodule.span ℝ (polar (((↑) : H → E) ⁻¹'
          convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
          {h : Module.Dual ℝ H | |h a| ≤ 1 + t}))
        (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
          {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) ∧
      HannerIn (Submodule.span ℝ (polar (((↑) : H → E) ⁻¹'
          convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
          {h : Module.Dual ℝ H | |h a| ≤ 1 - t}))
        (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
          {h : Module.Dual ℝ H | |h a| ≤ 1 - t}) := by
  obtain ⟨hKP, hKc, hKne, hK4, hSP, hSc, hSne, hS4, c, hc162, hcnt⟩ :=
    polarFibre_count_chain hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha ha0
  have hK := hKc.three_pow_finrank_le_faceCount_of_finrank_le_four hKP hKne hK4.le
  have hS := hSc.three_pow_finrank_le_faceCount_of_finrank_le_four hSP hSne hS4
  rw [hK4] at hK
  norm_num at hK
  have hS' := Nat.mul_le_mul_left c hS
  rw [hc162] at hS'
  rw [h243] at hcnt
  -- every inequality of the chain is tight
  have hKeq : faceCount (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
      {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) = 81 := by omega
  have hcS : c * faceCount (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
      {h : Module.Dual ℝ H | |h a| ≤ 1 - t}) = c * 3 ^ finrank ℝ (vectorSpan ℝ (polar
        (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 - t})) := by omega
  have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hc162)
  have hSeq := Nat.eq_of_mul_eq_mul_left hc0 hcS
  refine ⟨hKeq, hSeq, ?_, ?_⟩
  · refine hKc.hannerIn_of_faceCount_eq_three_pow_of_finrank_le_four hKP hKne hK4.le ?_
    rw [hK4, hKeq]
    norm_num
  · exact hSc.hannerIn_of_faceCount_eq_three_pow_of_finrank_le_four hSP hSne hS4 hSeq

/-- **Lemma `lem:hyp-bound`, case (iii).** Let `P` be a full-dimensional polytope centred at `0` in a
five-dimensional space and `H` a linear hyperplane missing exactly two antipodal vertex pairs of `P`
(`(vert P \ H).ncard = 4`) whose vertices in `H` span `H`. Then `s(P) ≥ 243`. The coordinates come from
`CentralAt.exists_polarFibre_coords`. -/
theorem two_hundred_forty_three_le_faceCount_of_span_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hM : (extremePoints ℝ P \ (H : Set E)).ncard = 4)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) :
    243 ≤ faceCount P := by
  obtain ⟨ζ, p, p', t, hker, -, -, hMeq, hp, hp', ht0, ht1, -, ha0⟩ :=
    hc.exists_polarFibre_coords hP hfull h5 hH hM
  have hmem : p' - t • p ∈ H := by
    rw [← hker, LinearMap.mem_ker, map_sub, map_smul, hp, hp', smul_eq_mul, mul_one, sub_self]
  refine two_hundred_forty_three_le_faceCount_of_polarFibre hP hfull hc h5 hH hspan hker hMeq hp
    hp' ht0 ht1 (a := ⟨p' - t • p, hmem⟩) rfl ?_
  intro h0
  exact ha0 (congrArg Subtype.val h0)

end CentralAt

end KalaiD5
