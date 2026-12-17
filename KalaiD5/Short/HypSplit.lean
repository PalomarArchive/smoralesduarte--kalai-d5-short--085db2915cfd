module

public import KalaiD5.Short.HypHeights
public import KalaiD5.Short.HypOriginalVertices

@[expose] public section

/-!
# Original facet coordinates at equality: clauses (a), (b) of the product splitting

Blueprint node `lem:hyp-split`, clauses (a) and (b) (chapter `hyperplane.tex`); manuscript
`kalai_d5_reduced.tex` L183–L188.

Setting (*Fib*): exactly the hypotheses of `CentralAt.polarFibre_hannerIn_of_faceCount_eq`
(`E` an arbitrary real vector space with `finrank ℝ E = 5`, `P` full-dimensional and centred,
`H` a coatom spanned by the vertices of `P` in it, `vert P \ H = {±p, ±p'}`, `a = p' - t • p`,
`s(P) = 243`). Notation, written inline (no new definition):
`QH = (↑)⁻¹' conv (vert P ∩ H)`, `K = QH° ∩ {|h a| ≤ 1 + t}`, `S = QH° ∩ {|h a| ≤ 1 - t}`,
`T = K ∩ {h a = 1 + t}`.

The original facet coordinates are indexed by *all* vertices `q : H` of `P` in `H`
(`(q : E) ∈ extremePoints ℝ P`), i.e. `Ev h = (h q)_q`; this is the blueprint's `Ev` with both
members of each antipodal pair, since `h (-q) = -h q`.

* `eq_of_forall_extremePoints_inter_apply_eq` (a): `Ev` is injective (from `hspan` alone).
* `CentralAt.polarFibreSection_eq_of_faceCount_eq` (a): `S = {h | h a = 0 ∧ ∀ q, |h q| ≤ 1}`.
* `CentralAt.polarFibreVertex_apply_eq_one_or_neg_one_of_faceCount_eq` (a): every vertex `v` of `K`
  has `v q = ±1` for every vertex `q` of `P` in `H` (`K` is Hanner, the facet `F_q` has rank
  `dim K`, `HannerIn.mem_or_neg_mem_of_rank_eq`).
* `CentralAt.upperNeighbour_apply_of_faceCount_eq` (b): the upper neighbour `v'` of a vertex `v` of
  `S` has `v' q = v q` as soon as some vertex `t₀` of `T` has `t₀ q = v q` (the facet
  `K ∩ {h (ε q) = 1}` contains `v` and `t₀`; an edge of it from `v` upwards is an edge of `K`, hence
  `[v, v']` by uniqueness).
* `CentralAt.upperNeighbour_apply_of_varying_of_faceCount_eq` (b), `i ∈ J`: if `Ev_q` is not
  constant on `vert T`, then `v' q = v q`.
* `CentralAt.upperNeighbour_apply_of_constant_of_faceCount_eq` (b), `i ∉ J`: if `Ev_q` is constant
  on `vert T`, then `v' q` is that constant value.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {H : Submodule ℝ E}

/-- **Lemma `lem:hyp-split` (a), `Ev` is injective.** A linear form on `H` is determined by its
values at the vertices of `P` in `H`, as these span `H`. -/
theorem eq_of_forall_extremePoints_inter_apply_eq
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {h h' : Module.Dual ℝ H}
    (hh : ∀ q : H, (q : E) ∈ extremePoints ℝ P → h q = h' q) : h = h' :=
  LinearMap.ext_on (s := ((↑) : H → E) ⁻¹' extremePoints ℝ P)
    (CentralAt.span_extremePoints_preimage_eq_top hspan) hh

namespace CentralAt

/-- **Lemma `lem:hyp-split` (a), `S` is a section of a cube.** Under (Fib), `t = 1` and
`S = {h | h a = 0 ∧ ∀ q, |h q| ≤ 1}`, the section by `ker (eval a)` of the cube cut out by the
original facet coordinates. -/
theorem polarFibreSection_eq_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) :
    polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 - t} =
      {h : Module.Dual ℝ H | h a = 0 ∧ ∀ q : H, (q : E) ∈ extremePoints ℝ P → |h q| ≤ 1} := by
  have ht := polarFibre_eq_one_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha
    ha0 h243
  rw [polar_polarFibreBase_eq hc]
  ext h
  simp only [mem_inter_iff, mem_ofPred_eq, ht, sub_self, abs_nonpos_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

/-- A vertex `v` of `K` takes the values `±1` at a vertex `q` of `P` in `H` as soon as
`F_q = K ∩ {h q = 1}` is a face of `K` of rank `dim span K` (and `K` is Hanner in its span). -/
private theorem apply_eq_one_or_neg_one_of_hanner {K : Set (Module.Dual ℝ H)}
    (hHan : HannerIn (Submodule.span ℝ K) K) {q : H} (hF : IsFaceOf (K ∩ {h | h q = 1}) K)
    (hFne : (K ∩ {h | h q = 1}).Nonempty)
    (hFdim : finrank ℝ (vectorSpan ℝ (K ∩ {h | h q = 1})) + 1 = finrank ℝ (Submodule.span ℝ K))
    {v : Module.Dual ℝ H} (hv : v ∈ extremePoints ℝ K) : v q = 1 ∨ v q = -1 := by
  set F : Face K := ⟨_, hF⟩ with hFdef
  have hrank : F.rank = finrank ℝ (Submodule.span ℝ K) := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one F hFne]
    exact hFdim
  have hpos : 1 ≤ finrank ℝ (Submodule.span ℝ K) := by
    omega
  rcases hHan.mem_or_neg_mem_of_rank_eq hpos F hrank hv with h | h
  · exact Or.inl h.2
  · right
    have h2 : (-v) q = 1 := h.2
    rw [LinearMap.neg_apply] at h2
    linarith

/-- **Lemma `lem:hyp-split` (a), vertices of `K` have original coordinates `±1`.** Under (Fib), for
a vertex `v` of `K = QH° ∩ {|h a| ≤ 1 + t}` and every vertex `q` of `P` in `H`, `v q = 1` or
`v q = -1`. Proof: `K` is Hanner in its span (`polarFibre_hannerIn_of_faceCount_eq`);
`F_q = K ∩ {h q = 1}` is a face of dimension `3` (`originalFacet_spec`), hence of rank
`4 = dim K`; `HannerIn.mem_or_neg_mem_of_rank_eq` gives `v ∈ F_q` or `-v ∈ F_q`. -/
theorem polarFibreVertex_apply_eq_one_or_neg_one_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) {v : Module.Dual ℝ H}
    (hv : v ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t}))
    (q : H) (hq : (q : E) ∈ extremePoints ℝ P) : v q = 1 ∨ v q = -1 := by
  have hHan := (polarFibre_hannerIn_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp'
    ht0 ht1 ha ha0 h243).2.2.1
  obtain ⟨hF, hFdim, -⟩ := originalFacet_spec hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha
    ha0 q hq
  have hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4 := by
    rw [hMeq]
    exact ncard_insert_four_le _ _ _ _
  obtain ⟨-, -, -, hK4⟩ :=
    polarFibre_inter_abs_le_spec hP hfull hc h5 hH hM hspan a (c := 1 + t) (by linarith)
  have hFne : (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
      {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩ {h | h q = 1}).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, vectorSpan_empty, finrank_bot] at hFdim
    omega
  refine apply_eq_one_or_neg_one_of_hanner hHan hF hFne ?_ hv
  rw [← hHan.vectorSpan_eq, hK4, hFdim]

/-- Negation preserves the vertices of `P` in `H`, hence `ε • q` is again one for `ε = ±1`. -/
private theorem smul_mem_extremePoints_of_eq_one_or_neg_one (hc : CentralAt 0 P) {q : H}
    (hq : (q : E) ∈ extremePoints ℝ P) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ((ε • q : H) : E) ∈ extremePoints ℝ P := by
  rcases hε with rfl | rfl
  · simpa using hq
  · simpa using (hc.neg_mem_extremePoints_inter (H := H) ⟨hq, q.2⟩).1

/-- **Lemma `lem:hyp-split` (b), the upper neighbour keeps the coordinate.** Under (Fib), let `v` be
a vertex of `S`, `v'` a neighbour of `v` in `K` with `v' a > 0` (the upper neighbour), `q` a vertex
of `P` in `H`, and `t₀` a vertex of `T = K ∩ {h a = 1 + t}` with `t₀ q = v q`. Then `v' q = v q`.
Proof: with `ε = v q = ±1`, `ε q` is a vertex of `P` in `H` and `F = K ∩ {h (ε q) = 1}` is a face of
`K` (`originalFacet_spec`) containing `v` and `t₀`, which are vertices of `F`
(`IsFaceOf.extremePoints_eq`). By `PolytopeSet.exists_isEdge_lt` in `F` with `μ = eval a`, `v` has a
neighbour `v''` in `F` with `v'' a > 0`; it is an edge of `K` (`isEdge_face_iff`), so `v'' = v'` by
the uniqueness in `existsUnique_upperNeighbour_of_faceCount_eq`, and `v' ∈ F`. -/
theorem upperNeighbour_apply_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) {v v' : Module.Dual ℝ H}
    (hv : v ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t}))
    (hedge : IsEdge (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) v v')
    (hv'a : 0 < v' a) (q : H) (hq : (q : E) ∈ extremePoints ℝ P)
    {t₀ : Module.Dual ℝ H}
    (ht₀ : t₀ ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩
      {h : Module.Dual ℝ H | h a = 1 + t}))
    (ht₀q : t₀ q = v q) : v' q = v q := by
  have ht := polarFibre_eq_one_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha
    ha0 h243
  obtain ⟨hsat, -, hvK⟩ := sectionVertex_spec_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp
    hp' ht0 ht1 ha ha0 h243 hv
  obtain ⟨-, -, hTv, -⟩ := polarFibreTop_spec_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq
    hp hp' ht0 ht1 ha ha0 h243
  have ht₀T := extremePoints_subset ht₀
  have ht₀K := ht₀T.1
  have ht₀e : t₀ ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) ∩
      {h : Module.Dual ℝ H | h a = 1 + t} := by rw [← hTv]; exact ht₀
  obtain ⟨hKP, -, -, -⟩ := polarFibre_inter_abs_le_spec hP hfull hc h5 hH
    (by rw [hMeq]; exact ncard_insert_four_le _ _ _ _) hspan a (c := 1 + t) (by linarith)
  set ε : ℝ := v q with hε
  have hε1 : ε = 1 ∨ ε = -1 := hsat q hq
  have hqε := smul_mem_extremePoints_of_eq_one_or_neg_one hc hq hε1
  obtain ⟨hF, -⟩ := originalFacet_spec hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha ha0
    _ hqε
  have hεε : ε * ε = 1 := by rcases hε1 with h | h <;> rw [h] <;> norm_num
  set F : Set (Module.Dual ℝ H) := polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩
      {h : Module.Dual ℝ H | h (ε • q) = 1} with hFdef
  have hvF : v ∈ F :=
    ⟨hvK.1, by rw [mem_ofPred_eq, map_smul, smul_eq_mul]; exact hεε⟩
  have ht₀F : t₀ ∈ F :=
    ⟨ht₀K, by rw [mem_ofPred_eq, map_smul, smul_eq_mul, ht₀q]; exact hεε⟩
  have hFpoly := IsFaceOf.polytopeSet hKP hF
  have hvFe : v ∈ extremePoints ℝ F := by
    rw [hF.extremePoints_eq]; exact ⟨hvF, hvK⟩
  have ht₀Fe : t₀ ∈ extremePoints ℝ F := by
    rw [hF.extremePoints_eq]; exact ⟨ht₀F, ht₀e.1⟩
  have hva0 : v a = 0 := by
    have h1 : |v a| ≤ 1 - t := hv.1.2
    rw [ht, sub_self] at h1
    exact abs_nonpos_iff.1 h1
  have hlt : Module.Dual.eval ℝ H a v < Module.Dual.eval ℝ H a t₀ := by
    have h2 : t₀ a = 1 + t := ht₀T.2
    simp only [Module.Dual.eval_apply, hva0, h2]
    linarith
  obtain ⟨w, hw, hwlt⟩ :=
    PolytopeSet.exists_isEdge_lt hFpoly hvFe (Module.Dual.eval ℝ H a) ht₀Fe hlt
  have hwpos : 0 < w a := by
    simpa only [Module.Dual.eval_apply, hva0] using hwlt
  have hwF : w ∈ F := hw.mem_and_mem.2
  have hwedge := (isEdge_face_iff (⟨F, hF⟩ : Face _) hvF hwF).1 hw
  have hweq : v' = w := (existsUnique_upperNeighbour_of_faceCount_eq hP hfull hc h5 hH hspan hker
    hMeq hp hp' ht0 ht1 ha ha0 h243 hv).1.unique ⟨hedge, hv'a⟩ ⟨hwedge, hwpos⟩
  rw [hweq]
  have h3 : w (ε • q) = 1 := hwF.2
  rw [map_smul, smul_eq_mul] at h3
  rcases hε1 with h | h
  · rw [h] at h3 ⊢; linarith
  · rw [h] at h3 ⊢; linarith

/-- **Lemma `lem:hyp-split` (b), `i ∈ J`.** Under (Fib), let `v` be a vertex of `S`, `v'` its upper
neighbour in `K` (`IsEdge K v v'`, `v' a > 0`) and `q` a vertex of `P` in `H` such that the
coordinate `h ↦ h q` is not constant on the vertices of `T`. Then `v' q = v q`. The vertices of `T`
are vertices of `K` (`polarFibreTop_spec_of_faceCount_eq`), so the coordinate takes the values
`±1` on them (`polarFibreVertex_apply_eq_one_or_neg_one_of_faceCount_eq`), and `v q = ±1`
(`sectionVertex_spec_of_faceCount_eq`); so some vertex `t₀` of `T` has `t₀ q = v q` and
`upperNeighbour_apply_of_faceCount_eq` applies. -/
theorem upperNeighbour_apply_of_varying_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) {v v' : Module.Dual ℝ H}
    (hv : v ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t}))
    (hedge : IsEdge (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) v v')
    (hv'a : 0 < v' a) (q : H) (hq : (q : E) ∈ extremePoints ℝ P)
    (hvar : ∃ t₁ ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩
      {h : Module.Dual ℝ H | h a = 1 + t}),
      ∃ t₂ ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩
      {h : Module.Dual ℝ H | h a = 1 + t}), t₁ q ≠ t₂ q) :
    v' q = v q := by
  obtain ⟨-, -, hTv, -⟩ := polarFibreTop_spec_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq
    hp hp' ht0 ht1 ha ha0 h243
  obtain ⟨hsat, -, -⟩ := sectionVertex_spec_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp
    hp' ht0 ht1 ha ha0 h243 hv
  have hTK : ∀ s ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩
      {h : Module.Dual ℝ H | h a = 1 + t}), s q = 1 ∨ s q = -1 := fun s hs =>
    polarFibreVertex_apply_eq_one_or_neg_one_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp'
      ht0 ht1 ha ha0 h243 (by rw [hTv] at hs; exact hs.1) q hq
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hvar
  have : ∃ t₀ ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩
      {h : Module.Dual ℝ H | h a = 1 + t}), t₀ q = v q := by
    by_cases h1 : t₁ q = v q
    · exact ⟨t₁, ht₁, h1⟩
    · refine ⟨t₂, ht₂, ?_⟩
      rcases hsat q hq with h | h <;> rcases hTK t₁ ht₁ with h1' | h1' <;>
        rcases hTK t₂ ht₂ with h2 | h2 <;> rw [h] at h1 ⊢ <;> rw [h1'] at h1 <;>
        first | exact h2 | (exfalso; apply h1; rfl) | exact absurd (h1'.trans h2.symm) hne
  obtain ⟨t₀, ht₀, ht₀q⟩ := this
  exact upperNeighbour_apply_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha ha0
    h243 hv hedge hv'a q hq ht₀ ht₀q

/-- **Lemma `lem:hyp-split` (b), `i ∉ J`.** Under (Fib), let `v` be a vertex of `S`, `v'` its upper
neighbour in `K` and `q` a vertex of `P` in `H` such that the coordinate `h ↦ h q` is constant on the
vertices of `T`. Then `v'` is a vertex of `T` (`existsUnique_upperNeighbour_of_faceCount_eq`), so
`v' q = t₀ q` for every vertex `t₀` of `T`. -/
theorem upperNeighbour_apply_of_constant_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) {v v' : Module.Dual ℝ H}
    (hv : v ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t}))
    (hedge : IsEdge (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) v v')
    (hv'a : 0 < v' a) (q : H)
    (hconst : ∀ t₁ ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩
      {h : Module.Dual ℝ H | h a = 1 + t}),
      ∀ t₂ ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩
      {h : Module.Dual ℝ H | h a = 1 + t}), t₁ q = t₂ q) :
    ∀ t₀ ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩
      {h : Module.Dual ℝ H | h a = 1 + t}), v' q = t₀ q := fun t₀ ht₀ =>
  hconst _ ((existsUnique_upperNeighbour_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp'
    ht0 ht1 ha ha0 h243 hv).2 v' hedge hv'a).2 t₀ ht₀

end CentralAt

end KalaiD5
