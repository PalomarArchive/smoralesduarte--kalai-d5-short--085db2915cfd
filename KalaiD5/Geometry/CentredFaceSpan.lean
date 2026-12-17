module

public import KalaiD5.Counting.Antipodes
public import KalaiD5.Counting.LowDimEuler
public import KalaiD5.Geometry.CentralFaces
public import KalaiD5.Geometry.Exposed
public import KalaiD5.Geometry.FaceStructure
public import KalaiD5.Geometry.SupportFunctionals

@[expose] public section

/-!
# Proper faces of a centred polytope

Blueprint node `lem:centred-faces` (`blueprint/src/chapters/smallcounts.tex`), manuscript
`kalai_d5_reduced.tex` L203–L205, L215–L217, L232–L233, L241–L242.

Let `P` be a full-dimensional polytope centred at `0` and `K` a nonempty proper face of `P`.

* (a) `K` contains no pair `x, -x` (`CentralAt.neg_notMem_of_mem`); the vertex set of `P` has an even
  number of elements (`CentralAt.even_ncard_extremePoints`).
* (b) `K = {x ∈ P | φ x = 1}` for a functional `φ ≤ 1` on `P` (`CentralAt.exists_dual_eq_one`), hence
  `0 ∉ aff K` (`CentralAt.zero_notMem_affineSpan`) and `dim span K = dim aff K + 1`
  (`CentralAt.finrank_span_eq_finrank_vectorSpan_add_one`).
* (c) For a nonempty face `R` of `K`, `K ∩ span R = R` (`CentralAt.inter_span_eq`).
* (d) Two proper faces of `P` meeting a common open ray from `0` do so in the same point
  (`CentralAt.eq_of_smul_mem`).

Everything here is general: no dimension-five hypothesis.
-/

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

namespace CentralAt

/-! ### (a): antipodal pairs and the vertex count -/

/-- A proper face of a set centred at `0` contains no pair of antipodal points. -/
theorem neg_notMem_of_mem (hc : CentralAt 0 P) {K : Set E} (hK : IsFaceOf K P) (hKP : K ≠ P)
    {x : E} (hx : x ∈ K) : -x ∉ K :=
  fun hx' ↦ hKP (hc.eq_of_mem_of_neg_mem hK hx hx')

/-- The number of vertices of a polytope centred at `0`, other than `{0}`, is even: the vertices
are the faces of rank `1`, which come in antipodal pairs. -/
theorem even_ncard_extremePoints (hP : PolytopeSet P) (hc : CentralAt 0 P) (hP0 : P ≠ {0}) :
    Even (Set.extremePoints ℝ P).ncard := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  have h0 : (0 : E) ∈ P := hc.center_mem hP.convex hne
  obtain ⟨y, hyP, hy0⟩ : ∃ y ∈ P, y ≠ 0 := by
    by_contra h
    push Not at h
    exact hP0 (Subset.antisymm (fun y hy ↦ h y hy) (singleton_subset_iff.2 h0))
  have := hP.finiteDimensional_vectorSpan
  have hk : 1 ≤ finrank ℝ (vectorSpan ℝ P) := by
    refine Nat.one_le_iff_ne_zero.2 fun h ↦ hy0 ?_
    have hbot : vectorSpan ℝ P = ⊥ := Submodule.finrank_eq_zero.1 h
    have : y -ᵥ (0 : E) ∈ vectorSpan ℝ P := vsub_mem_vectorSpan ℝ hyP h0
    rw [hbot] at this
    simpa using this
  rw [← hP.natCard_rank_eq_one]
  exact hc.even_natCard_rank le_rfl hk

/-! ### (b): the normalized functional -/

/-- A nonempty proper face `K` of a full-dimensional polytope centred at `0` is the level set
`{φ = 1}` of a functional with `φ ≤ 1` on `P`. -/
theorem exists_dual_eq_one (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    {K : Set E} (hK : IsFaceOf K P) (hne : K.Nonempty) (hKP : K ≠ P) :
    ∃ φ : Module.Dual ℝ E, (∀ x ∈ P, φ x ≤ 1) ∧ K = {x ∈ P | φ x = 1} :=
  hP.exists_dual_eq_level (CentralAt.core_zero hP hfull hc) hK hne hKP

/-- The centre of a full-dimensional polytope does not lie in the affine span of a proper face: a
point of `P` in the affine span of a face lies in the face, and a face containing `0` is `P`. -/
theorem zero_notMem_affineSpan (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    {K : Set E} (hK : IsFaceOf K P) (hKP : K ≠ P) : (0 : E) ∉ affineSpan ℝ K := fun h ↦
  hKP (hc.eq_of_zero_mem hK
    (hK.mem_of_mem_affineSpan (hc.center_mem hP.convex hfull.nonempty) h))

/-- For a nonempty proper face `K` of a full-dimensional polytope centred at `0`,
`dim span K = dim aff K + 1`. -/
theorem finrank_span_eq_finrank_vectorSpan_add_one [FiniteDimensional ℝ E] (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) {K : Set E} (hK : IsFaceOf K P) (hne : K.Nonempty)
    (hKP : K ≠ P) :
    finrank ℝ (Submodule.span ℝ K) = finrank ℝ (vectorSpan ℝ K) + 1 := by
  obtain ⟨φ, -, hφ⟩ := exists_dual_eq_one hP hfull hc hK hne hKP
  obtain ⟨g, hg⟩ := hne
  exact _root_.KalaiD5.finrank_span_eq_finrank_vectorSpan_add_one hg fun x hx ↦
    (show x ∈ {x ∈ P | φ x = 1} from hφ ▸ hx).2

/-! ### (c): faces of a face and spans -/

/-- A face `R` of a nonempty proper face `K` of a full-dimensional polytope centred at `0` is cut
out of `K` by its linear span: `K ∩ span R = R`. A linear combination of points of `R` lying in
`K` has coefficient sum `1` (apply `φ`), so it lies in `aff R`, hence in `R`. (Nonemptiness of `R` is part of the blueprint statement but is
not used: for `R = ∅` both sides are empty, as `0 ∉ K`.) -/
theorem inter_span_eq (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) {K : Set E}
    (hK : IsFaceOf K P) (hne : K.Nonempty) (hKP : K ≠ P) {R : Set E} (hR : IsFaceOf R K)
    (_hRne : R.Nonempty) : K ∩ Submodule.span ℝ R = R := by
  refine Subset.antisymm ?_ fun x hx ↦ ⟨hR.isExtreme.subset hx, Submodule.subset_span hx⟩
  rintro x ⟨hxK, hxspan⟩
  obtain ⟨φ, -, hφ⟩ := exists_dual_eq_one hP hfull hc hK hne hKP
  have hφK : ∀ y ∈ K, φ y = 1 := fun y hy ↦ (show y ∈ {x ∈ P | φ x = 1} from hφ ▸ hy).2
  obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.1 hxspan
  have hsum : ∑ i, f i = 1 := by
    have h := hφK _ hxK
    simp only [map_sum, map_smul, smul_eq_mul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hφK _ (hR.isExtreme.subset (g i).2), mul_one]
  refine hR.mem_of_mem_affineSpan hxK ?_
  have hmem := affineCombination_mem_affineSpan (k := ℝ) (s := Finset.univ) hsum
    (fun i ↦ ((g i : R) : E))
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hmem
  refine affineSpan_mono ℝ ?_ hmem
  rintro _ ⟨i, rfl⟩
  exact (g i).2

/-! ### (d): rays -/

/-- If `s • w` lies in a proper face `K` of `P` and `t • w ∈ P` with `0 < s < t`, we get a
contradiction: `s • w` lies in the open segment from `0 ∈ P` to `t • w`, so `0 ∈ K`. -/
private theorem false_of_smul_mem_lt (hP : PolytopeSet P) (hc : CentralAt 0 P) {K : Set E}
    (hK : IsFaceOf K P) (hKP : K ≠ P) {w : E} {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hsw : s • w ∈ K) (htw : t • w ∈ P) : False := by
  have h0 : (0 : E) ∈ P := hc.center_mem hP.convex ⟨_, hK.isExtreme.subset hsw⟩
  have ht : 0 < t := hs.trans hst
  refine hKP (hc.eq_of_zero_mem hK ?_)
  refine hK.isExtreme.left_mem_of_mem_openSegment h0 htw hsw ?_
  refine ⟨1 - s / t, s / t, ?_, div_pos hs ht, by ring, ?_⟩
  · rw [sub_pos, div_lt_one ht]
    exact hst
  · rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ ht.ne']

/-- **Rays meet proper faces at most once** (clause (d)): if `s • w` and `t • w` with `s, t > 0` lie
in proper faces `K`, `K'` of a polytope centred at `0`, then `s = t`. -/
theorem eq_of_smul_mem (hP : PolytopeSet P) (hc : CentralAt 0 P) {K K' : Set E}
    (hK : IsFaceOf K P) (hK' : IsFaceOf K' P) (hKP : K ≠ P) (hK'P : K' ≠ P) {w : E} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hsw : s • w ∈ K) (htw : t • w ∈ K') : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact (false_of_smul_mem_lt hP hc hK hKP hs h hsw (hK'.isExtreme.subset htw)).elim
  · exact h
  · exact (false_of_smul_mem_lt hP hc hK' hK'P ht h htw (hK.isExtreme.subset hsw)).elim

end CentralAt

end KalaiD5
