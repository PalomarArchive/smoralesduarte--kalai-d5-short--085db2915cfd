module

public import KalaiD5.Geometry.CentralFaces
public import KalaiD5.Geometry.Vertices
public import KalaiD5.Hanner.Count
public import KalaiD5.Recognition.Factor

@[expose] public section

/-!
# The bipyramid cases of the hyperplane reduction

Blueprint node `lem:hyp-bipyramid` (chapter `hyperplane.tex`); manuscript `kalai_d5_reduced.tex`
L149–L152.

Setting: `E` a real vector space with `finrank ℝ E = 5`, `P ⊆ E` a full-dimensional polytope centred
at `0` (`CentralAt 0 P`), and `H` a linear hyperplane (`IsCoatom H`). Written inline throughout:
* `S = extremePoints ℝ P ∩ H`, the vertices of `P` on `H`;
* `M = extremePoints ℝ P \ H`, the vertices of `P` off `H`;
* `Q = convexHull ℝ S`, the equatorial hull;
* `U = Submodule.span ℝ S ⊆ H`.

**Reading of "H misses at most two antipodal vertex pairs".** As `P = -P`, the vertices of `P` are
closed under negation (`CentralAt.neg_extremePoints`), and so is `H`; hence `v ∈ M ↔ -v ∈ M`, and
`0 ∉ M` as `0 ∈ H`. So `M` is the union of the antipodal vertex pairs `{v, -v}` missed by `H`, each
pair contributing two points, and "`H` misses at most two antipodal vertex pairs" is exactly
`M.ncard ≤ 4`. The set `M` is finite (`PolytopeSet.extremePoints_finite`).

Main results:
* (a1) `CentralAt.hyperplane_miss_cases`: `M` has two points and `U = H` (case (i)), or four points
  and `dim U = 3` (case (ii)), or four points and `U = H` (case (iii));
* (a2) `CentralAt.convexHull_extremePoints_inter_spec`: `Q` is a nonempty polytope centred at `0`
  with vertex set `S`, vector span `U` and `0` a core point relative to `U`, and
  `P = conv (Q ∪ M)`;
* (b) `CentralAt.faceCount_eq_three_mul_of_ncard_eq_two`: in case (i), `P` is the free sum of `Q`
  and the segment `[-p, p]`, so `s(P) = 3 s(Q) ≥ 243`, with Hanner recognition at equality;
* (c) `CentralAt.faceCount_eq_nine_mul_of_finrank_eq_three`: in case (ii), `P` is the free sum of
  `Q` and the parallelogram `D = conv {±p, ±p'}`, so `s(P) = 9 s(Q) ≥ 243`, with Hanner recognition
  at equality;
* (d) `CentralAt.ncard_eq_four_and_span_eq_of_not_hanner`: if `P` is not Hanner and `s(P) ≤ 243`,
  case (iii) holds.

The free-sum count and the recognition are the library's `CentralAt.factor_of_isCompl` and
`CentralAt.hanner_of_factor_of_isCompl` (`Recognition/Factor.lean`). The core point of `Q` relative
to `U` (clause (a2)) is proved directly by induction on the span (`core_of_mem_span`): a set
centred at `0` that is convex and contains `0` absorbs every vector of the span of any of its
subsets. This replaces the blueprint's suggested route through `CentralAt.core_zero` on the
preimage of `Q` in `U`; the statement proved is the same.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### General lemmas -/

/-- A set centred at `0` is closed under negation, and conversely. -/
theorem centralAt_zero_of_forall_neg_mem {Q : Set E} (h : ∀ x ∈ Q, -x ∈ Q) : CentralAt 0 Q := by
  intro x hx
  simpa [AffineEquiv.pointReflection_apply, Equiv.pointReflection_apply] using h x hx

/-- Let `Q` be convex, closed under negation and containing `0`. Then every vector `x` of the span
of a subset `S ⊆ Q` has a positive multiple in `Q`. -/
theorem core_of_mem_span {Q S : Set E} (hQc : Convex ℝ Q) (hneg : ∀ x ∈ Q, -x ∈ Q)
    (h0 : (0 : E) ∈ Q) (hSQ : S ⊆ Q) {x : E} (hx : x ∈ Submodule.span ℝ S) :
    ∃ t : ℝ, 0 < t ∧ t • x ∈ Q := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using hSQ hx⟩
  | zero => exact ⟨1, one_pos, by simpa using h0⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨t, ht, hty⟩ := hy
    refine ⟨s * t / (s + t), by positivity, ?_⟩
    have hst : 0 < s + t := by linarith
    have hmem := hQc hsx hty (div_nonneg ht.le hst.le) (div_nonneg hs.le hst.le)
      (by rw [← add_div, add_comm]; exact div_self hst.ne')
    convert hmem using 1
    simp only [smul_add, smul_smul]
    congr 2 <;> field_simp
  | smul a x _ hx =>
    obtain ⟨t, ht, htx⟩ := hx
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · refine ⟨t / -a, div_pos ht (neg_pos.2 ha), ?_⟩
      convert hneg _ htx using 1
      rw [smul_smul, ← neg_smul]
      congr 1
      have ha' : a ≠ 0 := ha.ne
      rw [div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self ha', mul_one]
    · exact ⟨1, one_pos, by simpa using h0⟩
    · refine ⟨t / a, div_pos ht ha, ?_⟩
      convert htx using 1
      rw [smul_smul]
      congr 1
      field_simp

/-- Removing an antipodal pair `{p, -p}`, `p ≠ 0`, from a finite set containing it lowers its
cardinality by two. -/
theorem ncard_diff_pair_add_two {M : Set E} (hMf : M.Finite) {p : E} (hp : p ∈ M) (hnp : -p ∈ M)
    (hp0 : p ≠ 0) : (M \ {p, -p}).ncard + 2 = M.ncard := by
  have hpair : ({p, -p} : Set E).ncard = 2 := Set.ncard_pair fun h ↦ hp0 <| by
    have h2 : (2 : ℝ) • p = 0 := by
      rw [two_smul]
      nth_rw 2 [h]
      exact add_neg_cancel p
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [← hpair, Set.ncard_sdiff_add_ncard_of_subset (by simp [insert_subset_iff, hp, hnp]) hMf]

omit [Module ℝ E] in
/-- Removing an antipodal pair from a set closed under negation leaves a set closed under
negation. -/
theorem neg_mem_diff_pair {M : Set E} (hM : ∀ v ∈ M, -v ∈ M) (p : E) {v : E}
    (hv : v ∈ M \ {p, -p}) : -v ∈ M \ {p, -p} := by
  obtain ⟨hvM, hvp⟩ := hv
  refine ⟨hM v hvM, fun h ↦ hvp ?_⟩
  rcases h with h | h
  · right; simp [← h]
  · left; simpa using h

/-- A finite set `M` closed under negation, avoiding `0`, nonempty and with at most four points, is
one antipodal pair `{p, -p}` or two antipodal pairs `{p, -p, p', -p'}`. -/
theorem exists_eq_pair_or_eq_two_pairs {M : Set E} (hMf : M.Finite) (hM : ∀ v ∈ M, -v ∈ M)
    (hM0 : (0 : E) ∉ M) (hne : M.Nonempty) (h4 : M.ncard ≤ 4) :
    ∃ p ∈ M, (M = {p, -p} ∧ M.ncard = 2) ∨
      ∃ p' ∈ M, M = {p, -p, p', -p'} ∧ M.ncard = 4 := by
  obtain ⟨p, hp⟩ := hne
  have hp0 : p ≠ 0 := fun h ↦ hM0 (h ▸ hp)
  have h1 := ncard_diff_pair_add_two hMf hp (hM p hp) hp0
  refine ⟨p, hp, ?_⟩
  rcases (M \ {p, -p}).eq_empty_or_nonempty with he | ⟨p', hp'⟩
  · left
    have hMeq : M = {p, -p} := by
      refine Subset.antisymm (sdiff_eq_empty.1 he) ?_
      simp [insert_subset_iff, hp, hM p hp]
    refine ⟨hMeq, ?_⟩
    rw [he, Set.ncard_empty] at h1
    omega
  · right
    have hM1 := fun v hv ↦ neg_mem_diff_pair hM p (v := v) hv
    have hp'0 : p' ≠ 0 := fun h ↦ hM0 (h ▸ hp'.1)
    have h2 := ncard_diff_pair_add_two (hMf.subset sdiff_subset) hp' (hM1 p' hp') hp'0
    have h3 : ((M \ {p, -p}) \ {p', -p'}).ncard = 0 := by omega
    rw [Set.ncard_eq_zero ((hMf.subset sdiff_subset).subset sdiff_subset)] at h3
    refine ⟨p', hp'.1, ?_, by omega⟩
    ext v
    constructor
    · intro hv
      by_contra hv'
      have : v ∈ (M \ {p, -p}) \ {p', -p'} := by
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hv'
        simp [hv, hv'.1, hv'.2.1, hv'.2.2.1, hv'.2.2.2]
      rw [h3] at this
      exact this
    · rintro (rfl | rfl | rfl | rfl)
      · exact hp
      · exact hM _ hp
      · exact hp'.1
      · exact (hM1 p' hp').1

/-! ### The vertices off `H` -/

section Vertices

variable {P : Set E} {H : Submodule ℝ E}

/-- The vertices of `P` off `H` are closed under negation. -/
theorem CentralAt.neg_mem_extremePoints_diff (hc : CentralAt 0 P) {v : E}
    (hv : v ∈ extremePoints ℝ P \ (H : Set E)) : -v ∈ extremePoints ℝ P \ (H : Set E) := by
  refine ⟨?_, fun h ↦ hv.2 (by simpa using H.neg_mem h)⟩
  rw [← hc.neg_extremePoints]
  simpa using hv.1

/-- The vertices of `P` on `H` are closed under negation. -/
theorem CentralAt.neg_mem_extremePoints_inter (hc : CentralAt 0 P) {v : E}
    (hv : v ∈ extremePoints ℝ P ∩ (H : Set E)) : -v ∈ extremePoints ℝ P ∩ (H : Set E) := by
  refine ⟨?_, H.neg_mem hv.2⟩
  rw [← hc.neg_extremePoints]
  simpa using hv.1

/-- The vertices of a full-dimensional polytope span the space linearly: the span of the vertices
on `H` and the span of those off `H` together give everything. -/
theorem PolytopeSet.span_extremePoints_inter_sup_span_diff (hP : PolytopeSet P)
    (hfull : FullDim P) (H : Submodule ℝ E) :
    Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) ⊔
      Submodule.span ℝ (extremePoints ℝ P \ (H : Set E)) = ⊤ := by
  rw [← Submodule.span_union, Set.inter_union_sdiff, eq_top_iff,
    ← hP.vectorSpan_extremePoints_eq_top hfull, vectorSpan_def, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)

end Vertices

/-! ### Clause (a): the three cases and the equatorial hull -/

section Cases

variable {P : Set E} {H : Submodule ℝ E}

/-- **Lemma `lem:hyp-bipyramid` (a), the case split.** Let `P` be a full-dimensional polytope
centred at `0` in a five-dimensional space, `H` a linear hyperplane, and suppose `H` misses at most
two antipodal vertex pairs of `P` (`M.ncard ≤ 4`, see the module docstring). Then exactly one of:
(i) `H` misses one pair and the span `U` of the vertices on `H` is `H`; (ii) `H` misses two pairs and
`dim U = 3`; (iii) `H` misses two pairs and `U = H`. -/
theorem CentralAt.hyperplane_miss_cases (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4) :
    ((extremePoints ℝ P \ (H : Set E)).ncard = 2 ∧
        Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) ∨
      ((extremePoints ℝ P \ (H : Set E)).ncard = 4 ∧
        finrank ℝ (Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E))) = 3) ∨
      ((extremePoints ℝ P \ (H : Set E)).ncard = 4 ∧
        Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  set U := Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) with hUdef
  set M := extremePoints ℝ P \ (H : Set E) with hMdef
  have hUH : U ≤ H := Submodule.span_le.2 inter_subset_right
  have htop := hP.span_extremePoints_inter_sup_span_diff hfull H
  rw [← hUdef, ← hMdef] at htop
  have hMf : M.Finite := (hP.extremePoints_finite).subset sdiff_subset
  have hM0 : (0 : E) ∉ M := fun h ↦ h.2 H.zero_mem
  -- `M` is nonempty: otherwise the vertices span inside `H ≠ ⊤`
  have hne : M.Nonempty := by
    refine nonempty_iff_ne_empty.2 fun he ↦ hH.1 ?_
    rw [he, Submodule.span_empty, sup_bot_eq] at htop
    exact eq_top_iff.2 (htop ▸ hUH)
  obtain ⟨p, hpM, hcase⟩ := exists_eq_pair_or_eq_two_pairs hMf
    (fun v hv ↦ hc.neg_mem_extremePoints_diff hv) hM0 hne hM
  have hp0 : p ≠ 0 := fun h ↦ hM0 (h ▸ hpM)
  -- `dim H = 4`
  have hH4 : finrank ℝ H = 4 := by
    have := Submodule.finrank_add_eq_of_isCompl
      (Submodule.isCompl_span_singleton_of_isCoatom_of_notMem hH hpM.2)
    rw [finrank_span_singleton hp0, h5] at this
    omega
  have hU4 : finrank ℝ U ≤ 4 := hH4 ▸ Submodule.finrank_mono hUH
  have hdimU : ∀ W : Submodule ℝ E, Submodule.span ℝ M ≤ W →
      5 ≤ finrank ℝ U + finrank ℝ W := fun W hW ↦ by
    have h1 := Submodule.finrank_add_le_finrank_add_finrank U W
    have h2 : U ⊔ W = ⊤ := eq_top_iff.2 (htop ▸ sup_le_sup_left hW U)
    rw [h2, finrank_top, h5] at h1
    exact h1
  have hUeq : 4 ≤ finrank ℝ U → U = H := fun h ↦
    Submodule.eq_of_le_of_finrank_le hUH (by omega)
  rcases hcase with ⟨hMeq, h2⟩ | ⟨p', hp'M, hMeq, h4⟩
  · -- one missed pair
    left
    refine ⟨h2, hUeq ?_⟩
    have := hdimU (ℝ ∙ p) (by
      rw [hMeq, Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact Submodule.mem_span_singleton_self _
      · exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _))
    rw [finrank_span_singleton hp0] at this
    omega
  · -- two missed pairs
    right
    have hp'0 : p' ≠ 0 := fun h ↦ hM0 (h ▸ hp'M)
    have := hdimU ((ℝ ∙ p) ⊔ (ℝ ∙ p')) (by
      rw [hMeq, Submodule.span_le]
      rintro _ (rfl | rfl | rfl | rfl)
      · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_left (Submodule.neg_mem _ (Submodule.mem_span_singleton_self _))
      · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_right
          (Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)))
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (ℝ ∙ p) (ℝ ∙ p')
    rw [finrank_span_singleton hp0, finrank_span_singleton hp'0] at h2
    rcases Nat.lt_or_ge (finrank ℝ U) 4 with hlt | hge
    · left; exact ⟨h4, by omega⟩
    · right; exact ⟨h4, hUeq hge⟩

/-- **Lemma `lem:hyp-bipyramid` (a), the equatorial hull.** In the setting of
`CentralAt.hyperplane_miss_cases`, `Q = conv S` is a nonempty polytope centred at `0`, its vertices
are exactly the vertices `S` of `P` on `H`, its vector span is `U = span S`, `0` is a core point of
`Q` relative to `U`, and `P = conv (Q ∪ M)`. -/
theorem CentralAt.convexHull_extremePoints_inter_spec (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4) :
    PolytopeSet (convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
      (convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))).Nonempty ∧
      CentralAt 0 (convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
      extremePoints ℝ (convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) =
        extremePoints ℝ P ∩ (H : Set E) ∧
      vectorSpan ℝ (convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) =
        Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) ∧
      (∀ x ∈ Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)), ∃ t : ℝ, 0 < t ∧
        t • x ∈ convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
      P = convexHull ℝ (convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) ∪
        (extremePoints ℝ P \ (H : Set E))) := by
  set S := extremePoints ℝ P ∩ (H : Set E) with hSdef
  set U := Submodule.span ℝ S with hUdef
  set Q := convexHull ℝ S with hQdef
  have hSf : S.Finite := (hP.extremePoints_finite).subset inter_subset_left
  have hSneg : ∀ v ∈ S, -v ∈ S := fun v hv ↦ hc.neg_mem_extremePoints_inter hv
  -- `S` is nonempty, since `U ≠ ⊥` in all three cases
  have hSne : S.Nonempty := by
    refine nonempty_iff_ne_empty.2 fun he ↦ ?_
    have hU0 : finrank ℝ U = 0 := by rw [hUdef, he, Submodule.span_empty, finrank_bot]
    have hH0 : finrank ℝ H = 0 := by
      rcases hc.hyperplane_miss_cases hP hfull h5 hH hM with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · rw [← hUdef] at h; rw [← h]; exact hU0
      · rw [← hUdef] at h; omega
      · rw [← hUdef] at h; rw [← h]; exact hU0
    have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
    obtain ⟨p, hp⟩ : (extremePoints ℝ P \ (H : Set E)).Nonempty := by
      refine nonempty_iff_ne_empty.2 fun hM' ↦ hH.1 ?_
      have htop := hP.span_extremePoints_inter_sup_span_diff hfull H
      rw [← hSdef, he, hM', Submodule.span_empty, sup_bot_eq] at htop
      exact eq_top_iff.2 (htop ▸ bot_le)
    have := Submodule.finrank_add_eq_of_isCompl
      (Submodule.isCompl_span_singleton_of_isCoatom_of_notMem hH hp.2)
    have hp0 : p ≠ 0 := fun h ↦ hp.2 (h ▸ H.zero_mem)
    rw [finrank_span_singleton hp0, h5, hH0] at this
    omega
  have hQneg : ∀ x ∈ Q, -x ∈ Q := by
    have : -S = S := Subset.antisymm (fun v hv ↦ by simpa using hSneg _ hv)
      fun v hv ↦ by simpa using hSneg _ hv
    intro x hx
    rw [hQdef, ← this, convexHull_neg]
    simpa using hx
  have hcQ : CentralAt 0 Q := centralAt_zero_of_forall_neg_mem hQneg
  have hQne : Q.Nonempty := hSne.mono (subset_convexHull ℝ S)
  have hQ0 : (0 : E) ∈ Q := hcQ.center_mem (convex_convexHull ℝ S) hQne
  have hcore : ∀ x ∈ U, ∃ t : ℝ, 0 < t ∧ t • x ∈ Q := fun x hx ↦
    core_of_mem_span (convex_convexHull ℝ S) hQneg hQ0 (subset_convexHull ℝ S) hx
  have hQU : Q ⊆ (U : Set E) := convexHull_min Submodule.subset_span U.convex
  have hQP : Q ⊆ P := convexHull_min (fun v hv ↦ hv.1.1)  hP.convex
  refine ⟨⟨hSf.toFinset, by simp [hQdef]⟩, hQne, hcQ, ?_, vectorSpan_eq_of_core hQU hcore, hcore, ?_⟩
  · refine Subset.antisymm extremePoints_convexHull_subset fun v hv ↦ ?_
    exact inter_extremePoints_subset_extremePoints_of_subset hQP
      ⟨subset_convexHull ℝ S hv, hv.1⟩
  · rw [hQdef, convexHull_convexHull_union_left, Set.inter_union_sdiff,
      hP.convexHull_extremePoints]

end Cases

/-! ### Clauses (b) and (c): the bipyramid and the double bipyramid -/

section Bipyramid

variable {P : Set E} {H : Submodule ℝ E}

/-- **Lemma `lem:hyp-bipyramid` (b), the bipyramid.** In case (i), where `H` misses exactly one
antipodal vertex pair `{p, -p}`, `E = H ⊕ ℝ p` and `P = conv (Q ∪ [-p, p])` is the free sum of the
equatorial hull `Q ⊆ H` and the centred segment `[-p, p] ⊆ ℝ p`. Hence `s(P) = 3 s(Q)`,
`243 ≤ s(P)`, and if `s(P) = 243` then `Q` is Hanner in `H` and `P` is Hanner. -/
theorem CentralAt.faceCount_eq_three_mul_of_ncard_eq_two (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hM : (extremePoints ℝ P \ (H : Set E)).ncard = 2) :
    faceCount P = 3 * faceCount (convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
      243 ≤ faceCount P ∧
      (faceCount P = 243 →
        HannerIn H (convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧ Hanner P) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨hQ, -, -, -, -, -, hPQM⟩ :=
    hc.convexHull_extremePoints_inter_spec hP hfull h5 hH (by omega)
  set Q := convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) with hQdef
  set M := extremePoints ℝ P \ (H : Set E) with hMdef
  have hMf : M.Finite := (hP.extremePoints_finite).subset sdiff_subset
  have hM0 : (0 : E) ∉ M := fun h ↦ h.2 H.zero_mem
  obtain ⟨p, hpM, hcase⟩ := exists_eq_pair_or_eq_two_pairs hMf
    (fun v hv ↦ hc.neg_mem_extremePoints_diff hv) hM0
    (Set.nonempty_of_ncard_ne_zero (by omega)) (by omega)
  have hMeq : M = {p, -p} := by
    rcases hcase with ⟨h, -⟩ | ⟨-, -, -, h⟩
    · exact h
    · omega
  have hp0 : p ≠ 0 := fun h ↦ hM0 (h ▸ hpM)
  -- `E = H ⊕ ℝ p`
  have hHp := Submodule.isCompl_span_singleton_of_isCoatom_of_notMem hH hpM.2
  have hH4 : finrank ℝ H = 4 := by
    have := Submodule.finrank_add_eq_of_isCompl hHp
    rw [finrank_span_singleton hp0, h5] at this
    omega
  have hHbot : H ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hH4; omega
  have hpbot : (ℝ ∙ p) ≠ ⊥ := by simpa using hp0
  -- the two factors
  have hQH : Q ⊆ (H : Set E) := convexHull_min inter_subset_right H.convex
  have hB : PolytopeSet (segment ℝ (-p) p) :=
    ⟨(Set.toFinite {-p, p}).toFinset, by simp [convexHull_pair]⟩
  have hBp : segment ℝ (-p) p ⊆ ((ℝ ∙ p : Submodule ℝ E) : Set E) :=
    (Submodule.convex _).segment_subset
      (Submodule.neg_mem _ (Submodule.mem_span_singleton_self _))
      (Submodule.mem_span_singleton_self _)
  have hB3 : faceCount (segment ℝ (-p) p) = 3 := by
    rw [(HannerIn.interval hp0).faceCount_eq, finrank_span_singleton hp0, pow_one]
  have hPQB : P = convexHull ℝ (Q ∪ segment ℝ (-p) p) := by
    rw [← convexHull_pair, convexHull_convexHull_union_right, Set.pair_comm, ← hMeq]
    exact hPQM
  obtain ⟨-, hmul, h243⟩ :=
    hc.factor_of_isCompl hP hfull h5 hHp hHbot hpbot hQ hB hQH hBp (Or.inr hPQB)
  refine ⟨by rw [hmul, hB3, mul_comm], h243, fun heq ↦ ?_⟩
  obtain ⟨hQH', -, hPH⟩ :=
    hc.hanner_of_factor_of_isCompl hP hfull h5 hHp hHbot hpbot hQ hB hQH hBp (Or.inr hPQB) heq
  exact ⟨hQH', hPH⟩

/-- **Lemma `lem:hyp-bipyramid` (c), the double bipyramid.** In case (ii), where `H` misses exactly
two antipodal vertex pairs `{p, -p}`, `{p', -p'}` and `dim U = 3`, the plane
`W = ℝ p ⊔ ℝ p'` is two-dimensional and complementary to `U`, the parallelogram
`D = conv {±p, ±p'}` is a Hanner polytope spanning `W` with `s(D) = 9`, and `P = conv (Q ∪ D)` is
the free sum of `Q ⊆ U` and `D ⊆ W`. Hence `s(P) = 9 s(Q)`, `243 ≤ s(P)`, and if `s(P) = 243` then
`Q` is Hanner in `U` and `P` is Hanner. -/
theorem CentralAt.faceCount_eq_nine_mul_of_finrank_eq_three (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hM : (extremePoints ℝ P \ (H : Set E)).ncard = 4)
    (hU : finrank ℝ (Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E))) = 3) :
    faceCount P = 9 * faceCount (convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
      243 ≤ faceCount P ∧
      (faceCount P = 243 →
        HannerIn (Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)))
          (convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧ Hanner P) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨hQ, -, -, -, -, -, hPQM⟩ :=
    hc.convexHull_extremePoints_inter_spec hP hfull h5 hH hM.le
  have htop := hP.span_extremePoints_inter_sup_span_diff hfull H
  set U := Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) with hUdef
  set Q := convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) with hQdef
  set M := extremePoints ℝ P \ (H : Set E) with hMdef
  have hMf : M.Finite := (hP.extremePoints_finite).subset sdiff_subset
  have hM0 : (0 : E) ∉ M := fun h ↦ h.2 H.zero_mem
  obtain ⟨p, hpM, hcase⟩ := exists_eq_pair_or_eq_two_pairs hMf
    (fun v hv ↦ hc.neg_mem_extremePoints_diff hv) hM0
    (Set.nonempty_of_ncard_ne_zero (by omega)) hM.le
  obtain ⟨p', hp'M, hMeq⟩ : ∃ p' ∈ M, M = {p, -p, p', -p'} := by
    rcases hcase with ⟨-, h⟩ | ⟨p', hp'M, h, -⟩
    · omega
    · exact ⟨p', hp'M, h⟩
  have hp0 : p ≠ 0 := fun h ↦ hM0 (h ▸ hpM)
  have hp'0 : p' ≠ 0 := fun h ↦ hM0 (h ▸ hp'M)
  -- the plane `W` of the missed pairs is complementary to `U`
  set W : Submodule ℝ E := (ℝ ∙ p) ⊔ (ℝ ∙ p') with hWdef
  have hMW : (M : Set E) ⊆ (W : Set E) := by
    rw [hMeq]
    rintro _ (rfl | rfl | rfl | rfl)
    · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_left (Submodule.neg_mem _ (Submodule.mem_span_singleton_self _))
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_right (Submodule.neg_mem _ (Submodule.mem_span_singleton_self _))
  have hUW : U ⊔ W = ⊤ :=
    eq_top_iff.2 (htop ▸ sup_le_sup_left (Submodule.span_le.2 hMW) U)
  have hW2 := Submodule.finrank_add_le_finrank_add_finrank (ℝ ∙ p) (ℝ ∙ p')
  rw [finrank_span_singleton hp0, finrank_span_singleton hp'0, ← hWdef] at hW2
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hUW, finrank_top, h5, hU] at h1
  have hWeq : finrank ℝ W = 2 := by omega
  have hinf : U ⊓ W = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  have hUWc : IsCompl U W := ⟨disjoint_iff.2 hinf, codisjoint_iff.2 hUW⟩
  have hUbot : U ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hU; omega
  have hWbot : W ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hWeq; omega
  -- the parallelogram `D`
  have hpp' : Disjoint (ℝ ∙ p) (ℝ ∙ p') := by
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ p) (ℝ ∙ p')
    rw [← hWdef, hWeq, finrank_span_singleton hp0, finrank_span_singleton hp'0] at h2
    exact disjoint_iff.2 (Submodule.finrank_eq_zero.1 (by omega))
  have hD : HannerIn W (convexHull ℝ (segment ℝ (-p) p ∪ segment ℝ (-p') p')) :=
    HannerIn.freeSum (.interval hp0) (.interval hp'0) hpp'
  have hDeq : convexHull ℝ (segment ℝ (-p) p ∪ segment ℝ (-p') p') = convexHull ℝ M := by
    rw [← convexHull_pair, ← convexHull_pair, convexHull_convexHull_union_left,
      convexHull_convexHull_union_right, hMeq]
    congr 1
    ext v
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  rw [hDeq] at hD
  have hD9 : faceCount (convexHull ℝ M) = 9 := by rw [hD.faceCount_eq, hWeq]; norm_num
  have hDpoly : PolytopeSet (convexHull ℝ M) := ⟨hMf.toFinset, by simp⟩
  have hDW : convexHull ℝ M ⊆ (W : Set E) := convexHull_min hMW W.convex
  have hQU : Q ⊆ (U : Set E) := convexHull_min Submodule.subset_span U.convex
  have hPQD : P = convexHull ℝ (Q ∪ convexHull ℝ M) := by
    rw [convexHull_convexHull_union_right]
    exact hPQM
  obtain ⟨-, hmul, h243⟩ :=
    hc.factor_of_isCompl hP hfull h5 hUWc hUbot hWbot hQ hDpoly hQU hDW (Or.inr hPQD)
  refine ⟨by rw [hmul, hD9, mul_comm], h243, fun heq ↦ ?_⟩
  obtain ⟨hQU', -, hPH⟩ := hc.hanner_of_factor_of_isCompl hP hfull h5 hUWc hUbot hWbot hQ
    hDpoly hQU hDW (Or.inr hPQD) heq
  exact ⟨hQU', hPH⟩

/-- **Lemma `lem:hyp-bipyramid`, last sentence.** If `P` is not a Hanner polytope, `s(P) ≤ 243`,
and the hyperplane `H` misses at most two antipodal vertex pairs of `P`, then case (iii) holds:
`H` misses exactly two pairs and the vertices of `P` on `H` span `H`. In cases (i) and (ii),
clauses (b) and (c) give `s(P) ≥ 243`, hence `s(P) = 243`, hence `P` Hanner. -/
theorem CentralAt.ncard_eq_four_and_span_eq_of_not_hanner (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    (hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4) :
    (extremePoints ℝ P \ (H : Set E)).ncard = 4 ∧
      Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H := by
  rcases hc.hyperplane_miss_cases hP hfull h5 hH hM with ⟨h2, -⟩ | ⟨h4, h3⟩ | h
  · obtain ⟨-, hge, heq⟩ := hc.faceCount_eq_three_mul_of_ncard_eq_two hP hfull h5 hH h2
    exact absurd (heq (le_antisymm h243 hge)).2 hnH
  · obtain ⟨-, hge, heq⟩ := hc.faceCount_eq_nine_mul_of_finrank_eq_three hP hfull h5 hH h4 h3
    exact absurd (heq (le_antisymm h243 hge)).2 hnH
  · exact h

end Bipyramid

end KalaiD5
