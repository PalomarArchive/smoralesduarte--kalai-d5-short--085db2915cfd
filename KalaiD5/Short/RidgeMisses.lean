module

public import KalaiD5.Geometry.CentredFaceSpan
public import KalaiD5.Short.Hyperplane

@[expose] public section

/-!
# Ridges miss three pairs, and `f₀ ≥ 14`

Blueprint node `lem:ridge-misses`; manuscript `kalai_d5_reduced.tex` L203–L205.

Standing hypotheses (H) (blueprint chapter `smallcounts.tex`): `E` is a real vector space with
`finrank ℝ E = 5`, `P ⊆ E` is a full-dimensional polytope centred at `0`, not Hanner, with
`s(P) ≤ 243`. For a ridge `R` of `P` (a face of rank `4`, i.e. of dimension `3`):

* `CentralAt.isCoatom_span_and_six_le_of_rank_eq_four` (a): `span R` is a linear hyperplane and
  at least six vertices of `P` (three antipodal pairs) lie outside it;
* `CentralAt.two_mul_ncard_extremePoints_add_six_le_of_rank_eq_four` (b): the vertices of `R` are
  vertices of `P`, `R` contains no antipodal pair, and `2 f₀(R) + 6 ≤ f₀`;
* `CentralAt.fourteen_le_ncard_extremePoints_of_not_hanner` (c): `P` has a ridge and `f₀ ≥ 14`.

Part (a) is `CentralAt.six_le_ncard_extremePoints_diff_of_not_hanner` together with
`CentralAt.finrank_span_eq_finrank_vectorSpan_add_one`; (c) lifts a facet of a facet with
`Face.ofFace`. No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- A face of rank `4` of a full-dimensional polytope in a space of dimension `5` is a proper
nonempty face. -/
private theorem nonempty_and_ne_of_rank_eq_four (hP : PolytopeSet P) (hfull : FullDim P)
    (h5 : finrank ℝ E = 5) {R : Face P} (hR : R.rank = 4) :
    (R : Set E).Nonempty ∧ (R : Set E) ≠ P := by
  refine ⟨R.nonempty_of_rank_eq_add_one (k := 3) hR, fun h ↦ ?_⟩
  have htop := Face.rank_mk_self hP hfull.nonempty
  have hrk : R.rank = (⟨P, IsFaceOf.self hP.convex⟩ : Face P).rank := by
    rcases R with ⟨c, hcF⟩
    change c = P at h
    subst h
    rfl
  rw [hrk, htop, hfull.finrank_vectorSpan_eq_five h5] at hR
  omega

/-- **Lemma `lem:ridge-misses` (a).** For a ridge `R` (a face of rank `4`) of `P`, under (H), the
linear span `span R` is a hyperplane (a coatom of the submodule lattice) and at least six vertices
of `P` (three antipodal pairs) miss it. -/
theorem CentralAt.isCoatom_span_and_six_le_of_rank_eq_four [FiniteDimensional ℝ E] (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) {R : Face P} (hR : R.rank = 4) :
    IsCoatom (Submodule.span ℝ (R : Set E)) ∧
      6 ≤ (extremePoints ℝ P \ (Submodule.span ℝ (R : Set E) : Set E)).ncard := by
  obtain ⟨hne, hRP⟩ := nonempty_and_ne_of_rank_eq_four hP hfull h5 hR
  have hdim := R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR
  have hspan : finrank ℝ (Submodule.span ℝ (R : Set E)) =
      finrank ℝ (vectorSpan ℝ (R : Set E)) + 1 :=
    CentralAt.finrank_span_eq_finrank_vectorSpan_add_one hP hfull hc R.isFaceOf hne hRP
  rw [hdim] at hspan
  have hcoatom : IsCoatom (Submodule.span ℝ (R : Set E)) := by
    refine ⟨fun h ↦ ?_, fun N hN ↦ ?_⟩
    · have : finrank ℝ (Submodule.span ℝ (R : Set E)) = finrank ℝ (⊤ : Submodule ℝ E) := by
        rw [h]
      rw [finrank_top] at this
      omega
    · have h1 := Submodule.finrank_lt_finrank_of_lt hN
      have h2 := Submodule.finrank_le N
      exact Submodule.eq_top_of_finrank_eq (by omega)
  exact ⟨hcoatom, CentralAt.six_le_ncard_extremePoints_diff_of_not_hanner hP hfull hc h5 hnH h243
    hcoatom⟩

/-- **Lemma `lem:ridge-misses` (b).** For a ridge `R` of `P` under (H): every vertex of `R` is a
vertex of `P`, `R` contains no pair `x, -x`, and `2 f₀(R) + 6 ≤ f₀`. -/
theorem CentralAt.two_mul_ncard_extremePoints_add_six_le_of_rank_eq_four [FiniteDimensional ℝ E]
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) {R : Face P} (hR : R.rank = 4) :
    extremePoints ℝ (R : Set E) ⊆ extremePoints ℝ P ∧ (∀ x ∈ (R : Set E), -x ∉ (R : Set E)) ∧
      2 * (extremePoints ℝ (R : Set E)).ncard + 6 ≤ (extremePoints ℝ P).ncard := by
  obtain ⟨-, hRP⟩ := nonempty_and_ne_of_rank_eq_four hP hfull h5 hR
  obtain ⟨-, h6⟩ :=
    CentralAt.isCoatom_span_and_six_le_of_rank_eq_four hP hfull hc h5 hnH h243 hR
  have hsub : extremePoints ℝ (R : Set E) ⊆ extremePoints ℝ P := by
    have h := R.isFaceOf.extremePoints_eq
    exact fun x hx ↦ (h.subset hx).2
  have hneg : ∀ x ∈ (R : Set E), -x ∉ (R : Set E) := fun x hx ↦
    CentralAt.neg_notMem_of_mem hc R.isFaceOf hRP hx
  refine ⟨hsub, hneg, ?_⟩
  set S := Submodule.span ℝ (R : Set E)
  set A := extremePoints ℝ (R : Set E) with hA
  have hAR : A ⊆ (R : Set E) := extremePoints_subset
  have hfinP : (extremePoints ℝ P).Finite := hP.extremePoints_finite
  have hAS : A ⊆ extremePoints ℝ P ∩ (S : Set E) := fun x hx ↦
    ⟨hsub hx, Submodule.subset_span (hAR hx)⟩
  have hBS : -A ⊆ extremePoints ℝ P ∩ (S : Set E) := by
    intro x hx
    have hx' : -x ∈ A := Set.mem_neg.1 hx
    refine ⟨?_, ?_⟩
    · rw [← CentralAt.neg_extremePoints hc]
      exact Set.mem_neg.2 (hsub hx')
    · simpa using S.neg_mem (Submodule.subset_span (hAR hx'))
  have hdisj : Disjoint A (-A) := by
    rw [Set.disjoint_left]
    intro x hx hxn
    have hx' : -x ∈ A := by simpa using hxn
    exact hneg x (hAR hx) (hAR hx')
  have hfinA : A.Finite := hfinP.subset hsub
  have hfinS : (extremePoints ℝ P ∩ (S : Set E)).Finite := hfinP.inter_of_left _
  have h1 : (A ∪ -A).ncard = A.ncard + (-A).ncard :=
    Set.ncard_union_eq hdisj hfinA (by simpa using hfinA.neg)
  have h2 : (-A).ncard = A.ncard := by
    rw [← Set.image_neg_eq_neg]
    exact Set.ncard_image_of_injective A neg_injective
  have h3 : (A ∪ -A).ncard ≤ (extremePoints ℝ P ∩ (S : Set E)).ncard :=
    Set.ncard_le_ncard (Set.union_subset hAS hBS) hfinS
  have h4 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (extremePoints ℝ P) (S : Set E) hfinP
  generalize (extremePoints ℝ P ∩ (S : Set E)).ncard = a at h3 h4
  generalize (extremePoints ℝ P \ (S : Set E)).ncard = b at h4 h6
  generalize (extremePoints ℝ P).ncard = c at h4 ⊢
  generalize (A ∪ -A).ncard = u at h1 h3
  generalize (-A).ncard = n at h1 h2
  generalize A.ncard = m at h1 h2 ⊢
  omega

/-- **Lemma `lem:ridge-misses` (c).** Under (H), `P` has a ridge (a face of rank `4`) and has at
least `14` vertices. -/
theorem CentralAt.fourteen_le_ncard_extremePoints_of_not_hanner [FiniteDimensional ℝ E]
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) :
    (∃ R : Face P, R.rank = 4) ∧ 14 ≤ (extremePoints ℝ P).ncard := by
  have hdimP := hfull.finrank_vectorSpan_eq_five h5
  -- a facet `F` of `P`
  obtain ⟨F, -, hF⟩ := Face.exists_le_rank_eq_finrank hP (⟨∅, IsFaceOf.empty⟩ : Face P)
    (fun h ↦ hfull.nonempty.ne_empty h.symm)
  rw [hdimP] at hF
  have hFne : (F : Set E).Nonempty := F.nonempty_of_rank_eq_add_one (k := 4) (by omega)
  have hFdim := F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) (by omega)
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  -- a facet `G` of `F`, a face of `P` of rank `4`
  obtain ⟨G, -, hG⟩ := Face.exists_le_rank_eq_finrank hFP
    (⟨∅, IsFaceOf.empty⟩ : Face (F : Set E)) (fun h ↦ hFne.ne_empty h.symm)
  rw [hFdim] at hG
  have hR : (F.ofFace G).rank = 4 := by rw [Face.rank_ofFace]; exact hG
  refine ⟨⟨F.ofFace G, hR⟩, ?_⟩
  have hGne : ((F.ofFace G : Face P) : Set E).Nonempty :=
    (F.ofFace G).nonempty_of_rank_eq_add_one (k := 3) hR
  have hdim3 := (F.ofFace G).finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR
  have hRP : PolytopeSet ((F.ofFace G : Face P) : Set E) := (F.ofFace G).isFaceOf.polytopeSet hP
  have h4 := hRP.finrank_vectorSpan_add_one_le_ncard hGne
  have hb := (CentralAt.two_mul_ncard_extremePoints_add_six_le_of_rank_eq_four hP hfull hc h5 hnH
    h243 hR).2.2
  rw [hdim3] at h4
  omega

end KalaiD5
