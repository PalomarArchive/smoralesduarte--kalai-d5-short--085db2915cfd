module

public import KalaiD5.Short.SmallFourteen
public import KalaiD5.Geometry.HyperplaneSection.FacetBound
public import KalaiD5.Rigidity.DehnCount
public import KalaiD5.LocalGeometry.SquareRemainder

@[expose] public section

/-!
# Sixteen vertices: the faces

Blueprint node `lem:small-sixteen`, clauses (a)–(c); manuscript `kalai_d5_reduced.tex` L215–L217.

Standing hypotheses (H): `E` is a real vector space with `finrank ℝ E = 5`, `P ⊆ E` is a
full-dimensional polytope centred at `0`, not Hanner, with `s(P) ≤ 243`; moreover `P` has
`16` vertices.

* `CentralAt.face_bounds_of_ncard_eq_sixteen` (a): ridges have at most `5` vertices, two-faces
  have `3` or `4` vertices, facets have at most `8` vertices;
* `CentralAt.ncard_inter_le_one_of_ncard_eq_sixteen` (b): two distinct quadrilateral two-faces
  of a facet share at most one vertex;
* `CentralAt.twoFaceExcess_facet_le_two_of_ncard_eq_sixteen` (c): `D(F) ≤ 2` for every facet.

For (b), two common vertices `p ≠ q` would put the six vertices of `Q₁ ∪ Q₂` and their negatives
(twelve vertices of `P`) in the linear hyperplane `span Q₁ ⊔ span Q₂ ≤ H`, against
`CentralAt.six_le_ncard_extremePoints_diff_of_not_hanner`. For (c), every term of `D(F)` is `0` or
`1`, so `D(F)` counts the quadrilaterals of `F`; three of them would give at least
`12 − 3 = 9` vertices of `F`. No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- A face of `P` whose rank differs from that of the top face is a proper face. -/
private theorem coe_ne_of_rank_ne (hP : PolytopeSet P) (hne : P.Nonempty) {F : Face P}
    (hF : F.rank ≠ finrank ℝ (vectorSpan ℝ P) + 1) : (F : Set E) ≠ P := fun h ↦ by
  have htop := Face.rank_mk_self hP hne
  have hrk : F.rank = (⟨P, IsFaceOf.self hP.convex⟩ : Face P).rank := by
    rcases F with ⟨c, hcF⟩
    change c = P at h
    subst h
    rfl
  exact hF (hrk.trans htop)

/-- **Lemma `lem:small-sixteen` (a).** Under (H) with `16` vertices: every ridge has at most five
vertices, every two-face has three or four vertices, and every facet has at most eight vertices. -/
theorem CentralAt.face_bounds_of_ncard_eq_sixteen [FiniteDimensional ℝ E] (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 16) :
    (∀ R : Face P, R.rank = 4 → (extremePoints ℝ (R : Set E)).ncard ≤ 5) ∧
      (∀ C : Face P, C.rank = 3 →
        3 ≤ (extremePoints ℝ (C : Set E)).ncard ∧ (extremePoints ℝ (C : Set E)).ncard ≤ 4) ∧
      (∀ F : Face P, F.rank = 5 → (extremePoints ℝ (F : Set E)).ncard ≤ 8) := by
  have hdimP := hfull.finrank_vectorSpan_eq_five h5
  have hR : ∀ R : Face P, R.rank = 4 → (extremePoints ℝ (R : Set E)).ncard ≤ 5 := by
    intro R hR
    have := (hc.two_mul_ncard_extremePoints_add_six_le_of_rank_eq_four hP hfull h5 hnH h243
      hR).2.2
    omega
  refine ⟨hR, fun C hC ↦ ⟨hP.three_le_ncard_extremePoints_twoFace C hC, ?_⟩, fun F hF ↦ ?_⟩
  · obtain ⟨R, hR4, -, hlt⟩ := hP.exists_ridge_gt_of_rank_eq_three hdimP hC
    have := hR R hR4
    omega
  · have hFP : (F : Set E) ≠ P := coe_ne_of_rank_ne hP hfull.nonempty (by omega)
    have hFf : IsFaceOf (F : Set E) P := F.isFaceOf
    have := hc.two_mul_ncard_extremePoints_le_of_isFaceOf hP hFf hFP
    omega

/-- **Lemma `lem:small-sixteen` (b).** Under (H) with `16` vertices, two distinct quadrilateral
two-faces `Q₁, Q₂` of a facet `F` share at most one vertex. -/
theorem CentralAt.ncard_inter_le_one_of_ncard_eq_sixteen [FiniteDimensional ℝ E]
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 16)
    {F Q₁ Q₂ : Face P} (hF : F.rank = 5) (h₁ : Q₁.rank = 3) (h₂ : Q₂.rank = 3) (h₁F : Q₁ ≤ F)
    (h₂F : Q₂ ≤ F) (h₁4 : (extremePoints ℝ (Q₁ : Set E)).ncard = 4)
    (h₂4 : (extremePoints ℝ (Q₂ : Set E)).ncard = 4) (hne : Q₁ ≠ Q₂) :
    (extremePoints ℝ (Q₁ : Set E) ∩ extremePoints ℝ (Q₂ : Set E)).ncard ≤ 1 := by
  set V₁ := extremePoints ℝ (Q₁ : Set E) with hV₁
  set V₂ := extremePoints ℝ (Q₂ : Set E) with hV₂
  have hdimP := hfull.finrank_vectorSpan_eq_five h5
  have hfin₁ : V₁.Finite := (Q₁.isFaceOf.polytopeSet hP).extremePoints_finite
  have hfin₂ : V₂.Finite := (Q₂.isFaceOf.polytopeSet hP).extremePoints_finite
  have hfinP : (extremePoints ℝ P).Finite := hP.extremePoints_finite
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp, q, hq, hpq⟩ := (Set.one_lt_ncard (hfin₁.inter_of_left V₂)).1 hlt
  -- vertices of `Qᵢ` are vertices of `P` lying in `Qᵢ`
  have hV₁P : V₁ = (Q₁ : Set E) ∩ extremePoints ℝ P := Q₁.isFaceOf.extremePoints_eq
  have hV₂P : V₂ = (Q₂ : Set E) ∩ extremePoints ℝ P := Q₂.isFaceOf.extremePoints_eq
  -- no third common vertex
  have hinter : V₁ ∩ V₂ ⊆ {p, q} := by
    intro r ⟨hr₁, hr₂⟩
    by_contra hr
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hr
    rw [hV₁P] at hp hr₁
    rw [hV₂P] at hq hr₂
    have hp₂ : p ∈ V₂ := hp.2
    have hq₁ : q ∈ V₁ := hq.1
    rw [hV₂P] at hp₂
    rw [hV₁P] at hq₁
    exact hne (Face.eq_of_three_vertices_mem hP h₁ h₂ hp.1.2 hq₁.2 hr₁.2 hpq (Ne.symm hr.1)
      (Ne.symm hr.2) hp.1.1 hq₁.1 hr₁.1 hp₂.1 hq.2.1 hr₂.1)
  have hinter2 : (V₁ ∩ V₂).ncard ≤ 2 :=
    (Set.ncard_le_ncard hinter (Set.toFinite _)).trans
      ((Set.ncard_insert_le p {q}).trans (by rw [Set.ncard_singleton]))
  have hU6 : 6 ≤ (V₁ ∪ V₂).ncard := by
    have := Set.ncard_union_add_ncard_inter V₁ V₂ hfin₁ hfin₂
    omega
  set U := V₁ ∪ V₂ with hU
  have hUfin : U.Finite := hfin₁.union hfin₂
  -- `U` consists of vertices of `P` in `F`
  have hUP : U ⊆ extremePoints ℝ P := by
    rintro x (hx | hx)
    · rw [hV₁P] at hx; exact hx.2
    · rw [hV₂P] at hx; exact hx.2
  have hUF : U ⊆ (F : Set E) := by
    have h₁F' : (Q₁ : Set E) ⊆ F := h₁F
    have h₂F' : (Q₂ : Set E) ⊆ F := h₂F
    rintro x (hx | hx)
    · rw [hV₁P] at hx; exact h₁F' hx.1
    · rw [hV₂P] at hx; exact h₂F' hx.1
  have hFP : (F : Set E) ≠ P := coe_ne_of_rank_ne hP hfull.nonempty (by omega)
  have hFne : (F : Set E).Nonempty := F.nonempty_of_rank_eq_add_one (k := 4) hF
  -- dimensions of the spans
  have hQ₁P : (Q₁ : Set E) ≠ P := coe_ne_of_rank_ne hP hfull.nonempty (by omega)
  have hQ₂P : (Q₂ : Set E) ≠ P := coe_ne_of_rank_ne hP hfull.nonempty (by omega)
  have hQ₁f : IsFaceOf (Q₁ : Set E) P := Q₁.isFaceOf
  have hQ₂f : IsFaceOf (Q₂ : Set E) P := Q₂.isFaceOf
  have hFf : IsFaceOf (F : Set E) P := F.isFaceOf
  have hS₁ : finrank ℝ (Submodule.span ℝ (Q₁ : Set E)) = 3 := by
    rw [hc.finrank_span_eq_finrank_vectorSpan_add_one hP hfull hQ₁f
      (Q₁.nonempty_of_rank_eq_add_one (k := 2) h₁) hQ₁P,
      Q₁.finrank_vectorSpan_of_rank_eq_add_one (k := 2) h₁]
  have hS₂ : finrank ℝ (Submodule.span ℝ (Q₂ : Set E)) = 3 := by
    rw [hc.finrank_span_eq_finrank_vectorSpan_add_one hP hfull hQ₂f
      (Q₂.nonempty_of_rank_eq_add_one (k := 2) h₂) hQ₂P,
      Q₂.finrank_vectorSpan_of_rank_eq_add_one (k := 2) h₂]
  -- `p, q` are linearly independent
  obtain ⟨φ, -, hφ⟩ := hc.exists_dual_eq_one hP hfull hFf hFne hFP
  have hpF : p ∈ (F : Set E) := hUF (Or.inl hp.1)
  have hqF : q ∈ (F : Set E) := hUF (Or.inl hq.1)
  have hφp : φ p = 1 := by rw [hφ] at hpF; exact hpF.2
  have hφq : φ q = 1 := by rw [hφ] at hqF; exact hqF.2
  have hli : LinearIndependent ℝ ![p, q] := by
    refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
    have h1 : s + t = 0 := by
      have := congrArg φ hst
      simpa [hφp, hφq] using this
    have ht : t = -s := by linarith
    subst ht
    have h2 : s • (p - q) = 0 := by rw [smul_sub]; simpa [neg_smul, ← sub_eq_add_neg] using hst
    rcases smul_eq_zero.1 h2 with hs | hs
    · exact ⟨hs, by simp [hs]⟩
    · exact absurd (sub_eq_zero.1 hs) hpq
  have hpair : finrank ℝ (Submodule.span ℝ (Set.range ![p, q])) = 2 := by
    rw [finrank_span_eq_card hli]; simp
  have hpairle : Submodule.span ℝ (Set.range ![p, q]) ≤
      Submodule.span ℝ (Q₁ : Set E) ⊓ Submodule.span ℝ (Q₂ : Set E) := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    fin_cases i
    · rw [hV₁P] at hp; rw [hV₂P] at hq
      have hp₂ : p ∈ V₂ := hp.2
      rw [hV₂P] at hp₂
      exact ⟨Submodule.subset_span hp.1.1, Submodule.subset_span hp₂.1⟩
    · rw [hV₂P] at hq
      have hq₁ : q ∈ V₁ := hq.1
      rw [hV₁P] at hq₁
      exact ⟨Submodule.subset_span hq₁.1, Submodule.subset_span hq.2.1⟩
  have hinf := Submodule.finrank_mono hpairle
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ (Q₁ : Set E))
    (Submodule.span ℝ (Q₂ : Set E))
  set S := Submodule.span ℝ (Q₁ : Set E) ⊔ Submodule.span ℝ (Q₂ : Set E) with hSdef
  have hS4 : finrank ℝ S ≤ 4 := by omega
  have hStop : S ≠ ⊤ := fun h ↦ by
    rw [h, finrank_top, h5] at hS4
    omega
  obtain ⟨H, hH, hSH⟩ := (eq_top_or_exists_le_coatom S).resolve_left hStop
  -- `U` lies in `H`
  have hUH : U ⊆ (H : Set E) := by
    rintro x (hx | hx)
    · rw [hV₁P] at hx
      exact hSH (Submodule.mem_sup_left (Submodule.subset_span hx.1))
    · rw [hV₂P] at hx
      exact hSH (Submodule.mem_sup_right (Submodule.subset_span hx.1))
  -- `U ∪ -U` is a set of `2 |U|` vertices of `P` in `H`
  have hdisj : Disjoint U (-U) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hc.neg_notMem_of_mem hFf hFP (hUF hx) (hUF hx')
  have hnegP : -U ⊆ extremePoints ℝ P := by
    intro x hx
    rw [← hc.neg_extremePoints]
    exact hUP hx
  have hnegH : -U ⊆ (H : Set E) := by
    intro x hx
    have := H.neg_mem (hUH hx)
    simpa using this
  have h1 : (U ∪ -U).ncard = U.ncard + (-U).ncard :=
    Set.ncard_union_eq hdisj hUfin (by simpa using hUfin.neg)
  have h2 : (-U).ncard = U.ncard := by
    rw [← Set.image_neg_eq_neg]
    exact Set.ncard_image_of_injective U neg_injective
  have h3 : (U ∪ -U).ncard ≤ (extremePoints ℝ P ∩ (H : Set E)).ncard :=
    Set.ncard_le_ncard (Set.union_subset (Set.subset_inter hUP hUH)
      (Set.subset_inter hnegP hnegH)) (hfinP.inter_of_left _)
  have h4 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (extremePoints ℝ P) (H : Set E) hfinP
  have h6 := hc.six_le_ncard_extremePoints_diff_of_not_hanner hP hfull h5 hnH h243 hH
  generalize (extremePoints ℝ P ∩ (H : Set E)).ncard = a at h3 h4
  generalize (extremePoints ℝ P \ (H : Set E)).ncard = b at h4 h6
  generalize (extremePoints ℝ P).ncard = c at h4 hv
  generalize (U ∪ -U).ncard = u at h1 h3
  generalize (-U).ncard = n at h1 h2
  generalize U.ncard = m at h1 h2 hU6
  omega

/-- **Lemma `lem:small-sixteen` (c).** Under (H) with `16` vertices, every facet `F` has
`D(F) ≤ 2`: by (a) `D(F)` is the number of quadrilateral two-faces of `F`, and by (b) three of
them would have at least nine vertices in `F`. -/
theorem CentralAt.twoFaceExcess_facet_le_two_of_ncard_eq_sixteen [FiniteDimensional ℝ E]
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 16) :
    ∀ F : Face P, F.rank = 5 → twoFaceExcess (F : Set E) ≤ 2 := by
  intro F hF
  obtain ⟨-, hC, hFa⟩ := hc.face_bounds_of_ncard_eq_sixteen hP hfull h5 hnH h243 hv
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have := hFpoly.finite_face
  -- no two-face of `F` has five or more vertices
  have hpoly : polygonExcess (F : Set E) = 0 := by
    rw [polygonExcess]
    have : IsEmpty {C : Face (F : Set E) //
        C.rank = 3 ∧ 5 ≤ (extremePoints ℝ (C : Set E)).ncard} := by
      refine ⟨fun ⟨C, hC3, hC5⟩ ↦ ?_⟩
      have := (hC (F.ofFace C) hC3).2
      rw [Face.coe_ofFace] at this
      omega
    exact finsum_of_isEmpty _
  rw [PolytopeSet.twoFaceExcess_eq_squareCount_add_polygonExcess hFpoly, hpoly, add_zero, squareCount]
  -- at most two quadrilaterals
  have : Nat.card {C : Face (F : Set E) // C.rank = 3 ∧
      (extremePoints ℝ (C : Set E)).ncard = 4} ≤ 2 := by
    have := Fintype.ofFinite {C : Face (F : Set E) // C.rank = 3 ∧
      (extremePoints ℝ (C : Set E)).ncard = 4}
    rw [Nat.card_eq_fintype_card]
    by_contra hlt
    push Not at hlt
    obtain ⟨⟨A, hA3, hA4⟩, ⟨B, hB3, hB4⟩, ⟨C, hC3, hC4⟩, hAB, hAC, hBC⟩ :=
      Fintype.two_lt_card_iff.1 hlt
    have hinj : ∀ {X Y : Face (F : Set E)}, X ≠ Y → F.ofFace X ≠ F.ofFace Y := by
      intro X Y hXY h
      apply hXY
      have : ((F.ofFace X : Face P) : Set E) = F.ofFace Y := by rw [h]
      exact SetLike.coe_injective this
    have hle : ∀ X : Face (F : Set E), F.ofFace X ≤ F := fun X ↦
      (F.faceEquivLE X).2
    have hneAB : A ≠ B := fun h ↦ hAB (by subst h; rfl)
    have hneAC : A ≠ C := fun h ↦ hAC (by subst h; rfl)
    have hneBC : B ≠ C := fun h ↦ hBC (by subst h; rfl)
    have iAB := hc.ncard_inter_le_one_of_ncard_eq_sixteen hP hfull h5 hnH h243 hv hF hA3 hB3
      (hle A) (hle B) hA4 hB4 (hinj hneAB)
    have iAC := hc.ncard_inter_le_one_of_ncard_eq_sixteen hP hfull h5 hnH h243 hv hF hA3 hC3
      (hle A) (hle C) hA4 hC4 (hinj hneAC)
    have iBC := hc.ncard_inter_le_one_of_ncard_eq_sixteen hP hfull h5 hnH h243 hv hF hB3 hC3
      (hle B) (hle C) hB4 hC4 (hinj hneBC)
    simp only [Face.coe_ofFace] at iAB iAC iBC
    set a := extremePoints ℝ (A : Set E)
    set b := extremePoints ℝ (B : Set E)
    set c := extremePoints ℝ (C : Set E)
    have hfa : a.Finite := (A.isFaceOf.polytopeSet hFpoly).extremePoints_finite
    have hfb : b.Finite := (B.isFaceOf.polytopeSet hFpoly).extremePoints_finite
    have hfc : c.Finite := (C.isFaceOf.polytopeSet hFpoly).extremePoints_finite
    have hsub : a ∪ b ∪ c ⊆ extremePoints ℝ (F : Set E) := by
      refine Set.union_subset (Set.union_subset ?_ ?_) ?_
      · have hAf : IsFaceOf (A : Set E) (F : Set E) := A.isFaceOf
        exact hAf.extremePoints_eq.subset.trans Set.inter_subset_right
      · have hBf : IsFaceOf (B : Set E) (F : Set E) := B.isFaceOf
        exact hBf.extremePoints_eq.subset.trans Set.inter_subset_right
      · have hCf : IsFaceOf (C : Set E) (F : Set E) := C.isFaceOf
        exact hCf.extremePoints_eq.subset.trans Set.inter_subset_right
    have h8 := hFa F hF
    have k1 := Set.ncard_le_ncard hsub hFpoly.extremePoints_finite
    have k2 := Set.ncard_union_add_ncard_inter a b hfa hfb
    have k3 := Set.ncard_union_add_ncard_inter (a ∪ b) c (hfa.union hfb) hfc
    have k4 : ((a ∪ b) ∩ c).ncard ≤ (a ∩ c).ncard + (b ∩ c).ncard := by
      rw [Set.union_inter_distrib_right]
      exact Set.ncard_union_le _ _
    generalize (a ∪ b ∪ c).ncard = x at k1 k3
    generalize (extremePoints ℝ (F : Set E)).ncard = y at k1 h8
    generalize (a ∪ b).ncard = z at k2 k3
    generalize ((a ∪ b) ∩ c).ncard = w at k3 k4
    generalize (a ∩ c).ncard = u at k4 iAC
    generalize (b ∩ c).ncard = v at k4 iBC
    generalize (a ∩ b).ncard = t at k2 iAB
    generalize a.ncard = na at k2 hA4
    generalize b.ncard = nb at k2 hB4
    generalize c.ncard = nc at k3 hC4
    omega
  exact_mod_cast this

end KalaiD5
