module

public import KalaiD5.Short.RidgeMisses

@[expose] public section

/-!
# Lateral ridge forms of a tetrahedral-prism facet at eighteen vertices

Blueprint node `lem:prism-forms`; manuscript `kalai_d5_reduced.tex` L226–L230.

Standing hypotheses (H) (blueprint chapter `smallcounts.tex`): `E` is a real vector space with
`finrank ℝ E = 5`, `P ⊆ E` is a full-dimensional polytope centred at `0`, not Hanner, with
`s(P) ≤ 243`. Setting (T): in addition `P` has eighteen vertices and `F` is a facet of `P`
(a face of rank `5`) whose face lattice is that of `Δ₃ × Δ₁`. We do not carry the `CombEquiv`
hypothesis, only its output from `PolytopeSet.exists_facetEquiv_of_combEquiv_simplexModel_prod`
(`p = 3`, `q = 1`): bijections `ρ` from `Fin 4 ⊕ Fin 2` onto the facets of `F` and `ω` from
`Fin 4 × Fin 2` onto the vertices of `F` with `ω (i, j) ∉ ρ k ↔ k = inl i ∨ k = inr j`. Put
`a_j = ω (j, 0)`, `b_j = ω (j, 1)` and `R_j = ρ (inl j)`.

* `CentralAt.extremePoints_eq_of_typeA_facet` (a): the sixteen points `±a_j, ±b_j` are distinct and
  there is a ninth pair `{c, -c}` outside `F` with `vert P = {±a_j, ±b_j} ∪ {±c}`;
* `CentralAt.exists_ridgeForm_of_typeA_facet` (b), (e): for each `j` a form `φ` with
  `ker φ = span R_j`, vanishing on the vertices `ω (i, s)`, `i ≠ j`, positive on `a_j` and `b_j`,
  and nonzero at `c`;
* `CentralAt.ker_pi_ridgeForms_of_typeA_facet` (c), (d): for forms `φ_j` with those properties the
  map `Φ = (φ_1, …, φ_4)` is onto `ℝ⁴`, its kernel is a line, and it is spanned by
  `β_j a_j - α_j b_j` for each `j`, with `a_j, b_j` linearly independent.

Part (b) is `CentralAt.isCoatom_span_and_six_le_of_rank_eq_four` for the ridge `R_j`
(`Face.ofFace`), the count of (a), and `CentralAt.inter_span_eq` for the common sign; (c), (d) are
rank–nullity. No new definitions.
-/

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- A face of rank `5` of a full-dimensional polytope in a space of dimension `5` is proper. -/
private theorem coe_ne_of_rank_eq_five (hP : PolytopeSet P) (hfull : FullDim P)
    (h5 : finrank ℝ E = 5) {F : Face P} (hF : F.rank = 5) : (F : Set E) ≠ P := by
  intro h
  have htop := Face.rank_mk_self hP hfull.nonempty
  have hrk : F.rank = (⟨P, IsFaceOf.self hP.convex⟩ : Face P).rank := by
    rcases F with ⟨c, hcF⟩
    change c = P at h
    subst h
    rfl
  rw [hrk, htop, hfull.finrank_vectorSpan_eq_five h5] at hF
  omega

/-- The vertices of a face are the vertices of `P` lying in the face. -/
private theorem mem_extremePoints_face_iff {F : Face P} {x : E} :
    x ∈ extremePoints ℝ (F : Set E) ↔ x ∈ (F : Set E) ∧ x ∈ extremePoints ℝ P := by
  have h := F.isFaceOf.extremePoints_eq
  exact ⟨fun hx ↦ h.subset hx, fun hx ↦ h.superset hx⟩

/-- The vertices of a proper face and their negatives are vertices of `P`, and are disjoint. -/
private theorem vertex_facts (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) {F : Face P} (hF : F.rank = 5) :
    extremePoints ℝ (F : Set E) ⊆ extremePoints ℝ P ∧
      -extremePoints ℝ (F : Set E) ⊆ extremePoints ℝ P ∧
      Disjoint (extremePoints ℝ (F : Set E)) (-extremePoints ℝ (F : Set E)) := by
  have hFP := coe_ne_of_rank_eq_five hP hfull h5 hF
  have hsub : extremePoints ℝ (F : Set E) ⊆ extremePoints ℝ P :=
    fun x hx ↦ (mem_extremePoints_face_iff.1 hx).2
  refine ⟨hsub, ?_, ?_⟩
  · intro x hx
    have h : x ∈ -extremePoints ℝ P := Set.mem_neg.2 (hsub (Set.mem_neg.1 hx))
    rwa [hc.neg_extremePoints] at h
  · rw [Set.disjoint_left]
    intro x hx hxn
    exact hc.neg_notMem_of_mem F.isFaceOf hFP (extremePoints_subset hx)
      (extremePoints_subset (Set.mem_neg.1 hxn))

/-- A bijection `Fin 4 × Fin 2 ≃ vert X` gives eight vertices. -/
private theorem ncard_extremePoints_of_equiv {X : Set E}
    (ω : Fin 4 × Fin 2 ≃ extremePoints ℝ X) : (extremePoints ℝ X).ncard = 8 := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr ω.symm]
  simp

/-- With eighteen vertices, `P ≠ {0}`. -/
private theorem ne_singleton_zero_of_ncard (hv : (extremePoints ℝ P).ncard = 18) : P ≠ {0} := by
  rintro rfl
  have h : extremePoints ℝ ({0} : Set E) ⊆ {0} := fun x hx ↦ hx.1
  have := Set.ncard_le_ncard h (Set.finite_singleton _)
  rw [Set.ncard_singleton] at this
  omega

/-- The set of vertices of `F` is the range of `ω`. -/
private theorem range_coe_equiv {X : Set E} (ω : Fin 4 × Fin 2 ≃ extremePoints ℝ X) :
    range (fun x ↦ (ω x : E)) = extremePoints ℝ X := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact (ω x).2
  · intro hy
    exact ⟨ω.symm ⟨y, hy⟩, by simp⟩

/-- The set of negatives of vertices of `F` is the range of `-ω`. -/
private theorem range_neg_coe_equiv {X : Set E} (ω : Fin 4 × Fin 2 ≃ extremePoints ℝ X) :
    range (fun x ↦ -(ω x : E)) = -extremePoints ℝ X := by
  ext y
  have h := range_coe_equiv ω
  rw [Set.mem_neg]
  constructor
  · rintro ⟨x, rfl⟩
    rw [neg_neg]
    exact (ω x).2
  · intro hy
    obtain ⟨x, hx⟩ : -y ∈ range (fun x ↦ (ω x : E)) := h.symm ▸ hy
    have hx' : (ω x : E) = -y := hx
    exact ⟨x, by show -(ω x : E) = y; rw [hx', neg_neg]⟩

/-- A vertex `c` of `P` with `c, -c ∉ F` completes the vertex set of `P`. -/
private theorem extremePoints_eq_aux [FiniteDimensional ℝ E] (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hv : (extremePoints ℝ P).ncard = 18) {F : Face P} (hF : F.rank = 5)
    (ω : Fin 4 × Fin 2 ≃ extremePoints ℝ (F : Set E)) {c : E} (hcP : c ∈ extremePoints ℝ P)
    (hcF : c ∉ (F : Set E)) (hcF' : -c ∉ (F : Set E)) :
    extremePoints ℝ P = range (fun x ↦ (ω x : E)) ∪ range (fun x ↦ -(ω x : E)) ∪ {c, -c} := by
  obtain ⟨hsub, hnsub, hdisj⟩ := vertex_facts hP hfull hc h5 hF
  rw [range_coe_equiv ω, range_neg_coe_equiv ω]
  set V := extremePoints ℝ (F : Set E) with hV
  have hfinP := hP.extremePoints_finite
  have hVfin : V.Finite := hfinP.subset hsub
  have hV8 : V.ncard = 8 := ncard_extremePoints_of_equiv ω
  have hnegV : (-V).ncard = 8 := by rw [Set.ncard_neg]; exact hV8
  have hcV : c ∉ V := fun h ↦ hcF (extremePoints_subset h)
  have hcV' : c ∉ -V := fun h ↦ hcF' (extremePoints_subset (Set.mem_neg.1 h))
  have hc'V : -c ∉ V := fun h ↦ hcF' (extremePoints_subset h)
  have hc'V' : -c ∉ -V := fun h ↦ hcF (by simpa using extremePoints_subset (Set.mem_neg.1 h))
  have hc0 : c ≠ 0 := fun h ↦
    hc.zero_notMem_extremePoints (ne_singleton_zero_of_ncard hv) (h ▸ hcP)
  have hcne : c ≠ -c := fun h ↦ hc0 (by
    have h2 : (2 : ℝ) • c = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
    simpa using h2)
  have hA : (V ∪ -V).ncard = 16 := by
    rw [Set.ncard_union_eq hdisj hVfin hVfin.neg, hV8, hnegV]
  have hcneg : -c ∈ extremePoints ℝ P := by
    have h : -c ∈ -extremePoints ℝ P := Set.mem_neg.2 (by simpa using hcP)
    rwa [hc.neg_extremePoints] at h
  have hdisj2 : Disjoint (V ∪ -V) {c, -c} := by
    rw [Set.disjoint_left]
    intro x hx hy
    rcases hy with rfl | hy
    · rcases hx with hx | hx
      · exact hcV hx
      · exact hcV' hx
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      rcases hx with hx | hx
      · exact hc'V hx
      · exact hc'V' hx
  have hT : (V ∪ -V ∪ {c, -c}).ncard = 18 := by
    rw [Set.ncard_union_eq hdisj2 (hVfin.union hVfin.neg) (Set.toFinite _), hA,
      Set.ncard_pair hcne]
  have hTsub : V ∪ -V ∪ {c, -c} ⊆ extremePoints ℝ P := by
    refine Set.union_subset (Set.union_subset hsub hnsub) ?_
    rintro x (rfl | hx)
    · exact hcP
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hcneg
  exact (Set.eq_of_subset_of_ncard_le hTsub (by rw [hT, hv]) hfinP).symm

/-- **Lemma `lem:prism-forms` (a).** Under (T), the sixteen points `±a_j, ±b_j` are distinct
(no vertex `ω x` of `F` is the negative of another), and there is a vertex `c` of `P` with
`c, -c ∉ F` such that `vert P = {±a_j, ±b_j} ∪ {c, -c}`. -/
theorem CentralAt.extremePoints_eq_of_typeA_facet [FiniteDimensional ℝ E] (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (_hnH : ¬ Hanner P)
    (_h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18) {F : Face P}
    (hF : F.rank = 5) (ρ : Fin 4 ⊕ Fin 2 ≃ {G : Face (F : Set E) // G.rank = 3 + 1})
    (ω : Fin 4 × Fin 2 ≃ extremePoints ℝ (F : Set E))
    (_hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j) :
    (∀ x y, (ω x : E) ≠ -(ω y : E)) ∧
      ∃ c ∈ extremePoints ℝ P, c ∉ (F : Set E) ∧ -c ∉ (F : Set E) ∧
        extremePoints ℝ P =
          range (fun x ↦ (ω x : E)) ∪ range (fun x ↦ -(ω x : E)) ∪ {c, -c} := by
  obtain ⟨hsub, hnsub, hdisj⟩ := vertex_facts hP hfull hc h5 hF
  refine ⟨fun x y h ↦ ?_, ?_⟩
  · refine Set.disjoint_left.1 hdisj (ω x).2 (Set.mem_neg.2 ?_)
    rw [h, neg_neg]
    exact (ω y).2
  have hfinP := hP.extremePoints_finite
  have hVfin : (extremePoints ℝ (F : Set E)).Finite := hfinP.subset hsub
  have hV8 : (extremePoints ℝ (F : Set E)).ncard = 8 := ncard_extremePoints_of_equiv ω
  have hnegV : (-extremePoints ℝ (F : Set E)).ncard = 8 := by rw [Set.ncard_neg]; exact hV8
  have hUV : extremePoints ℝ (F : Set E) ∪ -extremePoints ℝ (F : Set E) ⊆
      extremePoints ℝ P := Set.union_subset hsub hnsub
  have hUcard : (extremePoints ℝ (F : Set E) ∪ -extremePoints ℝ (F : Set E)).ncard = 16 := by
    rw [Set.ncard_union_eq hdisj hVfin hVfin.neg, hV8, hnegV]
  have hW : (extremePoints ℝ P \
      (extremePoints ℝ (F : Set E) ∪ -extremePoints ℝ (F : Set E))).ncard = 2 := by
    have h := Set.ncard_sdiff hUV (hVfin.union hVfin.neg)
    rw [h, hUcard, hv]
  obtain ⟨c, hcP, hcU⟩ : (extremePoints ℝ P \
      (extremePoints ℝ (F : Set E) ∪ -extremePoints ℝ (F : Set E))).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  have hcF : c ∉ (F : Set E) := fun h ↦ hcU (Or.inl (mem_extremePoints_face_iff.2 ⟨h, hcP⟩))
  have hcneg : -c ∈ extremePoints ℝ P := by
    have h : -c ∈ -extremePoints ℝ P := Set.mem_neg.2 (by simpa using hcP)
    rwa [hc.neg_extremePoints] at h
  have hcF' : -c ∉ (F : Set E) := fun h ↦
    hcU (Or.inr (Set.mem_neg.2 (mem_extremePoints_face_iff.2 ⟨h, hcneg⟩)))
  exact ⟨c, hcP, hcF, hcF', extremePoints_eq_aux hP hfull hc h5 hv hF ω hcP hcF hcF'⟩

omit [AddCommGroup E] [Module ℝ E] in
/-- A set of four points has at most four elements. -/
private theorem ncard_four_le (a b c d : E) : ({a, b, c, d} : Set E).ncard ≤ 4 := by
  have e1 := Set.ncard_insert_le a {b, c, d}
  have e2 := Set.ncard_insert_le b {c, d}
  have e3 := Set.ncard_insert_le c {d}
  have e4 : ({d} : Set E).ncard = 1 := Set.ncard_singleton d
  omega

/-- If a form `φ` vanishes at no point of `F` outside the face `R` of `F`, it has the same sign at
any two points `a, b` of `F` with `a ∉ R`: otherwise the point of the open segment `(a, b)` where
`φ` vanishes would lie in `R`, forcing `a ∈ R`. -/
private theorem mul_pos_of_notMem_face {F R : Set E} (hF : Convex ℝ F) (hR : IsExtreme ℝ F R)
    (φ : Module.Dual ℝ E) (hφ : ∀ x ∈ F, φ x = 0 → x ∈ R) {a b : E} (ha : a ∈ F) (hb : b ∈ F)
    (haR : a ∉ R) (hα : φ a ≠ 0) (hβ : φ b ≠ 0) : 0 < φ a * φ b := by
  by_contra hmul
  have hneg : φ a * φ b < 0 := lt_of_le_of_ne (not_lt.1 hmul) (mul_ne_zero hα hβ)
  have hd : φ b - φ a ≠ 0 := by
    intro h
    have h' : φ b = φ a := by linarith
    rw [h'] at hneg
    nlinarith [mul_self_nonneg (φ a)]
  have hsq : 0 < (φ b - φ a) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hd))
  have ht : 0 < φ b / (φ b - φ a) := by
    have h1 : 0 < φ b * (φ b - φ a) := by nlinarith [sq_nonneg (φ b)]
    have h2 : φ b / (φ b - φ a) = φ b * (φ b - φ a) / (φ b - φ a) ^ 2 := by
      field_simp
    rw [h2]; exact div_pos h1 hsq
  have hs : 0 < -φ a / (φ b - φ a) := by
    have h1 : 0 < -φ a * (φ b - φ a) := by nlinarith [sq_nonneg (φ a)]
    have h2 : -φ a / (φ b - φ a) = -φ a * (φ b - φ a) / (φ b - φ a) ^ 2 := by
      field_simp
    rw [h2]; exact div_pos h1 hsq
  have hts : φ b / (φ b - φ a) + -φ a / (φ b - φ a) = 1 := by
    field_simp; ring
  have hxF : (φ b / (φ b - φ a)) • a + (-φ a / (φ b - φ a)) • b ∈ F :=
    hF ha hb ht.le hs.le hts
  have hx0 : φ ((φ b / (φ b - φ a)) • a + (-φ a / (φ b - φ a)) • b) = 0 := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  exact haR (hR.left_mem_of_mem_openSegment ha hb (hφ _ hxF hx0) ⟨_, _, ht, hs, hts, rfl⟩)

/-- The form of `lem:prism-forms` (b) for a ridge `R` of the facet `F` containing the vertices
`ω (i, s)`, `i ≠ j`, and missing `ω (j, s)`. -/
private theorem exists_ridgeForm_aux [FiniteDimensional ℝ E] (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18) {F : Face P}
    (hF : F.rank = 5) (ω : Fin 4 × Fin 2 ≃ extremePoints ℝ (F : Set E)) {c : E}
    (hcP : c ∈ extremePoints ℝ P) (hcF : c ∉ (F : Set E)) (hcF' : -c ∉ (F : Set E))
    (R : Face (F : Set E)) (hRrk : R.rank = 4) (j : Fin 4)
    (hmem : ∀ i, i ≠ j → ∀ s, (ω (i, s) : E) ∈ (R : Set E))
    (hnot : ∀ s, (ω (j, s) : E) ∉ (R : Set E)) :
    ∃ φ : Module.Dual ℝ E, LinearMap.ker φ = Submodule.span ℝ (R : Set E) ∧
      (∀ i, i ≠ j → ∀ s, φ (ω (i, s)) = 0) ∧ 0 < φ (ω (j, 0)) ∧ 0 < φ (ω (j, 1)) ∧ φ c ≠ 0 := by
  have hFP := coe_ne_of_rank_eq_five hP hfull h5 hF
  have hFne : (F : Set E).Nonempty := F.nonempty_of_rank_eq_add_one (k := 4) (by omega)
  have hRne : (R : Set E).Nonempty := R.nonempty_of_rank_eq_add_one (k := 3) hRrk
  have hRP : (F.ofFace R).rank = 4 := by rw [Face.rank_ofFace]; exact hRrk
  obtain ⟨hcoatom, h6⟩ :=
    CentralAt.isCoatom_span_and_six_le_of_rank_eq_four hP hfull hc h5 hnH h243 hRP
  rw [Face.coe_ofFace] at hcoatom h6
  have hinter : (F : Set E) ∩ Submodule.span ℝ (R : Set E) = R :=
    CentralAt.inter_span_eq hP hfull hc F.isFaceOf hFne hFP R.isFaceOf hRne
  have hnotH : ∀ s, (ω (j, s) : E) ∉ Submodule.span ℝ (R : Set E) := fun s hs ↦
    hnot s (hinter.subset ⟨extremePoints_subset (ω (j, s)).2, hs⟩)
  have hext := extremePoints_eq_aux hP hfull hc h5 hv hF ω hcP hcF hcF'
  have hcH : c ∉ Submodule.span ℝ (R : Set E) := by
    intro hcH
    have hsub : extremePoints ℝ P \ (Submodule.span ℝ (R : Set E) : Set E) ⊆
        {(ω (j, 0) : E), -(ω (j, 0) : E), (ω (j, 1) : E), -(ω (j, 1) : E)} := by
      rintro x ⟨hxP, hxH⟩
      rw [hext] at hxP
      rcases hxP with (⟨⟨i, s⟩, rfl⟩ | ⟨⟨i, s⟩, rfl⟩) | hx
      · by_cases hi : i = j
        · subst hi
          fin_cases s <;> simp
        · exact absurd (Submodule.subset_span (hmem i hi s)) hxH
      · by_cases hi : i = j
        · subst hi
          fin_cases s <;> simp
        · exact absurd (Submodule.neg_mem _ (Submodule.subset_span (hmem i hi s))) hxH
      · rcases hx with rfl | hx
        · exact absurd hcH hxH
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          exact absurd (Submodule.neg_mem _ hcH) hxH
    have h4 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h4' := ncard_four_le (ω (j, 0) : E) (-(ω (j, 0) : E)) (ω (j, 1) : E) (-(ω (j, 1) : E))
    omega
  obtain ⟨f, hf0, hfmap⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top hcoatom.lt_top inferInstance
  have hle : Submodule.span ℝ (R : Set E) ≤ LinearMap.ker f := Submodule.map_le_iff_le_comap.1 hfmap.le
  have hker : LinearMap.ker f = Submodule.span ℝ (R : Set E) :=
    (hcoatom.le_iff.1 hle).resolve_left fun h ↦ hf0 (LinearMap.ker_eq_top.1 h)
  have hzero : ∀ x, x ∈ Submodule.span ℝ (R : Set E) → f x = 0 := fun x hx ↦
    LinearMap.mem_ker.1 (hker ▸ hx)
  have hne : ∀ x, x ∉ Submodule.span ℝ (R : Set E) → f x ≠ 0 := fun x hx h0 ↦
    hx (hker ▸ LinearMap.mem_ker.2 h0)
  have hfa := hne _ (hnotH 0)
  have hfb := hne _ (hnotH 1)
  have hfc := hne c hcH
  have hF0 : ∀ i, i ≠ j → ∀ s, f (ω (i, s)) = 0 := fun i hi s ↦
    hzero _ (Submodule.subset_span (hmem i hi s))
  have hmul := mul_pos_of_notMem_face F.isFaceOf.convex R.isFaceOf.isExtreme f
    (fun x hx h0 ↦ hinter.subset ⟨hx, hker ▸ LinearMap.mem_ker.2 h0⟩)
    (extremePoints_subset (ω (j, 0)).2) (extremePoints_subset (ω (j, 1)).2) (hnot 0) hfa hfb
  rcases lt_or_gt_of_ne hfa with ha | ha
  · have hb : f (ω (j, 1)) < 0 := by nlinarith
    refine ⟨-f, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hker]; ext x; simp
    · intro i hi s; simp [hF0 i hi s]
    · simpa using ha
    · simpa using hb
    · simpa using hfc
  · have hb : 0 < f (ω (j, 1)) := by nlinarith
    exact ⟨f, hker, hF0, ha, hb, hfc⟩

/-- **Lemma `lem:prism-forms` (b), (e).** Under (T), with a vertex `c` of `P` such that `c, -c ∉ F`
(as in (a)), for each `j` there is a linear form `φ` whose kernel is the linear span of the lateral
ridge `R_j = ρ (inl j)`, vanishing at the vertices `ω (i, s)`, `i ≠ j`, positive at `a_j = ω (j, 0)`
and `b_j = ω (j, 1)`, and nonzero at `c`. -/
theorem CentralAt.exists_ridgeForm_of_typeA_facet [FiniteDimensional ℝ E] (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18) {F : Face P}
    (hF : F.rank = 5) (ρ : Fin 4 ⊕ Fin 2 ≃ {G : Face (F : Set E) // G.rank = 3 + 1})
    (ω : Fin 4 × Fin 2 ≃ extremePoints ℝ (F : Set E))
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j)
    {c : E} (hcP : c ∈ extremePoints ℝ P) (hcF : c ∉ (F : Set E)) (hcF' : -c ∉ (F : Set E))
    (j : Fin 4) :
    ∃ φ : Module.Dual ℝ E,
      LinearMap.ker φ = Submodule.span ℝ (((ρ (Sum.inl j) : Face (F : Set E))) : Set E) ∧
        (∀ i, i ≠ j → ∀ s, φ (ω (i, s)) = 0) ∧ 0 < φ (ω (j, 0)) ∧ 0 < φ (ω (j, 1)) ∧
          φ c ≠ 0 := by
  refine exists_ridgeForm_aux hP hfull hc h5 hnH h243 hv hF ω hcP hcF hcF'
    (ρ (Sum.inl j) : Face (F : Set E)) (ρ (Sum.inl j)).2 j (fun i hi s ↦ ?_) fun s ↦
      (hρω j s (Sum.inl j)).2 (Or.inl rfl)
  by_contra h
  rcases (hρω i s (Sum.inl j)).1 h with h | h
  · exact hi (Sum.inl.inj h).symm
  · exact Sum.inl_ne_inr h

/-- **Lemma `lem:prism-forms` (c), (d).** Under (T), let `φ_j` be forms vanishing at the vertices
`ω (i, s)`, `i ≠ j`, and positive at `a_j = ω (j, 0)` and `b_j = ω (j, 1)` (the forms of (b); the
kernel and `c` clauses are not needed). Then `Φ = (φ_j)_j : E → ℝ⁴` is surjective, its kernel is a
line, and for every `j` the vertices `a_j, b_j` are linearly independent and the kernel is spanned
by `φ_j(b_j) a_j - φ_j(a_j) b_j`. -/
theorem CentralAt.ker_pi_ridgeForms_of_typeA_facet [FiniteDimensional ℝ E] (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (_hnH : ¬ Hanner P)
    (_h243 : faceCount P ≤ 243) (_hv : (extremePoints ℝ P).ncard = 18) {F : Face P}
    (hF : F.rank = 5) (ρ : Fin 4 ⊕ Fin 2 ≃ {G : Face (F : Set E) // G.rank = 3 + 1})
    (ω : Fin 4 × Fin 2 ≃ extremePoints ℝ (F : Set E))
    (_hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j)
    (φ : Fin 4 → Module.Dual ℝ E)
    (hφ : ∀ j, (∀ i, i ≠ j → ∀ s, φ j (ω (i, s)) = 0) ∧ 0 < φ j (ω (j, 0)) ∧
      0 < φ j (ω (j, 1))) :
    LinearMap.range (LinearMap.pi φ) = ⊤ ∧ finrank ℝ (LinearMap.ker (LinearMap.pi φ)) = 1 ∧
      ∀ j, LinearIndependent ℝ ![(ω (j, 0) : E), (ω (j, 1) : E)] ∧
        LinearMap.ker (LinearMap.pi φ) =
          Submodule.span ℝ {φ j (ω (j, 1)) • (ω (j, 0) : E) - φ j (ω (j, 0)) • (ω (j, 1) : E)} := by
  have hFP := coe_ne_of_rank_eq_five hP hfull h5 hF
  have hFne : (F : Set E).Nonempty := F.nonempty_of_rank_eq_add_one (k := 4) (by omega)
  obtain ⟨ψ, -, hψ⟩ := CentralAt.exists_dual_eq_one hP hfull hc F.isFaceOf hFne hFP
  have hψF : ∀ x : extremePoints ℝ (F : Set E), ψ (x : E) = 1 := fun x ↦
    (show (x : E) ∈ {x ∈ P | ψ x = 1} from hψ ▸ extremePoints_subset x.2).2
  -- surjectivity
  have hsurj : Function.Surjective (LinearMap.pi φ) := by
    intro y
    refine ⟨∑ j, (y j / φ j (ω (j, 0))) • (ω (j, 0) : E), ?_⟩
    funext k
    rw [LinearMap.pi_apply, map_sum, Finset.sum_eq_single k]
    · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (hφ k).2.1.ne']
    · intro j _ hjk
      rw [map_smul, (hφ k).1 j hjk 0, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have hrange : LinearMap.range (LinearMap.pi φ) = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi φ)
  rw [hrange, finrank_top, Module.finrank_fin_fun, h5] at hrk
  have hker1 : finrank ℝ (LinearMap.ker (LinearMap.pi φ)) = 1 := by omega
  refine ⟨hrange, hker1, fun j ↦ ?_⟩
  have hab : (ω (j, 0) : E) ≠ (ω (j, 1) : E) := fun h ↦ by
    have := ω.injective (Subtype.ext h)
    simp at this
  have hind : LinearIndependent ℝ ![(ω (j, 0) : E), (ω (j, 1) : E)] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg ψ hst
    rw [map_add, map_smul, map_smul, hψF, hψF, map_zero, smul_eq_mul, smul_eq_mul] at h1
    have ht : t = -s := by linarith
    subst ht
    have h2 : s • ((ω (j, 0) : E) - (ω (j, 1) : E)) = 0 := by
      rw [smul_sub]; rw [neg_smul] at hst; rwa [← sub_eq_add_neg] at hst
    have hs : s = 0 := (smul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hab)
    exact ⟨hs, by rw [hs]; simp⟩
  refine ⟨hind, ?_⟩
  have hw : φ j (ω (j, 1)) • (ω (j, 0) : E) - φ j (ω (j, 0)) • (ω (j, 1) : E) ≠ 0 := by
    intro h
    have := LinearIndependent.pair_iff.1 hind (φ j (ω (j, 1))) (-φ j (ω (j, 0)))
      (by rw [neg_smul, ← sub_eq_add_neg]; exact h)
    linarith [(hφ j).2.2, this.1]
  have hle : Submodule.span ℝ {φ j (ω (j, 1)) • (ω (j, 0) : E) - φ j (ω (j, 0)) • (ω (j, 1) : E)} ≤
      LinearMap.ker (LinearMap.pi φ) := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    funext k
    rw [LinearMap.pi_apply, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    by_cases hk : k = j
    · subst hk; simp; ring
    · rw [(hφ k).1 j (Ne.symm hk) 0, (hφ k).1 j (Ne.symm hk) 1]; simp
  symm
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hker1, finrank_span_singleton hw])

end KalaiD5
