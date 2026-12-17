module

public import KalaiD5.Short.SquareCutFacets

@[expose] public section

/-!
# The square-cut setting, clause (a): the facet count `f₃(H) = 2 + |S| + |O| + 2|D| + |𝓑|`

Blueprint node `lem:square-cut` (clause (a), the count); manuscript `kalai_d5_reduced.tex`
L283–L288; blueprint `smallcounts.tex`, proof of `lem:square-cut`, Step 2 (last sentence) and
Step 4 (end).

Setting and inline sets exactly as in `KalaiD5/Short/SquareCutFacets.lean`: write `V(X)` for
`extremePoints ℝ X`; the edges `D` of the quadrilateral `C` (faces of `H` of rank `2` with
`D ≤ C`) are split into `S` (`V(D) ∪ {a₁, a₂}` a facet vertex set), `O`
(`V(D) ∪ {a₁, a₂, w}` a facet vertex set) and `Dd` (neither), and `𝓑` is the set of vertices of
`C` lying on an edge in `S` and on an edge in `Dd`.

* `PolytopeSet.squareCut_natCard_facets_eq`: the number of facets (faces of rank `4`) of `H` is
  `2 + |S| + |O| + 2 |Dd| + |𝓑|`.

Proof: a face is the convex hull of its vertices, so `G ↦ V(G)` is injective and the facets are
counted by their vertex sets; these are listed by `squareCut_isFacetVertexSet_iff` in seven pieces.
Each piece is the injective image of `S`, `O`, `Dd` or `𝓑` (intersecting with `V(C)` recovers
`V(D)`, resp. `{c}`, as `a₁, a₂, w ∉ C`), and the pieces are pairwise disjoint: they are told apart
by which of `a₁, a₂, w` they contain, and `V(D) ∪ {a₁, a₂, w}` and `{c, a₁, a₂, w}` by the number
`2`, resp. `1`, of their elements in `V(C)`.
General four-polytope file: no dimension five, no central symmetry, no new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {H : Set E}

/-- For faces `D ≤ C` of `H` and a set `Y` of points outside `C`,
`(V(D) ∪ Y) ∩ V(C) = V(D)`. -/
private theorem union_inter_extremePoints_eq {C D : Face H} (hDC : D ≤ C) {Y : Set E}
    (hY : ∀ y ∈ Y, y ∉ (C : Set E)) :
    (extremePoints ℝ (D : Set E) ∪ Y) ∩ extremePoints ℝ (C : Set E) =
      extremePoints ℝ (D : Set E) := by
  have hDC' : extremePoints ℝ (D : Set E) ⊆ extremePoints ℝ (C : Set E) := by
    have hD : extremePoints ℝ (D : Set E) = (D : Set E) ∩ extremePoints ℝ H :=
      D.isFaceOf.extremePoints_eq
    have hC : extremePoints ℝ (C : Set E) = (C : Set E) ∩ extremePoints ℝ H :=
      C.isFaceOf.extremePoints_eq
    rw [hD, hC]
    exact Set.inter_subset_inter_left _ hDC
  ext x
  constructor
  · rintro ⟨hx | hx, hxC⟩
    · exact hx
    · exact absurd (extremePoints_subset hxC) (hY x hx)
  · intro hx
    exact ⟨Or.inl hx, hDC' hx⟩

section Setting

variable {C R₁ R₂ : Face H} {a₁ a₂ w : E}

/-- **Clause (a), the facet count** (`lem:square-cut` (a)): in the setting (SC), with the sets
`S, O, Dd, 𝓑` written inline as in `squareCut_isFacetVertexSet_iff`,
`f₃(H) = 2 + |S| + |O| + 2 |Dd| + |𝓑|`. The facets are counted by their vertex sets
(`PolytopeSet.eq_of_extremePoints_eq`), which are listed by `squareCut_isFacetVertexSet_iff` as
`V(R₁)`, `V(R₂)` and the images of `S`, `O`, `Dd` (twice) and `𝓑`; the maps are injective (the
trace on `V(C)` recovers the edge, resp. the vertex), and the seven pieces are pairwise disjoint
(membership of `a₁, a₂, w`, and the size of the trace on `V(C)`). -/
theorem squareCut_natCard_facets_eq (hH : PolytopeSet H)
    (h4 : finrank ℝ (vectorSpan ℝ H) = 4)
    (hC3 : C.rank = 3) (hR₁ : R₁.rank = 4) (hR₂ : R₂.rank = 4) (hCR₁ : C ≤ R₁)
    (hcov : ∀ R : Face H, R.rank = 4 → C ≤ R → R = R₁ ∨ R = R₂)
    (h12 : a₁ ≠ a₂)
    (ha₁C : a₁ ∉ (C : Set E)) (ha₂C : a₂ ∉ (C : Set E))
    (hV₁ : extremePoints ℝ (R₁ : Set E) = insert a₁ (extremePoints ℝ (C : Set E)))
    (hV₂ : extremePoints ℝ (R₂ : Set E) = insert a₂ (extremePoints ℝ (C : Set E)))
    (hwR₁ : w ∉ (R₁ : Set E)) (hwR₂ : w ∉ (R₂ : Set E))
    (ha₁R₂ : a₁ ∉ (R₂ : Set E)) (ha₂R₁ : a₂ ∉ (R₁ : Set E))
    (hVH : extremePoints ℝ H = extremePoints ℝ (C : Set E) ∪ {a₁, a₂, w})
    (hquad : ∀ C' : Face H, C'.rank = 3 → C' ≠ C → (extremePoints ℝ (C' : Set E)).ncard = 3) :
    Nat.card {G : Face H // G.rank = 4} =
      2 + {K : Face H | K.rank = 2 ∧ K ≤ C ∧
          IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂})}.ncard +
        {K : Face H | K.rank = 2 ∧ K ≤ C ∧
          IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂, w})}.ncard +
        2 * {K : Face H | K.rank = 2 ∧ K ≤ C ∧
          ¬IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂}) ∧
          ¬IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂, w})}.ncard +
        {x : E | x ∈ extremePoints ℝ (C : Set E) ∧ ∃ D D' : Face H,
          D ∈ {K : Face H | K.rank = 2 ∧ K ≤ C ∧
            IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂})} ∧
          D' ∈ {K : Face H | K.rank = 2 ∧ K ≤ C ∧
            ¬IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂}) ∧
            ¬IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂, w})} ∧
          x ∈ (D : Set E) ∧ x ∈ (D' : Set E)}.ncard := by
  set S : Set (Face H) := {K : Face H | K.rank = 2 ∧ K ≤ C ∧
    IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂})} with hSdef
  set O : Set (Face H) := {K : Face H | K.rank = 2 ∧ K ≤ C ∧
    IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂, w})} with hOdef
  set Dd : Set (Face H) := {K : Face H | K.rank = 2 ∧ K ≤ C ∧
    ¬IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂}) ∧
    ¬IsFacetVertexSet H (extremePoints ℝ (K : Set E) ∪ {a₁, a₂, w})} with hDddef
  set B : Set E := {x : E | x ∈ extremePoints ℝ (C : Set E) ∧ ∃ D D' : Face H,
    D ∈ S ∧ D' ∈ Dd ∧ x ∈ (D : Set E) ∧ x ∈ (D' : Set E)} with hBdef
  -- the pieces
  set fT : Face H → Set E := fun D ↦ extremePoints ℝ (D : Set E) ∪ {a₁, a₂} with hfT
  set fTw : Face H → Set E := fun D ↦ extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w} with hfTw
  set fW₁ : Face H → Set E := fun D ↦ extremePoints ℝ (D : Set E) ∪ {a₁, w} with hfW₁
  set fW₂ : Face H → Set E := fun D ↦ extremePoints ℝ (D : Set E) ∪ {a₂, w} with hfW₂
  set fB : E → Set E := fun c ↦ {c, a₁, a₂, w} with hfB
  set P₁ : Set (Set E) := {extremePoints ℝ (R₁ : Set E)} with hP₁
  set P₂ : Set (Set E) := {extremePoints ℝ (R₂ : Set E)} with hP₂
  set P₃ : Set (Set E) := fT '' S with hP₃
  set P₄ : Set (Set E) := fTw '' O with hP₄
  set P₅ : Set (Set E) := fW₁ '' Dd with hP₅
  set P₆ : Set (Set E) := fW₂ '' Dd with hP₆
  set P₇ : Set (Set E) := fB '' B with hP₇
  -- basic memberships
  have hwC : w ∉ (C : Set E) := fun h ↦ hwR₁ (hCR₁ h)
  have ha₁R₁ : a₁ ∈ (R₁ : Set E) :=
    extremePoints_subset (show a₁ ∈ extremePoints ℝ (R₁ : Set E) by rw [hV₁]; exact mem_insert _ _)
  have ha₂R₂ : a₂ ∈ (R₂ : Set E) :=
    extremePoints_subset (show a₂ ∈ extremePoints ℝ (R₂ : Set E) by rw [hV₂]; exact mem_insert _ _)
  have hwa₁ : w ≠ a₁ := fun h ↦ hwR₁ (h ▸ ha₁R₁)
  have hwa₂ : w ≠ a₂ := fun h ↦ hwR₂ (h ▸ ha₂R₂)
  have hVsub : ∀ {D : Face H} {x : E}, D ≤ C → x ∈ extremePoints ℝ (D : Set E) →
      x ∈ (C : Set E) := fun hDC hx ↦ hDC (extremePoints_subset hx)
  -- the signatures of the pieces
  have s₁ : ∀ X ∈ P₁, a₁ ∈ X ∧ a₂ ∉ X ∧ w ∉ X := by
    rintro X rfl
    exact ⟨by rw [hV₁]; exact mem_insert _ _, fun h ↦ ha₂R₁ (extremePoints_subset h),
      fun h ↦ hwR₁ (extremePoints_subset h)⟩
  have s₂ : ∀ X ∈ P₂, a₁ ∉ X ∧ a₂ ∈ X ∧ w ∉ X := by
    rintro X rfl
    exact ⟨fun h ↦ ha₁R₂ (extremePoints_subset h), by rw [hV₂]; exact mem_insert _ _,
      fun h ↦ hwR₂ (extremePoints_subset h)⟩
  have s₃ : ∀ X ∈ P₃, a₁ ∈ X ∧ a₂ ∈ X ∧ w ∉ X := by
    rintro X ⟨D, ⟨-, hDC, -⟩, rfl⟩
    refine ⟨by simp [hfT], by simp [hfT], ?_⟩
    rintro (h | h | h)
    · exact hwC (hVsub hDC h)
    · exact hwa₁ h
    · exact hwa₂ h
  have s₄ : ∀ X ∈ P₄, a₁ ∈ X ∧ a₂ ∈ X ∧ w ∈ X ∧
      (X ∩ extremePoints ℝ (C : Set E)).ncard = 2 := by
    rintro X ⟨D, ⟨hD2, hDC, -⟩, rfl⟩
    refine ⟨by simp [hfTw], by simp [hfTw], by simp [hfTw], ?_⟩
    rw [show fTw D = extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w} from rfl,
      union_inter_extremePoints_eq hDC (by
        rintro y (rfl | rfl | rfl)
        exacts [ha₁C, ha₂C, hwC]),
      ncard_extremePoints_eq_rank_of_rank_le_two hH D (by omega), hD2]
  have s₅ : ∀ X ∈ P₅, a₁ ∈ X ∧ a₂ ∉ X ∧ w ∈ X := by
    rintro X ⟨D, ⟨-, hDC, -⟩, rfl⟩
    refine ⟨by simp [hfW₁], ?_, by simp [hfW₁]⟩
    rintro (h | h | h)
    · exact ha₂C (hVsub hDC h)
    · exact h12 h.symm
    · exact hwa₂ h.symm
  have s₆ : ∀ X ∈ P₆, a₁ ∉ X ∧ a₂ ∈ X ∧ w ∈ X := by
    rintro X ⟨D, ⟨-, hDC, -⟩, rfl⟩
    refine ⟨?_, by simp [hfW₂], by simp [hfW₂]⟩
    rintro (h | h | h)
    · exact ha₁C (hVsub hDC h)
    · exact h12 h
    · exact hwa₁ h.symm
  have hBC : ∀ c ∈ B, c ∈ extremePoints ℝ (C : Set E) := fun c hc ↦ hc.1
  have hBinter : ∀ c ∈ B, fB c ∩ extremePoints ℝ (C : Set E) = {c} := by
    intro c hc
    ext x
    simp only [hfB, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h | h | h | h, hx⟩
      · exact h
      · exact absurd (h ▸ extremePoints_subset hx) ha₁C
      · exact absurd (h ▸ extremePoints_subset hx) ha₂C
      · exact absurd (h ▸ extremePoints_subset hx) hwC
    · rintro rfl
      exact ⟨Or.inl rfl, hBC _ hc⟩
  have s₇ : ∀ X ∈ P₇, a₁ ∈ X ∧ a₂ ∈ X ∧ w ∈ X ∧
      (X ∩ extremePoints ℝ (C : Set E)).ncard = 1 := by
    rintro X ⟨c, hc, rfl⟩
    refine ⟨by simp [hfB], by simp [hfB], by simp [hfB], ?_⟩
    rw [hBinter c hc, ncard_singleton]
  -- injectivity
  have hedge_inj : ∀ (Y : Set E), (∀ y ∈ Y, y ∉ (C : Set E)) →
      ∀ D ∈ {K : Face H | K.rank = 2 ∧ K ≤ C}, ∀ D' ∈ {K : Face H | K.rank = 2 ∧ K ≤ C},
        extremePoints ℝ (D : Set E) ∪ Y = extremePoints ℝ (D' : Set E) ∪ Y → D = D' := by
    rintro Y hY D ⟨hD2, hDC⟩ D' ⟨hD'2, hD'C⟩ h
    have h' := congrArg (· ∩ extremePoints ℝ (C : Set E)) h
    simp only [union_inter_extremePoints_eq hDC hY, union_inter_extremePoints_eq hD'C hY] at h'
    exact eq_of_extremePoints_eq_of_rank_eq hH (hD2.trans hD'2.symm) h'
  have hY₂ : ∀ y ∈ ({a₁, a₂} : Set E), y ∉ (C : Set E) := by
    rintro y (rfl | rfl)
    exacts [ha₁C, ha₂C]
  have hY₃ : ∀ y ∈ ({a₁, a₂, w} : Set E), y ∉ (C : Set E) := by
    rintro y (rfl | rfl | rfl)
    exacts [ha₁C, ha₂C, hwC]
  have hY₁ : ∀ y ∈ ({a₁, w} : Set E), y ∉ (C : Set E) := by
    rintro y (rfl | rfl)
    exacts [ha₁C, hwC]
  have hY₂' : ∀ y ∈ ({a₂, w} : Set E), y ∉ (C : Set E) := by
    rintro y (rfl | rfl)
    exacts [ha₂C, hwC]
  have i₃ : InjOn fT S := fun D hD D' hD' h ↦
    hedge_inj _ hY₂ D ⟨hD.1, hD.2.1⟩ D' ⟨hD'.1, hD'.2.1⟩ h
  have i₄ : InjOn fTw O := fun D hD D' hD' h ↦
    hedge_inj _ hY₃ D ⟨hD.1, hD.2.1⟩ D' ⟨hD'.1, hD'.2.1⟩ h
  have i₅ : InjOn fW₁ Dd := fun D hD D' hD' h ↦
    hedge_inj _ hY₁ D ⟨hD.1, hD.2.1⟩ D' ⟨hD'.1, hD'.2.1⟩ h
  have i₆ : InjOn fW₂ Dd := fun D hD D' hD' h ↦
    hedge_inj _ hY₂' D ⟨hD.1, hD.2.1⟩ D' ⟨hD'.1, hD'.2.1⟩ h
  have i₇ : InjOn fB B := fun c hc c' hc' h ↦ by
    have h' := congrArg (· ∩ extremePoints ℝ (C : Set E)) h
    simp only [hBinter c hc, hBinter c' hc'] at h'
    exact singleton_injective h'
  -- finiteness
  have := hH.finite_face
  have hfinB : B.Finite :=
    (extremePoints_finite (C.isFaceOf.polytopeSet hH)).subset fun c hc ↦ hc.1
  have f₃ : P₃.Finite := (Set.toFinite S).image _
  have f₄ : P₄.Finite := (Set.toFinite O).image _
  have f₅ : P₅.Finite := (Set.toFinite Dd).image _
  have f₆ : P₆.Finite := (Set.toFinite Dd).image _
  have f₇ : P₇.Finite := hfinB.image _
  -- the facets are counted by their vertex sets
  have hcount : Nat.card {G : Face H // G.rank = 4} = {X : Set E | IsFacetVertexSet H X}.ncard := by
    have himg : {X : Set E | IsFacetVertexSet H X} =
        (fun G : Face H ↦ extremePoints ℝ (G : Set E)) '' {G : Face H | G.rank = 4} := by
      ext X
      simp only [mem_ofPred_eq, mem_image, IsFacetVertexSet]
    have hinj : Function.Injective (fun G : Face H ↦ extremePoints ℝ (G : Set E)) :=
      fun G G' h ↦ SetLike.coe_injective
        ((G.isFaceOf.polytopeSet hH).eq_of_extremePoints_eq (G'.isFaceOf.polytopeSet hH) h)
    rw [himg, ncard_image_of_injective _ hinj]
    exact Nat.card_coe_set_eq {G : Face H | G.rank = 4}
  -- the facet vertex sets are the union of the seven pieces
  have hunion : {X : Set E | IsFacetVertexSet H X} =
      P₁ ∪ (P₂ ∪ (P₃ ∪ (P₄ ∪ (P₅ ∪ (P₆ ∪ P₇))))) := by
    ext X
    rw [mem_ofPred_eq, squareCut_isFacetVertexSet_iff hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C
      hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hquad X]
    simp only [mem_union, hP₁, hP₂, hP₃, hP₄, hP₅, hP₆, hP₇, mem_singleton_iff, mem_image]
    constructor
    · rintro (h | h | ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩ | ⟨D, hD, rfl | rfl⟩ | ⟨c, hc, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨D, hD, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨D, hD, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨D, hD, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨D, hD, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hc, rfl⟩)))))
    · rintro (h | h | ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩ | ⟨c, hc, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨D, hD, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨D, hD, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨D, hD, Or.inl rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨D, hD, Or.inr rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hc, rfl⟩))))
  -- disjointness
  have d₆ : Disjoint P₆ P₇ := Set.disjoint_left.2 fun X h h' ↦ (s₆ X h).1 (s₇ X h').1
  have d₅ : Disjoint P₅ (P₆ ∪ P₇) := by
    refine Set.disjoint_left.2 fun X h h' ↦ ?_
    rcases h' with h' | h'
    · exact (s₆ X h').1 (s₅ X h).1
    · exact (s₅ X h).2.1 (s₇ X h').2.1
  have d₄ : Disjoint P₄ (P₅ ∪ (P₆ ∪ P₇)) := by
    refine Set.disjoint_left.2 fun X h h' ↦ ?_
    rcases h' with h' | h' | h'
    · exact (s₅ X h').2.1 (s₄ X h).2.1
    · exact (s₆ X h').1 (s₄ X h).1
    · have := (s₄ X h).2.2.2
      have := (s₇ X h').2.2.2
      omega
  have d₃ : Disjoint P₃ (P₄ ∪ (P₅ ∪ (P₆ ∪ P₇))) := by
    refine Set.disjoint_left.2 fun X h h' ↦ ?_
    have hw := (s₃ X h).2.2
    rcases h' with h' | h' | h' | h'
    · exact hw (s₄ X h').2.2.1
    · exact hw (s₅ X h').2.2
    · exact hw (s₆ X h').2.2
    · exact hw (s₇ X h').2.2.1
  have d₂ : Disjoint P₂ (P₃ ∪ (P₄ ∪ (P₅ ∪ (P₆ ∪ P₇)))) := by
    refine Set.disjoint_left.2 fun X h h' ↦ ?_
    have ha := (s₂ X h).1
    have hw := (s₂ X h).2.2
    rcases h' with h' | h' | h' | h' | h'
    · exact ha (s₃ X h').1
    · exact ha (s₄ X h').1
    · exact ha (s₅ X h').1
    · exact hw (s₆ X h').2.2
    · exact ha (s₇ X h').1
  have d₁ : Disjoint P₁ (P₂ ∪ (P₃ ∪ (P₄ ∪ (P₅ ∪ (P₆ ∪ P₇))))) := by
    refine Set.disjoint_left.2 fun X h h' ↦ ?_
    have ha := (s₁ X h).2.1
    have hw := (s₁ X h).2.2
    rcases h' with h' | h' | h' | h' | h' | h'
    · exact ha (s₂ X h').2.1
    · exact ha (s₃ X h').2.1
    · exact ha (s₄ X h').2.1
    · exact hw (s₅ X h').2.2
    · exact ha (s₆ X h').2.1
    · exact ha (s₇ X h').2.1
  -- the count
  have f₁ : P₁.Finite := finite_singleton _
  have f₂ : P₂.Finite := finite_singleton _
  have c₆ := ncard_union_eq d₆ f₆ f₇
  have c₅ := ncard_union_eq d₅ f₅ (f₆.union f₇)
  have c₄ := ncard_union_eq d₄ f₄ (f₅.union (f₆.union f₇))
  have c₃ := ncard_union_eq d₃ f₃ (f₄.union (f₅.union (f₆.union f₇)))
  have c₂ := ncard_union_eq d₂ f₂ (f₃.union (f₄.union (f₅.union (f₆.union f₇))))
  have c₁ := ncard_union_eq d₁ f₁ (f₂.union (f₃.union (f₄.union (f₅.union (f₆.union f₇)))))
  have n₁ : P₁.ncard = 1 := ncard_singleton _
  have n₂ : P₂.ncard = 1 := ncard_singleton _
  have n₃ : P₃.ncard = S.ncard := i₃.ncard_image
  have n₄ : P₄.ncard = O.ncard := i₄.ncard_image
  have n₅ : P₅.ncard = Dd.ncard := i₅.ncard_image
  have n₆ : P₆.ncard = Dd.ncard := i₆.ncard_image
  have n₇ : P₇.ncard = B.ncard := i₇.ncard_image
  rw [hcount, hunion, c₁, c₂, c₃, c₄, c₅, c₆, n₁, n₂, n₃, n₄, n₅, n₆, n₇]
  ring

end Setting

end PolytopeSet

end KalaiD5
