module

public import KalaiD5.Short.SquareCutCases

@[expose] public section

/-!
# The square-cut setting, clause (c): the facets through `w`

Blueprint node `lem:square-cut` (clause (c), last count); manuscript `kalai_d5_reduced.tex`
L283–L288; blueprint `smallcounts.tex`, statement of `lem:square-cut`, clause (c).

Setting and inline sets exactly as in `KalaiD5/Short/SquareCutFacetCount.lean` and
`KalaiD5/Short/SquareCutCases.lean`: write `V(X)` for `extremePoints ℝ X`; the edges `D` of the
quadrilateral `C` are split into `S`, `O`, `Dd`, and `𝓑` is the set of vertices of `C` on an edge in
`S` and on an edge in `Dd` (local notation, expanding to the inline sets).

* `PolytopeSet.squareCut_natCard_facets_mem_w_eq`: the number of facets of `H` containing `w` is
  `|O| + 2 |Dd| + |𝓑|`;
* `PolytopeSet.squareCut_natCard_facets_mem_w_of_surviving`, `_of_on_cut`, `_of_discarded`: in the
  three cyclic types `(S,S,D,D)`, `(S,O,D,D)`, `(S,D,D,D)` this number is `6`, `6`, `8`
  (`0 + 4 + 2`, `1 + 4 + 1`, `0 + 6 + 2`, by `squareCut_counts_of_surviving`, `_of_on_cut`,
  `_of_discarded`).

Proof of the count: `w` is a vertex of `H` (`hVH`), so for a face `G`, `w ∈ G ↔ w ∈ V(G)`
(`IsFaceOf.extremePoints_eq`). The facets through `w` are therefore counted by their vertex sets
containing `w`; by `squareCut_isFacetVertexSet_iff` these are the four pieces
`V(D) ∪ {a₁, a₂, w}` (`D ∈ O`), `V(D) ∪ {a₁, w}`, `V(D) ∪ {a₂, w}` (`D ∈ Dd`) and
`{c, a₁, a₂, w}` (`c ∈ 𝓑`), while `V(R₁)`, `V(R₂)` and `V(D) ∪ {a₁, a₂}` miss `w`. The pieces are
injective images of `O`, `Dd`, `Dd`, `𝓑` (trace on `V(C)`) and pairwise disjoint (membership of
`a₁, a₂` and size of the trace on `V(C)`), as in `squareCut_natCard_facets_eq`.
General four-polytope file: no dimension five, no central symmetry, no new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {H : Set E}

/-- `𝒮[H, C, a₁, a₂]`: the edges `D` of `C` with `V(D) ∪ {a₁, a₂}` a facet vertex set
(surviving strictly). A syntactic abbreviation of the inline set. -/
local notation "𝒮[" H ", " C ", " a₁ ", " a₂ "]" =>
  Set.ofPred fun K : Face H ↦ Face.rank K = 2 ∧ K ≤ C ∧
    IsFacetVertexSet H (extremePoints ℝ (SetLike.coe K) ∪ Insert.insert a₁
      (Singleton.singleton a₂))

/-- `𝒪[H, C, a₁, a₂, w]`: the edges `D` of `C` with `V(D) ∪ {a₁, a₂, w}` a facet vertex set
(on the cut). A syntactic abbreviation of the inline set. -/
local notation "𝒪[" H ", " C ", " a₁ ", " a₂ ", " w "]" =>
  Set.ofPred fun K : Face H ↦ Face.rank K = 2 ∧ K ≤ C ∧
    IsFacetVertexSet H (extremePoints ℝ (SetLike.coe K) ∪ Insert.insert a₁
      (Insert.insert a₂ (Singleton.singleton w)))

/-- `𝒟[H, C, a₁, a₂, w]`: the remaining edges of `C` (discarded). A syntactic abbreviation of the
inline set. -/
local notation "𝒟[" H ", " C ", " a₁ ", " a₂ ", " w "]" =>
  Set.ofPred fun K : Face H ↦ Face.rank K = 2 ∧ K ≤ C ∧
    ¬IsFacetVertexSet H (extremePoints ℝ (SetLike.coe K) ∪ Insert.insert a₁
      (Singleton.singleton a₂)) ∧
    ¬IsFacetVertexSet H (extremePoints ℝ (SetLike.coe K) ∪ Insert.insert a₁
      (Insert.insert a₂ (Singleton.singleton w)))

/-- `𝓑[H, C, a₁, a₂, w]`: the vertices of `C` on an edge in `S` and on an edge in `Dd`.
A syntactic abbreviation of the inline set. -/
local notation "𝓑[" H ", " C ", " a₁ ", " a₂ ", " w "]" =>
  Set.ofPred fun x ↦ x ∈ extremePoints ℝ (SetLike.coe C) ∧ ∃ D D' : Face H,
    D ∈ 𝒮[H, C, a₁, a₂] ∧ D' ∈ 𝒟[H, C, a₁, a₂, w] ∧ x ∈ SetLike.coe D ∧ x ∈ SetLike.coe D'

/-- For faces `D ≤ C` of `H` and a set `Y` of points outside `C`,
`(V(D) ∪ Y) ∩ V(C) = V(D)`. -/
private theorem union_inter_extremePoints_eq' {C D : Face H} (hDC : D ≤ C) {Y : Set E}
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

/-- **Clause (c), the facets through `w`** (`lem:square-cut` (c), last count): in the setting (SC),
the number of facets of `H` containing `w` is `|O| + 2 |Dd| + |𝓑|`. -/
theorem squareCut_natCard_facets_mem_w_eq (hH : PolytopeSet H)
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
    Nat.card {G : Face H // G.rank = 4 ∧ w ∈ (G : Set E)} =
      (𝒪[H, C, a₁, a₂, w]).ncard + 2 * (𝒟[H, C, a₁, a₂, w]).ncard +
        (𝓑[H, C, a₁, a₂, w]).ncard := by
  set S := 𝒮[H, C, a₁, a₂] with hSdef
  set O := 𝒪[H, C, a₁, a₂, w] with hOdef
  set Dd := 𝒟[H, C, a₁, a₂, w] with hDddef
  set B := 𝓑[H, C, a₁, a₂, w] with hBdef
  -- the pieces through `w`
  set fTw : Face H → Set E := fun D ↦ extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w} with hfTw
  set fW₁ : Face H → Set E := fun D ↦ extremePoints ℝ (D : Set E) ∪ {a₁, w} with hfW₁
  set fW₂ : Face H → Set E := fun D ↦ extremePoints ℝ (D : Set E) ∪ {a₂, w} with hfW₂
  set fB : E → Set E := fun c ↦ {c, a₁, a₂, w} with hfB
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
  have s₄ : ∀ X ∈ P₄, a₁ ∈ X ∧ a₂ ∈ X ∧ w ∈ X ∧
      (X ∩ extremePoints ℝ (C : Set E)).ncard = 2 := by
    rintro X ⟨D, ⟨hD2, hDC, -⟩, rfl⟩
    refine ⟨by simp [hfTw], by simp [hfTw], by simp [hfTw], ?_⟩
    rw [show fTw D = extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w} from rfl,
      union_inter_extremePoints_eq' hDC (by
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
    simp only [union_inter_extremePoints_eq' hDC hY, union_inter_extremePoints_eq' hD'C hY] at h'
    exact eq_of_extremePoints_eq_of_rank_eq hH (hD2.trans hD'2.symm) h'
  have hY₃ : ∀ y ∈ ({a₁, a₂, w} : Set E), y ∉ (C : Set E) := by
    rintro y (rfl | rfl | rfl)
    exacts [ha₁C, ha₂C, hwC]
  have hY₁ : ∀ y ∈ ({a₁, w} : Set E), y ∉ (C : Set E) := by
    rintro y (rfl | rfl)
    exacts [ha₁C, hwC]
  have hY₂' : ∀ y ∈ ({a₂, w} : Set E), y ∉ (C : Set E) := by
    rintro y (rfl | rfl)
    exacts [ha₂C, hwC]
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
  have f₄ : P₄.Finite := (Set.toFinite O).image _
  have f₅ : P₅.Finite := (Set.toFinite Dd).image _
  have f₆ : P₆.Finite := (Set.toFinite Dd).image _
  have f₇ : P₇.Finite := hfinB.image _
  -- `w` is a vertex of `H`, so `w ∈ G ↔ w ∈ V(G)` for a face `G`
  have hwH : w ∈ extremePoints ℝ H := by rw [hVH]; simp
  have hwV : ∀ G : Face H, w ∈ extremePoints ℝ (G : Set E) ↔ w ∈ (G : Set E) := by
    intro G
    have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ H :=
      G.isFaceOf.extremePoints_eq
    rw [h]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hwH⟩⟩
  -- the facets through `w` are counted by their vertex sets
  have hcount : Nat.card {G : Face H // G.rank = 4 ∧ w ∈ (G : Set E)} =
      {X : Set E | IsFacetVertexSet H X ∧ w ∈ X}.ncard := by
    have himg : {X : Set E | IsFacetVertexSet H X ∧ w ∈ X} =
        (fun G : Face H ↦ extremePoints ℝ (G : Set E)) ''
          {G : Face H | G.rank = 4 ∧ w ∈ (G : Set E)} := by
      ext X
      constructor
      · rintro ⟨⟨G, hG, rfl⟩, hwX⟩
        exact ⟨G, ⟨hG, (hwV G).1 hwX⟩, rfl⟩
      · rintro ⟨G, ⟨hG, hwG⟩, rfl⟩
        exact ⟨⟨G, hG, rfl⟩, (hwV G).2 hwG⟩
    have hinj : Function.Injective (fun G : Face H ↦ extremePoints ℝ (G : Set E)) :=
      fun G G' h ↦ SetLike.coe_injective
        ((G.isFaceOf.polytopeSet hH).eq_of_extremePoints_eq (G'.isFaceOf.polytopeSet hH) h)
    rw [himg, ncard_image_of_injective _ hinj]
    exact Nat.card_coe_set_eq {G : Face H | G.rank = 4 ∧ w ∈ (G : Set E)}
  -- the facet vertex sets through `w` are the union of the four pieces
  have hunion : {X : Set E | IsFacetVertexSet H X ∧ w ∈ X} = P₄ ∪ (P₅ ∪ (P₆ ∪ P₇)) := by
    ext X
    rw [mem_ofPred_eq, squareCut_isFacetVertexSet_iff hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C
      hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hquad X]
    simp only [mem_union, hP₄, hP₅, hP₆, hP₇, mem_image]
    constructor
    · rintro ⟨h | h | ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩ | ⟨D, hD, rfl | rfl⟩ | ⟨c, hc, rfl⟩, hwX⟩
      · subst h
        exact absurd (extremePoints_subset hwX) hwR₁
      · subst h
        exact absurd (extremePoints_subset hwX) hwR₂
      · rcases hwX with h | h | h
        · exact absurd (hVsub hD.2.1 h) hwC
        · exact absurd h hwa₁
        · exact absurd h hwa₂
      · exact Or.inl ⟨D, hD, rfl⟩
      · exact Or.inr (Or.inl ⟨D, hD, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨D, hD, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨c, hc, rfl⟩))
    · intro h
      have hw : w ∈ X := by
        rcases h with ⟨D, -, rfl⟩ | ⟨D, -, rfl⟩ | ⟨D, -, rfl⟩ | ⟨c, -, rfl⟩ <;> simp [hfTw, hfW₁, hfW₂, hfB]
      refine ⟨?_, hw⟩
      rcases h with ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩ | ⟨c, hc, rfl⟩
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
  -- the count
  have c₆ := ncard_union_eq d₆ f₆ f₇
  have c₅ := ncard_union_eq d₅ f₅ (f₆.union f₇)
  have c₄ := ncard_union_eq d₄ f₄ (f₅.union (f₆.union f₇))
  have n₄ : P₄.ncard = O.ncard := i₄.ncard_image
  have n₅ : P₅.ncard = Dd.ncard := i₅.ncard_image
  have n₆ : P₆.ncard = Dd.ncard := i₆.ncard_image
  have n₇ : P₇.ncard = B.ncard := i₇.ncard_image
  rw [hcount, hunion, c₄, c₅, c₆, n₄, n₅, n₆, n₇]
  ring

/-- **Clause (c), facets through `w`, type `(S,S,D,D)`** (`lem:square-cut` (c)): in the setting
(SC), with the edges of `C` listed cyclically as `e, f, e', f'`, `e, f ∈ S` and `e', f' ∈ Dd`, the
number of facets of `H` containing `w` is `6 = 0 + 2 · 2 + 2`. -/
theorem squareCut_natCard_facets_mem_w_of_surviving (hH : PolytopeSet H)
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
    (hquad : ∀ C' : Face H, C'.rank = 3 → C' ≠ C → (extremePoints ℝ (C' : Set E)).ncard = 3)
    {e f e' f' : Face H}
    (hall : ∀ K : Face H, K.rank = 2 → K ≤ C → K = e ∨ K = f ∨ K = e' ∨ K = f')
    (hef : e ≠ f) (hef' : e ≠ f') (hfe' : f ≠ e') (he'f' : e' ≠ f')
    (hnfe' : ((f : Set E) ∩ (e' : Set E)).Nonempty)
    (hnf'e : ((f' : Set E) ∩ (e : Set E)).Nonempty)
    (hdee' : Disjoint (e : Set E) (e' : Set E)) (hdff' : Disjoint (f : Set E) (f' : Set E))
    (he : e ∈ 𝒮[H, C, a₁, a₂]) (he' : e' ∈ 𝒟[H, C, a₁, a₂, w]) (hf' : f' ∈ 𝒟[H, C, a₁, a₂, w])
    (hf : f ∈ 𝒮[H, C, a₁, a₂]) :
    Nat.card {G : Face H // G.rank = 4 ∧ w ∈ (G : Set E)} = 6 := by
  obtain ⟨-, nO, nDd, nB, -⟩ := squareCut_counts_of_surviving hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C
    ha₂C hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hquad hall hef hef' hfe' he'f' hnfe' hnf'e hdee' hdff'
    he he' hf' hf
  rw [squareCut_natCard_facets_mem_w_eq hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁
    hwR₂ ha₁R₂ ha₂R₁ hVH hquad, nO, nDd, nB]

/-- **Clause (c), facets through `w`, type `(S,O,D,D)`** (`lem:square-cut` (c)): in the setting
(SC), with the edges of `C` listed cyclically as `e, f, e', f'`, `e ∈ S`, `f ∈ O` and
`e', f' ∈ Dd`, the number of facets of `H` containing `w` is `6 = 1 + 2 · 2 + 1`. -/
theorem squareCut_natCard_facets_mem_w_of_on_cut (hH : PolytopeSet H)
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
    (hquad : ∀ C' : Face H, C'.rank = 3 → C' ≠ C → (extremePoints ℝ (C' : Set E)).ncard = 3)
    {e f e' f' : Face H}
    (hall : ∀ K : Face H, K.rank = 2 → K ≤ C → K = e ∨ K = f ∨ K = e' ∨ K = f')
    (hef' : e ≠ f') (he'f' : e' ≠ f')
    (hnf'e : ((f' : Set E) ∩ (e : Set E)).Nonempty)
    (hdee' : Disjoint (e : Set E) (e' : Set E))
    (he : e ∈ 𝒮[H, C, a₁, a₂]) (he' : e' ∈ 𝒟[H, C, a₁, a₂, w]) (hf' : f' ∈ 𝒟[H, C, a₁, a₂, w])
    (hf : f ∈ 𝒪[H, C, a₁, a₂, w]) :
    Nat.card {G : Face H // G.rank = 4 ∧ w ∈ (G : Set E)} = 6 := by
  obtain ⟨-, nO, nDd, nB, -⟩ := squareCut_counts_of_on_cut hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C
    ha₂C hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hquad hall hef' he'f' hnf'e hdee' he he' hf' hf
  rw [squareCut_natCard_facets_mem_w_eq hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁
    hwR₂ ha₁R₂ ha₂R₁ hVH hquad, nO, nDd, nB]

/-- **Clause (c), facets through `w`, type `(S,D,D,D)`** (`lem:square-cut` (c)): in the setting
(SC), with the edges of `C` listed cyclically as `e, f, e', f'`, `e ∈ S` and `f, e', f' ∈ Dd`, the
number of facets of `H` containing `w` is `8 = 0 + 2 · 3 + 2`. -/
theorem squareCut_natCard_facets_mem_w_of_discarded (hH : PolytopeSet H)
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
    (hquad : ∀ C' : Face H, C'.rank = 3 → C' ≠ C → (extremePoints ℝ (C' : Set E)).ncard = 3)
    {e f e' f' : Face H}
    (hall : ∀ K : Face H, K.rank = 2 → K ≤ C → K = e ∨ K = f ∨ K = e' ∨ K = f')
    (hef : e ≠ f) (hef' : e ≠ f') (hfe' : f ≠ e') (hff' : f ≠ f') (he'f' : e' ≠ f')
    (hnef : ((e : Set E) ∩ (f : Set E)).Nonempty)
    (hnf'e : ((f' : Set E) ∩ (e : Set E)).Nonempty)
    (hdee' : Disjoint (e : Set E) (e' : Set E)) (hdff' : Disjoint (f : Set E) (f' : Set E))
    (he : e ∈ 𝒮[H, C, a₁, a₂]) (he' : e' ∈ 𝒟[H, C, a₁, a₂, w]) (hf' : f' ∈ 𝒟[H, C, a₁, a₂, w])
    (hf : f ∈ 𝒟[H, C, a₁, a₂, w]) :
    Nat.card {G : Face H // G.rank = 4 ∧ w ∈ (G : Set E)} = 8 := by
  obtain ⟨-, nO, nDd, nB, -⟩ := squareCut_counts_of_discarded hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C
    ha₂C hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hquad hall hef hef' hfe' hff' he'f' hnef hnf'e hdee'
    hdff' he he' hf' hf
  rw [squareCut_natCard_facets_mem_w_eq hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁
    hwR₂ ha₁R₂ ha₂R₁ hVH hquad, nO, nDd, nB]

end Setting

end PolytopeSet

end KalaiD5
