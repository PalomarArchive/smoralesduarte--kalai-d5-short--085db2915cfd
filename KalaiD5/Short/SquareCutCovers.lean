module

public import KalaiD5.Short.CoverSeven
public import KalaiD5.Short.SquareCutApices
public import KalaiD5.Short.SquareCutCorners
public import KalaiD5.Short.SquareCutCoversBasic
public import KalaiD5.Short.SquareCutOpposite
public import KalaiD5.LocalGeometry.CoverPairsStrict

@[expose] public section

/-!
# Twelve covering pairs in the square-cut setting; `coverFacetPairs H ≥ 24`

Blueprint node `lem:square-cut-covers`; manuscript `kalai_d5_reduced.tex` L290–L293.

The helpers `PolytopeSet.two_mul_natCard_le_coverFacetPairs` (unordered pairs of distinct covering
facets give twice as many ordered pairs in `coverFacetPairs H`) and
`PolytopeSet.exists_disjoint_edge_of_ncard_eq_four` (every edge of a quadrilateral has a disjoint
opposite edge) are in `KalaiD5/Short/SquareCutCoversBasic.lean`, which this file imports.

* `PolytopeSet.twenty_four_le_coverFacetPairs_of_squareCut` (the lemma, general four-polytope, no
  dimension five): in the setting (SC) with (SC2) the twelve pairs
  (α) `{Rᵢ, Z}`, `{Rᵢ, Z'}`, (β) `{R₁, W₂(e)}`, `{R₂, W₁(e)}` for a discarded edge `e` and
  (γ) `{Y_e, W₁(ē)}`, `{Y_e, W₂(ē)}` for an edge `e` that is not discarded, are pairwise distinct
  and cover `V(H)`, so `24 ≤ coverFacetPairs H`.
* `CentralAt.twenty_four_le_natCard_isStrictlyAntipodal_of_natCard_facets_le_seven` (dimension
  five): under (Q) with `f₃(F) ≤ 7` the face `F` has at least `24` ordered strictly antipodal pairs,
  from the previous theorem for an intrinsic polar of `F`
  (`coverFacetPairs_le_natCard_isStrictlyAntipodal_of_combEquiv_polar`).
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {H : Set E}

/-- A vertex of a face `G` of `H` is a vertex of `H` lying in `G`. -/
private theorem mem_extremePoints_face_iff'' {G : Face H} {x : E} :
    x ∈ extremePoints ℝ (G : Set E) ↔ x ∈ (G : Set E) ∧ x ∈ extremePoints ℝ H := by
  have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ H :=
    G.isFaceOf.extremePoints_eq
  rw [h]
  rfl

/-! ### The twelve pairs -/

/-- Two edges `e, e'` of `C` with `V(e) ∪ S = V(e') ∪ S'`, where `S, S'` contain no vertex of `C`,
are equal: `V(e) = (V(e) ∪ S) ∩ V(C)`, and faces of equal rank with equal vertex sets coincide. -/
private theorem eq_of_union_eq_of_edges (hH : PolytopeSet H) {C e e' : Face H} {S S' : Set E}
    (he2 : e.rank = 2) (he'2 : e'.rank = 2) (heC : e ≤ C) (he'C : e' ≤ C)
    (hS : ∀ x ∈ S, x ∉ (C : Set E)) (hS' : ∀ x ∈ S', x ∉ (C : Set E))
    (h : extremePoints ℝ (e : Set E) ∪ S = extremePoints ℝ (e' : Set E) ∪ S') : e = e' := by
  refine eq_of_extremePoints_eq_of_rank_eq hH (by rw [he2, he'2]) ?_
  ext x
  constructor
  · intro hx
    have : x ∈ extremePoints ℝ (e' : Set E) ∪ S' := h ▸ Or.inl hx
    exact this.resolve_right fun hxS ↦ hS' x hxS (heC (extremePoints_subset hx))
  · intro hx
    have : x ∈ extremePoints ℝ (e : Set E) ∪ S := h ▸ Or.inl hx
    exact this.resolve_right fun hxS ↦ hS x hxS (he'C (extremePoints_subset hx))

/-- **Twelve covering pairs, `coverFacetPairs H ≥ 24`** (`lem:square-cut-covers`; manuscript
L290–L293). Let `H` be a four-polytope with seven vertices, two-face excess `1`, facets with at most
five vertices (SC1) and every vertex outside at least three facets (SC2). Then
`24 ≤ coverFacetPairs H`: with the labels `C, R₁, R₂, a₁, a₂, w` of `exists_squareCut_labels`, the
facets `Z ≠ Z'` through `a₁, a₂, w` (`squareCut_exists_two_facets_apices`), `W₁(e), W₂(e)` for a
discarded edge `e` (`squareCut_isFacetVertexSet_of_discarded`) and `Y_e` for an edge that is not
discarded, the twelve unordered pairs
* (α) `{Rᵢ, Z}`, `{Rᵢ, Z'}` (four),
* (β) `{R₁, W₂(e)}`, `{R₂, W₁(e)}` for `e` discarded,
* (γ) `{Y_e, W₁(ē)}`, `{Y_e, W₂(ē)}` for `e` not discarded, with `ē` the opposite edge, discarded by
  `squareCut_opposite_discarded`,

each cover `V(H) = V(C) ∪ {a₁, a₂, w}` and are pairwise distinct, so give `24` ordered pairs. -/
theorem twenty_four_le_coverFacetPairs_of_squareCut (hH : PolytopeSet H)
    (h4 : finrank ℝ (vectorSpan ℝ H) = 4) (h7 : (extremePoints ℝ H).ncard = 7)
    (hD : twoFaceExcess H = 1)
    (hSC1 : ∀ G : Face H, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5)
    (hSC2 : ∀ y ∈ extremePoints ℝ H, 3 ≤ Nat.card {G : Face H // G.rank = 4 ∧ y ∉ (G : Set E)}) :
    24 ≤ coverFacetPairs H := by
  classical
  have := hH.finite_face
  obtain ⟨C, R₁, R₂, a₁, a₂, w, ⟨hC3, hC4, -⟩, ⟨hR₁, hR₂, hne, hCR₁, hCR₂, -, hcov⟩,
    ⟨ha₁, ha₂, hwH, ha₁C, ha₂C⟩, ⟨hV₁, hV₂⟩, ⟨h12, ha₁R₂, ha₂R₁, hwR₁, hwR₂⟩, hVH⟩ :=
    exists_squareCut_labels hH h4 h7 hD hSC1
  have hw3 := hSC2 w hwH
  have ha₁3 := hSC2 a₁ ha₁
  have hwC : w ∉ (C : Set E) := fun h ↦ hwR₁ (hCR₁ h)
  have ha₁R₁ : a₁ ∈ (R₁ : Set E) := extremePoints_subset (hV₁ ▸ mem_insert _ _)
  have ha₂R₂ : a₂ ∈ (R₂ : Set E) := extremePoints_subset (hV₂ ▸ mem_insert _ _)
  obtain ⟨Z, Z', hZ4, hZ'4, hZZ', hZa₁, hZa₂, hZw, hZ'a₁, hZ'a₂, hZ'w, -⟩ :=
    squareCut_exists_two_facets_apices hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁
      hwR₂ ha₁R₂ ha₂R₁ hVH hw3 ha₁3 hC4
  have ha₂w : a₂ ≠ w := fun h ↦ hwR₂ (h ▸ ha₂R₂)
  have ha₁w : a₁ ≠ w := fun h ↦ hwR₁ (h ▸ ha₁R₁)
  have hnotC : ∀ x ∈ ({a₁, a₂, w} : Set E), x ∉ (C : Set E) := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    exacts [ha₁C, ha₂C, hwC]
  -- the labels as functions of a Boolean
  obtain ⟨ap, hap₀, hap₁⟩ : ∃ ap : Bool → E, ap false = a₁ ∧ ap true = a₂ :=
    ⟨fun b ↦ cond b a₂ a₁, rfl, rfl⟩
  obtain ⟨Rf, hRf₀, hRf₁⟩ : ∃ Rf : Bool → Face H, Rf false = R₁ ∧ Rf true = R₂ :=
    ⟨fun b ↦ cond b R₂ R₁, rfl, rfl⟩
  obtain ⟨Zf, hZf₀, hZf₁⟩ : ∃ Zf : Bool → Face H, Zf false = Z ∧ Zf true = Z' :=
    ⟨fun b ↦ cond b Z' Z, rfl, rfl⟩
  have hapH : ∀ b, ap b ∈ extremePoints ℝ H := by
    intro b
    cases b
    · rw [hap₀]; exact ha₁
    · rw [hap₁]; exact ha₂
  have hapC : ∀ b, ap b ∉ (C : Set E) := by
    intro b
    cases b
    · rw [hap₀]; exact ha₁C
    · rw [hap₁]; exact ha₂C
  have hapw : ∀ b, ap b ≠ w := by
    intro b
    cases b
    · rw [hap₀]; exact ha₁w
    · rw [hap₁]; exact ha₂w
  have hapinj : ∀ b b', ap b = ap b' → b = b' := by
    intro b b' h
    cases b <;> cases b' <;> simp only [hap₀, hap₁] at h <;>
      first | rfl | exact absurd h h12 | exact absurd h.symm h12
  have hR4 : ∀ b, (Rf b).rank = 4 := by
    intro b; cases b
    · rw [hRf₀]; exact hR₁
    · rw [hRf₁]; exact hR₂
  have hRa : ∀ j k, ap k ∈ (Rf j : Set E) ↔ k = j := by
    intro j k
    cases j <;> cases k <;> simp [hRf₀, hRf₁, hap₀, hap₁, ha₁R₁, ha₂R₂, ha₁R₂, ha₂R₁]
  have hRw : ∀ j, w ∉ (Rf j : Set E) := by
    intro j; cases j
    · rw [hRf₀]; exact hwR₁
    · rw [hRf₁]; exact hwR₂
  have hRinj : ∀ j j', Rf j = Rf j' → j = j' := by
    intro j j' h
    cases j <;> cases j' <;> simp only [hRf₀, hRf₁] at h <;>
      first | rfl | exact absurd h hne | exact absurd h.symm hne
  have hZ4 : ∀ b, (Zf b).rank = 4 := by
    intro b; cases b
    · rw [hZf₀]; exact hZ4
    · rw [hZf₁]; exact hZ'4
  have hZa : ∀ b k, ap k ∈ (Zf b : Set E) := by
    intro b k
    cases b <;> cases k <;> simp [hZf₀, hZf₁, hap₀, hap₁, hZa₁, hZa₂, hZ'a₁, hZ'a₂]
  have hZw : ∀ b, w ∈ (Zf b : Set E) := by
    intro b; cases b
    · rw [hZf₀]; exact hZw
    · rw [hZf₁]; exact hZ'w
  have hZinj : ∀ b b', Zf b = Zf b' → b = b' := by
    intro b b' h
    cases b <;> cases b' <;> simp only [hZf₀, hZf₁] at h <;>
      first | rfl | exact absurd h hZZ' | exact absurd h.symm hZZ'
  -- discarded edges, the facets `W`, `Y` and the opposite edges
  obtain ⟨disc, hdisc⟩ : ∃ disc : Face H → Prop, ∀ e, disc e ↔
      (¬IsFacetVertexSet H (extremePoints ℝ (e : Set E) ∪ {a₁, a₂}) ∧
        ¬IsFacetVertexSet H (extremePoints ℝ (e : Set E) ∪ {a₁, a₂, w})) :=
    ⟨_, fun _ ↦ Iff.rfl⟩
  have hWex : ∀ e : {K : Face H // K.rank = 2 ∧ K ≤ C}, ∃ f : Bool → Face H, disc e.1 →
      ∀ k, (f k).rank = 4 ∧
        extremePoints ℝ (f k : Set E) = extremePoints ℝ (e.1 : Set E) ∪ {ap k, w} := by
    intro e
    by_cases he : disc e.1
    · obtain ⟨⟨G₁, hG₁, hG₁V⟩, ⟨G₂, hG₂, hG₂V⟩⟩ := squareCut_isFacetVertexSet_of_discarded hH h4
        hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH e.2.1 e.2.2
        ((hdisc _).1 he).1 ((hdisc _).1 he).2
      refine ⟨fun k ↦ cond k G₂ G₁, fun _ k ↦ ?_⟩
      cases k
      · simp only [Bool.cond_false, hap₀]; exact ⟨hG₁, hG₁V⟩
      · simp only [Bool.cond_true, hap₁]; exact ⟨hG₂, hG₂V⟩
    · exact ⟨fun _ ↦ C, fun h ↦ absurd h he⟩
  choose W hW using hWex
  have hYex : ∀ e : {K : Face H // K.rank = 2 ∧ K ≤ C}, ∃ G : Face H, ¬disc e.1 →
      G.rank = 4 ∧ (extremePoints ℝ (G : Set E) = extremePoints ℝ (e.1 : Set E) ∪ {a₁, a₂} ∨
        extremePoints ℝ (G : Set E) = extremePoints ℝ (e.1 : Set E) ∪ {a₁, a₂, w}) := by
    intro e
    by_cases he : disc e.1
    · exact ⟨C, fun h ↦ absurd he h⟩
    · rw [hdisc, not_and_or, not_not, not_not] at he
      rcases he with ⟨G, hG, hGV⟩ | ⟨G, hG, hGV⟩
      · exact ⟨G, fun _ ↦ ⟨hG, Or.inl hGV⟩⟩
      · exact ⟨G, fun _ ↦ ⟨hG, Or.inr hGV⟩⟩
  choose Yf hYf using hYex
  have hoex : ∀ e : {K : Face H // K.rank = 2 ∧ K ≤ C}, ∃ e' : {K : Face H // K.rank = 2 ∧ K ≤ C},
      Disjoint (e.1 : Set E) (e'.1 : Set E) ∧
        extremePoints ℝ (e.1 : Set E) ∪ extremePoints ℝ (e'.1 : Set E) =
          extremePoints ℝ (C : Set E) := by
    intro e
    obtain ⟨e', h2, hC', hd, hu⟩ := exists_disjoint_edge_of_ncard_eq_four hH hC3 hC4 e.2.1 e.2.2
    exact ⟨⟨e', h2, hC'⟩, hd, hu⟩
  choose opp hopp using hoex
  have hoppdisc : ∀ e : {K : Face H // K.rank = 2 ∧ K ≤ C}, ¬disc e.1 → disc (opp e).1 := by
    intro e he
    rw [hdisc] at he ⊢
    rw [not_and_or, not_not, not_not] at he
    exact squareCut_opposite_discarded hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂
      ha₁R₂ ha₂R₁ hVH hw3 ha₁3 hC4 e.2.1 (opp e).2.1 e.2.2 (opp e).2.2 (hopp e).1 he
  -- membership facts
  have hmemV : ∀ (G : Face H) (x : E), x ∈ extremePoints ℝ H →
      (x ∈ (G : Set E) ↔ x ∈ extremePoints ℝ (G : Set E)) := fun G x hx ↦
    ⟨fun h ↦ mem_extremePoints_face_iff''.2 ⟨h, hx⟩, fun h ↦ extremePoints_subset h⟩
  have hVHcases : ∀ v ∈ extremePoints ℝ H,
      v ∈ extremePoints ℝ (C : Set E) ∨ v = a₁ ∨ v = a₂ ∨ v = w := by
    intro v hv
    rw [hVH] at hv
    rcases hv with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa using h)
  have hCRf : ∀ j, C ≤ Rf j := by
    intro j; cases j
    · rw [hRf₀]; exact hCR₁
    · rw [hRf₁]; exact hCR₂
  have hWa : ∀ (e : {K : Face H // K.rank = 2 ∧ K ≤ C}), disc e.1 → ∀ k k',
      ap k' ∈ (W e k : Set E) ↔ k' = k := by
    intro e he k k'
    rw [hmemV _ _ (hapH k'), (hW e he k).2]
    constructor
    · rintro (h | h | h)
      · exact absurd (e.2.2 (extremePoints_subset h)) (hapC k')
      · exact hapinj _ _ h
      · exact absurd (Set.mem_singleton_iff.1 h) (hapw k')
    · rintro rfl
      exact Or.inr (Or.inl rfl)
  have hWm : ∀ (e : {K : Face H // K.rank = 2 ∧ K ≤ C}), disc e.1 → ∀ k x,
      (x ∈ extremePoints ℝ (e.1 : Set E) ∨ x = ap k ∨ x = w) → x ∈ (W e k : Set E) := by
    intro e he k x hx
    refine extremePoints_subset (by
      rw [(hW e he k).2]
      rcases hx with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h))
  have hWw : ∀ (e : {K : Face H // K.rank = 2 ∧ K ≤ C}), disc e.1 → ∀ k, w ∈ (W e k : Set E) :=
    fun e he k ↦ hWm e he k w (Or.inr (Or.inr rfl))
  have hWedge : ∀ (e e' : {K : Face H // K.rank = 2 ∧ K ≤ C}), disc e.1 → disc e'.1 → ∀ k k',
      W e k = W e' k' → e = e' := by
    intro e e' he he' k k' h
    refine Subtype.ext (eq_of_union_eq_of_edges hH e.2.1 e'.2.1 e.2.2 e'.2.2
      (S := {ap k, w}) (S' := {ap k', w}) ?_ ?_ ?_)
    · rintro x (rfl | rfl)
      exacts [hapC k, hwC]
    · rintro x (rfl | rfl)
      exacts [hapC k', hwC]
    · rw [← (hW e he k).2, ← (hW e' he' k').2, h]
  have hYa : ∀ (e : {K : Face H // K.rank = 2 ∧ K ≤ C}), ¬disc e.1 → ∀ k,
      ap k ∈ (Yf e : Set E) := by
    intro e he k
    refine extremePoints_subset (𝕜 := ℝ) ?_
    rcases (hYf e he).2 with h | h <;> rw [h] <;> cases k <;> simp [hap₀, hap₁]
  have hYm : ∀ (e : {K : Face H // K.rank = 2 ∧ K ≤ C}), ¬disc e.1 → ∀ x,
      x ∈ extremePoints ℝ (e.1 : Set E) → x ∈ (Yf e : Set E) := by
    intro e he x hx
    refine extremePoints_subset (𝕜 := ℝ) ?_
    rcases (hYf e he).2 with h | h <;> rw [h] <;> exact Or.inl hx
  have hYedge : ∀ (e e' : {K : Face H // K.rank = 2 ∧ K ≤ C}), ¬disc e.1 → ¬disc e'.1 →
      Yf e = Yf e' → e = e' := by
    intro e e' he he' h
    have h' : extremePoints ℝ (Yf e : Set E) = extremePoints ℝ (Yf e' : Set E) := by rw [h]
    have hS1 : ∀ x ∈ ({a₁, a₂} : Set E), x ∉ (C : Set E) := fun x hx ↦
      hnotC x (by rcases hx with rfl | hx; exacts [Or.inl rfl, Or.inr (Or.inl hx)])
    refine Subtype.ext ?_
    rcases (hYf e he).2 with h1 | h1 <;> rcases (hYf e' he').2 with h2 | h2 <;> rw [h1, h2] at h'
    · exact eq_of_union_eq_of_edges hH e.2.1 e'.2.1 e.2.2 e'.2.2 hS1 hS1 h'
    · exact eq_of_union_eq_of_edges hH e.2.1 e'.2.1 e.2.2 e'.2.2 hS1 hnotC h'
    · exact eq_of_union_eq_of_edges hH e.2.1 e'.2.1 e.2.2 e'.2.2 hnotC hS1 h'
    · exact eq_of_union_eq_of_edges hH e.2.1 e'.2.1 e.2.2 e'.2.2 hnotC hnotC h'
  have hapsplit : ∀ b k : Bool, b = k ∨ b = !k := by decide
  have hnot : ∀ b : Bool, (!b) = b → False := by decide
  -- the twelve pairs, indexed by `Bool × Bool ⊕ Ed × Bool`
  obtain ⟨q, hqα, hqβ, hqγ⟩ : ∃ q : (Bool × Bool) ⊕ ({K : Face H // K.rank = 2 ∧ K ≤ C} × Bool) →
      Face H × Face H, (∀ j z, q (Sum.inl (j, z)) = (Rf j, Zf z)) ∧
      (∀ e k, disc e.1 → q (Sum.inr (e, k)) = (Rf k, W e (!k))) ∧
      (∀ e k, ¬disc e.1 → q (Sum.inr (e, k)) = (Yf e, W (opp e) k)) :=
    ⟨Sum.elim (fun p ↦ (Rf p.1, Zf p.2)) (fun p ↦ if disc p.1.1 then (Rf p.2, W p.1 (!p.2))
      else (Yf p.1, W (opp p.1) p.2)), fun _ _ ↦ rfl, fun e k hd ↦ by simp [hd],
      fun e k hd ↦ by simp [hd]⟩
  have hcard : Nat.card ((Bool × Bool) ⊕ ({K : Face H // K.rank = 2 ∧ K ≤ C} × Bool)) = 12 := by
    have hE : Nat.card {K : Face H // K.rank = 2 ∧ K ≤ C} = 4 := by
      rw [← ncard_edges_eq_four hH hC3 hC4, ← Nat.card_coe_set_eq]; rfl
    rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, hE]
    simp
  -- invariants of the two members of each pair
  have hq1 : ∀ i, w ∉ ((q i).1 : Set E) ∨ ∀ b, ap b ∈ ((q i).1 : Set E) := by
    rintro (⟨j, z⟩ | ⟨e, k⟩)
    · rw [hqα]; exact Or.inl (hRw j)
    · by_cases hd : disc e.1
      · rw [hqβ e k hd]; exact Or.inl (hRw k)
      · rw [hqγ e k hd]; exact Or.inr (hYa e hd)
  have hq2w : ∀ i, w ∈ ((q i).2 : Set E) := by
    rintro (⟨j, z⟩ | ⟨e, k⟩)
    · rw [hqα]; exact hZw z
    · by_cases hd : disc e.1
      · rw [hqβ e k hd]; exact hWw e hd _
      · rw [hqγ e k hd]; exact hWw _ (hoppdisc e hd) _
  have hq2 : ∀ i, w ∉ ((q i).1 : Set E) ∨ ∃ b, ap b ∉ ((q i).2 : Set E) := by
    rintro (⟨j, z⟩ | ⟨e, k⟩)
    · rw [hqα]; exact Or.inl (hRw j)
    · by_cases hd : disc e.1
      · rw [hqβ e k hd]; exact Or.inl (hRw k)
      · rw [hqγ e k hd]
        exact Or.inr ⟨!k, fun h ↦ hnot k ((hWa _ (hoppdisc e hd) _ _).1 h)⟩
  have hswap : ∀ i i', (q i).1 = (q i').2 → (q i).2 = (q i').1 → False := by
    intro i i' h1 h2
    rcases hq2 i with h | ⟨b, hb⟩
    · exact h (by rw [h1]; exact hq2w i')
    · rcases hq1 i' with h' | h'
      · exact h' (by rw [← h2]; exact hq2w i)
      · exact hb (by rw [h2]; exact h' b)
  -- pairs of different types are different
  have hαβ : ∀ j z e k, disc e.1 → q (Sum.inl (j, z)) ≠ q (Sum.inr (e, k)) := by
    intro j z e k hd h
    rw [hqα, hqβ e k hd] at h
    have h2 : Zf z = W e (!k) := (Prod.ext_iff.1 h).2
    exact hnot k ((hWa e hd (!k) k).1 (by rw [← h2]; exact hZa z k)).symm
  have hRY : ∀ j e, ¬disc e.1 → Rf j ≠ Yf e := by
    intro j e hd h
    have : ap (!j) ∈ (Rf j : Set E) := by rw [h]; exact hYa e hd _
    exact hnot j ((hRa j (!j)).1 this)
  have hαγ : ∀ j z e k, ¬disc e.1 → q (Sum.inl (j, z)) ≠ q (Sum.inr (e, k)) := by
    intro j z e k hd h
    rw [hqα, hqγ e k hd] at h
    exact hRY j e hd (Prod.ext_iff.1 h).1
  have hβγ : ∀ e k e' k', disc e.1 → ¬disc e'.1 → q (Sum.inr (e, k)) ≠ q (Sum.inr (e', k')) := by
    intro e k e' k' hd hd' h
    rw [hqβ e k hd, hqγ e' k' hd'] at h
    exact hRY k e' hd' (Prod.ext_iff.1 h).1
  refine le_trans (by omega) (two_mul_natCard_le_coverFacetPairs hH q ?_ ?_ ?_ ?_)
  · -- ranks
    rintro (⟨j, z⟩ | ⟨e, k⟩)
    · rw [hqα]; exact ⟨hR4 j, hZ4 z⟩
    · by_cases hd : disc e.1
      · rw [hqβ e k hd]; exact ⟨hR4 k, (hW e hd _).1⟩
      · rw [hqγ e k hd]; exact ⟨(hYf e hd).1, (hW (opp e) (hoppdisc e hd) k).1⟩
  · -- covering
    rintro (⟨j, z⟩ | ⟨e, k⟩) v hv
    · rw [hqα]
      dsimp only
      rcases hVHcases v hv with h | rfl | rfl | rfl
      · exact Or.inl (hCRf j (extremePoints_subset (𝕜 := ℝ) h))
      · right; have := hZa z false; rwa [hap₀] at this
      · right; have := hZa z true; rwa [hap₁] at this
      · exact Or.inr (hZw z)
    · by_cases hd : disc e.1
      · rw [hqβ e k hd]
        dsimp only
        have hk : ∀ b, ap b ∈ (Rf k : Set E) ∨ ap b ∈ (W e (!k) : Set E) := by
          intro b
          rcases hapsplit b k with rfl | rfl
          · exact Or.inl ((hRa _ _).2 rfl)
          · exact Or.inr ((hWa e hd _ _).2 rfl)
        rcases hVHcases v hv with h | rfl | rfl | rfl
        · exact Or.inl (hCRf k (extremePoints_subset (𝕜 := ℝ) h))
        · have := hk false; rwa [hap₀] at this
        · have := hk true; rwa [hap₁] at this
        · exact Or.inr (hWw e hd _)
      · rw [hqγ e k hd]
        dsimp only
        have hod := hoppdisc e hd
        rcases hVHcases v hv with h | rfl | rfl | rfl
        · rw [← (hopp e).2] at h
          rcases h with h | h
          · exact Or.inl (hYm e hd v h)
          · exact Or.inr (hWm _ hod k v (Or.inl h))
        · left; have := hYa e hd false; rwa [hap₀] at this
        · left; have := hYa e hd true; rwa [hap₁] at this
        · exact Or.inr (hWw _ hod k)
  · -- the members of a pair differ
    rintro (⟨j, z⟩ | ⟨e, k⟩)
    · rw [hqα]
      intro h
      exact hRw j (by have h' : Rf j = Zf z := h; rw [h']; exact hZw z)
    · by_cases hd : disc e.1
      · rw [hqβ e k hd]
        intro h
        exact hRw k (by have h' : Rf k = W e (!k) := h; rw [h']; exact hWw e hd _)
      · rw [hqγ e k hd]
        intro h
        have h' : Yf e = W (opp e) k := h
        exact hnot k ((hWa _ (hoppdisc e hd) _ _).1 (by rw [← h']; exact hYa e hd _))
  · -- injectivity
    rintro i i' (h | ⟨h1, h2⟩)
    · revert h
      rcases i with ⟨j, z⟩ | ⟨e, k⟩ <;> rcases i' with ⟨j', z'⟩ | ⟨e', k'⟩ <;> intro h
      · rw [hqα, hqα] at h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        rw [hRinj _ _ h1, hZinj _ _ h2]
      · by_cases hd : disc e'.1
        · exact (hαβ j z e' k' hd h).elim
        · exact (hαγ j z e' k' hd h).elim
      · by_cases hd : disc e.1
        · exact (hαβ j' z' e k hd h.symm).elim
        · exact (hαγ j' z' e k hd h.symm).elim
      · by_cases hd : disc e.1 <;> by_cases hd' : disc e'.1
        · rw [hqβ e k hd, hqβ e' k' hd'] at h
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
          have hk := hRinj _ _ h1
          subst hk
          rw [hWedge e e' hd hd' _ _ h2]
        · exact (hβγ e k e' k' hd hd' h).elim
        · exact (hβγ e' k' e k hd' hd h.symm).elim
        · rw [hqγ e k hd, hqγ e' k' hd'] at h
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
          have he := hYedge e e' hd hd' h1
          subst he
          have h2' : W (opp e) k = W (opp e) k' := h2
          have : ap k ∈ (W (opp e) k' : Set E) := by
            rw [← h2']; exact (hWa _ (hoppdisc e hd) k k).2 rfl
          rw [(hWa _ (hoppdisc e hd) k' k).1 this]
    · exact (hswap i i' h1 h2).elim

end PolytopeSet

namespace CentralAt

variable {P : Set E} [FiniteDimensional ℝ E]

/-- **Twelve covering pairs, dimension five** (`lem:square-cut-covers`, last assertion): under (H)
and (Q) (`F` a full facet of `P` with `z(F) = flagDefect F = 1`) with at most seven facets, `F` has
at least `24` ordered strictly antipodal pairs. An intrinsic polar `Y` of `F` (`dim F = 4`)
satisfies (SC) and (SC2) (`squareCut_setting_of_natCard_facets_le_seven`), so
`24 ≤ coverFacetPairs Y` (`twenty_four_le_coverFacetPairs_of_squareCut`), and the covering pairs of
facets of `Y` are at most the strictly antipodal pairs of `F`
(`coverFacetPairs_le_natCard_isStrictlyAntipodal_of_combEquiv_polar`). -/
theorem twenty_four_le_natCard_isStrictlyAntipodal_of_natCard_facets_le_seven
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) {F : Face P} (hF : IsFullFacet F)
    (hz : flagDefect (F : Set E) = 1) (h7 : Nat.card {K : Face (F : Set E) // K.rank = 4} ≤ 7) :
    24 ≤ Nat.card {p : E × E // IsStrictlyAntipodal (F : Set E) p.1 p.2} := by
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have hdim : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) (by rw [hF.1, h5])
  obtain ⟨Y, hY⟩ := hFP.exists_isIntrinsicPolar hdim
  obtain ⟨-, h7', hYdim, hYD, hSC1, hSC2⟩ :=
    squareCut_setting_of_natCard_facets_le_seven hP hfull hc h5 hnH h243 hF hz h7 hY
  have h24 := PolytopeSet.twenty_four_le_coverFacetPairs_of_squareCut hY.polytopeSet hYdim h7' hYD
    hSC1 hSC2
  have := hY.finiteDimensional
  have hW := (hY.finrank_eq hFP).1
  exact h24.trans (coverFacetPairs_le_natCard_isStrictlyAntipodal_of_combEquiv_polar
    hY.polytopeSet hY.core (hW.trans hdim) hFP hY.combEquiv_polar)

end CentralAt

end KalaiD5
