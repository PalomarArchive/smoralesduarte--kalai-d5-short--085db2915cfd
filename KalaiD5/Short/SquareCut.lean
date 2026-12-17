module

public import KalaiD5.Short.CoverApices
public import KalaiD5.Short.CoverSquarePyramid
public import KalaiD5.LocalGeometry.PairedSquareStructureAux

@[expose] public section

/-!
# The square-cut setting and the vertex sets of the facets, Steps 1–2

Blueprint node `lem:square-cut` (setting (SC), Steps 1–2); manuscript `kalai_d5_reduced.tex`
L283–L288.

Let `H` be a polytope of dimension four in a real vector space with seven vertices and two-face
excess `D(H) = 1`, all of whose facets have at most five vertices (setting (SC0), (SC1)). Faces of
rank `3` are the two-faces and faces of rank `4` the facets.

* `PolytopeSet.exists_squareCut_labels`: the quadrilateral `C`, the two facets `R₁ ≠ R₂` through it,
  square pyramids with apices `a₁ ≠ a₂`, and the seventh vertex `w`, with
  `V(H) = V(C) ∪ {a₁, a₂, w}` (`PolytopeSet.exists_square_of_twoFaceExcess_eq_one`,
  `PolytopeSet.exists_two_facets_inter_eq_of_rank_eq_three`,
  `PolytopeSet.squarePyramid_of_twoFaceExcess_eq_one`,
  `PolytopeSet.apex_ne_and_notMem_of_squarePyramids`).
* Step 1, `PolytopeSet.extremePoints_facet_eq_of_notMem_of_squareCut`: a facet `G ∉ {R₁, R₂}` missing
  `w` has `V(G) = V(D) ∪ {a₁, a₂}` for the edge `D = G ∩ C` of `C`.
* Step 2, `PolytopeSet.extremePoints_facet_eq_of_mem_of_squareCut`: a facet `G ∋ w` has
  `D = G ∩ C` an edge or a vertex of `C` and `V(G)` one of `V(D) ∪ {a₁, w}`, `V(D) ∪ {a₂, w}`,
  `V(D) ∪ {a₁, a₂, w}` (the first two only for an edge).

No dimension five and no central symmetry is used; (SC2) is not needed.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {H : Set E}

/-- A vertex of a face `G` of `H` is a vertex of `H` lying in `G`. -/
private theorem mem_extremePoints_face {G : Face H} {w : E} :
    w ∈ extremePoints ℝ (G : Set E) ↔ w ∈ (G : Set E) ∧ w ∈ extremePoints ℝ H := by
  have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ H :=
    G.isFaceOf.extremePoints_eq
  rw [h]
  rfl

/-! ### Counting lemmas on sets -/

/-- A face of rank at most `2` has exactly `rank` vertices. -/
theorem ncard_extremePoints_eq_rank_of_rank_le_two (hH : PolytopeSet H) (K : Face H)
    (hK : K.rank ≤ 2) : (extremePoints ℝ (K : Set E)).ncard = K.rank := by
  rcases (show K.rank = 0 ∨ K.rank = 1 ∨ K.rank = 2 by omega) with h | h | h
  · rw [(Face.rank_eq_zero_iff K).1 h, extremePoints_empty, ncard_empty, h]
  · obtain ⟨v, -, hv⟩ := (Face.rank_eq_one_iff hH K).1 h
    rw [hv, extremePoints_singleton, ncard_singleton, h]
  · obtain ⟨v, -, w, -, hvw, hvw'⟩ := (Face.rank_eq_two_iff hH K).1 h
    rw [hvw', extremePoints_segment, ncard_pair hvw, h]

omit [AddCommGroup E] [Module ℝ E] in
/-- Counting the vertices of a facet through the seventh vertex `w`: `X` has at least four elements,
contains `w`, is covered by `Y ∪ {a₁, a₂, w}` and contains `Y`, where `Y` has at most two elements
and is disjoint from `a₁, a₂, w`. -/
theorem squareCut_count_mem {X Y : Set E} {a₁ a₂ w : E} (hfin : X.Finite) (hYX : Y ⊆ X)
    (hX : X ⊆ Y ∪ {a₁, a₂, w}) (h₁ : a₁ ∉ Y) (h₂ : a₂ ∉ Y) (hw : w ∉ Y) (h12 : a₁ ≠ a₂)
    (h1w : a₁ ≠ w) (h2w : a₂ ≠ w) (hwX : w ∈ X) (h4 : 4 ≤ X.ncard) (hY : Y.ncard ≤ 2) :
    (Y.ncard = 2 ∧ (X = Y ∪ {a₁, w} ∨ X = Y ∪ {a₂, w} ∨ X = Y ∪ {a₁, a₂, w})) ∨
      (Y.ncard = 1 ∧ X = Y ∪ {a₁, a₂, w}) := by
  have hYfin : Y.Finite := hfin.subset hYX
  have hdisj : ∀ S : Set E, S ⊆ {a₁, a₂, w} → Disjoint Y S := fun S hS ↦
    disjoint_left.2 fun y hy hyS ↦ by
      rcases hS hyS with rfl | rfl | rfl
      exacts [h₁ hy, h₂ hy, hw hy]
  by_cases ha₁ : a₁ ∈ X <;> by_cases ha₂ : a₂ ∈ X
  · have hXeq : X = Y ∪ {a₁, a₂, w} := Subset.antisymm hX
      (union_subset hYX (insert_subset ha₁ (insert_subset ha₂ (singleton_subset_iff.2 hwX))))
    have := ncard_union_eq (hdisj {a₁, a₂, w} subset_rfl) hYfin (toFinite {a₁, a₂, w})
    rw [ncard_insert_of_notMem (by simp [h12, h1w]), ncard_pair h2w, ← hXeq] at this
    by_cases hY2 : Y.ncard = 2
    · exact Or.inl ⟨hY2, Or.inr (Or.inr hXeq)⟩
    · exact Or.inr ⟨by omega, hXeq⟩
  · have hXeq : X = Y ∪ {a₁, w} := by
      refine Subset.antisymm (fun x hx ↦ ?_)
        (union_subset hYX (insert_subset ha₁ (singleton_subset_iff.2 hwX)))
      rcases hX hx with hx' | rfl | rfl | rfl
      · exact Or.inl hx'
      · exact Or.inr (Or.inl rfl)
      · exact absurd hx ha₂
      · exact Or.inr (Or.inr rfl)
    have := ncard_union_eq (hdisj {a₁, w} (by intro x hx; rcases hx with rfl | rfl <;> simp))
      hYfin (toFinite {a₁, w})
    rw [ncard_pair h1w, ← hXeq] at this
    exact Or.inl ⟨by omega, Or.inl hXeq⟩
  · have hXeq : X = Y ∪ {a₂, w} := by
      refine Subset.antisymm (fun x hx ↦ ?_)
        (union_subset hYX (insert_subset ha₂ (singleton_subset_iff.2 hwX)))
      rcases hX hx with hx' | rfl | rfl | rfl
      · exact Or.inl hx'
      · exact absurd hx ha₁
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have := ncard_union_eq (hdisj {a₂, w} (by intro x hx; rcases hx with rfl | rfl <;> simp))
      hYfin (toFinite {a₂, w})
    rw [ncard_pair h2w, ← hXeq] at this
    exact Or.inl ⟨by omega, Or.inr (Or.inl hXeq)⟩
  · exfalso
    have hXeq : X ⊆ Y ∪ {w} := by
      intro x hx
      rcases hX hx with hx' | rfl | rfl | rfl
      · exact Or.inl hx'
      · exact absurd hx ha₁
      · exact absurd hx ha₂
      · exact Or.inr rfl
    have := (ncard_le_ncard hXeq (hYfin.union (toFinite {w}))).trans (ncard_union_le _ _)
    rw [ncard_singleton] at this
    omega

/-! ### The labels -/

/-- **The labels of the setting (SC)** (`lem:square-cut`, `lem:cover-seven`(c)(d)): a four-polytope
`H` with seven vertices, two-face excess `1` and facets with at most five vertices has a
quadrilateral `C`, exactly two facets `R₁ ≠ R₂` through it, which are square pyramids on `C` with
apices `a₁ ≠ a₂`, and a seventh vertex `w` outside `R₁ ∪ R₂`, with
`V(H) = V(C) ∪ {a₁, a₂, w}`. -/
theorem exists_squareCut_labels (hH : PolytopeSet H) (h4 : finrank ℝ (vectorSpan ℝ H) = 4)
    (h7 : (extremePoints ℝ H).ncard = 7) (hD : twoFaceExcess H = 1)
    (hSC1 : ∀ G : Face H, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5) :
    ∃ (C R₁ R₂ : Face H) (a₁ a₂ w : E),
      (C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
        ∀ C' : Face H, C'.rank = 3 → C' ≠ C → (extremePoints ℝ (C' : Set E)).ncard = 3) ∧
      (R₁.rank = 4 ∧ R₂.rank = 4 ∧ R₁ ≠ R₂ ∧ C ≤ R₁ ∧ C ≤ R₂ ∧ (R₁ : Set E) ∩ R₂ = C ∧
        ∀ R : Face H, R.rank = 4 → C ≤ R → R = R₁ ∨ R = R₂) ∧
      (a₁ ∈ extremePoints ℝ H ∧ a₂ ∈ extremePoints ℝ H ∧ w ∈ extremePoints ℝ H ∧
        a₁ ∉ (C : Set E) ∧ a₂ ∉ (C : Set E)) ∧
      (extremePoints ℝ (R₁ : Set E) = insert a₁ (extremePoints ℝ (C : Set E)) ∧
        extremePoints ℝ (R₂ : Set E) = insert a₂ (extremePoints ℝ (C : Set E))) ∧
      (a₁ ≠ a₂ ∧ a₁ ∉ (R₂ : Set E) ∧ a₂ ∉ (R₁ : Set E) ∧ w ∉ (R₁ : Set E) ∧
        w ∉ (R₂ : Set E)) ∧
      extremePoints ℝ H = extremePoints ℝ (C : Set E) ∪ {a₁, a₂, w} := by
  obtain ⟨C, hC3, hC4, hCall⟩ := exists_square_of_twoFaceExcess_eq_one hH hD
  obtain ⟨R₁, R₂, hR₁, hR₂, hne, hCR₁, hCR₂, hinter, hcov⟩ :=
    exists_two_facets_inter_eq_of_rank_eq_three hH h4 C hC3
  obtain ⟨-, -, a₁, ha₁, ha₁C, hV₁, -⟩ :=
    squarePyramid_of_twoFaceExcess_eq_one hH hD hC3 hC4 hR₁ hCR₁ (Or.inl (hSC1 R₁ hR₁))
  obtain ⟨-, -, a₂, ha₂, ha₂C, hV₂, -⟩ :=
    squarePyramid_of_twoFaceExcess_eq_one hH hD hC3 hC4 hR₂ hCR₂ (Or.inl (hSC1 R₂ hR₂))
  obtain ⟨h12, ha₁R₂, ha₂R₁⟩ :=
    apex_ne_and_notMem_of_squarePyramids hH hne ha₁C ha₂C ha₁ ha₂ hV₁ hV₂
  have hCfin : (extremePoints ℝ (C : Set E)).Finite :=
    (C.isFaceOf.polytopeSet hH).extremePoints_finite
  have ha₁V : a₁ ∉ extremePoints ℝ (C : Set E) := fun h ↦ ha₁C (extremePoints_subset h)
  have ha₂V : a₂ ∉ extremePoints ℝ (C : Set E) := fun h ↦ ha₂C (extremePoints_subset h)
  have hCsub : extremePoints ℝ (C : Set E) ⊆ extremePoints ℝ H := fun v hv ↦
    ((mem_extremePoints_face (G := C)).1 hv).2
  -- the six vertices `V(C) ∪ {a₁, a₂}`
  have hS6 : (insert a₁ (insert a₂ (extremePoints ℝ (C : Set E)))).ncard = 6 := by
    rw [ncard_insert_of_notMem (by simp [h12, ha₁V]) (hCfin.insert _),
      ncard_insert_of_notMem ha₂V hCfin, hC4]
  have hS6sub : insert a₁ (insert a₂ (extremePoints ℝ (C : Set E))) ⊆ extremePoints ℝ H :=
    insert_subset ha₁ (insert_subset ha₂ hCsub)
  obtain ⟨w, hwH, hwS⟩ := exists_mem_notMem_of_ncard_lt_ncard (s :=
    insert a₁ (insert a₂ (extremePoints ℝ (C : Set E)))) (t := extremePoints ℝ H)
    (by omega) ((hCfin.insert _).insert _)
  have hS7 : insert w (insert a₁ (insert a₂ (extremePoints ℝ (C : Set E)))) = extremePoints ℝ H :=
    eq_of_subset_of_ncard_le (insert_subset hwH hS6sub)
      (by rw [ncard_insert_of_notMem hwS ((hCfin.insert _).insert _), hS6, h7])
      hH.extremePoints_finite
  have hwR : ∀ {R : Face H} {a : E}, extremePoints ℝ (R : Set E) = insert a (extremePoints ℝ (C : Set E)) →
      a = a₁ ∨ a = a₂ → w ∉ (R : Set E) := by
    intro R a hR ha hwR
    have hw' : w ∈ extremePoints ℝ (R : Set E) := (mem_extremePoints_face (G := R)).2 ⟨hwR, hwH⟩
    rw [hR] at hw'
    apply hwS
    rcases hw' with h | h
    · rcases ha with rfl | rfl <;> simp [h]
    · simp [h]
  refine ⟨C, R₁, R₂, a₁, a₂, w, ⟨hC3, hC4, hCall⟩, ⟨hR₁, hR₂, hne, hCR₁, hCR₂, hinter, hcov⟩,
    ⟨ha₁, ha₂, hwH, ha₁C, ha₂C⟩, ⟨hV₁, hV₂⟩,
    ⟨h12, ha₁R₂, ha₂R₁, hwR hV₁ (Or.inl rfl), hwR hV₂ (Or.inr rfl)⟩, ?_⟩
  rw [← hS7]
  ext x
  simp only [mem_insert_iff, mem_union, mem_singleton_iff]
  tauto

/-! ### Facets not through the quadrilateral -/

/-- Two faces of the same rank with `V(G) ⊆ V(R)` are equal: `G = conv V(G) ⊆ conv V(R) = R`, and a
face strictly below `R` has smaller rank (`Face.rank_strictMono`). -/
theorem eq_of_extremePoints_subset_of_rank_eq (hH : PolytopeSet H) {G R : Face H}
    (hrk : G.rank = R.rank) (hsub : extremePoints ℝ (G : Set E) ⊆ extremePoints ℝ (R : Set E)) :
    G = R := by
  have hGR : (G : Set E) ⊆ R := by
    calc (G : Set E) = convexHull ℝ (extremePoints ℝ (G : Set E)) :=
          (G.isFaceOf.polytopeSet hH).convexHull_extremePoints.symm
      _ ⊆ convexHull ℝ (extremePoints ℝ (R : Set E)) := convexHull_mono hsub
      _ = R := (R.isFaceOf.polytopeSet hH).convexHull_extremePoints
  by_contra hne
  have := Face.rank_strictMono hH (lt_of_le_of_ne hGR hne)
  omega

/-- The common preparation of Steps 1 and 2: a facet `G` not containing the quadrilateral `C` has
`D = G ∩ C` a face of rank at most `2` whose vertices are `V(G) ∩ V(C)` and are as many as its rank,
`V(G) ⊆ V(D) ∪ {a₁, a₂, w}`, and at least four vertices. -/
theorem exists_inter_face_of_not_le (hH : PolytopeSet H) {C G : Face H} {a₁ a₂ w : E}
    (hC3 : C.rank = 3) (hG4 : G.rank = 4)
    (hVH : extremePoints ℝ H = extremePoints ℝ (C : Set E) ∪ {a₁, a₂, w}) (hCG : ¬ C ≤ G) :
    ∃ D : Face H, (D : Set E) = (G : Set E) ∩ C ∧ D.rank ≤ 2 ∧
      extremePoints ℝ (D : Set E) = extremePoints ℝ (G : Set E) ∩ extremePoints ℝ (C : Set E) ∧
      (extremePoints ℝ (G : Set E) ∩ extremePoints ℝ (C : Set E)).ncard = D.rank ∧
      extremePoints ℝ (G : Set E) ⊆ extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w} ∧
      4 ≤ (extremePoints ℝ (G : Set E)).ncard := by
  let D : Face H := ⟨(G : Set E) ∩ C, G.isFaceOf.inter C.isFaceOf⟩
  have hDC : D < C := lt_of_le_of_ne (fun _ h ↦ h.2) fun h ↦ hCG fun z hz ↦ by
    have : z ∈ (D : Set E) := by rw [h]; exact hz
    exact this.1
  have hDrk : D.rank ≤ 2 := by
    have := Face.rank_strictMono hH hDC
    omega
  have hDV : extremePoints ℝ (D : Set E) =
      extremePoints ℝ (G : Set E) ∩ extremePoints ℝ (C : Set E) :=
    G.isFaceOf.extremePoints_inter C.isFaceOf
  refine ⟨D, rfl, hDrk, hDV, ?_, ?_, ?_⟩
  · rw [← hDV]
    exact ncard_extremePoints_eq_rank_of_rank_le_two hH D hDrk
  · intro x hx
    have hxH : x ∈ extremePoints ℝ H := ((mem_extremePoints_face (G := G)).1 hx).2
    rw [hVH] at hxH
    rcases hxH with hxC | hxo
    · exact Or.inl (hDV ▸ ⟨hx, hxC⟩)
    · exact Or.inr hxo
  · have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hH
    have h3 : finrank ℝ (vectorSpan ℝ (G : Set E)) = 3 :=
      Face.finrank_vectorSpan_of_rank_eq_add_one G (k := 3) hG4
    have := hGp.finrank_vectorSpan_add_one_le_ncard (Face.nonempty_of_rank_eq_add_one G hG4)
    omega

/-- **Step 1** (`lem:square-cut`, facets without `w`): in the setting (SC), a facet `G` other than
`R₁, R₂` not containing the seventh vertex `w` meets the quadrilateral `C` in an edge `D` and
has `V(G) = V(D) ∪ {a₁, a₂}`. -/
theorem extremePoints_facet_eq_of_notMem_of_squareCut (hH : PolytopeSet H)
    {C R₁ R₂ : Face H} {a₁ a₂ w : E}
    (hC3 : C.rank = 3) (hR₁ : R₁.rank = 4) (hR₂ : R₂.rank = 4)
    (hcov : ∀ R : Face H, R.rank = 4 → C ≤ R → R = R₁ ∨ R = R₂)
    (h12 : a₁ ≠ a₂) (ha₁C : a₁ ∉ (C : Set E)) (ha₂C : a₂ ∉ (C : Set E))
    (hV₁ : extremePoints ℝ (R₁ : Set E) = insert a₁ (extremePoints ℝ (C : Set E)))
    (hV₂ : extremePoints ℝ (R₂ : Set E) = insert a₂ (extremePoints ℝ (C : Set E)))
    (hVH : extremePoints ℝ H = extremePoints ℝ (C : Set E) ∪ {a₁, a₂, w})
    {G : Face H} (hG4 : G.rank = 4) (hG₁ : G ≠ R₁) (hG₂ : G ≠ R₂) (hwG : w ∉ (G : Set E)) :
    ∃ D : Face H, D.rank = 2 ∧ (D : Set E) = (G : Set E) ∩ C ∧
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₁, a₂} := by
  have hCG : ¬ C ≤ G := fun h ↦ (hcov G hG4 h).elim hG₁ hG₂
  obtain ⟨D, hDset, hDrk, hDV, hDcard, hsub, h4G⟩ :=
    exists_inter_face_of_not_le hH hC3 hG4 hVH hCG
  have hwV : w ∉ extremePoints ℝ (G : Set E) := fun h ↦ hwG (extremePoints_subset h)
  -- `a₂ ∈ G`, else `V(G) ⊆ V(R₁)` and `G = R₁`; likewise `a₁ ∈ G`
  have hsub' : extremePoints ℝ (G : Set E) ⊆ extremePoints ℝ (D : Set E) ∪ {a₁, a₂} := by
    intro x hx
    rcases hsub hx with h | rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd hx hwV
  have ha₂G : a₂ ∈ extremePoints ℝ (G : Set E) := by
    by_contra h
    refine hG₁ (eq_of_extremePoints_subset_of_rank_eq hH (hG4.trans hR₁.symm) ?_)
    intro x hx
    rcases hsub' hx with hxD | rfl | rfl
    · rw [hV₁]
      exact Or.inr (hDV ▸ hxD).2
    · rw [hV₁]
      exact Or.inl rfl
    · exact absurd hx h
  have ha₁G : a₁ ∈ extremePoints ℝ (G : Set E) := by
    by_contra h
    refine hG₂ (eq_of_extremePoints_subset_of_rank_eq hH (hG4.trans hR₂.symm) ?_)
    intro x hx
    rcases hsub' hx with hxD | rfl | rfl
    · rw [hV₂]
      exact Or.inr (hDV ▸ hxD).2
    · exact absurd hx h
    · rw [hV₂]
      exact Or.inl rfl
  have hDG : extremePoints ℝ (D : Set E) ⊆ extremePoints ℝ (G : Set E) := by
    rw [hDV]
    exact inter_subset_left
  have hGeq : extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₁, a₂} :=
    Subset.antisymm hsub' (union_subset hDG (insert_subset ha₁G (singleton_subset_iff.2 ha₂G)))
  have hdisj : Disjoint (extremePoints ℝ (D : Set E)) {a₁, a₂} := by
    refine disjoint_left.2 fun y hy hyS ↦ ?_
    have hy' : y ∈ extremePoints ℝ (G : Set E) ∩ extremePoints ℝ (C : Set E) := hDV ▸ hy
    have hyC : y ∈ (C : Set E) := extremePoints_subset hy'.2
    rcases hyS with rfl | rfl
    exacts [ha₁C hyC, ha₂C hyC]
  have hDfin : (extremePoints ℝ (D : Set E)).Finite :=
    (D.isFaceOf.polytopeSet hH).extremePoints_finite
  have hcard := ncard_union_eq hdisj hDfin (toFinite {a₁, a₂})
  rw [ncard_pair h12, ← hGeq] at hcard
  have hY : (extremePoints ℝ (D : Set E)).ncard = D.rank := by rw [hDV]; exact hDcard
  refine ⟨D, ?_, hDset, hGeq⟩
  omega

/-! ### Facets through the seventh vertex -/

/-- **Step 2** (`lem:square-cut`, facets with `w`): in the setting (SC), a facet `G` containing the
seventh vertex `w` meets the quadrilateral `C` in a face `D`, an edge or a vertex of `C`, and `V(G)`
is `V(D) ∪ {a₁, w}`, `V(D) ∪ {a₂, w}` or `V(D) ∪ {a₁, a₂, w}` for an edge `D`, and
`V(D) ∪ {a₁, a₂, w}` for a vertex `D`. -/
theorem extremePoints_facet_eq_of_mem_of_squareCut (hH : PolytopeSet H)
    {C R₁ R₂ : Face H} {a₁ a₂ w : E}
    (hC3 : C.rank = 3)
    (hCR₁ : C ≤ R₁) (hcov : ∀ R : Face H, R.rank = 4 → C ≤ R → R = R₁ ∨ R = R₂)
    (h12 : a₁ ≠ a₂) (ha₁C : a₁ ∉ (C : Set E)) (ha₂C : a₂ ∉ (C : Set E))
    (hV₁ : extremePoints ℝ (R₁ : Set E) = insert a₁ (extremePoints ℝ (C : Set E)))
    (hV₂ : extremePoints ℝ (R₂ : Set E) = insert a₂ (extremePoints ℝ (C : Set E)))
    (hwR₁ : w ∉ (R₁ : Set E)) (hwR₂ : w ∉ (R₂ : Set E))
    (hVH : extremePoints ℝ H = extremePoints ℝ (C : Set E) ∪ {a₁, a₂, w})
    {G : Face H} (hG4 : G.rank = 4) (hwG : w ∈ (G : Set E)) :
    ∃ D : Face H, (D : Set E) = (G : Set E) ∩ C ∧
      (D.rank = 2 ∧
        (extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₁, w} ∨
          extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₂, w} ∨
          extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w}) ∨
      D.rank = 1 ∧ extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w}) := by
  have hG₁ : G ≠ R₁ := fun h ↦ hwR₁ (h ▸ hwG)
  have hG₂ : G ≠ R₂ := fun h ↦ hwR₂ (h ▸ hwG)
  have hCG : ¬ C ≤ G := fun h ↦ (hcov G hG4 h).elim hG₁ hG₂
  obtain ⟨D, hDset, hDrk, hDV, hDcard, hsub, h4G⟩ :=
    exists_inter_face_of_not_le hH hC3 hG4 hVH hCG
  have hwH : w ∈ extremePoints ℝ H := by rw [hVH]; simp
  have hwV : w ∈ extremePoints ℝ (G : Set E) := (mem_extremePoints_face (G := G)).2 ⟨hwG, hwH⟩
  have hDG : extremePoints ℝ (D : Set E) ⊆ extremePoints ℝ (G : Set E) := by
    rw [hDV]
    exact inter_subset_left
  have hY : (extremePoints ℝ (D : Set E)).ncard = D.rank := by rw [hDV]; exact hDcard
  have hDC : ∀ y ∈ extremePoints ℝ (D : Set E), y ∈ (C : Set E) := fun y hy ↦ by
    have hy' : y ∈ extremePoints ℝ (G : Set E) ∩ extremePoints ℝ (C : Set E) := hDV ▸ hy
    exact extremePoints_subset hy'.2
  have ha₁R : a₁ ∈ (R₁ : Set E) := extremePoints_subset (hV₁ ▸ mem_insert _ _)
  have ha₂R : a₂ ∈ (R₂ : Set E) := extremePoints_subset (hV₂ ▸ mem_insert _ _)
  have hcnt := squareCut_count_mem (Y := extremePoints ℝ (D : Set E))
    (a₁ := a₁) (a₂ := a₂) (w := w)
    (G.isFaceOf.polytopeSet hH).extremePoints_finite hDG hsub (fun h ↦ ha₁C (hDC _ h))
    (fun h ↦ ha₂C (hDC _ h)) (fun h ↦ hwR₁ (hCR₁ (hDC _ h))) h12
    (fun h ↦ hwR₁ (h ▸ ha₁R)) (fun h ↦ hwR₂ (h ▸ ha₂R)) hwV h4G (by omega)
  refine ⟨D, hDset, ?_⟩
  rcases hcnt with ⟨h2, h⟩ | ⟨h1, h⟩
  · exact Or.inl ⟨by omega, h⟩
  · exact Or.inr ⟨by omega, h⟩

end PolytopeSet

end KalaiD5
