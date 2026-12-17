module

public import KalaiD5.Short.SquareCutOpposite

@[expose] public section

/-!
# The square-cut setting, clause (b) in cyclic form

Blueprint node `lem:square-cut` (clause (b), cyclic form); manuscript `kalai_d5_reduced.tex`
L283–L288; blueprint `smallcounts.tex`, proof of `lem:square-cut`, Steps 5–6.

Write `V(X)` for `extremePoints ℝ X`. An *edge* of a three-face `C` is a face `D` of `H` of rank `2`
with `D ≤ C`.

* `PolytopeSet.exists_cyclic_edges_of_ncard_eq_four`: the four edges of a quadrilateral three-face
  `C` (`f₀(C) = 4`) can be listed cyclically as `e, f, e', f'` starting from any given edge `e`:
  consecutive edges meet, and opposite edges (`e, e'` and `f, f'`) are disjoint. The neighbours of
  `e` are the second edges `K₁, K₂` at the two endpoints of `e` (`exists_edge_ne_of_mem`), and `e'`
  is the fourth edge (`ncard_edges_eq_four`, `eq_of_edges_four`).
* `PolytopeSet.squareCut_exists_cyclic` (clause (b), cyclic form): in the setting (SC) with the
  conditions (SC2) at `w` and at `a₁` and `f₀(C) = 4`, the edges of `C` can be listed cyclically as
  `e, f, e', f'` with `e` surviving (`V(e) ∪ {a₁, a₂}` a facet vertex set), `e'` and `f'` discarded
  (neither `V(D) ∪ {a₁, a₂}` nor `V(D) ∪ {a₁, a₂, w}` a facet vertex set), and `f` surviving, on the
  cut (`V(f) ∪ {a₁, a₂, w}` a facet vertex set) or discarded. That is, the cyclic types are
  `(S,S,D,D)`, `(S,O,D,D)` or `(S,D,D,D)`. The surviving edge comes from
  `squareCut_exists_surviving`, and the discarded ones from `squareCut_opposite_discarded`.

The sets `S`, `O`, `Dd` of the blueprint are written inline (no new definitions).
General four-polytope file: no dimension five, no central symmetry, no new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {H : Set E}

/-- A vertex of a face `G` of `H` is a vertex of `H` lying in `G`. -/
private theorem mem_extremePoints_face_iff_cyc {G : Face H} {x : E} :
    x ∈ extremePoints ℝ (G : Set E) ↔ x ∈ (G : Set E) ∧ x ∈ extremePoints ℝ H := by
  have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ H :=
    G.isFaceOf.extremePoints_eq
  rw [h]
  rfl

/-- Two faces of `H` that meet have a common vertex of `H`: their intersection is a nonempty face
(`IsFaceOf.inter`), hence a nonempty polytope with a vertex. -/
private theorem exists_common_vertex (hH : PolytopeSet H) {K K' : Face H}
    (h : ((K : Set E) ∩ (K' : Set E)).Nonempty) :
    ∃ c ∈ extremePoints ℝ H, c ∈ (K : Set E) ∧ c ∈ (K' : Set E) := by
  have hF := K.isFaceOf.inter K'.isFaceOf
  obtain ⟨c, hc⟩ := (hF.polytopeSet hH).extremePoints_nonempty h
  rw [hF.extremePoints_eq] at hc
  exact ⟨c, hc.2, hc.1.1, hc.1.2⟩

/-- An edge `K` of `H` through two distinct vertices `c, d` of `H` has vertex set `{c, d}`. -/
private theorem extremePoints_eq_pair (hH : PolytopeSet H) {K : Face H} (hK2 : K.rank = 2)
    {c d : E} (hcd : c ≠ d) (hc : c ∈ extremePoints ℝ H) (hd : d ∈ extremePoints ℝ H)
    (hcK : c ∈ (K : Set E)) (hdK : d ∈ (K : Set E)) :
    extremePoints ℝ (K : Set E) = {c, d} := by
  have hcard : (extremePoints ℝ (K : Set E)).ncard = 2 :=
    (ncard_extremePoints_eq_rank_of_rank_le_two hH K (by omega)).trans hK2
  have hsub : ({c, d} : Set E) ⊆ extremePoints ℝ (K : Set E) := by
    intro x hx
    rcases hx with rfl | hx
    · exact mem_extremePoints_face_iff_cyc.2 ⟨hcK, hc⟩
    · rw [mem_singleton_iff.1 hx]
      exact mem_extremePoints_face_iff_cyc.2 ⟨hdK, hd⟩
  exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, Set.ncard_pair hcd])
    (Set.finite_of_ncard_ne_zero (by omega))).symm

/-- Two edges of `H` through the same two distinct vertices of `H` are equal. -/
private theorem eq_of_mem_of_mem (hH : PolytopeSet H) {K K' : Face H} (hK2 : K.rank = 2)
    (hK'2 : K'.rank = 2) {c d : E} (hcd : c ≠ d) (hc : c ∈ extremePoints ℝ H)
    (hd : d ∈ extremePoints ℝ H) (hcK : c ∈ (K : Set E)) (hdK : d ∈ (K : Set E))
    (hcK' : c ∈ (K' : Set E)) (hdK' : d ∈ (K' : Set E)) : K = K' :=
  eq_of_extremePoints_eq_of_rank_eq hH (by rw [hK2, hK'2])
    ((extremePoints_eq_pair hH hK2 hcd hc hd hcK hdK).trans
      (extremePoints_eq_pair hH hK'2 hcd hc hd hcK' hdK').symm)

/-- A three-face `C` has two distinct edges through each of its vertices `c`
(`Face.ncard_Ioo_eq_two` for `{c} < C`, ranks `1` and `3`). -/
private theorem exists_two_edges_of_mem_cyc (hH : PolytopeSet H) {C : Face H} (hC3 : C.rank = 3)
    {c : E} (hc : c ∈ extremePoints ℝ H) (hcC : c ∈ (C : Set E)) :
    ∃ D D' : Face H, D.rank = 2 ∧ D'.rank = 2 ∧ D ≤ C ∧ D' ≤ C ∧ D ≠ D' ∧
      c ∈ (D : Set E) ∧ c ∈ (D' : Set E) := by
  set V : Face H := Face.ofExtremePoint hc with hVdef
  have hV1 : V.rank = 1 := Face.rank_ofExtremePoint hc
  have hVC : V ≤ C := (Face.ofExtremePoint_le_iff hc C).2 hcC
  obtain ⟨hIoo, hrk⟩ := Face.ncard_Ioo_eq_two hH hVC (by omega)
  obtain ⟨x, y, hxy, hxy'⟩ := Set.ncard_eq_two.1 hIoo
  have hmem : ∀ K ∈ Set.Ioo V C, K.rank = 2 ∧ K ≤ C ∧ c ∈ (K : Set E) := fun K hK ↦
    ⟨by have := hrk K hK; omega, hK.2.le, (Face.ofExtremePoint_le_iff hc K).1 hK.1.le⟩
  obtain ⟨hx2, hxC, hcx⟩ := hmem x (by rw [hxy']; simp)
  obtain ⟨hy2, hyC, hcy⟩ := hmem y (by rw [hxy']; simp)
  exact ⟨x, y, hx2, hy2, hxC, hyC, hxy, hcx, hcy⟩

/-- **The cyclic order of the edges of a quadrilateral**: if the three-face `C` has four vertices,
then for every edge `e` of `C` there are edges `f, e', f'` of `C` such that `e, f, e', f'` are all
the edges of `C`, pairwise distinct, consecutive ones (cyclically) meet, and the opposite pairs
`e, e'` and `f, f'` are disjoint. Here `f', f` are the second edges at the two endpoints `c₁, c₂` of
`e` (`exists_edge_ne_of_mem`) and `e'` is the remaining edge (`ncard_edges_eq_four`). -/
theorem exists_cyclic_edges_of_ncard_eq_four (hH : PolytopeSet H) {C e : Face H}
    (hC3 : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4)
    (he2 : e.rank = 2) (heC : e ≤ C) :
    ∃ f e' f' : Face H, f.rank = 2 ∧ e'.rank = 2 ∧ f'.rank = 2 ∧ f ≤ C ∧ e' ≤ C ∧ f' ≤ C ∧
      (∀ K : Face H, K.rank = 2 → K ≤ C → K = e ∨ K = f ∨ K = e' ∨ K = f') ∧
      (e ≠ f ∧ e ≠ e' ∧ e ≠ f' ∧ f ≠ e' ∧ f ≠ f' ∧ e' ≠ f') ∧
      ((e : Set E) ∩ (f : Set E)).Nonempty ∧ ((f : Set E) ∩ (e' : Set E)).Nonempty ∧
      ((e' : Set E) ∩ (f' : Set E)).Nonempty ∧ ((f' : Set E) ∩ (e : Set E)).Nonempty ∧
      Disjoint (e : Set E) (e' : Set E) ∧ Disjoint (f : Set E) (f' : Set E) := by
  classical
  -- the endpoints `c₁, c₂` of `e`
  have hcarde : (extremePoints ℝ (e : Set E)).ncard = 2 :=
    (ncard_extremePoints_eq_rank_of_rank_le_two hH e (by omega)).trans he2
  obtain ⟨c₁, c₂, hc12, heV⟩ := Set.ncard_eq_two.1 hcarde
  have hc₁ : c₁ ∈ extremePoints ℝ (e : Set E) := by rw [heV]; simp
  have hc₂ : c₂ ∈ extremePoints ℝ (e : Set E) := by rw [heV]; simp
  obtain ⟨hc₁e, hc₁H⟩ := mem_extremePoints_face_iff_cyc.1 hc₁
  obtain ⟨hc₂e, hc₂H⟩ := mem_extremePoints_face_iff_cyc.1 hc₂
  -- a vertex of `H` in `e` is `c₁` or `c₂`
  have hine : ∀ x ∈ extremePoints ℝ H, x ∈ (e : Set E) → x = c₁ ∨ x = c₂ := by
    intro x hxH hxe
    have hx : x ∈ extremePoints ℝ (e : Set E) := mem_extremePoints_face_iff_cyc.2 ⟨hxe, hxH⟩
    rw [heV] at hx
    simpa using hx
  -- the second edges `K₁, K₂` at `c₁, c₂`
  obtain ⟨K₁, hK₁2, hK₁C, hc₁K₁, hK₁e⟩ := exists_edge_ne_of_mem hH hC3 he2 heC hc₁H hc₁e
  obtain ⟨K₂, hK₂2, hK₂C, hc₂K₂, hK₂e⟩ := exists_edge_ne_of_mem hH hC3 he2 heC hc₂H hc₂e
  have hc₂K₁ : c₂ ∉ (K₁ : Set E) := fun h ↦
    hK₁e (eq_of_mem_of_mem hH hK₁2 he2 hc12 hc₁H hc₂H hc₁K₁ h hc₁e hc₂e)
  have hc₁K₂ : c₁ ∉ (K₂ : Set E) := fun h ↦
    hK₂e (eq_of_mem_of_mem hH hK₂2 he2 hc12 hc₁H hc₂H h hc₂K₂ hc₁e hc₂e)
  have hK12 : K₁ ≠ K₂ := fun h ↦ hc₂K₁ (h ▸ hc₂K₂)
  -- the fourth edge `e'`
  have hsub3 : ({e, K₁, K₂} : Set (Face H)).ncard <
      {K : Face H | K.rank = 2 ∧ K ≤ C}.ncard := by
    rw [ncard_edges_eq_four hH hC3 hC4]
    have := Set.ncard_insert_le e ({K₁, K₂} : Set (Face H))
    have := Set.ncard_pair hK12
    omega
  obtain ⟨e', ⟨he'2, he'C⟩, he'mem⟩ :=
    Set.exists_mem_notMem_of_ncard_lt_ncard hsub3 (Set.toFinite _)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at he'mem
  obtain ⟨he'e, he'K₁, he'K₂⟩ := he'mem
  have hall : ∀ K : Face H, K.rank = 2 → K ≤ C → K = e ∨ K = K₂ ∨ K = e' ∨ K = K₁ :=
    fun K hK2 hKC ↦ eq_of_edges_four hH hC3 hC4 he2 hK₂2 he'2 hK₁2 hK2 heC hK₂C he'C hK₁C hKC
      (Ne.symm hK₂e) (Ne.symm he'e) (Ne.symm hK₁e) (Ne.symm he'K₂) (Ne.symm hK12) he'K₁
  -- `e` and `e'` are disjoint
  have hee' : Disjoint (e : Set E) (e' : Set E) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hne
    obtain ⟨c, hcH, hce, hce'⟩ := exists_common_vertex hH hne
    rcases hine c hcH hce with rfl | rfl
    · rcases eq_or_eq_of_rank_eq_two_of_mem hH hC3 he2 hK₁2 he'2 heC hK₁C he'C (Ne.symm hK₁e)
        hcH hce hc₁K₁ hce' with h | h
      · exact he'e h
      · exact he'K₁ h
    · rcases eq_or_eq_of_rank_eq_two_of_mem hH hC3 he2 hK₂2 he'2 heC hK₂C he'C (Ne.symm hK₂e)
        hcH hce hc₂K₂ hce' with h | h
      · exact he'e h
      · exact he'K₂ h
  -- `K₁` and `K₂` are disjoint
  have hK₁K₂ : Disjoint (K₁ : Set E) (K₂ : Set E) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hne
    obtain ⟨d, hdH, hdK₁, hdK₂⟩ := exists_common_vertex hH hne
    have hdc₁ : d ≠ c₁ := fun h ↦ hc₁K₂ (h ▸ hdK₂)
    have hdc₂ : d ≠ c₂ := fun h ↦ hc₂K₁ (h ▸ hdK₁)
    have hVK₁ := extremePoints_eq_pair hH hK₁2 (Ne.symm hdc₁) hc₁H hdH hc₁K₁ hdK₁
    have hVK₂ := extremePoints_eq_pair hH hK₂2 (Ne.symm hdc₂) hc₂H hdH hc₂K₂ hdK₂
    -- a fourth vertex `x` of `C`
    have hlt : ({c₁, c₂, d} : Set E).ncard < (extremePoints ℝ (C : Set E)).ncard := by
      rw [hC4]
      have := Set.ncard_insert_le c₁ ({c₂, d} : Set E)
      have := Set.ncard_pair (Ne.symm hdc₂)
      omega
    obtain ⟨x, hxC, hxmem⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.toFinite _)
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hxmem
    obtain ⟨hxc₁, hxc₂, hxd⟩ := hxmem
    obtain ⟨hxCC, hxH⟩ := mem_extremePoints_face_iff_cyc.1 hxC
    -- every edge of `C` at `x` is `e'`
    have hxe' : ∀ L : Face H, L.rank = 2 → L ≤ C → x ∈ (L : Set E) → L = e' := by
      intro L hL2 hLC hxL
      rcases hall L hL2 hLC with rfl | rfl | h | rfl
      · rcases hine x hxH hxL with h | h
        · exact absurd h hxc₁
        · exact absurd h hxc₂
      · have : x ∈ extremePoints ℝ (L : Set E) := mem_extremePoints_face_iff_cyc.2 ⟨hxL, hxH⟩
        rw [hVK₂] at this
        simp only [mem_insert_iff, mem_singleton_iff] at this
        rcases this with h | h
        · exact absurd h hxc₂
        · exact absurd h hxd
      · exact h
      · have : x ∈ extremePoints ℝ (L : Set E) := mem_extremePoints_face_iff_cyc.2 ⟨hxL, hxH⟩
        rw [hVK₁] at this
        simp only [mem_insert_iff, mem_singleton_iff] at this
        rcases this with h | h
        · exact absurd h hxc₁
        · exact absurd h hxd
    obtain ⟨L, L', hL2, hL'2, hLC, hL'C, hLL', hxL, hxL'⟩ :=
      exists_two_edges_of_mem_cyc hH hC3 hxH hxCC
    exact hLL' ((hxe' L hL2 hLC hxL).trans (hxe' L' hL'2 hL'C hxL').symm)
  -- the second vertex of `Kᵢ` lies on `e'`
  have hadj : ∀ (K K' : Face H) (c : E), K.rank = 2 → K ≤ C → c ∈ (K : Set E) →
      c ∈ extremePoints ℝ H → K ≠ e → Disjoint (K : Set E) (K' : Set E) →
      (∀ L : Face H, L.rank = 2 → L ≤ C → L = e ∨ L = K ∨ L = e' ∨ L = K') →
      (∀ y ∈ extremePoints ℝ H, y ∈ (K : Set E) → y ∈ (e : Set E) → y = c) →
      ((K : Set E) ∩ (e' : Set E)).Nonempty := by
    intro K K' c hK2 hKC hcK hcH hKe hKK' hallK hKe1
    have hcardK : (extremePoints ℝ (K : Set E)).ncard = 2 :=
      (ncard_extremePoints_eq_rank_of_rank_le_two hH K (by omega)).trans hK2
    have hcK' : c ∈ extremePoints ℝ (K : Set E) := mem_extremePoints_face_iff_cyc.2 ⟨hcK, hcH⟩
    obtain ⟨y, hyK, hyc⟩ : ∃ y ∈ extremePoints ℝ (K : Set E), y ≠ c := by
      by_contra! hno
      have hsub : extremePoints ℝ (K : Set E) ⊆ {c} := fun y hy ↦ hno y hy
      have := Set.ncard_le_ncard hsub (Set.finite_singleton c)
      rw [Set.ncard_singleton] at this
      omega
    obtain ⟨hyK', hyH⟩ := mem_extremePoints_face_iff_cyc.1 hyK
    obtain ⟨L, hL2, hLC, hyL, hLK⟩ := exists_edge_ne_of_mem hH hC3 hK2 hKC hyH hyK'
    rcases hallK L hL2 hLC with rfl | rfl | rfl | rfl
    · exact absurd (hKe1 y hyH hyK' hyL) hyc
    · exact absurd rfl hLK
    · exact ⟨y, hyK', hyL⟩
    · exact absurd hyL (Set.disjoint_left.1 hKK' hyK')
  have hK₂e' : ((K₂ : Set E) ∩ (e' : Set E)).Nonempty := by
    refine hadj K₂ K₁ c₂ hK₂2 hK₂C hc₂K₂ hc₂H hK₂e hK₁K₂.symm hall ?_
    intro y hyH hyK hye
    rcases hine y hyH hye with rfl | rfl
    · exact absurd hyK hc₁K₂
    · rfl
  have hK₁e' : ((K₁ : Set E) ∩ (e' : Set E)).Nonempty := by
    refine hadj K₁ K₂ c₁ hK₁2 hK₁C hc₁K₁ hc₁H hK₁e hK₁K₂ ?_ ?_
    · intro L hL2 hLC
      rcases hall L hL2 hLC with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
    · intro y hyH hyK hye
      rcases hine y hyH hye with rfl | rfl
      · rfl
      · exact absurd hyK hc₂K₁
  refine ⟨K₂, e', K₁, hK₂2, he'2, hK₁2, hK₂C, he'C, hK₁C, hall,
    ⟨Ne.symm hK₂e, Ne.symm he'e, Ne.symm hK₁e, Ne.symm he'K₂, Ne.symm hK12, he'K₁⟩,
    ⟨c₂, hc₂e, hc₂K₂⟩, hK₂e', ?_, ⟨c₁, hc₁K₁, hc₁e⟩, hee', hK₁K₂.symm⟩
  rw [Set.inter_comm]
  exact hK₁e'

section Setting

variable {C R₁ R₂ : Face H} {a₁ a₂ w : E}

/-- **Clause (b), cyclic form** (`lem:square-cut` (b), Steps 5–6): in the setting (SC) with the
conditions (SC2) at `w` and at `a₁` and `f₀(C) = 4`, the four edges of `C` can be listed cyclically
as `e, f, e', f'` (consecutive edges meet, opposite edges are disjoint) with `e ∈ S`, `e', f' ∈ Dd`
and `f ∈ S ∪ O ∪ Dd`, where `S` (surviving: `V(D) ∪ {a₁, a₂}` a facet vertex set), `O` (on the cut:
`V(D) ∪ {a₁, a₂, w}` a facet vertex set) and `Dd` (discarded: neither) are written inline. So the
cyclic type of `C` is `(S,S,D,D)`, `(S,O,D,D)` or `(S,D,D,D)`.

The edge `e` survives by `squareCut_exists_surviving`; the opposite edge `e'` is discarded by
`squareCut_opposite_discarded`; if a neighbour of `e` is in `S ∪ O`, call it `f`, and the opposite
neighbour `f'` is discarded by `squareCut_opposite_discarded`; otherwise both neighbours are
discarded. -/
theorem squareCut_exists_cyclic (hH : PolytopeSet H)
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
    (hw3 : 3 ≤ Nat.card {G : Face H // G.rank = 4 ∧ w ∉ (G : Set E)})
    (ha₁3 : 3 ≤ Nat.card {G : Face H // G.rank = 4 ∧ a₁ ∉ (G : Set E)})
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) :
    ∃ e f e' f' : Face H, e.rank = 2 ∧ f.rank = 2 ∧ e'.rank = 2 ∧ f'.rank = 2 ∧
      e ≤ C ∧ f ≤ C ∧ e' ≤ C ∧ f' ≤ C ∧
      (∀ K : Face H, K.rank = 2 → K ≤ C → K = e ∨ K = f ∨ K = e' ∨ K = f') ∧
      (e ≠ f ∧ e ≠ e' ∧ e ≠ f' ∧ f ≠ e' ∧ f ≠ f' ∧ e' ≠ f') ∧
      ((e : Set E) ∩ (f : Set E)).Nonempty ∧ ((f : Set E) ∩ (e' : Set E)).Nonempty ∧
      ((e' : Set E) ∩ (f' : Set E)).Nonempty ∧ ((f' : Set E) ∩ (e : Set E)).Nonempty ∧
      Disjoint (e : Set E) (e' : Set E) ∧ Disjoint (f : Set E) (f' : Set E) ∧
      e ∈ {D : Face H | D.rank = 2 ∧ D ≤ C ∧
        IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂})} ∧
      e' ∈ {D : Face H | D.rank = 2 ∧ D ≤ C ∧
        ¬IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}) ∧
        ¬IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w})} ∧
      f' ∈ {D : Face H | D.rank = 2 ∧ D ≤ C ∧
        ¬IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}) ∧
        ¬IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w})} ∧
      (f ∈ {D : Face H | D.rank = 2 ∧ D ≤ C ∧
          IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂})} ∨
        f ∈ {D : Face H | D.rank = 2 ∧ D ≤ C ∧
          IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w})} ∨
        f ∈ {D : Face H | D.rank = 2 ∧ D ≤ C ∧
          ¬IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}) ∧
          ¬IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w})}) := by
  obtain ⟨e, he2, heC, hes⟩ := squareCut_exists_surviving hH hC3 hR₁ hR₂ hcov h12 ha₁C ha₂C hV₁
    hV₂ hVH hw3
  obtain ⟨f, e', f', hf2, he'2, hf'2, hfC, he'C, hf'C, hall, ⟨hef, hee', hef', hfe', hff', he'f'⟩,
    hnef, hnfe', hne'f', hnf'e, hdee', hdff'⟩ :=
    exists_cyclic_edges_of_ncard_eq_four hH hC3 hC4 he2 heC
  -- an edge of `C` disjoint from a surviving or on-cut edge is discarded
  have hopp := fun {D D' : Face H} (hD2 : D.rank = 2) (hD'2 : D'.rank = 2) (hDC : D ≤ C)
      (hD'C : D' ≤ C) (hd : Disjoint (D : Set E) (D' : Set E)) ↦
    squareCut_opposite_discarded (D := D) (D' := D') hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C
      hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hw3 ha₁3 hC4 hD2 hD'2 hDC hD'C hd
  have he'd := hopp he2 he'2 heC he'C hdee' (Or.inl hes)
  simp only [Set.mem_ofPred_eq]
  by_cases hf : IsFacetVertexSet H (extremePoints ℝ (f : Set E) ∪ {a₁, a₂}) ∨
      IsFacetVertexSet H (extremePoints ℝ (f : Set E) ∪ {a₁, a₂, w})
  · -- `f ∈ S ∪ O`: the order `e, f, e', f'`
    have hf'd := hopp hf2 hf'2 hfC hf'C hdff' hf
    refine ⟨e, f, e', f', he2, hf2, he'2, hf'2, heC, hfC, he'C, hf'C, hall,
      ⟨hef, hee', hef', hfe', hff', he'f'⟩, hnef, hnfe', hne'f', hnf'e, hdee', hdff',
      ⟨he2, heC, hes⟩, ⟨he'2, he'C, he'd⟩, ⟨hf'2, hf'C, hf'd⟩, ?_⟩
    rcases hf with h | h
    · exact Or.inl ⟨hf2, hfC, h⟩
    · exact Or.inr (Or.inl ⟨hf2, hfC, h⟩)
  · have hfd : ¬IsFacetVertexSet H (extremePoints ℝ (f : Set E) ∪ {a₁, a₂}) ∧
        ¬IsFacetVertexSet H (extremePoints ℝ (f : Set E) ∪ {a₁, a₂, w}) := not_or.1 hf
    by_cases hf' : IsFacetVertexSet H (extremePoints ℝ (f' : Set E) ∪ {a₁, a₂}) ∨
        IsFacetVertexSet H (extremePoints ℝ (f' : Set E) ∪ {a₁, a₂, w})
    · -- `f' ∈ S ∪ O`: swap the neighbours, the order `e, f', e', f'`
      refine ⟨e, f', e', f, he2, hf'2, he'2, hf2, heC, hf'C, he'C, hfC, ?_,
        ⟨hef', hee', hef, Ne.symm he'f', Ne.symm hff', Ne.symm hfe'⟩,
        by rw [Set.inter_comm]; exact hnf'e, by rw [Set.inter_comm]; exact hne'f',
        by rw [Set.inter_comm]; exact hnfe', by rw [Set.inter_comm]; exact hnef, hdee',
        hdff'.symm, ⟨he2, heC, hes⟩, ⟨he'2, he'C, he'd⟩, ⟨hf2, hfC, hfd⟩, ?_⟩
      · intro K hK2 hKC
        rcases hall K hK2 hKC with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
      · rcases hf' with h | h
        · exact Or.inl ⟨hf'2, hf'C, h⟩
        · exact Or.inr (Or.inl ⟨hf'2, hf'C, h⟩)
    · -- both neighbours discarded
      exact ⟨e, f, e', f', he2, hf2, he'2, hf'2, heC, hfC, he'C, hf'C, hall,
        ⟨hef, hee', hef', hfe', hff', he'f'⟩, hnef, hnfe', hne'f', hnf'e, hdee', hdff',
        ⟨he2, heC, hes⟩, ⟨he'2, he'C, he'd⟩, ⟨hf'2, hf'C, not_or.1 hf'⟩,
        Or.inr (Or.inr ⟨hf2, hfC, hfd⟩)⟩

end Setting

end PolytopeSet

end KalaiD5
