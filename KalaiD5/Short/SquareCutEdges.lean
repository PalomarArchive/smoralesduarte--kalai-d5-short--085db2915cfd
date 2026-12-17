module

public import KalaiD5.Short.SquareCut
public import KalaiD5.Rigidity.DehnCount

@[expose] public section

/-!
# The square-cut setting, Step 3: each edge of the quadrilateral gives exactly one facet type

Blueprint node `lem:square-cut` (Step 3); manuscript `kalai_d5_reduced.tex` L283–L288.

In the setting (SC) of `KalaiD5/Short/SquareCut.lean` (a four-polytope `H` with the quadrilateral
`C`, the two facets `R₁ ≠ R₂` through it with apices `a₁ ≠ a₂`, and the seventh vertex `w`), let `D`
be an edge of `C` and `V(D)` its vertex set. The triangle `L` over `D` with apex `a₁` lies in exactly
two facets of `H`, one of them `R₁`; a facet contains `L` iff it contains `a₁` and `D`. By Steps 1–2
the other facet has vertex set `T = V(D) ∪ {a₁, a₂}`, `T^w = V(D) ∪ {a₁, a₂, w}` or
`W₁ = V(D) ∪ {a₁, w}`, and two of these cannot both be facet vertex sets.

* `PolytopeSet.squareCut_edge_cases_left`: exactly one of `T`, `T^w`, `W₁` is a facet vertex set.
* `PolytopeSet.squareCut_edge_cases_right`: the same with `W₂ = V(D) ∪ {a₂, w}` for `W₁`.

No dimension five, no central symmetry, and none of (SC1), (SC2) and `twoFaceExcess H = 1` is used;
the hypotheses are conjuncts of the conclusion of `PolytopeSet.exists_squareCut_labels`.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {H : Set E}

/-- `X` is a *facet vertex set* of `H` if it is the vertex set of a face of `H` of rank `4`.
This is a facet only when `H` has rank `5` (`finrank ℝ (vectorSpan ℝ H) = 4`), as in the
square-cut setting where it is used; for other `H` it just means a rank-four face. -/
def IsFacetVertexSet (H X : Set E) : Prop :=
  ∃ G : Face H, G.rank = 4 ∧ extremePoints ℝ (G : Set E) = X

/-- **Step 3, apex `a₁`** (`lem:square-cut`): in the setting (SC), for an edge `D` of the
quadrilateral `C`, exactly one of `T = V(D) ∪ {a₁, a₂}`, `T^w = V(D) ∪ {a₁, a₂, w}`,
`W₁ = V(D) ∪ {a₁, w}` is a facet vertex set. The triangle over `D` with apex `a₁` lies in exactly
two facets, `R₁` and one more, whose vertex set is classified by Steps 1–2. -/
theorem squareCut_edge_cases_left (hH : PolytopeSet H) (h4 : finrank ℝ (vectorSpan ℝ H) = 4)
    {C R₁ R₂ D : Face H} {a₁ a₂ w : E}
    (hC3 : C.rank = 3) (hR₁ : R₁.rank = 4) (hR₂ : R₂.rank = 4) (hCR₁ : C ≤ R₁)
    (hcov : ∀ R : Face H, R.rank = 4 → C ≤ R → R = R₁ ∨ R = R₂)
    (h12 : a₁ ≠ a₂) (ha₁ : a₁ ∈ extremePoints ℝ H)
    (ha₁C : a₁ ∉ (C : Set E)) (ha₂C : a₂ ∉ (C : Set E))
    (hV₁ : extremePoints ℝ (R₁ : Set E) = insert a₁ (extremePoints ℝ (C : Set E)))
    (hV₂ : extremePoints ℝ (R₂ : Set E) = insert a₂ (extremePoints ℝ (C : Set E)))
    (hwR₁ : w ∉ (R₁ : Set E)) (hwR₂ : w ∉ (R₂ : Set E))
    (ha₁R₂ : a₁ ∉ (R₂ : Set E)) (ha₂R₁ : a₂ ∉ (R₁ : Set E))
    (hVH : extremePoints ℝ H = extremePoints ℝ (C : Set E) ∪ {a₁, a₂, w})
    (hD2 : D.rank = 2) (hDC : D ≤ C) :
    (IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}) ∨
        IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w}) ∨
        IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, w})) ∧
      ¬(IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}) ∧
        IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w})) ∧
      ¬(IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}) ∧
        IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, w})) ∧
      ¬(IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w}) ∧
        IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, w})) := by
  -- a vertex of a face `G` is a vertex of `H` lying in `G`
  have hmemV : ∀ (G : Face H) (x : E),
      x ∈ extremePoints ℝ (G : Set E) ↔ x ∈ (G : Set E) ∧ x ∈ extremePoints ℝ H := fun G x ↦ by
    have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ H :=
      G.isFaceOf.extremePoints_eq
    rw [h]
    rfl
  have hHne : H.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at h4
    omega
  have htoprk : (⟨H, IsFaceOf.self hH.convex⟩ : Face H).rank = 5 := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one _ hHne]
    change finrank ℝ (vectorSpan ℝ H) + 1 = 5
    omega
  have hDR₁ : D ≤ R₁ := hDC.trans hCR₁
  -- the two faces of rank three between `D` and `R₁` are `C` and one more, `L`
  obtain ⟨hIoo, hmid⟩ := Face.ncard_Ioo_eq_two hH hDR₁ (by omega)
  obtain ⟨L, hLmem, hLC⟩ :=
    Set.exists_ne_of_one_lt_ncard (by omega : 1 < (Set.Ioo D R₁).ncard) C
  have hDL : D < L := hLmem.1
  have hLR : L < R₁ := hLmem.2
  have hL3 : L.rank = 3 := by have := hmid L hLmem; omega
  -- vertices of `D`
  have hVDcard := ncard_extremePoints_eq_rank_of_rank_le_two hH D (by omega)
  obtain ⟨d₁, d₂, hd, hVD⟩ := Set.ncard_eq_two.1 (hVDcard.trans hD2)
  have hd₁V : d₁ ∈ extremePoints ℝ (D : Set E) := by rw [hVD]; simp
  have hd₂V : d₂ ∈ extremePoints ℝ (D : Set E) := by rw [hVD]; simp
  have hDV : ∀ y ∈ extremePoints ℝ (D : Set E), y ∈ (C : Set E) :=
    fun y hy ↦ hDC (extremePoints_subset hy)
  have hDVH : ∀ y ∈ extremePoints ℝ (D : Set E), y ∈ extremePoints ℝ H :=
    fun y hy ↦ ((hmemV D y).1 hy).2
  -- the apex `a₁` lies in `L`
  have ha₁L : a₁ ∈ (L : Set E) := by
    by_contra h
    refine hLC (eq_of_extremePoints_subset_of_rank_eq hH (hL3.trans hC3.symm) ?_)
    intro x hx
    obtain ⟨hxL, hxH⟩ := (hmemV L x).1 hx
    have hxR : x ∈ extremePoints ℝ (R₁ : Set E) := (hmemV R₁ x).2 ⟨hLR.le hxL, hxH⟩
    rw [hV₁] at hxR
    rcases hxR with rfl | hxC
    · exact absurd hxL h
    · exact hxC
  -- the facets through `L`
  have h𝔽 : {G : Face H | L < G ∧ G.rank = L.rank + 1}.ncard = 2 :=
    Face.ncard_covers_eq_two_of_rank_add_two hH L (by rw [hL3, htoprk])
  have hd₁C : d₁ ∈ (C : Set E) := hDV _ hd₁V
  have hd₂C : d₂ ∈ (C : Set E) := hDV _ hd₂V
  have hmemF : ∀ G : Face H, G.rank = 4 →
      (G ∈ {G : Face H | L < G ∧ G.rank = L.rank + 1} ↔
        a₁ ∈ (G : Set E) ∧ extremePoints ℝ (D : Set E) ⊆ (G : Set E)) := by
    intro G hG4
    constructor
    · rintro ⟨hLG, -⟩
      exact ⟨hLG.le ha₁L, fun y hy ↦ hLG.le (hDL.le (extremePoints_subset hy))⟩
    · rintro ⟨ha₁G, hDG⟩
      have hLG : (L : Set E) ⊆ G :=
        Face.coe_subset_of_three_vertices_mem hH L hL3 ha₁ (hDVH _ hd₁V) (hDVH _ hd₂V)
          (fun h ↦ ha₁C (h ▸ hd₁C)) (fun h ↦ ha₁C (h ▸ hd₂C)) hd ha₁L
          (hDL.le (extremePoints_subset hd₁V)) (hDL.le (extremePoints_subset hd₂V))
          G.isFaceOf ha₁G (hDG hd₁V) (hDG hd₂V)
      exact ⟨lt_of_le_of_ne hLG fun h ↦ by have := congrArg Face.rank h; omega, by omega⟩
  have hR₁F : R₁ ∈ {G : Face H | L < G ∧ G.rank = L.rank + 1} := ⟨hLR, by omega⟩
  -- an edge `D' = G ∩ C` containing `D` equals `D`
  have hDD' : ∀ {G D' : Face H}, L < G → (D' : Set E) = (G : Set E) ∩ C → D'.rank ≤ 2 → D = D' := by
    intro G D' hLG hset hrk
    by_contra h
    have hle : D ≤ D' := fun x hx ↦ by
      have : x ∈ (D' : Set E) := by
        rw [hset]
        exact ⟨hLG.le (hDL.le hx), hDC hx⟩
      exact this
    have := Face.rank_strictMono hH (lt_of_le_of_ne hle h)
    omega
  have ha₁V : ∀ G : Face H, a₁ ∈ (G : Set E) → a₁ ∈ extremePoints ℝ (G : Set E) :=
    fun G h ↦ (hmemV G a₁).2 ⟨h, ha₁⟩
  have ha₂R₂ : a₂ ∈ (R₂ : Set E) := extremePoints_subset (hV₂ ▸ mem_insert _ _)
  have ha₁R₁ : a₁ ∈ (R₁ : Set E) := extremePoints_subset (hV₁ ▸ mem_insert _ _)
  -- classification of the facets through `L` other than `R₁`
  have hclass : ∀ G ∈ {G : Face H | L < G ∧ G.rank = L.rank + 1}, G ≠ R₁ →
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₁, a₂} ∨
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w} ∨
      extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₁, w} := by
    intro G hG hG₁
    have hG4 : G.rank = 4 := by have := hG.2; omega
    have ha₁G : a₁ ∈ (G : Set E) := ((hmemF G hG4).1 hG).1
    have hG₂ : G ≠ R₂ := fun h ↦ ha₁R₂ (h ▸ ha₁G)
    by_cases hwG : w ∈ (G : Set E)
    · obtain ⟨D', hset, hcases⟩ :=
        extremePoints_facet_eq_of_mem_of_squareCut hH hC3 hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁
          hwR₂ hVH hG4 hwG
      have hDD'rk : D'.rank ≤ 2 := by rcases hcases with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
      have hDD := hDD' hG.1 hset hDD'rk
      subst hDD
      rcases hcases with ⟨-, h | h | h⟩ | ⟨h, -⟩
      · exact Or.inr (Or.inr h)
      · exfalso
        have h1 : a₁ ∈ extremePoints ℝ (G : Set E) := ha₁V G ha₁G
        rw [h] at h1
        rcases h1 with h1 | h1 | h1
        · exact ha₁C (hDV _ h1)
        · exact h12 h1
        · exact hwR₁ (h1 ▸ ha₁R₁)
      · exact Or.inr (Or.inl h)
      · omega
    · obtain ⟨D', hrk, hset, hV⟩ :=
        extremePoints_facet_eq_of_notMem_of_squareCut hH hC3 hR₁ hR₂ hcov h12 ha₁C ha₂C hV₁ hV₂
          hVH hG4 hG₁ hG₂ hwG
      have hDD := hDD' hG.1 hset (by omega)
      subst hDD
      exact Or.inl hV
  -- conversely, a facet with one of the three vertex sets is a facet through `L` other than `R₁`
  have hfac : ∀ G : Face H, G.rank = 4 →
      (extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₁, a₂} ∨
        extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w} ∨
        extremePoints ℝ (G : Set E) = extremePoints ℝ (D : Set E) ∪ {a₁, w}) →
      G ∈ {G : Face H | L < G ∧ G.rank = L.rank + 1} ∧ G ≠ R₁ := by
    intro G hG4 hG
    have hsub : extremePoints ℝ (D : Set E) ∪ {a₁} ⊆ extremePoints ℝ (G : Set E) := by
      rcases hG with h | h | h <;> rw [h] <;> intro x hx <;>
        simp only [mem_union, mem_insert_iff, mem_singleton_iff] at hx ⊢ <;> tauto
    refine ⟨(hmemF G hG4).2 ⟨extremePoints_subset (hsub (Or.inr rfl)), fun y hy ↦
      extremePoints_subset (hsub (Or.inl hy))⟩, ?_⟩
    rintro rfl
    rcases hG with h | h | h
    · have : a₂ ∈ extremePoints ℝ (G : Set E) := by rw [h]; simp
      exact ha₂R₁ (extremePoints_subset this)
    · have : a₂ ∈ extremePoints ℝ (G : Set E) := by rw [h]; simp
      exact ha₂R₁ (extremePoints_subset this)
    · have : w ∈ extremePoints ℝ (G : Set E) := by rw [h]; simp
      exact hwR₁ (extremePoints_subset this)
  -- the three vertex sets are pairwise distinct
  have hw1 : w ≠ a₁ := fun h ↦ hwR₁ (h ▸ ha₁R₁)
  have hw2 : w ≠ a₂ := fun h ↦ hwR₂ (h ▸ ha₂R₂)
  have hwD : w ∉ extremePoints ℝ (D : Set E) := fun h ↦ hwR₁ (hCR₁ (hDV _ h))
  have ha₂D : a₂ ∉ extremePoints ℝ (D : Set E) := fun h ↦ ha₂C (hDV _ h)
  have hne₁ : extremePoints ℝ (D : Set E) ∪ {a₁, a₂} ≠
      extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w} := by
    intro h
    have : w ∈ extremePoints ℝ (D : Set E) ∪ {a₁, a₂} := by
      rw [h]; simp
    simp only [mem_union, mem_insert_iff, mem_singleton_iff] at this
    tauto
  have hne₂ : extremePoints ℝ (D : Set E) ∪ {a₁, a₂} ≠
      extremePoints ℝ (D : Set E) ∪ {a₁, w} := by
    intro h
    have : a₂ ∈ extremePoints ℝ (D : Set E) ∪ {a₁, w} := by
      rw [← h]; simp
    simp only [mem_union, mem_insert_iff, mem_singleton_iff] at this
    tauto
  have hne₃ : extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w} ≠
      extremePoints ℝ (D : Set E) ∪ {a₁, w} := by
    intro h
    have : a₂ ∈ extremePoints ℝ (D : Set E) ∪ {a₁, w} := by
      rw [← h]; simp
    simp only [mem_union, mem_insert_iff, mem_singleton_iff] at this
    tauto
  -- two distinct facet vertex sets give three facets through `L`
  have hexcl : ∀ X Y : Set E, (X = extremePoints ℝ (D : Set E) ∪ {a₁, a₂} ∨
        X = extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w} ∨ X = extremePoints ℝ (D : Set E) ∪ {a₁, w}) →
      (Y = extremePoints ℝ (D : Set E) ∪ {a₁, a₂} ∨
        Y = extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w} ∨ Y = extremePoints ℝ (D : Set E) ∪ {a₁, w}) →
      X ≠ Y → ¬(IsFacetVertexSet H X ∧ IsFacetVertexSet H Y) := by
    rintro X Y hX hY hXY ⟨⟨G, hG4, rfl⟩, ⟨G', hG4', rfl⟩⟩
    obtain ⟨hGF, hGR⟩ := hfac G hG4 hX
    obtain ⟨hGF', hGR'⟩ := hfac G' hG4' hY
    have h3 := (Set.two_lt_ncard (Set.finite_of_ncard_pos (by omega))).2
      ⟨R₁, hR₁F, G, hGF, G', hGF', Ne.symm hGR, Ne.symm hGR', fun h ↦ hXY (h ▸ rfl)⟩
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨G, hG, hGR⟩ := Set.exists_ne_of_one_lt_ncard
      (by omega : 1 < {G : Face H | L < G ∧ G.rank = L.rank + 1}.ncard) R₁
    have hG4 : G.rank = 4 := by have := hG.2; omega
    rcases hclass G hG hGR with h | h | h
    · exact Or.inl ⟨G, hG4, h⟩
    · exact Or.inr (Or.inl ⟨G, hG4, h⟩)
    · exact Or.inr (Or.inr ⟨G, hG4, h⟩)
  · exact hexcl _ _ (Or.inl rfl) (Or.inr (Or.inl rfl)) hne₁
  · exact hexcl _ _ (Or.inl rfl) (Or.inr (Or.inr rfl)) hne₂
  · exact hexcl _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hne₃

/-- **Step 3, apex `a₂`** (`lem:square-cut`): in the setting (SC), for an edge `D` of the
quadrilateral `C`, exactly one of `T = V(D) ∪ {a₁, a₂}`, `T^w = V(D) ∪ {a₁, a₂, w}`,
`W₂ = V(D) ∪ {a₂, w}` is a facet vertex set. This is `squareCut_edge_cases_left` with
`(R₁, a₁)` and `(R₂, a₂)` swapped. -/
theorem squareCut_edge_cases_right (hH : PolytopeSet H) (h4 : finrank ℝ (vectorSpan ℝ H) = 4)
    {C R₁ R₂ D : Face H} {a₁ a₂ w : E}
    (hC3 : C.rank = 3) (hR₁ : R₁.rank = 4) (hR₂ : R₂.rank = 4) (hCR₂ : C ≤ R₂)
    (hcov : ∀ R : Face H, R.rank = 4 → C ≤ R → R = R₁ ∨ R = R₂)
    (h12 : a₁ ≠ a₂) (ha₂ : a₂ ∈ extremePoints ℝ H)
    (ha₁C : a₁ ∉ (C : Set E)) (ha₂C : a₂ ∉ (C : Set E))
    (hV₁ : extremePoints ℝ (R₁ : Set E) = insert a₁ (extremePoints ℝ (C : Set E)))
    (hV₂ : extremePoints ℝ (R₂ : Set E) = insert a₂ (extremePoints ℝ (C : Set E)))
    (hwR₁ : w ∉ (R₁ : Set E)) (hwR₂ : w ∉ (R₂ : Set E))
    (ha₁R₂ : a₁ ∉ (R₂ : Set E)) (ha₂R₁ : a₂ ∉ (R₁ : Set E))
    (hVH : extremePoints ℝ H = extremePoints ℝ (C : Set E) ∪ {a₁, a₂, w})
    (hD2 : D.rank = 2) (hDC : D ≤ C) :
    (IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}) ∨
        IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w}) ∨
        IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₂, w})) ∧
      ¬(IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}) ∧
        IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w})) ∧
      ¬(IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂}) ∧
        IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₂, w})) ∧
      ¬(IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w}) ∧
        IsFacetVertexSet H (extremePoints ℝ (D : Set E) ∪ {a₂, w})) := by
  have hVH' : extremePoints ℝ H = extremePoints ℝ (C : Set E) ∪ {a₂, a₁, w} := by
    rw [hVH, Set.insert_comm]
  have := squareCut_edge_cases_left hH h4 hC3 hR₂ hR₁ hCR₂ (fun R hR hCR ↦ (hcov R hR hCR).symm)
    h12.symm ha₂ ha₂C ha₁C hV₂ hV₁ hwR₂ hwR₁ ha₂R₁ ha₁R₂ hVH' hD2 hDC
  have e₁ : extremePoints ℝ (D : Set E) ∪ {a₂, a₁} = extremePoints ℝ (D : Set E) ∪ {a₁, a₂} := by
    rw [Set.pair_comm]
  have e₂ : extremePoints ℝ (D : Set E) ∪ {a₂, a₁, w} =
      extremePoints ℝ (D : Set E) ∪ {a₁, a₂, w} := by
    rw [Set.insert_comm]
  rw [e₁, e₂] at this
  exact this

end PolytopeSet

end KalaiD5
