module

public import KalaiD5.Short.SquareCutFacetCount
public import KalaiD5.Short.SquareCutCyclic

@[expose] public section

/-!
# The square-cut setting, clause (c): the three cyclic types and their facet counts

Blueprint node `lem:square-cut` (clause (c), the facet counts); manuscript `kalai_d5_reduced.tex`
L283–L288; blueprint `smallcounts.tex`, statement of `lem:square-cut`, clauses (a)–(c).

Setting and inline sets exactly as in `KalaiD5/Short/SquareCutFacets.lean` and
`KalaiD5/Short/SquareCutFacetCount.lean`: write `V(X)` for `extremePoints ℝ X`; the edges `D` of
the quadrilateral `C` (faces of `H` of rank `2` with `D ≤ C`) are split into `S`
(`V(D) ∪ {a₁, a₂}` a facet vertex set), `O` (`V(D) ∪ {a₁, a₂, w}` a facet vertex set) and `Dd`
(neither), and `𝓑` is the set of vertices of `C` lying on an edge in `S` and on an edge in `Dd`.
In the statements these sets are abbreviated by local notation, which expands to the inline sets.

The edges of `C` are listed cyclically as `e, f, e', f'` with `e ∈ S` and `e', f' ∈ Dd`
(`PolytopeSet.squareCut_exists_cyclic`). Then:

* `PolytopeSet.squareCut_counts_of_surviving`: type `(S,S,D,D)` gives
  `|S| = 2`, `|O| = 0`, `|Dd| = 2`, `|𝓑| = 2` and `f₃(H) = 10`;
* `PolytopeSet.squareCut_counts_of_on_cut`: type `(S,O,D,D)` gives
  `|S| = 1`, `|O| = 1`, `|Dd| = 2`, `|𝓑| = 1` and `f₃(H) = 9`;
* `PolytopeSet.squareCut_counts_of_discarded`: type `(S,D,D,D)` gives
  `|S| = 1`, `|O| = 0`, `|Dd| = 3`, `|𝓑| = 2` and `f₃(H) = 11`;
* `PolytopeSet.squareCut_natCard_facets_mem`: in the setting (SC) with (SC2) at `w` and `a₁` and
  `f₀(C) = 4`, `f₃(H) ∈ {9, 10, 11}`, `|𝓑| + |O| = 2`, and `f₃(H) = 9` iff `O` is nonempty.

Proof: `S`, `O`, `Dd` are pairwise disjoint (`S ∩ O = ∅` is the exclusivity in
`squareCut_edge_cases_left`), so each is an explicit subset of `{e, f, e', f'}`. Two distinct edges
that meet have exactly one common vertex (two common vertices would give equal vertex sets), and
opposite edges are disjoint, so `𝓑` consists of the common vertices of the adjacent pairs of type
`(S, Dd)`: `𝓑 = {p₂, p₄}`, `{p₄}`, `{p₁, p₄}` in the three cases, where `p₁ = e ∩ f`,
`p₂ = f ∩ e'`, `p₄ = f' ∩ e`. The facet count is `squareCut_natCard_facets_eq`
(`f₃(H) = 2 + |S| + |O| + 2|Dd| + |𝓑|`).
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

/-- A vertex of a face `G` of `H` is a vertex of `H` lying in `G`. -/
private theorem mem_extremePoints_face_iff_cases {G : Face H} {x : E} :
    x ∈ extremePoints ℝ (G : Set E) ↔ x ∈ (G : Set E) ∧ x ∈ extremePoints ℝ H := by
  have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ H :=
    G.isFaceOf.extremePoints_eq
  rw [h]
  rfl

/-- Two distinct edges `K ≠ K'` of `H` that meet have exactly one common vertex: the face `K ∩ K'`
is nonempty, so it has a vertex `p`; a second common vertex `q ≠ p` would give
`V(K) = {q, p} = V(K')`, hence `K = K'`. -/
private theorem exists_eq_singleton_of_edges_meet (hH : PolytopeSet H) {K K' : Face H}
    (hK2 : K.rank = 2) (hK'2 : K'.rank = 2) (hKK' : K ≠ K')
    (hne : ((K : Set E) ∩ (K' : Set E)).Nonempty) :
    ∃ p : E, {x : E | x ∈ extremePoints ℝ H ∧ x ∈ (K : Set E) ∧ x ∈ (K' : Set E)} = {p} := by
  obtain ⟨p, hpH, hpK, hpK'⟩ :
      ∃ p ∈ extremePoints ℝ H, p ∈ (K : Set E) ∧ p ∈ (K' : Set E) := by
    have hF := K.isFaceOf.inter K'.isFaceOf
    obtain ⟨c, hc⟩ := (hF.polytopeSet hH).extremePoints_nonempty hne
    rw [hF.extremePoints_eq] at hc
    exact ⟨c, hc.2, hc.1.1, hc.1.2⟩
  refine ⟨p, Set.eq_singleton_iff_unique_mem.2 ⟨⟨hpH, hpK, hpK'⟩, ?_⟩⟩
  rintro q ⟨hqH, hqK, hqK'⟩
  by_contra hqp
  apply hKK'
  have hpair : ∀ G : Face H, G.rank = 2 → p ∈ (G : Set E) → q ∈ (G : Set E) →
      extremePoints ℝ (G : Set E) = {q, p} := by
    intro G hG2 hpG hqG
    have hcard : (extremePoints ℝ (G : Set E)).ncard = 2 :=
      (ncard_extremePoints_eq_rank_of_rank_le_two hH G (by omega)).trans hG2
    have hsub : ({q, p} : Set E) ⊆ extremePoints ℝ (G : Set E) := by
      rintro x (rfl | rfl)
      · exact mem_extremePoints_face_iff_cases.2 ⟨hqG, hqH⟩
      · exact mem_extremePoints_face_iff_cases.2 ⟨hpG, hpH⟩
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, Set.ncard_pair hqp])
      (Set.finite_of_ncard_ne_zero (by omega))).symm
  exact eq_of_extremePoints_eq_of_rank_eq hH (hK2.trans hK'2.symm)
    ((hpair K hK2 hpK hqK).trans (hpair K' hK'2 hpK' hqK').symm)

section Setting

variable {C R₁ R₂ : Face H} {a₁ a₂ w : E}

/-- An edge in `S` is not in `O`: exclusivity in `squareCut_edge_cases_left`. -/
private theorem notMem_onCut_of_surviving (hH : PolytopeSet H)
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
    {K : Face H} (hK : K ∈ 𝒮[H, C, a₁, a₂]) : K ∉ 𝒪[H, C, a₁, a₂, w] := by
  have ha₁ : a₁ ∈ extremePoints ℝ H := by rw [hVH]; simp
  intro hKO
  exact (squareCut_edge_cases_left hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁ ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂
    ha₁R₂ ha₂R₁ hVH hK.1 hK.2.1).2.1 ⟨hK.2.2, hKO.2.2⟩

/-- **Clause (c), type `(S,S,D,D)`** (`lem:square-cut` (c)): in the setting (SC), with the edges of
`C` listed cyclically as `e, f, e', f'`, `e, f ∈ S` and `e', f' ∈ Dd`, we have `S = {e, f}`,
`O = ∅`, `Dd = {e', f'}` and `𝓑 = {f ∩ e', f' ∩ e}`, so `|S| = 2`, `|O| = 0`, `|Dd| = 2`,
`|𝓑| = 2` and `f₃(H) = 10` (`squareCut_natCard_facets_eq`). -/
theorem squareCut_counts_of_surviving (hH : PolytopeSet H)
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
    (𝒮[H, C, a₁, a₂]).ncard = 2 ∧ (𝒪[H, C, a₁, a₂, w]).ncard = 0 ∧
      (𝒟[H, C, a₁, a₂, w]).ncard = 2 ∧ (𝓑[H, C, a₁, a₂, w]).ncard = 2 ∧
      Nat.card {G : Face H // G.rank = 4} = 10 := by
  have hcnt := squareCut_natCard_facets_eq hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁
    hwR₂ ha₁R₂ ha₂R₁ hVH hquad
  have hSO := fun {K : Face H} (hK : K ∈ 𝒮[H, C, a₁, a₂]) ↦
    notMem_onCut_of_surviving (w := w) hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂
      ha₁R₂ ha₂R₁ hVH hK
  set S := 𝒮[H, C, a₁, a₂] with hSdef
  set O := 𝒪[H, C, a₁, a₂, w] with hOdef
  set Dd := 𝒟[H, C, a₁, a₂, w] with hDddef
  set B := 𝓑[H, C, a₁, a₂, w] with hBdef
  have hSD : ∀ {K : Face H}, K ∈ S → K ∉ Dd := fun hK hKD ↦ hKD.2.2.1 hK.2.2
  have hOD : ∀ {K : Face H}, K ∈ O → K ∉ Dd := fun hK hKD ↦ hKD.2.2.2 hK.2.2
  have hS : S = {e, f} := by
    ext K
    constructor
    · intro hK
      rcases hall K hK.1 hK.2.1 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd he' (hSD hK)
      · exact absurd hf' (hSD hK)
    · rintro (rfl | rfl)
      exacts [he, hf]
  have hO : O = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun K hK ↦ ?_
    rcases hall K hK.1 hK.2.1 with rfl | rfl | rfl | rfl
    exacts [hSO he hK, hSO hf hK, hOD hK he', hOD hK hf']
  have hDd : Dd = {e', f'} := by
    ext K
    constructor
    · intro hK
      rcases hall K hK.1 hK.2.1 with rfl | rfl | rfl | rfl
      · exact absurd hK (hSD he)
      · exact absurd hK (hSD hf)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      exacts [he', hf']
  -- the two corners of type `(S, Dd)`
  obtain ⟨p₂, hp₂⟩ := exists_eq_singleton_of_edges_meet hH hf.1 he'.1 hfe' hnfe'
  obtain ⟨p₄, hp₄⟩ := exists_eq_singleton_of_edges_meet hH he.1 hf'.1 hef'
    (by rw [Set.inter_comm]; exact hnf'e)
  have hB : B = {x : E | x ∈ extremePoints ℝ H ∧ x ∈ (e : Set E) ∧ x ∈ (f' : Set E)} ∪
      {x : E | x ∈ extremePoints ℝ H ∧ x ∈ (f : Set E) ∧ x ∈ (e' : Set E)} := by
    ext x
    constructor
    · rintro ⟨hxC, D, D', hD, hD', hxD, hxD'⟩
      have hxH := (mem_extremePoints_face_iff_cases.1 hxC).2
      replace hD : D ∈ S := hD
      replace hD' : D' ∈ Dd := hD'
      rw [hS] at hD
      rw [hDd] at hD'
      rcases hD with rfl | rfl <;> rcases hD' with rfl | rfl
      · exact (Set.disjoint_left.1 hdee' hxD hxD').elim
      · exact Or.inl ⟨hxH, hxD, hxD'⟩
      · exact Or.inr ⟨hxH, hxD, hxD'⟩
      · exact (Set.disjoint_left.1 hdff' hxD hxD').elim
    · rintro (⟨hxH, hxe, hxf'⟩ | ⟨hxH, hxf, hxe'⟩)
      · exact ⟨mem_extremePoints_face_iff_cases.2 ⟨he.2.1 hxe, hxH⟩, e, f', he, hf', hxe, hxf'⟩
      · exact ⟨mem_extremePoints_face_iff_cases.2 ⟨hf.2.1 hxf, hxH⟩, f, e', hf, he', hxf, hxe'⟩
  have hp24 : p₄ ≠ p₂ := by
    intro h
    have h₄ : p₄ ∈ ({p₄} : Set E) := rfl
    have h₂ : p₂ ∈ ({p₂} : Set E) := rfl
    rw [← hp₄] at h₄
    rw [← hp₂] at h₂
    exact Set.disjoint_left.1 hdee' h₄.2.1 (h ▸ h₂.2.2)
  have nS : S.ncard = 2 := by rw [hS, Set.ncard_pair hef]
  have nO : O.ncard = 0 := by rw [hO, Set.ncard_empty]
  have nDd : Dd.ncard = 2 := by rw [hDd, Set.ncard_pair he'f']
  have nB : B.ncard = 2 := by
    rw [hB, hp₄, hp₂, Set.singleton_union, Set.ncard_pair hp24]
  refine ⟨nS, nO, nDd, nB, ?_⟩
  rw [hcnt, nS, nO, nDd, nB]

/-- **Clause (c), type `(S,O,D,D)`** (`lem:square-cut` (c)): in the setting (SC), with the edges of
`C` listed cyclically as `e, f, e', f'`, `e ∈ S`, `f ∈ O` and `e', f' ∈ Dd`, we have `S = {e}`,
`O = {f}`, `Dd = {e', f'}` and `𝓑 = {f' ∩ e}`, so `|S| = 1`, `|O| = 1`, `|Dd| = 2`, `|𝓑| = 1` and
`f₃(H) = 9` (`squareCut_natCard_facets_eq`). -/
theorem squareCut_counts_of_on_cut (hH : PolytopeSet H)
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
    (𝒮[H, C, a₁, a₂]).ncard = 1 ∧ (𝒪[H, C, a₁, a₂, w]).ncard = 1 ∧
      (𝒟[H, C, a₁, a₂, w]).ncard = 2 ∧ (𝓑[H, C, a₁, a₂, w]).ncard = 1 ∧
      Nat.card {G : Face H // G.rank = 4} = 9 := by
  have hcnt := squareCut_natCard_facets_eq hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁
    hwR₂ ha₁R₂ ha₂R₁ hVH hquad
  have hSO := fun {K : Face H} (hK : K ∈ 𝒮[H, C, a₁, a₂]) ↦
    notMem_onCut_of_surviving (w := w) hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂
      ha₁R₂ ha₂R₁ hVH hK
  set S := 𝒮[H, C, a₁, a₂] with hSdef
  set O := 𝒪[H, C, a₁, a₂, w] with hOdef
  set Dd := 𝒟[H, C, a₁, a₂, w] with hDddef
  set B := 𝓑[H, C, a₁, a₂, w] with hBdef
  have hSD : ∀ {K : Face H}, K ∈ S → K ∉ Dd := fun hK hKD ↦ hKD.2.2.1 hK.2.2
  have hOD : ∀ {K : Face H}, K ∈ O → K ∉ Dd := fun hK hKD ↦ hKD.2.2.2 hK.2.2
  have hS : S = {e} := by
    ext K
    constructor
    · intro hK
      rcases hall K hK.1 hK.2.1 with rfl | rfl | rfl | rfl
      · exact rfl
      · exact absurd hf (hSO hK)
      · exact absurd he' (hSD hK)
      · exact absurd hf' (hSD hK)
    · rintro rfl
      exact he
  have hO : O = {f} := by
    ext K
    constructor
    · intro hK
      rcases hall K hK.1 hK.2.1 with rfl | rfl | rfl | rfl
      · exact absurd hK (hSO he)
      · exact rfl
      · exact absurd he' (hOD hK)
      · exact absurd hf' (hOD hK)
    · rintro rfl
      exact hf
  have hDd : Dd = {e', f'} := by
    ext K
    constructor
    · intro hK
      rcases hall K hK.1 hK.2.1 with rfl | rfl | rfl | rfl
      · exact absurd hK (hSD he)
      · exact absurd hK (hOD hf)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      exacts [he', hf']
  -- the corner of type `(S, Dd)`
  obtain ⟨p₄, hp₄⟩ := exists_eq_singleton_of_edges_meet hH he.1 hf'.1 hef'
    (by rw [Set.inter_comm]; exact hnf'e)
  have hB : B = {x : E | x ∈ extremePoints ℝ H ∧ x ∈ (e : Set E) ∧ x ∈ (f' : Set E)} := by
    ext x
    constructor
    · rintro ⟨hxC, D, D', hD, hD', hxD, hxD'⟩
      have hxH := (mem_extremePoints_face_iff_cases.1 hxC).2
      replace hD : D ∈ S := hD
      replace hD' : D' ∈ Dd := hD'
      rw [hS] at hD
      rw [hDd] at hD'
      rcases hD with rfl
      rcases hD' with rfl | rfl
      · exact (Set.disjoint_left.1 hdee' hxD hxD').elim
      · exact ⟨hxH, hxD, hxD'⟩
    · rintro ⟨hxH, hxe, hxf'⟩
      exact ⟨mem_extremePoints_face_iff_cases.2 ⟨he.2.1 hxe, hxH⟩, e, f', he, hf', hxe, hxf'⟩
  have nS : S.ncard = 1 := by rw [hS, Set.ncard_singleton]
  have nO : O.ncard = 1 := by rw [hO, Set.ncard_singleton]
  have nDd : Dd.ncard = 2 := by rw [hDd, Set.ncard_pair he'f']
  have nB : B.ncard = 1 := by rw [hB, hp₄, Set.ncard_singleton]
  refine ⟨nS, nO, nDd, nB, ?_⟩
  rw [hcnt, nS, nO, nDd, nB]

/-- **Clause (c), type `(S,D,D,D)`** (`lem:square-cut` (c)): in the setting (SC), with the edges of
`C` listed cyclically as `e, f, e', f'`, `e ∈ S` and `f, e', f' ∈ Dd`, we have `S = {e}`, `O = ∅`,
`Dd = {f, e', f'}` and `𝓑 = {e ∩ f, f' ∩ e}`, so `|S| = 1`, `|O| = 0`, `|Dd| = 3`, `|𝓑| = 2` and
`f₃(H) = 11` (`squareCut_natCard_facets_eq`). -/
theorem squareCut_counts_of_discarded (hH : PolytopeSet H)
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
    (𝒮[H, C, a₁, a₂]).ncard = 1 ∧ (𝒪[H, C, a₁, a₂, w]).ncard = 0 ∧
      (𝒟[H, C, a₁, a₂, w]).ncard = 3 ∧ (𝓑[H, C, a₁, a₂, w]).ncard = 2 ∧
      Nat.card {G : Face H // G.rank = 4} = 11 := by
  have hcnt := squareCut_natCard_facets_eq hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁
    hwR₂ ha₁R₂ ha₂R₁ hVH hquad
  have hSO := fun {K : Face H} (hK : K ∈ 𝒮[H, C, a₁, a₂]) ↦
    notMem_onCut_of_surviving (w := w) hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂
      ha₁R₂ ha₂R₁ hVH hK
  set S := 𝒮[H, C, a₁, a₂] with hSdef
  set O := 𝒪[H, C, a₁, a₂, w] with hOdef
  set Dd := 𝒟[H, C, a₁, a₂, w] with hDddef
  set B := 𝓑[H, C, a₁, a₂, w] with hBdef
  have hSD : ∀ {K : Face H}, K ∈ S → K ∉ Dd := fun hK hKD ↦ hKD.2.2.1 hK.2.2
  have hOD : ∀ {K : Face H}, K ∈ O → K ∉ Dd := fun hK hKD ↦ hKD.2.2.2 hK.2.2
  have hS : S = {e} := by
    ext K
    constructor
    · intro hK
      rcases hall K hK.1 hK.2.1 with rfl | rfl | rfl | rfl
      · exact rfl
      · exact absurd hf (hSD hK)
      · exact absurd he' (hSD hK)
      · exact absurd hf' (hSD hK)
    · rintro rfl
      exact he
  have hO : O = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun K hK ↦ ?_
    rcases hall K hK.1 hK.2.1 with rfl | rfl | rfl | rfl
    exacts [hSO he hK, hOD hK hf, hOD hK he', hOD hK hf']
  have hDd : Dd = {f, e', f'} := by
    ext K
    constructor
    · intro hK
      rcases hall K hK.1 hK.2.1 with rfl | rfl | rfl | rfl
      · exact absurd hK (hSD he)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      exacts [hf, he', hf']
  -- the two corners of type `(S, Dd)`
  obtain ⟨p₁, hp₁⟩ := exists_eq_singleton_of_edges_meet hH he.1 hf.1 hef hnef
  obtain ⟨p₄, hp₄⟩ := exists_eq_singleton_of_edges_meet hH he.1 hf'.1 hef'
    (by rw [Set.inter_comm]; exact hnf'e)
  have hB : B = {x : E | x ∈ extremePoints ℝ H ∧ x ∈ (e : Set E) ∧ x ∈ (f : Set E)} ∪
      {x : E | x ∈ extremePoints ℝ H ∧ x ∈ (e : Set E) ∧ x ∈ (f' : Set E)} := by
    ext x
    constructor
    · rintro ⟨hxC, D, D', hD, hD', hxD, hxD'⟩
      have hxH := (mem_extremePoints_face_iff_cases.1 hxC).2
      replace hD : D ∈ S := hD
      replace hD' : D' ∈ Dd := hD'
      rw [hS] at hD
      rw [hDd] at hD'
      rcases hD with rfl
      rcases hD' with rfl | rfl | rfl
      · exact Or.inl ⟨hxH, hxD, hxD'⟩
      · exact (Set.disjoint_left.1 hdee' hxD hxD').elim
      · exact Or.inr ⟨hxH, hxD, hxD'⟩
    · rintro (⟨hxH, hxe, hxf⟩ | ⟨hxH, hxe, hxf'⟩)
      · exact ⟨mem_extremePoints_face_iff_cases.2 ⟨he.2.1 hxe, hxH⟩, e, f, he, hf, hxe, hxf⟩
      · exact ⟨mem_extremePoints_face_iff_cases.2 ⟨he.2.1 hxe, hxH⟩, e, f', he, hf', hxe, hxf'⟩
  have hp14 : p₁ ≠ p₄ := by
    intro h
    have h₁ : p₁ ∈ ({p₁} : Set E) := rfl
    have h₄ : p₄ ∈ ({p₄} : Set E) := rfl
    rw [← hp₁] at h₁
    rw [← hp₄] at h₄
    exact Set.disjoint_left.1 hdff' h₁.2.2 (h ▸ h₄.2.2)
  have nS : S.ncard = 1 := by rw [hS, Set.ncard_singleton]
  have nO : O.ncard = 0 := by rw [hO, Set.ncard_empty]
  have nDd : Dd.ncard = 3 := by
    rw [hDd]
    exact Set.ncard_eq_three.2 ⟨f, e', f', hfe', hff', he'f', rfl⟩
  have nB : B.ncard = 2 := by
    rw [hB, hp₁, hp₄, Set.singleton_union, Set.ncard_pair hp14]
  refine ⟨nS, nO, nDd, nB, ?_⟩
  rw [hcnt, nS, nO, nDd, nB]

/-- **Clause (c), the facet counts** (`lem:square-cut` (c)): in the setting (SC) with the
conditions (SC2) at `w` and at `a₁`, `f₀(C) = 4` and the uniqueness of the quadrilateral,
`f₃(H) ∈ {9, 10, 11}`, `|𝓑| + |O| = 2` (the facets through `a₁, a₂, w`), and `f₃(H) = 9` exactly
when some edge of `C` is on the cut. The cyclic list `e, f, e', f'` of the edges comes from
`squareCut_exists_cyclic`; its three types are `squareCut_counts_of_surviving`,
`squareCut_counts_of_on_cut` and `squareCut_counts_of_discarded`. -/
theorem squareCut_natCard_facets_mem (hH : PolytopeSet H)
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
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4)
    (hquad : ∀ C' : Face H, C'.rank = 3 → C' ≠ C → (extremePoints ℝ (C' : Set E)).ncard = 3) :
    Nat.card {G : Face H // G.rank = 4} ∈ ({9, 10, 11} : Set ℕ) ∧
      (𝓑[H, C, a₁, a₂, w]).ncard + (𝒪[H, C, a₁, a₂, w]).ncard = 2 ∧
      (Nat.card {G : Face H // G.rank = 4} = 9 ↔ (𝒪[H, C, a₁, a₂, w]).Nonempty) := by
  have := hH.finite_face
  obtain ⟨e, f, e', f', -, -, -, -, -, -, -, -, hall, ⟨hef, -, hef', hfe', hff', he'f'⟩,
    hnef, hnfe', -, hnf'e, hdee', hdff', he, he', hf', hf⟩ :=
    squareCut_exists_cyclic hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12 ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁
      hVH hw3 ha₁3 hC4
  rcases hf with hf | hf | hf
  · obtain ⟨-, nO, -, nB, nF⟩ := squareCut_counts_of_surviving hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12
      ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hquad hall hef hef' hfe' he'f' hnfe' hnf'e hdee'
      hdff' he he' hf' hf
    refine ⟨Or.inr (Or.inl nF), by rw [nB, nO], ?_⟩
    rw [nF]
    exact ⟨fun h ↦ absurd h (by decide),
      fun hne ↦ absurd ((Set.ncard_eq_zero (Set.toFinite _)).1 nO) hne.ne_empty⟩
  · obtain ⟨-, nO, -, nB, nF⟩ := squareCut_counts_of_on_cut hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12
      ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hquad hall hef' he'f' hnf'e hdee' he he' hf' hf
    exact ⟨Or.inl nF, by rw [nB, nO], ⟨fun _ ↦ ⟨f, hf⟩, fun _ ↦ nF⟩⟩
  · obtain ⟨-, nO, -, nB, nF⟩ := squareCut_counts_of_discarded hH h4 hC3 hR₁ hR₂ hCR₁ hcov h12
      ha₁C ha₂C hV₁ hV₂ hwR₁ hwR₂ ha₁R₂ ha₂R₁ hVH hquad hall hef hef' hfe' hff' he'f' hnef hnf'e
      hdee' hdff' he he' hf' hf
    refine ⟨Or.inr (Or.inr nF), by rw [nB, nO], ?_⟩
    rw [nF]
    exact ⟨fun h ↦ absurd h (by decide),
      fun hne ↦ absurd ((Set.ncard_eq_zero (Set.toFinite _)).1 nO) hne.ne_empty⟩

end Setting

end PolytopeSet

end KalaiD5
