module

public import KalaiD5.Geometry.SimplexProductType
public import KalaiD5.LocalGeometry.ProductTypeFaces

@[expose] public section

/-!
# The grid of a triangle product

Blueprint node `lem:product-grid`; manuscript `kalai_d5_reduced.tex` L315–L318, L323–L324,
L332–L333.

General (no dimension five, no central symmetry): let `X` be a polytope with
`CombEquiv X (simplexModel 2 ×ˢ simplexModel 2)`, and `ρ`, `ω` the facet and vertex bijections of
`PolytopeSet.exists_facetEquiv_of_combEquiv_simplexModel_prod` (with `p = q = 2`), so that the vertex
`ω (i, j)` lies in every facet `ρ k` except `A i = ρ (inl i)` and `B j = ρ (inr j)`. Only the
incidence of `ρ` and `ω` and the face poset of `X` are used. A *square* of `X` is a face of rank
`3` with four vertices.

* `typeD_grid_mem_extremePoints_facet` (a): the vertices of the facet `ρ k`;
* `typeD_grid_square` (b): `A i ∩ B j` is a square with the stated vertices;
  `typeD_grid_square_injective`: the nine squares are distinct;
  `typeD_grid_exists_eq_square`: every square is one of them;
* `typeD_grid_square_subset_facet_iff` (c): the facets containing `A i ∩ B j`;
* `typeD_grid_eq_of_notMem` (d): `ω (i, j)` is the only vertex in neither `A i` nor `B j`;
* `typeD_ncard_extremePoints_le_three_of_disjoint` (e): a face disjoint from a square has at most
  three vertices;
* `typeD_inter_nonempty` (f): two faces, each a square or a facet, meet.

The incidence computations are `Fin 3` case analyses by `decide`.
-/

open Set Module

namespace KalaiD5

namespace CombEquiv

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Incidence and vertices of intersections of facets -/

private theorem face_extremePoints (K : Face X) :
    extremePoints ℝ (K : Set E) = (K : Set E) ∩ extremePoints ℝ X :=
  K.isFaceOf.extremePoints_eq

private theorem face_extremePoints_inter (K K' : Face X) :
    extremePoints ℝ ((K : Set E) ∩ (K' : Set E)) =
      extremePoints ℝ (K : Set E) ∩ extremePoints ℝ (K' : Set E) :=
  K.isFaceOf.extremePoints_inter K'.isFaceOf

private theorem grid_mem_iff {ρ : Fin 3 ⊕ Fin 3 ≃ {G : Face X // G.rank = 4}}
    {ω : Fin 3 × Fin 3 ≃ extremePoints ℝ X}
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face X) : Set E) ↔ k = Sum.inl i ∨ k = Sum.inr j)
    (i j k) : (ω (i, j) : E) ∈ ((ρ k : Face X) : Set E) ↔ k ≠ Sum.inl i ∧ k ≠ Sum.inr j := by
  have := hρω i j k
  rw [← not_iff_not, this]
  tauto

/-- The vertices of the intersection of two facets `ρ k`, `ρ k'` are the corners lying in both. -/
private theorem grid_extremePoints_inter {ρ : Fin 3 ⊕ Fin 3 ≃ {G : Face X // G.rank = 4}}
    {ω : Fin 3 × Fin 3 ≃ extremePoints ℝ X}
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face X) : Set E) ↔ k = Sum.inl i ∨ k = Sum.inr j)
    (k k' : Fin 3 ⊕ Fin 3) :
    extremePoints ℝ (((ρ k : Face X) : Set E) ∩ ((ρ k' : Face X) : Set E)) =
      (fun p : Fin 3 × Fin 3 ↦ (ω p : E)) ''
        {p | k ≠ Sum.inl p.1 ∧ k ≠ Sum.inr p.2 ∧ k' ≠ Sum.inl p.1 ∧ k' ≠ Sum.inr p.2} := by
  rw [face_extremePoints_inter, face_extremePoints, face_extremePoints]
  ext x
  constructor
  · rintro ⟨⟨hxk, hxX⟩, ⟨hxk', -⟩⟩
    obtain ⟨p, hp⟩ := ω.surjective ⟨x, hxX⟩
    obtain ⟨i, j⟩ := p
    have hx : (ω (i, j) : E) = x := congrArg Subtype.val hp
    subst hx
    rw [grid_mem_iff hρω] at hxk hxk'
    exact ⟨(i, j), ⟨hxk.1, hxk.2, hxk'.1, hxk'.2⟩, rfl⟩
  · rintro ⟨⟨i, j⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨⟨?_, (ω (i, j)).2⟩, ⟨?_, (ω (i, j)).2⟩⟩
    · exact (grid_mem_iff hρω i j k).2 ⟨h1, h2⟩
    · exact (grid_mem_iff hρω i j k').2 ⟨h3, h4⟩

/-- The number of vertices of the intersection of two facets, as a finite count. -/
private theorem grid_ncard_extremePoints_inter {ρ : Fin 3 ⊕ Fin 3 ≃ {G : Face X // G.rank = 4}}
    {ω : Fin 3 × Fin 3 ≃ extremePoints ℝ X}
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face X) : Set E) ↔ k = Sum.inl i ∨ k = Sum.inr j)
    (k k' : Fin 3 ⊕ Fin 3) :
    (extremePoints ℝ (((ρ k : Face X) : Set E) ∩ ((ρ k' : Face X) : Set E))).ncard =
      (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
        k ≠ Sum.inl p.1 ∧ k ≠ Sum.inr p.2 ∧ k' ≠ Sum.inl p.1 ∧ k' ≠ Sum.inr p.2).card := by
  have hinj : Function.Injective fun p : Fin 3 × Fin 3 ↦ (ω p : E) :=
    Subtype.val_injective.comp ω.injective
  rw [grid_extremePoints_inter hρω, Set.ncard_image_of_injective _ hinj]
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp

/-! ### Finite facts on `Fin 3 ⊕ Fin 3` -/

private theorem fin_count_inl_inr (i j : Fin 3) :
    (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
      (Sum.inl i : Fin 3 ⊕ Fin 3) ≠ Sum.inl p.1 ∧ (Sum.inl i : Fin 3 ⊕ Fin 3) ≠ Sum.inr p.2 ∧
        (Sum.inr j : Fin 3 ⊕ Fin 3) ≠ Sum.inl p.1 ∧
          (Sum.inr j : Fin 3 ⊕ Fin 3) ≠ Sum.inr p.2).card = 4 := by
  revert i j; decide

private theorem fin_count_ne (k k' : Fin 3 ⊕ Fin 3) (hk : k ≠ k')
    (h4 : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
      k ≠ Sum.inl p.1 ∧ k ≠ Sum.inr p.2 ∧ k' ≠ Sum.inl p.1 ∧ k' ≠ Sum.inr p.2).card = 4) :
    (∃ i j, k = Sum.inl i ∧ k' = Sum.inr j) ∨ (∃ i j, k = Sum.inr j ∧ k' = Sum.inl i) := by
  revert k k'; decide

private theorem fin_exists_ne (i : Fin 3) : ∃ a : Fin 3, a ≠ i := by
  revert i; decide

private theorem fin_eq_of_forall (i i' j j' : Fin 3)
    (h : ∀ a b : Fin 3, a ≠ i' → b ≠ j' → a ≠ i ∧ b ≠ j) : i = i' ∧ j = j' := by
  revert i i' j j'; decide

private theorem fin_facet_inter_square (k : Fin 3 ⊕ Fin 3) (i j : Fin 3) :
    ∃ a b : Fin 3, a ≠ i ∧ b ≠ j ∧ k ≠ Sum.inl a ∧ k ≠ Sum.inr b := by
  revert k i j; decide

private theorem fin_facet_inter_facet (k k' : Fin 3 ⊕ Fin 3) :
    ∃ a b : Fin 3, k ≠ Sum.inl a ∧ k ≠ Sum.inr b ∧ k' ≠ Sum.inl a ∧ k' ≠ Sum.inr b := by
  revert k k'; decide

private theorem fin_subset_facet (i j : Fin 3) (k : Fin 3 ⊕ Fin 3)
    (h : ∀ a b : Fin 3, a ≠ i → b ≠ j → k ≠ Sum.inl a ∧ k ≠ Sum.inr b) :
    k = Sum.inl i ∨ k = Sum.inr j := by
  revert i j k; decide

/-! ### (a) The vertices of a facet -/

/-- **Lemma `lem:product-grid` (a)**: the vertices of the facet `ρ k` are the corners `ω (i, j)`
with `k ≠ inl i` and `k ≠ inr j`; for `k = inl i₀` these are the corners with `i ≠ i₀`. -/
theorem typeD_grid_mem_extremePoints_facet {ρ : Fin 3 ⊕ Fin 3 ≃ {G : Face X // G.rank = 4}}
    {ω : Fin 3 × Fin 3 ≃ extremePoints ℝ X}
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face X) : Set E) ↔ k = Sum.inl i ∨ k = Sum.inr j)
    (k : Fin 3 ⊕ Fin 3) (x : E) :
    x ∈ extremePoints ℝ ((ρ k : Face X) : Set E) ↔
      ∃ i j, x = ω (i, j) ∧ k ≠ Sum.inl i ∧ k ≠ Sum.inr j := by
  rw [face_extremePoints]
  constructor
  · rintro ⟨hxk, hxX⟩
    obtain ⟨p, hp⟩ := ω.surjective ⟨x, hxX⟩
    obtain ⟨i, j⟩ := p
    have hx : (ω (i, j) : E) = x := congrArg Subtype.val hp
    subst hx
    exact ⟨i, j, rfl, (grid_mem_iff hρω i j k).1 hxk⟩
  · rintro ⟨i, j, rfl, h1, h2⟩
    exact ⟨(grid_mem_iff hρω i j k).2 ⟨h1, h2⟩, (ω (i, j)).2⟩

/-! ### (b) The squares -/

/-- The vertices of `A i ∩ B j` are the corners `ω (i', j')` with `i' ≠ i` and `j' ≠ j`. -/
private theorem grid_extremePoints_square {ρ : Fin 3 ⊕ Fin 3 ≃ {G : Face X // G.rank = 4}}
    {ω : Fin 3 × Fin 3 ≃ extremePoints ℝ X}
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face X) : Set E) ↔ k = Sum.inl i ∨ k = Sum.inr j)
    (i j : Fin 3) (x : E) :
    x ∈ extremePoints ℝ (((ρ (Sum.inl i) : Face X) : Set E) ∩ ((ρ (Sum.inr j) : Face X) : Set E)) ↔
      ∃ i' j', x = ω (i', j') ∧ i' ≠ i ∧ j' ≠ j := by
  rw [grid_extremePoints_inter hρω]
  constructor
  · rintro ⟨⟨i', j'⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
    simp only [ne_eq, Sum.inl.injEq, Sum.inr.injEq] at h1 h4
    exact ⟨i', j', rfl, fun h => h1 h.symm, fun h => h4 h.symm⟩
  · rintro ⟨i', j', rfl, h1, h2⟩
    exact ⟨(i', j'), by simp [h1.symm, h2.symm], rfl⟩

/-- The rank of the top face of `X` is `5`, given `dim X = 4`. -/
private theorem grid_rank_top (hX : PolytopeSet X) (hdim : finrank ℝ (vectorSpan ℝ X) = 2 + 2)
    {ω : Fin 3 × Fin 3 ≃ extremePoints ℝ X} :
    (⟨X, IsFaceOf.self hX.convex⟩ : Face X).rank = 5 := by
  have hne : X.Nonempty := ⟨(ω (0, 0) : E), (ω (0, 0)).2.1⟩
  rw [Face.rank_eq_finrank_vectorSpan_add_one _ hne]
  exact congrArg (· + 1) hdim

/-- A face with at least three vertices has rank at least `3`. -/
private theorem grid_three_le_rank (hX : PolytopeSet X) (C : Face X)
    (h : 3 ≤ (extremePoints ℝ (C : Set E)).ncard) : 3 ≤ C.rank := by
  by_contra hlt
  have hC : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hX
  have hfin : (extremePoints ℝ (C : Set E)).ncard ≤ 2 := by
    have : C.rank = 0 ∨ C.rank = 1 ∨ C.rank = 2 := by omega
    rcases this with h0 | h1 | h2
    · rw [Face.rank_eq_zero_iff] at h0
      simp [h0]
    · obtain ⟨v, -, hv⟩ := (Face.rank_eq_one_iff hX C).1 h1
      rw [hv, extremePoints_singleton, Set.ncard_singleton]
      omega
    · obtain ⟨v, -, w, -, -, hvw⟩ := (Face.rank_eq_two_iff hX C).1 h2
      rw [hvw, extremePoints_segment]
      exact (Set.ncard_insert_le _ _).trans (by simp)
  omega

/-- **Lemma `lem:product-grid` (b)**: `A i ∩ B j` is a square (a face of rank `3`) whose vertices are
`ω (i', j')` with `i' ≠ i` and `j' ≠ j`; it has four vertices. -/
theorem typeD_grid_square (hX : PolytopeSet X) {ρ : Fin 3 ⊕ Fin 3 ≃ {G : Face X // G.rank = 4}}
    {ω : Fin 3 × Fin 3 ≃ extremePoints ℝ X}
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face X) : Set E) ↔ k = Sum.inl i ∨ k = Sum.inr j)
    (i j : Fin 3) :
    ∃ C : Face X, (C : Set E) = ((ρ (Sum.inl i) : Face X) : Set E) ∩ ((ρ (Sum.inr j) : Face X) : Set E) ∧
      C.rank = 3 ∧
      (∀ x, x ∈ extremePoints ℝ (((ρ (Sum.inl i) : Face X) : Set E) ∩
          ((ρ (Sum.inr j) : Face X) : Set E)) ↔ ∃ i' j', x = ω (i', j') ∧ i' ≠ i ∧ j' ≠ j) ∧
      (extremePoints ℝ (((ρ (Sum.inl i) : Face X) : Set E) ∩
          ((ρ (Sum.inr j) : Face X) : Set E))).ncard = 4 := by
  let C : Face X := ⟨_, (ρ (Sum.inl i) : Face X).isFaceOf.inter (ρ (Sum.inr j) : Face X).isFaceOf⟩
  have h4 := (grid_ncard_extremePoints_inter hρω (Sum.inl i) (Sum.inr j)).trans
    (fin_count_inl_inr i j)
  have h4C : (extremePoints ℝ (C : Set E)).ncard = 4 := h4
  have hrk3 : 3 ≤ C.rank := grid_three_le_rank hX C (by omega)
  have hlt : C < (ρ (Sum.inl i) : Face X) := by
    refine lt_of_le_of_ne (fun x hx => hx.1) fun h => ?_
    obtain ⟨a, ha⟩ := fin_exists_ne i
    have hv : (ω (a, j) : E) ∈ ((ρ (Sum.inl i) : Face X) : Set E) := by
      rw [grid_mem_iff hρω]
      exact ⟨fun h' => ha (Sum.inl_injective h').symm, Sum.inl_ne_inr⟩
    have hvC : (ω (a, j) : E) ∈ (C : Set E) := by
      rw [h]
      exact hv
    have := (grid_mem_iff hρω a j (Sum.inr j)).1 hvC.2
    exact this.2 rfl
  have hr := Face.rank_strictMono hX hlt
  have hA := (ρ (Sum.inl i)).2
  refine ⟨C, rfl, by omega, grid_extremePoints_square hρω i j, h4⟩

/-- **Lemma `lem:product-grid` (b)**: the nine squares `A i ∩ B j` are pairwise distinct. -/
theorem typeD_grid_square_injective {ρ : Fin 3 ⊕ Fin 3 ≃ {G : Face X // G.rank = 4}}
    {ω : Fin 3 × Fin 3 ≃ extremePoints ℝ X}
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face X) : Set E) ↔ k = Sum.inl i ∨ k = Sum.inr j)
    {i j i' j' : Fin 3}
    (h : ((ρ (Sum.inl i) : Face X) : Set E) ∩ ((ρ (Sum.inr j) : Face X) : Set E) =
      ((ρ (Sum.inl i') : Face X) : Set E) ∩ ((ρ (Sum.inr j') : Face X) : Set E)) :
    i = i' ∧ j = j' := by
  have hinj : Function.Injective fun p : Fin 3 × Fin 3 ↦ (ω p : E) :=
    Subtype.val_injective.comp ω.injective
  refine fin_eq_of_forall i i' j j' fun a b ha hb => ?_
  have h1 := (grid_extremePoints_square hρω i' j' (ω (a, b))).2 ⟨a, b, rfl, ha, hb⟩
  rw [← h] at h1
  obtain ⟨a', b', hab, ha', hb'⟩ := (grid_extremePoints_square hρω i j _).1 h1
  have := hinj hab
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨ha', hb'⟩

/-! ### Facets and squares meet -/

/-- A facet meets every square `A i ∩ B j`. -/
private theorem grid_facet_inter_square {ρ : Fin 3 ⊕ Fin 3 ≃ {G : Face X // G.rank = 4}}
    {ω : Fin 3 × Fin 3 ≃ extremePoints ℝ X}
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face X) : Set E) ↔ k = Sum.inl i ∨ k = Sum.inr j)
    (k : Fin 3 ⊕ Fin 3) (i j : Fin 3) :
    (((ρ k : Face X) : Set E) ∩
      (((ρ (Sum.inl i) : Face X) : Set E) ∩ ((ρ (Sum.inr j) : Face X) : Set E))).Nonempty := by
  obtain ⟨a, b, ha, hb, h1, h2⟩ := fin_facet_inter_square k i j
  refine ⟨ω (a, b), (grid_mem_iff hρω a b k).2 ⟨h1, h2⟩, ?_, ?_⟩
  · exact (grid_mem_iff hρω a b _).2 ⟨fun h => ha (Sum.inl_injective h).symm, Sum.inl_ne_inr⟩
  · exact (grid_mem_iff hρω a b _).2 ⟨Sum.inr_ne_inl, fun h => hb (Sum.inr_injective h).symm⟩

/-- A face of rank `4` is one of the facets `ρ k`. -/
private theorem grid_exists_facet {ρ : Fin 3 ⊕ Fin 3 ≃ {G : Face X // G.rank = 4}}
    (K : Face X) (hK : K.rank = 4) : ∃ k, (ρ k : Face X) = K := by
  obtain ⟨k, hk⟩ := ρ.surjective ⟨K, hK⟩
  exact ⟨k, congrArg Subtype.val hk⟩

/-! ### (b) Every square is some `A i ∩ B j` -/

/-- **Lemma `lem:product-grid` (b)**: every square of `X` is one of the nine `A i ∩ B j`. -/
theorem typeD_grid_exists_eq_square (hX : PolytopeSet X)
    (hD : CombEquiv X (simplexModel 2 ×ˢ simplexModel 2))
    {ρ : Fin 3 ⊕ Fin 3 ≃ {G : Face X // G.rank = 4}}
    {ω : Fin 3 × Fin 3 ≃ extremePoints ℝ X}
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face X) : Set E) ↔ k = Sum.inl i ∨ k = Sum.inr j) :
    ∀ C : Face X, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 4 →
      ∃ i j, (C : Set E) = ((ρ (Sum.inl i) : Face X) : Set E) ∩ ((ρ (Sum.inr j) : Face X) : Set E) := by
  intro C hC h4
  obtain ⟨hdim, -⟩ := PolytopeSet.exists_facetEquiv_of_combEquiv_simplexModel_prod hX
    (by norm_num) (by norm_num) hD
  let T : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  have hT : T.rank = 5 := grid_rank_top hX hdim (ω := ω)
  have hCT : C ≤ T := fun x hx => C.isFaceOf.isExtreme.subset hx
  obtain ⟨hcard, hmid⟩ := Face.ncard_Ioo_eq_two hX hCT (by omega)
  obtain ⟨R, R', hne, hset⟩ := Set.ncard_eq_two.1 hcard
  have hR : R ∈ Set.Ioo C T := by rw [hset]; simp
  have hR' : R' ∈ Set.Ioo C T := by rw [hset]; simp
  have hrR : R.rank = 4 := by have := hmid R hR; omega
  have hrR' : R'.rank = 4 := by have := hmid R' hR'; omega
  obtain ⟨k, hk⟩ := grid_exists_facet (ρ := ρ) R hrR
  obtain ⟨k', hk'⟩ := grid_exists_facet (ρ := ρ) R' hrR'
  have hinter : (R : Set E) ∩ (R' : Set E) = (C : Set E) :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hR.1.le hR'.1.le (by omega) (by omega) hne
  subst hk hk'
  have hkk : k ≠ k' := fun h => hne (by rw [h])
  have h4' := (grid_ncard_extremePoints_inter hρω k k').symm.trans
    ((congrArg (fun S : Set E => (extremePoints ℝ S).ncard) hinter).trans h4)
  rcases fin_count_ne k k' hkk h4' with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩
  · exact ⟨i, j, hinter.symm⟩
  · exact ⟨i, j, by rw [← hinter, Set.inter_comm]⟩

/-! ### (c) Facets containing a square -/

/-- **Lemma `lem:product-grid` (c)**: the facets containing `A i ∩ B j` are `A i` and `B j`. -/
theorem typeD_grid_square_subset_facet_iff {ρ : Fin 3 ⊕ Fin 3 ≃ {G : Face X // G.rank = 4}}
    {ω : Fin 3 × Fin 3 ≃ extremePoints ℝ X}
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face X) : Set E) ↔ k = Sum.inl i ∨ k = Sum.inr j)
    (i j : Fin 3) (k : Fin 3 ⊕ Fin 3) :
    ((ρ (Sum.inl i) : Face X) : Set E) ∩ ((ρ (Sum.inr j) : Face X) : Set E) ⊆
        ((ρ k : Face X) : Set E) ↔ k = Sum.inl i ∨ k = Sum.inr j := by
  constructor
  · intro h
    refine fin_subset_facet i j k fun a b ha hb => ?_
    have hmem : (ω (a, b) : E) ∈ ((ρ (Sum.inl i) : Face X) : Set E) ∩
        ((ρ (Sum.inr j) : Face X) : Set E) :=
      ⟨(grid_mem_iff hρω a b _).2 ⟨fun h => ha (Sum.inl_injective h).symm, Sum.inl_ne_inr⟩,
        (grid_mem_iff hρω a b _).2 ⟨Sum.inr_ne_inl, fun h => hb (Sum.inr_injective h).symm⟩⟩
    exact (grid_mem_iff hρω a b k).1 (h hmem)
  · rintro (rfl | rfl) x hx
    · exact hx.1
    · exact hx.2

/-! ### (d) The unique vertex outside `A i` and `B j` -/

/-- **Lemma `lem:product-grid` (d)**: `ω (i, j)` is the only vertex of `X` in neither `A i` nor
`B j`. -/
theorem typeD_grid_eq_of_notMem {ρ : Fin 3 ⊕ Fin 3 ≃ {G : Face X // G.rank = 4}}
    {ω : Fin 3 × Fin 3 ≃ extremePoints ℝ X}
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face X) : Set E) ↔ k = Sum.inl i ∨ k = Sum.inr j)
    (i j : Fin 3) (x : E) (hx : x ∈ extremePoints ℝ X)
    (hA : x ∉ ((ρ (Sum.inl i) : Face X) : Set E)) (hB : x ∉ ((ρ (Sum.inr j) : Face X) : Set E)) :
    x = ω (i, j) := by
  obtain ⟨⟨a, b⟩, hp⟩ := ω.surjective ⟨x, hx⟩
  have hxe : (ω (a, b) : E) = x := congrArg Subtype.val hp
  subst hxe
  have h1 := (hρω a b (Sum.inl i)).1 hA
  have h2 := (hρω a b (Sum.inr j)).1 hB
  simp only [Sum.inl.injEq, reduceCtorEq, or_false, Sum.inr.injEq, false_or] at h1 h2
  subst h1 h2
  rfl

/-! ### (e), (f) Disjointness and meeting -/

/-- **Lemma `lem:product-grid` (e)**: a face disjoint from a square has at most three vertices. -/
theorem typeD_ncard_extremePoints_le_three_of_disjoint (hX : PolytopeSet X)
    (hD : CombEquiv X (simplexModel 2 ×ˢ simplexModel 2)) :
    ∀ C K : Face X, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 4 →
      Disjoint (C : Set E) (K : Set E) → (extremePoints ℝ (K : Set E)).ncard ≤ 3 := by
  intro C K hC h4 hdisj
  obtain ⟨hdim, ρ, ω, hρω⟩ := PolytopeSet.exists_facetEquiv_of_combEquiv_simplexModel_prod hX
    (by norm_num) (by norm_num) hD
  obtain ⟨i, j, hCij⟩ := typeD_grid_exists_eq_square hX hD hρω C hC h4
  have hne : ∀ k : Fin 3 ⊕ Fin 3, ((C : Set E) ∩ ((ρ k : Face X) : Set E)).Nonempty := fun k => by
    rw [hCij, Set.inter_comm]
    exact grid_facet_inter_square hρω k i j
  have hCne : (C : Set E).Nonempty := (hne (Sum.inl 0)).mono Set.inter_subset_left
  have hdisj' := Set.disjoint_iff_inter_eq_empty.1 hdisj
  by_contra hlt
  push Not at hlt
  let T : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  have hT : T.rank = 5 := grid_rank_top hX hdim (ω := ω)
  have hKT : K ≤ T := fun x hx => K.isFaceOf.isExtreme.subset hx
  have hrK : K.rank ≤ 5 := hT ▸ (Face.rank_strictMono hX).monotone hKT
  by_cases h3 : K.rank ≤ 3
  · have hle := (typeD_faces hX hD).1 K h3
    have h4K : (extremePoints ℝ (K : Set E)).ncard = 4 := by omega
    exact (Set.nonempty_iff_ne_empty.1
      ((typeD_faces hX hD).2.2.2 C K (by omega) h3 h4 h4K)) hdisj'
  · have hr : K.rank = 4 ∨ K.rank = 5 := by omega
    rcases hr with hr | hr
    · obtain ⟨k, rfl⟩ := grid_exists_facet (ρ := ρ) K hr
      exact (Set.nonempty_iff_ne_empty.1 (hne k)) hdisj'
    · have hKeq : K = T := by
        refine hKT.eq_of_not_lt fun hlt' => ?_
        have := Face.rank_strictMono hX hlt'
        omega
      have hKX : (K : Set E) = X := by rw [hKeq]; rfl
      obtain ⟨x, hx⟩ := hCne
      exact Set.disjoint_left.1 hdisj hx (by rw [hKX]; exact C.isFaceOf.isExtreme.subset hx)

/-- **Lemma `lem:product-grid` (f)**: two faces of `X`, each a square or a facet, meet. -/
theorem typeD_inter_nonempty (hX : PolytopeSet X)
    (hD : CombEquiv X (simplexModel 2 ×ˢ simplexModel 2)) :
    ∀ K K' : Face X,
      (K.rank = 4 ∨ (K.rank = 3 ∧ (extremePoints ℝ (K : Set E)).ncard = 4)) →
      (K'.rank = 4 ∨ (K'.rank = 3 ∧ (extremePoints ℝ (K' : Set E)).ncard = 4)) →
      ((K : Set E) ∩ K').Nonempty := by
  intro K K' hK hK'
  obtain ⟨-, ρ, ω, hρω⟩ := PolytopeSet.exists_facetEquiv_of_combEquiv_simplexModel_prod hX
    (by norm_num) (by norm_num) hD
  have hfs : ∀ (k : Fin 3 ⊕ Fin 3) (S : Face X), S.rank = 3 →
      (extremePoints ℝ (S : Set E)).ncard = 4 →
        (((ρ k : Face X) : Set E) ∩ (S : Set E)).Nonempty := by
    intro k S hS h4
    obtain ⟨i, j, hSij⟩ := typeD_grid_exists_eq_square hX hD hρω S hS h4
    rw [hSij]
    exact grid_facet_inter_square hρω k i j
  rcases hK with hK | ⟨hK3, hK4⟩ <;> rcases hK' with hK' | ⟨hK'3, hK'4⟩
  · obtain ⟨k, rfl⟩ := grid_exists_facet (ρ := ρ) K hK
    obtain ⟨k', rfl⟩ := grid_exists_facet (ρ := ρ) K' hK'
    obtain ⟨a, b, h1, h2, h3, h4⟩ := fin_facet_inter_facet k k'
    exact ⟨ω (a, b), (grid_mem_iff hρω a b k).2 ⟨h1, h2⟩, (grid_mem_iff hρω a b k').2 ⟨h3, h4⟩⟩
  · obtain ⟨k, rfl⟩ := grid_exists_facet (ρ := ρ) K hK
    exact hfs k K' hK'3 hK'4
  · obtain ⟨k', rfl⟩ := grid_exists_facet (ρ := ρ) K' hK'
    rw [Set.inter_comm]
    exact hfs k' K hK3 hK4
  · exact (typeD_faces hX hD).2.2.2 K K' hK3.le hK'3.le hK4 hK'4

end CombEquiv

end KalaiD5
