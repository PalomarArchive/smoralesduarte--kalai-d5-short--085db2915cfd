module

public import KalaiD5.Geometry.PolygonLink2
public import KalaiD5.Short.Basic

@[expose] public section

/-!
# The trace of a further facet of the polygonal link on a facet

Blueprint node `lem:square-links` (general face-lattice part); manuscript `kalai_d5_reduced.tex`
L321–L322, L329, L332.

We work in the situation of `PolytopeSet.triangle_test` (`KalaiD5/Geometry/PolygonLink2.lean`): `X` is
a polytope of dimension `d`, `C` a face with `rk C + 2 = d`, `F` a facet containing `C`, `P ≠ P'`
ridges between `C` and `F`, and `G, G'` the other facets through `P, P'`. No dimension-five
hypothesis and no central symmetry is used.

* `PolytopeSet.coe_inter_eq_of_facet_ne_of_triangle`: every facet `H ⊇ C` with
  `H ∉ {F, G, G'}` satisfies `H ∩ F = C`.
* `PolytopeSet.exists_facet_ne_of_natCard_facets_ne_three`: if the number of facets through `C` is
  not `3`, then it is at least `4` and, for any `F, G, G'`, there is a facet `H ⊇ C` with
  `H ∉ {F, G, G'}`.

There is no new definition.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Trace of a further facet on a facet.** In the situation of `PolytopeSet.triangle_test`, every
facet `H` containing `C`, other than `F`, `G`, `G'`, meets `F` exactly in `C`. -/
theorem PolytopeSet.coe_inter_eq_of_facet_ne_of_triangle {X : Set E} (hX : PolytopeSet X) {d : ℕ}
    (hd : finrank ℝ (vectorSpan ℝ X) = d) {C : Face X} (hC : C.rank + 2 = d)
    {F P P' G G' : Face X} (hF : F.rank = d) (hCF : C ≤ F) (hP : P.rank + 1 = d)
    (hP' : P'.rank + 1 = d) (hPP' : P ≠ P') (hCP : C ≤ P) (hCP' : C ≤ P') (hPF : P ≤ F)
    (hP'F : P' ≤ F) (hG : G.rank = d) (hG' : G'.rank = d) (hPG : P ≤ G) (hP'G' : P' ≤ G')
    (hGF : G ≠ F) (hG'F : G' ≠ F) {H : Face X} (hH : H.rank = d) (hCH : C ≤ H) (hHF : H ≠ F)
    (hHG : H ≠ G) (hHG' : H ≠ G') : (H : Set E) ∩ F = C := by
  have hne : X.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at hd
    omega
  have htop := Face.rank_mk_self hX hne
  -- the facets through a ridge `R ≤ F` are `F` and one other
  have hfacets : ∀ R F' G'' : Face X, R.rank + 1 = d → R ≤ F' → R ≤ G'' → F'.rank = d →
      G''.rank = d → G'' ≠ F' → ∀ K : Face X, R ≤ K → K.rank = d → K = F' ∨ K = G'' := by
    intro R F' G'' hR hRF' hRG'' hF' hG'' hne' K hRK hK
    have h2 := Face.ncard_covers_eq_two_of_rank_add_two hX R (by rw [htop]; omega)
    have hsub : ({F', G''} : Set (Face X)) ⊆ {H : Face X | R < H ∧ H.rank = R.rank + 1} := by
      rintro x (rfl | rfl)
      · exact ⟨lt_of_le_of_ne hRF' fun h ↦ by rw [← h] at hF'; omega, by omega⟩
      · exact ⟨lt_of_le_of_ne hRG'' fun h ↦ by rw [← h] at hG''; omega, by omega⟩
    have hfin : ({H : Face X | R < H ∧ H.rank = R.rank + 1}).Finite :=
      Set.finite_of_ncard_pos (by omega)
    have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [h2, Set.ncard_pair hne'.symm]) hfin
    have hKmem : K ∈ {H : Face X | R < H ∧ H.rank = R.rank + 1} :=
      ⟨lt_of_le_of_ne hRK fun h ↦ by rw [← h] at hK; omega, by omega⟩
    rw [← heq] at hKmem
    simpa using hKmem
  -- `H ∩ F` is a face
  set K : Face X := ⟨(H : Set E) ∩ F, H.isFaceOf.inter F.isFaceOf⟩ with hK
  have hKF : K ≤ F := fun z hz ↦ hz.2
  have hKH : K ≤ H := fun z hz ↦ hz.1
  have hCK : C ≤ K := fun z hz ↦ ⟨hCH hz, hCF hz⟩
  have hKFne : K ≠ F := fun h ↦ hHF (by
    have hFH : F ≤ H := h ▸ hKH
    exact (hFH.lt_or_eq.resolve_left fun hlt ↦ by
      have := Face.rank_strictMono hX hlt; omega).symm)
  have hKFlt : K < F := lt_of_le_of_ne hKF hKFne
  by_contra hne'
  have hCKne : C ≠ K := fun h ↦ hne' (congrArg (fun L : Face X ↦ (L : Set E)) h.symm)
  have hCKlt : C < K := lt_of_le_of_ne hCK hCKne
  -- `K` lies strictly between `C` and `F`, so is `P` or `P'`
  obtain ⟨hIoo, -⟩ := Face.ncard_Ioo_eq_two hX hCF (show F.rank = C.rank + 2 by omega)
  have hPmem : P ∈ Set.Ioo C F := ⟨lt_of_le_of_ne hCP fun h ↦ by rw [← h] at hP; omega,
    lt_of_le_of_ne hPF fun h ↦ by rw [h] at hP; omega⟩
  have hP'mem : P' ∈ Set.Ioo C F := ⟨lt_of_le_of_ne hCP' fun h ↦ by rw [← h] at hP'; omega,
    lt_of_le_of_ne hP'F fun h ↦ by rw [h] at hP'; omega⟩
  have hfin : (Set.Ioo C F).Finite := Set.finite_of_ncard_pos (by omega)
  have heq : ({P, P'} : Set (Face X)) = Set.Ioo C F :=
    Set.eq_of_subset_of_ncard_le (by rintro x (rfl | rfl) <;> assumption)
      (by rw [hIoo, Set.ncard_pair hPP']) hfin
  have hKmem : K ∈ ({P, P'} : Set (Face X)) := heq ▸ ⟨hCKlt, hKFlt⟩
  rcases hKmem with rfl | hK'
  · rcases hfacets K F G hP hPF hPG hF hG hGF H hKH hH with h | h
    · exact hHF h
    · exact hHG h
  · rw [mem_singleton_iff] at hK'
    rw [hK'] at hKH
    rcases hfacets P' F G' hP' hP'F hP'G' hF hG' hG'F H hKH hH with h | h
    · exact hHF h
    · exact hHG' h

/-- **A facet outside three given ones.** If the number of facets of `X` through a face `C` of
corank three is not `3`, then for all `F, G, G'` there is a facet `H ⊇ C` with
`H ∉ {F, G, G'}`: the number is at least `3` by `PolytopeSet.exists_polygonLink`, hence at least
`4`, and the set of facets through `C` is finite. -/
theorem PolytopeSet.exists_facet_ne_of_natCard_facets_ne_three {X : Set E} (hX : PolytopeSet X)
    {d : ℕ} (hd : finrank ℝ (vectorSpan ℝ X) = d) {C : Face X} (hC : C.rank + 2 = d)
    (hq : Nat.card {H : Face X // C ≤ H ∧ H.rank = d} ≠ 3) (F G G' : Face X) :
    ∃ H : Face X, H.rank = d ∧ C ≤ H ∧ H ≠ F ∧ H ≠ G ∧ H ≠ G' := by
  have h3 := (hX.exists_polygonLink hd hC).1
  have := hX.finite_face
  have hcard : 3 < Nat.card {H : Face X // C ≤ H ∧ H.rank = d} := lt_of_le_of_ne h3 (Ne.symm hq)
  by_contra hno
  push Not at hno
  have hsub : (fun H : {H : Face X // C ≤ H ∧ H.rank = d} ↦ H.1) '' Set.univ ⊆
      ({F, G, G'} : Set (Face X)) := by
    rintro _ ⟨⟨H, hCH, hH⟩, -, rfl⟩
    by_cases h1 : H = F
    · simp [h1]
    by_cases h2 : H = G
    · simp [h2]
    · have := hno H hH hCH h1 h2
      simp [this]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_univ] at hle
  have h3' : ({F, G, G'} : Set (Face X)).ncard ≤ 3 := by
    have h1 := Set.ncard_insert_le F ({G, G'} : Set (Face X))
    have h2 := Set.ncard_insert_le G ({G'} : Set (Face X))
    rw [Set.ncard_singleton] at h2
    omega
  omega
