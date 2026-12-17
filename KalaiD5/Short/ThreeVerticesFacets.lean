module

public import KalaiD5.Short.Basic
public import KalaiD5.Geometry.FaceInterval
public import KalaiD5.Rigidity.DehnCount

@[expose] public section

/-!
# Three vertices of a four-polytope lie in at most two facets

Blueprint node `lem:three-vertices-two-facets`; manuscript `kalai_d5_reduced.tex` L288.

Let `X` be a polytope of dimension four in a real vector space, and `x, y, z` three distinct
vertices of `X`. The facets are the faces of rank `4`.

* `PolytopeSet.facets_eq_of_three_vertices_mem`: if two distinct facets `G ≠ G'` contain
  `x, y, z`, then `G ∩ G'` is a two-face (a face of rank `3`), and `G, G'` are the only facets
  containing `x, y, z`.
* `PolytopeSet.encard_facets_three_vertices_le_two`: at most two facets contain `x, y, z`.

General: no dimension five and no central symmetry. The proof follows the blueprint:
`L = G ∩ G'` is a face strictly below `G`, so has rank `≤ 3`; three distinct vertices are not
collinear (`not_collinear_of_mem_extremePoints`), so `dim L ≥ 2` and `L` has rank `3`; every face
containing `x, y, z` contains `L` (`Face.coe_subset_of_three_vertices_mem`); and exactly two faces
of rank `4` lie above `L` (`Face.ncard_covers_eq_two_of_rank_add_two`).
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- A face of a polytope containing three distinct vertices of the polytope has rank at least
`3`: its vectorspan contains three non-collinear points. -/
theorem three_le_rank_of_three_vertices_mem (hX : PolytopeSet X) (L : Face X) {x y z : E}
    (hx : x ∈ extremePoints ℝ X) (hy : y ∈ extremePoints ℝ X) (hz : z ∈ extremePoints ℝ X)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hxL : x ∈ (L : Set E)) (hyL : y ∈ (L : Set E))
    (hzL : z ∈ (L : Set E)) : 3 ≤ L.rank := by
  have hL : PolytopeSet (L : Set E) := L.isFaceOf.polytopeSet hX
  have hfin : FiniteDimensional ℝ (vectorSpan ℝ (L : Set E)) := hL.finiteDimensional_vectorSpan
  rw [Face.rank_eq_finrank_vectorSpan_add_one L ⟨x, hxL⟩]
  have hsub : ({x, y, z} : Set E) ⊆ (L : Set E) := by
    intro p hp
    rcases hp with rfl | rfl | rfl
    · exact hxL
    · exact hyL
    · exact hzL
  have hnc : ¬ Collinear ℝ ({x, y, z} : Set E) :=
    not_collinear_of_mem_extremePoints hx hy hz hxy hxz hyz
  have hfinS : FiniteDimensional ℝ (vectorSpan ℝ ({x, y, z} : Set E)) :=
    Submodule.finiteDimensional_of_le (vectorSpan_mono ℝ hsub)
  have h1 : ¬ finrank ℝ (vectorSpan ℝ ({x, y, z} : Set E)) ≤ 1 := by
    rwa [← collinear_iff_finrank_le_one]
  have h2 : finrank ℝ (vectorSpan ℝ ({x, y, z} : Set E)) ≤ finrank ℝ (vectorSpan ℝ (L : Set E)) :=
    Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
  omega

/-- **Two facets through three vertices** (`lem:three-vertices-two-facets`): in a polytope `X` of
dimension four, if two distinct facets `G ≠ G'` contain three distinct vertices `x, y, z`, then
`G ∩ G'` is a face of rank `3` (a two-face), and `G, G'` are the only facets containing
`x, y, z`. -/
theorem facets_eq_of_three_vertices_mem (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {x y z : E} (hx : x ∈ extremePoints ℝ X)
    (hy : y ∈ extremePoints ℝ X) (hz : z ∈ extremePoints ℝ X) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) {G G' : Face X} (hG : G.rank = 4) (hG' : G'.rank = 4) (hne : G ≠ G')
    (hxG : x ∈ (G : Set E)) (hyG : y ∈ (G : Set E)) (hzG : z ∈ (G : Set E))
    (hxG' : x ∈ (G' : Set E)) (hyG' : y ∈ (G' : Set E)) (hzG' : z ∈ (G' : Set E)) :
    ∃ C : Face X, C.rank = 3 ∧ (C : Set E) = (G : Set E) ∩ G' ∧
      ∀ G'' : Face X, G''.rank = 4 → x ∈ (G'' : Set E) → y ∈ (G'' : Set E) →
        z ∈ (G'' : Set E) → G'' = G ∨ G'' = G' := by
  have hxX : X.Nonempty := ⟨x, hx.1⟩
  have hmono := Face.rank_strictMono hX (P := X)
  have htop : (⟨X, IsFaceOf.self hX.convex⟩ : Face X).rank = 5 := by
    rw [Face.rank_mk_self hX hxX, h4]
  set L : Face X := ⟨(G : Set E) ∩ G', G.isFaceOf.inter G'.isFaceOf⟩ with hL
  have hLG : L ≤ G := inter_subset_left
  have hLG' : L ≤ G' := inter_subset_right
  have hLne : L ≠ G := by
    intro h
    have hGG' : G ≤ G' := by
      rw [← h]
      exact hLG'
    rcases hGG'.lt_or_eq with hlt | heq
    · have := hmono hlt
      omega
    · exact hne heq
  have hL3 : L.rank = 3 := by
    have h1 : L.rank < 4 := hG ▸ hmono (lt_of_le_of_ne hLG hLne)
    have h2 := three_le_rank_of_three_vertices_mem hX L hx hy hz hxy hxz hyz
      ⟨hxG, hxG'⟩ ⟨hyG, hyG'⟩ ⟨hzG, hzG'⟩
    omega
  have hcov := Face.ncard_covers_eq_two_of_rank_add_two hX L (by rw [htop, hL3])
  rw [hL3] at hcov
  obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.1 hcov
  have hmem : ∀ K : Face X, K.rank = 4 → x ∈ (K : Set E) → y ∈ (K : Set E) → z ∈ (K : Set E) →
      K ∈ ({a, b} : Set (Face X)) := by
    intro K hK hxK hyK hzK
    rw [← hset]
    have hLK : L ≤ K := Face.coe_subset_of_three_vertices_mem hX L hL3 hx hy hz hxy hxz hyz
      ⟨hxG, hxG'⟩ ⟨hyG, hyG'⟩ ⟨hzG, hzG'⟩ K.isFaceOf hxK hyK hzK
    refine ⟨lt_of_le_of_ne hLK fun h ↦ ?_, by rw [hK]⟩
    rw [h] at hL3
    omega
  have hGm := hmem G hG hxG hyG hzG
  have hG'm := hmem G' hG' hxG' hyG' hzG'
  refine ⟨L, hL3, rfl, fun K hK hxK hyK hzK ↦ ?_⟩
  have hKm := hmem K hK hxK hyK hzK
  simp only [mem_insert_iff, mem_singleton_iff] at hGm hG'm hKm
  rcases hGm with rfl | rfl <;> rcases hG'm with rfl | rfl <;> rcases hKm with rfl | rfl <;>
    simp_all

/-- **At most two facets** (`lem:three-vertices-two-facets`): in a polytope of dimension four, at
most two facets contain three given distinct vertices. -/
theorem encard_facets_three_vertices_le_two (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {x y z : E} (hx : x ∈ extremePoints ℝ X)
    (hy : y ∈ extremePoints ℝ X) (hz : z ∈ extremePoints ℝ X) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    {G : Face X | G.rank = 4 ∧ x ∈ (G : Set E) ∧ y ∈ (G : Set E) ∧ z ∈ (G : Set E)}.encard ≤
      2 := by
  set S : Set (Face X) :=
    {G : Face X | G.rank = 4 ∧ x ∈ (G : Set E) ∧ y ∈ (G : Set E) ∧ z ∈ (G : Set E)} with hS
  by_cases hsub : S.Subsingleton
  · exact (Set.encard_le_one_iff_subsingleton.2 hsub).trans (by norm_num)
  · obtain ⟨G, hGS, G', hG'S, hne⟩ := Set.not_subsingleton_iff.1 hsub
    obtain ⟨-, -, -, hall⟩ := facets_eq_of_three_vertices_mem hX h4 hx hy hz hxy hxz hyz hGS.1 hG'S.1
      hne hGS.2.1 hGS.2.2.1 hGS.2.2.2 hG'S.2.1 hG'S.2.2.1 hG'S.2.2.2
    have hsubset : S ⊆ {G, G'} := fun K hK ↦ hall K hK.1 hK.2.1 hK.2.2.1 hK.2.2.2
    calc S.encard ≤ ({G, G'} : Set (Face X)).encard := Set.encard_le_encard hsubset
      _ = 2 := Set.encard_pair hne

end PolytopeSet

end KalaiD5
