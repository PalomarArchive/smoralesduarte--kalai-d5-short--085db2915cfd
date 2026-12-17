module

public import KalaiD5.Short.Basic
public import KalaiD5.Geometry.PolarFaceEquiv
public import KalaiD5.Geometry.FaceInputs
public import KalaiD5.Geometry.CentredFaceSpan
public import KalaiD5.Counting.LowDimEuler

@[expose] public section

/-!
# Facets of the polar are the vertex facets `{ℓ ∈ P° | ℓ v = 1}`

Blueprint nodes `lem:polar-facet-bound` (a) and `lem:twenty-edges` (a); manuscript
`kalai_d5_reduced.tex` L352–L356.

For `P` as in the standing hypotheses (P) (`PolytopeSet P`, `FullDim P`, `CentralAt 0 P`,
`finrank ℝ E = 5`), the polar face correspondence `polarFaceEquiv` (`G ↦ G^◇`) is an inclusion
reversing bijection with `rk G + rk G^◇ = 6`. Hence:

* `CentralAt.existsUnique_vertex_of_facet_polar`: every facet `F` of `polar P` is
  `{ℓ ∈ P° | ℓ v = 1}` for a unique vertex `v` of `P`;
* `CentralAt.facet_polar_vertex_spec`: for every vertex `v` of `P`, that set is a facet `F` of
  `polar P`, the vertices of `F` correspond to the facets of `P` through `v`
  (`f_0(F)` is their number), and the facets of `F` correspond to the edges of `P` through `v`
  (`f_3(F)` is their number).

The clause "`v` lies in at most one facet of each antipodal pair `{G, -G}`" needs no new
declaration: it is `CentralAt.neg_notMem_of_mem` for a facet `G ≠ P`, with `Set.mem_neg`.

No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- The singleton face of a vertex has rank `1`, and conversely: its carrier is `{v}`. -/
private theorem exists_face_singleton (hP : PolytopeSet P) {v : E} (hv : v ∈ extremePoints ℝ P) :
    ∃ G : Face P, (G : Set E) = {v} ∧ G.rank = 1 := by
  refine ⟨⟨{v}, convex_singleton _, isExtreme_singleton.2 hv⟩, rfl, ?_⟩
  exact (Face.rank_eq_one_iff hP _).2 ⟨v, hv, rfl⟩

/-- Under `polarFaceEquiv`, the rank `j` faces of `P` correspond to the rank `k` faces of `P°`
when `j + k = d + 1`. -/
private theorem rank_polarFaceEquiv_iff [FiniteDimensional ℝ E] (hP : PolytopeSet P)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) {j k : ℕ} (hjk : j + k = finrank ℝ E + 1)
    (G : Face P) : (OrderDual.ofDual (polarFaceEquiv hP h0 G)).rank = k ↔ G.rank = j := by
  have := rank_add_rank_polarFaceEquiv hP h0 G
  omega

/-- The faces of `P° ` of rank `k` inside the polar face `{v}^◇` are as many as the faces of `P`
of rank `j` through `v`, when `j + k = d + 1`. -/
private theorem natCard_rank_le_polarFace [FiniteDimensional ℝ E] (hP : PolytopeSet P)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) {j k : ℕ} (hjk : j + k = finrank ℝ E + 1)
    (vf : Face P) :
    Nat.card {K : Face (polar P) //
        (K : Set (Module.Dual ℝ E)) ⊆ (OrderDual.ofDual (polarFaceEquiv hP h0 vf) : Face (polar P))
          ∧ K.rank = k} =
      Nat.card {G : Face P // G.rank = j ∧ (vf : Set E) ⊆ G} := by
  refine (Nat.card_congr (((polarFaceEquiv hP h0).toEquiv.trans OrderDual.ofDual).subtypeEquiv
    fun G ↦ ?_)).symm
  rw [← rank_polarFaceEquiv_iff hP h0 hjk G]
  rw [and_comm]
  refine and_congr_left' ?_
  have := (polarFaceEquiv hP h0).le_iff_le (x := vf) (y := G)
  exact (show (vf : Set E) ⊆ G ↔ vf ≤ G from Iff.rfl).trans this.symm

namespace CentralAt

/-- **Facets of the polar** (`lem:polar-facet-bound` (a), reading in `P`): every facet `F` of
`P°` (a face of rank `5`) is `{ℓ ∈ P° | ℓ v = 1}` for a unique vertex `v` of `P`. -/
theorem existsUnique_vertex_of_facet_polar (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (F : Face (polar P)) (hF : F.rank = 5) :
    ∃! v : E, v ∈ extremePoints ℝ P ∧
      (F : Set (Module.Dual ℝ E)) = {ℓ ∈ polar P | ℓ v = 1} := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have h0 := hc.core_zero hP hfull
  set G : Face P := (polarFaceEquiv hP h0).symm (OrderDual.toDual F) with hG
  have hGF : OrderDual.ofDual (polarFaceEquiv hP h0 G) = F := by
    rw [hG, OrderIso.apply_symm_apply]
    rfl
  have hGr : G.rank = 1 := by
    have := rank_add_rank_polarFaceEquiv hP h0 G
    rw [hGF] at this
    omega
  obtain ⟨v, hv, hGv⟩ := (Face.rank_eq_one_iff hP G).1 hGr
  have hFv : (F : Set (Module.Dual ℝ E)) = {ℓ ∈ polar P | ℓ v = 1} := by
    rw [← hGF, coe_polarFaceEquiv, hGv]
    ext ℓ
    simp [polarFace]
  refine ⟨v, ⟨hv, hFv⟩, fun w ⟨hw, hFw⟩ ↦ ?_⟩
  obtain ⟨Gw, hGw, hGwr⟩ := exists_face_singleton hP hw
  have hFG : OrderDual.ofDual (polarFaceEquiv hP h0 Gw) = F := by
    apply SetLike.coe_injective
    rw [coe_polarFaceEquiv, hGw, hFw]
    ext ℓ
    simp [polarFace]
  have hEq : Gw = G := by
    apply (polarFaceEquiv hP h0).injective
    exact congrArg OrderDual.toDual (hFG.trans hGF.symm)
  have : (G : Set E) = {w} := hEq ▸ hGw
  rw [hGv] at this
  exact (singleton_eq_singleton_iff.1 this).symm

/-- **Vertex facets of the polar** (`lem:polar-facet-bound` (a), `lem:twenty-edges` (a)): for a
vertex `v` of `P`, `F = {ℓ ∈ P° | ℓ v = 1}` is a facet of `P°` (rank `5`); its number of vertices
`f_0(F)` is the number of facets of `P` through `v`, and its number of facets `f_3(F)` is the
number of edges of `P` through `v`. -/
theorem facet_polar_vertex_spec (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) {v : E} (hv : v ∈ extremePoints ℝ P) :
    ∃ F : Face (polar P), (F : Set (Module.Dual ℝ E)) = {ℓ ∈ polar P | ℓ v = 1} ∧ F.rank = 5 ∧
      (extremePoints ℝ (F : Set (Module.Dual ℝ E))).ncard =
        Nat.card {G : Face P // G.rank = 5 ∧ v ∈ (G : Set E)} ∧
      Nat.card {K : Face (F : Set (Module.Dual ℝ E)) // K.rank = 4} =
        Nat.card {G : Face P // G.rank = 2 ∧ v ∈ (G : Set E)} := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have h0 := hc.core_zero hP hfull
  obtain ⟨hQ, -, -, -⟩ := polar_standing hP hfull hc h5
  obtain ⟨vf, hvf, hvfr⟩ := exists_face_singleton hP hv
  set F : Face (polar P) := OrderDual.ofDual (polarFaceEquiv hP h0 vf) with hF
  have hFpoly : PolytopeSet (F : Set (Module.Dual ℝ E)) := F.isFaceOf.polytopeSet hQ
  have hsing : ∀ G : Face P, v ∈ (G : Set E) ↔ (vf : Set E) ⊆ G := fun G ↦ by
    rw [hvf, singleton_subset_iff]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · rw [hF, coe_polarFaceEquiv, hvf]
    ext ℓ
    simp [polarFace]
  · have := rank_add_rank_polarFaceEquiv hP h0 vf
    rw [← hF] at this
    omega
  · rw [← hFpoly.natCard_rank_eq_one, Face.natCard_rank_eq F 1]
    rw [natCard_rank_le_polarFace hP h0 (j := 5) (k := 1) (by omega) vf]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun G ↦ by rw [hsing G])
  · rw [Face.natCard_rank_eq F 4]
    rw [natCard_rank_le_polarFace hP h0 (j := 2) (k := 4) (by omega) vf]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun G ↦ by rw [hsing G])

end CentralAt

end KalaiD5
