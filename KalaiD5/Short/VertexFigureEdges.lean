module

public import KalaiD5.Counting.FigureEdge
public import KalaiD5.Geometry.FaceInterval
public import KalaiD5.LocalGeometry.IncidenceLabels

@[expose] public section

/-!
# The figure-degree bridge: edges through a vertex and the vertex figure

Blueprint node `lem:local-edge-defect`, clause (b); manuscript `kalai_d5_reduced.tex` L66, L79–L80.

For a four-polytope `X` and a vertex `w`, `PolytopeSet.exists_vertexFigure_edgeDegree` produces a
three-polytope `Y` (the vertex figure at `w`) and a bijection `Φ` from the faces of rank `2` of `X`
through `w` (the edges `e ∋ w`) onto the vertices of `Y` (`e ↦ y_e`), such that
`deg_Y (y_e) = φ(e) = δ_e + 3`, `f₀(Y) = α_w + 4` and `f₂(Y) = β_w + 4`.

The library proves the per-edge statement only in the private
`PolytopeSet.exists_vertexFigure_edges` (`LocalGeometry/IncidenceLabels.lean`), so the proof is
redone from the public `PolytopeSet.exists_orderIso_Icc` (`{w} ≤ X`) and
`natCard_rank_ge_orderIso_Icc` (`k = 2`); the degree of `Φ K` is the number of faces of rank `3` of
`X` through `K`, which is `φ(K)` by `natCard_facets_supset_edge_eq` applied to the edge `[w, w']`
given by `K` (`Face.rank_eq_two_iff`). No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {w : E}

namespace PolytopeSet

/-- A face of rank `2` through a vertex `w` is an edge `[w, w']`. -/
theorem exists_isEdge_of_rank_eq_two_of_mem (hX : PolytopeSet X) {K : Face X} (hK : K.rank = 2)
    (hw : w ∈ extremePoints ℝ X) (hwK : w ∈ (K : Set E)) :
    ∃ w', IsEdge X w w' ∧ (K : Set E) = segment ℝ w w' := by
  obtain ⟨a, -, b, -, -, hG⟩ := (Face.rank_eq_two_iff hX K).1 hK
  have hw' : w ∈ extremePoints ℝ (K : Set E) := by
    have h : extremePoints ℝ (K : Set E) = (K : Set E) ∩ extremePoints ℝ X :=
      K.isFaceOf.extremePoints_eq
    rw [h]
    exact ⟨hwK, hw⟩
  rw [hG, extremePoints_segment, mem_insert_iff, mem_singleton_iff] at hw'
  rcases hw' with rfl | rfl
  · exact ⟨b, ⟨K, hK, hG⟩, hG⟩
  · exact ⟨a, ⟨K, hK, hG.trans (segment_symm ℝ a w)⟩, hG.trans (segment_symm ℝ a w)⟩

/-- **The figure-degree bridge** (`lem:local-edge-defect` (b)): for a vertex `w` of a four-polytope
`X` there are a three-polytope `Y` (the vertex figure at `w`) and a bijection `Φ` from the edges
`K` of `X` through `w` onto the vertices of `Y`, such that `deg_Y (Φ K) = φ(K) = δ_K + 3`,
`f₀(Y) = α_w + 4` and `f₂(Y) = β_w + 4`. -/
theorem exists_vertexFigure_edgeDegree (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hw : w ∈ extremePoints ℝ X) :
    ∃ Y : Set E, PolytopeSet Y ∧ finrank ℝ (vectorSpan ℝ Y) = 3 ∧
      ∃ Φ : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} ≃ {H : Face Y // H.rank = 1},
        (∀ K, (Nat.card {L : Face Y // L.rank = 2 ∧ (Φ K).1 ≤ L} : ℤ) =
          edgeDefect X (K.1 : Set E) + 3) ∧
        ((extremePoints ℝ Y).ncard : ℤ) = degreeExcess X w + 4 ∧
        (Nat.card {H : Face Y // H.rank = 3} : ℤ) = facetExcess X w + 4 := by
  let top : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  let vf : Face X := ⟨{w}, convex_singleton _, isExtreme_singleton.2 hw⟩
  have hwX : w ∈ X := extremePoints_subset hw
  have hvf : vf ≤ top := singleton_subset_iff.2 hwX
  have hvfrk : vf.rank = 1 := (Face.rank_eq_one_iff hX vf).2 ⟨w, hw, rfl⟩
  have htop : top.rank = 5 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one top ⟨w, hwX⟩
    change top.rank = finrank ℝ (vectorSpan ℝ X) + 1 at this
    omega
  obtain ⟨Y, hY, Ψ, hΨ⟩ := hX.exists_orderIso_Icc hvf
  -- the dimension of `Y`: its top face is `Ψ [vf, top]`
  have hrk := hΨ ⟨top, hvf, le_rfl⟩
  set Ytop : Face Y := Ψ ⟨top, hvf, le_rfl⟩
  have hYtop : Ytop.rank = 4 := by
    change Ytop.rank + vf.rank = top.rank at hrk
    omega
  have hYne : (Ytop : Set E).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, ← Face.rank_eq_zero_iff]
    omega
  have hYtopY : (Ytop : Set E) = Y := by
    refine subset_antisymm Ytop.isFaceOf.isExtreme.subset ?_
    let topY : Face Y := ⟨Y, IsFaceOf.self hY.convex⟩
    have : Ψ.symm topY ≤ ⟨top, hvf, le_rfl⟩ := (Ψ.symm topY).2.2
    have h2 : topY ≤ Ytop := by
      simpa using Ψ.monotone this
    exact h2
  have hvs := Face.rank_eq_finrank_vectorSpan_add_one Ytop hYne
  rw [hYtopY] at hvs
  have hdY : finrank ℝ (vectorSpan ℝ Y) = 3 := by omega
  -- the faces of rank `k + 1` through `w` are the faces of rank `k` of `Y`
  let hcorr : ∀ k : ℕ, {K : Face X // K.rank = k + 1 ∧ w ∈ (K : Set E)} ≃
      {H : Face Y // H.rank = k} := fun k ↦
    let e₀ : {K : Face X // K.rank = k + 1 ∧ w ∈ (K : Set E)} ≃
        {H : Set.Icc vf top // H.1.rank = k + 1} :=
      { toFun := fun K ↦
          ⟨⟨K.1, singleton_subset_iff.2 K.2.2, K.1.isFaceOf.isExtreme.subset⟩, K.2.1⟩
        invFun := fun H ↦ ⟨H.1.1, H.2, H.1.2.1 rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    e₀.trans (Equiv.subtypeEquiv Ψ.toEquiv fun H ↦ by
      have := hΨ H
      change (Ψ H).rank + vf.rank = H.1.rank at this
      change H.1.rank = k + 1 ↔ (Ψ H).rank = k
      omega)
  refine ⟨Y, hY, hdY, hcorr 1, fun K ↦ ?_, ?_, ?_⟩
  · -- the degree of `y_K`
    obtain ⟨w', hww', hKe⟩ := hX.exists_isEdge_of_rank_eq_two_of_mem K.2.1 hw K.2.2
    have h := natCard_rank_ge_orderIso_Icc Ψ hΨ
      ⟨K.1, singleton_subset_iff.2 K.2.2, K.1.isFaceOf.isExtreme.subset⟩ 2
    have h3 : Nat.card {L : Face Y // L.rank = 2 ∧ (hcorr 1 K).1 ≤ L} =
        Nat.card {G : Face X // G.rank = 3 ∧ (K.1 : Set E) ⊆ G} := by
      refine h.trans (Nat.card_congr (Equiv.subtypeEquivRight fun G ↦ ?_))
      change G.rank = 2 + vf.rank ∧ (K.1 : Set E) ⊆ G ∧ (G : Set E) ⊆ X ↔
        G.rank = 3 ∧ (K.1 : Set E) ⊆ G
      rw [hvfrk]
      exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, G.isFaceOf.isExtreme.subset⟩⟩
    rw [h3, edgeDefect, hKe, ← hX.natCard_facets_supset_edge_eq h4 hww']
    ring
  · rw [degreeExcess, ← hY.natCard_rank_eq_one, ← Nat.card_congr (hcorr 1)]
    ring
  · rw [facetExcess, ← Nat.card_congr (hcorr 3)]
    ring

end PolytopeSet

end KalaiD5
