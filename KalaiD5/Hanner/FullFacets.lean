module

public import KalaiD5.Geometry.IndependentFaces
public import KalaiD5.Geometry.IndependentSum
public import KalaiD5.Geometry.VertexRemoval
public import KalaiD5.Hanner.Structure

@[expose] public section

/-!
# Full facets of Hanner polytopes

Blueprint node `lem:hanner-facts`, clause (b) (`blueprint/src/chapters/incidence.tex`); manuscript
`kalai_d5_reduced.tex`, L32–L38 ("each facet meets every antipodal vertex pair by induction").

Let `E` be an arbitrary real vector space and `HannerIn U A` (`KalaiD5.Hanner.Basic`).

* `HannerIn.vectorSpan_eq`: `vectorSpan ℝ A = U`.
* `HannerIn.mem_or_neg_mem_of_rank_eq` (the statement `Φ(U, A)` of the blueprint): if `1 ≤ dim U`,
  `F` is a face of `A` of rank `dim U` (a facet) and `v` is a vertex of `A`, then `v ∈ F` or
  `-v ∈ F`. Proof by induction on the derivation of `HannerIn U A`: the cases `prod` and `freeSum`
  use the face descriptions (F1), (R1), (F2), (R2) of `KalaiD5.Geometry.IndependentFaces`; the
  degenerate summands `V = ⊥`, `W = ⊥` are handled as in the blueprint.
* `HannerIn.xor_mem_neg_mem_of_rank_eq`: under the same hypotheses exactly one of `v ∈ F`,
  `-v ∈ F` holds (a proper face of a centred polytope never contains an antipodal pair).

No finite dimension of `E` is assumed. Everything here is general: no reference to the
dimension-five ambient space.
-/

open Set Pointwise Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `vs A = U` for a Hanner polytope `A` spanning `U`: the affine span of `A` is `U`
(`HannerIn.affineSpan_eq`), whose direction is `U` (`direction_affineSpan`,
`Submodule.toAffineSubspace_direction`). -/
theorem HannerIn.vectorSpan_eq {U : Submodule ℝ E} {A : Set E} (h : HannerIn U A) :
    vectorSpan ℝ A = U := by
  rw [← direction_affineSpan, h.affineSpan_eq, Submodule.toAffineSubspace_direction]

/-- A face of a Hanner polytope has rank at most `dim U + 1`, with equality iff it is the whole
polytope (`Face.rank_le`, `Face.coe_eq_iff_rank_eq`, `HannerIn.vectorSpan_eq`). -/
private theorem HannerIn.rank_le {U : Submodule ℝ E} {A : Set E} (h : HannerIn U A) (F : Face A) :
    F.rank ≤ finrank ℝ U + 1 := by
  rw [← h.vectorSpan_eq]
  exact Face.rank_le h.polytopeSet F

private theorem HannerIn.coe_eq_iff_rank_eq {U : Submodule ℝ E} {A : Set E} (h : HannerIn U A)
    (F : Face A) : (F : Set E) = A ↔ F.rank = finrank ℝ U + 1 := by
  rw [← h.vectorSpan_eq]
  exact Face.coe_eq_iff_rank_eq h.polytopeSet h.nonempty F

/-- `finrank (V ⊔ W) = finrank V + finrank W` for disjoint finite-dimensional subspaces. -/
private theorem finrank_sup_of_disjoint {V W : Submodule ℝ E} [Module.Finite ℝ V]
    [Module.Finite ℝ W] (hVW : Disjoint V W) :
    finrank ℝ ↥(V ⊔ W) = finrank ℝ V + finrank ℝ W := by
  have := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [hVW.eq_bot, finrank_bot] at this
  omega

/-- Transport of a face along an equality of the ambient sets. -/
private theorem exists_face_of_eq {X Y : Set E} (e : X = Y) (F : Face X) :
    ∃ G : Face Y, (G : Set E) = F :=
  ⟨⟨F, e ▸ F.isFaceOf⟩, rfl⟩

/-- (R2) for faces: if `F = conv (G ∪ H)` for faces `G`, `H`, then `rk F ≤ rk G + rk H`. -/
private theorem Face.rank_le_add_of_eq_convexHull {X Y Z : Set E} (hY : PolytopeSet Y)
    (hZ : PolytopeSet Z) (F : Face X) (G : Face Y) (H : Face Z)
    (h : (F : Set E) = convexHull ℝ ((G : Set E) ∪ H)) : F.rank ≤ G.rank + H.rank := by
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hY
  have hHp : PolytopeSet (H : Set E) := H.isFaceOf.polytopeSet hZ
  rcases (G : Set E).eq_empty_or_nonempty with hG | hG
  · have hFH : (F : Set E) = H := by
      rw [h, hG, empty_union, hHp.convex.convexHull_eq]
    have := Face.rank_eq_of_coe_eq hFH
    omega
  rcases (H : Set E).eq_empty_or_nonempty with hH | hH
  · have hFG : (F : Set E) = G := by
      rw [h, hH, union_empty, hGp.convex.convexHull_eq]
    have := Face.rank_eq_of_coe_eq hFG
    omega
  have h1 := finrank_vectorSpan_convexHull_union_le hGp hHp hG hH
  rw [← h] at h1
  have hF : (F : Set E).Nonempty := by
    rw [h]; exact (hG.mono subset_union_left).mono (subset_convexHull ℝ _)
  have := Face.rank_eq_finrank_vectorSpan_add_one F hF
  have := Face.rank_eq_finrank_vectorSpan_add_one G hG
  have := Face.rank_eq_finrank_vectorSpan_add_one H hH
  omega

omit [Module ℝ E] in
/-- Product case: `a + b` is in `A' + B'` or its negative is, when `a, -a ∈ A'` and one
of `b`, `-b` lies in `B'`. -/
private theorem add_mem_or_neg_mem_of_left {A' B' : Set E} {a b : E} (ha : a ∈ A') (ha' : -a ∈ A')
    (hb : b ∈ B' ∨ -b ∈ B') : a + b ∈ A' + B' ∨ -(a + b) ∈ A' + B' := by
  rcases hb with hb | hb
  · exact Or.inl (Set.add_mem_add ha hb)
  · refine Or.inr ?_
    rw [neg_add]
    exact Set.add_mem_add ha' hb

omit [Module ℝ E] in
private theorem add_mem_or_neg_mem_of_right {A' B' : Set E} {a b : E} (hb : b ∈ B')
    (hb' : -b ∈ B') (ha : a ∈ A' ∨ -a ∈ A') : a + b ∈ A' + B' ∨ -(a + b) ∈ A' + B' := by
  rcases ha with ha | ha
  · exact Or.inl (Set.add_mem_add ha hb)
  · refine Or.inr ?_
    rw [neg_add]
    exact Set.add_mem_add ha hb'

/-- **`Φ(U, A)`** (blueprint `lem:hanner-facts` (b)). If `HannerIn U A`, `1 ≤ dim U`, `F` is a
face of `A` of rank `dim U` and `v` is a vertex of `A`, then `v ∈ F` or `-v ∈ F`. Induction on the
derivation of `HannerIn U A` (constructors `zero`, `interval`, `prod`, `freeSum`). -/
theorem HannerIn.mem_or_neg_mem_of_rank_eq {U : Submodule ℝ E} {A : Set E} (h : HannerIn U A)
    (hU : 1 ≤ finrank ℝ U) (F : Face A) (hF : F.rank = finrank ℝ U) {v : E}
    (hv : v ∈ Set.extremePoints ℝ A) : v ∈ (F : Set E) ∨ -v ∈ (F : Set E) := by
  classical
  revert hU F hF v hv
  induction h with
  | zero => intro hU; simp at hU
  | interval hu0 =>
    rename_i u
    intro hU F hF v hv
    rw [finrank_span_singleton hu0] at hF
    obtain ⟨x, hx, hFx⟩ :=
      (Face.rank_eq_one_iff (HannerIn.interval hu0).polytopeSet F).1 hF
    rw [extremePoints_segment] at hx hv
    rw [hFx]
    simp only [mem_singleton_iff, mem_insert_iff] at hx hv ⊢
    rcases hx with rfl | rfl <;> rcases hv with rfl | rfl <;> simp
  | prod hA hB hVW ihA ihB =>
    rename_i V W A B
    intro hU F hF v hv
    have hAp := hA.polytopeSet
    have hBp := hB.polytopeSet
    have := hA.finite
    have := hB.finite
    have hdim := finrank_sup_of_disjoint hVW
    rw [hdim] at hU hF
    have hX := (hA.prod hB hVW).polytopeSet
    have hFne : (F : Set E).Nonempty := by
      refine nonempty_iff_ne_empty.2 fun h0 ↦ ?_
      have := (Face.rank_eq_zero_iff F).2 h0
      omega
    obtain ⟨A', B', hA', hB', hFeq⟩ :=
      IsFaceOf.exists_eq_add_of_disjoint hVW hA.subset hB.subset F.isFaceOf
    let FA : Face A := ⟨A', hA'⟩
    let FB : Face B := ⟨B', hB'⟩
    have hFA : (FA : Set E) = A' := rfl
    have hFB : (FB : Set E) = B' := rfl
    have hFeq : (F : Set E) = A' + B' := hFeq
    rw [hFeq] at hFne
    obtain ⟨hA'ne, hB'ne⟩ := Set.add_nonempty.1 hFne
    have hApoly := hA'.polytopeSet hAp
    have hBpoly := hB'.polytopeSet hBp
    have hR1 := finrank_vectorSpan_add_of_disjoint hVW hApoly hBpoly
      (hA'.isExtreme.subset.trans hA.subset) (hB'.isExtreme.subset.trans hB.subset) hA'ne hB'ne
    have hrF := Face.rank_eq_finrank_vectorSpan_add_one F (hFeq ▸ hFne)
    have hrA : FA.rank = finrank ℝ (vectorSpan ℝ A') + 1 :=
      Face.rank_eq_finrank_vectorSpan_add_one FA hA'ne
    have hrB : FB.rank = finrank ℝ (vectorSpan ℝ B') + 1 :=
      Face.rank_eq_finrank_vectorSpan_add_one FB hB'ne
    rw [hFeq] at hrF
    have hleA := hA.rank_le FA
    have hleB := hB.rank_le FB
    have hzA : FA.rank ≠ 0 := fun h0 ↦ by
      have := (Face.rank_eq_zero_iff FA).1 h0
      exact hA'ne.ne_empty this
    have hzB : FB.rank ≠ 0 := fun h0 ↦ by
      have := (Face.rank_eq_zero_iff FB).1 h0
      exact hB'ne.ne_empty this
    have hvab : v ∈ Set.extremePoints ℝ A + Set.extremePoints ℝ B := by
      rw [← PolytopeSet.extremePoints_add_of_disjoint hVW hAp hBp hA.subset hB.subset]
      exact hv
    obtain ⟨a, ha, b, hb, rfl⟩ := hvab
    have haA := (extremePoints_subset ha)
    have hbB := (extremePoints_subset hb)
    by_cases hAeq : FA.rank = finrank ℝ V + 1
    · -- case (i): `A' = A`, `rk B' = q`
      have hA'A : A' = A := (hA.coe_eq_iff_rank_eq FA).2 hAeq
      have hqB : FB.rank = finrank ℝ W := by omega
      have hq : 1 ≤ finrank ℝ W := by omega
      have := ihB hq FB hqB hb
      rw [hFeq]
      refine add_mem_or_neg_mem_of_left ?_ ?_ this
      · rwa [hA'A]
      · rw [hA'A]; exact hA.centralAt.neg_mem haA
    · have hBeq : FB.rank = finrank ℝ W + 1 := by omega
      have hB'B : B' = B := (hB.coe_eq_iff_rank_eq FB).2 hBeq
      have hpA : FA.rank = finrank ℝ V := by omega
      have hp : 1 ≤ finrank ℝ V := by omega
      have := ihA hp FA hpA ha
      rw [hFeq]
      refine add_mem_or_neg_mem_of_right ?_ ?_ this
      · rwa [hB'B]
      · rw [hB'B]; exact hB.centralAt.neg_mem hbB
  | freeSum hA hB hVW ihA ihB =>
    rename_i V W A B
    intro hU F hF v hv
    have hAp := hA.polytopeSet
    have hBp := hB.polytopeSet
    have := hA.finite
    have := hB.finite
    have hdim := finrank_sup_of_disjoint hVW
    have hC := hA.freeSum hB hVW
    by_cases hV : V = ⊥
    · -- degenerate summand `V = ⊥`: `A = {0}` and `conv ({0} ∪ B) = B`
      subst hV
      have hA0 := hA.eq_singleton_zero
      subst hA0
      have e : convexHull ℝ ({0} ∪ B) = B := hB.convexHull_zero_union
      obtain ⟨G, hG⟩ := exists_face_of_eq e F
      have hrank := Face.rank_eq_of_coe_eq hG
      rw [bot_sup_eq] at hU hF
      rw [e] at hv
      rw [← hG]
      exact ihB hU G (hrank ▸ hF) hv
    by_cases hW : W = ⊥
    · subst hW
      have hB0 := hB.eq_singleton_zero
      subst hB0
      have e : convexHull ℝ (A ∪ {0}) = A := by
        rw [union_comm]; exact hA.convexHull_zero_union
      obtain ⟨G, hG⟩ := exists_face_of_eq e F
      have hrank := Face.rank_eq_of_coe_eq hG
      rw [sup_bot_eq] at hU hF
      rw [e] at hv
      rw [← hG]
      exact ihA hU G (hrank ▸ hF) hv
    have hp : 1 ≤ finrank ℝ V := Submodule.one_le_finrank_iff.2 hV
    have hq : 1 ≤ finrank ℝ W := Submodule.one_le_finrank_iff.2 hW
    rw [hdim] at hU hF
    -- `F` is a proper face, so it misses the centre
    have hFne : (F : Set E) ≠ convexHull ℝ (A ∪ B) := fun h0 ↦ by
      have := (hC.coe_eq_iff_rank_eq F).1 h0
      rw [hdim] at this
      omega
    have h0F : (0 : E) ∉ (F : Set E) := fun h0 ↦ hFne (hC.centralAt.eq_of_zero_mem F.isFaceOf h0)
    have hAC : A ⊆ convexHull ℝ (A ∪ B) := subset_union_left.trans (subset_convexHull ℝ _)
    have hBC : B ⊆ convexHull ℝ (A ∪ B) := subset_union_right.trans (subset_convexHull ℝ _)
    let FA : Face A := ⟨(F : Set E) ∩ A, F.isFaceOf.inter_of_subset hAp.convex hAC⟩
    let FB : Face B := ⟨(F : Set E) ∩ B, F.isFaceOf.inter_of_subset hBp.convex hBC⟩
    have hFA : (FA : Set E) = (F : Set E) ∩ A := rfl
    have hFB : (FB : Set E) = (F : Set E) ∩ B := rfl
    have hFeq : (F : Set E) = convexHull ℝ ((FA : Set E) ∪ FB) :=
      IsFaceOf.eq_convexHull_union_inter hAp hBp F.isFaceOf
    -- the traces are proper faces of the summands
    have hAne : (FA : Set E) ≠ A := fun h0 ↦ h0F (by
      have : (0 : E) ∈ (FA : Set E) := by rw [h0]; exact hA.zero_mem
      exact this.1)
    have hBne : (FB : Set E) ≠ B := fun h0 ↦ h0F (by
      have : (0 : E) ∈ (FB : Set E) := by rw [h0]; exact hB.zero_mem
      exact this.1)
    have hleA : FA.rank ≤ finrank ℝ V := by
      have := hA.rank_le FA
      have := mt (hA.coe_eq_iff_rank_eq FA).2 hAne
      omega
    have hleB : FB.rank ≤ finrank ℝ W := by
      have := hB.rank_le FB
      have := mt (hB.coe_eq_iff_rank_eq FB).2 hBne
      omega
    have hR2 := Face.rank_le_add_of_eq_convexHull hAp hBp F FA FB hFeq
    have hrA : FA.rank = finrank ℝ V := by omega
    have hrB : FB.rank = finrank ℝ W := by omega
    have hvAB : v ∈ A ∪ B := extremePoints_convexHull_subset hv
    rcases hvAB with hvA | hvB
    · have hvA' : v ∈ Set.extremePoints ℝ A :=
        inter_extremePoints_subset_extremePoints_of_subset hAC ⟨hvA, hv⟩
      rcases ihA hp FA hrA hvA' with h1 | h1
      · exact Or.inl h1.1
      · exact Or.inr h1.1
    · have hvB' : v ∈ Set.extremePoints ℝ B :=
        inter_extremePoints_subset_extremePoints_of_subset hBC ⟨hvB, hv⟩
      rcases ihB hq FB hrB hvB' with h1 | h1
      · exact Or.inl h1.1
      · exact Or.inr h1.1

/-- **Full facets** (blueprint `lem:hanner-facts` (b)). If `HannerIn U A`, `1 ≤ dim U`, `F` is a
face of `A` of rank `dim U` (a facet) and `v` is a vertex of `A`, then exactly one of `v ∈ F` and
`-v ∈ F` holds. -/
theorem HannerIn.xor_mem_neg_mem_of_rank_eq {U : Submodule ℝ E} {A : Set E} (h : HannerIn U A)
    (hU : 1 ≤ finrank ℝ U) (F : Face A) (hF : F.rank = finrank ℝ U) {v : E}
    (hv : v ∈ Set.extremePoints ℝ A) : Xor (v ∈ (F : Set E)) (-v ∈ (F : Set E)) := by
  have hor := h.mem_or_neg_mem_of_rank_eq hU F hF hv
  have hnot : ¬ (v ∈ (F : Set E) ∧ -v ∈ (F : Set E)) := fun ⟨h1, h2⟩ ↦ by
    have := h.centralAt.eq_of_mem_of_neg_mem F.isFaceOf h1 h2
    have := (h.coe_eq_iff_rank_eq F).1 this
    omega
  unfold Xor
  tauto

end KalaiD5
