module

public import KalaiD5.Geometry.PolarFaceEquiv
public import KalaiD5.Geometry.CombType
public import KalaiD5.Geometry.Stacking.CombEquiv
public import KalaiD5.LocalGeometry.IntrinsicPolar

@[expose] public section

/-!
# The intrinsic polar `F°` of a polytope

Blueprint node `lib:intrinsic-polar`. The manuscript takes the polar of a facet `F` "in the affine hull about an interior
point" (`kalai_d5_reduced.tex` L50–L52). Since a facet of a five-polytope does not span its
ambient space, the polar is defined up to combinatorial type, by a predicate:
`IsIntrinsicPolar X Y` says that `Y` is a polytope in a real vector space `V`, `0` is a core point of
`Y`, and `X` is combinatorially equivalent to the polar `Y° ⊆ Module.Dual ℝ V`.

* `PolytopeSet.exists_isIntrinsicPolar` (fact 1): every polytope of dimension `4` has an intrinsic
  polar (from `PolytopeSet.exists_polar_combEquiv_signature`).
* `PolytopeSet.isIntrinsicPolar_polar` (fact 10): the polar about a core point `0` is an intrinsic
  polar.
* `IsIntrinsicPolar.finiteDimensional`, `IsIntrinsicPolar.finrank_eq` (fact 2): `V` is
  finite-dimensional and `dim V = dim Y = dim X`.
* `IsIntrinsicPolar.combEquiv` (fact 8(i)): any two intrinsic polars are combinatorially
  equivalent.
* `IsIntrinsicPolar.sub` (fact 9): re-centring an intrinsic polar at another core point.
* `IsIntrinsicPolar.exists_antiIso` (fact 7): an inclusion-reversing face bijection
  `D : Face X ≃o (Face Y)ᵒᵈ` with ranks adding up to `dim X + 1`, and its interval counts.
* `IsIntrinsicPolar.natCard_rank_eq` (fact 3): `f_{k-1}(Y) = f_{j-1}(X)` for `j + k = dim X + 1`.

Everything here is general: no reference to dimension five. Ranks are the library's
(`rank ∅ = 0`, `rank G = dim G + 1`).
-/

open Set Module

namespace KalaiD5

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]

/-- `Y` is an **intrinsic polar** of `X`: `Y` is a polytope in a real vector space `V`, `0` is a
core point of `Y`, and `X` is combinatorially equivalent to the polar `Y° ⊆ Module.Dual ℝ V`.

This is the manuscript's `X°`, "the polar, taken in the affine hull about an interior point"
(kalai_d5_reduced.tex L51–L52), up to the choice of the interior point and of coordinates on the
affine hull: for every interior point `c` of `X`, the polar of `X − c` in `vectorSpan ℝ X` is an
intrinsic polar, and any two intrinsic polars of a polytope are combinatorially equivalent
(`IsIntrinsicPolar.combEquiv`). The three clauses are those of
`PolytopeSet.exists_polar_combEquiv_signature` and the hypotheses of
`PolytopeSet.exists_vertexFacets_of_combEquiv_polar`.

The third field is named `combEquiv_polar` rather than `combEquiv`, because
`IsIntrinsicPolar.combEquiv` is the name of the theorem that two intrinsic polars are
combinatorially equivalent, and a field and a theorem in one namespace cannot share a name. -/
structure IsIntrinsicPolar (X : Set E) (Y : Set V) : Prop where
  /-- `Y` is a polytope. -/
  polytopeSet : PolytopeSet Y
  /-- `0` is a core point of `Y`. -/
  core : ∀ ℓ : V, ∃ t : ℝ, 0 < t ∧ t • ℓ ∈ Y
  /-- `X` is combinatorially equivalent to the polar of `Y`. -/
  combEquiv_polar : CombEquiv X (polar Y)

/-- Every polytope of dimension `4` has an intrinsic polar in `Module.Dual ℝ (vectorSpan ℝ X)`. -/
theorem PolytopeSet.exists_isIntrinsicPolar {X : Set E} (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∃ Y : Set (Module.Dual ℝ (vectorSpan ℝ X)), IsIntrinsicPolar X Y := by
  obtain ⟨Y, hY, h0, he, -⟩ := hX.exists_polar_combEquiv_signature h4
  exact ⟨Y, hY, h0, he⟩

/-- The polar of a polytope about a core point `0` is an intrinsic polar; for `P` centred at `0`
this identifies the manuscript's `P°` with `polar P`. The bipolar theorem
`polar (polar X) = evalEquiv '' X` gives the combinatorial equivalence. -/
theorem PolytopeSet.isIntrinsicPolar_polar [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) :
    IsIntrinsicPolar X (polar X) := by
  refine ⟨hX.polytopeSet_polar h0, hX.core_polar, ?_⟩
  rw [hX.polar_polar (zero_mem_of_core h0)]
  exact combEquiv_image_of_injective (Module.evalEquiv ℝ E).toLinearMap.toAffineMap
    (Module.evalEquiv ℝ E).injective X

namespace IsIntrinsicPolar

variable {X : Set E} {Y : Set V}

/-- The ambient space of an intrinsic polar is finite-dimensional: the polytope `Y` has a core
point, so its finite-dimensional direction `vectorSpan ℝ Y` is all of `V`. -/
theorem finiteDimensional (h : IsIntrinsicPolar X Y) : FiniteDimensional ℝ V := by
  have := h.polytopeSet.finiteDimensional_vectorSpan
  rw [vectorSpan_eq_top_of_core h.core] at this
  exact LinearEquiv.finiteDimensional Submodule.topEquiv

/-- An intrinsic polar has the dimension of `X`, and fills its space. -/
theorem finrank_eq (hX : PolytopeSet X) (h : IsIntrinsicPolar X Y) :
    finrank ℝ V = finrank ℝ (vectorSpan ℝ X) ∧
      finrank ℝ (vectorSpan ℝ Y) = finrank ℝ (vectorSpan ℝ X) := by
  have := h.finiteDimensional
  obtain ⟨e⟩ := h.combEquiv_polar
  have hYV : finrank ℝ (vectorSpan ℝ Y) = finrank ℝ V := by
    rw [vectorSpan_eq_top_of_core h.core, finrank_top]
  have hXY : finrank ℝ (vectorSpan ℝ X) = finrank ℝ V := by
    rw [(finrank_vectorSpan_eq_of_orderIso hX (h.polytopeSet.polytopeSet_polar h.core)
      ⟨0, zero_mem_polar Y⟩ e).2, vectorSpan_eq_top_of_core h.polytopeSet.core_polar, finrank_top,
      Subspace.dual_finrank_eq]
  exact ⟨hXY.symm, hYV.trans hXY.symm⟩

/-- Any two intrinsic polars of `X` are combinatorially equivalent: their polars are both
combinatorially `X`, and polarity about core point `0` reflects combinatorial equivalence
(`CombEquiv.polar_iff`). -/
theorem combEquiv {V' : Type*} [AddCommGroup V'] [Module ℝ V'] {Y' : Set V'}
    (h : IsIntrinsicPolar X Y) (h' : IsIntrinsicPolar X Y') : CombEquiv Y Y' := by
  have := h.finiteDimensional
  have := h'.finiteDimensional
  exact (CombEquiv.polar_iff h.polytopeSet h.core h'.polytopeSet h'.core).1
    (h.combEquiv_polar.symm.trans h'.combEquiv_polar)

/-- The translate `Y - c` is the image of `Y` under the affine equivalence `y ↦ -c + y`. -/
private theorem image_sub_eq (Y : Set V) (c : V) :
    (fun y ↦ y - c) '' Y = AffineEquiv.constVAdd ℝ V (-c) '' Y := by
  ext y
  simp [sub_eq_neg_add]

/-- Polarizing an intrinsic polar about another core point `c` gives `X` back up to type:
`Y - c` is again an intrinsic polar of `X`. -/
theorem sub (h : IsIntrinsicPolar X Y) {c : V} (hc : ∀ ℓ : V, ∃ t : ℝ, 0 < t ∧ c + t • ℓ ∈ Y) :
    IsIntrinsicPolar X ((fun y ↦ y - c) '' Y) := by
  have := h.finiteDimensional
  have hY' : PolytopeSet ((fun y ↦ y - c) '' Y) := by
    rw [image_sub_eq]
    exact h.polytopeSet.image (AffineEquiv.constVAdd ℝ V (-c)).toAffineMap
  have h0' := core_image_sub hc
  have hYY' : CombEquiv Y ((fun y ↦ y - c) '' Y) := by
    rw [image_sub_eq]
    exact combEquiv_image_of_injective (AffineEquiv.constVAdd ℝ V (-c)).toAffineMap
      (AffineEquiv.constVAdd ℝ V (-c)).injective Y
  exact ⟨hY', h0', h.combEquiv_polar.trans
    ((CombEquiv.polar_iff h.polytopeSet h.core hY' h0').2 hYY')⟩

/-- An inclusion-reversing face bijection `D` with ranks adding up to `dim X + 1`. -/
private theorem exists_antiIso_rank (hX : PolytopeSet X) (h : IsIntrinsicPolar X Y) :
    ∃ D : Face X ≃o (Face Y)ᵒᵈ, ∀ G : Face X,
      G.rank + (OrderDual.ofDual (D G)).rank = finrank ℝ (vectorSpan ℝ X) + 1 := by
  have := h.finiteDimensional
  obtain ⟨e⟩ := h.combEquiv_polar
  set Φ := polarFaceEquiv h.polytopeSet h.core
  refine ⟨e.trans ((OrderIso.dualDual _).trans (OrderIso.dual Φ.symm)), fun G ↦ ?_⟩
  set H : Face Y := Φ.symm (OrderDual.toDual (e G)) with hH
  have hΦH : OrderDual.ofDual (Φ H) = e G := by simp [hH]
  have h1 := rank_add_rank_polarFaceEquiv h.polytopeSet h.core H
  have h2 := Face.rank_orderIso_apply hX (h.polytopeSet.polytopeSet_polar h.core) e G
  have h3 := (h.finrank_eq hX).1
  change G.rank + H.rank = _
  rw [show Φ = polarFaceEquiv h.polytopeSet h.core from rfl] at hΦH
  rw [hΦH, h2] at h1
  omega

/-- **The face anti-isomorphism of an intrinsic polar.** There is an inclusion-reversing face
bijection `D : Face X ≃o (Face Y)ᵒᵈ` such that, with `n = dim X`,
(i) `rk G + rk (D G) = n + 1`;
(ii) for `j + k = n + 1`, the faces of `D G` of rank `k` are as many as the faces of `X` of rank `j`
containing `G`;
(iii) for `j + k = n + 1`, the faces of `Y` of rank `k` containing `D G` are as many as the faces
of `G` of rank `j`.
The interval counts are stated for the same `D`. -/
theorem exists_antiIso (hX : PolytopeSet X) (h : IsIntrinsicPolar X Y) :
    ∃ D : Face X ≃o (Face Y)ᵒᵈ,
      (∀ G : Face X,
        G.rank + (OrderDual.ofDual (D G)).rank = finrank ℝ (vectorSpan ℝ X) + 1) ∧
      (∀ (G : Face X) (j k : ℕ), j + k = finrank ℝ (vectorSpan ℝ X) + 1 →
        Nat.card {H : Face Y // H.rank = k ∧ H ≤ OrderDual.ofDual (D G)} =
          Nat.card {K : Face X // K.rank = j ∧ G ≤ K}) ∧
      (∀ (G : Face X) (j k : ℕ), j + k = finrank ℝ (vectorSpan ℝ X) + 1 →
        Nat.card {H : Face Y // H.rank = k ∧ OrderDual.ofDual (D G) ≤ H} =
          Nat.card {K : Face X // K.rank = j ∧ K ≤ G}) := by
  obtain ⟨D, hD⟩ := exists_antiIso_rank hX h
  refine ⟨D, hD, fun G j k hjk ↦ ?_, fun G j k hjk ↦ ?_⟩
  · refine (Nat.card_congr ((D.toEquiv.trans OrderDual.ofDual).subtypeEquiv fun K ↦ ?_)).symm
    have := hD K
    change K.rank = j ∧ G ≤ K ↔
      (OrderDual.ofDual (D K)).rank = k ∧ OrderDual.ofDual (D K) ≤ OrderDual.ofDual (D G)
    rw [OrderDual.ofDual_le_ofDual, D.le_iff_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  · refine (Nat.card_congr ((D.toEquiv.trans OrderDual.ofDual).subtypeEquiv fun K ↦ ?_)).symm
    have := hD K
    change K.rank = j ∧ K ≤ G ↔
      (OrderDual.ofDual (D K)).rank = k ∧ OrderDual.ofDual (D G) ≤ OrderDual.ofDual (D K)
    rw [OrderDual.ofDual_le_ofDual, D.le_iff_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

/-- **Face numbers of an intrinsic polar.** `f_{k-1}(Y) = f_{j-1}(X)` for `j + k = dim X + 1`, in
rank form: the faces of `Y` of rank `k` are as many as the faces of `X` of rank `j`. -/
theorem natCard_rank_eq (hX : PolytopeSet X) (h : IsIntrinsicPolar X Y) {j k : ℕ}
    (hjk : j + k = finrank ℝ (vectorSpan ℝ X) + 1) :
    Nat.card {H : Face Y // H.rank = k} = Nat.card {G : Face X // G.rank = j} := by
  obtain ⟨D, hD, -⟩ := h.exists_antiIso hX
  refine (Nat.card_congr ((D.toEquiv.trans OrderDual.ofDual).subtypeEquiv fun G ↦ ?_)).symm
  have := hD G
  change G.rank = j ↔ (OrderDual.ofDual (D G)).rank = k
  omega

end IsIntrinsicPolar

end KalaiD5
