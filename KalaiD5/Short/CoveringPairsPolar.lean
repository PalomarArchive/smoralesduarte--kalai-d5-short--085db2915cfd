module

public import KalaiD5.Short.Basic
public import KalaiD5.Short.CoveringPairs
public import KalaiD5.Short.IntrinsicPolar
public import KalaiD5.LocalGeometry.CoverMoment
public import KalaiD5.LocalGeometry.FullSign
public import KalaiD5.Geometry.CentredFaceSpan

@[expose] public section

/-!
# Covering pairs and full facets, through the intrinsic polar

Blueprint nodes `lem:covering-pairs` and `def:full-cover`; manuscript `kalai_d5_reduced.tex`
L250–L263. No new definitions: the ordered covering pairs of `F` are written inline, as in
`PolytopeSet.natCard_coveringPairs_le_ncard_extremePoints_sub_self`.

* `IsIntrinsicPolar.coverFacetPairs_eq_natCard_coveringPairs`: for a polytope `F` of dimension `4`
  and an intrinsic polar `H`, `coverFacetPairs H` is the number of ordered covering pairs of `F`.
  The proof follows the blueprint's "Correspondence of the two counts": an inclusion-reversing
  bijection `D : Face F ≃o (Face H)ᵒᵈ` with `rk G + rk (D G) = 5` (`IsIntrinsicPolar.exists_antiIso`)
  maps the vertices of `F` to the facets of `H` and the facets of `F` to the vertices of `H`, and
  `p ∈ Φ ↔ {p} ≤ Φ ↔ D Φ ≤ D {p}`. Pairs with `p = q` do not occur, since no facet of `H` contains
  all its vertices.
* `CentralAt.isFullFacet_iff_two_mul_ncard`: a facet `F` of a centred polytope is full iff
  `2 f₀(F) = f₀(P)`.
-/

open Set Module Pointwise

namespace KalaiD5

namespace IsIntrinsicPolar

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
  {F : Set E} {H : Set V}

/-- A facet of a polytope `H` of dimension `4` containing every vertex of `H` does not exist: it
would be all of `H`, of rank `5`. -/
private theorem false_of_rank_four_of_extremePoints_subset (hH : PolytopeSet H)
    (h4 : finrank ℝ (vectorSpan ℝ H) = 4) (R : Face H) (hR : R.rank = 4)
    (hsub : extremePoints ℝ H ⊆ (R : Set V)) : False := by
  have hne : H.Nonempty := by
    rcases H.eq_empty_or_nonempty with rfl | hne
    · rw [vectorSpan_empty, finrank_bot] at h4
      omega
    · exact hne
  have hHR : H ⊆ (R : Set V) := by
    calc H = convexHull ℝ (extremePoints ℝ H) := hH.convexHull_extremePoints.symm
      _ ⊆ (R : Set V) := convexHull_min hsub R.isFaceOf.convex
  have hRH : (R : Set V) = H := Subset.antisymm R.isFaceOf.isExtreme.subset hHR
  have := (Face.coe_eq_iff_rank_eq hH hne R).1 hRH
  omega

/-- **Correspondence of the two counts** (blueprint `lem:covering-pairs`): for a polytope `F` of
dimension `4` and an intrinsic polar `H` of `F`, the number `coverFacetPairs H` of ordered pairs of
facets of `H` covering `V(H)` equals the number of ordered covering pairs of `F`, i.e. ordered
pairs of distinct vertices such that every facet of `F` contains one of them. -/
theorem coverFacetPairs_eq_natCard_coveringPairs (hF : PolytopeSet F)
    (h4 : finrank ℝ (vectorSpan ℝ F) = 4) (h : IsIntrinsicPolar F H) :
    coverFacetPairs H =
      Nat.card {p : E × E // p.1 ≠ p.2 ∧ p.1 ∈ extremePoints ℝ F ∧ p.2 ∈ extremePoints ℝ F ∧
        ∀ Φ : Face F, Φ.rank = finrank ℝ (vectorSpan ℝ F) →
          p.1 ∈ (Φ : Set E) ∨ p.2 ∈ (Φ : Set E)} := by
  classical
  have hH := h.polytopeSet
  have hH4 : finrank ℝ (vectorSpan ℝ H) = 4 := (h.finrank_eq hF).2.trans h4
  obtain ⟨D, hD, -⟩ := h.exists_antiIso hF
  rw [h4] at hD
  -- the bijection `e : Face F ≃ Face H` reversing the order
  let e : Face F ≃ Face H := D.toEquiv.trans OrderDual.ofDual
  have he_le : ∀ G G' : Face F, e G ≤ e G' ↔ G' ≤ G := fun G G' ↦ by
    change OrderDual.ofDual (D G) ≤ OrderDual.ofDual (D G') ↔ _
    rw [OrderDual.ofDual_le_ofDual]
    exact D.le_iff_le
  have he_rank : ∀ G : Face F, G.rank + (e G).rank = 5 := hD
  -- vertex faces of `F` and of `H`
  obtain ⟨vf, hvf⟩ : ∃ vf : E → Face F, ∀ x ∈ extremePoints ℝ F, (vf x : Set E) = {x} := by
    refine ⟨fun x ↦ if hx : x ∈ extremePoints ℝ F then
      ⟨{x}, convex_singleton x, isExtreme_singleton.2 hx⟩ else ⟨∅, IsFaceOf.empty⟩, ?_⟩
    intro x hx
    simp only [hx, ↓reduceDIte]
    rfl
  obtain ⟨wf, hwf⟩ : ∃ wf : V → Face H, ∀ x ∈ extremePoints ℝ H, (wf x : Set V) = {x} := by
    refine ⟨fun x ↦ if hx : x ∈ extremePoints ℝ H then
      ⟨{x}, convex_singleton x, isExtreme_singleton.2 hx⟩ else ⟨∅, IsFaceOf.empty⟩, ?_⟩
    intro x hx
    simp only [hx, ↓reduceDIte]
    rfl
  have hvf_rank : ∀ x ∈ extremePoints ℝ F, (vf x).rank = 1 := fun x hx ↦
    (Face.rank_eq_one_iff hF _).2 ⟨x, hx, hvf x hx⟩
  have hwf_rank : ∀ x ∈ extremePoints ℝ H, (wf x).rank = 1 := fun x hx ↦
    (Face.rank_eq_one_iff hH _).2 ⟨x, hx, hwf x hx⟩
  have hvf_le : ∀ x ∈ extremePoints ℝ F, ∀ Φ : Face F, vf x ≤ Φ ↔ x ∈ (Φ : Set E) := fun x hx Φ ↦ by
    rw [← SetLike.coe_subset_coe, hvf x hx, singleton_subset_iff]
  have hwf_le : ∀ x ∈ extremePoints ℝ H, ∀ R : Face H, wf x ≤ R ↔ x ∈ (R : Set V) := fun x hx R ↦ by
    rw [← SetLike.coe_subset_coe, hwf x hx, singleton_subset_iff]
  -- a face of rank `1` is a vertex face
  have hvf_of_rank : ∀ G : Face F, G.rank = 1 → ∃ x ∈ extremePoints ℝ F, vf x = G := fun G hG ↦ by
    obtain ⟨x, hx, hGx⟩ := (Face.rank_eq_one_iff hF G).1 hG
    exact ⟨x, hx, SetLike.coe_injective ((hvf x hx).trans hGx.symm)⟩
  have hwf_of_rank : ∀ R : Face H, R.rank = 1 → ∃ x ∈ extremePoints ℝ H, wf x = R := fun R hR ↦ by
    obtain ⟨x, hx, hRx⟩ := (Face.rank_eq_one_iff hH R).1 hR
    exact ⟨x, hx, SetLike.coe_injective ((hwf x hx).trans hRx.symm)⟩
  -- the covering condition on `H` for `e (vf p)`, `e (vf q)` is that on `F` for `p`, `q`
  have hcov : ∀ p ∈ extremePoints ℝ F, ∀ q ∈ extremePoints ℝ F,
      ((∀ w ∈ extremePoints ℝ H, w ∈ (e (vf p) : Set V) ∨ w ∈ (e (vf q) : Set V)) ↔
        ∀ Φ : Face F, Φ.rank = 4 → p ∈ (Φ : Set E) ∨ q ∈ (Φ : Set E)) := by
    intro p hp q hq
    constructor
    · intro hw Φ hΦ
      have h1 : (e Φ).rank = 1 := by have := he_rank Φ; omega
      obtain ⟨w, hwH, hwΦ⟩ := hwf_of_rank _ h1
      rcases hw w hwH with hp' | hq'
      · left
        rw [← hvf_le p hp, ← he_le]
        rw [← hwΦ, hwf_le w hwH]
        exact hp'
      · right
        rw [← hvf_le q hq, ← he_le]
        rw [← hwΦ, hwf_le w hwH]
        exact hq'
    · intro hΦ w hw
      have h1 : (e.symm (wf w)).rank = 4 := by
        have := he_rank (e.symm (wf w))
        rw [Equiv.apply_symm_apply, hwf_rank w hw] at this
        omega
      rcases hΦ _ h1 with hp' | hq'
      · left
        rw [← hwf_le w hw, ← e.apply_symm_apply (wf w), he_le]
        exact (hvf_le p hp _).2 hp'
      · right
        rw [← hwf_le w hw, ← e.apply_symm_apply (wf w), he_le]
        exact (hvf_le q hq _).2 hq'
  have hrank4 : ∀ x ∈ extremePoints ℝ F, (e (vf x)).rank = 4 := fun x hx ↦ by
    have := he_rank (vf x)
    rw [hvf_rank x hx] at this
    omega
  unfold coverFacetPairs
  simp only [h4]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun p ↦ ⟨(e (vf p.1.1), e (vf p.1.2)), hrank4 _ p.2.2.1, hrank4 _ p.2.2.2.1,
      (hcov _ p.2.2.1 _ p.2.2.2.1).2 p.2.2.2.2⟩) ⟨?_, ?_⟩)
  · rintro ⟨⟨x, y⟩, hxy, hx, hy, hc⟩ ⟨⟨x', y'⟩, hxy', hx', hy', hc'⟩ hE
    have h1 := congrArg (fun p ↦ p.1.1) hE
    have h2 := congrArg (fun p ↦ p.1.2) hE
    simp only at h1 h2
    have h1' := congrArg (fun R : Face F ↦ (R : Set E)) (e.injective h1)
    have h2' := congrArg (fun R : Face F ↦ (R : Set E)) (e.injective h2)
    simp only [hvf _ hx, hvf _ hy, hvf _ hx', hvf _ hy', singleton_eq_singleton_iff] at h1' h2'
    subst h1' h2'
    rfl
  · rintro ⟨⟨R, S⟩, hR, hS, hRS⟩
    have h1 : (e.symm R).rank = 1 := by
      have := he_rank (e.symm R)
      rw [Equiv.apply_symm_apply, hR] at this
      omega
    have h2 : (e.symm S).rank = 1 := by
      have := he_rank (e.symm S)
      rw [Equiv.apply_symm_apply, hS] at this
      omega
    obtain ⟨x, hx, hxR⟩ := hvf_of_rank _ h1
    obtain ⟨y, hy, hyS⟩ := hvf_of_rank _ h2
    have hxR' : e (vf x) = R := by rw [hxR, Equiv.apply_symm_apply]
    have hyS' : e (vf y) = S := by rw [hyS, Equiv.apply_symm_apply]
    have hc : ∀ w ∈ extremePoints ℝ H, w ∈ (e (vf x) : Set V) ∨ w ∈ (e (vf y) : Set V) := by
      rw [hxR', hyS']
      exact hRS
    refine ⟨⟨(x, y), ?_, hx, hy, (hcov x hx y hy).1 hc⟩, ?_⟩
    · rintro (hxy : x = y)
      subst hxy
      refine false_of_rank_four_of_extremePoints_subset hH hH4 R hR fun w hw ↦ ?_
      rcases hc w hw with h' | h'
      · rwa [hxR'] at h'
      · rwa [hxR'] at h'
    · ext <;> simp [hxR', hyS']

end IsIntrinsicPolar

namespace CentralAt

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- **Full facets by vertex count** (blueprint `def:full-cover`, "equivalently `f₀(F) = f₀/2`"):
a facet `F` of a centred full-dimensional polytope `P` is full iff `2 f₀(F) = f₀(P)`. -/
theorem isFullFacet_iff_two_mul_ncard (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) {F : Face P} (hF5 : F.rank = finrank ℝ E) :
    IsFullFacet F ↔
      2 * (extremePoints ℝ (F : Set E)).ncard = (extremePoints ℝ P).ncard := by
  have hfin := hP.extremePoints_finite
  have hPne : P.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [FullDim, hne, AffineSubspace.span_empty] at hfull
    exact bot_ne_top hfull
  have hFP : (F : Set E) ≠ P := fun hFP ↦ by
    have := (Face.coe_eq_iff_rank_eq hP hPne F).1 hFP
    rw [hfull.finrank_vectorSpan] at this
    omega
  have hdisj : Disjoint (extremePoints ℝ P ∩ (F : Set E)) (extremePoints ℝ P ∩ -(F : Set E)) :=
    disjoint_left.2 fun x hx hx' ↦
      hc.neg_notMem_of_mem F.isFaceOf hFP hx.2 (mem_neg.1 hx'.2)
  have hnegP : ∀ x ∈ extremePoints ℝ P, -x ∈ extremePoints ℝ P := fun x hx ↦ by
    have : x ∈ -extremePoints ℝ P := by rw [hc.neg_extremePoints]; exact hx
    exact this
  have hext : extremePoints ℝ (F : Set E) = (F : Set E) ∩ extremePoints ℝ P :=
    F.isFaceOf.extremePoints_eq
  have hneg : extremePoints ℝ P ∩ -(F : Set E) = Neg.neg '' (extremePoints ℝ P ∩ (F : Set E)) := by
    ext x
    constructor
    · rintro ⟨hx, hxF⟩
      exact ⟨-x, ⟨hnegP x hx, mem_neg.1 hxF⟩, neg_neg x⟩
    · rintro ⟨y, ⟨hy, hyF⟩, rfl⟩
      exact ⟨hnegP y hy, mem_neg.2 (by simpa using hyF)⟩
  have hcard : (extremePoints ℝ P ∩ -(F : Set E)).ncard =
      (extremePoints ℝ (F : Set E)).ncard := by
    rw [hneg, ncard_image_of_injective _ neg_injective, hext, inter_comm]
  have hunion : ((extremePoints ℝ P ∩ (F : Set E)) ∪ (extremePoints ℝ P ∩ -(F : Set E))).ncard =
      2 * (extremePoints ℝ (F : Set E)).ncard := by
    rw [ncard_union_eq hdisj (hfin.subset inter_subset_left) (hfin.subset inter_subset_left),
      hcard, hext, inter_comm, two_mul]
  have hsubset : (extremePoints ℝ P ∩ (F : Set E)) ∪ (extremePoints ℝ P ∩ -(F : Set E)) ⊆
      extremePoints ℝ P := union_subset inter_subset_left inter_subset_left
  constructor
  · rintro ⟨-, hfull'⟩
    rw [← hunion]
    congr 1
    refine Subset.antisymm hsubset fun x hx ↦ ?_
    rcases hfull' hx with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  · intro h
    refine ⟨hF5, fun x hx ↦ ?_⟩
    have heq := Set.eq_of_subset_of_ncard_le hsubset (by rw [hunion, h]) hfin
    have hx' : x ∈ (extremePoints ℝ P ∩ (F : Set E)) ∪ (extremePoints ℝ P ∩ -(F : Set E)) :=
      by rw [heq]; exact hx
    rcases hx' with h' | h'
    · exact Or.inl h'.2
    · exact Or.inr h'.2

end CentralAt

end KalaiD5
