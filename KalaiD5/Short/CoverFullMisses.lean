module

public import KalaiD5.LocalGeometry.FullFacetVertices
public import KalaiD5.Geometry.FewFacets
public import KalaiD5.Geometry.Pyramid
public import KalaiD5.Counting.FaceDoubleCount
public import KalaiD5.Counting.LowDimEuler
public import KalaiD5.Short.IntrinsicPolar
public import KalaiD5.Short.RidgeMisses

@[expose] public section

/-!
# Full facets miss three vertices per facet, are not pyramids, and their polars satisfy (SC2)

Blueprint node `lem:cover-full-misses`; manuscript `kalai_d5_reduced.tex` L281–L282, L286–L288.

Standing hypotheses (H) (blueprint chapter `smallcounts.tex`): `E` is a real vector space with
`finrank ℝ E = 5`, `P ⊆ E` is a full-dimensional polytope centred at `0`, not Hanner, with
`s(P) ≤ 243`; `F` is a full facet of `P` (`IsFullFacet F`).

* (a) `CentralAt.ncard_extremePoints_add_three_le_of_isFullFacet`: every facet `Φ` of `F` has
  `f₀(Φ) + 3 ≤ f₀(F)`;
* (b) `CentralAt.two_le_natCard_facets_notMem_of_isFullFacet` and
  `CentralAt.not_isPyramid_of_isFullFacet`: every vertex of `F` misses at least two facets of `F`,
  and `F` is not a pyramid;
* (c) `CentralAt.isIntrinsicPolar_misses_of_isFullFacet`: for an intrinsic polar `Y` of `F`, every
  vertex of `Y` lies outside at least three facets of `Y`, and every facet `G` of `Y` has
  `f₀(G) + 2 ≤ f₀(Y)`.

No new definitions. Part (c) is stated for an arbitrary real vector space `V` containing `Y`.
-/

open Set Module

namespace KalaiD5

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V] {P : Set E}

/-- The faces of rank `n` through a point `v` and those missing it are all faces of rank `n`. -/
private theorem natCard_rank_mem_add_natCard_notMem {X : Set V} (hX : PolytopeSet X) (n : ℕ)
    (v : V) :
    Nat.card {G : Face X // G.rank = n ∧ v ∈ (G : Set V)} +
        Nat.card {G : Face X // G.rank = n ∧ v ∉ (G : Set V)} =
      Nat.card {G : Face X // G.rank = n} := by
  classical
  have := hX.finite_face
  set α := {G : Face X // G.rank = n}
  have h1 := Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun G : Face X ↦ G.rank = n) (fun G ↦ v ∈ (G : Set V))).symm
  have h2 := Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun G : Face X ↦ G.rank = n) (fun G ↦ v ∉ (G : Set V))).symm
  rw [h1, h2, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl (fun G : α ↦ v ∈ (G.1 : Set V)))

/-- The vertices of a face `A` of a polytope `X` are the faces of rank `1` below `A`
(`Face.faceEquivLE`, `PolytopeSet.natCard_rank_eq_one`). -/
private theorem natCard_rank_eq_one_le {X : Set V} (hX : PolytopeSet X) (A : Face X) :
    Nat.card {K : Face X // K.rank = 1 ∧ K ≤ A} = (extremePoints ℝ (A : Set V)).ncard := by
  refine Eq.trans ?_ (A.isFaceOf.polytopeSet hX).natCard_rank_eq_one
  refine (Nat.card_congr
    { toFun := fun K ↦ ⟨A.faceEquivLE.symm ⟨K.1, K.2.2⟩, K.2.1⟩
      invFun := fun K ↦ ⟨(A.faceEquivLE K.1).1, K.2, (A.faceEquivLE K.1).2⟩
      left_inv := fun K ↦ by simp
      right_inv := fun K ↦ by simp })

namespace CentralAt

variable [FiniteDimensional ℝ E]

/-- **Lemma `lem:cover-full-misses` (a).** Under (H), every facet `Φ` of a full facet `F` of `P`
misses at least three vertices of `F`: `f₀(Φ) + 3 ≤ f₀(F)`. -/
theorem ncard_extremePoints_add_three_le_of_isFullFacet (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    {F : Face P} (hF : IsFullFacet F) {Φ : Face (F : Set E)} (hΦ : Φ.rank = 4) :
    (extremePoints ℝ (Φ : Set E)).ncard + 3 ≤ (extremePoints ℝ (F : Set E)).ncard := by
  have hrk : (F.ofFace Φ).rank = 4 := by rw [Face.rank_ofFace]; exact hΦ
  have h1 := (two_mul_ncard_extremePoints_add_six_le_of_rank_eq_four hP hfull hc h5 hnH h243
    hrk).2.2
  have h2 := ncard_extremePoints_eq_two_mul_of_isFullFacet hP hfull hc hF
  change 2 * (extremePoints ℝ (Φ : Set E)).ncard + 6 ≤ _ at h1
  omega

omit [FiniteDimensional ℝ E] in
/-- The full facet `F` is a polytope of dimension four. -/
private theorem finrank_vectorSpan_of_isFullFacet (h5 : finrank ℝ E = 5) {F : Face P}
    (hF : IsFullFacet F) : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
  F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) (by rw [hF.1, h5])

/-- **Lemma `lem:cover-full-misses` (b), the pyramid part.** Under (H), a full facet `F` is not a
pyramid over any `R` with any apex `a`. -/
theorem not_isPyramid_of_isFullFacet (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    {F : Face P} (hF : IsFullFacet F) (R : Set E) (a : E) : ¬ IsPyramid (F : Set E) R a := by
  intro hpyr
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have hdim := finrank_vectorSpan_of_isFullFacet h5 hF
  have hRF : IsFaceOf R (F : Set E) := hpyr.isFaceOf
  have hRne : R.Nonempty := by
    by_contra hR
    rw [not_nonempty_iff_eq_empty] at hR
    subst hR
    have h1 := hpyr.extremePoints_eq
    have h2 : (extremePoints ℝ (F : Set E)).ncard = 1 := by
      rw [h1]; simp
    have h3 := hFP.finrank_vectorSpan_add_one_le_ncard
      (F.nonempty_of_rank_eq_add_one (k := 4) (by rw [hF.1, h5]))
    omega
  let Φ : Face (F : Set E) := ⟨R, hRF.convex, hRF.isExtreme⟩
  have hΦ : Φ.rank = 4 := by
    have h1 := Φ.rank_eq_finrank_vectorSpan_add_one hRne
    have h2 := hpyr.finrank_vectorSpan hRne
    change Φ.rank = finrank ℝ (vectorSpan ℝ R) + 1 at h1
    omega
  have ha := ncard_extremePoints_add_three_le_of_isFullFacet hP hfull hc h5 hnH h243 hF hΦ
  have hfin : (extremePoints ℝ R).Finite := (hRF.polytopeSet hFP).extremePoints_finite
  have hcard : (extremePoints ℝ (F : Set E)).ncard = (extremePoints ℝ R).ncard + 1 := by
    rw [hpyr.extremePoints_eq]
    have : a ∉ extremePoints ℝ R := fun h ↦ hpyr.notMem_affineSpan
      (subset_affineSpan ℝ _ (extremePoints_subset h))
    rw [Set.ncard_insert_of_notMem this hfin]
  change (extremePoints ℝ R).ncard + 3 ≤ _ at ha
  omega

/-- **Lemma `lem:cover-full-misses` (b).** Under (H), every vertex `v` of a full facet `F` misses at
least two facets of `F` (faces of rank `4`). -/
theorem two_le_natCard_facets_notMem_of_isFullFacet (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    {F : Face P} (hF : IsFullFacet F) :
    ∀ v ∈ extremePoints ℝ (F : Set E),
      2 ≤ Nat.card {G : Face (F : Set E) // G.rank = 4 ∧ v ∉ (G : Set E)} := by
  intro v hv
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have hdim := finrank_vectorSpan_of_isFullFacet h5 hF
  have := hFP.finite_face
  obtain ⟨G, hG1, hG2⟩ := PolytopeSet.exists_facet_notMem hFP hv
  rw [hdim] at hG1
  have hpos : 0 < Nat.card {G : Face (F : Set E) // G.rank = 4 ∧ v ∉ (G : Set E)} :=
    Nat.card_pos_iff.2 ⟨⟨⟨G, hG1, hG2⟩⟩, inferInstance⟩
  by_contra hlt
  have h1 : Nat.card {G : Face (F : Set E) // G.rank = 4 ∧ v ∉ (G : Set E)} = 1 := by omega
  have hsum := natCard_rank_mem_add_natCard_notMem hFP 4 v
  have hiff := (PolytopeSet.natCard_facets_mem_add_one_eq_iff hFP hv).1
  rw [hdim] at hiff
  obtain ⟨R, hR⟩ := hiff (by omega)
  exact not_isPyramid_of_isFullFacet hP hfull hc h5 hnH h243 hF R v hR

/-- **Lemma `lem:cover-full-misses` (c).** Under (H), let `Y` be an intrinsic polar of a full facet
`F`. Every vertex of `Y` lies outside at least three facets of `Y`, and every facet `G` of `Y` has
`f₀(G) + 2 ≤ f₀(Y)`. -/
theorem isIntrinsicPolar_misses_of_isFullFacet (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
    {F : Face P} (hF : IsFullFacet F) {Y : Set V} (hY : IsIntrinsicPolar (F : Set E) Y) :
    (∀ y ∈ extremePoints ℝ Y, 3 ≤ Nat.card {G : Face Y // G.rank = 4 ∧ y ∉ (G : Set V)}) ∧
      ∀ G : Face Y, G.rank = 4 →
        (extremePoints ℝ (G : Set V)).ncard + 2 ≤ (extremePoints ℝ Y).ncard := by
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have hdim := finrank_vectorSpan_of_isFullFacet h5 hF
  have hYP : PolytopeSet Y := hY.polytopeSet
  obtain ⟨D, hD1, hD2, hD3⟩ := hY.exists_antiIso hFP
  rw [hdim] at hD1 hD2 hD3
  have hfac : Nat.card {H : Face Y // H.rank = 4} = (extremePoints ℝ (F : Set E)).ncard := by
    rw [hY.natCard_rank_eq hFP (j := 1) (k := 4) (by omega), hFP.natCard_rank_eq_one]
  have hvert : (extremePoints ℝ Y).ncard = Nat.card {G : Face (F : Set E) // G.rank = 4} := by
    rw [← hYP.natCard_rank_eq_one, hY.natCard_rank_eq hFP (j := 4) (k := 1) (by omega)]
  refine ⟨fun y hy ↦ ?_, fun G hG ↦ ?_⟩
  · let yf : Face Y := ⟨{y}, convex_singleton _, isExtreme_singleton.2 hy⟩
    have hyf : yf.rank = 1 := (Face.rank_eq_one_iff hYP yf).2 ⟨y, hy, rfl⟩
    set Φ : Face (F : Set E) := D.symm (OrderDual.toDual yf) with hΦdef
    have hDΦ : OrderDual.ofDual (D Φ) = yf := by simp [hΦdef]
    have hΦ : Φ.rank = 4 := by have := hD1 Φ; rw [hDΦ] at this; omega
    have h3 := hD3 Φ 1 4 (by omega)
    rw [hDΦ, natCard_rank_eq_one_le hFP Φ] at h3
    have h3' : Nat.card {H : Face Y // H.rank = 4 ∧ y ∈ (H : Set V)} =
        (extremePoints ℝ (Φ : Set E)).ncard := by
      rw [← h3]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun H ↦
        and_congr_right fun _ ↦ (Set.singleton_subset_iff (s := (H : Set V)) (a := y)).symm)
    have hsum := natCard_rank_mem_add_natCard_notMem hYP 4 y
    have ha := ncard_extremePoints_add_three_le_of_isFullFacet hP hfull hc h5 hnH h243 hF hΦ
    omega
  · set v : Face (F : Set E) := D.symm (OrderDual.toDual G) with hvdef
    have hDv : OrderDual.ofDual (D v) = G := by simp [hvdef]
    have hv1 : v.rank = 1 := by have := hD1 v; rw [hDv] at this; omega
    obtain ⟨w, hw, hvw⟩ := (Face.rank_eq_one_iff hFP v).1 hv1
    have h2 := hD2 v 4 1 (by omega)
    rw [hDv, natCard_rank_eq_one_le hYP G] at h2
    have h2' : Nat.card {K : Face (F : Set E) // K.rank = 4 ∧ w ∈ (K : Set E)} =
        (extremePoints ℝ (G : Set V)).ncard := by
      rw [h2]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ and_congr_right fun _ ↦ by
        change w ∈ (K : Set E) ↔ (v : Set E) ⊆ (K : Set E)
        rw [hvw, Set.singleton_subset_iff])
    have hsum := natCard_rank_mem_add_natCard_notMem hFP 4 w
    have hb := two_le_natCard_facets_notMem_of_isFullFacet hP hfull hc h5 hnH h243 hF w hw
    omega

end CentralAt

end KalaiD5
