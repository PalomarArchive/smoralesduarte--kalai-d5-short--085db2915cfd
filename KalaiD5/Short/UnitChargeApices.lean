module

public import KalaiD5.Counting.DisjointNonsimpleFacets
public import KalaiD5.Counting.FaceDoubleCount
public import KalaiD5.Counting.LowDimEuler
public import KalaiD5.Short.CoverApices
public import KalaiD5.Short.CoverSquarePyramid
public import KalaiD5.Short.IntrinsicPolarSignature
public import KalaiD5.Short.UnitCharge

@[expose] public section

/-!
# Two apex facets at unit charge

Blueprint node `lem:unit-charge-apices`; manuscript `kalai_d5_reduced.tex` L302–L304, proof as in
`blueprint/src/chapters/smallcounts.tex` (`lem:unit-charge-apices`). General: no dimension five, an
arbitrary real vector space.

Let `F` be a four-polytope with `z(F) = flagDefect F = 1`, `H` an intrinsic polar of `F`,
`D : Face F ≃o (Face H)ᵒᵈ` an inclusion-reversing face bijection with rank sums `5`, and `[p, q]` an
edge of `F` with `δ = 1` and `α_p = α_q = 1`.

* `IsIntrinsicPolar.squarePyramids_of_flagDefect_eq_one`: (a)–(c) of the blueprint. `C = D([p, q])`
  is a two-face of `H` with four vertices, `R₁ = D({p})` and `R₂ = D({q})` are distinct facets of `H`
  containing `C`, and both are square pyramids over `C`, each apex lying in four two-faces of its
  facet. The vertex count of `C` is the number of facets of `F` containing `[p, q]`
  (`edgeDefect = 1`), and `f₂(Rᵢ)` is the number of edges of `F` through the vertex
  (`degreeExcess = 1`), both by transport along `D`; then
  `PolytopeSet.squarePyramid_of_twoFaceExcess_eq_one` with `twoFaceExcess H = flagDefect F = 1`
  (`IsIntrinsicPolar.twoFaceExcess_eq_flagDefect`).
* `PolytopeSet.exists_apex_facets_of_flagDefect_eq_one`: (d). By
  `IsIntrinsicPolar.exists_apex_facets_of_squarePyramids`, the dual edge `D⁻¹(C)` has endpoints `p', q'`
  with `D({p'}) = R₁`, `D({q'}) = R₂`; injectivity of `D` gives `p' = p` and `q' = q`.
* `PolytopeSet.exists_two_nonsimple_facets_of_charge_eq_one`: at `u(F) = 1`, `z(F) = 1`, the edge
  exists (`PolytopeSet.exists_edge_edgeDefect_eq_one_of_charge_eq_one`), so `F` has two distinct
  nonsimple facets.
* `PolytopeSet.flagDefect_eq_one_and_ten_le_of_charge_eq_one`: `lem:unit-charge-disjoint`. If distinct
  nonsimple facets are disjoint, then `z(F) = 1` and `f₀(F) ≥ 10`.
-/

open Set Module

namespace KalaiD5

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]

namespace IsIntrinsicPolar

variable {F : Set E} {H : Set V}

/-- The faces of rank `n` of a face `A` of `X` are the faces of `X` of rank `n` contained in `A`
(via `Face.ofFace`). -/
private theorem natCard_faceOf_rank_eq {X : Set V} (A : Face X) (n : ℕ) :
    Nat.card {K : Face (A : Set V) // K.rank = n} =
      Nat.card {K : Face X // K.rank = n ∧ K ≤ A} :=
  Nat.card_congr
    { toFun := fun K ↦ ⟨A.ofFace K.1, K.2, K.1.isFaceOf.isExtreme.subset⟩
      invFun := fun K ↦ ⟨⟨K.1, K.1.isFaceOf.of_subset A.isFaceOf K.2.2⟩, K.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- **Interval transport** through `D` (the `D`-only form of the second clause of
`IsIntrinsicPolar.exists_antiIso`): for `j + k = dim F + 1`, the faces of `H` of rank `k` below
`D G` are as many as the faces of `F` of rank `j` above `G`. -/
private theorem natCard_rank_le_eq' (D : Face F ≃o (Face H)ᵒᵈ)
    (hD : ∀ G : Face F,
      G.rank + (OrderDual.ofDual (D G)).rank = finrank ℝ (vectorSpan ℝ F) + 1)
    (G : Face F) {j k : ℕ} (hjk : j + k = finrank ℝ (vectorSpan ℝ F) + 1) :
    Nat.card {L : Face H // L.rank = k ∧ L ≤ OrderDual.ofDual (D G)} =
      Nat.card {K : Face F // K.rank = j ∧ G ≤ K} := by
  refine (Nat.card_congr ((D.toEquiv.trans OrderDual.ofDual).subtypeEquiv fun K ↦ ?_)).symm
  have := hD K
  change K.rank = j ∧ G ≤ K ↔
    (OrderDual.ofDual (D K)).rank = k ∧ OrderDual.ofDual (D K) ≤ OrderDual.ofDual (D G)
  rw [OrderDual.ofDual_le_ofDual, D.le_iff_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

/-- **The square pyramids over the dual of the contributing edge** (`lem:unit-charge-apices`
(a)–(c)). Let `F` be a four-polytope with `z(F) = 1`, `H` an intrinsic polar of `F` and
`D : Face F ≃o (Face H)ᵒᵈ` an inclusion-reversing face bijection with rank sums `5`. Let `p ≠ q` be
vertices of `F` with `G = [p, q]` and `P₀ = {p}`, `Q₀ = {q}` faces of `F`, such that
`δ([p, q]) = 1` and `α_p = α_q = 1`. Put `C = D G`, `R₁ = D P₀`, `R₂ = D Q₀`. Then `C` is a two-face
of `H` with four vertices, `R₁ ≠ R₂` are facets of `H` containing `C`, and each `Rᵢ` has five two-faces
and is a square pyramid over `C`: `V(Rᵢ) = V(C) ∪ {aᵢ}` for a vertex `aᵢ ∉ C` of `H`, lying in four
two-faces of `Rᵢ`. -/
theorem squarePyramids_of_flagDefect_eq_one (hF : PolytopeSet F)
    (h4 : finrank ℝ (vectorSpan ℝ F) = 4) (hz : flagDefect F = 1) (h : IsIntrinsicPolar F H)
    (D : Face F ≃o (Face H)ᵒᵈ)
    (hD : ∀ G : Face F,
      G.rank + (OrderDual.ofDual (D G)).rank = finrank ℝ (vectorSpan ℝ F) + 1)
    {p q : E} (_hp : p ∈ extremePoints ℝ F) (_hq : q ∈ extremePoints ℝ F) (hpq : p ≠ q)
    {G P₀ Q₀ : Face F} (hG : (G : Set E) = segment ℝ p q) (hP₀ : (P₀ : Set E) = {p})
    (hQ₀ : (Q₀ : Set E) = {q}) (hδ : edgeDefect F (segment ℝ p q) = 1)
    (hαp : degreeExcess F p = 1) (hαq : degreeExcess F q = 1)
    {C R₁ R₂ : Face H} (hC : C = OrderDual.ofDual (D G)) (hR₁ : R₁ = OrderDual.ofDual (D P₀))
    (hR₂ : R₂ = OrderDual.ofDual (D Q₀)) :
    C.rank = 3 ∧ (extremePoints ℝ (C : Set V)).ncard = 4 ∧ R₁.rank = 4 ∧ R₂.rank = 4 ∧
      R₁ ≠ R₂ ∧ C ≤ R₁ ∧ C ≤ R₂ ∧
      (Nat.card {L : Face (R₁ : Set V) // L.rank = 3} = 5 ∧
        ∃ a₁ ∈ extremePoints ℝ H, a₁ ∉ (C : Set V) ∧
          extremePoints ℝ (R₁ : Set V) = insert a₁ (extremePoints ℝ (C : Set V)) ∧
          Nat.card {L : Face (R₁ : Set V) // L.rank = 3 ∧ a₁ ∈ (L : Set V)} = 4) ∧
      (Nat.card {L : Face (R₂ : Set V) // L.rank = 3} = 5 ∧
        ∃ a₂ ∈ extremePoints ℝ H, a₂ ∉ (C : Set V) ∧
          extremePoints ℝ (R₂ : Set V) = insert a₂ (extremePoints ℝ (C : Set V)) ∧
          Nat.card {L : Face (R₂ : Set V) // L.rank = 3 ∧ a₂ ∈ (L : Set V)} = 4) := by
  have hH := h.polytopeSet
  have hex : twoFaceExcess H = 1 := (h.twoFaceExcess_eq_flagDefect hF h4).trans hz
  -- ranks
  have hG2 : G.rank = 2 := (G.rank_eq_two_iff_of_coe_eq_segment hG).2 hpq
  have hP1 : P₀.rank = 1 := P₀.rank_eq_one_of_coe_eq_singleton hP₀
  have hQ1 : Q₀.rank = 1 := Q₀.rank_eq_one_of_coe_eq_singleton hQ₀
  have hC3 : C.rank = 3 := by
    have := hD G
    rw [← hC, h4] at this
    omega
  have hR₁4 : R₁.rank = 4 := by
    have := hD P₀
    rw [← hR₁, h4] at this
    omega
  have hR₂4 : R₂.rank = 4 := by
    have := hD Q₀
    rw [← hR₂, h4] at this
    omega
  -- (a) `C` has four vertices: the facets of `F` through the edge
  have hfac : Nat.card {K : Face F // K.rank = 4 ∧ G ≤ K} = 4 := by
    have h1 : Nat.card {K : Face F // K.rank = 4 ∧ G ≤ K} =
        Nat.card {K : Face F // K.rank = 4 ∧ segment ℝ p q ⊆ (K : Set E)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ by
        rw [← hG]
        rfl)
    have h2 : (Nat.card {K : Face F // K.rank = 4 ∧ segment ℝ p q ⊆ (K : Set E)} : ℤ) - 3 = 1 :=
      hδ
    omega
  have hC4 : (extremePoints ℝ (C : Set V)).ncard = 4 := by
    have hCpoly : PolytopeSet (C : Set V) := C.isFaceOf.polytopeSet hH
    rw [← hCpoly.natCard_rank_eq_one, natCard_faceOf_rank_eq, hC,
      natCard_rank_le_eq' D hD G (j := 4) (k := 1) (by rw [h4])]
    exact hfac
  -- (b) the facets `R₁`, `R₂` contain `C`, and are distinct
  have hle : ∀ {P : Face F} {x : E}, (P : Set E) = {x} → x ∈ segment ℝ p q →
      OrderDual.ofDual (D G) ≤ OrderDual.ofDual (D P) := fun {P x} hx hxs ↦
    OrderDual.ofDual_le_ofDual.2 (D.monotone (by
      change (P : Set E) ⊆ G
      rw [hx, hG]
      exact singleton_subset_iff.2 hxs))
  have hCR₁ : C ≤ R₁ := by
    rw [hC, hR₁]
    exact hle hP₀ (left_mem_segment ℝ p q)
  have hCR₂ : C ≤ R₂ := by
    rw [hC, hR₂]
    exact hle hQ₀ (right_mem_segment ℝ p q)
  have hne : R₁ ≠ R₂ := by
    intro heq
    rw [hR₁, hR₂] at heq
    have h1 : P₀ = Q₀ := D.injective (OrderDual.ofDual.injective heq)
    have h2 : ({p} : Set E) = {q} := by rw [← hP₀, ← hQ₀, h1]
    exact hpq (singleton_eq_singleton_iff.1 h2)
  -- the degree bridge: `f₂(Rᵢ) = deg(vertex) = 5`
  have hdeg : ∀ {R : Face H} {P : Face F} {x : E}, (P : Set E) = {x} → R = OrderDual.ofDual (D P) →
      degreeExcess F x = 1 → Nat.card {L : Face (R : Set V) // L.rank = 3} = 5 := by
    intro R P x hx hR hα
    have h1 : Nat.card {K : Face F // K.rank = 2 ∧ P ≤ K} =
        Nat.card {K : Face F // K.rank = 2 ∧ x ∈ (K : Set E)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ by
        change K.rank = 2 ∧ (P : Set E) ⊆ K ↔ _
        rw [hx, singleton_subset_iff])
    have h2 : (Nat.card {K : Face F // K.rank = 2 ∧ x ∈ (K : Set E)} : ℤ) - 4 = 1 := hα
    rw [natCard_faceOf_rank_eq, hR, natCard_rank_le_eq' D hD P (j := 2) (k := 3) (by rw [h4]), h1]
    omega
  have hf₁ := hdeg hP₀ hR₁ hαp
  have hf₂ := hdeg hQ₀ hR₂ hαq
  -- (c) square pyramids
  obtain ⟨-, -, a₁, ha₁, ha₁C, hV₁, -, hn₁⟩ := PolytopeSet.squarePyramid_of_twoFaceExcess_eq_one hH
    hex hC3 hC4 hR₁4 hCR₁ (Or.inr hf₁.le)
  obtain ⟨-, -, a₂, ha₂, ha₂C, hV₂, -, hn₂⟩ := PolytopeSet.squarePyramid_of_twoFaceExcess_eq_one hH
    hex hC3 hC4 hR₂4 hCR₂ (Or.inr hf₂.le)
  exact ⟨hC3, hC4, hR₁4, hR₂4, hne, hCR₁, hCR₂, ⟨hf₁, a₁, ha₁, ha₁C, hV₁, hn₁⟩,
    ⟨hf₂, a₂, ha₂, ha₂C, hV₂, hn₂⟩⟩

end IsIntrinsicPolar

namespace PolytopeSet

variable {F : Set E}

/-- **Two apex facets at a contributing edge** (`lem:unit-charge-apices`). Let `F` be a
four-polytope with `z(F) = 1` and `[p, q]` an edge with `δ([p, q]) = 1`, `α_p = α_q = 1`. Then `F`
has two distinct facets `A_p`, `A_q`, with `p ∈ A_p`, `q ∉ A_p`, `q ∈ A_q`, `p ∉ A_q`, each of which
is nonsimple: `2 f₁ - 3 f₀ > 0`. -/
theorem exists_apex_facets_of_flagDefect_eq_one (hF : PolytopeSet F)
    (h4 : finrank ℝ (vectorSpan ℝ F) = 4) (hz : flagDefect F = 1) {p q : E}
    (hp : p ∈ extremePoints ℝ F) (hq : q ∈ extremePoints ℝ F) (hpq : p ≠ q) (hE : IsEdge F p q)
    (hδ : edgeDefect F (segment ℝ p q) = 1) (hαp : degreeExcess F p = 1)
    (hαq : degreeExcess F q = 1) :
    ∃ Ap Aq : Face F, Ap.rank = 4 ∧ Aq.rank = 4 ∧ Ap ≠ Aq ∧ p ∈ (Ap : Set E) ∧
      q ∉ (Ap : Set E) ∧ q ∈ (Aq : Set E) ∧ p ∉ (Aq : Set E) ∧
      0 < 2 * (Nat.card {K : Face (Ap : Set E) // K.rank = 2} : ℤ) -
        3 * ((extremePoints ℝ (Ap : Set E)).ncard : ℤ) ∧
      0 < 2 * (Nat.card {K : Face (Aq : Set E) // K.rank = 2} : ℤ) -
        3 * ((extremePoints ℝ (Aq : Set E)).ncard : ℤ) := by
  obtain ⟨H, h⟩ := hF.exists_isIntrinsicPolar h4
  obtain ⟨D, hD, -⟩ := h.exists_antiIso hF
  obtain ⟨G, -, hG⟩ := hE
  set P₀ : Face F := Face.ofExtremePoint hp with hP₀def
  set Q₀ : Face F := Face.ofExtremePoint hq with hQ₀def
  have hP₀ : (P₀ : Set E) = {p} := Face.coe_ofExtremePoint hp
  have hQ₀ : (Q₀ : Set E) = {q} := Face.coe_ofExtremePoint hq
  obtain ⟨hC3, -, hR₁4, hR₂4, hne, hCR₁, hCR₂, ⟨-, a₁, ha₁, ha₁C, hV₁, hn₁⟩,
      ⟨-, a₂, ha₂, ha₂C, hV₂, hn₂⟩⟩ :=
    IsIntrinsicPolar.squarePyramids_of_flagDefect_eq_one hF h4 hz h D hD hp hq hpq hG hP₀ hQ₀ hδ
      hαp hαq rfl rfl rfl
  obtain ⟨p', q', hp', hq', -, -, hvert₁, hvert₂, Ap, Aq, hrAp, hrAq, hApq, -, -, hpAp, hqAp,
      hqAq, hpAq, -, -, hnsp, hnsq⟩ :=
    IsIntrinsicPolar.exists_apex_facets_of_squarePyramids hF h4 h D hD hC3 hR₁4 hR₂4 hne hCR₁
      hCR₂ ha₁C ha₂C ha₁ ha₂ hV₁ hV₂ hn₁ hn₂
  -- the endpoints `p', q'` of the dual edge are `p`, `q`
  have hpp : p' = p := by
    have h1 := hvert₁ (Face.ofExtremePoint hp') (Face.coe_ofExtremePoint hp')
    have h2 : Face.ofExtremePoint hp' = P₀ := D.injective (OrderDual.ofDual.injective
      (h1.trans rfl))
    have := congrArg (fun K : Face F ↦ (K : Set E)) h2
    rw [hP₀] at this
    exact singleton_eq_singleton_iff.1 (by simpa using this)
  have hqq : q' = q := by
    have h1 := hvert₂ (Face.ofExtremePoint hq') (Face.coe_ofExtremePoint hq')
    have h2 : Face.ofExtremePoint hq' = Q₀ := D.injective (OrderDual.ofDual.injective
      (h1.trans rfl))
    have := congrArg (fun K : Face F ↦ (K : Set E)) h2
    rw [hQ₀] at this
    exact singleton_eq_singleton_iff.1 (by simpa using this)
  subst hpp hqq
  exact ⟨Ap, Aq, hrAp, hrAq, hApq, hpAp, hqAp, hqAq, hpAq, hnsp, hnsq⟩

/-- **Two nonsimple facets at unit charge** (`lem:unit-charge-apices`). A four-polytope `F` with
`u(F) = 1` and `z(F) = 1` has two distinct facets `A ≠ A'`, both nonsimple: `2 f₁ - 3 f₀ > 0`. -/
theorem exists_two_nonsimple_facets_of_charge_eq_one (hF : PolytopeSet F)
    (h4 : finrank ℝ (vectorSpan ℝ F) = 4) (hu : charge F = 1) (hz : flagDefect F = 1) :
    ∃ A A' : Face F, A.rank = 4 ∧ A'.rank = 4 ∧ A ≠ A' ∧
      0 < 2 * (Nat.card {K : Face (A : Set E) // K.rank = 2} : ℤ) -
        3 * ((extremePoints ℝ (A : Set E)).ncard : ℤ) ∧
      0 < 2 * (Nat.card {K : Face (A' : Set E) // K.rank = 2} : ℤ) -
        3 * ((extremePoints ℝ (A' : Set E)).ncard : ℤ) := by
  obtain ⟨p, hp, q, hq, hpq, hE, hδ, -, hαp, hαq, -⟩ :=
    hF.exists_edge_edgeDefect_eq_one_of_charge_eq_one h4 hu hz
  obtain ⟨Ap, Aq, hrAp, hrAq, hne, -, -, -, -, hAp, hAq⟩ :=
    hF.exists_apex_facets_of_flagDefect_eq_one h4 hz hp hq hpq hE hδ hαp hαq
  exact ⟨Ap, Aq, hrAp, hrAq, hne, hAp, hAq⟩

/-- **Disjoint nonsimple facets at unit charge** (`lem:unit-charge-disjoint`). Let `F` be a
four-polytope with `u(F) = 1` such that any two distinct facets with positive ridge moment are
disjoint (the hypothesis form of `charge_le_flagDefect_of_disjoint`). Then `z(F) = 1` and
`f₀(F) ≥ 10`. -/
theorem flagDefect_eq_one_and_ten_le_of_charge_eq_one (hF : PolytopeSet F)
    (h4 : finrank ℝ (vectorSpan ℝ F) = 4) (hu : charge F = 1)
    (hdisj : ∀ R R' : Face F, R.rank = 4 → R'.rank = 4 → R ≠ R' →
      0 < 2 * ((Nat.card {L : Face (R : Set E) // L.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ (R : Set E)).ncard : ℤ) - 4) →
      0 < 2 * ((Nat.card {L : Face (R' : Set E) // L.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ (R' : Set E)).ncard : ℤ) - 4) →
      Disjoint (R : Set E) (R' : Set E)) :
    flagDefect F = 1 ∧ 10 ≤ (extremePoints ℝ F).ncard := by
  have hz : flagDefect F = 1 :=
    le_antisymm (hF.flagDefect_le_one_of_charge_eq_one h4 hu)
      (hu ▸ hF.charge_le_flagDefect_of_disjoint h4 hdisj)
  refine ⟨hz, ?_⟩
  obtain ⟨A, A', hA, hA', hne, hnA, hnA'⟩ :=
    hF.exists_two_nonsimple_facets_of_charge_eq_one h4 hu hz
  have h3 : finrank ℝ (vectorSpan ℝ (A : Set E)) = 3 :=
    A.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hA
  have h3' : finrank ℝ (vectorSpan ℝ (A' : Set E)) = 3 :=
    A'.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hA'
  have hpA : PolytopeSet (A : Set E) := A.isFaceOf.polytopeSet hF
  have hpA' : PolytopeSet (A' : Set E) := A'.isFaceOf.polytopeSet hF
  have hdis : Disjoint (A : Set E) (A' : Set E) := by
    refine hdisj A A' hA hA' hne ?_ ?_
    · rwa [hpA.ridgeMoment_eq_of_finrank_eq_three h3]
    · rwa [hpA'.ridgeMoment_eq_of_finrank_eq_three h3']
  have h5 := hpA.five_le_ncard_extremePoints_of_nonsimple h3 hnA
  have h5' := hpA'.five_le_ncard_extremePoints_of_nonsimple h3' hnA'
  have hsub : extremePoints ℝ (A : Set E) ∪ extremePoints ℝ (A' : Set E) ⊆ extremePoints ℝ F := by
    rintro x (hx | hx)
    · exact (A.isFaceOf.extremePoints_eq.subset hx).2
    · exact (A'.isFaceOf.extremePoints_eq.subset hx).2
  have hdv : Disjoint (extremePoints ℝ (A : Set E)) (extremePoints ℝ (A' : Set E)) :=
    hdis.mono extremePoints_subset extremePoints_subset
  have hfin : (extremePoints ℝ (A : Set E)).Finite := hpA.extremePoints_finite
  have hfin' : (extremePoints ℝ (A' : Set E)).Finite := hpA'.extremePoints_finite
  have := Set.ncard_le_ncard hsub hF.extremePoints_finite
  rw [Set.ncard_union_eq hdv hfin hfin'] at this
  omega

end PolytopeSet

end KalaiD5
