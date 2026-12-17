module

public import KalaiD5.Counting.VertexDegree
public import KalaiD5.Geometry.Edge
public import KalaiD5.Geometry.FaceStructure
public import KalaiD5.Short.IntrinsicPolar

@[expose] public section

/-!
# The apices of two square pyramids and the apex facets of `F`

Blueprint node `lem:cover-apices`; manuscript `kalai_d5_reduced.tex` L277–L279.

Let `H` be a polytope, `C` a face of `H` and `R₁ ≠ R₂` faces of `H` containing `C` which are pyramids
over `C` in the sense of vertex sets: `V(Rᵢ) = V(C) ∪ {aᵢ}` with `aᵢ ∉ C` a vertex of `H` (the output
of `PolytopeSet.squarePyramid_of_twoFaceExcess_eq_one`).

* (a) `PolytopeSet.apex_ne_and_notMem_of_squarePyramids`: `a₁ ≠ a₂`, `a₁ ∉ R₂` and `a₂ ∉ R₁`.
* (b)–(d) `IsIntrinsicPolar.exists_apex_facets_of_squarePyramids`: let `F` be a four-polytope, `H` an
  intrinsic polar of `F` and `D : Face F ≃o (Face H)ᵒᵈ` an inclusion-reversing face bijection with
  ranks adding up to `5` (the first clause of `IsIntrinsicPolar.exists_antiIso`). If `C` is a
  two-face (rank `3`) and `R₁, R₂` facets (rank `4`), then `D⁻¹(C)` is an edge `[p, q]` of `F` with
  `D(p) = R₁`, `D(q) = R₂`; `A_p = D⁻¹({a₁})` and `A_q = D⁻¹({a₂})` are distinct facets of `F`, each
  containing just one endpoint of the edge; `p` lies in exactly four edges of `A_p` (and `q` of
  `A_q`), so `2 f₁ - 3 f₀ > 0` for both.

No hypothesis on `twoFaceExcess H` is used, and neither dimension five, nor fullness, nor central
symmetry: `p` and `q` are defined as `D⁻¹(R₁)` and `D⁻¹(R₂)`. The edges of `A_p` through `p`
correspond under `D` to the two-faces of `R₁` through `a₁` (`natCard_faceOf_rank_mem_eq`,
`natCard_rank_mem_le_eq`).
-/

open Set Module

namespace KalaiD5

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]

namespace Face

/-- The faces of rank `n` of a face `A` of `X` containing a point `v` are the faces of `X` of rank
`n` containing `v` and contained in `A` (via `Face.ofFace`). -/
theorem natCard_faceOf_rank_mem_eq {X : Set E} (A : Face X) (n : ℕ) (v : E) :
    Nat.card {K : Face (A : Set E) // K.rank = n ∧ v ∈ (K : Set E)} =
      Nat.card {K : Face X // K.rank = n ∧ v ∈ (K : Set E) ∧ K ≤ A} :=
  Nat.card_congr
    { toFun := fun K ↦ ⟨A.ofFace K.1, K.2.1, K.2.2, K.1.isFaceOf.isExtreme.subset⟩
      invFun := fun K ↦ ⟨⟨K.1, K.1.isFaceOf.of_subset A.isFaceOf K.2.2.2⟩, K.2.1, K.2.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end Face

namespace PolytopeSet

/-- **(a) The two apices** (`lem:cover-apices`): if `R₁ ≠ R₂` are faces of a polytope `H` with
`V(Rᵢ) = V(C) ∪ {aᵢ}` for a face `C`, where `aᵢ ∉ C` are vertices of `H`, then `a₁ ≠ a₂`, `a₁ ∉ R₂`
and `a₂ ∉ R₁`. (The inclusions `C ≤ Rᵢ` of the blueprint follow from the vertex sets and are not
needed.) -/
theorem apex_ne_and_notMem_of_squarePyramids {H : Set V} (hH : PolytopeSet H)
    {C R₁ R₂ : Face H} (hne : R₁ ≠ R₂) {a₁ a₂ : V}
    (ha₁C : a₁ ∉ (C : Set V)) (ha₂C : a₂ ∉ (C : Set V))
    (ha₁ : a₁ ∈ extremePoints ℝ H) (ha₂ : a₂ ∈ extremePoints ℝ H)
    (hR₁ : extremePoints ℝ (R₁ : Set V) = insert a₁ (extremePoints ℝ (C : Set V)))
    (hR₂ : extremePoints ℝ (R₂ : Set V) = insert a₂ (extremePoints ℝ (C : Set V))) :
    a₁ ≠ a₂ ∧ a₁ ∉ (R₂ : Set V) ∧ a₂ ∉ (R₁ : Set V) := by
  have hne' : a₁ ≠ a₂ := by
    rintro rfl
    exact hne (SetLike.coe_injective (eq_of_extremePoints_eq (R₁.isFaceOf.polytopeSet hH)
      (R₂.isFaceOf.polytopeSet hH) (hR₁.trans hR₂.symm)))
  -- a vertex of `H` in a face `R` is a vertex of `R`
  have hmem : ∀ {R : Face H} {a b : V}, a ∈ extremePoints ℝ H →
      extremePoints ℝ (R : Set V) = insert b (extremePoints ℝ (C : Set V)) →
      a ∉ (C : Set V) → a ∈ (R : Set V) → a = b := by
    intro R a b ha hR haC haR
    have hRe : extremePoints ℝ (R : Set V) = (R : Set V) ∩ extremePoints ℝ H :=
      R.isFaceOf.extremePoints_eq
    have : a ∈ extremePoints ℝ (R : Set V) := by
      rw [hRe]
      exact ⟨haR, ha⟩
    rw [hR] at this
    rcases this with h | h
    · exact h
    · exact absurd h.1 haC
  exact ⟨hne', fun h ↦ hne' (hmem ha₁ hR₂ ha₁C h),
    fun h ↦ hne' (hmem ha₂ hR₁ ha₂C h).symm⟩

end PolytopeSet

namespace IsIntrinsicPolar

variable {F : Set E} {H : Set V}

/-- **Interval transport** through an inclusion-reversing face bijection `D` with rank sums
`dim F + 1`: if `P₀ = {p}` and `D A = {a}`, the faces of `F` of rank `j` through `p` contained in `A`
are as many as the faces of `H` of rank `k` through `a` contained in `D P₀`, for
`j + k = dim F + 1`. -/
theorem natCard_rank_mem_le_eq (D : Face F ≃o (Face H)ᵒᵈ)
    (hD : ∀ G : Face F,
      G.rank + (OrderDual.ofDual (D G)).rank = finrank ℝ (vectorSpan ℝ F) + 1)
    {P₀ A : Face F} {p : E} {a : V} (hP₀ : (P₀ : Set E) = {p})
    (hA : ((OrderDual.ofDual (D A) : Face H) : Set V) = {a}) {j k : ℕ}
    (hjk : j + k = finrank ℝ (vectorSpan ℝ F) + 1) :
    Nat.card {K : Face F // K.rank = j ∧ p ∈ (K : Set E) ∧ K ≤ A} =
      Nat.card {L : Face H // L.rank = k ∧ a ∈ (L : Set V) ∧ L ≤ OrderDual.ofDual (D P₀)} := by
  refine Nat.card_congr ((D.toEquiv.trans OrderDual.ofDual).subtypeEquiv fun K ↦ ?_)
  have hK := hD K
  change K.rank = j ∧ p ∈ (K : Set E) ∧ K ≤ A ↔ (OrderDual.ofDual (D K)).rank = k ∧
    a ∈ ((OrderDual.ofDual (D K) : Face H) : Set V) ∧
      OrderDual.ofDual (D K) ≤ OrderDual.ofDual (D P₀)
  have h1 : p ∈ (K : Set E) ↔ OrderDual.ofDual (D K) ≤ OrderDual.ofDual (D P₀) := by
    rw [OrderDual.ofDual_le_ofDual, D.le_iff_le, ← SetLike.coe_subset_coe, hP₀,
      singleton_subset_iff]
  have h2 : K ≤ A ↔ a ∈ ((OrderDual.ofDual (D K) : Face H) : Set V) := by
    rw [← singleton_subset_iff, ← hA, SetLike.coe_subset_coe, OrderDual.ofDual_le_ofDual,
      D.le_iff_le]
  rw [h1, h2]
  constructor
  · rintro ⟨h3, h4, h5⟩
    exact ⟨by omega, h5, h4⟩
  · rintro ⟨h3, h4, h5⟩
    exact ⟨by omega, h5, h4⟩

/-- **Incidence transport**: under an inclusion-reversing face bijection `D`, if `P₀ = {p}` and
`D A = {a}`, then `p ∈ A` iff `a ∈ D P₀`. -/
theorem mem_iff_mem_of_antiIso (D : Face F ≃o (Face H)ᵒᵈ) {P₀ A : Face F} {p : E} {a : V}
    (hP₀ : (P₀ : Set E) = {p}) (hA : ((OrderDual.ofDual (D A) : Face H) : Set V) = {a}) :
    p ∈ (A : Set E) ↔ a ∈ ((OrderDual.ofDual (D P₀) : Face H) : Set V) := by
  rw [← singleton_subset_iff, ← hP₀, SetLike.coe_subset_coe, ← D.le_iff_le,
    ← OrderDual.ofDual_le_ofDual, ← SetLike.coe_subset_coe, hA, singleton_subset_iff]

end IsIntrinsicPolar

namespace PolytopeSet

/-- A three-polytope with a vertex lying in four edges is not simple: `2 f₁ - 3 f₀ > 0`
(`finrank_mul_ncard_le_two_mul_natCard`, with equality only if every vertex lies in exactly three
edges, `two_mul_natCard_eq_iff`). -/
theorem two_mul_natCard_sub_pos_of_natCard_edges_mem {R : Set E} (hR : PolytopeSet R)
    (h3 : finrank ℝ (vectorSpan ℝ R) = 3) {p : E} (hp : p ∈ extremePoints ℝ R)
    (h4 : Nat.card {K : Face R // K.rank = 2 ∧ p ∈ (K : Set E)} = 4) :
    0 < 2 * (Nat.card {K : Face R // K.rank = 2} : ℤ) - 3 * ((extremePoints ℝ R).ncard : ℤ) := by
  have hle := hR.finrank_mul_ncard_le_two_mul_natCard
  have heq := hR.two_mul_natCard_eq_iff
  rw [h3] at hle heq
  have hne : 2 * Nat.card {K : Face R // K.rank = 2} ≠ 3 * (extremePoints ℝ R).ncard := by
    intro h
    have := heq.1 h p hp
    omega
  generalize Nat.card {K : Face R // K.rank = 2} = a at *
  generalize (extremePoints ℝ R).ncard = n at *
  omega

end PolytopeSet

namespace IsIntrinsicPolar

variable {F : Set E} {H : Set V}

/-- **One apex facet** (`lem:cover-apices` (c), (d), one side). Let `F` be a four-polytope and `D` an
inclusion-reversing face bijection onto the faces of `H` with rank sums `5`. If the vertex face
`P₀ = {p}` of `F` is sent to a face `R` of `H`, and `a ∈ R` is a vertex of `H` lying in exactly four
faces of rank `3` of `R`, then `A = D⁻¹({a})` is a facet of `F` containing `p`, `p` lies in exactly
four edges of `A`, and `2 f₁(A) - 3 f₀(A) > 0`. -/
theorem exists_apex_facet (hF : PolytopeSet F) (h4 : finrank ℝ (vectorSpan ℝ F) = 4)
    (D : Face F ≃o (Face H)ᵒᵈ)
    (hD : ∀ G : Face F,
      G.rank + (OrderDual.ofDual (D G)).rank = finrank ℝ (vectorSpan ℝ F) + 1)
    {P₀ : Face F} {p : E} (hP₀ : (P₀ : Set E) = {p}) (hp : p ∈ extremePoints ℝ F)
    {a : V} (ha : a ∈ extremePoints ℝ H) (haR : a ∈ ((OrderDual.ofDual (D P₀) : Face H) : Set V))
    (hn : Nat.card {L : Face ((OrderDual.ofDual (D P₀) : Face H) : Set V) //
      L.rank = 3 ∧ a ∈ (L : Set V)} = 4) :
    ∃ A : Face F, A.rank = 4 ∧ ((OrderDual.ofDual (D A) : Face H) : Set V) = {a} ∧
      p ∈ (A : Set E) ∧
      Nat.card {K : Face (A : Set E) // K.rank = 2 ∧ p ∈ (K : Set E)} = 4 ∧
      0 < 2 * (Nat.card {K : Face (A : Set E) // K.rank = 2} : ℤ) -
        3 * ((extremePoints ℝ (A : Set E)).ncard : ℤ) := by
  set A : Face F := D.symm (OrderDual.toDual (Face.ofExtremePoint ha)) with hAdef
  have hDA : OrderDual.ofDual (D A) = Face.ofExtremePoint ha := by simp [A]
  have hAa : ((OrderDual.ofDual (D A) : Face H) : Set V) = {a} := by rw [hDA]; rfl
  have hrA : A.rank = 4 := by
    have h1 := hD A
    rw [hDA, Face.rank_ofExtremePoint, h4] at h1
    omega
  have hpA : p ∈ (A : Set E) := (mem_iff_mem_of_antiIso D hP₀ hAa).2 haR
  have hcard : Nat.card {K : Face (A : Set E) // K.rank = 2 ∧ p ∈ (K : Set E)} = 4 := by
    rw [Face.natCard_faceOf_rank_mem_eq, natCard_rank_mem_le_eq D hD hP₀ hAa (k := 3)
      (by rw [h4]), ← Face.natCard_faceOf_rank_mem_eq, hn]
  have hApoly : PolytopeSet (A : Set E) := A.isFaceOf.polytopeSet hF
  have hA3 : finrank ℝ (vectorSpan ℝ (A : Set E)) = 3 :=
    A.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hrA
  have hAe : extremePoints ℝ (A : Set E) = (A : Set E) ∩ extremePoints ℝ F :=
    A.isFaceOf.extremePoints_eq
  have hpA' : p ∈ extremePoints ℝ (A : Set E) := by rw [hAe]; exact ⟨hpA, hp⟩
  exact ⟨A, hrA, hAa, hpA, hcard,
    hApoly.two_mul_natCard_sub_pos_of_natCard_edges_mem hA3 hpA' hcard⟩

/-- The vertex face `D⁻¹(R)` of a facet `R` of `H` (rank `4`), for a four-polytope `F`. -/
theorem exists_vertex_of_rank_eq_four (hF : PolytopeSet F) (h4 : finrank ℝ (vectorSpan ℝ F) = 4)
    (D : Face F ≃o (Face H)ᵒᵈ)
    (hD : ∀ G : Face F,
      G.rank + (OrderDual.ofDual (D G)).rank = finrank ℝ (vectorSpan ℝ F) + 1)
    {R : Face H} (hR : R.rank = 4) :
    ∃ P₀ : Face F, OrderDual.ofDual (D P₀) = R ∧
      ∃ p ∈ extremePoints ℝ F, (P₀ : Set E) = {p} := by
  refine ⟨D.symm (OrderDual.toDual R), by simp, ?_⟩
  refine (Face.rank_eq_one_iff hF _).1 ?_
  have h1 := hD (D.symm (OrderDual.toDual R))
  simp only [OrderIso.apply_symm_apply, OrderDual.ofDual_toDual] at h1
  rw [hR, h4] at h1
  omega

/-- **(b)–(d) The dual edge and the apex facets** (`lem:cover-apices`). Let `F` be a four-polytope,
`H` an intrinsic polar of `F` and `D : Face F ≃o (Face H)ᵒᵈ` an inclusion-reversing face bijection
with ranks adding up to `5`. Let `C` be a two-face of `H` contained in the distinct facets `R₁, R₂`,
which are pyramids over `C` with apices `a₁, a₂` (`V(Rᵢ) = V(C) ∪ {aᵢ}`, `aᵢ ∉ C` vertices of `H`),
each apex lying in exactly four two-faces of its facet. Then there are distinct vertices `p, q` of `F`
with
(b) `D⁻¹(C) = [p, q]`, `D({p}) = R₁` and `D({q}) = R₂`;
(c) distinct facets `A_p = D⁻¹({a₁})`, `A_q = D⁻¹({a₂})` of `F` with `p ∈ A_p`, `q ∉ A_p`,
  `q ∈ A_q`, `p ∉ A_q`;
(d) `p` lies in exactly four edges of `A_p`, `q` in exactly four edges of `A_q`, and
  `2 f₁ - 3 f₀ > 0` for `A_p` and for `A_q`.
No hypothesis on `twoFaceExcess H` is needed. -/
theorem exists_apex_facets_of_squarePyramids (hF : PolytopeSet F)
    (h4 : finrank ℝ (vectorSpan ℝ F) = 4) (h : IsIntrinsicPolar F H)
    (D : Face F ≃o (Face H)ᵒᵈ)
    (hD : ∀ G : Face F,
      G.rank + (OrderDual.ofDual (D G)).rank = finrank ℝ (vectorSpan ℝ F) + 1)
    {C R₁ R₂ : Face H} (hC : C.rank = 3) (hR₁ : R₁.rank = 4) (hR₂ : R₂.rank = 4)
    (hne : R₁ ≠ R₂) (hC₁ : C ≤ R₁) (hC₂ : C ≤ R₂) {a₁ a₂ : V}
    (ha₁C : a₁ ∉ (C : Set V)) (ha₂C : a₂ ∉ (C : Set V))
    (ha₁ : a₁ ∈ extremePoints ℝ H) (ha₂ : a₂ ∈ extremePoints ℝ H)
    (hV₁ : extremePoints ℝ (R₁ : Set V) = insert a₁ (extremePoints ℝ (C : Set V)))
    (hV₂ : extremePoints ℝ (R₂ : Set V) = insert a₂ (extremePoints ℝ (C : Set V)))
    (hn₁ : Nat.card {L : Face (R₁ : Set V) // L.rank = 3 ∧ a₁ ∈ (L : Set V)} = 4)
    (hn₂ : Nat.card {L : Face (R₂ : Set V) // L.rank = 3 ∧ a₂ ∈ (L : Set V)} = 4) :
    ∃ p q : E, p ∈ extremePoints ℝ F ∧ q ∈ extremePoints ℝ F ∧ p ≠ q ∧
      ((D.symm (OrderDual.toDual C) : Face F) : Set E) = segment ℝ p q ∧
      (∀ P₀ : Face F, (P₀ : Set E) = {p} → OrderDual.ofDual (D P₀) = R₁) ∧
      (∀ P₀ : Face F, (P₀ : Set E) = {q} → OrderDual.ofDual (D P₀) = R₂) ∧
      ∃ Ap Aq : Face F, Ap.rank = 4 ∧ Aq.rank = 4 ∧ Ap ≠ Aq ∧
        ((OrderDual.ofDual (D Ap) : Face H) : Set V) = {a₁} ∧
        ((OrderDual.ofDual (D Aq) : Face H) : Set V) = {a₂} ∧
        p ∈ (Ap : Set E) ∧ q ∉ (Ap : Set E) ∧ q ∈ (Aq : Set E) ∧ p ∉ (Aq : Set E) ∧
        Nat.card {K : Face (Ap : Set E) // K.rank = 2 ∧ p ∈ (K : Set E)} = 4 ∧
        Nat.card {K : Face (Aq : Set E) // K.rank = 2 ∧ q ∈ (K : Set E)} = 4 ∧
        0 < 2 * (Nat.card {K : Face (Ap : Set E) // K.rank = 2} : ℤ) -
          3 * ((extremePoints ℝ (Ap : Set E)).ncard : ℤ) ∧
        0 < 2 * (Nat.card {K : Face (Aq : Set E) // K.rank = 2} : ℤ) -
          3 * ((extremePoints ℝ (Aq : Set E)).ncard : ℤ) := by
  have hH := h.polytopeSet
  obtain ⟨ha₁₂, ha₁R₂, ha₂R₁⟩ :=
    PolytopeSet.apex_ne_and_notMem_of_squarePyramids hH hne ha₁C ha₂C ha₁ ha₂ hV₁ hV₂
  -- (b) the vertices `p = D⁻¹(R₁)` and `q = D⁻¹(R₂)`
  obtain ⟨P₁, hDP₁, p, hp, hP₁⟩ := exists_vertex_of_rank_eq_four hF h4 D hD hR₁
  obtain ⟨P₂, hDP₂, q, hq, hP₂⟩ := exists_vertex_of_rank_eq_four hF h4 D hD hR₂
  have hpq : p ≠ q := by
    rintro rfl
    have : P₁ = P₂ := SetLike.coe_injective (hP₁.trans hP₂.symm)
    exact hne (by rw [← hDP₁, ← hDP₂, this])
  set G : Face F := D.symm (OrderDual.toDual C) with hGdef
  have hDG : OrderDual.ofDual (D G) = C := by simp [G]
  have hrG : G.rank = 2 := by
    have h1 := hD G
    rw [hDG, hC, h4] at h1
    omega
  have hmemG : ∀ {P₀ : Face F} {x : E}, (P₀ : Set E) = {x} → C ≤ OrderDual.ofDual (D P₀) →
      x ∈ (G : Set E) := by
    intro P₀ x hx hle
    rw [← hDG, OrderDual.ofDual_le_ofDual, D.le_iff_le] at hle
    exact (SetLike.coe_subset_coe.2 hle) (by rw [hx]; exact mem_singleton x)
  have hpG : p ∈ (G : Set E) := hmemG hP₁ (hDP₁ ▸ hC₁)
  have hqG : q ∈ (G : Set E) := hmemG hP₂ (hDP₂ ▸ hC₂)
  have hGseg : (G : Set E) = segment ℝ p q := by
    obtain ⟨v, -, w, -, -, hGvw⟩ := (Face.rank_eq_two_iff hF G).1 hrG
    have hGe : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ F :=
      G.isFaceOf.extremePoints_eq
    have hvw : ∀ x ∈ extremePoints ℝ F, x ∈ (G : Set E) → x = v ∨ x = w := by
      intro x hx hxG
      have : x ∈ extremePoints ℝ (G : Set E) := by rw [hGe]; exact ⟨hxG, hx⟩
      rwa [hGvw, extremePoints_segment, mem_insert_iff, mem_singleton_iff] at this
    rw [hGvw]
    rcases hvw p hp hpG with rfl | rfl <;> rcases hvw q hq hqG with rfl | rfl
    · exact absurd rfl hpq
    · rfl
    · exact segment_symm ℝ _ _
    · exact absurd rfl hpq
  have hvert₁ : ∀ P₀ : Face F, (P₀ : Set E) = {p} → OrderDual.ofDual (D P₀) = R₁ := by
    intro P₀ hP₀
    rw [show P₀ = P₁ from SetLike.coe_injective (hP₀.trans hP₁.symm), hDP₁]
  have hvert₂ : ∀ P₀ : Face F, (P₀ : Set E) = {q} → OrderDual.ofDual (D P₀) = R₂ := by
    intro P₀ hP₀
    rw [show P₀ = P₂ from SetLike.coe_injective (hP₀.trans hP₂.symm), hDP₂]
  -- (c), (d) the apex facets
  have hmemR : ∀ {R : Face H} {a : V},
      extremePoints ℝ (R : Set V) = insert a (extremePoints ℝ (C : Set V)) → a ∈ (R : Set V) := by
    intro R a hV
    have : a ∈ extremePoints ℝ (R : Set V) := by rw [hV]; exact mem_insert a _
    exact this.1
  obtain ⟨Ap, hrAp, hAp, hpAp, hcp, hnsp⟩ := exists_apex_facet hF h4 D hD hP₁ hp ha₁
    (hDP₁ ▸ hmemR hV₁) (hDP₁ ▸ hn₁)
  obtain ⟨Aq, hrAq, hAq, hqAq, hcq, hnsq⟩ := exists_apex_facet hF h4 D hD hP₂ hq ha₂
    (hDP₂ ▸ hmemR hV₂) (hDP₂ ▸ hn₂)
  have hApq : Ap ≠ Aq := by
    intro heq
    rw [heq, hAq] at hAp
    exact ha₁₂ (singleton_eq_singleton_iff.1 hAp).symm
  have hqAp : q ∉ (Ap : Set E) := by
    rw [mem_iff_mem_of_antiIso D hP₂ hAp, hDP₂]
    exact ha₁R₂
  have hpAq : p ∉ (Aq : Set E) := by
    rw [mem_iff_mem_of_antiIso D hP₁ hAq, hDP₁]
    exact ha₂R₁
  exact ⟨p, q, hp, hq, hpq, hGseg, hvert₁, hvert₂, Ap, Aq, hrAp, hrAq, hApq, hAp, hAq,
    hpAp, hqAp, hqAq, hpAq, hcp, hcq, hnsp, hnsq⟩

end IsIntrinsicPolar

end KalaiD5
