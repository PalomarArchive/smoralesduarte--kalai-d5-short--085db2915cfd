module

public import KalaiD5.Geometry.PolygonLink
public import KalaiD5.Counting.FlagFibres
public import KalaiD5.LocalGeometry.ProductTypeFaces

@[expose] public section

/-!
# Two-faces of a five-polytope with tetrahedral-prism facets

Blueprint node `lem:twenty-triangle-count`, clauses (c) and (d); manuscript `kalai_d5_reduced.tex`
L372–L374.

`X` is a polytope with `finrank ℝ (vectorSpan ℝ X) = 5` in a real vector space `E`, and every face
of rank `5` (facet) is `CombEquiv` to `simplexModel 3 ×ˢ simplexModel 1`. No central symmetry and
no hypothesis (H) are used. Write `l_C` for the number of facets containing a face `C` of rank `3`
(a two-face).

* `PolytopeSet.ncard_extremePoints_of_rank_eq_three_of_typeA`: a two-face has `3` or `4` vertices
  (it lies in a facet, by `PolytopeSet.exists_polygonLink`, and `CombEquiv.typeA_faces`);
* `PolytopeSet.even_natCard_facets_ge_of_typeA`: a triangle has `l_C` even and `l_C ≥ 4`. This is
  the route of remark (5) of the blueprint: `l_C` is twice the number of four-vertex ridges
  containing `C` (each facet containing `C` contains exactly one such ridge, and each such ridge
  lies in exactly two facets, by `PolytopeSet.natCard_facets_ge_ridge`);
* `PolytopeSet.natCard_rank_three_le_four_mul_of_typeA`: `f₂(X) ≤ 4 f₄(X)`, by double counting the
  (two-face, facet) incidences over triangles and over quadrilaterals.

Faces of a facet `F` are the faces of `X` contained in `F` (`Face.ofFace`); vertex counts agree
since `extremePoints` of the underlying set is intrinsic.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Double counting of incidences -/

section DoubleCount

variable {α β : Type*} [Finite α] [Finite β]

/-- Double counting of an incidence relation, equality version: if every `a` is related to
exactly `m` elements and every `b` to exactly `n` elements, then `|α| m = |β| n`. -/
theorem natCard_mul_eq_natCard_mul (r : α → β → Prop) {m n : ℕ}
    (hm : ∀ a, Nat.card {b // r a b} = m) (hn : ∀ b, Nat.card {a // r a b} = n) :
    Nat.card α * m = Nat.card β * n := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have h := Finset.card_mul_eq_card_mul (s := (Finset.univ : Finset α))
    (t := (Finset.univ : Finset β)) r (m := m) (n := n)
    (fun a _ ↦ by
      rw [← hm a, Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl)
    (fun b _ ↦ by
      rw [← hn b, Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl)
  simpa [Nat.card_eq_fintype_card] using h

/-- Double counting of an incidence relation, inequality version: if every `a` is related to at
least `m` elements and every `b` to at most `n` elements, then `|α| m ≤ |β| n`. -/
theorem natCard_mul_le_natCard_mul (r : α → β → Prop) {m n : ℕ}
    (hm : ∀ a, m ≤ Nat.card {b // r a b}) (hn : ∀ b, Nat.card {a // r a b} ≤ n) :
    Nat.card α * m ≤ Nat.card β * n := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have h := Finset.card_nsmul_le_card_nsmul (s := (Finset.univ : Finset α))
    (t := (Finset.univ : Finset β)) r (m := m) (n := n)
    (fun a _ ↦ by
      rw [Finset.bipartiteAbove, ← Fintype.card_subtype]
      simpa [Nat.card_eq_fintype_card] using hm a)
    (fun b _ ↦ by
      rw [Finset.bipartiteBelow, ← Fintype.card_subtype]
      simpa [Nat.card_eq_fintype_card] using hn b)
  simpa [Nat.card_eq_fintype_card] using h

end DoubleCount

/-! ### Faces of a facet -/

/-- The faces of a face `F` of `X` satisfying `p` (after viewing them as faces of `X`) are the faces
of `X` contained in `F` satisfying `p`. -/
theorem natCard_face_ofFace_eq (F : Face X) (p : Face X → Prop) :
    Nat.card {K : Face (F : Set E) // p (F.ofFace K)} = Nat.card {K : Face X // K ≤ F ∧ p K} := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun K ↦ ⟨F.ofFace K.1, K.1.isFaceOf.isExtreme.subset, K.2⟩) ⟨?_, ?_⟩)
  · exact fun K L h ↦ Subtype.ext (Face.ofFace_injective F (congrArg Subtype.val h))
  · rintro ⟨K, hK, hp⟩
    obtain ⟨K', hK'⟩ := Face.exists_ofFace_eq F K hK
    exact ⟨⟨K', by simpa [hK'] using hp⟩, Subtype.ext hK'⟩

/-- The faces of `X` satisfying `p` that lie below a face `F` of `X`, counted inside the subtype of
faces satisfying `p`, are the faces of `F` satisfying `p`. -/
theorem natCard_subtype_le_eq (F : Face X) (p : Face X → Prop) :
    Nat.card {C : {C : Face X // p C} // C.1 ≤ F} =
      Nat.card {K : Face (F : Set E) // p (F.ofFace K)} :=
  (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun C : Face X ↦ p C)
    (fun C : Face X ↦ C ≤ F))).trans
    ((Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_comm)).trans
      (natCard_face_ofFace_eq F p).symm)

/-- The faces of rank `3` of `X` are the triangles together with the quadrilaterals, when every
face of rank `3` has `3` or `4` vertices. -/
theorem natCard_rank_three_eq_add (hX : PolytopeSet X) (h : ∀ C : Face X, C.rank = 3 →
    (extremePoints ℝ (C : Set E)).ncard = 3 ∨ (extremePoints ℝ (C : Set E)).ncard = 4) :
    Nat.card {C : Face X // C.rank = 3} =
      Nat.card {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 3} +
        Nat.card {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4} := by
  have := hX.finite_face
  rw [← Nat.card_sum]
  refine Nat.card_congr ?_
  exact
    { toFun := fun C ↦ if h3 : (extremePoints ℝ (C.1 : Set E)).ncard = 3 then
        Sum.inl ⟨C.1, C.2, h3⟩ else Sum.inr ⟨C.1, C.2, (h C.1 C.2).resolve_left h3⟩
      invFun := fun s ↦ s.elim (fun C ↦ ⟨C.1, C.2.1⟩) (fun C ↦ ⟨C.1, C.2.1⟩)
      left_inv := fun C ↦ by
        by_cases h3 : (extremePoints ℝ (C.1 : Set E)).ncard = 3 <;> simp [h3]
      right_inv := fun s ↦ by
        rcases s with ⟨C, hC, hC3⟩ | ⟨C, hC, hC4⟩
        · simp [hC3]
        · have : ¬ (extremePoints ℝ (C : Set E)).ncard = 3 := by omega
          simp [this] }

/-- Every face of rank `3` of a five-polytope lies in at least three facets. -/
theorem PolytopeSet.three_le_natCard_facets_of_rank_eq_three (hX : PolytopeSet X)
    (h5 : finrank ℝ (vectorSpan ℝ X) = 5) {C : Face X} (hC : C.rank = 3) :
    3 ≤ Nat.card {F : Face X // C ≤ F ∧ F.rank = 5} :=
  (hX.exists_polygonLink h5 (C := C) (by omega)).1

/-- A face of rank `3` of a five-polytope lies in some facet. -/
theorem PolytopeSet.exists_facet_of_rank_eq_three (hX : PolytopeSet X)
    (h5 : finrank ℝ (vectorSpan ℝ X) = 5) {C : Face X} (hC : C.rank = 3) :
    ∃ F : Face X, C ≤ F ∧ F.rank = 5 := by
  have h := hX.three_le_natCard_facets_of_rank_eq_three h5 hC
  have : Nonempty {F : Face X // C ≤ F ∧ F.rank = 5} :=
    Nat.card_pos_iff.1 (by omega) |>.1
  obtain ⟨F, hF⟩ := this
  exact ⟨F, hF⟩

variable (hX : PolytopeSet X) (h5 : finrank ℝ (vectorSpan ℝ X) = 5)
  (hA : ∀ F : Face X, F.rank = 5 → CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))

include hX h5 hA

/-- **Clause (c), first part.** In a five-polytope all of whose facets are tetrahedral prisms, every
two-face has `3` or `4` vertices. -/
theorem PolytopeSet.ncard_extremePoints_of_rank_eq_three_of_typeA (C : Face X) (hC : C.rank = 3) :
    (extremePoints ℝ (C : Set E)).ncard = 3 ∨ (extremePoints ℝ (C : Set E)).ncard = 4 := by
  obtain ⟨F, hCF, hF⟩ := hX.exists_facet_of_rank_eq_three h5 hC
  obtain ⟨K, hK⟩ := Face.exists_ofFace_eq F C hCF
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have := (CombEquiv.typeA_faces hFp (hA F hF)).2.1 K (by rw [← Face.rank_ofFace, hK, hC])
  rwa [← Face.coe_ofFace, hK] at this

/-- **Clause (c).** A triangle (a two-face with three vertices) of a five-polytope all of whose
facets are tetrahedral prisms lies in an even number of facets, at least `4`. -/
theorem PolytopeSet.even_natCard_facets_ge_of_typeA (C : Face X) (hC : C.rank = 3)
    (hC3 : (extremePoints ℝ (C : Set E)).ncard = 3) :
    Even (Nat.card {F : Face X // C ≤ F ∧ F.rank = 5}) ∧
      4 ≤ Nat.card {F : Face X // C ≤ F ∧ F.rank = 5} := by
  have h3 := hX.three_le_natCard_facets_of_rank_eq_three h5 hC
  have hev : Even (Nat.card {F : Face X // C ≤ F ∧ F.rank = 5}) := by
    have := hX.exists_facet_of_rank_eq_three h5 hC
    have hfin := hX.finite_face
    -- the four-vertex ridges containing `C`
    let M := {R : Face X // C ≤ R ∧ R.rank = 4 ∧ (extremePoints ℝ (R : Set E)).ncard = 4}
    let N := {F : Face X // C ≤ F ∧ F.rank = 5}
    have hMN := natCard_mul_eq_natCard_mul (α := M) (β := N) (m := 2) (n := 1)
      (fun R F ↦ R.1 ≤ F.1)
      (fun R ↦ by
        have h2 := hX.natCard_facets_ge_ridge (k := 3) h5 R.1 R.2.2.1
        refine Eq.trans (Nat.card_congr ?_) h2
        exact
          { toFun := fun F ↦ ⟨F.1.1, F.2, F.1.2.2⟩
            invFun := fun F ↦ ⟨⟨F.1, R.2.1.trans F.2.1, F.2.2⟩, F.2.1⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl })
      (fun F ↦ by
        have hFp : PolytopeSet (F.1 : Set E) := F.1.isFaceOf.polytopeSet hX
        obtain ⟨K, hK⟩ := Face.exists_ofFace_eq F.1 C F.2.1
        have h1 := (CombEquiv.typeA_faces hFp (hA F.1 F.2.2)).2.2.2.1 K
          (by rw [← Face.rank_ofFace, hK, hC])
          (by rw [← Face.coe_ofFace, hK]; exact hC3)
        have hCK : ∀ R : Face (F.1 : Set E), K ≤ R ↔ C ≤ F.1.ofFace R := fun R ↦ by
          have h : F.1.ofFace K ≤ F.1.ofFace R ↔ K ≤ R := Iff.rfl
          rw [hK] at h
          exact h.symm
        calc Nat.card {R : M // R.1 ≤ F.1}
            = Nat.card {R : Face X // R ≤ F.1 ∧ C ≤ R ∧ R.rank = 4 ∧
                (extremePoints ℝ (R : Set E)).ncard = 4} :=
              Nat.card_congr
                { toFun := fun R ↦ ⟨R.1.1, R.2, R.1.2⟩
                  invFun := fun R ↦ ⟨⟨R.1, R.2.2⟩, R.2.1⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
          _ = Nat.card {R : Face (F.1 : Set E) // C ≤ F.1.ofFace R ∧ (F.1.ofFace R).rank = 4 ∧
                (extremePoints ℝ ((F.1.ofFace R : Face X) : Set E)).ncard = 4} :=
              (natCard_face_ofFace_eq F.1 (fun R ↦ C ≤ R ∧ R.rank = 4 ∧
                (extremePoints ℝ (R : Set E)).ncard = 4)).symm
          _ = Nat.card {R : Face (F.1 : Set E) // K ≤ R ∧ R.rank = 4 ∧
                (extremePoints ℝ (R : Set E)).ncard = 4} :=
              Nat.card_congr (Equiv.subtypeEquivRight fun R ↦ by
                rw [← hCK R]; exact Iff.rfl)
          _ = 1 := h1)
    change Even (Nat.card N)
    exact ⟨Nat.card M, by omega⟩
  exact ⟨hev, by obtain ⟨k, hk⟩ := hev; omega⟩

/-- **Clause (d).** In a five-polytope all of whose facets are tetrahedral prisms, the number of
two-faces is at most four times the number of facets: `f₂(X) ≤ 4 f₄(X)`. -/
theorem PolytopeSet.natCard_rank_three_le_four_mul_of_typeA :
    Nat.card {C : Face X // C.rank = 3} ≤ 4 * Nat.card {F : Face X // F.rank = 5} := by
  have hfin := hX.finite_face
  have h34 := hX.ncard_extremePoints_of_rank_eq_three_of_typeA h5 hA
  rw [natCard_rank_three_eq_add hX h34]
  -- the facets containing a two-face, as a subtype of the facets
  have hfac : ∀ C : Face X, Nat.card {F : {F : Face X // F.rank = 5} // C ≤ F.1} =
      Nat.card {F : Face X // C ≤ F ∧ F.rank = 5} := fun C ↦
    (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun F : Face X ↦ F.rank = 5)
      (fun F : Face X ↦ C ≤ F))).trans (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_comm))
  -- triangles
  have ht : Nat.card {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 3} * 4 ≤
      Nat.card {F : Face X // F.rank = 5} * 8 := by
    refine natCard_mul_le_natCard_mul (fun C F ↦ C.1 ≤ F.1) (fun C ↦ ?_) (fun F ↦ ?_)
    · rw [hfac]
      exact (hX.even_natCard_facets_ge_of_typeA h5 hA C.1 C.2.1 C.2.2).2
    · have hFp : PolytopeSet (F.1 : Set E) := F.1.isFaceOf.polytopeSet hX
      rw [natCard_subtype_le_eq F.1 (fun C ↦ C.rank = 3 ∧
        (extremePoints ℝ (C : Set E)).ncard = 3)]
      exact ((CombEquiv.typeA_faces hFp (hA F.1 F.2)).2.2.1.1).le
  -- quadrilaterals
  have hq : Nat.card {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4} * 3 ≤
      Nat.card {F : Face X // F.rank = 5} * 6 := by
    refine natCard_mul_le_natCard_mul (fun C F ↦ C.1 ≤ F.1) (fun C ↦ ?_) (fun F ↦ ?_)
    · rw [hfac]
      exact hX.three_le_natCard_facets_of_rank_eq_three h5 C.2.1
    · have hFp : PolytopeSet (F.1 : Set E) := F.1.isFaceOf.polytopeSet hX
      rw [natCard_subtype_le_eq F.1 (fun C ↦ C.rank = 3 ∧
        (extremePoints ℝ (C : Set E)).ncard = 4)]
      exact ((CombEquiv.typeA_faces hFp (hA F.1 F.2)).2.2.1.2).le
  generalize Nat.card {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 3} = t
    at ht ⊢
  generalize Nat.card {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4} = q
    at hq ⊢
  generalize Nat.card {F : Face X // F.rank = 5} = f at ht hq ⊢
  omega

end KalaiD5
