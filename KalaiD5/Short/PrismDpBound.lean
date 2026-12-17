module

public import KalaiD5.Short.PrismKernelPoint
public import KalaiD5.Short.PrismForms
public import KalaiD5.Short.SmallEighteen
public import KalaiD5.Geometry.CentredFaceSpan
public import KalaiD5.Geometry.RelInterior
public import KalaiD5.Geometry.SimplexProductType

@[expose] public section

/-!
# `D(P) ≤ 14` for a tetrahedral-prism facet; no such facet at eighteen vertices

Blueprint nodes `lem:prism-dp-bound`, clauses (d) and (e), and `lem:small-vertices`, clause (c);
manuscript `kalai_d5_reduced.tex` L238–L245.

Setting (T) is that of `KalaiD5/Short/PrismDiagonals.lean`: `E` is a real vector space with
`finrank ℝ E = 5`, `P ⊆ E` is a full-dimensional polytope centred at `0`, not Hanner, with
`s(P) ≤ 243` and eighteen vertices, `F` is a facet whose face lattice is that of `Δ₃ × Δ₁`, given
by the bijections `ρ`, `ω`; `c` is a vertex of `P` with `c, -c ∉ F`, and `φ_j` are the forms of
`CentralAt.exists_ridgeForm_of_typeA_facet`, `W = ker (φ_1, …, φ_4)`.

* `CentralAt.natCard_squares_outside_le_two_of_typeA_facet` (d): at most two quadrilateral
  two-faces of `P` lie neither in `F` nor in `-F`. Each such `C` has the vertex form of (b)
  (`CentralAt.extremePoints_twoFace_of_not_subset_of_typeA_facet`), so by (c)
  (`CentralAt.exists_mem_ker_pi_core_of_typeA_facet`) the line `W = ℝ w`
  (`CentralAt.ker_pi_ridgeForms_of_typeA_facet`) contains a point `x_C = s_C • w` of the relative
  interior of `C`; `s_C ≠ 0` as `0 ∉ aff C` (`CentralAt.zero_notMem_affineSpan`). Two such
  quadrilaterals with `s_C`, `s_C'` of the same sign have `x_C = x_C'` (`CentralAt.eq_of_smul_mem`,
  applied to `w` or `-w`), so `C = F_P(x_C) = C'` (`PolytopeSet.setOf_add_smul_sub_mem_eq_iff_core`,
  `Face.setOf_add_smul_sub_mem_eq_of_relint`). Hence `C ↦ (0 < s_C)` is injective into `Bool`.
* `CentralAt.twoFaceExcess_le_fourteen_of_typeA_facet` (e): `D(P) ≤ 14`. By `lem:prism-rank` (c)
  (`CentralAt.twoFaceExcess_eq_squareCount_of_typeA_facet`) `D(P)` is the number of quadrilateral
  two-faces; six lie in `F`, six in `-F` (`CentralAt.natCard_squares_subset_of_typeA_facet`) and at
  most two outside `±F` by (d).
* `CentralAt.not_combEquiv_typeA_of_ncard_eq_eighteen` (`lem:small-vertices` (c)): under (H) with
  eighteen vertices no facet of `P` is a tetrahedral prism, since (e) contradicts
  `CentralAt.sixteen_le_twoFaceExcess_of_ncard_eq_eighteen` (`D(P) ≥ 16`).

No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- `𝓕[C] b`: the smallest face of `C` containing `b` (`lem:relint-points`). -/
local notation "𝓕[" C "] " b:max => Set.ofPred fun x ↦ x ∈ C ∧ ∃ ε : ℝ, 0 < ε ∧ b + ε • (b - x) ∈ C

/-! ### (d) At most two quadrilaterals outside `±F` -/

/-- **Lemma `lem:prism-dp-bound` (d).** Under (T), with a vertex `c` of `P` such that `c, -c ∉ F`
and the forms `φ_j` of `CentralAt.exists_ridgeForm_of_typeA_facet`, at most two quadrilateral
two-faces of `P` lie neither in `F` nor in `-F`. Each meets the line `W = ker (φ_1, …, φ_4)` in a
relative interior point (clause (c)); the ray from `0` on each side of `W` meets at most one point of
a proper face (`CentralAt.eq_of_smul_mem`), and distinct faces have disjoint relative interiors. -/
theorem CentralAt.natCard_squares_outside_le_two_of_typeA_facet [FiniteDimensional ℝ E]
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18)
    {F : Face P} (hF : F.rank = 5) (ρ : Fin 4 ⊕ Fin 2 ≃ {G : Face (F : Set E) // G.rank = 3 + 1})
    (ω : Fin 4 × Fin 2 ≃ extremePoints ℝ (F : Set E))
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j)
    {c : E} (hcP : c ∈ extremePoints ℝ P) (hcF : c ∉ (F : Set E)) (hcF' : -c ∉ (F : Set E))
    (φ : Fin 4 → Module.Dual ℝ E)
    (hφ : ∀ j, (∀ i, i ≠ j → ∀ s, φ j (ω (i, s)) = 0) ∧ 0 < φ j (ω (j, 0)) ∧
      0 < φ j (ω (j, 1)) ∧ φ j c ≠ 0) :
    Nat.card {C : Face P // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      ¬ (C : Set E) ⊆ F ∧ ¬ (C : Set E) ⊆ -(F : Set E)} ≤ 2 := by
  classical
  have hφ' : ∀ j, (∀ i, i ≠ j → ∀ s, φ j (ω (i, s)) = 0) ∧ 0 < φ j (ω (j, 0)) ∧
      0 < φ j (ω (j, 1)) := fun j ↦ ⟨(hφ j).1, (hφ j).2.1, (hφ j).2.2.1⟩
  -- the kernel line `W = ℝ w`
  obtain ⟨-, -, hker⟩ :=
    CentralAt.ker_pi_ridgeForms_of_typeA_facet hP hfull hc h5 hnH h243 hv hF ρ ω hρω φ hφ'
  set w : E := φ 0 (ω (0, 1)) • (ω (0, 0) : E) - φ 0 (ω (0, 0)) • (ω (0, 1) : E) with hw
  have hkerw : LinearMap.ker (LinearMap.pi φ) = Submodule.span ℝ {w} := (hker 0).2
  -- each quadrilateral outside `±F` has a relative interior point `s • w`, `s ≠ 0`
  have hpt : ∀ C : {C : Face P // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      ¬ (C : Set E) ⊆ F ∧ ¬ (C : Set E) ⊆ -(F : Set E)}, ∃ s : ℝ, s ≠ 0 ∧
        ((C : Face P) : Set E) ≠ P ∧ s • w ∈ ((C : Face P) : Set E) ∧
        𝓕[P] (s • w) = ((C : Face P) : Set E) := by
    rintro ⟨C, hC, h4, hCF, hCF'⟩
    obtain ⟨j, k, hjk, ε, ε', hε, hε', hext⟩ :=
      CentralAt.extremePoints_twoFace_of_not_subset_of_typeA_facet hP hfull hc h5 hnH h243 hv hF
        ρ ω hρω hcP hcF hcF' φ hφ C hC h4.ge hCF hCF'
    obtain ⟨x, hxC, hxW, hcore⟩ :=
      CentralAt.exists_mem_ker_pi_core_of_typeA_facet hP hfull hc h5 hnH h243 hv hF ρ ω hρω φ hφ'
        hC hjk hε hε' hext
    rw [hkerw, Submodule.mem_span_singleton] at hxW
    obtain ⟨s, rfl⟩ := hxW
    have hCP : (C : Set E) ≠ P := by
      intro h
      have h2 := C.finrank_vectorSpan_of_rank_eq_add_one (k := 2) hC
      rw [h, hfull.finrank_vectorSpan_eq_five h5] at h2
      omega
    refine ⟨s, ?_, hCP, hxC, ?_⟩
    · rintro rfl
      rw [zero_smul] at hxC
      exact CentralAt.zero_notMem_affineSpan hP hfull hc C.isFaceOf hCP (mem_affineSpan ℝ hxC)
    · exact C.setOf_add_smul_sub_mem_eq_of_relint hxC
        ((PolytopeSet.setOf_add_smul_sub_mem_eq_iff_core (C.isFaceOf.polytopeSet hP) hxC).2 hcore)
  choose s hs0 hCP hsC hsF using hpt
  -- the side of `0` on `W` determines the quadrilateral
  have hinj : Function.Injective fun C ↦ decide (0 < s C) := by
    intro C C' h
    have hiff : 0 < s C ↔ 0 < s C' := decide_eq_decide.1 h
    have hss : s C = s C' := by
      by_cases hpos : 0 < s C
      · exact CentralAt.eq_of_smul_mem hP hc C.1.isFaceOf C'.1.isFaceOf (hCP C) (hCP C') hpos
          (hiff.1 hpos) (hsC C) (hsC C')
      · have hn : s C < 0 := lt_of_le_of_ne (not_lt.1 hpos) (hs0 C)
        have hn' : s C' < 0 := lt_of_le_of_ne (not_lt.1 (hpos ∘ hiff.2)) (hs0 C')
        have h1 : (-s C) • (-w) ∈ ((C : Face P) : Set E) := by rw [neg_smul_neg]; exact hsC C
        have h2 : (-s C') • (-w) ∈ ((C' : Face P) : Set E) := by rw [neg_smul_neg]; exact hsC C'
        have := CentralAt.eq_of_smul_mem hP hc C.1.isFaceOf C'.1.isFaceOf (hCP C) (hCP C')
          (neg_pos.2 hn) (neg_pos.2 hn') h1 h2
        linarith
    refine Subtype.ext (SetLike.coe_injective ?_)
    rw [← hsF C, ← hsF C', hss]
  have := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this

/-! ### (e) `D(P) ≤ 14` -/

/-- A three-way union bound: the elements satisfying `p ∧ q` satisfy in addition `a`, or `b`, or
neither. -/
private theorem natCard_le_add_add {α : Type*} [Finite α] (p q a b : α → Prop) :
    Nat.card {x // p x ∧ q x} ≤ Nat.card {x // p x ∧ q x ∧ a x} +
      Nat.card {x // p x ∧ q x ∧ b x} + Nat.card {x // p x ∧ q x ∧ ¬ a x ∧ ¬ b x} := by
  classical
  have := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
  tauto

/-- **Lemma `lem:prism-dp-bound` (e).** Under (H), if `P` has eighteen vertices and a facet `F` of
the combinatorial type of the tetrahedral prism `Δ₃ × Δ₁`, then `D(P) ≤ 14`: `D(P)` is the number of
quadrilateral two-faces (`CentralAt.twoFaceExcess_eq_squareCount_of_typeA_facet`), six of them lie
in `F`, six in `-F` (`CentralAt.natCard_squares_subset_of_typeA_facet`), and at most two outside
`±F` (`CentralAt.natCard_squares_outside_le_two_of_typeA_facet`). -/
theorem CentralAt.twoFaceExcess_le_fourteen_of_typeA_facet [FiniteDimensional ℝ E]
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18)
    (F : Face P) (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    twoFaceExcess P ≤ 14 := by
  obtain ⟨-, ρ, ω, hρω⟩ := PolytopeSet.exists_facetEquiv_of_combEquiv_simplexModel_prod
    (F.isFaceOf.polytopeSet hP) (p := 3) (q := 1) (by norm_num) le_rfl hA
  obtain ⟨-, c, hcP, hcF, hcF', -⟩ :=
    CentralAt.extremePoints_eq_of_typeA_facet hP hfull hc h5 hnH h243 hv hF ρ ω hρω
  choose φ _hφker hφ using fun j ↦
    CentralAt.exists_ridgeForm_of_typeA_facet hP hfull hc h5 hnH h243 hv hF ρ ω hρω hcP hcF hcF' j
  obtain ⟨-, hD⟩ := CentralAt.twoFaceExcess_eq_squareCount_of_typeA_facet hP hfull hc h5 hnH h243
    hv hF ρ ω hρω hcP hcF hcF' φ hφ
  obtain ⟨hF6, hF6'⟩ := CentralAt.natCard_squares_subset_of_typeA_facet hP hfull hc h5 F hF hA
  have h2 := CentralAt.natCard_squares_outside_le_two_of_typeA_facet hP hfull hc h5 hnH h243 hv hF
    ρ ω hρω hcP hcF hcF' φ hφ
  have := hP.finite_face
  have hU := natCard_le_add_add (fun C : Face P ↦ C.rank = 3)
    (fun C ↦ (extremePoints ℝ (C : Set E)).ncard = 4) (fun C ↦ (C : Set E) ⊆ F)
    (fun C ↦ (C : Set E) ⊆ -(F : Set E))
  have hle : Nat.card {C : Face P // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4} ≤ 14 := by
    omega
  rw [hD, squareCount]
  exact_mod_cast hle

/-! ### `lem:small-vertices` (c) -/

/-- **Lemma `lem:small-vertices` (c).** Under (H), if `P` has eighteen vertices then no facet of
`P` is combinatorially a tetrahedral prism `Δ₃ × Δ₁`: otherwise `D(P) ≤ 14`
(`CentralAt.twoFaceExcess_le_fourteen_of_typeA_facet`), against `D(P) ≥ 16`
(`CentralAt.sixteen_le_twoFaceExcess_of_ncard_eq_eighteen`). -/
theorem CentralAt.not_combEquiv_typeA_of_ncard_eq_eighteen [FiniteDimensional ℝ E]
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18)
    (F : Face P) (hF : F.rank = 5) :
    ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1) := by
  intro hA
  have h14 := CentralAt.twoFaceExcess_le_fourteen_of_typeA_facet hP hfull hc h5 hnH h243 hv F hF hA
  have h16 := (CentralAt.sixteen_le_twoFaceExcess_of_ncard_eq_eighteen hP hfull hc h5 hnH h243
    hv).2
  linarith

end KalaiD5
