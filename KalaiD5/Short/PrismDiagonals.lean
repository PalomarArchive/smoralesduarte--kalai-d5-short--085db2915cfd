module

public import KalaiD5.Short.PrismRank
public import KalaiD5.Short.PrismTwoFaces
public import KalaiD5.Short.PrismWNotParallel
public import KalaiD5.Rigidity.DehnCount
public import KalaiD5.Counting.FaceDoubleCount

@[expose] public section

/-!
# Quadrilaterals inside and outside `±F` for a tetrahedral-prism facet

Blueprint node `lem:prism-dp-bound`, clauses (a) and (b); manuscript `kalai_d5_reduced.tex`
L238–L241.

Setting (T) is that of `KalaiD5/Short/PrismRank.lean` (`lem:prism-rank`): `E` is a real vector
space with `finrank ℝ E = 5`, `P ⊆ E` is a full-dimensional polytope centred at `0`, not Hanner,
with `s(P) ≤ 243` and eighteen vertices, `F` is a facet whose face lattice is that of `Δ₃ × Δ₁`,
given by the bijections `ρ`, `ω`. Put `a_j = ω (j, 0)`, `b_j = ω (j, 1)`; `c` is a vertex of `P`
with `c, -c ∉ F`, and `φ_j` are the forms of `CentralAt.exists_ridgeForm_of_typeA_facet`.

* `CentralAt.natCard_squares_subset_of_typeA_facet` (a): each of `F` and `-F` contains exactly six
  quadrilateral two-faces of `P` (`natCard_face_ofFace_eq`, `CombEquiv.typeA_faces`; for `-F`,
  `CentralAt.isFaceOf_neg` and `combEquiv_neg`). Only `PolytopeSet P`, `CentralAt 0 P` and the
  combinatorial type of `F` are used.
* `CentralAt.extremePoints_twoFace_of_not_subset_of_typeA_facet` (b): a quadrilateral `C` outside
  `±F` has vertices `{ε a_j, -ε b_j, ε' a_k, -ε' b_k}` with `j ≠ k`, `ε, ε' = ±1`.

Proof of (b): by `CentralAt.twoFace_spec_of_typeA_facet` the vertices are `±a_j, ±b_j, ±a_k, ±b_k`,
and such a point lies in `F` iff its sign is `+` (`CentralAt.inter_neg_eq_empty`). Three vertices
of `C` in `F` or in `-F` would give `C ⊆ F` or `C ⊆ -F` (`Face.coe_subset_of_three_vertices_mem`),
so two signs are `+` and two are `-`. A whole match on the `+` side, `a_j, b_j, -a_k, -b_k ∈ C`, is
excluded in the private lemma `CentralAt.false_of_whole_match_of_typeA_facet`: the vectors
`u = b_j - a_j`, `v = b_k - a_k`, `d = a_j + a_k` lie in the plane `vectorSpan C`, so they are
dependent, `α u + β v + γ d = 0`. A functional `ψ = 1` on `F`
(`CentralAt.exists_dual_eq_one`) gives `2γ = 0`; then `φ_j` gives `α φ_j(u) = 0` and `φ_k` gives
`β φ_k(v) = 0`, and either `u` or `v` lies in `W = ker (φ_1, …, φ_4)`, against
`CentralAt.sub_notMem_ker_pi_of_typeA_facet`. (This is the blueprint's "the two segments are
parallel" step in linear-dependence form.) No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-! ### (a) Six quadrilaterals in each of `F` and `-F` -/

/-- A face `G` of a polytope `P` of the combinatorial type of `Δ₃ × Δ₁` contains exactly six
quadrilateral two-faces of `P` (`natCard_face_ofFace_eq`, `CombEquiv.typeA_faces`). -/
private theorem natCard_squares_subset_of_typeA (hP : PolytopeSet P) (G : Face P)
    (hA : CombEquiv (G : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    Nat.card {C : Face P // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      (C : Set E) ⊆ G} = 6 := by
  have h := natCard_face_ofFace_eq G
    (fun C ↦ C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4)
  simp only [Face.rank_ofFace, Face.coe_ofFace] at h
  rw [← (CombEquiv.typeA_faces (G.isFaceOf.polytopeSet hP) hA).2.2.1.2]
  refine Eq.trans ?_ h.symm
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
    ⟨fun h ↦ ⟨h.2.2, h.1, h.2.1⟩, fun h ↦ ⟨h.2.1, h.2.2, h.1⟩⟩)

/-- **Lemma `lem:prism-dp-bound` (a).** A facet `F` of a centrally symmetric five-polytope `P` of the
combinatorial type of the tetrahedral prism `Δ₃ × Δ₁` contains exactly six quadrilateral two-faces
of `P`, and so does the opposite facet `-F`. The hypotheses `_hfull`, `_h5`, `_hF` of the setting
are not needed for this count. -/
theorem CentralAt.natCard_squares_subset_of_typeA_facet (hP : PolytopeSet P) (_hfull : FullDim P)
    (hc : CentralAt 0 P) (_h5 : finrank ℝ E = 5) (F : Face P) (_hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    Nat.card {C : Face P // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      (C : Set E) ⊆ F} = 6 ∧
    Nat.card {C : Face P // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      (C : Set E) ⊆ -(F : Set E)} = 6 := by
  refine ⟨natCard_squares_subset_of_typeA hP F hA, ?_⟩
  exact natCard_squares_subset_of_typeA hP ⟨-(F : Set E), hc.isFaceOf_neg F.isFaceOf⟩
    (combEquiv_neg hA)

/-! ### (b) Quadrilaterals outside `±F` -/

/-- Four points spanning a set with at least four elements are pairwise distinct. -/
private theorem pairwise_ne_of_four_le_ncard {α : Type*} {x y z w : α}
    (h : 4 ≤ ({x, y, z, w} : Set α).ncard) :
    x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w := by
  have e1 := Set.ncard_insert_le x ({y, z, w} : Set α)
  have e2 := Set.ncard_insert_le y ({z, w} : Set α)
  have e3 := Set.ncard_insert_le z ({w} : Set α)
  have e0 := Set.ncard_singleton w
  refine ⟨fun hxy ↦ ?_, fun hxz ↦ ?_, fun hxw ↦ ?_, fun hyz ↦ ?_, fun hyw ↦ ?_, fun hzw ↦ ?_⟩
  · have := Set.ncard_insert_of_mem (a := x) (s := ({y, z, w} : Set α)) (by simp [hxy])
    omega
  · have := Set.ncard_insert_of_mem (a := x) (s := ({y, z, w} : Set α)) (by simp [hxz])
    omega
  · have := Set.ncard_insert_of_mem (a := x) (s := ({y, z, w} : Set α)) (by simp [hxw])
    omega
  · have := Set.ncard_insert_of_mem (a := y) (s := ({z, w} : Set α)) (by simp [hyz])
    omega
  · have := Set.ncard_insert_of_mem (a := y) (s := ({z, w} : Set α)) (by simp [hyw])
    omega
  · have := Set.ncard_insert_of_mem (a := z) (s := ({w} : Set α)) (by simp [hzw])
    omega

/-- **The whole-match case of `lem:prism-dp-bound` (b).** Under (T), no two-face `C` of `P` contains
a whole match `a_j, b_j` together with the opposite match `-a_k, -b_k`, `j ≠ k`. The vectors
`u = b_j - a_j`, `v = b_k - a_k`, `d = a_j + a_k` lie in the plane `vectorSpan C`, hence satisfy
`α u + β v + γ d = 0` with `(α, β, γ) ≠ 0`; a functional `ψ = 1` on `F` gives `γ = 0`, and then
`φ_j`, `φ_k` put `u` or `v` in `W = ker (φ_1, …, φ_4)`, against
`CentralAt.sub_notMem_ker_pi_of_typeA_facet`. -/
private theorem CentralAt.false_of_whole_match_of_typeA_facet [FiniteDimensional ℝ E]
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18)
    {F : Face P} (hF : F.rank = 5) (ρ : Fin 4 ⊕ Fin 2 ≃ {G : Face (F : Set E) // G.rank = 3 + 1})
    (ω : Fin 4 × Fin 2 ≃ extremePoints ℝ (F : Set E))
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j)
    (φ : Fin 4 → Module.Dual ℝ E)
    (hφ : ∀ j, (∀ i, i ≠ j → ∀ s, φ j (ω (i, s)) = 0) ∧ 0 < φ j (ω (j, 0)) ∧
      0 < φ j (ω (j, 1)))
    (C : Face P) (hC : C.rank = 3) {j k : Fin 4} (hjk : j ≠ k)
    (haj : (ω (j, 0) : E) ∈ (C : Set E)) (hbj : (ω (j, 1) : E) ∈ (C : Set E))
    (hak : -(ω (k, 0) : E) ∈ (C : Set E)) (hbk : -(ω (k, 1) : E) ∈ (C : Set E)) : False := by
  classical
  -- the functional `ψ = 1` on `F`
  have hFP : (F : Set E) ≠ P := by
    intro h
    have hrk : F.rank = (⟨P, IsFaceOf.self hP.convex⟩ : Face P).rank := by
      rcases F with ⟨c, hcF⟩
      change c = P at h
      subst h
      rfl
    rw [hrk, Face.rank_mk_self hP hfull.nonempty, hfull.finrank_vectorSpan_eq_five h5] at hF
    omega
  have hFne : (F : Set E).Nonempty := F.nonempty_of_rank_eq_add_one (k := 4) (by omega)
  obtain ⟨ψ, -, hψ⟩ := CentralAt.exists_dual_eq_one hP hfull hc F.isFaceOf hFne hFP
  have hψF : ∀ p, ψ (ω p) = 1 := fun p ↦
    (hψ ▸ (ω p).2.1 : (ω p : E) ∈ {x ∈ P | ψ x = 1}).2
  -- three vectors in the plane `vectorSpan C`
  have hS : finrank ℝ (vectorSpan ℝ (C : Set E)) = 2 :=
    C.finrank_vectorSpan_of_rank_eq_add_one (k := 2) hC
  have hu : (ω (j, 1) : E) - ω (j, 0) ∈ vectorSpan ℝ (C : Set E) := vsub_mem_vectorSpan ℝ hbj haj
  have hv' : (ω (k, 1) : E) - ω (k, 0) ∈ vectorSpan ℝ (C : Set E) := by
    have := vsub_mem_vectorSpan ℝ hak hbk
    rwa [vsub_eq_sub, neg_sub_neg] at this
  have hd : (ω (j, 0) : E) + ω (k, 0) ∈ vectorSpan ℝ (C : Set E) := by
    have := vsub_mem_vectorSpan ℝ haj hak
    rwa [vsub_eq_sub, sub_neg_eq_add] at this
  set u : E := (ω (j, 1) : E) - ω (j, 0) with hu_def
  set v : E := (ω (k, 1) : E) - ω (k, 0) with hv_def
  set d : E := (ω (j, 0) : E) + ω (k, 0) with hd_def
  have hdep : ¬ LinearIndependent ℝ ![u, v, d] := by
    intro hli
    have h1 := finrank_span_eq_card hli
    have hle : Submodule.span ℝ (Set.range ![u, v, d]) ≤ vectorSpan ℝ (C : Set E) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      exacts [hu, hv', hd]
    have h2 := Submodule.finrank_mono hle
    simp only [Fintype.card_fin] at h1
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg
  -- the scalar equations
  have hkj : k ≠ j := hjk.symm
  have eψ := congrArg ψ hg
  have ej := congrArg (φ j) hg
  have ek := congrArg (φ k) hg
  simp only [hu_def, hv_def, hd_def, map_add, map_sub, map_smul, map_zero, smul_eq_mul,
    hψF] at eψ ej ek
  rw [(hφ j).1 k hkj 0, (hφ j).1 k hkj 1] at ej
  rw [(hφ k).1 j hjk 0, (hφ k).1 j hjk 1] at ek
  have hγ : g 2 = 0 := by linarith
  rw [hγ] at ej ek
  have hW : ∀ l : Fin 4, φ l ((ω (l, 1) : E) - ω (l, 0)) = 0 →
      (ω (l, 1) : E) - ω (l, 0) ∈ LinearMap.ker (LinearMap.pi φ) := by
    intro l hl
    rw [LinearMap.mem_ker]
    funext m
    rw [LinearMap.pi_apply, Pi.zero_apply]
    by_cases hml : m = l
    · subst hml
      exact hl
    · rw [map_sub, (hφ m).1 l (Ne.symm hml) 1, (hφ m).1 l (Ne.symm hml) 0, sub_self]
  by_cases hα : g 0 = 0
  · have hβ : g 1 ≠ 0 := by
      fin_cases i
      · exact absurd hα hi
      · exact hi
      · exact absurd hγ hi
    refine CentralAt.sub_notMem_ker_pi_of_typeA_facet hP hfull hc h5 hnH h243 hv hF ρ ω hρω φ hφ k
      (hW k ?_)
    rw [map_sub]
    rw [hα] at ek
    have : g 1 * (φ k (ω (k, 1)) - φ k (ω (k, 0))) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hβ
  · refine CentralAt.sub_notMem_ker_pi_of_typeA_facet hP hfull hc h5 hnH h243 hv hF ρ ω hρω φ hφ j
      (hW j ?_)
    rw [map_sub]
    have : g 0 * (φ j (ω (j, 1)) - φ j (ω (j, 0))) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hα

/-- **Lemma `lem:prism-dp-bound` (b).** Under (T), with a vertex `c` of `P` such that `c, -c ∉ F`
and the forms `φ_j` of `CentralAt.exists_ridgeForm_of_typeA_facet`: a two-face `C` with at least
four vertices that lies neither in `F` nor in `-F` has exactly two vertices in each of `F`, `-F`,
and both its matches switch signs: its vertices are `ε a_j, -ε b_j, ε' a_k, -ε' b_k` for some
`j ≠ k` and `ε, ε' ∈ {1, -1}`. -/
theorem CentralAt.extremePoints_twoFace_of_not_subset_of_typeA_facet [FiniteDimensional ℝ E]
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18)
    {F : Face P} (hF : F.rank = 5) (ρ : Fin 4 ⊕ Fin 2 ≃ {G : Face (F : Set E) // G.rank = 3 + 1})
    (ω : Fin 4 × Fin 2 ≃ extremePoints ℝ (F : Set E))
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j)
    {c : E} (hcP : c ∈ extremePoints ℝ P) (hcF : c ∉ (F : Set E)) (hcF' : -c ∉ (F : Set E))
    (φ : Fin 4 → Module.Dual ℝ E)
    (hφ : ∀ j, (∀ i, i ≠ j → ∀ s, φ j (ω (i, s)) = 0) ∧ 0 < φ j (ω (j, 0)) ∧
      0 < φ j (ω (j, 1)) ∧ φ j c ≠ 0)
    (C : Face P) (hC : C.rank = 3) (h4 : 4 ≤ (extremePoints ℝ (C : Set E)).ncard)
    (hCF : ¬ (C : Set E) ⊆ F) (hCF' : ¬ (C : Set E) ⊆ -(F : Set E)) :
    ∃ j k : Fin 4, j ≠ k ∧ ∃ ε ε' : ℝ, (ε = 1 ∨ ε = -1) ∧ (ε' = 1 ∨ ε' = -1) ∧
      extremePoints ℝ (C : Set E) = {ε • (ω (j, 0) : E), (-ε) • (ω (j, 1) : E),
        ε' • (ω (k, 0) : E), (-ε') • (ω (k, 1) : E)} := by
  classical
  obtain ⟨-, -, j, k, hjk, x, y, x', y', hx, hy, hx', hy', hext⟩ :=
    CentralAt.twoFace_spec_of_typeA_facet hP hfull hc h5 hnH h243 hv hF ρ ω hρω hcP hcF hcF' φ hφ
      C hC h4
  have hφ' : ∀ j, (∀ i, i ≠ j → ∀ s, φ j (ω (i, s)) = 0) ∧ 0 < φ j (ω (j, 0)) ∧
      0 < φ j (ω (j, 1)) := fun j ↦ ⟨(hφ j).1, (hφ j).2.1, (hφ j).2.2.1⟩
  -- signs: `±ω p ∈ F` iff the sign is `+`
  have hFP : (F : Set E) ≠ P := fun h ↦ hCF (by rw [h]; exact C.isFaceOf.isExtreme.subset)
  have hdisj : (F : Set E) ∩ -(F : Set E) = ∅ := hc.inter_neg_eq_empty F.isFaceOf hFP
  have hmemF : ∀ p, (ω p : E) ∈ (F : Set E) := fun p ↦ (ω p).2.1
  have hnegF : ∀ p, -(ω p : E) ∉ (F : Set E) := fun p h ↦ by
    have : (ω p : E) ∈ (F : Set E) ∩ -(F : Set E) := ⟨hmemF p, by rwa [Set.mem_neg]⟩
    rw [hdisj] at this
    exact this
  -- the four vertices of `C`
  have hVP : ∀ z ∈ extremePoints ℝ (C : Set E), z ∈ extremePoints ℝ P := fun z hz ↦
    (C.isFaceOf.extremePoints_eq.subset hz).2
  have hxe : x ∈ extremePoints ℝ (C : Set E) := by rw [hext]; simp
  have hye : y ∈ extremePoints ℝ (C : Set E) := by rw [hext]; simp
  have hx'e : x' ∈ extremePoints ℝ (C : Set E) := by rw [hext]; simp
  have hy'e : y' ∈ extremePoints ℝ (C : Set E) := by rw [hext]; simp
  have hxC : x ∈ (C : Set E) := hxe.1
  have hyC : y ∈ (C : Set E) := hye.1
  have hx'C : x' ∈ (C : Set E) := hx'e.1
  have hy'C : y' ∈ (C : Set E) := hy'e.1
  obtain ⟨hxy, hxx', hxy', hyx', hyy', hx'y'⟩ := pairwise_ne_of_four_le_ncard (hext ▸ h4)
  -- no three vertices of `C` lie in `F` or in `-F`
  have hthree : ∀ K : Set E, IsFaceOf K P → ¬ (C : Set E) ⊆ K → ∀ p q r : E,
      p ∈ extremePoints ℝ (C : Set E) → q ∈ extremePoints ℝ (C : Set E) →
      r ∈ extremePoints ℝ (C : Set E) → p ≠ q → p ≠ r → q ≠ r → ¬ (p ∈ K ∧ q ∈ K ∧ r ∈ K) :=
    fun K hK hCK p q r hp hq hr hpq hpr hqr h ↦ hCK
      (Face.coe_subset_of_three_vertices_mem hP C hC (hVP p hp) (hVP q hq) (hVP r hr) hpq hpr hqr
        hp.1 hq.1 hr.1 hK h.1 h.2.1 h.2.2)
  have hF' : IsFaceOf (F : Set E) P := F.isFaceOf
  have hG : IsFaceOf (-(F : Set E)) P := hc.isFaceOf_neg F.isFaceOf
  have n1 := hthree _ hF' hCF x y x' hxe hye hx'e hxy hxx' hyx'
  have n2 := hthree _ hF' hCF x y y' hxe hye hy'e hxy hxy' hyy'
  have n3 := hthree _ hF' hCF x x' y' hxe hx'e hy'e hxx' hxy' hx'y'
  have n4 := hthree _ hF' hCF y x' y' hye hx'e hy'e hyx' hyy' hx'y'
  have n5 := hthree _ hG hCF' x y x' hxe hye hx'e hxy hxx' hyx'
  have n6 := hthree _ hG hCF' x y y' hxe hye hy'e hxy hxy' hyy'
  have n7 := hthree _ hG hCF' x x' y' hxe hx'e hy'e hxx' hxy' hx'y'
  have n8 := hthree _ hG hCF' y x' y' hye hx'e hy'e hyx' hyy' hx'y'
  have hwm := fun {j k : Fin 4} (hjk : j ≠ k) ↦
    CentralAt.false_of_whole_match_of_typeA_facet hP hfull hc h5 hnH h243 hv hF ρ ω hρω φ hφ' C hC
      hjk
  -- the sixteen sign patterns
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hx' with rfl | rfl <;>
    rcases hy' with rfl | rfl <;>
    simp only [Set.mem_neg, neg_neg, hmemF, hnegF, and_true, not_true_eq_false,
      and_false, not_false_eq_true] at n1 n2 n3 n4 n5 n6 n7 n8 <;>
    first
    | exact (hwm hjk hxC hyC hx'C hy'C).elim
    | exact (hwm hjk.symm hx'C hy'C hxC hyC).elim
    | (refine ⟨j, k, hjk, 1, 1, Or.inl rfl, Or.inl rfl, ?_⟩
       rw [hext]; simp only [one_smul, neg_smul]; done)
    | (refine ⟨j, k, hjk, 1, -1, Or.inl rfl, Or.inr rfl, ?_⟩
       rw [hext]; simp only [one_smul, neg_smul, neg_neg]; done)
    | (refine ⟨j, k, hjk, -1, 1, Or.inr rfl, Or.inl rfl, ?_⟩
       rw [hext]; simp only [one_smul, neg_smul, neg_neg]; done)
    | (refine ⟨j, k, hjk, -1, -1, Or.inr rfl, Or.inr rfl, ?_⟩
       rw [hext]; simp only [one_smul, neg_smul, neg_neg])

end KalaiD5
