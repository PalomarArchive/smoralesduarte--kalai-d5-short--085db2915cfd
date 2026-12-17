module

public import KalaiD5.Short.CrossQuadrilateral
public import KalaiD5.Short.PrismDiagonals

@[expose] public section

/-!
# The kernel line `W` meets the relative interior of a quadrilateral outside `±F`

Blueprint node `lem:prism-dp-bound`, clause (c); manuscript `kalai_d5_reduced.tex` L241–L243.

Setting (T) is that of `KalaiD5/Short/PrismWNotParallel.lean`: `E` is a real vector space with
`finrank ℝ E = 5`, `P ⊆ E` is a full-dimensional polytope centred at `0`, not Hanner, with
`s(P) ≤ 243` and eighteen vertices, `F` is a facet whose face lattice is that of `Δ₃ × Δ₁`, given
by the bijections `ρ`, `ω`, and `φ_j` are forms as in `CentralAt.exists_ridgeForm_of_typeA_facet`.
Put `a_j = ω (j, 0)`, `b_j = ω (j, 1)`, `Φ = LinearMap.pi φ` and `W = ker Φ`.

* `CentralAt.exists_mem_ker_pi_core_of_typeA_facet`: if `C` is a quadrilateral two-face of `P` (a
  face of rank `3`) with vertices `ε a_j, -ε b_j, ε' a_k, -ε' b_k`, `j ≠ k`, `ε, ε' ∈ {1, -1}` (the
  conclusion of `CentralAt.extremePoints_twoFace_of_not_subset_of_typeA_facet` in
  `KalaiD5/Short/PrismDiagonals.lean`), then `W` contains a core point of `C` relative to its
  direction, i.e. a point of the relative interior of `C`
  (`PolytopeSet.setOf_add_smul_sub_mem_eq_iff_core`).

Proof: apply `exists_mem_ker_core_of_cross_quadrilateral` (the generic part, in
`KalaiD5/Short/CrossQuadrilateral.lean`) to `Φ`. The polytope and plane hypotheses are
`IsFaceOf.polytopeSet` and `Face.finrank_vectorSpan_of_rank_eq_add_one`; the images of the four
vertices are `±φ_j(a_j) e_j`, `∓φ_j(b_j) e_j`, `±φ_k(a_k) e_k`, `∓φ_k(b_k) e_k` by the vanishing
clause of `hφ`, with the positive multiple listed first after a case split on `ε, ε'`.
No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

variable [FiniteDimensional ℝ E] (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
  (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
  (hv : (extremePoints ℝ P).ncard = 18) {F : Face P} (hF : F.rank = 5)
  {ρ : Fin 4 ⊕ Fin 2 ≃ {G : Face (F : Set E) // G.rank = 3 + 1}}
  {ω : Fin 4 × Fin 2 ≃ extremePoints ℝ (F : Set E)}
  (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
    k = Sum.inl i ∨ k = Sum.inr j)
  {φ : Fin 4 → Module.Dual ℝ E}
  (hφ : ∀ j, (∀ i, i ≠ j → ∀ s, φ j (ω (i, s)) = 0) ∧ 0 < φ j (ω (j, 0)) ∧
    0 < φ j (ω (j, 1)))

-- as in `CentralAt.sub_notMem_ker_pi_of_typeA_facet`, the bijections and forms are explicit
variable (ρ ω φ)

-- Setting (T) is kept in full so that the statement matches that of its sibling lemmas; the proof
-- itself uses only `hP` and `hφ`.
set_option linter.unusedSectionVars false in
include hP hfull hc h5 hnH h243 hv hF hρω hφ in
/-- **Lemma `lem:prism-dp-bound` (c).** Under (T), for a quadrilateral two-face `C` of `P` with
vertices `ε a_j, -ε b_j, ε' a_k, -ε' b_k`, `j ≠ k`, the line `W = ker (φ_1, …, φ_4)` contains a point
of `C` which is a core point of `C` relative to its direction, i.e. a point of the relative
interior of `C` (`lem:relint-points`). -/
theorem CentralAt.exists_mem_ker_pi_core_of_typeA_facet
    {C : Face P} (hC : C.rank = 3) {j k : Fin 4} (hjk : j ≠ k) {ε ε' : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1)
    (hext : extremePoints ℝ (C : Set E) = {ε • (ω (j, 0) : E), (-ε) • (ω (j, 1) : E),
      ε' • (ω (k, 0) : E), (-ε') • (ω (k, 1) : E)}) :
    ∃ x ∈ (C : Set E), x ∈ LinearMap.ker (LinearMap.pi φ) ∧
      ∀ h ∈ vectorSpan ℝ (C : Set E), ∃ t : ℝ, 0 < t ∧ x + t • h ∈ (C : Set E) := by
  have hΦ : ∀ (i : Fin 4) (s : Fin 2), LinearMap.pi φ (ω (i, s) : E) =
      φ i (ω (i, s)) • Pi.single i (1 : ℝ) := fun i s ↦ by
    funext l
    by_cases hl : l = i
    · subst hl; simp
    · simp [hl, (hφ l).1 i (Ne.symm hl) s]
  have h2 : finrank ℝ (vectorSpan ℝ (C : Set E)) = 2 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one C (k := 2) (by omega)
  have hCp : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hP
  have haj := (hφ j).2.1
  have hbj := (hφ j).2.2
  have hak := (hφ k).2.1
  have hbk := (hφ k).2.2
  have hk0 : ∀ (c : ℝ) (i : Fin 4) (s : Fin 2), LinearMap.pi φ (c • (ω (i, s) : E)) =
      (c * φ i (ω (i, s))) • Pi.single i (1 : ℝ) := fun c i s ↦ by
    rw [map_smul, hΦ, smul_smul]
  obtain ⟨x, hxC, hx0, hx⟩ : ∃ x ∈ (C : Set E), LinearMap.pi φ x = 0 ∧
      ∀ h ∈ vectorSpan ℝ (C : Set E), ∃ t : ℝ, 0 < t ∧ x + t • h ∈ (C : Set E) := by
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
    · refine exists_mem_ker_core_of_cross_quadrilateral hCp h2 (LinearMap.pi φ) hjk
        (p₁ := (1 : ℝ) • (ω (j, 0) : E)) (p₂ := (-1 : ℝ) • (ω (j, 1) : E))
        (p₃ := (1 : ℝ) • (ω (k, 0) : E)) (p₄ := (-1 : ℝ) • (ω (k, 1) : E))
        hext haj hbj hak hbk (by rw [hk0]; simp) (by rw [hk0]; simp) (by rw [hk0]; simp)
        (by rw [hk0]; simp)
    · refine exists_mem_ker_core_of_cross_quadrilateral hCp h2 (LinearMap.pi φ) hjk
        (p₁ := (1 : ℝ) • (ω (j, 0) : E)) (p₂ := (-1 : ℝ) • (ω (j, 1) : E))
        (p₃ := (-(-1) : ℝ) • (ω (k, 1) : E)) (p₄ := (-1 : ℝ) • (ω (k, 0) : E))
        (by rw [hext]; ext; simp; tauto) haj hbj hbk hak (by rw [hk0]; simp) (by rw [hk0]; simp)
        (by rw [hk0]; simp) (by rw [hk0]; simp)
    · refine exists_mem_ker_core_of_cross_quadrilateral hCp h2 (LinearMap.pi φ) hjk
        (p₁ := (-(-1) : ℝ) • (ω (j, 1) : E)) (p₂ := (-1 : ℝ) • (ω (j, 0) : E))
        (p₃ := (1 : ℝ) • (ω (k, 0) : E)) (p₄ := (-1 : ℝ) • (ω (k, 1) : E))
        (by rw [hext]; ext; simp; tauto) hbj haj hak hbk (by rw [hk0]; simp) (by rw [hk0]; simp)
        (by rw [hk0]; simp) (by rw [hk0]; simp)
    · refine exists_mem_ker_core_of_cross_quadrilateral hCp h2 (LinearMap.pi φ) hjk
        (p₁ := (-(-1) : ℝ) • (ω (j, 1) : E)) (p₂ := (-1 : ℝ) • (ω (j, 0) : E))
        (p₃ := (-(-1) : ℝ) • (ω (k, 1) : E)) (p₄ := (-1 : ℝ) • (ω (k, 0) : E))
        (by rw [hext]; ext; simp; tauto) hbj haj hbk hak (by rw [hk0]; simp) (by rw [hk0]; simp)
        (by rw [hk0]; simp) (by rw [hk0]; simp)
  exact ⟨x, hxC, LinearMap.mem_ker.2 hx0, hx⟩

end KalaiD5
