module

public import KalaiD5.Geometry.RelInterior

@[expose] public section

/-!
# A linear map whose fibre over `0` meets the relative interior of a quadrilateral

Blueprint node `lem:prism-dp-bound`, clause (c); manuscript `kalai_d5_reduced.tex` L241–L243.

Let `C` be a polytope in a real vector space `E` whose direction `vectorSpan ℝ C` has dimension `2`
and whose vertices are four points `p₁, p₂, p₃, p₄`. Let `Φ : E →ₗ[ℝ] (Fin 4 → ℝ)` and `j ≠ k` be
such that `Φ` maps `p₁, p₂` to a positive and a negative multiple of the coordinate vector `e_j`
and `p₃, p₄` to a positive and a negative multiple of `e_k`. No central symmetry and no dimension
five is used.

* `exists_mem_ker_core_of_cross_quadrilateral`: some `x ∈ C` has `Φ x = 0` and is a core point of `C`
  relative to its direction: for every `h` in the direction of `C` some `x + t • h`, `t > 0`, lies
  in `C`. By `PolytopeSet.setOf_add_smul_sub_mem_eq_iff_core` this is the relative-interior
  condition of `lem:relint-points`.

Proof: the vectors `u₁ = p₁ - p₂` and `u₂ = p₃ - p₄` have independent images
`(α + β) e_j`, `(α' + β') e_k`, so they span the plane `vectorSpan ℝ C` and `Φ` is injective on it.
Hence the two points `x = (β p₁ + α p₂) / (α + β)` and `x' = (β' p₃ + α' p₄) / (α' + β')` of `C`
over `0` coincide, and for `h = a u₁ + b u₂` and small `t > 0` the point `x + t h` is an explicit
convex combination of `p₁, …, p₄` (weights `(c₁ / 2) + t a`, `(c₂ / 2) - t a`, `(c₃ / 2) + t b`,
`(c₄ / 2) - t b`, with `c₁ + c₂ = c₃ + c₄ = 1`). No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Lemma `lem:prism-dp-bound` (c), generic part.** Let `C` be a polytope with plane direction
and four vertices `p₁, p₂, p₃, p₄` such that `Φ` sends `p₁, p₂` to a positive and a negative
multiple of `e_j` and `p₃, p₄` to a positive and a negative multiple of `e_k`, `j ≠ k`. Then some
point of `C` over `0` is a core point of `C` relative to its direction (the relative-interior
condition of `lem:relint-points`). -/
theorem exists_mem_ker_core_of_cross_quadrilateral {C : Set E} (hC : PolytopeSet C)
    (h2 : finrank ℝ (vectorSpan ℝ C) = 2) (Φ : E →ₗ[ℝ] (Fin 4 → ℝ)) {j k : Fin 4} (hjk : j ≠ k)
    {p₁ p₂ p₃ p₄ : E} (hext : extremePoints ℝ C = {p₁, p₂, p₃, p₄}) {α β α' β' : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hα' : 0 < α') (hβ' : 0 < β')
    (h₁ : Φ p₁ = α • Pi.single j 1) (h₂ : Φ p₂ = (-β) • Pi.single j 1)
    (h₃ : Φ p₃ = α' • Pi.single k 1) (h₄ : Φ p₄ = (-β') • Pi.single k 1) :
    ∃ x ∈ C, Φ x = 0 ∧ ∀ h ∈ vectorSpan ℝ C, ∃ t : ℝ, 0 < t ∧ x + t • h ∈ C := by
  have hmem : ∀ p ∈ ({p₁, p₂, p₃, p₄} : Set E), p ∈ C := fun p hp ↦
    extremePoints_subset (hext ▸ hp)
  have m₁ : p₁ ∈ C := hmem _ (by simp)
  have m₂ : p₂ ∈ C := hmem _ (by simp)
  have m₃ : p₃ ∈ C := hmem _ (by simp)
  have m₄ : p₄ ∈ C := hmem _ (by simp)
  set u₁ : E := p₁ - p₂ with hu₁
  set u₂ : E := p₃ - p₄ with hu₂
  have hu₁V : u₁ ∈ vectorSpan ℝ C := vsub_mem_vectorSpan ℝ m₁ m₂
  have hu₂V : u₂ ∈ vectorSpan ℝ C := vsub_mem_vectorSpan ℝ m₃ m₄
  have hΦu₁ : Φ u₁ = (α + β) • Pi.single j (1 : ℝ) := by
    rw [hu₁, map_sub, h₁, h₂, ← sub_smul]; ring_nf
  have hΦu₂ : Φ u₂ = (α' + β') • Pi.single k (1 : ℝ) := by
    rw [hu₂, map_sub, h₃, h₄, ← sub_smul]; ring_nf
  -- evaluating `Φ (a • u₁ + b • u₂)` on the coordinates `j` and `k`
  have hev : ∀ a b : ℝ, Φ (a • u₁ + b • u₂) j = a * (α + β) ∧ Φ (a • u₁ + b • u₂) k =
      b * (α' + β') := fun a b ↦ by
    rw [map_add, map_smul, map_smul, hΦu₁, hΦu₂]
    simp [hjk, hjk.symm]
  have hzero : ∀ a b : ℝ, Φ (a • u₁ + b • u₂) = 0 → a = 0 ∧ b = 0 := fun a b h ↦ by
    obtain ⟨e1, e2⟩ := hev a b
    rw [h] at e1 e2
    simp only [Pi.zero_apply] at e1 e2
    refine ⟨?_, ?_⟩
    · have := (mul_eq_zero.1 e1.symm).resolve_right (by positivity); exact this
    · have := (mul_eq_zero.1 e2.symm).resolve_right (by positivity); exact this
  -- `u₁, u₂` span the plane `vectorSpan ℝ C`
  have hli : LinearIndependent ℝ ![u₁, u₂] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    exact hzero a b (by rw [h, map_zero])
  have : Module.Finite ℝ (vectorSpan ℝ C) :=
    Module.finite_of_finrank_pos (by rw [h2]; norm_num)
  have hspan : Submodule.span ℝ {u₁, u₂} = vectorSpan ℝ C := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact hu₁V
      · exact hu₂V
    · have hr : Set.range ![u₁, u₂] = {u₁, u₂} := by
        ext y; simp [or_comm]
      have := finrank_span_eq_card hli
      rw [hr, Fintype.card_fin] at this
      rw [h2, this]
  have hdir : ∀ h ∈ vectorSpan ℝ C, ∃ a b : ℝ, a • u₁ + b • u₂ = h := fun h hh ↦
    Submodule.mem_span_pair.1 (hspan ▸ hh)
  have hinj : ∀ v ∈ vectorSpan ℝ C, Φ v = 0 → v = 0 := fun v hv h0 ↦ by
    obtain ⟨a, b, rfl⟩ := hdir v hv
    obtain ⟨rfl, rfl⟩ := hzero a b h0
    simp
  -- the two points of `C` over `0`
  set c₁ : ℝ := β / (α + β) with hc₁
  set c₂ : ℝ := α / (α + β) with hc₂
  set c₃ : ℝ := β' / (α' + β') with hc₃
  set c₄ : ℝ := α' / (α' + β') with hc₄
  have hc₁p : 0 < c₁ := by positivity
  have hc₂p : 0 < c₂ := by positivity
  have hc₃p : 0 < c₃ := by positivity
  have hc₄p : 0 < c₄ := by positivity
  have hc12 : c₁ + c₂ = 1 := by rw [hc₁, hc₂, ← add_div, add_comm]; exact div_self (by positivity)
  have hc34 : c₃ + c₄ = 1 := by rw [hc₃, hc₄, ← add_div, add_comm]; exact div_self (by positivity)
  set x : E := c₁ • p₁ + c₂ • p₂ with hx
  set x' : E := c₃ • p₃ + c₄ • p₄ with hx'
  have hΦx : Φ x = 0 := by
    rw [hx, map_add, map_smul, map_smul, h₁, h₂, smul_smul, smul_smul, ← add_smul]
    have : c₁ * α + c₂ * -β = 0 := by
      rw [hc₁, hc₂]; field_simp; ring
    rw [this, zero_smul]
  have hΦx' : Φ x' = 0 := by
    rw [hx', map_add, map_smul, map_smul, h₃, h₄, smul_smul, smul_smul, ← add_smul]
    have : c₃ * α' + c₄ * -β' = 0 := by
      rw [hc₃, hc₄]; field_simp; ring
    rw [this, zero_smul]
  have hxx' : x = x' := by
    have hV : x - x' ∈ vectorSpan ℝ C := by
      have e1 : x - p₂ = c₁ • u₁ := by
        rw [hx, hu₁, smul_sub]
        have : c₂ = 1 - c₁ := by linarith
        rw [this]; module
      have e2 : x' - p₄ = c₃ • u₂ := by
        rw [hx', hu₂, smul_sub]
        have : c₄ = 1 - c₃ := by linarith
        rw [this]; module
      have : x - x' = c₁ • u₁ + (p₂ - p₄) - c₃ • u₂ := by
        rw [← e1, ← e2]; abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hu₁V)
        (vsub_mem_vectorSpan ℝ m₂ m₄)) (Submodule.smul_mem _ _ hu₂V)
    exact sub_eq_zero.1 (hinj _ hV (by rw [map_sub, hΦx, hΦx', sub_zero]))
  have hxC : x ∈ C := hC.convex m₁ m₂ hc₁p.le hc₂p.le hc12
  refine ⟨x, hxC, hΦx, fun h hh ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := hdir h hh
  set μ : ℝ := min (min c₁ c₂) (min c₃ c₄) with hμ
  have hμp : 0 < μ := lt_min (lt_min hc₁p hc₂p) (lt_min hc₃p hc₄p)
  have hμ1 : μ ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hμ2 : μ ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hμ3 : μ ≤ c₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hμ4 : μ ≤ c₄ := (min_le_right _ _).trans (min_le_right _ _)
  set t : ℝ := μ / (2 * (|a| + |b| + 1)) with ht
  have hD : 0 < 2 * (|a| + |b| + 1) := by positivity
  have htp : 0 < t := div_pos hμp hD
  have hta : t * |a| ≤ μ / 2 := by
    rw [ht, div_mul_eq_mul_div, div_le_div_iff₀ hD (by norm_num)]
    nlinarith [abs_nonneg a, abs_nonneg b, hμp]
  have htb : t * |b| ≤ μ / 2 := by
    rw [ht, div_mul_eq_mul_div, div_le_div_iff₀ hD (by norm_num)]
    nlinarith [abs_nonneg a, abs_nonneg b, hμp]
  have hta' := abs_le.1 (show |t * a| ≤ μ / 2 by rw [abs_mul, abs_of_pos htp]; exact hta)
  have htb' := abs_le.1 (show |t * b| ≤ μ / 2 by rw [abs_mul, abs_of_pos htp]; exact htb)
  refine ⟨t, htp, ?_⟩
  have key : x + t • (a • u₁ + b • u₂) =
      ∑ i : Fin 4, ![c₁ / 2 + t * a, c₂ / 2 - t * a, c₃ / 2 + t * b, c₄ / 2 - t * b] i •
        ![p₁, p₂, p₃, p₄] i := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    have : x = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x' := by rw [← hxx', ← add_smul]; norm_num
    rw [this, hx, hx', hu₁, hu₂]
    module
  rw [key]
  refine hC.convex.sum_mem (fun i _ ↦ ?_) ?_ (fun i _ ↦ ?_)
  · fin_cases i <;> simp <;> linarith
  · rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    linarith
  · fin_cases i <;> simpa

end KalaiD5
