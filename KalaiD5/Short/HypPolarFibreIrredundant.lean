module

public import KalaiD5.Short.HypPolarFibreBase

@[expose] public section

/-!
# Irredundancy of the slab, and `X` is a centred polytope, in case (iii)

Blueprint node `lem:hyp-polar-fibre`, clause (e) and the polytope facts about `X` used by
`lem:hyp-roofs` (chapter `hyperplane.tex`, proof of (e)); manuscript `kalai_d5_reduced.tex`
L155–L157 ("`|z| ≤ 1` and `|L(h) + tz| ≤ 1` with `L` linear and `0 < t ≤ 1`").

Setting: `E` a real vector space with `finrank ℝ E = 5`, `P ⊆ E` a full-dimensional polytope centred
at `0`, `H` a linear hyperplane (`IsCoatom H`) with at most four vertices of `P` outside `H` whose
remaining vertices span `H`; `ζ` with `ker ζ = H`, vertices `p`, `p'` with `ζ p = 1`, `ζ p' = t`,
`0 < t ≤ 1`, and `a = p' - t • p ≠ 0` (the output of `CentralAt.exists_polarFibre_coords`). Written
inline: `QH = (↑)⁻¹' convexHull ℝ (extremePoints ℝ P ∩ H) ⊆ H`.

Main results:
* `CentralAt.exists_mem_polar_one_sub_lt_apply` (clause (e)): some `h ∈ QH°` has `|h a| ≤ 1 + t` and
  `h a > 1 - t`, i.e. `max_K L > 1 - t` for `K = QH° ∩ {|L| ≤ 1 + t}`;
* `CentralAt.polytopeSet_polarFibre`: `X = {(h, z) | h ∈ QH°, |z| ≤ 1, |h a + t z| ≤ 1}` is a
  polytope centred at `0` (it is the image of `P°` under the isomorphism of
  `CentralAt.image_polar_eq_polarFibre`).
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {H : Submodule ℝ E}

namespace CentralAt

/-- **Lemma `lem:hyp-polar-fibre` (e), irredundancy.** In the setting of case (iii), some
`h ∈ QH°` has `|h a| ≤ 1 + t` and `1 - t < h a`; that is, `max_K L > 1 - t` for
`K = QH° ∩ {|L| ≤ 1 + t}`.

For `t < 1`: if `a ∈ (1 - t) QH`, then `p' = (1 - t) q + t p` with `q ∈ QH ⊆ P` and `q ≠ p`,
contradicting that `p'` is an extreme point. Otherwise `a / (1 - t) ∉ QH`, and the bipolar theorem in
`H` gives `h ∈ QH°` with `h a > 1 - t`, which is scaled into the slab. For `t = 1`, `L ≠ 0` and `0`
is a core point of `K`, and `K = -K`. -/
theorem exists_mem_polar_one_sub_lt_apply (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E} {t : ℝ} (hpP : p ∈ extremePoints ℝ P)
    (hp'P : p' ∈ extremePoints ℝ P) (hp : ζ p = 1) (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1)
    {a : H} (ha : (a : E) = p' - t • p) (ha0 : a ≠ 0) :
    ∃ h ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))),
      |h a| ≤ 1 + t ∧ 1 - t < h a := by
  set QH := ((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) with hQHdef
  obtain ⟨hQ, hcQ, hcore, h4⟩ := CentralAt.polarFibre_base_spec hP hfull hc h5 hH hM hspan
  have : FiniteDimensional ℝ H := Module.finite_of_finrank_pos (by omega)
  have h0Q : (0 : H) ∈ QH := zero_mem_of_core hcore
  rcases ht1.lt_or_eq with hlt | heq
  · -- `t < 1`
    have hs : 0 < 1 - t := sub_pos.2 hlt
    have hQP : convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) ⊆ P :=
      convexHull_min (inter_subset_left.trans extremePoints_subset) hP.convex
    have hnot : (1 - t)⁻¹ • a ∉ QH := by
      intro hq
      have hqP : (((1 - t)⁻¹ • a : H) : E) ∈ P := hQP hq
      have hqζ : ζ (((1 - t)⁻¹ • a : H) : E) = 0 := LinearMap.mem_ker.1 (hker ▸ ((1 - t)⁻¹ • a).2)
      have hseg : p' ∈ openSegment ℝ (((1 - t)⁻¹ • a : H) : E) p :=
        ⟨1 - t, t, hs, ht0, by ring, by
          rw [Submodule.coe_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, ha]
          abel⟩
      obtain ⟨h1, h2⟩ := (mem_extremePoints.1 hp'P).2 _ hqP p (extremePoints_subset hpP) hseg
      rw [h1, hp'] at hqζ
      have : p = p' := h2
      rw [this, hp'] at hp
      linarith
    obtain ⟨h, hh, hlt'⟩ : ∃ h ∈ polar QH, 1 < h ((1 - t)⁻¹ • a) := by
      by_contra hcon
      push Not at hcon
      exact hnot ((PolytopeSet.mem_iff_forall_mem_polar hQ h0Q).2 hcon)
    rw [map_smul, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ hs, one_mul] at hlt'
    have hpos : 0 < h a := by linarith
    refine ⟨min 1 ((1 + t) / h a) • h, ?_, ?_⟩
    · refine (convex_polar QH).smul_mem_of_zero_mem (zero_mem_polar QH) hh ⟨?_, min_le_left _ _⟩
      exact le_min zero_le_one (by positivity)
    · rw [LinearMap.smul_apply, smul_eq_mul]
      rcases le_total (h a) (1 + t) with hle | hle
      · have : min 1 ((1 + t) / h a) = 1 := min_eq_left ((one_le_div hpos).2 hle)
        rw [this, one_mul, abs_of_pos hpos]
        exact ⟨hle, hlt'⟩
      · have : min 1 ((1 + t) / h a) = (1 + t) / h a :=
          min_eq_right ((div_le_one hpos).2 hle)
        rw [this, div_mul_cancel₀ _ hpos.ne', abs_of_pos (by linarith)]
        exact ⟨le_rfl, by linarith⟩
  · -- `t = 1`
    subst heq
    obtain ⟨h₀, hh₀⟩ : ∃ h₀ : Module.Dual ℝ H, h₀ a ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact ha0 ((Module.forall_dual_apply_eq_zero_iff ℝ a).1 hcon)
    obtain ⟨hK, hcK, -, hcoreK⟩ := PolytopeSet.polar_inter_abs_le_spec hQ hcQ hcore a
      (c := 1 + 1) (by norm_num)
    obtain ⟨τ, hτ, hτK⟩ := hcoreK h₀
    have hτa : (τ • h₀) a ≠ 0 := by
      rw [LinearMap.smul_apply, smul_eq_mul]
      exact mul_ne_zero hτ.ne' hh₀
    have hneg : -(τ • h₀) ∈ polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + 1} := by
      have := hcK _ hτK
      simpa [Equiv.pointReflection_apply] using this
    rcases hτa.lt_or_gt with hneg' | hpos'
    · refine ⟨-(τ • h₀), hneg.1, hneg.2, ?_⟩
      rw [LinearMap.neg_apply]
      linarith
    · exact ⟨τ • h₀, hτK.1, hτK.2, by linarith⟩

/-- **Lemma `lem:hyp-polar-fibre` (b), polytope and centre.** Under the hypotheses of
`CentralAt.image_polar_eq_polarFibre`, the set
`X = {(h, z) | h ∈ QH°, |z| ≤ 1, |h a + t z| ≤ 1}` is a polytope centred at `0`: it is the image of
the polytope `P°` (centred at `0`) under a linear isomorphism. -/
theorem polytopeSet_polarFibre (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) {ζ : Module.Dual ℝ E} {p : E} {t : ℝ}
    (hker : LinearMap.ker ζ = H) (hp : ζ p = 1) {a : H} {Φ : E ≃ₗ[ℝ] H × ℝ}
    (hΦ : ∀ x, ((Φ x).1 : E) = x - ζ x • p ∧ (Φ x).2 = ζ x)
    (hPhi : Φ '' P = convexHull ℝ ((fun q : H ↦ (q, (0 : ℝ))) ''
        (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∪
      {((0 : H), (1 : ℝ)), ((0 : H), (-1 : ℝ)), (a, t), (-a, -t)})) :
    PolytopeSet {w : Module.Dual ℝ H × ℝ |
        w.1 ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
          |w.2| ≤ 1 ∧ |w.1 a + t * w.2| ≤ 1} ∧
      CentralAt 0 {w : Module.Dual ℝ H × ℝ |
        w.1 ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
          |w.2| ≤ 1 ∧ |w.1 a + t * w.2| ≤ 1} := by
  obtain ⟨Ψ, -, himage, -⟩ := CentralAt.image_polar_eq_polarFibre hP hfull hc h5 hker hp hΦ hPhi
  rw [← himage]
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hpol : PolytopeSet (polar P) :=
    hP.polytopeSet_polar (CentralAt.core_zero hP hfull hc)
  refine ⟨hpol.image Ψ.toLinearMap.toAffineMap, ?_⟩
  rintro _ ⟨ℓ, hℓ, rfl⟩
  have hneg : -ℓ ∈ polar P := by
    have := centralAt_polar hc ℓ hℓ
    simpa [Equiv.pointReflection_apply] using this
  refine ⟨-ℓ, hneg, ?_⟩
  simp [Equiv.pointReflection_apply]

end CentralAt

end KalaiD5
