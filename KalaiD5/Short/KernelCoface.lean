module

public import KalaiD5.Geometry.Exposed

@[expose] public section

/-!
# The coface of a face in the kernel of a linear form

Blueprint node `lem:hyp-count-t-one` (c) and Remark `rem:hyp-count-t-one` (3); manuscript
`kalai_d5_reduced.tex` L170–L173.

Let `K` be a polytope, `L` a linear form that is positive somewhere on `K`, and `A` a face of `K`
contained in `ker L`. Then there is a face `A'` of `K` with `A' ∩ ker L = A`, `0 ≤ L` on `A'`, and a
point of `A'` with `L > 0`.

For `A ≠ ∅` the face `A'` is exposed by `φ = ψ + λ* L`, where `ψ` exposes `A` and
`λ* = min_{w ∈ W₊} (β - ψ w) / L w` over the vertices `w` of `K` with `L w > 0`
(`β = max_K ψ`). For `A = ∅` it is the face where `L` is maximal. The theorem has no dimension
hypothesis and no central symmetry; the face `A⁻` of the blueprint is `A'` for `-L`.

* `PolytopeSet.exists_face_inter_setOf_eq_zero_eq`: the coface construction.

The remaining parts of `lem:hyp-count-t-one` (c) (off the outer levels, not in `𝒞 ∪ 𝒵`,
injectivity of `(A, ±) ↦ A^±`) are counting facts, not proved in this file; they are in
`KalaiD5/Short/HypCountKernel.lean`. Injectivity (`cp`, `cm` injective and
`cp A ≠ cm A'`) is part of the statement of `PolytopeSet.exists_kernel_cofaces`. That the cofaces are
off the outer levels and are not in `𝒞 ∪ 𝒵` is shown inside the proof of
`PolytopeSet.faceCount_add_six_mul_faceCount_inter_ker_le`, not as separate declarations: there the
faces `cp A`, `cm A` are thick (the local `hcof`, via the thickness criterion for faces off the outer
levels `L = ±2`), and the pairs `𝒞`/`𝒵`, `𝒞`/`range cp`, `𝒞`/`range cm`, `𝒵`/`range cp`,
`𝒵`/`range cm` are shown disjoint (five side goals of the application of the private lemma
`six_mul_add_le_finsum`, closed by `linarith` from the signs of `L`). Disjointness of `range cp`
and `range cm` is not a `linarith` goal: it is the conclusion `cp A ≠ cm A'` of
`PolytopeSet.exists_kernel_cofaces`, passed to `six_mul_add_le_finsum` as its hypothesis `hPM`.
-/

open Set

namespace KalaiD5

namespace PolytopeSet

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}

/-- A polytope on which `L` is positive somewhere has a vertex with `L > 0`. -/
theorem exists_extremePoint_pos (hK : PolytopeSet K) (L : Module.Dual ℝ E)
    (hpos : ∃ y ∈ K, 0 < L y) : ∃ w ∈ Set.extremePoints ℝ K, 0 < L w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hyK, hy⟩ := hpos
  rw [← hK.convexHull_extremePoints] at hyK
  have := convexHull_min (t := {z | L z ≤ 0}) (fun v hv ↦ hcon v hv)
    (convex_halfSpace_le L.isLinear 0) hyK
  exact absurd (show L y ≤ 0 from this) (not_le.2 hy)

/-- **The coface of a face in the kernel of a linear form** (`lem:hyp-count-t-one` (c)).
Let `K` be a polytope, `L` a linear form positive somewhere on `K`, and `A` a face of `K` on which
`L` vanishes. Then there is a face `A'` of `K` with `A' ∩ {L = 0} = A`, `0 ≤ L` on `A'`, and a point
of `A'` with `L > 0`. There is no nonemptiness hypothesis on `A`. -/
theorem exists_face_inter_setOf_eq_zero_eq (hK : PolytopeSet K) (L : Module.Dual ℝ E)
    (A : Face K) (hAL : ∀ y ∈ (A : Set E), L y = 0) (hpos : ∃ y ∈ K, 0 < L y) :
    ∃ A' : Face K, (A' : Set E) ∩ {y | L y = 0} = (A : Set E) ∧
      (∀ y ∈ (A' : Set E), 0 ≤ L y) ∧ ∃ y ∈ (A' : Set E), 0 < L y := by
  obtain ⟨y₀, hy₀K, hy₀⟩ := hpos
  rcases (A : Set E).eq_empty_or_nonempty with hA | ⟨a₀, ha₀⟩
  · -- `A = ∅`: the face where `L` is maximal.
    obtain ⟨x, hxK, hx⟩ := hK.argmax_nonempty ⟨y₀, hy₀K⟩ L
    refine ⟨⟨_, isFaceOf_argmax hK.convex L⟩, ?_, fun y hy ↦ ?_, ⟨x, ⟨hxK, hx⟩, ?_⟩⟩
    · rw [hA]
      refine eq_empty_of_forall_notMem fun y ⟨⟨hyK, hy⟩, hy0⟩ ↦ ?_
      have := hy y₀ hy₀K
      change L y = 0 at hy0
      linarith
    · exact le_trans hy₀.le (hy.2 y₀ hy₀K)
    · exact lt_of_lt_of_le hy₀ (hx y₀ hy₀K)
  · -- `A ≠ ∅`: expose it by `ψ`, then tilt `ψ` towards `L`.
    obtain ⟨ψ, hψ⟩ := A.isFaceOf.exists_eq_argmax hK ⟨a₀, ha₀⟩
    have ha₀K : a₀ ∈ K := A.isFaceOf.isExtreme.1 ha₀
    set β : ℝ := ψ a₀ with hβ
    have hmemA : ∀ x, x ∈ (A : Set E) ↔ x ∈ K ∧ ∀ y ∈ K, ψ y ≤ ψ x := fun x ↦ by
      have : (A : Set E) = {x ∈ K | ∀ y ∈ K, ψ y ≤ ψ x} := hψ
      rw [this]
      rfl
    have hψle : ∀ y ∈ K, ψ y ≤ β := fun y hy ↦ ((hmemA a₀).1 ha₀).2 y hy
    have hψA : ∀ y ∈ (A : Set E), ψ y = β := fun y hy ↦
      le_antisymm (hψle y ((hmemA y).1 hy).1) (((hmemA y).1 hy).2 a₀ ha₀K)
    have hψA' : ∀ y ∈ K, ψ y = β → y ∈ (A : Set E) := fun y hy h ↦
      (hmemA y).2 ⟨hy, fun z hz ↦ h ▸ hψle z hz⟩
    -- the vertices where `L > 0`
    set W : Set E := {w ∈ Set.extremePoints ℝ K | 0 < L w} with hW
    have hWfin : W.Finite := hK.extremePoints_finite.subset fun w hw ↦ hw.1
    obtain ⟨w₁, hw₁V, hw₁⟩ := hK.exists_extremePoint_pos L ⟨y₀, hy₀K, hy₀⟩
    have hWne : W.Nonempty := ⟨w₁, hw₁V, hw₁⟩
    have hwA : ∀ w ∈ W, ψ w < β := fun w hw ↦ by
      refine lt_of_le_of_ne (hψle w (extremePoints_subset hw.1)) fun h ↦ ?_
      have := hAL w (hψA' w (extremePoints_subset hw.1) h)
      exact absurd hw.2 (by rw [this]; exact lt_irrefl _)
    obtain ⟨w₀, hw₀W, hw₀min⟩ := Set.exists_min_image W (fun w ↦ (β - ψ w) / L w) hWfin hWne
    set lam : ℝ := (β - ψ w₀) / L w₀ with hlam_def
    have hlam : 0 < lam := div_pos (sub_pos.2 (hwA _ hw₀W)) hw₀W.2
    have hlamW : ∀ w ∈ W, lam * L w ≤ β - ψ w := fun w hw ↦ by
      exact (le_div_iff₀ hw.2).1 (hw₀min w hw)
    have hlam0 : lam * L w₀ = β - ψ w₀ := by
      rw [hlam_def, div_mul_cancel₀ _ hw₀W.2.ne']
    -- the tilted functional
    set φ : Module.Dual ℝ E := ψ + lam • L with hφ_def
    have hφ : ∀ y, φ y = ψ y + lam * L y := fun y ↦ by simp [hφ_def]
    have hφvert : ∀ v ∈ Set.extremePoints ℝ K, φ v ≤ β := fun v hv ↦ by
      rw [hφ]
      by_cases hLv : 0 < L v
      · linarith [hlamW v ⟨hv, hLv⟩]
      · have := mul_nonpos_of_nonneg_of_nonpos hlam.le (not_lt.1 hLv)
        linarith [hψle v (extremePoints_subset hv)]
    have hφK : ∀ y ∈ K, φ y ≤ β := fun y hy ↦ by
      rw [← hK.convexHull_extremePoints] at hy
      exact convexHull_min (t := {z | φ z ≤ β}) hφvert
        (convex_halfSpace_le φ.isLinear β) hy
    have hφa₀ : φ a₀ = β := by rw [hφ, hAL a₀ ha₀]; simp [hβ]
    have hmem : ∀ x, (x ∈ K ∧ ∀ y ∈ K, φ y ≤ φ x) ↔ (x ∈ K ∧ φ x = β) := fun x ↦
      ⟨fun ⟨hx, h⟩ ↦ ⟨hx, le_antisymm (hφK x hx) (hφa₀ ▸ h a₀ ha₀K)⟩,
       fun ⟨hx, h⟩ ↦ ⟨hx, fun y hy ↦ h ▸ hφK y hy⟩⟩
    refine ⟨⟨_, isFaceOf_argmax hK.convex φ⟩, ?_, ?_, ⟨w₀, (hmem w₀).2 ⟨extremePoints_subset hw₀W.1, ?_⟩,
      hw₀W.2⟩⟩
    · -- `A' ∩ {L = 0} = A`
      ext y
      constructor
      · rintro ⟨hy, hy0⟩
        obtain ⟨hyK, hyφ⟩ := (hmem y).1 hy
        change L y = 0 at hy0
        rw [hφ, hy0, mul_zero, add_zero] at hyφ
        exact hψA' y hyK hyφ
      · intro hy
        refine ⟨(hmem y).2 ⟨A.isFaceOf.isExtreme.1 hy, ?_⟩, hAL y hy⟩
        rw [hφ, hAL y hy, mul_zero, add_zero, hψA y hy]
    · -- `0 ≤ L` on `A'`
      intro y hy
      have hF := isFaceOf_argmax hK.convex φ
      change y ∈ {x ∈ K | ∀ z ∈ K, φ z ≤ φ x} at hy
      rw [hK.argmax_eq_convexHull] at hy
      refine convexHull_min (t := {z | 0 ≤ L z}) (fun v hv ↦ ?_) (convex_halfSpace_ge L.isLinear 0) hy
      obtain ⟨hvV, hvmax⟩ := hv
      have hvK := extremePoints_subset hvV
      have hφv : φ v = β := ((hmem v).1 ⟨hvK, hvmax⟩).2
      by_contra hneg
      have hneg' : L v < 0 := not_le.1 hneg
      have := mul_neg_of_pos_of_neg hlam hneg'
      rw [hφ] at hφv
      linarith [hψle v hvK]
    · -- `φ w₀ = β`
      rw [hφ]
      linarith

end PolytopeSet

end KalaiD5
