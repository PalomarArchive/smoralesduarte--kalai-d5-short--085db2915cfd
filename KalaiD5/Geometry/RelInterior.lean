module

public import KalaiD5.Geometry.Exposed
public import KalaiD5.Geometry.Facet

@[expose] public section

/-!
# Minimal faces and relative interior points

Blueprint node `lem:relint-points` (`blueprint/src/chapters/hyperplane.tex`), which supplies the
standard facts behind the manuscript's use of relative interiors and of "the smallest face
containing" a set (`manuscript/kalai_d5_reduced.tex`, L159–L168).

For a convex set `C` in a real vector space (no topology, no finite dimension) and `b : E`, write
`𝓕[C] b = {x ∈ C | ∃ ε : ℝ, 0 < ε ∧ b + ε • (b - x) ∈ C}`, the points of `C` whose segment
through `b` extends beyond `b` inside `C`. This is the file-local notation for the set `F_C(b)` of the
blueprint, written inline exactly as in `isFaceOf_setOf_add_smul_sub_mem` (which proves that it is
a face of `C`); no new definition is made. The *relative interior* of a polytope `Z` is the set of
`b ∈ Z` with `𝓕[Z] b = Z`, again written inline.

* (a) `IsFaceOf.setOf_add_smul_sub_mem_subset`: `F_C(b)` lies in every face of `C` containing `b`;
  `IsFaceOf.setOf_add_smul_sub_mem_eq`: `F_G(b) = F_C(b)` for a face `G ∋ b`.
* (b) `setOf_add_smul_sub_mem_inter`: `F_{C ∩ D}(b) = F_C(b) ∩ F_D(b)`.
* (c) `PolytopeSet.setOf_add_smul_sub_mem_eq_iff_forall_face`,
  `PolytopeSet.setOf_add_smul_sub_mem_eq_iff_core`: relative interior points are the points in no
  proper face, and the core points relative to the direction of `Z`;
  `PolytopeSet.exists_setOf_add_smul_sub_mem_eq`: the barycentre of the vertices is one.
* (d) `Convex.setOf_add_smul_sub_mem_smul_add_smul_eq`: half-open segments from a relative interior
  point stay in the relative interior.
* (e) `PolytopeSet.image_relint_eq_Ioo`, `PolytopeSet.image_relint_eq_singleton`: the image of the
  relative interior under a linear functional.
* (f) `PolytopeSet.forall_face_subset_iff_exists_mem_relint`: `A` is the smallest face containing
  `T` iff `T` meets the relative interior of `A`; `Face.setOf_add_smul_sub_mem_eq_of_relint`:
  `F_X(b) = G` for `b` in the relative interior of a face `G`.
-/

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `𝓕[C] b` is the set `F_C(b)` of `lem:relint-points`: the points `x ∈ C` whose segment through
`b` extends beyond `b` inside `C`. -/
local notation "𝓕[" C "] " b:max => Set.ofPred fun x ↦ x ∈ C ∧ ∃ ε : ℝ, 0 < ε ∧ b + ε • (b - x) ∈ C

/-- For `ε > 0`, the point `b` lies in the open segment from `x` to `b + ε • (b - x)`. -/
private theorem mem_openSegment_add_smul_sub {b x : E} {ε : ℝ} (hε : 0 < ε) :
    b ∈ openSegment ℝ x (b + ε • (b - x)) := by
  refine ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity, by field_simp; ring, ?_⟩
  have h : (1 + ε)⁻¹ * (1 + ε) = 1 := inv_mul_cancel₀ (by positivity)
  simp only [div_eq_mul_inv, one_mul]
  linear_combination (norm := module) h • b

/-- Moving from `b ∈ P` towards `b + ε₁ • d ∈ P` stays in the convex set `P`. -/
private theorem add_smul_mem_of_le_of_pos {P : Set E} (hP : Convex ℝ P) {b d : E} (hb : b ∈ P)
    {ε₁ ε : ℝ} (hε₁ : 0 < ε₁) (h : b + ε₁ • d ∈ P) (hε : 0 ≤ ε) (hle : ε ≤ ε₁) :
    b + ε • d ∈ P := by
  have := hP.add_smul_mem hb h (t := ε / ε₁) ⟨div_nonneg hε hε₁.le, (div_le_one hε₁).2 hle⟩
  rwa [smul_smul, div_mul_cancel₀ _ hε₁.ne'] at this

/-- If `b` lies in a face `G` of `C` and the segment from `x ∈ C` through `b` extends to
`b + ε • (b - x) ∈ C`, then both `x` and `b + ε • (b - x)` lie in `G`. -/
private theorem IsFaceOf.mem_of_add_smul_sub_mem {G C : Set E} (hG : IsFaceOf G C) {b x : E}
    (hb : b ∈ G) (hx : x ∈ C) {ε : ℝ} (hε : 0 < ε) (h : b + ε • (b - x) ∈ C) :
    x ∈ G ∧ b + ε • (b - x) ∈ G :=
  ⟨hG.isExtreme.left_mem_of_mem_openSegment hx h hb (mem_openSegment_add_smul_sub hε),
    hG.isExtreme.right_mem_of_mem_openSegment hx h hb (mem_openSegment_add_smul_sub hε)⟩

/-- Clause (a) of `lem:relint-points`: `F_C(b)` lies in every face `G` of `C` that contains `b`.
For a polytope `C`, `F_C(b) = C` is the relative interior predicate. -/
theorem IsFaceOf.setOf_add_smul_sub_mem_subset {G C : Set E} (hG : IsFaceOf G C) {b : E}
    (hb : b ∈ G) : 𝓕[C] b ⊆ G :=
  fun _ ⟨hx, _, hε, h⟩ ↦ (hG.mem_of_add_smul_sub_mem hb hx hε h).1

/-- Clause (a) of `lem:relint-points`: for a face `G` of `C` containing `b`, `F_G(b) = F_C(b)`. In
particular `b` is in the relative interior of `G` (`F_G(b) = G`) iff `F_C(b) = G`. -/
theorem IsFaceOf.setOf_add_smul_sub_mem_eq {G C : Set E} (hG : IsFaceOf G C) {b : E}
    (hb : b ∈ G) : 𝓕[G] b = 𝓕[C] b := by
  ext x
  constructor
  · rintro ⟨hx, ε, hε, h⟩
    exact ⟨hG.isExtreme.1 hx, ε, hε, hG.isExtreme.1 h⟩
  · rintro ⟨hx, ε, hε, h⟩
    obtain ⟨hxG, hG'⟩ := hG.mem_of_add_smul_sub_mem hb hx hε h
    exact ⟨hxG, ε, hε, hG'⟩

/-- Clause (b) of `lem:relint-points`: for convex `C`, `D` and `b ∈ C ∩ D`,
`F_{C ∩ D}(b) = F_C(b) ∩ F_D(b)`; the relative interior predicate is `F_C(b) = C`. -/
theorem setOf_add_smul_sub_mem_inter {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) {b : E}
    (hb : b ∈ C ∩ D) : 𝓕[C ∩ D] b = 𝓕[C] b ∩ 𝓕[D] b := by
  ext x
  constructor
  · rintro ⟨hx, ε, hε, h⟩
    exact ⟨⟨hx.1, ε, hε, h.1⟩, ⟨hx.2, ε, hε, h.2⟩⟩
  · rintro ⟨⟨hxC, ε₁, hε₁, h₁⟩, ⟨hxD, ε₂, hε₂, h₂⟩⟩
    have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
    exact ⟨⟨hxC, hxD⟩, min ε₁ ε₂, hε,
      add_smul_mem_of_le_of_pos hC hb.1 hε₁ h₁ hε.le (min_le_left _ _),
      add_smul_mem_of_le_of_pos hD hb.2 hε₂ h₂ hε.le (min_le_right _ _)⟩

/-- Clause (c) of `lem:relint-points`: a point `b` of a polytope `Z` is in the relative interior
(`F_Z(b) = Z`) iff no proper face of `Z` contains `b`. -/
theorem PolytopeSet.setOf_add_smul_sub_mem_eq_iff_forall_face {Z : Set E} (hZ : PolytopeSet Z)
    {b : E} (hb : b ∈ Z) :
    𝓕[Z] b = Z ↔ ∀ G : Face Z, b ∈ (G : Set E) → (G : Set E) = Z := by
  constructor
  · intro h G hbG
    exact subset_antisymm G.isFaceOf.isExtreme.1
      (h.symm.subset.trans (G.isFaceOf.setOf_add_smul_sub_mem_subset hbG))
  · intro h
    exact h ⟨_, isFaceOf_setOf_add_smul_sub_mem hZ.convex b⟩ ⟨hb, 1, one_pos, by simpa using hb⟩

/-- Clause (c) of `lem:relint-points`: a point `b` of a polytope `Z` is in the relative interior
(`F_Z(b) = Z`) iff it is a core point of `Z` relative to its direction: for every `k` in the vector
span of `Z` some `b + t • k` with `t > 0` lies in `Z`. -/
theorem PolytopeSet.setOf_add_smul_sub_mem_eq_iff_core {Z : Set E} (hZ : PolytopeSet Z) {b : E}
    (hb : b ∈ Z) :
    𝓕[Z] b = Z ↔ ∀ k ∈ vectorSpan ℝ Z, ∃ t : ℝ, 0 < t ∧ b + t • k ∈ Z := by
  constructor
  · intro h
    by_contra hcore
    -- Otherwise `b` lies in a facet, a proper face.
    obtain ⟨F, hbF, hF⟩ := hZ.exists_facet_mem_of_not_core hb hcore
    have hFZ := (hZ.setOf_add_smul_sub_mem_eq_iff_forall_face hb).1 h F hbF
    have hrk := Face.rank_eq_finrank_vectorSpan_add_one F ⟨b, hbF⟩
    rw [hFZ] at hrk
    omega
  · intro h
    exact subset_antisymm (fun x hx ↦ hx.1)
      fun x hx ↦ ⟨hx, h (b - x) (vsub_mem_vectorSpan ℝ hb hx)⟩

/-- Clause (c) of `lem:relint-points`: a nonempty polytope `Z` has a point in its relative
interior (`F_Z(b) = Z`), namely the barycentre `b` of its vertices. If `n` is the number of
vertices and `x = ∑ μ_v v` a convex combination, then `b + n⁻¹ • (b - x)` is the convex
combination with weights `(1 + n⁻¹) n⁻¹ - n⁻¹ μ_v ≥ 0`. -/
theorem PolytopeSet.exists_setOf_add_smul_sub_mem_eq {Z : Set E} (hZ : PolytopeSet Z)
    (hne : Z.Nonempty) : ∃ b ∈ Z, 𝓕[Z] b = Z := by
  classical
  set s := hZ.extremePoints_finite.toFinset
  have hs : (s : Set E) = extremePoints ℝ Z := hZ.extremePoints_finite.coe_toFinset
  have hsne : s.Nonempty := by
    rw [← Finset.coe_nonempty, hs]
    exact hZ.extremePoints_nonempty hne
  have hn : (0 : ℝ) < s.card := Nat.cast_pos.2 hsne.card_pos
  have hZs : Z = convexHull ℝ (s : Set E) := by rw [hs, hZ.convexHull_extremePoints]
  have key : ∀ x ∈ Z, ((s.card : ℝ)⁻¹ • ∑ v ∈ s, v) +
      (s.card : ℝ)⁻¹ • (((s.card : ℝ)⁻¹ • ∑ v ∈ s, v) - x) ∈ Z := by
    intro x hx
    rw [hZs, Finset.mem_convexHull'] at hx
    obtain ⟨w, hw0, hw1, rfl⟩ := hx
    rw [hZs, Finset.mem_convexHull']
    refine ⟨fun v ↦ (1 + (s.card : ℝ)⁻¹) * (s.card : ℝ)⁻¹ - (s.card : ℝ)⁻¹ * w v, ?_, ?_, ?_⟩
    · intro v hv
      have hw : w v ≤ 1 := hw1 ▸ Finset.single_le_sum hw0 hv
      have hn' : 0 < (s.card : ℝ)⁻¹ := inv_pos.2 hn
      nlinarith
    · rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, hw1, nsmul_eq_mul]
      calc _ = ((s.card : ℝ) * (s.card : ℝ)⁻¹) * (1 + (s.card : ℝ)⁻¹) - (s.card : ℝ)⁻¹ := by
              ring
        _ = 1 := by rw [mul_inv_cancel₀ hn.ne']; ring
    · simp only [sub_smul, Finset.sum_sub_distrib, mul_smul]
      rw [← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum]
      module
  obtain ⟨x, hx⟩ := hne
  have hb : ((s.card : ℝ)⁻¹ • ∑ v ∈ s, v) ∈ Z :=
    hZ.convex.openSegment_subset hx (key x hx) (mem_openSegment_add_smul_sub (inv_pos.2 hn))
  exact ⟨_, hb, subset_antisymm (fun y hy ↦ hy.1) fun y hy ↦ ⟨hy, _, inv_pos.2 hn, key y hy⟩⟩

/-- Clause (d) of `lem:relint-points`: if `b` is in the relative interior of a convex set `Z`
(`F_Z(b) = Z`), `x ∈ Z` and `0 ≤ θ < 1`, then `(1 - θ) • b + θ • x` is in the relative interior. -/
theorem Convex.setOf_add_smul_sub_mem_smul_add_smul_eq {Z : Set E} (hZ : Convex ℝ Z) {b x : E}
    (hb : b ∈ Z) (hbZ : 𝓕[Z] b = Z) (hx : x ∈ Z) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    𝓕[Z] ((1 - θ) • b + θ • x) = Z := by
  -- With `ε = 1 - θ`, the segment from `b` through `y = (1 - θ) • b + θ • x` extends to the point
  -- `b + θ (2 - θ) • (x - b)` of `[b, x]`, so `b ∈ F_Z(y)`.
  have hbF : b ∈ 𝓕[Z] ((1 - θ) • b + θ • x) := by
    refine ⟨hb, 1 - θ, by linarith, ?_⟩
    have hmem := hZ hb hx (a := (1 - θ) ^ 2) (b := θ * (2 - θ)) (sq_nonneg _)
      (mul_nonneg hθ₀ (by linarith)) (by ring)
    convert hmem using 1
    module
  exact subset_antisymm (fun y hy ↦ hy.1) (hbZ.symm.subset.trans
    ((isFaceOf_setOf_add_smul_sub_mem hZ _).setOf_add_smul_sub_mem_subset hbF))

/-- The relative interior of a convex set `Z` contains the half-open segment `[b, x)` from a
relative interior point `b` to a point `x ∈ Z`; the value of a linear functional along it. -/
private theorem exists_relint_apply_eq {Z : Set E} (hZ : Convex ℝ Z) {b x : E} (hb : b ∈ Z)
    (hbZ : 𝓕[Z] b = Z) (hx : x ∈ Z) (g : Module.Dual ℝ E) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    (1 - θ) • b + θ • x ∈ {b ∈ Z | 𝓕[Z] b = Z} ∧
      g ((1 - θ) • b + θ • x) = (1 - θ) * g b + θ * g x := by
  refine ⟨⟨hZ hb hx (by linarith) hθ₀ (by ring),
    Convex.setOf_add_smul_sub_mem_smul_add_smul_eq hZ hb hbZ hx hθ₀ hθ₁⟩, ?_⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Clause (e) of `lem:relint-points`, case `m < M`: if a linear functional `g` has minimum `m` and
maximum `M > m` on a polytope `Z`, then `g` maps the relative interior `{b ∈ Z | F_Z(b) = Z}` onto
the open interval `(m, M)`. -/
theorem PolytopeSet.image_relint_eq_Ioo {Z : Set E} (hZ : PolytopeSet Z) (g : Module.Dual ℝ E)
    {m M : ℝ} (hm : ∀ z ∈ Z, m ≤ g z) (hm' : ∃ z ∈ Z, g z = m) (hM : ∀ z ∈ Z, g z ≤ M)
    (hM' : ∃ z ∈ Z, g z = M) (hmM : m < M) :
    g '' {b ∈ Z | 𝓕[Z] b = Z} = Ioo m M := by
  obtain ⟨zm, hzm, hgzm⟩ := hm'
  obtain ⟨zM, hzM, hgzM⟩ := hM'
  -- The faces where `g` is minimal or maximal are proper, so they miss the relative interior.
  have hlt : ∀ b ∈ Z, 𝓕[Z] b = Z → m < g b ∧ g b < M := by
    intro b hb hri
    have hface := (hZ.setOf_add_smul_sub_mem_eq_iff_forall_face hb).1 hri
    refine ⟨(hm b hb).lt_of_ne fun h ↦ ?_, (hM b hb).lt_of_ne fun h ↦ ?_⟩
    · have hmin := hface ⟨_, isFaceOf_argmax hZ.convex (-g)⟩
        ⟨hb, fun y hy ↦ by simp only [LinearMap.neg_apply, neg_le_neg_iff]; linarith [hm y hy]⟩
      have := ((Set.ext_iff.1 hmin zM).2 hzM).2 b hb
      simp only [LinearMap.neg_apply, neg_le_neg_iff] at this
      linarith
    · have hmax := hface ⟨_, isFaceOf_argmax hZ.convex g⟩
        ⟨hb, fun y hy ↦ by linarith [hM y hy]⟩
      have := ((Set.ext_iff.1 hmax zm).2 hzm).2 b hb
      linarith
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨b, ⟨hb, hri⟩, rfl⟩
    exact hlt b hb hri
  · rintro t ⟨hmt, htM⟩
    obtain ⟨b, hb, hri⟩ := hZ.exists_setOf_add_smul_sub_mem_eq ⟨zm, hzm⟩
    obtain ⟨hmb, hbM⟩ := hlt b hb hri
    rcases le_or_gt t (g b) with htb | htb
    · -- Walk from `b` towards a point where `g = m`.
      have hθ₀ : 0 ≤ (g b - t) / (g b - m) := div_nonneg (by linarith) (by linarith)
      have hθ₁ : (g b - t) / (g b - m) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      obtain ⟨hmem, hval⟩ := exists_relint_apply_eq hZ.convex hb hri hzm g hθ₀ hθ₁
      refine ⟨_, hmem, ?_⟩
      rw [hval, hgzm]
      field_simp
      ring
    · -- Walk from `b` towards a point where `g = M`.
      have hθ₀ : 0 ≤ (t - g b) / (M - g b) := div_nonneg (by linarith) (by linarith)
      have hθ₁ : (t - g b) / (M - g b) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      obtain ⟨hmem, hval⟩ := exists_relint_apply_eq hZ.convex hb hri hzM g hθ₀ hθ₁
      refine ⟨_, hmem, ?_⟩
      rw [hval, hgzM]
      field_simp
      ring

/-- Clause (e) of `lem:relint-points`, case `m = M`: if a linear functional `g` is constant `m` on a
nonempty polytope `Z`, then it maps the relative interior `{b ∈ Z | F_Z(b) = Z}` onto `{m}`. -/
theorem PolytopeSet.image_relint_eq_singleton {Z : Set E} (hZ : PolytopeSet Z) (hne : Z.Nonempty)
    {g : Module.Dual ℝ E} {m : ℝ} (hg : ∀ z ∈ Z, g z = m) :
    g '' {b ∈ Z | 𝓕[Z] b = Z} = {m} := by
  obtain ⟨b, hb, hri⟩ := hZ.exists_setOf_add_smul_sub_mem_eq hne
  refine eq_singleton_iff_unique_mem.2 ⟨⟨b, ⟨hb, hri⟩, hg b hb⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hg x hx.1

/-- Clause (f) of `lem:relint-points`: for a face `A` of a polytope `X` and a nonempty polytope
`T ⊆ A`, `A` is the smallest face of `X` containing `T` iff `T` meets the relative interior of `A`
(the points `b ∈ A` with `F_A(b) = A`). -/
theorem PolytopeSet.forall_face_subset_iff_exists_mem_relint {X T : Set E} (hX : PolytopeSet X)
    (A : Face X) (hT : PolytopeSet T) (hTne : T.Nonempty) (hTA : T ⊆ (A : Set E)) :
    (∀ A' : Face X, T ⊆ (A' : Set E) → (A : Set E) ⊆ A') ↔
      ∃ b ∈ T, 𝓕[(A : Set E)] b = (A : Set E) := by
  constructor
  · intro hmin
    -- A relative interior point `b` of `T` has `T ⊆ F_X(b)`, and `F_X(b)` is a face of `X`.
    obtain ⟨b, hb, hri⟩ := hT.exists_setOf_add_smul_sub_mem_eq hTne
    have hbA : b ∈ (A : Set E) := hTA hb
    have hTF : T ⊆ 𝓕[X] b := fun x hx ↦ by
      obtain ⟨-, ε, hε, h⟩ := hri.symm.subset hx
      exact ⟨A.isFaceOf.isExtreme.1 (hTA hx), ε, hε, A.isFaceOf.isExtreme.1 (hTA h)⟩
    refine ⟨b, hb, ?_⟩
    rw [IsFaceOf.setOf_add_smul_sub_mem_eq (G := (A : Set E)) A.isFaceOf hbA]
    exact subset_antisymm (A.isFaceOf.setOf_add_smul_sub_mem_subset hbA)
      (hmin ⟨_, isFaceOf_setOf_add_smul_sub_mem hX.convex b⟩ hTF)
  · rintro ⟨b, hb, hri⟩ A' hTA'
    calc (A : Set E) = 𝓕[(A : Set E)] b := hri.symm
      _ = 𝓕[X] b := A.isFaceOf.setOf_add_smul_sub_mem_eq (hTA hb)
      _ ⊆ A' := A'.isFaceOf.setOf_add_smul_sub_mem_subset (hTA' hb)

/-- Clause (f) of `lem:relint-points`: a face `G` of `X` equals `F_X(b)` for every point `b` of its
relative interior (`F_G(b) = G`). -/
theorem Face.setOf_add_smul_sub_mem_eq_of_relint {X : Set E} (G : Face X) {b : E}
    (hb : b ∈ (G : Set E)) (hG : 𝓕[(G : Set E)] b = (G : Set E)) : 𝓕[X] b = (G : Set E) :=
  (G.isFaceOf.setOf_add_smul_sub_mem_eq hb).symm.trans hG

end KalaiD5
