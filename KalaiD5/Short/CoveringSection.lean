module

public import KalaiD5.Geometry.AffineTransport
public import KalaiD5.Geometry.HyperplaneSection
public import KalaiD5.Geometry.SlabSectionFaces
public import KalaiD5.LocalGeometry.DifferenceBody
public import KalaiD5.LocalGeometry.FullSign

@[expose] public section

/-!
# The midsection of a full facet and the faces crossing it

Blueprint node `eq:covering` (a), geometric part; manuscript `kalai_d5_reduced.tex` L254–L255.

Setting: `P` is a polytope centred at `0` (`CentralAt 0 P`) in a real vector space `E` with
`finrank ℝ E = 5`, `F` is a full facet of `P` (`IsFullFacet F`: rank `5` and every vertex of `P` in
`F ∪ -F`), and `φ` is a linear form with `φ ≤ 1` on `P` and `F = {x ∈ P | φ x = 1}` (it exists by
`CentralAt.exists_dual_eq_one`, `lem:centred-faces` (b), when `P` is full-dimensional). Write
`B = F - F`.

* `CentralAt.inter_ker_eq_smul_sub_of_isFullFacet`: `P ∩ {φ = 0} = ½ B`.
* `CentralAt.sub_self_spec_of_isFullFacet`: `B` is a polytope, `B = -B`,
  `vectorSpan B = ker φ` and `dim B = 4`.
* `CentralAt.subset_or_subset_neg_of_isFullFacet`: a face of `P` that does not meet both `F` and
  `-F` lies in `F` or in `-F`.
* `CentralAt.exists_faceEquiv_sub_self_of_isFullFacet`: `K ↦ 2 (K ∩ {φ = 0})` is a bijection from
  the faces of `P` meeting both `F` and `-F` onto the nonempty faces of `B`, lowering the rank by one.

The section faces come from `PolytopeSet.exists_face_eq_inter_setOf_eq` and
`PolytopeSet.face_eq_of_inter_setOf_eq_eq` (`lem:slab-section`), the dimension drop from
`PolytopeSet.finrank_vectorSpan_inter_hyperplane_add_one_of_forall_ne`, and the transfer to `B` from
the homothety `x ↦ 2x` (`Face.mapAffineEquiv`).

Hypotheses: each theorem takes only the hypotheses of the common setting (P) that its proof uses
(Lean's unused-variable linter rejects the others). Full-dimensionality of `P` and `φ ≤ 1` on `P`
are never needed (they serve only to produce `φ` via `CentralAt.exists_dual_eq_one`); part (3)
needs neither `φ`, `CentralAt 0 P` nor `finrank ℝ E = 5`. Dropping them only strengthens the
statements. No new definitions.
-/

open Set Module
open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

namespace CentralAt

/-- A face of a polytope lies in every convex set containing its vertices. (A copy of the private
`subset_of_forall_extremePoints` of `KalaiD5/Geometry/HyperplaneSection.lean`, which cannot be used
across modules.) -/
private theorem subset_of_forall_extremePoints_mem (hP : PolytopeSet P) {K S : Set E}
    (hK : IsFaceOf K P) (hS : Convex ℝ S) (h : ∀ w ∈ K, w ∈ extremePoints ℝ P → w ∈ S) :
    K ⊆ S := by
  rw [← hK.convexHull_inter_extremePoints hP]
  exact convexHull_min (fun w hw ↦ h w hw.1 hw.2) hS

/-- A full facet in dimension five is nonempty (its rank is `5`). -/
private theorem nonempty_of_isFullFacet (h5 : finrank ℝ E = 5) {F : Face P} (hF : IsFullFacet F) :
    (F : Set E).Nonempty :=
  F.nonempty_of_rank_eq_add_one (k := 4) (by rw [hF.1, h5])

/-- `φ = 1` on `F`. -/
private theorem apply_eq_one {F : Face P} {φ : Module.Dual ℝ E}
    (hφF : (F : Set E) = {x ∈ P | φ x = 1}) {x : E} (hx : x ∈ (F : Set E)) : φ x = 1 := by
  rw [hφF] at hx
  exact hx.2

/-- `φ = -1` on `-F`. -/
private theorem apply_eq_neg_one {F : Face P} {φ : Module.Dual ℝ E}
    (hφF : (F : Set E) = {x ∈ P | φ x = 1}) {x : E} (hx : x ∈ -(F : Set E)) : φ x = -1 := by
  have h := apply_eq_one hφF (Set.mem_neg.1 hx)
  rw [map_neg] at h
  linarith

/-- **`eq:covering` (a), the midsection.** For a full facet `F` of a polytope `P` centred at `0`
with facet functional `φ`, the section `P ∩ {φ = 0}` is `½ (F - F)`: every point of
`P = conv (F ∪ -F)` is `λ a + (1 - λ)(-b)` with `a, b ∈ F`, where `φ = 2λ - 1`; conversely
`½ (a - b) ∈ P` by convexity and `P = -P`. -/
theorem inter_ker_eq_smul_sub_of_isFullFacet (hP : PolytopeSet P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) {F : Face P} (hF : IsFullFacet F) {φ : Module.Dual ℝ E}
    (hφF : (F : Set E) = {x ∈ P | φ x = 1}) :
    P ∩ {x | φ x = 0} = (1 / 2 : ℝ) • ((F : Set E) - (F : Set E)) := by
  have hFne := nonempty_of_isFullFacet h5 hF
  have hFc : Convex ℝ (F : Set E) := F.isFaceOf.convex
  have hFP : (F : Set E) ⊆ P := F.isFaceOf.isExtreme.subset
  apply subset_antisymm
  · rintro x ⟨hxP, hx0⟩
    have hPJ : P ⊆ convexJoin ℝ (F : Set E) (-(F : Set E)) := by
      refine hP.convexHull_extremePoints.symm.subset.trans
        (convexHull_min (fun v hv ↦ ?_) (hFc.convexJoin hFc.neg))
      rcases hF.2 hv with hv | hv
      · exact subset_convexJoin_left hFne.neg hv
      · exact subset_convexJoin_right hFne hv
    obtain ⟨a, ha, b, hb, s, t, hs, ht, hst, rfl⟩ := mem_convexJoin.1 (hPJ hxP)
    have hφx : φ (s • a + t • b) = s - t := by
      rw [map_add, map_smul, map_smul, apply_eq_one hφF ha, apply_eq_neg_one hφF hb]
      simp only [smul_eq_mul]
      ring
    have hx0' : φ (s • a + t • b) = 0 := hx0
    have hs' : s = 1 / 2 := by linarith
    have ht' : t = 1 / 2 := by linarith
    refine ⟨a - -b, sub_mem_sub ha (Set.mem_neg.1 hb), ?_⟩
    show (1 / 2 : ℝ) • (a - -b) = s • a + t • b
    rw [hs', ht', smul_sub, smul_neg, sub_neg_eq_add]
  · rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · have h := hP.convex (hFP ha) (hc.neg_mem (hFP hb)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rwa [smul_neg, ← sub_eq_add_neg, ← smul_sub] at h
    · show φ ((1 / 2 : ℝ) • (a - b)) = 0
      rw [map_smul, map_sub, apply_eq_one hφF ha, apply_eq_one hφF hb]
      simp

/-- **`eq:covering` (a), first clause.** For a full facet `F` with facet functional `φ`, the
difference body `B = F - F` is a polytope, `B = -B`, `vectorSpan B = ker φ`, and `dim B = 4`. -/
theorem sub_self_spec_of_isFullFacet (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) {F : Face P}
    (hF : IsFullFacet F) {φ : Module.Dual ℝ E} (hφF : (F : Set E) = {x ∈ P | φ x = 1}) :
    PolytopeSet ((F : Set E) - (F : Set E)) ∧ CentralAt 0 ((F : Set E) - (F : Set E)) ∧
      vectorSpan ℝ ((F : Set E) - (F : Set E)) = LinearMap.ker φ ∧
      finrank ℝ (vectorSpan ℝ ((F : Set E) - (F : Set E))) = 4 := by
  have hF' : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hP
  have hdim : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) (by rw [hF.1, h5])
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ h5
  have hle : vectorSpan ℝ (F : Set E) ≤ LinearMap.ker φ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change φ (x - y) = 0
    rw [map_sub, apply_eq_one hφF hx, apply_eq_one hφF hy, sub_self]
  have hφ : φ ≠ 0 := by
    obtain ⟨x, hx⟩ := nonempty_of_isFullFacet h5 hF
    intro h
    have h1 := apply_eq_one hφF hx
    rw [h, LinearMap.zero_apply] at h1
    exact zero_ne_one h1
  have hker : finrank ℝ (LinearMap.ker φ) = 4 := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
    omega
  have heq : vectorSpan ℝ (F : Set E) = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle (hdim.trans hker.symm)
  refine ⟨hF'.sub hF', centralAt_zero_sub_self _, ?_, ?_⟩
  · rw [vectorSpan_sub_self, heq]
  · rw [vectorSpan_sub_self, hdim]

/-- **`eq:covering` (a), the faces in `F` or `-F`.** A face of `P` that does not meet both the full
facet `F` and `-F` lies in `F` or in `-F`: its vertices are vertices of `P`, hence in `F ∪ -F`. -/
theorem subset_or_subset_neg_of_isFullFacet (hP : PolytopeSet P) {F : Face P}
    (hF : IsFullFacet F) :
    ∀ K : Face P, (K : Set E).Nonempty →
      ¬(((K : Set E) ∩ F).Nonempty ∧ ((K : Set E) ∩ -(F : Set E)).Nonempty) →
      (K : Set E) ⊆ F ∨ (K : Set E) ⊆ -(F : Set E) := by
  intro K _ hK
  have hFc : Convex ℝ (F : Set E) := F.isFaceOf.convex
  by_cases hKF : ((K : Set E) ∩ F).Nonempty
  · have hKF' : ¬((K : Set E) ∩ -(F : Set E)).Nonempty := fun h ↦ hK ⟨hKF, h⟩
    refine Or.inl (subset_of_forall_extremePoints_mem hP K.isFaceOf hFc fun w hwK hw ↦ ?_)
    rcases hF.2 hw with h | h
    · exact h
    · exact absurd ⟨w, hwK, h⟩ hKF'
  · refine Or.inr (subset_of_forall_extremePoints_mem hP K.isFaceOf hFc.neg fun w hwK hw ↦ ?_)
    rcases hF.2 hw with h | h
    · exact absurd ⟨w, hwK, h⟩ hKF
    · exact h

/-- A face of `P` meets both `F` and `-F` iff it crosses the level `0` of `φ`. -/
private theorem meets_iff_crosses (hP : PolytopeSet P) {F : Face P} (hF : IsFullFacet F)
    {φ : Module.Dual ℝ E} (hφF : (F : Set E) = {x ∈ P | φ x = 1}) (K : Face P) :
    (((K : Set E) ∩ F).Nonempty ∧ ((K : Set E) ∩ -(F : Set E)).Nonempty) ↔
      ((∃ x ∈ (K : Set E), φ x < 0) ∧ ∃ y ∈ (K : Set E), 0 < φ y) := by
  constructor
  · rintro ⟨⟨a, haK, haF⟩, ⟨b, hbK, hbF⟩⟩
    refine ⟨⟨b, hbK, ?_⟩, ⟨a, haK, ?_⟩⟩
    · rw [apply_eq_neg_one hφF hbF]
      norm_num
    · rw [apply_eq_one hφF haF]
      norm_num
  · rintro ⟨⟨x, hxK, hx⟩, ⟨y, hyK, hy⟩⟩
    refine ⟨?_, ?_⟩
    · by_contra hne
      have hsub : (K : Set E) ⊆ {z | φ z ≤ 0} :=
        subset_of_forall_extremePoints_mem hP K.isFaceOf (convex_halfSpace_le φ.isLinear 0)
          fun w hwK hw ↦ by
            rcases hF.2 hw with h | h
            · exact absurd ⟨w, hwK, h⟩ hne
            · show φ w ≤ 0
              rw [apply_eq_neg_one hφF h]
              norm_num
      exact absurd (hsub hyK) (not_le.2 hy)
    · by_contra hne
      have hsub : (K : Set E) ⊆ {z | 0 ≤ φ z} :=
        subset_of_forall_extremePoints_mem hP K.isFaceOf (convex_halfSpace_ge φ.isLinear 0)
          fun w hwK hw ↦ by
            rcases hF.2 hw with h | h
            · show 0 ≤ φ w
              rw [apply_eq_one hφF h]
              norm_num
            · exact absurd ⟨w, hwK, h⟩ hne
      exact absurd (hsub hxK) (not_le.2 hx)

/-- No nonempty face of `P` lies in the hyperplane `{φ = 0}`: its vertices are vertices of `P`,
on which `φ = ±1`. -/
private theorem not_forall_eq_zero (hP : PolytopeSet P) {F : Face P} (hF : IsFullFacet F)
    {φ : Module.Dual ℝ E} (hφF : (F : Set E) = {x ∈ P | φ x = 1}) (K : Face P)
    (hne : (K : Set E).Nonempty) : ¬∀ x ∈ (K : Set E), φ x = 0 := by
  intro h
  obtain ⟨x, hx⟩ := hne
  have hsub : (K : Set E) ⊆ ∅ :=
    subset_of_forall_extremePoints_mem hP K.isFaceOf convex_empty fun w hwK hw ↦ by
      have h0 := h w hwK
      rcases hF.2 hw with h' | h'
      · rw [apply_eq_one hφF h'] at h0
        exact absurd h0 one_ne_zero
      · rw [apply_eq_neg_one hφF h'] at h0
        norm_num at h0
  exact hsub hx

/-- **`eq:covering` (a), the face bijection.** For a full facet `F` of a polytope `P` centred at `0`
with facet functional `φ`, `K ↦ 2 (K ∩ {φ = 0})` is a bijection from the faces of `P` meeting both
`F` and `-F` onto the nonempty faces of `B = F - F`, and it lowers the rank by one. The faces
meeting both `F` and `-F` are those crossing `{φ = 0}`, no nonempty face lies in `{φ = 0}`, so the
faces of the section `P ∩ {φ = 0} = ½ B` are the `K ∩ {φ = 0}` (`lem:slab-section`); the homothety
`x ↦ 2x` carries them to the faces of `B`. -/
theorem exists_faceEquiv_sub_self_of_isFullFacet (hP : PolytopeSet P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) {F : Face P} (hF : IsFullFacet F) {φ : Module.Dual ℝ E}
    (hφF : (F : Set E) = {x ∈ P | φ x = 1}) :
    ∃ Ψ : {K : Face P // ((K : Set E) ∩ F).Nonempty ∧ ((K : Set E) ∩ -(F : Set E)).Nonempty} ≃
        {G : Face ((F : Set E) - (F : Set E)) // (G : Set E).Nonempty},
      ∀ K, ((Ψ K).1 : Set E) = (2 : ℝ) • ((K.1 : Set E) ∩ {x | φ x = 0}) ∧
        (Ψ K).1.rank + 1 = K.1.rank := by
  set H : Set E := {x | φ x = 0}
  have hHc : Convex ℝ H := convex_hyperplane φ.isLinear 0
  -- The homothety `x ↦ 2x` maps the section `P ∩ H = ½ B` onto `B`.
  let e : E ≃ᵃ[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E 2 two_ne_zero).toAffineEquiv
  have himg : ∀ X : Set E, e '' X = (2 : ℝ) • X := fun X ↦ by
    rw [← Set.image_smul]
    rfl
  have hhalf : ∀ X : Set E, (2 : ℝ) • ((1 / 2 : ℝ) • X) = X := fun X ↦ by
    rw [smul_smul]
    norm_num
  have hhalf' : ∀ X : Set E, (1 / 2 : ℝ) • ((2 : ℝ) • X) = X := fun X ↦ by
    rw [smul_smul]
    norm_num
  have hS : e '' (P ∩ H) = (F : Set E) - (F : Set E) := by
    rw [himg, inter_ker_eq_smul_sub_of_isFullFacet hP hc h5 hF hφF, hhalf]
  have hcross := meets_iff_crosses hP hF hφF
  have hfaceB : ∀ K : Face P, IsFaceOf ((2 : ℝ) • ((K : Set E) ∩ H)) ((F : Set E) - (F : Set E)) :=
    fun K ↦ by
      have h := (isFaceOf_image_iff e).2 (K.isFaceOf.inter_convex hHc)
      rwa [hS, himg] at h
  have hne : ∀ K : {K : Face P // ((K : Set E) ∩ F).Nonempty ∧
      ((K : Set E) ∩ -(F : Set E)).Nonempty}, ((K.1 : Set E) ∩ H).Nonempty := fun K ↦
    inter_hyperplane_nonempty_of_convex K.1.isFaceOf.convex ((hcross K.1).1 K.2)
  let Ψ : {K : Face P // ((K : Set E) ∩ F).Nonempty ∧ ((K : Set E) ∩ -(F : Set E)).Nonempty} →
      {G : Face ((F : Set E) - (F : Set E)) // (G : Set E).Nonempty} := fun K ↦
    ⟨⟨(2 : ℝ) • ((K.1 : Set E) ∩ H), hfaceB K.1⟩, (hne K).smul_set⟩
  have hinj : Function.Injective Ψ := by
    intro K K' h
    have h1 : (2 : ℝ) • ((K.1 : Set E) ∩ H) = (2 : ℝ) • ((K'.1 : Set E) ∩ H) :=
      congrArg (fun G : {G : Face ((F : Set E) - (F : Set E)) // (G : Set E).Nonempty} ↦
        ((G.1 : Face _) : Set E)) h
    have h2 : (K.1 : Set E) ∩ H = (K'.1 : Set E) ∩ H := by
      rw [← hhalf' ((K.1 : Set E) ∩ H), h1, hhalf']
    exact Subtype.ext (PolytopeSet.face_eq_of_inter_setOf_eq_eq hP (Or.inl ((hcross K.1).1 K.2))
      (Or.inl ((hcross K'.1).1 K'.2)) h2)
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨G, hGne⟩
    have hG0 : IsFaceOf ((1 / 2 : ℝ) • (G : Set E)) (P ∩ H) := by
      rw [← isFaceOf_image_iff e, hS, himg, hhalf]
      exact G.isFaceOf
    obtain ⟨A, hA, hGA⟩ := PolytopeSet.exists_face_eq_inter_setOf_eq hP hG0 hGne.smul_set
    have hAc := hA.resolve_right fun h ↦ not_forall_eq_zero hP hF hφF A h.1 h.2
    refine ⟨⟨A, (hcross A).2 hAc⟩, Subtype.ext (SetLike.coe_injective ?_)⟩
    change (2 : ℝ) • ((A : Set E) ∩ H) = G
    rw [← hGA, hhalf]
  refine ⟨Equiv.ofBijective Ψ ⟨hinj, hsurj⟩, fun K ↦ ⟨rfl, ?_⟩⟩
  change (Ψ K).1.rank + 1 = K.1.rank
  -- The section face `K ∩ H` of `P ∩ H` and its rank.
  let L : Face (P ∩ H) := ⟨(K.1 : Set E) ∩ H, K.1.isFaceOf.inter_convex hHc⟩
  have hcK := (hcross K.1).1 K.2
  have hKne : (K.1 : Set E).Nonempty := (hne K).mono inter_subset_left
  have h1 : (Ψ K).1.rank = L.rank := by
    rw [Face.rank_eq_of_coe_eq (L := Face.mapAffineEquiv e L)
      (by rw [Face.coe_mapAffineEquiv]; exact (himg _).symm), Face.rank_mapAffineEquiv]
  have h2 : L.rank = finrank ℝ (vectorSpan ℝ ((K.1 : Set E) ∩ H)) + 1 :=
    L.rank_eq_finrank_vectorSpan_add_one (hne K)
  have h3 : K.1.rank = finrank ℝ (vectorSpan ℝ (K.1 : Set E)) + 1 :=
    K.1.rank_eq_finrank_vectorSpan_add_one hKne
  have h4 : finrank ℝ (vectorSpan ℝ ((K.1 : Set E) ∩ H)) + 1 =
      finrank ℝ (vectorSpan ℝ (K.1 : Set E)) :=
    PolytopeSet.finrank_vectorSpan_inter_hyperplane_add_one_of_forall_ne
      (K.1.isFaceOf.polytopeSet hP) hcK
  omega

end CentralAt

end KalaiD5
