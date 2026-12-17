module

public import KalaiD5.Hanner.Structure
public import KalaiD5.Geometry.FaceStructure
public import KalaiD5.Geometry.IndependentFaces
public import KalaiD5.Geometry.IndependentSum
public import KalaiD5.Geometry.VertexRemoval
public import KalaiD5.Geometry.VertexStar

@[expose] public section

/-!
# Centrally symmetric faces of Hanner polytopes

Blueprint node `lem:hanner-facts` (d) (`blueprint/src/chapters/incidence.tex`;
manuscript L36–L38): a centrally symmetric face `K` of a Hanner polytope is Hanner
after centring. Two ingredients and the induction:

* **Step 1** (`hannerIn_span_sub_of_rank_le_two`): a nonempty face `K` of a polytope with
  `rank K ≤ 2` that is centrally symmetric about `c` satisfies
  `HannerIn (span (K - c)) (K - c)`, where `K - c` is the image `(fun x => x - c) '' K`
  (the library form of `P - c`, see `image_sub_eq_neg_vadd`). For `rank K = 1`, `K = {c}`; for
  `rank K = 2`, `K = [x, y]` is centred at the midpoint, so `K - c = [-u, u]`.
* **Step 2** (`HannerIn.inter_eq_empty_or_inter_eq_empty_of_centralAt`): a face `K` of
  `conv (A ∪ B)`, with `A`, `B` Hanner in disjoint subspaces, which avoids `0`, has rank at least
  three and is centrally symmetric about `c`, misses `A` or misses `B`. Otherwise cross pairs
  of nonzero vertices are edges, which forces the centre `c` into both disjoint subspaces.
* **Step 3** (`HannerIn.hannerIn_span_sub_of_centralAt`, clause (d); set form
  `HannerIn.hannerIn_span_sub_of_isFaceOf`): induction on the derivation of `HannerIn U A`,
  for all faces `K` and centres `c` at once. `zero`, `interval`: Step 1 (`Face.rank_le`).
  `prod`: the face is `A' + B'` (`IsFaceOf.exists_eq_add_of_disjoint`), each summand is centred
  by uniqueness of the decomposition (`injective_coprod_subtype_of_disjoint`), and the constructor
  `prod` applies. `freeSum`: the whole polytope has centre `0` (`CentralAt.unique`); a proper face
  avoids `0` (`CentralAt.eq_of_center_mem`) and is covered by Step 1 or, by Step 2 and
  `IsFaceOf.eq_convexHull_union_inter`, is a face of one summand.

No dimension hypothesis; `E` is an arbitrary real vector space.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Step 1: faces of rank at most two -/

/-- The segment `[x, y]` is centrally symmetric about its midpoint. -/
private theorem centralAt_midpoint_segment (x y : E) :
    CentralAt (midpoint ℝ x y) (segment ℝ x y) := by
  intro z hz
  have h := image_segment ℝ (AffineEquiv.pointReflection ℝ (midpoint ℝ x y)).toAffineMap x y
  rw [AffineEquiv.coe_toAffineMap, AffineEquiv.pointReflection_midpoint_left,
    AffineEquiv.pointReflection_midpoint_right] at h
  have h' : AffineEquiv.pointReflection ℝ (midpoint ℝ x y) '' segment ℝ x y = segment ℝ x y :=
    h.trans (segment_symm ℝ y x)
  rw [← h']
  exact ⟨z, hz, rfl⟩

/-- **Step 1.** A nonempty face `K` of a polytope with `rank K ≤ 2` that is centrally symmetric
about `c` is, after centring, a Hanner polytope in its linear span. -/
theorem hannerIn_span_sub_of_rank_le_two {X : Set E} (hX : PolytopeSet X) (K : Face X)
    (hne : (K : Set E).Nonempty) (hrk : K.rank ≤ 2) {c : E} (hc : CentralAt c (K : Set E)) :
    HannerIn (Submodule.span ℝ ((fun x => x - c) '' (K : Set E)))
      ((fun x => x - c) '' (K : Set E)) := by
  refine hannerIn_span_iff.1 ?_
  have hpos := K.rank_eq_finrank_vectorSpan_add_one hne
  have hcK : c ∈ (K : Set E) := hc.center_mem K.isFaceOf.convex hne
  by_cases h1 : K.rank = 1
  · obtain ⟨v, -, hv⟩ := (Face.rank_eq_one_iff hX K).1 h1
    rw [hv] at hcK ⊢
    rw [mem_singleton_iff] at hcK
    subst hcK
    simpa using ⟨⊥, HannerIn.zero⟩
  · have h2 : K.rank = 2 := by omega
    obtain ⟨x, -, y, -, hxy, hK⟩ := (Face.rank_eq_two_iff hX K).1 h2
    have hcm : c = midpoint ℝ x y := by
      have hpoly : PolytopeSet (segment ℝ x y) := hK ▸ K.isFaceOf.polytopeSet hX
      rw [hK] at hc hne
      exact hc.unique hpoly hne (centralAt_midpoint_segment x y)
    set u : E := (1 / 2 : ℝ) • (y - x) with hu
    have hu0 : u ≠ 0 := by
      rw [hu]
      exact smul_ne_zero (by norm_num) (sub_ne_zero.2 hxy.symm)
    have hxc : x - c = -u := by
      rw [hcm, hu, midpoint_eq_smul_add]
      simp only [invOf_eq_inv]
      module
    have hyc : y - c = u := by
      rw [hcm, hu, midpoint_eq_smul_add]
      simp only [invOf_eq_inv]
      module
    have himg : (fun z => z - c) '' (K : Set E) = segment ℝ (-u) u := by
      have h := segment_translate_image ℝ (-c) x y
      have e : (fun z : E => z - c) = fun z => -c + z := by
        funext z; rw [sub_eq_neg_add]
      rw [hK, e, h, ← sub_eq_neg_add, ← sub_eq_neg_add, hxc, hyc]
    rw [himg]
    exact ⟨_, HannerIn.interval hu0⟩

/-! ### Step 2: a symmetric join lies in one summand -/

section Join

variable {V W : Submodule ℝ E} {A B K : Set E} {c : E}

/-- The point reflection in `c` as an affine map. -/
private abbrev reflMap (c : E) : E →ᵃ[ℝ] E := (AffineEquiv.pointReflection ℝ c).toAffineMap

/-- The reflection of `a` in `c` is `2c - a`, so `c` is the midpoint of `a` and its reflection. -/
private theorem midpoint_reflMap (c a : E) : midpoint ℝ a (reflMap c a) = c := by
  simp only [reflMap, AffineEquiv.coe_toAffineMap, AffineEquiv.pointReflection_apply, vsub_eq_sub,
    vadd_eq_add, midpoint_eq_smul_add, invOf_eq_inv]
  module

/-- The core of Step 2 (iii): if a face `K` of `conv (A ∪ B)` avoiding `0`, of dimension at least
two and centred at `c`, contains nonzero vertices `a` of `A` and `b` of `B`, then `c ∈ V`. -/
private theorem centre_mem_left (hA : HannerIn V A) (hB : HannerIn W B) (hVW : Disjoint V W)
    (hK : IsFaceOf K (convexHull ℝ (A ∪ B))) (h0 : (0 : E) ∉ K) (hc : CentralAt c K)
    (hdim : 2 ≤ finrank ℝ (vectorSpan ℝ K)) {a b : E} (haK : a ∈ K)
    (haA : a ∈ Set.extremePoints ℝ A) (hbK : b ∈ K) (hbB : b ∈ Set.extremePoints ℝ B) :
    c ∈ V := by
  have ha0 : a ≠ 0 := fun h => h0 (h ▸ haK)
  have hb0 : b ≠ 0 := fun h => h0 (h ▸ hbK)
  set C := convexHull ℝ (A ∪ B) with hCdef
  have hAC : A ⊆ C := (subset_union_left).trans (subset_convexHull ℝ _)
  have hBC : B ⊆ C := (subset_union_right).trans (subset_convexHull ℝ _)
  have cross : ∀ {a' b' : E}, a' ∈ Set.extremePoints ℝ A → b' ∈ Set.extremePoints ℝ B →
      a' ≠ 0 → b' ≠ 0 → IsEdge C a' b' := fun ha' hb' ha0' hb0' =>
    isEdge_convexHull_union_of_disjoint hVW hA.polytopeSet hB.polytopeSet hA.subset hB.subset
      hA.zero_mem hB.zero_mem ha' hb' ha0' hb0'
  -- `a` is a vertex of `C`
  have haC : a ∈ Set.extremePoints ℝ C := (cross haA hbB ha0 hb0).symm.mem_extremePoints_right
  -- the reflection `a* = 2c - a` is a vertex of `K`, hence of `C`
  set a' : E := reflMap c a with ha'
  have ha'K : a' ∈ K := hc a haK
  have ha'V : a' ∈ Set.extremePoints ℝ K := by
    have h := extremePoints_image_of_injective (reflMap c)
      (AffineEquiv.pointReflection ℝ c).injective K
    have himg : reflMap c '' K = K := hc.image_eq
    rw [himg] at h
    rw [h]
    exact ⟨a, hK.extremePoints_eq ▸ ⟨haK, haC⟩, rfl⟩
  have ha'C : a' ∈ Set.extremePoints ℝ C := (hK.extremePoints_eq ▸ ha'V).2
  have ha'AB : a' ∈ A ∪ B := extremePoints_convexHull_subset ha'C
  have ha'0 : a' ≠ 0 := fun h => h0 (h ▸ ha'K)
  have ha'A : a' ∈ A := by
    rcases ha'AB with h | h
    · exact h
    · exfalso
      have hb'B : a' ∈ Set.extremePoints ℝ B :=
        inter_extremePoints_subset_extremePoints_of_subset hBC ⟨h, ha'C⟩
      have hedge := cross haA hb'B ha0 ha'0
      obtain ⟨-, hseg⟩ := isEdge_iff_isFaceOf_segment.1 hedge
      have hsubK : segment ℝ a a' ⊆ K := hK.convex.segment_subset haK ha'K
      have hseg' : IsFaceOf (segment ℝ a a') K := hseg.of_subset hK hsubK
      have hcseg : c ∈ segment ℝ a a' := midpoint_reflMap c a ▸ midpoint_mem_segment a a'
      have hEq : segment ℝ a a' = K := hc.eq_of_center_mem hseg' hcseg
      rw [← hEq, vectorSpan_segment] at hdim
      have h1 : finrank ℝ (ℝ ∙ (a' -ᵥ a)) ≤ 1 :=
        (finrank_span_le_card ({a' -ᵥ a} : Set E)).trans (by simp)
      omega
  have haV : a ∈ V := hA.subset haA.1
  have ha'V' : a' ∈ V := hA.subset ha'A
  have hcmid : c = (1 / 2 : ℝ) • (a + a') := by
    simp only [ha', reflMap, AffineEquiv.coe_toAffineMap, AffineEquiv.pointReflection_apply,
      vsub_eq_sub, vadd_eq_add]
    module
  rw [hcmid]
  exact V.smul_mem _ (V.add_mem haV ha'V')

end Join

/-- **Step 2.** Let `A`, `B` be Hanner polytopes in disjoint subspaces `V`, `W` and `K` a face of
`conv (A ∪ B)` with `0 ∉ K`, `rank K ≥ 3` (dimension at least two) that is centrally symmetric
about `c`. Then `K` misses `A` or misses `B`. -/
theorem HannerIn.inter_eq_empty_or_inter_eq_empty_of_centralAt {V W : Submodule ℝ E}
    {A B : Set E} (hA : HannerIn V A) (hB : HannerIn W B) (hVW : Disjoint V W)
    (K : Face (convexHull ℝ (A ∪ B))) (h0 : (0 : E) ∉ (K : Set E)) (hrk : 3 ≤ K.rank) {c : E}
    (hc : CentralAt c (K : Set E)) : (K : Set E) ∩ A = ∅ ∨ (K : Set E) ∩ B = ∅ := by
  by_contra hcon
  rw [not_or, ← Ne, ← Ne, ← nonempty_iff_ne_empty, ← nonempty_iff_ne_empty] at hcon
  obtain ⟨⟨_, hKA⟩, ⟨_, hKB⟩⟩ := hcon
  have hAC : A ⊆ convexHull ℝ (A ∪ B) := (subset_union_left).trans (subset_convexHull ℝ _)
  have hBC : B ⊆ convexHull ℝ (A ∪ B) := (subset_union_right).trans (subset_convexHull ℝ _)
  -- vertices of `A` and `B` lying in `K`
  have hfa := K.isFaceOf.inter_of_subset hA.polytopeSet.convex hAC
  have hfb := K.isFaceOf.inter_of_subset hB.polytopeSet.convex hBC
  obtain ⟨a, ha⟩ := (hfa.polytopeSet hA.polytopeSet).extremePoints_nonempty ⟨_, hKA⟩
  obtain ⟨b, hb⟩ := (hfb.polytopeSet hB.polytopeSet).extremePoints_nonempty ⟨_, hKB⟩
  rw [hfa.extremePoints_eq] at ha
  rw [hfb.extremePoints_eq] at hb
  have hne : (K : Set E).Nonempty := ⟨a, ha.1.1⟩
  have hdim : 2 ≤ finrank ℝ (vectorSpan ℝ (K : Set E)) := by
    have := K.rank_eq_finrank_vectorSpan_add_one hne
    omega
  have hcV : c ∈ V :=
    centre_mem_left hA hB hVW K.isFaceOf h0 hc hdim ha.1.1 ha.2 hb.1.1 hb.2
  have hK' : IsFaceOf (K : Set E) (convexHull ℝ (B ∪ A)) := by
    have e : convexHull ℝ (B ∪ A) = convexHull ℝ (A ∪ B) := by rw [union_comm]
    rw [e]; exact K.isFaceOf
  have hcW : c ∈ W :=
    centre_mem_left hB hA hVW.symm hK' h0 hc hdim hb.1.1 hb.2 ha.1.1 ha.2
  have hc0 : c = 0 := by
    have : c ∈ V ⊓ W := ⟨hcV, hcW⟩
    rwa [hVW.eq_bot, Submodule.mem_bot] at this
  exact h0 (hc0 ▸ hc.center_mem K.isFaceOf.convex hne)

/-! ### Step 3: induction on the derivation -/

section Induction

open Pointwise

variable {V W : Submodule ℝ E}

/-- The vector span of a Hanner polytope spanning `V` is `V`. -/
private theorem vectorSpan_eq_of_hannerIn {A : Set E} (h : HannerIn V A) : vectorSpan ℝ A = V := by
  rw [← direction_affineSpan, h.affineSpan_eq, Submodule.toAffineSubspace_direction]

/-- Uniqueness of the decomposition in a sum of disjoint subspaces: `v + w = v' + w'` with
`v, v' ∈ V` and `w, w' ∈ W` forces `v = v'` and `w = w'` (`injective_coprod_subtype_of_disjoint`). -/
private theorem eq_and_eq_of_add_eq_add (hVW : Disjoint V W) {v v' w w' : E} (hv : v ∈ V)
    (hv' : v' ∈ V) (hw : w ∈ W) (hw' : w' ∈ W) (h : v + w = v' + w') : v = v' ∧ w = w' := by
  have := injective_coprod_subtype_of_disjoint hVW
    (a₁ := ((⟨v, hv⟩ : V), (⟨w, hw⟩ : W))) (a₂ := (⟨v', hv'⟩, ⟨w', hw'⟩)) (by simpa using h)
  simpa using this

/-- The `prod` step: if `A' + B'` (with `A' ⊆ V`, `B' ⊆ W`, `V`, `W` disjoint) is centrally
symmetric about `a₀ + b₀` with `a₀ ∈ A'` and `b₀ ∈ B'`, then `A'` is centrally symmetric about `a₀`:
the reflection of `a + b₀` is `(2a₀ - a) + b₀`, and its decomposition in `A' + B'` is unique. -/
private theorem centralAt_left_of_add (hVW : Disjoint V W) {A' B' : Set E} (hAV : A' ⊆ V)
    (hBW : B' ⊆ W) {a₀ b₀ : E} (ha₀ : a₀ ∈ A') (hb₀ : b₀ ∈ B')
    (hc : CentralAt (a₀ + b₀) (A' + B')) : CentralAt a₀ A' := by
  intro a ha
  obtain ⟨a'', ha'', b'', hb'', he⟩ := hc (a + b₀) (add_mem_add ha hb₀)
  have hrefl : AffineEquiv.pointReflection ℝ (a₀ + b₀) (a + b₀) =
      AffineEquiv.pointReflection ℝ a₀ a + b₀ := by
    simp only [AffineEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
    abel
  have hrV : AffineEquiv.pointReflection ℝ a₀ a ∈ V := by
    simp only [AffineEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
    exact V.add_mem (V.sub_mem (hAV ha₀) (hAV ha)) (hAV ha₀)
  rw [hrefl] at he
  rw [← (eq_and_eq_of_add_eq_add hVW (hAV ha'') hrV (hBW hb'') (hBW hb₀) he).1]
  exact ha''

omit [Module ℝ E] in
/-- Centring a sum at `a₀ + b₀` centres the summands at `a₀` and `b₀`:
`(A' + B') - (a₀ + b₀) = (A' - a₀) + (B' - b₀)`. -/
private theorem image_sub_add_eq (A' B' : Set E) (a₀ b₀ : E) :
    (fun x => x - (a₀ + b₀)) '' (A' + B') =
      (fun x => x - a₀) '' A' + (fun x => x - b₀) '' B' := by
  ext z
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    refine ⟨a - a₀, ⟨a, ha, rfl⟩, b - b₀, ⟨b, hb, rfl⟩, ?_⟩
    show (a - a₀) + (b - b₀) = a + b - (a₀ + b₀)
    abel
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a + b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
    show a + b - (a₀ + b₀) = (a - a₀) + (b - b₀)
    abel

/-- The linear span of `A' - a₀`, for `a₀ ∈ A' ⊆ V`, lies in `V`. -/
private theorem span_image_sub_le {A' : Set E} (hAV : A' ⊆ V) {a₀ : E} (ha₀ : a₀ ∈ A') :
    Submodule.span ℝ ((fun x => x - a₀) '' A') ≤ V :=
  Submodule.span_le.2 (by rintro _ ⟨a, ha, rfl⟩; exact V.sub_mem (hAV ha) (hAV ha₀))

end Induction

open Pointwise in
/-- **Clause (d), set form.** If `HannerIn U X`, then every nonempty face `K` of `X` that is
centrally symmetric about `c` satisfies `HannerIn (span (K - c)) (K - c)`. Induction on the
derivation of `HannerIn U X`, for all `K` and `c` at once (blueprint Step 3):
* `zero`, `interval`: every face has rank at most two (`Face.rank_le`); Step 1.
* `prod`: the face splits as `A' + B'` (`IsFaceOf.exists_eq_add_of_disjoint`), the centre as
  `a₀ + b₀`, each summand is centred (uniqueness of the decomposition), and the induction
  hypotheses combine by the constructor `prod`.
* `freeSum`: the whole polytope is centred at `0` (`CentralAt.unique`); a proper face avoids `0`
  (`CentralAt.eq_of_center_mem`); of rank at most two it is covered by Step 1, and of rank at
  least three it lies in one summand (Step 2 and `IsFaceOf.eq_convexHull_union_inter`), where the
  induction hypothesis applies. -/
theorem HannerIn.hannerIn_span_sub_of_isFaceOf {U : Submodule ℝ E} {X : Set E}
    (h : HannerIn U X) :
    ∀ K : Set E, IsFaceOf K X → K.Nonempty → ∀ c : E, CentralAt c K →
      HannerIn (Submodule.span ℝ ((fun x => x - c) '' K)) ((fun x => x - c) '' K) := by
  induction h with
  | zero =>
    intro K hK hne c hc
    have hX := (HannerIn.zero (E := E)).polytopeSet
    refine hannerIn_span_sub_of_rank_le_two hX ⟨K, hK⟩ hne ?_ hc
    have hle := Face.rank_le hX ⟨K, hK⟩
    rw [vectorSpan_eq_of_hannerIn (HannerIn.zero (E := E)), finrank_bot] at hle
    omega
  | interval hv =>
    intro K hK hne c hc
    have hI := HannerIn.interval hv
    refine hannerIn_span_sub_of_rank_le_two hI.polytopeSet ⟨K, hK⟩ hne ?_ hc
    have hle := Face.rank_le hI.polytopeSet ⟨K, hK⟩
    rw [vectorSpan_eq_of_hannerIn hI, finrank_span_singleton hv] at hle
    omega
  | @prod V W A B hA hB hVW ihA ihB =>
    intro K hK hne c hc
    obtain ⟨A', B', hA', hB', rfl⟩ := hK.exists_eq_add_of_disjoint hVW hA.subset hB.subset
    obtain ⟨a₀, ha₀, b₀, hb₀, rfl⟩ := hc.center_mem hK.convex hne
    have hAV : A' ⊆ V := hA'.isExtreme.subset.trans hA.subset
    have hBW : B' ⊆ W := hB'.isExtreme.subset.trans hB.subset
    have hcA : CentralAt a₀ A' := centralAt_left_of_add hVW hAV hBW ha₀ hb₀ hc
    have hcB : CentralAt b₀ B' :=
      centralAt_left_of_add hVW.symm hBW hAV hb₀ ha₀ (by rw [add_comm B' A', add_comm b₀ a₀]; exact hc)
    have hdisj := hVW.mono (span_image_sub_le hAV ha₀) (span_image_sub_le hBW hb₀)
    rw [image_sub_add_eq]
    exact hannerIn_span_iff.1
      ⟨_, (ihA A' hA' ⟨a₀, ha₀⟩ a₀ hcA).prod (ihB B' hB' ⟨b₀, hb₀⟩ b₀ hcB) hdisj⟩
  | @freeSum V W A B hA hB hVW ihA ihB =>
    intro K hK hne c hc
    have hC := HannerIn.freeSum hA hB hVW
    by_cases hKC : K = convexHull ℝ (A ∪ B)
    · subst hKC
      obtain rfl : c = 0 := hc.unique hC.polytopeSet hne hC.centralAt
      have himg : (fun x => x - (0 : E)) '' convexHull ℝ (A ∪ B) = convexHull ℝ (A ∪ B) := by
        simp
      rw [himg]
      exact hannerIn_span_iff.1 ⟨_, hC⟩
    have h0 : (0 : E) ∉ K := fun h0 => hKC (hC.centralAt.eq_of_center_mem hK h0)
    let KF : Face (convexHull ℝ (A ∪ B)) := ⟨K, hK⟩
    by_cases hrk : KF.rank ≤ 2
    · exact hannerIn_span_sub_of_rank_le_two hC.polytopeSet KF hne hrk hc
    have hrk3 : 3 ≤ KF.rank := by omega
    have hKeq : K = convexHull ℝ ((K ∩ A) ∪ (K ∩ B)) :=
      hK.eq_convexHull_union_inter hA.polytopeSet hB.polytopeSet
    have hAC : A ⊆ convexHull ℝ (A ∪ B) := subset_union_left.trans (subset_convexHull ℝ _)
    have hBC : B ⊆ convexHull ℝ (A ∪ B) := subset_union_right.trans (subset_convexHull ℝ _)
    rcases hA.inter_eq_empty_or_inter_eq_empty_of_centralAt hB hVW KF h0 hrk3 hc with hKA | hKB
    · -- `K` misses `A`, so `K = conv (K ∩ B)` is a face of `B`
      have hKA' : K ∩ A = ∅ := hKA
      have hsub : K ⊆ B := by
        rw [hKA', empty_union] at hKeq
        rw [hKeq]
        exact convexHull_min inter_subset_right hB.polytopeSet.convex
      have hface : IsFaceOf K B := by
        simpa [inter_eq_left.2 hsub] using hK.inter_of_subset hB.polytopeSet.convex hBC
      exact ihB K hface hne c hc
    · -- `K` misses `B`, so `K = conv (K ∩ A)` is a face of `A`
      have hKB' : K ∩ B = ∅ := hKB
      have hsub : K ⊆ A := by
        rw [hKB', union_empty] at hKeq
        rw [hKeq]
        exact convexHull_min inter_subset_right hA.polytopeSet.convex
      have hface : IsFaceOf K A := by
        simpa [inter_eq_left.2 hsub] using hK.inter_of_subset hA.polytopeSet.convex hAC
      exact ihA K hface hne c hc

/-- **Clause (d) of `lem:hanner-facts`.** A nonempty face `K` of a Hanner polytope `A` that is
centrally symmetric about `c` is, after centring, a Hanner polytope in its linear span:
`HannerIn (span (K - c)) (K - c)`, where `K - c` is the image `(fun x => x - c) '' K`. -/
theorem HannerIn.hannerIn_span_sub_of_centralAt {U : Submodule ℝ E} {A : Set E}
    (h : HannerIn U A) (K : Face A) (hne : (K : Set E).Nonempty) {c : E}
    (hc : CentralAt c (K : Set E)) :
    HannerIn (Submodule.span ℝ ((fun x => x - c) '' (K : Set E)))
      ((fun x => x - c) '' (K : Set E)) :=
  h.hannerIn_span_sub_of_isFaceOf K K.isFaceOf hne c hc

end KalaiD5
