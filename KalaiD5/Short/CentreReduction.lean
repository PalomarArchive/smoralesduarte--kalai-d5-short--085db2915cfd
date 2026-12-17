module

public import KalaiD5.Basic
public import KalaiD5.Geometry.Polar
public import KalaiD5.Geometry.AffineTransport
public import KalaiD5.Hanner.Structure

@[expose] public section

/-!
# Centre reduction

Blueprint node `lem:centre-reduction`; manuscript `kalai_d5_reduced.tex` L28–L31, L41.

* `CentralAt.zero_mem_interior`: for a full-dimensional polytope `P` in a finite-dimensional normed
  real vector space with `CentralAt 0 P`, the origin lies in the topological interior of `P`. (No
  dimension-five hypothesis.)
* `CentralAt.centre_reduction`: for `P ⊆ E5` full-dimensional, polytope, centrally symmetric about
  `c`, the centred copy `P' = (fun x => x - c) '' P` satisfies clauses (a), (b) of the lemma, plus
  `finrank ℝ E5 = 5` and the core-point form of "`0` is interior".

No new definitions.
-/

open Set
open scoped Pointwise

namespace KalaiD5

section Interior

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A full-dimensional polytope centrally symmetric about `0` contains `0` in its topological
interior. -/
theorem CentralAt.zero_mem_interior {P : Set V} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) : (0 : V) ∈ interior P := by
  have hconv : Convex ℝ P := hP.convex
  obtain ⟨p, hp⟩ : (interior P).Nonempty :=
    hconv.interior_nonempty_iff_affineSpan_eq_top.2 hfull
  have hneg : ∀ x ∈ P, -x ∈ P := fun x hx => by
    simpa [Equiv.pointReflection_apply] using hc x hx
  have hnegp : -p ∈ interior P := by
    have himg : (Homeomorph.neg V) '' P = P :=
      Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hneg x hx)
        fun x hx => ⟨-x, hneg x hx, by simp⟩
    have := (Homeomorph.neg V).image_interior P
    rw [himg] at this
    exact this ▸ ⟨p, hp, rfl⟩
  have hmid := hconv.interior.add_smul_sub_mem hp hnegp (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  convert hmid using 1
  module

end Interior

/-- **Centre reduction** (`lem:centre-reduction`). For a full-dimensional polytope `P ⊆ ℝ⁵`
centrally symmetric about `c`, the centred copy `P' = P - c` is a full-dimensional polytope with
`P' = -P'`, `0` is a core point and a topological interior point of `P'`, `P'` has the same number
of nonempty faces as `P`, and `finrank ℝ E5 = 5`. -/
theorem CentralAt.centre_reduction (P : Set E5) (c : E5) (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt c P) :
    PolytopeSet ((fun x => x - c) '' P) ∧ FullDim ((fun x => x - c) '' P) ∧
      CentralAt 0 ((fun x => x - c) '' P) ∧
      (fun x => -x) '' ((fun x => x - c) '' P) = (fun x => x - c) '' P ∧
      (∀ x : E5, ∃ t : ℝ, 0 < t ∧ t • x ∈ (fun x => x - c) '' P) ∧
      (0 : E5) ∈ interior ((fun x => x - c) '' P) ∧
      faceCount ((fun x => x - c) '' P) = faceCount P ∧ Module.finrank ℝ E5 = 5 := by
  have ht : (fun x => x - c) '' P = AffineEquiv.constVAdd ℝ E5 (-c) '' P := by
    rw [image_sub_eq_neg_vadd]
    simp only [AffineEquiv.constVAdd_apply, Set.image_vadd]
  have hP' : PolytopeSet ((fun x => x - c) '' P) := by
    rw [ht]; exact hP.image (AffineEquiv.constVAdd ℝ E5 (-c)).toAffineMap
  have hfull' : FullDim ((fun x => x - c) '' P) := by
    rw [ht]; exact hfull.image (AffineEquiv.constVAdd ℝ E5 (-c))
  have hc' : CentralAt 0 ((fun x => x - c) '' P) := centralAt_zero_image_sub_iff.2 hc
  have himg : (fun x : E5 => -x) '' ((fun x => x - c) '' P) = (fun x => x - c) '' P := by
    have h := hc'.image_eq
    have hf : ⇑(AffineEquiv.pointReflection ℝ (0 : E5)) = fun x => -x := by
      funext x; simp [Equiv.pointReflection_apply]
    rwa [hf] at h
  refine ⟨hP', hfull', hc', himg, hc'.core_zero hP' hfull',
    CentralAt.zero_mem_interior hP' hfull' hc', ?_, finrank_euclideanSpace_fin⟩
  rw [ht]; exact faceCount_image_affineEquiv _ P

end KalaiD5
