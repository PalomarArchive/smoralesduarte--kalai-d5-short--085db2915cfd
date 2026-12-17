module

public import KalaiD5.Basic
public import KalaiD5.Geometry.Face
public import KalaiD5.Hanner.Standard
public import KalaiD5.Short.NoSmallNonHanner

@[expose] public section

/-!
# The main theorems

For a centrally symmetric, full-dimensional polytope `P ⊆ ℝ⁵` with centre `c`:

* `kalai_d5_bound`: `243 ≤ faceCount P`;
* `kalai_d5_equality`: `faceCount P = 243` iff `P - c` is a geometric Hanner polytope (the
  intrinsic `Hanner`);
* `kalai_d5_equality_std`: the same with the standard family, i.e. `P - c` is the image of a
  standard Hanner polytope in `Fin 5 → ℝ` under a linear equivalence. It is derived from
  `kalai_d5_equality` by the agreement lemma `hanner_iff_exists_stdHanner_five`.

These statements restate `Challenge.lean` exactly (checked by `lake comparator`).

Blueprint node `thm:main` (with `thm:target-bound` and `thm:target-equality`); manuscript
`manuscript/kalai_d5_reduced.tex`, L340–L375 for the assembly (the statement is at
L28–L31).

`kalai_d5_bound` and `kalai_d5_equality` are proved. Both proofs first reduce to the centred copy
`P' = (fun x => x - c) '' P`, as in `lem:centre-reduction`: `P'` is rewritten as the image of `P`
under `AffineEquiv.constVAdd ℝ E5 (-c)`, and `PolytopeSet.image`, `FullDim.image`,
`centralAt_zero_image_sub_iff` and `faceCount_image_affineEquiv` transfer the hypotheses to `P'`
(polytope, full-dimensional, centred at `0`) and the face count `s(P') = s(P)`. If `P'` is Hanner,
`faceCount_eq_243_of_hanner` gives `s(P) = 243` (`lem:hanner-243`). Otherwise
`KalaiD5.CentralAt.two_hundred_forty_three_lt_faceCount` (`lem:no-small-non-hanner`, in
`KalaiD5/Short/NoSmallNonHanner.lean`) gives `243 < s(P')`. This yields the bound, and the equality
case: `s(P) = 243` forces `P'` to be Hanner, and conversely a Hanner `P'` has `s(P) = 243`.
-/

namespace KalaiD5

/-- **Kalai's bound in dimension five.** Every centrally symmetric, full-dimensional
polytope `P ⊆ ℝ⁵` with centre `c` has at least `243` nonempty faces, counting `P` itself. -/
theorem kalai_d5_bound (P : Set E5) (c : E5) (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt c P) : 243 ≤ faceCount P := by
  have ht : (fun x => x - c) '' P = AffineEquiv.constVAdd ℝ E5 (-c) '' P := by
    rw [image_sub_eq_neg_vadd]
    simp only [AffineEquiv.constVAdd_apply, Set.image_vadd]
  have hP' : PolytopeSet ((fun x => x - c) '' P) := by
    rw [ht]; exact hP.image (AffineEquiv.constVAdd ℝ E5 (-c)).toAffineMap
  have hfull' : FullDim ((fun x => x - c) '' P) := by
    rw [ht]; exact hfull.image (AffineEquiv.constVAdd ℝ E5 (-c))
  have hc' : CentralAt 0 ((fun x => x - c) '' P) := centralAt_zero_image_sub_iff.2 hc
  have hs : faceCount ((fun x => x - c) '' P) = faceCount P := by
    rw [ht]; exact faceCount_image_affineEquiv _ P
  have h5 : Module.finrank ℝ E5 = 5 := finrank_euclideanSpace_fin
  by_cases hH : Hanner ((fun x => x - c) '' P)
  · exact (faceCount_eq_243_of_hanner P c hH).ge
  · rw [← hs]
    exact (hc'.two_hundred_forty_three_lt_faceCount hP' hfull' h5 hH).le

/-- **Equality case.** For a centrally symmetric,
full-dimensional polytope `P ⊆ ℝ⁵` with centre `c`, `P` has exactly `243` nonempty faces iff the
centred copy `P - c` is a geometric Hanner polytope (intrinsic form `Hanner`). -/
theorem kalai_d5_equality (P : Set E5) (c : E5) (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt c P) : faceCount P = 243 ↔ Hanner ((fun x => x - c) '' P) := by
  have ht : (fun x => x - c) '' P = AffineEquiv.constVAdd ℝ E5 (-c) '' P := by
    rw [image_sub_eq_neg_vadd]
    simp only [AffineEquiv.constVAdd_apply, Set.image_vadd]
  have hP' : PolytopeSet ((fun x => x - c) '' P) := by
    rw [ht]; exact hP.image (AffineEquiv.constVAdd ℝ E5 (-c)).toAffineMap
  have hfull' : FullDim ((fun x => x - c) '' P) := by
    rw [ht]; exact hfull.image (AffineEquiv.constVAdd ℝ E5 (-c))
  have hc' : CentralAt 0 ((fun x => x - c) '' P) := centralAt_zero_image_sub_iff.2 hc
  have hs : faceCount ((fun x => x - c) '' P) = faceCount P := by
    rw [ht]; exact faceCount_image_affineEquiv _ P
  have h5 : Module.finrank ℝ E5 = 5 := finrank_euclideanSpace_fin
  refine ⟨fun h243 ↦ ?_, faceCount_eq_243_of_hanner P c⟩
  by_contra hH
  have hlt := hc'.two_hundred_forty_three_lt_faceCount hP' hfull' h5 hH
  omega

/-- **Equality case, standard form.** For a centrally
symmetric, full-dimensional polytope `P ⊆ ℝ⁵` with centre `c`, `P` has exactly `243` nonempty
faces iff `P - c` is the image of a standard Hanner polytope `H ⊆ ℝ⁵` under an invertible linear
map. The proof derives this from `kalai_d5_equality` by the agreement lemma
`hanner_iff_exists_stdHanner_five`. -/
theorem kalai_d5_equality_std (P : Set E5) (c : E5) (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt c P) :
    faceCount P = 243 ↔ ∃ (e : (Fin 5 → ℝ) ≃ₗ[ℝ] E5) (H : Set (Fin 5 → ℝ)),
      StdHanner 5 H ∧ (fun x => x - c) '' P = e '' H :=
  (kalai_d5_equality P c hP hfull hc).trans hanner_iff_exists_stdHanner_five

end KalaiD5
