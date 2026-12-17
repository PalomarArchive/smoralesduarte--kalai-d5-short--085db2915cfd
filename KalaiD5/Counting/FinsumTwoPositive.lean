module

public import Mathlib

@[expose] public section

/-!
# A finite sum of `{0, 1}`-valued integers that is at least two has two positive terms

Generic helper for blueprint node `lem:antipodal-stress` (c) (manuscript `kalai_d5_reduced.tex`
L115–L122): if every term of a finite sum of integers lies in `{0, 1}` and the sum is at least `2`,
then two distinct indices have value `1`.
-/

namespace KalaiD5

/-- If `f : ι → ℤ` takes values in `{0, 1}` on a finite type and `2 ≤ ∑ᶠ i, f i`, then two distinct
indices `i ≠ j` have `f i = 1` and `f j = 1`. -/
theorem exists_ne_eq_one_of_two_le_finsum {ι : Type*} [Finite ι] (f : ι → ℤ) (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ 1) (h2 : 2 ≤ ∑ᶠ i, f i) : ∃ i j, i ≠ j ∧ f i = 1 ∧ f j = 1 := by
  classical
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype] at h2
  by_contra hcon
  have hsub : ∀ i j, f i = 1 → f j = 1 → i = j := fun i j hi hj ↦ by
    by_contra hij
    exact hcon ⟨i, j, hij, hi, hj⟩
  by_cases hex : ∃ i, f i = 1
  · obtain ⟨i, hi⟩ := hex
    have : ∑ j, f j = f i := Finset.sum_eq_single i (fun j _ hj ↦ by
      have := h0 j
      have := h1 j
      have : f j ≠ 1 := fun h ↦ hj (hsub j i h hi)
      omega) (fun h ↦ absurd (Finset.mem_univ i) h)
    omega
  · have hex' : ∀ i, f i ≠ 1 := fun i hi ↦ hex ⟨i, hi⟩
    have : ∑ j, f j = 0 := Finset.sum_eq_zero fun j _ ↦ by
      have := h0 j
      have := h1 j
      have := hex' j
      omega
    omega

end KalaiD5
