module

public import KalaiD5.Short.HypSlackSlab
public import KalaiD5.Short.HypBound
public import KalaiD5.Geometry.SlabSection
public import KalaiD5.Geometry.VertexFigure

@[expose] public section

/-!
# Tightness at equality for `t < 1`, and the exact count chain at `s(P) = 243`

Blueprint node `lem:hyp-tight` (b) (chapter `hyperplane.tex`); manuscript `kalai_d5_reduced.tex`
L175–L181 ("every inequality is an equality"). Clause (a) of `lem:hyp-tight` is
`CentralAt.polarFibre_hannerIn_of_faceCount_eq`. Clauses (c)–(e) (`t = 1`) are not proved in this file:
clause (c) is `PolytopeSet.kernel_tight_of_faceCount_eq` (`KalaiD5/Short/HypSlackKernel.lean`); clauses (d) and (e) are in `KalaiD5/Short/HypTightKernel.lean`, namely (d)
`PolytopeSet.eq_kernel_coface_pos_of_faceCount_eq`, `PolytopeSet.eq_kernel_coface_neg_of_faceCount_eq`
and `PolytopeSet.finrank_vectorSpan_kernel_cofaces_of_faceCount_eq`, and (e)
`PolytopeSet.kernel_trace_of_faceCount_eq`.

General setting of `KalaiD5.Short.HypSlackSlab`, with no new definition and no dimension hypothesis:
`Y` a real vector space, `Qo : Set Y`, `L : Module.Dual ℝ Y`, `t : ℝ`;
`X = {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}`, `K = Prod.fst '' X` and the slab
`{y | -(1 - t) ≤ L y ∧ L y ≤ 1 - t}` are written inline, as are "off the outer levels", `up`, `low`,
`χ₊`, `χ₋` (exactly as in `PolytopeSet.one_add_two_mul_le_natCard_upper_of_off`).

Results, for `0 < t < 1` and `s(X) = s(K) + 2 s(K ∩ slab)` (an equality in `ℕ`):

* `PolytopeSet.meets_slab_of_off_of_faceCount_eq`: every face off the outer levels meets the closed
  slab (`m = 0`);
* `PolytopeSet.natCard_upper_eq_of_faceCount_eq`, `PolytopeSet.natCard_lower_eq_of_faceCount_eq`:
  `up A = 1 + 2 χ₊ A` and `low A = 1 + 2 χ₋ A` for `A` off the outer levels (`σ₊ = σ₋ = 0`);
* `PolytopeSet.inter_slab_spec_of_off_of_faceCount_eq`: for `A` off the outer levels, `A ∩ slab` is a
  nonempty face of `K ∩ slab` with the same vector span as `A`.

By `PolytopeSet.faceCount_eq_add_slab_add_slack` the hypothesis gives `0 = 2 m + ∑ (σ₊ + σ₋)` with
nonnegative terms (`PolytopeSet.one_add_two_mul_le_natCard_upper_of_off`, `..._lower_of_off`); the
slab section is `PolytopeSet.vectorSpan_inter_slab_eq` (`lem:trace-dim` (b)) and
`IsFaceOf.inter_convex`.

Polar-fibre instantiation (hypotheses of `CentralAt.polarFibre_hannerIn_of_faceCount_eq`, so
`s(P) = 243`), with `QH = (↑)⁻¹' conv (vert P ∩ H)`, `Qo = QH°` and `L = Module.Dual.eval ℝ H a`:

* `CentralAt.polarFibre_faceCount_eq_slab_of_faceCount_eq` (`t < 1`): `s(X) = s(K) + 2 s(K ∩ slab)`;
* `CentralAt.polarFibre_faceCount_eq_ker_of_faceCount_eq` (`t = 1`): `s(X) = s(K) + 6 s(K ∩ ker L)`.

Both from `s(X) = s(P) = 243` (`CentralAt.image_polar_eq_polarFibre`), `s(K) = 81` and
`s(S) = 3 ^ dim S` (`CentralAt.polarFibre_hannerIn_of_faceCount_eq`), with `dim S = 4`
(`CentralAt.polarFibre_inter_abs_le_spec`) resp. `dim S = 3` (`CentralAt.polarFibre_inter_ker_spec`).
-/

open Set Module

namespace KalaiD5

/-- If `2 n + ∑ F = 0` in `ℤ` for a natural number `n` and a finite sum of nonnegative integers,
then `n = 0` and every term vanishes. -/
private theorem eq_zero_of_two_mul_add_finsum_eq_zero {β : Type*} [Finite β] {F : β → ℤ}
    (hF : ∀ b, 0 ≤ F b) {n : ℕ} (h : 2 * (n : ℤ) + ∑ᶠ b, F b = 0) :
    n = 0 ∧ ∀ b, F b = 0 := by
  have := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype] at h
  have hs : 0 ≤ ∑ b, F b := Finset.sum_nonneg fun b _ ↦ hF b
  have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have hs0 : ∑ b, F b = 0 := by linarith
  refine ⟨by omega, fun b ↦ ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hF b).1 hs0 b (Finset.mem_univ b)

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {Qo : Set Y} {L : Module.Dual ℝ Y} {t : ℝ}

open scoped Classical in
/-- The slack vanishes at equality: for `0 < t < 1` and `s(X) = s(K) + 2 s(S)`, there is no face off
the outer levels missing the slab (`m = 0`) and `σ₊ A + σ₋ A = 0` for every face `A` off the outer
levels. -/
private theorem slack_eq_zero_of_faceCount_eq
    (hX : PolytopeSet {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1})
    (ht : 0 < t) (ht1 : t < 1)
    (heq : faceCount {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} =
      faceCount (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1})
      + 2 * faceCount (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} ∩
          {y | -(1 - t) ≤ L y ∧ L y ≤ 1 - t})) :
    Nat.card {A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
            |L w.1 + t * w.2| ≤ 1}) //
          ((¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t)) ∧
          ¬ ((∃ y ∈ (A : Set Y), -(1 - t) < L y ∧ L y < 1 - t) ∨
            ((A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = -(1 - t)) ∨
            ((A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 1 - t))} = 0 ∧
      ∀ A : {A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
            |L w.1 + t * w.2| ≤ 1}) //
            (¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t)},
        ((((Nat.card {F : Face {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} //
              (F : Set (Y × ℝ)).Nonempty ∧
              (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A.1 : Set Y) ∧
                ∀ A' : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
                    |L w.1 + t * w.2| ≤ 1}),
                  Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (A.1 : Set Y) ⊆ (A' : Set Y)) ∧
              ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ →
                x + μ • ((0 : Y), (1 : ℝ)) ∉
                  {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}} : ℕ) : ℤ) - 1 -
            2 * (if (∃ y ∈ (A.1 : Set Y), L y < 1 - t) ∧ ∃ y ∈ (A.1 : Set Y), 1 - t < L y
              then 1 else 0)) +
          (((Nat.card {F : Face {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} //
              (F : Set (Y × ℝ)).Nonempty ∧
              (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A.1 : Set Y) ∧
                ∀ A' : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
                    |L w.1 + t * w.2| ≤ 1}),
                  Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (A.1 : Set Y) ⊆ (A' : Set Y)) ∧
              ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ →
                x - μ • ((0 : Y), (1 : ℝ)) ∉
                  {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}} : ℕ) : ℤ) - 1 -
            2 * (if (∃ y ∈ (A.1 : Set Y), L y < -(1 - t)) ∧ ∃ y ∈ (A.1 : Set Y), -(1 - t) < L y
              then 1 else 0))) = 0 := by
  have hK : PolytopeSet (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) :=
    by simpa using hX.image (LinearMap.fst ℝ Y ℝ).toAffineMap
  have := hK.finite_face
  have h := hX.faceCount_eq_add_slab_add_slack ht ht1
  have heq' := congrArg (Nat.cast : ℕ → ℤ) heq
  push_cast at heq'
  rw [heq'] at h
  refine eq_zero_of_two_mul_add_finsum_eq_zero (fun A ↦ ?_) (by linarith)
  have hup := hX.one_add_two_mul_le_natCard_upper_of_off ht A.1 A.2
  have hlow := hX.one_add_two_mul_le_natCard_lower_of_off ht A.1 A.2
  zify at hup hlow
  linarith

open scoped Classical in
/-- **`lem:hyp-tight` (b), `m = 0`.** For `0 < t < 1` and `s(X) = s(K) + 2 s(K ∩ slab)`, every face
of `K` off the outer levels meets the closed slab `{-(1 - t) ≤ L ≤ 1 - t}`: it has a point strictly
inside, or is nonempty and lies in one of the two boundary levels. -/
theorem PolytopeSet.meets_slab_of_off_of_faceCount_eq
    (hX : PolytopeSet {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1})
    (ht : 0 < t) (ht1 : t < 1)
    (heq : faceCount {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} =
      faceCount (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1})
      + 2 * faceCount (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} ∩
          {y | -(1 - t) ≤ L y ∧ L y ≤ 1 - t}))
    (A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}))
    (hA : (¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t)) :
    (∃ y ∈ (A : Set Y), -(1 - t) < L y ∧ L y < 1 - t) ∨
      ((A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = -(1 - t)) ∨
      ((A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 1 - t) := by
  have hK : PolytopeSet (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) :=
    by simpa using hX.image (LinearMap.fst ℝ Y ℝ).toAffineMap
  have := hK.finite_face
  have h0 := (slack_eq_zero_of_faceCount_eq hX ht ht1 heq).1
  by_contra hm
  exact Nat.card_ne_zero.2 ⟨⟨⟨A, hA, hm⟩⟩, inferInstance⟩ h0

open scoped Classical in
/-- **`lem:hyp-tight` (b), `σ₊ = 0`.** For `0 < t < 1` and `s(X) = s(K) + 2 s(K ∩ slab)`, every face
`A` of `K` off the outer levels carries exactly `1 + 2 χ₊(A)` upper faces of `X`. -/
theorem PolytopeSet.natCard_upper_eq_of_faceCount_eq
    (hX : PolytopeSet {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1})
    (ht : 0 < t) (ht1 : t < 1)
    (heq : faceCount {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} =
      faceCount (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1})
      + 2 * faceCount (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} ∩
          {y | -(1 - t) ≤ L y ∧ L y ≤ 1 - t}))
    (A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}))
    (hA : (¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t)) :
    Nat.card {F : Face {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} //
        (F : Set (Y × ℝ)).Nonempty ∧
        (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
          ∀ A' : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}),
            Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (A : Set Y) ⊆ (A' : Set Y)) ∧
        ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ →
          x + μ • ((0 : Y), (1 : ℝ)) ∉
            {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}} =
      1 + 2 * (if (∃ y ∈ (A : Set Y), L y < 1 - t) ∧ ∃ y ∈ (A : Set Y), 1 - t < L y
        then 1 else 0) := by
  have h0 := (slack_eq_zero_of_faceCount_eq hX ht ht1 heq).2 ⟨A, hA⟩
  have hup := hX.one_add_two_mul_le_natCard_upper_of_off ht A hA
  have hlow := hX.one_add_two_mul_le_natCard_lower_of_off ht A hA
  zify at hup hlow ⊢
  linarith

open scoped Classical in
/-- **`lem:hyp-tight` (b), `σ₋ = 0`.** For `0 < t < 1` and `s(X) = s(K) + 2 s(K ∩ slab)`, every face
`A` of `K` off the outer levels carries exactly `1 + 2 χ₋(A)` lower faces of `X`. -/
theorem PolytopeSet.natCard_lower_eq_of_faceCount_eq
    (hX : PolytopeSet {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1})
    (ht : 0 < t) (ht1 : t < 1)
    (heq : faceCount {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} =
      faceCount (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1})
      + 2 * faceCount (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} ∩
          {y | -(1 - t) ≤ L y ∧ L y ≤ 1 - t}))
    (A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}))
    (hA : (¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t)) :
    Nat.card {F : Face {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} //
        (F : Set (Y × ℝ)).Nonempty ∧
        (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
          ∀ A' : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}),
            Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (A : Set Y) ⊆ (A' : Set Y)) ∧
        ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ →
          x - μ • ((0 : Y), (1 : ℝ)) ∉
            {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}} =
      1 + 2 * (if (∃ y ∈ (A : Set Y), L y < -(1 - t)) ∧ ∃ y ∈ (A : Set Y), -(1 - t) < L y
        then 1 else 0) := by
  have h0 := (slack_eq_zero_of_faceCount_eq hX ht ht1 heq).2 ⟨A, hA⟩
  have hup := hX.one_add_two_mul_le_natCard_upper_of_off ht A hA
  have hlow := hX.one_add_two_mul_le_natCard_lower_of_off ht A hA
  zify at hup hlow ⊢
  linarith

/-- **`lem:hyp-tight` (b), the slab section of a face.** For `0 < t < 1` and
`s(X) = s(K) + 2 s(K ∩ slab)`, for every face `A` of `K` off the outer levels, `A ∩ slab` is a nonempty
face of `K ∩ slab` with the same vector span as `A` (`lem:trace-dim` (b)). -/
theorem PolytopeSet.inter_slab_spec_of_off_of_faceCount_eq
    (hX : PolytopeSet {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1})
    (ht : 0 < t) (ht1 : t < 1)
    (heq : faceCount {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} =
      faceCount (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1})
      + 2 * faceCount (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} ∩
          {y | -(1 - t) ≤ L y ∧ L y ≤ 1 - t}))
    (A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}))
    (hA : (¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t)) :
    IsFaceOf ((A : Set Y) ∩ {y | -(1 - t) ≤ L y ∧ L y ≤ 1 - t})
        (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} ∩
          {y | -(1 - t) ≤ L y ∧ L y ≤ 1 - t}) ∧
      ((A : Set Y) ∩ {y | -(1 - t) ≤ L y ∧ L y ≤ 1 - t}).Nonempty ∧
      vectorSpan ℝ ((A : Set Y) ∩ {y | -(1 - t) ≤ L y ∧ L y ≤ 1 - t}) =
        vectorSpan ℝ (A : Set Y) := by
  have hK : PolytopeSet (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) :=
    by simpa using hX.image (LinearMap.fst ℝ Y ℝ).toAffineMap
  have hAP : PolytopeSet (A : Set Y) := A.isFaceOf.polytopeSet hK
  have hslab : Convex ℝ {y : Y | -(1 - t) ≤ L y ∧ L y ≤ 1 - t} :=
    (convex_halfSpace_ge L.isLinear (-(1 - t))).inter (convex_halfSpace_le L.isLinear (1 - t))
  have hmeet := hX.meets_slab_of_off_of_faceCount_eq ht ht1 heq A hA
  have hne : (A : Set Y).Nonempty := by
    rcases hmeet with ⟨y, hy, -⟩ | ⟨hne, -⟩ | ⟨hne, -⟩
    exacts [⟨y, hy⟩, hne, hne]
  have hspec := hAP.vectorSpan_inter_slab_eq (g := L) hne (by linarith : -(1 - t) < 1 - t) (by
    rcases hmeet with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl fun y hy ↦ h y hy)
    · exact Or.inr (Or.inr fun y hy ↦ h y hy))
  exact ⟨A.isFaceOf.inter_convex hslab, hspec⟩

namespace CentralAt

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {H : Submodule ℝ E}

/-- The two counting inputs at `s(P) = 243`: `s(X) = 243`, `s(K) = 81` and `s(S) = 3 ^ dim S`, where
`X` is the polar fibre of `CentralAt.image_polar_eq_polarFibre` written with
`L = Module.Dual.eval ℝ H a`, `K = π X` (`image_fst_polarFibre`) and
`S = QH° ∩ {|h a| ≤ 1 - t}`. -/
private theorem polarFibre_counts_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) :
    faceCount {w : Module.Dual ℝ H × ℝ |
        w.1 ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
          |w.2| ≤ 1 ∧ |Module.Dual.eval ℝ H a w.1 + t * w.2| ≤ 1} = 243 ∧
      faceCount (Prod.fst '' {w : Module.Dual ℝ H × ℝ |
        w.1 ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
          |w.2| ≤ 1 ∧ |Module.Dual.eval ℝ H a w.1 + t * w.2| ≤ 1}) = 81 ∧
      faceCount (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 - t}) =
        3 ^ finrank ℝ (vectorSpan ℝ (polar (((↑) : H → E) ⁻¹'
          convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
          {h : Module.Dual ℝ H | |h a| ≤ 1 - t})) := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_prod_of_ker_eq hker hp
  have hPhi := hc.image_eq_polarFibreModel hP hfull h5 hH hker hp hp' hMeq ha hΦ
  obtain ⟨-, -, -, hcount⟩ := hc.image_polar_eq_polarFibre hP hfull h5 hker hp hΦ hPhi
  obtain ⟨hK81, hS, -, -⟩ :=
    polarFibre_hannerIn_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha ha0
      h243
  have hK : Prod.fst '' {w : Module.Dual ℝ H × ℝ |
      w.1 ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
        |w.2| ≤ 1 ∧ |Module.Dual.eval ℝ H a w.1 + t * w.2| ≤ 1} =
      polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t} :=
    image_fst_polarFibre ht0
  exact ⟨hcount.trans h243, by rw [hK]; exact hK81, hS⟩

/-- **`lem:hyp-tight`, the exact chain for `t < 1`.** Under the polar-fibre data with `s(P) = 243`
and `t < 1`, the polar fibre `X` (with `Qo = QH°`, `L = Module.Dual.eval ℝ H a`) satisfies
`s(X) = s(K) + 2 s(K ∩ {-(1 - t) ≤ L ≤ 1 - t})`, with `K = π X`: `243 = 81 + 2 * 3 ^ 4`. This is the
hypothesis of `PolytopeSet.meets_slab_of_off_of_faceCount_eq` and its companions. -/
theorem polarFibre_faceCount_eq_slab_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) (hlt : t < 1) :
    faceCount {w : Module.Dual ℝ H × ℝ |
        w.1 ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
          |w.2| ≤ 1 ∧ |Module.Dual.eval ℝ H a w.1 + t * w.2| ≤ 1} =
      faceCount (Prod.fst '' {w : Module.Dual ℝ H × ℝ |
        w.1 ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
          |w.2| ≤ 1 ∧ |Module.Dual.eval ℝ H a w.1 + t * w.2| ≤ 1}) +
        2 * faceCount (Prod.fst '' {w : Module.Dual ℝ H × ℝ |
          w.1 ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
            |w.2| ≤ 1 ∧ |Module.Dual.eval ℝ H a w.1 + t * w.2| ≤ 1} ∩
          {y | -(1 - t) ≤ Module.Dual.eval ℝ H a y ∧ Module.Dual.eval ℝ H a y ≤ 1 - t}) := by
  obtain ⟨hX, hK81, hS⟩ :=
    polarFibre_counts_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha ha0 h243
  have hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4 := by
    rw [hMeq]
    exact ncard_insert_four_le _ _ _ _
  obtain ⟨-, -, -, hS4⟩ :=
    polarFibre_inter_abs_le_spec hP hfull hc h5 hH hM hspan a (c := 1 - t) (by linarith)
  set QH := ((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) with hQH
  have hK : Prod.fst '' {w : Module.Dual ℝ H × ℝ | w.1 ∈ polar QH ∧ |w.2| ≤ 1 ∧
      |Module.Dual.eval ℝ H a w.1 + t * w.2| ≤ 1} = polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} :=
    image_fst_polarFibre ht0
  have hSeq : polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩
      {y | -(1 - t) ≤ Module.Dual.eval ℝ H a y ∧ Module.Dual.eval ℝ H a y ≤ 1 - t} =
      polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t} := by
    ext h
    simp only [mem_inter_iff, mem_ofPred_eq, Module.Dual.eval_apply, abs_le]
    constructor
    · rintro ⟨⟨hh, -⟩, h1, h2⟩
      exact ⟨hh, h1, h2⟩
    · rintro ⟨hh, h1, h2⟩
      exact ⟨⟨hh, by linarith, by linarith⟩, h1, h2⟩
  rw [hK, hSeq, hX, ← hK, hK81, hS, hS4]
  norm_num

/-- **`lem:hyp-tight`, the exact chain for `t = 1`.** Under the polar-fibre data with `s(P) = 243`
and `t = 1`, the polar fibre `X` (with `Qo = QH°`, `L = Module.Dual.eval ℝ H a`) satisfies
`s(X) = s(K) + 6 s(K ∩ ker L)`, with `K = π X`: `243 = 81 + 6 * 3 ^ 3`. -/
theorem polarFibre_faceCount_eq_ker_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) (heq : t = 1) :
    faceCount {w : Module.Dual ℝ H × ℝ |
        w.1 ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
          |w.2| ≤ 1 ∧ |Module.Dual.eval ℝ H a w.1 + t * w.2| ≤ 1} =
      faceCount (Prod.fst '' {w : Module.Dual ℝ H × ℝ |
        w.1 ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
          |w.2| ≤ 1 ∧ |Module.Dual.eval ℝ H a w.1 + t * w.2| ≤ 1}) +
        6 * faceCount (Prod.fst '' {w : Module.Dual ℝ H × ℝ |
          w.1 ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
            |w.2| ≤ 1 ∧ |Module.Dual.eval ℝ H a w.1 + t * w.2| ≤ 1} ∩
          {y | Module.Dual.eval ℝ H a y = 0}) := by
  obtain ⟨hX, hK81, hS⟩ :=
    polarFibre_counts_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha ha0 h243
  have hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4 := by
    rw [hMeq]
    exact ncard_insert_four_le _ _ _ _
  obtain ⟨-, -, -, hS3⟩ :=
    polarFibre_inter_ker_spec hP hfull hc h5 hH hM hspan a ha0 (c := 1 + t) (by linarith)
  set QH := ((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) with hQH
  have hK : Prod.fst '' {w : Module.Dual ℝ H × ℝ | w.1 ∈ polar QH ∧ |w.2| ≤ 1 ∧
      |Module.Dual.eval ℝ H a w.1 + t * w.2| ≤ 1} = polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} :=
    image_fst_polarFibre ht0
  have hSeq : polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩
      {h : Module.Dual ℝ H | h a = 0} = polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t} := by
    ext h
    simp only [mem_inter_iff, mem_ofPred_eq, heq, sub_self, abs_nonpos_iff]
    constructor
    · rintro ⟨⟨hh, -⟩, h0⟩
      exact ⟨hh, h0⟩
    · rintro ⟨hh, h0⟩
      exact ⟨⟨hh, by rw [h0, abs_zero]; norm_num⟩, h0⟩
  have hSeq' : polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩
      {y | Module.Dual.eval ℝ H a y = 0} = polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t} :=
    hSeq
  rw [hSeq] at hS3
  rw [hK, hSeq', hX, ← hK, hK81, hS, hS3]
  norm_num

end CentralAt

end KalaiD5
