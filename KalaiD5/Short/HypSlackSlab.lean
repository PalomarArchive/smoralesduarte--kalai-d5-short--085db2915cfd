module

public import KalaiD5.Short.HypCountSlab

@[expose] public section

/-!
# The counts with their slack, the case `t < 1`, and the identity `(†)`

Blueprint node `lem:hyp-slack` (a) (chapter `hyperplane.tex`); manuscript `kalai_d5_reduced.tex`
L164–L176. Clause (b) (`t = 1`) is not proved in this file; it is in `KalaiD5/Short/HypSlackKernel.lean`: `PolytopeSet.faceCount_eq_add_ker_add_slack` and `PolytopeSet.kernel_slack_nonneg`.

General setting of `KalaiD5.Short.HypCountSlab`, with no new definition and no dimension hypothesis:
`Y` is a real vector space, `Qo : Set Y`, `L : Module.Dual ℝ Y`, `t : ℝ`; `X` is written inline as
`{w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}` and `K` as `Prod.fst '' X`. Notation, all
written inline:

* `off A` is `(¬ ∀ y ∈ A, L y = 1 + t) ∧ ¬ ∀ y ∈ A, L y = -(1 + t)` (`A` is off the outer levels);
* `up A`, `low A` are the numbers of nonempty faces of `X` carried by the face `A` of `K` that are upper
  (`x + μ • (0, 1) ∉ X` for `μ > 0`), resp. lower, as in `PolytopeSet.faceCount_eq_add_finsum_thick`;
* `χ₊ A` is `1` if `A` has points with `L < 1 - t` and with `L > 1 - t`, and `0` otherwise; `χ₋ A` is
  the same at the level `-(1 - t)` (classical decidability).

Results (`0 < t`):

* `PolytopeSet.faceCount_eq_add_finsum_off`: the identity `(†)`,
  `s(X) = s(K) + ∑_{A off} (up A + low A)`. By `PolytopeSet.faceCount_eq_add_finsum_thick`, with the
  index type rewritten by `thick_polarFibre_iff` (a face off the outer levels is nonempty,
  `nonempty_of_off`).
* `PolytopeSet.one_add_two_mul_le_natCard_upper_of_off`,
  `PolytopeSet.one_add_two_mul_le_natCard_lower_of_off`: `1 + 2 χ₊ A ≤ up A` and `1 + 2 χ₋ A ≤ low A`
  for `A` off (the blueprint's `σ± ≥ 0`), by `PolytopeSet.three_le_natCard_upper_of_crossing`,
  `PolytopeSet.three_le_natCard_lower_of_crossing` when `A` crosses the level, and by
  `PolytopeSet.exists_upper_carried_of_thick`, `PolytopeSet.exists_lower_carried_of_thick` otherwise.
* `PolytopeSet.faceCount_eq_add_slab_add_slack` (`t < 1`): in `ℤ`,
  `s(X) = s(K) + 2 s(S) + 2 m + ∑_{A off} (σ₊ A + σ₋ A)`, where `S = K ∩ {|L| ≤ 1 - t}` and `m` is
  the number of faces off the outer levels not meeting the closed inner slab. By the identity `(†)`,
  `PolytopeSet.faceCount_inter_slab` (`g = L`, `δ₁ = -(1 - t)`, `δ₂ = 1 - t`: `s(S) = N + #cross₋ +
  #cross₊`) and `#off = N + m`, since a face meeting the slab or crossing `±(1 - t)` is off the outer
  levels.
-/

open Set

namespace KalaiD5

/-- The sum of `2 + 2 [cp] + 2 [cm] + σ₊ + σ₋` over the faces off the outer levels, in `ℤ`:
the identity behind `PolytopeSet.faceCount_eq_add_slab_add_slack`, for an abstract finite type. -/
private theorem natCast_finsum_add_eq {α : Type*} [Finite α] {off cp cm : α → Prop}
    [DecidablePred cp] [DecidablePred cm]
    (hp : ∀ a, cp a → off a) (hm : ∀ a, cm a → off a) (up low : α → ℕ) :
    ((∑ᶠ A : {a // off a}, (up A.1 + low A.1) : ℕ) : ℤ) =
      2 * Nat.card {a // off a} + 2 * Nat.card {a // cp a} + 2 * Nat.card {a // cm a} +
        ∑ᶠ A : {a // off a}, (((up A.1 : ℤ) - 1 - 2 * (if cp A.1 then 1 else 0)) +
          ((low A.1 : ℤ) - 1 - 2 * (if cm A.1 then 1 else 0))) := by
  classical
  have := Fintype.ofFinite α
  rw [← natCard_subtype_subtype hp, ← natCard_subtype_subtype hm]
  have e0 : Nat.card {a // off a} = ∑ a : {a // off a}, 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones]
  have e1 : Nat.card {a : {a // off a} // cp a.1} = ∑ a : {a // off a}, if cp a.1 then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have e2 : Nat.card {a : {a // off a} // cm a.1} = ∑ a : {a // off a}, if cm a.1 then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [e0, e1, e2, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {Qo : Set Y} {L : Module.Dual ℝ Y} {t : ℝ}

/-- **The identity `(†)` of `lem:hyp-slack`.** For `0 < t`,
`s(X) = s(K) + ∑_{A off the outer levels} (up(A) + low(A))`: an identity, not only an inequality. -/
theorem PolytopeSet.faceCount_eq_add_finsum_off
    (hX : PolytopeSet {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) (ht : 0 < t) :
    faceCount {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} =
      faceCount (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) +
        ∑ᶠ A : {A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
            |L w.1 + t * w.2| ≤ 1}) //
            (¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t)},
          (Nat.card {F : Face {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} //
              (F : Set (Y × ℝ)).Nonempty ∧
              (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A.1 : Set Y) ∧
                ∀ A' : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
                    |L w.1 + t * w.2| ≤ 1}),
                  Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (A.1 : Set Y) ⊆ (A' : Set Y)) ∧
              ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ →
                x + μ • ((0 : Y), (1 : ℝ)) ∉
                  {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}} +
            Nat.card {F : Face {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} //
              (F : Set (Y × ℝ)).Nonempty ∧
              (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A.1 : Set Y) ∧
                ∀ A' : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
                    |L w.1 + t * w.2| ≤ 1}),
                  Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (A.1 : Set Y) ⊆ (A' : Set Y)) ∧
              ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ →
                x - μ • ((0 : Y), (1 : ℝ)) ∉
                  {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}}) := by
  rw [hX.faceCount_eq_add_finsum_thick]
  congr 1
  have hT : ∀ A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}),
      ((A : Set Y).Nonempty ∧ ∃ y ∈ (A : Set Y), ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧
        (y, z₁) ∈ {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} ∧
        (y, z₂) ∈ {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) ↔
      ((¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t)) := fun A ↦
    ⟨fun h ↦ (thick_polarFibre_iff ht A).1 h.2,
      fun h ↦ ⟨nonempty_of_off h, (thick_polarFibre_iff ht A).2 h⟩⟩
  exact finsum_comp_equiv (Equiv.subtypeEquivRight hT)
    (f := fun B ↦ (Nat.card {F : Face {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
            |L w.1 + t * w.2| ≤ 1} //
              (F : Set (Y × ℝ)).Nonempty ∧
              (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (B.1 : Set Y) ∧
                ∀ A' : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
                    |L w.1 + t * w.2| ≤ 1}),
                  Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (B.1 : Set Y) ⊆ (A' : Set Y)) ∧
              ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ →
                x + μ • ((0 : Y), (1 : ℝ)) ∉
                  {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}} +
            Nat.card {F : Face {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} //
              (F : Set (Y × ℝ)).Nonempty ∧
              (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (B.1 : Set Y) ∧
                ∀ A' : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
                    |L w.1 + t * w.2| ≤ 1}),
                  Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (B.1 : Set Y) ⊆ (A' : Set Y)) ∧
              ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ →
                x - μ • ((0 : Y), (1 : ℝ)) ∉
                  {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}}))

open scoped Classical in
/-- **`lem:hyp-slack`, `σ₊ ≥ 0`.** For `0 < t` and a face `A` of `K` off the outer levels,
`1 + 2 χ₊(A) ≤ up(A)`. -/
theorem PolytopeSet.one_add_two_mul_le_natCard_upper_of_off
    (hX : PolytopeSet {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) (ht : 0 < t)
    (A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}))
    (hA : (¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t)) :
    1 + 2 * (if (∃ y ∈ (A : Set Y), L y < 1 - t) ∧ ∃ y ∈ (A : Set Y), 1 - t < L y
        then 1 else 0) ≤
      Nat.card {F : Face {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} //
        (F : Set (Y × ℝ)).Nonempty ∧
        (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
          ∀ A' : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}),
            Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (A : Set Y) ⊆ (A' : Set Y)) ∧
        ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ →
          x + μ • ((0 : Y), (1 : ℝ)) ∉
            {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}} := by
  have := hX.finite_face
  split_ifs with hc
  · simpa using PolytopeSet.three_le_natCard_upper_of_crossing hX ht A hc
  · simpa using one_le_natCard_subtype
      (hX.exists_upper_carried_of_thick A (nonempty_of_off hA) ((thick_polarFibre_iff ht A).2 hA))

open scoped Classical in
/-- **`lem:hyp-slack`, `σ₋ ≥ 0`.** For `0 < t` and a face `A` of `K` off the outer levels,
`1 + 2 χ₋(A) ≤ low(A)`. -/
theorem PolytopeSet.one_add_two_mul_le_natCard_lower_of_off
    (hX : PolytopeSet {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) (ht : 0 < t)
    (A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}))
    (hA : (¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t)) :
    1 + 2 * (if (∃ y ∈ (A : Set Y), L y < -(1 - t)) ∧ ∃ y ∈ (A : Set Y), -(1 - t) < L y
        then 1 else 0) ≤
      Nat.card {F : Face {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} //
        (F : Set (Y × ℝ)).Nonempty ∧
        (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
          ∀ A' : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}),
            Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (A : Set Y) ⊆ (A' : Set Y)) ∧
        ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ →
          x - μ • ((0 : Y), (1 : ℝ)) ∉
            {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}} := by
  have := hX.finite_face
  split_ifs with hc
  · simpa using PolytopeSet.three_le_natCard_lower_of_crossing hX ht A hc
  · simpa using one_le_natCard_subtype
      (hX.exists_lower_carried_of_thick A (nonempty_of_off hA) ((thick_polarFibre_iff ht A).2 hA))

open scoped Classical in
/-- **`lem:hyp-slack` (a).** For `0 < t < 1`, in `ℤ`,
`s(X) = s(K) + 2 s(S) + 2 m + ∑_{A off the outer levels} (σ₊(A) + σ₋(A))`, where
`σ₊ = up - 1 - 2χ₊`, `σ₋ = low - 1 - 2χ₋`, `S = K ∩ {|L| ≤ 1 - t}` and `m` is the number of faces off the
outer levels that do not meet the closed inner slab (as in
`PolytopeSet.faceCount_add_two_mul_faceCount_slab_le`). -/
theorem PolytopeSet.faceCount_eq_add_slab_add_slack
    (hX : PolytopeSet {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1})
    (ht : 0 < t) (ht1 : t < 1) :
    (faceCount {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} : ℤ) =
      faceCount (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1})
      + 2 * faceCount (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} ∩
          {y | -(1 - t) ≤ L y ∧ L y ≤ 1 - t})
      + 2 * Nat.card {A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
            |L w.1 + t * w.2| ≤ 1}) //
          ((¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t)) ∧
          ¬ ((∃ y ∈ (A : Set Y), -(1 - t) < L y ∧ L y < 1 - t) ∨
            ((A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = -(1 - t)) ∨
            ((A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 1 - t))}
      + ∑ᶠ A : {A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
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
              then 1 else 0))) := by
  have hK : PolytopeSet (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) :=
    by simpa using hX.image (LinearMap.fst ℝ Y ℝ).toAffineMap
  have := hK.finite_face
  have h1 := congrArg (Nat.cast : ℕ → ℤ) (hX.faceCount_eq_add_finsum_off ht)
  have h2 := PolytopeSet.faceCount_inter_slab hK (g := L) (δ₁ := -(1 - t)) (δ₂ := 1 - t)
    (by linarith)
  have h3 := natCard_subtype_eq_add (α := Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
        |L w.1 + t * w.2| ≤ 1}))
    (p := fun A ↦ (¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t))
    (q := fun A ↦ (∃ y ∈ (A : Set Y), -(1 - t) < L y ∧ L y < 1 - t) ∨
          ((A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = -(1 - t)) ∨
          ((A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 1 - t)) (by
    rintro A (⟨y, hy, h₁, h₂⟩ | ⟨⟨y, hy⟩, h⟩ | ⟨⟨y, hy⟩, h⟩)
    · exact ⟨fun h ↦ by linarith [h y hy], fun h ↦ by linarith [h y hy]⟩
    · exact ⟨fun h' ↦ by linarith [h' y hy, h y hy], fun h' ↦ by linarith [h' y hy, h y hy]⟩
    · exact ⟨fun h' ↦ by linarith [h' y hy, h y hy], fun h' ↦ by linarith [h' y hy, h y hy]⟩)
  have h4 := natCast_finsum_add_eq
    (α := Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}))
    (off := fun A ↦ (¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t))
    (cp := fun A ↦ (∃ y ∈ (A : Set Y), L y < 1 - t) ∧ ∃ y ∈ (A : Set Y), 1 - t < L y)
    (cm := fun A ↦ (∃ y ∈ (A : Set Y), L y < -(1 - t)) ∧ ∃ y ∈ (A : Set Y), -(1 - t) < L y)
    (fun A hA ↦ off_of_crossing_upper ht hA) (fun A hA ↦ off_of_crossing_lower ht hA)
    (fun A ↦ Nat.card {F : Face {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} //
              (F : Set (Y × ℝ)).Nonempty ∧
              (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
                ∀ A' : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
                    |L w.1 + t * w.2| ≤ 1}),
                  Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (A : Set Y) ⊆ (A' : Set Y)) ∧
              ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ →
                x + μ • ((0 : Y), (1 : ℝ)) ∉
                  {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}})
    (fun A ↦ Nat.card {F : Face {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} //
              (F : Set (Y × ℝ)).Nonempty ∧
              (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
                ∀ A' : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
                    |L w.1 + t * w.2| ≤ 1}),
                  Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (A : Set Y) ⊆ (A' : Set Y)) ∧
              ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ →
                x - μ • ((0 : Y), (1 : ℝ)) ∉
                  {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}})
  beta_reduce at h4
  rw [Nat.cast_add, h4] at h1
  generalize Nat.card {A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
      |L w.1 + t * w.2| ≤ 1}) //
      (¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t)} = a at h1 h3
  have h2' := congrArg (Nat.cast : ℕ → ℤ) h2
  have h3' := congrArg (Nat.cast : ℕ → ℤ) h3
  push_cast at h2' h3'
  linarith

end KalaiD5
