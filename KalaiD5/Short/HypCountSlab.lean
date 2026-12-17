module

public import KalaiD5.Short.HypRoofs
public import KalaiD5.Geometry.SlabSectionCount

@[expose] public section

/-!
# The roof count and the count for `t < 1`

Blueprint nodes `lem:hyp-roofs` (c) and `lem:hyp-count-t-lt-one` (chapter `hyperplane.tex`);
manuscript `kalai_d5_reduced.tex` L164–L168.

General setting of `KalaiD5.Short.HypRoofs`, with no new definition and no dimension hypothesis: `Y` is
a real vector space, `Qo : Set Y`, `L : Module.Dual ℝ Y`, `t : ℝ`; `X` is written inline as
`{w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}` and `K` as `Prod.fst '' X`.

* `PolytopeSet.faceCount_add_roofs_le` (`lem:hyp-roofs` (c), `0 < t`):
  `s(K) + ∑_{A off the outer levels} (2 + 2χ₊(A) + 2χ₋(A)) ≤ s(X)`, with the indicator sums written as
  `2 #{A off the outer levels} + 2 #{A crossing 1 - t} + 2 #{A crossing -(1 - t)}`. Faces crossing
  `±(1 - t)` are off the outer levels because `0 < t`, and a face off the outer levels is nonempty.
  By `PolytopeSet.faceCount_eq_add_finsum_thick`, `s(X) = s(K) + ∑_{A thick} (up(A) + low(A))`;
  thick means off the outer levels (`thick_polarFibre_iff`), and `up(A) ≥ 1 + 2χ₊(A)`,
  `low(A) ≥ 1 + 2χ₋(A)` by `PolytopeSet.three_le_natCard_upper_of_crossing`,
  `PolytopeSet.three_le_natCard_lower_of_crossing` (crossing) and
  `PolytopeSet.exists_upper_carried_of_thick`, `PolytopeSet.exists_lower_carried_of_thick` (otherwise).
* `PolytopeSet.faceCount_add_two_mul_faceCount_slab_le` (`lem:hyp-count-t-lt-one`, `0 < t < 1`):
  `s(K) + 2 s(S) + 2 m ≤ s(X)`, where `S = K ∩ {|L| ≤ 1 - t}` and `m` is the number of faces off the outer
  levels that do not meet the closed inner slab. By `PolytopeSet.faceCount_inter_slab` with
  `g = L`, `δ₁ = -(1 - t)`, `δ₂ = 1 - t`, `s(S) = N + #cross₋ + #cross₊` with `N` the number of faces
  meeting the slab; every such face is off the outer levels, so `#off = N + m`, and the claim is the
  previous bound.
-/

open Set

namespace KalaiD5

/-! ### Counting lemmas -/

/-- The count of a subtype of the subtype `{a // T a}` is the count of the corresponding subtype of
`α`, when the predicate implies `T`. -/
theorem natCard_subtype_subtype {α : Type*} {T c : α → Prop} (h : ∀ a, c a → T a) :
    Nat.card {a : {a // T a} // c a.1} = Nat.card {a // c a} :=
  Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype fun {a} ha ↦ h a ha)

/-- If `q ⊆ p`, the count of `p` is the count of `q` plus the count of `p ∧ ¬ q`. -/
theorem natCard_subtype_eq_add {α : Type*} [Finite α] {p q : α → Prop}
    (h : ∀ a, q a → p a) :
    Nat.card {a // p a} = Nat.card {a // q a} + Nat.card {a // p a ∧ ¬ q a} := by
  classical
  have := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter p) q
  rw [Finset.filter_filter, Finset.filter_filter] at this
  have hq : Finset.filter (fun a ↦ p a ∧ q a) Finset.univ = Finset.filter q Finset.univ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ha ↦ ha.2, fun ha ↦ ⟨h a ha, ha⟩⟩
  rw [hq] at this
  rw [← this]

open scoped Classical in
/-- The sum bound: if `f a ≥ 2 + 2 [cp a] + 2 [cm a]` on `{a // T a}` and `cp, cm ⊆ T`, then
`2 #T + 2 #cp + 2 #cm ≤ ∑ f`. -/
private theorem two_mul_natCard_add_le_finsum {α : Type*} [Finite α] {T cp cm : α → Prop}
    (hp : ∀ a, cp a → T a) (hm : ∀ a, cm a → T a) {f : {a // T a} → ℕ}
    (hf : ∀ a : {a // T a}, (2 + 2 * (if cp a.1 then 1 else 0) + 2 * (if cm a.1 then 1 else 0)) ≤
      f a) :
    2 * Nat.card {a // T a} + 2 * Nat.card {a // cp a} + 2 * Nat.card {a // cm a} ≤ ∑ᶠ a, f a := by
  have := Fintype.ofFinite α
  rw [← natCard_subtype_subtype hp, ← natCard_subtype_subtype hm]
  have e0 : Nat.card {a // T a} = ∑ a : {a // T a}, 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones]
  have e1 : Nat.card {a : {a // T a} // cp a.1} = ∑ a : {a // T a}, if cp a.1 then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have e2 : Nat.card {a : {a // T a} // cm a.1} = ∑ a : {a // T a}, if cm a.1 then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [e0, e1, e2, finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ ↦ by simpa [mul_one, add_assoc] using hf a

/-- A type with a nonempty subtype has positive cardinality (`one_le_natCard` of
`KalaiD5.Geometry.ProjectionRoofs` is private). -/
theorem one_le_natCard_subtype {β : Type*} [Finite β] {P : β → Prop} (h : ∃ b, P b) :
    1 ≤ Nat.card {b // P b} := by
  obtain ⟨b, hb⟩ := h
  have : Nonempty {b // P b} := ⟨⟨b, hb⟩⟩
  exact Nat.card_pos

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {Qo : Set Y} {L : Module.Dual ℝ Y} {t : ℝ}

/-- A face crossing the level `1 - t` (with `0 < t`) is off the outer levels. -/
theorem off_of_crossing_upper (ht : 0 < t) {A : Set Y}
    (h : (∃ y ∈ A, L y < 1 - t) ∧ ∃ y ∈ A, 1 - t < L y) :
    (¬ ∀ y ∈ A, L y = 1 + t) ∧ ¬ ∀ y ∈ A, L y = -(1 + t) := by
  obtain ⟨⟨y₁, hy₁, e₁⟩, ⟨y₂, hy₂, e₂⟩⟩ := h
  exact ⟨fun hA ↦ by linarith [hA y₁ hy₁], fun hA ↦ by linarith [hA y₂ hy₂]⟩

/-- A face crossing the level `-(1 - t)` (with `0 < t`) is off the outer levels. -/
theorem off_of_crossing_lower (ht : 0 < t) {A : Set Y}
    (h : (∃ y ∈ A, L y < -(1 - t)) ∧ ∃ y ∈ A, -(1 - t) < L y) :
    (¬ ∀ y ∈ A, L y = 1 + t) ∧ ¬ ∀ y ∈ A, L y = -(1 + t) := by
  obtain ⟨⟨y₁, hy₁, e₁⟩, ⟨y₂, hy₂, e₂⟩⟩ := h
  exact ⟨fun hA ↦ by linarith [hA y₁ hy₁], fun hA ↦ by linarith [hA y₂ hy₂]⟩

/-- A face off the outer levels is nonempty. -/
theorem nonempty_of_off {A : Set Y}
    (h : (¬ ∀ y ∈ A, L y = 1 + t) ∧ ¬ ∀ y ∈ A, L y = -(1 + t)) : A.Nonempty := by
  by_contra hA
  rw [not_nonempty_iff_eq_empty] at hA
  exact h.1 (by simp [hA])

/-- **Lemma `lem:hyp-roofs` (c).** For `0 < t`,
`s(K) + ∑_{A off the outer levels} (2 + 2χ₊(A) + 2χ₋(A)) ≤ s(X)`, the indicator sums written as the
numbers of faces of `K` crossing the levels `1 - t` and `-(1 - t)` of `L`. -/
theorem PolytopeSet.faceCount_add_roofs_le
    (hX : PolytopeSet {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) (ht : 0 < t) :
    faceCount (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1})
      + 2 * Nat.card {A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
            |L w.1 + t * w.2| ≤ 1}) //
          (¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t)}
      + 2 * Nat.card {A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
            |L w.1 + t * w.2| ≤ 1}) //
          (∃ y ∈ (A : Set Y), L y < 1 - t) ∧ ∃ y ∈ (A : Set Y), 1 - t < L y}
      + 2 * Nat.card {A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
            |L w.1 + t * w.2| ≤ 1}) //
          (∃ y ∈ (A : Set Y), L y < -(1 - t)) ∧ ∃ y ∈ (A : Set Y), -(1 - t) < L y}
      ≤ faceCount {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} := by
  classical
  have hK : PolytopeSet (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) :=
    by simpa using hX.image (LinearMap.fst ℝ Y ℝ).toAffineMap
  have := hK.finite_face
  have := hX.finite_face
  rw [hX.faceCount_eq_add_finsum_thick, add_assoc, add_assoc]
  refine Nat.add_le_add_left ?_ _
  -- the thick nonempty faces are exactly the faces off the outer levels
  have hT : ∀ A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}),
      ((A : Set Y).Nonempty ∧ ∃ y ∈ (A : Set Y), ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧
        (y, z₁) ∈ {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} ∧
        (y, z₂) ∈ {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) ↔
      ((¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t)) := fun A ↦
    ⟨fun h ↦ (thick_polarFibre_iff ht A).1 h.2,
      fun h ↦ ⟨nonempty_of_off h, (thick_polarFibre_iff ht A).2 h⟩⟩
  rw [← Nat.card_congr (Equiv.subtypeEquivRight hT), ← add_assoc]
  refine two_mul_natCard_add_le_finsum
    (α := Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}))
    (cp := fun A ↦ (∃ y ∈ (A : Set Y), L y < 1 - t) ∧ ∃ y ∈ (A : Set Y), 1 - t < L y)
    (cm := fun A ↦ (∃ y ∈ (A : Set Y), L y < -(1 - t)) ∧ ∃ y ∈ (A : Set Y), -(1 - t) < L y)
    (T := fun A ↦ (A : Set Y).Nonempty ∧ ∃ y ∈ (A : Set Y),
      ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧
        (y, z₁) ∈ {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} ∧
        (y, z₂) ∈ {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1})
    (fun A hA ↦ (hT A).2 (off_of_crossing_upper ht hA))
    (fun A hA ↦ (hT A).2 (off_of_crossing_lower ht hA)) ?_
  rintro ⟨A, hA⟩
  have hup : 1 + 2 * (if (∃ y ∈ (A : Set Y), L y < 1 - t) ∧ ∃ y ∈ (A : Set Y), 1 - t < L y
      then 1 else 0) ≤ Nat.card {F : Face {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
          |L w.1 + t * w.2| ≤ 1} //
        (F : Set (Y × ℝ)).Nonempty ∧
        (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
          ∀ A' : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}),
            Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (A : Set Y) ⊆ (A' : Set Y)) ∧
        ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ →
          x + μ • ((0 : Y), (1 : ℝ)) ∉
            {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}} := by
    split_ifs with hc
    · simpa using PolytopeSet.three_le_natCard_upper_of_crossing hX ht A hc
    · simpa using one_le_natCard_subtype (hX.exists_upper_carried_of_thick A hA.1 hA.2)
  have hlow : 1 + 2 * (if (∃ y ∈ (A : Set Y), L y < -(1 - t)) ∧ ∃ y ∈ (A : Set Y), -(1 - t) < L y
      then 1 else 0) ≤ Nat.card {F : Face {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
          |L w.1 + t * w.2| ≤ 1} //
        (F : Set (Y × ℝ)).Nonempty ∧
        (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
          ∀ A' : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}),
            Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (A : Set Y) ⊆ (A' : Set Y)) ∧
        ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ →
          x - μ • ((0 : Y), (1 : ℝ)) ∉
            {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}} := by
    split_ifs with hc
    · simpa using PolytopeSet.three_le_natCard_lower_of_crossing hX ht A hc
    · simpa using one_le_natCard_subtype (hX.exists_lower_carried_of_thick A hA.1 hA.2)
  dsimp only
  by_cases hcp : (∃ y ∈ (A : Set Y), L y < 1 - t) ∧ ∃ y ∈ (A : Set Y), 1 - t < L y <;>
    by_cases hcm : (∃ y ∈ (A : Set Y), L y < -(1 - t)) ∧ ∃ y ∈ (A : Set Y), -(1 - t) < L y <;>
    simp only [hcp, hcm, ↓reduceIte] at hup hlow ⊢ <;>
    omega

/-- **Lemma `lem:hyp-count-t-lt-one`.** For `0 < t < 1`, `s(K) + 2 s(S) + 2 m ≤ s(X)`, where
`S = K ∩ {|L| ≤ 1 - t}` and `m` is the number of faces of `K` off the outer levels that do not meet the
closed inner slab (`PolytopeSet.faceCount_inter_slab`: a face meets the slab iff it has a point with
`|L| < 1 - t`, or is nonempty and contained in `{L = -(1 - t)}` or in `{L = 1 - t}`). -/
theorem PolytopeSet.faceCount_add_two_mul_faceCount_slab_le
    (hX : PolytopeSet {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1})
    (ht : 0 < t) (ht1 : t < 1) :
    faceCount (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1})
      + 2 * faceCount (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} ∩
          {y | -(1 - t) ≤ L y ∧ L y ≤ 1 - t})
      + 2 * Nat.card {A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
            |L w.1 + t * w.2| ≤ 1}) //
          ((¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t)) ∧
          ¬ ((∃ y ∈ (A : Set Y), -(1 - t) < L y ∧ L y < 1 - t) ∨
            ((A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = -(1 - t)) ∨
            ((A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 1 - t))}
      ≤ faceCount {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} := by
  have hK : PolytopeSet (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) :=
    by simpa using hX.image (LinearMap.fst ℝ Y ℝ).toAffineMap
  have h1 := PolytopeSet.faceCount_add_roofs_le hX ht
  have h2 := PolytopeSet.faceCount_inter_slab hK (g := L) (δ₁ := -(1 - t)) (δ₂ := 1 - t)
    (by linarith)
  have := hK.finite_face
  -- the faces meeting the slab are off the outer levels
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
  generalize Nat.card {A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧
      |L w.1 + t * w.2| ≤ 1}) //
      (¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t)} = a at h1 h3
  omega

end KalaiD5
