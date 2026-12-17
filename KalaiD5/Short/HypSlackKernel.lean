module

public import KalaiD5.Short.HypSlackSlab
public import KalaiD5.Short.HypCountKernel
public import KalaiD5.Geometry.HyperplaneSection

@[expose] public section

/-!
# The count for `t = 1` with its slack, and tightness for `t = 1`

Blueprint nodes `lem:hyp-slack` (b) and `lem:hyp-tight` (c) (chapter `hyperplane.tex`); manuscript
`kalai_d5_reduced.tex` L170–L176.

General setting of `KalaiD5.Short.HypSlackSlab` and `KalaiD5.Short.HypCountKernel`, with no new
definition and no dimension hypothesis: `Y` is a real vector space, `Qo : Set Y`,
`L : Module.Dual ℝ Y`, `t : ℝ`. The local notations below are purely syntactic abbreviations (they
expand to the inline terms of `PolytopeSet.faceCount_eq_add_finsum_off` and
`PolytopeSet.one_add_two_mul_le_natCard_upper_of_off`):

* `𝐗` is `{w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}` and `𝐊` is `Prod.fst '' 𝐗`;
* `off[A]` is `(¬ ∀ y ∈ A, L y = 1 + t) ∧ ¬ ∀ y ∈ A, L y = -(1 + t)` (off the outer levels);
* `up[A]`, `low[A]` are the numbers of nonempty upper, resp. lower, faces of `𝐗` carried by `A`;
* `wt[A]` is `(up[A] : ℤ) + (low[A] : ℤ)`, the blueprint's `w(A)`.

For a face `A` of `K`, `𝒞` is "`A` has a point with `L < 0` and a point with `L > 0`" and `𝒵` is
"`A` is nonempty and `L = 0` on `A`" (written inline). The cofaces `cp B`, `cm B` of `B ∈ 𝒵` are given
with exactly the first two conjuncts of `PolytopeSet.exists_kernel_cofaces`; their injectivity and
the disjointness of their ranges are derived here from those conjuncts. `ℛ` is the set of faces
off the outer levels in none of `𝒞`, `𝒵`, `range cp`, `range cm`.

* `PolytopeSet.faceCount_eq_add_ker_add_slack` (`lem:hyp-slack` (b)): for `t = 1`, in `ℤ`,
  `s(X) = s(K) + 6 s(K ∩ ker L) + ∑_𝒞 (w - 6) + ∑_𝒵 (w - 2) + ∑_{B ∈ 𝒵} ((w(B⁺) - 2) + (w(B⁻) - 2))
  + ∑_ℛ w`. From the identity `(†)` (`PolytopeSet.faceCount_eq_add_finsum_off`) and
  `s(K ∩ ker L) = #𝒞 + #𝒵` (`PolytopeSet.faceCount_inter_setOf_eq`): the faces off the outer levels
  are the disjoint union of `𝒞`, `𝒵`, `range cp`, `range cm`, `ℛ`.
* `PolytopeSet.kernel_slack_nonneg`: every summand is `≥ 0`, and `w ≥ 2` on `ℛ`
  (`PolytopeSet.three_le_natCard_upper_of_crossing`, `…_lower_of_crossing` at the bend levels
  `±(1 - t) = 0` for `𝒞`; `PolytopeSet.exists_upper_carried_of_thick`,
  `PolytopeSet.exists_lower_carried_of_thick` for the other faces, which are thick by
  `thick_polarFibre_iff`).
* `PolytopeSet.kernel_tight_of_faceCount_eq` (`lem:hyp-tight` (c)): if moreover
  `s(X) = s(K) + 6 s(K ∩ ker L)`, then `ℛ = ∅`, `w = 6` on `𝒞`, `w = 2` on `𝒵` and on the cofaces,
  and every face off the outer levels meets `ker L`.
-/

open Set

namespace KalaiD5

/-! ### Splitting a sum along the five families -/

/-- On a finite type, a sum over the elements satisfying `off` splits along the pairwise disjoint
families `C`, `Z`, `range cp`, `range cm` (with `cp`, `cm` injective) and the rest `R`, after
subtracting `6` on `C` and `2` on `Z`, `range cp`, `range cm`. -/
private theorem finsum_off_eq_add {α : Type*} [Finite α] {off C Z : α → Prop} (f : α → ℤ)
    (cp cm : {a // Z a} → α) (hcpi : Function.Injective cp) (hcmi : Function.Injective cm)
    (hC : ∀ a, C a → off a) (hZ : ∀ a, Z a → off a) (hP : ∀ B, off (cp B))
    (hM : ∀ B, off (cm B)) (hCZ : ∀ a, C a → ¬ Z a) (hCP : ∀ B, ¬ C (cp B))
    (hCM : ∀ B, ¬ C (cm B)) (hZP : ∀ B, ¬ Z (cp B)) (hZM : ∀ B, ¬ Z (cm B))
    (hPM : ∀ B B', cp B ≠ cm B') :
    ∑ᶠ a : {a // off a}, f a.1 =
      6 * ((Nat.card {a // C a} : ℤ) + Nat.card {a // Z a}) +
        ∑ᶠ a : {a // C a}, (f a.1 - 6) + ∑ᶠ a : {a // Z a}, (f a.1 - 2) +
        ∑ᶠ B : {a // Z a}, ((f (cp B) - 2) + (f (cm B) - 2)) +
        ∑ᶠ a : {a // off a ∧ ¬ C a ∧ ¬ Z a ∧ (∀ B, cp B ≠ a) ∧ ∀ B, cm B ≠ a}, f a.1 := by
  classical
  have := Fintype.ofFinite α
  have e : ∀ (p : α → Prop) (g : α → ℤ),
      ∑ᶠ a : {a // p a}, g a.1 = ∑ a ∈ Finset.univ.filter p, g a := fun p g ↦ by
    rw [finsum_eq_sum_of_fintype]
    exact (Finset.sum_subtype _ (fun x ↦ by simp) g).symm
  have ec : ∀ p : α → Prop, (Nat.card {a // p a} : ℤ) = (Finset.univ.filter p).card := fun p ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set Cs := Finset.univ.filter C with hCs
  set Zs := Finset.univ.filter Z with hZs
  set Ps := Finset.univ.image cp
  set Ms := Finset.univ.image cm
  set Rs := Finset.univ.filter fun a ↦ off a ∧ ¬ C a ∧ ¬ Z a ∧ (∀ B, cp B ≠ a) ∧ ∀ B, cm B ≠ a
    with hRs
  have eB : ∑ᶠ B : {a // Z a}, ((f (cp B) - 2) + (f (cm B) - 2)) =
      ∑ a ∈ Ps, f a + ∑ a ∈ Ms, f a - 4 * Zs.card := by
    rw [finsum_eq_sum_of_fintype, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_image (fun _ _ _ _ h ↦ hcpi h),
      Finset.sum_image (fun _ _ _ _ h ↦ hcmi h)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_subtype, nsmul_eq_mul]
    ring
  have hsplit : Finset.univ.filter off = Cs ∪ Zs ∪ Ps ∪ Ms ∪ Rs := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      Cs, Zs, Ps, Ms, Rs]
    constructor
    · intro ha
      by_cases h1 : C a
      · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      by_cases h2 : Z a
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      by_cases h3 : ∃ B, cp B = a
      · exact Or.inl (Or.inl (Or.inr h3))
      by_cases h4 : ∃ B, cm B = a
      · exact Or.inl (Or.inr h4)
      push Not at h3 h4
      exact Or.inr ⟨ha, h1, h2, h3, h4⟩
    · rintro ((((h | h) | ⟨B, rfl⟩) | ⟨B, rfl⟩) | h)
      · exact hC a h
      · exact hZ a h
      · exact hP B
      · exact hM B
      · exact h.1
  have d1 : Disjoint Cs Zs := Finset.disjoint_left.2 fun a ha ha' ↦
    hCZ a (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 ha').2
  have d2 : Disjoint (Cs ∪ Zs) Ps := Finset.disjoint_left.2 fun a ha ha' ↦ by
    obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 ha'
    rcases Finset.mem_union.1 ha with h | h
    · exact hCP B (Finset.mem_filter.1 h).2
    · exact hZP B (Finset.mem_filter.1 h).2
  have d3 : Disjoint (Cs ∪ Zs ∪ Ps) Ms := Finset.disjoint_left.2 fun a ha ha' ↦ by
    obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 ha'
    rcases Finset.mem_union.1 ha with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact hCM B (Finset.mem_filter.1 h).2
      · exact hZM B (Finset.mem_filter.1 h).2
    · obtain ⟨B', -, hB'⟩ := Finset.mem_image.1 h
      exact hPM B' B hB'
  have d4 : Disjoint (Cs ∪ Zs ∪ Ps ∪ Ms) Rs := Finset.disjoint_left.2 fun a ha ha' ↦ by
    obtain ⟨-, h1, h2, h3, h4⟩ := (Finset.mem_filter.1 ha').2
    rcases Finset.mem_union.1 ha with h | h
    · rcases Finset.mem_union.1 h with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact h1 (Finset.mem_filter.1 h).2
        · exact h2 (Finset.mem_filter.1 h).2
      · obtain ⟨B, -, hB⟩ := Finset.mem_image.1 h
        exact h3 B hB
    · obtain ⟨B, -, hB⟩ := Finset.mem_image.1 h
      exact h4 B hB
  have hR : ∑ᶠ a : {a // off a ∧ ¬ C a ∧ ¬ Z a ∧ (∀ B, cp B ≠ a) ∧ ∀ B, cm B ≠ a}, f a.1 =
      ∑ x ∈ Rs, f x := by
    rw [e _ f, hRs]
    congr
  rw [e off f, e C (fun a ↦ f a - 6), e Z (fun a ↦ f a - 2), hR, eB, ec C, ec Z, hsplit,
    Finset.sum_union d4, Finset.sum_union d3, Finset.sum_union d2, Finset.sum_union d1,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← hCs, ← hZs]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-! ### The setting -/

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {Qo : Set Y} {L : Module.Dual ℝ Y} {t : ℝ}

/- Local notations: syntactic abbreviations only, expanding to the inline terms of
`KalaiD5.Short.HypSlackSlab`. Hygiene is off so that they refer to the section variables
`Y`, `Qo`, `L`, `t`. -/

-- The polar-fibre polytope `X`.
set_option hygiene false in
local notation "𝐗" => {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}

-- Its projection `K = π '' X`.
set_option hygiene false in
local notation "𝐊" => Prod.fst '' 𝐗

-- `A` is off the outer levels `{L = ±(1 + t)}`.
set_option hygiene false in
local notation "off[" A "]" =>
  (¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t)

-- `up(A)`: the number of nonempty upper faces of `X` carried by `A`.
set_option hygiene false in
local notation "up[" A "]" =>
  Nat.card {F : Face 𝐗 // (F : Set (Y × ℝ)).Nonempty ∧
    (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
      ∀ A' : Face 𝐊, Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (A : Set Y) ⊆ (A' : Set Y)) ∧
    ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ → x + μ • ((0 : Y), (1 : ℝ)) ∉ 𝐗}

-- `low(A)`: the number of nonempty lower faces of `X` carried by `A`.
set_option hygiene false in
local notation "low[" A "]" =>
  Nat.card {F : Face 𝐗 // (F : Set (Y × ℝ)).Nonempty ∧
    (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
      ∀ A' : Face 𝐊, Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (A : Set Y) ⊆ (A' : Set Y)) ∧
    ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ → x - μ • ((0 : Y), (1 : ℝ)) ∉ 𝐗}

-- `w(A) = up(A) + low(A)` in `ℤ`.
set_option hygiene false in
local notation "wt[" A "]" => ((up[A] : ℕ) : ℤ) + ((low[A] : ℕ) : ℤ)

/-! ### Elementary facts -/

/-- A face off the outer levels has `w ≥ 2` (for `0 < t`): it is thick, so `up ≥ 1` and
`low ≥ 1`. -/
private theorem two_le_wt_of_off (hX : PolytopeSet 𝐗) (ht : 0 < t) (A : Face 𝐊) (hA : off[A]) :
    (2 : ℤ) ≤ wt[A] := by
  have := hX.finite_face
  have h1 := one_le_natCard_subtype
    (hX.exists_upper_carried_of_thick A (nonempty_of_off hA) ((thick_polarFibre_iff ht A).2 hA))
  have h2 := one_le_natCard_subtype
    (hX.exists_lower_carried_of_thick A (nonempty_of_off hA) ((thick_polarFibre_iff ht A).2 hA))
  omega

/-- For `t = 1`, a face with a point where `L < 0` and a point where `L > 0` has `w ≥ 6`: it crosses
both bend levels `±(1 - t) = 0`. -/
private theorem six_le_wt_of_cross (hX : PolytopeSet 𝐗) (ht : t = 1) (A : Face 𝐊)
    (hA : (∃ y ∈ (A : Set Y), L y < 0) ∧ ∃ y ∈ (A : Set Y), 0 < L y) : (6 : ℤ) ≤ wt[A] := by
  subst ht
  obtain ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩ := hA
  have h1 := hX.three_le_natCard_upper_of_crossing one_pos A
    ⟨⟨x, hx, by simpa using hxl⟩, ⟨y, hy, by simpa using hyl⟩⟩
  have h2 := hX.three_le_natCard_lower_of_crossing one_pos A
    ⟨⟨x, hx, by simpa using hxl⟩, ⟨y, hy, by simpa using hyl⟩⟩
  omega

/-- For `t = 1`, a face with a point in `ker L` is off the outer levels. -/
private theorem off_of_mem_ker (ht : t = 1) {A : Set Y} {y : Y} (hy : y ∈ A) (h0 : L y = 0) :
    (¬ ∀ y ∈ A, L y = 1 + t) ∧ ¬ ∀ y ∈ A, L y = -(1 + t) := by
  subst ht
  exact ⟨fun h ↦ by linarith [h y hy], fun h ↦ by linarith [h y hy]⟩

/-- A point of `B` lies in the coface `G` when `G ∩ ker L = B`. -/
private theorem mem_of_inter_eq {G B : Set Y} (h : G ∩ {y | L y = 0} = B) {y : Y} (hy : y ∈ B) :
    y ∈ G ∧ L y = 0 := by
  rw [← h] at hy
  exact hy

/-! ### The count with its slack -/

/-- **`lem:hyp-slack` (b).** For `t = 1`, with cofaces `cp B ⊇ B`, `cm B ⊇ B` of the faces
`B ∈ 𝒵` as in `PolytopeSet.exists_kernel_cofaces` (`cp B ∩ ker L = B`, `L ≥ 0` on `cp B` with a point
where `L > 0`; `cm B` likewise with the opposite sign), in `ℤ`:
`s(X) = s(K) + 6 s(K ∩ ker L) + ∑_{𝒞} (w - 6) + ∑_{𝒵} (w - 2) + ∑_{B ∈ 𝒵} ((w(cp B) - 2) +
(w(cm B) - 2)) + ∑_{ℛ} w`, where `𝒞` are the faces with points of both strict signs of `L`, `𝒵` the
nonempty faces inside `ker L`, and `ℛ` the faces off the outer levels in none of `𝒞`, `𝒵`,
`range cp`, `range cm`. -/
theorem PolytopeSet.faceCount_eq_add_ker_add_slack (hX : PolytopeSet 𝐗) (ht : t = 1)
    (cp cm : {A : Face 𝐊 // (A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0} → Face 𝐊)
    (hcp : ∀ B, (cp B : Set Y) ∩ {y | L y = 0} = (B.1 : Set Y) ∧
      (∀ y ∈ (cp B : Set Y), 0 ≤ L y) ∧ ∃ y ∈ (cp B : Set Y), 0 < L y)
    (hcm : ∀ B, (cm B : Set Y) ∩ {y | L y = 0} = (B.1 : Set Y) ∧
      (∀ y ∈ (cm B : Set Y), L y ≤ 0) ∧ ∃ y ∈ (cm B : Set Y), L y < 0) :
    (faceCount 𝐗 : ℤ) = faceCount 𝐊 + 6 * faceCount (𝐊 ∩ {y | L y = 0}) +
      ∑ᶠ A : {A : Face 𝐊 // (∃ y ∈ (A : Set Y), L y < 0) ∧ ∃ y ∈ (A : Set Y), 0 < L y},
        (wt[A.1] - 6) +
      ∑ᶠ A : {A : Face 𝐊 // (A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0}, (wt[A.1] - 2) +
      ∑ᶠ B : {A : Face 𝐊 // (A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0},
        ((wt[cp B] - 2) + (wt[cm B] - 2)) +
      ∑ᶠ A : {A : Face 𝐊 // off[A] ∧
          ¬ ((∃ y ∈ (A : Set Y), L y < 0) ∧ ∃ y ∈ (A : Set Y), 0 < L y) ∧
          ¬ ((A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0) ∧
          (∀ B, cp B ≠ A) ∧ ∀ B, cm B ≠ A},
        wt[A.1] := by
  have hK : PolytopeSet 𝐊 := by simpa using hX.image (LinearMap.fst ℝ Y ℝ).toAffineMap
  have := hK.finite_face
  have ht0 : 0 < t := by rw [ht]; exact one_pos
  have h1 := congrArg (Nat.cast : ℕ → ℤ) (hX.faceCount_eq_add_finsum_off ht0)
  rw [Nat.cast_add, Nat.cast_finsum] at h1
  push_cast at h1
  have h2 := congrArg (Nat.cast : ℕ → ℤ) (hK.faceCount_inter_setOf_eq (g := L) (δ := 0))
  push_cast at h2
  have key := finsum_off_eq_add (α := Face 𝐊) (off := fun A ↦ off[A])
    (C := fun A ↦ (∃ y ∈ (A : Set Y), L y < 0) ∧ ∃ y ∈ (A : Set Y), 0 < L y)
    (Z := fun A ↦ (A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0)
    (fun A ↦ wt[A]) cp cm ?inj_p ?inj_m ?hC ?hZ ?hP ?hM ?hCZ ?hCP ?hCM ?hZP ?hZM ?hPM
  case inj_p =>
    intro B B' h
    refine Subtype.ext (SetLike.coe_injective ?_)
    rw [← (hcp B).1, ← (hcp B').1, h]
  case inj_m =>
    intro B B' h
    refine Subtype.ext (SetLike.coe_injective ?_)
    rw [← (hcm B).1, ← (hcm B').1, h]
  case hC =>
    rintro A ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩
    subst ht
    exact ⟨fun h ↦ by linarith [h x hx], fun h ↦ by linarith [h y hy]⟩
  case hZ =>
    rintro A ⟨⟨y, hy⟩, h⟩
    exact off_of_mem_ker ht hy (h y hy)
  case hP =>
    intro B
    obtain ⟨y, hy⟩ := B.2.1
    have := mem_of_inter_eq (hcp B).1 hy
    exact off_of_mem_ker ht this.1 this.2
  case hM =>
    intro B
    obtain ⟨y, hy⟩ := B.2.1
    have := mem_of_inter_eq (hcm B).1 hy
    exact off_of_mem_ker ht this.1 this.2
  case hCZ =>
    rintro A ⟨⟨x, hx, hxl⟩, -⟩ ⟨-, h⟩
    linarith [h x hx]
  case hCP =>
    rintro B ⟨⟨x, hx, hxl⟩, -⟩
    linarith [(hcp B).2.1 x hx]
  case hCM =>
    rintro B ⟨-, ⟨y, hy, hyl⟩⟩
    linarith [(hcm B).2.1 y hy]
  case hZP =>
    rintro B ⟨-, h⟩
    obtain ⟨y, hy, hyl⟩ := (hcp B).2.2
    linarith [h y hy]
  case hZM =>
    rintro B ⟨-, h⟩
    obtain ⟨y, hy, hyl⟩ := (hcm B).2.2
    linarith [h y hy]
  case hPM =>
    intro B B' h
    obtain ⟨y, hy, hyl⟩ := (hcp B).2.2
    rw [h] at hy
    linarith [(hcm B').2.1 y hy]
  rw [h1, key, h2]
  ring

/-- **`lem:hyp-slack` (b), nonnegativity of the slack.** In the setting of
`PolytopeSet.faceCount_eq_add_ker_add_slack`: `w ≥ 6` on `𝒞`, `w ≥ 2` on `𝒵`, on the cofaces `cp B`,
`cm B`, and on `ℛ`. So every summand of the slack is `≥ 0` and every summand over `ℛ` is `≥ 2`. -/
theorem PolytopeSet.kernel_slack_nonneg (hX : PolytopeSet 𝐗) (ht : t = 1)
    (cp cm : {A : Face 𝐊 // (A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0} → Face 𝐊)
    (hcp : ∀ B, (cp B : Set Y) ∩ {y | L y = 0} = (B.1 : Set Y) ∧
      (∀ y ∈ (cp B : Set Y), 0 ≤ L y) ∧ ∃ y ∈ (cp B : Set Y), 0 < L y)
    (hcm : ∀ B, (cm B : Set Y) ∩ {y | L y = 0} = (B.1 : Set Y) ∧
      (∀ y ∈ (cm B : Set Y), L y ≤ 0) ∧ ∃ y ∈ (cm B : Set Y), L y < 0) :
    (∀ A : Face 𝐊, ((∃ y ∈ (A : Set Y), L y < 0) ∧ ∃ y ∈ (A : Set Y), 0 < L y) → 6 ≤ wt[A]) ∧
    (∀ A : Face 𝐊, ((A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0) → 2 ≤ wt[A]) ∧
    (∀ B, 2 ≤ wt[cp B] ∧ 2 ≤ wt[cm B]) ∧
    ∀ A : Face 𝐊, (off[A] ∧
        ¬ ((∃ y ∈ (A : Set Y), L y < 0) ∧ ∃ y ∈ (A : Set Y), 0 < L y) ∧
        ¬ ((A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0) ∧
        (∀ B, cp B ≠ A) ∧ ∀ B, cm B ≠ A) → 2 ≤ wt[A] := by
  have ht0 : 0 < t := by rw [ht]; exact one_pos
  refine ⟨fun A hA ↦ six_le_wt_of_cross hX ht A hA, ?_, fun B ↦ ⟨?_, ?_⟩,
    fun A hA ↦ two_le_wt_of_off hX ht0 A hA.1⟩
  · rintro A ⟨⟨y, hy⟩, h⟩
    exact two_le_wt_of_off hX ht0 A (off_of_mem_ker ht hy (h y hy))
  · obtain ⟨y, hy⟩ := B.2.1
    have := mem_of_inter_eq (hcp B).1 hy
    exact two_le_wt_of_off hX ht0 _ (off_of_mem_ker ht this.1 this.2)
  · obtain ⟨y, hy⟩ := B.2.1
    have := mem_of_inter_eq (hcm B).1 hy
    exact two_le_wt_of_off hX ht0 _ (off_of_mem_ker ht this.1 this.2)

/-! ### Tightness -/

/-- A finite sum of nonnegative integers that vanishes has all its terms zero. -/
private theorem eq_zero_of_finsum_eq_zero {ι : Type*} [Finite ι] {g : ι → ℤ}
    (h : ∑ᶠ i, g i = 0) (hg : ∀ i, 0 ≤ g i) (i : ι) : g i = 0 := by
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype] at h
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hg i).1 h i (Finset.mem_univ i)

/-- If `a = a + s₁ + s₂ + s₃ + s₄` with all `sᵢ ≥ 0`, then all `sᵢ = 0`. -/
private theorem eq_zero_of_eq_add {a s₁ s₂ s₃ s₄ : ℤ} (h : a = a + s₁ + s₂ + s₃ + s₄)
    (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) (h₃ : 0 ≤ s₃) (h₄ : 0 ≤ s₄) :
    s₁ = 0 ∧ s₂ = 0 ∧ s₃ = 0 ∧ s₄ = 0 := by
  omega

/-- **`lem:hyp-tight` (c).** In the setting of `PolytopeSet.faceCount_eq_add_ker_add_slack`, suppose
`s(X) = s(K) + 6 s(K ∩ ker L)`. Then every face off the outer levels lies in `𝒞`, in `𝒵`, or is a
coface `cp B` or `cm B` (that is, `ℛ = ∅`); `w = 6` on `𝒞`; `w = 2` on `𝒵` and on the cofaces; and
every face off the outer levels meets `ker L`. -/
theorem PolytopeSet.kernel_tight_of_faceCount_eq (hX : PolytopeSet 𝐗) (ht : t = 1)
    (cp cm : {A : Face 𝐊 // (A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0} → Face 𝐊)
    (hcp : ∀ B, (cp B : Set Y) ∩ {y | L y = 0} = (B.1 : Set Y) ∧
      (∀ y ∈ (cp B : Set Y), 0 ≤ L y) ∧ ∃ y ∈ (cp B : Set Y), 0 < L y)
    (hcm : ∀ B, (cm B : Set Y) ∩ {y | L y = 0} = (B.1 : Set Y) ∧
      (∀ y ∈ (cm B : Set Y), L y ≤ 0) ∧ ∃ y ∈ (cm B : Set Y), L y < 0)
    (heq : faceCount 𝐗 = faceCount 𝐊 + 6 * faceCount (𝐊 ∩ {y | L y = 0})) :
    (∀ A : Face 𝐊, off[A] →
      ((∃ y ∈ (A : Set Y), L y < 0) ∧ ∃ y ∈ (A : Set Y), 0 < L y) ∨
      ((A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0) ∨ (∃ B, cp B = A) ∨ ∃ B, cm B = A) ∧
    (∀ A : Face 𝐊, ((∃ y ∈ (A : Set Y), L y < 0) ∧ ∃ y ∈ (A : Set Y), 0 < L y) → wt[A] = 6) ∧
    (∀ A : Face 𝐊, ((A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0) → wt[A] = 2) ∧
    (∀ B, wt[cp B] = 2 ∧ wt[cm B] = 2) ∧
    ∀ A : Face 𝐊, off[A] → ∃ y ∈ (A : Set Y), L y = 0 := by
  have hK : PolytopeSet 𝐊 := by simpa using hX.image (LinearMap.fst ℝ Y ℝ).toAffineMap
  have := hK.finite_face
  have h1 := hX.faceCount_eq_add_ker_add_slack ht cp cm hcp hcm
  obtain ⟨nC, nZ, nB, nR⟩ := hX.kernel_slack_nonneg ht cp cm hcp hcm
  have h0 : (faceCount 𝐗 : ℤ) = faceCount 𝐊 + 6 * faceCount (𝐊 ∩ {y | L y = 0}) := by
    exact_mod_cast heq
  rw [h0] at h1
  -- the four sums are nonnegative and add up to `0`
  obtain ⟨z1, z2, z3, z4⟩ := eq_zero_of_eq_add h1
    (finsum_nonneg fun A ↦ sub_nonneg.2 (nC A.1 A.2))
    (finsum_nonneg fun A ↦ sub_nonneg.2 (nZ A.1 A.2))
    (finsum_nonneg fun B ↦ add_nonneg (sub_nonneg.2 (nB B).1) (sub_nonneg.2 (nB B).2))
    (finsum_nonneg fun A ↦ zero_le_two.trans (nR A.1 A.2))
  have eC := eq_zero_of_finsum_eq_zero z1 fun A ↦ sub_nonneg.2 (nC A.1 A.2)
  have eZ := eq_zero_of_finsum_eq_zero z2 fun A ↦ sub_nonneg.2 (nZ A.1 A.2)
  have eB := eq_zero_of_finsum_eq_zero z3
    fun B ↦ add_nonneg (sub_nonneg.2 (nB B).1) (sub_nonneg.2 (nB B).2)
  have eR := eq_zero_of_finsum_eq_zero z4 fun A ↦ zero_le_two.trans (nR A.1 A.2)
  -- `ℛ = ∅`
  have hcov : ∀ A : Face 𝐊, off[A] →
      ((∃ y ∈ (A : Set Y), L y < 0) ∧ ∃ y ∈ (A : Set Y), 0 < L y) ∨
      ((A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0) ∨ (∃ B, cp B = A) ∨ ∃ B, cm B = A := by
    intro A hA
    by_cases hC : (∃ y ∈ (A : Set Y), L y < 0) ∧ ∃ y ∈ (A : Set Y), 0 < L y
    · exact Or.inl hC
    by_cases hZ : (A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0
    · exact Or.inr (Or.inl hZ)
    by_cases hP : ∃ B, cp B = A
    · exact Or.inr (Or.inr (Or.inl hP))
    by_cases hM : ∃ B, cm B = A
    · exact Or.inr (Or.inr (Or.inr hM))
    exfalso
    have hRA : off[A] ∧
        ¬ ((∃ y ∈ (A : Set Y), L y < 0) ∧ ∃ y ∈ (A : Set Y), 0 < L y) ∧
        ¬ ((A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0) ∧
        (∀ B, cp B ≠ A) ∧ ∀ B, cm B ≠ A :=
      ⟨hA, hC, hZ, fun B h ↦ hP ⟨B, h⟩, fun B h ↦ hM ⟨B, h⟩⟩
    have h0 := eR ⟨A, hRA⟩
    have h2 := nR A hRA
    simp only at h0
    omega
  refine ⟨hcov, fun A hA ↦ ?_, fun A hA ↦ ?_, fun B ↦ ?_, fun A hA ↦ ?_⟩
  · have := eC ⟨A, hA⟩
    simp only at this
    omega
  · have := eZ ⟨A, hA⟩
    simp only at this
    omega
  · have := eB B
    have h1 := (nB B).1
    have h2 := (nB B).2
    constructor <;> omega
  · rcases hcov A hA with ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩ | ⟨⟨y, hy⟩, h⟩ | ⟨B, rfl⟩ | ⟨B, rfl⟩
    · exact inter_hyperplane_nonempty_of_convex A.isFaceOf.convex ⟨⟨x, hx, hxl⟩, y, hy, hyl⟩
    · exact ⟨y, hy, h y hy⟩
    · obtain ⟨y, hy⟩ := B.2.1
      exact ⟨y, mem_of_inter_eq (hcp B).1 hy⟩
    · obtain ⟨y, hy⟩ := B.2.1
      exact ⟨y, mem_of_inter_eq (hcm B).1 hy⟩

end KalaiD5
