module

public import KalaiD5.Short.KernelCoface
public import KalaiD5.Short.HypRoofs
public import KalaiD5.Geometry.SlabSectionFaces

@[expose] public section

/-!
# The count for `t = 1`: `s(X) ≥ s(K) + 6 s(K ∩ ker L)`

Blueprint node `lem:hyp-count-t-one` (chapter `hyperplane.tex`); manuscript `kalai_d5_reduced.tex`
L170–L173.

General setting of `KalaiD5.Short.HypRoofs`, with no dimension hypothesis: `Y` a real vector space,
`Qo : Set Y`, `L : Module.Dual ℝ Y`, `t : ℝ`, `X = {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}`
written inline and `K = Prod.fst '' X`.

* `PolytopeSet.exists_kernel_cofaces` (clause (c), the compensation map): for a polytope `K` and a
  linear form `L` taking both signs on `K`, every nonempty face `A ⊆ ker L` has cofaces `A⁺`, `A⁻`
  (`cp A`, `cm A`) with `A^± ∩ ker L = A`, `±L ≥ 0` on `A^±`, and a point of `A^±` with `±L > 0`; the
  maps `cp`, `cm` are injective and `cp A ≠ cm A'` for all `A, A'`. `cp A` comes from
  `PolytopeSet.exists_face_inter_setOf_eq_zero_eq` for `L`, `cm A` from it for `-L`.
* `PolytopeSet.faceCount_add_six_mul_faceCount_inter_ker_le` (the bound, clauses (a)–(c) combined):
  for `t = 1`, `s(K) + 6 s(K ∩ {L = 0}) ≤ s(X)`. The proof is clause (d) of `lem:projection-count`
  (`PolytopeSet.faceCount_eq_add_finsum_thick`, `s(X) - s(K) = ∑_{A thick} (up A + low A)`) together
  with `s(S) = #𝒞 + #𝒵` (`PolytopeSet.faceCount_inter_setOf_eq`): the faces in `𝒞` (crossing `0`) have
  `up + low ≥ 6` (`PolytopeSet.three_le_natCard_upper_of_crossing` and its lower version, at the bend
  levels `±(1 - 1) = 0`), those in `𝒵` (nonempty, inside `ker L`) and the `2 #𝒵` faces `A^±` have
  `up + low ≥ 2` (`PolytopeSet.exists_upper_carried_of_thick`,
  `PolytopeSet.exists_lower_carried_of_thick`); the four families are pairwise disjoint thick faces,
  so `s(X) - s(K) ≥ 6 #𝒞 + 2 #𝒵 + 4 #𝒵 = 6 s(S)`.

The hypotheses `hpos`, `hneg` (`L` takes both signs on `K`) are geometric facts about the polar
fibre model, discharged where the lemma is applied; they supply neither the bound nor a case
exclusion.
-/

open Set

namespace KalaiD5

/-! ### The kernel cofaces -/

/-- **The compensation map** (`lem:hyp-count-t-one` (c)). Let `K` be a polytope and `L` a linear form
taking both signs on `K`. For every nonempty face `A` of `K` inside `ker L` there are faces `cp A`
and `cm A` of `K` (the faces `A⁺`, `A⁻`) with `A^± ∩ ker L = A`, `L ≥ 0` on `cp A` (`L ≤ 0` on
`cm A`) and a point of `cp A` with `L > 0` (a point of `cm A` with `L < 0`). The maps `cp`, `cm` are
injective and `cp A ≠ cm A'` for all `A, A'`. -/
theorem PolytopeSet.exists_kernel_cofaces {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    (hK : PolytopeSet K) (L : Module.Dual ℝ E) (hpos : ∃ y ∈ K, 0 < L y)
    (hneg : ∃ y ∈ K, L y < 0) :
    ∃ cp cm : {A : Face K // (A : Set E).Nonempty ∧ ∀ y ∈ (A : Set E), L y = 0} → Face K,
      (∀ A, (cp A : Set E) ∩ {y | L y = 0} = (A.1 : Set E) ∧ (∀ y ∈ (cp A : Set E), 0 ≤ L y) ∧
        ∃ y ∈ (cp A : Set E), 0 < L y) ∧
      (∀ A, (cm A : Set E) ∩ {y | L y = 0} = (A.1 : Set E) ∧ (∀ y ∈ (cm A : Set E), L y ≤ 0) ∧
        ∃ y ∈ (cm A : Set E), L y < 0) ∧
      Function.Injective cp ∧ Function.Injective cm ∧ ∀ A A', cp A ≠ cm A' := by
  have hpos' : ∃ y ∈ K, 0 < (-L) y := by
    obtain ⟨y, hy, h⟩ := hneg
    exact ⟨y, hy, by simpa using h⟩
  have hp := fun A : {A : Face K // (A : Set E).Nonempty ∧ ∀ y ∈ (A : Set E), L y = 0} ↦
    hK.exists_face_inter_setOf_eq_zero_eq L A.1 A.2.2 hpos
  have hm := fun A : {A : Face K // (A : Set E).Nonempty ∧ ∀ y ∈ (A : Set E), L y = 0} ↦
    hK.exists_face_inter_setOf_eq_zero_eq (-L) A.1 (fun y hy ↦ by simpa using A.2.2 y hy) hpos'
  choose cp hcp using hp
  choose cm hcm using hm
  have hcm' : ∀ A, (cm A : Set E) ∩ {y | L y = 0} = (A.1 : Set E) := fun A ↦ by
    have := (hcm A).1
    simpa using this
  refine ⟨cp, cm, fun A ↦ hcp A, fun A ↦ ⟨hcm' A, fun y hy ↦ ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa using (hcm A).2.1 y hy
  · obtain ⟨y, hy, h⟩ := (hcm A).2.2
    exact ⟨y, hy, by simpa using h⟩
  · intro A A' h
    refine Subtype.ext (SetLike.coe_injective ?_)
    rw [← (hcp A).1, ← (hcp A').1, h]
  · intro A A' h
    refine Subtype.ext (SetLike.coe_injective ?_)
    rw [← hcm' A, ← hcm' A', h]
  · intro A A' h
    obtain ⟨y, hy, hy0⟩ := (hcp A).2.2
    have : y ∈ (cm A' : Set E) := by rw [← h]; exact hy
    have h2 := (hcm A').2.1 y this
    have h3 : -L y ≥ 0 := h2
    linarith

/-! ### A counting lemma -/

/-- The counting core of `lem:hyp-count-t-one`: on a finite type `F`, with a weight `w` on the
elements satisfying `P`, if `C`-elements have weight at least `6`, `Z`-elements and the images of
the injective maps `cp`, `cm : {A // Z A} → F` have weight at least `2`, and the four families are
pairwise disjoint, then the total weight is at least `6 (#C + #Z)`. -/
private theorem six_mul_add_le_finsum {F : Type*} [Finite F] (P C Z : F → Prop)
    (w : {A // P A} → ℕ) (cp cm : {A // Z A} → F) (hcp : Function.Injective cp)
    (hcm : Function.Injective cm) (hC : ∀ A, C A → ∃ h : P A, 6 ≤ w ⟨A, h⟩)
    (hZ : ∀ A, Z A → ∃ h : P A, 2 ≤ w ⟨A, h⟩) (hP : ∀ A, ∃ h : P (cp A), 2 ≤ w ⟨cp A, h⟩)
    (hM : ∀ A, ∃ h : P (cm A), 2 ≤ w ⟨cm A, h⟩) (hCZ : ∀ A, C A → ¬ Z A)
    (hCP : ∀ A, ¬ C (cp A)) (hCM : ∀ A, ¬ C (cm A)) (hZP : ∀ A, ¬ Z (cp A))
    (hZM : ∀ A, ¬ Z (cm A)) (hPM : ∀ A A', cp A ≠ cm A') :
    6 * (Nat.card {A // C A} + Nat.card {A // Z A}) ≤ ∑ᶠ A : {A // P A}, w A := by
  classical
  have := Fintype.ofFinite F
  let ω : F → ℕ := fun A ↦ if h : P A then w ⟨A, h⟩ else 0
  have hω : ∀ A (h : P A), ω A = w ⟨A, h⟩ := fun A h ↦ by simp [ω, h]
  have hsum : ∑ᶠ A : {A // P A}, w A = ∑ A ∈ Finset.univ.filter P, ω A := by
    rw [finsum_eq_sum_of_fintype,
      Finset.sum_subtype (p := P) (Finset.univ.filter P) (fun x ↦ by simp) ω]
    exact Finset.sum_congr rfl fun A _ ↦ (hω A.1 A.2).symm
  let Cs : Finset F := Finset.univ.filter C
  let Zs : Finset F := Finset.univ.filter Z
  let Ps : Finset F := Finset.univ.image cp
  let Ms : Finset F := Finset.univ.image cm
  have hCs : Cs.card = Nat.card {A // C A} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hZs : Zs.card = Nat.card {A // Z A} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hPs : Ps.card = Nat.card {A // Z A} := by
    rw [Finset.card_image_of_injective _ hcp, Finset.card_univ, Nat.card_eq_fintype_card]
  have hMs : Ms.card = Nat.card {A // Z A} := by
    rw [Finset.card_image_of_injective _ hcm, Finset.card_univ, Nat.card_eq_fintype_card]
  have hd1 : Disjoint Cs Zs := Finset.disjoint_left.2 fun A hA hA' ↦
    hCZ A (Finset.mem_filter.1 hA).2 (Finset.mem_filter.1 hA').2
  have hd2 : Disjoint (Cs ∪ Zs) Ps := Finset.disjoint_left.2 fun A hA hA' ↦ by
    obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 hA'
    rcases Finset.mem_union.1 hA with h | h
    · exact hCP B (Finset.mem_filter.1 h).2
    · exact hZP B (Finset.mem_filter.1 h).2
  have hd3 : Disjoint (Cs ∪ Zs ∪ Ps) Ms := Finset.disjoint_left.2 fun A hA hA' ↦ by
    obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 hA'
    rcases Finset.mem_union.1 hA with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact hCM B (Finset.mem_filter.1 h).2
      · exact hZM B (Finset.mem_filter.1 h).2
    · obtain ⟨B', -, hB'⟩ := Finset.mem_image.1 h
      exact hPM B' B hB'
  have hsub : Cs ∪ Zs ∪ Ps ∪ Ms ⊆ Finset.univ.filter P := by
    intro A hA
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.1 hA with h | h
    · rcases Finset.mem_union.1 h with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact (hC A (Finset.mem_filter.1 h).2).1
        · exact (hZ A (Finset.mem_filter.1 h).2).1
      · obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 h
        exact (hP B).1
    · obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 h
      exact (hM B).1
  have b1 : Cs.card • 6 ≤ ∑ A ∈ Cs, ω A := Finset.card_nsmul_le_sum _ _ _ fun A hA ↦ by
    obtain ⟨h, hw⟩ := hC A (Finset.mem_filter.1 hA).2
    rw [hω A h]; exact hw
  have b2 : Zs.card • 2 ≤ ∑ A ∈ Zs, ω A := Finset.card_nsmul_le_sum _ _ _ fun A hA ↦ by
    obtain ⟨h, hw⟩ := hZ A (Finset.mem_filter.1 hA).2
    rw [hω A h]; exact hw
  have b3 : Ps.card • 2 ≤ ∑ A ∈ Ps, ω A := Finset.card_nsmul_le_sum _ _ _ fun A hA ↦ by
    obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨h, hw⟩ := hP B
    rw [hω _ h]; exact hw
  have b4 : Ms.card • 2 ≤ ∑ A ∈ Ms, ω A := Finset.card_nsmul_le_sum _ _ _ fun A hA ↦ by
    obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨h, hw⟩ := hM B
    rw [hω _ h]; exact hw
  have hle := Finset.sum_le_sum_of_subset (f := ω) hsub
  rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1] at hle
  rw [hsum]
  simp only [smul_eq_mul] at b1 b2 b3 b4
  rw [← hCs, ← hZs]
  omega

/-! ### The count -/

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {Qo : Set Y} {L : Module.Dual ℝ Y} {t : ℝ}

/-- A subtype of a finite type with a witness has at least one element. -/
private theorem one_le_natCard_of_exists {α : Type*} [Finite α] {p : α → Prop}
    (h : ∃ a, p a) : 1 ≤ Nat.card {a // p a} := by
  obtain ⟨a, ha⟩ := h
  have : Nonempty {a // p a} := ⟨⟨a, ha⟩⟩
  exact Nat.card_pos

/-- The projection of a polytope `X ⊆ Y × ℝ` is a polytope. -/
private theorem polytopeSet_image_fst'' {X : Set (Y × ℝ)} (hX : PolytopeSet X) :
    PolytopeSet (Prod.fst '' X) := by
  simpa using hX.image (LinearMap.fst ℝ Y ℝ).toAffineMap

/-- **The count for `t = 1`** (`lem:hyp-count-t-one`). For `X = {(h, z) : h ∈ Qo, |z| ≤ 1,
|L h + z| ≤ 1}` a polytope with projection `K = π '' X` on which `L` takes both signs,
`s(K) + 6 s(K ∩ ker L) ≤ s(X)`. -/
theorem PolytopeSet.faceCount_add_six_mul_faceCount_inter_ker_le
    (hX : PolytopeSet {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) (ht : t = 1)
    (hpos : ∃ y ∈ Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}, 0 < L y)
    (hneg : ∃ y ∈ Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}, L y < 0) :
    faceCount (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) +
      6 * faceCount (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} ∩
        {y | L y = 0}) ≤
      faceCount {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} := by
  subst ht
  set X : Set (Y × ℝ) := {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + 1 * w.2| ≤ 1} with hXdef
  have hK : PolytopeSet (Prod.fst '' X) := polytopeSet_image_fst'' hX
  have := hK.finite_face
  have := hX.finite_face
  obtain ⟨cp, cm, hcp, hcm, hcpi, hcmi, hne⟩ := hK.exists_kernel_cofaces L hpos hneg
  -- (a) `s(S) = #𝒞 + #𝒵`
  have ha := hK.faceCount_inter_setOf_eq (g := L) (δ := 0)
  -- thick faces: the index type and its weight
  let thick : Face (Prod.fst '' X) → Prop := fun A ↦ (A : Set Y).Nonempty ∧
    ∃ y ∈ (A : Set Y), ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧ (y, z₁) ∈ X ∧ (y, z₂) ∈ X
  let w : {A // thick A} → ℕ := fun A ↦
    Nat.card {F : Face X // (F : Set (Y × ℝ)).Nonempty ∧
        (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A.1 : Set Y) ∧
          ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
            (A.1 : Set Y) ⊆ (A' : Set Y)) ∧
        ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ → x + μ • ((0 : Y), (1 : ℝ)) ∉ X} +
      Nat.card {F : Face X // (F : Set (Y × ℝ)).Nonempty ∧
        (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A.1 : Set Y) ∧
          ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
            (A.1 : Set Y) ⊆ (A' : Set Y)) ∧
        ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ → x - μ • ((0 : Y), (1 : ℝ)) ∉ X}
  have hcount : faceCount X = faceCount (Prod.fst '' X) + ∑ᶠ A : {A // thick A}, w A :=
    hX.faceCount_eq_add_finsum_thick
  -- thickness off the outer levels
  have hthick : ∀ A : Face (Prod.fst '' X), (A : Set Y).Nonempty →
      (∃ y ∈ (A : Set Y), L y ≠ 2) → (∃ y ∈ (A : Set Y), L y ≠ -2) → thick A := by
    rintro A hne ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
    refine ⟨hne, (thick_polarFibre_iff one_pos A).2 ⟨fun h ↦ h₁ ?_, fun h ↦ h₂ ?_⟩⟩
    · rw [h y₁ hy₁]; norm_num
    · rw [h y₂ hy₂]; norm_num
  -- every thick face has `up + low ≥ 2`
  have hw2 : ∀ (A : Face (Prod.fst '' X)) (h : thick A), 2 ≤ w ⟨A, h⟩ := fun A h ↦
    Nat.add_le_add (one_le_natCard_of_exists (hX.exists_upper_carried_of_thick A h.1 h.2))
      (one_le_natCard_of_exists (hX.exists_lower_carried_of_thick A h.1 h.2))
  -- a face of `𝒞` is thick with `up + low ≥ 6`
  have hC : ∀ A : Face (Prod.fst '' X), ((∃ x ∈ (A : Set Y), L x < 0) ∧ ∃ y ∈ (A : Set Y), 0 < L y) →
      ∃ h : thick A, 6 ≤ w ⟨A, h⟩ := by
    rintro A ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩
    refine ⟨hthick A ⟨x, hx⟩ ⟨x, hx, by intro h; linarith⟩ ⟨y, hy, by intro h; linarith⟩, ?_⟩
    have up := hX.three_le_natCard_upper_of_crossing one_pos A
      ⟨⟨x, hx, by simpa using hxl⟩, ⟨y, hy, by simpa using hyl⟩⟩
    have low := hX.three_le_natCard_lower_of_crossing one_pos A
      ⟨⟨x, hx, by simpa using hxl⟩, ⟨y, hy, by simpa using hyl⟩⟩
    exact Nat.add_le_add up low
  -- a face of `𝒵` is thick
  have hZ : ∀ A : Face (Prod.fst '' X), ((A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0) →
      ∃ h : thick A, 2 ≤ w ⟨A, h⟩ := by
    rintro A ⟨⟨y, hy⟩, hall⟩
    have h := hthick A ⟨y, hy⟩ ⟨y, hy, by rw [hall y hy]; norm_num⟩
      ⟨y, hy, by rw [hall y hy]; norm_num⟩
    exact ⟨h, hw2 A h⟩
  -- `A^±` is thick
  have hcof : ∀ (A : {A : Face (Prod.fst '' X) // (A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0})
      (B : Face (Prod.fst '' X)), (B : Set Y) ∩ {y | L y = 0} = (A.1 : Set Y) → thick B := by
    rintro ⟨A, ⟨y, hy⟩, hall⟩ B hB
    have hyB : y ∈ (B : Set Y) := by
      have : y ∈ (B : Set Y) ∩ {y | L y = 0} := by rw [hB]; exact hy
      exact this.1
    exact hthick B ⟨y, hyB⟩ ⟨y, hyB, by rw [hall y hy]; norm_num⟩
      ⟨y, hyB, by rw [hall y hy]; norm_num⟩
  have key := six_mul_add_le_finsum thick
    (fun A : Face (Prod.fst '' X) ↦ (∃ x ∈ (A : Set Y), L x < 0) ∧ ∃ y ∈ (A : Set Y), 0 < L y)
    (fun A : Face (Prod.fst '' X) ↦ (A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0)
    w cp cm hcpi hcmi hC hZ
    (fun A ↦ ⟨hcof A _ (hcp A).1, hw2 _ _⟩) (fun A ↦ ⟨hcof A _ (hcm A).1, hw2 _ _⟩)
    ?_ ?_ ?_ ?_ ?_ hne
  · rw [hcount, ha]
    omega
  · rintro A ⟨⟨x, hx, hxl⟩, -⟩ ⟨-, hall⟩
    have := hall x hx
    linarith
  · rintro A ⟨⟨x, hx, hxl⟩, -⟩
    have := (hcp A).2.1 x hx
    linarith
  · rintro A ⟨-, ⟨y, hy, hyl⟩⟩
    have := (hcm A).2.1 y hy
    linarith
  · rintro A ⟨-, hall⟩
    obtain ⟨y, hy, hyl⟩ := (hcp A).2.2
    have := hall y hy
    linarith
  · rintro A ⟨-, hall⟩
    obtain ⟨y, hy, hyl⟩ := (hcm A).2.2
    have := hall y hy
    linarith

end KalaiD5
