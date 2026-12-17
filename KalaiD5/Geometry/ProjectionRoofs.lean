module

public import KalaiD5.Geometry.ProjectionCount
public import KalaiD5.Geometry.SlabSection

@[expose] public section

/-!
# Projection along a line: roof cells over thick faces and the projection count

Blueprint node `lem:projection-count`, clauses (c) and (d)
(`blueprint/src/chapters/hyperplane.tex`), which makes precise the lifting count of
`manuscript/kalai_d5_reduced.tex`, L159–L165.

The setting is that of `KalaiD5.Geometry.ProjectionCount`: `Y` is a real vector space (no finite
dimension), `X ⊆ Y × ℝ` a polytope, `π = Prod.fst`, `K = π '' X`, `e = (0, 1)`, `A` a nonempty
face of `K` and `X ∩ π ⁻¹' A` its full lift. All predicates are written inline, with no new
definition:

* `A` carries the face `F` of `X`:
  `π '' F ⊆ A ∧ ∀ A' : Face K, π '' F ⊆ A' → A ⊆ A'`
  (as in `PolytopeSet.faceCount_eq_finsum_carried`);
* `A` is thick: `∃ y ∈ A, ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧ (y, z₁) ∈ X ∧ (y, z₂) ∈ X`
  (as in `PolytopeSet.exists_ne_mem_fibre_iff_mem_vectorSpan`);
* `F` is upper: `∀ x ∈ F, ∀ μ : ℝ, 0 < μ → x + μ • e ∉ X`, and lower:
  `∀ x ∈ F, ∀ μ : ℝ, 0 < μ → x - μ • e ∉ X`;
* `up(A)` and `low(A)` are the numbers `Nat.card` of nonempty upper, resp. lower, faces of `X`
  carried by `A`.

Main results, for a thick nonempty face `A` of `K`:

* (c) `PolytopeSet.xor_upper_lower_of_carried`: a nonempty face carried by `A`, other than the full
  lift, is upper or lower and not both. It is cut out of the full lift by a functional `φ`
  (`IsFaceOf.exists_eq_argmax`); `φ e = 0` would make the face the full lift of the face of `A`
  maximizing `φ ∘ inl` (`isFaceOf_argmax`, `IsFaceOf.trans`), and the sign of `φ e` decides.
  "Not both" uses a relative interior point of `A` below the face
  (`PolytopeSet.carried_iff_exists_mem_relint`) and its two-point fibre
  (`PolytopeSet.exists_ne_mem_fibre_iff_forall_relint`).
* (c) `PolytopeSet.not_upper_not_lower_inter_preimage_fst`: the full lift is neither.
* (c) `PolytopeSet.exists_upper_carried_of_thick`, `PolytopeSet.exists_lower_carried_of_thick`:
  `up(A) ≥ 1` and `low(A) ≥ 1`. The fibre `X ∩ π ⁻¹' {y}` over a relative interior point `y` of `A`
  is a polytope: it is cut out of `X` by finitely many hyperplanes `{g_i ∘ π = g_i y}`, where the
  `g_i` are the coordinates of a basis of the finite-dimensional span `V` of `K ∪ {y}` composed with
  a linear projection `Y → V` (`LinearMap.exists_leftInverse_of_injective`), and
  `PolytopeSet.polytopeSet_inter_setOf_eq` applies repeatedly. Its top point `x⁺`
  (`PolytopeSet.argmax_nonempty`) gives `F⁺ = F_X(x⁺)` (`isFaceOf_setOf_add_smul_sub_mem`), carried
  by `A` and upper; the bottom point gives a lower face in the same way.
* (c) `PolytopeSet.natCard_carried_eq_one_add_add_of_thick`: `c(A) = 1 + up(A) + low(A)`.
* (d) `PolytopeSet.faceCount_eq_add_finsum_thick`:
  `s(X) = s(K) + ∑_{A thick} (up(A) + low(A))`, and
  `PolytopeSet.faceCount_add_two_mul_natCard_thick_le`: `s(K) + 2 #{A thick} ≤ s(X)`.
-/

open Set

namespace KalaiD5

/-! ### Finite sums and cardinalities -/

/-- A finite type split as `{a} ⊔ U ⊔ D` (pairwise disjoint) has `1 + #U + #D` elements. -/
private theorem natCard_eq_one_add_add {α : Type*} [Finite α] {P U D : α → Prop} (a : α)
    (hP : ∀ x, P x ↔ x = a ∨ U x ∨ D x) (hUD : ∀ x, U x → ¬ D x) (haU : ¬ U a) (haD : ¬ D a) :
    Nat.card {x // P x} = 1 + Nat.card {x // U x} + Nat.card {x // D x} := by
  have h : {x | P x} = insert a ({x | U x} ∪ {x | D x}) := by
    ext x
    simp [hP]
  have hdisj : Disjoint {x | U x} {x | D x} := Set.disjoint_left.2 fun x hU hD ↦ hUD x hU hD
  have ha : a ∉ {x | U x} ∪ {x | D x} := by simp [haU, haD]
  have hPc : Nat.card {x // P x} = Set.ncard {x | P x} := Nat.card_coe_set_eq _
  have hUc : Nat.card {x // U x} = Set.ncard {x | U x} := Nat.card_coe_set_eq _
  have hDc : Nat.card {x // D x} = Set.ncard {x | D x} := Nat.card_coe_set_eq _
  rw [hPc, hUc, hDc, h, Set.ncard_insert_of_notMem ha, Set.ncard_union_eq hdisj]
  omega

/-- Splitting a finite sum over `{a // p a}` according to `q`: if the summand is `1 + g` where `q`
holds and `1` where it fails, the sum is `#{a // p a}` plus the sum of `g` over `{a // p a ∧ q a}`.
The summands are functions on the subtypes, so that the lemma applies by pattern unification. -/
private theorem finsum_eq_natCard_add_finsum {α : Type*} [Finite α] {p q : α → Prop}
    {c : {a // p a} → ℕ} {g : {a // p a ∧ q a} → ℕ}
    (hq : ∀ a : {a // p a ∧ q a}, c ⟨a.1, a.2.1⟩ = 1 + g a)
    (hnq : ∀ a : {a // p a}, ¬ q a.1 → c a = 1) :
    ∑ᶠ a : {a // p a}, c a = Nat.card {a // p a} + ∑ᶠ a : {a // p a ∧ q a}, g a := by
  classical
  have := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Fintype.sum_subtype_add_sum_subtype (fun a : {a // p a} ↦ q a.1) c]
  have h1 : ∑ b : {b : {a // p a} // q b.1}, c b.1 =
      ∑ b : {b : {a // p a} // q b.1}, (1 + g ⟨b.1.1, b.1.2, b.2⟩) :=
    Finset.sum_congr rfl fun b _ ↦ hq ⟨b.1.1, b.1.2, b.2⟩
  have h2 : ∑ b : {b : {a // p a} // ¬ q b.1}, c b.1 =
      ∑ _b : {b : {a // p a} // ¬ q b.1}, 1 :=
    Finset.sum_congr rfl fun b _ ↦ hnq b.1 b.2
  have h3 : ∑ b : {b : {a // p a} // q b.1}, g ⟨b.1.1, b.1.2, b.2⟩ =
      ∑ a : {a // p a ∧ q a}, g a :=
    Fintype.sum_equiv (Equiv.subtypeSubtypeEquivSubtypeInter p q) _ _ fun _ ↦ rfl
  have h4 := Fintype.sum_subtype_add_sum_subtype (fun a : {a // p a} ↦ q a.1)
    (fun _ ↦ (1 : ℕ))
  rw [h1, h2, Finset.sum_add_distrib, h3]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h4 ⊢
  rw [Nat.card_eq_fintype_card, ← h4]
  ring

/-- A finite sum of terms each at least `2` is at least twice the number of terms. -/
private theorem two_mul_natCard_le_finsum {β : Type*} [Finite β] {f : β → ℕ}
    (h : ∀ b, 2 ≤ f b) : 2 * Nat.card β ≤ ∑ᶠ b, f b := by
  have := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ ↦ by simpa using h b

/-- A subtype of a finite type with an element has at least one element. -/
private theorem one_le_natCard {β : Type*} [Finite β] {P : β → Prop} (h : ∃ b, P b) :
    1 ≤ Nat.card {b // P b} := by
  obtain ⟨b, hb⟩ := h
  have : Nonempty {b // P b} := ⟨⟨b, hb⟩⟩
  exact Nat.card_pos

/-! ### Fibres of a polytope are polytopes -/

/-- The section of a polytope by finitely many hyperplanes `{g i = δ i}`, `i ∈ s`, is a polytope
(`PolytopeSet.polytopeSet_inter_setOf_eq`, by induction on `s`). -/
private theorem polytopeSet_inter_forall_eq {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (hX : PolytopeSet X) (g : ι → Module.Dual ℝ E) (δ : ι → ℝ) (s : Finset ι) :
    PolytopeSet (X ∩ {x | ∀ i ∈ s, g i x = δ i}) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hX
  | insert i s _ ih =>
    have h := PolytopeSet.polytopeSet_inter_setOf_eq (g := g i) (δ := δ i) ih
    convert h using 1
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.forall_mem_insert]
    tauto

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- The projection of a polytope in `Y × ℝ` to `Y` is a polytope (`PolytopeSet.image`). A private
copy of the helper of `KalaiD5.Geometry.ProjectionCount`. -/
private theorem polytopeSet_image_fst {X : Set (Y × ℝ)} (hX : PolytopeSet X) :
    PolytopeSet (Prod.fst '' X) := by
  simpa using hX.image (LinearMap.fst ℝ Y ℝ).toAffineMap

/-- The full lift of a nonempty face `A` of `π '' X` is nonempty. A private copy of the helper of
`KalaiD5.Geometry.ProjectionCount`. -/
private theorem nonempty_inter_preimage_fst {X : Set (Y × ℝ)} (A : Face (Prod.fst '' X))
    (hA : (A : Set Y).Nonempty) : (X ∩ Prod.fst ⁻¹' (A : Set Y)).Nonempty := by
  obtain ⟨y, hy⟩ := hA
  obtain ⟨x, hx, rfl⟩ := A.isFaceOf.isExtreme.subset hy
  exact ⟨x, hx, hy⟩

/-- The full lift of a face `A` of `π '' X` projects onto `A`. A private copy of the helper of
`KalaiD5.Geometry.ProjectionCount`. -/
private theorem image_fst_inter_preimage {X : Set (Y × ℝ)} (A : Face (Prod.fst '' X)) :
    Prod.fst '' (X ∩ Prod.fst ⁻¹' (A : Set Y)) = (A : Set Y) := by
  rw [image_inter_preimage]
  exact inter_eq_right.2 A.isFaceOf.isExtreme.subset

/-- The fibre `X ∩ π ⁻¹' {y}` of a polytope `X ⊆ Y × ℝ` is a polytope. The span `V` of `π '' X`
and `y` is finite-dimensional; with a linear projection `P : Y → V` and a basis `b` of `V`, the
fibre is cut out of `X` by the finitely many hyperplanes `{b.coord i ∘ P ∘ π = b.coord i (P y)}`. -/
private theorem polytopeSet_inter_preimage_fst_singleton {X : Set (Y × ℝ)} (hX : PolytopeSet X)
    (y : Y) : PolytopeSet (X ∩ Prod.fst ⁻¹' {y}) := by
  classical
  obtain ⟨S, hS⟩ := polytopeSet_image_fst hX
  set V : Submodule ℝ Y := Submodule.span ℝ ((insert y S : Finset Y) : Set Y) with hV
  have : FiniteDimensional ℝ V := FiniteDimensional.span_finset ℝ _
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective V.subtype V.ker_subtype
  have hPV : ∀ v (hv : v ∈ V), P v = ⟨v, hv⟩ := fun v hv ↦ LinearMap.congr_fun hP ⟨v, hv⟩
  let b := Module.finBasis ℝ V
  let g : Fin (Module.finrank ℝ V) → Module.Dual ℝ (Y × ℝ) :=
    fun i ↦ b.coord i ∘ₗ P ∘ₗ LinearMap.fst ℝ Y ℝ
  have hyV : y ∈ V := Submodule.subset_span (by simp)
  have hKV : Prod.fst '' X ⊆ V := by
    rw [hS]
    exact convexHull_min (fun z hz ↦ Submodule.subset_span (by simp [hz])) V.convex
  have heq : X ∩ Prod.fst ⁻¹' {y} =
      X ∩ {x | ∀ i ∈ Finset.univ, g i x = g i (y, 0)} := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, Finset.mem_univ,
      true_implies]
    constructor
    · rintro ⟨hx, rfl⟩
      exact ⟨hx, fun i ↦ by simp [g]⟩
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      have hxV : x.1 ∈ V := hKV (mem_image_of_mem _ hx)
      have hPP : P x.1 = P y := b.ext_elem fun i ↦ by simpa [g] using h i
      rw [hPV _ hxV, hPV _ hyV] at hPP
      exact congrArg Subtype.val hPP
  rw [heq]
  exact polytopeSet_inter_forall_eq hX g _ _

/-- Over a point `y` of `π '' X`, a functional `g` attains its maximum on the fibre of `X`
(`PolytopeSet.argmax_nonempty` on the fibre polytope). -/
private theorem exists_mem_fibre_forall_le {X : Set (Y × ℝ)} (hX : PolytopeSet X) {y : Y}
    (hy : y ∈ Prod.fst '' X) (g : Module.Dual ℝ (Y × ℝ)) :
    ∃ x ∈ X, x.1 = y ∧ ∀ x' ∈ X, x'.1 = y → g x' ≤ g x := by
  obtain ⟨x₀, hx₀, rfl⟩ := hy
  obtain ⟨x, ⟨hx, hxy⟩, hmax⟩ :=
    (polytopeSet_inter_preimage_fst_singleton hX x₀.1).argmax_nonempty ⟨x₀, hx₀, rfl⟩ g
  exact ⟨x, hx, hxy, fun x' hx' h' ↦ hmax x' ⟨hx', h'⟩⟩

/-! ### Roof cells -/

/-- A nonempty face `F` of `X` carried by a thick face `A` is not both upper and lower: some
`x ∈ F` lies over a relative interior point of `A` (`PolytopeSet.carried_iff_exists_mem_relint`),
whose fibre has two points (`PolytopeSet.exists_ne_mem_fibre_iff_forall_relint`); one of them is
`x + λ e` with `λ ≠ 0`. -/
private theorem not_upper_and_lower {X : Set (Y × ℝ)} (hX : PolytopeSet X)
    (A : Face (Prod.fst '' X)) (hA : (A : Set Y).Nonempty)
    (hthick : ∃ y ∈ (A : Set Y), ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧ (y, z₁) ∈ X ∧ (y, z₂) ∈ X)
    (F : Face X) (hF : (F : Set (Y × ℝ)).Nonempty)
    (hcar : Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
      ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
        (A : Set Y) ⊆ (A' : Set Y)) :
    ¬ ((∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ → x + μ • ((0 : Y), (1 : ℝ)) ∉ X) ∧
      (∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ → x - μ • ((0 : Y), (1 : ℝ)) ∉ X)) := by
  rintro ⟨hup, hlow⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hri⟩ := (hX.carried_iff_exists_mem_relint F hF A hcar.1).1 hcar
  obtain ⟨z₁, z₂, hne, h₁, h₂⟩ := (hX.exists_ne_mem_fibre_iff_forall_relint A hA).1 hthick x.1
    (hcar.1 ⟨x, hx, rfl⟩) hri
  obtain ⟨z, hz, hzX⟩ : ∃ z, z ≠ x.2 ∧ (x.1, z) ∈ X := by
    by_cases h : z₁ = x.2
    · exact ⟨z₂, fun h' ↦ hne (h.trans h'.symm), h₂⟩
    · exact ⟨z₁, h, h₁⟩
  rcases hz.lt_or_gt with h | h
  · refine hlow x hx (x.2 - z) (by linarith) ?_
    convert hzX using 1
    ext <;> simp
  · refine hup x hx (z - x.2) (by linarith) ?_
    convert hzX using 1
    ext <;> simp

/-- Clause (c) of `lem:projection-count`: if `A` is thick, a nonempty face `F` of `X` carried by `A`
and different from the full lift `X ∩ π ⁻¹' A` is upper or lower, and not both. `F` is a proper
face of the polytope `X ∩ π ⁻¹' A`, cut out by a functional `φ` (`IsFaceOf.exists_eq_argmax`). If
`φ e = 0`, then `φ = ψ ∘ π` with `ψ = φ ∘ inl`, `π '' F` lies in the face `A'` of `A` maximizing
`ψ` (a face of `π '' X` by `isFaceOf_argmax`, `IsFaceOf.trans`), so `A ⊆ A'` and `F` would be the
whole full lift. If `φ e > 0` the face is upper, if `φ e < 0` it is lower. -/
theorem PolytopeSet.xor_upper_lower_of_carried {X : Set (Y × ℝ)} (hX : PolytopeSet X)
    (A : Face (Prod.fst '' X)) (hA : (A : Set Y).Nonempty)
    (hthick : ∃ y ∈ (A : Set Y), ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧ (y, z₁) ∈ X ∧ (y, z₂) ∈ X)
    (F : Face X) (hF : (F : Set (Y × ℝ)).Nonempty)
    (hcar : Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
      ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
        (A : Set Y) ⊆ (A' : Set Y))
    (hFL : (F : Set (Y × ℝ)) ≠ X ∩ Prod.fst ⁻¹' (A : Set Y)) :
    Xor (∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ → x + μ • ((0 : Y), (1 : ℝ)) ∉ X)
      (∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ → x - μ • ((0 : Y), (1 : ℝ)) ∉ X) := by
  rw [xor_iff_or_and_not_and]
  refine ⟨?_, not_upper_and_lower hX A hA hthick F hF hcar⟩
  have hL := IsFaceOf.inter_preimage_fst hX.convex A.isFaceOf
  have hsub : (F : Set (Y × ℝ)) ⊆ X ∩ Prod.fst ⁻¹' (A : Set Y) :=
    fun x hx ↦ ⟨F.isFaceOf.isExtreme.subset hx, hcar.1 (mem_image_of_mem _ hx)⟩
  obtain ⟨φ, hφ⟩ := (F.isFaceOf.of_subset hL hsub).exists_eq_argmax (hL.polytopeSet hX) hF
  replace hφ : (F : Set (Y × ℝ)) = _ := hφ
  -- A point of `F` moved by `t • e` inside `X` does not increase `φ`.
  have hmove : ∀ x ∈ (F : Set (Y × ℝ)), ∀ t : ℝ, x + t • ((0 : Y), (1 : ℝ)) ∈ X →
      t * φ ((0 : Y), (1 : ℝ)) ≤ 0 := by
    intro x hx t ht
    rw [hφ] at hx
    have hx1 : x.1 ∈ (A : Set Y) := hx.1.2
    have hmem : x + t • ((0 : Y), (1 : ℝ)) ∈ X ∩ Prod.fst ⁻¹' (A : Set Y) := by
      refine ⟨ht, ?_⟩
      simpa using hx1
    have := hx.2 _ hmem
    rw [map_add, map_smul, smul_eq_mul] at this
    linarith
  rcases lt_trichotomy (φ ((0 : Y), (1 : ℝ))) 0 with h | h | h
  · right
    intro x hx μ hμ hxμ
    have := hmove x hx (-μ) (by rwa [neg_smul, ← sub_eq_add_neg])
    nlinarith
  · exfalso
    apply hFL
    -- `φ` factors through `π`.
    set ψ : Module.Dual ℝ Y := φ ∘ₗ LinearMap.inl ℝ Y ℝ with hψ
    have hφψ : ∀ x : Y × ℝ, φ x = ψ x.1 := by
      intro x
      conv_lhs => rw [show x = (x.1, 0) + x.2 • ((0 : Y), (1 : ℝ)) by ext <;> simp]
      rw [map_add, map_smul, h, smul_zero, add_zero]
      rfl
    let A' : Face (Prod.fst '' X) :=
      ⟨_, (isFaceOf_argmax A.isFaceOf.convex ψ).trans A.isFaceOf⟩
    have hFA' : Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨hcar.1 ⟨x, hx, rfl⟩, fun y' hy' ↦ ?_⟩
      obtain ⟨x', hx', rfl⟩ := A.isFaceOf.isExtreme.subset hy'
      rw [hφ] at hx
      have := hx.2 x' ⟨hx', hy'⟩
      rwa [hφψ x', hφψ x] at this
    have hAA' := hcar.2 A' hFA'
    refine subset_antisymm hsub fun x hx ↦ ?_
    rw [hφ]
    refine ⟨hx, fun w hw ↦ ?_⟩
    rw [hφψ, hφψ]
    exact (hAA' hx.2).2 w.1 hw.2
  · left
    intro x hx μ hμ hxμ
    have := hmove x hx μ hxμ
    nlinarith

/-- Clause (c) of `lem:projection-count`: if `A` is thick, the full lift `X ∩ π ⁻¹' A` is neither
upper nor lower, since it contains a whole fibre with two points. Only thickness is used. -/
theorem PolytopeSet.not_upper_not_lower_inter_preimage_fst {X : Set (Y × ℝ)}
    (_hX : PolytopeSet X) (A : Face (Prod.fst '' X)) (_hA : (A : Set Y).Nonempty)
    (hthick : ∃ y ∈ (A : Set Y), ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧ (y, z₁) ∈ X ∧ (y, z₂) ∈ X) :
    ¬ (∀ x ∈ X ∩ Prod.fst ⁻¹' (A : Set Y), ∀ μ : ℝ, 0 < μ → x + μ • ((0 : Y), (1 : ℝ)) ∉ X) ∧
      ¬ (∀ x ∈ X ∩ Prod.fst ⁻¹' (A : Set Y), ∀ μ : ℝ, 0 < μ →
        x - μ • ((0 : Y), (1 : ℝ)) ∉ X) := by
  obtain ⟨y, hy, z₁, z₂, hne, h₁, h₂⟩ := hthick
  wlog h : z₁ < z₂ generalizing z₁ z₂
  · exact this z₂ z₁ hne.symm h₂ h₁ (lt_of_le_of_ne (not_lt.1 h) hne.symm)
  refine ⟨fun hup ↦ hup (y, z₁) ⟨h₁, hy⟩ (z₂ - z₁) (by linarith) ?_,
    fun hlow ↦ hlow (y, z₂) ⟨h₂, hy⟩ (z₂ - z₁) (by linarith) ?_⟩
  · convert h₂ using 1
    ext <;> simp
  · convert h₁ using 1
    ext <;> simp

/-- The face `F_X(x⁺)` of the point `x⁺` maximizing a functional `g` on the fibre over a relative
interior point `y` of `A` is carried by `A`, and no point of it moves inside `X` in a direction `v`
with `π v = 0` and `g v > 0`: from `x⁺ + ε (x⁺ - x) ∈ X` and `x + μ v ∈ X` the convex combination
`x⁺ + μ ε / (1 + ε) • v` would be a point of the fibre with a larger value of `g`. -/
private theorem exists_carried_forall_add_smul_notMem {X : Set (Y × ℝ)} (hX : PolytopeSet X)
    (A : Face (Prod.fst '' X)) (hA : (A : Set Y).Nonempty) (g : Module.Dual ℝ (Y × ℝ))
    (v : Y × ℝ) (hv : v.1 = 0) (hgv : 0 < g v) :
    ∃ F : Face X, (F : Set (Y × ℝ)).Nonempty ∧
      (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
        ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
          (A : Set Y) ⊆ (A' : Set Y)) ∧
      ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ → x + μ • v ∉ X := by
  obtain ⟨y, hyA, hri⟩ :=
    (A.isFaceOf.polytopeSet (polytopeSet_image_fst hX)).exists_setOf_add_smul_sub_mem_eq hA
  obtain ⟨x₀, hx₀, hx₀y, hmax⟩ :=
    exists_mem_fibre_forall_le hX (A.isFaceOf.isExtreme.subset hyA) g
  have hL := IsFaceOf.inter_preimage_fst hX.convex A.isFaceOf
  have hx₀L : x₀ ∈ X ∩ Prod.fst ⁻¹' (A : Set Y) := ⟨hx₀, by rw [mem_preimage, hx₀y]; exact hyA⟩
  let F : Face X := ⟨_, isFaceOf_setOf_add_smul_sub_mem hX.convex x₀⟩
  have hFL : (F : Set (Y × ℝ)) ⊆ X ∩ Prod.fst ⁻¹' (A : Set Y) :=
    hL.setOf_add_smul_sub_mem_subset hx₀L
  have hx₀F : x₀ ∈ (F : Set (Y × ℝ)) := ⟨hx₀, 1, one_pos, by simpa using hx₀⟩
  have hFA : Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hFL hx).2
  refine ⟨F, ⟨x₀, hx₀F⟩,
    (hX.carried_iff_exists_mem_relint F ⟨x₀, hx₀F⟩ A hFA).2 ⟨y, ⟨x₀, hx₀F, hx₀y⟩, hri⟩, ?_⟩
  rintro x ⟨-, ε, hε, hw⟩ μ hμ hxμ
  have h1 : (1 + ε)⁻¹ * (1 + ε) = 1 := inv_mul_cancel₀ (by positivity)
  -- The convex combination of `x₀ + ε • (x₀ - x)` and `x + μ • v` is `x₀ + c • v`, `c > 0`.
  have hmem : x₀ + ((1 + ε)⁻¹ * ε * μ) • v ∈ X := by
    have := hX.convex hw hxμ (a := (1 + ε)⁻¹) (b := (1 + ε)⁻¹ * ε) (by positivity)
      (by positivity) (by linear_combination h1)
    convert this using 1
    linear_combination (norm := module) (-h1) • x₀
  have hle := hmax _ hmem (by simp [hv, hx₀y])
  rw [map_add, map_smul, smul_eq_mul] at hle
  have : 0 < (1 + ε)⁻¹ * ε * μ * g v := by positivity
  linarith

/-- Clause (c) of `lem:projection-count`: a thick nonempty face `A` of `π '' X` carries a nonempty
upper face of `X`, namely `F_X(x⁺)` for the top point `x⁺` of the fibre over a relative interior
point of `A`; so `up(A) ≥ 1`. (Thickness is not needed for this: for a flat `A` the full lift itself
is upper.) -/
theorem PolytopeSet.exists_upper_carried_of_thick {X : Set (Y × ℝ)} (hX : PolytopeSet X)
    (A : Face (Prod.fst '' X)) (hA : (A : Set Y).Nonempty)
    (_hthick : ∃ y ∈ (A : Set Y), ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧ (y, z₁) ∈ X ∧ (y, z₂) ∈ X) :
    ∃ F : Face X, (F : Set (Y × ℝ)).Nonempty ∧
      (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
        ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
          (A : Set Y) ⊆ (A' : Set Y)) ∧
      ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ → x + μ • ((0 : Y), (1 : ℝ)) ∉ X :=
  exists_carried_forall_add_smul_notMem hX A hA (LinearMap.snd ℝ Y ℝ) _ rfl (by simp)

/-- Clause (c) of `lem:projection-count`: a thick nonempty face `A` of `π '' X` carries a nonempty
lower face of `X`, namely `F_X(x⁻)` for the bottom point `x⁻` of the fibre over a relative interior
point of `A`; so `low(A) ≥ 1`. (Thickness is not needed for this either.) -/
theorem PolytopeSet.exists_lower_carried_of_thick {X : Set (Y × ℝ)} (hX : PolytopeSet X)
    (A : Face (Prod.fst '' X)) (hA : (A : Set Y).Nonempty)
    (_hthick : ∃ y ∈ (A : Set Y), ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧ (y, z₁) ∈ X ∧ (y, z₂) ∈ X) :
    ∃ F : Face X, (F : Set (Y × ℝ)).Nonempty ∧
      (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
        ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
          (A : Set Y) ⊆ (A' : Set Y)) ∧
      ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ → x - μ • ((0 : Y), (1 : ℝ)) ∉ X := by
  obtain ⟨F, hF, hcar, hlow⟩ := exists_carried_forall_add_smul_notMem hX A hA
    (-LinearMap.snd ℝ Y ℝ) (-((0 : Y), (1 : ℝ))) (by simp) (by simp)
  refine ⟨F, hF, hcar, fun x hx μ hμ ↦ ?_⟩
  rw [sub_eq_add_neg, ← smul_neg]
  exact hlow x hx μ hμ

/-- Clause (c) of `lem:projection-count`: if `A` is thick, the number `c(A)` of nonempty faces of
`X` carried by `A` is `1 + up(A) + low(A)`: the full lift (neither upper nor lower), and the
others, each exactly one of upper and lower. -/
theorem PolytopeSet.natCard_carried_eq_one_add_add_of_thick {X : Set (Y × ℝ)}
    (hX : PolytopeSet X) (A : Face (Prod.fst '' X)) (hA : (A : Set Y).Nonempty)
    (hthick : ∃ y ∈ (A : Set Y), ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧ (y, z₁) ∈ X ∧ (y, z₂) ∈ X) :
    Nat.card {F : Face X // (F : Set (Y × ℝ)).Nonempty ∧
      (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
        ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
          (A : Set Y) ⊆ (A' : Set Y))} =
      1 + Nat.card {F : Face X // (F : Set (Y × ℝ)).Nonempty ∧
          (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
            ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
              (A : Set Y) ⊆ (A' : Set Y)) ∧
          ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ → x + μ • ((0 : Y), (1 : ℝ)) ∉ X} +
        Nat.card {F : Face X // (F : Set (Y × ℝ)).Nonempty ∧
          (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
            ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
              (A : Set Y) ⊆ (A' : Set Y)) ∧
          ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ → x - μ • ((0 : Y), (1 : ℝ)) ∉ X} := by
  have := hX.finite_face
  have hL := IsFaceOf.inter_preimage_fst hX.convex A.isFaceOf
  have hLA := image_fst_inter_preimage (X := X) A
  have hnot := hX.not_upper_not_lower_inter_preimage_fst A hA hthick
  refine natCard_eq_one_add_add ⟨_, hL⟩ (fun F ↦ ⟨fun ⟨hF, hcar⟩ ↦ ?_, ?_⟩) ?_ ?_ ?_
  · by_cases hFL : F = ⟨_, hL⟩
    · exact Or.inl hFL
    · have hne : (F : Set (Y × ℝ)) ≠ X ∩ Prod.fst ⁻¹' (A : Set Y) := fun h ↦
        hFL (SetLike.coe_injective h)
      rcases Xor.or (hX.xor_upper_lower_of_carried A hA hthick F hF hcar hne) with h | h
      · exact Or.inr (Or.inl ⟨hF, hcar, h⟩)
      · exact Or.inr (Or.inr ⟨hF, hcar, h⟩)
  · rintro (rfl | ⟨hF, hcar, -⟩ | ⟨hF, hcar, -⟩)
    · exact ⟨nonempty_inter_preimage_fst A hA, hLA.subset, fun A' hA' ↦ hLA.symm.subset.trans hA'⟩
    · exact ⟨hF, hcar⟩
    · exact ⟨hF, hcar⟩
  · rintro F ⟨hF, hcar, hup⟩ ⟨-, -, hlow⟩
    exact not_upper_and_lower hX A hA hthick F hF hcar ⟨hup, hlow⟩
  · rintro ⟨-, -, hup⟩
    exact hnot.1 hup
  · rintro ⟨-, -, hlow⟩
    exact hnot.2 hlow

/-- Clause (d) of `lem:projection-count`: `s(X) = s(π '' X) + ∑_{A thick} (up(A) + low(A))`, the
sum over the nonempty thick faces `A` of `π '' X`. Group the faces of `X` by carrier
(`PolytopeSet.faceCount_eq_finsum_carried`); a flat `A` carries one face
(`PolytopeSet.natCard_carried_eq_one_of_flat`) and a thick one `1 + up(A) + low(A)`
(`PolytopeSet.natCard_carried_eq_one_add_add_of_thick`). -/
theorem PolytopeSet.faceCount_eq_add_finsum_thick {X : Set (Y × ℝ)} (hX : PolytopeSet X) :
    faceCount X = faceCount (Prod.fst '' X) +
      ∑ᶠ A : {A : Face (Prod.fst '' X) // (A : Set Y).Nonempty ∧
          ∃ y ∈ (A : Set Y), ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧ (y, z₁) ∈ X ∧ (y, z₂) ∈ X},
        (Nat.card {F : Face X // (F : Set (Y × ℝ)).Nonempty ∧
            (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A.1 : Set Y) ∧
              ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
                (A.1 : Set Y) ⊆ (A' : Set Y)) ∧
            ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ → x + μ • ((0 : Y), (1 : ℝ)) ∉ X} +
          Nat.card {F : Face X // (F : Set (Y × ℝ)).Nonempty ∧
            (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A.1 : Set Y) ∧
              ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
                (A.1 : Set Y) ⊆ (A' : Set Y)) ∧
            ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ → x - μ • ((0 : Y), (1 : ℝ)) ∉ X}) := by
  have := (polytopeSet_image_fst hX).finite_face
  rw [hX.faceCount_eq_finsum_carried, faceCount]
  refine finsum_eq_natCard_add_finsum (α := Face (Prod.fst '' X))
    (fun A ↦ (hX.natCard_carried_eq_one_add_add_of_thick A.1 A.2.1 A.2.2).trans (add_assoc _ _ _))
    fun A hth ↦ hX.natCard_carried_eq_one_of_flat A.1 A.2 ?_
  intro y hy z₁ z₂ h₁ h₂
  by_contra hne
  exact hth ⟨y, hy, z₁, z₂, hne, h₁, h₂⟩

/-- Clause (d) of `lem:projection-count`: `s(π '' X) + 2 #{A thick} ≤ s(X)`, since `up(A) ≥ 1` and
`low(A) ≥ 1` for every thick `A` (`PolytopeSet.exists_upper_carried_of_thick`,
`PolytopeSet.exists_lower_carried_of_thick`). -/
theorem PolytopeSet.faceCount_add_two_mul_natCard_thick_le {X : Set (Y × ℝ)}
    (hX : PolytopeSet X) :
    faceCount (Prod.fst '' X) + 2 * Nat.card {A : Face (Prod.fst '' X) // (A : Set Y).Nonempty ∧
      ∃ y ∈ (A : Set Y), ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧ (y, z₁) ∈ X ∧ (y, z₂) ∈ X} ≤ faceCount X := by
  have := (polytopeSet_image_fst hX).finite_face
  have := hX.finite_face
  rw [hX.faceCount_eq_add_finsum_thick]
  refine Nat.add_le_add_left (two_mul_natCard_le_finsum fun A ↦ ?_) _
  exact Nat.add_le_add (one_le_natCard (hX.exists_upper_carried_of_thick A.1 A.2.1 A.2.2))
    (one_le_natCard (hX.exists_lower_carried_of_thick A.1 A.2.1 A.2.2))

end KalaiD5
