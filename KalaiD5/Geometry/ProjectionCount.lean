module

public import KalaiD5.Geometry.AffineTransport
public import KalaiD5.Geometry.RelInterior

@[expose] public section

/-!
# Projection along a line: grouping by carrier and the width dichotomy

Blueprint node `lem:projection-count`, clauses (a) and (b)
(`blueprint/src/chapters/hyperplane.tex`), which makes precise the lifting count of `manuscript/kalai_d5_reduced.tex`, L159–L163.

Let `Y` be a real vector space (no finite dimension, no topology), `X ⊆ Y × ℝ` a polytope,
`π = Prod.fst`, `K = π '' X` (a polytope by `PolytopeSet.image`) and `e = (0, 1)`. For a face `A` of
`K` the *full lift* is `X ∩ π ⁻¹' A`, written inline. For a face `F` of `X`, `A` *carries* `F` when
`A` is the smallest face of `K` containing `π '' F`; this is the inline proposition

  `π '' F ⊆ A ∧ ∀ A' : Face K, π '' F ⊆ A' → A ⊆ A'`.

The relative-interior predicate of `lem:relint-points` is written with the file-local notation
`𝓕[A] b = A`, copied verbatim from `KalaiD5.Geometry.RelInterior`: `𝓕[C] b` unfolds to
`{x | x ∈ C ∧ ∃ ε : ℝ, 0 < ε ∧ b + ε • (b - x) ∈ C}`. No new definition is made.

* (a) `IsFaceOf.inter_preimage_fst`: the full lift of a face of `π '' X` is a face of `X`;
  `PolytopeSet.existsUnique_carrier`: every nonempty face of `X` has a unique carrier, namely
  `F_K(b)` for a relative interior point `b` of `π '' F`;
  `PolytopeSet.carried_iff_exists_mem_relint`: `A ⊇ π '' F` carries `F` iff `π '' F` meets the
  relative interior of `A` (`PolytopeSet.forall_face_subset_iff_exists_mem_relint`);
  `PolytopeSet.faceCount_eq_finsum_carried`: grouping the nonempty faces of `X` by their carrier,
  `s(X) = ∑_A c(A)` over the nonempty faces `A` of `K`.
* (b) `PolytopeSet.exists_ne_mem_fibre_iff_mem_vectorSpan`: `A` is thick (some fibre over `A` has
  two points) iff `e` lies in the vector span of the full lift;
  `PolytopeSet.exists_ne_mem_fibre_iff_forall_relint`: `A` is thick iff the fibre over every
  relative interior point of `A` has two points;
  `PolytopeSet.exists_affineMap_graph_of_flat`: if `A` is flat the full lift is the graph of an
  affine function over `A` (a functional vanishing on the vector span of the full lift and not on
  `e`, `Submodule.exists_dual_map_eq_bot_of_notMem`);
  `PolytopeSet.natCard_carried_eq_one_of_flat`: then the full lift is the only face carried by `A`.

Clauses (c) and (d) of `lem:projection-count` (roof cells and the final count) are not in this
file.
-/

open Set

namespace KalaiD5

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- `𝓕[C] b` is the set `F_C(b)` of `lem:relint-points`: the points `x ∈ C` whose segment through
`b` extends beyond `b` inside `C`. Copied verbatim from `KalaiD5.Geometry.RelInterior`; for a face
`A`, `𝓕[A] b = A` is the relative-interior predicate. -/
local notation "𝓕[" C "] " b:max => Set.ofPred fun x ↦ x ∈ C ∧ ∃ ε : ℝ, 0 < ε ∧ b + ε • (b - x) ∈ C

/-- The cardinality of a finite type is the sum of the cardinalities of the fibres of any map
`f : α → β` to a finite type. (A private copy of the lemma of `KalaiD5.Counting.FlagFibres`.) -/
private theorem natCard_eq_finsum_fiber {α β : Type*} [Finite α] [Finite β] (f : α → β) :
    Nat.card α = ∑ᶠ b : β, Nat.card {a // f a = b} := by
  have := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, ← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv f).symm

/-- The projection of a polytope in `Y × ℝ` to `Y` is a polytope (`PolytopeSet.image`). -/
private theorem polytopeSet_image_fst {X : Set (Y × ℝ)} (hX : PolytopeSet X) :
    PolytopeSet (Prod.fst '' X) := by
  simpa using hX.image (LinearMap.fst ℝ Y ℝ).toAffineMap

/-- Clause (a) of `lem:projection-count`: for a face `A` of `π '' X` (`X` convex), the full lift
`X ∩ π ⁻¹' A` is a face of `X`. Its projection is `A` by `Set.image_inter_preimage`. The proof is
the direct one (an open segment of `X` meeting the lift projects to an open segment of `π '' X`
meeting `A`), so no exposing functional of `A` is needed. -/
theorem IsFaceOf.inter_preimage_fst {X : Set (Y × ℝ)} (hX : Convex ℝ X) {A : Set Y}
    (hA : IsFaceOf A (Prod.fst '' X)) : IsFaceOf (X ∩ Prod.fst ⁻¹' A) X := by
  refine ⟨hX.inter (hA.convex.linear_preimage (LinearMap.fst ℝ Y ℝ)), inter_subset_left, ?_⟩
  rintro x₁ hx₁ x₂ hx₂ x ⟨-, hxA⟩ ⟨a, b, ha, hb, hab, rfl⟩
  -- The projection of the open segment is the open segment of the projections.
  exact ⟨hx₁, hA.isExtreme.2 (mem_image_of_mem _ hx₁) (mem_image_of_mem _ hx₂) hxA
    ⟨a, b, ha, hb, hab, by simp⟩⟩

/-- The full lift of a nonempty face `A` of `π '' X` is nonempty. -/
private theorem nonempty_inter_preimage_fst {X : Set (Y × ℝ)} (A : Face (Prod.fst '' X))
    (hA : (A : Set Y).Nonempty) : (X ∩ Prod.fst ⁻¹' (A : Set Y)).Nonempty := by
  obtain ⟨y, hy⟩ := hA
  obtain ⟨x, hx, rfl⟩ := A.isFaceOf.isExtreme.subset hy
  exact ⟨x, hx, hy⟩

/-- The full lift of a face `A` of `π '' X` projects onto `A`. -/
private theorem image_fst_inter_preimage {X : Set (Y × ℝ)} (A : Face (Prod.fst '' X)) :
    Prod.fst '' (X ∩ Prod.fst ⁻¹' (A : Set Y)) = (A : Set Y) := by
  rw [image_inter_preimage]
  exact inter_eq_right.2 A.isFaceOf.isExtreme.subset

/-- Two carriers of the same face are equal. -/
private theorem carrier_unique {X : Set (Y × ℝ)} {F : Face X} {A₁ A₂ : Face (Prod.fst '' X)}
    (h₁ : Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A₁ : Set Y) ∧
      ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
        (A₁ : Set Y) ⊆ (A' : Set Y))
    (h₂ : Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A₂ : Set Y) ∧
      ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
        (A₂ : Set Y) ⊆ (A' : Set Y)) :
    A₁ = A₂ :=
  SetLike.coe_injective (subset_antisymm (h₁.2 A₂ h₂.1) (h₂.2 A₁ h₁.1))

/-- Clause (a) of `lem:projection-count`: every nonempty face `F` of a polytope `X ⊆ Y × ℝ` has a
unique carrier, the smallest face `A` of `π '' X` containing `π '' F`. It is `F_K(b)` for a relative
interior point `b` of the polytope `π '' F` (`PolytopeSet.exists_setOf_add_smul_sub_mem_eq`,
`IsFaceOf.setOf_add_smul_sub_mem_subset`). -/
theorem PolytopeSet.existsUnique_carrier {X : Set (Y × ℝ)} (hX : PolytopeSet X) (F : Face X)
    (hF : (F : Set (Y × ℝ)).Nonempty) :
    ∃! A : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
      ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
        (A : Set Y) ⊆ (A' : Set Y) := by
  have hK := polytopeSet_image_fst hX
  have hT := polytopeSet_image_fst (F.isFaceOf.polytopeSet hX)
  have hTK : Prod.fst '' (F : Set (Y × ℝ)) ⊆ Prod.fst '' X :=
    image_mono F.isFaceOf.isExtreme.subset
  obtain ⟨b, hb, hri⟩ := hT.exists_setOf_add_smul_sub_mem_eq (hF.image Prod.fst)
  have hcar : Prod.fst '' (F : Set (Y × ℝ)) ⊆
      (⟨_, isFaceOf_setOf_add_smul_sub_mem hK.convex b⟩ : Face (Prod.fst '' X)) ∧
      ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
        ((⟨_, isFaceOf_setOf_add_smul_sub_mem hK.convex b⟩ : Face (Prod.fst '' X)) : Set Y) ⊆
          (A' : Set Y) := by
    refine ⟨fun x hx ↦ ?_, fun A' hA' ↦ A'.isFaceOf.setOf_add_smul_sub_mem_subset (hA' hb)⟩
    obtain ⟨-, ε, hε, h⟩ := hri.symm.subset hx
    exact ⟨hTK hx, ε, hε, hTK h⟩
  exact ⟨_, hcar, fun A hA ↦ carrier_unique hA hcar⟩

/-- Clause (a) of `lem:projection-count`: a face `A` of `π '' X` containing `π '' F` carries the
nonempty face `F` iff `π '' F` meets the relative interior of `A` (`lem:relint-points` (f), that is
`PolytopeSet.forall_face_subset_iff_exists_mem_relint` with `T = π '' F`). -/
theorem PolytopeSet.carried_iff_exists_mem_relint {X : Set (Y × ℝ)} (hX : PolytopeSet X)
    (F : Face X) (hF : (F : Set (Y × ℝ)).Nonempty) (A : Face (Prod.fst '' X))
    (hFA : Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y)) :
    (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
      ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
        (A : Set Y) ⊆ (A' : Set Y)) ↔
      ∃ b ∈ Prod.fst '' (F : Set (Y × ℝ)), 𝓕[(A : Set Y)] b = (A : Set Y) := by
  rw [and_iff_right hFA]
  exact (polytopeSet_image_fst hX).forall_face_subset_iff_exists_mem_relint A
    (polytopeSet_image_fst (F.isFaceOf.polytopeSet hX)) (hF.image _) hFA

/-- Clause (a) of `lem:projection-count` (grouping): the number of nonempty faces of a polytope
`X ⊆ Y × ℝ` is the sum, over the nonempty faces `A` of `π '' X`, of the number `c(A)` of nonempty
faces of `X` carried by `A`. -/
theorem PolytopeSet.faceCount_eq_finsum_carried {X : Set (Y × ℝ)} (hX : PolytopeSet X) :
    faceCount X = ∑ᶠ A : {A : Face (Prod.fst '' X) // (A : Set Y).Nonempty},
      Nat.card {F : Face X // (F : Set (Y × ℝ)).Nonempty ∧
        (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A.1 : Set Y) ∧
          ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
            (A.1 : Set Y) ⊆ (A' : Set Y))} := by
  have := hX.finite_face
  have := (polytopeSet_image_fst hX).finite_face
  -- The carrier map `κ`, from the nonempty faces of `X` to the nonempty faces of `π '' X`.
  have hκ : ∀ F : {F : Face X // (F : Set (Y × ℝ)).Nonempty}, ∃ A : Face (Prod.fst '' X),
      Prod.fst '' (F.1 : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
        ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F.1 : Set (Y × ℝ)) ⊆ (A' : Set Y) →
          (A : Set Y) ⊆ (A' : Set Y) :=
    fun F ↦ (hX.existsUnique_carrier F.1 F.2).exists
  let κ : {F : Face X // (F : Set (Y × ℝ)).Nonempty} →
      {A : Face (Prod.fst '' X) // (A : Set Y).Nonempty} :=
    fun F ↦ ⟨(hκ F).choose, (F.2.image Prod.fst).mono (hκ F).choose_spec.1⟩
  have hiff : ∀ (A : {A : Face (Prod.fst '' X) // (A : Set Y).Nonempty})
      (F : {F : Face X // (F : Set (Y × ℝ)).Nonempty}), κ F = A ↔
        (Prod.fst '' (F.1 : Set (Y × ℝ)) ⊆ (A.1 : Set Y) ∧
          ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F.1 : Set (Y × ℝ)) ⊆ (A' : Set Y) →
            (A.1 : Set Y) ⊆ (A' : Set Y)) := by
    intro A F
    rw [Subtype.ext_iff]
    constructor
    · rintro h
      rw [← h]
      exact (hκ F).choose_spec
    · intro h
      exact carrier_unique (hκ F).choose_spec h
  rw [faceCount, natCard_eq_finsum_fiber κ]
  exact finsum_congr fun A ↦ Nat.card_congr ((Equiv.subtypeEquivRight (hiff A)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun F : Face X ↦ (F : Set (Y × ℝ)).Nonempty)
      fun F : Face X ↦ Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A.1 : Set Y) ∧
        ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
          (A.1 : Set Y) ⊆ (A' : Set Y)))

/-- Clause (b) of `lem:projection-count` (width): a nonempty face `A` of `π '' X` is thick (the
fibre of `X` over some point of `A` has two points) iff `e = (0, 1)` lies in the vector span of the
full lift `X ∩ π ⁻¹' A`. For the converse, a relative interior point `x₀` of the full lift is a core
point relative to its direction (`PolytopeSet.setOf_add_smul_sub_mem_eq_iff_core`), so
`x₀ + t • e` lies in it for some `t > 0`. -/
theorem PolytopeSet.exists_ne_mem_fibre_iff_mem_vectorSpan {X : Set (Y × ℝ)} (hX : PolytopeSet X)
    (A : Face (Prod.fst '' X)) (hA : (A : Set Y).Nonempty) :
    (∃ y ∈ (A : Set Y), ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧ (y, z₁) ∈ X ∧ (y, z₂) ∈ X) ↔
      ((0 : Y), (1 : ℝ)) ∈ vectorSpan ℝ (X ∩ Prod.fst ⁻¹' (A : Set Y)) := by
  constructor
  · rintro ⟨y, hy, z₁, z₂, hne, h₁, h₂⟩
    have hmem := vsub_mem_vectorSpan ℝ (s := X ∩ Prod.fst ⁻¹' (A : Set Y))
      (show (y, z₁) ∈ X ∩ Prod.fst ⁻¹' (A : Set Y) from ⟨h₁, hy⟩)
      (show (y, z₂) ∈ X ∩ Prod.fst ⁻¹' (A : Set Y) from ⟨h₂, hy⟩)
    have hz : z₁ - z₂ ≠ 0 := sub_ne_zero.2 hne
    have he : ((0 : Y), (1 : ℝ)) = (z₁ - z₂)⁻¹ • ((y, z₁) -ᵥ (y, z₂)) := by
      ext
      · simp
      · simp [inv_mul_cancel₀ hz]
    rw [he]
    exact Submodule.smul_mem _ _ hmem
  · intro he
    have hL := (IsFaceOf.inter_preimage_fst hX.convex A.isFaceOf).polytopeSet hX
    obtain ⟨x₀, hx₀, hri⟩ := hL.exists_setOf_add_smul_sub_mem_eq (nonempty_inter_preimage_fst A hA)
    obtain ⟨t, ht, hxt⟩ := (hL.setOf_add_smul_sub_mem_eq_iff_core hx₀).1 hri _ he
    refine ⟨x₀.1, hx₀.2, x₀.2, x₀.2 + t, by linarith, hx₀.1, ?_⟩
    have hpt : (x₀.1, x₀.2 + t) = x₀ + t • ((0 : Y), (1 : ℝ)) := by
      ext <;> simp
    rw [hpt]
    exact hxt.1

/-- Clause (b) of `lem:projection-count` (width): a nonempty face `A` of `π '' X` is thick (the
fibre over some `y₀ ∈ A` has two points) iff the fibre over every relative interior point `y` of
`A` (`𝓕[A] y = A`) has two points. For the forward direction, `y + s • (y - y₀) ∈ A` for some
`s > 0`; lifting it to `x₂ ∈ X` and taking `θ = s / (1 + s)`, the points
`θ • (y₀, zᵢ) + (1 - θ) • x₂` are two points of `X` over `y`. The blueprint reaches the same
convex combination through `e ∈ vectorSpan`; starting from the two given points over `y₀` avoids
that detour. -/
theorem PolytopeSet.exists_ne_mem_fibre_iff_forall_relint {X : Set (Y × ℝ)} (hX : PolytopeSet X)
    (A : Face (Prod.fst '' X)) (hA : (A : Set Y).Nonempty) :
    (∃ y ∈ (A : Set Y), ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧ (y, z₁) ∈ X ∧ (y, z₂) ∈ X) ↔
      ∀ y ∈ (A : Set Y), 𝓕[(A : Set Y)] y = (A : Set Y) →
        ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧ (y, z₁) ∈ X ∧ (y, z₂) ∈ X := by
  constructor
  · rintro ⟨y₀, hy₀, z₁, z₂, hne, h₁, h₂⟩ y _ hri
    obtain ⟨-, s, hs, hy₂⟩ := hri.symm.subset hy₀
    obtain ⟨x₂, hx₂, hx₂y⟩ := A.isFaceOf.isExtreme.subset hy₂
    have h1s : (1 + s)⁻¹ * (1 + s) = 1 := inv_mul_cancel₀ (by positivity)
    have ha : 0 < s * (1 + s)⁻¹ := by positivity
    have hb : 0 < (1 + s)⁻¹ := by positivity
    have hab : s * (1 + s)⁻¹ + (1 + s)⁻¹ = 1 := by linear_combination h1s
    -- The point of the segment from `(y₀, z)` to `x₂` lying over `y`.
    have hpt : ∀ z : ℝ, (y, s * (1 + s)⁻¹ * z + (1 + s)⁻¹ * x₂.2) =
        (s * (1 + s)⁻¹) • (y₀, z) + (1 + s)⁻¹ • x₂ := by
      intro z
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, hx₂y]
        linear_combination (norm := module) (-h1s) • y
      · simp
    refine ⟨_, _, ?_, (hpt z₁).symm ▸ hX.convex h₁ hx₂ ha.le hb.le hab,
      (hpt z₂).symm ▸ hX.convex h₂ hx₂ ha.le hb.le hab⟩
    intro h
    exact hne (mul_left_cancel₀ ha.ne' (by linarith))
  · intro h
    obtain ⟨y, hy, hri⟩ :=
      (A.isFaceOf.polytopeSet (polytopeSet_image_fst hX)).exists_setOf_add_smul_sub_mem_eq hA
    exact ⟨y, hy, h y hy hri⟩

/-- Clause (b) of `lem:projection-count`: if a nonempty face `A` of `π '' X` is flat (every fibre
over `A` has at most one point), the full lift `X ∩ π ⁻¹' A` is the graph of an affine function
`f` over `A`. By `PolytopeSet.exists_ne_mem_fibre_iff_mem_vectorSpan`, `e` is not in the vector span
of the full lift, so a functional `Λ` vanishes on that span with `Λ e ≠ 0`
(`Submodule.exists_dual_map_eq_bot_of_notMem`); `Λ` is constant on the full lift, and
`f y = (Λ x₀ - Λ (y, 0)) / Λ e`. -/
theorem PolytopeSet.exists_affineMap_graph_of_flat {X : Set (Y × ℝ)} (hX : PolytopeSet X)
    (A : Face (Prod.fst '' X)) (hA : (A : Set Y).Nonempty)
    (hflat : ∀ y ∈ (A : Set Y), ∀ z₁ z₂ : ℝ, (y, z₁) ∈ X → (y, z₂) ∈ X → z₁ = z₂) :
    ∃ f : Y →ᵃ[ℝ] ℝ, X ∩ Prod.fst ⁻¹' (A : Set Y) = (fun y ↦ (y, f y)) '' (A : Set Y) := by
  have he : ((0 : Y), (1 : ℝ)) ∉ vectorSpan ℝ (X ∩ Prod.fst ⁻¹' (A : Set Y)) := by
    rw [← hX.exists_ne_mem_fibre_iff_mem_vectorSpan A hA]
    rintro ⟨y, hy, z₁, z₂, hne, h₁, h₂⟩
    exact hne (hflat y hy z₁ z₂ h₁ h₂)
  obtain ⟨Λ, hΛe, hΛ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem he inferInstance
  have hΛ0 : ∀ v ∈ vectorSpan ℝ (X ∩ Prod.fst ⁻¹' (A : Set Y)), Λ v = 0 := fun v hv ↦ by
    have : Λ v ∈ (vectorSpan ℝ (X ∩ Prod.fst ⁻¹' (A : Set Y))).map Λ :=
      Submodule.mem_map_of_mem hv
    rwa [hΛ, Submodule.mem_bot] at this
  obtain ⟨x₀, hx₀⟩ := nonempty_inter_preimage_fst A hA
  set c := Λ ((0 : Y), (1 : ℝ)) with hc
  let f : Y →ᵃ[ℝ] ℝ := AffineMap.const ℝ Y (c⁻¹ * Λ x₀) -
    (c⁻¹ • (Λ ∘ₗ LinearMap.inl ℝ Y ℝ)).toAffineMap
  have hf : ∀ y, f y = c⁻¹ * Λ x₀ - c⁻¹ * Λ (y, 0) := fun y ↦ by simp [f]
  -- The second coordinate of a point of the full lift is `f` of the first.
  have key : ∀ x ∈ X ∩ Prod.fst ⁻¹' (A : Set Y), x.2 = f x.1 := by
    intro x hx
    have h0 : Λ x - Λ x₀ = 0 := by
      rw [← map_sub]
      exact hΛ0 _ (vsub_mem_vectorSpan ℝ hx hx₀)
    have hsplit : Λ x = Λ (x.1, 0) + x.2 * c := by
      conv_lhs => rw [show x = (x.1, 0) + x.2 • ((0 : Y), (1 : ℝ)) by ext <;> simp]
      rw [map_add, map_smul, smul_eq_mul]
    rw [hf]
    field_simp
    linarith
  refine ⟨f, subset_antisymm ?_ ?_⟩
  · intro x hx
    exact ⟨x.1, hx.2, Prod.ext rfl (key x hx).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := A.isFaceOf.isExtreme.subset hy
    have hxL : x ∈ X ∩ Prod.fst ⁻¹' (A : Set Y) := ⟨hx, hy⟩
    convert hxL using 1
    exact Prod.ext rfl (key x hxL).symm

/-- Clause (b) of `lem:projection-count`: if a nonempty face `A` of `π '' X` is flat, the full lift
is the only nonempty face of `X` carried by `A`, so `c(A) = 1`. A face `F` carried by `A` is a face
of the full lift `σ '' A`, with `σ y = (y, f y)` affine and injective, so `σ ⁻¹' F` is a face of `A`
(`IsFaceOf.preimage_of_injective`); it meets the relative interior of `A`
(`PolytopeSet.carried_iff_exists_mem_relint`), hence is `A`, and `F = σ '' A`. -/
theorem PolytopeSet.natCard_carried_eq_one_of_flat {X : Set (Y × ℝ)} (hX : PolytopeSet X)
    (A : Face (Prod.fst '' X)) (hA : (A : Set Y).Nonempty)
    (hflat : ∀ y ∈ (A : Set Y), ∀ z₁ z₂ : ℝ, (y, z₁) ∈ X → (y, z₂) ∈ X → z₁ = z₂) :
    Nat.card {F : Face X // (F : Set (Y × ℝ)).Nonempty ∧
      (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
        ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
          (A : Set Y) ⊆ (A' : Set Y))} = 1 := by
  obtain ⟨f, hf⟩ := hX.exists_affineMap_graph_of_flat A hA hflat
  have hL := IsFaceOf.inter_preimage_fst hX.convex A.isFaceOf
  have hLA := image_fst_inter_preimage (X := X) A
  let σ : Y →ᵃ[ℝ] Y × ℝ := (AffineMap.id ℝ Y).prod f
  have hσ : Function.Injective σ := fun y y' h ↦ congrArg Prod.fst h
  have hσA : X ∩ Prod.fst ⁻¹' (A : Set Y) = σ '' (A : Set Y) := hf
  refine Nat.card_eq_one_iff_exists.2 ⟨⟨⟨_, hL⟩, nonempty_inter_preimage_fst A hA,
    hLA.subset, fun A' hA' ↦ hLA.symm.subset.trans hA'⟩, ?_⟩
  rintro ⟨F, hFne, hFA, hmin⟩
  have hFL : (F : Set (Y × ℝ)) ⊆ X ∩ Prod.fst ⁻¹' (A : Set Y) :=
    fun x hx ↦ ⟨F.isFaceOf.isExtreme.subset hx, hFA (mem_image_of_mem _ hx)⟩
  have hFσ : IsFaceOf (F : Set (Y × ℝ)) (σ '' (A : Set Y)) := by
    rw [← hσA]
    exact F.isFaceOf.of_subset hL hFL
  obtain ⟨hG, hσG⟩ := IsFaceOf.preimage_of_injective σ hσ hFσ
  obtain ⟨_, ⟨x, hx, rfl⟩, hri⟩ :=
    (hX.carried_iff_exists_mem_relint F hFne A hFA).1 ⟨hFA, hmin⟩
  -- The point `x ∈ F` is `σ (x.1)`, so `x.1 ∈ σ ⁻¹' F`.
  obtain ⟨y, -, hyx⟩ := hσA ▸ hFL hx
  have hy : y = x.1 := by rw [← hyx]; rfl
  have hbG : x.1 ∈ σ ⁻¹' (F : Set (Y × ℝ)) := by
    rw [mem_preimage, ← hy, hyx]
    exact hx
  have hAG : (A : Set Y) ⊆ σ ⁻¹' (F : Set (Y × ℝ)) :=
    hri.symm.subset.trans (hG.setOf_add_smul_sub_mem_subset hbG)
  refine Subtype.ext (SetLike.coe_injective (subset_antisymm hFL ?_))
  show X ∩ Prod.fst ⁻¹' (A : Set Y) ⊆ (F : Set (Y × ℝ))
  rw [hσA, ← hσG]
  exact image_mono hAG

end KalaiD5
