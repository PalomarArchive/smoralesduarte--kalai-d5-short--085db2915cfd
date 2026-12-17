module

public import KalaiD5.Geometry.ProjectionRoofs

@[expose] public section

/-!
# Projection along a line in a vector space: the projection count, transported from `W × ℝ`

Blueprint node `lem:hyp-proj-setting`, clause (b) (`blueprint/src/chapters/hyperplane.tex`), which
restates `lem:projection-count` for the quotient map along a line; manuscript
`manuscript/kalai_d5_reduced.tex`, L159–L162 ("For any projection along a line, group faces
by the smallest image face `A` containing their projection. Its full lift counts once. If the width
over `relint A` is positive, count also the upper and lower roof cells carried by `A` ...") and
L195–L199 (the same count, used for a projection of `P` along a line onto `K`).

Setting: `V` is a real vector space, `P ⊆ V` a polytope, `e ∈ V` with `e ≠ 0`,
`π = (ℝ ∙ e).mkQ : V → V ⧸ ℝ ∙ e` and `K = π '' P`. No dimension, centring or face-count hypothesis
is made; the finite dimension of `V` is not needed either. The notions of `lem:projection-count` are
written inline, with no new definition, for faces `A` of `K` and `F` of `P`:
* the full lift of `A`: `P ∩ π ⁻¹' A`;
* `A` carries `F`: `π '' F ⊆ A ∧ ∀ A' : Face K, π '' F ⊆ A' → A ⊆ A'`;
* `A` is thick: `∃ y ∈ A, ∃ x₁ ∈ P, ∃ x₂ ∈ P, x₁ ≠ x₂ ∧ π x₁ = y ∧ π x₂ = y`;
* `F` is upper: `∀ x ∈ F, ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P`, and lower: the same with `x - μ • e`.

Main results:
* `exists_linearEquiv_prod_of_ker_eq` (moved here unchanged from `KalaiD5.Short.HypPolarFibre`):
  for `ker ζ = H` and `ζ p = 1`, the linear isomorphism `Φ x = (x - ζ x • p, ζ x) : E ≃ H × ℝ`;
* `exists_linearEquiv_prod_mkQ`: a subspace `W`, `Φ : V ≃ W × ℝ` with `Φ e = (0, 1)` and
  `ι : W ≃ V ⧸ ℝ ∙ e` with `ι ((Φ x).1) = π x`;
* the conclusions of `lem:projection-count` for `P`, `K`, `π`, `e`:
  `PolytopeSet.existsUnique_carrier_mkQ` (unique carriers),
  `PolytopeSet.not_upper_not_lower_inter_preimage_mkQ` (the full lift of a thick face is neither
  upper nor lower), `PolytopeSet.xor_upper_lower_of_carried_mkQ` (any other face carried by a thick
  face is upper or lower, not both), `PolytopeSet.exists_upper_carried_of_thick_mkQ`,
  `PolytopeSet.exists_lower_carried_of_thick_mkQ` (`up(A) ≥ 1`, `low(A) ≥ 1`) and
  `PolytopeSet.faceCount_eq_add_finsum_thick_mkQ` (`s(P) = s(K) + ∑_{A thick} (up(A) + low(A))`).

Proof (blueprint, proof of (b)): the statements of `KalaiD5.Geometry.ProjectionCount` and
`KalaiD5.Geometry.ProjectionRoofs` apply to the polytope `X = Φ '' P ⊆ W × ℝ`, whose projection is
`Prod.fst '' X = ι ⁻¹' K` because `ι '' (Prod.fst '' (Φ '' Z)) = π '' Z`. Faces correspond along
`Φ` (`F ↦ Φ '' F`) and along `ι` (`A ↦ ι '' A`), by `Face.mapAffineEquiv`; `s(X) = s(P)` and
`s(Prod.fst '' X) = s(K)` (`faceCount_image_affineEquiv`). Carriers correspond since `ι` is
injective; the full lift of `A` maps to that of `ι ⁻¹' A`; fibres map by `Φ`, so thickness is
preserved; and `Φ (x + μ • e) = Φ x + μ • (0, 1)`, so upper and lower faces correspond.
-/

open Set Module

namespace KalaiD5

/-! ### Coordinates adapted to a hyperplane and a line -/

section Coordinates

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Coordinates adapted to a hyperplane.** If `ker ζ = H` and `ζ p = 1`, then
`Φ x = (x - ζ x • p, ζ x)` is a linear isomorphism `E ≃ H × ℝ` (with inverse `(y, s) ↦ y + s • p`). -/
theorem exists_linearEquiv_prod_of_ker_eq {H : Submodule ℝ E} {ζ : Module.Dual ℝ E} {p : E}
    (hker : LinearMap.ker ζ = H) (hp : ζ p = 1) :
    ∃ Φ : E ≃ₗ[ℝ] H × ℝ, ∀ x, ((Φ x).1 : E) = x - ζ x • p ∧ (Φ x).2 = ζ x := by
  subst hker
  have hmem : ∀ x, x - ζ x • p ∈ LinearMap.ker ζ := fun x ↦ by
    rw [LinearMap.mem_ker, map_sub, map_smul, hp, smul_eq_mul, mul_one, sub_self]
  have hH : ∀ y : LinearMap.ker ζ, ζ y = 0 := fun y ↦ y.2
  refine ⟨
    { toFun := fun x ↦ (⟨x - ζ x • p, hmem x⟩, ζ x)
      map_add' := fun x y ↦ by
        ext
        · simp only [map_add, add_smul, Submodule.coe_add, Prod.fst_add]
          abel
        · simp
      map_smul' := fun c x ↦ by
        ext
        · simp [smul_sub, smul_smul]
        · simp
      invFun := fun w ↦ (w.1 : E) + w.2 • p
      left_inv := fun x ↦ by simp
      right_inv := fun w ↦ by
        ext
        · simp [hH, hp]
        · simp [hH, hp] }, fun x ↦ ⟨rfl, rfl⟩⟩

end Coordinates

section Line

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Coordinates adapted to a line** (`lem:hyp-proj-setting` (b)). For `e ≠ 0` there are a
subspace `W` of `V`, a linear isomorphism `Φ : V ≃ W × ℝ` with `Φ e = (0, 1)`, and a linear
isomorphism `ι : W ≃ V ⧸ ℝ ∙ e` with `ι ((Φ x).1) = π x` for the quotient map `π = (ℝ ∙ e).mkQ`.
Take `ζ` with `ζ e = 1` (`Module.Projective.exists_dual_eq_one`), `W = ker ζ`, `Φ` from
`exists_linearEquiv_prod_of_ker_eq`, and `ι = π|_W`: it is injective because `W ∩ ℝ e = 0` and
surjective because `π (x - ζ x • e) = π x`. -/
theorem exists_linearEquiv_prod_mkQ {e : V} (he : e ≠ 0) :
    ∃ (W : Submodule ℝ V) (Φ : V ≃ₗ[ℝ] W × ℝ) (ι : W ≃ₗ[ℝ] V ⧸ ℝ ∙ e),
      Φ e = (0, 1) ∧ ∀ x, ι (Φ x).1 = (ℝ ∙ e).mkQ x := by
  obtain ⟨ζ, hζe⟩ := Module.Projective.exists_dual_eq_one ℝ he
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_prod_of_ker_eq (H := LinearMap.ker ζ) rfl hζe
  have hπe : (ℝ ∙ e).mkQ e = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self e)
  have hπΦ : ∀ x, (ℝ ∙ e).mkQ ((Φ x).1 : V) = (ℝ ∙ e).mkQ x := by
    intro x
    rw [(hΦ x).1, map_sub, map_smul, hπe, smul_zero, sub_zero]
  let ι₀ : LinearMap.ker ζ →ₗ[ℝ] V ⧸ ℝ ∙ e := (ℝ ∙ e).mkQ ∘ₗ (LinearMap.ker ζ).subtype
  have hinj : Function.Injective ι₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hwe : (w : V) ∈ ℝ ∙ e := (Submodule.Quotient.mk_eq_zero _).1 hw
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hwe
    have h0 : ζ (w : V) = 0 := w.2
    rw [← ht, map_smul, hζe, smul_eq_mul, mul_one] at h0
    ext
    rw [← ht, h0, zero_smul, Submodule.coe_zero]
  have hsurj : Function.Surjective ι₀ := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨(Φ x).1, hπΦ x⟩
  refine ⟨LinearMap.ker ζ, Φ, LinearEquiv.ofBijective ι₀ ⟨hinj, hsurj⟩, ?_, hπΦ⟩
  ext
  · rw [(hΦ e).1, hζe, one_smul, sub_self]
    rfl
  · rw [(hΦ e).2, hζe]

end Line

/-! ### Faces along a linear isomorphism -/

section FaceEquiv

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

/-- The library equivalence `Face.mapAffineEquiv` (`G ↦ L '' G`) for a linear isomorphism `L`,
followed by the identity on underlying sets from `Face (L '' S)` to `Face T` for an equation
`L '' S = T` (so that the underlying set stays `L '' G` definitionally). A transport device for
this file only. -/
private def faceEquivOfImageEq (L : M ≃ₗ[ℝ] N) {S : Set M} {T : Set N} (h : L '' S = T) :
    Face S ≃ Face T :=
  (Face.mapAffineEquiv (P := S) L.toAffineEquiv).toEquiv.trans
    { toFun G := ⟨G, by rw [← h]; exact G.isFaceOf⟩
      invFun G := ⟨G, by rw [show L.toAffineEquiv '' S = T from h]; exact G.isFaceOf⟩
      left_inv _ := rfl
      right_inv _ := rfl }

private theorem coe_faceEquivOfImageEq (L : M ≃ₗ[ℝ] N) {S : Set M} {T : Set N} (h : L '' S = T)
    (G : Face S) : (faceEquivOfImageEq L h G : Set N) = L '' G :=
  Face.coe_mapAffineEquiv L.toAffineEquiv G

end FaceEquiv

/-! ### Transport of the notions of `lem:projection-count` -/

section Transport

variable {V W Q : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup Q] [Module ℝ Q] {P : Set V} {e : V} {π : V →ₗ[ℝ] Q} {Φ : V ≃ₗ[ℝ] W × ℝ}
  {ι : W ≃ₗ[ℝ] Q}

/-- `ι (pr₁ (Φ Z)) = π Z`. -/
private theorem image_image_fst_image (hπ : ∀ x, ι (Φ x).1 = π x) (Z : Set V) :
    ι '' (Prod.fst '' (Φ '' Z)) = π '' Z := by
  simp only [image_image, hπ]

/-- `Φ '' P` is a polytope (`PolytopeSet.image`). -/
private theorem polytopeSet_image_linearEquiv (hP : PolytopeSet P) : PolytopeSet (Φ '' P) :=
  hP.image Φ.toLinearMap.toAffineMap

/-- Carriers correspond: `A` carries `Φ '' F` over `pr₁ (Φ P)` iff `ι '' A` carries `F` over
`π P`. -/
private theorem carried_iff (hπ : ∀ x, ι (Φ x).1 = π x) (F : Face P)
    (A : Face (Prod.fst '' (Φ '' P))) :
    (Prod.fst '' (Φ '' (F : Set V)) ⊆ (A : Set W) ∧
      ∀ A' : Face (Prod.fst '' (Φ '' P)), Prod.fst '' (Φ '' (F : Set V)) ⊆ (A' : Set W) →
        (A : Set W) ⊆ (A' : Set W)) ↔
      (π '' (F : Set V) ⊆ ι '' (A : Set W) ∧
        ∀ A' : Face (π '' P), π '' (F : Set V) ⊆ (A' : Set Q) → ι '' (A : Set W) ⊆ (A' : Set Q)) := by
  have key : ∀ B : Set W, Prod.fst '' (Φ '' (F : Set V)) ⊆ B ↔ π '' (F : Set V) ⊆ ι '' B := by
    intro B
    rw [← image_image_fst_image hπ, image_subset_image_iff ι.injective]
  refine and_congr (key _) ⟨fun h A' hA' ↦ ?_, fun h A' hA' ↦ ?_⟩
  · obtain ⟨B, rfl⟩ := (faceEquivOfImageEq ι (image_image_fst_image hπ P)).surjective A'
    exact image_mono (h B ((key _).2 hA'))
  · exact (image_subset_image_iff ι.injective).1
      (h (faceEquivOfImageEq ι (image_image_fst_image hπ P) A') ((key _).1 hA'))

/-- Thickness corresponds: some fibre of `Φ '' P` over `B` has two points iff some fibre of `P`
over `ι '' B` has two points. -/
private theorem thick_iff (hπ : ∀ x, ι (Φ x).1 = π x) (B : Set W) :
    (∃ y ∈ B, ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧ (y, z₁) ∈ Φ '' P ∧ (y, z₂) ∈ Φ '' P) ↔
      ∃ y ∈ ι '' B, ∃ x₁ ∈ P, ∃ x₂ ∈ P, x₁ ≠ x₂ ∧ π x₁ = y ∧ π x₂ = y := by
  constructor
  · rintro ⟨y, hy, z₁, z₂, hne, ⟨x₁, hx₁, h₁⟩, ⟨x₂, hx₂, h₂⟩⟩
    refine ⟨ι y, mem_image_of_mem _ hy, x₁, hx₁, x₂, hx₂, ?_, by rw [← hπ, h₁], by rw [← hπ, h₂]⟩
    rintro rfl
    exact hne (Prod.ext_iff.1 (h₁.symm.trans h₂)).2
  · rintro ⟨_, ⟨y, hy, rfl⟩, x₁, hx₁, x₂, hx₂, hne, h₁, h₂⟩
    have e₁ : (Φ x₁).1 = y := ι.injective (by rw [hπ, h₁])
    have e₂ : (Φ x₂).1 = y := ι.injective (by rw [hπ, h₂])
    exact ⟨y, hy, (Φ x₁).2, (Φ x₂).2,
      fun h ↦ hne (Φ.injective (Prod.ext (e₁.trans e₂.symm) h)),
      ⟨x₁, hx₁, Prod.ext e₁ rfl⟩, ⟨x₂, hx₂, Prod.ext e₂ rfl⟩⟩

/-- Upper sets correspond: `Φ (x + μ • e) = Φ x + μ • (0, 1)`. -/
private theorem upper_iff (hΦe : Φ e = (0, 1)) (Z : Set V) :
    (∀ x ∈ Φ '' Z, ∀ μ : ℝ, 0 < μ → x + μ • ((0 : W), (1 : ℝ)) ∉ Φ '' P) ↔
      ∀ x ∈ Z, ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P := by
  have h : ∀ (x : V) (μ : ℝ), Φ x + μ • ((0 : W), (1 : ℝ)) = Φ (x + μ • e) := by
    intro x μ
    rw [map_add, map_smul, hΦe]
  simp only [forall_mem_image, h, Φ.injective.mem_set_image]

/-- Lower sets correspond: `Φ (x - μ • e) = Φ x - μ • (0, 1)`. -/
private theorem lower_iff (hΦe : Φ e = (0, 1)) (Z : Set V) :
    (∀ x ∈ Φ '' Z, ∀ μ : ℝ, 0 < μ → x - μ • ((0 : W), (1 : ℝ)) ∉ Φ '' P) ↔
      ∀ x ∈ Z, ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P := by
  have h : ∀ (x : V) (μ : ℝ), Φ x - μ • ((0 : W), (1 : ℝ)) = Φ (x - μ • e) := by
    intro x μ
    rw [map_sub, map_smul, hΦe]
  simp only [forall_mem_image, h, Φ.injective.mem_set_image]

/-- Full lifts correspond: `Φ (P ∩ π ⁻¹' (ι '' B)) = Φ '' P ∩ pr₁ ⁻¹' B`. -/
private theorem image_inter_preimage_image (hπ : ∀ x, ι (Φ x).1 = π x) (B : Set W) :
    Φ '' (P ∩ π ⁻¹' (ι '' B)) = Φ '' P ∩ Prod.fst ⁻¹' B := by
  rw [image_inter Φ.injective]
  congr 1
  ext x
  obtain ⟨v, rfl⟩ := Φ.surjective x
  simp only [Φ.injective.mem_set_image, mem_preimage, ← hπ, ι.injective.mem_set_image]

/-! #### The conclusions of `lem:projection-count` for `P`, `π`, `e`, given `Φ` and `ι` -/

/-- Clause (a), transported (`PolytopeSet.existsUnique_carrier` for `Φ '' P`). -/
private theorem existsUnique_carrier_of_transport (hP : PolytopeSet P)
    (hπ : ∀ x, ι (Φ x).1 = π x) (F : Face P) (hF : (F : Set V).Nonempty) :
    ∃! A : Face (π '' P), π '' (F : Set V) ⊆ (A : Set Q) ∧
      ∀ A' : Face (π '' P), π '' (F : Set V) ⊆ (A' : Set Q) → (A : Set Q) ⊆ (A' : Set Q) :=
  (Equiv.existsUnique_congr (faceEquivOfImageEq ι (image_image_fst_image hπ P))
    fun A ↦ carried_iff hπ F A).1
    ((polytopeSet_image_linearEquiv (Φ := Φ) hP).existsUnique_carrier
      (faceEquivOfImageEq Φ rfl F) (hF.image Φ))

/-- Clause (c), transported (`PolytopeSet.not_upper_not_lower_inter_preimage_fst` for `Φ '' P`). -/
private theorem not_upper_not_lower_of_transport (hP : PolytopeSet P) (hΦe : Φ e = (0, 1))
    (hπ : ∀ x, ι (Φ x).1 = π x) (A : Face (π '' P)) (hA : (A : Set Q).Nonempty)
    (hthick : ∃ y ∈ (A : Set Q), ∃ x₁ ∈ P, ∃ x₂ ∈ P, x₁ ≠ x₂ ∧ π x₁ = y ∧ π x₂ = y) :
    ¬ (∀ x ∈ P ∩ π ⁻¹' (A : Set Q), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P) ∧
      ¬ (∀ x ∈ P ∩ π ⁻¹' (A : Set Q), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P) := by
  obtain ⟨A, rfl⟩ := (faceEquivOfImageEq ι (image_image_fst_image hπ P)).surjective A
  rw [coe_faceEquivOfImageEq] at hA hthick ⊢
  have h := (polytopeSet_image_linearEquiv (Φ := Φ) hP).not_upper_not_lower_inter_preimage_fst A
    (image_nonempty.1 hA) ((thick_iff hπ _).2 hthick)
  rwa [← image_inter_preimage_image hπ, upper_iff hΦe, lower_iff hΦe] at h

/-- Clause (c), transported (`PolytopeSet.xor_upper_lower_of_carried` for `Φ '' P`). -/
private theorem xor_upper_lower_of_transport (hP : PolytopeSet P) (hΦe : Φ e = (0, 1))
    (hπ : ∀ x, ι (Φ x).1 = π x) (A : Face (π '' P)) (hA : (A : Set Q).Nonempty)
    (hthick : ∃ y ∈ (A : Set Q), ∃ x₁ ∈ P, ∃ x₂ ∈ P, x₁ ≠ x₂ ∧ π x₁ = y ∧ π x₂ = y)
    (F : Face P) (hF : (F : Set V).Nonempty)
    (hcar : π '' (F : Set V) ⊆ (A : Set Q) ∧
      ∀ A' : Face (π '' P), π '' (F : Set V) ⊆ (A' : Set Q) → (A : Set Q) ⊆ (A' : Set Q))
    (hFL : (F : Set V) ≠ P ∩ π ⁻¹' (A : Set Q)) :
    Xor (∀ x ∈ (F : Set V), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P)
      (∀ x ∈ (F : Set V), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P) := by
  obtain ⟨A, rfl⟩ := (faceEquivOfImageEq ι (image_image_fst_image hπ P)).surjective A
  rw [coe_faceEquivOfImageEq] at hA hthick hcar hFL
  have h := (polytopeSet_image_linearEquiv (Φ := Φ) hP).xor_upper_lower_of_carried A
    (image_nonempty.1 hA) ((thick_iff hπ _).2 hthick) (faceEquivOfImageEq Φ rfl F) (hF.image Φ)
    ((carried_iff hπ F A).2 hcar) (by
      rw [coe_faceEquivOfImageEq, ← image_inter_preimage_image hπ]
      exact fun h ↦ hFL (Φ.injective.image_injective h))
  rwa [coe_faceEquivOfImageEq, upper_iff hΦe, lower_iff hΦe] at h

/-- Clause (c), transported (`PolytopeSet.exists_upper_carried_of_thick` for `Φ '' P`). -/
private theorem exists_upper_carried_of_transport (hP : PolytopeSet P) (hΦe : Φ e = (0, 1))
    (hπ : ∀ x, ι (Φ x).1 = π x) (A : Face (π '' P)) (hA : (A : Set Q).Nonempty)
    (hthick : ∃ y ∈ (A : Set Q), ∃ x₁ ∈ P, ∃ x₂ ∈ P, x₁ ≠ x₂ ∧ π x₁ = y ∧ π x₂ = y) :
    ∃ F : Face P, (F : Set V).Nonempty ∧
      (π '' (F : Set V) ⊆ (A : Set Q) ∧
        ∀ A' : Face (π '' P), π '' (F : Set V) ⊆ (A' : Set Q) → (A : Set Q) ⊆ (A' : Set Q)) ∧
      ∀ x ∈ (F : Set V), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P := by
  obtain ⟨A, rfl⟩ := (faceEquivOfImageEq ι (image_image_fst_image hπ P)).surjective A
  rw [coe_faceEquivOfImageEq] at hA hthick
  obtain ⟨F', hF', hcar, hup⟩ :=
    (polytopeSet_image_linearEquiv (Φ := Φ) hP).exists_upper_carried_of_thick A
      (image_nonempty.1 hA) ((thick_iff hπ _).2 hthick)
  obtain ⟨F, rfl⟩ := (faceEquivOfImageEq Φ (rfl : Φ '' P = Φ '' P)).surjective F'
  rw [coe_faceEquivOfImageEq] at hF' hcar hup
  exact ⟨F, image_nonempty.1 hF', (carried_iff hπ F A).1 hcar, (upper_iff hΦe _).1 hup⟩

/-- Clause (c), transported (`PolytopeSet.exists_lower_carried_of_thick` for `Φ '' P`). -/
private theorem exists_lower_carried_of_transport (hP : PolytopeSet P) (hΦe : Φ e = (0, 1))
    (hπ : ∀ x, ι (Φ x).1 = π x) (A : Face (π '' P)) (hA : (A : Set Q).Nonempty)
    (hthick : ∃ y ∈ (A : Set Q), ∃ x₁ ∈ P, ∃ x₂ ∈ P, x₁ ≠ x₂ ∧ π x₁ = y ∧ π x₂ = y) :
    ∃ F : Face P, (F : Set V).Nonempty ∧
      (π '' (F : Set V) ⊆ (A : Set Q) ∧
        ∀ A' : Face (π '' P), π '' (F : Set V) ⊆ (A' : Set Q) → (A : Set Q) ⊆ (A' : Set Q)) ∧
      ∀ x ∈ (F : Set V), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P := by
  obtain ⟨A, rfl⟩ := (faceEquivOfImageEq ι (image_image_fst_image hπ P)).surjective A
  rw [coe_faceEquivOfImageEq] at hA hthick
  obtain ⟨F', hF', hcar, hlow⟩ :=
    (polytopeSet_image_linearEquiv (Φ := Φ) hP).exists_lower_carried_of_thick A
      (image_nonempty.1 hA) ((thick_iff hπ _).2 hthick)
  obtain ⟨F, rfl⟩ := (faceEquivOfImageEq Φ (rfl : Φ '' P = Φ '' P)).surjective F'
  rw [coe_faceEquivOfImageEq] at hF' hcar hlow
  exact ⟨F, image_nonempty.1 hF', (carried_iff hπ F A).1 hcar, (lower_iff hΦe _).1 hlow⟩

/-- Clause (d), transported (`PolytopeSet.faceCount_eq_add_finsum_thick` for `Φ '' P`, with
`s(Φ '' P) = s(P)` and `s(pr₁ (Φ P)) = s(π P)` by `faceCount_image_affineEquiv`). -/
private theorem faceCount_eq_add_finsum_thick_of_transport (hP : PolytopeSet P)
    (hΦe : Φ e = (0, 1)) (hπ : ∀ x, ι (Φ x).1 = π x) :
    faceCount P = faceCount (π '' P) +
      ∑ᶠ A : {A : Face (π '' P) // (A : Set Q).Nonempty ∧
          ∃ y ∈ (A : Set Q), ∃ x₁ ∈ P, ∃ x₂ ∈ P, x₁ ≠ x₂ ∧ π x₁ = y ∧ π x₂ = y},
        (Nat.card {F : Face P // (F : Set V).Nonempty ∧
            (π '' (F : Set V) ⊆ (A.1 : Set Q) ∧
              ∀ A' : Face (π '' P), π '' (F : Set V) ⊆ (A' : Set Q) →
                (A.1 : Set Q) ⊆ (A' : Set Q)) ∧
            ∀ x ∈ (F : Set V), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P} +
          Nat.card {F : Face P // (F : Set V).Nonempty ∧
            (π '' (F : Set V) ⊆ (A.1 : Set Q) ∧
              ∀ A' : Face (π '' P), π '' (F : Set V) ⊆ (A' : Set Q) →
                (A.1 : Set Q) ⊆ (A' : Set Q)) ∧
            ∀ x ∈ (F : Set V), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P}) := by
  have hcP : faceCount (Φ '' P) = faceCount P := faceCount_image_affineEquiv Φ.toAffineEquiv P
  have hcK : faceCount (Prod.fst '' (Φ '' P)) = faceCount (π '' P) := by
    rw [← image_image_fst_image hπ P]
    exact (faceCount_image_affineEquiv ι.toAffineEquiv _).symm
  rw [← hcP, (polytopeSet_image_linearEquiv hP).faceCount_eq_add_finsum_thick, hcK]
  congr 1
  have hσ : ∀ A : Face (Prod.fst '' (Φ '' P)),
      ((A : Set W).Nonempty ∧
        ∃ y ∈ (A : Set W), ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧ (y, z₁) ∈ Φ '' P ∧ (y, z₂) ∈ Φ '' P) ↔
      ((faceEquivOfImageEq ι (image_image_fst_image hπ P) A : Set Q).Nonempty ∧
        ∃ y ∈ (faceEquivOfImageEq ι (image_image_fst_image hπ P) A : Set Q),
          ∃ x₁ ∈ P, ∃ x₂ ∈ P, x₁ ≠ x₂ ∧ π x₁ = y ∧ π x₂ = y) := fun A ↦ by
    rw [coe_faceEquivOfImageEq, image_nonempty, thick_iff hπ]
  refine Eq.trans ?_
    (finsum_comp_equiv ((faceEquivOfImageEq ι (image_image_fst_image hπ P)).subtypeEquiv hσ))
  refine finsum_congr fun A ↦ ?_
  congr 1
  · refine (Nat.card_congr ((faceEquivOfImageEq Φ (rfl : Φ '' P = Φ '' P)).subtypeEquiv
      fun F ↦ ?_)).symm
    rw [Equiv.subtypeEquiv_apply, coe_faceEquivOfImageEq, coe_faceEquivOfImageEq, image_nonempty,
      carried_iff hπ F A.1, upper_iff hΦe]
  · refine (Nat.card_congr ((faceEquivOfImageEq Φ (rfl : Φ '' P = Φ '' P)).subtypeEquiv
      fun F ↦ ?_)).symm
    rw [Equiv.subtypeEquiv_apply, coe_faceEquivOfImageEq, coe_faceEquivOfImageEq, image_nonempty,
      carried_iff hπ F A.1, lower_iff hΦe]

end Transport

/-! ### The projection count along a line (`lem:hyp-proj-setting` (b)) -/

section Main

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `lem:hyp-proj-setting` (b), clause (a) of `lem:projection-count`: for a polytope `P ⊆ V` and
`e ≠ 0`, every nonempty face `F` of `P` has a unique carrier, the smallest face `A` of
`K = π '' P` containing `π '' F`, where `π = (ℝ ∙ e).mkQ`. Mirrors
`PolytopeSet.existsUnique_carrier`, transported along `exists_linearEquiv_prod_mkQ`. -/
theorem PolytopeSet.existsUnique_carrier_mkQ {P : Set V} (hP : PolytopeSet P) {e : V}
    (he : e ≠ 0) (F : Face P) (hF : (F : Set V).Nonempty) :
    ∃! A : Face ((ℝ ∙ e).mkQ '' P), (ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A : Set (V ⧸ ℝ ∙ e)) ∧
      ∀ A' : Face ((ℝ ∙ e).mkQ '' P), (ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
        (A : Set (V ⧸ ℝ ∙ e)) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) := by
  obtain ⟨W, Φ, ι, -, hπ⟩ := exists_linearEquiv_prod_mkQ he
  exact existsUnique_carrier_of_transport hP hπ F hF

/-- `lem:hyp-proj-setting` (b), clause (c) of `lem:projection-count`: if the nonempty face `A` of
`K = π '' P` is thick (some fibre `P ∩ π ⁻¹' {y}`, `y ∈ A`, has two points), its full lift
`P ∩ π ⁻¹' A` is neither upper nor lower. Mirrors
`PolytopeSet.not_upper_not_lower_inter_preimage_fst`. -/
theorem PolytopeSet.not_upper_not_lower_inter_preimage_mkQ {P : Set V} (hP : PolytopeSet P)
    {e : V} (he : e ≠ 0) (A : Face ((ℝ ∙ e).mkQ '' P)) (hA : (A : Set (V ⧸ ℝ ∙ e)).Nonempty)
    (hthick : ∃ y ∈ (A : Set (V ⧸ ℝ ∙ e)), ∃ x₁ ∈ P, ∃ x₂ ∈ P,
      x₁ ≠ x₂ ∧ (ℝ ∙ e).mkQ x₁ = y ∧ (ℝ ∙ e).mkQ x₂ = y) :
    ¬ (∀ x ∈ P ∩ (ℝ ∙ e).mkQ ⁻¹' (A : Set (V ⧸ ℝ ∙ e)), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P) ∧
      ¬ (∀ x ∈ P ∩ (ℝ ∙ e).mkQ ⁻¹' (A : Set (V ⧸ ℝ ∙ e)), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P) := by
  obtain ⟨W, Φ, ι, hΦe, hπ⟩ := exists_linearEquiv_prod_mkQ he
  exact not_upper_not_lower_of_transport hP hΦe hπ A hA hthick

/-- `lem:hyp-proj-setting` (b), clause (c) of `lem:projection-count`: if the nonempty face `A` of
`K = π '' P` is thick, every nonempty face `F` of `P` carried by `A` other than the full lift
`P ∩ π ⁻¹' A` is upper or lower, and not both. Mirrors `PolytopeSet.xor_upper_lower_of_carried`. -/
theorem PolytopeSet.xor_upper_lower_of_carried_mkQ {P : Set V} (hP : PolytopeSet P) {e : V}
    (he : e ≠ 0) (A : Face ((ℝ ∙ e).mkQ '' P)) (hA : (A : Set (V ⧸ ℝ ∙ e)).Nonempty)
    (hthick : ∃ y ∈ (A : Set (V ⧸ ℝ ∙ e)), ∃ x₁ ∈ P, ∃ x₂ ∈ P,
      x₁ ≠ x₂ ∧ (ℝ ∙ e).mkQ x₁ = y ∧ (ℝ ∙ e).mkQ x₂ = y)
    (F : Face P) (hF : (F : Set V).Nonempty)
    (hcar : (ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A : Set (V ⧸ ℝ ∙ e)) ∧
      ∀ A' : Face ((ℝ ∙ e).mkQ '' P), (ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
        (A : Set (V ⧸ ℝ ∙ e)) ⊆ (A' : Set (V ⧸ ℝ ∙ e)))
    (hFL : (F : Set V) ≠ P ∩ (ℝ ∙ e).mkQ ⁻¹' (A : Set (V ⧸ ℝ ∙ e))) :
    Xor (∀ x ∈ (F : Set V), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P)
      (∀ x ∈ (F : Set V), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P) := by
  obtain ⟨W, Φ, ι, hΦe, hπ⟩ := exists_linearEquiv_prod_mkQ he
  exact xor_upper_lower_of_transport hP hΦe hπ A hA hthick F hF hcar hFL

/-- `lem:hyp-proj-setting` (b), clause (c) of `lem:projection-count`: a thick nonempty face `A` of
`K = π '' P` carries a nonempty upper face of `P`, so `up(A) ≥ 1`. Mirrors
`PolytopeSet.exists_upper_carried_of_thick`. -/
theorem PolytopeSet.exists_upper_carried_of_thick_mkQ {P : Set V} (hP : PolytopeSet P) {e : V}
    (he : e ≠ 0) (A : Face ((ℝ ∙ e).mkQ '' P)) (hA : (A : Set (V ⧸ ℝ ∙ e)).Nonempty)
    (hthick : ∃ y ∈ (A : Set (V ⧸ ℝ ∙ e)), ∃ x₁ ∈ P, ∃ x₂ ∈ P,
      x₁ ≠ x₂ ∧ (ℝ ∙ e).mkQ x₁ = y ∧ (ℝ ∙ e).mkQ x₂ = y) :
    ∃ F : Face P, (F : Set V).Nonempty ∧
      ((ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A : Set (V ⧸ ℝ ∙ e)) ∧
        ∀ A' : Face ((ℝ ∙ e).mkQ '' P), (ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
          (A : Set (V ⧸ ℝ ∙ e)) ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
      ∀ x ∈ (F : Set V), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P := by
  obtain ⟨W, Φ, ι, hΦe, hπ⟩ := exists_linearEquiv_prod_mkQ he
  exact exists_upper_carried_of_transport hP hΦe hπ A hA hthick

/-- `lem:hyp-proj-setting` (b), clause (c) of `lem:projection-count`: a thick nonempty face `A` of
`K = π '' P` carries a nonempty lower face of `P`, so `low(A) ≥ 1`. Mirrors
`PolytopeSet.exists_lower_carried_of_thick`. -/
theorem PolytopeSet.exists_lower_carried_of_thick_mkQ {P : Set V} (hP : PolytopeSet P) {e : V}
    (he : e ≠ 0) (A : Face ((ℝ ∙ e).mkQ '' P)) (hA : (A : Set (V ⧸ ℝ ∙ e)).Nonempty)
    (hthick : ∃ y ∈ (A : Set (V ⧸ ℝ ∙ e)), ∃ x₁ ∈ P, ∃ x₂ ∈ P,
      x₁ ≠ x₂ ∧ (ℝ ∙ e).mkQ x₁ = y ∧ (ℝ ∙ e).mkQ x₂ = y) :
    ∃ F : Face P, (F : Set V).Nonempty ∧
      ((ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A : Set (V ⧸ ℝ ∙ e)) ∧
        ∀ A' : Face ((ℝ ∙ e).mkQ '' P), (ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
          (A : Set (V ⧸ ℝ ∙ e)) ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
      ∀ x ∈ (F : Set V), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P := by
  obtain ⟨W, Φ, ι, hΦe, hπ⟩ := exists_linearEquiv_prod_mkQ he
  exact exists_lower_carried_of_transport hP hΦe hπ A hA hthick

/-- `lem:hyp-proj-setting` (b), clause (d) of `lem:projection-count`: for a polytope `P ⊆ V` and
`e ≠ 0`, with `π = (ℝ ∙ e).mkQ` and `K = π '' P`,
`s(P) = s(K) + ∑_{A thick} (up(A) + low(A))`, the sum over the nonempty thick faces `A` of `K`,
where `up(A)` and `low(A)` count the nonempty upper, resp. lower, faces of `P` carried by `A`.
Mirrors `PolytopeSet.faceCount_eq_add_finsum_thick`. -/
theorem PolytopeSet.faceCount_eq_add_finsum_thick_mkQ {P : Set V} (hP : PolytopeSet P) {e : V}
    (he : e ≠ 0) :
    faceCount P = faceCount ((ℝ ∙ e).mkQ '' P) +
      ∑ᶠ A : {A : Face ((ℝ ∙ e).mkQ '' P) // (A : Set (V ⧸ ℝ ∙ e)).Nonempty ∧
          ∃ y ∈ (A : Set (V ⧸ ℝ ∙ e)), ∃ x₁ ∈ P, ∃ x₂ ∈ P,
            x₁ ≠ x₂ ∧ (ℝ ∙ e).mkQ x₁ = y ∧ (ℝ ∙ e).mkQ x₂ = y},
        (Nat.card {F : Face P // (F : Set V).Nonempty ∧
            ((ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A.1 : Set (V ⧸ ℝ ∙ e)) ∧
              ∀ A' : Face ((ℝ ∙ e).mkQ '' P),
                (ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
                  (A.1 : Set (V ⧸ ℝ ∙ e)) ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
            ∀ x ∈ (F : Set V), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P} +
          Nat.card {F : Face P // (F : Set V).Nonempty ∧
            ((ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A.1 : Set (V ⧸ ℝ ∙ e)) ∧
              ∀ A' : Face ((ℝ ∙ e).mkQ '' P),
                (ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
                  (A.1 : Set (V ⧸ ℝ ∙ e)) ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
            ∀ x ∈ (F : Set V), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P}) := by
  obtain ⟨W, Φ, ι, hΦe, hπ⟩ := exists_linearEquiv_prod_mkQ he
  exact faceCount_eq_add_finsum_thick_of_transport hP hΦe hπ

end Main

end KalaiD5
