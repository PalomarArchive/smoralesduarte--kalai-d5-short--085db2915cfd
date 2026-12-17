module

public import KalaiD5.Geometry.SlabSection
public import KalaiD5.Geometry.VertexFigure

@[expose] public section

/-!
# Faces of a hyperplane section with vertices on the hyperplane

Blueprint node `lem:slab-section`, parts (b) and the hyperplane case `δ₁ = δ₂` of (d)
(`blueprint/src/chapters/hyperplane.tex`), manuscript `manuscript/kalai_d5_reduced.tex`
L164–L173. The statements are general: no dimension hypothesis and no hypothesis on the vertices of
`X`, which may lie on the hyperplane `H = {x | g x = δ}`.

For a face `A` of the polytope `X` we say that `A` *crosses* `δ` if it has points with `g < δ` and
with `g > δ`, and that `A` *lies in* `H` if it is nonempty and `g = δ` on `A`; both predicates are
written inline. As in `KalaiD5/Geometry/RelInterior.lean`, `𝓕[C] b` is the set `F_C(b)` of
`lem:relint-points` and the relative interior of `A` is the set of `b ∈ A` with `F_A(b) = A`.

* `PolytopeSet.exists_relint_mem_setOf_eq_iff` (`lem:slab-section`(d), `δ₁ = δ₂`): the relative
  interior of a nonempty face `A` meets `H` iff `A` crosses `δ` or `g = δ` on `A`. The image of the
  relative interior under `g` is `(min_A g, max_A g)` or the single value of `g`
  (`PolytopeSet.image_relint_eq_Ioo`, `PolytopeSet.image_relint_eq_singleton`).
* `PolytopeSet.exists_face_eq_inter_setOf_eq`: every nonempty face `G` of `X ∩ H` is `A ∩ H` for a
  face `A` crossing `δ` or lying in `H`, namely `A = F_X(b)` for `b` in the relative interior of
  `G`, because `F_{X ∩ H}(b) = F_X(b) ∩ H` (`setOf_add_smul_sub_mem_inter`).
* `PolytopeSet.face_eq_of_inter_setOf_eq_eq`: such an `A` is determined by `A ∩ H`: a relative
  interior point `b` of `A` on `H` gives `A = F_X(b)`, which lies in every face containing `b`.
* `PolytopeSet.faceCount_inter_setOf_eq` (`lem:slab-section`(b)):
  `s(X ∩ H) = #{A crossing δ} + #{A lying in H}`.

This generalises `PolytopeSet.natCard_crossing_eq_faceCount_inter_hyperplane`
(`Geometry/HyperplaneSection/Count.lean`), which assumes that no vertex lies on `H`.
-/

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `𝓕[C] b` is the set `F_C(b)` of `lem:relint-points`: the points `x ∈ C` whose segment through
`b` extends beyond `b` inside `C`. -/
local notation "𝓕[" C "] " b:max => Set.ofPred fun x ↦ x ∈ C ∧ ∃ ε : ℝ, 0 < ε ∧ b + ε • (b - x) ∈ C

/-- For `b` on the hyperplane `H = {g = δ}`, `F_H(b) = H`. -/
private theorem setOf_add_smul_sub_mem_setOf_eq (g : Module.Dual ℝ E) {δ : ℝ} {b : E}
    (hb : g b = δ) : 𝓕[{x | g x = δ}] b = {x | g x = δ} := by
  refine subset_antisymm (fun x hx ↦ hx.1) fun x hx ↦ ⟨hx, 1, one_pos, ?_⟩
  simp only [mem_ofPred_eq, map_add, map_smul, map_sub, smul_eq_mul] at hx ⊢
  rw [hx, hb]
  ring

/-- For `b ∈ X ∩ H`, `F_{X ∩ H}(b) = F_X(b) ∩ H` (clause (b) of `lem:relint-points`). -/
private theorem setOf_add_smul_sub_mem_inter_setOf_eq {X : Set E} (hX : Convex ℝ X)
    (g : Module.Dual ℝ E) {δ : ℝ} {b : E} (hb : b ∈ X ∩ {x | g x = δ}) :
    𝓕[X ∩ {x | g x = δ}] b = (𝓕[X] b) ∩ {x | g x = δ} := by
  rw [setOf_add_smul_sub_mem_inter hX (convex_hyperplane g.isLinear δ) hb,
    setOf_add_smul_sub_mem_setOf_eq g hb.2]

/-- `b` lies in `F_C(b)` whenever `b ∈ C`. -/
private theorem self_mem_setOf_add_smul_sub_mem {C : Set E} {b : E} (hb : b ∈ C) : b ∈ 𝓕[C] b :=
  ⟨hb, 1, one_pos, by simpa using hb⟩

namespace PolytopeSet

variable {X : Set E} {g : Module.Dual ℝ E} {δ : ℝ}

/-- `lem:slab-section`(d), case `δ₁ = δ₂ = δ`: the relative interior of a nonempty face `A` of a
polytope meets the hyperplane `{g = δ}` iff `A` crosses `δ` or `g = δ` on `A`. -/
theorem exists_relint_mem_setOf_eq_iff (hX : PolytopeSet X) (A : Face X)
    (hA : (A : Set E).Nonempty) :
    (∃ b ∈ (A : Set E), {x | x ∈ (A : Set E) ∧ ∃ ε : ℝ, 0 < ε ∧ b + ε • (b - x) ∈ (A : Set E)} =
        (A : Set E) ∧ g b = δ) ↔
      ((∃ x ∈ (A : Set E), g x < δ) ∧ ∃ y ∈ (A : Set E), δ < g y) ∨
        ∀ x ∈ (A : Set E), g x = δ := by
  have hAp : PolytopeSet (A : Set E) := A.isFaceOf.polytopeSet hX
  -- The maximum `M` and the minimum `m` of `g` on `A`.
  obtain ⟨zM, hzM, hMax⟩ := hAp.argmax_nonempty hA g
  obtain ⟨zm, hzm, hMin⟩ := hAp.argmax_nonempty hA (-g)
  simp only [LinearMap.neg_apply, neg_le_neg_iff] at hMin
  have hrel : (∃ b ∈ (A : Set E), 𝓕[(A : Set E)] b = (A : Set E) ∧ g b = δ) ↔
      δ ∈ g '' {b ∈ (A : Set E) | 𝓕[(A : Set E)] b = (A : Set E)} := by
    constructor
    · rintro ⟨b, hb, hri, hgb⟩
      exact ⟨b, ⟨hb, hri⟩, hgb⟩
    · rintro ⟨b, ⟨hb, hri⟩, hgb⟩
      exact ⟨b, hb, hri, hgb⟩
  rw [hrel]
  rcases (hMin zM hzM).lt_or_eq with hlt | heq
  · -- `g` is not constant on `A`: the image of the relative interior is `(m, M)`.
    rw [hAp.image_relint_eq_Ioo g hMin ⟨zm, hzm, rfl⟩ hMax ⟨zM, hzM, rfl⟩ hlt, mem_Ioo]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact Or.inl ⟨⟨zm, hzm, h₁⟩, zM, hzM, h₂⟩
    · rintro (⟨⟨x, hx, hgx⟩, y, hy, hgy⟩ | hall)
      · exact ⟨(hMin x hx).trans_lt hgx, hgy.trans_le (hMax y hy)⟩
      · rw [hall zm hzm, hall zM hzM] at hlt
        exact absurd hlt (lt_irrefl _)
  · -- `g` is constant on `A`: the image of the relative interior is `{m}`.
    have hconst : ∀ z ∈ (A : Set E), g z = g zm := fun z hz ↦
      le_antisymm (heq ▸ hMax z hz) (hMin z hz)
    rw [hAp.image_relint_eq_singleton hA hconst, mem_singleton_iff]
    constructor
    · rintro rfl
      exact Or.inr hconst
    · rintro (⟨⟨x, hx, hgx⟩, y, hy, hgy⟩ | hall)
      · rw [hconst x hx] at hgx
        rw [hconst y hy] at hgy
        exact absurd (hgx.trans hgy) (lt_irrefl _)
      · rw [← hall zm hzm]

/-- A face `A` crossing `δ` or lying in `{g = δ}` has a relative interior point on `{g = δ}`. -/
private theorem exists_relint_mem_setOf_eq (hX : PolytopeSet X) {A : Face X}
    (hA : ((∃ x ∈ (A : Set E), g x < δ) ∧ ∃ y ∈ (A : Set E), δ < g y) ∨
      ((A : Set E).Nonempty ∧ ∀ x ∈ (A : Set E), g x = δ)) :
    ∃ b ∈ (A : Set E), {x | x ∈ (A : Set E) ∧ ∃ ε : ℝ, 0 < ε ∧ b + ε • (b - x) ∈ (A : Set E)} =
        (A : Set E) ∧ g b = δ := by
  rcases hA with hc | ⟨hne, hall⟩
  · exact (hX.exists_relint_mem_setOf_eq_iff A
      (let ⟨⟨x, hx, _⟩, _⟩ := hc; ⟨x, hx⟩)).2 (Or.inl hc)
  · exact (hX.exists_relint_mem_setOf_eq_iff A hne).2 (Or.inr hall)

/-- Every nonempty face `G` of the hyperplane section `X ∩ {g = δ}` of a polytope is `A ∩ {g = δ}`
for a face `A` of `X` that crosses `δ` or lies in `{g = δ}`; `A = F_X(b)` for `b` in the relative
interior of `G`. -/
theorem exists_face_eq_inter_setOf_eq (hX : PolytopeSet X) {G : Set E}
    (hG : IsFaceOf G (X ∩ {x | g x = δ})) (hGne : G.Nonempty) :
    ∃ A : Face X, (((∃ x ∈ (A : Set E), g x < δ) ∧ ∃ y ∈ (A : Set E), δ < g y) ∨
        ((A : Set E).Nonempty ∧ ∀ x ∈ (A : Set E), g x = δ)) ∧
      G = (A : Set E) ∩ {x | g x = δ} := by
  have hS : PolytopeSet (X ∩ {x | g x = δ}) := hX.polytopeSet_inter_setOf_eq
  obtain ⟨b, hbG, hri⟩ := (hG.polytopeSet hS).exists_setOf_add_smul_sub_mem_eq hGne
  have hbS : b ∈ X ∩ {x | g x = δ} := hG.isExtreme.subset hbG
  -- `G = F_{X ∩ H}(b) = F_X(b) ∩ H`.
  have hGeq : G = (𝓕[X] b) ∩ {x | g x = δ} := by
    rw [← setOf_add_smul_sub_mem_inter_setOf_eq hX.convex g hbS]
    exact (Face.setOf_add_smul_sub_mem_eq_of_relint (⟨G, hG⟩ : Face (X ∩ {x | g x = δ})) hbG
      hri).symm
  let A : Face X := ⟨𝓕[X] b, isFaceOf_setOf_add_smul_sub_mem hX.convex b⟩
  have hbA : b ∈ (A : Set E) := self_mem_setOf_add_smul_sub_mem hbS.1
  -- `b` is in the relative interior of `A = F_X(b)` and on the hyperplane.
  have hriA : 𝓕[(A : Set E)] b = (A : Set E) := A.isFaceOf.setOf_add_smul_sub_mem_eq hbA
  refine ⟨A, ?_, hGeq⟩
  rcases (hX.exists_relint_mem_setOf_eq_iff A ⟨b, hbA⟩).1 ⟨b, hbA, hriA, hbS.2⟩ with hc | hall
  · exact Or.inl hc
  · exact Or.inr ⟨⟨b, hbA⟩, hall⟩

/-- A face `A` of a polytope that crosses `δ` or lies in `{g = δ}` is determined by its section
`A ∩ {g = δ}`: a relative interior point `b` of `A` on the hyperplane gives `A = F_X(b)`, which lies
in every face of `X` containing `b`. -/
theorem face_eq_of_inter_setOf_eq_eq (hX : PolytopeSet X) {A A' : Face X}
    (hA : ((∃ x ∈ (A : Set E), g x < δ) ∧ ∃ y ∈ (A : Set E), δ < g y) ∨
      ((A : Set E).Nonempty ∧ ∀ x ∈ (A : Set E), g x = δ))
    (hA' : ((∃ x ∈ (A' : Set E), g x < δ) ∧ ∃ y ∈ (A' : Set E), δ < g y) ∨
      ((A' : Set E).Nonempty ∧ ∀ x ∈ (A' : Set E), g x = δ))
    (h : (A : Set E) ∩ {x | g x = δ} = (A' : Set E) ∩ {x | g x = δ}) : A = A' := by
  -- If `A ∩ H ⊆ A'`, then `A ⊆ A'`.
  have key : ∀ B B' : Face X, (((∃ x ∈ (B : Set E), g x < δ) ∧ ∃ y ∈ (B : Set E), δ < g y) ∨
      ((B : Set E).Nonempty ∧ ∀ x ∈ (B : Set E), g x = δ)) →
      (B : Set E) ∩ {x | g x = δ} ⊆ B' → (B : Set E) ⊆ B' := by
    intro B B' hB hBB'
    obtain ⟨b, hb, hri, hgb⟩ := hX.exists_relint_mem_setOf_eq hB
    rw [← Face.setOf_add_smul_sub_mem_eq_of_relint B hb hri]
    exact B'.isFaceOf.setOf_add_smul_sub_mem_subset (hBB' ⟨hb, hgb⟩)
  exact SetLike.coe_injective (subset_antisymm (key A A' hA (h ▸ inter_subset_left))
    (key A' A hA' (h.symm ▸ inter_subset_left)))

/-- `lem:slab-section`(b): for a polytope `X` (vertices may lie on the hyperplane),
`A ↦ A ∩ {g = δ}` is a bijection from the faces of `X` that cross `δ` or lie in `{g = δ}` onto the
nonempty faces of `X ∩ {g = δ}`, so
`s(X ∩ {g = δ}) = #{A crossing δ} + #{A nonempty with g = δ on A}`. -/
theorem faceCount_inter_setOf_eq (hX : PolytopeSet X) :
    faceCount (X ∩ {x | g x = δ}) =
      Nat.card {A : Face X // (∃ x ∈ (A : Set E), g x < δ) ∧ ∃ y ∈ (A : Set E), δ < g y} +
        Nat.card {A : Face X // (A : Set E).Nonempty ∧ ∀ x ∈ (A : Set E), g x = δ} := by
  classical
  have := hX.finite_face
  -- The crossing faces and the faces in `H` are disjoint classes.
  have hdisj : Disjoint (fun A : Face X ↦ (∃ x ∈ (A : Set E), g x < δ) ∧ ∃ y ∈ (A : Set E), δ < g y)
      (fun A : Face X ↦ (A : Set E).Nonempty ∧ ∀ x ∈ (A : Set E), g x = δ) := by
    refine fun r hrp hrq A hA ↦ ?_
    obtain ⟨⟨x, hx, hgx⟩, -⟩ := hrp A hA
    obtain ⟨-, hall⟩ := hrq A hA
    exact absurd (hall x hx) hgx.ne
  rw [← Nat.card_sum, ← Nat.card_congr (subtypeOrEquiv _ _ hdisj), faceCount]
  symm
  refine Nat.card_eq_of_bijective (fun A ↦ ⟨⟨(A.1 : Set E) ∩ {x | g x = δ},
    A.1.isFaceOf.inter_convex (convex_hyperplane g.isLinear δ)⟩,
    let ⟨b, hb, _, hgb⟩ := hX.exists_relint_mem_setOf_eq A.2; ⟨b, hb, hgb⟩⟩)
    ⟨fun A₁ A₂ h ↦ ?_, fun G ↦ ?_⟩
  · have h' : (A₁.1 : Set E) ∩ {x | g x = δ} = (A₂.1 : Set E) ∩ {x | g x = δ} :=
      congrArg (fun G : {G : Face (X ∩ {x | g x = δ}) // (G : Set E).Nonempty} ↦
        (G.1 : Set E)) h
    exact Subtype.ext (hX.face_eq_of_inter_setOf_eq_eq A₁.2 A₂.2 h')
  · obtain ⟨A, hA, hGA⟩ := hX.exists_face_eq_inter_setOf_eq G.1.isFaceOf G.2
    exact ⟨⟨A, hA⟩, Subtype.ext (SetLike.coe_injective hGA.symm)⟩

end PolytopeSet

end KalaiD5
