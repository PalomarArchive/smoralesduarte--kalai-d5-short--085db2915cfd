module

public import KalaiD5.Geometry.SlabSection
public import KalaiD5.Geometry.VertexFigure

@[expose] public section

/-!
# Faces of a slab section

Blueprint node `lem:slab-section`, part (c) and the slab case `δ₁ < δ₂` of (d)
(`blueprint/src/chapters/hyperplane.tex`), manuscript `manuscript/kalai_d5_reduced.tex`
L164–L168. The statements are general: no dimension hypothesis and no hypothesis on the vertices of
`X`, which may lie on the bounding hyperplanes.

Let `X` be a polytope, `g` a linear functional, `δ₁ < δ₂` and `Σ = {x | δ₁ ≤ g x ∧ g x ≤ δ₂}` the
slab (the set of `PolytopeSet.polytopeSet_inter_slab`). For a face `A` of `X` we say that `A`
*meets the slab* if it has a point with `δ₁ < g < δ₂`, or is nonempty with `g = δ₁` on `A`, or is
nonempty with `g = δ₂` on `A`; and that `A` *crosses* `δᵢ` if it has points with `g < δᵢ` and with
`g > δᵢ`. These predicates are written inline. As in `KalaiD5/Geometry/RelInterior.lean`, `𝓕[C] b`
is the set `F_C(b)` of `lem:relint-points` and the relative interior of `A` is the set of `b ∈ A`
with `F_A(b) = A`.

* `Convex.exists_mem_Ioo_of_crossing`: a convex set with points on both sides of a level
  `δ ∈ [δ₁, δ₂]` has a point with `δ₁ < g < δ₂`; so every face crossing `δ₁` or `δ₂` meets the slab.
* `PolytopeSet.exists_relint_mem_slab_iff` (`lem:slab-section`(d), `δ₁ < δ₂`): the relative
  interior of a nonempty face `A` meets `Σ` iff `A` meets the slab. The image of the relative
  interior under `g` is `(min_A g, max_A g)` or the single value of `g`
  (`PolytopeSet.image_relint_eq_Ioo`, `PolytopeSet.image_relint_eq_singleton`).
* `PolytopeSet.exists_face_eq_inter_slab`: every nonempty face `G` of `X ∩ Σ` is `A ∩ Σ` for a face
  `A` meeting the slab, or `A ∩ {g = δᵢ}` for a face `A` crossing `δᵢ`. Here `A = F_X(b)` for `b`
  in the relative interior of `G`, since `G = F_{X ∩ Σ}(b) = F_X(b) ∩ F_Σ(b)`
  (`setOf_add_smul_sub_mem_inter`), and the class `F_Σ(b)` is `Σ`, `{g = δ₁}` or `{g = δ₂}`.
* `PolytopeSet.faceCount_inter_slab` (`lem:slab-section`(c)): the three families of sections are
  pairwise distinct and each is listed without repetition, so
  `s(X ∩ Σ) = #{A meeting the slab} + #{A crossing δ₁} + #{A crossing δ₂}`. A face `A` is recovered
  from its section as `F_X(b)` for a relative interior point `b` of `A` in the section
  (`Face.setOf_add_smul_sub_mem_eq_of_relint`, `IsFaceOf.setOf_add_smul_sub_mem_subset`).
-/

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `𝓕[C] b` is the set `F_C(b)` of `lem:relint-points`: the points `x ∈ C` whose segment through
`b` extends beyond `b` inside `C`. -/
local notation "𝓕[" C "] " b:max => Set.ofPred fun x ↦ x ∈ C ∧ ∃ ε : ℝ, 0 < ε ∧ b + ε • (b - x) ∈ C

/-- A linear functional takes on a convex set every value between two of its values there. -/
private theorem exists_apply_eq_of_convex {C : Set E} (hC : Convex ℝ C) (g : Module.Dual ℝ E)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) {τ : ℝ} (h₁ : g x ≤ τ) (h₂ : τ ≤ g y) :
    ∃ w ∈ C, g w = τ := by
  obtain ⟨w, hw, hgw⟩ := (hC.linear_image g).ordConnected.out ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨h₁, h₂⟩
  exact ⟨w, hw, hgw⟩

/-- `lem:slab-section`(d): a convex set `C` with points on both sides of a level `δ ∈ [δ₁, δ₂]`,
where `δ₁ < δ₂`, has a point `w` with `δ₁ < g w < δ₂`. In particular every face crossing `δ₁` or
`δ₂` meets the slab. -/
theorem Convex.exists_mem_Ioo_of_crossing {C : Set E} (hC : Convex ℝ C) {g : Module.Dual ℝ E}
    {δ₁ δ₂ δ : ℝ} (h₁ : δ₁ ≤ δ) (h₂ : δ ≤ δ₂) (hδ : δ₁ < δ₂) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (hgx : g x < δ) (hgy : δ < g y) : ∃ w ∈ C, δ₁ < g w ∧ g w < δ₂ := by
  -- The intervals `(g x, g y)` and `(δ₁, δ₂)` overlap; take the midpoint of the overlap.
  have hlt : max (g x) δ₁ < min (g y) δ₂ :=
    max_lt (lt_min (hgx.trans hgy) (hgx.trans_le h₂)) (lt_min (h₁.trans_lt hgy) hδ)
  obtain ⟨w, hw, hgw⟩ := exists_apply_eq_of_convex hC g hx hy
    (τ := (max (g x) δ₁ + min (g y) δ₂) / 2) (by linarith [le_max_left (g x) δ₁])
    (by linarith [min_le_left (g y) δ₂])
  refine ⟨w, hw, ?_, ?_⟩ <;> rw [hgw] <;>
    linarith [le_max_right (g x) δ₁, min_le_right (g y) δ₂]

/-- The slab `{δ₁ ≤ g ≤ δ₂}` is convex. -/
private theorem convex_slab (g : Module.Dual ℝ E) (δ₁ δ₂ : ℝ) :
    Convex ℝ {x | δ₁ ≤ g x ∧ g x ≤ δ₂} :=
  (convex_halfSpace_ge g.isLinear δ₁).inter (convex_halfSpace_le g.isLinear δ₂)

/-- The value of `g` at `b + ε • (b - x)`. -/
private theorem apply_add_smul_sub (g : Module.Dual ℝ E) (b x : E) (ε : ℝ) :
    g (b + ε • (b - x)) = g b + ε * (g b - g x) := by
  simp only [map_add, map_smul, map_sub, smul_eq_mul]

/-- The class `F_Σ(b)` of a point `b` with `δ₁ < g b < δ₂` is the whole slab `Σ`. -/
private theorem setOf_add_smul_sub_mem_slab_of_lt {g : Module.Dual ℝ E} {δ₁ δ₂ : ℝ} {b : E}
    (hb₁ : δ₁ < g b) (hb₂ : g b < δ₂) :
    𝓕[{x | δ₁ ≤ g x ∧ g x ≤ δ₂}] b = {x | δ₁ ≤ g x ∧ g x ≤ δ₂} := by
  refine subset_antisymm (fun x hx ↦ hx.1) fun x hx ↦ ⟨hx, ?_⟩
  obtain ⟨hx₁, hx₂⟩ := hx
  -- `ε = min (g b - δ₁) (δ₂ - g b) / (δ₂ - δ₁)`, so that `ε * |g b - g x| ≤ ε * (δ₂ - δ₁) = m`.
  set m := min (g b - δ₁) (δ₂ - g b) with hm
  have hm₀ : 0 < m := lt_min (by linarith) (by linarith)
  have hd : 0 < δ₂ - δ₁ := by linarith
  have hεm : m / (δ₂ - δ₁) * (δ₂ - δ₁) = m := div_mul_cancel₀ _ hd.ne'
  have hε : 0 < m / (δ₂ - δ₁) := div_pos hm₀ hd
  have hm₁ : m ≤ g b - δ₁ := min_le_left _ _
  have hm₂ : m ≤ δ₂ - g b := min_le_right _ _
  refine ⟨m / (δ₂ - δ₁), hε, ?_, ?_⟩ <;> rw [apply_add_smul_sub]
  · nlinarith [mul_nonneg hε.le (show 0 ≤ (δ₂ - g x) + (g b - δ₁) by linarith)]
  · nlinarith [mul_nonneg hε.le (show 0 ≤ (δ₂ - g b) + (g x - δ₁) by linarith)]

/-- The class `F_Σ(b)` of a point `b` with `g b = δ₁` is the hyperplane `{g = δ₁}`. -/
private theorem setOf_add_smul_sub_mem_slab_of_eq_left {g : Module.Dual ℝ E} {δ₁ δ₂ : ℝ} {b : E}
    (hδ : δ₁ ≤ δ₂) (hb : g b = δ₁) :
    𝓕[{x | δ₁ ≤ g x ∧ g x ≤ δ₂}] b = {x | g x = δ₁} := by
  ext x
  constructor
  · rintro ⟨⟨hx₁, -⟩, ε, hε, hy₁, -⟩
    rw [apply_add_smul_sub, hb] at hy₁
    exact le_antisymm (by nlinarith) hx₁
  · intro hx
    have hx' : g x = δ₁ := hx
    refine ⟨⟨hx'.ge, hx' ▸ hδ⟩, 1, one_pos, ?_, ?_⟩ <;> rw [apply_add_smul_sub, hb, hx'] <;>
      linarith

/-- The class `F_Σ(b)` of a point `b` with `g b = δ₂` is the hyperplane `{g = δ₂}`. -/
private theorem setOf_add_smul_sub_mem_slab_of_eq_right {g : Module.Dual ℝ E} {δ₁ δ₂ : ℝ} {b : E}
    (hδ : δ₁ ≤ δ₂) (hb : g b = δ₂) :
    𝓕[{x | δ₁ ≤ g x ∧ g x ≤ δ₂}] b = {x | g x = δ₂} := by
  ext x
  constructor
  · rintro ⟨⟨-, hx₂⟩, ε, hε, -, hy₂⟩
    rw [apply_add_smul_sub, hb] at hy₂
    exact le_antisymm hx₂ (by nlinarith)
  · intro hx
    have hx' : g x = δ₂ := hx
    refine ⟨⟨hx' ▸ hδ, hx'.le⟩, 1, one_pos, ?_, ?_⟩ <;> rw [apply_add_smul_sub, hb, hx'] <;>
      linarith

/-- `b` lies in `F_C(b)` whenever `b ∈ C`. -/
private theorem self_mem_setOf_add_smul_sub_mem {C : Set E} {b : E} (hb : b ∈ C) : b ∈ 𝓕[C] b :=
  ⟨hb, 1, one_pos, by simpa using hb⟩

/-- If `b` is in the relative interior of `C` and `x ∈ C` has `g x ≠ g b`, then `C` crosses the
level `g b`: the segment from `x` through `b` continues inside `C` beyond `b`. -/
private theorem crosses_of_relint {C : Set E} {g : Module.Dual ℝ E} {b x : E}
    (hri : 𝓕[C] b = C) (hx : x ∈ C) (hne : g x ≠ g b) :
    (∃ x ∈ C, g x < g b) ∧ ∃ y ∈ C, g b < g y := by
  obtain ⟨-, ε, hε, hy⟩ := hri.symm.subset hx
  rcases hne.lt_or_gt with h | h
  · refine ⟨⟨x, hx, h⟩, _, hy, ?_⟩
    rw [apply_add_smul_sub]
    nlinarith [mul_pos hε (sub_pos.2 h)]
  · refine ⟨⟨_, hy, ?_⟩, x, hx, h⟩
    rw [apply_add_smul_sub]
    nlinarith [mul_pos hε (sub_pos.2 h)]

/-- On a convex set `Y` where `φ ≥ δ`, the points with `φ = δ` form a face of `Y`. -/
private theorem isFaceOf_inter_setOf_eq_of_le {Y : Set E} (hY : Convex ℝ Y)
    (φ : Module.Dual ℝ E) {δ : ℝ} (h : ∀ y ∈ Y, δ ≤ φ y) : IsFaceOf (Y ∩ {x | φ x = δ}) Y := by
  refine ⟨hY.inter (convex_hyperplane φ.isLinear δ), ⟨inter_subset_left, ?_⟩⟩
  rintro x₁ hx₁ x₂ hx₂ z ⟨-, hφz⟩ ⟨a, b, ha, hb, hab, rfl⟩
  have h₁ := h x₁ hx₁
  have h₂ := h x₂ hx₂
  have hφz' : a * φ x₁ + b * φ x₂ = δ := by
    have : φ (a • x₁ + b • x₂) = δ := hφz
    simpa only [map_add, map_smul, smul_eq_mul] using this
  -- `a (φ x₁ - δ) + b (φ x₂ - δ) = 0` with both terms nonnegative.
  have e : a * (φ x₁ - δ) + b * (φ x₂ - δ) = 0 := by linear_combination hφz' - δ * hab
  refine ⟨hx₁, le_antisymm (not_lt.1 fun hlt ↦ ?_) h₁⟩
  nlinarith [mul_pos ha (sub_pos.2 hlt), mul_nonneg hb.le (sub_nonneg.2 h₂)]

namespace PolytopeSet

variable {X : Set E} {g : Module.Dual ℝ E} {δ₁ δ₂ : ℝ}

/-- `lem:slab-section`(d), case `δ₁ < δ₂`: the relative interior of a nonempty face `A` of a
polytope meets the slab `{δ₁ ≤ g ≤ δ₂}` iff `A` meets the slab, i.e. has a point with
`δ₁ < g < δ₂`, or `g = δ₁` on `A`, or `g = δ₂` on `A`. -/
theorem exists_relint_mem_slab_iff (hX : PolytopeSet X) (hδ : δ₁ < δ₂) (A : Face X)
    (hA : (A : Set E).Nonempty) :
    (∃ b ∈ (A : Set E), {x | x ∈ (A : Set E) ∧ ∃ ε : ℝ, 0 < ε ∧ b + ε • (b - x) ∈ (A : Set E)} =
        (A : Set E) ∧ δ₁ ≤ g b ∧ g b ≤ δ₂) ↔
      ((∃ x ∈ (A : Set E), δ₁ < g x ∧ g x < δ₂) ∨
        ((A : Set E).Nonempty ∧ ∀ x ∈ (A : Set E), g x = δ₁) ∨
        ((A : Set E).Nonempty ∧ ∀ x ∈ (A : Set E), g x = δ₂)) := by
  have hAp : PolytopeSet (A : Set E) := A.isFaceOf.polytopeSet hX
  -- The maximum `g zM` and the minimum `g zm` of `g` on `A`.
  obtain ⟨zM, hzM, hMax⟩ := hAp.argmax_nonempty hA g
  obtain ⟨zm, hzm, hMin⟩ := hAp.argmax_nonempty hA (-g)
  simp only [LinearMap.neg_apply, neg_le_neg_iff] at hMin
  have hrel : (∃ b ∈ (A : Set E), 𝓕[(A : Set E)] b = (A : Set E) ∧ δ₁ ≤ g b ∧ g b ≤ δ₂) ↔
      ∃ t ∈ g '' {b ∈ (A : Set E) | 𝓕[(A : Set E)] b = (A : Set E)}, δ₁ ≤ t ∧ t ≤ δ₂ := by
    constructor
    · rintro ⟨b, hb, hri, h⟩
      exact ⟨_, ⟨b, ⟨hb, hri⟩, rfl⟩, h⟩
    · rintro ⟨_, ⟨b, ⟨hb, hri⟩, rfl⟩, h⟩
      exact ⟨b, hb, hri, h⟩
  rw [hrel]
  rcases (hMin zM hzM).lt_or_eq with hlt | heq
  · -- `g` is not constant on `A`: the image of the relative interior is `(m, M)`, and both sides
    -- say that `(m, M)` and `(δ₁, δ₂)` overlap, i.e. `m < δ₂` and `δ₁ < M`.
    rw [hAp.image_relint_eq_Ioo g hMin ⟨zm, hzm, rfl⟩ hMax ⟨zM, hzM, rfl⟩ hlt]
    have key : g zm < δ₂ → δ₁ < g zM → ∃ t ∈ Ioo (g zm) (g zM), δ₁ < t ∧ t < δ₂ := by
      intro h₁ h₂
      have hlt' : max (g zm) δ₁ < min (g zM) δ₂ := max_lt (lt_min hlt h₁) (lt_min h₂ hδ)
      refine ⟨(max (g zm) δ₁ + min (g zM) δ₂) / 2, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
        linarith [le_max_left (g zm) δ₁, le_max_right (g zm) δ₁, min_le_left (g zM) δ₂,
          min_le_right (g zM) δ₂]
    constructor
    · rintro ⟨t, ⟨ht₁, ht₂⟩, ht₃, ht₄⟩
      obtain ⟨t', ⟨ht₁', ht₂'⟩, ht₃', ht₄'⟩ := key (by linarith) (by linarith)
      obtain ⟨w, hw, hgw⟩ := exists_apply_eq_of_convex A.isFaceOf.convex g hzm hzM ht₁'.le ht₂'.le
      exact Or.inl ⟨w, hw, hgw ▸ ht₃', hgw ▸ ht₄'⟩
    · intro hmeet
      have hcond : g zm < δ₂ ∧ δ₁ < g zM := by
        rcases hmeet with ⟨x, hx, hx₁, hx₂⟩ | ⟨-, hall⟩ | ⟨-, hall⟩
        · exact ⟨(hMin x hx).trans_lt hx₂, hx₁.trans_le (hMax x hx)⟩
        · rw [hall zm hzm, hall zM hzM] at hlt
          exact absurd hlt (lt_irrefl _)
        · rw [hall zm hzm, hall zM hzM] at hlt
          exact absurd hlt (lt_irrefl _)
      obtain ⟨t, ht, ht₁, ht₂⟩ := key hcond.1 hcond.2
      exact ⟨t, ht, ht₁.le, ht₂.le⟩
  · -- `g` is constant on `A`: the image of the relative interior is `{m}`.
    have hconst : ∀ z ∈ (A : Set E), g z = g zm := fun z hz ↦
      le_antisymm (heq ▸ hMax z hz) (hMin z hz)
    rw [hAp.image_relint_eq_singleton hA hconst]
    simp only [mem_singleton_iff, exists_eq_left]
    constructor
    · rintro ⟨h₁, h₂⟩
      rcases h₁.lt_or_eq with h₁ | h₁
      · rcases h₂.lt_or_eq with h₂ | h₂
        · exact Or.inl ⟨zm, hzm, h₁, h₂⟩
        · exact Or.inr (Or.inr ⟨hA, fun x hx ↦ (hconst x hx).trans h₂⟩)
      · exact Or.inr (Or.inl ⟨hA, fun x hx ↦ (hconst x hx).trans h₁.symm⟩)
    · rintro (⟨x, hx, hx₁, hx₂⟩ | ⟨-, hall⟩ | ⟨-, hall⟩)
      · rw [hconst x hx] at hx₁ hx₂
        exact ⟨hx₁.le, hx₂.le⟩
      · rw [hall zm hzm]
        exact ⟨le_rfl, hδ.le⟩
      · rw [hall zm hzm]
        exact ⟨hδ.le, le_rfl⟩

/-- A face `A` crossing the level `δ` has a relative interior point `b` with `g b = δ`. -/
private theorem exists_relint_apply_eq_of_crossing (hX : PolytopeSet X) {δ : ℝ} {A : Face X}
    (hc : (∃ x ∈ (A : Set E), g x < δ) ∧ ∃ y ∈ (A : Set E), δ < g y) :
    ∃ b ∈ (A : Set E), 𝓕[(A : Set E)] b = (A : Set E) ∧ g b = δ := by
  obtain ⟨⟨x, hx, hgx⟩, y, hy, hgy⟩ := hc
  have hAp : PolytopeSet (A : Set E) := A.isFaceOf.polytopeSet hX
  obtain ⟨zM, hzM, hMax⟩ := hAp.argmax_nonempty ⟨x, hx⟩ g
  obtain ⟨zm, hzm, hMin⟩ := hAp.argmax_nonempty ⟨x, hx⟩ (-g)
  simp only [LinearMap.neg_apply, neg_le_neg_iff] at hMin
  have hm : g zm < δ := (hMin x hx).trans_lt hgx
  have hM : δ < g zM := hgy.trans_le (hMax y hy)
  have himg := hAp.image_relint_eq_Ioo g hMin ⟨zm, hzm, rfl⟩ hMax ⟨zM, hzM, rfl⟩ (hm.trans hM)
  obtain ⟨b, ⟨hb, hri⟩, hgb⟩ := himg.symm.subset (show δ ∈ Ioo (g zm) (g zM) from ⟨hm, hM⟩)
  exact ⟨b, hb, hri, hgb⟩

/-- A face `A` meeting the slab has a relative interior point in the slab
(`exists_relint_mem_slab_iff`). -/
private theorem exists_relint_mem_slab (hX : PolytopeSet X) (hδ : δ₁ < δ₂) {A : Face X}
    (hA : (∃ x ∈ (A : Set E), δ₁ < g x ∧ g x < δ₂) ∨
      ((A : Set E).Nonempty ∧ ∀ x ∈ (A : Set E), g x = δ₁) ∨
      ((A : Set E).Nonempty ∧ ∀ x ∈ (A : Set E), g x = δ₂)) :
    ∃ b ∈ (A : Set E), 𝓕[(A : Set E)] b = (A : Set E) ∧ δ₁ ≤ g b ∧ g b ≤ δ₂ := by
  have hne : (A : Set E).Nonempty := by
    rcases hA with ⟨x, hx, -⟩ | ⟨hne, -⟩ | ⟨hne, -⟩
    exacts [⟨x, hx⟩, hne, hne]
  exact (hX.exists_relint_mem_slab_iff hδ A hne).2 hA

/-- If a face `B` has a relative interior point in `T` and `B ∩ T ⊆ B'`, then `B ⊆ B'`: indeed
`B = F_X(b)` lies in every face of `X` containing `b`. -/
private theorem face_subset_of_inter_subset {B B' : Face X} {T : Set E} {b : E}
    (hb : b ∈ (B : Set E)) (hri : 𝓕[(B : Set E)] b = (B : Set E)) (hbT : b ∈ T)
    (h : (B : Set E) ∩ T ⊆ B') : (B : Set E) ⊆ B' := by
  rw [← Face.setOf_add_smul_sub_mem_eq_of_relint B hb hri]
  exact B'.isFaceOf.setOf_add_smul_sub_mem_subset (h ⟨hb, hbT⟩)

/-- Two faces with relative interior points in `T` and `T'` and the same sections by `T` and `T'`
are equal. -/
private theorem face_eq_of_inter_eq {B B' : Face X} {T T' : Set E} {b b' : E}
    (hb : b ∈ (B : Set E)) (hri : 𝓕[(B : Set E)] b = (B : Set E)) (hbT : b ∈ T)
    (hb' : b' ∈ (B' : Set E)) (hri' : 𝓕[(B' : Set E)] b' = (B' : Set E)) (hbT' : b' ∈ T')
    (h : (B : Set E) ∩ T = (B' : Set E) ∩ T') : B = B' :=
  SetLike.coe_injective (subset_antisymm
    (face_subset_of_inter_subset hb hri hbT (h ▸ inter_subset_left))
    (face_subset_of_inter_subset hb' hri' hbT' (h.symm ▸ inter_subset_left)))

/-- The section `A ∩ {g = δ₁}` of a face is a face of the slab section `X ∩ {δ₁ ≤ g ≤ δ₂}`. -/
private theorem isFaceOf_inter_setOf_eq_left (hδ : δ₁ ≤ δ₂) (A : Face X) :
    IsFaceOf ((A : Set E) ∩ {x | g x = δ₁}) (X ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂}) := by
  have h₁ := A.isFaceOf.inter_convex (convex_slab g δ₁ δ₂)
  have h₂ := isFaceOf_inter_setOf_eq_of_le h₁.convex g (δ := δ₁) fun y hy ↦ hy.2.1
  have e : (A : Set E) ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂} ∩ {x | g x = δ₁} =
      (A : Set E) ∩ {x | g x = δ₁} := by
    ext x
    constructor
    · rintro ⟨⟨hA, -⟩, h⟩
      exact ⟨hA, h⟩
    · rintro ⟨hA, h⟩
      have h' : g x = δ₁ := h
      exact ⟨⟨hA, h'.ge, h' ▸ hδ⟩, h⟩
  rw [← e]
  exact h₂.trans h₁

/-- The section `A ∩ {g = δ₂}` of a face is a face of the slab section `X ∩ {δ₁ ≤ g ≤ δ₂}`. -/
private theorem isFaceOf_inter_setOf_eq_right (hδ : δ₁ ≤ δ₂) (A : Face X) :
    IsFaceOf ((A : Set E) ∩ {x | g x = δ₂}) (X ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂}) := by
  have h₁ := A.isFaceOf.inter_convex (convex_slab g δ₁ δ₂)
  have h₂ := isFaceOf_inter_setOf_eq_of_le h₁.convex (-g) (δ := -δ₂) fun y hy ↦ by
    simp only [LinearMap.neg_apply, neg_le_neg_iff]
    exact hy.2.2
  have e : (A : Set E) ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂} ∩ {x | (-g) x = -δ₂} =
      (A : Set E) ∩ {x | g x = δ₂} := by
    ext x
    constructor
    · rintro ⟨⟨hA, -⟩, h⟩
      have h' : (-g) x = -δ₂ := h
      simp only [LinearMap.neg_apply, neg_inj] at h'
      exact ⟨hA, h'⟩
    · rintro ⟨hA, h⟩
      have h' : g x = δ₂ := h
      refine ⟨⟨hA, h' ▸ hδ, h'.le⟩, ?_⟩
      show (-g) x = -δ₂
      simp only [LinearMap.neg_apply, h']
  rw [← e]
  exact h₂.trans h₁

/-- `lem:slab-section`(c), surjectivity: every nonempty face `G` of the slab section
`X ∩ {δ₁ ≤ g ≤ δ₂}` (`δ₁ < δ₂`) of a polytope is `A ∩ Σ` for a face `A` meeting the slab, or
`A ∩ {g = δᵢ}` for a face `A` crossing `δᵢ`. Here `A = F_X(b)` for `b` in the relative interior of
`G`, and the class `F_Σ(b)` decides the case. -/
theorem exists_face_eq_inter_slab (hX : PolytopeSet X) (hδ : δ₁ < δ₂) {G : Set E}
    (hG : IsFaceOf G (X ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂})) (hGne : G.Nonempty) :
    ∃ A : Face X,
      (((∃ x ∈ (A : Set E), δ₁ < g x ∧ g x < δ₂) ∨
          ((A : Set E).Nonempty ∧ ∀ x ∈ (A : Set E), g x = δ₁) ∨
          ((A : Set E).Nonempty ∧ ∀ x ∈ (A : Set E), g x = δ₂)) ∧
        G = (A : Set E) ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂}) ∨
      (((∃ x ∈ (A : Set E), g x < δ₁) ∧ ∃ y ∈ (A : Set E), δ₁ < g y) ∧
        G = (A : Set E) ∩ {x | g x = δ₁}) ∨
      (((∃ x ∈ (A : Set E), g x < δ₂) ∧ ∃ y ∈ (A : Set E), δ₂ < g y) ∧
        G = (A : Set E) ∩ {x | g x = δ₂}) := by
  have hS : PolytopeSet (X ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂}) := hX.polytopeSet_inter_slab
  obtain ⟨b, hbG, hri⟩ := (hG.polytopeSet hS).exists_setOf_add_smul_sub_mem_eq hGne
  have hbS : b ∈ X ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂} := hG.isExtreme.subset hbG
  -- `G = F_{X ∩ Σ}(b) = F_X(b) ∩ F_Σ(b)`.
  have hGeq : G = (𝓕[X] b) ∩ 𝓕[{x | δ₁ ≤ g x ∧ g x ≤ δ₂}] b := by
    rw [← setOf_add_smul_sub_mem_inter hX.convex (convex_slab g δ₁ δ₂) hbS]
    exact (Face.setOf_add_smul_sub_mem_eq_of_relint
      (⟨G, hG⟩ : Face (X ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂})) hbG hri).symm
  let A : Face X := ⟨𝓕[X] b, isFaceOf_setOf_add_smul_sub_mem hX.convex b⟩
  have hbA : b ∈ (A : Set E) := self_mem_setOf_add_smul_sub_mem hbS.1
  -- `b` is in the relative interior of `A = F_X(b)`.
  have hriA : 𝓕[(A : Set E)] b = (A : Set E) := A.isFaceOf.setOf_add_smul_sub_mem_eq hbA
  have hGA : G = (A : Set E) ∩ 𝓕[{x | δ₁ ≤ g x ∧ g x ≤ δ₂}] b := hGeq
  refine ⟨A, ?_⟩
  obtain ⟨hb₁, hb₂⟩ := hbS.2
  -- If `g = δ` on `A` for a boundary level `δ = g b`, then `A ∩ {g = δ} = A ∩ Σ`.
  have hsect : ∀ δ, δ₁ ≤ δ → δ ≤ δ₂ → (∀ x ∈ (A : Set E), g x = δ) →
      (A : Set E) ∩ {x | g x = δ} = (A : Set E) ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂} := by
    intro δ h₁ h₂ hall
    ext x
    constructor
    · rintro ⟨hx, -⟩
      exact ⟨hx, (hall x hx).symm ▸ h₁, (hall x hx).symm ▸ h₂⟩
    · rintro ⟨hx, -⟩
      exact ⟨hx, hall x hx⟩
  rcases hb₁.lt_or_eq with hb₁ | hb₁
  · rcases hb₂.lt_or_eq with hb₂ | hb₂
    · -- `δ₁ < g b < δ₂`: `G = A ∩ Σ`.
      exact Or.inl ⟨Or.inl ⟨b, hbA, hb₁, hb₂⟩, by
        rw [hGA, setOf_add_smul_sub_mem_slab_of_lt hb₁ hb₂]⟩
    · -- `g b = δ₂`: `G = A ∩ {g = δ₂}`.
      rw [setOf_add_smul_sub_mem_slab_of_eq_right hδ.le hb₂] at hGA
      by_cases hall : ∀ x ∈ (A : Set E), g x = δ₂
      · exact Or.inl ⟨Or.inr (Or.inr ⟨⟨b, hbA⟩, hall⟩),
          hGA.trans (hsect δ₂ hδ.le le_rfl hall)⟩
      · push Not at hall
        obtain ⟨x, hx, hgx⟩ := hall
        have hc := crosses_of_relint hriA hx (hb₂ ▸ hgx)
        rw [hb₂] at hc
        exact Or.inr (Or.inr ⟨hc, hGA⟩)
  · -- `g b = δ₁`: `G = A ∩ {g = δ₁}`.
    rw [setOf_add_smul_sub_mem_slab_of_eq_left hδ.le hb₁.symm] at hGA
    by_cases hall : ∀ x ∈ (A : Set E), g x = δ₁
    · exact Or.inl ⟨Or.inr (Or.inl ⟨⟨b, hbA⟩, hall⟩),
        hGA.trans (hsect δ₁ le_rfl hδ.le hall)⟩
    · push Not at hall
      obtain ⟨x, hx, hgx⟩ := hall
      have hc := crosses_of_relint hriA hx (hb₁ ▸ hgx)
      rw [← hb₁] at hc
      exact Or.inr (Or.inl ⟨hc, hGA⟩)

/-- A section `A ∩ Σ` is never a section `B ∩ {g = δ}` of a face `B` crossing `δ ∈ {δ₁, δ₂}`:
otherwise `B ⊆ A`, and `B` has a point with `δ₁ < g < δ₂`, which lies in `A ∩ Σ` but not on
`{g = δ}`. -/
private theorem inter_slab_ne_inter_setOf_eq (hX : PolytopeSet X) (hδ : δ₁ < δ₂) {δ : ℝ}
    (hδ' : δ = δ₁ ∨ δ = δ₂) (A : Face X) {B : Face X}
    (hB : (∃ x ∈ (B : Set E), g x < δ) ∧ ∃ y ∈ (B : Set E), δ < g y) :
    (A : Set E) ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂} ≠ (B : Set E) ∩ {x | g x = δ} := by
  intro h
  obtain ⟨b, hb, hri, hgb⟩ := exists_relint_apply_eq_of_crossing hX hB
  have hBA : (B : Set E) ⊆ A := face_subset_of_inter_subset hb hri
    (show b ∈ {x | g x = δ} from hgb) fun x hx ↦ (h.symm.subset hx).1
  obtain ⟨⟨x, hx, hgx⟩, y, hy, hgy⟩ := hB
  have hδ₁ : δ₁ ≤ δ := by rcases hδ' with rfl | rfl <;> linarith
  have hδ₂ : δ ≤ δ₂ := by rcases hδ' with rfl | rfl <;> linarith
  obtain ⟨w, hw, hw₁, hw₂⟩ :=
    Convex.exists_mem_Ioo_of_crossing B.isFaceOf.convex hδ₁ hδ₂ hδ hx hy hgx hgy
  have hwH : g w = δ := (h.subset ⟨hBA hw, hw₁.le, hw₂.le⟩).2
  rcases hδ' with rfl | rfl <;> linarith

/-- A section `A ∩ {g = δ₁}` of a face crossing `δ₁` is never a section `B ∩ {g = δ₂}`: it is
nonempty and `δ₁ ≠ δ₂`. -/
private theorem inter_setOf_eq_ne_inter_setOf_eq (hX : PolytopeSet X) (hδ : δ₁ < δ₂)
    {A : Face X} (B : Face X)
    (hA : (∃ x ∈ (A : Set E), g x < δ₁) ∧ ∃ y ∈ (A : Set E), δ₁ < g y) :
    (A : Set E) ∩ {x | g x = δ₁} ≠ (B : Set E) ∩ {x | g x = δ₂} := by
  intro h
  obtain ⟨b, hb, -, hgb⟩ := exists_relint_apply_eq_of_crossing hX hA
  have : g b = δ₂ := (h.subset ⟨hb, hgb⟩).2
  linarith

/-- `lem:slab-section`(c): for a polytope `X`, a linear functional `g` and `δ₁ < δ₂`, the nonempty
faces of the slab section `X ∩ {δ₁ ≤ g ≤ δ₂}` are, without repetition, the sets `A ∩ Σ` for the
faces `A` meeting the slab and the sets `A ∩ {g = δᵢ}` for the faces `A` crossing `δᵢ` (`i = 1, 2`).
Hence `s(X ∩ Σ) = #{A meeting the slab} + #{A crossing δ₁} + #{A crossing δ₂}`. -/
theorem faceCount_inter_slab (hX : PolytopeSet X) (hδ : δ₁ < δ₂) :
    faceCount (X ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂}) =
      Nat.card {A : Face X // (∃ x ∈ (A : Set E), δ₁ < g x ∧ g x < δ₂) ∨
          ((A : Set E).Nonempty ∧ ∀ x ∈ (A : Set E), g x = δ₁) ∨
          ((A : Set E).Nonempty ∧ ∀ x ∈ (A : Set E), g x = δ₂)} +
        Nat.card {A : Face X // (∃ x ∈ (A : Set E), g x < δ₁) ∧ ∃ y ∈ (A : Set E), δ₁ < g y} +
        Nat.card {A : Face X // (∃ x ∈ (A : Set E), g x < δ₂) ∧ ∃ y ∈ (A : Set E), δ₂ < g y} := by
  classical
  have := hX.finite_face
  rw [← Nat.card_sum, ← Nat.card_sum, faceCount]
  symm
  -- The map sending a face to its section by `Σ`, `{g = δ₁}` or `{g = δ₂}` is a bijection.
  refine Nat.card_eq_of_bijective (Sum.elim (Sum.elim
    (fun A ↦ ⟨⟨(A.1 : Set E) ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂},
      A.1.isFaceOf.inter_convex (convex_slab g δ₁ δ₂)⟩,
      let ⟨b, hb, _, hb₁, hb₂⟩ := exists_relint_mem_slab hX hδ A.2; ⟨b, hb, hb₁, hb₂⟩⟩)
    (fun A ↦ ⟨⟨(A.1 : Set E) ∩ {x | g x = δ₁}, isFaceOf_inter_setOf_eq_left hδ.le A.1⟩,
      let ⟨b, hb, _, hgb⟩ := exists_relint_apply_eq_of_crossing hX A.2; ⟨b, hb, hgb⟩⟩))
    (fun A ↦ ⟨⟨(A.1 : Set E) ∩ {x | g x = δ₂}, isFaceOf_inter_setOf_eq_right hδ.le A.1⟩,
      let ⟨b, hb, _, hgb⟩ := exists_relint_apply_eq_of_crossing hX A.2; ⟨b, hb, hgb⟩⟩))
    ⟨?_, ?_⟩
  · -- Injectivity: a face is recovered from its section through a relative interior point, and
    -- the three families of sections are disjoint.
    rintro ((A | A) | A) ((B | B) | B) h
    · have h' : (A.1 : Set E) ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂} =
          (B.1 : Set E) ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂} := congrArg (fun G ↦ (G.1 : Set E)) h
      obtain ⟨a, ha, hria, ha'⟩ := exists_relint_mem_slab hX hδ A.2
      obtain ⟨b, hb, hrib, hb'⟩ := exists_relint_mem_slab hX hδ B.2
      rw [Subtype.ext (face_eq_of_inter_eq ha hria ha' hb hrib hb' h')]
    · have h' : (A.1 : Set E) ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂} = (B.1 : Set E) ∩ {x | g x = δ₁} :=
        congrArg (fun G ↦ (G.1 : Set E)) h
      exact absurd h' (inter_slab_ne_inter_setOf_eq hX hδ (Or.inl rfl) A.1 B.2)
    · have h' : (A.1 : Set E) ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂} = (B.1 : Set E) ∩ {x | g x = δ₂} :=
        congrArg (fun G ↦ (G.1 : Set E)) h
      exact absurd h' (inter_slab_ne_inter_setOf_eq hX hδ (Or.inr rfl) A.1 B.2)
    · have h' : (A.1 : Set E) ∩ {x | g x = δ₁} = (B.1 : Set E) ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂} :=
        congrArg (fun G ↦ (G.1 : Set E)) h
      exact absurd h'.symm (inter_slab_ne_inter_setOf_eq hX hδ (Or.inl rfl) B.1 A.2)
    · have h' : (A.1 : Set E) ∩ {x | g x = δ₁} = (B.1 : Set E) ∩ {x | g x = δ₁} :=
        congrArg (fun G ↦ (G.1 : Set E)) h
      obtain ⟨a, ha, hria, ha'⟩ := exists_relint_apply_eq_of_crossing hX A.2
      obtain ⟨b, hb, hrib, hb'⟩ := exists_relint_apply_eq_of_crossing hX B.2
      rw [Subtype.ext (face_eq_of_inter_eq (T := {x | g x = δ₁}) ha hria ha' hb hrib hb' h')]
    · have h' : (A.1 : Set E) ∩ {x | g x = δ₁} = (B.1 : Set E) ∩ {x | g x = δ₂} :=
        congrArg (fun G ↦ (G.1 : Set E)) h
      exact absurd h' (inter_setOf_eq_ne_inter_setOf_eq hX hδ B.1 A.2)
    · have h' : (A.1 : Set E) ∩ {x | g x = δ₂} = (B.1 : Set E) ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂} :=
        congrArg (fun G ↦ (G.1 : Set E)) h
      exact absurd h'.symm (inter_slab_ne_inter_setOf_eq hX hδ (Or.inr rfl) B.1 A.2)
    · have h' : (A.1 : Set E) ∩ {x | g x = δ₂} = (B.1 : Set E) ∩ {x | g x = δ₁} :=
        congrArg (fun G ↦ (G.1 : Set E)) h
      exact absurd h'.symm (inter_setOf_eq_ne_inter_setOf_eq hX hδ A.1 B.2)
    · have h' : (A.1 : Set E) ∩ {x | g x = δ₂} = (B.1 : Set E) ∩ {x | g x = δ₂} :=
        congrArg (fun G ↦ (G.1 : Set E)) h
      obtain ⟨a, ha, hria, ha'⟩ := exists_relint_apply_eq_of_crossing hX A.2
      obtain ⟨b, hb, hrib, hb'⟩ := exists_relint_apply_eq_of_crossing hX B.2
      rw [Subtype.ext (face_eq_of_inter_eq (T := {x | g x = δ₂}) ha hria ha' hb hrib hb' h')]
  · -- Surjectivity: `exists_face_eq_inter_slab`.
    rintro ⟨G, hGne⟩
    obtain ⟨A, ⟨hA, hGA⟩ | ⟨hA, hGA⟩ | ⟨hA, hGA⟩⟩ :=
      hX.exists_face_eq_inter_slab hδ G.isFaceOf hGne
    · exact ⟨Sum.inl (Sum.inl ⟨A, hA⟩), Subtype.ext (SetLike.coe_injective hGA.symm)⟩
    · exact ⟨Sum.inl (Sum.inr ⟨A, hA⟩), Subtype.ext (SetLike.coe_injective hGA.symm)⟩
    · exact ⟨Sum.inr ⟨A, hA⟩, Subtype.ext (SetLike.coe_injective hGA.symm)⟩

end PolytopeSet

end KalaiD5
