module

public import KalaiD5.Short.PolarFibreProjection
public import KalaiD5.Geometry.ProjectionRoofs

@[expose] public section

/-!
# Roof cells over the faces of `K`: thick faces and the three cells over a crossing face

Blueprint node `lem:hyp-roofs`, clauses (a) and (b) (chapter `hyperplane.tex`); manuscript
`kalai_d5_reduced.tex` L155–L157 (the polar fibre `|z| ≤ 1`, `|L(h) + tz| ≤ 1` over `h ∈ Q°`; the
roofs bend at `L = ±(1 - t)` and coincide only at `L = ±(1 + t)`) and L164–L165 ("one cell on each roof
over each face off the outer levels, plus two per bend strictly crossing its relative interior (two
pieces and their seam)").

General setting of `KalaiD5.Short.PolarFibreProjection`, with no dimension hypothesis: `Y` is a real
vector space, `Qo : Set Y`, `L : Module.Dual ℝ Y` and `t : ℝ` with `0 < t` (no hypothesis `t ≤ 1`).
Written inline, with no new definition:
* `X = {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}`, `π = Prod.fst`,
  `e = ((0 : Y), (1 : ℝ))`, and `A` a face of `K = π '' X`;
* `thick`, `carried by A`, `upper` and `lower` exactly as in `KalaiD5.Geometry.ProjectionRoofs`.

Main results:
* (a) `thick_polarFibre_iff`: `A` is thick iff it is off the outer levels, i.e. `A ⊄ {L = 1 + t}` and
  `A ⊄ {L = -(1 + t)}`. A point of `A` with `|L| < 1 + t` has a two-point fibre
  (`exists_ne_mem_polarFibre_iff`); off the outer levels such a point exists, possibly as the midpoint
  of a point on each outer level (`A` is convex). No hypothesis that `A` is nonempty is needed: for
  `A = ∅` both sides are false.
* (b) `PolytopeSet.three_le_natCard_upper_of_crossing`: if `A` crosses the level `1 - t` of `L`, then
  `up(A) ≥ 3`; the three upper faces carried by `A` are the two pieces `X_A ∩ {z = 1}`,
  `X_A ∩ {L h + t z = 1}` of the upper roof over `A` (`X_A = X ∩ π ⁻¹' A`) and their seam.
  `PolytopeSet.three_le_natCard_lower_of_crossing` is the same for the level `-(1 - t)` and the lower
  roof (`z = -1`, `L h + t z = -1`).

Both cases of (b) are instances of the general (file-private) `three_le_natCard_of_roofs`, with
`(φ₁, φ₂) = (z, L h + t z)` for the upper roof and `(-z, -(L h + t z))` for the lower: two linear forms
`φ₁, φ₂ ≤ 1` on `X` cut faces `G₁ = X_A ∩ {φ₁ = 1}` and `G₂ = X_A ∩ {φ₂ = 1}` out of the full lift
(`isFaceOf_argmax`, `IsFaceOf.trans`), with seam `G₁ ∩ G₂` (`IsFaceOf.inter`); points of `G₁ \ G₂`,
`G₁ ∩ G₂` and `G₂ \ G₁` over relative interior points of `A` (`PolytopeSet.image_relint_eq_Ioo`) make
them nonempty, carried by `A` (`PolytopeSet.carried_iff_exists_mem_relint`) and pairwise distinct.
-/

open Set

namespace KalaiD5

/-- The set `F_C(b)` of `KalaiD5.Geometry.RelInterior`: `b` is a relative interior point of the
polytope `C` iff `𝓕[C] b = C`. -/
local notation "𝓕[" C "] " b:max => Set.ofPred fun x ↦ x ∈ C ∧ ∃ ε : ℝ, 0 < ε ∧ b + ε • (b - x) ∈ C

/-! ### General facts -/

/-- On a convex set `S` where `φ ≤ c`, the points where `φ = c` form a face of `S`, provided there
is one: they are the points where `φ` is maximal (`isFaceOf_argmax`). -/
private theorem isFaceOf_inter_setOf_eq_of_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (φ : Module.Dual ℝ E) {c : ℝ} (hle : ∀ x ∈ S, φ x ≤ c)
    {p : E} (hp : p ∈ S) (hpc : φ p = c) : IsFaceOf (S ∩ {x | φ x = c}) S := by
  have he : S ∩ {x | φ x = c} = {x ∈ S | ∀ y ∈ S, φ y ≤ φ x} := by
    ext x
    constructor
    · rintro ⟨hx, hxc⟩
      exact ⟨hx, fun y hy ↦ (hle y hy).trans hxc.ge⟩
    · rintro ⟨hx, hmax⟩
      exact ⟨hx, le_antisymm (hle x hx) (hpc ▸ hmax p hp)⟩
  rw [he]
  exact isFaceOf_argmax hS φ

/-- A finite type with three pairwise distinct elements has at least three elements. -/
private theorem three_le_natCard_of_ne {α : Type*} [Finite α] {a b c : α} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ Nat.card α :=
  calc 3 = ({a, b, c} : Set α).ncard := (Set.ncard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩).symm
    _ ≤ (univ : Set α).ncard := Set.ncard_le_ncard (subset_univ _) (toFinite _)
    _ = Nat.card α := Set.ncard_univ α

/-- **Relative interior points across a level** (blueprint `lem:relint-points` (e)). If a linear
functional `g` takes values below and above `c` on a polytope `Z`, then `Z` has relative interior
points `y₁, y₀, y₂` with `g y₁ < c = g y₀ < g y₂` (`PolytopeSet.image_relint_eq_Ioo`). -/
private theorem exists_relint_lt_eq_lt {E : Type*} [AddCommGroup E] [Module ℝ E] {Z : Set E}
    (hZ : PolytopeSet Z) (g : Module.Dual ℝ E) {c : ℝ} (h₁ : ∃ y ∈ Z, g y < c)
    (h₂ : ∃ y ∈ Z, c < g y) :
    ∃ y₁ y₀ y₂ : E, (y₁ ∈ Z ∧ 𝓕[Z] y₁ = Z) ∧ (y₀ ∈ Z ∧ 𝓕[Z] y₀ = Z) ∧
      (y₂ ∈ Z ∧ 𝓕[Z] y₂ = Z) ∧ g y₁ < c ∧ g y₀ = c ∧ c < g y₂ := by
  obtain ⟨a, ha, hga⟩ := h₁
  obtain ⟨b, hb, hgb⟩ := h₂
  obtain ⟨zM, hzM, hM⟩ := hZ.argmax_nonempty ⟨a, ha⟩ g
  obtain ⟨zm, hzm, hm⟩ := hZ.argmax_nonempty ⟨a, ha⟩ (-g)
  have hm' : ∀ z ∈ Z, g zm ≤ g z := fun z hz ↦ by simpa using hm z hz
  have hlo : g zm < c := (hm' a ha).trans_lt hga
  have hhi : c < g zM := hgb.trans_le (hM b hb)
  have himg := hZ.image_relint_eq_Ioo g hm' ⟨zm, hzm, rfl⟩ hM ⟨zM, hzM, rfl⟩ (hlo.trans hhi)
  have hmem : ∀ r ∈ Ioo (g zm) (g zM), ∃ y, (y ∈ Z ∧ 𝓕[Z] y = Z) ∧ g y = r := fun r hr ↦ by
    rw [← himg] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨y, hy, rfl⟩
  obtain ⟨y₁, hy₁, e₁⟩ := hmem ((g zm + c) / 2) ⟨by linarith, by linarith⟩
  obtain ⟨y₀, hy₀, e₀⟩ := hmem c ⟨hlo, hhi⟩
  obtain ⟨y₂, hy₂, e₂⟩ := hmem ((c + g zM) / 2) ⟨by linarith, by linarith⟩
  exact ⟨y₁, y₀, y₂, hy₁, hy₀, hy₂, by linarith, e₀, by linarith⟩

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- The projection of a polytope `X ⊆ Y × ℝ` is a polytope. -/
private theorem polytopeSet_image_fst' {X : Set (Y × ℝ)} (hX : PolytopeSet X) :
    PolytopeSet (Prod.fst '' X) := by
  simpa using hX.image (LinearMap.fst ℝ Y ℝ).toAffineMap

/-- A face `G` of `X` lying over `A` and containing a point over a relative interior point of `A`
is nonempty and carried by `A` (`PolytopeSet.carried_iff_exists_mem_relint`). -/
private theorem nonempty_carried_of_mem {X : Set (Y × ℝ)} (hX : PolytopeSet X)
    (A : Face (Prod.fst '' X)) (G : Face X) (hG : (G : Set (Y × ℝ)) ⊆ Prod.fst ⁻¹' (A : Set Y))
    {p : Y × ℝ} (hp : p ∈ (G : Set (Y × ℝ))) (hri : 𝓕[(A : Set Y)] p.1 = (A : Set Y)) :
    (G : Set (Y × ℝ)).Nonempty ∧ (Prod.fst '' (G : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
      ∀ A' : Face (Prod.fst '' X), Prod.fst '' (G : Set (Y × ℝ)) ⊆ (A' : Set Y) →
        (A : Set Y) ⊆ (A' : Set Y)) := by
  have hGA : Prod.fst '' (G : Set (Y × ℝ)) ⊆ (A : Set Y) := image_subset_iff.2 hG
  exact ⟨⟨p, hp⟩, (hX.carried_iff_exists_mem_relint G ⟨p, hp⟩ A hGA).2
    ⟨p.1, mem_image_of_mem _ hp, hri⟩⟩

/-- **Three roof faces over a face of the projection** (the proof of `lem:hyp-roofs` (b)). Let
`φ₁, φ₂ ≤ 1` on a polytope `X ⊆ Y × ℝ`, `A` a face of `π '' X`, and let `p₁, p₀, p₂ ∈ X` lie over
relative interior points of `A`, with `p₁ ∈ {φ₁ = 1} \ {φ₂ = 1}`, `p₀ ∈ {φ₁ = 1} ∩ {φ₂ = 1}` and
`p₂ ∈ {φ₂ = 1} \ {φ₁ = 1}`. Then the faces `G₁ = X_A ∩ {φ₁ = 1}`, `G₂ = X_A ∩ {φ₂ = 1}` and
`G₁ ∩ G₂` of `X` are nonempty, carried by `A` and pairwise distinct; so if every face on which
`φ₁ = 1` or `φ₂ = 1` has a property `Q`, at least three nonempty faces carried by `A` have it. -/
private theorem three_le_natCard_of_roofs {X : Set (Y × ℝ)} (hX : PolytopeSet X)
    (A : Face (Prod.fst '' X)) {Q : Face X → Prop} (φ₁ φ₂ : Module.Dual ℝ (Y × ℝ))
    (h₁ : ∀ x ∈ X, φ₁ x ≤ 1) (h₂ : ∀ x ∈ X, φ₂ x ≤ 1)
    (hQ : ∀ F : Face X, ((∀ x ∈ (F : Set (Y × ℝ)), φ₁ x = 1) ∨
      ∀ x ∈ (F : Set (Y × ℝ)), φ₂ x = 1) → Q F)
    {p₁ p₀ p₂ : Y × ℝ} (hp₁ : p₁ ∈ X ∧ φ₁ p₁ = 1 ∧ φ₂ p₁ < 1)
    (hp₀ : p₀ ∈ X ∧ φ₁ p₀ = 1 ∧ φ₂ p₀ = 1) (hp₂ : p₂ ∈ X ∧ φ₁ p₂ < 1 ∧ φ₂ p₂ = 1)
    (hr₁ : p₁.1 ∈ (A : Set Y) ∧ 𝓕[(A : Set Y)] p₁.1 = (A : Set Y))
    (hr₀ : p₀.1 ∈ (A : Set Y) ∧ 𝓕[(A : Set Y)] p₀.1 = (A : Set Y))
    (hr₂ : p₂.1 ∈ (A : Set Y) ∧ 𝓕[(A : Set Y)] p₂.1 = (A : Set Y)) :
    3 ≤ Nat.card {F : Face X // (F : Set (Y × ℝ)).Nonempty ∧
      (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
        ∀ A' : Face (Prod.fst '' X), Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) →
          (A : Set Y) ⊆ (A' : Set Y)) ∧ Q F} := by
  have := hX.finite_face
  -- The full lift `X_A` of `A` and the two pieces `G₁`, `G₂` of the roof over `A`.
  have hXA : IsFaceOf (X ∩ Prod.fst ⁻¹' (A : Set Y)) X :=
    IsFaceOf.inter_preimage_fst hX.convex A.isFaceOf
  have hm₁ : p₁ ∈ X ∩ Prod.fst ⁻¹' (A : Set Y) := ⟨hp₁.1, hr₁.1⟩
  have hm₀ : p₀ ∈ X ∩ Prod.fst ⁻¹' (A : Set Y) := ⟨hp₀.1, hr₀.1⟩
  have hm₂ : p₂ ∈ X ∩ Prod.fst ⁻¹' (A : Set Y) := ⟨hp₂.1, hr₂.1⟩
  have hG₁ : IsFaceOf (X ∩ Prod.fst ⁻¹' (A : Set Y) ∩ {x | φ₁ x = 1}) X :=
    (isFaceOf_inter_setOf_eq_of_mem hXA.convex φ₁ (fun x hx ↦ h₁ x hx.1) hm₁ hp₁.2.1).trans hXA
  have hG₂ : IsFaceOf (X ∩ Prod.fst ⁻¹' (A : Set Y) ∩ {x | φ₂ x = 1}) X :=
    (isFaceOf_inter_setOf_eq_of_mem hXA.convex φ₂ (fun x hx ↦ h₂ x hx.1) hm₂ hp₂.2.2).trans hXA
  let F₁ : Face X := ⟨_, hG₁⟩
  let F₂ : Face X := ⟨_, hG₂⟩
  let F₁₂ : Face X := ⟨_, hG₁.inter hG₂⟩
  have hq₁ : p₁ ∈ (F₁ : Set (Y × ℝ)) := ⟨hm₁, hp₁.2.1⟩
  have hq₀ : p₀ ∈ (F₁₂ : Set (Y × ℝ)) := ⟨⟨hm₀, hp₀.2.1⟩, hm₀, hp₀.2.2⟩
  have hq₂ : p₂ ∈ (F₂ : Set (Y × ℝ)) := ⟨hm₂, hp₂.2.2⟩
  have c₁ := nonempty_carried_of_mem hX A F₁ (fun x hx ↦ hx.1.2) hq₁ hr₁.2
  have c₂ := nonempty_carried_of_mem hX A F₂ (fun x hx ↦ hx.1.2) hq₂ hr₂.2
  have c₁₂ := nonempty_carried_of_mem hX A F₁₂ (fun x hx ↦ hx.1.1.2) hq₀ hr₀.2
  -- Distinctness: `p₁ ∈ G₁ \ G₂` and `p₂ ∈ G₂ \ G₁`.
  have hn₁ : p₁ ∉ (F₂ : Set (Y × ℝ)) := fun h ↦ (h.2 ▸ hp₁.2.2).false
  have hn₂ : p₂ ∉ (F₁ : Set (Y × ℝ)) := fun h ↦ (h.2 ▸ hp₂.2.1).false
  refine three_le_natCard_of_ne
    (a := ⟨F₁, c₁.1, c₁.2, hQ F₁ (Or.inl fun x hx ↦ hx.2)⟩)
    (b := ⟨F₂, c₂.1, c₂.2, hQ F₂ (Or.inr fun x hx ↦ hx.2)⟩)
    (c := ⟨F₁₂, c₁₂.1, c₁₂.2, hQ F₁₂ (Or.inl fun x hx ↦ hx.1.2)⟩) ?_ ?_ ?_
  all_goals
    intro h
    have h' := congrArg (fun F : Face X ↦ (F : Set (Y × ℝ))) (congrArg Subtype.val h)
    simp only at h'
  · exact hn₁ (h' ▸ hq₁)
  · exact hn₁ (h' ▸ hq₁).2
  · exact hn₂ (h' ▸ hq₂).1

/-! ### The polar fibre model -/

variable {Qo : Set Y} {L : Module.Dual ℝ Y} {t : ℝ}

/-- The faces of `K = π '' X` lie in `Qo ∩ {|L| ≤ 1 + t}` (`image_fst_polarFibre`). -/
private theorem mem_of_mem_face_polarFibre (ht : 0 < t)
    (A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}))
    {y : Y} (hy : y ∈ (A : Set Y)) : y ∈ Qo ∧ |L y| ≤ 1 + t := by
  have := A.isFaceOf.isExtreme.subset hy
  rwa [image_fst_polarFibre ht] at this

/-- **Lemma `lem:hyp-roofs` (a).** A face `A` of `K = π '' X` is thick (some fibre over `A` has two
distinct points) iff it is off the outer levels: `A ⊄ {L = 1 + t}` and `A ⊄ {L = -(1 + t)}`. -/
theorem thick_polarFibre_iff (ht : 0 < t)
    (A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1})) :
    (∃ y ∈ (A : Set Y), ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧
        (y, z₁) ∈ {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} ∧
        (y, z₂) ∈ {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) ↔
      (¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t) := by
  constructor
  · rintro ⟨y, hy, hfib⟩
    have hlt := abs_lt.1 ((exists_ne_mem_polarFibre_iff ht y).1 hfib).2
    exact ⟨fun h ↦ (h y hy ▸ hlt.2).false, fun h ↦ (h y hy ▸ hlt.1).false⟩
  · rintro ⟨h₁, h₂⟩
    push Not at h₁ h₂
    obtain ⟨y₁, hy₁, e₁⟩ := h₁
    obtain ⟨y₂, hy₂, e₂⟩ := h₂
    -- A point of `A` with `|L| < 1 + t`.
    have key : ∃ y ∈ (A : Set Y), |L y| < 1 + t := by
      have b₁ := abs_le.1 (mem_of_mem_face_polarFibre ht A hy₁).2
      have b₂ := abs_le.1 (mem_of_mem_face_polarFibre ht A hy₂).2
      rcases b₁.1.lt_or_eq with l₁ | l₁
      · exact ⟨y₁, hy₁, abs_lt.2 ⟨l₁, b₁.2.lt_of_ne e₁⟩⟩
      rcases b₂.2.lt_or_eq with l₂ | l₂
      · exact ⟨y₂, hy₂, abs_lt.2 ⟨b₂.1.lt_of_ne (Ne.symm e₂), l₂⟩⟩
      -- One point on each outer level: their midpoint has `L = 0`.
      refine ⟨(1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂,
        A.isFaceOf.convex hy₁ hy₂ (by norm_num) (by norm_num) (by norm_num), ?_⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← l₁, l₂]
      rw [abs_lt]
      constructor <;> linarith
    obtain ⟨y, hy, hlt⟩ := key
    exact ⟨y, hy, (exists_ne_mem_polarFibre_iff ht y).2 ⟨(mem_of_mem_face_polarFibre ht A hy).1, hlt⟩⟩

/-- **Lemma `lem:hyp-roofs` (b), upper roof.** If the face `A` of `K = π '' X` crosses the level
`1 - t` of `L` (the bend of the upper roof), then at least three nonempty upper faces of `X` are
carried by `A`: `up(A) ≥ 3`. They are `G₁ = X_A ∩ {z = 1}`, `G₂ = X_A ∩ {L h + t z = 1}` and their
seam `G₁ ∩ G₂`, where `X_A = X ∩ π ⁻¹' A`; over relative interior points `y₁, y₀, y₂` of `A` with
`L y₁ < 1 - t = L y₀ < L y₂` lie `(y₁, 1) ∈ G₁ \ G₂`, `(y₀, 1) ∈ G₁ ∩ G₂` and
`(y₂, (1 - L y₂)/t) ∈ G₂ \ G₁`. -/
theorem PolytopeSet.three_le_natCard_upper_of_crossing
    (hX : PolytopeSet {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) (ht : 0 < t)
    (A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}))
    (hcross : (∃ y ∈ (A : Set Y), L y < 1 - t) ∧ ∃ y ∈ (A : Set Y), 1 - t < L y) :
    3 ≤ Nat.card {F : Face {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} //
      (F : Set (Y × ℝ)).Nonempty ∧
      (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
        ∀ A' : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}),
          Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (A : Set Y) ⊆ (A' : Set Y)) ∧
      ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ →
        x + μ • ((0 : Y), (1 : ℝ)) ∉
          {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}} := by
  have hmemX : ∀ y z, (y, z) ∈ {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} ↔
      y ∈ Qo ∧ |z| ≤ 1 ∧ |L y + t * z| ≤ 1 := fun _ _ ↦ Iff.rfl
  obtain ⟨y₁, y₀, y₂, hr₁, hr₀, hr₂, e₁, e₀, e₂⟩ :=
    exists_relint_lt_eq_lt (A.isFaceOf.polytopeSet (polytopeSet_image_fst' hX)) L hcross.1 hcross.2
  have b₁ := mem_of_mem_face_polarFibre ht A hr₁.1
  have b₀ := mem_of_mem_face_polarFibre ht A hr₀.1
  have b₂ := mem_of_mem_face_polarFibre ht A hr₂.1
  rw [abs_le] at b₁ b₀ b₂
  -- `φ₁ (h, z) = z` and `φ₂ (h, z) = L h + t z`, both `≤ 1` on `X`.
  let φ₁ : Module.Dual ℝ (Y × ℝ) := LinearMap.snd ℝ Y ℝ
  let φ₂ : Module.Dual ℝ (Y × ℝ) := L.comp (LinearMap.fst ℝ Y ℝ) + t • LinearMap.snd ℝ Y ℝ
  have hφ₁ : ∀ w : Y × ℝ, φ₁ w = w.2 := fun _ ↦ rfl
  have hφ₂ : ∀ w : Y × ℝ, φ₂ w = L w.1 + t * w.2 := fun _ ↦ rfl
  have htz : t * ((1 - L y₂) / t) = 1 - L y₂ := mul_div_cancel₀ _ ht.ne'
  have hz₂ : (1 - L y₂) / t < 1 := by rw [div_lt_one ht]; linarith
  have hz₂' : -1 ≤ (1 - L y₂) / t := by rw [le_div_iff₀ ht]; linarith
  refine three_le_natCard_of_roofs hX A φ₁ φ₂ (fun x hx ↦ (abs_le.1 hx.2.1).2)
    (fun x hx ↦ (abs_le.1 hx.2.2).2) ?_ (p₁ := (y₁, 1)) (p₀ := (y₀, 1))
    (p₂ := (y₂, (1 - L y₂) / t)) ?_ ?_ ?_ hr₁ hr₀ hr₂
  · -- On `G₁` and on `G₂`, moving up by `μ > 0` leaves `X`.
    rintro F (hF | hF) x hx μ hμ ⟨-, hz, hLz⟩
    · have h1 : x.2 = 1 := hF x hx
      have := (abs_le.1 hz).2
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one] at this
      linarith
    · have h1 : L x.1 + t * x.2 = 1 := hF x hx
      have := (abs_le.1 hLz).2
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
        add_zero, smul_zero] at this
      nlinarith [mul_pos ht hμ]
  · refine ⟨(hmemX _ _).2 ⟨b₁.1, by simp, abs_le.2 ⟨by linarith, by linarith⟩⟩, rfl, ?_⟩
    rw [hφ₂]
    simp only [mul_one]
    linarith
  · refine ⟨(hmemX _ _).2 ⟨b₀.1, by simp, abs_le.2 ⟨by linarith, by linarith⟩⟩, rfl, ?_⟩
    rw [hφ₂]
    simp only [mul_one]
    linarith
  · refine ⟨(hmemX _ _).2 ⟨b₂.1, abs_le.2 ⟨hz₂', hz₂.le⟩, ?_⟩, hz₂, ?_⟩
    · rw [htz, abs_le]
      constructor <;> linarith
    · rw [hφ₂]
      simp only
      rw [htz]
      ring

/-- **Lemma `lem:hyp-roofs` (b), lower roof.** If the face `A` of `K = π '' X` crosses the level
`-(1 - t)` of `L` (the bend of the lower roof), then at least three nonempty lower faces of `X` are
carried by `A`: `low(A) ≥ 3`. They are `G₁ = X_A ∩ {z = -1}`, `G₂ = X_A ∩ {L h + t z = -1}` and their
seam; over relative interior points `y₁, y₀, y₂` of `A` with `L y₁ < -(1 - t) = L y₀ < L y₂` lie
`(y₂, -1) ∈ G₁ \ G₂`, `(y₀, -1) ∈ G₁ ∩ G₂` and `(y₁, (-1 - L y₁)/t) ∈ G₂ \ G₁`. -/
theorem PolytopeSet.three_le_natCard_lower_of_crossing
    (hX : PolytopeSet {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) (ht : 0 < t)
    (A : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}))
    (hcross : (∃ y ∈ (A : Set Y), L y < -(1 - t)) ∧ ∃ y ∈ (A : Set Y), -(1 - t) < L y) :
    3 ≤ Nat.card {F : Face {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} //
      (F : Set (Y × ℝ)).Nonempty ∧
      (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
        ∀ A' : Face (Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}),
          Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (A : Set Y) ⊆ (A' : Set Y)) ∧
      ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ →
        x - μ • ((0 : Y), (1 : ℝ)) ∉
          {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}} := by
  have hmemX : ∀ y z, (y, z) ∈ {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} ↔
      y ∈ Qo ∧ |z| ≤ 1 ∧ |L y + t * z| ≤ 1 := fun _ _ ↦ Iff.rfl
  obtain ⟨y₁, y₀, y₂, hr₁, hr₀, hr₂, e₁, e₀, e₂⟩ :=
    exists_relint_lt_eq_lt (A.isFaceOf.polytopeSet (polytopeSet_image_fst' hX)) L hcross.1 hcross.2
  have b₁ := mem_of_mem_face_polarFibre ht A hr₁.1
  have b₀ := mem_of_mem_face_polarFibre ht A hr₀.1
  have b₂ := mem_of_mem_face_polarFibre ht A hr₂.1
  rw [abs_le] at b₁ b₀ b₂
  -- `φ₁ (h, z) = -z` and `φ₂ (h, z) = -(L h + t z)`, both `≤ 1` on `X`.
  let φ₁ : Module.Dual ℝ (Y × ℝ) := -LinearMap.snd ℝ Y ℝ
  let φ₂ : Module.Dual ℝ (Y × ℝ) := -(L.comp (LinearMap.fst ℝ Y ℝ) + t • LinearMap.snd ℝ Y ℝ)
  have hφ₁ : ∀ w : Y × ℝ, φ₁ w = -w.2 := fun _ ↦ rfl
  have hφ₂ : ∀ w : Y × ℝ, φ₂ w = -(L w.1 + t * w.2) := fun _ ↦ rfl
  have htz : t * ((-1 - L y₁) / t) = -1 - L y₁ := mul_div_cancel₀ _ ht.ne'
  have hz₁ : -1 < (-1 - L y₁) / t := by rw [lt_div_iff₀ ht]; linarith
  have hz₁' : (-1 - L y₁) / t ≤ 1 := by rw [div_le_iff₀ ht]; linarith
  refine three_le_natCard_of_roofs hX A φ₁ φ₂
    (fun x hx ↦ by rw [hφ₁]; linarith [(abs_le.1 hx.2.1).1])
    (fun x hx ↦ by rw [hφ₂]; linarith [(abs_le.1 hx.2.2).1]) ?_ (p₁ := (y₂, -1)) (p₀ := (y₀, -1))
    (p₂ := (y₁, (-1 - L y₁) / t)) ?_ ?_ ?_ hr₂ hr₀ hr₁
  · -- On `G₁` and on `G₂`, moving down by `μ > 0` leaves `X`.
    rintro F (hF | hF) x hx μ hμ ⟨-, hz, hLz⟩
    · have h1 : -x.2 = 1 := hF x hx
      have := (abs_le.1 hz).1
      simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, mul_one] at this
      linarith
    · have h1 : -(L x.1 + t * x.2) = 1 := hF x hx
      have := (abs_le.1 hLz).1
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
        sub_zero, smul_zero] at this
      nlinarith [mul_pos ht hμ]
  · refine ⟨(hmemX _ _).2 ⟨b₂.1, by simp, abs_le.2 ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩
    · rw [hφ₁]; ring
    · rw [hφ₂]
      linarith
  · refine ⟨(hmemX _ _).2 ⟨b₀.1, by simp, abs_le.2 ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩
    · rw [hφ₁]; ring
    · rw [hφ₂]
      linarith
  · refine ⟨(hmemX _ _).2 ⟨b₁.1, abs_le.2 ⟨hz₁.le, hz₁'⟩, ?_⟩, ?_, ?_⟩
    · rw [htz, abs_le]
      constructor <;> linarith
    · rw [hφ₁]; linarith
    · rw [hφ₂]
      simp only
      rw [htz]
      ring

end KalaiD5
