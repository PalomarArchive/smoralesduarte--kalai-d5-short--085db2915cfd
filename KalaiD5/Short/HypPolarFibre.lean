module

public import KalaiD5.Short.HypBipyramid
public import KalaiD5.Geometry.PolarFaceEquiv
public import KalaiD5.Geometry.ProjectionQuotient

@[expose] public section

/-!
# Coordinates and the polar in case (iii) of the hyperplane reduction

Blueprint node `lem:hyp-polar-fibre`, clauses (a) and (b) (chapter `hyperplane.tex`); manuscript
`kalai_d5_reduced.tex` L153–L157 ("Put the equatorial hull `Q` at height zero. Shear and rescale to
place a highest outside vertex at `(0,1)`. The polar fibre over `h ∈ Q°` is then given by `|z| ≤ 1`
and `|L(h) + tz| ≤ 1` with `L` linear and `0 < t ≤ 1`.").

Setting: `E` a real vector space with `finrank ℝ E = 5`, `P ⊆ E` a full-dimensional polytope centred
at `0`, `H` a linear hyperplane (`IsCoatom H`) missing exactly two antipodal vertex pairs of `P`
(`(extremePoints ℝ P \ H).ncard = 4`). Written inline throughout:
* `Q = convexHull ℝ (extremePoints ℝ P ∩ H)`, the equatorial hull, and `QH = (↑)⁻¹' Q ⊆ H`, the same
  set seen inside `H`.

Main results:
* `exists_linearEquiv_prod_of_ker_eq` (now in `KalaiD5.Geometry.ProjectionQuotient`, imported here):
  for `ζ` with `ker ζ = H` and `ζ p = 1`, the linear isomorphism `Φ : E ≃ H × ℝ`,
  `Φ x = (x - ζ x • p, ζ x)`;
* `CentralAt.exists_polarFibre_coords` (clause (a), coordinates): the normalized functional `ζ`, the
  highest outside vertex `p`, the second outside vertex `p'` at height `t ∈ (0, 1]`, and
  `a = p' - t • p ≠ 0`;
* `CentralAt.image_eq_polarFibreModel` (clause (a), image):
  `Φ P = conv ((QH × {0}) ∪ {±(0,1), ±(a,t)})`;
* `CentralAt.image_polar_eq_polarFibre` (clause (b)): the isomorphism `Ψ ℓ = (ℓ|_H, ℓ p)` maps the
  polar `P°` onto `X = {(h,z) | h ∈ QH°, |z| ≤ 1, |h a + t z| ≤ 1}`, and `s(X) = s(P)`.

Clauses (c)–(e) of the node (the projection, `K` and `S`, irredundancy) are not treated here.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Clause (a): coordinates -/

section Coords

variable {P : Set E} {H : Submodule ℝ E}

/-- A nonzero linear form has a hyperplane coatom as kernel exactly: for a coatom `H` there is
`ζ₀` with `ker ζ₀ = H`. -/
theorem exists_dual_ker_eq_of_isCoatom (hH : IsCoatom H) :
    ∃ ζ₀ : Module.Dual ℝ E, LinearMap.ker ζ₀ = H := by
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top H hH.lt_top
  refine ⟨f, ?_⟩
  rcases hle.lt_or_eq with hlt | heq
  · exact absurd (LinearMap.ker_eq_top.1 (hH.2 _ hlt)) hf0
  · exact heq.symm

/-- A four-element set literal is the union of its first two and its last two elements. -/
theorem insert_four_eq_union {α : Type*} (a b c d : α) :
    ({a, b, c, d} : Set α) = {a, b} ∪ {c, d} := by
  ext x
  simp only [mem_insert_iff, mem_singleton_iff, mem_union]
  tauto

/-- Up to sign, any vector on which a linear form does not vanish is one on which it is positive:
some `q'` with `{q', -q'} = {q, -q}` has `f q' = |f q|`. -/
theorem exists_pair_eq_of_apply_ne_zero (f : Module.Dual ℝ E) {q : E} (hq : f q ≠ 0) :
    ∃ q' : E, ({q', -q'} : Set E) = {q, -q} ∧ f q' = |f q| := by
  rcases hq.lt_or_gt with hlt | hgt
  · refine ⟨-q, ?_, by rw [map_neg, abs_of_neg hlt]⟩
    rw [neg_neg, Set.pair_comm]
  · exact ⟨q, rfl, (abs_of_pos hgt).symm⟩

/-- Clause (a), coordinates, once the missed pairs `{±p₁}`, `{±p₂}` are ordered so that
`|ζ₀ p₂| ≤ |ζ₀ p₁|`. -/
theorem exists_polarFibre_coords_aux {ζ₀ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ₀ = H) (hM : (extremePoints ℝ P \ (H : Set E)).ncard = 4) {p₁ p₂ : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p₁, -p₁, p₂, -p₂}) (hle : |ζ₀ p₂| ≤ |ζ₀ p₁|) :
    ∃ (ζ : Module.Dual ℝ E) (p p' : E) (t : ℝ), LinearMap.ker ζ = H ∧ p ∈ extremePoints ℝ P ∧
      p' ∈ extremePoints ℝ P ∧ extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'} ∧ ζ p = 1 ∧
      ζ p' = t ∧ 0 < t ∧ t ≤ 1 ∧ (∀ v ∈ extremePoints ℝ P, |ζ v| ≤ 1) ∧ p' - t • p ≠ 0 := by
  set M := extremePoints ℝ P \ (H : Set E) with hMdef
  have hnotH : ∀ v ∈ M, ζ₀ v ≠ 0 := fun v hv h ↦ hv.2 (hker ▸ LinearMap.mem_ker.2 h)
  have h1 : ζ₀ p₁ ≠ 0 := hnotH p₁ (by rw [hMeq]; simp)
  have h2 : ζ₀ p₂ ≠ 0 := hnotH p₂ (by rw [hMeq]; simp)
  obtain ⟨p, hpp, hζp⟩ := exists_pair_eq_of_apply_ne_zero ζ₀ h1
  obtain ⟨p', hpp', hζp'⟩ := exists_pair_eq_of_apply_ne_zero ζ₀ h2
  have hMeq' : M = {p, -p, p', -p'} := by
    rw [hMeq, insert_four_eq_union, insert_four_eq_union, hpp, hpp']
  have hpM : p ∈ M := by rw [hMeq']; simp
  have hnpM : -p ∈ M := by rw [hMeq']; simp
  have hp'M : p' ∈ M := by rw [hMeq']; simp
  have hpos : 0 < ζ₀ p := hζp ▸ abs_pos.2 h1
  have hpos' : 0 < ζ₀ p' := hζp' ▸ abs_pos.2 h2
  set ζ : Module.Dual ℝ E := (ζ₀ p)⁻¹ • ζ₀ with hζdef
  have hζ : ∀ v, ζ v = ζ₀ v / ζ₀ p := fun v ↦ by
    rw [hζdef, LinearMap.smul_apply, smul_eq_mul, inv_mul_eq_div]
  have hζ1 : ζ p = 1 := by rw [hζ, div_self hpos.ne']
  have ht0 : 0 < ζ p' := by rw [hζ]; exact div_pos hpos' hpos
  have ht1 : ζ p' ≤ 1 := by
    rw [hζ, div_le_one hpos, hζp, hζp']
    exact hle
  refine ⟨ζ, p, p', ζ p', ?_, hpM.1, hp'M.1, hMeq', hζ1, rfl, ht0, ht1, ?_, ?_⟩
  · rw [hζdef, LinearMap.ker_smul _ _ (inv_ne_zero hpos.ne'), hker]
  · intro v hv
    by_cases hvH : v ∈ H
    · have : ζ₀ v = 0 := LinearMap.mem_ker.1 (hker ▸ hvH)
      rw [hζ, this, zero_div, abs_zero]
      exact zero_le_one
    · have hvM : v ∈ M := ⟨hv, hvH⟩
      rw [hMeq'] at hvM
      rcases hvM with rfl | rfl | rfl | rfl
      · rw [hζ1, abs_one]
      · rw [map_neg, hζ1, abs_neg, abs_one]
      · rw [abs_of_pos ht0]; exact ht1
      · rw [map_neg, abs_neg, abs_of_pos ht0]; exact ht1
  · intro ha
    have hp'eq : p' = ζ p' • p := sub_eq_zero.1 ha
    have hp0 : p ≠ 0 := fun h ↦ hpM.2 (h ▸ H.zero_mem)
    rcases ht1.lt_or_eq with hlt | heq
    · -- `p'` would be a proper convex combination of `p` and `-p`
      have hseg : p' ∈ openSegment ℝ p (-p) :=
        ⟨(1 + ζ p') / 2, (1 - ζ p') / 2, by linarith, by linarith, by ring, by
          rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
          conv_rhs => rw [hp'eq]
          congr 1
          ring⟩
      obtain ⟨h1, h2⟩ := (mem_extremePoints.1 hp'M.1).2 p (extremePoints_subset hpM.1) (-p)
        (extremePoints_subset hnpM.1) hseg
      refine hp0 ?_
      have h3 : p = -p := h1.trans h2.symm
      have h4 : (2 : ℝ) • p = 0 := by
        rw [two_smul]
        nth_rw 2 [h3]
        exact add_neg_cancel p
      exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
    · -- `p' = p`, so only one pair is missed
      rw [heq, one_smul] at hp'eq
      have hMp : M = {p, -p} := by
        rw [hMeq', hp'eq]
        ext x
        simp only [mem_insert_iff, mem_singleton_iff]
        tauto
      have := Set.ncard_insert_le p ({-p} : Set E)
      rw [Set.ncard_singleton, ← hMp, hM] at this
      omega

/-- **Lemma `lem:hyp-polar-fibre` (a), coordinates.** Let `P` be a full-dimensional polytope centred
at `0` in a five-dimensional space and `H` a linear hyperplane missing exactly two antipodal vertex
pairs of `P`. Then there are a linear form `ζ` with `ker ζ = H` and vertices `p`, `p'`, one in each
missed pair, with `ζ p = 1`, `t := ζ p' ∈ (0, 1]` and `|ζ v| ≤ 1` for every vertex `v` (so `p` is a
highest outside vertex), and `a = p' - t • p ≠ 0`. -/
theorem CentralAt.exists_polarFibre_coords (hP : PolytopeSet P) (_hfull : FullDim P)
    (hc : CentralAt 0 P) (_h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hM : (extremePoints ℝ P \ (H : Set E)).ncard = 4) :
    ∃ (ζ : Module.Dual ℝ E) (p p' : E) (t : ℝ), LinearMap.ker ζ = H ∧ p ∈ extremePoints ℝ P ∧
      p' ∈ extremePoints ℝ P ∧ extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'} ∧ ζ p = 1 ∧
      ζ p' = t ∧ 0 < t ∧ t ≤ 1 ∧ (∀ v ∈ extremePoints ℝ P, |ζ v| ≤ 1) ∧ p' - t • p ≠ 0 := by
  obtain ⟨ζ₀, hker⟩ := exists_dual_ker_eq_of_isCoatom hH
  have hMf : (extremePoints ℝ P \ (H : Set E)).Finite :=
    (hP.extremePoints_finite).subset sdiff_subset
  have hM0 : (0 : E) ∉ extremePoints ℝ P \ (H : Set E) := fun h ↦ h.2 H.zero_mem
  have hne : (extremePoints ℝ P \ (H : Set E)).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨p₁, -, hcase⟩ := exists_eq_pair_or_eq_two_pairs hMf
    (fun v hv ↦ hc.neg_mem_extremePoints_diff hv) hM0 hne hM.le
  rcases hcase with ⟨-, h2⟩ | ⟨p₂, -, hMeq, -⟩
  · omega
  rcases le_total |ζ₀ p₂| |ζ₀ p₁| with hle | hle
  · exact exists_polarFibre_coords_aux hker hM hMeq hle
  · refine exists_polarFibre_coords_aux hker hM ?_ hle
    rw [hMeq, insert_four_eq_union, insert_four_eq_union, Set.union_comm]

/-- In the coordinates `Φ x = (x - ζ x • p, ζ x)`, a point of `H` goes to `(x, 0)`. -/
theorem image_eq_prod_zero_of_mem {H : Submodule ℝ E} {ζ : Module.Dual ℝ E} {p : E}
    (hker : LinearMap.ker ζ = H) {Φ : E ≃ₗ[ℝ] H × ℝ}
    (hΦ : ∀ x, ((Φ x).1 : E) = x - ζ x • p ∧ (Φ x).2 = ζ x) (y : H) : Φ y = (y, 0) := by
  have hy : ζ y = 0 := LinearMap.mem_ker.1 (hker ▸ y.2)
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [(hΦ y).1, hy, zero_smul, sub_zero]
  · rw [(hΦ y).2, hy]

/-- **Lemma `lem:hyp-polar-fibre` (a), the image.** With `ζ`, `p`, `p'`, `t` as in
`CentralAt.exists_polarFibre_coords`, `a = p' - t • p ∈ H` and the coordinates
`Φ x = (x - ζ x • p, ζ x)` of `exists_linearEquiv_prod_of_ker_eq`, the image of `P` is
`conv ((QH × {0}) ∪ {±(0,1), ±(a,t)})`, where `QH ⊆ H` is the equatorial hull
`Q = conv (vert P ∩ H)` seen in `H`.

The hypothesis `(extremePoints ℝ P \ H).ncard = 4` of the blueprint's case (iii) is not needed:
the description `extremePoints ℝ P \ H = {p, -p, p', -p'}` already bounds the count by `4`. -/
theorem CentralAt.image_eq_polarFibreModel (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H) {ζ : Module.Dual ℝ E}
    {p p' : E} {t : ℝ} (hker : LinearMap.ker ζ = H) (hp : ζ p = 1) (hp' : ζ p' = t)
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {a : H}
    (ha : (a : E) = p' - t • p) {Φ : E ≃ₗ[ℝ] H × ℝ}
    (hΦ : ∀ x, ((Φ x).1 : E) = x - ζ x • p ∧ (Φ x).2 = ζ x) :
    Φ '' P = convexHull ℝ ((fun q : H ↦ (q, (0 : ℝ))) ''
        (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∪
      {((0 : H), (1 : ℝ)), ((0 : H), (-1 : ℝ)), (a, t), (-a, -t)}) := by
  set Q := convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) with hQdef
  have hM4 : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4 := by
    rw [hMeq]
    refine (Set.ncard_insert_le _ _).trans ?_
    refine (Nat.add_le_add_right (Set.ncard_insert_le _ _) 1).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Set.ncard_insert_le _ _) 1) 1).trans ?_
    rw [Set.ncard_singleton]
  have hspec := (hc.convexHull_extremePoints_inter_spec hP hfull h5 hH hM4).2.2.2.2.2.2
  rw [← hQdef, hMeq] at hspec
  have hQH : Q ⊆ (H : Set E) :=
    convexHull_min inter_subset_right H.convex
  -- the images of the generators
  have hΦp : Φ p = (0, 1) := Prod.ext (Subtype.ext (by simp [(hΦ p).1, hp])) (by simp [hΦ, hp])
  have hΦp' : Φ p' = (a, t) :=
    Prod.ext (Subtype.ext (by rw [(hΦ p').1, hp', ha])) (by rw [(hΦ p').2, hp'])
  have hQ : Φ '' Q = (fun q : H ↦ (q, (0 : ℝ))) '' (((↑) : H → E) ⁻¹' Q) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hQH hx⟩, hx, (image_eq_prod_zero_of_mem hker hΦ ⟨x, hQH hx⟩).symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, image_eq_prod_zero_of_mem hker hΦ q⟩
  conv_lhs => rw [hspec]
  rw [← LinearEquiv.coe_toLinearMap, LinearMap.image_convexHull, LinearEquiv.coe_toLinearMap,
    image_union, hQ]
  congr 2
  simp only [image_insert_eq, image_singleton, map_neg, hΦp, hΦp', Prod.neg_mk, neg_zero]

end Coords

/-! ### Clause (b): the polar -/

section Polar

variable {P : Set E} {H : Submodule ℝ E}

/-- **Lemma `lem:hyp-polar-fibre` (b), the polar.** In the coordinates of
`CentralAt.image_eq_polarFibreModel`, pair `H* × ℝ` with `H × ℝ` by `⟨(h,z),(y,s)⟩ = h y + z s`.
The linear isomorphism `Ψ : E* ≃ H* × ℝ`, `Ψ ℓ = (ℓ|_H, ℓ p)`, maps the polar `P°` onto
`X = {(h, z) | h ∈ QH°, |z| ≤ 1, |h a + t z| ≤ 1}`, and `s(X) = s(P°) = s(P)`.

The hypotheses on `p'` (`ζ p' = t`, `a = p' - t • p`) are not needed here: they enter only through
the description of `Φ P`, which is assumed. -/
theorem CentralAt.image_polar_eq_polarFibre (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) {ζ : Module.Dual ℝ E} {p : E} {t : ℝ}
    (hker : LinearMap.ker ζ = H) (hp : ζ p = 1) {a : H} {Φ : E ≃ₗ[ℝ] H × ℝ}
    (hΦ : ∀ x, ((Φ x).1 : E) = x - ζ x • p ∧ (Φ x).2 = ζ x)
    (hPhi : Φ '' P = convexHull ℝ ((fun q : H ↦ (q, (0 : ℝ))) ''
        (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∪
      {((0 : H), (1 : ℝ)), ((0 : H), (-1 : ℝ)), (a, t), (-a, -t)})) :
    ∃ Ψ : Module.Dual ℝ E ≃ₗ[ℝ] Module.Dual ℝ H × ℝ,
      (∀ ℓ, Ψ ℓ = (ℓ ∘ₗ H.subtype, ℓ p)) ∧
      Ψ '' polar P = {w : Module.Dual ℝ H × ℝ |
        w.1 ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
          |w.2| ≤ 1 ∧ |w.1 a + t * w.2| ≤ 1} ∧
      faceCount {w : Module.Dual ℝ H × ℝ |
        w.1 ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
          |w.2| ≤ 1 ∧ |w.1 a + t * w.2| ≤ 1} = faceCount P := by
  set QH := ((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) with hQHdef
  have hΦH := image_eq_prod_zero_of_mem hker hΦ
  have hΦp1 : (Φ p).1 = 0 := Subtype.ext (by simp [(hΦ p).1, hp])
  -- the pairing: `ℓ x = (ℓ|_H) (Φ x).1 + ℓ p * (Φ x).2`
  have hkey : ∀ (ℓ : Module.Dual ℝ E) x, ℓ x = ℓ ((Φ x).1 : E) + ℓ p * (Φ x).2 := fun ℓ x ↦ by
    rw [(hΦ x).1, (hΦ x).2, map_sub, map_smul, smul_eq_mul]
    ring
  let Ψ : Module.Dual ℝ E ≃ₗ[ℝ] Module.Dual ℝ H × ℝ :=
    { toFun := fun ℓ ↦ (ℓ ∘ₗ H.subtype, ℓ p)
      map_add' := fun ℓ ℓ' ↦ by ext <;> simp
      map_smul' := fun c ℓ ↦ by ext <;> simp
      invFun := fun w ↦ w.1 ∘ₗ (LinearMap.fst ℝ H ℝ ∘ₗ Φ.toLinearMap) + w.2 • ζ
      left_inv := fun ℓ ↦ by
        ext x
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          LinearEquiv.coe_coe, LinearMap.fst_apply, Submodule.subtype_apply, smul_eq_mul]
        rw [hkey ℓ x, (hΦ x).2]
      right_inv := fun w ↦ by
        ext y
        · have hy : ζ y = 0 := LinearMap.mem_ker.1 (hker ▸ y.2)
          simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
            LinearEquiv.coe_coe, LinearMap.fst_apply, Submodule.subtype_apply, smul_eq_mul]
          rw [hΦH y, hy, mul_zero, add_zero]
        · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
            LinearEquiv.coe_coe, LinearMap.fst_apply, smul_eq_mul]
          rw [hΦp1, map_zero, hp, zero_add, mul_one] }
  have hΨ : ∀ ℓ, Ψ ℓ = (ℓ ∘ₗ H.subtype, ℓ p) := fun _ ↦ rfl
  -- the linear form on `H × ℝ` given by `w`
  let lam : Module.Dual ℝ H × ℝ → Module.Dual ℝ (H × ℝ) := fun w ↦
    w.1 ∘ₗ LinearMap.fst ℝ H ℝ + w.2 • LinearMap.snd ℝ H ℝ
  have hlam : ∀ w y, lam w y = w.1 y.1 + w.2 * y.2 := fun _ _ ↦ rfl
  -- `w ∈ Ψ P°` iff `lam w ∈ (Φ P)°`
  have h1 : ∀ w, w ∈ Ψ '' polar P ↔ lam w ∈ polar (Φ '' P) := fun w ↦ by
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩ _ ⟨x, hx, rfl⟩
      rw [hlam, hΨ]
      simp only [LinearMap.comp_apply, Submodule.subtype_apply]
      rw [← hkey]
      exact hℓ x hx
    · intro h
      refine ⟨Ψ.symm w, fun x hx ↦ ?_, Ψ.apply_symm_apply w⟩
      have := h (Φ x) ⟨x, hx, rfl⟩
      rw [hlam] at this
      rw [hkey]
      have hw := Ψ.apply_symm_apply w
      rw [hΨ] at hw
      rw [← hw] at this
      simpa using this
  -- the polar of the generators
  have h2 : ∀ w, lam w ∈ polar (Φ '' P) ↔
      w.1 ∈ polar QH ∧ |w.2| ≤ 1 ∧ |w.1 a + t * w.2| ≤ 1 := fun w ↦ by
    rw [hPhi, polar_convexHull]
    simp only [polar, mem_ofPred_eq, forall_mem_union, forall_mem_image, forall_mem_insert,
      mem_singleton_iff, forall_eq, hlam, map_zero, map_neg, mul_zero, add_zero, zero_add,
      mul_one, mul_neg, abs_le]
    constructor
    · rintro ⟨hQ, h1, h2, h3, h4⟩
      exact ⟨hQ, ⟨by linarith, h1⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨hQ, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨hQ, h2, by linarith, by linarith, by linarith⟩
  have himage : Ψ '' polar P = {w : Module.Dual ℝ H × ℝ |
      w.1 ∈ polar QH ∧ |w.2| ≤ 1 ∧ |w.1 a + t * w.2| ≤ 1} := by
    ext w
    rw [h1, h2]
    rfl
  refine ⟨Ψ, hΨ, himage, ?_⟩
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  rw [← himage, ← LinearEquiv.coe_toAffineEquiv, faceCount_image_affineEquiv,
    faceCount_polar hP hfull hc]

end Polar

end KalaiD5
