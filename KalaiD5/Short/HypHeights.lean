module

public import KalaiD5.Short.HypTOne
public import KalaiD5.Short.HypTightKernel

@[expose] public section

/-!
# Heights and upper neighbours at equality in case (iii) of the hyperplane reduction

Blueprint node `lem:hyp-heights` (chapter `hyperplane.tex`); manuscript
`kalai_d5_reduced.tex` L180–L181.

Setting: the polar-fibre data of `CentralAt.polarFibre_hannerIn_of_faceCount_eq` (`E` an arbitrary
real vector space with `finrank ℝ E = 5`, `P` a full-dimensional centred polytope, `H` a coatom
spanned by the vertices of `P` in it, `vert P \ H = {±p, ±p'}`, `ζ p = 1`, `ζ p' = t ∈ (0, 1]`,
`a = p' - t • p`) with `s(P) = 243`. Then `t = 1` (`CentralAt.polarFibre_eq_one_of_faceCount_eq`),
and, with `QH`, `K = QH° ∩ {|h a| ≤ 1 + t}`, `S = QH° ∩ {|h a| ≤ 1 - t}` written inline (no new
definition) and the top `T = K ∩ {h a = 1 + t}`:

* `CentralAt.polarFibreVertex_apply_of_faceCount_eq` and
  `CentralAt.extremePoints_polarFibreSection_eq_of_faceCount_eq` (clause (a)): a vertex of `K` has
  `L ∈ {-(1 + t), 0, 1 + t}` and `vert S = vert K ∩ ker L`;
* `CentralAt.polarFibreTop_spec_of_faceCount_eq` (clause (b)): `T` is a nonempty face of `K`,
  `vert T = vert K ∩ {L = 1 + t}`, and `K ∩ {L = -(1 + t)} = -T`;
* `CentralAt.existsUnique_upperNeighbour_of_faceCount_eq` and
  `CentralAt.lowerNeighbour_spec_of_faceCount_eq` (clause (c)): a vertex of `S` has exactly one
  neighbour in `K` with `L > 0`, of height `1 + t` and a vertex of `T`; and exactly one neighbour
  with `L < 0`, of height `-(1 + t)`, namely the negative of the upper neighbour of `-v`.

The proofs run in a generic setting `Y`, `Qo`, `L`, `t` (the first section, private): `X` is a
polytope, `t = 1`, `K = Prod.fst '' X` is centred at `0` and `L > 0` somewhere on it, and
`s(X) = s(K) + 6 s(K ∩ ker L)`. (a) A vertex `v` of `K` with `L v ≠ ±(1 + t)` gives the face `{v}`
off the outer levels; by `PolytopeSet.kernel_tight_of_faceCount_eq` it meets `ker L`, so `L v = 0`.
(b) The maximum of `L` over `K` is attained at a vertex, of height `1 + t` by (a), and `T` is the face
where it is attained (`isFaceOf_argmax`). (c) Existence is `PolytopeSet.exists_isEdge_lt` towards a
vertex of `T`. For uniqueness, an edge `[v, v']` with `L v' > 0` is a face of `K` with `L ≥ 0`, meeting
`ker L` in `{v}` and not contained in it, so it is the coface `{v}⁺`
(`PolytopeSet.eq_kernel_coface_pos_of_faceCount_eq`); two such edges are the same segment, hence have
the same far endpoint. The lower clause is the upper clause for `-v`, with `K = -K`.
-/

open Set Module

namespace KalaiD5

section Generic

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {Qo : Set Y} {L : Module.Dual ℝ Y} {t : ℝ}
  {K : Set Y}

/- Local notation: a syntactic abbreviation of the inline term, referring to the section variables
`Y`, `Qo`, `L`, `t` (hygiene is off for that). -/
set_option hygiene false in
local notation "𝐗" => {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}

/-- A linear functional attains its maximum over a nonempty polytope at a vertex. -/
private theorem exists_extremePoint_max_apply {X : Set Y} (hX : PolytopeSet X) (hne : X.Nonempty)
    (ψ : Module.Dual ℝ Y) : ∃ v ∈ extremePoints ℝ X, ∀ y ∈ X, ψ y ≤ ψ v := by
  obtain ⟨x, hx⟩ := hX.argmax_nonempty hne ψ
  have hx' : x ∈ convexHull ℝ {v ∈ extremePoints ℝ X | ∀ y ∈ X, ψ y ≤ ψ v} := by
    rw [← hX.argmax_eq_convexHull ψ]
    exact hx
  obtain ⟨v, hv⟩ := (convexHull_nonempty_iff).1 ⟨x, hx'⟩
  exact ⟨v, hv.1, hv.2⟩

/-- The projection `K = π X` of a polytope `X` is a polytope. -/
private theorem polytopeSet_of_image_fst (hX : PolytopeSet 𝐗) (hKe : Prod.fst '' 𝐗 = K) :
    PolytopeSet K := by
  subst hKe
  simpa using hX.image (LinearMap.fst ℝ Y ℝ).toAffineMap

/-- If `L > 0` somewhere on a set centred at `0`, then `L < 0` somewhere on it. -/
private theorem exists_apply_neg_of_centralAt (hKc : CentralAt 0 K) (hpos : ∃ y ∈ K, 0 < L y) :
    ∃ y ∈ K, L y < 0 := by
  obtain ⟨y, hy, h⟩ := hpos
  exact ⟨-y, hKc.neg_mem hy, by rw [map_neg]; linarith⟩

/-- Along a segment `[v, v']` with `L v = 0 < L v'`, `L ≥ 0`, and the segment meets `ker L` only in
`v`. -/
private theorem segment_apply_facts {v v' : Y} (hv0 : L v = 0) (hv' : 0 < L v') :
    (∀ y ∈ segment ℝ v v', 0 ≤ L y) ∧ segment ℝ v v' ∩ {y | L y = 0} = {v} := by
  have key : ∀ y ∈ segment ℝ v v', ∃ b : ℝ, 0 ≤ b ∧ L y = b * L v' ∧ (b = 0 → y = v) := by
    rintro y ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨b, hb, ?_, fun hb0 ↦ ?_⟩
    · rw [map_add, map_smul, map_smul, hv0, smul_eq_mul, smul_eq_mul]
      ring
    · have : a = 1 := by linarith
      rw [hb0, this]
      simp
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · obtain ⟨b, hb, hLy, -⟩ := key y hy
    rw [hLy]
    exact mul_nonneg hb hv'.le
  · ext y
    constructor
    · rintro ⟨hy, hy0⟩
      obtain ⟨b, hb, hLy, hb0⟩ := key y hy
      have hy0' : L y = 0 := hy0
      rw [hLy] at hy0'
      have : b = 0 := by
        rcases mul_eq_zero.1 hy0' with h | h
        · exact h
        · exact absurd h hv'.ne'
      exact hb0 this
    · intro hy
      rw [mem_singleton_iff.1 hy]
      exact ⟨left_mem_segment ℝ v v', hv0⟩

variable (hX : PolytopeSet 𝐗) (ht : t = 1) (hKe : Prod.fst '' 𝐗 = K) (hKc : CentralAt 0 K)
  (hpos : ∃ y ∈ K, 0 < L y)
  (heq : faceCount 𝐗 = faceCount K + 6 * faceCount (K ∩ {y | L y = 0}))

include hX ht hKe hKc hpos heq

/-- Every face of `K` off the outer levels meets `ker L`
(`PolytopeSet.kernel_tight_of_faceCount_eq`). -/
private theorem meets_ker_of_off (A : Face K) (h1 : ¬ ∀ y ∈ (A : Set Y), L y = 1 + t)
    (h2 : ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t)) : ∃ y ∈ (A : Set Y), L y = 0 := by
  have hK := polytopeSet_of_image_fst hX hKe
  obtain ⟨cp, cm, hcp, hcm, -⟩ :=
    hK.exists_kernel_cofaces L hpos (exists_apply_neg_of_centralAt hKc hpos)
  subst hKe
  exact (hX.kernel_tight_of_faceCount_eq ht cp cm hcp hcm heq).2.2.2.2 A ⟨h1, h2⟩

/-- Two faces of `K` that meet `ker L` in the same nonempty set `B`, with `L ≥ 0` on them and not
contained in `ker L`, are equal (both are `B⁺`,
`PolytopeSet.eq_kernel_coface_pos_of_faceCount_eq`). -/
private theorem eq_of_pos_faces (B : Face K) (hBne : (B : Set Y).Nonempty)
    (hB0 : ∀ y ∈ (B : Set Y), L y = 0) (G G' : Face K)
    (hG : (G : Set Y) ∩ {y | L y = 0} = B) (hG1 : ∀ y ∈ (G : Set Y), 0 ≤ L y)
    (hG2 : ¬ ∀ y ∈ (G : Set Y), L y = 0)
    (hG' : (G' : Set Y) ∩ {y | L y = 0} = B) (hG1' : ∀ y ∈ (G' : Set Y), 0 ≤ L y)
    (hG2' : ¬ ∀ y ∈ (G' : Set Y), L y = 0) : G = G' := by
  have hK := polytopeSet_of_image_fst hX hKe
  obtain ⟨cp, cm, hcp, hcm, -⟩ :=
    hK.exists_kernel_cofaces L hpos (exists_apply_neg_of_centralAt hKc hpos)
  subst hKe
  have e1 := hX.eq_kernel_coface_pos_of_faceCount_eq ht cp cm hcp hcm heq ⟨B, hBne, hB0⟩ G hG hG1
    hG2
  have e2 := hX.eq_kernel_coface_pos_of_faceCount_eq ht cp cm hcp hcm heq ⟨B, hBne, hB0⟩ G' hG'
    hG1' hG2'
  rw [e1, e2]

/-- **`lem:hyp-heights` (a).** A vertex of `K` has `L ∈ {-(1 + t), 0, 1 + t}`. -/
private theorem apply_cases_of_mem_extremePoints {v : Y} (hv : v ∈ extremePoints ℝ K) :
    L v = -(1 + t) ∨ L v = 0 ∨ L v = 1 + t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy, hy0⟩ := meets_ker_of_off hX ht hKe hKc hpos heq (Face.ofExtremePoint hv)
    (fun h ↦ hcon.2.2 (h v (mem_singleton v))) (fun h ↦ hcon.1 (h v (mem_singleton v)))
  have hyv : y = v := hy
  rw [hyv] at hy0
  exact hcon.2.1 hy0

/-- The maximum of `L` over `K` is attained at a vertex, and equals `1 + t`. -/
private theorem exists_top_vertex :
    ∃ u ∈ extremePoints ℝ K, L u = 1 + t ∧ ∀ y ∈ K, L y ≤ 1 + t := by
  have hK := polytopeSet_of_image_fst hX hKe
  obtain ⟨y0, hy0, hy0pos⟩ := hpos
  obtain ⟨u, hu, humax⟩ := exists_extremePoint_max_apply hK ⟨y0, hy0⟩ L
  have hu0 : 0 < L u := lt_of_lt_of_le hy0pos (humax y0 hy0)
  have hht : L u = 1 + t := by
    rcases apply_cases_of_mem_extremePoints hX ht hKe hKc ⟨y0, hy0, hy0pos⟩ heq hu with h | h | h
    · linarith
    · linarith
    · exact h
  exact ⟨u, hu, hht, fun y hy ↦ hht ▸ humax y hy⟩

/-- **`lem:hyp-heights` (b).** The top `T = K ∩ {L = 1 + t}` is a nonempty face of `K` with
`vert T = vert K ∩ {L = 1 + t}`, and `K ∩ {L = -(1 + t)} = -T`. -/
private theorem top_spec :
    IsFaceOf (K ∩ {y | L y = 1 + t}) K ∧ (K ∩ {y | L y = 1 + t}).Nonempty ∧
      extremePoints ℝ (K ∩ {y | L y = 1 + t}) = extremePoints ℝ K ∩ {y | L y = 1 + t} ∧
      K ∩ {y | L y = -(1 + t)} = -(K ∩ {y | L y = 1 + t}) := by
  have hK := polytopeSet_of_image_fst hX hKe
  obtain ⟨u, hu, hLu, hmax⟩ := exists_top_vertex hX ht hKe hKc hpos heq
  have hT : K ∩ {y | L y = 1 + t} = {x ∈ K | ∀ y ∈ K, L y ≤ L x} := by
    ext x
    constructor
    · rintro ⟨hx, hLx⟩
      have hLx' : L x = 1 + t := hLx
      exact ⟨hx, fun y hy ↦ by rw [hLx']; exact hmax y hy⟩
    · rintro ⟨hx, hx'⟩
      have := hx' u (extremePoints_subset hu)
      rw [hLu] at this
      exact ⟨hx, le_antisymm (hmax x hx) this⟩
  have hF : IsFaceOf (K ∩ {y | L y = 1 + t}) K := by
    rw [hT]
    exact isFaceOf_argmax hK.convex L
  refine ⟨hF, ⟨u, extremePoints_subset hu, hLu⟩, ?_, ?_⟩
  · rw [hF.extremePoints_eq]
    ext x
    constructor
    · rintro ⟨⟨-, hx⟩, hxe⟩
      exact ⟨hxe, hx⟩
    · rintro ⟨hxe, hx⟩
      exact ⟨⟨extremePoints_subset hxe, hx⟩, hxe⟩
  · ext y
    constructor
    · rintro ⟨hy, hLy⟩
      have hLy' : L y = -(1 + t) := hLy
      refine ⟨hKc.neg_mem hy, ?_⟩
      show L (-y) = 1 + t
      rw [map_neg, hLy']
      ring
    · rintro ⟨hy, hLy⟩
      have hLy' : L (-y) = 1 + t := hLy
      rw [map_neg] at hLy'
      refine ⟨by simpa using hKc.neg_mem hy, ?_⟩
      show L y = -(1 + t)
      linarith

/-- **`lem:hyp-heights` (c), upper neighbour.** A vertex `v` of `K` in `ker L` has exactly one
neighbour `v'` in `K` with `L v' > 0`, and every such neighbour has `L v' = 1 + t` and is a vertex of
the top. -/
private theorem upper_neighbour {v : Y} (hv : v ∈ extremePoints ℝ K) (hv0 : L v = 0) :
    (∃! v', IsEdge K v v' ∧ 0 < L v') ∧
      ∀ v', IsEdge K v v' → 0 < L v' →
        L v' = 1 + t ∧ v' ∈ extremePoints ℝ (K ∩ {y | L y = 1 + t}) := by
  have hK := polytopeSet_of_image_fst hX hKe
  have htop := top_spec hX ht hKe hKc hpos heq
  have hall : ∀ v', IsEdge K v v' → 0 < L v' →
      L v' = 1 + t ∧ v' ∈ extremePoints ℝ (K ∩ {y | L y = 1 + t}) := by
    intro v' he hv'
    have hv'e := he.mem_extremePoints_right
    have hL : L v' = 1 + t := by
      rcases apply_cases_of_mem_extremePoints hX ht hKe hKc hpos heq hv'e with h | h | h
      · linarith
      · linarith
      · exact h
    exact ⟨hL, by rw [htop.2.2.1]; exact ⟨hv'e, hL⟩⟩
  have huniq : ∀ v' v'', (IsEdge K v v' ∧ 0 < L v') → (IsEdge K v v'' ∧ 0 < L v'') → v' = v'' := by
    rintro v' v'' ⟨he', hp'⟩ ⟨he'', hp''⟩
    obtain ⟨-, hf'⟩ := isEdge_iff_isFaceOf_segment.1 he'
    obtain ⟨-, hf''⟩ := isEdge_iff_isFaceOf_segment.1 he''
    obtain ⟨s1, s2⟩ := segment_apply_facts hv0 hp'
    obtain ⟨t1, t2⟩ := segment_apply_facts hv0 hp''
    have hG := eq_of_pos_faces hX ht hKe hKc hpos heq (Face.ofExtremePoint hv) ⟨v, mem_singleton v⟩
      (fun y hy ↦ by rw [mem_singleton_iff.1 hy]; exact hv0) ⟨_, hf'⟩ ⟨_, hf''⟩ s2 s1
      (fun h ↦ hp'.ne' (h v' (right_mem_segment ℝ v v'))) t2 t1
      (fun h ↦ hp''.ne' (h v'' (right_mem_segment ℝ v v'')))
    have hseg : segment ℝ v v' = segment ℝ v v'' := congrArg (fun G : Face K ↦ (G : Set Y)) hG
    have hmem : v' ∈ extremePoints ℝ (segment ℝ v v'') := by
      rw [← hseg, extremePoints_segment]
      exact mem_insert_of_mem _ (mem_singleton v')
    rw [extremePoints_segment, mem_insert_iff, mem_singleton_iff] at hmem
    rcases hmem with h | h
    · rw [h, hv0] at hp'
      exact absurd hp' (lt_irrefl 0)
    · exact h
  refine ⟨?_, hall⟩
  obtain ⟨u, hu, hLu, -⟩ := exists_top_vertex hX ht hKe hKc hpos heq
  obtain ⟨w, hw, hlt⟩ := PolytopeSet.exists_isEdge_lt hK hv L hu (by rw [hv0, hLu]; linarith)
  rw [hv0] at hlt
  exact ⟨w, ⟨hw, hlt⟩, fun w' hw' ↦ huniq w' w hw' ⟨hw, hlt⟩⟩

/-- **`lem:hyp-heights` (c), lower neighbour.** A vertex `v` of `K` in `ker L` has exactly one
neighbour `v'` in `K` with `L v' < 0`, and every such neighbour has `L v' = -(1 + t)` and `[-v, -v']`
is an edge of `K`. -/
private theorem lower_neighbour {v : Y} (hv : v ∈ extremePoints ℝ K) (hv0 : L v = 0) :
    (∃! v', IsEdge K v v' ∧ L v' < 0) ∧
      ∀ v', IsEdge K v v' → L v' < 0 → L v' = -(1 + t) ∧ IsEdge K (-v) (-v') := by
  have hedge : ∀ {x y : Y}, IsEdge K x y → IsEdge K (-x) (-y) := fun h ↦ by
    have := isEdge_neg_iff.2 h
    rwa [hKc.neg_eq] at this
  have hnv : -v ∈ extremePoints ℝ K := by
    rw [← hKc.neg_extremePoints, mem_neg, neg_neg]
    exact hv
  have hnv0 : L (-v) = 0 := by rw [map_neg, hv0, neg_zero]
  obtain ⟨⟨u, ⟨hu, hu0⟩, huniq⟩, hall⟩ := upper_neighbour hX ht hKe hKc hpos heq hnv hnv0
  refine ⟨⟨-u, ⟨?_, ?_⟩, fun w ⟨hw, hw0⟩ ↦ ?_⟩, fun v' hv' hv'0 ↦ ?_⟩
  · have := hedge hu
    rwa [neg_neg] at this
  · rw [map_neg]
    linarith
  · have := huniq (-w) ⟨hedge hw, by rw [map_neg]; linarith⟩
    rw [← this, neg_neg]
  · have := (hall (-v') (hedge hv') (by rw [map_neg]; linarith)).1
    rw [map_neg] at this
    exact ⟨by linarith, hedge hv'⟩

omit hX ht hKe hKc hpos heq

end Generic

namespace CentralAt

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {H : Submodule ℝ E}

/-- The generic hypotheses of this file hold in the polar-fibre setting with `s(P) = 243`:
`t = 1`, `X` is a polytope with `π X = K`, `K` is centred at `0`, `L > 0` somewhere on `K`, and
`s(X) = s(K) + 6 s(K ∩ ker L)`. -/
private theorem polarFibre_heights_setup (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) :
    t = 1 ∧
      PolytopeSet {w : Module.Dual ℝ H × ℝ |
        w.1 ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
          |w.2| ≤ 1 ∧ |Module.Dual.eval ℝ H a w.1 + t * w.2| ≤ 1} ∧
      Prod.fst '' {w : Module.Dual ℝ H × ℝ |
        w.1 ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
          |w.2| ≤ 1 ∧ |Module.Dual.eval ℝ H a w.1 + t * w.2| ≤ 1} =
        polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
          {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∧
      CentralAt 0 (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
          {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) ∧
      (∃ y ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
          {h : Module.Dual ℝ H | |h a| ≤ 1 + t}, 0 < Module.Dual.eval ℝ H a y) ∧
      faceCount {w : Module.Dual ℝ H × ℝ |
          w.1 ∈ polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∧
            |w.2| ≤ 1 ∧ |Module.Dual.eval ℝ H a w.1 + t * w.2| ≤ 1} =
        faceCount (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
            {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) +
          6 * faceCount (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
            {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩ {y | Module.Dual.eval ℝ H a y = 0}) := by
  have heq1 := polarFibre_eq_one_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1
    ha ha0 h243
  have hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4 := by
    rw [hMeq]
    exact ncard_insert_four_le _ _ _ _
  have hpP : p ∈ extremePoints ℝ P := by
    have : p ∈ extremePoints ℝ P \ (H : Set E) := by rw [hMeq]; simp
    exact this.1
  have hp'P : p' ∈ extremePoints ℝ P := by
    have : p' ∈ extremePoints ℝ P \ (H : Set E) := by rw [hMeq]; simp
    exact this.1
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_prod_of_ker_eq hker hp
  have hPhi := hc.image_eq_polarFibreModel hP hfull h5 hH hker hp hp' hMeq ha hΦ
  have hXpoly := polytopeSet_polarFibre hP hfull hc h5 hker hp hΦ hPhi
  have hKimg := image_fst_polarFibre (Qo := polar (((↑) : H → E) ⁻¹'
    convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)))) (L := Module.Dual.eval ℝ H a) ht0
  obtain ⟨-, hKc, -, -⟩ :=
    polarFibre_inter_abs_le_spec hP hfull hc h5 hH hM hspan a (c := 1 + t) (by linarith)
  obtain ⟨h₁, hh₁, hh₁a, hlt₁⟩ :=
    exists_mem_polar_one_sub_lt_apply hP hfull hc h5 hH hM hspan hker hpP hp'P hp hp' ht0 ht1 ha
      ha0
  have hcount := polarFibre_faceCount_eq_ker_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp
    hp' ht0 ht1 ha ha0 h243 heq1
  refine ⟨heq1, hXpoly.1, hKimg, hKc, ⟨h₁, ⟨hh₁, hh₁a⟩, ?_⟩, ?_⟩
  · show 0 < h₁ a
    linarith
  · rw [hKimg] at hcount
    exact hcount

/-- **Lemma `lem:hyp-heights` (a), heights of the vertices of `K`.** Under the polar-fibre data with
`s(P) = 243`, every vertex `v` of `K = QH° ∩ {|h a| ≤ 1 + t}` has `v a ∈ {-(1 + t), 0, 1 + t}`
(`t = 1` is proved inside, `CentralAt.polarFibre_eq_one_of_faceCount_eq`). -/
theorem polarFibreVertex_apply_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) {v : Module.Dual ℝ H}
    (hv : v ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t})) :
    v a = -(1 + t) ∨ v a = 0 ∨ v a = 1 + t := by
  obtain ⟨ht, hX, hKe, hKc, hpos, heq⟩ := polarFibre_heights_setup hP hfull hc h5 hH hspan hker hMeq
    hp hp' ht0 ht1 ha ha0 h243
  exact apply_cases_of_mem_extremePoints (L := Module.Dual.eval ℝ H a) hX ht hKe hKc hpos heq hv

/-- **Lemma `lem:hyp-heights` (a), the vertices of `S`.** Under the polar-fibre data with
`s(P) = 243`, the vertices of `S = QH° ∩ {|h a| ≤ 1 - t}` are the vertices of
`K = QH° ∩ {|h a| ≤ 1 + t}` in `ker L`. (`t = 1` is proved inside.) -/
theorem extremePoints_polarFibreSection_eq_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) :
    extremePoints ℝ (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 - t}) =
      extremePoints ℝ (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) ∩ {h : Module.Dual ℝ H | h a = 0} := by
  obtain ⟨ht, -⟩ := polarFibre_heights_setup hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha
    ha0 h243
  set QH := ((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) with hQH
  have hSK : polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t} ⊆
      polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} := fun h hh ↦ ⟨hh.1, by
    have := hh.2
    simp only [mem_ofPred_eq] at this ⊢
    linarith⟩
  ext v
  constructor
  · intro hv
    obtain ⟨-, -, hvK⟩ := sectionVertex_spec_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp
      hp' ht0 ht1 ha ha0 h243 hv
    refine ⟨hvK, ?_⟩
    have h1 : |v a| ≤ 1 - t := hv.1.2
    have h2 : |v a| ≤ 0 := by linarith
    exact abs_nonpos_iff.1 h2
  · rintro ⟨hvK, hv0⟩
    have hv0' : v a = 0 := hv0
    have hvS : v ∈ polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t} :=
      ⟨hvK.1.1, by
        show |v a| ≤ 1 - t
        rw [hv0', abs_zero]
        linarith⟩
    exact inter_extremePoints_subset_extremePoints_of_subset hSK ⟨hvS, hvK⟩

/-- **Lemma `lem:hyp-heights` (b), the top.** Under the polar-fibre data with `s(P) = 243`, the top
`T = K ∩ {h a = 1 + t}` of `K = QH° ∩ {|h a| ≤ 1 + t}` is a nonempty face of `K`, its vertices are
the vertices of `K` in `{h a = 1 + t}`, and `K ∩ {h a = -(1 + t)} = -T`. (`t = 1` is proved
inside.) -/
theorem polarFibreTop_spec_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) :
    IsFaceOf (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩ {h : Module.Dual ℝ H | h a = 1 + t})
      (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) ∧
    (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩ {h : Module.Dual ℝ H | h a = 1 + t}).Nonempty ∧
    extremePoints ℝ (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩ {h : Module.Dual ℝ H | h a = 1 + t}) =
      extremePoints ℝ (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) ∩ {h : Module.Dual ℝ H | h a = 1 + t} ∧
    polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩ {h : Module.Dual ℝ H | h a = -(1 + t)} =
      -(polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩ {h : Module.Dual ℝ H | h a = 1 + t}) := by
  obtain ⟨ht, hX, hKe, hKc, hpos, heq⟩ := polarFibre_heights_setup hP hfull hc h5 hH hspan hker hMeq
    hp hp' ht0 ht1 ha ha0 h243
  exact top_spec (L := Module.Dual.eval ℝ H a) hX ht hKe hKc hpos heq

/-- **Lemma `lem:hyp-heights` (c), the upper neighbour.** Under the polar-fibre data with
`s(P) = 243`, every vertex `v` of `S = QH° ∩ {|h a| ≤ 1 - t}` has exactly one neighbour `v'` in
`K = QH° ∩ {|h a| ≤ 1 + t}` with `v' a > 0`; every such neighbour has `v' a = 1 + t` and is a
vertex of the top `T = K ∩ {h a = 1 + t}`. (The equality `[v, v^↑] = {v}⁺` of the blueprint is the
uniqueness step of the proof, `PolytopeSet.eq_kernel_coface_pos_of_faceCount_eq`.) -/
theorem existsUnique_upperNeighbour_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) {v : Module.Dual ℝ H}
    (hv : v ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t})) :
    (∃! v', IsEdge (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) v v' ∧ 0 < v' a) ∧
      ∀ v', IsEdge (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) v v' → 0 < v' a →
        v' a = 1 + t ∧ v' ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
          convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
          {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩ {h : Module.Dual ℝ H | h a = 1 + t}) := by
  obtain ⟨ht, hX, hKe, hKc, hpos, heq⟩ := polarFibre_heights_setup hP hfull hc h5 hH hspan hker hMeq
    hp hp' ht0 ht1 ha ha0 h243
  have hv' := (extremePoints_polarFibreSection_eq_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq
    hp hp' ht0 ht1 ha ha0 h243).subset hv
  exact upper_neighbour (L := Module.Dual.eval ℝ H a) hX ht hKe hKc hpos heq hv'.1 hv'.2

/-- **Lemma `lem:hyp-heights` (c), the lower neighbour.** Under the polar-fibre data with
`s(P) = 243`, every vertex `v` of `S = QH° ∩ {|h a| ≤ 1 - t}` has exactly one neighbour `v'` in
`K = QH° ∩ {|h a| ≤ 1 + t}` with `v' a < 0`; every such neighbour has `v' a = -(1 + t)` and
`[-v, -v']` is an edge of `K` (so `v' = -(-v)^↑`). -/
theorem lowerNeighbour_spec_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) {v : Module.Dual ℝ H}
    (hv : v ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t})) :
    (∃! v', IsEdge (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) v v' ∧ v' a < 0) ∧
      ∀ v', IsEdge (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) v v' → v' a < 0 →
        v' a = -(1 + t) ∧ IsEdge (polar (((↑) : H → E) ⁻¹'
          convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
          {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) (-v) (-v') := by
  obtain ⟨ht, hX, hKe, hKc, hpos, heq⟩ := polarFibre_heights_setup hP hfull hc h5 hH hspan hker hMeq
    hp hp' ht0 ht1 ha ha0 h243
  have hv' := (extremePoints_polarFibreSection_eq_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq
    hp hp' ht0 ht1 ha ha0 h243).subset hv
  exact lower_neighbour (L := Module.Dual.eval ℝ H a) hX ht hKe hKc hpos heq hv'.1 hv'.2

end CentralAt

end KalaiD5
