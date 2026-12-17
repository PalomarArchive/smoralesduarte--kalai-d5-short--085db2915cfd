module

public import KalaiD5.Geometry.RelInterior

@[expose] public section

/-!
# Sections of a polytope by half-spaces, slabs and hyperplanes

Blueprint nodes `lem:slab-section`(a) and `lem:trace-dim`(b)
(`blueprint/src/chapters/hyperplane.tex`), manuscript
`manuscript/kalai_d5_reduced.tex` L164–L179. The statements are general: no dimension, no
central symmetry, no hypothesis on which vertices lie on the cutting hyperplane.

Let `X` be a polytope in a real vector space, `g` a linear functional and `δ δ₁ δ₂ : ℝ`.
* `PolytopeSet.inter_setOf_le_eq_convexHull` (`lem:slab-section`(a)): `X ∩ {g ≤ δ}` is the convex
  hull of the vertices of `X` in `{g ≤ δ}` together with the finite set `C_δ` of points where the
  segments `[w, u]` between vertices with `g u < δ < g w` meet `{g = δ}`. For
  `x = ∑ λ_y y` with `g x ≤ δ` put `α = ∑_{g w > δ} λ_w (g w - δ)` and
  `β = ∑_{g u ≤ δ} λ_u (δ - g u)`, so that `α ≤ β`; the weights `λ_w λ_u (g w - g u) / β` on the
  pairs `(w, u)` and `λ_u (1 - α / β)` on the vertices `u` of `{g ≤ δ}` present `x` as a convex
  combination. A vertex `u` with `g u = δ` gives the crossing point `u` itself, so it stays in the
  first family and no case distinction on the vertices of the hyperplane is needed. This
  generalises `PolytopeSet.polytopeSet_inter_hyperplane_of_forall_ne`;
* `PolytopeSet.polytopeSet_inter_setOf_le`, `PolytopeSet.polytopeSet_inter_setOf_ge`,
  `PolytopeSet.polytopeSet_inter_slab`, `PolytopeSet.polytopeSet_inter_setOf_eq`: the half-spaces,
  the slab and the hyperplane sections are polytopes (possibly empty);
* `PolytopeSet.vectorSpan_inter_slab_eq` (`lem:trace-dim`(b)): if the nonempty polytope `X` has a
  point with `δ₁ < g < δ₂`, or lies in `{g = δ₁}` or in `{g = δ₂}`, then the slab section is
  nonempty and has the vector span of `X`. A point `b'` of the relative interior of `X` with
  `δ₁ < g b' < δ₂` is found on a segment from a relative interior point towards the given point;
  every direction `k` of `X` then runs a short distance inside `X` from `b'` and stays in the slab.
-/

open Set

namespace KalaiD5

namespace PolytopeSet

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {g : Module.Dual ℝ E}
  {δ δ₁ δ₂ : ℝ}

/-! ### `lem:slab-section`(a): the convex hull presentation -/

/-- The crossing points `crossPt g δ (w, u)` of the segments `[w, u]` with `{g = δ}`. -/
private noncomputable def crossPt (g : Module.Dual ℝ E) (δ : ℝ) (z : E × E) : E :=
  ((δ - g z.2) / (g z.1 - g z.2)) • z.1 + ((g z.1 - δ) / (g z.1 - g z.2)) • z.2

/-- The first half of `lem:slab-section`(a): every point of `X ∩ {g ≤ δ}` is a convex combination
of the vertices in `{g ≤ δ}` and the crossing points of segments of vertices. -/
private theorem inter_setOf_le_subset (hX : PolytopeSet X) :
    X ∩ {x | g x ≤ δ} ⊆ convexHull ℝ ((extremePoints ℝ X ∩ {x | g x ≤ δ}) ∪
      {c | ∃ w ∈ extremePoints ℝ X, ∃ u ∈ extremePoints ℝ X, g u < δ ∧ δ < g w ∧
        c = ((δ - g u) / (g w - g u)) • w + ((g w - δ) / (g w - g u)) • u}) := by
  classical
  set T : Set E := (extremePoints ℝ X ∩ {x | g x ≤ δ}) ∪
      {c | ∃ w ∈ extremePoints ℝ X, ∃ u ∈ extremePoints ℝ X, g u < δ ∧ δ < g w ∧
        c = ((δ - g u) / (g w - g u)) • w + ((g w - δ) / (g w - g u)) • u} with hT
  obtain ⟨V, hVX⟩ : ∃ V : Finset E, (V : Set E) = Set.extremePoints ℝ X :=
    ⟨_, hX.extremePoints_finite.coe_toFinset⟩
  have hVmem : ∀ y ∈ V, y ∈ Set.extremePoints ℝ X := fun y hy ↦ hVX ▸ Finset.mem_coe.2 hy
  set W := V.filter (fun y ↦ δ < g y) with hWdef
  set N := V.filter (fun y ↦ ¬δ < g y) with hNdef
  have hW : ∀ w ∈ W, δ < g w := fun w hw ↦ (Finset.mem_filter.1 hw).2
  have hN : ∀ u ∈ N, g u ≤ δ := fun u hu ↦ not_lt.1 (Finset.mem_filter.1 hu).2
  have hWV : ∀ w ∈ W, w ∈ V := fun w hw ↦ Finset.mem_of_mem_filter w hw
  have hNV : ∀ u ∈ N, u ∈ V := fun u hu ↦ Finset.mem_of_mem_filter u hu
  have hNT : ∀ u ∈ N, u ∈ T := fun u hu ↦ Or.inl ⟨hVmem u (hNV u hu), hN u hu⟩
  have hcT : ∀ z ∈ W ×ˢ N, crossPt g δ z ∈ T := by
    rintro ⟨w, u⟩ hz
    obtain ⟨hw, hu⟩ := Finset.mem_product.1 hz
    rcases (hN u hu).lt_or_eq with hlt | heq
    · exact Or.inr ⟨w, hVmem w (hWV w hw), u, hVmem u (hNV u hu), hlt, hW w hw, rfl⟩
    · have hne : g w - δ ≠ 0 := (sub_pos.2 (hW w hw)).ne'
      have : crossPt g δ (w, u) = u := by
        simp only [crossPt, heq, sub_self, zero_div, zero_smul, zero_add, div_self hne, one_smul]
      rw [this]
      exact hNT u hu
  rintro x ⟨hxX, hgx⟩
  rw [← hX.convexHull_extremePoints, ← hVX, Finset.mem_convexHull'] at hxX
  obtain ⟨l, hl0, hl1, hlx⟩ := hxX
  have hlW : ∀ w ∈ W, 0 ≤ l w := fun w hw ↦ hl0 w (hWV w hw)
  have hlN : ∀ u ∈ N, 0 ≤ l u := fun u hu ↦ hl0 u (hNV u hu)
  have hsplit : ∀ f : E → ℝ, ∑ y ∈ V, f y = ∑ y ∈ W, f y + ∑ y ∈ N, f y :=
    fun f ↦ (Finset.sum_filter_add_sum_filter_not V _ f).symm
  have hsplit' : ∀ f : E → E, ∑ y ∈ V, f y = ∑ y ∈ W, f y + ∑ y ∈ N, f y :=
    fun f ↦ (Finset.sum_filter_add_sum_filter_not V _ f).symm
  set α := ∑ w ∈ W, l w * (g w - δ) with hα
  set β := ∑ u ∈ N, l u * (δ - g u) with hβ
  have hα0 : 0 ≤ α := Finset.sum_nonneg fun w hw ↦ mul_nonneg (hlW w hw) (sub_pos.2 (hW w hw)).le
  have hβ0 : 0 ≤ β := Finset.sum_nonneg fun u hu ↦ mul_nonneg (hlN u hu) (sub_nonneg.2 (hN u hu))
  have hαβ : α ≤ β := by
    have hgp : ∑ y ∈ V, l y * g y = g x := by
      rw [← hlx, map_sum]
      simp [smul_eq_mul]
    have h0 : ∑ y ∈ V, l y * (g y - δ) = g x - δ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hl1, one_mul, hgp]
    have hneg : ∑ u ∈ N, l u * (δ - g u) = -∑ u ∈ N, l u * (g u - δ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hsplit] at h0
    have h1 : α - β = g x - δ := by rw [hα, hβ, hneg, ← h0]; ring
    have hgx' : g x ≤ δ := hgx
    linarith
  have hL : ∑ w ∈ W, l w + ∑ u ∈ N, l u = 1 := by rw [← hsplit, hl1]
  rcases hβ0.eq_or_lt with hβz | hβpos
  · -- `β = 0`: no weight above the hyperplane, `x ∈ conv N`.
    have hαz : α = 0 := le_antisymm (hβz ▸ hαβ) hα0
    have hlWz : ∀ w ∈ W, l w = 0 := fun w hw ↦
      (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
        (fun w hw ↦ mul_nonneg (hlW w hw) (sub_pos.2 (hW w hw)).le)).1 hαz w hw)).resolve_right
        (sub_pos.2 (hW w hw)).ne'
    have hLW : ∑ w ∈ W, l w = 0 := Finset.sum_eq_zero hlWz
    have hLN : ∑ u ∈ N, l u = 1 := by linarith
    have hx : x = ∑ u ∈ N, l u • u := by
      rw [← hlx, hsplit', Finset.sum_eq_zero fun w hw ↦ by rw [hlWz w hw, zero_smul], zero_add]
    rw [hx]
    exact (convex_convexHull ℝ T).sum_mem hlN hLN fun u hu ↦ subset_convexHull ℝ T (hNT u hu)
  · -- `β > 0`: the weights `l w * l u * (g w - g u) / β` on pairs, `l u * (1 - α / β)` on `N`.
    set ν : E × E → ℝ := fun z ↦ l z.1 * l z.2 * (g z.1 - g z.2) / β with hν
    set μ : E → ℝ := fun u ↦ l u * (1 - α / β) with hμ
    have hr : α / β ≤ 1 := (div_le_one hβpos).2 hαβ
    have hν0 : ∀ z ∈ W ×ˢ N, 0 ≤ ν z := by
      rintro ⟨w, u⟩ hz
      obtain ⟨hw, hu⟩ := Finset.mem_product.1 hz
      exact div_nonneg (mul_nonneg (mul_nonneg (hlW w hw) (hlN u hu))
        (by linarith [hW w hw, hN u hu])) hβpos.le
    have hμ0 : ∀ u ∈ N, 0 ≤ μ u := fun u hu ↦ mul_nonneg (hlN u hu) (by linarith)
    -- Total mass of the pair weights.
    have hνsum : ∑ z ∈ W ×ˢ N, ν z = α / β * ∑ u ∈ N, l u + ∑ w ∈ W, l w := by
      rw [Finset.sum_product]
      have hrow : ∀ w ∈ W, ∑ u ∈ N, ν (w, u) =
          l w * (g w - δ) * (∑ u ∈ N, l u) / β + l w := fun w hw ↦ by
        have : ∀ u ∈ N, ν (w, u) = (l w * (g w - δ) * l u + l w * (l u * (δ - g u))) / β := by
          intro u hu
          simp only [hν]
          congr 1
          ring
        rw [Finset.sum_congr rfl this, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← hβ, add_div, mul_div_assoc, mul_div_cancel_right₀ _ hβpos.ne']
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
        ← hα]
      ring
    have hmass : ∑ z ∈ W ×ˢ N, ν z + ∑ u ∈ N, μ u = 1 := by
      have : ∑ u ∈ N, μ u = (1 - α / β) * ∑ u ∈ N, l u := by
        rw [hμ, ← Finset.sum_mul, mul_comm]
      rw [hνsum, this]
      linarith
    -- The weighted sum of the points.
    have hpt : ∀ w ∈ W, ∀ u ∈ N, ν (w, u) • crossPt g δ (w, u) =
        (l w * (l u * (δ - g u)) / β) • w + (l u * (l w * (g w - δ)) / β) • u := by
      intro w hw u hu
      have hne : g w - g u ≠ 0 := (sub_pos.2 ((hN u hu).trans_lt (hW w hw))).ne'
      simp only [hν, crossPt, smul_add, smul_smul]
      congr 2 <;> field_simp
    have hsum : ∑ z ∈ W ×ˢ N, ν z • crossPt g δ z + ∑ u ∈ N, μ u • u = x := by
      rw [Finset.sum_product]
      have h₁ : ∑ w ∈ W, ∑ u ∈ N, (l w * (l u * (δ - g u)) / β) • w = ∑ w ∈ W, l w • w := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← Finset.sum_smul, ← Finset.sum_div, ← Finset.mul_sum, ← hβ,
          mul_div_assoc, div_self hβpos.ne', mul_one]
      have h₂ : ∑ w ∈ W, ∑ u ∈ N, (l u * (l w * (g w - δ)) / β) • u =
          ∑ u ∈ N, (α / β * l u) • u := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_smul, ← Finset.sum_div, ← Finset.mul_sum, ← hα, mul_div_assoc, mul_comm]
      calc ∑ w ∈ W, ∑ u ∈ N, ν (w, u) • crossPt g δ (w, u) + ∑ u ∈ N, μ u • u
          = ∑ w ∈ W, ∑ u ∈ N, ((l w * (l u * (δ - g u)) / β) • w +
              (l u * (l w * (g w - δ)) / β) • u) + ∑ u ∈ N, μ u • u :=
            congrArg (· + _) (Finset.sum_congr rfl fun w hw ↦
              Finset.sum_congr rfl fun u hu ↦ hpt w hw u hu)
        _ = ∑ w ∈ W, l w • w + ∑ u ∈ N, (α / β * l u) • u + ∑ u ∈ N, μ u • u := by
            simp_rw [Finset.sum_add_distrib]
            rw [h₁, h₂]
        _ = ∑ w ∈ W, l w • w + ∑ u ∈ N, l u • u := by
            rw [add_assoc, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← add_smul, hμ]
            congr 1
            ring
        _ = x := by rw [← hlx, hsplit']
    have hmem := (convex_convexHull ℝ T).sum_mem
      (t := (W ×ˢ N).disjSum N) (w := Sum.elim ν μ) (z := Sum.elim (crossPt g δ) id)
      (by
        rintro (z | u) h
        · exact hν0 z (by simpa using h)
        · exact hμ0 u (by simpa using h))
      (by simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]; exact hmass)
      (by
        rintro (z | u) h
        · exact subset_convexHull ℝ T (hcT z (by simpa using h))
        · exact subset_convexHull ℝ T (hNT u (by simpa using h)))
    simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, id] at hmem
    exact hsum ▸ hmem

/-- `lem:slab-section`(a): the section of a polytope `X` by the half-space `{g ≤ δ}` is the convex
hull of the vertices of `X` in `{g ≤ δ}` together with the points where the segments `[w, u]`
between vertices with `g u < δ < g w` meet `{g = δ}`. -/
theorem inter_setOf_le_eq_convexHull (hX : PolytopeSet X) :
    X ∩ {x | g x ≤ δ} = convexHull ℝ ((extremePoints ℝ X ∩ {x | g x ≤ δ}) ∪
      {c | ∃ w ∈ extremePoints ℝ X, ∃ u ∈ extremePoints ℝ X, g u < δ ∧ δ < g w ∧
        c = ((δ - g u) / (g w - g u)) • w + ((g w - δ) / (g w - g u)) • u}) := by
  refine Subset.antisymm (inter_setOf_le_subset hX) (convexHull_min ?_
    (hX.convex.inter (convex_halfSpace_le g.isLinear δ)))
  rintro c (⟨hv, hle⟩ | ⟨w, hw, u, hu, hlt, hgt, rfl⟩)
  · exact ⟨extremePoints_subset hv, hle⟩
  · have hne : g w - g u ≠ 0 := (sub_pos.2 (hlt.trans hgt)).ne'
    have hpos : 0 < g w - g u := sub_pos.2 (hlt.trans hgt)
    refine ⟨hX.convex (extremePoints_subset hw) (extremePoints_subset hu)
      (div_nonneg (by linarith) hpos.le) (div_nonneg (by linarith) hpos.le) ?_, ?_⟩
    · field_simp
      ring
    · show g _ ≤ δ
      simp only [map_add, map_smul, smul_eq_mul]
      refine le_of_eq ?_
      field_simp
      ring

/-- `lem:slab-section`(a): the section of a polytope by a closed half-space `{g ≤ δ}` is a
polytope (possibly empty). -/
theorem polytopeSet_inter_setOf_le (hX : PolytopeSet X) :
    PolytopeSet (X ∩ {x | g x ≤ δ}) := by
  classical
  have hV := hX.extremePoints_finite
  have hfin : ((extremePoints ℝ X ∩ {x | g x ≤ δ}) ∪
      {c | ∃ w ∈ extremePoints ℝ X, ∃ u ∈ extremePoints ℝ X, g u < δ ∧ δ < g w ∧
        c = ((δ - g u) / (g w - g u)) • w + ((g w - δ) / (g w - g u)) • u}).Finite := by
    refine (hV.subset inter_subset_left).union
      (((hV.prod hV).image (crossPt g δ)).subset ?_)
    rintro c ⟨w, hw, u, hu, -, -, rfl⟩
    exact ⟨(w, u), ⟨hw, hu⟩, rfl⟩
  exact ⟨hfin.toFinset, by rw [hfin.coe_toFinset]; exact inter_setOf_le_eq_convexHull hX⟩

/-- The section of a polytope by a closed half-space `{δ ≤ g}` is a polytope: apply
`polytopeSet_inter_setOf_le` to `-g` and `-δ`. -/
theorem polytopeSet_inter_setOf_ge (hX : PolytopeSet X) :
    PolytopeSet (X ∩ {x | δ ≤ g x}) := by
  have := polytopeSet_inter_setOf_le (g := -g) (δ := -δ) hX
  convert this using 2
  ext x
  simp [neg_le_neg_iff]

/-- `lem:slab-section`(a): the section of a polytope by a slab `{δ₁ ≤ g ≤ δ₂}` is a polytope
(possibly empty; no order hypothesis on `δ₁, δ₂`). -/
theorem polytopeSet_inter_slab (hX : PolytopeSet X) :
    PolytopeSet (X ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂}) := by
  have := polytopeSet_inter_setOf_le (g := g) (δ := δ₂)
    (polytopeSet_inter_setOf_ge (g := g) (δ := δ₁) hX)
  have e : X ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂} = X ∩ {x | δ₁ ≤ g x} ∩ {x | g x ≤ δ₂} := by
    ext x
    simp [and_assoc]
  rwa [e]

/-- `lem:slab-section`(a): the section of a polytope by a hyperplane `{g = δ}` is a polytope
(possibly empty), with no hypothesis on the vertices. -/
theorem polytopeSet_inter_setOf_eq (hX : PolytopeSet X) :
    PolytopeSet (X ∩ {x | g x = δ}) := by
  have := polytopeSet_inter_slab (g := g) (δ₁ := δ) (δ₂ := δ) hX
  convert this using 2
  ext x
  simp only [mem_ofPred_eq, le_antisymm_iff, and_comm]

/-! ### `lem:trace-dim`(b): the vector span of a slab trace -/

/-- A point `a` strictly inside `(δ₁, δ₂)` stays inside along a short enough ray `a + s d`, with
`s` at most any given positive bound. -/
private theorem exists_pos_le_add_mul_mem_Ioo {a d M : ℝ} (ha : δ₁ < a ∧ a < δ₂) (hM : 0 < M) :
    ∃ s : ℝ, 0 < s ∧ s ≤ M ∧ δ₁ < a + s * d ∧ a + s * d < δ₂ := by
  set ε := min (a - δ₁) (δ₂ - a) with hε
  have hε0 : 0 < ε := lt_min (sub_pos.2 ha.1) (sub_pos.2 ha.2)
  have hd : 0 < |d| + 1 := by positivity
  refine ⟨min M (ε / (|d| + 1)), lt_min hM (div_pos hε0 hd), min_le_left _ _, ?_⟩
  set s := min M (ε / (|d| + 1)) with hs
  have hs0 : 0 < s := lt_min hM (div_pos hε0 hd)
  have hs1 : s * (|d| + 1) ≤ ε := by
    have : s ≤ ε / (|d| + 1) := min_le_right _ _
    rwa [le_div_iff₀ hd] at this
  have h1 : |s * d| < ε := by
    rw [abs_mul, abs_of_pos hs0]
    nlinarith
  have h2 := abs_lt.1 h1
  have h3 : ε ≤ a - δ₁ := min_le_left _ _
  have h4 : ε ≤ δ₂ - a := min_le_right _ _
  constructor <;> linarith [h2.1, h2.2]

/-- `lem:trace-dim`(b): if a nonempty polytope `X` has a point with `δ₁ < g < δ₂`, or lies in
`{g = δ₁}`, or lies in `{g = δ₂}` (with `δ₁ < δ₂`), then its section by the slab `{δ₁ ≤ g ≤ δ₂}`
is nonempty and has the same vector span as `X`. -/
theorem vectorSpan_inter_slab_eq (hX : PolytopeSet X) (hne : X.Nonempty) (hδ : δ₁ < δ₂)
    (h : (∃ y ∈ X, δ₁ < g y ∧ g y < δ₂) ∨ X ⊆ {x | g x = δ₁} ∨ X ⊆ {x | g x = δ₂}) :
    (X ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂}).Nonempty ∧
      vectorSpan ℝ (X ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂}) = vectorSpan ℝ X := by
  rcases h with ⟨y, hyX, hy1, hy2⟩ | hsub | hsub
  swap
  · have : X ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂} = X := inter_eq_left.2 fun x hx ↦ by
      have := hsub hx
      simp only [mem_ofPred_eq] at this ⊢
      constructor <;> linarith
    rw [this]
    exact ⟨hne, rfl⟩
  swap
  · have : X ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂} = X := inter_eq_left.2 fun x hx ↦ by
      have := hsub hx
      simp only [mem_ofPred_eq] at this ⊢
      constructor <;> linarith
    rw [this]
    exact ⟨hne, rfl⟩
  -- A relative interior point `b` and the point `b' = (1 - s) b + s y` with `g b'` in the slab.
  obtain ⟨b, hbX, hbri⟩ := hX.exists_setOf_add_smul_sub_mem_eq hne
  obtain ⟨s, hs0, hs1, hs3, hs4⟩ := exists_pos_le_add_mul_mem_Ioo (δ₁ := δ₁) (δ₂ := δ₂)
    (a := g y) (d := g b - g y) ⟨hy1, hy2⟩ one_pos
  have hs1' : 0 ≤ 1 - s := by linarith
  have hb'ri := Convex.setOf_add_smul_sub_mem_smul_add_smul_eq hX.convex hbX hbri hyX hs1'
    (by linarith : 1 - s < 1)
  set b' : E := (1 - (1 - s)) • b + (1 - s) • y with hb'
  have hb'X : b' ∈ X := hX.convex hbX hyX (by linarith) hs1' (by ring)
  have hgb' : g b' = g y + s * (g b - g y) := by
    rw [hb', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hb'S : b' ∈ X ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂} :=
    ⟨hb'X, by rw [mem_ofPred_eq, hgb']; constructor <;> linarith⟩
  refine ⟨⟨b', hb'S⟩, le_antisymm (vectorSpan_mono ℝ inter_subset_left) fun k hk ↦ ?_⟩
  obtain ⟨τ, hτ, hτX⟩ := (hX.setOf_add_smul_sub_mem_eq_iff_core hb'X).1 hb'ri k hk
  obtain ⟨t, ht0, htτ, ht1, ht2⟩ := exists_pos_le_add_mul_mem_Ioo (δ₁ := δ₁) (δ₂ := δ₂)
    (a := g b') (d := g k) (by rw [hgb']; constructor <;> linarith) hτ
  have htX : b' + t • k ∈ X := by
    have := hX.convex.add_smul_mem hb'X (y := τ • k) hτX (t := t / τ)
      ⟨div_nonneg ht0.le hτ.le, (div_le_one hτ).2 htτ⟩
    rwa [smul_smul, div_mul_cancel₀ _ hτ.ne'] at this
  have htS : b' + t • k ∈ X ∩ {x | δ₁ ≤ g x ∧ g x ≤ δ₂} :=
    ⟨htX, by rw [mem_ofPred_eq, map_add, map_smul, smul_eq_mul]; constructor <;> linarith⟩
  have hdiff := vsub_mem_vectorSpan ℝ htS hb'S
  rw [vsub_eq_sub, add_sub_cancel_left] at hdiff
  have := Submodule.smul_mem _ t⁻¹ hdiff
  rwa [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul] at this

end PolytopeSet

end KalaiD5
