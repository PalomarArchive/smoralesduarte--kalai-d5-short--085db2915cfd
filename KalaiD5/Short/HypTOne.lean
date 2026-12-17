module

public import KalaiD5.Short.HypTightSlab
public import KalaiD5.Short.HypOriginalVertices

@[expose] public section

/-!
# `t = 1` at equality in case (iii) of the hyperplane reduction

Blueprint node `lem:hyp-t-one` (chapter `hyperplane.tex`); manuscript
`kalai_d5_reduced.tex` L179–L180 ("`t = 1`").

Setting: the polar-fibre data of `CentralAt.polarFibre_hannerIn_of_faceCount_eq` (`E` an arbitrary real
vector space with `finrank ℝ E = 5`, `P` a full-dimensional centred polytope, `H` a coatom spanned by
the vertices of `P` in it, `vert P \ H = {±p, ±p'}`, `ζ p = 1`, `ζ p' = t ∈ (0, 1]`, `a = p' - t • p`).

Main result: `CentralAt.polarFibre_eq_one_of_faceCount_eq`: if `s(P) = 243` then `t = 1`.

Proof, for `t < 1` and `c = 1 - t`, with `K = QH° ∩ {|h a| ≤ 1 + t}`, `S = QH° ∩ {|h a| ≤ 1 - t}`
written inline: some `h₁ ∈ K` has `h₁ a > c` (`CentralAt.exists_mem_polar_one_sub_lt_apply`), so
`max_S (· a) = c`, attained at a vertex `w` of `S`, which is a vertex of `K`
(`CentralAt.sectionVertex_spec_of_faceCount_eq`). An edge `[w, w']` of `K` with `w' a > c`
(`PolytopeSet.exists_isEdge_lt`) is a face of `K` off the outer levels that does not meet the closed
slab `{|L| ≤ c}`, contradicting `PolytopeSet.meets_slab_of_off_of_faceCount_eq` (whose count
hypothesis is `CentralAt.polarFibre_faceCount_eq_slab_of_faceCount_eq`).
-/

open Set Module

namespace KalaiD5

/-- A linear functional attains its maximum over a nonempty polytope at a vertex. -/
private theorem exists_extremePoint_max {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hne : X.Nonempty) (ψ : Module.Dual ℝ E) :
    ∃ v ∈ extremePoints ℝ X, ∀ y ∈ X, ψ y ≤ ψ v := by
  obtain ⟨x, hx⟩ := hX.argmax_nonempty hne ψ
  have hx' : x ∈ convexHull ℝ {v ∈ extremePoints ℝ X | ∀ y ∈ X, ψ y ≤ ψ v} := by
    rw [← hX.argmax_eq_convexHull ψ]
    exact hx
  obtain ⟨v, hv⟩ := (convexHull_nonempty_iff).1 ⟨x, hx'⟩
  exact ⟨v, hv.1, hv.2⟩

namespace CentralAt

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {H : Submodule ℝ E}

/-- **Lemma `lem:hyp-t-one`.** Under the polar-fibre data with `s(P) = 243`, `t = 1`. -/
theorem polarFibre_eq_one_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) : t = 1 := by
  by_contra hne
  have hlt : t < 1 := lt_of_le_of_ne ht1 hne
  have hc0 : 0 < 1 - t := sub_pos.2 hlt
  set QH := ((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) with hQH
  have hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4 := by
    rw [hMeq]
    exact ncard_insert_four_le _ _ _ _
  have hpP : p ∈ extremePoints ℝ P := by
    have : p ∈ extremePoints ℝ P \ (H : Set E) := by rw [hMeq]; simp
    exact this.1
  have hp'P : p' ∈ extremePoints ℝ P := by
    have : p' ∈ extremePoints ℝ P \ (H : Set E) := by rw [hMeq]; simp
    exact this.1
  -- (1) a point of `K` with `L > c`, scaled into `S`
  obtain ⟨h₁, hh₁, hh₁a, hlt₁⟩ :=
    exists_mem_polar_one_sub_lt_apply hP hfull hc h5 hH hM hspan hker hpP hp'P hp hp' ht0 ht1 ha
      ha0
  have hpos : 0 < h₁ a := by linarith
  obtain ⟨hSP, -, -, -⟩ :=
    polarFibre_inter_abs_le_spec hP hfull hc h5 hH hM hspan a (c := 1 - t) hc0
  obtain ⟨hKP, -, -, -⟩ :=
    polarFibre_inter_abs_le_spec hP hfull hc h5 hH hM hspan a (c := 1 + t) (by linarith)
  set S := polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t} with hS
  set K := polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} with hK
  set L : Module.Dual ℝ (Module.Dual ℝ H) := Module.Dual.eval ℝ H a with hL
  have hLa : ∀ h : Module.Dual ℝ H, L h = h a := fun h ↦ rfl
  have h₂ : ((1 - t) / h₁ a) • h₁ ∈ S := by
    have hθ0 : 0 < (1 - t) / h₁ a := div_pos hc0 hpos
    have hθ1 : (1 - t) / h₁ a ≤ 1 := (div_le_one hpos).2 hlt₁.le
    refine ⟨?_, ?_⟩
    · have := (convex_polar QH).add_smul_sub_mem (zero_mem_polar QH) hh₁ ⟨hθ0.le, hθ1⟩
      simpa using this
    · show |(((1 - t) / h₁ a) • h₁) a| ≤ 1 - t
      rw [LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hpos.ne', abs_of_pos hc0]
  have h₂a : L (((1 - t) / h₁ a) • h₁) = 1 - t := by
    rw [hLa, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hpos.ne']
  -- (2) a vertex `w` of `S` with `w a = c`
  obtain ⟨w, hwS, hwmax⟩ := exists_extremePoint_max hSP ⟨_, h₂⟩ L
  have hwa : L w = 1 - t := by
    refine le_antisymm ?_ (h₂a ▸ hwmax _ h₂)
    exact (abs_le.1 hwS.1.2).2
  -- (3) `w` is a vertex of `K`
  obtain ⟨-, -, hwK⟩ := sectionVertex_spec_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp
    hp' ht0 ht1 ha ha0 h243 hwS
  -- (4) an edge `[w, w']` of `K` going up
  have h₁K : h₁ ∈ K := ⟨hh₁, hh₁a⟩
  obtain ⟨u, huK, humax⟩ := exists_extremePoint_max hKP ⟨_, h₁K⟩ L
  have hwu : L w < L u := by
    have := humax _ h₁K
    rw [hLa] at this hwa
    rw [hLa, hwa]
    linarith
  obtain ⟨w', hedge, hw'⟩ := PolytopeSet.exists_isEdge_lt hKP hwK L huK hwu
  obtain ⟨hww', hface⟩ := isEdge_iff_isFaceOf_segment.1 hedge
  -- (5) contradiction with the slab count
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_prod_of_ker_eq hker hp
  have hPhi := hc.image_eq_polarFibreModel hP hfull h5 hH hker hp hp' hMeq ha hΦ
  have hXpoly := polytopeSet_polarFibre hP hfull hc h5 hker hp hΦ hPhi
  have hcount := polarFibre_faceCount_eq_slab_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp
    hp' ht0 ht1 ha ha0 h243 hlt
  have hKimg : Prod.fst '' {w : Module.Dual ℝ H × ℝ | w.1 ∈ polar QH ∧ |w.2| ≤ 1 ∧
      |L w.1 + t * w.2| ≤ 1} = K := image_fst_polarFibre ht0
  have hface' : IsFaceOf (segment ℝ w w') (Prod.fst '' {w : Module.Dual ℝ H × ℝ |
      w.1 ∈ polar QH ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) := by
    rw [hKimg]; exact hface
  have hseg : ∀ y ∈ segment ℝ w w', 1 - t ≤ L y := by
    intro y hy
    have hsub : segment ℝ w w' ⊆ {y | 1 - t ≤ L y} :=
      (convex_halfSpace_ge L.isLinear (1 - t)).segment_subset (by simp [hwa]) (by
        simp only [mem_ofPred_eq]; linarith)
    exact hsub hy
  have hA : (¬ ∀ y ∈ ((⟨_, hface'⟩ : Face _) : Set (Module.Dual ℝ H)), L y = 1 + t) ∧
      ¬ ∀ y ∈ ((⟨_, hface'⟩ : Face _) : Set (Module.Dual ℝ H)), L y = -(1 + t) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := h w (left_mem_segment ℝ w w')
      linarith
    · have := h w (left_mem_segment ℝ w w')
      linarith
  have hmeets := PolytopeSet.meets_slab_of_off_of_faceCount_eq (Qo := polar QH) (L := L)
    hXpoly.1 ht0 hlt hcount ⟨_, hface'⟩ hA
  rcases hmeets with ⟨y, hy, h1, h2⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · linarith [hseg y hy]
  · have := h w (left_mem_segment ℝ w w')
    linarith
  · have := h w' (right_mem_segment ℝ w w')
    linarith

end CentralAt

end KalaiD5
