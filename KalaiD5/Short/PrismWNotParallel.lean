module

public import KalaiD5.Short.Hyperplane
public import KalaiD5.Short.PrismForms

@[expose] public section

/-!
# The kernel line `W` of a tetrahedral-prism facet is not parallel to the facet

Blueprint node `lem:prism-w-not-parallel`; manuscript `kalai_d5_reduced.tex` L237–L238.

Setting (T) is that of `KalaiD5/Short/PrismForms.lean` (`lem:prism-forms`): `E` is a real vector
space with `finrank ℝ E = 5`, `P ⊆ E` is a full-dimensional polytope centred at `0`, not Hanner,
with `s(P) ≤ 243` and eighteen vertices, `F` is a facet whose face lattice is that of `Δ₃ × Δ₁`,
given by the bijections `ρ`, `ω`. Put `a_j = ω (j, 0)`, `b_j = ω (j, 1)`, and let `φ_j` be forms as
in `CentralAt.exists_ridgeForm_of_typeA_facet`; `W = ker (φ_1, …, φ_4)`.

* `CentralAt.not_ker_pi_le_ker_of_typeA_facet`: `W` is not contained in `ker ψ` for any functional
  `ψ` equal to `1` on `F` (that is, `W` is not parallel to `aff F`);
* `CentralAt.sub_notMem_ker_pi_of_typeA_facet`: `b_j - a_j ∉ W` for every `j`.

Proof of the first: if `W ≤ ker ψ`, then `ψ(w_j) = 0` for the spanning vectors
`w_j = φ_j(b_j) a_j - φ_j(a_j) b_j` of `W` forces `φ_j(a_j) = φ_j(b_j)`, so `W = ℝ (b_j - a_j)` for
every `j`. Then the quotient `π : E → E/W` identifies `a_j` with `b_j`, and every vertex of `π(P)`
is the image of a vertex of `P` (`LinearMap.image_convexHull`, `extremePoints_convexHull_subset`).
A vertex `π(ε a_j)` has the two points `ε a_j`, `ε b_j` in its fibre, so only `π(±c)` can have a
singleton fibre, contradicting `CentralAt.four_le_ncard_singletonVertices_of_not_hanner`.
No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

section Setting

variable [FiniteDimensional ℝ E] (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
  (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243)
  (hv : (extremePoints ℝ P).ncard = 18) {F : Face P} (hF : F.rank = 5)
  {ρ : Fin 4 ⊕ Fin 2 ≃ {G : Face (F : Set E) // G.rank = 3 + 1}}
  {ω : Fin 4 × Fin 2 ≃ extremePoints ℝ (F : Set E)}
  (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
    k = Sum.inl i ∨ k = Sum.inr j)
  {φ : Fin 4 → Module.Dual ℝ E}
  (hφ : ∀ j, (∀ i, i ≠ j → ∀ s, φ j (ω (i, s)) = 0) ∧ 0 < φ j (ω (j, 0)) ∧
    0 < φ j (ω (j, 1)))

include hP hfull hc h5 hnH h243 hv hF hρω hφ

/-- If `b_j - a_j` lies in `W`, then `W = ℝ (b_j - a_j)`: `W` is a line and `b_j ≠ a_j`. -/
private theorem ker_pi_eq_span_sub_of_mem (j : Fin 4)
    (hmem : (ω (j, 1) : E) - (ω (j, 0) : E) ∈ LinearMap.ker (LinearMap.pi φ)) :
    LinearMap.ker (LinearMap.pi φ) = Submodule.span ℝ {(ω (j, 1) : E) - (ω (j, 0) : E)} := by
  obtain ⟨-, hker1, -⟩ :=
    CentralAt.ker_pi_ridgeForms_of_typeA_facet hP hfull hc h5 hnH h243 hv hF ρ ω hρω φ hφ
  have hab : (ω (j, 1) : E) - (ω (j, 0) : E) ≠ 0 := fun h ↦ by
    have := ω.injective (Subtype.ext (sub_eq_zero.1 h))
    simp at this
  symm
  exact Submodule.eq_of_le_of_finrank_eq (Submodule.span_singleton_le_iff_mem _ _ |>.2 hmem)
    (by rw [hker1, finrank_span_singleton hab])

/-- If `W ≤ ker ψ` for a functional equal to `1` on `F`, then `b_j - a_j ∈ W` for every `j`. -/
private theorem sub_mem_ker_pi_of_le {ψ : Module.Dual ℝ E} (hψ : ∀ x ∈ (F : Set E), ψ x = 1)
    (hle : LinearMap.ker (LinearMap.pi φ) ≤ LinearMap.ker ψ) (j : Fin 4) :
    (ω (j, 1) : E) - (ω (j, 0) : E) ∈ LinearMap.ker (LinearMap.pi φ) := by
  obtain ⟨-, -, hj⟩ :=
    CentralAt.ker_pi_ridgeForms_of_typeA_facet hP hfull hc h5 hnH h243 hv hF ρ ω hρω φ hφ
  set w : E := φ j (ω (j, 1)) • (ω (j, 0) : E) - φ j (ω (j, 0)) • (ω (j, 1) : E) with hw
  have hwW : w ∈ LinearMap.ker (LinearMap.pi φ) := by
    rw [(hj j).2]; exact Submodule.mem_span_singleton_self w
  have hψw : ψ w = 0 := LinearMap.mem_ker.1 (hle hwW)
  have ha : ψ (ω (j, 0) : E) = 1 := hψ _ (ω (j, 0)).2.1
  have hb : ψ (ω (j, 1) : E) = 1 := hψ _ (ω (j, 1)).2.1
  rw [hw, map_sub, map_smul, map_smul, ha, hb, smul_eq_mul, smul_eq_mul] at hψw
  have hpos := (hφ j).2.1
  have heq : φ j (ω (j, 1)) = φ j (ω (j, 0)) := by linarith
  have hwe : w = -(φ j (ω (j, 0))) • ((ω (j, 1) : E) - (ω (j, 0) : E)) := by
    rw [hw, heq, neg_smul, smul_sub]; abel
  have hd : (ω (j, 1) : E) - (ω (j, 0) : E) = -(φ j (ω (j, 0)))⁻¹ • w := by
    rw [hwe, smul_smul, neg_mul_neg, inv_mul_cancel₀ hpos.ne', one_smul]
  rw [hd]
  exact Submodule.smul_mem _ _ hwW

omit [FiniteDimensional ℝ E] hfull hc h5 hnH h243 hv hF hρω hφ in
/-- The image of `P` in `E/ℝ e` has vertices among the images of the vertices of `P`. -/
private theorem extremePoints_image_mkQ_subset {e : E} :
    extremePoints ℝ ((ℝ ∙ e).mkQ '' P) ⊆ (ℝ ∙ e).mkQ '' extremePoints ℝ P := by
  intro w hw
  have h : (ℝ ∙ e).mkQ '' P = convexHull ℝ ((ℝ ∙ e).mkQ '' extremePoints ℝ P) := by
    rw [← LinearMap.image_convexHull, hP.convexHull_extremePoints]
  rw [h] at hw
  exact extremePoints_convexHull_subset hw

/-- The counting contradiction: `b_j - a_j ∈ W` for every `j` is impossible. All matches would
collapse in `E/W`, so at most `π(±c)` could be singleton-fibre vertices of `π(P)`. -/
private theorem false_of_sub_mem_ker_pi
    (hsub : ∀ j : Fin 4, (ω (j, 1) : E) - (ω (j, 0) : E) ∈ LinearMap.ker (LinearMap.pi φ)) :
    False := by
  have hW := ker_pi_eq_span_sub_of_mem hP hfull hc h5 hnH h243 hv hF hρω hφ
  -- `W = ℝ e`, with `e = b_0 - a_0`
  set e : E := (ω (0, 1) : E) - (ω (0, 0) : E) with he_def
  have he : e ≠ 0 := fun h ↦ by
    have := ω.injective (Subtype.ext (sub_eq_zero.1 h))
    simp at this
  have hW0 : LinearMap.ker (LinearMap.pi φ) = ℝ ∙ e := hW 0 (hsub 0)
  -- the fibres of `π = mkQ` identify `a_j` with `b_j`
  have hπ : ∀ j, (ℝ ∙ e).mkQ (ω (j, 1) : E) = (ℝ ∙ e).mkQ (ω (j, 0) : E) := fun j ↦ by
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hW0]
    exact hsub j
  have hpair : ∀ (j : Fin 4) (s : Fin 2), ∃ s' : Fin 2, s' ≠ s ∧
      (ℝ ∙ e).mkQ (ω (j, s') : E) = (ℝ ∙ e).mkQ (ω (j, s) : E) := fun j s ↦ by
    fin_cases s
    · exact ⟨1, by decide, hπ j⟩
    · exact ⟨0, by decide, (hπ j).symm⟩
  obtain ⟨-, c, hcP, -, -, hV⟩ :=
    CentralAt.extremePoints_eq_of_typeA_facet hP hfull hc h5 hnH h243 hv hF ρ ω hρω
  have h4 := CentralAt.four_le_ncard_singletonVertices_of_not_hanner hP hfull hc h5 hnH h243 he
  have hωP : ∀ x, (ω x : E) ∈ extremePoints ℝ P := fun x ↦ by
    rw [hV]; exact Or.inl (Or.inl ⟨x, rfl⟩)
  have hnωP : ∀ x, -(ω x : E) ∈ extremePoints ℝ P := fun x ↦ by
    rw [hV]; exact Or.inl (Or.inr ⟨x, rfl⟩)
  have hcneg : -c ∈ extremePoints ℝ P := by
    rw [hV]; exact Or.inr (Or.inr rfl)
  have hcP' : c ∈ extremePoints ℝ P := hcP
  have hsubset : {w | w ∈ extremePoints ℝ ((ℝ ∙ e).mkQ '' P) ∧
      ∃ x, P ∩ (ℝ ∙ e).mkQ ⁻¹' {w} = {x}} ⊆
      {(ℝ ∙ e).mkQ c, (ℝ ∙ e).mkQ (-c)} := by
    rintro w ⟨hw, y, hy⟩
    obtain ⟨x, hxV, rfl⟩ := extremePoints_image_mkQ_subset hP (e := e) hw
    -- the fibre of `π x` is `{y}` and contains `x`
    have hxy : ∀ x' ∈ P, (ℝ ∙ e).mkQ x' = (ℝ ∙ e).mkQ x → x' = x := fun x' hx' hπx ↦ by
      have h1 : x' ∈ P ∩ (ℝ ∙ e).mkQ ⁻¹' {(ℝ ∙ e).mkQ x} := ⟨hx', hπx⟩
      have h2 : x ∈ P ∩ (ℝ ∙ e).mkQ ⁻¹' {(ℝ ∙ e).mkQ x} :=
        ⟨extremePoints_subset hxV, rfl⟩
      rw [hy] at h1 h2
      rw [h1, h2]
    rw [hV] at hxV
    rcases hxV with (⟨⟨j, s⟩, rfl⟩ | ⟨⟨j, s⟩, rfl⟩) | (rfl | rfl)
    · exfalso
      obtain ⟨s', hne, hπs⟩ := hpair j s
      have h := hxy _ (extremePoints_subset (hωP (j, s'))) hπs
      exact hne (Prod.mk.inj (ω.injective (Subtype.ext h))).2
    · exfalso
      obtain ⟨s', hne, hπs⟩ := hpair j s
      have h := hxy _ (extremePoints_subset (hnωP (j, s'))) (by rw [map_neg, map_neg, hπs])
      exact hne (Prod.mk.inj (ω.injective (Subtype.ext (neg_inj.1 h)))).2
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hle : {w | w ∈ extremePoints ℝ ((ℝ ∙ e).mkQ '' P) ∧
      ∃ x, P ∩ (ℝ ∙ e).mkQ ⁻¹' {w} = {x}}.ncard ≤ 2 :=
    (Set.ncard_le_ncard hsubset (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
  omega

end Setting

/-- **Lemma `lem:prism-w-not-parallel`, first part.** Under (T), the line
`W = ker (φ_1, …, φ_4)` is not contained in `ker ψ` for any functional `ψ` equal to `1` on the
facet `F`; i.e. `W` is not parallel to `aff F`. -/
theorem CentralAt.not_ker_pi_le_ker_of_typeA_facet [FiniteDimensional ℝ E] (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18) {F : Face P}
    (hF : F.rank = 5) (ρ : Fin 4 ⊕ Fin 2 ≃ {G : Face (F : Set E) // G.rank = 3 + 1})
    (ω : Fin 4 × Fin 2 ≃ extremePoints ℝ (F : Set E))
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j)
    (φ : Fin 4 → Module.Dual ℝ E)
    (hφ : ∀ j, (∀ i, i ≠ j → ∀ s, φ j (ω (i, s)) = 0) ∧ 0 < φ j (ω (j, 0)) ∧
      0 < φ j (ω (j, 1)))
    {ψ : Module.Dual ℝ E} (hψ : ∀ x ∈ (F : Set E), ψ x = 1) :
    ¬ (LinearMap.ker (LinearMap.pi φ) ≤ LinearMap.ker ψ) := fun hle ↦
  false_of_sub_mem_ker_pi hP hfull hc h5 hnH h243 hv hF hρω hφ
    (sub_mem_ker_pi_of_le hP hfull hc h5 hnH h243 hv hF hρω hφ hψ hle)

/-- **Lemma `lem:prism-w-not-parallel`, consequence.** Under (T), `b_j - a_j ∉ W` for every `j`:
otherwise `W = ℝ (b_j - a_j) ≤ ker ψ` for a functional `ψ = 1` on `F`
(`CentralAt.exists_dual_eq_one`), contradicting the first part. -/
theorem CentralAt.sub_notMem_ker_pi_of_typeA_facet [FiniteDimensional ℝ E] (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18) {F : Face P}
    (hF : F.rank = 5) (ρ : Fin 4 ⊕ Fin 2 ≃ {G : Face (F : Set E) // G.rank = 3 + 1})
    (ω : Fin 4 × Fin 2 ≃ extremePoints ℝ (F : Set E))
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j)
    (φ : Fin 4 → Module.Dual ℝ E)
    (hφ : ∀ j, (∀ i, i ≠ j → ∀ s, φ j (ω (i, s)) = 0) ∧ 0 < φ j (ω (j, 0)) ∧
      0 < φ j (ω (j, 1)))
    (j : Fin 4) :
    (ω (j, 1) : E) - (ω (j, 0) : E) ∉ LinearMap.ker (LinearMap.pi φ) := by
  intro hmem
  have hFP : (F : Set E) ≠ P := by
    intro h
    have hrk : F.rank = (⟨P, IsFaceOf.self hP.convex⟩ : Face P).rank := by
      rcases F with ⟨c, hcF⟩
      change c = P at h
      subst h
      rfl
    rw [hrk, Face.rank_mk_self hP hfull.nonempty, hfull.finrank_vectorSpan_eq_five h5] at hF
    omega
  have hFne : (F : Set E).Nonempty := F.nonempty_of_rank_eq_add_one (k := 4) (by omega)
  obtain ⟨ψ, -, hψ⟩ := CentralAt.exists_dual_eq_one hP hfull hc F.isFaceOf hFne hFP
  have hψF : ∀ x ∈ (F : Set E), ψ x = 1 := fun x hx ↦ (hψ ▸ hx : x ∈ {x ∈ P | ψ x = 1}).2
  refine CentralAt.not_ker_pi_le_ker_of_typeA_facet hP hfull hc h5 hnH h243 hv hF ρ ω hρω φ hφ
    hψF ?_
  rw [ker_pi_eq_span_sub_of_mem hP hfull hc h5 hnH h243 hv hF hρω hφ j hmem,
    Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, map_sub,
    hψF _ (ω (j, 1)).2.1, hψF _ (ω (j, 0)).2.1, sub_self]

end KalaiD5
