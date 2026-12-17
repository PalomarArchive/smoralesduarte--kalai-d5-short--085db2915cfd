module

public import KalaiD5.Short.HypConclusion
public import KalaiD5.Short.HypFactorsHanner
public import KalaiD5.Hanner.Polar

@[expose] public section

/-!
# `P` is Hanner at equality in case (iii) of the hyperplane reduction

Blueprint nodes `lem:hyp-conclusion`, clause (d) (chapter `hyperplane.tex`), and `lem:hyp-equality`; manuscript `kalai_d5_reduced.tex` L175–L193
("giving `P° = A × bipyr(B × [-1,1])`. The nontrivial factors `A, B` are Hanner as centrally
symmetric faces of `S`, so `P°` and hence `P` are Hanner.").

* `hanner_inl_add_convexHull` (general, clause (d)): in a real vector space `F` with
  `F = U₁ ⊕ U₂ ⊕ ℝ o`, `U₁, U₂ ≤ ker L` and `L o ≠ 0`, if `A` is Hanner in `U₁` and `B` in `U₂`, then
  `ι(A) + conv((ι(B) + [-e, e]) ∪ {±ι o})` is Hanner in `F × ℝ`, where `ι h = (h, 0)` and
  `e = (0, 1)`. Route of the blueprint: `HannerIn.map` along `LinearMap.inl`,
  `HannerIn.add_segment_of_le_ker` with the second projection, `HannerIn.freeSum` with
  `HannerIn.interval` at `ι o`, and `HannerIn.prod` with `ι(U₁)`.
* `CentralAt.hanner_of_polarFibre_of_faceCount_eq`: under the polar-fibre data with `s(P) = 243`,
  `P` is Hanner. `CentralAt.exists_linearEquiv_image_polar_eq_of_faceCount_eq` (clauses (a), (b))
  gives `Θ(P°) = ι(A) + conv((ι(B) + [-e, e]) ∪ {±ι o})`;
  `CentralAt.polarFibreSection_factors_hannerIn_of_faceCount_eq` (clause (c)) makes `A`, `B` Hanner
  in `U₁ = range ρ`, `U₂ = ker ρ`; then `hanner_inl_add_convexHull`, `hanner_image_linearEquiv_iff`
  and `hanner_polar_iff`. The fallback `CentralAt.hanner_of_factor_of_isCompl` is not used.
* `CentralAt.hanner_of_span_eq_of_faceCount_eq` (`lem:hyp-equality`, case (iii)): if `H` misses
  exactly four vertices of `P`, the vertices in `H` span `H` and `s(P) = 243`, then `P` is Hanner.
  (`t = 1` is `CentralAt.polarFibre_eq_one_of_faceCount_eq`.)
-/

open Set Module Pointwise

namespace KalaiD5

section General

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- **Lemma `lem:hyp-conclusion` (d), general part.** Let `U₁`, `U₂` be independent subspaces of a
real vector space `F` inside `ker L`, and `o` with `L o ≠ 0` and `U₁ ⊕ U₂ ⊕ ℝ o = F`. If `A` is
Hanner in `U₁` and `B` is Hanner in `U₂`, then, with `ι h = (h, 0)` and `e = (0, 1)`,
`ι(A) + conv((ι(B) + [-e, e]) ∪ {ι o, -ι o})` (`= A × bipyr(B × [-1, 1])`) is a Hanner polytope in
`F × ℝ`. -/
theorem hanner_inl_add_convexHull {U₁ U₂ : Submodule ℝ F} {A B : Set F} {L : Module.Dual ℝ F}
    {o : F} (hA : HannerIn U₁ A) (hB : HannerIn U₂ B) (hU : Disjoint U₁ U₂)
    (h1 : U₁ ≤ LinearMap.ker L) (h2 : U₂ ≤ LinearMap.ker L) (ho : L o ≠ 0)
    (htop : U₁ ⊔ U₂ ⊔ ℝ ∙ o = ⊤) :
    Hanner ((fun h : F ↦ (h, (0 : ℝ))) '' A +
      convexHull ℝ (((fun h : F ↦ (h, (0 : ℝ))) '' B +
          segment ℝ (-((0 : F), (1 : ℝ))) ((0 : F), (1 : ℝ))) ∪
        {(o, (0 : ℝ)), -(o, (0 : ℝ))})) := by
  set ι : F →ₗ[ℝ] F × ℝ := LinearMap.inl ℝ F ℝ
  have hι : (fun h : F ↦ (h, (0 : ℝ))) = ι := rfl
  have hιinj : Function.Injective ι := LinearMap.inl_injective
  set e : F × ℝ := ((0 : F), (1 : ℝ))
  set ψ : F × ℝ →ₗ[ℝ] ℝ := L ∘ₗ LinearMap.fst ℝ F ℝ
  -- `B' = ι(B) + [-e, e]` is Hanner in `ι U₂ ⊔ ℝ e`
  have hB' := (hB.map ι hιinj).add_segment_of_le_ker (φ := LinearMap.snd ℝ F ℝ) (u := e)
    (by
      rintro x ⟨y, -, rfl⟩
      simp [ι])
    (by simp [e])
  -- `[-ι o, ι o]` is Hanner in `ℝ ι o`
  have ho0 : o ≠ 0 := by
    rintro rfl
    exact ho (map_zero L)
  have hO := HannerIn.interval ((hιinj.ne_iff' (map_zero ι)).mpr ho0)
  -- `ψ = L ∘ fst` vanishes on `ι U₂ ⊔ ℝ e` and not at `ι o`
  have hψ2 : U₂.map ι ⊔ ℝ ∙ e ≤ LinearMap.ker ψ := by
    refine sup_le ?_ ?_
    · rintro x ⟨y, hy, rfl⟩
      simpa [ψ, ι] using h2 hy
    · rw [Submodule.span_singleton_le_iff_mem]
      simp [ψ, e]
  -- `D' = conv(B' ∪ [-ι o, ι o])` is Hanner in `ι U₂ ⊔ ℝ e ⊔ ℝ ι o`
  have hD := hB'.freeSum hO (by
    rw [Submodule.disjoint_def]
    intro x hx hxo
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxo
    have h0 : ψ (c • ι o) = 0 := hψ2 hx
    have hc : c = 0 := by
      simp only [ψ, ι, map_smul, LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply,
        LinearMap.fst_apply, smul_eq_mul, mul_eq_zero] at h0
      exact h0.resolve_right ho
    rw [hc, zero_smul])
  -- `ι(A) + D'` is Hanner in `ι U₁ ⊔ (ι U₂ ⊔ ℝ e ⊔ ℝ ι o)`
  have hX := (hA.map ι hιinj).prod hD (by
    rw [Submodule.disjoint_def]
    rintro x ⟨u, hu, rfl⟩ hx
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨w, hw, rfl⟩ := hy₁
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hy₂
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hfst := congrArg Prod.fst hyz
    simp only [ι, e, LinearMap.inl_apply, Prod.fst_add, Prod.smul_mk, smul_zero, add_zero]
      at hfst
    have hL := congrArg L hfst
    rw [map_add, map_smul, h1 hu, h2 hw, smul_eq_mul, zero_add] at hL
    have hc : c = 0 := (mul_eq_zero.1 hL).resolve_right ho
    rw [hc, zero_smul, add_zero] at hfst
    have hu0 : u = 0 := (Submodule.disjoint_def.1 hU) u hu (hfst ▸ hw)
    rw [hu0, map_zero])
  -- the subspace is everything
  have hsub : U₁.map ι ⊔ (U₂.map ι ⊔ ℝ ∙ e ⊔ ℝ ∙ ι o) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨f, r⟩ -
    have hf : f ∈ U₁ ⊔ U₂ ⊔ ℝ ∙ o := htop ▸ Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hdec : ((u₁ + u₂ + c • o, r) : F × ℝ) = ι u₁ + ((ι u₂ + r • e) + c • ι o) := by
      ext <;> simp [ι, e, add_assoc]
    rw [hdec]
    refine Submodule.add_mem_sup ⟨u₁, hu₁, rfl⟩ (Submodule.add_mem_sup
      (Submodule.add_mem_sup ⟨u₂, hu₂, rfl⟩ (Submodule.smul_mem _ r
        (Submodule.mem_span_singleton_self e))) (Submodule.smul_mem _ c
          (Submodule.mem_span_singleton_self (ι o))))
  -- `conv(B' ∪ [-ι o, ι o]) = conv(B' ∪ {ι o, -ι o})`
  have hseg : convexHull ℝ (ι '' B + segment ℝ (-e) e ∪ segment ℝ (-ι o) (ι o)) =
      convexHull ℝ (ι '' B + segment ℝ (-e) e ∪ {ι o, -ι o}) := by
    rw [← convexHull_pair (𝕜 := ℝ) (-ι o) (ι o), convexHull_convexHull_union_right,
      Set.pair_comm]
  rw [hsub, hseg] at hX
  rw [hι]
  exact hX

end General

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {H : Submodule ℝ E}

namespace CentralAt

/-- **Lemma `lem:hyp-conclusion` (d), `P` is Hanner.** Under the polar-fibre data (the hypotheses of
`CentralAt.polarFibre_hannerIn_of_faceCount_eq`), if `s(P) = 243` then `P` is a Hanner polytope.
With `ρ` from `existsUnique_varyingProjection_of_faceCount_eq`, a linear isomorphism `Θ` maps `P°`
onto `ι(A) + conv((ι(B) + [-e, e]) ∪ {±ι o})`
(`exists_linearEquiv_image_polar_eq_of_faceCount_eq`); `A` is Hanner in `U₁ = range ρ` and `B` in
`U₂ = ker ρ` (`polarFibreSection_factors_hannerIn_of_faceCount_eq`, the manuscript's "centrally
symmetric faces of `S`"); `ker L = U₁ ⊕ U₂` (`varyingProjection_spec_of_faceCount_eq`) and
`H* = ker L ⊕ ℝ o` with `L o = 1 + t ≠ 0`. So `Θ(P°)` is Hanner (`hanner_inl_add_convexHull`), hence
`P°` (`hanner_image_linearEquiv_iff`) and `P` (`hanner_polar_iff`). -/
theorem hanner_of_polarFibre_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) :
    Hanner P := by
  obtain ⟨ρ, hρ, -⟩ := existsUnique_varyingProjection_of_faceCount_eq hP hfull hc h5 hH hspan hker
    hMeq hp hp' ht0 ht1 ha ha0 h243
  obtain ⟨o, Θ, ho, hcompl, hΘ⟩ := exists_linearEquiv_image_polar_eq_of_faceCount_eq hP hfull hc
    h5 hH hspan hker hMeq hp hp' ht0 ht1 ha ha0 h243 hρ
  obtain ⟨hA, hB⟩ := polarFibreSection_factors_hannerIn_of_faceCount_eq hP hfull hc h5 hH hspan
    hker hMeq hp hp' ht0 ht1 ha ha0 h243 hρ
  obtain ⟨-, hρc, -, -⟩ := varyingProjection_spec_of_faceCount_eq hspan hρ
  have hU := Submodule.disjoint_map (LinearMap.ker (Module.Dual.eval ℝ H a)).injective_subtype
    hρc.disjoint
  have hsup : (LinearMap.range ρ).map (LinearMap.ker (Module.Dual.eval ℝ H a)).subtype ⊔
      (LinearMap.ker ρ).map (LinearMap.ker (Module.Dual.eval ℝ H a)).subtype =
        LinearMap.ker (Module.Dual.eval ℝ H a) := by
    rw [← Submodule.map_sup, hρc.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  have h1 : (LinearMap.range ρ).map (LinearMap.ker (Module.Dual.eval ℝ H a)).subtype ≤
      LinearMap.ker (Module.Dual.eval ℝ H a) := Submodule.map_subtype_le _ _
  have h2 : (LinearMap.ker ρ).map (LinearMap.ker (Module.Dual.eval ℝ H a)).subtype ≤
      LinearMap.ker (Module.Dual.eval ℝ H a) := Submodule.map_subtype_le _ _
  have htop : (LinearMap.range ρ).map (LinearMap.ker (Module.Dual.eval ℝ H a)).subtype ⊔
      (LinearMap.ker ρ).map (LinearMap.ker (Module.Dual.eval ℝ H a)).subtype ⊔ ℝ ∙ o = ⊤ := by
    rw [hsup]
    exact hcompl.sup_eq_top
  have hoa : Module.Dual.eval ℝ H a o ≠ 0 := by
    rw [Module.Dual.eval_apply, ho]
    linarith
  have hX := hanner_inl_add_convexHull hA hB hU h1 h2 hoa htop
  rw [← hΘ, hanner_image_linearEquiv_iff] at hX
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  exact (hanner_polar_iff hP (hc.center_mem hP.convex hfull.nonempty)).1 hX

/-- **Lemma `lem:hyp-equality`, case (iii) of the hyperplane reduction.** Let `P` be a
full-dimensional polytope centred at `0` in a five-dimensional real vector space and `H` a linear
hyperplane missing exactly four vertices of `P` (two antipodal pairs) whose vertices in `H` span `H`.
If `s(P) = 243`, then `P` is a Hanner polytope. The coordinates come from
`CentralAt.exists_polarFibre_coords`, the conclusion from
`CentralAt.hanner_of_polarFibre_of_faceCount_eq`. (The other half of the lemma, `t = 1`, is
`CentralAt.polarFibre_eq_one_of_faceCount_eq`.) -/
theorem hanner_of_span_eq_of_faceCount_eq (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hM : (extremePoints ℝ P \ (H : Set E)).ncard = 4)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H)
    (h243 : faceCount P = 243) :
    Hanner P := by
  obtain ⟨ζ, p, p', t, hker, -, -, hMeq, hp, hp', ht0, ht1, -, ha0⟩ :=
    hc.exists_polarFibre_coords hP hfull h5 hH hM
  have hmem : p' - t • p ∈ H := by
    rw [← hker, LinearMap.mem_ker, map_sub, map_smul, hp, hp', smul_eq_mul, mul_one, sub_self]
  refine hanner_of_polarFibre_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1
    (a := ⟨p' - t • p, hmem⟩) rfl ?_ h243
  intro h0
  exact ha0 (congrArg Subtype.val h0)

end CentralAt

end KalaiD5
