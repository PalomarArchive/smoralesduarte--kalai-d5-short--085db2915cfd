module

public import KalaiD5.Short.HypInternalRidge
public import KalaiD5.Short.HypProjectionSetting
public import KalaiD5.Short.HypRoofPairs

@[expose] public section

/-!
# The roof count and projections along a line

Blueprint nodes `lem:hyp-roof-count` and `lem:hyp-projection` (chapter `hyperplane.tex`);
manuscript `kalai_d5_reduced.tex` L195–L199.

Setting: `V` is a real vector space with `finrank ℝ V = 5`, `P ⊆ V` with `PolytopeSet P`,
`FullDim P`, `CentralAt 0 P`, `e ≠ 0`, `π = (ℝ ∙ e).mkQ`, `K = π '' P`, written inline. A face `F`
of `P` is *carried by `K`* if `π '' F ⊆ K ∧ ∀ A' : Face K, π '' F ⊆ A' → K ⊆ A'`, *upper* if
`∀ x ∈ F, ∀ μ > 0, x + μ • e ∉ P`, *lower* with `x - μ • e`. The singleton vertices
`Sg = {w | w ∈ extremePoints ℝ K ∧ (P ∩ π ⁻¹' {w}).Subsingleton}` and `σ = Sg.ncard` are as in
`KalaiD5.Short.HypProjectionSetting`.

Main results:
* `CentralAt.four_le_natCard_upperRoof`, `CentralAt.four_le_natCard_lowerRoof`: if `ann(ℓ)` misses
  at least three antipodal vertex pairs of `P°`, at least four nonempty faces of `P` are carried by
  the top face `K` of `K` and upper (resp. lower): three facets and an internal ridge.
* `CentralAt.faceCount_roof_count` (`lem:hyp-roof-count`): if moreover `σ < 4`, then, in `ℤ`,
  `3 s(K) - 2σ + 6 ≤ s(P)` and `3 s(K) + 2 ≤ s(P)`.
* `CentralAt.two_hundred_forty_five_le_faceCount_of_projection` (`lem:hyp-projection`): if every
  linear hyperplane of `V^*` misses at least three antipodal vertex pairs of `P°`, and `σ < 4`
  for some `e ≠ 0`, then `s(P) ≥ 245`.
-/

open Set Module

namespace KalaiD5

/-- `Sg[e, P]`: the singleton vertices of `K = π(P)`, vertices of `K` whose fibre in `P` is a
single point. A syntactic abbreviation. -/
local notation "Sg[" e ", " P "]" =>
  Set.ofPred fun w => w ∈ extremePoints ℝ (Set.image (Submodule.mkQ (Submodule.span ℝ {e})) P) ∧
    Set.Subsingleton (P ∩ Submodule.mkQ (Submodule.span ℝ {e}) ⁻¹' Singleton.singleton w)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V} {e : V}

/-- Three facets and one ridge satisfying a predicate give at least four nonempty faces satisfying
it. -/
theorem four_le_natCard_nonempty_of_facets_ridge {X : Set V} [Finite (Face X)]
    (Q' Q : Face X → Prop) (hQQ : ∀ F, Q' F → Q F) (n : ℕ)
    (hfac : 3 ≤ Nat.card {G : Face X // G.rank = n ∧ Q' G})
    (R : Face X) (hRrank : R.rank + 1 = n) (hR0 : 1 ≤ R.rank) (hRQ : Q' R) :
    4 ≤ Nat.card {F : Face X // (F : Set V).Nonempty ∧ Q F} := by
  have hne : ∀ F : Face X, F.rank ≠ 0 → (F : Set V).Nonempty := fun F hF ↦ by
    rw [nonempty_iff_ne_empty]
    exact fun h ↦ hF ((Face.rank_eq_zero_iff F).2 h)
  let f : Option {G : Face X // G.rank = n ∧ Q' G} → {F : Face X // (F : Set V).Nonempty ∧ Q F} :=
    fun o ↦ o.elim ⟨R, hne R (by omega), hQQ _ hRQ⟩
      fun G ↦ ⟨G.1, hne G.1 (by have := G.2.1; omega), hQQ _ G.2.2⟩
  have hinj : Function.Injective f := by
    rintro (_ | ⟨G, hG⟩) (_ | ⟨G', hG'⟩) h
    · rfl
    · exfalso
      have := congrArg (fun x : {F : Face X // (F : Set V).Nonempty ∧ Q F} ↦ x.1.rank) h
      simp only [f, Option.elim] at this
      omega
    · exfalso
      have := congrArg (fun x : {F : Face X // (F : Set V).Nonempty ∧ Q F} ↦ x.1.rank) h
      simp only [f, Option.elim] at this
      omega
    · have := congrArg (fun x : {F : Face X // (F : Set V).Nonempty ∧ Q F} ↦ x.1) h
      simp only [f, Option.elim] at this
      subst this
      rfl
  have h1 := Nat.card_le_card_of_injective f hinj
  rw [Finite.card_option] at h1
  omega

/-! ### Clause (1): at least four faces in each roof over the top face of `K` -/

section Roofs

/-- **Lemma `lem:hyp-roof-count`, first step (upper roof).** If `ann(ℓ)` misses at least three
antipodal vertex pairs of `P°`, at least four nonempty faces of `P` are carried by the top face of
`K = π(P)` and upper: three facets (`CentralAt.natCard_upperRoof_facets_eq`) and an internal ridge
(`CentralAt.exists_internal_ridges`), distinct by rank. These are the upper summand of
`PolytopeSet.faceCount_eq_add_finsum_thick_mkQ` at the top face of `K`. -/
theorem CentralAt.four_le_natCard_upperRoof (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ V = 5) (he : e ≠ 0)
    (h6 : 6 ≤ (extremePoints ℝ (polar P) \
        ((LinearMap.ker (Module.Dual.eval ℝ V e) : Submodule ℝ (Module.Dual ℝ V)) :
          Set (Module.Dual ℝ V))).ncard) :
    4 ≤ Nat.card {F : Face P // (F : Set V).Nonempty ∧
      (((ℝ ∙ e).mkQ '' (F : Set V) ⊆ (ℝ ∙ e).mkQ '' P) ∧
        ∀ A' : Face ((ℝ ∙ e).mkQ '' P), (ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
          (ℝ ∙ e).mkQ '' P ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
      ∀ x ∈ (F : Set V), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P} := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have _ : Finite (Face P) := hP.finite_face
  have hcount := (hc.ncard_extremePoints_polar_diff_ker_eq (e := e) hP hfull h5).1
  have hfac := hc.natCard_upperRoof_facets_eq (e := e) hP hfull h5 he
  obtain ⟨R, R', hR, -, hRcar, -, hRup, -⟩ :=
    hc.exists_internal_ridges (e := e) hP hfull h5 (by omega)
  refine four_le_natCard_nonempty_of_facets_ridge
    (fun F : Face P ↦ (∀ A' : Face ((ℝ ∙ e).mkQ '' P),
        (ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
          (ℝ ∙ e).mkQ '' P ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
      ∀ x ∈ (F : Set V), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P) _
    (fun F hF ↦ ⟨⟨Set.image_mono F.isFaceOf.isExtreme.subset, hF.1⟩, hF.2⟩) (finrank ℝ V) ?_ R hR
    (by omega) ⟨hRcar, hRup⟩
  rw [hfac]
  omega

/-- **Lemma `lem:hyp-roof-count`, first step (lower roof).** The same for lower faces, using
`CentralAt.natCard_lowerRoof_facets_eq`, the equality of the numbers of vertices of `P°` with
`φ e < 0` and `φ e > 0`, and the lower ridge of `CentralAt.exists_internal_ridges`. -/
theorem CentralAt.four_le_natCard_lowerRoof (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ V = 5) (he : e ≠ 0)
    (h6 : 6 ≤ (extremePoints ℝ (polar P) \
        ((LinearMap.ker (Module.Dual.eval ℝ V e) : Submodule ℝ (Module.Dual ℝ V)) :
          Set (Module.Dual ℝ V))).ncard) :
    4 ≤ Nat.card {F : Face P // (F : Set V).Nonempty ∧
      (((ℝ ∙ e).mkQ '' (F : Set V) ⊆ (ℝ ∙ e).mkQ '' P) ∧
        ∀ A' : Face ((ℝ ∙ e).mkQ '' P), (ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
          (ℝ ∙ e).mkQ '' P ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
      ∀ x ∈ (F : Set V), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P} := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have _ : Finite (Face P) := hP.finite_face
  obtain ⟨hcount, hneg⟩ := hc.ncard_extremePoints_polar_diff_ker_eq (e := e) hP hfull h5
  have hfac := hc.natCard_lowerRoof_facets_eq (e := e) hP hfull h5 he
  obtain ⟨R, R', hR, hR', -, hR'car, -, hR'low⟩ :=
    hc.exists_internal_ridges (e := e) hP hfull h5 (by omega)
  refine four_le_natCard_nonempty_of_facets_ridge
    (fun F : Face P ↦ (∀ A' : Face ((ℝ ∙ e).mkQ '' P),
        (ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
          (ℝ ∙ e).mkQ '' P ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
      ∀ x ∈ (F : Set V), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P) _
    (fun F hF ↦ ⟨⟨Set.image_mono F.isFaceOf.isExtreme.subset, hF.1⟩, hF.2⟩) (finrank ℝ V) ?_ R' hR'
    (by omega) ⟨hR'car, hR'low⟩
  rw [hfac]
  omega

end Roofs

/-! ### Clause (2): the roof count -/

section Count

/-- **Lemma `lem:hyp-roof-count`.** If `ann(ℓ)` misses at least three antipodal vertex pairs of `P°`
(`6 ≤ #(ext P° \ ann(ℓ))`) and `σ < 4`, then, in `ℤ`,
`s(P) ≥ 3 s(K) - 2σ + 6 ≥ 3 s(K) + 2`.

The proof starts from `PolytopeSet.faceCount_eq_add_finsum_thick_mkQ`, splits off the top face of
`K` (contributing at least `8` by `CentralAt.four_le_natCard_upperRoof` and
`CentralAt.four_le_natCard_lowerRoof`), bounds every other thick face by `2`
(`PolytopeSet.exists_upper_carried_of_thick_mkQ`, `PolytopeSet.exists_lower_carried_of_thick_mkQ`)
and uses `CentralAt.natCard_thick_add_ncard_singletonVertices_eq_faceCount`. -/
theorem CentralAt.faceCount_roof_count (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ V = 5) (he : e ≠ 0)
    (h6 : 6 ≤ (extremePoints ℝ (polar P) \
        ((LinearMap.ker (Module.Dual.eval ℝ V e) : Submodule ℝ (Module.Dual ℝ V)) :
          Set (Module.Dual ℝ V))).ncard)
    (hσ : (Sg[e, P]).ncard < 4) :
    3 * (faceCount ((ℝ ∙ e).mkQ '' P) : ℤ) - 2 * ((Sg[e, P]).ncard : ℤ) + 6 ≤
        (faceCount P : ℤ) ∧
      3 * (faceCount ((ℝ ∙ e).mkQ '' P) : ℤ) + 2 ≤ (faceCount P : ℤ) := by
  classical
  have : Module.Finite ℝ V := Module.finite_of_finrank_eq_succ h5
  obtain ⟨hK, -, -, -⟩ := hc.image_mkQ_spec hP hfull h5 he
  have _ : Finite (Face P) := hP.finite_face
  have _ : Finite (Face ((ℝ ∙ e).mkQ '' P)) := hK.finite_face
  obtain ⟨-, hev⟩ := hc.even_ncard_singletonVertices hP hfull h5 he
  have hσ2 : (Sg[e, P]).ncard ≤ 2 := by
    obtain ⟨k, hk⟩ := hev
    omega
  have hthick := hc.natCard_thick_add_ncard_singletonVertices_eq_faceCount hP hfull h5 he hσ2
  have hsplit := PolytopeSet.faceCount_eq_add_finsum_thick_mkQ hP he
  obtain ⟨-, ⟨x₁, hx₁, x₂, hx₂, hne, hπ₁, hπ₂⟩, ⟨x₀, hx₀, hπ₀⟩⟩ :=
    hc.thick_image_mkQ hP hfull he
  -- the top face of `K`, which is thick
  set top : Face ((ℝ ∙ e).mkQ '' P) := ⟨(ℝ ∙ e).mkQ '' P, IsFaceOf.self hK.convex⟩ with htop
  let T := {A : Face ((ℝ ∙ e).mkQ '' P) // (A : Set (V ⧸ ℝ ∙ e)).Nonempty ∧
      ∃ y ∈ (A : Set (V ⧸ ℝ ∙ e)), ∃ x₁ ∈ P, ∃ x₂ ∈ P,
        x₁ ≠ x₂ ∧ (ℝ ∙ e).mkQ x₁ = y ∧ (ℝ ∙ e).mkQ x₂ = y}
  have htopT : (top : Set (V ⧸ ℝ ∙ e)).Nonempty ∧
      ∃ y ∈ (top : Set (V ⧸ ℝ ∙ e)), ∃ x₁ ∈ P, ∃ x₂ ∈ P,
        x₁ ≠ x₂ ∧ (ℝ ∙ e).mkQ x₁ = y ∧ (ℝ ∙ e).mkQ x₂ = y :=
    ⟨⟨_, ⟨x₀, hx₀, hπ₀⟩⟩, 0, ⟨x₀, hx₀, hπ₀⟩, x₁, hx₁, x₂, hx₂, hne, hπ₁, hπ₂⟩
  let g : T → ℕ := fun A ↦
    Nat.card {F : Face P // (F : Set V).Nonempty ∧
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
        ∀ x ∈ (F : Set V), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P}
  have hsplit' : faceCount P = faceCount ((ℝ ∙ e).mkQ '' P) + ∑ᶠ A : T, g A := hsplit
  have _ : Finite T := inferInstance
  have _ : Fintype T := Fintype.ofFinite T
  have hg_top : 8 ≤ g ⟨top, htopT⟩ := by
    have h1 := hc.four_le_natCard_upperRoof hP hfull h5 he h6
    have h2 := hc.four_le_natCard_lowerRoof hP hfull h5 he h6
    exact Nat.add_le_add h1 h2
  have hg_ge : ∀ A : T, 2 ≤ g A := by
    rintro ⟨A, hA, hth⟩
    obtain ⟨F, hFne, hFc, hFu⟩ := PolytopeSet.exists_upper_carried_of_thick_mkQ hP he A hA hth
    obtain ⟨F', hFne', hFc', hFl⟩ := PolytopeSet.exists_lower_carried_of_thick_mkQ hP he A hA hth
    have p1 : 0 < Nat.card {F : Face P // (F : Set V).Nonempty ∧
        ((ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A : Set (V ⧸ ℝ ∙ e)) ∧
          ∀ A' : Face ((ℝ ∙ e).mkQ '' P),
            (ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
              (A : Set (V ⧸ ℝ ∙ e)) ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
        ∀ x ∈ (F : Set V), ∀ μ : ℝ, 0 < μ → x + μ • e ∉ P} :=
      Nat.card_pos_iff.2 ⟨⟨⟨F, hFne, hFc, hFu⟩⟩, inferInstance⟩
    have p2 : 0 < Nat.card {F : Face P // (F : Set V).Nonempty ∧
        ((ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A : Set (V ⧸ ℝ ∙ e)) ∧
          ∀ A' : Face ((ℝ ∙ e).mkQ '' P),
            (ℝ ∙ e).mkQ '' (F : Set V) ⊆ (A' : Set (V ⧸ ℝ ∙ e)) →
              (A : Set (V ⧸ ℝ ∙ e)) ⊆ (A' : Set (V ⧸ ℝ ∙ e))) ∧
        ∀ x ∈ (F : Set V), ∀ μ : ℝ, 0 < μ → x - μ • e ∉ P} :=
      Nat.card_pos_iff.2 ⟨⟨⟨F', hFne', hFc', hFl⟩⟩, inferInstance⟩
    exact Nat.add_le_add p1 p2
  rw [finsum_eq_sum_of_fintype] at hsplit'
  clear hsplit
  have hmem : (⟨top, htopT⟩ : T) ∈ (Finset.univ : Finset T) := Finset.mem_univ _
  have hsum := Finset.add_sum_erase Finset.univ g hmem
  have hrest : 2 * (Finset.univ.erase (⟨top, htopT⟩ : T)).card ≤
      ∑ A ∈ Finset.univ.erase (⟨top, htopT⟩ : T), g A := by
    have := Finset.card_nsmul_le_sum (Finset.univ.erase (⟨top, htopT⟩ : T)) g 2
      (fun A _ ↦ hg_ge A)
    simpa [mul_comm] using this
  have hcard := Finset.card_erase_add_one hmem
  have hTcard : Nat.card T = (Finset.univ : Finset T).card := by
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
  rw [hTcard] at hthick
  generalize ∑ A ∈ Finset.univ.erase (⟨top, htopT⟩ : T), g A = S at *
  generalize (Finset.univ.erase (⟨top, htopT⟩ : T)).card = c at *
  generalize (Finset.univ : Finset T).card = N at *
  generalize g ⟨top, htopT⟩ = g0 at *
  generalize (Sg[e, P]).ncard = σ at *
  generalize faceCount ((ℝ ∙ e).mkQ '' P) = fK at *
  generalize faceCount P = fP at *
  constructor <;> omega

end Count

/-! ### Clause (3): projections along a line -/

section Projection

/-- **Lemma `lem:hyp-projection`.** If every linear hyperplane of `V^*` misses at least three
antipodal vertex pairs of `P°`, and for some `e ≠ 0` fewer than four vertices of `K = π(P)` have
a singleton fibre in `P`, then `s(P) ≥ 245`. The hypothesis is used only for `ann(ℓ)`, the kernel of
evaluation at `e`, a coatom of `V^*` since `e ≠ 0`; then `CentralAt.faceCount_roof_count` and
`CentralAt.eighty_one_le_faceCount_image_mkQ` give `s(P) ≥ 3 · 81 + 2`. -/
theorem CentralAt.two_hundred_forty_five_le_faceCount_of_projection (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ V = 5)
    (hpolar : ∀ H : Submodule ℝ (Module.Dual ℝ V), IsCoatom H →
      6 ≤ (extremePoints ℝ (polar P) \ (H : Set (Module.Dual ℝ V))).ncard)
    (he : e ≠ 0) (hσ : (Sg[e, P]).ncard < 4) :
    245 ≤ faceCount P := by
  have : Module.Finite ℝ V := Module.finite_of_finrank_eq_succ h5
  have hsurj : Function.Surjective (Module.Dual.eval ℝ V e) := by
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℝ V, φ e ≠ 0 := by
      by_contra h
      push Not at h
      exact he ((Module.forall_dual_apply_eq_zero_iff ℝ e).1 h)
    intro r
    exact ⟨(r / φ e) • φ, by simp [div_mul_cancel₀ _ hφ]⟩
  have hcoatom := LinearMap.isCoatom_ker_of_surjective hsurj
  have h6 := hpolar _ hcoatom
  have h1 := (hc.faceCount_roof_count hP hfull h5 he h6 hσ).2
  have h2 := hc.eighty_one_le_faceCount_image_mkQ hP hfull h5 he
  omega

end Projection

end KalaiD5
