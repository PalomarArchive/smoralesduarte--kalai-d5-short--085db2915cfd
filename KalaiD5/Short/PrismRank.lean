module

public import KalaiD5.Short.PrismForms
public import KalaiD5.LocalGeometry.SquareRemainder

@[expose] public section

/-!
# Ranks of signed prism vertices; two-faces are triangles or quadrilaterals

Blueprint node `lem:prism-rank`; manuscript `kalai_d5_reduced.tex` L232–L235.

Setting (T) is that of `KalaiD5/Short/PrismForms.lean` (`lem:prism-forms`): `E` is a real vector space
with `finrank ℝ E = 5`, `P ⊆ E` is a full-dimensional polytope centred at `0`, not Hanner, with
`s(P) ≤ 243` and eighteen vertices, `F` is a facet whose face lattice is that of `Δ₃ × Δ₁`, given by
the bijections `ρ`, `ω` of `PolytopeSet.exists_facetEquiv_of_combEquiv_simplexModel_prod`. Put
`a_j = ω (j, 0)`, `b_j = ω (j, 1)`. A *signed prism set* is a set `S ⊆ {±a_j, ±b_j}` containing at most
one point of each antipodal pair; `J(S)` is the set of matches met and `dbl(S)` says that `S` doubles
a match (contains a point of both `{±a_j}` and `{±b_j}`). The forms `φ_j` are those of
`CentralAt.exists_ridgeForm_of_typeA_facet`.

* `CentralAt.finrank_span_signedPrism_of_typeA_facet` (a): `dim span S = |J(S)| + δ(S)`;
* `CentralAt.finrank_span_eq_three_of_typeA_facet` (a'): three such points are independent and some
  `φ_j` kills them;
* `CentralAt.twoFace_spec_of_typeA_facet` (b), (c): a two-face with at least four vertices is a
  quadrilateral on two matches and avoids `±c`;
* `CentralAt.twoFaceExcess_eq_squareCount_of_typeA_facet`: every two-face has at most four vertices,
  and `D(P) = squareCount P`.

The count of (a) is rank–nullity for `Φ = (φ_j)_j` on `span S` (`Φ` maps `span S` onto the span of
the `e_j`, `j ∈ J(S)`, and its kernel is the line `W ⊆ span {a_j, b_j}` of
`CentralAt.ker_pi_ridgeForms_of_typeA_facet`). The finite combinatorics of which points of the eight
pairs `(j, s)` are met is isolated in `signedPrism_card` and closed by `decide +kernel`.
No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-! ### Finite combinatorics of the pairs met -/

/-- The finite combinatorics of the set `T ⊆ Fin 4 × Fin 2` of pairs `(j, s)` met by a signed prism
set, checked by `decide +kernel`. -/
private theorem comb_pairs_card : ∀ T : Finset (Fin 4 × Fin 2),
    (T.image Prod.fst).card ≤ T.card ∧
    ((¬ ∃ j, (j, (0 : Fin 2)) ∈ T ∧ (j, (1 : Fin 2)) ∈ T) →
      T.card = (T.image Prod.fst).card) ∧
    ((∃ j, (j, (0 : Fin 2)) ∈ T ∧ (j, (1 : Fin 2)) ∈ T) →
      (T.image Prod.fst).card < T.card) ∧
    T.card ≤ 2 * (T.image Prod.fst).card := by
  decide +kernel

private theorem comb_pairs_three : ∀ T : Finset (Fin 4 × Fin 2),
    T.card = 3 → ∃ j, ∀ s, (j, s) ∉ T := by
  decide +kernel

private theorem comb_pairs_four : ∀ T : Finset (Fin 4 × Fin 2),
    4 ≤ T.card → (∃ j, (j, (0 : Fin 2)) ∈ T ∧ (j, (1 : Fin 2)) ∈ T) →
      (T.image Prod.fst).card = 2 →
      ∃ j k, j ≠ k ∧ T = {(j, 0), (j, 1), (k, 0), (k, 1)} := by
  decide +kernel

omit [Module ℝ E] in
/-- A set of signed points is the image of its set of pairs met under a section of the signs. -/
private theorem exists_section {ω : Fin 4 × Fin 2 → E} (hinj : Function.Injective ω)
    (hneg : ∀ x y, ω x ≠ -ω y) {S : Set E}
    (hS : S ⊆ range ω ∪ range (fun x ↦ -ω x)) (hS' : ∀ x ∈ S, -x ∉ S) :
    ∃ g : Fin 4 × Fin 2 → E, (∀ p, g p = ω p ∨ g p = -ω p) ∧
      S = g '' {p | ω p ∈ S ∨ -ω p ∈ S} ∧ InjOn g {p | ω p ∈ S ∨ -ω p ∈ S} := by
  classical
  refine ⟨fun p ↦ if ω p ∈ S then ω p else -ω p, fun p ↦ ?_, ?_, ?_⟩
  · by_cases h : ω p ∈ S <;> simp [h]
  · refine Subset.antisymm (fun x hx ↦ ?_) ?_
    · rcases hS hx with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨p, Or.inl hx, by simp [hx]⟩
      · have : ¬ ω p ∈ S := fun h ↦ hS' _ hx (by rwa [neg_neg])
        exact ⟨p, Or.inr hx, by simp [this]⟩
    · rintro _ ⟨p, hp | hp, rfl⟩
      · simp [hp]
      · by_cases h : ω p ∈ S <;> simp [h, hp]
  · intro p _ q _ h
    by_cases hp : ω p ∈ S <;> by_cases hq : ω q ∈ S <;> simp only [hp, hq, ite_true, ite_false] at h
    · exact hinj h
    · exact absurd h (hneg p q)
    · exact absurd h.symm (hneg q p)
    · exact hinj (neg_injective h)

omit [Module ℝ E] in
/-- **Counting.** For a signed prism set `S` (points `±ω p`, at most one of each antipodal pair),
with `J` the matches met: `|J| ≤ |S| ≤ 2|J|`; `|S| = |J|` unless a match is doubled, in which case
`|J| < |S|`; three points leave a match unmet; and four points on two matches with a doubled match
are one point of each of the four pairs `(j, s)`, `(k, s)`. -/
private theorem signedPrism_card {ω : Fin 4 × Fin 2 → E} (hinj : Function.Injective ω)
    (hneg : ∀ x y, ω x ≠ -ω y) {S : Set E}
    (hS : S ⊆ range ω ∪ range (fun x ↦ -ω x)) (hS' : ∀ x ∈ S, -x ∉ S) :
    {j : Fin 4 | ∃ s, ω (j, s) ∈ S ∨ -ω (j, s) ∈ S}.ncard ≤ S.ncard ∧
    ((¬ ∃ j, (ω (j, 0) ∈ S ∨ -ω (j, 0) ∈ S) ∧ (ω (j, 1) ∈ S ∨ -ω (j, 1) ∈ S)) →
      S.ncard = {j : Fin 4 | ∃ s, ω (j, s) ∈ S ∨ -ω (j, s) ∈ S}.ncard) ∧
    ((∃ j, (ω (j, 0) ∈ S ∨ -ω (j, 0) ∈ S) ∧ (ω (j, 1) ∈ S ∨ -ω (j, 1) ∈ S)) →
      {j : Fin 4 | ∃ s, ω (j, s) ∈ S ∨ -ω (j, s) ∈ S}.ncard < S.ncard) ∧
    S.ncard ≤ 2 * {j : Fin 4 | ∃ s, ω (j, s) ∈ S ∨ -ω (j, s) ∈ S}.ncard ∧
    (S.ncard = 3 → ∃ j, ∀ s, ω (j, s) ∉ S ∧ -ω (j, s) ∉ S) ∧
    (4 ≤ S.ncard → (∃ j, (ω (j, 0) ∈ S ∨ -ω (j, 0) ∈ S) ∧ (ω (j, 1) ∈ S ∨ -ω (j, 1) ∈ S)) →
      {j : Fin 4 | ∃ s, ω (j, s) ∈ S ∨ -ω (j, s) ∈ S}.ncard = 2 →
      ∃ j k : Fin 4, j ≠ k ∧ ∃ x y x' y' : E, (x = ω (j, 0) ∨ x = -ω (j, 0)) ∧
        (y = ω (j, 1) ∨ y = -ω (j, 1)) ∧ (x' = ω (k, 0) ∨ x' = -ω (k, 0)) ∧
        (y' = ω (k, 1) ∨ y' = -ω (k, 1)) ∧ S = {x, y, x', y'}) := by
  classical
  obtain ⟨g, hg, hSg, hgi⟩ := exists_section hinj hneg hS hS'
  set T : Finset (Fin 4 × Fin 2) :=
    Finset.univ.filter (fun p ↦ ω p ∈ S ∨ -ω p ∈ S) with hT
  have hTc : (T : Set (Fin 4 × Fin 2)) = {p | ω p ∈ S ∨ -ω p ∈ S} := by
    ext p; simp [hT]
  have hScard : S.ncard = T.card := by
    rw [hSg, hgi.ncard_image, ← hTc, Set.ncard_coe_finset]
  have hJ : {j : Fin 4 | ∃ s, ω (j, s) ∈ S ∨ -ω (j, s) ∈ S} = ↑(T.image Prod.fst) := by
    ext j; simp [hT]
  have hJcard : {j : Fin 4 | ∃ s, ω (j, s) ∈ S ∨ -ω (j, s) ∈ S}.ncard = (T.image Prod.fst).card := by
    rw [hJ, Set.ncard_coe_finset]
  have hd : (∃ j, (ω (j, 0) ∈ S ∨ -ω (j, 0) ∈ S) ∧ (ω (j, 1) ∈ S ∨ -ω (j, 1) ∈ S)) ↔
      ∃ j, (j, (0 : Fin 2)) ∈ T ∧ (j, (1 : Fin 2)) ∈ T := by
    simp [hT]
  obtain ⟨h1, h2, h3, h4⟩ := comb_pairs_card T
  rw [hd, hScard, hJcard]
  refine ⟨h1, h2, h3, h4, fun h ↦ ?_, fun hS4 hdb hJ2 ↦ ?_⟩
  · obtain ⟨j, hj⟩ := comb_pairs_three T h
    refine ⟨j, fun s ↦ ?_⟩
    have := hj s
    simp [hT] at this
    exact this
  · obtain ⟨j, k, hjk, hTe⟩ := comb_pairs_four T hS4 hdb hJ2
    refine ⟨j, k, hjk, g (j, 0), g (j, 1), g (k, 0), g (k, 1), hg _, hg _, hg _, hg _, ?_⟩
    rw [hSg, ← hTc, hTe]
    simp [Set.image_insert_eq]

/-! ### (a) The rank of a signed prism set -/

open scoped Classical in
/-- **Lemma `lem:prism-rank` (a).** Under (T), with the forms `φ_j` of
`CentralAt.exists_ridgeForm_of_typeA_facet`, a set `S` of signed prism vertices `±a_j, ±b_j`
containing at most one point of each antipodal pair has
`dim span S = |J(S)| + δ(S)`, where `J(S)` is the set of matches met and `δ(S) = 1` if `S` doubles
a match (contains a point of `{±a_j}` and a point of `{±b_j}`), `δ(S) = 0` otherwise. -/
theorem CentralAt.finrank_span_signedPrism_of_typeA_facet [FiniteDimensional ℝ E]
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18)
    {F : Face P} (hF : F.rank = 5) (ρ : Fin 4 ⊕ Fin 2 ≃ {G : Face (F : Set E) // G.rank = 3 + 1})
    (ω : Fin 4 × Fin 2 ≃ extremePoints ℝ (F : Set E))
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j)
    (φ : Fin 4 → Module.Dual ℝ E)
    (hφ : ∀ j, (∀ i, i ≠ j → ∀ s, φ j (ω (i, s)) = 0) ∧ 0 < φ j (ω (j, 0)) ∧
      0 < φ j (ω (j, 1)))
    {S : Set E} (hS : S ⊆ range (fun x ↦ (ω x : E)) ∪ range (fun x ↦ -(ω x : E)))
    (hS' : ∀ x ∈ S, -x ∉ S) :
    finrank ℝ (Submodule.span ℝ S) =
      {j : Fin 4 | ∃ s, (ω (j, s) : E) ∈ S ∨ -(ω (j, s) : E) ∈ S}.ncard +
        (if ∃ j, ((ω (j, 0) : E) ∈ S ∨ -(ω (j, 0) : E) ∈ S) ∧
            ((ω (j, 1) : E) ∈ S ∨ -(ω (j, 1) : E) ∈ S) then 1 else 0) := by
  have hFi := (CentralAt.extremePoints_eq_of_typeA_facet hP hfull hc h5 hnH h243 hv hF ρ ω hρω).1
  have hinj : Function.Injective (fun x ↦ (ω x : E)) := Subtype.val_injective.comp ω.injective
  obtain ⟨hc1, hc2, hc3, hc4, -, -⟩ := signedPrism_card hinj hFi hS hS'
  obtain ⟨-, hker1, hker⟩ := CentralAt.ker_pi_ridgeForms_of_typeA_facet hP hfull hc h5 hnH h243 hv
    hF ρ ω hρω φ hφ
  have hSfin : S.Finite := (Set.finite_range _ |>.union (Set.finite_range _)).subset hS
  have hpos : ∀ j s, 0 < φ j (ω (j, s)) := by
    intro j s
    fin_cases s
    exacts [(hφ j).2.1, (hφ j).2.2]
  have hΦ : ∀ j s x, (x = (ω (j, s) : E) ∨ x = -(ω (j, s) : E)) →
      LinearMap.pi φ x = φ j x • (Pi.single j 1 : Fin 4 → ℝ) ∧ φ j x ≠ 0 := by
    intro j s x hx
    have h0 : ∀ i, i ≠ j → φ i x = 0 := by
      intro i hi
      rcases hx with rfl | rfl
      · exact (hφ i).1 j (Ne.symm hi) s
      · rw [map_neg, (hφ i).1 j (Ne.symm hi) s, neg_zero]
    refine ⟨?_, ?_⟩
    · funext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [LinearMap.pi_apply, h0 i hi, Pi.single_eq_of_ne hi]
    · rcases hx with rfl | rfl
      · exact (hpos j s).ne'
      · rw [map_neg]; exact neg_ne_zero.2 (hpos j s).ne'
  set J : Set (Fin 4) := {j : Fin 4 | ∃ s, (ω (j, s) : E) ∈ S ∨ -(ω (j, s) : E) ∈ S} with hJdef
  have hmap : Submodule.map (LinearMap.pi φ) (Submodule.span ℝ S) =
      Submodule.span ℝ (Set.range (fun j : J ↦ (Pi.single (j : Fin 4) (1 : ℝ) : Fin 4 → ℝ))) := by
    rw [Submodule.map_span]
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      rcases hS hx with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · obtain ⟨h1, -⟩ := hΦ p.1 p.2 _ (Or.inl rfl)
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p.1, p.2, Or.inl hx⟩, rfl⟩)
      · obtain ⟨h1, -⟩ := hΦ p.1 p.2 _ (Or.inr rfl)
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p.1, p.2, Or.inr hx⟩, rfl⟩)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨j, s, hs⟩, rfl⟩
      obtain ⟨x, hxS, hx⟩ : ∃ x ∈ S, x = (ω (j, s) : E) ∨ x = -(ω (j, s) : E) := by
        rcases hs with h | h
        exacts [⟨_, h, Or.inl rfl⟩, ⟨_, h, Or.inr rfl⟩]
      obtain ⟨h1, h2⟩ := hΦ j s x hx
      have : (Pi.single j 1 : Fin 4 → ℝ) = (φ j x)⁻¹ • LinearMap.pi φ x := by
        rw [h1, smul_smul, inv_mul_cancel₀ h2, one_smul]
      show (Pi.single j 1 : Fin 4 → ℝ) ∈ _
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hxS, rfl⟩)
  have hJrank : finrank ℝ (Submodule.map (LinearMap.pi φ) (Submodule.span ℝ S)) = J.ncard := by
    have hli : LinearIndependent ℝ (fun j : J ↦ (Pi.single (j : Fin 4) (1 : ℝ) : Fin 4 → ℝ)) :=
      (Pi.linearIndependent_single_one (Fin 4) ℝ).comp _ Subtype.val_injective
    rw [hmap, finrank_span_eq_card hli, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hmapLe := Submodule.finrank_map_le (LinearMap.pi φ) (Submodule.span ℝ S)
  by_cases hd : ∃ j, ((ω (j, 0) : E) ∈ S ∨ -(ω (j, 0) : E) ∈ S) ∧
      ((ω (j, 1) : E) ∈ S ∨ -(ω (j, 1) : E) ∈ S)
  · simp only [hd, ↓reduceIte]
    obtain ⟨j, hj0, hj1⟩ := hd
    have hmem : ∀ s, ((ω (j, s) : E) ∈ S ∨ -(ω (j, s) : E) ∈ S) →
        (ω (j, s) : E) ∈ Submodule.span ℝ S := by
      intro s h
      rcases h with h | h
      · exact Submodule.subset_span h
      · simpa using Submodule.neg_mem _ (Submodule.subset_span h)
    have hW : LinearMap.ker (LinearMap.pi φ) ≤ Submodule.span ℝ S := by
      rw [(hker j).2, Submodule.span_singleton_le_iff_mem]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hmem 0 hj0))
        (Submodule.smul_mem _ _ (hmem 1 hj1))
    have hrn := LinearMap.finrank_range_add_finrank_ker
      ((LinearMap.pi φ).domRestrict (Submodule.span ℝ S))
    have hk : finrank ℝ (LinearMap.ker ((LinearMap.pi φ).domRestrict (Submodule.span ℝ S))) = 1 := by
      rw [LinearMap.domRestrict, LinearMap.ker_comp,
        (Submodule.comapSubtypeEquivOfLe hW).finrank_eq, hker1]
    rw [LinearMap.range_domRestrict, hJrank, hk] at hrn
    omega
  · simp only [hd, ↓reduceIte, add_zero]
    refine le_antisymm ?_ (hJrank ▸ hmapLe)
    exact (finrank_span_le_ncard S hSfin).trans (hc2 hd).le

/-! ### (a') Three signed prism vertices -/

/-- **Lemma `lem:prism-rank` (a'), (a) for three points.** Under (T), a set `S` of three signed
prism vertices, at most one from each antipodal pair, is linearly independent
(`dim span S = 3`), and some form `φ_j` vanishes on `S`, hence on `span S`. -/
theorem CentralAt.finrank_span_eq_three_of_typeA_facet [FiniteDimensional ℝ E]
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18)
    {F : Face P} (hF : F.rank = 5) (ρ : Fin 4 ⊕ Fin 2 ≃ {G : Face (F : Set E) // G.rank = 3 + 1})
    (ω : Fin 4 × Fin 2 ≃ extremePoints ℝ (F : Set E))
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j)
    (φ : Fin 4 → Module.Dual ℝ E)
    (hφ : ∀ j, (∀ i, i ≠ j → ∀ s, φ j (ω (i, s)) = 0) ∧ 0 < φ j (ω (j, 0)) ∧
      0 < φ j (ω (j, 1)))
    {S : Set E} (hS : S ⊆ range (fun x ↦ (ω x : E)) ∪ range (fun x ↦ -(ω x : E)))
    (hS' : ∀ x ∈ S, -x ∉ S) (h3 : S.ncard = 3) :
    finrank ℝ (Submodule.span ℝ S) = 3 ∧ ∃ j, ∀ x ∈ S, φ j x = 0 := by
  classical
  have hFi := (CentralAt.extremePoints_eq_of_typeA_facet hP hfull hc h5 hnH h243 hv hF ρ ω hρω).1
  have hinj : Function.Injective (fun x ↦ (ω x : E)) := Subtype.val_injective.comp ω.injective
  obtain ⟨-, hc2, hc3, hc4, hc5, -⟩ := signedPrism_card hinj hFi hS hS'
  have ha := CentralAt.finrank_span_signedPrism_of_typeA_facet hP hfull hc h5 hnH h243 hv hF ρ ω
    hρω φ hφ hS hS'
  refine ⟨?_, ?_⟩
  · by_cases hd : ∃ j, ((ω (j, 0) : E) ∈ S ∨ -(ω (j, 0) : E) ∈ S) ∧
        ((ω (j, 1) : E) ∈ S ∨ -(ω (j, 1) : E) ∈ S)
    · simp only [hd, ↓reduceIte] at ha
      have := hc3 hd
      omega
    · simp only [hd, ↓reduceIte, add_zero] at ha
      have := hc2 hd
      omega
  · obtain ⟨j, hj⟩ := hc5 h3
    refine ⟨j, fun x hx ↦ ?_⟩
    rcases hS hx with ⟨⟨i, s⟩, rfl⟩ | ⟨⟨i, s⟩, rfl⟩
    · have hne : i ≠ j := by
        rintro rfl
        exact (hj s).1 hx
      exact (hφ j).1 i hne s
    · have hne : i ≠ j := by
        rintro rfl
        exact (hj s).2 hx
      rw [map_neg, (hφ j).1 i hne s, neg_zero]

/-! ### (b), (c) Two-faces -/

/-- A face of rank different from `6` (the rank of `P` itself) of a full-dimensional polytope in a
space of dimension `5` is proper. -/
private theorem coe_ne_of_rank_ne_six (hP : PolytopeSet P) (hfull : FullDim P)
    (h5 : finrank ℝ E = 5) {F : Face P} (hF : F.rank ≠ 6) : (F : Set E) ≠ P := by
  intro h
  have htop := Face.rank_mk_self hP hfull.nonempty
  have hrk : F.rank = (⟨P, IsFaceOf.self hP.convex⟩ : Face P).rank := by
    rcases F with ⟨c, hcF⟩
    change c = P at h
    subst h
    rfl
  rw [hrk, htop, hfull.finrank_vectorSpan_eq_five h5] at hF
  exact hF rfl

/-- **Lemma `lem:prism-rank` (b), (c).** Under (T), with a vertex `c` of `P` such that `c, -c ∉ F`
and the forms `φ_j` of `CentralAt.exists_ridgeForm_of_typeA_facet`: a two-face `C` (a face of rank
`3`) with at least four vertices contains neither `c` nor `-c`, and its vertices are
`±a_j, ±b_j, ±a_k, ±b_k` for some `j ≠ k`, one from each of the four antipodal pairs: a
quadrilateral on the two matches `j`, `k`. -/
theorem CentralAt.twoFace_spec_of_typeA_facet [FiniteDimensional ℝ E]
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18)
    {F : Face P} (hF : F.rank = 5) (ρ : Fin 4 ⊕ Fin 2 ≃ {G : Face (F : Set E) // G.rank = 3 + 1})
    (ω : Fin 4 × Fin 2 ≃ extremePoints ℝ (F : Set E))
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j)
    {c : E} (hcP : c ∈ extremePoints ℝ P) (hcF : c ∉ (F : Set E)) (hcF' : -c ∉ (F : Set E))
    (φ : Fin 4 → Module.Dual ℝ E)
    (hφ : ∀ j, (∀ i, i ≠ j → ∀ s, φ j (ω (i, s)) = 0) ∧ 0 < φ j (ω (j, 0)) ∧
      0 < φ j (ω (j, 1)) ∧ φ j c ≠ 0)
    (C : Face P) (hC : C.rank = 3) (h4 : 4 ≤ (extremePoints ℝ (C : Set E)).ncard) :
    c ∉ (C : Set E) ∧ -c ∉ (C : Set E) ∧
      ∃ j k : Fin 4, j ≠ k ∧ ∃ x y x' y' : E, (x = (ω (j, 0) : E) ∨ x = -(ω (j, 0) : E)) ∧
        (y = (ω (j, 1) : E) ∨ y = -(ω (j, 1) : E)) ∧ (x' = (ω (k, 0) : E) ∨ x' = -(ω (k, 0) : E)) ∧
        (y' = (ω (k, 1) : E) ∨ y' = -(ω (k, 1) : E)) ∧
        extremePoints ℝ (C : Set E) = {x, y, x', y'} := by
  classical
  obtain ⟨hFi, c', -, -, -, hvert⟩ :=
    CentralAt.extremePoints_eq_of_typeA_facet hP hfull hc h5 hnH h243 hv hF ρ ω hρω
  have hinj : Function.Injective (fun x ↦ (ω x : E)) := Subtype.val_injective.comp ω.injective
  have hφ' : ∀ j, (∀ i, i ≠ j → ∀ s, φ j (ω (i, s)) = 0) ∧ 0 < φ j (ω (j, 0)) ∧
      0 < φ j (ω (j, 1)) := fun j ↦ ⟨(hφ j).1, (hφ j).2.1, (hφ j).2.2.1⟩
  -- the vertices of `P`
  have hcc' : c' = c ∨ c' = -c := by
    have hc1 := hcP
    rw [hvert] at hc1
    rcases hc1 with (⟨p, hp⟩ | ⟨p, hp⟩) | h | h
    · exact absurd (hp ▸ extremePoints_subset (ω p).2) hcF
    · refine absurd ?_ hcF'
      rw [← hp, neg_neg]
      exact extremePoints_subset (ω p).2
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])
  have hcases : ∀ x ∈ extremePoints ℝ P, x ∈ range (fun p ↦ (ω p : E)) ∪
      range (fun p ↦ -(ω p : E)) ∨ x = c ∨ x = -c := by
    intro x hx
    rw [hvert] at hx
    rcases hx with hx | rfl | rfl
    · exact Or.inl hx
    · rcases hcc' with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rcases hcc' with h | h
      · exact Or.inr (Or.inr (by rw [h]))
      · exact Or.inr (Or.inl (by rw [h, neg_neg]))
  have hneg : ∀ x ∈ extremePoints ℝ P, -x ∈ extremePoints ℝ P := fun x hx ↦ by
    have h : -x ∈ -extremePoints ℝ P := Set.neg_mem_neg.2 hx
    rwa [hc.neg_extremePoints] at h
  -- the two-face
  have hCP : (C : Set E) ≠ P := coe_ne_of_rank_ne_six hP hfull h5 (by rw [hC]; omega)
  have hCne : (C : Set E).Nonempty := C.nonempty_of_rank_eq_add_one (k := 2) hC
  have hCpoly : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hP
  have hCV := C.isFaceOf.extremePoints_eq
  have hVC : ∀ x ∈ extremePoints ℝ (C : Set E), x ∈ (C : Set E) ∧ x ∈ extremePoints ℝ P :=
    fun x hx ↦ hCV.subset hx
  have hCV' : ∀ x ∈ (C : Set E), x ∈ extremePoints ℝ P → x ∈ extremePoints ℝ (C : Set E) :=
    fun x hx hx' ↦ hCV.superset ⟨hx, hx'⟩
  have hVfin : (extremePoints ℝ (C : Set E)).Finite :=
    hP.extremePoints_finite.subset fun x hx ↦ (hVC x hx).2
  have hnegC : ∀ x ∈ (C : Set E), -x ∉ (C : Set E) := fun x hx ↦
    hc.neg_notMem_of_mem C.isFaceOf hCP hx
  have hspanC : finrank ℝ (Submodule.span ℝ (C : Set E)) = 3 := by
    have h1 : finrank ℝ (Submodule.span ℝ (C : Set E)) =
        finrank ℝ (vectorSpan ℝ (C : Set E)) + 1 :=
      CentralAt.finrank_span_eq_finrank_vectorSpan_add_one hP hfull hc C.isFaceOf hCne hCP
    rw [h1, C.finrank_vectorSpan_of_rank_eq_add_one (k := 2) hC]
  have hnc : ¬ (c ∈ (C : Set E) ∨ -c ∈ (C : Set E)) := by
    intro hz
    obtain ⟨z, hzC, hzc⟩ : ∃ z ∈ (C : Set E), z = c ∨ z = -c := by
      rcases hz with h | h
      exacts [⟨c, h, Or.inl rfl⟩, ⟨-c, h, Or.inr rfl⟩]
    have hzP : z ∈ extremePoints ℝ P := by
      rcases hzc with rfl | rfl
      exacts [hcP, hneg _ hcP]
    have hzV : z ∈ extremePoints ℝ (C : Set E) := hCV' z hzC hzP
    have hcard : 3 ≤ (extremePoints ℝ (C : Set E) \ {z}).ncard := by
      rw [Set.ncard_sdiff_singleton_of_mem hzV]
      omega
    obtain ⟨T, hTsub, hT3⟩ := Set.exists_subset_card_eq hcard
    have hTC : ∀ x ∈ T, x ∈ (C : Set E) ∧ x ∈ extremePoints ℝ P ∧ x ≠ z := fun x hx ↦
      ⟨(hVC x (hTsub hx).1).1, (hVC x (hTsub hx).1).2, (hTsub hx).2⟩
    have hTS : T ⊆ range (fun p ↦ (ω p : E)) ∪ range (fun p ↦ -(ω p : E)) := by
      intro x hx
      obtain ⟨hxC, hxP, hxz⟩ := hTC x hx
      rcases hcases x hxP with h | h | h
      · exact h
      · exfalso
        rcases hzc with hz | hz
        · exact hxz (h.trans hz.symm)
        · exact hnegC z hzC (by rw [hz, neg_neg, ← h]; exact hxC)
      · exfalso
        rcases hzc with hz | hz
        · exact hnegC z hzC (by rw [hz, ← h]; exact hxC)
        · exact hxz (h.trans hz.symm)
    have hTS' : ∀ x ∈ T, -x ∉ T := fun x hx hx' ↦ hnegC x (hTC x hx).1 (hTC _ hx').1
    obtain ⟨h3, j, hj⟩ := CentralAt.finrank_span_eq_three_of_typeA_facet hP hfull hc h5 hnH h243 hv hF
      ρ ω hρω φ hφ' hTS hTS' hT3
    have hφz : φ j z ≠ 0 := by
      rcases hzc with rfl | rfl
      · exact (hφ j).2.2.2
      · rw [map_neg]; exact neg_ne_zero.2 (hφ j).2.2.2
    have hzT : z ∉ Submodule.span ℝ T := fun h ↦ by
      have hle : Submodule.span ℝ T ≤ LinearMap.ker (φ j) :=
        Submodule.span_le.2 fun x hx ↦ LinearMap.mem_ker.2 (hj x hx)
      exact hφz (LinearMap.mem_ker.1 (hle h))
    have hlt : Submodule.span ℝ T < Submodule.span ℝ (insert z T) :=
      lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) fun h ↦ hzT (by
        rw [h]; exact Submodule.subset_span (Set.mem_insert _ _))
    have hle : Submodule.span ℝ (insert z T) ≤ Submodule.span ℝ (C : Set E) :=
      Submodule.span_le.2 (Set.insert_subset (Submodule.subset_span hzC) fun x hx ↦
        Submodule.subset_span (hTC x hx).1)
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := Submodule.finrank_mono hle
    omega
  have hcC : c ∉ (C : Set E) ∧ -c ∉ (C : Set E) :=
    ⟨fun h ↦ hnc (Or.inl h), fun h ↦ hnc (Or.inr h)⟩
  refine ⟨hcC.1, hcC.2, ?_⟩
  have hS : extremePoints ℝ (C : Set E) ⊆
      range (fun p ↦ (ω p : E)) ∪ range (fun p ↦ -(ω p : E)) := by
    intro x hx
    obtain ⟨hxC, hxP⟩ := hVC x hx
    rcases hcases x hxP with h | h | h
    · exact h
    · exact absurd (Or.inl (h ▸ hxC)) hnc
    · exact absurd (Or.inr (h ▸ hxC)) hnc
  have hS' : ∀ x ∈ extremePoints ℝ (C : Set E), -x ∉ extremePoints ℝ (C : Set E) :=
    fun x hx hx' ↦ hnegC x (hVC x hx).1 (hVC _ hx').1
  have hspanS : Submodule.span ℝ (C : Set E) = Submodule.span ℝ (extremePoints ℝ (C : Set E)) := by
    refine le_antisymm (Submodule.span_le.2 fun x hx ↦ ?_) (Submodule.span_mono extremePoints_subset)
    rw [← hCpoly.convexHull_extremePoints] at hx
    exact convexHull_min Submodule.subset_span (Submodule.span ℝ _).convex hx
  have ha := CentralAt.finrank_span_signedPrism_of_typeA_facet hP hfull hc h5 hnH h243 hv hF ρ ω hρω
    φ hφ' hS hS'
  rw [← hspanS, hspanC] at ha
  obtain ⟨-, hc2, hc3, hc4, -, hc6⟩ := signedPrism_card hinj hFi hS hS'
  by_cases hd : ∃ j, ((ω (j, 0) : E) ∈ extremePoints ℝ (C : Set E) ∨
        -(ω (j, 0) : E) ∈ extremePoints ℝ (C : Set E)) ∧
      ((ω (j, 1) : E) ∈ extremePoints ℝ (C : Set E) ∨ -(ω (j, 1) : E) ∈ extremePoints ℝ (C : Set E))
  · simp only [hd, ↓reduceIte] at ha
    obtain ⟨j, k, hjk, x, y, x', y', hx, hy, hx', hy', hSeq⟩ := hc6 h4 hd (by omega)
    exact ⟨j, k, hjk, x, y, x', y', hx, hy, hx', hy', hSeq⟩
  · simp only [hd, ↓reduceIte, add_zero] at ha
    have := hc2 hd
    omega

/-! ### (d) The excess of the two-faces -/

/-- **Lemma `lem:prism-rank` (c), last sentence.** Under (T), with a vertex `c` of `P` such that
`c, -c ∉ F` and the forms `φ_j` of `CentralAt.exists_ridgeForm_of_typeA_facet`, every two-face of
`P` has at most four vertices, so is a triangle or a quadrilateral, and the two-face excess `D(P)`
(`twoFaceExcess P`) equals the number of quadrilateral two-faces `squareCount P`. -/
theorem CentralAt.twoFaceExcess_eq_squareCount_of_typeA_facet [FiniteDimensional ℝ E]
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hnH : ¬ Hanner P) (h243 : faceCount P ≤ 243) (hv : (extremePoints ℝ P).ncard = 18)
    {F : Face P} (hF : F.rank = 5) (ρ : Fin 4 ⊕ Fin 2 ≃ {G : Face (F : Set E) // G.rank = 3 + 1})
    (ω : Fin 4 × Fin 2 ≃ extremePoints ℝ (F : Set E))
    (hρω : ∀ i j k, (ω (i, j) : E) ∉ ((ρ k : Face (F : Set E)) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j)
    {c : E} (hcP : c ∈ extremePoints ℝ P) (hcF : c ∉ (F : Set E)) (hcF' : -c ∉ (F : Set E))
    (φ : Fin 4 → Module.Dual ℝ E)
    (hφ : ∀ j, (∀ i, i ≠ j → ∀ s, φ j (ω (i, s)) = 0) ∧ 0 < φ j (ω (j, 0)) ∧
      0 < φ j (ω (j, 1)) ∧ φ j c ≠ 0) :
    (∀ C : Face P, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard ≤ 4) ∧
      twoFaceExcess P = squareCount P := by
  have h : ∀ C : Face P, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard ≤ 4 := by
    intro C hC
    by_contra hlt
    obtain ⟨-, -, j, k, -, x, y, x', y', -, -, -, -, hext⟩ :=
      CentralAt.twoFace_spec_of_typeA_facet hP hfull hc h5 hnH h243 hv hF ρ ω hρω hcP hcF hcF' φ
        hφ C hC (by omega)
    rw [hext] at hlt
    have h1 := Set.ncard_insert_le x ({y, x', y'} : Set E)
    have h2 := Set.ncard_insert_le y ({x', y'} : Set E)
    have h3 := Set.ncard_insert_le x' ({y'} : Set E)
    have h4 := Set.ncard_singleton y'
    omega
  exact ⟨h, by rw [PolytopeSet.twoFaceExcess_eq_squareCount_add_polygonExcess hP,
    PolytopeSet.polygonExcess_eq_zero h, add_zero]⟩

end KalaiD5
