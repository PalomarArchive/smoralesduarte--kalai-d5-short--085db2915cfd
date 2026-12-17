module

public import KalaiD5.Short.TwentyNonsimple
public import KalaiD5.Short.RidgeExcess
public import KalaiD5.Short.Basic

@[expose] public section

/-!
# Three nonsimple facet pairs at unit charge; `0 < U ≤ 2` forces one pair

Blueprint nodes `lem:twenty-three-pairs` and `lem:twenty-nonsimple` (parts (d), (e)); manuscript
`kalai_d5_reduced.tex` L305–L307.

Standing hypotheses (H): `E` is a real vector space with `finrank ℝ E = 5`, `P ⊆ E` is a
full-dimensional polytope centred at `0`, not Hanner, with `s(P) ≤ 243`; moreover `f₀(P) ≤ 20`.
Write `u` for `charge`, `U = ∑ᶠ π, pairCharge π` over `AntipodalPairs P 5` and `U°` for the same sum
over `AntipodalPairs (polar P) 5`.

* `CentralAt.exists_three_pairs_charge_pos_of_charge_eq_one` (`lem:twenty-three-pairs`): a facet `F`
  with `u(F) = 1` lies in three distinct antipodal facet pairs, the first one being `{F, -F}`, all
  with positive charge;
* `CentralAt.charge_spec_of_finsum_pairCharge_le_two` (`lem:twenty-nonsimple` (d)): if `0 < U ≤ 2`,
  no facet has `u = 1`, `U = 2`, and exactly one antipodal facet pair has nonzero charge, namely `2`;
* `CentralAt.ridges_simple_of_finsum_pairCharge_le_two` (`lem:twenty-nonsimple` (e)): if
  `0 < U ≤ 2`, every ridge is simple (`ε = 0`) and `U° = 4`.

The auxiliary `CentralAt.exists_other_facet_of_ridgeMoment_pos` records the facet `Gᵢ ≠ F, -F` of
positive charge across a nonsimple ridge of `F`.

No new definitions.
-/

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- **The other facet across a nonsimple ridge.** Let `A` be a ridge of `P` (rank `4`) with positive
ridge moment, lying in a facet `F`. Then `A` lies in a facet `G ≠ F` with `G ≠ -F` (as sets) and
`0 < u(G)`. -/
theorem CentralAt.exists_other_facet_of_ridgeMoment_pos (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) {F : Face P} (hF : F.rank = 5) {A : Face P}
    (hA : A.rank = 4) (hAF : A ≤ F)
    (hε : 0 < 2 * ((Nat.card {L : Face (A : Set E) // L.rank = 3} : ℤ) - 4) -
      (((extremePoints ℝ (A : Set E)).ncard : ℤ) - 4)) :
    ∃ G : Face P, G.rank = 5 ∧ A ≤ G ∧ G ≠ F ∧ (G : Set E) ≠ -(F : Set E) ∧
      0 < charge (G : Set E) := by
  have hd := hfull.finrank_vectorSpan_eq_five h5
  have hAne : (A : Set E).Nonempty := A.nonempty_of_rank_eq_add_one (k := 3) hA
  have key : ∀ G : Face P, A ≤ G → G.rank = 5 → G ≠ F →
      ∃ G : Face P, G.rank = 5 ∧ A ≤ G ∧ G ≠ F ∧ (G : Set E) ≠ -(F : Set E) ∧
        0 < charge (G : Set E) := by
    intro G hAG hG hne
    refine ⟨G, hG, hAG, hne, ?_, ?_⟩
    · intro hneg
      have hFP := F.coe_ne_of_rank_eq_finrank (by rw [hF, hd]) (by omega)
      have hcap := hc.inter_neg_eq_empty F.isFaceOf hFP
      obtain ⟨x, hx⟩ := hAne
      have hxF : x ∈ (F : Set E) := hAF hx
      have hxG : x ∈ (G : Set E) := hAG hx
      rw [hneg] at hxG
      exact (eq_empty_iff_forall_notMem.1 hcap) x ⟨hxF, hxG⟩
    · exact (G.isFaceOf.polytopeSet hP).charge_pos_of_ridgeMoment_pos
        (G.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hG)
        (G.faceEquivLE.symm ⟨A, hAG⟩)
        (by rw [← Face.rank_faceEquivLE G, Equiv.apply_symm_apply]; exact hA) hε
  have h2 := hP.natCard_facets_ge_ridge (k := 3) (by rw [hd]) A hA
  obtain ⟨x, y, hxy, huniv⟩ := Nat.card_eq_two_iff.1 h2
  have hmem : (⟨F, hAF, hF⟩ : {F : Face P // A ≤ F ∧ F.rank = 3 + 2}) ∈ ({x, y} : Set _) :=
    huniv ▸ mem_univ _
  rcases hmem with h | h
  · refine key y.1 y.2.1 y.2.2 fun hyF ↦ hxy ?_
    apply Subtype.ext
    rw [← h]
    exact hyF.symm
  · have h' : y.1 = F := (Set.mem_singleton_iff.1 h).symm ▸ rfl
    refine key x.1 x.2.1 x.2.2 fun hxF ↦ hxy ?_
    apply Subtype.ext
    rw [h', hxF]

/-- Two distinct antipodal facet pairs: if `y ≠ x` and `y ≠ -x` as sets, the classes differ. -/
private theorem mk_ne_mk {k : ℕ} {x y : {G : Face P // G.rank = k}}
    (h1 : ((y : Face P) : Set E) ≠ (x : Face P)) (h2 : ((y : Face P) : Set E) ≠ -(x : Face P)) :
    Quotient.mk (antipodalSetoid P k) x ≠ Quotient.mk (antipodalSetoid P k) y :=
  fun h ↦ (Quotient.exact h).elim h1 h2

/-- A facet `G ≠ F` of a polytope, containing the two distinct ridges `A₁ ≠ A₂` of `F`, cannot
exist: `F ∩ G` is a face of `P` of rank `< 5` containing both. -/
private theorem ridges_eq_of_le_inter (hP : PolytopeSet P) {F G A₁ A₂ : Face P}
    (hF : F.rank = 5) (hG : G.rank = 5) (hne : G ≠ F) (h₁ : A₁.rank = 4) (h₂ : A₂.rank = 4)
    (hF₁ : A₁ ≤ F) (hF₂ : A₂ ≤ F) (hG₁ : A₁ ≤ G) (hG₂ : A₂ ≤ G) : A₁ = A₂ := by
  let K : Face P := ⟨(F : Set E) ∩ G, F.isFaceOf.inter G.isFaceOf⟩
  have hKF : K ≤ F := fun _ hx ↦ hx.1
  have hKlt : K < F := by
    refine lt_of_le_of_ne hKF fun hKeq ↦ ?_
    have hFG : F ≤ G := fun x hx ↦ by
      have : x ∈ (K : Set E) := by rw [hKeq]; exact hx
      exact this.2
    rcases lt_or_eq_of_le hFG with hlt | heq
    · have := Face.rank_strictMono hP hlt
      omega
    · exact hne heq.symm
  have hKr : K.rank < 5 := hF ▸ Face.rank_strictMono hP hKlt
  have hA₁K : A₁ ≤ K := fun _ hx ↦ ⟨hF₁ hx, hG₁ hx⟩
  have hA₂K : A₂ ≤ K := fun _ hx ↦ ⟨hF₂ hx, hG₂ hx⟩
  have e₁ : A₁ = K := by
    rcases lt_or_eq_of_le hA₁K with hlt | heq
    · have := Face.rank_strictMono hP hlt
      omega
    · exact heq
  have e₂ : A₂ = K := by
    rcases lt_or_eq_of_le hA₂K with hlt | heq
    · have := Face.rank_strictMono hP hlt
      omega
    · exact heq
  rw [e₁, e₂]

/-- **Three nonsimple facet pairs at unit charge** (`lem:twenty-three-pairs`). Under (H) with
`f₀ ≤ 20`, a facet `F` of `P` with `u(F) = 1` lies in three pairwise distinct antipodal facet pairs
`π 0 = {F, -F}`, `π 1`, `π 2`, each of positive charge. -/
theorem CentralAt.exists_three_pairs_charge_pos_of_charge_eq_one (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) (h20 : (extremePoints ℝ P).ncard ≤ 20) {F : Face P}
    (hF : F.rank = 5) (hu : charge (F : Set E) = 1) :
    ∃ π : Fin 3 → AntipodalPairs P 5, Function.Injective π ∧
      π 0 = Quotient.mk (antipodalSetoid P 5) ⟨F, hF⟩ ∧ ∀ t, 0 < pairCharge (π t) := by
  have hd := hfull.finrank_vectorSpan_eq_five h5
  obtain ⟨R, R', hR, hR', hRR', hε, hε', hinter⟩ :=
    hc.exists_nonsimple_ridges_inter_nonempty_of_charge_eq_one hP hfull h5 hnH h243 h20 hF hu
  -- the two ridges of `P`
  let A₁ : Face P := (F.faceEquivLE R).1
  let A₂ : Face P := (F.faceEquivLE R').1
  have hA₁r : A₁.rank = 4 := hR
  have hA₂r : A₂.rank = 4 := hR'
  have hA₁F : A₁ ≤ F := (F.faceEquivLE R).2
  have hA₂F : A₂ ≤ F := (F.faceEquivLE R').2
  have hA₁₂ : A₁ ≠ A₂ := fun h ↦ hRR' ((F.faceEquivLE).injective (Subtype.ext h))
  obtain ⟨G₁, hG₁, hAG₁, hG₁F, hG₁nF, hG₁u⟩ :=
    hc.exists_other_facet_of_ridgeMoment_pos hP hfull h5 hF hA₁r hA₁F hε
  obtain ⟨G₂, hG₂, hAG₂, hG₂F, hG₂nF, hG₂u⟩ :=
    hc.exists_other_facet_of_ridgeMoment_pos hP hfull h5 hF hA₂r hA₂F hε'
  -- `G₁ ≠ G₂`
  have hG₁₂ : G₂ ≠ G₁ := by
    intro h
    subst h
    exact hA₁₂ (ridges_eq_of_le_inter hP hF hG₂ hG₂F hA₁r hA₂r hA₁F hA₂F hAG₁ hAG₂)
  -- `G₁ ≠ -G₂`
  have hG₁n₂ : (G₁ : Set E) ≠ -(G₂ : Set E) := by
    intro h
    obtain ⟨x, hx₁, hx₂⟩ := hinter
    have hG₂P := G₂.coe_ne_of_rank_eq_finrank (by rw [hG₂, hd]) (by omega)
    have hcap := hc.inter_neg_eq_empty G₂.isFaceOf hG₂P
    have hxG₁ : x ∈ (G₁ : Set E) := hAG₁ hx₁
    have hxG₂ : x ∈ (G₂ : Set E) := hAG₂ hx₂
    rw [h] at hxG₁
    exact (eq_empty_iff_forall_notMem.1 hcap) x ⟨hxG₂, hxG₁⟩
  have hG₂n₁ : (G₂ : Set E) ≠ -(G₁ : Set E) := by
    intro h
    apply hG₁n₂
    rw [h, neg_neg]
  let v : Fin 3 → {G : Face P // G.rank = 5} := ![⟨F, hF⟩, ⟨G₁, hG₁⟩, ⟨G₂, hG₂⟩]
  have hFG₁ : ((G₁ : Face P) : Set E) ≠ F := fun h ↦ hG₁F (SetLike.coe_injective h)
  have hFG₂ : ((G₂ : Face P) : Set E) ≠ F := fun h ↦ hG₂F (SetLike.coe_injective h)
  have hG₁G₂ : ((G₂ : Face P) : Set E) ≠ G₁ := fun h ↦ hG₁₂ (SetLike.coe_injective h)
  have n01 := mk_ne_mk (x := ⟨F, hF⟩) (y := ⟨G₁, hG₁⟩) hFG₁ hG₁nF
  have n02 := mk_ne_mk (x := ⟨F, hF⟩) (y := ⟨G₂, hG₂⟩) hFG₂ hG₂nF
  have n12 := mk_ne_mk (x := ⟨G₁, hG₁⟩) (y := ⟨G₂, hG₂⟩) hG₁G₂ hG₂n₁
  refine ⟨fun t ↦ Quotient.mk (antipodalSetoid P 5) (v t), ?_, rfl, ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact absurd h n01
      | exact absurd h.symm n01
      | exact absurd h n02
      | exact absurd h.symm n02
      | exact absurd h n12
      | exact absurd h.symm n12
  · intro t
    fin_cases t
    · show 0 < charge (F : Set E)
      rw [hu]; exact one_pos
    · exact hG₁u
    · exact hG₂u

/-- Every antipodal pair of facets has nonnegative charge. -/
private theorem pairCharge_nonneg (hP : PolytopeSet P) (π : AntipodalPairs P 5) : 0 ≤ pairCharge π := by
  induction π using Quotient.inductionOn with
  | h G =>
    rw [pairCharge_eq_pairLift, pairLift_mk]
    exact (G.1.isFaceOf.polytopeSet hP).charge_nonneg_of_finrank_eq_four
      (G.1.finrank_vectorSpan_of_rank_eq_add_one (k := 4) G.2)

/-- **`0 < U ≤ 2` forces one pair with `u = 2`** (`lem:twenty-nonsimple` (d)). Under (H) with
`f₀ ≤ 20`: if `0 < U ≤ 2`, no facet has `u = 1`, `U = 2`, and exactly one antipodal facet pair
`π₀` has nonzero charge, which is `2`. -/
theorem CentralAt.charge_spec_of_finsum_pairCharge_le_two (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) (h20 : (extremePoints ℝ P).ncard ≤ 20)
    (hU0 : 0 < ∑ᶠ π : AntipodalPairs P 5, pairCharge π)
    (hU2 : ∑ᶠ π : AntipodalPairs P 5, pairCharge π ≤ 2) :
    (∀ F : Face P, F.rank = 5 → charge (F : Set E) ≠ 1) ∧
      ∑ᶠ π : AntipodalPairs P 5, pairCharge π = 2 ∧
      ∃ π₀ : AntipodalPairs P 5, pairCharge π₀ = 2 ∧ ∀ π, π ≠ π₀ → pairCharge π = 0 := by
  classical
  have hfin : Finite {G : Face P // G.rank = 5} := by
    have := hP.finite_face
    infer_instance
  have : Finite (AntipodalPairs P 5) := Quotient.finite _
  have := Fintype.ofFinite (AntipodalPairs P 5)
  have hnn := pairCharge_nonneg hP
  rw [finsum_eq_sum_of_fintype] at hU0 hU2 ⊢
  -- no facet has `u = 1`
  have hno : ∀ F : Face P, F.rank = 5 → charge (F : Set E) ≠ 1 := by
    intro F hF hu
    obtain ⟨π, hinj, -, hpos⟩ :=
      hc.exists_three_pairs_charge_pos_of_charge_eq_one hP hfull h5 hnH h243 h20 hF hu
    have hsub : Finset.univ.image π ⊆ (Finset.univ : Finset (AntipodalPairs P 5)) :=
      Finset.subset_univ _
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun π _ _ ↦ hnn π
    rw [Finset.sum_image fun a _ b _ h ↦ hinj h, Fin.sum_univ_three] at h1
    have := hpos 0
    have := hpos 1
    have := hpos 2
    omega
  refine ⟨hno, ?_⟩
  -- a pair with positive charge
  obtain ⟨π₀, -, hπ₀⟩ : ∃ π₀ ∈ (Finset.univ : Finset (AntipodalPairs P 5)), 0 < pairCharge π₀ := by
    by_contra hcon
    push Not at hcon
    have : ∑ π : AntipodalPairs P 5, pairCharge π ≤ 0 :=
      Finset.sum_nonpos fun π hπ ↦ hcon π hπ
    omega
  have hπ₀2 : 2 ≤ pairCharge π₀ := by
    induction π₀ using Quotient.inductionOn with
    | h G =>
      have := hno G.1 G.2
      change charge ((G.1 : Face P) : Set E) ≠ 1 at this
      rw [pairCharge_eq_pairLift, pairLift_mk] at hπ₀ ⊢
      omega
  have hsplit := Finset.add_sum_erase Finset.univ pairCharge (Finset.mem_univ π₀)
  have herase : 0 ≤ ∑ π ∈ Finset.univ.erase π₀, pairCharge π :=
    Finset.sum_nonneg fun π _ ↦ hnn π
  have hzero : ∑ π ∈ Finset.univ.erase π₀, pairCharge π = 0 := by omega
  refine ⟨by omega, π₀, by omega, fun π hπ ↦ ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun π _ ↦ hnn π).1 hzero π
    (Finset.mem_erase.2 ⟨hπ, Finset.mem_univ π⟩)

/-- **Ridges are simple and `U° = 4`** (`lem:twenty-nonsimple` (e)). Under (H) with `f₀ ≤ 20`: if
`0 < U ≤ 2`, every ridge `R` of `P` has `ε(R) = 2 (f₃(R) - 4) - (f₀(R) - 4) = 0`, and `U° = 4`. -/
theorem CentralAt.ridges_simple_of_finsum_pairCharge_le_two (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hnH : ¬ Hanner P)
    (h243 : faceCount P ≤ 243) (h20 : (extremePoints ℝ P).ncard ≤ 20)
    (hU0 : 0 < ∑ᶠ π : AntipodalPairs P 5, pairCharge π)
    (hU2 : ∑ᶠ π : AntipodalPairs P 5, pairCharge π ≤ 2) :
    (∀ R : Face P, R.rank = 4 →
      2 * ((Nat.card {L : Face (R : Set E) // L.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ (R : Set E)).ncard : ℤ) - 4) = 0) ∧
      ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π = 4 := by
  obtain ⟨-, hU, π₀, -, hπ₀⟩ :=
    hc.charge_spec_of_finsum_pairCharge_le_two hP hfull h5 hnH h243 h20 hU0 hU2
  have hiff := hc.finsum_pairCharge_polar_lt_two_mul_iff hP hfull h5
  have hle := hc.finsum_pairCharge_polar_le_two_mul hP hfull h5
  have hnone : ¬ ∃ R : Face P, R.rank = 4 ∧
      0 < 2 * ((Nat.card {L : Face (R : Set E) // L.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ (R : Set E)).ncard : ℤ) - 4) := by
    rintro ⟨R, hR, hpos⟩
    obtain ⟨F, F', hF, hF', -, -, hFF', hF'n, hu, hu'⟩ :=
      hc.exists_facets_charge_pos_of_ridgeMoment_pos hP hfull h5 R hR hpos
    have hmk : ∀ G : Face P, ∀ hG : G.rank = 5, 0 < charge (G : Set E) →
        Quotient.mk (antipodalSetoid P 5) ⟨G, hG⟩ = π₀ := by
      intro G hG hGu
      by_contra hne
      have := hπ₀ _ hne
      change charge (G : Set E) = 0 at this
      omega
    have h := (hmk F hF hu).trans (hmk F' hF' hu').symm
    rcases Quotient.exact h with h | h
    · exact hFF' (SetLike.coe_injective h).symm
    · exact hF'n h
  refine ⟨fun R hR ↦ ?_, ?_⟩
  · have hnn : 0 ≤ 2 * ((Nat.card {L : Face (R : Set E) // L.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ (R : Set E)).ncard : ℤ) - 4) :=
      (R.isFaceOf.polytopeSet hP).ridgeMoment_nonneg_of_finrank_eq_three
        (R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR)
    have hnp : ¬ 0 < 2 * ((Nat.card {L : Face (R : Set E) // L.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ (R : Set E)).ncard : ℤ) - 4) := fun h ↦ hnone ⟨R, hR, h⟩
    omega
  · have : ¬ ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π <
        2 * ∑ᶠ π : AntipodalPairs P 5, pairCharge π := fun h ↦ hnone (hiff.1 h)
    omega

end KalaiD5
