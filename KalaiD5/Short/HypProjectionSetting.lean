module

public import KalaiD5.Recognition.LowDimFour

@[expose] public section

/-!
# The projected polytope `K = π(P)`, its thickness, and the singleton vertices

Blueprint nodes `lem:hyp-proj-setting` (clauses (a), (c)) and `lem:hyp-singleton-vertices`
(chapter `hyperplane.tex`); manuscript `kalai_d5_reduced.tex` L159–L162 (the projection along `e`
and the faces of `K`) and L197–L199 (singleton vertices of `K`).

Setting: `V` is a real vector space with `finrank ℝ V = 5`, `P ⊆ V` with `PolytopeSet P`,
`FullDim P`, `CentralAt 0 P`, and `e ≠ 0`. Written inline, with no new definition:
* `π = (ℝ ∙ e).mkQ` and `K = π '' P`;
* `A : Face K` is *thick* if `∃ y ∈ A, ∃ x₁ ∈ P, ∃ x₂ ∈ P, x₁ ≠ x₂ ∧ π x₁ = y ∧ π x₂ = y`, and
  *flat* if `∀ y ∈ A, (P ∩ π ⁻¹' {y}).Subsingleton`;
* the singleton vertices are `Sg = {w | w ∈ extremePoints ℝ K ∧ (P ∩ π ⁻¹' {w}).Subsingleton}`
  and `σ = Sg.ncard`.
The local notations `π[e]`, `K[e, P]`, `Sg[e, P]` are purely syntactic abbreviations of these
expressions.

Main results:
* (a) `CentralAt.image_mkQ_spec`: `K` is a full-dimensional polytope centred at `0` in the
  four-dimensional space `V ⧸ ℝ ∙ e`; `CentralAt.eighty_one_le_faceCount_image_mkQ`: `81 ≤ s(K)`.
* (c) `CentralAt.thick_image_mkQ`: `K` is thick (the fibre over `0` contains `0` and `τ e`, with
  `τ > 0` from `CentralAt.core_zero`), and `P ∩ π ⁻¹' K = P`.
* `CentralAt.neg_mem_and_ne_of_mem_singletonVertices`, `CentralAt.even_ncard_singletonVertices`
  (clause (a) of `lem:hyp-singleton-vertices`);
* `CentralAt.flat_spec_image_mkQ` (clause (b)): the vertices of a flat face are singleton vertices,
  and `{w}` is a flat face for a singleton vertex `w`;
* `CentralAt.flat_iff_of_ncard_singletonVertices_le_two` and
  `CentralAt.natCard_thick_add_ncard_singletonVertices_eq_faceCount` (clause (c)): if `σ ≤ 2` the
  flat nonempty faces are exactly the `{w}`, and (additively, with no `ℕ` subtraction)
  `#thick nonempty faces + σ = s(K)`.
-/

open Set Module

namespace KalaiD5

/-- `π`: the quotient map `V → V ⧸ ℝ e`. -/
local notation "π[" e "]" => Submodule.mkQ (Submodule.span ℝ {e})

/-- `K = π(P)`. -/
local notation "K[" e ", " P "]" => Set.image (Submodule.mkQ (Submodule.span ℝ {e})) P

/-- The singleton vertices of `K`: vertices of `K` whose fibre in `P` is a single point. -/
local notation "Sg[" e ", " P "]" =>
  Set.ofPred fun w => w ∈ extremePoints ℝ (Set.image (Submodule.mkQ (Submodule.span ℝ {e})) P) ∧
    Set.Subsingleton (P ∩ Submodule.mkQ (Submodule.span ℝ {e}) ⁻¹' Singleton.singleton w)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V} {e : V}

/-! ### Clause (a) of `lem:hyp-proj-setting` -/

/-- `K = -K` for a set `P` centred at `0`: negation commutes with `π`. -/
theorem CentralAt.neg_mem_image_mkQ (hc : CentralAt 0 P) {y : V ⧸ Submodule.span ℝ {e}}
    (hy : y ∈ K[e, P]) : -y ∈ K[e, P] := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨-x, hc.neg_mem hx, map_neg _ x⟩

/-- **Lemma `lem:hyp-proj-setting` (a).** `K = π(P)` is a full-dimensional polytope in the
four-dimensional space `V ⧸ ℝ e`, centred at `0`. -/
theorem CentralAt.image_mkQ_spec (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ V = 5) (he : e ≠ 0) :
    PolytopeSet K[e, P] ∧ FullDim K[e, P] ∧ CentralAt 0 K[e, P] ∧
      finrank ℝ (V ⧸ Submodule.span ℝ {e}) = 4 := by
  have _ : Module.Finite ℝ V := Module.finite_of_finrank_eq_succ h5
  refine ⟨hP.image (π[e]).toAffineMap, ?_, ?_, ?_⟩
  · exact AffineMap.span_eq_top_of_surjective (π[e]).toAffineMap (Submodule.mkQ_surjective _)
      hfull
  · intro y hy
    have hy' : AffineEquiv.pointReflection ℝ (0 : V ⧸ Submodule.span ℝ {e}) y = -y := by
      simp [Equiv.pointReflection_apply]
    rw [hy']
    exact hc.neg_mem_image_mkQ hy
  · have h := Submodule.finrank_quotient_add_finrank (Submodule.span ℝ {e})
    rw [finrank_span_singleton he, h5] at h
    omega

/-- `81 ≤ s(K)` (`CentralAt.eighty_one_le_faceCount_of_finrank_eq_four`). -/
theorem CentralAt.eighty_one_le_faceCount_image_mkQ (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ V = 5) (he : e ≠ 0) :
    81 ≤ faceCount K[e, P] := by
  have _ : Module.Finite ℝ V := Module.finite_of_finrank_eq_succ h5
  obtain ⟨h1, h2, h3, h4⟩ := hc.image_mkQ_spec hP hfull h5 he
  exact h3.eighty_one_le_faceCount_of_finrank_eq_four h1 h2 h4

/-! ### Clause (c) of `lem:hyp-proj-setting` -/

/-- **Lemma `lem:hyp-proj-setting` (c).** `P ∩ π⁻¹ K = P`, `0 ∈ K`, and the fibre over `0` contains
two different points of `P` (namely `0` and `τ e`, `τ > 0`): `K` is thick. -/
theorem CentralAt.thick_image_mkQ (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (he : e ≠ 0) :
    P ∩ π[e] ⁻¹' K[e, P] = P ∧
      (∃ x₁ ∈ P, ∃ x₂ ∈ P, x₁ ≠ x₂ ∧ π[e] x₁ = 0 ∧ π[e] x₂ = 0) ∧
      (0 : V ⧸ Submodule.span ℝ {e}) ∈ K[e, P] := by
  have h0 : (0 : V) ∈ P := hc.center_mem hP.convex hfull.nonempty
  obtain ⟨t, ht, hte⟩ := hc.core_zero hP hfull e
  have hπe : π[e] (t • e) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self e)
  refine ⟨?_, ⟨0, h0, t • e, hte, ?_, map_zero _, hπe⟩, ⟨0, h0, map_zero _⟩⟩
  · exact Set.inter_eq_left.2 fun x hx ↦ ⟨x, hx, rfl⟩
  · exact fun h ↦ (smul_ne_zero ht.ne' he) h.symm

/-! ### Clause (a) of `lem:hyp-singleton-vertices` -/

section Singleton

variable (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ V = 5)
  (he : e ≠ 0)

include hP hfull hc h5 he

/-- `0` is not a vertex of `K`: `{0}` would be a face containing the core point, hence all of `K`,
which is full-dimensional in a four-dimensional space. -/
theorem CentralAt.zero_notMem_extremePoints_image_mkQ :
    (0 : V ⧸ Submodule.span ℝ {e}) ∉ extremePoints ℝ K[e, P] := by
  have _ : Module.Finite ℝ V := Module.finite_of_finrank_eq_succ h5
  obtain ⟨h1, h2, h3, h4⟩ := hc.image_mkQ_spec hP hfull h5 he
  refine h3.zero_notMem_extremePoints fun hK ↦ ?_
  have hv := vectorSpan_eq_top_of_core (h3.core_zero h1 h2)
  rw [hK, vectorSpan_singleton] at hv
  have := congrArg (fun S : Submodule ℝ (V ⧸ Submodule.span ℝ {e}) ↦ finrank ℝ S) hv
  simp only [finrank_bot, finrank_top, h4] at this
  omega

/-- **Lemma `lem:hyp-singleton-vertices` (a).** If `w` is a singleton vertex, so is `-w`, and
`-w ≠ w`. -/
theorem CentralAt.neg_mem_and_ne_of_mem_singletonVertices {w : V ⧸ Submodule.span ℝ {e}}
    (hw : w ∈ Sg[e, P]) : -w ∈ Sg[e, P] ∧ -w ≠ w := by
  obtain ⟨hwK, hwf⟩ := hw
  have hw0 : w ≠ 0 := fun h ↦ hc.zero_notMem_extremePoints_image_mkQ hP hfull h5 he (h ▸ hwK)
  have hne : -w ≠ w := fun h ↦ hw0 (by
    have h2 : (2 : ℝ) • w = 0 := by
      rw [two_smul]
      nth_rw 1 [← h]
      exact neg_add_cancel w
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero)
  refine ⟨⟨?_, ?_⟩, hne⟩
  · refine ⟨hc.neg_mem_image_mkQ hwK.1, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
    have := hwK.2 (hc.neg_mem_image_mkQ hx₁) (hc.neg_mem_image_mkQ hx₂)
      (by
        obtain ⟨a, b, ha, hb, hab, hx⟩ := hseg
        exact ⟨a, b, ha, hb, hab, by rw [smul_neg, smul_neg, ← neg_add, hx, neg_neg]⟩)
    exact neg_eq_iff_eq_neg.1 this
  · intro x hx y hy
    have key : ∀ z ∈ P ∩ π[e] ⁻¹' {-w}, -z ∈ P ∩ π[e] ⁻¹' {w} := by
      rintro z ⟨hzP, hz⟩
      refine ⟨hc.neg_mem hzP, ?_⟩
      simp only [mem_preimage, mem_singleton_iff] at hz ⊢
      rw [map_neg, hz, neg_neg]
    exact neg_injective (hwf (key x hx) (key y hy))

/-- **Lemma `lem:hyp-singleton-vertices` (a).** The set of singleton vertices is finite and has an
even number of elements: `w ↦ -w` is a fixed-point-free involution of it. -/
theorem CentralAt.even_ncard_singletonVertices :
    (Sg[e, P]).Finite ∧ Even (Sg[e, P]).ncard := by
  classical
  have _ : Module.Finite ℝ V := Module.finite_of_finrank_eq_succ h5
  obtain ⟨h1, h2, h3, h4⟩ := hc.image_mkQ_spec hP hfull h5 he
  have hfin : (Sg[e, P]).Finite := h1.extremePoints_finite.subset fun w hw ↦ hw.1
  refine ⟨hfin, ?_⟩
  have hsum : ∑ w ∈ hfin.toFinset, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun w _ ↦ -w) (fun w _ ↦ by decide) ?_ ?_ ?_
    · intro w hw _
      exact (hc.neg_mem_and_ne_of_mem_singletonVertices hP hfull h5 he
        (hfin.mem_toFinset.1 hw)).2
    · intro w hw
      exact hfin.mem_toFinset.2
        (hc.neg_mem_and_ne_of_mem_singletonVertices hP hfull h5 he (hfin.mem_toFinset.1 hw)).1
    · intro w _
      exact neg_neg w
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact (ZMod.natCast_eq_zero_iff_even).1 hsum

/-! ### Clause (b) of `lem:hyp-singleton-vertices` -/

omit hP hfull hc h5 he in
/-- **Lemma `lem:hyp-singleton-vertices` (b).** Every vertex of a flat face of `K` is a singleton
vertex, and `{w}` is a flat face of `K` for every singleton vertex `w`. No hypothesis on `P` is
needed. -/
theorem CentralAt.flat_spec_image_mkQ :
    (∀ A : Face K[e, P],
        (∀ y ∈ (A : Set (V ⧸ Submodule.span ℝ {e})), (P ∩ π[e] ⁻¹' {y}).Subsingleton) →
          ∀ w ∈ extremePoints ℝ (A : Set (V ⧸ Submodule.span ℝ {e})), w ∈ Sg[e, P]) ∧
      ∀ w ∈ Sg[e, P], IsFaceOf {w} K[e, P] ∧
        ∀ y ∈ ({w} : Set (V ⧸ Submodule.span ℝ {e})), (P ∩ π[e] ⁻¹' {y}).Subsingleton := by
  refine ⟨fun A hflat w hw ↦ ?_, fun w hw ↦ ⟨⟨convex_singleton w, isExtreme_singleton.2 hw.1⟩, ?_⟩⟩
  · have hext : extremePoints ℝ (A : Set (V ⧸ Submodule.span ℝ {e})) =
        (A : Set (V ⧸ Submodule.span ℝ {e})) ∩ extremePoints ℝ K[e, P] :=
      A.isFaceOf.extremePoints_eq
    rw [hext] at hw
    exact ⟨hw.2, hflat w hw.1⟩
  · intro y hy
    rw [mem_singleton_iff.1 hy]
    exact hw.2

/-! ### Clause (c) of `lem:hyp-singleton-vertices` -/

/-- **Lemma `lem:hyp-singleton-vertices` (c).** If there are at most two singleton vertices, the
nonempty flat faces of `K` are exactly the faces `{w}` with `w` a singleton vertex. The only
candidate besides these is `[w, -w]`, which contains `0` and would be all of `K`, but `K` has
dimension `4 > 1`. -/
theorem CentralAt.flat_iff_of_ncard_singletonVertices_le_two
    (hσ : (Sg[e, P]).ncard ≤ 2) (A : Face K[e, P])
    (hA : (A : Set (V ⧸ Submodule.span ℝ {e})).Nonempty) :
    (∀ y ∈ (A : Set (V ⧸ Submodule.span ℝ {e})), (P ∩ π[e] ⁻¹' {y}).Subsingleton) ↔
      ∃ w ∈ Sg[e, P], (A : Set (V ⧸ Submodule.span ℝ {e})) = {w} := by
  classical
  have _ : Module.Finite ℝ V := Module.finite_of_finrank_eq_succ h5
  obtain ⟨h1, h2, h3, h4⟩ := hc.image_mkQ_spec hP hfull h5 he
  obtain ⟨hfin, -⟩ := hc.even_ncard_singletonVertices hP hfull h5 he
  obtain ⟨hsub, hsing⟩ := CentralAt.flat_spec_image_mkQ (P := P) (e := e)
  constructor
  · intro hflat
    have hApoly : PolytopeSet (A : Set (V ⧸ Submodule.span ℝ {e})) := A.isFaceOf.polytopeSet h1
    obtain ⟨w, hw⟩ := hApoly.extremePoints_nonempty hA
    have hwSg := hsub A hflat w hw
    refine ⟨w, hwSg, ?_⟩
    have hwA : w ∈ (A : Set (V ⧸ Submodule.span ℝ {e})) := extremePoints_subset hw
    obtain ⟨hneg, hne⟩ := hc.neg_mem_and_ne_of_mem_singletonVertices hP hfull h5 he hwSg
    have hSg : ({w, -w} : Set (V ⧸ Submodule.span ℝ {e})) = Sg[e, P] := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ hfin
      · rintro x (rfl | rfl)
        exacts [hwSg, hneg]
      · rw [Set.ncard_pair hne.symm]
        exact hσ
    have hvert : extremePoints ℝ (A : Set (V ⧸ Submodule.span ℝ {e})) ⊆ {w} := by
      intro w' hw'
      have hw'2 : w' ∈ ({w, -w} : Set (V ⧸ Submodule.span ℝ {e})) := hSg ▸ hsub A hflat w' hw'
      rcases hw'2 with rfl | rfl
      · rfl
      · exfalso
        have hw'A : -w ∈ (A : Set (V ⧸ Submodule.span ℝ {e})) := extremePoints_subset hw'
        have h0A : (0 : V ⧸ Submodule.span ℝ {e}) ∈ (A : Set _) := by
          have := A.isFaceOf.convex hwA hw'A (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
            (by norm_num)
          have h' : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • -w = 0 := by
            rw [smul_neg, add_neg_cancel]
          rw [h'] at this
          exact this
        have hAK : (A : Set (V ⧸ Submodule.span ℝ {e})) = K[e, P] :=
          eq_of_isFaceOf_of_zero_mem A.isFaceOf (h3.core_zero h1 h2) h0A
        have hspan : ∀ x ∈ (A : Set (V ⧸ Submodule.span ℝ {e})),
            x ∈ Submodule.span ℝ {w} := by
          intro x hx
          rw [← hApoly.convexHull_extremePoints] at hx
          refine convexHull_min (fun z hz ↦ ?_) (Submodule.span ℝ {w}).convex hx
          rcases (hSg ▸ hsub A hflat z hz : z ∈ ({w, -w} : Set _)) with rfl | rfl
          · exact Submodule.mem_span_singleton_self _
          · exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
        have htop : Submodule.span ℝ {w} = ⊤ := by
          refine eq_top_iff.2 fun x _ ↦ ?_
          obtain ⟨t, ht, htx⟩ := h3.core_zero h1 h2 x
          have := Submodule.smul_mem _ t⁻¹ (hspan _ (hAK ▸ htx))
          rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
        have hw0 : w ≠ 0 := fun h ↦ hc.zero_notMem_extremePoints_image_mkQ hP hfull h5 he
          (h ▸ hwSg.1)
        have := congrArg (fun S : Submodule ℝ (V ⧸ Submodule.span ℝ {e}) ↦ finrank ℝ S) htop
        simp only [finrank_span_singleton hw0, finrank_top, h4] at this
        omega
    refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.2 hwA)
    rw [← hApoly.convexHull_extremePoints] at hx
    simpa using convexHull_mono hvert hx
  · rintro ⟨w, hw, hAw⟩ y hy
    rw [hAw] at hy
    exact (hsing w hw).2 y hy

/-- **Lemma `lem:hyp-singleton-vertices` (c).** If there are at most two singleton vertices, the
number of thick nonempty faces of `K` plus the number `σ` of singleton vertices is `s(K)`. Stated
additively: no natural-number subtraction. -/
theorem CentralAt.natCard_thick_add_ncard_singletonVertices_eq_faceCount
    (hσ : (Sg[e, P]).ncard ≤ 2) :
    Nat.card {A : Face K[e, P] // (A : Set (V ⧸ Submodule.span ℝ {e})).Nonempty ∧
        ∃ y ∈ (A : Set (V ⧸ Submodule.span ℝ {e})), ∃ x₁ ∈ P, ∃ x₂ ∈ P, x₁ ≠ x₂ ∧
          π[e] x₁ = y ∧ π[e] x₂ = y} + (Sg[e, P]).ncard = faceCount K[e, P] := by
  classical
  have _ : Module.Finite ℝ V := Module.finite_of_finrank_eq_succ h5
  obtain ⟨h1, h2, h3, h4⟩ := hc.image_mkQ_spec hP hfull h5 he
  obtain ⟨hfin, -⟩ := hc.even_ncard_singletonVertices hP hfull h5 he
  obtain ⟨-, hsing⟩ := CentralAt.flat_spec_image_mkQ (P := P) (e := e)
  have := h1.finite_face
  set thick : Face K[e, P] → Prop := fun A ↦
    ∃ y ∈ (A : Set (V ⧸ Submodule.span ℝ {e})), ∃ x₁ ∈ P, ∃ x₂ ∈ P, x₁ ≠ x₂ ∧
      π[e] x₁ = y ∧ π[e] x₂ = y with hthick
  set ne : Face K[e, P] → Prop := fun A ↦ (A : Set (V ⧸ Submodule.span ℝ {e})).Nonempty with hne
  have hflat : ∀ A : Face K[e, P], (∀ y ∈ (A : Set (V ⧸ Submodule.span ℝ {e})),
      (P ∩ π[e] ⁻¹' {y}).Subsingleton) ↔ ¬ thick A := by
    intro A
    constructor
    · rintro hf ⟨y, hy, x₁, h₁, x₂, h₂, hne, e1, e2⟩
      exact hne (hf y hy ⟨h₁, e1⟩ ⟨h₂, e2⟩)
    · intro hn y hy x hx x' hx'
      by_contra hxx
      exact hn ⟨y, hy, x, hx.1, x', hx'.1, hxx, hx.2, hx'.2⟩
  have hN : {A : Face K[e, P] | ne A ∧ ¬ thick A}.ncard = (Sg[e, P]).ncard := by
    symm
    refine Set.ncard_congr (fun w hw ↦ (⟨{w}, (hsing w hw).1⟩ : Face K[e, P])) ?_ ?_ ?_
    · intro w hw
      refine ⟨⟨w, rfl⟩, (hflat _).1 (hsing w hw).2⟩
    · intro w₁ w₂ _ _ h
      have := congrArg (fun A : Face K[e, P] ↦ (A : Set (V ⧸ Submodule.span ℝ {e}))) h
      simpa using this
    · rintro A ⟨hA, hnt⟩
      obtain ⟨w, hw, hAw⟩ :=
        (hc.flat_iff_of_ncard_singletonVertices_le_two hP hfull h5 he hσ A hA).1
          ((hflat A).2 hnt)
      exact ⟨w, hw, SetLike.coe_injective hAw.symm⟩
  have hunion : {A : Face K[e, P] | ne A} =
      {A : Face K[e, P] | ne A ∧ thick A} ∪ {A : Face K[e, P] | ne A ∧ ¬ thick A} := by
    ext A
    by_cases ht : thick A <;> simp [ht]
  have hdisj :
      Disjoint {A : Face K[e, P] | ne A ∧ thick A} {A : Face K[e, P] | ne A ∧ ¬ thick A} := by
    rw [Set.disjoint_left]
    rintro A ⟨-, h⟩ ⟨-, h'⟩
    exact h' h
  have hcount : faceCount K[e, P] = {A : Face K[e, P] | ne A}.ncard := by
    unfold faceCount
    exact Nat.card_coe_set_eq _
  have hT : Nat.card {A : Face K[e, P] // ne A ∧ thick A} =
      {A : Face K[e, P] | ne A ∧ thick A}.ncard := Nat.card_coe_set_eq _
  rw [hcount, hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hN, hT]

end Singleton

end KalaiD5
