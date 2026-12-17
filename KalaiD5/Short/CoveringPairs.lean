module

public import KalaiD5.LocalGeometry.ExactZeroSets
public import KalaiD5.LocalGeometry.IntrinsicCore
public import KalaiD5.LocalGeometry.FullDifference
public import KalaiD5.Geometry.CombType

@[expose] public section

/-!
# Covering pairs of a polytope are strictly antipodal, and `2c(F) ≤ f₀(F - F)`

Blueprint node `lem:covering-pairs` (side of `F`); manuscript `kalai_d5_reduced.tex` L261–L263.

A *covering pair* of a polytope `F` is an ordered pair `(p, q)` of distinct vertices such that every
facet of `F` (a face of rank `finrank (vectorSpan F)`) contains `p` or `q`. There is no definition of
covering pair: the ordered pairs are written inline as a subtype of `V × V`.

* `PolytopeSet.isStrictlyAntipodal_of_forall_facet_mem_or_mem`: a covering pair is strictly
  antipodal. This transports `PolytopeSet.isStrictlyAntipodal_of_forall_mem_or_mem` (a polytope with
  core point `0` in its own space) along `PolytopeSet.exists_injective_core_preimage`.
* `PolytopeSet.natCard_coveringPairs_le_ncard_extremePoints_sub_self`: the number of ordered
  covering pairs is at most the number of vertices of `F - F` (that is, `2c(F) ≤ f₀(F - F)`).
-/

open Set Module Pointwise

namespace KalaiD5

namespace PolytopeSet

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {F : Set V}

/-- A covering pair of a polytope `F`, i.e. distinct vertices `p`, `q` such that every facet of `F`
contains `p` or `q`, is strictly antipodal in `F` (manuscript L261–L263, normal-sum argument). -/
theorem isStrictlyAntipodal_of_forall_facet_mem_or_mem [FiniteDimensional ℝ V]
    (hF : PolytopeSet F) {p q : V} (hp : p ∈ extremePoints ℝ F) (hq : q ∈ extremePoints ℝ F)
    (hpq : p ≠ q)
    (hcov : ∀ Φ : Face F, Φ.rank = finrank ℝ (vectorSpan ℝ F) →
      p ∈ (Φ : Set V) ∨ q ∈ (Φ : Set V)) :
    IsStrictlyAntipodal F p q := by
  classical
  have hne : F.Nonempty := ⟨p, hp.1⟩
  obtain ⟨T, hTi, himage, hF'', hcore⟩ := hF.exists_injective_core_preimage hne
  have := hF''.finite_face
  have := Fintype.ofFinite {G : Face (T ⁻¹' F) // G.rank = finrank ℝ (vectorSpan ℝ F)}
  have hext : extremePoints ℝ F = T '' extremePoints ℝ (T ⁻¹' F) := by
    have := extremePoints_image_of_injective T hTi (T ⁻¹' F)
    rwa [himage] at this
  obtain ⟨p', hp', rfl⟩ : p ∈ T '' extremePoints ℝ (T ⁻¹' F) := hext ▸ hp
  obtain ⟨q', hq', rfl⟩ : q ∈ T '' extremePoints ℝ (T ⁻¹' F) := hext ▸ hq
  have hcov' : ∀ G : {G : Face (T ⁻¹' F) // G.rank = finrank ℝ (vectorSpan ℝ F)},
      p' ∈ ((Equiv.refl _ G : Face (T ⁻¹' F)) : Set (vectorSpan ℝ F)) ∨
        q' ∈ ((Equiv.refl _ G : Face (T ⁻¹' F)) : Set (vectorSpan ℝ F)) := by
    rintro ⟨G, hG⟩
    have hGF' := (isFaceOf_image_iff_of_injective T hTi).2 G.isFaceOf
    have hGF : IsFaceOf (T '' (G : Set (vectorSpan ℝ F))) F := by rwa [himage] at hGF'
    have hrk : (⟨T '' (G : Set _), hGF⟩ : Face F).rank = G.rank :=
      Face.rank_image_of_injective T hTi G hGF'
    rcases hcov ⟨_, hGF⟩ (hrk.trans hG) with h | h
    · exact Or.inl (hTi.mem_set_image.1 h)
    · exact Or.inr (hTi.mem_set_image.1 h)
  have h := PolytopeSet.isStrictlyAntipodal_of_forall_mem_or_mem (Equiv.refl _) hF'' hcore hp' hq'
    (fun h ↦ hpq (by rw [h])) hcov'
  have := (isStrictlyAntipodal_image_iff T hTi).2 h
  rwa [himage] at this

/-- The number of ordered covering pairs of a nontrivial polytope `F` (written inline, with
`Nat.card`) is at most the number of vertices of `F - F`: `2c(F) ≤ f₀(F - F)`. -/
theorem natCard_coveringPairs_le_ncard_extremePoints_sub_self [FiniteDimensional ℝ V]
    (hF : PolytopeSet F) (hFnt : F.Nontrivial) :
    Nat.card {p : V × V // p.1 ≠ p.2 ∧ p.1 ∈ extremePoints ℝ F ∧ p.2 ∈ extremePoints ℝ F ∧
      ∀ Φ : Face F, Φ.rank = finrank ℝ (vectorSpan ℝ F) →
        p.1 ∈ (Φ : Set V) ∨ p.2 ∈ (Φ : Set V)} ≤ (extremePoints ℝ (F - F)).ncard := by
  have hv : ∀ {a b : V}, IsStrictlyAntipodal F a b → a ∈ extremePoints ℝ F := by
    rintro a b ⟨-, ℓ, ha, -⟩
    exact isExtreme_singleton.1 (ha ▸ (isFaceOf_argmax hF.convex ℓ).isExtreme)
  have hfin : Finite {p : V × V // IsStrictlyAntipodal F p.1 p.2} :=
    Set.Finite.to_subtype (s := {p : V × V | IsStrictlyAntipodal F p.1 p.2})
      ((hF.extremePoints_finite.prod hF.extremePoints_finite).subset
        fun p hp ↦ ⟨hv hp, hv hp.symm⟩)
  rw [hF.ncard_extremePoints_sub_self hFnt]
  exact Nat.card_le_card_of_injective
    (fun p ↦ ⟨p.1, hF.isStrictlyAntipodal_of_forall_facet_mem_or_mem p.2.2.1 p.2.2.2.1 p.2.1
      p.2.2.2.2⟩)
    fun a b h ↦ Subtype.ext (congrArg Subtype.val h :)

end PolytopeSet

end KalaiD5
