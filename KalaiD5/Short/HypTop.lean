module

public import KalaiD5.Short.HypHeights
public import KalaiD5.Geometry.HyperplaneSection.HalfSpaceCount

@[expose] public section

/-!
# The top of `K` lies over the vertices of `S`

Blueprint node `lem:hyp-top`, clause (a) (chapter `hyperplane.tex`); manuscript
`kalai_d5_reduced.tex` L188–L189 ("each top vertex has an equatorial neighbour (a crossing edge would
create a new vertex of `S`)").

Setting (the polar-fibre data of `KalaiD5/Short/HypHeights.lean`, no new definition; `E` an arbitrary
real vector space with `finrank ℝ E = 5`), with `s(P) = 243` and `QH`, `K = QH° ∩ {|h a| ≤ 1 + t}`,
`S = QH° ∩ {|h a| ≤ 1 - t}` and the top `T = K ∩ {h a = 1 + t}` written inline:

* `CentralAt.exists_isEdge_polarFibreSection_of_mem_top_of_faceCount_eq`: every vertex `t₀` of `T` is
  joined by an edge of `K` to a vertex `v` of `S`, and `0 < t₀ a`. By
  `CentralAt.existsUnique_upperNeighbour_of_faceCount_eq` this `t₀` is the upper neighbour `v↑`.
* `CentralAt.extremePoints_polarFibreTop_eq_of_faceCount_eq`: `vert T` is the set of upper neighbours
  of vertices of `S`, so `v ↦ v↑` maps `vert S` onto `vert T`.

Proof of the first: `t = 1` (`CentralAt.polarFibre_eq_one_of_faceCount_eq`), `K` is a centred
polytope, `t₀` and `-t₀` are vertices of `K` at heights `±(1 + t)`
(`CentralAt.polarFibreTop_spec_of_faceCount_eq`), so `PolytopeSet.exists_isEdge_lt` for `-L` gives an
edge `[t₀, w]` of `K` with `L w < 1 + t`, and `L w ∈ {0, -(1 + t)}`
(`CentralAt.polarFibreVertex_apply_of_faceCount_eq`). If `L w = -(1 + t)` the edge crosses the level
`0`; since the vertices of `S = K ∩ {L = 0}` are vertices of `K`
(`CentralAt.extremePoints_polarFibreSection_eq_of_faceCount_eq`), this is excluded by
`PolytopeSet.not_crossing_of_isEdge`. So `L w = 0` and `w` is a vertex of `S`.
-/

open Set Module

namespace KalaiD5

namespace CentralAt

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {H : Submodule ℝ E}

/-- **Lemma `lem:hyp-top` (a), a top vertex has a neighbour in `S`.** Under the polar-fibre data with
`s(P) = 243`, every vertex `t₀` of the top `T = K ∩ {h a = 1 + t}` of `K = QH° ∩ {|h a| ≤ 1 + t}` is
joined by an edge of `K` to a vertex `v` of `S = QH° ∩ {|h a| ≤ 1 - t}`, and `0 < t₀ a`.
(By `CentralAt.existsUnique_upperNeighbour_of_faceCount_eq`, `t₀ = v↑`.) -/
theorem exists_isEdge_polarFibreSection_of_mem_top_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) {t₀ : Module.Dual ℝ H}
    (ht₀ : t₀ ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩
        {h : Module.Dual ℝ H | h a = 1 + t})) :
    ∃ v ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
      convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t}),
      IsEdge (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) v t₀ ∧ 0 < t₀ a := by
  have ht : t = 1 := polarFibre_eq_one_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp'
    ht0 ht1 ha ha0 h243
  set QH := ((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) with hQH
  set K := polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 + t} with hK
  set S := polar QH ∩ {h : Module.Dual ℝ H | |h a| ≤ 1 - t} with hS
  have hM : (extremePoints ℝ P \ (H : Set E)).ncard ≤ 4 := by
    rw [hMeq]
    exact ncard_insert_four_le _ _ _ _
  obtain ⟨hKP, hKc, -, -⟩ := polarFibre_inter_abs_le_spec hP hfull hc h5 hH hM hspan a
    (c := 1 + t) (by linarith)
  obtain ⟨-, -, hTe, -⟩ := polarFibreTop_spec_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp
    hp' ht0 ht1 ha ha0 h243
  have hSe := extremePoints_polarFibreSection_eq_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq
    hp hp' ht0 ht1 ha ha0 h243
  have hVe : ∀ {v : Module.Dual ℝ H}, v ∈ extremePoints ℝ K →
      v a = -(1 + t) ∨ v a = 0 ∨ v a = 1 + t := fun hv ↦
    polarFibreVertex_apply_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha ha0
      h243 hv
  rw [hTe] at ht₀
  obtain ⟨ht₀K, ht₀a⟩ := ht₀
  have ht₀a' : t₀ a = 1 + t := ht₀a
  have hnK : -t₀ ∈ extremePoints ℝ K := by
    rw [← hKc.neg_extremePoints, mem_neg, neg_neg]
    exact ht₀K
  obtain ⟨w, hedge, hlt⟩ := PolytopeSet.exists_isEdge_lt hKP ht₀K (-(Module.Dual.eval ℝ H a)) hnK
    (by simp only [LinearMap.neg_apply, Module.Dual.eval_apply, LinearMap.neg_apply, map_neg]
        linarith)
  simp only [LinearMap.neg_apply, Module.Dual.eval_apply] at hlt
  have hwK := hedge.mem_extremePoints_right
  have hwa : w a = 0 := by
    rcases hVe hwK with h | h | h
    · exfalso
      -- a crossing edge would create a new vertex of `S`
      have hSpoly : PolytopeSet (K ∩ {h : Module.Dual ℝ H | 0 ≤ h a ∧ h a ≤ 0}) :=
        PolytopeSet.polytopeSet_inter_slab (g := Module.Dual.eval ℝ H a) hKP
      have hSeq : K ∩ {h : Module.Dual ℝ H | Module.Dual.eval ℝ H a h = 0} = S := by
        ext h
        simp only [hK, hS, mem_inter_iff, mem_ofPred_eq, Module.Dual.eval_apply, ht, sub_self,
          abs_nonpos_iff]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, by rw [h2]; simp⟩, h2⟩
      have hSpoly' : PolytopeSet S := by
        rw [← hSeq]
        convert hSpoly using 2
        ext h
        simp [le_antisymm_iff, and_comm]
      have h0 : K ∩ {h : Module.Dual ℝ H | Module.Dual.eval ℝ H a h = 0} =
          convexHull ℝ (extremePoints ℝ K ∩ {h : Module.Dual ℝ H |
            Module.Dual.eval ℝ H a h = 0}) := by
        have hvert : extremePoints ℝ K ∩ {h : Module.Dual ℝ H | Module.Dual.eval ℝ H a h = 0} =
            extremePoints ℝ S := by
          rw [hSe]
          rfl
        rw [hSeq, hvert, hSpoly'.convexHull_extremePoints]
      exact PolytopeSet.not_crossing_of_isEdge (g := Module.Dual.eval ℝ H a) hKP h0 hedge
        ⟨by simp only [Module.Dual.eval_apply]; linarith, by
          simp only [Module.Dual.eval_apply]; linarith⟩
    · exact h
    · exfalso
      linarith
  refine ⟨w, ?_, hedge.symm, by linarith⟩
  rw [hSe]
  exact ⟨hwK, hwa⟩

/-- **Lemma `lem:hyp-top` (a), `v ↦ v↑` maps `vert S` onto `vert T`.** Under the polar-fibre data with
`s(P) = 243`, the vertices of the top `T = K ∩ {h a = 1 + t}` are exactly the vertices `v'` of `K`
that are joined by an edge of `K` to a vertex `v` of `S = QH° ∩ {|h a| ≤ 1 - t}` with `0 < v' a`,
i.e. the upper neighbours `v↑` of the vertices of `S`. -/
theorem extremePoints_polarFibreTop_eq_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) :
    extremePoints ℝ (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
        {h : Module.Dual ℝ H | |h a| ≤ 1 + t} ∩ {h : Module.Dual ℝ H | h a = 1 + t}) =
      {v' | ∃ v ∈ extremePoints ℝ (polar (((↑) : H → E) ⁻¹'
          convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
            {h : Module.Dual ℝ H | |h a| ≤ 1 - t}),
        IsEdge (polar (((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E))) ∩
          {h : Module.Dual ℝ H | |h a| ≤ 1 + t}) v v' ∧ 0 < v' a} := by
  ext v'
  constructor
  · intro hv'
    obtain ⟨v, hv, he, hpos⟩ := exists_isEdge_polarFibreSection_of_mem_top_of_faceCount_eq hP hfull
      hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha ha0 h243 hv'
    exact ⟨v, hv, he, hpos⟩
  · rintro ⟨v, hv, he, hpos⟩
    exact (existsUnique_upperNeighbour_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp' ht0
      ht1 ha ha0 h243 hv).2 v' he hpos |>.2

end CentralAt

end KalaiD5
