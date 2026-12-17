module

public import KalaiD5.Short.Basic
public import KalaiD5.Geometry.CentralFaces
public import KalaiD5.Geometry.CentredFaceSpan
public import KalaiD5.Geometry.FaceStructure

@[expose] public section

/-!
# The extra pair of a proper face with `f₀(P) = 2 f₀(K) + 2`

Blueprint node `lem:extra-pair`; manuscript `kalai_d5_reduced.tex` L316–L317, L323–L325.

General statement, any dimension: `P` is a polytope centred at `0` and `K ≠ P` is a face of `P`.

* (a) `CentralAt.exists_extremePoints_eq_union_pair`: if `f₀(P) = 2 f₀(K) + 2` then `vert K` and
  `-vert K` are disjoint and `vert P = vert K ∪ -vert K ∪ {w, -w}` for a vertex `w ≠ -w` of `P`
  with `w, -w ∉ K` (the *extra pair*).
* (b) is `CentralAt.neg_notMem_of_mem` (a proper face contains at most one of `w, -w`).
* (c) `CentralAt.ncard_extremePoints_eq_add_add_of_extraPair` splits the vertices of a proper face
  `G` along (a), and `CentralAt.neg_inter_face_spec` is the statement about `-G ∩ K`.

Finiteness of the vertex sets (`PolytopeSet.extremePoints_finite`) is established before every
`Set.ncard` computation.
-/

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P K : Set E}

namespace CentralAt

/-- The vertices of a proper face `K` of a set centred at `0` are disjoint from their negatives. -/
theorem disjoint_extremePoints_neg (hc : CentralAt 0 P) (hK : IsFaceOf K P) (hKP : K ≠ P) :
    Disjoint (extremePoints ℝ K) (-extremePoints ℝ K) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 : x ∈ K := hx.1
  have h2 : -x ∈ K := (mem_neg.1 hx').1
  exact hc.neg_notMem_of_mem hK hKP h1 h2

/-- **Extra pair (a).** If `f₀(P) = 2 f₀(K) + 2` for a proper face `K` of a polytope centred at `0`,
then `vert P = (vert K ∪ -vert K) ∪ {w, -w}` for a vertex `w ≠ -w` with `w, -w ∉ K`. -/
theorem exists_extremePoints_eq_union_pair (hP : PolytopeSet P) (hc : CentralAt 0 P)
    (hK : IsFaceOf K P) (hKP : K ≠ P)
    (hcard : (extremePoints ℝ P).ncard = 2 * (extremePoints ℝ K).ncard + 2) :
    Disjoint (extremePoints ℝ K) (-extremePoints ℝ K) ∧
      ∃ w ∈ extremePoints ℝ P, w ≠ -w ∧ w ∉ K ∧ -w ∉ K ∧
        extremePoints ℝ P = (extremePoints ℝ K ∪ -extremePoints ℝ K) ∪ {w, -w} := by
  have hdisj := hc.disjoint_extremePoints_neg hK hKP
  refine ⟨hdisj, ?_⟩
  have hVfin : (extremePoints ℝ P).Finite := hP.extremePoints_finite
  have hKV : extremePoints ℝ K ⊆ extremePoints ℝ P := by
    rw [hK.extremePoints_eq]; exact inter_subset_right
  have hKfin : (extremePoints ℝ K).Finite := hVfin.subset hKV
  have hnegKV : -extremePoints ℝ K ⊆ extremePoints ℝ P := by
    intro x hx
    have h : x ∈ -extremePoints ℝ P := Set.mem_neg.2 (hKV (Set.mem_neg.1 hx))
    rwa [hc.neg_extremePoints] at h
  set A := extremePoints ℝ K with hA
  set V := extremePoints ℝ P with hV
  have hUV : A ∪ -A ⊆ V := union_subset hKV hnegKV
  have hUfin : (A ∪ -A).Finite := hKfin.union hKfin.neg
  have hUcard : (A ∪ -A).ncard = 2 * A.ncard := by
    rw [Set.ncard_union_eq hdisj hKfin hKfin.neg, Set.ncard_neg]; ring
  set W := V \ (A ∪ -A) with hW
  have hWcard : W.ncard = 2 := by
    have h := Set.ncard_sdiff hUV hUfin
    rw [hW, h, hUcard, hcard]; omega
  -- `0` is not a vertex, since `P ≠ {0}`
  have hP0 : P ≠ {0} := by
    rintro rfl
    have : V ⊆ {0} := by rw [hV]; exact fun x hx ↦ hx.1
    have := Set.ncard_le_ncard this (Set.finite_singleton _)
    rw [Set.ncard_singleton] at this
    omega
  have h0 : (0 : E) ∉ V := hc.zero_notMem_extremePoints hP0
  have hWneg : ∀ x ∈ W, -x ∈ W := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have h : -x ∈ -extremePoints ℝ P := Set.mem_neg.2 (by simpa using hx.1)
      rwa [hc.neg_extremePoints] at h
    · intro hmem
      apply hx.2
      rcases hmem with h | h
      · right; simpa using h
      · left; simpa using h
  obtain ⟨a, b, hab, hWab⟩ := (Set.ncard_eq_two).1 hWcard
  have haW : a ∈ W := by rw [hWab]; simp
  have hbW : b ∈ W := by rw [hWab]; simp
  have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ haW.1)
  have hna : -a ≠ a := fun h ↦ ha0 (by
    have h2 : (2 : ℝ) • a = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; simp
    simpa using h2)
  have hnaW : -a ∈ W := hWneg a haW
  have hnab : -a = b := by
    rw [hWab] at hnaW
    rcases hnaW with h | h
    · exact absurd h hna
    · exact h
  have hKwa : a ∉ K := fun h ↦ haW.2
    (Or.inl (by rw [hA, hK.extremePoints_eq]; exact ⟨h, haW.1⟩))
  have hKwna : -a ∉ K := fun h ↦ hnaW.2
    (Or.inl (by rw [hA, hK.extremePoints_eq]; exact ⟨h, hnaW.1⟩))
  refine ⟨a, haW.1, hna.symm, hKwa, hKwna, ?_⟩
  have : W = {a, -a} := by rw [hWab, hnab]
  ext x
  constructor
  · intro hx
    by_cases hxU : x ∈ A ∪ -A
    · exact Or.inl hxU
    · exact Or.inr (this ▸ (⟨hx, hxU⟩ : x ∈ W))
  · rintro (hx | hx)
    · exact hUV hx
    · have : x ∈ W := by rw [‹W = {a, -a}›]; exact hx
      exact this.1

/-- The extreme points of a face of `P` that lie in a face `K`. -/
private theorem extremePoints_inter_neg (hc : CentralAt 0 P) (hK : IsFaceOf K P) {G : Set E}
    (hG : IsFaceOf G P) :
    extremePoints ℝ (G ∩ -K) = extremePoints ℝ G ∩ -extremePoints ℝ K := by
  rw [hG.extremePoints_inter (hc.isFaceOf_neg hK), extremePoints_neg]

/-- **Extra pair (c1).** For a proper face `G` of `P`, the vertices of `G` split along the extra pair
of `K`, and `G` contains at most one of `w, -w`. -/
theorem ncard_extremePoints_eq_add_add_of_extraPair (hP : PolytopeSet P) (hc : CentralAt 0 P)
    (hK : IsFaceOf K P) (hKP : K ≠ P) {w : E} (hwK : w ∉ K) (hwK' : -w ∉ K)
    (hw : extremePoints ℝ P = (extremePoints ℝ K ∪ -extremePoints ℝ K) ∪ {w, -w})
    {G : Set E} (hG : IsFaceOf G P) (hGP : G ≠ P) :
    extremePoints ℝ (G ∩ K) = extremePoints ℝ G ∩ extremePoints ℝ K ∧
      extremePoints ℝ (G ∩ -K) = extremePoints ℝ G ∩ -extremePoints ℝ K ∧
      (extremePoints ℝ G).ncard = (extremePoints ℝ (G ∩ K)).ncard +
        (extremePoints ℝ (G ∩ -K)).ncard + (extremePoints ℝ G ∩ {w, -w}).ncard ∧
      (extremePoints ℝ G ∩ {w, -w}).ncard ≤ 1 := by
  have h1 : extremePoints ℝ (G ∩ K) = extremePoints ℝ G ∩ extremePoints ℝ K :=
    hG.extremePoints_inter hK
  have h2 := hc.extremePoints_inter_neg hK hG
  refine ⟨h1, h2, ?_, ?_⟩
  · have hVfin : (extremePoints ℝ P).Finite := hP.extremePoints_finite
    have hGV : extremePoints ℝ G ⊆ extremePoints ℝ P := by
      rw [hG.extremePoints_eq]; exact inter_subset_right
    have hGfin : (extremePoints ℝ G).Finite := hVfin.subset hGV
    set A := extremePoints ℝ K with hA
    set X := extremePoints ℝ G with hX
    have hdisj := hc.disjoint_extremePoints_neg hK hKP
    have hAw : ∀ x ∈ ({w, -w} : Set E), x ∉ A ∧ x ∉ -A := by
      have hwA : w ∉ A := fun h ↦ hwK h.1
      have hwA' : -w ∉ A := fun h ↦ hwK' h.1
      intro x hx
      rcases hx with rfl | hx
      · exact ⟨hwA, fun h ↦ hwA' (by simpa using h)⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨hwA', fun h ↦ hwA (by simpa using h)⟩
    rw [h1, h2]
    have hsplit : X = ((X ∩ A) ∪ (X ∩ -A)) ∪ (X ∩ {w, -w}) := by
      ext x
      constructor
      · intro hx
        have := hGV hx
        rw [hw] at this
        rcases this with (h | h) | h
        · exact Or.inl (Or.inl ⟨hx, h⟩)
        · exact Or.inl (Or.inr ⟨hx, h⟩)
        · exact Or.inr ⟨hx, h⟩
      · rintro ((h | h) | h)
        · exact h.1
        · exact h.1
        · exact h.1
    have hd1 : Disjoint (X ∩ A) (X ∩ -A) :=
      Set.disjoint_left.2 fun x hx hx' ↦ Set.disjoint_left.1 hdisj hx.2 hx'.2
    have hd2 : Disjoint ((X ∩ A) ∪ (X ∩ -A)) (X ∩ {w, -w}) := by
      rw [Set.disjoint_left]
      rintro x (hx | hx) hx'
      · exact (hAw x hx'.2).1 hx.2
      · exact (hAw x hx'.2).2 hx.2
    have f1 : (X ∩ A).Finite := hGfin.subset inter_subset_left
    have f2 : (X ∩ -A).Finite := hGfin.subset inter_subset_left
    have f3 : (X ∩ {w, -w}).Finite := hGfin.subset inter_subset_left
    conv_lhs => rw [hsplit]
    rw [Set.ncard_union_eq hd2 (f1.union f2) f3, Set.ncard_union_eq hd1 f1 f2]
  · apply Set.ncard_le_one_iff_subsingleton.2
    rintro x ⟨hxG, hx⟩ y ⟨hyG, hy⟩
    have hGsub : extremePoints ℝ G ⊆ G := fun z hz ↦ hz.1
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact absurd (hGsub hyG) (hc.neg_notMem_of_mem hG hGP (hGsub hxG))
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact absurd (hGsub hxG) (hc.neg_notMem_of_mem hG hGP (hGsub hyG))
    · rw [Set.mem_singleton_iff] at hx hy
      rw [hx, hy]

/-- **Extra pair (c2).** For a proper face `G` of `P`, `-G ∩ K = -(G ∩ -K)` is a face of `K`,
disjoint from `G ∩ K`, with as many vertices as `G ∩ -K`. -/
theorem neg_inter_face_spec (hc : CentralAt 0 P) (hK : IsFaceOf K P) {G : Set E}
    (hG : IsFaceOf G P) (hGP : G ≠ P) :
    IsFaceOf (-G ∩ K) K ∧ -G ∩ K = -(G ∩ -K) ∧ Disjoint (-G ∩ K) (G ∩ K) ∧
      (extremePoints ℝ (G ∩ -K)).ncard = (extremePoints ℝ (-G ∩ K)).ncard := by
  have heq : -G ∩ K = -(G ∩ -K) := by
    ext x; simp [and_comm]
  refine ⟨((hc.isFaceOf_neg hG).inter hK).of_subset hK inter_subset_right, heq, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro x ⟨hx1, _⟩ ⟨hx2, _⟩
    have : x ∈ G ∩ -G := ⟨hx2, hx1⟩
    rw [hc.inter_neg_eq_empty hG hGP] at this
    exact this
  · rw [heq, extremePoints_neg, Set.ncard_neg]

end CentralAt

end KalaiD5
