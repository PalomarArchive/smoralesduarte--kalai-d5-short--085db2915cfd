module

public import KalaiD5.Geometry.AffineTransport
public import KalaiD5.Geometry.CentralFaces
public import KalaiD5.Geometry.FaceProd
public import KalaiD5.Geometry.FaceStructure
public import KalaiD5.Hanner.Standard

@[expose] public section

/-!
# Faces of internal sums and of convex hulls of unions

Blueprint node `lem:hanner-facts` (`blueprint/src/chapters/incidence.tex`, the face descriptions
(F1), (R1), (F2), (R2) and the centre fact (S3)); manuscript `kalai_d5_reduced.tex`, L32–L38
("Product faces split", "symmetry would put the centre in both disjoint factors").

Let `V W : Submodule ℝ E` be disjoint subspaces of a real vector space `E` (no dimension
hypothesis).

* `injective_coprod_subtype_of_disjoint`: the sum map `σ (v, w) = v + w` on `V × W` is injective.
* (F1) `IsFaceOf.exists_eq_add_of_disjoint`: for `A ⊆ V`, `B ⊆ W`, every face of `A + B` is
  `A' + B'` with `A'` a face of `A` and `B'` a face of `B`. Proof: `A + B = σ (A₀ ×ˢ B₀)`; pull the
  face back along `σ` (`IsFaceOf.preimage_of_injective`), split it as a product
  (`IsFaceOf.eq_prod`, `IsFaceOf.fst_image`, `IsFaceOf.snd_image`) and push the factors forward
  along the inclusions (`isFaceOf_image_iff_of_injective`); `σ (X ×ˢ Y) = X + Y` is the library's
  `image_coprod_prod` (`KalaiD5.Hanner.Standard`).
* (R1) `finrank_vectorSpan_add_of_disjoint`: for nonempty polytopes `A ⊆ V`, `B ⊆ W`,
  `dim (A + B) = dim A + dim B`, from `vectorSpan_add_of_nonempty`
  (`vs (A + B) = vs A ⊔ vs B`) and `Submodule.finrank_sup_add_finrank_inf_eq`.
* (F2) `IsFaceOf.eq_convexHull_union_inter`: for polytopes `A`, `B` (no subspace hypothesis) and a
  face `G` of `conv (A ∪ B)`, `G = conv ((G ∩ A) ∪ (G ∩ B))`, from `IsFaceOf.eq_convexHull_inter`
  applied to the finite set `vert A ∪ vert B`. (The traces `G ∩ A`, `G ∩ B` are faces of `A`, `B`
  by the library's `IsFaceOf.inter_of_subset` in `KalaiD5.Geometry.VertexRemoval`.)
* (R2) `finrank_vectorSpan_convexHull_union_le`: for nonempty polytopes `A`, `B`,
  `dim conv (A ∪ B) ≤ dim A + dim B + 1`, from `AffineSubspace.span_union` and
  `AffineSubspace.direction_sup`.
* (S3 at a general centre) `CentralAt.eq_of_center_mem`: a face of a set centred at `c` that
  contains `c` is the whole set; by translation from `CentralAt.eq_of_zero_mem`.

Everything here is general: no reference to the dimension-five ambient space.
-/

open Set Pointwise Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {V W : Submodule ℝ E}

/-! ### The sum map of two disjoint subspaces -/

/-- For disjoint subspaces `V`, `W`, the sum map `σ (v, w) = v + w` on `V × W` is injective:
its kernel is `ker V.subtype × ker W.subtype = 0` (`LinearMap.ker_coprod_of_disjoint_range`). -/
theorem injective_coprod_subtype_of_disjoint (hVW : Disjoint V W) :
    Function.Injective (V.subtype.coprod W.subtype) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range _ _ (by simpa using hVW),
    Submodule.ker_subtype, Submodule.ker_subtype, Submodule.prod_bot]

/-- A subset of a subspace `V` is the image of its preimage under the inclusion of `V`. -/
private theorem image_subtype_preimage_of_subset {A : Set E} (hAV : A ⊆ V) :
    V.subtype '' (V.subtype ⁻¹' A) = A :=
  image_preimage_eq_of_subset (by rwa [Submodule.coe_subtype, Subtype.range_coe])

/-! ### (F1) Faces of an internal sum -/

/-- **(F1) Faces of an internal sum split.** For disjoint subspaces `V`, `W`, `A ⊆ V` and
`B ⊆ W`, every face `F` of `A + B` is `A' + B'` with `A'` a face of `A` and `B'` a face of `B`. -/
theorem IsFaceOf.exists_eq_add_of_disjoint (hVW : Disjoint V W) {A B F : Set E} (hAV : A ⊆ V)
    (hBW : B ⊆ W) (hF : IsFaceOf F (A + B)) :
    ∃ A' B' : Set E, IsFaceOf A' A ∧ IsFaceOf B' B ∧ F = A' + B' := by
  set σ := V.subtype.coprod W.subtype
  have hσ : Function.Injective σ := injective_coprod_subtype_of_disjoint hVW
  set A₀ : Set V := V.subtype ⁻¹' A
  set B₀ : Set W := W.subtype ⁻¹' B
  have hA : V.subtype '' A₀ = A := image_subtype_preimage_of_subset hAV
  have hB : W.subtype '' B₀ = B := image_subtype_preimage_of_subset hBW
  have hAB : σ.toAffineMap '' (A₀ ×ˢ B₀) = A + B := by
    rw [LinearMap.coe_toAffineMap, image_coprod_prod, hA, hB]
  rw [← hAB] at hF
  obtain ⟨hH, hHF⟩ := hF.preimage_of_injective σ.toAffineMap hσ
  set H := σ.toAffineMap ⁻¹' F
  have hinjV : Function.Injective V.subtype.toAffineMap := Subtype.val_injective
  have hinjW : Function.Injective W.subtype.toAffineMap := Subtype.val_injective
  refine ⟨V.subtype '' (Prod.fst '' H), W.subtype '' (Prod.snd '' H), ?_, ?_, ?_⟩
  · rw [← hA]
    exact (isFaceOf_image_iff_of_injective V.subtype.toAffineMap hinjV).2 hH.fst_image
  · rw [← hB]
    exact (isFaceOf_image_iff_of_injective W.subtype.toAffineMap hinjW).2 hH.snd_image
  · rw [← hHF, hH.eq_prod, LinearMap.coe_toAffineMap, image_coprod_prod, ← hH.eq_prod]

/-! ### (R1) Dimension of an internal sum -/

/-- The vector span of a Minkowski sum of nonempty sets is the sum of the vector spans:
`(a + b) - (a₁ + b₁) = (a - a₁) + (b - b₁)`, and `a - a₁ = (a + b₀) - (a₁ + b₀)`. -/
theorem vectorSpan_add_of_nonempty {A B : Set E} (hAne : A.Nonempty) (hBne : B.Nonempty) :
    vectorSpan ℝ (A + B) = vectorSpan ℝ A ⊔ vectorSpan ℝ B := by
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀⟩ := hBne
  refine le_antisymm (Submodule.span_le.2 ?_) (sup_le (Submodule.span_le.2 ?_)
    (Submodule.span_le.2 ?_))
  · rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, _, ⟨a₁, ha₁, b₁, hb₁, rfl⟩, rfl⟩
    have : a + b -ᵥ (a₁ + b₁) = (a -ᵥ a₁) + (b -ᵥ b₁) := by
      simp only [vsub_eq_sub]; abel
    dsimp only
    rw [SetLike.mem_coe, this]
    exact Submodule.add_mem_sup (vsub_mem_vectorSpan ℝ ha ha₁) (vsub_mem_vectorSpan ℝ hb hb₁)
  · rintro _ ⟨a, ha, a₁, ha₁, rfl⟩
    have : a -ᵥ a₁ = (a + b₀) -ᵥ (a₁ + b₀) := by simp only [vsub_eq_sub]; abel
    dsimp only
    rw [SetLike.mem_coe, this]
    exact vsub_mem_vectorSpan ℝ (add_mem_add ha hb₀) (add_mem_add ha₁ hb₀)
  · rintro _ ⟨b, hb, b₁, hb₁, rfl⟩
    have : b -ᵥ b₁ = (a₀ + b) -ᵥ (a₀ + b₁) := by simp only [vsub_eq_sub]; abel
    dsimp only
    rw [SetLike.mem_coe, this]
    exact vsub_mem_vectorSpan ℝ (add_mem_add ha₀ hb) (add_mem_add ha₀ hb₁)

/-- The vector span of a subset of a subspace `V` lies in `V`. -/
theorem vectorSpan_le_of_subset_submodule {A : Set E} (hAV : A ⊆ V) : vectorSpan ℝ A ≤ V :=
  Submodule.span_le.2 fun _ ⟨_, ha, _, ha₁, h⟩ ↦ h ▸ V.sub_mem (hAV ha) (hAV ha₁)

/-- **(R1) Dimension of an internal sum.** For disjoint subspaces `V`, `W` and nonempty
polytopes `A ⊆ V`, `B ⊆ W`, `dim (A + B) = dim A + dim B`. -/
theorem finrank_vectorSpan_add_of_disjoint (hVW : Disjoint V W) {A B : Set E}
    (hA : PolytopeSet A) (hB : PolytopeSet B) (hAV : A ⊆ V) (hBW : B ⊆ W) (hAne : A.Nonempty)
    (hBne : B.Nonempty) :
    finrank ℝ (vectorSpan ℝ (A + B)) = finrank ℝ (vectorSpan ℝ A) + finrank ℝ (vectorSpan ℝ B) := by
  have := hA.finiteDimensional_vectorSpan
  have := hB.finiteDimensional_vectorSpan
  have hdisj : Disjoint (vectorSpan ℝ A) (vectorSpan ℝ B) :=
    hVW.mono (vectorSpan_le_of_subset_submodule hAV) (vectorSpan_le_of_subset_submodule hBW)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ A) (vectorSpan ℝ B)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at h
  rw [vectorSpan_add_of_nonempty hAne hBne, h]

/-! ### (F2) Faces of the convex hull of a union -/

/-- **(F2) Faces of a convex hull of a union.** For polytopes `A`, `B` and a face `G` of
`conv (A ∪ B)`, `G = conv ((G ∩ A) ∪ (G ∩ B))`. -/
theorem IsFaceOf.eq_convexHull_union_inter {A B G : Set E} (hA : PolytopeSet A)
    (hB : PolytopeSet B) (hG : IsFaceOf G (convexHull ℝ (A ∪ B))) :
    G = convexHull ℝ ((G ∩ A) ∪ (G ∩ B)) := by
  set S : Finset E := (hA.extremePoints_finite.union hB.extremePoints_finite).toFinset
  have hS : (S : Set E) = Set.extremePoints ℝ A ∪ Set.extremePoints ℝ B := by simp [S]
  have hC : convexHull ℝ (A ∪ B) = convexHull ℝ (S : Set E) := by
    conv_lhs => rw [← hA.convexHull_extremePoints, ← hB.convexHull_extremePoints]
    rw [convexHull_convexHull_union_left, convexHull_convexHull_union_right, hS]
  rw [hC] at hG
  refine Subset.antisymm ?_ (convexHull_min (union_subset inter_subset_left inter_subset_left)
    hG.convex)
  conv_lhs => rw [hG.eq_convexHull_inter]
  refine convexHull_mono fun x ⟨hxS, hxG⟩ ↦ ?_
  rw [hS] at hxS
  rcases hxS with hx | hx
  · exact Or.inl ⟨hxG, hx.1⟩
  · exact Or.inr ⟨hxG, hx.1⟩

/-! ### (R2) Dimension of the convex hull of a union -/

/-- **(R2) Dimension of a convex hull of a union.** For nonempty polytopes `A`, `B`,
`dim conv (A ∪ B) ≤ dim A + dim B + 1`. -/
theorem finrank_vectorSpan_convexHull_union_le {A B : Set E} (hA : PolytopeSet A)
    (hB : PolytopeSet B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    finrank ℝ (vectorSpan ℝ (convexHull ℝ (A ∪ B))) ≤
      finrank ℝ (vectorSpan ℝ A) + finrank ℝ (vectorSpan ℝ B) + 1 := by
  have := hA.finiteDimensional_vectorSpan
  have := hB.finiteDimensional_vectorSpan
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀⟩ := hBne
  have hdir : vectorSpan ℝ (convexHull ℝ (A ∪ B)) =
      vectorSpan ℝ A ⊔ vectorSpan ℝ B ⊔ ℝ ∙ (b₀ -ᵥ a₀) := by
    rw [← direction_affineSpan, affineSpan_convexHull, AffineSubspace.span_union,
      AffineSubspace.direction_sup (mem_affineSpan ℝ ha₀) (mem_affineSpan ℝ hb₀),
      direction_affineSpan, direction_affineSpan]
  rw [hdir]
  calc finrank ℝ ↥(vectorSpan ℝ A ⊔ vectorSpan ℝ B ⊔ ℝ ∙ (b₀ -ᵥ a₀))
      ≤ finrank ℝ ↥(vectorSpan ℝ A ⊔ vectorSpan ℝ B) + finrank ℝ ↥(ℝ ∙ (b₀ -ᵥ a₀)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ finrank ℝ (vectorSpan ℝ A) + finrank ℝ (vectorSpan ℝ B) + 1 := by
        gcongr
        · exact Submodule.finrank_add_le_finrank_add_finrank _ _
        · exact (finrank_span_le_card ({b₀ -ᵥ a₀} : Set E)).trans (by simp)

/-! ### (S3) A face through the centre -/

/-- **(S3) at a general centre.** A face of a set centrally symmetric about `c` that contains `c`
is the whole set: translate by `-c` and apply `CentralAt.eq_of_zero_mem`. -/
theorem CentralAt.eq_of_center_mem {c : E} {Y G : Set E} (hc : CentralAt c Y)
    (hG : IsFaceOf G Y) (hcG : c ∈ G) : G = Y := by
  let e : E ≃ᵃ[ℝ] E := AffineEquiv.constVAdd ℝ E (-c)
  have he : ∀ x, e x = -c + x := fun _ ↦ rfl
  have hc0 : CentralAt 0 (e '' Y) := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨AffineEquiv.pointReflection ℝ c y, hc y hy, ?_⟩
    simp only [he, AffineEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
    abel
  have h0 : (0 : E) ∈ e '' G := ⟨c, hcG, by rw [he, neg_add_cancel]⟩
  exact (image_injective.2 e.injective) (hc0.eq_of_zero_mem (hG.image e) h0)

end KalaiD5
