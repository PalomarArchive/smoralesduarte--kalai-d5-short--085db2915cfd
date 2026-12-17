module

public import Mathlib

@[expose] public section

/-!
# The fibre shear and the bipyramid over a prism

Blueprint node `lem:hyp-conclusion`, clauses (a) and (b) (chapter `hyperplane.tex`);
manuscript `kalai_d5_reduced.tex` L189–L191 ("After a shear `K = A × bipyr(B)` with apices at `±2`.
The fibre in coordinate `z + L/2` has radius `1 - |L|/2`, giving
`P° = A × bipyr(B × [-1,1])`").

This file is the general part of the lemma: `F` is an arbitrary real vector space,
`L : Module.Dual ℝ F`, `ι h = (h, 0)` and `e₀ = (0, 1)` in `F × ℝ`. Nothing here depends on
dimension five; the instantiation is `CentralAt.exists_linearEquiv_image_polar_eq_of_faceCount_eq`
in `KalaiD5/Short/HypConclusion.lean`.

* `abs_add_abs_le_iff`: `|w| + |x| ≤ c ↔ |w - x| ≤ c ∧ |w + x| ≤ c`
  (that is, `max(|w - x|, |w + x|) = |w| + |x|`).
* `exists_shear_image_eq` (a): the shear `Ψ (h, z) = (h, z + L h / 2)` is a linear automorphism of
  `F × ℝ` mapping `{(h, z) | h ∈ C, |z| ≤ 1, |L h + z| ≤ 1}` onto `{(h, w) | h ∈ C, |w| ≤ 1 - |L h|/2}`.
* `mem_convexHull_union_pair_iff`: for `M` convex with `0 ∈ M`, the points of
  `conv(M ∪ {u, -u})` are exactly the `(1 - |s|) • m + s • u` with `m ∈ M`, `|s| ≤ 1`.
* `setOf_abs_le_eq_add_convexHull` (b): if `L = 0` on `A` and on `B`, `B` is convex, `0 ∈ B` and
  `L o = 2`, then `{(h, w) | h ∈ A + conv(B ∪ {±o}), |w| ≤ 1 - |L h|/2}` is
  `ι(A) + conv((ι(B) + [-e₀, e₀]) ∪ {±ι(o)})`, i.e. `A × bipyr(B × [-1, 1])`.
-/

open Set Pointwise

namespace KalaiD5

/-- `max(|w - x|, |w + x|) = |w| + |x|`, in the form used for the fibre: `|w| + |x| ≤ c` iff
`|w - x| ≤ c` and `|w + x| ≤ c`. -/
theorem abs_add_abs_le_iff (w x c : ℝ) : |w| + |x| ≤ c ↔ |w - x| ≤ c ∧ |w + x| ≤ c := by
  rw [abs_le, abs_le]
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      cases abs_cases w <;> cases abs_cases x <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    cases abs_cases w <;> cases abs_cases x <;> linarith

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- **Lemma `lem:hyp-conclusion` (a), the shear.** For `L : F →ₗ ℝ` and any `C ⊆ F`, the map
`Ψ (h, z) = (h, z + L h / 2)` is a linear automorphism of `F × ℝ` (inverse
`(h, w) ↦ (h, w - L h / 2)`) mapping `{(h, z) | h ∈ C, |z| ≤ 1, |L h + z| ≤ 1}` onto
`{(h, w) | h ∈ C, |w| ≤ 1 - |L h| / 2}`: with `w = z + L h / 2` the two conditions read
`|w - L h / 2| ≤ 1` and `|w + L h / 2| ≤ 1`, i.e. `|w| + |L h| / 2 ≤ 1`
(`abs_add_abs_le_iff`). -/
theorem exists_shear_image_eq (L : Module.Dual ℝ F) (C : Set F) :
    ∃ Ψ : (F × ℝ) ≃ₗ[ℝ] (F × ℝ), (∀ h z, Ψ (h, z) = (h, z + L h / 2)) ∧
      Ψ '' {w : F × ℝ | w.1 ∈ C ∧ |w.2| ≤ 1 ∧ |L w.1 + w.2| ≤ 1} =
        {w : F × ℝ | w.1 ∈ C ∧ |w.2| ≤ 1 - |L w.1| / 2} := by
  let Ψ : (F × ℝ) ≃ₗ[ℝ] (F × ℝ) :=
    { toFun := fun w ↦ (w.1, w.2 + L w.1 / 2)
      map_add' := fun v w ↦ by
        ext
        · rfl
        · simp only [Prod.snd_add, Prod.fst_add, map_add]
          ring
      map_smul' := fun c w ↦ by
        ext
        · rfl
        · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, smul_eq_mul, RingHom.id_apply]
          ring
      invFun := fun w ↦ (w.1, w.2 - L w.1 / 2)
      left_inv := fun w ↦ by simp
      right_inv := fun w ↦ by simp }
  refine ⟨Ψ, fun h z ↦ rfl, ?_⟩
  rw [LinearEquiv.image_eq_preimage_symm]
  ext ⟨h, w⟩
  have hsymm : Ψ.symm (h, w) = (h, w - L h / 2) := rfl
  simp only [mem_preimage, hsymm, mem_ofPred_eq]
  have key := abs_add_abs_le_iff w (L h / 2) 1
  rw [abs_div, abs_two] at key
  constructor
  · rintro ⟨hC, h1, h2⟩
    refine ⟨hC, ?_⟩
    have : L h + (w - L h / 2) = w + L h / 2 := by ring
    rw [this] at h2
    linarith [key.2 ⟨h1, h2⟩]
  · rintro ⟨hC, h1⟩
    obtain ⟨h2, h3⟩ := key.1 (by linarith)
    refine ⟨hC, h2, ?_⟩
    have : L h + (w - L h / 2) = w + L h / 2 := by ring
    rwa [this]

/-- For `M` convex with `0 ∈ M`, nonnegative weights `c₁ + c₂ ≤ 1` keep `c₁ • m₁ + c₂ • m₂` in
`M` (a convex combination of `m₁`, `m₂` and `0`). -/
theorem smul_add_smul_mem_of_convex_of_zero_mem {M : Set F} (hM : Convex ℝ M) (h0 : (0 : F) ∈ M)
    {m₁ m₂ : F} (hm₁ : m₁ ∈ M) (hm₂ : m₂ ∈ M) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc : c₁ + c₂ ≤ 1) : c₁ • m₁ + c₂ • m₂ ∈ M := by
  rcases (add_nonneg hc₁ hc₂).eq_or_lt with he | he
  · have h1 : c₁ = 0 := by linarith
    have h2 : c₂ = 0 := by linarith
    simpa [h1, h2] using h0
  · have hmem : (c₁ / (c₁ + c₂)) • m₁ + (c₂ / (c₁ + c₂)) • m₂ ∈ M :=
      hM hm₁ hm₂ (div_nonneg hc₁ he.le) (div_nonneg hc₂ he.le) (by field_simp)
    have := hM.smul_mem_of_zero_mem h0 hmem ⟨he.le, hc⟩
    convert this using 1
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ he.ne', mul_div_cancel₀ _ he.ne']

/-- For `M` convex with `0 ∈ M` and any vector `u`, the points of `conv(M ∪ {u, -u})` are exactly
the points `(1 - |s|) • m + s • u` with `m ∈ M` and `|s| ≤ 1` (blueprint, proof of
`lem:hyp-conclusion` (b)). -/
theorem mem_convexHull_union_pair_iff {M : Set F} (hM : Convex ℝ M) (h0 : (0 : F) ∈ M) (u x : F) :
    x ∈ convexHull ℝ (M ∪ {u, -u}) ↔
      ∃ m ∈ M, ∃ s : ℝ, |s| ≤ 1 ∧ x = (1 - |s|) • m + s • u := by
  set T := {x : F | ∃ m ∈ M, ∃ s : ℝ, |s| ≤ 1 ∧ x = (1 - |s|) • m + s • u} with hT
  change x ∈ convexHull ℝ (M ∪ {u, -u}) ↔ x ∈ T
  revert x
  rw [← Set.ext_iff]
  apply subset_antisymm
  · -- `T` is convex and contains `M ∪ {u, -u}`
    refine convexHull_min ?_ ?_
    · rintro y (hy | rfl | rfl)
      · exact ⟨y, hy, 0, by simp, by simp⟩
      · exact ⟨0, h0, 1, by simp, by simp⟩
      · exact ⟨0, h0, -1, by simp, by simp⟩
    · rintro _ ⟨m₁, hm₁, s₁, hs₁, rfl⟩ _ ⟨m₂, hm₂, s₂, hs₂, rfl⟩ α β hα hβ hαβ
      set s := α * s₁ + β * s₂ with hs
      set c₁ := α * (1 - |s₁|) with hc₁
      set c₂ := β * (1 - |s₂|) with hc₂
      have hc₁0 : 0 ≤ c₁ := mul_nonneg hα (by linarith)
      have hc₂0 : 0 ≤ c₂ := mul_nonneg hβ (by linarith)
      have habs : |s| ≤ α * |s₁| + β * |s₂| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
      have hcs : c₁ + c₂ ≤ 1 - |s| := by
        rw [hc₁, hc₂]
        nlinarith
      have hs1 : |s| ≤ 1 := by
        have : α * |s₁| + β * |s₂| ≤ 1 := by nlinarith
        linarith
      have hsum : α • ((1 - |s₁|) • m₁ + s₁ • u) + β • ((1 - |s₂|) • m₂ + s₂ • u) =
          (c₁ • m₁ + c₂ • m₂) + s • u := by
        simp only [smul_add, smul_smul, hc₁, hc₂, hs, add_smul]
        abel
      rw [hsum]
      rcases (sub_nonneg.2 hs1).eq_or_lt with hd | hd
      · -- `|s| = 1`: the `M`-part vanishes
        have h1 : c₁ = 0 := by linarith
        have h2 : c₂ = 0 := by linarith
        exact ⟨0, h0, s, hs1, by rw [h1, h2, ← hd]; simp⟩
      · refine ⟨(c₁ / (1 - |s|)) • m₁ + (c₂ / (1 - |s|)) • m₂,
          smul_add_smul_mem_of_convex_of_zero_mem hM h0 hm₁ hm₂ (div_nonneg hc₁0 hd.le) (div_nonneg hc₂0 hd.le)
            (by rw [← add_div, div_le_one hd]; exact hcs), s, hs1, ?_⟩
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne']
  · -- conversely, such points are convex combinations of `m`, `u`, `-u`
    rintro _ ⟨m, hm, s, hs, rfl⟩
    have hmH : m ∈ convexHull ℝ (M ∪ {u, -u}) := subset_convexHull ℝ _ (Or.inl hm)
    rcases le_total 0 s with hs0 | hs0
    · have huH : u ∈ convexHull ℝ (M ∪ {u, -u}) := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
      rw [abs_of_nonneg hs0] at hs ⊢
      exact (convex_convexHull ℝ _) hmH huH (by linarith) hs0 (by ring)
    · have huH : -u ∈ convexHull ℝ (M ∪ {u, -u}) :=
        subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
      rw [abs_of_nonpos hs0] at hs ⊢
      have : (1 - -s) • m + (-s) • (-u) ∈ convexHull ℝ (M ∪ {u, -u}) :=
        (convex_convexHull ℝ (M ∪ {u, -u})) hmH huH (by linarith) (neg_nonneg.2 hs0) (by ring)
      rwa [smul_neg, neg_smul, neg_neg] at this

/-- A point of the segment `[-e₀, e₀]`, `e₀ = (0, 1)`, is `(0, r)` with `|r| ≤ 1`, and conversely. -/
theorem mem_segment_neg_zero_one_iff (y : F × ℝ) :
    y ∈ segment ℝ (-((0 : F), (1 : ℝ))) ((0 : F), (1 : ℝ)) ↔ y.1 = 0 ∧ |y.2| ≤ 1 := by
  constructor
  · rintro ⟨α, β, hα, hβ, hαβ, rfl⟩
    simp only [Prod.smul_mk, Prod.neg_mk, neg_zero, smul_zero, Prod.mk_add_mk, add_zero,
      smul_eq_mul, true_and]
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨y₁, r⟩ := y
    rintro ⟨rfl, hr⟩
    rw [abs_le] at hr
    refine ⟨(1 - r) / 2, (1 + r) / 2, by linarith, by linarith, by ring, ?_⟩
    simp only [Prod.smul_mk, Prod.neg_mk, neg_zero, smul_zero, Prod.mk_add_mk, add_zero,
      smul_eq_mul, Prod.mk.injEq, true_and]
    ring

/-- **Lemma `lem:hyp-conclusion` (b), `P° = A × bipyr(B × [-1, 1])`.** Let `L : F →ₗ ℝ` vanish on
`A` and on `B`, let `B` be convex with `0 ∈ B`, and let `L o = 2`. With `ι h = (h, 0)` and
`e₀ = (0, 1)`, the set `{(h, w) | h ∈ A + conv(B ∪ {o, -o}), |w| ≤ 1 - |L h| / 2}` equals
`ι(A) + conv((ι(B) + [-e₀, e₀]) ∪ {ι o, -ι o})`. Proof: by `mem_convexHull_union_pair_iff` for
`M = B`, `u = o`, a point of `A + conv(B ∪ {±o})` is `a + (1 - |s|) b + s o` with `L` value `2 s`;
writing `w = (1 - |s|) w'` with `|w'| ≤ 1`, the point is `ι a + (1 - |s|) (b, w') + s ι o`, which is
`mem_convexHull_union_pair_iff` for `M = ι(B) + [-e₀, e₀]`, `u = ι o`. -/
theorem setOf_abs_le_eq_add_convexHull (L : Module.Dual ℝ F) {A B : Set F}
    (hA : ∀ x ∈ A, L x = 0) (hB : ∀ x ∈ B, L x = 0) (hBc : Convex ℝ B) (hB0 : (0 : F) ∈ B)
    {o : F} (ho : L o = 2) :
    {w : F × ℝ | w.1 ∈ A + convexHull ℝ (B ∪ {o, -o}) ∧ |w.2| ≤ 1 - |L w.1| / 2} =
      (fun h : F ↦ (h, (0 : ℝ))) '' A +
        convexHull ℝ (((fun h : F ↦ (h, (0 : ℝ))) '' B +
            segment ℝ (-((0 : F), (1 : ℝ))) ((0 : F), (1 : ℝ))) ∪
          {(o, (0 : ℝ)), -(o, (0 : ℝ))}) := by
  set B' := (fun h : F ↦ (h, (0 : ℝ))) '' B + segment ℝ (-((0 : F), (1 : ℝ))) ((0 : F), (1 : ℝ))
    with hB'
  have hB'c : Convex ℝ B' := by
    refine Convex.add ?_ (convex_segment _ _)
    exact hBc.linear_image (LinearMap.inl ℝ F ℝ)
  have hB'0 : (0 : F × ℝ) ∈ B' := by
    refine ⟨(0, 0), ⟨0, hB0, rfl⟩, (0, 0), (mem_segment_neg_zero_one_iff _).2 ⟨rfl, by simp⟩, ?_⟩
    simp
  have hmemB' : ∀ y : F × ℝ, y ∈ B' ↔ y.1 ∈ B ∧ |y.2| ≤ 1 := by
    intro y
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, z, hz, rfl⟩
      obtain ⟨hz1, hz2⟩ := (mem_segment_neg_zero_one_iff z).1 hz
      simpa [hz1] using ⟨hb, hz2⟩
    · rintro ⟨hb, hr⟩
      exact ⟨(y.1, 0), ⟨y.1, hb, rfl⟩, (0, y.2), (mem_segment_neg_zero_one_iff _).2 ⟨rfl, hr⟩,
        by simp⟩
  -- the `L`-value of `a + (1 - |s|) b + s o`
  have hLval : ∀ a ∈ A, ∀ b ∈ B, ∀ s : ℝ, L (a + ((1 - |s|) • b + s • o)) = 2 * s := by
    intro a ha b hb s
    rw [map_add, map_add, map_smul, map_smul, hA a ha, hB b hb, ho, smul_eq_mul, smul_eq_mul]
    ring
  ext ⟨h, w⟩
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨⟨a, ha, y, hy, rfl⟩, hw⟩
    obtain ⟨b, hb, s, hs, rfl⟩ := (mem_convexHull_union_pair_iff hBc hB0 o y).1 hy
    rw [hLval a ha b hb s, abs_mul, abs_two] at hw
    have hw' : |w| ≤ 1 - |s| := by linarith
    -- `w = (1 - |s|) w'` with `|w'| ≤ 1`
    obtain ⟨w', hw'1, hww'⟩ : ∃ w' : ℝ, |w'| ≤ 1 ∧ w = (1 - |s|) * w' := by
      rcases (sub_nonneg.2 hs).eq_or_lt with hd | hd
      · refine ⟨0, by simp, ?_⟩
        rw [← hd] at hw'
        simpa using abs_nonpos_iff.1 hw'
      · refine ⟨w / (1 - |s|), ?_, by field_simp⟩
        rw [abs_div, abs_of_pos hd, div_le_one hd]
        exact hw'
    refine ⟨(a, 0), ⟨a, ha, rfl⟩, (1 - |s|) • (b, w') + s • (o, 0), ?_, ?_⟩
    · exact (mem_convexHull_union_pair_iff hB'c hB'0 (o, 0) _).2
        ⟨(b, w'), (hmemB' _).2 ⟨hb, hw'1⟩, s, hs, rfl⟩
    · simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero, zero_add,
        hww']
  · rintro ⟨_, ⟨a, ha, rfl⟩, z, hz, hsum⟩
    obtain ⟨m, hm, s, hs, rfl⟩ := (mem_convexHull_union_pair_iff hB'c hB'0 (o, 0) z).1 hz
    obtain ⟨hb, hr⟩ := (hmemB' m).1 hm
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hsum
    refine ⟨⟨a, ha, (1 - |s|) • m.1 + s • o,
      (mem_convexHull_union_pair_iff hBc hB0 o _).2 ⟨m.1, hb, s, hs, rfl⟩, rfl⟩, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, zero_add, smul_eq_mul]
    rw [hLval a ha m.1 hb s, mul_zero, add_zero, abs_mul, abs_mul, abs_two,
      abs_of_nonneg (by linarith : 0 ≤ 1 - |s|)]
    nlinarith [abs_nonneg m.2, abs_nonneg s]

end KalaiD5
