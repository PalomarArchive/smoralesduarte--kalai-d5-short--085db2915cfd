module

public import KalaiD5.Short.HypPolarFibre

@[expose] public section

/-!
# The projection of the polar fibre model: fibres and roofs

Blueprint node `lem:hyp-polar-fibre`, clause (c) (chapter `hyperplane.tex`); manuscript
`kalai_d5_reduced.tex` L155–L157 ("The polar fibre over `h ∈ Q°` is then given by `|z| ≤ 1` and
`|L(h) + tz| ≤ 1`").

General setting, with no dimension hypothesis and no finiteness: `Y` is a real vector space,
`Qo : Set Y`, `L : Module.Dual ℝ Y`, and `t : ℝ` with `0 < t`. Written inline, with no new definition:
* `X = {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}`;
* the upper roof `min 1 ((1 - r) / t)` and the lower roof `max (-1) ((-1 - r) / t)`, for `r = L h`.

For `Y = Module.Dual ℝ H`, `Qo = polar QH` and `L = Module.Dual.eval ℝ H a`, this `X` is the set `X` of
`KalaiD5.CentralAt.image_polar_eq_polarFibre` (via `Module.Dual.eval_apply`).

Main results (no hypothesis `t ≤ 1`):
* `mem_polarFibre_iff`: the fibre over `h` is `[max (-1) ((-1 - L h)/t), min 1 ((1 - L h)/t)]`;
* `max_le_min_roofs_iff`, `max_lt_min_roofs_iff`, `max_eq_min_roofs_iff`: the roofs compare as
  `|r| ≤ 1 + t`, `|r| < 1 + t`, `|r| = 1 + t`;
* `min_roof_eq_one_iff`, `max_roof_eq_neg_one_iff`: the roofs bend at `r = ±(1 - t)`;
* `image_fst_polarFibre`: `π '' X = Qo ∩ {|L| ≤ 1 + t}`;
* `exists_ne_mem_polarFibre_iff`: the fibre has two distinct points iff `h ∈ Qo` and
  `|L h| < 1 + t` (the fibre clause of `thick` in `KalaiD5/Geometry/ProjectionRoofs.lean`).
-/

open Set

namespace KalaiD5

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {Qo : Set Y} {L : Module.Dual ℝ Y} {t : ℝ}

/-- **Lemma `lem:hyp-polar-fibre` (c), the fibre.** The point `(h, z)` lies in
`X = {w | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}` iff `h ∈ Qo` and `z` lies between the
lower roof `max (-1) ((-1 - L h)/t)` and the upper roof `min 1 ((1 - L h)/t)`. -/
theorem mem_polarFibre_iff (ht : 0 < t) (h : Y) (z : ℝ) :
    (h, z) ∈ {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} ↔
      h ∈ Qo ∧ max (-1) ((-1 - L h) / t) ≤ z ∧ z ≤ min 1 ((1 - L h) / t) := by
  simp only [mem_ofPred_eq, abs_le, max_le_iff, le_min_iff, div_le_iff₀ ht, le_div_iff₀ ht]
  constructor
  · rintro ⟨hq, ⟨h1, h2⟩, h3, h4⟩
    refine ⟨hq, ⟨h1, ?_⟩, h2, ?_⟩ <;> linarith
  · rintro ⟨hq, ⟨h1, h2⟩, h3, h4⟩
    refine ⟨hq, ⟨h1, h3⟩, ?_, ?_⟩ <;> linarith

/-- The roofs do not cross iff `|r| ≤ 1 + t`. -/
theorem max_le_min_roofs_iff (ht : 0 < t) (r : ℝ) :
    max (-1) ((-1 - r) / t) ≤ min 1 ((1 - r) / t) ↔ |r| ≤ 1 + t := by
  have e1 : (-1 - r) / t ≤ (1 - r) / t := by gcongr; norm_num
  have a1 : -1 ≤ (1 - r) / t ↔ -t ≤ 1 - r := by rw [le_div_iff₀ ht]; constructor <;> intro h <;> linarith
  have a2 : (-1 - r) / t ≤ 1 ↔ -1 - r ≤ t := by rw [div_le_iff₀ ht]; constructor <;> intro h <;> linarith
  rw [max_le_iff, le_min_iff, le_min_iff, abs_le, a1, a2]
  constructor
  · rintro ⟨⟨_, h2⟩, h3, _⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by norm_num, by linarith⟩, by linarith, e1⟩

/-- The roofs are strictly separated iff `|r| < 1 + t`. -/
theorem max_lt_min_roofs_iff (ht : 0 < t) (r : ℝ) :
    max (-1) ((-1 - r) / t) < min 1 ((1 - r) / t) ↔ |r| < 1 + t := by
  have e1 : (-1 - r) / t < (1 - r) / t := by gcongr; norm_num
  have a1 : -1 < (1 - r) / t ↔ -t < 1 - r := by rw [lt_div_iff₀ ht]; constructor <;> intro h <;> linarith
  have a2 : (-1 - r) / t < 1 ↔ -1 - r < t := by rw [div_lt_iff₀ ht]; constructor <;> intro h <;> linarith
  rw [max_lt_iff, lt_min_iff, lt_min_iff, abs_lt, a1, a2]
  constructor
  · rintro ⟨⟨_, h2⟩, h3, _⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by norm_num, by linarith⟩, by linarith, e1⟩

/-- The upper roof equals `1` iff `r ≤ 1 - t`. -/
theorem min_roof_eq_one_iff (ht : 0 < t) (r : ℝ) :
    min 1 ((1 - r) / t) = 1 ↔ r ≤ 1 - t := by
  rw [min_eq_left_iff, le_div_iff₀ ht]
  constructor <;> intro h <;> linarith

/-- The lower roof equals `-1` iff `-(1 - t) ≤ r`. -/
theorem max_roof_eq_neg_one_iff (ht : 0 < t) (r : ℝ) :
    max (-1) ((-1 - r) / t) = -1 ↔ -(1 - t) ≤ r := by
  rw [max_eq_left_iff, div_le_iff₀ ht]
  constructor <;> intro h <;> linarith

/-- Where the roofs do not cross, they coincide iff `|r| = 1 + t`. -/
theorem max_eq_min_roofs_iff (ht : 0 < t) (r : ℝ) (hr : |r| ≤ 1 + t) :
    max (-1) ((-1 - r) / t) = min 1 ((1 - r) / t) ↔ |r| = 1 + t := by
  constructor
  · intro h
    by_contra hne
    have hlt : |r| < 1 + t := lt_of_le_of_ne hr hne
    exact (max_lt_min_roofs_iff ht r).2 hlt |>.ne h
  · intro h
    apply le_antisymm ((max_le_min_roofs_iff ht r).2 hr)
    rcases abs_cases r with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hr' : r = 1 + t := by rw [h1] at h; exact h
      have e1 : (1 - r) / t = -1 := by rw [hr']; field_simp; ring
      have e2 : (-1 - r) / t = -(2 + t) / t := by rw [hr']; ring_nf
      calc min 1 ((1 - r) / t) ≤ (1 - r) / t := min_le_right _ _
        _ = -1 := e1
        _ ≤ max (-1) ((-1 - r) / t) := le_max_left _ _
    · have hr' : r = -(1 + t) := by rw [h1] at h; linarith
      have e1 : (-1 - r) / t = 1 := by rw [hr']; field_simp; ring
      calc min 1 ((1 - r) / t) ≤ 1 := min_le_left _ _
        _ = (-1 - r) / t := e1.symm
        _ ≤ max (-1) ((-1 - r) / t) := le_max_right _ _

/-- **Lemma `lem:hyp-polar-fibre` (c), the projection.** `π '' X = Qo ∩ {|L| ≤ 1 + t}`. -/
theorem image_fst_polarFibre (ht : 0 < t) :
    Prod.fst '' {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} =
      Qo ∩ {h | |L h| ≤ 1 + t} := by
  ext h
  simp only [mem_image, mem_inter_iff, mem_ofPred_eq, Prod.exists, exists_and_right,
    exists_eq_right]
  constructor
  · rintro ⟨z, hz⟩
    have := (mem_polarFibre_iff (Qo := Qo) (L := L) ht h z).1 hz
    exact ⟨this.1, (max_le_min_roofs_iff ht _).1 (this.2.1.trans this.2.2)⟩
  · rintro ⟨hq, hL⟩
    refine ⟨max (-1) ((-1 - L h) / t), ?_⟩
    exact (mem_polarFibre_iff ht h _).2 ⟨hq, le_rfl, (max_le_min_roofs_iff ht _).2 hL⟩

/-- **Lemma `lem:hyp-polar-fibre` (c), thick fibres.** The fibre over `h` contains two distinct points
iff `h ∈ Qo` and `|L h| < 1 + t`. -/
theorem exists_ne_mem_polarFibre_iff (ht : 0 < t) (h : Y) :
    (∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧
        (h, z₁) ∈ {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1} ∧
        (h, z₂) ∈ {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}) ↔
      h ∈ Qo ∧ |L h| < 1 + t := by
  constructor
  · rintro ⟨z₁, z₂, hne, h1, h2⟩
    rw [mem_polarFibre_iff ht] at h1 h2
    refine ⟨h1.1, (max_lt_min_roofs_iff ht _).1 ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact lt_of_le_of_lt h1.2.1 (hlt.trans_le h2.2.2)
    · exact lt_of_le_of_lt h2.2.1 (hlt.trans_le h1.2.2)
  · rintro ⟨hq, hL⟩
    have hlt := (max_lt_min_roofs_iff ht _).2 hL
    exact ⟨_, _, hlt.ne, (mem_polarFibre_iff ht h _).2 ⟨hq, le_rfl, hlt.le⟩,
      (mem_polarFibre_iff ht h _).2 ⟨hq, hlt.le, le_rfl⟩⟩

end KalaiD5
