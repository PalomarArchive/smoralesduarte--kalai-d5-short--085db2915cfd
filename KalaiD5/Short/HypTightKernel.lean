module

public import KalaiD5.Short.HypSlackKernel
public import KalaiD5.Geometry.FaceInterval
public import KalaiD5.Geometry.FaceStructure
public import KalaiD5.Geometry.VertexFigure

@[expose] public section

/-!
# Uniqueness of the kernel cofaces and the kernel traces at `t = 1`

Blueprint node `lem:hyp-tight` (d), (e) (chapter `hyperplane.tex`); manuscript
`kalai_d5_reduced.tex` L175–L181.

General setting of `KalaiD5.Short.HypSlackKernel`, with no new definition and no dimension
hypothesis: `Y` is a real vector space, `Qo : Set Y`, `L : Module.Dual ℝ Y`, `t : ℝ`. The local
notations `𝐗`, `𝐊`, `off[·]`, `up[·]`, `low[·]`, `wt[·]` are copied verbatim from that file (purely
syntactic abbreviations; `up`, `low`, `wt` are not used below but kept for uniformity). Every
theorem takes exactly the hypotheses of `PolytopeSet.kernel_tight_of_faceCount_eq`: `X` is a
polytope, `t = 1`, the cofaces `cp B`, `cm B` of `B ∈ 𝒵` with the first two conjuncts of
`PolytopeSet.exists_kernel_cofaces`, and `s(X) = s(K) + 6 s(K ∩ ker L)`.

* `PolytopeSet.eq_kernel_coface_pos_of_faceCount_eq`, `…_neg_…` (`lem:hyp-tight` (d), uniqueness):
  a face `G'` of `K` with `G' ∩ ker L = B`, `±L ≥ 0` on `G'` and `G' ⊄ ker L` is `cp B` (resp.
  `cm B`). It contains `B ≠ ∅`, so it is off the outer levels; it is neither in `𝒞` nor in `𝒵`, so by
  the first conjunct of `PolytopeSet.kernel_tight_of_faceCount_eq` it is `cp B''` or `cm B''`; the
  sign excludes one case and `B'' = cp B'' ∩ ker L = G' ∩ ker L = B`.
* `PolytopeSet.finrank_vectorSpan_kernel_cofaces_of_faceCount_eq` (`lem:hyp-tight` (d), dimension):
  `dim B^± = dim B + 1`. Since `B ⊊ B^±`, `rk B < rk B^±` (`Face.rank_strictMono`); if the gap were
  at least `2`, the interval `[B, B^±]` would be the face poset of a polytope of rank `≥ 2`
  (`PolytopeSet.exists_orderIso_Icc`), whose vertex (`PolytopeSet.extremePoints_nonempty`) gives a
  face strictly between `B` and `B^±`, contradicting the uniqueness.
* `PolytopeSet.kernel_trace_of_faceCount_eq` (`lem:hyp-tight` (e)): for a face `G` of `K` off the
  outer levels with `G ⊄ ker L`, `G ∩ ker L` is a nonempty face of `K ∩ ker L` of dimension
  `dim G - 1`. The face property is `IsFaceOf.inter_convex`; by
  `PolytopeSet.kernel_tight_of_faceCount_eq`, `G` crosses `ker L` (nonempty by
  `inter_hyperplane_nonempty_of_convex`, dimension by
  `PolytopeSet.finrank_vectorSpan_inter_hyperplane_add_one_of_forall_ne` for the polytope `G`,
  `g = L`, `δ = 0`) or is a coface `B^±` (then `G ∩ ker L = B` and the dimension is the previous
  item).
-/

open Set Module

namespace KalaiD5

/-! ### A rank gap of one -/

/-- In the face poset of a polytope, if `F < G` and every face `H` with `F < H ≤ G` equals `G`, then
`rk G = rk F + 1`. If the gap were at least `2`, the interval `[F, G]` would be the face poset of a
polytope `Y'` of rank at least `2` (`PolytopeSet.exists_orderIso_Icc`), and the face `{y}` of a
vertex `y` of `Y'` (`PolytopeSet.extremePoints_nonempty`) would give a face of rank `rk F + 1`
strictly between `F` and `G`. -/
private theorem rank_eq_add_one_of_forall_lt_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (hX : PolytopeSet X) {F G : Face X} (hFG : F < G)
    (h : ∀ H : Face X, F < H → H ≤ G → H = G) : G.rank = F.rank + 1 := by
  have hlt := Face.rank_strictMono hX hFG
  by_contra hne
  obtain ⟨Y', hY', Ψ, hΨ⟩ := hX.exists_orderIso_Icc hFG.le
  have htop : (Ψ ⟨G, hFG.le, le_rfl⟩).rank + F.rank = G.rank := hΨ ⟨G, hFG.le, le_rfl⟩
  -- the polytope `Y'` is nonempty, since its face `Ψ G` has positive rank
  have hY'ne : Y'.Nonempty := by
    obtain ⟨y, hy⟩ : ((Ψ ⟨G, hFG.le, le_rfl⟩ : Face Y') : Set E).Nonempty := by
      rw [nonempty_iff_ne_empty, Ne, ← Face.rank_eq_zero_iff]
      omega
    exact ⟨y, (Ψ ⟨G, hFG.le, le_rfl⟩).isFaceOf.isExtreme.subset hy⟩
  -- a vertex `y` of `Y'` gives the face `{y}` of rank `1`, hence a face `H` of rank `rk F + 1`
  obtain ⟨y, hy⟩ := hY'.extremePoints_nonempty hY'ne
  obtain ⟨H, hH⟩ : ∃ H : Set.Icc F G, Ψ H = Face.ofExtremePoint hy :=
    ⟨Ψ.symm _, Ψ.apply_symm_apply _⟩
  have hHrk : (H : Face X).rank = F.rank + 1 := by
    have := hΨ H
    rw [hH, Face.rank_ofExtremePoint] at this
    omega
  have hFH : F < (H : Face X) := lt_of_le_of_ne H.2.1 fun e ↦ by rw [← e] at hHrk; omega
  have hHG : (H : Face X).rank = G.rank := by rw [h H hFH H.2.2]
  omega

/-! ### The setting -/

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {Qo : Set Y} {L : Module.Dual ℝ Y} {t : ℝ}

/- Local notations: syntactic abbreviations only, copied verbatim from
`KalaiD5.Short.HypSlackKernel`. Hygiene is off so that they refer to the section variables
`Y`, `Qo`, `L`, `t`. -/

-- The polar-fibre polytope `X`.
set_option hygiene false in
local notation "𝐗" => {w : Y × ℝ | w.1 ∈ Qo ∧ |w.2| ≤ 1 ∧ |L w.1 + t * w.2| ≤ 1}

-- Its projection `K = π '' X`.
set_option hygiene false in
local notation "𝐊" => Prod.fst '' 𝐗

-- `A` is off the outer levels `{L = ±(1 + t)}`.
set_option hygiene false in
local notation "off[" A "]" =>
  (¬ ∀ y ∈ (A : Set Y), L y = 1 + t) ∧ ¬ ∀ y ∈ (A : Set Y), L y = -(1 + t)

-- `up(A)`: the number of nonempty upper faces of `X` carried by `A`.
set_option hygiene false in
local notation "up[" A "]" =>
  Nat.card {F : Face 𝐗 // (F : Set (Y × ℝ)).Nonempty ∧
    (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
      ∀ A' : Face 𝐊, Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (A : Set Y) ⊆ (A' : Set Y)) ∧
    ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ → x + μ • ((0 : Y), (1 : ℝ)) ∉ 𝐗}

-- `low(A)`: the number of nonempty lower faces of `X` carried by `A`.
set_option hygiene false in
local notation "low[" A "]" =>
  Nat.card {F : Face 𝐗 // (F : Set (Y × ℝ)).Nonempty ∧
    (Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A : Set Y) ∧
      ∀ A' : Face 𝐊, Prod.fst '' (F : Set (Y × ℝ)) ⊆ (A' : Set Y) → (A : Set Y) ⊆ (A' : Set Y)) ∧
    ∀ x ∈ (F : Set (Y × ℝ)), ∀ μ : ℝ, 0 < μ → x - μ • ((0 : Y), (1 : ℝ)) ∉ 𝐗}

-- `w(A) = up(A) + low(A)` in `ℤ`.
set_option hygiene false in
local notation "wt[" A "]" => ((up[A] : ℕ) : ℤ) + ((low[A] : ℕ) : ℤ)

/-! ### Uniqueness of the kernel cofaces -/

/-- A face of `K` containing a point of `ker L` is off the outer levels when `t = 1`. -/
private theorem off_of_mem_ker (ht : t = 1) (A : Face 𝐊) {y : Y} (hy : y ∈ (A : Set Y))
    (hy0 : L y = 0) : off[A] := by
  subst ht
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h y hy
    linarith
  · have := h y hy
    linarith

/-- **`lem:hyp-tight` (d), uniqueness of `B⁺`.** In the setting of
`PolytopeSet.kernel_tight_of_faceCount_eq` (so `t = 1` and `s(X) = s(K) + 6 s(K ∩ ker L)`), let
`B ∈ 𝒵`. If `G'` is a face of `K` with `G' ∩ ker L = B`, `L ≥ 0` on `G'` and `G' ⊄ ker L`, then
`G' = cp B`. -/
theorem PolytopeSet.eq_kernel_coface_pos_of_faceCount_eq (hX : PolytopeSet 𝐗) (ht : t = 1)
    (cp cm : {A : Face 𝐊 // (A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0} → Face 𝐊)
    (hcp : ∀ B, (cp B : Set Y) ∩ {y | L y = 0} = (B.1 : Set Y) ∧
      (∀ y ∈ (cp B : Set Y), 0 ≤ L y) ∧ ∃ y ∈ (cp B : Set Y), 0 < L y)
    (hcm : ∀ B, (cm B : Set Y) ∩ {y | L y = 0} = (B.1 : Set Y) ∧
      (∀ y ∈ (cm B : Set Y), L y ≤ 0) ∧ ∃ y ∈ (cm B : Set Y), L y < 0)
    (heq : faceCount 𝐗 = faceCount 𝐊 + 6 * faceCount (𝐊 ∩ {y | L y = 0}))
    (B : {A : Face 𝐊 // (A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0}) (G' : Face 𝐊)
    (hG'B : (G' : Set Y) ∩ {y | L y = 0} = (B.1 : Set Y)) (hG'L : ∀ y ∈ (G' : Set Y), 0 ≤ L y)
    (hG'0 : ¬ ∀ y ∈ (G' : Set Y), L y = 0) : G' = cp B := by
  obtain ⟨y₀, hy₀⟩ := B.2.1
  have hy₀G' : y₀ ∈ (G' : Set Y) := (hG'B ▸ hy₀ : y₀ ∈ (G' : Set Y) ∩ {y | L y = 0}).1
  have hoff := off_of_mem_ker ht G' hy₀G' (B.2.2 y₀ hy₀)
  rcases (hX.kernel_tight_of_faceCount_eq ht cp cm hcp hcm heq).1 G' hoff with
    ⟨⟨x, hx, hxL⟩, -⟩ | ⟨-, h0⟩ | ⟨B'', hB''⟩ | ⟨B'', hB''⟩
  · -- not in `𝒞`: `L ≥ 0` on `G'`
    exact absurd (hG'L x hx) (not_le.2 hxL)
  · -- not in `𝒵`: `G' ⊄ ker L`
    exact absurd h0 hG'0
  · -- `G' = cp B''`, and `B'' = cp B'' ∩ ker L = G' ∩ ker L = B`
    have : B'' = B := Subtype.ext (SetLike.coe_injective (by rw [← (hcp B'').1, hB'', hG'B]))
    rw [← hB'', this]
  · -- `G' = cm B''` is excluded by the sign: `L ≤ 0` on `cm B''`
    push Not at hG'0
    obtain ⟨x, hx, hx0⟩ := hG'0
    have h1 := (hcm B'').2.1 x (hB'' ▸ hx)
    exact absurd (le_antisymm h1 (hG'L x hx)) hx0

/-- **`lem:hyp-tight` (d), uniqueness of `B⁻`.** In the setting of
`PolytopeSet.kernel_tight_of_faceCount_eq`, let `B ∈ 𝒵`. If `G'` is a face of `K` with
`G' ∩ ker L = B`, `L ≤ 0` on `G'` and `G' ⊄ ker L`, then `G' = cm B`. -/
theorem PolytopeSet.eq_kernel_coface_neg_of_faceCount_eq (hX : PolytopeSet 𝐗) (ht : t = 1)
    (cp cm : {A : Face 𝐊 // (A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0} → Face 𝐊)
    (hcp : ∀ B, (cp B : Set Y) ∩ {y | L y = 0} = (B.1 : Set Y) ∧
      (∀ y ∈ (cp B : Set Y), 0 ≤ L y) ∧ ∃ y ∈ (cp B : Set Y), 0 < L y)
    (hcm : ∀ B, (cm B : Set Y) ∩ {y | L y = 0} = (B.1 : Set Y) ∧
      (∀ y ∈ (cm B : Set Y), L y ≤ 0) ∧ ∃ y ∈ (cm B : Set Y), L y < 0)
    (heq : faceCount 𝐗 = faceCount 𝐊 + 6 * faceCount (𝐊 ∩ {y | L y = 0}))
    (B : {A : Face 𝐊 // (A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0}) (G' : Face 𝐊)
    (hG'B : (G' : Set Y) ∩ {y | L y = 0} = (B.1 : Set Y)) (hG'L : ∀ y ∈ (G' : Set Y), L y ≤ 0)
    (hG'0 : ¬ ∀ y ∈ (G' : Set Y), L y = 0) : G' = cm B := by
  obtain ⟨y₀, hy₀⟩ := B.2.1
  have hy₀G' : y₀ ∈ (G' : Set Y) := (hG'B ▸ hy₀ : y₀ ∈ (G' : Set Y) ∩ {y | L y = 0}).1
  have hoff := off_of_mem_ker ht G' hy₀G' (B.2.2 y₀ hy₀)
  rcases (hX.kernel_tight_of_faceCount_eq ht cp cm hcp hcm heq).1 G' hoff with
    ⟨-, ⟨x, hx, hxL⟩⟩ | ⟨-, h0⟩ | ⟨B'', hB''⟩ | ⟨B'', hB''⟩
  · -- not in `𝒞`: `L ≤ 0` on `G'`
    exact absurd (hG'L x hx) (not_le.2 hxL)
  · -- not in `𝒵`: `G' ⊄ ker L`
    exact absurd h0 hG'0
  · -- `G' = cp B''` is excluded by the sign: `L ≥ 0` on `cp B''`
    push Not at hG'0
    obtain ⟨x, hx, hx0⟩ := hG'0
    have h1 := (hcp B'').2.1 x (hB'' ▸ hx)
    exact absurd (le_antisymm (hG'L x hx) h1) hx0
  · -- `G' = cm B''`, and `B'' = cm B'' ∩ ker L = G' ∩ ker L = B`
    have : B'' = B := Subtype.ext (SetLike.coe_injective (by rw [← (hcm B'').1, hB'', hG'B]))
    rw [← hB'', this]

/-! ### The dimension of the kernel cofaces -/

/-- The rank step behind `lem:hyp-tight` (d): a face `C` of `K` with `C ∩ ker L = B` for a nonempty
face `B ⊆ ker L`, a point of `C` off `ker L`, and the uniqueness property (every face `G'` with
`G' ∩ ker L = B`, `C`'s sign of `L` on `G'` and `G' ⊄ ker L` is `C`, expressed for the faces
`B < G' ≤ C`), has `dim C = dim B + 1`. -/
private theorem finrank_vectorSpan_coface (hK : PolytopeSet 𝐊)
    (B : {A : Face 𝐊 // (A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0}) (C : Face 𝐊)
    (hCB : (C : Set Y) ∩ {y | L y = 0} = (B.1 : Set Y)) (hC0 : ∃ y ∈ (C : Set Y), L y ≠ 0)
    (huniq : ∀ G' : Face 𝐊, (G' : Set Y) ∩ {y | L y = 0} = (B.1 : Set Y) → (G' : Set Y) ⊆ C →
      (¬ ∀ y ∈ (G' : Set Y), L y = 0) → G' = C) :
    finrank ℝ (vectorSpan ℝ (C : Set Y)) = finrank ℝ (vectorSpan ℝ (B.1 : Set Y)) + 1 := by
  have hBC : B.1 < C := by
    refine lt_of_le_of_ne (show (B.1 : Set Y) ⊆ C from hCB ▸ inter_subset_left) fun e ↦ ?_
    obtain ⟨y, hy, hy0⟩ := hC0
    exact hy0 (B.2.2 y (by rw [e]; exact hy))
  have hrk : C.rank = B.1.rank + 1 := by
    refine rank_eq_add_one_of_forall_lt_le hK hBC fun H hBH hHC ↦ huniq H ?_ hHC fun h0 ↦ ?_
    · refine Subset.antisymm ?_ fun y hy ↦ ⟨hBH.le hy, B.2.2 y hy⟩
      rw [← hCB]
      exact inter_subset_inter_left _ hHC
    · -- otherwise `H ⊆ ker L`, so `H = H ∩ ker L ⊆ C ∩ ker L = B`
      refine hBH.ne (le_antisymm hBH.le fun y hy ↦ ?_)
      change y ∈ (B.1 : Set Y)
      rw [← hCB]
      exact ⟨hHC hy, h0 y hy⟩
  have hCne : (C : Set Y).Nonempty := B.2.1.mono hBC.le
  rw [Face.rank_eq_finrank_vectorSpan_add_one C hCne,
    Face.rank_eq_finrank_vectorSpan_add_one B.1 B.2.1] at hrk
  omega

/-- **`lem:hyp-tight` (d), dimension.** In the setting of
`PolytopeSet.kernel_tight_of_faceCount_eq`, for every `B ∈ 𝒵` the cofaces have
`dim B⁺ = dim B + 1` and `dim B⁻ = dim B + 1`. -/
theorem PolytopeSet.finrank_vectorSpan_kernel_cofaces_of_faceCount_eq (hX : PolytopeSet 𝐗)
    (ht : t = 1)
    (cp cm : {A : Face 𝐊 // (A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0} → Face 𝐊)
    (hcp : ∀ B, (cp B : Set Y) ∩ {y | L y = 0} = (B.1 : Set Y) ∧
      (∀ y ∈ (cp B : Set Y), 0 ≤ L y) ∧ ∃ y ∈ (cp B : Set Y), 0 < L y)
    (hcm : ∀ B, (cm B : Set Y) ∩ {y | L y = 0} = (B.1 : Set Y) ∧
      (∀ y ∈ (cm B : Set Y), L y ≤ 0) ∧ ∃ y ∈ (cm B : Set Y), L y < 0)
    (heq : faceCount 𝐗 = faceCount 𝐊 + 6 * faceCount (𝐊 ∩ {y | L y = 0}))
    (B : {A : Face 𝐊 // (A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0}) :
    finrank ℝ (vectorSpan ℝ (cp B : Set Y)) = finrank ℝ (vectorSpan ℝ (B.1 : Set Y)) + 1 ∧
      finrank ℝ (vectorSpan ℝ (cm B : Set Y)) = finrank ℝ (vectorSpan ℝ (B.1 : Set Y)) + 1 := by
  have hK : PolytopeSet 𝐊 := by simpa using hX.image (LinearMap.fst ℝ Y ℝ).toAffineMap
  constructor
  · obtain ⟨y, hy, hy0⟩ := (hcp B).2.2
    refine finrank_vectorSpan_coface hK B (cp B) (hcp B).1 ⟨y, hy, hy0.ne'⟩
      fun G' hG'B hG'C hG'0 ↦ ?_
    exact hX.eq_kernel_coface_pos_of_faceCount_eq ht cp cm hcp hcm heq B G' hG'B
      (fun y hy ↦ (hcp B).2.1 y (hG'C hy)) hG'0
  · obtain ⟨y, hy, hy0⟩ := (hcm B).2.2
    refine finrank_vectorSpan_coface hK B (cm B) (hcm B).1 ⟨y, hy, hy0.ne⟩
      fun G' hG'B hG'C hG'0 ↦ ?_
    exact hX.eq_kernel_coface_neg_of_faceCount_eq ht cp cm hcp hcm heq B G' hG'B
      (fun y hy ↦ (hcm B).2.1 y (hG'C hy)) hG'0

/-! ### The kernel traces -/

/-- **`lem:hyp-tight` (e).** In the setting of `PolytopeSet.kernel_tight_of_faceCount_eq`, let `G`
be a face of `K` off the outer levels with `G ⊄ ker L`. Then `G ∩ ker L` is a nonempty face of
`S = K ∩ ker L` and `dim (G ∩ ker L) + 1 = dim G`. -/
theorem PolytopeSet.kernel_trace_of_faceCount_eq (hX : PolytopeSet 𝐗) (ht : t = 1)
    (cp cm : {A : Face 𝐊 // (A : Set Y).Nonempty ∧ ∀ y ∈ (A : Set Y), L y = 0} → Face 𝐊)
    (hcp : ∀ B, (cp B : Set Y) ∩ {y | L y = 0} = (B.1 : Set Y) ∧
      (∀ y ∈ (cp B : Set Y), 0 ≤ L y) ∧ ∃ y ∈ (cp B : Set Y), 0 < L y)
    (hcm : ∀ B, (cm B : Set Y) ∩ {y | L y = 0} = (B.1 : Set Y) ∧
      (∀ y ∈ (cm B : Set Y), L y ≤ 0) ∧ ∃ y ∈ (cm B : Set Y), L y < 0)
    (heq : faceCount 𝐗 = faceCount 𝐊 + 6 * faceCount (𝐊 ∩ {y | L y = 0}))
    (G : Face 𝐊) (hG : off[G]) (hG0 : ¬ ∀ y ∈ (G : Set Y), L y = 0) :
    IsFaceOf ((G : Set Y) ∩ {y | L y = 0}) (𝐊 ∩ {y | L y = 0}) ∧
      ((G : Set Y) ∩ {y | L y = 0}).Nonempty ∧
      finrank ℝ (vectorSpan ℝ ((G : Set Y) ∩ {y | L y = 0})) + 1 =
        finrank ℝ (vectorSpan ℝ (G : Set Y)) := by
  have hK : PolytopeSet 𝐊 := by simpa using hX.image (LinearMap.fst ℝ Y ℝ).toAffineMap
  have hface : IsFaceOf ((G : Set Y) ∩ {y | L y = 0}) (𝐊 ∩ {y | L y = 0}) :=
    G.isFaceOf.inter_convex (convex_hyperplane L.isLinear 0)
  have hdim := hX.finrank_vectorSpan_kernel_cofaces_of_faceCount_eq ht cp cm hcp hcm heq
  rcases (hX.kernel_tight_of_faceCount_eq ht cp cm hcp hcm heq).1 G hG with
    hC | ⟨-, h0⟩ | ⟨B, rfl⟩ | ⟨B, rfl⟩
  · -- `G ∈ 𝒞` crosses `ker L`
    exact ⟨hface, inter_hyperplane_nonempty_of_convex G.isFaceOf.convex hC,
      (G.isFaceOf.polytopeSet hK).finrank_vectorSpan_inter_hyperplane_add_one_of_forall_ne hC⟩
  · -- `G ∉ 𝒵`
    exact absurd h0 hG0
  · -- `G = B⁺`: `G ∩ ker L = B`
    rw [(hcp B).1]
    exact ⟨(hcp B).1 ▸ hface, B.2.1, ((hdim B).1).symm⟩
  · -- `G = B⁻`: `G ∩ ker L = B`
    rw [(hcm B).1]
    exact ⟨(hcm B).1 ▸ hface, B.2.1, ((hdim B).2).symm⟩

end KalaiD5
