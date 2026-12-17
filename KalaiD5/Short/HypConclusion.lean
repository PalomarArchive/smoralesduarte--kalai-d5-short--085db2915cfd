module

public import KalaiD5.Short.HypShear
public import KalaiD5.Short.HypPolarFibre
public import KalaiD5.Short.HypTOne
public import KalaiD5.Short.ShearFibre

@[expose] public section

/-!
# `P° = A × bipyr(B × [-1, 1])` after a linear isomorphism

Blueprint node `lem:hyp-conclusion`, clauses (a) and (b) (chapter `hyperplane.tex`);
manuscript `kalai_d5_reduced.tex` L189–L191 ("After a shear `K = A × bipyr(B)` with apices at `±2`.
The fibre in coordinate `z + L/2` has radius `1 - |L|/2`, giving
`P° = A × bipyr(B × [-1,1])`").

Setting (*Fib*): exactly the hypotheses of `CentralAt.polarFibreBase_eq_add_convexHull_of_faceCount_eq`
without the vector `o` (which is produced here): `E` an arbitrary real vector space with
`finrank ℝ E = 5`, `s(P) = 243`, and the linear map `ρ : ker L → ker L` with the coordinate condition
`hρ`. The local notations `𝐊`, `𝐓`, `𝐖`, `𝐕` are copied verbatim from `HypShear.lean` and are purely
syntactic (no new definition). The cube sections `A`, `B` are written inline exactly as there.

* `CentralAt.exists_linearEquiv_image_polar_eq_of_faceCount_eq`: there are `o ∈ H*` with
  `o a = 1 + t` (the blueprint's `L(o) = 2`, as `t = 1`), `H* = ker L ⊕ ℝ o`, and a linear
  isomorphism `Θ : E* ≃ H* × ℝ` with `Θ(P°) = ι(A) + conv((ι(B) + [-e₀, e₀]) ∪ {±ι o})`, where
  `ι h = (h, 0)` and `e₀ = (0, 1)`; that is, `P° ≅ A × bipyr(B × [-1, 1])`.

Route: `t = 1` (`polarFibre_eq_one_of_faceCount_eq`); the coordinates `Θ₀` of
`CentralAt.image_polar_eq_polarFibre` map `P°` onto
`X = {(h, z) | h ∈ QH°, |z| ≤ 1, |h a + z| ≤ 1}`; `o`, `H* = ker L ⊕ ℝ o` and
`K = A + conv(B ∪ {±o})` come from `CentralAt.exists_upperNeighbour_eq_add_of_faceCount_eq` and
`CentralAt.polarFibreBase_eq_add_convexHull_of_faceCount_eq`; the shear `Ψ` of
`exists_shear_image_eq` (clause (a)) maps `X` onto `{(h, w) | h ∈ QH°, |w| ≤ 1 - |h a|/2}`, which is
`{(h, w) | h ∈ K, |w| ≤ 1 - |h a|/2}` as `|w| ≥ 0` forces `|h a| ≤ 2`; finally
`setOf_abs_le_eq_add_convexHull` (clause (b)) with `L = eval a`, which vanishes on `A, B ⊆ S`
(`S = 𝐊[…, 1 - t]`, `t = 1`), and `B` convex (`CentralAt.polarFibreSection_split_spec_of_faceCount_eq`).
`Θ = Θ₀ ≫ Ψ`.
-/

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {H : Submodule ℝ E}

/-- `𝐊[P, H, a, c] = QH° ∩ {h | |h a| ≤ c}` (`S` for `c = 1 - t`, `K` for `c = 1 + t`). -/
local notation "𝐊[" P ", " H ", " a ", " c "]" =>
  polar (((↑) : H → _) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set _))) ∩
    Set.ofPred fun h : Module.Dual ℝ H => |h a| ≤ c

/-- `𝐓[P, H, a, t] = K ∩ {h | h a = 1 + t}`, the top face `T` of `K`. -/
local notation "𝐓[" P ", " H ", " a ", " t "]" =>
  𝐊[P, H, a, 1 + t] ∩ Set.ofPred fun h : Module.Dual ℝ H => h a = 1 + t

/-- `𝐖[H, a] = ker L`, `L = eval a`. -/
local notation "𝐖[" H ", " a "]" => LinearMap.ker (Module.Dual.eval ℝ H a)

/-- `𝐕[P, H, a, t] q`: the coordinate at `q` is not constant on the vertices of `T`. -/
local notation "𝐕[" P ", " H ", " a ", " t "] " q:max =>
  ∃ t₁ ∈ extremePoints ℝ (𝐓[P, H, a, t]), ∃ t₂ ∈ extremePoints ℝ (𝐓[P, H, a, t]), t₁ q ≠ t₂ q

namespace CentralAt

/-- **Lemma `lem:hyp-conclusion` (a), (b), `P° = A × bipyr(B × [-1, 1])`.** Under (Fib), for `ρ`
as in `existsUnique_varyingProjection_of_faceCount_eq` and `A`, `B` as in
`polarFibreSection_eq_add_of_faceCount_eq`, there are `o ∈ H*` with `o a = 1 + t` and
`H* = ker L ⊕ ℝ o`, and a linear isomorphism `Θ : E* ≃ H* × ℝ` mapping the polar `P°` onto
`ι(A) + conv((ι(B) + [-e₀, e₀]) ∪ {ι o, -ι o})`, with `ι h = (h, 0)` and `e₀ = (0, 1)`.
`Θ` is the coordinate map of `image_polar_eq_polarFibre` followed by the shear
`(h, z) ↦ (h, z + h a / 2)` of `exists_shear_image_eq`; the identification of the sheared fibre is
`setOf_abs_le_eq_add_convexHull` applied to `K = A + conv(B ∪ {±o})`
(`polarFibreBase_eq_add_convexHull_of_faceCount_eq`). -/
theorem exists_linearEquiv_image_polar_eq_of_faceCount_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hH : IsCoatom H)
    (hspan : Submodule.span ℝ (extremePoints ℝ P ∩ (H : Set E)) = H) {ζ : Module.Dual ℝ E}
    (hker : LinearMap.ker ζ = H) {p p' : E}
    (hMeq : extremePoints ℝ P \ (H : Set E) = {p, -p, p', -p'}) {t : ℝ} (hp : ζ p = 1)
    (hp' : ζ p' = t) (ht0 : 0 < t) (ht1 : t ≤ 1) {a : H} (ha : (a : E) = p' - t • p)
    (ha0 : a ≠ 0) (h243 : faceCount P = 243) {ρ : 𝐖[H, a] →ₗ[ℝ] 𝐖[H, a]}
    (hρ : ∀ h : 𝐖[H, a], ∀ q : H, (q : E) ∈ extremePoints ℝ P →
      ((𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = (h : Module.Dual ℝ H) q) ∧
      (¬ (𝐕[P, H, a, t] q) → (ρ h : Module.Dual ℝ H) q = 0)) :
    ∃ (o : Module.Dual ℝ H) (Θ : Module.Dual ℝ E ≃ₗ[ℝ] Module.Dual ℝ H × ℝ), o a = 1 + t ∧
      IsCompl (LinearMap.ker (Module.Dual.eval ℝ H a)) (ℝ ∙ o) ∧
      Θ '' polar P =
        (fun h : Module.Dual ℝ H ↦ (h, (0 : ℝ))) '' (𝐊[P, H, a, 1 - t] ∩
          {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, t] q) → h q = 0}) +
        convexHull ℝ (((fun h : Module.Dual ℝ H ↦ (h, (0 : ℝ))) '' (𝐊[P, H, a, 1 - t] ∩
            {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → (𝐕[P, H, a, t] q) → h q = 0}) +
            segment ℝ (-((0 : Module.Dual ℝ H), (1 : ℝ))) ((0 : Module.Dual ℝ H), (1 : ℝ))) ∪
          {(o, (0 : ℝ)), -(o, (0 : ℝ))}) := by
  have ht := polarFibre_eq_one_of_faceCount_eq hP hfull hc h5 hH hspan hker hMeq hp hp' ht0 ht1 ha
    ha0 h243
  obtain ⟨o, ho, hov⟩ := exists_upperNeighbour_eq_add_of_faceCount_eq hP hfull hc h5 hH hspan hker
    hMeq hp hp' ht0 ht1 ha ha0 h243 hρ
  obtain ⟨hcompl, hK⟩ := polarFibreBase_eq_add_convexHull_of_faceCount_eq hP hfull hc h5 hH hspan
    hker hMeq hp hp' ht0 ht1 ha ha0 h243 hρ ho hov
  obtain ⟨⟨-, hBpoly, -, -⟩, -⟩ := polarFibreSection_split_spec_of_faceCount_eq hP hfull hc h5 hH
    hspan hker hMeq hp hp' ht0 ht1 ha ha0 h243 hρ
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_prod_of_ker_eq hker hp
  have hPhi := hc.image_eq_polarFibreModel hP hfull h5 hH hker hp hp' hMeq ha hΦ
  obtain ⟨Θ₀, -, hΘ₀, -⟩ := hc.image_polar_eq_polarFibre hP hfull h5 hker hp hΦ hPhi
  set QH := ((↑) : H → E) ⁻¹' convexHull ℝ (extremePoints ℝ P ∩ (H : Set E)) with hQH
  set L := Module.Dual.eval ℝ H a with hL
  obtain ⟨Ψ, -, hΨ⟩ := exists_shear_image_eq L (polar QH)
  refine ⟨o, Θ₀.trans Ψ, ho, hcompl, ?_⟩
  subst ht
  set A := 𝐊[P, H, a, 1 - 1] ∩
    {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → ¬ (𝐕[P, H, a, 1] q) → h q = 0} with hAdef
  set B := 𝐊[P, H, a, 1 - 1] ∩
    {h | ∀ q : H, (q : E) ∈ extremePoints ℝ P → (𝐕[P, H, a, 1] q) → h q = 0} with hBdef
  -- `L = eval a` vanishes on `S = 𝐊[…, 1 - 1] ⊇ A, B`
  have hS : ∀ x ∈ 𝐊[P, H, a, 1 - 1], L x = 0 := by
    intro x hx
    have h1 : |x a| ≤ 1 - 1 := hx.2
    rw [sub_self] at h1
    exact abs_nonpos_iff.1 h1
  have hB0 : (0 : Module.Dual ℝ H) ∈ B := by
    refine ⟨⟨zero_mem_polar _, ?_⟩, fun q _ _ ↦ LinearMap.zero_apply q⟩
    show |(0 : Module.Dual ℝ H) a| ≤ 1 - 1
    simp
  have hLo : L o = 2 := by
    rw [hL, Module.Dual.eval_apply, ho]
    norm_num
  have hb := setOf_abs_le_eq_add_convexHull L (A := A) (fun x hx ↦ hS x hx.1)
    (fun x hx ↦ hS x hx.1) hBpoly.convex hB0 hLo
  have htrans : (Θ₀.trans Ψ) '' polar P = Ψ '' (Θ₀ '' polar P) := by
    rw [image_image]
    rfl
  rw [htrans, hΘ₀, ← hb, ← hK]
  -- the fibre over `QH°` with `t = 1`, sheared
  have hX : {w : Module.Dual ℝ H × ℝ | w.1 ∈ polar QH ∧ |w.2| ≤ 1 ∧ |w.1 a + 1 * w.2| ≤ 1} =
      {w : Module.Dual ℝ H × ℝ | w.1 ∈ polar QH ∧ |w.2| ≤ 1 ∧ |L w.1 + w.2| ≤ 1} := by
    ext w
    simp only [hL, Module.Dual.eval_apply, one_mul]
  rw [hX, hΨ]
  -- `|w| ≤ 1 - |h a| / 2` forces `|h a| ≤ 2`, so `h ∈ K`
  ext w
  constructor
  · rintro ⟨hw1, hw2⟩
    refine ⟨⟨hw1, ?_⟩, hw2⟩
    show |w.1 a| ≤ 1 + 1
    have : |L w.1| ≤ 2 := by linarith [abs_nonneg w.2]
    simpa [hL] using this.trans (by norm_num)
  · rintro ⟨⟨hw1, -⟩, hw2⟩
    exact ⟨hw1, hw2⟩

end CentralAt

end KalaiD5
