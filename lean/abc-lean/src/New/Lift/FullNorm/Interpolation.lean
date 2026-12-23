import New.Lift.FullNorm.Rules

/-!
# Interpolation of weighted Taylor coefficients

This file of step 6 (*Lift*) computes a Harder–Narasimhan fibre of digit points; with the height
bounds for such fibres, `Zeta.HeightUpperBound.Jets` and `WittVanishing.FractionHeight.OneStep` pass
from heights at points `t` to a further point `s`. Let `A` be the filtration cone over `F`, and `W`
random polynomials of degree at most `r` over `𝓞 F`. `P` reads an index in `κ` as a pair
(polynomial, order); `P.IsChain` compares consecutive orders `l`, `l + 1`, and `P.rev` takes `l` to
`r - l`. Weights `a` on the digits of the Taylor coefficients at `t` define a digit point `ζ t`; at
`∞` the coefficients are read in reverse order. For interlaced `a`, modulo large primes the `ζ t`
act as the fibres of a filtration `η_a` by subbundles (`SpectralMeasure.OsculatingCurve`), of degree
at most `orbitDegreeBound a`.

Main result (`fibre_hnFiltration_eq_coneAdd`): let `a` fall slowly with the order
(`IsInterlacedWithSmallGaps`), and let the Taylor coefficients have full norm for `a` at all
integers. Place `ζ t` at any number `m` of integers `t`, and at `∞` a point `u` that absorbs `W` in
weights `C` of compact support that make up for the degree (`IsDegreeBalancedBy`), as the pole of a
polynomial balances its zeros. Then the Harder–Narasimhan filtration has the fibre `h = u ∔ m • ζ s`
at any other integer `s` with `⟪ζ s, u⟫ ≤ ⟨a, C⟩`. For `dist h u ≤ m ‖a‖`, and the parabolic degree
bound (`HasFullNorm.le_inner_fibre_hnFiltration`) gives `⟪ζ s, h⟫ ≥ ⟪ζ s, u⟫ + m ‖a‖ ^ 2`. Picture
in `𝒪²`: the weight one on the line of `(1, t)` at `m` points `t` and a weight `c ≥ 1` on the line
of `(0, 1)` at `∞`. The subbundle spanned by `(1, T)` has parabolic degree `m + 1 - 1`, and the
fibre at `s` has `m` on the line of `(1, s)` and `c` on that of `(0, 1)`.
-/

open NumberField Discrete CatZeroCone ModP ParabolicBundle DigitProfile MeasureTheory
  SpectralMeasure
open FiltrationCone Set
open scoped NNReal RealInnerProductSpace

variable {κ : Type} [Fintype κ] {P : PolynomialCoords κ} {a C : κ → DigitProfile}

namespace ModP.SpectralMeasure.PolynomialCoords

variable (P a) in
/-- The weights `a x j μ` for the digit `j` of the Taylor coefficient `x` are *interlaced with small
gaps* if they fall slowly with the order of the coefficient: they are interlaced (`Interlaced`) and,
in addition, fall by at most `μ`. Interlacing makes the filtrations by `a` at varying centres of
expansion the fibres of a filtration `η_a` by subbundles on `ℙ¹`, like the flags by order of
vanishing; by the second property each fibre has the largest possible local parabolic degree
`‖a‖ ^ 2` against it. Example: for a fixed `n`, the weight `μ` on the first `n - l` digits of the
order `l`, over an interval of `μ`. -/
structure IsInterlacedWithSmallGaps : Prop where
  /-- For consecutive orders `l`, `l + 1`: `a_l (j + 1) ≤ a_{l+1} j ≤ a_l j` on all digits `j`. -/
  interlacedWithSmallGaps : P.IsChain Interlaced a
  /-- From one order to the next the weights fall by at most `μ`. -/
  hasSmallGaps : P.HasSmallGaps a

variable (P a C) in
/-- The weights `a` are *degree-balanced* by `C` if the weights `C` rise with the order at least as
fast as `a` can fall: the coefficient of order `l` of the polynomial `b` has the weight
`(l + d b) ω`, where the digit profile `ω` is at least `μ` wherever `a ≠ 0`. The example is the
*flag* by degree, `l ω` on `X ^ l`. As a parabolic weight at `∞` such weights make up for the degree
of `η_a` (`IsInterlacedWithSmallGaps`). -/
def IsDegreeBalancedBy : Prop :=
  ∃ (ω : DigitProfile) (d : P.β → ℕ), (∀ x j μ, a x j μ ≠ 0 → μ ≤ ω j μ) ∧
    ∀ x, C (P.coord x) = (x.2 + d x.1 : ℝ≥0) • ω

omit [Fintype κ] in
/-- Weights that balance the degree rise with the order. -/
theorem IsDegreeBalancedBy.rises (h : P.IsDegreeBalancedBy a C) : P.IsChain (· ≤ ·) C := fun i => by
  obtain ⟨ω, d, -, eq⟩ := h
  rw [eq, eq]
  exact smul_le_smul_of_nonneg_right (by simp) zero_le

/-- **Balancing weights make up for the degree of `η_a`.** Let weights `a` of compact support be
degree-balanced by `C`. At `∞` orders are reversed, and `C ∘ rev` has local parabolic degree at
least `orbitDegreeBound a + ⟨a, C⟩`, where `⟨a, c⟩` is the sum over coefficients and digits of
`∫ a c dμ / μ`. Example: for `r = 1` and `C = (0, μ)` on the support of `a = (a₀, a₁)`, both
`⟨a, C ∘ rev⟩` and `∫ (a₀ - a₁) dμ + ⟨a, C⟩` equal `∫ a₀ dμ`. -/
theorem IsDegreeBalancedBy.forcesLocalParabolicDegree (h : P.IsDegreeBalancedBy a C)
    (compact : IsCompactlySupported a) :
    P.ForcesLocalParabolicDegree a (C ∘ P.rev) (P.orbitDegreeBound a + profileInner a C) := by
  -- Cut the step at `min μ T`, for `T` above the supports. The lower step `ω'` is `μ` where
  -- `a ≠ 0`, so the weights `(r - l) ω'` have small gaps and account for the degree. The rest `D`
  -- rises.
  obtain ⟨ω, d, le_step, eq⟩ := h
  obtain @⟨n, l, T, pos, inside⟩ := id compact
  let ω' := ω ⊓ onAllDigits (.ramp T.toNNReal)
  let low (x) := (P.order (P.rev x) : ℝ≥0) • ω'
  let D (x) :=
    (P.order x : ℝ≥0) • ω.excessOver (.ramp T.toNNReal) + (d (P.coord.symm x).1 : ℝ≥0) • ω
  have split : C = low ∘ P.rev + D := by
    ext1 x
    obtain ⟨x, rfl⟩ := P.coord.surjective x
    simp [eq, low, ω', D, ← add_assoc, ← smul_add, inf_add_excessOver, add_smul]
  have gaps : P.HasSmallGaps low := fun i j μ pos => by
    -- From `l` to `l + 1` the factor `r - l` falls by one, and `ω' ≤ μ`.
    simp [low, ω', Fin.rev_castSucc, Fin.rev_succ, -Fin.val_rev, add_mul, Profile.ramp, pos.le]
  have D_rises : P.IsChain (· ≤ ·) D := fun i =>
    add_le_add (smul_le_smul_of_nonneg_right (by simp) zero_le) (by simp)
  have linear (x j μ) (ne : a x j μ ≠ 0) : (ω' j μ : ℝ) = μ := by
    simpa [ω', (inside x).ramp_eq pos j μ ne] using le_step x j μ ne
  -- Reversal turns the factor `r - l` into `l`.
  have degree_eq : P.orbitDegreeBound a = profileInner a low - profileInner a (low ∘ P.rev) := by
    simp [orbitDegreeBound_eq linear, low, Function.comp_def]
  refine ⟨low, D, funext fun x => by simp [split], gaps, D_rises, ?_⟩
  rw [degree_eq, split, profileInner_add_right compact]
  linarith

end ModP.SpectralMeasure.PolynomialCoords

namespace FiltrationCone

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {W : SampleSpace → κ → 𝓞 F} {s : 𝓞 F}

/-- **Interpolation.** Let `W` be random polynomials over `𝓞 F`, and `ζ t` the digit point of their
Taylor coefficients at `t` for the weights `a`, of full norm at all `t`. Let `a` fall slowly with
the order (`IsInterlacedWithSmallGaps`), and let weights `C` of compact support on the coefficients
make up for the degree (`IsDegreeBalancedBy`). Let `u` be a point of `A` whose reduction absorbs `W`
in `C`, so that it acts as the weight `C` at `∞`, and let `⟪ζ s, u⟫ ≤ ⟨a, C⟩`, so that it sees no
more of `ζ s` than `C` does. Then the Harder–Narasimhan filtration for the parabolic weights `u` at
`∞` and `ζ (node i)` at `m` integers has the fibre `u ∔ m • ζ s` at the unmarked integer `s`. -/
theorem fibre_hnFiltration_eq_coneAdd
    (full : ∀ t : 𝓞 F, A.HasFullNorm a (P.chart t ∘ W)) (ha : P.IsInterlacedWithSmallGaps a)
    (hC : P.IsDegreeBalancedBy a C) (compact : IsCompactlySupported C) {u : A}
    (absorbs : A.AbsorbsTranslation C W (A.reduce u))
    (le : ⟪A.digitPoint a (P.chart s ∘ W), u⟫ ≤ profileInner a C) {ι : Type} [Fintype ι]
    {node : ι → 𝓞 F} {ν : Option ι ↪ OnePoint F}
    (integral : ∀ v, ν v = (v.elim .infty (node ·) : OnePoint (𝓞 F)).map (algebraMap _ F))
    (off : ↑(s : F) ∉ range ν) : letI ζ (t : 𝓞 F) := A.digitPoint a (P.chart t ∘ W)
    (hnFiltration ν (·.elim u (ζ <| node ·))).fibre (s : F) = u ∔ (Fintype.card ι : ℝ≥0) • ζ s := by
  -- The data `y v` are conditions of values `b v` for `η_a`, whose degree is at most `d`.
  let ζ (t : 𝓞 F) := A.digitPoint a (P.chart t ∘ W)
  let y (v : Option ι) := v.elim u (ζ <| node ·)
  set m := Fintype.card ι
  let d := P.orbitDegreeBound a
  let b (v : Option ι) := v.elim (d + profileInner a C) fun _ => profileInner a a
  have reversed : A.AbsorbsTranslation (C ∘ P.rev) (P.chart .infty ∘ W) (A.reduce u) :=
    absorbs.comp (P.chart .infty).toLinearMap (by simp [Pi.single_apply])
  have tests : ∀ v, IsLocalDegreeCondition P a W (v.elim .infty (node ·)) (b v) (y v)
    | none => by
      -- At `∞` the point `u` absorbs in the weights `C ∘ rev`, which make up for the degree.
      have contact : P.ForcesLocalParabolicDegree a (C ∘ P.rev) (d + profileInner a C) :=
        hC.forcesLocalParabolicDegree (full s).isCompactlySupported
      exact ⟨C ∘ P.rev, _, compact.comp P.rev, reversed, by simpa [b, y]⟩
    | some i =>
      -- At a node the digit point absorbs in its own weights `a`, which have small gaps.
      (full (node i)).isLocalDegreeCondition_digitPoint ha.hasSmallGaps
  have norm_eq (t) : ‖ζ t‖ = profileNorm a := (full t).norm_eq
  -- The parabolic degree bound for the fibre `h`.
  let h := (hnFiltration ν y).fibre (s : F)
  have gain := calc ⟪ζ s, u⟫ + m * ‖ζ s‖ ^ 2
    _ ≤ profileInner a C + m * profileInner a a := by grw [le, (full s).norm_sq_eq]
    _ = ∑ v, b v - d := by simp [b, m, add_assoc]
    _ ≤ ⟪ζ s, h⟫ :=
      (full s).le_inner_fibre_hnFiltration integral off ha.interlacedWithSmallGaps tests
  -- The fibre is within `m ‖ζ s‖` of the datum at `∞`, so it has moved all the way along `m • ζ s`.
  have near : dist h u ≤ m * ‖ζ s‖ := by
    simpa [m, norm_eq] using dist_fibre_hnFiltration_elim_le (ζ <| node ·) (s : F) ν u
  exact eq_coneAdd_smul_of_dist_le near gain

/-- **Interpolation of digit points.** The case of `fibre_hnFiltration_eq_coneAdd` where the datum
at `∞` is the digit point of the coefficients themselves, the Taylor coefficients at `0`, for the
weights `C`. Let `W` have full norm for a profile `γ` on all coefficients that bounds `a` and `C`.
For `m` finite marked points the fibre at `s` is the digit point of the Taylor
coefficients at `s` for the weights `C + m a`. -/
theorem HasFullNorm.fibre_hnFiltration_eq_digitPoint {γ} (full : A.HasFullNorm (fun _ => γ) W)
    (le : ∀ x, a x ≤ γ) (C_le : ∀ x, C x ≤ γ) (ha : P.IsInterlacedWithSmallGaps a)
    (hC : P.IsDegreeBalancedBy a C) {ι : Type} [Fintype ι] {node : ι → 𝓞 F}
    {ν : Option ι ↪ OnePoint F}
    (integral : ∀ v, ν v = (v.elim .infty (node ·) : OnePoint (𝓞 F)).map (algebraMap _ F))
    (off : ↑(s : F) ∉ range ν) :
    (hnFiltration ν (fun v => A.digitPoint (v.elim C fun _ => a)
      (P.chart (v.elim 0 node : 𝓞 F) ∘ W))).fibre (s : F) =
      A.digitPoint (C + (Fintype.card ι : ℝ≥0) • a) (P.chart s ∘ W) := by
  -- Interpolate with the datum `u` at `∞` and the digit points `ζ t`, and add the weights.
  let u := A.digitPoint C W
  let ζ (t : 𝓞 F) := A.digitPoint a (P.chart t ∘ W)
  set m := (Fintype.card ι : ℝ≥0)
  -- The datum at `∞` may be read at any centre, as its weights rise with the order and a Taylor
  -- coefficient depends only on the coefficients of no lower order.
  have shifted (t : 𝓞 F) : A.digitPoint C (P.chart t ∘ W) = u :=
    A.digitPoint_linearMap full.dependsOnFinite (P.chart (.some t)).isUnit_det'.ne_zero
      (P.le_of_chart_ne_zero t hC.rises)
  have data : ∀ v : Option ι, A.digitPoint (v.elim C fun _ => a)
      (P.chart (v.elim 0 node : 𝓞 F) ∘ W) = v.elim u fun i => ζ (node i)
    | none => shifted _
    | some _ => rfl
  -- All the weights are bounded by multiples of `γ`, so they have full norm.
  have full_a (t : 𝓞 F) : A.HasFullNorm a (P.chart t ∘ W) := (full.chart_comp _).of_le le
  have full_C : A.HasFullNorm C W := full.of_le C_le
  have sum_le (x) : C x + m • a x ≤ (1 + m) • γ := by grw [C_le, le, add_smul, one_smul]
  have full_sum : A.HasFullNorm (C + m • a) (P.chart s ∘ W) :=
    (full.chart_comp _).of_le_smul sum_le
  have product : ⟪ζ s, u⟫ = profileInner a C :=
    shifted s ▸ (full.chart_comp _).inner_digitPoint_of_le le C_le
  simp only [data]
  -- Interpolate; at full norm the digit point is additive and homogeneous in the weights.
  calc _ = u ∔ m • ζ s := fibre_hnFiltration_eq_coneAdd full_a ha hC full_C.isCompactlySupported
        full_C.absorbsTranslation product.le integral off
    _ = _ := by rw [full_sum.digitPoint_add, A.digitPoint_smul, shifted]

end FiltrationCone
