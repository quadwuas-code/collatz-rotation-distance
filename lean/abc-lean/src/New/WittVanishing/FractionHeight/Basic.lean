import New.WittVanishing.DigitHeight.DigitUniformTuple
import New.Lift.FullNorm.Interpolation

/-!
# The fraction height bound: plan, and weights on the digits of Taylor coefficients

This folder proves the fraction height bound, step 6(b) (Lift) of the overview. The model: a reduced
fraction `y = N / t₀ ^ i` with `|N| ≤ t₀ ^ i` has height `i log t₀`, all of it at the primes of
`t₀`. The bound says the same of the digit point of `t₀ ^ i X + N V` for small random integers `X`,
`V` (this form is deduced in `FiltrationLiouville.Fractions`). The main theorem is in `Main`; read
this file, `OneStep`, `TaylorCoefficients`, `Jets`, `Main`.

Here is the proof for this `y`, up to a fixed factor. The folder `Interpolant` gives a polynomial
`Ψ` over `ℤ` with small coefficients such that `Ψ - y` vanishes to order `n` at a centre
`(1 / (2 t₀), 1 / 2, 1 / 4, 1 / 16, …)`; the further variables expand the large numerator `N` in a
mixed radix, which keeps the coefficients small.
The Taylor coefficients of `X + V Ψ` of order below `n` are
`X + y V` and zeros at this centre; at small integer centres they are small integers, of negligible
height. The pencil law moves the centre from integers to the fractions, one variable at a time, and
the moves cost a local term `e` at the product of the denominators. For `t₀` prime to `6`, say, the
height `H` is then at most `e(t₀) + e(v)` up to errors, for a power `v` of `2`, and likewise at most
`e(t₀) + e(v')` for a power `v'` of `3`. Local terms are bounded by the height,
`e(t₀) + e(v) + e(v') ≤ H`. Hence `H ≤ e(t₀)`.

A move plays the part of Lagrange interpolation with its bound for sizes. To *place* a filtration at
a point of `ℙ¹` is to use it as parabolic weights on the fibre of the trivial bundle there: a
subbundle has its degree plus the weights that its fibres meet. Example in `𝒪²`: place the weight
one on the line of `(1, t)` at `m ≥ 2` points `t`, and on the line of `(0, 1)` at `∞`. The subbundle
spanned by `(1, T)` has degree `-1` and meets all these lines, so it has the slope `m`, and the
quotient has the slope `1`. Thus the Harder–Narasimhan filtration finds the curve through the lines,
and its fibre at another point `s` has the weight `m` on the line of `(1, s)`. In general
(`fibre_hnFiltration_eq_coneAdd`), place the digit points `ζ t` of the Taylor coefficients at `m`
integers `t`, and a point `ω` at `∞`; then the fibre at any other integer `s` is `ω ∔ m • ζ s`. The
pencil law bounds its height by the sum of the heights placed plus an error, and at a fraction plus
local terms, such as that at the denominator; divide by `m` (`OneStep`).

This file prepares the moves. The weights that define `ζ` must be interlaced, and those of
`ω` must saturate them. Both are checked here (`isInterlacedWithSmallGaps_low`,
`isDegreeBalancedBy_of_eq_smul_low`) for the weights used in `Jets` and
`FiltrationLiouville.Fractions`.

## Glossary

* Digit weight (`DigitWeight`): numbers `a 0 ≥ a 1 ≥ ⋯ ≥ 0` for the `n` digits, times the band, the
  function `μ` on `(1 / 2, 3 / 2]`; `low n j` is `(1, …, 1, 0, …)` with `j` ones.
* Digit point (`DigitUniformTuple.point`): the element of the filtration cone, a limit of
  filtrations over `F`, that records weighted digits of a random tuple of integers. It has a height
  `ht`. A point `t / q` of affine space is called a centre.
* Moderate (`IsModerate`): at most `U` entries, all weights at most `U`, where `S.W ≪ U ≪ J` are the
  scales (`HeightScales`) and `J` is the unit of height.
* Pairing at `u` (`divisorPairing`): `b_u(y, η)` is the fall in the height of `y` when the lattice
  at the primes of `u` is *moved along* `η`, that is, replaced by `∑ u ^ (-a) η_a`. Model: for
  coprime `|N| ≤ u` the line through `(u, N)` has height about `log u` in `ℤ²`, and about zero in
  `ℤ ⊕ u⁻¹ ℤ`.
* Excess and defect: with `ν = log |norm u| / [F : ℚ]`, the nonnegative numbers
  `b_u(y, η) - ν ⟪y, η⟫` and `ν (‖y‖² + ‖η‖²) / 2 - b_u(y, η)`. The excess is the local term `e`
  above.
* Far point (`HasDominantDenominator`): `t / Q` with `t ∈ 𝓞 F`, `0 < Q ∈ ℕ` coprime,
  `2 house t ≤ Q`.
* Far chain (`IsFarChain`): a centre whose coordinates are far points, all denominators multiples
  of one base and all but one powers of it, so that the pencil law applies.
* Pencil law (`lipschitzHeight_farFibre_le`): the bound for the height of the
  Harder–Narasimhan fibre at a far point of filtrations placed at `∞, -1, -2, …`.
* Interlaced (`IsInterlacedWithSmallGaps`): the weights `a`, `b` of consecutive orders have
  `a (l + 1) ≤ b l ≤ a l ≤ b l + μ` on each digit `l` at the parameter `μ`.
* Saturated (`IsDegreeBalancedBy`): interlaced weights `a_k` on the orders `k ≤ r` define a
  filtration by subbundles on `ℙ¹`, and weights `C_k = (k + d) ω` at `∞` make up for its degree if
  `ω ≥ μ` where `a ≠ 0`. This is not the saturation of step 5.
* Flag (`flagWeight`): the weight `|e|` on all digits of the coefficient `e`, and its digit point.
* Depends on heavier entries (`DependsOnHeavier`): each output of a linear map involves only inputs
  of no less weight. An invertible change of this kind keeps the digit point.
* Noise: small random integers independent of the rest, removed at the end by projection.
* Interpolates (`Interpolates`): `P - y` vanishes to order `n` at the centre.
-/

open NumberField Discrete Finset DigitHeight DigitHeight.DigitWeight ModP DigitProfile
  SpectralMeasure FiltrationCone
open scoped NNReal RealInnerProductSpace CatZeroCone

noncomputable section

namespace FractionHeight

variable {κ : Type} {P : PolynomialCoords κ} {n : ℕ}

/-- **Slowly falling numbers of digits are interlaced.** Give the weight one to the `k x` lowest
base-`p` digits of the coefficient `x`. If each step in the order drops at most one digit, these
weights fall slowly enough for interpolation on `ℙ¹` (`IsInterlacedWithSmallGaps`,
`fibre_hnFiltration_eq_coneAdd`). Example: `j - l` digits of the coefficient of `X ^ l`, which
together give a polynomial modulo `(p, X) ^ j`. For `c₀ + c₁ X + c₂ X²`, `n = 3` and `j = 2` they
are `(1, 1, 0), (1, 0, 0), (0, 0, 0)`. -/
theorem isInterlacedWithSmallGaps_low {k : κ → ℕ}
    (step : P.IsChain (fun j j' => j ∈ Set.Icc j' (j' + 1)) k) :
    P.IsInterlacedWithSmallGaps (low n <| k ·) := by
  simp only [low]
  -- Cutting off at `n` digits keeps `j' ≤ j ≤ j' + 1`.
  have near {j j'} (mem : j ∈ Set.Icc j' (j' + 1)) :
      Interlaced (onLowDigits (min j n) band) (onLowDigits (min j' n) band) :=
    interlaced_onLowDigits _ (by grind) (by grind)
  -- No gap exceeds `μ`, as at the parameter `μ` the weight one has the value `μ` or `0`.
  have le (j l μ) (pos : 0 < μ) : (onLowDigits j band l μ : ℝ) ≤ μ := by
    by_cases lt : l < j <;> simp [lt, band_apply, Set.indicator_apply, apply_ite (· ≤ μ), pos.le]
  exact
    { interlacedWithSmallGaps i := near (step i)
      hasSmallGaps i l μ pos := le_add_of_nonneg_of_le (by positivity) (le _ l μ pos) }

/-- **Weights by degree saturate.** Give all `n` digits of the coefficient of `X ^ l` in the
polynomial `b` the weight `l + d b`. These weights rise at least as fast as interlaced digit weights
`A` can fall, so they may be placed at `∞` in the interpolation theorem (`IsDegreeBalancedBy`). -/
theorem isDegreeBalancedBy_of_eq_smul_low {A C : κ → DigitWeight n} (d : P.β → ℕ)
    (eq : ∀ x, C (P.coord x) = (x.2 + d x.1 : ℝ≥0) • low n n) :
    P.IsDegreeBalancedBy (A ·) (C ·) := by
  -- The common profile is `ω = low n n`. Wherever `A` is not zero, it has the value `μ`.
  have value (x l μ) (ne : (A x).1 l μ ≠ 0) : μ ≤ (low n n).1 l μ := by
    obtain ⟨lt : l < n, mem : μ ∈ Set.Ioc 2⁻¹ (3 / 2)⟩ := (isSupportedIn (A x)).mem_box ne
    simp [coe_low, lt, band_apply, mem, -Set.mem_Ioc]
  exact ⟨low n n, d, value, fun x => congrArg _ (eq x)⟩

end FractionHeight
