import New.WittVanishing.DigitHeight.Scales

/-!
# The Liouville inequality for filtrations

The folder `FiltrationLiouville` gives the arithmetic inequality in step 8 (Witt vanishing theorem)
of the overview. Liouville's argument: if `0 < |x| ≤ 1` and `t₀ ^ γ x` is an integer divisible by
`w ^ g`, then `w ^ g ≤ t₀ ^ γ`. As in `OneDenominator`, denominators are powers of `t₀`, and `w` is
the numerator of one coordinate. Here `x` is the value of a polynomial at a point with denominators
`t₀ ^ i`, and the argument is run for the distributions that annihilate spaces of polynomials, which
jet duality (`JetDuality`) realises as filtrations modulo large primes. Heights exist only over a
number field `F`, so the inequality is proved there and carried to the primes. Read this file, the
main one (`liouville_inequality_filtration`, over `F`), `ReductionWithNoise` (the passage to
primes), `Points` (the data), `Fractions` (their heights, from step 6(b)), `OneDigit` and
`ModPrimes` (the inequality modulo primes, in the form `NearlyContains.cut` that `OneDenominator`
uses).

A finite model. Let `o = w / t₀` with `0 < w < t₀` coprime. Let `A ≠ B` be integer polynomials with
coefficients at most `H`, `A` of degree at most `γ` and `B` divisible by `x ^ g`, such that
`A(o) = B(o) ≠ 0`. The integer `t₀ ^ γ A(o)` is divisible by `w ^ g`, so
`w ^ g ≤ (γ + 1) H t₀ ^ γ`. Dually, the line `T` of the Dirac mass at `o` lies in the hyperplane `Y`
that annihilates `A - B`, of height `≲ log H`, but not in the sum `K` of the parts of `Y` that
annihilate all degrees up to `γ` or all orders from `g` on, since `K` annihilates `A`. In degree one
the distributions are `ℚ²`, with the Taylor coefficients at `0` as basis of `ℤ²`. Then `T` is the
line of `(1, w / t₀)`, of height about `log t₀`. This vector is primitive in `ℤ ⊕ t₀⁻¹ ℤ`, so the
height is due to the denominator; modulo `w` the line is that of `(1, 0)`, the Dirac mass at `0`.
The case `A = w`, `B = t₀ x` has `γ = 0`, `g = 1`, `H = t₀`, `Y = T`, and the bound reads `w ≤ t₀`.

The points of the cone of `S` are limits of filtrations `E_a`, `a ∈ ℝ`, read like random variables
with `E_a = {E ≥ a}`: `⊓` (intersection of steps) is the minimum, `⊔` (sum) the maximum. The height
`S.ht` is `-∫ deg E_a da` made Lipschitz, with the unit `J ≫ U` (`DigitHeight.Scales`). Let the
integers `t₀` (denominator) and `w` (numerator) be coprime, with mean log norms `ν t₀, ν w ≤ U J`. A
point `η` of height at most `J / U ^ 24` and norm at most `U²` allows denominators at `t₀`, and the
*residual height* of `T` is the part of its height that these do not explain; it is nonnegative. The
height less the pairings at `t₀` and `w` is submodular at the cost of a larger Lipschitz constant,
by the product formula for heights (`Lift.Height`); this bounds the residual height of a meet
(`residualHeight_inf_add_le`). As in the slope method, cutting `T` by `Y` and then by `K` costs
denominators at `t₀` for each dimension lost, and the second cut gains a power of `w`.

## Glossary
* scales (`HeightScales`, `JetScales`): the cone with its constants. The powers `t₀ ^ i`,
  `i ≤ maxExponent`, of `t₀ ∈ ℕ` (fields of `JetScales`) are the denominators, `J ≈ W⁴ log t₀` is
  the unit of sizes, heights and errors, and `U` bounds weights.
* stage (`Stage`): an exponent `k` with a much larger prime `p` of degree one; it gives the scale
  `k!` and residues modulo `p ^ k`. "Almost all stages" refers to `stageUltrafilter`.
* block: a pair `β = (c, i)` of a coordinate and a Witt index; it carries two variables `X β`,
  `V β`, and `i + 1` digits of `X β + z V β` count.
* small integers (`smallIntegers`): a digit-uniform tuple `(X, V)` of small rational integers.
* relative mean (`relVal E K = val E - val (E ⊓ K)`): for filtrations `val` is the mean, so this is
  the integral over `a` of the dimension of `E_a` modulo `K_a`; it is zero if `E ≤ K`. No valuation
  is meant.
* residual height (`residualHeight`): the height of a limit less the excess of its pairing with a
  lattice at `t₀`. A family modulo primes has small residual height (`HasSmallResidualHeight`) if
  some point with residual height `≤ ρ ^ j J` reduces with noise to it (`ReducesWithNoise`), and
  small height (`HasSmallHeight`) if so without denominators. This bound is far weaker than the
  bound `J / U ^ 24` for digit points of small integers.
* denominator of order at most `κ` (`HasDenominatorLE`): the `p`-adic integer is `M / t₀ ^ i` with
  `i ≤ κ` and `M` of log house at most `i log t₀ + J`; small integral points have `κ = 0`.
* error ratio `ρ` (`errorRatio`), degree scale `N = ρ / 2 ^ 30`: jet duality concerns polynomials of
  degree at most `N δ`, for a unit `δ` of degrees (`unit` in `OneDenominator`), and loses `10 δ` for
  each block in each use.
* corner (`corner`): the values from which orders and weights are counted, taken from a finite grid.
-/

open NumberField CatZeroCone RealFiltration CatZeroCone.Ultralimit FiltrationCone
  MetricLattice
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace DigitHeight.HeightScales

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {S : HeightScales F n} {t₀ w : 𝓞 F}
  {η ζ ξ ξ' T T' Y K : S.toFiltrationCone}

local notation "ν" a:max => normalizedLogAbsNorm ((a : 𝓞 F) : F)

variable (t₀ η T) in
/-- The point `η` moves the lattice `o` to `∑ t₀ ^ (-a) (η_a ∩ o)`, with denominators at `t₀`. The
*residual height* of `T` is `ht T + (J / U²) ‖T‖ - (b(T, η) - ν t₀ * ⟪T, η⟫)`, where `b` is the
pairing at `t₀` (`divisorPairing`, the fall in height when the lattice is moved). It imitates
`height x - log |denominator of x|` for a fraction `x`. The small multiple of the norm pays for all
errors. -/
def residualHeight : ℝ := S.ht T + S.J / S.U ^ 2 * ‖T‖ - (S.divisorPairing t₀).excess T η

-- The functions `c`, `c₀` are the residual heights for the denominators allowed by `η`, and for
-- none.
local notation "c" => residualHeight t₀ η
local notation "c₀" => residualHeight t₀ 0

theorem residualHeight_zero : c₀ T = S.ht T + S.J / S.U ^ 2 * ‖T‖ := by
  simp [residualHeight, BusemannPairing.excess, BusemannPairing.zero_right]

/-- Denominators do not raise the residual height: it is at most the one for `η = 0`. -/
theorem residualHeight_le_residualHeight_zero : c T ≤ c₀ T :=
  (sub_le_self _ (sub_nonneg.2 (BusemannPairing.inner_le ..))).trans_eq residualHeight_zero.symm

/-- Without denominators the residual height is subadditive for joins and meets. -/
theorem residualHeight_sup_and_inf_le : c₀ (T ⊔ T') ≤ c₀ T + c₀ T' ∧
    c₀ (T ⊓ T') ≤ c₀ T + c₀ T' := by
  have J_pos := S.J_pos
  simp only [residualHeight_zero, ht]
  constructor
  · grw [lipschitzHeight_sup_le, norm_sup_le, mul_add, add_add_add_comm]
  · grw [lipschitzHeight_inf_le, norm_inf_le, mul_add, add_add_add_comm]

/-- A translation by at most `U²` adds at most `J` to the residual height: it keeps the excess and
does not raise the height. -/
theorem residualHeight_shift_le {l : ℝ} (hl : |l| ≤ S.U ^ 2) :
    c (T.shift l) ≤ c T + S.J := by
  have J_pos := S.J_pos
  have norm_le : ‖T.shift l‖ ≤ ‖T‖ + S.U ^ 2 := by
    grw [Ultralimit.shift, norm_coneAdd_le, isConeEmbedding_ofConst.norm_map, norm_const, ← hl]
    simp
  have unit : S.J / S.U ^ 2 * S.U ^ 2 ≤ S.J := S.scales.le_monomial
  grw [residualHeight, excess_shift_left, ht, lipschitzHeight_shift_le, norm_le,
    residualHeight]
  linarith

-- Standing hypotheses: `ν t₀ ≤ U J`, and `η` has negligible height.
variable (ht₀ : normalizedLogAbsNorm (t₀ : F) ≤ S.U * S.J) (low : HasNegligibleHeight η)
include ht₀ low

/-- **General position.** If `ν t₀ ≤ U J` and `η` has norm at most `U²` and height at most
`J / U ^ 24`, the residual height is at least half of the term in the norm; so it is nonnegative. -/
theorem mul_norm_le_residualHeight : S.J / S.U ^ 2 / 2 * ‖T‖ ≤ c T := by
  have nonneg := norm_nonneg T
  grw [residualHeight, low.excess_le ht₀ (Λ := S.Λ) S.scales.le_monomial,
    (S.scales.le_monomial : S.J / S.U ^ 11 ≤ S.J / S.U ^ 2 / 2)]
  exact le_of_eq (by ring)

variable (coprime : IsCoprime t₀ w) (hw : normalizedLogAbsNorm (w : F) ≤ S.U * S.J)
include coprime hw

/-- **Residual height of a meet.** Write `c` for `residualHeight t₀ η`, the part of the height of a
point that denominators at `t₀` along `η` do not explain, `ν` for the mean log norm, and `gap f` for
`f T + f T' - f (T ⊔ T') - f (T ⊓ T')` (`submodularGap`). Let `t₀`, `w` be coprime with
`ν t₀, ν w ≤ U J`, let `η` have height at most `J / U ^ 24`, let `ξ`, `η` have norm at most `U²`,
and let `b_w` be the pairing at `w`. Then
`c (T ⊓ T') + gap b_w(·, ξ) + ν t₀ * gap ⟪·, η⟫ ≤ 2 (c T + c T')`.
This plays the product formula in each cut of `liouville_inequality_filtration`: the first gap is
the gain from divisibility by `w`, and the second, when negative, the cost of denominators at `t₀`
(`mul_relVal_le_submodularGap` bounds both from below). -/
theorem residualHeight_inf_add_le (hξ : ‖ξ‖ ≤ S.U ^ 2) :
    c (T ⊓ T') + submodularGap ((S.divisorPairing w).pair · ξ) T T' +
      ν t₀ * submodularGap (⟪·, η⟫) T T' ≤ 2 * (c T + c T') := by
  -- Let `B` be the sum of the pairings at `t₀` and `w`, of norm at most `G = Λ / 5`. Its gap is a
  -- local gain in the submodularity of the height `H`.
  let B (y) := (S.divisorPairing t₀).pair y η + (S.divisorPairing w).pair y ξ
  let G := S.Λ / 5
  have J_pos := S.J_pos
  -- Both terms are at most `U J * U²`, which is small against `Λ = U ^ 32 J`.
  have size_le : ν t₀ * ‖η‖ + ν w * ‖ξ‖ ≤ G := by
    have η_nonneg := norm_nonneg η
    have ξ_nonneg := norm_nonneg ξ
    grw [ht₀, hw, low.norm_le, hξ]
    exact S.scales.le_monomial (y := S.Λ / 5)
  have moved : IsLocalSum G B := isLocalSum_divisorPairing_add coprime size_le
  let H (Λ) (y : S.toFiltrationCone) := lipschitzHeight Λ y
  have submodular : S.ht (T ⊓ T') + H G (T ⊔ T') + submodularGap B T T' ≤
      H (S.Λ + G + 3 * G) T + H (S.Λ + G + 3 * G) T' :=
    lipschitzHeight_inf_add_sup_le ..
  -- By general position the height at `G` is at least the excess `e`, up to a multiple of the norm.
  let e (y) := (S.divisorPairing t₀).excess y η
  let ε := S.J / S.U ^ 2
  have general (y) : e y - ε / 2 * ‖y‖ ≤ H G y := by
    have nonneg := norm_nonneg y
    grw [sub_le_iff_le_add, ← (S.scales.le_monomial : S.J / S.U ^ 11 ≤ S.J / S.U ^ 2 / 2)]
    exact low.excess_le ht₀ (S.scales.le_monomial (y := S.Λ / 5))
  -- On the right, by concavity the height gains less from `Λ` to `Λ + 4 G` than from `G` to `Λ`.
  have concave (y) : H (S.Λ + G + 3 * G) y + H G y ≤ 2 * S.ht y :=
    lipschitzHeight_add_le_two_mul (by push_cast [G]; ring)
  calc _ = S.ht (T ⊓ T') + e (T ⊔ T') + submodularGap B T T' + ε * ‖T ⊓ T'‖ - (e T + e T') := by
        simp only [residualHeight, submodularGap, B, e, BusemannPairing.excess]
        ring
    _ ≤ 2 * (S.ht T - e T) + 2 * (S.ht T' - e T') +
        (ε / 2 * (‖T‖ + ‖T'‖ + ‖T ⊔ T'‖) + ε * ‖T ⊓ T'‖) := by
        linarith only [submodular, general (T ⊔ T'), concave T, concave T', general T, general T']
    _ ≤ 2 * (c T + c T') := by
        -- Meet and join have norm at most `‖T‖ + ‖T'‖`, so the errors are at most
        -- `2 ε (‖T‖ + ‖T'‖)`, the terms in `ε` of the right side.
        grw [norm_sup_le, norm_inf_le, residualHeight, residualHeight]
        linarith

/-- **Liouville inequality for filtrations over `F`.** In use the points stand for spaces of
distributions, dual to polynomials (finite model in the head). Write `ζ + l` for `ζ` with all values
raised by `l`. The numbers `l`, `a` fix the origins of weights and orders: `ζ + l - γ` is weight at
least `γ`, and `ξ + a + g` is order at most `g`.
* `T` is the Dirac mass at a point `o` with a coordinate `w / t₀ ^ j`.
* `ζ` is the weight: `ζ + l - γ` annihilates the polynomials of degree below `γ`. Such a polynomial
  has the denominator `t₀ ^ (r γ)` at `o`, which `η = r ζ` allows.
* `ξ`, `ξ'` are the orders at `0` and at `o` in this coordinate: `ξ + a + g` annihilates the
  polynomials of order above `g` at `0`, whose values at `o` are divisible by `w ^ g`.
* `Y` annihilates a space `𝒦` of polynomials that vanish at `o`, and the least admitted `K`
  annihilates those that are congruent modulo `𝒦` to one of degree below `γ` and to one of order
  above `g` at `0`.

Let `t₀`, `w` be coprime with `ν t₀, ν w ≤ U J`, and let `ξ`, `η` have norm at most `U²` and height
at most `J / U ^ 24`. Let `ξ'` define nearly the same lattice at `w` as `ξ` (`congruent`, as
`w / t₀ ^ j ≡ 0` modulo `w`). Let `T` have weight at least `0` (`weights`) and order at most `0` at
`o` (`below`), let `Y` contain the part of `T ⊔ Y` of weight at least `γ'` (`heavy`), and let
`K ≤ Y` contain the parts of `Y` of weight at least `γ` (`heavy'`) and of order at most `g` at `0`
(`order`). Let `d(T, Y) = relVal T Y` be the integral over `a` of the dimension of `T_a` modulo
`Y_a`, and `c`, `c₀` the residual heights for `η` and for `0`. If `c T`, `c₀ Y`, `c₀ K ≤ ε` and the
slope `g ν w - γ r ν t₀` is at least `s`, then
`s (d(T, K) - d(T, Y)) ≤ 3 γ' r ν t₀ d(T, Y) + 15 ε`.
So if `ε` is small, `Y` nearly contains `T` and `t₀ ^ (r γ)` is well below `w ^ g`, then `K` nearly
contains `T`: the polynomials that `K` annihilates vanish at `o` too. In the model let `T` be the
line of the Dirac mass, `T ≤ Y`, and let some `f` annihilated by `K` have `f(o) ≠ 0`. Then
`d(T, Y) = 0` and `d(T, K) > 0`, so the claim is Liouville's `w ^ g ≲ t₀ ^ (r γ)`, with an error
from `c T` and the heights of `Y` and `K`, which play the sizes of the coefficients. -/
theorem liouville_inequality_filtration {r : ℝ≥0} (η_eq : η = r • ζ) (low' : HasNegligibleHeight ξ)
    (congruent : (S.divisorPairing w).defect ξ' ξ ≤ S.J / S.U ^ 7) {a l g γ γ' s ε : ℝ}
    (weights : T ≤ ζ.shift l) (below : T ≤ ξ'.shift a)
    (heavy : (T ⊔ Y) ⊓ ζ.shift (l - γ') ≤ Y) (K_le : K ≤ Y)
    (heavy' : Y ⊓ ζ.shift (l - γ) ≤ K) (order : Y ⊓ ξ.shift (a + g) ≤ K)
    (slope : s ≤ g * ν w - γ * (r * ν t₀))
    (tight : c T ≤ ε) (Y_low : c₀ Y ≤ ε) (K_low : c₀ K ≤ ε) :
    s * (relVal T K - relVal T Y) ≤ 3 * (γ' * (r * ν t₀)) * relVal T Y + 15 * ε := by
  -- Two cuts, each by `residualHeight_inf_add_le`. Cutting `T` by `Y` bounds the residual height of
  -- `Z = T ⊓ Y`. Cutting `Z` by `K` costs `γ r ν t₀` and gains `g ν w` for each dimension lost, up
  -- to the excess of `Y` at `w`, which its height bounds; and residual heights are nonnegative.
  -- A cut of a point below `ζ + l` costs `γ r ν t₀` for each dimension lost.
  let P := S.divisorPairing w
  have cut {T K ξ γ} (hξ : ‖ξ‖ ≤ S.U ^ 2) (le : T ≤ ζ.shift l)
      (inf_le : (T ⊔ K) ⊓ ζ.shift (l - γ) ≤ K) : c (T ⊓ K) + submodularGap (P.pair · ξ) T K ≤
        2 * (c T + c₀ K) + γ * (r * ν t₀) * relVal T K := by
    have cost : -γ * relVal T K ≤ submodularGap (⟪·, ζ⟫) T K := by
      simpa using mul_relVal_le_submodularGap_inner le inf_le
    have gap_eq : submodularGap (⟪·, η⟫) T K = r * submodularGap (⟪·, ζ⟫) T K := by
      simp only [η_eq, submodularGap, CatZeroCone.inner_smul_right, mul_add, mul_sub]
    have nonneg := normalizedLogAbsNorm_nonneg t₀
    calc _ ≤ 2 * (c T + c K) - ν t₀ * submodularGap (⟪·, η⟫) T K :=
          le_sub_iff_add_le.2 (residualHeight_inf_add_le ht₀ low coprime hw hξ)
      _ ≤ 2 * (c T + c₀ K) - ν t₀ * (r * (-γ * relVal T K)) := by
          grw [gap_eq, cost, residualHeight_le_residualHeight_zero (T := K)]
      _ = _ := by ring
  have first : c (T ⊓ Y) ≤ 2 * (c T + c₀ Y) + γ' * (r * ν t₀) * relVal T Y := by
    simpa [submodularGap, BusemannPairing.zero_right] using cut (ξ := 0) (by simp) weights heavy
  set Z := T ⊓ Y
  have inside : Z ⊔ K ≤ Y := sup_le inf_le_right K_le
  have second : c (Z ⊓ K) + submodularGap (P.pair · ξ) Z K ≤
      2 * (c Z + c₀ K) + γ * (r * ν t₀) * relVal Z K :=
    cut low'.norm_le (inf_le_of_left_le weights) ((inf_le_inf_right _ inside).trans heavy')
  -- The second cut gains `g ν w` for each dimension lost, by the slope inequality at `w`.
  have gain : g * ν w * relVal Z K ≤ submodularGap (P.pair · ξ) Z K + P.excess Y ξ +
      dist Z (Z ⊓ K) * √(ν w * (2 * P.defect ξ' ξ)) := by
    simpa using P.mul_relVal_le_submodularGap ((S.pairing w).atScales_monotone_sub _)
      ((S.pairing w).atScales_shift_right _) (inf_le_of_left_le below) inside order
  -- Its errors: `Y` is in general position to `ξ`, and the lattices of `ξ'` and `ξ` nearly agree.
  have J_pos := S.J_pos
  have general : P.excess Y ξ ≤ c₀ Y := by
    rw [residualHeight_zero, ← sub_nonneg]
    exact (mul_norm_le_residualHeight hw low').trans' (by positivity [norm_nonneg Y])
  have root_le : √(ν w * (2 * P.defect ξ' ξ)) ≤ S.J / S.U ^ 2 / 2 := by
    have nonneg := P.defect_nonneg ξ' ξ
    rw [Real.sqrt_le_left (by positivity)]
    grw [hw, congruent]
    exact S.scales.le_monomial
  have moved : dist Z (Z ⊓ K) * √(ν w * (2 * P.defect ξ' ξ)) ≤ c Z + c (Z ⊓ K) := by
    grw [root_le, dist_triangle_right _ _ 0, ← norm_def, ← norm_def, mul_comm, mul_add,
      mul_norm_le_residualHeight ht₀ low, mul_norm_le_residualHeight ht₀ low]
  have nonneg := relVal_nonneg Z K
  calc _ = s * relVal Z K := by simp [Z, relVal, inf_assoc, K_le]
    _ ≤ g * ν w * relVal Z K - γ * (r * ν t₀) * relVal Z K := by grw [slope, sub_mul]
    _ ≤ submodularGap (P.pair · ξ) Z K + c₀ Y + (c Z + c (Z ⊓ K)) -
        γ * (r * ν t₀) * relVal Z K := by grw [gain, general, moved]
    _ ≤ 3 * c Z + c₀ Y + 2 * c₀ K := by linear_combination second
    _ ≤ 3 * (2 * (ε + ε) + γ' * (r * ν t₀) * relVal T Y) + ε + 2 * ε := by
        grw [first, tight, Y_low, K_low]
    _ = _ := by ring

end DigitHeight.HeightScales
