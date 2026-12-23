import Lib.WittJet.Basic
import New.WittVanishing.JetDuality.Block
import New.WittVanishing.Interpolant.Fractions
import New.WittVanishing.FiltrationLiouville.ReductionWithNoise

/-!
# The data of the Liouville inequality over the number field

This file defines the constants and the points to which the Liouville inequality of step 8
(`Main`, with the glossary) is applied; it has only definitions and simple facts. The constants
(`JetScales`) are `ρ ≪ W ≪ U ≪ J ≈ W⁴ log t₀`, and denominators are powers `t₀ ^ i`, `i ≤ W⁵`.
Each coordinate `c` of a point is a Witt vector of length `n`. A *block* `β = (c, i)`, `i < n`,
stands for its first `i + 1` Witt coordinates and carries two random variables `X β`, `V β`. In the
code `X` is the record of constants, and `X β`, `V β` are the entries `.inl β`, `.inr β` of
`X.smallIntegers`, small random integers.
* `linePoint β j M`, over `F`: the `i + 1` low digits of `t₀ ^ j X β + M V β`. Modulo `p` it becomes
  the filtration `x` by the digits of `X β + z V β`, `z = M / t₀ ^ j`, which measures the order of
  vanishing at `z` (`distributionFiltrations`, in `ModPrimes`).
* `weightPoint κ`, over `F`: the digits of the `V β` with weights `κ β`. Modulo `p` it becomes
  a sum of the filtrations `y` by these digits, which is dual to the weighted degree of polynomials.

In the model of `JetDuality.Defs`, for one variable of length one, these filtrations take the values
`-k` and `k` on the `k`-th derivative of the Dirac mass at `z`. Their sum does not depend on `z`, as
`(X + z V, V)` and `(X, V)` differ by a triangular map. Heights exist only over `F`; `Fractions`
bounds them.
-/

open Discrete NumberField DigitHeight DigitWeight WittJet Finset FiltrationCone RealFiltration
  MetricLattice
open scoped NNReal

noncomputable section

namespace WittVanishing

/-- The constants of the Liouville inequality for filtrations that do not involve a prime. They
extend `HeightScales`: the cone of limits of real filtrations over `F` (`FiltrationCone`), the unit
`J` of heights, and the scales `W ≪ U ≪ J`, that is, `U = W ^ 16` and `U ^ 4096 ≤ J`. They add
an integer `t₀` whose powers `t₀ ^ i` are the denominators of points, a bound for `i`, and the ratio
`ρ` that fixes the relative error of jet duality (`JetDuality`), which compares filtrations with
polynomials. A coordinate `c : C` of a point is read as a Witt vector of length `n`, and numerators
lie in the ring `R`. Below `b` is the number of blocks, the cardinality of `WittIndex C n`. -/
structure JetScales {F : Type} [Field F] [NumberField F] (R : Subring (𝓞 F)) (n : ℕ) (C : Type)
    [Fintype C] extends HeightScales F n where
  /-- The base of the denominators. -/
  t₀ : ℕ
  /-- The size of the base: `J ≤ W⁴ log t₀ ≤ 2 J`, as the fraction height bound asks
  (`SmallInterpolants.ht_sub_pair_le`). -/
  log_mem : toHeightScales.W ^ 4 * Real.log t₀ ∈ Set.Icc J (2 * J)
  /-- The largest exponent of `t₀` in a denominator. -/
  maxExponent : ℕ
  /-- Exponents are within the range of the fraction height bound. -/
  maxExponent_le : maxExponent ≤ toHeightScales.W ^ 5
  /-- The error ratio `ρ`, a large number: the duality matches degrees and orders of vanishing up to
  a relative error of order `1 / ρ`. Numbers of steps are bounded by powers of `ρ`. -/
  errorRatio : ℕ
  /-- Multiples `m x` of the `x ∈ R`, with one `m ≠ 0`, are values of small polynomials over `ℤ`
  with vanishing derivatives (`SmallInterpolants`). -/
  interpolants : toHeightScales.SmallInterpolants R
  /-- There is at least one block. -/
  nonempty_wittIndex : Nonempty (WittIndex C n)
  /-- The ratio `ρ` is large against the number of Witt coordinates and digits
  (`Margins.mul_le_ρ`). -/
  mul_le_errorRatio : 2 ^ 113 * (Fintype.card (WittIndex C n) * n) ≤ errorRatio
  /-- Errors are `ρ ^ j J` with `j + 2 ≤ 10 b`, and the largest denominator has logarithm at least
  `ρ ^ (20 b) J`. So relative errors are at most `ρ ^ (-10 b - 2)`, below the bound
  `ρ ^ (-10 b) / (8 ρ)` of jet duality (`Margins.relLowerBound`, `NearlyContains.relVal_lt`). -/
  pow_le : errorRatio ^ (20 * Fintype.card (WittIndex C n)) * toHeightScales.W ^ 4 ≤ maxExponent

namespace JetScales

variable {F : Type} [Field F] [NumberField F] {R : Subring (𝓞 F)} {n : ℕ} {C : Type} [Fintype C]
  (X : JetScales R n C)

/-! ### Inequalities between the constants

The instances of `IsBoundedBy` (an absolute value is at most a monomial in the scales) let
`Magnitudes` compare the largest exponent and `ρ` with such monomials. -/

/-- The error ratio is at least `1000` times the number of blocks. -/
theorem card_le_errorRatio : 1000 * Fintype.card (WittIndex C n) ≤ X.errorRatio := by
  grw [← X.mul_le_errorRatio, ← X.depth_pos.nat_succ_le]
  lia

include X in
theorem card_pos : 0 < Fintype.card (WittIndex C n) := Fintype.card_pos_iff.2 X.nonempty_wittIndex

theorem thousand_le_errorRatio : 1000 ≤ X.errorRatio := by
  linarith [X.card_le_errorRatio, X.card_pos]

/-- The errors `ρ ^ j J` with `j ≤ 20 b`, for `b` blocks, are at most the logarithm of the largest
denominator. -/
theorem pow_mul_J_le {j : ℕ} (hj : j ≤ 20 * Fintype.card (WittIndex C n)) :
    X.errorRatio ^ j * X.J ≤ X.maxExponent * Real.log X.t₀ := by
  grw [X.log_mem.1, ← X.pow_le, ← Nat.pow_le_pow_right (by linarith [X.thousand_le_errorRatio]) hj]
  simp [mul_assoc]

/-- The powers `ρ ^ j` with `j ≤ 20 b` are at most `W`. -/
theorem errorRatio_pow_le {j : ℕ} (hj : j ≤ 20 * Fintype.card (WittIndex C n)) :
    X.errorRatio ^ j ≤ X.W := by
  refine le_of_mul_le_mul_right ?_ (pow_pos X.W_pos 4)
  grw [Nat.pow_le_pow_right (by linarith [X.thousand_le_errorRatio]) hj, X.pow_le,
    X.maxExponent_le, ← pow_succ']

/-- The error ratio is at most `W`. -/
theorem errorRatio_le : X.errorRatio ≤ X.W := by
  simpa using X.errorRatio_pow_le (j := 1) (by lia [X.card_pos])

theorem one_le_maxExponent : (1 : ℝ≥0) ≤ X.maxExponent :=
  mod_cast X.pow_le.trans' (Nat.succ_le_of_lt (by positivity [X.thousand_le_errorRatio, X.W_pos]))

/-- The number of the variables `X β`, `V β` is at most `W`. -/
theorem card_sum_le_W : Fintype.card (WittIndex C n ⊕ WittIndex C n) ≤ X.W := by
  grw [Fintype.card_sum, ← X.errorRatio_le, ← X.card_le_errorRatio]
  omega

/-- A monomial that bounds `W⁵` bounds the largest exponent. -/
instance {c e} [X.scales.IsBoundedBy (X.W ^ 5) c e] : X.scales.IsBoundedBy X.maxExponent c e :=
  X.scales.boundedBy_of_nonneg_of_le (x := X.W ^ 5) (by exact_mod_cast X.maxExponent_le)

/-- A monomial that bounds `W` bounds `ρ`. -/
instance {c e} [X.scales.IsBoundedBy X.W c e] : X.scales.IsBoundedBy X.errorRatio c e :=
  X.scales.boundedBy_of_nonneg_of_le (x := X.W) (mod_cast X.errorRatio_le)

theorem log_t₀_le : Real.log X.t₀ ≤ 2 * X.J / X.W ^ 4 :=
  (le_div_iff₀' X.scales.pos_of_isMonomial).2 X.log_mem.2

theorem t₀_ne_zero : X.t₀ ≠ 0 := (X.pos_of_le_mul_log X.log_mem.1).ne'

theorem normalizedLogAbsNorm_t₀_le : normalizedLogAbsNorm ((X.t₀ : 𝓞 F) : F) ≤ X.U * X.J :=
  (normalizedLogAbsNorm_natCast _).trans_le (X.log_t₀_le.trans X.scales.le_monomial)

/-- The index `(c, 0)`: the first Witt coordinate of `c`, and the block of depth one over `c`. -/
abbrev firstWittCoord (c : C) : WittIndex C n := ⟨c, 0, X.depth_pos⟩

/-- The weight one on the low digits of the first residue in the block `β`, as many as the depth of
`β`, and zero elsewhere. It defines `linePoint`. -/
abbrev lineWeight [DecidableEq C] (β : WittIndex C n) :
    WittIndex C n ⊕ WittIndex C n → DigitWeight n := Pi.single (.inl β) (low n (blockDepth β))

/-! ### Points over `F` -/

/-- Random rational integers `X β` (at `.inl β`) and `V β` (at `.inr β`), one pair for each block
`β`, of absolute value at most `e ^ U`. They are digit-uniform (`DigitUniformTuple`): the
filtrations by their `n` low digits have the norms that uniform residues give. So they replace, over
`F`, the uniform residues of `distributionFiltrations`. -/
def smallIntegers : X.DigitUniformTuple (WittIndex C n ⊕ WittIndex C n) :=
  (X.exists_independent _ (DependsOnFinite.const ())).choose

/-- The `X β` and `V β` are rational integers of absolute value at most `e ^ U`. -/
theorem smallIntegers_mem (ω α) : X.smallIntegers ω α ∈ Subring.logHouseBall ⊥ X.U :=
  (X.exists_independent _ (DependsOnFinite.const ())).choose_spec.2.2 ω α

section

variable [DecidableEq C] (β : WittIndex C n) (i : ℕ) (N : 𝓞 F)

/-- The linear map that takes the pairs `(X, V)` to `(t₀ ^ i X + N V, V)`. -/
abbrev lineMap : Module.End (𝓞 F) (WittIndex C n ⊕ WittIndex C n → 𝓞 F) :=
  (Matrix.fromBlocks (.diagonal fun _ => (X.t₀ ^ i : 𝓞 F)) (.diagonal fun _ => N) 0 1).toLin'

theorem det_lineMap_ne_zero : (X.lineMap i N).det ≠ 0 := by simp [X.t₀_ne_zero]

/-- The pairs `(t₀ ^ i X β + N V β, V β)` of random integers, again digit-uniform. -/
def lineTuple := X.smallIntegers.map _ (X.det_lineMap_ne_zero i N)

@[simp] theorem lineTuple_inl (ω) : X.lineTuple i N ω (.inl β) =
    X.t₀ ^ i * X.smallIntegers ω (.inl β) + N * X.smallIntegers ω (.inr β) := by
  simp [lineTuple, HeightScales.DigitUniformTuple.map, Matrix.fromBlocks_mulVec]

@[simp] theorem lineTuple_inr (ω) : X.lineTuple i N ω (.inr β) = X.smallIntegers ω (.inr β) := by
  simp [lineTuple, HeightScales.DigitUniformTuple.map, Matrix.fromBlocks_mulVec]

/-- The digit point (`DigitUniformTuple.point`, a limit of filtrations over `F`) of the random
integer `t₀ ^ i X β + N V β`, for a numerator `N ∈ 𝓞 F`, with the weight one (`lineWeight`) on its
lowest digits in base a large prime, as many as the depth of `β` (`blockDepth`). It is the point
over `F` that stands for the filtrations modulo primes by the digits of `X β + (N / t₀ ^ i) V β`
(`reducesWithNoise_linePoint`), which measure the order of vanishing at `N / t₀ ^ i`. -/
def linePoint : X.toFiltrationCone := (X.lineTuple i N).point (lineWeight β)

end

/-- The digit point `η` (`DigitUniformTuple.point`) of the small integers with the weight `b β ≥ 0`
on the `n` lowest digits of `V β`, in base a large prime, and none on the `X β`; here `b` is a
family of weights, not the number of blocks. For `b β ≤ maxExponent` it stands for the sums of the
filtrations `y β` modulo primes with these weights (`reducesWithNoise_weightPoint`), which measure
weighted degrees of polynomials. In `residualHeight` its steps `η_a`, `a` real, give the lattice
`∑ t₀ ^ (-a) η_a`, which allows `V β` a denominator of size about `t₀ ^ b β`. -/
def weightPoint (b : WittIndex C n → ℝ≥0) : X.toFiltrationCone :=
  X.smallIntegers.point (rightWeight b)

end JetScales

end WittVanishing
