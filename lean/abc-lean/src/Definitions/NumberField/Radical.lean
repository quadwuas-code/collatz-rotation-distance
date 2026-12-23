import Mathlib

/-!
# The radical in a number field

Let `K` be a number field. The radical in the `abc` conjecture is a product of norms `N v` of primes
`v` of `K`, each taken once. This file defines its logarithm, divided by `[K : ℚ]` like the
absolute logarithmic height `NumberField.absLogHeight₁`: for a set of primes (`truncatedCount`), and
for the equation `x + (1 - x) = 1` (`logRadical`).
-/

open Module Real NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

/-- The logarithm `log N v` of the absolute norm of a prime `v` of a number field. The norm is the
number of elements of the residue field. -/
noncomputable def IsDedekindDomain.HeightOneSpectrum.logNorm (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  log (Ideal.absNorm v.asIdeal)

namespace NumberField

/-- The truncated count `(∑_{v ∈ S} log N v) / [K : ℚ]` of a finite set `S` of primes. Over `ℚ`
it is the logarithm of the product of the primes in `S`. If `S` is the set of primes at which a
point meets a divisor, it is Vojta's counting function with every multiplicity truncated at one.
It has the junk value `0` for an infinite set. -/
noncomputable def truncatedCount (S : Set (HeightOneSpectrum (𝓞 K))) : ℝ :=
  (∑ᶠ v ∈ S, v.logNorm) / finrank ℚ K

/-- The logarithmic radical of the triple `x + (1 - x) = 1`: the truncated count of the primes at
which `x` reduces to `0`, `1` or `∞`, that is, at which `x` or `x - 1` is not a unit (a unit has
multiplicative valuation `1`). For `K = ℚ`, nonzero coprime integers `a + b = c` and
`x = a / c` it is the logarithm of the radical of `a b c`. Unlike `absLogHeight₁`, it depends on
`K`: it can shrink when `K` is enlarged, at primes that ramify; hence the discriminant term in the
`abc` theorems. It has the junk value `0` for `x = 0` and `x = 1`. -/
noncomputable def logRadical (x : K) : ℝ :=
  truncatedCount {v : HeightOneSpectrum (𝓞 K) | v.valuation K x ≠ 1 ∨ v.valuation K (x - 1) ≠ 1}

end NumberField
