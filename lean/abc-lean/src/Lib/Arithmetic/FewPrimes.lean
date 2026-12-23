import Lib.Growth.Scale

/-!
# A positive integer has few prime factors

A positive integer `N` with `ω` distinct prime factors has at least `2 ^ ω` divisors, and so
`ω ≤ t` if `N ≤ 2 ^ t` (`Nat.card_primeFactors_le_of_le_two_pow`).
-/

/-- A positive integer with `ω` distinct prime factors has at least `2 ^ ω` divisors. -/
theorem Nat.two_pow_card_primeFactors_le {N : ℕ} (pos : 0 < N) :
    2 ^ N.primeFactors.card ≤ N.divisors.card := by
  rw [Nat.card_divisors pos.ne']
  refine Finset.pow_card_le_prod _ _ _ fun p hp => ?_
  have ne : N.factorization p ≠ 0 := Finsupp.mem_support_iff.1 hp
  omega

/-- A positive integer that is at most `2 ^ t` has at most `t` distinct prime factors. -/
theorem Nat.card_primeFactors_le_of_le_two_pow {N t : ℕ} (pos : 0 < N) (le : N ≤ 2 ^ t) :
    N.primeFactors.card ≤ t := by
  grw [← Nat.pow_le_pow_iff_right one_lt_two, Nat.two_pow_card_primeFactors_le pos,
    N.card_divisors_le_self, le]
