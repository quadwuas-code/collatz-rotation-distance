import Mathlib

/-!
# Binomial coefficients modulo `p`

This file gives columns of Pascal's triangle that begin with numbers prime to a prime `p`. Let `D`
be a multiple of `p ^ a`. Then `p` divides no `j.choose D` with `D ≤ j < p ^ (a + 1)`
(`Nat.not_dvd_choose_of_pow_dvd`), because by Kummer's theorem the exponent of `p` in it is the
number of carries in the sum `D + (j - D)` in base `p`. So in characteristic `p` the Hasse
derivative `∂ ^ D / D!` kills no power `X ^ j` in this range; `New.WittVanishing.JetDuality.Pairing`
uses this.

Reference: Kummer, *Über die Ergänzungssätze zu den allgemeinen Reciprocitätsgesetzen*, 1852.
-/

/-- By **Kummer's theorem** a prime `p` does not divide `j.choose D` if `p ^ a` divides `D` and
`D ≤ j < p ^ (a + 1)`: there is no carry in the sum `D + (j - D)` in base `p`, as the last `a`
digits of `D` are zero and the sum has no further digit than the next. -/
theorem Nat.not_dvd_choose_of_pow_dvd {p a D j : ℕ} [hp : Fact p.Prime] (dvd : p ^ a ∣ D)
    (le : D ≤ j) (lt : j < p ^ (a + 1)) : ¬p ∣ j.choose D := by
  have no_carry (i) (mem : i ∈ Finset.Ico 1 (a + 1)) : D % p ^ i + (j - D) % p ^ i < p ^ i := by
    have low : p ^ i ∣ D := (pow_dvd_pow p (by grind)).trans dvd
    simpa [Nat.mod_eq_zero_of_dvd low] using Nat.mod_lt _ (pow_pos hp.out.pos i)
  rw [hp.out.dvd_iff_one_le_factorization (Nat.choose_pos le).ne',
    Nat.factorization_choose hp.out le (Nat.log_lt_of_lt_pow' a.succ_ne_zero lt),
    Finset.filter_false_of_mem fun i mem => (no_carry i mem).not_ge]
  simp
