import Mathlib

/-!
# Bounding an expression by a power of two

This file is automation for the size estimates of step 1 (Seed) and may be skipped. It provides the
tactic `log_bound`, which proves `e ≤ 2 ^ j` for an expression `e` in natural numbers
built from sums, products and powers. It bounds each subexpression by a power of two: exponents add
under products and are multiplied under powers, and a sum has one more than the larger exponent. It
then compares the resulting exponent with `j` by linear arithmetic. For example, with a hypothesis
`a ≤ 2 ^ i` it proves `a * a + a ≤ 2 ^ (2 * i + 1)`. It is used in `New.Seed.Uncrossing.PatchLemma`,
`New.Seed.VertexReduction.PatchReplacement` and `New.Seed.Diagonalization`.
-/

namespace Cost
variable {a b i j : ℕ}

theorem le_two_pow_of_exponent_le (h : a ≤ 2 ^ i) (e : i ≤ j) : a ≤ 2 ^ j :=
  h.trans (Nat.pow_le_pow_right two_pos e)

theorem add_le_two_pow_max_add_one (h : a ≤ 2 ^ i) (h' : b ≤ 2 ^ j) :
    a + b ≤ 2 ^ (max i j + 1) := by
  grw [le_two_pow_of_exponent_le h (le_max_left i j),
    le_two_pow_of_exponent_le h' (le_max_right i j), pow_succ, mul_two]

/-- If `a ≤ 2 ^ i` and `b ≤ 2 ^ j`, then `a * b ≤ 2 ^ (i + j)`. -/
theorem log_mul (h : a ≤ 2 ^ i) (h' : b ≤ 2 ^ j) : a * b ≤ 2 ^ (i + j) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add ..).symm

/-- If `a ≤ 2 ^ i`, then `a ^ j ≤ 2 ^ (i * j)`. -/
theorem log_pow (h : a ≤ 2 ^ i) : a ^ j ≤ 2 ^ (i * j) :=
  (Nat.pow_le_pow_left h j).trans_eq (pow_mul ..).symm

/-- Bounds `e` by `2 ^ i` for an exponent `i` that is found on the way. -/
syntax "log_step" : tactic
macro_rules | `(tactic| log_step) => `(tactic| with_reducible first
  | exact le_rfl | assumption
  | (apply add_le_two_pow_max_add_one; log_step; log_step)
  | (apply log_mul; log_step; log_step)
  | (apply log_pow; log_step)
  | exact Nat.lt_two_pow_self.le)

/-- Proves `e ≤ 2 ^ j` by recursion on `e`, comparing exponents by linear integer
arithmetic (`lia`). A part `a` of `e` that is not split further is a power of two, or is bounded by
a hypothesis `a ≤ 2 ^ i`, or else by the crude `a ≤ 2 ^ a`, which also serves for numerals. -/
macro "log_bound" : tactic => `(tactic| (
  try simp only [← pow_add, ← pow_mul, one_mul, mul_one]
  with_reducible apply le_two_pow_of_exponent_le
  log_step
  lia))

end Cost
