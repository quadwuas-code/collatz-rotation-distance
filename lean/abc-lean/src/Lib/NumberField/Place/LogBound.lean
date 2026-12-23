import Lib.Height.Absolute
import Lib.NumberField.Place.Average

/-!
# The local error of an integer

This file lets one positive integer `N` stand for the constants of an estimate at all places of a
number field `F`. The *local error* of `N` at a place `w` is `|log |N|_w|`. It is
`log N` at an infinite place and `-log |N|_w` at a prime, so it is zero at the primes that do not
divide `N`. If `m * n` divides `N`, then its exponential is at least `m ^ w.arch / |n|_w`, where
`w.arch` is `1` at the infinite places and `0` at the primes (`pow_arch_div_le_exp_abs_log_abs`).
So `N = 6` pays for a factor `2` in the triangle inequality and for a division by `3`: its local
error is `log 6` at infinity, `log 2` above `2` and `log 3` above `3`. For `N = 0` it is `0`, as
`log 0 = 0`.

By the product formula the weighted average over the places is `2 log N`, whatever the field
(`placeAverage_abs_log_abs_natCast`). So this is the standard example of an effective function of
bounded degree (`IsEffectiveOfDegreeLE`). It is the error with which inequalities pass from the
valuation rings of a function field to the places of `F` (`Lib.Elimination.Arithmetic.Shadow`), and
it enters the bounds for Weil functions (`Lib.Scheme.SmoothProper.Weil`).
-/

open Real

/-- For `x > 0` the number `exp |log x|` is the larger of `x` and `x⁻¹`. -/
theorem Real.exp_abs_log {x : ℝ} (hx : 0 < x) : exp |log x| = max x x⁻¹ := by
  rw [abs_eq_max_neg, exp_monotone.map_max, exp_neg, exp_log hx]

/-- The number `exp |log |a||` is the absolute value of an element of the field, namely of `a`, of
`a⁻¹` or, if `a = 0`, of `1`. -/
theorem AbsoluteValue.exists_apply_eq_exp_abs_log {K : Type*} [Field K] (w : AbsoluteValue K ℝ)
    (a : K) : ∃ s, w s = exp |log (w a)| := by
  obtain rfl | ne := eq_or_ne a 0
  · exact ⟨1, by simp⟩
  rw [exp_abs_log (w.pos ne), ← map_inv₀ w]
  exact max_rec' (· ∈ Set.range w) ⟨a, rfl⟩ ⟨a⁻¹, rfl⟩

namespace NumberField.Place

variable {F : Type*} [Field F] [NumberField F] (w : Place F) {m n N N' : ℕ}

/-- The local error of `N` is `2 log N - log |N|_w = log N` at an infinite place, where
`w.arch = 1`, and `-log |N|_w` at a prime, where `w.arch = 0`. -/
theorem abs_log_abs_natCast (N : ℕ) : |log (w.abs N)| = w.arch * (2 * log N) - log (w.abs N) := by
  cases w with
  | infinite v => simp [two_mul, log_natCast_nonneg]
  | finite v =>
    have le_one : (finite v).abs N ≤ 1 := by simpa using (finite v).abs.natCast_le_pow_arch N
    simp [log_nonpos (apply_nonneg _ _) le_one]

/-- The local error of a product of two positive integers is the sum of their local errors. -/
theorem abs_log_abs_mul (hN : N ≠ 0) (hN' : N' ≠ 0) :
    |log (w.abs (N * N' : ℕ))| = |log (w.abs N)| + |log (w.abs N')| := by
  simp only [abs_log_abs_natCast]
  simp [log_mul, hN, hN']
  ring

/-- The local error of a divisor of a positive integer is at most that of the integer, at every
place. -/
theorem abs_log_abs_le_of_dvd (hN' : N' ≠ 0) (dvd : N ∣ N') :
    |log (w.abs N)| ≤ |log (w.abs N')| := by
  obtain ⟨m, rfl⟩ := dvd
  rw [w.abs_log_abs_mul (left_ne_zero_of_mul hN') (right_ne_zero_of_mul hN')]
  exact le_add_of_nonneg_right (abs_nonneg _)

/-- The exponential of the local error of `N` is at least `N` at an infinite place and at least `1`
at a prime. -/
theorem pow_arch_le_exp_abs_log_abs (N : ℕ) : (N : ℝ) ^ w.arch ≤ exp |log (w.abs N)| := by
  cases w <;> simp [abs_of_nonneg (log_natCast_nonneg N), le_exp_log]

/-- If `m * n` divides `N ≠ 0`, then the exponential of the local error of `N` is at least
`m / |n|_w` at an infinite place and at least `1 / |n|_w` at a prime. -/
theorem pow_arch_div_le_exp_abs_log_abs (hN : N ≠ 0) (dvd : m * n ∣ N) :
    (m : ℝ) ^ w.arch / w.abs n ≤ exp |log (w.abs N)| := by
  obtain ⟨hm, hn⟩ := mul_ne_zero_iff.1 (ne_zero_of_dvd_ne_zero hN dvd)
  have inv_le : (w.abs n)⁻¹ ≤ exp |log (w.abs n)| := by simp [exp_abs_log, hn]
  grw [← w.abs_log_abs_le_of_dvd hN dvd, w.abs_log_abs_mul hm hn, exp_add, div_eq_mul_inv, inv_le,
    w.pow_arch_le_exp_abs_log_abs m]

/-- The average of the local error of `N` over the places is `2 log N`, twice the height of `N`. -/
theorem placeAverage_abs_log_abs_natCast (N : ℕ) :
    placeAverage (fun w : Place F ↦ |log (w.abs N)|) = 2 * log N := by
  rw [placeAverage_abs_log_abs, absLogHeight₁_natCast]

end NumberField.Place
