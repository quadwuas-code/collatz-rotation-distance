import Lib.Height.Roots
import Lib.NumberField.House.Bounds
import Lib.Polynomial.Divisibility.FractionField

/-!
# The house and the height

This file compares heights of algebraic numbers with the archimedean size of integers. Here `K` is a
number field, `h` is the absolute logarithmic Weil height, and the house of `x : K` is the largest
modulus of its complex conjugates.

The algebraic integers of house at most `exp t` are the numbers of absolute value at most `exp t` at
the infinite places and at most `1` at the primes (`isIntegral_and_house_le_iff`). They have
`h(x) ≤ |t|` (`absLogHeight₁_le_abs_of_abs_le`, `absLogHeight₁_le_of_house_le`).
-/

open Module Function Real Matrix IsDedekindDomain

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- A number is an algebraic integer of house at most `exp t` if and only if
`|x| ≤ exp (w.arch * t)` at every place `w`. The bound is `exp t` at the infinite places (where
`w.arch = 1`) and `1` at the primes (where `w.arch = 0`). -/
theorem isIntegral_and_house_le_iff {x : K} {t : ℝ} :
    IsIntegral ℤ x ∧ house x ≤ exp t ↔ ∀ w : Place K, w.abs x ≤ exp (w.arch * t) := by
  rw [Place.isIntegral_iff_abs_finite_le_one, house_le_iff_forall_infinitePlace]
  constructor
  · rintro ⟨finite_le, infinite_le⟩ (v | v) <;> simp [finite_le, infinite_le]
  · exact fun le ↦ ⟨fun v ↦ by simpa using le (.finite v), fun v ↦ by simpa using le (.infinite v)⟩

/-- If `x` has absolute value at most `exp t` at the infinite places and at most `1` at the primes,
then its absolute logarithmic height is at most `|t|`. -/
theorem absLogHeight₁_le_abs_of_abs_le {x : K} {t : ℝ}
    (le : ∀ w : Place K, w.abs x ≤ exp (w.arch * t)) : absLogHeight₁ x ≤ |t| := by
  have le_abs (w : Place K) : w.abs x ≤ exp (w.arch * |t|) := by grw [le, le_abs_self t]
  simpa using absLogHeight₁_le_placeAverage (fun w ↦ by positivity) le_abs

/-- An algebraic integer whose house is at most `exp t`, with `t ≥ 0`, has absolute logarithmic
height at most `t`. -/
theorem absLogHeight₁_le_of_house_le {x : K} (integral : IsIntegral ℤ x) {t : ℝ} (ht : 0 ≤ t)
    (house_le : house x ≤ exp t) : absLogHeight₁ x ≤ t :=
  (absLogHeight₁_le_abs_of_abs_le (isIntegral_and_house_le_iff.1 ⟨integral, house_le⟩)).trans_eq
    (abs_of_nonneg ht)

end NumberField
