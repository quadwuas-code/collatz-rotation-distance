import Mathlib

/-!
# The order at a discrete valuation

This file turns a multiplicative discrete valuation into the additive order of vanishing. Let `v` be
a valuation on a field `K` with values in `ℤᵐ⁰`. The *order* `v.ord x` of `x ≠ 0` is the integer
with `v x = exp (-v.ord x)`; it is additive on products.

If `π` has order one at `v`, and `w` is a valuation with the same valuation ring, then
`w.ord x = w.ord π * v.ord x` (`IsEquiv.ord_eq_mul`), because `x` is a unit times a power of `π`.
The factor `w.ord π` is the ramification index. The orders at a place of a curve, at a prime of a
Dedekind domain and at a discrete valuation ring are all special cases of `ord`.
-/

open WithZero

namespace Valuation

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {x y : K}

/-- The order of vanishing of `x` at `v`: the integer `n` with `v x = exp (-n)`. By convention
`v.ord 0 = 0`. -/
def ord (x : K) : ℤ := -log (v x)

/-- Elements with the same value, at valuations of possibly different fields, have the same
order. -/
theorem ord_congr {L : Type*} [Field L] {w : Valuation L ℤᵐ⁰} {y : L} (eq : v x = w y) :
    v.ord x = w.ord y :=
  congr(-log $eq)

@[simp] theorem ord_zero : v.ord 0 = 0 := by simp [ord]

@[simp] theorem ord_one : v.ord 1 = 0 := by simp [ord]

@[simp] theorem ord_neg (x : K) : v.ord (-x) = v.ord x := by simp [ord]

@[simp] theorem ord_inv (x : K) : v.ord x⁻¹ = -v.ord x := by simp [ord]

@[simp] theorem ord_pow (x : K) (n : ℕ) : v.ord (x ^ n) = n * v.ord x := by simp [ord]

@[simp] theorem ord_zpow (x : K) (n : ℤ) : v.ord (x ^ n) = n * v.ord x := by simp [ord]

theorem ord_mul (hx : x ≠ 0) (hy : y ≠ 0) : v.ord (x * y) = v.ord x + v.ord y := by
  simp [ord, log_mul, hx, hy, add_comm]

theorem ord_div (hx : x ≠ 0) (hy : y ≠ 0) : v.ord (x / y) = v.ord x - v.ord y := by
  rw [div_eq_mul_inv, v.ord_mul hx (inv_ne_zero hy), ord_inv, sub_eq_add_neg]

/-- The order of a product of nonzero elements is the sum of their orders. -/
theorem ord_prod {ι : Type*} {s : Finset ι} {x : ι → K} (hx : ∀ i ∈ s, x i ≠ 0) :
    v.ord (∏ i ∈ s, x i) = ∑ i ∈ s, v.ord (x i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => simp_all [v.ord_mul, Finset.prod_eq_zero_iff]

/-- The value of a nonzero element is the exponential of minus its order. -/
theorem apply_eq_exp_neg_ord (hx : x ≠ 0) : v x = exp (-v.ord x) := by
  rw [ord, neg_neg, exp_log (v.ne_zero_iff.mpr hx)]

/-- A nonzero element has order at least `n` if and only if its value is at most `exp (-n)`. -/
theorem le_ord_iff (hx : x ≠ 0) {n : ℤ} : n ≤ v.ord x ↔ v x ≤ exp (-n) := by
  rw [v.apply_eq_exp_neg_ord hx, exp_le_exp, neg_le_neg_iff]

/-- Of two nonzero elements, the one with the larger order has the smaller value. -/
theorem ord_le_ord_iff (hx : x ≠ 0) (hy : y ≠ 0) : v.ord x ≤ v.ord y ↔ v y ≤ v x := by
  rw [v.le_ord_iff hy, ← v.apply_eq_exp_neg_ord hx]

/-- The elements of nonnegative order form the valuation ring. -/
theorem ord_nonneg_iff : 0 ≤ v.ord x ↔ v x ≤ 1 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · rw [v.le_ord_iff hx, neg_zero, exp_zero]

/-- A nonzero element has positive order if and only if it lies in the maximal ideal. -/
theorem ord_pos_iff (hx : x ≠ 0) : 0 < v.ord x ↔ v x < 1 := by
  rw [v.apply_eq_exp_neg_ord hx, ← exp_zero, exp_lt_exp, neg_lt_zero]

/-- A nonzero element has order zero if and only if it is a unit of the valuation ring. -/
theorem ord_eq_zero_iff (hx : x ≠ 0) : v.ord x = 0 ↔ v x = 1 := by
  rw [v.apply_eq_exp_neg_ord hx, exp_eq_one, neg_eq_zero]

variable {v} {π ϖ : K}

/-- If `v` takes every value, then every integer is the order of a nonzero element. -/
theorem exists_ord_eq (onto : Function.Surjective v) (n : ℤ) : ∃ x ≠ 0, v.ord x = n := by
  obtain ⟨x, hx⟩ := onto (exp (-n))
  exact ⟨x, v.ne_zero_iff.1 (by simp [hx]), by simp [ord, hx]⟩

theorem ne_zero_of_ord_eq_one (hπ : v.ord π = 1) : π ≠ 0 := fun zero ↦ by simp [zero] at hπ

/-! ### Valuations with the same ring -/

namespace IsEquiv

/-- If `w` has the same valuation ring as `v` and `π` has order one at `v`, then
`w x = w π ^ v.ord x` for all `x ≠ 0`. -/
theorem eq_zpow_ord {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {w : Valuation K Γ}
    (equiv : v.IsEquiv w) (hπ : v.ord π = 1) (hx : x ≠ 0) : w x = w π ^ v.ord x := by
  rw [← map_zpow₀, ← equiv.eq_iff, v.apply_eq_exp_neg_ord hx,
    v.apply_eq_exp_neg_ord (zpow_ne_zero _ (ne_zero_of_ord_eq_one hπ)), ord_zpow, hπ, mul_one]

variable {w : Valuation K ℤᵐ⁰} (equiv : v.IsEquiv w) (hπ : v.ord π = 1)
include equiv hπ

/-- The ramification index `w.ord π` of `w` over `v` is positive. -/
theorem ord_pos : 0 < w.ord π := by
  have π_ne : π ≠ 0 := ne_zero_of_ord_eq_one hπ
  rw [w.ord_pos_iff π_ne, ← equiv.lt_one_iff_lt_one, ← v.ord_pos_iff π_ne, hπ]
  exact one_pos

/-- If `w` has the same valuation ring as `v` and `π` has order one at `v`, then the order at `w` is
the order at `v` times the ramification index `w.ord π`. -/
theorem ord_eq_mul (x : K) : w.ord x = w.ord π * v.ord x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · simp [ord, equiv.eq_zpow_ord hπ hx, mul_comm]

/-- Two valuations with the same valuation ring are equal if each has an element of order one. -/
theorem eq_of_ord_eq_one (hϖ : w.ord ϖ = 1) : v = w := by
  have unramified : w.ord π = 1 :=
    Int.eq_one_of_mul_eq_one_right (equiv.ord_pos hπ).le (equiv.ord_eq_mul hπ ϖ ▸ hϖ)
  ext x
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · rw [v.apply_eq_exp_neg_ord hx, w.apply_eq_exp_neg_ord hx, equiv.ord_eq_mul hπ, unramified,
      one_mul]

/-- Two valuations with the same valuation ring are equal if `v` has an element of order one, and
some element has a pole at `v` and no higher pole at `w`. -/
theorem eq_of_ord_neg (pole : v.ord x < 0) (le : v.ord x ≤ w.ord x) : v = w :=
  -- The order at `w` is `e ≥ 1` times that at `v`, and `e > 1` would raise the pole of `x`.
  have unramified : w.ord π = 1 := by nlinarith [equiv.ord_pos hπ, equiv.ord_eq_mul hπ x]
  equiv.eq_of_ord_eq_one hπ unramified

end IsEquiv

end Valuation
