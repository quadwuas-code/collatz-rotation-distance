import Lib.Growth.Scale

/-!
# The exponential of a scale

This file makes the rules for growth scales apply to multiplicative heights, norms and indices, that
is, to quantities whose logarithm is bounded by a scale. A scale `σ` (`GrowthScale`) has dimensions
`σ.dim s`, which bound exponents, and sizes `σ s`; going from the level `s` to `s + 1` allows
doubling a dimension and raising a size to the power of a dimension. Two scales are made from `σ`:
* `σ.exp b` has dimension `σ s` and size `b ^ σ s`, for a base `b ≥ 2`;
* `σ.expSameDim` has the size `2 ^ σ s`, but keeps the dimension `σ.dim s`.

So the rules for numbers at most `2 ^ σ s` are the usual rules, read in `σ.exp 2`. For example,
`GrowthScale.mul_le` on `σ.exp 2` says that a product of two numbers, each at most `2 ^ σ s`, is
at most `2 ^ σ (s + 1)`. With the base `X + 2` the sizes are polynomial in the natural number `X`.
The scale `σ.polySameDim X` (`Lib.Growth.Scale`) also has sizes polynomial in `X`, but allows
exponents only up to `σ.dim s`. These scales are used, for example, in the bounds for Shimura
varieties and in the effective Shafarevich theorems.
-/

namespace GrowthScale

section Scales

variable (σ : GrowthScale) (s : ℕ)

/-- The scale with sizes `b ^ σ s` and dimensions `σ s`, for a base `b ≥ 2`. The base `2` bounds
the numbers whose binary logarithm is at most `σ s`, and lets them be raised to powers up to `σ s`.
The base `X + 2` expresses bounds that are polynomial in the natural number `X`, of degree `σ s`. -/
def exp (b : ℕ) [b.AtLeastTwo] : GrowthScale where
  dim := σ.size
  size s := b ^ σ s
  two_le_dim := σ.two_le
  dim_le_size _ := (Nat.lt_pow_self Nat.AtLeastTwo.one_lt).le
  two_mul_dim_le s := mul_le (σ.two_le s) le_rfl
  size_pow_dim_le s :=
    (pow_mul ..).ge.trans (Nat.pow_le_pow_right (NeZero.pos b) (σ.mul_self_le s))

@[simp] theorem dim_exp : (σ.exp 2).dim s = σ s := rfl

@[simp] theorem size_exp : σ.exp 2 s = 2 ^ σ s := rfl

/-- In `σ.exp (X + 2)`, the size `σ s` may serve as an exponent at level `s`. -/
theorem le_dim_pow (X : ℕ) : σ s ≤ (σ.exp (X + 2)).dim s := le_rfl

/-- The number `X + 2` has every level in the scale `σ.exp (X + 2)`. -/
theorem add_two_le_pow (X : ℕ) : X + 2 ≤ σ.exp (X + 2) s :=
  Nat.le_self_pow (Nat.ne_zero_of_lt (σ.two_le s)) _

/-- The number `X` has every level in the scale `σ.exp (X + 2)`. -/
theorem le_pow (X : ℕ) : X ≤ σ.exp (X + 2) s := le_self_add.trans (σ.add_two_le_pow s X)

/-- For `X > 0` the size `(X + 2) ^ σ s` is at most a power of `2 X`. -/
theorem pow_le_two_mul_pow {X : ℕ} (pos : 0 < X) : σ.exp (X + 2) s ≤ (2 * X) ^ σ (s + 1) :=
  calc (X + 2) ^ σ s ≤ ((2 * X) ^ 2) ^ σ s := Nat.pow_le_pow_left (by nlinarith) _
    _ = (2 * X) ^ (2 * σ s) := (pow_mul ..).symm
    _ ≤ (2 * X) ^ σ (s + 1) := Nat.pow_le_pow_right (by omega) (mul_le (σ.two_le s) le_rfl)

/-- If `x ≤ σ s` implies `f x ≤ σ.dim (s + 1)`, then applying `f` to a dimension of `σ.exp (X + 2)`
costs one level. -/
theorem Absorbs.dimAbsorbs_pow {σ : GrowthScale} {f : ℕ → ℕ} (hσ : σ.Absorbs f) (X : ℕ) :
    (σ.exp (X + 2)).DimAbsorbs f :=
  fun s x hx => (hσ s x hx).trans (σ.dim_le_size _)

/-- The scale with sizes `2 ^ σ s` and the unchanged dimensions `σ.dim s`. It bounds the quantities
whose binary logarithm is at most `σ s`. -/
def expSameDim : GrowthScale where
  dim := σ.dim
  size s := 2 ^ σ s
  two_le_dim := σ.two_le_dim
  dim_le_size s := le_two_pow_of_le (σ.dim_le_size s)
  two_mul_dim_le := σ.two_mul_dim_le
  size_pow_dim_le s := (σ.exp 2).pow_le_size_succ_of_le_dim le_rfl (σ.dim_le_size s)

@[simp] theorem dim_expSameDim : σ.expSameDim.dim s = σ.dim s := rfl

@[simp] theorem size_expSameDim : σ.expSameDim s = 2 ^ σ s := rfl

end Scales

/-! ### Numbers at most `2 ^ σ s`

These are the rules for `σ.exp 2`, in the form in which the tactic `small` applies them. -/

variable {σ : GrowthScale} {s t a b : ℕ}

/-- A bound by `2 ^ σ s` persists at higher levels. -/
theorem le_two_pow_of_le_two_pow (ha : a ≤ 2 ^ σ s) (hst : s ≤ t) : a ≤ 2 ^ σ t :=
  (σ.exp 2).le_size_of_level_le ha hst

/-- The sum of two numbers at most `2 ^ σ s` is at most `2 ^ σ (s + 1)`. -/
theorem add_le_two_pow (ha : a ≤ 2 ^ σ s) (hb : b ≤ 2 ^ σ s) : a + b ≤ 2 ^ σ (s + 1) :=
  (σ.exp 2).add_le ha hb

/-- The product of two numbers at most `2 ^ σ s` is at most `2 ^ σ (s + 1)`. -/
theorem mul_le_two_pow (ha : a ≤ 2 ^ σ s) (hb : b ≤ 2 ^ σ s) : a * b ≤ 2 ^ σ (s + 1) :=
  (σ.exp 2).mul_le ha hb

/-- A number at most `2 ^ σ s`, raised to an exponent of level `s`, is at most `2 ^ σ (s + 1)`. -/
theorem pow_le_two_pow (ha : a ≤ 2 ^ σ s) (hb : b ≤ σ s) : a ^ b ≤ 2 ^ σ (s + 1) :=
  (σ.exp 2).pow_le_size_succ_of_le_dim ha hb

/-- The factorial of a number of level `s` is at most `2 ^ σ (s + 1)`. -/
theorem factorial_le_two_pow (ha : a ≤ σ s) : a.factorial ≤ 2 ^ σ (s + 1) :=
  (σ.exp 2).factorial_le ha

end GrowthScale
