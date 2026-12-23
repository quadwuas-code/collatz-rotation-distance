import Mathlib

/-!
# Balls of a real valuation

This file turns upper bounds for a valuation into membership in a filtration by submodules. Here `S`
is a commutative algebra over a ring `K` of constants, and `v` is a *real valuation* of `S` (a
multiplicative valuation with values in `ℝ≥0`) that is one on the nonzero constants.

The *ball* `v.ball K c` is the submodule of elements of value at most `exp c`; so `c` is the
logarithm of the radius, and plays the role of a bound for the order of a pole. Under products the
parameters `c` add (`mul_mem_ball`), division by `a` subtracts `log (v a)`
(`mul_mem_ball_iff`), and an `m`-th root divides `c` by `m` (`pow_mem_ball_iff`). Balls are used to
state bounds on poles for b-divisors and for filtrations of function fields.
-/

open Real
open scoped NNReal

namespace Valuation

variable (K : Type*) {S : Type*} [CommRing K] [CommRing S] [Algebra K S] (v : Valuation S ℝ≥0)
  [v.IsTrivialOn K]

/-- The ball of logarithmic radius `c`: the submodule of elements of value at most `exp c`. -/
noncomputable def ball (c : ℝ) : Submodule K S where
  __ := v.leAddSubgroup ⟨exp c, exp_nonneg c⟩
  smul_mem' a y hy := by
    change v (a • y) ≤ exp c
    rw [Algebra.smul_def, map_mul, NNReal.coe_mul]
    exact (mul_le_of_le_one_left (v y).2 (IsTrivialOn.valuation_algebraMap_le_one v a)).trans hy

variable {K v} {c c' : ℝ} {a y : S}

theorem mem_ball : y ∈ v.ball K c ↔ v y ≤ exp c := Iff.rfl

theorem ball_mono : Monotone (v.ball K) := fun _ _ le _ hy ↦ hy.trans (exp_le_exp.2 le)

instance : SetLike.GradedMonoid (v.ball K) where
  one_mem := by simp [mem_ball]
  mul_mem c c' x y hx hy := by
    rw [mem_ball, map_mul, NNReal.coe_mul, exp_add]
    exact mul_le_mul hx hy (v y).2 (exp_nonneg c)

theorem mul_mem_ball (ha : a ∈ v.ball K c) (hy : y ∈ v.ball K c') : a * y ∈ v.ball K (c + c') :=
  SetLike.mul_mem_graded ha hy

theorem pow_mem_ball (hy : y ∈ v.ball K c) (m : ℕ) : y ^ m ∈ v.ball K (m * c) :=
  nsmul_eq_mul m c ▸ SetLike.pow_mem_graded m hy

/-- Every element `y` lies in the ball of logarithmic radius `log (v y)`, also if `v y = 0`. -/
theorem mem_ball_log (y : S) : y ∈ v.ball K (log (v y)) := le_exp_log _

theorem log_le_of_mem_ball (ha : v a ≠ 0) (mem : a ∈ v.ball K c) : log (v a) ≤ c :=
  (log_le_iff_le_exp (by positivity)).2 mem

/-- `v (a * y) ≤ exp c` if and only if `v a = 0` or `v y ≤ exp (c - log (v a))`. -/
theorem mul_mem_ball_iff : a * y ∈ v.ball K c ↔ (v a ≠ 0 → y ∈ v.ball K (c - log (v a))) := by
  obtain zero | ne := eq_or_ne (v a) 0
  · simp [mem_ball, zero, exp_nonneg]
  · rw [imp_iff_right ne, mem_ball, mem_ball, exp_sub, exp_log (by positivity),
      le_div_iff₀' (by positivity), ← NNReal.coe_mul, ← map_mul]

/-- For `m ≠ 0`, `v (y ^ m) ≤ exp (m * c)` if and only if `v y ≤ exp c`. -/
theorem pow_mem_ball_iff {m : ℕ} (hm : m ≠ 0) : y ^ m ∈ v.ball K (m * c) ↔ y ∈ v.ball K c := by
  rw [mem_ball, mem_ball, map_pow, NNReal.coe_pow, exp_nat_mul,
    pow_le_pow_iff_left₀ (NNReal.coe_nonneg _) (exp_nonneg c) hm]

theorem nonneg_of_mem_ball (ha : 1 ≤ v a) (mem : a ∈ v.ball K c) : 0 ≤ c :=
  one_le_exp_iff.1 (le_trans (mod_cast ha) mem)

/-- If `v (y ^ m * a) ≤ exp c` with `m ≠ 0` and `v a ≥ 1`, then `v y ≤ exp (c / m)`. -/
theorem mem_ball_div_of_pow_mul_mem {m : ℕ} (hm : m ≠ 0) (ha : 1 ≤ v a)
    (mem : y ^ m * a ∈ v.ball K c) : y ∈ v.ball K (c / m) := by
  have le : v (y ^ m) ≤ v (y ^ m * a) := by simpa using le_mul_of_one_le_right' ha
  refine (pow_mem_ball_iff hm).1 ?_
  rw [mul_div_cancel₀ _ (mod_cast hm)]
  exact le_trans (mod_cast le) mem

/-- A ball that contains all `a i ^ m * y` contains `(∑ i, a i) ^ m * y`, as a sum is at most its
largest term. -/
theorem sum_pow_mul_mem_ball {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → S} {m : ℕ}
    (mem : ∀ i, a i ^ m * y ∈ v.ball K c) : (∑ i, a i) ^ m * y ∈ v.ball K c := by
  obtain ⟨i, largest⟩ := Finite.exists_max (v <| a ·)
  simp only [mem_ball, map_mul, map_pow] at mem ⊢
  grw [v.map_sum_le fun j _ ↦ largest j, mem]

open MvPolynomial in
/-- Let `K` be a field, `v` a real valuation trivial on `K` and `h ≠ 0` a polynomial in one variable
over `K`. If `v u ≤ exp c` and `v (h(u)) ≤ exp (-c)`, then `v u ≤ 1`; for `v u > 1` would give
`v (h(u)) = v u ^ deg h`, while `v (h(u) u) ≤ 1`. -/
theorem le_one_of_aeval_mem_ball {K : Type*} [Field K] [Algebra K S] [v.IsTrivialOn K]
    {σ : Type*} [Unique σ] {h : MvPolynomial σ K} (ne_zero : h ≠ 0) {u : S} (hu : u ∈ v.ball K c)
    (small : aeval (fun _ ↦ u) h ∈ v.ball K (-c)) : v u ≤ 1 := by
  by_contra! pole
  let P := uniqueAlgEquiv K σ h
  have value : v (P.aeval u) = v u ^ P.natDegree :=
    Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X u pole
      (EmbeddingLike.map_ne_zero_iff.2 ne_zero)
  rw [Polynomial.aeval_def, eval₂_const_uniqueAlgEquiv, ← aeval_def] at value
  have product : aeval (fun _ ↦ u) h * u ∈ v.ball K (-c + c) := mul_mem_ball small hu
  rw [mem_ball, map_mul, value, ← pow_succ, neg_add_cancel, exp_zero] at product
  exact (one_lt_pow₀ pole P.natDegree.succ_ne_zero).not_ge product

end Valuation
