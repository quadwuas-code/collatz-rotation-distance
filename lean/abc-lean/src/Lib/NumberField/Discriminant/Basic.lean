import Lib.NumberField.Order

/-!
# The logarithmic root discriminant

This file defines the quantities through which estimates depend on a number field `K` of degree `d`
and discriminant `D`, and compares them. The logarithmic root discriminant is
`log (rootDiscr K) = log |D| / d`. A crude constant of Minkowski type, for a basis of `K`, is
`logDegreeRootDiscr K = 8 (1 + log d) + log |D| / d`. The error term of height inequalities with an
exponent `B` is `degreeDiscrError K B = (1 + log d) ^ B + log |D| / d`. For `B > 0`
`logDegreeRootDiscr K` is at most `8` times the error term
(`logDegreeRootDiscr_le_mul_degreeDiscrError`). Adelic geometry of numbers and the inequalities of
`New.Vojta` are stated in these terms.
-/

open Module Function Real IsDedekindDomain

namespace NumberField


/-- The sum `8 (1 + log [K : ℚ]) + log |D_K| / [K : ℚ]`, a crude constant of Minkowski
type for `K`: if logarithmic radii in the value groups at the places average at least this much,
some basis of `K` over `ℚ` lies within these radii. The factor `8` covers the powers of the degree
that are lost in the transference theorem. -/
noncomputable def logDegreeRootDiscr (K : Type*) [Field K] [NumberField K] : ℝ :=
  8 * (1 + log (finrank ℚ K)) + log (rootDiscr K)

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-! ### The root discriminant -/

variable (K)

/-- The logarithm of the root discriminant is `log |D_K| / [K : ℚ]`. It is the normalised degree of
the different (`log_rootDiscr_eq_primeAverage` in `Lib.NumberField.Discriminant.Different`), and
classically it does not change in unramified extensions. -/
theorem log_rootDiscr : log (rootDiscr K) = log |(discr K : ℝ)| / finrank ℚ K := by
  rw [rootDiscr_def, log_rpow (by simpa using discr_ne_zero K), Int.cast_abs, inv_mul_eq_div]

theorem finrank_mul_log_rootDiscr : finrank ℚ K * log (rootDiscr K) = log |(discr K : ℝ)| := by
  rw [log_rootDiscr]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr finrank_pos.ne')

theorem log_abs_discr_nonneg : 0 ≤ log |(discr K : ℝ)| := by
  simpa using log_intCast_nonneg (discr K)

theorem log_rootDiscr_nonneg : 0 ≤ log (rootDiscr K) := by
  rw [log_rootDiscr]
  exact div_nonneg (log_abs_discr_nonneg K) (Nat.cast_nonneg _)

theorem log_rootDiscr_le_log_abs_discr : log (rootDiscr K) ≤ log |(discr K : ℝ)| := by
  rw [log_rootDiscr]
  exact div_le_self (log_abs_discr_nonneg K) (Nat.one_le_cast.mpr finrank_pos)

variable {K} in
/-- If `|D_K| ≤ D`, then `1 + log |D_K|` is at most the integer `⌊log₂ D⌋ + 2`. -/
theorem one_add_log_abs_discr_le {D : ℕ} (hD : (discr K).natAbs ≤ D) :
    1 + log |(discr K : ℝ)| ≤ (Nat.log 2 D + 2 : ℕ) := by
  have discr_le : |(discr K : ℝ)| ≤ exp (Nat.log 2 D + 1 : ℕ) := by
    grw [← exp_one_pow, ← exp_one_gt_two, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hD.trans (Nat.lt_pow_succ_log_self one_lt_two D).le
  grw [(log_le_iff_le_exp (by simpa using discr_ne_zero K)).2 discr_le, add_comm]
  norm_cast

@[simp] theorem log_rootDiscr_rat : log (rootDiscr ℚ) = 0 := by
  rw [rootDiscr_rat, log_one]

/-! ### The error terms -/

theorem one_le_logDegreeRootDiscr : 1 ≤ logDegreeRootDiscr K := by
  rw [logDegreeRootDiscr]
  linarith [log_natCast_nonneg (finrank ℚ K), log_rootDiscr_nonneg K]

/-- The exponential of `logDegreeRootDiscr K` is at least `100 [K : ℚ]`, as `exp 8 ≥ 100`. -/
theorem hundred_mul_finrank_le_exp : 100 * finrank ℚ K ≤ exp (logDegreeRootDiscr K) := by
  have le : (8 : ℕ) + log (finrank ℚ K) ≤ logDegreeRootDiscr K := by
    rw [logDegreeRootDiscr, Nat.cast_ofNat]
    linarith [log_natCast_nonneg (finrank ℚ K), log_rootDiscr_nonneg K]
  grw [← le, exp_add, exp_log (mod_cast finrank_pos), ← exp_one_pow, ← exp_one_gt_two]
  gcongr
  norm_num

/-- The loss in the geometry of numbers over `ℚ` is `8`. -/
theorem logDegreeRootDiscr_rat : logDegreeRootDiscr ℚ = 8 := by
  simp [logDegreeRootDiscr]

theorem log_rootDiscr_le_logDegreeRootDiscr : log (rootDiscr K) ≤ logDegreeRootDiscr K :=
  le_add_of_nonneg_left (by positivity)

theorem one_le_one_add_log_finrank : 1 ≤ 1 + log (finrank ℚ K) :=
  le_add_of_nonneg_right (log_natCast_nonneg _)

theorem one_add_log_finrank_le : 1 + log (finrank ℚ K) ≤ finrank ℚ K := by
  linarith [log_le_sub_one_of_pos (Nat.cast_pos.2 (finrank_pos (R := ℚ) (M := K)))]

/-- The error term `(1 + log d) ^ B + log |D| / d` in height inequalities over a number field of
degree `d` and discriminant `D`. The exponent `B` is a natural number that each inequality
supplies. -/
noncomputable def degreeDiscrError (B : ℕ) : ℝ := (1 + log (finrank ℚ K)) ^ B + log (rootDiscr K)

/-- The error term of `ℚ` is `1`. -/
theorem degreeDiscrError_rat (B : ℕ) : degreeDiscrError ℚ B = 1 := by
  simp [degreeDiscrError]

theorem one_add_log_pow_le_degreeDiscrError (B : ℕ) :
    (1 + log (finrank ℚ K)) ^ B ≤ degreeDiscrError K B :=
  le_add_of_nonneg_right (log_rootDiscr_nonneg K)

theorem one_le_degreeDiscrError (B : ℕ) : 1 ≤ degreeDiscrError K B :=
  (one_le_pow₀ (one_le_one_add_log_finrank K)).trans (one_add_log_pow_le_degreeDiscrError K B)

theorem degreeDiscrError_mono : Monotone (degreeDiscrError K) :=
  fun _ _ le ↦ add_le_add_left (pow_le_pow_right₀ (one_le_one_add_log_finrank K) le) _

section

variable {K} {A A' B B' : ℕ}

/-- For `H ≥ 0`, a bound of the shape `A (H + degreeDiscrError K B)` does not decrease when the
constants `A` and `B` grow. -/
theorem mul_add_degreeDiscrError_mono {H : ℝ} (hH : 0 ≤ H) (hA : A ≤ A') (hB : B ≤ B') :
    A * (H + degreeDiscrError K B) ≤ A' * (H + degreeDiscrError K B') := by
  have := one_le_degreeDiscrError K B
  gcongr
  exact degreeDiscrError_mono K hB

/-- The error term `A * degreeDiscrError K B` does not decrease when `A` and `B` grow. -/
theorem mul_degreeDiscrError_mono (hA : A ≤ A') (hB : B ≤ B') :
    A * degreeDiscrError K B ≤ A' * degreeDiscrError K B' := by
  simpa using mul_add_degreeDiscrError_mono le_rfl hA hB

end

/-- The loss in the geometry of numbers is at most `8` times the error term, for any exponent
`B > 0`. -/
theorem logDegreeRootDiscr_le_mul_degreeDiscrError {B : ℕ} (hB : 0 < B) :
    logDegreeRootDiscr K ≤ 8 * degreeDiscrError K B := by
  grw [logDegreeRootDiscr, degreeDiscrError, ← le_self_pow₀ (one_le_one_add_log_finrank K) hB.ne']
  linarith [log_rootDiscr_nonneg K]

/-- The error term of a field of degree `d` and discriminant `D` is at most
`d ^ B + log |D| / d`. -/
theorem degreeDiscrError_le (B : ℕ) :
    degreeDiscrError K B ≤ finrank ℚ K ^ B + log (rootDiscr K) := by
  grw [degreeDiscrError, one_add_log_finrank_le]

/-- The error term of a field of degree `d` and discriminant `D` is at most
`d ^ B (1 + log |D|)`. -/
theorem degreeDiscrError_le_finrank_pow_mul (B : ℕ) :
    degreeDiscrError K B ≤ finrank ℚ K ^ B * (1 + log |(discr K : ℝ)|) := by
  grw [degreeDiscrError_le, log_rootDiscr_le_log_abs_discr, mul_one_add,
    ← le_mul_of_one_le_left (log_abs_discr_nonneg K) (one_le_pow₀ (mod_cast finrank_pos))]

/-- For a field of degree `d` and discriminant `D`, `logDegreeRootDiscr K ≤ 8 d (1 + log |D|)`. -/
theorem logDegreeRootDiscr_le_mul :
    logDegreeRootDiscr K ≤ 8 * (finrank ℚ K * (1 + log |(discr K : ℝ)|)) := by
  grw [logDegreeRootDiscr_le_mul_degreeDiscrError K one_pos, degreeDiscrError_le_finrank_pow_mul,
    pow_one]

end NumberField
