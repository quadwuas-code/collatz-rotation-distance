import Mathlib

/-!
# The norm and the mean logarithm of the conjugates

This file studies the norm in a number field `F` of degree `d`. Its absolute value is the product of
the `|σ x|` over the `d` complex embeddings `σ` (`abs_norm_eq_prod_embeddings`), so a nonzero
algebraic integer with small conjugates divides a small positive integer
(`exists_dvd_natCast_le_pow`). For `x ≠ 0`, the normalised log norm
`normalizedLogAbsNorm x = log |N x| / d` is the mean of the `log |σ x|`
(`normalizedLogAbsNorm_eq_expect`). It turns products of nonzero elements into sums
(`normalizedLogAbsNorm_mul`), is nonnegative on algebraic integers (`normalizedLogAbsNorm_nonneg`),
and lies between `log q` and `log q'` if all `|σ x|` lie between `q > 0` and `q' ≥ 1`
(`log_le_normalizedLogAbsNorm`, `normalizedLogAbsNorm_le_log_of_house_le`). It is the degree of the
divisor of `x` at the finite primes, divided by `d` (`Lib.NumberField.Order`), and bounds the primes
that divide a nonzero algebraic integer by the size of its conjugates.
-/

open Module Real
open scoped BigOperators

namespace NumberField

variable {F : Type*} [Field F] [NumberField F]

/-- The *normalised log norm* `log |N x| / [F : ℚ]`, where `N` is the norm to `ℚ`. For `x ≠ 0` it is
the mean of `log |σ x|` over the complex embeddings `σ`; for `x = 0` it is `0`. -/
noncomputable def normalizedLogAbsNorm (x : F) : ℝ := log |(Algebra.norm ℚ x : ℝ)| / finrank ℚ F

theorem normalizedLogAbsNorm_nonneg (a : 𝓞 F) : 0 ≤ normalizedLogAbsNorm (a : F) := by
  rw [normalizedLogAbsNorm, ← Algebra.coe_norm_int, Rat.cast_intCast, log_abs]
  positivity [log_intCast_nonneg (Algebra.norm ℤ a)]

@[simp]
theorem normalizedLogAbsNorm_natCast (n : ℕ) : normalizedLogAbsNorm (n : F) = log n := by
  simp [normalizedLogAbsNorm, Algebra.norm_natCast, finrank_pos.ne']

@[simp]
theorem normalizedLogAbsNorm_one : normalizedLogAbsNorm (1 : F) = 0 := by
  simp [normalizedLogAbsNorm]

theorem normalizedLogAbsNorm_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    normalizedLogAbsNorm (x * y) = normalizedLogAbsNorm x + normalizedLogAbsNorm y := by
  simp [normalizedLogAbsNorm, log_mul, hx, hy, add_div]

/-! ### The norm as the product of the conjugates -/

/-- The absolute value of the norm is the product of those of the conjugates. -/
theorem abs_norm_eq_prod_embeddings (x : F) :
    |(Algebra.norm ℚ x : ℝ)| = ∏ σ : F →+* ℂ, ‖σ x‖ := by
  rw [← Complex.norm_ratCast, ← norm_prod, ← eq_ratCast (algebraMap ℚ ℂ),
    Algebra.norm_eq_prod_embeddings ℚ ℂ x]
  exact congrArg _ (Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) _ _ fun _ ↦ rfl).symm

/-- A nonzero algebraic integer of house at most `R` (a bound for the absolute values of its
conjugates) divides a positive integer that is at most `R ^ [F : ℚ]`, namely its absolute norm. -/
theorem exists_dvd_natCast_le_pow {z : 𝓞 F} (ne : z ≠ 0) {R : ℝ} (le : house (z : F) ≤ R) :
    ∃ N : ℕ, 0 < N ∧ z ∣ N ∧ N ≤ R ^ finrank ℚ F := by
  refine ⟨(Ideal.span {z}).absNorm, by simpa [pos_iff_ne_zero],
    Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _), ?_⟩
  calc _ = |(Algebra.norm ℚ (z : F) : ℝ)| := by simp [← Algebra.coe_norm_int]
    _ ≤ _ := by
      grw [abs_norm_eq_prod_embeddings, norm_embedding_le_house, Finset.prod_const,
        Finset.card_univ, Embeddings.card, le]
      exact house_nonneg _

/-- The sum of `log |σ x|` over the complex embeddings `σ` is `log |N x|`. -/
theorem sum_log_norm_embedding (x : F) :
    ∑ σ : F →+* ℂ, log ‖σ x‖ = log (Algebra.norm ℚ x) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  rw [← log_prod (by simp [hx]), ← abs_norm_eq_prod_embeddings, log_abs]

/-- The normalised log norm of `x` is the mean of `log |σ x|` over the complex embeddings `σ`;
for `x = 0` both sides are `0`, as `log 0 = 0`. -/
theorem normalizedLogAbsNorm_eq_expect (x : F) :
    normalizedLogAbsNorm x = 𝔼 σ : F →+* ℂ, log ‖σ x‖ := by
  rw [normalizedLogAbsNorm, log_abs, ← sum_log_norm_embedding, Fintype.expect_eq_sum_div_card,
    Embeddings.card]

/-- If all conjugates of `x` have absolute value at least `q > 0`, then
`normalizedLogAbsNorm x ≥ log q`. -/
theorem log_le_normalizedLogAbsNorm {x : F} {q : ℝ} (hq : 0 < q) (h : ∀ σ : F →+* ℂ, q ≤ ‖σ x‖) :
    log q ≤ normalizedLogAbsNorm x := by
  rw [normalizedLogAbsNorm_eq_expect]
  exact Finset.le_expect Finset.univ_nonempty fun σ _ => log_le_log hq (h σ)

/-- If all conjugates of `x` have absolute value at most `q`, where `q ≥ 1`, then
`normalizedLogAbsNorm x ≤ log q`. -/
theorem normalizedLogAbsNorm_le_log_of_house_le {x : F} {q : ℝ} (hq : 1 ≤ q) (h : house x ≤ q) :
    normalizedLogAbsNorm x ≤ log q := by
  rw [normalizedLogAbsNorm_eq_expect]
  refine Finset.expect_le Finset.univ_nonempty fun σ _ => ?_
  obtain rfl | hx := eq_or_ne x 0
  · simpa using log_nonneg hq
  · exact log_le_log (by simpa) ((norm_embedding_le_house x σ).trans h)

end NumberField
