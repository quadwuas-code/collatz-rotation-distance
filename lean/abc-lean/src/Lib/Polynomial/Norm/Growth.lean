import Lib.Analysis.Fourier.Torus
import Lib.Complex.Holomorphic.Cauchy
import Lib.Polynomial.Homogeneous.Homogenize
import Lib.Polynomial.Norm.RootBound

/-!
# Growth and coefficients of complex polynomials

This file compares the values of a complex polynomial `P` in finitely many variables with its degree
and its coefficients. The norm on `ℂⁿ` is the sup norm.

If `P` has total degree `d`, then `|P(ξ)| ≤ C (1 + ‖ξ‖) ^ d`
(`isBigO_eval`), as this holds for monomials. The terms of `P` are
at most the maximum of `|P|` on a torus where all coordinates have the same absolute value
(`norm_coeff_mul_pow_le`, Cauchy's inequalities), because they are the terms of a Fourier series.
These bounds are used for functions of polynomial growth, as in `Lib.Complex.Multivalued.Liouville`.
-/

namespace MvPolynomial

variable {σ : Type*} [Fintype σ]

/-! ### The degree bounds the growth -/

/-- A polynomial of total degree at most `d` is `O((1 + ‖ξ‖) ^ d)`, for any family of points `ξ`. -/
theorem isBigO_eval {P : MvPolynomial σ ℂ} {d : ℕ} (degree : P.totalDegree ≤ d) {α : Type*}
    (ξ : α → σ → ℂ) : (fun x ↦ eval (ξ x) P) =O[⊤] fun x ↦ (1 + ‖ξ x‖) ^ d := by
  simp only [eval_eq']
  refine .fun_sum fun m mem ↦ .const_mul_left (.of_norm_le fun x ↦ ?_) _
  calc _ = ∏ i, ‖ξ x i‖ ^ m i := by simp
    _ ≤ ∏ i, (1 + ‖ξ x‖) ^ m i := by grw [norm_le_pi_norm, ← zero_le_one, zero_add]
    _ ≤ _ := by
      rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
      exact pow_le_pow_right₀ (by simp) ((le_totalDegree mem).trans degree)

/-! ### The values bound the coefficients -/

open scoped FourierTransform in
/-- **Cauchy's inequalities.** If `|P| ≤ B` on the torus where all coordinates have absolute value
`ρ`, then the coefficient `c` of a monomial of degree `m` satisfies `|c| ρ ^ m ≤ B`. -/
theorem norm_coeff_mul_pow_le {P : MvPolynomial σ ℂ} {ρ B : ℝ} (nonneg : 0 ≤ ρ)
    (eval_le : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = ρ) → ‖eval z P‖ ≤ B) (ν : σ →₀ ℕ) :
    ‖P.coeff ν‖ * ρ ^ ν.degree ≤ B := by
  -- On the torus `P` is a Fourier series with the coefficients `c ρ ^ m`.
  have series (t : σ → ℝ) :
      HasSum (fun m : σ →₀ ℕ ↦ P.coeff m * ρ ^ m.degree * 𝐞 (∑ j, (m j : ℤ) * t j))
        (eval (fun j ↦ (ρ * 𝐞 (t j) : ℂ)) P) := by
    have monomial (m : σ →₀ ℕ) : ∏ j, (𝐞 (t j) : ℂ) ^ m j = 𝐞 (∑ j, (m j : ℤ) * t j) := by
      simp [Real.fourierChar_apply, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum,
        ← Complex.exp_nat_mul, mul_assoc, mul_left_comm]
    simp only [eval_eq', mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, monomial,
      Finsupp.degree_eq_sum, mul_assoc]
    exact hasSum_sum_of_ne_finset_zero (by simp +contextual)
  have injective : Function.Injective fun (m : σ →₀ ℕ) j ↦ (m j : ℤ) :=
    Nat.cast_injective.comp_left.comp DFunLike.coe_injective
  simpa [abs_of_nonneg nonneg] using
    TorusFourier.norm_le_of_hasSum injective (fun t ↦ ⟨_, series t, eval_le _ (by simp [nonneg])⟩) ν

end MvPolynomial
