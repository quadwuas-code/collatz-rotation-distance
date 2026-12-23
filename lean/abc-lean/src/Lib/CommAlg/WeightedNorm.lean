import Mathlib

/-!
# Weighted ℓ¹ seminorms of polynomials

This file measures a polynomial by a weighted sum of the sizes of its coefficients. Let `R` be a
seminormed ring, and give each variable `X i` a radius `r i ≥ 0`. The *majorant* of `∑ aₑ Xᵉ` is
`∑ ‖aₑ‖ rᵉ`, the bound that the triangle inequality gives for its values on the polydisc of radius
`r`. It is a ring seminorm, that is, subadditive and submultiplicative (`MvPolynomial.majorant`).
For `R = ℤ` and `r = 1` it is the length of a polynomial (`MvPolynomial.length`).
-/

open Finset NNReal

namespace MvPolynomial

variable (R : Type*) {ι : Type*} [SeminormedCommRing R] (r : ι → ℝ≥0)

/-- The majorant `∑ ‖aₑ‖ rᵉ` of a polynomial `∑ aₑ Xᵉ` at the radii `r`: the value at `r` of the
polynomial `∑ ‖aₑ‖ Xᵉ`. It is the `ℓ¹` seminorm with the weights `rᵉ = ∏ r i ^ e i`. -/
noncomputable def majorant : RingSeminorm (MvPolynomial ι R) :=
  -- `N P` has the norms of the coefficients of `P` as coefficients. Coefficientwise
  -- `N (P + Q) ≤ N P + N Q` and `N (P * Q) ≤ N P * N Q`; evaluate at `r`.
  let N (P : MvPolynomial ι R) : MvPolynomial ι ℝ := .ofCoeff (P.coeff.mapRange norm norm_zero)
  -- The value at `r ≥ 0` of a real polynomial is monotone in the coefficients.
  have mono {F G : MvPolynomial ι ℝ} (le : ∀ e, F.coeff e ≤ G.coeff e) :
      eval (fun i ↦ (r i : ℝ)) F ≤ eval (fun i ↦ (r i : ℝ)) G := by
    rw [← sub_nonneg, ← map_sub, eval_eq]
    exact sum_nonneg fun e _ ↦ mul_nonneg (by simpa using le e) (by positivity)
  { toFun P := eval (fun i ↦ (r i : ℝ)) (N P)
    map_zero' := by simp [N]
    neg' P := congrArg _ (by ext; simp [N])
    add_le' P Q := by
      rw [← map_add]
      exact mono fun e ↦ norm_add_le (P.coeff e) (Q.coeff e)
    mul_le' P Q := by
      classical
      rw [← map_mul]
      refine mono fun e ↦ ?_
      rw [coeff_mul]
      change ‖(P * Q).coeff e‖ ≤ ∑ x ∈ antidiagonal e, ‖P.coeff x.1‖ * ‖Q.coeff x.2‖
      grw [coeff_mul, norm_sum_le, norm_mul_le] }

theorem majorant_apply (P : MvPolynomial ι R) :
    majorant R r P = ∑ e ∈ P.support, ‖P.coeff e‖ * e.prod fun i (k : ℕ) ↦ (r i : ℝ) ^ k :=
  P.coeff.sum_mapRange_index (hf := norm_zero) (h := fun e t ↦ t * e.prod _) fun _ ↦ zero_mul _

theorem majorant_monomial (e : ι →₀ ℕ) (a : R) :
    majorant R r (monomial e a) = ‖a‖ * e.prod fun i (k : ℕ) ↦ (r i : ℝ) ^ k := by
  classical
  by_cases zero : a = 0 <;> simp [majorant_apply, support_monomial, zero]

variable (ι) in
/-- The length of a polynomial over `ℤ`: the sum of the absolute values of its coefficients. -/
noncomputable abbrev length : RingSeminorm (MvPolynomial ι ℤ) := majorant ℤ 1

theorem length_monomial (e : ι →₀ ℕ) (c : ℤ) : length ι (monomial e c) = |(c : ℝ)| := by
  simp [majorant_monomial, Int.norm_eq_abs]

theorem length_C (c : ℤ) : length ι (C c) = |(c : ℝ)| := length_monomial 0 c

/-- A factor `Q` multiplies a bound for the coefficients by at most its length. -/
theorem abs_coeff_mul_le {R : MvPolynomial ι ℤ} {N : ℝ} (le : ∀ e, |(R.coeff e : ℝ)| ≤ N) (Q e) :
    |((R * Q).coeff e : ℝ)| ≤ N * length ι Q := by
  -- A term of `Q` shifts the coefficients of `R` and scales them.
  classical
  have term (m) (c : ℤ) : |((R * monomial m c :).coeff e : ℝ)| ≤ N * |(c : ℝ)| := by
    rw [coeff_mul_monomial']
    split_ifs
    · grw [Int.cast_mul, abs_mul, le]
    · simpa using mul_nonneg ((abs_nonneg _).trans (le 0)) (abs_nonneg _)
  conv_lhs => rw [Q.as_sum, mul_sum, coeff_sum, Int.cast_sum]
  grw [abs_sum_le_sum_abs, term, ← mul_sum]
  simp [majorant_apply, Int.norm_eq_abs]

theorem abs_coeff_le_length (P : MvPolynomial ι ℤ) (e) : |(P.coeff e : ℝ)| ≤ length ι P := by
  classical
  simpa using abs_coeff_mul_le (R := 1) (N := 1)
    (by simp [coeff_one, apply_ite abs, ite_le_one]) P e

end MvPolynomial
