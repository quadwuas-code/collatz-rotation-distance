import Lib.LinearAlgebra.Nilpotent.MatrixExponential
import Lib.Growth.Scale

/-!
# Bounds for products of matrices in terms of their entries

This file bounds real dot products and quadratic forms, linear combinations over a normed field and
operator norms over a seminormed ring by a bound for the entries times a power of a dimension.
Vectors carry the sup norm.

A dot product of two real vectors with `n` entries at most `a` and `b` is at most `n a b`, all in
absolute value (`Matrix.abs_dotProduct_le_card_mul`), by the triangle inequality. A matrix with `n`
columns and entries of norm at most `C` has operator norm at most `n C`
(`Matrix.linfty_opNorm_le_card_mul`). These crude bounds are used for lattice point counts, for
Hodge norms and in `Lib.LinearAlgebra.PositiveForm.WeaklyReduced`.
-/

/-- A linear combination of `n` vectors of norm at most `C` has norm at most `n C` times the sup
norm of its coefficients. -/
theorem norm_sum_smul_le_card_mul {ι 𝕜 E : Type*} [Fintype ι] [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {v : ι → E} {C : ℝ} (hv : ∀ j, ‖v j‖ ≤ C)
    (t : ι → 𝕜) : ‖∑ j, t j • v j‖ ≤ Fintype.card ι * C * ‖t‖ :=
  calc ‖∑ j, t j • v j‖ ≤ ∑ _j : ι, C * ‖t‖ := norm_sum_le_of_le _ fun j _ => by
        grw [norm_smul, norm_le_pi_norm t j, hv j, mul_comm]
    _ = Fintype.card ι * C * ‖t‖ := by simp [mul_assoc]

namespace Matrix

variable {ι κ R : Type*} [SeminormedRing R] {a b C : ℝ}

variable [Fintype ι] [Fintype κ]

/-- The dot product of two real vectors with `n` entries of absolute value at most `a` and `b`
respectively has absolute value at most `n a b`. -/
theorem abs_dotProduct_le_card_mul {u v : ι → ℝ} (hu : ∀ i, |u i| ≤ a) (hv : ∀ i, |v i| ≤ b) :
    |u ⬝ᵥ v| ≤ Fintype.card ι * (a * b) := by
  simpa [dotProduct] using
    norm_sum_le_of_le (E := ℝ) Finset.univ fun k _ => norm_mul_le_of_le (hu k) (hv k)

/-- The sum of the squares of the `n` entries of a real vector is at most `n` times the square of
its sup norm. -/
theorem dotProduct_self_le_card_mul_norm_sq (v : ι → ℝ) : v ⬝ᵥ v ≤ Fintype.card ι * ‖v‖ ^ 2 :=
  sq ‖v‖ ▸ le_of_abs_le (abs_dotProduct_le_card_mul (norm_le_pi_norm v) (norm_le_pi_norm v))

open scoped Matrix.Norms.Operator in
/-- A matrix with `n` columns and entries of norm at most `C` has operator norm at most `n C` for
the sup norms. -/
theorem linfty_opNorm_le_card_mul {A : Matrix ι κ R} (hC : 0 ≤ C) (hA : ∀ i j, ‖A i j‖ ≤ C) :
    ‖A‖ ≤ Fintype.card κ * C := by
  lift C to NNReal using hC
  rw [linfty_opNorm_def]
  norm_cast
  exact Finset.sup_le fun i _ => by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => ‖A i j‖₊) C fun j _ => hA i j

open scoped Matrix.Norms.Operator in
/-- The identity matrix has operator norm at most `1` for the sup norm; the norm is `0` in dimension
zero. -/
theorem linfty_opNorm_one_le [NormOneClass R] [DecidableEq ι] : ‖(1 : Matrix ι ι R)‖ ≤ 1 := by
  grw [← diagonal_one, linfty_opNorm_diagonal, pi_norm_const_le, norm_one]

/-- Let a real `n × n` matrix and a vector have entries at most `C` and `a` in absolute value. Then
the value of the quadratic form at the vector is at most `(n a)² C`. -/
theorem dotProduct_mulVec_self_le {A : Matrix ι ι ℝ} {v : ι → ℝ} (hA : ∀ i j, |A i j| ≤ C)
    (hv : ∀ i, |v i| ≤ a) : v ⬝ᵥ A *ᵥ v ≤ (Fintype.card ι * a) ^ 2 * C := by
  have row_le (i) := abs_dotProduct_le_card_mul (hA i) hv
  exact (le_of_abs_le (abs_dotProduct_le_card_mul hv row_le)).trans_eq (by ring)

end Matrix

