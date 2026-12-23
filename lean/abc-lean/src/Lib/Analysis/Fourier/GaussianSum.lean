import Lib.Analysis.SumBounds
import Lib.LinearAlgebra.Denominator.Projector
import Lib.LinearAlgebra.Spectrum.MinimalDegree
import Lib.LinearAlgebra.PositiveForm.Determinant

/-!
# Gaussian sums over a shifted lattice

This file bounds Gaussian series over `ℤ^ι` and evaluates the Gaussian integral over `ℝ^ι`, for a
finite set `ι`. For `Q` positive definite, series such as `∑ exp (-π uᵀ Q u)` over `u ∈ x + ℤ^ι` are
dominated, locally uniformly in the shift `x`, by a product of geometric series, whose sum has an
explicit bound (`Real.exists_summable_gaussian_translate_le`).

For a positive definite matrix `Q`, the Fourier transform of `exp (-π uᵀ Q u)` is `(det Q) ^ (-1/2)`
times `exp (-π uᵀ Q⁻¹ u)` (`Matrix.PosDef.integral_fourierChar_mul_gaussian`). These results are
used for Poisson's formula and for the convergence and the size of theta functions.
-/

open Matrix Real

variable {ι : Type*} [Fintype ι]

/-- The Gaussian `exp (-π uᵀ Q u)` of the quadratic form with the matrix `Q`. -/
noncomputable def Matrix.gaussian (Q : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ := rexp (-π * (u ⬝ᵥ Q *ᵥ u))

/-- **A majorant for Gaussian series.** For `s > 0`, the values of `exp (c ∑ |uᵢ|) exp (-π uᵀ Q u)`
at the points `u = x + n`, for `n ∈ ℤ^ι`, have a summable majorant that is uniform for `‖x‖ ≤ R` and
for the forms `Q` with `vᵀ Q v ≥ s |v|²`. Its sum is at most
`(exp ((c + s)² / (4 s) + s R) (1 + 2 / s)) ^ card ι`. -/
theorem Real.exists_summable_gaussian_translate_le {s : ℝ} (hs : 0 < s) (c R : ℝ) :
    ∃ b : (ι → ℤ) → ℝ, Summable b ∧
      ∑' n, b n ≤ (exp ((c + s) ^ 2 / (4 * s) + s * R) * (1 + 2 / s)) ^ Fintype.card ι ∧
      ∀ {Q : Matrix ι ι ℝ}, (∀ v, s * (v ⬝ᵥ v) ≤ v ⬝ᵥ Q *ᵥ v) →
        ∀ (n : ι → ℤ) (x : ι → ℝ), ‖x‖ ≤ R →
          exp (c * ∑ i, |x i + n i|) * Q.gaussian (fun i ↦ x i + n i) ≤ b n := by
  -- In each coordinate the exponent is at most `A - s |u|`, so a product of geometric series will
  -- do.
  set A := (c + s) ^ 2 / (4 * s)
  have parabola (u : ℝ) : c * |u| - π * s * u ^ 2 ≤ A - s * |u| := by
    grw [le_sub_iff_add_le, le_div_iff₀ (by positivity), ← sq_abs u, ← two_le_pi]
    linarith [sq_nonneg (2 * s * |u| - (c + s)), sq_nonneg (s * |u|)]
  obtain ⟨G, G_le, geometric⟩ :=
    exists_hasSum_pi_prod_le ι (fun _ ↦ by positivity) (sum_exp_neg_pow_natAbs_le hs)
  have product := geometric.mul_left (exp (A + s * R) ^ Fintype.card ι)
  refine ⟨_, product.summable, by grw [product.tsum_eq, G_le, mul_pow], fun long n x hx => ?_⟩
  -- Replace the form by `s ∑ uᵢ²`, and write both sides as products over the coordinates.
  grw [gaussian, neg_mul, ← long, ← exp_add, ← sub_eq_add_neg]
  simp only [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib, exp_sum, ← exp_nat_mul, ← exp_add, dotProduct]
  gcongr with i
  have triangle : ((n i).natAbs : ℝ) ≤ |x i + n i| + R := by
    grw [← hx, ← norm_le_pi_norm x i]
    simpa using abs_sub (x i + n i) (x i)
  linear_combination parabola (x i + n i) + s * triangle

open Complex MeasureTheory

variable [DecidableEq ι]

open scoped FourierTransform MatrixOrder in
/-- The **Gaussian integral**: for a positive definite matrix `Q`, the Fourier transform of the
Gaussian of `Q` is `(det Q) ^ (-1/2)` times the Gaussian of `Q⁻¹`. -/
theorem Matrix.PosDef.integral_fourierChar_mul_gaussian {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (y : ι → ℝ) :
    ∫ x, 𝐞 (-∑ i, y i * x i) * (Q.gaussian x : ℂ) = (√Q.det : ℂ)⁻¹ * Q⁻¹.gaussian y := by
  -- Write `y = Q u` and `Q = Pᵀ P`. In the coordinates `v = P x` the bilinear form of `Q` is the
  -- standard one: `x ⬝ Q x = ∑ vᵢ²` and `y ⬝ x = x ⬝ Q u = ∑ vᵢ (P u)ᵢ`.
  obtain ⟨u, rfl⟩ := mulVec_surjective_iff_isUnit.2 hQ.isUnit y
  have dual : Q⁻¹.gaussian (Q *ᵥ u) = Q.gaussian u := by
    simp [gaussian, hQ.det_pos.ne', dotProduct_comm]
  obtain ⟨P, rfl : Q = Pᵀ * P⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  have det_ne : P.det ≠ 0 := by simpa using hQ.det_pos
  have form (x z : ι → ℝ) : x ⬝ᵥ (Pᵀ * P) *ᵥ z = ∑ i, (P *ᵥ x) i * (P *ᵥ z) i := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct]
  let c (i) : ℂ := -2 * π * I * (P *ᵥ u) i
  let h (v : ι → ℝ) := cexp (-π * ∑ i, (v i : ℂ) ^ 2 + ∑ i, c i * v i)
  calc _ = ∫ x, h (P *ᵥ x) := by
        simp_rw [← dotProduct.eq_1, dotProduct_comm (_ *ᵥ u), gaussian, form]
        simp [fourierChar_apply, h, c, ← Complex.exp_add, Finset.mul_sum, sq, mul_comm,
          mul_left_comm, mul_assoc]
    _ = ∫ v, h v ∂volume.map (toLin' P) := (integral_map (by fun_prop) (by fun_prop)).symm
    _ = |P.det⁻¹| * cexp ((∑ i, c i ^ 2) / (4 * π)) := by
        rw [map_matrix_volume_pi_eq_smul_volume_pi det_ne, integral_smul_measure,
          GaussianFourier.integral_cexp_neg_mul_sum_add pi_pos]
        simp
    _ = _ := by
        rw [dual]
        simp [gaussian, form, Real.sqrt_sq_eq_abs, c, mul_pow, ← Finset.mul_sum, ← sq, det_ne]
        congr 1
        field

/-- The integral of the Gaussian of a positive definite matrix `Q` is `(det Q) ^ (-1/2)`. -/
theorem Matrix.PosDef.integral_gaussian {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    ∫ u, Q.gaussian u = (√Q.det)⁻¹ := by
  simpa [gaussian, ← ofReal_inj, ← integral_complex_ofReal] using
    hQ.integral_fourierChar_mul_gaussian 0

/-- The Gaussian of a positive definite matrix is integrable: its integral is not zero, and Mathlib
gives the integral zero to a function that is not integrable. -/
theorem Matrix.PosDef.integrable_gaussian {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    Integrable Q.gaussian :=
  .of_integral_ne_zero (hQ.integral_gaussian.trans_ne (by positivity [hQ.det_pos]))
