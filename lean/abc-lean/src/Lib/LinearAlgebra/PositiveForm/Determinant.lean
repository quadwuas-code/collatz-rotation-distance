import Lib.Analysis.SumBounds
import Lib.LinearAlgebra.BlockMatrix.Diagonal
import Mathlib
import Lib.LinearAlgebra.Aeval
import Lib.LinearAlgebra.Rank.Basic
import Lib.LinearAlgebra.PositiveForm.Basic

/-!
# Determinants of positive matrices

This file proves two inequalities for determinants of positive semidefinite `n × n` matrices `N`.

A bound for the eigenvalues of a real symmetric matrix is a bound for its form
(`IsHermitian.dotProduct_mulVec_le_of_spectrum_le`). Inequalities for the eigenvalues give
`|det N| ≤ exp (tr N - n)` for complex `N` (`PosSemidef.norm_det_le_exp_trace_sub_card`) and
`N ≤ cⁿ |det N|` for real `N` with `c N ≥ 1`, `c ≥ 1`
(`PosSemidef.dotProduct_mulVec_le_pow_mul_det`). The results are used for volumes of lattices, for
theta functions and on bounded symmetric domains.

Reference: Horn, Johnson, Matrix Analysis, 2nd ed., 2012, §4.2 and §7.8.
-/

open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A positive semidefinite complex `n × n` matrix satisfies `|det N| ≤ exp (tr N - n)`. This is
`x ≤ exp (x - 1)` for the eigenvalues. -/
theorem PosSemidef.norm_det_le_exp_trace_sub_card {N : Matrix n n ℂ} (hN : N.PosSemidef) :
    ‖N.det‖ ≤ Real.exp (N.trace.re - Fintype.card n) :=
  calc ‖N.det‖ = ∏ i, |hN.isHermitian.eigenvalues i| := by
        simp [hN.isHermitian.det_eq_prod_eigenvalues]
    _ ≤ ∏ i, Real.exp (hN.isHermitian.eigenvalues i - 1) := by
        gcongr with i
        linarith [abs_of_nonneg (hN.eigenvalues_nonneg i),
          Real.add_one_le_exp (hN.isHermitian.eigenvalues i - 1)]
    _ = _ := by simp [← Real.exp_sum, hN.isHermitian.trace_eq_sum_eigenvalues]

/-- If all eigenvalues of a real symmetric matrix `F` are at most `C`, then `F(v, v) ≤ C |v|²`, as
`C - F` is positive semidefinite. -/
theorem IsHermitian.dotProduct_mulVec_le_of_spectrum_le {F : Matrix n n ℝ} (hF : F.IsHermitian)
    {C : ℝ} (le : ∀ a ∈ spectrum ℝ F, a ≤ C) (v : n → ℝ) : v ⬝ᵥ F *ᵥ v ≤ C * (v ⬝ᵥ v) := by
  simpa [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec] using
    (le_iff.1 (le_algebraMap_of_spectrum_le le hF)).dotProduct_mulVec_nonneg v

/-- If the standard form is at most `c ≥ 1` times the real form `Q` in `n` variables, then `Q` is at
most `cⁿ |det Q|` times the standard form. -/
theorem PosSemidef.dotProduct_mulVec_le_pow_mul_det {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) {c : ℝ}
    (one_le : 1 ≤ c) (le : ∀ v, v ⬝ᵥ v ≤ c * (v ⬝ᵥ Q *ᵥ v)) (v : n → ℝ) :
    v ⬝ᵥ Q *ᵥ v ≤ c ^ Fintype.card n * |Q.det| * (v ⬝ᵥ v) := by
  -- The eigenvalues `c μ j` of `c Q` are at least one, so each is at most the product of all.
  set μ := hQ.1.eigenvalues
  have large (j) : 1 ≤ c * μ j := by
    have unit : ⇑(hQ.1.eigenvectorBasis j) ⬝ᵥ hQ.1.eigenvectorBasis j = 1 :=
      (EuclideanSpace.inner_eq_star_dotProduct ..).symm.trans (hQ.1.eigenvectorBasis.inner_eq_one j)
    simpa [hQ.1.mulVec_eigenvectorBasis, unit] using le (hQ.1.eigenvectorBasis j)
  refine hQ.1.dotProduct_mulVec_le_of_spectrum_le ?_ v
  rw [hQ.1.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  calc μ i ≤ c * μ i := le_mul_of_one_le_left (hQ.eigenvalues_nonneg i) one_le
    _ ≤ ∏ j, c * μ j := by
        simpa using Finset.prod_mono_set_of_one_le₀ large (Finset.subset_univ {i})
    _ = c ^ Fintype.card n * Q.det := by
        simp [hQ.1.det_eq_prod_eigenvalues, Finset.prod_mul_distrib, μ]
    _ ≤ _ := by grw [← le_abs_self Q.det]

end Matrix
