import Lib.LinearAlgebra.Spectrum.Semisimple
import Lib.LinearAlgebra.Nilpotent.MatrixExponential
import Lib.LinearAlgebra.PositiveForm.IntegralVectors
import Lib.LinearAlgebra.Spectrum.Diagonalizable
import Lib.LinearAlgebra.PositiveForm.Basic

/-!
# Self-adjoint real matrices

This file relates the quadratic form of a real square matrix `T` to its eigenvalues. Let `T` be
self-adjoint for a positive definite form `Q`. Then `T` is diagonalisable, and
`Q(v, T v) ≤ C · Q(v, v)` for all `v` if all eigenvalues of `T` are at most `C`
(`PosDef.form_le_of_spectrum_le`). The reason: if `Q = Rᵀ R`, then `R T R⁻¹` is symmetric
(`PosDef.exists_isHermitian_conj`), so the spectral theorem applies.

The results are used for hermitian symmetric spaces (`Lib.Hermitian.SymmetricSpace.Cartan`) and
Hodge structures.
-/

open scoped MatrixOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q T : Matrix ι ι ℝ} {v : ι → ℝ}

omit [DecidableEq ι] in
theorem PosDef.eq_zero_of_dotProduct_mulVec_self_eq_zero (hQ : Q.PosDef) (zero : v ⬝ᵥ Q *ᵥ v = 0) :
    v = 0 := by
  by_contra ne
  exact (hQ.dotProduct_mulVec_pos ne).ne' zero

namespace PosDef

variable (hQ : Q.PosDef) (selfAdjoint : Tᵀ * Q = Q * T)
include hQ selfAdjoint

/-- Write the positive definite form `Q` as `Rᵀ R`. In the coordinates `w = R v` the form `Q` is the
standard one, and a matrix `T` that is self-adjoint for `Q` becomes the symmetric matrix
`R T R⁻¹`. -/
theorem exists_isHermitian_conj :
    ∃ R : GL ι ℝ, Q = R.1ᵀ * R.1 ∧ (R.1 * T * R⁻¹.1).IsHermitian := by
  obtain ⟨_, ⟨R, rfl⟩, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hQ.isStrictlyPositive
  refine ⟨R, rfl, ?_⟩
  -- Multiply `Tᵀ Rᵀ R = Rᵀ R T` by `(R⁻¹)ᵀ` on the left and by `R⁻¹` on the right.
  simpa [IsSymm, star_eq_conjTranspose, mul_assoc, transpose_nonsing_inv] using
    congr(R⁻¹.1ᵀ * $selfAdjoint * R⁻¹.1)

/-- **Spectral theorem, the diagonalisability part.** A real matrix that is self-adjoint for a
positive definite form is diagonalisable over `ℝ`. -/
theorem isDiagonalizable : T.IsDiagonalizable := by
  -- If `R T R⁻¹ = U diag(μ) U⁻¹`, then `T = (R⁻¹ U) diag(μ) (R⁻¹ U)⁻¹`.
  obtain ⟨R, -, hF⟩ := hQ.exists_isHermitian_conj selfAdjoint
  convert isDiagonalizable_conjDiagonal (R⁻¹ * Unitary.toUnits hF.eigenvectorUnitary) hF.eigenvalues
  simpa [conjDiagonal_apply, mul_assoc, Function.comp_def, -coe_units_inv] using
    congr(R⁻¹.1 * $hF.spectral_theorem * R.1)

/-- Let `T` be self-adjoint for the positive definite form `Q`. If all eigenvalues of `T` are at
most `C`, then `Q(v, T v) ≤ C Q(v, v)`. -/
theorem form_le_of_spectrum_le {C : ℝ} (le : ∀ a ∈ spectrum ℝ T, a ≤ C) (v : ι → ℝ) :
    v ⬝ᵥ (Q * T) *ᵥ v ≤ C * (v ⬝ᵥ Q *ᵥ v) := by
  -- At the vector `R v` this is the same statement for the symmetric matrix `R T R⁻¹`.
  obtain ⟨R, rfl, hF⟩ := hQ.exists_isHermitian_conj selfAdjoint
  simpa [dotProduct_mulVec, vecMul_mulVec, mul_assoc, -coe_units_inv] using
    hF.dotProduct_mulVec_le_of_spectrum_le (by rwa [spectrum.units_conjugate]) (R.1 *ᵥ v)

end PosDef

end Matrix
