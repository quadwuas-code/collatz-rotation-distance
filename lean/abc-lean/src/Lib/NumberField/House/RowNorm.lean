import Lib.AsymptoticSpectrum.Tensor.Mass
import Lib.NumberField.House.Bounds

/-!
# Masses of rows of matrices of algebraic integers

This file treats two archimedean measures of a matrix `a` over the ring of integers of a number
field `K`, with the house, the largest absolute value of a conjugate, as norm. The mass `|aⱼ|` of
the row `j` is the sum of the houses of its entries (`Tensor.mass`); it bounds the `ℓ¹` norm of the
row at every complex embedding. The Hadamard size of `a` is `∑ log (|aⱼ| + 1)`
(`Matrix.hadamardSize`), the logarithm of a bound for the houses of the maximal minors of
`[a | 1]`; it is the `ℓ¹` form, weaker than the `ℓ²` form, of Hadamard's determinant inequality.

The mass of a row is additive when matrices are placed side by side (`mass_fromCols`), and the rows
of a product are bounded by the triangle inequality (`mass_mul_le`). These measures are the
archimedean terms of the inequalities in `New.Model.Gaussian.ProductFormula` (row masses) and
`New.Model.Adelic`.
-/

open NumberField Finset Tensor
open scoped House

noncomputable section

namespace Matrix

variable {K ι κ ρ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] [Fintype ρ]
  (a : Matrix ρ κ (𝓞 K))

/-- The Hadamard size `∑ log (|aⱼ| + 1)` of `a`: the logarithm of the product of the masses of the
rows of `[a | 1]`. By Hadamard's determinant inequality this product bounds the houses of the
maximal minors of `[a | 1]`. -/
def hadamardSize : ℝ := ∑ j, Real.log (mass (a j) + 1)

theorem hadamardSize_nonneg : 0 ≤ a.hadamardSize :=
  sum_nonneg fun _ _ => Real.log_nonneg (le_add_of_nonneg_left mass_nonneg)

@[simp] theorem hadamardSize_fromRows (b : Matrix ι κ (𝓞 K)) :
    (a.fromRows b).hadamardSize = a.hadamardSize + b.hadamardSize := by
  simp [hadamardSize, mass]

omit [Fintype ρ]

@[simp] theorem mass_zero (j) : mass ((0 : Matrix ρ κ (𝓞 K)) j) = 0 := by simp [mass]

@[simp] theorem mass_one [DecidableEq κ] (j) : mass ((1 : Matrix κ κ (𝓞 K)) j) = 1 := by
  simp [mass, Matrix.one_apply, apply_ite]

@[simp] theorem hadamardSize_one [DecidableEq κ] :
    (1 : Matrix κ κ (𝓞 K)).hadamardSize = Fintype.card κ * Real.log 2 := by
  simp [hadamardSize, one_add_one_eq_two]

@[simp] theorem mass_fromCols (b : Matrix ρ ι (𝓞 K)) (j) :
    mass (a.fromCols b j) = mass (a j) + mass (b j) := by
  simp [mass]

@[simp] theorem mass_natCast_smul (q : ℕ) (j) : mass (((q : 𝓞 K) • a) j) = q * mass (a j) := by
  simp [mass, house_nat_mul, Finset.mul_sum]

/-- If the row `k` of `w` has mass at most `c k` for each `k`, then the row `j` of `a w` has mass at
most `∑ k, house (a j k) * c k`. -/
theorem mass_mul_le {w : Matrix κ ι (𝓞 K)} {c : κ → ℝ} (le : ∀ k, mass (w k) ≤ c k) (j) :
    mass ((a * w) j) ≤ ∑ k, house (a j k : K) * c k :=
  calc _ ≤ ∑ i, ∑ k, ‖a j k‖ * ‖w k i‖ := sum_le_sum fun i _ => by
        grw [Matrix.mul_apply, norm_sum_le, norm_mul_le]
    _ = ∑ k, ‖a j k‖ * mass (w k) := by simpa only [mass, Finset.mul_sum] using sum_comm
    _ ≤ ∑ k, ‖a j k‖ * c k := by grw [le]

end Matrix
