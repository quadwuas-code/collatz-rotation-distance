import Mathlib

/-!
# Block diagonal matrices

This file computes the action of a block diagonal matrix on a vector. A real block diagonal
matrix with two blocks is positive definite if both blocks are (`PosDef.fromBlocks_zero`), and a
real block diagonal matrix is positive semidefinite if all blocks are.

Users include `Lib.Hermitian.Datum.Hom` and `Lib.Theta.Torus.Power`.
-/

namespace Matrix

variable {ι κ R : Type*} {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} [Fintype ι] [Fintype κ]

/-! ### Two blocks -/

/-- A real block diagonal matrix with two positive semidefinite blocks is positive semidefinite. -/
theorem PosSemidef.fromBlocks_zero (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (fromBlocks A 0 0 B).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (hA.isHermitian.fromBlocks (by simp) hB.isHermitian) fun v ↦ by
    simpa [fromBlocks_mulVec, dotProduct] using
      add_nonneg (hA.dotProduct_mulVec_nonneg (v ∘ .inl)) (hB.dotProduct_mulVec_nonneg (v ∘ .inr))

/-- A real block diagonal matrix with two positive definite blocks is positive definite. -/
theorem PosDef.fromBlocks_zero (hA : A.PosDef) (hB : B.PosDef) : (fromBlocks A 0 0 B).PosDef := by
  -- It is semidefinite and invertible.
  classical
  simp [(hA.posSemidef.fromBlocks_zero hB.posSemidef).posDef_iff_isUnit, isUnit_fromBlocks_zero₂₁,
    hA.isUnit, hB.isUnit]

variable [DecidableEq ι]

/-! ### Blocks of one size -/

/-- A block diagonal matrix acts on the `j`-th block of a vector by its `j`-th block `A j`. -/
theorem blockDiagonal_mulVec_apply [Semiring R] (A : ι → Matrix κ κ R) (x : κ × ι → R) (a : κ)
    (j : ι) : (blockDiagonal A *ᵥ x) (a, j) = (A j *ᵥ fun b ↦ x (b, j)) a := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

/-- A real block diagonal matrix with positive semidefinite blocks is positive semidefinite. -/
theorem PosSemidef.blockDiagonal {A : ι → Matrix κ κ ℝ} (hA : ∀ j, (A j).PosSemidef) :
    (blockDiagonal A).PosSemidef := by
  have symm : (Matrix.blockDiagonal A).IsHermitian := by
    simp only [IsHermitian, blockDiagonal_conjTranspose, (hA _).isHermitian.eq]
  refine .of_dotProduct_mulVec_nonneg symm fun x ↦ ?_
  simp only [dotProduct, Fintype.sum_prod_type_right, blockDiagonal_mulVec_apply]
  exact Finset.sum_nonneg fun j _ ↦ (hA j).dotProduct_mulVec_nonneg fun b ↦ x (b, j)

end Matrix
