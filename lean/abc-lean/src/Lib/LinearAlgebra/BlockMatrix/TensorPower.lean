import Lib.LinearAlgebra.Aeval
import Lib.LinearAlgebra.Determinant.MaximalMinors
import Lib.LinearAlgebra.Rank.Basic

/-!
# Tensor powers of matrices and Plücker coordinates

This file defines tensor products of matrices over a commutative ring and applies them to minors.
The tensor product `piKronecker V` of a family of matrices has as entries the products of entries
of the members; it is multiplicative (`piKronecker_mul`). The tensor power `tensorPower κ V` is the
case of a constant family. The Plücker vector `A.maximalMinor` of a matrix with `k` rows lists its
minors on all ordered `k`-tuples of columns. The tensor power of `g` takes it to the Plücker vector
of `A gᵀ` (`tensorPower_mulVec_maximalMinor`).

Users include `Lib.Combinatorics.FermionSplit`, `Lib.LinearAlgebra.PositiveForm.Comparable` and
`Lib.Pluricanonical.Moduli.ViehwegZuo`.
-/

open Function

namespace Matrix

variable {R : Type*} [CommRing R] {κ a b c : Type*} [Fintype κ]

/-- The tensor (Kronecker) product of a family of matrices indexed by `κ`. Its rows and columns are
indexed by tuples, and the entry at `(I, J)` is `∏ k, V k (I k) (J k)`. -/
def piKronecker (V : κ → Matrix a b R) : Matrix (κ → a) (κ → b) R :=
  of fun I J ↦ ∏ k, V k (I k) (J k)

variable (κ) in
/-- The tensor power of `V`: the tensor product of copies of `V` indexed by `κ`. -/
abbrev tensorPower (V : Matrix a b R) : Matrix (κ → a) (κ → b) R :=
  piKronecker fun _ ↦ V

variable [DecidableEq κ]

/-- Tensor products of matrices are multiplied factor by factor. -/
theorem piKronecker_mul [Fintype b] (V : κ → Matrix a b R) (W : κ → Matrix b c R) :
    (piKronecker fun k ↦ V k * W k) = piKronecker V * piKronecker W := by
  ext I J
  simp [piKronecker, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

omit [DecidableEq κ] in
/-- A tensor product of identity matrices is the identity matrix. -/
theorem piKronecker_one [DecidableEq a] : (piKronecker fun _ : κ ↦ (1 : Matrix a a R)) = 1 := by
  ext I J
  simp [piKronecker, Matrix.one_apply, Fintype.prod_boole, funext_iff]

/-- The tensor product with no factors is the identity matrix of size one. -/
theorem piKronecker_zero [DecidableEq a] (V : Fin 0 → Matrix a a R) : piKronecker V = 1 := rfl

variable [Fintype a]

open scoped Kronecker in
variable (a R) in
/-- Tensor powers are iterated Kronecker products, up to an orthogonal change of coordinates: there
is a matrix `A` with `A Aᵀ = 1` and trivial kernel such that the `(r + 1)`-th tensor power of every
`g` is `Aᵀ (g ⊗ h) A`, where `h` is its `r`-th tensor power. -/
theorem exists_tensorPower_succ_eq_conj_kronecker [DecidableEq a] (r : ℕ) :
    ∃ A : Matrix (a × (Fin r → a)) (Fin (r + 1) → a) R, A * Aᵀ = 1 ∧ Injective A.mulVec ∧
      ∀ g : Matrix a a R, g.tensorPower (Fin (r + 1)) = Aᵀ * (g ⊗ₖ g.tensorPower (Fin r)) * A := by
  -- `A` is the permutation matrix of the bijection `e` that splits a tuple into head and tail.
  let e := (Fin.consEquiv fun _ : Fin (r + 1) ↦ a).symm
  refine ⟨submatrix 1 (Equiv.refl _) e, by simp, ?_, fun g ↦ ?_⟩
  · simpa [Injective, submatrix_mulVec_equiv] using e.symm.surjective.injective_comp_right
  · have reindex : g.tensorPower (Fin (r + 1)) = (g ⊗ₖ g.tensorPower (Fin r)).submatrix e e :=
      ext fun _ _ ↦ Fin.prod_univ_succ _
    rw [reindex, mul_submatrix_one, transpose_submatrix, transpose_one, one_submatrix_mul]
    rfl

/-- The tensor power of `g` sends the Plücker vector of `A` to that of `A gᵀ`, the matrix obtained
by applying `g` to each row of `A`. -/
theorem tensorPower_mulVec_maximalMinor (g : Matrix b a R) (A : Matrix κ a R) :
    g.tensorPower κ *ᵥ A.maximalMinor = (A * gᵀ).maximalMinor :=
  funext fun I ↦ (det_mul_eq_sum A (gᵀ.submatrix id I)).symm

end Matrix
