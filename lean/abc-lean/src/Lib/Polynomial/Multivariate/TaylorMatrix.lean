import Lib.LinearAlgebra.Determinant.Pivoting
import Lib.Polynomial.Multivariate.Taylor

/-!
# Taylor coefficients in several variables

This file writes the translation `T ↦ T + g` of polynomials as a matrix. The coefficients lie in a
commutative ring `A`, and the variables `T` are indexed by a finite type `ι`. The box of side `d` is
the set `ι → Fin d` of exponent vectors with all entries less than `d`. The entry of
`taylorMatrix g` at two exponents `e` and `e'` of the box is the coefficient of `T ^ e` in
`(T + g) ^ e'`; the matrix is triangular with ones on the diagonal, so its principal minors are one.

For a polynomial of total degree less than `d`, this matrix maps the vector of its coefficients to
the vector of its Taylor coefficients at `g` (`coeff_taylor_boxExponent`), by the binomial theorem
(`taylor_monomial_boxExponent`). It is used for jets of polynomials
(`New.WittVanishing.FractionHeight.Jets`) and for interpolation
(`New.Period.Translates.AuxiliaryForms.BorderedInterpolation`).
-/

open Finset Matrix

variable {A ι : Type*} [CommRing A] [Fintype ι] {d : ℕ}

/-- The matrix of the translation `T ↦ T + g` on polynomials of degree less than `d` in each
variable, in the basis of monomials: its entry at `(e, e')` is the coefficient of `T ^ e` in
`(T + g) ^ e'`. -/
def taylorMatrix (g : ι → A) : Matrix (ι → Fin d) (ι → Fin d) A :=
  fun e e' : ι → Fin d => ∏ i, (e' i : ℕ).choose (e i) * g i ^ (e' i - e i : ℕ)

variable (g : ι → A) {e e' : ι → Fin d}

@[simp] theorem taylorMatrix_self : taylorMatrix g e e = 1 := by simp [taylorMatrix]

/-- The Taylor matrix is triangular: its entry at `(e, e')` is zero unless `e i ≤ e' i` for all
`i`. -/
theorem le_of_taylorMatrix_ne_zero (ne : taylorMatrix g e e' ≠ 0) : e ≤ e' := fun i =>
  not_lt.1 fun lt => ne (prod_eq_zero (mem_univ i) (by simp [Nat.choose_eq_zero_of_lt lt]))

/-- The principal submatrices of the Taylor matrix have determinant one. -/
theorem det_submatrix_taylorMatrix {σ : Type*} [Fintype σ] [DecidableEq σ] (i : σ ↪ ι → Fin d) :
    ((taylorMatrix g).submatrix i i).det = 1 := by
  -- They are triangular for the product order, with ones on the diagonal.
  simpa using det_eq_prod_diag_of_triangular (t := (taylorMatrix g).submatrix i i)
    (OrderDual.toDual ∘ i) fun _ _ ne =>
      (le_of_taylorMatrix_ne_zero g ne).eq_or_lt.imp_left (i.injective ·)

namespace MvPolynomial

/-- An exponent vector of the box of side `d`, as the exponent of a monomial in the variables
`ι`. -/
noncomputable def boxExponent : (ι → Fin d) ↪ ι →₀ ℕ where
  toFun e := Finsupp.equivFunOnFinite.symm (Fin.val ∘ e)
  inj' _ _ eq := _root_.funext fun i => Fin.ext (by simpa using congr($eq i))

@[simp] theorem boxExponent_apply (i : ι) : boxExponent e i = e i := rfl

/-- **The binomial theorem** in several variables: the coefficients of `(X + g) ^ e'` form the
column `e'` of the Taylor matrix at `g`. -/
theorem taylor_monomial_boxExponent [DecidableEq ι] (e' : ι → Fin d) :
    taylor g (monomial (boxExponent e') 1) =
      ∑ e, taylorMatrix g e e' • monomial (boxExponent e) 1 := by
  -- The left side is the product of the `(X i + g i) ^ e' i`. Expand each factor and multiply out.
  have factor (i) (n : Fin d) : (X i + C (g i)) ^ n.1 =
      ∑ k : Fin d, (n.1.choose k * g i ^ (n - k : ℕ)) • X i ^ k.1 := by
    rw [add_pow, sum_subset (range_mono n.2) (by simp +contextual [Nat.choose_eq_zero_of_lt]),
      sum_range]
    simp [smul_eq_C_mul, mul_comm, mul_left_comm]
  simp [factor, prod_univ_sum, taylorMatrix, monomial_eq, smul_eq_C_mul, prod_mul_distrib]

/-- **Taylor's formula.** Let `P` have total degree less than `d`. The coefficients of `P(X + g)` at
the exponents of the box of side `d` are obtained from those of `P` by multiplying by the Taylor
matrix at `g`. -/
theorem coeff_taylor_boxExponent [DecidableEq ι] {P : MvPolynomial ι A} (hP : P.totalDegree < d)
    (e : ι → Fin d) :
    (taylor g P).coeff (boxExponent e) =
      (taylorMatrix g *ᵥ fun e' => P.coeff (boxExponent e')) e := by
  -- `P` is a combination of the monomials of the box. Expand each by the binomial theorem.
  have mem : P ∈ restrictSupport A (.range (boxExponent (d := d))) := fun μ mem =>
    have lt (i) : μ i < d := (μ.le_degree i).trans_lt ((le_totalDegree mem).trans_lt hP)
    ⟨fun i => ⟨μ i, lt i⟩, by ext; rfl⟩
  rw [restrictSupport_eq_span, ← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at mem
  obtain ⟨c, rfl⟩ := mem
  simp [taylor_monomial_boxExponent, mulVec, dotProduct, mul_comm]

end MvPolynomial
