import Mathlib

/-!
# The size of an integer polynomial

The explicit bounds for varieties measure their equations by one natural number. An integer
polynomial has *size* `g` if its degree is at most `g` and the absolute values of its coefficients
sum to at most `2 ^ g`; "size `g`" always means "size at most `g`". In finitely many variables
there are finitely many polynomials of each size. Algebraic dependence and algebraicity with an
equation of bounded size are defined from this.

The Zilber–Pink theorems use `MvPolynomial.SizeAtMost`, which bounds the coefficients and not their
logarithms.
-/

open MvPolynomial

namespace Size

variable {R ι : Type*} [CommRing R]

/-- The integer polynomial `P` has size `g`: its total degree is at most `g`, and the absolute
values of its coefficients sum to at most `2 ^ g`. So one number bounds both the degree and the
logarithmic height. -/
def PolySizeLE (g : ℕ) (P : MvPolynomial ι ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

/-- The tuple `t` is a zero of a nonzero integer polynomial of size `g`. In characteristic zero:
the point `t` lies on a hypersurface over `ℚ` of bounded degree and height. An empty tuple has no
such relation in characteristic zero. Junk value: in characteristic `p > 0` every tuple has one
once `p ≤ 2 ^ g`, by the constant polynomial `p`. -/
def HasRelationOfSize (g : ℕ) (t : ι → R) : Prop :=
  ∃ H : MvPolynomial ι ℤ, H ≠ 0 ∧ PolySizeLE g H ∧ aeval t H = 0

/-- The tuple `(x, y)` is a zero of a nonzero integer polynomial of size `g`. For `y` algebraically
independent over `ℚ` this says that `x` is algebraic over `ℚ(y)`, by an equation of size `g`. If
`y` itself has a relation of size `g`, it holds for every `x`. -/
def IsAlgebraicOfSize (g : ℕ) (y : ι → R) (x : R) : Prop :=
  HasRelationOfSize g fun o : Option ι ↦ o.elim x y

end Size
