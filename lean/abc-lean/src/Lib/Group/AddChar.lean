import Mathlib

/-!
# Additive characters and Laurent monomials

This file treats a Laurent monomial as a function of its exponents. An additive character (Mathlib's
`AddChar`) is a homomorphism from an additive monoid to a multiplicative one; it turns finite sums
into products (`AddChar.map_sum_eq_prod`). For finitely many nonzero elements `x i` of a field, the
map `e ↦ ∏ x i ^ e i` is such a character of the group of integer vectors `e`
(`AddChar.laurentMonomial`).

Its kernel is the group of multiplicative relations among the `x i`, which is studied in
`Lib.Height.MultiplicativeRelations`. Laurent monomials also serve as coordinates on affine toric
varieties (`Lib.Resolution.Toric`) and to prove inequalities between large real parameters by
comparing exponents (`Lib.Growth.Magnitudes`).
-/

namespace AddChar

/-- An additive character turns finite sums into products. -/
theorem map_sum_eq_prod {ι G M : Type*} [AddCommMonoid G] [CommMonoid M] (ψ : AddChar G M)
    (s : Finset ι) (g : ι → G) : ψ (∑ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) :=
  map_prod ψ.toMonoidHom (fun i => Multiplicative.ofAdd (g i)) s

/-- The Laurent monomial `∏ x i ^ e i` in nonzero elements `x i` of a field, as a character of the
group of exponent vectors `e`. -/
def laurentMonomial {ι K : Type*} [Fintype ι] [Field K] (x : ι → K) [∀ i, NeZero (x i)] :
    AddChar (ι → ℤ) K where
  toFun e := ∏ i, x i ^ e i
  map_zero_eq_one' := by simp
  map_add_eq_mul' e e' := by simp [zpow_add₀ (NeZero.ne (x _)), Finset.prod_mul_distrib]

end AddChar
