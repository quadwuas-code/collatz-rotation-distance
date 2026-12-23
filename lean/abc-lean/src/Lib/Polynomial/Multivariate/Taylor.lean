import Lib.Polynomial.Multivariate.TotalDegree

/-!
# Taylor expansion and order of vanishing

This file expresses the order of vanishing of a polynomial at a point by its Taylor coefficients.
Let `P` be a polynomial in several variables over a commutative ring, and `x` a point. The Taylor
expansion of `P` at `x` is `P (X + x)` (`MvPolynomial.taylor`). We say that `P` *vanishes to order*
`t` at `x`, meaning order at least `t`, if it lies in `RingHom.ker (eval x) ^ t`, the `t`-th power
of the ideal of the point.

This happens if and only if the Taylor expansion has no terms of degree less than `t`
(`mem_ker_eval_pow_iff`), since translation is an automorphism that moves `x` to the origin. This is
used for holomorphic functions (`Lib.Automorphic.Holomorphic.VanishingIdeal`) and for polynomials
over number fields (`Lib.NumberField.Presentation.Separation`). If `P - y` vanishes to order `t`
for a constant `y`, then `P` *interpolates* `y` at `x` (`Interpolates`).

A polynomial is determined by its Taylor series (`algebraicIndependent_C_add_X`), which is used in
`Lib.BDivisor.Seshadri`.
-/

namespace MvPolynomial

variable {σ R S : Type*} [CommRing R] [CommRing S] {P : MvPolynomial σ R} {x : σ → R} {t : ℕ}

/-- The Taylor expansion at `x`: the substitution `P ↦ P (X + x)`, which moves `x` to the origin. -/
noncomputable def taylor (x : σ → R) : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  .ofAlgHom (aeval fun i ↦ X i + C (x i)) (aeval fun i ↦ X i - C (x i))
    (algHom_ext (by simp)) (algHom_ext (by simp))

@[simp] theorem taylor_X (i) : taylor x (X i) = X i + C (x i) := aeval_X ..

@[simp] theorem taylor_symm_X (i) : (taylor x).symm (X i) = X i - C (x i) := aeval_X ..

@[simp] theorem taylor_C (r) : taylor x (C r) = C r := (taylor x).commutes r

/-- The constant term of the Taylor expansion of `P` at `x` is the value `P (x)`. -/
theorem constantCoeff_taylor : constantCoeff (taylor x P) = eval x P := by
  induction P using induction_on <;> simp_all

/-- A polynomial vanishes to order `t` at `x` if and only if its Taylor expansion has no terms of
degree less than `t`. -/
theorem mem_ker_eval_pow_iff :
    P ∈ RingHom.ker (eval x) ^ t ↔ ∀ α, α.degree < t → (taylor x P).coeff α = 0 := by
  have eq : (idealOfVars σ R).comap (taylor x).toRingEquiv = RingHom.ker (eval x) := by
    ext P
    rw [Ideal.mem_comap, ← pow_one (idealOfVars ..), mem_pow_idealOfVars_iff']
    simp [Finsupp.degree_eq_zero_iff, ← constantCoeff_taylor, constantCoeff_eq]
  rw [← mem_pow_idealOfVars_iff', ← eq, ← Ideal.map_symm, ← Ideal.map_pow, Ideal.map_symm]
  rfl

/-- An injective change `f` of the coefficients keeps the order of vanishing: the image of `P`
vanishes to order `t` at `f x` if and only if `P` does so at `x`. -/
theorem map_mem_ker_eval_pow_iff {f : R →+* S} (hf : Function.Injective f) :
    map f P ∈ RingHom.ker (eval (f ∘ x)) ^ t ↔ P ∈ RingHom.ker (eval x) ^ t := by
  have commutes : taylor (f ∘ x) (map f P) = map f (taylor x P) := by
    induction P using induction_on <;> simp_all
  simp only [mem_ker_eval_pow_iff, commutes, coeff_map, map_eq_zero_iff f hf]

variable (t x P) in
/-- The polynomial `P` *interpolates* `y` at `x` to order `t`: `P - y` vanishes to order `t` at `x`,
that is, the Taylor coefficients of `P` at `x` of order below `t` are `y` and zeros. This is Hermite
interpolation of the constant `y` at one point. For `t = 2` the polynomial `2 T - q T²` interpolates
`1 / q` at `1 / q`. For `t = 0` the condition always holds. -/
def Interpolates (y : R) : Prop := P - C y ∈ RingHom.ker (eval x) ^ t

theorem Interpolates.mono {y s} (h : Interpolates P x t y) (le : s ≤ t) : Interpolates P x s y :=
  Ideal.pow_le_pow_right le h

/-- Substitute polynomials `φ i` that take the values `x i` at a point `z`. An interpolant at `x`
becomes one at `z`, of the same number and to the same order. -/
theorem Interpolates.comp {y} (h : Interpolates P x t y) {τ : Type*} {z : τ → R}
    {φ : σ → MvPolynomial τ R} (value_eq : ∀ i, eval z (φ i) = x i) :
    Interpolates (aeval φ P) z t y := by
  -- The substitution keeps values, so it maps the ideal of `x` and its powers to those of `z`.
  have comp_eq : (aeval z).comp (aeval φ) = aeval (R := R) x := algHom_ext (by simpa)
  have comap_eq : (RingHom.ker (eval z)).comap (aeval φ) = RingHom.ker (eval x) :=
    congr(RingHom.ker $comp_eq)
  rw [Interpolates, ← comap_eq] at h
  simpa [Interpolates] using Ideal.le_comap_pow _ t h

end MvPolynomial

namespace MvPowerSeries

variable {σ A : Type*} [CommRing A] (y : σ → A)

/-- Substituting the series `y i + X i` in a polynomial gives its Taylor expansion at `y`. -/
theorem aeval_C_add_X (P : MvPolynomial σ A) :
    P.aeval (fun i ↦ (C (y i) + X i : MvPowerSeries σ A)) = P.taylor y := by
  induction P using MvPolynomial.induction_on <;> simp_all [algebraMap_apply, add_comm]

/-- For every point `y`, the series `y i + X i` are algebraically independent over `A`. That is, a
polynomial is determined by its Taylor expansion at `y`. -/
theorem algebraicIndependent_C_add_X :
    AlgebraicIndependent A fun i ↦ (C (y i) + X i : MvPowerSeries σ A) :=
  fun P Q eq ↦ (MvPolynomial.taylor y).injective (by simpa [aeval_C_add_X] using eq)

end MvPowerSeries
