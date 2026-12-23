import Lib.ClassField.RayClass
import Lib.LFunction.Hecke.Gaussian

/-!
# The Arakelov class group

This file defines the group on which the theta series of a number field `K` live. An Arakelov
divisor is a pair `(a, u)` of a divisor `a` (a fractional ideal, written additively) and a real
number `u w` for each infinite place `w`. It stands for a lattice in Minkowski space: the sections
of `a`, that is, the inverse of its fractional ideal, dilated by `exp (-u w)` at each `w`. Adding
the principal Arakelov divisor of an element of `Kˣ` replaces the lattice by an isometric one, and
the quotient by these divisors is the Arakelov class group.

The degree of an Arakelov divisor depends only on its class (`degree`), and the lattice of `D` has
covolume `√|discr K| exp (-degree D)` (`logCovolume`). The dual of the lattice `D` is
`canonical K - D`, where `canonical K` is the class of the different, and it has the inverse
covolume (`logCovolume_canonical_sub`). These notions are used in `Lib.LFunction.Hecke.Theta`.

Reference: van der Geer, Schoof, Effectivity of Arakelov divisors and the theta divisor of a number
field, 2000, §§2-3.
-/

open MeasureTheory Module NumberField.Divisor NumberField.InfinitePlace

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-! ### Arakelov divisors -/

variable (K) in
/-- An Arakelov divisor of `K`: a divisor `a` at the finite primes and a real number `u w` at each
infinite place `w`. It stands for the lattice in Minkowski space obtained from the inverse of the
fractional ideal of `a` by dilating by `exp (-u w)` at each `w`. -/
abbrev ArakelovDivisor := Divisor K × (InfinitePlace K → ℝ)

instance : MeasurableSpace (Divisor K) := ⊤

instance : MeasurableAdd (ArakelovDivisor K) where
  measurable_const_add D := (measurable_const_add D.1).prodMap (measurable_const_add D.2)
  measurable_add_const D := (measurable_add_const D.1).prodMap (measurable_add_const D.2)

instance : MeasurableNeg (ArakelovDivisor K) := ⟨measurable_neg.prodMap measurable_neg⟩

variable (K) in
/-- A Haar measure on the Arakelov divisors: the counting measure on the finite parts times
`2 ^ [K : ℚ]` times Lebesgue measure on the infinite parts. The power of `2` cancels the one in the
Mellin transform of the Gaussian (`integral_minkowskiGaussian_mul_exp`). -/
noncomputable abbrev ArakelovDivisor.haar : Measure (ArakelovDivisor K) :=
  .prod .count ((2 ^ finrank ℚ K : NNReal) • volume)

instance : (ArakelovDivisor.haar K).IsNegInvariant := ⟨((Measure.measurePreserving_neg _).prod
  ((Measure.measurePreserving_neg _).smul_measure _)).map_eq⟩

variable (K) in
/-- The principal Arakelov divisor of `x ∈ Kˣ`: the divisor of `x`, together with `-log |x|_w` at
each infinite place `w`. Its lattice is `x⁻¹ 𝓞 K` dilated by `|x|_w` at each `w`, which is isometric
to `𝓞 K`. -/
noncomputable def ArakelovDivisor.principal : Additive Kˣ →+ ArakelovDivisor K :=
  (Divisor.principal K).prod <|
    -.mk' (fun x w => Real.log (w x.toMul)) fun _ _ => funext fun _ => by simp [Real.log_mul]

/-! ### Classes -/

variable (K) in
/-- The Arakelov class group: Arakelov divisors modulo principal ones. The divisors of one class
have isometric lattices. -/
abbrev ArakelovClassGroup := ArakelovDivisor K ⧸ (ArakelovDivisor.principal K).range

namespace ArakelovClassGroup

variable (D : ArakelovClassGroup K)

/-- The degree of an Arakelov divisor `(a, u)`: the degree of `a` plus the sum of the `u w`, where
the complex places count twice. By the product formula it depends only on the class. -/
noncomputable def degree : ArakelovClassGroup K →+ ℝ :=
  let dilation : (InfinitePlace K → ℝ) →+ ℝ :=
    .mk' (fun u => ∑ w, w.mult * u w) (by simp [mul_add, Finset.sum_add_distrib])
  QuotientAddGroup.lift _ (Divisor.degree.coprod dilation) <| by
    rintro _ ⟨x, rfl⟩
    simp [ArakelovDivisor.principal, degree_principal, dilation, ← prod_eq_abs_norm, Real.log_prod,
      -Rat.cast_abs]

theorem degree_mk (E : ArakelovDivisor K) :
    degree (K := K) E = E.1.degree + ∑ w, w.mult * E.2 w := rfl

/-- For any finite part `a`, a suitable dilation gives any prescribed degree `t`. -/
theorem exists_degree_mk_eq (a : Divisor K) (t : ℝ) :
    ∃ E : ArakelovDivisor K, E.1 = a ∧ degree (K := K) E = t :=
  ⟨(a, fun _ => (t - a.degree) / finrank ℚ K), rfl, by simp [degree_mk, ← Finset.sum_mul,
    ← Nat.cast_sum, sum_mult_eq, mul_div_cancel₀, finrank_pos.ne']⟩

/-- The logarithm of the covolume of the lattice of a class, for the metric in which the ring of
integers has covolume `√|discr K|`. -/
noncomputable def logCovolume : ℝ := Real.log √|(discr K : ℝ)| - degree D

@[fun_prop]
theorem measurable_logCovolume : Measurable (logCovolume (K := K)) := by
  refine .const_sub (measurable_from_quotient.2 ?_) _
  change Measurable fun E : ArakelovDivisor K => E.1.degree + ∑ w, w.mult * E.2 w
  fun_prop

variable (K) in
/-- The canonical class: the class of the different, with no dilation. Its lattice is the inverse
different, the dual of `𝓞 K` for the trace form, and the dual of the lattice of `D` is that of
`canonical K - D`. -/
noncomputable def canonical : ArakelovClassGroup K :=
  QuotientAddGroup.mk (ofIdeal (differentIdeal ℤ (𝓞 K)), 0)

/-- The lattice of a class `D` and its dual, the lattice of `canonical K - D`, have inverse
covolumes. -/
@[simp] theorem logCovolume_canonical_sub : (canonical K - D).logCovolume = -D.logCovolume := by
  -- The norm of the different is the absolute value of the discriminant.
  have degree_eq : degree (canonical K) = Real.log |(discr K : ℝ)| := by
    simp [canonical, degree_mk, degree_ofIdeal, FractionalIdeal.coeIdeal_absNorm,
      absNorm_differentIdeal K]
  rw [logCovolume, logCovolume, map_sub, degree_eq, Real.log_sqrt (abs_nonneg _)]
  ring

end ArakelovClassGroup

end NumberField
