import Definitions.Curve.Basic
import Lib.Field.LinearDisjointness.RegularExtension
import Lib.Valuation.Basic
import Lib.Valuation.Discrete.Basic

/-!
# Function fields of one variable: definitions

This file defines the basic notions of the theory of algebraic curves in the language of function
fields. Let `K / k` be a field extension. It is a function field of one variable (`IsFunctionField`)
if `K` is finite and separable over `k(t)` for some transcendental `t`. A place (`Place`) is a
normalised discrete valuation of `K` that is trivial on `k`, written multiplicatively: it sends
`f ≠ 0` to `exp (-ord f)`, so `f` is regular at the place if and only if its valuation is at most
`1`.

The file defines divisors, their degrees and Riemann–Roch spaces (`Divisor.sections`), the divisors
of functions and of Kähler differentials (`div`, `divForm`), and the genus as the dimension of the
space of regular differentials (`genus`). The notions that involve differentials are the classical
ones when `k` is perfect. The field `k` is not assumed to be algebraically closed in `K`; that is
the separate hypothesis `IsIntegrallyClosedIn k K`, which the genus also needs to be the classical
one. The rest of the theory of curves is built on this file.

Reference: Dedekind, Weber, Theorie der algebraischen Functionen einer Veränderlichen, 1882;
Stichtenoth, Algebraic Function Fields and Codes, 1993 (2nd edition 2009).
-/

open IntermediateField Module WithZero
open scoped TensorProduct

noncomputable section

namespace Curve

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

/-- The element `t` is a separating element of `K / k`: it is transcendental over `k`, and `K` is a
finite separable extension of `k(t)`. -/
structure IsSeparating (t : K) : Prop where
  transcendental : Transcendental k t
  finite : FiniteDimensional k⟮t⟯ K
  separable : Algebra.IsSeparable k⟮t⟯ K

variable (K) in
/-- The extension `K / k` is a separably generated function field of one variable: it has a
separating element. -/
class IsFunctionField : Prop where
  exists_isSeparating : ∃ t : K, IsSeparating k t

/-! ### Places -/

variable (K) in
/-- A place of `K / k`, that is, a closed point of the curve: a discrete valuation of `K` with value
group `ℤ` that is trivial on `k`. It is written multiplicatively, with the value `exp (-1)` at a
uniformiser. -/
def Place := {v : Valuation K ℤᵐ⁰ //
  Function.Surjective v ∧ ∀ a : k, a ≠ 0 → v (algebraMap k K a) = 1}

namespace Place

variable {k} (P : Place k K)

/-- The order of vanishing of `f` at `P` (with `ord 0 = 0`). The rules for products, quotients and
powers are those of `Valuation.ord`. -/
abbrev ord (f : K) : ℤ := P.1.ord f

/-- The valuation ring of `P`: the functions regular at `P`. -/
def ring : ValuationSubring K := P.1.valuationSubring

instance : P.1.IsTrivialOn k where
  eq_one := P.2.2

theorem algebraMap_mem_ring (a : k) : algebraMap k K a ∈ P.ring :=
  Valuation.IsTrivialOn.valuation_algebraMap_le_one P.1 a

/-- Multiplication by a constant, possibly zero, does not increase the valuation. -/
theorem valuation_smul_le (a : k) (f : K) : P.1 (a • f) ≤ P.1 f := by
  rw [Algebra.smul_def, map_mul]
  exact mul_le_of_le_one_left' (P.algebraMap_mem_ring a)

instance : Algebra k P.ring := (ValuationSubring.IsOver.toSubalgebra P.algebraMap_mem_ring).algebra

instance : IsScalarTower k P.ring K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The residue field of `P`. -/
abbrev ResidueField : Type _ := IsLocalRing.ResidueField P.ring

/-- The degree of `P`: the degree of its residue field over `k`, and `0` if that is infinite. -/
def deg : ℕ := finrank k P.ResidueField

/-- A chosen uniformiser at `P`: a function with a simple zero there. -/
def uniformizer : K := (P.2.1 (exp (-1))).choose

/-- The value `f(P) ∈ k` of a function regular at a place of degree one: its residue class, which
is a constant. The two left inverses, which read a function in the valuation ring and a residue
class in `k`, extend the value in an arbitrary `k`-linear way to the other functions. -/
def value : K →ₗ[k] k :=
  (Algebra.linearMap k P.ResidueField).leftInverse ∘ₗ
    (IsScalarTower.toAlgHom k P.ring P.ResidueField).toLinearMap ∘ₗ
      (IsScalarTower.toAlgHom k P.ring K).toLinearMap.leftInverse

/-- The functions regular off `P`: the coordinate ring of the affine curve that is left when the
place `P` is removed. -/
def affineRing : Subalgebra k K where
  carrier := {f | ∀ Q ≠ P, Q.1 f ≤ 1}
  mul_mem' hf hg Q ne := Q.ring.mul_mem _ _ (hf Q ne) (hg Q ne)
  add_mem' hf hg Q ne := Q.1.map_add_le (hf Q ne) (hg Q ne)
  algebraMap_mem' a Q _ := Q.algebraMap_mem_ring a

end Place

/-! ### Divisors -/

variable (K) in
/-- The divisors of `K / k`: the finite formal sums of places with integer coefficients. -/
abbrev Divisor := Place k K →₀ ℤ

namespace Divisor

variable {k}

/-- The degree `∑ D(P) deg P` of a divisor. -/
def deg : Divisor k K →+ ℤ := Finsupp.weight fun P ↦ (P.deg : ℤ)

/-- The Riemann–Roch space `L(D)`: zero and the nonzero functions `f` with `div f + D ≥ 0`. -/
def sections (D : Divisor k K) : Submodule k K where
  carrier := {f | ∀ P : Place k K, P.1 f ≤ exp (D P)}
  add_mem' hf hg P := P.1.map_add_le (hf P) (hg P)
  zero_mem' P := by simp
  smul_mem' a f hf P := (P.valuation_smul_le a f).trans (hf P)

/-- The dimension `ℓ(D)` over `k` of the Riemann–Roch space of `D`, and `0` if that is infinite. -/
def ell (D : Divisor k K) : ℕ := finrank k D.sections

end Divisor

/-- The principal divisor `∑ ord_P(f) P` of a function; it is zero for `f = 0`, and if `f` has
infinitely many zeros or poles. -/
def div (f : K) : Divisor k K := ∑ᶠ P, .single P (P.ord f)

/-- The divisor of poles of a function: the negative part of its principal divisor, an effective
divisor. Like `div`, it is zero if `f` has infinitely many zeros or poles. -/
def poles (f : K) : Divisor k K := (div k f)⁻

/-! ### Differentials -/

/-- The Kähler differential `df` of a function `f`, relative to the constant field `k`. -/
abbrev diff (f : K) : Ω[K⁄k] := KaehlerDifferential.D k K f

/-- The ratio `ω / η` of two differentials: for `η ≠ 0`, the function `c` with `ω = c • η`. It
exists in a function field of one variable; in general the definition takes a linear left inverse of
`c ↦ c • η`. It is zero for `η = 0`. -/
def formRatio {k : Type*} [Field k] [Algebra k K] (ω η : Ω[K⁄k]) : K :=
  (LinearMap.toSpanSingleton K _ η).leftInverse ω

variable {k} in
/-- The vector field dual to a nonzero differential `η`: the derivation `f ↦ df / η`. It is zero
for `η = 0`. -/
def dualVectorField (η : Ω[K⁄k]) : Derivation k K K :=
  (LinearMap.toSpanSingleton K _ η).leftInverse.compDer (KaehlerDifferential.D k K)

/-- The derivation `d/dt`, which sends `f` to `df / dt`, for a separating element `t`. It is zero if
`dt = 0`. -/
def derivation (t : K) : Derivation k K K := dualVectorField (diff k t)

variable (K) in
/-- The differentials regular at every place: those that are, at each place, a sum of terms `c du`
with `c` and `u` regular there. -/
def regularForms : Submodule k Ω[K⁄k] := ⨅ P : Place k K, formsOn k (P.ring : Set K)

variable (K) in
/-- The genus: the dimension over `k` of the space of regular differentials, and `0` if that is
infinite. -/
def genus : ℕ := finrank k (regularForms k K)

variable {k} in
/-- The order of a differential `ω` at `P`: the order of `f`, where `ω = f du` for the chosen
uniformiser `u` at `P`. It is `0` for `ω = 0` and for `du = 0`. -/
def Place.ordForm (P : Place k K) (ω : Ω[K⁄k]) : ℤ := P.ord (formRatio ω (diff k P.uniformizer))

variable {k} in
/-- The divisor of a differential. For `dt ≠ 0`, the form `h (dt)ⁿ` is regular if and only if `h`
lies in the Riemann–Roch space of `n • divForm (diff k t)`. The divisor is zero for `ω = 0`, and if
the order is nonzero at infinitely many places. -/
def divForm (ω : Ω[K⁄k]) : Divisor k K := ∑ᶠ P, .single P (P.ordForm ω)

end Curve
