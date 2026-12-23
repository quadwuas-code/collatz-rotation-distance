import Definitions.Variety.RationalFunction

/-!
# Smooth proper curves over a field

A curve over a field `F` is a smooth, proper, geometrically integral scheme of dimension one over
`F` (`SmoothCurve`). This file defines its function field, its regular differentials and genus,
its rational points, extension of the ground field, and good reduction at a valuation ring.
Local rings of an integral scheme are viewed as subrings of its function field, so that regular
functions and regular differentials are special rational ones.

`SmoothCurve` is a structure of its own rather than a `SmoothProperVariety` of dimension one: it
asks more, that the curve be geometrically integral, so that the genus and base change behave as
usual.
-/

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain

noncomputable section

/-- The span over `k` of the differentials `c du` with `c` and `u` in `A`. For the local ring `A`
of a smooth point of a variety with function field `K`, these are the rational differentials that
are regular at the point. -/
def Curve.formsOn (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K] (A : Set K) :
    Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

/-- A smooth, proper, geometrically integral curve over the field `F`. -/
structure SmoothCurve (F : Type) [Field F] : Type 1 where
  /-- The underlying scheme. -/
  X : Scheme.{0}
  /-- The structure morphism. -/
  hom : X ⟶ Spec (.of F)
  /-- The curve is smooth of dimension one over `F`. -/
  [smooth : SmoothOfRelativeDimension 1 hom]
  /-- The curve is proper over `F`. -/
  [proper : IsProper hom]
  /-- The curve stays integral after every extension of the ground field. -/
  [integral : GeometricallyIntegral hom]

namespace SmoothCurve

attribute [instance] smooth proper integral

variable {F : Type} [Field F] (C : SmoothCurve F)

/-- A geometrically integral scheme over a field is integral. -/
instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom

/-- The function field `F(C)`. -/
abbrev field : Type := C.X.functionField

/-- The function field contains `F` as the constant functions. -/
instance : Algebra F C.field := (Scheme.constants C.hom).toAlgebra

/-- The space `H⁰(C, Ω¹)` of the rational differentials that are regular at every point. -/
def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, Curve.formsOn F (Scheme.localRing x)

/-- The genus: the dimension over `F` of the space of regular differentials. This space is
finite-dimensional as `C` is proper, so the default value `0` of `finrank` does not occur. See
`Theorems.riemannRoch_genus` and `Theorems.genus_eq_of_isBaseChange`. -/
def genus : ℕ := finrank F C.forms

/-- The set `C(F)` of rational points: the sections of `C ⟶ Spec F`. -/
def Point : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

/-- The closed point of the scheme that underlies a rational point. -/
def Point.centre {C : SmoothCurve F} (x : C.Point) : C.X := x.1 (IsLocalRing.closedPoint F)

variable {C} in
/-- The curve `C'` over `E` is the base change `C ×_F E`, and `p` is its projection to `C`. -/
def IsBaseChange {E : Type} [Field E] [Algebra F E] {C' : SmoothCurve E} (p : C'.X ⟶ C.X) : Prop :=
  IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))

/-- The curve has good reduction at the valuation ring `O` of `F`: it is the generic fibre of a
smooth proper scheme over `O`. No extension of `F` is allowed, and the notion concerns the curve,
not its Jacobian. For `O = F` it always holds. -/
def HasGoodReduction (O : ValuationSubring F) : Prop :=
  ∃ (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
    Smooth t ∧ IsProper t ∧ IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype))

/-- A curve over a number field has good reduction at every prime outside the finite set `S`.
The set `S` may also contain primes of good reduction. -/
def IsGoodOutside {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ l ∉ S, C.HasGoodReduction (l.valuation F).valuationSubring

end SmoothCurve
