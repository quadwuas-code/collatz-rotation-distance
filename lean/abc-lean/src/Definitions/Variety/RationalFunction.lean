import Mathlib

/-!
# Rational functions on an integral scheme

The local rings of an integral scheme are viewed as subrings of its function field, so that regular
functions are special rational functions. This file defines the constant functions, the local ring
at a point, and what it means for a rational function to vanish, to be a unit or to take a value at
a point. Curves (`SmoothCurve`) and smooth proper varieties (`SmoothProperVariety`) rest on it.

For points with values in rings, as on abelian varieties, `AlgebraicGeometry.sectionValue` evaluates
sections over open sets instead.
-/

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- For an integral scheme `X` over `Spec R`, the homomorphism that sends an element of `R` to the
constant rational function on `X`, its pull-back along `t`. It is injective when `R` is a field. -/
def constants {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R)) :
    R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

variable {X : Scheme.{0}} [IsIntegral X]

/-- The local ring of an integral scheme at `x`, as the subring of the function field that consists
of the rational functions regular at `x`. -/
def localRing (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

/-- The rational function `f` is regular at `x` and vanishes there: it lies in the maximal ideal of
the local ring at `x`. -/
def VanishesAt (x : X) (f : X.functionField) : Prop :=
  ∃ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x), algebraMap _ X.functionField a = f

/-- The rational function `f` is a unit of the local ring at `x`: it is regular at `x` and does not
vanish there. -/
def IsUnitAt (x : X) (f : X.functionField) : Prop := f ≠ 0 ∧ f ∈ localRing x ∧ f⁻¹ ∈ localRing x

/-- The rational function `f` is regular at the `L`-valued point `p` and takes the value `z`
there. This holds for exactly one `z` if `f` is regular at the image of `p`, and else for none. -/
def HasValue {L : Type} [Field L] (p : Spec (.of L) ⟶ X) (f : X.functionField) (z : L) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

end AlgebraicGeometry.Scheme
