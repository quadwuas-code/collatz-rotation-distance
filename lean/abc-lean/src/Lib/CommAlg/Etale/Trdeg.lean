import Mathlib

/-!
# Unramified extensions and transcendence degrees

This file provides what is needed to compute the dimension of a variety, as a transcendence degree,
from an étale map to affine space. An unramified extension of domains, essentially of finite type,
is algebraic (`Algebra.isAlgebraic_of_formallyUnramified`), because such an extension of fields is
separable. An algebraic extension does not change the transcendence degree
(`Algebra.trdeg_eq_of_isAlgebraic`), so a domain has that of its fraction field. This is used for
étale coordinates and for the function fields of curves and varieties.
-/

namespace Algebra

/-- An extension of domains that is formally unramified and essentially of finite type is
algebraic. -/
theorem isAlgebraic_of_formallyUnramified (D S : Type*) [CommRing D] [IsDomain D] [CommRing S]
    [IsDomain S] [Algebra D S] [FaithfulSMul D S] [FormallyUnramified D S] [EssFiniteType D S] :
    Algebra.IsAlgebraic D S := by
  -- The extension of fraction fields is unramified, hence separable.
  let := FractionRing.liftAlgebra D (FractionRing S)
  have : FormallyUnramified (FractionRing D) (FractionRing S) := .of_restrictScalars D _ _
  have : EssFiniteType (FractionRing D) (FractionRing S) := .of_comp D _ _
  have separable := FormallyUnramified.isSeparable (FractionRing D) (FractionRing S)
  exact (IsFractionRing.isAlgebraic_iff' D S (FractionRing S)).2
    (IsFractionRing.comap_isAlgebraic_iff.2 separable.isAlgebraic)

/-- An algebraic extension of domains does not change the transcendence degree. -/
theorem trdeg_eq_of_isAlgebraic.{u} (F : Type*) (R S : Type u) [CommRing F] [CommRing R]
    [CommRing S] [IsDomain S] [Algebra F R] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
    [FaithfulSMul F R] [FaithfulSMul R S] [Algebra.IsAlgebraic R S] : trdeg F S = trdeg F R := by
  have : Nontrivial F := (algebraMap F S).domain_nontrivial
  rw [← trdeg_add_eq F R (A := S), trdeg_eq_zero (R := R) (A := S), add_zero]

/-- A domain `S` and its fraction field `K` have the same transcendence degree over a subring
`R`. -/
theorem trdeg_eq_of_isFractionRing.{u} (R : Type*) (S K : Type u) [CommRing R] [CommRing S]
    [Field K] [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K] [FaithfulSMul R S]
    [IsFractionRing S K] : trdeg R S = trdeg R K :=
  have : Nontrivial S := (algebraMap S K).domain_nontrivial
  have : Algebra.IsAlgebraic S K := IsLocalization.isAlgebraic K (nonZeroDivisors S)
  (trdeg_eq_of_isAlgebraic R S K).symm

end Algebra
