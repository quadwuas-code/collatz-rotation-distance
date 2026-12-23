import Lib.Valuation.Extension.Basic
import Lib.LinearAlgebra.Subspace.EchelonBasis
import Lib.Curve.Extension.Integral
import Lib.Valuation.Gauss.Norm
import Lib.Valuation.Gauss.Family
import Lib.Valuation.LocalAt
import Lib.Valuation.Inertia.Basic

/-!
# The extensions of a valuation ring to an algebraic extension

This file describes the extensions of a valuation ring by means of its integral closure. Let `O` be
a valuation ring of a field `F`, and `L` an algebraic extension of `F`. An extension of `O` is a
valuation ring `U` of `L` with `U ∩ F = O` (`ValuationSubring.LiesOver`). Its centre is the ideal
of the elements of value less than one in the integral closure of `O` in `L`.

The centre is maximal, and `U` is the localisation at it (`coe_localAt_integralClosure`). So
distinct extensions have distinct centres, and by the Chinese remainder theorem an integral element
can be given any residues at finitely many extensions (`exists_forall_valuation_sub_lt_one`). An
element that lies in all extensions is integral over `O` (`isIntegral_of_forall_liesOver`). For
algebraic numbers the residue fields are algebraic (`isAlgebraic_residueField`). These
results are used for the conjugacy of extensions (`Lib.Valuation.Place.Conjugate`) and for Gauss
points of curves (`Lib.StableReduction.Gauss`).

Reference: Bourbaki, Commutative Algebra, 1972, VI §8.6, Proposition 6; Gabber, Ramero, Almost Ring
Theory, 2003, Remark 6.1.12(iii), (iv); Kuhlmann, Elimination of ramification I, 2010, Lemma 2.1.
-/

open FunctionField IsLocalRing Module Polynomial

noncomputable section

/-! ### The extensions of a valuation ring -/

namespace ValuationSubring

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {O : ValuationSubring F}
  {U : ValuationSubring L} {x y : L}

/-- The valuation of an extension of `O` restricts to that of `O`, up to equivalence. -/
theorem LiesOver.isEquiv (hU : U.LiesOver O) :
    O.valuation.IsEquiv (U.valuation.comap (algebraMap F L)) :=
  hU ▸ U.isEquiv_valuation_comap _

section Valuation

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ} {a : F}
  (hU : U.LiesOver v.valuationSubring)
include hU

/-- The valuation of an extension of the valuation ring of `v` restricts to `v`, up to
equivalence. -/
theorem LiesOver.comap_isEquiv : (U.valuation.comap (algebraMap F L)).IsEquiv v :=
  (v.isEquiv_valuation_valuationSubring.trans hU.isEquiv).symm

/-- An element of `F` is a unit of an extension of the valuation ring of `v` if and only if it is
a unit for `v`. -/
theorem LiesOver.valuation_algebraMap_eq_one_iff : U.valuation (algebraMap F L a) = 1 ↔ v a = 1 :=
  hU.comap_isEquiv.eq_one_iff_eq_one

end Valuation

/-- The maximal ideal of an extension of `O` meets `F` in the maximal ideal of `O`. -/
theorem valuation_algebraMap_lt_one_iff (hU : U.LiesOver O) {a : F} :
    U.valuation (algebraMap F L a) < 1 ↔ O.valuation a < 1 :=
  hU.isEquiv.lt_one_iff_lt_one.symm

theorem LiesOver.algebraMap_mem (hU : U.LiesOver O) (a : O) : algebraMap O L a ∈ U :=
  mem_comap.1 (Eq.ge hU a.2)

/-- An element algebraic over `F` has a positive power with the value of an element of `F`. -/
theorem exists_valuation_pow_eq (U : ValuationSubring L) (hx : IsAlgebraic F x) :
    ∃ n > 0, ∃ a : F, U.valuation x ^ n = U.valuation (algebraMap F L a) :=
  let ⟨n, a, pos, _, eq⟩ := U.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic hx
  ⟨n, pos, a, eq⟩

/-- A valuation ring `V` of `L` that contains `O` contains an extension of `O`. -/
theorem exists_liesOver_le {V : ValuationSubring L} (hV : V.IsOver O) : ∃ U ≤ V, U.LiesOver O := by
  -- A composite of `V` dominates `O`.
  obtain ⟨A, subset, lt_one⟩ := exists_composite_valuation_lt_one (algebraMap O L) hV
  exact ⟨V.place.composite A, V.place.composite_le A, liesOver_of_valuation_lt_one subset lt_one⟩

/-! ### Extensions and the maximal ideals of the integral closure -/

section IntegralClosure

variable (hU : U.LiesOver O)
include hU

/-- Every extension of `O` contains the integral closure of `O`. -/
theorem integralClosure_subset : (integralClosure O L : Set L) ⊆ U :=
  fun _ ↦ IsOver.mem_of_isIntegral hU.algebraMap_mem

/-- The centre of an extension `U` of `O`: the prime ideal of the elements of value less than one in
the integral closure of `O`. -/
abbrev LiesOver.centre : Ideal (integralClosure O L) :=
  FunctionField.centre _ U (integralClosure_subset hU)

/-- The centre of an extension of `O` lies over the maximal ideal of `O`. -/
theorem under_centre : hU.centre.under O = maximalIdeal O := by
  ext a
  rw [O.valuation_lt_one_iff, ← valuation_algebraMap_lt_one_iff hU]
  exact mem_centre (integralClosure_subset hU)

/-- The centre of an extension of `O` is a maximal ideal of the integral closure. -/
theorem isMaximal_centre : hU.centre.IsMaximal :=
  Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := O) _ (under_centre hU ▸ inferInstance)

variable [Algebra.IsAlgebraic F L]

/-- An extension of `O` to an algebraic extension is the local ring of the integral closure at its
centre. -/
theorem coe_localAt_integralClosure : (localAt (integralClosure O L) U : Set L) = U :=
  (dominates_localAt (integralClosure_subset hU)).subset.antisymm fun x ↦
    ((IsFractionRing.isAlgebraic_iff O F L).2
      (Algebra.IsAlgebraic.isAlgebraic x)).mem_localAt_integralClosure hU.algebraMap_mem

/-- Two extensions of `O` to an algebraic extension are equal if the centre of one is contained in
that of the other. -/
theorem eq_of_centre_le {V : ValuationSubring L} (hV : V.LiesOver O) (le : hU.centre ≤ hV.centre) :
    U = V := by
  -- The centre of `U` is maximal, so the centres are equal. Each ring is the local ring at its
  -- centre, so it lies in the other.
  have ge := ((isMaximal_centre hU).eq_of_le Ideal.IsPrime.ne_top' le).ge
  exact le_antisymm
    ((coe_localAt_integralClosure hU).ge.trans (localAt_subset_of_centre_le _ _ ge))
    ((coe_localAt_integralClosure hV).ge.trans (localAt_subset_of_centre_le _ _ le))

/-- Every element of an extension `U` of `O` to an algebraic extension is congruent, modulo the
maximal ideal of `U`, to an element that is integral over `O`. -/
theorem exists_valuation_sub_lt_one (y : U) :
    ∃ b : integralClosure O L, U.valuation (b - y) < 1 := by
  -- Write `y = (s y) / s` and invert `s` modulo the centre, which is maximal.
  obtain ⟨s, hs, unit, hsy⟩ := (coe_localAt_integralClosure hU).ge y.2
  obtain ⟨t, m, hm, inverse⟩ :=
    (isMaximal_centre hU).exists_inv ((notMem_centre _ (a := ⟨s, hs⟩)).2 unit)
  obtain rfl : m = 1 - t * ⟨s, hs⟩ := eq_sub_of_add_eq' inverse
  refine ⟨t * ⟨s * y, hsy⟩, ?_⟩
  calc U.valuation (t * (s * y) - y : L) = U.valuation (-y * (1 - t * s) : L) := by ring_nf
    _ < 1 := valuation_mul_lt_one (-y).2 ((mem_centre _).1 hm)

end IntegralClosure

/-- An element of `L` that lies in every extension of `O` is integral over `O`. -/
theorem isIntegral_of_forall_liesOver (hx : ∀ U : ValuationSubring L, U.LiesOver O → x ∈ U) :
    IsIntegral O x := by
  refine isIntegral_iff_forall_mem_valuationSubring.2 fun V hV ↦ ?_
  obtain ⟨U, le, hU⟩ := exists_liesOver_le hV
  exact le (hx U hU)

variable (O) in
/-- The minimal polynomial of an element algebraic over `F` has its coefficients in `O` if and only
if the element lies in every extension of `O`. -/
theorem forall_coeff_minpoly_mem_iff (hx : IsIntegral F x) :
    (∀ i, (minpoly F x).coeff i ∈ O) ↔ ∀ U : ValuationSubring L, U.LiesOver O → x ∈ U := by
  constructor
  · rintro integral U rfl
    exact U.mem_of_root_of_valuation_leadingCoeff_eq_one integral
      (by simp [minpoly.monic hx]) (minpoly.aeval F x)
  · intro regular
    simp [minpoly.isIntegrallyClosed_eq_field_fractions' F
      (O.isIntegral_of_forall_liesOver regular)]

/-- Given finitely many distinct extensions of `O` to an algebraic extension and an element of each,
some element integral over `O` is congruent to all these elements. -/
theorem exists_forall_valuation_sub_lt_one [Algebra.IsAlgebraic F L] {σ : Type*} [Finite σ]
    {U : σ → ValuationSubring L} (injective : U.Injective) (hU : ∀ s, (U s).LiesOver O)
    (y : ∀ s, U s) : ∃ x : integralClosure O L, ∀ s, (U s).valuation (x - y s) < 1 := by
  -- Apply the Chinese remainder theorem to the centres, which are distinct maximal ideals.
  have maximal (s : σ) := isMaximal_centre (hU s)
  have coprime : Pairwise fun s t ↦ IsCoprime (hU s).centre (hU t).centre := fun s t ne ↦
    Ideal.isCoprime_of_isMaximal fun eq ↦ injective.ne ne (eq_of_centre_le (hU s) (hU t) eq.le)
  choose b close using fun s ↦ exists_valuation_sub_lt_one (hU s) (y s)
  obtain ⟨x, hx⟩ := Ideal.exists_forall_sub_mem_ideal coprime b
  exact ⟨x, fun s ↦ by simpa using (U s).valuation.map_add_lt ((mem_centre _).1 (hx s)) (close s)⟩

/-- The residue field of a valuation ring of a field of algebraic numbers is algebraic over each
field `κ` that maps to it. -/
theorem isAlgebraic_residueField [CharZero L] [Algebra.IsAlgebraic ℚ L] (U : ValuationSubring L)
    (κ : Type*) [Field κ] [Algebra κ (ResidueField U)] :
      Algebra.IsAlgebraic κ (ResidueField U) := by
  -- The residue of an algebraic integer is integral over `ℤ`, hence over `κ`.
  have integral {t : U} (ht : IsIntegral ℤ (t : L)) : IsAlgebraic κ (residue U t) :=
    ((isIntegral_algebraMap_iff.1 ht).map_of_comp_eq (Int.castRingHom κ) (residue U)
      (RingHom.ext_int ..)).isAlgebraic
  -- By Prüfer's theorem `s` and `s x` are algebraic integers for some unit `s`.
  refine ⟨residue_surjective.forall.2 fun x ↦ ?_⟩
  have algebraic : IsAlgebraic ℤ x.1 :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨s, hs, unit, hsx⟩ := algebraic.mem_localAt_integralClosure (intCast_mem U) x.2
  lift s to U using U.mem_of_valuation_le_one s unit.le
  have ne : residue U s ≠ 0 := (U.residue_eq_zero_iff_valuation_lt_one s).not.2 unit.not_lt
  exact .of_mul (mem_nonZeroDivisors_of_ne_zero ne) (integral hs) (integral (t := s * x) hsx)

end ValuationSubring
