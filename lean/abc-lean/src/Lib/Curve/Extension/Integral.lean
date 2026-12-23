import Lib.Curve.Place
import Lib.Field.LinearDisjointness.Basic
import Lib.Valuation.Extension.Basic
import Lib.Valuation.Basic
import Lib.Valuation.LocalAt

/-!
# Places and integral closures

This file derives the basic facts on the places of a function field `K/k` from the theory of
Dedekind domains. Let `t` be a separating element, so that `K/k(t)` is finite and separable. The
integral closure of `k[t]` in `K` is a Dedekind domain, its nonzero primes are the places where `t`
is regular, and at every place `t` or `1 / t` is regular.

Hence every valuation ring of `K` that contains `k` and is not `K` is the ring of a place
(`eq_top_or_exists_ring_eq`). A function is integral over a `k`-algebra if and only if it is
regular wherever that algebra is (`isIntegral_iff_valuation_le_one`). A function has finitely many
poles (`finite_setOf_one_lt_valuation`), and at least one if it is transcendental
(`exists_one_lt_valuation_of_transcendental`). The theory of divisors in `Lib.Curve.Divisor.Basic`
rests on this.

Reference: Stichtenoth, Algebraic Function Fields and Codes, 1993 (holomorphy rings).
-/

open FunctionField IntermediateField IsDedekindDomain Module Polynomial ValuationSubring WithZero
open scoped IntermediateField.algebraAdjoinAdjoin

noncomputable section

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-! ### Places, valuation rings and integrality -/

/-- At a place where `t` is regular, so is every function that is integral over `R[t]`, for a ring
of constants `R`. -/
theorem Place.integralOver_subset (P : Place k K) {R : Type*} [CommRing R] [Algebra R k]
    [Algebra R K] [IsScalarTower R k K] {t : K} (finite : P.1 t ≤ 1) :
    (integralOver R {t} : Set K) ⊆ P.ring :=
  P.ring.integralOver_subset (.of_tower P.algebraMap_mem_ring R) (by simpa)

section

variable {t : K} [FiniteDimensional k⟮t⟯ K]

instance : IsFractionRing (integralOver k {t}) K :=
  integralClosure.isFractionRing_of_finite_extension (A := Algebra.adjoin k {t}) k⟮t⟯ K

variable [Algebra.IsSeparable k⟮t⟯ K]

/-- The integral closure of the principal ideal domain `k[t]` in a finite separable extension of its
fraction field is a Dedekind domain. -/
instance : IsDedekindDomain (integralOver k {t}) :=
  integralClosure.isDedekindDomain (Algebra.adjoin k {t}) k⟮t⟯ K

instance : Algebra.FiniteType k (integralOver k {t}) := Algebra.finiteType_integralClosure_adjoin k

/-- The place of a nonzero prime of the integral closure of `k[t]`, for `K` finite and separable
over `k(t)`. -/
def Place.ofPrime (p : HeightOneSpectrum (integralOver k {t})) : Place k K :=
  ⟨p.valuation K, p.valuation_surjective K, Valuation.IsTrivialOn.eq_one⟩

/-- Each place where `t` is regular comes from a prime of the integral closure of `k[t]`. -/
theorem Place.exists_ofPrime_eq (P : Place k K) (regular : P.1 t ≤ 1) :
    ∃ p : HeightOneSpectrum (integralOver k {t}), ofPrime p = P := by
  obtain ⟨p, eq⟩ := P.ring.exists_eq_valuationSubring_adic (A := integralOver k {t}) P.ring_ne_top
    fun a ↦ P.integralOver_subset regular a.2
  exact ⟨p, eq_of_ring_le eq.ge⟩

end

variable [IsFunctionField k K]

/-- A valuation ring of a function field `K` that contains `k` is all of `K` or the ring of a
place. -/
theorem eq_top_or_exists_ring_eq (V : ValuationSubring K) (hk : V.IsOver k) :
    V = ⊤ ∨ ∃ P : Place k K, P.ring = V := by
  -- `V` contains a separating element `t`, and so the integral closure of `k[t]`. This is a
  -- Dedekind domain with fraction field `K`, so `V ≠ K` comes from an adic valuation.
  refine or_iff_not_imp_left.2 fun hV ↦ ?_
  obtain ⟨t, htV, -, finite, separable⟩ := IsFunctionField.exists_isSeparating_mem k V
  obtain ⟨p, rfl⟩ := V.exists_eq_valuationSubring_adic (A := integralOver k {t}) hV
    fun f ↦ V.integralOver_subset hk (by simpa) f.2
  exact ⟨.ofPrime p, rfl⟩

/-- In a function field, a function is integral over a `k`-algebra `R` if and only if it is regular
at each place where all elements of `R` are regular. -/
theorem isIntegral_iff_valuation_le_one {R : Type*} [CommRing R] [Algebra k R] [Algebra R K]
    [IsScalarTower k R K] {f : K} : IsIntegral R f ↔
      ∀ P : Place k K, (∀ r, P.1 (algebraMap R K r) ≤ 1) → P.1 f ≤ 1 := by
  rw [isIntegral_iff_forall_mem_valuationSubring]
  refine ⟨fun hf P ↦ hf P.ring, fun hf V hRV ↦ ?_⟩
  -- A valuation ring that contains `R` contains `k`, so it is `K` or the ring of a place.
  obtain rfl | ⟨P, rfl⟩ := eq_top_or_exists_ring_eq V (.of_tower hRV k)
  · exact ValuationSubring.mem_top f
  · exact hf P hRV

/-- In a function field, a function that is regular wherever `t` is regular is integral over
`k[t]`. -/
theorem mem_integralOver {t f : K} (regular : ∀ P : Place k K, P.1 t ≤ 1 → P.1 f ≤ 1) :
    f ∈ integralOver k {t} :=
  isIntegral_iff_valuation_le_one.2
    fun P finite ↦ regular P (finite ⟨t, Algebra.self_mem_adjoin_singleton k t⟩)

/-- In a function field, a function is algebraic over `k` if and only if it has no pole. -/
theorem isAlgebraic_iff_valuation_le_one {f : K} :
    IsAlgebraic k f ↔ ∀ P : Place k K, P.1 f ≤ 1 := by
  rw [isAlgebraic_iff_isIntegral, isIntegral_iff_valuation_le_one (k := k)]
  exact forall_congr' fun P ↦ imp_iff_right P.algebraMap_mem_ring

/-- In a function field, a transcendental function has a pole. -/
theorem exists_one_lt_valuation_of_transcendental {f : K} (hf : Transcendental k f) :
    ∃ P : Place k K, 1 < P.1 f := by
  simpa [Transcendental, isAlgebraic_iff_valuation_le_one] using hf

/-- A function field has infinitely many places. -/
instance : Infinite (Place k K) := by
  -- Otherwise some nonconstant `f` has a maximal set of poles. But `f + 1 / f` has more.
  refine ⟨fun _ ↦ ?_⟩
  obtain ⟨f, hf, largest⟩ := exists_maximalFor_of_wellFoundedGT (Transcendental k)
    (fun f : K ↦ {P : Place k K | 1 < P.1 f})
    (IsFunctionField.exists_isSeparating.imp fun _ ht ↦ ht.transcendental)
  have keeps (g : K) (P : Place k K) (pole : 1 < P.1 g) : 1 < P.1 (g + g⁻¹) := by
    rwa [P.1.map_add_eq_of_lt_left (by simpa using (inv_lt_one_of_one_lt₀ pole).trans pole)]
  obtain ⟨P, zero : 1 < P.1 f⁻¹⟩ :=
    exists_one_lt_valuation_of_transcendental (IsAlgebraic.inv_iff.not.2 hf)
  have new : 1 < P.1 (f + f⁻¹) := by simpa [add_comm] using keeps f⁻¹ P zero
  have nonconstant : Transcendental k (f + f⁻¹) :=
    fun algebraic ↦ new.not_ge (isAlgebraic_iff_valuation_le_one.1 algebraic P)
  have pole : 1 < P.1 f := largest nonconstant (keeps f) new
  exact zero.not_gt (by simpa using inv_lt_one_of_one_lt₀ pole)

/-- If `k` is algebraically closed in the function field `K`, a function without poles lies in
`k`. -/
theorem exists_algebraMap_eq_of_valuation_le_one [IsIntegrallyClosedIn k K] {f : K}
    (hf : ∀ P : Place k K, P.1 f ≤ 1) : ∃ a, algebraMap k K a = f :=
  IsIntegrallyClosedIn.algebraMap_eq_of_integral
    (isAlgebraic_iff_valuation_le_one.mpr hf).isIntegral

/-! ### Local rings and poles -/

/-- In a function field `K` let the subalgebra `B` contain a normal subalgebra `A` with fraction
field `K`. Then each valuation ring `W ⊇ B` is the localisation of `B` at its centre. -/
theorem coe_localAt_eq {A B : Subalgebra k K} [IsFractionRing A K] [IsIntegrallyClosedIn A K]
    (le : A ≤ B) {W : ValuationSubring K} (hW : (B : Set K) ⊆ W) : (localAt B W : Set K) = W :=
  have eq : (localAt A W : Set K) = W :=
    (dominates_localAt (.trans le hW)).coe_eq_of_trdeg_le_one (IsFunctionField.trdeg_eq k K).le
  (dominates_localAt hW).subset.antisymm (eq.ge.trans (localAt_mono le W))

/-- The ring of a place of a function field is a localisation of a finitely generated
`k`-algebra. -/
instance Place.essFiniteType (P : Place k K) : Algebra.EssFiniteType k P.ring := by
  obtain ⟨t, hP, -, finite, separable⟩ := IsFunctionField.exists_isSeparating_mem k P.ring
  have eq : localAt (integralOver k {t}) P.ring = IsOver.toSubalgebra P.algebraMap_mem_ring :=
    SetLike.coe_injective (coe_localAt_eq le_rfl (P.integralOver_subset hP))
  exact congr(Algebra.EssFiniteType k $eq).mp inferInstance

/-- In a function field, a function has finitely many poles. -/
theorem finite_setOf_one_lt_valuation (f : K) : {P : Place k K | 1 < P.1 f}.Finite := by
  -- The places where a separating element `t` is regular are primes of a Dedekind domain, and
  -- at each place `t` or `1 / t` is regular.
  have chart {t : K} (ht : IsSeparating k t) : {P : Place k K | P.1 t ≤ 1 ∧ 1 < P.1 f}.Finite := by
    obtain ⟨-, finite, separable⟩ := ht
    refine ((HeightOneSpectrum.Support.finite (integralOver k {t}) f).image Place.ofPrime).subset ?_
    rintro P ⟨regular, pole⟩
    obtain ⟨p, rfl⟩ := P.exists_ofPrime_eq regular
    exact ⟨p, pole, rfl⟩
  obtain ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  exact ((chart ht).union (chart ht.inv)).subset fun P pole ↦ (P.ring.mem_or_inv_mem t).imp
    (⟨·, pole⟩) (⟨·, pole⟩)

/-- Only finitely many valuation rings of a function field `K` contain `k` and do not contain a
given function. -/
theorem finite_setOf_valuationSubring_notMem (f : K) :
    {O : ValuationSubring K | O.IsOver k ∧ f ∉ O}.Finite := by
  refine ((finite_setOf_one_lt_valuation (k := k) f).image Place.ring).subset ?_
  rintro O ⟨constants, pole⟩
  obtain rfl | ⟨P, rfl⟩ := eq_top_or_exists_ring_eq O constants
  · exact (pole trivial).elim
  · exact ⟨P, show 1 < P.1 f from lt_of_not_ge pole, rfl⟩

variable (k) in
/-- In a function field, a function is regular at all but finitely many places. -/
theorem eventually_valuation_le_one (f : K) : ∀ᶠ P : Place k K in .cofinite, P.1 f ≤ 1 := by
  simpa using finite_setOf_one_lt_valuation f

/-- Every valuation ring of a function field `K` that contains `k` contains the ring of a place. -/
theorem exists_place_ring_le_valuationSubring (O : ValuationSubring K) (constants : O.IsOver k) :
    ∃ Q : Place k K, Q.ring ≤ O := by
  obtain rfl | ⟨Q, rfl⟩ := eq_top_or_exists_ring_eq O constants
  · exact ⟨Classical.arbitrary _, le_top⟩
  · exact ⟨Q, le_rfl⟩

end Curve
