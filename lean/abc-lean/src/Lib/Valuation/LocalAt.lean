import Lib.Valuation.Gauss.Norm
import Lib.CommAlg.Localization.UnitIn
import Lib.Valuation.Place.Chevalley
import Lib.Valuation.ZariskiRiemann.Compact
import Lib.Valuation.Extension.Basic
import Lib.Valuation.IntegralClosure.Basic
import Lib.Field.PointSpecialization

/-!
# Local rings at the centre of a valuation

This file describes the local rings of a subalgebra `A` of a field `K` by means of the valuation
rings `O` of `K`. Valuations are multiplicative: `O` consists of the elements of value at most one.
If `A ⊆ O`, the *centre* of `O` is the prime ideal of the elements of `A` of value less than one,
and `localAt A O` is the localisation of `A` at it, as a subalgebra of `K`. The ring `O` *dominates*
a subalgebra `R ⊆ O` if each `a ∈ R` of value one is a unit of `R` (`IsUnitIn R a`: `a ≠ 0` and
`a, a⁻¹ ∈ R`).

A valuation ring that contains `A` dominates `localAt A O` (`dominates_localAt`). Every prime ideal
of `A` is a centre (`exists_eq_centre`), by Chevalley's theorem; hence membership in `A`, or in a
module over it, can be tested over the rings `localAt A O` (`mem_of_forall_mem_span_localAt`). The
rings of fractions of a ring that is integrally closed in `K` are integrally closed in `K`
(`isIntegrallyClosedIn_of_eq_saturation`), in particular its local rings. These facts
serve the models of function fields: `Lib.Scheme.Model`, `Lib.Valuation.ZariskiRiemann.Chart`.
-/

theorem ValuationSubring.ne_zero_of_valuation_eq_one {K : Type*} [Field K] {O : ValuationSubring K}
    {a : K} (ha : O.valuation a = 1) : a ≠ 0 :=
  O.valuation.ne_zero_iff.1 (ne_zero_of_eq_one ha)

namespace FunctionField

open ValuationSubring (ne_zero_of_valuation_eq_one)

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]
  {A B R : Subalgebra k K} {O : ValuationSubring K}

/-- A valuation ring that contains the constants `k` contains `k[w]` if and only if it contains
`w`. -/
theorem adjoin_subset_iff (hO : O.IsOver k) {w : Set K} :
    (Algebra.adjoin k w : Set K) ⊆ O ↔ w ⊆ O :=
  Algebra.adjoin_le_iff (S := hO.toSubalgebra)

/-- A valuation ring with a nonzero element of value less than one is not the whole field. -/
theorem ne_top_of_valuation_lt_one {q : K} (hq₀ : q ≠ 0) (hq : O.valuation q < 1) : O ≠ ⊤ := by
  rintro rfl
  exact hq.ne (ValuationSubring.valuation_top_eq_one_iff.2 hq₀)

/-! ### Domination -/

/-- If `O` dominates `R`, the units of `R` are exactly its elements of value one. -/
theorem Dominates.isUnitIn_iff_valuation_eq_one (h : Dominates O R) {a : K} (ha : a ∈ R) :
    IsUnitIn R a ↔ O.valuation a = 1 :=
  ⟨fun hR => hR.valuation_eq_one h.subset,
    fun hO => ⟨ne_zero_of_valuation_eq_one hO, ha, h.inv_mem a ha hO⟩⟩

theorem Dominates.isUnit_of_valuation_eq_one (h : Dominates O R) {a : R}
    (ha : O.valuation (a : K) = 1) : IsUnit a :=
  isUnitIn_iff_isUnit.1 ((h.isUnitIn_iff_valuation_eq_one a.2).2 ha)

/-- If `O` dominates `R`, an element of `O` whose inverse lies in `R` lies in `R`. -/
theorem Dominates.mem_of_inv_mem (h : Dominates O R) {a : K} (haO : a ∈ O) (ha : a⁻¹ ∈ R) :
    a ∈ R := by
  obtain rfl | ha₀ := eq_or_ne a 0
  · exact zero_mem R
  have unit : O.valuation a = 1 := O.valuation_eq_one_iff_isUnitIn.2 ⟨ha₀, haO, h.subset ha⟩
  simpa using h.inv_mem _ ha (by simp [unit])

/-- If `O` dominates `R`, the non-units of `R` are exactly its elements of value less than one. -/
theorem Dominates.valuation_lt_one_iff_not_isUnitIn (h : Dominates O R) {a : K} (ha : a ∈ R) :
    O.valuation a < 1 ↔ ¬IsUnitIn R a := by
  rw [h.isUnitIn_iff_valuation_eq_one ha, ((O.valuation_le_one_iff a).2 (h.subset ha)).lt_iff_ne]

/-- If `O` dominates `R`, an element of `R` that has value less than one at some valuation ring
containing `R` has value less than one at `O`. -/
theorem Dominates.valuation_lt_one_of_subset (h : Dominates O R) {O' : ValuationSubring K}
    (subset : (R : Set K) ⊆ O') {a : K} (ha : a ∈ R) (small : O'.valuation a < 1) :
    O.valuation a < 1 :=
  (h.valuation_lt_one_iff_not_isUnitIn ha).2 fun unit ↦ small.ne (unit.valuation_eq_one subset)

/-- Let `O` dominate `R`. A valuation ring `O'` that contains `R` dominates `R` if every element of
`R` of value less than one at `O` has value less than one at `O'`. -/
theorem Dominates.of_valuation_lt_one (h : Dominates O R) {O' : ValuationSubring K}
    (subset : (R : Set K) ⊆ O') (small : ∀ a ∈ R, O.valuation a < 1 → O'.valuation a < 1) :
    Dominates O' R :=
  ⟨subset, fun a ha unit ↦ h.inv_mem a ha <|
    ((O.valuation_le_one_iff a).2 (h.subset ha)).eq_of_not_lt fun lt ↦ (small a ha lt).ne unit⟩

/-- A subalgebra that is dominated by a valuation ring is a local ring. -/
theorem Dominates.isLocalRing (h : Dominates O R) : IsLocalRing R := by
  let f : R →+* O := R.val.toRingHom.codRestrict O fun a => h.subset a.2
  have : IsLocalHom f :=
    ⟨fun a ha => h.isUnit_of_valuation_eq_one ((O.valuation_eq_one_iff (f a)).mp ha)⟩
  exact f.domain_isLocalRing

/-- The maximal ideal of a dominated local ring is the centre of the valuation ring. -/
theorem Dominates.mem_maximalIdeal_iff [IsLocalRing R] (h : Dominates O R) {a : R} :
    a ∈ IsLocalRing.maximalIdeal R ↔ O.valuation (a : K) < 1 :=
  ((h.valuation_lt_one_iff_not_isUnitIn a.2).trans isUnitIn_iff_isUnit.not).symm

/-! ### Fractions with denominators in a monoid -/

section Fractions

variable {N : Submonoid K} (eq : R = A.saturation (A.toSubmonoid ⊓ N) inf_le_left) (ne : 0 ∉ N)
include eq ne

/-- Let `R` consist of the fractions of elements of `A` whose denominators lie in a monoid `N` of
nonzero elements. Then `R` is the localisation of `A` at its elements in `N`. -/
theorem isLocalization_of_eq_saturation (le : A ≤ R) :
    letI := (Subalgebra.inclusion le).toAlgebra
    IsLocalization (N.comap A.val) R := by
  let := (Subalgebra.inclusion le).toAlgebra
  refine (isLocalization_iff _ _).mpr ⟨fun ⟨s, hs⟩ ↦ ?_, fun x ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have s_ne : (s : K) ≠ 0 := ne_of_mem_of_not_mem hs ne
    have inv_mem : (s : K)⁻¹ ∈ R := eq.ge ⟨s, ⟨s.2, hs⟩, by simp [s_ne]⟩
    exact isUnitIn_iff_isUnit.mp ⟨s_ne, le s.2, inv_mem⟩
  · obtain ⟨s, ⟨hsA, hs⟩, hsx⟩ := eq.le x.2
    exact ⟨(⟨s * x, hsx⟩, ⟨⟨s, hsA⟩, hs⟩), Subtype.ext (mul_comm (x : K) s)⟩
  · exact ⟨1, by rw [Subalgebra.inclusion_injective le hab]⟩

/-- If `A` is integrally closed in `K`, so is the ring `R` of its fractions with denominators in a
monoid `N` of nonzero elements. -/
theorem isIntegrallyClosedIn_of_eq_saturation [IsIntegrallyClosedIn A K] :
    IsIntegrallyClosedIn R K := by
  -- If `a` is integral over `R`, then some `s a` with `s ∈ N` is integral over `A`.
  have le : A ≤ R := A.le_saturation.trans eq.ge
  let := (Subalgebra.inclusion le).toAlgebra
  have : IsScalarTower A R K := .of_algebraMap_eq fun _ ↦ rfl
  have : IsLocalization (N.comap A.val) R := isLocalization_of_eq_saturation eq ne le
  refine Subring.isIntegrallyClosedIn_iff.2 fun a ha ↦ ?_
  obtain ⟨⟨s, hs⟩, integral : IsIntegral A (s * a)⟩ :=
    ha.exists_multiple_integral_of_isLocalization (N.comap A.val)
  exact eq.ge ⟨s, ⟨s.2, hs⟩, Subring.isIntegrallyClosedIn_iff.1 ‹_› integral⟩

end Fractions

/-! ### The local ring at `O` -/

/-- The elements of `localAt A O` are the fractions of elements of `A` whose denominator has value
one. -/
theorem mem_localAt {a : K} : a ∈ localAt A O ↔ ∃ s ∈ A, O.valuation s = 1 ∧ s * a ∈ A :=
  Iff.rfl

theorem le_localAt (A : Subalgebra k K) (O : ValuationSubring K) : A ≤ localAt A O :=
  fun a ha => mem_localAt.2 ⟨1, one_mem A, map_one _, by rwa [one_mul]⟩

theorem subset_localAt_adjoin {s : Set K} : s ⊆ localAt (Algebra.adjoin k s) O :=
  Algebra.subset_adjoin.trans (le_localAt _ O)

/-- The ring `localAt A O` is generated by `A` and the inverses of the elements of value one: it
lies in each ring that contains these. -/
theorem localAt_subset {S : Type*} [SetLike S K] [MulMemClass S K] {D : S}
    (subset : (A : Set K) ⊆ D)
    (inverses : ∀ s ∈ A, O.valuation s = 1 → s⁻¹ ∈ D) : (localAt A O : Set K) ⊆ D := by
  rintro a ⟨s, hs, unit, cleared⟩
  simpa [ne_zero_of_valuation_eq_one unit] using mul_mem (inverses s hs unit) (subset cleared)

/-- An element of value one of the local ring of `A` at `O` is a unit of it. -/
theorem isUnitIn_localAt_of_valuation_eq_one {a : K} (ha : a ∈ localAt A O)
    (unit : O.valuation a = 1) : IsUnitIn (localAt A O) a := by
  -- If `s` is a denominator of `a`, then `a⁻¹ = s / (s * a)`.
  have ne := ne_zero_of_valuation_eq_one unit
  have ⟨s, hs, s_unit, cleared⟩ := ha
  exact ⟨ne, ha, s * a, cleared, by simp [s_unit, unit], by simpa [ne]⟩

/-- The inverse of an element of `A` of value one lies in the local ring of `A` at `O`. -/
theorem inv_mem_localAt {s : K} (hs : s ∈ A) (hO : O.valuation s = 1) : s⁻¹ ∈ localAt A O :=
  (isUnitIn_localAt_of_valuation_eq_one (le_localAt A O hs) hO).inv_mem

/-- If `A` lies in the local ring of `B` at `O`, so does the local ring of `A` at `O`. -/
theorem localAt_le_localAt (h : A ≤ localAt B O) : localAt A O ≤ localAt B O :=
  localAt_subset h fun _ hs unit ↦ (isUnitIn_localAt_of_valuation_eq_one (h hs) unit).inv_mem

theorem localAt_mono (hAB : A ≤ B) (O : ValuationSubring K) : localAt A O ≤ localAt B O :=
  localAt_le_localAt (hAB.trans (le_localAt B O))

/-- A valuation ring that contains `A` dominates the local ring of `A` at its centre. -/
theorem dominates_localAt (hA : (A : Set K) ⊆ O) : Dominates O (localAt A O) where
  subset := localAt_subset hA fun _ _ unit ↦ (O.valuation_eq_one_iff_isUnitIn.1 unit).inv_mem
  inv_mem _ ha unit := (isUnitIn_localAt_of_valuation_eq_one ha unit).inv_mem

/-- A ring that is dominated by `O` contains the local ring at `O` of each of its subrings. -/
theorem Dominates.localAt_le {k' : Type*} [CommRing k'] [Algebra k' K] {A : Subalgebra k' K}
    (h : Dominates O R) (le : (A : Set K) ⊆ R) : (localAt A O : Set K) ⊆ R :=
  localAt_subset le fun s hs ↦ h.inv_mem s (le hs)

noncomputable instance : Algebra A (localAt A O) :=
  (Subalgebra.inclusion (le_localAt A O)).toAlgebra

instance : IsScalarTower A (localAt A O) K := .of_algebraMap_eq fun _ => rfl

instance : IsScalarTower k A (localAt A O) := .of_algebraMap_eq fun _ => rfl

variable (A O) in
/-- The elements of `A` of value one. If `A ⊆ O`, this is the complement of the centre of `O`. -/
noncomputable abbrev valueOneSubmonoid : Submonoid A := (MonoidHom.mker O.valuation).comap A.val

/-- Even if `A` is not contained in `O`, the ring `localAt A O` is the localisation of `A` at its
elements of value one. -/
instance isLocalization_localAt_valuation_eq_one (A : Subalgebra k K) (O : ValuationSubring K) :
    IsLocalization (valueOneSubmonoid A O) (localAt A O) :=
  isLocalization_of_eq_saturation (Subalgebra.copy_eq ..) (by simp) _

/-- Finitely many elements of the local ring of `A` at `O` have a common denominator in `A` of value
one. -/
theorem exists_forall_mul_mem {S : Set K} (hS : S.Finite) (h : S ⊆ localAt A O) :
    ∃ s ∈ A, O.valuation s = 1 ∧ ∀ a ∈ S, s * a ∈ A := by
  -- This holds in every localisation.
  have := hS.to_subtype
  obtain ⟨⟨s, unit⟩, cleared⟩ := IsLocalization.exist_integer_multiples_of_finite
    (valueOneSubmonoid A O) fun a : S ↦ (⟨a, h a.2⟩ : localAt A O)
  refine ⟨s, s.2, unit, fun a ha ↦ ?_⟩
  obtain ⟨r, eq⟩ := cleared ⟨a, ha⟩
  have numerator : r.1 = s * a := congr($eq.1)
  exact numerator ▸ r.2

instance [Algebra.FormallySmooth k A] : Algebra.FormallySmooth k (localAt A O) :=
  have : Algebra.FormallySmooth A (localAt A O) := .of_isLocalization (valueOneSubmonoid A O)
  .comp k A _

instance [Algebra.EssFiniteType k A] : Algebra.EssFiniteType k (localAt A O) :=
  have : Algebra.EssFiniteType A (localAt A O) := .of_isLocalization _ (valueOneSubmonoid A O)
  .comp k A _

instance [IsFractionRing A K] : IsFractionRing (localAt A O) K :=
  .isFractionRing_of_isDomain_of_isLocalization (valueOneSubmonoid A O) _ _

/-! ### Comparing the local rings at two valuation rings -/

/-- If `O'` contains the local ring `R` of `A` at `O`, then `R` and `A` have the same local ring at
`O'`. -/
theorem localAt_localAt {O' : ValuationSubring K} (hO' : (localAt A O : Set K) ⊆ O') :
    localAt (localAt A O) O' = localAt A O' := by
  -- The elements of `A` that are units of `O` are units of `R`, so of `O'`.
  refine le_antisymm (localAt_le_localAt ?_) (localAt_mono (le_localAt A O) O')
  exact localAt_subset (le_localAt A O') fun s hs unit ↦ inv_mem_localAt hs
    ((isUnitIn_localAt_of_valuation_eq_one (le_localAt A O hs) unit).valuation_eq_one hO')

/-- The local ring of `A` at the trivial valuation is `K` if and only if `K` is the field of
fractions of `A`. -/
theorem localAt_top_eq_top_iff : localAt A ⊤ = ⊤ ↔ IsFractionRing A K := by
  simp only [Algebra.eq_top_iff, mem_localAt, ValuationSubring.valuation_top_eq_one_iff]
  refine ⟨fun h ↦ IsFractionRing.of_field A K fun z ↦ ?_, fun _ z ↦ ?_⟩
  · obtain ⟨s, hs, hs₀, hsz⟩ := h z
    exact ⟨⟨s * z, hsz⟩, ⟨s, hs⟩, by simp [hs₀]⟩
  · obtain ⟨⟨s, ne⟩, r, eq : r.1 = s * z⟩ :=
      IsLocalization.exists_integer_multiple (nonZeroDivisors A) z
    exact ⟨s, s.2, by simpa using ne, eq ▸ r.2⟩

/-! ### Every prime is a centre -/

/-- The centre of a valuation ring `O` on a subalgebra `A ⊆ O`: the prime ideal of the elements of
`A` of value less than one. -/
def centre (A : Subalgebra k K) (O : ValuationSubring K) (hA : (A : Set K) ⊆ O) : Ideal A :=
  (IsLocalRing.maximalIdeal O).comap (A.val.toRingHom.codRestrict O fun a => hA a.2)

instance (hA : (A : Set K) ⊆ O) : (centre A O hA).IsPrime := Ideal.comap_isPrime _ _

theorem mem_centre (hA : (A : Set K) ⊆ O) {a : A} :
    a ∈ centre A O hA ↔ O.valuation (a : K) < 1 :=
  O.valuation_lt_one_iff ⟨a, hA a.2⟩

theorem notMem_centre (hA : (A : Set K) ⊆ O) {a : A} :
    a ∉ centre A O hA ↔ O.valuation (a : K) = 1 := by
  rw [mem_centre, not_lt, ((O.valuation_le_one_iff a).mpr (hA a.2)).ge_iff_eq]

/-- The local ring of `A` at `O` is the localisation of `A` at the centre of `O`. -/
instance (hA : (A : Set K) ⊆ O) : IsLocalization.AtPrime (localAt A O) (centre A O hA) := by
  convert isLocalization_localAt_valuation_eq_one A O
  exact Submonoid.ext fun _ ↦ notMem_centre hA

/-- If the centre of `O'` lies in that of `O`, then the local ring of `A` at `O` lies in `O'`. -/
theorem localAt_subset_of_centre_le (hA : (A : Set K) ⊆ O) {O' : ValuationSubring K}
    (hA' : (A : Set K) ⊆ O') (le : centre A O' hA' ≤ centre A O hA) :
    (localAt A O : Set K) ⊆ O' := by
  -- An element of `A` of value one at `O` is outside both centres.
  refine localAt_subset hA' fun s hs unit ↦ ?_
  have notMem : ⟨s, hs⟩ ∉ centre A O' hA' := mt (@le _) ((notMem_centre hA).2 unit)
  exact (O'.valuation_eq_one_iff_isUnitIn.1 ((notMem_centre hA').1 notMem)).inv_mem

/-- Every prime ideal of `A` is the centre of a valuation ring that contains `A`. -/
theorem exists_eq_centre (p : Ideal A) [p.IsPrime] :
    ∃ (O : ValuationSubring K) (hA : (A : Set K) ⊆ O), p = centre A O hA := by
  obtain ⟨O, chevalley : ∀ a : A, a.1 ∈ O ∧ (O.valuation a < 1 ↔ a ∈ p)⟩ :=
    p.exists_valuationSubring_lt_one_iff A.val.toRingHom
      fun a zero ↦ by simp [show a = 0 from Subtype.ext zero]
  exact ⟨O, fun a ha ↦ (chevalley ⟨a, ha⟩).1,
    Ideal.ext fun a ↦ ((mem_centre _).trans (chevalley a).2).symm⟩

/-- **Membership in a module is local.** A module `M` over `A` in a vector space over `K` is the
intersection of the modules that it spans over the local rings of `A`. -/
theorem mem_of_forall_mem_span_localAt {W : Type*} [AddCommGroup W] [Module K W] {M : Submodule A W}
    {w : W} (h : ∀ O : ValuationSubring K, (A : Set K) ⊆ O →
      w ∈ Submodule.span (localAt A O) (M : Set W)) : w ∈ M := by
  -- Otherwise the denominators of `w` lie in a maximal ideal, which is a centre.
  by_contra notMem
  obtain ⟨p, _, le⟩ := Ideal.exists_le_maximal (M.colon {w}) (by simpa [Ideal.ne_top_iff_one])
  obtain ⟨O, hA, rfl⟩ := exists_eq_centre p
  have : IsScalarTower A (localAt A O) W := .of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨⟨s, unit⟩, cleared⟩ :=
    multiple_mem_span_of_mem_localization_span (valueOneSubmonoid A O) _ _ w (h O hA)
  exact (notMem_centre hA).2 unit (le (by simpa using cleared))

/-- An element of `K` that lies in the local ring of `A` at every valuation ring `O ⊇ A` lies in
`A`. -/
theorem mem_of_forall_mem_localAt {a : K}
    (h : ∀ O : ValuationSubring K, (A : Set K) ⊆ O → a ∈ localAt A O) : a ∈ A := by
  simpa using mem_of_forall_mem_span_localAt (A := A) (M := 1) (w := a) fun O hA ↦ by
    simpa [Submodule.one_eq_span, Submodule.mem_span_singleton, Algebra.smul_def] using h O hA

/-! ### Normal rings -/

/-- A local ring of a subalgebra that is integrally closed in `K` is integrally closed in `K`. -/
instance [IsIntegrallyClosedIn A K] : IsIntegrallyClosedIn (localAt A O) K :=
  isIntegrallyClosedIn_of_eq_saturation (Subalgebra.copy_eq ..) (by simp)

/-- Let `O` dominate a ring `R` that is integrally closed in `K` and contains a Bézout domain `G`.
Then `R` contains the elements of `O` that are algebraic over `G`. -/
theorem Dominates.mem_of_isAlgebraic [IsIntegrallyClosedIn R K] (h : Dominates O R) {G : Type*}
    [CommRing G] [IsDomain G] [IsBezout G] [Algebra G K] [FaithfulSMul G K]
    (mem : ∀ g, algebraMap G K g ∈ R) {a : K} (ha : a ∈ O) (algebraic : IsAlgebraic G a) :
    a ∈ R := by
  -- Such an element lies in the local ring at `O` of the integral closure of `G`.
  have closure : (integralClosure G K : Set K) ⊆ R :=
    have : IsIntegrallyClosedIn R.toSubring K := ‹_›
    (Subring.integralClosure_le_iff (T := R.toSubring)).2 mem
  exact h.localAt_le closure (algebraic.mem_localAt_integralClosure (fun g ↦ h.subset (mem g)) ha)

section Curve

variable {F : Type*} [Field F] [Algebra F K] {B : Subalgebra F K} [IsIntegrallyClosedIn B K]

/-- Let `K` have transcendence degree at most one over a field `F`, and let `O` dominate a ring
`B ⊇ F` that is integrally closed in `K`. If `B` contains a transcendental element, then `B = O`. -/
theorem Dominates.coe_eq_of_transcendental (h : Dominates O B) (dim : Algebra.trdeg F K ≤ 1) {z : K}
    (mem : z ∈ B) (free : Transcendental F z) : (B : Set K) = O := by
  -- The field `K` is algebraic over the principal ideal domain `G = F[z]`.
  let G := Algebra.adjoin F {z}
  have independent : AlgebraicIndependent F fun _ : Unit ↦ z :=
    algebraicIndependent_unique_type_iff.2 free
  have : Algebra.IsAlgebraic G K :=
    (independent.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa)).isAlgebraic_iff.2
      fun _ ↦ .of_mem (Algebra.self_mem_adjoin_singleton F _)
  exact h.subset.antisymm fun a ha ↦ h.mem_of_isAlgebraic
    (fun g : G ↦ Algebra.adjoin_singleton_le mem g.2) ha (Algebra.IsAlgebraic.isAlgebraic a)

/-- **The local rings of a normal curve are valuation rings.** Let `O` dominate a normal ring `B`
whose fraction field `K` has transcendence degree at most one over a field `F ⊆ B`. Then `B = O`. -/
theorem Dominates.coe_eq_of_trdeg_le_one [IsFractionRing B K] (h : Dominates O B)
    (dim : Algebra.trdeg F K ≤ 1) : (B : Set K) = O := by
  -- Let `c` be a denominator of `a ∈ O`. If it is algebraic, it is a unit.
  refine h.subset.antisymm fun a ha ↦ ?_
  obtain ⟨b, c, -, rfl⟩ := IsFractionRing.div_surjective B a
  by_cases algebraic : IsAlgebraic F (c : K)
  · simpa [div_eq_mul_inv] using mul_mem b.2 (B.inv_mem_of_algebraic algebraic)
  · exact (h.coe_eq_of_transcendental dim c.2 algebraic).ge ha

end Curve

/-- Let `O` and `O'` dominate the same ring `R`. If `R` contains `O ∩ F`, then `O' ∩ F = O ∩ F`. -/
theorem Dominates.comap_eq {F : Type*} [Field F] [Algebra F K] (h : Dominates O R)
    {O' : ValuationSubring K} (h' : Dominates O' R)
    (constants : ∀ c : F, algebraMap F K c ∈ O → algebraMap F K c ∈ R) :
    O'.comap (algebraMap F K) = O.comap (algebraMap F K) := by
  refine le_antisymm (fun c hc ↦ ?_) fun c hc ↦ h'.subset (constants c hc)
  obtain mem | inv := (O.comap (algebraMap F K)).mem_or_inv_mem c
  · exact mem
  · exact h.subset (h'.mem_of_inv_mem hc (by simpa using constants _ inv))

end FunctionField

