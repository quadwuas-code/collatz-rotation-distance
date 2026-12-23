import Lib.CommAlg.Localization.UnitIn
import Lib.Valuation.IntegralClosure.Basic
import Lib.Valuation.ZariskiRiemann.Compact

/-!
# Extension and restriction of valuation rings

This file collects the basic facts on a valuation ring `O` of a field `K` under a change of the
field. Values are written multiplicatively, so the maximal ideal consists of the elements of value
less than one. The ring is called proper, or non-trivial, if `O ≠ K`. Its value group embeds in the
target of every equivalent valuation (`Valuation.IsEquiv.valueGroupHom`).

Every prime ideal of a subring of `K` is the *centre* of a valuation ring, that is, the preimage of
its maximal ideal (`Ideal.exists_valuationSubring_lt_one_iff`). So `O` extends to every larger field
(`ValuationSubring.exists_liesOver`): some valuation ring of that field dominates `O`, and `O` is
maximal for domination. A proper valuation ring between a Dedekind domain and its fraction field is
the localisation at a nonzero prime (`ValuationSubring.exists_eq_valuationSubring_adic`). If `K` is
algebraically closed, so is the residue field of `O` (`ValuationSubring.isAlgClosed_residueField`).
These facts are used for the places of number fields, for Gauss valuations and for the reduction of
curves.

Reference: Bourbaki, Commutative Algebra, 1972, VI §1.3; Gabber, Ramero, Almost Ring Theory, 2003,
Example 6.1.4(i); Kuhlmann, Elimination of ramification I, 2010, Lemma 2.1.
-/

open IsLocalRing Polynomial

/-- A prime ideal `p` of `A` that contains the kernel of `j : A → K` is the centre of a valuation
ring `O` of `K`: every `j a` lies in `O`, and it has value less than one if and only if `a ∈ p`. -/
theorem Ideal.exists_valuationSubring_lt_one_iff {A K : Type*} [CommRing A] [Field K]
    (p : Ideal A) [p.IsPrime] (j : A →+* K) (hp : RingHom.ker j ≤ p) :
    ∃ O : ValuationSubring K, ∀ a, j a ∈ O ∧ (O.valuation (j a) < 1 ↔ a ∈ p) := by
  -- The map extends to the local ring at `p`, and some valuation ring dominates the image.
  have units (s : p.primeCompl) : IsUnit (j s) := Ne.isUnit fun zero ↦ s.2 (hp zero)
  let f : Localization.AtPrime p →+* K := IsLocalization.lift units
  obtain ⟨O, mem, _⟩ := exists_factor_valuationRing f
  refine ⟨O, fun a ↦ ?_⟩
  rw [← IsLocalization.lift_eq (S := Localization.AtPrime p) units,
    ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p]
  exact ⟨mem _,
    (O.valuation_lt_one_iff _).symm.trans (map_mem_nonunits_iff (f.codRestrict _ mem) _)⟩

/-- An element of the valuation ring of `v` has residue zero if and only if its value is less than
one. -/
theorem Valuation.residue_eq_zero_iff_lt_one {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (x : v.valuationSubring) :
    residue v.valuationSubring x = 0 ↔ v x < 1 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal_iff]

namespace Valuation.IsEquiv

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {O : ValuationSubring K}
  {v : Valuation K Γ} (equiv : O.valuation.IsEquiv v)

/-- A valuation `v` that is equivalent to the valuation of `O` factors through the value group of
`O`: this is the embedding of the value group in the target of `v`. -/
def valueGroupHom : O.ValueGroup →*₀ Γ where
  toFun := Quotient.lift v fun _ _ eq ↦ equiv.eq_iff.1 (Quotient.sound eq)
  map_zero' := v.map_zero
  map_one' := v.map_one
  map_mul' := Quotient.ind₂ v.map_mul

theorem valueGroupHom_strictMono : StrictMono equiv.valueGroupHom :=
  Quotient.ind₂ fun a b ↦ (lt_iff_lt_of_le_iff_le (equiv b a)).1

@[simp]
theorem valueGroupHom_valuation (a : K) : equiv.valueGroupHom (O.valuation a) = v a := rfl

end Valuation.IsEquiv

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] (O : ValuationSubring K)

/-- An element of a valuation ring has residue zero if and only if its valuation is less than
one. -/
theorem residue_eq_zero_iff_valuation_lt_one (a : O) : residue O a = 0 ↔ O.valuation a < 1 :=
  (residue_eq_zero_iff a).trans (O.valuation_lt_one_iff a)

/-- The valuation of the restriction of `O` is equivalent to the restriction of its valuation. -/
theorem isEquiv_valuation_comap (f : L →+* K) :
    (O.comap f).valuation.IsEquiv (O.valuation.comap f) :=
  Valuation.isEquiv_iff_val_le_one.mpr (by simp [valuation_le_one_iff])

/-- An element of a subfield lies in the maximal ideal of the restriction of `O` if and only if it
lies in the maximal ideal of `O`. -/
theorem valuation_comap_lt_one_iff (f : L →+* K) {z : L} :
    (O.comap f).valuation z < 1 ↔ O.valuation (f z) < 1 :=
  (O.isEquiv_valuation_comap f).lt_one_iff_lt_one

/-- An element of a subfield is a unit of the restriction of `O` if and only if it is a unit of
`O`. -/
theorem valuation_comap_eq_one_iff (f : L →+* K) {z : L} :
    (O.comap f).valuation z = 1 ↔ O.valuation (f z) = 1 :=
  (O.isEquiv_valuation_comap f).eq_one_iff_eq_one

/-! ### Extensions -/

/-- The valuation ring `U` of `L` lies over the valuation ring `O` of a subfield `K`: it meets `K`
in `O`. One also says that `U` is an extension of `O`. -/
abbrev LiesOver [Algebra K L] (U : ValuationSubring L) (O : ValuationSubring K) : Prop :=
  U.comap (algebraMap K L) = O

variable {O} in
/-- A valuation ring of `L` that contains `O`, and whose maximal ideal contains that of `O`, is an
extension of `O`. -/
theorem liesOver_of_valuation_lt_one [Algebra K L] {U : ValuationSubring L} (subset : U.IsOver O)
    (lt_one : ∀ a ∈ maximalIdeal O, U.valuation (algebraMap O L a) < 1) : U.LiesOver O := by
  -- The ring with the larger maximal ideal is the smaller one.
  refine le_antisymm (nonunits_le_nonunits.1 fun a ha ↦ ?_) fun a ha ↦ subset ⟨a, ha⟩
  obtain ⟨mem, small⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.1 ha
  exact (U.valuation_comap_lt_one_iff _).2 (lt_one ⟨a, mem⟩ small)

/-- **Chevalley's extension theorem.** A valuation ring extends to any extension field. -/
theorem exists_liesOver [Algebra K L] : ∃ O' : ValuationSubring L, O'.LiesOver O := by
  -- Take a valuation ring of `L` whose centre is the maximal ideal of `O`.
  obtain ⟨O', centre⟩ := (maximalIdeal O).exists_valuationSubring_lt_one_iff (algebraMap O L)
    (le_maximalIdeal (RingHom.ker_ne_top _))
  exact ⟨O', liesOver_of_valuation_lt_one (fun a ↦ (centre a).1) fun a ↦ (centre a).2.mpr⟩

/-! ### Proper valuation rings -/

/-- A proper valuation subring of the fraction field of a Dedekind domain `A` that contains `A` is
the ring of an adic valuation. -/
theorem exists_eq_valuationSubring_adic {A : Type*} [CommRing A] [IsDedekindDomain A] [Algebra A K]
    [IsFractionRing A K] (V : ValuationSubring K) (hV : V ≠ ⊤) (hA : V.IsOver A) :
    ∃ p : IsDedekindDomain.HeightOneSpectrum A, V = (p.valuation K).valuationSubring := by
  -- `V` contains the localisation of `A` at the centre `p` of `V`. As `V ≠ K` the centre is
  -- nonzero, so this localisation is a discrete valuation ring, a maximal proper subring of `K`.
  let p := (maximalIdeal V).comap ((algebraMap A K).codRestrict V hA)
  have div_mem (a : A) {s : A} (hs : s ∉ p) : algebraMap A K a / algebraMap A K s ∈ V := by
    have unit : V.valuation (algebraMap A K s) = 1 := (V.valuation_eq_one_iff _).1 (not_not.1 hs)
    exact V.div_mem_of_valuation_le ((hA.valuation_le_one a).trans unit.ge)
  have p_ne_bot : p ≠ ⊥ := by
    refine fun hp ↦ hV (top_unique fun x _ ↦ ?_)
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective A x
    exact div_mem a (by simpa [hp] using nonZeroDivisors.ne_zero hs)
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨p, inferInstance, p_ne_bot⟩
  have localisation_le : v.valuationSubringAtPrime K ≤ V := by
    rintro _ ⟨a, s, hs, rfl⟩
    simpa only [div_eq_mul_inv] using div_mem a hs
  refine ⟨v, ?_⟩
  rw [← v.valuationSubringAtPrime_eq_valuationSubring]
  exact (eq_of_le_of_ne_top _ localisation_le hV).symm

/-- For the trivial valuation ring `K`, an element has value one if and only if it is nonzero. -/
theorem valuation_top_eq_one_iff {x : K} : (⊤ : ValuationSubring K).valuation x = 1 ↔ x ≠ 0 := by
  simp [valuation_eq_one_iff_isUnitIn, IsUnitIn]

/-! ### Restriction to a subfield -/

variable {O} in
/-- The restriction of `O` to a subfield is trivial if and only if `O` contains the subfield. -/
theorem comap_eq_top_iff {j : L →+* K} : O.comap j = ⊤ ↔ ∀ a, j a ∈ O :=
  ⟨fun eq a ↦ eq.ge (mem_top a), fun mem ↦ top_unique fun a _ ↦ mem a⟩

/-- A non-trivial valuation ring of an algebraic extension is non-trivial on the base field. -/
theorem comap_ne_top_of_isAlgebraic {F : Type*} [Field F] [Algebra F K] [Algebra.IsAlgebraic F K]
    {O : ValuationSubring K} (hO : O ≠ ⊤) : O.comap (algebraMap F K) ≠ ⊤ :=
  fun top ↦ hO <| top_unique fun a _ ↦
    IsOver.mem_of_isIntegral (comap_eq_top_iff.1 top) (Algebra.IsIntegral.isIntegral a)

/-! ### Residue characteristic zero -/

/-- A valuation ring that contains `ℚ` has residue characteristic zero. -/
theorem charZero_residueField_of_ratCast_mem [CharZero K] (hO : O.IsOver ℚ) :
    CharZero (ResidueField O) :=
  let φ := (residue O).comp ((algebraMap ℚ K).codRestrict O hO)
  (RingHom.charZero_iff φ.injective).1 inferInstance

/-- In residue characteristic zero the nonzero natural numbers are units. -/
theorem valuation_natCast_eq_one [CharZero (ResidueField O)] {n : ℕ} (hn : n ≠ 0) :
    O.valuation (n : K) = 1 := by
  simpa using (O.valuation_eq_one_iff (n : O)).1 ((residue_ne_zero_iff_isUnit _).1 (by simpa))

/-- A valuation ring of residue characteristic zero contains the rational numbers. -/
theorem ratCast_mem [CharZero (ResidueField O)] (q : ℚ) : (q : K) ∈ O := by
  rw [Rat.cast_def]
  exact O.div_mem_of_valuation_le
    ((O.valuation_le_one ⟨_, intCast_mem O _⟩).trans (O.valuation_natCast_eq_one q.den_nz).ge)

/-! ### Valuation rings of algebraically closed fields -/

variable [IsAlgClosed K] (W : ValuationSubring K)

/-- A monic polynomial over a valuation ring `W` of an algebraically closed field splits over
`W`. -/
theorem splits_of_monic {f : W[X]} (monic : f.Monic) : f.Splits :=
  .of_splits_map_of_injective (IsFractionRing.injective W K) (IsAlgClosed.splits _) fun _ root ↦
    IsIntegrallyClosed.isIntegral_iff.1 ⟨f, monic, (mem_aroots.1 root).2⟩

/-- Let `f` be a monic polynomial over `W` and `φ` a homomorphism from `W` to a domain, such as the
residue map. Every root of the image of `f` is the image of a root of `f`. -/
theorem exists_isRoot_map_eq {S : Type*} [CommRing S] [IsDomain S] {f : W[X]} (monic : f.Monic)
    (φ : W →+* S) {s : S} (root : f.eval₂ φ s = 0) : ∃ w, f.IsRoot w ∧ φ w = s := by
  have ne : f.map φ ≠ 0 := (monic.map φ).ne_zero
  simpa [(W.splits_of_monic monic).roots_map_of_ne_zero ne, monic.ne_zero] using
    (mem_roots ne).2 ((eval_map ..).trans root)

/-- A valuation ring of an algebraically closed field has an algebraically closed residue field. -/
instance isAlgClosed_residueField : IsAlgClosed (ResidueField W) := by
  -- A monic polynomial over the residue field lifts to a monic polynomial over `W`, which splits.
  refine IsAlgClosed.of_exists_root _ fun p monic irreducible ↦ ?_
  obtain ⟨q, rfl, -, q_monic⟩ :=
    lifts_and_degree_eq_and_monic (mem_lifts_of_surjective residue_surjective p) monic
  exact ((W.splits_of_monic q_monic).map _).exists_eval_eq_zero
    (degree_pos_of_irreducible irreducible).ne'

end ValuationSubring
