import Lib.Valuation.AbsoluteValue.Real
import Lib.Valuation.Place.Conjugate
import Lib.Valuation.Extension.Basic
import Lib.Valuation.Congruence
import Lib.NumberField.Galois.ConjugatePrimes
import Lib.NumberField.Place.Average

/-!
# Primes as valuation rings and as absolute values

This file passes between three descriptions of a prime of a number field `K`: an ideal `v` of the
ring of integers, a valuation ring and an absolute value. It is used whenever a valuation of `ℂ` or
of an algebraic closure is restricted to a number field. A valuation ring `O` of an extension of `K`
lies *above* `v` if it meets `K` in `v.valuationRing` (`ValuationSubring.LiesOver`). The prime
number below `v` is `v.p`, and `under` gives the prime or place of a subfield.

The main result is Ostrowski's theorem for valuation rings: one that does not contain `K` lies above
a prime (`ValuationSubring.exists_comap_eq_valuationRing`), because it contains the integers
and the localisation at a prime is a maximal proper subring. Distinct places have distinct
absolute values (`Place.abs_injective`). Three short sections are independent of this:
composita and Galois closures, ramification in a Galois extension, and the absolute value of a prime
as a `Valuation` (`realValuation`).

Reference: Neukirch, Algebraic Number Theory, 1999.
-/

open Module Function Real IsDedekindDomain NumberField

/-! ### Composita and Galois closures

The last two lemmas here provide the field over which the Castelnuovo–Severi inequality for primes
is applied (`New.Zeta`): it must be Galois over `ℚ` and contain `√-1`. -/

/-- Two number fields over a common subfield embed compatibly in a third. -/
theorem NumberField.exists_compositum {F E L : Type} [Field F] [Field E] [Field L] [NumberField F]
    [NumberField E] [NumberField L] (a : F →+* E) (b : F →+* L) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (i : E →+* M) (j : L →+* M),
      i.comp a = j.comp b := by
  algebraize [a, b]
  -- Take a residue field of the tensor product.
  obtain ⟨𝔪, _⟩ := Ideal.exists_maximal (TensorProduct F E L)
  let M := TensorProduct F E L ⧸ 𝔪
  let : Field M := Ideal.Quotient.field 𝔪
  let j : L →ₐ[F] M := (Ideal.Quotient.mkₐ F 𝔪).comp Algebra.TensorProduct.includeRight
  exact ⟨M, _, .of_module_finite E M, algebraMap E M, j, j.comp_algebraMap.symm⟩

open IntermediateField in
/-- Each element of the algebraic closure of a number field `L` lies in a finite extension of `L`
that is Galois over the subfield `K`. -/
theorem NumberField.exists_isGalois_mem (K : Type*) {L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (s : AlgebraicClosure L) :
    ∃ (M : IntermediateField L (AlgebraicClosure L)) (_ : NumberField M), IsGalois K M ∧ s ∈ M := by
  -- Take the normal closure `N` of `L(s)` over `K`, as a field over `L`.
  have := Module.Finite.trans (R := K) L L⟮s⟯
  have := IsAlgClosure.ofAlgebraic K L (AlgebraicClosure L)
  let N := normalClosure K L⟮s⟯ (AlgebraicClosure L)
  have le : L⟮s⟯.restrictScalars K ≤ N := le_normalClosure _
  exact ⟨N.toSubfield.toIntermediateField fun x => le (L⟮s⟯.algebraMap_mem x),
    .of_module_finite K N, inferInstanceAs (IsGalois K N), le (mem_adjoin_simple_self L s)⟩

/-- Every number field embeds in a Galois number field with a square root of `-1`. -/
theorem NumberField.exists_isGalois_isSquare (K : Type) [Field K] [NumberField K] :
    ∃ (N : Type) (_ : Field N) (_ : NumberField N),
      IsGalois ℚ N ∧ Fact (IsSquare (-1 : N)) ∧ Nonempty (K →+* N) := by
  obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : AlgebraicClosure K)
  obtain ⟨N, _, galois, mem⟩ := exists_isGalois_mem ℚ i
  exact ⟨N, _, ‹_›, galois, ⟨⟨i, mem⟩, Subtype.ext hi⟩, ⟨algebraMap K N⟩⟩

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-! ### Primes as valuation subrings -/

namespace ValuationSubring

variable {Ω : Type*} [Field Ω] {O : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 K)}

/-- **Ostrowski's theorem** for valuation rings. Let `φ` embed the number field `K` in `Ω`. A
valuation ring of `Ω` that does not contain all of `K` meets it in the valuation ring of a prime. -/
theorem exists_comap_eq_valuationRing {φ : K →+* Ω} {x : K} (notMem : φ x ∉ O) :
    ∃ v : HeightOneSpectrum (𝓞 K), O.comap φ = v.valuationRing :=
  (O.comap φ).exists_eq_valuationSubring_adic (fun top ↦ notMem (top.ge trivial)) fun a ↦
    O.map_mem_of_isIntegral φ (by simp) a.isIntegral_coe

variable [Algebra K Ω]

/-- A valuation ring above the prime `v` contains an element of `K` if and only if this has no pole
at `v`. -/
theorem LiesOver.algebraMap_mem_iff_ord_nonneg (hO : O.LiesOver v.valuationRing) {x : K} :
    algebraMap K Ω x ∈ O ↔ 0 ≤ v.ord x :=
  (SetLike.ext_iff.1 hO x).trans v.ord_nonneg_iff.symm

/-- A natural number is a unit of a valuation ring above the prime `v` if and only if it is not
divisible by the residue characteristic of `v`. -/
theorem LiesOver.valuation_natCast_eq_one_iff (hO : O.LiesOver v.valuationRing) {m : ℕ} :
    O.valuation m = 1 ↔ ¬v.p ∣ m := by
  rw [← map_natCast (algebraMap K Ω), hO.valuation_algebraMap_eq_one_iff,
    v.valuation_natCast_eq_one_iff]

/-- The residue characteristic of `v` lies in the maximal ideal of a valuation ring above `v`. -/
theorem LiesOver.valuation_p_lt_one (hO : O.LiesOver v.valuationRing) :
    O.valuation v.p < 1 :=
  (O.valuation_le_one v.p).lt_of_ne (by simp [hO.valuation_natCast_eq_one_iff])

variable [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]

/-- A valuation above `v` is less than `1` at the residue characteristic of `v`. -/
theorem LiesOver.map_p_lt_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {u : Valuation Ω Γ}
    (above : u.valuationSubring.LiesOver v.valuationRing) : u v.p < 1 :=
  u.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.2 above.valuation_p_lt_one

/-- A valuation ring above a prime `w` of `L` lies above the prime of `K` below `w`. -/
theorem LiesOver.under {w : HeightOneSpectrum (𝓞 L)} (hO : O.LiesOver w.valuationRing) :
    O.LiesOver (w.under (𝓞 K)).valuationRing := by
  rw [LiesOver, IsScalarTower.algebraMap_eq K L, ← O.comap_comap, hO]
  ext
  simp [← Place.abs_finite_le_one_iff]

variable (L) in
/-- A valuation ring above a prime `v` of `K` lies above a prime of `L` over `v`. -/
theorem LiesOver.exists_under_eq (hO : O.LiesOver v.valuationRing) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 K) = v ∧ O.LiesOver w.valuationRing := by
  obtain ⟨t, -, pole⟩ := v.exists_ord_eq K (-1)
  have notMem : algebraMap L Ω (algebraMap K L t) ∉ O := by
    simp [← IsScalarTower.algebraMap_apply, hO.algebraMap_mem_iff_ord_nonneg, pole]
  obtain ⟨w, hw⟩ := O.exists_comap_eq_valuationRing notMem
  have below : O.LiesOver (w.under (𝓞 K)).valuationRing := .under hw
  exact ⟨w, HeightOneSpectrum.valuationSubring_valuation_injective K (below.symm.trans hO), hw⟩

end ValuationSubring

namespace IsDedekindDomain.HeightOneSpectrum

variable [Algebra K L]

/-- An element of `K` is a unit at a prime `w` of `L` if and only if it is a unit at the prime below
`w`. -/
theorem valuation_algebraMap_eq_one_iff (w : HeightOneSpectrum (𝓞 L)) {x : K} :
    w.valuation L (algebraMap K L x) = 1 ↔ (w.under (𝓞 K)).valuation K x = 1 := by
  simp [← Place.abs_finite_eq_one_iff]

/-! ### Ramification in a Galois extension -/

variable (K) in
/-- In a Galois extension with group `G` the order of the inertia group is the ramification
index. -/
theorem card_inertia (G : Type*) [Group G] [Finite G] [MulSemiringAction G L]
    [IsGaloisGroup G K L] (w : HeightOneSpectrum (𝓞 L)) :
    Nat.card (w.asIdeal.inertia G) = w.asIdeal.ramificationIdx (𝓞 K) := by
  rw [Ideal.card_inertia_eq_ramificationIdxIn (w.asIdeal.under (𝓞 K)),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal G]

/-- In a Galois extension the ramification index divides the degree. -/
theorem ramificationIdx_dvd_finrank [IsGalois K L] (w : HeightOneSpectrum (𝓞 L)) :
    w.asIdeal.ramificationIdx (𝓞 K) ∣ finrank K L := by
  rw [← card_inertia K Gal(L/K), ← IsGalois.card_aut_eq_finrank]
  exact Subgroup.card_subgroup_dvd_card _

end IsDedekindDomain.HeightOneSpectrum

/-! ### Places as absolute values -/

namespace NumberField.Place

/-- A place is determined by its open unit ball. -/
theorem eq_of_abs_lt_one_iff {v w : Place K} (ball_eq : ∀ x, v.abs x < 1 ↔ w.abs x < 1) :
    v = w := by
  -- The ball of an infinite place contains `1 / 2`, that of a prime does not.
  have half (u : InfinitePlace K) (p : HeightOneSpectrum (𝓞 K)) :
      ¬((infinite u).abs 2⁻¹ < 1 ↔ (finite p).abs 2⁻¹ < 1) := by
    simpa [← u.norm_embedding_eq, map_ofNat, two_inv_lt_one, one_le_inv₀] using
      (finite p).abs.natCast_le_pow_arch 2
  obtain v | v := v <;> obtain w | w := w
  · exact congrArg infinite
      (InfinitePlace.eq_iff_isEquiv.2 (AbsoluteValue.isEquiv_iff_lt_one_iff.2 ball_eq))
  · exact absurd (ball_eq _) (half v w)
  · exact absurd (ball_eq _).symm (half w v)
  · exact congrArg finite <| HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := K) <|
      Valuation.isEquiv_iff_val_lt_one.2 (by simp [← abs_finite_lt_one_iff, ball_eq])

/-- Distinct places have distinct absolute values. -/
theorem abs_injective : Injective (Place.abs : Place K → AbsoluteValue K ℝ) :=
  fun _ _ eq ↦ eq_of_abs_lt_one_iff fun _ ↦ by rw [eq]

/-- Restriction of places is transitive. -/
theorem under_under {F : Type*} [Field F] [NumberField F] [Algebra F K] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] (w : Place L) : (w.under K).under F = w.under F :=
  abs_injective <| AbsoluteValue.ext fun x ↦ by
    simp only [← abs_algebraMap, ← IsScalarTower.algebraMap_apply]

end NumberField.Place

/-! ### The real valuation of a prime -/

namespace IsDedekindDomain.HeightOneSpectrum

open scoped NNReal

variable (w : HeightOneSpectrum (𝓞 K))

/-- The absolute value `Place.abs` of the prime `w`, which extends the `p`-adic one of `ℚ`, as a
valuation with values in `ℝ≥0`. In this form the lemmas on valued fields apply to it. -/
noncomputable def realValuation : Valuation K ℝ≥0 :=
  (Place.finite w).abs.toValuation (Place.isNonarchimedean_abs_finite w)

theorem valuationSubring_realValuation : w.realValuation.valuationSubring = w.valuationRing :=
  SetLike.ext fun _ ↦ Place.abs_finite_le_one_iff w

end IsDedekindDomain.HeightOneSpectrum
