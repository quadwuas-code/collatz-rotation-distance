import Lib.Valuation.AbsoluteValue.Basic
import Lib.Valuation.Place.Conjugate
import Lib.Valuation.Gauss.Family

/-!
# Extensions of real valuations

This file proves that a *real valuation* (one with values in `ℝ≥0`) of a field `L` extends to a real
valuation of every field extension `K` (`FunctionField.exists_valuation_comap_eq`).

A valuation with archimedean value group is equivalent to a real one (Hölder's theorem,
`Valuation.exists_isEquiv_real`). This applies to a valuation ring above a real valuation if each of
its values has a power that is a value of the base. Such a ring is obtained by making a
transcendence basis a *Gauss family*: each polynomial in the basis has the value of its largest
coefficient (`IsTranscendenceBasis.exists_isGaussFamily`). The extensions are used for Gauss points
of curves and of abelian varieties, and for sections of b-divisors.

Reference: Bourbaki, Commutative Algebra, 1972, ch. VI; Engler, Prestel, Valued Fields, 2005,
chapter Extension of Valuations.
-/

open scoped NNReal

namespace FunctionField

universe u

variable {L K : Type*} [Field L] [Field K] [Algebra L K]

/-- Let `u` be a real valuation of `L`, and `O` a valuation ring of `K` that meets `L` in the
valuation ring of `u`. If every value of `O` has a positive power that is the value of an element of
`L`, then `O` is the valuation ring of a real valuation of `K` that extends `u`. -/
theorem exists_valuation_comap_eq_and_valuationSubring_eq (u : Valuation L ℝ≥0)
    (O : ValuationSubring K)
    (powers : ∀ x, ∃ n : ℕ, 0 < n ∧ ∃ c : L, O.valuation x ^ n = O.valuation (algebraMap L K c))
    (above : O.LiesOver u.valuationSubring) :
    ∃ v : Valuation K ℝ≥0, v.comap (algebraMap L K) = u ∧ v.valuationSubring = O := by
  -- The ring `O` has rank at most one. For powers of `x` and `y` have the values of constants `c`
  -- and `d`, and a power of `d` exceeds `c`.
  have below := above.comap_isEquiv
  have : MulArchimedean O.ValueGroup := by
    refine ⟨O.valuation_surjective.forall₂.2 fun x y large ↦ ?_⟩
    obtain ⟨m, hm, c, hc⟩ := powers x
    obtain ⟨n, hn, d, hd⟩ := powers y
    have one_lt : 1 < u d := below.one_lt_iff_one_lt.1 ((one_lt_pow₀ large hn.ne').trans_eq hd)
    obtain ⟨e, le : u c ≤ u d ^ e⟩ := MulArchimedean.arch _ one_lt
    refine ⟨n * e, le_of_pow_le_pow_left₀ hm.ne' zero_le ?_⟩
    calc O.valuation x ^ m ≤ O.valuation (algebraMap L K (d ^ e)) :=
          hc.trans_le ((below ..).2 (by simpa))
      _ = O.valuation y ^ (n * e) := by simp [pow_mul, hd]
      _ ≤ _ := le_self_pow (one_le_pow₀ large.le) hm.ne'
  -- So `O` is the ring of a real valuation `w`, and a power of `w` extends `u`.
  obtain ⟨w, hw : w.IsEquiv O.valuation⟩ := O.valuation.exists_isEquiv_real
  obtain ⟨c, hc, power : (w.rpow hc).comap (algebraMap L K) = u⟩ :=
    ((hw.comap _).trans below).exists_rpow_eq
  have equiv : (w.rpow hc).IsEquiv O.valuation := (w.isEquiv_rpow hc).symm.trans hw
  exact ⟨w.rpow hc, power, by simpa using (Valuation.isEquiv_iff_valuationSubring ..).1 equiv⟩

/-! ### Real Gauss valuations -/

section Values

variable {ι Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {T : ι → K}
  (h : v.IsGaussFamily L T) (basis : IsTranscendenceBasis L T) (z : K)
include h basis

/-- If the transcendence basis `T` of `K` over `L` is a Gauss family, then a positive power of each
value on `K` is the value of an element of `L`. -/
theorem _root_.Valuation.IsGaussFamily.exists_pow_eq :
    ∃ n : ℕ, 0 < n ∧ ∃ c : L, v z ^ n = v (algebraMap L K c) := by
  obtain ⟨n, a, pos, -, ha⟩ :=
    v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic (basis.isAlgebraic_field.isAlgebraic z)
  obtain ⟨c, hc⟩ := h.exists_valuation_eq_valuation_algebraMap a.2
  exact ⟨n, pos, c, ha.trans hc⟩

/-- If the transcendence basis `T` of `K` over an algebraically closed field `L` is a Gauss family,
then each element of `K` has the value of an element of `L`. -/
theorem _root_.Valuation.IsGaussFamily.exists_map_eq_map_algebraMap [IsAlgClosed L] :
    ∃ c : L, v z = v (algebraMap L K c) := by
  obtain ⟨n, pos, c, hc⟩ := h.exists_pow_eq basis z
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c pos
  exact ⟨b, (pow_left_inj₀ zero_le zero_le pos.ne').1 (by simpa using hc)⟩

end Values

/-- For a transcendence basis `T` of `K` over `L`, every real valuation of `L` extends to a real
valuation of `K` for which `T` is a Gauss family: each polynomial in `T` over `L` has the value of
its largest coefficient. -/
theorem _root_.IsTranscendenceBasis.exists_isGaussFamily {ι : Type*} {T : ι → K}
    (hT : IsTranscendenceBasis L T) (u : Valuation L ℝ≥0) :
    ∃ v : Valuation K ℝ≥0, v.comap (algebraMap L K) = u ∧ v.IsGaussFamily L T := by
  -- Take a valuation ring `O` of `K` above that of `u`, with `T` as a Gauss family. It is real.
  obtain ⟨O, above, gauss⟩ := u.valuationSubring.exists_isGaussFamily hT.1
  obtain ⟨v, extension, rfl⟩ :=
    exists_valuation_comap_eq_and_valuationSubring_eq u O (gauss.exists_pow_eq hT) above
  exact ⟨v, extension, gauss.of_isEquiv v.isEquiv_valuation_valuationSubring.symm⟩

variable (K) in
/-- **A real valuation extends to a real valuation of every field extension.** -/
theorem exists_valuation_comap_eq (u : Valuation L ℝ≥0) :
    ∃ v : Valuation K ℝ≥0, v.comap (algebraMap L K) = u :=
  let ⟨_, basis⟩ := exists_isTranscendenceBasis L K
  (basis.exists_isGaussFamily u).imp fun _ ↦ And.left

/-- For every index type `ι`, a real valuation of `L` extends to an algebraically closed field `Ω`
with a transcendence basis `X : ι → Ω` over `L`. Moreover `X` is a Gauss family: each polynomial in
`X` over `L` has the value of its largest coefficient. -/
theorem exists_isAlgClosed_isGaussFamily {L : Type u} [Field L] (u : Valuation L ℝ≥0) (ι : Type) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra L Ω) (W : Valuation Ω ℝ≥0)
      (X : ι → Ω),
      W.comap (algebraMap L Ω) = u ∧ W.IsGaussFamily L X ∧ IsTranscendenceBasis L X := by
  let N := FractionRing (MvPolynomial ι L)
  have : Algebra.IsAlgebraic (MvPolynomial ι L) N :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have basis := ((IsTranscendenceBasis.mvPolynomial ι L).algebraMap_comp (A := N)).algebraMap_comp
    (A := AlgebraicClosure N)
  obtain ⟨W, comap_eq, gauss⟩ := basis.exists_isGaussFamily u
  exact ⟨_, _, inferInstance, _, W, _, comap_eq, gauss, basis⟩

end FunctionField
