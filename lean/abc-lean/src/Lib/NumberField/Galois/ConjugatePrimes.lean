import Lib.NumberField.Order

/-!
# Conjugate primes

This file sets up the action of a group `G` of automorphisms of a number field `L` on the nonzero
primes of `𝓞 L`, in the form `HeightOneSpectrum (𝓞 L)`. The action preserves the norm
(`logNorm_smul`) and the residue characteristic of a prime, and the valuation of `g x` at `g w` is
that of `x` at `w` (`valuation_smul`). If `G` is the Galois group of `L / K`, it permutes
the primes above a given prime of `K` transitively (`exists_smul_eq_of_under_eq`). These facts are
used for Frobenius elements in `Lib.LFunction.Artin.Frobenius` and in class field theory.

Reference: Neukirch, Algebraic Number Theory, 1999, ch. I §9 (Hilbert's ramification theory).
-/

open IsDedekindDomain NumberField
open scoped Pointwise

/-- A group acting on a Dedekind domain permutes its primes. -/
instance IsDedekindDomain.HeightOneSpectrum.instMulAction {R G : Type*} [CommRing R]
    [IsDedekindDomain R] [Group G] [MulSemiringAction G R] : MulAction G (HeightOneSpectrum R) where
  smul g v := ⟨g • v.asIdeal, inferInstance, by simpa using (MulAction.injective g).ne v.ne_bot⟩
  one_smul v := HeightOneSpectrum.ext (one_smul G v.asIdeal)
  mul_smul g h v := HeightOneSpectrum.ext (mul_smul g h v.asIdeal)

namespace NumberField

variable {K L G : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [Group G]
  [MulSemiringAction G L] (g : G) (w : HeightOneSpectrum (𝓞 L))

theorem asIdeal_smul : (g • w).asIdeal = g • w.asIdeal := rfl

@[simp] theorem p_smul : (g • w).p = w.p := by
  simp [HeightOneSpectrum.p, Ideal.ringChar_quot, asIdeal_smul]

/-- Conjugate primes have the same absolute norm. -/
@[simp] theorem logNorm_smul : (g • w).logNorm = w.logNorm := by
  simp [HeightOneSpectrum.logNorm_eq_inertiaDeg_mul, asIdeal_smul, Ideal.inertiaDeg_smul]

/-- In a Galois extension `L / K` with group `G`, two primes of `L` above the same prime of `K` are
conjugate under `G`. -/
theorem exists_smul_eq_of_under_eq [Finite G] [IsGaloisGroup G K L] {w w' : HeightOneSpectrum (𝓞 L)}
    (eq : w.under (𝓞 K) = w'.under (𝓞 K)) : ∃ g : G, g • w = w' :=
  (Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) G w.asIdeal w'.asIdeal
    congr(($eq).asIdeal)).imp fun _ hg => HeightOneSpectrum.ext hg.symm

open HeightOneSpectrum in
/-- The valuation of `g x` at `g w` is that of `x` at `w`. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.valuation_smul (x : L) :
    (g • w).valuation L (g • x) = w.valuation L x := by
  -- The action on ideals is multiplicative, so it keeps the multiplicity of a prime in an integer
  -- `a`. Then pass to fractions.
  have integral (a : 𝓞 L) : (g • w).intValuation (g • a) = w.intValuation a := by
    obtain rfl | ha := eq_or_ne a 0
    · simp
    rw [intValuation_eq_exp_neg_multiplicity _ ha,
      intValuation_eq_exp_neg_multiplicity _ ((smul_ne_zero_iff_ne g).2 ha),
      ← multiplicity_map_eq (MulDistribMulAction.toMulEquiv _ g) (a := w.asIdeal)]
    simp [asIdeal_smul, Ideal.smul_closure]
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
  simp only [smul_div₀', map_div₀, ← algebraMap.smul', valuation_of_algebraMap, integral]

end NumberField
