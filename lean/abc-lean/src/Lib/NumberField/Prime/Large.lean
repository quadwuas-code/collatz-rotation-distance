import Lib.Field.Embedding
import Lib.NumberField.Prime.PadicPoint
import Lib.NumberField.Prime.Weight
import Lib.Polynomial.Divisibility.FractionField
import Lib.Polynomial.Roots.Hensel
import Lib.Valuation.Congruence

/-!
# Large primes of degree one

This file shows that a number field `F` has unramified primes of degree one over arbitrarily large
rational primes `p` (`PadicIntPoint.exists_lt_p`). Such a prime, with its ring map `𝓞 F → ℤ_[p]`, is
called a `ℤ_p`-point (`PadicIntPoint`).

The values of a nonconstant integer polynomial have infinitely many prime factors (Schur). If the
polynomial is separable, its root modulo a large such prime is simple and lifts by Hensel's lemma;
apply this to the minimal polynomial of a generator of `F`. The folders `New.Lift`,
`New.WittVanishing` and `New.Zeta` use these results to choose an auxiliary prime.

For each prime `𝔭` over `p` fix a ring map `𝓞 F → 𝔽̄_p` with kernel `𝔭`
(`HeightOneSpectrum.toResidue`). Distinct integers of `F` stay distinct modulo all but finitely many
primes (`HeightOneSpectrum.eventually_eq_of_toResidue_eq`).

Reference: Schur, Über die Existenz unendlich vieler Primzahlen in einigen speziellen arithmetischen
Progressionen, 1912; Hensel's lemma.
-/

open NumberField Polynomial
open scoped Nat

/-- **Schur's theorem**: the values of a nonconstant integer polynomial at the integers have
infinitely many prime factors. -/
theorem Polynomial.infinite_setOf_prime_dvd_eval {f : ℤ[X]} (hf : f.natDegree ≠ 0) :
    {p : ℕ | p.Prime ∧ ∃ r, (p : ℤ) ∣ f.eval r}.Infinite := by
  -- Find a prime factor above a given `N`. If `a = f(b) ≠ 0`, then
  -- `f(b + a N! m) = a (1 + N! k)`, and this is not `± a` for all `m`.
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  have finite (a : ℤ) : {r | (f ^ 2 - C a).IsRoot r}.Finite := finite_setOfPred_isRoot fun zero ↦ by
    simpa [-eq_intCast, hf] using congr(($zero).natDegree)
  obtain ⟨b, ne_zero⟩ : ∃ b, f.eval b ≠ 0 := by simpa using (finite 0).exists_notMem
  set a := f.eval b
  obtain ⟨m, ne⟩ : ∃ m, f.eval (b + a * N ! * m) ^ 2 ≠ a ^ 2 := by
    simpa [sub_eq_zero] using ((finite (a ^ 2)).preimage (f := (b + a * N ! * ·))
      fun _ _ _ _ ↦ by simp [ne_zero, N.factorial_ne_zero]).exists_notMem
  obtain ⟨k, hk⟩ := sub_dvd_eval_sub (b + a * N ! * m) b f
  have factor : f.eval (b + a * N ! * m) = a * (1 + N ! * (m * k)) := by linear_combination hk
  have ne_one : (1 + N ! * (m * k)).natAbs ≠ 1 := fun one ↦ ne <| by
    rw [factor, mul_pow, Int.isUnit_sq (Int.isUnit_iff_natAbs_eq.2 one), mul_one]
  -- As in Euclid's proof, a prime factor of the second factor does not divide `N!`.
  obtain ⟨p, prime, dvd⟩ := Nat.exists_prime_and_dvd ne_one
  rw [← Int.natCast_dvd] at dvd
  refine ⟨p, ⟨prime, _, (dvd.mul_left a).trans factor.symm.dvd⟩, not_le.1 fun le ↦ ?_⟩
  have dvd_factorial : (p : ℤ) ∣ N ! := mod_cast prime.dvd_factorial.2 le
  exact prime.not_dvd_one (mod_cast (dvd_add_left (dvd_factorial.mul_right _)).1 dvd)

/-- A nonconstant rational polynomial without multiple roots has a root in `ℚ_[p]` for infinitely
many primes `p`. -/
theorem Polynomial.Separable.infinite_setOf_padic_root {P : ℚ[X]} (separable : P.Separable)
    (hP : P.natDegree ≠ 0) :
    {p : ℕ | ∃ (_ : Fact p.Prime) (z : ℚ_[p]), aeval z P = 0}.Infinite := by
  -- Let `f` be an integral multiple of `P`. Take the prime factors of values `f(r)` that exceed a
  -- nonzero constant `δ = g f + h f'`.
  obtain ⟨f, -, degree_eq, c, -, rfl⟩ := exists_isPrimitive_eq_C_mul separable.ne_zero
  replace separable := separable.of_mul_right
  rw [separable_def, derivative_map] at separable
  obtain ⟨δ, δ_ne, g, h, bezout⟩ := exists_mul_add_mul_eq_C_of_isCoprime separable
  refine ((infinite_setOf_prime_dvd_eval (degree_eq.trans_ne hP)).sdiff
    (Set.finite_le_nat δ.natAbs)).mono ?_
  rintro p ⟨⟨prime, r, dvd⟩, large⟩
  have simple : ¬ (p : ℤ) ∣ f.derivative.eval r := fun dvd' ↦ large <| by
    refine Int.natAbs_le_of_dvd_ne_zero (m := p) ?_ δ_ne
    rw [← eval_C (x := r) (a := δ), ← bezout, eval_add, eval_mul, eval_mul]
    exact (dvd.mul_left _).add (dvd'.mul_left _)
  -- By Hensel's lemma the simple root `r` lifts.
  have := Fact.mk prime
  obtain ⟨z, root⟩ := exists_padic_root dvd simple
  exact ⟨this, z, by rw [map_mul, aeval_map_algebraMap, root, mul_zero]⟩

/-- A number field has an unramified prime of degree one, that is, a ring map `𝓞 F → ℤ_[p]`, over
some prime `p` above any given bound `N`. -/
theorem PadicIntPoint.exists_lt_p (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    ∃ v : PadicIntPoint F, N < v.p := by
  -- Send a generator of `F` to a root of its minimal polynomial.
  let B := Field.powerBasisOfFiniteOfSeparable ℚ F
  obtain ⟨p, ⟨_, z, root⟩, large⟩ :=
    ((Algebra.IsSeparable.isSeparable ℚ B.gen).infinite_setOf_padic_root
      (minpoly.natDegree_pos B.isIntegral_gen).ne').exists_gt N
  let e : F →ₐ[ℚ] ℚ_[p] := B.lift z root
  have integral (y : 𝓞 F) : ‖e y‖ ≤ 1 :=
    NormedField.valuation.le_one_of_isIntegral (y.isIntegral_coe.map (e.restrictScalars ℤ))
  obtain ⟨v, rfl⟩ :=
    exists_p_eq ((e.toRingHom.comp (algebraMap _ F)).codRestrict (PadicInt.subring p) integral)
  exact ⟨v, large⟩

/-- One can take limits over the `ℤ_p`-points as `p` tends to infinity. -/
instance (F : Type*) [Field F] [NumberField F] :
    (Filter.atTop.comap fun v : PadicIntPoint F ↦ v.p).NeBot :=
  (Filter.atTop_basis_Ioi.comap _).neBot_iff.2 fun _ ↦ PadicIntPoint.exists_lt_p F _

/-! ### Residues in the algebraic closure of `𝔽_p` -/

open IsDedekindDomain

noncomputable section

variable {F : Type} [Field F] [NumberField F]

namespace IsDedekindDomain.HeightOneSpectrum

variable (𝔭 : HeightOneSpectrum (𝓞 F))

/-- The residue of an integer at the prime `𝔭` over `p`, in the algebraic closure of `𝔽_p`. An
embedding of the residue field is fixed once and for all. -/
def toResidue : 𝓞 F →+* 𝔽̄_[𝔭.p] :=
  letI := ZMod.algebra (𝓞 F ⧸ 𝔭.asIdeal) 𝔭.p
  (IsAlgClosed.lift (R := ZMod 𝔭.p)).toRingHom.comp (Ideal.Quotient.mk 𝔭.asIdeal)

/-- The kernel of the residue map is the prime. -/
theorem ker_toResidue : RingHom.ker 𝔭.toResidue = 𝔭.asIdeal :=
  letI := Ideal.Quotient.field 𝔭.asIdeal
  (RingHom.ker_comp_of_injective _ (RingHom.injective _)).trans Ideal.mk_ker

/-! ### Almost all primes -/

open Filter

omit [NumberField F] in
/-- A property of all but finitely many primes holds for all primes over all large `p`. -/
theorem comap_p_atTop_le : atTop.comap (p (K := F)) ≤ cofinite :=
  (comap_mono atTop_le_cofinite).trans (comap_cofinite_le _)

/-- The weight `log N(𝔭) / [F : ℚ]` tends to infinity, as finitely many primes have bounded norm. -/
theorem tendsto_normalizedLogNorm : Tendsto (normalizedLogNorm (K := F)) cofinite atTop :=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    ((northcott_iff_tendsto _).1 inferInstance))).atTop_div_const (mod_cast Module.finrank_pos)

/-- Distinct integers stay distinct modulo almost all primes. -/
theorem eventually_eq_of_toResidue_eq (x y : 𝓞 F) :
    ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in cofinite, 𝔭.toResidue x = 𝔭.toResidue y → x = y := by
  obtain rfl | ne := eq_or_ne x y
  · simp
  · simpa [← RingHom.sub_mem_ker_iff, ker_toResidue, ne] using eventually_notMem (sub_ne_zero.2 ne)

end IsDedekindDomain.HeightOneSpectrum

/-! ### Points over `ℤ_[p]` -/

namespace PadicIntPoint

variable (v : PadicIntPoint F)

/-- For `n ≠ 0` the residue modulo `p ^ n` of an integer at `v` reduces modulo `p` to its residue
in `𝔽̄_p`. -/
theorem cast_toZModPow {n : ℕ} [NeZero n] (s : 𝓞 F) : (v.toZModPow n s).cast = v.toResidue s := by
  -- The integer `s` is congruent to its remainder modulo `v ^ n`, hence modulo `v`.
  have congr : s - (v.toZModPow n s).val ∈ v.asIdeal ^ n := by simp [← ker_toZModPow]
  rw [← ZMod.natCast_val, ← map_natCast v.toResidue, eq_comm, ← RingHom.sub_mem_ker_iff,
    v.ker_toResidue]
  exact Ideal.pow_le_self (NeZero.ne n) congr

end PadicIntPoint
