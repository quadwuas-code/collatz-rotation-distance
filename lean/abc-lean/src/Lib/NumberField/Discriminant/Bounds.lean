import Lib.NumberField.Prime.CoprimeIntegers
import Lib.NumberField.Discriminant.Different

/-!
# Bounds for the discriminant in terms of ramification

This file bounds the discriminant of an extension `L / K` of number fields by its degree and its
ramified primes. Write `δ_K = log |D_K| / [K : ℚ]` (`log_rootDiscr`), and
`N(S) = (∑ v ∈ S, log N(v)) / [K : ℚ]` for a finite set of primes (`truncatedCount`). If `L / K` is
unramified outside `S` (`IsUnramifiedOutside`), then `δ_L ≤ δ_K + N(S) + 6 [L : K]`
(`IsUnramifiedOutside.log_rootDiscr_le`). The proof sums over the primes a weak form of Hensel's
bound, by which the exponent of the different is at most `e - 1` plus a wild term. For `K = ℚ` and
the primes dividing `N ≠ 0` (`primesDividing`), a field of degree `n` has `δ ≤ log N + 6 n`, which
is stated in the weaker form `|D| ≤ (N 3 ^ (6 n)) ^ n` (`IsUnramifiedOutside.natAbs_discr_le`).
These bounds control discriminant terms in `New.Corollaries` and `New.Abelian`.

Reference: Serre, Quelques applications du théorème de densité de Chebotarev, 1981, §1, Prop 1-6
(Prop 1 due to Hensel); Dedekind 1882.
-/

open Module Function Real IsDedekindDomain

namespace NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-! ### The relative discriminant and the ramification indices -/

section Relative

variable [Algebra K L] (K L)

@[fun_prop] theorem hasFiniteSupport_ramificationIdx_sub_one :
    HasFiniteSupport fun w : HeightOneSpectrum (𝓞 L) ↦
      (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) - 1 := by
  -- A ramified prime divides the different.
  refine (Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 K))).subset fun w ramified ↦
    dvd_differentIdeal_iff.2 ?_
  simpa [sub_eq_zero, Ideal.ramificationIdx_eq_one_iff] using ramified

/-- **A weak form of Hensel's bound**, averaged. The logarithmic root discriminant of `L` exceeds
that of `K` by at most `(∑ w, (e_w - 1) log N(w)) / [L : ℚ] + 6 [L : K]`, where `e_w` is the
ramification index over `K`. The last term accounts for wild ramification; `6` rounds up the
constant in Mathlib's form `ψ(x) ≤ (log 4 + 4) x` of Chebyshev's bound. -/
theorem log_rootDiscr_le_add_primeAverage : log (rootDiscr L) ≤ log (rootDiscr K) +
    primeAverage (fun w : HeightOneSpectrum (𝓞 L) ↦ (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) - 1) +
      6 * finrank K L := by
  -- Average the local inequality `d ≤ e - 1 + ord m`, where `m = lcm (1, …, [L : K])`.
  let m := (finrank K L).lcmUpto
  have hensel (w : HeightOneSpectrum (𝓞 L)) :
      (w.differentExponent K : ℝ) ≤ w.asIdeal.ramificationIdx (𝓞 K) - 1 + w.ord (m : L) := by
    simpa using (Int.cast_le (R := ℝ)).2 w.differentExponent_le_add_ord_lcmUpto
  have chebyshev : log m ≤ 6 * finrank K L := by
    grw [← Chebyshev.psi_eq_log_lcmUpto, Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _),
      log_four_eq, log_le_sub_one_of_pos two_pos]
    norm_num
  grw [log_rootDiscr_eq_add_primeAverage K L, primeAverage_mono hensel, primeAverage_add,
    primeAverage_ord_natCast, chebyshev, add_assoc]

/-- The extension `L / K` is *unramified outside* the set `S` of primes of `K`: the primes of `L`
that do not lie above `S` have ramification index one over `K`. For example, `ℚ(√a) / ℚ` is
unramified outside the primes dividing `2 a`. -/
def IsUnramifiedOutside (S : Set (HeightOneSpectrum (𝓞 K))) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 K) ∉ S → w.asIdeal.ramificationIdx (𝓞 K) = 1

variable {K L} {N : ℕ} {S S' : Set (HeightOneSpectrum (𝓞 K))}

omit [NumberField K] [NumberField L] in
/-- More primes may be allowed to ramify. -/
theorem IsUnramifiedOutside.mono (h : IsUnramifiedOutside K L S) (le : S ⊆ S') :
    IsUnramifiedOutside K L S' :=
  fun w hw ↦ h w (mt (le ·) hw)

/-- If `L / K` is unramified outside a finite set `S` of primes, then the logarithmic root
discriminant grows by at most `(∑ v ∈ S, log N(v)) / [K : ℚ] + 6 [L : K]`. The last term accounts
for wild ramification. -/
theorem IsUnramifiedOutside.log_rootDiscr_le (unramified : IsUnramifiedOutside K L S)
    (hS : S.Finite) :
    log (rootDiscr L) ≤ log (rootDiscr K) + truncatedCount S + 6 * finrank K L := by
  -- Above `S` use `e - 1 ≤ e`; elsewhere `e - 1 = 0`.
  have finite : (S.indicator fun _ ↦ (1 : ℝ)).HasFiniteSupport :=
    hS.subset Set.support_indicator_subset
  have tame_le : primeAverage (fun w : HeightOneSpectrum (𝓞 L) ↦
      (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) - 1) ≤ truncatedCount S := by
    rw [truncatedCount_eq_primeAverage, ← primeAverage_under L finite]
    refine primeAverage_mono (fun w ↦ ?_) (hb := .fun_mul_right _ (finite_preimage_under L finite))
    by_cases mem : w.under (𝓞 K) ∈ S
    · simp [mem]
    · simp [mem, unramified w mem]
  grw [log_rootDiscr_le_add_primeAverage K L, tame_le]

/-- The Minkowski-type constant of an extension with little ramification. Wild ramification costs
`6 [L : ℚ]`, and the degree term of the constant `8 [L : ℚ]`. -/
theorem IsUnramifiedOutside.logDegreeRootDiscr_le (unramified : IsUnramifiedOutside K L S)
    (hS : S.Finite) :
    logDegreeRootDiscr L ≤ truncatedCount S + log (rootDiscr K) + 14 * finrank ℚ L := by
  grw [logDegreeRootDiscr, one_add_log_finrank_le, unramified.log_rootDiscr_le hS,
    finrank_top_le_finrank_of_isScalarTower ℚ K L]
  linarith

/-- **The error term in an extension with little ramification.** Let `L / K` have degree `n` and be
unramified outside `S` and the primes dividing `N ≠ 0`. The error term
`(1 + log d) ^ B + log |disc| / d` of `L`, where `d` is the degree over `ℚ`, is at most
`n ^ B + N + 6 n + 1` times the sum of that of `K` and the count of `S`. -/
theorem IsUnramifiedOutside.degreeDiscrError_le
    (unramified : IsUnramifiedOutside K L (S ∪ primesDividing K N)) (hS : S.Finite) (hN : N ≠ 0)
    (B : ℕ) : degreeDiscrError L B ≤
      (finrank K L ^ B + N + 6 * finrank K L + 1) * (truncatedCount S + degreeDiscrError K B) := by
  -- For the degree `d` of `K` we have `1 + log (d n) ≤ n (1 + log d)`.
  set n := (finrank K L : ℝ)
  set A := 1 + log (finrank ℚ K)
  have one_le : 1 ≤ n := Nat.one_le_cast.2 finrank_pos
  have log_le : 1 + log (finrank ℚ L) ≤ n * A := by
    grw [← finrank_mul_finrank ℚ K L, Nat.cast_mul,
      log_mul (mod_cast finrank_pos.ne') (by positivity),
      log_le_sub_one_of_pos (x := n) (by positivity)]
    nlinarith [one_le_one_add_log_finrank K]
  -- The primes of `N` add at most `log N ≤ N` to the count of `S`.
  have finite := hS.union (finite_setOf_p_dvd hN)
  have count_le : truncatedCount (S ∪ primesDividing K N) ≤ truncatedCount S + N := by
    grw [truncatedCount_union_le finite, truncatedCount_primesDividing_le hN,
      log_le_self N.cast_nonneg]
  -- So the root discriminant grows by at most the count of `S` and `N + 6 n`. The sum `H` on the
  -- right bounds `A ^ B`, the terms `Δ` of `K` and `S`, and `1`.
  set H := truncatedCount S + degreeDiscrError K B
  let Δ := log (rootDiscr K) + truncatedCount S
  obtain ⟨pow_le, discr_le, one_le_H⟩ : A ^ B ≤ H ∧ Δ ≤ H ∧ 1 ≤ H := by
    have one_le_pow : 1 ≤ A ^ B := one_le_pow₀ (one_le_one_add_log_finrank K)
    grind [degreeDiscrError, truncatedCount_nonneg, log_rootDiscr_nonneg]
  calc degreeDiscrError L B ≤ n ^ B * A ^ B + (Δ + N + 6 * n) := by
        grw [degreeDiscrError, log_le, mul_pow, unramified.log_rootDiscr_le finite, count_le,
          ← add_assoc (log _)]
    _ ≤ _ := by linear_combination n ^ B * pow_le + discr_le + (N + 6 * n) * one_le_H

end Relative

/-! ### Fields that are unramified over `ℚ` outside an integer -/

variable {N : ℕ}

/-- A prime that does not divide the discriminant is unramified (half of Dedekind's discriminant
theorem). -/
theorem ramificationIdx_eq_one_of_not_dvd_discr {v : HeightOneSpectrum (𝓞 K)}
    (not_dvd : ¬(v.p : ℤ) ∣ discr K) : v.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
  -- Mathlib has the theorem over `ℤ`; unramified over `ℤ` implies unramified over `𝓞 ℚ`.
  have unramified : Algebra.IsUnramifiedAt ℤ v.asIdeal :=
    (not_dvd_discr_iff_forall_mem K (𝓞 K) (Nat.prime_iff_prime_int.1 v.prime_p)).1
      not_dvd _ _ (by simp [v.natCast_mem_iff])
  exact Ideal.ramificationIdx_eq_one_iff.2 (.of_restrictScalars ℤ _)

/-- A number field is unramified outside the primes dividing its discriminant. -/
theorem isUnramifiedOutside_discr :
    IsUnramifiedOutside ℚ K (primesDividing ℚ (discr K).natAbs) := fun _ off ↦
  ramificationIdx_eq_one_of_not_dvd_discr (by simpa [Int.natCast_dvd] using off)

/-- At a prime over `p` with ramification index `e`, the exponent of the different of `K / ℚ` is at
most `e (1 + log_p [K : ℚ])`. -/
theorem differentExponent_le_ramificationIdx_mul (v : HeightOneSpectrum (𝓞 K)) :
    v.differentExponent ℚ ≤
      v.asIdeal.ramificationIdx (𝓞 ℚ) * (1 + Nat.log v.p (finrank ℚ K)) := by
  have hensel := v.differentExponent_le_add_ord_lcmUpto (K := ℚ)
  rw [v.ord_natCast, Nat.factorization_lcmUpto _ v.prime_p] at hensel
  linarith

/-- A field of degree `n` that is unramified outside `N ≠ 0` has `|D| ≤ (N 3 ^ (6 n)) ^ n`. The base
`3` rounds up `e`. -/
theorem IsUnramifiedOutside.natAbs_discr_le (h : IsUnramifiedOutside ℚ K (primesDividing ℚ N))
    (hN : N ≠ 0) : (discr K).natAbs ≤ (N * 3 ^ (6 * finrank ℚ K)) ^ finrank ℚ K := by
  -- Take exponentials in `log |D| ≤ n (log N + 6 n)`.
  have log_le : log (rootDiscr K) ≤ log N + 6 * finrank ℚ K := by
    grw [← truncatedCount_primesDividing_le (K := ℚ) hN]
    simpa using h.log_rootDiscr_le (finite_setOf_p_dvd hN)
  rify
  grw [le_exp_log |_|, ← finrank_mul_log_rootDiscr, log_le, ← exp_one_lt_three]
  simp [exp_nat_mul, exp_add, exp_log, hN.pos]

end NumberField
