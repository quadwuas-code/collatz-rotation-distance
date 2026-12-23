import Lib.NumberField.House.MeanLogNorm
import Lib.NumberField.Order

/-!
# Integers of given size that are prime to a given number

This file supplies auxiliary integers that avoid a finite set of primes. If `x ≥ 100` and
`log N ≤ x`, some integer in `(x, x ^ 2]` is prime to `N ≠ 0` (`Nat.exists_coprime_mem_Ioc`), since
by Chebyshev's bounds the product of the primes in this interval is larger than `N`. Such integers
serve as denominators in strong approximation and in `New.WittVanishing`. The rest of the file
compares the primes of a number field `K` with the rational primes below them
(`NumberField.exists_p_dvd_log_le`, `NumberField.primesAbove`).

Reference: Chebyshev, Mémoire sur les nombres premiers, 1852.
-/

open Module Real IsDedekindDomain Chebyshev

/-! ### Rational primes -/

/-- **Chebyshev's lower bound**, in a crude form: for `y ≥ 100` the sum of `log p` over the primes
`p ≤ y ^ 2` is at least `y ^ 2 / 10`. -/
theorem Chebyshev.sq_div_ten_le_theta {y : ℝ} (hy : 100 ≤ y) : y ^ 2 / 10 ≤ θ (y ^ 2) := by
  -- The main term is `y ^ 2 log 2` and the main error `4 y log y`. As `y ≤ (y / 7) ^ 2 / 2`, we
  -- have `log y ≤ y / 7`, and `log 2 - 4 / 7` exceeds `1 / 10`.
  have log_le : log y ≤ y / 7 := (log_le_iff_le_exp (by positivity)).2 <| by
    nlinarith [quadratic_le_exp_of_nonneg (x := y / 7) (by positivity)]
  have cube : y ^ 2 + 2 ≤ y ^ 3 := by nlinarith
  calc y ^ 2 / 10 ≤ (y ^ 2 - 1) * log 2 - 3 * log y - 2 * y * (2 * log y) := by
        nlinarith [log_two_gt_d9, log_two_lt_d9]
    _ ≤ θ (y ^ 2) := by
        grw [← theta_ge' (by nlinarith), cube, sqrt_sq (by linarith)]
        simp

/-- If `x ≥ 100` and `x ≥ log N`, then some natural number in `(x, x ^ 2]` is prime to `N ≠ 0`. -/
theorem Nat.exists_coprime_mem_Ioc {N : ℕ} (hN : N ≠ 0) {x : ℝ} (hx : 100 ≤ x)
    (small : Real.log N ≤ x) : ∃ n : ℕ, n.Coprime N ∧ (n : ℝ) ∈ Set.Ioc x (x ^ 2) := by
  -- Otherwise each prime up to `x ^ 2` divides `N` or is at most `x`, against Chebyshev's bounds.
  by_contra! none
  have dvd : primorial ⌊x ^ 2⌋₊ ∣ N * primorial ⌊x⌋₊ := by
    refine Finset.prod_primes_dvd _ (fun q hq ↦ (prime_of_mem_primesLE hq).prime) fun q hq ↦ ?_
    obtain ⟨le, prime⟩ := mem_primesLE.1 hq
    rw [prime.dvd_mul, prime.dvd_primorial_iff, le_floor_iff (by linarith), or_iff_not_imp_left]
    exact fun not_dvd ↦ le_of_not_gt fun lt ↦
      none q (prime.coprime_iff_not_dvd.2 not_dvd) ⟨lt, (le_floor_iff (sq_nonneg x)).1 le⟩
  have le_mul := calc x ^ 2 / 10
    _ ≤ θ (x ^ 2) := sq_div_ten_le_theta hx
    _ ≤ Real.log N + θ x := by
        grw [theta_eq_log_primorial, theta_eq_log_primorial, le_of_dvd ?_ dvd, cast_mul,
          log_mul] <;> simp [hN, pos_iff_ne_zero, primorial_ne_zero]
    _ ≤ x + (4 - 1) * x := by
        grw [small, theta_le_log4_mul_x (by linarith), log_le_sub_one_of_pos four_pos]
  -- So `x ^ 2 ≤ 40 x`.
  nlinarith

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Let the algebraic integer `M ≠ 0` have house at most `q`. If `x ≥ 100` and
`x ≥ [K : ℚ] log q`, then some natural number in `(x, x ^ 2]` is prime to `M`. -/
theorem exists_isCoprime_mem_Ioc {M : 𝓞 K} (hM : M ≠ 0) {q x : ℝ} (le : house (M : K) ≤ q)
    (hx : 100 ≤ x) (small : finrank ℚ K * log q ≤ x) :
    ∃ n : ℕ, IsCoprime (n : 𝓞 K) M ∧ (n : ℝ) ∈ Set.Ioc x (x ^ 2) := by
  -- It is enough to be prime to a multiple `N ≤ q ^ [K : ℚ]` of `M`.
  obtain ⟨N, pos, dvd, N_le⟩ : ∃ N : ℕ, 0 < N ∧ M ∣ N ∧ N ≤ q ^ finrank ℚ K :=
    exists_dvd_natCast_le_pow hM le
  have log_le : log N ≤ x := by grw [N_le, log_pow, small]
  obtain ⟨n, coprime, mem⟩ := Nat.exists_coprime_mem_Ioc pos.ne' hx log_le
  exact ⟨n, coprime.cast.of_isCoprime_of_dvd_right dvd, mem⟩

/-! ### Primes above a given prime -/

/-- The primes of a finite set `S` all divide one natural number `N ≠ 0` whose logarithm is at most
`∑_{v ∈ S} log N(v)`, which is `[K : ℚ]` times the truncated count of `S`. -/
theorem exists_p_dvd_log_le {S : Set (HeightOneSpectrum (𝓞 K))} (finite : S.Finite) :
    ∃ N ≠ 0, (∀ v ∈ S, v.p ∣ N) ∧ log N ≤ finrank ℚ K * truncatedCount S := by
  -- Take the product of the norms; a prime contains its norm.
  obtain ⟨S, rfl⟩ := finite.exists_finset_coe
  have ne (v) (_ : v ∈ S) : v.asIdeal.absNorm ≠ 0 := (HeightOneSpectrum.one_lt_absNorm v).ne_bot
  refine ⟨∏ v ∈ S, v.asIdeal.absNorm, S.prod_ne_zero_iff.2 ne, fun v hv ↦
    (v.natCast_mem_iff.1 v.asIdeal.absNorm_mem).trans (S.dvd_prod_of_mem _ hv), le_of_eq ?_⟩
  rw [finrank_mul_truncatedCount, finsum_mem_coe_finset, Nat.cast_prod]
  exact log_prod (mod_cast ne)

variable (K) in
/-- The finite set of the primes of `K` that lie above a rational prime in `S`. -/
noncomputable def primesAbove (S : Finset ℕ) : Finset (HeightOneSpectrum (𝓞 K)) :=
  Set.Finite.toFinset (s := {v | v.p ∈ S}) <|
    (finite_setOf_p_dvd (S.sup id).factorial_ne_zero).subset fun v hv ↦
      Nat.dvd_factorial v.prime_p.pos (Finset.le_sup (f := id) hv)

@[simp] theorem mem_primesAbove {S : Finset ℕ} {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ primesAbove K S ↔ v.p ∈ S :=
  Set.Finite.mem_toFinset _

end NumberField
