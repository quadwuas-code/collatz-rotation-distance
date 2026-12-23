import Lib.LFunction.LogSeries
import Lib.NumberField.Order

/-!
# The von Mangoldt function of a number field

This file defines the Dirichlet coefficients of `-L' / L` for an Euler product over the primes `v`
of a number field `F`. For the Dedekind zeta function the `n`-th coefficient is `vonMangoldt F n`,
the sum of `log N v` over the prime powers `v ^ j` of norm `n`. It is at most `[F : ℚ] Λ(n)`, where
`Λ` is the usual von Mangoldt function (`vonMangoldt_le`), because the norms of the primes above `p`
have product at most `p ^ [F : ℚ]`.

The same sum with weights `t v j` is `weightedVonMangoldt t n`. It belongs to the Euler product with
logarithm `∑ t v j / (j N v ^ (j s))`, and is `O(Λ)` if the weights are bounded
(`isBigO_weightedVonMangoldt`). The Euler products are treated in `Lib.LFunction.Hecke.Series`.
-/

open ArithmeticFunction Asymptotics IsDedekindDomain Module Complex

namespace NumberField

variable (F : Type*) [Field F] [NumberField F]

/-! ### The prime powers of a given norm -/

/-- Only finitely many prime powers `v ^ j` have norm `n`. -/
theorem finite_setOf_absNorm_pow_eq (n : ℕ) :
    {x : HeightOneSpectrum (𝓞 F) × ℕ+ | Ideal.absNorm x.1.asIdeal ^ (x.2 : ℕ) = n}.Finite := by
  refine ((Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le n).prod
    ((Set.finite_Iic n).preimage PNat.coe_injective.injOn)).subset ?_
  rintro ⟨v, j⟩ rfl
  exact ⟨Nat.le_self_pow j.ne_zero _, (Nat.lt_pow_self (HeightOneSpectrum.one_lt_absNorm v)).le⟩

/-- The prime powers of norm `n`: the finite set of pairs `(v, j)` of a prime of `F` and an exponent
`j ≥ 1` with `N v ^ j = n`. -/
noncomputable def primePowersOfNorm (n : ℕ) : Finset (HeightOneSpectrum (𝓞 F) × ℕ+) :=
  (finite_setOf_absNorm_pow_eq F n).toFinset

variable {F}

@[simp] theorem mem_primePowersOfNorm {n : ℕ} {x : HeightOneSpectrum (𝓞 F) × ℕ+} :
    x ∈ primePowersOfNorm F n ↔ Ideal.absNorm x.1.asIdeal ^ (x.2 : ℕ) = n :=
  Set.Finite.mem_toFinset _

/-- Among the prime powers of a given norm, the prime determines the exponent. -/
theorem injOn_fst_primePowersOfNorm (n : ℕ) :
    Set.InjOn Prod.fst (primePowersOfNorm F n : Set (HeightOneSpectrum (𝓞 F) × ℕ+)) := by
  rintro ⟨v, j⟩ hj ⟨w, k⟩ hk (rfl : v = w)
  exact Prod.ext rfl <| PNat.eq <| Nat.pow_right_injective (HeightOneSpectrum.one_lt_absNorm v) <|
    (mem_primePowersOfNorm.1 hj).trans (mem_primePowersOfNorm.1 hk).symm

/-- The norm of a prime is a positive power of the residue characteristic. -/
theorem exists_p_pow_eq (v : HeightOneSpectrum (𝓞 F)) :
    ∃ f > 0, v.p ^ f = Ideal.absNorm v.asIdeal :=
  ⟨_, v.asIdeal.inertiaDeg_pos ℤ, Ideal.pow_inertiaDeg ..⟩

/-- If `n` is a positive power of the residue characteristic of every prime in `S`, the sum of
`log N v` over `S` is at most `[F : ℚ] Λ(n)`. -/
theorem finsum_logNorm_le {n : ℕ} {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : ∀ v ∈ S, ∃ i > 0, v.p ^ i = n) : ∑ᶠ v ∈ S, v.logNorm ≤ finrank ℚ F * Λ n := by
  obtain rfl | ⟨v, hv⟩ := S.eq_empty_or_nonempty
  · simp [mul_nonneg]
  -- Now `n` is a power of a prime `p`, and all primes in `S` divide `p`.
  obtain ⟨i, hi, rfl⟩ := hS v hv
  have dvd (w) (hw : w ∈ S) : w.p ∣ v.p :=
    have ⟨k, hk, eq⟩ := hS w hw
    w.prime_p.dvd_of_dvd_pow (eq ▸ dvd_pow_self _ hk.ne')
  rw [← finrank_mul_truncatedCount, vonMangoldt_apply_pow hi.ne',
    vonMangoldt_apply_prime v.prime_p]
  grw [truncatedCount_le_log_of_p_dvd v.prime_p.ne_zero dvd]

/-! ### Von Mangoldt's function -/

variable (F)

/-- The von Mangoldt function of `F`: the sum of `log N v` over the prime powers `v ^ j` of norm
`n`. It is the `n`-th Dirichlet coefficient of `-ζ_F' / ζ_F`. -/
noncomputable def vonMangoldt (n : ℕ) : ℝ := ∑ x ∈ primePowersOfNorm F n, x.1.logNorm

theorem vonMangoldt_nonneg (n : ℕ) : 0 ≤ vonMangoldt F n :=
  Finset.sum_nonneg fun x _ => x.1.logNorm_pos.le

/-- Von Mangoldt's function of `F` is at most `[F : ℚ]` times that of `ℚ`. -/
theorem vonMangoldt_le (n : ℕ) : vonMangoldt F n ≤ finrank ℚ F * Λ n := by
  rw [vonMangoldt, ← finsum_mem_coe_finset, ← finsum_mem_image (injOn_fst_primePowersOfNorm n)]
  refine finsum_logNorm_le (Set.forall_mem_image.2 fun ⟨v, j⟩ hx => ?_)
  obtain ⟨f, pos, norm_eq⟩ := exists_p_pow_eq v
  exact ⟨f * j, mul_pos pos j.pos, by rw [pow_mul, norm_eq, mem_primePowersOfNorm.1 hx]⟩

/-- The von Mangoldt function of `F` is bounded by a constant times that of `ℚ`, for all `n`. -/
theorem isBigO_vonMangoldt : (fun n => (vonMangoldt F n : ℂ)) =O[⊤] ⇑Λ :=
  LSeries.isBigO_vonMangoldt_of_le (vonMangoldt_nonneg F) (vonMangoldt_le F)

/-! ### Weights -/

variable {F} {t : HeightOneSpectrum (𝓞 F) → ℕ → ℂ}

variable (t) in
/-- The sum of `t v j * log N v` over the prime powers `v ^ j` of norm `n`. For `t v j = χ(v) ^ j`
it is the `n`-th Dirichlet coefficient of `-L' / L` for the Euler product
`L(s) = ∏ (1 - χ(v) N v ^ (-s))⁻¹`. -/
noncomputable def weightedVonMangoldt (n : ℕ) : ℂ :=
  ∑ x ∈ primePowersOfNorm F n, t x.1 x.2 * x.1.logNorm

theorem weightedVonMangoldt_one :
    weightedVonMangoldt (F := F) (fun _ _ => 1) = fun n => ↑(vonMangoldt F n) := by
  ext
  simp [weightedVonMangoldt, vonMangoldt]

/-- With bounded weights, the weighted von Mangoldt function is bounded by a constant times `Λ`, for
all `n`. -/
theorem isBigO_weightedVonMangoldt {C : ℝ} (ht : ∀ v j, ‖t v j‖ ≤ C) :
    weightedVonMangoldt t =O[⊤] ⇑Λ := by
  -- Compare term by term with `C` times von Mangoldt's function of `F`.
  refine .trans (.of_bound C (.of_forall fun n => ?_)) (isBigO_vonMangoldt F)
  rw [Complex.norm_of_nonneg (vonMangoldt_nonneg F n), vonMangoldt, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun x _ => ?_
  have := x.1.logNorm_pos.le
  grw [norm_mul, Complex.norm_of_nonneg this, ht]

end NumberField
