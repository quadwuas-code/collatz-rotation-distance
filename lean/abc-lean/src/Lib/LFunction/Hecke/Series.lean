import Lib.ClassField.RayClass
import Lib.LFunction.Dedekind.VonMangoldt

/-!
# Euler products for multiplicative functions on divisors

This file proves the Euler product for the L-series of a number field `K`. A divisor is a fractional
ideal written additively; it is effective (`0 ≤ a`) if the ideal is integral, and its degree is the
logarithm of its norm `N a`. Let `c` be completely multiplicative on the effective divisors, with
`c 0 = 1` and `|c| ≤ 1`. For `re s > 1`, the sum of `c a / N a ^ s` over these divisors is the
exponential of `∑ c v ^ j / (j N v ^ (j s))`, over the primes `v` and `j ≥ 1`
(`hasSum_ofLogDeriv_weightedVonMangoldt`). The case `c = 1` is the Dedekind zeta function
(`dedekindZeta_eq_ofLogDeriv_vonMangoldt`).

A series over ideals or over prime powers becomes a Dirichlet series by grouping its terms by their
norms (`hasSum_LSeries_sum`). The product is Euler's: matching the primes of `K` with the prime
numbers in any way matches the effective divisors with the positive integers
(`Finsupp.hasProd_inv_one_sub_of_hasSum`). The results are used in
`Lib.LFunction.Hecke.Theta`, `Lib.LFunction.Hecke.Continuation` and
`Lib.LFunction.Dedekind.Zeros`.
-/

open Complex Filter IsDedekindDomain Module
open scoped Classical

/-- **The Euler product.** Let `c` be completely multiplicative on the elements `a ≥ 0` of the free
abelian group on a countably infinite set `ι`, with `c 0 = 1`, and let its sum over them be `L`.
Then the product of the `(1 - c w)⁻¹` over the generators `w` converges to `L`. -/
theorem Finsupp.hasProd_inv_one_sub_of_hasSum {ι : Type*} [Countable ι] [Infinite ι]
    {c : (ι →₀ ℤ) → ℂ} {L : ℂ} (hL : HasSum (fun a : Set.Ici (0 : ι →₀ ℤ) => c a) L)
    (map_zero : c 0 = 1) (map_add : ∀ {a b}, 0 ≤ a → 0 ≤ b → c (a + b) = c a * c b) :
    HasProd (fun w => (1 - c (single w 1))⁻¹) L := by
  -- Match the generators `w` with the prime numbers `p w`, and let `d n` list the exponents of the
  -- primes in `n`. By unique factorisation `E`, this matches the `n > 0` with the `a ≥ 0`.
  let P := {q : ℕ | q.Prime}
  obtain ⟨p⟩ : Nonempty (ι ≃ P) := inferInstanceAs (Nonempty (ι ≃ Nat.Primes))
  let d (n : ℕ) : ι →₀ ℤ :=
    (equivCongrLeft p.symm (n.factorization.subtypeDomain _)).mapRange (↑) rfl
  let E := (Nat.factorizationEquiv.trans (restrictSupportEquiv P ℕ)).trans (equivCongrLeft p.symm)
  have nonneg (n) : 0 ≤ d n := fun _ => Nat.cast_nonneg _
  have bijOn : Set.BijOn d (.Ioi 0) (.Ici 0) := by
    refine ⟨fun n _ => nonneg n, fun m hm n hn eq => ?_, fun a ha => ?_⟩
    · exact Subtype.mk.inj <| E.injective (a₁ := ⟨m, hm⟩) (a₂ := ⟨n, hn⟩) <|
        mapRange_injective _ _ Nat.cast_injective eq
    · obtain ⟨n, eq⟩ := E.surjective (a.mapRange Int.toNat rfl)
      exact ⟨n, n.2, ext fun w => congr(($eq w : ℤ)).trans (Int.toNat_of_nonneg (ha w))⟩
  -- So `c` becomes a completely multiplicative function `f` on `ℕ` with the sum `L`.
  have mul {m n} (hm : 0 < m) (hn : 0 < n) : d (m * n) = d m + d n := by
    ext
    simp [d, hm.ne', hn.ne']
  let f : ℕ →*₀ ℂ :=
    { toFun := (Set.Ioi 0).indicator (c ∘ d)
      map_zero' := by simp
      map_one' := by simp [d, map_zero]
      map_mul' m n := by by_cases 0 < m <;> by_cases 0 < n <;> simp [*] }
  have series : HasSum f L := hasSum_subtype_iff_indicator.1 ((bijOn.equiv d).hasSum_iff.2 hL)
  have prime (w) : f (p w) = c (single w 1) := by
    refine (Set.indicator_of_mem (p w).2.pos _).trans (congrArg c (ext fun v => ?_))
    simp [d, (p w).2.factorization, single_apply, Subtype.val_inj]
  simpa only [← prime, series.tsum_eq] using! p.hasProd_iff.2
    (EulerProduct.eulerProduct_completely_multiplicative_hasProd series.summable.norm)

/-- **Grouping by norms.** Let `F n` be the finite set of the `x` of norm `N x = n`. The series
`∑ w x / N x ^ s` converges to the Dirichlet series whose `n`-th coefficient is the sum of `w` over
`F n`, provided that the Dirichlet series formed in the same way from `|w|` converges at `s`. Here
`s ≠ 0`, so that `0 ^ s = 0` and the terms of norm zero vanish by the convention `z / 0 = 0`. -/
theorem hasSum_LSeries_sum {α : Type*} {N : α → ℕ} {F : ℕ → Finset α}
    (mem_iff : ∀ {n x}, x ∈ F n ↔ N x = n) (w : α → ℂ) {s : ℂ} (hs : s ≠ 0)
    (summable : LSeriesSummable (fun n => ∑ x ∈ F n, ‖w x‖) s) :
    HasSum (fun x => w x / (N x : ℂ) ^ s) (LSeries (fun n => ∑ x ∈ F n, w x) s) := by
  set u := fun x => w x / (N x : ℂ) ^ s
  have term_eq (n) : LSeries.term (fun n => ∑ x ∈ F n, w x) s n = ∑ x ∈ F n, u x := by
    rw [LSeries.term_of_ne_zero' hs, Finset.sum_div]
    exact Finset.sum_congr rfl fun x mem => by rw [← mem_iff.1 mem]
  have norm_eq (n) : ‖LSeries.term (fun n => ∑ x ∈ F n, ‖w x‖) s n‖ = ∑ x ∈ F n, ‖u x‖ := by
    rw [LSeries.term_of_ne_zero' hs, norm_div, ← ofReal_sum, Complex.norm_of_nonneg (by positivity),
      Finset.sum_div]
    exact Finset.sum_congr rfl fun x mem => by rw [norm_div, mem_iff.1 mem]
  have converges : Summable u := .of_norm <|
    (summable_partition (s := (F ·)) (fun _ => norm_nonneg _) (by simp [mem_iff])).2
      ⟨fun n => (F n).summable (‖u ·‖),
        by simpa [norm_eq, Finset.sum_attach _ (‖u ·‖)] using summable.norm⟩
  have fibre (n) : N ⁻¹' {n} = F n := by ext; simp [mem_iff]
  rw [converges.hasSum_iff, ← (converges.hasSum.tsum_fiberwise N).tsum_eq]
  exact tsum_congr fun n => by rw [term_eq, fibre, Finset.tsum_subtype']

namespace NumberField

open Divisor

variable {K : Type*} [Field K] [NumberField K]

variable (K) in
/-- The Dirichlet series that defines `ζ_K` converges absolutely for `re s > 1`. -/
theorem lSeriesSummable_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}) s := by
  -- By the class number formula `ζ_K σ ≠ 0` for `σ` near `1`. So the series converges there, as a
  -- divergent series has the value `0`.
  obtain ⟨σ, ne_zero : (σ - 1) * dedekindZeta K σ ≠ 0, -, le⟩ :=
    (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K))).and (Ioc_mem_nhdsGT hs)).exists
  refine .of_re_le_re (s := σ) le ?_
  by_contra diverges
  exact right_ne_zero_of_mul ne_zero (LSeries.eq_zero_of_not_LSeriesSummable _ _ diverges)

variable (K) in
/-- For `re s > 1`, the sum of `N I ^ (-s)` over the ideals `I` converges to `ζ_K(s)`. The zero
ideal contributes `0`. -/
theorem hasSum_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℂ) ^ (-s)) (dedekindZeta K s) := by
  -- Group the ideals by their norm, each with weight one.
  let F (n : ℕ) := (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).toFinset
  have card_eq (n) : Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} = (F n).card :=
    Nat.subtype_card _ fun _ => Set.Finite.mem_toFinset _
  have summable : LSeriesSummable (fun n => ∑ I ∈ F n, ‖(1 : ℂ)‖) s := by
    simpa [card_eq] using lSeriesSummable_dedekindZeta K hs
  simpa [dedekindZeta, card_eq, cpow_neg] using hasSum_LSeries_sum (F := F)
    (Set.Finite.mem_toFinset _) (fun _ => 1) (ne_zero_of_one_lt_re hs) summable

/-- For bounded weights `t` and `re s > 1`, the product over the primes `v` of the exponentials of
`∑ t v j / (j N v ^ (j s))` converges to the L-function `L` with
`-L' / L = ∑ weightedVonMangoldt t n / n ^ s`. The terms with `j = 0` vanish, since division by zero
gives zero. -/
theorem hasProd_ofLogDeriv_weightedVonMangoldt {t : HeightOneSpectrum (𝓞 K) → ℕ → ℂ} {C : ℝ}
    (ht : ∀ v (j : ℕ), ‖t v j‖ ≤ C) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => exp (∑' j : ℕ, t v j * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ j / j))
      (LSeries.ofLogDeriv (weightedVonMangoldt t) s) := by
  -- Group the prime powers by their norm `n`; then `1 / j = log N v / log n`.
  have coeff (t : HeightOneSpectrum (𝓞 K) → ℕ → ℂ) (n : ℕ) :
      weightedVonMangoldt t n / Real.log n = ∑ x ∈ primePowersOfNorm K n, t x.1 x.2 / x.2 := by
    rw [weightedVonMangoldt, Finset.sum_div]
    refine Finset.sum_congr rfl fun x mem => ?_
    rw [← mem_primePowersOfNorm.1 mem, Nat.cast_pow, Real.log_pow, ← HeightOneSpectrum.logNorm]
    push_cast
    exact mul_div_mul_right _ _ (mod_cast x.1.logNorm_pos.ne')
  -- The series converges absolutely, as its coefficients are `O(Λ)`.
  have absolute : LSeriesSummable (fun n => weightedVonMangoldt (‖t · ·‖) n / Real.log n) s :=
    (LSeriesSummable_of_isBigO_vonMangoldt
      (isBigO_weightedVonMangoldt (C := C) (by simpa using ht)) hs).div_log
  -- So the series of the terms `u` over the pairs `(v, j)` converges to the logarithm of `L`.
  let u (x : HeightOneSpectrum (𝓞 K) × ℕ+) :=
    t x.1 x.2 / x.2 / ((Ideal.absNorm x.1.asIdeal ^ (x.2 : ℕ) : ℕ) : ℂ) ^ s
  have pairs : HasSum u (LSeries (fun n => weightedVonMangoldt t n / Real.log n) s) := by
    simp only [coeff] at absolute ⊢
    exact hasSum_LSeries_sum mem_primePowersOfNorm _ (ne_zero_of_one_lt_re hs)
      (by simpa using absolute)
  -- Now group it by the prime, and take exponentials.
  have local_eq (v) : ∑' j : ℕ, t v j * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ j / j =
      ∑' j : ℕ+, u (v, j) := by
    rw [← tsum_pnat_eq_tsum_of_eq_zero (by simp)]
    exact tsum_congr fun j => by
      simp [u, ← natCast_cpow_natCast_mul, cpow_nat_mul, cpow_neg, field]
  simp only [local_eq, LSeries.ofLogDeriv]
  exact (pairs.prod_fiberwise fun v => (pairs.summable.prod_factor v).hasSum).cexp

/-- The degree of the divisor of a nonzero ideal `I` is `log N I`, so `exp (-s degree)` is
`N I ^ (-s)`. -/
theorem exp_neg_mul_degree {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (s : ℂ) :
    exp (-(s * degree (ofIdeal (K := K) I))) = (Ideal.absNorm I : ℂ) ^ (-s) := by
  simp [degree_ofIdeal, FractionalIdeal.coeIdeal_absNorm, cpow_def_of_ne_zero, hI, mul_comm]

variable (K) in
/-- For `re s > 1`, the sum of `exp (-s degree a)` over the effective divisors `a` converges to
`ζ_K(s)`. -/
theorem hasSum_exp_neg_mul_degree_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a : Set.Ici (0 : Divisor K) => exp (-(s * degree a.1))) (dedekindZeta K s) := by
  have ideals := (hasSum_subtype_iff_of_support_subset (s := {⊥}ᶜ)
    (by simp [ne_zero_of_one_lt_re hs])).2 (hasSum_dedekindZeta K hs)
  exact (bijOn_ofIdeal.equiv _).hasSum_iff.1 (ideals.congr_fun fun I => exp_neg_mul_degree I.2 s)

/-- **The Euler product in logarithmic form.** Let `c` be completely multiplicative on the effective
divisors, with `c 0 = 1` and `|c| ≤ 1`. For `re s > 1`, the sum of `c a / N a ^ s` over the
effective divisors, where `N a = exp (degree a)`, converges to the exponential of
`∑ c v ^ j / (j N v ^ (j s))`, over the primes `v` and `j ≥ 1`. This exponential is `ofLogDeriv` of
the von Mangoldt function with the weights `c v ^ j`. -/
theorem hasSum_ofLogDeriv_weightedVonMangoldt {c : Divisor K → ℂ} (hc : ∀ a, ‖c a‖ ≤ 1)
    (map_zero : c 0 = 1)
    (map_add : ∀ {a b}, 0 ≤ a → 0 ≤ b → c (a + b) = c a * c b) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a : Set.Ici (0 : Divisor K) => c a * exp (-(s * degree a.1)))
      (LSeries.ofLogDeriv (weightedVonMangoldt fun v j => c (.single v 1) ^ j) s) := by
  -- The terms `f` are bounded by those of Dedekind's series, so they have an Euler product.
  let f (a) := c a * exp (-(s * degree a))
  have summable : Summable fun a : Set.Ici (0 : Divisor K) => f a :=
    (hasSum_exp_neg_mul_degree_dedekindZeta K hs).summable.norm.of_norm_bounded fun a => by
      simp [f, hc]
  let t (v) := c (.single v 1) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
  have euler : HasProd (fun v => (1 - t v)⁻¹) (∑' a : Set.Ici (0 : Divisor K), f a) := by
    simpa [f, t, ← exp_neg_mul_degree (HeightOneSpectrum.ne_bot _)] using
      Finsupp.hasProd_inv_one_sub_of_hasSum summable.hasSum (by simp [f, map_zero]) fun ha hb => by
        simp [f, map_add ha hb, mul_add, exp_add, field]
  -- Each factor is the exponential of the series of its logarithm.
  have local_factor (v) : (1 - t v)⁻¹ = exp (∑' j : ℕ, t v ^ j / j) := by
    have small : ‖t v‖ < 1 := by
      grw [norm_mul, hc, one_mul,
        norm_natCast_cpow_neg_lt_one (HeightOneSpectrum.one_lt_absNorm v) (one_pos.trans hs)]
    rw [(hasSum_taylorSeries_neg_log small).tsum_eq, exp_neg,
      exp_log (isUnit_one_sub_of_norm_lt_one small).ne_zero]
  simp only [local_factor, t, mul_pow] at euler
  exact summable.hasSum_iff.2 <| euler.unique <| hasProd_ofLogDeriv_weightedVonMangoldt (C := 1)
    (fun v j => by grw [norm_pow, hc, one_pow]) hs

variable (K) in
/-- The Euler product of the Dedekind zeta function, in logarithmic form: for `re s > 1`, `ζ_K(s)`
is the exponential of `∑ vonMangoldt K n / (n ^ s log n)`. -/
theorem dedekindZeta_eq_ofLogDeriv_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = LSeries.ofLogDeriv (vonMangoldt K ·) s :=
  (hasSum_exp_neg_mul_degree_dedekindZeta K hs).unique <| by
    simpa [weightedVonMangoldt_one] using
      hasSum_ofLogDeriv_weightedVonMangoldt (K := K) (c := 1) (by simp) rfl (by simp) hs

end NumberField
