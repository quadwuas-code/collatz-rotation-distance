import Lib.Field.FiniteExtension.TraceDual
import Lib.Valuation.Inertia.Lift
import Lib.NumberField.Discriminant.Basic
import Lib.NumberField.Place.ValuationRing

/-!
# The different at a prime

This file bounds the exponents of the different of an extension `L / K` of number fields of degree
`n`. Let `w` be a prime of `L` with ramification index `e` and exponent `d` in the different
(`differentExponent`). Then `e - 1 ≤ d` (Dedekind, `ramificationIdx_le_differentExponent_add_one`)
and `d ≤ e - 1 + ord_w lcm (1, …, n)` (`differentExponent_le_add_ord_lcmUpto`, a weak form of
Hensel's bound). The upper bound uses the local trace, the sum of the conjugates under the
embeddings that put a fixed valuation ring above `w`: it is integral on elements with a pole of
order at most `d` (`sum_embeddings_above_mem`), and no completion is needed. The logarithmic root
discriminant grows by `(∑ w, d log N(w)) / [L : ℚ]` (`log_rootDiscr_eq_add_primeAverage`), which
gives the estimates of `Lib.NumberField.Discriminant.Bounds`. The last section treats the inverse
different (`inverseDifferent`) over `ℚ`.

Reference: Serre, Quelques applications du théorème de densité de Chebotarev, 1981, §1, Prop 1 (due
to Hensel, conjectured by Dedekind); Serre, Local Fields, 1979, ch. III §6.
-/

open Module Function Real IsDedekindDomain NumberField

variable {F K L : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Field L]
  [NumberField L] [Algebra K L]

variable (K L) in
/-- The inverse different of `L / K`: the `z` for which `Tr (z x)` is an integer of `K` for all
integers `x` of `L`. -/
noncomputable abbrev NumberField.inverseDifferent : Submodule (𝓞 L) L :=
  Submodule.traceDual (𝓞 K) K 1

namespace IsDedekindDomain.HeightOneSpectrum

variable (K) in
/-- The exponent of `w` in the different of `L / K`. -/
noncomputable def differentExponent (w : HeightOneSpectrum (𝓞 L)) : ℕ :=
  multiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 L))

variable (K L) in
@[fun_prop] theorem hasFiniteSupport_differentExponent :
    HasFiniteSupport fun w : HeightOneSpectrum (𝓞 L) ↦ (w.differentExponent K : ℝ) :=
  (Ideal.finite_factors differentIdeal_ne_bot).subset fun _ ne ↦
    dvd_of_multiplicity_pos (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp ne))

variable (w : HeightOneSpectrum (𝓞 L))

/-- The exponent of `w` in the different, read as a fractional ideal. -/
theorem count_differentIdeal :
    FractionalIdeal.count L w (differentIdeal (𝓞 K) (𝓞 L)) = w.differentExponent K := by
  rw [FractionalIdeal.count_coeIdeal L w differentIdeal_ne_bot,
    Ideal.count_associates_factors_eq differentIdeal_ne_bot w.isPrime w.ne_bot,
    w.count_normalizedFactors_eq_multiplicity differentIdeal_ne_bot, differentExponent]

theorem le_differentExponent_iff {n : ℕ} :
    n ≤ w.differentExponent K ↔ w.asIdeal ^ n ∣ differentIdeal (𝓞 K) (𝓞 L) :=
  (FiniteMultiplicity.of_prime_left w.prime differentIdeal_ne_bot).pow_dvd_iff_le_multiplicity.symm

omit [NumberField K] in
/-- The prime below `w` is divisible by the power of `w` given by the ramification index. -/
theorem pow_ramificationIdx_dvd_map_under : w.asIdeal ^ w.asIdeal.ramificationIdx (𝓞 K) ∣
    (w.under (𝓞 K)).asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) := by
  let v := w.under (𝓞 K)
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity v.asIdeal w.asIdeal
    (Ideal.map_ne_bot_of_ne_bot v.ne_bot)]
  exact pow_multiplicity_dvd _ _

/-- **Dedekind's bound.** The exponent of a prime in the different is at least `e - 1`, where `e` is
its ramification index. -/
theorem ramificationIdx_le_differentExponent_add_one :
    w.asIdeal.ramificationIdx (𝓞 K) ≤ w.differentExponent K + 1 := by
  rw [← Nat.sub_le_iff_le_add, le_differentExponent_iff]
  exact pow_sub_one_dvd_differentIdeal (𝓞 K) w.asIdeal _ (w.under (𝓞 K)).ne_bot
    w.pow_ramificationIdx_dvd_map_under

/-- In a tower `L / K / F` the different of `K / F` divides that of `L / F`. -/
theorem ramificationIdx_mul_differentExponent_le [Algebra F K] [Algebra F L] [IsScalarTower F K L] :
    w.asIdeal.ramificationIdx (𝓞 K) * (w.under (𝓞 K)).differentExponent F ≤
      w.differentExponent F := by
  grw [le_differentExponent_iff, differentIdeal_eq_differentIdeal_mul_differentIdeal _ (𝓞 K),
    pow_mul, w.pow_ramificationIdx_dvd_map_under, ← Ideal.map_pow, ← dvd_mul_left]
  exact map_dvd (Ideal.mapHom _) (pow_multiplicity_dvd _ _)

/-! ### The inverse different -/

/-- A number lies in the inverse different if and only if at each prime it has a pole of order at
most the exponent of the different. -/
theorem _root_.NumberField.mem_inverseDifferent_iff_valuation_le {x : L} :
    x ∈ inverseDifferent K L ↔
      ∀ v : HeightOneSpectrum (𝓞 L), v.valuation L x ≤ .exp (v.differentExponent K : ℤ) := by
  let 𝔇 : FractionalIdeal (nonZeroDivisors (𝓞 L)) L := differentIdeal (𝓞 K) (𝓞 L)
  calc _ ↔ x ∈ 𝔇⁻¹ := by
        rw [show 𝔇 = _ from coeIdeal_differentIdeal (𝓞 K) K L (𝓞 L), inv_inv,
          ← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_dual_one]
    _ ↔ _ := by
        rw [𝔇⁻¹.mem_iff_forall_valuation_le (by simp [𝔇, differentIdeal_ne_bot])]
        simp [FractionalIdeal.count_inv, 𝔇, count_differentIdeal]

open Classical in
variable {w} in
/-- **The local trace.** Let `O` be a valuation ring of an algebraically closed field `Ω`. If `u`
has a pole at `w` of order at most the exponent of the different, then the sum of the `σ u` over the
embeddings `σ` under which `O` lies above `w` is in `O`. -/
theorem sum_embeddings_above_mem {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    {O : ValuationSubring Ω} {u : L} (hu : w.valuation L u ≤ .exp (w.differentExponent K : ℤ)) :
    ∑ σ ∈ ({σ | O.comap σ = w.valuationRing} : Finset (L →ₐ[K] Ω)), σ u ∈ O := by
  -- The principal part `y` of `u` at `w` has an integral trace, and its other conjugates lie in
  -- `O`.
  set S : Finset (L →ₐ[K] Ω) := {σ | O.comap σ = w.valuationRing}
  obtain ⟨y, near⟩ := exists_valuation_sub_le (n := 0) hasFiniteSupport_zero (a := Pi.single w u)
    ((Filter.eventually_cofinite_ne w).mono fun v ne ↦ by simp [ne])
  have principal : w.valuation L (y - u) ≤ 1 := by simpa using near w
  have regular (v) (ne : v ≠ w) : v.valuation L y ≤ 1 := by simpa [ne] using near v
  have pole (v : HeightOneSpectrum (𝓞 L)) : v.valuation L y ≤ .exp (v.differentExponent K : ℤ) := by
    obtain rfl | ne := eq_or_ne v w
    · simpa using (v.valuation L).map_add_le (principal.trans (by simp)) hu
    · exact (regular v ne).trans (by simp)
  have above (σ) (hσ : σ ∈ S) : σ (y - u) ∈ O := by
    have ring_eq : O.comap σ = w.valuationRing := by simpa [S] using hσ
    exact ring_eq.ge principal
  have other (σ) (hσ : σ ∈ Sᶜ) : σ y ∈ O := by
    by_contra notMem
    obtain ⟨v, hv⟩ := O.exists_comap_eq_valuationRing (φ := σ) (x := y) notMem
    have ne : v ≠ w := fun eq ↦ by simp [S, hv, eq] at hσ
    exact notMem (hv.ge (regular v ne))
  have trace : ∑ σ ∈ S, σ y + ∑ σ ∈ Sᶜ, σ y ∈ O := by
    -- As `y` lies in the inverse different, its trace is an integer `c`.
    obtain ⟨c, eq⟩ : ∃ c : 𝓞 K, c = Algebra.trace K L y := by
      simpa using Submodule.mem_traceDual.1 (mem_inverseDifferent_iff_valuation_le.2 pole) 1
    rw [Finset.sum_add_sum_compl, ← trace_eq_sum_embeddings, ← eq]
    exact O.map_mem_of_isIntegral _ (by simp) c.isIntegral_coe
  simpa using sub_mem (sub_mem trace (sum_mem other)) (sum_mem above)

/-- **A weak form of Hensel's bound.** In an extension of degree `n`, the exponent of `w` in the
different is at most `e - 1` plus the order of `lcm (1, …, n)` at `w`, for the ramification index
`e`. Hensel's bound has `e` in place of `lcm (1, …, n)`. -/
theorem differentExponent_le_add_ord_lcmUpto : w.differentExponent K ≤
    w.asIdeal.ramificationIdx (𝓞 K) - 1 + w.ord ((finrank K L).lcmUpto : L) := by
  -- If `c ∈ K` has a simple pole, the local trace of `c / #S` is `c`, which is not integral.
  classical
  obtain ⟨O, hO⟩ := w.valuationRing.exists_liesOver (L := AlgebraicClosure L)
  let S : Finset (L →ₐ[K] AlgebraicClosure L) := {σ | O.comap σ = w.valuationRing}
  have pos : 0 < S.card :=
    Finset.card_pos.2 ⟨IsScalarTower.toAlgHom K L _, by simpa [S] using! hO⟩
  have ord_le : w.ord (S.card : L) ≤ w.ord ((finrank K L).lcmUpto : L) :=
    w.ord_natCast_le_of_dvd (Nat.lcmUpto_ne_zero _) <|
      Finset.dvd_lcm (Finset.mem_Icc.2 ⟨pos, S.card_le_univ.trans_eq (AlgHom.card ..)⟩)
  by_contra! large
  obtain ⟨c, ne, ord_c⟩ := (w.under (𝓞 K)).exists_ord_eq K (-1)
  have notMem : algebraMap K (AlgebraicClosure L) c ∉ O := by
    simp [(hO.under (K := K)).algebraMap_mem_iff_ord_nonneg, ord_c]
  -- The pole of `u = c / #S` has order `ord #S + e`, at most the exponent of the different.
  let u := algebraMap K L c / S.card
  have ord_u : -w.ord u = w.ord (S.card : L) + w.asIdeal.ramificationIdx (𝓞 K) := by
    simp [u, Valuation.ord_div, w.ord_algebraMap, ord_c, ne, pos.ne']
  have pole_le : -w.ord u ≤ w.differentExponent K := by linarith
  have trace_mem : ∑ σ ∈ S, σ u ∈ O := sum_embeddings_above_mem <| by
    rwa [w.valuation_eq_exp_neg_ord (by simp [u, ne, pos.ne']), WithZero.exp_le_exp]
  have trace_eq : ∑ σ ∈ S, σ u = algebraMap K _ c := by simp [u, mul_div_cancel₀, pos.ne']
  exact notMem (by rwa [trace_eq] at trace_mem)

end IsDedekindDomain.HeightOneSpectrum

/-! ### The discriminant -/

namespace NumberField

variable (K L) in
/-- The logarithmic root discriminant of `L` is that of `K` plus `(∑ w, d_w log N(w)) / [L : ℚ]`,
where `d_w` is the exponent of `w` in the different of `L / K`. -/
theorem log_rootDiscr_eq_add_primeAverage : log (rootDiscr L) = log (rootDiscr K) +
    primeAverage fun w : HeightOneSpectrum (𝓞 L) ↦ w.differentExponent K := by
  have discr_eq : |(discr L : ℝ)| =
      Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) * |(discr K : ℝ)| ^ finrank K L := by
    simpa [Nat.cast_natAbs] using congrArg (Nat.cast : ℕ → ℝ)
      (natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L))
  have degree_eq : primeAverage (fun w : HeightOneSpectrum (𝓞 L) ↦ w.differentExponent K) =
      log (Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L))) / finrank ℚ L := by
    simpa [HeightOneSpectrum.count_differentIdeal, FractionalIdeal.coeIdeal_absNorm] using
      primeAverage_count (K := L) (differentIdeal (𝓞 K) (𝓞 L))
  have : 0 < finrank K L := finrank_pos
  rw [log_rootDiscr, log_rootDiscr, degree_eq, discr_eq,
    log_mul (by simp [Ideal.absNorm_eq_zero_iff, differentIdeal_ne_bot]) (by simp [discr_ne_zero]),
    log_pow, ← finrank_mul_finrank ℚ K L]
  push_cast
  field

variable (K) in
/-- The logarithmic root discriminant is the normalised degree of the different over `ℚ`. -/
theorem log_rootDiscr_eq_primeAverage :
    log (rootDiscr K) = primeAverage fun v : HeightOneSpectrum (𝓞 K) ↦ v.differentExponent ℚ := by
  rw [log_rootDiscr_eq_add_primeAverage ℚ K, log_rootDiscr_rat, zero_add]

/-- The logarithmic size of the different of `K / ℚ` at a place: minus the logarithm of the absolute
value of a local generator, and zero at infinity. -/
noncomputable abbrev Place.differentSize : Place K → ℝ := divisorSize (·.differentExponent ℚ)

/-- The logarithmic size of the different averages to the logarithmic root discriminant. -/
theorem placeAverage_differentSize :
    placeAverage (Place.differentSize (K := K)) = log (rootDiscr K) := by
  simp [log_rootDiscr_eq_primeAverage]

/-! ### The inverse different over `ℚ` -/

theorem mem_inverseDifferent {z : F} :
    z ∈ inverseDifferent ℚ F ↔ ∀ x : 𝓞 F, ∃ c : ℤ, Algebra.trace ℚ F (z * x) = c := by
  simp [Submodule.mem_traceDual, Submodule.mem_one, eq_comm,
    Rat.ringOfIntegersEquiv.symm.surjective.exists]

/-- The discriminant makes the inverse different integral. -/
theorem isIntegral_discr_mul {z : F} (hz : z ∈ inverseDifferent ℚ F) :
    IsIntegral ℤ (discr F * z) := by
  classical
  have integral : IsIntegral (𝓞 ℚ) (Algebra.discr ℚ (integralBasis F) • 1 * z) :=
    isIntegral_discr_mul_of_mem_traceDual 1
      (by simp [(RingOfIntegers.isIntegral_coe _).tower_top]) (by simp) hz
  simpa [← coe_discr] using isIntegral_trans (R := ℤ) _ integral

variable (F) in
/-- **Noether.** Let `ω` be the integral basis. There are `β i` in the inverse different such that,
for all embeddings `σ` and `τ`, the sum `∑ i, σ (ω i) * τ (β i)` is `1` if `σ = τ` and `0`
otherwise. That is, the idempotent of the diagonal in `F ⊗ F` lies in `𝓞 F ⊗ 𝔇⁻¹`. -/
theorem exists_mem_inverseDifferent_sum_mul_eq_ite (Ω : Type*) [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [DecidableEq (F →+* Ω)] :
    ∃ β : Free.ChooseBasisIndex ℤ (𝓞 F) → F, (∀ i, β i ∈ inverseDifferent ℚ F) ∧
      ∀ σ τ : F →+* Ω, ∑ i, σ (RingOfIntegers.basis F i) * τ (β i) = if σ = τ then 1 else 0 := by
  -- Take the basis dual to `ω` under the trace form; its traces against integers are coordinates.
  classical
  refine ⟨(integralBasis F).traceDual, fun i ↦ mem_inverseDifferent.2 fun x ↦ ?_, fun σ τ ↦ ?_⟩
  · exact ⟨(RingOfIntegers.basis F).repr x i, by
      simpa [mul_comm] using ((integralBasis F).traceDual.traceDual_repr_apply x i).symm⟩
  · simpa using (integralBasis F).sum_apply_mul_apply_traceDual σ τ

end NumberField
