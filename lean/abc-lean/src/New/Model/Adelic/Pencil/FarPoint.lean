import Lib.NumberField.House.MeanLogNorm
import Lib.Polynomial.ProjectiveLine.StandardNodes
import New.Foundations.Sections.Parabolic

/-!
# Fractions with a large denominator

This file gives the arithmetic of a fraction `t / Q` relative to the points `∞, -1, …, -k` of `ℙ¹`
(`negMarkedPoints`). Let `K` be a number field. The fraction has *dominant denominator*
(`HasDominantDenominator`) if `t ∈ 𝓞 K` and `0 < Q ∈ ℕ` are coprime and `2 house t ≤ Q`, the house
being the largest absolute value of a conjugate. Then all conjugates of `t / Q` lie in the disc of
radius `1 / 2`, away from those points, and `t / Q` is congruent to the point `v` exactly at the
primes dividing `u v`, where the `u v = Q, t + Q, …, t + k Q` are the *marked-point moduli*.

Main results: `log |N (u v)| / [K : ℚ]` is within `k` of `log Q` (`normalizedLogAbsNorm_mem_Icc`),
as all conjugates of `u v` have size between `Q / 2` and `(k + 1) Q`; and any two `u v` generate an
ideal that contains `k !`, by Bézout's identity for `t` and `Q`, also if the first is multiplied by
a divisor `a` of a power of `Q` (`markedPointModulus`, `factorial_mem_span`). `Pencil.Law` uses both
to bound the height of a filtration interpolated at `t / Q` from filtrations at `∞, -1, …, -k`; the
notions also serve `New.WittVanishing.Interpolant.Defs` and
`New.WittVanishing.OneDenominator.SolutionAtPrime`.
-/

open NumberField ParabolicBundle

noncomputable section

namespace DigitHeight

variable {K : Type} [Field K] [NumberField K] {t : 𝓞 K} {Q a k : ℕ}

variable (t Q a) in
/-- The *marked-point moduli*, the integers `a Q, t + Q, …, t + k Q`. For `a = 1` they are the
values at `(x, y) = (t, Q)` of the linear forms `y, x + y, …, x + k y`, modulo which `t / Q` is
congruent to the marked points `∞, -1, …, -k`; the factor `a` is a denominator allowed beforehand.
The index `none` stands for `∞` and `some j` for `-(j + 1)`. -/
abbrev markedPointModulus (v : Option (Fin k)) : 𝓞 K :=
  v.elim (a * Q : ℕ) fun j => t + ((j : ℕ) + 1) * Q

/-- The point `(t : Q)` of the projective line has coprime coordinates, `Q` is a positive natural
number, and every conjugate of `t / Q` has absolute value at most `1 / 2`. So at all infinite places
the point is at distance at least `1 / 2` from `-1, -2, …`. These are the points at which
`AdelicModel.height_fibre_harderNarasimhanFiltration_le` applies. An example is `(1 : Q)` with `Q ≥
2`. -/
structure HasDominantDenominator (t : 𝓞 K) (Q : ℕ) : Prop where
  isCoprime : IsCoprime t Q
  pos : 0 < Q
  /-- Every conjugate of `t` has absolute value at most `Q / 2`. -/
  house_le : 2 * house (t : K) ≤ Q

namespace HasDominantDenominator

variable (far : HasDominantDenominator t Q)
include far

/-- All conjugates of `t + (j + 1) Q` have absolute value at least `Q / 2`. -/
theorem le_norm (j : ℕ) (σ : K →+* ℂ) : Q / 2 ≤ ‖σ (t + (j + 1) * Q : 𝓞 K)‖ := by
  have re_eq : (σ (t + (j + 1) * Q : 𝓞 K)).re = (σ t).re + (j + 1) * Q := by simp
  grw [← Complex.re_le_norm, re_eq, ← j.cast_nonneg (α := ℝ)]
  linarith [neg_le_of_abs_le (σ t).abs_re_le_norm, norm_embedding_le_house (t : K) σ, far.house_le]

theorem add_mul_ne_zero (j : ℕ) : t + (j + 1) * Q ≠ 0 := fun zero =>
  (far.le_norm j (Classical.arbitrary _)).not_gt (by simpa [zero] using far.pos)

/-- The house of `t` is at most `Q`. -/
theorem le : house (t : K) ≤ Q := by linarith [far.house_le, house_nonneg (t : K)]

/-- The point `t / Q` is none of the marked points `∞, -1, …, -k`. -/
theorem notMem_range_negMarkedPoints :
    ((t / (Q : 𝓞 K) : K) : OnePoint K) ∉ Set.range (negMarkedPoints K k) := by
  rintro ⟨_ | i, eq⟩
  · simp [negMarkedPoints_apply] at eq
  · refine far.add_mul_ne_zero i (RingOfIntegers.coe_injective ?_)
    have t_eq : -((i : ℕ) + 1) * Q = (t : K) :=
      (eq_div_iff (mod_cast far.pos.ne')).1 (OnePoint.coe_injective eq)
    simp [← t_eq, -neg_add_rev]

/-- The integers `u = t + Q, …, t + k Q` have mean log absolute value `log |N u| / [K : ℚ]` between
`log Q - 1` and `log Q + k`. -/
theorem normalizedLogAbsNorm_mem_Icc (j : Fin k) :
    normalizedLogAbsNorm ((t + (j + 1) * Q :) : K) ∈ Set.Icc (Real.log Q - 1) (Real.log Q + k) := by
  -- All conjugates lie between `Q / 2` and `(k + 1) Q`.
  have one_le : (1 : ℝ) ≤ Q := mod_cast far.pos
  have lower : Real.log (Q / 2) ≤ normalizedLogAbsNorm ((t + (j + 1) * Q :) : K) :=
    log_le_normalizedLogAbsNorm (by positivity) (far.le_norm j)
  have upper : normalizedLogAbsNorm ((t + (j + 1) * Q :) : K) ≤ Real.log (Q * (k + 1)) := by
    refine normalizedLogAbsNorm_le_log_of_house_le (by bound) ?_
    -- The house is at most `Q + k Q`.
    push_cast
    grw [house_add_le, far.le, ← Nat.cast_succ, house_nat_mul, j.2.nat_succ_le]
    all_goals simp [house, mul_add, add_comm, mul_comm]
  rw [Real.log_div (by positivity) two_ne_zero] at lower
  grw [Real.log_mul (by positivity) (by positivity),
    Real.log_le_sub_one_of_pos (x := k + 1) (by positivity)] at upper
  exact ⟨by linarith [Real.log_two_lt_d9], by linarith⟩

variable (dvd : ∃ m : ℕ, a ∣ Q ^ m)
include dvd

theorem pos_of_dvd : 0 < a := dvd.elim fun m => (Nat.pos_of_dvd_of_pos · (pow_pos far.pos m))

/-- If `a` divides a power of `Q`, then `a Q` and `t + b Q` generate the unit ideal. -/
theorem span_eq_top (b : 𝓞 K) : Ideal.span {((a * Q : ℕ) : 𝓞 K), t + b * Q} = ⊤ := by
  obtain ⟨m, dvd⟩ := dvd
  have coprime : IsCoprime (Q : 𝓞 K) (t + b * Q) := far.isCoprime.symm.add_mul_right_right b
  have power : (a : 𝓞 K) ∣ Q ^ m := mod_cast Nat.cast_dvd_cast dvd
  rw [Ideal.span_insert, Ideal.sup_eq_top_iff_isCoprime, Nat.cast_mul]
  exact (coprime.pow_left.of_isCoprime_of_dvd_left power).mul_left coprime

/-- Any two of the integers `a Q, t + Q, …, t + k Q` with different indices generate an ideal that
contains `k !`. -/
theorem factorial_mem_span : Pairwise fun v w : Option (Fin k) =>
    (k.factorial : 𝓞 K) ∈ Ideal.span {markedPointModulus t Q a v, markedPointModulus t Q a w} := by
  -- For two finite marked points the ideal contains their difference `j - i`, a divisor of `k !`.
  rintro (_ | i) (_ | j) ne
  · exact absurd rfl ne
  · exact (far.span_eq_top dvd _).ge trivial
  · exact Set.pair_comm .. ▸ (far.span_eq_top dvd _).ge trivial
  obtain ⟨α, β, bezout⟩ := far.isCoprime
  obtain ⟨c, eq⟩ : (j - i : ℤ) ∣ k.factorial :=
    Int.dvd_natCast.2 (Nat.dvd_factorial (by grind) (by grind))
  replace eq : (k.factorial : 𝓞 K) = (j - i) * c := mod_cast congrArg (Int.cast (R := 𝓞 K)) eq
  refine Ideal.mem_span_pair.2 ⟨c * (α * (j + 1) - β), c * (β - α * (i + 1)), ?_⟩
  simp only [Option.elim_some]
  linear_combination (j - i) * c * bezout - eq

end HasDominantDenominator

end DigitHeight
