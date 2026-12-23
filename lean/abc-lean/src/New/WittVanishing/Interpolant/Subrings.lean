import New.WittVanishing.Interpolant.Fractions
import New.WittVanishing.CriticalValue.Main

/-!
# Subrings of integers with small interpolants

This file gives subrings of integers that satisfy the arithmetic hypothesis of the fraction height
bound (step 6(b)), and so of the Witt vanishing theorem (step 8), whose fractions have numerators in
such a ring. Let `F` be a number field of degree `d` and discriminant `D`, `R` a subring of `𝓞 F`,
and `L ≪ W ≪ U ≪ J` the scales of `HeightScales`; the *size* of an integer is `log⁺` of its house.
The order `n` of interpolation is the number of digits, as the Taylor coefficient of order `k` is
read on at most `n - k` digits. The ring `R` has small interpolants (`SmallInterpolants`) if for
some `m ≠ 0` and some point `g` each `m x`, `x ∈ R`, agrees to order `n` at `g` with a polynomial
over `ℤ` of bounded degree and about the size of `x`.

A *critical value* of order `n` (not one of an L-function) is the value of a polynomial over `ℤ` at
a tuple of integers of `F` where its derivatives of orders `1` to `n - 1` vanish; for `n = 2`, `2 i`
is the value of `X³ + 3 X` at `i`. Main result (`smallInterpolantsAbove_of_isCriticalValue`): if
`m ≠ 0` and `m R` consists of critical values, `R` has small interpolants for all scales that are
large against `log |D| / d` and the size of `m` (`SmallInterpolantsAbove`), by the bounds of
`CriticalValue.Main`. Examples are the ring of critical values with `m = 1`, and `𝓞 F` with `m` a
small element of the modulus of that ring, an ideal that divides the `n²`-th power of the different
(`WittVanishing.Range`, which reads this file). For `F = ℚ` constants serve
(`smallInterpolantsAbove_rat`).
-/

open NumberField Module FractionHeight Real DigitHeight WittVanishing IntegerVarPolynomial Finset
  Subring

noncomputable section

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {E : ℝ} {R : Subring (𝓞 F)}

variable (R n E) in
/-- The ring `R` has small interpolants (`SmallInterpolants`) for all scales above a threshold `E`:
its elements, times a fixed factor `m`, agree to order `n` at a point with small polynomials over
`ℤ`. The scales (`HeightScales`) are `L` for logarithms, `W` for degrees and `J` for sizes. Put
`φ = 8 (1 + log d) + log |D| / d` (`logDegreeRootDiscr F`) for the degree `d` and discriminant `D`
of `F`. The first condition, `W J ≥ φ`, keeps the coordinates of the point below the size `W² J`.
The second, `J ≥ 2 (n² + 1) E`, allows a factor `m` of log house at most `(n² + 1) E ≤ J / 2`.
In use are `E = 1` for the ring of critical values and `E = φ` for `𝓞 F`. -/
def SmallInterpolantsAbove : Prop := ∀ S : HeightScales F n,
  logDegreeRootDiscr F ≤ S.W * S.J → 2 * (n ^ 2 + 1) * E ≤ S.J → Nonempty (S.SmallInterpolants R)

/-- **Small interpolants from critical values.** Let `m ≠ 0` have house at most `exp ((n² + 1) E)`,
and let all `m x`, `x ∈ R`, be critical values of order `n`: each agrees to order `n` at an integral
point with a polynomial over `ℤ`. Then these polynomials can be taken of degree at most `L⁴` and
norm at most `e ^ J house x + e ^ (W² J)`, for all scales `L ≪ W ≪ J` with `J ≥ 2 (n² + 1) E` and
`W J ≥ logDegreeRootDiscr F` (`SmallInterpolantsAbove`). The bound for `m` is met by `R = 𝓞 F` with
`E = logDegreeRootDiscr F`: Minkowski's theorem in an ideal of norm at most `|D| ^ n²` gives `m` of
size at most `8 (1 + log d) + (n² + 1) log |D| / d`. -/
theorem smallInterpolantsAbove_of_isCriticalValue {m : 𝓞 F} (m_ne : m ≠ 0)
    (m_le : house (m : F) ≤ exp ((n ^ 2 + 1) * E))
    (critical : ∀ x ∈ R, IsCriticalValue n (m * x)) : SmallInterpolantsAbove n E R := by
  -- Critical values `x` have interpolants in at most `L³` variables of house at most `e ^ (W² J)`,
  -- of degree at most `L⁴` and norm at most `3 ^ L³ house x + e ^ (W² J)`, because `2 L⁹ ≤ W`.
  intro S discr_le small
  have size_le := calc 2 * S.L ^ 9 * logDegreeRootDiscr F
    _ ≤ 2 * S.L ^ 9 * (S.W * S.J) := by grw [discr_le]
    _ ≤ S.W ^ 2 * S.J := S.scales.le_monomial
  obtain ⟨s, few, presents⟩ :=
    exists_small_interpolant_of_isCriticalValue S.depth_pos S.log_finrank_le S.le_L size_le
  refine ⟨{ s, m, m_ne, few, interpolates x hx := ?_ }⟩
  obtain ⟨P, hP, vanishes, norm_le⟩ := presents _ (critical x hx)
  refine ⟨P, hP, vanishes, ?_⟩
  -- The factor of `house x` in the bound for the norm is at most `e ^ J`.
  have loss_le : S.L ^ 3 * 3 ≤ S.J / 2 := S.scales.le_monomial
  have factor_le := calc 3 ^ S.L ^ 3 * house (m : F)
    _ ≤ exp (S.L ^ 3 * 3 + (n ^ 2 + 1) * E) := by
        grw [m_le, pow_le_exp_mul zero_le_three, exp_add, Nat.cast_pow]
    _ ≤ exp S.J := exp_le_exp.2 (by linarith only [small, loss_le])
  calc houseNorm P
    _ ≤ 3 ^ S.L ^ 3 * house (m * x : F) + exp (S.W ^ 2 * S.J) := norm_le
    _ ≤ exp S.J * house (x : F) + exp (S.W ^ 2 * S.J) := by
        grw [house_mul_le, ← mul_assoc, factor_le]
        exact house_nonneg _

/-- For `F = ℚ` an integer is its own interpolant, a constant polynomial, whatever the threshold
`E`. -/
theorem smallInterpolantsAbove_rat : SmallInterpolantsAbove n E (⊤ : Subring (𝓞 ℚ)) := by
  refine fun S _ _ => ⟨∅, 1, ⟨by simp, nofun⟩, one_ne_zero, fun x _ => ?_⟩
  obtain ⟨c, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
  refine ⟨.C c, C_mem_ofDegreeLE c, by simp [MvPolynomial.Interpolates],
    le_add_of_le_of_nonneg ?_ (exp_nonneg _)⟩
  -- The norm of the constant `c` is `house c ≤ e ^ J house c`.
  rw [houseNorm_C]
  simpa using le_mul_of_one_le_left (house_nonneg (c : ℚ)) (one_le_exp S.J_pos.le)

end WittVanishing
