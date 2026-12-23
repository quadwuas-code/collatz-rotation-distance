import Mathlib

/-!
# The Gamma factor of a number field

Let `K` be a number field of degree `n` and discriminant `D`. This file defines the factor
`|D| ^ (s / 2) Γ_ℝ(s) ^ r₁ Γ_ℂ(s) ^ r₂` that completes the zeta function of `K` and the L-functions
of its even Hecke characters of finite order (`dedekindGammaFactor`). It has no zero with
`re s > 0`, and its inverse is entire. In the strip `1 / 2 ≤ re s ≤ 4` it is at most `|D| 200 ^ n`
times its value at `2` (`norm_dedekindGammaFactor_le`), because `|Γ(s)| ≤ Γ(re s)`. The factor is a
Mellin transform in `Lib.LFunction.Hecke.Gaussian`, and the bound is used in
`Lib.LFunction.Dedekind.Zeros`.

Reference: Neukirch, Algebraic Number Theory, 1999, VII §§4-5.
-/

open Complex MeasureTheory Module NumberField.InfinitePlace
open scoped Real

/-- For `re s > 0`, Euler's integral gives `|Γ(s)| ≤ Γ(re s)`. -/
theorem Complex.norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) : ‖Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Gamma_eq_integral hs, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans_eq <|
    setIntegral_congr_fun measurableSet_Ioi fun t pos => ?_
  simp [norm_cpow_eq_rpow_re_of_pos pos, norm_exp]

/-- In the strip `1 / 2 ≤ re s ≤ 6` the function `Γ_ℝ` is at most `24 = 4 Γ(4)` in absolute
value. -/
theorem Complex.norm_Gammaℝ_le {s : ℂ} (hs : s.re ∈ Set.Icc (1 / 2) 6) : ‖Gammaℝ s‖ ≤ 24 := by
  set x := s.re / 2
  have ⟨lower, upper⟩ : 1 / 4 ≤ x ∧ x ≤ 3 := by grind
  have power : π ^ (-x) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
  have convex : Real.Gamma (x + 1) ≤ max (Real.Gamma 1) (Real.Gamma 4) :=
    Real.convexOn_Gamma.le_max_of_mem_Icc (by simp) (by simp) (by grind)
  calc ‖Gammaℝ s‖ = π ^ (-x) * ‖Gamma (s / 2)‖ := by
        simp [Gammaℝ_def, norm_cpow_eq_rpow_re_of_pos Real.pi_pos, x, neg_div]
    _ ≤ Real.Gamma x := by
        grw [power, one_mul, norm_Gamma_le_Gamma_re (by simp; linarith [hs.1]), div_ofNat_re]
    _ = Real.Gamma (x + 1) / x := by
        rw [Real.Gamma_add_one (by positivity)]
        field_simp
    _ ≤ 24 := by
        grw [convex, ← lower]
        norm_num [Real.Gamma_ofNat_eq_factorial, Nat.factorial]

/-- The inverse of `s ^ r Γ_ℝ(s) ^ (r + c) Γ_ℝ(s + 1) ^ b` continues from `re s > 0` to an entire
function. -/
theorem Complex.exists_differentiable_Gammaℝ_pow_mul_eq_one (r c b : ℕ) :
    ∃ γ, Differentiable ℂ γ ∧
      ∀ s : ℂ, 0 < s.re → s ^ r * (Gammaℝ s ^ (r + c) * Gammaℝ (s + 1) ^ b) * γ s = 1 := by
  -- Use `s Γ_ℝ(s) = 2 π Γ_ℝ(s + 2)`.
  let e (s : ℂ) := (Gammaℝ s)⁻¹
  have entire : Differentiable ℂ e := differentiable_Gammaℝ_inv
  refine ⟨fun s => (e (s + 2) / 2 / π) ^ r * e s ^ c * e (s + 1) ^ b, by fun_prop, fun s pos => ?_⟩
  simp only [e, Gammaℝ_add_two (ne_zero_of_re_pos pos), div_pow, inv_pow, mul_pow]
  field [ne_zero_of_re_pos pos, Gammaℝ_ne_zero_of_re_pos pos,
    Gammaℝ_ne_zero_of_re_pos (s := s + 1) (add_pos pos one_pos)]

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The degree `r₁ + 2 r₂` is the number `r₁ + r₂` of infinite places plus the number `r₂` of
complex places. -/
theorem finrank_eq_card_add_nrComplexPlaces :
    finrank ℚ K = Fintype.card (InfinitePlace K) + nrComplexPlaces K := by
  grind [card_add_two_mul_card_eq_rank, card_eq_nrRealPlaces_add_nrComplexPlaces]

/-- The power `|discr K| ^ (s / 2)`, written as an exponential: an entire function without zeros. -/
noncomputable abbrev sqrtDiscrPow (s : ℂ) : ℂ := exp (s * Real.log √|(discr K : ℝ)|)

/-- The Gamma factor `|discr K| ^ (s / 2) Γ_ℝ(s) ^ r₁ Γ_ℂ(s) ^ r₂` of the Dedekind zeta function,
written with the duplication formula `Γ_ℂ(s) = Γ_ℝ(s) Γ_ℝ(s + 1)`. Up to a power of the norm of the
conductor it is also that of a Hecke character of finite order that is even at all real places. -/
noncomputable def dedekindGammaFactor (s : ℂ) : ℂ := sqrtDiscrPow K s *
  (Gammaℝ s ^ Fintype.card (InfinitePlace K) * Gammaℝ (s + 1) ^ nrComplexPlaces K)

theorem dedekindGammaFactor_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    dedekindGammaFactor K s ≠ 0 := by
  simp [dedekindGammaFactor, Gammaℝ_ne_zero_of_re_pos, hs, add_pos]

/-- The inverse of the Gamma factor is entire. -/
@[fun_prop]
theorem differentiable_inv_dedekindGammaFactor :
    Differentiable ℂ fun s => (dedekindGammaFactor K s)⁻¹ := by
  simp only [dedekindGammaFactor, mul_inv, ← inv_pow, ← exp_neg]
  exact .mul (by fun_prop) <|
    (differentiable_Gammaℝ_inv.pow _).mul ((differentiable_Gammaℝ_inv.comp (by fun_prop)).pow _)

/-- The Gamma factor takes the value `0` at `0`. This is a pole, at which Mathlib's Gamma function
is `0` by convention. -/
theorem dedekindGammaFactor_zero : dedekindGammaFactor K 0 = 0 := by
  simp [dedekindGammaFactor, Gammaℝ_def]

/-- In the strip `1 / 2 ≤ re s ≤ 4` the Gamma factor is at most `|discr K| 200 ^ [K : ℚ]` times its
value at `2`. Here `200` exceeds `24 / Γ_ℝ(2) = 24 π` and `24 / Γ_ℝ(3) = 48 π`. -/
theorem norm_dedekindGammaFactor_le {s : ℂ} (hs : s.re ∈ Set.Icc (1 / 2) 4) :
    ‖dedekindGammaFactor K s‖ ≤
      |(discr K : ℝ)| * 200 ^ finrank ℚ K * ‖dedekindGammaFactor K 2‖ := by
  -- Compare the factors one by one.
  have one_le : 1 ≤ |(discr K : ℝ)| := mod_cast Int.one_le_abs (discr_ne_zero K)
  have power (z : ℂ) : ‖sqrtDiscrPow K z‖ = |(discr K : ℝ)| ^ (z.re / 2) := by
    simp [norm_exp, Real.rpow_def_of_pos (one_pos.trans_le one_le), Real.log_sqrt, field]
  have even : ‖Gammaℝ s‖ ≤ 200 * ‖Gammaℝ 2‖ := by
    grw [norm_Gammaℝ_le (by grind)]
    simp [Gammaℝ_def, cpow_neg_one, field]
    linarith [Real.pi_lt_four]
  have odd : ‖Gammaℝ (s + 1)‖ ≤ 200 * ‖Gammaℝ (2 + 1)‖ := by
    grw [norm_Gammaℝ_le (by simp; grind), add_comm, Gammaℝ_add_two one_ne_zero]
    simp [field]
    linarith [Real.pi_lt_four]
  calc _ ≤ |(discr K : ℝ)| ^ (4 / 2 : ℝ) * ((200 * ‖Gammaℝ 2‖) ^ Fintype.card (InfinitePlace K) *
        (200 * ‖Gammaℝ (2 + 1)‖) ^ nrComplexPlaces K) := by
        simp only [dedekindGammaFactor, norm_mul, norm_pow, power]
        grw [even, odd, hs.2]
    _ = _ := by
        norm_num [dedekindGammaFactor, power, finrank_eq_card_add_nrComplexPlaces, -sq_abs]
        ring

end NumberField

