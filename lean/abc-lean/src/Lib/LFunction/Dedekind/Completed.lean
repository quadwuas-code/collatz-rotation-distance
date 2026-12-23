import Lib.LFunction.Hecke.Theta

/-!
# The completed Dedekind zeta function

This file proves Hecke's continuation and functional equation for the zeta function of a number
field `F`. The function `ξ(s) = s (s - 1) |discr F| ^ (s / 2) Γ_ℝ(s) ^ r₁ Γ_ℂ(s) ^ r₂ ζ_F(s)` is
entire (`dedekindXi`) and satisfies `ξ(1 - s) = ξ(s)` (`dedekindXi_one_sub`). On discs about `1` of
radius at most `3`, `|ξ(s) - ξ(1)|` is bounded by the growth of `|ξ|` from `1` to `4`
(`norm_dedekindXi_sub_le`); `Lib.LFunction.Dedekind.Zeros` uses this bound.

An Arakelov class `D` is a lattice: a fractional ideal, dilated at each infinite place. Its theta
series is the sum of `exp (-π |x| ^ 2)` over its nonzero points, and for `re s > 1` the
quotient `ξ(s) / (s (s - 1))` is the
integral over all classes of this series times the `s`-th power of the covolume. Replace the series
by the minimum of itself and the series of the dual lattice divided by the covolume
(`truncatedTheta`). The integral becomes an entire function (`completedDedekindZeta₀`), symmetric
under `s ↦ 1 - s`, and by the Riemann–Roch theorem it changes only by a multiple of
`1 / (s (s - 1))`.

Reference: van der Geer, Schoof, Effectivity of Arakelov divisors and the theta divisor of a number
field, 2000, §§4-5; Hecke, Über die Zetafunktion beliebiger algebraischer Zahlkörper, 1917.
-/

open Complex MeasureTheory NumberField.ArakelovClassGroup Set

/-- **The two poles.** For `re s > 1`, the function `max (exp (-t) - 1) 0 * exp (s t)` is integrable
over the line, with the integral `1 / (s (s - 1))`. -/
theorem integrable_posPart_mul_exp_and_integral_eq {s : ℂ} (hs : 1 < s.re) :
    let P (t : ℝ) := ((Real.exp (-t) - 1)⁺ : ℝ) * exp (s * t)
    Integrable P ∧ ∫ t, P t = 1 / (s * (s - 1)) := by
  -- It is zero for `t > 0`, and a difference of two exponentials for `t ≤ 0`.
  intro P
  have pos : 0 < s.re ∧ 0 < (s - 1).re := ⟨one_pos.trans hs, by simpa⟩
  have P_eq : P = (Iic 0).indicator fun t : ℝ => exp ((s - 1) * t) - exp (s * t) := by
    ext t
    obtain le | lt := le_or_gt t 0
    · simp [P, le, sub_mul, exp_sub, exp_neg, field]
    · simp [P, lt, lt.le]
  have first := integrableOn_exp_mul_complex_Iic pos.2 0
  have second := integrableOn_exp_mul_complex_Iic pos.1 0
  rw [P_eq]
  refine ⟨(first.sub second).integrable_indicator measurableSet_Iic, ?_⟩
  calc _ = 1 / (s - 1) - 1 / s := by
        rw [integral_indicator measurableSet_Iic, integral_sub first second]
        simp [integral_exp_mul_complex_Iic, pos, -sub_re]
    _ = _ := by field [ne_zero_of_re_pos pos.1, ne_zero_of_re_pos pos.2]

namespace NumberField

variable {F : Type*} [Field F] [NumberField F] (D : ArakelovClassGroup F)

/-- The minimum of two numbers: the theta series of the lattice `D`, and that of the dual lattice
`canonical F - D` divided by the covolume of `D`, both without their constant terms. Unlike the
theta series, it is integrable against every power of the covolume. -/
noncomputable def truncatedTheta : ℝ := min (theta D) (dualTheta D)

/-- The truncated theta series of the dual lattice is that of `D` times the covolume of `D`. -/
theorem truncatedTheta_canonical_sub :
    truncatedTheta (canonical F - D) = Real.exp D.logCovolume * truncatedTheta D := by
  simp [truncatedTheta, dualTheta, mul_min_of_nonneg, Real.exp_nonneg, Real.exp_neg, min_comm]

/-- In the product of the truncated theta series and `covolume ^ s`, to replace `s` by `1 - s` is to
pass to the dual lattice. -/
theorem truncatedTheta_mul_exp_one_sub (s : ℂ) : truncatedTheta D * exp ((1 - s) * D.logCovolume) =
    truncatedTheta (canonical F - D) * exp (s * (canonical F - D).logCovolume) := by
  simp [truncatedTheta_canonical_sub, sub_mul, exp_sub, exp_neg, field]

/-- By the Riemann–Roch theorem, the truncated theta series is the theta series less
`max (1 / V - 1) 0`, where `V` is the covolume. -/
theorem truncatedTheta_eq :
    truncatedTheta D = theta D - (Real.exp (-D.logCovolume) - 1)⁺ := by
  have reflected : dualTheta D = theta D - (Real.exp (-D.logCovolume) - 1) := by
    linarith [theta_add_one D]
  rw [truncatedTheta, reflected, posPart_def, sub_sup, sub_zero, min_comm]

variable (F)

/-- The completed zeta function of `F` without its two poles, like Mathlib's
`completedRiemannZeta₀`: the integral of the truncated theta series times `covolume ^ s`. -/
noncomputable def completedDedekindZeta₀ (s : ℂ) : ℂ :=
  ∫ D, truncatedTheta D * exp (s * D.logCovolume) ∂haar F

/-- **The functional equation**, from the invariance of the Haar measure under duality. -/
theorem completedDedekindZeta₀_one_sub (s : ℂ) :
    completedDedekindZeta₀ F (1 - s) = completedDedekindZeta₀ F s := by
  simp only [completedDedekindZeta₀, truncatedTheta_mul_exp_one_sub]
  exact integral_sub_left_eq_self (fun D => truncatedTheta D * exp (s * D.logCovolume)) ..

/-- For `re s > 1` the integral `completedDedekindZeta₀` converges. It is the product of the Gamma
factor and `ζ_F(s)`, less a multiple of `1 / (s (s - 1))`. -/
theorem completedDedekindZeta₀_eq {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun D => truncatedTheta D * exp (s * D.logCovolume)) (haar F) ∧
      completedDedekindZeta₀ F s =
        dedekindGammaFactor F s * dedekindZeta F s - volumeDegreeZero F / (s * (s - 1)) := by
  -- The integrand is that of Hecke's formula less a function `P` of the covolume alone.
  let P (t : ℝ) := ((Real.exp (-t) - 1)⁺ : ℝ) * exp (s * t)
  obtain ⟨on_line : Integrable P volume, line : ∫ t, P t = 1 / (s * (s - 1))⟩ :=
    integrable_posPart_mul_exp_and_integral_eq hs
  -- The image of the Haar measure under `logCovolume` is a multiple of Lebesgue measure.
  have polar : Integrable P ((haar F).map logCovolume) :=
    map_logCovolume_haar F ▸ on_line.smul_measure_nnreal
  have poles : ∫ D, P D.logCovolume ∂haar F = volumeDegreeZero F / (s * (s - 1)) := by
    rw [← integral_map (by fun_prop) polar.1, map_logCovolume_haar, integral_smul_nnreal_measure,
      line, NNReal.smul_def, real_smul, mul_one_div]
  obtain ⟨integrable, hecke⟩ := hecke_integral_formula F hs
  replace polar := polar.comp_measurable measurable_logCovolume
  have integrand (D : ArakelovClassGroup F) : truncatedTheta D * exp (s * D.logCovolume) =
      theta D * exp (s * D.logCovolume) - P D.logCovolume := by
    rw [truncatedTheta_eq, ofReal_sub, sub_mul]
  simp only [completedDedekindZeta₀, integrand, ← hecke, ← poles]
  exact ⟨integrable.sub polar, integral_sub integrable polar⟩

/-- By duality the integral `completedDedekindZeta₀` also converges at `1 - s` for `re s > 1`. -/
theorem integrable_truncatedTheta_mul_exp_one_sub {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun D => truncatedTheta D * exp ((1 - s) * D.logCovolume)) (haar F) := by
  simp only [truncatedTheta_mul_exp_one_sub]
  exact (completedDedekindZeta₀_eq F hs).1.comp_sub_left (canonical F)

/-- The completed Dedekind zeta function: the entire function that for `re s > 1` is
`ξ(s) = s (s - 1) |discr F| ^ (s / 2) Γ_ℝ(s) ^ r₁ Γ_ℂ(s) ^ r₂ ζ_F(s)`. -/
noncomputable def dedekindXi (s : ℂ) : ℂ :=
  s * (s - 1) * completedDedekindZeta₀ F s + volumeDegreeZero F

/-- **Hecke's theorem**: `ξ` is entire, as its integral converges for `re s > 1` and `re s < 0`. -/
@[fun_prop]
theorem differentiable_dedekindXi : Differentiable ℂ (dedekindXi F) := by
  have entire : Differentiable ℂ (completedDedekindZeta₀ F) :=
    differentiable_integral_mul_exp measurable_logCovolume
      (fun _ hs => (completedDedekindZeta₀_eq F hs).1)
      fun _ => integrable_truncatedTheta_mul_exp_one_sub F
  exact (Differentiable.mul (by fun_prop) entire).add_const _

/-- For `re s > 1`, `ξ(s)` is the product of `s (s - 1)`, the Gamma factor and `ζ_F(s)`. -/
theorem dedekindXi_eq {s : ℂ} (hs : 1 < s.re) :
    dedekindXi F s = s * (s - 1) * (dedekindGammaFactor F s * dedekindZeta F s) := by
  rw [dedekindXi, (completedDedekindZeta₀_eq F hs).2]
  field [ne_zero_of_one_lt_re hs, sub_one_ne_zero_of_one_lt_re hs]

/-- **The functional equation** of the Dedekind zeta function: `ξ(1 - s) = ξ(s)`. -/
theorem dedekindXi_one_sub (s : ℂ) : dedekindXi F (1 - s) = dedekindXi F s := by
  simp only [dedekindXi, completedDedekindZeta₀_one_sub]
  ring

/-- On the strip `1 - b ≤ re s ≤ b`, for `b > 1`, the modulus of `completedDedekindZeta₀` is largest
at the real end `b`. -/
theorem norm_completedDedekindZeta₀_le {b : ℝ} (hb : 1 < b) {s : ℂ} (hs : s.re ∈ Icc (1 - b) b) :
    ‖completedDedekindZeta₀ F s‖ ≤ (completedDedekindZeta₀ F b).re := by
  -- The truncated theta series is not negative, and the values at the two ends agree.
  have ends : ‖completedDedekindZeta₀ F s‖ ≤
      max (completedDedekindZeta₀ F (1 - b : ℝ)).re (completedDedekindZeta₀ F b).re :=
    norm_integral_mul_exp_le (fun D => le_min (theta_nonneg D) (dualTheta_nonneg D))
      (by simpa using integrable_truncatedTheta_mul_exp_one_sub F (s := b) hb)
      (completedDedekindZeta₀_eq F hb).1 hs
  simpa [completedDedekindZeta₀_one_sub] using ends

/-- On the disc `|s - 1| ≤ r ≤ 3`, the difference `ξ(s) - ξ(1)` is at most the fraction
`(r + 1) r / 12` of the growth of `|ξ|` from `1` to `4`. Here `(r + 1) r` bounds `|s (s - 1)|`, and
`12` is its value at `4`. -/
theorem norm_dedekindXi_sub_le {s : ℂ} {r : ℝ} (hs : ‖s - 1‖ ≤ r) (hr : r ≤ 3) :
    ‖dedekindXi F s - dedekindXi F 1‖ ≤
      (r + 1) * r / 12 * (‖dedekindXi F 4‖ - ‖dedekindXi F 1‖) := by
  -- The disc lies in the strip `-3 ≤ re s ≤ 4`, where `E` is largest at `4`.
  let E := completedDedekindZeta₀ F
  have near : |s.re - 1| ≤ r := by simpa using (abs_re_le_norm _).trans hs
  have bound : ‖E s‖ ≤ (E 4).re := norm_completedDedekindZeta₀_le F (b := 4) (by simp) (by grind)
  have at_four : 12 * (E 4).re + volumeDegreeZero F ≤ ‖dedekindXi F 4‖ :=
    le_of_eq_of_le (by norm_num [dedekindXi, E]) (re_le_norm _)
  have factor : ‖s‖ ≤ r + 1 := by grw [norm_le_norm_sub_add s 1, hs, norm_one]
  calc _ = ‖s * (s - 1) * E s‖ := by simp [dedekindXi, E]
    _ ≤ (r + 1) * r * (E 4).re := norm_mul_le_of_le (norm_mul_le_of_le factor hs) bound
    _ ≤ _ := by
        have nonneg := (norm_nonneg _).trans hs
        grw [← at_four]
        simp [dedekindXi, field]

end NumberField
