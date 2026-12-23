import Lib.Complex.Holomorphic.LogDerivBound
import Lib.LFunction.Dedekind.Completed

/-!
# The zeros of the Dedekind zeta function

Let `F` be a number field of degree `n` and discriminant `D`. This file defines the entire
continuation `entireZeta F` of `(s - 1) ζ_F(s)` from the completed zeta function `ξ = dedekindXi F`.
It has no zero with `re s ≥ 1`, by Mertens' inequality (`entireZeta_ne_zero`). Two estimates follow.
Both come from the growth of `ξ`: for `|s - 1| ≤ 3` it is bounded in terms of `ξ(4)`, and from `2`
to `4` it grows at most six times as much as the Gamma factor.

For `F = ℚ` this growth is so slow that Riemann's zeta function has no zero with `|s - 3 / 2| ≤ 1`
(`entireZeta_rat_ne_zero_of_mem_closedBall`). Under the Riemann hypothesis for `F`, the `k`-th
derivative at `2` of the logarithmic derivative of `entireZeta F` is
`O(k! (4 / 5) ^ k (log |D| + n))`, with an absolute constant
(`RiemannHypothesis.norm_iteratedDeriv_logDeriv_entireZeta_le`). This bound is used in
`Lib.LFunction.Artin.Chebotarev`.

Reference: Hecke, Über die Zetafunktion beliebiger algebraischer Zahlkörper, 1917; Landau, Neuer
Beweis des Primzahlsatzes und Beweis des Primidealsatzes, 1903 (the line `re s = 1`); bounds in the
manner of Lagarias, Odlyzko, Effective versions of the Chebotarev density theorem, 1977, §5, Lemmas
5.1-5.6.
-/

open Complex Filter LSeries Module Topology

namespace NumberField

variable (F : Type*) [Field F] [NumberField F] {s : ℂ}

/-! ### The continuation of the zeta function -/

/-- The entire continuation of `(s - 1) ζ_F(s)`. It is defined as `ξ(s)` divided by `s` and by the
Gamma factor; the singularity at `0` is removable, since the Gamma factor has a pole there. -/
noncomputable def entireZeta : ℂ → ℂ :=
  dslope (fun s : ℂ => dedekindXi F s * (dedekindGammaFactor F s)⁻¹) 0

/-- The Riemann hypothesis for the number field `F`: all zeros of the completed zeta function `ξ`
lie on the critical line. -/
def RiemannHypothesis : Prop := ∀ s : ℂ, dedekindXi F s = 0 → s.re = 1 / 2

@[fun_prop]
theorem differentiable_entireZeta : Differentiable ℂ (entireZeta F) :=
  ((differentiable_dedekindXi F).mul (differentiable_inv_dedekindGammaFactor F)).dslope 0

/-- For `s ≠ 0`, `entireZeta F s` is `ξ(s)` divided by `s` and by the Gamma factor. -/
theorem entireZeta_eq_div (hs : s ≠ 0) :
    entireZeta F s = dedekindXi F s / (s * dedekindGammaFactor F s) := by
  simp [entireZeta, dslope_of_ne _ hs, slope_def_field, dedekindGammaFactor_zero, field]

variable {F} in
/-- The Dedekind zeta function and `ξ` have the same zeros with positive real part. -/
theorem dedekindXi_eq_zero_iff (hs : 0 < s.re) : dedekindXi F s = 0 ↔ entireZeta F s = 0 := by
  simp [entireZeta_eq_div, dedekindGammaFactor_ne_zero_of_re_pos F hs, ne_zero_of_re_pos hs]

theorem entireZeta_eq_sub_one_mul_dedekindZeta (hs : 1 < s.re) :
    entireZeta F s = (s - 1) * dedekindZeta F s := by
  have pos := one_pos.trans hs
  rw [entireZeta_eq_div F (ne_zero_of_re_pos pos), dedekindXi_eq F hs]
  field [ne_zero_of_re_pos pos, dedekindGammaFactor_ne_zero_of_re_pos F pos]

/-- For `re s > 1`, `entireZeta F s` is `s - 1` times the exponential of the Dirichlet series of
`log ζ_F`. -/
theorem entireZeta_eq_mul_exp (s : ℂ) (hs : 1 < s.re) :
    entireZeta F s = (s - 1) ^ 1 * ofLogDeriv (vonMangoldt F ·) s := by
  rw [entireZeta_eq_sub_one_mul_dedekindZeta F hs, dedekindZeta_eq_ofLogDeriv_vonMangoldt F hs,
    pow_one]

/-- The zeta function has a pole at `1`: by the class number formula its residue is not zero. -/
theorem entireZeta_one_ne_zero : entireZeta F 1 ≠ 0 := by
  have continuous : ContinuousWithinAt (fun x : ℝ => entireZeta F x) (Set.Ioi 1) 1 :=
    ((differentiable_entireZeta F).continuous.comp continuous_ofReal).continuousWithinAt
  have residue : entireZeta F 1 = dedekindZeta_residue F := tendsto_nhds_unique_of_eventuallyEq
    continuous (tendsto_sub_one_mul_dedekindZeta_nhdsGT F) <| eventually_nhdsWithin_of_forall
      fun x => entireZeta_eq_sub_one_mul_dedekindZeta F (s := x)
  simpa [residue] using dedekindZeta_residue_ne_zero F

/-- **No zeros on the line `re s = 1`.** The Dedekind zeta function has no zero with `re s ≥ 1`
(Hadamard and de la Vallée Poussin for `ℚ`, Landau for number fields). -/
theorem entireZeta_ne_zero (hs : 1 ≤ s.re) : entireZeta F s ≠ 0 := fun zero => by
  obtain lt | eq := hs.lt_or_eq
  · simp [entireZeta_eq_mul_exp F s lt, sub_one_ne_zero_of_one_lt_re lt] at zero
  -- Let `s = 1 + i t` and `f z = (z - s) g z`. In Mertens' product the zero of order four at
  -- `x = 1` outweighs the pole of order three.
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, s = 1 + t * I := ⟨s.im, by simp [Complex.ext_iff, ← eq]⟩
  let f := entireZeta F
  let g := dslope f (1 + t * I)
  have hf : Continuous f := (differentiable_entireZeta F).continuous
  have hg : Continuous g := ((differentiable_entireZeta F).dslope _).continuous
  have bound (x : ℝ) (hx : 1 < x) : ‖(x + t * I - 1) ^ 4 * (x + 2 * t * I - 1)‖ ≤
      ‖(x - 1) * f x ^ 3 * g (x + t * I) ^ 4 * f (x + 2 * t * I)‖ := by
    let L := ofLogDeriv (vonMangoldt F ·)
    have value (z : ℂ) (hz : z.re = x) : f z = (z - 1) * L z := by
      simpa using entireZeta_eq_mul_exp F z (hx.trans_eq hz.symm)
    have slope : (x - 1) * g (x + t * I) = (x + t * I - 1) * L (x + t * I) := by
      simpa [f, zero, ← value] using sub_smul_dslope f (1 + t * I) (x + t * I)
    calc _ ≤ _ * ‖L x ^ 3 * L (x + t * I) ^ 4 * L (x + 2 * t * I)‖ :=
          le_mul_of_one_le_right (norm_nonneg _) <| one_le_norm_ofLogDeriv_mul
            (isBigO_vonMangoldt F) (vonMangoldt_nonneg F) hx t
      _ = _ := by
          -- The fourth power of `slope` turns one product into the other.
          rw [← norm_mul, value x rfl, value (x + 2 * t * I) (by simp)]
          grind
  -- By continuity the bound holds at `x = 1`, where it gives `t = 0`.
  have limit := le_on_closure (s := Set.Ioi 1) bound (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) (x := 1) (by simp)
  obtain rfl : t = 0 := by simpa [-norm_mul, -Complex.norm_mul] using limit
  exact entireZeta_one_ne_zero F (by simpa using zero)

/-! ### Bounds -/

open scoped ComplexOrder in
/-- If `1 < x ≤ re s`, then `|ζ_F(s)| ≤ ζ_F(x)`. -/
theorem norm_dedekindZeta_le {x : ℝ} (hx : 1 < x) (le : x ≤ s.re) :
    ‖dedekindZeta F s‖ ≤ ‖dedekindZeta F x‖ := by
  -- Compare the Dirichlet series term by term. At `x` the terms are nonnegative.
  have at_s : HasSum _ (dedekindZeta F s) :=
    (lSeriesSummable_dedekindZeta F (hx.trans_le le)).LSeriesHasSum
  have at_x : HasSum _ (dedekindZeta F x) := (lSeriesSummable_dedekindZeta F hx).LSeriesHasSum
  refine (at_s.norm_le_of_bounded (hasSum_re at_x) fun n => ?_).trans (re_le_norm _)
  exact (norm_term_le_of_re_le_re _ (s := x) le n).trans_eq
    (re_eq_norm.2 (term_nonneg (by positivity) x)).symm

/-- From `2` to `4` the function `ξ` grows at most six times as much as the Gamma factor:
`s (s - 1)` gains the factor `6`, and `ζ_F` decreases. -/
theorem norm_dedekindXi_four_le {C : ℝ}
    (gamma : ‖dedekindGammaFactor F 4‖ ≤ C * ‖dedekindGammaFactor F 2‖) :
    ‖dedekindXi F 4‖ ≤ 6 * C * ‖dedekindXi F 2‖ :=
  calc _ = 12 * (‖dedekindGammaFactor F 4‖ * ‖dedekindZeta F 4‖) := by norm_num [dedekindXi_eq]
    _ ≤ 12 * (C * ‖dedekindGammaFactor F 2‖ * ‖dedekindZeta F (2 : ℝ)‖) := by
        grw [norm_dedekindZeta_le F one_lt_two (by norm_num), gamma]
    _ = _ := by
        norm_num [dedekindXi_eq]
        ring

/-- **Riemann's zeta function has no zero in the closed disc of radius `1` about `3 / 2`.** At
`s = 1` the statement says that the pole is there. -/
theorem entireZeta_rat_ne_zero_of_mem_closedBall (hs : s ∈ Metric.closedBall (1 / 2 + 1) 1) :
    entireZeta ℚ s ≠ 0 := by
  -- `ξ` grows so little from `2` to `4` that on this disc it stays close to `ξ(1)`.
  let ξ := dedekindXi ℚ
  have right : 1 / 2 + 1 - s.re ≤ 1 := by
    simpa using (re_le_norm _).trans (mem_closedBall_iff_norm'.1 hs)
  have near : ‖s - 1‖ ≤ 2 := by
    grw [norm_sub_le_norm_sub_add_norm_sub s (1 / 2 + 1), mem_closedBall_iff_norm.1 hs]
    norm_num
  have pos : 0 < ‖ξ 1‖ := by simpa [ξ, dedekindXi_eq_zero_iff] using entireZeta_one_ne_zero ℚ
  have gamma : ‖dedekindGammaFactor ℚ 4‖ ≤ 1 / 3 * ‖dedekindGammaFactor ℚ 2‖ :=
    calc _ = 1 / Real.pi * ‖dedekindGammaFactor ℚ 2‖ := by
          simp [dedekindGammaFactor, sqrtDiscrPow, ← two_add_two_eq_four, Gammaℝ_add_two,
            abs_of_pos Real.pi_pos, field]
      _ ≤ _ := by grw [← Real.pi_gt_three]
  have growth : ‖ξ 4‖ ≤ 6 * (1 / 3) * ‖ξ 2‖ := norm_dedekindXi_four_le ℚ gamma
  -- At distance `r` from `1` the change of `ξ` is at most `(r + 1) r / 12` times that at `4`.
  have at_two : ‖ξ 2‖ - ‖ξ 1‖ ≤ (1 + 1) * 1 / 12 * (‖ξ 4‖ - ‖ξ 1‖) :=
    (norm_sub_norm_le ..).trans (norm_dedekindXi_sub_le ℚ (by norm_num) (by norm_num))
  have at_four : ‖ξ 4‖ ≤ 5 / 2 * ‖ξ 1‖ := by linarith [growth, at_two]
  have close : ‖ξ s - ξ 1‖ < ‖ξ 1‖ :=
    calc _ ≤ (2 + 1) * 2 / 12 * (‖ξ 4‖ - ‖ξ 1‖) := norm_dedekindXi_sub_le ℚ near (by norm_num)
      _ < _ := by linarith [at_four, pos]
  rw [Ne, ← dedekindXi_eq_zero_iff (by linarith)]
  exact fun zero => by simp [ξ, zero] at close

/-- On the disc `|s - 1| ≤ 3` the function `|ξ|` is largest at `4`. -/
theorem norm_dedekindXi_le (hs : ‖s - 1‖ ≤ 3) : ‖dedekindXi F s‖ ≤ ‖dedekindXi F 4‖ := by
  linarith [norm_dedekindXi_sub_le F hs le_rfl, norm_sub_norm_le (dedekindXi F s) (dedekindXi F 1)]

variable {F} in
open Metric in
/-- Under the Riemann hypothesis for `F`, the `k`-th derivative of `ζ_F' / ζ_F + 1 / (s - 1)` at `2`
has absolute value at most `k! * 384 log (6 |D| 200 ^ n) / (5 / 4) ^ k`, where `D` is the
discriminant and `n` the degree. The radius `5 / 4` is chosen between `1` and the distance `3 / 2`
from `2` to the critical line, and `6` and `|D| 200 ^ n` bound the growth of `s (s - 1)` and of the
Gamma factor. The factor `384` is the constant of `norm_iteratedDeriv_logDeriv_le` for these
radii. -/
theorem RiemannHypothesis.norm_iteratedDeriv_logDeriv_entireZeta_le (hF : RiemannHypothesis F)
    (k : ℕ) :
    ‖iteratedDeriv k (logDeriv (entireZeta F)) 2‖ ≤ k.factorial *
      (384 * Real.log (6 * (|(discr F : ℝ)| * 200 ^ finrank ℚ F))) / (5 / 4) ^ k := by
  -- The function is `ξ / η`, where `η` is `s` times the Gamma factor. In the disc of radius `3 / 2`
  -- both have no zero and are at most `6 C` times their values at `2`. So the bound for
  -- such quotients applies.
  set C := |(discr F : ℝ)| * 200 ^ finrank ℚ F
  let U := ball (2 : ℂ) (3 / 2)
  let η := dedekindXi F / entireZeta F
  have one_le : 1 ≤ C := one_le_mul_of_one_le_of_one_le (mod_cast Int.one_le_abs (discr_ne_zero F))
    (one_le_pow₀ (by norm_num))
  have strip (z : ℂ) (hz : z ∈ U) : z.re ∈ Set.Ioo (1 / 2) 4 := by
    have close : |z.re - 2| < 3 / 2 := by
      simpa using (abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 hz)
    constructor <;> linarith [abs_lt.1 close]
  have ξ_ne (z) (hz : z ∈ U) : dedekindXi F z ≠ 0 := mt (hF z) (strip z hz).1.ne'
  have zeta_ne (z) (hz : z ∈ U) : entireZeta F z ≠ 0 :=
    (dedekindXi_eq_zero_iff (one_half_pos.trans (strip z hz).1)).not.1 (ξ_ne z hz)
  have η_eq (z) (hz : z ∈ U) : η z = z * dedekindGammaFactor F z := by
    simp [η, entireZeta_eq_div F (ne_zero_of_re_pos (one_half_pos.trans (strip z hz).1)),
      div_div_cancel₀, ξ_ne z hz]
  have ξ_le (z) (hz : z ∈ U) : ‖dedekindXi F z‖ ≤ 6 * C * ‖dedekindXi F 2‖ :=
    calc _ ≤ ‖dedekindXi F 4‖ := norm_dedekindXi_le F <| by
          grw [norm_sub_le_norm_sub_add_norm_sub z 2, mem_ball_iff_norm.1 hz]
          norm_num
      _ ≤ _ := norm_dedekindXi_four_le F (norm_dedekindGammaFactor_le F (by norm_num))
  have η_le (z) (hz : z ∈ U) : ‖η z‖ ≤ 6 * C * ‖η 2‖ :=
    calc _ ≤ 12 * (C * ‖dedekindGammaFactor F 2‖) := η_eq z hz ▸
          norm_mul_le_of_le (by linarith [norm_lt_of_mem_ball hz, Complex.norm_two])
            (norm_dedekindGammaFactor_le F (Set.Ioo_subset_Icc_self (strip z hz)))
      _ = _ := by
          rw [η_eq 2 (by simp [U]), norm_mul, Complex.norm_two]
          ring
  calc _ ≤ k.factorial * (16 * Real.log (6 * C) * (3 / 2) / (3 / 2 - 5 / 4) ^ 2) / (5 / 4) ^ k :=
        norm_iteratedDeriv_logDeriv_le (by linarith) (by norm_num) (by fun_prop) (by fun_prop)
          ξ_ne zeta_ne ξ_le η_le k
    _ = _ := by ring

end NumberField



