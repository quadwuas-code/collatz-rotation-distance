import Lib.Analysis.Mellin.Basic

/-!
# A weight for sums over prime powers, and its Mellin transform

This file constructs a weight on `(0, ∞)`, nonnegative and of bounded support, whose Mellin
transform `∫ f y * y ^ z dy / y` is entire, has positive real part on the critical line and has no
zero in the critical strip. Fix `q > 1`. The *trapezoid* `φ` is the mean of the indicator functions
of the *windows* `(l, q l]` for `1 / l` from `1 / 2` to `1`. The weight is its *autocorrelation*
`y ↦ ∫ φ (y μ) φ μ dμ`, the case `f = g = φ` of the correlation of two functions (`correlation`).

The trapezoid is twice a correlation, of two intervals (`Mellin.trapezoid_eq_correlation`), and a
correlation is a convolution in logarithmic variables (`Mellin.hasMellin_correlation`). So the
Mellin transform of the weight is `4` times a product of four factors of the form `(r ^ w - 1) / w`
(`Mellin.hasMellin_trapezoid`, `Mellin.hasMellin_autocorrelation`). For `0 < re z < 1` none of them
vanishes (`Mellin.mellin_autocorrelation_ne_zero`). Sums over prime powers are weighted by this
function in `Lib.LFunction.PrimeError`, and `New.Zeta.PrimeSide.WindowStack` uses the
trapezoid.
-/

open MeasureTheory Set Complex
open scoped ComplexConjugate

namespace Mellin

/-! ### Correlations -/

/-- The multiplicative correlation `∫ f (y μ) g μ dμ`, over `μ > 0`, of the functions `f` and `g`
at `y`. It is the factor of `Λ m`, at `y = m`, on the prime side of Weil's explicit formula. -/
noncomputable def correlation (f g : ℝ → ℝ) (y : ℝ) : ℝ := ∫ μ in Ioi (0 : ℝ), f (y * μ) * g μ

variable {f g : ℝ → ℝ} {q s s' y : ℝ} {z : ℂ}

/-- If `f` and `g` vanish off `(1, B]`, their correlation vanishes off `(0, B]`. -/
theorem support_correlation_subset {B : ℝ} (hf : f.support ⊆ Ioc 1 B) (hg : g.support ⊆ Ioc 1 B) :
    (correlation f g).support ⊆ Ioc 0 B := by
  intro y ne
  obtain ⟨μ, ne⟩ := exists_ne_zero_of_integral_ne_zero ne
  obtain ⟨lower, upper⟩ : y * μ ∈ Ioc 1 B := hf (left_ne_zero_of_mul ne)
  have one_lt : 1 < μ := (hg (right_ne_zero_of_mul ne)).1
  have y_pos : 0 < y := pos_of_mul_pos_left (one_pos.trans lower) (by positivity)
  exact ⟨y_pos, by grw [← upper, ← one_lt, mul_one]⟩

/-- For `s' > 0` the correlation of the dilates `f (μ / s)` and `g (μ / s')` at `y` is `s'` times
the correlation of `f` and `g` at `y / (s / s')`. -/
theorem correlation_comp_div (hs' : 0 < s') :
    correlation (f <| · / s) (g <| · / s') y = s' * correlation f g (y / (s / s')) := by
  have arg (μ) : y / (s / s') * (μ / s') = y * μ / s := by field
  simpa [correlation, ← div_eq_mul_inv, arg] using integral_comp_mul_right_Ioi
    (fun μ => f (y / (s / s') * μ) * g μ) 0 (inv_pos.2 hs')

/-! ### The trapezoid and its autocorrelation -/

/-- The mean of the indicator functions of the windows `(l, q l]` over `1 / l ∈ [1 / 2, 1)`. For
`μ > 0` the numbers `1 / l` of the windows that contain `μ` fill the interval from
`max (1 / 2) (1 / μ)` to `min 1 (q / μ)`, and the factor `2` is the inverse of the length of the
whole range. For `q ≥ 2` the graph is a trapezoid in the variable `1 / μ`: it rises from `0` to `1`
on `(1, 2]`, is `1` up to `q`, and falls to `0` on `(q, 2 q]`. -/
noncomputable def trapezoid (q μ : ℝ) : ℝ := 2 * max (min 1 (q * μ⁻¹) - max (1 / 2) μ⁻¹) 0

/-- The multiplicative autocorrelation `∫ φ (y μ) φ μ dμ` of the trapezoid `φ = trapezoid q`. As a
function of `y` it is the weight for sums over prime powers. -/
noncomputable def autocorrelation (q : ℝ) : ℝ → ℝ := correlation (trapezoid q) (trapezoid q)

theorem trapezoid_nonneg (q μ : ℝ) : 0 ≤ trapezoid q μ :=
  mul_nonneg (by norm_num) (le_max_right ..)

theorem trapezoid_le_one (q μ : ℝ) : trapezoid q μ ≤ 1 := by
  grw [trapezoid, min_le_left, ← le_max_left]
  norm_num

theorem autocorrelation_nonneg (q y : ℝ) : 0 ≤ autocorrelation q y :=
  integral_nonneg fun _ => mul_nonneg (trapezoid_nonneg ..) (trapezoid_nonneg ..)

@[fun_prop]
theorem measurable_trapezoid (q : ℝ) : Measurable (trapezoid q) := by
  unfold trapezoid
  fun_prop

/-- The autocorrelation is measurable: it is an integral with a parameter. -/
@[fun_prop]
theorem measurable_autocorrelation (q : ℝ) : Measurable (autocorrelation q) := by
  have integrand : StronglyMeasurable fun p : ℝ × ℝ =>
      trapezoid q (p.1 * p.2) * trapezoid q p.2 := by fun_prop
  exact integrand.integral_prod_right'.measurable

section Support

variable (hq : 0 < q)
include hq

/-- The trapezoid vanishes outside `(1, 2 q]`. -/
theorem support_trapezoid_subset : (trapezoid q).support ⊆ Ioc 1 (2 * q) := by
  intro μ (ne : trapezoid q μ ≠ 0)
  -- Some window contains `μ`: the interval whose length is measured is not empty.
  have lt : max (1 / 2) μ⁻¹ < min 1 (q * μ⁻¹) := by
    contrapose! ne
    simp [trapezoid, -one_div, ne]
  have rises : μ⁻¹ < 1 := (le_max_right ..).trans_lt (lt.trans_le (min_le_left ..))
  have falls : 1 / 2 < q * μ⁻¹ := (le_max_left ..).trans_lt (lt.trans_le (min_le_right ..))
  have pos : 0 < μ := inv_pos.1 (by nlinarith)
  have upper : μ < 2 * q := by
    field_simp at falls
    exact falls
  exact ⟨(inv_lt_one₀ pos).1 rises, upper.le⟩

/-- The autocorrelation vanishes outside `(0, 2 q]`. -/
theorem support_autocorrelation_subset : (autocorrelation q).support ⊆ Ioc 0 (2 * q) :=
  support_correlation_subset (support_trapezoid_subset hq) (support_trapezoid_subset hq)

/-- Only finitely many natural numbers `m` have a nonzero weight at `m / t`. -/
theorem autocorrelation_div_eq_zero {t : ℝ} (pos : 0 < t) {m : ℕ}
    (hm : m ∉ Finset.Iic ⌊2 * q * t⌋₊) : autocorrelation q (m / t) = 0 := by
  contrapose! hm
  simpa using Nat.le_floor ((div_le_iff₀ pos).1 (support_autocorrelation_subset hq hm).2)

end Support

/-! ### Mellin transforms of correlations -/

/-- The Mellin transform at `1` is the integral over `(0, ∞)`. -/
theorem mellin_ofReal_one (f : ℝ → ℝ) : mellin (ofReal ∘ f) 1 = ∫ y in Ioi 0, f y := by
  simp [mellin, integral_complex_ofReal]

open scoped Convolution in
/-- The Mellin transform of the correlation of `f` and `g` at `z` is the product of the transforms
of `f` at `z` and of `g` at `1 - z`. -/
theorem hasMellin_correlation {a b : ℂ} (hf : HasMellin (ofReal ∘ f) z a)
    (hg : HasMellin (ofReal ∘ g) (1 - z) b) : HasMellin (ofReal ∘ correlation f g) z (a * b) := by
  -- Put `y = exp x` and `μ = exp (-t)`. The integrand is the convolution of that for `g`,
  -- reflected, and that for `f`.
  let F (x : ℝ) := f x.exp * exp (z * x)
  let G (t : ℝ) := g t.exp * exp ((1 - z) * t)
  simp only [HasMellin, mellin_comp_exp] at hf hg
  obtain ⟨left : Integrable F volume, rfl⟩ := hf
  obtain ⟨right : Integrable G volume, rfl⟩ := hg
  have convolution_eq (x : ℝ) :
      correlation f g x.exp * exp (z * x) = ((G <| -·) ⋆[.mul ℝ ℂ] F) x := by
    rw [correlation, ← integral_comp_exp, ← integral_neg_eq_self, ← integral_complex_ofReal,
      ← integral_mul_const]
    congr with t
    simp [F, G, sub_eq_add_neg, Real.exp_add, mul_add, add_mul, exp_add, exp_neg, field]
  simp only [HasMellin, mellin_comp_exp, Function.comp, convolution_eq,
    integral_convolution _ right.comp_neg left, integral_neg_eq_self]
  exact ⟨right.comp_neg.integrable_convolution _ left, mul_comm ..⟩

/-! ### The transforms of the trapezoid and its autocorrelation -/

/-- The Mellin transform of the indicator function of `(a, b]`. -/
theorem hasMellin_indicator_Ioc {a b : ℝ} (pos : 0 < a) (le : a ≤ b) (z : ℂ) :
    HasMellin (ofReal ∘ (Ioc a b).indicator 1) z (∫ t in a..b, (t : ℂ) ^ (z - 1)) := by
  let power (t : ℝ) := (t : ℂ) ^ (z - 1)
  have integrable : IntervalIntegrable power volume a b :=
    intervalIntegral.intervalIntegrable_cpow (.inr (notMem_uIcc_of_lt pos (pos.trans_le le)))
  have positive : Ioc a b ⊆ Ioi 0 := fun t ht => pos.trans ht.1
  have integrand (t) :
      power t • ofReal ((Ioc a b).indicator 1 t) = (Ioc a b).indicator power t := by
    simp [indicator, apply_ite ofReal]
  simp only [HasMellin, MellinConvergent, mellin, Function.comp, integrand, power,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 positive]
  exact ⟨(integrable.1.integrable_indicator measurableSet_Ioc).integrableOn,
    (intervalIntegral.integral_of_le le).symm⟩

/-- For `y > 0` the trapezoid is twice the correlation of the indicator functions of `(1, q]` and
`(1 / 2, 1]`. -/
theorem trapezoid_eq_correlation (pos : 0 < y) :
    trapezoid q y = 2 * correlation ((Ioc 1 q).indicator 1) ((Ioc (1 / 2) 1).indicator 1) y := by
  -- The point `y u` lies in `(1, q]` if and only if `u` lies in `(1 / y, q / y]`. So the
  -- correlation is the length of the intersection `S` of this interval with `(1 / 2, 1]`.
  let S := Ioc (1 / 2) 1 ∩ Ioc y⁻¹ (q * y⁻¹)
  have positive : S ⊆ Ioi 0 := fun u ⟨mem, _⟩ => one_half_pos.trans mem.1
  have window (u) : y * u ∈ Ioc 1 q ↔ u ∈ Ioc y⁻¹ (q * y⁻¹) := by simp [field, mul_comm]
  have integrand (u) : (Ioc 1 q).indicator 1 (y * u) * (Ioc (1 / 2) 1).indicator 1 u =
      S.indicator (1 : ℝ → ℝ) u := by
    simp [S, indicator, window, ite_and, -mem_Ioc]
  have length : trapezoid q y = 2 * volume.real S := by simp [trapezoid, S, Ioc_inter_Ioc]
  simp only [length, correlation, integrand]
  rw [setIntegral_indicator (by measurability), inter_eq_right.2 positive]
  simp

variable (hq : 1 < q)
include hq

/-- For every `z` the Mellin integral of the trapezoid converges absolutely. It is twice the product
of the transforms of the intervals `(1, q]` at `z` and `(1 / 2, 1]` at `1 - z`. -/
theorem hasMellin_trapezoid (z : ℂ) : HasMellin (ofReal ∘ trapezoid q) z
    (2 * ((∫ t in 1..q, (t : ℂ) ^ (z - 1)) * ∫ t in (1 / 2 : ℝ)..1, (t : ℂ) ^ (-z))) := by
  have product := hasMellin_correlation (hasMellin_indicator_Ioc one_pos hq.le z)
    (hasMellin_indicator_Ioc one_half_pos one_half_lt_one.le (1 - z))
  simpa [HasMellin, mellin_comp_exp, trapezoid_eq_correlation, Real.exp_pos, mul_assoc,
    integral_const_mul, integrable_const_mul_iff] using product

/-- The dilates of the trapezoid are integrable. -/
theorem integrableOn_trapezoid_div (hs : 0 < s) :
    IntegrableOn (fun μ => trapezoid q (μ / s)) (Ioi 0) := by
  simp only [div_eq_mul_inv]
  rw [integrableOn_Ioi_comp_mul_right_iff _ _ (inv_pos.2 hs), zero_mul]
  simpa using! (hasMellin_trapezoid hq 1).1.re

/-- For every `z` the Mellin integral of the autocorrelation converges absolutely. It is the product
of the transforms of the trapezoid at `z` and at `1 - z`. -/
theorem hasMellin_autocorrelation (z : ℂ) : HasMellin (ofReal ∘ autocorrelation q) z
    (mellin (ofReal ∘ trapezoid q) z * mellin (ofReal ∘ trapezoid q) (1 - z)) :=
  hasMellin_correlation ⟨(hasMellin_trapezoid hq z).1, rfl⟩ ⟨(hasMellin_trapezoid hq _).1, rfl⟩

/-- The Mellin transform of the autocorrelation is entire, as the integral converges everywhere. -/
theorem differentiable_mellin_autocorrelation :
    Differentiable ℂ (mellin (ofReal ∘ autocorrelation q)) := by
  have integrable (z) : Integrable fun x : ℝ => autocorrelation q x.exp * exp (z * x) := by
    simpa [mellin_comp_exp] using (hasMellin_autocorrelation hq z).1
  rw [funext fun z => (mellin_comp_exp (ofReal ∘ autocorrelation q) z).2]
  exact differentiable_integral_mul_exp measurable_id (fun z _ => integrable z)
    fun z _ => integrable (1 - z)

/-! ### Values and zeros of the transforms -/

omit hq in
/-- For `0 < a < b` and `re z > 0` the integral of `t ^ (z - 1)` over `[a, b]` is not zero, since it
equals `(b ^ z - a ^ z) / z`. -/
theorem integral_cpow_ne_zero {a b : ℝ} (pos : 0 < a) (lt : a < b) (hz : 0 < z.re) :
    ∫ t in a..b, (t : ℂ) ^ (z - 1) ≠ 0 := fun zero => by
  have power : (b : ℂ) ^ z = a ^ z := by
    simpa [integral_cpow, hz, ne_zero_of_re_pos hz, sub_eq_zero] using zero
  exact (Real.rpow_lt_rpow pos.le lt hz).ne' <| by
    rw [← norm_cpow_eq_rpow_re_of_pos (pos.trans lt), power, norm_cpow_eq_rpow_re_of_pos pos]

/-- The integral of the trapezoid for `dμ / μ`. -/
theorem mellin_trapezoid_zero : mellin (ofReal ∘ trapezoid q) 0 = Real.log q := by
  norm_num [(hasMellin_trapezoid hq 0).2, cpow_neg_one, ← ofReal_inv,
    intervalIntegral.integral_ofReal, integral_inv_of_pos one_pos (one_pos.trans hq)]
  ring

/-- The integral of the trapezoid for `dμ`: the mean of the lengths `(q - 1) l` of the windows. -/
theorem integral_trapezoid : ∫ μ in Ioi 0, trapezoid q μ = 2 * ((q - 1) * Real.log 2) := by
  -- This is the Mellin transform at `z = 1`, whose two factors are elementary integrals.
  have first : ∫ t in 1..q, (t : ℂ) ^ (1 - 1 : ℂ) = q - 1 := by simp
  have second : ∫ t in (1 / 2 : ℝ)..1, (t : ℂ) ^ (-1 : ℂ) = Real.log 2 := by
    norm_num [cpow_neg_one, ← ofReal_inv, intervalIntegral.integral_ofReal]
  apply ofReal_injective
  calc _ = mellin (ofReal ∘ trapezoid q) 1 := (mellin_ofReal_one _).symm
    _ = 2 * ((q - 1) * Real.log 2) := by rw [(hasMellin_trapezoid hq 1).2, first, second]
    _ = _ := by norm_cast

/-- The integral of the autocorrelation is the product of the integrals of the trapezoid for `dμ`
and `dμ / μ`. -/
theorem integral_autocorrelation :
    ∫ y in Ioi 0, autocorrelation q y = (∫ μ in Ioi 0, trapezoid q μ) * Real.log q := by
  have product := (hasMellin_autocorrelation hq 1).2
  rw [sub_self, mellin_trapezoid_zero hq, mellin_ofReal_one, mellin_ofReal_one] at product
  exact_mod_cast product

/-- The Mellin transform of the trapezoid has no zero in the critical strip. -/
theorem mellin_trapezoid_ne_zero (hz : z.re ∈ Ioo 0 1) : mellin (ofReal ∘ trapezoid q) z ≠ 0 := by
  have second := integral_cpow_ne_zero (z := 1 - z) one_half_pos one_half_lt_one (by simp [hz.2])
  simpa [(hasMellin_trapezoid hq z).2, integral_cpow_ne_zero one_pos hq hz.1] using second

/-- The Mellin transform of the autocorrelation has no zero in the critical strip. -/
theorem mellin_autocorrelation_ne_zero (hz : z.re ∈ Ioo 0 1) :
    mellin (ofReal ∘ autocorrelation q) z ≠ 0 :=
  (hasMellin_autocorrelation hq z).2.trans_ne <| mul_ne_zero (mellin_trapezoid_ne_zero hq hz)
    (mellin_trapezoid_ne_zero hq (by simp [hz.1, hz.2]))

/-- On the line `re z = 1 / 2` the Mellin transform of the autocorrelation has positive real part:
it is the squared modulus of the transform of the trapezoid, which has no zero there. -/
theorem re_mellin_autocorrelation_pos (hz : z.re = 1 / 2) :
    0 < (mellin (ofReal ∘ autocorrelation q) z).re := by
  have reflect : 1 - z = conj z := by apply Complex.ext <;> norm_num [hz]
  have conj_eq :
      mellin (ofReal ∘ trapezoid q) (conj z) = conj (mellin (ofReal ∘ trapezoid q) z) := by
    -- In the variable `x = log y` the transform is `∫ φ (exp x) * exp (z x)`, with `φ` real.
    simp [mellin_comp_exp, ← integral_conj, ← exp_conj]
  simpa [(hasMellin_autocorrelation hq z).2, reflect, conj_eq, mul_conj] using
    mellin_trapezoid_ne_zero hq (z := z) (by norm_num [hz])

end Mellin
