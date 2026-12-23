import Mathlib

/-!
# Tonelli's theorem for products, and independent geometric variables

For finitely many measurable functions of one variable each with values in `[0, ∞]`, and a σ-finite
measure, the integral of the product is the product of the integrals
(`MeasureTheory.lintegral_fin_prod`), and the same holds for sums
(`ENNReal.tsum_pi_prod`). In the language of probability, the mean of a product of independent
random variables is the product of the means. This gives Chernoff's bound for the probability that
a linear combination of such variables with values in `ℕ` is small (`tsum_prod_le_exp`).

A *geometric variable* with the ratio `exp (-t)`, `t > 0`, takes the value `n` with a probability
proportional to `exp (-t n)` (`geometricProb`). It is at least `x` with probability at most
`exp (-t x)` (`tsum_ite_geometricProb_le`), and for `t + k > 0` the mean of `exp (-k n)` is at most
`exp (max k 0)` times `t / (t + k)`, the mean for an exponential variable of rate `t`
(`tsum_geometricProb_mul_exp_le`).

Geometric variables serve as random exponents of monomials, in
`New.Vojta.AuxiliaryPolynomial.Gibbs` and `New.Corollaries.Subspace.AuxiliaryPolynomial`.
-/

open scoped ENNReal

/-- **Tonelli's theorem** for a product of measurable functions of one variable each, with values in
`[0, ∞]`: for a σ-finite measure, the integral of `∏ i, f i (x i)` is the product of the integrals
of the `f i`. -/
theorem MeasureTheory.lintegral_fin_prod {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] {n : ℕ} {f : Fin n → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂.pi (fun _ ↦ μ) = ∏ i, ∫⁻ a, f i a ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Split off the first variable.
    rw [← (measurePreserving_piFinSuccAbove _ 0).symm.lintegral_comp (by fun_prop),
      Fin.prod_univ_succ, ← ih (hf ·.succ),
      ← lintegral_prod_mul (hf 0).aemeasurable (Measurable.aemeasurable (by fun_prop))]
    simp [Fin.prod_univ_succ]

open MeasureTheory in
/-- Tonelli's theorem for series with terms in `[0, ∞]`: the sum over all tuples `b` of
`∏ l, g l (b l)` is the product over `l` of the sums of the `g l`. -/
theorem ENNReal.tsum_pi_prod {ι α : Type*} [Fintype ι] [Countable α] (g : ι → α → ℝ≥0∞) :
    ∑' b : ι → α, ∏ l, g l (b l) = ∏ l, ∑' a, g l a := by
  -- Number the indices, and integrate for the counting measure.
  let e := (Fintype.equivFin ι).symm
  let _ : MeasurableSpace α := ⊤
  rw [← (e.arrowCongr (.refl α)).tsum_eq]
  simpa [lintegral_countable', ← e.prod_comp] using
    lintegral_fin_prod .count (f := fun i ↦ g (e i)) fun _ ↦ .of_discrete

open Real
open ENNReal (ofReal)

/-- A real series of nonnegative terms has the same sum in `[0, ∞]`. -/
theorem HasSum.tsum_ofReal_eq {σ : Type*} {f : σ → ℝ} {S : ℝ} (series : HasSum f S)
    (nonneg : ∀ n, 0 ≤ f n) : ∑' n, ofReal (f n) = ofReal S := by
  rw [← ENNReal.ofReal_tsum_of_nonneg nonneg series.summable, series.tsum_eq]

/-! ### Geometric series -/

/-- For `a, b > 0` the quotient `(1 - exp (-a)) / (1 - exp (-b))` is at most `a / b`, times
`exp (b - a)` if `a < b`. -/
theorem Real.one_sub_exp_neg_div_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 - exp (-a)) / (1 - exp (-b)) ≤ a / b * exp (max (b - a) 0) := by
  -- The slope `(exp x - 1) / x` of a chord of the convex function `exp` increases with `x`.
  have slope {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (le : x ≤ y) :
      (exp x - 1) / x ≤ (exp y - 1) / y := by
    simpa using convexOn_exp.secant_mono (a := 0) trivial trivial trivial hx hy le
  rw [div_le_iff₀ (by simpa)]
  obtain le | le := le_total a b
  · simpa [le, exp_neg, exp_sub, field, sub_mul, mul_comm b] using slope ha.ne' hb.ne' le
  · have reflected := slope (x := -a) (y := -b) (by grind) (by grind) (neg_le_neg le)
    simp [le, field] at reflected ⊢
    linarith

/-! ### Geometric variables -/

/-- The probability `(1 - exp (-t)) exp (-t n)` that a geometric variable with the ratio `exp (-t)`
takes the value `n`. Such a variable is the integer part of `X / t`, for an exponential variable
`X` of rate one. -/
noncomputable def geometricProb (t : ℝ) (n : ℕ) : ℝ≥0∞ :=
  (1 - ofReal (exp (-t))) * ofReal (exp (-t)) ^ n

section One

variable {t k : ℝ} (ht : 0 < t)
include ht

/-- A geometric variable of ratio `exp (-t)` is at least `n` with probability `exp (-t) ^ n`. -/
theorem tsum_ite_geometricProb_eq (n : ℕ) :
    ∑' s, (if n ≤ s then geometricProb t s else 0) = ofReal (exp (-t)) ^ n := by
  -- The first `n` terms vanish. The others are `exp (-t) ^ n` times the terms of the whole
  -- geometric series, whose sum is one.
  have ratio_lt : ofReal (exp (-t)) < 1 := by simpa
  rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := n), Finset.sum_eq_zero (by grind)]
  simp [geometricProb, pow_add, ← mul_assoc, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
    ENNReal.mul_inv_cancel (tsub_pos_of_lt ratio_lt).ne']

/-- A geometric variable of ratio `exp (-t)` is at least `x`, a real number, with probability at
most `exp (-t x)`. -/
theorem tsum_ite_geometricProb_le (x : ℝ) :
    ∑' n : ℕ, (if x ≤ n then geometricProb t n else 0) ≤ ofReal (exp (-(t * x))) := by
  -- The condition says that `n` is at least `N = ⌈x⌉`.
  let N := ⌈x⌉₊
  calc _ = ofReal (exp (-t)) ^ N := by simp only [← Nat.ceil_le, tsum_ite_geometricProb_eq ht, N]
    _ = ofReal (exp (-(t * N))) := by
        rw [← ENNReal.ofReal_pow (exp_nonneg _), ← exp_nat_mul, mul_neg, mul_comm]
    _ ≤ _ := by grw [← Nat.le_ceil x]

/-- Let `n` be a geometric variable of ratio `exp (-t)`, and let `t + k > 0`. The mean of
`exp (-k n)` is at most `t / (t + k)`, times `exp k` if `k > 0`. The fraction is the mean of
`exp (-k X / t)` for an exponential variable `X` of rate one, of which `n` is the integer part of
`X / t`. -/
theorem tsum_geometricProb_mul_exp_le (hk : 0 < t + k) :
    ∑' n, geometricProb t n * ofReal (exp (-(k * n))) ≤ ofReal (t / (t + k) * exp (max k 0)) := by
  -- This is a geometric series with the ratio `z`.
  let z := exp (-(t + k))
  have term_eq (n : ℕ) :
      geometricProb t n * ofReal (exp (-(k * n))) = (1 - ofReal (exp (-t))) * ofReal z ^ n := by
    simp [geometricProb, z, ← ENNReal.ofReal_pow, exp_nonneg, ← exp_nat_mul, mul_assoc,
      ← ENNReal.ofReal_mul, ← exp_add, mul_add, mul_comm k, add_comm]
  calc _ = ofReal ((1 - exp (-t)) / (1 - z)) := by
        rw [ENNReal.ofReal_div_of_pos (by simpa [z] using by linarith)]
        simp [term_eq, ENNReal.tsum_mul_left, ENNReal.ofReal_sub, z, exp_nonneg, div_eq_mul_inv]
    _ ≤ _ := by grw [one_sub_exp_neg_div_le ht hk, add_sub_cancel_left]

end One

/-! ### Independent variables -/

variable {σ : Type*} [Fintype σ]

/-- **Chernoff's bound.** Let the entries `a v ∈ ℕ` of a vector be independent, with the laws `q v`,
and let the mean of `exp (-k v * a v)` be at most `exp (g v)`. Then a set `T` of vectors on which
`∑ k v * a v ≤ x` has probability at most `exp (x + ∑ g v)`. -/
theorem tsum_prod_le_exp {q : σ → ℕ → ℝ≥0∞} {k g : σ → ℝ}
    (mean_le : ∀ v, ∑' n, q v n * ofReal (exp (-(k v * n))) ≤ ofReal (exp (g v))) {x : ℝ}
    {T : Set (σ →₀ ℕ)} (le : ∀ a ∈ T, ∑ v, k v * a v ≤ x) :
    ∑' a : T, ∏ v, q v (a.1 v) ≤ ofReal (exp (x + ∑ v, g v)) := by
  -- On `T` the function `exp (x - ∑ k v * a v)` is at least one, and its mean is a product.
  have exp_eq (y : σ → ℝ) :
      ofReal (exp (x + ∑ v, y v)) = ofReal (exp x) * ∏ v, ofReal (exp (y v)) := by
    simp [exp_add, exp_sum, ENNReal.ofReal_mul, ENNReal.ofReal_prod_of_nonneg, exp_nonneg]
  let f (a : σ → ℕ) := (∏ v, q v (a v)) * ofReal (exp (x + ∑ v, -(k v * a v)))
  calc _ ≤ ∑' a : T, f a.1 :=
        tsum_le_tsum fun a ↦ le_mul_of_one_le_right' (by simpa using le a a.2)
    _ ≤ ∑' a, f a :=
        tsum_comp_le_tsum_of_injective (DFunLike.coe_injective.comp Subtype.val_injective) f
    _ = ofReal (exp x) * ∏ v, ∑' n, q v n * ofReal (exp (-(k v * n))) := by
        simp only [f, exp_eq, ← ENNReal.tsum_pi_prod, ← ENNReal.tsum_mul_left,
          Finset.prod_mul_distrib, mul_left_comm]
    _ ≤ _ := by grw [mean_le, exp_eq]
