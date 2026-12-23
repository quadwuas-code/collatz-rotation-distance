import Lib.CatZero.FiniteSum
import Lib.ValuedLattice.RealFiltration.Inner

/-!
# Filtrations with integer jumps, and approximation by them

This file reduces statements on filtrations to those whose jumps are integers in `[-R, R]`
(`HasIntegerJumps`), for which Harder–Narasimhan filtrations on `ℙ¹` are defined (steps 4 and 5 of
the overview). Here `L` is a complete metric lattice, with the dimension `val`, and a filtration `x`
is a decreasing family of steps `x_a ∈ L`, like the events `{X ≥ a}` of a random variable.

Main results: every filtration is at a bounded distance from one with integer jumps and no new steps
other than `⊤` and `⊥` (`StepsIn.exists_hasIntegerJumps`), so those with finitely many steps are
dense (`dense_isFinite`). For this, cut the jumps off at `± R` (`truncate`) and round them. Given
thresholds `b k ∈ (k - 1, k]`, the rounding has the step `x_{b k}` on `(k - 1, k]`
(`IsBounded.exists_rounding`). For integer jumps the Lovász extension
`lovasz χ x = ∫ (χ x_a - χ 0_a) da` of a function `χ` on `L` is a finite sum (`lovasz_eq_sum`); so
are the inner product with an indicator (`inner_indicator_eq_sum`) and the squared norm
(`norm_sq_eq_sum`).

Reference: Cornut, *On Harder-Narasimhan filtrations and their compatibility with tensor products*,
2018 (arXiv 1703.08047), 2.2.10; Lovász, *Submodular functions and convexity*, 1983.
-/

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone
open scoped NNReal RealInnerProductSpace

/-- The sum of the `n` odd steps `2 (c - j) - 1 = (c - j)² - (c - j - 1)²` telescopes. -/
theorem Finset.sum_range_two_mul_sub_sub_one (c : ℝ) (n : ℕ) :
    ∑ j ∈ range n, (2 * (c - j) - 1) = c ^ 2 - (c - n) ^ 2 := by
  induction n <;> grind [sum_range_succ, sum_range_zero]

/-! ### Integer jumps -/

namespace RealFiltration

variable {L : Type*} [CompleteMetricLattice L] {x y : RealFiltration L} {R S : ℕ}

/-- All jumps of the filtration are integers in `[-R, R]`, like the values of a bounded
integer-valued random variable. It is then determined by its steps at the integers. -/
structure HasIntegerJumps (x : RealFiltration L) (R : ℕ) : Prop where
  /-- The steps are constant on each interval `(k - 1, k]` with `k` an integer. -/
  step_ceil : ∀ a : ℝ, x.step ⌈a⌉ = x.step a
  /-- All jumps lie in `[-R, R]`. -/
  isBounded : x.IsBounded R

/-- A filtration with integer jumps in `[-R, R]` has finitely many steps. -/
theorem HasIntegerJumps.isFinite (hx : x.HasIntegerJumps R) : x.IsFinite := by
  -- Apart from `⊤` and `⊥`, the steps are taken at the finitely many integers in `(-R, R]`.
  refine StepsIn.isFinite (fun a => ?_)
    ((toFinite {⊤, ⊥}).union ((finite_Ioc (-R : ℤ) R).image fun k : ℤ => x.step k))
  by_cases mem : a ∈ Ioc (-R : ℝ) R
  · exact .inr ⟨⌈a⌉, by simpa [Int.lt_ceil, Int.ceil_le] using mem, hx.step_ceil a⟩
  · grind [hx.isBounded.top a, hx.isBounded.bot a]

/-! ### Constructions -/

/-- The filtration with steps `s ⌈a⌉` has its jumps in `[-R, S]` if `s (-R) = ⊤` and
`s (S + 1) = ⊥`. -/
theorem ofInt_mem_Icc {s : ℤ → L} (anti : Antitone s) (top : s (-R) = ⊤) (bot : s (S + 1) = ⊥) :
    ofInt anti top bot ∈ Icc (const (-R)) (const S) :=
  ⟨const_le_iff.2 (by simpa [ofInt, Int.ceil_neg]),
    le_const_iff.2 fun a ha => eq_bot_mono (anti (Int.lt_ceil.2 (by simpa using ha))) bot⟩

/-- The filtration with steps `s ⌈a⌉` has integer jumps in `[-R, R]` if `s (-R) = ⊤` and
`s (R + 1) = ⊥`. -/
theorem hasIntegerJumps_ofInt {s : ℤ → L} (anti : Antitone s) (top : s (-R) = ⊤)
    (bot : s (R + 1) = ⊥) : (ofInt anti top bot).HasIntegerJumps R :=
  ⟨by simp [ofInt], ofInt_mem_Icc ..⟩

/-- **Rounding.** Let `x` have jumps in `[-R, R]`, and choose a threshold `b k` in each interval
`(k - 1, k]`, `k ∈ ℤ`. There is a filtration `z` with integer jumps in `[-R, R]` whose step on
`(k - 1, k]` is the step of `x` at `b k`; for `b k = k` it has the jumps of `x` rounded down. Each
jump moves by at most `1`, so `dist x z` is at most the square root of the total dimension. -/
theorem IsBounded.exists_rounding (h : x.IsBounded R) (b : ℤ → ℝ)
    (hb : ∀ k : ℤ, b k ∈ Ioc (k - 1 : ℝ) k) : ∃ z : RealFiltration L,
    z.HasIntegerJumps R ∧ (∀ a, z.step a = x.step (b ⌈a⌉)) ∧ dist x z ≤ √(val (⊤ : L)) := by
  let z := ofInt (s := fun k => x.step (b k)) (m := -R) (n := R + 1)
    (antitone_int_of_succ_le fun k => x.antitone_step (by grind [hb k, hb (k + 1)]))
    (h.top _ (by simpa using (hb (-R)).2)) (h.bot _ (by simpa using (hb (R + 1)).1))
  -- The threshold `b ⌈a⌉` lies between `a - 1` and `a + 1`.
  have above : x ≤ z.shift 1 :=
    fun a => x.antitone_step (by linarith [(hb ⌈a - 1⌉).2, Int.ceil_lt_add_one (a - 1)])
  have below : z ≤ x.shift 1 :=
    fun a => x.antitone_step (by linarith [(hb ⌈a⌉).1, Int.le_ceil a])
  exact ⟨z, hasIntegerJumps_ofInt .., fun _ => rfl,
    by simpa using dist_le_of_le_shift zero_le_one above below⟩

/-- A finite filtration can be rounded to integer jumps without lowering a Lovász extension. Let `x`
have finitely many steps, all in `𝒟`, and jumps in `[-R, R]`. There is a filtration `z` with integer
jumps in `[-R, R]` and steps in `𝒟`, with `lovasz χ x ≤ lovasz χ z` and
`dist x z ≤ √(val (⊤ : L))`. -/
theorem IsFinite.exists_hasIntegerJumps_lovasz_le (fin : x.IsFinite) (bounded : x.IsBounded R)
    {𝒟 : Set L} (steps : x.StepsIn 𝒟) (χ : L → ℝ) :
    ∃ z : RealFiltration L, z.HasIntegerJumps R ∧ z.StepsIn 𝒟 ∧
      lovasz χ x ≤ lovasz χ z ∧ dist x z ≤ √(val (⊤ : L)) := by
  -- Choose each threshold `b k` where `χ` is largest on the steps of `x` over `(k - 1, k]`.
  have best (k : ℤ) : ∃ b ∈ Ioc (k - 1 : ℝ) k, ∀ a ∈ Ioc (k - 1 : ℝ) k, χ (x.step a) ≤
      χ (x.step b) := by
    simpa only [exists_mem_image, forall_mem_image] using! exists_max_image
      (x.step '' Ioc (k - 1 : ℝ) k) χ (fin.subset (image_subset_range ..)) (by simp)
  choose b mem max using best
  obtain ⟨z, integer, step_eq, near⟩ := bounded.exists_rounding b mem
  have le (a) : χ (x.step a) ≤ χ (z.step a) := step_eq a ▸ max ⌈a⌉ a (Int.ceil_eq_iff.1 rfl)
  refine ⟨z, integer, fun a => step_eq a ▸ steps _, ?_, near⟩
  exact integral_mono (fin.integrable_sub χ) (integer.isFinite.integrable_sub χ) fun a =>
    sub_le_sub_right (le a) _

/-- The dimension of one filtration modulo another, `relVal x y = ∫ relVal x_a y_a da`, is
positively homogeneous. -/
theorem relVal_smul (c : ℝ≥0) (x y : RealFiltration L) :
    relVal (c • x) (c • y) = c * relVal x y := by
  simp [relVal, val_eq_mean, ← RealFiltration.smul_inf, mean_smul, mul_sub]

/-! ### Integrals as finite sums

Let the jumps of `x` be integers (`ceil`) in `[-R, S]` (`bounds`). The integers `c` of `(-R, S]` are
counted downwards, as `c = S - j` with `j < S + R`. This suits the Harder–Narasimhan filtrations of
`New.Foundations.Sections`, whose step at `S - j` is spanned by polynomials of degree at most
`j`. -/

section Sum

variable (ceil : ∀ a : ℝ, x.step ⌈a⌉ = x.step a) (bounds : x ∈ Icc (const (-R)) (const S))
  {χ : L → ℝ} (bot : χ ⊥ = 0)
include ceil bot

/-- **Integrals over the levels as finite sums.** Let `χ ⊥ = 0`, let the jumps of `x` be integers
`≥ -R`, and let `χ x_a = 0` for `a > S`, as holds if the jumps are at most `S`. The integral of
`χ x_a - χ 0_a` against a continuous weight `w` is the sum of the `χ x_c` at the integers
`c = S - j` of `(-R, S]`, times the integrals of `w` over `(c - 1, c]`, less `χ ⊤` times the
integral of `w` over `(-R, 0]`. The weight `1` gives the Lovász extension; for `χ = val` the weight
`2 a` gives the squared norm. -/
theorem integral_mul_sub_eq_sum (low : const (-R) ≤ x)
    (high : ∀ a > (S : ℝ), χ (x.step a) = 0) {w : ℝ → ℝ} (hw : Continuous w) :
    ∫ a, w a * (χ (x.step a) - χ (step 0 a)) =
      ∑ j ∈ Finset.range (S + R), (∫ a in (S - j - 1)..(S - j), w a) * χ (x.step (S - j)) -
        (∫ a in -R..0, w a) * χ ⊤ := by
  -- The integrand is a combination of the restrictions of `w` to these intervals.
  let box (p q : ℝ) := (Ioc p q).indicator w
  have steps (a) : box (-R) S a * χ (x.step a) =
      ∑ j ∈ Finset.range (S + R), box (S - j - 1) (S - j) a * χ (x.step (S - j)) := by
    have unit (j : ℕ) : a ∈ Ioc (S - j - 1 : ℝ) (S - j) ↔ ⌈a⌉ = S - j := by simp [Int.ceil_eq_iff]
    have range : a ∈ Ioc (-R : ℝ) S ↔ ⌈a⌉ ∈ Ioc (-R : ℤ) S := by simp [Int.lt_ceil, Int.ceil_le]
    simp only [box, indicator_apply, unit, range]
    split_ifs with inside
    · -- Only the unit interval that holds `a` counts, and there `x_a = x_{S - j}`.
      obtain ⟨j, lt, top⟩ : ∃ j < S + R, ⌈a⌉ = S - j := ⟨(S - ⌈a⌉).toNat, by grind⟩
      simp [top, lt, ← ceil a]
    · -- No unit interval holds `a`.
      rw [zero_mul, Finset.sum_eq_zero (by grind)]
  have boxes (a) : w a * (χ (x.step a) - χ (step 0 a)) =
      box (-R) S a * χ (x.step a) - box (-R) 0 a * χ ⊤ := by
    -- Here `χ 0_a` is `χ ⊤` for `a ≤ 0` and zero after. Compare on `(-R, 0]` and `(0, S]`; outside
    -- them `χ x_a = χ 0_a`, by `top` on the left and by `high` on the right.
    have top (le : a ≤ -R) : x.step a = ⊤ := const_le_iff.1 ((const_mono le).trans low)
    simp only [box, indicator_apply, step_zero, apply_ite χ, bot]
    grind [R.cast_nonneg (α := ℝ), S.cast_nonneg (α := ℝ)]
  have integrable (p q c) : Integrable (box p q · * c) :=
    (hw.integrableOn_Ioc.integrable_indicator measurableSet_Ioc).mul_const c
  have value {p q} (le : p ≤ q) (c) : ∫ a, box p q a * c = (∫ a in p..q, w a) * c := by
    simp [box, integral_mul_const, integral_indicator, intervalIntegral.integral_of_le le]
  -- Write the integrand as the combination of boxes, split the integral, and evaluate each term.
  simp only [boxes]
  simp only [steps]
  simp [integral_sub, integral_finsetSum, integrable_finsetSum, integrable, value]

include bounds

/-- **The Lovász extension as a finite sum.** Let `χ ⊥ = 0`, and let the jumps of `x` be integers in
`[-R, S]`. Then `lovasz χ x = ∑ χ x_c - R * χ ⊤`, summed over the integers `c = S - j` of
`(-R, S]`. -/
theorem lovasz_eq_sum_of_mem_Icc :
    lovasz χ x = ∑ j ∈ Finset.range (S + R), χ (x.step (S - j)) - R * χ ⊤ := by
  simpa [lovasz] using integral_mul_sub_eq_sum ceil bot bounds.1
    (le_const_iff.1 bounds.2 · · ▸ bot) continuous_one

omit bot in
/-- **The total weight of `T` as a finite sum.** For integer jumps in `[-R, S]` the inner product
with the indicator of `T` is `∑ val (T ⊓ x_c) - R * val T`, summed over the integers of
`(-R, S]`. -/
theorem inner_indicator_eq_sum (T : L) :
    ⟪indicator T, x⟫ = ∑ j ∈ Finset.range (S + R), val (T ⊓ x.step (S - j)) - R * val T := by
  simp [inner_indicator_eq_lovasz_val_inf, lovasz_eq_sum_of_mem_Icc ceil bounds, val_bot]

omit bot in
/-- **The squared norm as a finite sum.** For integer jumps in `[-R, S]` it is
`∑ (2 c - 1) val x_c + R² val ⊤`, summed over the integers `c = S - j` of `(-R, S]`; here `val x_c`
is the dimension of the step at `c` and `val ⊤` the total dimension. This is how squared norms
enter height bounds (`New.Model.Adelic.Pencil.Capacity`) and counts of linear conditions on
polynomials (`New.ModP.Plane.Inequality`). -/
theorem norm_sq_eq_sum : ‖x‖ ^ 2 =
    ∑ j ∈ Finset.range (S + R), (2 * (S - j) - 1) * val (x.step (S - j)) + R ^ 2 * val (⊤ : L) := by
  -- The squared norm is the second moment, and `2 a` has the integral `2 c - 1` over `(c - 1, c]`.
  have unit (c : ℝ) : 2 * ∫ a in (c - 1)..c, a = 2 * c - 1 := by grind [integral_id]
  have negative : 2 * ∫ a in (-R : ℝ)..0, a = -R ^ 2 := by grind [integral_id]
  have signs (a : ℝ) : |a| * tail x.step a = a * (val (x.step a) - val (step (L := L) 0 a)) := by
    grind [tail_eq, step_zero, val_bot]
  simp only [norm_def, dist_zero_sq_eq_integral, signs]
  rw [integral_mul_sub_eq_sum ceil val_bot bounds.1
    (le_const_iff.1 bounds.2 · · ▸ val_bot) continuous_id', mul_sub, Finset.mul_sum]
  simp only [← mul_assoc, unit, negative, neg_mul, sub_neg_eq_add]

end Sum

namespace HasIntegerJumps

/-! ### Closure properties -/

theorem zero : (0 : RealFiltration L).HasIntegerJumps 0 where
  step_ceil a := by simp [step_zero, Int.ceil_le]
  isBounded := by simp [IsBounded, const_zero]

theorem mono (hx : x.HasIntegerJumps R) (le : R ≤ S) : x.HasIntegerJumps S :=
  ⟨hx.step_ceil, hx.isBounded.mono (mod_cast le)⟩

theorem inf (hx : x.HasIntegerJumps R) (hy : y.HasIntegerJumps R) : (x ⊓ y).HasIntegerJumps R where
  step_ceil := by simp [step_inf, hx.step_ceil, hy.step_ceil]
  isBounded := ⟨le_inf hx.isBounded.1 hy.isBounded.1, inf_le_of_left_le hx.isBounded.2⟩

theorem sup (hx : x.HasIntegerJumps R) (hy : y.HasIntegerJumps R) : (x ⊔ y).HasIntegerJumps R where
  step_ceil := by simp [step_sup, hx.step_ceil, hy.step_ceil]
  isBounded := ⟨le_sup_of_le_left hx.isBounded.1, sup_le hx.isBounded.2 hy.isBounded.2⟩

/-- The truncation to `[-R, R]` of a filtration with integer jumps has integer jumps in
`[-R, R]`. -/
theorem truncate (hx : x.HasIntegerJumps S) (R : ℕ) : (x.truncate R).HasIntegerJumps R := by
  refine ⟨fun a => ?_, x.isBounded_truncate R⟩
  have low : (⌈a⌉ : ℝ) ≤ -R ↔ a ≤ -R := mod_cast Int.ceil_le (z := -R)
  have high : (⌈a⌉ : ℝ) ≤ R ↔ a ≤ R := mod_cast Int.ceil_le (z := R)
  simp [step_truncate, low, high, hx.step_ceil]

/-- Scaling by a natural number `n` turns integer jumps in `[-R, R]` into integer jumps in
`[-n R, n R]`. -/
theorem natCast_smul (hx : x.HasIntegerJumps R) (n : ℕ) :
    ((n : ℝ≥0) • x).HasIntegerJumps (n * R) := by
  obtain rfl | pos := n.eq_zero_or_pos
  · simpa using zero
  refine ⟨fun a => ?_, by simpa using hx.isBounded.smul n⟩
  -- An integer is at least `⌈a⌉ / n` if and only if it is at least `a / n`.
  have ceil : ⌈(⌈a⌉ / n : ℝ)⌉ = ⌈a / n⌉ := eq_of_forall_ge_iff fun k => by
    simp only [Int.ceil_le, div_le_iff₀ (Nat.cast_pos.2 pos : (0 : ℝ) < n)]
    exact_mod_cast Int.ceil_le
  simp [step_smul, pos.ne', ← hx.step_ceil (_ / _), ceil]

/-- Let the jumps of `x` be integers in `[-R, R]` and `c ≠ 0`. Then `y = c • x` if the means agree
and each step `R - j` of `x` lies in the step `c (R - j)` of `y`. -/
theorem eq_smul (hx : x.HasIntegerJumps R) {c : ℝ≥0} (ne : c ≠ 0) (means : y.mean = c * x.mean)
    (le : ∀ j : ℕ, x.step (R - j) ≤ y.step (c * (R - j))) : y = c • x := by
  -- The means agree, so the inclusion `c • x ≤ y` suffices.
  refine (eq_of_le_of_mean_le (fun a => ?_) (by rw [mean_smul, means])).symm
  rw [step_smul ne]
  obtain high | low := lt_or_ge (R : ℝ) (a / c)
  · simp [hx.isBounded.bot _ high]
  -- The step at `a / c` is that at its ceiling `R - j`.
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ⌈a / c⌉ + j = R := Int.le.dest (Int.ceil_le.2 (mod_cast low))
  have ceil_eq : (⌈a / c⌉ : ℝ) = R - j := eq_sub_of_add_eq (mod_cast hj)
  have level : a ≤ c * (R - j) :=
    (div_le_iff₀' (by positivity)).1 ((Int.le_ceil _).trans_eq ceil_eq)
  grw [← hx.step_ceil, ceil_eq, le, y.antitone_step level]

/-! ### Sums over `(-R, R]` -/

/-- For integer jumps in `[-R, R]` and `χ ⊥ = 0` the Lovász extension is
`∑ χ x_c - R * χ ⊤`, summed over the integers `c = R - j` of `(-R, R]`. -/
theorem lovasz_eq_sum (hx : x.HasIntegerJumps R) {χ : L → ℝ} (bot : χ ⊥ = 0) :
    lovasz χ x = ∑ j ∈ Finset.range (2 * R), χ (x.step (R - j)) - R * χ ⊤ :=
  two_mul R ▸ lovasz_eq_sum_of_mem_Icc hx.step_ceil hx.isBounded bot

/-- If `x` and `x ⊓ y` have integer jumps in `[-R, R]`, the dimension of `x` modulo `y` is the sum
of those of the steps at the integers of `(-R, R]`. -/
theorem relVal_eq_sum (hx : x.HasIntegerJumps R) (meet : (x ⊓ y).HasIntegerJumps R) :
    relVal x y = ∑ j ∈ Finset.range (2 * R), relVal (x.step (R - j)) (y.step (R - j)) := by
  simp [relVal, val_eq_mean, mean, hx.lovasz_eq_sum val_bot, meet.lovasz_eq_sum val_bot, step_inf]

end HasIntegerJumps

/-! ### Density -/

section StepsIn

variable {𝒟 : Set L} (steps : x.StepsIn 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟)
include steps top bot

/-- A filtration with steps in a set `𝒟` that contains `⊤` and `⊥` is within `1 + √(val ⊤)` of a
filtration with integer jumps and steps in `𝒟`. The two terms are the errors of truncating and of
rounding, which make no new steps other than `⊤` and `⊥`. -/
theorem StepsIn.exists_hasIntegerJumps :
    ∃ y R, HasIntegerJumps y R ∧ y.StepsIn 𝒟 ∧ dist x y ≤ 1 + √(val (⊤ : L)) := by
  obtain ⟨R, cut : dist (x.truncate R) x < 1⟩ :=
    (Metric.tendsto_nhds.1 x.tendsto_truncate 1 one_pos).exists
  obtain ⟨y, integer, step_eq, rounded⟩ := (x.isBounded_truncate R).exists_rounding (↑) (by simp)
  refine ⟨y, R, integer, fun a => step_eq a ▸ steps.truncate top bot R _, ?_⟩
  grw [dist_triangle_left x y (x.truncate R), cut, rounded]

/-- A filtration with steps in a set `𝒟` that contains `⊤` and `⊥` is a limit of bounded filtrations
with finitely many distinct steps, all in `𝒟`. -/
theorem StepsIn.mem_closure :
    x ∈ closure {y : RealFiltration L | y.IsFinite ∧ y.StepsIn 𝒟 ∧ ∃ R, y.IsBounded R} := by
  -- Approximate a large multiple of `x`, and divide.
  refine Metric.mem_closure_iff.2 fun ε pos => ?_
  obtain ⟨t, t_pos, small⟩ := exists_pos_mul_lt pos (1 + √(val (⊤ : L)))
  lift t to ℝ≥0 using t_pos.le
  obtain ⟨y, R, integer, mem, near⟩ := (steps.smul top bot t⁻¹).exists_hasIntegerJumps top bot
  refine ⟨t • y, ⟨integer.isFinite.smul t, mem.smul top bot t, _, integer.isBounded.smul t⟩, ?_⟩
  grw [← smul_inv_smul₀ (mod_cast t_pos.ne' : t ≠ 0) x, dist_smul_smul, near, mul_comm, small]

end StepsIn

/-- The filtrations with finitely many distinct steps are dense. -/
theorem dense_isFinite : Dense {x : RealFiltration L | x.IsFinite} := fun _ =>
  closure_mono (fun _ => And.left) (StepsIn.mem_closure (𝒟 := univ) mem_univ trivial trivial)

end RealFiltration
