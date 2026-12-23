import Definitions.NumberField.Place
import Lib.LinearAlgebra.Determinant.Bounds
import Lib.NumberField.Order

/-!
# Places of a number field

This file lets a local estimate be stated once for the infinite places and the primes of a number
field `K`. Averages over the places and the product formula (`Lib.NumberField.Place.Average`),
heights and the other files of this folder are built on it. The absolute value `w.abs` of a place
`w` extends the usual real or `p`-adic one of `ℚ`, so it is compatible with field extensions
(`Place.abs_algebraMap`); the local degree `[K_w : ℚ_p]` is the weight of `w` in sums instead. The
exponent `w.arch` is `1` at an infinite place and `0` at a prime, so that the triangle inequality
reads `|x + y| ≤ 2 ^ w.arch * max |x| |y|` at every place
(`AbsoluteValue.add_le_two_pow_arch_mul_max`).

For a prime `v`, `v.ord x` is the order of `x`, `v.p` the prime number `p` below `v`, and
`v.logNorm` the logarithm of its norm (`Lib.NumberField.Order`). The numbers `log |x|_v` form the
*value group*, written additively: the integer multiples of its *step* `(log p) / e`
(`valueGroupStep`), for `e` the ramification index. So a strict inequality between two of them
improves by one step (`Place.le_sub_valueGroupStep`). The variants of this lemma are used for the
simple poles and truncated counts in the proofs of abc and Vojta's inequality.

Reference: Bombieri, Gubler, Heights in Diophantine Geometry, 2006.
-/

open Module Function Real IsDedekindDomain

/-- The Leibniz bound in exponential form. If the entries of an `n × n` matrix satisfy
`|A i j| ≤ exp (a i + b j)`, then `|det A| ≤ exp (∑ a i + ∑ b j)`, up to a factor `n!` if `w` is
archimedean. -/
theorem AbsoluteValue.det_le_exp {K ι : Type*} [Field K] (w : AbsoluteValue K ℝ) [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι K} {a b : ι → ℝ} (hA : ∀ i j, w (A i j) ≤ exp (a i + b j)) :
    w A.det ≤ exp (∑ i, a i + ∑ j, b j + w.arch * log (Fintype.card ι).factorial) := by
  grw [w.apply_det_le (by simpa only [exp_add] using hA), ← exp_sum, ← exp_sum, ← exp_add,
    exp_add _ (_ * _), exp_nat_mul, ← le_exp_log, mul_comm]

namespace NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace Place

/-- The degree `[K_w : ℚ_p]` of the completion at `w` over the completion of `ℚ` below it. It is the
weight of `w` in the product formula and in heights. The local degrees of the places above a place
of `ℚ` add up to `[K : ℚ]`. It is defined without completions: as `mult` at an infinite place, and
as ramification index times inertia degree at a prime. -/
noncomputable def localDegree : Place K → ℕ
  | infinite v => v.mult
  | finite v => v.asIdeal.ramificationIdx (𝓞 ℚ) * v.asIdeal.inertiaDeg ℤ

/-- The step of the value group. At a prime above `p` with ramification index `e` it is
`(log p) / e = -log |π|` for a uniformiser `π`, the positive generator of the group of the
`log |x|`. At an infinite place it is zero. -/
noncomputable def valueGroupStep : Place K → ℝ
  | infinite _ => 0
  | finite v => log v.p / v.asIdeal.ramificationIdx (𝓞 ℚ)

theorem valueGroupStep_finite_pos (v : HeightOneSpectrum (𝓞 K)) : 0 < (finite v).valueGroupStep :=
  div_pos (log_pos (mod_cast v.prime_p.one_lt))
    (mod_cast v.asIdeal.ramificationIdx_pos _)

theorem valueGroupStep_nonneg : ∀ w : Place K, 0 ≤ w.valueGroupStep
  | infinite _ => le_rfl
  | finite v => (valueGroupStep_finite_pos v).le

/-- The absolute value of a place, extending the usual real or `p`-adic absolute value of `ℚ`. At an
infinite place it is `|σ x|` for a complex embedding `σ`. At a prime above `p` with ramification
index `e` it is `p ^ (-ord x / e)` for `x ≠ 0`; for example `|1 + i| = 2 ^ (-1 / 2)` at the prime of
`ℚ(i)` above `2`. -/
protected noncomputable def abs : Place K → AbsoluteValue K ℝ
  | infinite v => v.val
  | finite v => v.adicAbv (b := ⟨exp (finite v).valueGroupStep, (exp_pos _).le⟩)
      (by exact_mod_cast one_lt_exp_iff.mpr (valueGroupStep_finite_pos v))

/-- The exponent `1` at infinite places and `0` at finite ones (`AbsoluteValue.arch`). -/
noncomputable abbrev arch (w : Place K) : ℕ := w.abs.arch

@[simp] theorem arch_infinite (v : InfinitePlace K) : (infinite v).arch = 1 :=
  AbsoluteValue.arch_eq_one (v.map_natCast 2)

@[simp] theorem arch_finite (v : HeightOneSpectrum (𝓞 K)) : (finite v).arch = 0 :=
  ite_eq_left (v.isNonarchimedean_adicAbv _)

@[simp] theorem valueGroupStep_infinite (v : InfinitePlace K) :
    (infinite v).valueGroupStep = 0 := rfl

@[simp] theorem abs_infinite (v : InfinitePlace K) (x : K) : (infinite v).abs x = v x := rfl

@[simp] theorem under_infinite (v : InfinitePlace L) :
    (infinite v).under K = infinite (v.comap (algebraMap K L)) := rfl

@[simp] theorem under_finite (v : HeightOneSpectrum (𝓞 L)) :
    (finite v).under K = finite (v.under (𝓞 K)) := rfl

theorem under_self (w : Place K) : w.under K = w := by
  cases w <;> rfl

@[simp] theorem arch_under (w : Place L) : (w.under K).arch = w.arch := by
  cases w <;> simp

theorem localDegree_pos (w : Place K) : 0 < w.localDegree := by
  cases w with
  | infinite v => exact v.mult_pos
  | finite v => exact mul_pos (v.asIdeal.ramificationIdx_pos _) (v.asIdeal.inertiaDeg_pos ℤ)

/-- The step of the prime below `w` is the step of `w` times the relative ramification index. -/
theorem valueGroupStep_under (w : HeightOneSpectrum (𝓞 L)) :
    ((finite w).under K).valueGroupStep = w.asIdeal.ramificationIdx (𝓞 K) *
    (finite w).valueGroupStep := by
  have he : 0 < w.asIdeal.ramificationIdx (𝓞 K) := w.asIdeal.ramificationIdx_pos (𝓞 K)
  simp only [under_finite, valueGroupStep, w.p_under,
    (w.under (𝓞 K)).asIdeal.ramificationIdx_tower (R := 𝓞 ℚ) w.asIdeal, Nat.cast_mul]
  field_simp

/-- The step of the prime `p` of `ℚ` below `v` is `log p`. -/
theorem valueGroupStep_under_rat (v : HeightOneSpectrum (𝓞 K)) :
    ((finite v).under ℚ).valueGroupStep = log v.p := by
  rw [valueGroupStep_under]
  exact mul_div_cancel₀ _ (mod_cast (v.asIdeal.ramificationIdx_pos _).ne')

/-- At a prime `v` the local degree `e f` times the step `(log p) / e` is `log N(v) = f log p`. -/
theorem localDegree_mul_valueGroupStep (v : HeightOneSpectrum (𝓞 K)) :
    (finite v).localDegree * (finite v).valueGroupStep = v.logNorm := by
  rw [localDegree, Nat.cast_mul, mul_right_comm, ← valueGroupStep_under, valueGroupStep_under_rat,
    v.logNorm_eq_inertiaDeg_mul, mul_comm]

variable (K) in
/-- The step of a place is at most that of the place below it. -/
theorem valueGroupStep_le_valueGroupStep_under (w : Place L) :
    w.valueGroupStep ≤ (w.under K).valueGroupStep := by
  cases w with
  | infinite v => exact valueGroupStep_nonneg _
  | finite v =>
    rw [valueGroupStep_under]
    exact le_mul_of_one_le_left (valueGroupStep_nonneg _)
      (mod_cast v.asIdeal.ramificationIdx_pos (𝓞 K))

/-! ### The values at a prime -/

section Finite

variable (v : HeightOneSpectrum (𝓞 K))

theorem isNonarchimedean_abs_finite : IsNonarchimedean (finite v).abs :=
  v.isNonarchimedean_adicAbv _

/-- The `v`-adic absolute value with base `b` of a nonzero number of order `n` is `b ^ (-n)`. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.adicAbv_eq_exp {b : NNReal} (hb : 1 < b) {x : K}
    (hx : x ≠ 0) : v.adicAbv hb x = exp (-(v.ord x * log b)) :=
  calc v.adicAbv hb x = b ^ WithZero.log (v.valuation K x) :=
        congrArg NNReal.toReal (WithZeroMulInt.toNNReal_neg_apply hb.ne_bot (by simpa using hx))
    _ = _ := by
        rw [← rpow_intCast, rpow_def_of_pos (mod_cast hb.pos)]
        simp [HeightOneSpectrum.ord, Valuation.ord, mul_comm]

/-- At a prime, a nonzero number of order `n` has absolute value `exp (-n * step)`. -/
theorem abs_finite_eq_exp {x : K} (hx : x ≠ 0) :
    (finite v).abs x = exp (-(v.ord x * (finite v).valueGroupStep)) :=
  (v.adicAbv_eq_exp _ hx).trans congr(exp (-(_ * $(log_exp _))))

/-- At a prime, `log |x|` is minus the order of `x` times the step. For `x = 0` both sides are zero
by convention. -/
theorem log_abs_finite (x : K) :
    log ((finite v).abs x) = -(v.ord x * (finite v).valueGroupStep) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [abs_finite_eq_exp v hx, log_exp]

/-- The absolute value of a prime `v` orders numbers as the `v`-adic valuation does. -/
theorem abs_finite_le_iff {x y : K} :
    (finite v).abs x ≤ (finite v).abs y ↔ v.valuation K x ≤ v.valuation K y :=
  (WithZeroMulInt.toNNReal_strictMono (one_lt_exp_iff.mpr (valueGroupStep_finite_pos v))).le_iff_le

theorem abs_finite_le_one_iff {x : K} : (finite v).abs x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using abs_finite_le_iff v (x := x) (y := 1)

theorem abs_finite_lt_one_iff {x : K} : (finite v).abs x < 1 ↔ v.valuation K x < 1 := by
  simpa using (abs_finite_le_iff v (x := 1) (y := x)).not

theorem abs_finite_eq_one_iff {x : K} : (finite v).abs x = 1 ↔ v.valuation K x = 1 := by
  simp only [eq_iff_le_not_lt, abs_finite_le_one_iff, abs_finite_lt_one_iff]

/-- A number has absolute value at most `exp (n * step)` at a prime if and only if it has a pole of
order at most `n` there. -/
theorem abs_finite_le_exp_mul_valueGroupStep_iff {x : K} {n : ℤ} :
    (finite v).abs x ≤ exp (n * (finite v).valueGroupStep) ↔ v.valuation K x ≤ WithZero.exp n := by
  -- Both bounds are the values of a number `y` of order `-n`.
  obtain ⟨y, ne, ord_eq⟩ := v.exists_ord_eq K (-n)
  simpa [abs_finite_eq_exp v ne, v.valuation_eq_exp_neg_ord ne, ord_eq] using
    abs_finite_le_iff v (y := y)

/-- An algebraic integer has absolute value at most `1` at every prime. -/
theorem abs_finite_le_one_of_isIntegral {x : K} (hx : IsIntegral ℤ x) : (finite v).abs x ≤ 1 :=
  (abs_finite_le_one_iff v).mpr (v.valuation_le_one (⟨x, hx⟩ : 𝓞 K))

/-! ### The value group and its step

Here `w` is any place, and `v` is a prime. -/

/-- The value group of a place, written additively: the group of the numbers `log |x|` for `x ≠ 0`
in the completion. At a prime it consists of the integer multiples of the step. At an infinite place
it is all of `ℝ` and the step is `0`, so that the lemmas on steps hold there trivially. -/
noncomputable def valueGroup : Place K → AddSubgroup ℝ
  | infinite _ => ⊤
  | finite v => .zmultiples (finite v).valueGroupStep

variable (w : Place K) {a b : ℝ}

@[simp] theorem log_abs_mem (x : K) : log (w.abs x) ∈ w.valueGroup := by
  cases w <;> simp [valueGroup, log_abs_finite]

@[simp] theorem log_iSup_abs_mem {ι : Type*} [Finite ι] (x : ι → K) :
    log (⨆ i, w.abs (x i)) ∈ w.valueGroup := by
  cases isEmpty_or_nonempty ι
  · simp
  -- The supremum is attained.
  obtain ⟨i, attained⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ w.abs (x i))
  simp [← attained]

@[simp] theorem valueGroupStep_mem : w.valueGroupStep ∈ w.valueGroup := by
  cases w <;> simp [valueGroup]

@[simp] theorem arch_mul_mem (t : ℝ) : w.arch * t ∈ w.valueGroup := by cases w <;> simp [valueGroup]

/-- The value group is closed under multiplication by natural numbers. -/
theorem natCast_mul_mem (ha : a ∈ w.valueGroup) (n : ℕ) : n * a ∈ w.valueGroup := by
  simpa using nsmul_mem ha n

/-- **A strict inequality gains a step.** If `a < b` both lie in the value group, then `a` is at
most `b` minus the step of the value group. At an infinite place the step is zero. The lemmas below
are variants of this one. -/
theorem le_sub_valueGroupStep (ha : a ∈ w.valueGroup) (hb : b ∈ w.valueGroup) (lt : a < b) :
    a ≤ b - w.valueGroupStep := by
  obtain w | v := w
  · simpa using lt.le
  obtain ⟨⟨m, rfl⟩, n, rfl⟩ := And.intro ha hb
  have pos := valueGroupStep_finite_pos v
  simpa [← sub_one_mul, pos, le_sub_iff_add_le] using mod_cast (zsmul_lt_zsmul_iff_left pos).1 lt

/-- A positive element of the value group is at least the step. -/
theorem valueGroupStep_le (ha : a ∈ w.valueGroup) (pos : 0 < a) : w.valueGroupStep ≤ a :=
  sub_nonneg.1 (w.le_sub_valueGroupStep (zero_mem _) ha pos)

/-- If `x ≠ 0` and `|x| ≠ 1`, then `|log |x||` is at least the step. -/
theorem valueGroupStep_le_abs_log {x : K} (hx : x ≠ 0) (ne : w.abs x ≠ 1) :
    w.valueGroupStep ≤ |log (w.abs x)| :=
  w.valueGroupStep_le (by simp) (abs_pos.2 (log_ne_zero_of_pos_of_ne_one (w.abs.pos hx) ne))

/-- A strict bound for an absolute value gains a step: if `|x| < exp a` with `a` in the value group,
then `|x| ≤ exp (a - step)`. -/
theorem abs_le_exp_sub_valueGroupStep {x : K} (ha : a ∈ w.valueGroup) (lt : w.abs x < exp a) :
    w.abs x ≤ exp (a - w.valueGroupStep) := by
  obtain rfl | ne := eq_or_ne x 0
  · simp [exp_nonneg]
  rw [← log_lt_iff_lt_exp (w.abs.pos ne)] at lt
  exact le_exp_of_log_le (w.le_sub_valueGroupStep (w.log_abs_mem x) ha lt)

/-- No absolute value lies strictly between `exp (-step)`, that of a uniformiser, and `1`. -/
theorem abs_le_exp_neg_valueGroupStep {x : K} (lt : w.abs x < 1) :
    w.abs x ≤ exp (-w.valueGroupStep) := by
  simpa using w.abs_le_exp_sub_valueGroupStep (zero_mem _) (by simpa)

/-- A number of absolute value less than `exp step`, that of a simple pole, is integral at `v`. -/
theorem valuation_le_one_of_abs_lt {c : K} (lt : (finite v).abs c < exp (finite v).valueGroupStep) :
    v.valuation K c ≤ 1 := by
  simpa [abs_finite_le_one_iff] using abs_le_exp_sub_valueGroupStep _ (valueGroupStep_mem _) lt

/-- **A ball of numbers of given size.** Let `σ` be the step `-log |π|` at a prime with uniformiser
`π`, and `1` at an infinite place. For every real `y` there is a ball of radius `exp (-y - 2 σ)`
whose members are nonzero and have an order `-log |u|` in `(y, y + σ]`. -/
theorem exists_ball_neg_log_abs_sub_mem_Ioc (y : ℝ) :
    ∃ c : K, ∀ u, w.abs (u - c) ≤ exp (-y - 2 * (w.valueGroupStep + w.arch)) →
      u ≠ 0 ∧ -log (w.abs u) - y ∈ Set.Ioc 0 (w.valueGroupStep + w.arch) := by
  obtain w | v := w
  · -- At infinity the ball fits between `exp (-y - 1)` and `exp (-y)`, as `e + 2 < e ^ 2`. Take a
    -- rational centre.
    have room : exp (-y - 1) + exp (-y - 2) < exp (-y) - exp (-y - 2) := by
      simp only [exp_sub, show exp 2 = exp 1 ^ 2 by simp]
      field_simp
      nlinarith [exp_one_gt_two]
    obtain ⟨c, lower, upper⟩ := exists_rat_btwn room
    have abs_c : w c = c := by
      rw [w.map_ratCast, ← Rat.norm_cast_real, norm_of_nonneg (lower.le.trans' (by positivity))]
    refine ⟨c, fun u near ↦ ?_⟩
    have close : |w u - w c| ≤ exp (-y - 2) :=
      (w.1.abs_abv_sub_le_abv_sub u c).trans (by simpa using! near)
    have pos : 0 < w u := by grind [exp_pos (-y - 1)]
    have mem : -log (w u) - y ∈ Set.Ioc 0 1 := by
      grind [log_lt_iff_lt_exp (y := -y) pos, le_log_iff_exp_le (x := -y - 1) pos]
    simpa using And.intro (InfinitePlace.pos_iff.1 pos) mem
  · -- At a prime take a centre of the wanted order. The radius is smaller, so `|u| = |c|`.
    obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ioc (valueGroupStep_finite_pos v) (-y) 0).exists
    obtain ⟨c, ne, rfl⟩ := v.exists_ord_eq K m
    refine ⟨c, fun u near ↦ ?_⟩
    have lt : (finite v).abs (u - c) < (finite v).abs c := by
      grw [near, ← lt_log_iff_exp_lt ((finite v).abs.pos ne), log_abs_finite]
      grind [valueGroupStep_finite_pos v, arch_finite]
    have eq : (finite v).abs u = (finite v).abs c := by
      simpa using (isNonarchimedean_abs_finite v).add_eq_right_of_lt (by simp) lt
    exact ⟨fun zero ↦ by simpa [zero, ne] using eq.symm,
      by simpa [eq, log_abs_finite v c, neg_add_eq_sub] using hm⟩

/-- For every real `y` there is `c ≠ 0` such that `-log |c| - y` is positive, and at most the step
`(log p) / e` of the value group at a prime, and at most `1` at an infinite place. -/
theorem exists_neg_log_abs_sub_mem_Ioc (y : ℝ) :
    ∃ c : Kˣ, -log (w.abs c) - y ∈ Set.Ioc 0 (w.valueGroupStep + w.arch) :=
  have ⟨c, ball⟩ := w.exists_ball_neg_log_abs_sub_mem_Ioc y
  have ⟨ne, order⟩ := ball c (by simp [exp_nonneg])
  ⟨.mk0 c ne, order⟩

/-! ### Comparison with the `p`-adic and with Mathlib's absolute value -/

/-- At a prime above `p` the absolute value of `p` is `1 / p`: its order is the ramification index
`e`, and the step is `(log p) / e`. -/
theorem abs_finite_p : (finite v).abs v.p = (v.p : ℝ)⁻¹ := by
  have prime := v.prime_p
  rw [abs_finite_eq_exp v (mod_cast prime.ne_zero), v.ord_p, Int.cast_natCast,
    ← valueGroupStep_under, valueGroupStep_under_rat, exp_neg, exp_log (mod_cast prime.pos)]

/-- Mathlib's absolute value `FinitePlace.mk v` is the absolute value of the place `v` raised to the
local degree. -/
theorem abs_finite_pow_localDegree (x : K) :
    (finite v).abs x ^ (finite v).localDegree = FinitePlace.mk v x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [(localDegree_pos _).ne']
  calc (finite v).abs x ^ (finite v).localDegree = exp (-(v.ord x * v.logNorm)) := by
        rw [abs_finite_eq_exp v hx, ← exp_nat_mul, ← localDegree_mul_valueGroupStep]
        ring_nf
    _ = FinitePlace.mk v x := ((FinitePlace.norm_embedding v x).trans (v.adicAbv_eq_exp _ hx)).symm

end Finite

/-! ### Algebraic integers -/

/-- A number is an algebraic integer if and only if its absolute value is at most `1` at every
prime. -/
theorem isIntegral_iff_abs_finite_le_one {x : K} :
    IsIntegral ℤ x ↔ ∀ v, (finite v).abs x ≤ 1 := by
  refine ⟨fun hx v ↦ abs_finite_le_one_of_isIntegral v hx, fun hx ↦ ?_⟩
  obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x
    fun v ↦ (abs_finite_le_one_iff v).mp (hx v)
  exact a.isIntegral_coe

/-! ### Extensions -/

/-- The absolute value of a place restricts to that of the place below it. -/
@[simp] theorem abs_algebraMap (w : Place L) (x : K) :
    w.abs (algebraMap K L x) = (w.under K).abs x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  cases w with
  | infinite w => rfl
  | finite w =>
    -- The ramification index multiplies the order and divides the step.
    rw [abs_finite_eq_exp w (by simpa), w.ord_algebraMap, under_finite, abs_finite_eq_exp _ hx,
      ← under_finite, valueGroupStep_under]
    push_cast
    ring_nf

end Place

end NumberField
