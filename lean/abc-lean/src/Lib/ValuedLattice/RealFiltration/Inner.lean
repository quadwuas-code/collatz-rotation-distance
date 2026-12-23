import Lib.CatZero.Opposite
import Lib.ValuedLattice.RealFiltration.Sum

/-!
# The inner product of filtrations and the lattice order

This file compares the inner product of filtrations with their order and their sum. The foundations
of the proof use it to tell from inner products whether filtrations are compatible with a grading
(`New.Foundations.Filtration.Split`). Here `L` is a complete metric lattice, with the dimension
`val`, and a filtration `x` is a decreasing family of steps `x_a ∈ L`, like the events `{X ≥ a}` of
a random variable. The sum `∔`, the indicator `1_S` and `const c` imitate those of random variables.

Main results. First, `⟪1_S, 1_T⟫ = val (S ⊓ T)` (`inner_indicator_indicator`). Second, if `x ≤ x'`,
then `⟪z, x'⟫ - ⟪z, x⟫` increases with `z` (`monotone_inner_sub`). This needs only the inequality
`d(x ⊓ y, x' ⊓ y')² + d(x ⊔ y, x' ⊔ y')² ≤ d(x, x')² + d(y, y')²` (`IsSortingLattice`), proved for
filtrations in `RealFiltration.Metric`. It gives Hölder's inequality for `L^∞` and `L¹`
(`inner_sub_inner_le`). Third, `⟪x, y ∔ z⟫ ≥ ⟪x, y⟫ + ⟪x, z⟫` is an equality if and only if it is
one with `1_{x_a}` in place of `x`, for all `a` (`splits_iff_forall_step`). It can be strict:
for three distinct lines `S`, `T`, `U` in a plane, `1_T ∔ 1_U = 1_⊤`, so `⟪1_S, 1_T ∔ 1_U⟫ = 1`,
while `⟪1_S, 1_T⟫ = ⟪1_S, 1_U⟫ = 0`.

Reference: for lattices of finite length, Cornut, *On Harder-Narasimhan filtrations and their
compatibility with tensor products*, 2018 (arXiv 1703.08047), 2.3.2, 2.3.5, 2.3.6.
-/

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace CatZeroCone

open IsSortingLattice

variable {X : Type*} [CatZeroCone X] [Lattice X] [IsSortingLattice X 2] {x x' : X}

/-- For `x ≤ x'` the difference `⟪z, x'⟫ - ⟪z, x⟫` increases with `z`. For random variables this is
the inequality `0 ≤ E (Z' - Z) (X' - X)` for `Z ≤ Z'` and `X ≤ X'`. -/
theorem monotone_inner_sub (le : x ≤ x') : Monotone fun z => ⟪z, x'⟫ - ⟪z, x⟫ :=
  fun z z' hz => by
    have sorted : dist z x ^ 2 + dist z' x' ^ 2 ≤ dist z x' ^ 2 + dist z' x ^ 2 := by
      simpa [hz, le] using sort z x' z' x
    simp only [dist_sq_eq] at sorted
    linarith

theorem norm_inf_le (x y : X) : ‖x ⊓ y‖ ≤ ‖x‖ + ‖y‖ := by
  simpa only [inf_idem, norm_def] using dist_inf_le x 0 y 0

theorem norm_sup_le (x y : X) : ‖x ⊔ y‖ ≤ ‖x‖ + ‖y‖ := by
  simpa only [sup_idem, norm_def] using dist_sup_le x 0 y 0

end CatZeroCone

namespace RealFiltration

variable {L : Type*} [CompleteMetricLattice L] (x y : RealFiltration L) (S T : L)

/-! ### Indicators and constants -/

/-- The inner product of the indicators of `S` and `T` is the dimension of `S ⊓ T`. -/
theorem inner_indicator_indicator : ⟪indicator S, indicator T⟫ = val (S ⊓ T) := by
  simp [inner_indicator_eq_lovasz_val_inf, lovasz_indicator, val_bot]

/-- The distance of two indicators is the square root of the distance in the lattice. -/
theorem dist_indicator_indicator : dist (indicator S) (indicator T) = √(dist S T) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := indicator S)), CatZeroCone.dist_sq_eq]
  simp only [← inner_self, inner_indicator_indicator, inf_idem, dist_eq_val_add_sub S T]

/-- The mean of `1_S` is the dimension of `S`. -/
theorem mean_indicator : (indicator S).mean = val S := by simp [mean, lovasz_indicator, val_bot]

/-- The indicator `1_S` depends continuously on `S`. -/
@[fun_prop] theorem continuous_indicator : Continuous (indicator : L → RealFiltration L) := by
  rw [continuous_iff_continuous_dist]
  simp only [dist_indicator_indicator]
  fun_prop

/-- The constant `c` has norm `|c| * √(val (⊤ : L))`. -/
theorem norm_const (c : ℝ) : ‖(const c : RealFiltration L)‖ = |c| * √(val (⊤ : L)) := by
  rw [← sq_eq_sq₀ (CatZeroCone.norm_nonneg _) (by positivity), mul_pow,
    Real.sq_sqrt (val_nonneg ⊤), ← inner_self, inner_const_right]
  simp [mean_const, sq, mul_assoc]

variable {x y} in
/-- If each of two filtrations lies below the translate of the other by `R ≥ 0`, like `|X - Y| ≤ R`,
they are at distance at most `R * √(val (⊤ : L))`. -/
theorem dist_le_of_le_shift {R : ℝ} (hR : 0 ≤ R) (hx : x ≤ y.shift R)
    (hy : y ≤ x.shift R) : dist x y ≤ R * √(val (⊤ : L)) := by
  -- Multiply out `0 ≤ E (Y + R - X) (X + R - Y) = R ^ 2 - E (X - Y) ^ 2`.
  have product : ⟪x, x.shift R⟫ - ⟪x, y⟫ ≤
      ⟪y.shift R, x.shift R⟫ - ⟪y.shift R, y⟫ := monotone_inner_sub hy hx
  have square : dist x y ^ 2 ≤ R ^ 2 * val (⊤ : L) := by
    simp only [shift_inner, inner_shift, mean_shift, inner_self] at product
    linarith [dist_sq_eq x y, inner_comm x y]
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt (val_nonneg ⊤)]

variable {x} in
/-- For `0 ≤ R`, a filtration with jumps in `[-R, R]` has norm at most `R * √(val (⊤ : L))`. -/
theorem IsBounded.norm_le {R : ℝ} (h : x.IsBounded R) (hR : 0 ≤ R) : ‖x‖ ≤ R * √(val (⊤ : L)) :=
  dist_le_of_le_shift hR h.2 fun a => by simpa [const, step_shift] using h.1 (a - R)

/-! ### Tails -/

/-- **Chebyshev's inequality**: the tail of `x` at `a`, like the probability of `X ≥ a` for `a > 0`
and of `X < a` for `a ≤ 0`, times `a ^ 2`, is at most the squared norm of `x`. -/
theorem tail_mul_sq_le (a : ℝ) : tail x.step a * a ^ 2 ≤ ‖x‖ ^ 2 := by
  -- Integrate only between `0` and `a`, where the tails are at least that at `a`.
  have le (b) (mem : b ∈ uIoc 0 a) : tail x.step a ≤ tail x.step b := by
    obtain ⟨_, le⟩ | ⟨lt, _⟩ := mem_uIoc.1 mem
    · grind [tail_eq, val_mono (x.antitone_step le)]
    · grind [tail_eq, val_mono (x.antitone_step lt.le)]
  calc _ = 2 * ∫ b in uIoc 0 a, |b - 0| ^ 1 * tail x.step a := by
        rw [integral_mul_const, integral_pow_abs_sub_uIoc]
        grind [sq_abs]
    _ ≤ 2 * ∫ b in uIoc 0 a, |b| * tail x.step b := by
        grw [setIntegral_mono_on (Continuous.integrableOn_uIoc (by fun_prop))
          x.integrable_mul.integrableOn measurableSet_uIoc fun b mem => by grw [le b mem]; simp]
    _ ≤ _ := by
        grw [norm_def, dist_zero_sq_eq_integral, setIntegral_le_integral x.integrable_mul
          (.of_forall fun b => mul_nonneg (abs_nonneg b) (tail_nonneg b))]

/-! ### Comparing inner products -/

/-- The difference `⟪x, y⟫ - ⟪x, y'⟫` is the Lovász extension at `x` of
`S ↦ ⟪1_S, y⟫ - ⟪1_S, y'⟫`. -/
theorem inner_sub_inner_eq_lovasz (y' : RealFiltration L) :
    ⟪x, y⟫ - ⟪x, y'⟫ = lovasz (fun S => ⟪indicator S, y⟫ - ⟪indicator S, y'⟫) x := by
  simp only [inner_eq_lovasz x, lovasz, ← integral_sub, integrable_inner_indicator_sub]
  simp only [sub_sub_sub_comm ⟪indicator (x.step _), y⟫ ⟪_, y⟫]

/-- **Hölder's inequality** for `L^∞` and `L¹`: if `z` lies between `-R` and `R`, then
`⟪z, x⟫ - ⟪z, y⟫ ≤ R E|x - y|`. Here `relVal x y`, the integral over `a` of the dimension of `x_a`
modulo `y_a`, stands for `E (x - y)⁺`. -/
theorem IsBounded.inner_sub_inner_le {z : RealFiltration L} {R : ℝ} (bounded : z.IsBounded R)
    (x y : RealFiltration L) : ⟪z, x⟫ - ⟪z, y⟫ ≤ R * (relVal x y + relVal y x) := by
  -- Compare `z` with `R` on the positive part of `x - y`, and with `-R` on the negative part.
  have positive : ⟪z, x⟫ - ⟪z, x ⊓ y⟫ ≤ ⟪const R, x⟫ - ⟪const R, x ⊓ y⟫ :=
    monotone_inner_sub inf_le_left bounded.2
  have negative : ⟪const (-R), y⟫ - ⟪const (-R), x ⊓ y⟫ ≤ ⟪z, y⟫ - ⟪z, x ⊓ y⟫ :=
    monotone_inner_sub inf_le_right bounded.1
  simp only [inner_comm (const _), inner_const_right] at positive negative
  simp only [relVal, val_eq_mean, inf_comm y]
  linarith

variable {x} in
/-- If `x` is nonnegative, that is `x_0 = ⊤`, then `⟪1_S, x⟫` increases with `S`. -/
theorem monotone_inner_indicator (h : x.step 0 = ⊤) : Monotone fun S => ⟪indicator S, x⟫ := by
  have mono : Monotone (indicator (L := L)) := fun S T le a => by grind [step_indicator]
  have sub_mono : Monotone fun S => ⟪indicator S, x⟫ - ⟪indicator S, const 0⟫ :=
    (monotone_inner_sub (const_le_iff.2 h)).comp mono
  simpa [const_zero] using sub_mono

variable {x T} in
/-- The filtration that `x` induces on `T` lies above the constant `c` if and only if `T ≤ x_c`,
like `X ≥ c` on the event `T`. -/
theorem const_le_restrict_iff {c : ℝ} : const c ≤ x.restrict T ↔ T ≤ x.step c :=
  const_le_iff.trans (Subtype.ext_iff.trans inf_eq_left)

variable {x T} in
/-- **The estimate behind Markov's inequality**: if `T ≤ x_c`, then `⟪1_T, x⟫`, the mean of the
filtration that `x` induces on `T`, is at least `c * val T`. -/
theorem mul_val_le_inner_indicator {c : ℝ} (h : T ≤ x.step c) : c * val T ≤ ⟪indicator T, x⟫ := by
  simpa only [mean_const, mean_restrict] using! mean_mono (const_le_restrict_iff.2 h)

/-- The filtrations whose step at `c` contains `T` form a closed set, as the filtration induced on
`T` depends continuously on `x`. -/
theorem isClosed_setOf_le_step (c : ℝ) : IsClosed {x : RealFiltration L | T ≤ x.step c} := by
  have continuous : Continuous (restrict · T) :=
    (LipschitzWith.mk_one fun _ _ => dist_mapLipschitz_le _).continuous
  simpa only [← const_le_restrict_iff] using isClosed_le continuous_const continuous

/-! ### Additivity -/

variable {x y} in
/-- **Additivity is tested on the steps.** One has `⟪x, y ∔ z⟫ = ⟪x, y⟫ + ⟪x, z⟫` if and only if
`⟪1_S, y ∔ z⟫ = ⟪1_S, y⟫ + ⟪1_S, z⟫` for every step `S` of `x`. -/
theorem splits_iff_forall_step {z : RealFiltration L} :
    Splits y z x ↔ ∀ a, Splits y z (indicator (x.step a)) := by
  -- The defect of additivity at `x` is the integral of the defects at its steps. These are
  -- nonnegative, so the integral vanishes if and only if almost all of them do.
  have ⟨integrable, defect⟩ := integrable_and_inner_coneAdd_sub y z x
  have ae : Splits y z x ↔ ∀ᵐ a, Splits y z (indicator (x.step a)) := by
    simpa only [← defect, EventuallyEq, Pi.zero_apply, sub_eq_zero] using
      integral_eq_zero_iff_of_nonneg (fun _ => sub_nonneg.2 (inner_add_inner_le ..)) integrable
  -- By left continuity pass from almost all steps to all.
  have closed : IsClosed {S | Splits y z (indicator S)} := isClosed_eq (by fun_prop) (by fun_prop)
  exact ae.trans ⟨x.step_mem_of_ae closed, .of_forall⟩

end RealFiltration
