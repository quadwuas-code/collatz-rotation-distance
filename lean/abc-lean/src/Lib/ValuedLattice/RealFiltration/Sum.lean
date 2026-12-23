import Lib.CatZero.Associativity
import Lib.ValuedLattice.RealFiltration.Metric

/-!
# The sum of two filtrations

This is the main file of the folder: filtrations have a sum `∔` and form a CAT(0) cone, in which the
proof computes from step 3 of the overview on, much as in a Hilbert space. A filtration `x` of a
complete metric lattice `L` is a decreasing left-continuous family of steps `x_a ∈ L` with finite
second moment, like the events `{X ≥ a}` of a random variable. Joins, meets and order are stepwise,
like `max`, `min` and `≤`; `x.shift c` is like `X + c`, and `const c` like a constant. In a lattice,
`uIcc S T` is the interval `[S ⊓ T, S ⊔ T]`.

For two flags, `∔` adds the jumps in a common adapted basis. In general `x ∔ y` is the only
filtration `z` with `x_a ⊓ y_b ≤ z_{a + b} ≤ x_a ⊔ y_b` (`eq_coneAdd_of_step_mem_uIcc`), and means
add (`mean_coneAdd`). The main result is the instance `CatZeroCone`. The idea is that of least
squares: the expression `‖x + y - z‖²`, multiplied out formally (`normSqAddSub`), is nonnegative and
vanishes at `z = x ∔ y`. Varying `x` and `y` to first order gives the mean of the sum and an upper
bound for its norm. The inequality `⟪w, x⟫ + ⟪w, y⟫ ≤ ⟪w, x ∔ y⟫` is one between means if `w` is an
indicator `1_S`: those of the filtrations induced on `S` (`restrict`); equality gives a distributive
law for steps (`inf_step_coneAdd_le`). In general integrate over the steps of `w`.

Reference: for lattices of finite length, Cornut, *On Harder-Narasimhan filtrations and their
compatibility with tensor products*, 2018 (arXiv 1703.08047), 2.2.3, 2.2.9, 2.3.5, 2.3.7.
-/

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace CatZeroCone

variable {L : Type*} [CompleteMetricLattice L]

namespace RealFiltration

variable {x y z x' y' : RealFiltration L}

/-- The meet `W` of the joins `x_t ⊔ y_s` with `t + s = a + b` contains `(x_a ⊔ W) ⊓ y_b`. -/
theorem sup_inf_le_iInf_sup (x y : RealFiltration L) (a b : ℝ) :
    let W := ⨅ t, x.step t ⊔ y.step (a + b - t)
    (x.step a ⊔ W) ⊓ y.step b ≤ W := le_iInf fun t => by
  obtain le | le := le_total t a
  · exact inf_le_of_left_le (sup_le (le_sup_of_le_left (x.antitone_step le)) (iInf_le _ t))
  · exact inf_le_of_right_le (le_sup_of_le_right (y.antitone_step (by linarith)))

/-- The meet of the joins `x_t ⊔ y_s` with `t + s = a + b` lies between the meet and the join of
`x_a` and `y_b`. -/
theorem iInf_sup_mem_uIcc (x y : RealFiltration L) (a b : ℝ) :
    ⨅ t, x.step t ⊔ y.step (a + b - t) ∈ uIcc (x.step a) (y.step b) :=
  ⟨(inf_le_inf_right _ le_sup_left).trans (sup_inf_le_iInf_sup ..), iInf_le_of_le a (by simp)⟩

/-- The sum `x ∔ y` is the filtration whose step at `c` is the meet of the `x_a ⊔ y_b` with
`a + b = c`. It is not associative in general. -/
@[irreducible] noncomputable instance : ConeAdd (RealFiltration L) where
  coneAdd x y :=
    have anti : Antitone fun c => ⨅ a, x.step a ⊔ y.step (c - a) :=
      fun _ _ le => iInf_mono fun a => sup_le_sup_left ((y.shift a).antitone_step le) _
    { step c := ⨅ a, x.step a ⊔ y.step (c - a)
      antitone_step := anti
      continuousWithinAt_step c := by
        -- The meet of the earlier steps lies below `x_a ⊔ y_{b - a}` for all `b < c`. Let `b → c`.
        refine anti.continuousWithinAt_Iio_of_iInf_le (le_iInf fun a => ?_)
        exact ge_of_tendsto (tendsto_const_nhds.sup_nhds ((y.shift a).continuousWithinAt_step c))
          (eventually_nhdsWithin_of_forall fun b lt => iInf₂_le_of_le b lt (iInf_le _ a))
      integrable_mul := by
        -- The sum lies between the meet and the join of `2 x` and `2 y`.
        refine anti.integrable_mul_of_mem_uIcc ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) fun c => ?_
        simpa only [add_halves, step_smul two_ne_zero] using!
          iInf_sup_mem_uIcc x y (c / 2) (c / 2) }

unseal instConeAdd

/-- The two inclusions `x_a ⊓ y_b ≤ (x ∔ y)_{a + b} ≤ x_a ⊔ y_b`, which characterise the sum
(`eq_coneAdd_of_step_mem_uIcc`). -/
theorem step_coneAdd_mem_uIcc (x y : RealFiltration L) (a b : ℝ) :
    (x ∔ y).step (a + b) ∈ uIcc (x.step a) (y.step b) :=
  iInf_sup_mem_uIcc x y a b

/-- The analogue of: if `X ≥ a` and `Y ≥ b`, then `X + Y ≥ a + b`. -/
theorem step_inf_step_le_step_coneAdd (x y : RealFiltration L) (a b : ℝ) :
    x.step a ⊓ y.step b ≤ (x ∔ y).step (a + b) :=
  (step_coneAdd_mem_uIcc ..).1

/-- The analogue of: if `X + Y ≥ a + b`, then `X ≥ a` or `Y ≥ b`. -/
theorem step_coneAdd_le_sup (x y : RealFiltration L) (a b : ℝ) :
    (x ∔ y).step (a + b) ≤ x.step a ⊔ y.step b :=
  (step_coneAdd_mem_uIcc ..).2

/-- Upper bounds add: where `x < a` and `y < b`, the sum is below any `c ≥ a + b`. As for events,
"where `x < a`" means modulo an element `J` above the step `{x ≥ a}`. -/
theorem step_coneAdd_le {J : L} {a b c : ℝ} (hx : x.step a ≤ J) (hy : y.step b ≤ J)
    (le : a + b ≤ c) : (x ∔ y).step c ≤ J :=
  ((x ∔ y).antitone_step le).trans ((step_coneAdd_le_sup ..).trans (sup_le hx hy))

/-- The sum is the greatest filtration `z` with `z_{a + b} ≤ x_a ⊔ y_b` for all `a`, `b`. -/
theorem le_coneAdd (h : ∀ a b, z.step (a + b) ≤ x.step a ⊔ y.step b) : z ≤ x ∔ y :=
  fun c => le_iInf fun a => by simpa using! h a (c - a)

/-- Let `f` keep joins. If it maps the steps of `x`, `y` into those of `u`, `v`, then it maps the
steps of `x ∔ y` into those of `u ∔ v`. -/
theorem map_step_coneAdd_le {L' : Type*} [CompleteMetricLattice L'] {f : L → L'}
    (map_sup : ∀ S T, f (S ⊔ T) = f S ⊔ f T) {u v : RealFiltration L'}
    (hx : ∀ a, f (x.step a) ≤ u.step a) (hy : ∀ a, f (y.step a) ≤ v.step a) (c : ℝ) :
    f ((x ∔ y).step c) ≤ (u ∔ v).step c :=
  le_iInf fun a => calc f ((x ∔ y).step c)
    _ ≤ f (x.step a ⊔ y.step (c - a)) := Monotone.of_map_sup map_sup (iInf_le _ a)
    _ = f (x.step a) ⊔ f (y.step (c - a)) := map_sup ..
    _ ≤ u.step a ⊔ v.step (c - a) := sup_le_sup (hx a) (hy _)

/-- The sum is monotone in both terms. -/
theorem coneAdd_mono (hx : x ≤ x') (hy : y ≤ y') : x ∔ y ≤ x' ∔ y' :=
  map_step_coneAdd_le (f := id) (fun _ _ => rfl) hx hy

/-! ### The sum as a least-squares solution

The expansion `normSqAddSub x y z ≥ 0` of `‖x + y - z‖²` vanishes at the sum. The mean of the sum
and a bound for its norm follow by varying `x` and `y` to first order. -/

/-- The expansion of `‖x + y - z‖²` vanishes at the sum `z = x ∔ y`. -/
theorem normSqAddSub_coneAdd (x y : RealFiltration L) : normSqAddSub x y (x ∔ y) = 0 := by
  have gap (q) : tripleGap x y (x ∔ y) q = 0 :=
    sub_eq_zero.2 (dist_add_dist_eq (sup_inf_le_iInf_sup ..) (step_coneAdd_le_sup ..))
  simp [integrable_and_integral_tripleGap, gap]

/-- Translating `x` by `c` changes the expansion of `‖x + y - z‖²` as for random variables. -/
theorem normSqAddSub_shift (x y z : RealFiltration L) (c : ℝ) :
    normSqAddSub (x.shift c) y z =
      normSqAddSub x y z + 2 * c * (x.mean + y.mean - z.mean) + c ^ 2 * val (⊤ : L) := by
  simp only [normSqAddSub, shift_inner, inner_shift, mean_shift]
  ring

/-- **The mean is additive.** -/
theorem mean_coneAdd (x y : RealFiltration L) : (x ∔ y).mean = x.mean + y.mean := by
  -- The expansion of `‖x + y - (x ∔ y)‖²` is zero, and no translation of `x` lowers it. So this
  -- quadratic function of the shift `t` has no linear term.
  have nonneg (t : ℝ) :
      0 ≤ val (⊤ : L) * (t * t) + 2 * (x.mean + y.mean - (x ∔ y).mean) * t + 0 := by
    linarith [normSqAddSub_nonneg (x.shift t) y (x ∔ y), normSqAddSub_shift x y (x ∔ y) t,
      normSqAddSub_coneAdd x y]
  simpa [discrim, sub_eq_zero, eq_comm (a := (x ∔ y).mean)] using discrim_le_zero nonneg

/-- The squared norm of `x ∔ y` is at most the expansion of `‖x + y‖²`. -/
protected theorem inner_coneAdd_self_le (x y : RealFiltration L) :
    ⟪x ∔ y, x ∔ y⟫ ≤ ⟪x, x⟫ + ⟪y, y⟫ + 2 * ⟪x, y⟫ := by
  set s := x ∔ y
  set N := ⟪x, x⟫ + ⟪y, y⟫ + 2 * ⟪x, y⟫
  refine sub_nonpos.1 (Real.nonpos_of_forall_two_mul_le_sq_mul (μ := 2 * N) fun t => ?_)
  -- Multiplying `x` and `y` by `t + 1` does not lower the expansion of `‖x + y - s‖²`, which is
  -- zero.
  have grown : normSqAddSub ((t + 1) • x) ((t + 1) • y) s =
      (t + 1) * normSqAddSub x y s + t * (N - ⟪s, s⟫) + t ^ 2 * N := by
    simp only [N, normSqAddSub, RealFiltration.inner_smul_left, RealFiltration.inner_smul_right,
      NNReal.coe_add, NNReal.coe_one]
    ring
  rw [normSqAddSub_coneAdd] at grown
  linarith [normSqAddSub_nonneg ((t + 1) • x) ((t + 1) • y) s]

/-! ### Superadditivity -/

/-- The filtration `S ⊓ x_a` that `x` induces on `S`, as a flag of a space induces one on a
subspace. -/
noncomputable def restrict (x : RealFiltration L) (S : L) : RealFiltration (Iic S) :=
  x.mapLipschitz
    { toFun T := ⟨S ⊓ T, inf_le_left⟩
      monotone' _ _ le := inf_le_inf_left S le
      map_top' := Subtype.ext (inf_top_eq S)
      map_bot' := Subtype.ext (inf_bot_eq S) }
    ((lipschitzWith_inf S).subtype_mk _)

/-- The mean of the filtration that `x` induces on `S` is `⟪1_S, x⟫`. -/
theorem mean_restrict (x : RealFiltration L) (S : L) : (x.restrict S).mean = ⟪indicator S, x⟫ :=
  (lovasz_mapLipschitz val x).trans (inner_indicator_eq_lovasz_val_inf x S).symm

/-- The sum of the filtrations that `x` and `y` induce on `S` lies below the filtration that `x ∔ y`
induces. For three lines `S`, `T`, `U` in a plane, `1_T` and `1_U` induce `0`, but `1_T ∔ 1_U = 1_⊤`
does not. -/
theorem restrict_coneAdd_restrict_le (x y : RealFiltration L) (S : L) :
    x.restrict S ∔ y.restrict S ≤ (x ∔ y).restrict S := fun c =>
  -- Its steps lie below `S`, and the inclusion of the elements below `S` keeps joins.
  le_inf (step _ c : Iic S).2 <| map_step_coneAdd_le (fun _ _ => rfl)
    (fun _ => inf_le_right) (fun _ => inf_le_right) c

/-- Let `δ z = ⟪z, x ∔ y⟫ - (⟪z, x⟫ + ⟪z, y⟫)` be the failure of `⟪z, ·⟫` to be additive on the sum
of `x` and `y`. Then `δ` at the indicator of the step `z_a` is integrable in `a`, with the integral
`δ z`. This reduces superadditivity, and its case of equality, to indicators. -/
theorem integrable_and_inner_coneAdd_sub (x y z : RealFiltration L) :
    let δ (w : RealFiltration L) := ⟪w, x ∔ y⟫ - (⟪w, x⟫ + ⟪w, y⟫)
    Integrable (fun a => δ (indicator (z.step a))) ∧ δ z = ∫ a, δ (indicator (z.step a)) := by
  -- Each `⟪z, u⟫` is the integral of a function `f u` of the level.
  intro δ
  let f (u : RealFiltration L) (a : ℝ) := ⟪indicator (z.step a), u⟫ - ⟪indicator (step 0 a), u⟫
  have integrable (u) : Integrable (f u) := integrable_inner_indicator_sub z u
  have integral (u) : ⟪z, u⟫ = ∫ a, f u a := inner_eq_lovasz z u
  -- The terms for the steps `⊤` and `⊥` of the zero filtration cancel, since means add.
  have cancel (a) : δ (indicator (step 0 a)) = 0 := by
    rw [step_zero]
    split_ifs <;> simp [δ, inner_indicator_top, inner_indicator_bot, mean_coneAdd]
  have layers (a) : δ (indicator (z.step a)) = f (x ∔ y) a - (f x a + f y a) := by
    linear_combination cancel a
  have sum : Integrable fun a => f x a + f y a := (integrable x).add (integrable y)
  rw [funext layers, integral_sub (integrable _) sum, integral_add (integrable x) (integrable y)]
  exact ⟨(integrable _).sub sum, by simp only [δ, integral]⟩

/-- **The inner product with any filtration is superadditive.** -/
protected theorem inner_add_inner_le (z x y : RealFiltration L) :
    ⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, x ∔ y⟫ := by
  -- For an indicator `1_S` compare the means of the filtrations induced on `S`.
  have steps (S : L) : ⟪indicator S, x⟫ + ⟪indicator S, y⟫ ≤ ⟪indicator S, x ∔ y⟫ := by
    simpa only [mean_coneAdd, mean_restrict] using mean_mono (restrict_coneAdd_restrict_le x y S)
  -- In general integrate over the steps of `z`.
  have ⟨_, defect⟩ := integrable_and_inner_coneAdd_sub x y z
  exact sub_nonneg.1 ((integral_nonneg fun a => sub_nonneg.2 (steps _)).trans_eq defect.symm)

/-! ### The cone of filtrations -/

/-- **Filtrations form a CAT(0) cone.** The inner product obeys the law of cosines, is positively
homogeneous and superadditive on sums, and `‖x ∔ y‖²` is at most the expansion of `‖x + y‖²`. -/
noncomputable instance : CatZeroCone (RealFiltration L) where
  inner_eq := RealFiltration.inner_def
  inner_smul_left t x y := x.inner_smul_left y t
  inner_add_inner_le := RealFiltration.inner_add_inner_le
  inner_coneAdd_self_le := RealFiltration.inner_coneAdd_self_le

/-- **Additivity gives a distributive law.** If `⟪1_S, ·⟫` is additive on `x` and `y`, then
`S ⊓ (x ∔ y)_{a + b} ≤ S ⊓ x_a ⊔ S ⊓ y_b`, as for events: where `S` holds and `X + Y ≥ a + b`,
either `S` holds and `X ≥ a`, or `S` holds and `Y ≥ b`. -/
theorem inf_step_coneAdd_le {S : L} (additive : CatZeroCone.Splits x y (indicator S))
    (a b : ℝ) :
    S ⊓ (x ∔ y).step (a + b) ≤ S ⊓ x.step a ⊔ S ⊓ y.step b := by
  -- The means agree, so `x ∔ y` induces on `S` the sum of the induced filtrations.
  have induced : x.restrict S ∔ y.restrict S = (x ∔ y).restrict S :=
    eq_of_le_of_mean_le (restrict_coneAdd_restrict_le x y S)
      (by simpa only [mean_coneAdd, mean_restrict] using additive.le)
  exact (induced.ge (a + b)).trans (step_coneAdd_le_sup ..)

/-! ### The two inclusions characterise the sum -/

/-- If `x_a ⊓ y_b ≤ z_{a + b}` for all `a`, `b`, like `X + Y ≤ Z`, the mean of `z` is at least the
sum of the means of `x` and `y`. -/
theorem add_le_mean (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) :
    x.mean + y.mean ≤ z.mean := by
  -- Lower `x` by `t`. The expansion of `‖x + y - z‖²` does not fall, and it changes by `-2 t d` to
  -- first order, so `d ≤ 0`.
  set d := x.mean + y.mean - z.mean
  have lower (t : ℝ≥0) : 2 * (t * d) ≤ t ^ 2 * val (⊤ : L) := by
    let x' := x.shift (-t)
    have gaps : tripleGap x y z ≤ tripleGap x' y z :=
      fun q => dist_add_dist_sub_le (x.antitone_step (by simp)) (h ..)
    have integrals : normSqAddSub x y z ≤ normSqAddSub x' y z := by
      have ⟨integrable, eq⟩ := integrable_and_integral_tripleGap x y z
      have ⟨integrable', eq'⟩ := integrable_and_integral_tripleGap x' y z
      linarith [integral_mono integrable integrable' gaps]
    have change : normSqAddSub x' y z = normSqAddSub x y z - 2 * (t * d) + t ^ 2 * val (⊤ : L) := by
      rw [normSqAddSub_shift]
      ring
    linarith
  exact sub_nonpos.1 (Real.nonpos_of_forall_two_mul_le_sq_mul lower)

/-- The sum is the least filtration `z` with `x_a ⊓ y_b ≤ z_{a + b}` for all `a`, `b`: its meet with
such a `z` has no smaller mean. -/
theorem coneAdd_le (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) : x ∔ y ≤ z :=
  inf_eq_left.1 <| eq_of_le_of_mean_le inf_le_left <| (mean_coneAdd x y).trans_le <|
    add_le_mean fun a b => le_inf (step_inf_step_le_step_coneAdd ..) (h a b)

/-- The sum is the only filtration `z` with `x_a ⊓ y_b ≤ z_{a + b} ≤ x_a ⊔ y_b` for all `a`, `b`. -/
theorem eq_coneAdd_of_step_mem_uIcc
    (between : ∀ a b, z.step (a + b) ∈ uIcc (x.step a) (y.step b)) : z = x ∔ y :=
  (le_coneAdd (between · · |>.2)).antisymm (coneAdd_le (between · · |>.1))

/-- The sum of two translates is the translate of the sum. -/
theorem shift_coneAdd_shift (x y : RealFiltration L) (c d : ℝ) :
    x.shift c ∔ y.shift d = (x ∔ y).shift (c + d) :=
  .symm <| eq_coneAdd_of_step_mem_uIcc fun a b => by
    simpa only [step_shift, add_sub_add_comm] using step_coneAdd_mem_uIcc x y (a - c) (b - d)

/-- Translating one term translates the sum. -/
theorem coneAdd_shift (x y : RealFiltration L) (c : ℝ) :
    x ∔ y.shift c = (x ∔ y).shift c := by
  simpa [shift_zero] using shift_coneAdd_shift x y 0 c

theorem shift_coneAdd (x y : RealFiltration L) (c : ℝ) :
    x.shift c ∔ y = (x ∔ y).shift c := by
  simpa [shift_zero] using shift_coneAdd_shift x y c 0

/-- Adding the constant `c` is translating by `c`. -/
theorem coneAdd_const (x : RealFiltration L) (c : ℝ) : x ∔ const c = x.shift c := by
  rw [const, coneAdd_shift, CatZeroCone.coneAdd_zero]

/-- The meet and the join of `x` and `y` have the same sum as `x` and `y`. -/
theorem inf_coneAdd_sup (x y : RealFiltration L) : (x ⊓ y) ∔ (x ⊔ y) = x ∔ y := by
  refine eq_of_le_of_mean_le (le_coneAdd fun a b => ?_)
    (by rw [mean_coneAdd, mean_coneAdd, ← mean_sup_add_mean_inf, add_comm])
  -- Read the meet at the lower index and the join at the higher one.
  grw [← min_add_max, step_coneAdd_le_sup, step_inf, step_sup, x.antitone_step (le_max_left a b),
    y.antitone_step (le_max_right a b)]
  cases le_total a b <;> simp [*]

/-- The sum of the indicators of `S` and `T` has the steps `⊤`, `S ⊔ T`, `S ⊓ T`, `⊥` and the jumps
`0`, `1`, `2`. -/
theorem indicator_coneAdd_indicator (S T : L) :
    indicator S ∔ indicator T = indicator (S ⊔ T) ⊔ (2 : ℝ≥0) • indicator (S ⊓ T) := by
  refine (eq_coneAdd_of_step_mem_uIcc fun a b => ?_).symm
  simp only [uIcc, step_sup, step_smul two_ne_zero, step_indicator, NNReal.coe_two]
  split_ifs <;> first | linarith | simp [*]

/-- The inner product of `x` with the constant `c` is `c` times the mean of `x`. -/
theorem inner_const_right (x : RealFiltration L) (c : ℝ) : ⟪x, const c⟫ = c * x.mean := by
  simp [const, inner_shift]

end RealFiltration
