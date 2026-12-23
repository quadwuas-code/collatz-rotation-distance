import Lib.ValuedLattice.Basic

/-!
# Real filtrations of a complete metric lattice

From step 3 of the overview (Gaussian model) on, random variables define filtrations of a module,
and the proof computes with them. This folder shows that filtrations behave like square-integrable
random variables: they have a mean, a distance, an inner product and a sum. Read this file, then
`Lovasz` (the inner product), `Metric`, `Sum` (the main theorem: filtrations form a CAT(0) cone),
`Inner`, `IntegerJumps` (integer jumps) and `Map`; then, as needed, `Rescale`, and for
ultralimits `LimitMap` and `LimitLattice`.

The elements of `L` behave like subspaces, with the dimension `val` and the total dimension
`val ⊤`; `relVal S T = val S - val (S ⊓ T)` is the dimension of `S` modulo `T`. A *filtration* `x`
(`RealFiltration`) is a decreasing left-continuous family of *steps* `x_a ∈ L`, `a ∈ ℝ`, with finite
second moment, like the events `{X ≥ a}`. Its *jumps* are the indices `a` at which it drops, like
the values of `X`. The zero filtration has `0_a = ⊤` for `a ≤ 0` and `0_a = ⊥` for `a > 0`; the
`tail` of `x` at `a` is the distance from `x_a` to `0_a`. The file defines `indicator`, the Lovász
extension `lovasz χ x = ∫ (χ x_a - χ 0_a) da`, the `mean` (the case `χ = val`), `shift`, `const`
and `truncate`. Main result: with stepwise joins and meets, and the mean as dimension, filtrations
form a valued lattice, and the mean is strictly increasing (`eq_of_le_of_mean_le`).

Reference: for lattices of finite length, Cornut, *On Harder-Narasimhan filtrations and their
compatibility with tensor products*, 2018 (arXiv 1703.08047), 2.2.1, 2.2.3, 2.2.9, 2.2.10.
-/

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal

variable {L : Type*} [CompleteMetricLattice L] {s : ℝ → L}

/-! ### Left continuity -/

section

variable {ι : Type*} [LinearOrder ι] {s : ι → L} {a : ι}

/-- The values of a decreasing family tend to `s a` if and only if their dimensions tend to that of
`s a`, since any two values are comparable. -/
theorem Antitone.tendsto_iff_val (hs : Antitone s) {l : Filter ι} :
    Tendsto s l (𝓝 (s a)) ↔ Tendsto (val ∘ s) l (𝓝 (val (s a))) :=
  tendsto_iff_tendsto_val fun b => (le_total a b).imp (hs ·) (hs ·)

variable [TopologicalSpace ι] [OrderTopology ι] [DenselyOrdered ι]

/-- A decreasing family tends from the left to the infimum of its earlier values. -/
theorem Antitone.tendsto_nhdsLT_iInf {L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [InfConvergenceClass L] {s : ι → L} (hs : Antitone s) (a : ι) :
    Tendsto s (𝓝[<] a) (𝓝 (⨅ b ∈ Iio a, s b)) := by
  rw [← tendsto_comp_coe_Iio_atTop, iInf_subtype']
  exact tendsto_atTop_iInf (hs.comp_monotone (Subtype.mono_coe _))

/-- A decreasing family is continuous from the left at `a` if its value at `a` contains the infimum
of its earlier values. -/
theorem Antitone.continuousWithinAt_Iio_of_iInf_le (hs : Antitone s)
    (le : ⨅ b ∈ Iio a, s b ≤ s a) : ContinuousWithinAt s (Iio a) a :=
  (hs.tendsto_nhdsLT_iInf a).trans_eq <| by rw [le.antisymm (le_iInf₂ fun _ lt => hs lt.le)]

end

/-- A decreasing family in a complete metric lattice is continuous outside a countable set. -/
theorem Antitone.countable_not_continuousAt_of_val (hs : Antitone s) :
    {a | ¬ContinuousAt s a}.Countable := by
  -- It is continuous where the decreasing real function `val ∘ s` is.
  simpa only [ContinuousAt, hs.tendsto_iff_val] using!
    (val_mono.comp_antitone hs).countable_not_continuousAt

/-- A decreasing family in a complete metric lattice is strongly measurable. -/
theorem Antitone.stronglyMeasurable_of_val (hs : Antitone s) : StronglyMeasurable s :=
  .of_countable_not_continuousAt hs.countable_not_continuousAt_of_val

namespace MetricLattice

/-! ### Tails -/

/-- The *tail* of a family `s` at `a`: the distance from `s a` to `⊤` for `a ≤ 0` and to `⊥` for
`a > 0`. If `s a` is the event `{X ≥ a}`, it is `P(X < a)` for `a ≤ 0` and `P(X ≥ a)` for
`a > 0`. -/
noncomputable def tail (s : ℝ → L) (a : ℝ) : ℝ := dist (s a) (if a ≤ 0 then ⊤ else ⊥)

theorem tail_nonneg (a : ℝ) : 0 ≤ tail s a := dist_nonneg

/-- The tail of `s` at `a` is the codimension of `s a` for `a ≤ 0` and its dimension for `a > 0`. -/
theorem tail_eq (a : ℝ) : tail s a = if a ≤ 0 then val (⊤ : L) - val (s a) else val (s a) := by
  split_ifs <;> simp [tail, dist_eq, val_bot, *]

/-- The tail of a decreasing family, times a continuous weight `|w|`, is integrable if for
`|a| > R` it is at most an integrable function. The weight `|a|` gives the second moment. -/
theorem _root_.Antitone.integrable_mul_tail (hs : Antitone s) {w g : ℝ → ℝ} (hg : Integrable g)
    (R : ℝ) (le : ∀ a, R < |a| → |w a| * tail s a ≤ g a) (hw : Continuous w := by fun_prop) :
    Integrable fun a => |w a| * tail s a := by
  -- The tail is measurable and bounded, so it is locally integrable.
  have measurable : StronglyMeasurable (tail s) := hs.stronglyMeasurable_of_val.dist
    (.ite measurableSet_Iic stronglyMeasurable_const stronglyMeasurable_const)
  have bounded (a) : |tail s a| ≤ |val (⊤ : L)| := by
    grind [tail_eq, val_nonneg, val_le_val_top (s a)]
  have locally : LocallyIntegrable (tail s) :=
    (locallyIntegrable_const (val (⊤ : L))).mono measurable.aestronglyMeasurable
      (.of_forall bounded)
  refine (locally.continuous_mul hw.abs).integrable_of_isBigO_cocompact
    (.of_norm_eventuallyLE ?_) (hg.integrableAtFilter _)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with a far
  simpa [abs_of_nonneg (tail_nonneg a)] using le a far

end MetricLattice

/-! ### Filtrations -/

variable (L) in
/-- A filtration of `L` indexed by `ℝ`: a decreasing left-continuous family of steps `x_a` from `⊤`
to `⊥` with finite second moment, like the events `{X ≥ a}` of a square-integrable random variable.
For subspaces of a finite-dimensional space it is a flag with a real number, the *jump*, on each
graded piece. Example: the steps are a plane for `a ≤ 2`, a line for `2 < a ≤ 5` and `0` for
`a > 5`; the jumps are `2` and `5`, and the mean is `7`. In general the steps may decrease
continuously, as for a random variable with a density. -/
structure RealFiltration where
  /-- The step `x_a` at the real number `a`, like the event `{X ≥ a}`. -/
  step : ℝ → L
  /-- The steps `x_a` decrease as `a` increases. -/
  antitone_step : Antitone step
  /-- The steps are left-continuous. -/
  continuousWithinAt_step : ∀ a, ContinuousWithinAt step (Iio a) a
  /-- The second moment is finite: if the steps are the events `{X ≥ a}`, twice the integral is
  `E X²`. This forces the limits `⊤` and `⊥`. -/
  integrable_mul : Integrable fun a => |a| * tail step a

/-- A decreasing family has a finite second moment if it lies between the meet and the join of two
filtrations. -/
theorem Antitone.integrable_mul_of_mem_uIcc (anti : Antitone s) (x y : RealFiltration L)
    (between : ∀ a, s a ∈ uIcc (x.step a) (y.step a)) : Integrable fun a => |a| * tail s a := by
  -- The dimension is subadditive on joins, and the codimension on meets.
  have le (a) : tail s a ≤ tail x.step a + tail y.step a := by
    have modular := val_sup_add_val_inf (x.step a) (y.step a)
    simp only [tail_eq]
    split_ifs
    · have meet : val (x.step a ⊓ y.step a) ≤ val (s a) := val_mono (between a).1
      grind [val_le_val_top]
    · have join : val (s a) ≤ val (x.step a ⊔ y.step a) := val_mono (between a).2
      grind [val_nonneg]
  exact anti.integrable_mul_tail (x.integrable_mul.fun_add y.integrable_mul) (R := 0) fun a _ => by
    grw [le, mul_add]

namespace RealFiltration

/-- The filtration with step `s ⌈a⌉` at `a`, for a decreasing family `s` indexed by `ℤ` that takes
the values `⊤` and `⊥`. -/
noncomputable def ofInt {s : ℤ → L} (anti : Antitone s) {m n : ℤ} (top : s m = ⊤) (bot : s n = ⊥) :
    RealFiltration L where
  step a := s ⌈a⌉
  antitone_step := anti.comp_monotone Int.ceil_mono
  continuousWithinAt_step a := (tendsto_pure_nhds s _).comp <|
    (tendsto_ceil_left_pure_ceil a).mono_left (nhdsWithin_mono a Iio_subset_Iic_self)
  integrable_mul := by
    -- Far from `0`, beyond `m` and `n`, the tails vanish.
    refine (anti.comp_monotone Int.ceil_mono).integrable_mul_tail (integrable_zero ..)
      (|(m : ℝ)| + |(n : ℝ)|) fun a far => ?_
    obtain nonpos | pos := le_or_gt a 0
    · have low : ⌈a⌉ ≤ m := Int.ceil_le.2 (by grind)
      simp [tail, nonpos, eq_top_mono (anti low) top]
    · have high : n ≤ ⌈a⌉ := Int.le_ceil_iff.2 (by grind)
      simp [tail, pos.not_ge, eq_bot_mono (anti high) bot]

/-- The filtration with the steps `f x_a`, for a monotone `1`-Lipschitz map `f` that preserves `⊤`
and `⊥`. Push-forward (`map`), restriction to a subspace (`restrict`) and `rescale` are of this
form. -/
def mapLipschitz {L' : Type*} [CompleteMetricLattice L'] (x : RealFiltration L)
    (f : BoundedOrderHom L L') (lipschitz : LipschitzWith 1 f) : RealFiltration L' where
  step := f ∘ x.step
  antitone_step := (OrderHomClass.mono f).comp_antitone x.antitone_step
  continuousWithinAt_step a :=
    lipschitz.continuous.continuousAt.comp_continuousWithinAt (x.continuousWithinAt_step a)
  integrable_mul := by
    -- The tails are distances from `⊤` or `⊥`, so they do not grow.
    have le (a) : tail (f ∘ x.step) a ≤ tail x.step a := by
      simpa [tail, apply_ite f] using
        lipschitz.dist_le_mul (x.step a) (if a ≤ 0 then ⊤ else ⊥)
    exact ((OrderHomClass.mono f).comp_antitone x.antitone_step).integrable_mul_tail
      x.integrable_mul 0 fun a _ => by grw [le]

theorem step_injective : Function.Injective (step : RealFiltration L → ℝ → L) :=
  fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ => by simp

/-- Two filtrations with the same steps are equal. -/
@[ext] theorem ext {x y : RealFiltration L} (h : ∀ a, x.step a = y.step a) : x = y :=
  step_injective (funext h)

@[fun_prop] theorem stronglyMeasurable_step (x : RealFiltration L) : StronglyMeasurable x.step :=
  x.antitone_step.stronglyMeasurable_of_val

/-- A finite second moment implies a finite first moment. -/
theorem integrable_tail (x : RealFiltration L) : Integrable (tail x.step) := by
  simpa using x.antitone_step.integrable_mul_tail (w := 1) x.integrable_mul 1 fun a far =>
    mul_le_mul_of_nonneg_right (by simpa using far.le) (tail_nonneg a)

/-- For a Lipschitz function `χ` the difference `χ x_a - χ y_a` is integrable: it is at most a
multiple of the sum of the two tails. -/
theorem integrable_sub_of_lipschitzWith (x y : RealFiltration L) {χ : L → ℝ} {C : ℝ≥0}
    (lipschitz : LipschitzWith C χ) : Integrable fun a => χ (x.step a) - χ (y.step a) := by
  have continuous := lipschitz.continuous
  have le (a) : dist (χ (x.step a)) (χ (y.step a)) ≤ C * (tail x.step a + tail y.step a) :=
    lipschitz.dist_le_mul_of_le (dist_triangle_right ..)
  exact ((x.integrable_tail.add y.integrable_tail).const_mul C).mono' (by fun_prop) (.of_forall le)

/-- The right limit of the steps at `a` is the join of the later steps. -/
theorem tendsto_step_nhdsGT (x : RealFiltration L) (a : ℝ) :
    Tendsto x.step (𝓝[>] a) (𝓝 (⨆ b ∈ Ioi a, x.step b)) :=
  x.antitone_step.dual.tendsto_nhdsLT_iInf a

/-! ### The lattice of filtrations -/

/-- The join is formed step by step, and imitates `max X Y`. -/
instance : Max (RealFiltration L) where
  max x y :=
    have anti := x.antitone_step.sup y.antitone_step
    ⟨_, anti, fun a => (x.continuousWithinAt_step a).sup (y.continuousWithinAt_step a),
      anti.integrable_mul_of_mem_uIcc x y (by simp [uIcc])⟩

/-- The meet is formed step by step, and imitates `min X Y`. -/
instance : Min (RealFiltration L) where
  min x y :=
    have anti := x.antitone_step.inf y.antitone_step
    ⟨_, anti, fun a => (x.continuousWithinAt_step a).inf (y.continuousWithinAt_step a),
      anti.integrable_mul_of_mem_uIcc x y (by simp [uIcc])⟩

/-- The order is that of the steps: `x ≤ y` if `x_a ≤ y_a` for all `a`. It imitates `X ≤ Y`. -/
noncomputable instance : PartialOrder (RealFiltration L) := .lift step step_injective

/-- With the stepwise order, join and meet, filtrations form a lattice. -/
noncomputable instance : Lattice (RealFiltration L) :=
  step_injective.lattice step .rfl .rfl (fun _ _ => rfl) fun _ _ => rfl

/-- Filtrations are compared step by step. -/
theorem le_def {x y : RealFiltration L} : x ≤ y ↔ ∀ a, x.step a ≤ y.step a := Iff.rfl

/-- The join of two filtrations is formed step by step. -/
theorem step_sup (x y : RealFiltration L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl

/-- The meet of two filtrations is formed step by step. -/
theorem step_inf (x y : RealFiltration L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl

/-- By left continuity, a closed set that contains almost all steps of `x` contains all of them. -/
theorem step_mem_of_ae (x : RealFiltration L) {K : Set L} (closed : IsClosed K)
    (h : ∀ᵐ a, x.step a ∈ K) (a : ℝ) : x.step a ∈ K :=
  closed.mem_of_frequently_of_tendsto ((nhdsLT_basis a).frequently_iff.2 fun _ lt =>
    ((Measure.dense_of_ae h).exists_between lt).imp fun _ => And.symm) (x.continuousWithinAt_step a)

/-! ### Indicators and zero -/

/-- The indicator `1_S`: the filtration with step `⊤` for `a ≤ 0`, `S` for `0 < a ≤ 1` and `⊥` for
`a > 1`, like the indicator function of an event. -/
noncomputable def indicator (S : L) : RealFiltration L :=
  ofInt (s := fun k => if k ≤ 0 then ⊤ else if k ≤ 1 then S else ⊥) (m := 0) (n := 2)
    (fun k l le => by grind [le_top, bot_le]) rfl rfl

theorem step_indicator (S : L) (a : ℝ) :
    (indicator S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := by
  simp [indicator, ofInt, Int.ceil_le]

/-- The filtration with a single jump at `0`. -/
noncomputable instance : Zero (RealFiltration L) := ⟨indicator ⊥⟩

theorem step_zero (a : ℝ) : (0 : RealFiltration L).step a = if a ≤ 0 then ⊤ else ⊥ :=
  (step_indicator ⊥ a).trans (by rw [ite_self])

/-! ### The mean -/

/-- The Lovász extension, or Choquet integral, `∫ (χ x_a - χ 0_a) da`. It extends a function `χ` on
`L` with `χ ⊥ = 0` to filtrations: its value at the indicator of `S` is `χ S` (`lovasz_indicator`).
It imitates the layer-cake formula `E X = ∫ (P(X ≥ a) - P(0 ≥ a)) da`. The value is `0` if the
integrand is not integrable; for Lipschitz `χ` it is (`integrable_sub_of_lipschitzWith`). -/
noncomputable def lovasz (χ : L → ℝ) (x : RealFiltration L) : ℝ :=
  ∫ a, χ (x.step a) - χ (step 0 a)

/-- The Lovász extension of `χ` has the value `χ S - χ ⊥` at `1_S`. -/
theorem lovasz_indicator (χ : L → ℝ) (S : L) : lovasz χ (indicator S) = χ S - χ ⊥ := by
  have box (a) : χ ((indicator S).step a) - χ (step 0 a) =
      (Ioc 0 1).indicator (fun _ => χ S - χ ⊥) a := by
    grind [step_indicator, step_zero, Set.indicator]
  simp [lovasz, box]

theorem lovasz_zero (χ : L → ℝ) : lovasz χ (0 : RealFiltration L) = 0 := by simp [lovasz]

/-- The Lovász extension of `χ` at the filtration with the steps `f x_a` is that of `χ ∘ f` at
`x`. -/
theorem lovasz_mapLipschitz {L' : Type*} [CompleteMetricLattice L'] (χ : L' → ℝ)
    (x : RealFiltration L) {f : BoundedOrderHom L L'} {lipschitz} :
    lovasz χ (x.mapLipschitz f lipschitz) = lovasz (χ ∘ f) x := by
  simp [lovasz, mapLipschitz, step_zero, apply_ite f]

/-- The mean, or degree, `∫ (val x_a - val 0_a) da` of a filtration, like `E X`: the Lovász
extension of `val`. For a flag it is the sum of the jumps weighted by the dimensions of the graded
pieces. It is not divided by `val ⊤`. -/
noncomputable def mean (x : RealFiltration L) : ℝ := lovasz val x

@[simp] theorem mean_zero : (0 : RealFiltration L).mean = 0 := lovasz_zero val

/-- The difference of two means is the integral of the difference of the dimensions of the steps. -/
theorem mean_sub_mean_eq_integral (x y : RealFiltration L) :
    x.mean - y.mean = ∫ a, (val (x.step a) - val (y.step a)) := by
  simp only [mean, lovasz, ← integral_sub, integrable_sub_of_lipschitzWith _ _ lipschitzWith_val,
    sub_sub_sub_cancel_right]

/-- If `x ≤ y`, the mean of `x` is at most that of `y`. -/
theorem mean_mono : Monotone (mean : RealFiltration L → ℝ) := fun x y le => by
  rw [← sub_nonneg, mean_sub_mean_eq_integral]
  exact integral_nonneg fun a => sub_nonneg.2 (val_mono (le a))

/-- **The mean is modular**: the means of `x ⊔ y` and `x ⊓ y` have the same sum as those of `x` and
`y`. -/
theorem mean_sup_add_mean_inf (x y : RealFiltration L) :
    (x ⊔ y).mean + (x ⊓ y).mean = x.mean + y.mean := by
  rw [← sub_eq_sub_iff_add_eq_add, mean_sub_mean_eq_integral, mean_sub_mean_eq_integral]
  congr with a
  exact sub_eq_sub_iff_add_eq_add.2 (val_sup_add_val_inf ..)

/-- **Filtrations form a valued lattice**, with the mean as dimension. So for filtrations
`relVal x y` is `mean x - mean (x ⊓ y) = ∫ relVal x_a y_a da`, like `E (X - Y)⁺`. The distance of
filtrations (`RealFiltration.Metric`) is not the one that this dimension induces. -/
noncomputable instance : ValuedLattice (RealFiltration L) where
  val := mean
  val_sup_add_val_inf := mean_sup_add_mean_inf
  val_mono := mean_mono

theorem val_eq_mean (x : RealFiltration L) : val x = x.mean := rfl

/-- **Markov's inequality**: for `b ≤ a`, the dimension of `x_a` modulo `y_b`, times `a - b`, is at
most `relVal x y`, the mean that `x` loses in the meet with `y`. -/
theorem relVal_step_mul_le (x y : RealFiltration L) {a b : ℝ} (le : b ≤ a) :
    relVal (x.step a) (y.step b) * (a - b) ≤ relVal x y := by
  have integrable : Integrable fun c => relVal (x.step c) (y.step c) :=
    x.integrable_sub_of_lipschitzWith (x ⊓ y) lipschitzWith_val
  -- Integrate over the indices in `[b, a]` only.
  have below (c) (mem : c ∈ Icc b a) :
      relVal (x.step a) (y.step b) ≤ relVal (x.step c) (y.step c) :=
    relVal_mono (x.antitone_step mem.2) (y.antitone_step mem.1)
  calc _ = relVal (x.step a) (y.step b) * volume.real (Icc b a) := by simp [le]
    _ ≤ ∫ c in Icc b a, relVal (x.step c) (y.step c) := setIntegral_ge_of_const_le_real
        measurableSet_Icc measure_Icc_lt_top.ne below integrable.integrableOn
    _ ≤ ∫ c, relVal (x.step c) (y.step c) :=
        setIntegral_le_integral integrable (.of_forall fun _ => relVal_nonneg ..)
    _ = _ := (mean_sub_mean_eq_integral x (x ⊓ y)).symm

/-- If `x` loses no mean in the meet with `y`, then `x ≤ y`. -/
theorem le_of_relVal_nonpos {x y : RealFiltration L} (h : relVal x y ≤ 0) : x ≤ y := fun a => by
  -- By Markov's inequality each step of `x` lies below the earlier steps of `y`, which are
  -- continuous from the left.
  have earlier (b) (lt : b < a) : x.step a ≤ y.step b := relVal_nonpos_iff.1 <|
    nonpos_of_mul_nonpos_left ((x.relVal_step_mul_le y lt.le).trans h) (sub_pos.2 lt)
  exact ge_of_tendsto (y.continuousWithinAt_step a) (eventually_nhdsWithin_of_forall earlier)

/-- **The mean is strictly increasing**: if `x ≤ y` and the mean of `y` is at most that of `x`, then
`x = y`. -/
theorem eq_of_le_of_mean_le {x y : RealFiltration L} (h : x ≤ y) (hmean : y.mean ≤ x.mean) :
    x = y :=
  h.antisymm (le_of_relVal_nonpos ((relVal_of_ge h).trans_le (sub_nonpos.2 hmean)))

/-! ### Shifts -/

/-- The *shift* of `x` by `c`, like `X + c`: all jumps move up by `c`, so the step at `a` is
`x_{a - c}`. -/
def shift (x : RealFiltration L) (c : ℝ) : RealFiltration L :=
  have anti : Antitone (x.step <| · - c) := fun _ _ h => x.antitone_step (sub_le_sub_right h c)
  { step a := x.step (a - c)
    antitone_step := anti
    continuousWithinAt_step a := (x.continuousWithinAt_step _).comp (f := (· - c)) (by fun_prop)
      fun _ lt => sub_lt_sub_right lt c
    integrable_mul := by
      -- For `|a| > 2 |c|` the tail is only moved by `c`, and `|a| ≤ 2 |a - c|`.
      refine anti.integrable_mul_tail ((x.integrable_mul.const_mul 2).comp_sub_right c) (2 * |c|)
        fun a far => ?_
      have moved : tail (x.step <| · - c) a = tail x.step (a - c) := by grind [tail]
      rw [moved, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by grind) (tail_nonneg _) }

theorem step_shift (x : RealFiltration L) (c a : ℝ) : (x.shift c).step a = x.step (a - c) :=
  rfl

theorem shift_zero (x : RealFiltration L) : x.shift 0 = x := by
  ext a
  rw [step_shift, sub_zero]

/-- Shifting by `c` and then by `d` is shifting by `c + d`. -/
theorem shift_shift (x : RealFiltration L) (c d : ℝ) :
    (x.shift c).shift d = x.shift (c + d) := by
  ext a
  simp only [step_shift, sub_sub, add_comm]

/-- If its integral converges at `x`, the Lovász extension of `χ` increases by `c * (χ ⊤ - χ ⊥)`
when `x` is shifted by `c`. -/
theorem lovasz_shift (χ : L → ℝ) {x : RealFiltration L}
    (h : Integrable fun a => χ (x.step a) - χ (step 0 a)) (c : ℝ) :
    lovasz χ (x.shift c) = lovasz χ x + c * (χ ⊤ - χ ⊥) := by
  -- The integrand is translated by `c`, and gains `± (χ ⊤ - χ ⊥)` between `0` and `c`.
  let f (a : ℝ) := χ (x.step a) - χ (step 0 a)
  let box (p q : ℝ) := (Ioc p q).indicator fun _ => χ ⊤ - χ ⊥
  have moved (a : ℝ) :
      χ ((x.shift c).step a) - χ (step 0 a) = f (a - c) + (box 0 c - box c 0) a := by
    grind [step_zero, step_shift, Set.indicator, Pi.sub_apply]
  have integrable (p q : ℝ) : Integrable (box p q) := by simp [box, integrable_indicator_iff]
  have gain : ∫ a, (box 0 c - box c 0) a = c * (χ ⊤ - χ ⊥) := by
    rw [integral_sub' (integrable 0 c) (integrable c 0)]
    simp [box, ← sub_mul]
  simp only [lovasz, moved]
  rw [integral_add (h.comp_sub_right c) ((integrable 0 c).sub (integrable c 0)),
    integral_sub_right_eq_self f, gain]

/-- Shifting by `c` adds `c * val (⊤ : L)` to the mean. -/
theorem mean_shift (x : RealFiltration L) (c : ℝ) :
    (x.shift c).mean = x.mean + c * val (⊤ : L) := by
  simpa [val_bot] using!
    lovasz_shift val (x.integrable_sub_of_lipschitzWith 0 lipschitzWith_val) c

/-! ### Constants -/

/-- The constant filtration `c`, with step `⊤` for `a ≤ c` and `⊥` for `a > c`, like a constant
random variable. -/
noncomputable def const (c : ℝ) : RealFiltration L := shift 0 c

theorem step_const (c a : ℝ) : (const c : RealFiltration L).step a = if a ≤ c then ⊤ else ⊥ := by
  simp only [const, step_shift, step_zero, sub_nonpos]

theorem const_zero : (const 0 : RealFiltration L) = 0 := shift_zero 0

theorem const_mono : Monotone (const : ℝ → RealFiltration L) :=
  fun _ _ le a => antitone_step 0 (sub_le_sub_left le a)

/-- The mean of the constant `c` is `c` times the total dimension. -/
theorem mean_const (c : ℝ) : (const c : RealFiltration L).mean = c * val (⊤ : L) := by
  simp [const, mean_shift]

/-- A filtration lies above the constant `c` if and only if its step at `c` is `⊤`. -/
theorem const_le_iff {x : RealFiltration L} {c : ℝ} : const c ≤ x ↔ x.step c = ⊤ := by
  refine ⟨fun le => by simpa [step_const] using le c, fun top a => ?_⟩
  rw [step_const]
  split_ifs with low
  · exact top.ge.trans (x.antitone_step low)
  · exact bot_le

/-- A filtration lies below the constant `c` if and only if its steps at all `a > c` are `⊥`. -/
theorem le_const_iff {x : RealFiltration L} {c : ℝ} : x ≤ const c ↔ ∀ a > c, x.step a = ⊥ :=
  le_def.trans (forall_congr' fun a => by by_cases ha : a ≤ c <;> simp [step_const, ha, ← not_le])

/-! ### Scaling -/

/-- Scaling by `t` multiplies the positions of the jumps by `t`. -/
noncomputable instance : SMul ℝ≥0 (RealFiltration L) where
  smul t x := if ht : t = 0 then 0 else
    have pos : (0 : ℝ) < t := by positivity
    { step a := x.step (a / t)
      antitone_step _ _ h := x.antitone_step (by gcongr)
      continuousWithinAt_step a := (x.continuousWithinAt_step _).comp (f := (· / (t : ℝ)))
        (by fun_prop) fun _ lt => div_lt_div_of_pos_right lt pos
      integrable_mul := by
        simpa [tail, div_le_iff₀ pos, abs_div, ← mul_assoc, mul_div_cancel₀ _ pos.ne'] using
          (x.integrable_mul.comp_div pos.ne').const_mul t }

/-- For `t ≠ 0` the step of `t • x` at `a` is `x_{a / t}`. -/
theorem step_smul {t : ℝ≥0} (ht : t ≠ 0) (x : RealFiltration L) (a : ℝ) :
    (t • x).step a = x.step (a / t) :=
  congrArg (step · a) (dite_eq_right ht)

/-- Scaling by zero gives the zero filtration, and every scaling fixes it. -/
noncomputable instance : SMulWithZero ℝ≥0 (RealFiltration L) where
  zero_smul _ := dite_eq_left rfl
  smul_zero t := by
    rcases eq_zero_or_pos t with rfl | ht
    · exact dite_eq_left rfl
    ext a
    simp only [step_smul ht.ne', step_zero, div_le_iff₀ (NNReal.coe_pos.2 ht), zero_mul]

/-- Where `x ≥ a` one has `t x ≥ t a`, also for `t = 0`. -/
theorem step_le_step_smul (t : ℝ≥0) (x : RealFiltration L) (a : ℝ) :
    x.step a ≤ (t • x).step (t * a) := by
  obtain rfl | ne := eq_or_ne t 0 <;> simp [step_zero, step_smul, *]

/-- Where `t x > t a` one has `x ≥ a`, also for `t = 0`. -/
theorem step_smul_le_step {t : ℝ≥0} {x : RealFiltration L} {a b : ℝ} (lt : t * a < b) :
    (t • x).step b ≤ x.step a := by
  obtain rfl | pos := eq_zero_or_pos t
  · simp_all [step_zero, ← not_lt]
  · rw [step_smul pos.ne']
    exact x.antitone_step ((le_div_iff₀' (mod_cast pos)).2 lt.le)

/-- The Lovász extension is positively homogeneous. -/
theorem lovasz_smul (χ : L → ℝ) (t : ℝ≥0) (x : RealFiltration L) :
    lovasz χ (t • x) = t * lovasz χ x := by
  obtain rfl | ht := eq_or_ne t 0
  · simp [lovasz_zero]
  -- Write `0 = t • 0`, and substitute `a / t` for `a`.
  rw [lovasz, ← smul_zero t]
  simpa [lovasz, step_smul ht, -smul_zero] using
    Measure.integral_comp_div (fun a => χ (x.step a) - χ (step 0 a)) t

/-- The mean is positively homogeneous. -/
theorem mean_smul (t : ℝ≥0) (x : RealFiltration L) : (t • x).mean = t * x.mean :=
  lovasz_smul val t x

/-- Scaling commutes with meets. -/
protected theorem smul_inf (c : ℝ≥0) (x y : RealFiltration L) : c • (x ⊓ y) = c • x ⊓ c • y := by
  obtain rfl | ne := eq_or_ne c 0
  · simp
  · exact ext fun _ => by simp [step_inf, step_smul ne]

/-- Scaling commutes with joins. -/
protected theorem smul_sup (c : ℝ≥0) (x y : RealFiltration L) : c • (x ⊔ y) = c • x ⊔ c • y := by
  obtain rfl | ne := eq_or_ne c 0
  · simp
  · exact ext fun _ => by simp [step_sup, step_smul ne]

/-- Scaling preserves the order of filtrations. -/
theorem smul_le_smul_of_le (t : ℝ≥0) {x y : RealFiltration L} (h : x ≤ y) : t • x ≤ t • y :=
  Monotone.of_map_inf (RealFiltration.smul_inf t) h

theorem smul_shift (t : ℝ≥0) (x : RealFiltration L) (c : ℝ) :
    t • x.shift c = (t • x).shift (t * c) := by
  obtain rfl | ht := eq_or_ne t 0
  · simp [shift_zero]
  · exact ext fun _ => by simp [step_shift, step_smul ht, sub_div, ht]

/-- Scaling the constant `c` by `t` gives the constant `t * c`. -/
theorem smul_const (t : ℝ≥0) (c : ℝ) : t • (const c : RealFiltration L) = const (t * c) := by
  rw [const, smul_shift, smul_zero, const]

/-! ### Bounded and finite filtrations -/

variable {x y : RealFiltration L} {R : ℝ} {𝒟 : Set L}

/-- The filtration `x` is bounded by `R` if it lies between the constants `-R` and `R`. Then all its
jumps lie in `[-R, R]`, like `|X| ≤ R`. For `R < 0` it holds only if `⊤ = ⊥` in `L`. -/
def IsBounded (x : RealFiltration L) (R : ℝ) : Prop := x ∈ Icc (const (-R)) (const R)

theorem IsBounded.mono (h : x.IsBounded R) {R' : ℝ} (le : R ≤ R') : x.IsBounded R' :=
  Icc_subset_Icc (const_mono (neg_le_neg le)) (const_mono le) h

/-- A filtration bounded by `R` has no jump below `-R`. -/
theorem IsBounded.top (h : x.IsBounded R) : ∀ a ≤ -R, x.step a = ⊤ :=
  fun _ le => const_le_iff.1 ((const_mono le).trans h.1)

/-- A filtration bounded by `R` has no jump above `R`. -/
theorem IsBounded.bot (h : x.IsBounded R) : ∀ a > R, x.step a = ⊥ := le_const_iff.1 h.2

/-- The mean of a filtration bounded by `R` is at most `R` times the total dimension in size. -/
theorem IsBounded.abs_mean_le (h : x.IsBounded R) : |x.mean| ≤ R * val (⊤ : L) := by
  simpa [abs_le, mean_const] using mean_mono.mapsTo_Icc h

/-- If `x` is bounded by `R`, then `t • x` is bounded by `t * R`. -/
theorem IsBounded.smul (h : x.IsBounded R) (t : ℝ≥0) : (t • x).IsBounded (t * R) := by
  rw [IsBounded, ← mul_neg, ← smul_const, ← smul_const]
  exact ⟨smul_le_smul_of_le t h.1, smul_le_smul_of_le t h.2⟩

/-- Every step of the filtration belongs to the set `𝒟`, for instance to a sublattice of `L`. -/
def StepsIn (x : RealFiltration L) (𝒟 : Set L) : Prop := ∀ a, x.step a ∈ 𝒟

theorem stepsIn_zero (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) : (0 : RealFiltration L).StepsIn 𝒟 :=
  fun a => by grind [step_zero]

theorem StepsIn.shift (h : x.StepsIn 𝒟) (c : ℝ) : (x.shift c).StepsIn 𝒟 :=
  fun _ => h _

/-- If a set contains `⊤`, `⊥` and the steps of `x`, it contains the steps of every multiple of
`x`. -/
theorem StepsIn.smul (h : x.StepsIn 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (t : ℝ≥0) :
    (t • x).StepsIn 𝒟 := by
  obtain rfl | ht := eq_or_ne t 0
  · simpa only [zero_smul] using stepsIn_zero top bot
  · exact fun a => step_smul ht x a ▸ h (a / t)

/-- A filtration is finite if it has finitely many distinct steps, like a simple function. -/
def IsFinite (x : RealFiltration L) : Prop := (range x.step).Finite

/-- A filtration with steps in a finite set is finite. -/
theorem StepsIn.isFinite (h : x.StepsIn 𝒟) (finite : 𝒟.Finite) : x.IsFinite :=
  finite.subset (range_subset_iff.2 h)

/-- The steps of a finite filtration lie in a finite set that contains `⊤` and `⊥`. -/
theorem IsFinite.exists_stepsIn (h : x.IsFinite) :
    ∃ 𝒟 : Set L, 𝒟.Finite ∧ ⊤ ∈ 𝒟 ∧ ⊥ ∈ 𝒟 ∧ x.StepsIn 𝒟 :=
  ⟨insert ⊤ (insert ⊥ (range x.step)), (h.insert ⊥).insert ⊤, by simp, by simp, by simp [StepsIn]⟩

theorem IsFinite.smul (h : x.IsFinite) (t : ℝ≥0) : (t • x).IsFinite :=
  let ⟨_, finite, top, bot, steps⟩ := h.exists_stepsIn
  (steps.smul top bot t).isFinite finite

theorem IsFinite.shift (h : x.IsFinite) (c : ℝ) : (x.shift c).IsFinite :=
  (StepsIn.shift mem_range_self c).isFinite h

/-! ### Truncation -/

/-- The truncation of `x` to `[-R, R]`: jumps outside this interval are moved to its nearer end, as
in `max (min (X, R), -R)` for a random variable `X`. -/
noncomputable def truncate (x : RealFiltration L) (R : ℝ≥0) : RealFiltration L :=
  x ⊓ const R ⊔ const (-R)

theorem step_truncate (x : RealFiltration L) (R : ℝ≥0) (a : ℝ) :
    (x.truncate R).step a = if a ≤ -R then ⊤ else if a ≤ R then x.step a else ⊥ := by
  simp only [truncate, step_sup, step_inf, step_const]
  split_ifs <;> simp

theorem truncate_zero : x.truncate 0 = 0 := by simp [truncate, const_zero]

theorem isBounded_truncate (x : RealFiltration L) (R : ℝ≥0) : (x.truncate R).IsBounded R :=
  ⟨le_sup_right, sup_le inf_le_right (const_mono (neg_le_self R.2))⟩

/-- If the steps of `x` lie in a set that contains `⊤` and `⊥`, so do those of its truncations. -/
theorem StepsIn.truncate (h : x.StepsIn 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (R : ℝ≥0) :
    (x.truncate R).StepsIn 𝒟 := by
  intro a
  rw [step_truncate]
  split_ifs
  exacts [top, h a, bot]

end RealFiltration
