import Mathlib

/-!
# Bounded measurable functions and the layer cake formula

This file sets up the semiring of bounded measurable functions `ℝ → ℝ≥0`, called *profiles*
(`MeasureTheory.Profile`), and writes integrals of their products in terms of superlevel sets.

Profiles are written `γ`, `δ`, and their real variable is `μ`. For a finite measure `m` on `ℝ`,
the layer cake formula, applied twice, gives `∫ γ δ dm = ∬ m {γ ≥ t, δ ≥ t'} dt dt'`, over
`t, t' > 0`; this is stated for finite sums of such integrals
(`Profile.integral_integral_sum_superlevel`). The file also defines the Haar measure `dμ / μ` of the
positive reals (`Real.mulHaar`). The main example of `m` is its restriction to an interval
`(a, p a]`, a fundamental domain for the circle `ℝ₊ / p^ℤ`.

Profiles are approximated by step functions in `Lib.Analysis.Integral.StepApproximation` and serve
as weights in `New.ModP.DigitProfile.Basic`.
-/

open MeasureTheory Set NNReal Filter Topology

namespace Real

variable {a b : ℝ}

/-- The Haar measure `dμ / μ` of the multiplicative group of positive reals, as a measure on `ℝ`:
the image of the Lebesgue measure under the exponential. -/
noncomputable def mulHaar : Measure ℝ := volume.map exp
deriving SFinite

/-- The measure of a set for `dμ / μ` is the Lebesgue measure of its preimage under `exp`. -/
theorem mulHaar_apply (U : Set ℝ) : mulHaar U = volume (exp ⁻¹' U) :=
  isOpenEmbedding_exp.measurableEmbedding.map_apply ..

/-- A Lebesgue null set is null for `dμ / μ`. -/
theorem mulHaar_absolutelyContinuous : mulHaar ≪ volume := fun U null => by
  -- The logarithm is differentiable away from zero, so it maps null sets to null sets.
  have subset : exp ⁻¹' U ⊆ log '' (U \ {0}) :=
    fun x mem => ⟨exp x, ⟨mem, exp_ne_zero x⟩, log_exp x⟩
  rw [mulHaar_apply]
  exact measure_mono_null subset <| addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    (differentiableOn_log.mono (sdiff_subset_compl ..)) (measure_mono_null sdiff_subset null)

/-- The integral of `f` for the measure `mulHaar` is `∫₀^∞ f(μ) / μ dμ`. -/
theorem integral_mulHaar (f : ℝ → ℝ) : ∫ μ, f μ ∂mulHaar = ∫ μ in Ioi 0, f μ / μ := by
  rw [mulHaar, isOpenEmbedding_exp.measurableEmbedding.integral_map, ← integral_comp_exp]
  simp [mul_div_cancel₀]

/-- The measure `dμ / μ` is invariant under dilations. -/
theorem integral_mulHaar_comp_div (pos : 0 < a) (f : ℝ → ℝ) :
    ∫ μ, f (μ / a) ∂mulHaar = ∫ μ, f μ ∂mulHaar := by
  simpa [mulHaar, isOpenEmbedding_exp.measurableEmbedding.integral_map, exp_sub, exp_log pos] using
    integral_sub_right_eq_self (f ∘ exp) (log a)

/-- For `0 < a ≤ b` the interval `(a, b]` has the measure `log (b / a)` for `dμ / μ`. For
`0 < b < a` both sides are zero. -/
theorem mulHaar_Ioc (ha : 0 < a) (hb : 0 < b) : mulHaar (Ioc a b) = .ofReal (log (b / a)) := by
  have preimage : exp ⁻¹' Ioc a b = Ioc (log a) (log b) := by
    simp [Set.ext_iff, log_lt_iff_lt_exp ha, le_log_iff_exp_le hb]
  rw [mulHaar_apply, preimage, volume_Ioc, log_div hb.ne' ha.ne']

/-- For `a > 0` the measure `dμ / μ` on the interval `(a, b]` is finite. -/
theorem isFiniteMeasure_mulHaar_restrict_Ioc (pos : 0 < a) (b : ℝ) :
    IsFiniteMeasure (mulHaar.restrict (Ioc a b)) := by
  rw [isFiniteMeasure_restrict]
  obtain le | le := le_total a b
  · simp [mulHaar_Ioc pos (pos.trans_le le)]
  · simp [le]

/-- For `a > 1` and `b > 0`, the substitution `μ = a ^ u / b` turns `log a · du` on `[0, 1]` into
the measure `dμ / μ` on `(1 / b, a / b]`. -/
theorem measurePreserving_rpow_div (one_lt : 1 < a) (pos : 0 < b) :
    MeasurePreserving (a ^ · / b) (ENNReal.ofReal (log a) • volume.restrict (Icc (0 : ℝ) 1))
      (mulHaar.restrict (Ioc (1 / b) (a / b))) := by
  -- The map is the exponential of an affine map of slope `log a`.
  have slope := log_pos one_lt
  have affine : (a ^ · / b) = exp ∘ (· + -log b) ∘ (log a * ·) := funext fun u => by
    simp [← sub_eq_add_neg, exp_sub, exp_log pos, rpow_def_of_pos (one_pos.trans one_lt)]
  have scale : MeasurePreserving (log a * ·) (ENNReal.ofReal |log a| • volume) volume :=
    ⟨by fun_prop, by rw [Measure.map_smul _ (by fun_prop), smul_map_volume_mul_left slope.ne']⟩
  have whole : MeasurePreserving (a ^ · / b : ℝ → ℝ) (ENNReal.ofReal |log a| • volume) mulHaar :=
    affine ▸ .comp ⟨measurable_exp, rfl⟩ ((measurePreserving_add_right ..).comp scale)
  -- The map is increasing, so it matches the two intervals.
  have mono := (strictMono_rpow_of_base_gt_one one_lt).div_const pos
  have interval : (a ^ · / b) ⁻¹' Ioc (1 / b) (a / b) = Ioc (0 : ℝ) 1 := by
    simpa [preimage] using (OrderEmbedding.ofStrictMono _ mono).preimage_Ioc 0 1
  rw [← restrict_Ioc_eq_restrict_Icc, ← interval, ← Measure.restrict_smul, ← abs_of_pos slope]
  exact whole.restrict_preimage measurableSet_Ioc

end Real

namespace MeasureTheory

/-- The bounded measurable functions `ℝ → ℝ≥0`, as a subalgebra over `ℝ≥0` of all such functions.
The type `Profile` is its underlying semiring. -/
def profiles : Subalgebra ℝ≥0 (ℝ → ℝ≥0) where
  carrier := {f | Measurable f ∧ BddAbove (range f)}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.range_add hg.2⟩
  mul_mem' hf hg := ⟨hf.1.mul hg.1, hf.2.range_mul hg.2⟩
  algebraMap_mem' c := ⟨measurable_const, c, forall_mem_range.2 fun _ => le_rfl⟩

/-- A profile: a bounded measurable function `ℝ → ℝ≥0`, used as a weight that depends on a real
parameter `μ`. The basic example is the indicator of an interval. Profiles form a semiring under the
pointwise operations. -/
def Profile : Type := profiles
deriving CommSemiring, Algebra ℝ≥0

namespace Profile

instance : FunLike Profile ℝ ℝ≥0 := ⟨Subtype.val, Subtype.val_injective⟩

@[ext] theorem ext {γ δ : Profile} (h : ∀ μ, γ μ = δ μ) : γ = δ := DFunLike.ext _ _ h

@[fun_prop] theorem measurable (γ : Profile) : Measurable γ := γ.2.1

/-- A profile is bounded above. -/
theorem exists_upper_bound (γ : Profile) : ∃ C : ℝ≥0, ∀ μ, γ μ ≤ C :=
  γ.2.2.imp fun _ hC μ => hC (mem_range_self μ)

/-- Finitely many profiles have a common bound. -/
theorem exists_uniform_bound_of_finite {σ : Type*} [Finite σ] (γ : σ → Profile) :
    ∃ C : ℝ≥0, ∀ s μ, γ s μ ≤ C := by
  choose C le using fun s => (γ s).exists_upper_bound
  exact (Finite.exists_le C).imp fun _ bound s μ => (le s μ).trans (bound s)

/-- A measurable function that is at most some profile, as a profile. -/
def ofLE (f : ℝ → ℝ≥0) (hf : Measurable f) (γ : Profile) (h : ∀ μ, f μ ≤ γ μ) : Profile :=
  ⟨f, hf, .range_mono γ h γ.2.2⟩

@[simp] theorem coe_ofLE (f : ℝ → ℝ≥0) (hf : Measurable f) (γ : Profile) (h : ∀ μ, f μ ≤ γ μ) :
    ⇑(ofLE f hf γ h) = f := rfl

/-! ### Pointwise operations -/

/-- The pointwise truncated difference `max (γ - δ) 0`. -/
noncomputable instance : Sub Profile :=
  ⟨fun γ δ => ofLE (fun μ => γ μ - δ μ) (γ.measurable.sub δ.measurable) γ fun _ => tsub_le_self⟩

noncomputable instance : Min Profile :=
  ⟨fun γ δ => ofLE (fun μ => min (γ μ) (δ μ)) (γ.measurable.min δ.measurable) γ
    fun _ => min_le_left ..⟩

instance : PartialOrder Profile := .lift (fun γ => (γ : ℝ → ℝ≥0)) DFunLike.coe_injective

instance : IsZeroApply Profile where

instance : IsOneApply Profile where

instance : IsAddApply Profile where

instance : IsSMulApply ℝ≥0 Profile where

instance : IsSubApply Profile where

instance : IsMulApply Profile where

@[simp] theorem inf_apply (γ δ : Profile) (μ : ℝ) : (γ ⊓ δ) μ = min (γ μ) (δ μ) := rfl

/-! ### Indicators and ramps -/

/-- The profile that equals `γ` on the measurable set `S` and `0` elsewhere. -/
noncomputable def indicator (γ : Profile) (S : Set ℝ) (hS : MeasurableSet S := by measurability) :
    Profile :=
  ofLE (S.indicator γ) (γ.measurable.indicator hS) γ (indicator_le_self S γ ·)

@[simp] theorem coe_indicator (γ : Profile) (S : Set ℝ) (hS : MeasurableSet S) :
    ⇑(γ.indicator S hS) = S.indicator γ := rfl

/-- The ramp of height `t`: the profile `μ ↦ min (max μ 0) t`. -/
noncomputable def ramp (t : ℝ≥0) : Profile :=
  ofLE (fun μ => min μ.toNNReal t) (by fun_prop) (t • 1) fun _ =>
    (min_le_right ..).trans (by simp)

/-! ### Integrability -/

variable (m : Measure ℝ) [IsFiniteMeasure m]

/-- A profile is integrable for a finite measure. -/
theorem integrable (γ : Profile) : Integrable (fun μ => (γ μ : ℝ)) m :=
  have ⟨C, le⟩ := γ.exists_upper_bound
  .of_bound (by fun_prop) C (.of_forall (by simpa))

/-- The product of two profiles is integrable for a finite measure. -/
theorem integrable_mul (γ δ : Profile) : Integrable (fun μ => (γ μ * δ μ : ℝ)) m :=
  (γ * δ).integrable m

/-! ### Superlevel sets -/

/-- The superlevel set `{μ | θ ≤ γ μ}` of the profile `γ`, as a measurable set. -/
def superlevel (γ : Profile) (θ : ℝ≥0) : {U : Set ℝ // MeasurableSet U} :=
  ⟨{μ | θ ≤ γ μ}, measurableSet_le measurable_const γ.measurable⟩

/-- The set `{γ ≥ θ}` grows when `γ` increases or `θ` decreases. -/
@[gcongr] theorem superlevel_mono {γ δ : Profile} {θ θ' : ℝ≥0} (le : γ ≤ δ) (ge : θ' ≤ θ) :
    γ.superlevel θ ≤ δ.superlevel θ' :=
  fun μ mem => ge.trans (le_trans mem (le μ))

/-- The set `{γ ≥ θ}` is everything if `γ ≥ θ` everywhere. -/
theorem superlevel_eq_top {γ : Profile} {θ : ℝ≥0} (le : ∀ μ, θ ≤ γ μ) : γ.superlevel θ = ⊤ :=
  top_unique fun μ _ => le μ

/-- The set `{γ ≥ θ}` is empty if `γ < θ` everywhere. -/
theorem superlevel_eq_bot {γ : Profile} {θ : ℝ≥0} (lt : ∀ μ, γ μ < θ) : γ.superlevel θ = ⊥ :=
  bot_unique fun μ => (lt μ).not_ge

/-- For a finite measure, the measure of the set `{γ ≥ θ}` is left continuous in `θ`. -/
theorem tendsto_measureReal_superlevel (γ : Profile) (θ : ℝ≥0) :
    Tendsto (fun s => m.real (γ.superlevel s)) (𝓝[<] θ) (𝓝 (m.real (γ.superlevel θ))) := by
  refine (ENNReal.tendsto_toReal (by finiteness)).comp <|
    tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure _ m
      (fun s => (γ.superlevel s).2) fun μ => ?_
  obtain le | lt := le_or_gt θ (γ μ)
  · exact eventually_nhdsWithin_of_forall fun s below => iff_of_true (le_trans below.le le) le
  · filter_upwards [Ioo_mem_nhdsLT lt] with s mem using iff_of_false mem.1.not_ge lt.not_ge

/-- The layer cake formula `∫ γ dm = ∫₀^∞ m {γ ≥ t} dt`, for a finite sum of such integrals. -/
theorem integral_sum_measureReal_superlevel {ι : Type} (s : Finset ι) (γ : ι → Profile)
    (m : ι → Measure ℝ) [∀ i, IsFiniteMeasure (m i)] :
    ∫ t in Ioi (0 : ℝ), ∑ i ∈ s, (m i).real ((γ i).superlevel t.toNNReal) =
      ∑ i ∈ s, ∫ μ, (γ i μ : ℝ) ∂m i := by
  -- Add Mathlib's formulas. Their form in `[0, ∞]` shows that each term is integrable in `t`.
  have nonneg (i) : 0 ≤ᵐ[m i] fun μ => (γ i μ : ℝ) := .of_forall fun μ => coe_nonneg _
  have integrableOn (i) : IntegrableOn (fun t : ℝ => (m i).real {μ | t ≤ γ i μ}) (Ioi 0) := by
    refine integrable_toReal_of_lintegral_ne_top
      (Antitone.measurable fun _ _ le => by gcongr).aemeasurable ?_
    rw [← lintegral_eq_lintegral_meas_le _ (nonneg i) (by fun_prop)]
    exact (integrable _ _).lintegral_lt_top.ne
  simp only [superlevel, Real.toNNReal_le_iff_le_coe,
    integral_finsetSum s fun i _ => integrableOn i,
    (integrable _ _).integral_eq_integral_meas_le (nonneg _)]

/-- **Layer cake formula.** For a finite measure `m` and finitely many pairs of profiles `γ i`,
`δ i`, the integral of `∑ i, m {γ i ≥ t, δ i ≥ t'}` over `t, t' > 0` equals
`∑ i, ∫ γ i * δ i dm`. -/
theorem integral_integral_sum_superlevel {ι : Type} (s : Finset ι) (γ δ : ι → Profile) :
    ∫ t in Ioi (0 : ℝ), ∫ t' in Ioi (0 : ℝ),
      ∑ i ∈ s, m.real ((γ i).superlevel t.toNNReal ∩ (δ i).superlevel t'.toNNReal) =
      ∑ i ∈ s, ∫ μ, (γ i μ * δ i μ : ℝ) ∂m := by
  -- Apply the formula in `t'` to `m` restricted to `{γ ≥ t}`, then in `t` to the measure `δ dm`.
  let weighted (i) := m.withDensity fun μ => δ i μ
  have finite (i) : IsFiniteMeasure (weighted i) := by
    simpa using isFiniteMeasure_withDensity_ofReal ((δ i).integrable m).2
  have weighted_apply (i U) : (weighted i).real U = ∫ μ in U, (δ i μ : ℝ) ∂m := by
    simp [weighted, withDensity_real_apply', lintegral_coe_eq_integral _ (integrable _ _),
      integral_nonneg, Pi.le_def]
  calc _ = ∫ t in Ioi (0 : ℝ), ∑ i ∈ s, (weighted i).real ((γ i).superlevel t.toNNReal) := by
        simp [weighted_apply, ← integral_sum_measureReal_superlevel,
          measureReal_restrict_apply (superlevel _ _).2, inter_comm]
    _ = ∑ i ∈ s, ∫ μ, (γ i μ : ℝ) ∂weighted i := integral_sum_measureReal_superlevel s γ weighted
    _ = _ := by
        simp [weighted, integral_withDensity_eq_integral_smul (measurable _), NNReal.smul_def,
          mul_comm]

end Profile

end MeasureTheory
