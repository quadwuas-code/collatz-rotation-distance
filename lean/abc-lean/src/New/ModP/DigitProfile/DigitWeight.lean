import New.ModP.DigitProfile.Integral

/-!
# Weights on digits

This elementary file fixes the digit profiles used for the Witt vanishing theorem (steps 6 and 8,
`WittVanishing`). A digit profile (`DigitProfile.Basic`) has a function of a parameter `μ > 0` for
each base-`p` digit of a residue `E` modulo `pⁿ`, and selects a filtration. Here one function serves
for all digits, the `band`, which is `μ` on `(1 / 2, 3 / 2]`. The digit profile `low n j` is the
band on the `j` lowest digits; its filtration is a function of `E mod p ^ j`. A *digit weight*
(`DigitWeight n`) is a sum of nonnegative multiples of these. Equivalently it is the band times a
number `a l` on each digit `l < n`, with `a 0 ≥ a 1 ≥ ⋯ ≥ 0`; for example `(3, 1, 1, 0)` is
`2 • low 4 1 + low 4 3`. The proofs use only the first description.

Main result (`logInner_low`): for `j ≤ n` the squared norm of `low n j` is `j`, so each digit has
norm one. The namespace is that of `WittVanishing.DigitHeight`, which attaches points to digit
weights and bounds their heights.
-/

open ModP DigitProfile FiltrationCone Finset MeasureTheory
open scoped NNReal

noncomputable section

namespace DigitHeight

/-! ### The band -/

/-- The band: the profile that equals the parameter `μ` for `1 / 2 < μ ≤ 3 / 2` and is zero
elsewhere (`band_apply`). In the definition `ramp 2` is `μ` cut off at `0` and `2`.

The reasons for the value `μ` and for the interval `(1 / 2, 3 / 2]`:
* Up to the unit of the spectral measure, `μ` is a weight for which step 5 makes Witt vectors act
  (starting from `leastSaturating_filtration_leAlong`).
* An interval `(t, 3 t]` has the measure `log 3` for `dμ / μ`, the entropy of a digit in base `3`.
  So an integer uniform modulo `3 ^ n` acts, for these weights, like a uniform residue modulo `pⁿ`
  in the limit of large `p` (`IsPeriodSum.hasFullNorm_hom`). The prime `3` is unrelated to `p`.
* The choice `t = 1 / 2` gives the band the norm one for `dμ / μ` (`integral_band_sq`). -/
def band : MeasureTheory.Profile := (MeasureTheory.Profile.ramp 2).indicator (.Ioc 2⁻¹ (3 / 2))

theorem band_apply (μ : ℝ) : (band μ : ℝ) = (Set.Ioc 2⁻¹ (3 / 2)).indicator id μ := by
  by_cases mem : μ ∈ Set.Ioc (2⁻¹ : ℝ) (3 / 2)
  · have bounds : 0 ≤ μ ∧ μ ≤ 2 := by grind
    simp [band, Profile.ramp, mem, bounds, -Set.mem_Ioc]
  · simp [band, mem, -Set.mem_Ioc]

/-- The band on `j` digits is `μ` times a window. -/
theorem onLowDigits_band (j : ℕ) :
    onLowDigits j band = Profile.ramp 2 • window j 2⁻¹ (3 / 2) := by
  ext i μ : 2
  by_cases i < j <;> simp [band, window, Set.indicator_apply, *]

/-- The band has norm one for `dμ / μ`: the integral of `μ` over `(1 / 2, 3 / 2]` is one. -/
theorem integral_band_sq : ∫ μ, (band μ : ℝ) ^ 2 ∂Real.mulHaar = 1 := by
  have inside : Set.Ioc (2⁻¹ : ℝ) (3 / 2) ⊆ Set.Ioi 0 := by grind
  have value (μ) : (band μ : ℝ) ^ 2 / μ = (Set.Ioc 2⁻¹ (3 / 2)).indicator id μ := by
    simp [band_apply, Set.indicator_apply, sq, ite_div]
  simp only [Real.integral_mulHaar, value, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.2 inside]
  rw [← intervalIntegral.integral_of_le (by norm_num)]
  norm_num

/-! ### Weights on digits -/

/-- The digit profiles that `WittVanishing` puts on the `n` base-`p` digits of a residue modulo
`pⁿ`: the digit `l < n` gets `a l` times the profile `band`, for numbers `a 0 ≥ a 1 ≥ ⋯ ≥ 0`, and
higher digits get zero. These are the sums of nonnegative multiples of those with
`a = (1, …, 1, 0, …)`, so a subadditive bound for heights passes from the latter to all of them
(`induction`). -/
def DigitWeight (n : ℕ) : Submodule ℝ≥0 DigitProfile :=
  .span ℝ≥0 {onLowDigits j band | j ≤ n}

namespace DigitWeight

variable {n j : ℕ} {σ : Type}

instance : IsBotZeroClass (DigitWeight n) := ⟨fun _ => zero_le (α := DigitProfile)⟩

@[gcongr] theorem smul_mono {s t : ℝ≥0} {a b : DigitWeight n} (le : s ≤ t) (le' : a ≤ b) :
    s • a ≤ t • b :=
  smul_le_smul' (β := DigitProfile) le le' zero_le zero_le

/-- The band on the `min j n` lowest digits and zero on the others, the case `a = (1, …, 1, 0, …)`.
For `j ≤ n` its filtration depends only on the residue modulo `p ^ j`. -/
def low (n j : ℕ) : DigitWeight n := ⟨_, Submodule.subset_span ⟨min j n, by simp, rfl⟩⟩

theorem coe_low (hj : j ≤ n) : (low n j : DigitProfile) = onLowDigits j band :=
  congrArg (onLowDigits · band) (min_eq_left hj)

@[simp] theorem low_zero : low n 0 = 0 := by
  ext
  simp [low]

theorem low_le_smul {t : ℝ≥0} (one_le : 1 ≤ t) : low n j ≤ t • low n n := by
  have le : low n j ≤ low n n := monotone_onLowDigits _ (by simp)
  simpa using smul_mono one_le le

/-- Weights on a tuple with left and right entries: all `n` digits of the right entry `β` have the
weight `κ β`, and the left entries have none. -/
abbrev rightWeight {τ : Type} (κ : τ → ℝ≥0) (α : σ ⊕ τ) : DigitWeight n :=
  Sum.elim (fun _ => 0) κ α • low n n

/-- As the band is at most `2`, `low n j` is at most twice the indicator (`window`) of `j` digits
times `(1 / 2, 3 / 2]`. -/
theorem low_le_smul_window : (low n j).1 ≤ (2 : ℝ≥0) • window j 2⁻¹ (3 / 2) :=
  calc (low n j).1 ≤ onLowDigits j band := monotone_onLowDigits _ (min_le_left ..)
    _ = Profile.ramp 2 • window j 2⁻¹ (3 / 2) := onLowDigits_band j
    _ ≤ _ := fun _ _ => mul_le_mul_left (min_le_right ..) _

/-- A property that holds for the `low n j`, `j ≤ n`, and passes to sums and multiples holds for all
digit weights. -/
@[elab_as_elim] theorem induction {p : DigitWeight n → Prop} (low : ∀ j ≤ n, p (low n j))
    (add : ∀ a b, p a → p b → p (a + b)) (smul : ∀ (t : ℝ≥0) a, p a → p (t • a)) (a) : p a := by
  -- Induct over the span; zero is the generator with `j = 0`.
  obtain ⟨a, mem⟩ := a
  induction mem using Submodule.span_induction with
  | mem _ gen =>
    obtain ⟨j, le, rfl⟩ := gen
    simpa [DigitWeight.low, le] using low j le
  | zero => simpa only [low_zero] using! low 0 n.zero_le
  | add _ _ _ _ ha hb => exact add _ _ ha hb
  | smul t _ _ ha => exact smul t _ ha

/-- Digit weights vanish off `n` digits and the interval `(1 / 2, 3 / 2]`. -/
theorem isSupportedIn (a : DigitWeight n) : a.1.IsSupportedIn (window n 2⁻¹ (3 / 2)) := by
  induction a using induction with
  | low j hj => simpa only [coe_low hj, onLowDigits_band] using isSupportedIn_smul_window hj _
  | add _ _ left right => exact left.add right
  | smul t _ h => exact h.smul t

theorem isCompactlySupported (A : σ → DigitWeight n) : IsCompactlySupported fun α => (A α).1 :=
  ⟨by norm_num, fun α => isSupportedIn (A α)⟩

/-- For `j ≤ n` the squared norm `∑ₗ ∫ aₗ² dμ / μ` of `low n j` is the number `j` of its digits, as
the band has norm one. -/
theorem logInner_low (hj : j ≤ n) : logInner (low n j) (low n j) = j :=
  calc _ = ∫ μ, j * (band μ : ℝ) ^ 2 ∂Real.mulHaar := by
        simp +contextual [coe_low hj, logInner_onLowDigits, sum_congr rfl, sq, mul_left_comm]
    _ = _ := by rw [integral_const_mul, integral_band_sq, mul_one]

/-- If all numbers `a l` in a tuple of digit weights are at most `t`, its squared norm (the sum over
the entries, `profileInner`) is at most `t ^ 2` times the number of digits of all entries. -/
theorem profileInner_self_le_card_mul [Fintype σ] {A : σ → DigitWeight n} {t : ℝ≥0}
    (le : ∀ α, A α ≤ t • low n n) : profileInner (A ·) (A ·) ≤ Fintype.card σ * (n * t ^ 2) := by
  grw [profileInner_self_le_of_le_smul (isCompactlySupported fun _ => low n n) le]
  simp [profileInner, logInner_low, mul_comm (_ ^ 2), mul_assoc]

attribute [irreducible] low

end DigitWeight

end DigitHeight

