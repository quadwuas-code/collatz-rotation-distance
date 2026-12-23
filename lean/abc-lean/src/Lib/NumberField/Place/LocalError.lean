import Lib.NumberField.Approximation.Strong
import Lib.NumberField.Discriminant.Bounds
import Lib.NumberField.Place.LogBound

/-!
# Local errors: effective functions of bounded degree on the places

This file describes the error terms of local estimates that can be summed over the places of a
number field `F`. Such errors arise in elimination theory (`Lib.Elimination.Coordinates.Shadow`),
and are added up in the short tangent, tangent lifting and short basis theorems of `New.Vojta`.

An estimate may hold at each place `w` up to a factor `exp (m w)`, the *local error*. For example
`|x + y|_w ≤ exp (m w) * max |x|_w |y|_w`, with `m` equal to `log 2` at the infinite places and `0`
at the primes. The function `m` is *effective of degree at most* a real number `K`
(`IsEffectiveOfDegreeLE K m`) if it is nonnegative, zero at almost all places, and its average with
the weights `[F_w : ℚ_p] / [F : ℚ]` is at most `K`. This imitates an effective Arakelov divisor, and
the bounds add under sums and stay the same in an extension field. The examples are the indicator
function `w.arch` of the infinite places (of degree `1`), `|log |x|_w|` for a number `x` (of
degree `2 h(x)`), `log⁺ max |c i|_w` for finitely many numbers (their affine height),
a finite set of primes (its truncated count), and the ramification over a subfield (at most the
relative logarithmic root discriminant, by Dedekind's bound for the different). By Markov's
inequality (`IsEffectiveOfDegreeLE.exists_truncatedCount_le`), numbers of small height are integral
outside few primes (`exists_truncatedCount_le_valuation_le_one`).

Reference: Lang, Fundamentals of Diophantine Geometry, 1983, ch. 10 (`M_K`-constants); Dedekind
1882.
-/

open IsDedekindDomain Real Function

namespace NumberField

variable {F : Type*} [Field F] [NumberField F] {K K' : ℝ} {m m' : Place F → ℝ}

/-- The function `m` on the places is nonnegative, has finite support and has average at most the
real number `K`: an effective Arakelov divisor of normalised degree at most `K`. It serves as the
logarithm of the error factor in an estimate at all places. An example is `log⁺ |x|`, with `K` the
height of `x`. -/
structure IsEffectiveOfDegreeLE (K : ℝ) (m : Place F → ℝ) : Prop where
  hasFiniteSupport : HasFiniteSupport m
  nonneg : ∀ w, 0 ≤ m w
  /-- The sum of the `m w`, with the weights `[F_w : ℚ_p] / [F : ℚ]`, is at most `K`. -/
  placeAverage_le : placeAverage m ≤ K

theorem IsEffectiveOfDegreeLE.mono (h : IsEffectiveOfDegreeLE K m) (le : K ≤ K') :
    IsEffectiveOfDegreeLE K' m :=
  { h with placeAverage_le := h.placeAverage_le.trans le }

/-- The sum of two effective functions is effective, and the bounds for the degrees add. -/
theorem IsEffectiveOfDegreeLE.add (h : IsEffectiveOfDegreeLE K m)
    (h' : IsEffectiveOfDegreeLE K' m') : IsEffectiveOfDegreeLE (K + K') (m + m') where
  hasFiniteSupport := h.hasFiniteSupport.add h'.hasFiniteSupport
  nonneg w := add_nonneg (h.nonneg w) (h'.nonneg w)
  placeAverage_le := (placeAverage_add h.hasFiniteSupport h'.hasFiniteSupport).trans_le
    (add_le_add h.placeAverage_le h'.placeAverage_le)

/-- A finite sum of effective functions is effective, and the bounds for the degrees add. -/
theorem IsEffectiveOfDegreeLE.sum {ι : Type*} [Fintype ι] {K : ι → ℝ} {m : ι → Place F → ℝ}
    (h : ∀ i, IsEffectiveOfDegreeLE (K i) (m i)) :
    IsEffectiveOfDegreeLE (∑ i, K i) fun w ↦ ∑ i, m i w := by
  have finite (i) := (h i).hasFiniteSupport
  refine ⟨by fun_prop, fun w ↦ Finset.sum_nonneg fun i _ ↦ (h i).nonneg w, ?_⟩
  grw [placeAverage_sum, fun i ↦ (h i).placeAverage_le]

/-- Multiplying an effective function by `r ≥ 0` multiplies the bound for its degree by `r`. -/
theorem IsEffectiveOfDegreeLE.const_mul (h : IsEffectiveOfDegreeLE K m) {r : ℝ} (hr : 0 ≤ r) :
    IsEffectiveOfDegreeLE (r * K) fun w => r * m w where
  hasFiniteSupport := h.hasFiniteSupport.comp (mul_zero r)
  nonneg w := mul_nonneg hr (h.nonneg w)
  placeAverage_le := by grw [placeAverage_const_mul, h.placeAverage_le]

/-- An effective function on the places of a subfield `k`, read on the places of `F` above them, is
effective with the same bound for the degree. -/
theorem IsEffectiveOfDegreeLE.comp_under {k : Type} [Field k] [NumberField k] [Algebra k F]
    {m : Place k → ℝ} (h : IsEffectiveOfDegreeLE K m) :
    IsEffectiveOfDegreeLE K fun w : Place F ↦ m (w.under k) where
  hasFiniteSupport := Place.hasFiniteSupport_comp_under F h.hasFiniteSupport
  nonneg _ := h.nonneg _
  placeAverage_le := (placeAverage_under F h.hasFiniteSupport).trans_le h.placeAverage_le

/-- **Markov's inequality** for primes. An effective function `m` of degree at most `K` is less than
the step `(log p) / e` of the value group at each prime outside a finite set `T`, whose truncated
count `(∑_{v ∈ T} log N v) / [F : ℚ]` is at most `K`. -/
theorem IsEffectiveOfDegreeLE.exists_truncatedCount_le (h : IsEffectiveOfDegreeLE K m) :
    ∃ T : Set (HeightOneSpectrum (𝓞 F)), T.Finite ∧ truncatedCount T ≤ K ∧
      ∀ v ∉ T, m (.finite v) < (Place.finite v).valueGroupStep := by
  -- Let `T` be the set of primes where `m` is a step or more.
  obtain ⟨support, nonneg, average_le⟩ := h
  let T := {v | (Place.finite v).valueGroupStep ≤ m (.finite v)}
  have finite : T.Finite := (Place.hasFiniteSupport_iff_comp_finite.1 support).subset fun v le ↦
    ((Place.valueGroupStep_finite_pos v).trans_le le).ne'
  refine ⟨T, finite, average_le.trans' ?_, by simp [T]⟩
  have le : (Place.finite '' T).indicator Place.valueGroupStep ≤ m :=
    Set.indicator_le' (by simp [T]) fun w _ ↦ nonneg w
  simpa [placeAverage_indicator_valueGroupStep] using
    placeAverage_mono le ((finite.image _).subset Set.support_indicator_subset)

/-! ### Examples of effective functions -/

/-- The factor `n ^ w.arch` of the triangle inequality for `n` terms is at most `exp (n w.arch)`. -/
theorem Place.natCast_pow_arch_le (w : Place F) (n : ℕ) :
    (n : ℝ) ^ w.arch ≤ exp (n * w.arch) := by
  grw [mul_comm, exp_nat_mul, ← add_one_le_exp, ← zero_le_one, add_zero]

/-- The function that is `1` at the infinite places and `0` at the primes is effective of degree at
most `1`. -/
theorem isEffectiveOfDegreeLE_arch : IsEffectiveOfDegreeLE 1 fun w : Place F => (w.arch : ℝ) where
  hasFiniteSupport := Place.hasFiniteSupport_arch
  nonneg _ := Nat.cast_nonneg _
  placeAverage_le := placeAverage_arch.le

/-- The function `|log |x|_w|` is effective of degree at most twice the height of `x`. -/
theorem isEffectiveOfDegreeLE_abs_log_abs (x : F) :
    IsEffectiveOfDegreeLE (2 * absLogHeight₁ x) fun w ↦ |log (w.abs x)| :=
  ⟨by fun_prop, fun _ ↦ abs_nonneg _, (placeAverage_abs_log_abs x).le⟩

/-- Finitely many numbers `c i` satisfy `|c i|_w ≤ exp (m w)` at every place `w`, for one effective
function `m` whose degree is at most the affine height of `c`, namely for `log⁺ max |c i|`. -/
theorem exists_isEffectiveOfDegreeLE_abs_le {ι : Type*} [Finite ι] (c : ι → F) :
    ∃ m : Place F → ℝ,
      IsEffectiveOfDegreeLE (affineAbsLogHeight c) m ∧ ∀ w i, w.abs (c i) ≤ exp (m w) :=
  ⟨fun w ↦ log⁺ (⨆ i, w.abs (c i)),
    ⟨by fun_prop, fun _ ↦ posLog_nonneg, (affineAbsLogHeight_eq_placeAverage c).ge⟩,
    fun w ↦ w.abs_le_exp_posLog_iSup c⟩

/-- Finitely many elements `x i` of `F` are integral outside a finite set `T` of primes whose
truncated count `(∑_{v ∈ T} log N v) / [F : ℚ]` is at most the affine logarithmic height of
the point `x`. -/
theorem exists_truncatedCount_le_valuation_le_one {ι : Type*} [Finite ι] (x : ι → F) :
    ∃ T : Set (HeightOneSpectrum (𝓞 F)), T.Finite ∧ truncatedCount T ≤ affineAbsLogHeight x ∧
      ∀ v ∉ T, ∀ i, v.valuation F (x i) ≤ 1 := by
  -- Apply Markov's inequality to the effective function that bounds the `x i`.
  obtain ⟨m, effective, abs_le⟩ := exists_isEffectiveOfDegreeLE_abs_le x
  obtain ⟨T, finite, count_le, small⟩ := effective.exists_truncatedCount_le
  exact ⟨T, finite, count_le, fun v hv i ↦
    Place.valuation_le_one_of_abs_lt v (by grw [abs_le, exp_lt_exp, small v hv])⟩

/-- Let `S` be a finite set of primes. The function that is `-log |π|`, for a uniformiser `π`, at
the primes of `S` and zero elsewhere is effective of degree at most the truncated count
`(∑_{v ∈ S} log N(v)) / [F : ℚ]`. -/
theorem isEffectiveOfDegreeLE_indicator_valueGroupStep {S : Set (HeightOneSpectrum (𝓞 F))}
    (finite : S.Finite) :
    IsEffectiveOfDegreeLE (truncatedCount S)
    ((Place.finite '' S).indicator Place.valueGroupStep) where
  hasFiniteSupport := (finite.image _).subset Set.support_indicator_subset
  nonneg := Set.indicator_nonneg fun w _ => w.valueGroupStep_nonneg
  placeAverage_le := by simp [placeAverage_indicator_valueGroupStep]

variable (F) in
/-- **Dedekind's bound.** Call `-log |π|`, for a uniformiser `π`, the step at a prime, and let it be
`0` at infinity. For a subfield `k`, the step at the place of `k` below `w` minus the step at `w` is
a nonnegative function of finite support with average at most
`log (rootDiscr F) - log (rootDiscr k)`. -/
theorem isEffectiveOfDegreeLE_valueGroupStep_under_sub (k : Type) [Field k] [NumberField k]
    [Algebra k F] : IsEffectiveOfDegreeLE (log (rootDiscr F) - log (rootDiscr k))
      fun w : Place F ↦ (w.under k).valueGroupStep - w.valueGroupStep := by
  -- This is the divisor with the coefficients `e - 1`, which are at most those of the different.
  have eq : (fun w : Place F ↦ (w.under k).valueGroupStep - w.valueGroupStep) =
      Place.divisorSize fun w ↦ w.asIdeal.ramificationIdx (𝓞 k) - 1 := by
    ext (_ | _) <;> simp [Place.valueGroupStep_under, sub_one_mul, -Place.under_finite]
  refine ⟨eq ▸ by fun_prop, fun w ↦ sub_nonneg.2 (w.valueGroupStep_le_valueGroupStep_under k), ?_⟩
  rw [eq, placeAverage_divisorSize, log_rootDiscr_eq_add_primeAverage k F, add_sub_cancel_left]
  exact primeAverage_mono fun w ↦
    sub_le_iff_le_add.2 (mod_cast w.ramificationIdx_le_differentExponent_add_one)

end NumberField
