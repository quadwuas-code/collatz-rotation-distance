import New.WittVanishing.Atlas.OrderWithModulus
import Lib.NumberField.House.BallSize

/-!
# Small integers of an order: coordinates and partitions of unity

This file has the two facts on orders that the gluing of charts in step 8 uses; the plan of the
folder is in `Gluing.Defs`.

Let `R` be an order of `F` with modulus `I` and Minkowski threshold
`φ = 8 (1 + log d) + (log |disc F| + log N(I)) / d`, `d = [F : ℚ]` (`OrderWithModulus`). A point of
small height has small projective coordinates in `R` (`exists_projective_coordinates`). Here a chart
is only an index `f` in a finite set `Φ` with a tuple `z f` of numbers. Let each place choose a
chart whose numbers `z f l` are near `R` there: in `R + I` at a prime, at most `exp (τ l)` at
infinity (`IsNear`). Main result (`exists_partition_of_unity`): if all `B + τ l` are at least
`#Φ + φ` plus the height of the `z f l`, every `W ∈ R` of house at most `e ^ B` is `∑ N f` with
`N f * z f l` in `R`, of house at most `e ^ (B + τ l + 1)`.
Idea: by strong approximation take `N f` close to `W`
where `f` is chosen and close to `0` elsewhere, with errors small against the poles of the `z f l`.
For coprime `a, b ∈ ℤ` and the charts `(1, a / b)`, `(1, b / a)` this is Bézout's identity
`W = k b + k' a`.

Reference: strong approximation: Cassels, Global fields, in Cassels, Fröhlich (eds.), Algebraic
Number Theory, 1967, ch. II §15; Bézout identity with sizes, folklore.
-/

open NumberField Real Function

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F] {η : Type} [Fintype η] {B : ℝ}

/-! ### Notation for places

The absolute value `v.abs` extends the usual real or `p`-adic one of `ℚ`. The number `v.arch` is `1`
at infinite places and `0` at primes, and `R.modulusSize v` is `-log |I|_v` at primes and `0` at
infinite places. So `exp (v.arch * c - R.modulusSize v)` is `|I|_v` at a prime and `exp c` at
infinity. -/

namespace OrderWithModulus

variable (R : OrderWithModulus F)

/-- **Small projective coordinates.** A point `x` over `F` has projective coordinates `(Γ : Γ x)` in
`R`, with `Γ ≠ 0` at `none` and `Γ x_l` at `some l`, of house at most `exp B` (`logHouseBall`),
if `B` is at least the height of `(1 : x)` plus the Minkowski threshold. -/
theorem exists_projective_coordinates (x : η → F)
    (le : affineAbsLogHeight x + R.minkowskiThreshold ≤ B) :
    ∃ y : Option η → 𝓞 F,
      y none ≠ 0 ∧ (∀ l, y (some l) = x l * y none) ∧ ∀ o, y o ∈ R.logHouseBall B := by
  -- Let `exp (H v)` be the size at `v` of `X = (1 : x)`. Minkowski's theorem gives a `Γ` so small
  -- against `exp (-H v)` that all `X o * Γ` are near `0`, hence near `R`.
  let X (o : Option η) := o.elim 1 x
  let H (v : Place F) := log (⨆ o, v.abs (X o))
  have volume : R.minkowskiThreshold ≤ placeAverage fun v ↦ v.arch * B - H v := by
    rw [placeAverage_sub, placeAverage_arch_mul, ← absLogHeight_eq_placeAverage]
    exact le_sub_iff_add_le'.2 le
  obtain ⟨Γ, ne, Γ_le⟩ :
      ∃ Γ ≠ 0, ∀ v : Place F, v.abs Γ ≤ exp (v.arch * B - H v - R.modulusSize v) :=
    R.exists_ne_zero_abs_le (by fun_prop) (by simp [H, sub_mem]) volume
  have small (o) (v : Place F) : v.abs (X o * Γ) ≤ exp (v.arch * B - R.modulusSize v) := by
    grw [map_mul, Γ_le, v.abs_le_exp_log_iSup X o, ← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  have integral (o) : ∃ y ∈ R.logHouseBall B, y = X o * Γ :=
    exists_mem_logHouseBall_of_forall_isNear fun v ↦ .of_abs_le (small o v)
  choose y mem y_eq using integral
  refine ⟨y, ?_, by simp [y_eq, X], mem⟩
  simpa [← RingOfIntegers.coe_eq_zero_iff, y_eq, X] using ne

/-! ### Partitions of unity -/

section

variable {R} {τ : ℝ} {z z' : F}

/-- A sum of two numbers near `R` is near `R`; at infinity the bound grows by `log 2 ≤ 1`. -/
theorem IsNear.add : ∀ {v : Place F}, R.IsNear τ z v → R.IsNear τ z' v → R.IsNear (τ + 1) (z + z') v
  | .infinite w, (near : w z ≤ exp τ), (near' : w z' ≤ exp τ) =>
    calc w (z + z') ≤ w z + w z' := w.1.add_le z z'
      _ ≤ exp (τ + 1) := by grw [near, near', ← mul_two, exp_one_gt_two, exp_add]
  | .finite v, ⟨y, hy, near⟩, ⟨y', hy', near'⟩ => ⟨y + y', add_mem hy hy', by
    push_cast
    grw [add_sub_add_comm, Place.isNonarchimedean_abs_finite v _ _, near, near', max_self]⟩

/-- A number near `R` stays so when multiplied by an element of `R`; the bounds at infinity add. -/
theorem IsNear.mul_left {W : 𝓞 F} (hW : W ∈ R.logHouseBall B) :
    ∀ {v : Place F}, R.IsNear τ z v → R.IsNear (B + τ) (W * z) v
  | .infinite w, (near : w z ≤ exp τ) => by
    grw [IsNear, map_mul, house_le_iff_forall_infinitePlace.1 hW.2 w, near, exp_add]
  | .finite v, ⟨y, hy, near⟩ => ⟨W * y, mul_mem hW.1 hy, by
    push_cast
    grw [← mul_sub, map_mul, near, Place.abs_finite_le_one_of_isIntegral v W.isIntegral_coe,
      one_mul]⟩

end

/-- **Strong approximation with a prescribed sum.** Let each place choose an element of a finite set
`Φ`, and let the log radii `r v` lie in the value groups (`valueGroup`), be zero at almost all
places, and have mean at least the Minkowski threshold. Then every `q ∈ F` is a
sum `∑ N f` with `N f` close to `q` at the places that choose `f`, close to `0` elsewhere, and zero
if no place chooses `f`. The error is at most `exp (r v) |I|_v`, times `exp #Φ` at infinite places.
This factor arises as one term is corrected to give the exact sum, and so collects the errors of the
others. -/
theorem exists_sum_eq_abs_sub_le {r : Place F → ℝ} (finite : r.HasFiniteSupport)
    (mem : ∀ v, r v ∈ v.valueGroup) (volume : R.minkowskiThreshold ≤ placeAverage r) {Φ : Type}
    [Fintype Φ] (chart : Place F → Φ) (q : F) :
    ∃ N : Φ → F, ∑ f, N f = q ∧ (∀ f ∉ Set.range chart, N f = 0) ∧ ∀ f v,
      v.abs (N f - {v | chart v = f}.indicator (fun _ ↦ q) v) ≤
        exp (v.arch * Fintype.card Φ + (r v - R.modulusSize v)) := by
  -- Let `b f v` be `q` or `0`, as `v` chooses `f` or not. Approximate these targets, and replace
  -- one chosen term by `q` minus the others.
  classical
  let b (f) := {v | chart v = f}.indicator fun _ ↦ q
  have approx (f) : ∃ a, (f ∉ Set.range chart → a = 0) ∧
      ∀ v, v.abs (a - b f v) ≤ exp (r v - R.modulusSize v) := by
    by_cases chosen : f ∈ Set.range chart
    · simpa only [chosen, not_true, false_implies, true_and] using
        R.strong_approximation finite mem volume ..
    · exact ⟨0, fun _ ↦ rfl, fun v ↦ by simp [b, show chart v ≠ f by grind, exp_nonneg]⟩
  choose a zero near using approx
  let f₀ := chart (.infinite (Classical.arbitrary _))
  let others := Finset.univ.erase f₀
  refine ⟨update a f₀ (q - ∑ f ∈ others, a f), ?_, by grind, fun f v ↦ ?_⟩
  · simp [Finset.sum_update_of_mem, Finset.sdiff_singleton_eq_erase, others]
  rw [exp_add]
  obtain rfl | ne := eq_or_ne f f₀
  · -- The targets add up to `q`, so the error of this term is minus the sum of the others.
    have centres : ∑ f, b f v = q := by simp [b, Set.indicator_apply]
    have error_eq : q - ∑ f ∈ others, a f - b f₀ v = -∑ f ∈ others, (a f - b f v) := by
      simp [others, centres, sub_right_comm]
    grw [update_self, error_eq, v.abs.map_neg,
      v.abs.sum_le_card_pow_arch_mul (exp_nonneg _) fun f _ ↦ near f v, Finset.card_le_univ,
      v.natCast_pow_arch_le, mul_comm _ (v.arch : ℝ)]
  · grw [update_of_ne ne, near, ← one_le_exp (x := _ * _) (by positivity), one_mul]

/-- **Partition of unity**, with an integer `W` in place of `1`. Each index `f ∈ Φ` (a chart) has
numbers `z f l`. Let each place `v` choose a chart whose numbers are near `R` at `v`: congruent to
an element of `R` modulo `I` at a prime, at most `exp (τ l)` at an infinite place (`τ l` may be
negative). Let `W ∈ R` have house at most `exp B`, and let each `B + τ l` be at least `#Φ`, plus the
height of all the `z f l`, plus the mean log radius from which on Minkowski's theorem applies
(`minkowskiThreshold`).

Then `W = ∑ N f`, where each `N f` is a common denominator for its chart: the `N f * z f l` lie in
`R` and have house at most `exp (B + τ l + 1)`; the `1 ≥ log 2` pays for adding a target and an
error. Also `N f = 0` if no place chooses `f`. To have `N f` in `R`, include `1` among the `z f l`,
with `τ l = 0`. -/
theorem exists_partition_of_unity {Φ : Type} [Fintype Φ]
    (chart : Place F → Φ) {z : Φ → η → F} {τ : η → ℝ}
    (near : ∀ v l, R.IsNear (τ l) (z (chart v) l) v) {W : 𝓞 F} (hW : W ∈ R.logHouseBall B)
    (large : ∀ l,
      Fintype.card Φ + R.minkowskiThreshold + absLogHeight (uncurry z) ≤ B + τ l) :
    ∃ N : Φ → F, ∑ f, N f = W ∧ (∀ f ∉ Set.range chart, N f = 0) ∧
      ∀ f l, ∃ y ∈ R.logHouseBall (B + τ l + 1), y = N f * z f l := by
  -- Split `W` with errors that are small against the largest size `exp (H v)` of the `z f l`.
  let H (v : Place F) := log (⨆ p, v.abs (uncurry z p))
  let c := R.minkowskiThreshold + absLogHeight (uncurry z)
  have volume : R.minkowskiThreshold ≤ placeAverage fun v ↦ v.arch * c - H v := by
    rw [placeAverage_sub, placeAverage_arch_mul, ← absLogHeight_eq_placeAverage,
      add_sub_cancel_right]
  obtain ⟨N, sum_eq, unused, close⟩ :=
    R.exists_sum_eq_abs_sub_le (by fun_prop) (by simp [H, sub_mem]) volume chart W
  refine ⟨N, sum_eq, unused, fun f l ↦ R.exists_mem_logHouseBall_of_forall_isNear fun v ↦ ?_⟩
  -- Let `b` be `W` or `0`, as `v` chooses `f` or not. Then `(N f - b) * z f l` is small, and
  -- `b * z f l` is near `R`.
  let b := {v | chart v = f}.indicator (fun _ ↦ (W : F)) v
  have error_near : R.IsNear (B + τ l) ((N f - b) * z f l) v := .of_abs_le <| by
    have z_le : v.abs (z f l) ≤ exp (H v) := v.abs_le_exp_log_iSup (uncurry z) (f, l)
    grw [map_mul, close, z_le, ← large l, ← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  have target_near : R.IsNear (B + τ l) (b * z f l) v := by
    obtain rfl | ne := eq_or_ne (chart v) f
    · simpa [b] using (near v l).mul_left hW
    · exact .of_abs_le (by simp [b, ne, exp_nonneg])
  simpa [sub_mul] using error_near.add target_near

end OrderWithModulus

end WittVanishing
