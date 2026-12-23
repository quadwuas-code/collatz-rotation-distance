import Lib.NumberField.Approximation.Covering

/-!
# Strong approximation, and Minkowski's theorem for real radii

This file draws consequences from the theorems of `Lib.NumberField.Approximation.Covering`. Let
`K` be a number field of degree `d`, and let `exp (r w)` be radii at its places, almost all `1`,
such that the average of `r` is at least `logDegreeRootDiscr K = 8 (1 + log d) + log |D_K| / d`. If
the radii at the primes are absolute values of elements of `K`, some number is within them of given
centres in `K` that are integral at almost all primes (`exists_abs_sub_le_exp`), by the Chinese
remainder theorem; this gives numbers of prescribed size and partitions of unity in
`New.WittVanishing`. The weak Minkowski theorem of `Covering` remains true for arbitrary real radii
at a finite set `T` of primes if the average is larger by `(∑ v ∈ T, log N(v)) / d`, which bounds
the cost of rounding them down (`exists_ne_zero_abs_le_of_truncatedCount_le`).
So let `max |x i|` be an `N`-th power of an
absolute value at each prime outside `T`. Then the projective point `x` has a multiple `c ^ N x`
with integral coordinates, and the logarithms of their conjugates are at most its height plus `N`
times the sum of this cost and `logDegreeRootDiscr K` (`exists_abs_pow_mul_le`); neither units nor
the class group enter.

Reference: Cassels, Fröhlich (eds.), Algebraic Number Theory, 1967, ch. II §15.
-/

open Module Function Real IsDedekindDomain

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {r : Place K → ℝ}

/-- **Strong approximation** with centres in `K`. Let `r` be a finitely supported function on the
places, with values in the value groups and an average of at least `logDegreeRootDiscr K`. Take
numbers `a w` indexed by the places, with `a v` integral at `v` for almost all primes `v`. Some `z`
is within `exp (r w)` of `a w` at each place `w`. -/
theorem exists_abs_sub_le_exp (hr : r.HasFiniteSupport) (mem : ∀ w, r w ∈ w.valueGroup)
    (volume : logDegreeRootDiscr K ≤ placeAverage r) {a : Place K → K}
    (integral : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in .cofinite, a (.finite v) ∈ v.valuationRing) :
    ∃ z : K, ∀ w : Place K, w.abs (z - a w) ≤ exp (r w) := by
  -- The Chinese remainder theorem gives a common centre `b` at the primes.
  obtain ⟨n, steps, hn⟩ := exists_forall_eq_mul_valueGroupStep hr mem
  obtain ⟨b, hb⟩ : ∃ b, ∀ v, (Place.finite v).abs (b - a (.finite v)) ≤ exp (r (.finite v)) := by
    simpa only [hn, Place.abs_finite_le_exp_mul_valueGroupStep_iff] using!
      HeightOneSpectrum.exists_valuation_sub_le steps integral
  -- Correct it at infinity by a number `u` that is small at the primes.
  obtain ⟨u, small, near⟩ := exists_abs_le_and_norm_sub_le hr mem volume
    (x := fun σ ↦ σ (a (.infinite (.mk σ)) - b)) (by simp [InfinitePlace.mk_conjugate_eq])
  refine ⟨b + u, Place.rec (fun w ↦ ?_) fun v ↦ ?_⟩
  · simpa [← w.norm_embedding_eq, sub_sub, norm_sub_rev] using near w.embedding
  · rw [add_sub_right_comm]
    exact (Place.isNonarchimedean_abs_finite v).abs_add_le (hb v) (small v)

/-- **A weak form of Minkowski's theorem** in dimension one for real bounds. Let `f` be finitely
supported and lie in the value group at all primes outside a finite set `T`. Let its average over
the places exceed the Minkowski-type constant `logDegreeRootDiscr K` by at least
`truncatedCount T`, which is `(∑ v ∈ T, log N(v)) / [K : ℚ]`. Then some nonzero number has absolute
value at most `exp (f w)` at each place `w`. -/
theorem exists_ne_zero_abs_le_of_truncatedCount_le {f : Place K → ℝ}
    {T : Set (HeightOneSpectrum (𝓞 K))}
    (hT : T.Finite) (mem : ∀ v ∉ T, f (.finite v) ∈ (Place.finite v).valueGroup)
    (le : truncatedCount T + logDegreeRootDiscr K ≤ placeAverage f)
    (hf : HasFiniteSupport f := by fun_prop) : ∃ c : K, c ≠ 0 ∧ ∀ w, w.abs c ≤ exp (f w) := by
  -- Round `f` down into the value groups. This loses at most a step at each prime of `T`.
  let loss := (Place.finite '' T).indicator Place.valueGroupStep
  have round (w : Place K) : ∃ r ∈ w.valueGroup, f w - loss w ≤ r ∧ r ≤ f w := by
    obtain w | v := w
    · exact ⟨f (.infinite w), trivial, by simp [loss]⟩
    by_cases hv : v ∈ T
    · obtain ⟨n, le, lt⟩ :=
        (existsUnique_zsmul_near_of_pos (Place.valueGroupStep_finite_pos v) (f (.finite v))).exists
      exact ⟨_, ⟨n, rfl⟩, by simpa [loss, hv, add_mul] using lt.le, le⟩
    · exact ⟨_, mem v hv, by simp [loss, hv]⟩
  choose r r_mem lower upper using round
  have finite_loss : HasFiniteSupport loss := (hT.image _).subset Set.support_indicator_subset
  have finite : HasFiniteSupport r := (hf.union finite_loss).subset fun w ↦ by
    grind [lower w, upper w]
  have volume : logDegreeRootDiscr K ≤ placeAverage r := by
    grw [← placeAverage_mono lower, placeAverage_sub, ← le]
    simp [loss, placeAverage_indicator_valueGroupStep]
  obtain ⟨c, ne, abs_le⟩ := exists_ne_zero_abs_le_exp finite r_mem volume
  exact ⟨c, ne, fun w ↦ by grw [abs_le w, upper]⟩

/-- **Scaling by a power.** Let `N ≠ 0`, and let `max |x i|` be an `N`-th power of an absolute value
at each prime outside a finite set `S`. Let `B` exceed the height of the projective point `x` by `N`
times the sum of `∑_{v ∈ S} log N(v) / [K : ℚ]` and `logDegreeRootDiscr K`. Then for some `c ≠ 0`
the numbers `c ^ N x i` are integral at the primes and at most `exp B` at the infinite places. -/
theorem exists_abs_pow_mul_le {N : ℕ} (hN : N ≠ 0) {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) {ι : Type*} [Finite ι] {x : ι → K} (power : ∀ v ∉ S,
      (N : ℝ)⁻¹ * log (⨆ i, (Place.finite v).abs (x i)) ∈ (Place.finite v).valueGroup) {B : ℝ}
    (hB : absLogHeight x + N * (truncatedCount S + logDegreeRootDiscr K) ≤ B) :
    ∃ c : K, c ≠ 0 ∧ ∀ i (w : Place K), w.abs (c ^ N * x i) ≤ exp (w.arch * B) := by
  -- Minkowski's theorem with the radii `max |x i| ^ (-1 / N)`, enlarged at infinity.
  let r (w : Place K) := (N : ℝ)⁻¹ * (w.arch * B - log (⨆ i, w.abs (x i)))
  have average : truncatedCount S + logDegreeRootDiscr K ≤ placeAverage r := by
    rwa [placeAverage_const_mul, placeAverage_sub, placeAverage_arch_mul,
      ← absLogHeight_eq_placeAverage, le_inv_mul_iff₀ (by positivity), le_sub_iff_add_le']
  obtain ⟨c, hc, size⟩ :=
    exists_ne_zero_abs_le_of_truncatedCount_le hS (by simpa [r] using power) average
  refine ⟨c, hc, fun i w ↦ ?_⟩
  grw [map_mul, map_pow, size, w.abs_le_exp_log_iSup x i, ← exp_nat_mul, ← exp_add,
    mul_inv_cancel_left₀ (by positivity), sub_add_cancel]

end NumberField
