import Lib.Height.House
import Lib.NumberField.Approximation.Strong
import New.WittVanishing.CriticalValue.Defs

/-!
# Orders with modulus

This file says what integrality means in the hypothesis of the Witt vanishing theorem (step 8,
`Atlas.Basic`): chart coordinates lie locally in a subring `R` of the integers of a number field
`F`. For `F = ℚ` take `R = ℤ`, `I = 1` and `φ = 8` below, and read only `IsNear`. In general the
proof needs the elements of `R`, up to a fixed factor `m`, to be *critical values*: values of
polynomials over `ℤ` at integral points where their low derivatives vanish (`CriticalValue.Defs`).
For `R = 𝓞 F` (`top`) the height bound must exceed a large multiple of `log |disc F| / d`,
`d = [F : ℚ]`, to pay for `m` (`inVanishingRange_top`). The ring of critical values
(`criticalValues`; `ℤ[4 √2]` for `ℚ(√2)` and order two) has `m = 1` and avoids this cost, as abc
needs, but it is cut out by congruences.

An *order with modulus* (`OrderWithModulus`) is a subring `R` of `𝓞 F` with an ideal
`I = ∏ 𝔭 ^ e(𝔭) ≠ 0` such that an integer that lies in `R + 𝔭 ^ e(𝔭)` for every `𝔭` lies in `R`, and
`R` meets all residue classes at the primes of `I`. *Near* `R` (`IsNear`) is the local form of lying
in `R` with house at most `exp τ`. The *Minkowski threshold* is
`φ = 8 (1 + log d) + (log |disc F| + log N(I)) / d`. Main results: let log radii `r v`, in the value
groups and almost all zero, have mean at least `φ` over the places, where `|·|_v` (`v.abs`) extends
the usual absolute values of `ℚ`.
Then the adelic box `|c|_v ≤ exp (r v) |I|_v` contains a nonzero `c ∈ F`
(`exists_ne_zero_abs_le`). And some number is close to a given `q` at given places and to `0` at the
others, up to `I` and `exp φ` (`strong_approximation`). Read by `Atlas.Basic` and `Gluing`.
-/

open NumberField IsDedekindDomain Function Real

noncomputable section

namespace WittVanishing

variable (F : Type) [Field F] [NumberField F]

/-- A subring `R` of `𝓞 F` with a modulus `I = ∏ 𝔭 ^ exponent 𝔭` such that membership in `R` is
decided modulo `𝔭 ^ exponent 𝔭`, one prime at a time; so `I ⊆ R`. Examples are `𝓞 F` with `I = 1`,
and `ℤ[2 i]` in `ℤ[i]` with `I = (2) = (1 + i) ^ 2`. But `ℤ[3 i]` is none, as it misses residue
classes at the prime `3`. The coordinates of charts take their values near such a ring. -/
structure OrderWithModulus extends Subring (𝓞 F) where
  /-- The power of a prime in the modulus `I`; it need not be the least possible one. -/
  exponent : HeightOneSpectrum (𝓞 F) → ℕ
  /-- Only finitely many primes divide the modulus. -/
  finite : HasFiniteSupport exponent
  /-- An integer that is congruent to an element of `R` modulo each `𝔭 ^ exponent 𝔭` lies in `R`. -/
  mem_of_forall : ∀ z, (∀ v, ∃ y ∈ toSubring, z - y ∈ v.asIdeal ^ exponent v) → z ∈ toSubring
  /-- `R` meets all residue classes at the primes of the modulus, at all of them at once. So an
  integer is locally an element of `R` plus a multiple of the prime, which the charts for abc use
  (`Vojta.Abc.OrderApproximation`). -/
  exists_sub_mem : ∀ β : HeightOneSpectrum (𝓞 F) → 𝓞 F,
    ∃ y ∈ toSubring, ∀ v, exponent v ≠ 0 → y - β v ∈ v.asIdeal

variable {F}

namespace OrderWithModulus

variable (R : OrderWithModulus F)

/-- The size of the modulus `I` of `R`, which lies in the conductor but need not equal it: the
number `-log |I|_v` at a prime `v`, and zero at infinite places. Its mean over the places is
`log N(I) / [F : ℚ]`. -/
def modulusSize : Place F → ℝ := Place.divisorSize (R.exponent ·)

@[simp] theorem modulusSize_infinite (w) : R.modulusSize (.infinite w) = 0 := rfl

theorem modulusSize_nonneg : ∀ v, 0 ≤ R.modulusSize v := Place.divisorSize_nonneg (by simp)

theorem modulusSize_mem : ∀ v, R.modulusSize v ∈ v.valueGroup :=
  Place.divisorSize_mem (R.exponent ·)

@[fun_prop]
theorem hasFiniteSupport_modulusSize : HasFiniteSupport R.modulusSize :=
  Place.hasFiniteSupport_divisorSize (R.finite.subset (by simp))

/-- The Minkowski threshold `φ = 8 (1 + log d) + (log |disc F| + log N(I)) / d`: a mean log radius,
not the least one, from which on an adelic box, shrunk by the modulus, contains a nonzero number.
The part without `I` is `logDegreeRootDiscr F`, and `placeAverage` weights `v` by
`[F_v : ℚ_v] / d`. -/
def minkowskiThreshold : ℝ := logDegreeRootDiscr F + placeAverage R.modulusSize

theorem logDegreeRootDiscr_le_minkowskiThreshold : logDegreeRootDiscr F ≤ R.minkowskiThreshold :=
  le_add_of_nonneg_right (placeAverage_nonneg R.modulusSize_nonneg)

theorem minkowskiThreshold_nonneg : 0 ≤ R.minkowskiThreshold := by
  linarith [one_le_logDegreeRootDiscr F, R.logDegreeRootDiscr_le_minkowskiThreshold]

section Radii

variable {r : Place F → ℝ} (finite : r.HasFiniteSupport) (mem : ∀ v, r v ∈ v.valueGroup)
  (volume : R.minkowskiThreshold ≤ placeAverage r)
include finite mem volume

/-- **A weak form of Minkowski's theorem**, with a modulus. Let the log radii `r v` vanish at almost
all places, be values of `log |·|_v` at the primes (`valueGroup`), and have mean at least `φ`.
Then some `c ≠ 0` has `|c|_v ≤ exp (r v) |I|_v` at all places. -/
theorem exists_ne_zero_abs_le :
    ∃ c ≠ 0, ∀ v, v.abs c ≤ exp (r v - R.modulusSize v) := by
  refine exists_ne_zero_abs_le_exp
    (by fun_prop) (fun v ↦ sub_mem (mem v) (R.modulusSize_mem v)) ?_
  rwa [placeAverage_sub, le_sub_iff_add_le]

/-- **Strong approximation** with a modulus. For such radii some `c` is within `exp (r v) |I|_v` of
`q` at the places `v` of `S`, and of `0` at all other places. -/
theorem strong_approximation (S : Set (Place F)) (q : F) :
    ∃ c, ∀ v, v.abs (c - S.indicator (fun _ ↦ q) v) ≤ exp (r v - R.modulusSize v) := by
  refine exists_abs_sub_le_exp (by fun_prop) (fun v ↦ sub_mem (mem v) (R.modulusSize_mem v)) ?_ ?_
  · rwa [placeAverage_sub, le_sub_iff_add_le]
  · -- The number `q` has finitely many poles.
    filter_upwards [HeightOneSpectrum.eventually_mem_valuationRing q] with v integral
    by_cases hv : .finite v ∈ S <;> simp [hv, integral]

end Radii

/-! ### Numbers near the order -/

/-- The number `z` is near `R` at a place: at a prime `v` it has `|z - y|_v ≤ |I|_v` for some
`y ∈ R`, and at an infinite place it has absolute value at most `exp τ`, which is only a bound for
its size. This is the local form of being an element of `R` of house at most `exp τ`
(`exists_mem_logHouseBall_of_forall_isNear`). For `R = 𝓞 F` it says `|z|_v ≤ 1` at a prime. -/
def IsNear (τ : ℝ) (z : F) : Place F → Prop
  | .infinite w => w z ≤ exp τ
  | .finite v =>
    ∃ y ∈ R.toSubring, (Place.finite v).abs (z - y) ≤ exp (-R.modulusSize (.finite v))

variable {R} {τ : ℝ} {z : F}

/-- A number is near `R` where it is near `0`; here `v.arch` is `1` at infinite places and `0` at
primes. -/
theorem IsNear.of_abs_le :
    ∀ {v : Place F}, v.abs z ≤ exp (v.arch * τ - R.modulusSize v) → R.IsNear τ z v
  | .infinite _, le => by simpa using! le
  | .finite _, le => ⟨0, zero_mem _, by simpa using le⟩

variable (R) in
theorem isNear_one : ∀ v, R.IsNear 0 1 v
  | .infinite _ => by simp [IsNear]
  | .finite _ => ⟨1, one_mem _, by simp [exp_nonneg]⟩

/-- A number near `R` is integral at a prime, by the ultrametric inequality, and at most `exp τ` at
infinity. -/
theorem IsNear.abs_le : ∀ {v : Place F}, R.IsNear τ z v → v.abs z ≤ exp (v.arch * τ)
  | .infinite _, le => by simpa using! le
  | .finite v, ⟨y, _, close⟩ => by
    grw [← sub_add_cancel z y, Place.isNonarchimedean_abs_finite v _ _, close,
      Place.abs_finite_le_one_of_isIntegral v y.isIntegral_coe, ← R.modulusSize_nonneg]
    simp

/-- An integer `y` has `|y|_v ≤ |I|_v` if and only if it lies in the `v`-part of the modulus. -/
theorem abs_le_iff_mem {v : HeightOneSpectrum (𝓞 F)} {y : 𝓞 F} :
    (Place.finite v).abs y ≤ exp (-R.modulusSize (.finite v)) ↔ y ∈ v.asIdeal ^ R.exponent v := by
  rw [← v.intValuation_le_pow_iff_mem, ← v.valuation_of_algebraMap (K := F),
    ← Place.abs_finite_le_exp_mul_valueGroupStep_iff, Int.cast_neg, neg_mul]
  rfl

/-- A number that is near `R` with bound `τ` at all places (`IsNear`: congruent to an element of `R`
at the primes, at most `exp τ` at infinity) is an element of `R` of house at most `exp τ`. -/
theorem exists_mem_logHouseBall_of_forall_isNear (near : ∀ v, R.IsNear τ z v) :
    ∃ y ∈ R.logHouseBall τ, (y : F) = z := by
  obtain ⟨integral, house_le⟩ := isIntegral_and_house_le_iff.2 fun v ↦ (near v).abs_le
  obtain ⟨c, rfl⟩ : ∃ c : 𝓞 F, c = z := ⟨⟨z, integral⟩, rfl⟩
  have mem : c ∈ R.toSubring := R.mem_of_forall c fun v ↦
    (near (.finite v)).imp fun y ↦ .imp_right fun close ↦ abs_le_iff_mem.1 close
  exact ⟨c, ⟨mem, house_le⟩, rfl⟩

variable (R) in
/-- Let `R ⊆ 𝓞 F` have the modulus `I`. There is an `m ≠ 0` with `m 𝓞 F ⊆ R` whose conjugates are at
most `exp φ`, where `φ = 8 (1 + log d) + (log |disc F| + log N(I)) / d`. -/
theorem exists_ne_zero_mul_mem :
    ∃ m ≠ (0 : 𝓞 F), house (m : F) ≤ exp R.minkowskiThreshold ∧ ∀ x, m * x ∈ R.toSubring := by
  -- Minkowski's theorem gives a number in the modulus that is at most `exp φ` at infinity.
  set φ := R.minkowskiThreshold
  obtain ⟨c, ne, small⟩ : ∃ c ≠ 0, ∀ v : Place F, v.abs c ≤ exp (v.arch * φ - R.modulusSize v) :=
    R.exists_ne_zero_abs_le (by fun_prop) (by simp) (placeAverage_arch_mul φ).ge
  obtain ⟨m, ⟨-, size_le⟩, rfl⟩ : ∃ m ∈ R.logHouseBall φ, m = c :=
    exists_mem_logHouseBall_of_forall_isNear fun v ↦ .of_abs_le (small v)
  -- Its multiples are congruent to `0 ∈ R` at each prime.
  have mem (v : HeightOneSpectrum (𝓞 F)) : m ∈ v.asIdeal ^ R.exponent v :=
    abs_le_iff_mem.1 (by simpa using small (.finite v))
  refine ⟨m, by simpa using ne, size_le, fun x ↦ R.mem_of_forall _ fun v ↦ ⟨0, zero_mem _, ?_⟩⟩
  exact sub_mem (Ideal.mul_mem_right x _ (mem v)) (zero_mem _)

/-! ### The two examples -/

variable (F)

/-- The ring of integers, with the unit ideal as modulus. -/
def top : OrderWithModulus F :=
  ⟨⊤, 0, hasFiniteSupport_zero, fun _ _ => trivial, fun _ ↦ ⟨0, trivial, by simp⟩⟩

theorem modulusSize_top : (top F).modulusSize = fun _ ↦ 0 := by
  ext (_ | _) <;> simp [modulusSize, top]

variable {F} in
theorem isNear_top {v : Place F} (le : v.abs z ≤ exp (v.arch * τ)) : (top F).IsNear τ z v :=
  .of_abs_le (by simpa [modulusSize_top])

theorem minkowskiThreshold_top : (top F).minkowskiThreshold = logDegreeRootDiscr F := by
  simp [minkowskiThreshold, modulusSize_top]

variable {F} in
/-- The exponent is nonzero at only finitely many primes, since it vanishes at those that do not
divide the different. -/
theorem hasFiniteSupport_criticalValueExponent (n : ℕ) :
    HasFiniteSupport (criticalValueExponent (F := F) n) :=
  (HeightOneSpectrum.hasFiniteSupport_differentExponent ℚ F).subset
    fun v ↦ by simp +contextual [criticalValueExponent]

open MvPolynomial in
variable {F} in
/-- Given an integer `β v` for each prime `v`, some critical value of order `n` (`IsCriticalValue`)
is congruent to `β v` modulo `v` at all primes with `criticalValueExponent ≠ 0`; for `n ≥ 2` these
are the ramified primes. -/
theorem exists_isCriticalValue_sub_mem (n : ℕ) (β : HeightOneSpectrum (𝓞 F) → 𝓞 F) :
    ∃ y, IsCriticalValue n y ∧ ∀ v, criticalValueExponent n v ≠ 0 → y - β v ∈ v.asIdeal := by
  -- Let `y` be `β ^ q` modulo `v ^ e`, for a high power `q` of the norm of `v`.
  let e := criticalValueExponent (F := F) n
  let q (v : HeightOneSpectrum (𝓞 F)) := Ideal.absNorm v.asIdeal ^ e v
  obtain ⟨y, near⟩ : ∃ y, ∀ v, y - β v ^ q v ∈ v.asIdeal ^ e v :=
    HeightOneSpectrum.exists_forall_sub_mem_pow (hasFiniteSupport_criticalValueExponent n) _
  refine ⟨y, isCriticalValue_of_locally_intCoeffsToOrder fun v ↦ ?_, fun v ne ↦ ?_⟩
  · -- The constant `β` and its variable agree modulo the prime `I` above `v`, so their `q`-th
    -- powers agree modulo a high power of `I`.
    let I := v.asIdeal.comap (MvPolynomial.eval id)
    have congruent : C (β v) ≡ X (β v) [SMOD I] := SModEq.sub_mem.2 (by simp [I])
    have powers : C (β v) ^ q v ≡ X (β v) ^ q v [SMOD I ^ (e v + 1)] :=
      congruent.pow_pow_add_one (by simp [I, Ideal.absNorm_mem]) _
    have constant : C (y - β v ^ q v) ∈ I ^ e v := C_mem_comap_pow (near v)
    have close : C y - X (β v) ^ q v ∈ I ^ e v := by
      simpa using add_mem constant (Ideal.pow_le_pow_right (by omega) (SModEq.sub_mem.1 powers))
    exact ⟨_, pow_mem X_mem_intCoeffsToOrder _, close⟩
  · simpa [q] using add_mem (Ideal.pow_le_self ne (near v)) (v.pow_absNorm_pow_sub_mem (β v) (e v))

/-- The ring of critical values of order `n`: the values `x = P(g)` of polynomials `P` over `ℤ` at
integral points `g` where their derivatives of orders `1` to `n - 1` vanish (`IsCriticalValue`). For
`n ≥ 2` a prime with exponent `δ > 0` in the different has the exponent `δ (n² - n - 1) + n - 1` in
the modulus, which so divides the `n ^ 2`-th power of the different. For `ℚ(√2)` and `n = 2` the
ring is `ℤ[4 √2]` and the modulus is `(4)`. -/
def criticalValues (n : ℕ) : OrderWithModulus F where
  toSubring := (intCoeffsToOrder F n).comap MvPolynomial.C
  exponent := criticalValueExponent n
  finite := hasFiniteSupport_criticalValueExponent n
  mem_of_forall _ := isCriticalValue_of_forall_sub_mem
  exists_sub_mem := exists_isCriticalValue_sub_mem n

/-- Replacing `𝓞 F` by the ring of critical values of order `n` costs at most
`n ^ 2 log |disc F| / d` in Minkowski's theorem: this bounds the mean size of the modulus, which
divides the `n ^ 2`-th power of the different. -/
theorem placeAverage_modulusSize_criticalValues_le (n : ℕ) :
    placeAverage (criticalValues F n).modulusSize ≤ n ^ 2 * log (rootDiscr F) := by
  -- Compare the exponents of the modulus and of the different, whose degree is the discriminant.
  rw [modulusSize, placeAverage_divisorSize, log_rootDiscr_eq_primeAverage,
    ← primeAverage_const_mul]
  exact primeAverage_mono (fun v ↦ mod_cast criticalValueExponent_le v)
    ((hasFiniteSupport_criticalValueExponent n).subset (by simp [criticalValues]))

end OrderWithModulus

end WittVanishing
