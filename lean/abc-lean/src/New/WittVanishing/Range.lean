import New.WittVanishing.Atlas.OrderWithModulus
import New.WittVanishing.Interpolant.Subrings
import New.WittVanishing.OneDenominator.Main

/-!
# How large the height bound must be

This file defines the range of parameters in which the Witt vanishing theorem (step 8,
`WittVanishing.Main`) holds, `InVanishingRange R a s n Y Λ H`: explicit lower bounds for the height
bound `H`, which fix how later results depend on the degree `d` and discriminant `D` of the number
field `F`. For the atlas, `Y` bounds degrees, `a` the width (`Atlas.width`, a count of variables)
and `Λ ≥ 0` the log house of the coefficients; `n > 0` is the length of Witt vectors and `s < a`
that of the chain. Put `ℓ = 1 + log d`; `log (rootDiscr F) = log |D| / d` and
`degreeDiscrError F κ = ℓ ^ κ + log |D| / d`.

The definition can be read from its docstring alone, but the file is not only bookkeeping: the proof
passes here from `Gluing` to `OneDenominator`.

Main result (`InVanishingRange.exists_hasVanishing`): in the range the theorem for one denominator
holds (`hasVanishing_of_smallInterpolants`, the hard part), in the degree that gluing needs.
For `R = 𝓞 F` and `Y ≥ a, 256 n` it is enough that `H` exceed powers of `Y` times `ℓ ^ (2 ^ 21 n)`
and times `Λ + 8 ℓ + log |D| / d` (`inVanishingRange_top`). One bound
(`inVanishingRange_of_pow_mul_le`): for `Y = y ^ b` with `y ≥ 2`, `b ≥ a, n + 8` and
`κ ≥ b ^ 18`, it is enough that `H ≥ y ^ κ (Λ + ℓ ^ κ + log |D| / d)`. Only abc uses a smaller
order. The numerals are crude.

The arithmetic input is that `R` has *small interpolants* (`SmallInterpolants`): for a fixed `m ≠ 0`
and point `g`, each `m x`, `x ∈ R`, is `P(g)` for a polynomial `P` over `ℤ` hardly larger than `x`
whose derivatives of orders `1` to `n - 1` vanish at `g`; for `R = ℤ` take `P = x`. Such `P` carry
height bounds for digit filtrations from `ℤ` to `R`. Sizes are measured by scales `L ≪ W ≪ J` for
logarithms, degrees and log houses (`HeightScales`), and `SmallInterpolantsAbove n E R` says that
`R` has small interpolants whenever `W J ≥ 8 ℓ + log |D| / d` and `J ≥ 2 (n² + 1) E`. The
*threshold* `E` allows a factor `m` of log house `(n² + 1) E`; for `R = 𝓞 F` it is the Minkowski
threshold.
-/

open NumberField Module Real

namespace WittVanishing

open OrderWithModulus

variable (F : Type) [Field F] [NumberField F]

/-! ### The arithmetic input -/

/-- The ring of critical values of order `n` has small interpolants for all scales `L`, `W`, `J`
(`HeightScales`) with `W J ≥ 8 ℓ + log |D| / d` and `J ≥ 2 (n² + 1)`
(`SmallInterpolantsAbove` with the
threshold `1`). -/
theorem smallInterpolantsAbove_criticalValues (n : ℕ) :
    SmallInterpolantsAbove n 1 (criticalValues F n).toSubring :=
  smallInterpolantsAbove_of_isCriticalValue one_ne_zero
    (by simpa [house] using by positivity) (by simp [criticalValues, IsCriticalValue])

/-- The arithmetic input of the Witt vanishing theorem: subrings of `𝓞 F` with small interpolants,
that is, whose elements agree, up to a fixed factor, to order `n` at a point with polynomials over
`ℤ` of about their size, once the scale `J` exceeds a threshold (`SmallInterpolantsAbove`; examples
at `SmallInterpolants`). It holds for every `F`; as a hypothesis the class lets `F = ℚ`, where an
integer is its own polynomial, avoid the general proof. -/
class HasSmallInterpolants : Prop where
  /-- The whole ring `𝓞 F` has small interpolants above the Minkowski-type constant, which
  involves the discriminant. -/
  top (n) : SmallInterpolantsAbove n (logDegreeRootDiscr F) (⊤ : Subring (𝓞 F))
  /-- Some subring that is given by congruences (`OrderWithModulus`) has them above the threshold
  `1`, and its modulus has mean size at most `n ^ 2 log |D| / d`. So no large factor multiplies
  the discriminant in `InVanishingRange`; `Vojta.Abc.SlopeOne` reads this field. -/
  exists_order (n : ℕ) : ∃ R : OrderWithModulus F,
    placeAverage R.modulusSize ≤ n ^ 2 * log (rootDiscr F) ∧ SmallInterpolantsAbove n 1 R.toSubring

/-- Every number field has subrings of `𝓞 F` whose elements are, up to a fixed factor, values of
small polynomials over `ℤ` with vanishing derivatives (bounds in `SmallInterpolants`). The ring of
all such values (`criticalValues`) is given by congruences, and it contains `m 𝓞 F` for some
`m ≠ 0` of bounded house. -/
instance (priority := low) : HasSmallInterpolants F where
  exists_order n :=
    ⟨_, placeAverage_modulusSize_criticalValues_le F n, smallInterpolantsAbove_criticalValues F n⟩
  top n := by
    -- A small `m ≠ 0` makes all elements of `m 𝓞 F` critical values.
    obtain ⟨m, ne, size_le, flat⟩ := (criticalValues F n).exists_ne_zero_mul_mem
    replace size_le : house (m : F) ≤ exp ((n ^ 2 + 1) * logDegreeRootDiscr F) := by
      grw [size_le, minkowskiThreshold, placeAverage_modulusSize_criticalValues_le,
        log_rootDiscr_le_logDegreeRootDiscr, add_one_mul, add_comm]
    exact smallInterpolantsAbove_of_isCriticalValue ne size_le fun x _ ↦ flat x

/-- For `F = ℚ` the ring `ℤ` serves in both fields: an integer is the value of a constant
polynomial, and the modulus is trivial. This short proof has priority over the general instance. -/
instance : HasSmallInterpolants ℚ where
  top _ := smallInterpolantsAbove_rat
  exists_order _ := ⟨top ℚ, by simp [modulusSize_top], smallInterpolantsAbove_rat⟩

/-! ### The lower bounds for `H` -/

variable {F} {a s n Y : ℕ} {Λ H : ℝ}

/-- The range of parameters in which the Witt vanishing theorem holds over the order `R`: the height
bound `H` is large against the bound `Y` for degrees, the bound `Λ` for the log house of the
constants, and the degree and discriminant of `F`. Here `a` bounds the width of the atlas, `s` is
the length of the vanishing chains and `n` that of the Witt vectors. Put `N = (s + 3) ^ 2 a n` and
`ℓ = 1 + log [F : ℚ]`. For `R = 𝓞 F` see `inVanishingRange_top`. -/
structure InVanishingRange (R : OrderWithModulus F) (a s n Y : ℕ) (Λ H : ℝ) : Prop where
  /-- The Witt vectors have positive length (depth) `n`. -/
  depth_pos : 0 < n
  /-- The bound `Y` is large against the depth. -/
  mul_depth_le : 256 * n ≤ Y
  /-- The bound `a` for the width exceeds the length of the chains and is at most `Y`. -/
  width_mem : a ∈ Set.Ioc s Y
  /-- The bound `Λ` for a log house is not negative. -/
  coeffSize_nonneg : 0 ≤ Λ
  /-- `H ≥ Y ^ (2 ^ 35 N) ℓ ^ (2 ^ 21 n)`, so that the scales of the proof exist. -/
  degree_le : Y ^ (2 ^ 35 * ((s + 3) ^ 2 * a * n)) * (1 + log (finrank ℚ F)) ^ (2 ^ 21 * n) ≤ H
  /-- `R` has small interpolants above a threshold `E ≥ 1` with `H ≥ Y ^ (2 ^ 13 N) (Λ + E)`, so
  that the constants and the factor `m` of the interpolants are small against `H`. The condition
  reads only the numbers `L`, `W`, `U`, `J` of `HeightScales`, not its cone of filtrations. -/
  exists_threshold : ∃ E, 1 ≤ E ∧ SmallInterpolantsAbove n E R.toSubring ∧
    Y ^ (2 ^ 13 * ((s + 3) ^ 2 * a * n)) * (Λ + E) ≤ H
  /-- Half of the surplus `H / Y ^ 2` that the theorem asks of the multipliers pays for the mean log
  radius from which adelic boxes meet the modulus of `R`. -/
  minkowskiThreshold_le : R.minkowskiThreshold ≤ H / Y ^ 2 / 2

namespace InVanishingRange

variable {R : OrderWithModulus F} (range : InVanishingRange R a s n Y Λ H)
include range

theorem size_pos : 0 < Y := by linarith [range.mul_depth_le, range.depth_pos]

/-- The height bound `H` exceeds the log house `Λ` of the constants by at least `1`. In
particular `H ≥ 1`. -/
theorem add_one_le : Λ + 1 ≤ H := by
  obtain ⟨E, hE, -, small⟩ := range.exists_threshold
  have nonneg := range.coeffSize_nonneg
  grw [hE, ← small]
  exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (mod_cast range.size_pos))

/-- The real numbers `Y` and `H`, bundled with the lower bounds `256` and `1` (`Magnitudes`). As
`n ≤ Y`, an inequality such as `3 n Y ^ 2 H ≤ Y ^ 4 H` follows by comparing exponents and
coefficients (`Magnitudes.le_monomial`). This bookkeeping serves here and in `Gluing`. -/
def magnitudes : Magnitudes ![256, 1] where
  var := ![Y, H]
  le_var
    | 0 => show (256 : ℝ) ≤ Y from mod_cast by linarith [range.mul_depth_le, range.depth_pos]
    | 1 => show (1 : ℝ) ≤ H by linarith [range.add_one_le, range.coeffSize_nonneg]

/-- The bound `Y` is the first magnitude. -/
instance : range.magnitudes.IsMonomial Y 1 (Pi.single 0 1) := range.magnitudes.isMonomial_var 0

/-- The depth `n` is at most `Y`. -/
instance : range.magnitudes.IsBoundedBy n |1| (Pi.single 0 1) :=
  have le : n ≤ Y := by linarith [range.mul_depth_le]
  range.magnitudes.boundedBy_of_nonneg_of_le (x := Y) (mod_cast le)

/-- The height bound `H` is the second magnitude. -/
instance : range.magnitudes.IsMonomial H 1 (Pi.single 1 1) := range.magnitudes.isMonomial_var 1

theorem height_pos : 0 < H := range.magnitudes.pos_of_isMonomial

/-- Half of the surplus `H / Y ^ 2` is at least `8 ℓ + log |D| / d`, a part of the Minkowski
threshold of `R`. -/
theorem logDegreeRootDiscr_le : logDegreeRootDiscr F ≤ H / Y ^ 2 / 2 :=
  R.logDegreeRootDiscr_le_minkowskiThreshold.trans range.minkowskiThreshold_le

/-- **The scales of the proof exist**, with the filtration cone of steps 4 to 6, which is part of
`HeightScales` (from `AdelicModel.nonempty`, in `DigitHeight.exists_heightScales`). Let the height
bound `H` satisfy the lower bounds of
`InVanishingRange`, where `Y` bounds degrees, `Λ` the log house of constants, `a` the number of
variables, and `s`, `n` are the lengths of chains and Witt vectors.
Put `Q = Y ^ (2 ^ 12 N)`, `N = (s + 3) ^ 2 a n`, and let `J ≥ H / Q`. Then
`Q Λ ≤ J`, and there are orders of magnitude `L ≪ W ≪ J` (`HeightScales`) with this `J` and with
`W ≥ Q`. At these scales the elements of `R` are, up to a fixed factor, values of integer
polynomials of about their size (`SmallInterpolants`), as `hasVanishing_of_smallInterpolants`
requires. -/
theorem exists_heightScales {Q : ℕ} (hQ : Q = Y ^ (2 ^ 12 * ((s + 3) ^ 2 * a * n))) {J : ℝ}
    (H_le : H ≤ Q * J) : Q * Λ ≤ J ∧ ∃ S : DigitHeight.HeightScales F n,
      S.J = J ∧ Q ≤ S.W ∧ Nonempty (S.SmallInterpolants R.toSubring) := by
  -- A bound `Q x ≤ H` gives `x ≤ J`. So the lower bounds for `H` give the lower bounds for `J` that
  -- `DigitHeight.exists_heightScales` and `SmallInterpolantsAbove` ask.
  have Y_pos := range.size_pos
  have hn := range.depth_pos
  have le_J {x : ℝ} (le : Q * x ≤ H) : x ≤ J :=
    le_of_mul_le_mul_left (le.trans H_le) (by simp [hQ, Y_pos])
  -- Write `N = A n` and `Q = z ^ n`. The number `z` will be a lower bound for the scale `L`;
  -- it is large against `n`, as `Y ≥ 256 n`.
  have A_pos : 0 < (s + 3) ^ 2 * a := by positivity [range.width_mem.1.pos]
  set A := (s + 3) ^ 2 * a
  let z := Y ^ (2 ^ 12 * A)
  have Q_eq : Q = z ^ n := by rw [hQ, ← pow_mul, mul_assoc _ A]
  have le_z := calc 2 ^ 21 * n ^ 2
    _ ≤ Y ^ 5 := mod_cast (range.magnitudes.le_monomial : (2 ^ 21 * n ^ 2 : ℝ) ≤ Y ^ 5)
    _ ≤ z := Nat.pow_le_pow_right Y_pos (by omega)
  -- The degree of `F`: the number `Q z ^ (2 ^ 21 n)` is a power of `Y` below `Y ^ (2 ^ 35 N)`.
  set ℓ := 1 + log (finrank ℚ F)
  have pow_le_J : (z * ℓ) ^ (2 ^ 21 * n) ≤ J := le_J <|
    calc Q * (z * ℓ) ^ (2 ^ 21 * n)
      _ = Y ^ (2 ^ 12 * (1 + 2 ^ 21) * (A * n)) * ℓ ^ (2 ^ 21 * n) := by
          simp only [hQ, z, Nat.cast_pow]
          ring_nf
      _ ≤ Y ^ (2 ^ 35 * (A * n)) * ℓ ^ (2 ^ 21 * n) := by
          gcongr _ ^ (?_ * _) * _
          exacts [mod_cast Y_pos, by norm_num]
      _ ≤ H := range.degree_le
  obtain ⟨S, z_le, rfl⟩ : ∃ S : DigitHeight.HeightScales F n, z ≤ S.L ∧ S.J = J :=
    DigitHeight.exists_heightScales hn (by nlinarith only [le_z, hn]) pow_le_J
  have Q_le := calc Q
    _ ≤ S.L ^ n := Q_eq ▸ Nat.pow_le_pow_left z_le n
    _ ≤ S.W := mod_cast S.pow_le_W (y := S.L) S.scales.le_monomial
  -- The threshold `E` has `Y ^ (2 ^ 13 N) (Λ + E) ≤ H`, and `interpolants` asks `2 (n² + 1) E ≤ J`.
  -- Here `Y ^ (2 ^ 13 N) = Q ^ 2`, and `2 (n² + 1) ≤ z ≤ Q`.
  obtain ⟨E, hE, interpolants, add_le⟩ := range.exists_threshold
  have hΛ := range.coeffSize_nonneg
  have add_le_J : Q * (Λ + E) ≤ S.J := le_J <|
    calc Q * (Q * (Λ + E))
      _ = Y ^ (2 ^ 13 * (A * n)) * (Λ + E) := by
          simp only [hQ, Nat.cast_pow]
          ring
      _ ≤ H := add_le
  have le_Q := calc 2 * (n ^ 2 + 1)
    _ ≤ z := by nlinarith only [le_z, hn]
    _ ≤ Q := Q_eq ▸ Nat.le_self_pow hn.ne' z
  have E_le := calc 2 * (n ^ 2 + 1) * E
    _ ≤ Q * E := mul_le_mul_of_nonneg_right (mod_cast le_Q) (by positivity)
    _ ≤ S.J := by linarith [(by positivity : 0 ≤ Q * Λ)]
  have Λ_le : Q * Λ ≤ S.J := by linarith [(by positivity : 0 ≤ Q * E)]
  -- The discriminant is below `H`.
  have discr_le := calc logDegreeRootDiscr F
    _ ≤ H / Y ^ 2 / 2 := range.logDegreeRootDiscr_le
    _ ≤ H := range.magnitudes.le_monomial
    _ ≤ Q * S.J := H_le
    _ ≤ S.W * S.J := mul_le_mul_of_nonneg_right (mod_cast Q_le) S.J_pos.le
  exact ⟨Λ_le, S, rfl, Q_le, interpolants S discr_le E_le⟩

/-- **In the vanishing range the theorem for one denominator holds.** Let `M ≠ 0` in `R` have log
house at most `Y ^ 12 H - 1`. Then there is a natural number `t` with `log t` about `H / Y ^ 8` (see
`Gluing.mul_log_le_surplus`) such that each system of equations in at most `a` variables, of the
degree `Y ^ 20` of `Gluing.gluedSystem`, that is solved with the denominator `M` by integers bounded
by powers of `t`, with constants of log house at most `Λ`, has vanishing chains at arbitrarily large
primes (`HasVanishing`). The whole proof below the gluing of charts enters here. -/
theorem exists_hasVanishing {M : 𝓞 F} (M_mem : M ∈ R.logHouseBall (Y ^ 12 * H - 1))
    (ne_zero : M ≠ 0) : ∃ t : ℕ, log t ∈ Set.Icc (H / Y ^ 8) (2 * (H / Y ^ 8)) ∧
      HasVanishing R.toSubring a s n (Y ^ 20) Λ M t := by
  -- Apply `hasVanishing_of_smallInterpolants` in degree `k = Y ^ 20` with `e = k ^ (160 N)`,
  -- `N = (s + 3)² a n`, at scales whose unit `J` is given by `e J = H / Y ^ 8`.
  have Y_pos := range.size_pos
  have hn := range.depth_pos
  obtain ⟨lt_a, a_le⟩ := range.width_mem
  let N := (s + 3) ^ 2 * a * n
  let k := Y ^ 20
  let e := k ^ (160 * N)
  have le_k : 2 ^ 13 * (s + 3) * a * n ≤ k := by
    grw [lt_a, a_le]
    exact_mod_cast (range.magnitudes.le_monomial : (2 ^ 13 * (Y + 3) * Y * n : ℝ) ≤ Y ^ 20)
  have H_pos := range.height_pos
  obtain ⟨J, J_nonneg, unit_eq⟩ : ∃ J ≥ 0, H / Y ^ 8 = e * J :=
    ⟨_, by positivity, (mul_div_cancel₀ _ (by positivity)).symm⟩
  have size_eq : Y ^ 12 * H = k * (e * J) := by simp [k, ← unit_eq, field]
  -- The number `k³ e` is at most `Q = Y ^ (2 ^ 12 N)`, so `H ≤ Q J`.
  let Q := Y ^ (2 ^ 12 * N)
  have N_pos : 0 < N := by positivity [lt_a.pos]
  have le_Q := calc k ^ 3 * e
    _ = Y ^ (60 + 3200 * N) := by ring
    _ ≤ Q := Nat.pow_le_pow_right Y_pos (by omega)
  have H_le := calc H
    _ ≤ Y ^ 12 * H := range.magnitudes.le_monomial
    _ = (k * e : ℕ) * J := by rw [size_eq, Nat.cast_mul, mul_assoc]
    _ ≤ Q * J := by grw [Nat.le_self_pow three_ne_zero k, le_Q]
  obtain ⟨mul_le, S, rfl, le_W, ⟨interpolants⟩⟩ := range.exists_heightScales rfl H_le
  -- At these scales the constants and the denominator `M` are small enough.
  have Λ_le : Λ ≤ S.J / (k ^ 3 * e : ℕ) := by
    grw [le_div_iff₀' (by positivity), le_Q, mul_le]
    exact range.coeffSize_nonneg
  have M_small : M ∈ R.logHouseBall (k * (e * S.J) - 1) := size_eq ▸ M_mem
  rw [unit_eq]
  exact hasVanishing_of_smallInterpolants interpolants le_k le_rfl (le_Q.trans le_W) Λ_le M_small
    ne_zero

end InVanishingRange

/-- The constant `φ` in Minkowski's theorem is at most `8 ≤ y ^ 3` times the error term
`(1 + log d) ^ κ + log |D| / d`. So `y ^ c (Λ + φ)` is at most `y ^ κ` times the sum of `Λ` and the
error term, if `c + 3 ≤ κ`. -/
theorem pow_mul_add_logDegreeRootDiscr_le (hΛ : 0 ≤ Λ) {y c κ : ℕ} (hy : 2 ≤ y) (hc : c + 3 ≤ κ) :
    y ^ c * (Λ + logDegreeRootDiscr F) ≤ y ^ κ * (Λ + degreeDiscrError F κ) :=
  have one_le := one_le_degreeDiscrError F κ
  calc _ ≤ y ^ c * (2 ^ 3 * (Λ + degreeDiscrError F κ)) := by
        gcongr
        linarith [logDegreeRootDiscr_le_mul_degreeDiscrError F (show 0 < κ by omega)]
    _ ≤ y ^ (c + 3) * (Λ + degreeDiscrError F κ) := by
        grw [pow_add, mul_assoc, show (2 : ℝ) ≤ y from mod_cast hy]
    _ ≤ _ := by
        gcongr
        exact mod_cast by omega

variable [HasSmallInterpolants F]

/-- **The range over the ring of integers.** Two lower bounds on the height bound `H` suffice.
Let `Y ≥ 256 n`, `n > 0`, `s < a ≤ Y`, `Λ ≥ 0`, `N = (s + 3) ^ 2 a n` and `ℓ = 1 + log d`. The
bounds are `H ≥ Y ^ (2 ^ 35 N) ℓ ^ (2 ^ 21 n)` and `H ≥ Y ^ (2 ^ 13 N) (Λ + φ)`, where
`φ = 8 ℓ + log |D| / d` is both the Minkowski threshold and the threshold for interpolants. -/
theorem inVanishingRange_top (hn : 0 < n) (hY : 256 * n ≤ Y) (ha : a ∈ Set.Ioc s Y)
    (hΛ : 0 ≤ Λ) (large : Y ^ (2 ^ 35 * ((s + 3) ^ 2 * a * n)) *
      (1 + log (finrank ℚ F)) ^ (2 ^ 21 * n) ≤ H)
    (small : Y ^ (2 ^ 13 * ((s + 3) ^ 2 * a * n)) * (Λ + logDegreeRootDiscr F) ≤ H) :
    InVanishingRange (.top F) a s n Y Λ H where
  depth_pos := hn
  mul_depth_le := hY
  width_mem := ha
  coeffSize_nonneg := hΛ
  degree_le := large
  exists_threshold := ⟨_, one_le_logDegreeRootDiscr F, HasSmallInterpolants.top n, small⟩
  minkowskiThreshold_le := by
    -- The power of `Y` in `small` is at least `Y ^ 3 ≥ 2 Y ^ 2`.
    have two_le : (2 : ℝ) ≤ Y := mod_cast by omega
    have pos : 0 < (s + 3) ^ 2 * a * n := by positivity [ha.1.pos]
    have le : (Y : ℝ) ^ 2 * 2 ≤ Y ^ (2 ^ 13 * ((s + 3) ^ 2 * a * n)) := by
      grw [two_le, ← pow_succ]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have one_le := one_le_logDegreeRootDiscr F
    grw [minkowskiThreshold_top, div_div, le_div_iff₀' (by positivity), le, ← small, ← hΛ, zero_add]

/-- **One lower bound for `H` suffices.** Let `0 < n`, `0 ≤ Λ`, `n + 8 ≤ b`, `s < b`, `2 ≤ y`
and `b ^ 18 ≤ κ`. If `H` is at least `y ^ κ (Λ + (1 + log d) ^ κ + log |D| / d)`, it is in the
range of the Witt vanishing theorem over `𝓞 F` (`InVanishingRange`) for atlases of width at most `b`
and polynomials of degree `y ^ b`. -/
theorem inVanishingRange_of_pow_mul_le (hn : 0 < n) (hΛ : 0 ≤ Λ) {b y κ : ℕ} (hb : n + 8 ≤ b)
    (hs : s < b) (hy : 2 ≤ y) (hκ : b ^ 18 ≤ κ)
    (large : y ^ κ * (Λ + degreeDiscrError F κ) ≤ H) :
    InVanishingRange (.top F) b s n (y ^ b) Λ H := by
  -- Check the bounds of `inVanishingRange_top`, where powers of `y ^ b` are powers of `y`.
  -- The exponents are at most `2 ^ 38 b ^ 5`, which is at most `b ^ 18` as `9 ≤ b`.
  have le_κ := calc 2 ^ 38 * b ^ 5
    _ ≤ 9 ^ 13 * b ^ 5 := by omega
    _ ≤ b ^ 13 * b ^ 5 := by
        gcongr
        omega
    _ ≤ κ := by rwa [← pow_add]
  have b_le : b ≤ b ^ 5 := Nat.le_self_pow (by omega) b
  let N := (s + 3) ^ 2 * b * n
  have N_le := calc b * N
    _ ≤ b * ((2 * b) ^ 2 * b * b) := by
        unfold N
        gcongr <;> omega
    _ = 4 * b ^ 5 := by ring
  have exponent_le : b * (2 ^ 35 * N) + 3 ≤ κ := by lia
  -- The bound in the degree of `F`.
  let ℓ := 1 + log (finrank ℚ F)
  have ℓ_le : ℓ ^ (2 ^ 21 * n) ≤ Λ + degreeDiscrError F κ := by
    grw [one_add_log_pow_le_degreeDiscrError, ← hΛ, zero_add]
    exact degreeDiscrError_mono F (show 2 ^ 21 * n ≤ κ by omega)
  have degree_le := calc y ^ (b * (2 ^ 35 * N)) * ℓ ^ (2 ^ 21 * n)
    _ ≤ y ^ κ * (Λ + degreeDiscrError F κ) := by
        gcongr
        · exact mod_cast by omega
        · omega
    _ ≤ H := large
  -- The bound in Minkowski's constant, which costs the three further factors `y`.
  have threshold_le := calc y ^ (b * (2 ^ 13 * N)) * (Λ + logDegreeRootDiscr F)
    _ ≤ y ^ κ * (Λ + degreeDiscrError F κ) := pow_mul_add_logDegreeRootDiscr_le hΛ hy (by lia)
    _ ≤ H := large
  -- The side conditions: `y ^ b` is at least `256 n` and `b`.
  have le_size := calc 256 * n
    _ ≤ 2 ^ 8 * 2 ^ n := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ ≤ y ^ b := by grw [← pow_add, add_comm, hb, hy]
  rw [pow_mul, ← Nat.cast_pow] at degree_le threshold_le
  exact inVanishingRange_top hn le_size ⟨hs, (Nat.lt_pow_self hy).le⟩ hΛ degree_le threshold_le

end WittVanishing
