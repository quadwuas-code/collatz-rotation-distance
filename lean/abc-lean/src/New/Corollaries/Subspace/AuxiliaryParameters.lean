import New.Vojta.TangentVectors.Jet.Elimination

/-!
# The effective theorems of Roth and Schmidt: overview and parameters

This folder deduces from the Witt vanishing theorem the theorems of Roth
and Ridout (`RothRidout`) and Schmidt's subspace theorem (`Subspace.Main`, the main file), with
explicit thresholds. All rest on the *key inequality*: in a convex body whose linear forms have
algebraic coefficients of bounded degree and far smaller height, the shortest vector of a basis
has small height if its gap to the others, in log length, exceeds the log volume plus the sum
of the log lengths by a fixed share of the heights. For Roth let
`|α - x / y| < y ^ (-2 - ε)`. In the body `|X₁ + α X₂| ≤ 1`, `|X₂| ≤ y ^ (2 + ε)` the vector
`(-x, y)` has length at most `y ^ (-1 - ε)` and `(1, 0)` has length `1`; so `x / y` has height small
against `log y`, absurd in lowest terms. Read this file, `AuxiliaryPolynomial`, `IntegralSlopes`,
`BoxInequality` (the key inequality), and then `RothRidout`, or `HyperplaneOfGap` and `Main`.

The proof follows Schmidt's, with these replacements.
* Many solutions of fast growing heights: the Witt coordinates of one solution, for a large prime
  `p`, which is why the result is effective. Coordinate `j ≤ m` has log size `p ^ j h` and the
  polynomial has degree of the order `p ^ (m - j)` in it. So degree times height is the same for
  all `j`, and `p` is the ratio of consecutive heights.
* The index theorem: `AuxiliaryPolynomial`. The polynomial `Q` is over `𝔽̄_p`, so it has no height.
* The product formula, which kills the low coefficients of `Q`: the Witt vanishing theorem.
* Roth's lemma: high order of `Q` along a line leaves its slopes without poles (`IntegralSlopes`),
  while by a second use of the Witt vanishing theorem a large height is a pole.

From the theorems, go down instead: `RothRidout`, or `LinearForms`, `Main`, `HyperplaneOfGap`; then
the last theorem of `BoxInequality` and `exists_forall_slope_le_one` there, which holds the
argument.

This file fixes the parameters of `Q` (`AuxiliaryParameters`) and proves Schmidt's comparison of
exponents (`AuxiliaryParameters.add_lightCutoff_le`, used in `BoxInequality`).

## Glossary

The parameters `par : AuxiliaryParameters N q X`, for `N` variables, at most `q` frames and the
relative margin `1 / X` of the degrees.
* `m = lastCoord`: the *depth* `m + 1` is the number of Witt coordinates used. It exceeds
  `5 X² log (2 (q + 1) N)`.
* `B = degreeUnit = 64 (X + 1) (q + 1) (N + 1) (m + 1)`: the *degree unit*, the greatest degree in
  each form, in units of `p ^ m`. All degrees lie between `(1 - 2 δ) B` and `B`, where
  `δ = 1 / (X + 1)` (`IsBalanced`). The bounds below are powers of `B`.
* `clearingExponent = (B + m) B`: the exponent of the integers that clear denominators.
* `chartSize`, `chartDegree` (its square): the bounds in the Witt vanishing theorem for the charts
  and for the degree of the functions.

The parameters are chosen inside the proof of the key inequality. Its statement sees only `N`, `q`,
`X` and the number `heightThreshold`, which bounds the ratio of the height to the errors from below.

The real numbers of the key inequality are the log volume `V` of the box, the log lengths `t a` of a
basis `Y`, of sum `L`, the gap `γ`, the error `Λ`, which bounds the logarithms of all constants, and
the scale `J`, which bounds the `|t a|` and `V / 2`, while `8 J` bounds the heights. Three files use
`V` otherwise and say so: it bounds the
log volume in `HyperplaneOfGap`, is the total proximity in `Main` and a matrix in `IntegralSlopes`.

The words of the other files.
* Witt vanishing theorem (`WittVanishing.Atlas.exists_vanishingChain`): it imitates, for
  polynomials in Witt coordinates, that a number `G` is `0` if `|λ G|_v ≤ 1` at each place `v`, for
  some `λ` depending on `v` with `∏ |λ|_v > 1`. It is recalled in `BoxInequality`.
* Chart (of that theorem): polynomials that are integral at the point, with a multiplier `λ`. A
  round is one use of the theorem for one family of charts.
* Jet polynomial (`JetRing`): a polynomial in the first `m + 1` Witt coordinates of Witt vectors
  `Z a`. Coordinate `j` of `Z a` is counted in three ways.
  - As `p ^ j`: the *degree* of this folder (`multidegree`), the weight of `Lib.WittJet` and
    `WittVanishing`, and the level of `SiegelLemma` as it is used in `AuxiliaryPolynomial`.
  - As `p ^ j / p ^ m`: the degree "in units of `p ^ m`" here, the degree of `WittVanishing`.
  - As `p ^ j t a`, for real numbers `t a` given to the `Z a`: the *weight* of this folder.
* Frame: a basis of linear forms, the rows of a square matrix `M`. The library's
  `frameExpansion x Y Q` is `Q(x + Y Z)`, along the columns of `Y`; so `Q` as a polynomial in the
  forms of `M` is `frameExpansion 0 M⁻¹ Q`.
* Light term: a term of `Q(Y Z)` of weight at most the *light cutoff* (`lightCutoff`), where `Z a`
  weighs `t a`.
* Box (`AdelicBox`): at each place `w` a frame, of index `chart w`, and bounds for its forms, the
  sides. In a *box with approximate roots* (`ApproximateRootBox`) the forms are the rows of
  `A + α E`, for a root `α` of an irreducible `g` known through approximations `β`; they are tested
  through `A + β E` and `g(β) E` (`ApproximateRootBox.forms`).
* Length: a vector has logarithmic length at most `t` if it lies in the box dilated by `exp t` at
  the infinite places; `IsShort` says this of the columns of a matrix.
* Slopes of a vector: its entries divided by one of them.
* `FormSystem`: the data of the subspace theorem, a basis of forms at each of finitely many places;
  the *proximity* of `x` to one of them is `log⁺ (‖x‖_w / |L x|_w)` (`FormSystem.proximity`).
-/

open WittJet

namespace Subspace

/-- The bound `a = 5 (f + 1) N ^ 2` for the number of variables (`Atlas.width`) that a box with `f`
frames of `N` forms needs in the Witt vanishing theorem. -/
abbrev widthBound (N f : ℕ) : ℕ := 5 * (f + 1) * N ^ 2

/-- The number `2 ^ (2 ^ 48 a X⁴ z³)`, where `a = widthBound N f` and `z` is the binary length of
the larger of `(q + 1) N` and `X`. It makes the theorems of Roth, Ridout and Schmidt effective: the
key inequality holds once its scale `J` is at least this multiple of the size `Λ` of the data, for a
box with `f` frames of `N`
forms (see the glossary) and an auxiliary polynomial with `q` frames and the margin `1 / X`. The
exponent is crude; it comes from the parameters in `exists_chartSize_pow_le`. -/
def heightThreshold (N q X f : ℕ) : ℕ :=
  2 ^ (2 ^ 48 * widthBound N f * X ^ 4 * (max ((q + 1) * N) X).size ^ 3)

@[gcongr]
theorem heightThreshold_mono {N M q r X f : ℕ} (le : N ≤ M) (hq : q ≤ r) :
    heightThreshold N q X f ≤ heightThreshold M r X f := by
  unfold heightThreshold widthBound
  grw [Nat.size_le_size (max_le_max_right X (by grw [le, hq])), le]

/-- The choice of a large depth for the auxiliary polynomial, given `N` variables, at most `q`
frames (bases of linear forms) and an integer `X ≥ 8`. The degree of a term of the polynomial in a
coordinate or a form lies within the relative margin `1 / X` of its mean. All other parameters are
defined from these numbers. An explicit depth is given in `exists_chartSize_pow_le`. -/
structure AuxiliaryParameters (N q X : ℕ) where
  /-- The index `m` of the last Witt coordinate; the depth `m + 1` is the number of them. -/
  lastCoord : ℕ
  eight_le : 8 ≤ X
  /-- The depth is large. A deviation of `1 / X` from the mean degree, up or down, has probability
  at most `exp (-(m + 1) / (5 X²))`, and `2 (q + 1) N` such deviations are to be excluded. -/
  lt_exp : 2 * ((q + 1) * N) < Real.exp ((lastCoord + 1) / (5 * X ^ 2))

namespace AuxiliaryParameters

variable {N q X : ℕ} (par : AuxiliaryParameters N q X)

/-! ### The parameters -/

/-- The *degree unit* `B = 64 (X + 1) (q + 1) (N + 1) (m + 1)`, far above each product of the data.
Each term of the auxiliary polynomial has degree at most `B p ^ m` in each linear form, and the
other bounds of the proof are powers of `B`. -/
def degreeUnit : ℕ := 64 * ((X + 1) * (q + 1) * (N + 1) * (par.lastCoord + 1))

/-- The exponent `(B + m) B` of the common denominator in `BoxInequality`. A term has degree at most
`B` in a form, and in `m + 1` Witt coordinates a division by a `B`-th power costs the exponent
`B + m`. -/
def clearingExponent : ℕ := (par.degreeUnit + par.lastCoord) * par.degreeUnit

/-- The number `B ^ (m + 4)`, with `B = degreeUnit` and `m + 1` the number of Witt coordinates. It
bounds the input of the Witt vanishing theorem (`WittVanishing.Atlas.exists_vanishingChain`): the
polynomials of the charts have degree at most `chartSize` and `l¹`-norm at most `2 ^ chartSize`, in
the variables and in integers of log house at most `Λ`. The exponent makes the square exceed the
degree that elimination gives (`eliminationDegree_add_mul_le`). -/
def chartSize : ℕ := par.degreeUnit ^ (par.lastCoord + 4)

/-- The number `chartSize ^ 2 = B ^ (2 m + 8)`. For charts of degree at most `chartSize`, the
conclusion of the Witt vanishing theorem (`VanishingChain`) is about the polynomials in Witt
coordinates of degree at most this number, in units of `p ^ m`. -/
abbrev chartDegree : ℕ := par.chartSize ^ 2

/-! ### Inequalities between the parameters

These are bookkeeping, on one principle. Multiplied out, `B / 64` is the sum of all products of
distinct ones among `X`, `q`, `N` and `m`, so each of these is far below `B`; the tactic call
`lia [degreeUnit]` makes this comparison. Hence each degree in the proofs is at most
`B ^ 3 ≤ chartSize`; only the elimination needs `chartDegree`. -/

theorem degreeUnit_pos : 0 < par.degreeUnit := by lia [degreeUnit]

/-- The half width `B / (X + 1)` of the range of the degrees is far above the depth. -/
theorem le_div : 64 * (par.lastCoord + 1) ≤ (par.degreeUnit / (X + 1) : ℝ) := by
  rw [le_div_iff₀' (by positivity)]
  exact mod_cast by lia [degreeUnit]

theorem pow_le_chartSize {i : ℕ} (hi : i ≤ 3) : par.degreeUnit ^ i ≤ par.chartSize :=
  Nat.pow_le_pow_right par.degreeUnit_pos (by omega)

theorem degreeUnit_le_chartSize : par.degreeUnit ≤ par.chartSize :=
  Nat.le_self_pow (by omega) _

/-- **Explicit parameters.** For a box with `f` frames the range of the Witt vanishing theorem
is reached once the scale is at least `Y ^ (2 ^ 40 a (m + 1))` times the size of the data, where
`Y = chartSize` and
`a = widthBound N f` (`exists_inVanishingRange`). There are parameters for which this power is at
most `heightThreshold N q X f`. This is bookkeeping and may be skipped. -/
theorem exists_chartSize_pow_le (two_le : 2 ≤ N) (eight_le : 8 ≤ X) (q f : ℕ) :
    ∃ par : AuxiliaryParameters N q X,
      par.chartSize ^ (2 ^ 40 * widthBound N f * (par.lastCoord + 1)) ≤
        heightThreshold N q X f := by
  -- With `2 ^ z` above `(q + 1) N` and `X`, take the depth `m + 1 = 5 X² z`.
  unfold heightThreshold
  set z := (max ((q + 1) * N) X).size
  obtain ⟨lt_two_pow, X_lt⟩ : (q + 1) * N < 2 ^ z ∧ X < 2 ^ z := max_lt_iff.1 (Nat.lt_size_self _)
  have three_le : 3 ≤ z := (Nat.pow_le_pow_iff_right one_lt_two).1 (eight_le.trans X_lt.le)
  obtain ⟨m, hm⟩ : ∃ m, 5 * X ^ 2 * z = m + 1 := Nat.exists_eq_add_one.2 (by positivity)
  let par : AuxiliaryParameters N q X :=
    { lastCoord := m, eight_le
      -- The exponent `(m + 1) / (5 X²)` is `z`.
      lt_exp := calc
        (2 * ((q + 1) * N) : ℝ) < 2 ^ (z + 1) := mod_cast by lia
        _ ≤ Real.exp z := Real.le_exp_of_log_le <| by
            grw [Real.log_pow, Real.log_two_lt_d9, Nat.cast_succ]
            linarith [show (3 : ℝ) ≤ z from mod_cast three_le]
        _ = Real.exp ((m + 1) / (5 * X ^ 2)) :=
            congrArg _ (eq_div_of_mul_eq (by positivity) (mod_cast by lia)) }
  -- The unit `B` has nine factors that are at most `Z = 2 ^ z`.
  have B_le : par.degreeUnit ≤ (2 ^ z) ^ 9 := by
    have z_lt := z.lt_two_pow_self
    set Z := 2 ^ z
    calc par.degreeUnit = 8 * 8 * 5 * z * (q + 1) * (N + 1) * X * X * (X + 1) := by
          rw [degreeUnit, ← hm]
          ring
      _ ≤ Z * Z * Z * Z * Z * Z * Z * Z * Z := by gcongr <;> nlinarith
      _ = Z ^ 9 := by ring
  -- This bounds `Y = B ^ (m + 4)`, as the depth is at least `27`. Then use
  -- `(m + 1) ^ 2 = 25 X⁴ z²`.
  have le_depth : 9 * (m + 4) ≤ 10 * (m + 1) := by nlinarith [Nat.pow_le_pow_left eight_le 2]
  have Y_le : par.chartSize ≤ 2 ^ (z * (10 * (m + 1))) := by
    grw [chartSize, B_le, ← pow_mul, ← pow_mul, ← le_depth]
  refine ⟨par, ?_⟩
  set a := widthBound N f
  calc _ ≤ 2 ^ (z * (10 * (m + 1)) * (2 ^ 40 * a * (m + 1))) := by grw [Y_le, ← pow_mul]
    _ = 2 ^ (250 * 2 ^ 40 * a * X ^ 4 * z ^ 3) := by
        rw [← hm]
        exact congrArg _ (by ring)
    _ ≤ 2 ^ (2 ^ 48 * a * X ^ 4 * z ^ 3) := by grw [show 250 * 2 ^ 40 ≤ 2 ^ 48 by norm_num]

/-- Elimination stays within the degree bound `chartDegree = B ^ (2 m + 8)`. Restricted to a line,
the auxiliary polynomial is a polynomial in the `m + 1` Witt coordinates of one variable, of degree
at most `N B` in units of `p ^ m`. Eliminating all coordinates but the first leaves a polynomial of
degree at most `κ = ((m + 1) (N B + 1) + 2) ^ (m + 3)` (`eliminationDegree`). Then
`2 (κ + 1) + N B (1 + (N + 1) (m + 1) (2 N + 1)) ≤ B ^ (2 m + 8)`; the left side is the loss in
`Subspace.IntegralSlopes`. -/
theorem eliminationDegree_add_mul_le :
    2 * (eliminationDegree (par.lastCoord + 1) (N * par.degreeUnit + 1) + 1) +
      N * par.degreeUnit * (1 + (N + 1) * ((par.lastCoord + 1) * (2 * N + 1))) ≤
        par.chartDegree := by
  -- As `κ` exceeds `N B`, the left side is at most `κ B ^ 2`. The base of the power `κ` is at most
  -- `B ^ 2`. Both bounds by `B ^ 2` come from `le_B`, multiplied by `B` or squared.
  set κ := eliminationDegree (par.lastCoord + 1) (N * par.degreeUnit + 1)
  set m := par.lastCoord
  set B := par.degreeUnit
  have lt_κ : N * B < κ := le_eliminationDegree m.succ_pos _
  have le_B : 64 * ((N + 1) * (m + 1)) ≤ B := by lia [degreeUnit]
  have base_le : (m + 1) * (N * B + 1) + 2 ≤ B ^ 2 := by lia [Nat.mul_le_mul_right B le_B]
  have κ_le : κ ≤ (B ^ 2) ^ (m + 3) := Nat.pow_le_pow_left base_le _
  set r := 1 + (N + 1) * ((m + 1) * (2 * N + 1))
  have r_le : 4 + r ≤ B ^ 2 := by lia [Nat.pow_le_pow_left le_B 2]
  calc 2 * (κ + 1) + N * B * r ≤ κ * (4 + r) := by
        grw [lt_κ]
        lia
    _ ≤ (B ^ 2) ^ (m + 3) * B ^ 2 := by grw [κ_le, r_le]
    _ = (B ^ (m + 4)) ^ 2 := by ring

/-- The common denominator in `BoxInequality` is a product of `N` variables, each to the power
`(B + m) B` (`clearingExponent`). Its degree is at most `B ^ 3`, so within the bound `chartSize`
that the Witt vanishing theorem sets for it. -/
theorem mul_clearingExponent_le : N * par.clearingExponent ≤ par.chartSize :=
  let B := par.degreeUnit
  calc N * ((B + par.lastCoord) * B) ≤ N * ((B + B) * B) := by
        gcongr
        lia [degreeUnit]
    _ = 2 * N * B ^ 2 := by ring
    _ ≤ B * B ^ 2 := Nat.mul_le_mul_right _ (by lia [degreeUnit])
    _ ≤ par.chartSize := (pow_succ' ..).ge.trans (par.pow_le_chartSize le_rfl)

/-! ### The comparison of exponents

Take a basis `Y` of `N` vectors of log lengths `t a`, of sum `L`, where `t j` is below the others by
`γ` and `|t j| ≤ J`. Write the auxiliary polynomial as `Q(Y Z)` and give `Z a` the weight `t a`. A
term is *light* if its weight is at most `lightCutoff`. If the light terms are small, `Q` nearly
vanishes to the order `n = (N - 2) B + 1` on the line of the shortest vector
(`hasOrderAt_smul_col`). Here `B = degreeUnit` and `δ = 1 / (X + 1)`.

The count. Write the longer lengths as `t j + γ + ρ a`, where the `ρ a ≥ 0` have the sum
`L - N t j - (N - 1) γ`; the weight of a term then has three parts, whose bounds add up to
`lightCutoff`. As all degrees of `Q` lie between `(1 - 2 δ) B` and `B`, the part `t j` is at most
`N B (t j + 2 δ J)`. A degree below `n` in the longer vectors makes the part `γ` at most `γ n`. The
part `ρ` is needed only up to `B ∑ ρ`: exchange the longest column for a unit vector; each new term
comes from old ones of no greater weight, and the new variable enters a single variable of `Q`, so
its degree is at most `B`; then go on with the next column (`hasOrderAt_of_light`; in Schmidt's
proof a grid of points of the box plays a similar part).

Examples with `m = 0`. For `N = 2`, `t = (-γ, 0)`, `γ ≤ J` we have `n = 1`, and the terms free of
`Z₂` are `Z₁ ^ k` with `k ≥ 2 (1 - 2 δ) B`, of weight at most `-2 B γ + 4 δ B γ`. For `N = 4`, where
only `ρ 4` is not zero, `Z₁ ^ k Z₄ ^ (2 B)` has a degree below `n = 2 B + 1` in the longer vectors,
but its part `ρ` is twice the allowance `B ρ 4`; the exchange makes a bound for it needless. -/

/-- The *light cutoff*: the weight up to which a term of the auxiliary polynomial, expanded in a
basis of `N` vectors, is called *light*. Here `L` is the sum of the log lengths of the basis, `γ`
the gap between the least of them and the others, and `J` a bound for the absolute value of the
least. A term has degree at most `B` in each form, and at least `(1 - 2 δ) B`. The main part is
`B (L - γ)`: a wider gap lowers the cutoff. The summand `γ` is a rounding error, from the `1` in the
order `(N - 2) B + 1`, and `2 δ N B J` pays for the spread of the degrees. The count is in the head
of this section. -/
noncomputable def lightCutoff (L γ J : ℝ) : ℝ :=
  let B : ℝ := par.degreeUnit
  let δ : ℝ := 1 / (X + 1)
  B * (L - γ) + γ + 2 * δ * N * B * J

/-- **Schmidt's comparison of exponents.** Let `V`, `L`, `γ` and `J ≥ 0` be real numbers with
`V ≤ 2 J` and `γ ≤ 2 J`, and let `γ - V - L ≥ (2 N + 1 / 8) δ J` for `δ = 1 / (X + 1)` (`volume`).
Then `(B + m) V + lightCutoff L γ J ≤ -4 J`, with `B = degreeUnit` and `m = lastCoord`. The main
part of the left side is `B (2 δ N J - (γ - V - L)) ≤ -δ B J / 8`; so `2 N` cancels the spread of
the degrees, and `1 / 8` outweighs the rest. The bound `-4 J` leaves `3 J` for errors in its use.

It says that across a large gap the light coefficients of the auxiliary polynomial are very small.
In its use `N` forms have sides of log volume `V`, and a basis has log lengths at least `-J`, of sum
`L` and with a gap `γ`. Choose integers `u i` such that `u i ^ B` clears the denominator of the
`i`-th form; their log houses add up to about `V / B`. For a light coefficient `G` and
`λ = (∏ u i) ^ ((B + m) B)`, the product `λ G` behaves like an integer of log house about the left
side: the log house `(B + m) V` of `λ` plus `lightCutoff`.

In Roth's theorem, for a fraction of height `h` and the exponent `2 + 1 / T`, we have `N = 2`,
`V = (2 + 1 / T) h` and `γ ≈ -L ≈ J = (1 + 1 / T) h`. So `γ - V - L ≈ h / T`, a fixed share of `J`.
-/
theorem add_lightCutoff_le {V L γ J : ℝ} (hJ : 0 ≤ J) (V_le : V ≤ 2 * J) (γ_le : γ ≤ 2 * J)
    (volume : (2 * N + 1 / 8) * J ≤ (X + 1) * (γ - V - L)) :
    (par.degreeUnit + par.lastCoord) * V + par.lightCutoff L γ J ≤ -4 * J := by
  -- The hypothesis `volume` gives `-D J / 8`, where `D = B / (X + 1) ≥ 64 (m + 1)`. This exceeds
  -- the term `m V`, the gap `γ` and `4 J`.
  let m := par.lastCoord
  let D : ℝ := par.degreeUnit / (X + 1)
  have le_D : 64 * (m + 1) ≤ D := par.le_div
  calc _ = D * (2 * N * J - (X + 1) * (γ - V - L)) + m * V + γ := by
        unfold D lightCutoff
        field
    _ ≤ D * (2 * N * J - (2 * N + 1 / 8) * J) + m * (2 * J) + 2 * J := by gcongr
    _ = (2 * m + 2 - D / 8) * J := by ring
    _ ≤ -4 * J := by nlinarith only [le_D, hJ, m.cast_nonneg (α := ℝ)]

end AuxiliaryParameters

/-- The threshold is far above `q X` times the numbers of variables and of frames. -/
theorem mul_le_heightThreshold {N X : ℕ} (two_le : 2 ≤ N) (eight_le : 8 ≤ X) (q f : ℕ) :
    q * X * (64 * (N + q)) ≤ heightThreshold N q X f := by
  obtain ⟨par, le⟩ := AuxiliaryParameters.exists_chartSize_pow_le two_le eight_le q f
  -- Both factors are at most the degree unit `B`, and a power of `chartSize ≥ B ^ 2` is at most the
  -- threshold.
  let B := 64 * ((X + 1) * (q + 1) * (N + 1) * (par.lastCoord + 1))
  calc _ ≤ B * B := Nat.mul_le_mul (by lia) (by lia)
    _ = par.degreeUnit ^ 2 := (sq B).symm
    _ ≤ par.chartSize := par.pow_le_chartSize (by omega)
    _ ≤ par.chartSize ^ _ := Nat.le_self_pow (by positivity) _
    _ ≤ _ := le

end Subspace
