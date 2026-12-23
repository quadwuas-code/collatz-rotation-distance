import Lib.Approximation.AdelicBox
import Lib.NumberField.Approximation.Strong
import Lib.Field.Embedding
import Lib.Polynomial.Divisibility.FractionField
import New.Corollaries.Subspace.IntegralSlopes
import New.WittVanishing.Main

/-!
# The key inequality: the shortest vector of a basis has small height

This file proves the height bound behind the effective theorems of Roth, Ridout and Schmidt (used in
`RothRidout` and `HyperplaneOfGap`; overview in `AuxiliaryParameters`). Let `F` be a number field. A
box in `F ^ N` (`AdelicBox`) gives at each place bounds `≥ 1`, its sides, for `N` independent linear
forms; `V` is its log volume. Here the coefficients of the forms may involve an algebraic number `α`
(a box with approximate roots, `ApproximateRootBox`). Let the `a`-th column of an invertible matrix
`Y` lie in the box dilated by `exp (t a)` at infinity. In `HyperplaneOfGap` this is a Minkowski
basis, `V + ∑ t a ≈ 0`; for Roth it is not, and `V + ∑ t a` is the height of the fraction. Let `t j`
lie below the others by `γ`. Let `J` be large against the log size `Λ` of the forms, and bound
`V / 2`, the `|t a|` and the heights. Main result (`ApproximateRootBox.height_col_le_of_gap`, at the
end): if `γ - V - ∑ t a` is at least a fixed share of `J`, the column `j` has height small against
`J`. As no log side is negative, each has mean at most `V ≤ 2 J`, which bounds the heights of the
integers that clear the sides.

The Witt vanishing theorem models `Y` in Witt vectors of characteristic `p`, with valuations (see
"The idea"). There the slopes of the column, the quotients of its entries, have no pole
(`exists_forall_slope_le_one`), and functions without poles have small height
(`Atlas.affineAbsLogHeight_lt`). To use the main result read `ApproximateRootBox`, `forms` and
`IsShort`, near the top. For its proof add "The atlas" and `exists_forall_slope_le_one`; "The size
of the atlas" and "The point of a basis" check hypotheses and may be skipped.
-/

open MvPolynomial WittJet NumberField WittVanishing Module Size LogTangent
open WittVector (ghostComponent)
open Subring (logHouseBall)

noncomputable section

/-! ### The idea

The auxiliary polynomial `Q`, in the Witt coordinates of `N` Witt vectors of characteristic `p`, has
degree about `B` in each form (`AuxiliaryPolynomial`). In `Q(Y Z)` give `Z a` the weight `t a`. A
coefficient of weight `P`, cleared of denominators, behaves like an integer of log house `B V + P`.
The *light* terms, which decide the order of `Q` on the line of the column `j`, have weight at most
about `B (∑ t a - γ)`. So the log house is negative, and the coefficient should vanish. For Roth
the columns of `Y` are `(-x, y)` and `(1, 0)`, and the light terms have low degree in `Z₂`; those
free of `Z₂` are the terms of `Q(Z₁ (-x, y))`.

The first round of the Witt vanishing theorem makes the light coefficients very small at the
valuations of the model (`clearsPoles_coeff_frameExpansion`). So the slopes have no pole
(`IntegralSlopes`). In a second round a large height would give one a pole. The valuations include
no infinite place. That `|α - x / y|` is small enters only as a negative weight of a chart
coordinate, and the theorem tests `Q` against these weights (see "The atlas").

That `α` is algebraic, a root of `g`, is used as follows. The coordinate just named is the small
value `g(x / y) y`, a polynomial in the point with integer coefficients. Modulo a large `p`, `g` is
separable with at most `deg g` roots in `W(𝔽̄_p)`, so one `Q` has balanced degrees in the forms for
all of them; and at each valuation a small `g(β)` puts `β` close to one root
(`exists_wittSizeLE`).

### Letters and assumptions

Throughout, `V` is the log volume, `Y` the basis, `Q` the polynomial, `P` a weight, `J` the scale of
the heights, and `q` a bound for `card φ * deg g`, with `card φ` the number of frames of the box.
The parameters `par` (`AuxiliaryParameters`) give these numbers.
* `m = lastCoord`: the auxiliary polynomial involves `m + 1` Witt coordinates of each variable.
* `B = degreeUnit` is its greatest degree in each form, in units of `p ^ m`.
* `chartSize` and `chartDegree` are powers of `B`. In the Witt vanishing theorem they bound the
  charts and the degree of the functions.

The class `HasSmallInterpolants F` is no restriction. Every number field has an instance; it is an
argument only so that `ℚ` can use a shorter proof. -/

namespace Subspace

/-- **Parameters in the range of the Witt vanishing theorem.** Let `N ≥ 2` and `X ≥ 8`. Let `F` have
degree `d ≤ q` and discriminant `D`, let `Λ ≥ 8 (1 + log d) + log |D| / d` and `f ≤ q`, and let `J`
be at least `Λ` times `heightThreshold`. Then for some parameters `J` bounds `chartSize * Λ`, and
`8 J` is as large as the theorem asks of its bound for heights (`InVanishingRange`). This is for two
rounds of the theorem in Witt vectors of length `lastCoord + 1`, with at most `5 (f + 1) N ^ 2`
variables and polynomials of degree at most `chartSize` whose constants have house at most
`exp Λ`. -/
theorem AuxiliaryParameters.exists_inVanishingRange {F : Type} [Field F] [NumberField F]
    [HasSmallInterpolants F] {N q X f : ℕ} (two_le : 2 ≤ N) (eight_le : 8 ≤ X)
    (hd : finrank ℚ F ≤ q) (hf : f ≤ q) {Λ J : ℝ} (field_le : logDegreeRootDiscr F ≤ Λ)
    (large : heightThreshold N q X f * Λ ≤ J) :
    ∃ par : AuxiliaryParameters N q X, par.chartSize * Λ ≤ J ∧
      InVanishingRange (.top F) (widthBound N f) 2 (par.lastCoord + 1) par.chartSize Λ (8 * J) := by
  -- In this proof `Y = chartSize`. The theorem asks that the height exceed a power of `Y` times a
  -- power of the degree `d` of the field, and times the errors. As `d ≤ Y`, this is a comparison of
  -- exponents.
  obtain ⟨par, le_threshold⟩ := exists_chartSize_pow_le two_le eight_le q f
  have one_le : 1 ≤ Λ := (one_le_logDegreeRootDiscr F).trans field_le
  have q_pos : 0 < q := finrank_pos.trans_le hd
  -- The depth `n = m + 1` is small against `B ≤ Y`, as `N + q + 1 ≥ 4`.
  have le_B : 64 * ((N + q + 1) * (par.lastCoord + 1)) ≤ par.degreeUnit := by
    lia [degreeUnit]
  have B_le : par.degreeUnit ≤ par.chartSize := par.degreeUnit_le_chartSize
  have depth_le : 256 * (par.lastCoord + 1) ≤ par.chartSize := by
    nlinarith only [le_B, B_le, two_le, q_pos]
  -- The number `a = 5 (f + 1) N ^ 2` of variables is between `3` and `B ^ 3 ≤ Y`.
  have width_le : widthBound N f ≤ par.chartSize :=
    calc 5 * (f + 1) * N ^ 2
      _ ≤ par.degreeUnit * par.degreeUnit ^ 2 := by gcongr <;> lia
      _ ≤ par.chartSize := by grw [← pow_succ', par.pow_le_chartSize le_rfl]
  have two_lt : 2 < widthBound N f := by nlinarith only [two_le]
  set a := widthBound N f
  set n := par.lastCoord + 1
  let Y : ℝ := par.chartSize
  let d := finrank ℚ F
  have d_le_Y : d ≤ Y := Nat.cast_le.2 (by lia)
  have one_le_Y : 1 ≤ Y := d_le_Y.trans' (mod_cast finrank_pos)
  have mul_le {k} (le : k ≤ 2 ^ 40 * a * n) : Y ^ k * Λ ≤ J := by
    grw [← large, ← le_threshold, pow_le_pow_right₀ one_le_Y le, Nat.cast_pow]
  have Λ_le : Y * Λ ≤ J := by simpa using mul_le (k := 1) (by lia)
  have J_nonneg : 0 ≤ J := Λ_le.trans' (by positivity)
  -- The exponents `2 ^ 35 M`, `2 ^ 21 n` and `2 ^ 13 M` are those of `inVanishingRange_top`. As
  -- `M = 25 a n` and `25 < 2 ^ 5`, the sum of the first two is below the exponent in `mul_le`.
  let M := (2 + 3) ^ 2 * a * n
  have exponent_le : 2 ^ 35 * M + 2 ^ 21 * n ≤ 2 ^ 40 * a * n := by
    have le_mul : n ≤ a * n := Nat.le_mul_of_pos_left n two_lt.pos
    lia
  have degree_le := calc Y ^ (2 ^ 35 * M) * (1 + Real.log d) ^ (2 ^ 21 * n)
    _ ≤ Y ^ (2 ^ 35 * M) * Y ^ (2 ^ 21 * n) := by grw [one_add_log_finrank_le, d_le_Y]
    _ ≤ Y ^ (2 ^ 35 * M + 2 ^ 21 * n) * Λ := by grw [← one_le, pow_add, mul_one]
    _ ≤ J := mul_le exponent_le
    _ ≤ 8 * J := by linarith
  have error_le := calc Y ^ (2 ^ 13 * M) * (Λ + logDegreeRootDiscr F)
    _ ≤ 2 * (Y ^ (2 ^ 13 * M) * Λ) := by grw [field_le, mul_add, two_mul]
    _ ≤ 2 * J := by grw [mul_le (exponent_le.trans' (by lia))]
    _ ≤ 8 * J := by linarith
  exact ⟨par, Λ_le, inVanishingRange_top par.lastCoord.succ_pos depth_le ⟨two_lt, width_le⟩
    (hΛ := by linarith) degree_le error_le⟩

/-- A *box with approximate roots*: an adelic box in `F ^ ι` (`AdelicBox`) whose linear forms have
algebraic coefficients. At the places with `chart w = c` the forms, the frame `c`, are the rows of
`A c + α E c`, for a root `α` of an irreducible polynomial `g`; so the matrix `A c` of the adelic
box is the part that is free of `α`. The root itself is not part of the structure, which stays over
`F`; modulo `p` no root will be distinguished. Instead `α` is replaced by an approximation `β c` in
`F`, and the error is measured by `g(β c) E c` (`forms`). The number `Λ` also bounds the
coefficients of `E` and `g`, and `β`.

In Roth's theorem the forms at infinity are `X₁ + α X₂, X₂`, and `β` is the fraction near `α`. On
the vector `(-β, 1)` the form `X₁ + β X₂` is `0`, and all information is in the small value `g(β)`.
In the subspace theorem `E = 0`. -/
structure ApproximateRootBox (F ι φ : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    (Λ : ℝ) extends AdelicBox F ι φ Λ where
  /-- The coefficient of `α` in the forms of a frame. -/
  E : φ → Matrix ι ι (𝓞 F)
  /-- The polynomial of which `α` is a root. -/
  g : Polynomial (𝓞 F)
  /-- The approximation to `α` that is used with a frame. -/
  β : φ → F
  /-- The polynomial `g` is irreducible over `F`, so it has roots, and they are distinct. -/
  irreducible : Irreducible (g.map (algebraMap _ F))
  /-- The determinant of `A c + α E c` does not depend on `α`, in any ring. -/
  det_eq : ∀ c {R : Type} [CommRing R] (σ : 𝓞 F →+* R) (α : R),
    ((A c).map σ + α • (E c).map σ).det = σ (A c).det
  /-- All conjugates of the entries of `E c` have absolute value at most `exp Λ`. -/
  E_mem : ∀ c i l, E c i l ∈ logHouseBall ⊤ Λ
  /-- All conjugates of the coefficients of `g` have absolute value at most `exp Λ`. -/
  coeff_mem : ∀ n, g.coeff n ∈ logHouseBall ⊤ Λ
  /-- At a place `w` the approximation in use is integral if `w` is a prime, and at most `exp Λ` if
  `w` is infinite; `w.arch` is `0` or `1` accordingly. -/
  abs_le : ∀ w : Place F, w.abs (β (chart w)) ≤ Real.exp (w.arch * Λ)

namespace ApproximateRootBox

variable {F ι φ : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {Λ : ℝ}
  (𝓑 : ApproximateRootBox F ι φ Λ) {R R' : Type} [CommRing R] [CommRing R']

/-- The two matrices through which the forms `A c + α E c` of the frame `c` are tested without the
root `α` of `g`, over any ring that receives `𝓞 F` by `σ`. At `false` it is `A c + β E c`, with an
approximation `β` in place of `α`. At `true` it is `g(β) E c`, which bounds the error `(β - α) E c`
for the root `α` nearest to `β`: the roots are apart, so `|β - α|` is about `|g(β)|`
(`exists_wittSizeLE`). The Boolean only tells the two matrices apart; it is not the index `c`. -/
def forms (σ : 𝓞 F →+* R) (c : φ) (β : R) : Bool → Matrix ι ι R
  | false => (𝓑.A c).map σ + β • (𝓑.E c).map σ
  | true => 𝓑.g.eval₂ σ β • (𝓑.E c).map σ

/-- Column `a` of `Y` has log length at most `t a`: at each place the rows of both `A + β E` and
`g(β) E` (`forms`) are bounded on it by the sides of the box, times `exp (t a)` at the infinite
places. This is only a bound: `t a` may be positive. It is `AdelicBox.IsShort` if `E = 0`. -/
def IsShort (t : ι → ℝ) (Y : Matrix ι ι F) : Prop :=
  ∀ (w : Place F) b i a,
    w.abs ((𝓑.forms (algebraMap _ F) (𝓑.chart w) (𝓑.β (𝓑.chart w)) b * Y) i a) ≤
    Real.exp (𝓑.side w i + w.arch * t a)

/-- Under the map `ψ` to a field `K` the polynomial `g` stays nonconstant and separable, and the
matrices `A c` stay invertible. This holds modulo every large prime `p`; then the matrices
`A c + α E c`, for the roots `α` of `g` in `W(K)`, are the substitute in characteristic `p` for the
frames of the box. -/
structure HasGoodReduction {K : Type} [Field K] (ψ : 𝓞 F →+* K) : Prop where
  degree_pos : 0 < (𝓑.g.map ψ).degree
  separable : (𝓑.g.map ψ).Separable
  det_ne : ∀ c, ψ (𝓑.A c).det ≠ 0

theorem map_forms (f : R →+* R') (σ : 𝓞 F →+* R) (c : φ) (β : R) (b : Bool) :
    (𝓑.forms σ c β b).map f = 𝓑.forms (f.comp σ) c (f β) b := by
  ext
  cases b <;> simp [forms, Polynomial.hom_eval₂]

theorem degree_pos : 0 < 𝓑.g.degree :=
  (Polynomial.degree_pos_of_irreducible 𝓑.irreducible).trans_le Polynomial.degree_map_le

/-- The *clearing log size* `θ`, the log size of an integer whose `r`-th power clears the `i`-th
side of the box: `1 / r` times the mean over the places of the logarithm of this side, plus the
error `2 Λ`. -/
def clearingLogSize (r : ℕ) (i : ι) : ℝ := (r : ℝ)⁻¹ * placeAverage (𝓑.side · i) + 2 * Λ

open Real in
/-- **Clearing a side** by multiplying the form with a power of an integer. The `i`-th side of the
box is the bound for the `i`-th form at each place. Let `θ = clearingLogSize r i`. There is `u ≠ 0`
such that `|u|` times the `r`-th root of the side is at most `1` at the primes and `exp θ` at
infinity. -/
theorem exists_pow_clearing_side (r : ℕ) (i : ι) : ∃ u : F, u ≠ 0 ∧
    ∀ w : Place F, w.abs u ≤ exp (w.arch * 𝓑.clearingLogSize r i - (r : ℝ)⁻¹ * 𝓑.side w i) := by
  -- Minkowski's theorem with the bounds `-side / r`, shifted at infinity to have average `2 Λ`.
  obtain ⟨T, finite, primes_le, outside⟩ := 𝓑.primes_le
  refine exists_ne_zero_abs_le_of_truncatedCount_le finite (by simp +contextual [outside]) ?_
  calc truncatedCount T + logDegreeRootDiscr F ≤ 2 * Λ := by grw [primes_le, 𝓑.field_le, two_mul]
    _ = placeAverage _ := by
      rw [placeAverage_sub, placeAverage_arch_mul, placeAverage_const_mul, clearingLogSize,
        add_sub_cancel_left]

variable [Fintype φ]

/-! ### The atlas

The Witt vanishing theorem, as used here. The input is a point `x` over `F` and families of charts.
A chart has polynomials `z`, its coordinates, and a multiplier `λ`; a family has a weight `τ` for
each coordinate and a weight bound. Each place must have a chart with `z(x)` integral (at most
`exp τ` at infinity), and the mean of `log |λ(x)|` must exceed the weight bound by a share of the
height (`HasLargeMultipliers`). The output (`VanishingChain`) is a point in Witt vectors over an
`𝔽̄_p`-algebra, with sets `T 0`, `T 1`, … of valuations, each with a bound for the point
(`BoundedValuation`). If on `T i` the product `λ G` is bounded like a polynomial in `z` of weight at
most the weight bound (`ClearsPoles`), then `G` is very small on `T (i + 1)`. This imitates: an
integer `λ G` of log house below the mean of `log |λ|` has `G = 0`. Polynomials that have no pole on
`T 1` in all chains of length two have, at `x`, height below that share
(`Atlas.affineAbsLogHeight_lt`).

The point consists of the entries of the basis, the approximations `β c` and integers `u i` that
clear the sides. There is one family. Coordinates: `u i ^ B` times the value of form `i` on column
`a`, of weight about `t a` plus the mean log side `i`. Multiplier: `(∏ u i) ^ ((B + m) B)`, of mean
log `0`. Weight bound: `-J`. For Roth the coordinate `g(x / y) y`, of weight `-(1 + ε) log y`,
carries the approximation.

Below, `j` is the short column, `o` the row of a nonzero entry in it, and `θ i = clearingLogSize B
i` bounds the log house of `u i`. -/

variable (ι φ) in
/-- The variables of the affine space on which the Witt vanishing theorem is applied. Here
`clearing i` is the integer `u i` whose `B`-th power clears the `i`-th side
(`exists_pow_clearing_side`), `near c` is the approximation `β c`, and `entry l a` is an entry of
the basis. -/
private inductive Coord
  | clearing (i : ι)
  | near (c : φ)
  | entry (l a : ι)

private instance : Fintype (Coord ι φ) := .ofEquiv _ (proxy_equiv% (Coord ι φ))

open Coord AuxiliaryParameters

-- Here `invMargin` is the inverse margin of the degrees, called `X` in the other files. Modulo `p`
-- each frame of the box gives one frame for each root of `g`, and `q` bounds their number (`hq`).
variable {q invMargin : ℕ} (par : AuxiliaryParameters (Fintype.card ι) q invMargin)
  (hq : Fintype.card φ * 𝓑.g.natDegree ≤ q)
  (j o : ι) (t : ι → ℝ) (γ J : ℝ)

include hq in
private theorem natDegree_le : 𝓑.g.natDegree ≤ q :=
  have : Nonempty φ := ⟨𝓑.chart (.infinite (Classical.arbitrary _))⟩
  (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans hq

/-- The matrix of the coordinates `entry l a` of `x`; its columns are the vectors of the basis. -/
private abbrev basis (x : Coord ι φ → R) : Matrix ι ι R := .of fun l a ↦ x (entry l a)

/-- The statement that the basis lies in the box, as a family of charts (`ChartFamily`): one list of
polynomials for each frame `c`, whose values are integral at the primes that use the frame. Each is
weighted by a bound for its logarithm at infinity. Let `B = par.degreeUnit`, let `u i` be the
integer that clears the side `i` (the variable `clearing i`), and `θ i = clearingLogSize B i`.
* At `.inl none`: the approximation `β c`, of weight `Λ`, the bound for the constants of the box.
* At `.inl (some i)`: the integer `u i`, of weight `θ i`.
* At `.inr (b, i, a)`: `u i ^ B` times the value of row `i` of `forms b` on column `a` of the basis,
  of weight `B θ i + t a`, for the log length `t a` of the column. The matrix `forms b` is
  `A + β E` for `b = false` and `g(β) E` for `b = true`.

All charts have the same common denominator (multiplier) `λ`, a power of the product of the `u i`,
so the mean of `log |λ|` over the places is `0`. The gain comes from the negative weight bound `-J`
(the field `γ`, which is not the gap): a function `G` is very small if `λ G` is bounded like a
polynomial of weight at most `-J` in the coordinates. The sides are cleared by `B`-th powers because
in `m + 1` Witt coordinates a division by `u i ^ B` costs the exponent `B + m`, which is hardly more
than `B`. The first of the two uses (rounds) of the Witt vanishing theorem is for this family. -/
private abbrev boxChartFamily : ChartFamily (𝓞 F) (Coord ι φ ⊕ Fin 2) where
  ChartIndex := φ
  CoordIndex := Option ι ⊕ Bool × ι × ι
  coord c
    | .inl none => X (.inl (near c))
    | .inl (some i) => X (.inl (clearing i))
    | .inr (b, i, a) => X (.inl (clearing i)) ^ par.degreeUnit *
        (𝓑.forms C c (X (.inl (near c))) b * basis (X ∘ .inl) : Matrix ι ι _) i a
  coordWeight
    | .inl none => Λ
    | .inl (some i) => 𝓑.clearingLogSize par.degreeUnit i
    | .inr (_, i, a) => par.degreeUnit * 𝓑.clearingLogSize par.degreeUnit i + t a
  multiplier _ := ∏ i, X (.inl (clearing i)) ^ par.clearingExponent
  γ := -J

/-- The input to the Witt vanishing theorem. It has one family of charts, which says that the basis
lies in the box (`boxChartFamily`), on the open set of affine space where two polynomials (`den`)
are invertible. One is the determinant of the basis. The other is a nonzero entry of the short
column `j`, in the row `o`; the slopes are the entries of this column divided by it. The field `J`
is the index set of the families, not the real number `J`. -/
private abbrev atlas : Atlas (𝓞 F) (Coord ι φ) (Fin 2) where
  J := Unit
  den := ![(basis X).det, X (entry o j)]
  chartFamily _ := 𝓑.boxChartFamily par t J

variable (F φ) in
/-- The `l`-th slope of the column `j`: its `l`-th entry times the inverse of the inverted entry. -/
private abbrev slope (l : ι) : MvPolynomial (Coord ι φ ⊕ Fin 2) (𝓞 F) :=
  X (.inl (entry l j)) * X (.inr 1)

section Eval
variable (σ : 𝓞 F →+* R) (x : Coord ι φ ⊕ Fin 2 → R)

/-- At a point of the atlas the last two coordinates are the inverses of the determinant and of the
entry. -/
private theorem isPoint_atlas_iff : (atlas 𝓑 par j o t J).IsPoint σ x ↔
    (basis (x ∘ .inl)).det * x (.inr 0) = 1 ∧ x (.inl (entry o j)) * x (.inr 1) = 1 := by
  simp [Atlas.IsPoint, basis, eval₂_det_X]

private theorem eval₂_coord_inr (c : φ) (b : Bool) (i a : ι) :
    eval₂ σ x ((𝓑.boxChartFamily par t J).coord c (.inr (b, i, a))) =
      x (.inl (clearing i)) ^ par.degreeUnit *
        (𝓑.forms σ c (x (.inl (near c))) b * basis (x ∘ .inl)) i a := by
  simp only [← coe_eval₂Hom, map_mul, ← Matrix.map_apply (f := eval₂Hom σ x), Matrix.map_mul,
    map_forms]
  simp [basis, Matrix.map, -coe_eval₂Hom]

end Eval

/-! ### The slopes are integral -/

omit [Fintype φ] in
/-- The log size of the multiplier `∏ u i ^ ((B + m) B)`, with the margin `Λ` on the log house of
each `u i`, is at most `(B + m) V + 3 chartSize Λ`, for the log volume `V`. -/
private theorem clearingExponent_mul_sum_le :
    par.clearingExponent * ∑ i, (𝓑.clearingLogSize par.degreeUnit i + Λ) ≤
      (par.degreeUnit + par.lastCoord) * logSize 𝓑.side + 3 * (par.chartSize * Λ) := by
  -- The sum is `V / B + 3 N Λ`, and `N (B + m) B ≤ chartSize`.
  have Λ_nonneg := 𝓑.bound_nonneg
  calc _ = (par.degreeUnit + par.lastCoord) * logSize 𝓑.side +
          3 * ((Fintype.card ι * par.clearingExponent : ℕ) * Λ) := by
        simp [clearingLogSize, clearingExponent, Finset.sum_add_distrib, ← Finset.mul_sum]
        field [par.degreeUnit_pos.ne']
    _ ≤ _ := by grw [par.mul_clearingExponent_le]

section Point

variable {𝓑 j o t J} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra 𝔽̄_[p] S]
  {x : Coord ι φ ⊕ Fin 2 → WittVector p S} {Q : JetRing 𝔽̄_[p] ι (par.lastCoord + 1)}

variable (𝓑) in
/-- The box has good reduction in each field of large characteristic. -/
private theorem eventually_hasGoodReduction : ∀ᶠ p in Filter.atTop,
    ∀ (K : Type) [Field K] [CharP K p] (ψ : 𝓞 F →+* K), 𝓑.HasGoodReduction ψ := by
  -- For large `p` the map `ψ` kills none of the leading coefficient of `g`, a constant
  -- `δ = u g + v g'` and the `det (A c)`, which are not zero.
  obtain ⟨δ, δ_ne, u, v, bezout⟩ :
      ∃ δ ≠ 0, ∃ u v, u * 𝓑.g + v * 𝓑.g.derivative = Polynomial.C δ :=
    𝓑.g.exists_mul_add_mul_eq_C_of_isCoprime
      (by simpa [Polynomial.Separable] using 𝓑.irreducible.separable)
  have pos := 𝓑.degree_pos
  have lead_ne : 𝓑.g.leadingCoeff ≠ 0 := by simpa using Polynomial.ne_zero_of_degree_gt pos
  have det_ne (c) : (𝓑.A c).det ≠ 0 :=
    ne_zero_of_map ((RingHom.map_det ..).trans_ne (𝓑.det_ne c))
  filter_upwards [eventually_map_ne_zero lead_ne, eventually_map_ne_zero δ_ne,
    Filter.eventually_all.2 fun c ↦ eventually_map_ne_zero (det_ne c)]
    with p lead_ne δ_ne det_ne K _ _ ψ
  have bezout_map : u.map ψ * 𝓑.g.map ψ + v.map ψ * 𝓑.g.derivative.map ψ = .C (ψ δ) := by
    simpa using congrArg (Polynomial.map ψ) bezout
  exact
    { degree_pos := pos.trans_eq (𝓑.g.degree_map_eq_of_leadingCoeff_ne_zero ψ (lead_ne K ψ)).symm
      -- Divide the identity by `ψ δ`.
      separable := ⟨(ψ δ)⁻¹ • u.map ψ, (ψ δ)⁻¹ • v.map ψ, by
        simp [← smul_add, bezout_map, Polynomial.smul_C, δ_ne K ψ]⟩
      det_ne c := det_ne c K ψ }

/-- The field of constants, `𝔽̄_p`, which is algebraically closed. -/
local notation "K" => 𝔽̄_[p]

variable [CharP S p] {σ : 𝓞 F →+* WittVector p 𝔽̄_[p]}
  (good : 𝓑.HasGoodReduction (WittVector.constantCoeff.comp σ))
include good

omit [Fintype φ] in
/-- **The frame of the nearest root.** A Witt vector has size at most `s` if its `j`-th coordinate
has value at most `exp (p ^ j s)` at `v` for `j ≤ m` (`WittSizeLE`). Let the box have good reduction
in `K` (`good`), and let `β` have size at most `s ≥ 0`.
For some root `α` of `g` in `W(K)`, whenever an entry of `(A c + β E c) Y` and that of
`g(β) E c Y`, times `u`, have size at most `r`, the entry of `(A c + α E c) Y` times `u` has size at
most `r + m s deg g`. -/
private theorem exists_wittSizeLE {v : Valuation S NNReal}
    (c : φ) {m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {β : WittVector p S} (hβ : v.WittSizeLE K (m + 1) s β) (Y : Matrix ι ι (WittVector p S)) :
    ∃ α : (𝓑.g.map σ).rootSet (WittVector p K), ∀ ⦃r u i a⦄,
      (∀ b, v.WittSizeLE K (m + 1) r (u * (𝓑.forms (baseChange S σ) c β b * Y) i a)) →
      v.WittSizeLE K (m + 1) (r + m * (𝓑.g.natDegree * s))
        (u * ((𝓑.forms σ c α false).map (WittVector.map (algebraMap K S)) * Y) i a) := by
  -- The forms for `β` and for the nearest root differ by `(β - α) z`, which is about as small as
  -- `g(β) z`.
  obtain ⟨α, nearest⟩ := exists_root_wittSizeLE_sub_mul (f := 𝓑.g.map σ)
    Polynomial.natDegree_map_le (by simpa only [Polynomial.map_map] using good.degree_pos.ne')
    (by simpa only [Polynomial.map_map] using good.separable) hs hβ
  refine ⟨α, fun r u i a le ↦ ?_⟩
  let z := u * ((𝓑.E c).map (baseChange S σ) * Y) i a
  have error_le : v.WittSizeLE K (m + 1) (r + m * (𝓑.g.natDegree * s))
      ((β - WittVector.map (algebraMap K S) α.1) * z) :=
    nearest r z (by simpa [forms, z, Polynomial.eval₂_map, mul_left_comm u] using le true)
  have entry_eq : u * ((𝓑.forms σ c α false).map (WittVector.map (algebraMap K S)) * Y) i a =
      u * (𝓑.forms (baseChange S σ) c β false * Y) i a -
        (β - WittVector.map (algebraMap K S) α.1) * z := by
    rw [map_forms]
    simp [forms, z, add_mul]
    ring
  rw [entry_eq]
  exact ((le false).mono (le_add_of_nonneg_right (by positivity))).sub error_le

include hq in
/-- **The coefficients of low weight are small once denominators are cleared.** Let `Y` be the
matrix of the basis at the point `x`, and `Q` a polynomial over `K = 𝔽̄_p` in `m + 1` Witt
coordinates of each variable. Then at each real valuation `w` the multiplier `λ` of
`boxChartFamily` times the coefficient of `Z ^ I` in `Q(Y Z)` (`frameExpansion 0 Y Q`) is bounded
like a polynomial of weight at most `-J` in the coordinates of each chart (`ClearsPoles`), if:
* `good`: the box has good reduction in `K`, as it has for large `p`; `hq` gives `deg g ≤ q`.
* `balanced`: for each frame `M = A c + α E c`, with `α` a root of `g` in `W(K)`, the terms of
  `Q(M⁻¹ Z)`, which is `Q` written in the forms, have degree near and at most `B p ^ m` in each
  form (`IsBalanced`).
* `light`: `Z ^ I` has weight at most `P p ^ m`, where coordinate `i` of `Z a` weighs `p ^ i t a`.
* `gain`: `(B + m) V + 3 chartSize Λ + P ≤ -J`, with `V` the log volume. The first two terms bound
  the weight of `λ` in the coordinates `u i` and the cost of passing from `β c` to a root `α`. -/
private theorem clearsPoles_coeff_frameExpansion {P : ℝ}
    (gain : (par.degreeUnit + par.lastCoord) * logSize 𝓑.side + 3 * (par.chartSize * Λ) + P ≤ -J)
    (balanced : ∀ c (α : (𝓑.g.map σ).rootSet (WittVector p K)),
      par.IsBalanced p (frameExpansion 0 (𝓑.forms σ c α false)⁻¹ Q))
    {I : _ →₀ ℕ} (light : I.weight (coordWeight p _ t) ≤ P * p ^ par.lastCoord)
    (w : Valuation S NNReal) :
    (𝓑.boxChartFamily par t J).ClearsPoles (par.lastCoord + 1) par.chartDegree σ x w
      ((frameExpansion 0 (basis (x ∘ .inl)) Q).coeff I) := by
  -- Let the coordinates of the chart `c` have, at the valuation `w`, sizes at most `τ` times their
  -- weights plus `s`.
  intro c τ hτ s hs sizes
  let B := par.degreeUnit
  let m := par.lastCoord
  let e := par.clearingExponent
  let θ := 𝓑.clearingLogSize B
  let d := 𝓑.g.natDegree
  let Y := basis (x ∘ .inl)
  let u (i : ι) := x (.inl (clearing i))
  let β := x (.inl (near c))
  -- The multiplier of the chart is `∏ u i ^ e`, so the claim is this.
  suffices ghostComponent m (∏ i, u i ^ e) * (frameExpansion 0 Y Q).coeff I ∈
      w.ball K ((τ * -J + par.chartDegree * s) * p ^ m) by simpa
  -- The coordinates are the approximation `β`, the values of the forms, and the numbers `u i`.
  have near_le : w.WittSizeLE K (m + 1) (τ * Λ + s) β := by simpa using sizes (.inl none)
  have form_le (b i a) : w.WittSizeLE K (m + 1) (τ * (B * θ i + t a) + s)
      (u i ^ B * (𝓑.forms (baseChange S σ) c β b * Y) i a) :=
    𝓑.eval₂_coord_inr par t J _ x c b i a ▸ sizes (.inr (b, i, a))
  have clearing_le (i) : w.WittSizeLE K (m + 1) (τ * (θ i + Λ) + s) (u i) :=
    .mono (by simpa using sizes (.inl i)) (by grw [← 𝓑.bound_nonneg, add_zero])
  -- Pass to the frame of the nearest root `α`. The margin `Λ` on each `θ i` pays for this.
  have nonneg : 0 ≤ τ * Λ + s := by positivity [𝓑.bound_nonneg]
  obtain ⟨α, nearest⟩ := exists_wittSizeLE good c nonneg near_le Y
  let M := 𝓑.forms σ c α false
  let G := M.map (WittVector.map (algebraMap K S)) * Y
  have degree_le : m * d + 1 ≤ B := by
    grw [show d ≤ q from 𝓑.natDegree_le hq]
    lia [AuxiliaryParameters.degreeUnit]
  have loss_le : m * (d * (τ * Λ + s)) + s ≤ B * (τ * Λ + s) :=
    calc _ ≤ (m * d + 1 : ℕ) * (τ * Λ + s) := by
          push_cast
          linarith [mul_nonneg hτ 𝓑.bound_nonneg]
      _ ≤ B * (τ * Λ + s) := by grw [degree_le]
  have value_le (i a) : w.WittSizeLE K (m + 1) (B * (τ * (θ i + Λ) + s) + τ * t a)
      (u i ^ B * G i a) :=
    (nearest (form_le · i a)).mono (by linarith only [loss_le])
  -- Expanding `Q` in the basis `Y` is expanding `Q(M⁻¹ Z)` along the values `G = M Y`. There the
  -- multiplier cancels the denominators `u i ^ B`, and a variable `Z a` adds `τ t a` to the size.
  have unit : IsUnit M.det := WittVector.isUnit_of_coeff_zero_ne_zero _ <| by
    simpa only [M, forms, 𝓑.det_eq] using! good.det_ne c
  have expansion_eq : frameExpansion 0 Y Q = frameExpansion 0 G (frameExpansion 0 M⁻¹ Q) := by
    simp [G, frameExpansion_frameExpansion, ← Matrix.mul_assoc, ← Matrix.map_mul,
      M.nonsing_inv_mul unit]
  let multiplierSize := e * ∑ i, (τ * (θ i + Λ) + s)
  let cost := I.weight (coordWeight p _ fun a ↦ τ * t a)
  have cleared : ghostComponent m (∏ i, u i ^ e) * (frameExpansion 0 Y Q).coeff I ∈
      w.ball K (multiplierSize * p ^ m + cost) := by
    rw [expansion_eq]
    exact ghostComponent_mul_coeff_frameExpansion_mem par.degreeUnit_pos.ne' (balanced c α).le
      clearing_le value_le I
  -- The two parts of the size are `τ` times the terms of `gain`, up to a multiple of `s`.
  have multiplier_le : multiplierSize ≤
      τ * ((B + m) * logSize 𝓑.side + 3 * (par.chartSize * Λ)) + par.chartDegree * s :=
    calc multiplierSize = τ * (e * ∑ i, (θ i + Λ)) + (Fintype.card ι * e : ℕ) * s := by
          simp [multiplierSize, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
      _ ≤ _ := by
          grw [par.mul_clearingExponent_le, Nat.le_self_pow two_ne_zero par.chartSize,
            𝓑.clearingExponent_mul_sum_le]
  have cost_le : cost ≤ τ * (P * p ^ m) :=
    (weight_coordWeight_map (.mulLeft τ) t I).trans_le (mul_le_mul_of_nonneg_left light hτ)
  have size_le : multiplierSize * p ^ m + cost ≤ (τ * -J + par.chartDegree * s) * p ^ m := by
    linear_combination (p : ℝ) ^ m * multiplier_le + cost_le + (p : ℝ) ^ m * τ * gain
  exact Valuation.ball_mono size_le cleared

end Point

include hq in
variable {j o t γ J} in
/-- **Below a large gap in the lengths the slopes have no pole.** Take a vanishing chain of `atlas`,
the output of the Witt vanishing theorem (see "The atlas"), at a large prime. On `T 1` the slopes of
the column `j` are integral. Here column `a` of the basis has the log length `t a` (`IsShort`),
`t j` is below the others by at least `γ ≥ 0`, and `|t j| ≤ J`. The common denominator of the charts
has the log size `(B + m) V`, up to the error `3 chartSize Λ`. This size with the error, plus the
bound `lightCutoff` for the weights of the terms of the auxiliary polynomial that decide its order
along the column, is at most `-J` (`gain`). -/
private theorem exists_forall_slope_le_one (hγ : 0 ≤ γ) (t_le : |t j| ≤ J)
    (gap : ∀ b ≠ j, t j + γ ≤ t b)
    (gain : (par.degreeUnit + par.lastCoord) * logSize 𝓑.side + 3 * (par.chartSize * Λ) +
      par.lightCutoff (∑ a, t a) γ J ≤ -J) :
    ∃ p₀, ∀ 𝒯 : (atlas 𝓑 par j o t J).VanishingChain (par.lastCoord + 1) 2 par.chartDegree,
      p₀ < 𝒯.p → ∀ w ∈ 𝒯.T 1, ∀ l,
        w.v ((𝒯.value (slope F φ j l)).coeff 0) ≤ 1 := by
  -- The first round makes the light coefficients of an auxiliary polynomial `Q` decay on `T 1`.
  obtain ⟨p₀, reduction⟩ := 𝓑.eventually_hasGoodReduction.exists_forall_of_atTop
  refine ⟨max p₀ par.chartDegree, fun 𝒯 large w hw l ↦ ?_⟩
  obtain ⟨p₀_lt, hp⟩ := max_lt_iff.1 large
  have good : 𝓑.HasGoodReduction (WittVector.constantCoeff.comp 𝒯.σ) :=
    reduction _ p₀_lt.le _ _
  -- Take `Q` of nearly equal degrees in the coordinates and in all frames, one for each frame of
  -- the box and each root of `g`.
  let roots := (𝓑.g.map 𝒯.σ).rootSet (WittVector 𝒯.p 𝔽̄_[𝒯.p])
  have card_le : Fintype.card φ * roots.ncard ≤ q := by
    grw [Polynomial.ncard_rootSet_le, Polynomial.natDegree_map_le, hq]
  let frameInv : Option (φ × roots) → Matrix ι ι (WittVector 𝒯.p 𝔽̄_[𝒯.p])
    | none => 1
    | some (c, α) => (𝓑.forms 𝒯.σ c α false)⁻¹
  obtain ⟨Q, ne_zero, in_frames⟩ := par.exists_isBalanced (by simpa) frameInv
  have balanced : par.IsBalanced 𝒯.p Q := by
    simpa [frameInv, frameExpansion_one] using in_frames none
  let Y := basis (𝒯.x ∘ .inl)
  let QY := frameExpansion 0 Y Q
  -- As `Q` has total degree at most `N B` and the entries of `Y` are coordinates of the point, the
  -- coefficients of `Q(Y Z)` have degree at most `N B ≤ chartDegree` in the point.
  have linear (i a) : (Y i a).IsIsobaricBelow (valuesWeightLE (par.lastCoord + 1) 𝒯.x) _ 1 :=
    isIsobaricBelow_valuesWeightLE _ 𝒯.x _
  let k := Fintype.card ι * (par.degreeUnit * 𝒯.p ^ par.lastCoord)
  have total : Q ∈ totalWeightLE 𝒯.p _ _ k := mem_totalWeightLE_of_multidegree_le balanced.le
  have k_le : k • 1 ≤ par.chartDegree * 𝒯.p ^ par.lastCoord := by
    grw [← par.eliminationDegree_add_mul_le]
    lia
  have bounded (I) : QY.coeff I ∈ valuesDegreeLE (par.lastCoord + 1) par.chartDegree 𝒯.x :=
    valuesWeightLE_mono k_le <|
      coeff_frameExpansion_mem valuesWeightLE_mono zero_le_one total (fun _ ↦ .zero) linear I
  -- The family of the box clears the light coefficients on `T 0`, so they decay at `w ∈ T 1`.
  have tiny (I) (light : I.weight (coordWeight 𝒯.p _ t) ≤
        par.lightCutoff (∑ a, t a) γ J * 𝒯.p ^ par.lastCoord) :
      QY.coeff I ∈ w.decayGE par.chartDegree :=
    (𝒯.cleared () 0 _ (bounded I) fun w' _ ↦ clearsPoles_coeff_frameExpansion par hq good gain
      (fun c α ↦ in_frames (some (c, α))) light w'.v).1 w hw
  -- Hence the slopes `Y l j * u`, with `u` the inverse of `Y o j`, are integral at `w`. There all
  -- coordinates of the point, among them the inverse of `det Y`, have size at most `w.bound`.
  let u := 𝒯.x (.inr 1)
  obtain ⟨det_inverse, entry_inverse⟩ : Y.det * 𝒯.x (.inr 0) = 1 ∧ Y o j * u = 1 :=
    (isPoint_atlas_iff ..).1 𝒯.isPoint
  have det_large : Real.exp (-w.bound) ≤ w.v (Y.det.coeff 0) :=
    (w.le _).exp_neg_le_of_mul_eq_one det_inverse
  have integral : w.v ((Y l j * u).coeff 0) ≤ 1 :=
    slope_le_one balanced hγ t_le gap w.bound.coe_nonneg (hV := fun _ _ ↦ w.le _) det_large tiny hp
      ne_zero entry_inverse (hu := w.le _) l
  simpa only [eval₂_mul, eval₂_X] using! integral

/-! ### The size of the atlas -/

omit [Fintype φ] in
/-- The entries of `A + β E` and `g(β) E` are obtained from integer polynomials of degree at most
`s = 1 + 2 deg g + 2` and `l¹`-norm at most `2 ^ s` by substituting the variable `β` and integers of
house at most `exp Λ` (`smallPolysOver`). -/
private theorem forms_mem {σ : Type} (c : φ) (β : σ) (b : Bool) (i l : ι) :
    𝓑.forms C c (X β) b i l ∈ smallPolysOver (1 + 2 * 𝓑.g.natDegree + 2) (logHouseBall ⊤ Λ) σ := by
  -- A constant has every positive size. Sizes add in a product, and grow by one in a sum.
  have const {a} (ha : a ∈ logHouseBall (⊤ : Subring (𝓞 F)) Λ) (s) :
      C a ∈ smallPolysOver (s + 1) (logHouseBall ⊤ Λ) σ :=
    C_mem_smallPolyValues (mem_smallPolyValues_self s.succ_pos ha)
  cases b with
  | false =>
    have term_mem : X β * C (𝓑.E c i l) ∈ smallPolysOver 2 (logHouseBall ⊤ Λ) σ :=
      mul_mem_smallPolyValues_add (X_mem_smallPolysOver β) (const (𝓑.E_mem ..) 0)
    exact add_mem_smallPolyValues_of_lt (const (𝓑.A_mem ..) 0) term_mem (by omega)
  | true =>
    have value_mem :
        𝓑.g.eval₂ C (X β) ∈ smallPolysOver (1 + 2 * 𝓑.g.natDegree) (logHouseBall ⊤ Λ) σ :=
      map_mem_smallPolyValues (Polynomial.eval₂RingHom C (X β)) (by simp +contextual [Set.MapsTo])
        (polynomial_mem_smallPolyValues_of_coeff le_rfl
          fun n => mem_smallPolyValues_self le_rfl (𝓑.coeff_mem n))
    exact mul_mem_smallPolyValues_add value_mem (const (𝓑.E_mem ..) 1)

/-- The count `Atlas.width` of the variables, coordinates and denominators that encode the box is
within `widthBound`. It leaves room for `2 N + 3` more, the width of the family that
`Atlas.affineAbsLogHeight_lt` adds to bound the height of `N` functions, here the slopes. -/
private theorem width_atlas_add_le [Nontrivial ι] :
    (atlas 𝓑 par j o t J).width + 2 * Fintype.card ι + 3 ≤
      widthBound (Fintype.card ι) (Fintype.card φ) := by
  -- There are `N + f + N ^ 2` variables, and `1 + N + 2 N ^ 2` coordinates in each of `f` charts.
  let N := Fintype.card ι
  let f := Fintype.card φ
  have two_le : 2 ≤ N := Fintype.one_lt_card
  calc _ = N ^ 2 + 3 * N + 8 + f * (2 * N ^ 2 + N + 4) := by
        simp [Atlas.width, ← Fintype.card_congr (proxy_equiv% (Coord ι φ))]
        ring
    _ ≤ 5 * N ^ 2 + f * (5 * N ^ 2) := by gcongr <;> nlinarith
    _ = 5 * (f + 1) * N ^ 2 := by ring

include hq in
/-- The polynomials that encode the box (`atlas`) have bounded degree and coefficients, as the Witt
vanishing theorem requires (`Atlas.SizeLE`). Each arises from an integer polynomial of degree at
most `s = chartSize` and `l¹`-norm at most `2 ^ s` by substituting variables and algebraic integers
of house at most `exp Λ`. -/
private theorem sizeLE_atlas :
    (atlas 𝓑 par j o t J).SizeLE par.chartSize (logHouseBall ⊤ Λ) := by
  -- Each polynomial of the atlas is a short product or a determinant of variables and coefficients.
  -- We list them with their sizes. All but the multiplier have size at most `B ^ 2`.
  let B := par.degreeUnit
  let N := Fintype.card ι
  let d := 𝓑.g.natDegree
  let e := par.clearingExponent
  let coeffs := (⊤ : Subring (𝓞 F)).logHouseBall Λ
  have det_mem : (atlas 𝓑 par j o t J).den 0 ∈
      smallPolysOver (N * (1 + N)) coeffs (Coord ι φ) :=
    det_mem_smallPolyValues_of_le (fun _ _ ↦ X_mem_smallPolysOver _) le_rfl
  -- The coordinate `u i ^ B` times the value of a form.
  have value_mem (c b i a) : (𝓑.boxChartFamily par t J).coord c (.inr (b, i, a)) ∈
      smallPolysOver (B + (1 + 2 * d + 2 + 1 + N)) coeffs (Coord ι φ ⊕ Fin 2) :=
    mul_mem_smallPolyValues_add (X_pow_mem_smallPolysOver _ B)
      (mul_apply_mem_smallPolyValues_add (𝓑.forms_mem c _ b)
        (fun _ _ ↦ X_mem_smallPolysOver _) i a)
  have mult_mem : ∏ i, X (.inl (clearing i)) ^ e ∈
      smallPolysOver (N * e) coeffs (Coord ι φ ⊕ Fin 2) :=
    prod_mem_smallPolyValues_mul fun _ _ ↦ X_pow_mem_smallPolysOver _ e
  -- The numbers `d` of roots and `N` of forms are far below `B`. So the sizes `N (1 + N)`,
  -- `B + 2 d + N + 4` and `1`, that of a variable, are at most `B ^ 2`.
  have le_B : 64 * (N + d + 1) ≤ B := by lia [AuxiliaryParameters.degreeUnit, 𝓑.natDegree_le hq]
  have mem_of_le {σ : Type} {s f} (hf : f ∈ smallPolysOver s coeffs σ)
      (hs : s ≤ B ^ 2 := by nlinarith only [le_B]) :
      f ∈ smallPolysOver par.chartSize coeffs σ :=
    smallPolysOver_mono (hs.trans (par.pow_le_chartSize (by omega))) subset_rfl hf
  exact
    { den
        | 0 => mem_of_le det_mem
        | 1 => mem_of_le (X_mem_smallPolysOver _)
      coord
        | _, _, .inl none | _, _, .inl (some _) => mem_of_le (X_mem_smallPolysOver _)
        | _, c, .inr (b, i, a) => mem_of_le (value_mem c b i a)
      mult _ _ := smallPolysOver_mono par.mul_clearingExponent_le subset_rfl mult_mem }

variable {𝓑 t J} in
/-- The weights of the chart coordinates are at most `8 J` in absolute value, if `J` bounds the
`|t a|`, `B Λ` and half the log volume of the box. -/
private theorem abs_coordWeight_le (t_le : ∀ a, |t a| ≤ J) (Λ_le : par.degreeUnit * Λ ≤ J)
    (side_le : logSize 𝓑.side ≤ 2 * J) (l) :
    |(𝓑.boxChartFamily par t J).coordWeight l| ≤ 8 * J := by
  -- The weights are `Λ`, `θ i` and `B θ i + t a`, where `0 ≤ θ i ≤ B θ i ≤ 4 J`.
  let B : ℝ := par.degreeUnit
  let θ := 𝓑.clearingLogSize par.degreeUnit
  have one_le : 1 ≤ B := Nat.one_le_cast.2 par.degreeUnit_pos
  have Λ_nonneg := 𝓑.bound_nonneg
  have mean_nonneg (i) : 0 ≤ placeAverage (𝓑.side · i) := placeAverage_nonneg (𝓑.side_nonneg · i)
  have θ_nonneg (i) : 0 ≤ θ i := by
    unfold θ clearingLogSize
    positivity [mean_nonneg i]
  have θ_le (i) : B * θ i ≤ 4 * J :=
    calc _ = placeAverage (𝓑.side · i) + 2 * (B * Λ) := by
          unfold θ clearingLogSize B at *
          field
      _ ≤ _ := by linarith [Finset.single_le_sum (fun i _ ↦ mean_nonneg i) (Finset.mem_univ i)]
  have le_mul (i) : θ i ≤ B * θ i := le_mul_of_one_le_left (θ_nonneg i) one_le
  exact match l with
    | .inl none => show |Λ| ≤ 8 * J by grind [le_mul_of_one_le_left Λ_nonneg one_le]
    | .inl (some i) => show |θ i| ≤ 8 * J by grind [le_mul i, θ_le i]
    | .inr (_, i, a) => show |B * θ i + t a| ≤ 8 * J by grind [le_mul i, θ_le i, t_le a]

/-! ### The point of a basis -/

open Matrix

variable {𝓑 j o t γ J} {Y : Matrix ι ι F} (hY : Y.det ≠ 0)
    (β_le : ∀ c, absLogHeight₁ (𝓑.β c) ≤ 8 * J)
  (Y_le : ∀ l a, absLogHeight₁ (Y l a) ≤ 8 * J) (short : 𝓑.IsShort t Y)
include hY β_le Y_le short

/-- **A basis in the box gives the hypothesis of the Witt vanishing theorem.** Let `Y` be a basis
whose column `a` lies in the box dilated by `exp (t a)` at infinity, with `det Y` and `Y o j`
nonzero, and let `B = degreeUnit`. Then `atlas` has a point with the basis `Y`, of height at most
`8 J`, with the surplus `J`: the mean log size `0` of the denominator exceeds its bound `-J`. The
other hypotheses say that `J` is the largest scale: it bounds `|t a|` and `B Λ`, `2 J` bounds the
log volume of the box, and `8 J` the heights of the approximations `β c` and of the entries of
`Y`. -/
private theorem exists_hasLargeMultipliers_atlas (ho : Y o j ≠ 0)
    (t_le : ∀ a, |t a| ≤ J) (Λ_le : par.degreeUnit * Λ ≤ J)
    (side_le : logSize 𝓑.side ≤ 2 * J) :
    ∃ x, basis (x ∘ .inl) = Y ∧ (atlas 𝓑 par j o t J).HasLargeMultipliers (.top F) (8 * J) J x := by
  choose u hu u_le using 𝓑.exists_pow_clearing_side par.degreeUnit
  let θ := 𝓑.clearingLogSize par.degreeUnit
  let x : Coord ι φ ⊕ Fin 2 → F
    | .inl (clearing i) => u i
    | .inl (near c) => 𝓑.β c
    | .inl (entry l a) => Y l a
    | .inr i => ![Y.det, Y o j]⁻¹ i
  have weight_le := abs_coordWeight_le par t_le Λ_le side_le
  -- As the sides are at least `1`, `u i` is an integer of log house at most `θ i`.
  have integral (i) (w : Place F) : w.abs (u i) ≤ Real.exp (w.arch * θ i) := by
    grw [u_le, ← 𝓑.side_nonneg, mul_zero, sub_zero]
  have height_le : ∀ c, absLogHeight₁ (x (.inl c)) ≤ 8 * J
    | clearing i => (absLogHeight₁_le_abs_of_abs_le (integral i)).trans (weight_le (.inl i))
    | near c => β_le c
    | entry l a => Y_le l a
  -- At each place the coordinates of the chart in use are bounded by their weights.
  have coord_le (w : Place F) :
      ∀ l, w.abs (aeval x ((𝓑.boxChartFamily par t J).coord (𝓑.chart w) l)) ≤
        Real.exp (w.arch * (𝓑.boxChartFamily par t J).coordWeight l)
    | .inl none => by simpa using 𝓑.abs_le w
    | .inl (some i) => by simpa using integral i w
    | .inr (b, i, a) => by
      -- The power `u i ^ B` cancels the side.
      rw [aeval_def, eval₂_coord_inr, map_mul, map_pow]
      calc _ ≤ Real.exp (w.arch * θ i - (par.degreeUnit : ℝ)⁻¹ * 𝓑.side w i) ^ par.degreeUnit *
            Real.exp (𝓑.side w i + w.arch * t a) := by
            gcongr
            · exact u_le i w
            · exact short w b i a
        _ = _ := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            exact congrArg _ (by field [par.degreeUnit_pos.ne'])
  -- All charts have the same multiplier, whose logarithm has average zero by the product
  -- formula. So the surplus is minus the weight bound.
  let μ (w) := aeval x ((𝓑.boxChartFamily par t J).multiplier (𝓑.chart w))
  have ne_zero (w) : μ w ≠ 0 := by simp [μ, x, Finset.prod_eq_zero_iff, hu]
  have le_mean : -J + J ≤ placeAverage fun w ↦ Real.log (w.abs (μ w)) := by
    dsimp only [μ]
    rw [placeAverage_log_abs, neg_add_cancel]
  exact ⟨x, rfl,
    { isPoint := (isPoint_atlas_iff ..).2 ⟨mul_inv_cancel₀ hY, mul_inv_cancel₀ ho⟩
      height_le
      abs_coordWeight_le _ := weight_le
      abs_γ_le _ := show |-J| ≤ 8 * J by grind [t_le j]
      exists_chart _ :=
        ⟨𝓑.chart, fun w l ↦ OrderWithModulus.isNear_top (coord_le w l), ne_zero, le_mean⟩ }⟩

/-! ### The key inequality -/

include hq in
/-- **The key inequality**: the shortest member of a basis, below a large gap in the lengths, has
small height. It stands for the part of Schmidt's proof that treats a gap in the successive minima.
Let the box have `card φ` frames of `N` forms, and let `V = logSize` be its log volume, the mean
over the places of the sum of the log sides. Let `N ≥ 2`, and let `1 / invMargin ≤ 1 / 8` be the
margin of the degrees of the auxiliary polynomial. The hypotheses, five of them included from above,
are these.
* `hq`, `hd`: `q` bounds `card φ * deg g` and the degree of `F`.
* `hY`, `short`: the columns of the invertible matrix `Y` have log lengths at most `t a`
  (`IsShort`).
* `gap`, `hγ`: `t` is smaller by at least `γ ≥ 0` on the column `j` than on the others.
* `t_le`, `V_le`, `β_le`, `Y_le`: `J` bounds the `|t a|` and `V / 2`, and `8 J` bounds the
  heights of the approximations `β c` and of the entries of `Y`.
* `large`: `J` is at least `Λ` times the number `heightThreshold`.
* `volume`: the gap is large, `γ - V - ∑ t ≥ (2 N + 1 / 8) J / (invMargin + 1)`. The term `2 N`
  pays for the spread of the degrees, and `1 / 8` for the errors (`add_lightCutoff_le`).
* `HasSmallInterpolants F` holds for every number field.

Then the column `j` has height at most `J / (q invMargin)`. In Roth's theorem `N = 2`, and this is
the height of the fraction. -/
theorem height_col_le_of_gap [HasSmallInterpolants F] [Nontrivial ι] (hd : finrank ℚ F ≤ q)
    (eight_le : 8 ≤ invMargin)
    (t_le : ∀ a, |t a| ≤ J) (hγ : 0 ≤ γ) (gap : ∀ b ≠ j, t j + γ ≤ t b)
    (large : heightThreshold (Fintype.card ι) q invMargin (Fintype.card φ) * Λ ≤ J)
    (V_le : logSize 𝓑.side ≤ 2 * J)
    (volume : (2 * Fintype.card ι + 1 / 8) * J ≤
      (invMargin + 1) * (γ - logSize 𝓑.side - ∑ a, t a)) :
    q * invMargin * absLogHeight (Y.col j) ≤ J := by
  have Λ_nonneg := 𝓑.bound_nonneg
  -- Choose the parameters of the auxiliary polynomial so that the height bound `8 J` is in the
  -- range of the Witt vanishing theorem.
  have frames_le : Fintype.card φ ≤ q :=
    hq.trans' (Nat.le_mul_of_pos_right _ (𝓑.g.natDegree_pos_iff_degree_pos.2 𝓑.degree_pos))
  obtain ⟨par, Λ_le : par.chartSize * Λ ≤ J, range⟩ :=
    exists_inVanishingRange Fintype.one_lt_card eight_le hd frames_le 𝓑.field_le large
  -- The gap is at most a difference of two lengths.
  obtain ⟨b, ne⟩ := exists_ne j
  have γ_le : γ ≤ 2 * J := by grind [gap b ne, t_le j, t_le b]
  have J_nonneg : 0 ≤ J := by linarith
  -- Schmidt's comparison of exponents gains `4 J`, and the error in the log size of the multiplier
  -- takes `3 J` of it.
  let multiplierSize := (par.degreeUnit + par.lastCoord) * logSize 𝓑.side
  let cutoff := par.lightCutoff (∑ a, t a) γ J
  have comparison : multiplierSize + cutoff ≤ -4 * J :=
    par.add_lightCutoff_le J_nonneg V_le γ_le volume
  have gain : multiplierSize + 3 * (par.chartSize * Λ) + cutoff ≤ -J := by linarith
  -- The first round: the slopes, the quotients by a nonzero entry `Y o j`, have no pole in chains
  -- at primes above some `p₀` (`integral`).
  obtain ⟨o, ho⟩ : ∃ o, Y o j ≠ 0 := not_forall.1 (mt (det_eq_zero_of_column_eq_zero j) hY)
  obtain ⟨p₀, integral⟩ := 𝓑.exists_forall_slope_le_one par hq (o := o) hγ (t_le j) gap gain
  -- The basis gives a point `x` of height at most `8 J` with the surplus `J` (`gains`). The theorem
  -- asks only for the surplus `g`. Both `g` and `q invMargin g` are at most `J`, even their sum.
  obtain ⟨x, rfl, gains : (atlas 𝓑 par j o t J).HasLargeMultipliers _ (8 * J) J x⟩ :=
    exists_hasLargeMultipliers_atlas par hY β_le Y_le short ho t_le
      (Λ_le := by grw [par.degreeUnit_le_chartSize, Λ_le]) V_le
  let g := 8 * J / par.chartSize ^ 2
  have add_le : q * invMargin * g + g ≤ J := by
    have le_sq : 8 * (q * invMargin + 1) ≤ par.chartSize ^ 2 := by
      grw [← Nat.le_self_pow two_ne_zero, ← par.degreeUnit_le_chartSize]
      lia [degreeUnit]
    unfold g
    grw [← Nat.cast_pow, ← le_sq]
    exact le_of_eq (by push_cast; field)
  have surplus_le : g ≤ J := le_of_add_le_of_nonneg_right add_le (by positivity)
  -- The second round: as the slopes have no pole in the chains (`integral`), their values at the
  -- point `x` have height below `g`. They are proportional to the column.
  have slope_mem (l) : slope F φ j l ∈ smallPolysOver par.chartSize (logHouseBall ⊤ Λ) _ :=
    smallPolysOver_mono (show 1 + 1 ≤ _ by linarith [range.mul_depth_le]) subset_rfl
      (mul_mem_smallPolyValues_add (X_mem_smallPolysOver _) (X_mem_smallPolysOver _))
  have slopes_lt : affineAbsLogHeight (fun l ↦ aeval x (slope F φ j l)) < g :=
    Atlas.affineAbsLogHeight_lt range (sizeLE_atlas 𝓑 par hq j o t J) (width_atlas_add_le ..)
      (gains.mono le_rfl surplus_le) slope_mem integral
  have ne_zero : x (.inr 1) ≠ 0 := right_ne_zero_of_mul_eq_one (gains.isPoint 1)
  have col_eq : absLogHeight ((basis (x ∘ .inl)).col j) =
      absLogHeight fun l ↦ aeval x (slope F φ j l) := by
    rw [← absLogHeight_const_mul _ ne_zero]
    simp [mul_comm]
  calc _ ≤ q * invMargin * g := by grw [col_eq, absLogHeight_le_affineAbsLogHeight, slopes_lt]
    _ ≤ J := le_of_add_le_of_nonneg_left add_le (by positivity)

end ApproximateRootBox

end Subspace
