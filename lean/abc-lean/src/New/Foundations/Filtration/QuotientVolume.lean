import Mathlib
import Lib.Probability.Independent
import Lib.Probability.SampleSpace
import New.Foundations.RankModule.Continuity
import Lib.ValuedLattice.RealFiltration.LimitLattice
import New.Foundations.Filtration.FiltrationPairing

/-!
# Volumes of quotients in the lattice of a filtration

This file proves the local slope inequality, the gain from divisibility in the Liouville inequality
for filtrations (step 8, `New.WittVanishing.FiltrationLiouville`). It imitates the slope method: a
map into `u ^ g` times a lattice gains `g ν` for each dimension of its image.

Let `b` be a pairing with the factor `ν` (`BusemannPairing`) on filtrations or on their ultralimits.
The model is an integer `u` of a number field `F`, with `ν = log |N u| / [F : ℚ]`. At the primes
dividing `u` a filtration `z` changes the base lattice `o` to `∑ u ^ (-a) (o ∩ z_a)`, *the lattice
of* `z`. In the comments a lattice is such a module; `Lattice X` in the code is the order, with `≤`,
`⊔`, `⊓` taken step by step, like `max` and `min` of random variables. For `y ≤ x` the *volume* of
`x / y` in the lattice of `z` is `b (x, z) - b (y, z)`, the integral over `a` of the degree change
`b (1_T, z)` of `T = x_a` less that of `T = y_a`.

Main result (`mul_relVal_le_submodularGap`): the map from `x / (x ⊓ y)` to `(x ⊔ y) / y` is an
isomorphism step by step. Assume that volumes of quotients grow with the lattice (`mono`), and that
raising the jumps of `z` by `a` adds `a ν` times the mean of `x` to `b (x, z)` (`shift`). Let the
source lie deeper by `g` than the target in the steps of `z`. Then `g ν` times the dimension is at
most the *gap*, the volume of the source less that of the target, plus two errors: an `excess`, and
a term in the square root of a `defect`, as the depth of the source is measured by a second
filtration near `z`. This follows by translation from a comparison without `g`
(`pair_sup_sub_pair_le`). The sign is opposite to that in Bost's inequality because volumes are
relative to `o`. In the model the gap is at most the index of the map on the lattices induced by `o`
(`pair_indicator_add_index_le`), so up to the errors the map has at least the index it would have if
it were divisible by `u ^ g`. Step 8 bounds the gap from above by heights
(`lipschitzHeight_inf_add_sup_le`).
-/

open MetricLattice CompleteMetricLattice Discrete RealFiltration CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace CatZeroCone.BusemannPairing

open IsSortingLattice

section

variable {X : Type*} [CatZeroCone X] {ν : ℝ} (P : BusemannPairing X ν)

/-! Here `X` is ordered, and passing from pairs `(x, y)` to `(x ⊓ y, x ⊔ y)` does not
increase their Euclidean distance, as for the minimum and maximum of numbers (`IsSortingLattice`).
So `‖x ⊓ y‖² + ‖x ⊔ y‖² ≤ ‖x‖² + ‖y‖²`. -/

variable [Lattice X] [IsSortingLattice X 2] {x y w z z' : X}

variable (w z) in
/-- Let `b = P.pair` and `m = w ⊓ z`. The volume of `w / m` in the lattice of `z` exceeds that in
the lattice of `m` by at most `b (w, z) - ν ⟪w, z⟫`, the `excess` of `w` and `z`. -/
theorem sub_sub_inf_le_excess :
    P.pair w z - P.pair w (w ⊓ z) - (P.pair (w ⊓ z) z - P.pair (w ⊓ z) (w ⊓ z)) ≤ P.excess w z := by
  -- One has `d(m, w)² + d(m, z)² ≤ d(w, z)²`, as for random variables, where `(w - m) (z - m) = 0`.
  -- Expand this, and use `b ≥ ν ⟪·, ·⟫`, with equality at `(m, m)`.
  set m := w ⊓ z
  have right : dist m w ^ 2 + dist m z ^ 2 ≤ dist w z ^ 2 := by
    grw [dist_inf_le_dist_sup w z, dist_inf_sq_add_dist_sup_sq]
  have angle : ⟪w, z⟫ + ‖m‖ ^ 2 ≤ ⟪w, m⟫ + ⟪m, z⟫ := by
    simp only [dist_sq_eq, inner_comm m w] at right
    linarith
  rw [excess, pair_self]
  linarith [P.inner_le w m, P.inner_le m z, mul_le_mul_of_nonneg_left angle P.weight_nonneg]

/-- **Comparison of two quotients.** Write `b = P.pair`. For `v ≤ u` the volume
`b (u, z) - b (v, z)` of `u / v` in the lattice of `z` is assumed to grow with `z` (`mono`). In the
model the quotients `(x ⊔ y) / y` and `x / (x ⊓ y)` are isomorphic step by step. Let `x ≤ z'`, and
let `w` be an upper bound of `x` and `y` with `w ⊓ z ≤ y`. Then the volume of the first quotient for
`z` is at most that of the second for `z'` plus the `excess` `b (w, z) - ν ⟪w, z⟫`. For random
variables the hypotheses imply that `z ≤ y < x ≤ z'` wherever `x > y`. One may take `w = x ⊔ y`, but
in step 8 the excess is bounded by the height of `w`, and a larger `w` is known to have small
height. -/
theorem pair_sup_sub_pair_le (mono : ∀ {z z'}, z ≤ z' → Monotone fun y => P.pair y z' - P.pair y z)
    (le : x ≤ z') (sup_le : x ⊔ y ≤ w) (inf_le : w ⊓ z ≤ y) :
    P.pair (x ⊔ y) z - P.pair y z ≤ P.pair x z' - P.pair (x ⊓ y) z' + P.excess w z := by
  -- Lower the lattice from `z` to `m`. This lowers the volume of a quotient of filtrations between
  -- `m` and `w` by at most the excess.
  let m := w ⊓ z
  have lowered : P.pair (x ⊔ y) z - P.pair (x ⊔ y) m - (P.pair y z - P.pair y m) ≤ P.excess w z :=
    (sub_le_sub (mono inf_le_right sup_le) (mono inf_le_right inf_le)).trans
      (P.sub_sub_inf_le_excess w z)
  -- Raise the lattice from `m` to `y`, and from `x` to `z'`. In the lattices of `y` and `x` the
  -- volumes are bounded by `2 b (u, v) ≤ ν (‖u‖² + ‖v‖²)`, and squared norms are submodular.
  have norms : ‖x ⊓ y‖ ^ 2 + ‖x ⊔ y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    simpa [norm_def] using sort x 0 y 0
  have compared := calc P.pair (x ⊔ y) m - P.pair y m
    _ ≤ P.pair (x ⊔ y) y - P.pair y y := by linarith [mono inf_le (le_sup_right : y ≤ x ⊔ y)]
    _ ≤ P.pair x x - P.pair (x ⊓ y) x := by
        grw [pair_self, pair_self, pair_le_mul_sq_add_sq, pair_le_mul_sq_add_sq]
        linarith [mul_le_mul_of_nonneg_left norms P.weight_nonneg]
    _ ≤ P.pair x z' - P.pair (x ⊓ y) z' := by linarith [mono le (inf_le_left : x ⊓ y ≤ x)]
  linarith only [lowered, compared]

end

open Ultralimit in
/-- **Local slope inequality.** Let `b` be a pairing with the factor `ν` on ultralimits of
filtrations, which are the points of step 8. Let volumes of quotients grow with the lattice
(`mono`), and let raising all jumps of `z` by `a`, written `z + a`, act as on `ν ⟪·, ·⟫` (`shift`).
The inner product and the pairings `FiltrationPairing.atScales` have both laws.
Let `ξ ≤ ζ' + c`, `ξ ⊔ η ≤ ω` and `ω ⊓ (ζ + c') ≤ η`, and put `f = b (·, ζ)`. Then
`(c' - c) ν D ≤ (f ξ - f (ξ ⊓ η)) - (f (ξ ⊔ η) - f η) + E + d(ξ, ξ ⊓ η) √(2 ν Δ)`. The two brackets
are the volumes of the *source* `ξ / (ξ ⊓ η)` and the *target* `(ξ ⊔ η) / η`; their difference is
`submodularGap`. Their dimension, integrated over the steps, is `D = mean ξ - mean (ξ ⊓ η)`
(`relVal`). `E` is the `excess` of `ω, ζ` and `Δ` the `defect` of `ζ', ζ`.

The picture: the step `ξ_a` lies in `ζ'_(a - c)`, so the source has at least the volume `(a - c) ν`
for each dimension, in the lattice of `ζ'`. The part of `ω_a` in `ζ_(a - c')` dies in the target, so
the target has at most the volume `(a - c') ν` for each dimension, up to `E`. And `Δ` pays for the
passage from `ζ'` to `ζ`. In step 8, `ξ` is part of a Dirac mass, `η ≤ ω` annihilate spaces of
polynomials, `ω` has small height, and `ζ'`, `ζ` are the orders of vanishing at two points congruent
modulo `u`.

Example of a gain `g = c' - c > 0`: let the lines `S ≠ S'` of a plane be congruent modulo `u ^ t`,
with `g ≤ t`. Then `ζ = t • 1_S` and `ζ' = t • 1_S'` have the same lattice, so `Δ = 0`. Take
`ξ = ζ'`, `η = ζ + g`, `c = 0`, and a large constant `ω`, so `E = 0`. Then `D = t - g`, and the
inequality reads `g ν (t - g) ≤ t ν (t - g)`. For `ζ' = ζ` only `c' < c` says something, as
otherwise `ξ ≤ η`. That case, with the inner product for `b`, bounds the cost of denominators. -/
theorem mul_relVal_le_submodularGap {L : Type*} [CompleteMetricLattice L] {ν c c' : ℝ}
    (b : BusemannPairing (Ultrapower (RealFiltration L)) ν)
    (mono : ∀ {z z'}, z ≤ z' → Monotone fun y => b.pair y z' - b.pair y z)
    (shift : ∀ y z a, b.pair y (z.shift a) = b.pair y z + a * (ν * y.mean))
    {ξ η ω ζ ζ'} (le : ξ ≤ ζ'.shift c) (sup_le : ξ ⊔ η ≤ ω) (inf_le : ω ⊓ ζ.shift c' ≤ η) :
    (c' - c) * ν * relVal ξ η ≤ submodularGap (b.pair · ζ) ξ η + b.excess ω ζ +
      dist ξ (ξ ⊓ η) * √(ν * (2 * b.defect ζ' ζ)) := by
  -- The source and the target have the same dimension.
  have source : ξ.mean - (ξ ⊓ η).mean = relVal ξ η := rfl
  have target : (ξ ⊔ η).mean - η.mean = relVal ξ η := (relVal_eq_val_sup_sub ξ η).symm
  -- Compare them in the lattices of `ζ' + c` and `ζ + c'`. Translating a lattice by `a` changes
  -- their volumes by `a ν` for each dimension. Then move from `ζ'` to `ζ`.
  have quotients : b.pair (ξ ⊔ η) ζ - b.pair η ζ + c' * ν * relVal ξ η ≤
      b.pair ξ ζ' - b.pair (ξ ⊓ η) ζ' + c * ν * relVal ξ η + b.excess ω ζ := by
    have translated := b.pair_sup_sub_pair_le mono le sup_le inf_le
    simp only [excess, shift, Ultralimit.inner_shift] at translated ⊢
    linear_combination translated - c' * ν * target + c * ν * source
  unfold submodularGap
  linear_combination quotients + b.sub_sub_le_sqrt ξ (ξ ⊓ η) ζ' ζ

end CatZeroCone.BusemannPairing

/-! ### Pairings at scales

The two laws that the local slope inequality asks for, and the shift in the first argument, pass
from a pairing of filtrations to its multiples (`scale`) and to their limit `atScales`. -/

namespace FiltrationPairing

open Ultralimit BusemannPairing

variable {L : Type*} [CompleteMetricLattice L] {ν : ℝ} (P : FiltrationPairing L ν)
  {q : ℕ → ℝ≥0} (pos : ∀ i, 0 < q i)

/-- In the limit, volumes of quotients grow with the lattice. -/
theorem atScales_monotone_sub {ζ ζ'} (le : ζ ≤ ζ') :
    Monotone fun ξ => (P.atScales pos).pair ξ ζ' - (P.atScales pos).pair ξ ζ := by
  intro ξ ξ' ξ_le
  obtain ⟨z, z', hz, hz', z_le⟩ := exists_represents_le le
  obtain ⟨x, x', hx, hx', x_le⟩ := exists_represents_le ξ_le
  exact le_of_tendsto_of_tendsto' ((tendsto_pair _ hx hz').sub (tendsto_pair _ hx hz))
    ((tendsto_pair _ hx' hz').sub (tendsto_pair _ hx' hz))
    fun i => monotone_sub _ (z_le i) (x_le i)

/-- In the limit, moving the jumps of `ζ` up by `c` adds `c ν` times the mean of `ξ`. -/
theorem atScales_shift_right (ξ ζ) (c : ℝ) : (P.atScales pos).pair ξ (ζ.shift c) =
    (P.atScales pos).pair ξ ζ + c * (ν * ξ.mean) :=
  have ⟨hx, hz⟩ := And.intro ξ.represents_out ζ.represents_out
  tendsto_nhds_unique (tendsto_pair _ hx (hz.shift c)) <| by
    simpa only [shift_right] using!
      (tendsto_pair _ hx hz).add ((hx.tendsto_mean.const_mul ν).const_mul c)

/-- In the limit, moving the jumps of `ξ` up by `c` adds `c ν` times the mean of `ζ`. -/
theorem atScales_shift_left (ξ ζ) (c : ℝ) : (P.atScales pos).pair (ξ.shift c) ζ =
    (P.atScales pos).pair ξ ζ + c * (ν * ζ.mean) :=
  have ⟨hx, hz⟩ := And.intro ξ.represents_out ζ.represents_out
  tendsto_nhds_unique (tendsto_pair _ (hx.shift c) hz) <| by
    simpa only [shift_left, pair_indicator_top] using!
      (tendsto_pair _ hx hz).add ((hz.tendsto_mean.const_mul ν).const_mul c)

end FiltrationPairing
