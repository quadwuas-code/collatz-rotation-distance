import New.Model.Geodesic.ValuedPoints.Segments
import New.Model.Geodesic.NormedPlane.Minimal
import New.Seed.Main

/-!
# Liouville's inequality for a geodesic functional

This is the main file of step 2 (geodesic functional). By Liouville's argument an algebraic integer
that is small at some primes and has small conjugates is zero. For tensors it gives an upper bound:
a matrix with small entries that is congruent to one of low rank modulo a high power of a prime has
a low value. The classical case: let `T = A + p ^ k B` over `ℤ` have rank `R`, `rank A = r`, and
entries whose absolute values have sum at most `exp h`. A nonzero `R × R` minor of `T` is at most
`exp (h R)` and divisible by `p ^ (k (R - r))`, so `R ≤ r / (1 - h / (k log p))` if `h < k log p`.
Step 3 turns the inequality into Hadamard's bound for the loss of rank at the primes.

`𝓞 K` is the ring of integers of a number field, normed by the house `‖·‖` (largest absolute value
of a conjugate). A functional `F` (`Tensor.Functional`) gives a value to each tensor over `𝓞 K` with
legs at points, is multiplicative under Kronecker products and monotone for asymptotic restriction
`≼`, and has the value `2 ^ F.dist p q` on the `2 × 2` identity matrix with legs at `p`, `q`. It is
*geodesic* if the points are those of `ℝ²` and `F.dist p q = ν (q - p)` for a norm `ν` (`Basic`).
Main result (`exists_obeysLiouville`): for some such `F` the norm has
`ν (x, 1) = 1 + x ^ 2 + o(x ^ 2)`, dilating the plane by `t` raises values to the power `t`, and
`log (F T) ≤ ∑ w i u i + λ h`. Here `i` runs over finitely many valued points,
`0 ≤ ∑ w i log |z|_i + λ log ‖z‖` for `z ≠ 0` with `w i ≥ 0` and `∑ w i = 1`, the values of `F`
imply the bound `u i` for `T` at `i`, and the houses of the coefficients of `T` have sum at most
`exp h` (`ObeysLiouville`, with examples).

From step 1 come a functional whose metric breaks the four-point condition of trees
(`hasNonTreeFunctional`) and duality: a strict bound that holds for all functionals under given
bounds is implied by them, if they imply some bound for each tensor (`rel_of_forall_lt`), and
functionals extend (`Functional.exists_comp_eq`). The files, in reading order:

1. `Compactness`, `RandomPoint`, `Convexity`, `Basic`: functionals with bounded distances form a
   compact set, any two points can be joined by a geodesic in an extension, and `log F` is convex
   when the legs move along geodesics.
2. `NormedPlane`: a non-tree metric contains a thin strip of geodesics, which we magnify to a normed
   plane. Take `F` minimal among the functionals with these distances; it is homogeneous.
3. `ValuedPoints`: the numbers `∑ w i u i + λ h` made from `F` are the *adelic log bounds*. The
   functional that is `1` on nonzero tensors obeys them, with all distances `0`; the task is to obey
   them and keep the metric. For finitely many segments some functional keeps the total length up
   to a constant for each (`Segments`), and then some `H` has exactly the distances of `F`
   (`ExactMetric`).
4. This file: `H = F`. The true bound `log (F T)` is implied at every place, so
   `log (H T) ≤ log (F T) + λ h`. Dilate `T` by `n ≥ 1` to `T'`; this keeps `h`. By convexity
   `n log (H T) ≤ log (H T')` (`rpow_le_comap_smul`), and `log (F T') = n log (F T)`. So
   `n log (H T) ≤ n log (F T) + λ h` for all `n`, hence `H ≤ F`, and `H = F` by minimality.

The glossary of `New.Seed.Tensor.Hull` serves. Besides, *sliding*, *homogeneous* and *curved* are
explained in `Basic`, *valued point* (a non-archimedean absolute value `≤ 1`, as at a finite place;
not a position of a leg) in `BaseChange`, with the definition in
`Lib.AsymptoticSpectrum.Tensor.RealPowers`, the *loss* `c` for each segment and the *excess* `e` of
lengths in `ExactMetric`, and *word*, *move*, *jump*, *weaving* in `Weave`.
-/

open Real NumberField

namespace Tensor

open TensorClass

variable {K : Type} [Field K] [NumberField K]

/-- The functional `F` obeys an inequality of Liouville type: local bounds that `F` implies add up
to a global bound. Let `𝒱` be finitely many valued points `i` (non-archimedean absolute values `≤ 1`
on an `𝓞 K`-algebra, each with a valued ring), weights `w i ≥ 0` of sum one and `λ` with
`0 ≤ ∑ w i log |z|_i + λ log (house z)` for `z ≠ 0` (`WeightedValuedPoints`). Let `T` be a tensor
over `𝓞 K` whose coefficients have houses of sum at most `exp h`. Let the values of `F` imply the
bound `u i` for `T` at `i`: over the `i`-th ring, `T / exp (u i)` is an asymptotic restriction (`≼`)
of finitely many `S / exp x` with `S` over `𝓞 K` and `F S ≤ exp x` (`ValuedPoint.localLogBounds`).
The demand is `F T ≤ exp (∑ w i u i + λ h)` in all such cases. In Lean `≤` is an inclusion of
monoids: `adelicLogBounds` holds the pairs `(T, ∑ w i u i + λ h)`, and `logBounds` the pairs
`(T, x)` with `F T ≤ exp x`. Unfolded, with `w = 𝒱.weight` and `λ = 𝒱.massCoeff`, it says: if
`T.mass ≤ exp h` and `(T, u i) ∈ (𝒱.valuedPoint i).localLogBounds F.logBounds` for all `i`, then
`F T ≤ exp (∑ i, w i * u i + λ * h)`.

For a scalar `T = z` with all `|z|_i ≠ 0` one has `F T = 1`, the bound `u i = log |z|_i` is implied
(`scalar_isAsympRestriction`), and the hypothesis on `w` and `λ` comes back.

For tensors take `K = ℚ`, one prime `p`, `|z| = exp (-s ord_p z)` and `λ = s / log p`. Let
`T = A + p ^ k B` have its legs at the points `y`, with `F A ≤ a`, `F B ≤ b` and `0 < a ≤ b`. A sum
of two terms costs the factor `2 ^ ρ`, `ρ = F.ghzRate y` (`classOf_sum_isAsympRestriction`), so
the bound `u = ρ log 2 + max (log a) (log b - s k)` is implied. For `s = log (b / a) / k` we get
`F T ≤ 2 ^ ρ a (b / a) ^ (h / (k log p))`, nearly `2 ^ ρ a` if `h` is small against `k log p`.
For an `m × m` matrix with legs at the distance one, `ρ = 1`, `a = rank A` and `b = m` serve. There
`F T ≤ rank T` (`comap_fourLegs_le`), so the minors in the head give a bound of this kind. The
content lies in legs at more points, where `F` is no rank and there are no minors to take. Let `A`
arise from the three wires along the sides of a triangle, by integer matrices with any entries at
each corner; then `a = 2 ^ perimeter` serves, which depends on the shape. Step 3 draws a matrix with
labelled rows and columns as a tensor with legs along two sides of a thin triangle, and its value
depends on the labels (`Gaussian.ProductFormula.Rank`). -/
def GeodesicFunctional.ObeysLiouville (F : GeodesicFunctional (𝓞 K)) : Prop :=
  ∀ 𝒱 : WeightedValuedPoints K, F.adelicLogBounds 𝒱 ≤ F.logBounds

/-- **Minimal geodesic functionals obey Liouville's inequality.** Let the distances of `F` come
from a norm on the plane, and let no functional with the same distances lie strictly below `F`. Take
finitely many non-archimedean absolute values `i` with weights `w i` and the error term `λ` of the
product formula (`WeightedValuedPoints`). Then `log (F T) ≤ ∑ w i u i + λ h` for each tensor `T`
whose coefficients have houses of sum at most `exp h`, and all reals `u i` such that the log bound
`u i` for `T` at `i` follows (`≼`) from bounds that `F` obeys (`ObeysLiouville`). -/
theorem Functional.IsMinimal.obeysLiouville {F : GeodesicFunctional (𝓞 K)} (hF : F.IsMinimal) :
    F.ObeysLiouville := by
  -- `Segments` and `ExactMetric` give some `H` that obeys the adelic log bounds made from the
  -- values of `F` and has the distances of `F`.
  intro 𝒱
  obtain ⟨H, below, normed⟩ := F.isLong_adelicLogBounds.exists_dist_eq F.wire_mem_adelicLogBounds
  let G : GeodesicFunctional (𝓞 K) := { F with toFunctional := H, dist_eq_norm_sub := normed }
  have same : H.dist = F.dist := funext₂ fun p q => by rw [normed, F.dist_eq_norm_sub]
  -- `H` exceeds `F` by at most the power `λ` of the mass.
  have excess {a : TensorClass (𝓞 K) Plane} {h} (mass_le : a.mass ≤ exp h) :
      H a ≤ F a * exp (𝒱.massCoeff * h) := by
    refine le_mul_exp_of_forall_lt_exp (F.nonneg a) fun x lt => ?_
    rw [add_comm]
    have adelic : (a, x + 𝒱.massCoeff * h) ∈ F.adelicLogBounds 𝒱 :=
      𝒱.add_massCoeff_mul_mem_adelicLogBounds lt.le mass_le
    exact (below adelic :)
  -- By minimality it suffices to show `H ≤ F`. Dilating by `n` raises the values to the power `n`
  -- and keeps the mass, so the excess disappears on taking roots (the tensor power trick).
  suffices le : ⇑H ≤ F.toFunctional from fun q hq => (hF.le_of_le same le q.1).trans (below hq)
  intro a
  let h := log a.mass
  refine le_of_forall_pow_le_pow_mul_exp (c := 𝒱.massCoeff * h) (d := 0) (F.nonneg a)
    fun (n : ℕ) pos => ?_
  calc H a ^ n ≤ H.comap ((n : ℝ) • id) a := by
        simpa using G.rpow_le_comap_smul id a (Nat.one_le_cast.2 pos)
    _ ≤ F.comap ((n : ℝ) • id) a * exp (𝒱.massCoeff * h) := excess (by simp [h, le_exp_log])
    _ = _ := by simp [hF.isHomogeneous.comap_smul id a (Nat.cast_pos.2 pos)]

/-- **A geodesic functional that obeys Liouville's inequality.** Over the integers `𝓞 K` of every
number field, with the house as norm, there is a geodesic functional `F` with
`F.norm (t, 1) = 1 + t ^ 2 + o(t ^ 2)` as `t → 0` (`IsCurved`), whose values are raised to the power
`t` when the plane is dilated by `t > 0` (`IsHomogeneous`), and which obeys Liouville's inequality
(`ObeysLiouville`). Used in `Gaussian.ProductFormula.Rank`. -/
theorem exists_obeysLiouville (K : Type) [Field K] [NumberField K] :
    ∃ F : GeodesicFunctional (𝓞 K), F.IsCurved ∧ F.IsHomogeneous ∧ F.ObeysLiouville :=
  have ⟨F, curved, minimal⟩ := (PlaneNet.hasNonTreeFunctional K).exists_isCurved_isMinimal
  ⟨F, curved, minimal.isHomogeneous, minimal.obeysLiouville⟩

end Tensor
