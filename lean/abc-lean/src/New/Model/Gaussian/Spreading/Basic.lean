import New.Model.Geodesic.Main
import New.Model.Gaussian.Layout.Sums

/-!
# Liouville's bound and spreading

This folder prepares the last part of step 3 (Gaussian model), where ranks lose at the primes at
most Hadamard's bound. A tensor over the integers `𝓞 K` of a number field with the house `‖·‖` is
`∑ μ(ω) ⊗_q e([ω]_q)`, for coefficients `μ` on finitely many samples and partitions at finitely many
points `q` of the plane (`WeightedSamples`); the factor at `q` is a leg. For the geodesic functional
`F` (`GeodesicFunctional`) the unit tensor of `m` terms on `S` has the value `m ^ V(S)`. Liouville's
inequality of step 2 is `log (F T) ≤ P = ∑ w i u i + λ log ∑ ‖μ‖`, with local bounds `u i`, weights
`w i` of sum one and a number `λ ≥ 0` tied to them by the product formula (`adelicLogBounds`,
`WeightedValuedPoints`). Its last term counts the terms of the tensor, and Hadamard's bound does
not. Example: the `N × N` identity with legs at two points at distance `d` has
`log (F T) = d log N`, but with `u i = d log N` the bound is `P = (d + λ) log N`. The remedy is to
enlarge the left side. Copy each leg to its translates by a compact set `k` with `V(k) = λ`. For
homogeneous `F` rates add, so the log size becomes `(d + λ) log N`, and `Main` finds a `k` for which
the inequality survives (main theorem `exists_spreadSizeLE`), and `Triangle` shows this gain for
blocks of Kronecker powers. Why there is room: the vector of `m` ones at one point has size one and
the bound `λ log m`, so it may be spread to any `k` with `V(k) ≤ λ`; the theorem is that one `k`
with `V(k) = λ` serves all tensors. Read `Basic`, `Main` and `Triangle`. The files `TightSets`,
`CutTightSet`, `Contraction` serve only `SpreadSizeLE.exists_update` (a set of rate below `λ` takes
one more point) and can be skipped at first.

To spread (`spread`) is to copy the leg at each point `q` of a finite set `Q` to `q + k q` and to
drop the other legs. The size of the result is the supremum of `F` over the tensors on finite sets
of points (`Layout.size`), and `SpreadSizeLE` says that `P` still bounds its log. This file proves
three facts about it.
* It holds for `k = 0` if `F` obeys Liouville's inequality (`spreadSizeLE_zero`).
* For homogeneous `F` it forces `V(k q) ≤ λ` for `q ∈ Q` (`SpreadSizeLE.ghzRateOn_le`).
* It passes to limits of the sets (`isClosed_spreadSizeLE`).
-/

open Finset Tensor Real Classical TopologicalSpace Gaussian Layout NumberField
open Fintype (card)

noncomputable section

namespace Tensor

/-! ### Spreading -/

namespace Partitions

variable {Θ : Type} {κ : Partitions Plane Θ} {Q : Finset Plane} {k : Plane → NonemptyCompacts Plane}

variable (Q k) in
/-- The union of the sets `q + k q` for `q ∈ Q`, and for `q = 0` to make it nonempty. -/
abbrev _root_.Tensor.spreadSupport : NonemptyCompacts Plane :=
  (insert 0 Q).sup' (insert_nonempty ..) fun q => {q} + k q

variable (κ Q k) in
/-- The spreading of the partitions at the points of a finite set `Q` by compact sets `k q`: the
partition at `p` is the common refinement of the `κ q` with `q ∈ Q` and `p ∈ q + k q`. So the leg at
`q ∈ Q` is copied to all points of `q + k q`, and the legs outside `Q` are dropped. For `k q = {a}`
this is the translate by `a`; a vector of `m` ones at `q` becomes the unit tensor of `m` terms on
`q + k q`. The support does not depend on `κ`. -/
def spread : Layout Θ where
  support := spreadSupport Q k
  partitionAt p := ⟨fun s t => ∀ q : Q, p ∈ {q.1} + k q → κ q s t, fun _ _ _ => Setoid.refl' ..,
    fun h q hq => Setoid.symm' _ (h q hq), fun h h' q hq => Setoid.trans' _ (h q hq) (h' q hq)⟩
  partitionAt_of_notMem hp _ _ q hq :=
    absurd (le_sup' (fun q => {q} + k q) (mem_insert_of_mem q.2) hq) hp

@[simp] theorem partitionAt_spread {p : Plane} {s t : Θ} :
    (κ.spread Q k).partitionAt p s t ↔ ∀ q : Q, p ∈ {q.1} + k q → κ q s t := .rfl

/-- A copy `p ∈ q + k q` of the leg at `q ∈ Q` has a partition at least as fine as this leg. -/
theorem spread_le {p q} (hq : q ∈ Q) (hp : p ∈ {q} + k q) : (κ.spread Q k).partitionAt p ≤ κ q :=
  fun _ _ known => known ⟨q, hq⟩ hp

/-- Spreading more legs to larger sets does not lower the size. -/
theorem size_spread_mono {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
    {μ : Θ → 𝓞 K} [Fintype Θ] {Q' k'} (hQ : Q ⊆ Q') (hk : ∀ q ∈ Q, k q ≤ k' q) :
    (κ.spread Q k).size F μ ≤ (κ.spread Q' k').size F μ :=
  size_le_of_partitionAt F fun _ _ _ known q hq =>
    spread_le (hQ q.2) (add_le_add_right (hk q q.2) _ hq) known

/-- **Convexity.** The size of a spread tensor is convex in the sets `k q`, for Minkowski means. -/
theorem convexOn_size_spread {K : Type} [Field K] [NumberField K] (F : GeodesicFunctional (𝓞 K))
    (μ : Θ → 𝓞 K) [Fintype Θ] : ConvexOn ℝ .univ fun k => (κ.spread Q k).size F μ := by
  -- A copy in `q + (θ k q + θ' k' q)` is the mean of a copy in `q + k q` and one in `q + k' q`.
  refine convexOn_size F fun k k' θ θ' add_eq p s t known q hq => ?_
  obtain ⟨x, hx, x', hx', eq⟩ : ∃ x ∈ k q, ∃ x' ∈ k' q, θ • x + θ' • x' = p - q := by
    simpa [NonemptyCompacts.mem_smul_add_smul] using hq
  have centre : θ • (q + x) + θ' • (q + x') = p := by
    linear_combination (norm := module) add_eq • q.1 + eq
  exact mean_le centre (spread_le q.2 (by simpa)) (spread_le q.2 (by simpa)) known

end Partitions

/-! ### Log bounds

The right sides `P` of Liouville's inequality `log (F T) ≤ P` are the adelic log bounds made from
the values of `F` (`Functional.adelicLogBounds`): `P = ∑ w i u i + λ h`, where the mass `∑ ‖μ‖` of
the coefficients of `T` is at most `exp h`, and the bound `u i` for `T` is implied at the valued
point `i`. For a scalar `a` with all `|a|_i ≠ 0` one may take `u i = log |a|_i` and
`h = log ‖a‖`. -/

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
  {𝒱 : WeightedValuedPoints K}

namespace WeightedValuedPoints

/-- The vector of `m` ones at the point `q` has the log bound `λ log m`: its value is at most one,
and its mass is `m`. -/
theorem single_mem_adelicLogBounds (U : Type) [Fintype U] (q : Plane) :
    (classOf (.single U q) 1, 𝒱.massCoeff * log (card U)) ∈ F.adelicLogBounds 𝒱 := by
  have free : (classOf (.single U q) 1, 0) ∈ F.logBounds :=
    F.isAsympMonotone.le_exp (single_isAsympRestriction_scalar_one (by simp) q) (by simp)
  simpa using! 𝒱.add_massCoeff_mul_mem_adelicLogBounds free (mass_one_le U)

end WeightedValuedPoints

end Tensor

namespace Gaussian.Layout

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
  {𝒱 : WeightedValuedPoints K} {Q : Finset Plane} {k : Plane → NonemptyCompacts Plane} {q : Plane}

variable (F 𝒱 Q k) in
/-- Liouville's bound survives spreading by the sets `k q`: if a tensor has the log bound `P`, then
its legs at the points `q ∈ Q`, each copied to `q + k q`, have log size at most `P`. -/
def SpreadSizeLE : Prop :=
  ∀ (T : WeightedSamples (𝓞 K) Plane) P,
    (classOf T.partitions T.weight, P) ∈ F.adelicLogBounds 𝒱 →
      (T.partitions.spread Q k).size F T.weight ≤ exp P

/-- If `F` obeys Liouville's inequality, the bound holds for the sets `k q = {0}`. -/
theorem spreadSizeLE_zero (hF : F.ObeysLiouville) : SpreadSizeLE F 𝒱 Q 0 := by
  -- The tensor simulates all parts of the layout.
  refine fun T _ price => ciSup_le fun _ => .trans (F.isAsympMonotone.monotone ?_) (hF 𝒱 price :)
  exact IsSimulatedBy.of_le fun p _ _ known =>
    Partitions.restrict_apply.2 fun _ q same => (by simpa using same : p = q) ▸ known

/-- **Upper bound for the rate.** For homogeneous `F`, sets `k q`, `q ∈ Q`, that keep Liouville's
bound have rate at most `λ`. Test the bound on the vector `(1, 1)` at `q`: spread, it has size
`2 ^ V(k q)`, and its log bound is `λ log 2`. -/
theorem SpreadSizeLE.ghzRateOn_le [F.IsHomogeneous] (keeps : SpreadSizeLE F 𝒱 Q k) (hq : q ∈ Q) :
    F.ghzRateOn (k q) ≤ 𝒱.massCoeff := by
  have le := calc exp (F.ghzRateOn ({q} + k q) * log (card Bool))
    _ ≤ ((Partitions.single Bool q).spread Q k).size F 1 :=
        exp_le_size F fun _ mem _ _ known => by simpa using Partitions.spread_le hq mem known
    _ ≤ exp (𝒱.massCoeff * log (card Bool)) :=
        keeps ⟨.single Bool q, 1⟩ _ (𝒱.single_mem_adelicLogBounds ..)
  simpa [log_pos] using le

/-- The families `k` of sets for which Liouville's bound survives spreading (`SpreadSizeLE`) form a
closed set, for pointwise convergence in the Hausdorff distance. -/
theorem isClosed_spreadSizeLE : IsClosed {k | SpreadSizeLE F 𝒱 Q k} := by
  -- The size of a spread tensor is monotone and convex in the sets `k q`, `q ∈ Q`, so continuous.
  have continuous (T : WeightedSamples (𝓞 K) Plane) :
      Continuous fun k => (T.partitions.spread Q k).size F T.weight :=
    NonemptyCompacts.continuous_pi_of_convexOn Q.finite_toSet (fun _ => size_nonneg ..)
      (fun _ _ => Partitions.size_spread_mono subset_rfl) (Partitions.convexOn_size_spread ..)
  simp only [SpreadSizeLE, Set.ofPred_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact isClosed_le (continuous _) continuous_const

end Gaussian.Layout
