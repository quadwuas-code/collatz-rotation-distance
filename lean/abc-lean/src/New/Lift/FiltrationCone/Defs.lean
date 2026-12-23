import New.Model.Adelic.Main
import New.ModP.ParabolicBundle.HNFiltration.Basic

/-!
# The filtration cone

This folder, in step 6 (Lift) of the overview, builds the space in which digit filtrations are
lifted to a number field `F`. A point is a bounded sequence of real filtrations of the module `W` of
an adelic model, two sequences being identified if their distance tends to zero along a nonprincipal
ultrafilter on `ℕ` (`Ultrapower`, in `Lib.CatZero.Ultralimit`; `∔` and `⟪·, ·⟫` are defined in
`Lib.CatZero.Basic`). Limits are taken because the laws of single
filtrations hold only up to bounded errors, which vanish after division by a scale `k! → ∞`. Read
`Defs` (this file; the definition `FiltrationCone` is at the end), `GenericReduction` (the main
theorem: reduction modulo large primes is isometric), `CenteredPoints` (orthogonality of independent
points, nearest lifts) and `LocalPairing` (reduction and the local term at one fixed prime).

The picture is `W = Fⁿ`, with dimension divided by `n`. A filtration is a flag with real jumps. In a
basis adapted to two flags the sum `x ∔ y` (twice the midpoint of the CAT(0) metric) adds the jumps,
and `⟪x, y⟫` is the mean of their products. If `1_S` has the jump `1` on `S` and `0` on `W / S`,
then `⟪1_S, 1_T⟫ = dim (S ∩ T)`, and `1_S ∔ 1_T` has `2` on `S ∩ T` and `1` on `(S + T) / (S ∩ T)`.
The sum is not associative (take three lines in a plane), and negatives are not unique.

The objects placed in the cone come later: information points in `CenteredPoints`, digit
points in `DigitPoint.Basic`, the height in `Height.Lipschitz`. The head of `FullNorm.Main` has the
argument of the part, what it takes from the adelic model and what steps 7 and 8 take from it; read
it first.

The main lemma of this file (`isIntegralApproximation_fibre_hnFiltration`) computes
Harder–Narasimhan fibres in the cone from any integer approximation of the weights.

## Glossary

* The cone is written `A` (in some files `X` or `G`, and the field `L`); `A.M` is the module `W`.
  The standing letters of the part are listed in `FullNorm.Main`.
* *HN fibre* `(hnFiltration ν ξ).fibre s`: put points `ξ i` of the cone as parabolic weights at
  marked points `ν i` of `ℙ¹(F)` and take the value at `s` of the Harder–Narasimhan filtration,
  again a point of the cone. For two marked points it is `ξ 0 ∔ ξ 1` (`hnFiltration_fin_two`).
  The special fibre `A.fibre v`, the model reduced at a prime, is another thing.
* *local permutation* (`LocalPerm`): the sample space is a product of finite sets indexed by
  *sites*, with the uniform law; a local permutation permutes the patterns on finitely many sites
  and keeps the other coordinates. It acts on
  the cone, and a point *depends only on* `Z` (`DependsOnVar`) if those that fix `Z` fix it.
* *information point* `𝓘(Z)` (`info`): the point of a random variable `Z` on finitely many sites
  (`DependsOnFinite`), of squared norm its entropy.
* *centered* (`IsCentered`): the model comes with *given filtrations*, one for each partition
  profile (real coefficients on finitely many sites, moved by a local permutation), which play
  Gaussian variables of mean zero (jumps of both signs); `𝓘(Z)` plays one of
  variance the entropy. A centered point is a limit of points made from these by multiples and HN
  fibres off the marked points. A filtration with one jump `c ≠ 0` is not centered.
* *stage* (`Stage`): an exponent `k` with a prime of degree one; limits are `lim_k lim_P`.
* *reduction at a generic prime* (`reduce`): the isometric embedding into the ultralimit over stages
  of the cones of filtrations modulo the primes; `HeightOneSpectrum.red` reduces at one fixed prime.
* *nearest lift*: the centered point whose reduction is nearest to a given limit.
* *local pairing* `β` (`LocalPairing`): the term of one prime in the product formula for heights.
-/

open Filter ParabolicBundle CatZeroCone
open scoped NNReal

noncomputable section

/-! ### Scales -/

instance (k : ℕ) : NeZero k.factorial := ⟨k.factorial_ne_zero⟩

theorem NNReal.factorial_pos (k : ℕ) : 0 < (k.factorial : ℝ≥0) := NeZero.pos _

/-- At the `k`-th term of a sequence weights are multiplied and heights are divided by the scale
`k!`; a given positive integer divides almost all of these. The scales tend to infinity along the
nonprincipal ultrafilter on `ℕ` that defines the ultralimits. -/
theorem tendsto_factorial_hyperfilter :
    Tendsto (fun k : ℕ => (k.factorial : ℝ)) (hyperfilter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop).mono_left Nat.hyperfilter_le_atTop

/-! ### Limits of filtrations as weights -/

namespace ParabolicBundle

open RealFiltration (IsIntegralApproximation)

variable {K : Type} [Field K] {M : RankModule K}

/-- The whole ultrapower of filtrations may serve as the space of parabolic weights (`WeightCone`):
a point `lim z_k` is approximated by filtrations with integer jumps near `k! z_k`. -/
instance : WeightCone K M (Ultrapower M.Filtration) where
  scale k := k.factorial
  scale_pos := NNReal.factorial_pos
  tendsto_scale := tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop
  toUltralimit := id
  isConeEmbedding_toUltralimit := ⟨fun _ _ => rfl⟩

variable [Infinite K]

/-- Let `ω` be a limit of filtrations `ω_k` of the trivial bundle on `ℙ¹` by subbundles. By
definition `ω.fibre s` is the point of the space of weights nearest to the limit of the values
`ω_k(s)`. If this space is the whole ultrapower, it is that limit. -/
theorem LimitBundleFiltration.fibre_eq_limitFibre
    (ω : LimitBundleFiltration (Ultrapower M.Filtration)) (s : OnePoint K) :
    ω.fibre s = ω.limitFibre s :=
  LimitBundleFiltration.fibre_eq_of_limitFibre_eq rfl

/-- If the space of weights is the whole ultralimit, every fibre has the norm of `ω`, since the
value `ω_k(s)` has the jumps and ranks of `ω_k`. -/
theorem LimitBundleFiltration.norm_fibre
    (ω : LimitBundleFiltration (Ultrapower M.Filtration)) (s : OnePoint K) : ‖ω.fibre s‖ = ‖ω‖ := by
  rw [fibre_eq_limitFibre, norm_limitFibre]

/-- **Harder–Narasimhan fibres of limits.** Let `w i k` be filtrations with integer jumps that,
divided by `k!`, tend to `ξ i` (`IsIntegralApproximation`). Place them at the points `ν i`. Then
the values at `s` of their Harder–Narasimhan filtrations approximate `(hnFiltration ν ξ).fibre s` in
the same way. -/
theorem isIntegralApproximation_fibre_hnFiltration {ι : Type} [Fintype ι] (ν : ι ↪ OnePoint K) (s)
    {ξ : ι → Ultrapower M.Filtration} {w R : ι → _}
    (h : ∀ i, IsIntegralApproximation (·.factorial) (ξ i) (w i) (R i)) :
    IsIntegralApproximation (·.factorial) ((hnFiltration ν ξ).fibre s)
      (fun k => (harderNarasimhanFiltration ν (w · k)).fibre s) (∑ i, R i ·) := by
  rw [LimitBundleFiltration.fibre_eq_limitFibre]
  exact isIntegralApproximation_limitFibre ν s (z := ξ) h

end ParabolicBundle

/-! ### The cone -/

variable {F : Type} [Field F] [NumberField F]

variable (F) in
/-- **The filtration cone.** This is a synonym of `AdelicModel`, with no further field: a module `W`
whose subspaces have a dimension and lattices at all primes, and the definable ones a degree that
imitates Arakelov's, acted on by local permutations of a sample space.
It is there to be coerced to a type: for `A : FiltrationCone F`,
`x : A` is a point of the CAT(0) cone of ultralimits of real filtrations of `W`, while `A.height`
and `A.fibre` are those of the model. Digit points, their heights and their reductions modulo primes
live in it. In the proof of the Castelnuovo–Severi inequality it plays the divisor classes on the
square of a curve. -/
structure FiltrationCone extends AdelicModel F

/-- The points of the cone: bounded sequences of filtrations of `W`, up to distance tending to zero.
-/
instance : CoeSort (FiltrationCone F) (Type 1) := ⟨(Ultrapower ·.M.Filtration)⟩

