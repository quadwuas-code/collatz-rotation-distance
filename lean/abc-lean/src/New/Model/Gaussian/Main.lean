import New.Model.Gaussian.Model.OfLogVolume
import New.Model.Gaussian.ProductFormula.InvariantMean

/-!
# The Gaussian model and its local log volumes

This is the main file of step 3 of the overview, *Gaussian model*. A *Gaussian model*
(`GaussianModel`) is a module whose subspaces have a real dimension, with a filtration `F(x)` for
each of a family of Gaussian variables `X`; the member `F(x)_b`, a *step* of the filtration, plays
the event `{X ≥ b}`. The model is made from numbers alone: a function `J` of matrices over a number
field `K`, a kind of log determinant, with the rules of a log volume. The chain, with the file for
each link:

1. A functional on tensors in the plane (step 2) gives sizes of partitions spread over the plane
   (`Layout`),
2. hence sizes of matrices with labels (`Rank.MatrixLayout`),
3. and in the limit a real-valued rank `N` (`Rank.Existence`).
4. A mean of slopes as `t → 0`, for labels times `t` and varying `N`, is the log volume `J`
   (`ProductFormula.MeanSlope`).
5. There are lattices whose log volumes are the values of `J` (`LogVolume.Realization`).
6. Limits of lattices are subspaces (`Model.Steps`), and these generate the model
   (`Model.OfLogVolume`).

From step 2 the folder needs this (`Geodesic.Basic`, `Geodesic.Main`): a real function `F` of
tensors with legs at points of a normed plane, multiplicative under Kronecker products, monotone,
log-convex in the positions, equal to `m ^ ‖p - q‖` on the `m × m` identity with legs at `p`, `q`,
homogeneous under dilations, for a curved norm, and subject
to Liouville's inequality (`exists_obeysLiouville`). There are two results. The theorem below gives
`J` with local versions `Δ 𝔭 ≤ J` at the primes, and bounds the weighted sum of the losses
`J - Δ 𝔭`, as the product formula bounds `∑ ord_𝔭 a log N𝔭`. `GaussianLogVolume.model` turns `J`
into a model; so every number field has one, which is stated as part of `AdelicModel.nonempty`. The
module comes from the values of `J` over `K`, with no form over `𝓞 K` that could be localised.
This is why each prime gets its own log volume `Δ 𝔭`, from which step 4 (`Adelic`) makes the
lattices at `𝔭`; the bound for the losses is what ties the primes together.

`J` and `Δ 𝔭` are functions of surjective matrices with columns `vᵢ` labelled by `(xᵢ, βᵢ)`, a name
`xᵢ` for a Gaussian variable `Xᵢ` and a real shift. Without the `xᵢ` the picture is this: `J` is the
maximum of `∑ i ∈ I, βᵢ` over the nonzero maximal minors `v_I`, and `Δ 𝔭` is that of
`∑ i ∈ I, βᵢ - ord_𝔭 (det v_I)`. For the `I` that gives `J` one has `J - Δ 𝔭 ≤ ord_𝔭 (det v_I)`. So
`∑ (log N𝔭 / [K : ℚ]) (J - Δ 𝔭)` is at most the log of the house of `det v_I` (product formula), so
at most `∑ j, log ∑ i, house (v j i)` (Hadamard). Thus `J` belongs to the trivial valuation of `K`
and is homogeneous in the labels, while `Δ 𝔭` is not. With the `xᵢ`, the value of `J` on the row
`(1 1)` plays `E max (X₁ + β₁, X₂ + β₂)`. The profiles are what produces subspaces, which play the
events `{X ≥ b}`; steps 5 and 6 read digits of random integers through them. `J` is constructed as a
mean of slopes at `t = 0` of real-valued ranks of `v` with the labels multiplied by `t`, as
`∑ σᵢ ^ t = #rows + t ∑ log σᵢ + ⋯` for the singular values of a surjective real matrix.

Why tensors in the plane? `N` must be invariant under permutations of the sample space that involve
finitely many sites, convex in the labels, and Gaussian on one entry. True Gaussian variables fail
the first demand (see `GaussianModel`). Here a name `x` is a chain of partitions of the samples,
indexed by a real parameter, and the chain is laid out along a segment. The tensor of a matrix sees
only these partitions, so a permutation merely renames the samples, and invariance is free
(`stageSize_smul`). The parameter is an affine function on the segment, so log-convexity in the
positions gives convexity in the labels (`eventually_mean_le`), which forces the inclusions that
make `F(x)` additive (`Model.Steps`). The curvature `‖(t, 1)‖ = 1 + t² + o(t²)` of the norm gives
the exponent `(s - t)² / 2` of a Gaussian (`tendsto_netRate`). Invariance under rotations comes
last, from a mean (`RankFamily.rotate`).

## Reading order

Start from `Profile` (the labels). First strand: `Layout`, `LogVolume.Basic`, `Rank`, then
`Spreading` and `ProductFormula` (Liouville's inequality bounds what ranks, then log volumes, lose
at the primes). Second strand, without the plane: `LogVolume.Realization` and `Model`.

## Glossary

* `PartitionProfile` (profile): sites `n` carry independent uniform symbols, and after a local
  permutation (`LocalPerm`, a permutation of the samples that involves finitely many sites) the
  partition with the parameter `t` remembers the symbols with `t ≤ ξ n`. It stands for a Gaussian
  variable `∑ ξ n X n` with the coefficients `ξ n` and the variance `siteVariance ξ`.
* `Symmetry.rotation`, `copy`: the sites split into two copies of themselves; `a x ⊕ b x` has
  `a x` on the first and `b x` on the second, so variances add. A rotation is a map `x ↦ a x ⊕ b x`
  with `a, b ≥ 0` and `a ^ 2 + b ^ 2 = 1` (`UnitPair`); the copies of `x` are `x ⊕ 0` and `0 ⊕ x`.
  `Symmetry`: the monoid generated by local permutations and rotations.
* Label of a row or column: a profile `x` and a real shift `β`, for the variable `X + β`.
* `frame`: the labels with one local permutation, a real vector space with coordinates `(ξ, β)`.
* `Layout`: a partition of a finite sample set at each point of the plane, trivial outside a
  compact set. With weights on the samples, each finite set of points carries a tensor, and
  `Layout.size` is the supremum of the values of a geodesic functional on these tensors.
* `ValuedPoint`: a non-archimedean absolute value `≤ 1` on a ring, such as `exp (-t ord_𝔭)`; not a
  point of the plane. `LocalFunctional` (in `Rank.MatrixLayout`): a functional for it, below `F`,
  with the rates of `F`.
* `ghzRateOn`, the rate `V(S)`: an index with `m` values known exactly on `S` has size `m ^ V(S)`.
* `GaussianRank`: a Sylvester rank function on matrices with labelled rows and columns, convex in
  the labels, and on the matrix `(1)` with both labels in one frame the Laplace transform of a
  Gaussian.
* `stageSize`: the size of a matrix whose weighted rows and columns are drawn, with the partitions
  of their profiles, on two sides of a thin triangle (`Stage`). `profileRank`: the ultralimit of
  such sizes for ever thinner triangles and shorter edges, a Gaussian rank.
* `dilationSlope`: `(N(t) - ρ) / t`, for the rank `N(t)` of a matrix with `ρ` rows labelled zero and
  column labels times `t`. `meanDilationSlope`: a generalised limit as `t → 0`, for varying ranks.
* `ConvexLogVolume` (convex log volume): a function of surjective matrices with labelled columns
  that obeys the rules of the log volume of the lattice `∑ vᵢ π ^ (-βᵢ) U(xᵢ)`, over a valuation
  ring with real powers of a uniformiser `π`, is convex in the labels and is invariant under the
  symmetries; `pairLogVolume` is its value on the row `(1 1)`. `GaussianLogVolume`: one that is also
  homogeneous, with bounds for the upper and the lower tail.
* `ConvexLogVolume.placeModule`: lattices `U(x, β)` that play `π ^ (-β) U(x)`, with the base
  lattice `o = U(0, 0)` and an action of the symmetries, whose log volumes are the values of a
  convex log volume.
* `stepLattice`: the limit, modulo `π ^ n o`, of `o ∩ U(c x, c β)` as `c → ∞`; it stands for the
  step `F(x)_(-β)`, the event `{X + β ≥ 0}`.
* `GaussianModel`: a rank module of dimension one with an equivariant filtration `F(x)` for each
  profile, additive in the coefficients, with a fixed scale; it imitates an isonormal Gaussian
  process.
* *Definable* subspaces (`IsDefinableFrom G.steps`): those obtained from the steps `F(x)_b` by sums,
  intersections, images and preimages; a model is generated if they are dense.
* *Product inequality*: the bound for the losses of ranks at the primes (`ProductFormula.Rank`);
  for log volumes it is called *Hadamard's bound*.
* `RankFamily`: a scale `t`, a Gaussian rank `N` over `K` and ranks `N_𝔭 ≤ N` at the primes.
  `LocalLogVolumeFamily`: the conclusion of the theorem below. The *loss* at `𝔭` is `N - N_𝔭` for
  ranks and `J - Δ 𝔭` for log volumes.

Letters: `x` profile, `ξ` coefficients, `α`, `β` shifts, `N` rank, `t` scale, `V` rate, `λ` the
coefficient in Liouville's bound. In the first strand `F` and `G` are functionals on tensors; in the
second `G` is a model and `F(x)`, always with a profile, its filtration.
-/

namespace Gaussian

open RankFamily in
/-- **Global and local log volumes.** Over every number field `K` there are a Gaussian log volume
`J` on matrices over `K` and, for each prime `𝔭` of `𝓞 K`, a convex log volume `Δ 𝔭` on matrices
over the ring of all algebraic integers, with these properties (`LocalLogVolumeFamily`, defined in
`ProductFormula.Defs`).
* For `a ∈ 𝔭 ^ e` the value of `Δ 𝔭` on the row `(a 1)` with the labels `(0, 0)`, `(0, -e)` is `-e`,
  that of the second column alone (`HasOrderGE`). In terms of lattices, `a o ≤ π ^ e o` for the
  base lattice `o` and the uniformiser `π` of `ConvexLogVolume.placeModule`.
* For every labelled matrix `v` that is surjective over `𝓞 K` and every finite set of primes,
  `0 ≤ ∑ (log N𝔭 / [K : ℚ]) (J - Δ 𝔭) ≤ ∑ j, log ∑ i, house (v j i)`. In particular `Δ 𝔭 ≤ J`.

The `Δ 𝔭` are defined over all algebraic integers so that `o / π o` becomes a module over the
algebraic closure of `𝔽_p`, for `𝔭` over `p` (`AdelicModel.fibre`). The Gaussian model of step 3 is
`GaussianLogVolume.model` of this `J`. -/
theorem LocalLogVolumeFamily.nonempty (K : Type) [Field K] [NumberField K] :
    Nonempty (LocalLogVolumeFamily K) := by
  -- A family has a scale `t`, a Gaussian rank `N` over `K` and ranks `N_𝔭` at the primes. For a
  -- generalised limit `μ` over the families, along `t → 0`, that respects Hadamard's bound, put
  -- `J = μ ((N(t) - #rows) / t)` and `Δ 𝔭 = μ ((N_𝔭(t) - #rows) / t)`.
  obtain ⟨μ, hμ, invariant, hadamard⟩ := exists_isGeneralizedLimit_weightedLoss_le K
  -- The rotation of a family rotates each of its ranks, so their mean slopes are convex log
  -- volumes.
  let J := gaussianMeanSlope hμ invariant
  let Δ 𝔭 := meanDilationSlope (·.rankAt 𝔭) hμ invariant fun _ _ => rfl
  -- The orders hold for each family, so they hold in the mean.
  refine ⟨{
    J with
    Δ
    hasOrderGE 𝔭 e a mem := congrArg μ (funext (·.hasOrderGE 𝔭 e a mem))
    sum_loss_mem_Icc P _ _ _ _ v hv p := ?_ }⟩
  -- The weighted sum of the `J - Δ 𝔭` is the mean of the weighted loss, as `μ` is linear.
  have mean_eq : μ (weightedLoss P v p) = ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm *
      (J.vol (v.mapAlgebraMap K) p - (Δ 𝔭).vol (v.mapAlgebraMap _) p) := by
    simp [weightedLoss, J, Δ, gaussianMeanSlope, meanDilationSlope]
  have nonneg : 0 ≤ μ (weightedLoss P v p) :=
    hμ.le_apply (boundedAtFilter_weightedLoss p hv) (.of_forall (weightedLoss_nonneg p))
  exact mean_eq ▸ ⟨nonneg, hadamard P hv p⟩

end Gaussian
