import New.Model.Adelic.Lattices.BuiltFrom
import New.Model.Gaussian.Model.Rotation

/-!
# Adelic models

This file defines adelic models, the goal of step 4 and the setting of the height inequalities of
steps 6 to 8: filtrations modulo `p` are lifted to such a model, and its degree bounds their
heights.

A Gaussian model over a field (`GaussianModel`) is a module `W` whose subspaces have a real
dimension, `dim W = 1`, with a filtration `F(x)` for each profile `x` (`PartitionProfile`). The
sample space is a product of finite sets, indexed by *sites* `n`; real *coefficients* `ξₙ`, almost
all zero, give a profile that plays a Gaussian variable `X = ∑ ξₙ Xₙ`, and local permutations
(`LocalPerm`, which involve finitely many sites) move it. The member `F(x)_b`, a *step*, plays the
event `{X ≥ b}`, and dimension plays probability. The definable subspaces are obtained from steps by
direct sums, images and kernels. An adelic model over a number field `K` (`AdelicModel`) adds
lattices at every prime and a height `η` on the definable subspaces, from which a degree `deg S` of
`S ⊆ W` and a height `-∫ deg y_a da` of filtrations `y` are derived (`AdelicModel.boxDeg 0`,
`AdelicModel.height`, in `Degree.SlopeInequality`). Existence is proved in `Adelic.Main`, whose head
has the plan of the folder. Later steps use four facts. Their bounded errors are harmless although
`dim W = 1`: step 6 takes sequences `y k` of filtrations and divides jumps and degrees by `k!`.
* `deg` is bounded above (`bddAbove_boxDeg`), so in the limit heights of filtrations are not
  negative, like heights of points.
* `deg U + deg V ≤ deg (U + V) + deg (U ∩ V) + 1` for definable `U`, `V`, also with local terms: the
  case of the row `r = (1)` with `l = 0`, `b = 0` of `slope_inequality_row` (`Adelic.LocalPairing`).
* The height of a filtration interpolated on `ℙ¹` is bounded (`Pencil.Capacity`, `Pencil.Law`).
* Modulo a prime the `F(x)` form a Gaussian model over `𝔽̄_p` (`Adelic.Reduction`).
-/

open NumberField IsDedekindDomain ValuedModule RankModule Discrete

noncomputable section

variable (K : Type) [Field K] [NumberField K]

/-- A Gaussian model over a number field, with thin tails, equivariant lattices at every prime and
an invariant height on the definable subspaces. It imitates a Hermitian vector bundle over `𝓞 K`
with its Arakelov degree, but no archimedean norm on `W` is part of the data; houses of matrix
entries replace it (`boxDeg`). For `W = K ^ N`, with all quantities divided by `N`, the lattices
would be the `S ∩ 𝓞_𝔭 ^ N` and `η` the logarithm of Schmidt's height; a line through coprime
`(a, b)` in `ℚ ^ 2` has degree `-log (max |a| |b|) / 2` up to a constant. The theorem is that such
data exist on a module that carries the filtrations `F(x)`.

The height that `Degree.Existence` constructs is not negative and at most `log 2` on each step
`F(x)_b` (the price of a step in `Builds`). No field keeps these bounds, as nothing later needs
them. Step 6 divides degrees by `k! → ∞`, so a fixed filtration with definable steps, such as
`F(x)`, has height zero in the limit whatever the finite values of `η` are
(`lipschitzHeight_point`), and so have its conditional projections `𝓘(Z)`, the points of random
variables `Z` (`lipschitzHeight_info`). Upper bounds for heights start there and move by the slope
inequality and `capacity_bound`. Large heights come from matrices whose entries grow with `k`. -/
structure AdelicModel extends GaussianModel K where
  /-- The steps generate the model: the definable subspaces are dense among all subspaces, for the
  distance `dim (S + T) - dim (S ∩ T)`. Properties of steps then extend by continuity. -/
  dense ι [Fintype ι] : Dense {A : M.Sub ι | IsDefinableFrom toGaussianModel.steps A}
  /-- The tails are thin: moving the jumps of `F(x)` outside `[-r, r]` to the nearer end moves
  `F(x)` by an exponentially small distance. The constants are not sharp; they come from Chernoff's
  bound (`GaussianLogVolume.dist_truncate_sq_le`). Step 6(b) uses it to replace filtrations by ones
  with bounded jumps, as the pencil laws need (`dist_info_truncate_le`). -/
  dist_truncate_sq_le x (r : NNReal) : dist (filtration x) ((filtration x).truncate r) ^ 2 ≤
    Real.exp (2 ^ 17 * ‖filtration x‖ ^ 2 + 5 - r)
  /-- The lattices at the primes. -/
  lattices : GlobalLattices toGaussianModel
  /-- Let `ξ`, `η` be finitely supported families of real coefficients (this `η` is not the height),
  and let `V ζ c = lat F(ζ)_c 1` be the lattice of a step modulo `π`. Then
  `V ξ a ∩ V η b ≤ V (ξ + η) (a + b) ≤ V ξ a + V η b`; `Set.uIcc V V'` is the interval from `V ⊓ V'`
  to `V ⊔ V'`. For events, `X ≥ a` and `Y ≥ b` give `X + Y ≥ a + b`, which in turn forces `X ≥ a` or
  `Y ≥ b`. The two inclusions characterise the sum of two filtrations, so the reduction modulo a
  prime is again additive in the coefficients (`AdelicModel.fibre`). -/
  lattice_step_mem_uIcc : ∀ 𝔭 ξ η a b,
    letI V ζ c := (lattices 𝔭).lattice ((filtration (.ofCoeffs ζ)).step c) 1
    V (ξ + η) (a + b) ∈ Set.uIcc (V ξ a) (V η b)
  /-- The height of a definable subspace `A ⊆ W ^ ι`. It imitates the logarithm of Schmidt's height:
  for `W = ℚ` the picture is the log covolume of `A ∩ ℤ ^ ι`. Only the three laws below are kept,
  none on renaming or selecting coordinates, as degrees use `η` only in the differences
  `η (A ∩ ker p) - η A` within one `W ^ ι` (`Presentation.deg`). An element of `Definable`
  (`Lattices.BuiltFrom`) is such an `A` bundled with `ι`; `A.directSum B` is `A ⊕ B`, and
  `A.infKer p` is `A ∩ ker p`. -/
  η : toGaussianModel.Definable → ℝ
  /-- The height adds over direct sums. -/
  η_add : ∀ A B, η (A.directSum B) = η A + η B
  /-- The equations `p x = 0` raise the height by at most the size of `p` less its index, read
  modulo `π ^ n` at the primes of any finite set `s` (`GlobalLattices.index`). This law excludes
  `η = 0`. Over `ℚ` let `A ⊆ W ^ 2` be the image of `W` under a coprime column `(a, b)`, `a ≠ 0`.
  The row `(1 0)` has size `log 2` and kernel zero on `A`, and its values on integral points are
  divisible by `a`. So `η A` is at least the height of `0 ⊆ W ^ 2` plus `log |a| - log 2`. -/
  η_infKer_add_le : ∀ (A : toGaussianModel.Definable) {κ} [Fintype κ] (p : Matrix κ A.ι (𝓞 K)) s n,
    η (A.infKer p) + lattices.index s n p A.sub ≤ η A + p.hadamardSize
  /-- The height is invariant under local permutations. Invariance comes from averaging over the
  finite groups of local permutations on finitely many sites; it is not claimed for rotations, and
  later steps do not need it. Step 6 uses it to show that conditional projections do not raise
  heights (`lipschitzHeight_condProj_le`). -/
  η_smul : ∀ (g : LocalPerm) A, η (g • A) = η A
