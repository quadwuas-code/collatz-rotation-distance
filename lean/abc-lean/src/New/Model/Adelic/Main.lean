import New.Model.Adelic.Lattices.Hadamard
import New.Model.Adelic.Degree.Existence

/-!
# Existence of adelic models

This file proves the main theorem of step 4 of the overview (*Adelic model*): every number
field `K` has an adelic model (`AdelicModel.nonempty`; the definition is in `Adelic.Defs`). This is
a Gaussian model `W`, a module with filtrations that imitate Gaussian variables, together with
lattices at every prime and a height `η` on the definable subspaces, like the logarithm of Schmidt's
height. No archimedean norm is given; Hadamard's inequality for integral matrices takes its place.
From `η` comes an analogue `boxDeg` of the Arakelov degree, with a slope inequality. It is bounded
above for given radii (`bddAbove_boxDeg`), so in the limit of step 6 heights of filtrations are
not negative.

The argument. Step 3 gives a log volume `J` of matrices with labelled columns, which defines `W`
(`GaussianLogVolume.model`), and local log volumes `Δ 𝔭`. At a matrix that is surjective over `𝓞 K`
one has `Δ 𝔭 ≤ J`, and the weighted sum of the `J - Δ 𝔭` is at most the sum of the logarithms of the
masses of its rows (`LocalLogVolumeFamily.nonempty`). Each `Δ 𝔭` gives the lattices at `𝔭`
(`localLattices`). Each prime needs its own `Δ 𝔭`, as `W` comes with no form over `𝓞 K` to localise.
A height must rise by at most `log 2` when a subspace `F(x)_b` of the given filtrations (a *step*)
is added as a summand, and by at most the size of `p` less its index when equations `p x = 0` are
imposed (`Builds`). The bound shows that these demands are consistent (`hadamardBound`); a theorem
of Hahn–Banach type gives an additive `η`, and averaging makes it invariant
(`exists_invariant_height`). The slope inequality (`slope_inequality`) joins the laws of `η` to the
sum over the primes of a local inequality of the Basics (`pair_indicator_add_index_le`). Applied to
Taylor coefficients it bounds the height of a filtration interpolated on `ℙ¹` (`capacity_bound`; the
interpolation is a fibre of `harderNarasimhanFiltration`, of the Basics).
`New.WittVanishing.DigitHeight.Scales` and `New.Zeta.CastelnuovoSeveri` use the theorem.

Read `Lattices` (integral points, indices, Hadamard's bound), `Defs`, `Degree` (the degree, the
slope inequality, the construction of `η`) and this file. Then come the consequences for any adelic
model that steps 6 to 8 use: `Reduction`, `Adelic.LocalPairing` and `Pencil`. Letters: `K` the
field, `W` the module, `o` its integral points at a prime `𝔭` with uniformiser `π`, `lat S` those of
`S`, `w_𝔭 = log N𝔭 / [K : ℚ]`, `s` a finite set of primes, `l` the logarithms of the radii of a box.
With a number, "step" is a part of the overview; otherwise it is a member of a filtration.

## Glossary

* log volume (`val`) of a lattice: its length relative to `o ^ ι`; `val (π ^ n o ^ ι) = -n |ι|`.
* filtration, step, jump: a decreasing family `x_a`, `a` real, its members, and the `a` where it
  drops.
* Rees lattice of `x`: `Λ = ∑ π ^ (-a) lat x_a`, written `E` in `Place.Pairing`. The code does not
  define it and sees it modulo `π ^ n` (`reesFiltration`, `reesHom`). The pairing `b (y, x)` at
  `𝔭` (`IntegralStructure.pairing`) integrates over `a` the length of `y_a ∩ Λ` relative to
  `lat y_a`, less that of the whole space for `a ≤ 0`.
* mass, size (`Tensor.mass`, `hadamardSize`): the sum `|pⱼ|` of the houses (largest absolute values
  of conjugates) of the entries of a row, and `∑ log (|pⱼ| + 1)`.
* built from, price (`Builds`): add steps of the model as summands, for `log 2` each,
  impose integral equations, for their size less their index, and select coordinates.
* Hadamard's bound: in step 3 the number `∑ log |pⱼ|` that bounds the losses `J - Δ 𝔭`; here its
  consequence `hadamardBound`, that zero is not built from zero at a negative price.
* height: either `η` on subspaces (`AdelicModel.η`), like the logarithm of Schmidt's height, or
  minus the integral over `a` of the degree of the step `y_a` of a filtration, less `deg W` for
  `a ≤ 0` (`AdelicModel.height`).
* degree: in this folder the analogue of the Arakelov degree, derived from `η` (`Presentation.deg`,
  `boxDeg`). The log volume `J` of step 3 enters only through the model, Hadamard's bound and
  the construction of the lattices.
* adelic model (`AdelicModel`): a Gaussian model with lattices and a height on subspaces.
* special fibre (`AdelicModel.fibre`): the Gaussian model over `𝔽̄_p` obtained by reading the
  lattices modulo `π`.
* adelic box (`adelicDeg`): radii together with the Rees lattices of filtrations
  at finitely many primes.
* count defect (`LocalLogVolumeFamily.countDefect`): the number of conditions that a system of
  congruences imposes over `K`, less that at `𝔭`, summed over `𝔭 ∈ s` with the weights `w_𝔭`; it
  comes from the losses `J - Δ 𝔭`.
* pencil, pencil law, disc: see `Pencil.Capacity` and `IsSmallOnDisc`; sizes there are those of
  power series.
-/

open Discrete
open scoped NNReal

variable {K : Type} [Field K] [NumberField K]

variable (K) in
/-- **The adelic model.** Every number field has an adelic model: a Gaussian model that is generated
by its steps, with thin tails, equivariant lattices at all primes that keep the filtrations
additive modulo `π`, and a height on the definable subspaces that adds over direct sums, rises by at
most the size of `p` less its index when equations `p x = 0` are imposed, and is invariant under
local permutations. It is the analogue of a Hermitian vector bundle over `𝓞 K` with its Arakelov
degree. -/
theorem AdelicModel.nonempty : Nonempty (AdelicModel K) := by
  -- A log volume `J` of sums of lattices over `K` gives a Gaussian model.
  obtain ⟨h⟩ := Gaussian.LocalLogVolumeFamily.nonempty K
  let G := h.model
  let c := h.normalizingFactor
  -- The log volumes `Δ 𝔭` give the lattices at the primes. They obey Hadamard's bound, which
  -- gives the height.
  let L : GlobalLattices G := h.localLattices
  obtain ⟨η, price, additive, invariant⟩ := L.exists_invariant_height h.hadamardBound
  -- The lattices of the steps are step lattices, which obey the two inclusions at each depth.
  have steps (𝔭 ζ a) : (L 𝔭).lattice ((G.filtration (.ofCoeffs ζ)).step a) =
      (h.Δ 𝔭).stepLattice (Gaussian.frame 1 (c • ζ, -a)) := by
    simpa [Gaussian.frame, PartitionProfile.ofCoeffs_smul] using!
      congrArg (·.1) (h.localLattices_step 𝔭 (c • .ofCoeffs ζ, -a))
  -- The inequalities for the height are prices.
  exact ⟨{
    toGaussianModel := G
    dense := h.dense_isDefinableFrom
    dist_truncate_sq_le x := h.dist_truncate_sq_le (c • x)
    lattices := L
    lattice_step_mem_uIcc 𝔭 ξ ζ a b := by
      simp only [steps, smul_add, neg_add]
      exact (h.Δ 𝔭).stepLattice_add_mem_uIcc 1 (c • ξ, -a) (c • ζ, -b) 1
    η
    η_add := additive
    η_infKer_add_le A _ _ p s n := by linarith [price _ _ _ (.infKer p s n)]
    η_smul := invariant }⟩
