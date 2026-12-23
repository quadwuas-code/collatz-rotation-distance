import Lib.NumberField.House.RowNorm
import Lib.NumberField.Prime.Weight
import New.Model.Gaussian.Rank.DilationSlope

/-!
# Ranks and log volumes at the primes: definitions

The folder `ProductFormula` is the arithmetic part of step 3 of the overview (Gaussian model). It
proves a matrix analogue of `∑ w_𝔭 ord_𝔭 a ≤ log (house a)`, the inequality that the product formula
gives for a nonzero integer `a` of a number field `K`, where `w_𝔭 = log #(𝓞 K / 𝔭) / [K : ℚ]`. Read
`Defs` (the structures `RankFamily` and `LocalLogVolumeFamily`), `MeanSlope` (means of slopes of
ranks are log volumes), `LocalFunctional` (Liouville's inequality of step 2, split over the primes),
`Rank` (the inequality for ranks, with a fixed error: `RankFamily.frequently_weightedLoss_le`, the
main theorem of the folder) and `InvariantMean` (a mean that removes the error).

Columns of matrices carry labels `(x, β)`, which name `X + β` for the centred Gaussian variable `X`
of the profile `x` and a real shift `β`. `LocalLogVolumeFamily` is the conclusion of the main
theorem of step 3 (`LocalLogVolumeFamily.nonempty`, in `Gaussian.Main`): some function `J` with the
rules of a log volume has local terms `Δ_𝔭` such that, on matrices `v` that are surjective over
`𝓞 K`, `Δ_𝔭 ≤ J` and Hadamard's bound `∑ w_𝔭 (J - Δ_𝔭)(v) ≤ ∑ j, log ∑ i, house (v j i)` holds for
all finite sets of primes. `J` and `Δ_𝔭` are means of slopes at `t = 0` of real-valued ranks
(`GaussianRank`). The rank `N(t)`, with row labels zero and column labels multiplied by `t`,
imitates the sum of the `t`-th powers of the singular values. A `RankFamily`, a device of the proof,
is one scale `t`, one rank `N` and ranks `N_𝔭 ≤ N` for the absolute values `exp (-t ord_𝔭)`. The
mean runs over all such families.
-/

open Real Topology NumberField IsDedekindDomain Discrete ValuedModule Tensor
open scoped House

noncomputable section

namespace Gaussian

variable {K : Type} [Field K]

variable (K) in
/-- A family of ranks: a scale `t ≥ 0`, a Gaussian rank `N` (`GaussianRank`) over `K`, and for each
prime `𝔭` a Gaussian rank `N_𝔭` over the ring of all algebraic integers. On matrices over `𝓞 K` it
lies below `N`, and at the scale `t` it sees the order at `𝔭`. The second condition is stated for
the slope `(N_𝔭(t) - #rows) / t` (`dilationSlope`), so it concerns `N_𝔭(t)` if `t > 0`. Example: for
`a ≠ 0` in `𝓞 K` and `t > 0` the `1 × 1` matrix `(a)` with labels zero has `N = 1` and
`N_𝔭 ≤ exp (-t ord_𝔭 a)`. Hadamard's bound is no field, as it holds for one matrix at a time: for a
given matrix `ProductFormula.Rank` produces a family that nearly obeys it, and
`ProductFormula.InvariantMean` averages over all families. -/
@[ext] structure RankFamily : Type 1 where
  /-- The scale `t`, at which a uniformiser counts as `exp (-t)`. -/
  scale : NNReal
  /-- The rank over `K`. -/
  rank : GaussianRank K
  /-- The rank at a prime. It is defined over all algebraic integers, as the local log volumes
  are. -/
  rankAt (𝔭 : HeightOneSpectrum (𝓞 K)) : GaussianRank (𝓞 (AlgebraicClosure K))
  /-- Members of `𝔭 ^ e` have order at least `e` (`HasOrderGE`): at the scale `t` the row `(a 1)`
  with the labels `(0, 0)`, `(0, -e)` has the same slope as its second column alone, so the column
  `a` adds nothing. For `t > 0` both have the rank `exp (-t e)`, and this bounds the rank of
  `(a)`. -/
  hasOrderGE (𝔭) (e : ℕ) : ∀ a ∈ 𝔭.asIdeal ^ e,
    ((rankAt 𝔭).dilationSlope scale).HasOrderGE (algebraMap _ _ a) e
  /-- `N_𝔭 ≤ N` on integral matrices. On the left `mapAlgebraMap` maps the entries to the ring of
  all algebraic integers. -/
  rank_le {ρ κ : Type} [Fintype ρ] [Fintype κ] (𝔭 b a) (v : Matrix ρ κ (𝓞 K)) :
    (rankAt 𝔭).rank b a (v.mapAlgebraMap _) ≤ rank.rank b a (v.mapAlgebraMap K)

open GaussianRank in
/-- The family in which all ranks first rotate the profiles, by `x ↦ a₀ x ⊕ a₁ x` with `a₀, a₁ ≥ 0`
and `a₀² + a₁² = 1`; the scale is kept. A mean over families that is invariant under these maps
gives log volumes that are invariant under rotations, as `ConvexLogVolume` demands. -/
def RankFamily.rotate (a : UnitPair) (i : RankFamily K) : RankFamily K where
  scale := i.scale
  rank := i.rank.rotate a
  rankAt 𝔭 := (i.rankAt 𝔭).rotate a
  hasOrderGE 𝔭 e x mem := by
    have order := i.hasOrderGE 𝔭 e x mem
    simp only [LogVolume.HasOrderGE, dilationSlope_rotate] at order ⊢
    convert order <;> simp [funext_iff, Prod.zero_eq_mk]
  rank_le 𝔭 _ _ := i.rank_le 𝔭 _ _

/-- Rotations of families commute. So one mean is invariant under all of them, by the fixed point
theorem of Markov and Kakutani (`ProductFormula.InvariantMean`). -/
theorem RankFamily.rotate_comm (a b) : (rotate (K := K) a).Commute (rotate b) := fun i =>
  RankFamily.ext rfl (i.rank.rotate_comm b a) (funext (i.rankAt · |>.rotate_comm b a))

namespace RankFamily

variable (K) in
/-- The filter on families of ranks (`RankFamily`) along which the scale tends to `0` from above,
not uniformly in the rank. A property holds eventually if for each rank `N` over `K` there is an
`ε > 0` such that it holds for all families with the rank `N` and a scale `0 < t < ε`. So it holds
frequently if, for some `N`, it holds for families with the rank `N` and arbitrarily small scales.
The bound may depend on `N` because the slope of each rank is homogeneous only in the limit `t → 0`
(`gaussianMeanSlope`). The log volumes are generalised limits along this filter. -/
def smallScaleFilter : Filter (RankFamily K) :=
  (Filter.curry ⊤ (𝓝[>] 0)).comap fun i => (i.rank, i.scale)

variable [NumberField K] {ρ κ : Type} [Fintype ρ] [Fintype κ] (𝔭 : HeightOneSpectrum (𝓞 K))
  (P : Finset (HeightOneSpectrum (𝓞 K))) (v : Matrix ρ κ (𝓞 K)) (p : κ → Label)

omit [NumberField K] in
/-- The local slope of an integral matrix is at most its slope over `K`. -/
theorem dilationSlope_le (i : RankFamily K) :
    (i.rankAt 𝔭).dilationSlope i.scale (v.mapAlgebraMap _) p ≤
      i.rank.dilationSlope i.scale (v.mapAlgebraMap K) p :=
  div_le_div_of_nonneg_right (sub_le_sub_right (i.rank_le ..) _) i.scale.2

/-- The weighted loss of slope at the primes of `P`, as a function of the family of ranks. The
columns of the integral matrix `v` carry labels `p` (a profile and a real shift each). A family
consists of a number `t ≥ 0`, a rank `N` over `K` and ranks `N_𝔭` at the primes; `N(t)` is the rank
of `v` after multiplying the labels by `t`. The number is `∑ 𝔭 ∈ P, w_𝔭 (N(t) - N_𝔭(t)) / t ≥ 0`,
written with differences of two quotients `dilationSlope`. Its generalised limit for `t → 0` is the
sum `∑ w_𝔭 (J - Δ 𝔭)` of the differences of the global and local log volumes
(`LocalLogVolumeFamily`). Example: for `v = (a)`, `a ≠ 0`, with the label zero and a family with
`N_𝔭 = exp (-t ord_𝔭 a)` it is `∑ w_𝔭 (1 - exp (-t ord_𝔭 a)) / t`, which is at most `log (house a)`
by the product formula. -/
def weightedLoss : RankFamily K → ℝ := ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm •
  ((fun i => i.rank.dilationSlope i.scale (v.mapAlgebraMap K) p) - fun i =>
    (i.rankAt 𝔭).dilationSlope i.scale (v.mapAlgebraMap _) p)

end RankFamily

variable (K) in
/-- **Local log volumes.** A Gaussian log volume `J = vol` (`GaussianLogVolume`) with a convex log
volume (`ConvexLogVolume`) `Δ 𝔭` over all algebraic integers for each prime, such that, on matrices
`v` that are surjective over `𝓞 K`, `Δ 𝔭 ≤ J` and `∑ w_𝔭 (J - Δ 𝔭) ≤ ∑ j, log ∑ i, house (v j i)`
for all finite sets of primes. It imitates the decomposition of a height into local heights;
`J - Δ 𝔭` is the *loss* at `𝔭`. For profiles zero the picture is
`Δ 𝔭 = max (∑ i ∈ I, βᵢ - ord_𝔭 (det v_I))` over the nonzero maximal minors `v_I`, and `J` is the
same without `ord_𝔭`.

Example: take `a ≠ 0`, a finite set `P` of primes, `R ≥ ord_𝔭 a` for `𝔭 ∈ P`, and the row `(a 1)`
with the labels `(0, 0)`, `(0, -R)`, `R ≥ 0`. Then `J = max (0, -R) = 0`, and `Δ 𝔭 ≤ -ord_𝔭 a` by
`hasOrderGE`. So the bound gives `∑ w_𝔭 ord_𝔭 a ≤ log (house a + 1)`, and powers of `a` remove the
`1`. Lattices realise `Δ 𝔭` (`ConvexLogVolume.placeModule`), with a base lattice `o` and a
uniformiser `π`. All algebraic integers act, so that `o / π o` becomes a module over the algebraic
closure of `𝔽_p` (`AdelicModel.fibre`); the construction chooses extensions of `ord_𝔭` to them
(`exists_valuedPoint_val_eq_exp_ord`). -/
structure LocalLogVolumeFamily [NumberField K] extends GaussianLogVolume K where
  /-- The convex log volume at a prime. -/
  Δ (𝔭 : HeightOneSpectrum (𝓞 K)) : ConvexLogVolume (𝓞 (AlgebraicClosure K))
  /-- For `a ∈ 𝔭 ^ e` the row `(a 1)` with the labels `(0, 0)`, `(0, -e)` has the same log volume as
  its second column alone, namely `-e`. In terms of lattices, `a o + π ^ e o` has the log volume of
  `π ^ e o`, so `a o ≤ π ^ e o`. It is not claimed that `a o = π ^ (ord_𝔭 a) o`. An `a` prime to `𝔭`
  still acts invertibly on `o / π ^ n o`, which `𝔭 ^ n` kills, and Hadamard's bound limits how much
  smaller `a o` can be, summed over the primes. -/
  hasOrderGE : ∀ 𝔭 (e : ℕ), ∀ a ∈ 𝔭.asIdeal ^ e, (Δ 𝔭).HasOrderGE (algebraMap _ _ a) e
  /-- For matrices that are surjective over `𝓞 K` and finite sets of primes, the weighted sum of the
  losses lies between zero and Hadamard's bound `∑ j, log ∑ i, house (v j i)`; the inner sum is the
  mass of the row `j`, as the house is the norm. For one prime the lower bound says `Δ 𝔭 ≤ J`. In
  `Δ 𝔭` the map `mapAlgebraMap` sends the entries to the ring of all algebraic integers. -/
  sum_loss_mem_Icc : ∀ (P : Finset _) {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ (𝓞 K)},
    v.mulVec.Surjective → ∀ p,
    ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * (vol (v.mapAlgebraMap K) p - (Δ 𝔭).vol (v.mapAlgebraMap _) p) ∈
      Set.Icc 0 (∑ j, log (mass (v j)))

end Gaussian

