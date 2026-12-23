import New.Model.Gaussian.ProductFormula.Rank
import New.Model.Gaussian.ProductFormula.MeanSlope

/-!
# Hadamard's bound for an invariant mean of the slopes

This file ends the folder `ProductFormula`, in step 3 of the overview (Gaussian model). It
constructs the mean `μ` by which `Gaussian.Main` defines the log volumes `J` and `Δ_𝔭`. The goal is
`∑ w_𝔭 (J - Δ_𝔭)(v) ≤ H(v)` (`LocalLogVolumeFamily`) for matrices `v` surjective over `𝓞 K`, with
`w_𝔭 = log #(𝓞 K / 𝔭) / [K : ℚ]` and Hadamard's bound `H(v) = ∑ j, log ∑ i, house (v j i)`. The
columns of `v` carry labels, which name Gaussian variables `X + β`. For a Gaussian rank `N` let
`N(t)` be the rank of `v` with the labels multiplied by `t`. The slope `(N(t) - #rows) / t` plays
`log det`, as for `∑ (singular value) ^ t`. A `RankFamily` consists of `t`, `N` and ranks `N_𝔭` at
the primes with `N_𝔭 ≤ N`; the same `t` scales the absolute value `exp (-t ord_𝔭)` that `N_𝔭`
sees. Then `J = μ (slope of N)` and `Δ_𝔭 = μ (slope of N_𝔭)`.

`ProductFormula.Rank` gives families with `t` arbitrarily small and
`∑ w_𝔭 (N - N_𝔭)(t) / t ≤ H + 4`. The family depends on `v`, so `μ` is a generalised limit (a
positive linear extension of `lim`) over all families as `t → 0`. Main result
(`exists_isGeneralizedLimit_weightedLoss_le`): one `μ` obeys the bound without error for all `v` and
finite sets of primes, and is invariant under rotations, as `ConvexLogVolume` demands. The tool is a
theorem of Hahn–Banach and Markov–Kakutani type
(`Filter.exists_isGeneralizedLimit_nonneg_invariant`): if each member of an additive monoid of
functions is frequently at least `-4`, some `μ` is nonnegative on its bounded members, and invariant
under commuting maps that keep the data. The differences of both sides (`slack`) generate such a
monoid by block-diagonal sums (`k` copies of `v` give the error `4 / k`), and rotations commute.
-/

open Finset Real Filter NumberField IsDedekindDomain Discrete Tensor
open scoped House

noncomputable section

namespace Gaussian

open GaussianRank

/-! ### Families of ranks and their loss -/

variable {K ρ κ : Type} [Field K] [Fintype ρ] [Fintype κ]
  {P : Finset (HeightOneSpectrum (𝓞 K))} {v : Matrix ρ κ (𝓞 K)} (p : κ → Label)

namespace RankFamily

/-- Rotating a family (`RankFamily.rotate`) keeps the scale, so it keeps the filter. -/
theorem tendsto_rotate (a) : Tendsto (rotate a) (smallScaleFilter K) (smallScaleFilter K) :=
  tendsto_comap_iff.2 <|
    tendsto_of_forall_rank (f := fun N t => (N.rotate a, t)) fun N _ mem => mem (N.rotate a)

variable [NumberField K]

/-- The loss does not decrease if the set of primes grows. -/
theorem weightedLoss_mono {Q} (subset : P ⊆ Q) : weightedLoss P v p ≤ weightedLoss Q v p :=
  sum_le_sum_of_subset_of_nonneg subset fun 𝔭 _ _ =>
    smul_nonneg 𝔭.normalizedLogNorm_pos.le (sub_nonneg.2 (dilationSlope_le 𝔭 v p))

/-- The loss is nonnegative, as it is zero for the empty set of primes. -/
theorem weightedLoss_nonneg : 0 ≤ weightedLoss P v p := weightedLoss_mono p (empty_subset P)

/-- The loss of a surjective matrix is bounded at small scales, as the slopes are. -/
theorem boundedAtFilter_weightedLoss (hv : v.mulVec.Surjective) :
    (smallScaleFilter K).BoundedAtFilter (weightedLoss P v p) :=
  ((smallScaleFilter K).boundedFilterSubmodule ℝ).sum_mem fun _ _ => Submodule.smul_mem _ _ <|
    (boundedAtFilter_dilationSlope _ (v.mulVec_surjective_map _ hv) p).sub
      (boundedAtFilter_dilationSlope _ (v.mulVec_surjective_map _ hv) p)

/-! ### Hadamard's bound -/

variable (P v) in
/-- The slack of an integral matrix `v` with column labels `p` at a finite set `P` of primes:
Hadamard's bound less the weighted loss (`weightedLoss`). It is a function on families of ranks
(`RankFamily`: a scale, a rank over `K` and ranks at the primes). -/
def slack : RankFamily K → ℝ := (fun _ => ∑ j, log (mass (v j))) - weightedLoss P v p

/-- The slack on rotated families is the slack for the rotated labels. -/
theorem slack_comp_rotate (a) :
    slack P v p ∘ rotate a = slack P v (PartitionProfile.Symmetry.rotation a • p) := by
  ext i
  simp [slack, weightedLoss, rotate, dilationSlope_rotate]

open Classical in
/-- The slack of a block-diagonal sum, at the union of two sets of primes, is at most the sum of the
slacks of the blocks. -/
theorem slack_fromBlocks_le {ρ' κ' : Type} [Fintype ρ'] [Fintype κ'] {v' : Matrix ρ' κ' (𝓞 K)}
    {Q} (p') : slack (P ∪ Q) (.fromBlocks v 0 0 v') (Sum.elim p p') ≤ slack P v p + slack Q v' p' :=
  calc _ = slack (P ∪ Q) v p + slack (P ∪ Q) v' p' := by
        -- Hadamard's bound and the slopes are additive.
        ext i
        simp [slack, mass, house, weightedLoss, Matrix.fromBlocks_map,
          ValuedModule.LogVolume.fromBlocks_eq, mul_sub, mul_add, sum_add_distrib]
        ring
    -- The loss grows with the set of primes.
    _ ≤ _ := add_le_add (sub_le_sub_left (weightedLoss_mono p subset_union_left) _)
        (sub_le_sub_left (weightedLoss_mono p' subset_union_right) _)

/-- The slack of a surjective matrix is at least `-4` on some families with arbitrarily small scales
(`smallScaleFilter`). The error `4` is that of the product inequality,
`frequently_weightedLoss_le`. -/
theorem frequently_le_slack (hv : v.mulVec.Surjective) :
    ∃ᶠ i in smallScaleFilter K, -4 ≤ slack P v p i := by
  -- The product inequality asks for a row and a prime. Add the `1 × 1` identity and any prime.
  classical
  obtain ⟨𝔭⟩ : Nonempty (HeightOneSpectrum (𝓞 K)) := inferInstance
  let one : Matrix Unit Unit (𝓞 K) := 1
  have onto : (Matrix.fromBlocks v 0 0 one).mulVec.Surjective :=
    Matrix.mulVec_surjective_fromBlocks_zero₂₁ hv (⟨·, Matrix.one_mulVec _⟩)
  refine (frequently_weightedLoss_le (P := P ∪ {𝔭}) (p := Sum.elim p 0) onto (by simp)).mono
    fun i bound => ?_
  calc -4 ≤ slack (P ∪ {𝔭}) (.fromBlocks v 0 0 one) (Sum.elim p 0) i :=
        neg_le_sub_iff_le_add.2 bound
    _ ≤ slack P v p i + slack {𝔭} one 0 i := slack_fromBlocks_le p 0 i
    -- For the identity Hadamard's bound is zero.
    _ ≤ _ := by simpa [slack, one] using weightedLoss_nonneg 0 i

/-- A real function `c` on families of ranks is at least the slack of some surjective matrix. -/
inductive DominatesSlack (c : RankFamily K → ℝ) : Prop
  | intro {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ (𝓞 K)) (hv : v.mulVec.Surjective)
    (p P) (le : slack P v p ≤ c)

variable (K) in
/-- **A mean that respects Hadamard's bound.** There is a generalised limit `μ` over the families of
ranks at small scales with two further properties.
* On bounded functions it is invariant under the maps `RankFamily.rotate a`, which make all ranks of
  a family replace each profile `x` by `a₀ x ⊕ a₁ x`, for `a₀, a₁ ≥ 0` with `a₀² + a₁² = 1`.
* The mean of the weighted loss (`weightedLoss`) is at most Hadamard's bound
  `∑ j, log ∑ i, house (v j i)`, for every matrix `v` that is surjective over `𝓞 K`, all column
  labels and all finite sets of primes.

`Gaussian.Main` defines the log volumes `J` and `Δ 𝔭` by this `μ`; for them the mean of the weighted
loss is `∑ 𝔭 ∈ P, w_𝔭 (J - Δ 𝔭)(v)`. -/
theorem exists_isGeneralizedLimit_weightedLoss_le :
    ∃ μ, (smallScaleFilter K).IsGeneralizedLimit μ ∧
    (∀ a f, (smallScaleFilter K).BoundedAtFilter f → μ (f ∘ rotate a) = μ f) ∧
    ∀ P ⦃ρ κ : Type⦄ [Fintype ρ] [Fintype κ] ⦃v : Matrix ρ κ (𝓞 K)⦄, v.mulVec.Surjective → ∀ p,
      μ (weightedLoss P v p) ≤ ∑ j, log (mass (v j)) := by
  -- The functions that dominate a slack form an additive monoid, by block sums. Rotations keep it,
  -- and each member is frequently at least `-4`. So some invariant mean is nonnegative on all
  -- bounded members.
  let C : AddSubmonoid (RankFamily K → ℝ) :=
    { carrier := {c | DominatesSlack c}
      -- Zero is the slack of the empty matrix.
      zero_mem' := ⟨(0 : Matrix Empty Empty _), Function.surjective_to_subsingleton _, 0, ∅,
        by simp [slack, weightedLoss, Pi.le_def]⟩
      add_mem' := by
        rintro c c' ⟨v, hv, p, P, le⟩ ⟨v', hv', p', Q, le'⟩
        exact ⟨_, Matrix.mulVec_surjective_fromBlocks_zero₂₁ hv hv', _, _,
          (slack_fromBlocks_le p p').trans (add_le_add le le')⟩ }
  have kept (a) : ∀ c ∈ C, c ∘ rotate a ∈ C := by
    rintro c ⟨v, hv, p, P, le⟩
    exact ⟨v, hv, _, P, (slack_comp_rotate p a).ge.trans fun i => le _⟩
  have often : ∀ c ∈ C, ∃ᶠ i in smallScaleFilter K, -4 ≤ c i := by
    rintro c ⟨v, hv, p, P, le⟩
    exact (frequently_le_slack p hv).mono fun i => (·.trans (le i))
  obtain ⟨μ, hμ, nonneg, invariant⟩ :=
    Filter.exists_isGeneralizedLimit_nonneg_invariant rotate_comm tendsto_rotate C kept often
  refine ⟨μ, hμ, invariant, fun P _ _ _ _ v hv p => ?_⟩
  -- The slack itself is a bounded member.
  have mean : 0 ≤ μ (slack P v p) := nonneg _ ⟨v, hv, p, P, le_rfl⟩
    ((const_boundedAtFilter ..).sub (boundedAtFilter_weightedLoss p hv))
  rwa [slack, map_sub, hμ.map_const, sub_nonneg] at mean

end RankFamily

end Gaussian
