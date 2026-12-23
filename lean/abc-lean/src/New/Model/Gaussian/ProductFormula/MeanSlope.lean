import New.Model.Gaussian.ProductFormula.Defs
import New.Model.Gaussian.Rank.Tails
import Lib.Analysis.RealVariable.FilterMean

/-!
# Means of dilation slopes are log volumes

This file makes log volumes (analogues of log determinants) from real-valued ranks
of matrices over a field `K` or a commutative ring `O`. A column carries a label `(x, β)`: a profile
`x` names a centred Gaussian variable `X` of variance `Q`, and `β` is a real shift. A Gaussian rank
is a real-valued Sylvester rank of labelled matrices, convex in the labels. Its value `N(t)` for row
labels zero and column labels times `t` imitates the sum of the `t`-th powers of singular values,
so the dilation slope `(N(t) - #rows) / t` imitates a log determinant as `t → 0⁺`. One rank is not
enough: it need not be invariant under rotations `X ↦ a X + b X'` (`X'` an independent copy,
`a, b ≥ 0`, `a² + b² = 1`), and at a prime it is made for `exp (-t ord_𝔭)`, anew for each `t`. So
slopes are averaged over families of a scale `t` and ranks (`RankFamily`), by a Banach-type limit
`μ`.

Main results: for rotation invariant `μ` and ranks that rotate with the family, the mean slope is a
convex log volume (`meanDilationSlope`), and for the ranks over `K` it is also homogeneous with tail
bounds (`gaussianMeanSlope`): the laws of ranks give inequalities for slopes, and `μ` is linear and
monotone on bounded functions. `ProductFormula.InvariantMean` finds such a `μ`, and `Gaussian.Main`
applies both constructions to it.
-/

open Matrix Filter Topology Discrete PartitionProfile ValuedModule

noncomputable section

namespace Gaussian.RankFamily

open GaussianRank

variable {K O : Type} [Field K] [CommRing O] (N : RankFamily K → GaussianRank O)
  {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}

/-- If `f N t` tends to the same `l` as `t → 0⁺` for all ranks `N`, then its value at the rank and
the scale of a family tends to `l` along `smallScaleFilter`. -/
theorem tendsto_of_forall_rank {α} {l : Filter α} {f : GaussianRank K → NNReal → α}
    (h : ∀ N, Tendsto (f N) (𝓝[>] 0) l) :
    Tendsto (fun i => f i.rank i.scale) (smallScaleFilter K) l :=
  (Tendsto.curry (.of_forall h)).comp tendsto_comap

/-- The scale `t` of a family of ranks tends to zero from above along `smallScaleFilter`. -/
theorem tendsto_scale : Tendsto scale (smallScaleFilter K) (𝓝[>] 0) :=
  tendsto_of_forall_rank fun _ => tendsto_id

/-- Along `smallScaleFilter` the scale eventually lies in `(0, 1]`. -/
theorem eventually_scale_mem_Ioc : ∀ᶠ i in smallScaleFilter K, i.scale ∈ Set.Ioc 0 1 :=
  tendsto_scale.eventually (Ioc_mem_nhdsGT one_pos)

/-- For a surjective matrix with given labels, the dilation slope of `N i` at the scale of `i` is a
bounded function of the family `i` along `smallScaleFilter`: for scales in `(0, 1]` the bounds of
`dilationSlope_mem_Icc` do not depend on the rank. -/
theorem boundedAtFilter_dilationSlope ⦃ρ κ : Type⦄ [Fintype ρ] [Fintype κ] ⦃v : Matrix ρ κ O⦄
    (hv : v.mulVec.Surjective) (p) :
    (smallScaleFilter K).BoundedAtFilter fun i => (N i).dilationSlope i.scale v p := by
  obtain ⟨g, a, rfl⟩ := exists_frames p
  exact (eventually_scale_mem_Ioc.mono fun i => (N i).dilationSlope_mem_Icc g a hv).boundedAtFilter

variable (hμ : (smallScaleFilter K).IsGeneralizedLimit μ)
  (invariant : ∀ a f, (smallScaleFilter K).BoundedAtFilter f → μ (f ∘ rotate a) = μ f)

/-- **Means of slopes are convex log volumes.** Each family of ranks `i`, of scale `t`, gives a
Gaussian rank `N i` and so the number `((N i)(t) - #rows) / t` (`dilationSlope`). The mean dilation
slope `J` applies the linear functional `μ` to this function of `i`; it replaces the derivative at
`t = 0`, which makes no sense if the rank varies with `t`. Here `μ` is a generalised limit along
`smallScaleFilter` (the scale tends to `0⁺` for each rank over `K`; the standing hypothesis `hμ`),
invariant on bounded functions under the rotations `RankFamily.rotate a` of families (the standing
hypothesis `invariant`), and `N i` rotates with the family `i`: the rank of the rotated family is
the rotated rank (`rotates`). In its uses `N i` is the rank of `i` over `K` or at a prime. The data
is the field `vol`, for a matrix `v` with column labels `p`. Each rule comes from a law of ranks, as
`μ` is linear, is monotone on bounded functions and extends limits.
* `J` is a log volume, as each slope is one.
* On the identity `J = ∑ β`, as `(∑ exp (t β + t² Q / 2) - #rows) / t → ∑ β` (`rank_zero_one`).
* `J` is invariant under local permutations, the permutations of the sample space that involve
  finitely many coordinates (`dilationSlope_localPerm_smul`), and under rotations of profiles
  on surjective matrices (`dilationSlope_rotate` and the invariance of `μ`).
* `J` is convex in the linear coordinates `frames g` of the labels (the coefficients of `X` in
  independent variables, and the shift) on surjective matrices: `convexOn_dilationSlope`. -/
def meanDilationSlope (rotates : ∀ a i, N (rotate a i) = (N i).rotate a) : ConvexLogVolume O where
  vol _ _ _ _ v p := μ fun i => (N i).dilationSlope i.scale v p
  mul_mul_le L v θ p p' respects card_eq hv hLvθ :=
    hμ.mono (boundedAtFilter_dilationSlope N hLvθ _) (boundedAtFilter_dilationSlope N hv _)
      (.of_forall fun i => ((N i).dilationSlope _).mul_mul_le L θ respects card_eq hv hLvθ)
  add_le u v' p p' hv hv' :=
    have bounded := boundedAtFilter_dilationSlope N
    (map_add ..).ge.trans <| hμ.mono ((bounded hv _).add (bounded hv' _))
      (bounded (mulVec_surjective_fromBlocks_zero₂₁ hv hv') _)
      (.of_forall fun i => ((N i).dilationSlope _).add_le u p p' hv hv')
  fromBlocks_eq p p' := by simp [LogVolume.fromBlocks_eq, ← map_add, Pi.add_def]
  one p := by
    -- The slopes tend to the sum of the shifts, the derivative at zero of a sum of Laplace
    -- transforms.
    obtain ⟨g, a, rfl⟩ := exists_frames p
    have small : Tendsto (·.scale : RankFamily K → ℝ) (smallScaleFilter K) (𝓝[>] 0) :=
      .comp (NNReal.map_coe_nhdsGT 0).le tendsto_scale
    exact hμ.apply_eq_of_tendsto <| ((tendsto_slope_sum_laplace a).comp small).congr fun i => by
      simp [dilationSlope, ← frames_smul, rank_zero_one, NNReal.smul_def]
  invariant g _ _ _ _ v hv := by
    -- Local permutations fix each slope and rotations fix the mean; they generate the symmetries.
    let r (p) (i : RankFamily K) := (N i).dilationSlope i.scale v p
    have renamed (g : LocalPerm) (p) : μ (r (g • p)) = μ (r p) :=
      congrArg μ (funext fun i => (N i).dilationSlope_localPerm_smul ..)
    refine g.induction_on renamed (fun a p => ?_) fun _ g' left right p =>
      (left (g' • p)).trans (right p)
    have slopes : r (Symmetry.rotation a • p) = r p ∘ rotate a := by
      ext i
      simp only [r, Function.comp, rotates, dilationSlope_rotate]
      rfl
    exact (congrArg μ slopes).trans (invariant _ _ (boundedAtFilter_dilationSlope N hv p))
  convexOn hv g := hμ.convexOn (fun _ => boundedAtFilter_dilationSlope N hv _)
    fun i => (N i).convexOn_dilationSlope _ _ g

/-- **The mean slope over `K` is a Gaussian log volume.** Let `μ` be a generalised limit along
`smallScaleFilter`, invariant on bounded functions under rotations of families. Then the mean `J`
of the dilation slopes of the ranks over `K` is a Gaussian log volume (`GaussianLogVolume`): it is a
convex log volume with the following three properties. Here `J.pairLogVolume (x, β) h`, the value on
the row `(1 1)` with the labels `(x, β)`, `(0, h)`, stands for `E max (X + β, h)`.
* `J v (c • p) = c J v p` for `c > 0` and surjective `v`, as each rank is homogeneous in the limit
  (`tendsto_dilationSlope_smul_sub`);
* `J.pairLogVolume (x, β) 0 ≤ exp (β + Q / 2)`, a bound of Chernoff's type for the upper tail,
  by `pairLogVolume_le`;
* `exp (-5) ≤ J.pairLogVolume (x, 1) 0 - J.pairLogVolume (x, 1) (-5)` for the variance `Q = 12`, by
  `le_pairLogVolume_sub`; this lower bound for the lower tail shows that `X` is not zero, and its
  numerals are not sharp. -/
def gaussianMeanSlope : GaussianLogVolume K :=
  have bounded := boundedAtFilter_dilationSlope rank (bordered_mulVec_surjective 1)
  { meanDilationSlope rank hμ invariant fun _ _ => rfl with
    homogeneous hv c pos p := by
      -- For each rank the failure of homogeneity tends to zero.
      refine .trans ?_ (map_smul μ (c : ℝ) _)
      refine sub_eq_zero.1 ((map_sub ..).symm.trans ?_)
      exact hμ.apply_eq_of_tendsto
        (tendsto_of_forall_rank (·.tendsto_dilationSlope_smul_sub p hv pos))
    pairLogVolume_zero_le g a := by
      refine (hμ.mono (bounded _) (const_boundedAtFilter ..) ?_).trans_eq (hμ.map_const _)
      filter_upwards [eventually_scale_mem_Ioc] with i hi
      simpa using! i.rank.pairLogVolume_le g a 0 hi
    le_pairLogVolume_sub g ξ variance := by
      refine (hμ.le_apply ((bounded _).sub (bounded _)) ?_).trans_eq (map_sub ..)
      exact eventually_scale_mem_Ioc.mono fun i => i.rank.le_pairLogVolume_sub g variance }

end Gaussian.RankFamily
