import New.Lift.Pencil.DiscPairing
import New.Lift.FiltrationCone.LocalPairing
import New.Lift.FiltrationCone.Defs

/-!
# Reduction of limit bundle filtrations at a fixed prime

This file of `New.Lift.Pencil` says what reduction at a fixed prime does to parabolic degrees. Let
`G` be the filtration cone over a number field `F` (`FiltrationCone`, not a group) and `P = 𝔭` a
prime of `F` over `p`, with the residue map `𝓞 F → 𝔽̄_p` and the reduction `P.red` of points; this
`P` is fixed, not the large prime. A *limit bundle filtration* `ω` (`LimitBundleFiltration`) is an
ultralimit of filtrations of a trivial bundle on `ℙ¹` by subbundles. Its degree `deg ω ≥ 0` counts
`d` for steps `𝒪(-d k!)` in the terms `k`, as degrees are divided by the scale `k!` (all numbers are
also divided by the rank of the trivial bundle). A point `z` of
`G`, as a weighted flag at a marked point `s`, has the *local parabolic degree* `con(s, z, ω)`
(`localParabolicDegree`; `con` for contact), the scaled limit of the local
degrees of `Pencil.DiscPairing`. The *parabolic degree* is `∑ con - deg ω` (`parabolicDegree`); it
has a meaning if the degree is finite (`HasFiniteDegree`).

Let `ω` have finite degree and let `ω̄` be its reduction (`redBundleFiltration`). For marked points
with distinct residues the parabolic degree does not drop
(`parabolicDegree_le_redBundleFiltration`). And `con(s, y, ω) + deg ω̄ ≤ B_s(ω, y) + deg ω`
(`localParabolicDegree_add_degree_le`), for a pairing `B_s` that depends only on the residue of `s`
(`discPairing`) and extends the local term `β` of the height at `𝔭`. `Pencil.Conditions` uses the
first result. With the second `FullNorm.Curve` shows, for a curve of jets with small gaps that
loses no degree in reduction, that fibres `x_s` at congruent points have the same `β(·, x_s)`.
-/

open ParabolicBundle LimitBundleFiltration CatZeroCone CatZeroCone.Ultralimit
  NumberField Filter FiltrationCone MetricLatticeHom
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

variable {F : Type} [Field F] [NumberField F] {G : FiltrationCone F}
  (P : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {ι : Type} [Fintype ι]

omit [Fintype ι] in
/-- A family `s` of pairwise distinct points of `𝓞 F ∪ {∞}` (`apart`), as an embedding of its index
set into the projective line over `F`. This is the form in which `parabolicDegree` takes the marked
points that carry the weighted flags. -/
abbrev FiltrationCone.markedPointEmbedding {s : ι → OnePoint (𝓞 F)} (apart : s.Injective) :
    ι ↪ OnePoint F :=
  ⟨_, (Option.map_injective RingOfIntegers.coe_injective).comp apart⟩

omit [NumberField F] [Fintype ι] in
/-- An integer that differs from all points of the family is not marked. -/
theorem FiltrationCone.notMem_range_markedPointEmbedding {s : ι → OnePoint (𝓞 F)}
    (apart : s.Injective) {u : 𝓞 F} (off : ∀ i, s i ≠ u) :
    ↑(u : F) ∉ Set.range (markedPointEmbedding apart) :=
  fun ⟨i, eq⟩ => off i (Option.map_injective RingOfIntegers.coe_injective eq)

namespace IsDedekindDomain.HeightOneSpectrum

/-- The reduction at `P` of a limit bundle filtration on the projective line over `F`: each
subbundle is replaced by the subbundle over `𝔽̄_p` spanned by the reductions of its sections, term
by term in the ultralimit. Its fibres at points of `ℙ¹` lie in `G.LimitFibre P`, the cone of limits
of filtrations modulo `𝔭` (there "fibre" means the special fibre at `𝔭`). -/
def redBundleFiltration (ω : LimitBundleFiltration G) : LimitBundleFiltration (G.LimitFibre P) :=
  mapUltralimit (G.reductionAt P).subbundleHom ω

variable (ω : LimitBundleFiltration G)

/-- Reduction does not change the norm, as it does not change the ranks of subbundles. -/
theorem norm_redBundleFiltration : ‖P.redBundleFiltration ω‖ = ‖ω‖ :=
  (isNormPreservingContraction_mapUltralimit _).map_norm _

/-- The reduction of the constant filtration of fibre `y` is the constant one of fibre `P.red y`. -/
theorem redBundleFiltration_const (y : G) : P.redBundleFiltration (const y) = const (P.red y) := by
  -- Let `u k` represent `y`. The two sides are the limits of the reductions of the constant
  -- filtrations of fibre `u k`, and of the constant filtrations of the reduced fibres.
  let r := G.reductionAt P
  obtain ⟨u, hu⟩ : ∃ u, Represents u y := ⟨_, y.represents_out⟩
  have left := represents_mapUltralimit r.subbundleHom
    (represents_mapUltralimit (Subbundle.const _) hu)
  have right := represents_mapUltralimit (Subbundle.const _) (P.represents_red hu)
  -- These sequences agree step by step.
  exact left.unique right fun _ => RealFiltration.ext fun _ => r.subbundleHom_const _

/-- The inner product of `ω` with the constant filtration of fibre `y` is at most that of their
reductions. -/
theorem inner_const_le_redBundleFiltration (y : G) :
    ⟪ω, const y⟫ ≤ ⟪P.redBundleFiltration ω, const (P.red y)⟫ := by
  rw [← redBundleFiltration_const]
  exact (isNormPreservingContraction_mapUltralimit _).inner_le_inner_map ..

/-- Each fibre of the reduction of `ω` is at least as near to `P.red y` as `ω` is to the constant
filtration `y`. -/
theorem dist_fibre_redBundleFiltration_le (y : G) (s) :
    dist ((P.redBundleFiltration ω).fibre s) (P.red y) ≤ dist ω (const y) := by
  grw [← fibre_const s (P.red y), dist_fibre_le, ← redBundleFiltration_const]
  exact (isNormPreservingContraction_mapUltralimit _).dist_le ..

variable {ω}

/-- **Semicontinuity of the parabolic degree.** Put weighted flags `z w` at marked points `s w`,
integers or `∞`, with distinct residues, and let `ω` have finite degree. Then the reduction `ω̄` has
finite degree, and `∑ con(s w, z w, ω) - deg ω ≤ ∑ con(s̄ w, z̄ w, ω̄) - deg ω̄`. -/
theorem parabolicDegree_le_redBundleFiltration (finite : ω.HasFiniteDegree)
    {s : ι → OnePoint (𝓞 F)} (apart : Function.Injective fun w => (s w).map P.toResidue)
    (z : ι → G) : (P.redBundleFiltration ω).HasFiniteDegree ∧
      parabolicDegree (markedPointEmbedding (.of_comp apart)) z ω ≤
        parabolicDegree ⟨_, apart⟩ (P.red ∘ z) (P.redBundleFiltration ω) := by
  let r := G.reductionAt P
  let ν := markedPointEmbedding (.of_comp apart)
  let x : ι ↪ OnePoint 𝔽̄_[P.p] := ⟨_, apart⟩
  -- Approximate the weights by flags `y w k` with integer jumps, and `ω` by filtrations `ζ k`
  -- whose scaled parabolic degrees have lower bounds `c k` that tend to that of `ω`.
  choose y R model using fun w => WeightCone.exists_isIntegralApproximation (z w)
  obtain ⟨ζ, c, hζ, limit : Tendsto c _ (𝓝 (parabolicDegree ν z ω)), bound⟩ :=
    (le_parabolicDegree_iff_exists_represents ν model).1 ⟨finite, le_rfl⟩
  -- The bounds `c k` hold for the reductions `ζ' k`, which represent `ω̄`, and the reduced flags.
  let ζ' (k) : BundleFiltration (G.fibre P).M := (ζ k).map r.subbundleHom
  have kept (k) : c k ≤
      (ζ' k).parabolicDegree x (y · k |>.map r.subspaceHom) / WeightCone.scale G k := by
    grw [(bound k).2]
    gcongr
    exact r.parabolicDegree_le_parabolicDegree_map (fun _ => rfl) (fun _ => rfl)
      (model · |>.hasIntegerJumps k) (bound k).1
  exact (le_parabolicDegree_iff_exists_represents x fun w => (model w).map _).2
    ⟨ζ', c, represents_mapUltralimit _ hζ, limit,
      fun k => ⟨r.hasFiniteDegreeSteps_map_subbundleHom (bound k).1, kept k⟩⟩

/-! ### The pairing at a disc -/

/-- The pairing `B(ω, ξ)` of limit bundle filtrations at the residue disc of `s`. If `ω`, `ξ` are
the ultralimits of `ω_k`, `ξ_k`, it is the ultralimit of `B₀(ω_k, k! ξ_k) / k!` (`atScales`), where
`B₀` is the pairing `AdelicModel.discPairing` of single filtrations. That pairing is homogeneous in
its first argument only, so the second is scaled, as are parabolic weights in the cone. `B` depends
only on the residue of `s` (`discPairing_congr`), extends the pairing `β` of lattices at the prime
(`discPairing_const`) and bounds local parabolic degrees (`localParabolicDegree_add_degree_le`).
The type `BusemannPairing _ 1` says that `B` obeys the inequalities of the gain
`⟪ω, Ξ ∔ ξ⟫ - ⟪ω, Ξ⟫` at a base point `Ξ`, where `∔`, the sum in the cone, is twice the midpoint.
They give `B(ω, ξ) ≥ ⟪ω, ξ⟫`, and `B(·, ξ) = B(·, ξ')` if `‖ξ‖² + ‖ξ'‖² ≤ 2 B(ξ, ξ')`
(`pair_eq_of_defect_nonpos`). -/
def discPairing (s : 𝓞 F) : BusemannPairing (LimitBundleFiltration G) 1 :=
  (G.discPairing P s).atScales NNReal.factorial_pos

variable {s t : 𝓞 F} {y : G}

/-- The pairing at a residue disc depends only on the residue of the centre. -/
theorem discPairing_congr (congr : P.toResidue s = P.toResidue t) :
    P.discPairing (G := G) t = P.discPairing s := by
  rw [discPairing, G.discPairing_congr P congr, discPairing]

/-- On constant filtrations the pairing at a residue disc is the pairing `β` of lattices at the
prime `𝔭` (`P.pairing`). For the lines through `(1, 0)` and `(1, π ^ (c * k!))` it is `min 1 c`,
times the normalized rank of a line. -/
theorem discPairing_const (η : G) :
    (P.discPairing s).pair (const η) (const y) = P.pairing.pair η y :=
  FiltrationPairing.atScales_mapUltralimit NNReal.factorial_pos (fun _ _ => jetPairing_const ..) η y

/-- **Local parabolic degrees in a residue disc.** If `ω` has finite degree, then
`con(s, y, ω) + deg ω̄ ≤ B_s(ω, y) + deg ω`: the local parabolic degree of `ω` at `s` for the
weighted flag `y` exceeds the pairing of `ω` with the constant filtration `y` at the disc of `s` by
at most the degree lost in reduction. -/
theorem localParabolicDegree_add_degree_le (finite : ω.HasFiniteDegree) :
    localParabolicDegree (s : F) y ω + (P.redBundleFiltration ω).degree ≤
      (P.discPairing s).pair ω (const y) + ω.degree := by
  obtain ⟨ζ, D, hζ, limit, bound⟩ := finite.degreeLE
  obtain ⟨z, R, model⟩ := WeightCone.exists_isIntegralApproximation y
  -- The inequality holds for each term of the approximating sequences.
  let reduced (k) : BundleFiltration (G.fibre P).M :=
    (ζ k).map (G.reductionAt P).subbundleHom
  let pair (k) := (G.discPairing P s).pair (ζ k) ((z k).map (Subbundle.const _))
  have pairs : Tendsto (fun k => pair k / k.factorial) (hyperfilter ℕ)
      (𝓝 ((P.discPairing s).pair ω (const y))) := by
    simpa [WeightCone.scale, NeZero.ne] using!
      FiltrationPairing.tendsto_atScales _ NNReal.factorial_pos hζ (model.map _).represents
  have rigid (k) : (ζ k).localDegree (s : F) (z k) + (reduced k).quotientDegree ≤
      pair k + (ζ k).quotientDegree :=
    G.localDegree_add_quotientDegree_le P _ _ (bound k).1
  have stage (k) : (reduced k).quotientDegree / k.factorial ≤
      D k - ((ζ k).localDegree (s : F) (z k) / k.factorial - pair k / k.factorial) := by
    have bounded : (ζ k).quotientDegree / k.factorial ≤ D k := (bound k).2
    linear_combination rigid k / (k.factorial : ℝ) + bounded
  have bounded : (P.redBundleFiltration ω).DegreeLE
      (ω.degree - (localParabolicDegree (s : F) y ω - (P.discPairing s).pair ω (const y))) :=
    ⟨reduced, _, represents_mapUltralimit _ hζ,
      limit.sub ((tendsto_localDegree_div_scale _ model.represents hζ).sub pairs),
      fun k => ⟨(G.reductionAt P).hasFiniteDegreeSteps_map_subbundleHom (bound k).1, stage k⟩⟩
  linarith [bounded.degree_le]

end IsDedekindDomain.HeightOneSpectrum
