import New.Model.Adelic.Reduction
import New.ModP.ParabolicBundle.HNFiltration.Frobenius
import New.Lift.Adelic.FiltrationHeight

/-!
# Good reduction of Harder–Narasimhan filtrations

This is the main file of the folder (plan in `FiltrationHeight`), in step 6 (Lift) of the overview:
forming the Harder–Narasimhan (HN) filtration of a parabolic bundle on `ℙ¹` nearly commutes with
reduction modulo a large prime. `FiltrationCone.GenericReduction` makes this exact in the limit.

Let `A` be an adelic model over a number field `F` with module `W`, and `𝔭` a prime with its residue
map `𝓞 F → 𝔽̄_p`; put `w = log N𝔭 / [F : ℚ]` (`normalizedLogNorm`). Filtrations of `W` with bounded
integer jumps at distinct marked points of `ℙ¹`, here integers of `F` or `∞`, modify the bundle
`W ⊗ 𝒪`. The value `y` at a further such point `s` of its HN filtration is a filtration of `W` whose
jumps are the slopes: the jump `1` on three distinct lines of a plane gives `𝒪(2) ⊕ 𝒪(1)`, so the
jumps `2` and `1`. Main result (`eventually_dist_fibre_harderNarasimhanFiltration_le`): for almost
all `𝔭`, `red y` is within `1` of the value `x` for the reduced data.

Idea. A step of `y` is `e S`, for a space `S` of sections and evaluation `e` at `s`, and that of `x`
contains `e (red S)`. Let `ℓ` be the codimension of `e (red S)` in `red (e S)`. Then `ℓ → 0` as
`w → ∞` (`tendsto_dist_reductionAt_map`): if `S` is spanned by a primitive section whose value at
`s` is `N ≠ 0` times a primitive vector, then `ℓ = 0` unless `𝔭 ∣ N`. Both means are the sum of the
means of the flags, so `d(red y, x)² ≤ 4 ρ ∑ ℓ → 0` for jumps in `[-ρ, ρ]`, by Hölder's inequality.
-/

open NumberField CatZeroCone RealFiltration Finset ParabolicBundle MetricLattice Filter Topology
  IsDedekindDomain
open scoped RealInnerProductSpace

noncomputable section

namespace AdelicModel

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {A : AdelicModel F}
  {μ : ι ↪ OnePoint F} {z : ι → A.M.Filtration} {R : ι → ℕ} {a : ι → OnePoint (𝓞 F)}

/-- **Reduction nearly commutes with images at large primes.** For an integral matrix `t` and a
subspace `S`, the distance from `t (red S)` to `red (t S)` tends to zero as the prime varies. -/
theorem tendsto_dist_reductionAt_map {κ : Type} [Fintype κ] (t : Matrix κ ι (𝓞 F)) (S : A.M.Sub ι) :
    Tendsto (fun v => dist ((A.reductionAt v).app (S.map (t.mapAlgebraMap F)))
      (((A.reductionAt v).app S).map (t.map v.toResidue))) cofinite (𝓝 0) := by
  -- Neither reduction nor `t` increases distances. So the distances are equicontinuous in `S`, and
  -- it suffices to take `S` in the dense set of definable subspaces.
  let r := A.reductionAt
  let d (v) (U : A.M.Sub ι) :=
    dist ((r v).app (U.map (t.mapAlgebraMap F))) (((r v).app U).map (t.map v.toResidue))
  have lipschitz (v) : LipschitzWith 2 (d v) := .of_dist_le_mul fun U U' => by
    grw [dist_dist_dist_le, (r v).dist_app_le, RankModule.dist_map_le, RankModule.dist_map_le,
      (r v).dist_app_le, NNReal.coe_two, two_mul]
  have closed : IsClosed {U | Tendsto (d · U) cofinite (𝓝 0)} :=
    (LipschitzWith.uniformEquicontinuous d 2 lipschitz).equicontinuous.isClosed_setOfPred_tendsto
      continuous_const
  refine (A.dense ι).induction (fun S mem => ?_) closed S
  -- For a definable `S` the distance is an index of lattices, whose product with
  -- `log N𝔭 / [F : ℚ]` is bounded by the law of heights for kernels.
  let B := A.η ⟨S, mem⟩ + t.hadamardSize - A.η (.infKer ⟨S, mem⟩ t)
  have definable (v) : d v S ≤ B / v.normalizedLogNorm :=
    (A.dist_reductionAt_map ..).trans_le (A.truncatedIndex_le ⟨S, mem⟩ t _ 1)
  exact squeeze_zero (fun _ => dist_nonneg) definable
    (HeightOneSpectrum.tendsto_normalizedLogNorm.const_div_atTop B)

/-- **Good reduction.** Put filtrations `z i` with integer jumps in `[-R i, R i]` at marked points
`a i`, integers or `∞`, and let `s = b` be another such point. Let `v` be a prime outside a finite
set, and let the `a i` have distinct residues `ν i`. Then the reduction of the value at `s` of the
Harder–Narasimhan filtration is within `1` of the value at the residue of `s` for the reduced
filtrations at the `ν i`. The first value is the fibre of `harderNarasimhanFiltration`, defined for
integer jumps over any field; the second is the fibre of `hnFiltration`, defined for real jumps,
which over `𝔽̄_p` extends it (`fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration`). The residue
of `s` need not be kept off the `ν i`, as the values of sections lie in the steps of the second at
every point. -/
theorem eventually_dist_fibre_harderNarasimhanFiltration_le {s} {b : OnePoint (𝓞 F)}
    (jumps : ∀ i, (z i).HasIntegerJumps (R i))
    (nodes : ∀ i, μ i = (a i).map (algebraMap (𝓞 F) F))
    (point : s = b.map (algebraMap _ F)) (off : s ∉ Set.range μ) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ {ν : ι ↪ _},
      (∀ i, ν i = (a i).map v.toResidue) →
        letI r := A.reductionAt v
        dist (((harderNarasimhanFiltration μ z).fibre s).map r.subspaceHom)
          ((hnFiltration ν (z · |>.map r.subspaceHom)).fibre (b.map v.toResidue)) ≤ 1 := by
  -- Evaluation at `s` on the spaces of sections commutes with reduction up to small errors `e`.
  let ev (j) := jetRow b (j + 1) 0
  let Γ (j) := parabolicSections μ z (R ·) (j + 1)
  let ρ := ∑ i, R i
  let V (v j) := ((A.reductionAt v).app (Γ j)).map ((ev j).map v.toResidue)
  let e (v j) := dist ((A.reductionAt v).app ((Γ j).map ((ev j).mapAlgebraMap F))) (V v j)
  have vanishes : Tendsto (fun v => 4 * ρ * ∑ j ∈ range (2 * ρ), e v j) _ (𝓝 _) :=
    (tendsto_finsetSum _ fun j _ => tendsto_dist_reductionAt_map (ev j) (Γ j)).const_mul _
  filter_upwards [vanishes.eventually_le_const (by simp : _ < (1 : ℝ))] with v small ν hν
  -- The two filtrations `y`, `x` have integer jumps and equal means. By Hölder's inequality their
  -- distance is controlled by the excess `relVal y x` of the steps of `y` over those of `x`.
  let r := A.reductionAt v
  set y := ((harderNarasimhanFiltration μ z).fibre s).map r.subspaceHom
  set x := (hnFiltration ν (z · |>.map r.subspaceHom)).fibre (b.map v.toResidue)
  have hy : y.HasIntegerJumps ρ := (hasIntegerJumps_fibre_harderNarasimhanFiltration jumps _).map _
  have hx : x.HasIntegerJumps ρ := hasIntegerJumps_fibre_hnFiltration _ _ fun i => (jumps i).map _
  have mean_eq : val y = val x := by
    simp [x, y, val_eq_mean, mean_map, mean_fibre_harderNarasimhanFiltration jumps,
      mean_fibre_hnFiltration]
  have holder := calc dist y x ^ 2
    _ = (⟪y, y⟫ - ⟪y, x⟫) + (⟪x, x⟫ - ⟪x, y⟫) := by
        simp only [dist_sq_eq, inner_self, inner_comm x y]
        ring
    _ ≤ ρ * (relVal y x + relVal x y) + ρ * (relVal x y + relVal y x) := by
        grw [hy.isBounded.inner_sub_inner_le, hx.isBounded.inner_sub_inner_le]
    _ = 4 * ρ * relVal y x := by linear_combination 2 * ρ * (val_sub_val y x - mean_eq)
  -- The steps of `x` contain the values `V` of the reduced sections, which are near those of `y`.
  have steps (j : ℕ) : relVal (y.step (ρ - j)) (x.step (ρ - j)) ≤ e v j := by
    have values : y.step (ρ - j) = r.app ((Γ j).map ((ev j).mapAlgebraMap F)) := by
      rw [Matrix.mapAlgebraMap, jetRow_map, ← point]
      exact congrArg r.app (step_fibre_harderNarasimhanFiltration_of_notMem jumps off j)
    have values_le : V v j ≤ x.step (ρ - j) := by
      unfold V Γ
      grw [r.app_parabolicSections_le nodes hν, jetRow_map]
      simpa [ρ] using!
        map_parabolicSections_le_step_fibre_hnFiltration ν _ (b.map v.toResidue) (R ·) j
    calc _ ≤ relVal (y.step (ρ - j)) (V v j) := relVal_mono le_rfl values_le
      _ ≤ e v j := by simp [e, values, r, dist_eq_relVal_add_relVal, relVal_nonneg]
  refine (sq_le_one_iff₀ dist_nonneg).1 ?_
  grw [holder, hy.relVal_eq_sum (hy.inf hx), steps, small]

end AdelicModel

