import New.Foundations.Filtration.FiltrationPairing
import New.Foundations.Sections.JetFiltration
import New.Foundations.Sections.BundleFiltration

/-!
# The local degree

This file defines the term of one marked point in the parabolic degree (`HarderNarasimhan`); step 5
(Digits) later passes from integer to real jumps by a limit of such terms. `K` is an infinite field,
`W` a rank module (`dim W = 1`), `s ∈ ℙ¹` has the local parameter `t`, `z` is a filtration of `W`
(the flag at `s`) and `ξ` a filtration of `O ⊗ W` by subbundles. A section `∑ w_j t ^ j` has the
weight `min_j (weight of w_j for z + j)`. The classical term `⟪ξ(s), z⟫` weighs values only, and so
miscounts sections when jumps differ by more than `1`: if `z` has weight `g ≥ 0` on the line `K e₂`
and `0` on the quotient, the value of `e₂ + t ^ m e₁` (`m ≥ 1`) has weight `g`, the section only
`min g m`.

Main result (`localDegree_indicator`): for bounded integer jumps and a subbundle `x` of finite
degree, the local degree is the total weight of the fibre `x(s)`, where a vector gets the largest
weight of a section of `x` with that value. The same count gives the number of conditions that `z`
imposes on sections (`tendsto_sub_dim_inf_step_jetFiltration`). Still for such `z`, the local degree
is at most `⟪ξ(s), z⟫` (`localDegree_le`) and grows under ramified pull-back
(`mul_localDegree_le`). On a first reading start at `localPairing`: the section before it is a
general form needed in step 6 (Lift).

Reference: Mehta, Seshadri, Moduli of vector bundles on curves with parabolic structures, 1980, Def.
1.11; cf. Cornut, On Harder-Narasimhan filtrations and their compatibility with tensor products,
2018, §5.2.13 (Busemann).
-/

open Filter Topology RankModule ValuedModule MetricLattice CatZeroCone RealFiltration
open scoped NNReal RealInnerProductSpace

namespace ParabolicBundle

open Subbundle BundleFiltration FiltrationPairing

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} (s : OnePoint K) (z : M.Filtration)
  {x : Subbundle M} {c : ∀ e, M.Sub (Fin e)}

/-! ### Polynomials over a tower

This is `localPairing` with the polynomials of degree less than `e` reduced along `r e`, for
instance modulo `π ^ e`. In this section `s` is a point over the scalars `O` of the reductions.
-/

section Tower

variable {O : Type} [CommRing O] [Algebra O K] {N : ℕ+ → RankModule O}
  (r : ∀ e, M.Reduction (.id O) (N e)) (Θ : ∀ e, (N e).Filtration) (s : OnePoint O)

/-- A pairing of two filtrations `ξ`, `η` by subbundles that sees them near the point `s`;
`localPairing` below is the case needed in this folder. Let `r e` be reductions of `M` (maps on
subspaces that preserve dimensions and respect matrices) to modules with filtrations `Θ e`. Replace
each step of `ξ` and `η` by a space of polynomials of degree less than `e` and reduce it
(`reducedInterpolation`), to get `ξₑ` and `ηₑ`. Let `Ξ` give `w t ^ j` the weight of `w` for `Θ e`
plus `j`, with `t` the local parameter at `s`. The pairing is the ultralimit of the bounded sequence
`(⟪ξₑ, Ξ ∔ ηₑ⟫ - ⟪ξₑ, Ξ⟫) / e` (`FiltrationPairing.ofTower`; `rescale e` divides dimensions by `e`).
The parameter `ν = 1` in the type says that it is at least `⟪ξ, η⟫`, the inner product at the
generic point. For the identity and `Θ = 0`, `Ξ` is the order of vanishing at `s`. For reduction
modulo `π ^ e` and the `π`-adic depth it is the valuation of the residue disc of `s`
(`New.Lift.Pencil.DiscPairing`). -/
noncomputable def jetPairing : FiltrationPairing (Subbundle M) 1 :=
  .ofTower (fun e => reducedInterpolation (r e) e) fun e => (jetFiltration s e (Θ e)).rescale e

/-- Adding a constant filtration `z` to the base point adds its reduction to the weights of the
coefficients. -/
theorem rescale_jetFiltration_coneAdd {N : RankModule O} (r : M.Reduction (.id O) N) (w) (e : ℕ+) :
    (jetFiltration s e w).rescale e ∔ (z.map (const M)).map (reducedInterpolation r e) =
      (jetFiltration s e (w ∔ z.map r.subspaceHom)).rescale e := by
  rw [map_const_map_reducedInterpolation, jetFiltration_coneAdd, rescale_coneAdd]

/-- **The pairing does not see a bounded deficit.** Let `c e` be spaces of sections of a subbundle
`x` whose deficit `e · rank x - dim (c e)` is bounded, and let `weight e w` be the total weight of
the reduction of `c e` for the jet filtration of `w`. Then
`(weight e (Θ e ∔ r z) - weight e (Θ e)) / e` tends along the ultrafilter to the pairing of the
indicator of `x` with the constant filtration `z`. -/
theorem tendsto_jetPairing_indicator (le : c ≤ x.sections)
    (bounded : BddAbove (.range fun e : ℕ => e * val x - dim (c e))) :
    letI weight (e : ℕ+) (w) := ⟪indicator ((r e).subspaceHom (c e)), jetFiltration s e w⟫
    Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * (weight e (Θ e ∔ z.map (r e).subspaceHom) - weight e (Θ e)))
      (hyperfilter ℕ+) (𝓝 ((jetPairing r Θ s).pair (indicator x) (z.map (const M)))) := by
  -- The distance from `c e` to the interpolation is the deficit, and reduction does not raise it.
  obtain ⟨C, bound⟩ := bounded
  have inside (e) : c e ≤ x.interpolation e := (le e).trans (sections_le_interpolation e)
  let f (e : ℕ+) := (r e).subspaceHom (ι := Fin e)
  have near (e : ℕ+) : e * dist (reducedInterpolation (r e) e x) (f e (c e)) ≤ C := calc
    _ = dist (f e (x.interpolation e)) (f e (c e)) := mul_div_cancel₀ _ (by simp)
    _ ≤ dist (x.interpolation e) (c e) := (r e).dist_app_le ..
    _ = e * val x - dim (c e) := by rw [dist_comm, dist_of_le (inside e), ← dim_interpolation]
    _ ≤ C := bound ⟨e, rfl⟩
  -- So the degree change may be computed on the `c e`, with all dimensions divided by `e`.
  let y (e : ℕ+) := (indicator (f e (c e))).rescale e
  let Ξ (e : ℕ+) := (jetFiltration s e (Θ e)).rescale e
  have limit : Tendsto (fun e : ℕ+ =>
      ⟪y e, Ξ e ∔ (z.map (const M)).map (reducedInterpolation (r e) e)⟫ - ⟪y e, Ξ e⟫)
      (hyperfilter ℕ+) (𝓝 ((jetPairing r Θ s).pair (indicator x) (z.map (const M)))) :=
    tendsto_ofTower_indicator _ _ near
  -- Move `z` into the weights of the coefficients, and take the factor `1 / e` out of the products.
  simpa only [y, Ξ, rescale_jetFiltration_coneAdd, inner_rescale, mul_sub] using limit

/-- On constant filtrations the pairing is that of the tower of the `r e` and `Θ e`: each of the `e`
coefficients contributes the same. -/
theorem jetPairing_const (η : M.Filtration) :
    (jetPairing r Θ s).pair (η.map (const M)) (z.map (const M)) =
      (ofTower (r · |>.subspaceHom) Θ).pair η z := by
  refine tendsto_nhds_unique ((tendsto_ofTower ..).congr fun e => ?_) (tendsto_ofTower ..)
  rw [rescale_jetFiltration_coneAdd, map_const_map_reducedInterpolation]
  simp [inner_rescale, inner_pow_jetFiltration, ← mul_sub]

end Tower

/-! ### The local degree -/

/-- The local pairing at `s` of two filtrations `ξ`, `η` by subbundles. Replace each step `x` by
`x.interpolation e`, nearly its sections of degree less than `e`, to get filtrations `ξₑ`, `ηₑ` of
these polynomials. The pairing is the ultralimit of `(⟪ξₑ, Ξ ∔ ηₑ⟫ - ⟪ξₑ, Ξ⟫) / e`, where `∔` adds
weights and `Ξ` is the filtration by order of vanishing at `s`, with the jumps `0, …, e - 1`. For
`ξ = 1_x`, with `x` of finite degree, and constant `η = z` this is the total weight of the sections
of `x`, less their total order of vanishing, per degree. In rank one, with `z` of the single jump
`a`, each of the `e` sections `t ^ j` gains `a`, and the result is `a`. This form of the definition
gives Lipschitz bounds for all real jumps. -/
noncomputable def localPairing : FiltrationPairing (Subbundle M) 1 :=
  jetPairing (fun _ => (1 : M.Hom M).toReduction) 0 s

/-- The local degree at `s` of a filtration `ξ` by subbundles for the flag `z`: the local pairing of
`ξ` with the constant filtration `z`, so the rules of `FiltrationPairing` apply. It is the term
of `z` at `s` in the parabolic degree of `ξ`.
It is at least the inner product of `ξ` and `z` at the generic point and, for bounded integer jumps
of `z`, at most that of the fibre `ξ(s)` and `z` (`localDegree_le`); for constant `ξ` it is the
inner product with `z`. Example: let `W = K²`, let `z` have the integer weight `g ≥ 0` on the line
`K e₂` and `0` on the quotient, and let `x` be spanned by `e₂ + t ^ m e₁`, `m ≥ 1`. This section has
weight `min g m`, and a line has dimension `1 / 2` as `dim W = 1`. So the local degree of `1_x` is
`min g m / 2`, between the generic value `0` and `⟪z, 1_{x(s)}⟫ = g / 2`. -/
noncomputable abbrev BundleFiltration.localDegree (ξ : BundleFiltration M) : ℝ :=
  (localPairing s).pair ξ (z.map (Subbundle.const M))

/-- **Bounds may be checked on subbundles of finite degree.** Let `f` be a monotone map from the
subbundles to a complete metric lattice `L` that preserves `val` and `⊤` (it need not keep joins or
meets), and let `g` be a continuous function of
filtrations of `L` that integrates over the steps, like an inner product or a local degree. Let `g`
after `f` bound `c` times the local degree at the indicators of subbundles of finite degree, with
equality at `⊥` and `⊤`. Then it does so everywhere. -/
theorem mul_localDegree_le_of_finiteDegree {L : Type*} [CompleteMetricLattice L]
    (f : MetricLatticeHom (Subbundle M) L) (g : RealFiltration L → ℝ) {c : ℝ}
    (continuous : Continuous g) (integral : ∀ {y}, y.IsFinite → g y = lovasz (g <| indicator ·) y)
    (bot : g (indicator ⊥) = 0) (top : g (indicator ⊤) = c * z.mean)
    (le : ∀ x ∈ finiteDegree M, c * localDegree s z (indicator x) ≤ g (indicator (f x))) (ξ) :
    c * localDegree s z ξ ≤ g (ξ.map f) := by
  -- The subbundles of finite degree are dense, and so are the finite filtrations.
  have step (x) : c * localDegree s z (indicator x) ≤ g (indicator (f x)) :=
    dense_finiteDegree.induction le (isClosed_le (by fun_prop) (by fun_prop)) x
  refine dense_isFinite.induction (fun ξ finite => ?_) (isClosed_le (by fun_prop) (by fun_prop)) ξ
  rw [localDegree, eq_lovasz _ finite, integral (finite.map f), ← lovasz_const_mul, lovasz_map]
  exact finite.lovasz_mono (by simp [f.map_bot', bot]) (by simp [f.map_top', top, mean_map])
    fun _ => step _

/-- The local degree of `1_x` may be computed on any spaces `c e` of sections of `x` with bounded
deficit `e · rank x - dim (c e)`: it is the limit, along the ultrafilter, of their total weight for
the jet filtration of `z`, less their total order of vanishing at `s`, divided by `e`. -/
theorem tendsto_localDegree_indicator (le : c ≤ x.sections)
    (bounded : BddAbove (.range fun e : ℕ => e * val x - dim (c e))) :
    letI weight (e : ℕ+) (w) := ⟪indicator (c e), jetFiltration s e w⟫
    Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * (weight e z - weight e 0)) (hyperfilter ℕ+)
      (𝓝 (localDegree s z (indicator x))) := by
  -- In the jet pairing nothing is reduced and no weight is added.
  simpa only [Pi.zero_apply, zero_coneAdd] using!
    tendsto_jetPairing_indicator z (fun _ => (1 : M.Hom M).toReduction) 0 s le bounded

/-! ### Integer jumps -/

variable {s z} {R m : ℕ} {φ : RationalMap K} {ξ : BundleFiltration M} (hz : z.HasIntegerJumps R)
include hz

section Saturated

variable {δ : ℝ} (le : c ≤ x.sections)
  (deficit : Tendsto (fun e : ℕ => e * val x - dim (c e)) atTop (𝓝 δ))
  (hc : IsSaturatedAt c s) (generic : ∀ᶠ t in cofinite, IsSaturatedAt c t)
include le deficit hc generic

/-- The formula of `localDegree_indicator`, with the sections of `x` replaced by smaller spaces
`c e`. These must have a convergent deficit `e · rank x - dim (c e)` and be saturated (closed under
multiplication and division by the local parameter) at `s` and at all but finitely many points. For
`z` with integer jumps in `[-R, R]` the local degree of `1_x` is then `∑ dim (V a) - R · rank x`,
summed over the integers `-R < a ≤ R`, where `V a ≤ W` is spanned by the values at `s` of the
members of the `c e` of weight at least `a`. Such `c` are needed because `HarderNarasimhan` imposes
the marked points one at a time, on the sections that meet the earlier conditions. -/
theorem localDegree_indicator_of_le_sections : localDegree s z (indicator x) =
    ∑ j ∈ .range (2 * R), dim (valuesOfWeight c s z (R - j)) - R * val x := by
  -- From the degree `k` to `k + 1` the total weight grows by `dim (c k)` plus the weight `gain k`
  -- of the values; for `z = 0` the values weigh nothing.
  let gain (k) := ∑ j ∈ .range (2 * R),
    dim ((c (k + 1) ⊓ (jetFiltration s _ z).step (R - j)).valuesAt s) -
      R * (dim (c (k + 1)) - dim (c k))
  have total (e) : ⟪indicator (c e), jetFiltration s e z⟫ - ⟪indicator (c e), jetFiltration s e 0⟫ =
      ∑ k ∈ .range e, gain k := by
    rw [hc.inner_jetFiltration_zero, hc.inner_jetFiltration]
    simp [gain, lovasz_dim_valuesAt hz, hc.dim_valuesAt, Finset.sum_add_distrib]
  -- The local degree is the limit of the means of the gains, and each term of a gain converges.
  have rank : Tendsto (fun k => dim (c (k + 1)) - dim (c k)) atTop (𝓝 (val x)) := by
    convert (deficit.sub (deficit.comp (tendsto_add_atTop_nat 1))).add_const (val x) using 2
    · push_cast [Function.comp_apply]
      ring
    · ring
  have means : Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * ∑ k ∈ .range e, gain k) (hyperfilter ℕ+)
      (𝓝 (localDegree s z (indicator x))) := by
    simpa only [total] using tendsto_localDegree_indicator s z le deficit.bddAbove_range
  refine tendsto_nhds_unique means ((Tendsto.cesaro ?_).comp PNat.tendsto_hyperfilter_atTop)
  exact (tendsto_finsetSum _ fun j _ => tendsto_dim_valuesOfWeight generic _).sub (rank.const_mul _)

/-- **Riemann–Roch at one point.** Let `z` have integer jumps in `[-R, R]`, and let `c e` be spaces
of sections of a subbundle `x` of rank `r`, saturated at `s` and at all but finitely many points,
with `e r - dim (c e) → δ`. Keep only the sections of weight at least `R` at `s`. Then the deficit
`e r - dim` tends to `δ + (R r - the local degree of x)`. -/
theorem tendsto_sub_dim_inf_step_jetFiltration :
    Tendsto (fun e : ℕ => e * val x - dim (c e ⊓ (jetFiltration s e z).step R)) atTop
      (𝓝 (δ + (R * val x - localDegree s z (indicator x)))) := by
  -- Let `D a` be the deficit for the weight `a`. Raise `a` from `-R`, where it is no condition, one
  -- unit at a time. Raising it to `a` costs the codimension of the values of weight `a`.
  let D (a) (e : ℕ) := e * val x - dim (c e ⊓ (jetFiltration s e z).step a)
  let cost (a) := val x - dim (valuesOfWeight c s z a)
  have step (a l) (lower : Tendsto (D (a - 1)) atTop (𝓝 l)) :
      Tendsto (D a) atTop (𝓝 (l + cost a)) := by
    -- Divide once: the weight `a - 1` in degree `e`, and the values in degree `e + 1`.
    refine (tendsto_add_atTop_iff_nat 1).1 <| .congr (fun e => ?_) <|
      lower.add ((tendsto_dim_valuesOfWeight generic a).const_sub (val x))
    simp only [D, hc.dim_inf_step_jetFiltration_succ, Nat.cast_succ]
    ring
  have raise (n : ℕ) (a : ℝ) (top : z.step (a - n) = ⊤) :
      Tendsto (D a) atTop (𝓝 (δ + ∑ j ∈ .range n, cost (a - j))) := by
    induction n generalizing a with
    | zero => simpa [D, step_jetFiltration_eq_top_of_step_eq_top (by simpa using top)]
    | succ n ih =>
      simpa only [Finset.sum_range_succ', add_assoc, Nat.cast_succ, Nat.cast_zero, sub_zero,
        sub_add_eq_sub_sub_swap] using step a _ (ih _ (by simpa [sub_sub, add_comm] using top))
  have total : R * val x - localDegree s z (indicator x) = ∑ j ∈ .range (2 * R), cost (R - j) := by
    simp [cost, localDegree_indicator_of_le_sections hz le deficit hc generic]
    ring
  rw [total]
  exact raise _ R (hz.isBounded.top _ (by simp [two_mul]))

end Saturated

/-- **The local degree of a subbundle.** Let `z` have integer jumps in `[-R, R]` and `x` finite
degree. The local degree of `1_x` is `∑ dim (V a) - R · rank x`, summed over the integers
`-R < a ≤ R`, where `V a ≤ W` is spanned by the values at `s` of the sections of `x` of weight at
least `a` (`valuesOfWeight`). -/
theorem localDegree_indicator (hx : x ∈ finiteDegree M) :
    localDegree s z (indicator x) =
      ∑ j ∈ .range (2 * R), dim (valuesOfWeight x.sections s z (R - j)) - R * val x :=
  localDegree_indicator_of_le_sections hz le_rfl (tendsto_sectionDeficit hx)
    (x.isSaturatedAt_sections s) (.of_forall x.isSaturatedAt_sections)

variable (s ξ)

/-- **The bound by the fibre.** For `z` with integer jumps in some `[-R, R]`, the local degree is at
most the inner product of the fibre of `ξ` at `s` with `z`. -/
theorem localDegree_le : localDegree s z ξ ≤ ⟪ξ.fibre s, z⟫ := by
  -- The inner product with `z` integrates over the steps, so let `ξ = 1_x` with `x` of finite
  -- degree.
  rw [← one_mul (localDegree s z ξ)]
  refine mul_localDegree_le_of_finiteDegree s z (fibre s) (⟪·, z⟫) (by fun_prop)
    (integral := fun _ => inner_eq_lovasz ..) (bot := inner_indicator_bot _)
    (top := by simp [inner_indicator_top]) (fun x hx => ?_) ξ
  -- The value of a section of weight `a` lies in the fibre and in the step `a` of `z`.
  have values_le (a) : valuesOfWeight x.sections s z a ≤ fibre s x ⊓ z.step a :=
    iSup_le fun e => (Sub.map_inf_le ..).trans
      (inf_le_inf (valuesAt_sections_le ..) (by simpa using map_jetRow_step_jetFiltration_le 0))
  calc _ ≤ ∑ j ∈ .range (2 * R), dim (fibre s x ⊓ z.step (R - j)) - R * val x := by
        grw [one_mul, localDegree_indicator hz hx, values_le]
    _ = _ := by
        rw [inner_indicator_eq_sum hz.step_ceil hz.isBounded, MetricLatticeHom.val_map, two_mul]

/-- **Ramified pull-back.** Let `z` have integer jumps in some `[-R, R]`. If `φ` has multiplicity at
least `m` at `s`, the local degree at `s` of the pull-back of `ξ` for `m • z` is at least `m` times
the local degree of `ξ` at `φ s` for `z`. -/
theorem mul_localDegree_le (ramified : m ≤ φ.multiplicity s (φ s)) :
    m * localDegree (φ s) z ξ ≤ localDegree s ((m : ℝ≥0) • z) (ξ.map (Subbundle.pullback φ)) := by
  -- The right side is a pairing, so it integrates over the steps. Hence it suffices to treat
  -- `ξ = 1_x` with `x` of finite degree.
  refine mul_localDegree_le_of_finiteDegree (φ s) z (pullback φ) (localDegree s ((m : ℝ≥0) • z))
    (by fun_prop) (integral := (eq_lovasz _ · _)) (bot := pair_indicator_bot ..)
    (top := by simp [mean_map, mean_smul]) (fun x hx => ?_) ξ
  -- A section of weight `R - j` pulls back to one of weight `m (R - j)` with the same value. It
  -- serves the `m` weights `m R - i` with `i / m = j`.
  let values := valuesOfWeight x.sections (φ s) z
  let pulled := valuesOfWeight (Subbundle.pullback φ x).sections s ((m : ℝ≥0) • z)
  have values_le (i : ℕ) : values (R - (i / m : ℕ)) ≤ pulled (m * R - i) := iSup_le fun e => by
    have level : (m * R - i : ℝ) ≤ m * (R - (i / m : ℕ)) := by
      grw [mul_sub, ← Nat.cast_mul m (i / m), Nat.mul_div_le]
    have pull : (x.sections e ⊓ (jetFiltration (φ s) e z).step (R - (i / m : ℕ))).map
        (φ.substitutionMatrix e) ≤ (Subbundle.pullback φ x).sections _ ⊓
          (jetFiltration s _ ((m : ℝ≥0) • z)).step (m * R - i) := by
      grw [Sub.map_inf_le, map_substitutionMatrix_sections_le,
        map_substitutionMatrix_step_jetFiltration_le φ ramified, antitone_step _ level]
    rw [← valuesAt_map_substitutionMatrix]
    exact le_iSup_of_le _ (Sub.map_mono _ pull)
  -- In the sum over `i < 2 m R` each `j < 2 R` occurs `m` times as `i / m`.
  calc m * localDegree (φ s) z (indicator x)
    _ = ∑ i ∈ .range (2 * (m * R)), dim (values (R - (i / m : ℕ))) - m * R * val x := by
      rw [localDegree_indicator hz hx, mul_sub, ← Finset.sum_range_mul_div, mul_left_comm,
        mul_assoc]
    _ ≤ ∑ i ∈ .range (2 * (m * R)), dim (pulled (m * R - i)) - m * R * val x := by grw [values_le]
    _ = _ := by
      rw [localDegree_indicator (hz.natCast_smul m) (pullback_mem_finiteDegree φ hx),
        MetricLatticeHom.val_map, Nat.cast_mul]

end ParabolicBundle
