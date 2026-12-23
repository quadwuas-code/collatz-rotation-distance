import Lib.CatZero.Embedding
import Lib.ValuedLattice.RealFiltration.LimitMap
import New.Foundations.Sections.BundleFiltration

/-!
# Limit bundle filtrations

This folder, a tool of step 5 of the overview (Digits), constructs the Harder–Narasimhan (HN)
filtration of a trivial bundle on `ℙ¹` with real parabolic weights. Integer weights are treated in
`New.Foundations.Sections`. Real weights are multiplied by scales `q_k → ∞` and rounded; the results
are divided by `q_k`, and an ultralimit is taken. Over `𝔽̄_p` the scales are powers of `p`, since
pull-back by Frobenius multiplies weights and degrees by `p`. The main theorem is
`isGradientOn_hnFiltration` in `HNFiltration.Basic`. Reading order: this file, `Degree`,
`LocalParabolicDegree`, `ParabolicDegree`, the folder `HNFiltration`; `Reduction` serves only
`New.Lift`.

This file defines the limit objects. `K` is a field, infinite where subbundles occur, and `W` (`M`
in the code) a `K`-module whose subspaces have a real dimension, with `dim W = 1` (`RankModule`). A
filtration of `W` is a flag with real *jumps*; placed at a point of `ℙ¹` it is called a *weight*. If
two filtrations of `Kⁿ` have the jumps `aᵢ` and `bᵢ` in a common basis, their sum `∔` has the jumps
`aᵢ + bᵢ`, and their inner product is `(∑ aᵢ bᵢ) / n`. Limits are taken along a fixed nonprincipal
ultrafilter on `ℕ`; `Represents x ξ` says that the sequence `x` is bounded with ultralimit `ξ`.

A *limit bundle filtration* `ξ` is an ultralimit of filtrations of `O ⊗ W` by subbundles. Its fibres
are to serve as weights again, so one fixes a cone `X` of limits of filtrations of `W`
(`WeightCone`; think of the filtrations themselves) and lets the fibre `ξ(s)` be the point of `X`
nearest to the limit of the fibres at `s`. Main results: the constant filtrations `const z` with
fibre `z` form a copy of `X` (`isConeEmbedding_const`), the map `ξ ↦ ξ(s)` is `1`-Lipschitz
(`dist_fibre_le`), and `⟪ξ, const z⟫ ≤ ⟪ξ(s), z⟫` (`inner_const_le_inner_fibre`).
-/

open Filter Topology RankModule CatZeroCone CatZeroCone.Ultralimit MetricLatticeHom
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ParabolicBundle

variable {K : Type} [Field K] {M : RankModule K}

/-- A cone of weights: a CAT(0) cone `X` embedded in the ultrapower of the filtrations of `M`, with
positive scales `q_k → ∞`. A point `z = lim z_k` is studied through filtrations with integer jumps
near `q_k z_k`; any scales that tend to infinity will do. Examples: over `𝔽̄_p` the filtrations of
`M`, as constant sequences, with `q_k = p ^ k!`, so that `s ↦ s ^ q_k` fixes a given point for large
`k` (`HNFiltration.Frobenius`); subcones (`WeightCone.comap`); the whole ultrapower with
`q_k = k!` (`New.Lift.FiltrationCone.Defs`). -/
class WeightCone (K : outParam Type) [Field K] (M : outParam (RankModule K)) (X : Type*)
    [CatZeroCone X] where
  /-- The scale `q_k`, the factor applied to the `k`-th term of a sequence of filtrations. -/
  scale (X) : ℕ → ℝ≥0
  scale_pos (X) (k : ℕ) : 0 < scale k
  tendsto_scale (X) : Tendsto scale atTop atTop
  /-- The embedding of `X` into the ultrapower of the cone of filtrations. -/
  toUltralimit : X → Ultrapower M.Filtration
  /-- The embedding preserves inner products, hence distances, multiples and sums. -/
  isConeEmbedding_toUltralimit (X) : IsConeEmbedding toUltralimit

/-- A limit bundle filtration: the ultralimit of a bounded sequence `ξ_k` of filtrations of the
trivial bundle on `ℙ¹` by subbundles. Each `ξ_k` is a map `s ↦ ξ_k(s)` from `ℙ¹` to weighted flags,
such as the jump `1` on the line spanned by `(s, 1)` in `K²` and `0` on the quotient. A typical
sequence is that of the pull-backs of this map by `s ↦ s ^ q_k`: the jumps stay bounded, while the
subbundles `O(-q_k)` become ever more negative. The cone `X` does not enter the type; it fixes the
scales `q_k`, by which degrees will be divided, and the space in which fibres are taken. -/
abbrev LimitBundleFiltration [Infinite K] (X : Type*) [CatZeroCone X]
    [WeightCone K M X] : Type 1 :=
  Ultrapower (BundleFiltration M)

variable {X : Type*} [CatZeroCone X] [WeightCone K M X]

namespace WeightCone

/-- A cone embedded in a cone of weights is a cone of weights with the same scales. -/
abbrev comap {Y : Type*} [CatZeroCone Y] {j : Y → X} (hj : IsConeEmbedding j) :
    WeightCone K M Y :=
  ⟨scale X, scale_pos X, tendsto_scale X, toUltralimit ∘ j,
    (isConeEmbedding_toUltralimit X).comp hj⟩

/-- **Rounding.** Every weight has an integral approximation at the scales of the cone, as they tend
to infinity. -/
theorem exists_isIntegralApproximation (z : X) :
    ∃ w R, RealFiltration.IsIntegralApproximation (scale X) (toUltralimit z) w R := by
  let ξ := toUltralimit z
  choose w R integer _ near using fun i => RealFiltration.StepsIn.exists_hasIntegerJumps
    (x := scale X i • ξ.out i) (𝒟 := .univ) Set.mem_univ trivial trivial
  have large : Tendsto (scale X · : ℕ → ℝ) (hyperfilter ℕ) atTop :=
    (NNReal.tendsto_coe_atTop.2 (tendsto_scale X)).mono_left Nat.hyperfilter_le_atTop
  exact ⟨w, R, integer, ξ.represents_out.inv_smul_of_dist_smul_le large (.of_forall near)⟩

end WeightCone

/-! ### Constants and pull-backs -/

open WeightCone

variable [Infinite K]

namespace LimitBundleFiltration

variable (ξ η : LimitBundleFiltration X) (s : OnePoint K) (z z' : X) (φ : RationalMap K)

/-- The constant limit bundle filtration with fibre `z`: if `z = lim z_k`, the limit of the
filtrations by the constant subbundles `O ⊗ U`, `U` a step of `z_k` (`mapUltralimit` applies a map
to every step of every term). -/
def const : LimitBundleFiltration X := mapUltralimit (Subbundle.const M) (toUltralimit z)

/-- The pull-back `φ^* ξ` along a rational map `φ` of `ℙ¹`, taken term by term; its fibre at `s` is
`ξ(φ s)`. -/
def pullback : LimitBundleFiltration X := mapUltralimit (Subbundle.pullback φ) ξ

/-- The ultralimit of the fibres `ξ_k(s)`. It need not lie in the cone of weights `X`. Let `X`
consist of the filtrations of `K²`, and let `ξ_k(s)` have the jump `1` on a line `L_k` and `0` on
the quotient. If the `L_k` are pairwise distinct, these fibres stay at a fixed distance from each
other and have no limit in `X`. -/
def limitFibre : Ultrapower M.Filtration := mapUltralimit (Subbundle.fibre s) ξ

/-- Passing to the limits of the fibres does not lower inner products. -/
theorem inner_le_inner_limitFibre : ⟪ξ, η⟫ ≤ ⟪ξ.limitFibre s, η.limitFibre s⟫ :=
  (isNormPreservingContraction_mapUltralimit _).inner_le_inner_map ..

/-- The limit of the fibres of `const z` is `z`. -/
theorem limitFibre_const : (const z).limitFibre s = toUltralimit z :=
  (represents_mapUltralimit _ (represents_mapUltralimit _ (represents_out _))).unique
    (represents_out _) fun _ => RealFiltration.ext fun _ => Subbundle.fibre_const _

variable (X) in
/-- **Constants.** The map `z ↦ const z` preserves inner products, so it embeds `X` in the cone of
limit bundle filtrations. -/
theorem isConeEmbedding_const : IsConeEmbedding (const : X → LimitBundleFiltration X) where
  map_inner z z' := by
    -- Neither `const` nor `limitFibre` lowers inner products, and the second undoes the first.
    rw [← (isConeEmbedding_toUltralimit X).map_inner z]
    refine ge_antisymm ((isNormPreservingContraction_mapUltralimit _).inner_le_inner_map ..) ?_
    grw [inner_le_inner_limitFibre _ _ .infty, limitFibre_const, limitFibre_const]

theorem const_smul (c : ℝ≥0) : const (c • z) = c • const z := (isConeEmbedding_const X).map_smul ..

theorem const_zero : const (0 : X) = 0 := (isConeEmbedding_const X).map_zero

theorem inner_const_const : ⟪const z, const z'⟫ = ⟪z, z'⟫ := (isConeEmbedding_const X).map_inner ..

theorem norm_const : ‖const z‖ = ‖z‖ := (isConeEmbedding_const X).norm_map z

theorem const_coneAdd : const (z ∔ z') = const z ∔ const z' :=
  (isConeEmbedding_const X).map_coneAdd ..

/-- Pull-back preserves the norm. -/
theorem norm_pullback : ‖ξ.pullback φ‖ = ‖ξ‖ :=
  (isNormPreservingContraction_mapUltralimit _).map_norm _

/-- The limit of the fibres has the norm of `ξ`, as `ξ_k(s)` has the jumps and ranks of `ξ_k`. -/
theorem norm_limitFibre : ‖ξ.limitFibre s‖ = ‖ξ‖ :=
  (isNormPreservingContraction_mapUltralimit _).map_norm _

/-- The limit of the fibres of `φ^* ξ` at `s` is that of `ξ` at `φ s`. -/
theorem limitFibre_pullback : (ξ.pullback φ).limitFibre s = ξ.limitFibre (φ s) :=
  mapUltralimit_mapUltralimit ξ fun _ => Subbundle.fibre_pullback _

/-- Pull-back fixes the constant filtrations. -/
theorem pullback_const : (const z).pullback φ = const z :=
  mapUltralimit_mapUltralimit _ fun _ => Subbundle.pullback_const φ

/-! ### Fibres -/

/-- The fibre `ξ(s)`: the point of `X` nearest to the limit of the fibres `ξ_k(s)`. The projection
makes it a point of the cone of weights, so that it can serve as a weight again. It may shorten the
limit. The lines `L_k` in `limitFibre` eventually miss any given line, so their limit has the inner
product `g₂ / 2` with each filtration with the jumps `g₁ ≥ g₂`; the nearest one has
`g₁ = g₂ = 1 / 2`. -/
def fibre : X := (isConeEmbedding_toUltralimit X).nearest (ξ.limitFibre s)

variable {ξ s z} in
/-- If the limit of the fibres at `s` is the point `z` of `X`, then `ξ(s) = z`. -/
theorem fibre_eq_of_limitFibre_eq (h : ξ.limitFibre s = toUltralimit z) : ξ.fibre s = z := by
  rw [fibre, h, IsConeEmbedding.nearest_apply]

@[simp] theorem fibre_const : (const z).fibre s = z :=
  fibre_eq_of_limitFibre_eq (limitFibre_const s z)

/-- The fibre of `φ^* ξ` at `s` is `ξ(φ s)`. -/
theorem fibre_pullback : (ξ.pullback φ).fibre s = ξ.fibre (φ s) := by
  rw [fibre, limitFibre_pullback, fibre]

/-- **Fibres are Lipschitz.** The map `ξ ↦ ξ(s)` is `1`-Lipschitz. -/
theorem dist_fibre_le : dist (ξ.fibre s) (η.fibre s) ≤ dist ξ η :=
  ((isConeEmbedding_toUltralimit X).dist_nearest_le ..).trans
    ((isNormPreservingContraction_mapUltralimit _).dist_le ..)

theorem continuous_fibre : Continuous fun ξ : LimitBundleFiltration X => ξ.fibre s :=
  (LipschitzWith.mk_one (dist_fibre_le · · s)).continuous

@[fun_prop] theorem _root_.Continuous.fibre {α : Type*} [TopologicalSpace α]
    {f : α → LimitBundleFiltration X} (hf : Continuous f) (s) : Continuous fun a => (f a).fibre s :=
  (continuous_fibre s).comp hf

/-- The fibre is no longer than `ξ`: `‖ξ(s)‖ ≤ ‖ξ‖`. -/
theorem norm_fibre_le : ‖ξ.fibre s‖ ≤ ‖ξ‖ :=
  ((isConeEmbedding_toUltralimit X).norm_nearest_le _).trans_eq (ξ.norm_limitFibre s)

/-- The fibre of `c • ξ` is `c • ξ(s)`. -/
theorem fibre_smul (c : ℝ≥0) : fibre (c • ξ) s = c • ξ.fibre s := by
  simp only [fibre, limitFibre, (isNormPreservingContraction_mapUltralimit _).map_smul,
    IsConeEmbedding.nearest_smul]

/-- Projecting the limit of the fibres to `X` does not lower inner products with points of `X`. -/
theorem inner_limitFibre_le : ⟪ξ.limitFibre s, toUltralimit z⟫ ≤ ⟪ξ.fibre s, z⟫ :=
  (isConeEmbedding_toUltralimit X).inner_le_inner_nearest ..

variable {η s z} in
/-- If the limit of the fibres of `η` at `s` is the point `z` of `X`, then `⟪ξ, η⟫ ≤ ⟪ξ(s), z⟫`. -/
theorem inner_le_inner_fibre (h : η.limitFibre s = toUltralimit z) : ⟪ξ, η⟫ ≤ ⟪ξ.fibre s, z⟫ := by
  grw [inner_le_inner_limitFibre _ _ s, h, inner_limitFibre_le]

/-- **Fibres and constants.** `⟪ξ, const z⟫ ≤ ⟪ξ(s), z⟫` at every point `s`. -/
theorem inner_const_le_inner_fibre : ⟪ξ, const z⟫ ≤ ⟪ξ.fibre s, z⟫ :=
  ξ.inner_le_inner_fibre (limitFibre_const s z)

end LimitBundleFiltration

end ParabolicBundle
