import New.Foundations.RankModule.Dimension
import Lib.ValuedLattice.RealFiltration.Map

/-!
# Filtrations of a rank module

This file sets up the filtrations that play random variables in steps 3 to 8. Let `M` be a
`RankModule` over a commutative ring `R`. A filtration of `W` is a decreasing left-continuous family
of subspaces `x_a = x.step a`, `a` real (`RealFiltration`), like the events `{X ≥ a}` of a variable
with `E X² < ∞`, the dimension being the probability. Filtrations have a distance, multiples, an
inner product, a mean and a sum `x ∔ y` (`coneAdd`, not associative in general), the filtration with
`x_a ∩ y_b ≤ (x ∔ y)_(a + b) ≤ x_a + y_b`. If `W = K ^ N` and `x`, `y` give weights `xᵢ`, `yᵢ` to
one basis, then `x ∔ y` has the weights `xᵢ + yᵢ`, `⟪x, y⟫ = ∑ xᵢ yᵢ / N` and the mean of `x` is
`∑ xᵢ / N`. On `W ^ ι` the total dimension is `|ι|`, and means are not divided by it.

Direct sums are taken step by step: `pi` for blocks `W ^ κ`, `box` for blocks `W`, `pow` for equal
terms. They add squared distances (`Filtration.dist_pi_sq`), hence inner products and means, and
commute with `∔` (`Filtration.pi_coneAdd`), which `Place.Pairing` and `Sections.JetFiltration` use.
The integral of a filtration over a subspace is supermodular (`inner_indicator_supermodular`), the
linear algebra behind the local terms of the heights of step 4. A
reduction, like reduction modulo a prime, keeps norms and means, but not always inner products, as
two lines may reduce to one. A map of rank modules (`Hom`) also keeps intersections, so distances,
sums and inner products (`RealFiltration.isConeEmbedding_map`).
-/

open ValuedModule
open scoped NNReal RealInnerProductSpace CatZeroCone

variable {R : Type} [CommRing R] {M : RankModule R} {ι : Type} [Fintype ι]

namespace RankModule

variable (M) in
/-- The filtrations of `W`: decreasing left-continuous families `x_a` (`a` real) of subspaces of `W`
with finite second moment. If `dim x_a` is read as `P(X ≥ a)`, this is `E X² < ∞`: the function
`|a| * tail` is integrable, the tail being `1 - dim x_a` for `a ≤ 0` and `dim x_a` for `a > 0`. So
`x_a` tends to `W` at `-∞` and to `0` at `+∞`. A *jump* is a number at which the steps drop, a value
of `X`. For example, the indicator of a subspace `S` has `x_a = W` for `a ≤ 0`, `x_a = S` for
`0 < a ≤ 1` and `x_a = 0` for `a > 1`, with jumps at `0` and `1`. -/
abbrev Filtration : Type 1 := RealFiltration (M.Sub Unit)

/-! ### Direct sums and powers -/

namespace Filtration

open MeasureTheory MetricLattice RealFiltration

section Pi

variable {J κ : Type} [Fintype J] [Fintype κ] (e : (Σ _ : J, κ) ≃ ι)
  (y y' : J → RealFiltration (M.Sub κ))

/-- The direct sum of filtrations `y j` of `W ^ κ`: the filtration of `W ^ ι` whose step at `a` is
the product of the steps of the `y j` at `a`, where `e` splits the coordinates into blocks `κ`. -/
noncomputable def pi : RealFiltration (M.Sub ι) where
  step a := Sub.pi e fun j => (y j).step a
  antitone_step _ _ le := Sub.pi_mono fun j => (y j).antitone_step le
  continuousWithinAt_step a := (ValuedModule.continuous_pi e).continuousAt.comp_continuousWithinAt
    (continuousWithinAt_pi.2 fun j => (y j).continuousWithinAt_step a)
  integrable_mul := by
    -- The dimensions of the terms add up, and so do their tails.
    have tails (a) : tail (fun a => Sub.pi e (y · |>.step a)) a = ∑ j, tail (y j).step a := by
      by_cases le : a ≤ 0 <;> simp [tail_eq, le, dim_pi, ← Fintype.card_congr e]
    simpa only [tails, Finset.mul_sum] using
      integrable_finsetSum .univ fun j _ => (y j).integrable_mul

theorem step_pi (a : ℝ) : (pi e y).step a = Sub.pi e fun j => (y j).step a := rfl

/-- The direct sum of copies of the constant `c` is the constant `c`. -/
theorem pi_const (c : ℝ) : pi (M := M) e (fun _ => const c) = const c := by
  ext1 a
  by_cases le : a ≤ c <;> simp [step_pi, step_const, le]

theorem pi_zero : pi (M := M) e (fun _ => 0) = 0 := by simpa only [const_zero] using pi_const e 0

/-- **Pythagoras.** The squared distance of two direct sums of filtrations is the sum of the squared
distances of the terms. -/
theorem dist_pi_sq : dist (pi e y) (pi e y') ^ 2 = ∑ j, dist (y j) (y' j) ^ 2 := by
  -- The integrand is the dimension of one step modulo another, which is additive on products.
  have gap (q) : levelGap (pi e y) (pi e y') q = ∑ j, levelGap (y j) (y' j) q := by
    by_cases lt : q.2 < q.1 <;> simp [levelGap, lt, relVal, step_pi, Sub.pi_inf_pi, dim_pi]
  simp only [dist_sq_eq_integral, gap, ← Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => integrable_levelGap ..]

/-- The inner product of two direct sums of filtrations is the sum of the inner products of the
terms. -/
theorem inner_pi : ⟪pi e y, pi e y'⟫ = ∑ j, ⟪y j, y' j⟫ := by
  -- Norms are distances from `0`, and inner products follow by polarisation.
  have norm (y) : ‖pi (M := M) e y‖ ^ 2 = ∑ j, ‖y j‖ ^ 2 := by
    simpa only [CatZeroCone.norm_def, pi_zero] using dist_pi_sq e y fun _ => 0
  simp [CatZeroCone.inner_def, norm, dist_pi_sq, ← Finset.sum_div, Finset.sum_add_distrib]

/-- The mean of a direct sum of filtrations is the sum of their means, as the mean is the inner
product with the constant `1`. -/
theorem mean_pi : (pi e y).mean = ∑ j, (y j).mean := by
  simpa [pi_const, inner_const_right] using inner_pi e y fun _ => const 1

/-- The direct sum of the sums `y j ∔ y' j` is the sum of the two direct sums. -/
theorem pi_coneAdd : pi e (fun j => y j ∔ y' j) = pi e y ∔ pi e y' := by
  -- Its step `a + b` contains the meet of the steps `a` and `b`, so it lies above the sum, and
  -- the means agree.
  refine (eq_of_le_of_mean_le (coneAdd_le fun a b => ?_) ?_).symm
  · exact Sub.pi_inf_pi.trans_le (Sub.pi_mono fun _ => step_inf_step_le_step_coneAdd ..)
  · simp [mean_pi, mean_coneAdd, Finset.sum_add_distrib]

end Pi

/-- The direct sum of filtrations `y i` of `W`, a filtration of `W ^ ι`. -/
noncomputable abbrev box (y : ι → M.Filtration) : RealFiltration (M.Sub ι) := pi (.sigmaPUnit ι) y

/-- The power `x ^ ι` of a filtration of `W`, the direct sum of copies of `x`: the filtration of
`W ^ ι` whose step at `a` is `(x.step a) ^ ι`. -/
noncomputable abbrev pow (x : M.Filtration) (ι : Type) [Fintype ι] : RealFiltration (M.Sub ι) :=
  box fun _ => x

theorem pow_unit (x : M.Filtration) : x.pow Unit = x := RealFiltration.ext fun _ => Sub.pow_unit _

theorem shift_pow (x : M.Filtration) (c : ℝ) : pow (x.shift c) ι = (x.pow ι).shift c :=
  rfl

end Filtration

/-! ### Integrals over subspaces

The *integral* of a filtration `X` over a subspace `S` is the inner product `⟪1_S, X⟫` with
`1_S = indicator S`, like `E[X 1_S]`. If `X` has finitely many jumps `a`, it is the sum of the
`a * d a`, where `d a` is the drop of `dim (S ∩ Xₐ)` at `a`. -/

open RealFiltration MeasureTheory in
/-- **Supermodularity of integrals.** Let `X`, `Y` be filtrations and `S`, `T` subspaces of `W ^ ι`,
`W ^ κ`, and let `t` map `S ∩ Xₐ` into `Yₐ` for all `a`. Then the integral of `X` over `S` plus that
of `Y` over `T` is at most the integral of `X` over `S ∩ t⁻¹ T` plus that of `Y` over `t S + T`. For
`X = 1_U` and `Y = 1_V` this is `dim_inf_add_dim_inf_le`. -/
theorem inner_indicator_supermodular {κ : Type} [Fintype κ] {X : RealFiltration (M.Sub ι)}
    {Y : RealFiltration (M.Sub κ)} {S : M.Sub ι} {t : Matrix κ ι R}
    (maps : ∀ a, t ∈ (S ⊓ X.step a).hom (Y.step a)) (T : M.Sub κ) :
    ⟪indicator S, X⟫ + ⟪indicator T, Y⟫ ≤
      ⟪indicator (S.infComap t T), X⟫ + ⟪indicator (S.mapSup t T), Y⟫ := by
  -- Each inner product is an integral over `a`, and the inequality holds for the integrands.
  simp only [inner_indicator_eq_lovasz_val_inf, lovasz, ← integral_add, integrable_val_inf_sub]
  have integrable (S T) := (X.integrable_val_inf_sub S).add (Y.integrable_val_inf_sub T)
  refine integral_mono (integrable ..) (integrable ..) fun a => ?_
  -- The integrand is `dim (S ⊓ X.step a)`, less `dim S` if `a ≤ 0`; the terms taken off cancel.
  simp only [step_zero]
  split_ifs <;> simp only [inf_top_eq, inf_bot_eq] <;>
    linarith [val_mapSup_add_val_infComap S t T, dim_inf_add_dim_inf_le (maps a) T]

end RankModule

/-! ### Reductions -/

namespace ValuedModule.Reduction

variable {O S : Type} [CommRing O] [CommRing S] [Algebra O R] {σ : O →+* S} {N : RankModule S}
  (r : M.Reduction σ N) (x : M.Filtration)

/-- A reduction as a map of metric lattices (`MetricLatticeHom`) on the subspaces of `W ^ ι`: it is
monotone and preserves the whole space and the dimension. So it acts on filtrations step by step,
as `x.map r.subspaceHom`, and keeps multiples, norms and means. -/
noncomputable def subspaceHom : MetricLatticeHom (M.Sub ι) (N.Sub ι) where
  toOrderHom := ⟨_, r.isLax.monotone⟩
  val_map := r.dim_app
  map_top' := r.app_top

/-- Reducing the steps `xₐ ^ ι` of the power of a filtration `x` gives the power of the reduced
filtration. -/
theorem map_pow : (x.pow ι).map r.subspaceHom = RankModule.Filtration.pow (x.map r.subspaceHom) ι :=
  RealFiltration.ext fun a => r.app_pow (x.step a)

/-- If a reduction commutes with the maps `φ`, `ψ` on subspaces, it commutes with them on
filtrations. -/
theorem map_action {φ : M.Hom M} {ψ : N.Hom N} (h : r.IsEquivariant φ ψ) (x : M.Filtration) :
    (x.map φ.subspaceHom).map r.subspaceHom = (x.map r.subspaceHom).map ψ.subspaceHom :=
  RealFiltration.ext fun c => h (x.step c)

end ValuedModule.Reduction
