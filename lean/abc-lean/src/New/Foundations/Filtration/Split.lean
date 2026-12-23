import Lib.ValuedLattice.RealFiltration.Map
import Lib.CatZero.Flat
import Lib.CatZero.Opposite

/-!
# Opposite filtrations and the filtrations that they split

The plan of the folder is in `BusemannPairing`; this file is first needed in `RankModule.Levels`,
`Sections` and the laws of Gaussian models. A real filtration is a flag with a real number, its
*jump*, on each graded piece; it is treated as a random variable, with dimension as probability.
Filtrations are defined in `Lib.ValuedLattice.RealFiltration.Basic`, their inner product in `Lovasz`
and their sum `∔` in `Sum` of that folder.

**This file** describes a real grading by its two filtrations alone, so that the notion survives
when dimensions are real and there are no bases. The model: `V = ⨁ V_b`, `b ∈ ℝ`, and the *grading*
`X` is the variable that is `b` on `V_b`. Then `X` and `-X` give filtrations `x`, `x'` with the
steps `{X ≥ a} = ⨁_{b ≥ a} V_b` and `{-X ≥ a}`. Two flags have a common adapted basis; in it `∔`
adds the jumps and `⟪·, ·⟫` is their dot product. So `x ∔ x' = 0`. Three flags need not have one,
and in general only `⟪z, x⟫ + ⟪z, x'⟫ ≤ ⟪z, x ∔ x'⟫ = 0`. The pair *splits* `z` if equality holds.
In the file an order lattice `L` with a real dimension `val` replaces the subspaces
(`CompleteMetricLattice`).

Main result (`Splits.step_le_inf_sup_inf`): each step `S` of a split filtration is graded, that is
`S = S ⊓ {X ≥ a} ⊔ S ⊓ {X < a}` for all `a`. For additivity of inner products passes to the
indicators `1_S`, where it is a distributive law (`inf_step_coneAdd_le`). `RankModule.Levels` builds
the projections of step 5 (digits) on it. The same law puts the steps of a flat set of filtrations
into a distributive lattice (`IsFlat.exists_isDistributive`).

## Glossary

* *step*, *jump*: a filtration `x` is a decreasing left-continuous family of steps `x_a ∈ L`,
  `a ∈ ℝ`, with finite second moment, like `{X ≥ a}`; its jumps are the values of `X`. `x.StepsIn D`
  says that all steps lie in `D`.
* *indicator* `1_S` (`indicator`): the filtration with steps `⊤, S, ⊥` and jumps `0, 1`.
* *sum* `x ∔ y`: its step at `c` is `⨅ a, x_a ⊔ y_(c - a)`, and it contains all `x_a ⊓ y_(c - a)`.
  So `1_S ∔ 1_T` has the steps `⊤, S ⊔ T, S ⊓ T, ⊥` and the jumps `0, 1, 2`. It is not associative.
* *flat* (`IsFlat`): a set that holds `0`, is closed under `∔` and has
  `⟪z, x ∔ y⟫ = ⟪z, x⟫ + ⟪z, y⟫` for its members, like the flags adapted to one basis.
* `Splitting`: an *opposite* pair `up`, `down`, one with sum `0`; its steps are `{X ≥ a}`,
  `{-X ≥ a}`.
* `Splits`: `⟪z, up ∔ down⟫ = ⟪z, up⟫ + ⟪z, down⟫`, that is, the right side is `0`.
* `below a`: the part `{X < a}` of a splitting.
-/

open Filter Set MetricLattice CatZeroCone
open scoped RealInnerProductSpace

variable {L : Type*} [CompleteMetricLattice L] {x y z : RealFiltration L}

/-- A sublattice on which meets distribute over joins, like an algebra of events. -/
def Sublattice.IsDistributive {L : Type*} [Lattice L] (D : Sublattice L) : Prop :=
  ∀ A ∈ D, ∀ B ∈ D, ∀ C ∈ D, A ⊓ (B ⊔ C) = A ⊓ B ⊔ A ⊓ C

open RealFiltration in
/-- **Steps as events.** Let `K` be a flat set of filtrations: it holds `0`, is closed under `∔`,
and the inner product is additive on it, as for the flags adapted to one basis. Then the steps of
its members lie in one distributive sublattice `D`, and the filtrations with all steps in `D` form
a flat set. -/
theorem CatZeroCone.IsFlat.exists_isDistributive {K : Set (RealFiltration L)} (hK : IsFlat K) :
    ∃ D : Sublattice L, D.IsDistributive ∧ IsFlat {x : RealFiltration L | x.StepsIn D} ∧
      ∀ x ∈ K, x.StepsIn D := by
  -- Let `M` be a maximal flat set above `K`. It consists of the `x` with `⟪x, ·⟫` additive on `M`.
  -- This can be read on the steps, so `x` lies in `M` if and only if the indicators of its steps
  -- do.
  obtain ⟨M, sub, flat, mem_iff⟩ := hK.exists_maximal
  have steps {x} : x ∈ M ↔ ∀ a, indicator (x.step a) ∈ M := by
    simp only [mem_iff x, mem_iff (indicator _), splits_iff_forall_step (x := x)]
    grind -- the quantifier over `a` moves to the front
  -- Joins and meets are steps of sums of indicators.
  have sum (S T : L) : (indicator S ∔ indicator T).step 1 = S ⊔ T ∧
      (indicator S ∔ indicator T).step 2 = S ⊓ T := by
    norm_num [indicator_coneAdd_indicator, step_sup, step_smul two_ne_zero, step_indicator]
  let D : Sublattice L :=
    { carrier := {S | indicator S ∈ M}
      supClosed' S hS T hT := (sum S T).1 ▸ steps.1 (flat.coneAdd_mem hS hT) _
      infClosed' S hS T hT := (sum S T).2 ▸ steps.1 (flat.coneAdd_mem hS hT) _ }
  have eq : {x | x.StepsIn D} = M := Set.ext fun _ => steps.symm
  refine ⟨D, fun S hS T hT U hU => ?_, by rwa [eq], fun x hx => steps.1 (sub hx)⟩
  -- The product with `1_S` is additive on `1_T` and `1_U`. Read the sum at `1 = 1 / 2 + 1 / 2`.
  have law := inf_step_coneAdd_le (flat.additive hS hT hU) (1 / 2) (1 / 2)
  norm_num [sum, step_indicator] at law
  exact law.antisymm le_inf_sup

/-! ### Splittings -/

namespace RealFiltration

variable (L) in
/-- A splitting: a pair of filtrations with sum `0`, like `X` and `-X` for a random variable `X`. In
finite dimension these are the two filtrations `⨁_{b ≥ a} V_b` and `⨁_{b ≤ -a} V_b` of a real
grading `⨁_b V_b`. The grading `X` is only a manner of speaking, not an object of the file.

Example: in a plane let `X` be `0` on `e₀` and `1` on `e₁`. The one proper step of `up` is the line
of `e₁`, at `0 < a ≤ 1`, and that of `down` is the line of `e₀`, at `-1 < a ≤ 0`. The part `{X < a}`
(`below a`) is `⊥` for `a ≤ 0`, the line of `e₀` for `0 < a ≤ 1`, and `⊤` for `a > 1`. -/
@[ext] structure Splitting where
  /-- The upper filtration, with steps `{X ≥ a}`. -/
  up : RealFiltration L
  /-- The lower filtration, with steps `{-X ≥ a}`. -/
  down : RealFiltration L
  /-- The sum `up ∔ down` is `0`. -/
  isOpposite : IsOpposite up down

namespace Splitting

variable (n : Splitting L)

/-- The splitting `n` splits `z` if the pair `n.up`, `n.down` does (`CatZeroCone.Splits`); as their
sum is `0`, this is `⟪z, n.up⟫ + ⟪z, n.down⟫ = 0`. For a grading of finite dimension it says that
every step of `z` is a graded subspace. Example: let `X` be `0` on `e₀` and `1` on `e₁`, and let
`z = 1_S` for a line `S`. For `S` spanned by `e₁` the two products are `1` and `-1`; for `e₀ + e₁`
they are `0` and `-1`. -/
abbrev Splits (z : RealFiltration L) : Prop := CatZeroCone.Splits n.up n.down z

/-- The part `{X < a}`: the join of the steps `{-X ≥ b}` of the lower filtration for `b > -a`. It is
a complement of the step `{X ≥ a}` of the upper filtration: the meet is `⊥` (`disjoint_step_below`),
and the join is `⊤` (`Splits.step_le_inf_sup_inf` for `z = 0`). -/
noncomputable def below (a : ℝ) : L := ⨆ b ∈ Ioi (-a), n.down.step b

theorem below_mono : Monotone n.below := fun _ _ le => biSup_mono (Ioi_subset_Ioi (neg_le_neg le))

/-- The parts `{X ≥ a}` and `{X < a}` have meet `⊥`. -/
theorem disjoint_step_below (a : ℝ) : Disjoint (n.up.step a) (n.below a) := by
  refine disjoint_iff_inf_le.2 <|
    le_of_tendsto (tendsto_const_nhds.inf_nhds (n.down.tendsto_step_nhdsGT (-a))) ?_
  filter_upwards [self_mem_nhdsWithin] with b (lt : -a < b)
  have le := n.up.step_inf_step_le_step_coneAdd n.down a b
  rwa [n.isOpposite, step_zero, ite_eq_right (by linarith)] at le

/-- The *shift* of a splitting by `c`: the splitting of the grading `X + c`. -/
def shift (c : ℝ) : Splitting L where
  up := n.up.shift c
  down := n.down.shift (-c)
  isOpposite := by
    rw [IsOpposite, shift_coneAdd_shift, n.isOpposite, add_neg_cancel, shift_zero]

variable {n}

/-- Adding a constant to the grading does not change what a splitting splits. -/
theorem shift_splits_iff {c : ℝ} : (n.shift c).Splits x ↔ n.Splits x := by
  simp [Splitting.Splits, CatZeroCone.Splits, shift, shift_coneAdd_shift,
    inner_shift, add_add_add_comm]

/-- **Split filtrations have graded steps.** Let `n` be a pair of filtrations with sum `0`, like
those of a grading `X` and of `-X`, and let the inner products of `z` with the two add up to `0`.
Then each step of `z` is the join of its meets with `{X ≥ a} = n.up.step a` and
`{X < a} = n.below a`, for every `a`. The statement gives `≤`, as `≥` is clear. -/
theorem Splits.step_le_inf_sup_inf (h : n.Splits z) (c a : ℝ) :
    z.step c ≤ z.step c ⊓ n.up.step a ⊔ z.step c ⊓ n.below a := by
  -- The pair splits `1_S`. As `up ∔ down = 0`, the step `S` is spanned by its meets with `{X ≥ t}`
  -- and `{-X ≥ -t}`. Let `t` increase to `a`.
  set S := z.step c
  have sum : n.up ∔ n.down = 0 := n.isOpposite
  have le (t) (lt : t < a) : S ≤ S ⊓ n.up.step t ⊔ S ⊓ n.below a :=
    calc S ≤ S ⊓ n.up.step t ⊔ S ⊓ n.down.step (-t) := by
          simpa [sum, step_zero] using
            inf_step_coneAdd_le (splits_iff_forall_step.1 h c) t (-t)
      _ ≤ _ := by grw [below, ← le_biSup n.down.step (show -t ∈ Ioi (-a) by simpa)]
  exact ge_of_tendsto ((tendsto_const_nhds.inf_nhds (n.up.continuousWithinAt_step a)).sup_nhds
    tendsto_const_nhds) (eventually_nhdsWithin_of_forall le)

/-- A shift of a split filtration is split, as it has the same steps. -/
theorem Splits.shift (h : n.Splits x) (c : ℝ) : n.Splits (x.shift c) :=
  splits_iff_forall_step.2 fun _ => splits_iff_forall_step.1 h _

end Splitting

end RealFiltration

