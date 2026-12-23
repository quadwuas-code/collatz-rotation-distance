import Lib.ValuedLattice.RealFiltration.LimitMap

/-!
# The lattice of ultralimits of filtrations

This file extends the order, joins, meets, shifts, truncations and means of filtrations to
their ultralimits. A *filtration* of a lattice `L` with a dimension function, such as a lattice of
subspaces, is a decreasing family `x_a` indexed by the reals (`RealFiltration`). It is like the
events `{X ≥ a}` of a square-integrable random variable `X`: joins and meets are like `max` and
`min`, the distance `d` is like the `L²` distance, truncation is like `max (min X R) (-R)`, and the
*mean*, the sum of the jumps weighted by dimension, is like the expectation. A point `ξ` of the
*ultralimit* along an ultrafilter `𝒰` is the class of a bounded family `x` (`Represents x ξ`), two
families being identified when their distance tends to zero along `𝒰`.

The operations are Lipschitz, so they can be computed on any representatives. Thus the ultralimit is
a lattice with `d(ξ ⊓ η, ξ' ⊓ η')² + d(ξ ⊔ η, ξ' ⊔ η')² ≤ d(ξ, ξ')² + d(η, η')²`
(`IsSortingLattice`), as when pairs of real numbers are sorted. Shifts, truncations and means are
defined only for sequences of filtrations of one lattice, along a fixed ultrafilter on `ℕ`
(`Ultrapower`); their limits form a valued lattice, with the mean as dimension (`ValuedLattice`).
This is used in `New.Lift.Height.Lipschitz` and `New.Lift.Height.Limit`.
-/

open Filter Topology MetricLattice RealFiltration IsSortingLattice
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace CatZeroCone.Ultralimit

variable {I : Type*} {𝒰 : Ultrafilter I}

/-! ### Joins and meets

Here the `X i` are lattices and CAT(0) cones, that is, complete CAT(0) spaces that are Euclidean
cones. In the theorems their joins and meets satisfy the sorting inequality (`IsSortingLattice`),
which makes them Lipschitz. The family `ξ.out` is a chosen representative of `ξ`, and `ofFamily`
gives the class of a bounded family. -/

section Lattice

variable {X : I → Type*} [∀ i, CatZeroCone (X i)] [∀ i, Lattice (X i)] {x y : ∀ i, X i}
  {ξ η : Ultralimit 𝒰 X}

/-- The join of two limits is the class of the termwise join of chosen representatives. -/
instance : Max (Ultralimit 𝒰 X) := ⟨fun ξ η => ofFamily 𝒰 fun i => ξ.out i ⊔ η.out i⟩

/-- The meet of two limits is the class of the termwise meet of chosen representatives. -/
instance : Min (Ultralimit 𝒰 X) := ⟨fun ξ η => ofFamily 𝒰 fun i => ξ.out i ⊓ η.out i⟩

variable [∀ i, IsSortingLattice (X i) 2]

/-- The termwise join of representatives represents the join. -/
theorem Represents.sup (hx : Represents x ξ) (hy : Represents y η) :
    Represents (fun i => x i ⊔ y i) (ξ ⊔ η) :=
  hx.map₂ (K := 1) hy (by simp [dist_sup_le]) fun _ => sup_idem 0

/-- The termwise meet of representatives represents the meet. -/
theorem Represents.inf (hx : Represents x ξ) (hy : Represents y η) :
    Represents (fun i => x i ⊓ y i) (ξ ⊓ η) :=
  hx.map₂ (K := 1) hy (by simp [dist_inf_le]) fun _ => inf_idem 0

/-- Joins and meets are taken term by term, so they satisfy the laws of a lattice. -/
instance : Lattice (Ultralimit 𝒰 X) := by
  -- Each side of a law is represented by the same expression in the chosen representatives.
  refine .mk' ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    intros
    apply Represents.unique
    · apply_rules [Represents.sup, Represents.inf, represents_out]
    · apply_rules [Represents.sup, Represents.inf, represents_out]
    · exact fun _ => by order

/-- If `x` represents `ξ`, `y` represents `η`, and `x i ≤ y i` for all `i`, then `ξ ≤ η`. -/
theorem Represents.le (hx : Represents x ξ) (hy : Represents y η) (le : x ≤ y) : ξ ≤ η :=
  sup_eq_right.1 ((hx.sup hy).unique hy fun i => sup_eq_right.2 (le i))

/-- An inequality between limits holds term by term for suitable representatives. -/
theorem exists_represents_le (le : ξ ≤ η) :
    ∃ x y, Represents x ξ ∧ Represents y η ∧ ∀ i, x i ≤ y i :=
  ⟨_, _, inf_of_le_left le ▸ ξ.represents_out.inf η.represents_out, η.represents_out,
    fun _ => inf_le_right⟩

/-- A map `f` of limits is monotone if it is computed on representatives by a monotone map `g`. -/
theorem monotone_of_represents {J : Type*} {𝒱 : Ultrafilter J} {Y : J → Type*}
    [∀ j, CatZeroCone (Y j)] [∀ j, Lattice (Y j)] [∀ j, IsSortingLattice (Y j) 2]
    {f : Ultralimit 𝒰 X → Ultralimit 𝒱 Y} {g : (∀ i, X i) → ∀ j, Y j}
    (represents : ∀ {x ξ}, Represents x ξ → Represents (g x) (f ξ)) (monotone : Monotone g) :
    Monotone f := fun _ _ le =>
  have ⟨_, _, hx, hy, le⟩ := exists_represents_le le
  (represents hx).le (represents hy) (monotone le)

/-- The inequality `d(ξ ⊓ η, ξ' ⊓ η')² + d(ξ ⊔ η, ξ' ⊔ η')² ≤ d(ξ, ξ')² + d(η, η')²` passes from the
`X i` to their ultralimit. -/
instance : IsSortingLattice (Ultralimit 𝒰 X) 2 where
  sort ξ ξ' η η' := by
    -- Both sides are limits of the same expressions in the chosen representatives.
    refine le_of_tendsto_of_tendsto' (b := 𝒰) ?_ ?_ fun i =>
      sort (ξ.out i) (ξ'.out i) (η.out i) (η'.out i)
    all_goals apply_rules (transparency := .instances) [Tendsto.add, Tendsto.pow,
      Represents.tendsto_dist, Represents.sup, Represents.inf, represents_out]

end Lattice

variable {L : Type*} [CompleteMetricLattice L]
  {x y : ℕ → RealFiltration L} {ξ η : Ultrapower (RealFiltration L)}

/-! ### Shifts, truncations and means

From here on the terms are filtrations of one lattice `L` and form sequences (`Ultrapower`). The
filtration `const c` has a single jump, at `c`, and `ofConst _ z` is the class of the constant
sequence `z`. -/

variable (ξ) in
/-- The *shift* of `ξ` by `c`: all jumps move up by `c`. -/
def shift (c : ℝ) : Ultrapower (RealFiltration L) := ξ ∔ ofConst _ (const c)

variable (ξ) in
/-- The truncation of `ξ` to `[-R, R]`: jumps outside this interval move to its nearer end. -/
def truncate (R : ℝ≥0) : Ultrapower (RealFiltration L) :=
  ξ ⊓ ofConst _ (const R) ⊔ ofConst _ (const (-R))

variable (ξ) in
/-- The mean of `ξ`, defined as its inner product with the filtration that has a single jump, at
`1`. It is the limit of the means of the terms of any representative (`Represents.tendsto_mean`). -/
def mean : ℝ := ⟪ξ, ofConst _ (const (L := L) 1)⟫

namespace Represents

variable (hx : Represents x ξ)
include hx

/-- The termwise shift of a representative represents the shift. -/
theorem shift (c : ℝ) : Represents (fun i => (x i).shift c) (ξ.shift c) := by
  simpa only [coneAdd_const] using! hx.coneAdd (.const (RealFiltration.const c))

/-- The termwise truncation of a representative represents the truncation. -/
theorem truncate (R : ℝ≥0) : Represents (fun i => (x i).truncate R) (ξ.truncate R) :=
  (hx.inf (.const _)).sup (.const _)

/-- The means of the terms of a representative tend to the mean of the limit. -/
theorem tendsto_mean : Tendsto (fun i => (x i).mean) (hyperfilter ℕ) (𝓝 ξ.mean) := by
  simpa only [inner_const_right, one_mul] using! hx.tendsto_inner (.const (RealFiltration.const 1))

end Represents

/-! ### Laws that pass to the limit -/

variable (ξ η)

/-- The sum `ξ ∔ η`, twice the midpoint of `ξ` and `η`, is monotone in `η`. -/
theorem monotone_coneAdd : Monotone (ξ ∔ ·) :=
  monotone_of_represents (ξ.represents_out.coneAdd ·) fun _ _ le i => coneAdd_mono le_rfl (le i)

/-- Shifting `η` by `c` adds `c` times the mean of `ξ` to `⟪ξ, η⟫`. -/
theorem inner_shift (c : ℝ) : ⟪ξ, η.shift c⟫ = ⟪ξ, η⟫ + c * ξ.mean :=
  have ⟨hx, hy⟩ := And.intro ξ.represents_out η.represents_out
  tendsto_nhds_unique (hx.tendsto_inner (hy.shift c)) <| by
    simpa only [RealFiltration.inner_shift] using
      (hx.tendsto_inner hy).add (hx.tendsto_mean.const_mul c)

/-- **Limits of filtrations form a valued lattice**, with the mean as dimension. So `relVal ξ η` is
`mean ξ - mean (ξ ⊓ η)`, like `E (X - Y)⁺`. The mean of limits need not be strictly increasing: a
jump at `i` on a part of dimension `1 / i²` has norm `1`, and its mean tends to `0`. -/
instance : ValuedLattice (Ultrapower (RealFiltration L)) where
  val := mean
  val_sup_add_val_inf ξ η :=
    have ⟨hx, hy⟩ := And.intro ξ.represents_out η.represents_out
    tendsto_nhds_unique ((hx.sup hy).tendsto_mean.add (hx.inf hy).tendsto_mean) <| by
      simpa only [mean_sup_add_mean_inf] using hx.tendsto_mean.add hy.tendsto_mean
  val_mono _ _ le :=
    have ⟨_, _, hx, hy, le⟩ := exists_represents_le le
    le_of_tendsto_of_tendsto' hx.tendsto_mean hy.tendsto_mean fun i => mean_mono (le i)

/-- Truncation does not increase distances. -/
theorem dist_truncate_le (R : ℝ≥0) : dist (ξ.truncate R) (η.truncate R) ≤ dist ξ η := by
  grw [truncate, truncate, dist_sup_le, dist_inf_le]
  simp

/-- The truncation at `r`, multiplied by `ϱ`, lies between the constants `-R` and `R` if
`ϱ r ≤ R`. -/
theorem smul_truncate_mem_Icc {ϱ r : ℝ≥0} {R : ℝ} (le : ϱ * r ≤ R) :
    ϱ • ξ.truncate r ∈ Set.Icc (ofConst _ (const (-R))) (ofConst _ (const R)) :=
  -- The bounds hold for each term of a representative, so they pass to the limit.
  have hx : Represents (fun i => ϱ • (ξ.out i).truncate r) (ϱ • ξ.truncate r) :=
    (ξ.represents_out.truncate r).smul ϱ
  have bounded (i) : const (-R) ≤ ϱ • (ξ.out i).truncate r ∧ ϱ • (ξ.out i).truncate r ≤ const R :=
    ((isBounded_truncate (ξ.out i) r).smul ϱ).mono le
  ⟨(Represents.const _).le hx fun i => (bounded i).1, hx.le (.const _) fun i => (bounded i).2⟩

end CatZeroCone.Ultralimit
