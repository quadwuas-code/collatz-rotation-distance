import Lib.Convex.Bounded
import Lib.LinearAlgebra.Denominator.FractionField
import New.Foundations.RankModule.LogVolume
import New.Model.Gaussian.Profile.Frame

/-!
# Convex and Gaussian log volumes

This file belongs to step 3, the Gaussian model, and defines its central notion: a *log volume*
(`ConvexLogVolume`, which extends the `LogVolume` of `RankModule.LogVolume`) of matrices whose
columns are labelled by Gaussian variables, an abstract log
determinant. In the folder `LogVolume` read this file, then `Convexity` (a lemma on ordered sets),
then `Realization`, the main file, which finds lattices for a log volume. The folder `Rank` produces
log volumes as slopes of ranks, and `Model` turns a log volume into a Gaussian model.

Let `O` be a commutative ring. A *label* `(x, β)` is a profile (`PartitionProfile`), which plays a
centred Gaussian variable `X`, with a real *shift* `β`; it names `X + β`. `ConvexLogVolume` lists
the rules, and `GaussianLogVolume` adds homogeneity and the bounds that make `X` neither too large
nor zero.

The letters of the following picture occur in no statement. Let `O` map to a valuation ring `R`
whose fraction field `L` has an element `π ^ s` of valuation `s` for each real `s`, and let
`o = R ^ N` be the base lattice in `L ^ N`. For a basis `eₖ` of `o` give the lattice spanned by the
`π ^ (-aₖ) eₖ` the log volume `(∑ aₖ) / N`, the mean of a variable with the values `aₖ`. A profile
`x` names such a lattice `U(x)` of log volume `0`, in a basis that depends on `x`, and `U(0) = o`. A
surjective matrix with `ρ` rows and columns `vᵢ` labelled `(xᵢ, βᵢ)` names the lattice
`∑ vᵢ π ^ (-βᵢ) U(xᵢ)` in `(L ^ N) ^ ρ`, and is given its log volume. Example: the row `(1 1)` with
the labels `(x, β)`, `(0, r)` names the span of the `π ^ (-max (aₖ + β) r) eₖ`, of log volume
`E max (X + β, r)`. So sums of lattices imitate maxima of variables. `Realization` makes the picture
exact for the matrices `[v | 1]`, with abstract lattices. So a log volume is a number attached to a
lattice, or to a labelled matrix that names it.
-/

open Matrix Finset ValuedModule Discrete
open scoped NNReal

noncomputable section

namespace Gaussian

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ]

/-! ### The order on labels, and two special values -/

/-- Profiles are compared only for equality, as no inclusion between the lattices `U(x)` of
different profiles is claimed. So in the product order a label is below another if the profiles
agree and its shift is at most the other. -/
instance : Preorder PartitionProfile where
  le := Eq
  le_refl := .refl
  le_trans _ _ _ := .trans

/-- The bordered matrix `[v | 1]`: the columns of `v` followed by those of the identity. It is
surjective for every `v` and describes a sum `v A + B`. -/
abbrev _root_.Matrix.bordered [DecidableEq ρ] (v : Matrix ρ κ O) : Matrix ρ (κ ⊕ ρ) O :=
  v.fromCols 1

/-- The matrix `[v | 1]` is surjective. -/
theorem _root_.Matrix.bordered_mulVec_surjective [DecidableEq ρ] (v : Matrix ρ κ O) :
    v.bordered.mulVec.Surjective :=
  fun y => ⟨Sum.elim 0 y, by simp⟩

variable (f : LogVolume O Label)

/-- The *pair log volume*: the value of `f` on the row `(1 1)` whose two columns carry the labels
`p = (x, β)` and `(0, r)`. It stands for the log volume of `π ^ (-β) U(x) + π ^ (-r) o`, and for
`E max (X + β, r)`, as the head of the file works out. The tail bounds of `GaussianLogVolume` are
stated with it. -/
def _root_.ValuedModule.LogVolume.pairLogVolume (p : Label) (r : ℝ) : ℝ :=
  f (1 : Matrix Unit Unit O).bordered (Sum.elim (fun _ => p) fun _ => (0, r))

/-- The log volume `f` treats the scalar `a` as having valuation at least `e`: the row `(a 1)` with
the labels `(0, 0)`, `(0, -e)` has the same value as its second column alone, which is `-e` for a
convex log volume. In the picture of the head the lattices `a o + π ^ e o` and `π ^ e o` have the
same log volume, so `a o ≤ π ^ e o` (`ConvexLogVolume.smul_mem_hom`). This ties the local log volume
at a prime `𝔭` to the valuation: in `LocalLogVolumeFamily` it holds for `a ∈ 𝔭 ^ e`. -/
def _root_.ValuedModule.LogVolume.HasOrderGE (a : O) (e : ℝ) : Prop :=
  f (a • 1 : Matrix Unit Unit O).bordered (Sum.elim 0 fun _ => (0, -e)) =
    f (1 : Matrix Unit Unit O) fun _ => (0, -e)

/-! ### Convex and Gaussian log volumes -/

variable (O) in
/-- **Convex log volume.** A real function `J = vol` of matrices over `O` with a label `(xᵢ, βᵢ)` on
each column `vᵢ`; it imitates the log volume of `∑ vᵢ π ^ (-βᵢ) U(xᵢ)`. It has the three rules of
`LogVolume`, in which `v`, `v'` are surjective:
* `J (l v θ) p' ≤ J v p` if `l v θ` is surjective with as many rows as `v`, and `θ k i ≠ 0` only if
  `p' i ≤ p k` (the same profile, and at most the shift);
* `J v p + J v' p' ≤ J [[v, u], [0, v']] (p, p')` for every block `u`;
* equality holds in the second rule for `u = 0`, for all `v`, `v'`.

It is also the sum of the shifts on identity matrices and, on surjective matrices, convex in the
labels and invariant under the symmetries of profiles. Example, all `U(x) = o`: for surjective `v`
the maximum of `∑ i ∈ I, βᵢ - ord (det v_I)` over the sets `I` of columns that form a square matrix
`v_I` with as many rows as `v` and nonzero determinant, for the valuation `ord` of `R` in the head
of the file. -/
structure ConvexLogVolume extends LogVolume O Label where
  /-- On the identity matrix, which describes a product of the lattices, the log volume is the sum
  of the shifts. -/
  one : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Label),
    vol (1 : Matrix ι ι O) p = ∑ i, (p i).2
  /-- Moving all profiles by one symmetry does not change the value on a surjective matrix. The
  symmetries are generated by the local permutations of the sample space (`LocalPerm`) and the
  rotations `X ↦ a X + b X'`, with `X'` an independent copy, `a, b ≥ 0` and `a ^ 2 + b ^ 2 = 1`. -/
  invariant : ∀ (g : PartitionProfile.Symmetry) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ O}, v.mulVec.Surjective → ∀ p, vol v (g • p) = vol v p
  /-- The value on a surjective matrix is convex in the coefficients and shifts of the columns. Here
  `frames g` gives column `i` the label `(g i • ofCoeffs ξ, β)` with the coordinates `(ξ, β)`, where
  `ofCoeffs ξ` is the profile with the real coefficients `ξ` and `g i` is a fixed permutation of the
  patterns on finitely many sites (`LocalPerm`). -/
  convexOn : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ O}, v.mulVec.Surjective →
    ∀ g : κ → LocalPerm, ConvexOn ℝ .univ (vol v <| frames g ·)

/-- Raising all shifts by `c` adds `c` for each row of a surjective matrix, as multiplying a lattice
by `π ^ (-c)` adds `c` times its rank to the log volume. -/
theorem ConvexLogVolume.raise (J : ConvexLogVolume O) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (p) (c : ℝ) : J.vol v (c +ᵥ p) = J.vol v p + Fintype.card ρ * c := by
  -- In coordinates the log volume is a convex function `f`. On the line of the constant labels
  -- `(0, t c)` it is at most the log volume of the identity matrix, which is linear in `t`.
  classical
  obtain ⟨g, a, rfl⟩ := exists_frames p
  let f (a) := J.vol v (frames g a)
  let e : κ → (Site →₀ ℝ) × ℝ := fun _ => (0, c)
  have line (t : ℝ) := calc f (t • e)
    _ = J.vol v fun _ => (0, t * c) := by simp [f, e, frames.eq_unfold]
    _ ≤ J.vol (1 : Matrix ρ ρ O) fun _ => (0, t * c) :=
        J.vol_le_of_ker_mul_le_ker v .const (by simpa) hv (by simp) rfl
    _ = t * (Fintype.card ρ * c) := by simp [J.one, mul_left_comm]
  have parallel : f (a + e) = f a + Fintype.card ρ * c :=
    (J.convexOn hv g).apply_add_eq_of_le_on_line line a
  simpa [f, e, frames.eq_unfold, frame] using! parallel

variable (O) in
/-- **Gaussian log volume.** A convex log volume that is homogeneous, and for which the variable `X`
of the profile with coefficients `ξ` has about the size of a Gaussian variable of the variance
`siteVariance ξ = ∑ ξₙ ^ 2 log qₙ`. Over a field such a log volume has a Gaussian model
(`GaussianLogVolume.model`). -/
structure GaussianLogVolume extends ConvexLogVolume O where
  /-- Multiplying all profiles and shifts by `c > 0` multiplies the value on surjective matrices by
  `c`. In the picture this holds if `R` is a ring of series in `π` over the field `O`: all nonzero
  entries are units, and `π ↦ π ^ c` is a symmetry. It fails for the local log volume at a prime, as
  `βᵢ - ord (det v_I)` is not homogeneous in the `βᵢ`. -/
  homogeneous : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ O}, v.mulVec.Surjective →
    ∀ c > (0 : ℝ≥0), ∀ p, vol v (c • p) = c * vol v p
  /-- A bound of Chernoff's type for the upper tail, `E max (X + β, 0) ≤ E exp (X + β)`: for
  `a = (ξ, β)` the right side is `laplace a = exp (β + siteVariance ξ / 2)`. -/
  pairLogVolume_zero_le : ∀ g a, toLogVolume.pairLogVolume (frame g a) 0 ≤ laplace a
  /-- Non-degeneracy, a lower bound for the lower tail: for the variance twelve,
  `exp (-5) ≤ E max (X + 1, 0) - E max (X + 1, -5)`. The difference is at most `5 P (X < -1)`, so
  `X` is not zero; this excludes the example with all `U(x) = o`. Its one use is
  `GaussianLogVolume.variance_le` (in `Model.OfLogVolume`): the squared norm of the filtration of
  `x` is at least a constant times the variance, so the model is not zero. The numerals are those
  that the laws of ranks give in `Rank.Tails`; they are not sharp. -/
  le_pairLogVolume_sub : ∀ g ξ, siteVariance ξ = 12 →
    letI M := toLogVolume.pairLogVolume (frame g (ξ, 1))
    Real.exp (-5) ≤ M 0 - M (-5)

end Gaussian
