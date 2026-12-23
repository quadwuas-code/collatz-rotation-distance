import New.Model.Gaussian.Profile.Frame
import New.Model.Gaussian.LogVolume.Basic

/-!
# Gaussian ranks

This folder is the middle of step 3 (Gaussian model): it makes a log determinant for matrices whose
columns carry Gaussian weights. This file gives the laws of a real-valued rank of such matrices.
`Edge`, `MatrixLayout` and `Existence` build one from the functional of step 2 (main theorem
`profileRank`). `DilationSlope` and `Tails` multiply the labels by `t` and take the slope at
`t = 0`, as `∑ σᵢ ^ t` gives `∑ log σᵢ`; a mean of such slopes is a Gaussian log volume
(`ProductFormula.MeanSlope`). Read the files in this order.

Entries lie in a commutative ring `O`. A label is a profile (`PartitionProfile`), which stands for a
centred Gaussian variable, with a real shift. Rows have labels `b`, with variables `Y` and shifts
`β`; columns have labels `a`, with variables `X` and shifts `α` (where only columns have labels,
their shift is `β`). The shift is a log weight, and the rank is a real number attached to a labelled
matrix, not the dimension of a `RankModule`.

* `GaussianRank`: the laws.
* `rotate`, `rotate_comm`: a convex log volume must be invariant under rotations, which imitate
  `X ↦ c₀ X + c₁ X'` for an independent copy `X'` and `c₀² + c₁² = 1`. A rotated rank is a rank and
  rotations commute, so `ProductFormula.InvariantMean` can average over them.
* `dilationSlope`: the difference quotient in `t`, a log volume, studied in `DilationSlope`.
* `convexOn` to `rank_const_le`: consequences of the laws, from which `DilationSlope`, `Tails` and
  `ProductFormula.Rank` get bounds that hold for all ranks.
-/

open Matrix Filter Discrete Discrete.PartitionProfile Real
open scoped NNReal

noncomputable section

namespace Gaussian

/-- A Gaussian rank: a real function `N(b; a; m)` of matrices `m` with row labels `b` and column
labels `a`. A label is below another if they have one profile and its shift is at most the other.
Three laws come from `SylvesterRank`, and three more are the fields below.
* `rank_mul_mul_le`: `N(b'; a'; p m q) ≤ N(b; a; m)` if `b' k' ≤ b k` where `p k' k ≠ 0` and
  `a' i' ≤ a i` where `q i i' ≠ 0`. So a new row or column is a combination of old ones with its
  profile and at least its shift.
* `rank_sum_le`: `N(b; a; ∑ mⱼ) ≤ ∑ N(b; a; mⱼ)`.
* `sum_le_rank`: a block triangular matrix has at least the sum of the ranks of its diagonal blocks.

All profiles zero, `O` a field: such operations reduce `m` to a matrix with entries `0`, `1` and at
most one `1` in each row and column, and the rank is the sum of `exp (α i + β k)` over its ones.
These terms are non-archimedean singular values `σ`: the absolute values of the elementary divisors
of the matrix `m k i * π ^ (-α i - β k)`, where `|π| = exp (-1)` and `O` is trivially valued.
Multiplying the shifts by `t` gives `∑ σ ^ t`. The identity has the rank `∑ exp (α i + β i)`, and
the row `(1 1)` with `β = 0` has the rank `exp (max (α 0) (α 1))`.

With profiles, picture the expectation of this sum for the random shifts `α + X` and `β - Y`. The
sign: `m` maps the lattice `⨁ π ^ (-α - X) o` of the columns to `⨁ π ^ (β - Y) o` of the rows, so
equal profiles on both sides cancel. The laws make the picture exact for identity matrices whose
`i`-th row and column lie in one frame (`rank_one`); elsewhere it is a guide. Example: let the
column of the matrix `(1)` have the coefficient `c` at one site with `q` symbols, and all shifts be
zero. The rank is `q ^ (c² / 2)` if the row profile is zero, and `1` if it is that of the column.

In the fields `frame g (ξ, α)` is the label of shift `α` whose profile has the real coefficients `ξ`
after the local permutation `g` (a permutation of the sample space that involves finitely many
sites); `frames g z` is the family of the `frame (g i) (z i)`; and
`laplace (ξ, α) = exp (α + Q / 2)` for the variance `Q = siteVariance ξ`. -/
@[ext] structure GaussianRank (O : Type) [CommRing O] extends SylvesterRank O Label where
  /-- Fix a frame for each row and column. The rank is jointly convex in their coefficients and
  shifts; `z.1` holds those of the rows and `z.2` those of the columns. -/
  convexOn_prod : ∀ {κ ι} [Fintype κ] [Fintype ι] (g : κ → LocalPerm) (g' : ι → LocalPerm) m,
    ConvexOn ℝ .univ fun z : _ × _ => rank (frames g z.1) (frames g' z.2) m
  /-- For a row `b = (η, β)` and a column `a = (ξ, α)` in one frame the matrix `(1)` has the rank
  `exp (α + β + siteVariance (ξ - η) / 2)`, which is `E exp (X - Y + α + β)`. -/
  rank_frame_one : ∀ g b a, rank (fun _ : Unit => frame g b) (fun _ : Unit => frame g a) 1 =
    laplace (a.1 - b.1, a.2 + b.2)
  /-- The rank does not change if one local permutation moves the profiles of all rows and
  columns. -/
  rank_localPerm_smul : ∀ {κ ι} [Fintype κ] [Fintype ι] (g : LocalPerm) (b : κ → Label)
    (a : ι → Label) m, rank (g • b) (g • a) m = rank b a m

namespace GaussianRank

open Symmetry (rotation)

variable {O : Type} [CommRing O] (N : GaussianRank O)

/-- **Rotation of a rank.** Rotate the profiles of all rows and columns, `x ↦ c₀ x ⊕ c₁ x` for
`c₀, c₁ ≥ 0` with `c₀² + c₁² = 1` (`Symmetry.rotation`), and then take the rank. This is a
Gaussian rank again. Labels with one profile keep one profile, which gives the three Sylvester laws.
Rotations map frames linearly to frames, keep variances, and turn the action of one local
permutation into that of another. -/
def rotate (c : UnitPair) : GaussianRank O where
  rank b a := N.rank (rotation c • b) (rotation c • a)
  rank_mul_mul_le m _ _ hp hq := N.rank_mul_mul_le m
    (hp · · · |>.imp_left (congrArg (rotation c • ·)))
    (hq · · · |>.imp_left (congrArg (rotation c • ·)))
  rank_sum_le _ _ := N.rank_sum_le _ _
  sum_le_rank _ _ := N.sum_le_rank _ _
  convexOn_prod g g' m := by
    choose k hk using exists_map_rotate_frame
    let T := (rotateCoeffs c).prodMap (.id (M := ℝ))
    simpa only [Pi.smul_def, frames, hk] using!
      (N.convexOn_prod (k ∘ g) (k ∘ g') m).comp_linearMap (.prodMap (T.compLeft _) (T.compLeft _))
  rank_frame_one g b a := by
    obtain ⟨k, hk⟩ := exists_map_rotate_frame g
    simp [Pi.smul_def, hk, N.rank_frame_one, laplace, ← map_sub, siteVariance_rotateCoeffs]
  rank_localPerm_smul g b a m := by
    -- The local permutation `k` moves the rotated profiles as `g` moves the profiles.
    obtain ⟨k, hk⟩ := exists_smul_rotate g
    have moved (p : Label) : k • rotation c • p = rotation c • g • p := Prod.ext (hk ..) rfl
    simpa only [Pi.smul_def, moved] using
      N.rank_localPerm_smul k (rotation c • b) (rotation c • a) m

/-- Two rotations of a Gaussian rank commute. -/
theorem rotate_comm (c d) : (N.rotate c).rotate d = (N.rotate d).rotate c := by
  -- One local permutation exchanges the two orders in all rows and columns.
  ext _ _ _ _ b a m
  obtain ⟨k, exchanged⟩ := exists_smul_rotate_rotate d c (Sum.elim b a · |>.1)
  have rows : k • rotation d • rotation c • b = rotation c • rotation d • b :=
    funext fun j => Prod.ext (exchanged (.inl j)) rfl
  have columns : k • rotation d • rotation c • a = rotation c • rotation d • a :=
    funext fun i => Prod.ext (exchanged (.inr i)) rfl
  simp only [rotate]
  rw [← rows, ← columns, N.rank_localPerm_smul]

variable {κ ι ι' : Type} [Fintype κ] [Fintype ι] [Fintype ι']

/-- The dilation slope `(N(t) - ρ) / t`, where `N(t)` is the rank of `v` with all row labels
`(0, 0)` and with the profiles and shifts of the column labels `p` multiplied by the scale `t`, and
`ρ` is the number of rows (in the code, their type). For surjective `v` one has `N(0) = ρ`, so this
is the difference quotient at zero. The rank `N(t)` imitates `∑ σ ^ t`, whose derivative at `t = 0`
is a log determinant. Example: for the identity with columns of shift `α i` and variance `Q i` it is
`∑ exp (t α i + t² Q i / 2)`, and the slope tends to `∑ α i`. At each scale the slope obeys
the three rules of a log volume, by the three laws of a Sylvester rank. -/
def dilationSlope (t : ℝ≥0) : ValuedModule.LogVolume O Label where
  vol ρ _ _ _ v p := (N.rank 0 (t • p) v - Fintype.card ρ) / t
  mul_mul_le l v θ p p' le card _ _ := by
    -- Any `l` may act on the rows, and dilations preserve the order of the labels.
    have rank_le : N.rank 0 (t • p') (l * v * θ) ≤ N.rank 0 (t • p) v :=
      N.rank_mul_mul_le v .const fun k k' ne =>
        (le k k' ne).imp (congrArg (_ • ·)) (mul_le_mul_of_nonneg_left · t.2)
    exact div_le_div_of_nonneg_right (by grw [rank_le, card]) t.2
  add_le {_ _ _ _ _ _ _ _ v} u v' p p' _ _ := by
    -- Ranks are superadditive on block triangular matrices, and the numbers of rows add.
    have le_rank : N.rank 0 (t • p) v + N.rank 0 (t • p') v' ≤
        N.rank 0 (t • Sum.elim p p') (fromBlocks v u 0 v') := by
      convert N.le_rank_triangular (u := u) .. <;> simp [funext_iff]
    simp only [← add_div, ← add_sub_add_comm]
    exact div_le_div_of_nonneg_right (by grw [le_rank, Fintype.card_sum, Nat.cast_add]) t.2
  fromBlocks_eq p p' := by
    -- Ranks are additive on block diagonal matrices.
    simp only [← add_div, ← add_sub_add_comm, ← N.rank_fromBlocks_zero_zero]
    congr! <;> simp [funext_iff]

/-- For fixed row labels the rank is convex in the coefficients and shifts of the columns, for a
fixed frame in each column. -/
theorem convexOn (b : κ → Label) (g : ι → LocalPerm) (m : Matrix κ ι O) :
    ConvexOn ℝ .univ fun a => N.rank b (frames g a) m := by
  obtain ⟨g', b, rfl⟩ := exists_frames b
  exact (N.convexOn_prod g' g m).comp_affineMap (.prod (.const ℝ _ b) (.id ..))

/-- Multiply the labels of some columns by `θ ≤ 1`. The rank is then at most `1 - θ` times that at
the scale `0` plus `θ` times that at the scale `1`, a case of convexity (`convexOn`). -/
theorem rank_smul_le {θ : ℝ≥0} (le_one : θ ≤ 1) (b : κ → Label) (a : ι → Label)
    (a' : ι' → Label) (m) : N.rank b (Sum.elim a (θ • a')) m ≤
      (1 - θ) * N.rank b (Sum.elim a 0) m + θ * N.rank b (Sum.elim a a') m := by
  obtain ⟨g, z, rfl⟩ := exists_frames a
  obtain ⟨g', z', rfl⟩ := exists_frames a'
  -- In the frames `(g, g')` the three families of labels have the coordinates `(z, θ z')`,
  -- `(z, 0)` and `(z, z')`, and the first is a mean of the other two.
  have labels (w) : Sum.elim (frames g z) (frames g' w) = frames (Sum.elim g g') (Sum.elim z w) :=
    by simp [funext_iff]
  have mean : Sum.elim z (θ • z') = (1 - θ : ℝ) • Sum.elim z 0 + (θ : ℝ) • Sum.elim z z' := by
    simp [funext_iff, ← add_smul, NNReal.smul_def]
  have origin : 0 = frames g' 0 := by simp
  rw [← frames_smul, origin, labels, labels, labels, mean]
  exact (N.convexOn b _ m).2 trivial trivial (sub_nonneg.2 le_one) θ.2 (sub_add_cancel ..)

/-- The rank of an identity matrix is the sum of the ranks of its diagonal entries. In this
statement `β i` and `α i` are pairs (coefficients, shift): the coordinates of the `i`-th row and
column in the frame of `g i`. So the ranks of the entries are those of `rank_frame_one`. -/
theorem rank_one [DecidableEq ι] (g : ι → LocalPerm) (β α) :
    N.rank (frames g β) (frames g α) (1 : Matrix ι ι O) =
      ∑ i, laplace ((α i).1 - (β i).1, (α i).2 + (β i).2) :=
  (N.toSylvesterRank.rank_one ..).trans (Finset.sum_congr rfl fun _ _ => N.rank_frame_one ..)

/-- Let all labels lie in the frame of `g`, with the coordinates `b k` for the rows and the same `q`
for all columns. Then no matrix has a larger rank than the identity on its rows. -/
theorem rank_const_le (g b q) (m : Matrix κ ι O) : N.rank (frame g ∘ b) (fun _ => frame g q) m ≤
    ∑ k, laplace (q.1 - (b k).1, q.2 + (b k).2) := by
  classical
  simpa [← N.rank_one (fun _ => g) b fun _ => q] using!
    N.rank_mul_right_le (frame g ∘ b) (fun _ => frame g q) _ 1 m .const

end GaussianRank

end Gaussian
