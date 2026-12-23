import Lib.CatZero.Associativity

/-!
# Opposite points of a CAT(0) cone

This file supplies a substitute for subtraction in a CAT(0) cone, used for gradings of filtrations
(`New.Foundations.Filtration.Split`) and for cancelling the filtration of a uniform random variable
from step 5 on (`New.ModP.Family.OppositeInfo`). Points `n, n'` are *opposite* (`IsOpposite`) if
`n ∔ n' = 0`, like `v` and `-v`. Then `⟪z, n⟫ + ⟪z, n'⟫ ≤ 0` for all `z`, and the pair *splits* `z`
(`Splits`: `⟪z, ·⟫` is additive on it) if and only if equality holds. For a grading `V = ⨁ V_a`, let
`n` have the jump `a` on `V_a` and `n'` the jump `-a`; they are opposite, and split the filtrations
whose steps are graded subspaces.

Main results: the points split by an opposite pair are closed under multiples and sums
(`Splits.smul` in `Lib.CatZero.Associativity`, and `Splits.coneAdd`), and on them adding `n` is a
translation: any two of them split `n` (`Splits.of_isOpposite`), so that it associates, and it is
undone by adding `n'` (`Splits.coneAdd_coneAdd_eq_self`). Idea: there `⟪n, ·⟫` is additive, since
both it and its negative `⟪n', ·⟫` are superadditive. This echoes the product decomposition of the
union of the geodesic lines parallel to a given one (Bridson–Haefliger II.2.14). An additive map
from a group gives such pairs (`splits_map_neg`).

Reference: Bridson–Haefliger, Metric Spaces of Non-Positive Curvature, 1999; Cornut, On
Harder-Narasimhan filtrations and their compatibility with tensor products, 2018.
-/

open Set NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X : Type*} [CatZeroCone X] {n n' x y z : X}

/-! ### Opposite pairs -/

/-- Two points are *opposite* if their sum is the apex, that is, the apex is their midpoint. In a
Hilbert space these are `v` and `-v`. On a tripod (`CatZeroCone`) `e₁` has the two opposites `e₂`
and `e₃`; on a half-line only the apex has an opposite. -/
def IsOpposite (n n' : X) : Prop := n ∔ n' = 0

theorem IsOpposite.symm (h : IsOpposite n n') : IsOpposite n' n := (coneAdd_comm n' n).trans h

/-- Opposite points have the same norm. -/
theorem IsOpposite.norm_eq (h : IsOpposite n n') : ‖n'‖ = ‖n‖ :=
  calc ‖n'‖ = dist n (n ∔ n') := (dist_self_coneAdd n n').symm
    _ = ‖n‖ := by rw [h, norm_def]

theorem IsOpposite.smul (h : IsOpposite n n') (a : ℝ≥0) : IsOpposite (a • n) (a • n') := by
  rw [IsOpposite, ← smul_coneAdd, h, smul_zero]

/-- The inner products of any point with two opposite points have sum at most zero. -/
theorem IsOpposite.inner_add_inner_nonpos (h : IsOpposite n n') (z : X) : ⟪z, n⟫ + ⟪z, n'⟫ ≤ 0 := by
  simpa only [show n ∔ n' = 0 from h, inner_zero_right] using inner_add_inner_le z n n'

/-- So an opposite pair splits a point, that is, `⟪z, n ∔ n'⟫ = ⟪z, n⟫ + ⟪z, n'⟫`, as soon as this
sum is at least zero. -/
theorem IsOpposite.splits_of_nonneg (h : IsOpposite n n') (nonneg : 0 ≤ ⟪z, n⟫ + ⟪z, n'⟫) :
    Splits n n' z :=
  .of_le (by rwa [h, inner_zero_right])

/-- If an opposite pair `n, n'` splits `z`, the inner products of `z` with `n` and `n'` cancel. For
nonzero points this says that the rays `z ∔ t • n` and `z ∔ t • n'` form a geodesic line, parallel
to the line through `n`, `0` and `n'` in that it stays at bounded distance. -/
theorem Splits.inner_eq_neg (hz : Splits n n' z) (h : IsOpposite n n') : ⟪z, n'⟫ = -⟪z, n⟫ := by
  rw [← add_eq_zero_iff_eq_neg', ← hz, h, inner_zero_right]

section Additive

variable {A : Type*} [AddGroup A] (f : A → X) (add : ∀ a b, f (a + b) = f a ∔ f b)
include add

/-- An additive map from a group takes `a`, `-a` to opposite points. -/
theorem isOpposite_map_neg (a : A) : IsOpposite (f a) (f (-a)) := by
  -- The sum is `f 0`, which is its own double, and the distance from `u` to `u ∔ u` is `‖u‖`.
  simpa [IsOpposite, ← add, norm_def, eq_comm] using dist_self_coneAdd (f 0) (f 0)

/-- **Opposite values cancel.** For an additive map `f` from a group, the pair `f b`, `f (-b)`
splits every value `f a`, as for vectors. -/
theorem splits_map_neg (a b : A) : Splits (f b) (f (-b)) (f a) := by
  -- Adding `f (-b)` does not increase distances; it takes `f (a + b)` to `f a` and `0` to `f (-b)`.
  have opposite := isOpposite_map_neg f add b
  have near : dist (f a) (f (-b)) ^ 2 ≤ ‖f a ∔ f b‖ ^ 2 := by
    gcongr
    simpa [← add, norm_def] using dist_coneAdd_right_le (f (a + b)) 0 (f (-b))
  rw [dist_sq_eq, norm_coneAdd_sq, opposite.norm_eq] at near
  exact opposite.splits_of_nonneg (by linarith)

end Additive

/-! ### Sums of split points -/

namespace Splits

variable (h : IsOpposite n n')
include h

/-- If `n, n'` are opposite (the standing hypothesis `h` from here on) and split `x` and `y`, then
`x, y` split `n`. So the sum of `x`, `y` and `n` is associative (`Splits.coneAdd_assoc`). -/
theorem of_isOpposite (hx : Splits n n' x) (hy : Splits n n' y) : Splits x y n := by
  -- `⟪n, x ∔ y⟫ ≤ -⟪n', x ∔ y⟫ ≤ -⟪n', x⟫ - ⟪n', y⟫ = ⟪n, x⟫ + ⟪n, y⟫`.
  have nonpos := h.inner_add_inner_nonpos (x ∔ y)
  have at_x := hx.inner_eq_neg h
  have at_y := hy.inner_eq_neg h
  simp only [inner_comm _ n, inner_comm _ n'] at at_x at_y nonpos
  exact .of_le (by linarith [inner_add_inner_le n' x y])

/-- An opposite pair that splits two points splits their sum. -/
theorem coneAdd (hx : Splits n n' x) (hy : Splits n n' y) : Splits n n' (x ∔ y) := by
  -- The products with `x ∔ y` are at least the sums of those with `x` and `y`, which cancel.
  refine h.splits_of_nonneg ?_
  grw [inner_comm _ n, inner_comm _ n', ← inner_add_inner_le, ← inner_add_inner_le]
  simp only [inner_comm n, inner_comm n']
  linarith [hx.inner_eq_neg h, hy.inner_eq_neg h]

/-- On the points split by an opposite pair `n, n'`, adding `n'` undoes adding `n`. -/
theorem coneAdd_coneAdd_eq_self (hx : Splits n n' x) : x ∔ n ∔ n' = x := by
  rw [hx.rotate.rotate.coneAdd_assoc, h, coneAdd_zero]

/-- The only point opposite to `n` that the opposite pair `n, n'` splits is `n'`. -/
theorem eq_of_isOpposite (hx : Splits n n' x) (opposite : IsOpposite n x) : n' = x := by
  rw [← hx.coneAdd_coneAdd_eq_self h, opposite.symm, zero_coneAdd]

/-- A summand of `n` has an opposite: if `n = x ∔ y`, where the opposite pair `n, n'` splits `x` and
`y`, then `x` is opposite to `y ∔ n'`. For vectors this is `y - n = -x`. -/
theorem isOpposite_coneAdd (hx : Splits n n' x) (hy : Splits n n' y) (sum : x ∔ y = n) :
    IsOpposite x (y ∔ n') := by
  rw [IsOpposite, ← (hx.symm.of_isOpposite h.symm hy.symm).coneAdd_assoc, sum, h]

end Splits

end CatZeroCone
