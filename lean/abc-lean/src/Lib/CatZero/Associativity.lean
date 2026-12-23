import Lib.CatZero.Basic

/-!
# Associativity of the sum

This file finds when the sum `x ∔ y` (twice the midpoint) of a CAT(0) cone `X` behaves like vector
addition; the later steps need this whenever they regroup a sum of filtrations. Always
`⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, x ∔ y⟫`. If equality holds, the pair `x, y` *splits* `z` (`Splits`). For
filtrations of a finite-dimensional space it means that one basis is adapted to `x`, `y` and `z`
(compare `IsFlat.exists_isDistributive`); it fails for nonzero points on the three rays of a tripod
(`CatZeroCone`).

Main result (`coneAdd_smul_coneAdd_coneAdd_smul`): if `x, y` split `z`, then
`(x ∔ s • z) ∔ (y ∔ t • z) = (x ∔ y) ∔ (s + t) • z`. It follows that `(x ∔ y) ∔ z = x ∔ (y ∔ z)`,
that the order of the three points does not matter, and that adding `z` preserves the distance
between `x` and `y`. Idea: `x ∔ y` is the only point `w` within `‖y‖` of `x` with
`⟪y, x⟫ + ‖y‖² ≤ ⟪y, w⟫` (`eq_coneAdd_of_dist_le`). The same idea gives the more general *shift law*
`eq_coneAdd_sum_smul`, which step 5 (Digits) applies to Harder–Narasimhan filtrations.
-/

open Set Filter Topology NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X Y : Type*} [CatZeroCone X] [CatZeroCone Y]

/-! ### The distance to a sum -/

/-- Adding `y` moves every point by exactly `‖y‖`. -/
theorem dist_self_coneAdd (x y : X) : dist x (x ∔ y) = ‖y‖ := by
  rw [← sq_eq_sq₀ dist_nonneg (norm_nonneg y), dist_sq_eq, norm_coneAdd_sq, inner_self_coneAdd]
  ring

theorem dist_coneAdd_self (x y : X) : dist (x ∔ y) y = ‖x‖ := by
  rw [dist_comm, coneAdd_comm, dist_self_coneAdd]

/-- The squared distance from `w` to `x ∔ y` is at most the expansion of `‖(w - x) - y‖ ^ 2` by
bilinearity. -/
theorem dist_coneAdd_sq_le (w x y : X) :
    dist w (x ∔ y) ^ 2 ≤ dist w x ^ 2 + ‖y‖ ^ 2 - 2 * (⟪y, w⟫ - ⟪y, x⟫) := by
  rw [dist_sq_eq, dist_sq_eq, norm_coneAdd_sq, inner_comm y, inner_comm y]
  linarith [inner_add_inner_le w x y]

/-- A point `w` within `‖y‖` of `x` with `⟪y, x⟫ + ‖y‖ ^ 2 ≤ ⟪y, w⟫` equals `x ∔ y`. -/
theorem eq_coneAdd_of_dist_le {w x y : X} (dist_le : dist w x ≤ ‖y‖)
    (gain : ⟪y, x⟫ + ‖y‖ ^ 2 ≤ ⟪y, w⟫) : w = x ∔ y := by
  have dist_sq_nonpos : dist w (x ∔ y) ^ 2 ≤ 0 := by
    grw [dist_coneAdd_sq_le, dist_le, ← gain]
    exact le_of_eq (by ring)
  simpa using dist_sq_nonpos

/-- A point `w` within `s ‖y‖` of `x` with `⟪y, x⟫ + s ‖y‖ ^ 2 ≤ ⟪y, w⟫` equals `x ∔ s • y`. -/
theorem eq_coneAdd_smul_of_dist_le {w x y : X} {s : ℝ≥0} (dist_le : dist w x ≤ s * ‖y‖)
    (gain : ⟪y, x⟫ + s * ‖y‖ ^ 2 ≤ ⟪y, w⟫) : w = x ∔ s • y := by
  refine eq_coneAdd_of_dist_le (by rwa [norm_smul]) ?_
  grw [inner_smul_left, inner_smul_left, norm_smul, ← gain]
  exact le_of_eq (by ring)

/-- **Shift law.** Let `h` depend on points `z i` as their sum does. If each `z i` is shifted by
`a i • n`, then `h` is shifted by `(∑ a i) • n`. The model is `h = z₁ ∔ z₂` before the shift,
`h' = (z₁ ∔ a₁ • n) ∔ (z₂ ∔ a₂ • n)` after it, and `m = n`. Here `before` says that `z₁, z₂` split
`n` (`Splits`), and the other hypotheses always hold.

In general let `z i`, `n` be points of a cone `Y` and `h`, `h'`, `m` points of a cone `X`, with
`‖m‖ = ‖n‖`, and let `a i ≥ 0`. Suppose that `dist h' h ≤ ∑ dist (z i ∔ a i • n) (z i)`, a sum equal
to `(∑ a i) ‖n‖`, that `⟪h, m⟫ ≤ ∑ ⟪z i, n⟫`, and that `∑ ⟪z i ∔ a i • n, n⟫ ≤ ⟪h', m⟫`. Then
`h' = h ∔ (∑ a i) • m`.

Two cones occur for a trivial vector bundle on `ℙ¹` with filtrations `z i` of its fibres at marked
points (a parabolic bundle). Then `h` is its Harder–Narasimhan filtration, a filtration by
subbundles, and `m` is the constant filtration with the fibre `n`
(`ParabolicBundle.hnFiltration_coneAdd_smul_eq_const`). -/
theorem eq_coneAdd_sum_smul {ι : Type*} [Fintype ι] {z : ι → Y} {n : Y} {h h' m : X} {a : ι → ℝ≥0}
    (norm_eq : ‖m‖ = ‖n‖) (dist_le : dist h' h ≤ ∑ i, dist (z i ∔ a i • n) (z i))
    (before : ⟪h, m⟫ ≤ ∑ i, ⟪z i, n⟫) (after : ∑ i, ⟪z i ∔ a i • n, n⟫ ≤ ⟪h', m⟫) :
    h' = h ∔ (∑ i, a i) • m := by
  -- Each translation adds at least `a i * ‖n‖ ^ 2` to the inner product with `n`.
  simp only [dist_comm _ (z _), dist_self_coneAdd, norm_smul, ← Finset.sum_mul] at dist_le
  have gain (i) : ⟪z i, n⟫ + a i * ‖n‖ ^ 2 ≤ ⟪z i ∔ a i • n, n⟫ := by
    grw [inner_comm _ n, inner_comm _ n, ← inner_add_inner_le, inner_smul_right, inner_self]
  have total : ⟪h, m⟫ + (∑ i, a i : ℝ) * ‖n‖ ^ 2 ≤ ⟪h', m⟫ := by
    grw [before, ← after, ← gain, Finset.sum_add_distrib, Finset.sum_mul]
  exact eq_coneAdd_smul_of_dist_le (by simpa [norm_eq] using dist_le)
    (by simpa [norm_eq, inner_comm m] using total)

/-! ### Pairs that split a point -/

section Splits

variable {x y z : X}

/-- The pair `x, y` *splits* `z` if the inner product with `z` is additive on it, as for vectors.
For filtrations of a finite-dimensional space this says that one basis is adapted to all three. Let
`S`, `T`, `U` be lines of a plane with `S ≠ T`, and let `1_S` have the jumps `1` on `S` and `0` on
the quotient. Then `1_S, 1_T` split `1_U` if `U` is `S` or `T`. For a third line they do not: both
jumps of `1_S ∔ 1_T` are `1`, so `⟪1_U, 1_S ∔ 1_T⟫ = 1`, while `⟪1_U, 1_S⟫ = ⟪1_U, 1_T⟫ = 0`. -/
abbrev Splits (x y z : X) : Prop := ⟪z, x ∔ y⟫ = ⟪z, x⟫ + ⟪z, y⟫

/-- One inequality is enough for splitting, since the reverse inequality always holds. -/
theorem Splits.of_le (h : ⟪z, x ∔ y⟫ ≤ ⟪z, x⟫ + ⟪z, y⟫) : Splits x y z :=
  h.antisymm (inner_add_inner_le z x y)

/-- A pair splits its first member. -/
theorem splits_left (x y : X) : Splits x y x := by
  rw [Splits, inner_self_coneAdd, inner_self]

theorem Splits.symm (h : Splits x y z) : Splits y x z := by
  rwa [Splits, coneAdd_comm, add_comm]

/-- A pair that splits a point splits its multiples. -/
theorem Splits.smul (h : Splits x y z) (a : ℝ≥0) : Splits x y (a • z) := by
  simp only [Splits, inner_smul_left, h, mul_add]

/-- **Regrouping.** If `x, y` split `z`, then `(x ∔ s • z) ∔ (y ∔ t • z) = (x ∔ y) ∔ (s + t) • z`
for all `s, t ≥ 0`. -/
theorem coneAdd_smul_coneAdd_coneAdd_smul (h : Splits x y z) (s t : ℝ≥0) :
    (x ∔ s • z) ∔ (y ∔ t • z) = x ∔ y ∔ (s + t) • z := by
  -- This is the shift law for the sum of two points.
  simpa using eq_coneAdd_sum_smul (z := ![x, y]) (a := ![s, t]) rfl
    (dist_le := by simpa using dist_coneAdd_coneAdd_le ..)
    (before := by simpa [inner_comm _ z] using h.le)
    (after := by simpa [inner_comm _ z] using inner_add_inner_le ..)

/-- If `x, y` split `z`, the inner product of `x ∔ s • z` and `y ∔ t • z` is multiplied out as for
vectors. -/
theorem inner_coneAdd_smul_coneAdd_smul (h : Splits x y z) (s t : ℝ≥0) :
    ⟪x ∔ s • z, y ∔ t • z⟫ = ⟪x, y⟫ + t * ⟪z, x⟫ + s * ⟪z, y⟫ + s * t * ‖z‖ ^ 2 := by
  -- Take norms in the regrouping law.
  have norms : ‖(x ∔ s • z) ∔ (y ∔ t • z)‖ ^ 2 = ‖x ∔ y ∔ (s + t) • z‖ ^ 2 := by
    rw [coneAdd_smul_coneAdd_coneAdd_smul h]
  simp only [norm_coneAdd_sq, norm_smul, inner_smul_right, inner_comm _ z, h,
    NNReal.coe_add] at norms
  linarith

/-- If `x, y` split `z`, the sum of `x`, `y` and `z` is associative. -/
theorem Splits.coneAdd_assoc (h : Splits x y z) : x ∔ y ∔ z = x ∔ (y ∔ z) := by
  simpa using (coneAdd_smul_coneAdd_coneAdd_smul h 0 1).symm

/-- If `x, y` split `z`, the summands `y` and `z` of `x ∔ y ∔ z` can be exchanged. -/
theorem Splits.coneAdd_right_comm (h : Splits x y z) : x ∔ y ∔ z = x ∔ z ∔ y := by
  rw [coneAdd_comm x y, h.symm.coneAdd_assoc, coneAdd_comm]

/-- If `x, y` split `z`, then `y, z` split `x`. So the order of the three points does not matter. -/
theorem Splits.rotate (h : Splits x y z) : Splits y z x := by
  simpa [inner_comm z] using inner_coneAdd_smul_coneAdd_smul h 0 1

/-- If a pair splits a point, so do all multiples of its members: rotate each to the last place. -/
theorem Splits.smul_pair (h : Splits x y z) (a b : ℝ≥0) : Splits (a • x) (b • y) z :=
  ((h.rotate.smul a).rotate.smul b).rotate

/-- If `x, y` split `z`, then adding `z` to both preserves their distance. -/
theorem Splits.dist_coneAdd_coneAdd (h : Splits x y z) : dist (x ∔ z) (y ∔ z) = dist x y := by
  have product : ⟪x ∔ z, y ∔ z⟫ = ⟪x, y⟫ + ⟪x, z⟫ + ⟪y, z⟫ + ‖z‖ ^ 2 := by
    simpa [inner_comm z] using inner_coneAdd_smul_coneAdd_smul h 1 1
  simp only [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, norm_coneAdd_sq, product]
  ring

end Splits

/-- Adding `s • v` and then `t • v` is the same as adding `(s + t) • v`. -/
theorem coneAdd_smul_coneAdd_smul (x v : X) (s t : ℝ≥0) : x ∔ s • v ∔ t • v = x ∔ (s + t) • v := by
  simpa using coneAdd_smul_coneAdd_coneAdd_smul (x := x) (y := 0) (by simp [Splits]) s t

end CatZeroCone
