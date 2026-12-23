import Lib.LinearAlgebra.Determinant.Cramer
import Lib.Height.Combination

/-!
# Heights in linear algebra

This file bounds the heights of determinants and of solutions of linear systems. Entries lie in
a number field, and heights are absolute logarithmic heights of projective points.

An `m × m` determinant is a sum of `m!` signed products with one entry from each row. This bounds it
at each place (`AbsoluteValue.det_le_exp`, in `Lib.NumberField.Place.Basic`). Averaged over the
places, it shows that a family of determinants whose `i`-th rows together have height at most `H`,
for each `i`, has height at most `m (H + log m)` (`Matrix.absLogHeight_det_le`). By Cramer's rule, a
system in `n` unknowns with rows of height at most `H` has, if its kernel is nonzero, a nonzero
solution of height at most `n (H + log n)` (`Matrix.exists_ne_zero_mulVec_eq_zero_absLogHeight_le`).
These bounds are used in `Lib.Approximation` and for the height gap in `Lib.Height.Lehmer`.

Reference: Bombieri, Gubler, *Heights in Diophantine Geometry*, 2006.
-/

open Real NumberField

/-! ### Determinants -/

/-- The bound `log n! ≤ n²` for the number of terms in the determinant of an `n × n` matrix. -/
theorem Real.log_factorial_le_sq (n : ℕ) : log n.factorial ≤ n ^ 2 :=
  calc log n.factorial ≤ log ((n : ℝ) ^ n) :=
        log_le_log (by positivity) (mod_cast n.factorial_le_pow)
    _ = n * log n := log_pow n n
    _ ≤ n ^ 2 := by grw [log_le_self n.cast_nonneg, sq]

namespace Matrix

variable {K σ m n : Type*} [Field K] [NumberField K] [Finite σ] {H : ℝ}

/-- Let `M s` be finitely many `m × m` matrices. For each `i` let the point whose coordinates are
the entries of all `i`-th rows have height at most `H`. Then the point with coordinates `det (M s)`
has height at most `m (H + log m)`. -/
theorem absLogHeight_det_le [Fintype m] [DecidableEq m] {M : σ → Matrix m m K}
    (row_le : ∀ i, absLogHeight (fun (s, j) ↦ M s i j) ≤ H) :
    absLogHeight (fun s ↦ (M s).det) ≤ Fintype.card m * (H + log (Fintype.card m)) := by
  -- The height of the `i`-th rows `x i` is the mean of the local bounds `a w i` for their entries.
  let x (i) : σ × m → K := fun (s, j) ↦ M s i j
  let a (w : Place K) (i) := log (⨆ k, w.abs (x i k))
  have det_le (w : Place K) (s) :
      w.abs (M s).det ≤ exp (∑ i, a w i + w.arch * log (Fintype.card m).factorial) := by
    have entry_le (i j) : w.abs (M s i j) ≤ exp (a w i + 0) := by
      simpa using w.abs_le_exp_log_iSup (x i) (s, j)
    simpa using w.abs.det_le_exp entry_le
  calc _ ≤ ∑ i, absLogHeight (x i) + log (Fintype.card m).factorial := by
        obtain zero | ne := eq_or_ne (fun s ↦ (M s).det) 0
        · rw [zero, absLogHeight_zero]
          positivity [Fintype.sum_nonneg fun i ↦ absLogHeight_nonneg (x i)]
        · grw [absLogHeight_le_placeAverage ne det_le, placeAverage_add, placeAverage_sum,
            placeAverage_arch_mul]
          simp only [a, absLogHeight_eq_placeAverage, le_rfl]
    _ ≤ _ := by
        -- Use `m! ≤ m ^ m`.
        grw [row_le, Nat.factorial_le_pow]
        simp [mul_add]

/-- The determinant of an `m × m` matrix with rows of affine height at most `H` has height at most
`m (H + log m)`. -/
theorem absLogHeight₁_det_le [Fintype m] [DecidableEq m] {A : Matrix m m K}
    (hA : ∀ i, affineAbsLogHeight (A i) ≤ H) :
    absLogHeight₁ A.det ≤ Fintype.card m * (H + log (Fintype.card m)) := by
  -- This is the height of the point `(det A : det 1)`. The entries in the rows `i` of `A` and `1`
  -- are zero or coordinates of `(1 : A i)`.
  have row_le (i) : absLogHeight (fun (s, j) ↦ ![A, 1] s i j) ≤ H := by
    refine (absLogHeight_le_of_range_subset ?_).trans (hA i)
    simp +contextual [Option.exists, Matrix.one_apply, or_iff_not_imp_left]
  simpa using (absLogHeight₁_div_le_absLogHeight _ 0 1).trans (absLogHeight_det_le row_le)

/-- The columns of the adjugate of an `m × m` matrix with rows of height at most `H` have height at
most `m (H + log m)`. -/
theorem absLogHeight_adjugate_le [Fintype m] [DecidableEq m] {G : Matrix m m K}
    (hG : ∀ i, absLogHeight (G i) ≤ H) (j : m) :
    absLogHeight (G.adjugate.col j) ≤ Fintype.card m * (H + log (Fintype.card m)) := by
  -- The entries are determinants of `G` with the row `j` replaced by a unit vector.
  rw [show G.adjugate.col j = fun l ↦ (G.updateRow j (Pi.single l 1)).det from
    funext (adjugate_apply G · j)]
  refine absLogHeight_det_le fun i ↦ le_trans ?_ (hG i)
  obtain rfl | ne := eq_or_ne i j
  · grw [← absLogHeight_nonneg (G i)]
    exact (absLogHeight_eq_zero_of_eq_zero_or_one (by simp [Pi.single_apply, em'])).le
  · exact absLogHeight_le_of_range_subset (by simp [ne])

/-! ### Linear systems -/

/-- **Cramer's rule with heights.** If a matrix has `n` columns, rows of height at most `H ≥ 0` and
a nonzero kernel, then the kernel contains a nonzero vector of height at most `n (H + log n)`. The
sign of `H` matters only for a matrix without rows. -/
theorem exists_ne_zero_mulVec_eq_zero_absLogHeight_le [Fintype n] {A : Matrix m n K}
    (hH : 0 ≤ H) (hA : ∀ i, absLogHeight (A i) ≤ H) {y} (y_ne : y ≠ 0) (hy : A *ᵥ y = 0) :
    ∃ x ≠ 0, A *ᵥ x = 0 ∧ absLogHeight x ≤ Fintype.card n * (H + log (Fintype.card n)) := by
  -- The kernel is spanned by columns of adjugates of matrices with rows of height at most `H`.
  -- These columns have small height, and one of them is nonzero.
  classical
  have units (i) : absLogHeight (Pi.single i (1 : K) : n → K) ≤ H :=
    (absLogHeight_eq_zero_of_eq_zero_or_one (by grind)).trans_le hH
  have spanned : A.mulVecLin.ker.IsSpannedBy fun v ↦
      ∃ G : Matrix n n K, (∀ i, absLogHeight (G i) ≤ H) ∧ ∃ j, v = G.adjugate.col j :=
    A.isSpannedBy_adjugate_col (T := {x | absLogHeight x ≤ H}) hA units
  obtain ⟨_, ⟨solves, G, row_le, j, rfl⟩, ne⟩ :=
    Submodule.exists_apply_ne_zero_of_mem_span (spanned hy) .id y_ne
  exact ⟨_, ne, solves, absLogHeight_adjugate_le row_le j⟩

end Matrix
