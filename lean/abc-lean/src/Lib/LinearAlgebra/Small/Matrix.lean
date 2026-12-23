import Lib.Combinatorics.CardBound
import Lib.LinearAlgebra.Small.EntryBound
import Lib.LinearAlgebra.Determinant.MaximalMinors
import Lib.LinearAlgebra.Integral.IntegerMatrix
import Lib.LinearAlgebra.Rank.Basic
import Lib.LinearAlgebra.Determinant.Bounds
import Lib.Elimination.Tactic

/-!
# Matrices with small entries

This file gives effective bounds for determinants and inverses of integer matrices. Bounds are
 stated with a scale `σ` (`GrowthScale`), a fixed increasing sequence of integers `σ 0, σ 1, …`,
together with a slower sequence `σ.dim` that bounds dimensions; it satisfies
`σ s ^ σ.dim s ≤ σ (s + 1)`. If the input is at most `σ s`, a result is called small if it is at
most `σ (s + c)` for an absolute constant `c`.

There are few small integer matrices (`Matrix.exists_finset_card_le_forall_mem_of_natAbs_le`), and
their determinants are small (`GrowthScale.natAbs_det_le`). By Cramer's rule a small integer matrix
has a small inverse (`Matrix.abs_inv_apply_le_growthScale`). These bounds are used for heights of
rational subspaces and of changes of lattice basis.
-/

/-- A bound for the absolute value of an integer may be stated in `ℕ` or in `ℝ`. -/
theorem Int.natAbs_le_iff_abs_cast_le {a : ℤ} {b : ℕ} : a.natAbs ≤ b ↔ |(a : ℝ)| ≤ b := by
  rw [← Nat.cast_le (α := ℝ), Nat.cast_natAbs, Int.cast_abs]

namespace Matrix

variable {ι : Type*} [Fintype ι] {σ : GrowthScale} {s : ℕ}

/-! ### Bounded entries -/

theorem natAbs_one_apply_le {ι : Type*} [DecidableEq ι] (i j : ι) :
    ((1 : Matrix ι ι ℤ) i j).natAbs ≤ 1 := by
  simp [Matrix.one_apply, apply_ite Int.natAbs, ite_le_one]

/-- If the entries of the integer matrices `A` and `B` are at most `a` and `b` in absolute value,
then those of `A * B` are at most `card ι * a * b`, where `ι` indexes the columns of `A`. -/
theorem natAbs_mul_apply_le {m n : Type*} {A : Matrix m ι ℤ} {B : Matrix ι n ℤ} {a b : ℕ}
    (hA : ∀ i k, (A i k).natAbs ≤ a) (hB : ∀ k j, (B k j).natAbs ≤ b) (i : m) (j : n) :
    ((A * B) i j).natAbs ≤ Fintype.card ι * a * b := by
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [mul_assoc]
  exact Finset.sum_le_card_nsmul _ _ _ fun k _ =>
    (Int.natAbs_mul _ _).trans_le (Nat.mul_le_mul (hA i k) (hB k j))

/-- For `n ≤ σ.dim s`, there are at most `σ (s + 4)` integer `n × n` matrices with entries at most
`σ s` in absolute value. -/
theorem exists_finset_card_le_forall_mem_of_natAbs_le (card : Fintype.card ι ≤ σ.dim s) :
    ∃ T : Finset (Matrix ι ι ℤ), T.card ≤ σ (s + 4) ∧
      ∀ A : Matrix ι ι ℤ, (∀ i j, (A i j).natAbs ≤ σ s) → A ∈ T := by
  -- Such a matrix is a vector of `n²` integers between `-σ s` and `σ s`.
  obtain ⟨T, eq, card_le⟩ := Function.uncurry_injective.injOn.exists_finset_card_le_of_abs_le
    (s := {A : Matrix ι ι ℤ | ∀ i j, (A i j).natAbs ≤ σ s}) (B := σ s)
    fun A small p ↦ by simpa using! Int.ofNat_le.2 (small p.1 p.2)
  have few : ((2 * σ s + 1) ^ Fintype.card ι) ^ Fintype.card ι ≤ σ (s + 4) := by small
  exact ⟨T, by grw [card_le, Fintype.card_prod, pow_mul, few], eq.ge⟩

instance GeneralLinearGroup.countable {n : ℕ} : Countable (GL (Fin n) ℤ) :=
  have : Countable (Matrix (Fin n) (Fin n) ℤ) := inferInstanceAs (Countable (Fin n → Fin n → ℤ))
  Units.val_injective.countable

/-! ### Determinants and inverses -/

variable [DecidableEq ι]

/-- Over a field, the inverse of an integer matrix is its adjugate divided by its determinant. -/
theorem inv_map_intCast {K : Type*} [Field K] (A : Matrix ι ι ℤ) :
    (A.map ((↑) : ℤ → K))⁻¹ = (A.det : K)⁻¹ • A.adjugate.map (↑) := by
  simp [inv_def, ← Int.cast_det, map_intCast_adjugate]

variable {A : Matrix ι ι ℤ} (card : Fintype.card ι ≤ σ.dim s) (small : ∀ i j, (A i j).natAbs ≤ σ s)
include card small

/-- An integer matrix of size at most `σ.dim s` with entries at most `σ s` has determinant at most
`σ (s + 2)`, both in absolute value. -/
theorem _root_.GrowthScale.natAbs_det_le : A.det.natAbs ≤ σ (s + 2) := by
  zify at small ⊢
  calc |A.det| ≤ ((Fintype.card ι).factorial * σ s ^ Fintype.card ι : ℕ) := by
        simpa using det_le (abv := .abs) small
    _ ≤ σ (s + 2) := mod_cast by small

/-- If an integer matrix has at most `σ.dim s` rows and entries of absolute value at most `σ s`, the
entries of its adjugate have absolute value at most `σ (s + 2)`. -/
theorem _root_.GrowthScale.natAbs_adjugate_le (i j : ι) : (A.adjugate i j).natAbs ≤ σ (s + 2) := by
  rw [adjugate_apply]
  refine σ.natAbs_det_le card fun k l => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs <;> simp [small, σ.one_le]

/-- **Small inverses, by Cramer's rule.** If an integer matrix of size at most `σ.dim s` has entries
at most `σ s`, then its inverse has entries at most `σ (s + 2)`, in absolute value. The inverse of a
singular matrix is `0` by convention. -/
theorem abs_inv_apply_le_growthScale (i j : ι) : |(A.map ((↑) : ℤ → ℝ))⁻¹ i j| ≤ σ (s + 2) :=
  calc _ = (A.det.natAbs : ℝ)⁻¹ * |(A.adjugate i j : ℝ)| := by simp [inv_map_intCast]
    _ ≤ |(A.adjugate i j : ℝ)| := mul_le_of_le_one_left (abs_nonneg _) (Nat.cast_inv_le_one _)
    _ ≤ σ (s + 2) := Int.natAbs_le_iff_abs_cast_le.1 (σ.natAbs_adjugate_le card small i j)

end Matrix
