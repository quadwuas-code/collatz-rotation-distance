import Lib.Growth.Logarithm
import Lib.Height.House

/-!
# Numbers of bounded height

This file gives two forms of Northcott's theorem for the absolute logarithmic Weil height `h`. A
number of height at most `B` in a number field of degree at most `d` is a root of a nonzero integer
polynomial of degree at most `d` with coefficients of absolute value at most `4 ^ (d (B + 1))`
(`exists_aeval_eq_zero_natAbs_coeff_le`): bound the height of the minimal polynomial by that of its
roots, and clear denominators. A number field has finitely many elements of bounded height
(`finite_setOf_absLogHeight₁_le`). The first is used in `Lib.Elimination.Arithmetic`, and the
second in `Lib.Height.NorthcottFinitelyGenerated` and `Lib.Height.Discriminant`.

Reference: Northcott, *An inequality in the theory of arithmetic on algebraic varieties*, 1949;
Bombieri, Gubler, *Heights in Diophantine Geometry*, 2006, Thm 1.6.8.
-/

open Module Function Real

namespace NumberField

open Polynomial

/-- Coprime integers have absolute value at most `exp h`, where `h` is their projective height. -/
theorem abs_le_exp_absLogHeight_of_gcd_eq_one (K : Type*) [Field K] [CharZero K]
    {ι : Type*} [Fintype ι] {x : ι → ℤ} (coprime : Finset.univ.gcd x = 1) (i : ι) :
    |(x i : ℝ)| ≤ exp (absLogHeight fun j ↦ (x j : K)) := by
  -- The height of coprime integers is the logarithm of the largest of them.
  have := Nonempty.intro i
  have height : absLogHeight (fun j ↦ (x j : K)) = log (⨆ j, |x j| : ℤ) := by
    simpa [← Rat.logHeight_eq_max_abs_of_gcd_eq_one coprime, absLogHeight_eq_logHeight_div_finrank]
      using! absLogHeight_map (algebraMap ℚ K) fun j ↦ (x j : ℚ)
  grw [height, ← le_exp_log]
  exact mod_cast Finite.le_ciSup (|x ·|) i

/-- The coefficients of a primitive integer polynomial have absolute value at most `exp h`, where
`h` is the projective height of the tuple of coefficients. -/
theorem _root_.Polynomial.IsPrimitive.abs_coeff_le_exp_absLogHeight {f : ℤ[X]} (hf : f.IsPrimitive)
    (i : ℕ) :
    |(f.coeff i : ℝ)| ≤ exp (absLogHeight fun j : Fin (f.natDegree + 1) ↦ (f.coeff j : ℚ)) := by
  have coprime : Finset.univ.gcd (fun j : Fin (f.natDegree + 1) ↦ f.coeff j) = 1 := by
    rw [← hf.content_eq_one, content_eq_gcd_range_succ, ← Finset.image_fin_univ, Finset.gcd_image]
    rfl
  obtain lt | le := lt_or_ge i (f.natDegree + 1)
  · exact abs_le_exp_absLogHeight_of_gcd_eq_one ℚ coprime ⟨i, lt⟩
  · simp [coeff_eq_zero_of_natDegree_lt le, exp_nonneg]

/-- A number of height at most `B ∈ ℕ` in a number field of degree at most `d` is a root of a
nonzero integer polynomial of degree at most `d` whose coefficients are at most
`4 ^ (d (B + 1))` in absolute value. -/
theorem exists_aeval_eq_zero_natAbs_coeff_le {K : Type*} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] {x : K} {d B : ℕ} (hd : finrank ℚ K ≤ d) (hx : absLogHeight₁ x ≤ B) :
    ∃ f : ℤ[X], f ≠ 0 ∧ aeval x f = 0 ∧ f.natDegree ≤ d ∧
      ∀ i, (f.coeff i).natAbs ≤ 2 ^ (2 * (d * (B + 1))) := by
  -- Take the primitive integer multiple `f` of the minimal polynomial.
  obtain ⟨f, primitive, degree_eq, c, c_ne, eq⟩ :=
    exists_isPrimitive_eq_C_mul (minpoly.ne_zero_of_finite ℚ x)
  have root : aeval x f = 0 := by simpa [eq, c_ne, -algebraMap_int_eq] using minpoly.aeval ℚ x
  have coeff_eq (i) : (minpoly ℚ x).coeff i = c * f.coeff i := by simp [eq]
  have degree_le : f.natDegree ≤ d := degree_eq.trans_le ((minpoly.natDegree_le x).trans hd)
  refine ⟨f, primitive.ne_zero, root, degree_le, fun i ↦ ?_⟩
  -- Its coefficients are bounded by their height, which is that of the minimal polynomial.
  have nonneg := absLogHeight₁_nonneg x
  rify
  calc _ ≤ exp (absLogHeight fun j : Fin (f.natDegree + 1) ↦ (minpoly ℚ x).coeff j) := by
        simpa only [coeff_eq, absLogHeight_const_mul _ c_ne] using
          primitive.abs_coeff_le_exp_absLogHeight i
    _ ≤ exp (d * (B + 1)) := by
        grw [absLogHeight_le_affineAbsLogHeight, affineAbsLogHeight_coeff_minpoly_le, hd, hx]
    _ ≤ _ := exp_le_two_pow (by simp)

/-- **Northcott's theorem.** A number field has only finitely many elements of absolute logarithmic
height at most `H`. -/
theorem finite_setOf_absLogHeight₁_le (K : Type*) [Field K] [NumberField K] (H : ℝ) :
    {x : K | absLogHeight₁ x ≤ H}.Finite := by
  refine (finite_setOfPred_logHeight₁_le K (finrank ℚ K * H)).subset fun x hx ↦ ?_
  grw [Set.mem_ofPred, ← finrank_mul_absLogHeight₁, hx.out]

end NumberField
