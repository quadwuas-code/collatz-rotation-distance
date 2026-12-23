import Lib.Height.Absolute

/-!
# Heights of products, monomials and sums

This file bounds the height of a point whose coordinates are products or sums of the coordinates of
other points. The field `K` is algebraic over `ℚ` unless said otherwise, and `h` is the absolute
logarithmic Weil height of a projective point (`absLogHeight`), an affine point
(`affineAbsLogHeight`) or a number (`absLogHeight₁`).

The height does not increase when coordinates are dropped (`absLogHeight_le_of_range_subset`), it
is subadditive under coordinatewise products (`absLogHeight_mul_le`), and a matrix `A` with `n`
columns adds at most `h(A) + log n` to it (`absLogHeight_mulVec_le`). These three facts and the
bound for a sum of two numbers (`absLogHeight₁_add_le`) are Mathlib's, over a number field that
contains the coordinates, divided by the degree. All others follow from them: for instance,
monomials of degree at most `d a` in numbers `x a` form a point of height at most `∑ d a h(x a)`
(`absLogHeight_prod_pow_le`). The height bounds for polynomials and for linear algebra use
these.

Reference: Bombieri, Gubler, *Heights in Diophantine Geometry*, 2006.
-/

open Module Function Real Height Matrix

namespace NumberField

variable {K ι κ α : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [Finite ι] [Finite κ]

/-! ### Dropping coordinates -/

/-- Dropping or repeating coordinates and adding zero coordinates does not increase the height. -/
theorem absLogHeight_le_of_range_subset {x : ι → K} {y : κ → K}
    (hxy : ∀ i, x i = 0 ∨ ∃ j, x i = y j) : absLogHeight x ≤ absLogHeight y := by
  -- Over a number field, `x` is a selection of the coordinates of `(y : 0)`.
  obtain ⟨F, _, x, y, rfl, rfl⟩ := exists_numberField_map_eq₂ x y
  have subset : Set.range x ⊆ Set.range (Sum.elim y (0 : Unit → F)) :=
    Set.range_subset_iff.2 fun i ↦ by simpa [eq_comm, or_comm] using hxy i
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 subset
  simp only [absLogHeight_coe, absLogHeight_eq_logHeight_div_finrank]
  grw [logHeight_comp_le, logHeight_sumElim_zero_eq]

/-- A point with coordinates `0` and `1` has height `0`. -/
theorem absLogHeight_eq_zero_of_eq_zero_or_one {x : ι → K} (hx : ∀ i, x i = 0 ∨ x i = 1) :
    absLogHeight x = 0 :=
  (absLogHeight_nonneg x).antisymm' <|
    (absLogHeight_le_of_range_subset (by simpa)).trans_eq (absLogHeight_one (ι := Unit))

/-- Selecting coordinates, with repetitions allowed, does not increase the height. -/
theorem absLogHeight_comp_le (f : κ → ι) (x : ι → K) :
    absLogHeight (fun j ↦ x (f j)) ≤ absLogHeight x :=
  absLogHeight_le_of_range_subset fun j ↦ .inr ⟨f j, rfl⟩

/-- The projective height of a tuple is at most its affine height. -/
theorem absLogHeight_le_affineAbsLogHeight (x : ι → K) : absLogHeight x ≤ affineAbsLogHeight x :=
  absLogHeight_comp_le some fun o : Option ι ↦ o.elim 1 x

/-- Selecting coordinates, with repetitions allowed, does not increase the affine height. -/
theorem affineAbsLogHeight_comp_le (f : κ → ι) (x : ι → K) :
    affineAbsLogHeight (fun j ↦ x (f j)) ≤ affineAbsLogHeight x :=
  absLogHeight_le_of_range_subset (by simp [Option.forall, Option.exists])

/-- The height of a coordinate is at most the height of the affine point. -/
theorem absLogHeight₁_le_affineAbsLogHeight (x : ι → K) (i : ι) :
    absLogHeight₁ (x i) ≤ affineAbsLogHeight x := by
  rw [absLogHeight₁_eq_affineAbsLogHeight]
  exact affineAbsLogHeight_comp_le _ x

/-- Ratios of coordinates of a projective point, with a common denominator, form an affine point of
no greater height. -/
theorem affineAbsLogHeight_div_le_absLogHeight (x : ι → K) (f : κ → ι) (j : ι) :
    affineAbsLogHeight (fun k ↦ x (f k) / x j) ≤ absLogHeight x := by
  obtain hj | hj := eq_or_ne (x j) 0
  · -- The point is `(1 : 0 : … : 0)`.
    grw [← absLogHeight_nonneg]
    exact (absLogHeight_eq_zero_of_eq_zero_or_one (by simp [Option.forall, hj])).le
  · rw [absLogHeight_eq_affineAbsLogHeight_div hj]
    exact affineAbsLogHeight_comp_le f fun i ↦ x i / x j

/-- The height of a ratio of two coordinates is at most the height of the projective point. -/
theorem absLogHeight₁_div_le_absLogHeight (x : ι → K) (i j : ι) :
    absLogHeight₁ (x i / x j) ≤ absLogHeight x :=
  (absLogHeight₁_eq_affineAbsLogHeight _).trans_le
    (affineAbsLogHeight_div_le_absLogHeight x (fun _ ↦ i) j)

/-! ### Products -/

/-- The height of the coordinatewise product of two points is at most the sum of their heights. -/
theorem absLogHeight_mul_le (x y : ι → K) :
    absLogHeight (fun i ↦ x i * y i) ≤ absLogHeight x + absLogHeight y := by
  obtain ⟨F, _, x, y, rfl, rfl⟩ := exists_numberField_map_eq₂ x y
  simp only [← IntermediateField.coe_mul, absLogHeight_coe, absLogHeight_eq_logHeight_div_finrank,
    ← add_div]
  gcongr
  exact logHeight_mul_le x y

/-- The height of a product of two numbers is at most the sum of their heights. -/
theorem absLogHeight₁_mul_le (x y : K) :
    absLogHeight₁ (x * y) ≤ absLogHeight₁ x + absLogHeight₁ y := by
  simp only [absLogHeight₁_eq_absLogHeight]
  convert absLogHeight_mul_le ![x, 1] ![y, 1] with i
  fin_cases i <;> simp

/-- The height of a quotient of two numbers is at most the sum of their heights. -/
theorem absLogHeight₁_div_le (x y : K) :
    absLogHeight₁ (x / y) ≤ absLogHeight₁ x + absLogHeight₁ y := by
  simpa [div_eq_mul_inv] using absLogHeight₁_mul_le x y⁻¹

/-- The height of a product of numbers is at most the sum of their heights. -/
theorem absLogHeight₁_prod_le (s : Finset α) (x : α → K) :
    absLogHeight₁ (∏ a ∈ s, x a) ≤ ∑ a ∈ s, absLogHeight₁ (x a) :=
  s.apply_prod_le_sum_apply _ absLogHeight₁_one.le absLogHeight₁_mul_le

/-- The height of a pointwise product of tuples is at most the sum of their heights. -/
theorem absLogHeight_prod_le_sum (s : Finset α) (x : α → ι → K) :
    absLogHeight (fun i ↦ ∏ a ∈ s, x a i) ≤ ∑ a ∈ s, absLogHeight (x a) := by
  rw [← Finset.prod_fn]
  exact Finset.apply_prod_le_sum_apply s absLogHeight absLogHeight_one.le absLogHeight_mul_le

/-! ### Monomials -/

/-- A family of monomials of degree `n` in the coordinates of `x` has height at most `n h(x)`. -/
theorem absLogHeight_prod_comp_le [Fintype α] (x : ι → K) (f : α → κ → ι) :
    absLogHeight (fun j ↦ ∏ a, x (f a j)) ≤ Fintype.card α * absLogHeight x := by
  grw [absLogHeight_prod_le_sum, absLogHeight_comp_le]
  simp

/-- A family of powers of a number `x` with exponents at most `D` has projective height at most
`D h(x)`. -/
theorem absLogHeight_powers_le (x : K) {n : ι → ℕ} {D : ℕ} (hn : ∀ i, n i ≤ D) :
    absLogHeight (fun i ↦ x ^ n i) ≤ D * absLogHeight₁ x := by
  -- Each power is a product of `D` factors, each a coordinate of the point `(x : 1)`.
  simpa [absLogHeight₁_eq_absLogHeight, apply_ite ![x, 1], Finset.prod_ite,
    Fin.card_filter_val_lt, hn] using
    absLogHeight_prod_comp_le ![x, 1] fun (k : Fin D) i ↦ if k < n i then 0 else 1

/-- A family of monomials in numbers `x a`, of degree at most `d a` in `x a`, has projective height
at most `∑ d a h(x a)`. -/
theorem absLogHeight_prod_pow_le [Fintype α] (x : α → K) {n : ι → α → ℕ} {d : α → ℕ}
    (hn : ∀ i a, n i a ≤ d a) :
    absLogHeight (fun i ↦ ∏ a, x a ^ n i a) ≤ ∑ a, d a * absLogHeight₁ (x a) := by
  grw [absLogHeight_prod_le_sum]
  gcongr with a
  exact absLogHeight_powers_le (x a) (hn · a)

/-- A family of products of numbers `x a`, each without repetition, has projective height at most
`∑ h(x a)`. -/
theorem absLogHeight_prod_finset_le [Fintype α] (x : α → K) (t : ι → Finset α) :
    absLogHeight (fun i ↦ ∏ a ∈ t i, x a) ≤ ∑ a, absLogHeight₁ (x a) := by
  classical
  simpa using absLogHeight_prod_pow_le x (d := 1) (n := fun i a ↦ if a ∈ t i then 1 else 0)
    fun _ _ ↦ by split_ifs <;> simp

section CharZero

omit [Algebra.IsAlgebraic ℚ K] [Finite ι]

variable [Fintype ι]

/-- The height of an affine point is at most the sum of the heights of its coordinates. This holds
in any field of characteristic zero: the left side is `0` if a coordinate is transcendental. -/
theorem affineAbsLogHeight_le_sum (x : ι → K) :
    affineAbsLogHeight x ≤ ∑ i, absLogHeight₁ (x i) := by
  by_cases! hx : ∀ i, IsIntegral ℚ (x i)
  · -- The coordinates of `(1 : x)` are the products of at most one `x i`.
    obtain ⟨F, _, x, rfl⟩ := exists_numberField_map_eq_of_isIntegral hx
    have product (o : Option ι) : o.elim 1 x = ∏ i ∈ o.toFinset, x i := by
      cases o <;> simp
    rw [affineAbsLogHeight_coe]
    simpa [affineAbsLogHeight, product] using absLogHeight_prod_finset_le x Option.toFinset
  · -- A point with a transcendental coordinate has height `0`.
    obtain ⟨i, hi⟩ := hx
    exact (absLogHeight_of_not_isIntegral (some i) none (by simpa)).trans_le
      (sum_absLogHeight₁_nonneg x)

/-- A tuple of at most `n` numbers of height at most `B` has affine height at most `n B`. -/
theorem affineAbsLogHeight_le_mul {x : ι → K} {n : ℕ} {B : ℝ} (card_le : Fintype.card ι ≤ n)
    (le : ∀ i, absLogHeight₁ (x i) ≤ B) (hB : 0 ≤ B := by positivity) :
    affineAbsLogHeight x ≤ n * B := by
  grw [affineAbsLogHeight_le_sum, le, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_le]

end CharZero

/-! ### Sums -/

/-- For a matrix `A` with `n` columns, `h(A x) ≤ log n + h(A) + h(x)`, where `h(A)` is the
projective height of the tuple of entries. -/
theorem absLogHeight_mulVec_le [Fintype α] (A : Matrix κ α K) (x : α → K) :
    absLogHeight (A.mulVec x) ≤
      log (Fintype.card α) + absLogHeight (fun p : κ × α ↦ A p.1 p.2) + absLogHeight x := by
  -- Over a number field `F` that contains the entries `B` and the coordinates of `x`, this is
  -- Mathlib's bound for the height relative to `F`, divided by `[F : ℚ]`.
  obtain ⟨F, _, B, x, eq, rfl⟩ := exists_numberField_map_eq₂ (fun p : κ × α ↦ A p.1 p.2) x
  have image : A *ᵥ (fun a ↦ (x a : K)) = fun j ↦ (↑(∑ a, B (j, a) * x a) : K) := by
    simp [funext_iff, mulVec, dotProduct, ← congrFun eq]
  simp only [image, eq, absLogHeight_coe, absLogHeight_eq_logHeight_div_finrank]
  grw [logHeight_linearMap_apply_le, totalWeight_eq_finrank]
  simp [add_div, finrank_pos.ne']

/-- The height of a sum of two numbers is at most the sum of their heights, plus `log 2`. -/
theorem absLogHeight₁_add_le (x y : K) :
    absLogHeight₁ (x + y) ≤ absLogHeight₁ x + absLogHeight₁ y + log 2 := by
  -- Over a number field `F` that contains `x` and `y`, this is Mathlib's bound for the height
  -- relative to `F`, divided by `[F : ℚ]`.
  obtain ⟨F, _, z, eq⟩ := exists_numberField_map_eq_of_isIntegral (x := ![x, y])
    fun _ ↦ Algebra.IsIntegral.isIntegral _
  obtain ⟨rfl, rfl⟩ : x = z 0 ∧ y = z 1 := ⟨congrFun eq 0, congrFun eq 1⟩
  simp only [← IntermediateField.coe_add, absLogHeight₁_coe,
    absLogHeight₁_eq_logHeight₁_div_finrank]
  grw [logHeight₁_add_le, totalWeight_eq_finrank]
  simp [add_div, finrank_pos.ne', add_rotate]

/-- The height of a difference of two numbers is at most the sum of their heights, plus `log 2`. -/
theorem absLogHeight₁_sub_le (x y : K) :
    absLogHeight₁ (x - y) ≤ absLogHeight₁ x + absLogHeight₁ y + log 2 := by
  simpa [sub_eq_add_neg] using absLogHeight₁_add_le x (-y)

end NumberField
