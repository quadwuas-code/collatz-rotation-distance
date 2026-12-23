import Lib.Growth.Logarithm
import Lib.Height.Combination
import Lib.Polynomial.Homogeneous.Direction
import Lib.Polynomial.Norm.Growth
import Lib.Valuation.AbsoluteValue.Basic
import Lib.Valuation.Gauss.Norm
import Lib.Valuation.IntegralClosure.Basic

/-!
# Heights of roots and coefficients

This file compares the heights of the roots of a polynomial with the height of its tuple of
coefficients. Roots and coefficients are algebraic numbers, and `h` is the absolute logarithmic Weil
height.

A root `α` of `P = ∑ aᵢ Xⁱ ≠ 0` of degree at most `N` has `h(α) ≤ h(1 : a₀ : … : a_N) + log N`
(`Polynomial.absLogHeight₁_le_of_isRoot`), since its highest power is a combination of the lower
ones. Conversely, the coefficients of a product of `d` factors `X - α` are sums of some of the
`2 ^ d` products of roots, so their height is at most `d log 2 + ∑ h(α)`. Conjugates have equal
heights, so for `α` in an extension of degree `n` the coefficients of the minimal polynomial have
height at most `n (h(α) + 1)` (`NumberField.affineAbsLogHeight_coeff_minpoly_le`). These bounds are
used in `Lib.Height.Northcott` and `Lib.Elimination.Arithmetic`. The file also defines
`MvPolynomial.coeffHeight`, the size of the equation of a plane model in
`Theorems.shafarevich_effective` and `Theorems.mordell_uniform_strong_effective`.

Reference: Bombieri, Gubler, *Heights in Diophantine Geometry*, 2006.
-/

open Function Real NumberField

namespace MvPolynomial

variable {σ K : Type*} [Field K] [CharZero K]

/-- The sum of the absolute logarithmic heights of the coefficients of a polynomial in several
variables. It measures the size of an equation, and changes when the equation is rescaled. -/
noncomputable def coeffHeight (P : MvPolynomial σ K) : ℝ :=
  ∑ a ∈ P.support, absLogHeight₁ (P.coeff a)

theorem totalDegree_map_of_injective {R S : Type*} [CommSemiring R] [CommSemiring S] {φ : R →+* S}
    (P : MvPolynomial σ R) (hφ : Injective φ) : (map φ P).totalDegree = P.totalDegree := by
  rw [totalDegree, totalDegree, support_map_of_injective P hφ]

end MvPolynomial

namespace Polynomial

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {α : K} {N : ℕ}

/-- A root of a nonzero polynomial `P` of degree at most `N` has height at most
`h(1 : a₀ : … : a_N) + log N`, where the `aᵢ` are the coefficients of `P`. -/
theorem absLogHeight₁_le_of_isRoot {P : K[X]} (hP : P ≠ 0) (root : P.IsRoot α)
    (degree_le : P.natDegree ≤ N) :
    absLogHeight₁ α ≤ affineAbsLogHeight (fun i : Fin (N + 1) ↦ P.coeff i) + log N := by
  -- With `d = deg P`, the matrix with rows `(a₀, …, a_{d-1})` and `(a_d, 0, …, 0)` maps the point
  -- `(1 : α : … : α ^ (d - 1))` to `(-α ^ d : 1)`. Write `d = n + 1`.
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero
    (natDegree_pos_iff_degree_pos.2 (degree_pos_of_root hP root)).ne'
  let A : Matrix (Fin 2) (Fin (n + 1)) K := ![fun i ↦ P.coeff i, Pi.single 0 (P.coeff (n + 1))]
  let v (i : Fin (n + 1)) := α ^ (i : ℕ)
  have ratio : A.mulVec v 0 / A.mulVec v 1 = -α ^ (n + 1) := by
    rw [IsRoot, eval_eq_sum_range, hn, Finset.sum_range_succ, Finset.sum_range,
      add_eq_zero_iff_eq_neg] at root
    simp [A, v, Matrix.mulVec, dotProduct, Pi.single_apply, root, neg_div, ← hn, hP]
  have entries_le : absLogHeight (fun p : _ × _ ↦ A p.1 p.2) ≤
      affineAbsLogHeight fun i : Fin (N + 1) ↦ P.coeff i :=
    absLogHeight_le_of_range_subset fun
      | (0, i) => .inr ⟨some ⟨i, by omega⟩, rfl⟩
      | (1, 0) => .inr ⟨some ⟨n + 1, by omega⟩, rfl⟩
      | (1, ⟨i + 1, _⟩) => .inl rfl
  have le : (n + 1 : ℕ) * absLogHeight₁ α ≤
      log N + affineAbsLogHeight (fun i : Fin (N + 1) ↦ P.coeff i) + n * absLogHeight₁ α := by
    grw [← absLogHeight₁_pow, ← absLogHeight₁_neg, ← ratio, absLogHeight₁_div_le_absLogHeight,
      absLogHeight_mulVec_le, entries_le, absLogHeight_powers_le α Fin.is_le, Fintype.card_fin,
      hn.ge.trans degree_le]
  push_cast at le
  linarith

/-- The coefficients of a product of `d` factors `X - α j` have affine height at most
`d log 2 + ∑ h(α j)`. -/
theorem affineAbsLogHeight_coeff_prod_X_sub_C_le {ι : Type*} [Fintype ι] (α : ι → K) :
    affineAbsLogHeight (fun i : Fin N ↦ (∏ j, (X - C (α j))).coeff i) ≤
      Fintype.card ι * log 2 + ∑ j, absLogHeight₁ (α j) := by
  -- By Vieta's formulas, `1` and the coefficients are sums of some of the `2 ^ d` products `m t`.
  classical
  let m (t : Finset ι) := ∏ j ∈ t, -α j
  let A : Matrix (Option (Fin N)) (Finset ι) K
    | none, t => if t = ∅ then 1 else 0
    | some i, t => if i = tᶜ.card then 1 else 0
  have vieta : (·.elim 1 fun i : Fin N ↦ (∏ j, (X - C (α j))).coeff i) = A.mulVec m := by
    simp only [sub_eq_neg_add, ← C_neg, Fintype.prod_add, ← map_prod]
    ext (_ | i) <;> simp [A, m, Matrix.mulVec, dotProduct, coeff_X_pow, -map_prod]
  -- The entries of `A` are `0` and `1`, and the products have no repeated factor.
  have A_eq : absLogHeight (fun p : _ × _ ↦ A p.1 p.2) = 0 :=
    absLogHeight_eq_zero_of_eq_zero_or_one (by rintro ⟨_ | _, t⟩ <;> simp [A, em'])
  have m_le : absLogHeight m ≤ ∑ j, absLogHeight₁ (α j) := by
    simpa [m] using absLogHeight_prod_finset_le (-α) id
  grw [affineAbsLogHeight, vieta, absLogHeight_mulVec_le, A_eq, m_le]
  simp

/-- If `x` lies in an extension of degree `d` of a field `K` of algebraic numbers, the coefficients
of its minimal polynomial over `K` have affine height at most `d (h(x) + 1)`. -/
theorem _root_.NumberField.affineAbsLogHeight_coeff_minpoly_le {L : Type*} [Field L] [CharZero L]
    [Algebra K L] [FiniteDimensional K L] (x : L) :
    affineAbsLogHeight (fun i : Fin N ↦ (minpoly K x).coeff i) ≤
      Module.finrank K L * (absLogHeight₁ x + 1) := by
  -- Over an algebraic closure it is the product of the factors `X - y` for the conjugates `y`.
  classical
  have nonneg := absLogHeight₁_nonneg x
  let roots := (minpoly K x).aroots (AlgebraicClosure K)
  have factor : (minpoly K x).map (algebraMap K _) = ∏ y : roots, (X - C y.1) :=
    ((IsAlgClosed.splits _).eq_prod_roots_of_monic ((minpoly.monic (.of_finite K x)).map _)).trans
      (congrArg _ (roots.map_univ _).symm)
  -- Conjugates have equal heights, being the images of `x` under the embeddings of `L`.
  have conjugate (y : roots) : absLogHeight₁ y.1 = absLogHeight₁ x := by
    obtain ⟨φ, eq : φ x = y.1⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly _ x).ge
      (mem_rootSet.2 (mem_aroots.1 (Multiset.coe_mem (x := y))))
    exact eq ▸ absLogHeight₁_map φ x
  calc _ ≤ (minpoly K x).natDegree * (log 2 + absLogHeight₁ x) := by
        simpa [← factor, conjugate, roots, IsAlgClosed.card_roots_eq_natDegree, mul_add] using
          affineAbsLogHeight_coeff_prod_X_sub_C_le (N := N) fun y : roots ↦ y.1
    _ ≤ _ := by grw [minpoly.natDegree_le, log_two_le_one, add_comm]

end Polynomial
