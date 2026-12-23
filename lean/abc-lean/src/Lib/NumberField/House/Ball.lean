import Lib.NumberField.House.Bounds
import Lib.Polynomial.Multivariate.TotalDegree
import Lib.NumberField.House.MeanLogNorm

/-!
# Algebraic integers of bounded house

This file defines the sets of integers of bounded house in a number field `F`, with their behaviour
under sums and products. The house of `x` is the largest absolute value of a conjugate of `x`. For a
subring `Λ` of `𝓞 F`, the ball `Λ.logHouseBall z` consists of its elements of house at most `exp z`;
radii add under multiplication (`mul_mem_logHouseBall`), and a sum of `e ^ y` terms raises the
radius by `y` (`sum_mem_logHouseBall`). The balls serve as sets of coefficients of polynomials in
`Lib.NumberField.House.BallSize` and `New.WittVanishing`.
-/

open NumberField Module

noncomputable section

variable {F : Type} [Field F] [NumberField F]

/-! ### Balls in a subring -/

namespace Subring

variable (Λ : Subring (𝓞 F))

/-- The elements of the subring `Λ` all of whose conjugates have absolute value at most `exp z`. -/
def logHouseBall (z : ℝ) : Set (𝓞 F) := {x ∈ Λ | house (x : F) ≤ Real.exp z}

theorem mul_mem_logHouseBall {x y : 𝓞 F} {w z : ℝ} (hx : x ∈ Λ.logHouseBall w)
    (hy : y ∈ Λ.logHouseBall z) :
    x * y ∈ Λ.logHouseBall (w + z) :=
  ⟨mul_mem hx.1 hy.1, (house_mul_le (x : F) y).trans <|
    (mul_le_mul hx.2 hy.2 (house_nonneg _) (Real.exp_nonneg w)).trans_eq (Real.exp_add w z).symm⟩

theorem zero_mem_logHouseBall {z : ℝ} : 0 ∈ Λ.logHouseBall z :=
  ⟨zero_mem _, by simp [house, Real.exp_nonneg]⟩

theorem one_mem_logHouseBall {z : ℝ} (hz : 0 ≤ z) : 1 ∈ Λ.logHouseBall z :=
  ⟨one_mem _, by simpa [house]⟩

theorem logHouseBall_mono {w z : ℝ} (hwz : w ≤ z) : Λ.logHouseBall w ⊆ Λ.logHouseBall z :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans (Real.exp_le_exp.2 hwz)⟩

/-! ### Sizes of sums and products

An integer has *size* at most `z` if its house is at most `exp z`. -/

variable {Λ} {a b : 𝓞 F} {y z : ℝ}

/-- A sum of two integers of size at most `z` has size at most `z + 1`, as `2 ≤ e`. -/
theorem add_mem_logHouseBall (ha : a ∈ Λ.logHouseBall z) (hb : b ∈ Λ.logHouseBall z) :
    a + b ∈ Λ.logHouseBall (z + 1) := by
  refine ⟨add_mem ha.1 hb.1, (house_add_le (a : F) b).trans ?_⟩
  grw [ha.2, hb.2, ← mul_two, Real.exp_one_gt_two, Real.exp_add]

theorem neg_mem_logHouseBall (ha : a ∈ Λ.logHouseBall z) : -a ∈ Λ.logHouseBall z :=
  ⟨neg_mem ha.1, by simpa [house] using ha.2⟩

theorem intCast_mem_logHouseBall_of_le_exp {c : ℤ} (le : |(c : ℝ)| ≤ Real.exp z) :
    ↑c ∈ Λ.logHouseBall z :=
  ⟨intCast_mem _ c, by simpa⟩

theorem natCast_mem_logHouseBall {k : ℕ} (le : k ≤ Real.exp z) : ↑k ∈ Λ.logHouseBall z :=
  mod_cast intCast_mem_logHouseBall_of_le_exp (c := k) (by simpa)

/-- A binomial coefficient `m.choose k ≤ 2 ^ m` has size at most `m`. -/
theorem choose_mem_logHouseBall (m k : ℕ) : ↑(m.choose k) ∈ Λ.logHouseBall m := by
  refine natCast_mem_logHouseBall ?_
  grw [← Real.exp_one_pow, ← Real.exp_one_gt_two]
  exact mod_cast m.choose_le_two_pow k

/-- A sum of at most `e ^ y` terms of size at most `z` has size at most `z + y`. -/
theorem sum_mem_logHouseBall {σ : Type} [Fintype σ] {f : σ → 𝓞 F}
    (mem : ∀ x, f x ∈ Λ.logHouseBall z) (le : Fintype.card σ ≤ Real.exp y) :
    ∑ x, f x ∈ Λ.logHouseBall (z + y) := by
  refine ⟨sum_mem fun x _ => (mem x).1, ?_⟩
  push_cast
  grw [house_sum_le_sum_house, (mem _).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le,
    Real.exp_add, mul_comm]

/-- Sizes add in products. -/
theorem prod_mem_logHouseBall {σ : Type} [Fintype σ] {f : σ → 𝓞 F} {z : σ → ℝ}
    (mem : ∀ x, f x ∈ Λ.logHouseBall (z x)) : ∏ x, f x ∈ Λ.logHouseBall (∑ x, z x) := by
  induction (Finset.univ : Finset σ) using Finset.cons_induction with
  | empty => exact Λ.one_mem_logHouseBall le_rfl
  | cons x I _ ih => simpa using Λ.mul_mem_logHouseBall (mem x) ih

theorem pow_mem_logHouseBall (ha : a ∈ Λ.logHouseBall y) (j : ℕ) :
    a ^ j ∈ Λ.logHouseBall (j * y) := by
  simpa using prod_mem_logHouseBall fun _ : Fin j ↦ ha

/-- An element of size at most `z` of the subring `ℤ` is a rational integer of absolute value at
most `e ^ z`. -/
theorem exists_intCast_eq (ha : a ∈ logHouseBall ⊥ z) :
    ∃ k : ℤ, |(k : ℝ)| ≤ Real.exp z ∧ k = a := by
  obtain ⟨⟨k, rfl⟩, le⟩ := ha
  exact ⟨k, by simpa using le, rfl⟩

end Subring
