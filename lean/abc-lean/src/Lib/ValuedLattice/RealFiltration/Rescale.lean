import Lib.ValuedLattice.RealFiltration.Inner

/-!
# Dividing the dimension function of a metric lattice

A map that multiplies dimensions by `n`, such as `S ↦ S ⊕ ⋯ ⊕ S ⊆ Vⁿ` for subspaces `S` of `V`,
preserves them once the dimension of the target is divided by `n`; it then acts on filtrations
(`RealFiltration.map`). The proof uses this to compare lattices modulo `π ^ n` with `n` copies of
those modulo `π` (`New.Foundations.Place.Reduction`), and subbundles on `ℙ¹` with spaces of
polynomials of degree less than `n` (step 5 of the overview, Digits).

Let `L` be a complete metric lattice, with the dimension `val`. The lattice `Rescaled L n` is `L`
with the dimension `val / n`. A filtration `x` of `L` is also a filtration `x.rescale n` of
`Rescaled L n`. Unlike in the multiple `t • x`, the jumps stay fixed; only their multiplicities are
divided by `n`. Sums are unchanged (`rescale_coneAdd`), and inner products are divided by `n`
(`inner_rescale`), so norms and distances are divided by `√n`.
-/

open MeasureTheory MetricLattice CompleteMetricLattice
open scoped RealInnerProductSpace CatZeroCone

/-- The metric lattice `L` with its dimension function `val` divided by `n`. For example, the
subspaces of `Vⁿ` are rescaled so that `Sⁿ` has the same dimension as the subspace `S` of `V`. -/
def MetricLattice.Rescaled (L : Type*) (_n : ℕ+) := L

variable {L : Type*} [CompleteMetricLattice L] (n : ℕ+)

/-- The distance of the rescaled lattice is that of `L` divided by `n`. -/
noncomputable instance : MetricSpace (Rescaled L n) where
  dist (a b : L) := dist a b / n
  dist_self (a : L) := by simp
  dist_comm (a b : L) := by rw [dist_comm]
  dist_triangle (a b c : L) := by grw [dist_triangle a b c, add_div]
  eq_of_dist_eq_zero {a b : L} zero := by simpa using! zero

/-- The rescaled lattice has the order of `L` and the dimension function `val / n`. -/
noncomputable instance : CompleteMetricLattice (Rescaled L n) where
  toLattice := inferInstanceAs (Lattice L)
  toBoundedOrder := inferInstanceAs (BoundedOrder L)
  val (a : L) := val a / n
  val_sup_add_val_inf (a b : L) := by
    simpa only [add_div] using! congrArg (· / (n : ℝ)) (val_sup_add_val_inf a b)
  dist_eq (a b : L) := by simpa only [sub_div] using! congrArg (· / (n : ℝ)) (dist_eq a b)
  val_bot := by simpa only [zero_div] using! congrArg (· / (n : ℝ)) (val_bot (L := L))
  toCompleteSpace := by
    -- The identity multiplies distances by `n`.
    let f : Rescaled L n →ᵈ L :=
      .mkOfDistEq id ⟨n, by simp, fun a b => (mul_div_cancel₀ _ (by simp)).symm⟩
    exact ((Dilation.isUniformInducing f).completeSpace_congr Function.surjective_id).2
      inferInstance

namespace RealFiltration

variable (x y : RealFiltration L)

/-- A filtration `x` of `L` as a filtration of the rescaled lattice, with the same element `x_a` at
every real number `a`. -/
noncomputable def rescale : RealFiltration (Rescaled L n) :=
  x.mapLipschitz (L' := Rescaled L n) (.id L)
    (.mk_one fun _ _ => div_le_self dist_nonneg (mod_cast n.pos))

/-- Rescaling commutes with the sum of filtrations. -/
theorem rescale_coneAdd : (x ∔ y).rescale n = x.rescale n ∔ y.rescale n :=
  eq_coneAdd_of_step_mem_uIcc (step_coneAdd_mem_uIcc x y)

/-- Rescaling divides inner products by `n`. -/
theorem inner_rescale : ⟪x.rescale n, y.rescale n⟫ = (n : ℝ)⁻¹ * ⟪x, y⟫ := by
  simp only [inner_eq_lovasz_lovasz, ← lovasz_const_mul]
  simp only [← div_eq_inv_mul]
  rfl

end RealFiltration
