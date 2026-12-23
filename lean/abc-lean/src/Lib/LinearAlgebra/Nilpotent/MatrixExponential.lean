import Lib.LinearAlgebra.Aeval

/-!
# The exponential of a matrix, applied to vectors

This file computes `exp A *ᵥ v` from the series `∑ Aᵏ v / k!`, for a square matrix `A` over a
complete normed field of characteristic zero. Mathlib gives a divergent series the sum zero, so the
hypothesis `IsUnit (exp A)` implies convergence; over `ℝ` and `ℂ` it always holds.

Under this hypothesis, if a subspace `W` is stable under `A` and contains `Aᵐ v`, then
`exp A *ᵥ v` is congruent modulo `W` to the sum of the first `m` terms (`exp_mulVec_sub_sum_mem`),
since `W` is closed and contains the others. Over `ℝ` and `ℂ` one has `exp (ad B) = Ad (exp B)`
(`exp_mul_map_eq_map_exp_mulVec_mul`), as both sides solve the same differential equation. For a
nilpotent element the series is a finite sum (`exp_eq_sum_of_pow_eq_zero`). These facts are used for
inner automorphisms of Lie algebras and for logarithms of `l`-adic matrices.

Reference: the formula `exp (ad x) = Ad (exp x)` is textbook material.
-/

open NormedSpace Finset
open scoped Nat

/-! ### The exponential series in an algebra -/

namespace NormedSpace

variable (𝕜 : Type*) {𝔸 : Type*} [Field 𝕜] [CharZero 𝕜] [Ring 𝔸] [Algebra 𝕜 𝔸]
  [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]

/-- If `exp A` is a unit, then the exponential series of `A` converges to it. (A divergent series
has the sum zero by convention.) -/
theorem hasSum_exp_of_isUnit {A : 𝔸} (unit : IsUnit (exp A)) :
    HasSum (fun k : ℕ ↦ (k ! : 𝕜)⁻¹ • A ^ k) (exp A) := by
  rw [exp_eq_tsum 𝕜] at unit ⊢
  nontriviality 𝔸 using Subsingleton.eq_zero (α := 𝔸)
  exact Summable.hasSum (by_contra fun diverges ↦
    unit.ne_zero (tsum_eq_zero_of_not_summable diverges))

/-- One has `exp (P A P⁻¹) = P (exp A) P⁻¹` in a Hausdorff algebra: conjugation is a homeomorphism,
so it commutes with the sum of a series, convergent or not. -/
theorem exp_units_conj_of_t2Space [Algebra ℚ 𝔸] [T2Space 𝔸] (P : 𝔸ˣ) (A : 𝔸) :
    exp (P * A * P⁻¹.1) = P * exp A * P⁻¹.1 := by
  rw [exp_eq_tsum_rat]
  refine .trans ?_ (tsum_const_smul' (ConjAct.toConjAct P))
  simp [ConjAct.units_smul_def, Units.conj_pow]

/-- If `A ^ m = 0`, then `exp A` is the sum of the first `m` terms of its series. -/
theorem exp_eq_sum_of_pow_eq_zero {A : 𝔸} {m : ℕ} (zero : A ^ m = 0) :
    exp A = ∑ k ∈ range m, (k ! : 𝕜)⁻¹ • A ^ k := by
  rw [exp_eq_tsum 𝕜]
  exact tsum_eq_sum fun k hk ↦ by rw [pow_eq_zero_of_le (by simpa using hk) zero, smul_zero]

end NormedSpace

namespace Matrix

variable {𝕜 ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Matrices whose exponential series converges -/

section Convergent

variable [NontriviallyNormedField 𝕜] [CharZero 𝕜] {A : Matrix ι ι 𝕜} {v : ι → 𝕜}
  {W : Submodule 𝕜 (ι → 𝕜)} (unit : IsUnit (exp A))
include unit

/-- If `exp A` is a unit, then the series `∑ Aᵏ v / k!` converges to `exp A *ᵥ v`. -/
theorem hasSum_exp_mulVec (v : ι → 𝕜) :
    HasSum (fun k : ℕ ↦ (k ! : 𝕜)⁻¹ • A ^ k *ᵥ v) (exp A *ᵥ v) := by
  simpa [mulVec.addMonoidHomLeft, Function.comp_def, smul_mulVec] using
    (hasSum_exp_of_isUnit 𝕜 unit).map (mulVec.addMonoidHomLeft v)
      (continuous_id.matrix_mulVec continuous_const)

/-- An eigenvector of `A` with eigenvalue `c` is one of `exp A` with eigenvalue `exp c`, if both
series converge. -/
theorem exp_mulVec_eq_smul_of_isUnit {c : 𝕜} (unit' : IsUnit (exp c)) (eigen : A *ᵥ v = c • v) :
    exp A *ᵥ v = exp c • v := by
  have powers (k : ℕ) : A ^ k *ᵥ v = c ^ k • v := by
    simpa using aeval_mulVec_eq_eval_smul eigen (.X ^ k)
  refine (hasSum_exp_mulVec unit v).unique ?_
  simpa [powers, smul_smul] using (hasSum_exp_of_isUnit 𝕜 unit').smul_const v

variable [CompleteSpace 𝕜]

/-- Let `exp A` be a unit. If the subspace `W` is stable under `A` and contains `Aᵐ v`, then
`exp A *ᵥ v` is congruent modulo `W` to the sum of the first `m` terms of its series. -/
theorem exp_mulVec_sub_sum_mem (stable : ∀ w ∈ W, A *ᵥ w ∈ W) {m : ℕ} (mem : A ^ m *ᵥ v ∈ W) :
    exp A *ᵥ v - ∑ k ∈ range m, (k ! : 𝕜)⁻¹ • A ^ k *ᵥ v ∈ W := by
  have tail (k : ℕ) : A ^ (k + m) *ᵥ v ∈ W := by
    simpa [pow_add, ← toLin'_pow] using
      Module.End.pow_apply_mem_of_forall_mem (f' := toLin' A) k stable _ mem
  rw [← ((hasSum_nat_add_iff' m).2 (hasSum_exp_mulVec unit v)).tsum_eq]
  exact tsum_mem W.isClosed_of_finiteDimensional fun k ↦ W.smul_mem _ (tail k)

/-- Let `exp A` be a unit. If the subspace `W` is stable under `A` and contains `A v`, then `exp A`
fixes `v` modulo `W`. -/
theorem exp_mulVec_sub_self_mem_of_mulVec_mem (stable : ∀ w ∈ W, A *ᵥ w ∈ W) (hv : A *ᵥ v ∈ W) :
    exp A *ᵥ v - v ∈ W := by
  simpa using exp_mulVec_sub_sum_mem unit stable (m := 1) (by simpa using hv)

end Convergent

/-! ### Real and complex matrices -/

variable [RCLike 𝕜] {A : Matrix ι ι 𝕜}

/-- If `X A = B X` for real or complex matrices, then `X exp A = exp B X`. -/
theorem mul_exp_eq_exp_mul {B : Matrix κ κ 𝕜} {X : Matrix κ ι 𝕜} (intertwines : X * A = B * X) :
    X * exp A = exp B * X := by
  have left := (hasSum_exp_of_isUnit 𝕜 (isUnit_exp A)).map (addMonoidHomMulLeft X)
    (continuous_const.matrix_mul continuous_id)
  have right := (hasSum_exp_of_isUnit 𝕜 (isUnit_exp B)).map (addMonoidHomMulRight X)
    (continuous_id.matrix_mul continuous_const)
  exact left.unique
    (right.congr_fun fun k ↦ by simp [pow_mul_eq_mul_pow_of_mul_eq_mul intertwines.symm])

/-- An eigenvector of `A` with eigenvalue `c` is one of `exp A` with eigenvalue `exp c`. -/
theorem exp_mulVec_eq_smul {v : ι → 𝕜} {c : 𝕜} (eigen : A *ᵥ v = c • v) :
    exp A *ᵥ v = exp c • v :=
  exp_mulVec_eq_smul_of_isUnit (isUnit_exp A) (NormedSpace.isUnit_exp c) eigen

open scoped Norms.Operator in
/-- A form of `exp (ad B) = Ad (exp B)`. Let `f` be a linear map from vectors to matrices with
`f (A w) = B f(w) - f(w) B`. Then `f (exp A *ᵥ v)` is the conjugate of `f v` by `exp B`. -/
theorem exp_mul_map_eq_map_exp_mulVec_mul (f : (ι → 𝕜) →ₗ[𝕜] Matrix κ κ 𝕜) {B : Matrix κ κ 𝕜}
    (intertwines : ∀ w, f (A *ᵥ w) = B * f w - f w * B) (v : ι → 𝕜) :
    exp B * f v = f (exp A *ᵥ v) * exp B := by
  -- Let `u t = exp (t A) v`. The velocity of `f (u t)` is its commutator with `B`.
  let u (t : 𝕜) := exp (t • A) *ᵥ v
  have velocity (t : 𝕜) : HasDerivAt (fun t ↦ f (u t)) (B * f (u t) - f (u t) * B) t := by
    let g : Matrix ι ι 𝕜 →ₗ[𝕜] Matrix κ κ 𝕜 := f ∘ₗ (mulVecBilin 𝕜 𝕜).flip v
    rw [← intertwines, mulVec_mulVec]
    exact g.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)
  -- Hence `exp ((1 - t) B) f (u t) exp (t B)` is constant. Compare `t = 0` and `t = 1`.
  have constant (t : 𝕜) : HasDerivAt (fun t ↦ exp ((1 - t) • B) * f (u t) * exp (t • B)) 0 t :=
    ((((hasDerivAt_exp_smul_const B (1 - t)).comp_const_sub 1 t).fun_mul (velocity t)).fun_mul
      (hasDerivAt_exp_smul_const' B t)).congr_deriv (by noncomm_ring)
  simpa [u] using is_const_of_deriv_eq_zero (fun t ↦ (constant t).differentiableAt)
    (fun t ↦ (constant t).deriv) 0 1

end Matrix
