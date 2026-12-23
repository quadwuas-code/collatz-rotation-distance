import Mathlib

/-!
# Alternating maps and exterior powers

This file computes alternating maps on linear combinations of vectors, and gives two facts on
exterior powers. Modules are over a commutative ring `R`. If the arguments of an alternating map are
transformed by a square matrix `A`, its value is multiplied by `det A`
(`AlternatingMap.map_sum_smul_eq_det_smul`), because both sides are alternating in the rows of `A`.
The determinant of a product of rectangular matrices is a combination of minors
(`Matrix.det_mul_eq_sum`).
Over a field, `v₁ ∧ … ∧ v_p` is nonzero if the `v i` are linearly independent
(`LinearIndependent.ιMulti_ne_zero`). The exterior powers of a finite projective module are
torsion free (`exteriorPower.isTorsionFree_of_projective`).

These are used for Jacobians (`Lib.Derivation.Jacobian`) and for indices of modules
(`Lib.NumberField.Ideal.ModuleIndex`).

Reference: Bourbaki, Algebra I, 1974, ch. III; Gantmacher, The Theory of Matrices, vol. I, 1959, ch.
I.
-/

open Set Matrix Module

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Fintype ι] [DecidableEq ι] (f : M [⋀^ι]→ₗ[R] N)

/-- An alternating map of top degree is the determinant times its value on a basis. -/
theorem AlternatingMap.apply_eq_det_smul (e : Basis ι R M) (θ : ι → M) : f θ = e.det θ • f e := by
  -- Both sides are alternating in `θ` and agree at the permutations of the basis.
  suffices f = e.det.smulRight (f e) from congr($this θ)
  refine e.ext_alternating fun i hi ↦ ?_
  lift i to Equiv.Perm ι using hi.bijective_of_finite
  simp [← Function.comp_def e i, map_perm, e.det_self]

/-- If the arguments `v` of an alternating map are replaced by their linear combinations with the
square matrix of coefficients `A`, the value is multiplied by `det A`. -/
theorem AlternatingMap.map_sum_smul_eq_det_smul (A : Matrix ι ι R) (v : ι → M) :
    f (fun i => ∑ j, A i j • v j) = A.det • f v := by
  simpa [Pi.basisFun_det] using!
    (f.compLinearMap (Fintype.linearCombination R v)).apply_eq_det_smul (Pi.basisFun R ι) A

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Cauchy–Binet formula**, before the terms are collected into minors of `B`. The sum is over all
maps `J` from the rows of `A` to its columns: the determinant of `A B` is `∑ J, ∏ l, B (J l) l`
times the minor of `A` on the columns `J l`. -/
theorem Matrix.det_mul_eq_sum {κ : Type*} [Fintype κ] (A : Matrix ι κ R) (B : Matrix κ ι R) :
    (A * B).det = ∑ J : ι → κ, (∏ l, B (J l) l) * (A.submatrix id J).det := by
  -- Expand the products in the Leibniz formula for `A B` and exchange the sums.
  simp [det_apply', Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib,
    Finset.sum_comm (α := Equiv.Perm ι), mul_comm, mul_assoc]

open Submodule in
/-- **The vector of cofactors.** On a vector space of finite dimension greater than `m`, an
alternating form `Ψ ≠ 0` of degree `m` gives a nonzero alternating map `E` of degree `m + 1`: the
combination of the `θ j` whose coefficients are, up to sign, the values of `Ψ` on the other members
of `θ`. For a linear form `φ` the form `φ ∘ E` is the exterior product of `φ` and `Ψ`. -/
theorem AlternatingMap.exists_eq_sum_smul {m : ℕ} {Ψ : V [⋀^Fin m]→ₗ[K] K} (ne : Ψ ≠ 0)
    (lt : m < finrank K V) : ∃ E ≠ (0 : V [⋀^Fin (m + 1)]→ₗ[K] V),
      ∀ θ, E θ = ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) • Ψ (j.removeNth θ) • θ j := by
  let E := alternatizeUncurryFin
    { toFun := Ψ.smulRight (M₂ := V)
      map_add' _ _ := ext fun _ ↦ smul_add ..
      map_smul' _ _ := ext fun _ ↦ smul_comm .. }
  refine ⟨E, fun zero ↦ ne (ext fun x ↦ ?_), fun _ ↦ alternatizeUncurryFin_apply ..⟩
  -- Modulo the span of `x`, which misses some vector `y`, the value `E (y, x)` is `Ψ x • y`.
  obtain ⟨y, hy⟩ : ∃ y, y ∉ span K (range x) := by
    by_contra! spans
    simpa [lt.not_ge] using finrank_le_of_span_eq_top (eq_top_iff'.2 spans)
  let π := (span K (range x)).mkQ
  have kills (j) : π (x j) = 0 := by simp [π, mem_span_of_mem]
  have value : Ψ x • π y = 0 := by
    simpa [E, alternatizeUncurryFin_apply, Fin.sum_univ_succ, kills] using
      congr(π ($zero (Fin.cons y x)))
  simpa [π, hy] using value

/-- Over a field, the wedge product of linearly independent vectors is not zero. -/
theorem LinearIndependent.ιMulti_ne_zero {p : ℕ} {v : Fin p → V} (hv : LinearIndependent K v) :
    exteriorPower.ιMulti K p v ≠ 0 := by
  -- The products of `p` of the vectors are independent, and this is the only one.
  simpa [exteriorPower.ιMulti_family] using
    (exteriorPower.ιMulti_family_linearIndependent_field p hv).ne_zero
      (powersetCard.ofFinEmbEquiv (OrderIso.refl (Fin p)).toOrderEmbedding)

/-- The exterior powers of a finite projective module are torsion free. -/
theorem exteriorPower.isTorsionFree_of_projective [Module.Finite R M] [Projective R M] {n : ℕ} :
    IsTorsionFree R (⋀[R]^n M) := by
  obtain ⟨m, f, g, -, -, retract⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  exact (exteriorPower.map_injective (n := n) f retract).moduleIsTorsionFree _
    (LinearMap.map_smul _)
