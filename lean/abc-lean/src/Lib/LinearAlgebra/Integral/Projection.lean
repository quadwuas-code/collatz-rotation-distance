import Lib.LinearAlgebra.Denominator.Basic
import Lib.LinearAlgebra.Integral.IntegerMatrix

/-!
# Integral projections onto rational subspaces

For every subspace `U` of `ℚ^ι`, with `ι` finite, some integer matrix is a projection onto `U`. The
reason is that the integral points of `U` are the kernel of a map to a torsion-free group, hence a
direct summand. The same holds over any Dedekind domain
(`Submodule.exists_projection_of_isDedekindDomain`).
-/

open Matrix

variable {ι : Type*}

namespace Submodule

variable [Fintype ι]

/-- Let `K` be the fraction field of a Dedekind domain `R`. For every subspace `U` of `K^ι`, some
matrix with entries in `R` maps `K^ι` into `U` and is the identity on `U`. -/
theorem exists_projection_of_isDedekindDomain (R : Type*) {K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (U : Submodule K (ι → K)) : ∃ p : Matrix ι ι R,
      (∀ x, p.map (algebraMap R K) *ᵥ x ∈ U) ∧ ∀ x ∈ U, p.map (algebraMap R K) *ᵥ x = x := by
  -- The image of `R^ι` in the torsion-free module `K^ι / U` is projective, so the map `f` onto it
  -- has a section `s`. Take the matrix of `p = 1 - s f`.
  classical
  let c := (Algebra.linearMap R K).compLeft ι
  let g := U.mkQ.restrictScalars R ∘ₗ c
  let f := g.rangeRestrict
  have : Module.IsTorsionFree R ((ι → K) ⧸ U) := .trans_faithfulSMul R K _
  have := Module.finitePresentation_of_finite R g.range
  have : Module.Projective R g.range := Module.Flat.projective_of_finitePresentation
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective g.range_rangeRestrict
  let p := .id - s ∘ₗ f
  have value (a) : p.toMatrix'.map (algebraMap R K) *ᵥ c a = c (p a) :=
    funext fun i ↦ ((algebraMap R K).map_mulVec ..).symm.trans (by simp [c])
  have mem_iff (a) : c a ∈ U ↔ f a = 0 := by simp [f, g, Subtype.ext_iff]
  refine ⟨p.toMatrix', forall_and.1 fun x ↦ ?_⟩
  -- Every vector is a multiple of an integral one.
  obtain ⟨u, a, rfl⟩ : ∃ (u : Kˣ) (a : ι → R), u • c a = x := by
    obtain ⟨b, integral⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) x
    choose a ha using integral
    exact ⟨(IsLocalization.map_units K b).unit⁻¹, a,
      funext (by simp [c, ha, Units.smul_def, Algebra.smul_def])⟩
  rw [mulVec_smul, value, U.smul_mem_iff', U.smul_mem_iff', mem_iff, mem_iff]
  exact ⟨by simpa [p, sub_eq_zero] using congr($hs (f a)).symm, fun zero ↦ by simp [p, zero]⟩

end Submodule
