import Lib.LinearAlgebra.Nilpotent.MatrixExponential
import Lib.LinearAlgebra.Nilpotent.Basic

/-!
# Semisimple operators

This file has two facts on semisimple endomorphisms of a vector space over a field `K`, those for
which every invariant subspace has an invariant complement. A semisimple endomorphism has the same
kernel as its square, and, on a space of finite dimension, its restriction to an invariant subspace
is semisimple (`Module.End.IsSemisimple.of_injective`). The second fact is also stated for matrices
(`Matrix.isSemisimple_of_mul_eq_mul`). The file is used for semisimple elements in `Lib.Lie`.
-/

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A semisimple endomorphism has the same kernel as its square. -/
theorem Module.End.IsSemisimple.apply_eq_zero_of_apply_apply {f : Module.End K V}
    (hf : f.IsSemisimple) {v : V} (zero : f (f v) = 0) : f v = 0 := by
  have mem : v ∈ f.genEigenspace 0 (2 : ℕ) := mem_genEigenspace_nat.2 (by simpa [sq])
  rw [hf.isFinitelySemisimple.genEigenspace_eq_eigenspace 0 (by simp)] at mem
  simpa using mem

/-- If `T f = g T` for an injective `T`, so that `f` is the restriction of `g` to an invariant
subspace, and `g` is semisimple on a space of finite dimension, then `f` is semisimple. -/
theorem Module.End.IsSemisimple.of_injective [FiniteDimensional K W] {f : End K V} {g : End K W}
    {T : V →ₗ[K] W} (injective : Function.Injective T) (eq : ∀ v, T (f v) = g (T v))
    (hg : g.IsSemisimple) : f.IsSemisimple :=
  -- The minimal polynomial of `g` is squarefree and annihilates `f`.
  isSemisimple_of_squarefree_aeval_eq_zero hg.minpoly_squarefree <|
    LinearMap.ext fun v ↦ injective (by simp [apply_aeval eq])

/-- The case of matrices: if `M φ = φ N` with `φ` injective and `M` semisimple, then `N` is
semisimple. -/
theorem Matrix.isSemisimple_of_mul_eq_mul {ι κ : Type*} [Fintype ι] [Fintype κ] {M : Matrix ι ι K}
    {N : Matrix κ κ K} {φ : Matrix ι κ K} (injective : Function.Injective φ.mulVec)
    (eq : M * φ = φ * N) (semisimple : Module.End.IsSemisimple M.mulVecLin) :
    Module.End.IsSemisimple N.mulVecLin :=
  .of_injective (T := φ.mulVecLin) injective (by simp [eq]) semisimple
