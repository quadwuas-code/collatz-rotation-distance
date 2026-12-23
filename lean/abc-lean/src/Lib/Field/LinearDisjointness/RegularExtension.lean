import Mathlib

/-!
# Regular extensions

This file gives a criterion for a field extension `K / k` to be regular. In characteristic zero,
regular means that `k` is algebraically closed in `K`, which is written `IsIntegrallyClosedIn k K`.

The field `k` is algebraically closed in `K` if `k' ⊗[k] K` is a domain for an algebraically closed
field `k'` over `k` (`Algebra.TensorProduct.isIntegrallyClosedIn_of_isDomain`).
This is used for the constant fields of curves and varieties. A criterion for transcendence ends
the file.

Reference: Lang, Algebra, 3rd ed., ch. VIII, §4.
-/

open Polynomial
open scoped TensorProduct

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-! ### Regular extensions -/

namespace FunctionField

/-- The algebraic closure of `k` in `K` is algebraically closed in `K`. -/
instance : IsIntegrallyClosedIn (algebraicClosure k K) K :=
  inferInstanceAs (IsIntegrallyClosedIn (integralClosure k K) K)

end FunctionField

/-- An algebraically closed field is algebraically closed in every domain above it. -/
instance IsAlgClosed.isIntegrallyClosedIn {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]
    [IsAlgClosed k] : IsIntegrallyClosedIn k A :=
  isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k A).injective, fun {x} hx ↦
    minpoly.mem_range_of_degree_eq_one k x
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx))⟩

/-- If `k' ⊗[k] K` is a domain for an algebraically closed extension `k'` of `k`, then `k` is
algebraically closed in `K`. -/
theorem Algebra.TensorProduct.isIntegrallyClosedIn_of_isDomain (k' : Type*) [Field k']
    [Algebra k k'] [IsAlgClosed k'] [IsDomain (k' ⊗[k] K)] : IsIntegrallyClosedIn k K := by
  -- For algebraic `a` we have `c ⊗ 1 = 1 ⊗ a`, and the two factors meet in `k`.
  refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap k K).injective, fun {a} ha ↦ ?_⟩
  let j : K →ₐ[k] k' ⊗[k] K := includeRight
  have integral : IsIntegral k' (j a) := (ha.map j).tower_top
  obtain ⟨c, eq : c ⊗ₜ 1 = j a⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral integral
  obtain ⟨l, constant⟩ : j a ∈ (⊥ : Subalgebra k _) :=
    (Subalgebra.LinearDisjoint.include_range k k' K).inf_eq_bot.le ⟨⟨c, eq⟩, a, rfl⟩
  exact ⟨l, j.injective ((j.commutes l).trans constant)⟩

/-! ### A criterion for transcendence -/

/-- An element is transcendental if and only if its powers are linearly independent. -/
theorem transcendental_iff_linearIndependent_pow {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {t : A} : Transcendental R t ↔ LinearIndependent R fun n : ℕ ↦ t ^ n := by
  have powers := linearIndependent_powers_iff_aeval (Algebra.lmul R A t) 1
  simp only [← map_pow, aeval_algHom_apply] at powers
  simpa [transcendental_iff] using powers.symm
