import Lib.CommAlg.Generators
import Lib.LinearAlgebra.Subspace.Chain

/-!
# Products and powers of submodules of an algebra

This file describes products with a span and the powers of a span. Here `A` is a commutative algebra
over a commutative semiring `R`; a product of submodules is spanned by the products of their
elements, and ideals are the case `A = R`.

The `n`-th power of the span `S` of a family consists of the values of the forms of degree `n` at it
(`Submodule.map_homogeneousSubmodule_aeval`). High powers of a finitely generated ideal lie in the
ideal of the `q`-th powers of its generators (`Ideal.span_range_pow_le`). These facts are used for
degree filtrations (`Lib.CommAlg.Submodule.DegreeFiltration`), Hilbert functions and estimates in
powers of ideals.
-/

open Set

/-- In an ordered commutative monoid, `a * c ≤ b * c` implies `a ^ n * c ≤ b ^ n * c`. -/
theorem pow_mul_le_pow_mul_of_mul_le_mul {M : Type*} [CommMonoid M] [Preorder M] [MulLeftMono M]
    {a b c : M} (h : a * c ≤ b * c) (n : ℕ) : a ^ n * c ≤ b ^ n * c := by
  induction n with
  | zero => simp
  | succ n ih => grw [pow_succ, mul_assoc, h, mul_left_comm, ih, pow_succ', mul_assoc]

namespace Submodule

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Multiplication by a nonzero element of a domain preserves the dimension of a submodule. -/
theorem finrank_span_singleton_mul [IsDomain A] {a : A} (ha : a ≠ 0) (P : Submodule R A) :
    Module.finrank R ((R ∙ a) * P : Submodule R A) = Module.finrank R P := by
  rw [span_singleton_mul]
  exact (P.equivMapOfInjective (LinearMap.mulLeft R a) (mul_right_injective₀ ha)).finrank_eq.symm

/-- Each member of the product of `V` with the span of a finite family `g` is a sum `∑ aᵢ gᵢ` with
`aᵢ ∈ V`. -/
theorem exists_sum_eq_of_mem_mul_span_range {ι : Type*} [Fintype ι] {V : Submodule R A} {g : ι → A}
    {x : A} (hx : x ∈ V * span R (range g)) : ∃ a : ι → V, ∑ i, a i * g i = x := by
  refine Submodule.mul_induction_on hx (fun v hv w hw ↦ ?_) ?_
  · obtain ⟨u, rfl⟩ := (mem_span_range_iff_exists_fun R).1 hw
    exact ⟨fun i ↦ u i • ⟨v, hv⟩, by simp [Finset.mul_sum]⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by simp [add_mul, Finset.sum_add_distrib]⟩

/-! ### Powers of a span -/

/-- The `n`-th power of the span of a family is spanned by the products of `n` of its members, with
repetition allowed. -/
theorem span_range_pow {ι : Type*} (x : ι → A) (n : ℕ) :
    span R (range x) ^ n = span R (range fun ν : Fin n → ι ↦ ∏ i, x (ν i)) := by
  rw [span_pow]
  congr 1
  ext a
  simp only [Set.mem_pow, List.prod_ofFn]
  exact Set.rangeFactorization_surjective.comp_left.exists

/-- The values at a family `x` of the homogeneous polynomials of degree `n` form the `n`-th power of
the span of `x`. -/
theorem map_homogeneousSubmodule_aeval {ι : Type*} (x : ι → A) (n : ℕ) :
    (MvPolynomial.homogeneousSubmodule ι R n).map (MvPolynomial.aeval x).toLinearMap =
      span R (range x) ^ n := by
  rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow,
    MvPolynomial.homogeneousSubmodule_one_eq_span_X, map_span, ← Set.range_comp]
  simp [Function.comp_def]

/-- An element lies in the `n`-th power of the span of a family `x` if and only if it is the value
at `x` of a homogeneous polynomial of degree `n`. -/
theorem mem_span_range_pow_iff {ι : Type*} {x : ι → A} {n : ℕ} {y : A} :
    y ∈ span R (range x) ^ n ↔
      ∃ F : MvPolynomial ι R, F.IsHomogeneous n ∧ MvPolynomial.aeval x F = y := by
  simp [← map_homogeneousSubmodule_aeval]

/-- The powers of the span of a finite family are finitely generated. -/
instance {ι : Type*} [Finite ι] {x : ι → A} {n : ℕ} : Module.Finite R (span R (range x) ^ n :) :=
  .of_fg ((fg_span (finite_range x)).pow n)

end Submodule

/-- A product of more than `n q` members of an ideal with `n` generators lies in the ideal generated
by the `q`-th powers of the generators. -/
theorem Ideal.span_range_pow_le {A ι : Type*} [CommSemiring A] [Fintype ι] (x : ι → A) {q t : ℕ}
    (lt : Fintype.card ι * q < t) : span (range x) ^ t ≤ span (range fun i ↦ x i ^ q) := by
  -- In a product of `t` generators, one of them occurs more than `q` times.
  classical
  rw [← submodule_span_eq, Submodule.span_range_pow, Submodule.span_le]
  rintro _ ⟨ν, rfl⟩
  obtain ⟨i, often⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card ν (n := q) (by simpa)
  have dvd : x i ^ q ∣ ∏ j, x (ν j) := by
    rw [← Finset.prod_fiberwise' _ ν]
    exact (pow_dvd_pow _ often.le).trans
      (by simpa using Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  exact mem_of_dvd _ dvd mem_span_range_self
