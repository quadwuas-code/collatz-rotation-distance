import Lib.Elimination.Root.Derivative

/-!
# Change of transcendence basis for algebraic elements of bounded size

This file shows that bounds for the equation of an algebraic function survive a change of
transcendence basis. The *roots of size* `g` over a set `S` of *constants* (`smallPolyRoots g S`)
are the roots of the nonzero one-variable polynomials that arise, by substituting constants, from
integer polynomials of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. *Small* means of size `σ s`
and *few* means at most `σ.dim s`, for two increasing sequences of bounds (`GrowthScale`); each
result raises `s` by an absolute constant.

In a field, if small roots over few algebraically independent parameters are algebraically
dependent, a nonzero small polynomial vanishes at them (`hasSmallRelation_of_mem_smallPolyRoots`),
by Perron's theorem and exchange. So such a root that is algebraic over others is a small root over
them (`mem_smallPolyRoots_of_isAlgebraic_adjoin`). The file also bounds denominators of algebraic
numbers and shows that rational numbers of small height are small roots. It is used, for instance,
in `Lib.Elimination.Root.Family` and for graded Shimura data.

Reference: D'Andrea, Krick, Sombra, Heights of varieties in multiprojective spaces and arithmetic
Nullstellensätze, 2013, Thm 0.4 in arXiv 1103.4561; Perron, Algebra I, 1927, Satz 57.
-/

open MvPolynomial Set

namespace Size

variable {R : Type*} [CommRing R] {K : Type*} [Field K] {ι κ τ : Type*} [Fintype κ]
variable {σ : GrowthScale} {s g : ℕ}

/-! ### Change of base -/

/-- Let the constants `S` come from a ring `A` over which the entries of `z` after the first are
algebraically independent. If `z` has a relation of size `g` over `S`, then its first entry is a
root of size `g` over `S` and the others. -/
theorem HasSmallRelation.mem_smallPolyRoots {A : Type*} [CommRing A] [Algebra A R] {S : Set A}
    {z : Option τ → R} (related : HasSmallRelation g (algebraMap A R '' S) z)
    (free : AlgebraicIndependent A (z ∘ some)) :
    z none ∈ smallPolyRoots g (algebraMap A R '' S ∪ range (z ∘ some)) :=
  (hasSmallRelation_optionElim_iff.1 related).resolve_left
    (·.not_algebraicIndependent (image_subset_range ..) free)

/-- Let `t` be algebraically independent over the field `k`, and let `(a, t)` be a zero of a nonzero
polynomial `Q` over `k`. If `σ s` bounds the number of variables and the degree of `Q` in each of
them, then `a` is a root of size `σ (s + 3)` over `k` and `t`. -/
theorem mem_smallPolyRoots_of_degreeOf_le {k : Type*} [Field k] [Algebra k K] {a : K} {t : κ → K}
    (free : AlgebraicIndependent k t) {Q : MvPolynomial (Option κ) k} (ne : Q ≠ 0)
    (root : aeval (Option.elim · a t) Q = 0) (card : Fintype.card (Option κ) ≤ σ s)
    (degree : ∀ o, Q.degreeOf o ≤ σ s) :
    a ∈ smallPolyRoots (σ (s + 3)) (algebraMap k K '' univ ∪ range t) := by
  have total : Q.totalDegree ≤ σ (s + 1) := Finset.sup_le fun m hm ↦ by
    grw [Finsupp.sum_fintype _ _ (by simp), Q.monomial_le_degreeOf _ hm, degree]
    simpa using GrowthScale.mul_le card le_rfl
  have small : Q ∈ smallPolysOver (σ (s + 3)) univ _ :=
    mem_smallPolysOver_univ (card.trans (σ.mono s.le_succ)) total
  exact (hasSmallRelation_iff_exists_aeval_eq_zero.2 ⟨Q, small, ne, root⟩).mem_smallPolyRoots free

/-- In a field, let the constants `S` come from a ring `A`, and let `x` consist of at most
`σ.dim s` elements algebraically independent over `A`. If finitely many roots of size `σ s` over `S`
and `x` are algebraically dependent over `A`, a nonzero polynomial of size `σ (s + 10)` over `S`
vanishes at them. -/
theorem hasSmallRelation_of_mem_smallPolyRoots {A : Type*} [CommRing A] [Algebra A K]
    {S : Set A} {x : κ → K} [Finite τ] (hx : AlgebraicIndependent A x)
    (card : Fintype.card κ ≤ σ.dim s) {t : τ → K}
    (ht : ∀ i, t i ∈ smallPolyRoots (σ s) (algebraMap A K '' S ∪ range x))
    (dependent : ¬ AlgebraicIndependent A t) :
    HasSmallRelation (σ (s + 10)) (algebraMap A K '' S) t :=
  -- By Perron's theorem any `#x + 1` such roots have a small relation.
  hasSmallRelation_of_not_algebraicIndependent hx (fun j ↦ mem_smallPolyRoots_of_mem (by simp))
    (fun _ ↦ hasSmallRelation_of_card_lt card (by simp)) ht dependent

variable {a : K}

/-- **Change of transcendence basis.** Let `x` consist of at most `σ.dim s` elements algebraically
independent over a field `k ⊇ S`, and let `a` and finitely many `y i` be roots of size `σ s` over
`S` and `x`. If `a` is algebraic over `k(y)`, it is a root of size `σ (s + 10)` over `S` and `y`. -/
theorem mem_smallPolyRoots_of_isAlgebraic_adjoin {k ν : Type*} [Field k] [Algebra k K] [Finite ν]
    {S : Set k} {x : κ → K} (hx : AlgebraicIndependent k x) {y : ν → K}
    (card : Fintype.card κ ≤ σ.dim s)
    (hy : ∀ i, y i ∈ smallPolyRoots (σ s) (algebraMap k K '' S ∪ range x))
    (ha : a ∈ smallPolyRoots (σ s) (algebraMap k K '' S ∪ range x))
    (alg : IsAlgebraic (IntermediateField.adjoin k (range y)) a) :
    a ∈ smallPolyRoots (σ (s + 10)) (algebraMap k K '' S ∪ range y) := by
  -- Let `y_J` be a transcendence basis among the `y i`. Then `(a, y_J)` is dependent, so it has a
  -- small relation, and this relation involves `a`.
  obtain ⟨J, free, algebraic⟩ := exists_algebraicIndependent_restrict k y
  have over_J : IsAlgebraic (Algebra.adjoin k (range fun j : J ↦ y j)) a :=
    (IntermediateField.isAlgebraic_adjoin_iff.1 alg).adjoin_of_forall_isAlgebraic
      fun x hx ↦ forall_mem_range.2 algebraic x hx.1
  have related :
      HasSmallRelation (σ (s + 10)) (algebraMap k K '' S) (Option.elim · a fun j : J ↦ y j) :=
    hasSmallRelation_of_mem_smallPolyRoots hx card (Option.rec ha (hy ·))
      fun independent ↦ (AlgebraicIndependent.option_iff.1 independent).2 over_J
  exact smallPolyRoots_mono le_rfl (union_subset_union_right _ (range_comp_subset_range _ y))
    (related.mem_smallPolyRoots free)

/-! ### Denominators -/

/-- For a root `a` of size `g` over no constants there is a positive integer `N ≤ 2 ^ g` such that
`N * a` is integral over `ℤ`: up to sign, the leading coefficient of its equation. -/
theorem exists_le_two_pow_isIntegral_natCast_mul (ha : a ∈ smallPolyRoots g ∅) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ g ∧ IsIntegral ℤ (N * a) := by
  obtain ⟨Q, small, ne, root⟩ :=
    exists_eval₂_eq_zero_of_mem_smallPolyRoots (U := ∅) (algebraMap ℤ K) (by simpa)
  have le : Q.leadingCoeff.natAbs ≤ 2 ^ g := by
    simpa [mem_smallPolyValues_empty] using polynomial_coeff_mem_smallPolyValues small Q.natDegree
  have integral : IsIntegral ℤ (Q.leadingCoeff.sign • Q.leadingCoeff • a) :=
    (isIntegral_leadingCoeff_smul Q a root).smul _
  rw [smul_smul, Int.sign_mul_self_eq_natAbs, natCast_zsmul, nsmul_eq_mul] at integral
  exact ⟨_, by simpa, le, integral⟩

/-- **A consequence of the rational root theorem**: a rational root of a nonzero integer polynomial
of size `g` has denominator at most `2 ^ g`. -/
theorem den_le_of_mem_smallPolyRoots {q : ℚ} (hq : q ∈ smallPolyRoots g ∅) : q.den ≤ 2 ^ g := by
  obtain ⟨N, pos, le, integral⟩ := exists_le_two_pow_isIntegral_natCast_mul hq
  obtain ⟨m, (eq : (m : ℚ) = N * q)⟩ := IsIntegrallyClosed.isIntegral_iff.1 integral
  have dvd : q.den ∣ N := by
    simpa [Rat.divInt_eq_div, eq, pos.ne', Int.natCast_dvd_natCast] using Rat.den_dvd m N
  exact (Nat.le_of_dvd pos dvd).trans le

/-- A rational number whose numerator and denominator are at most `g` in absolute value is a root of
size `g` over no constants: it is a root of `den · X - num`. -/
theorem mem_smallPolyRoots_of_num_den_le {q : ℚ} (le : q.num.natAbs ≤ g ∧ q.den ≤ g) :
    q ∈ smallPolyRoots g ∅ := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one.2 (q.pos.trans_le le.2)
  have numerator : (q.den : ℚ) * q ^ 1 ∈ smallPolyValues g ∅ := by
    simpa using intCast_mem_smallPolyValues (le.1.trans g.lt_two_pow_self)
  exact mem_smallPolyRoots_of_mul_pow_mem 1
    (natCast_mem_smallPolyValues_of_le_two_pow (le.2.trans g.lt_two_pow_self)) (by simp)
    numerator le_rfl

end Size
