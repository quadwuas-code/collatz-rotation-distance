import Mathlib

/-!
# Descent of polynomial conditions to the base field

This file replaces a condition given by a polynomial `f` over a commutative `k`-algebra `L` by
conditions given by polynomials over the field `k`. Expanding the coefficients of `f` in a basis of
`L` over `k` writes `f` as a combination of polynomials over `k`. Each of these polynomials vanishes
at every zero of `f` with coordinates in `k`, or in a ring that is linearly disjoint from `L`.

So if `f(x) ≠ 0` at a point `x`, there is a polynomial `g` over `k` with `g(x) ≠ 0` that vanishes at
all such zeros of `f` (`exists_aeval_ne_zero_of_linearIndependent`). This is used in
`Lib.Field.Automorphism.GenericPoint` and `Lib.Abelian.Theta.Embedding`, among others. Over a
localisation it suffices to clear the denominators (`exists_map_eq_smul`, `exists_C_mul_mem`).
-/

namespace MvPolynomial

section

variable {R S σ : Type*} [CommRing R] [CommRing S] [Algebra R S] (N : Submonoid R)
  [IsLocalization N S]

attribute [local instance] algebraMvPolynomial

/-- **Clearing denominators.** A polynomial over a localisation `S` of `R` has a multiple, by one of
the inverted elements, that has coefficients in `R`. -/
theorem exists_map_eq_smul (P : MvPolynomial σ S) :
    ∃ n ∈ N, ∃ Q : MvPolynomial σ R, Q.map (algebraMap R S) = n • P := by
  obtain ⟨⟨Q, _, n, hn, rfl⟩, eq⟩ := IsLocalization.surj (N.map (C (σ := σ))) P
  exact ⟨n, hn, Q, by simpa [mul_comm, Algebra.smul_def] using eq.symm⟩

/-- **Clearing denominators in an ideal.** If `f` lies in the extension of the ideal `J` to a
localisation `S` of the coefficients `R`, then one of the inverted elements multiplies `f` into
`J`. -/
theorem exists_C_mul_mem {J : Ideal (MvPolynomial σ R)} {f : MvPolynomial σ R}
    (mem : f.map (algebraMap R S) ∈ J.map (map (algebraMap R S))) : ∃ n ∈ N, C n * f ∈ J := by
  simpa using
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (N.map C) (MvPolynomial σ S) J f).1 mem

end

variable (k : Type*) {L M σ : Type*} [Field k] [CommRing L] [CommRing M] [Algebra k L] [Algebra k M]
  [Algebra L M] [IsScalarTower k L M] {f : MvPolynomial σ L} {x : σ → M}

/-- **Descent of an inequation.** Let `φ` map `L` to an algebra `S` over the `k`-algebra `B`, so
that a basis `e` of `L` over `k` stays linearly independent over `B`; the example is `S = L ⊗[k] B`.
If `f(x) ≠ 0` at a point `x` over an `L`-algebra, there is a polynomial `g` over `k`, whose
monomials all occur in `f`, such that `g(x) ≠ 0`, and `g` vanishes at all points `y` over `B` with
`f(y) = 0` in `S`. -/
theorem exists_aeval_ne_zero_of_linearIndependent {B S ι : Type*} [CommRing B] [CommRing S]
    [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S] (φ : L →ₐ[k] S)
    {e : Module.Basis ι k L} (independent : LinearIndependent B (φ ∘ e)) (ne : aeval x f ≠ 0) :
    ∃ g : MvPolynomial σ k, g.support ⊆ f.support ∧ aeval x g ≠ 0 ∧
      ∀ y : σ → B, f.eval₂ φ (algebraMap B S ∘ y) = 0 → aeval y g = 0 := by
  -- Write `f = ∑ e i ⊗ g i` in `L ⊗ k[X]`, and take a term `g i` that does not vanish at `x`.
  obtain ⟨t, rfl⟩ := (algebraTensorAlgEquiv k L).surjective f
  obtain ⟨g, rfl⟩ := t.eq_repr_basis_left e
  obtain ⟨i, hi, term_ne⟩ : ∃ i ∈ g.support, aeval x (g i) ≠ 0 := by
    by_contra! zero
    simp +contextual [Finsupp.sum, aeval_map_algebraMap, zero, -Finsupp.mem_support_iff] at ne
  refine ⟨g i, fun m ↦ ?_, term_ne, fun y zero ↦ ?_⟩
  · -- Where a coefficient of `f` is zero, those of the `g j` are a relation among the `e j`.
    have trivial : ∑ j ∈ g.support, (g j).coeff m • e j = 0 → (g i).coeff m = 0 :=
      (linearIndependent_iff'.1 e.linearIndependent _ _ · i hi)
    simpa [Finsupp.sum, coeff_map, Algebra.smul_def, mul_comm, not_imp_not] using trivial
  · -- At a zero of `f` the values of the `g j` are a relation among the `φ (e j)`.
    have relation : ∑ j ∈ g.support, aeval y (g j) • φ (e j) = 0 := by
      simpa [Finsupp.sum, ← aeval_def, aeval_algebraMap_apply, Algebra.smul_def,
        mul_comm] using zero
    exact linearIndependent_iff'.1 independent _ _ relation i hi

/-- If `f(x) ≠ 0` at a point `x` over an `L`-algebra, there is a polynomial `g` over `k`, whose
monomials all occur in `f`, such that `g(x) ≠ 0`, and `g` vanishes at all zeros `y` of `f` over
`k`. -/
theorem exists_aeval_ne_zero_forall_eval_imp (ne : aeval x f ≠ 0) :
    ∃ g : MvPolynomial σ k, g.support ⊆ f.support ∧ aeval x g ≠ 0 ∧
      ∀ y : σ → k, eval (algebraMap k L ∘ y) f = 0 → aeval y g = 0 :=
  exists_aeval_ne_zero_of_linearIndependent k (.id k L)
    (Module.Basis.ofVectorSpace k L).linearIndependent ne

/-- For a `k`-linear form `π` on `L`, the function `y ↦ π (f(y))` on points over `k` is given by a
polynomial over `k` whose monomials all occur in `f`. -/
theorem exists_eval_eq_dual (π : Module.Dual k L) : ∃ g : MvPolynomial σ k, g.support ⊆ f.support ∧
    ∀ y : σ → k, eval y g = π (eval (algebraMap k L ∘ y) f) := by
  classical
  refine ⟨∑ m ∈ f.support, monomial m (π (f.coeff m)), fun m => ?_, fun y => ?_⟩
  · simp +contextual [coeff_monomial]
  · simp [eval_eq _ f, eval_monomial, Finsupp.prod, ← map_pow, ← map_prod, mul_comm,
      ← Algebra.smul_def]

end MvPolynomial
