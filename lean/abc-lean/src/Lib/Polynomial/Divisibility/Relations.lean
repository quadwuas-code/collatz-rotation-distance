import Lib.Polynomial.Divisibility.FractionField
import Lib.Polynomial.Multivariate.TotalDegree

/-!
# The ideal of relations of a point of a hypersurface

This file shows that the polynomial relations of a generic point of a hypersurface are the multiples
of one polynomial. Let `R` be a unique factorization domain and `x` a tuple in a domain that is an
`R`-algebra; a relation of `x` is a polynomial over `R` that vanishes at `x`.

If all coordinates of `x` but one are algebraically independent, then an irreducible relation
divides all relations (`AlgebraicIndependent.aeval_eq_zero_iff_dvd`). So one prime generates them,
if `x` is algebraically dependent
(`AlgebraicIndependent.exists_prime_forall_aeval_eq_zero_iff_dvd`). The proof regards the
relations as polynomials in the remaining variable and applies Gauss's lemma. If `R` is a field and
the remaining coordinate is integral over the others, the generator can be taken monic
(`exists_monic_forall_aeval_eq_zero_iff_dvd`). The file also counts the roots of relations
(`encard_setOf_aeval_eq_zero_le`), and has Eisenstein's criterion for `X ^ N - a`
(`Polynomial.irreducible_X_pow_sub_C_of_squarefree`) and the fact that finitely many equations
suffice for a zero set (`exists_fin_forall_aeval_eq_zero`). It is used for degrees of relations
(`Lib.Field.Transcendence.RelationDegree`), among others.
-/

open MvPolynomial

/-! ### Polynomials in several variables -/

/-- A family of polynomials in finitely many variables over a field `k` has a finite subfamily with
the same common zeros in every `k`-algebra `L`. -/
theorem MvPolynomial.exists_fin_forall_aeval_eq_zero {k τ ι : Type*} [Field k] [Finite τ]
    (p : ι → MvPolynomial τ k) : ∃ (n : ℕ) (j : Fin n → ι),
      ∀ {L : Type*} [CommRing L] [Algebra k L] (x : τ → L),
        (∀ i, aeval x (p (j i)) = 0) ↔ ∀ i, aeval x (p i) = 0 := by
  obtain ⟨s, subset, span_eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range p)).1
    (IsNoetherian.noetherian (Ideal.span (Set.range p)))
  choose j hj using fun i => subset (s.equivFin.symm i).2
  refine ⟨_, j, fun x => ⟨fun zero i => ?_, fun zero _ => zero _⟩⟩
  have le : Ideal.span (s : Set (MvPolynomial τ k)) ≤ RingHom.ker (aeval x) :=
    Ideal.span_le.2 fun q hq => by simpa [hj] using zero (s.equivFin ⟨q, hq⟩)
  exact le (span_eq.le (Ideal.subset_span ⟨i, rfl⟩))

namespace MvPolynomial

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- An ideal is spanned, as a module, by the multiples of its generators by monomials. -/
theorem restrictScalars_span_le {F : Set (MvPolynomial σ R)} {N : Submodule R (MvPolynomial σ R)}
    (h : ∀ a, ∀ f ∈ F, monomial a 1 * f ∈ N) : (Ideal.span F).restrictScalars R ≤ N := by
  rw [← Submodule.span_smul_of_span_eq_top (basisMonomials σ R).span_eq, Submodule.span_le]
  rintro _ ⟨_, ⟨a, rfl⟩, f, hf, rfl⟩
  exact h a f hf

/-- The value of `P` at `(x, y)` is the value of `P (X, y)` at `x`. -/
theorem aeval_optionElim (P : MvPolynomial (Option σ) R) (x : S) (y : σ → S) :
    aeval (fun o ↦ o.elim x y) P = ((optionEquivLeft R σ P).map (aeval y).toRingHom).eval x := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P o hP => cases o <;> simp [hP]

/-- Regard `P` as a polynomial in the variable `e none`. Substituting the other `x i` in its
coefficients and `x (e none)` for the variable gives the value of `P` at `x`. -/
theorem eval₂_optionEquivLeft_rename {ι : Type*} (e : Option σ ≃ ι) (P : MvPolynomial ι R)
    (x : ι → S) : (optionEquivLeft R σ (rename e.symm P)).eval₂ (aeval (x ∘ e ∘ some)).toRingHom
      (x (e none)) = aeval x P := by
  have x_eq : (·.elim (x (e none)) (x ∘ e ∘ some)) ∘ e.symm = x :=
    (e.comp_symm_eq ..).2 (by ext (_ | _) <;> rfl)
  rw [← Polynomial.eval_map, ← aeval_optionElim, aeval_rename, x_eq]

/-- If `P` is regarded as a polynomial in the variable `none`, its derivative is the partial
derivative of `P` with respect to that variable. -/
theorem optionEquivLeft_pderiv_none (P : MvPolynomial (Option σ) R) :
    optionEquivLeft R σ (pderiv none P) = (optionEquivLeft R σ P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P o hP => cases o <;> simp [hP, mul_comm]

end MvPolynomial

/-- An element `a` is integral over the subalgebra `R[t]` if and only if it is integral over the
polynomial ring `R[X]`, acting by `X i ↦ t i`. This allows one to choose polynomials that represent
the coefficients of an equation of integral dependence. -/
theorem isIntegral_adjoin_range_iff_isIntegralElem {R L ι : Type*} [CommRing R] [CommRing L]
    [Algebra R L] {t : ι → L} {a : L} : IsIntegral (Algebra.adjoin R (Set.range t)) a ↔
      (aeval t : MvPolynomial ι R →ₐ[R] L).toRingHom.IsIntegralElem a := by
  -- `R[t]` is the image of the evaluation `j`. In the tower `R[X] → R[t] → L` the first map is
  -- onto, hence integral.
  let j : MvPolynomial ι R →ₐ[R] L := aeval t
  algebraize [j.toRingHom, j.rangeRestrict.toRingHom]
  have : IsScalarTower (MvPolynomial ι R) j.range L := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral (MvPolynomial ι R) j.range :=
    Algebra.isIntegral_of_surjective j.rangeRestrict_surjective
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨isIntegral_trans a, .tower_top⟩

/-! ### Roots and monic relations -/

namespace MvPolynomial

open Set

variable {K A ι τ : Type*} [Field K] [CommRing A] [Algebra K A] [IsDomain A] {y : τ → A} {d : ℕ}

/-- Let `P` have degree at most `d`, and let its leading coefficient in the first variable (the one
with index `none`) not vanish at `y`. Then `P (a, y) = 0` has at most `d` roots `a` in the domain
`A`. -/
theorem encard_setOf_aeval_eq_zero_le {P : MvPolynomial (Option τ) K} (degree : P.totalDegree ≤ d)
    (leading : aeval y (optionEquivLeft K τ P).leadingCoeff ≠ 0) :
    {a | aeval (Option.elim · a y) P = 0}.encard ≤ d := by
  classical
  let q := (optionEquivLeft K τ P).map (aeval y).toRingHom
  have ne : q ≠ 0 := Polynomial.leadingCoeff_ne_zero.1
    ((Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ leading).trans_ne leading)
  have roots : {a | aeval (Option.elim · a y) P = 0} = q.roots.toFinset := by
    simpa [Set.ext_iff, aeval_optionElim, q] using fun _ _ ↦ ne
  grw [roots, encard_coe_eq_coe_finsetCard, Multiset.toFinset_card_le, q.card_roots',
    Polynomial.natDegree_map_le, natDegree_optionEquivLeft, degreeOf_le_totalDegree, degree]

/-- Let each `P i` have degree at most `d`, with a leading coefficient in the first variable that
does not vanish at `y`. Then at most `d ^ #ι` tuples `x` in the domain `A` satisfy
`P i (x i, y) = 0` for all `i`. -/
theorem encard_setOf_aeval_eq_zero_le_pow_card [Fintype ι] {P : ι → MvPolynomial (Option τ) K}
    (degree : ∀ i, (P i).totalDegree ≤ d)
    (leading : ∀ i, aeval y (optionEquivLeft K τ (P i)).leadingCoeff ≠ 0) :
    {x : ι → A | ∀ i, aeval (Option.elim · (x i) y) (P i) = 0}.encard ≤ (d ^ Fintype.card ι :) := by
  simpa [pi, ← encard_pi_eq_prod_encard] using Finset.prod_le_pow_card .univ _ _
    fun i _ ↦ encard_setOf_aeval_eq_zero_le (degree i) (leading i)

/-- In a domain, let `y` be algebraically independent over the field `K` and `a` integral over
`K[y]`. Then the relations of `(a, y)` are exactly the multiples of one polynomial that is monic in
the variable of `a`. -/
theorem exists_monic_forall_aeval_eq_zero_iff_dvd (hy : AlgebraicIndependent K y) {a : A}
    (ha : IsIntegral (Algebra.adjoin K (range y)) a) :
    ∃ P : MvPolynomial (Option τ) K, (optionEquivLeft K τ P).Monic ∧
      ∀ W, aeval (fun o : Option τ => o.elim a y) W = 0 ↔ P ∣ W := by
  -- Take the minimal polynomial of `a` over the integrally closed ring `K[y]`, a polynomial ring.
  let _ : Algebra (MvPolynomial τ K) A := (aeval y).toAlgebra
  have : FaithfulSMul (MvPolynomial τ K) A := (faithfulSMul_iff_algebraMap_injective _ _).2 hy
  have integral : IsIntegral (MvPolynomial τ K) a := isIntegral_adjoin_range_iff_isIntegralElem.1 ha
  refine ⟨(optionEquivLeft K τ).symm (minpoly (MvPolynomial τ K) a), ?_, fun W => ?_⟩
  · simpa using minpoly.monic integral
  · rw [aeval_optionElim, Polynomial.eval_map, ← map_dvd_iff (optionEquivLeft K τ),
      AlgEquiv.apply_symm_apply]
    exact minpoly.isIntegrallyClosed_dvd_iff integral _

end MvPolynomial

/-! ### Irreducible polynomials -/

namespace AlgebraicIndependent

variable {R A ι τ : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [CommRing A]
  [IsDomain A] [Algebra R A]

omit [IsDomain A] in
/-- **The equation of a hypersurface.** Let all the `x i` but the one with index `e none` be
algebraically independent over the unique factorization domain `R`, and let `Q` be an irreducible
polynomial that vanishes at `x`.
Then a polynomial vanishes at `x` if and only if it is a multiple of `Q`. -/
theorem aeval_eq_zero_iff_dvd {x : ι → A} {e : Option τ ≃ ι}
    (hx : AlgebraicIndependent R (x ∘ e ∘ some))
    {Q : MvPolynomial ι R} (hQ : Irreducible Q) (root : aeval x Q = 0) (P : MvPolynomial ι R) :
    aeval x P = 0 ↔ Q ∣ P := by
  -- Regard `P` as a polynomial `φ P` in the variable `e none`, and apply Gauss's lemma.
  let φ := (renameEquiv R e.symm).trans (optionEquivLeft R τ)
  have value (P) : (φ P).eval₂ (aeval (x ∘ e ∘ some)).toRingHom (x (e none)) = aeval x P :=
    eval₂_optionEquivLeft_rename e P x
  rw [← value, (hQ.map φ).eval₂_eq_zero_iff_dvd hx ((value Q).trans root), map_dvd_iff]

/-- Let `x` be a tuple in a domain, algebraically dependent over the unique factorization domain
`R`, and all the `x i` but the one with index `e none` independent. Then the polynomials that vanish
at `x` are the multiples of one prime polynomial. -/
theorem exists_prime_forall_aeval_eq_zero_iff_dvd {x : ι → A}
    (dependent : ¬ AlgebraicIndependent R x) (e : Option τ ≃ ι)
    (hx : AlgebraicIndependent R (x ∘ e ∘ some)) :
    ∃ Q : MvPolynomial ι R, Prime Q ∧ ∀ P, aeval x P = 0 ↔ Q ∣ P := by
  obtain ⟨Q, root, prime⟩ := (RingHom.ker_isPrime (aeval (R := R) x)).exists_mem_prime_of_ne_bot
    (mt algebraicIndependent_iff_ker_eq_bot.2 dependent)
  exact ⟨Q, prime, hx.aeval_eq_zero_iff_dvd prime.irreducible root⟩

omit [UniqueFactorizationMonoid R] [IsDomain A] in
/-- Over a domain `R`, let `Q` divide every polynomial that vanishes at `x`. If `Q` involves the
variable with index `e none`, then the other `x i` are algebraically independent. -/
theorem of_degreeOf_ne_zero {x : ι → A} {Q : MvPolynomial ι R} (dvd : ∀ P, aeval x P = 0 → Q ∣ P)
    (e : Option τ ≃ ι) (involves : Q.degreeOf (e none) ≠ 0) :
    AlgebraicIndependent R (x ∘ e ∘ some) := by
  -- A relation `P ≠ 0` of the others is a multiple of `Q`, so it would involve that variable too.
  classical
  refine algebraicIndependent_iff.2 fun P root ↦ by_contra fun ne ↦ ?_
  obtain ⟨U, eq⟩ : Q ∣ rename (e ∘ some) P := dvd _ (by rwa [aeval_rename])
  obtain ⟨Q_ne, U_ne⟩ : Q ≠ 0 ∧ U ≠ 0 := by
    rwa [← mul_ne_zero_iff, ← eq,
      map_ne_zero_iff _ (rename_injective _ (e.injective.comp (Option.some_injective τ)))]
  have mem : e none ∈ (rename (e ∘ some) P).vars := by
    simp [mem_vars_iff_degreeOf_ne_zero, eq, degreeOf_mul_eq Q_ne U_ne, involves]
  simpa using vars_rename _ P mem

end AlgebraicIndependent

/-- **Eisenstein's criterion** for a binomial: over a unique factorization domain, `X ^ N - a` is
irreducible if `N > 0` and `a` is squarefree and not a unit. -/
theorem Polynomial.irreducible_X_pow_sub_C_of_squarefree {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {a : R} (squarefree : Squarefree a) (ha : ¬IsUnit a) {N : ℕ}
    (hN : 0 < N) : Irreducible (X ^ N - C a) := by
  obtain ⟨p, hp, p_dvd⟩ := WfDvdMonoid.exists_irreducible_factor ha squarefree.ne_zero
  have prime := (Ideal.span_singleton_prime hp.ne_zero).2 hp.prime
  have monic : (X ^ N - C a).Monic := monic_X_pow_sub_C a hN.ne'
  have simple : ¬p ^ 2 ∣ a := fun dvd ↦ hp.not_isUnit (squarefree p (by rwa [← sq]))
  have eisenstein : (X ^ N - C a).IsEisensteinAt (Ideal.span {p}) :=
    monic.isEisensteinAt_of_mem_of_notMem prime.ne_top
      (by simp +contextual [Nat.ne_of_lt, coeff_C, Ideal.mem_span_singleton, apply_ite, p_dvd])
      (by simpa [hN.ne, Ideal.span_singleton_pow, Ideal.mem_span_singleton])
  exact eisenstein.irreducible prime monic.isPrimitive (by simpa)
