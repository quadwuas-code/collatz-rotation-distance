import Mathlib

/-!
# Polynomials over a domain and over its field of fractions

This file transfers statements on polynomials in one variable from the field of fractions `K` of a
domain `R` back to `R`, by clearing denominators.

If `a, b ∈ R[X]` are coprime over `K`, then `u a + v b` is a nonzero constant for some `u, v ∈ R[X]`
(`exists_mul_add_mul_eq_C_of_isCoprime`). If `R` has unique factorization, this and Gauss's lemma
show that an irreducible polynomial divides every polynomial that shares a root with it in a ring
containing `R` (`Irreducible.eval₂_eq_zero_iff_dvd`). Also, a nonzero rational polynomial is a
constant multiple of a primitive integer polynomial (`exists_isPrimitive_eq_C_mul`). These facts are
used, among other places, in `Lib.NumberField.Prime.Large`, `Lib.Polynomial.Divisibility.Relations`
and `Lib.Height.Northcott`.
-/

namespace Polynomial

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]

/-- **Bézout's identity over a domain.** Two polynomials that are coprime over the field of
fractions generate an ideal that contains a nonzero constant. -/
theorem exists_mul_add_mul_eq_C_of_isCoprime {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {a b : R[X]}
    (coprime : IsCoprime (a.map (algebraMap R K)) (b.map (algebraMap R K))) :
    ∃ r ≠ 0, ∃ u v : R[X], u * a + v * b = C r := by
  -- The ring `K[X]` is the localisation of `R[X]` at the nonzero constants.
  let := algebra R K
  have := isLocalization (nonZeroDivisors R) K
  have one : algebraMap R[X] K[X] 1 ∈ (Ideal.span {a, b}).map (algebraMap R[X] K[X]) := by
    simpa [Ideal.map_span, Set.image_pair, Ideal.mem_span_pair] using! coprime
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors R).map C)] at one
  simpa [Ideal.mem_span_pair] using one

/-- Over a unique factorization domain, let `p` be a nonconstant irreducible polynomial that does
not divide `q`. Then `u p + v q` is a nonzero constant for some polynomials `u` and `v`. -/
theorem _root_.Irreducible.exists_mul_add_mul_eq_C [UniqueFactorizationMonoid R] {p q : R[X]}
    (hp : Irreducible p) (pos : 0 < p.natDegree) (not_dvd : ¬p ∣ q) :
    ∃ r ≠ 0, ∃ u v : R[X], u * p + v * q = C r := by
  -- By Gauss's lemma `p` and `q` are coprime over the field of fractions.
  have primitive : p.IsPrimitive := hp.isPrimitive pos.ne'
  have irreducible : Irreducible (p.map (algebraMap R (FractionRing R))) :=
    primitive.irreducible_iff_irreducible_map_fraction_map.1 hp
  exact exists_mul_add_mul_eq_C_of_isCoprime
    (irreducible.coprime_iff_not_dvd.2 (mt primitive.dvd_of_fraction_map_dvd_fraction_map not_dvd))

/-- Let `p` be an irreducible polynomial over a unique factorization domain `R`, and `y` a root of
`p` in a ring into which `R` embeds. Then a polynomial over `R` vanishes at `y` if and only if it is
a multiple of `p`. -/
theorem _root_.Irreducible.eval₂_eq_zero_iff_dvd [UniqueFactorizationMonoid R] {φ : R →+* S}
    {p : R[X]} {y : S} (hp : Irreducible p) (injective : Function.Injective φ)
    (root : p.eval₂ φ y = 0) (q : R[X]) : q.eval₂ φ y = 0 ↔ p ∣ q := by
  refine ⟨fun hq ↦ by_contra fun not_dvd ↦ ?_,
    fun dvd ↦ eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ y dvd root⟩
  -- The ideal of `p` and `q` contains a nonzero constant, which vanishes in `S`.
  rw [injective_iff_map_eq_zero] at injective
  obtain ⟨r, ne, u, v, bezout⟩ :=
    hp.exists_mul_add_mul_eq_C (natDegree_pos_of_eval₂_root hp.ne_zero φ root injective) not_dvd
  exact ne (injective r (by simpa [root, hq] using congr(eval₂ φ y $bezout).symm))

/-- A nonzero rational polynomial is a constant multiple of a primitive integer polynomial, which
has the same degree. -/
theorem exists_isPrimitive_eq_C_mul {P : ℚ[X]} (ne : P ≠ 0) : ∃ f : ℤ[X], f.IsPrimitive ∧
    f.natDegree = P.natDegree ∧ ∃ c ≠ 0, P = C c * f.map (algebraMap ℤ ℚ) := by
  -- Clear the denominators, and divide by the content.
  obtain ⟨b, hb, clear⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  set Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  have eq : P = C (Q.content / b : ℚ) * Q.primPart.map (algebraMap ℤ ℚ) := by
    ext i
    rw [Q.eq_C_content_mul_primPart] at clear
    simpa [field, mul_comm, nonZeroDivisors.ne_zero hb] using congr(($clear).coeff i).symm
  have c_ne := C_ne_zero.1 (left_ne_zero_of_mul (eq.symm.trans_ne ne))
  refine ⟨_, Q.isPrimitive_primPart, ?_, _, c_ne, eq⟩
  rw [eq, natDegree_C_mul c_ne, natDegree_map_eq_of_injective (RingHom.injective_int _)]

end Polynomial
