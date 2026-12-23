import Lib.CommAlg.Generators
import Lib.Curve.Extension.Integral
import Lib.Polynomial.Divisibility.Relations

/-!
# Integral elements: change of base, normality

This file collects elementary facts on integral elements of commutative rings. First, a
homomorphism that sends the base ring to integral elements sends every integral element to an
integral element (`IsIntegral.map_of_forall_isIntegral`), by transitivity. Second, a domain is
normal if `b ≠ 0` divides `a` whenever the values of `a / b` at points satisfy a monic equation
(`IsIntegrallyClosed.of_dvd`). It is used for rings of holomorphic functions and of
automorphic forms; the first fact is used in elimination theory, for unramified covers and for
automorphic forms. Last, an integral fraction is almost integral
(`IsIntegral.isAlmostIntegral_of_mem_closure`).
-/

open Polynomial

/-! ### Change of the base -/

/-- If `a` is integral over `S` and the homomorphism `φ` sends every element of `S` to an element
that is integral over `R`, then `φ a` is integral over `R`. -/
theorem IsIntegral.map_of_forall_isIntegral {S A R B : Type*} [CommRing S] [CommRing A]
    [Algebra S A] [CommRing R] [CommRing B] [Algebra R B] {a : A}
    (ha : IsIntegral S a) (φ : A →+* B)
    (base : ∀ s, IsIntegral R (φ (algebraMap S A s))) : IsIntegral R (φ a) :=
  isIntegral_trans _ <| ha.map_of_comp_eq
    ((φ.comp (algebraMap S A)).codRestrict (integralClosure R B) base) φ rfl

/-- Let `b` be integral over `R[s]`. If the homomorphism `f` sends the elements of `R` and of `s` to
elements that are integral over `A`, then `f b` is integral over `A`. -/
theorem IsIntegral.map_of_generators {R A B E : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommRing E] [Algebra R B] [Algebra A E] {s : Set B} {b : B}
    (hb : IsIntegral (Algebra.adjoin R s) b) (f : B →+* E)
    (constants : ∀ c, IsIntegral A (f (algebraMap R B c)))
    (generators : ∀ a ∈ s, IsIntegral A (f a)) : IsIntegral A (f b) :=
  hb.map_of_forall_isIntegral f fun c ↦
    f.apply_mem_of_mem_adjoin (S := integralClosure A E) c.2 constants generators

/-- An element integral over `R[s]` is integral over any `R`-algebra over which `s` is integral. -/
theorem IsIntegral.of_adjoin_of_forall_isIntegral {R S L : Type*} [CommRing R] [CommRing S]
    [CommRing L] [Algebra R S] [Algebra S L] [Algebra R L] [IsScalarTower R S L] {s : Set L} {a : L}
    (ha : IsIntegral (Algebra.adjoin R s) a) (hs : ∀ x ∈ s, IsIntegral S x) : IsIntegral S a :=
  ha.map_of_generators (.id L)
    (fun c ↦ IsScalarTower.algebraMap_apply R S L c ▸ isIntegral_algebraMap) hs

/-- For an injective `R`-algebra homomorphism `f`, the element `f a` is integral over `R[f(t)]` if
and only if `a` is integral over `R[t]`. -/
theorem isIntegral_adjoin_range_comp_iff {R A B ι : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (injective : Function.Injective f) {t : ι → A}
    {a : A} : IsIntegral (Algebra.adjoin R (.range (f ∘ t))) (f a) ↔
      IsIntegral (Algebra.adjoin R (.range t)) a := by
  -- Both say that the element is integral over the polynomial ring.
  simp only [isIntegral_adjoin_range_iff_isIntegralElem, Function.comp_def,
    ← MvPolynomial.comp_aeval]
  exact RingHom.IsIntegralElem.map_iff (g := f.toRingHom) injective

/-! ### Normal domains -/

/-- **Normality tested at points.** Let `R` be a domain and `K` a field. Suppose that `b ≠ 0`
divides `a` whenever some monic polynomial `p` over `R` has the root `a / b` at each point
`φ : R → K` with `φ b ≠ 0`. Then `R` is integrally closed. -/
theorem IsIntegrallyClosed.of_dvd {R : Type*} [CommRing R] [IsDomain R] (K : Type*) [Field K]
    (dvd : ∀ (a b : R) (p : R[X]), b ≠ 0 → p.Monic →
      (∀ φ : R →+* K, φ b ≠ 0 → p.eval₂ φ (φ a / φ b) = 0) → b ∣ a) : IsIntegrallyClosed R := by
  -- Let the fraction `a / b` be a root of `p`, of degree `n`. The equation `bⁿ p(a / b) = 0` holds
  -- in `R`, so at each point.
  refine (isIntegrallyClosed_iff (FractionRing R)).2 fun {x} ⟨p, monic, root⟩ ↦ ?_
  obtain ⟨a, b, mem, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have cleared : (p.scaleRoots b).eval a = 0 := by
    simpa [aeval_algebraMap_apply] using
      scaleRoots_aeval_eq_zero_of_aeval_div_eq_zero (IsFractionRing.injective R _) root mem
  have at_point (φ : R →+* K) (ne : φ b ≠ 0) : p.eval₂ φ (φ a / φ b) = 0 := by
    simpa [mul_div_cancel₀, ne, cleared] using scaleRoots_eval₂_mul (p := p) φ (φ a / φ b) b
  have hb := nonZeroDivisors.ne_zero mem
  obtain ⟨c, rfl⟩ := dvd a b p hb monic at_point
  exact ⟨c, by simp [hb]⟩

/-- An element of the field of fractions of a subring `R` that is integral over `R` is almost
integral: its powers have a common denominator. -/
theorem IsIntegral.isAlmostIntegral_of_mem_closure {Ω : Type*} [Field Ω] {R : Subring Ω} {s : Ω}
    (hs : IsIntegral R s) (mem : s ∈ Subfield.closure R) : IsAlmostIntegral R s := by
  obtain ⟨n, hn, d, hd, rfl⟩ := Subfield.mem_closure_iff.1 mem
  rw [R.closure_eq] at hn hd
  refine hs.isAlmostIntegral_of_exists_smul_mem_range ?_
  obtain rfl | ne := eq_or_ne d 0
  · exact ⟨1, by simp⟩
  · exact ⟨⟨d, hd⟩, by simpa [Subtype.ext_iff], ⟨n, hn⟩, (mul_div_cancel₀ n ne).symm⟩
