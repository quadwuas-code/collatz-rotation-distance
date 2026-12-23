import Lib.Field.Transcendence.AlgebraicIndependent

/-!
# Automorphisms of algebraically closed fields

This file constructs automorphisms of an algebraically closed field `L`.

Two homomorphisms from one ring to `L` with the same kernel differ by an automorphism of `L` if `L`
has the same transcendence degree over their images (Steinitz's theorem,
`IsAlgClosed.exists_algEquiv_apply_eq_of_trdeg_eq`). The degrees agree if the homomorphisms fix a
field over which the ring has finite transcendence degree. It follows that two elements with the
same minimal polynomial, algebraic or not, are conjugate, and that in characteristic zero an element
of `L` fixed by all automorphisms over a subfield lies in that subfield
(`IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv`). The case `L = ℂ` is taken up in
`Lib.Field.Automorphism.Complex`.

Reference: Steinitz, *Algebraische Theorie der Körper*, 1910; Lang, *Algebra*, 3rd ed., ch. VIII.
-/

open Cardinal Set
open Polynomial (aeval)

variable {L : Type*} [Field L] [IsAlgClosed L]

/-! ### Steinitz's theorem -/

variable {R : Type*} [CommRing R]

/-- Two homomorphisms with the same kernel have isomorphic images. -/
theorem AlgHom.exists_algEquiv_range_of_ker_eq {k A B : Type*} [CommRing k] [CommRing A]
    [CommRing B] [Algebra k R] [Algebra k A] [Algebra k B] {ι : R →ₐ[k] A} {ι' : R →ₐ[k] B}
    (ker_eq : RingHom.ker ι = RingHom.ker ι') :
    ∃ e : ι.range ≃ₐ[k] ι'.range, ∀ x, e (ι.rangeRestrict x) = ι'.rangeRestrict x :=
  -- Both images are isomorphic to `R / ker ι`.
  let e := Ideal.quotientKerEquivRange ι
  let e' := (Ideal.quotientEquivAlgOfEq k ker_eq).trans (Ideal.quotientKerEquivRange ι')
  ⟨e.symm.trans e', fun x ↦ congrArg e' (e.symm_apply_apply x)⟩

namespace IsAlgClosed

/-- **Steinitz's theorem**: two homomorphisms from `R` to an algebraically closed field with the
same kernel differ by an automorphism of the field, if it has the same transcendence degree over the
two images of `R`. -/
theorem exists_algEquiv_apply_eq_of_trdeg_eq {k : Type*} [CommRing k] [Algebra k R] [Algebra k L]
    {ι ι' : R →ₐ[k] L} (ker_eq : RingHom.ker ι = RingHom.ker ι')
    (trdeg_eq : Algebra.trdeg ι.range L = Algebra.trdeg ι'.range L) :
    ∃ σ : L ≃ₐ[k] L, ∀ x, σ (ι x) = ι' x := by
  -- The two images are isomorphic, and there is a bijection between transcendence bases over them.
  obtain ⟨e, he⟩ := AlgHom.exists_algEquiv_range_of_ker_eq ker_eq
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ι.range L
  obtain ⟨B', hB'⟩ := exists_isTranscendenceBasis ι'.range L
  obtain ⟨b⟩ : Nonempty (B ≃ B') := by
    rw [← Cardinal.eq, hB.cardinalMk_eq_trdeg, hB'.cardinalMk_eq_trdeg, trdeg_eq]
  replace hB' := hB'.comp_equiv b
  -- So `L` is an algebraic closure of two isomorphic polynomial rings.
  have := isAlgClosure_of_transcendence_basis _ hB
  have := isAlgClosure_of_transcendence_basis _ hB'
  let ρ := hB.1.aevalEquiv.symm.toRingEquiv.trans <|
    (MvPolynomial.mapEquiv B e.toRingEquiv).trans hB'.1.aevalEquiv.toRingEquiv
  let σ := IsAlgClosure.equivOfEquiv L L ρ
  have value (x) : σ (ι x) = ι' x := by
    simpa [ρ, he] using! IsAlgClosure.equivOfEquiv_algebraMap L L ρ
      (algebraMap ι.range _ (ι.rangeRestrict x))
  exact ⟨.ofRingEquiv (f := σ) fun c ↦ by simpa using value (algebraMap k R c), value⟩

/-- Two homomorphisms with the same kernel, from a `k`-algebra of finite transcendence degree to an
algebraically closed field, differ by an automorphism of this field over `k`. -/
theorem exists_algEquiv_apply_eq_of_ker_eq {k : Type*} [Field k] [Algebra k R] [Algebra k L]
    (finite : Algebra.trdeg k R < ℵ₀) {ι ι' : R →ₐ[k] L} (ker_eq : RingHom.ker ι = RingHom.ker ι') :
    ∃ σ : Gal(L/k), ∀ x, σ (ι x) = ι' x := by
  -- Transcendence degrees add in the towers `k ⊆ ι R ⊆ L`, and the first ones cancel.
  obtain ⟨e, -⟩ := AlgHom.exists_algEquiv_range_of_ker_eq ker_eq
  have small : Algebra.trdeg k ι.range < ℵ₀ := lift_lt_aleph0.1 <|
    (lift_trdeg_le_of_surjective _ ι.rangeRestrict_surjective).trans_lt (lift_lt_aleph0.2 finite)
  refine exists_algEquiv_apply_eq_of_trdeg_eq ker_eq (Cardinal.eq_of_add_eq_add_left ?_ small)
  rw [trdeg_add_eq, e.trdeg_eq, trdeg_add_eq]

end IsAlgClosed

/-! ### Conjugates and fixed elements -/

variable {F : Type*} [Field F] [Algebra F L] {a b : L}

/-- Let `L` be algebraically closed and `E` an intermediate field of `L / F` that is algebraic over
`F`. Every embedding of `E` in `L` over `F` extends to an automorphism of `L`. -/
theorem IntermediateField.exists_algEquiv_extend_of_isAlgebraic {E : IntermediateField F L}
    [Algebra.IsAlgebraic F E] (ι : E →ₐ[F] L) : ∃ τ : Gal(L/F), ∀ a : E, τ a = ι a :=
  IsAlgClosed.exists_algEquiv_apply_eq_of_ker_eq (ι := E.val) (trdeg_eq_zero.trans_lt aleph0_pos)
    (Ideal.ext (by simp))

/-- Two elements of an algebraically closed field with the same minimal polynomial over `F` (which
is `0` if they are transcendental) are conjugate under an automorphism over `F`. -/
theorem IsConjRoot.exists_algEquiv_apply_eq (conj : IsConjRoot F a b) :
    ∃ σ : Gal(L/F), σ a = b := by
  have ker_eq : RingHom.ker (aeval (R := F) a) = RingHom.ker (aeval (R := F) b) := by
    rw [minpoly.ker_aeval_eq_span_minpoly, minpoly.ker_aeval_eq_span_minpoly, conj]
  obtain ⟨σ, hσ⟩ :=
    IsAlgClosed.exists_algEquiv_apply_eq_of_ker_eq trdeg_lt_aleph0_of_finiteType ker_eq
  exact ⟨σ, by simpa using hσ .X⟩

/-- Any two elements of an algebraically closed field that are transcendental over `F` are conjugate
under an automorphism over `F`. -/
theorem Transcendental.exists_algEquiv_apply_eq (ha : Transcendental F a)
    (hb : Transcendental F b) : ∃ σ : L ≃ₐ[F] L, σ a = b :=
  IsConjRoot.exists_algEquiv_apply_eq <| by
    rw [IsConjRoot, minpoly.eq_zero (ha ·.isAlgebraic), minpoly.eq_zero (hb ·.isAlgebraic)]

/-- In an algebraically closed field, a transcendental element `a` is conjugate to `a + b` for every
algebraic element `b`. -/
theorem Transcendental.exists_algEquiv_apply_eq_add (ha : Transcendental F a)
    (hb : IsAlgebraic F b) : ∃ σ : L ≃ₐ[F] L, σ a = a + b :=
  ha.exists_algEquiv_apply_eq fun sum ↦ ha (by simpa using sum.sub hb)

/-- In characteristic zero, an element of an algebraically closed field that is fixed by all
automorphisms over `F` lies in `F`. -/
theorem IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv [CharZero L]
    (fixed : ∀ φ : L ≃ₐ[F] L, φ a = a) : a ∈ range (algebraMap F L) := by
  have : CharZero F := (algebraMap F L).charZero
  -- The element is algebraic, since it is not conjugate to `a + 1`.
  have ha : IsAlgebraic F a := by
    by_contra transcendental
    obtain ⟨σ, moves⟩ : ∃ σ : Gal(L/F), σ a = a + 1 :=
      Transcendental.exists_algEquiv_apply_eq_add transcendental isAlgebraic_one
    simp [fixed] at moves
  -- Its minimal polynomial is separable, so outside `F` it would have a second conjugate.
  by_contra notMem
  obtain ⟨b, ne, conj⟩ : ∃ b, a ≠ b ∧ IsConjRoot F a b :=
    (notMem_iff_exists_ne_and_isConjRoot (minpoly.irreducible ha.isIntegral).separable
      (IsAlgClosed.splits _)).1 notMem
  obtain ⟨σ, rfl⟩ := conj.exists_algEquiv_apply_eq
  exact ne (fixed σ).symm

instance [CharZero L] : Algebra.IsInvariant F L Gal(L/F) :=
  ⟨fun _ ↦ IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv⟩
