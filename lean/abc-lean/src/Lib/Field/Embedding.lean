import Lib.Field.Automorphism.Steinitz
import Lib.Field.Transcendence.Basis

/-!
# Homomorphisms to an algebraically closed field

This file extends ring homomorphisms whose target is an algebraically closed field.

An embedding in such a field extends along an algebraic extension of domains. Hence any homomorphism
to it extends along an integral extension of rings, by lying over for prime ideals
(`IsAlgClosed.exists_ringHom_extend_of_isIntegral`), and the values of an embedding on a
transcendence basis can be any algebraically independent elements
(`IsTranscendenceBasis.exists_algHom_comp_eq`). So an algebraically closed extension of a field `K`
contains a copy of every extension of `K` of at most the same transcendence degree
(`nonempty_algHom_of_trdeg_le`). This is used to embed fields in `ℂ` and to extend homomorphisms
to places (`Lib.Valuation.Place.Chevalley`).

Reference: Steinitz, *Algebraische Theorie der Körper*, 1910; Lang, *Algebra*, 3rd ed.; for
universal domains, Weil, *Foundations of Algebraic Geometry*, 1946.
-/

open Cardinal IntermediateField MvPolynomial Set

universe u

/-! ### Algebraic and integral extensions -/

/-- A nonzero element of a domain that is algebraic over `ℤ` has a nonzero image in every ring of
large characteristic `p`, as it divides a nonzero integer `n`: take `p > |n|`. -/
theorem eventually_map_ne_zero {R : Type*} [CommRing R] [IsDomain R] [Algebra.IsAlgebraic ℤ R]
    {a : R} (ne : a ≠ 0) :
    ∀ᶠ p in Filter.atTop, ∀ (κ : Type) [CommRing κ] [CharP κ p] (ψ : R →+* κ), ψ a ≠ 0 := by
  obtain ⟨n, n_ne, dvd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) a).exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero ne)
  filter_upwards [Filter.eventually_gt_atTop n.natAbs] with p lt κ _ _ ψ zero
  have p_dvd : (p : ℤ) ∣ n := by simpa [zero, CharP.intCast_eq_zero_iff κ p] using map_dvd ψ dvd
  exact n_ne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs p_dvd lt)

/-- Let `R` be a domain that is algebraic over a subring `A`. Every embedding of `A` in an
algebraically closed field extends to a homomorphism on `R`. -/
theorem IsAlgClosed.exists_comp_eq_of_injective {A L : Type*} (R : Type*) [CommRing A]
    [CommRing R] [IsDomain R] [Algebra A R] [FaithfulSMul A R] [Algebra.IsAlgebraic A R] [Field L]
    [IsAlgClosed L] {f : A →+* L} (injective : Function.Injective f) :
    ∃ ι : R →+* L, ι.comp (algebraMap A R) = f := by
  let := f.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective A L).2 injective
  have := injective.isDomain
  exact ⟨_, (lift : R →ₐ[A] L).comp_algebraMap⟩

/-- A homomorphism `f` from `A` to an algebraically closed field extends to an integral `A`-algebra
`B`, provided that `f` vanishes on the kernel of `A → B`. -/
theorem IsAlgClosed.exists_ringHom_extend_of_isIntegral {A B E : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] [Field E] [IsAlgClosed E] (f : A →+* E)
    (ker_le : RingHom.ker (algebraMap A B) ≤ RingHom.ker f) :
    ∃ g : B →+* E, g.comp (algebraMap A B) = f := by
  -- Take a prime `Q` over the kernel of `f`, and extend `f` to the domain `B / Q`.
  have := RingHom.ker_isPrime f
  obtain ⟨Q, -, prime, under_eq⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f) ⊥ ker_le
  obtain ⟨g, hg⟩ := exists_comp_eq_of_injective (B ⧸ Q)
    (RingHom.lift_injective_of_ker_le_ideal (Q.under A) under_eq.le under_eq.ge)
  exact ⟨g.comp (Ideal.Quotient.mk Q), RingHom.ext fun a ↦ congr($hg (Ideal.Quotient.mk _ a))⟩

/-! ### Embeddings and universal domains -/

/-- Let `z` be a transcendence basis of a domain `K` over `k`, and `x` an algebraically independent
family in an algebraically closed field `Ω`. Some homomorphism `K → Ω` over `k` sends `z` to `x`. -/
theorem IsTranscendenceBasis.exists_algHom_comp_eq {k K Ω ι : Type*} [Field k] [CommRing K]
    [IsDomain K] [Field Ω] [IsAlgClosed Ω] [Algebra k K] [Algebra k Ω] {z : ι → K}
    (hz : IsTranscendenceBasis k z) {x : ι → Ω} (hx : AlgebraicIndependent k x) :
    ∃ j : K →ₐ[k] Ω, j ∘ z = x := by
  -- The ring `k[z]` embeds in `Ω` by `x`, and `K` is algebraic over it.
  have := hz.isAlgebraic
  let e := hz.1.aevalEquiv
  obtain ⟨j, hj⟩ := IsAlgClosed.exists_comp_eq_of_injective K
    (f := ((aeval x).comp e.symm.toAlgHom).toRingHom)
    (Function.Injective.comp (g := aeval x) hx e.symm.injective)
  have value (p : MvPolynomial ι k) : j (aeval z p) = aeval x p := by
    simpa [e] using congr($hj (e p))
  exact ⟨⟨j, fun c ↦ by simpa using value (C c)⟩, _root_.funext fun i ↦ by simpa using value (X i)⟩

/-- A field extension `M / K` embeds over `K` in every algebraically closed extension whose
transcendence degree is at least that of `M`. -/
theorem nonempty_algHom_of_trdeg_le {K L M : Type u} [Field K] [Field L] [Field M] [Algebra K L]
    [Algebra K M] [IsAlgClosed L] (le : Algebra.trdeg K M ≤ Algebra.trdeg K L) :
    Nonempty (M →ₐ[K] L) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K M
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K L
  obtain ⟨e⟩ : #s ≤ #t := by rwa [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg]
  exact (hs.exists_algHom_comp_eq (ht.1.comp e e.injective)).nonempty

/-- A universal domain over `K` in the sense of Weil: the algebraic closure of the field of rational
functions over `K` in countably many variables. Every finitely generated extension of `K` embeds in
it. -/
abbrev UniversalDomain (K : Type u) [Field K] : Type u :=
  AlgebraicClosure (FractionRing (MvPolynomial ℕ K))
