import Lib.CommAlg.Generators

/-!
# Zariski's main theorem at an isolated point of a fibre

This file gives a criterion for a prime to be isolated in its fibre, and applies Zariski's main
theorem there. Let `C` be a ring of finite type over a subring `B`, and `q` a prime of `C`. Suppose
that `q` is the generic point of a component of its fibre over `B`, and that `C / q` is algebraic
over the image of `B`. Then `q` is both minimal and maximal in the fibre, hence isolated
(`Algebra.QuasiFiniteAt.of_isMin_of_isMax`). So each element of `C` becomes integral over `B` after
multiplication by some `r ∉ q` that is integral over `B`. This is the main result,
`Ideal.exists_isIntegral_mul_of_mem_minimalPrimes`. It is used for Krull's principal ideal theorem
in `Lib.CommAlg.Affine.GenericPoint` and for special fibres in `Lib.Projective.ZariskiMain`.
-/

open Algebra PrimeSpectrum Set

/-- Let `C` be of finite type over `B`. If the prime `q` of `C` is both minimal and maximal among
the primes with the same contraction to `B`, then `C` is quasi-finite over `B` at `q`, that is, `q`
is an isolated point of its fibre. -/
theorem Algebra.QuasiFiniteAt.of_isMin_of_isMax {B C : Type*} [CommRing B] [CommRing C]
    [Algebra B C] [FiniteType B C] {q : Ideal C} [q.IsPrime]
    (least : IsMin (Ideal.primesOver.mk (q.under B) q))
    (greatest : IsMax (Ideal.primesOver.mk (q.under B) q)) : QuasiFiniteAt B q := by
  -- The fibre is the spectrum of an algebra of finite type over a field. There a closed point `Q`
  -- that is a component is open.
  let 𝔭 := q.under B
  let e := primesOverOrderIsoFiber B C 𝔭
  let Q := e (Ideal.primesOver.mk 𝔭 q)
  have : IsJacobsonRing (𝔭.Fiber C) := isJacobsonRing_of_finiteType (A := 𝔭.ResidueField)
  have : IsNoetherianRing (𝔭.Fiber C) := FiniteType.isNoetherianRing 𝔭.ResidueField _
  have component : IsClosed {Q} ∧ StableUnderGeneralization {Q} := by
    rw [isClosed_singleton_iff_isMaximal, stableUnderGeneralization_singleton, ← isMax_iff,
      ← isMin_iff, e.isMax_apply, e.isMin_apply]
    exact ⟨greatest, least⟩
  have : QuasiFiniteAt 𝔭.ResidueField Q.asIdeal := .of_isOpen_singleton Q
    ((isOpen_singleton_tfae_of_isNoetherian_of_isJacobsonRing Q).out 1 3 |>.2 component)
  exact .of_quasiFiniteAt_residueField 𝔭 q Q.asIdeal
    (congrArg Subtype.val (e.symm_apply_apply (Ideal.primesOver.mk 𝔭 q)))

/-- **Zariski's main theorem at an isolated point.** Let the finite set `s` generate the `R`-algebra
`C`, and let `B` be a subalgebra. Two conditions make the prime `q` of `C` isolated in its fibre
over `B`. First, `q` is a minimal prime over a set `G` of members of `B`. Second, `q` is the kernel
of a map `χ` to a domain in which `χ s` is algebraic over `χ B`. Then each `x ∈ C` has a denominator
`r ∉ q`: both `r` and `r * x` are integral over `B`. -/
theorem Ideal.exists_isIntegral_mul_of_mem_minimalPrimes {R C D : Type*} [CommRing R] [CommRing C]
    [CommRing D] [IsDomain D] [Algebra R C] {s : Set C} (finite : s.Finite) (top : adjoin R s = ⊤)
    (B : Subalgebra R C) {G : Set C} {q : Ideal C} (minimal : q ∈ (span G).minimalPrimes)
    (subset : G ⊆ B) {χ : C →+* D} (hq : q = RingHom.ker χ)
    (algebraic : ∀ y ∈ s, IsAlgebraic (B.toSubring.map χ) (χ y)) (x : C) :
    ∃ r ∉ q, IsIntegral B r ∧ IsIntegral B (r * x) := by
  -- A prime in the fibre of `q` over `B` contains `G ⊆ q ∩ B`, so `q` is minimal in the fibre.
  have := minimal.isPrime
  have least : IsMin (primesOver.mk (q.under B) q) := fun ⟨p, prime, above⟩ le ↦
    minimal.2 ⟨prime, span_le.2 fun a ha ↦
      above.1.le (x := ⟨a, subset ha⟩) (minimal.le (subset_span ha))⟩ le
  -- All values of `χ` are algebraic over the image `S` of `B`.
  let S := B.toSubring.map χ
  have all (x) : IsAlgebraic S (χ x) :=
    χ.apply_mem_of_mem_adjoin (S := Subalgebra.algebraicClosure S D) (top.ge trivial)
      (fun b ↦ isAlgebraic_algebraMap (⟨_, _, B.algebraMap_mem b, rfl⟩ : S)) algebraic
  -- So each `y` is a root modulo `q` of a polynomial `P` over `B` that is not zero modulo `q`.
  -- Hence a larger prime meets `B` in more.
  have greatest : IsMax (primesOver.mk (q.under B) q) := fun ⟨p, _, above⟩ le y hy ↦ by
    by_contra notMem
    let π : B →+* S := χ.restrict B S fun _ ↦ mem_image_of_mem χ
    have kernel (b) : π b = 0 ↔ χ b = 0 := Subtype.ext_iff
    obtain ⟨P₀, ne, root⟩ := all y
    obtain ⟨P, rfl⟩ := P₀.map_surjective π fun ⟨_, b, hb, rfl⟩ ↦ ⟨⟨b, hb⟩, rfl⟩
    have ne_mod : P.map (Quotient.mk (q.under B)) ≠ 0 := by
      -- Some coefficient is not in the kernel `q` of `χ`.
      simpa [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff, Quotient.eq_zero_iff_mem, hq, kernel]
        using ne
    have root_mod : P.eval₂ (algebraMap B C) y ∈ q := by
      simpa [hq, P.hom_eval₂, Polynomial.aeval_def, P.eval₂_map] using! root
    exact (comap_lt_comap_of_root_mem_sdiff le ⟨hy, notMem⟩ ne_mod root_mod).ne above.1
  -- Apply the main theorem at the isolated point `q`.
  have : FiniteType R C := ⟨Subalgebra.fg_def.2 ⟨s, finite, top⟩⟩
  have : FiniteType B C := .of_restrictScalars_finiteType R B C
  have : QuasiFiniteAt B q := .of_isMin_of_isMax least greatest
  obtain ⟨r, notMem, integral, clears⟩ := zariskisMainProperty_iff.1 (.of_finiteType (R := B) q)
  obtain ⟨m, cleared⟩ := clears x
  exact ⟨r ^ m, q.primeCompl.pow_mem notMem m, integral.pow m, cleared⟩

/-- An element that is integral over the preimage of a subalgebra `E` has an image that is integral
over `E`. -/
theorem IsIntegral.map_of_comap {R C Ω : Type*} [CommRing R] [CommRing C] [CommRing Ω] [Algebra R C]
    [Algebra R Ω] {φ : C →ₐ[R] Ω} {E : Subalgebra R Ω} {x : C} (hx : IsIntegral (E.comap φ) x) :
    IsIntegral E (φ x) :=
  hx.map_of_comp_eq (φ.toRingHom.restrict (E.comap φ) E fun _ ↦ id) φ.toRingHom rfl
