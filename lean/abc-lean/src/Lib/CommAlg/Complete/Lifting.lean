import Lib.PowerSeries.Adic

/-!
# Lifting homomorphisms to complete rings

This file gives the uniqueness and existence parts of Hensel's lemma for homomorphisms. Let
`f : R → A` be a ring homomorphism. If `f` is formally unramified and `S` is `I`-adically separated,
then `g : A → S` is determined by its reduction modulo `I` and by `g ∘ f`
(`RingHom.FormallyUnramified.ext_of_isHausdorff`). Let `π : S → B` be another one. If `f` is
formally smooth, `π` is surjective and `S` is complete for its kernel, then each `R`-algebra
homomorphism `A → B` lifts to `S` (`RingHom.FormallySmooth.exists_lift_of_isAdicComplete`). Both
restate Mathlib's theorems on algebras for ring homomorphisms. Lifting to a power series ring gives
Taylor expansions at a point (`RingHom.FormallySmooth.exists_taylor_expansion`). These results are
used for étale coordinates, for lifting maps to `p`-adic rings and for local expansions on smooth
varieties.
-/

namespace RingHom

variable {R A S B : Type*} [CommRing R] [CommRing A] [CommRing S] [CommRing B] {f : R →+* A}

theorem FormallyEtale.formallyUnramified (hf : f.FormallyEtale) : f.FormallyUnramified := by
  algebraize [f]
  exact inferInstanceAs (Algebra.FormallyUnramified R A)

theorem FormallyEtale.formallySmooth (hf : f.FormallyEtale) : f.FormallySmooth := by
  algebraize [f]
  exact inferInstanceAs (Algebra.FormallySmooth R A)

/-- Let `f : R → A` be formally unramified, and let `S` be `I`-adically separated. Two homomorphisms
`A → S` are equal if they agree on the image of `f` and modulo `I`. -/
theorem FormallyUnramified.ext_of_isHausdorff (hf : f.FormallyUnramified) {I : Ideal S}
    [separated : IsHausdorff I S] {g g' : A →+* S} (base : g.comp f = g'.comp f)
    (reduction : ∀ a, g a - g' a ∈ I) : g = g' := by
  algebraize [f, g.comp f]
  have eq : (⟨g, fun _ ↦ rfl⟩ : A →ₐ[R] S) = ⟨g', fun r ↦ congr($base.symm r)⟩ :=
    Algebra.FormallyUnramified.ext_of_iInf I (by simpa using separated.iInf_pow_smul)
      fun a ↦ Ideal.Quotient.eq.2 (reduction a)
  exact congrArg AlgHom.toRingHom eq

/-- Let `f : R → A` be formally smooth, and let `π : S → B` be surjective with `S` complete for its
kernel. If `x : A → B` and `α : R → S` satisfy `x ∘ f = π ∘ α`, then there is `g : A → S` with
`g ∘ f = α` and `π ∘ g = x`. -/
theorem FormallySmooth.exists_lift_of_isAdicComplete (hf : f.FormallySmooth) {π : S →+* B}
    (surjective : Function.Surjective π) [IsAdicComplete (ker π) S] (α : R →+* S) (x : A →+* B)
    (commutes : x.comp f = π.comp α) : ∃ g : A →+* S, g.comp f = α ∧ π.comp g = x := by
  algebraize [f, α]
  let e := quotientKerEquivOfSurjective surjective
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := R)
    (I := ker π) ⟨e.symm.toRingHom.comp x, fun r ↦ e.symm_apply_eq.2 congr($commutes r)⟩
  exact ⟨g, g.comp_algebraMap, ext fun a ↦ e.eq_symm_apply.1 congr($hg a)⟩

open MvPowerSeries in
/-- **Taylor expansion at a point.** Let `A` be formally smooth over the polynomial ring in finitely
many elements `y i`. Every `R`-algebra homomorphism `χ : A → B` is the constant term of an
`R`-algebra homomorphism `τ : A → B⟦X⟧` with `τ (y i) = χ (y i) + X i`. -/
theorem FormallySmooth.exists_taylor_expansion {σ : Type*} [Fintype σ] [Algebra R A] [Algebra R B]
    {y : σ → A} (smooth : (MvPolynomial.aeval (R := R) y).toRingHom.FormallySmooth)
    (χ : A →ₐ[R] B) :
    ∃ τ : A →ₐ[R] MvPowerSeries σ B, (∀ i, τ (y i) = C (χ (y i)) + X i) ∧
      ∀ a, constantCoeff (τ a) = χ a := by
  -- Lift `χ` along the constant term, over the map `α` that sends the variables to `χ (y i) + X i`.
  let α : MvPolynomial σ R →ₐ[R] MvPowerSeries σ B := MvPolynomial.aeval fun i ↦ C (χ (y i)) + X i
  obtain ⟨τ, lifts : τ.comp (MvPolynomial.aeval y).toRingHom = α.toRingHom, reduces⟩ :=
    smooth.exists_lift_of_isAdicComplete (π := constantCoeff) (⟨C ·, rfl⟩) α.toRingHom χ.toRingHom
      (by ext <;> simp [α, MvPowerSeries.algebraMap_apply])
  -- On constants `lifts` says that `τ` is `R`-linear, and on variables it gives `τ (y i)`.
  refine ⟨⟨τ, fun c ↦ ?_⟩, fun i ↦ ?_, RingHom.congr_fun reduces⟩
  · simpa using RingHom.congr_fun lifts (.C c)
  · simpa [α] using RingHom.congr_fun lifts (.X i)

end RingHom
