import Lib.CommAlg.Complete.Lifting
import Lib.CommAlg.Etale.Coordinates
import Lib.Derivation.Generators
import Lib.Polynomial.Multivariate.Taylor

/-!
# The local structure of smooth algebras

This file finds coordinates on a local `R`-algebra `B ⊇ R` that is *essentially smooth*: formally
smooth and essentially of finite type.

The differentials of `B` are free, so each generating family of exact differentials contains a basis
`d uᵢ`. Then `B` is formally étale over the polynomial ring in the `uᵢ`, and a Taylor expansion
shows that they are algebraically independent
(`Algebra.FormallySmooth.exists_algebraicIndependent_span_eq_top`). This is used for the normality
of smooth algebras (`Lib.CommAlg.Smooth.Normal`) and for coordinates on varieties and curves. Over a
Noetherian ring, finitely many elements lie in a smooth subalgebra
(`Algebra.exists_smooth_subalgebra`).

Reference: Grothendieck, EGA IV, 1967, 17.11.4 and 17.15.3.
-/

open IsLocalRing

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

open MvPolynomial in
/-- If `B ⊇ R` is formally smooth over the polynomial ring in finitely many elements `y i`, then
these are algebraically independent. -/
theorem RingHom.FormallySmooth.algebraicIndependent [FaithfulSMul R B] {σ : Type*} [Fintype σ]
    {y : σ → B} (smooth : (aeval (R := R) y).toRingHom.FormallySmooth) :
    AlgebraicIndependent R y := by
  -- Their Taylor expansions `y i + X i` are algebraically independent, even over `B`.
  obtain ⟨τ, expansion, -⟩ := smooth.exists_taylor_expansion (.id R B)
  refine .of_comp τ ?_
  rw [Function.comp_def, funext expansion]
  exact (MvPowerSeries.algebraicIndependent_C_add_X y).restrictScalars
    (FaithfulSMul.algebraMap_injective R B)

variable [IsLocalRing B] [Algebra.EssFiniteType R B] [Algebra.FormallySmooth R B]

open KaehlerDifferential in
/-- **Smooth local rings have coordinates.** Let `B ⊇ R` be local and essentially smooth over `R`.
Every family whose differentials generate `Ω[B⁄R]` has a finite algebraically independent subfamily
with the same property. -/
theorem Algebra.FormallySmooth.exists_algebraicIndependent_span_eq_top.{u} [FaithfulSMul R B]
    {κ : Type u} {y : κ → B} (span : Submodule.span B (.range fun l ↦ D R B (y l)) = ⊤) :
    ∃ (τ : Type u) (_ : Fintype τ) (I : τ → κ), AlgebraicIndependent R (y ∘ I) ∧
      Submodule.span B (.range fun i ↦ D R B (y (I i))) = ⊤ := by
  -- As the differentials are projective, some `d y (I l)` form a basis.
  obtain ⟨τ, I, b, hb : ∀ l, b l = D R B (y (I l))⟩ := Module.exists_basis_of_span_of_flat _ span
  have := Module.Finite.finite_basis b
  cases nonempty_fintype τ
  exact ⟨τ, ‹_›, I, (formallyEtale_aeval_of_basis b hb).formallySmooth.algebraicIndependent,
    funext hb ▸ b.span_eq⟩

variable (R B) in
/-- Finitely many elements of a local ring that is essentially smooth over a Noetherian ring lie in
a smooth subalgebra. -/
theorem Algebra.exists_smooth_subalgebra [IsNoetherianRing R] {S : Set B} (finite : S.Finite) :
    ∃ A : Subalgebra R B, Smooth R A ∧ S ⊆ A := by
  -- `B` is the local ring at `Q` of some `A` of finite type, so `A[1 / f]` is smooth for some
  -- `f ∉ Q`. Take its image in `B`.
  obtain ⟨A, Q, _, _, ⟨e⟩, embeds⟩ := EssFiniteType.exists_equiv_localization_atPrime R finite
  have : FinitePresentation R A := FinitePresentation.of_finiteType.1 ‹_›
  have : IsSmoothAt R Q := .of_equiv e
  obtain ⟨f, hf, smooth⟩ := IsSmoothAt.exists_notMem_smooth R Q
  obtain ⟨φ, injective, subset⟩ := embeds f hf
  exact ⟨φ.range, .of_equiv (.ofInjective φ injective), subset⟩
