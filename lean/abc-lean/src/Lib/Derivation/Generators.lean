import Lib.CommAlg.Etale.Trdeg
import Lib.CommAlg.Etale.UnramifiedNormal
import Lib.Field.Transcendence.Derivation

/-!
# Functions whose differentials generate

This file studies a family `u` in a commutative `R`-algebra `S` whose differentials `d uᵢ` generate
the module `Ω[S⁄R]` of Kähler differentials, as those of local coordinates do. By Nakayama's lemma
this is the case if `S` is essentially of finite type and no nonzero tangent vector at a closed
point vanishes on all the `uᵢ` (`span_range_D_eq_top_of_forall_isMaximal`).

Since derivations are linear maps on `Ω[S⁄R]`, a derivation is then determined by its values on `u`
(`Derivation.eq_zero_of_span_eq_top` in `Lib.Derivation.Unramified`; for finite `u` there is a chain
rule, `exists_chain_rule`), so `S` is unramified over `R[u]`. The main result is that a domain `S`
essentially of finite type is normal and formally étale over `R[u]`, if `u` is finite and
algebraically independent and `R` is normal (`formallyEtale_and_isIntegrallyClosed`). It provides
étale coordinates in `Lib.CommAlg.Etale.Away` and the smoothness of curves in
`Lib.Curve.SmoothAffine`.
-/

namespace KaehlerDifferential

open Algebra Set

variable {R S F ι : Type*} [CommRing R] [CommRing S] [Algebra R S] {u : ι → S}
  [Field F] [Algebra R F] [Algebra S F] [IsScalarTower R S F]

/-! ### Generators and derivations -/

/-- **Nakayama's lemma** for differentials. Let `S` be essentially of finite type. If at each closed
point `𝔪` zero is the only tangent vector (derivation `S → S ⧸ 𝔪`) that vanishes on all the `uᵢ`,
then the `d uᵢ` generate `Ω[S⁄R]`. -/
theorem span_range_D_eq_top_of_forall_isMaximal [EssFiniteType R S]
    (eq_zero : ∀ (𝔪 : Ideal S) [𝔪.IsMaximal] (δ : Derivation R S (S ⧸ 𝔪)),
      (∀ i, δ (u i) = 0) → δ = 0) :
    Submodule.span S (range fun i ↦ D R S (u i)) = ⊤ := by
  -- Otherwise the `d uᵢ` lie in a maximal submodule `N`. The quotient by it is some `S ⧸ 𝔪`.
  refine (eq_top_or_exists_le_coatom _).resolve_right fun ⟨N, maximal, le⟩ ↦ ?_
  obtain ⟨𝔪, _, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 maximal)
  -- So the differential modulo `N` is a tangent vector at `𝔪`. It kills the `uᵢ`, but is not zero.
  let δ := (e.toLinearMap ∘ₗ N.mkQ).compDer (D R S)
  have kills_iff (a) : δ a = 0 ↔ D R S a ∈ N := by simp [δ]
  have zero : δ = 0 := eq_zero 𝔪 δ fun i ↦ (kills_iff _).2 (le (Submodule.subset_span ⟨i, rfl⟩))
  exact maximal.ne_top (eq_top_of_forall_D_mem fun a ↦ (kills_iff a).1 congr($zero a))

/-- Let `S` be essentially of finite type and local, with closed point given by the map `S → F` to a
field. If zero is the only tangent vector there that vanishes on all the `uᵢ`, then the `d uᵢ`
generate `Ω[S⁄R]`. -/
theorem span_range_D_eq_top_of_separates_tangents [EssFiniteType R S] [IsLocalHom (algebraMap S F)]
    (eq_zero : ∀ δ : Derivation R S F, (∀ i, δ (u i) = 0) → δ = 0) :
    Submodule.span S (range fun i ↦ D R S (u i)) = ⊤ := by
  refine span_range_D_eq_top_of_forall_isMaximal fun 𝔪 _ δ kills ↦ ?_
  -- The field `S ⧸ 𝔪` embeds in `F`, since an element that is not zero in `F` is a unit.
  let := Ideal.Quotient.field 𝔪
  let j : S ⧸ 𝔪 →ₐ[S] F := Ideal.Quotient.liftₐ 𝔪 (ofId S F) fun s mem ↦
    by_contra fun ne ↦ 𝔪.notMem_of_isUnit (.of_map (algebraMap S F) s (Ne.isUnit ne)) mem
  have zero : j.toLinearMap.compDer δ = 0 := eq_zero _ fun i ↦ by simp [kills]
  exact Derivation.ext fun a ↦ by simpa using congr($zero a)

open MvPolynomial in
/-- **The chain rule** along a ring map `φ`, for a polynomial over a ring that is unramified over
`ℤ`. -/
theorem _root_.Derivation.map_map_aeval {k L M : Type*} [CommRing k] [CommRing L] [Algebra k L]
    [AddCommGroup M] [Module L M] [Module k M]
    [FormallyUnramified ℤ R] [Fintype ι] (δ : Derivation k L M) (φ : S →+* L) (u : ι → S)
    (P : MvPolynomial ι R) : δ (φ (aeval u P)) = ∑ i, φ (aeval u (pderiv i P)) • δ (φ (u i)) := by
  -- The map `P ↦ δ (φ (P u))` is a derivation along `P ↦ φ (P u)` that kills the coefficients.
  have constants : ∀ c, δ (φ (algebraMap R S c)) = 0 :=
    δ.apply_ringHom_eq_zero (φ.comp (algebraMap R S))
  apply eq_sum_pderiv_smul (φ.comp (aeval u).toRingHom) (δ := fun P ↦ δ (φ (aeval u P))) <;>
    simp [constants, -map_aeval]

/-! ### Where the differentials generate -/

variable (span : Submodule.span S (range fun i ↦ D R S (u i)) = ⊤)
include span

/-- **The chain rule.** If the `d uᵢ` generate `Ω[S⁄R]`, each `x` has partial derivatives `b i`: for
every homomorphism `π : S → B` and every derivation `δ` of `B` that vanishes on the image of `R`,
`δ (π x) = ∑ i, π (b i) * δ (π (u i))`. -/
theorem exists_chain_rule [Fintype ι] (x : S) :
    ∃ b : ι → S, ∀ {k B : Type} [CommRing k] [CommRing B] [Algebra k B] (π : S →+* B)
      (δ : Derivation k B B), (∀ c, δ (π (algebraMap R S c)) = 0) →
        δ (π x) = ∑ i, π (b i) * δ (π (u i)) := by
  obtain ⟨b, relation⟩ : ∃ b : ι → S, ∑ i, b i • D R S (u i) = D R S x :=
    (Submodule.mem_span_range_iff_exists_fun S).1 (span.ge trivial)
  -- Each derivation along `π` factors through the differential.
  refine ⟨b, ?_⟩
  intro k B _ _ _ π δ const
  algebraize [π, π.comp (algebraMap R S)]
  let δ' : Derivation R S B := ((δ.restrictScalars ℤ).compAlgebraMap S).extendScalars R const
  simpa using! congr(δ'.liftKaehlerDifferential $relation).symm

/-- If the `d uᵢ` generate `Ω[S⁄R]`, then `S` is formally unramified over every `R`-algebra `P`
whose image in `S` contains the `uᵢ`. -/
theorem formallyUnramified_of_span_eq_top (P : Type*) [CommRing P] [Algebra R P] [Algebra P S]
    [IsScalarTower R P S]
    (mem : ∀ i, u i ∈ range (algebraMap P S)) : FormallyUnramified P S :=
  have kills : (D P S).restrictScalars R = 0 := Derivation.eq_zero_of_span_eq_top span
    fun i ↦ (mem i).elim fun a eq ↦ eq ▸ (D P S).map_algebraMap a
  .of_derivation_eq_zero (congr($kills ·))

variable [IsDomain S] [EssFiniteType R S]

/-- If the `d uᵢ` generate the differentials of a domain `S` essentially of finite type, then `S` is
algebraic over `R[u]`. -/
theorem isAlgebraic_of_span_eq_top : Algebra.IsAlgebraic (adjoin R (range u)) S :=
  let P := adjoin R (range u)
  have : EssFiniteType P S := .of_comp R P S
  have : FormallyUnramified P S :=
    formallyUnramified_of_span_eq_top span P fun i ↦ ⟨⟨u i, subset_adjoin ⟨i, rfl⟩⟩, rfl⟩
  isAlgebraic_of_formallyUnramified P S

/-- **Étale coordinates.** Let `S` be a domain essentially of finite type over a normal domain `R`,
and let `u` be a finite algebraically independent family whose differentials generate `Ω[S⁄R]`. Then
`S` is formally étale over the polynomial ring `R[u]`, and normal. -/
theorem formallyEtale_and_isIntegrallyClosed [IsDomain R] [IsIntegrallyClosed R] [Finite ι]
    (independent : AlgebraicIndependent R u) :
    (MvPolynomial.aeval u : MvPolynomial ι R →ₐ[R] S).toRingHom.FormallyEtale ∧
      IsIntegrallyClosed S := by
  let P := MvPolynomial ι R
  algebraize [(MvPolynomial.aeval (R := R) u).toRingHom]
  have : FaithfulSMul P S := (faithfulSMul_iff_algebraMap_injective _ _).2 independent
  have : EssFiniteType P S := .of_comp R _ _
  have : FormallyUnramified P S :=
    formallyUnramified_of_span_eq_top span P fun i ↦ ⟨.X i, MvPolynomial.aeval_X u i⟩
  exact FormallyUnramified.formallyEtale_and_isIntegrallyClosed P S

end KaehlerDifferential


