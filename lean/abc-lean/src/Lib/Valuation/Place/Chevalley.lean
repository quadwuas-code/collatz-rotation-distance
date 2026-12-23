import Lib.CommAlg.Affine.Nullstellensatz
import Lib.CommAlg.Localization.Specialization
import Lib.Field.Embedding
import Lib.Valuation.Place.Composite
import Lib.Valuation.IntegralClosure.Basic

/-!
# Chevalley's extension theorem

This file extends homomorphisms on a subring of a field `K` to places. A *place* `π` of `K` over a
ring `R` (`PlaceOver R K E`) is a valuation ring `π.ring` of `K` with a local `R`-homomorphism to a
field `E`; it is *finite* on that ring, and its value at `a` is `π.toSpecialization a`. Throughout,
`A` is a commutative ring mapped to `K`, and `E` is algebraically closed.

Chevalley's theorem (`RingHom.exists_valuationSubring_comp_eq`, `AlgHom.exists_placeOver`): every
homomorphism from the image of `A` in `K` to `E` extends to a place with values in `E`. For the
proof, localise at the kernel and take a minimal valuation ring above the local ring: its residue
field is integral over that ring, so the homomorphism extends to it. Composing with such a place
pulls valuation rings back along a homomorphism on a subring
(`Subring.exists_valuationSubring_mem_iff`). `Lib.Valuation.Place.SpecializationExtension` builds on
this file.

Reference: Atiyah, Macdonald, *Introduction to Commutative Algebra*, 1969, Thm 5.21; Zariski,
Samuel, *Commutative Algebra II*, 1960, ch. VI; Bourbaki, *Commutative Algebra*, 1972.
-/

open IsLocalRing FunctionField

variable {A K E : Type*} [CommRing A] [Field K] [Field E] [IsAlgClosed E]

/-- Among the valuation rings that contain a subring there is a minimal one. -/
theorem Subring.exists_minimal_valuationSubring (S : Subring K) :
    ∃ O : ValuationSubring K, Minimal (S ≤ ·.toSubring) O := by
  refine zorn_le₀ (α := (ValuationSubring K)ᵒᵈ) {V : ValuationSubring K | S ≤ V.toSubring}
    fun (c : Set (ValuationSubring K)) subset chain ↦ ?_
  -- The intersection of a chain of valuation rings is a valuation ring.
  have mem_or_inv_mem (x : K) : (∀ V ∈ c, x ∈ V) ∨ ∀ V ∈ c, x⁻¹ ∈ V := by
    by_contra! ⟨⟨V, hV, notMem⟩, W, hW, inv_notMem⟩
    obtain le | le : W ≤ V ∨ V ≤ W := chain.total hV hW
    · exact (W.mem_or_inv_mem x).elim (notMem <| le ·) inv_notMem
    · exact (V.mem_or_inv_mem x).elim notMem (inv_notMem <| le ·)
  exact ⟨⟨⨅ V ∈ c, V.toSubring, by simpa using mem_or_inv_mem⟩, show S ≤ _ from le_iInf₂ subset,
    fun V ↦ biInf_le ValuationSubring.toSubring⟩

/-- A homomorphism `φ : A → K` factors through a valuation ring `O` whose residue field is integral
over `A`. -/
theorem RingHom.exists_valuationSubring_isIntegral_residue (φ : A →+* K) :
    ∃ (O : ValuationSubring K) (ψ : A →+* O),
      O.subtype.comp ψ = φ ∧ ((residue O).comp ψ).IsIntegral := by
  -- Take `O` minimal: its composite with a valuation ring of the residue field is not smaller.
  obtain ⟨O, minimal⟩ := φ.range.exists_minimal_valuationSubring
  let ψ : A →+* O := φ.codRestrict O fun a ↦ minimal.prop ⟨a, rfl⟩
  let := ((residue O).comp ψ).toAlgebra
  refine ⟨O, ψ, rfl, residue_surjective.forall.2 fun x ↦
    isIntegral_iff_forall_mem_valuationSubring.2 fun U hU ↦ ?_⟩
  have le : O ≤ O.place.composite U := minimal.le_of_le
    (Set.range_subset_iff.2 fun a ↦ (O.place.coe_mem_composite U (ψ a)).2 (hU a))
    (O.place.composite_le U)
  exact (O.place.coe_mem_composite U x).1 (le x.2)

/-- **Chevalley's extension theorem.** Let `j : A → K` and `f : A → E` be homomorphisms with
`ker j ⊆ ker f`, where `E` is algebraically closed. Then `f` extends to a local homomorphism `π` on
a valuation ring `V` of `K`: both `j` and `f` factor through one map `ψ : A → V`. -/
theorem RingHom.exists_valuationSubring_comp_eq (j : A →+* K) (f : A →+* E)
    (h : ∀ a, j a = 0 → f a = 0) :
    ∃ (V : ValuationSubring K) (ψ : A →+* V) (π : V →+* E),
      IsLocalHom π ∧ V.subtype.comp ψ = j ∧ π.comp ψ = f := by
  -- Localise at the kernel `p` of `f`, and extend `f` to a residue field that is integral.
  let p := RingHom.ker f
  have := RingHom.ker_isPrime f
  let S := Localization.AtPrime p
  let jₛ : S →+* K := IsLocalization.lift (M := p.primeCompl) (g := j)
    fun a ↦ Ne.isUnit fun zero ↦ a.2 (h a zero)
  let fₛ : S →+* E := IsLocalization.lift (M := p.primeCompl) (g := f) fun a ↦ Ne.isUnit a.2
  obtain ⟨V, ψ, restricts, integral⟩ := jₛ.exists_valuationSubring_isIntegral_residue
  algebraize [(residue V).comp ψ]
  have ker_le : RingHom.ker (algebraMap S (ResidueField V)) ≤ RingHom.ker fₛ := calc
    _ ≤ maximalIdeal S := le_maximalIdeal (RingHom.ker_ne_top _)
    _ = p.map (algebraMap A S) := Localization.AtPrime.map_eq_maximalIdeal.symm
    _ ≤ RingHom.ker fₛ := Ideal.map_le_iff_le_comap.2 fun a ha ↦ by simpa [fₛ]
  obtain ⟨z, value : (z.comp (residue V)).comp ψ = fₛ⟩ :=
    IsAlgClosed.exists_ringHom_extend_of_isIntegral fₛ ker_le
  -- The map `π` is the residue map of `V`, followed by the extension `z`.
  exact ⟨V, ψ.comp (algebraMap A S), z.comp (residue V), inferInstance,
    by simp [← comp_assoc, restricts, value, jₛ, fₛ]⟩

/-- **Chevalley's extension theorem for places.** If `j : A → K` and `f : A → E` are homomorphisms
of `R`-algebras with `ker j ⊆ ker f`, and `E` is algebraically closed, then some place of `K` over
`R` is finite at every `j a` and has the value `f a` there. -/
theorem AlgHom.exists_placeOver {R : Type*} [CommRing R] [Algebra R A] [Algebra R K] [Algebra R E]
    (j : A →ₐ[R] K) (f : A →ₐ[R] E) (h : ∀ a, j a = 0 → f a = 0) :
    ∃ π : PlaceOver R K E, ∀ a, j a ∈ π.ring ∧ π.toSpecialization (j a) = f a := by
  obtain ⟨V, ψ, hom, _, restricts, value⟩ :=
    j.toRingHom.exists_valuationSubring_comp_eq f.toRingHom h
  have coe (a : A) : ψ a = j a := congr($restricts a)
  let π : PlaceOver R K E :=
    { ring := V
      hom
      algebraMap_mem c := by simp [← j.commutes, ← coe]
      hom_algebraMap c := by simpa [← j.commutes, ← coe] using congr($value (algebraMap R A c)) }
  refine ⟨π, fun a ↦ ?_⟩
  rw [← coe, π.toSpecialization_coe (ψ a)]
  exact ⟨(ψ a).2, congr($value a)⟩

/-- Let `f` be a ring homomorphism from a subring `A` of `K` to `F`, and let `V` be a valuation ring
of `F`. There is a valuation ring `O` of `K` that meets `A` in the elements with values in `V`. -/
theorem Subring.exists_valuationSubring_mem_iff {F : Type*} [Field F] (A : Subring K) (f : A →+* F)
    (V : ValuationSubring F) : ∃ O : ValuationSubring K, ∀ a : A, ↑a ∈ O ↔ f a ∈ V := by
  -- Compose a place that extends `f` with an extension `W` of `V` to its field of values.
  let Ω := AlgebraicClosure F
  obtain ⟨W, rfl⟩ := V.exists_liesOver (L := Ω)
  obtain ⟨π, hπ : ∀ a : A, a.1 ∈ π.ring ∧ π.toSpecialization a = algebraMap F Ω (f a)⟩ :=
    A.subtype.toIntAlgHom.exists_placeOver ((algebraMap F Ω).comp f).toIntAlgHom
      (by simp +contextual)
  exact ⟨π.composite W, fun a ↦ by simp [PlaceOver.mem_composite, hπ a]⟩
