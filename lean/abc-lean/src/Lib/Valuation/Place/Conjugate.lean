import Lib.CommAlg.IntegralExtension.Conjugate
import Lib.Field.Automorphism.Complex
import Lib.Valuation.Extension.Basic
import Lib.Valuation.Extension.Finite
import Lib.Valuation.Inertia.Basic
import Lib.Valuation.IntegralClosure.Basic

/-!
# Valuation rings and conjugates

This file compares the extensions of a valuation ring to an algebraic extension. Let a compact group
act on a field `K` with locally constant orbit maps and the field of invariants `E`, as a Galois
group does. Two valuation rings of `K` over one valuation ring of `E` are conjugate
(`ValuationSubring.exists_comap_toRingHom_eq`), because their centres are conjugate primes of the
integral closure (`Ideal.exists_forall_smul_mem`) and the centre determines the ring. As a
consequence, let `L` be algebraic over a field `E` of characteristic zero, and let `O` be a
valuation ring of an algebraically closed extension `Ω` of `E`. Every valuation ring of `L` that
agrees with `O` on `E` is the preimage of `O` under an embedding of `L` in `Ω`
(`ValuationSubring.exists_algHom_comap_eq`). This is used for the places of number fields and for
Gauss valuations (`Lib.Valuation.Gauss.ValuationRing`). The conjugacy of primes is also used for
inertia fields (`Lib.Valuation.Inertia.Field`).

Reference: Bourbaki, Commutative Algebra, 1972, VI §8.6.
-/

/-- **Conjugacy of primes.** Let a compact group act on `B` with locally constant orbit maps. If the
invariants in the ideal `𝔞` lie in the prime `𝔭`, then a conjugate of `𝔞` lies in `𝔭`. -/
theorem Ideal.exists_forall_smul_mem {G B : Type*} [Group G] [CommRing B] [MulSemiringAction G B]
    [TopologicalSpace G] [CompactSpace G]
    (locallyConstant : ∀ b : B, IsLocallyConstant fun g : G ↦ g • b) {𝔞 𝔭 : Ideal B} [𝔭.IsPrime]
    (le : ∀ a ∈ 𝔞, (∀ g : G, g • a = a) → a ∈ 𝔭) : ∃ g : G, ∀ b ∈ 𝔞, g • b ∈ 𝔭 := by
  -- Let `f` be a geometric point with the kernel `𝔭`. As `B` is integral over the invariants `A`,
  -- some point `f'` of `B / 𝔞` agrees with `f` on `A`. It is a conjugate of `f`.
  let A := FixedPoints.subalgebra ℤ B G
  have : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral_of_finite_orbit G
    fun b ↦ (locallyConstant b).range_finite
  let f := algebraMap B (AlgebraicClosure 𝔭.ResidueField)
  have zero_iff {b} : f b = 0 ↔ b ∈ 𝔭 :=
    (map_eq_zero (algebraMap 𝔭.ResidueField _)).trans Ideal.algebraMap_residueField_eq_zero
  obtain ⟨f', agree⟩ := IsAlgClosed.exists_ringHom_extend_of_isIntegral (B := B ⧸ 𝔞)
    (f.comp (algebraMap A B)) fun a ha ↦ zero_iff.2 (le a (Ideal.Quotient.eq_zero_iff_mem.1 ha) a.2)
  obtain ⟨g, conjugate : ∀ b, f' (Ideal.Quotient.mk 𝔞 b) = f (g • b)⟩ :=
    RingHom.exists_eq_comp_smul_of_eqOn_invariants (f := f) (f' := f'.comp (Ideal.Quotient.mk 𝔞))
      locallyConstant fun a fixed ↦ congr($agree ⟨a, fixed⟩)
  refine ⟨g, fun b hb ↦ zero_iff.1 ?_⟩
  rw [← conjugate, Ideal.Quotient.eq_zero_iff_mem.2 hb, map_zero]

namespace ValuationSubring

variable {E L Ω : Type*} [Field E] [Field L] [Field Ω] [Algebra E L] [Algebra E Ω] [IsAlgClosed Ω]
  {O : ValuationSubring Ω} {O' : ValuationSubring L}

section

open FunctionField MulSemiringAction

variable {K G : Type*} [Field K] [Algebra E K] [Group G] [MulSemiringAction G K]
  [SMulCommClass G E K] [Algebra.IsInvariant E K G] {A : ValuationSubring E}

/-- The invariants in the integral closure of `A` are the members of `A`. -/
instance : Algebra.IsInvariant A (integralClosure A K) G := .integralClosure E

/-- **Conjugacy of the extensions of a valuation ring.** Let a compact group act on `K` with locally
constant orbit maps and the field of invariants `E`. Two valuation rings of `K` over the same
valuation ring `A` of `E` are conjugate. -/
theorem exists_comap_toRingHom_eq [TopologicalSpace G] [CompactSpace G]
    (locallyConstant : ∀ b : K, IsLocallyConstant fun g : G ↦ g • b) {V V' : ValuationSubring K}
    (hV : V.LiesOver A) (hV' : V'.LiesOver A) : ∃ g : G, V.comap (toRingHom G K g) = V' := by
  -- The centres of `V'` and `V` on the integral closure lie over the maximal ideal of `A`. So a
  -- conjugate of the first lies in the second.
  obtain ⟨g, conjugate⟩ : ∃ g : G, ∀ c ∈ hV'.centre, g • c ∈ hV.centre := by
    refine Ideal.exists_forall_smul_mem
      (integralClosure.isLocallyConstant_smul locallyConstant) fun c mem fixed ↦ ?_
    obtain ⟨a, rfl⟩ := Algebra.IsInvariant.isInvariant (A := A) c fixed
    exact ((under_centre hV').trans (under_centre hV).symm).le mem
  -- So the centre of `V'` lies in that of `g⁻¹ V`, and the two rings are equal, as `K` is
  -- algebraic over `E`: the orbits are finite.
  have : Algebra.IsIntegral E K := Algebra.IsInvariant.isIntegral_of_finite_orbit G
    fun b ↦ (locallyConstant b).range_finite
  have hg : (V.comap (toRingHom G K g)).LiesOver A := SetLike.ext (by simp [← hV])
  refine ⟨g, (eq_of_centre_le hV' hg fun c hc ↦ ?_).symm⟩
  rw [mem_centre, valuation_comap_lt_one_iff]
  exact (mem_centre _).1 (conjugate c hc)

end

/-- Let `L` be algebraic over a field `E` of characteristic zero. A valuation ring `O'` of `L` that
agrees with `O` on `E` is the preimage of `O` under some embedding of `L` in the algebraically
closed field `Ω`. -/
theorem exists_algHom_comap_eq [CharZero E] [Algebra.IsAlgebraic E L]
    (agree : ∀ a : E, algebraMap E L a ∈ O' ↔ algebraMap E Ω a ∈ O) :
    ∃ φ : L →ₐ[E] Ω, O.comap (φ : L →+* Ω) = O' := by
  -- Extend `O'` to an algebraic closure `N`, and correct any embedding `ι` by an automorphism.
  let N := AlgebraicClosure L
  let ι : N →ₐ[E] Ω := IsAlgClosed.lift
  obtain ⟨U', rfl⟩ := O'.exists_liesOver (L := N)
  -- The rings `ι⁻¹ O` and `U'` agree on `E`, so they are conjugate.
  obtain ⟨σ : Gal(N/E), conj : O.comap (ι.comp σ.toAlgHom : N →+* Ω) = U'⟩ :=
    exists_comap_toRingHom_eq (E := E) (V := O.comap (ι : N →+* Ω))
      (AlgEquiv.isLocallyConstant_smul E) rfl (SetLike.ext (by simpa using! agree))
  exact ⟨(ι.comp σ).comp (IsScalarTower.toAlgHom E L N), conj ▸ rfl⟩

end ValuationSubring

