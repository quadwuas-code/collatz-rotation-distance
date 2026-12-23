import Lib.Valuation.Place.Conjugate

/-!
# Lifting inertia and Frobenius elements

This file extends a congruence between two embeddings from a field `K` to an algebraic extension `Ω`
on which a compact group `G` acts with locally constant orbit maps and the invariants `K`, such as a
Galois extension. The embeddings `φ, ψ : Ω → L` take values in a field with a valuation ring `O`,
congruences are modulo its maximal ideal, and `x ↦ x ^ q` is additive on its residue field; `q = 1`
is the case of inertia.

If `φ x ≡ (ψ x) ^ q` for all `x ∈ K` with `ψ x ∈ O`, then the same holds on `Ω` after composing `φ`
with an element of `G` (`exists_valuation_smul_sub_pow_lt_one`). The reason is that two
homomorphisms from the integral closure of `K ∩ ψ⁻¹ O` to the residue field that agree on the base
are conjugate. This gives the inertia and Frobenius elements at the `p`-adic places of `ℂ`
(`Lib.Padic.Place`). Inertia elements extend to a Galois extension, so lying in the fixed field of
inertia (`inertiaField`) descends (`LiesOver.mem_inertiaField`).

Reference: Bourbaki, Commutative Algebra, 1972, V §2.2, Theorem 2; Gabber, Ramero, Almost Ring
Theory, 2003, 6.2.3.
-/

open IsLocalRing

namespace ValuationSubring

variable {K Ω L : Type*} [Field K] [Field Ω] [Field L] [Algebra K Ω] {q : ℕ}

variable (K) in
/-- Let `Ω / K` be algebraic. A congruence `φ b ≡ (ψ b) ^ q` modulo the maximal ideal of `O` that
holds for the elements integral over `K ∩ ψ⁻¹ O` holds for all `x` with `ψ x ∈ O`. -/
theorem valuation_sub_pow_lt_one_of_isIntegral [Algebra.IsAlgebraic K Ω] (O : ValuationSubring L)
    (φ ψ : Ω →+* L) (integers : ∀ b, IsIntegral ((O.comap ψ).comap (algebraMap K Ω)) b →
      O.valuation (φ b - ψ b ^ q) < 1) (x : Ω) (hx : ψ x ∈ O) :
    O.valuation (φ x - ψ x ^ q) < 1 := by
  -- Write `x = b x / b` with integral elements, where `b` is a unit. Divide the congruence for
  -- `b x` by that for `b`.
  obtain ⟨b, hb, unit, hbx⟩ := (coe_localAt_integralClosure (F := K) (U := O.comap ψ) rfl).ge hx
  replace unit : O.valuation (ψ b) = 1 := (O.valuation_comap_eq_one_iff ψ).1 unit
  exact O.valuation.map_sub_lt_one_of_map_mul_sub_mul_lt_one (O.valuation_le_one ⟨_, pow_mem hx q⟩)
    (by simp [unit]) (integers b hb) (by simpa [mul_pow, mul_comm] using integers _ hbx)

/-- **Lifting of Frobenius.** Let a compact group `G` act on an algebraic extension `Ω` of `K`, with
locally constant orbit maps and the field of invariants `K`, and let `φ` and `ψ` embed `Ω` in a
field with the valuation ring `O`. Write `≡` for congruence modulo the maximal ideal, and let the
`q`-th power be additive on the residue field. If `φ a ≡ (ψ a) ^ q` for all `a ∈ K` with `ψ a ∈ O`,
then there is `σ ∈ G` such that `φ (σ x) ≡ (ψ x) ^ q` for all `x ∈ Ω` with `ψ x ∈ O`. -/
theorem exists_valuation_smul_sub_pow_lt_one {G : Type*} [Group G] [MulSemiringAction G Ω]
    [SMulCommClass G K Ω] [Algebra.IsInvariant K Ω G] [Algebra.IsAlgebraic K Ω]
    [TopologicalSpace G] [CompactSpace G] (O : ValuationSubring L)
    (locallyConstant : ∀ b : Ω, IsLocallyConstant fun g : G ↦ g • b)
    (additive : ∀ a b : ResidueField O, (a + b) ^ q = a ^ q + b ^ q) (φ ψ : Ω →+* L)
    (congruent : ∀ a : K, ψ (algebraMap K Ω a) ∈ O →
      O.valuation (φ (algebraMap K Ω a) - ψ (algebraMap K Ω a) ^ q) < 1) :
    ∃ σ : G, ∀ x, ψ x ∈ O → O.valuation (φ (σ • x) - ψ x ^ q) < 1 := by
  -- The residue of `φ` and the `q`-th power of the residue of `ψ` agree on `A = ψ⁻¹ O ∩ K`. So they
  -- are conjugate on its integral closure.
  let A := (O.comap ψ).comap (algebraMap K Ω)
  let value (χ : Ω →+* L) (mem : ∀ a : A, χ (algebraMap K Ω a) ∈ O) : integralClosure A Ω →+* O :=
    (χ.comp (algebraMap _ Ω)).codRestrict O fun b ↦ O.map_mem_of_isIntegral χ mem b.2
  have φ_mem (a : A) : φ (algebraMap K Ω a) ∈ O := by
    simpa using O.add_mem _ _ (O.mem_of_valuation_le_one _ (congruent a a.2).le)
      (pow_mem (S := O) a.2 q)
  let f := (residue O).comp (value φ φ_mem)
  let frobenius : ResidueField O →+* ResidueField O := .mk' (powMonoidHom q) additive
  let g := frobenius.comp ((residue O).comp (value ψ fun a ↦ a.2))
  have eq_iff (b c) : g c = f b ↔ O.valuation (φ b - ψ c ^ q) < 1 :=
    eq_comm.trans (O.residue_eq_iff_valuation_sub_lt_one (b := value ψ (fun a ↦ a.2) c ^ q))
  obtain ⟨σ, conjugate⟩ : ∃ σ : G, ∀ b, g b = f (σ • b) := by
    refine RingHom.exists_eq_comp_smul_of_eqOn_invariants
      (integralClosure.isLocallyConstant_smul locallyConstant) fun b fixed ↦ ?_
    obtain ⟨a, rfl⟩ := Algebra.IsInvariant.isInvariant (A := A) b fixed
    exact (eq_iff ..).2 (congruent a a.2)
  -- So the congruence holds for `φ ∘ σ` on the integral elements, and this is enough.
  exact ⟨σ, O.valuation_sub_pow_lt_one_of_isIntegral K
    (φ.comp (MulSemiringAction.toRingHom G Ω σ)) ψ
    fun b hb ↦ (eq_iff ..).1 (conjugate ⟨b, hb⟩)⟩

/-- The inertia field of `O` over `K`: the fixed field of the inertia group of `O` in a group `G`
that acts on `Ω` over `K`, by default `Aut(Ω/K)`. If `Ω / K` is Galois with the group `G`, it is the
largest intermediate field in which `O` is unramified over `K` in the classical sense; this is not
proved here. -/
def inertiaField (O : ValuationSubring Ω) (K : Type*) [Field K] [Algebra K Ω]
    (G : Type _ := Gal(Ω/K)) [Group G] [MulSemiringAction G Ω] [SMulCommClass G K Ω] :
    IntermediateField K Ω :=
  FixedPoints.intermediateField (O.inertia G)

/-- Let `F ⊆ K ⊆ Ω` with `Ω/F` Galois, and let `O` lie over `U`. An element of `K` that lies in the
inertia field of `O` over `F` lies in that of `U`. -/
theorem LiesOver.mem_inertiaField {F : Type*} [Field F] [Algebra F K] [Algebra F Ω]
    [IsScalarTower F K Ω] [IsGalois F Ω] {O : ValuationSubring Ω} {U : ValuationSubring K}
    (above : O.LiesOver U) {a : K} (fixed : algebraMap K Ω a ∈ O.inertiaField F) :
    a ∈ U.inertiaField F := by
  -- Extend an inertia element `φ` to `θ` on `Ω`, and correct `θ` over `K` to an inertia element.
  subst above
  rintro ⟨φ, hφ⟩
  have : IsGalois K Ω := .tower_top_of_isGalois F K Ω
  let θ := φ.liftNormal Ω
  obtain ⟨σ, inertial⟩ : ∃ σ : Gal(Ω/K), ∀ x ∈ O, O.valuation (θ (σ x) - x) < 1 := by
    simpa using O.exists_valuation_smul_sub_pow_lt_one (K := K) (q := 1)
      (AlgEquiv.isLocallyConstant_smul K) (by simp) (θ : Ω →+* Ω) (.id Ω)
      fun x hx ↦ by simpa [θ, O.valuation_comap_lt_one_iff] using hφ x hx
  have eq : θ (σ (algebraMap K Ω a)) = algebraMap K Ω a :=
    fixed ⟨θ * σ.restrictScalars F, inertial⟩
  exact (algebraMap K Ω).injective (by simpa [θ] using eq)

end ValuationSubring
