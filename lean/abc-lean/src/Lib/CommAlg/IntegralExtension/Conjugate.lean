import Mathlib

/-!
# Homomorphisms that agree on invariants are conjugate

This file proves the general fact behind the conjugacy of primes in Galois extensions. Let a compact
group `G` act on a commutative ring `B` with open stabilisers. If two homomorphisms `f` and `f'`
from `B` to a domain agree on the invariants, then `f' = f ∘ g` for some `g ∈ G`
(`RingHom.exists_eq_comp_smul_of_eqOn_invariants`). Indeed the polynomial whose roots are an orbit
has invariant coefficients, so `f` and `f'` take the same values on the orbit; this gives `g` on
each finite set, and compactness gives one `g` for all of `B`. The main case is the Galois group of
an algebraic extension of fields (`AlgEquiv.isLocallyConstant_smul`). The results are used to
conjugate points and primes, and to construct inertia and Frobenius elements.

Reference: Stacks Project, tag 0BRI (Lemma 15.110.8), for finite groups and primes; Bourbaki,
Commutative Algebra, 1972, ch. V §2, for homomorphisms.
-/

open Polynomial

/-! ### Group actions -/

section

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y] {x : X} {y : Y}

/-- If the stabiliser of a point is open then its orbit map is locally constant, as it factors
through the discrete space of cosets. -/
theorem MulAction.isLocallyConstant_smul [TopologicalSpace G] [ContinuousMul G]
    (isOpen : IsOpen (stabilizer G x : Set G)) : IsLocallyConstant fun g : G ↦ g • x :=
  have := QuotientGroup.discreteTopology isOpen
  (IsLocallyConstant.of_discrete (ofQuotientStabilizer G x)).comp_continuous
    QuotientGroup.continuous_mk

/-- A point has a finite orbit if and only if its stabiliser has finite index. -/
theorem MulAction.finite_orbit_iff : (orbit G x).Finite ↔ (stabilizer G x).FiniteIndex :=
  (orbitEquivQuotientStabilizer G x).finite_iff.trans Subgroup.finiteIndex_iff_finite_quotient.symm

/-- If what fixes `x` fixes `y`, and the orbit of `x` is finite, then so is the orbit of `y`. -/
theorem MulAction.finite_orbit_of_stabilizer_le (le : stabilizer G x ≤ stabilizer G y)
    (finite : (orbit G x).Finite) : (orbit G y).Finite :=
  have := finite_orbit_iff.1 finite
  finite_orbit_iff.2 (Subgroup.finiteIndex_of_le le)

/-- A finite family whose members have finite orbits has a finite orbit. -/
theorem MulAction.finite_orbit_pi {ι : Type*} [Finite ι] {x : ι → X}
    (finite : ∀ i, (orbit G (x i)).Finite) : (orbit G x).Finite :=
  (Set.Finite.pi' finite).subset (Set.range_subset_iff.2 fun g i ↦ mem_orbit (x i) g)

/-- The group permutes the conjugates of a point fixed by `H` as it permutes the cosets of `H`. -/
theorem MulAction.smul_out_smul {H : Subgroup G} (fixed : ∀ h : H, h • x = x) (g : G) (q : G ⧸ H) :
    g • q.out • x = (g • q).out • x := by
  -- The chosen representative of the coset `g • q` is `g * q.out * h` with `h ∈ H`.
  obtain ⟨h, eq⟩ := QuotientGroup.mk_out_eq_mul H (g • q.out)
  rw [← Quotient.mk_smul_out, eq, mul_smul, show h.1 • x = x from fixed h, smul_assoc]

end

/-- The polynomial whose roots are the members of a finite orbit is invariant. -/
theorem MulAction.smul_prod_X_sub_C_orbit {G B : Type*} [Group G] [CommRing B]
    [MulSemiringAction G B] {b : B} [Fintype (orbit G b)] (g : G) :
    g • ∏ c : orbit G b, (X - C c.1) = ∏ c : orbit G b, (X - C c.1) := by
  rw [Finset.smul_prod']
  exact Fintype.prod_equiv (toPerm g) _ _ fun c ↦ by simp [smul_sub]

/-- The coefficients of the polynomial whose roots are the members of a finite orbit are invariants
of each subring that contains the orbit. -/
theorem MulAction.coeff_prod_X_sub_C_orbit_mem {G B : Type*} [Group G] [CommRing B]
    [MulSemiringAction G B] {b : B} [Fintype (orbit G b)] {S : Subring B} (subset : orbit G b ⊆ S)
    (n : ℕ) : (∏ c : orbit G b, (X - C c.1)).coeff n ∈ S ⊓ FixedPoints.subring B G := by
  have generated : ∏ c : orbit G b, (X - C c.1) ∈ lifts S.subtype :=
    prod_mem fun c _ ↦ ⟨X - C ⟨c, subset c.2⟩, by simp⟩
  exact ⟨by simpa using (lifts_iff_coeff_lifts _).1 generated n,
    fun g ↦ congr($(smul_prod_X_sub_C_orbit g).coeff n)⟩

/-- Let `b` have a finite orbit, which lies in a subring `S`. If every invariant of `S` comes from
`A`, then `b` is integral over `A`. -/
theorem MulAction.isIntegral_of_finite_orbit {G A B : Type*} [Group G] [CommRing A] [CommRing B]
    [Algebra A B] [MulSemiringAction G B] {b : B} (finite : (orbit G b).Finite) {S : Subring B}
    (subset : orbit G b ⊆ S) (invariants : S ⊓ FixedPoints.subring B G ≤ (algebraMap A B).range) :
    IsIntegral A b := by
  have := finite.fintype
  let q : B[X] := ∏ c : orbit G b, (X - C c.1)
  have lifts : q ∈ lifts (algebraMap A B) :=
    (lifts_iff_coeff_lifts _).2 fun n ↦ invariants (coeff_prod_X_sub_C_orbit_mem subset n)
  obtain ⟨p, map_eq, -, monic⟩ := lifts_and_natDegree_eq_and_monic lifts (monic_prod_X_sub_C _ _)
  refine ⟨p, monic, ?_⟩
  rw [← eval_map, map_eq, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨b, mem_orbit_self b⟩) (by simp)

/-- If all orbits are finite, then `B` is integral over its invariants `A`. -/
theorem Algebra.IsInvariant.isIntegral_of_finite_orbit {A B : Type*} (G : Type*) [Group G]
    [CommRing A] [CommRing B] [Algebra A B] [MulSemiringAction G B] [IsInvariant A B G]
    (finite : ∀ b : B, (MulAction.orbit G b).Finite) : Algebra.IsIntegral A B :=
  ⟨fun b ↦ MulAction.isIntegral_of_finite_orbit (finite b) (S := ⊤) le_top
    fun a fixed ↦ isInvariant a fixed.2⟩

/-- An element of a domain `B` that is algebraic over a subring `A` has a finite orbit under every
group that acts by `A`-automorphisms, because the group permutes the roots of its equation. -/
theorem IsAlgebraic.finite_orbit {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [Module.IsTorsionFree A B] (G : Type*) [Group G] [MulSemiringAction G B]
    [SMulCommClass G A B] {y : B} (hy : IsAlgebraic A y) : (MulAction.orbit G y).Finite :=
  have ⟨p, root⟩ := hy
  (p.rootSet_finite B).subset <| Set.range_subset_iff.2 fun g ↦
    smul_mem_rootSet g (mem_rootSet.2 root)

/-- An algebraic extension is algebraic over the invariants of a group of automorphisms. -/
instance {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (G : Subgroup Gal(L/K)) : Algebra.IsIntegral (FixedPoints.subfield G L) L :=
  inferInstanceAs (Algebra.IsIntegral (IntermediateField.fixedField G) L)

/-- Let `A` be integrally closed in a field `K`, and let a group act on an extension `L` of `K` with
the invariants `K`. Then the invariants in the integral closure of `A` are the members of `A`. -/
theorem Algebra.IsInvariant.integralClosure {G A L : Type*} (K : Type*) [CommRing A] [Field K]
    [Field L] [Algebra A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [IsIntegrallyClosedIn A K] [Group G] [MulSemiringAction G L] [SMulCommClass G A L]
    [IsInvariant K L G] : IsInvariant A (integralClosure A L) G where
  isInvariant := fun ⟨c, integral⟩ fixed ↦ by
    obtain ⟨t, rfl⟩ := isInvariant (A := K) c (congr($(fixed ·).1))
    obtain ⟨a, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 integral)
    exact ⟨a, Subtype.ext (IsScalarTower.algebraMap_apply A K L a)⟩

/-- If the orbit maps on `L` are locally constant, so are those on the integral closure of `A`. -/
theorem integralClosure.isLocallyConstant_smul {G A L : Type*} [CommRing A] [CommRing L]
    [Algebra A L] [Group G] [MulSemiringAction G L] [SMulCommClass G A L] [TopologicalSpace G]
    (locallyConstant : ∀ b : L, IsLocallyConstant fun g : G ↦ g • b) (c : integralClosure A L) :
    IsLocallyConstant fun g : G ↦ g • c :=
  .desc _ Subtype.val (locallyConstant c) Subtype.val_injective

namespace RingHom

variable {G B L : Type*} [Group G] [CommRing B] [MulSemiringAction G B] [CommRing L] [IsDomain L]
  {f f' : B →+* L}

omit [IsDomain L] in
/-- Homomorphisms that agree on the invariants agree on the invariant polynomials. -/
theorem map_eq_of_forall_smul_eq (agree : ∀ a, (∀ g : G, g • a = a) → f' a = f a) {q : B[X]}
    (fixed : ∀ g : G, g • q = q) : q.map f' = q.map f := by
  ext n
  simpa using agree (q.coeff n) fun g ↦ congr(($(fixed g)).coeff n)

/-- If two homomorphisms `f` and `f'` to a domain agree on the invariants, and `b` has a finite
orbit, then `f' b = f (g • b)` for some `g`. -/
theorem exists_apply_eq_apply_smul (agree : ∀ a, (∀ g : G, g • a = a) → f' a = f a) {b : B}
    (finite : (MulAction.orbit G b).Finite) : ∃ g : G, f' b = f (g • b) := by
  -- The polynomial whose roots are the conjugates of `b` has invariant coefficients.
  have := finite.fintype
  let q : B[X] := ∏ c : MulAction.orbit G b, (X - C c.1)
  have isRoot_iff (χ : B →+* L) (x : L) : (q.map χ).IsRoot x ↔ ∃ g : G, x = χ (g • b) := by
    simp [q, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero,
      MulAction.mem_orbit_iff]
  rw [← isRoot_iff, ← map_eq_of_forall_smul_eq agree MulAction.smul_prod_X_sub_C_orbit, isRoot_iff]
  exact ⟨1, by rw [one_smul]⟩

/-- Let a compact group act on `B` with locally constant orbit maps. If two homomorphisms `f` and
`f'` from `B` to a domain agree on the invariants, then `f' = f ∘ g` for some `g` in the group. -/
theorem exists_eq_comp_smul_of_eqOn_invariants [TopologicalSpace G] [CompactSpace G]
    (locallyConstant : ∀ b : B, IsLocallyConstant fun g : G ↦ g • b)
    (agree : ∀ a, (∀ g : G, g • a = a) → f' a = f a) : ∃ g : G, ∀ b, f' b = f (g • b) := by
  -- The condition for each `b` is closed, so by compactness finite sets `s` of elements suffice.
  classical
  have closed (b : B) : IsClosed {g : G | f' b = f (g • b)} := ⟨locallyConstant b {c | f' b = f c}ᶜ⟩
  suffices ∀ s : Finset B, ∃ g : G, ∀ b ∈ s, f' b = f (g • b) by
    simpa using CompactSpace.iInter_nonempty closed (by simpa)
  -- The members of `s` are the coefficients of one element `q` of `B[X]`, whose orbit is finite
  -- too.
  have constant (q : B[X]) : IsLocallyConstant fun g : G ↦ g • q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simpa only [smul_add] using! hp.add hq
    | monomial n b => simpa only [smul_monomial] using! (locallyConstant b).comp (monomial n)
  intro s
  let q : B[X] := ofFn s.card (s.equivFin.symm ·)
  obtain ⟨g, same : q.map f' = (g • q).map f⟩ :=
    exists_apply_eq_apply_smul (f := mapRingHom f) (f' := mapRingHom f')
      (fun _ ↦ map_eq_of_forall_smul_eq agree) (constant q).range_finite
  refine ⟨g, fun b hb ↦ ?_⟩
  simpa [q] using congr(($same).coeff (s.equivFin ⟨b, hb⟩))

/-- The same for a finite group: if `f` and `f'` agree on the invariants, then `f' = f ∘ g` for some
`g`. -/
theorem exists_eq_comp_smul_of_finite [_root_.Finite G]
    (agree : ∀ a, (∀ g : G, g • a = a) → f' a = f a) :
    ∃ g : G, ∀ b, f' b = f (g • b) :=
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exists_eq_comp_smul_of_eqOn_invariants (fun _ ↦ .of_discrete _) agree

/-- The same for a compact subgroup `H`: if `f` and `f'` agree on the invariants of `H`, then
`f' = f ∘ g` for some `g ∈ H`. -/
theorem exists_mem_eq_comp_smul [TopologicalSpace G] {H : Subgroup G}
    (compact : IsCompact (H : Set G))
    (locallyConstant : ∀ b : B, IsLocallyConstant fun g : G ↦ g • b)
    (agree : ∀ a, (∀ g ∈ H, g • a = a) → f' a = f a) : ∃ g ∈ H, ∀ b, f' b = f (g • b) := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 compact
  obtain ⟨g, eq⟩ : ∃ g : H, ∀ b, f' b = f (g • b) := exists_eq_comp_smul_of_eqOn_invariants
    (fun b ↦ (locallyConstant b).comp_continuous continuous_subtype_val)
    fun a fixed ↦ agree a (Subtype.forall.1 fixed)
  exact ⟨g, g.2, eq⟩

end RingHom

/-- Let a compact group act on `B` with locally constant orbit maps, and let `N` be a closed
subgroup that contains the inertia group of the prime `𝔮`. If `g` fixes the invariants of `N`
modulo `𝔮`, then `g ∈ N`. -/
theorem Ideal.mem_of_inertia_le {G B : Type*} [Group G] [CommRing B] [MulSemiringAction G B]
    [TopologicalSpace G] [CompactSpace G] (𝔮 : Ideal B) [𝔮.IsPrime]
    (locallyConstant : ∀ b : B, IsLocallyConstant fun g : G ↦ g • b) {N : Subgroup G}
    (closed : IsClosed (N : Set G)) (le : 𝔮.inertia G ≤ N) {g : G}
    (close : ∀ c, (∀ h : N, h • c = c) → g • c - c ∈ 𝔮) : g ∈ N := by
  -- The reduction `f` modulo `𝔮` and `f ∘ g` differ by some `h` in the compact group `N`, so `g h`
  -- lies in the inertia group.
  let f := Quotient.mk 𝔮
  obtain ⟨h, mem, same⟩ : ∃ h ∈ N, ∀ b, f b = f (g • h • b) :=
    (f.comp (MulSemiringAction.toRingHom G B g)).exists_mem_eq_comp_smul closed.isCompact
      locallyConstant fun c fixed ↦ (Quotient.eq.2 (close c (Subtype.forall.2 fixed))).symm
  exact (mul_mem_cancel_right mem).1 (le fun b ↦ Quotient.eq.1 (by rw [mul_smul, ← same]))

/-! ### Galois extensions -/

/-- The orbit maps of the Galois group of an algebraic extension are locally constant. -/
theorem AlgEquiv.isLocallyConstant_smul (K : Type*) {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsIntegral K Ω] (b : Ω) : IsLocallyConstant fun σ : Gal(Ω/K) ↦ σ • b :=
  MulAction.isLocallyConstant_smul (stabilizer_isOpen_of_isIntegral b)
