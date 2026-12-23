import Lib.LFunction.Dedekind.Zeros
import Lib.LFunction.PrimeError
import Lib.NumberField.Discriminant.Bounds
import Lib.NumberField.Galois.Inertia

/-!
# Von Mangoldt's function split along Frobenius elements

This file splits von Mangoldt's function of a number field according to Frobenius elements, in a way
that needs no separate treatment of ramified primes. Let a group `G` act on a number field `L`. The
elements that act as `x ↦ x ^ n` modulo a prime `Q` (`ActsAsPow`) form a coset of the inertia group,
if there are any. For `σ ∈ G` and a prime power `n`, `frobeniusVonMangoldt L σ n` is the sum of
`log N Q` over the primes `Q` that divide `n` and modulo which `σ` acts in this way. It depends only
on the automorphism, not on `G`, which is why Artin L-functions are invariant under induction.

If `G` is the Galois group of `L / K`, the primes `Q` can be grouped by the prime powers `v ^ j` of
`K` of norm `n` (`frobeniusVonMangoldt_eq_sum`). Restriction to a Galois subextension maps inertia
onto inertia (`map_restrictHom_inertia`) and Frobenius elements to Frobenius elements.
`Lib.LFunction.Artin.Basic` defines Artin L-functions by the means of this function over `G`.

Reference: Artin, Zur Theorie der L-Reihen mit allgemeinen Gruppencharakteren, 1930; induction:
Foote, Ginsberg, Murty, Heilbronn characters, 2015, §2 (L3); Neukirch, Algebraic Number Theory,
1999, VII §10.
-/

open ArithmeticFunction IsDedekindDomain Module

namespace NumberField

variable {K : Type*} (L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L]

/-! ### Automorphisms that act as a power -/

section ActsAsPow

variable {L} {φ σ τ : G} {n : ℕ} {Q : HeightOneSpectrum (𝓞 L)}

variable (G) in
/-- Let `G` be the Galois group of `𝓞 L` over a subring `R`, such as `ℤ` or `𝓞 K`. The Frobenius
element that Mathlib chooses at `Q` acts as `x ↦ x ^ n`, where `n` is the norm of the prime
below. -/
theorem actsAsPow_arithFrobAt (R : Type*) [CommRing R] [IsDedekindDomain R] [Infinite R]
    [Algebra R (𝓞 L)] [Finite G] [IsGaloisGroup G R (𝓞 L)]
    (norm_eq : Ideal.absNorm (Q.asIdeal.under R) = n) :
    ActsAsPow (arithFrobAt R G Q.asIdeal) n Q := by
  rw [← norm_eq, Ideal.absNorm_eq_natCard]
  exact IsArithFrobAt.arithFrobAt R G Q.asIdeal

variable (G) in
/-- Every prime `Q` above a prime `v` of `K` has a Frobenius element in the Galois group of
`L / K`. -/
theorem exists_actsAsPow [Finite G] [IsGaloisGroup G K L] {v} (under : Q.under (𝓞 K) = v) :
    ∃ φ : G, ActsAsPow φ (Ideal.absNorm v.asIdeal) Q :=
  ⟨_, actsAsPow_arithFrobAt G (𝓞 K) congr(Ideal.absNorm $(under).asIdeal)⟩

omit [NumberField L] in
/-- If `φ` acts as `x ↦ x ^ n` modulo `Q`, then the elements that do so form the coset `I φ` of the
inertia group `I` of `Q`. -/
theorem ActsAsPow.mul_iff_mem_inertia (hφ : ActsAsPow φ n Q) :
    ActsAsPow (τ * φ) n Q ↔ τ ∈ Q.asIdeal.inertia G := by
  rw [Ideal.mem_inertia, (MulAction.surjective φ).forall]
  simp only [ActsAsPow, ← Ideal.Quotient.eq] at hφ ⊢
  simp only [mul_smul, hφ]

/-- `τ σ τ⁻¹` acts as `x ↦ x ^ n` modulo `τ • Q` if and only if `σ` does so modulo `Q`. -/
theorem actsAsPow_conj_iff : ActsAsPow (τ * σ * τ⁻¹) n (τ • Q) ↔ ActsAsPow σ n Q := by
  rw [ActsAsPow, (MulAction.surjective τ).forall]
  simp [ActsAsPow, asIdeal_smul, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul]

variable (K) in
/-- The inertia group of a prime that does not divide the discriminant is trivial. -/
theorem inertia_eq_bot_of_not_dvd_discr [Finite G] [IsGaloisGroup G K L]
    (not_dvd : ¬(Q.p : ℤ) ∣ discr L) : Q.asIdeal.inertia G = ⊥ := by
  -- By Dedekind's theorem `Q` is unramified over `ℚ`, and so over `K`.
  have unramified : Q.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
    ramificationIdx_eq_one_of_not_dvd_discr not_dvd
  rw [Ideal.ramificationIdx_tower (Q.asIdeal.under (𝓞 K)), mul_eq_one] at unramified
  rw [← Subgroup.card_eq_one, Q.card_inertia K G, unramified.2]

/-- Let an element of the Galois group of `L / K` act as `x ↦ x ^ q ^ j` modulo `Q`, and let the
prime of `K` below `Q` have the norm `q ^ f`. Then `f` divides `j`. -/
theorem ActsAsPow.dvd_of_pow_eq_absNorm [IsGaloisGroup G K L] {q f j : ℕ}
    (hσ : ActsAsPow σ (q ^ j) Q) (norm_eq : q ^ f = Ideal.absNorm (Q.under (𝓞 K)).asIdeal) :
    f ∣ j := by
  -- `σ` fixes `K`, so `x ^ q ^ j = x` on the residue field of `K`. Hence `q ^ f - 1 ∣ q ^ j - 1`.
  have hq : 1 < q := lt_of_pow_lt_pow_left₀ f q.zero_le <| by
    rw [one_pow, norm_eq]
    exact HeightOneSpectrum.one_lt_absNorm _
  set P := (Q.under (𝓞 K)).asIdeal
  let := Ideal.Quotient.field P
  have := Fintype.ofFinite (𝓞 K ⧸ P)
  have pow_eq (x : 𝓞 K ⧸ P) : x ^ q ^ j = x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, eq_comm, Ideal.Quotient.eq]
    simpa [P, smul_algebraMap] using hσ (algebraMap (𝓞 K) (𝓞 L) x)
  have dvd := (FiniteField.forall_pow_eq_one_iff (𝓞 K ⧸ P) (q ^ j - 1)).1 fun x => by
    rw [pow_sub x (Nat.one_le_pow _ _ hq.pos), pow_one, mul_inv_eq_one]
    exact Units.ext (pow_eq x)
  rwa [Fintype.card_eq_nat_card, ← Ideal.absNorm_eq_natCard, ← norm_eq,
    Nat.pow_sub_one_dvd_pow_sub_one_iff hq] at dvd

/-- Let an element of the Galois group of `L / K` act as `x ↦ x ^ n` modulo `Q`. Then `n` is a
positive power of the residue characteristic if and only if it is one of the norm of the prime below
`Q`. -/
theorem ActsAsPow.exists_p_pow_eq_iff [IsGaloisGroup G K L] (hσ : ActsAsPow σ n Q) :
    (∃ i > 0, Q.p ^ i = n) ↔
      ∃ j : ℕ+, Ideal.absNorm (Q.under (𝓞 K)).asIdeal ^ (j : ℕ) = n := by
  -- The norm is a power `p ^ f` of the residue characteristic, so its powers are the `p ^ (f j)`.
  obtain ⟨f, f_pos, norm_eq⟩ := exists_p_pow_eq (Q.under (𝓞 K))
  rw [HeightOneSpectrum.p_under] at norm_eq
  refine ⟨?_, fun ⟨j, eq⟩ => ⟨f * j, mul_pos f_pos j.pos, by rw [pow_mul, norm_eq, eq]⟩⟩
  rintro ⟨i, pos, rfl⟩
  obtain ⟨j, rfl⟩ : f ∣ i := hσ.dvd_of_pow_eq_absNorm norm_eq
  exact ⟨⟨j, Nat.pos_of_mul_pos_left pos⟩, by rw [pow_mul, norm_eq, PNat.mk_coe]⟩

end ActsAsPow

/-! ### The von Mangoldt function of an automorphism -/

/-- The von Mangoldt function of `σ`: the sum of `log N Q` over the primes `Q` of `L` such that `n`
is a positive power of the residue characteristic and `σ` acts as `x ↦ x ^ n` modulo `Q`. Its means
against functions on `G` are the coefficients of `-L' / L` for Artin L-functions. -/
noncomputable def frobeniusVonMangoldt (σ : G) (n : ℕ) : ℝ :=
  ∑ᶠ Q ∈ {Q : HeightOneSpectrum (𝓞 L) | (∃ i > 0, Q.p ^ i = n) ∧ ActsAsPow σ n Q},
    Q.logNorm

theorem frobeniusVonMangoldt_nonneg (σ : G) (n : ℕ) : 0 ≤ frobeniusVonMangoldt L σ n :=
  finsum_nonneg fun Q => finsum_nonneg fun _ => Q.logNorm_pos.le

/-- The von Mangoldt function of `σ` is at most `[L : ℚ]` times the ordinary one. -/
theorem frobeniusVonMangoldt_le (σ : G) (n : ℕ) : frobeniusVonMangoldt L σ n ≤ finrank ℚ L * Λ n :=
  finsum_logNorm_le fun _ => And.left

/-- Conjugate elements have the same von Mangoldt function. -/
theorem frobeniusVonMangoldt_conj (σ τ : G) (n : ℕ) :
    frobeniusVonMangoldt L (τ * σ * τ⁻¹) n = frobeniusVonMangoldt L σ n := by
  rw [frobeniusVonMangoldt, frobeniusVonMangoldt, ← finsum_comp_equiv (MulAction.toPerm τ)]
  simp [actsAsPow_conj_iff]

variable (K) [IsGaloisGroup G K L]

open Classical in
/-- The von Mangoldt function of `σ` at `n` is the sum, over the prime powers `v ^ j` of `K` of norm
`n`, of `log N Q` for the primes `Q` above `v` modulo which `σ` acts as `x ↦ x ^ n`. -/
theorem frobeniusVonMangoldt_eq_sum (σ : G) (n : ℕ) : frobeniusVonMangoldt L σ n =
    ∑ x ∈ primePowersOfNorm K n,
      ∑ Q ∈ (x.1.finite_setOf_under_eq L).toFinset with ActsAsPow σ n Q, Q.logNorm := by
  -- Group the primes `Q` by the prime `v` below them, which determines the exponent `j`.
  rw [frobeniusVonMangoldt, ← Finset.sum_biUnion ?disjoint]
  case disjoint =>
    refine fun x hx y hy ne => Finset.disjoint_left.2 fun Q hQx hQy => ?_
    have same_prime : x.1 = y.1 := by grind [Set.Finite.mem_toFinset]
    exact ne (injOn_fst_primePowersOfNorm n hx hy same_prime)
  -- Both sums run over the same `Q`: if `σ` acts as `x ↦ x ^ n`, then `n` is a power of the residue
  -- characteristic if and only if it is a power of the norm of the prime below `Q`.
  refine finsum_cond_eq_sum_of_cond_iff _ fun {Q} _ => ?_
  suffices ActsAsPow σ n Q → ((∃ i > 0, Q.p ^ i = n) ↔
      ∃ j : ℕ+, Ideal.absNorm (Q.under (𝓞 K)).asIdeal ^ (j : ℕ) = n) by simpa
  exact ActsAsPow.exists_p_pow_eq_iff

/-! ### Restriction to a Galois subextension -/

section Restriction

omit [NumberField K]

variable (G) [Finite G] (E : Type*) [Field E] [NumberField E] [Algebra K E] [Algebra E L]
  [IsScalarTower K E L] (Γ : Type*) [Group Γ] [Finite Γ] [MulSemiringAction Γ E]
  [IsGaloisGroup Γ K E]

omit [NumberField L] [NumberField E] in
/-- Restriction of automorphisms is compatible with the inclusion of the rings of integers. -/
theorem RingOfIntegers.algebraMap_restrictHom_smul (σ : G) (x : 𝓞 E) :
    algebraMap (𝓞 E) (𝓞 L) (IsGaloisGroup.restrictHom G Γ K E L σ • x) =
      σ • algebraMap (𝓞 E) (𝓞 L) x :=
  RingOfIntegers.ext (IsGaloisGroup.algebraMap_restrictHom_smul G Γ K E L σ x)

omit [NumberField L] [NumberField E] in
/-- An automorphism that fixes `E` restricts to the identity. -/
theorem fixingSubgroup_le_ker_restrictHom :
    fixingSubgroup G (Set.range (algebraMap E L)) ≤ (IsGaloisGroup.restrictHom G Γ K E L).ker :=
  fun σ hσ => (IsGaloisGroup.faithful (G := Γ) (B := E) K).eq_of_smul_eq_smul fun x =>
    (algebraMap E L).injective (by simpa using hσ ⟨_, x, rfl⟩)

/-- Restriction to a Galois subextension `E` maps the inertia group of a prime `Q` of `L` onto that
of the prime of `E` below `Q`. -/
theorem map_restrictHom_inertia (Q : HeightOneSpectrum (𝓞 L)) :
    (Q.asIdeal.inertia G).map (IsGaloisGroup.restrictHom G Γ K E L) =
      (Q.under (𝓞 E)).asIdeal.inertia Γ := by
  -- Inertia maps onto inertia under a surjection that is compatible with the actions and kills a
  -- subgroup `H` whose ring of invariants is `𝓞 E`. Take the Galois group of `L / E` for `H`.
  let H := fixingSubgroup G (Set.range (algebraMap E L))
  have : IsGaloisGroup H E L := .of_isScalarTower G K L E
  have : Algebra.IsInvariant (𝓞 E) (𝓞 L) H :=
    (IsGaloisGroup.of_isFractionRing H (𝓞 E) (𝓞 L) E L).isInvariant
  apply Ideal.map_inertia_of_surjective _ H
  · exact IsGaloisGroup.restrictHom_surjective G Γ K E L
  · exact fixingSubgroup_le_ker_restrictHom K L G E Γ
  · exact RingOfIntegers.algebraMap_restrictHom_smul K L G E Γ

variable {L G} in
omit [NumberField L] [NumberField E] in
/-- If `σ` acts as `x ↦ x ^ n` modulo `Q`, so does its restriction to a Galois subextension `E`,
modulo the prime of `E` below `Q`. -/
theorem ActsAsPow.restrictHom {σ : G} {n : ℕ} {Q : HeightOneSpectrum (𝓞 L)} (hσ : ActsAsPow σ n Q) :
    ActsAsPow (IsGaloisGroup.restrictHom G Γ K E L σ) n (Q.under (𝓞 E)) := by
  intro x
  simpa [RingOfIntegers.algebraMap_restrictHom_smul] using hσ (algebraMap (𝓞 E) (𝓞 L) x)

end Restriction

end NumberField
