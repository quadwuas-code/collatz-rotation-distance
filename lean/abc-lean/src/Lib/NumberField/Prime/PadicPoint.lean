import Lib.Field.PrimeFieldClosure
import Lib.NumberField.Prime.CoprimeIntegers
import Lib.WittJet.Teichmuller

/-!
# Unramified primes of degree one as maps to the `p`-adic integers

An unramified prime of degree one of a number field has the completion `ℚ_[p]`, so it comes with a
ring map from the integers to `ℤ_[p]`. The prime with this map is called a *`ℤ_p`-point*
(`PadicIntPoint`).

For a map from the integers of a number field, the kernel modulo `p ^ n` has norm `p ^ n`, so it is
the `n`-th power of the kernel modulo `p`. Hence the map is determined by that prime ideal
(`PadicInt.ringHom_eq_of_ker_eq`), and distinct maps satisfy the Chinese remainder theorem
(`PadicInt.surjective_toZModPow_of_injective`). In
particular the residues of the conjugates of an algebraic integer can be prescribed independently
(`PadicIntPoint.surjective_toZModPow_smul`), which `Lib.NumberField.House.SmallResidue` uses,
and through it `New.Zeta`. That such points exist is proved in `Lib.NumberField.Prime.Large`.
-/

open NumberField

variable {F : Type*} [Field F] [NumberField F]

/-! ### Maps from the integers of a number field to `ℤ_[p]` -/

section

variable {p : ℕ} [Fact p.Prime]

/-- The kernel of a ring map from `𝓞 F` to `ℤ / m` has norm `m`, as the map is surjective. -/
theorem NumberField.absNorm_ker {m : ℕ} (f : 𝓞 F →+* ZMod m) :
    Ideal.absNorm (RingHom.ker f) = m := by
  have quotient := RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective f)
  rw [Ideal.absNorm_eq_natCard, Nat.card_congr quotient.toEquiv, Nat.card_zmod]

/-- For a map from `𝓞 F` to `ℤ_[p]` with kernel `P` modulo `p`, the kernel modulo `p ^ n` is
`P ^ n`. -/
theorem PadicInt.ker_toZModPow_comp (f : 𝓞 F →+* ℤ_[p]) (n : ℕ) :
    RingHom.ker ((toZModPow n).comp f) = RingHom.ker (toZMod.comp f) ^ n := by
  -- The kernel divides `P ^ n`, and both have norm `p ^ n`.
  have pow_le : RingHom.ker (toZMod.comp f) ^ n ≤ RingHom.ker ((toZModPow n).comp f) := by
    rw [← RingHom.comap_ker, ← RingHom.comap_ker, ker_toZModPow, ker_toZMod,
      maximalIdeal_eq_span_p, ← Ideal.span_singleton_pow]
    exact Ideal.le_comap_pow f n
  obtain ⟨J, factor⟩ := Ideal.dvd_iff_le.2 pow_le
  have unit : J = ⊤ := by simpa [absNorm_ker, NeZero.ne] using congr(Ideal.absNorm $factor)
  rw [factor, unit, Ideal.mul_top]

/-- A map from `𝓞 F` to `ℤ_[p]` is determined by its kernel modulo `p`. -/
theorem PadicInt.ringHom_eq_of_ker_eq {f g : 𝓞 F →+* ℤ_[p]}
    (ker_eq : RingHom.ker (toZMod.comp f) = RingHom.ker (toZMod.comp g)) : f = g :=
  toZModPow_eq_iff_ext.1 fun _ ↦
    ZMod.ringHom_eq_of_ker_eq _ _ (by simp only [ker_toZModPow_comp, ker_eq])

/-- The **Chinese remainder theorem** for finitely many distinct ring maps `f i` from `𝓞 F` to
`ℤ_[p]`: the residues of `f i x` modulo `p ^ n i` can be prescribed independently. -/
theorem PadicInt.surjective_toZModPow_of_injective {ι : Type*} [Finite ι] {f : ι → 𝓞 F →+* ℤ_[p]}
    (hf : Function.Injective f) (n : ι → ℕ) :
    Function.Surjective fun x i ↦ toZModPow (n i) (f i x) := by
  have maximal (i : ι) : (RingHom.ker (toZMod.comp (f i))).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (ZMod.ringHom_surjective _)
  have coprime : Pairwise (Function.onFun IsCoprime
      fun i ↦ RingHom.ker ((toZModPow (n i)).comp (f i))) := fun i j hij ↦ by
    simp only [Function.onFun, ker_toZModPow_comp]
    exact (Ideal.isCoprime_of_isMaximal (mt ringHom_eq_of_ker_eq (hf.ne hij))).pow
  intro r
  choose y hy using fun i ↦ ZMod.ringHom_surjective ((toZModPow (n i)).comp (f i)) (r i)
  obtain ⟨x, hx⟩ := Ideal.exists_forall_sub_mem_ideal coprime y
  exact ⟨x, funext fun i ↦ ((RingHom.sub_mem_ker_iff _).1 (hx i)).trans (hy i)⟩

end

/-- A number field has an integer outside any given finite set whose images under the
automorphisms are distinct. -/
theorem NumberField.exists_injective_smul {S : Set F} (finite : S.Finite) :
    ∃ α : 𝓞 F, (Function.Injective fun σ : Gal(F/ℚ) ↦ σ • α) ∧ (α : F) ∉ S := by
  -- Clear the denominator of a primitive element, and add a natural number to avoid `S`.
  let B := Field.powerBasisOfFiniteOfSeparable ℚ F
  let x := B.gen
  have apart : Function.Injective fun σ : Gal(F/ℚ) ↦ σ x := fun _ _ eq ↦
    AlgEquiv.coe_toAlgHom_injective (B.algHom_ext eq)
  obtain ⟨c, ne, integral⟩ : ∃ c : ℤ, c ≠ 0 ∧ IsIntegral ℤ (c • x) := by
    simpa using exists_integral_multiples ℤ ℚ {x}
  have shifts : Function.Injective fun k : ℕ ↦ c • x + k := fun _ _ ↦ by simp
  obtain ⟨_, ⟨k, rfl⟩, off⟩ := (Set.infinite_range_of_injective shifts).exists_notMem_finite finite
  refine ⟨⟨_, integral.add (isIntegral_natCast k)⟩, fun σ τ eq ↦ apart ?_, off⟩
  have same : σ (c • x + k) = τ (c • x + k) := congr(($eq : F))
  simpa [ne] using same

/-! ### Points with values in `ℤ_[p]` -/

open IsDedekindDomain

variable (F) in
/-- A *`ℤ_p`-point* of a number field `F`: an unramified prime of degree one, that is, a prime
`ideal` over `p` with a ring map `𝓞 F → ℤ_[p]` whose kernel modulo `p` it is. -/
structure PadicIntPoint extends ideal : HeightOneSpectrum (𝓞 F) where
  /-- The map to the `p`-adic integers. -/
  toPadicInt : 𝓞 F →+* ℤ_[ideal.p]
  /-- The prime consists of the integers whose image is divisible by `p`. -/
  ker_eq : RingHom.ker (PadicInt.toZMod.comp toPadicInt) = asIdeal

namespace PadicIntPoint

variable (v : PadicIntPoint F)

/-- Every ring map `𝓞 F → ℤ_[p]` gives a `ℤ_p`-point. -/
theorem exists_p_eq {p : ℕ} [Fact p.Prime] (f : 𝓞 F →+* ℤ_[p]) :
    ∃ v : PadicIntPoint F, v.p = p := by
  -- The kernel modulo `p` is a prime ideal that contains `p`.
  obtain ⟨𝔭, ker_eq⟩ : ∃ 𝔭 : HeightOneSpectrum (𝓞 F),
      RingHom.ker (PadicInt.toZMod.comp f) = 𝔭.asIdeal :=
    ⟨⟨_, RingHom.ker_isPrime _, (Submodule.ne_bot_iff _).2 ⟨p, by simp, mod_cast NeZero.ne p⟩⟩, rfl⟩
  obtain rfl : 𝔭.p = p := (𝔭.p_eq_iff Fact.out).2 (by simp [← ker_eq])
  exact ⟨⟨𝔭, f, ker_eq⟩, rfl⟩

/-- The integers outside the prime are those that are sent to units. -/
theorem isUnit_toPadicInt_iff {a : 𝓞 F} : IsUnit (v.toPadicInt a) ↔ a ∉ v.asIdeal := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, ← ker_eq]
  rfl

/-- The map `𝓞 F → ℤ_[p]` of the point, followed by reduction modulo `p ^ n`. -/
noncomputable def toZModPow (n : ℕ) : 𝓞 F →+* ZMod (v.p ^ n) :=
  (PadicInt.toZModPow n).comp v.toPadicInt

/-- The kernel modulo `p ^ n` is the `n`-th power of the prime. -/
theorem ker_toZModPow (n : ℕ) : RingHom.ker (v.toZModPow n) = v.asIdeal ^ n := by
  rw [toZModPow, PadicInt.ker_toZModPow_comp, ker_eq]

/-- The map `𝓞 F → ℤ_[p]` of the point, followed by the inclusion of `ℤ_[p]` in the Witt vectors of
the algebraic closure of `𝔽_p`. -/
noncomputable def toWittVector : 𝓞 F →+* WittVector v.p 𝔽̄_[v.p] :=
  (WittVector.ofPadicInt v.p _).comp v.toPadicInt

/-- The map `𝓞 F → ℤ_[p]` of a `ℤ_p`-point is injective. -/
theorem toPadicInt_injective : Function.Injective v.toPadicInt := by
  -- The kernel contains its own norm, which must be zero.
  rw [RingHom.injective_iff_ker_eq_bot, ← Ideal.absNorm_eq_zero_iff]
  simpa using Ideal.absNorm_mem (RingHom.ker v.toPadicInt)

/-- Let `v` be a `ℤ_p`-point of `F`. As `τ` runs over the automorphisms of `F`, the residues
modulo `p ^ n τ` at `v` of the conjugates `τ • x` of an integer `x` can be prescribed
independently. -/
theorem surjective_toZModPow_smul (n : Gal(F/ℚ) → ℕ) :
    Function.Surjective fun (x : 𝓞 F) (τ : Gal(F/ℚ)) ↦ v.toZModPow (n τ) (τ • x) := by
  -- The conjugates of the map `𝓞 F → ℤ_[p]` differ at an integer `α` with distinct conjugates.
  obtain ⟨α, apart, -⟩ := exists_injective_smul (F := F) Set.finite_empty
  have distinct : Function.Injective fun τ : Gal(F/ℚ) ↦
      v.toPadicInt.comp (MulSemiringAction.toRingHom _ (𝓞 F) τ) :=
    fun _ _ eq ↦ apart (v.toPadicInt_injective congr($eq α))
  exact PadicInt.surjective_toZModPow_of_injective distinct n

end PadicIntPoint
