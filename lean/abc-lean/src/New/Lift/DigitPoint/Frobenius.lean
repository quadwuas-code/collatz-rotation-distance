import Lib.LFunction.Artin.Frobenius
import New.Lift.FiltrationCone.LocalPairing
import New.Lift.DigitPoint.Periods
import New.Lift.DigitPoint.Basic

/-!
# Random ring elements, their conjugates and Frobenius at a fixed prime

This file describes the setting of the estimates at one fixed prime `p`, whose aim is that the local
term at `p` is at least Weil's term in the explicit formula (step 7 of the overview,
`Zeta.FixedPrime`). Let `A` be the filtration cone over a number field `F`. Fix a ring `R` with a
`ℤ`-basis and ring maps `Φ` from `R` to `𝓞 F` (`SplittingHoms`, the *sheets*) and a prime `𝔭`
over `p`; a general `R` covers both `ℤ ^ κ` and tuples in `𝓞 F`. A random `V ∈ R` has the digit
point `ζ a V` of its images, with a profile `a k` on each sheet `k`; the digits are read at primes
that tend to infinity, not at `p`. The prime gives the local pairing `β` at `𝔭` and the reduction of
`ζ a V` at `𝔭` (`pairing`, `red`). For the weights of `r` periods `(t, p t]` on every sheet
this reduction records `V` modulo `p ^ r`, if that residue is uniform (`Lift.Residue`,
`FullNorm.Rules`). The *shear* (`FullNorm.Shear`) replaces `(V, U)` by
`(V - p U, U)`, and the *swap* (`Zeta.FixedPrime.Swap`) moves digits on different Frobenius orbits
to independent variables.

A permutation of the sheets is a *Frobenius* (`IsFrobenius`) if it raises residues to the `p`-th
power and the sheets can be told apart modulo `𝔭`. Main result (`eventually_isFrobenius`, at the
end): for `F` Galois over `ℚ` and almost all `𝔭`, an automorphism that acts as `x ↦ x ^ p` modulo
`𝔭` is a Frobenius of the conjugates of the entries of tuples in `𝓞 F`.
-/

open NumberField Function Discrete CatZeroCone ModP Filter Module LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

namespace SplittingHoms

variable {F R κ : Type} [Field F] [NumberField F] [CommRing R] (Φ : SplittingHoms F R κ)
  (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F))

/-- The permutation `φ` of the ring maps `R → 𝓞 F`, the *sheets*, raises residues at the prime `𝔭`
over `p` to the `p`-th power, and the sheets stay distinct modulo `𝔭`. The model is a Frobenius
element acting on the conjugations of `𝓞 F`, for `p` large (`eventually_isFrobenius`). -/
structure IsFrobenius (φ : Equiv.Perm κ) : Prop where
  /-- For each sheet `k₀` there is an `r` whose image under `k₀` differs from its images under all
  other sheets, and distinct images of `r` have distinct residues. Example: a primitive element of
  `𝓞 F` whose conjugates are distinct modulo `𝔭`. On the sheet `k` the pair `(V + r U, U)` lies over
  the image of `r` in the pencil `V + s U`, so the swap finds `k₀` at a point of `ℙ¹` modulo `𝔭` of
  its own (`Zeta.FixedPrime.Swap`). -/
  exists_injOn : ∀ k₀, ∃ r, Set.InjOn 𝔭.toResidue (Set.range (Φ r)) ∧
    ∀ k, Φ r k = Φ r k₀ → k = k₀
  /-- The residue on the sheet `φ s` is the `p`-th power of the residue on `s`. -/
  toResidue_hom : ∀ s x, 𝔭.toResidue (Φ x (φ s)) = 𝔭.toResidue (Φ x s) ^ 𝔭.p

variable {Φ 𝔭} in
/-- The residue on the sheet `φ ^ k s` is the `p ^ k`-th power of the residue on `s`. -/
theorem IsFrobenius.toResidue_hom_pow {φ} (h : Φ.IsFrobenius 𝔭 φ) (k : ℕ) (s : κ) (v : R) :
    𝔭.toResidue (Φ v ((φ ^ k) s)) = 𝔭.toResidue (Φ v s) ^ 𝔭.p ^ k := by
  have step : Semiconj (𝔭.toResidue <| Φ v ·) φ (· ^ 𝔭.p) := (h.toResidue_hom · v)
  simpa using! step.iterate_right k s

end SplittingHoms

/-! ### Coordinates and conjugates -/

variable {F κ : Type} [Field F] [NumberField F]

/-- For the coordinates of `κ → ℤ` the identity is a Frobenius at every prime. -/
theorem isFrobenius_intCoordinates [Finite κ] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    (SplittingHoms.intCoordinates F κ).IsFrobenius v 1 where
  exists_injOn k₀ := by
    -- The basis vector at `k₀` has the coordinates one and zero.
    classical
    have value (k) : SplittingHoms.intCoordinates F κ (Pi.single k₀ 1) k =
        if k = k₀ then 1 else 0 := by simp [SplittingHoms.intCoordinates, Pi.single_apply]
    refine ⟨Pi.single k₀ 1, ?_, by simp [value]⟩
    rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩
    by_cases k = k₀ <;> by_cases k' = k₀ <;> simp [*]
  toResidue_hom k x := by simp [SplittingHoms.intCoordinates, ← frobenius_def]

open IsDedekindDomain.HeightOneSpectrum in
/-- **Frobenius elements act on conjugates.** Let `v` be a prime of `F` over `p`, outside
a finite set, and `c` an automorphism that acts as `x ↦ x ^ p` modulo `v` (`ActsAsPow`). Take
an integral basis `ω` indexed by the automorphisms (so `F` is Galois over `ℚ`), and the ring
`κ → 𝓞 F` with the sheets `(i, τ)` for the images `τ (x i)` of a vector `x` under automorphisms `τ`.
Then `(i, τ) ↦ (i, c τ)` is a Frobenius at `v`. -/
theorem eventually_isFrobenius (ω : Basis Gal(F/ℚ) ℤ (𝓞 F)) :
    ∀ᶠ v in cofinite, ∀ (κ : Type) [Fintype κ] {c}, ActsAsPow c v.p v →
      (SplittingHoms.conjugates ω κ).IsFrobenius v (.prodCongr (.refl κ) (.mulLeft c)) := by
  -- Take an integer `u` that, put on one coordinate, singles out a sheet. The conjugates of `u`
  -- and zero stay distinct modulo almost all primes.
  classical
  obtain ⟨u, alone⟩ := SplittingHoms.exists_forall_smul_single_eq F
  let S := insert 0 (Set.range fun τ : Gal(F/ℚ) => τ • u)
  have finite : S.Finite := (Set.finite_range _).insert 0
  have apart : ∀ᶠ v in cofinite, S.InjOn (toResidue v) := by
    simp only [Set.InjOn, finite.eventually_all, eventually_eq_of_toResidue_eq, implies_true]
  filter_upwards [apart] with v apart κ _ c hc
  refine { exists_injOn := fun k₀ => ?_, toResidue_hom := ?_ }
  · -- Put `u` on the coordinate of `k₀` and zero on the others. The images lie in `S`.
    let r : κ → 𝓞 F := Pi.single k₀.1 u
    have values (k : κ × Gal(F/ℚ)) : k.2 • r k.1 ∈ S := by
      by_cases eq : k.1 = k₀.1 <;> simp [S, r, eq]
    exact ⟨r, apart.mono (Set.range_subset_iff.2 values), alone k₀⟩
  · -- Modulo `v`, the kernel of the residue map, the automorphism `c` is the `p`-th power.
    rintro ⟨i, τ⟩ x
    show v.toResidue ((c * τ) • x i) = v.toResidue (τ • x i) ^ v.p
    rw [← map_pow, ← RingHom.sub_mem_ker_iff, v.ker_toResidue, mul_smul]
    exact hc (τ • x i)

end FiltrationCone
