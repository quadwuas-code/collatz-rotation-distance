import Mathlib

/-!
# Ring maps from Witt vectors with given Teichmüller values

Let `K` be an infinite perfect field of characteristic `p`, `[t] ∈ W(K)` the Teichmüller
representative of `t`, `E` a ring with `p ^ n = 0`, and `f : Kˣ → E` multiplicative with
`(f s + f t - 1) ^ n = 0` whenever `s + t = 1`. Then `[t] ↦ f t` extends to a ring map `W(K) → E`
(`exists_ringHom_teichmuller`). The values of `f` generate a commutative ring `A`, and `f ^ p ^ n`
is a ring map modulo `p`, as a power of Frobenius kills the nilpotent elements `f s + f t - 1`. It
lifts, because the ghost component `∑ p ^ i xᵢ ^ p ^ (n - i)` depends only on the `xᵢ` modulo `p`,
so is a ring map `W(A / p) → A`. The action of `W(K)` in `New.ModP.SpectralMeasure.Orbit.Scalars` is
built with this result. Facts about the `[t]` and the multiples of `p ^ n` that pass to sums hold
on all of `W(K)`, by the expansion `∑ p ^ i [tᵢ]` (`induction_on_teichmuller`).

Reference: Serre, Local Fields, 1979, II §5 Prop. 10, as quoted in Cuntz, Deninger, arXiv 1311.2774,
Prop. 5; the ghost map is used as for Fontaine's `θ`.
-/

/-- **Additivity from the equation `s + t = 1`.** Let `f` be a multiplicative map from the units of
an infinite field to a commutative ring, with `f s + f t = 1` whenever `s + t = 1`. Then `f`,
extended by `0 ↦ 0`, is a ring map. -/
theorem MonoidHom.exists_ringHom_of_add_eq_one {K Q : Type*} [Field K] [Infinite K] [CommRing Q]
    (f : Kˣ →* Q) (one : ∀ s t : Kˣ, (s + t : K) = 1 → f s + f t = 1) :
    ∃ φ : K →+* Q, ∀ t : Kˣ, φ t = f t := by
  classical
  let φ := MulChar.ofUnitHom f.toHomUnits
  have units (t : Kˣ) : φ t = f t := MulChar.ofUnitHom_coe _ t
  -- A sum of two units that is not zero can be scaled to `1`.
  have add {a b} (ne : a + b ≠ 0) : φ (a + b) = φ a + φ b := by
    obtain rfl | ⟨a, rfl⟩ := GroupWithZero.eq_zero_or_unit a
    · simp [φ.map_zero]
    obtain rfl | ⟨b, rfl⟩ := GroupWithZero.eq_zero_or_unit b
    · simp [φ.map_zero]
    obtain ⟨c, eq⟩ := ne.isUnit
    have scaled : f (a / c) + f (b / c) = 1 := one _ _ (by simp [← add_div, ← eq])
    simpa [← eq, units, mul_add, ← map_mul] using congr(f c * $scaled).symm
  -- For any `a, b` compute `φ (c + a + b)` in two ways, with a `c` that makes no sum zero.
  refine ⟨.mk' φ.toMonoidHom fun a b => ?_, units⟩
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({-a, -(a + b)} : Finset K)
  have shifted := calc φ c + φ (a + b)
    _ = φ (c + a + b) := by rw [add_assoc, add (a := c) (by grind)]
    _ = φ c + (φ a + φ b) := by rw [add (by grind), add (by grind), add_assoc]
  exact add_left_cancel shifted

namespace WittVector

variable {p n : ℕ} [Fact p.Prime]

/-- Let `p ^ n = 0` in `A`. Some ring map `W(A / p) → A` takes the Teichmüller representative of the
class of `a` to `a ^ p ^ n`. The proof takes the `n`-th ghost component, with values in
`A / p ^ (n + 1) = A`. -/
theorem exists_ringHom_teichmuller_mk {A : Type*} [CommRing A] (torsion : (p : A) ^ n = 0) :
    ∃ ghost : WittVector p (A ⧸ Ideal.span {(p : A)}) →+* A,
      ∀ a, ghost (teichmuller p (Ideal.Quotient.mk _ a)) = a ^ p ^ n := by
  have vanishes (a) (mem : a ∈ Ideal.span {(p : A)} ^ (n + 1)) : RingHom.id A a = 0 := by
    simpa [Ideal.span_singleton_pow, pow_succ (p : A), torsion] using mem
  exact ⟨(Ideal.Quotient.lift _ (.id A) vanishes).comp (ghostComponentModPPow n),
    by simp [← map_teichmuller]⟩

open scoped IsMulCommutative in
/-- Let `K` be an infinite perfect field of characteristic `p` and `E` a ring with `p ^ n = 0`. Let
`f : Kˣ → E` be multiplicative, and let `(f s + f t - 1) ^ n = 0` whenever `s + t = 1`. Then there
is a ring map from `W(K)` to `E` that sends each Teichmüller representative `[t]` to `f t`. -/
theorem exists_ringHom_teichmuller {K E : Type*} [Field K] [CharP K p] [PerfectRing K p]
    [Infinite K] [Ring E] (torsion : (p : E) ^ n = 0)
    (f : Kˣ →* E) (one : ∀ s t : Kˣ, (s + t : K) = 1 → (f s + f t - 1) ^ n = 0) :
    ∃ θ : WittVector p K →+* E, ∀ t : Kˣ, θ (teichmuller p t) = f t := by
  -- The values of `f` generate a commutative ring `A`. Modulo `p` the `q`-th power is additive.
  let A := Subring.closure (.range f)
  have : IsMulCommutative A := Subring.isMulCommutative_closure <| by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ -
    exact (Commute.all s t).map f
  let g : Kˣ →* A := f.codRestrict _ fun t => Subring.subset_closure ⟨t, rfl⟩
  let π := Ideal.Quotient.mk (.span {(p : A)})
  let q := p ^ n
  have power (a b : A) : π ((a + b) ^ q) = π (a ^ q) + π (b ^ q) := by
    simp [q, π, add_pow_prime_pow_eq (Fact.out : p.Prime) a b n, -map_natCast]
  -- It kills `g s + g t - 1`. So `g ^ q` is a ring map `φ` modulo `p`.
  obtain ⟨φ, units⟩ : ∃ φ : K →+* _, ∀ t : Kˣ, φ t = π (g t ^ q) :=
    (π.toMonoidHom.comp (g ^ q)).exists_ringHom_of_add_eq_one fun s t sum => by
      have nilpotent : (g s + g t - 1) ^ q = 0 := pow_eq_zero_of_le
        (n.lt_pow_self (Fact.out : p.Prime).one_lt).le (Subtype.ext (one s t sum))
      simpa [nilpotent, power, -map_pow] using power (g s + g t - 1) 1
  -- The ghost component raises to the power `q` once more, so take roots twice first.
  obtain ⟨ghost, value⟩ := exists_ringHom_teichmuller_mk (A := A) (Subtype.ext torsion)
  let root := (iterateFrobeniusEquiv K p (n + n)).symm
  refine ⟨(A.subtype.comp ghost).comp (map (φ.comp root)), fun t => ?_⟩
  let s : Kˣ := .map root t
  have root_pow : (s ^ q) ^ q = t := by
    rw [← pow_mul, ← pow_add]
    exact Units.ext (root.symm_apply_apply t)
  calc _ = (ghost (teichmuller p (φ s)) : E) := by simp [s]
    _ = g ((s ^ q) ^ q) := by rw [units, value, map_pow g, map_pow g]
    _ = f t := congrArg f root_pow

/-- **Induction on Teichmüller expansions.** Let `K` be a perfect field of characteristic `p`. A
property of all multiples of `p ^ n` in `W(K)` and of all Teichmüller representatives of units that
passes to sums holds for all Witt vectors. -/
@[elab_as_elim]
theorem induction_on_teichmuller {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    {P : WittVector p K → Prop} (multiple : ∀ χ, P (p ^ n * χ))
    (unit : ∀ t : Kˣ, P (teichmuller p t.1)) (add : ∀ χ ψ, P χ → P ψ → P (χ + ψ)) (χ) : P χ := by
  -- The Witt vectors with the property form an additive monoid, which contains all `[t]`.
  let N : AddSubmonoid (WittVector p K) :=
    { carrier := {χ | P χ}
      zero_mem' := by simpa using multiple 0
      add_mem' := add _ _ }
  have teichmuller_mem (t : K) : teichmuller p t ∈ N := by
    obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t
    · simp
    · exact unit t
  -- Up to a multiple of `p ^ (n + 1)` the vector `χ` is a sum `∑ [tᵢ] p ^ i`.
  obtain ⟨ψ, eq⟩ := dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff χ n
  rw [eq_add_of_sub_eq eq, pow_succ, mul_assoc]
  exact add _ _ (multiple _) <| N.sum_mem fun (i : ℕ) _ => by
    simpa [mul_comm] using nsmul_mem (teichmuller_mem _) (p ^ i)

end WittVector
