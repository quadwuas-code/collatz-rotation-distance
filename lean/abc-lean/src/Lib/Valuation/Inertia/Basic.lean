import Lib.Valuation.AbsoluteValue.Basic
import Lib.Valuation.Extension.Basic

/-!
# The inertia group of a valuation ring

This file defines inertia and Frobenius elements for an arbitrary valuation ring `O` of a field `Ω`,
on which a group `G` acts. Valuations are multiplicative, and congruences are modulo the maximal
ideal of `O`: `x ≡ y` means `O.valuation (x - y) < 1`.

If two embeddings `φ, ψ : K → Ω` satisfy `φ x ≡ (ψ x) ^ q` whenever `ψ x ∈ O`, with `q ≠ 0`, they
induce the same valuation ring on `K` (`map_mem_iff_of_valuation_sub_pow_lt_one`), because a
valuation ring is maximal for domination. So the `σ ∈ G` with `σ • x ≡ x ^ p` on `O` (`IsFrobenius`)
preserve `O`, and for `p = 1` they form a group, `inertia`. The Galois theory of valuation rings
in `Lib.Valuation.Inertia.Lift` and `Lib.Valuation.Inertia.Field` builds on this.

Reference: Zariski, Samuel, Commutative Algebra II, 1960, ch. VI; Gabber, Ramero, Almost Ring
Theory, 2003, 6.2.3.
-/

namespace ValuationSubring

variable {K Ω G : Type*} [Field K] [Field Ω] [Group G] [MulSemiringAction G Ω]
  (O : ValuationSubring Ω)

/-- A local map from a valuation ring to a field has the same value at two elements if and only if
their difference has valuation less than `1`. -/
theorem map_eq_iff_valuation_sub_lt_one (π : O →+* K) [IsLocalHom π] {a b : O} :
    π a = π b ↔ O.valuation (a - b : Ω) < 1 := by
  simpa [sub_eq_zero] using (map_mem_nonunits_iff π (a - b)).trans (O.valuation_lt_one_iff _)

/-- Two elements of a valuation ring have the same residue if and only if their difference has
valuation less than `1`. -/
theorem residue_eq_iff_valuation_sub_lt_one {a b : O} :
    IsLocalRing.residue O a = IsLocalRing.residue O b ↔ O.valuation (a - b : Ω) < 1 :=
  O.map_eq_iff_valuation_sub_lt_one _

/-- If the prime `p` lies in the maximal ideal of `O`, the residue field has characteristic `p`. -/
theorem charP_residueField {p : ℕ} (hp : p.Prime) (lt : O.valuation p < 1) :
    CharP (IsLocalRing.ResidueField O) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 <| by
    simpa using (O.residue_eq_zero_iff_valuation_lt_one p).2 lt

variable {O}

/-! ### Congruent embeddings -/

/-- If `φ x ≡ (ψ x) ^ q` whenever `ψ x ∈ O`, where `q ≠ 0`, then the embeddings `φ` and `ψ` induce
the same valuation ring on `K`. -/
theorem map_mem_iff_of_valuation_sub_pow_lt_one {φ ψ : K →+* Ω} {q : ℕ} (hq : q ≠ 0)
    (congruent : ∀ x, ψ x ∈ O → O.valuation (φ x - ψ x ^ q) < 1) (x : K) :
    φ x ∈ O ↔ ψ x ∈ O := by
  -- The ring with the larger maximal ideal is the smaller one.
  have le : O.comap φ ≤ O.comap ψ := nonunits_le_nonunits.1 fun y hy ↦ by
    rw [mem_nonunits_iff, valuation_comap_lt_one_iff] at hy ⊢
    have pow_lt : O.valuation (ψ y ^ q) < 1 := by simpa using pow_lt_one₀ zero_le hy hq
    simpa using O.valuation.map_add_lt (congruent y (O.mem_of_valuation_le_one _ hy.le)) pow_lt
  refine ⟨@le x, fun hx ↦ ?_⟩
  simpa using O.add_mem _ _ (O.mem_of_valuation_le_one _ (congruent x hx).le) (pow_mem hx q)

/-! ### Frobenius elements -/

variable (O) in
/-- The member `σ` of `G` is a Frobenius element at `O`: `σ • a ≡ a ^ p` modulo the maximal ideal
for all `a ∈ O`. Here `p` is any natural number, not only the size of a residue field. -/
def IsFrobenius (p : ℕ) (σ : G) : Prop := ∀ a ∈ O, O.valuation (σ • a - a ^ p) < 1

open MulAction Pointwise

variable {p q : ℕ} {σ ρ ψ : G}

namespace IsFrobenius

variable [NeZero p] (hσ : O.IsFrobenius p σ)
include hσ

/-- A Frobenius element at `O` preserves `O`. -/
theorem smul_mem_iff (a : Ω) : σ • a ∈ O ↔ a ∈ O :=
  map_mem_iff_of_valuation_sub_pow_lt_one (φ := MulSemiringAction.toRingHom G Ω σ) (ψ := .id Ω)
    (NeZero.ne p) hσ a

theorem mem_stabilizer : σ ∈ stabilizer G (O : Set Ω) := mem_stabilizer_set.2 hσ.smul_mem_iff

omit [NeZero p] in
/-- The exponents of Frobenius elements multiply under composition. -/
theorem mul [NeZero q] (hρ : O.IsFrobenius q ρ) : O.IsFrobenius (q * p) (σ * ρ) := fun a ha ↦ by
  have power : O.valuation ((ρ • a) ^ p - (a ^ q) ^ p) < 1 :=
    O.valuation.map_pow_sub_pow_lt (hρ a ha) (O.valuation_le_one ⟨_, pow_mem ha q⟩) p
  simpa [mul_smul, pow_mul] using O.valuation.map_add_lt (hσ _ ((hρ.smul_mem_iff a).2 ha)) power

theorem pow (m : ℕ) : O.IsFrobenius (p ^ m) (σ ^ m) := by
  induction m with
  | zero => simp [IsFrobenius]
  | succ m ih => simpa only [pow_succ' p, pow_succ σ] using ih.mul hσ

omit [NeZero p] in
/-- Frobenius elements pull back: if the embedding `f` carries the action of `τ` to that of the
Frobenius element `σ` at `O`, then `τ` is a Frobenius element at the preimage of `O`. -/
theorem comap {H : Type*} [Group H] [MulSemiringAction H K] {τ : H} {f : K →+* Ω}
    (equivariant : ∀ a, f (τ • a) = σ • f a) : (O.comap f).IsFrobenius p τ := fun a ha ↦
  (O.valuation_comap_lt_one_iff f).2 (by simpa [equivariant] using hσ (f a) ha)

end IsFrobenius

/-! ### Inertia -/

/-- The inertia group of `O` in `G`: the `σ` with `σ • x ≡ x` modulo the maximal ideal for all
`x ∈ O`. These are the elements that preserve `O` and act trivially on its residue field, the
Frobenius elements of exponent one. -/
def inertia (O : ValuationSubring Ω) (G : Type*) [Group G] [MulSemiringAction G Ω] :
    Subgroup G :=
  .ofDiv {σ | ∀ x ∈ O, O.valuation (σ • x - x) < 1} ⟨1, by simp⟩ fun σ hσ ρ hρ x hx ↦ by
    -- Both `σ ρ⁻¹ • x` and `x` are congruent to `ρ⁻¹ • x`, which lies in `O`.
    have frobenius : O.IsFrobenius 1 ρ := by simpa [IsFrobenius] using hρ
    have mem : ρ⁻¹ • x ∈ O := (frobenius.smul_mem_iff _).1 (by simpa)
    simpa [mul_smul] using O.valuation.map_sub_lt (hσ _ mem) (hρ _ mem)

theorem isFrobenius_one_iff : O.IsFrobenius 1 σ ↔ σ ∈ O.inertia G :=
  forall₂_congr fun a _ ↦ by rw [pow_one]

/-- An element of the inertia group of `O` preserves `O`. -/
theorem smul_mem_iff_of_mem_inertia (hσ : σ ∈ O.inertia G) {x : Ω} : σ • x ∈ O ↔ x ∈ O :=
  (isFrobenius_one_iff.2 hσ).smul_mem_iff x

/-- The inertia group lies in the decomposition group. -/
theorem inertia_le_stabilizer : O.inertia G ≤ stabilizer G (O : Set Ω) :=
  fun _ hσ ↦ (isFrobenius_one_iff.2 hσ).mem_stabilizer

/-- The inertia group is normal in the stabiliser of `O`. -/
theorem conj_mem_inertia (hσ : σ ∈ O.inertia G) (hψ : ψ ∈ stabilizer G (O : Set Ω)) :
    ψ⁻¹ * σ * ψ ∈ O.inertia G := by
  -- The automorphism `ψ` pulls `O` back to `O`, and carries the action of `ψ⁻¹ σ ψ` to that of `σ`.
  have same : O.comap (MulSemiringAction.toRingHom G Ω ψ) = O :=
    SetLike.ext (mem_stabilizer_set.1 hψ)
  rw [← isFrobenius_one_iff, ← same]
  exact (isFrobenius_one_iff.2 hσ).comap (by simp [mul_smul])

end ValuationSubring
