import Lib.CommAlg.IntegralExtension.Basic
import Lib.Valuation.IntegralClosure.Basic
import Lib.Valuation.LocalAt
import Lib.Valuation.Place.Chevalley
import Lib.Valuation.ZariskiRiemann.Compact

/-!
# Krull's theorem

This file proves that a normal Noetherian domain `B`, with fraction field `K`, is the intersection
of those of its local rings that are valuation rings. For a valuation ring `O ⊇ B` of `K`,
`localAt B O` is the localisation of `B` at the centre of `O`, the prime of the elements of `B` that
are not units of `O`.

Every `x ∈ K` outside `B` lies outside a valuation ring `O` that is equal to `localAt B O`
(`FunctionField.exists_coe_localAt_eq_and_notMem`). The centre of `O` is a prime that is minimal
over the ideal of the denominators of `x`. The theorem lets one test regularity on a normal variety
at discrete valuations (`Lib.Valuation.Divisorial.Krull`).

Reference: Matsumura, Commutative Ring Theory, 1986, Theorem 11.5 (Krull).
-/

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K] {x : K}

/-- **Krull's theorem.** Let `B` be a normal Noetherian domain with fraction field `K`. Every
`x ∈ K` outside `B` lies outside some valuation ring `O` of `K` that is the localisation of `B` at
the centre of `O`. -/
theorem FunctionField.exists_coe_localAt_eq_and_notMem {B : Subalgebra k K} [IsFractionRing B K]
    [IsIntegrallyClosed B] [IsNoetherianRing B] (hx : x ∉ B) :
    ∃ O : ValuationSubring K, (localAt B O : Set K) = O ∧ x ∉ O := by
  -- A prime that is minimal over the ideal `D x` of the denominators of `x` is itself the ideal
  -- `D g` of the denominators of some `g`. It is the centre of some `O`.
  let D (y : K) : Ideal B := (1 : Submodule B K).colon {y}
  have mem_D {s y} : s ∈ D y ↔ s * y ∈ B := by
    simp [D, Submodule.mem_colon_singleton, Subalgebra.smul_def]
  obtain ⟨P, minimal⟩ := (D x).nonempty_minimalPrimes (by simpa [Ideal.ne_top_iff_one, mem_D])
  obtain ⟨g, rfl : P = D g⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes minimal
  have := minimal.isPrime
  obtain ⟨O, subset, eq⟩ := exists_eq_centre (D g)
  have clears {s} (hs : s ∈ B) : s * g ∈ B ↔ O.valuation s < 1 := by
    rw [← mem_centre subset (a := ⟨s, hs⟩), ← eq, mem_D]
  -- No `y ∈ O` has all its denominators in the centre. Otherwise `g` would map the nonzero finitely
  -- generated ideal `D y` into itself, so it would be integral over `B` and lie in `B`.
  have not_le (y) (hy : y ∈ O) : ¬D y ≤ D g := fun inside ↦ by
    let J := Submodule.map (Algebra.linearMap B K) (D y)
    have stable : ∀ s ∈ J, g • s ∈ J := by
      rintro _ ⟨s, hs, rfl⟩
      -- Both `s` and `s y` lie in the centre, so they may be multiplied by `g`.
      have mem : s * g ∈ B := mem_D.1 (inside hs)
      have mul_lt : O.valuation (s * y) < 1 :=
        mul_comm y _ ▸ O.valuation_mul_lt_one hy ((clears s.2).1 mem)
      have mul_mem : s * y * g ∈ B := (clears (mem_D.1 hs)).2 mul_lt
      exact ⟨⟨s * g, mem⟩, mem_D.2 (by rwa [mul_right_comm] at mul_mem), mul_comm ..⟩
    obtain ⟨⟨s, ne⟩, b, eq : b.1 = s * y⟩ :=
      IsLocalization.exists_integer_multiple (nonZeroDivisors B) y
    have integral : IsIntegral B g := isIntegral_of_smul_mem_submodule J
      (J.ne_bot_iff.2 ⟨s, ⟨s, mem_D.2 (eq ▸ b.2), rfl⟩, by simpa using ne⟩)
      (Submodule.FG.map _ (IsNoetherian.noetherian (D y))) g stable
    obtain ⟨b, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral integral
    simpa using clears B.one_mem
  -- So `x ∉ O`, and each `y ∈ O` has a denominator `s` that is a unit of `O`.
  refine ⟨O, (dominates_localAt subset).subset.antisymm fun y hy ↦ ?_, (not_le x · minimal.le)⟩
  obtain ⟨s, hs : s ∈ D y, off : s ∉ D g⟩ := Set.not_subset.1 (not_le y hy)
  exact ⟨s, s.2, (notMem_centre subset).1 (mt (eq.ge ·) off), mem_D.1 hs⟩
