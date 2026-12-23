import Mathlib

/-!
# Lattice points in weighted simplices

This file compares the numbers of monomials of weighted degree at most `L` and at most `e * L`. Let
`t` variables have positive integer weights `w`; the exponent vectors of weight at most `L` are the
lattice points of a simplex. Dilating this simplex by a positive integer `e` multiplies their number
by at most `e ^ t` (`Finsupp.card_le_pow_mul_card_weight_le`), because a point of the large simplex
is determined by its remainder modulo `e` and by its quotient, which lies in the small simplex. The
bound is used for the dimension count in `New.WittVanishing.JetElimination.Eliminant`.
-/

open Finset in
/-- Let `s` consist of the exponent vectors of weight at most `e * L` that vanish on a set `S`, with
`t` variables outside it, and let `e > 0`. Then a share of at least `e ^ (-t)` of them has weight at
most `L`. -/
theorem Finsupp.card_le_pow_mul_card_weight_le {σ : Type*} [Finite σ] {w : σ → ℕ} {e L : ℕ}
    (he : 0 < e) {S : Set σ} {s : Finset (σ →₀ ℕ)}
    (mem : ∀ β, β ∈ s ↔ weight w β ≤ e * L ∧ ∀ v ∈ S, β v = 0) :
    #s ≤ e ^ Sᶜ.ncard * #{β ∈ s | weight w β ≤ L} := by
  -- Each point is `ρ + e • q`, with entries of `ρ` below `e` and `q` of weight at most `L`.
  classical
  let remainders := Sᶜ.toFinite.toFinset.finsupp fun _ ↦ range e
  have subset : s ⊆ image₂ (· + e • ·) remainders {β ∈ s | weight w β ≤ L} := fun β hβ ↦ by
    obtain ⟨le, zero⟩ := (mem β).1 hβ
    let ρ : σ →₀ ℕ := β.mapRange (· % e) e.zero_mod
    have divide : ρ + e • (β ⌊/⌋ e) = β := Finsupp.ext fun _ ↦ Nat.mod_add_div ..
    have small : weight w (β ⌊/⌋ e) ≤ L := by
      rw [← divide, map_add, map_nsmul] at le
      exact Nat.le_of_mul_le_mul_left (le_of_add_le_right le) he
    refine mem_image₂.2 ⟨ρ, ?_, _, ?_, divide⟩
    · simp +contextual [remainders, ρ, mem_finsupp_iff, subset_iff, not_imp_not, zero,
        Nat.mod_lt _ he]
    · simp +contextual [mem, small, small.trans (Nat.le_mul_of_pos_left L he), zero]
  simpa [remainders, Set.ncard_eq_toFinset_card _ Sᶜ.toFinite] using
    (card_le_card subset).trans (card_image₂_le ..)
