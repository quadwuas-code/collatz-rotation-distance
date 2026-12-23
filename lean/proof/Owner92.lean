import Core92
import Mathlib.Order.Interval.Finset.Nat

/-! Thresholds are indexed from zero. Threshold k corresponds to weight k+1.
    The half-open interval [v i, v i + L i) therefore gives exactly L i thresholds.
-/

namespace End92
open Finset

theorem exists_owner92 {a s n : ℕ} (P : Paths a s n) :
    ∃ owner : ℕ → Fin n,
      (∀ i, ((Finset.range (32*a)).filter fun k => owner k = i).card = P.L i) ∧
      (∀ k ∈ Finset.range (32*a),
        P.v (owner k) ≤ k ∧ k < P.v (owner k) + P.L (owner k)) := by
  let block (i : Fin n) := Finset.Ico (P.v i) (P.v i + P.L i)
  have sub (i : Fin n) : block i ⊆ range (32*a) := by
    intro k hk
    exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hk).2 (P.vtop i))
  have size (i : Fin n) : (block i).card = P.L i := by
    simp [block, Nat.card_Ico]
  have unique {i j : Fin n} {k : ℕ} (hi : k ∈ block i) (hj : k ∈ block j) :
      i = j := by
    obtain ⟨il, iu⟩ := mem_Ico.mp hi
    obtain ⟨jl, ju⟩ := mem_Ico.mp hj
    rcases lt_trichotomy i j with lt | eq | gt
    · have := P.vgap j i lt
      omega
    · exact eq
    · have := P.vgap i j gt
      omega
  have disjoint : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint block := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun _ hi hj => ne (unique hi hj)
  have full : univ.biUnion block = range (32*a) := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hk
      exact sub i hi
    · rw [card_range, card_biUnion disjoint]
      simp only [size, P.total, le_refl]
  have cover (k : ℕ) (hk : k ∈ range (32*a)) : ∃ i, k ∈ block i := by
    rw [← full] at hk
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hk
    exact ⟨i, hi⟩
  let owner (k : ℕ) : Fin n :=
    if hk : k ∈ range (32*a) then (cover k hk).choose else ⟨0, P.nn⟩
  have own (k : ℕ) (hk : k ∈ range (32*a)) : k ∈ block (owner k) := by
    dsimp only [owner]
    rw [dite_eq_left hk]
    exact (cover k hk).choose_spec
  refine ⟨owner, ?_, fun k hk => mem_Ico.mp (own k hk)⟩
  intro i
  have fiber : ((range (32*a)).filter fun k => owner k = i) = block i := by
    ext k
    rw [mem_filter]
    constructor
    · rintro ⟨hk, eq⟩
      rw [← eq]
      exact own k hk
    · intro hi
      exact ⟨sub i hi, unique (own k (sub i hi)) hi⟩
  rw [fiber, size]

end End92
