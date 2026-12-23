import V12Target

/-! Exact tests for phase choice and the necessity of least return. -/
namespace End92.V12
open Collatz

theorem standard_phases :
    iterate 3 1 = 1 ∧ iterate 3 4 = 4 ∧ iterate 3 2 = 2 ∧
    oddCount 1 3 = 1 ∧ oddCount 4 3 = 1 ∧ oddCount 2 3 = 1 ∧
    FirstOdd 4 0 2 ∧ FirstOdd 2 0 1 ∧ FirstOdd 1 0 0 ∧
    FirstOdd 4 (2+1) 2 := by
  unfold FirstOdd oddCount
  decide

private theorem repeats (r : ℕ) :
    iterate (3*r) 1 = 1 ∧ oddCount 1 (3*r) = r := by
  induction r with
  | zero => simp [iterate, oddCount]
  | succ r ih =>
    have hcount := ih.2
    have hstep : ∀ i, iterate (3 + i) 1 = iterate i 1 := by
      intro i
      rw [Nat.add_comm]
      rfl
    rw [Nat.mul_succ, Nat.add_comm]
    refine ⟨(hstep (3*r)).trans ih.1, ?_⟩
    have hbase := standard_phases.2.2.2.1
    simp only [oddCount, Finset.card_filter] at hcount hbase ⊢
    rw [Finset.sum_range_add, hbase]
    simp only [hstep]
    rw [hcount, Nat.add_comm]

private theorem standard_fee (i : ℕ) : fee 1 i = 2 := by
  have h4 : strip 4 = (2,1) := by
    rw [strip]
    simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, and_self, dite_true]
    rw [strip]
    simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, and_self, dite_true]
    rw [strip]
    simp
  have hinput : oddInput 1 i = 1 := by
    induction i with
    | zero => rw [oddInput, strip]; simp
    | succ i ih =>
      rw [oddInput, ih]
      change (strip 4).2 = 1
      rw [h4]
  unfold fee
  rw [hinput]
  change (strip 4).1 = 2
  rw [h4]

/-- Omitting the least-return condition permits arbitrary odd counts at
distance zero, even for the ordinary 1,4,2 orbit. -/
theorem no_bound_without_least (B : ℕ) :
    ∃ k j, 0 < k ∧ iterate k 1 = 1 ∧ 0 < j ∧ j < oddCount 1 k ∧
      ((Finset.range (oddCount 1 k)).filter fun i =>
        fee 1 i ≠ fee 1 ((i+j) % oddCount 1 k)).card = 0 ∧ B < oddCount 1 k ∧
        (∃ t, 0 < t ∧ t < k ∧ iterate t 1 = 1) := by
  obtain ⟨hr, hc⟩ := repeats (B+2)
  refine ⟨3*(B+2), 1, by omega, hr, by decide, ?_, ?_, ?_, 3, by decide, by omega,
    standard_phases.1⟩
  · omega
  · simp [standard_fee]
  · omega

#print axioms standard_phases
#print axioms no_bound_without_least
end End92.V12
