import Greedy92

/-! Counting a selected block with key k+1 above the pre-existing level k. -/
open Module Submodule Finset RotationV13
namespace End92

variable {κ α V : Type*} [Fintype κ]
  [AddCommGroup V] [Module ℚ V]

/-- Splitting the selected rows at consecutive weak sublevels gives exactly the
multiplicity of the next key, including the transition from zero to one. -/
theorem selectedRankStep (A : α → V) (key : α → ℕ) (b : Basis κ ℚ V) (idx : κ → α)
    (hflag : ∀ k : ℕ, span ℚ (Set.range fun j : {i // key i ≤ k} => A j) =
      selectedSpan b (univ.filter fun j => key (idx j) ≤ k)) (k : ℕ) :
    finrank ℚ (span ℚ (Set.range fun j : {i // key i ≤ k} => A j)) +
      (univ.filter fun j => key (idx j) = k+1).card =
    finrank ℚ (span ℚ (Set.range fun j : {i // key i ≤ k+1} => A j)) := by
  classical
  rw [hflag, hflag, selected_rank, selected_rank]
  have split : (univ.filter fun j => key (idx j) ≤ k+1) =
      (univ.filter fun j => key (idx j) ≤ k) ∪ (univ.filter fun j => key (idx j) = k+1) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union]
    omega
  have dis : Disjoint (univ.filter fun j => key (idx j) ≤ k)
      (univ.filter fun j => key (idx j) = k+1) := by
    rw [disjoint_left]
    intro j hj hk
    have hle := (mem_filter.mp hj).2
    have heq := (mem_filter.mp hk).2
    omega
  rw [split, card_union_of_disjoint dis]

#print axioms selectedRankStep

end End92
