import Mathlib

/-!
# Minimal elements of compact sets

This file provides minimal elements by compactness. Let `α` be a topological space with a preorder
in which every set `{x | x ≤ a}` is closed. Then each element of a compact subset lies above a
minimal element of that subset (`IsCompact.exists_le_minimal`). This follows from Zorn's lemma,
since compactness gives each chain a lower bound. It is used for the choice of minimal
objects in `New.Model` and `New.Seed.Tensor.Duality`.
-/

/-- In a preorder whose sets `Set.Iic a` are closed, each element of a compact set `s` lies above a
**minimal element** of `s`. -/
theorem IsCompact.exists_le_minimal {α : Type*} [TopologicalSpace α] [Preorder α]
    [ClosedIicTopology α] {s : Set α} (hs : IsCompact s) {x : α} (hx : x ∈ s) :
    ∃ m ≤ x, Minimal (· ∈ s) m := by
  -- By Zorn's lemma it is enough to bound a chain below. The parts of `s` below the elements of a
  -- chain are nested nonempty compact sets, so they have a common point.
  refine zorn_ge_nonempty₀ s (fun c subset chain y hy => ?_) x hx
  have : Nonempty c := ⟨⟨y, hy⟩⟩
  have directed : Directed (· ≥ ·) fun x : c => x.1 := chain.directedOn.directed_val
  obtain ⟨b, hb, le⟩ := hs.inter_iInter_nonempty (fun x : c => Set.Iic x.1) (fun _ => isClosed_Iic)
    fun u => (directed.finset_le u).elim fun b le => ⟨b.1, subset b.2, Set.mem_iInter₂.2 le⟩
  exact ⟨b, hb, fun x hx => Set.mem_iInter.1 le ⟨x, hx⟩⟩
