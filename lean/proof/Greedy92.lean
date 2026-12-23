import Saving

/-!
Greedy flags for DYADIC §3, including repeated and zero vectors.
For the increasing flag one can give endpoints key zero and block i key vᵢ+1.
The cut at zero then isolates the endpoints even if the last block has vᵢ=0.
For the decreasing flag use the original weights.
-/

open Module Submodule Finset RotationV13
namespace End92

variable {α V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Extend an indexed independent family one weight level at a time. Every
downward closed collection of levels retains its original span. -/
private theorem greedyLevels (v : α → V) (w : α → ℕ) (n : ℕ) :
    ∃ s : Set α, s ⊆ {i | w i < n} ∧ LinearIndepOn ℚ v s ∧
      ∀ p : α → Prop, (∀ i j, w i ≤ w j → p j → p i) →
        ∀ i, w i < n → p i → v i ∈ span ℚ (v '' {j | j ∈ s ∧ p j}) := by
  induction n with
  | zero =>
    refine ⟨∅, Set.empty_subset _, linearIndepOn_empty ℚ v, ?_⟩
    intro p hp i hi
    exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    obtain ⟨s, hs, hind, preserved⟩ := ih
    have incl : s ⊆ {i | w i < n + 1} := fun i hi => Nat.lt_succ_of_lt (hs hi)
    obtain ⟨t, ht, hst, hspan, htind⟩ := exists_linearIndepOn_extension hind incl
    refine ⟨t, ht, htind, ?_⟩
    intro p hp i hi hpi
    by_cases old : w i < n
    · exact span_mono (Set.image_mono (show {j | j ∈ s ∧ p j} ⊆ {j | j ∈ t ∧ p j}
        from fun _ hj => ⟨hst hj.1, hj.2⟩)) (preserved p hp i old hpi)
    · have sub : t ⊆ {j | j ∈ t ∧ p j} := by
        intro j hj
        have hjn : w j < n + 1 := ht hj
        exact ⟨hj, hp j i (by omega) hpi⟩
      exact span_mono (Set.image_mono sub) (hspan ⟨i, hi, rfl⟩)

variable [Fintype α]

/-- A basis selected from indexed rows that respects every lower set of keys. -/
theorem greedyFlag (v : α → V) (w : α → ℕ) (hs : span ℚ (Set.range v) = ⊤) :
    ∃ (b : Basis (Fin (finrank ℚ V)) ℚ V) (idx : Fin (finrank ℚ V) → α),
      Function.Injective idx ∧ (∀ j, b j = v (idx j)) ∧
        ∀ (p : α → Prop) [DecidablePred p], (∀ i j, w i ≤ w j → p j → p i) →
          span ℚ (Set.range fun j : {i // p i} => v j) =
            selectedSpan b (univ.filter fun j => p (idx j)) := by
  classical
  have bound (i : α) : w i < univ.sup w + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := w) (mem_univ i))
  obtain ⟨s, _, hind, preserved⟩ := greedyLevels v w (univ.sup w + 1)
  have top : ⊤ ≤ span ℚ (Set.range fun j : s => v j) := by
    rw [← hs]
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply span_mono _ (preserved (fun _ => True) (by simp) i (bound i) trivial)
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj.1⟩, rfl⟩
  let b₀ : Basis s ℚ V := Basis.mk hind.linearIndependent top
  let e : s ≃ Fin (finrank ℚ V) := Fintype.equivFinOfCardEq (finrank_eq_card_basis b₀).symm
  let idx := fun i => (e.symm i).val
  let b := b₀.reindex e
  have row (j) : b j = v (idx j) := by
    unfold b
    rw [Basis.reindex_apply]
    exact Basis.mk_apply _ _ _
  refine ⟨b, idx, Subtype.val_injective.comp e.symm.injective, row, ?_⟩
  intro p inst hp
  unfold selectedSpan
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply span_mono _ (preserved p hp i.val (bound _) i.property)
    rintro _ ⟨j, hj, rfl⟩
    let t : s := ⟨j, hj.1⟩
    have back : idx (e t) = j := by simp [idx, t]
    have mem : e t ∈ univ.filter (fun k => p (idx k)) :=
      mem_filter.mpr ⟨mem_univ _, back.symm ▸ hj.2⟩
    exact ⟨⟨e t, mem⟩, (row (e t)).trans (congrArg v back)⟩
  · apply span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨idx j, (mem_filter.mp j.property).2⟩, (row j).symm⟩

/-- The low basis recovers every weak sublevel span. -/
theorem greedyLow (v : α → V) (w : α → ℕ) (hs : span ℚ (Set.range v) = ⊤) :
    ∃ (b : Basis (Fin (finrank ℚ V)) ℚ V) (idx : Fin (finrank ℚ V) → α),
      Function.Injective idx ∧ (∀ j, b j = v (idx j)) ∧
        ∀ k : ℕ, span ℚ (Set.range fun j : {i // w i ≤ k} => v j) =
          selectedSpan b (univ.filter fun j => w (idx j) ≤ k) := by
  obtain ⟨b, idx, hinj, hrow, hflag⟩ := greedyFlag v w hs
  exact ⟨b, idx, hinj, hrow, fun k =>
    hflag (fun i => w i ≤ k) (fun _ _ hij hj => hij.trans hj)⟩

/-- The high basis recovers every strict superlevel span. The reverse key uses
a common upper bound so subtraction discards no levels. -/
theorem greedyHigh (v : α → V) (w : α → ℕ) (hs : span ℚ (Set.range v) = ⊤) :
    ∃ (b : Basis (Fin (finrank ℚ V)) ℚ V) (idx : Fin (finrank ℚ V) → α),
      Function.Injective idx ∧ (∀ j, b j = v (idx j)) ∧
        ∀ k : ℕ, span ℚ (Set.range fun j : {i // k < w i} => v j) =
          selectedSpan b (univ.filter fun j => k < w (idx j)) := by
  have bound (i : α) : w i ≤ univ.sup w := Finset.le_sup (f := w) (mem_univ i)
  obtain ⟨b, idx, hinj, hrow, hflag⟩ := greedyFlag v (fun i => univ.sup w - w i) hs
  refine ⟨b, idx, hinj, hrow, ?_⟩
  intro k
  apply hflag (fun i => k < w i)
  intro i j hij hj
  have := bound j
  omega

#print axioms greedyFlag
#print axioms greedyLow
#print axioms greedyHigh

end End92

