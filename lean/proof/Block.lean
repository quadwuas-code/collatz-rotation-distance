import Threshold

/-!
Application of the rank theorem to a block of ordered axes and finite sums.
The count is obtained by scanning the axes after the endpoints and later blocks.
-/

open Module Submodule

namespace V11

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

open Classical in
/-- Count rows that increase the current span. This does not assign a
contribution to an already dependent row. -/
noncomputable def keepCount (U : Submodule ℚ V) : List V → ℕ
  | [] => 0
  | x :: xs => (if x ∈ U then 0 else 1) + keepCount (U ⊔ span ℚ {x}) xs

variable [FiniteDimensional ℚ V]

/-- The greedy count is exactly the increase in the dimension of the span. -/
theorem keepCount_rank (U : Submodule ℚ V) (xs : List V) :
    finrank ℚ U + keepCount U xs =
      finrank ℚ (U ⊔ span ℚ {x | x ∈ xs} : Submodule ℚ V) := by
  classical
  induction xs generalizing U with
  | nil =>
    have emp : {x | x ∈ ([] : List V)} = (∅ : Set V) := by
      ext
      simp
    rw [keepCount, emp, span_empty, sup_bot_eq, Nat.add_zero]
  | cons x xs ih =>
    have seteq : {v | v ∈ x :: xs} = ({x} : Set V) ∪ {v | v ∈ xs} := by
      ext
      simp
    rw [keepCount, seteq, span_union, ← sup_assoc, ← Nat.add_assoc]
    have step : finrank ℚ U + (if x ∈ U then 0 else 1) =
        finrank ℚ (U ⊔ span ℚ {x} : Submodule ℚ V) := by
      by_cases hx : x ∈ U
      · have hle : span ℚ {x} ≤ U := by
          apply span_le.mpr
          simpa using hx
        rw [ite_eq_left hx, sup_eq_left.mpr hle, Nat.add_zero]
      · rw [ite_eq_right hx, finrank_sup_span_singleton hx]
    rw [step]
    exact ih _

variable {S I J : Type*} [Fintype S] [Fintype I] [Fintype J] [LinearOrder J]

/-- The weighted threshold, with rows written as finite sums. Endpoint
contributions are in E. All T for this block are in the full T-span F.
The entries of term are already signed and scaled. validTerm says each is
in its corresponding block span. At the current index both paths use the
same nonzero coefficient and translated axis. -/
theorem block_threshold
    (axis : J → S → V) (E F : Submodule ℚ V)
    (v : J → ℕ) (i : J) (L t : ℕ)
    (anti : Antitone v) (gap : ∀ j, j < i → v i + L ≤ v j)
    (lower : v i < t) (upper : t ≤ v i + L)
    (Low High U : Submodule ℚ V)
    (hLow : Low = E ⊔ ⨆ j, ⨆ (_ : v j < t), span ℚ (Set.range (axis j)))
    (hHigh : High = F ⊔ ⨆ j, ⨆ (_ : t ≤ v j), span ℚ (Set.range (axis j)))
    (hU : U = E ⊔ ⨆ j, ⨆ (_ : i < j), span ℚ (Set.range (axis j)))
    (f : I → S) (hf : Function.Injective f)
    (c : I → ℚ) (hc : ∀ m, c m ≠ 0)
    (term : Bool → I → J → V)
    (validTerm : ∀ r m j, term r m j ∈ span ℚ (Set.range (axis j)))
    (shared : ∀ r m, term r m i = c m • axis i (f m))
    (Z W T : Bool → I → V)
    (endpoint : ∀ r m, Z r m ∈ E)
    (partialSum : ∀ r m, W r m =
      Z r m + (∑ j ∈ Finset.univ.filter (i < ·), term r m j) + term r m i)
    (fullSum : ∀ r m, T r m =
      W r m + ∑ j ∈ Finset.univ.filter (· < i), term r m j)
    (fullMem : ∀ r m, T r m ∈ F)
    (indep : LinearIndependent ℚ (fun m => W false m - W true m))
    (density : 99 * Fintype.card S ≤ 100 * Fintype.card I)
    (order : List S) (cover : ∀ s, s ∈ order) :
    98 * Fintype.card S + 100 * keepCount U (order.map (axis i)) ≤
      100 * finrank ℚ (Low ⊓ High : Submodule ℚ V) := by
  have blockU : ∀ j, i < j → span ℚ (Set.range (axis j)) ≤ U := by
    intro j hj
    rw [hU]
    exact le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
  have blockLow : ∀ j, i ≤ j → span ℚ (Set.range (axis j)) ≤ Low := by
    intro j hj
    have h := lt_of_le_of_lt (anti hj) lower
    rw [hLow]
    exact le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le h le_rfl))
  have decomposition : Low = U ⊔ span ℚ (Set.range (axis i)) := by
    apply le_antisymm
    · rw [hLow]
      apply sup_le
      · exact le_sup_of_le_left (by rw [hU]; exact le_sup_left)
      refine iSup_le fun j => iSup_le fun hj => ?_
      rcases lt_trichotomy j i with h | h | h
      · exact False.elim ((not_lt_of_ge (upper.trans (gap j h))) hj)
      · subst j
        exact le_sup_right
      · exact le_sup_of_le_left (blockU j h)
    · apply sup_le _ (blockLow i le_rfl)
      rw [hU]
      apply sup_le
      · rw [hLow]
        exact le_sup_left
      exact iSup_le fun j => iSup_le fun hj => blockLow j hj.le
  refine threshold_98 Low High U (axis i) decomposition f hf c hc W T
    ?_ ?_ ?_ indep density _ ?_
  · intro r m
    rw [partialSum, shared, add_sub_cancel_right]
    apply U.add_mem
    · exact (show E ≤ U by rw [hU]; exact le_sup_left) (endpoint r m)
    apply U.sum_mem
    intro j hj
    exact blockU j (Finset.mem_filter.mp hj).2 (validTerm r m j)
  · intro r m
    exact (show F ≤ High by rw [hHigh]; exact le_sup_left) (fullMem r m)
  · intro r m
    rw [fullSum, add_sub_cancel_left]
    apply High.sum_mem
    intro j hj
    have h := upper.trans (gap j (Finset.mem_filter.mp hj).2)
    have hle : span ℚ (Set.range (axis j)) ≤ High := by
      rw [hHigh]
      exact le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le h le_rfl))
    exact hle (validTerm r m j)
  · have listed : {x | x ∈ order.map (axis i)} = Set.range (axis i) := by
      ext x
      simp [List.mem_map, cover, Set.mem_range]
    rw [keepCount_rank, listed, decomposition]

#print axioms keepCount
#print axioms keepCount_rank
#print axioms block_threshold

end V11
