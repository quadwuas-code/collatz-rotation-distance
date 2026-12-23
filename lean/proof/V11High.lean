import V11Low
import High92
import V07Count

noncomputable section
open Module Submodule Finset RotationV13

namespace End92
variable {a s n : ℕ} (P : Paths a s n)
  {V : Type} [AddCommGroup V] [Module ℚ V] {κ : Type} [Fintype κ]

/-- Identify the count in the weighted basis with the rank increment,
including the last block whose true weight ties the endpoints. -/
theorem flag_count [FiniteDimensional ℚ V] {S : Finset ℕ} (A : Axis n S → V)
    (b : Basis κ ℚ V) (idx : κ → Axis n S)
    (hflag : ∀ k, flagLow P A k =
      selectedSpan b (univ.filter fun j => keyLabel P (idx j).1 ≤ k))
    (i : Fin n) (order : List ↥S) (cover : ∀ m, m ∈ order) :
    V11.keepCount (flagLow P A (P.v i)) (order.map (flagAxis A i)) =
      (univ.filter fun j => tagLabel (idx j).1 = some i).card := by
  have listed : {x | x ∈ order.map (flagAxis A i)} = Set.range (flagAxis A i) := by
    ext x
    simp [List.mem_map, cover, Set.mem_range]
  have eq := V11.keepCount_rank (flagLow P A (P.v i)) (order.map (flagAxis A i))
  rw [listed, ← flag_step P A i] at eq
  have step := selectedRankStep A (fun z => keyLabel P z.1) b idx hflag (P.v i)
  simp_rw [flags_key_tag P i] at step
  exact Nat.add_left_cancel (eq.trans step.symm)

variable {c R : ℕ} (F : Shifts a s c R (generators P))
  (q : Free n F.S →ₗ[ℚ] V)

def flagT : Submodule ℚ V :=
  span ℚ (Set.range fun z : Fin n × Bool × ↥F.I => q (rowT P F z.1 z.2.1 z.2.2))

def flagHigh (k : ℕ) : Submodule ℚ V :=
  span ℚ (Set.range fun z : {x : HighIdx n F.S F.I // k < highWeight P F x} =>
    q (highRow P F z.val))

/-- At a valid threshold every T row is present in the high flag. -/
theorem flagHigh_eq (k : ℕ) (hk : k < 32*a) :
    flagHigh P F q k = flagT P F q ⊔
      ⨆ j, ⨆ (_ : k + 1 ≤ P.v j), span ℚ
        (Set.range (flagAxis (fun z => q (ax92 F.S z)) j)) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨⟨⟨r | j, m⟩ | ⟨i,r,m⟩, hp⟩, rfl⟩
    · exact False.elim ((Nat.not_lt_zero k) hp)
    · apply Submodule.mem_sup_right
      have h : k + 1 ≤ P.v j := hp
      exact (le_iSup_of_le j (le_iSup_of_le h le_rfl) :
        span ℚ (Set.range (flagAxis (fun z => q (ax92 F.S z)) j)) ≤
          ⨆ l, ⨆ (_ : k + 1 ≤ P.v l), span ℚ
            (Set.range (flagAxis (fun z => q (ax92 F.S z)) l)))
            (subset_span ⟨m, rfl⟩)
    · apply Submodule.mem_sup_left
      exact subset_span ⟨(i,r,m), rfl⟩
  · apply sup_le
    · apply span_le.mpr
      rintro _ ⟨⟨i,r,m⟩, rfl⟩
      exact subset_span ⟨⟨.inr (i,r,m), hk⟩, rfl⟩
    · refine iSup_le fun j => iSup_le fun h => span_le.mpr ?_
      rintro _ ⟨m, rfl⟩
      exact subset_span ⟨⟨.inl (.inr j,m), h⟩, rfl⟩

end End92
