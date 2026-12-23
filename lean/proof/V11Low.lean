import Geo92
import Joined
noncomputable section
open Module Submodule Finset RotationV13
namespace End92

variable {a s n : ℕ} (P : Paths a s n)

theorem flags_v_strict : StrictAnti P.v := by
  intro i j hij
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (P.Lpos j)) (P.vgap j i hij)

theorem flags_key_tag (i : Fin n) (l : Label n) :
    keyLabel P l = P.v i + 1 ↔ tagLabel l = some i := by
  cases l with
  | inl r => simp [keyLabel, tagLabel]
  | inr j =>
    simp only [keyLabel, tagLabel, Nat.add_right_cancel_iff, Option.some.injEq]
    exact (flags_v_strict P).injective.eq_iff

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {S : Finset ℕ} (A : Axis n S → V)

def flagAxis (j : Fin n) (x : S) : V := A (.inr j, x)
def flagEndpoints : Submodule ℚ V :=
  span ℚ (Set.range fun z : Bool × ↥S => A (.inl z.1, z.2))
def flagLow (k : ℕ) : Submodule ℚ V :=
  span ℚ (Set.range fun z : {x : Axis n S // keyLabel P x.1 ≤ k} => A z.val)

/-- Use key 0 on both endpoints, v_j + 1 on block j. -/
theorem flagLow_eq (k : ℕ) :
    flagLow P A k = flagEndpoints A ⊔
      ⨆ j, ⨆ (_ : P.v j < k), span ℚ (Set.range (flagAxis A j)) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨⟨⟨r | j, m⟩, hp⟩, rfl⟩
    · apply Submodule.mem_sup_left
      exact subset_span ⟨(r, m), rfl⟩
    · apply Submodule.mem_sup_right
      have h : P.v j < k := hp
      exact (le_iSup_of_le j (le_iSup_of_le h le_rfl) :
        span ℚ (Set.range (flagAxis A j)) ≤
          ⨆ l, ⨆ (_ : P.v l < k), span ℚ (Set.range (flagAxis A l)))
            (subset_span ⟨m, rfl⟩)
  · apply sup_le
    · apply span_le.mpr
      rintro _ ⟨⟨r, m⟩, rfl⟩
      exact subset_span ⟨⟨(.inl r, m), Nat.zero_le _⟩, rfl⟩
    · refine iSup_le fun j => iSup_le fun h => span_le.mpr ?_
      rintro _ ⟨m, rfl⟩
      exact subset_span ⟨⟨(.inr j, m), h⟩, rfl⟩

theorem flag_before (i : Fin n) :
    flagLow P A (P.v i) = flagEndpoints A ⊔
      ⨆ j, ⨆ (_ : i < j), span ℚ (Set.range (flagAxis A j)) := by
  rw [flagLow_eq]
  simp_rw [(flags_v_strict P).lt_iff_gt]

theorem flag_step (i : Fin n) :
    flagLow P A (P.v i + 1) =
      flagLow P A (P.v i) ⊔ span ℚ (Set.range (flagAxis A i)) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨⟨⟨r | j, m⟩, hp⟩, rfl⟩
    · apply Submodule.mem_sup_left
      exact subset_span ⟨⟨(.inl r, m), Nat.zero_le _⟩, rfl⟩
    · change P.v j + 1 ≤ P.v i + 1 at hp
      rcases lt_or_eq_of_le (Nat.le_of_succ_le_succ hp) with h | h
      · apply Submodule.mem_sup_left
        exact subset_span ⟨⟨(.inr j, m), h⟩, rfl⟩
      · have he := (flags_v_strict P).injective h
        subst j
        apply Submodule.mem_sup_right
        exact subset_span ⟨m, rfl⟩
  · apply sup_le
    · apply span_le.mpr
      rintro _ ⟨⟨z, h⟩, rfl⟩
      exact subset_span ⟨⟨z, h.trans (Nat.le_succ _)⟩, rfl⟩
    · apply span_le.mpr
      rintro _ ⟨m, rfl⟩
      exact subset_span ⟨⟨(.inr i, m), le_rfl⟩, rfl⟩

variable {κ : Type} [Fintype κ] (b : Basis κ ℚ V) (idx : κ → Axis n S)

omit [Fintype κ] in
theorem flag_axes_span (hb : ∀ j, b j = A (idx j)) :
    flagEndpoints A ⊔ (⨆ j, span ℚ (Set.range (flagAxis A j))) = ⊤ := by
  apply top_unique
  rw [← b.span_eq]
  apply span_le.mpr
  rintro _ ⟨j, rfl⟩
  rw [hb]
  rcases idx j with ⟨r | i, m⟩
  · apply Submodule.mem_sup_left
    exact subset_span ⟨(r, m), rfl⟩
  · apply Submodule.mem_sup_right
    exact (le_iSup (fun i => span ℚ (Set.range (flagAxis A i))) i)
      (subset_span ⟨m, rfl⟩)

theorem flag_selected_low
    (hflag : ∀ k, flagLow P A k =
      selectedSpan b (univ.filter fun j => keyLabel P (idx j).1 ≤ k)) (k : ℕ) :
    flagLow P A (k+1) =
      selectedSpan b (univ.filter fun j => ¬ k < wtLabel P (idx j).1) := by
  rw [hflag]
  congr 1
  ext j
  rw [mem_filter, mem_filter]
  cases (idx j).1 <;> simp [keyLabel, wtLabel]

end End92
