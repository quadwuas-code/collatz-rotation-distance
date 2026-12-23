import High92
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Both candidate lists span every quotient of the free axes. An injective
selector of axis indices charges at most one row per label and shift. -/
open Module Submodule Finset
namespace End92

theorem span_axes92 (S : Finset ℕ) (n : ℕ) (N : Submodule ℚ (Free n S)) :
    span ℚ (Set.range fun z : Axis n S => N.mkQ (ax92 S z)) = ⊤ := by
  have coords : @ax92 n S = ⇑(Pi.basisFun ℚ (Axis n S)) := by
    funext z
    exact (Pi.basisFun_apply ℚ (Axis n S) z).symm
  change span ℚ (Set.range (N.mkQ ∘ @ax92 n S)) = ⊤
  rw [Set.range_comp, ← map_span, coords, Basis.span_eq, Submodule.map_top, range_mkQ]

theorem span_high92 {a s n c R : ℕ} (P : Paths a s n) (F : Shifts a s c R (generators P))
    (N : Submodule ℚ (Free n F.S)) :
    span ℚ (Set.range fun z : HighIdx n F.S F.I => N.mkQ (highRow P F z)) = ⊤ := by
  apply top_unique
  rw [← span_axes92 F.S n N]
  apply span_mono
  rintro _ ⟨z, rfl⟩
  exact ⟨.inl z, rfl⟩

theorem charge_cards92 {d n : ℕ} {S : Finset ℕ} (idx : Fin d → Axis n S)
    (hinj : Function.Injective idx) :
    ((univ.filter fun j => tagLabel (idx j).1 = none).card ≤ 2 * S.card) ∧
    (∀ i : Fin n, (univ.filter fun j => tagLabel (idx j).1 = some i).card ≤ S.card) := by
  constructor
  · let ends := (univ : Finset (Bool × ↥S)).image (fun z => ((.inl z.1, z.2) : Axis n S))
    apply le_trans (b := ends.card)
    · apply card_le_card_of_injOn idx _ hinj.injOn
      intro j hj
      have hz := (mem_filter.mp hj).2
      rcases he : idx j with ⟨r | i, m⟩
      · exact mem_image.mpr ⟨(r, m), mem_univ _, rfl⟩
      · simp [he, tagLabel] at hz
    · unfold ends
      exact card_image_le.trans (by simp [Fintype.card_prod])
  · intro i
    let block := (univ : Finset ↥S).image (fun m => ((.inr i, m) : Axis n S))
    apply le_trans (b := block.card)
    · apply card_le_card_of_injOn idx _ hinj.injOn
      intro j hj
      have hz := (mem_filter.mp hj).2
      rcases he : idx j with ⟨r | l, m⟩
      · simp [he, tagLabel] at hz
      · simp [he, tagLabel] at hz
        subst l
        exact mem_image.mpr ⟨m, mem_univ _, rfl⟩
    · unfold block
      exact card_image_le.trans (by simp)

#print axioms span_axes92
#print axioms span_high92
#print axioms charge_cards92

end End92
