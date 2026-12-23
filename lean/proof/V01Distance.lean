import Ordinary92
import V02Affine

/-! A proper rotation cannot preserve every fee on a realized word. -/
namespace End92.Word

variable {a : ℕ} (w : Word a)

theorem distance_pos (j : ℕ) (hp : 0 < j) (hj : j < a) : 0 < w.distance j := by
  by_contra! hz
  have agree (i : ℕ) (hi : i < a) : w.e i = w.e (i+j) := by
    by_contra hne
    exact (Nat.not_lt_of_ge hz) (Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hne⟩⟩)
  have ha := lt_trans hp hj
  have hf (p : ℕ) : (2 ^ w.b - 3 ^ a) * w.X p = Affine.offset w.e p a := by
    have he := Affine.compose w.X w.e w.step p a
    rw [periodic, Affine.fee, w.window] at he
    rw [Nat.sub_mul, he, Nat.add_sub_cancel_left]
  have he : Affine.offset w.e 0 a = Affine.offset w.e j a := by
    apply Affine.offset_congr
    intro m hm
    rw [Nat.zero_add, Nat.add_comm j]
    exact agree m (by omega)
  have hpos : 0 < (2 ^ w.b - 3 ^ a) := by
    have h := Affine.offset_pos w.e 0 a ha
    rw [← hf] at h
    exact Nat.pos_of_mul_pos_right h
  have heq : w.X 0 = w.X j :=
    Nat.eq_of_mul_eq_mul_left hpos ((hf 0).trans (he.trans (hf j).symm))
  exact w.distinct 0 j hp hj (by simpa using heq)

end End92.Word
