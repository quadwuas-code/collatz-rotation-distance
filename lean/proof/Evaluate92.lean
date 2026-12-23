import High92
import V15Paths

/-!
# Evaluations of the dyadic rows

The endpoint and block terms first recover their untranslated integer
values. A full row then carries the ternary factor for all 32 turns.
The suffix uses the state at the start of the cut block, so subtraction
gives the same nonzero multiplier at every inner shift.
-/

open Finset
namespace End92

variable {a s n c R : ℕ} (P : Paths a s n)

theorem valAxis_pos (S : Finset ℕ) (z : Axis n S) : 0 < valAxis P S z := by
  apply Nat.mul_pos (Nat.pow_pos (by decide))
  cases z.1 with
  | inl r => exact P.zpos r
  | inr i => exact Nat.mul_pos (Nat.pow_pos (by decide)) (P.Cpos i)

theorem valAxis_three (S : Finset ℕ) (z : Axis n S) :
    3^(wtLabel P z.1) ∣ valAxis P S z := by
  unfold valAxis
  apply dvd_mul_of_dvd_right
  cases z.1 with
  | inl r => simp [wtLabel]
  | inr i => exact dvd_mul_right _ _

variable (F : Shifts a s c R (generators P)) (i : Fin n) (r : Bool) (m : F.I)

theorem eval_rowZ :
    ev92 P F.S (rowZ P F i r m) =
      (2:ℚ)^(m.val+(2*(32*P.b)-P.u i r)) * P.Z r := by
  rw [rowZ, map_smul, ev_ax92, smul_eq_mul]
  simp only [valAxis, valLabel, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, dyCoeff_mul]

theorem eval_rowTerm (j : Fin n) :
    ev92 P F.S (rowTerm P F i r m j) =
      -((2:ℚ)^(m.val+(32*P.b-P.u i r+P.u j r)) * (3^(P.v j)*P.C j)) := by
  rw [rowTerm, map_smul, ev_ax92, smul_eq_mul, neg_mul]
  simp only [valAxis, valLabel, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, dyCoeff_mul]

theorem eval_rowT :
    ev92 P F.S (rowT P F i r m) =
      (2:ℚ)^(m.val+(32*P.b-P.u i r)) * (3^(32*a)*P.Z r) := by
  rw [rowT, map_add, eval_rowZ, map_sum]
  simp only [eval_rowTerm]
  rw [P.scaled_cut i r m.val _ _ (P.full r)]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem eval_rowT_nat :
    ∃ z : ℕ, 0 < z ∧ 3^(32*a) ∣ z ∧ ev92 P F.S (rowT P F i r m) = (z:ℚ) := by
  refine ⟨2^(m.val+(32*P.b-P.u i r)) * (3^(32*a)*P.Z r), ?_, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) (P.zpos r))
  · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [eval_rowT]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem eval_rowW :
    ev92 P F.S (rowW P F i r m) =
      (2:ℚ)^(m.val+32*P.b) * 3^(P.v i+P.L i) * P.X i r := by
  rw [rowW, map_add, eval_rowZ, map_sum]
  simp only [eval_rowTerm]
  exact P.scaled_tail i r m.val

theorem eval_rowDiff :
    ∃ u : ℚ, u ≠ 0 ∧ ∀ m : F.I,
      ev92 P F.S (rowW P F i false m - rowW P F i true m) = u * 2^m.val := by
  refine ⟨(2:ℚ)^(32*P.b) * 3^(P.v i+P.L i) *
    ((P.X i false:ℚ) - (P.X i true:ℚ)), ?_, ?_⟩
  · refine mul_ne_zero (by positivity) (sub_ne_zero.mpr ?_)
    exact_mod_cast P.distinct i
  · intro m
    rw [map_sub, eval_rowW, eval_rowW, pow_add]
    ring

theorem eval_high92 (z : HighIdx n F.S F.I) :
    ∃ y : ℕ, 0 < y ∧ 3^(highWeight P F z) ∣ y ∧
      ev92 P F.S (highRow P F z) = (y:ℚ) := by
  rcases z with z | ⟨i, r, m⟩
  · exact ⟨valAxis P F.S z, valAxis_pos P F.S z, valAxis_three P F.S z, ev_ax92 P F.S z⟩
  · exact eval_rowT_nat P F i r m

end End92
