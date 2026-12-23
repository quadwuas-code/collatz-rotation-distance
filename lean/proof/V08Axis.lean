import High92
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Upper estimates for the sizes and weights of individual free axes. -/
namespace End92

variable {a s n c R : ℕ} (P : Paths a s n)

/-- Isolate the dyadic factor for the paired real and 2-adic cost. -/
theorem axis_charge92 (S : Finset ℕ) (z : Axis n S) :
    ∃ m u : ℕ, valAxis P S z = 2^m * u ∧
      u ≤ (match tagLabel z.1 with
        | none => 2^(5*a)
        | some i => P.C i) * 3^(wtLabel P z.1) := by
  refine ⟨z.2.val, valLabel P z.1, rfl, ?_⟩
  cases z.1 with
  | inl r => simpa only [valLabel, tagLabel, wtLabel, pow_zero, mul_one] using P.zmax r
  | inr i => exact (Nat.mul_comm (3^(P.v i)) (P.C i)).le

private theorem label_le92 (y : Label n) : valLabel P y ≤ 2^(3*32*a) := by
  cases y with
  | inl r => exact (P.zmax r).trans (Nat.pow_le_pow_right (by decide) (by omega))
  | inr i =>
    have he : P.E i ≤ 32*a :=
      (Finset.single_le_sum (f := P.E) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans P.excess
    have hv := P.vtop i
    calc
      valLabel P (.inr i) ≤ 3^(P.v i) * (3^(P.L i) * 2^(P.E i)) :=
        Nat.mul_le_mul_left _ (P.Cmax i)
      _ = 3^(P.v i + P.L i) * 2^(P.E i) := by rw [pow_add, mul_assoc]
      _ ≤ (2^2)^(P.v i + P.L i) * 2^(P.E i) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ = 2^(2*(P.v i + P.L i) + P.E i) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2^(3*32*a) := Nat.pow_le_pow_right (by decide) (by omega)

variable (F : Shifts a s c R (generators P))

theorem axis_le92 (z : Axis n F.S) : valAxis P F.S z ≤ 2^(t s*a) := by
  calc
    valAxis P F.S z ≤ 2^(128*p s*a) * 2^(3*32*a) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (F.exp_le z.2.val z.2.property))
        (label_le92 P z.1)
    _ ≤ 2^(t s*a) := by
      rw [← pow_add, t, Nat.add_mul, Nat.add_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)

theorem highWeight_le92 (z : HighIdx n F.S F.I) : highWeight P F z ≤ 32*a := by
  rcases z with ⟨r | i, y⟩ | trow
  · exact Nat.zero_le _
  · exact (Nat.le_add_right _ _).trans (P.vtop i)
  · exact le_rfl

end End92
