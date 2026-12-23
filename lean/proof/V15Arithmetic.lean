import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
Integer comparison for the repeated-prefix cutoff. All powers with a
parameter-dependent exponent stay symbolic, including at the base case s = 1.
-/

namespace End92.TowerEstimate

/-- The dimension prefactor and the last factor in the exponent each fit
their allotted number of bits, starting at the endpoint g = 2. -/
theorem factors {g : ℕ} (hg : 2 ≤ g) :
    16 * g + 2 ≤ 2 ^ (3 * g) ∧ 410 * g ≤ 2 ^ (5 * g) := by
  induction g, hg using Nat.le_induction with
  | base => decide
  | succ g hg ih =>
    rw [Nat.mul_add 3, Nat.mul_add 5, Nat.pow_add, Nat.pow_add 2 (5 * g)]
    omega

theorem dimension {g W D : ℕ} (hg : 2 ≤ g) (hw : W = 2 ^ (38 * g))
    (hd : D = (16 * g + 2) * W) :
    64 ≤ D ∧ W ≤ D ∧ D ≤ 2 ^ (41 * g) := by
  have hwd : W ≤ D := hd.symm ▸ Nat.le_mul_of_pos_left W (by omega : 0 < 16 * g + 2)
  refine ⟨?_, hwd, ?_⟩
  · refine le_trans ?_ hwd
    rw [hw]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ 38 * g)
  · calc
      D = (16 * g + 2) * W := hd
      _ ≤ 2 ^ (3 * g) * W := Nat.mul_le_mul_right W (factors hg).1
      _ = 2 ^ (41 * g) := by rw [hw, ← Nat.pow_add]; congr 1; omega

theorem parameter {g W D t : ℕ} (hg : 2 ≤ g) (hw : W = 2 ^ (38 * g))
    (hwd : W ≤ D) (ht : t = 524288 * g + 101) : t ≤ D := by
  calc
    t ≤ 2^20 * g := by omega
    _ ≤ 2^20 * 2^g := Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
    _ = 2^(20 + g) := (Nat.pow_add ..).symm
    _ ≤ 2^(38 * g) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = W := hw.symm
    _ ≤ D := hwd

theorem bit_length {D t : ℕ} (hd : 64 ≤ D) (ht : t ≤ D) :
    Nat.log 2 (2 * t) + 1 ≤ D := by
  have step : ∀ n : ℕ, 3 ≤ n → 2 * n < 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [Nat.pow_succ]; omega
  by_cases hz : 2 * t = 0
  · rw [hz, Nat.log_zero_right]; omega
  · apply (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hz).2
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 ht) (step D (by omega))

/-- Binary exponent of the geometric gap cutoff. -/
theorem gap_exp {D W : ℕ} (hd : 64 ≤ D) (hw : W ≤ D) :
    20 * (D + 1)^2 * ((D + 3) * (W^2 + 1)) ≤ 320 * D^5 := by
  have hw2 : W^2 + 1 ≤ 2 * D^2 := by
    have h := Nat.pow_le_pow_left hw 2
    have h' := Nat.one_le_pow 2 D (by omega)
    omega
  calc
    _ ≤ 20 * (2 * D)^2 * ((2 * D) * (2 * D^2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (by omega) 2))
        (Nat.mul_le_mul (by omega) hw2)
    _ = _ := by ring

/-- Binary exponent of the effective Subspace Theorem cutoff. -/
theorem threshold_exp {D t : ℕ} (hd : 64 ≤ D) (ht : t ≤ D) :
    (16 * (3 * D + 1))^(3 * D + 37) * t^4 * (Nat.log 2 (2 * t) + 1)^3 ≤ D^(9 * D) := by
  have hb : 16 * (3 * D + 1) ≤ D^2 := by
    have h := Nat.mul_le_mul_right D hd
    rw [Nat.pow_two]
    omega
  calc
    _ ≤ (D^2)^(3 * D + 37) * D^4 * D^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_left ht _))
        (Nat.pow_le_pow_left (bit_length hd ht) _)
    _ = D^(2 * (3 * D + 37) + 4 + 3) := by rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    _ ≤ D^(9 * D) := Nat.pow_le_pow_right (by omega) (by omega)

theorem exponent_sum {D : ℕ} (hd : 64 ≤ D) :
    6 + 320 * D^5 + D^(9 * D) ≤ D^(10 * D) := by
  have hD : 0 < D := by omega
  have hsmall : 326 ≤ D^2 :=
    le_trans (by decide : 326 ≤ 64^2) (Nat.pow_le_pow_left hd 2)
  have hc : 6 + 320 * D^5 ≤ D^(9 * D) := by
    calc
      _ ≤ 326 * D^5 := by have h := Nat.one_le_pow 5 D hD; omega
      _ ≤ D^2 * D^5 := Nat.mul_le_mul_right _ hsmall
      _ = D^(2+5) := (Nat.pow_add ..).symm
      _ ≤ D^(9 * D) := Nat.pow_le_pow_right hD (by omega)
  calc
    _ ≤ 2 * D^(9 * D) := by omega
    _ ≤ D * D^(9 * D) := Nat.mul_le_mul_right _ (by omega)
    _ = D^(9 * D + 1) := (Nat.pow_succ' ..).symm
    _ ≤ D^(10 * D) := Nat.pow_le_pow_right hD (by omega)

theorem final_exp {g D : ℕ} (hg : 2 ≤ g) (hd : D ≤ 2 ^ (41 * g)) :
    D^(10 * D) ≤ 2^(2^(46 * g)) := by
  have h : 41 * g * (10 * D) ≤ 2^(46 * g) := by
    calc
      _ = 410 * g * D := by ring
      _ ≤ 2 ^ (5 * g) * 2 ^ (41 * g) := Nat.mul_le_mul (factors hg).2 hd
      _ = 2 ^ (46 * g) := by rw [← Nat.pow_add]; congr 1; omega
  calc
    _ ≤ (2 ^ (41 * g))^(10 * D) := Nat.pow_le_pow_left hd _
    _ = 2 ^ (41 * g * (10 * D)) := (Nat.pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h

end End92.TowerEstimate
