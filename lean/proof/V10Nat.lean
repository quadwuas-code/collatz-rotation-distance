import Growth92
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer cutoffs for the separated widths and bounded relations. -/

namespace End92

theorem cutoff_omega_pos (d : ℕ) : 0 < omegaBase d := by
  unfold omegaBase
  positivity

def widthStage (d i : ℕ) : ℕ := (omegaBase d ^ (d + 3)) ^ i

theorem widthStage_pos (d i : ℕ) : 0 < widthStage d i := by
  unfold widthStage
  have := cutoff_omega_pos d
  positivity

theorem widthStage_mono (d : ℕ) : Monotone (widthStage d) := by
  intro i j hij
  exact Nat.pow_le_pow_right (pow_pos (cutoff_omega_pos d) _) hij

theorem widthStage_succ (d i : ℕ) :
    widthStage d (i+1) = radius d (widthStage d i) := by
  unfold widthStage radius
  rw [pow_succ']

theorem widthStage_le_Cstar {s i : ℕ} (hi : i ≤ W s ^ 2) :
    radius (D s) (widthStage (D s) i) ≤ Cstar s := by
  rw [← widthStage_succ, Cstar, pow_mul]
  exact widthStage_mono (D s) (Nat.succ_le_succ hi)

theorem heightStage_mono (d c : ℕ) : Monotone (heightStage d c) := by
  intro i j hij
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (cutoff_omega_pos d) hij)

theorem heightStage_ge (d c j : ℕ) : 3*(c+1) ≤ heightStage d c j :=
  Nat.le_mul_of_pos_left _ (pow_pos (cutoff_omega_pos d) _)

theorem heightStage_succ (d c j : ℕ) :
    heightStage d c (j+1) = omegaBase d * heightStage d c j := by
  unfold heightStage
  rw [pow_succ', mul_assoc]

theorem cutoff_budget_bound (d : ℕ) {h : ℕ} (hh : 0 < h) :
    heightBudget d h ≤ 40 * (d+1)^3 * h := by
  have hb : bits d ≤ d+1 := Nat.succ_le_succ (Nat.log_le_self 2 d)
  have hu : h + bits d + 1 ≤ 4 * (d+1) * h := by
    nlinarith [Nat.mul_le_mul_left d (show 1 ≤ h from hh)]
  calc
    _ ≤ 10 * (d+1)^2 * (4 * (d+1) * h) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

private theorem cutoff_omega_bound (d : ℕ) :
    512 * 4^d * (d+1)^5 ≤ omegaBase d := by
  have hp : d+1 ≤ 2^d := Nat.lt_two_pow_self
  calc
    _ ≤ 2^9 * (2^2)^d * (2^d)^5 := by
      change 512 * 4 ^ d * (d+1)^5 ≤ 512 * 4 ^ d * (2^d)^5
      gcongr
    _ = 2^(9 + 2*d + d*5) := by rw [pow_add, pow_add, pow_mul, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem cutoff_height_update (d : ℕ) {h : ℕ} (hh : 0 < h) :
    h+1+8 * 4^d * (d+1)^2 * (1+heightBudget d h) ≤ omegaBase d * h := by
  have hb := cutoff_budget_bound d hh
  have hu : 1 + heightBudget d h ≤ 41 * (d+1)^3 * h := by
    have hpos : 0 < (d+1)^3 * h := by positivity
    linarith only [hb, hpos]
  have hz := Nat.le_mul_of_pos_left h (show 0 < 4^d * (d+1)^5 by positivity)
  calc
    _ ≤ h+1+8 * 4^d * (d+1)^2 * (41 * (d+1)^3 * h) := by gcongr
    _ ≤ 512 * 4^d * (d+1)^5 * h := by linarith only [hz, hh]
    _ ≤ _ := Nat.mul_le_mul_right h (cutoff_omega_bound d)

private theorem cutoff_omega_square (d : ℕ) :
    2500 * (d+1)^3 < omegaBase d ^ 2 := by
  have hp : d+1 ≤ 2^d := Nat.lt_two_pow_self
  calc
    _ ≤ 2^12 * (2^d)^3 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hp 3)
    _ = 2^(12 + d*3) := by rw [pow_add, pow_mul]
    _ < _ := by
      rw [omegaBase, ← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by nlinarith)

theorem cutoff_gap {d c j : ℕ} (hc : 0 < c) (hj : j ≤ d+1) :
    10 * (heightBudget d (heightStage d c j) + bits d + c + 1) < radius d c := by
  have ho := cutoff_omega_pos d
  have hpos : 0 < heightStage d c j := by have := heightStage_ge d c j; omega
  have hu : heightStage d c j ≤ 6 * (omegaBase d ^ (d+1) * c) := by
    calc
      _ ≤ heightStage d c (d+1) := heightStage_mono d c hj
      _ ≤ omegaBase d ^ (d+1) * (6*c) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  set x := omegaBase d ^ (d+1) * c
  have hcx : c ≤ x := Nat.le_mul_of_pos_left _ (pow_pos ho _)
  have hx : 0 < x := hc.trans_le hcx
  have hbx : bits d ≤ (d+1)^3 * x := by
    calc
      _ ≤ d+1 := Nat.succ_le_succ (Nat.log_le_self 2 d)
      _ ≤ (d+1)^3 := by simpa using Nat.pow_le_pow_right (Nat.succ_pos d) (by decide : 1 ≤ 3)
      _ ≤ _ := Nat.le_mul_of_pos_right _ hx
  have hmx : x ≤ (d+1)^3 * x := Nat.le_mul_of_pos_left _ (by positivity)
  have hJ := (cutoff_budget_bound d hpos).trans (Nat.mul_le_mul_left _ hu)
  calc
    _ ≤ 2500 * (d+1)^3 * x := by linarith only [hJ, hbx, hcx, hmx, hx]
    _ < omegaBase d ^ 2 * x := Nat.mul_lt_mul_of_pos_right (cutoff_omega_square d) hx
    _ = radius d c := by
      unfold x radius
      rw [← mul_assoc, ← pow_add, show 2+(d+1)=d+3 by omega]

theorem two_mul_lt_radius (d : ℕ) {c : ℕ} (hc : 0 < c) :
    2*c < radius d c := by
  have := cutoff_gap (d := d) hc (Nat.zero_le _)
  omega

end End92
