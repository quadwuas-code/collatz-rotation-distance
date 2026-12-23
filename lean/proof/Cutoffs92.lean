import V10Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Quantitative inputs to the point height and rational Subspace Theorem steps. -/

namespace End92

theorem cutoff_J_ge (d h : ℕ) : d ≤ heightBudget d h := by
  calc
    d ≤ (d+1)^2 := by nlinarith
    _ ≤ 10 * (d+1)^2 := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem cutoff_J_lt_radius {d c j : ℕ} (hc : 0 < c) (hj : j ≤ d) :
    heightBudget d (heightStage d c j) < radius d c := by
  have := cutoff_gap hc (Nat.le_succ_of_le hj)
  omega

theorem cutoff_t_pos (s : ℕ) : 0 < t s := by unfold t; omega

theorem cutoff_Tstar_pos (s : ℕ) : 0 < Tstar s := by
  unfold Tstar threshold
  positivity

theorem cutoff_Cstar_pos (s : ℕ) : 0 < Cstar s :=
  pow_pos (cutoff_omega_pos _) _

theorem cutoff_D_pos (s : ℕ) : 0 < D s := by
  unfold D W
  positivity

theorem cutoff_64_le_bound (s : ℕ) : 64 * Cstar s ≤ bound s :=
  Nat.le_mul_of_pos_right _ (cutoff_Tstar_pos s)

theorem cutoff_radius_lt_a {s c a : ℕ}
    (hr : radius (D s) c ≤ Cstar s) (ha : bound s < a) : radius (D s) c < a :=
  lt_of_le_of_lt (hr.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 64)).trans
    (cutoff_64_le_bound s))) ha

theorem cutoff_point_size {s a J : ℕ} (hJ : J < Cstar s) (hd : D s ≤ J)
    (ha : bound s < a) :
    2 * (2 * J + (Nat.log 2 (D s) + 1) + 1) ≤ a := by
  have hb := (cutoff_64_le_bound s).trans_lt ha
  have hl := Nat.log_le_self 2 (D s)
  omega

private theorem cutoff_log_two : (1:ℝ)/2 ≤ Real.log 2 := by
  have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
  norm_num at *
  exact this

private theorem cutoff_exp {m k : ℕ} (hm : 2 * m ≤ k) :
    Real.exp (m : ℝ) ≤ (2 : ℝ)^k := by
  rw [← Real.exp_log (show (0:ℝ) < 2 ^ k by positivity), Real.exp_le_exp, Real.log_pow]
  have hcast : (2:ℝ) * m ≤ k := by exact_mod_cast hm
  linarith only [hcast, mul_le_mul_of_nonneg_left cutoff_log_two (Nat.cast_nonneg (α := ℝ) k)]

theorem cutoff_land {d n c j : ℕ} (hd : d ≤ n) :
    Real.exp (4 ^ d * ((d : ℝ) + 1)^2 * (1 + (heightBudget n (heightStage n c j) : ℝ))) ≤
      (2 : ℝ)^(heightStage n c (j+1)) := by
  let h := heightStage n c j
  have hpos : 0 < h := by
    have := heightStage_ge n c j
    unfold h
    omega
  have hh : 2 * (4^d * (d+1)^2 * (1+heightBudget n h)) ≤ heightStage n c (j+1) := by
    rw [heightStage_succ]
    calc
      _ ≤ 2 * (4^n * (n+1)^2 * (1+heightBudget n h)) := by gcongr
      _ ≤ h+1+8 * 4^n * (n+1)^2 * (1+heightBudget n h) := by
        linarith only [Nat.zero_le (4^n * (n+1)^2 * (1+heightBudget n h)), Nat.zero_le h]
      _ ≤ _ := cutoff_height_update n hpos
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    using cutoff_exp hh

private theorem cutoff_size_real {a J C T : ℕ} (hJ : J < C) (ha : 64*C*T < a) :
    (T : ℝ) * (1 + (J : ℝ) + Real.log 6) ≤ (a : ℝ) / 4 := by
  have h₁ : (J : ℝ) + 1 ≤ C := by exact_mod_cast hJ
  have h₂ : (64 : ℝ) * C * T < a := by exact_mod_cast ha
  have h₃ : 1 + (J : ℝ) + Real.log 6 ≤ 16 * C := by
    linarith only [h₁, Nat.cast_nonneg (α := ℝ) J,
      Real.log_le_sub_one_of_pos (show (0:ℝ) < 6 by norm_num)]
  linarith only [h₂, mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) T)]

theorem cutoff_large {s a J : ℕ} {H : ℝ} (hJ : J < Cstar s) (ha : bound s < a)
    (hH : (a : ℝ) / 4 ≤ Real.log H) :
    (2 : ℝ) ^ ((16 * (3*D s + 1)) ^ (3*D s + 37) * (t s)^4 *
      (Nat.log 2 (2*t s) + 1)^3) * (1 + (J : ℝ) + Real.log 6) ≤ Real.log H := by
  have h := (cutoff_size_real hJ (show 64 * Cstar s * Tstar s < a from ha)).trans hH
  unfold Tstar threshold bits at h
  rw [show D s + 2 * D s = 3 * D s by omega, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

end End92

