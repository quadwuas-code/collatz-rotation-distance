import Growth92
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset

namespace End92.ShiftCount

/-- The single binomial coefficient is bounded by the full lower tail. -/
private theorem choose_scaled (d : ℕ) (hd : 0 < d) :
    (135169*d).choose d ≤ (2^19)^d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hdm : d ≤ 135169*d := by omega
  have hbase : Real.exp 1 / (d:ℝ) * ((135169*d : ℕ) : ℝ) ≤ 2^19 := by
    push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ hd']
    calc
      _ ≤ (3:ℝ) * (135169 * d) :=
        mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity)
      _ ≤ 2^19 * (d:ℝ) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) hd'.le
  have h := calc
    (((135169*d).choose d : ℕ) : ℝ)
        ≤ ∑ i ∈ range (d+1), (((135169*d).choose i : ℕ) : ℝ) :=
      single_le_sum (f := fun i => (((135169*d).choose i : ℕ) : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (mem_range.mpr (Nat.lt_succ_self d))
    _ ≤ (Real.exp 1 / (d:ℝ) * ((135169*d : ℕ) : ℝ))^d := Real.sum_choose_le_exp_pow hdm
    _ ≤ ((2:ℝ)^19)^d := pow_le_pow_left₀ (by positivity) hbase d
  exact_mod_cast h

theorem choose_budget {s : ℕ} (hs : 1 ≤ s) :
    (66*p s + 2*g s).choose (2*g s) ≤ W s := by
  have hd : 0 < 2*g s := by unfold g; omega
  rw [show 66*p s + 2*g s = 135169*(2*g s) by unfold p; omega]
  have h := choose_scaled (2*g s) hd
  rw [← pow_mul, show 19 * (2 * g s) = 38 * g s by omega] at h
  exact h

theorem layer_growth {s : ℕ} (hs : 1 ≤ s) :
    W s * 99^(p s-1) < 100^(p s-1) := by
  have h₀ : 2 * 99^100 < (100:ℕ)^100 := by norm_num
  have hpos : 0 < 38*g s := by unfold g; omega
  have h := Nat.pow_lt_pow_left h₀ hpos.ne'
  rw [mul_pow, ← pow_mul, ← pow_mul] at h
  let l := (p s - 1) - 100*(38*g s)
  have hlen : p s - 1 = 100*(38*g s) + l := by unfold l p; omega
  rw [hlen, pow_add, pow_add, ← mul_assoc]
  exact Nat.mul_lt_mul_of_lt_of_le h (Nat.pow_le_pow_left (by decide) l)
    (Nat.pow_pos (by decide))

end End92.ShiftCount
