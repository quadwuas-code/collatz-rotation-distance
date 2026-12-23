import Integral

/-! Accumulating the per-threshold gain with the actual integer costs and shifts. -/
open Finset RotationV13 Real
namespace End92

private theorem v13_cost {L E C : ℕ} (hp : 0 < C) (hc : C ≤ 3^L * 2^E) :
    logb 2 (C : ℝ) ≤ logb 2 3 * L + E := by
  have hc' : (C : ℝ) ≤ 3^L * 2^E := by exact_mod_cast hc
  have h := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hc'
  rw [logb_mul (by positivity) (by positivity), logb_pow, logb_pow,
    logb_self_eq_one (by norm_num), mul_one, mul_comm] at h
  exact h

private theorem v13_charge {a n : ℕ} (C : Fin n → ℕ) (hp : ∀ i, 0 < C i)
    (u : Option (Fin n)) :
    (2 : ℝ) ^ (charge a (fun i => logb 2 (C i : ℝ)) u) =
    ((match u with | none => 2^(5*a) | some i => C i : ℕ) : ℝ) := by
  cases u with
  | none =>
    simp only [charge, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.rpow_natCast]
    simp
  | some i =>
    exact Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hp i)

theorem log_product92 {a e d n : ℕ}
    (lo hi : Fin d → ℕ) (di L E C : Fin n → ℕ)
    (owner : ℕ → Fin n) (label : Fin d → Option (Fin n)) (X Y : Fin d → ℕ)
    (ha : 0 < a) (he : 0 < e)
    (hlo : ∀ j, lo j ≤ 32 * a) (hhi : ∀ j, hi j ≤ 32 * a)
    (hfib : ∀ i, ((range (32 * a)).filter fun u => owner u = i).card = L i)
    (hgain : ∀ u ∈ range (32 * a), 98 * e + 100 * di (owner u) +
      100 * countAbove lo u ≤ 100 * countAbove hi u)
    (hdi : ∀ i, di i ≤ e)
    (hz : (univ.filter fun j => label j = none).card ≤ 2 * e)
    (hd : ∀ i, (univ.filter fun j => label j = some i).card = di i)
    (hex : ∑ i, E i ≤ 32 * a)
    (hcpos : ∀ i, 0 < C i) (hcost : ∀ i, C i ≤ 3^(L i) * 2^(E i))
    (hx : ∀ j, 0 < X j) (hy : ∀ j, 0 < Y j)
    (haxis : ∀ j, ∃ m z : ℕ, X j = 2^m * z ∧
      z ≤ (match label j with | none => 2^(5*a) | some i => C i) * 3 ^ lo j)
    (hthree : ∀ j, 3^(hi j) ∣ Y j) :
    logb 2 (∏ j, (X j : ℝ) * pn 2 (X j) * pn 3 (Y j)) < -5 * (a : ℝ) * e := by
  let cost : Fin n → ℝ := fun i => logb 2 (C i : ℝ)
  have hweight := weighted_gain (32*a) e lo hi di L owner hlo hhi hfib hgain
  have hsave := log_saving a e lo hi di L (fun i => (E i : ℝ)) cost ha he hdi
    (fun i => Nat.cast_nonneg _) (by exact_mod_cast hex)
    (fun i => v13_cost (hcpos i) (hcost i)) hweight
  have hx' (j : Fin d) : 0 < (X j : ℝ) * pn 2 (X j) :=
    mul_pos (by exact_mod_cast hx j) (pn_pos 2 _ (hx j))
  have hy' (j : Fin d) : 0 < pn 3 (Y j) := pn_pos 3 _ (hy j)
  have hpair (j : Fin d) :
      (X j : ℝ) * pn 2 (X j) ≤ (2 : ℝ) ^ (charge a cost (label j)) * 3 ^ lo j := by
    obtain ⟨m, z, hzj, hbound⟩ := haxis j
    rw [hzj, v13_charge C hcpos]
    refine (cancel_shift m z).trans ?_
    exact_mod_cast hbound
  rw [logb_prod _ _ (fun j _ => (mul_pos (hx' j) (hy' j)).ne')]
  have hrows := sum_le_sum (s := univ) (fun j _ => row_log _ _ _ _ _ (hx' j) (hy' j)
    (hpair j) (three_dvd _ _ (hthree j)))
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hrows
  linarith only [hrows, hsave, charge_sum a e di cost label hz hd]

end End92
