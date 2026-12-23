import Saving
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Algebra.GCDMonoid.Finset

namespace RotationV13
open Finset Module Real

noncomputable def pn (p n : ℕ) : ℝ := (padicNorm p (n : ℚ) : ℝ)

theorem pn_nonneg (p n : ℕ) : 0 ≤ pn p n := by
  unfold pn
  exact_mod_cast (padicNorm.nonneg (p := p) (n : ℚ))

theorem pn_pos (p n : ℕ) [Fact p.Prime] (hn : 0 < n) : 0 < pn p n := by
  have h := (padicNorm.nonneg (p := p) (n : ℚ)).lt_of_ne
    (padicNorm.ne_zero (p := p) (show (n : ℚ) ≠ 0 by positivity)).symm
  unfold pn
  exact_mod_cast h

theorem pn_mul (p m n : ℕ) [Fact p.Prime] : pn p (m*n) = pn p m * pn p n := by
  simp only [pn, Nat.cast_mul, padicNorm.mul, Rat.cast_mul]

theorem pn_le_one (p n : ℕ) [Fact p.Prime] : pn p n ≤ 1 := by
  unfold pn
  exact_mod_cast (padicNorm.of_nat (p := p) n)

theorem pn_power (p k : ℕ) [Fact p.Prime] : pn p (p^k) = ((p : ℝ)^k)⁻¹ := by
  induction k with
  | zero => simp [pn]
  | succ k ih =>
    rw [pow_succ, pn_mul, ih, pow_succ, mul_inv]
    simp only [pn, padicNorm.padicNorm_p_of_prime, Rat.cast_inv, Rat.cast_natCast]

theorem pn_multiplicity (p g : ℕ) (hg : 0 < g) :
    pn p g = ((p : ℝ)^(multiplicity p g))⁻¹ := by
  unfold pn
  rw [padicNorm.eq_zpow_of_ne_zero (show (g : ℚ) ≠ 0 by positivity), padicValRat.of_nat,
    zpow_neg, zpow_natCast, Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast]

theorem gcd_two_three (g : ℕ) (hg : 0 < g) :
    1 / (g : ℝ) ≤ pn 2 g * pn 3 g := by
  have hd : 2 ^ multiplicity 2 g * 3 ^ multiplicity 3 g ∣ g :=
    (Nat.coprime_pow_primes _ _ Nat.prime_two Nat.prime_three (by decide)).mul_dvd_of_dvd_of_dvd
      (pow_multiplicity_dvd _ _) (pow_multiplicity_dvd _ _)
  rw [pn_multiplicity 2 g hg, pn_multiplicity 3 g hg, ← mul_inv, one_div]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact_mod_cast Nat.le_of_dvd hg hd

variable {κ : Type*} [Fintype κ]

/-- A coordinate of the point divided by its gcd is a unit at p. -/
theorem max_at_prime (p : ℕ) [hp : Fact p.Prime] (X : κ → ℕ)
    (hg : 0 < univ.gcd X) (U : ℝ) (hU : ∀ j, pn p (X j) ≤ U) :
    pn p (univ.gcd X) ≤ U := by
  let g := univ.gcd X
  have hd (j : κ) : g ∣ X j := gcd_dvd (mem_univ _)
  have hx : ∃ j, ¬ p ∣ X j / g := by
    by_contra! h
    have hc : g * p ∣ univ.gcd X := by
      apply Finset.dvd_gcd
      intro j _
      simpa only [Nat.mul_div_cancel' (hd j)] using Nat.mul_dvd_mul_left g (h j)
    exact (Nat.not_le_of_gt (show g < g * p by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.out.one_lt hg))
      (Nat.le_of_dvd hg hc)
  obtain ⟨j, hj⟩ := hx
  have hu : pn p (X j / g) = 1 := by
    unfold pn
    rw [(padicNorm.nat_eq_one_iff _).mpr hj, Rat.cast_one]
  have h := hU j
  calc
    pn p g = pn p g * pn p (X j / g) := by rw [hu, mul_one]
    _ = pn p (X j) := by rw [← pn_mul, Nat.mul_div_cancel' (hd j)]
    _ ≤ U := h

theorem integral_maxima (X : κ → ℕ) (S U V : ℝ) (hg : 0 < univ.gcd X)
    (hS : 0 ≤ S) (hU : ∀ j, pn 2 (X j) ≤ U) (hV : ∀ j, pn 3 (X j) ≤ V) :
    S / ((univ.gcd X : ℕ) : ℝ) ≤ S * U * V := by
  have hu := max_at_prime 2 X hg U hU
  have hv := max_at_prime 3 X hg V hV
  have huv := (gcd_two_three _ hg).trans
    (mul_le_mul hu hv (pn_nonneg _ _) ((pn_nonneg _ _).trans hu))
  rw [mul_assoc, div_eq_mul_inv]
  rw [one_div] at huv
  exact mul_le_mul_of_nonneg_left huv hS



/-- The common dyadic shift cancels at the first two places. -/
theorem cancel_shift (m z : ℕ) :
    ((2^m * z : ℕ) : ℝ) * pn 2 (2^m * z) ≤ (z : ℝ) := by
  rw [pn_mul, pn_power, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hp : (2 : ℝ)^m ≠ 0 := by positivity
  calc
    _ = (z : ℝ) * pn 2 z := by field_simp
    _ ≤ (z : ℝ) := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (pn_le_one 2 z) (Nat.cast_nonneg z : 0 ≤ (z : ℝ))

theorem three_dvd (h n : ℕ) (hd : 3^h ∣ n) : pn 3 n ≤ ((3 : ℝ)^h)⁻¹ := by
  obtain ⟨z, rfl⟩ := hd
  rw [pn_mul, pn_power, Nat.cast_ofNat]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (pn_le_one 3 z) (show 0 ≤ ((3 : ℝ)^h)⁻¹ by positivity)

variable {ι : Type*} [Fintype ι]
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- The actual integer-valued frame product. S is the archimedean coordinate maximum,
U and R can be any upper bounds for the dyadic and triadic coordinate maxima.
The primitive height H is S divided by the common gcd. -/
theorem integral_frame_bound [DecidableEq ι]
    (a e t : ℕ) (b c : Basis κ ℚ V) (lo hi : κ → ℕ) (di L : ι → ℕ)
    (E cost : ι → ℝ) (owner : ℕ → ι) (label : κ → Option ι)
    (X Y : κ → ℕ) (S U R H : ℝ)
    (ha : 0 < a) (he : 0 < e) (ht : 0 < t)
    (hlo : ∀ j, lo j ≤ 32 * a) (hhi : ∀ j, hi j ≤ 32 * a)
    (hfib : ∀ i, ((range (32 * a)).filter fun u => owner u = i).card = L i)
    (cuts : ∀ u ∈ range (32 * a), Cut b c lo hi u e (di (owner u)))
    (hdi : ∀ i, di i ≤ e)
    (hz : (univ.filter fun j => label j = none).card ≤ 2 * e)
    (hd : ∀ i, (univ.filter fun j => label j = some i).card = di i)
    (hE : ∀ i, 0 ≤ E i) (hex : ∑ i, E i ≤ 32 * a)
    (hcost : ∀ i, cost i ≤ logb 2 3 * (L i : ℝ) + E i)
    (hx : ∀ j, 0 < X j) (hy : ∀ j, 0 < Y j)
    (haxis : ∀ j, ∃ m z : ℕ, X j = 2^m * z ∧
      (z : ℝ) ≤ (2 : ℝ) ^ (charge a cost (label j)) * 3 ^ lo j)
    (hthree : ∀ j, 3^(hi j) ∣ Y j)
    (hg : 0 < univ.gcd X) (hS : 0 < S)
    (hU : ∀ j, pn 2 (X j) ≤ U) (hR : ∀ j, pn 3 (X j) ≤ R)
    (hH : H = S / ((univ.gcd X : ℕ) : ℝ))
    (hupper : logb 2 H ≤ (t : ℝ) * a) :
    (∏ j, (X j : ℝ) * pn 2 (X j) * pn 3 (Y j)) / (S * U * R) ^ (finrank ℚ V)
      ≤ H ^ (-(finrank ℚ V : ℝ) - 1 / (t : ℝ)) := by
  have hpos : 0 < H := by rw [hH]; positivity
  have hmax : H ≤ S * U * R := hH.le.trans (integral_maxima X S U R hg hS.le hU hR)
  refine frame_bound a e t b c lo hi di L E cost owner label
    (fun j => (X j : ℝ) * pn 2 (X j)) (fun j => pn 3 (Y j)) (S * U * R) H
    ha he ht hlo hhi hfib cuts hdi hz hd hE hex hcost
    (fun j => mul_pos (by exact_mod_cast hx j) (pn_pos 2 _ (hx j)))
    (fun j => pn_pos 3 _ (hy j)) ?_ (fun j => three_dvd _ _ (hthree j)) hpos hmax hupper
  intro j
  obtain ⟨m, z, hzj, hbound⟩ := haxis j
  rw [hzj]
  exact (cancel_shift m z).trans hbound
end RotationV13
