import Spec92
import Integral
import Mathlib.Data.Int.GCD

/-! Comparing normalized rational places to the natural-number norms in Integral. -/
open Finset NumberField Height Module RotationV13
namespace End92

private theorem v13_unit {p : ℕ} (hp : p.Prime) (v : FinitePlace ℚ)
    (hv : v (p : ℚ) * p = 1) {n : ℕ} (hn : ¬ p ∣ n) : v (n : ℚ) = 1 := by
  have hna : IsNonarchimedean (v ·) := FinitePlace.add_le v
  have hInt (z : ℤ) : v (z : ℚ) ≤ 1 :=
    hna.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hvp : v (p : ℚ) < 1 := by
    apply (mul_lt_mul_iff_left₀ (show 0 < (p : ℝ) by linarith)).mp
    rw [hv, one_mul]
    exact hp'
  apply le_antisymm (hna.apply_natCast_le_one (map_zero_le v 1) (map_one v))
  by_contra! hvn
  have hc : Nat.gcd p n = 1 := (hp.coprime_iff_not_dvd.mpr hn).gcd_eq_one
  have hz := Nat.gcd_eq_gcd_ab p n
  rw [hc] at hz
  have hq : (1 : ℚ) = p * (Nat.gcdA p n : ℚ) + n * (Nat.gcdB p n : ℚ) := by
    exact_mod_cast hz
  have hlt (r : ℚ) (hr : v r < 1) (z : ℤ) : v (r * z) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right (apply_nonneg v _) (hInt z)).trans_lt hr
  have hs := (hna ((p : ℚ) * Nat.gcdA p n) ((n : ℚ) * Nat.gcdB p n)).trans_lt
    (max_lt (hlt _ hvp _) (hlt _ hvn _))
  rw [← hq] at hs
  change v 1 < 1 at hs
  rw [map_one] at hs
  exact lt_irrefl _ hs

theorem place_cast92 (p : ℕ) [hp : Fact p.Prime] (v : FinitePlace ℚ)
    (hv : v (p : ℚ) * p = 1) (n : ℕ) : v (n : ℚ) = pn p n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [pn]
    by_cases hd : p ∣ n
    · obtain ⟨z, hz⟩ := hd
      have hzpos : 0 < z := Nat.pos_of_ne_zero (fun hzero => hn (by simp [hz, hzero]))
      have hlt : z < n := by
        rw [hz]
        simpa using Nat.mul_lt_mul_of_pos_right hp.out.one_lt hzpos
      have hvp : v (p : ℚ) = pn p p := by
        have hpn : pn p p = (p : ℝ)⁻¹ := by simpa using pn_power p 1
        rw [hpn]
        exact eq_inv_of_mul_eq_one_left hv
      rw [hz, Nat.cast_mul, map_mul, ih z hlt, hvp, pn_mul]
    · rw [v13_unit hp.out v hv hd, pn, (padicNorm.nat_eq_one_iff _).mpr hd, Rat.cast_one]

theorem v13_infinity {d : ℕ} [NeZero d] (X : Fin d → ℕ) :
    (⨆ j, (X j : ℝ)) = ((univ.sup X : ℕ) : ℝ) := by
  apply le_antisymm
  · exact ciSup_le (fun j => Nat.cast_le.mpr (Finset.le_sup (f := X) (mem_univ j)))
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup univ univ_nonempty X
    rw [hi]
    exact Finite.le_ciSup (fun j => (X j : ℝ)) i

theorem v13_place_product {d : ℕ} [NeZero d] (X Y : Fin d → ℕ)
    (rows : Fin d → Fin d → ℚ) (hrow : ∀ i, rows i ⬝ᵥ (fun j => (X j : ℚ)) = (Y i : ℚ))
    (v₂ v₃ : FinitePlace ℚ) (h₂ : v₂ (2 : ℚ) * 2 = 1) (h₃ : v₃ (3 : ℚ) * 3 = 1) :
    (∏ i, Rat.infinitePlace (X i : ℚ) / ⨆ j, Rat.infinitePlace (X j : ℚ)) *
      ((∏ i, v₂ (X i : ℚ) / ⨆ j, v₂ (X j : ℚ)) *
        (∏ i, v₃ (rows i ⬝ᵥ (fun j => (X j : ℚ))) / ⨆ j, v₃ (X j : ℚ))) =
    (∏ j, (X j : ℝ) * pn 2 (X j) * pn 3 (Y j)) /
      (((univ.sup X : ℕ) : ℝ) * (⨆ i, pn 2 (X i)) * (⨆ i, pn 3 (X i))) ^ d := by
  have v2 := place_cast92 2 v₂ (by simpa using h₂)
  have v3 := place_cast92 3 v₃ (by simpa using h₃)
  have inf (m : ℕ) : Rat.infinitePlace (m : ℚ) = (m : ℝ) := by
    rw [Rat.infinitePlace_apply, abs_of_nonneg (Nat.cast_nonneg _), Rat.cast_natCast]
  simp_rw [hrow, inf, v2, v3]
  rw [v13_infinity]
  simp only [prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_mul_distrib, div_mul_div_comm, mul_pow, mul_assoc]

end End92

