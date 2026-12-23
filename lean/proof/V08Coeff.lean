import Shifts92
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity

namespace End92

variable {a s c R : ℕ} {G : Finset ℕ} (F : Shifts a s c R G)

/-- Exact rational coefficient for moving a translated power to its representative. -/
def dyCoeff (g : ℕ) (m : F.I) : ℚ :=
  (2 : ℚ)^(m.val + g) / 2^(F.translate g m).val

theorem dyCoeff_ne (g : ℕ) (m : F.I) : dyCoeff F g m ≠ 0 := by
  unfold dyCoeff
  positivity

theorem dyCoeff_mul (g : ℕ) (m : F.I) :
    dyCoeff F g m * (2 : ℚ)^(F.translate g m).val = 2^(m.val + g) := by
  exact div_mul_cancel₀ _ (by positivity)

/-- Every such coefficient is cleared by the same power, with a uniform bound. -/
theorem dyCoeff_bound {g : ℕ} (hg : g ∈ G) (m : F.I) :
    ∃ z : ℤ, (2 : ℚ)^c * dyCoeff F g m = (z : ℚ) ∧ |z| ≤ 2^(2*c) := by
  have near := F.translate_near hg m
  unfold Nat.dist at near
  let k := c + (m.val + g) - (F.translate g m).val
  have hk : k + (F.translate g m).val = c + (m.val + g) := by unfold k; omega
  have kle : k ≤ 2*c := by unfold k; omega
  refine ⟨2^k, ?_, ?_⟩
  · rw [Int.cast_pow, Int.cast_ofNat, dyCoeff, ← mul_div_assoc, ← pow_add,
      div_eq_iff (by positivity), ← pow_add, hk]
  · rw [abs_of_pos (by positivity : (0 : ℤ) < 2^k)]
    exact pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) kle

end End92
