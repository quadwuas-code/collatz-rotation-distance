import Growth92
import V15Arithmetic

/-!
# Repeated-prefix cutoff to the 92s tower

For positive s the two integer exponents, together with the outer 64,
fit into d^(10*d). Here d is the free dimension bound D s. The last
comparison uses D s ≤ 2^(41*g s) and 410*g s ≤ 2^(5*g s).
-/

namespace End92

theorem TowerEstimate.combine {d w u : ℕ}
    (hd : 64 ≤ d) (hw : w ≤ d) (hu : u ≤ d) :
    64 * omegaBase d ^ ((d+3)*(w^2+1)) * threshold d (2*d) u ≤ 2^(d^(10*d)) := by
  rw [omegaBase, threshold, bits, show d + 2 * d + 1 = 3 * d + 1 by omega,
    show (64 : ℕ) = 2^6 by decide, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (Nat.add_le_add (Nat.add_le_add_left (gap_exp hd hw) 6)
    (threshold_exp hd hu)) (exponent_sum hd)

/-- The explicit repeated-prefix cutoff satisfies the claimed triple tower
for every positive integral mismatch cap. -/
theorem bound_le_tower {s : ℕ} (hs : 1 ≤ s) : bound s ≤ tower s := by
  have hg : 2 ≤ g s := by unfold g; omega
  have hw : W s = 2^(38 * g s) := rfl
  have hd : D s = (16 * g s + 2) * W s := by unfold D g; ring
  obtain ⟨hd₀, hwd, hd₁⟩ := TowerEstimate.dimension hg hw hd
  have ht : t s ≤ D s := TowerEstimate.parameter hg hw hwd (by unfold t p; ring)
  have h92 : 46 * g s = 92 * s := by unfold g; ring
  calc
    bound s ≤ 2^((D s)^(10 * D s)) := TowerEstimate.combine hd₀ hwd ht
    _ ≤ 2^(2^(2^(46 * g s))) := Nat.pow_le_pow_right (by decide) (TowerEstimate.final_exp hg hd₁)
    _ = tower s := by rw [h92]; rfl

end End92
