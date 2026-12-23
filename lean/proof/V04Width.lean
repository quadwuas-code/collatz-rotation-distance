import Cluster92
import Stable92
import V10Nat

namespace End92

/-- The full width selection from counted layers. The empty interval is
selected before the representative extension, inside the same final layer. -/
theorem cluster_width92 {a s : ℕ} {G : Finset ℕ} {A : ℕ → Finset ℕ}
    (hs : 1 ≤ s) (ha : bound s < a)
    (data : Monotone A ∧ 0 ∈ A 1 ∧ a ∈ A 1 ∧
      (∀ k, ∀ x ∈ A k, ∀ g ∈ G, x+g ∈ A (k+1)) ∧
      (A (p s)).card ≤ W s ∧ (∀ x ∈ A (p s), x ≤ 128*p s*a) ∧
      W s * 99^(p s-1) < 100^(p s-1)) :
    ∃ c, 1 ≤ c ∧ radius (D s) c ≤ Cstar s ∧
      Nonempty (Shifts a s c (radius (D s) c) G) := by
  obtain ⟨i, hi, gap⟩ := choose_gap92 data.2.2.2.2.1 (widthStage_mono (D s))
  rw [widthStage_succ] at gap
  have hcap := widthStage_le_Cstar hi
  have hpos := widthStage_pos (D s) i
  have hT : 0 < Tstar s := by unfold Tstar threshold; exact Nat.pow_pos (by decide)
  have hb : Cstar s ≤ bound s := by
    unfold bound
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 64)).trans
      (Nat.le_mul_of_pos_right _ hT)
  exact ⟨_, hpos, hcap, cluster92 hs data (two_mul_lt_radius _ hpos)
    (lt_of_le_of_lt (hcap.trans hb) ha) gap⟩

end End92
