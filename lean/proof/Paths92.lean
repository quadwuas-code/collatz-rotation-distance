import Cuts92
import V02Package

namespace End92

/-- The cut construction requires no bound on a rotation order or discrepancy sizes. -/
theorem paths_of_word {a j s : ℕ} (w : Word a) (hj : 0 < j) (hja : j < a)
    (_hs : 1 ≤ s) (hd : w.distance j ≤ s) : ∃ n, Nonempty (Paths a s n) := by
  -- Positivity of the actual mismatch count follows from the proper shift.
  obtain ⟨n, c, U, hn, hns, hstart, hc, hp⟩ := cuts_of_word w hj hja hd
  exact ⟨n, ⟨c.paths (hj.trans hja) w.b_le hn hns hstart U hc hp⟩⟩

#print axioms paths_of_word

end End92


