import Endgame92
import Greedy92
import Flags92
import V13Apply
import ShiftExists92
import Paths92
import Target92
import Tower92

/-!
Choose both frames in the same quotient. The ordinary-cycle hypotheses
are used by target92_of_word. The only remaining argument of the final
implication in this module is the exact archived effective theorem.
-/
open Module Submodule Finset
namespace End92

theorem paths_bound92 (effective : EffectiveST)
    {a s n : ℕ} (P : Paths a s n) (hs : 1 ≤ s) : a ≤ bound s := by
  classical
  by_contra! ha
  have ha0 : 0 < a := (Nat.zero_le _).trans_lt ha
  obtain ⟨c, hc, cap, ⟨F⟩⟩ := P.exists_shifts hs ha
  obtain ⟨j, hj, stable⟩ :=
    exists_stable92 (axis_card92 P F) (ev92 P F.S) (heightStage_mono (D s) c)
  let h := heightStage (D s) c j
  have hw : 3*(c+1) ≤ h := heightStage_ge _ _ _
  have hgap : heightBudget (D s) h < radius (D s) c := cutoff_J_lt_radius hc hj
  let N := relSpace P F h
  let d := finrank ℚ (V92 P F h)
  have hd : d ≤ D s := quotient_ub92 P F h
  have hd₂ : 2 ≤ d := (shift_card92 F ha0).trans (quotient_lb92 P F hgap.le)
  let : NeZero d := ⟨(show 0 < d from lt_of_lt_of_le (by decide : 0 < 2) hd₂).ne'⟩
  obtain ⟨B, idx, inj, hb, flag₀⟩ := greedyLow
    (fun z : Axis n F.S => N.mkQ (ax92 F.S z)) (fun z => keyLabel P z.1)
    (span_axes92 F.S n N)
  obtain ⟨C, high, _, hh, flag₁⟩ := greedyHigh
    (fun z => N.mkQ (highRow P F z)) (highWeight P F) (span_high92 P F N)
  have gain := flag_gain92 P F h hw hgap.le B C idx high hb flag₀ flag₁
  have heval := high_eval92 P F B C idx high hb hh
  have small := productAxis92 (d := d) P F idx high (fun i j => B.repr (C i) j)
    ha0 inj gain heval
  exact endgame92 (d := d) (h := h) (h' := heightStage (D s) c (j+1))
    P F B C idx high effective hb hh hw hd ha (hgap.trans_le cap)
    stable (cutoff_land (c := c) (j := j) hd) small

theorem rotation92_of_effective (effective : EffectiveST) : Target92 := by
  apply target92_of_word
  intro a w j s hj hja hs hd
  obtain ⟨n, ⟨P⟩⟩ := paths_of_word w hj hja hs hd
  exact (paths_bound92 effective P hs).trans (bound_le_tower hs)

#print axioms rotation92_of_effective
end End92
