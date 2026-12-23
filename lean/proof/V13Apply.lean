import Product92
import V08Axis
import V07Spans
import Evaluate92
import Owner92

/-! From the actual two selectors, row evaluations and rank gains to the
normalized smallness hypothesis at the three rational places. -/
open Finset NumberField Height Module RotationV13
namespace End92

theorem productAxis92 {a s n c R d : ℕ} [NeZero d]
    (P : Paths a s n) (F : Shifts a s c R (generators P))
    (idx : Fin d → Axis n F.S) (high : Fin d → HighIdx n F.S F.I)
    (rows : Fin d → Fin d → ℚ)
    (ha : 0 < a) (hinj : Function.Injective idx)
    (gain : ∀ i k, P.v i ≤ k → k < P.v i + P.L i →
      98 * F.S.card + 100 * (univ.filter fun j => tagLabel (idx j).1 = some i).card +
        100 * countAbove (fun j => wtLabel P (idx j).1) k ≤
        100 * countAbove (fun j => highWeight P F (high j)) k)
    (hrow : ∀ i, rows i ⬝ᵥ (fun j => (valAxis P F.S (idx j) : ℚ)) =
      ev92 P F.S (highRow P F (high i))) :
    let x := fun j => (valAxis P F.S (idx j) : ℚ)
    ∀ v₂ v₃ : FinitePlace ℚ, v₂ (2 : ℚ) * 2 = 1 → v₃ (3 : ℚ) * 3 = 1 →
      (∏ i, Rat.infinitePlace (x i) / ⨆ j, Rat.infinitePlace (x j)) *
      ((∏ i, v₂ (x i) / ⨆ j, v₂ (x j)) * (∏ i, v₃ (rows i ⬝ᵥ x) / ⨆ j, v₃ (x j))) ≤
        mulHeight x ^ (-(d + 1 / (t s:ℝ)) : ℝ) := by
  obtain ⟨owner, hfib, ho⟩ := exists_owner92 P
  obtain ⟨hz, hdi⟩ := charge_cards92 idx hinj
  choose Y hy hthree hY using (fun j => eval_high92 P F (high j))
  have he : 0 < F.S.card := card_pos.mpr ⟨0, F.zero_mem⟩
  have ht : 0 < t s := by unfold t; omega
  exact product92
    (fun j => wtLabel P (idx j).1) (fun j => highWeight P F (high j))
    (fun i => (univ.filter fun j => tagLabel (idx j).1 = some i).card)
    P.L P.E P.C owner (fun j => tagLabel (idx j).1) (fun j => valAxis P F.S (idx j)) Y rows
    ha he ht (fun j => highWeight_le92 P F (.inl (idx j)))
    (fun j => highWeight_le92 P F (high j)) hfib
    (fun k hk => gain _ _ (ho k hk).1 (ho k hk).2)
    hdi hz (fun _ => rfl) P.excess P.Cpos P.Cmax
    (fun j => valAxis_pos P F.S (idx j)) hy (fun j => axis_charge92 P F.S (idx j)) hthree
    (fun j => axis_le92 P F (idx j)) (fun j => (hrow j).trans (hY j))

#print axioms productAxis92

end End92
