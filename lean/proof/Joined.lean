import Block
import Dyadic
import Saving

/-!
Fresh composition for the audit. The difference rows are given in free coordinates.
Their independence in the quotient is derived. The two selected spans at the
threshold are hypotheses. Paper threshold k+1 corresponds to tail index k.
-/
open Module Submodule Finset RotationV13

namespace RotationLead
variable {A I S J κ : Type} [Fintype A] [Fintype I] [Fintype S] [Fintype J]
  [LinearOrder J] [Fintype κ]

abbrev rel (h : ℕ) (ev : (A → ℚ) →ₗ[ℚ] ℚ) :=
  span ℚ (DyadicAudit.relations h ev)

abbrev Space (h : ℕ) (ev : (A → ℚ) →ₗ[ℚ] ℚ) :=
  (A → ℚ) ⧸ rel h ev

theorem spaced_to_tail {D h width : ℕ}
    (hd : Fintype.card A ≤ D) (hwid : 3*(width+1) ≤ h)
    (ev : (A → ℚ) →ₗ[ℚ] ℚ) (w : I → A → ℚ)
    (hw : ∀ l j, ∃ z : ℤ, (2 : ℚ)^width * w l j = (z : ℚ) ∧ |z| ≤ 2^(2*width+1))
    (m : I → ℕ) (hg : ∀ l n, l ≠ n → m l ≤ m n → m l + DyadicAudit.J D h < m n)
    (u : ℚ) (hu : u ≠ 0) (he : ∀ l, ev (w l) = u * 2^(m l))
    (axis : J → S → Space h ev) (E F : Submodule ℚ (Space h ev))
    (axes_span : E ⊔ (⨆ j, span ℚ (Set.range (axis j))) = ⊤)
    (v : J → ℕ) (i : J) (L k : ℕ)
    (anti : Antitone v) (gap : ∀ j, j < i → v i + L ≤ v j)
    (lower : v i < k+1) (upper : k+1 ≤ v i + L)
    (Low High U : Submodule ℚ (Space h ev))
    (hLow : Low = E ⊔ ⨆ j, ⨆ (_ : v j < k+1), span ℚ (Set.range (axis j)))
    (hHigh : High = F ⊔ ⨆ j, ⨆ (_ : k+1 ≤ v j), span ℚ (Set.range (axis j)))
    (hU : U = E ⊔ ⨆ j, ⨆ (_ : i < j), span ℚ (Set.range (axis j)))
    (f : I → S) (hf : Function.Injective f)
    (c : I → ℚ) (hc : ∀ l, c l ≠ 0)
    (term : Bool → I → J → Space h ev)
    (validTerm : ∀ r l j, term r l j ∈ span ℚ (Set.range (axis j)))
    (shared : ∀ r l, term r l i = c l • axis i (f l))
    (Z W T : Bool → I → Space h ev)
    (endpoint : ∀ r l, Z r l ∈ E)
    (partialSum : ∀ r l, W r l =
      Z r l + (∑ j ∈ univ.filter (i < ·), term r l j) + term r l i)
    (fullSum : ∀ r l, T r l = W r l + ∑ j ∈ univ.filter (· < i), term r l j)
    (fullMem : ∀ r l, T r l ∈ F)
    (hwq : ∀ l, W false l - W true l = (rel h ev).mkQ (w l))
    (density : 99 * Fintype.card S ≤ 100 * Fintype.card I)
    (order : List S) (cover : ∀ s, s ∈ order)
    (b₀ b₁ : Basis κ ℚ (Space h ev)) (lo hi : κ → ℕ)
    (greedy₀ : Low = selectedSpan b₀ (univ.filter fun j => ¬ k < lo j))
    (greedy₁ : High = selectedSpan b₁ (univ.filter fun j => k < hi j)) :
    98 * Fintype.card S + 100 * V11.keepCount U (order.map (axis i)) +
      100 * countAbove lo k ≤ 100 * countAbove hi k := by
  have indep : LinearIndependent ℚ (fun l => W false l - W true l) := by
    rw [funext hwq]
    exact DyadicAudit.translated_independent hd hwid ev w hw m hg u hu he
  have hcore := V11.block_threshold axis E F v i L (k+1) anti gap lower upper
    Low High U hLow hHigh hU f hf c hc term validTerm shared Z W T endpoint
    partialSum fullSum fullMem indep density order cover
  have hlo : countAbove lo k + finrank ℚ Low = finrank ℚ (Space h ev) := by
    rw [greedy₀, selected_rank, countAbove, card_filter_add_card_filter_not,
      card_univ, finrank_eq_card_basis b₀]
  have hhi : countAbove hi k = finrank ℚ High := by
    rw [greedy₁, selected_rank, countAbove]
  have sum := Low.finrank_sup_add_finrank_inf_eq High
  have full : Low ⊔ High = ⊤ := by
    apply top_unique
    rw [← axes_span, hLow, hHigh]
    refine sup_le (le_sup_left.trans le_sup_left) (iSup_le ?_)
    intro j
    by_cases hj : v j < k+1
    · exact le_sup_of_le_left (le_sup_of_le_right
        (le_iSup_of_le j (le_iSup_of_le hj le_rfl)))
    · exact le_sup_of_le_right (le_sup_of_le_right
        (le_iSup_of_le j (le_iSup_of_le (le_of_not_gt hj) le_rfl)))
  rw [full, finrank_top] at sum
  omega

#print axioms spaced_to_tail
end RotationLead
