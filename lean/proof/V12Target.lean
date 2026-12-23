import Target92
import Growth92

/-!
Independent formulation of the target using the ordinary orbit alone.
An ordinary first-hit condition pins down every gap, even across the return.
-/

namespace End92.V12

open Collatz

/-- The first odd input at or after time p occurs exactly r steps later. -/
def FirstOdd (n p r : ℕ) : Prop :=
  iterate (p + r) n % 2 = 1 ∧ ∀ i < r, iterate (p + i) n % 2 = 0

/-- Times of successive odd inputs and intervening counts of even inputs. -/
def ListsOdds (n : ℕ) (τ e : ℕ → ℕ) : Prop :=
  FirstOdd n 0 (τ 0) ∧ ∀ i, FirstOdd n (τ i + 1) (e i) ∧
    τ (i+1) = τ i + 1 + e i

/-- Count only the odd ordinary inputs, and use first hits to define all fees.
This statement uses neither a stripping algorithm nor any word assumptions. -/
def DirectTarget : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → iterate k n = n →
    (∀ r, 0 < r → r < k → iterate r n ≠ n) →
    ∀ τ e : ℕ → ℕ, ListsOdds n τ e →
      let a := ((Finset.range k).filter fun t => iterate t n % 2 = 1).card
      ∀ j s : ℕ, 0 < j → j < a → 1 ≤ s →
        ((Finset.range a).filter fun i => e i ≠ e ((i+j) % a)).card ≤ s →
        a ≤ tower s

theorem FirstOdd.unique {n p r t : ℕ} (hr : FirstOdd n p r) (ht : FirstOdd n p t) :
    r = t := by
  rcases lt_trichotomy r t with h|h|h
  · exact False.elim (zero_ne_one ((ht.2 r h).symm.trans hr.1))
  · exact h
  · exact False.elim (zero_ne_one ((hr.2 t h).symm.trans ht.1))

theorem ListsOdds.unique {n : ℕ} {τ e σ f : ℕ → ℕ}
    (ht : ListsOdds n τ e) (hs : ListsOdds n σ f) : τ = σ ∧ e = f := by
  have hτ : τ = σ := by
    funext i
    induction i with
    | zero => exact ht.1.unique hs.1
    | succ i ih =>
      have h := (ht.2 i).1
      rw [ih] at h
      rw [(ht.2 i).2, (hs.2 i).2, ih, h.unique (hs.2 i).1]
  subst σ
  exact ⟨rfl, funext fun i => (ht.2 i).1.unique (hs.2 i).1⟩

private theorem later (n p q : ℕ) :
    iterate (p+q) n = iterate q (iterate p n) := by
  induction p generalizing n with
  | zero => simp [iterate]
  | succ p ih => rw [Nat.succ_add, iterate, iterate, ih]

/-- Validate stripping one halving at a time using the original step function. -/
private theorem strip_hits {m : ℕ} (hm : 0 < m) :
    iterate (strip m).1 m = (strip m).2 ∧
      iterate (strip m).1 m % 2 = 1 ∧
      ∀ i < (strip m).1, iterate i m % 2 = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [strip]
    split
    · next h =>
      obtain ⟨he, ho, hl⟩ := ih (m / 2) (by omega) (by omega)
      have hs : step m = m / 2 := by simp [step, h.2]
      refine ⟨?_, ?_, ?_⟩
      · simpa only [iterate, hs] using he
      · simpa only [iterate, hs] using ho
      rintro (_|i) hi
      · exact h.2
      · rw [iterate, hs]
        exact hl i (Nat.lt_of_succ_lt_succ hi)
    · exact ⟨rfl, (show m % 2 = 1 by omega), fun i hi => (Nat.not_lt_zero i hi).elim⟩

private theorem hit_at {n t m : ℕ} (hm : 0 < m) (h : iterate t n = m) :
    FirstOdd n t (strip m).1 ∧ iterate (t + (strip m).1) n = (strip m).2 := by
  obtain ⟨he, ho, hl⟩ := strip_hits hm
  unfold FirstOdd
  simp only [later, h]
  exact ⟨⟨ho, hl⟩, he⟩

/-- Ordinary times realized by the proposed implementation. -/
def times (n : ℕ) : ℕ → ℕ
  | 0 => (strip n).1
  | i+1 => times n i + 1 + fee n i

private theorem after_odd {n : ℕ} (hn : 0 < n) (i : ℕ)
    (h : iterate (times n i) n = oddInput n i) :
    FirstOdd n (times n i + 1) (fee n i) ∧
      iterate (times n (i+1)) n = oddInput n (i+1) := by
  have hs : iterate (times n i + 1) n = 3 * oddInput n i + 1 := by
    rw [later, h]
    simp [iterate, step, oddInput_odd hn i]
  exact hit_at (by omega) hs

theorem realizes {n : ℕ} (hn : 0 < n) :
    ListsOdds n (times n) (fee n) ∧ ∀ i, iterate (times n i) n = oddInput n i := by
  have h0 := hit_at (n := n) (t := 0) hn rfl
  have eq : ∀ i, iterate (times n i) n = oddInput n i := by
    intro i
    induction i with
    | zero => simpa only [times, oddInput, Nat.zero_add] using h0.2
    | succ i ih => exact (after_odd hn i ih).2
  exact ⟨⟨h0.1, fun i => ⟨(after_odd hn i (eq i)).1, rfl⟩⟩, eq⟩

theorem target_iff_direct : Target92 ↔ DirectTarget := by
  constructor
  · intro ht n k hn hk ret least τ e hlist
    obtain ⟨_, he⟩ := hlist.unique (realizes hn).1
    subst e
    exact fun j s => ht n k j s hn hk ret least
  · intro hd n k j s hn hk ret least
    exact hd n k hn hk ret least (times n) (fee n) (realizes hn).1 j s

#print axioms target_iff_direct
#print axioms compress
#print axioms target92_of_word
end End92.V12
