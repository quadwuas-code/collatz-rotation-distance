import Init

namespace Collatz

def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def iterate : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterate k (step n)

/-- The frozen standard target. Defined here, not asserted. -/
def Conjecture : Prop :=
  ∀ n : Nat, 0 < n → ∃ k : Nat, iterate k n = 1

/-- The pointwise eventual-descent target. Not asserted. -/
def EventualDescent : Prop :=
  ∀ n : Nat, 1 < n → ∃ k : Nat, 0 < k ∧ 0 < iterate k n ∧ iterate k n < n

end Collatz
