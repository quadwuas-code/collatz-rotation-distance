import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
namespace End92
open Finset

/-- Two chronological paths, cut just after each discrepancy. -/
structure Cuts (a b n : ℕ) where
  x : Bool → ℕ → ℕ
  e : Bool → ℕ → ℕ
  pos : ℕ → ℕ
  pos0 : pos 0 = 0
  posLast : pos n = 32*a
  increasing : ∀ i < n, pos i < pos (i+1)
  common : ∀ i < n, ∀ k : ℕ, pos i ≤ k → k + 1 < pos (i+1) → e false k = e true k
  posX : ∀ r i, 0 < x r i
  posE : ∀ r i, 0 < e r i
  step : ∀ r i, 2 ^ e r i * x r (i+1) = 3 * x r i + 1
  distinct : ∀ i, x false i ≠ x true i
  total : ∀ r, (∑ i ∈ range (32*a), e r i) = 32*b
  closed : ∀ r, x r (32*a + a) = x r (32*a)
  tail : ∀ r, (∑ i ∈ range a, e r (32*a+i)) = b

namespace Cuts
variable {a b n : ℕ} (c : Cuts a b n)

def L (i : Fin n) := c.pos (i.val+1) - c.pos i.val
def u (i : Fin n) (r : Bool) := ∑ k ∈ range (c.pos i.val), c.e r k

theorem pos_add (i : Fin n) : c.pos (i.val+1) = c.pos i.val + c.L i :=
  (Nat.add_sub_of_le (c.increasing i.val i.isLt).le).symm

theorem L_pos (i : Fin n) : 0 < c.L i := Nat.sub_pos_of_lt (c.increasing i.val i.isLt)

theorem match_pre (i : Fin n) (m : ℕ) (hm : m < c.L i - 1) :
    c.e false (c.pos i.val + m) = c.e true (c.pos i.val + m) := by
  apply c.common i.val i.isLt _ (Nat.le_add_right _ _)
  rw [c.pos_add i]
  omega

end Cuts
end End92

