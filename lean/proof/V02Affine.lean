import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Tactic.Ring

/-! Affine offsets. The cost estimate explicitly omits the terminal fee. -/

namespace End92.Affine

open Finset

def fee (e : ℕ → ℕ) (p k : ℕ) := ∑ d ∈ range k, e (p+d)

def excess (e : ℕ → ℕ) (p k : ℕ) := ∑ d ∈ range k, (e (p+d) - 1)

def offset (e : ℕ → ℕ) (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 3 * offset e p k + 2 ^ fee e p k

theorem offset_congr (e f : ℕ → ℕ) (p q k : ℕ)
    (he : ∀ m : ℕ, m+1 < k → e (p+m) = f (q+m)) :
    offset e p k = offset f q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : fee e p k = fee f q k := by
      refine sum_congr rfl fun m hm => he m ?_
      exact Nat.succ_lt_succ (mem_range.mp hm)
    rw [offset, offset, h, ih (fun m hm => he m (by omega))]

theorem compose (x e : ℕ → ℕ) (step : ∀ i, 2 ^ e i * x (i+1) = 3*x i + 1)
    (p k : ℕ) : 2 ^ fee e p k * x (p+k) = 3 ^ k * x p + offset e p k := by
  induction k with
  | zero => simp [fee, offset]
  | succ k ih =>
    have h : fee e p (k + 1) = fee e p k + e (p+k) := sum_range_succ _ _
    rw [h, pow_add, mul_assoc, ← Nat.add_assoc p k 1, step, offset, pow_succ]
    calc
      _ = 3 * (2 ^ fee e p k * x (p+k)) + 2 ^ fee e p k := by ring
      _ = _ := by rw [ih]; ring

theorem offset_pos (e : ℕ → ℕ) (p k : ℕ) (hk : 0 < k) : 0 < offset e p k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [offset]
    exact Nat.add_pos_right _ (Nat.pow_pos (by decide))

end End92.Affine

