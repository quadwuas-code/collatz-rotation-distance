import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import Collatz.Statement

/-! The compressed interface and uniform estimates on its halving count.
    The ordinary realization is proved in Target92. -/

namespace End92

structure Word (a : ℕ) where
  X : ℕ → ℕ
  e : ℕ → ℕ
  pos : ∀ i, 0 < X i
  fee_pos : ∀ i, 0 < e i
  periodic : ∀ i, X (i+a) = X i
  fee_periodic : ∀ i, e (i+a) = e i
  step : ∀ i, 2 ^ e i * X (i+1) = 3 * X i + 1
  distinct : ∀ i j, 0 < j → j < a → X i ≠ X (i+j)

namespace Word

variable {a : ℕ} (w : Word a)

def distance (j : ℕ) : ℕ :=
  ((Finset.range a).filter fun i => w.e i ≠ w.e (i+j)).card

def b : ℕ := ∑ i ∈ Finset.range a, w.e i

theorem window (p : ℕ) : (∑ i ∈ Finset.range a, w.e (p+i)) = w.b := by
  have h : (∑ i ∈ Finset.range (p + a), w.e i) =
      ∑ i ∈ Finset.range (a + p), w.e i := by rw [Nat.add_comm p]
  rw [Finset.sum_range_add, Finset.sum_range_add] at h
  have he : (∑ i ∈ Finset.range p, w.e (a + i)) =
      ∑ i ∈ Finset.range p, w.e i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm, w.fee_periodic]
  rw [he] at h
  unfold b
  omega

theorem b_pos (ha : 0 < a) : 0 < w.b := by
  unfold b
  cases a with
  | zero => omega
  | succ n =>
      rw [Finset.sum_range_succ]
      have := w.fee_pos n
      omega

theorem b_le : w.b ≤ 2*a := by
  have bound (n : ℕ) : 2 ^ (∑ i ∈ Finset.range n, w.e i) * w.X n ≤
      2 ^ (2*n) * w.X 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_add, Nat.mul_assoc, w.step]
      calc
        _ ≤ 2 ^ (∑ i ∈ Finset.range n, w.e i) * (4 * w.X n) := by
          apply Nat.mul_le_mul_left
          have := w.pos n
          omega
        _ = 4 * (2 ^ (∑ i ∈ Finset.range n, w.e i) * w.X n) := by ring
        _ ≤ 4 * (2 ^ (2*n) * w.X 0) := Nat.mul_le_mul_left 4 ih
        _ = _ := by rw [Nat.mul_succ, pow_add]; ring
  have h := bound a
  rw [show w.X a = w.X 0 by simpa using w.periodic 0] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right h (w.pos 0))

end Word

end End92
